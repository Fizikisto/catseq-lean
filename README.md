# CatSeq

## Overview

CatSeq is a domain-specific language embedded in Lean 4 and a compiler for
synchronized experiments on RTMQv2 boards. You specify when a TTL edge
or RF change should take effect. The compiler schedules the instructions
that prepare it, checks timing constraints and links an image for each board.

Lean types tie channels to an installed rig. Lean proofs and offline replay
let you check different properties of a shot, from the order of source events
to the effects of linked instructions for specific inputs.

[Run the examples](#getting-started) · [Choose a compilation mode](#compilation-and-execution) · [Understand the guarantees](#formal-verification)

## Quick example

Open a camera gate for 10 µs and inspect the requested edges. With
`import CatSeq` you can do this before compiling any machine instructions.

```lean
import CatSeq
open CatSeq

def expose (gate : TtlOut r) : Sequence r := do
  gate.high
  wait 10·us
  gate.low

def shot (gate : TtlOut r) : ProgramM r Unit := do
  stage "exposure" do
    expose gate

abbrev bench : RTMQ.IR.Rig := ⟨#[⟨.master, 0, fun _ => 0⟩]⟩
def camera : TtlOut bench := .master 0 (p := 0)

#eval show Except String (Array (Int × Bool)) from do
  let (_, edges) ← Observation.pinCommands (shot camera)
  return edges.map fun e => (e.time.cycles, e.high)
```

The result is `Except.ok #[(0, true), (2500, false)]`. On the RTMQv2
[4 ns grid](RTMQ/Spec/HwProfile.lean), 2,500 ticks span 10 µs.
These are logical times before channel and board compensation. The example
uses a single Master with zero delays and requires no hardware.

## Programming model

- **Wiring.** A `Rig` describes boards, capabilities and delays. The same
  `r` in `TtlOut r` and `Sequence r` keeps a channel and its program on the
  same rig. Group channels with `Bundle` and check physical endpoint conflicts
  with [`Bundle.verifyDisjoint`](CatSeq/Wiring.lean).
- **Composition.** A [`Sequence r`](CatSeq/DSL/MonadProgram.lean) works in
  any monad implementing `MonadProgram r`. Using `expose` expands its body
  into the enclosing program. `ProgramM r` builds one concrete point.
- **Real-time calls.** Use `rtdef` to define a typed callable and `call` to
  request a machine CALL. Here the callable changes the RF amplitude twice.

```lean
import CatSeq
open CatSeq

rtdef burst (rf : RfChan r) := do
  rf.set 1·MHz 0.10·FS
  wait 5·us
  rf.set 1·MHz 0·FS

def probe (rf : RfChan r) : ProgramM r Unit := do
  rf.on
  wait 1·us
  call (burst rf) ()
```

A [Controller](Pipeline/RTMQ/Controller.lean) coordinates installed tasks,
including command handling, release and completion. Buffers, mailboxes and
events provide indexed storage, message
exchange and synchronization for board programs.

## Timing and scheduling

`wait` advances the logical cursor. `par` starts both branches at that
cursor and joins at the later branch cursor. `lead` and `lag` shift a
block earlier or later, then restore the enclosing cursor.

```lean
import CatSeq
open CatSeq

def capture (shutter camera marker : TtlOut r) : ProgramM r Unit := do
  wait 5·us
  lead 2·us do shutter.high
  par
  | camera.pulse 10·us
  | marker.pulse 1·us
  lag 2·us do shutter.low
```

| Time from entry | Requested effect |
| --- | --- |
| 3 µs | Shutter goes high, 2 µs before the fork |
| 5 µs | Camera and marker go high together |
| 6 µs | Marker goes low |
| 15 µs | Camera goes low and the branches join |
| 17 µs | Shutter goes low |

The enclosing cursor ends at **15 µs**. The final effect is at **17 µs**.
Setup, synchronization and exit work can extend the total duration.
An external trigger wait starts a new timing epoch with its own origin.

A TTL edge or an RWG capture, including the start or end of a ramp, has a
requested time. The scheduler can move
preparation work such as arithmetic or register writes within its legal
window. Data dependencies, resource conflicts and hardware timing limits
can make a requested schedule infeasible.

## Compilation and execution

Import `Pipeline.RTMQ` to compile. Choose a path based on what changes
between shots.

| Path | Entry point | What changes |
| --- | --- | --- |
| [Domain](Pipeline/RTMQ/Domain.lean) | `CatSeq.compile` | Link one `ProgramM` point with its synchronization fabric. |
| [Host template](Pipeline/RTMQ/Host.lean) | `Pipeline.RTMQ.Host.compileTemplate` | Prepare a symbolic schedule and initial shot. Rebind named inputs on the host to produce per-board image edits. |
| [Onboard template](Pipeline/RTMQ/Onboard.lean) | `Pipeline.RTMQ.Onboard.compileTemplate` | Keep installed images fixed and supply checked parameter vectors for each shot. |

Both template paths start from a schema and a `Builder`. Onboard supports
rigid epochs separated by Master triggers or mailbox waits on Master
and RWG boards with RTLink release.

Link and replay the same 10 µs pulse offline. A singleton has no receiver
routes or broadcast instructions.

```lean
import Pipeline.RTMQ
open CatSeq RTMQ.IR

abbrev bench : Rig := ⟨#[⟨.master, 0, fun _ => 0⟩]⟩
def camera : TtlOut bench := .master 0 (p := 0)

def fabric : SyncFabric bench := .single 0

#eval show Except String (Nat × Array Nat) from do
  let (_, artifact) ← CatSeq.compile fabric (camera.pulse 10·us)
  let words := artifact.primary
  let trace ← RTMQ.Lowering.ImageReplay.replay .master words {ext.board := {}} 100
  return (words.size, trace.events.map (·.cycle))
```

The result is `Except.ok (9, #[2, 2502])`. The linked image has nine words.
From this initial state, replay reaches the TTL writes at machine ticks 2
and 2,502. The interval is still 2,500 ticks. The final argument to
`replay` bounds the number of instruction steps.

## Formal verification

The evidence depends on which step succeeded.

| Evidence | Scope |
| --- | --- |
| [Source timing](CatSeq/Analysis/Timing.lean) | `Block.schedule_sound` relates a successful rigid schedule evaluated at a binding to the source reference trace. |
| [Schedule verification](Scheduling/Verification.lean) | `Scheduling.verify_sound` proves that an accepted solution satisfies the supplied problem's constraints. |
| [Host rebinding](Pipeline/RTMQ/Host.lean) | `Update.matches_link` proves that materializing a host update gives the image obtained by full linking at the new binding. |
| [Machine semantics](RTMQ/Spec/ISA.lean) | `decode_encode` proves instruction round trips. Execution uses the [RTMQv2 machine model](RTMQ/Spec). |
| [Shot certification](Pipeline/RTMQ/Concrete.lean) | A linked artifact carries structural and linking evidence. Execution requires a certificate for concrete entries and inputs. A family claim needs a proof for an arbitrary legal binding. |

**What about intermediate effects?** Two shots can finish in the same state
after different RF captures. [`Observation.compilePoint_refined`](Pipeline/RTMQ/Observation.lean)
requires both successful compilation and successful `checkHistory` for the
same program, artifact and request. It relates the certified machine run
to its reference exit and proves that each board's ordered history on that
path matches the supplied oracle. The caller must justify the oracle,
calibration and entry assumptions.

[Concrete Lean proofs](Tests/Refinement.lean) cover a Master TTL exposure
and a synchronized Master + F1-S example. [Replay tests](Tests/README.md)
also exercise GPIO-separated epochs, multi-board calls and retries.
The suite checks [25 reference images](Tests/Probes.lean) byte for byte.
Hardware measurements establish timing
assumptions separately.

## Supported hardware

The RTMQv2 model covers four board families. Available operations depend
on the board profile and compilation path.

| Board | Examples |
| --- | --- |
| Master | TTL output, GPIO triggers and synchronization |
| RWG | RF tones and ramps. [Profiles](RTMQ/Spec/Boards/Rwg.lean) include F1, F1-S and F16-M-SP with fixed port assignment. |
| RSP | [Servo configuration, hold and release](Tests/RspServo.lean) |
| Flex | [Local calls and GPIO events](Tests/FlexCall.lean), [DA8 and AD5791](RTMQ/Peripheral) |

## Getting started

Use Elan to install the Lean version pinned in [lean-toolchain](lean-toolchain).
Each example is a standalone file. Save one block as `Example.lean` next
to the checkout and run these commands from the repository root.

```sh
lake build
lake env lean ../Example.lean
```

Run `lake test` for the offline suite. It also uses Python 3.11 or newer.
See [test groups](Tests/README.md) for focused checks.

See [compiled examples](Tests/ManualExamples.lean) and
[template examples](Tests/Host.lean) for more runnable programs.

## Contributing

Start with an issue and a focused branch from `main`. Include the tested
revision and results in the pull request.

## License

CatSeq-Lean is licensed under the [GNU General Public License, version 3 only](LICENSE)
(`GPL-3.0-only`).
