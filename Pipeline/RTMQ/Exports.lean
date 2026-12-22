import Pipeline.RTMQ.Deployment.Installation
import Pipeline.RTMQ.Parameters

namespace CatSeq.DeploymentPlan
open Source RTMQ.IR RTMQ.Spec
variable {r : Rig} {p : DeploymentPlan r}

/-- Host-only results in task selector order, released only after all placements
and ordered task transitions have passed. -/
def Published.prepareWithResults {α : Type} (c : Published p) (tasks : TaskTable r α) :
    Except String (Array α × Prepared p) := do
  let rows ← p.elaborateWithResults tasks
  let prepared ← p.placeTasks (rows.map Prod.snd) [c.channel]
  return (rows.map Prod.fst,prepared)

def Published.prepare (c : Published p) (tasks : TaskTable r) : Except String (Prepared p) := do
  return (← c.prepareWithResults tasks).2

end CatSeq.DeploymentPlan

namespace CatSeq.Syscall
open Source DeploymentPlan RTMQ.IR Lean
variable {r : Rig} {p : DeploymentPlan r}

/-- The Markdown table and the portable description project the same rows.
A row describes the public ABI. Code and data identities remain separate. -/
structure Reference where
  private mk ::
  symbol : String
  transport : String
  signature : String
  arguments : List String
  timing : String
  effects : String
  entry : String
  exit : String
  evidence : String
  usage : String
  deriving ToJson

def Reference.command (s : Service r) : Reference :=
  let c := s.command
  let t := s.timing
  ⟨c.symbol.toString,s!"Clock/Data to board {c.board.val}, opcode {c.code.val}","Unit → Unit",
    ["Static captures only. No runtime operands or returned data."],
    s!"Logical duration {c.duration.cycles}, origin {t.call.origin}, loop setup {t.phase}, return {t.call.completion}, ready {t.ready}",
    String.intercalate ", " s.effects,
    "Receiver armed, inputs installed, sender lines low and timing within calibration.",
    "Valid commands rearm. Invalid frames enter the fault hold.",
    s!"Linked dispatch and rearm checked. ABI `{c.contractId}`.",
    s!"  let service ← controller.lookup `{c.symbol}\n  return (call service () : ProgramM _ Unit)"⟩

def Reference.pulse (a : MasterPulse.Provider r) : Reference :=
  let x := a.abi
  ⟨x.symbol.toString,s!"Master {x.board.val}","Unit → Unit",["Fixed specialization."],
    s!"Logical duration {x.width}, origin {x.origin}, release {x.completion}",
    s!"TTL {x.pin.val} high at +{x.first}, low at +{x.first+x.width} from CALL.",
    "Quiet core, RSM 4, selected pin configured as output and sufficient caller frame.",
    "Selected bit low, caller frame preserved.",
    s!"Concrete CALL replay. Check linked words at admission. ABI `{x.contractId}`.",
    "call pulse ()"⟩

private def range (f : Template.Field) (unit : String) :=
  s!"{f.name} in [{f.lower.scalar}, {f.upper.scalar}] {unit}"

def Reference.width (c : WidthCall r s) : Reference :=
  let x := c.profile
  ⟨s!"{x.symbol} (variable width)",s!"Master {x.board.val} symbolic profile","Duration → Unit",
    [range c.domain "ticks"],s!"Origin {x.origin}, duration w, completion w + {x.completion-x.width}, rearm +{c.reentry}",
    s!"TTL {x.pin.val} high at start and low at start + w.",
    "Width expression must fit the declared range for all bindings.",
    "The continuation shifts with w. Observe release before the next reservation.",
    "Host inlines the typed pulse. Onboard links its leaf with checked CALL padding. Clock/Data carries no widths.", "pulse.callFor domain width"⟩

def Reference.carrier (c : Carrier r f a) : Reference :=
  ⟨c.family.symbol.toString,s!"RWG {c.channel.board.val}, port {c.channel.port.val}",
    "Freq × Amp → Unit",[range c.frequencyRange "µHz",range c.amplitudeRange "AP0 codes"],
    String.intercalate ", " (c.family.members.map fun m =>
      s!"Logical duration {m.timing.duration}, origin {m.timing.origin}, release {m.timing.release}"),
    s!"Capture FTW with pass factor {c.channel.passFactor} and AP0 on lane {c.channel.sbg.val}.",
    "Check the epoch, PDM input, marker ownership and protected ports.",
    "Apply projected PDM writes and invalidate clobbers.",
    "Typed register projection. No Clock/Data payload.", "(← carrier.prepare frequency amplitude).bind epoch entry"⟩

def referenceJson (c : Published p) : Json :=
  Json.mkObj [("schema",toJson "catseq.syscalls.v1"),("image",toJson c.package.identity),
    ("input",toJson (Install.inputDigest c.package.sections)),
    ("exports",toJson (c.channel.services.map fun s => Json.mkObj [
      ("abi",s.contract), ("contractId",toJson s.command.contractId),
      ("code",toJson s.command.code.val), ("reference",toJson (Reference.command s))]))]

def manual (rows : List Reference) : String :=
  let render := fun (x : Reference) => String.intercalate "\n" [
    s!"## {x.symbol}", "", s!"`{x.signature}` · {x.transport}", "",
    "- " ++ String.intercalate ", " x.arguments, "- " ++ x.timing, "- " ++ x.effects,
    "- " ++ x.entry, "- " ++ x.exit, "- " ++ x.evidence, "", "```lean",x.usage,"```",""]
  String.intercalate "\n" (["# Controller system calls", "",
    "Generated from ABI v1. Times are 4 ns ticks. Receiver times start at wake.",
    s!"Primary run opcode {Primary.runOpcode.toNat}, park opcode {Primary.parkOpcode.toNat}. A run may contain many measurements.",
    "For table clients, deposit the matching epoch and Experiment selector before run. Keep the selector stable through dispatch.",
    "Onboard v2 binds before release. A single Master can scan prevalidated SCP rows. A parameter request is the only in-run update point.",
    "Digital checks assume command delivery and calibrated delays. Analog settling remains unverified.",
    "The examples are fragments of checked programs. Look up a public command before entering ProgramM.", ""] ++
    rows.map render)

end CatSeq.Syscall
