# Regression ownership

Start from a feature in [Features](Features). For example, run
`lake build Tests.Features.Realtime` to elaborate the proofs and negative
cases for calls. Run `lake test` for execution, replay and the CLI checks.
[Tests.run](../Tests.lean) calls each executable group once. Wiring has
only elaboration checks. An import alone does not run a suite's IO checks.

| Tests.Features module | Existing suites under Tests | Responsibility |
| --- | --- | --- |
| Wiring | Wiring, BundleMacrosV45 | Wiring and derived bundles |
| Sequencing | FrontendV41, FrontendV42, ErgonomicDslV44, Offset, Sequence, Entry, SampledRamp, Negative, ManualExamples | Reusable sequences, cursors, stages, joins, rejection cases and examples |
| Realtime | CallProjection, TypedCallable, ErgonomicCall (includes MonadProgramTest), UnifiedCallContractV50, UnifiedSeqMV50B, UnifiedRTDefV50C | Typed calls, argument placement, dynamic ramps and linked replay |
| Boards | Flex, FlexAssembly, FlexCall, FlexSelect, Memory, Installation, DataCache, DA8, Pdm, SourceOperation, RspServo, DynamicIoV43 | Device behavior, driver instructions and dynamic I/O |
| Scheduling | Scheduling, SchedulerCheckpointA, SchedulerCheckpointB, SchedulerCheckpointC, SchedulerCheckpointD, Template, SourceExpr, TemplateIsland, Host, HostDevices, Lowering, DeviceHistory, Conversion, Refinement, SourceHistory, Fragments.Reference, Fragments.Contracts, Fragments.Link, Fragments.Metadata, Fragments.Parity | Epochs, symbolic timing and RF operands, placement, sparse captures, protected windows and counted loops |
| RTPrograms | CompilerOwnership, Deployment, ClockData, Receiver, Placement, MultiDomain, DeploymentInstall, Composed, Controller, ControllerRf, Bootstrap, ControllerModel, Recovery, Onboard, MinimalClosedLoop | Compiler ownership, multi-domain replay, Controller execution and scan coverage |
| Export | Probes, export checks previously in Tests.run | Calibrated images, RTLink and TTL artifacts, Python CLI checks |

Tests.lean checks the production
declarations when this aggregate is built. The feature suites exercise
the source, compiled images and independent replay at runtime.

[Examples.ClosedLoop](../Examples/ClosedLoop.lean) supplies linked programs to
the CLI and the tests. Tests.MinimalClosedLoop re-exports the old fixture names
and owns the proofs. Export uses its checked linked value without rerunning the
program scan. The CLI imports Tests.Probes for the hw-* compiler only.
Probes use `CatSeq.Artifact.sha256Hex` directly. During import migrations,
keep the probe programs, word counts, hashes and independent Python vectors intact.

## Checks for cross-layer changes

- **Board capabilities and timing.** Check tone and ramp limits in
  [Negative](Negative.lean). In [SpecAudit](../RTMQ/SpecAudit.lean),
  `staticRoutes` and `portCooldown` cover fixed RWG routing and independent
  port timing. Check Master trigger boundaries with `gpioResumeAtArm` and
  `gpioResumeFaults`, and FIFO behavior with `taggerEmpty`, `taggerFifoOrder`
  and `fullTaggerStillWakes`.
- **Realtime calls across islands and kernels.** Check the RTFunc body
  and call sites before checking the enclosing island and program.
  [UnifiedRTDefV50C](UnifiedRTDefV50C.lean) checks shared call targets
  and edge times in `replayMoves` and `hundredCalls`. Use
  [MinimalClosedLoop](MinimalClosedLoop.lean) for trigger, retry and scan
  evidence.

## Adding a suite

Add a new suite to its feature import, register the module under the same
group in [lakefile.toml](../lakefile.toml), and call its executable checks once
in that group's check function. Preserve the replay split
when adding examples to prevent duplicate expensive reductions.

Check the fixed divergence
witnesses in `Lowering.Baseline.decisionBaseline` and the corrected TTL cases in
`Lowering.Baseline.ttlAdmission`. The executable Scheduling
group runs them. [Tests.lean](../Tests.lean) checks the imported production
graph with [Production](Production.lean) during elaboration. The graph
includes opaque helpers and native replacements. Its family check also
inspects proof terms. [MachineFixture](MachineFixture.lean) connects raw
target actions to the checked RTProgram linker for negative and ABI tests.
Use ProgramM directly to verify the public point entry.

ControllerRf calls CheckedTransition.checkMachine to inject an invalid
target action below source admission. This tests linked protection.
The receiver compiles providers through Entry.issue during publication.
Installation only consumes their checked outputs.

## Public test scope

The offline suite checks timer faults and recovery on both board models.
It omits the 33 calibration replays that require private lab data and the
comparison with the internal manual. The Lean examples still compile, and
the syscall test checks generated examples against the test source.
