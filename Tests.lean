import Pipeline.Audit
import Conversion.Audit
import CatSeq.Audit
import Tests.Production
import Tests.Features.Wiring
import Tests.Features.Sequencing
import Tests.Features.Realtime
import Tests.Features.Boards
import Tests.Features.Scheduling
import Tests.Features.RTPrograms
import Tests.Features.Export

namespace Tests
open Lean

-- ADR 24. Check declarations as well as dependencies. An unused private
-- copy still creates a second owner, even behind an aggregate import.
private def retired (name : Name) : Bool :=
  match privateToUserName name with
  | `CatSeq.Experiment.checkRows | `CatSeq.Experiment.checkTasks | `CatSeq.CheckedTransition.registerLowered
  | `CatSeq.CompileM.defSubM | `CatSeq.SubM.unrollLoop
  | `CatSeq.Experiment.installTasks | `CatSeq.DomainArtifact.link | `CatSeq.linkCached
  | `Pipeline.RTMQ.Onboard.link | `CatSeq.Syscall.Carrier.bind
  | `CatSeq.Entry.bodyShape | `CatSeq.RTDefinition.inlineOn | `RTMQ.IR.RtExpr.Frame.inlineArgs
  | `CatSeq.Source.WordMaterializer.mk | `CatSeq.shared | `CatSeq.Source.Memory.localWord
  | `Pipeline.RTMQ.Onboard.WorkStep | `Pipeline.RTMQ.Onboard.workStep | `CatSeq.RTDefinition.predicate
  | `CatSeq.CompileM.finishRamp | `CatSeq.OutputMode.steady
  | `CatSeq.ProgramM.demand | `CatSeq.ProgramM.Suffix | `CatSeq.ProgramM.issue
  | `CatSeq.periodic | `CatSeq.Source.Split | `CatSeq.Source.regions
  | `CatSeq.Source.ControlIR.Emitter.walk | `CatSeq.Source.ControlIR.needs
  | `CatSeq.Source.Block.localReads | `CatSeq.Source.Block.readFlow
  | `RTMQ.RegisterWindow.farJump | `RTMQ.Assembly.Driver.farEdges
  | `RTMQ.Lowering.RelocTerm.jumpFar | `RTMQ.Lowering.RelocTerm.indexedFar
  | `RTMQ.Lowering.IslandScheduler.leasePair
  | `CatSeq.Entry.abi | `CatSeq.Entry.LocalABI.invoke | `CatSeq.Entry.external
  | `CatSeq.Deployment.driver | `CatSeq.Deployment.automatic | `CatSeq.DomainInfo.driver
  | `CatSeq.Entry.scheduledWords | `CatSeq.Entry.Edge.mk
  | `CatSeq.PointEffect | `CatSeq.ProgramM.With | `CatSeq.Source.Builder.expand
  | `CatSeq.Source.returnedReads | `CatSeq.Source.checkOperands
  | `CatSeq.PeriodicEffect | `CatSeq.Source.Request.thenDo
  | `CatSeq.Primary.Flow | `CatSeq.Primary.lower | `CatSeq.Primary.Resident.linkScan
  | `CatSeq.CompiledTable.mk | `CatSeq.CompiledTable.compile | `Pipeline.RTMQ.Onboard.LocalScan.loop
  | `CatSeq.Driver.lower | `CatSeq.Driver.prepareReceiver | `CatSeq.Driver.preparePrimary
  | `CatSeq.TtlHistory | `CatSeq.TtlHistory.admitEdge
  | `CatSeq.LocalShadow.mk | `CatSeq.liveSibling
  | `RTMQ.Observation.localEffect? | `CatSeq.RTDefinition.projectSlice
  | `CatSeq.CompileM.waitExpr | `CatSeq.CompileM.waitCycles | `CatSeq.DurationExpr.mk
  | `CatSeq.TtlOut.pulseExpr | `CatSeq.RfChan.pulseExpr | `CatSeq.LinkedArtifact.certifyScan
  | `RTMQ.Lowering.IslandChecker.checkDomain | `RTMQ.Lowering.IslandChecker.Scan
  | `CatSeq.certifyScan | `CatSeq.CertifiedScan | `CatSeq.ScanTarget
  | `CatSeq.Template.Schema.exhaustive | `CatSeq.Template.Schema.exhaustive_sound
  | `CatSeq.Template.covers | `CatSeq.Template.covers_sound
  | `CatSeq.Source.Draft.place
  | `CatSeq.ServoPhase | `CatSeq.WireState.servoPhase | `CatSeq.Device.State.routesKnown
  | `CatSeq.TonePatch.isEmpty
  | `CatSeq.Pulses.Rwg.cubicRampTo
  | `CatSeq.SbgShadow.nextOrders | `CatSeq.CompileM.coefficients | `CatSeq.CompileM.segment
  | `CatSeq.CompileM.SampledRamp.sample | `CatSeq.CompileM.SampledRamp.hermite
  | `CatSeq.CompileM.SampledRamp.blackman | `CatSeq.CompileM.SampledRamp.blend
  | `CatSeq.SubM.LocalPatch | `CatSeq.SubM.LocalPatch.resolve | `CatSeq.SubM.LocalRf.update
  | `CatSeq.SubM.LocalRf.rampTo | `CatSeq.SubM.LocalRf.rampFreqTo | `CatSeq.SubM.LocalRf.rampAmpTo
  | `CatSeq.SubM.stageAxis | `CatSeq.SubState.explicitSlopes
  | `CatSeq.LocalStage | `CatSeq.FunctionOperands.tones | `CatSeq.FunctionOperands.axes
  | `CatSeq.FunctionOperands.axesAt | `CatSeq.SbgShadow.ftw | `CatSeq.SbgShadow.fte
  | `CatSeq.SbgShadow.ape | `CatSeq.SbgShadow.freqOrder | `CatSeq.SbgShadow.ampOrder
  | `CatSeq.SubM.localOrder | `CatSeq.FunctionOperands.ordersAt
  | `CatSeq.FunctionOperands.orders | `CatSeq.LocalStage.orders
  | `CatSeq.resolveServo | `CatSeq.FunctionOperands.servo | `CatSeq.CompileM.ServoSteps
  | `CatSeq.CompileM.routeStream | `CatSeq.Source.validateServo
  | `CatSeq.CompileM.replay | `CatSeq.Source.resolvePdm | `CatSeq.CompileM.coalesce
  | `CatSeq.CompileM.orderSites
  | `CatSeq.CompileM.Groups.mk | `CatSeq.CompileM.validateRoutes
  | `CatSeq.RTDefinition.mergeIssue | `CatSeq.Entry.placement | `CatSeq.Entry.Placement.mk
  | `CatSeq.ProgramM.performCut | `CatSeq.CompileM.waitScpData | `CatSeq.CompileM.waitExtTrigger
  | `CatSeq.Source.EventSource.valid | `CatSeq.RTDefinition.actionDelay | `CatSeq.RTDefinition.actionIssue
  | `Pipeline.RTMQ.Onboard.reserve | `Pipeline.RTMQ.Onboard.outline
  | `CatSeq.Pulses.Digital.ttlPulse | `CatSeq.Pulses.Digital.pulseTrain | `CatSeq.Pulses.Rsp.extPulse
  | `CatSeq.Pulses.Rwg.rfPulse | `CatSeq.Pulses.Rwg.rfPulseExpr | `CatSeq.Pulses.Rwg.rfGatePulse
  | `CatSeq.Pulses.Rwg.rampMultiTone | `CatSeq.CompileM.withRfGate
  | `CatSeq.Pulses.Rwg.rampBankAmp | `CatSeq.Pulses.Rwg.updateBankTones
  | `CatSeq.Pulses.Rwg.rfOnBank | `CatSeq.Pulses.Rwg.rfOffBank
  | `CatSeq.Source.ControlSummary.followedBy | `CatSeq.Source.ControlSummary.join
  | `CatSeq.Source.timingShape | `CatSeq.Source.Callable.timingShape
  | `CatSeq.UserOp.localCall | `CatSeq.Source.Invocation.duration | `CatSeq.Source.Invocation.execution
  | `CatSeq.UserOp.duration | `CatSeq.UserOp.execution
  | `CatSeq.timedEffect | `CatSeq.compoundDuration | `CatSeq.Entry.summary
  | `CatSeq.Source.Block.checkParallel
  | `CatSeq.CompileM.Parallel.sharedWrite | `CatSeq.CompileM.Parallel.pdmConflict
  | `CatSeq.Entry.firstBoundary | `RTMQ.IR.PortWindow | `RTMQ.Lowering.PortWindowJoin
  | `RTMQ.Lowering.PortCovers | `CatSeq.Source.Callable.countLoop | `CatSeq.RTDefinition.countLoop
  | `RTMQ.Assembly.callFunction | `Pipeline.RTMQ.Onboard.emitCall
  | `CatSeq.placeWrite | `RTMQ.PeriodicPlacement.boundarySlack
  | `CatSeq.requiresDriver | `CatSeq.Entry.queueEdges
  | `CatSeq.DeploymentPlan.setup | `CatSeq.DeploymentPlan.strip | `CatSeq.DeploymentPlan.calls
  | `CatSeq.DeploymentPlan.lowerInvocation | `CatSeq.DeploymentPlan.service
  | `CatSeq.Source.Island.gaps | `CatSeq.Source.Schedule.checkCarry
  | `CatSeq.CompileM.setDac | `CatSeq.CompileM.setRspControl | `CatSeq.CompileM.servoOp
  | `Conversion.CatSeqToRTMQ.Host.slot
  | `Pipeline.RTMQ.Onboard.gaps | `Pipeline.RTMQ.Host.gaps
  | `CatSeq.VerifiedArtifact | `CatSeq.compileVerified | `CatSeq.compileSeqVerified
  | `RTMQ.Lowering.compileRTFunc_sound | `RTMQ.Audit.anchor_compileRTFunc_sound => true
  | n => [`RTMQ.Lowering.IslandChecker.Scan, `CatSeq.CertifiedScan, `CatSeq.ScanTarget].any
      (·.isPrefixOf n)

#check_failure fun {r : RTMQ.IR.Rig} (_m : CatSeq.CompileM r Unit) =>
  (⟨_m,[],0⟩ : CatSeq.DeploymentPlan.Placed r)
#check_failure fun {r : RTMQ.IR.Rig} (_m : CatSeq.CompileM r Unit) (_a : CatSeq.DeploymentPlan.Placed r) =>
  {_a with primary := _m}
#check_failure fun {r : RTMQ.IR.Rig} (m : CatSeq.CompileM r Unit) (f : RTMQ.IR.BroadcastPlan r) =>
  CatSeq.compileWithResult f m

-- Rigid scheduling, structured entry analysis and builder queries share
-- the clock. Receiver shape selection belongs only to receiver compilation.
private def permittedConsumer (mod dep : Name) (caller : Name := .anonymous)
    (eliminator := false) : Bool :=
  match privateToUserName dep with
  | `CatSeq.CheckedTransition.checkMachine =>
    [`CatSeq.CheckedTransition.check,`CatSeq.CheckedTransition.checkFeedback,`CatSeq.TaskTable.registerWithResults,
     `CatSeq.DeploymentPlan.Prepared.checkSlots,`CatSeq.Bootstrap.prepare,
     `CatSeq.Bootstrap.prepared].contains caller
  | `CatSeq.Experiment.requireMaster =>
    [`CatSeq.TaskTable.registerWithResults,`CatSeq.DeploymentPlan.Prepared.checkSlots].contains caller
  | `CatSeq.DeploymentPlan.Placed.mk => mod == `Pipeline.RTMQ.Deployment.Placement
  | `RTMQ.IR.loadPair => mod == `RTMQ.Machine.Words || mod == `Pipeline.RTMQ.Onboard.Replay
  | `RTMQ.IR.loadImm =>
    ![`RTMQ.Controller.Loader, `RTMQ.Controller.Onboard, `Pipeline.RTMQ.Onboard.Replay,
      `Pipeline.RTMQ.Onboard.Layout, `RTMQ.Machine.Flex].contains mod
  | `CatSeq.Experiment.Run.mk | `CatSeq.Experiment.Package.mk | `CatSeq.Experiment.ScanProgram.mk =>
    mod == `Pipeline.RTMQ.Experiment.Run
  | `CatSeq.CheckedTransition.mk => mod == `Conversion.CatSeqToRTMQ.Indexed.Transition
  | `CatSeq.Source.Vocabulary.shell =>
    -- The inductive type's generated eliminators also mention this constructor.
    [`CatSeq.Source.Vocabulary.recOn, `CatSeq.Source.Vocabulary.ctorElimType,
     `CatSeq.Source.Vocabulary.ctorElim, `CatSeq.Source.Vocabulary.shell.elim,
     `CatSeq.Source.Vocabulary.casesOn, `CatSeq.ControllerUnit.compile,
     `CatSeq.Experiment.assemble].contains caller
  -- Pattern matchers mention constructors even when the caller cannot
  -- build one. Check Lean's own registration of the eliminator.
  | `CatSeq.Source.Transport.Fixed.wired | `CatSeq.Source.Transport.Fixed.compute
  | `CatSeq.Source.Transport.Fixed.periods | `CatSeq.Source.Transport.Fixed.imported
  | `CatSeq.Source.Transport.Fixed.projected | `CatSeq.Source.Transport.Fixed.localService
  | `CatSeq.Source.Transport.Fixed.external | `CatSeq.Source.Transport.Fixed.candidate
  | `CatSeq.Source.Transport.Fixed.active | `CatSeq.Source.Transport.Fixed.empty
  | `CatSeq.Source.Transport.Fixed.published | `CatSeq.Source.Transport.Registers.bind =>
    mod == `CatSeq.Analysis.Transport || eliminator
  | `CatSeq.Source.Transport.Variable.width =>
    mod == `CatSeq.Analysis.Transport.Width || eliminator
  -- Only the source summary, periodic recognition and transport matrix
  -- may split a raw invocation. Include generated sparse matchers.
  | `CatSeq.Source.Invocation.casesOn | `CatSeq.Source.Invocation.rec
  | `CatSeq.Source.Invocation.recOn | `CatSeq.Source.Invocation.ctorIdx
  | `CatSeq.Source.Invocation.ctorElim | `CatSeq.Source.Invocation.brecOn =>
    mod == `CatSeq.Dialect.Func.Callable || mod == `CatSeq.Analysis.Transport ||
      (mod == `CatSeq.Analysis.Execution && (`CatSeq.Source.Invocation.summary).isPrefixOf caller) ||
      (mod == `CatSeq.Analysis.Plan && ((`CatSeq.Source.ControlIR.realize).isPrefixOf caller ||
        (`CatSeq.Source.ControlIR.isPeriodic).isPrefixOf caller))
  | `CatSeq.Source.Invocation.summary | `CatSeq.Source.Invocation.Checked.mk =>
    mod == `CatSeq.Analysis.Execution
  | `CatSeq.Source.Invocation.bindContract =>
    mod == `CatSeq.DSL.MonadProgram || caller == `CatSeq.Entry.issue
  | `CatSeq.Source.Callable.localDuration | `CatSeq.Source.Callable.duration =>
    !(`Conversion.CatSeqToRTMQ.Control).isPrefixOf mod
  | `CatSeq.Source.CallPlan.Projected.mk | `CatSeq.Source.CallPlan.mk
  | `CatSeq.Source.CallPlan.fromSummary =>
    mod == `Conversion.CatSeqToRTMQ.Device.Call
  | `CatSeq.Source.CallPlan.projected => caller == `CatSeq.RTDefinition.issueFamily
  | `CatSeq.Source.CallPlan.remote => caller == `CatSeq.DeploymentPlan.Demand.abi
  | `CatSeq.Source.CallPlan.localFrame =>
    mod == `Conversion.CatSeqToRTMQ.Device.Call || caller == `CatSeq.Entry.LocalCall.Service.bind
  | `CatSeq.Source.CallPlan.width => caller == `CatSeq.Syscall.WidthCall.abi
  | `CatSeq.Source.Invocation.periods => !(`CatSeq.DSL).isPrefixOf mod
  | `CatSeq.Source.Block.exposedCuts | `CatSeq.Source.Block.epochs.go =>
    mod == `CatSeq.Analysis.Plan
  | `CatSeq.Source.place =>
    [`CatSeq.Source.Block.compile,`CatSeq.Source.checked].contains caller
  | `CatSeq.Source.ControlIR.counted | `CatSeq.Source.ControlIR.repeated =>
    mod == `CatSeq.Analysis.Plan
  | `CatSeq.Source.ControlIR.realize =>
    mod == `CatSeq.Analysis.Plan || mod == `CatSeq.DSL.Builder
  | `CatSeq.Source.ControlIR.Emitter.mk =>
    [`Conversion.CatSeqToRTMQ.Control.Walk, `Conversion.CatSeqToRTMQ.Control.Shell,
     `Pipeline.RTMQ.Experiment.Run, `Conversion.CatSeqToRTMQ.Control.Region].contains mod
  | `CatSeq.Source.ControlIR.Emitter.emitTree => mod == `Conversion.CatSeqToRTMQ.Control.Walk
  | `CatSeq.Source.ControlIR.Layout.readFlow => mod == `CatSeq.Analysis.LocalDataflow
  | `CatSeq.Source.ControlIR.Stream.atom | `CatSeq.Source.ControlIR.FramePlan.mk
  | `CatSeq.Source.ControlIR.Layout.group | `CatSeq.Source.ControlIR.Layout.omit
  | `CatSeq.Source.ControlIR.operational => mod == `CatSeq.Analysis.Plan
  | `CatSeq.Source.ControlIR.Region.shell =>
    [`Conversion.CatSeqToRTMQ.Control.Shell,`Pipeline.RTMQ.Experiment.Run].contains mod
  | `CatSeq.Source.ControlIR.Needs.localState
  | `CatSeq.Source.ControlIR.Layout.needs =>
    mod == `CatSeq.Analysis.Control || mod == `CatSeq.Analysis.Plan
  | `CatSeq.ProgramM.rigid =>
    [`Conversion.CatSeqToRTMQ.Indexed.Point,`Pipeline.RTMQ.Experiment].contains mod
  | `CatSeq.Source.Block.reference =>
    mod != `Pipeline.RTMQ.Experiment || [`CatSeq.Experiment.importsFor_exact,
      `CatSeq.Experiment.compiled,`CatSeq.Experiment.installed_occurrence].contains caller
  | `CatSeq.ProgramM.lowerRegion => mod != `Pipeline.RTMQ.Experiment
  | `CatSeq.ProgramM.lowerEpochs =>
    [`CatSeq.ProgramM.lowerRegion,`CatSeq.plan,`CatSeq.ProgramM.stream_eq].contains caller
  | `CatSeq.Source.ControlIR.layout
  | `CatSeq.Source.Block.requires | `CatSeq.Source.Block.loopObligations
  | `CatSeq.Source.ExitDemand.arm => mod == `CatSeq.Analysis.Control
  | `CatSeq.Source.Block.structuredClock =>
    mod == `CatSeq.Analysis.Control || mod == `CatSeq.Analysis.Plan
  | `CatSeq.Source.Block.analyze =>
    [`CatSeq.Analysis.Timing, `CatSeq.Analysis.Control, `CatSeq.DSL.Builder].contains mod
  | `CatSeq.DeploymentPlan.linear => mod == `Pipeline.RTMQ.Deployment.Receiver
  -- ADR 28. Restrict lowering decisions to their owners.
  | `CatSeq.Source.Block.schedule =>
    [`CatSeq.Analysis.Timing, `CatSeq.Analysis.Control].contains mod
  | `CatSeq.Entry.needs =>
    [`Conversion.CatSeqToRTMQ.Control.Entry, `Pipeline.RTMQ.Domain].contains mod
  | `CatSeq.Source.Block.Occurrences.choice =>
    -- Dependent elimination mentions the matched constructor in the
    -- generated worker and matcher of each occurrence fold.
    mod == `CatSeq.Analysis.Timing ||
      [`CatSeq.Source.projectOrder._f, `CatSeq.Source.projectOrder.match_15,
       `CatSeq.Source.CallDeadlines.casesOn, `CatSeq.Source.CallDeadlines.recOn,
       `CatSeq.Source.CallDeadlines.below.casesOn, `CatSeq.Source.projectOrder._sunfold,
       `CatSeq.Source.projectOrder._unsafe_rec,
       `CatSeq.ProgramM.consume._f, `CatSeq.ProgramM.consume.match_3,
       `CatSeq.Entry.issueOrder._f, `CatSeq.Entry.issueOrder.match_3].contains caller
  | `CatSeq.Source.ControlIR.Timed.mk | `CatSeq.Source.ControlIR.Region.mk =>
    mod == `CatSeq.Analysis.Control
  | `CatSeq.Entry.prepare =>
    [`Conversion.CatSeqToRTMQ.Control.Entry, `Pipeline.RTMQ.Domain].contains mod
  | `RTMQ.Lowering.IslandScheduler.schedulePrefix =>
    [`RTMQ.Conversion.ScheduleToMachine.IslandScheduler, `Conversion.CatSeqToRTMQ.Control.Timed].contains mod
  | `CatSeq.Entry.LocalCall.Service.emit =>
    [`Conversion.CatSeqToRTMQ.Control.Entry, `Conversion.CatSeqToRTMQ.Control.Timed,
     `Conversion.CatSeqToRTMQ.Control.LocalCall].contains mod
  | `CatSeq.Entry.issueTimed => mod == `Conversion.CatSeqToRTMQ.Control.Region
  | `CatSeq.Source.Op.run => caller == `CatSeq.ProgramM.dispatch
  | `CatSeq.ProgramM.dispatch => (`CatSeq.ProgramM.Issues).isPrefixOf caller ||
      [`CatSeq.ProgramM.consume._f,`CatSeq.ProgramM.consume._sunfold,
       `CatSeq.ProgramM.consume._unsafe_rec,`CatSeq.Entry.placeSpan].contains caller
  | `CatSeq.CaptureRole.select => [`CatSeq.RTDefinition.materialize,`CatSeq.CaptureRole.forward].contains caller
  | `CatSeq.CaptureRole.forward => [`CatSeq.Source.Op.run,
      `CatSeq.Source.BoardSelection.selectOne].contains caller
  | `CatSeq.RtCommand.emit => caller == `CatSeq.RTDefinition.materialize
  | `CatSeq.CaptureRole.Valid.anchor | `CatSeq.CaptureRole.Valid.issueNow =>
    mod == `Conversion.CatSeqToRTMQ.Device.CaptureRole
  | `CatSeq.SubM.LocalRf.anchor => caller == `CatSeq.captureTone
  | `CatSeq.captureTone => caller == `CatSeq.emitTone
  | `CatSeq.emitTone => caller == `CatSeq.RtCommand.emit
  | `CatSeq.Source.Draft.pack => mod == `Conversion.CatSeqToRTMQ.Host.Island
  | `CatSeq.Source.boardWrites | `CatSeq.Source.BoardSelection.selectAll
  | `CatSeq.Source.BoardSelection.capture | `CatSeq.Source.BoardSelection.gate
  | `CatSeq.Source.BoardSelection.commit | `CatSeq.Source.BoardSelection.emit | `CatSeq.Source.BoardSelection.sparse => mod == `Conversion.CatSeqToRTMQ.Schedule.Projection
  -- ADR 26. Check the target operation, independent of caller names.
  | `CatSeq.Source.Builder.normalize =>
    [`CatSeq.DSL.Builder, `CatSeq.DSL.MonadProgram].contains mod
  -- ADR 27. Delivery consumes plans and intervals. It cannot select
  -- captures, reschedule the board or read unplaced source packets.
  | `CatSeq.Source.Schedule.mk => mod == `Conversion.CatSeqToRTMQ.Host.Schedule
  | `CatSeq.Source.Ordinary.mk => mod == `Conversion.CatSeqToRTMQ.Device.Ordinary
  | `CatSeq.Source.Op.projectOrdinary =>
    [`Conversion.CatSeqToRTMQ.Indexed.Output, `Conversion.CatSeqToRTMQ.Schedule.Projection].contains mod
  | `CatSeq.RfChan.checkOrders =>
    [`CatSeq.RfChan.checkControls,`CatSeq.Source.compileLinear].contains caller
  | `CatSeq.RfChan.checkControls =>
    [`CatSeq.CompileM.stageTone,`CatSeq.SubM.LocalRf.stage].contains caller
  | `CatSeq.axisReload => mod == `Conversion.CatSeqToRTMQ.Device.Shadow
  | `CatSeq.captureControl => mod == `Conversion.CatSeqToRTMQ.Device.Shadow
  | `CatSeq.SbgAxis.join => caller == `CatSeq.SbgFrame.join
  | `CatSeq.SbgFrame.join =>
    [`CatSeq.SbgShadow.join,`CatSeq.FunctionOperands.join].contains caller
  | `CatSeq.SbgAxis.record =>
    [`CatSeq.SbgAxis.step,`CatSeq.SbgShadow.rawAxes,`CatSeq.Source.Capture.axis,`CatSeq.Source.RF.record].contains caller
  | `CatSeq.SbgAxis.loaded =>
    [`CatSeq.SbgAxis.record,`CatSeq.SbgShadow.agrees].contains caller
  | `CatSeq.SbgShadow.agrees | `CatSeq.SbgShadow.stage => caller == `CatSeq.CompileM.stageTone
  | `CatSeq.SbgShadow.promote => caller == `CatSeq.CompileM.promote
  | `CatSeq.ProgramM.lower | `CatSeq.Source.Build.add | `CatSeq.CommandLink.send =>
    ![`Pipeline.RTMQ.Deployment.Placement,`Conversion.CatSeqToRTMQ.Indexed.Lifecycle].contains mod
  | `RTMQ.Lowering.compileRTFunc =>
    ![`Conversion.CatSeqToRTMQ.Indexed.Invocation,`Conversion.CatSeqToRTMQ.Func.RTProjection].contains mod
  | `RTMQ.Lowering.allocStmt => mod != `RTMQ.Conversion.FuncToMachine.PeriodicPlacement ||
    caller == `RTMQ.PeriodicPlacement.issues
  | `CatSeq.Pending.follow =>
    [`CatSeq.CompileM.ordinary,`CatSeq.CompileM.writePdm].contains caller
  | `RTMQ.Assembly.fillLoopGaps => caller == `CatSeq.Entry.countedFooter
  | `RTMQ.Placement.emit => caller == `CatSeq.RTDefinition.placeRegion
  | `RTMQ.Placement.allocate =>
    caller == `RTMQ.Placement.emit
  | `RTMQ.Placement.charge => mod == `Conversion.CatSeqToRTMQ.Func.RTProjection ||
    caller == `RTMQ.Placement.charge._sunfold
  | `RTMQ.Placement.schedule => caller == `RTMQ.Placement.emit
  | `CatSeq.RTDefinition.Series.rows => caller == `CatSeq.RTDefinition.specialize
  | `RTMQ.PeriodicPlacement.foldPeriods | `RTMQ.PeriodicPlacement.measure =>
    caller == `CatSeq.RTDefinition.registerCounted
  | `CatSeq.RTDefinition.PreparedSlice.place =>
    [`CatSeq.RTDefinition.specialize,`CatSeq.RTDefinition.compilePure,
     `CatSeq.Source.Continuation.library,`CatSeq.Entry.placeSpan].contains caller
  | `CatSeq.TimedOp.Span.add =>
    [`Conversion.CatSeqToRTMQ.Device.Timed,`Conversion.CatSeqToRTMQ.Indexed.Island,
     `Conversion.CatSeqToRTMQ.Func.RTProjection].contains mod
  | `CatSeq.Source.Tone.parkable =>
    [`CatSeq.CompileM.rebindParked,`CatSeq.Source.BoardSelection.parking].contains caller
  | `CatSeq.SbgAxis.operands =>
    [`Conversion.CatSeqToRTMQ.Device.LocalSequence, `Conversion.CatSeqToRTMQ.Device.RampStop].contains mod
  | `CatSeq.SbgAxis.step => caller == `CatSeq.Source.Capture.reload ||
    [`Conversion.CatSeqToRTMQ.Device.Shadow, `Conversion.CatSeqToRTMQ.Device.LocalSequence,
     `Conversion.CatSeqToRTMQ.Device.RampStop].contains mod
  | `CatSeq.SbgAxis.resolve =>
    [`Conversion.CatSeqToRTMQ.Device.Shadow,
     `Conversion.CatSeqToRTMQ.Indexed.Rwg, `Conversion.CatSeqToRTMQ.Schedule.RF].contains mod
  | `CatSeq.Source.Capture.reload => mod == `Conversion.CatSeqToRTMQ.Schedule.RF
  | `CatSeq.Source.Capture.after => mod == `Conversion.CatSeqToRTMQ.Schedule.Projection
  | `CatSeq.CompileM.LocalService.extract => mod == `Conversion.CatSeqToRTMQ.Indexed.Program
  | `CatSeq.CompileM.LocalService.mk | `RTMQ.Observation.compileEffect =>
    mod == `Conversion.CatSeqToRTMQ.Indexed.State
  | `CatSeq.RTDefinition.prepareSlice | `CatSeq.RTDefinition.placeRegion =>
    caller == `CatSeq.RTDefinition.PreparedSlice.place
  | `RTMQ.Assembly.ArithmeticFunction.mk =>
    caller == `RTMQ.Assembly.call || (mod == `RTMQ.Assembly.Builder &&
      (`RTMQ.Assembly.ArithmeticFunction).isPrefixOf caller)
  | `RTMQ.Assembly.registerCall =>
    [`RTMQ.Assembly.call,`CatSeq.Entry.LocalCall.issueGroup].contains caller
  | `CatSeq.Source.certifyPulse => caller == `CatSeq.Source.reservations
  | `CatSeq.Source.Reservation.invoke =>
    caller == `CatSeq.Source.reservations || eliminator ||
      [`CatSeq.Source.Reservation.recOn,`CatSeq.Source.Reservation.ctorElim,
       `CatSeq.Source.Reservation.ctorElimType,`CatSeq.Source.Reservation.casesOn,
       `CatSeq.Source.Reservation.invoke.noConfusion].contains caller
  | `CatSeq.Syscall.WidthCall.linked => caller == `Pipeline.RTMQ.Onboard.linkPulse
  | `CatSeq.Source.MasterPulse.window =>
    [`Conversion.CatSeqToRTMQ.Device.WidthCall, `Conversion.CatSeqToRTMQ.Indexed.Invocation].contains mod
  | `Conversion.CatSeqToRTMQ.Host.lowerRow | `Conversion.CatSeqToRTMQ.Host.lowerCapture | `CatSeq.Source.FetchGap.mk
  | `CatSeq.Source.FetchStream.mk => mod == `Conversion.CatSeqToRTMQ.Host.Island
  | `RTMQ.Lowering.IslandScheduler.pack =>
    [`RTMQ.Conversion.ScheduleToMachine.LocalPlacement, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler].contains mod
  | `RTMQ.Lowering.IslandScheduler.reserveIssues | `RTMQ.Lowering.IslandScheduler.scheduleTone
  | `RTMQ.Lowering.IslandScheduler.schedulePeripheral | `RTMQ.Lowering.IslandScheduler.packOne
  | `RTMQ.Lowering.IslandScheduler.Plan.prepare => mod == `RTMQ.Conversion.ScheduleToMachine.IslandScheduler
  | `RTMQ.Lowering.IslandScheduler.packBoard =>
    [`Conversion.CatSeqToRTMQ.Host.Island, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler].contains mod
  | `CatSeq.Source.Packet.setup =>
    [`Conversion.CatSeqToRTMQ.Host.Island, `Pipeline.RTMQ.Host.Layout].contains mod
  | `CatSeq.Source.Packet.work =>
    [`Conversion.CatSeqToRTMQ.Host.Island, `Pipeline.RTMQ.Onboard.Layout].contains mod ||
    -- Proof relations now mention the packet directly. Restrict the
    -- additional readers to Lean's generated eliminators.
    ([`Pipeline.RTMQ.Onboard.Rows, `Pipeline.RTMQ.Onboard.Execution].contains mod &&
      [`Pipeline.RTMQ.Onboard.Staged, `Pipeline.RTMQ.Onboard.Body,
       `Pipeline.RTMQ.Onboard.Actions].any fun n =>
        [n ++ `casesOn,n ++ `recOn,n ++ `below.casesOn].contains caller)
  | `CatSeq.Source.Island.stream =>
    [`Pipeline.RTMQ.Host.Layout, `Pipeline.RTMQ.Onboard.Layout].contains mod
  | `CatSeq.Source.Island.boards | `CatSeq.Source.Island.reservations =>
    ![`Pipeline.RTMQ.Host.Layout, `Pipeline.RTMQ.Onboard.Layout, `Pipeline.RTMQ.Controller].contains mod
  | `CatSeq.TimedOp.mk => mod == `Conversion.CatSeqToRTMQ.Device.Timed
  | `CatSeq.TimedOp.Budget.envelope | `CatSeq.TimedOp.Budget.peripheral | `CatSeq.TimedOp.Budget.reserve =>
    caller == `CatSeq.TimedOp.Budget.board || [`Conversion.CatSeqToRTMQ.Device.Timed, `Conversion.CatSeqToRTMQ.Indexed.Island,
     `Conversion.CatSeqToRTMQ.Host.Island].contains mod
  | `CatSeq.Source.compileTone =>
    [`Conversion.CatSeqToRTMQ.Schedule.RF, `Conversion.CatSeqToRTMQ.Schedule.Projection].contains mod
  | `CatSeq.Source.ProjectedWrite.mk | `CatSeq.Source.compileLinear =>
    mod == `Conversion.CatSeqToRTMQ.Schedule.Projection
  | `CatSeq.Source.encodeWrites | `CatSeq.Source.Capture.concrete
  | `CatSeq.Source.Packet.mk | `CatSeq.Source.Island.mk | `CatSeq.Source.projectBoard =>
    mod == `Conversion.CatSeqToRTMQ.Host.Island
  | `CatSeq.Syscall.WidthCall.mk => mod == `Conversion.CatSeqToRTMQ.Device.WidthCall
  | `CatSeq.Syscall.WidthCall.ofTime =>
    [`Conversion.CatSeqToRTMQ.Schedule.Projection, `Pipeline.RTMQ.Parameters].contains mod
  | `RTMQ.Lowering.Barrier.startCost =>
    [`RTMQ.Lowering.Barrier.startBlocks, `CatSeq.Source.EventSource.controlStep].contains caller
  | `CatSeq.Source.EventSource.coherent =>
    [`Conversion.CatSeqToRTMQ.Host.Schedule, `Conversion.CatSeqToRTMQ.Indexed.Control,
     `Pipeline.RTMQ.Host.Layout].contains mod
  | `CatSeq.Entry.placeSpan => [`CatSeq.Entry.issuePending,`CatSeq.Entry.bindService].contains caller
  | `CatSeq.Source.projectFixed | `RTMQ.Lowering.LocalTiming.allocate =>
    !(`Conversion.CatSeqToRTMQ.Control).isPrefixOf mod || caller == `CatSeq.Entry.placeSpan
  | `CatSeq.Entry.emitRegion =>
    [`Conversion.CatSeqToRTMQ.Control.Entry, `Conversion.CatSeqToRTMQ.Control.Region].contains mod
  | `RTMQ.IR.Feedback.transfer => mod == `Conversion.CatSeqToRTMQ.Indexed.Output
  | `RTMQ.IR.Feedback.edgePlan =>
    [`Conversion.CatSeqToRTMQ.Indexed.Output,`Conversion.CatSeqToRTMQ.Indexed.Pulses,
     `Conversion.CatSeqToRTMQ.Func.Emit].contains mod
  | `CatSeq.CompileM.Internal.applyServo => caller == `CatSeq.CompileM.Internal.commitServo
  | `RTMQ.IR.ServoAnchor.checkedWrites => caller == `CatSeq.Servo.writes
  | `RTMQ.IR.ServoWrite.store =>
    [`RTMQ.Dialect.Board.Rsp, `Conversion.CatSeqToRTMQ.Device.Shadow].contains mod
  | `RTMQ.IR.applyServoWrites =>
    [`RTMQ.Dialect.Board.Rsp, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler,
     `Conversion.CatSeqToRTMQ.Device.Shadow].contains mod
  | `CatSeq.Servo.writes =>
    [`CatSeq.Servo.resolve, `CatSeq.CompileM.ordinary].contains caller
  | `CatSeq.Servo.issue =>
    [`CatSeq.Servo.resolve, `CatSeq.Device.step].contains caller
  | `RTMQ.IR.ServoAnchor.transition =>
    [`RTMQ.Dialect.Board.Plan, `Conversion.CatSeqToRTMQ.Indexed.Invocation].contains mod
  | `RTMQ.IR.lowerBoardOp =>
    [`Conversion.CatSeqToRTMQ.Device.SubM, `Conversion.CatSeqToRTMQ.Host.Island,
     `Conversion.CatSeqToRTMQ.Indexed.Output,
     `RTMQ.Conversion.FuncToMachine.Allocate, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler,
     `RTMQ.Conversion.ScheduleToMachine.LocalPlacement].contains mod
  | `RTMQ.Lowering.Gap.useTimer =>
    [`RTMQ.Conversion.ScheduleToMachine.Wait, `RTMQ.Conversion.FuncToMachine.Allocate,
     `RTMQ.Conversion.ScheduleToMachine.IslandScheduler].contains mod
  | `RTMQ.Lowering.Gap.emit =>
    caller == `RTMQ.PeriodicPlacement.slice ||
    (mod == `RTMQ.Conversion.FuncToMachine.RegisterWrite && caller == `RTMQ.Lowering.RegisterWrite.code) ||
    [`RTMQ.Conversion.ScheduleToMachine.IslandScheduler, `RTMQ.Conversion.FuncToMachine.Diamond,
     `RTMQ.Conversion.ControlToMachine.Barrier, `Pipeline.RTMQ.Host.Layout,
     `Pipeline.RTMQ.Onboard.Layout].contains mod ||
    -- The static relation mentions the exact gap in the block equality.
    -- Only Lean's three generated eliminators expose that type in a body.
    (mod == `Pipeline.RTMQ.Experiment &&
      [`CatSeq.Experiment.Placed.recOn, `CatSeq.Experiment.Placed.below.casesOn,
       `CatSeq.Experiment.Placed.casesOn].contains caller)
  | `RTMQ.Lowering.timWait | `RTMQ.Lowering.linearWait =>
    [`RTMQ.Conversion.ScheduleToMachine.Wait, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler,
     `RTMQ.Conversion.FuncToMachine.Diamond, `RTMQ.Conversion.FuncToMachine.Allocate,
     `RTMQ.Conversion.ProgramToMachine.ProgramCFG].contains mod ||
    (dep == `RTMQ.Lowering.linearWait &&
      [`RTMQ.Assembly.ClockData, `RTMQ.Conversion.FuncToMachine.DataCache,
       `RTMQ.Conversion.FuncToMachine.Periodic, `RTMQ.Conversion.FuncToMachine.RTFuncCompiler,
       `RTMQ.Conversion.ProgramToMachine.RTProgramCompiler].contains mod)
  | `RTMQ.IR.RigidIsland.mk =>
    [`RTMQ.Dialect.Schedule.RigidIsland, `Conversion.CatSeqToRTMQ.Indexed.Control,
     `Conversion.CatSeqToRTMQ.Indexed.Island, `Conversion.CatSeqToRTMQ.Indexed.Transition].contains mod
  | `RTMQ.Lowering.LinkBlock.mk =>
    [`Pipeline.RTMQ.Experiment.Run, `Pipeline.RTMQ.Experiment, `Pipeline.RTMQ.Host.Link,
     `Pipeline.RTMQ.Onboard, `Pipeline.RTMQ.Onboard.Layout,
     `RTMQ.Assembly.Arithmetic, `RTMQ.Assembly.Builder, `RTMQ.Assembly.Control,
     `RTMQ.Controller.Dispatch, `RTMQ.Conversion.ControlToMachine.Barrier,
     `RTMQ.Conversion.FragmentToMachine.Link, `RTMQ.Conversion.FuncToMachine.Diamond,
     `RTMQ.Conversion.FuncToMachine.Periodic, `RTMQ.Conversion.FuncToMachine.RTFuncCompiler,
     `RTMQ.Conversion.ProgramToMachine.ProgramCFG, `RTMQ.Conversion.ScheduleToMachine.IslandScheduler,
     `RTMQ.Linking.Linker].contains mod
  | `RTMQ.Lowering.ProgramCFG.Body.mk => mod == `RTMQ.Conversion.ProgramToMachine.ProgramCFG
  | `RTMQ.Lowering.IslandScheduler.Scheduled.mk | `RTMQ.Lowering.IslandScheduler.Plan.mk =>
    mod == `RTMQ.Conversion.ScheduleToMachine.IslandScheduler
  | `Pipeline.RTMQ.Onboard.Plan.mk => mod == `Pipeline.RTMQ.Onboard.Layout
  | `Pipeline.RTMQ.Onboard.linkPulse => caller == `Pipeline.RTMQ.Onboard.placeRow
  | `Pipeline.RTMQ.Host.Part.mk =>
    [`Pipeline.RTMQ.Host.Layout, `Pipeline.RTMQ.Host.Link].contains mod
  | `CatSeq.Experiment.Object.mk => mod == `Pipeline.RTMQ.Experiment
  | `RTMQ.Assembly.Object.mk =>
    [`RTMQ.Assembly.Arithmetic, `Conversion.CatSeqToRTMQ.Control.Shell,
     `Pipeline.RTMQ.Experiment.Run].contains mod
  | `CatSeq.TimedOp.project =>
    [`Conversion.CatSeqToRTMQ.Device.Timed, `Conversion.CatSeqToRTMQ.Indexed.Island,
     `Conversion.CatSeqToRTMQ.Func.Call, `Conversion.CatSeqToRTMQ.Schedule.Projection].contains mod
  | `CatSeq.Source.WordMaterializer.Plan.binary | `CatSeq.Source.WordMaterializer.Plan.select
  | `CatSeq.Source.WordMaterializer.Plan.literal | `CatSeq.Source.WordMaterializer.Plan.argument
  | `CatSeq.Source.WordMaterializer.Plan.result =>
    mod == `Conversion.CatSeqToRTMQ.Device.Operand || eliminator ||
    -- Structural recursors mention every constructor when matching a plan.
    (mod == `Conversion.CatSeqToRTMQ.Func.Call && caller == `CatSeq.Source.transport._f) ||
    (mod == `Conversion.CatSeqToRTMQ.Control.Region && caller == `CatSeq.Entry.allocateWord._f)
  | `RTMQ.IR.RtExpr.Frame.pureBlock | `RTMQ.IR.RtExpr.lowerWith =>
    mod == `Conversion.CatSeqToRTMQ.Func.Operands || caller == `CatSeq.RTDefinition.prepareSlice
  | `RTMQ.Lowering.RegisterWrite.code =>
    [`RTMQ.Conversion.FuncToMachine.RegisterWrite,`RTMQ.Conversion.FuncToMachine.Allocate,
      `RTMQ.Conversion.FuncToMachine.LocalTiming,`RTMQ.Assembly.Builder].contains mod
  | `CatSeq.Source.WordMaterializer.project =>
    [`Conversion.CatSeqToRTMQ.Device.Operand, `Conversion.CatSeqToRTMQ.Control.Region,
     `Conversion.CatSeqToRTMQ.Func.Call].contains mod
  | `RTMQ.IR.mergeOps =>
    [`RTMQ.Dialect.Board.Merge, `Conversion.CatSeqToRTMQ.Device.Timed].contains mod
  | `CatSeq.CompileM.runContract =>
    [`CatSeq.CompileM.runLocalSubroutine, `CatSeq.CompileM.runIsoSubroutine,
     `CatSeq.CompileM.publishedContract].contains caller
  | `CatSeq.CompileM.runLocalSubroutine => caller == `CatSeq.RTDefinition.issueFamily
  | `CatSeq.RTDefinition.Member.mk => mod == `Conversion.CatSeqToRTMQ.Indexed.Invocation ||
    (mod == `Conversion.CatSeqToRTMQ.Indexed.State && (`CatSeq.RTDefinition.Member).isPrefixOf caller)
  | `CatSeq.PdmNeeds.inheritCold => mod == `Conversion.CatSeqToRTMQ.Device.Resolution
  | `CatSeq.PdmNeeds.accepts => mod == `Conversion.CatSeqToRTMQ.Device.Shadow
  | `CatSeq.RigShadow.retryPdm =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow || caller == `CatSeq.CompileM.repeatUntil
  | `CatSeq.RfUses.depend =>
    [`CatSeq.CompileM.flushIsland, `CatSeq.CompileM.hotPort, `CatSeq.Pulses.Rwg.pulseEntry].contains caller
  | `CatSeq.RfUses.called => caller == `CatSeq.CompileM.runContract || caller == `CatSeq.RfUses.opaque_single
  | `CatSeq.Wiring.join =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow || mod == `Conversion.CatSeqToRTMQ.Control.Region
  | `CatSeq.RfClaims.wiringAtJoin | `CatSeq.RfUses.accessed | `CatSeq.RfClaims.accepts =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow
  | `CatSeq.RfClaims.strongest =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow || caller == `CatSeq.CompileM.protectRf
  | `CatSeq.Wiring.generator =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow || caller == `Pipeline.RTMQ.Point.gated
  | `CatSeq.Wiring.port =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow || caller == `CatSeq.CompileM.writePdm
  | `CatSeq.RfRequest.function =>
    mod == `Conversion.CatSeqToRTMQ.Func.Call || mod == `Conversion.CatSeqToRTMQ.Indexed.Invocation
  | `CatSeq.EndpointHistory.admitEdge | `CatSeq.Wiring.claim =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow
  | `CatSeq.checkAccess =>
    mod == `Conversion.CatSeqToRTMQ.Device.Shadow ||
      [`CatSeq.CompileM.wire, `CatSeq.CompileM.wire_ok, `CatSeq.CompileM.setPdm_issued].contains caller
  | `CatSeq.Device.State.stage | `CatSeq.Device.State.capture | `CatSeq.Device.State.writePdm
  | `CatSeq.Servo.resolve =>
    [`Conversion.CatSeqToRTMQ.Device.Resolution, `Conversion.CatSeqToRTMQ.Device.SubM].contains mod
  | `CatSeq.Device.Row.mk =>
    [`Conversion.CatSeqToRTMQ.Device.Resolution, `Conversion.CatSeqToRTMQ.Indexed.Island,
     `Conversion.CatSeqToRTMQ.Schedule.Projection, `Conversion.CatSeqToRTMQ.Func.RTProjection].contains mod
  | `CatSeq.Device.step | `CatSeq.Device.stepRwg | `CatSeq.Device.execute
  | `CatSeq.Device.arrange | `CatSeq.Device.History.next
  | `CatSeq.Device.combine | `CatSeq.Device.State.captured
  | `CatSeq.Device.Resolved.mk | `CatSeq.TimedOp.releaseOwner
  | `CatSeq.SbgLatch.afterCall | `CatSeq.SbgLatch.merge | `CatSeq.SbgLatch.covers | `CatSeq.SbgLatch.blocks =>
    [`Conversion.CatSeqToRTMQ.Device.Shadow, `Conversion.CatSeqToRTMQ.Device.Resolution].contains mod
  | `RTMQ.IR.ToneSpec.callWitness =>
    [`RTMQ.Conversion.ScheduleToMachine.LocalPlacement,`RTMQ.Conversion.FuncToMachine.Allocate].contains mod
  | `RTMQ.Lowering.consumePhase | `RTMQ.Lowering.SummaryState.aluPhase
  | `RTMQ.Lowering.phaseEdit | `RTMQ.Lowering.phaseAfter => mod == `RTMQ.Analysis.CallSummary
  | `CatSeq.SbgBuffer.capture => mod == `Conversion.CatSeqToRTMQ.Device.Resolution
  | `CatSeq.Device.resolve =>
    [`Conversion.CatSeqToRTMQ.Indexed.Island, `Conversion.CatSeqToRTMQ.Schedule.Projection,
     `Conversion.CatSeqToRTMQ.Func.RTProjection].contains mod
  | `CatSeq.TimedOp.merge =>
    [`Conversion.CatSeqToRTMQ.Device.Resolution,
     `Conversion.CatSeqToRTMQ.Indexed.Output].contains mod
  | `CatSeq.Source.LinearTarget.resolve =>
    [`CatSeq.Dialect.Device.Operation,`CatSeq.Analysis.StateTransfer,
     `Conversion.CatSeqToRTMQ.Indexed.Ramp,`Conversion.CatSeqToRTMQ.Func.Emit].contains mod
  | `CatSeq.Linear.select =>
    [`Conversion.CatSeqToRTMQ.Device.Linear, `Conversion.CatSeqToRTMQ.Device.Expansion,
     `Conversion.CatSeqToRTMQ.Device.LocalSequence, `Conversion.CatSeqToRTMQ.Schedule.RF].contains mod
  | `CatSeq.Source.Facts.captureInput => mod == `Conversion.CatSeqToRTMQ.Schedule.Projection
  | `CatSeq.Source.Facts.closed =>
    [`Conversion.CatSeqToRTMQ.Schedule.Projection,`Conversion.CatSeqToRTMQ.Func.Call].contains mod
  | `CatSeq.OutputMode.constantAxes => caller == `CatSeq.SbgLatch.ofMode
  | `CatSeq.OutputMode.polynomial | `CatSeq.RfUses.hull => caller == `CatSeq.Expansion.polynomial
  | `CatSeq.Expansion.polynomial => caller == `CatSeq.CompileM.stagePoly
  | `CatSeq.Expansion.reset => caller == `CatSeq.resetRf
  | `CatSeq.Expansion.stops => caller == `CatSeq.Pulses.Rwg.piecewiseBankRamp
  | `CatSeq.Expansion.grid => caller == `CatSeq.Pulses.Rwg.setBankGrid
  | `CatSeq.Source.gridLanes =>
    [`CatSeq.Compound.execution,`CatSeq.Pulses.Rwg.setBankGrid].contains caller
  | `CatSeq.Expansion.sweep => caller == `CatSeq.CompileM.SampledRamp.run
  | `CatSeq.RigShadow.keepsUnused => caller == `CatSeq.CompileM.repeatUntil
  | `CatSeq.SymbolicTone.input => mod == `Conversion.CatSeqToRTMQ.Device.LocalSequence
  | `CatSeq.Source.Op.resolveEntry =>
    [`CatSeq.Analysis.StateTransfer,`Conversion.CatSeqToRTMQ.Func.Call].contains mod
  | `CatSeq.Source.carrierId => [`CatSeq.CaptureRole.lane,`CatSeq.SbgShadow.read,
      `CatSeq.SbgShadow.stage,`CatSeq.Source.Op.run].contains caller ||
    [`CatSeq.Analysis.StateTransfer,`Conversion.CatSeqToRTMQ.Host.Requests].contains mod
  | `CatSeq.Source.Patch.resolve =>
    [`CatSeq.Dialect.Device.Operation,`CatSeq.Analysis.StateTransfer].contains mod
  | `CatSeq.Source.Op.transfer =>
    -- resolveEntry carries an equality to the exact transfer in its type.
    [`CatSeq.Source.applyEdit,`CatSeq.CaptureRole.blocks].contains caller ||
    (mod == `CatSeq.Analysis.StateTransfer &&
      (caller == `CatSeq.Source.Op.resolveEntry ||
       ((eliminator || caller == caller.getPrefix.str "splitter") &&
        (`CatSeq.Source.Op.resolveEntry).isPrefixOf caller))) ||
    [`Conversion.CatSeqToRTMQ.Schedule.Projection,`Conversion.CatSeqToRTMQ.Func.Call].contains mod
  | `CatSeq.RTDefinition.interleave => caller == `CatSeq.RTDefinition.resolvePackets
  | `CatSeq.Source.applyEdit => caller == `CatSeq.SbgShadow.edit
  | `CatSeq.SbgShadow.edit => caller == `CatSeq.CompileM.patched
  | `CatSeq.SbgShadow.needsCapture => caller == `CatSeq.CompileM.changed
  | `CatSeq.Source.needsCapture => [`CatSeq.SbgShadow.needsCapture,`CatSeq.Source.Tone.dirty].contains caller
  | `CatSeq.RegionRows.events =>
    [`Conversion.CatSeqToRTMQ.Func.Call,`Conversion.CatSeqToRTMQ.Func.Regions].contains mod ||
      [`CatSeq.RTDefinition.registerPure,`CatSeq.RTDefinition.prepareSlice,`CatSeq.Source.Continuation.library,
       `RTMQ.Assembly.call].contains caller
  | `CatSeq.RtAction.mk =>
    mod == `Conversion.CatSeqToRTMQ.Func.Regions || caller == `CatSeq.Source.action
  | `CatSeq.RtAction.keep =>
    [`Conversion.CatSeqToRTMQ.Func.Regions,`Conversion.CatSeqToRTMQ.Func.Call].contains mod
  | _ => !retired dep

#guard permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.Projection `CatSeq.Source.compileLinear
#guard permittedConsumer `Pipeline.RTMQ.Onboard.Layout `RTMQ.Lowering.Gap.emit
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `RTMQ.Lowering.Gap.emit `CatSeq.Experiment.compile)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `RTMQ.Lowering.linearWait)
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `RTMQ.IR.lowerBoardOp)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `CatSeq.Source.projectBoard)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `RTMQ.IR.RigidIsland.mk)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.New `RTMQ.Lowering.LinkBlock.mk)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `CatSeq.Source.compileLinear)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.New `CatSeq.Entry.placeSpan)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.RTDefinition.PreparedSlice.place
  `CatSeq.Entry.bindService)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Source.projectFixed
  `CatSeq.Entry.bindService)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `RTMQ.Lowering.LocalTiming.allocate
  `CatSeq.Entry.bindService)
#guard !(permittedConsumer `Pipeline.RTMQ.Host.Layout
  (mkPrivateNameCore `Pipeline.RTMQ.Onboard.Layout `Pipeline.RTMQ.Onboard.Plan.mk))
#guard retired (mkPrivateNameCore `Pipeline.RTMQ.Onboard.Layout `Pipeline.RTMQ.Onboard.outline)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `CatSeq.TimedOp.project)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard `CatSeq.Source.WordMaterializer.project)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `CatSeq.Source.WordMaterializer.Plan.binary)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `RTMQ.IR.RtExpr.lowerWith)
#guard !(permittedConsumer `Pipeline.RTMQ.Host.Layout `RTMQ.Lowering.RegisterWrite.code)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Island `RTMQ.IR.mergeOps)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `RTMQ.IR.mergeOps)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Rwg `CatSeq.OutputMode.constantAxes)
#guard !(permittedConsumer `Pipeline.RTMQ.Host `CatSeq.Source.Facts.captureInput)
#guard !(permittedConsumer `Pipeline.RTMQ.Host `CatSeq.Source.Op.transfer)
#guard retired (mkPrivateNameCore `CatSeq.Analysis.Callable `CatSeq.Source.timingShape)
#guard retired (mkPrivateNameCore `CatSeq.Dialect.Param.Schema `CatSeq.Template.covers)
#guard retired `CatSeq.CertifiedScan.Full.certified
#guard retired `RTMQ.Lowering.IslandChecker.Scan.lockstep
#guard retired `CatSeq.ScanTarget.Request
#guard retired `CatSeq.VerifiedArtifact
#guard !retired `CatSeq.LinkedArtifact
#guard !(permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.requiresDriver)
#guard !(permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Source.Block.analyze)
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Placement `CatSeq.DeploymentPlan.linear)

#guard !(permittedConsumer `Pipeline.RTMQ.Host.Layout `CatSeq.Source.Island.boards)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `CatSeq.Source.Packet.setup)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `CatSeq.Source.Island.reservations)
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `CatSeq.Source.Packet.setup)
#guard !(permittedConsumer `Pipeline.RTMQ.Host.New `RTMQ.Lowering.IslandScheduler.packBoard)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Rwg `CatSeq.axisReload)
#guard !(permittedConsumer `Pipeline.RTMQ.NewBinder `CatSeq.Source.Op.projectOrdinary)

#guard retired `CatSeq.Entry.placement
#guard retired `CatSeq.Entry.Placement.mk
#guard permittedConsumer `CatSeq.Analysis.Control `CatSeq.Source.Block.schedule
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Point `CatSeq.Source.Block.schedule)
#guard retired `CatSeq.Primary.Flow
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `CatSeq.Experiment.Package.mk)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment.Run `CatSeq.CheckedTransition.mk)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Source.Invocation.bindContract
  `CatSeq.Entry.bindService)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Source.Callable.localDuration)
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Table `CatSeq.Source.CallPlan.Projected.mk)
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Table `CatSeq.Source.Transport.Fixed.published)
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Resolve `CatSeq.Source.Transport.Fixed.empty)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation
  `CatSeq.Source.Transport.Fixed.periods `CatSeq.Source.Invocation.issue.match_1)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Source.Transport.Registers.bind)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.WidthCall `CatSeq.Source.Transport.Variable.width)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `CatSeq.Source.Invocation.casesOn)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation
  `CatSeq.Source.Invocation.ctorIdx `CatSeq.Source.Invocation.issue.match_1)
#guard !(permittedConsumer `CatSeq.Analysis.Plan `CatSeq.Source.Invocation.rec
  `CatSeq.Source.ControlIR.userNeeds._sparseCasesOn_1)
#guard retired `CatSeq.UserOp.localCall
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Table `CatSeq.Source.Invocation.summary)
#guard !(permittedConsumer `CatSeq.DSL.Entry `CatSeq.Source.Invocation.Checked.mk)
#guard !(permittedConsumer `CatSeq.DSL.Entry `CatSeq.Source.Invocation.periods)
#guard !(permittedConsumer `CatSeq.DSL.Entry `CatSeq.Source.ControlIR.realize)
#guard !(permittedConsumer `CatSeq.DSL.Builder `CatSeq.Source.Vocabulary.shell)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Point `CatSeq.Source.ControlIR.repeated)
#guard permittedConsumer `Conversion.CatSeqToRTMQ.Control.Shell `CatSeq.Source.ControlIR.Emitter.mk
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `CatSeq.Source.ControlIR.Emitter.mk)
#guard permittedConsumer `Conversion.CatSeqToRTMQ.Control.Walk `CatSeq.Source.ControlIR.Emitter.emitTree
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Shell `CatSeq.Source.ControlIR.Emitter.emitTree)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Region `CatSeq.Source.ControlIR.Emitter.emitTree)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Region `CatSeq.Source.Block.requires)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment.Run `CatSeq.Source.Block.loopObligations)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Region `CatSeq.Source.ExitDemand.arm)
#guard permittedConsumer `CatSeq.Analysis.Control `CatSeq.Source.ControlIR.Region.mk
#guard permittedConsumer `CatSeq.Analysis.Control `CatSeq.Source.ControlIR.Timed.mk
#guard !(permittedConsumer `Pipeline.RTMQ.Domain
  (mkPrivateNameCore `CatSeq.Analysis.Control `CatSeq.Source.ControlIR.Region.mk))
#guard !(permittedConsumer `Pipeline.RTMQ.Domain
  (mkPrivateNameCore `CatSeq.Analysis.Control `CatSeq.Source.ControlIR.Timed.mk))
#guard retired `CatSeq.Deployment.driver
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Region `CatSeq.Entry.LocalCall.Service.emit)
#guard retired `CatSeq.Entry.abi
#guard !(permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Entry.abi)
#guard permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Entry.needs
#guard !(permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Source.ControlIR.Needs.localState `CatSeq.plan)
#guard !(permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Source.ControlIR.Stream.atom `CatSeq.plan)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Walk `CatSeq.Source.ControlIR.Layout.needs)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Walk `CatSeq.Source.ControlIR.Stream.atom)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Source.ControlIR.Region.shell)
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `CatSeq.Entry.needs)
#guard permittedConsumer `Pipeline.RTMQ.Domain `CatSeq.Entry.prepare
#guard !(permittedConsumer `Pipeline.RTMQ.Controller `CatSeq.Entry.prepare)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Control.Entry `CatSeq.Entry.issueTimed)
#guard !(permittedConsumer `Pipeline.RTMQ.Host.Layout `CatSeq.Source.Draft.pack)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Output `CatSeq.emitTone)
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Layout `CatSeq.Source.boardWrites)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `CatSeq.CompileM.LocalService.extract)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `CatSeq.Source.Block.reference `CatSeq.Experiment.compile)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `CatSeq.ProgramM.lowerRegion)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `RTMQ.Observation.compileEffect)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Program `CatSeq.CompileM.LocalService.mk)
#guard !(permittedConsumer `Pipeline.RTMQ.Experiment `CatSeq.RTDefinition.prepareSlice)
#guard retired `CatSeq.Source.regions
#guard retired `CatSeq.Source.Split
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Call `CatSeq.Source.Block.Occurrences.choice)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Control `CatSeq.Wiring.join)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Control `CatSeq.RTDefinition.Member.mk)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `CatSeq.CompileM.runLocalSubroutine)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Join `CatSeq.RfClaims.strongest)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.Projection `CatSeq.Wiring.generator)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Call `CatSeq.Wiring.port)
#guard retired `CatSeq.TtlHistory.admitEdge
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.Projection `CatSeq.checkAccess)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Call `CatSeq.Wiring.claim)
#guard retired `CatSeq.LocalShadow.mk
#guard retired `CatSeq.SubM.localOrder
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `CatSeq.RegionRows.events
  `CatSeq.RTDefinition.registerWired)
#guard !(permittedConsumer `Pipeline.RTMQ.Parameters `CatSeq.RegionRows.events `CatSeq.Syscall.project)
#guard retired `CatSeq.TonePatch.isEmpty
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.Projection `CatSeq.Source.LinearTarget.resolve)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.CaptureRole.Valid.anchor)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.RTProjection `CatSeq.SubM.LocalRf.anchor)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.Source.Op.resolveEntry)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `RTMQ.Lowering.compileRTFunc)
#guard !(permittedConsumer `RTMQ.Conversion.FuncToMachine.PeriodicPlacement `RTMQ.Lowering.allocStmt
  `RTMQ.PeriodicPlacement.selectCut)
#guard !(permittedConsumer `Pipeline.RTMQ.Deployment.Placement `CatSeq.ProgramM.lower)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Lifecycle `CatSeq.ProgramM.lower)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `RTMQ.Placement.charge)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Invocation `CatSeq.TimedOp.Span.add)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.LocalSequence `RTMQ.Placement.emit)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.LocalSequence `RTMQ.Placement.allocate)
#guard retired `CatSeq.SubM.LocalPatch.resolve
#guard retired `CatSeq.SubM.LocalRf.rampTo
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.LocalSequence `CatSeq.Source.Patch.resolve)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.Source.Patch.resolve)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Rwg `CatSeq.Source.applyEdit)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.Source.needsCapture)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.RtAction.keep)
#guard retired `CatSeq.SubM.stageAxis
#guard retired `CatSeq.SubState.explicitSlopes
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.RTProjection `CatSeq.SbgAxis.operands)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Program `RTMQ.Lowering.phaseEdit)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Control `CatSeq.SbgLatch.covers)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Ramp `CatSeq.OutputMode.polynomial)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Schedule.Projection `CatSeq.Expansion.sweep)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Host.Setup `CatSeq.RfChan.checkOrders)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `CatSeq.SbgAxis.step)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.SubM `CatSeq.SbgAxis.join)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Rwg `CatSeq.SbgShadow.promote)
#guard permittedConsumer `Conversion.CatSeqToRTMQ.Device.Resolution `CatSeq.Device.step
#guard !(permittedConsumer `Pipeline.RTMQ.Host.Layout `CatSeq.Device.step)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.LocalSequence `CatSeq.captureControl)
#guard !(permittedConsumer `RTMQ.Conversion.ScheduleToMachine.LocalPlacement `RTMQ.Lowering.IslandScheduler.scheduleTone)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.New `CatSeq.Device.State.capture)
#guard retired `RTMQ.Lowering.RelocTerm.indexedFar
#guard !retired `RTMQ.Lowering.RelocTerm.indexedAbs
#guard permittedConsumer `RTMQ.Assembly.Builder `RTMQ.IR.loadImm
#guard !(permittedConsumer `RTMQ.Controller.Loader `RTMQ.IR.loadImm)
#guard permittedConsumer `Pipeline.RTMQ.Onboard.Replay `RTMQ.IR.loadPair
#guard !(permittedConsumer `Pipeline.RTMQ.Onboard.Replay `RTMQ.IR.loadImm)
#guard retired `RTMQ.Observation.localEffect?
#guard retired `CatSeq.RTDefinition.projectSlice
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.Emit `RTMQ.IR.Feedback.transfer)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Host.Island `RTMQ.IR.Feedback.edgePlan)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Program `CatSeq.CompileM.Internal.applyServo)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.SubM `RTMQ.IR.ServoAnchor.checkedWrites)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Output `RTMQ.IR.ServoAnchor.checkedWrites)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Indexed.Output `RTMQ.IR.ServoWrite.store)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Device.Resolution `RTMQ.IR.applyServoWrites)
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.RTProjection `CatSeq.RTDefinition.mergeIssue)
#guard permittedConsumer `Conversion.CatSeqToRTMQ.Func.RTProjection `CatSeq.Device.resolve
#guard !(permittedConsumer `Conversion.CatSeqToRTMQ.Func.RTProjection `CatSeq.TimedOp.merge)

-- Inspect actual bodies as well as allowed imports. Removing a shared
-- producer from one consumer must fail even when no retired name returns.
-- These producers must occur once and their result must be used.
-- The corresponding production theorems establish what that use means.
private def singleUses : List (Name × Name) := [
  (`CatSeq.compileWithResult,`CatSeq.ProgramM.lower),
  (`CatSeq.compileWithResult,`CatSeq.compileCached),
  (`CatSeq.compileSeqLinked,`CatSeq.compileWithResult),
  (`CatSeq.compile,`CatSeq.Source.Build.planned),
  (`CatSeq.compile,`CatSeq.plan),
  (`CatSeq.compile,`RTMQ.Lowering.RTProgramCompiler.linkMembers),
  (`CatSeq.ProgramM.lower,`CatSeq.Source.Build.planned),
  (`CatSeq.TaskTable.prepare,`CatSeq.Source.Build.planned),
  (`CatSeq.DeploymentPlan.Prepared.register,`CatSeq.DeploymentPlan.Prepared.checkSlots),
  (`CatSeq.DeploymentPlan.Prepared.register,`CatSeq.Experiment.compileTasks),
  (`CatSeq.CheckedTransition.checkFeedback,`CatSeq.CheckedTransition.checkMachine),
  (`CatSeq.DeploymentPlan.Prepared.checkSlots,`CatSeq.CheckedTransition.checkMachine),
  (`CatSeq.CheckedTransition.check,`CatSeq.ProgramM.lower),
  (`CatSeq.Bootstrap.prepare,`CatSeq.CheckedTransition.checkMachine),
  (`CatSeq.compileFragment,`CatSeq.ProgramM.lower),
  (`CatSeq.DeploymentPlan.compile,`CatSeq.compile),
  (`CatSeq.DeploymentPlan.compile,`CatSeq.DeploymentPlan.compileRouted),
  (`CatSeq.DeploymentPlan.compileRouted,`CatSeq.Source.Build.planned),
  (`CatSeq.TaskTable.registerWithResults,`CatSeq.CheckedTransition.checkMachine),
  (`CatSeq.DeploymentPlan.Prepared.checkSlots,`CatSeq.DeploymentPlan.Placed.primary),
  (`CatSeq.Experiment.compile,`CatSeq.Source.Build.planned),
  (`CatSeq.Bootstrap.prepare,`CatSeq.Source.Build.planned),
  (`Pipeline.RTMQ.Host.compileTemplate,`CatSeq.Source.Builder.prepare),
  (`Pipeline.RTMQ.Host.compileTemplate,`Pipeline.RTMQ.Host.compile),
  (`Pipeline.RTMQ.Onboard.compileTemplate,`CatSeq.Source.Builder.prepare),
  (`Pipeline.RTMQ.Onboard.compileTemplate,`Pipeline.RTMQ.Onboard.compile),
  (`Pipeline.RTMQ.Host.compile,`Pipeline.RTMQ.Host.layout),
  (`Pipeline.RTMQ.Onboard.compileDomain,`Pipeline.RTMQ.Onboard.layoutEpochs),
  (`CatSeq.Source.EventSource.controlStep,`CatSeq.Source.EventSource.coherent),
  (`CatSeq.Source.EventSource.controlStep,`RTMQ.Lowering.Barrier.startCost),
  (`RTMQ.Lowering.Barrier.startBlocks,`RTMQ.Lowering.Barrier.startCost),
  (`RTMQ.Lowering.RTProgramCompiler.control,`RTMQ.Lowering.Barrier.startBlocks),
  (`RTMQ.Lowering.Barrier.emitFor,`RTMQ.Lowering.Barrier.align),
  (`RTMQ.Lowering.Barrier.synchronized,`RTMQ.Lowering.Barrier.align),
  (`Pipeline.RTMQ.Onboard.layoutEpochs,`Pipeline.RTMQ.Onboard.suffix),
  (`Pipeline.RTMQ.Onboard.layoutEpochs,`Pipeline.RTMQ.Onboard.layoutStreams),
  (`RTMQ.Lowering.RTProgramCompiler.domainFragment,`RTMQ.Lowering.RTProgramCompiler.linearFragment),
  (`RTMQ.Lowering.RTProgramCompiler.controlFragment,`RTMQ.Lowering.RTProgramCompiler.linearFragment)]

private def requiredUses : List (Name × Name) := [
  -- The sealed coverage field also refers to this verifier in its type.
  (`CatSeq.CheckedTransition.checkMachine,`CatSeq.Servo.verify),
  (`CatSeq.DeploymentPlan.Prepared.checkSlots,`CatSeq.Experiment.requireMaster),
  (`CatSeq.TaskTable.registerWithResults,`CatSeq.Experiment.requireMaster),
  (`CatSeq.forRT,`CatSeq.Source.Build.loop),
  (`CatSeq.Source.Build.position,`CatSeq.Source.ControlIR.realize),
  (`CatSeq.Source.Build.planned,`CatSeq.Source.ControlIR.realize),
  (`CatSeq.Source.ControlIR.repeated,`CatSeq.Source.Invocation.periods),
  (`CatSeq.ProgramM.lower,`CatSeq.Source.Build.planned),
  (`CatSeq.compile,`CatSeq.Source.Build.planned),
  (`CatSeq.TaskTable.registerWithResults,`CatSeq.TaskTable.prepare),
  (`CatSeq.TaskTable.prepare,`CatSeq.Source.Build.planned),
  (`CatSeq.DeploymentPlan.elaborateWithResults,`CatSeq.TaskTable.prepare),
  (`CatSeq.compileFragment,`CatSeq.ProgramM.lower),
  (`CatSeq.Bootstrap.prepare,`CatSeq.Source.Build.planned),
  (`CatSeq.Bootstrap.prepare,`CatSeq.ProgramM.lowerRegion),
  (`CatSeq.Bootstrap.handoffWithResults,`CatSeq.TaskTable.registerWithResults),
  (`CatSeq.Experiment.compileRun,`CatSeq.Experiment.package),
  (`CatSeq.Experiment.compileTasks,`CatSeq.Experiment.package),
  (`CatSeq.Experiment.compileScan,`CatSeq.Experiment.package),
  (`CatSeq.DeploymentPlan.Prepared.register,`CatSeq.Experiment.compileTasks),
  (`CatSeq.DeploymentPlan.Registered.bind,`CatSeq.Primary.Resident.link),
  (`CatSeq.DeploymentPlan.compile,`CatSeq.DeploymentPlan.checkChannels),
  (`CatSeq.DeploymentPlan.compile,`CatSeq.compile),
  (`CatSeq.DeploymentPlan.compileRouted,`CatSeq.Source.Build.planned),
  (`CatSeq.Experiment.compile,`CatSeq.Source.Build.planned),
  (`CatSeq.Experiment.compile,`CatSeq.Source.ControlIR.timed),
  (`CatSeq.Experiment.compile,`CatSeq.Experiment.importsFor),
  (`CatSeq.Experiment.compile,`CatSeq.ProgramM.rigid),
  (`CatSeq.Experiment.importsFor,`CatSeq.Experiment.bindRows),
  (`CatSeq.Experiment.bindRows._f,`CatSeq.Experiment.publicCall),
  (`CatSeq.Source.define,`CatSeq.Source.Body.checkDataflow),
  (`CatSeq.Source.Callable.checkLocalReads,`CatSeq.Source.Body.checkDataflow),
  (`CatSeq.Source.Body.checkDataflow,`CatSeq.Source.ControlIR.Region.localReads),
  (`CatSeq.Source.Body.checkDataflow,`CatSeq.Source.ReadScope.check),
  (`CatSeq.Source.Body.provider,`CatSeq.Source.Body.checkDataflow),
  (`CatSeq.Entry.checkLocalReads,`CatSeq.Source.ControlIR.Region.localReads),
  (`CatSeq.Entry.checkLocalReads,`CatSeq.Source.checkEntryFlow),
  (`CatSeq.Source.checkEntryFlow,`CatSeq.EntryOperand.cells),
  (`CatSeq.operands,`CatSeq.EntryOperand.cells),
  (`CatSeq.Entry.LocalCall.regs,`CatSeq.EntryOperand.cells),
  (`CatSeq.Source.Request.evaluate,`CatSeq.Source.Request.values),
  (`CatSeq.Source.Request.words,`CatSeq.Source.Request.values),
  (`CatSeq.Source.Builder.instMonadDeviceExpr,`CatSeq.Source.Builder.normalize),
  (`CatSeq.instMonadProgramBuilder,`CatSeq.Source.Builder.normalize),
  (`CatSeq.Source.Builder.normalize,`CatSeq.UserOp.emit),
  (`CatSeq.instMonadProgramBuilder,`CatSeq.UserOp.emit),
  (`CatSeq.instMonadProgramBuilder,`CatSeq.Source.Invocation.bindContract),
  (`CatSeq.Source.Invocation.bindContract,`CatSeq.Source.Invocation.summary),
  (`CatSeq.callInto,`CatSeq.MonadProgram.invoke),
  (`CatSeq.call,`CatSeq.MonadProgram.invoke),
  (`CatSeq.UserOp.summary,`CatSeq.Source.Invocation.Checked.value),
  (`CatSeq.Source.ControlIR.checkEffect,`CatSeq.UserOp.summary),
  (`CatSeq.ProgramM.dispatch,`CatSeq.UserOp.summary),
  (`CatSeq.Syscall.WidthCall.ofTime,`CatSeq.Source.MasterPulse.validExport),
  (`CatSeq.Syscall.WidthCall.prepare,`CatSeq.Syscall.WidthCall.ofTime),
  (`CatSeq.Source.ControlIR.userNeeds,`CatSeq.Source.Transport.needs),
  (`CatSeq.Entry.issueTimed,`CatSeq.Entry.transfer),
  (`CatSeq.Source.rollStep,`CatSeq.Source.unsupported),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.Source.unsupported),
  (`CatSeq.Source.Transport.needs,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Source.checkEntryFlow,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Source.Invocation.issue,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Source.Request.issue,`CatSeq.Source.CallPlan.wired),
  (`CatSeq.Source.Invocation.issue,`CatSeq.Source.CallPlan.periods),
  (`CatSeq.callOn,`CatSeq.Source.CallPlan.compute),
  (`CatSeq.Source.MasterPulse.issue,`CatSeq.Source.CallPlan.imported),
  (`CatSeq.RTDefinition.issueFamily,`CatSeq.Source.CallPlan.projected),
  (`CatSeq.Source.BoardContract.timing,`CatSeq.Source.CallPlan.prepared),
  (`CatSeq.Entry.bindService,`CatSeq.Entry.LocalCall.Service.bind),
  (`CatSeq.Entry.LocalCall.Service.bind,`CatSeq.Source.CallPlan.localFrame),
  (`CatSeq.Entry.issueTimed,`CatSeq.Source.CallPlan.clobbers),
  (`CatSeq.Entry.BoundCall.reservation,`CatSeq.Source.CallPlan.timing),
  (`CatSeq.Syscall.WidthCall.abi,`CatSeq.Source.CallPlan.width),
  (`CatSeq.Syscall.WidthCall.timing,`CatSeq.Syscall.WidthCall.abi),
  (`CatSeq.Source.MasterPulse.timing,`CatSeq.Source.CallPlan.pulse),
  (`CatSeq.DeploymentPlan.prepare,`CatSeq.Source.CallPlan.prepared),
  (`CatSeq.DeploymentPlan.Demand.abi,`CatSeq.Source.CallPlan.remote),
  (`CatSeq.DeploymentPlan.Demand.busy,`CatSeq.Source.CallPlan.ready),
  (`CatSeq.Entry.transfer,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Source.unsupported,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.DeploymentPlan.resolveTimed,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Experiment.publicCall,`CatSeq.Source.Transport.selectFixed),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.Syscall.WidthCall.ofTime),
  (`CatSeq.Syscall.WidthCall.ofTime,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.Source.ControlIR.eventNeeds,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.Source.ControlIR.Region.frame,`CatSeq.Source.ControlIR.Needs.checkFrame),
  (`CatSeq.Source.ControlIR.Region.execution,`CatSeq.Source.ControlIR.Needs.checkFrame),
  (`CatSeq.Entry.issueTimed,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.Source.projectRow,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.ProgramM.dispatch,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.DeploymentPlan.resolveTimed,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.Experiment.publicCall,`CatSeq.Source.Transport.selectWidth),
  (`CatSeq.Entry.checkEffect,`CatSeq.Source.ControlIR.userNeeds),
  (`CatSeq.Source.define,`CatSeq.Source.Block.leaf),
  (`CatSeq.Source.Continuation.library,`CatSeq.Source.Block.leaf),
  (`RTMQ.IR.loadPair,`RTMQ.IR.loadWord),
  (`RTMQ.Controller.Loader.assign,`RTMQ.IR.wordHigh),
  (`RTMQ.Controller.Loader.assign,`RTMQ.IR.wordLow),
  (`RTMQ.Controller.Onboard.deposit,`RTMQ.IR.loadWord),
  (`Pipeline.RTMQ.Onboard.Replay.prepare,`RTMQ.IR.loadPair),
  (`RTMQ.IR.literalArgWords,`RTMQ.IR.loadWord),
  (`RTMQ.Lowering.RTProgramCompiler.retrySetup,`RTMQ.IR.loadWord),
  (`RTMQ.Lowering.PeriodicCode.setupWords,`RTMQ.IR.loadWord),
  (`RTMQ.Flex.xpFields,`RTMQ.IR.bitFields),
  (`RTMQ.Assembly.FlexSelect.arm,`RTMQ.IR.lowRsm),
  (`CatSeq.Entry.operand,`CatSeq.Source.WordMaterializer.project),
  (`CatSeq.Source.lowerExpr,`CatSeq.Source.WordMaterializer.project),
  (`CatSeq.Source.lowerOperand,`CatSeq.Source.lowerExpr),
  (`CatSeq.Source.transport._f,`RTMQ.IR.RtExpr.select),
  (`CatSeq.RTDefinition.issueFamily,`RTMQ.IR.RtExpr.eval),
  (`CatSeq.RTDefinition.prepareSlice,`RTMQ.IR.RtExpr.lowerWith),
  (`CatSeq.RTDefinition.prepareSlice,`RTMQ.IR.RtExpr.reg),
  (`CatSeq.Entry.LocalCall.issueGroup,`RTMQ.Assembly.registerCall),
  (`RTMQ.Assembly.call,`RTMQ.Assembly.registerCall),
  (`RTMQ.Assembly.call,`CatSeq.RTDefinition.compileShared),
  (`CatSeq.RTDefinition.compileShared,`CatSeq.RTDefinition.compilePure),
  (`RTMQ.IR.RtExpr.reg,`RTMQ.IR.RtExpr.lowerWith),
  (`RTMQ.Lowering.LocalTiming.independent,`RTMQ.Lowering.RegisterWrite.reads),
  (`Pipeline.RTMQ.Onboard.materialize,`Conversion.CatSeqToRTMQ.Host.Materialization.inputs),
  (`RTMQ.Assembly.assign,`RTMQ.Lowering.RegisterWrite.code),
  (`RTMQ.Assembly.aluWords,`RTMQ.Lowering.RegisterWrite.code),
  (`RTMQ.Lowering.RegisterWrite.words,`RTMQ.IR.loadImm),
  (`RTMQ.Lowering.issueStmt,`RTMQ.Lowering.RegisterWrite.code),
  (`RTMQ.IR.PeripheralPlan.splitMask,`RTMQ.IR.PeripheralPlan.scratch),
  (`RTMQ.IR.PeripheralPlan.stageMask,`RTMQ.IR.loadImm),
  (`RTMQ.IR.PeripheralPlan.withScratch,`RTMQ.IR.PeripheralPlan.stageMask),
  (`RTMQ.Lowering.LocalTiming.step,`RTMQ.Lowering.issueStmt),
  (`CatSeq.Experiment.assemble,`CatSeq.Source.ControlIR.prepare),
  (`CatSeq.Experiment.assemble,`CatSeq.Source.ControlIR.Emitter.assemble),
  (`CatSeq.ControllerUnit.compile,`CatSeq.Source.ControlIR.prepare),
  (`CatSeq.ControllerUnit.compile,`CatSeq.Source.ControlIR.Emitter.assemble),
  (`CatSeq.Source.ControlIR.prepare,`CatSeq.Source.ControlIR.layout),
  (`CatSeq.Source.ControlIR.prepare,`CatSeq.Source.ControlIR.Layout.needs),
  (`CatSeq.Source.ControlIR.Region.localReads,`CatSeq.Source.ControlIR.Layout.readFlow),
  (`CatSeq.Source.Body.checkDataflow,`CatSeq.Source.ControlIR.prepare),
  (`CatSeq.Source.ControlIR.Emitter.assemble,`CatSeq.Source.ControlIR.Emitter.emitTree),
  (`CatSeq.Entry.bindService,`CatSeq.Source.Body.provider),
  (`CatSeq.Entry.bindService,`CatSeq.Entry.emitRegion),
  (`CatSeq.Entry.prepare,`CatSeq.Entry.emitRegion),
  (`CatSeq.Entry.emitRegion,`CatSeq.Source.ControlIR.Emitter.assemble),
  (`CatSeq.plan,`CatSeq.Source.ControlIR.prepare),
  (`CatSeq.plan,`CatSeq.Source.ControlIR.Region.execution),
  (`CatSeq.Source.ControlIR.Region.execution,`CatSeq.Source.ControlIR.Layout.group),
  (`CatSeq.Source.ControlIR.Region.frame,`CatSeq.Source.ControlIR.Layout.group),
  (`CatSeq.Source.Body.provider,`CatSeq.Source.ControlIR.Region.frame),
  (`CatSeq.Entry.bindService,`CatSeq.Entry.placeSpan),
  (`CatSeq.Entry.placeSpan,`CatSeq.RTDefinition.PreparedSlice.place),
  (`CatSeq.Entry.placeSpan,`CatSeq.Source.projectFixed),
  (`CatSeq.Entry.placeSpan,`RTMQ.Lowering.LocalTiming.allocate),
  (`CatSeq.Entry.placeSpan,`CatSeq.Entry.ttlScratch),
  (`CatSeq.plan,`CatSeq.Entry.prepare),
  (`CatSeq.plan,`CatSeq.ProgramM.lowerEpochs),
  (`CatSeq.Entry.issueTimed,`CatSeq.Source.Block.Clock.order),
  (`CatSeq.Entry.issueTimed,`CatSeq.Entry.issueOrder),
  (`CatSeq.Source.ControlIR.timed,`CatSeq.Source.Block.analyze),
  (`CatSeq.ProgramM.consume,`CatSeq.Source.Block.Occurrences.brecOn),
  (`CatSeq.ProgramM.IndexedEpoch,`CatSeq.ProgramM.consume),
  (`CatSeq.ProgramM.rigid,`CatSeq.ProgramM.consume),
  (`CatSeq.ProgramM.emitPrimary,`CatSeq.ProgramM.consume),
  (`CatSeq.ProgramM.emitPrimary,`CatSeq.Source.Block.Occurrences.relabel),
  (`CatSeq.ProgramM.emitPrimary,`CatSeq.Source.Block.Clock.order),
  (`CatSeq.ProgramM.rigid,`CatSeq.Source.Block.Clock.order),
  (`CatSeq.Source.ControlIR.runEpochs._f,`CatSeq.Source.ControlIR.timed),
  (`CatSeq.ProgramM.lowerEpochs,`CatSeq.Source.ControlIR.runEpochs),
  (`CatSeq.Source.compileEpochs,`CatSeq.Source.ControlIR.runEpochs),
  (`CatSeq.DeploymentPlan.lower,`CatSeq.Source.ControlIR.runEpochs),
  (`CatSeq.DeploymentPlan.lower,`CatSeq.DeploymentPlan.resolveTimed),
  (`CatSeq.Source.checked,`CatSeq.Source.place),
  (`CatSeq.Source.Block.compile,`CatSeq.Source.ControlIR.timed),
  (`CatSeq.Source.Continuation.library,`CatSeq.Source.Body.provider),
  (`CatSeq.Source.Callable.fixedTrace,`CatSeq.Source.Body.fixedPlan),
  (`CatSeq.Source.Body.fixedPlan,`CatSeq.Source.ControlIR.timed),
  (`CatSeq.Source.Callable.project,`CatSeq.Source.Body.provider),
  (`CatSeq.Source.Body.provider,`CatSeq.Source.Body.fixedPlan),
  (`CatSeq.Source.Callable.project,`CatSeq.Source.projectFixed),
  (`CatSeq.Source.Continuation.library,`CatSeq.Source.projectFixed),
  (`CatSeq.Source.projectFixed,`CatSeq.Source.Block.Clock.order),
  (`CatSeq.Source.projectFixed,`CatSeq.Source.projectOrder),
  (`CatSeq.Source.projectOrder,`CatSeq.Source.Block.Occurrences.brecOn),
  (`CatSeq.Source.projectOrder._f,`CatSeq.Source.projectRow),
  (`CatSeq.Source.projectOrder._f,`CatSeq.RfClaims.join),
  (`CatSeq.RfClaims.join,`CatSeq.RfClaims.strongest),
  (`CatSeq.RfClaims.join,`CatSeq.RfClaims.wiringAtJoin),
  (`CatSeq.RfClaims.wiringAtJoin,`CatSeq.Wiring.join),
  (`CatSeq.RfClaims.join,`CatSeq.RfClaims.supported),
  (`CatSeq.RfClaims.join,`CatSeq.RfClaims.accepts),
  (`CatSeq.CompileM.constBranch,`CatSeq.RfClaims.join),
  (`CatSeq.CompileM.Parallel.join,`CatSeq.RfClaims.join),
  (`CatSeq.CompileM.flushIsland,`CatSeq.RfUses.emitted),
  (`CatSeq.CompileM.stageTone,`CatSeq.RfUses.level),
  (`CatSeq.SubM.LocalRf.validate,`CatSeq.RfUses.level),
  (`CatSeq.CompileM.stagePoly,`CatSeq.Expansion.polynomial),
  (`CatSeq.Expansion.polynomial,`CatSeq.RfUses.hull),
  (`CatSeq.CompileM.SampledRamp.run,`CatSeq.Expansion.sweep),
  (`CatSeq.resetRf,`CatSeq.Expansion.reset),
  (`CatSeq.Pulses.Rwg.piecewiseBankRamp,`CatSeq.Expansion.stops),
  (`CatSeq.Pulses.Rwg.setBankGrid,`CatSeq.Expansion.grid),
  (`CatSeq.Pulses.Rwg.setBankGrid,`CatSeq.Source.gridLanes),
  (`CatSeq.Compound.execution,`CatSeq.Source.gridLanes),
  (`CatSeq.CompileM.repeatUntil,`CatSeq.RigShadow.keepsUnused),
  (`CatSeq.CompileM.stageTone,`CatSeq.RfUses.observe),
  (`CatSeq.CompileM.stagePoly,`CatSeq.RfUses.observe),
  (`CatSeq.CompileM.runContract,`CatSeq.RfUses.called),
  (`CatSeq.RfUses.called,`CatSeq.RfUses.gate),
  (`CatSeq.RfUses.called,`CatSeq.RfUses.observe),
  (`CatSeq.CompileM.repeatUntil,`CatSeq.RfClaims.supported),
  (`CatSeq.CompileM.writePdm,`CatSeq.RfUses.gate),
  (`CatSeq.Source.projectFixed,`CatSeq.Source.decisionBounds),
  (`CatSeq.Source.projectOrder._f,`CatSeq.Source.decisionRows),
  (`CatSeq.Entry.placeSpan,`CatSeq.Entry.BoundCall.reservation),
  (`CatSeq.Entry.BoundCall.reservation,`CatSeq.Entry.startAt),
  (`CatSeq.Entry.placeSpan,`CatSeq.Entry.LocalCall.Service.emit),
  (`CatSeq.Entry.serviceFor,`CatSeq.Entry.bindService),
  (`CatSeq.Entry.placeSpan,`CatSeq.ProgramM.dispatch),
  (`CatSeq.Entry.placeSpan,`CatSeq.CompileM.Internal.invalidate),
  (`CatSeq.Entry.placeSpan,`RTMQ.Lowering.IslandScheduler.schedulePrefix),
  (`CatSeq.Entry.issuePending,`CatSeq.Entry.placeSpan),
  (`CatSeq.Entry.emitter,`CatSeq.Source.ControlIR.runEpochs),
  (`CatSeq.DeploymentPlan.resolveEpoch,`CatSeq.Source.ControlIR.timed),
  (`CatSeq.Source.Program.compile,`CatSeq.Source.compileEpochs),
  (`CatSeq.Device.resolve,`CatSeq.Device.arrange),
  (`CatSeq.Device.resolve,`CatSeq.Device.execute),
  (`CatSeq.Source.boardWrites,`CatSeq.Source.BoardSelection.selectAll),
  (`CatSeq.Source.BoardSelection.selectAll,`CatSeq.Source.BoardSelection.selectAll.go),
  (`CatSeq.Source.BoardSelection.selectAll.go,`CatSeq.Source.BoardSelection.selectAll.go._f),
  (`CatSeq.Source.BoardSelection.selectAll.go._f,`CatSeq.Source.BoardSelection.selectOne),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.Source.BoardSelection.emit),
  (`CatSeq.Source.BoardSelection.emit,`CatSeq.Source.BoardSelection.capture),
  (`CatSeq.Source.BoardSelection.capture,`CatSeq.Source.compileTone),
  (`CatSeq.Source.BoardSelection.capture,`CatSeq.Source.Facts.captureInput),
  (`CatSeq.Source.boardWrites,`CatSeq.Source.Facts.closed),
  (`CatSeq.Source.projectFixed,`CatSeq.Source.Facts.closed),
  (`CatSeq.Source.projectOrder._f,`CatSeq.Source.Facts.segmentsCovered),
  (`CatSeq.CompileM.known,`CatSeq.ToneState.held?),
  (`CatSeq.CompileM.checkClosed,`CatSeq.ToneState.segment?),
  (`CatSeq.CompileM.stopRamp,`CatSeq.ToneState.segment?),
  (`CatSeq.Expansion.polynomial,`CatSeq.OutputMode.polynomial),
  (`CatSeq.SbgLatch.ofMode,`CatSeq.OutputMode.constantAxes),
  (`CatSeq.SubM.LocalRf.known,`CatSeq.SymbolicTone.input),
  (`CatSeq.Source.packets,`CatSeq.Source.projectBoard),
  (`CatSeq.Source.packets,`CatSeq.Source.encodeWrites),
  (`CatSeq.Source.encodeWrites,`CatSeq.Source.encodeRow),
  (`CatSeq.Source.encodeRow,`Conversion.CatSeqToRTMQ.Host.lowerCapture),
  (`CatSeq.Source.BoardSelection.emit,`CatSeq.Source.BoardSelection.sparse),
  (`CatSeq.Source.BoardSelection.sparse,`CatSeq.Source.Capture.after),
  (`CatSeq.CompileM.wire,`CatSeq.checkAccess),
  (`CatSeq.Source.preRoll,`CatSeq.Source.rollStep),
  (`CatSeq.Source.BoardSelection.claim,`CatSeq.RfClaims.visit),
  (`CatSeq.CompileM.resolveSites,`CatSeq.Device.resolve),
  (`CatSeq.Source.projectBoard,`CatSeq.Device.resolve),
  (`CatSeq.RTDefinition.resolvePackets,`CatSeq.Device.resolve),
  (`CatSeq.RTDefinition.resolvePackets,`CatSeq.RTDefinition.interleave),
  (`CatSeq.RTDefinition.packets,`CatSeq.RTDefinition.resolvePackets),
  (`CatSeq.Device.step,`CatSeq.Servo.resolve),
  (`CatSeq.Device.step,`CatSeq.Servo.issue),
  (`CatSeq.SubM.emitOp,`CatSeq.Servo.resolve),
  (`CatSeq.Servo.issue,`RTMQ.IR.applyServoWrites),
  (`CatSeq.Servo.writes,`RTMQ.IR.ServoAnchor.checkedWrites),
  (`CatSeq.Servo.resolve,`CatSeq.Servo.writes),
  (`CatSeq.CompileM.ordinary,`CatSeq.Servo.writes),
  (`CatSeq.CompileM.ordinary,`CatSeq.CompileM.Internal.commitServo),
  (`CatSeq.CompileM.runContract,`CatSeq.CompileM.Internal.commitServo),
  (`CatSeq.CompileM.Internal.commitServo,`CatSeq.CompileM.Internal.recordFeedback),
  (`CatSeq.CompileM.Internal.recordFeedback,`RTMQ.IR.Feedback.transfer),
  (`CatSeq.RtCommand.emit,`RTMQ.IR.Feedback.edgePlan),
  (`CatSeq.Source.Op.run,`RTMQ.IR.Feedback.edgePlan),
  (`CatSeq.CompileM.Internal.applyServo,`CatSeq.WireState.storeServo),
  (`CatSeq.CompileM.repeatUntil,`CatSeq.RigShadow.servoInvariant),
  (`CatSeq.CompileM.repeatUntil,`CatSeq.RigShadow.retryPdm),
  (`CatSeq.RigShadow.retryPdm,`CatSeq.PdmNeeds.accepts),
  (`CatSeq.RigShadow.retryPdm,`CatSeq.RigShadow.written),
  (`CatSeq.CompileM.resolveSites,`CatSeq.RigShadow.written),
  (`CatSeq.Device.State.writePdm,`CatSeq.PdmNeeds.inheritCold),
  (`CatSeq.Device.stepRwg,`CatSeq.PdmNeeds.inheritCold),
  (`CatSeq.Device.staged,`CatSeq.PdmNeeds.inheritCold),
  (`CatSeq.CompileM.hotPort,`CatSeq.RfUses.depend),
  (`CatSeq.Pulses.Rwg.pulseEntry,`CatSeq.RfUses.depend),
  (`CatSeq.CompileM.flushIsland,`CatSeq.RfUses.depend),
  (`CatSeq.CompileM.repeatUntil,`CatSeq.RigShadow.latchInvariant),
  (`CatSeq.RigShadow.latchInvariant,`CatSeq.SbgLatch.covers),
  (`CatSeq.SbgShadow.join,`CatSeq.SbgLatch.merge),
  (`CatSeq.Device.joinBuffers,`CatSeq.SbgLatch.merge),
  (`CatSeq.CompileM.resolveSites,`CatSeq.SbgShadow.latch),
  (`CatSeq.SubM.countLoop,`CatSeq.Device.State.reusable),
  (`CatSeq.Device.State.reusable,`CatSeq.SbgLatch.covers),
  (`CatSeq.SbgBuffer.capture,`CatSeq.SbgLatch.blocks),
  (`CatSeq.CompileM.constBranch,`CatSeq.Servo.common),
  (`CatSeq.Device.State.join,`CatSeq.Servo.common),
  (`CatSeq.CompileM.resolveSites,`CatSeq.RigShadow.servoInputs),
  (`CatSeq.RTDefinition.specialize,`CatSeq.RigShadow.servoInputs),
  (`CatSeq.RTDefinition.issueFamily,`CatSeq.Servo.sampling),
  (`CatSeq.SubM.LocalRf.stage,`CatSeq.FunctionOperands.frame),
  (`CatSeq.SubM.LocalRf.known,`CatSeq.FunctionOperands.frame),
  (`CatSeq.CompileM.stageTone,`CatSeq.SbgShadow.stage),
  (`CatSeq.CompileM.stageTone,`CatSeq.SbgShadow.agrees),
  (`CatSeq.SbgShadow.agrees,`CatSeq.SbgAxis.loaded),
  (`CatSeq.CaptureRole.lane,`CatSeq.Source.carrierId),
  (`CatSeq.SbgShadow.read,`CatSeq.Source.carrierId),
  (`CatSeq.SbgShadow.stage,`CatSeq.Source.carrierId),
  (`CatSeq.Source.Op.run,`CatSeq.Source.carrierId),
  (`CatSeq.CaptureRole.nextUse,`CatSeq.CaptureRole.sameGenerator),
  (`CatSeq.RTDefinition.materialize,`CatSeq.CaptureRole.select),
  (`CatSeq.Source.Op.run,`CatSeq.CaptureRole.forward),
  (`CatSeq.ProgramM.dispatch,`CatSeq.Source.Op.run),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.CaptureRole.forward),
  (`CatSeq.RTDefinition.materialize,`CatSeq.RtCommand.emit),
  (`CatSeq.RtCommand.emit,`CatSeq.emitTone),
  (`CatSeq.emitTone,`CatSeq.captureTone),
  (`CatSeq.captureTone,`CatSeq.SubM.LocalRf.anchor),
  (`CatSeq.RTDefinition.placeRegion,`RTMQ.Placement.emit),
  (`CatSeq.CompileM.rebindParked,`CatSeq.Source.Tone.parkable),
  (`CatSeq.Source.BoardSelection.parking,`CatSeq.Source.Tone.parkable),
  (`CatSeq.SbgShadow.stage,`CatSeq.SbgShadow.rawAxes),
  (`CatSeq.SbgShadow.rawAxes,`CatSeq.SbgAxis.record),
  (`CatSeq.SbgAxis.step,`CatSeq.SbgAxis.record),
  (`CatSeq.SbgAxis.record,`CatSeq.SbgAxis.loaded),
  (`CatSeq.CompileM.promote,`CatSeq.SbgShadow.promote),
  (`CatSeq.SbgShadow.join,`CatSeq.SbgFrame.join),
  (`CatSeq.SbgFrame.join,`CatSeq.SbgAxis.join),
  (`CatSeq.SubM.emitOp,`CatSeq.FunctionOperands.capture),
  (`CatSeq.FunctionOperands.join,`CatSeq.SbgFrame.join),
  (`CatSeq.SubM.LocalRf.stage,`CatSeq.SbgAxis.step),
  (`CatSeq.SubM.LocalRf.stage,`CatSeq.SbgAxis.operands),
  (`CatSeq.SbgAxis.resolve,`CatSeq.SbgAxis.step),
  (`CatSeq.Source.compileLinear,`CatSeq.RfChan.checkOrders),
  (`CatSeq.RfChan.checkControls,`CatSeq.RfChan.checkOrders),
  (`CatSeq.CompileM.stageTone,`CatSeq.RfChan.checkControls),
  (`CatSeq.SubM.LocalRf.stage,`CatSeq.RfChan.checkControls),
  (`CatSeq.SbgAxis.step,`CatSeq.captureControl),
  (`CatSeq.Device.stepRwg,`CatSeq.Device.State.capture),
  (`CatSeq.Device.State.capture,`CatSeq.Device.State.captured),
  (`CatSeq.Device.State.captured,`CatSeq.SbgBuffer.capture),
  (`CatSeq.SubM.emitOp,`CatSeq.Device.State.capture),
  (`RTMQ.Lowering.IslandScheduler.packBoard,`RTMQ.Lowering.IslandScheduler.pack),
  (`RTMQ.Placement.schedule,`RTMQ.Lowering.IslandScheduler.pack),
  (`RTMQ.Lowering.IslandScheduler.pack,`RTMQ.Lowering.IslandScheduler.packOne),
  (`RTMQ.Lowering.IslandScheduler.packOne,`RTMQ.Lowering.IslandScheduler.scheduleTone),
  (`RTMQ.Lowering.IslandScheduler.packOne,`RTMQ.Lowering.IslandScheduler.schedulePeripheral),
  (`CatSeq.Device.merge,`CatSeq.Device.combine),
  (`CatSeq.Device.combine,`CatSeq.TimedOp.releaseOwner),
  (`CatSeq.CompileM.protectRf,`CatSeq.RfRequest.resolve),
  (`CatSeq.RfRequest.resolve,`CatSeq.RfClaims.carrier),
  (`CatSeq.RfRequest.resolve,`CatSeq.Source.Callable.project),
  (`CatSeq.Source.Callable.install,`CatSeq.CompileM.protectRf),
  (`CatSeq.Source.Callable.projectedBodies,`CatSeq.CompileM.protectRf),
  (`CatSeq.Source.Invocation.issue,`CatSeq.CompileM.protectRf),
  (`CatSeq.RfClaims.carrier,`CatSeq.Wiring.generator),
  (`CatSeq.RfClaims.carrier,`CatSeq.RfClaims.raiseFloor),
  (`CatSeq.CompileM.protectRf,`CatSeq.RfClaims.strongest),
  (`CatSeq.CompileM.protectRf,`CatSeq.CompileM.protectPort),
  (`CatSeq.RfClaims.device,`CatSeq.Source.GateEntry.lanes),
  (`CatSeq.Source.Op.run,`CatSeq.Source.GateEntry.lanes),
  (`CatSeq.RfClaims.device,`CatSeq.RfClaims.carrier),
  (`CatSeq.RfClaims.device,`CatSeq.Wiring.port),
  (`CatSeq.RfClaims.visit,`CatSeq.RfClaims.device),
  (`CatSeq.RfClaims.visit,`CatSeq.EndpointHistory.visit),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.Source.BoardSelection.claim),
  (`CatSeq.Source.Capture.after,`CatSeq.Source.Capture.reload),
  (`CatSeq.Source.Capture.after,`CatSeq.Source.Capture.freqState),
  (`CatSeq.Source.Capture.after,`CatSeq.Source.Capture.ampState),
  (`CatSeq.Source.Capture.reload,`CatSeq.SbgAxis.step),
  (`CatSeq.CompileM.stageDiff,`CatSeq.SbgAxis.resolve),
  (`CatSeq.CompileM.changed,`CatSeq.SbgShadow.needsCapture),
  (`CatSeq.SbgShadow.needsCapture,`CatSeq.Source.needsCapture),
  (`CatSeq.Source.Tone.dirty,`CatSeq.Source.needsCapture),
  (`CatSeq.Source.Op.run,`CatSeq.EndpointHistory.visit),
  (`CatSeq.Source.Op.run,`CatSeq.EndpointHistory.record),
  (`CatSeq.EndpointHistory.visit,`CatSeq.EndpointHistory.record),
  (`CatSeq.CompileM.patched,`CatSeq.SbgShadow.edit),
  (`CatSeq.SbgShadow.edit,`CatSeq.Source.applyEdit),
  (`CatSeq.Source.applyEdit,`CatSeq.Source.Op.transfer),
  (`CatSeq.CaptureRole.blocks,`CatSeq.Source.Op.transfer),
  (`CatSeq.CaptureRole.forward,`CatSeq.CaptureRole.input),
  (`CatSeq.CaptureRole.forward,`CatSeq.CaptureRole.select),
  (`CatSeq.Source.Tone.patch,`CatSeq.Source.Patch.resolve),
  (`CatSeq.Source.Op.transfer,`CatSeq.Source.Tone.linear),
  (`CatSeq.Source.Tone.linear,`CatSeq.Source.LinearTarget.resolve),
  (`CatSeq.Source.ToneOp.mapM,`CatSeq.Source.LinearTarget.mapM),
  (`CatSeq.CompileM.startRamp,`CatSeq.Source.LinearTarget.resolve),
  (`CatSeq.emitTone,`CatSeq.Source.LinearTarget.resolve),
  (`CatSeq.Source.projectRow,`CatSeq.Source.Op.resolveEntry),
  (`CatSeq.Source.Op.transfer,`CatSeq.Source.carrierId),
  (`CatSeq.Source.projectRow,`CatSeq.Source.Op.transfer),
  (`CatSeq.Source.projectOrder._f,`CatSeq.Source.Facts.common),
  (`CatSeq.Syscall.project,`CatSeq.RegionRows.selected),
  (`CatSeq.RegionRows.selected,`CatSeq.RtAction.keep),
  (`CatSeq.RTDefinition.boardEvents,`CatSeq.RegionRows.selected),
  (`CatSeq.RTDefinition.registerWired,`CatSeq.RegionRows.selected),
  (`CatSeq.RTDefinition.Series.rows,`CatSeq.RegionRows.selected),
  (`CatSeq.RTDefinition.specialize,`CatSeq.RTDefinition.Series.rows),
  (`CatSeq.RTDefinition.register,`CatSeq.RegionRows.selected),
  (`CatSeq.CompileM.ordinary,`CatSeq.Source.Op.projectOrdinary),
  (`CatSeq.CompileM.ordinary,`CatSeq.EndpointHistory.visit),
  (`CatSeq.Source.projectRow,`CatSeq.RfClaims.visit),
  (`CatSeq.Source.MasterPulse.issue,`CatSeq.EndpointHistory.visit),
  (`CatSeq.Source.BoardSelection.selectOne,`CatSeq.EndpointHistory.visit),
  (`CatSeq.EndpointHistory.visit,`CatSeq.EndpointHistory.admitEdge),
  (`CatSeq.EndpointHistory.visit,`CatSeq.checkAccess),
  (`CatSeq.EndpointHistory.admitEdge,`CatSeq.Wiring.claim),
  (`CatSeq.EndpointHistory.admitEdge,`CatSeq.checkAccess),
  (`CatSeq.Source.BoardSelection.emit,`CatSeq.Source.Op.projectOrdinary),
  (`CatSeq.DeploymentPlan.placeDemands,`CatSeq.CommandLink.edges),
  (`CatSeq.DeploymentPlan.placeDemands,`CatSeq.DeploymentPlan.reserveFrames),
  (`CatSeq.DeploymentPlan.placeDemands,`CatSeq.DeploymentPlan.checkFrames),
  (`CatSeq.CompileM.ordinary,`CatSeq.Pending.follow),
  (`CatSeq.CompileM.writePdm,`CatSeq.Pending.follow),
  (`CatSeq.Pending.follow,`CatSeq.TimedOp.Budget.follow),
  (`CatSeq.TimedOp.Budget.follow,`CatSeq.TimedOp.Span.add),
  (`CatSeq.Entry.countedFooter,`RTMQ.Assembly.fillLoopGaps),
  (`CatSeq.Entry.periodPlan,`Scheduling.Boundary.splitTerminal),
  (`CatSeq.RTDefinition.registerCounted,`RTMQ.PeriodicPlacement.measure),
  (`CatSeq.CompileM.layout,`CatSeq.CompileM.reserve),
  (`CatSeq.CompileM.reserve,`CatSeq.TimedOp.Span.add),
  (`CatSeq.TimedOp.Span.add,`CatSeq.TimedOp.Budget.envelope),
  (`CatSeq.RTDefinition.PricedRegion.span,`CatSeq.TimedOp.Span.add),
  (`CatSeq.RTDefinition.PreparedSlice.place,`CatSeq.RTDefinition.PricedRegion.span),
  (`CatSeq.RTDefinition.PreparedSlice.place,`CatSeq.RTDefinition.jointOrigin),
  (`CatSeq.RTDefinition.PreparedSlice.place,`RTMQ.Lowering.AllocState.blockEntry),
  (`RTMQ.Lowering.lowerFunction,`RTMQ.Lowering.AllocState.blockEntry),
  (`CatSeq.RTDefinition.prepareSlice,`RTMQ.Placement.charge),
  (`CatSeq.RTDefinition.registerWired,`CatSeq.RTDefinition.specialize),
  (`CatSeq.RTDefinition.registerWired,`CatSeq.RTDefinition.registerCounted),
  (`CatSeq.RTDefinition.registerCounted,`RTMQ.PeriodicPlacement.foldPeriods),
  (`CatSeq.Source.envelope,`CatSeq.Source.boardEdges),
  (`CatSeq.Source.boardEdges,`CatSeq.Source.extendEdges),
  (`CatSeq.Source.extendEdges,`CatSeq.TimedOp.Budget.envelope),
  (`RTMQ.Lowering.IslandScheduler.scheduleAgainst,`RTMQ.Lowering.IslandScheduler.schedulePrefix),
  (`RTMQ.Lowering.IslandScheduler.schedulePrefix,`RTMQ.Lowering.IslandScheduler.packBoard),
  (`CatSeq.Source.Draft.pack,`RTMQ.Lowering.IslandScheduler.packBoard),
  (`CatSeq.Experiment.compile,`CatSeq.CompileM.LocalService.importPulse),
  (`CatSeq.CompileM.LocalService.extract,`RTMQ.Observation.compileEffect),
  (`CatSeq.CompileM.LocalService.extract,`CatSeq.Servo.covered),
  (`RTMQ.Placement.schedule,`RTMQ.IR.ToneSpec.callWitness),
  (`RTMQ.Lowering.issueStmt,`RTMQ.IR.ToneSpec.callWitness),
  (`RTMQ.Lowering.SummaryState.commit,`RTMQ.Lowering.consumePhase),
  (`RTMQ.Lowering.auditIssue,`RTMQ.Lowering.SummaryState.aluPhase),
  (`RTMQ.Lowering.auditIssue,`RTMQ.Lowering.phaseEdit),
  (`RTMQ.Lowering.SummaryState.writeTone,`RTMQ.Lowering.phaseAfter),
  (`CatSeq.CompileM.LocalService.extract,`CatSeq.SbgLatch.covered),
  (`CatSeq.CompileM.runContract,`CatSeq.SbgLatch.keys),
  (`CatSeq.CompileM.Internal.invalidate,`CatSeq.WireState.invalidated),
  (`CatSeq.WireState.invalidated,`CatSeq.SbgLatch.afterCall),
  (`CatSeq.Device.callBuffers,`CatSeq.SbgLatch.afterCall),
  (`CatSeq.CompileM.resolveSites,`CatSeq.Device.State.latchesCovered),
  (`CatSeq.CompileM.defSubroutine,`CatSeq.CompileM.LocalService.extract),
  (`CatSeq.CompileM.runContract,`CatSeq.CompileM.Subroutine.service),
  (`CatSeq.Source.checkBoard,`CatSeq.CompileM.Subroutine.service),
  (`CatSeq.RTDefinition.specialize,`CatSeq.RTDefinition.PreparedSlice.place),
  (`CatSeq.RTDefinition.compilePure,`CatSeq.RTDefinition.PreparedSlice.place),
  (`CatSeq.Source.Continuation.library,`CatSeq.RTDefinition.PreparedSlice.place),
  (`CatSeq.RTDefinition.PreparedSlice.place,`CatSeq.RTDefinition.prepareSlice),
  (`CatSeq.Source.MasterPulse.issue,`CatSeq.RTDefinition.issueFamily),
  (`CatSeq.Source.MasterPulse.issue,`CatSeq.Source.MasterPulse.window),
  (`CatSeq.Source.reservations,`CatSeq.Source.certifyPulse),
  (`Pipeline.RTMQ.Onboard.placeRow,`Pipeline.RTMQ.Onboard.linkPulse),
  (`Pipeline.RTMQ.Onboard.linkPulse,`CatSeq.Syscall.WidthCall.linked),
  (`CatSeq.Syscall.WidthCall.window,`CatSeq.Source.MasterPulse.window),
  (`Pipeline.RTMQ.Host.island,`CatSeq.Source.Island.stream),
  (`Pipeline.RTMQ.Onboard.layout,`CatSeq.Source.Island.stream),
  (`Pipeline.RTMQ.Onboard.layoutEpochs,`CatSeq.Source.Island.stream),
  (`Pipeline.RTMQ.Onboard.suffix._f,`CatSeq.Source.Island.stream),
  (`Pipeline.RTMQ.Onboard.suffix._f,`CatSeq.Source.EventSource.controlStep),
  (`Pipeline.RTMQ.Host.epochs._f,`CatSeq.Source.EventSource.controlStep),
  (`Pipeline.RTMQ.Onboard.suffix._f,`RTMQ.Lowering.RTProgramCompiler.domainFragment),
  (`RTMQ.Lowering.RTProgramCompiler.domainFragment,`RTMQ.Lowering.ProgramCFG.Block.atIndex),
  (`Pipeline.RTMQ.Host.packet,`CatSeq.Source.Packet.setup),
  (`Pipeline.RTMQ.Onboard.packet,`CatSeq.Source.Packet.work),
  (`CatSeq.Experiment.compileScan,`CatSeq.Source.Island.ttlWrites)]

run_cmd do
  if let .error message := Production.verify (← getEnv) singleUses then throwError message
  let mut missing := (singleUses ++ requiredUses).eraseDups
  let env ← getEnv
  let header := env.header
  for mod in header.moduleNames, data in header.moduleData do
    unless [`CatSeq, `Scheduling, `RTMQ, `Conversion, `Pipeline].any (·.isPrefixOf mod) do continue
    if mod == `Conversion.CatSeqToRTMQ.Indexed.Laws then
      throwError "Retired compiler frontend laws imported (ADR 24)"
    for info in data.constants do
      if retired info.name then
        throwError "{mod} reintroduces {info.name} (ADR 24/26/27/28/30)"
      let some body := info.value? (allowOpaque := info matches .opaqueInfo _) | continue
      let caller := privateToUserName info.name
      let elim := Meta.isMatcherCore env info.name || isSparseCasesOn env info.name ||
        (info.name == info.name.getPrefix.str "splitter" && Meta.isMatcherCore env info.name.getPrefix)
      for (root,target) in singleUses do
        if caller == root && !Production.once env target body then
          throwError "{root} must consume one result of {target}"
      for dep in body.getUsedConstants do
        -- State updates copy env and compiled mechanically. Inspect the
        -- projections that actually open a library or definition.
        if [`CatSeq.CompileM.runContract, `CatSeq.Source.checkBoard, `CatSeq.Source.MasterPulse.issue,
            `CatSeq.RTDefinition.issueFamily, `CatSeq.Experiment.compile].contains caller &&
            [`RTMQ.Lowering.RTLibrary.functions, `RTMQ.Lowering.RTLibrary.blocks,
             `CatSeq.CompileM.LocalService.extract, `CatSeq.CompileM.registeredCode,
             `RTMQ.Lowering.RTProgramCompiler.BoardEnv.functions, `RTMQ.IR.RTFunc.blocks,
             `RTMQ.Lowering.compileRTFunc].contains (privateToUserName dep) then
          throwError "{caller} reads a provider implementation through {dep}"
        if missing.any (·.1 == caller) then missing := missing.erase (caller,privateToUserName dep)
        unless permittedConsumer mod dep caller elim do
          throwError "{mod} adds a use of {dep} in {info.name} (ADR 24/26/27/28/30)"

  unless missing.isEmpty do throwError "missing shared lowering decisions (ADR 24/27/30): {missing}"

-- UL8. Follow executable definitions, including opaque helpers and compiler
-- substitutions. A proof of production on a sealed object is erased.
namespace Delivery

private def compilationStep (n : Name) :=
  [`CatSeq.Entry.LocalCall.Service.bind,`CatSeq.Entry.bindService,`CatSeq.CompileM.elaborateForLink,
   `CatSeq.CompileM.rebindParked,`Pipeline.RTMQ.Onboard.linkPulse].contains n

private def compiler (env : Environment) (n : Name) : Bool := Id.run do
  -- Reading a compiled record or checking a cut constraint performs no search.
  if env.isProjectionFn n || Meta.isMatcherCore env n || [`RTMQ.Lowering.IslandScheduler.IslandBoundary.fitsAfter,
      `RTMQ.Lowering.IslandScheduler.FirstNeeds, `RTMQ.Lowering.IslandScheduler.fitsNext].contains (privateToUserName n) then return false
  let pass := (env.getModuleIdxFor? n).any fun i =>
    let mod := env.header.moduleNames[i.toNat]!
    [`RTMQ.Conversion.BoardToSchedule, `RTMQ.Conversion.ScheduleToMachine,
     `RTMQ.Conversion.FuncToMachine].any (·.isPrefixOf mod)
  let n := privateToUserName n
  return pass || compilationStep n || [`CatSeq.CompileM, `CatSeq.SubM, `CatSeq.Source.ControlIR.realize,
   `CatSeq.Source.ControlIR.prepare, `RTMQ.Assembly.prepareObject, `RTMQ.Lowering.IslandScheduler,
   `RTMQ.Lowering.RTProgramCompiler.projectMembers, `Pipeline.RTMQ.Onboard.prepareMember,
   `CatSeq.Syscall.Carrier.prepare,
   `CatSeq.Source.Build.planned, `CatSeq.Source.Build.run, `CatSeq.Source.compileFtw,
   `CatSeq.ProgramM.lowerRegion, `CatSeq.Source.Builder.prepare, `CatSeq.TaskTable.prepare,
   `CatSeq.Entry.prepare, `CatSeq.DeploymentPlan.placeTasks, `CatSeq.Primary.prepare,
   `CatSeq.Primary.build, `CatSeq.Experiment.assemble, `CatSeq.Experiment.package,
   `CatSeq.CheckedTransition.checkMachine, `CatSeq.CheckedTransition.check, `CatSeq.Device.resolve, `CatSeq.RTDefinition.placeRegion,
   `RTMQ.Lowering.RTProgramCompiler.prepareMembers, `RTMQ.Lowering.RTProgramCompiler.boardBlocks,
   `RTMQ.Lowering.RTProgramCompiler.layoutUsing, `RTMQ.Lowering.compileRTFunc,
   `Pipeline.RTMQ.Onboard.layout, `Pipeline.RTMQ.Onboard.layoutEpochs, `Pipeline.RTMQ.Onboard.layoutStreams,
   `Pipeline.RTMQ.Onboard.suffix, `Pipeline.RTMQ.Host.layout].any (·.isPrefixOf n) ||
    (match n with | .str _ s => s.startsWith "compile" | _ => false)

private def check (env : Environment) (roots : List Name) (forbidden : Name → Bool) :
    Except String Unit := do
  let replacements := (Compiler.CSimp.ext.getState env).map
  let mut seen : NameSet := {}
  let mut work := roots.map (fun n => (n,[n]))
  while let (n,path) :: todo := work do
    work := todo
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw s!"missing delivery dependency {n}"
    if info matches .thmInfo _ then continue
    if forbidden n && (info matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _) then throw s!"delivery reaches compilation via {path.reverse}"
    let mut next := #[]
    if let some target := Compiler.getImplementedBy? env n then next := next.push target
    if let some rewrite := replacements.find? n then next := next.push rewrite.toDeclName
    if let some body := info.value? (allowOpaque := info matches .opaqueInfo _) then
      next := next ++ body.getUsedConstants
    for dep in next do
      unless seen.contains dep do work := (dep,dep::path) :: work

private def source := true
private opaque wrapper : Bool := source
private def indirect := wrapper

private def deliveryName (name : Name) : Bool := Id.run do
  -- These source register bindings, the parked-channel state test and
  -- Onboard width reservation are compiler inputs. Check calls *to* them.
  if compilationStep (privateToUserName name) then return false
  let .str _ field := privateToUserName name | return false
  unless field.toList.head?.any Char.isLower do return false
  let f := field.toLower
  return ["link","bind","admit"].any fun key => f.startsWith key || f.endsWith key

run_cmd do
  let env ← getEnv
  let some impl := Compiler.getImplementedBy? env ``Lean.Expr.foldConsts
    | throwError "missing replacement fixture"
  for (root,target) in [(``indirect,``source),(``Lean.Expr.foldConsts,impl),(``List.map,``List.mapTR)] do
    let .error msg := check env [root] (· == target) | throwError "missed {root} redirect"
    unless msg.startsWith "delivery reaches compilation" do throwError msg
  for n in [`Example.rebind,`Example.linkPrimary,`Example.bindImages,`Example.admitAll] do
    unless deliveryName n do throwError "missed delivery entry {n}"
  for n in [``RTMQ.Assembly.prepareObject,``CatSeq.Source.ControlIR.prepare,
      ``RTMQ.Lowering.IslandScheduler.prepareDetailed] do
    unless compiler env n do throwError "missed compilation target {n}"
  let mut roots := [``CatSeq.Primary.Resident.link,``CatSeq.DeploymentPlan.Registered.bind,
    ``CatSeq.DeploymentPlan.Standalone.bind,``CatSeq.Experiment.ScanProgram.link,
    ``CatSeq.Experiment.Object.link,``CatSeq.Primary.Replacement.plan,
    ``CatSeq.Primary.Replacement.Staged.commit,``CatSeq.DeploymentPlan.Images.admit,
    ``CatSeq.Install.link,``CatSeq.Install.verifyInstallation,
    ``RTMQ.Fragment.link,``RTMQ.Fragment.SerialTemplate.fill,
    ``RTMQ.Lowering.RTProgramCompiler.linkMembers,``RTMQ.Lowering.ProgramCFG.link,
    ``Pipeline.RTMQ.Host.Shot.bind,``Pipeline.RTMQ.Onboard.Installation.bind,
    ``Pipeline.RTMQ.Onboard.LocalScan.bind,``CatSeq.Syscall.CarrierCall.bind]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Pipeline,`RTMQ,`Conversion,`CatSeq].contains mod.getRoot do continue
    for info in data.constants do
      if deliveryName info.name then roots := info.name :: roots
  -- Runtime rows may encode inputs and execute the installed loop.
  -- Neither entry may invoke compilation or point certification.
  if let .error e := check env [``Pipeline.RTMQ.Onboard.LocalScan.bind,
      ``Pipeline.RTMQ.Onboard.LocalScan.replay] (fun n => compiler env n ||
        [``CatSeq.ShotRequest.certify,``RTMQ.Lowering.certifyShot,
         ``RTMQ.Lowering.IslandChecker.checkPoint,``RTMQ.Lowering.IslandChecker.check].contains n) then
    throwError e
  if let .error e := check env roots (compiler env) then throwError e

end Delivery

-- Look through wrappers, including private definitions and proof values.
-- Iteration over board ids, program instructions and schema columns is legal.
private def pointRoots := NameSet.ofList [
  ``CatSeq.Syscall.CarrierCall.bind, ``CatSeq.compileFragment, ``CatSeq.compileCached, ``CatSeq.CompileM.elaborateForLink,
  ``CatSeq.CheckedTransition.checkMachine, ``CatSeq.Entry.prepare, ``CatSeq.DeploymentPlan.compile,
  ``Pipeline.RTMQ.Onboard.compileTemplate, ``Pipeline.RTMQ.Onboard.compileDomain,
  ``Pipeline.RTMQ.Onboard.LocalScan.replay,
  ``RTMQ.Lowering.IslandChecker.check, ``RTMQ.Lowering.IslandChecker.checkPoint,
  ``RTMQ.Lowering.certifyShot, ``CatSeq.ShotRequest.certify,
  ``CatSeq.compile, ``CatSeq.compileWithResult, ``CatSeq.CompileM.runRTProgram,
  ``CatSeq.compileLinked, ``RTMQ.Spec.runImage,
  ``Pipeline.RTMQ.Host.compile, ``Pipeline.RTMQ.Host.compileTemplate,
  ``CatSeq.compileSeqLinked, ``RTMQ.Lowering.compileRTProgram]

private def rowType (e : Expr) := (e.find? fun t =>
  t.isAppOf `CatSeq.Template.Binding || t.isAppOf `CatSeq.ShotRequest ||
  t.isAppOf `RTMQ.IR.ParamDomain.Index ||
  (t.isAppOfArity `List 1 && t.appArg!.isAppOfArity `Prod 2 &&
    t.appArg!.appArg!.isConstOf `CatSeq.Template.Value)).isSome

private def spanSize (e : Expr) := (e.find? (·.isAppOf `RTMQ.IR.ParamDomain.span)).isSome

private def enumeration? (consumers : NameSet) (body : Expr) :=
  (body.find? fun e => Id.run do
    unless e.isApp do return false
    let some name := e.getAppFn.constName? | return false
    let args := e.getAppArgs
    let name := privateToUserName name
    match name with
    | `Nat.decidableForallFin | `Nat.decidableExistsFin =>
      let some bound := args[0]? | return false
      -- A synchronized shot quantifies over the rig's boards, even when
      -- its record type mentions execution. Finite bindings are different.
      if bound.isAppOfArity ``Array.size 2 && bound.appArg!.isAppOf ``RTMQ.IR.Rig.boards then
        return false
      return spanSize bound || e.getUsedConstants.any consumers.contains
    | `Nat.forM | `Nat.fold | `Nat.foldRev | `Fin.foldl | `Fin.foldr | `List.ofFn
    | `List.finRange | `List.range
    | `Array.range | `Array.ofFn | `Vector.ofFn | `RTMQ.Lowering.IslandChecker.collect
    | `RTMQ.Lowering.RTProgramCompiler.gather =>
      -- Vector.ofFn takes n before the type. List and Array take the type first.
      let slot := match name with
        | `Nat.forM => 2
        | `Nat.fold | `Nat.foldRev | `Fin.foldl | `Fin.foldr | `List.ofFn | `Array.ofFn => 1
        | _ => 0
      let some size := args[slot]? | return false
      return spanSize size ||
        (rowType size && e.getUsedConstants.any consumers.contains)
    | `List.map | `List.mapM | `List.all | `List.any | `List.foldl | `List.foldlM
    | `Array.map | `Array.mapM | `Array.all | `Array.any | `Array.foldl | `Array.foldlM
    | `List.filterMap | `Array.filterMap | `List.flatMap | `Array.flatMap
    | `List.allM | `List.anyM | `Array.allM | `Array.anyM | `List.foldr | `Array.foldr
    | `List.forM | `Array.forM | `ForIn.forIn | `ForIn'.forIn' =>
      if args[1]?.any (·.isConstOf `Std.Legacy.Range) &&
          (name == `ForIn.forIn && args[5]?.any spanSize ||
           name == `ForIn'.forIn' && args[6]?.any spanSize) &&
          e.getUsedConstants.any consumers.contains then return true
      let column := match name with
        | `List.allM | `List.anyM | `List.forM | `List.mapM | `ForIn.forIn | `ForIn'.forIn' => 2
        | `List.foldlM => 3
        | `List.foldl => 1
        | _ => 0
      return args[column]?.any rowType && e.getUsedConstants.any consumers.contains
    | _ => return false)

run_cmd do
  let env ← getEnv
  let header := env.header
  let mut modules := #[]
  for mod in header.moduleNames, data in header.moduleData do
    unless [`RTMQ,`CatSeq,`Conversion,`Pipeline,`Scheduling,`Tests,`Examples].any
        (·.isPrefixOf mod) do continue
    modules := modules.push (mod,data.constants)
  let consumers := Production.downstream (Production.graph env modules true) pointRoots
  for (_,constants) in modules do
    for c in constants do
      if retired c.name then throwError "retired declaration {c.name}"
      let some body := c.value? (allowOpaque := c matches .opaqueInfo _) | continue
      let deps := body.getUsedConstants
      let usesPoint := deps.any consumers.contains
      unless usesPoint || deps.contains `RTMQ.IR.ParamDomain.span do continue
      if let some e := enumeration? consumers body then
        throwError "parameter enumeration in {c.name} via {e.getAppFn}"
  -- Elaborate prohibited terms as data. They must be rejected without
  -- executing them or adding compiled enumerators to the environment.
  Elab.Command.liftTermElabM do
    let reject (stx : Syntax) := do
      let e ← Elab.Term.elabTermAndSynthesize stx none
      unless (enumeration? consumers (← instantiateMVars e)).isSome do
        throwErrorAt stx "parameter enumeration escaped the dependency guard"
    reject (← `(fun (d : RTMQ.IR.ParamDomain) (mk : Nat → CatSeq.ProgramM Tests.Host.rack Unit) =>
      (do
        for i in [:d.span+1] do
          discard (Tests.ManualExamples.linkedImages Tests.Host.fabric (mk i))
        : Except String Unit)))
    reject (← `(fun (args : List (List (String × CatSeq.Template.Value)))
        (mk : List (String × CatSeq.Template.Value) → CatSeq.ProgramM Tests.Host.rack Unit) =>
      args.map (fun row => Tests.ManualExamples.linkedImages Tests.Host.fabric (mk row))))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) =>
      Nat.forM (d.span+1) (fun _ _ => (pure () : Except String Unit))))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => Nat.fold (d.span+1) (fun i _ n => i+n) 0))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => Nat.foldRev (d.span+1) (fun i _ n => i+n) 0))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => Fin.foldl (d.span+1) (fun n i => n+i.val) 0))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => Fin.foldr (d.span+1) (fun i n => n+i.val) 0))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => List.ofFn (n := d.span+1) (fun i => i.val)))
    reject (← `(fun {r : RTMQ.IR.Rig} {s : CatSeq.Template.Schema}
        (c : CatSeq.Syscall.CarrierCall r s) (rows : List (CatSeq.Template.Binding s)) =>
      rows.mapM fun b => do return (← c.bind 1 (fun _ => none)) b))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => Vector.ofFn (n := d.span+1) (fun i => i.val)))
    reject (← `(fun (s : CatSeq.Template.Schema)
        (plan : CatSeq.Source.Schedule Tests.Host.rack s)
        (rows : List (CatSeq.Template.Binding s)) =>
      rows.forM (fun b => discard (Pipeline.RTMQ.Host.compile plan b))))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) => List.finRange (d.span + 1)))
    reject (← `(fun (d : RTMQ.IR.ParamDomain) (p : d.Index → Bool) =>
      decide (∀ i : d.Index, p i = true)))
    reject (← `(fun {r : RTMQ.IR.Rig} {d : RTMQ.IR.ParamDomain}
        (a : CatSeq.LinkedArtifact r d) (i : d.Index)
        (q : Fin 3 → CatSeq.ShotRequest a i Unit)
        (h : decide (∀ j : Fin 3, (q j).certify.isSome = true) = true) =>
      (⟨(),of_decide_eq_true h⟩ : Subtype (fun _ : Unit => ∀ j : Fin 3, (q j).certify.isSome = true))))
    reject (← `(fun {r : RTMQ.IR.Rig} {d : RTMQ.IR.ParamDomain}
        (a : CatSeq.LinkedArtifact r d) (i : d.Index)
        (rows : List (CatSeq.ShotRequest a i Unit)) =>
      rows.all (fun q => q.certify.isSome)))
    reject (← `(fun (s : CatSeq.Template.Schema) (rows : List (CatSeq.Template.Binding s))
        (mk : CatSeq.Template.Binding s → CatSeq.ProgramM Tests.Host.rack Unit) =>
      rows.map (fun b => Tests.ManualExamples.linkedImages Tests.Host.fabric (mk b))))


run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name,info) in env.constants.toList do
    let n := privateToUserName name
    if (`Tests).isPrefixOf n || (`Examples).isPrefixOf n then
      if info.isUnsafe then
        throwError "{name} rejected (non-safe declaration)"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} rejected: depends on {dep}"

def run : IO Unit := do
  let binDir := (← IO.appPath).parent.getD "."
  let script := binDir / ".." / ".." / ".." / "tools" / "test_dependencies.py"
  IO.print (← IO.Process.run {cmd := "python3", args := #["-B", script.toString]})
  Features.Sequencing.check
  Features.Realtime.check
  Features.Boards.check
  Features.Scheduling.check
  Features.RTPrograms.check
  Features.Export.check

end Tests

def main : IO UInt32 := do
  try
    Tests.run
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
