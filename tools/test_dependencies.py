"""Offline dependency tests, including the checkout used for lake test."""

import tempfile
import unittest
from pathlib import Path

from check_dependencies import ROOT, check, coverage, frontend_violations, sources, unregistered_stages, violations


class Boundaries(unittest.TestCase):
    def test_repository(self):
        check(ROOT)

    def test_new_frontend_reaches_machine(self):
        start, helper = "CatSeq", "CatSeq.DSL.New"
        for leaf in ("RTMQ.Machine.Words", "RTMQ.Conversion.FuncToMachine.RTFuncCompiler",
                     "RTMQ.Linking.Linker", "RTMQ.Checker.History", "RTMQ.Replay.ImageReplay",
                     "Scheduling.Timeline", "Conversion", "Pipeline.RTMQ", "CatSeq.Artifact"):
            with self.subTest(leaf=leaf):
                graph = {start: [helper], helper: [leaf], leaf: []}
                self.assertCountEqual(frontend_violations(graph), [
                    f"forbidden frontend dependency {start} -> {helper} -> {leaf}",
                    f"forbidden frontend dependency {helper} -> {leaf}",
                ])

    def test_profile_exposure(self):
        src, rig, spec = "CatSeq.New", "RTMQ.Profile.Rig", "RTMQ.Spec.RtCore"
        graph = {src: [rig], rig: [spec], spec: []}
        self.assertEqual(list(frontend_violations(graph)), [])
        graph[src].append(spec)
        self.assertEqual(list(frontend_violations(graph)), [
            f"forbidden frontend dependency {src} -> {spec}"
        ])

    def test_audit_cannot_hide_missing_frontend_export(self):
        graph = {"CatSeq": [], "CatSeq.New": [], "CatSeq.Audit": ["CatSeq", "CatSeq.New"],
                 "RTMQ.SpecAudit": [], "RTMQ.Audit": ["RTMQ.SpecAudit"],
                 "Tests": ["RTMQ.Audit", "CatSeq.Audit"]}
        self.assertEqual(list(coverage(graph, set())), ["missing from CatSeq: CatSeq.New"])

    def test_extracted_library_coverage(self):
        graph = {"RTMQ.SpecAudit": [], "RTMQ.Audit": ["RTMQ.SpecAudit"],
                 "CatSeq.Audit": [], "Tests": ["CatSeq.Audit", "RTMQ.Audit"]}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("Pipeline", "Conversion"):
                (root / name).mkdir()
                (root / name / "New.lean").touch()
            modules = sources(root, [{}])
        self.assertEqual(set(modules), {"Conversion.New", "Pipeline.New"})
        graph.update({name: [] for name in modules})
        self.assertCountEqual(coverage(graph, set()),
                              ["missing from Conversion.Audit: Conversion.New", "missing from Pipeline.Audit: Pipeline.New"])
        graph["Conversion.New"] = ["Pipeline.New"]
        self.assertEqual(list(violations(graph)), [
            "forbidden import Conversion.New -> Pipeline.New"
        ])

    def test_new_lowering_needs_a_contract(self):
        self.assertEqual(list(unregistered_stages([
            "Pipeline.RTMQ.Onboard.NewCodec", "Conversion.CatSeqToRTMQ.Device.NewOp",
            "RTMQ.Conversion.FuncToMachine.NewInst",
        ])), [])
        for name in ("Conversion.Shortcut", "Pipeline.Other", "Pipeline.RTMQ.FastBinder",
                     "Conversion.CatSeqToRTMQ.NewRF.Lower", "RTMQ.Conversion.Backdoor"):
            with self.subTest(name=name):
                self.assertEqual(list(unregistered_stages([name])),
                                 [f"unregistered lowering stage: {name}"])

    def test_control_seam_does_not_mask_a_second_path(self):
        base = "Conversion.CatSeqToRTMQ."
        entry, seam, island, bypass = [base + s for s in (
            "Control.Region", "Control.Timed", "Indexed.Dispatch", "Control.New",
        )]
        graph = {entry: [seam, bypass], seam: [island], island: [], bypass: [island]}
        self.assertCountEqual(violations(graph), [
            f"forbidden import {bypass} -> {island}",
        ])

        for suffix in ("Point", "Parallel", "New", "Point.Core", "Parallel.State"):
            forbidden = base + "Indexed." + suffix
            graph = {entry: [seam], seam: [island], island: [forbidden], forbidden: []}
            self.assertCountEqual(violations(graph), [
                f"forbidden import {entry} -> {seam} -> {island} -> {forbidden}",
                f"forbidden import {seam} -> {island} -> {forbidden}",
            ])

    def test_shared_decisions_cannot_reach_machine_adapters(self):
        base = "Conversion.CatSeqToRTMQ.Device."
        for name in ("Timed", "Operand", "Linear", "Shadow", "Expansion", "Ttl", "Ordinary", "WidthCall", "Inbox"):
            for target in (base + "SubM", "RTMQ.Linking.Linker", "RTMQ.Replay.ImageReplay"):
                with self.subTest(name=name, target=target):
                    self.assertEqual(list(violations({base + name: [target], target: []})),
                                     [f"forbidden import {base + name} -> {target}"])

    def test_expansion_uses_only_decision_inputs(self):
        base = "Conversion.CatSeqToRTMQ.Device."
        expand, shadow, linear, sub = (base + x for x in ("Expansion", "Shadow", "Linear", "SubM"))
        graph = {expand: [shadow, linear], shadow: [], linear: []}
        self.assertEqual(list(violations(graph)), [])
        graph.update({shadow: [sub], sub: []})
        self.assertCountEqual(violations(graph), [
            f"forbidden import {expand} -> {shadow} -> {sub}",
            f"forbidden import {shadow} -> {sub}",
        ])

    def test_ordinary_projection_cannot_hide_a_machine_adapter(self):
        base = "Conversion.CatSeqToRTMQ.Device."
        shared, ttl, helper = (base + name for name in ("Ordinary", "Ttl", "LocalSequence"))
        self.assertEqual(list(violations({shared: [ttl], ttl: []})), [])
        graph = {shared: [ttl], ttl: [helper], helper: []}
        self.assertCountEqual(violations(graph), [
            f"forbidden import {shared} -> {ttl} -> {helper}",
            f"forbidden import {ttl} -> {helper}",
        ])

    def test_allowed(self):
        graph = {
            "RTMQ.Machine.Board": ["RTMQ.Profile.Rig", "RTMQ.Contracts.Relocation"],
            "RTMQ.Profile.Rig": [],
            "Conversion.CatSeqToRTMQ.Control.Entry": ["Conversion.CatSeqToRTMQ.Device.Inbox"],
            "Conversion.CatSeqToRTMQ.Device.Inbox": [],
            "Conversion.CatSeqToRTMQ.Control.Timed": ["Conversion.CatSeqToRTMQ.Indexed.Dispatch"],
            "Conversion.CatSeqToRTMQ.Indexed.Dispatch": [],
            "RTMQ.Contracts.Relocation": ["RTMQ.Spec.Boards"],
            "RTMQ.Spec.Boards": [],
        }
        self.assertEqual(list(violations(graph)), [])

    def test_scheduling(self):
        model = "Scheduling.Dialect.Problem"
        for dep in ["CatSeq.Units", "RTMQ.Profile.Rig", "Tests.Entry"]:
            with self.subTest(dep=dep):
                self.assertEqual(list(violations({model: [dep], dep: []})), [
                    f"forbidden import {model} -> {dep}",
                ])

    def test_scheduler_proof_boundary(self):
        for src, dst in [
            ("Scheduling.Dialect.Time", "Scheduling.Timeline"),
            ("Scheduling.Verification", "Scheduling.Placement"),
            ("Scheduling.Atomic", "Scheduling.Placement"),
        ]:
            with self.subTest(src=src, dst=dst):
                self.assertEqual(list(violations({src: [dst], dst: []})),
                                 [f"forbidden import {src} -> {dst}"])

    def test_conversion_core(self):
        key = "CatSeq.Dialect.Param.Identity"
        scope = "CatSeq.Analysis.ReadScope"
        core = "Conversion.Core.Bindings"
        graph = {core: [key], scope: [key], key: []}
        self.assertEqual(list(violations(graph)), [])
        for dep in ["RTMQ.Profile.Rig", "RTMQ.Spec.ISA", "CatSeq.Dialect.Param.Expr"]:
            with self.subTest(dep=dep):
                bad = {**graph, key: [dep], dep: []}
                self.assertEqual(list(violations(bad)), [
                    f"forbidden import {core} -> {key} -> {dep}",
                    f"forbidden import {scope} -> {key} -> {dep}",
                    f"forbidden import {key} -> {dep}",
                ])

    def test_target_dialect_order(self):
        layers = ["RTMQ.Dialect." + name for name in
                  ("Board.Operation", "Func.RTFunc", "Schedule.RigidIsland", "Program.RTProgram")]
        for earlier, later in zip(layers, layers[1:]):
            self.assertEqual(list(violations({earlier: [], later: [earlier]})), [])
            self.assertEqual(list(violations({later: [], earlier: [later]})),
                             [f"forbidden import {earlier} -> {later}"])

    def test_controller_boundaries(self):
        for src, dst in [
            ("RTMQ.Controller.Model", "CatSeq.Controller.Coordinator"),
            ("CatSeq.Controller.Worker", "RTMQ.Assembly.Builder"),
            ("CatSeq.Controller.Program", "RTMQ.Controller.Emission"),
            ("RTMQ.Controller.Execution", "RTMQ.Controller.Emission"),
            ("CatSeq.Controller.Coordinator", "Pipeline.RTMQ.Controller"),
            ("CatSeq.Controller.Worker", "Conversion.CatSeqToRTMQ.Control.Shell"),
            ("CatSeq.DSL.Entry", "CatSeq.Controller.Program"),
            ("CatSeq.DSL.Entry", "Conversion.CatSeqToRTMQ.Control.Entry"),
            ("Conversion.CatSeqToRTMQ.Control.Entry", "CatSeq.Controller.Program"),
            ("Conversion.CatSeqToRTMQ.Control.Entry", "Conversion.CatSeqToRTMQ.Indexed.Point"),
            ("Conversion.CatSeqToRTMQ.Control.Entry", "Conversion.CatSeqToRTMQ.Func.RTProjection"),
            ("Conversion.CatSeqToRTMQ.Control.Entry", "Conversion.CatSeqToRTMQ.Device.Ttl"),
            ("Conversion.CatSeqToRTMQ.Control.Timed", "Conversion.CatSeqToRTMQ.Indexed.Island"),
            ("Conversion.CatSeqToRTMQ.Control.FlexCall", "RTMQ.Controller.Dispatch"),
            ("RTMQ.Controller.Recovery", "RTMQ.Assembly.Builder"),
            ("RTMQ.Controller.Dispatch", "RTMQ.Conversion.ProgramToMachine.RTProgramCompiler"),
            ("RTMQ.Assembly.Builder", "RTMQ.Dialect.Program.RTProgram"),
            ("RTMQ.Conversion.ControlToMachine.Barrier", "RTMQ.Controller.Dispatch"),
            ("CatSeq.DSL.TaskTable", "Conversion.CatSeqToRTMQ.Indexed.Transition"),
            ("Conversion.CatSeqToRTMQ.Indexed.Transition", "RTMQ.Controller.Dispatch"),
            ("Pipeline.RTMQ.Controller", "Pipeline.RTMQ.Host"),
            ("Pipeline.RTMQ.Controller", "Pipeline.RTMQ.Experiment.Run"),
            ("Pipeline.RTMQ.Controller", "Pipeline.RTMQ.Onboard.Layout"),
            ("Pipeline.RTMQ.Controller", "CatSeq.DSL.TaskTable"),
            ("Pipeline.RTMQ.Controller", "Conversion.CatSeqToRTMQ.Indexed.Transition"),
        ]:
            with self.subTest(src=src, dst=dst):
                self.assertEqual(list(violations({src: [dst], dst: []})),
                                 [f"forbidden import {src} -> {dst}"])

    def test_transport_uses_machine_constructors(self):
        words = "RTMQ.Machine.Words"
        for consumer in ("RTMQ.Controller.Loader", "RTMQ.Controller.Onboard", "RTMQ.Machine.Flex"):
            with self.subTest(consumer=consumer):
                self.assertEqual(list(violations({consumer: [words], words: []})), [])
                self.assertEqual(list(violations({words: [consumer], consumer: []})),
                                 [f"forbidden import {words} -> {consumer}"])

    def test_machine_boundaries(self):
        for src, dst in [
            ("Linking.Linker", "Checker.IslandChecker"),
            ("Replay.ImageReplay", "Linking.Linker"),
            ("Assembly.Arithmetic", "Peripheral.DA8"),
            ("Assembly.Builder", "Controller.Dispatch"),
            ("Peripheral.Flex.Code", "Controller.Dispatch"),
            ("Controller.Dispatch", "Peripheral.Flex.Code"),
            ("Machine.Flex", "Conversion.FuncToMachine.Allocate"),
            ("Peripheral.Flex.Execution", "Peripheral.Flex.Code"),
            ("Peripheral.Flex.Execution", "Linking.Linker"),
            ("Peripheral.AD5791", "Spec.Boards.Flex"),
            ("Peripheral.Dac20", "Assembly.Arithmetic"),
        ]:
            start, dep = "RTMQ." + src, "RTMQ." + dst
            with self.subTest(start=start, dep=dep):
                self.assertEqual(list(violations({start: [dep], dep: []})),
                                 [f"forbidden import {start} -> {dep}"])

    def test_direct(self):
        for start, dep in [
            ("RTMQ", "CatSeq"),
            ("RTMQ.Audit", "CatSeq.Units"),
            ("RTMQ.SpecAudit", "RTMQ.Profile.Rig"),
            ("RTMQ.Spec.ISA", "CatSeq.Units"),
            ("RTMQ.Profile.Units", "RTMQ.Dialect.Func.Expr"),
            ("RTMQ.Profile.Rsp", "RTMQ.Dialect.Board.Plan"),
            ("RTMQ.Profile.Rsp", "RTMQ.Machine.Words"),
            ("CatSeq.Wiring", "RTMQ.Dialect.Func.Expr"),
            ("CatSeq.Audit", "RTMQ.Audit"),
            ("CatSeq.Artifact", "Pipeline.RTMQ.Concrete"),
            ("Conversion.CatSeqToRTMQ.Func.Call", "CatSeq.Artifact"),
            ("RTMQ.Profile.Rig", "RTMQ.Linking.Linker"),
            ("RTMQ.Profile.Rig", "RTMQ.Contracts.Relocation"),
            ("RTMQ.Profile.Rig", "RTMQ.Machine.Board"),
            ("RTMQ.Dialect.Board.Operation", "RTMQ.Machine.Board"),
            ("RTMQ.Dialect.Func.RTFunc", "RTMQ.Machine.Board"),
            ("RTMQ.Dialect.Program.Control", "RTMQ.Machine.Board"),
            ("RTMQ.Profile.Rig", "RTMQ.Dialect.Board.Operation"),
            ("RTMQ.Dialect.Program.Control", "RTMQ.Dialect.Schedule.RigidIsland"),
            ("RTMQ.Dialect.Board.Rwg", "RTMQ.Contracts.Environment"),
            ("RTMQ.Dialect.Board.Operation", "RTMQ.Conversion.BoardToSchedule.Peripheral"),
            ("RTMQ.Peripheral.Flex.Code", "CatSeq.Artifact"),
            ("CatSeq.Dialect.Device.Operation", "CatSeq.Dialect.Seq.Block"),
            ("CatSeq.Dialect.Control.Flow", "CatSeq.Dialect.Seq.Block"),
            ("CatSeq.Dialect.Seq.Block", "CatSeq.Analysis.Timing"),
            ("CatSeq.Dialect.Func.Callable", "CatSeq.DSL.Builder"),
            ("CatSeq.Analysis.Timing", "CatSeq.DSL.Builder"),
            ("CatSeq.DSL.MonadProgram", "Conversion.CatSeqToRTMQ.Indexed.Point"),
            ("CatSeq.DSL.Bundle", "Conversion.CatSeqToRTMQ.Indexed.Lifecycle"),
            ("CatSeq.DSL.Pulses", "RTMQ.Machine.Words"),
            ("CatSeq.DSL.New", "Conversion.CatSeqToRTMQ.Indexed.Pulses"),
            ("CatSeq.DSL.New", "Pipeline.RTMQ"),
            ("Conversion.CatSeqToRTMQ.Device.Ttl", "Conversion.CatSeqToRTMQ.Indexed.State"),
            ("Conversion.CatSeqToRTMQ.Device.Call", "Conversion.CatSeqToRTMQ.Indexed.State"),
            ("Conversion.CatSeqToRTMQ.Device.Call", "Pipeline.RTMQ.Deployment.Receiver"),
            ("Conversion.CatSeqToRTMQ.Device.Shadow", "Conversion.CatSeqToRTMQ.Func.Call"),
            ("Conversion.CatSeqToRTMQ.Func.Emit", "Pipeline.RTMQ.Host"),
            ("Conversion.CatSeqToScheduling.Bounds", "RTMQ.Dialect.Board.Plan"),
            ("Conversion.CatSeqToScheduling.Bounds", "Scheduling.Timeline"),
            ("Conversion.CatSeqToRTMQ.Func.Call", "Conversion.CatSeqToRTMQ.Indexed.State"),
            ("Conversion.CatSeqToRTMQ.Func.RTProjection", "Conversion.CatSeqToRTMQ.Indexed.Core"),
            ("Conversion.CatSeqToRTMQ.Schedule.RF", "Conversion.CatSeqToRTMQ.Host.Setup"),
            ("Conversion.CatSeqToRTMQ.Schedule.Projection", "RTMQ.Conversion.BoardToSchedule.Peripheral"),
            ("Conversion.CatSeqToRTMQ.Host.Setup", "Pipeline.RTMQ.Host.Layout"),
            ("Pipeline.RTMQ.Host", "Pipeline.RTMQ.Concrete"),
            ("Pipeline.RTMQ.Host.Layout", "Conversion.CatSeqToRTMQ.Indexed.Point"),
            ("Pipeline.RTMQ.Concrete", "Pipeline.RTMQ.Host"),
            ("Pipeline.RTMQ.Concrete", "Conversion.CatSeqToRTMQ.Host.Island"),
            ("Conversion.CatSeqToRTMQ.Schedule.Projection", "RTMQ.Linking.Linker"),
            ("Conversion.CatSeqToRTMQ.Host.Island", "Conversion.CatSeqToRTMQ.Indexed.Point"),
            ("Conversion.CatSeqToRTMQ.Func.Call", "Conversion.CatSeqToRTMQ.Host.Setup"),
            ("CatSeq.DSL.RTDef", "Conversion.CatSeqToRTMQ.Func.RTProjection"),
            ("CatSeq.Dialect.Func.Callable", "CatSeq.DSL.Callable"),
            ("CatSeq.Dialect.Param.Expr", "CatSeq.Dialect.Time"),
            ("CatSeq.Dialect.Param.Schema", "CatSeq.Dialect.Time.FromExpr"),
            ("CatSeq.Dialect.Time", "Pipeline.RTMQ.Host"),
            ("CatSeq.Dialect.Param.Operand", "RTMQ.Linking.Linker"),
            ("CatSeq.Wiring", "Conversion.CatSeqToRTMQ.Indexed.Point"),
            ("CatSeq.Dialect.Seq.Program", "Conversion.CatSeqToRTMQ.Host.Island"),
            ("CatSeq.Dialect.Device.Operation", "RTMQ.Linking.Linker"),
            ("RTMQ.Conversion.FuncToMachine.Allocate", "RTMQ.Checker.RegAllocChecker"),
            ("RTMQ.Checker.RegAllocChecker", "RTMQ.Conversion.FuncToMachine.Allocate"),
            ("RTMQ.Conversion.ScheduleToMachine.BoardPlan", "RTMQ.Checker.IslandChecker"),
            ("Main", "Tests.MinimalClosedLoop"),
        ]:
            with self.subTest(start=start):
                self.assertEqual(list(violations({start: [dep], dep: []})),
                                 [f"forbidden import {start} -> {dep}"])

    def test_source_cannot_reach_compilation_via_helpers(self):
        for target in ("Conversion.CatSeqToRTMQ.Indexed.Core", "RTMQ.Conversion.ScheduleToMachine.Wait"):
            with self.subTest(target=target):
                graph = {
                    "CatSeq.DSL.Builder": ["CatSeq.DSL.Pulses"],
                    "CatSeq.DSL.Pulses": [target],
                    target: [],
                }
                self.assertEqual(list(violations(graph)), [
                    f"forbidden import CatSeq.DSL.Builder -> CatSeq.DSL.Pulses -> {target}",
                    f"forbidden import CatSeq.DSL.Pulses -> {target}",
                ])

    def test_compilation_consumes_source(self):
        graph = {
            "Conversion.CatSeqToRTMQ.Host.Schedule": ["CatSeq.DSL.Builder"],
            "CatSeq.DSL.Builder": ["CatSeq.DSL.MonadProgram.Device"],
            "CatSeq.DSL.MonadProgram.Device": ["CatSeq.Dialect.Device.Operation"],
            "CatSeq.Dialect.Device.Operation": ["RTMQ.Profile.Rig"],
            "RTMQ.Profile.Rig": [],
        }
        self.assertEqual(list(violations(graph)), [])

    def test_backend_cannot_forward_to_frontend(self):
        graph = {
            "RTMQ.Peripheral.DA8": ["RTMQ.Assembly.Arithmetic"],
            "RTMQ.Assembly.Arithmetic": ["Conversion.CatSeqToRTMQ.Func.Assembly"],
            "Conversion.CatSeqToRTMQ.Func.Assembly": [],
        }
        self.assertCountEqual(violations(graph), [
            "forbidden import RTMQ.Peripheral.DA8 -> RTMQ.Assembly.Arithmetic -> Conversion.CatSeqToRTMQ.Func.Assembly",
            "forbidden import RTMQ.Assembly.Arithmetic -> Conversion.CatSeqToRTMQ.Func.Assembly",
        ])

    def test_transitive(self):
        graph = {
            "CatSeq.Wiring": ["CatSeq.Dialect.Device.Channel"],
            "CatSeq.Dialect.Device.Channel": ["CatSeq.Artifact"],
            "CatSeq.Artifact": [],
        }
        self.assertEqual(list(violations(graph)), [
            "forbidden import CatSeq.Wiring -> CatSeq.Dialect.Device.Channel -> CatSeq.Artifact",
            "forbidden import CatSeq.Dialect.Device.Channel -> CatSeq.Artifact"
        ])

    def test_wiring_excludes_target_execution(self):
        for target in ("Board.Operation", "Schedule.RigidIsland", "Func.RTFunc"):
            module = "RTMQ.Dialect." + target
            with self.subTest(module=module):
                graph = {
                    "CatSeq.Wiring": ["CatSeq.Dialect.Device.Channel"],
                    "CatSeq.Dialect.Device.Channel": [module],
                    module: [],
                }
                self.assertEqual(list(violations(graph)), [
                    f"forbidden import CatSeq.Wiring -> CatSeq.Dialect.Device.Channel -> {module}"
                ])

    def test_outer_audit_does_not_replace_inner_audit(self):
        graph = {
            "RTMQ.SpecAudit": [],
            "RTMQ.Spec.New": [],
            "RTMQ.Audit": ["RTMQ.SpecAudit", "RTMQ.Spec.New"],
            "CatSeq.Audit": ["RTMQ.Audit"],
            "Tests": ["RTMQ.Audit"],
        }
        self.assertCountEqual(coverage(graph, set()), [
            "missing from RTMQ.SpecAudit: RTMQ.Spec.New",
            "missing from Tests: CatSeq.Audit",
        ])

    def test_resolution_is_independent_of_delivery(self):
        start = "Conversion.CatSeqToRTMQ.Device.Resolution"
        for dep in ("Conversion.CatSeqToRTMQ.Device.Timed", "Scheduling.Timeline"):
            self.assertEqual(list(violations({start: [dep], dep: []})), [])
        for dep in ("Conversion.CatSeqToRTMQ.Device.SubM", "Conversion.CatSeqToRTMQ.Host.Island",
                    "RTMQ.Conversion.ScheduleToMachine.IslandScheduler", "RTMQ.Replay.ImageReplay"):
            with self.subTest(dep=dep):
                self.assertEqual(list(violations({start: [dep], dep: []})),
                                 [f"forbidden import {start} -> {dep}"])

    def test_observation_does_not_consume_emitted_plans(self):
        source = "CatSeq.Semantics.History"
        bridge = "Conversion.CatSeqToRTMQ.Observation.Epoch"
        pins = "Conversion.CatSeqToRTMQ.Observation.Master"
        self.assertEqual(list(violations({bridge: [source, pins], pins: [], source: []})), [])
        for oracle in (source, bridge, pins):
            for forbidden in ("Conversion.CatSeqToRTMQ.Device.Resolution", "RTMQ.Checker.ShotHistory",
                              "RTMQ.Linking.Linker", "Conversion.CatSeqToRTMQ.Indexed.Pulses",
                              "RTMQ.Conversion.ScheduleToMachine.IslandScheduler", "RTMQ.Assembly.ClockData",
                              "Scheduling.Timeline", "Pipeline.RTMQ.Concrete"):
                with self.subTest(oracle=oracle, forbidden=forbidden):
                    graph = {oracle: [forbidden], forbidden: []}
                    self.assertEqual(list(violations(graph)), [
                        f"forbidden import {oracle} -> {forbidden}"
                    ])
        for forbidden in (bridge, "RTMQ.Replay.ImageReplay"):
            self.assertTrue(list(violations({source: [forbidden], forbidden: []})))
        graph = {bridge: [pins], pins: ["RTMQ.Linking.Linker"], "RTMQ.Linking.Linker": []}
        self.assertIn(f"forbidden import {bridge} -> {pins} -> RTMQ.Linking.Linker", list(violations(graph)))

    def test_projection_cannot_reach_host_through_helpers(self):
        graph = {
            "Conversion.CatSeqToRTMQ.Schedule.Projection": ["CatSeq.Helper"],
            "CatSeq.Helper": ["Conversion.CatSeqToRTMQ.Host.Setup"],
            "Conversion.CatSeqToRTMQ.Host.Setup": [],
        }
        self.assertEqual(list(violations(graph)), [
            "forbidden import Conversion.CatSeqToRTMQ.Schedule.Projection -> "
            "CatSeq.Helper -> Conversion.CatSeqToRTMQ.Host.Setup"
        ])

    def test_unregistered(self):
        graph = {"RTMQ.SpecAudit": [], "RTMQ.Audit": ["RTMQ.SpecAudit"],
                 "CatSeq.Audit": ["RTMQ.Audit", "RTMQ.New"],
                 "RTMQ.New": [], "Tests": ["CatSeq.Audit"], "Tests.Extra": [], "CatSeq.New": []}
        self.assertCountEqual(coverage(graph, set()), [
            "missing from RTMQ.Audit: RTMQ.New",
            "missing from CatSeq: CatSeq.New",
            "missing from CatSeq.Audit: CatSeq.New",
            "missing from Tests: Tests.Extra",
            "missing Lake library root for Tests.Extra",
        ])


if __name__ == "__main__":
    unittest.main()
