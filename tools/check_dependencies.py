"""Check local imports with Lean's header parser, without building or importing any module."""

from collections import deque
import json
from pathlib import Path
import subprocess
import tomllib


ROOT = Path(__file__).resolve().parents[1]


PRODUCTION = {"CatSeq", "RTMQ", "Scheduling", "Conversion", "Pipeline"}
SOURCE_DIRS = PRODUCTION | {"Examples", "Tests"}


def sources(root, libraries):
    # The most specific Lake source directory owns a file.
    dirs = {root / lib.get("srcDir", ".") for lib in libraries}
    paths = list(root.glob("*.lean"))
    for folder in sorted(SOURCE_DIRS):
        paths.extend((root / folder).rglob("*.lean"))
    files = {}
    for path in sorted(paths):
        base = max((d for d in dirs if d in path.parents), key=lambda d: len(d.parts))
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        if module in files:
            raise ValueError(f"duplicate module {module} in {path} and {files[module]}")
        files[module] = path
    return files


def imports(files):
    output = subprocess.check_output(["lean", "--deps-json", *files.values()], cwd=ROOT)
    graph = {}
    for name, header in zip(files, json.loads(output)["imports"], strict=True):
        if header["errors"]:
            raise ValueError("\n".join(header["errors"]))
        deps = {row["module"] for row in header["result"]["imports"]}
        for dep in deps - files.keys():
            if dep.split(".")[0] in SOURCE_DIRS | {"Main"}:
                raise ValueError(f"unresolved local import {name} -> {dep}")
        graph[name] = sorted(deps & files.keys())
    return graph


def paths_from(graph, start):
    paths = {start: [start]}
    todo = deque([start])
    while todo:
        name = todo.popleft()
        for dep in graph[name]:
            if dep not in paths:
                paths[dep] = [*paths[name], dep]
                todo.append(dep)
    return paths


def production(name):
    return name.split(".")[0] in PRODUCTION


# These modules expose the installed board profile, source operand types
# and control protocol. Keep this list independent of target_foundation.
DESCRIPTIONS = {
    "RTMQ.Profile.Rig", "RTMQ.Dialect.Program.Control", "RTMQ.Profile.Rsp",
    "RTMQ.Dialect.Board.RwgControl", "RTMQ.Profile.Units",
    "RTMQ.Controller.Protocol",
}

# The frozen board definitions transitively load their L0 execution model.
# Do not allow additional direct frontend imports just because they are in scope.
PROFILE_DEPS = {
    "RTMQ.Contracts.Layout", "RTMQ.Contracts.Storage",
    "RTMQ.Spec.HwProfile", "RTMQ.Spec.ISA", "RTMQ.Spec.RtCore", "RTMQ.Spec.DataCache",
    "RTMQ.Spec.CohNode", "RTMQ.Spec.Boards.Common",
    "RTMQ.Spec.Boards.Rwg", "RTMQ.Spec.Boards.Rsp",
    "RTMQ.Spec.Boards.Flex",
}


def frontend(name):
    return (name == "CatSeq" or name.startswith("CatSeq.")) and name not in {
        "CatSeq.Audit", "CatSeq.Artifact",
    }


def frontend_violations(graph):
    """Allow profile dependencies only through the installed descriptions."""
    for start in graph:
        if not frontend(start):
            continue
        for dep, path in paths_from(graph, start).items():
            if frontend(dep) or dep in DESCRIPTIONS:
                continue
            if len(path) == 2 or dep not in PROFILE_DEPS:
                yield "forbidden frontend dependency " + " -> ".join(path)


def target_foundation(name):
    return name in {"RTMQ.Profile.Rsp", "RTMQ.Profile.Units", "RTMQ.Profile.Rig", "RTMQ.Machine.Board", "RTMQ.Machine.Words", "Scheduling.Dialect.Time"} or name.startswith(
        ("RTMQ.Spec.", "RTMQ.Dialect.", "RTMQ.Contracts.")
    )


def permitted(start, dep, *, direct=True):
    if start == "Main":
        return production(dep) or dep.startswith("Examples.") or dep == "Tests.Probes"
    if start.startswith("Examples."):
        return production(dep) or dep.startswith("Examples.")
    if not production(start):
        return True
    if not production(dep):
        return False
    if start.startswith("Scheduling.Dialect.") or start == "Scheduling.Verification":
        return dep.startswith("Scheduling.Dialect.")
    if start == "Scheduling.Atomic":
        return dep.startswith("Scheduling.Dialect.") or dep == "Scheduling.Verification"
    if start.split(".")[0] == "Scheduling":
        return dep.split(".")[0] == "Scheduling"
    if start in {"RTMQ.SpecAudit", "RTMQ.Spec"} or start.startswith("RTMQ.Spec."):
        return dep.startswith("RTMQ.Spec.")
    if start == "RTMQ.Machine.Words":
        return dep.startswith("RTMQ.Spec.")
    if start.startswith("RTMQ.Linking."):
        return target_foundation(dep) or dep.startswith(("RTMQ.Linking.", "RTMQ.Machine."))
    if start.startswith("RTMQ.Replay."):
        return target_foundation(dep) or dep.startswith("RTMQ.Replay.")
    if start == "RTMQ.Checker.BoardState":
        return target_foundation(dep)
    if start in {"RTMQ.Controller.Protocol", "RTMQ.Controller.Model", "RTMQ.Controller.Recovery"}:
        return (target_foundation(dep)
                or (start != "RTMQ.Controller.Protocol" and dep == "RTMQ.Controller.Protocol")
                or (start == "RTMQ.Controller.Recovery" and dep in {
                    "RTMQ.Controller.Model", "RTMQ.Checker.BoardState",
                }))
    if start.startswith("RTMQ.Conversion.ControlToMachine."):
        return target_foundation(dep) or dep.startswith(("RTMQ.Machine.", "RTMQ.Linking.")) or (
            dep in {"RTMQ.Conversion.ScheduleToMachine.Wait", "Scheduling.Dialect.Boundary"}
        )
    if start == "RTMQ.Controller.Execution" and dep == "RTMQ.Controller.Emission":
        return False
    if start.startswith(("RTMQ.Controller.", "RTMQ.Assembly.")) and dep.startswith(
        ("RTMQ.Conversion.ProgramToMachine.", "RTMQ.Dialect.Program.RTProgram")
    ):
        return False
    if start.startswith("RTMQ.Assembly.") and dep.startswith(("RTMQ.Controller.", "RTMQ.Peripheral.")):
        return False
    if start.startswith("RTMQ.Peripheral.") and dep.startswith("RTMQ.Controller."):
        return False
    if start.startswith("RTMQ.Controller.") and dep.startswith("RTMQ.Peripheral."):
        return False
    if start in {"RTMQ.Machine.Flex", "RTMQ.Peripheral.Flex.Execution"}:
        return target_foundation(dep) or dep.startswith("RTMQ.Machine.") or dep == "RTMQ.Machine.Flex"
    if start == "RTMQ.Peripheral.AD5791":
        return False  # Pure chip encoding has no project imports.
    if start == "RTMQ.Peripheral.Dac20":
        return dep.startswith("RTMQ.Spec.") or dep == "RTMQ.Peripheral.AD5791"
    # Rig and the synchronization contract are available to channel declarations.
    # Environment consumes RTFunc, so it cannot be a back door into that layer.
    if start in {"RTMQ.Profile.Rig", "RTMQ.Profile.Rsp", "RTMQ.Profile.Units", "RTMQ.Contracts.Relocation"}:
        return dep.startswith("RTMQ.Spec.")
    if start == "RTMQ.Dialect.Program.Control":
        return dep.startswith("RTMQ.Spec.") or dep == "RTMQ.Profile.Rig"
    if start == "RTMQ.Machine.Board":
        return dep.startswith("RTMQ.Spec.") or dep in {"RTMQ.Contracts.Relocation", "RTMQ.Profile.Rig"}
    if start.startswith("RTMQ.Dialect."):
        if dep == "RTMQ.Machine.Board":
            return start.startswith(("RTMQ.Dialect.Schedule.", "RTMQ.Dialect.Program."))
        if dep.startswith("RTMQ.Dialect."):
            layers = ("Board", "Func", "Schedule", "Program")
            src, dst = start.split(".")[2], dep.split(".")[2]
            return src in layers and dst in layers and layers.index(dst) <= layers.index(src)
        return target_foundation(dep) and dep != "RTMQ.Contracts.Environment"
    if start.startswith(("RTMQ.Conversion.FuncToMachine.", "RTMQ.Conversion.ScheduleToMachine.")):
        if dep.startswith("RTMQ.Checker."):
            return False
    if start == "RTMQ.Checker.RegAllocChecker" and dep.startswith("RTMQ.Conversion."):
        return False
    if target_foundation(start):
        return target_foundation(dep)
    if start == "RTMQ" or start.startswith("RTMQ."):
        return dep.split(".")[0] in {"RTMQ", "Scheduling"}
    if start == "CatSeq.Artifact":
        return dep.startswith("RTMQ.Spec.") or dep == "RTMQ.Machine.Words"
    if start == "CatSeq.Audit":
        return frontend(dep) or dep in DESCRIPTIONS | PROFILE_DEPS | {"RTMQ.Audit.Policy"}
    if start == "CatSeq.Dialect.Param.Identity":
        return False
    if start == "CatSeq.Analysis.ReadScope":
        return dep == "CatSeq.Dialect.Param.Identity"
    if start.startswith("Conversion.Core."):
        return dep == "CatSeq.Dialect.Param.Identity" or dep.startswith("Conversion.Core.")
    if start.startswith("CatSeq.Dialect."):
        if dep.startswith("RTMQ."):
            return target_foundation(dep)
        if dep in {"CatSeq.Units", "Scheduling.Dialect.Time"}:
            return True
        if not dep.startswith("CatSeq.Dialect."):
            return False
        src, dst = start.split(".")[2], dep.split(".")[2]
        return dst in {
            "Param": {"Param"},
            "Time": {"Param", "Time"},
            "Device": {"Param", "Device"},
            "Memory": {"Param", "Memory"},
            "Control": {"Memory", "Param", "Device", "Control"},
            "Seq": {"Memory", "Control", "Param", "Device", "Time", "Seq"},
            "Func": {"Memory", "Control", "Param", "Device", "Time", "Seq", "Func"},
        }[src]
    if start.startswith("CatSeq.Controller."):
        return (target_foundation(dep) or dep in {
            "CatSeq.Units", "RTMQ.Controller.Protocol",
        } or dep.startswith(("CatSeq.Controller.", "CatSeq.Dialect.", "CatSeq.Analysis.", "CatSeq.DSL.")))
    if start.startswith("Conversion.") or start == "Conversion":
        if dep.split(".")[0] == "Pipeline" or dep == "CatSeq.Artifact":
            return False
        if start.startswith("Conversion.CatSeqToRTMQ.Control.") and (
            dep.startswith(("RTMQ.Controller.", "CatSeq.Controller."))
            and start != "Conversion.CatSeqToRTMQ.Control.Shell"
        ):
            return False
        src = start.split(".")[2] if start.count(".") >= 2 else None
        if (start == "Conversion.CatSeqToRTMQ.Device.Expansion"
                and dep in {"Conversion.CatSeqToRTMQ.Device.Linear",
                            "Conversion.CatSeqToRTMQ.Device.Shadow"}):
            return True
        if (start == "Conversion.CatSeqToRTMQ.Device.Ordinary"
                and dep == "Conversion.CatSeqToRTMQ.Device.Ttl"):
            return True
        if start == "Conversion.CatSeqToRTMQ.Device.Call":
            return frontend(dep) or target_foundation(dep) or dep.startswith("Scheduling.")
        if start == "Conversion.CatSeqToRTMQ.Device.WidthCall" and dep == "Conversion.CatSeqToRTMQ.Device.Call":
            return True
        if start in {
            "Conversion.CatSeqToRTMQ.Device.Timed", "Conversion.CatSeqToRTMQ.Device.Linear",
            "Conversion.CatSeqToRTMQ.Device.Expansion",
            "Conversion.CatSeqToRTMQ.Device.Operand", "Conversion.CatSeqToRTMQ.Device.WidthCall",
            "Conversion.CatSeqToRTMQ.Device.Ttl", "Conversion.CatSeqToRTMQ.Device.Shadow",
            "Conversion.CatSeqToRTMQ.Device.Inbox", "Conversion.CatSeqToRTMQ.Device.Ordinary",
        }:
            return (frontend(dep) or target_foundation(dep) or dep == "RTMQ.Analysis.Projection"
                    or dep.startswith("Scheduling."))
        if start == "Conversion.CatSeqToRTMQ.Device.Resolution":
            return (frontend(dep) or target_foundation(dep) or dep.startswith("Scheduling.")
                    or dep in {"Conversion.CatSeqToRTMQ.Device.Shadow",
                               "Conversion.CatSeqToRTMQ.Device.Timed", "RTMQ.Analysis.Projection"})
        if src == "Observation":
            return (frontend(dep) or target_foundation(dep)
                    or dep.startswith("Conversion.CatSeqToRTMQ.Observation.")
                    or dep in {"RTMQ.Analysis.Projection", "RTMQ.Replay.ImageReplay"})
        if src == "Indexed" and dep.startswith("RTMQ.Controller."):
            return False
        if src == "Schedule" and dep.startswith("RTMQ."):
            return target_foundation(dep) or dep == "RTMQ.Analysis.Projection"
        if start.startswith("Conversion.CatSeqToScheduling."):
            return (dep.startswith(("CatSeq.Dialect.", "Scheduling.Dialect.", "RTMQ.Spec."))
                    or dep in DESCRIPTIONS | {"CatSeq.Units", "Scheduling.Bounds"})
        if src and dep.startswith("Conversion."):
            if dep == "Conversion.CatSeqToScheduling.Bounds":
                return src == "Host"
            if src == "Control":
                # Frames may dispatch one planned event. Neither the Point
                # interpreter nor its fork/join can be reached, even indirectly.
                if direct:
                    if dep == "Conversion.CatSeqToRTMQ.Indexed.Dispatch":
                        return start == "Conversion.CatSeqToRTMQ.Control.Timed"
                elif dep.startswith("Conversion.CatSeqToRTMQ.Indexed."):
                    return dep.removeprefix("Conversion.CatSeqToRTMQ.Indexed.") in {
                        "Dispatch", "Invocation", "Pulses", "CallContract", "Core",
                        "SampledRamp", "State", "Control", "Join", "Program", "Ramp",
                        "Island", "Output", "Time", "Rwg", "Commit",
                    }
                elif dep.startswith(("Conversion.CatSeqToRTMQ.Device.",
                                     "Conversion.CatSeqToRTMQ.Func.")):
                    return True
            if src == "Control" and dep in {
                "Conversion.Core.Bindings", "Conversion.CatSeqToRTMQ.Device.Call",
                "Conversion.CatSeqToRTMQ.Device.Operand",
                "Conversion.CatSeqToRTMQ.Device.Inbox", "Conversion.CatSeqToRTMQ.Memory.Layout",
            }:
                return True
            dst = dep.split(".")[2] if dep.count(".") >= 2 else None
            return dst == src or dst in {
                "Func": {"Device"},
                "Indexed": {"Device", "Func"},
                "Schedule": {"Device"},
                "Host": {"Device", "Schedule"},
            }.get(src, set())
        return True
    if start.startswith("Pipeline.RTMQ.Controller"):
        return not dep.startswith(("Pipeline.RTMQ.Host", "Pipeline.RTMQ.Concrete", "Pipeline.RTMQ.Experiment",
                                   "Pipeline.RTMQ.Onboard", "CatSeq.DSL.TaskTable",
                                   "Conversion.CatSeqToRTMQ.Indexed.Transition"))
    if start.startswith("Pipeline.RTMQ.Host"):
        return not dep.startswith(("Pipeline.RTMQ.Concrete", "Conversion.CatSeqToRTMQ.Indexed.",
                                   "Conversion.CatSeqToRTMQ.Func."))
    if start.startswith("Pipeline.RTMQ.Concrete"):
        return not dep.startswith(("Pipeline.RTMQ.Host", "Conversion.CatSeqToRTMQ.Schedule.",
                                   "Conversion.CatSeqToRTMQ.Host."))
    if start == "CatSeq.Wiring":
        return dep.startswith("RTMQ.Spec.") or dep in {
            "CatSeq.Units", "CatSeq.Dialect.Device.Channel",
            "RTMQ.Profile.Rig", "RTMQ.Dialect.Program.Control",
            "RTMQ.Profile.Units", "RTMQ.Dialect.Board.RwgControl",
        }
    if start.startswith("CatSeq.Analysis."):
        return target_foundation(dep) or dep == "CatSeq.Units" or dep.startswith(
            ("CatSeq.Dialect.", "CatSeq.Analysis.")
        )
    if start.startswith("CatSeq.Semantics."):
        return ((frontend(dep) and dep != "CatSeq" and not dep.startswith("CatSeq.Controller."))
                or dep in DESCRIPTIONS or dep in PROFILE_DEPS)
    if start.startswith("CatSeq.DSL."):
        return ((frontend(dep) and dep != "CatSeq" and not dep.startswith("CatSeq.Controller."))
                or dep in DESCRIPTIONS or dep in PROFILE_DEPS)
    return True


# ADR 26. A new stage needs its own reviewed input and output contract.
# Adding files to an existing stage is governed by reachability and Tests.lean.
LOWERING_STAGES = {
    "Conversion": {"Audit", "Core", "CatSeqToScheduling", "CatSeqToRTMQ"},
    "Conversion.CatSeqToRTMQ": {
        "Control", "Device", "Func", "Host", "Indexed", "Memory", "Observation", "Schedule",
    },
    "RTMQ.Conversion": {
        "BoardToSchedule", "ControlToMachine", "FragmentToMachine", "FuncToMachine",
        "ProgramToMachine", "ScheduleToMachine",
    },
    "Pipeline": {"Audit", "RTMQ"},
    "Pipeline.RTMQ": {
        "Artifact", "Bootstrap", "Concrete", "Controller", "Deployment", "Domain", "Experiment",
        "Exports", "Fragment", "Host", "Inspect", "Installation", "Interface", "Observation",
        "Onboard", "Parameters",
    },
}


def unregistered_stages(graph):
    for name in graph:
        for parent, stages in LOWERING_STAGES.items():
            if name.startswith(parent + ".") and name[len(parent)+1:].split(".")[0] not in stages:
                yield f"unregistered lowering stage: {name}"


def violations(graph):
    for start in graph:
        for dep, path in paths_from(graph, start).items():
            if start != dep and not permitted(start, dep, direct=len(path) == 2):
                yield "forbidden import " + " -> ".join(path)
                break


def coverage(graph, roots):
    spec = paths_from(graph, "RTMQ.SpecAudit")
    audits = {
        root: paths_from(graph, root) if root in graph else {}
        for root in ("RTMQ.Audit", "CatSeq.Audit", "Conversion.Audit", "Pipeline.Audit")
    }
    tests = paths_from(graph, "Tests")
    sources = paths_from(graph, "CatSeq") if "CatSeq" in graph else {}
    for root in ["RTMQ.SpecAudit", *audits]:
        if root in graph and root not in tests:
            yield f"missing from Tests: {root}"
    for name in graph:
        if frontend(name) and name not in sources:
            yield f"missing from CatSeq: {name}"
        if name.startswith("RTMQ.Spec.") and name not in spec:
            yield f"missing from RTMQ.SpecAudit: {name}"
        if production(name):
            owner = name.split(".")[0]
            if owner == "Scheduling":
                owner = "RTMQ"
            if name == "CatSeq.Artifact":
                owner = "Pipeline"
            audit = owner + ".Audit"
            if name not in audits[audit]:
                yield f"missing from {audit}: {name}"
        if name.startswith(("Tests.", "Examples.")):
            if name not in tests:
                yield f"missing from Tests: {name}"
            if name not in roots and not any(
                r.startswith("Tests.") and name.startswith(r + ".") for r in roots
            ):
                yield f"missing Lake library root for {name}"
    for name in roots:
        if name not in graph:
            yield f"missing Lake source for {name}"


def check(root):
    libraries = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"]
    roots = {r for lib in libraries for r in lib.get("roots", [lib["name"]])}
    files = sources(root, libraries)
    graph = imports(files)
    errors = [*unregistered_stages(graph), *violations(graph), *coverage(graph, roots), *frontend_violations(graph)]
    runner = files["Tests"].read_text().splitlines()
    for name, path in files.items():
        if name.startswith("Tests.Features.") and "def check " in path.read_text():
            call = name.removeprefix("Tests.") + ".check"
            if sum(line.strip() == call for line in runner) != 1:
                errors.append(f"expected exactly one {call} in Tests.run")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Dependency checks passed for {len(graph)} modules")


if __name__ == "__main__":
    check(ROOT)
