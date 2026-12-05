#!/usr/bin/env python3
"""Build and check the Luce formal source offline with both kernels."""

import argparse
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

KEYS = (
    "luce_tier1", "luce_tier2", "luce_tier3", "luce_twopaths_initial_law",
    "luce_twopaths_exposure", "luce_twopaths_marked_paths",
    "luce_twopaths_exceptional_events", "luce_twopaths_finite_core",
    "luce_twopaths_assembly", "luce_corner",
)
PHASES = ("build", "axioms", "compare", "controls", "all")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRIMITIVES = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList",
]
DEFAULT_OK = "Lean default kernel accepts the solution"
NANODA_OK = "Nanoda kernel accepts the solution"
FINAL_OK = "Your solution is okay!"
ACCEPTED = (DEFAULT_OK, NANODA_OK, FINAL_OK)
CALL_SECONDS = 1800
CALL_ANON = 8 * 1024**3
CALL_PROCESSES = 2
CALL_TASKS = 64
CLEANUP_SECONDS = 10
RUN_SECONDS = 6 * 3600
RUN_BYTES = 20_000_000_000
IMPORT = re.compile(r"^(?:(?:public|meta) )*import\s+([\w.]+)", re.M)


def write_json(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2)
        stream.write("\n")


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def source_path(module):
    return Path(module.replace(".", "/") + ".lean")


def parse_status(text):
    fields = {}
    for line in text.splitlines():
        key, separator, value = line.partition(":")
        if separator:
            fields[key] = value.split()
    if fields.get("State", [""])[0] in {"Z", "X"}:
        return {"zombie": True, "anon_bytes": 0, "rss_bytes": 0, "tasks": 0}
    # A process can release its mm between stat and status while exiting.
    # Missing both memory fields means no userspace memory remains observable.
    if "VmRSS" not in fields and "VmSize" not in fields:
        return {"zombie": False, "anon_bytes": 0, "rss_bytes": 0, "tasks": int(fields.get("Threads", [1])[0])}
    result = {"zombie": False}
    for source, target in (("RssAnon", "anon_bytes"), ("VmRSS", "rss_bytes")):
        value = fields.get(source)
        if not value or len(value) != 2 or value[1] != "kB":
            raise ValueError(f"Unknown or malformed {source}")
        result[target] = int(value[0]) * 1024
    result["tasks"] = int(fields["Threads"][0])
    if min(result["anon_bytes"], result["rss_bytes"], result["tasks"]) < 0:
        raise ValueError("Negative process observation")
    return result


def process_group(pid):
    """Sample live members, tasks, and anonymous memory; this is not a cgroup census.

    The leader must remain unreaped until cleanup, preventing reuse of its PGID.
    This samples the process group only; it does not contain hostile processes.
    """
    result = {"processes": 0, "anon_bytes": 0, "rss_bytes": 0, "tasks": 0}
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            fields = (entry / "stat").read_text().rsplit(") ", 1)[1].split()
            if int(fields[2]) == pid:
                row = parse_status((entry / "status").read_text())
                result["processes"] += not row["zombie"]
                for key in ("anon_bytes", "rss_bytes", "tasks"):
                    result[key] += row[key]
        except (FileNotFoundError, ProcessLookupError):
            continue
    return result


def observation_stop(row):
    if row["anon_bytes"] > CALL_ANON:
        return "8 GiB sampled group anonymous-memory limit"
    if row["processes"] > CALL_PROCESSES:
        return "more than two live processes in Lean call group"
    if row["tasks"] > CALL_TASKS:
        return "more than 64 live OS tasks in Lean call group"
    return None


def challenge_warning_counts(config):
    names_by_module = {}
    for entry in config.values():
        names_by_module.setdefault(entry["challenge_module"], set()).update(entry["theorem_names"])
    return {module: len(names) for module, names in names_by_module.items()}


def storage_bytes(root):
    total = 0
    for directory, dirs, files in os.walk(root):
        for name in files:
            path = Path(directory) / name
            try:
                if not path.is_symlink():
                    total += path.stat().st_size
            except FileNotFoundError:
                continue
    return total


@dataclass
class Call:
    output: Path
    stderr: Path
    observation: dict

    @property
    def text(self):
        return self.output.read_text(errors="replace") + self.stderr.read_text(errors="replace")


class Checker:
    def __init__(self, root, toolchain, packages, tools, lock, deadline=None, storage_root=None):
        self.root = root.resolve()
        self.source = self.root / "lean"
        self.out = self.root / "checks/out"
        self.objects = self.source / ".lake/build/lib/lean"
        self.lock = lock.resolve(strict=True)
        self.deadline = time.monotonic() + RUN_SECONDS
        if deadline is not None:
            self.deadline = min(self.deadline, deadline)
        self.storage_root = (storage_root or self.root).resolve()
        if not self.root.is_relative_to(self.storage_root):
            raise ValueError("The source copy must be inside the storage directory")
        toolchain, packages, tools = (path.resolve(strict=True) for path in (toolchain, packages, tools))
        self.lean = toolchain / "bin/lean"
        self.lake = toolchain / "bin/lake"
        self.nanoda = toolchain / "bin/nanoda_bin"
        self.exporter = tools / "lean4export/.lake/build/lib/lean"
        self.comparator = tools / "comparator/.lake/build/lib/lean"
        self.parser = tools / "comparator/.lake/packages/lean4export/.lake/build/lib/lean"
        manifest = json.loads((self.source / "lake-manifest.json").read_text())
        self.libraries = [
            *[packages / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]],
            toolchain / "lib/lean",
        ]

        # Prebuilt dependency objects are trusted inputs.
        if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
            raise ValueError("Prebuilt Mathlib is required")
        lake = self.source / ".lake"
        lake.mkdir(exist_ok=True)
        link = lake / "packages"
        if not link.is_symlink() and not link.exists():
            link.symlink_to(os.path.relpath(packages, lake), target_is_directory=True)
        if not link.is_symlink() or link.resolve() != packages:
            raise ValueError("lean/.lake/packages must link to the supplied package directory")
        self.out.mkdir(parents=True, exist_ok=True)
        self.config = json.loads((self.source / "comparator.json").read_text())
        if set(self.config) != set(KEYS) or any(
            entry.get("enable_nanoda") is not True for entry in self.config.values()
        ):
            raise ValueError("All ten comparison keys must enable nanoda")
        self.env = dict(
            os.environ, PATH=str(toolchain / "bin") + os.pathsep + os.environ.get("PATH", ""),
            TMPDIR=str(lake), LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
            OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1", NANODA_BIN=str(self.nanoda),
            MIMALLOC_DISALLOW_ARENA_ALLOC="1",
        )

    def compile(self, module, target, *, source=None, objects=None):
        objects = objects or self.objects
        source = source or self.source
        relative = source_path(module)
        output = objects / relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        call = self.call(["-o", output.relative_to(source), relative], target, source=source,
                         objects=objects, compare=module == "verification.CompareExports")
        if not output.is_file():
            raise ValueError(f"Lean produced no object for {module}")
        return output, call

    def build(self, warning_counts=None):
        inventory = json.loads((self.root / "checks/inventory.json").read_text())
        local = {path.relative_to(self.source).with_suffix("").as_posix().replace("/", ".")
                 for path in self.source.rglob("*.lean")
                 if not path.is_relative_to(self.source / ".lake") and path.name != "axioms.lean"}
        roots = sorted(local)
        if inventory["keys"] != list(KEYS):
            raise ValueError("Build inventory keys differ")
        seen = set()
        active = set()
        order = []

        def visit(module):
            if module in active:
                raise ValueError(f"Import cycle at {module}")
            if module in seen or module not in local:
                return
            active.add(module)
            path = self.source / source_path(module)
            for imported in IMPORT.findall(path.read_text()):
                visit(imported)
            active.remove(module)
            seen.add(module)
            order.append(module)

        for root in roots:
            visit(root)

        directory = self.out / "build"
        directory.mkdir(exist_ok=False)
        expected = warning_counts if warning_counts is not None else challenge_warning_counts(self.config)
        modules = []
        try:
            for module in order:
                output, call = self.compile(module, directory / f"{module}.log")
                warnings = [line for line in call.text.splitlines() if re.search(r"\bwarning:", line)]
                prefix = re.escape(str(source_path(module)))
                sorry = re.compile(prefix + r":\d+:\d+: warning: declaration uses `sorry`")
                count = expected.get(module, 0)
                ok = len(warnings) == count and all(sorry.fullmatch(line) for line in warnings)
                modules.append({"module": module, "object": str(output.relative_to(self.source)),
                                "sha256": sha256(output), "warnings": warnings, "passed": ok,
                                "run": call.observation})
                if not ok:
                    raise ValueError(f"Unexpected warning inventory for {module}")
                print("built", module, flush=True)
        finally:
            write_json(self.out / "build.json", {
                "passed": len(modules) == len(order) and all(row["passed"] for row in modules),
                "planned_order": order, "modules": modules,
            })
        return len(modules) == len(order) and all(row["passed"] for row in modules)

    def lake_environment(self):
        manifest = sha256(self.source / "lake-manifest.json")
        call = self.call(["--offline", "--no-cache", "--no-build", "env", "lean", "--version"],
                         self.out / "lake_environment.log", program=self.lake)
        if "4.33.0-rc1" not in call.text or call.stderr.stat().st_size:
            raise ValueError("Unexpected Lake environment/version output")
        if sha256(self.source / "lake-manifest.json") != manifest:
            raise ValueError("Lake rewrote the candidate dependency manifest")
        write_json(self.out / "lake_environment.json", {
            "passed": True, "manifest_unchanged": True, "run": call.observation,
            "scope": "Offline no-build environment resolution; not lake build"})
        return True

    def axioms(self):
        call = self.call(["axioms.lean"], self.out / "axioms.log")
        pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
        names = {name for entry in self.config.values() for name in entry["theorem_names"]}
        names.add("LuceCycles.Verification.prop_corner_holds")
        observed = {}
        errors = []
        for line in call.text.splitlines():
            match = pattern.fullmatch(line)
            if not match:
                errors.append(f"Unparsed output: {line}")
                continue
            name, axioms = match.groups()
            if name in observed:
                errors.append(f"Duplicate axiom inventory for {name}")
            observed[name] = [] if not axioms else axioms.split(", ")
            if set(observed[name]) - AXIOMS:
                errors.append(f"Unpermitted axioms for {name}")
        if observed.keys() != names:
            errors.append(f"Missing names {sorted(names - observed.keys())}; "
                          f"unexpected names {sorted(observed.keys() - names)}")
        write_json(self.out / "axioms.json", {"passed": not errors,
                   "axioms": observed, "errors": errors, "run": call.observation})
        return not errors

    def export(self, entry, side, target, *, source=None, objects=None):
        names = (entry["theorem_names"] + entry["definition_names"] +
                 entry["permitted_axioms"] + PRIMITIVES)
        module = entry[f"{side}_module"]
        self.call(["--run", "verification/ExportDriver.lean", module, "--", *names], target,
                  source=source, objects=objects)
        if target.stat().st_size == 0 or target.with_suffix(".export.stderr").stat().st_size:
            raise ValueError(f"Empty export or unexpected stderr for {module}")

    def comparison(self, challenge, solution, config, target, *, nanoda=None):
        inputs = [os.path.relpath(path, self.source) for path in (challenge, solution, config)]
        return self.call(["--run", "verification/CompareExports.lean", *inputs, "final"], target,
                         compare=True, nanoda=nanoda, allow_failure=True)

    def compare(self):
        rows = []
        for key in KEYS:
            directory = self.out / key
            directory.mkdir(exist_ok=False)
            entry = self.config[key]
            challenge = directory / "challenge.export"
            solution = directory / "solution.export"
            config = directory / "config.json"
            row = {"key": key, "passed": False, "default_accepts": False, "nanoda_accepts": False}
            try:
                self.export(entry, "challenge", challenge)
                self.export(entry, "solution", solution)
                row["export_sha256"] = {side: sha256(path) for side, path in
                                        (("challenge", challenge), ("solution", solution))}
                write_json(config, entry)
                call = self.comparison(challenge, solution, config, directory / "compare.log")
                lines = call.text.splitlines()
                row.update(default_accepts=lines.count(DEFAULT_OK) == 1,
                           nanoda_accepts=lines.count(NANODA_OK) == 1,
                           final_marker=lines.count(FINAL_OK) == 1, run=call.observation,
                           output=lines)
                row["passed"] = (not call.observation["exit_code"] and
                                 all(lines.count(marker) == 1 for marker in ACCEPTED))
            except (OSError, RuntimeError, ValueError) as error:
                row["error"] = str(error)
            rows.append(row)
            print(f"{key}: {'both kernels accepted' if row['passed'] else 'comparison incomplete or failed'}",
                  flush=True)
            if not row["passed"]:
                write_json(self.out / "compare.json", rows)
                raise ValueError(f"Comparison stopped at {key}")
        write_json(self.out / "compare.json", rows)
        return all(row["passed"] for row in rows)

    def controls(self):
        directory = self.out / "controls"
        directory.mkdir(exist_ok=False)
        rows = []

        def compare(key, name, challenge=None, solution=None, nanoda=None):
            artifacts = self.out / key
            return self.comparison(
                challenge or artifacts / "challenge.export", solution or artifacts / "solution.export",
                artifacts / "config.json", directory / f"{name}.log", nanoda=nanoda,
            )

        def private_export(key, name, module, old, new):
            private = directory / name / "lean"
            shutil.copytree(self.source, private, ignore=shutil.ignore_patterns(".lake"))
            path = private / source_path(module)
            data = path.read_bytes()
            if data.count(old) != 1:
                raise ValueError(f"{module}: expected one mutation target, found {data.count(old)}")
            path.write_bytes(data.replace(old, new))
            objects = private / ".lake/build/lib/lean"
            shutil.copytree(self.objects, objects)
            entry = self.config[key]
            def compile_control(target_module, log):
                _, compiled = self.compile(target_module, log, source=private, objects=objects)
                warnings = [line for line in compiled.text.splitlines()
                            if re.search(r"\bwarning:", line)]
                count = challenge_warning_counts(self.config).get(target_module, 0)
                prefix = re.escape(str(source_path(target_module)))
                expected_warning = re.compile(
                    prefix + r":\d+:\d+: warning: declaration uses `sorry`")
                if len(warnings) != count or not all(
                        expected_warning.fullmatch(line) for line in warnings):
                    raise ValueError(f"Unexpected control warning inventory for {target_module}")
            compile_control(module, directory / f"{name}.changed.log")
            challenge = entry["challenge_module"]
            if challenge != module:
                compile_control(challenge, directory / f"{name}.challenge.log")
            target = directory / f"{name}.export"
            self.export(entry, "challenge", target, source=private, objects=objects)
            return target

        for key, name in ((KEYS[0], "sorry"), (KEYS[0], "statement"),
                          (KEYS[0], "missing_nanoda"), (KEYS[1], "definition"),
                          ("luce_twopaths_assembly", "two_paths_shadow")):
            row = {"key": key, "control": name, "passed": False}
            try:
                changed = None
                solution = None
                missing = None
                if name == "sorry":
                    solution = self.out / key / "challenge.export"
                    expected = "uncaught exception: Illegal axiom detected: 'sorryAx'"
                elif name == "statement":
                    old = b"theorem thm_micro_of_scale : Statements.thm_scale " + "→".encode() + b" Statements.thm_micro := sorry"
                    new = b"theorem thm_micro_of_scale : False := sorry"
                    changed = private_export(key, name, self.config[key]["challenge_module"], old, new)
                    expected = ("uncaught exception: Challenge and solution theorem statement do not match: "
                                "'LuceCycles.Tier1.thm_micro_of_scale'")
                elif name == "two_paths_shadow":
                    old = b"theorem two_paths_core : TwoPathsCore := by"
                    new = b"theorem two_paths_core : True := by"
                    changed = private_export(key, name, self.config[key]["challenge_module"], old, new)
                    expected = ("uncaught exception: Challenge and solution theorem statement do not match: "
                                "'LuceCycles.TwoPaths.two_paths_core'")
                elif name == "missing_nanoda":
                    missing = directory / "absent-kernel"
                    if os.path.lexists(missing):
                        raise ValueError(f"Expected an absent path: {missing}")
                    expected = f"could not execute external process '{missing}'"
                else:
                    old = "    2 ≤ b ∧ K / b < 1 ∧ K / b + K / ((b : ℝ) - 1) < 1 ∧".encode()
                    new = old.replace(b"2 ", b"3 ", 1)
                    changed = private_export(key, name, "LuceCycles.Tier2.Targets", old, new)
                    expected = ("uncaught exception: Const does not match between challenge and target "
                                "'LuceCycles.Tier2.lem_block_hypotheses'")

                call = compare(key, name, changed, solution, missing)
                lines = call.text.splitlines()
                exceptions = [line for line in lines if line.startswith("uncaught exception:")]
                if missing is None:
                    reason = exceptions == [expected] and not any(marker in lines for marker in ACCEPTED)
                else:
                    wait_message = "Running nanoda kernel on solution"
                    stdout = call.output.read_text(errors="replace").splitlines()
                    stderr = [line for line in call.stderr.read_text(errors="replace").splitlines()
                              if line]
                    # The launcher can report a failed exec through the driver's
                    # exit-255 wrapper, with the preceding stdout echoed.
                    wrapped = [
                        "uncaught exception: nanoda kernel rejects the solution (exit 255): " + DEFAULT_OK,
                        wait_message,
                        expected,
                    ]
                    reason = (stdout == [DEFAULT_OK, wait_message] and
                              stderr in ([f"uncaught exception: {expected}"], wrapped))
                row.update(expected=expected, output=lines, run=call.observation,
                           passed=bool(call.observation["exit_code"] and reason))
            except (OSError, RuntimeError, ValueError) as error:
                row["error"] = str(error)
            rows.append(row)
            if not row["passed"]:
                write_json(directory / "controls.json", rows)
                raise ValueError(f"Refusal control stopped at {name}")
        write_json(directory / "controls.json", rows)
        return all(row["passed"] for row in rows)

