#!/usr/bin/env python3
"""Offline source and Lean verification of the KLS14 library used by ConvexMix."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
SOURCE = BASE / "lean_14"
PINS = BASE / "fingerprints.json"
PINS_HASH = "1f9fd7a784c056c76a9ce0adc1445a08f4e13eeea50cb4e38221b21371880fd0"
LEAN = "leanprover/lean4:v4.35.0-rc3"
MATHLIB = "4beb549110aa44b87d699166cece6e3642bddf34"
KLS500 = "c1a50992a81456849996deef2971d4a0b3190bdd"
NEAR = "ActualKLS149963Endpoints"
SHARP = "KLSConstantImprovement.OriginalQuartic13999Endpoint"
TARGETS = (SHARP, "KLS14", NEAR, "AxiomAudit")
EXTENSIONS = (".olean", ".olean.private", ".olean.server", ".ir")


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def rel(module, ext):
    return Path(module.replace(".", "/") + ext)


def source_graph():
    check(digest(PINS) == PINS_HASH, "fingerprints.json has changed")
    pins = json.loads(PINS.read_text())
    files = pins["files"]
    for name, checksum in files.items():
        p = SOURCE / name
        check(p.is_file() and digest(p) == checksum, "Changed or missing file: " + name)
    release = json.loads((SOURCE / "verification/source-manifest.json").read_text())
    for item in release["files"]:
        check(files.get(item["path"]) == item["sha256"], "Release hash: " + item["path"])
    check(release["Lean"] == LEAN and release["Mathlib"] == MATHLIB, "Unexpected toolchain")
    graph = json.loads((SOURCE / "verification/import-closure.json").read_text())
    g = graph["local_imports"]
    check({p.relative_to(SOURCE) for p in SOURCE.rglob("*.lean")} ==
          {rel(n, ".lean") for n in g}, "The Lean file set differs from the released import graph")
    ext = set(graph["external_imports"])
    check(all(x == "Mathlib" or x.startswith("Mathlib.") for x in ext), "Unexpected imports")
    for name, deps in g.items():
        text = (SOURCE / rel(name, ".lean")).read_text()
        imports = set(re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)",
                                 text, flags=re.MULTILINE))
        check(imports.intersection(g) == set(deps) and not imports.difference(g).difference(ext),
              "Mismatched imports in " + name)
    print(f"Verified {len(files)} upstream files including {len(g)} Lean modules.", flush=True)
    return g, pins


def closure(graph, name):
    found = set()
    pending = [name]
    while pending:
        n = pending.pop()
        if n not in found:
            found.add(n)
            pending.extend(graph[n])
    return found


def find_compiler(explicit):
    binary = "lean.exe" if os.name == "nt" else "lean"
    compiler = explicit or (Path.home() / ".elan" / "toolchains" /
                            LEAN.replace("/", "--").replace(":", "---") / "bin" / binary)
    check(compiler.is_file(), "Install the pinned compiler first or supply --lean /path/to/lean")
    compiler = compiler.resolve()
    version = subprocess.check_output([str(compiler), "--version"], text=True).strip()
    check("version 4.35.0-rc3," in version and "470d5ce1400764999581fd26d5d72b00d990b0f4" in version,
          "Incorrect compiler version: " + version)
    print(version, flush=True)
    return compiler


def cache_candidates(g, pins, cache, enabled):
    objects = pins["kls500_objects"]
    source_hashes = pins["files"]
    old_lib = cache / ".lake/build/lib/lean"

    @lru_cache(None)
    def eligible(n):
        path = rel(n, ".lean")
        if not enabled or path.as_posix() not in source_hashes or not (cache / path).is_file():
            return False
        if digest(cache / path) != source_hashes[path.as_posix()]:
            return False
        if rel(n, ".olean").as_posix() not in objects:
            return False
        for ext in EXTENSIONS:
            p = rel(n, ext)
            expected = objects.get(p.as_posix())
            if expected is not None:
                if not (old_lib / p).is_file() or digest(old_lib / p) != expected:
                    return False
        return all(eligible(dep) for dep in g[n])

    return eligible


def install(source, dest, checksum):
    dest.parent.mkdir(parents=True, exist_ok=True)
    if not dest.exists():
        with source.open("rb") as inp, dest.open("xb") as out:
            shutil.copyfileobj(inp, out)
    check(digest(dest) == checksum, "Unexpected existing object: " + str(dest))


LONG = "KLSConstantImprovement.LongPrefixWeightedProfileData"

def split_profile(graph, folder, *, plan=False):
    """Split exactly the finite conjunction. All 58 inequalities are Lean proofs."""
    s = (SOURCE / rel(LONG, ".lean")).read_text()
    i = s.index("theorem coefficient_finite")
    j = s.index("theorem coefficient_tail_cubic")
    start = s.index("  interval_cases d <;> ", i)
    tactic = s[i:j].split("interval_cases d <;> ")[1].strip()
    check(tactic.startswith("norm_num ["), "Unexpected finite proof")
    intro = s[s.index("noncomputable section"):s.index("def K :")]
    end = "\nend " + LONG + "\n"
    pieces = {"ProfileBase": s[:i] + end}
    graph["ProfileBase"] = graph[LONG]
    for d in range(4, 62):
        name = "Fix" + str(d)
        pieces[name] = "import ProfileBase\n" + intro + (
            f"theorem check_{d} : c ≤ coefficient profile {d} := by\n  " + tactic + end)
        graph[name] = ["ProfileBase"]
    graph[LONG] = [f"Fix{x}" for x in range(4, 62)]
    pieces[LONG] = ("".join(f"import Fix{x}\n" for x in range(4,62)) + intro +
                    s[i:start] + "  interval_cases d\n" +
                    "".join(f"  · exact check_{x}\n" for x in range(4,62)) + s[j:])
    for name, body in pieces.items():
        path = folder / rel(name, ".lean")
        if not path.exists():
            if plan:
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
        check(path.read_text()==body, "Unexpected profile fragment " + name)
    print("Split coefficient_finite into the 58 exact cases 4 through 61.", flush=True)
    return set(pieces)


def run(args):
    graph, pins = source_graph()
    if args.source_only:
        return
    check(args.project and args.build, "Provide both --project and --build")
    project, build = args.project.resolve(), args.build.resolve()
    check(build != SOURCE and SOURCE not in build.parents, "Keep build files outside lean_14")
    compiler = find_compiler(args.lean)
    packages = project / ".lake/packages"
    manifest = json.loads((project / "lake-manifest.json").read_text())
    versions = {p["name"]: p.get("rev") for p in manifest["packages"]}
    check(versions.get("mathlib") == MATHLIB, "The project must pin the matching Mathlib revision")
    check((project / "lean-toolchain").read_text().strip() == LEAN, "Different project toolchain")
    check((packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),
          "The project's Mathlib build cache is missing")
    # The split proof creates files under build/finite, so check freshness first.
    if args.fresh and not args.plan:
        check(not build.exists() or not any(build.iterdir()), "--fresh requires an empty build directory")
    profile = build / "finite"
    pieces = set()
    if args.target == SHARP and not args.unsplit:
        pieces = split_profile(graph, profile, plan=args.plan)
    def source_root(n):
        return profile if n in pieces else SOURCE
    cache = packages / "KLS500"
    eligible = cache_candidates(graph, pins, cache, not args.fresh and versions.get("KLS500") == KLS500)
    wanted = closure(graph, args.target)
    priority = closure(graph, NEAR)
    reusable = {n for n in wanted if eligible(n)}
    print(f"{args.target}: {len(wanted)} modules, {len(reusable)} exact cached dependency matches, "
          f"{len(wanted - reusable)} other modules.", flush=True)
    if args.plan:
        return
    lib, logs, temp = build / "lib", build / "logs", build / "tmp"
    for directory in [lib, logs, temp]:
        directory.mkdir(exist_ok=True, parents=True)
    roots = [lib] + [p for p in sorted(packages.glob("*/.lake/build/lib/lean"))
                     if p.is_dir() and cache not in p.parents]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
               TMPDIR=str(temp))
    start = time.monotonic()
    stamp = str(time.time_ns())
    source_sha = lambda n: digest(source_root(n) / rel(n, ".lean"))
    records = {}
    compiled = set()
    used = set()
    for n in sorted(wanted):
        entry = logs / (n + ".ok")
        primary = lib / rel(n, ".olean")
        if entry.exists():
            check(primary.is_file(), "Missing compiled module: " + n)
            values = entry.read_text().strip().split()
            check(values[:2] == [source_sha(n), digest(primary)], "Stale local receipt: " + n)
            parts = [(rel(n, ext), lib / rel(n, ext)) for ext in EXTENSIONS[1:]]
            extra = [digest(p) for _, p in parts if p.exists()]
            check(values[2:] == extra, "Mismatched companion objects: " + n)
            records[n] = ("resume", values)
        elif n in reusable:
            hashes = [source_sha(n)]
            for ext in EXTENSIONS:
                p = rel(n, ext)
                expected = pins["kls500_objects"].get(p.as_posix())
                if expected is None:
                    check(not (lib / p).exists(), "Unknown companion: " + str(p))
                    continue
                install(cache / ".lake/build/lib/lean" / p, lib / p, expected)
                hashes.append(expected)
            records[n] = ("KLS500", hashes)
            used.add(n)
        else:
            for ext in EXTENSIONS:
                check(not (lib / rel(n, ext)).exists(), "Unverified module exists: " + n)
    for name in records:
        check(set(graph[name]).issubset(records), "Incomplete cached closure at " + name)
    print(f"Staged {len(used)} KLS500 modules. Validated {len(records)-len(used)} local receipts.",
          flush=True)

    def compile_module(n):
        file = rel(n, ".lean")
        log = logs / (n + "." + stamp + ".log")
        with tempfile.TemporaryDirectory(dir=temp) as stage:
            dst = Path(stage) / rel(n, ".olean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            cmd = [str(compiler), "-j1", "-M24576", "-t0", "-DmaxSynthPendingDepth=3",
                   "-o", str(dst), str(file)]
            with log.open("xb") as stream:
                r = subprocess.run(cmd, cwd=source_root(n), env=env, stdout=stream, stderr=subprocess.STDOUT)
            text = log.read_text(errors="replace")
            check(r.returncode == 0 and dst.is_file() and "sorryAx" not in text and
                  "declaration uses `sorry`" not in text, f"Lean did not verify {n}. See {log}")
            values = [source_sha(n)]
            for ext in EXTENSIONS:
                p = rel(n, ext)
                if (Path(stage) / p).exists():
                    values.append(digest(Path(stage) / p))
                    install(Path(stage) / p, lib / p, values[-1])
            with (logs / (n + ".ok")).open("x") as stream:
                stream.write(" ".join(values) + "\n")
            return values

    children = {n: set() for n in wanted}
    for n in wanted:
        for dep in graph[n]:
            children[dep].add(n)

    @lru_cache(None)
    def cost(n):
        return 1 + (source_root(n) / rel(n, ".lean")).stat().st_size / 16000 + max(
            [cost(x) for x in children[n]] + [0])

    early = {n for n in wanted if n.endswith((".Raw401317Quartic13999ProfileData",
        ".Raw401317Quartic13999Profile", ".RawQuartic13999BellmanData",
        ".PositiveEnergyWeightTail12"))}
    queue = wanted.difference(records)
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while running or queue:
            ready = sorted([n for n in queue if all(d in records for d in graph[n])],
                           key=lambda n: (n not in priority, n not in early, -cost(n), n))
            for n in ready[:args.jobs-len(running)]:
                queue.remove(n)
                running[workers.submit(compile_module, n)] = n
            check(running, "No buildable module. Check dependency graph")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in completed:
                n = running.pop(job)
                records[n] = ("compiled", job.result())
                compiled.add(n)
                print(f"{time.monotonic()-start:8.1f}s {len(records)}/{len(wanted)} {n}", flush=True)
    theorem = {NEAR: "KLS149963.universalPoincareUpper_lt_fifteen",
               SHARP: SHARP + ".universal_poincare_lt_fourteen"}.get(
                   args.target, "KLS14.universalPoincareUpper14")
    check_file = logs / ("audit-" + stamp + ".lean")
    with check_file.open("x") as stream:
        stream.write(f"import {args.target}\n#print axioms {theorem}\n")
    audit = subprocess.run([str(compiler), "-j1", "-t0", check_file.name], cwd=logs, env=env,
                           capture_output=True, text=True)
    report = audit.stdout + audit.stderr
    with (logs / ("audit-" + stamp + ".log")).open("x") as stream:
        stream.write(report)
    print(report, flush=True)
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", report)
    check(audit.returncode == 0 and m and set(s.strip() for s in m[1].split(",")) ==
          {"propext", "Classical.choice", "Quot.sound"}, "Endpoint axiom check failed")
    summary = {"target": args.target, "lean": LEAN, "mathlib": MATHLIB, "theorem": theorem,
               "cached": len(used), "compiled": len(compiled), "modules": records}
    with (build / ("verified-" + args.target + "-" + stamp + ".json")).open("x") as stream:
        json.dump(summary, stream, sort_keys=True, indent=2)
        stream.write("\n")
    print("Verified", args.target, "in", lib, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, help="ConvexMix project root with its .lake directory")
    parser.add_argument("--unsplit", action="store_true", help="Use the unpartitioned upstream finite proof")
    parser.add_argument("--build", type=Path, help="Writable output directory")
    parser.add_argument("--target", choices=TARGETS, default=SHARP)
    parser.add_argument("--jobs", type=int, choices=range(1, 8), default=2)
    parser.add_argument("--lean", type=Path, help="Path to the pinned Lean compiler executable")
    parser.add_argument("--fresh", action="store_true", help="Compile all KLS modules without reuse")
    parser.add_argument("--plan", action="store_true", help="Check versions and report exact cache matches")
    parser.add_argument("--source-only", action="store_true", help="Check all bundled source fingerprints and imports")
    try:
        run(parser.parse_args())
    except (RuntimeError, OSError, subprocess.SubprocessError, ValueError) as err:
        sys.exit(str(err))
