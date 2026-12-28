"""Check recorded source digests, queries and replay logs using Python alone."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

RECORDS = Path(__file__).resolve().parent
ROOT = RECORDS.parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_digest(path, expected):
    require(path.is_file() and sha256(path.read_bytes()).hexdigest() == expected,
            f"Missing or changed file: {path.relative_to(ROOT)}")


def verify_record(branch, target_lists):
    directory = RECORDS / branch
    targets = [name for file in target_lists
               for name in (RECORDS / file).read_text(encoding="utf-8").split()]
    require(len(set(targets)) == len(targets) and
            (directory / "targets.txt").read_text().split() == targets, f"{branch}: targets differ")
    modules = {p.stem: p for p in (ROOT / "lean").glob("*.lean")}
    for path in (ROOT / "thresholds").glob("*.lean"):
        if branch == "full" or path.stem in {"Threshold14000", "VerifiedKLS25"}:
            modules[path.stem] = path
    with (directory / "compiled.tsv").open(encoding="utf-8") as stream:
        compiled = list(csv.DictReader(stream, delimiter="\t"))
    require(sorted(r["module"] for r in compiled) == sorted(modules) ==
            (directory / "modules.txt").read_text().split(), f"{branch}: module inventory differs")
    for row in compiled:
        verify_digest(modules[row["module"]], row["source_sha256"])

    queries = ("".join(f"import {m}\n" for m in sorted(modules)) + "\n" +
               "".join(f"#check {n}\n#print axioms {n}\n" for n in targets))
    require((directory / "Check.lean").read_text(encoding="utf-8") == queries,
            f"{branch}: generated queries differ")
    axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",
                        (directory / "types.log").read_text(encoding="utf-8"), re.M)
    require([name for name, _ in axioms] == targets, f"{branch}: axiom queries differ")
    for name, text in axioms:
        require({x.strip() for x in text.split(",")} == {"propext", "Classical.choice", "Quot.sound"},
                f"{branch}: unexpected axiom report for {name}")
    log = (directory / "replay.log").read_text(encoding="utf-8")
    require(re.findall(r"^Kernel replay passed: (.+)$", log, re.M) == targets,
            f"{branch}: incomplete replay record")
    require(log.rstrip().endswith("Identical types and proof terms: " +
                                 ("3101" if branch == "full" else "3059")),
            f"{branch}: missing replay summary")

    spectral = json.loads((directory / "spectral.json").read_text())["modules"]
    for name, (_, digests) in spectral.items():
        path = Path(*name.split(".")).with_suffix(".lean")
        source = ROOT / "spectral/finite" / path
        if not source.is_file():
            source = ROOT / "spectral/lean_14" / path
        verify_digest(source, digests[0])
    print(f"{branch}: {len(modules)} modules, {len(targets)} named targets, "
          f"{len(spectral)} spectral sources match the archived records.")


def main():
    for row in (RECORDS / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        require(not Path(name).is_absolute() and ".." not in Path(name).parts, "Invalid archive path")
        verify_digest(ROOT / name, expected)
    packages = json.loads((ROOT / "lean/lake-manifest.json").read_text())["packages"]
    index = json.loads((ROOT / "dependencies/index.json").read_text())
    require(sorted((p["name"], p["rev"], p["url"]) for p in packages) ==
            sorted(tuple(entry[:3]) for entry in index), "Dependency snapshot revisions differ")
    verify_record("full", ["targets.txt", "14000.txt", "9000.txt"])
    verify_record("14000", ["targets.txt", "14000.txt"])
    print("Archive consistency check passed. No Lean compilation or kernel replay was performed.")


if __name__ == "__main__":
    main()
