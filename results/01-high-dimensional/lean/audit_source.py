#!/usr/bin/env python3
"""Read-only KLS500 source and historical-receipt audit (Python 3.9+).

Usage: python3 -B audit_source.py /path/to/HongruZhao/KLS500
No checkout, network access, compilation or execution of upstream code.
A local Lean build and #print axioms are separate checks.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

COMMIT = "c1a50992a81456849996deef2971d4a0b3190bdd"
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
# Fixed independently of the path being checked. The inventory binds every
# library source, including both public entries and the two audit modules.
PINS = {
    "lean-toolchain": "bc84812c94489d1e3e191baa1dc10d5eb684382d7fe9d2a5ab085e72c1c67e47",
    "lake-manifest.json": "efe9b1ecc5209fd23e723011f6ea522d149b808582992b639b312c00624bf28e",
    "lakefile.toml": "bb0ab2cc8bff1ca3125b666f35f5a826e607d5e7a436e0040acf7053dc6f89dd",
    "verification/github-source-inventory.json": "af1b93fcd94368bf990834ea4082e2083d77a0054d3d15c4bf69053e2781fa38",
    "verification/portable-source-inventory.json": "292afa37bde2325e3dbea917f6498c1916d5fa33b91a42098a1524a7e13e0477",
    "verification/effective-build-receipt.json": "b77fd8e1d9edd2f356a4b6d5b12ac3cf6c835fa6a014832ba46492946764058a",
    "verification/final-source-scan.json": "7e800a74e6b4fe7c0a2461c40866effad30403608a64fc9bf340b889a8833e73",
    "verification/final-verification-receipt.json": "aae1a58d6d3f60aa7e85c2ac2cd5fa4230c54f87e072c2240c0ccd581d6c1473",
    "verification/all-declaration-axioms.json": "41125f3dfb1f15ccd9ed9140b7f893d5ea69ed539dff050ac810d731b9583ea8",
    "verification/public-interface/StatementAxioms.log": "059a4a4729aa2042c5a194cc65c0013a4c3ffb9ff825afa2d4fd3fb7db89da60",
    "verification/public-interface/interface-build-receipt.json": "c593751df68dfd5d37a688b4e3b40a6ecabcf1023e9360c76a446a65339a0de8",
}


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL " + message)


def checked_bytes(root, name, digest):
    path = root / name
    require(path.is_file(), "missing " + name)
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "SHA-256 " + name)
    return raw


def main(root):
    pinned = {k: checked_bytes(root, k, v) for k, v in PINS.items()}

    def receipt(file):
        return json.loads(pinned["verification/" + file + ".json"])

    inv = receipt("github-source-inventory")
    old = receipt("portable-source-inventory")
    require(len(inv) == 1714 and len(old) == 1712, "inventory sizes")
    require(all(inv.get(p.removeprefix("lean/")) == h for p, h in old.items()),
            "portable and GitHub inventory mismatch")
    sources = {p[:-5].replace("/", "."): checked_bytes(root, p, h).decode()
               for p, h in inv.items() if p.endswith(".lean")}
    require(len(sources) == len(inv), "duplicate or missing source")
    print("HongruZhao/KLS500 at " + COMMIT)
    print("SHA-256 OK for 1,714 Lean files, 3 project pins and 8 receipt or inventory files.")

    # This pinned snapshot uses simple, single-module import statements.
    # This is a source graph check, never a substitute for elaboration.
    edges = {}
    for mod, text in sources.items():
        imports = re.findall(r"^(?:public )?import ([^\n]+)$", text, re.MULTILINE)
        for dep in imports:
            require(dep in sources or dep.split(".")[0] in ("Lean", "Mathlib"),
                    "unrecognized import " + dep + " in " + mod)
        edges[mod] = set(imports).intersection(sources)

    def closure(entry):
        seen = set()
        stack = [entry]
        while stack:
            node = stack.pop()
            if node not in seen:
                seen.add(node)
                stack.extend(edges[node] - seen)
        return seen

    base, full, public = map(closure, ["KLS.FullVerification", "FinalKLSRange", "KLS500"])
    require(len(base) == 1374 and len(full) == 1710 and len(public) == 1711 and
            base < full and public == full | {"KLS500"}, "source closure")
    require("KLS.Definitions" in base, "missing definitions")
    require(set(sources) - public == {"Challenge", "GeneratedProvenanceAudit", "FinalKLS500Audit"},
            "unexpected non-library modules")
    print("Source closures including entry: KLS.FullVerification 1,374,"
          " FinalKLSRange 1,710, KLS500 1,711.")

    build = receipt("effective-build-receipt")
    scan = receipt("final-source-scan")
    final = receipt("final-verification-receipt")
    require(build["success"] and scan["success"] and final["success"]
            and final["kernel_trust_level"] == 0 and set(final["endpoint_axioms"]) == STANDARD,
            "historical receipt status")
    for rows in (build["results"], scan["modules"]):
        require(len(rows) == len(full) and {r["module"] for r in rows} == full,
                "historical module set")
        for row in rows:
            filename = row["module"].replace(".", "/") + ".lean"
            require(row["source_sha256"] == inv[filename], "receipt SHA-256 " + filename)
            require(not row.get("forbidden_tokens"), "source scan " + filename)
    require(all(r["exit_status"] == 0 and r["fresh_object"] and not r["errors"]
                for r in build["results"]), "historical compiler status")
    interfaces = receipt("public-interface/interface-build-receipt")["builds"]
    for row in interfaces:
        mod = row["module"]
        require(row["exit_status"] == 0 and row["fresh_object"], "interface status " + mod)
        if mod in sources:
            require(row["source_sha256"] == inv[mod + ".lean"], "interface " + mod)
        else:
            require(mod == "StatementAxioms", "unexpected interface")
            checked_bytes(root, "verification/public-interface/StatementAxioms.lean", row["source_sha256"])
        checked_bytes(root, "verification/public-interface/" + mod + ".log", row["log_sha256"])

    rows = receipt("all-declaration-axioms")
    declarations = {r["name"]: r for r in rows}
    require(len(rows) == len(declarations) == final["checked_declarations"] == 22017,
            "declaration count")
    require(sum(r["kind"] == "theorem" for r in rows) == final["checked_theorems"] == 19686,
            "theorem count")
    for row in rows:
        require(row["module"] in full and set(row["axioms"]) <= STANDARD,
                "unexpected module or axiom for " + row["name"])
    main_theorem = declarations["KLS.klsConjecture"]
    require(main_theorem["kind"] == "theorem" and main_theorem["module"] == "KLS.FullVerification"
            and set(main_theorem["axioms"]) == STANDARD, "KLS.klsConjecture receipt")
    public_axioms = {}
    for line in pinned["verification/public-interface/StatementAxioms.log"].decode().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match is not None, "unknown public axiom line")
        public_axioms[match[1]] = set(match[2].split(", "))
    require(len(public_axioms) == 5 and public_axioms["KLS500.cheeger197"] == STANDARD
            and all(v <= STANDARD for v in public_axioms.values()), "public axiom logs")
    print("Upstream records match the sources for 1,710 mathematical modules and 2 public entries.")
    print("Upstream axiom logs OK for 22,017 declarations (19,686 theorems) and 5 public endpoints.")
    print("KLS.klsConjecture and KLS500.cheeger197: Classical.choice, Quot.sound, propext.")
    print("Scope: source and upstream receipt consistency only. Local compilation is checked separately.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="KLS500 source root")
    main(parser.parse_args().repository)
