# Spectral input for the explicit volume bounds

This directory bundles the unchanged `lean_14` subtree of
[Hongru Zhao's KLS15 repository](https://github.com/HongruZhao/KLS15/tree/a83ea1f7d04dbddd881b853b43f5b6a18258b059/lean_14)
at commit `a83ea1f7d04dbddd881b853b43f5b6a18258b059`. The upstream project is
licensed under [Apache 2.0](lean_14/LICENSE). Keep the [upstream notice](lean_14/NOTICE),
[merged project notice](lean_14/provenance/MERGED_PROJECT_NOTICE.txt), all
`*_LICENSE` files, original source headers and the `third_party` directory
with any redistribution. The local verifier does not run any upstream scripts.

## Targets

| Argument to `--target` | Local modules | New modules with full cache match | Consequence |
| --- | ---: | ---: | --- |
| `KLSConstantImprovement.OriginalQuartic13999Endpoint` (default) | 2,607 | 1,305 | Universal Poincaré constant at most 13.999, hence below 14 |
| `KLS14` | 2,645 | 1,343 | Universal Poincaré constant at most 14 |
| `ActualKLS149963Endpoints` | 1,651 | 349 | Universal Poincaré constant below 15, hence at most 25 |
| `AxiomAudit` | 2,647 | 1,345 | Public KLS14 theorem queries and the explicit upper bound |

The counts in this table describe the original import graph. For the default
13.999 target the local verifier decomposes one finite proof into 58
separate instances plus a common prefix. The actual graph has 2,666
modules, 1,364 outside the common dependency cache. Every inequality
uses the original exact rational tactic. The original universal statement
is then derived by 58 cases in Lean. This is a local adaptation of
`LongPrefixWeightedProfileData.coefficient_finite`, leaving the bundled
upstream files unchanged. The generated sources go to `$BUILD/finite`;
the complete set used for this run is in [finite](finite/). Compare the
original in [lean_14](lean_14/KLSConstantImprovement/LongPrefixWeightedProfileData.lean).
The pre-split modules and the original module cannot share one build
directory. In a separate directory, `--unsplit` selects the original
monolithic file, which can require substantial additional memory.

These dependencies cover the transitive local imports of each entry point. There are
2,955 Lean sources in the distribution. Building a target does not check
unrelated Lean modules. All targets additionally require the pinned Mathlib
build. The upper bound below 15 alone leaves the bound by 14 open.

## Local replay

Use Python 3.9 or newer and an already installed Lean 4.35.0-rc3
(commit `470d5ce1400764999581fd26d5d72b00d990b0f4`). The project argument
points to the ConvexMix Lean root with its `lean-toolchain`, Lake manifest,
and `.lake/packages` containing Mathlib at revision
`4beb549110aa44b87d699166cece6e3642bddf34` with compiled dependencies.
A separate writable directory holds the verification output. The commands
below use environment variables `PROJECT` and `BUILD` for these two paths.

```sh
python3 -I spectral/verify.py --source-only
python3 -I spectral/verify.py --project "$PROJECT" --build "$BUILD" --plan
python3 -I spectral/verify.py --project "$PROJECT" --build "$BUILD" --target ActualKLS149963Endpoints --jobs 3
python3 -I spectral/verify.py --project "$PROJECT" --build "$BUILD" --target KLSConstantImprovement.OriginalQuartic13999Endpoint --jobs 3
```

The verifier uses an already installed Elan toolchain directly. For a
different installation location pass `--lean /path/to/bin/lean`.
No Git, Lake, downloads or network services are used. The build launches
at most seven one-thread Lean processes, with two by default. Use one
worker if memory is limited.

Each target writes objects into `$BUILD/lib`, per-module logs and receipts
into `$BUILD/logs`, and a JSON summary after the axiom query succeeds.
Add `$BUILD/lib` before the project dependencies on `LEAN_PATH` for checking
the ConvexMix bridge modules. `VerifiedKLS25.lean` requires the smaller
target and `VerifiedKLS14.lean` requires the default 13.999 endpoint.
The separate `KLS14` target gives the stronger upstream 13.810833 bound.
It is optional for the volume-law proof. Both bridges also import
`GapExplicit` and `VolumeRows` from the enclosing project.

## What is checked

* The verifier checks the SHA-256 fingerprints of 2,986 files, compares
  the release manifest and independently compares each local import list
  to its Lean source. `--source-only` stops after these checks.
* `--plan` also checks compiler and package pins and reports candidate
  cache matches. Neither preliminary check elaborates any theorem.
* The optional KLS500 cache comes from revision
  `c1a50992a81456849996deef2971d4a0b3190bdd`. Each reused module must have
  matching Lean source, matching object hashes for all listed companions,
  and the same guarantees recursively for its local dependencies.
  The stored fingerprints correspond to 1,302 modules of the original
  local cache and include `.olean.private`, `.olean.server` and `.ir`
  companions when present. Cache mismatches trigger local compilation.
* The planning step computes the split import graph in memory. It checks any
  existing fragments without creating files. A fresh build checks that the
  directory is empty before it writes the 60 fragments. The command
  `python3 -I -B spectral/test_verify.py` tests this behavior with a simulated
  compiler. Actual planning requires the pinned compiler and dependencies.
* A build can resume in its own trusted directory. Before accepting a
  saved receipt, the verifier checks the current source and object
  fingerprints and the presence of its previously checked dependencies.
  Use a new empty directory and `--fresh` to compile every KLS module
  in the selected closure without any KLS object reuse. Mathlib and Lean
  remain external dependencies in this mode. Keep build directories
  private and do not run simultaneous verifiers in the same directory.
* Each successful build invokes Lean again on the actual target and
  checks that `#print axioms` of the public inequality reports precisely
  `propext`, `Classical.choice` and `Quot.sound`. The local JSON report
  distinguishes newly compiled modules, resumed modules and KLS500 reuse.
  Upstream verification records document their release, independently
  of the outcome of this local replay.
