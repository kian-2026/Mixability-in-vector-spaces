# Verification of the high-dimensional results

[Paper and Lean statements](../README.md#from-the-paper-to-lean) · [Build instructions](../README.md#verification) · [Dependencies](../dependencies/README.md) · [Full replay](full/replay.log)

## What the records establish

The [full run](full/replay.log) covers the prescribed-law theorem and both explicit dimension bounds. In the formal conclusions [realization9000](full/types.log#L922-L930) and [realization14000](full/types.log#L858-L866), the only hypotheses beyond the convex body are the dimension bound and $n \ge d+1$. The [dependency report](full/routes.log) identifies the proofs that supply the analytic estimates. The [earlier audit](previous/README.md) records an intermediate stage.

The following runs were archived on 20 December 2026 with Lean 4.35.0-rc3 on macOS (arm64). The subsequent update to the build script changes how it handles output directories. The Lean sources and target lists match the recorded runs. The current archive checks use Python alone.

| Run | Paper modules | Named targets | Distinct replay targets | Evidence |
| --- | ---: | ---: | ---: | --- |
| Full, including both explicit bounds | 223 | 155 | 3,101 | [Sources](full/compiled.tsv) · [Types and axioms](full/types.log) · [Dependencies](full/routes.log) · [Replay](full/replay.log) |
| Separate bound for dimensions ≥ 14,000 | 220 | 132 | 3,059 | [Sources](14000/compiled.tsv) · [Types and axioms](14000/types.log) · [Dependencies](14000/routes.log) · [Replay](14000/replay.log) |

The full run recorded 3,100 local theorem declarations, including internal declarations. One name occurred three times with identical types and proof terms. This gives 3,098 distinct local names plus three upstream targets. The [inventory program](full/Inventory.lean) compares repeated declarations and records the [counts](full/counts.log). The separate replay program performs the kernel check. The dependency closure contained 117,518 constants, including 95,343 theorems. These counts include supporting results from other libraries.

The [replay program](../lean/checks/AllTheorems.lean) checks the dependency closure in a fresh Lean kernel and compares the types and proof terms of the targets. The recorded axioms for all 155 named declarations are `propext`, `Classical.choice` and `Quot.sound`. The [statement log](full/types.log) gives the precise hypotheses and conclusions checked by the kernel. The table below identifies the analytic inputs used in the formal arguments and explains where they differ from the presentation in the paper.

## Which estimates enter each conclusion?

The [route checks](full/routes.log) distinguish three arguments. Names below are in `ConvexMix.Body`.

| Entry point | Scope | Geometric or spectral input used in Lean |
| --- | --- | --- |
| [theorem1_ambient](../lean/PrescribedLaw.lean#L69) · [Statement](full/types.log#L525-L539) | Fixed positive density bounds, with the volume centroid preserved. The starting dimension may depend on the bounds. | [KLS.klsConjecture](../lean/WangHigh.lean#L19) from KLS500. The paper instead uses a logarithmic isoperimetric bound for this step. |
| [realization9000](../thresholds/Threshold9000.lean#L26) | Uniform volume, every integer n ≥ d + 1 and d ≥ 9,000 | [Bound below 14](../thresholds/VerifiedKLS14.lean) from the 13.999 endpoint. |
| [realization14000](../thresholds/Threshold14000.lean#L26) | Uniform volume, every integer n ≥ d + 1 and d ≥ 14,000 | [Bound below 15](../thresholds/VerifiedKLS25.lean), weakened to 25. |

The [intermediate lemmas](full/types.log#L58-L65) `theorem2_9000` and `theorem2_14000` accept `WhiteGap`, `UntiltedEstimates` and `FourRowEstimates` as hypotheses. The [9,000](full/types.log#L914-L930) and [14,000](full/types.log#L850-L866) conclusions supply the estimates within the proofs. Neither dimension bound is asserted to be optimal. The threshold 9,000 applies to uniform volume. The historical Lean names beginning with `proposition2` refer to the four-row estimates, now Proposition 3 in the manuscript.

## Reading the logs

A fresh kernel replay can use previously compiled objects. The [full build](full/compile.log) reused 218 paper modules and compiled five. The [separate build](14000/compile.log) reused 216 and compiled four. Spectral counts overlap between the two runs.

| Spectral run | Matched KLS500 cache | Resumed from receipts | Newly compiled | Source and object digests |
| --- | ---: | ---: | ---: | --- |
| Full | 1,302 | 974 | 390 | [Report](full/spectral.json) · [Log](full/spectral.log) |
| 14,000 | 1,302 | 349 | 0 | [Report](14000/spectral.json) · [Log](14000/spectral.log) |

The [upstream KLS report](../spectral/verification/RELEASE_V3.md) describes the upstream release. The tables above describe the runs for this paper. Compiled objects are external to this archive.

## Inspect the archive without Lean

From `results/01-high-dimensional/`, run these commands with Python 3.9 or later.

~~~sh
python3 -I -B verification/check_archive.py
python3 -I -B spectral/verify.py --source-only
python3 -I -B spectral/test_verify.py
~~~

The first command checks [SHA256SUMS](SHA256SUMS) for the project sources, scripts and historical records, including the upstream fingerprint manifest. It also checks the recorded source digests, the package revisions, the named targets and the replay and axiom records. The second checks the 2,986 bundled upstream files and the import graph. The last exercises directory handling with a simulated compiler. These checks inspect the archive without compiling any proof. To perform a new Lean verification, follow the [full build instructions](../README.md#verification) and use a separate output directory.

## Auxiliary material

- [Full Check.lean](full/Check.lean) and [14,000 Check.lean](14000/Check.lean) are the generated queries from the two runs. The driver regenerates them. [Inventory.lean](full/Inventory.lean) accounts for duplicate declarations.
- [ProfileInterface.lean](arithmetic/ProfileInterface.lean) and the [comparison](arithmetic/comparison.txt) record matching output for 48 definitions, theorem types and axiom queries with the original and split finite calculation. This comparison concerns the interface. The full run used the split calculation.
- [Endpoints.lean](../lean/checks/Endpoints.lean) prints definitions, hypotheses and conclusions so readers can compare the formal statements with the manuscript.
- [HighCheck.lean](../lean/checks/HighCheck.lean) queries the types and axioms of 115 declarations selected for an earlier check.
- [Replay.lean](../lean/checks/Replay.lean) replays the dependencies of specified theorems in an empty kernel and compares their types and proof terms. The current driver uses [ProofRoutes.lean](../lean/checks/ProofRoutes.lean) to check the inputs to each argument and [AllTheorems.lean](../lean/checks/AllTheorems.lean) for the broader replay.
- The [earlier audit](previous/README.md) covered 125 modules. The [source comparison](previous/source-comparison.tsv) lists 125 matching modules and two checks using paths relative to this result. The [additional module list](modules.txt) gives the next 93 core modules. Use [full/modules.txt](full/modules.txt) for the complete set of 223.
- The [numerical checks](paper-validation.txt) record four supplementary Python calculations. The schedules at 9,500 and 15,000 are comparison cases. The manuscript uses 9,000 and 14,000. This file preserves the output of those scripts. The Lean proofs verify the required inequalities independently.
- The [KLS14 reference](../dependencies/KLS14-reference/README.md) identifies the upstream public statement and links to the two spectral estimates used here.
