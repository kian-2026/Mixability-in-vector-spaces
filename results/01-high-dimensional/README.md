# 01 · High-dimensional convex bodies

[Project overview](../../README.md) · [Mathematical results](../../RESULTS.md)

## Complete Mixability of High-Dimensional Convex Bodies

**Qiyu Fang** and **Mingxuan Wu**

[**Read the paper (PDF)**](paper/Fang-Wu-High-Dimensional-Mixability.pdf) · [LaTeX source](paper/Fang-Wu-High-Dimensional-Mixability.tex) · [Build the paper](#building-the-paper) · [Main theorem](lean/PrescribedLaw.lean#L69) · [Explicit bounds](thresholds/AllDimensions.lean) · [Verification instructions](#verification)

## The question

In [*Current open questions in complete mixability* (2015), §2.5, PDF p. 14](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14), Ruodu Wang asks

> **Open Problem 5.** Is a uniform distribution on a convex set $C\subset\mathbb{R}^d$ necessarily $n$-CM for all $n\geq d+1$?

For a convex body $K$ with centroid $g_K$, this asks for a coupling of $n$ random vectors such that

$$
X_i\sim\operatorname{Unif}(K)\quad (1\le i\le n),\qquad
\sum_{i=1}^n X_i=n g_K\quad\text{almost surely}.
$$

## Results

For every sufficiently large dimension $d$, the conclusion holds for **all convex bodies** and every $n\ge d+1$. A simplex shows that $d+1$ is the sharp universal point count. The prescribed-law theorem also allows a common density relative to uniform volume bounded between two fixed positive constants, provided the centroid is unchanged.

For uniform volume, the paper gives two sufficient dimensions under explicit analytic estimates. The Lean development supplies these inputs and gives a bound of $d\ge 9000$. This sufficient dimension need not be optimal.

## Reading the proofs

[Theorem 1 and its proof](paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=4) reduce exact mixability to a uniform approximation of the marginal. [Proposition 2](paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=13) proves this estimate using the geometric and probabilistic constructions of Section 3. [Theorem 2 and its proof](paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=23) use a convex separation argument for the explicit bounds. [Appendix A](paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=26) gives the rational estimates.

## From the paper to Lean

The statements below use the namespace `ConvexMix.Body`.

| Paper | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 · Prescribed marginal law | `theorem1_ambient` | [PrescribedLaw](lean/PrescribedLaw.lean#L69) |
| Corollary 1 · Strict dual inequality | `corollary1_L1` | [PriceClasses](lean/PriceClasses.lean#L50) |
| Theorem 2 · Uniform law, $d\ge 9000$ | `realization9000` | [Threshold9000](thresholds/Threshold9000.lean#L26) |
| Theorem 2 · Alternative estimate, $d\ge 14000$ | `realization14000` | [Threshold14000](thresholds/Threshold14000.lean#L26) |
| Sharp point count and projection bounds | `sharp_threshold_verified`, `explicit_threshold_bounds` | [AllDimensions](thresholds/AllDimensions.lean) |

## Building the paper

The [LaTeX source](paper/Fang-Wu-High-Dimensional-Mixability.tex) contains the complete manuscript, one appendix and the bibliography. It requires no separate figures, bibliography database or Lean installation. With TeX Live 2026 and `latexmk`, run the following from this result directory.

~~~sh
latexmk -norc -pdf -no-shell-escape -outdir=build/paper paper/Fang-Wu-High-Dimensional-Mixability.tex
~~~

The new PDF goes to `build/paper/`. The [reference PDF](paper/Fang-Wu-High-Dimensional-Mixability.pdf) stays in `paper/`. See [CITATION.cff](../../CITATION.cff) for the suggested citation.

## Verification

[Archived verification records](verification/VERIFICATION.md) · [Dependency versions and provenance](dependencies/README.md) · [Full kernel replay log](verification/full/replay.log)

The recorded checks and the source files can be compared without installing Lean. The records distinguish the paper modules, imports recovered from a cache and the proof terms checked in a fresh kernel.

The [Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) fix the compiler and dependency revisions. The formalization has 218 core modules and five additional modules for the explicit thresholds. The full verification driver checks 155 named declarations. Its inputs are listed in [targets.txt](verification/targets.txt), [14000.txt](verification/14000.txt) and [9000.txt](verification/9000.txt).

All commands in this guide and the [spectral notes](spectral/README.md) use this result directory as their starting point. From the repository root, first run

~~~sh
cd results/01-high-dimensional
~~~

**Source check.** With Python 3.9 or later, compare the project sources with the archived reports and check the bundled spectral sources and their import graph. These commands run offline without Lean.

~~~sh
python3 -I -B verification/check_archive.py
python3 -I -B spectral/verify.py --source-only
~~~

**Full verification.** Use Lean 4.35.0-rc3 and the dependency versions pinned in the manifest. With Elan installed, prepare the dependencies in the Lean project directory. This step requires network access on a fresh checkout and can be resource-intensive.

~~~sh
cd lean
lake exe cache get
lake build Mathlib KLS.FullVerification KLS.DampedWhiteningWeakLimit \
  KLS.Definitions KLS.FullQuadraticVarianceBound KLS.MomentGradientHomeomorph \
  KLS.OptimalConstants KLS.RawMomentMapContraction KLS.StrongDensityWeakMomentQuadratic
cd ..
~~~

Back in `results/01-high-dimensional/`, the [build driver](build_local.py) expects the compiled dependencies under `lean/.lake/packages`. To use a matching prebuilt environment, point `--project` to that project instead. The driver writes the proof objects and reports to a separate build directory.

~~~sh
BUILD="$(mktemp -d)"
python3 -I build_local.py --project "$PWD/lean" --build "$BUILD" --target full --jobs 2
~~~

The driver writes `types.log`, `routes.log` and `replay.log` in the build directory. It checks the types and axioms of the named results, examines [proof dependencies](lean/checks/ProofRoutes.lean), and [replays declarations](lean/checks/AllTheorems.lean) in a fresh kernel. For the asymptotic argument and the estimates with abstract constants, use `--target core`.

## Dependencies and notices

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4beb549110aa44b87d699166cece6e3642bddf34) and [KLS500](https://github.com/HongruZhao/KLS500/tree/c1a50992a81456849996deef2971d4a0b3190bdd) are external dependencies. See the [KLS500 notice](lean/KLS500-NOTICE.txt).
- The [spectral verification notes](spectral/README.md) describe the bundled [KLS15 sources](spectral/lean_14/), the selected bounds and the finite calculations. The upstream [license](spectral/lean_14/LICENSE), [notice](spectral/lean_14/NOTICE) and [third-party attributions](spectral/lean_14/provenance/MERGED_PROJECT_NOTICE.txt) accompany the sources.
- The [KLS15 release report](spectral/verification/RELEASE_V3.md) and its [machine-readable record](spectral/verification/v3/RELEASE_VERIFICATION.json) document the upstream dependency. The commands in that report refer to the full upstream checkout. Use the instructions above to check this paper.
