# Dependencies and source provenance

[Verification guide](../README.md#verification) · [Recorded runs](../verification/VERIFICATION.md) · [Spectral sources](../spectral/README.md)

## Reproducing the environment

Use the [Lean toolchain](../lean/lean-toolchain) and [Lake manifest](../lean/lake-manifest.json) from the paper project. The recorded compiler was Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`. The verification scripts use the Python standard library and require Python 3.9 or later.

The release includes the paper proofs and the spectral sources described below. Lake supplies the ten external packages at the revisions pinned in the manifest. A first build requires network access for these packages. See the [setup commands](../README.md#verification). A matching environment with compiled packages under `lean/.lake/packages` can also be used. The archive omits toolchain binaries, compiled objects and local copies of the ten external dependency archives.

The [snapshot index](index.json) records the package name, Git revision, repository URL, file count and Lean source count for each archived dependency snapshot. The manifest determines which versions to build. The counts describe those snapshots and may differ from a checkout containing generated files.

| Dependency | Pinned revision | Role |
| --- | --- | --- |
| KLS500 | [`c1a50992a814`](https://github.com/HongruZhao/KLS500/tree/c1a50992a81456849996deef2971d4a0b3190bdd) | Geometric input for the asymptotic theorem and shared spectral modules |
| mathlib | [`4beb549110aa`](https://github.com/leanprover-community/mathlib4/tree/4beb549110aa44b87d699166cece6e3642bddf34) | Mathematical library |
| plausible | [`afc2695efcb6`](https://github.com/leanprover-community/plausible/tree/afc2695efcb6855264d85a45632db1ddc56c8774) | Transitive dependency |
| LeanSearchClient | [`50cd21bc62f2`](https://github.com/leanprover-community/LeanSearchClient/tree/50cd21bc62f2c8357c4f269d1185921cbfcdfc90) | Transitive dependency |
| importGraph | [`d05821707c1d`](https://github.com/leanprover-community/import-graph/tree/d05821707c1db7c14cbfc064594c8c8ebe84b0e8) | Transitive dependency |
| proofwidgets | [`87dfe779d5df`](https://github.com/leanprover-community/ProofWidgets4/tree/87dfe779d5dfd03142ee4fe158911b8eb553ec98) | Transitive dependency |
| aesop | [`36cb0105a76f`](https://github.com/leanprover-community/aesop/tree/36cb0105a76ff3de70add8ae91afb6cfc57fafe3) | Transitive dependency |
| Qq | [`d93a8a062280`](https://github.com/leanprover-community/quote4/tree/d93a8a0622807953d1e424f0fe2a5f5b5520c12e) | Transitive dependency |
| batteries | [`0947ec649687`](https://github.com/leanprover-community/batteries/tree/0947ec649687a40668db7722257c33e31493b7a2) | Transitive dependency |
| Cli | [`843844fa601d`](https://github.com/leanprover/lean4-cli/tree/843844fa601dd56767b1eb22b7ada5b64d5e567a) | Transitive dependency |

## Bundled spectral estimates

[Hongru Zhao's KLS15 source tree](https://github.com/HongruZhao/KLS15/tree/a83ea1f7d04dbddd881b853b43f5b6a18258b059/lean_14) is preserved in [spectral/lean_14](../spectral/lean_14/), with the [license](../spectral/lean_14/LICENSE), [notice](../spectral/lean_14/NOTICE) and [third-party provenance](../spectral/lean_14/provenance/MERGED_PROJECT_NOTICE.txt). The [KLS500 notice](../lean/KLS500-NOTICE.txt) applies to the external KLS500 project.

The [reference copy](KLS14-reference/README.md) matches [the bundled original](../spectral/lean_14/KLS14.lean) byte for byte. The accompanying [third-party credits](KLS14-reference/KLS-NOTICE.txt) cover the upstream release, including its historical tree. This distribution uses `lean_14`. The two bounds in the paper use the 13.999 and 14.9963 endpoints. The stronger upstream 13.810833 result is optional.

The [60 split files](../spectral/finite/) consist of a shared prefix, 58 cases and the reassembled module. The driver generates these in the build directory, leaving the upstream sources unchanged. The [recorded interface comparison](../verification/arithmetic/comparison.txt) and [spectral guide](../spectral/README.md) describe the calculation and cache checks.
