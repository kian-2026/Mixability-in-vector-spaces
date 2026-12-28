# Earlier verification of 125 modules

[Full verification of 223 modules](../VERIFICATION.md) · [Final statements](../full/types.log) · [Proof dependencies](../full/routes.log) · [Kernel replay](../full/replay.log)

The [audit](audit.txt) and [validation log](validation.txt) record 761 public theorems at an intermediate stage. Their closing note on Theorem 2 concerns the [conditional lemmas](../../lean/TheoremTwo.lean#L66-L87) `theorem2_9000` and `theorem2_14000`. These lemmas take a Poincaré bound and two sampling estimates as arguments. The historical path `checks/Endpoints.lean` refers to [this inspection file](../../lean/checks/Endpoints.lean).

The [comment about a future import](../../lean/TheoremTwo.lean#L87) dates from that stage. The full development imports the spectral theorems through the two modules below and proves the necessary sampling estimates. For a convex body of dimension $d$ and $n \ge d+1$, the final statements have the following dimension hypotheses.

| Dimension | Spectral estimate | Construction and final statement |
| --- | --- | --- |
| $d \ge 9000$ | [VerifiedKLS14](../../thresholds/VerifiedKLS14.lean) | [realization9000](../../thresholds/Threshold9000.lean#L26-L32) |
| $d \ge 14000$ | [VerifiedKLS25](../../thresholds/VerifiedKLS25.lean) | [realization14000](../../thresholds/Threshold14000.lean#L26-L32) |

Both constructions use [volume transport](../../lean/VolumeRows.lean#L18-L25) and four-row sampling, as recorded in the [route checks](../full/routes.log). The [combined theorem](../../thresholds/AllDimensions.lean#L12-L19) gives the sharp universal count for every dimension at least 9,000.

The original [build log](build.txt), [statements](endpoints.txt), and [replay](replay.txt) accompany the earlier audit. The [source comparison](source-comparison.tsv) lists the 127 matching files using paths relative to the result directory.
