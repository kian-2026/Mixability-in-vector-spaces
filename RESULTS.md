# Mathematical results

[Project overview](README.md) · [Result 01](results/01-high-dimensional/) · [Manuscript (PDF)](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf) · [Verification guide](results/01-high-dimensional/README.md#verification)

Let $d,n$ be positive integers. A probability law $\nu$ with finite mean $m_\nu$ is **$n$-completely mixable** ($n$-CM) if there exist $n$ random vectors with common law $\nu$ whose sum equals $n m_\nu$ almost surely. For a compact convex set $K\subset\mathbb R^d$ with nonempty interior, write $\mu_K$ for normalized volume and $g_K$ for its centroid. Define

$$
N(d)=\min\{m\ge 1:\ \mu_K\text{ is }n\text{-CM for every such }K\text{ and every integer }n\ge m\}.
$$

Wang's Open Problem 5 asks whether $N(d)=d+1$ in every dimension.

## 01 · High-dimensional convex bodies

[*Complete Mixability of High-Dimensional Convex Bodies*](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf)

**Qiyu Fang** and **Mingxuan Wu**

The last column links to declarations in the Lean namespace `ConvexMix.Body`. The Lean proofs of 01.1, 01.4, 01.6 and 01.7 supply the analytic inputs for the explicit dimensions in Theorem 2. The asymptotic results in 01.2 and 01.3 and the simplex argument in 01.5 are independent of these numerical bounds.

| ID | Mathematical statement | Paper | Lean 4 |
| :--- | :--- | :--- | :--- |
| 01.1 | **Sharp threshold.** For every $d\ge 9000$, the counts that work for uniform volume on every convex body are exactly those with $n\ge d+1$. In particular $N(d)=d+1$. | §2.2 and Theorem 2 | [theorem2_sharp9000](results/01-high-dimensional/thresholds/Threshold9000.lean#L18-L20) · [sharp_threshold_verified](results/01-high-dimensional/thresholds/AllDimensions.lean#L16-L19) |
| 01.2 | **Prescribed common law.** Fix $0<a\le 1\le b<\infty$. For $d\ge d_0(a,b)$, every probability law satisfying $a\mu_K\le\nu\le b\mu_K$ and $m_\nu=g_K$ is $n$-CM for every $n\ge d+1$. The choice $a=b=1$ gives the uniform law. | Theorem 1, §2.1 | [theorem1_ambient](results/01-high-dimensional/lean/PrescribedLaw.lean#L69-L77) · [wang_high_dimensional](results/01-high-dimensional/lean/WangHigh.lean#L61-L68) |
| 01.3 | **Strict dual inequality.** Under the hypotheses of 01.2, fix $0<c<a$. In sufficiently large dimension depending on $a,b,c$, each feasible function satisfies the inequality below for every $n\ge d+1$. Its $\nu$-mean vanishes precisely for linear functions in centered coordinates, up to null sets. | Corollary 1, §2.4 | [corollary1_L1](results/01-high-dimensional/lean/PriceClasses.lean#L50-L59) |
| 01.4 | **Explicit sufficient dimensions.** For the uniform law and $n\ge d+1$, the analytic estimates below give a coupling for $d\ge 9000$ with $P=14$, or for $d\ge 14000$ with $P=25$. | Theorem 2, §4.4 | [realization9000](results/01-high-dimensional/thresholds/Threshold9000.lean#L26-L32) · [realization14000](results/01-high-dimensional/thresholds/Threshold14000.lean#L26-L32) |
| 01.5 | **Simplex obstruction.** Uniform volume on a $d$-simplex admits a $(d+1)$-mix and no smaller positive count. For a full-support law on the simplex, a $(d+1)$-mix forces the mean to be the centroid. A strictly positive continuous density arbitrarily close to one can violate this condition. | §2.2 | [simplex_cyclic_mix](results/01-high-dimensional/lean/SimplexBasis.lean#L54-L55) · [simplex_minimum](results/01-high-dimensional/lean/SimplexBasis.lean#L57-L64) · [simplex_center_forced](results/01-high-dimensional/lean/SimplexBasis.lean#L66-L70) · [simplex_tilt_obstruction](results/01-high-dimensional/lean/SimplexBasis.lean#L75-L82) |
| 01.6 | **All dimensions.** For every $d\ge1$, one has $d+1\le N(d)\le\max\{d+1,9001\}$. Thus any counterexample to Wang's question must satisfy $d\le8999$ and $d+1\le n\le9000$. | §2.3 and Theorem 2 | [explicit_threshold_bounds](results/01-high-dimensional/thresholds/AllDimensions.lean#L21-L24) · [counterexample_range](results/01-high-dimensional/thresholds/AllDimensions.lean#L35-L39) |
| 01.7 | **Reduction to finitely many dimensions.** The assertion for every $d\ge1$ and $n\ge d+1$ is equivalent to the assertion for all convex bodies at the single count $n=d+1$ in each dimension $2\le d<9000$. | §2.3 and Theorem 2 | [finiteReduction9000](results/01-high-dimensional/thresholds/Threshold9000.lean#L61-L65) |

### Feasibility in 01.3

Translate $K$ so that $g_K=0$. A function $f\in L^1(\mu_K)$ is feasible if it has a representative and a single set $G\subseteq K$ of full $\mu_K$-measure such that $\sum_i f(x_i)\ge0$ for every tuple in $G^n$ with $\sum_i x_i=0$. The inequality is

$$
\int_K f\,d\nu \;\ge\; c\inf_{v\in\mathbb R^d}\int_K \lvert f(x)-v\cdot x\rvert\,d\mu_K(x).
$$

### Analytic assumptions in 01.4

[Theorem 2 (p. 23)](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=23) assumes the Stein and fourth-moment estimates (11) and the Poincaré inequality (12) with constant $P$ for every isotropic volume law in the given dimension, including the normalized cuts in the proof. The Lean development supplies these inputs in the two explicit cases. Neither numerical dimension is asserted to be minimal. The dimension in the nonuniform result 01.2 can depend on the density bounds.

### Proofs

[Proof strategy, p. 3](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=3) · [Theorem 1, p. 4](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=4) · [Sharpness, p. 5](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=5) · [Projection, p. 5](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=5) · [Duality, p. 6](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=6) · [Approximation estimate, p. 13](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=13) · [Analytic inputs, p. 14](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=14) · [Theorem 2, p. 23](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=23) · [Rational estimates, p. 26](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=26)
