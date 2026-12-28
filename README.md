# Mixability in vector spaces

**Qiyu Fang** and **Mingxuan Wu**

[Mathematical results](RESULTS.md) · [High-dimensional convex bodies](results/01-high-dimensional/) · [Paper (PDF)](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf) · [LaTeX source](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.tex) · [Lean 4](results/01-high-dimensional/README.md#verification) · [Verification records](results/01-high-dimensional/verification/VERIFICATION.md) · [Citation](CITATION.cff)

This project studies how many random vectors with a prescribed common distribution can be coupled so that their sum is constant. Its starting point is **Open Problem 5** in Ruodu Wang's [*Current open questions in complete mixability* (2015), §2.5, PDF p. 14](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14).

> Is a uniform distribution on a convex set $C\subset\mathbb{R}^d$ necessarily $n$-CM for all $n\geq d+1$?

For a convex body $K$ with normalized volume $\mu_K$ and centroid $g_K$, the question asks whether one can construct $X_1,\ldots,X_n$ on a common probability space with

$$
X_i\sim\mu_K \quad (1\le i\le n), \qquad
X_1+\cdots+X_n=n g_K \quad\text{almost surely}.
$$

The dependence is free to vary. The least integer $m$ for which this is possible for **every** convex body in dimension $d$ and **every** $n\ge m$ is denoted by $N(d)$. A simplex gives the lower bound $N(d)\ge d+1$.

## Research results

| No. | Paper | Main conclusion |
| :--- | :--- | :--- |
| [01](results/01-high-dimensional/) | [*Complete Mixability of High-Dimensional Convex Bodies*](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf) | $N(d)=d+1$ for all sufficiently large $d$. The result extends to prescribed densities between fixed positive bounds when the centroid is preserved. |

A simplex shows that the count $d+1$ is optimal. For uniform volume, Theorem 2 gives the sufficient dimension $9000$ under the [analytic estimates](RESULTS.md#analytic-assumptions-in-014) with $P=14$. The accompanying Lean development supplies these estimates. By projection, it remains to establish the case $n=d+1$ in each dimension $2\le d<9000$.

## Reading the repository

The [results index](RESULTS.md) gives precise hypotheses, conclusions and links to individual Lean declarations. Each numbered directory in [results/](results/) keeps the manuscript, its Lean sources, dependency versions and instructions together. For the high-dimensional paper, start with the [proof strategy on page 3](results/01-high-dimensional/paper/Fang-Wu-High-Dimensional-Mixability.pdf#page=3) or the [guide to the formalization](results/01-high-dimensional/README.md#verification).
