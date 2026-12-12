# Strongly equitable list coloring with cliques close to the list size

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 12, 2026 · [Repository](https://github.com/zxcipo753/kky-ore-strongly-equitable-list-coloring) · [Citation](CITATION.cff) · MIT license

## The problem

Let $G$ be a finite simple graph with $d(x)+d(y)\le 2k-1$ on every edge $xy$. Each vertex $v$ has a list $L(v)$ of at least $k$ colors. For positive order $n=qk+t$, take $1\le t\le k$. A strongly equitable list coloring (SEL) is a proper coloring from the lists with every load at most $q+1$ and at most $t$ loads equal to $q+1$. When $k\mid n$, this convention gives $t=k$. The empty coloring is allowed.

SEL implies equitable list coloring, which requires only the load ceiling $\lceil n/k\rceil$. [Kostochka, Pelsmajer and West](https://doi.org/10.1002/jgt.10137) conjectured this ceiling for every $k>\Delta(G)$. Trimming to $\Delta(G)+1$ can give a larger ceiling. Kierstead, Kostochka and Xiang introduced strong equity in their [planar graph paper](https://doi.org/10.1002/jgt.23203). The paper addresses the [2009 Ore-degree conjecture of Kierstead, Kostochka and Yu](https://doi.org/10.1017/CBO9781107325975.006) and the [stronger formulation for SEL](https://doi.org/10.1007/978-3-032-18810-6_12). The unrestricted problem remains open in this work.

## Main results

**Theorem 6 covers every bounded order ratio.** For every fixed finite $Q$, if $n\le Qk$ and $k\ge k_0(Q)$, there is an SEL coloring. There is no clique restriction.

**Theorem 13 allows arbitrary order.** For every fixed $0<d<1$ and all sufficiently large $k\ge k_0(d)\ge2$, write $b=\lceil\log k\rceil$, with natural logarithms. Remove any family of disjoint cliques of order at least $k-k/b^{100}$. Let $R_0$ be the remaining vertex set and $S_c=\{v:c\in L(v)\}$. It suffices that

$$
\omega(G[R_0\cap S_c])\le (1-d)k\qquad\text{for every color }c.
$$

The cliques need not lie in single supports. Their number, total deficit and exterior attachments are unrestricted subject to the stated hypotheses. This includes deficits $O(k^{1-\rho})$ for each fixed $\rho>0$, in particular arbitrarily many cliques of orders $k-2$ and $k-3$.

**Corollary 15 describes the remaining range.** In a sequence of counterexamples with $k\to\infty$ one must have $n/k\to\infty$. Trim lists arbitrarily to size $k$ and repeatedly remove any clique of order at least $k-k/b^{100}$ in one support. After every such exhaustive extraction, some remaining support must contain a clique of order $k-s$ with

$$
k/b^{100}<s=o(k).
$$

This interval contains, for example, $s=\lceil k/\sqrt{\log k}\rceil$ for large $k$. The fixed gap in Theorem 13 cannot simply be replaced by a gap tending to zero.

## Relation to earlier work

For $n\le 2k$, existence at every $k$ follows by complement matching and the [classical argument with parts of size at most two](https://doi.org/10.1002/jgt.21710) on page 310. Section 8 also controls prescribed outputs and the probability of each assignment. Lemma 7 chooses uniformly among the factors of a regular board to obtain $O(1/k)$ per entry. The thinned board in Lemma 11 gives $O(\log k/k)$ per entry and bounds joint events.

The [prescribed-block and maximum-degree results](https://doi.org/10.5281/zenodo.25109175) and the [deterministic construction](https://doi.org/10.5281/zenodo.25116835) give SEL for $k>\Delta(G)$. The prescribed-block theorem also covers Theorem 1 when all blocks have size $k$, by deleting their internal edges and restoring them after coloring. The present proof uses the same grouping of rare names and accommodates surplus pairs and several short blocks sharing one quota.

The [support paper](https://doi.org/10.5281/zenodo.25041708) splits by the number of popular colors and tracks surviving supports. The [polynomial-surplus paper](https://doi.org/10.5281/zenodo.25017055) also gives a flow criterion when every component of every original support has at most $k$ vertices. Here degree sums allow vertices of degree $2k-2$. Sampling under this bound and preparing two compatible completions for a block let Theorem 13 use a clique gap only on the remaining supports.

## Further results and proof guide

- **Theorem 1** applies at every order and every $k$. With $\delta=2^{-320}$, the blocks have orders in $[(1-\delta)k,(1+\delta)k]$ and each block vertex has at most $\delta k$ neighbors outside its block. Every vertex outside the blocks has total degree at most $\delta k$. Blocks need not be cliques.
- **Theorem 8** allows clique deficits up to $\varepsilon(d)k$ under a fixed gap on the remainder, or on each remaining support. The cut from the smaller-than-$k$ cliques to the remainder has at most $\varepsilon k^2$ edges after setting aside up to $\varepsilon k$ vertices per clique for this count. All edges still constrain the coloring. Total deficit at most $\varepsilon k/3$ suffices.
- **Theorems 10 and 12** develop simultaneous estimates on the cut and a method for reserving compatible transfers. Part VI uses these transfers to switch between two completions of an oversized block.
- **Proposition 16** specializes the [safe-set lemma of Kierstead, Kostochka and Xiang](https://doi.org/10.1016/j.disc.2026.114981) (Lemma 4.1) to the Ore bound. For $k\ge 3s+2$, two cliques of order at least $k-s$ whose union has order $k$ can be deleted and restored after any SEL coloring of the remainder.

The [manuscript](main.tex) contains the full analytic proofs. For the bounded-ratio argument, read Parts I and II, the bounded case of Section 12 and Appendices A–C. Sections 13–16 handle growing loads. Sections 17–26 develop the estimates, repairs and quota adjustments for arbitrarily many cliques. Section 27 gives the necessary deficit range and the finite reductions.

## Reproduction

Build the self-contained LaTeX source with Tectonic.

~~~sh
tectonic main.tex
~~~

The [companion program](verify.py) uses only the Python standard library. Run it from the repository root in both modes.

~~~sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify.py
~~~

Both runs returned exit status zero with empty standard error and byte-identical standard output of 1,324 bytes beginning with **PASS**. The SHA-256 digest of the complete output is

~~~text
a59d1770d244b2fd36720230865ae3a6c732e6131a57f42716642c0d5d8c55b3
~~~

The symmetry-reduced graph search checked 72,146 graph and list witnesses on 47 maximal graph representatives. It used $1\le n\le 6$ with $1\le k<\max(2,n)$ and $n=7$ with $k\in\{2,3\}$. The palette size was $k+2$ for $n\le5$ and for $n=6$ with $k\le3$, and $k+1$ otherwise. Of the witnesses, 72,099 used nonuniform lists and 49,500 attained the degree bound. The two counts can overlap.

| Selected finite checks | Count |
| --- | ---: |
| Additional examples at $k=5,6$ | 588 |
| Rainbow quota increments | 229,178 |
| Flow comparisons and matching factorizations | 18,112 and 4,888 |
| Appendix A prefix breakpoints | 33,700 |
| Sparse cuts and thinned boards | 5,896 and 832 |
| Permutation forcing trials | 123,570 |
| Entry conflict tables | 255,106 |
| Reserve and subset checks | 1,636 |
| Two-state load identities | 1,728 |
| Deterministic peeling cases | 1,232 |
| Support and matching checks | 33,910 |
| Negative controls | 45 |

The adjusted law assigns the full $j=1$ special mass to pairs. The program checks that allocation directly as well as the prefix sums. The 45 negative controls include 40 exact rejections covering 34 distinct reasons and five unsuccessful searches on stars just outside the degree bound.

A separate inspection of the abstract syntax tree (AST) gave **0/0/0/0** in the following order.

| AST category | Count |
| --- | ---: |
| `assert` statements | 0 |
| Calls to `eval`, `exec` or `compile` | 0 |
| Floating-point or complex literals and calls to `float` | 0 |
| `try` statements | 0 |

The program checks finite witnesses, combinatorial identities and rational inequalities. The probability laws, asymptotic bounds, stopping arguments and existence theorems are proved in the manuscript.

## Citation

Peiwei Wu and Qian Peng. *Strongly equitable list coloring with cliques close to the list size*. Preprint, 2026. The [citation file](CITATION.cff) and [Zenodo metadata](.zenodo.json) give the bibliographic details.
