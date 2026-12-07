# Weak Convergence of the Iterations for Asymptotically $G$-Nonexpansive Maps on Banach Spaces with a Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Asrifa Sultana**, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps on Banach spaces with a graph*, `arXiv:2202.12728v1` (2022).

All definitions, lemmas, theorems, corollaries, examples, and statement-discrepancy counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero custom or external axioms.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Asrifa Sultana, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps on Banach spaces with a graph* (`arXiv:2202.12728v1`, `main.tex`). Every item below cites the compiled TeX source of `arXiv:2202.12728v1`, provides a compiling Lean 4 counterexample satisfying all standing and local assumptions of the paper, and points to the corresponding amended statement.

---

### 1. Ambient vs. Domain-Restricted Walk-Length Sets in Section 3, Theorem 3.2

- **Source location (`arXiv:2202.12728v1`)**: Section 3, Theorem 3.2 (`main.tex` lines 322–335), conditions (a) (line 328) and (b) (line 329).
- **Statement in `arXiv:2202.12728v1`**: Let $X$ be a uniformly convex Banach space endowed with a weakly continuous duality mapping and a directed graph $G$ with $V(G) = X$ and $\Delta \subseteq E(G)$. Let $K \subseteq X$ be nonempty, closed, convex, and bounded, and let $T : K \to K$ be asymptotically $G$-nonexpansive, continuous, and asymptotically regular. Suppose there exist $L \in \mathbb{N}$ and $x_0 \in K$ such that:
  - (a) $T(x_0) \in [x_0]_G^L$;
  - (b) if $T^n(x_0) \in [T^{n-1}(x_0)]_G^L$ for all $n \in \mathbb{N}$ and $T^{n_k}(x_0) \rightharpoonup y^*$ weakly, then $(T^{n_k}(x_0), y^*) \in E(G)$ for all $k$.
  Then $\{T^n(x_0)\}_n$ converges weakly toward a fixed point $x^*$ of $T$.
- **Note**: In Jachymski's graph framework (`Digraph.walkLengthSet`), $[x]_G^L$ consists of vertices reachable from $x$ by a directed walk of length $L$ in the ambient vertex set $V(G) = X$. Because $T : K \to K$ is only assumed to map $K$ into $K$ and preserve $G$-edges between points of $K$, a walk $x_0 = z_0, z_1, \dots, z_L = T(x_0)$ of length $L \ge 2$ whose intermediate vertex $z_1$ lies in $X \setminus K$ need not push forward under $T$ to a length-$L$ walk from $T(x_0)$ to $T^2(x_0)$. When $T^2(x_0) \notin [T(x_0)]_G^L$, the antecedent $\forall n \ge 1,\, T^n(x_0) \in [T^{n-1}(x_0)]_G^L$ of condition (b) does not hold, so condition (b) holds vacuously without constraining weak cluster points of $\{T^n(x_0)\}_n$.
- **Lean 4 counterexample**: [`walkCexSpiral_counterexample`](Papers/arxiv_2202_12728/WalkCounterexample.lean) in [`WalkCounterexample.lean`](Papers/arxiv_2202_12728/WalkCounterexample.lean). On the real Hilbert space $X = \mathbb{C}$ (uniformly convex and admitting the Riesz weakly continuous duality mapping), let $K = \{z \in \mathbb{C} : \|z\| \le 1\}$, define the outward spiral map
  $$T(z) = \Bigl(1 + \frac{1}{2}(1 - \|z\|)^2\Bigr) e^{i(1 - \|z\|)} z,$$
  take $x_0 = \frac{1}{2} \in K$ and $w = 2 \in \mathbb{C} \setminus K$, and equip $\mathbb{C}$ with the reflexive digraph $G$ whose edges are the diagonal $\Delta$ together with $(x_0, w)$ and $(w, T(x_0))$. Every edge of $G$ with both endpoints in $K$ lies on $\Delta$, so $T$ is asymptotically $G$-nonexpansive on $K$, continuous on $\mathbb{C}$, and asymptotically regular on $K$; $T(x_0) \in [x_0]_G^2$ via $(x_0, w, T(x_0))$; and $T^2(x_0) \notin [T(x_0)]_G^2$, so condition (b) holds. However, the cumulative arguments $\Theta_n = \sum_{k=0}^{n-1} (1 - \|T^k(x_0)\|)$ diverge at least harmonically with step sizes in $(0, \frac{1}{2}]$, so $\{T^n(x_0)\}_n$ has no weak limit in $\mathbb{C}$ (`not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral`).
- **Amended statements**: Replacing $[x]_G^L$ by the $K$-restricted walk set $[x]_{G|_K}^L$ (`Digraph.walkLengthSetOn G K L x`, requiring all walk vertices to lie in $K$, which matches the convex-combination walk construction inside $K$ used in Section 4, `main.tex` lines 357–358) ensures $T^n(x_0) \in [T^{n-1}(x_0)]_{G|_K}^L$ for all $n \ge 1$ and yields weak convergence to a fixed point: see [`IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn`](Papers/arxiv_2202_12728/MainResults.lean) in [`MainResults.lean`](Papers/arxiv_2202_12728/MainResults.lean). Alternatively, retaining ambient walks $[x]_G^L$ under global edge preservation $\forall x, y \in X,\, (x, y) \in E(G) \Rightarrow (T(x), T(y)) \in E(G)$ is formalized in [`exists_fixedPoint_tendsto_toWeakSpace_of_walkLengthSet_of_adj`](Papers/arxiv_2202_12728/MainResults.lean).

---

### 2. Parameter Product and Domain Invariance in Section 3, Example 3.1

- **Source location (`arXiv:2202.12728v1`)**: Section 3, Example 3.1 (`main.tex` lines 219–227).
- **Statement in `arXiv:2202.12728v1`**: On $X = (\ell^2, \|\cdot\|_2)$, Example 3.1 sets
  $$K = \Bigl\{x \in \ell^2 : \|x\|_2 \le \frac{1}{2}\Bigr\} \cup \{(1, 0, 0, \dots)\}$$
  and defines $f : K \to K$ by $f(x_1, x_2, x_3, \dots) = (0, x_1^2, b_2 x_2, b_3 x_3, \dots)$, where $0 < b_n < 1$ for every $n \ge 2$ and $\prod_{n=2}^\infty b_n = 1$, claiming that $f$ maps $K$ into $K$ and is asymptotically $G$-nonexpansive (for $E(G) = \{(x, y) : \|x - y\|_2 < \frac{1}{2}\}$) without being asymptotically nonexpansive.
- **Note**: Two independent obstructions arise in the literal formula:
  1. For any real sequence $(b_n)_{n \ge 2}$ satisfying $0 < b_n < 1$ for all $n \ge 2$, every partial product ($N \ge 2$) satisfies $\prod_{n=2}^N b_n \le b_2 < 1$, so $\lim_{N \to \infty} \prod_{n=2}^N b_n = 1$ cannot hold.
  2. Regardless of $(b_n)$, the point $e_1 = (1, 0, 0, \dots) \in K$ is mapped by $f(x_1, x_2, \dots) = (0, x_1^2, b_2 x_2, \dots)$ to $e_2 = (0, 1, 0, \dots)$, which satisfies $\|e_2\|_2 = 1 > \frac{1}{2}$ and $e_2 \neq e_1$, so $f(e_1) \notin K$. (In addition, line 223 notes that $(x, y) \in E(G)$ for $x, y \in K$ forces $x, y \in \{z : \|z\|_2 \le \frac{1}{2}\}$, which omits the reflexive edge $(e_1, e_1) \in E(G)$.)
- **Lean 4 counterexamples**:
  - [`not_exists_seq_Ioo_tendsto_prod_one`](Papers/arxiv_2202_12728/WalkCounterexample.lean) in [`WalkCounterexample.lean`](Papers/arxiv_2202_12728/WalkCounterexample.lean) proves that no sequence $b : \mathbb{N} \to \mathbb{R}$ satisfies both $\forall n \ge 2,\, b_n \in (0, 1)$ and $\lim_{N \to \infty} \prod_{n=2}^N b_n = 1$.
  - [`not_mapsTo_sultanaLiteralMap`](Papers/arxiv_2202_12728/Examples.lean) in [`Examples.lean`](Papers/arxiv_2202_12728/Examples.lean) proves on $\ell^2(\mathbb{N}; \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) that for every parameter sequence $b$, the literal shift sends $e_0 = (1, 0, 0, \dots) \in K$ to $e_1 = (0, 1, 0, \dots) \notin K$.
- **Amended example**: Keeping the same ambient space $\ell^2(\mathbb{N}; \mathbb{R})$, the same subset $K = \{x \in \ell^2 : \|x\|_2 \le \frac{1}{2}\} \cup \{e_0\}$, and the same threshold graph $E(G) = \{(x, y) : \|x - y\|_2 < \frac{1}{2}\}$, defining the coordinate-aligned map
  $$f(x_0, x_1, x_2, \dots) = (x_0^2, b_1 x_1, b_2 x_2, \dots) \qquad (b_n \in [0, 1])$$
  fixes $e_0$, maps $K$ into $K$ (`mapsTo_sultanaRepairedMap`), accounts for both the $\frac{1}{2}$-ball component and the diagonal edge $(e_0, e_0)$ (`sultanaExampleDigraph_adj_cases`), is asymptotically $G$-nonexpansive on $K$ (`isAsymptoticallyGNonexpansiveOn_sultanaRepairedMap`), and is not asymptotically nonexpansive on $K$ since $\|f^i(\frac{1}{2} e_0) - f^i(e_0)\|_2 \ge \frac{3}{2} \|\frac{1}{2} e_0 - e_0\|_2$ for all $i \ge 1$ (`not_isAsymptoticallyNonexpansiveOn_sultanaRepairedMap` and `exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn` in [`Examples.lean`](Papers/arxiv_2202_12728/Examples.lean)).

*(Proof-step note on Section 4, Theorem 4.1, `main.tex` line 358: along a weakly convergent subsequence $T^{n_k}(x_0) \rightharpoonup x^*$, the strict asymptotic-radius inequality $\limsup_{k \to \infty} \|T^{n_k}(x_0) - x^*\| < \varepsilon$ yields $\|T^{n_k}(x_0) - x^*\| < \varepsilon$ for all sufficiently large $k$ rather than for every $k$; passing to a tail subsequence via `IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_eventually_adj` establishes Theorem 4.1 unconditionally under its exact stated hypotheses.)*

## Source & Attribution

- **Title**: Weak convergence of the iterations for asymptotically $G$-nonexpansive maps on Banach spaces with a graph
- **Author**: Asrifa Sultana (Department of Mathematics, Indian Institute of Technology Bhilai)
- **Source**: https://arxiv.org/abs/2202.12728 (formalized version: `arXiv:2202.12728v1`, submitted 2022-02-25)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (full legal text: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the CC0 1.0 Universal Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Disclaimer of Warranties**: The original preprint is provided "as-is", without warranties of any kind, as set out in Section 4(b) of the CC0 1.0 Universal legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2202_12728/` (re-exported by `Papers/arxiv_2202_12728.lean`) and the companion file `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2202.12728v1`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope & Reusable Foundations

The paper establishes weak convergence of Picard iterates $\{T^n(x)\}_{n \in \mathbb{N}}$ toward a fixed point in uniformly convex real Banach spaces admitting a weakly continuous duality mapping when the nonexpansive or asymptotically nonexpansive hypothesis is restricted to the directed edges of a graph $G$, unifying Bose's 1978 weak convergence theorem with Jachymski's graph-contraction framework, partially ordered Banach spaces, and Edelstein-type uniformly locally nonexpansive mappings.

Supporting domain-agnostic functional-analytic foundations are formalized in `PaperLib`:

- [`PaperLib/Analysis/NormedSpace/WeakDualityMap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/WeakDualityMap.lean): scalar gauge functions (`NormedSpace.IsGaugeFunction`), gauge potentials (`NormedSpace.gaugePotential`), Asplund's subgradient inequality (`NormedSpace.IsGaugeDualityMap.apply_sub_le_gaugePotential_sub`), sequential weak-to-weak\* continuity (`NormedSpace.HasWeaklyContinuousDualityMap`), Opial's strict `liminf` inequality (`NormedSpace.HasWeaklyContinuousDualityMap.toHasOpial`), the Gossez–Lami Dozo strict `limsup` inequality (`NormedSpace.HasWeaklyContinuousDualityMap.limsup_sub_lt_limsup_sub`), instances for real inner product spaces and $\ell^p(\iota; \mathbb{R})$ ($1 < p < \infty$), and failure on $\ell^2(\mathbb{N}; \mathbb{R}) \times \mathbb{R}$ with the supremum norm.
- [`PaperLib/Analysis/FixedPoint/AsymptoticallyNonexpansive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/AsymptoticallyNonexpansive.lean): `limsup` characterization of Edelstein's asymptotic radius functional (`asymptoticRadiusFun_eq_limsup`), strong norm convergence of asymptotic-radius minimizing sequences in uniformly convex Banach spaces (`tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun`, Section 2 Lemma 2.1), weak sequential compactness via Milman–Pettis and Eberlein–Šmulian (`tendsto_subseq_toWeakSpace_of_uniformConvexSpace`, `tendsto_toWeakSpace_of_forall_subseq`), Bose's weak-limit asymptotic center identity (`asymptoticCenter_eq_of_tendsto_toWeakSpace`, Section 2 Lemma 2.2), Goebel–Kirk's fixed-point theorem (`IsAsymptoticallyNonexpansiveOn.nonempty_fixedPointsOn`), Bose's weak iteration convergence theorem (`IsAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`, Section 1 Theorem 1.1), and Goebel–Kirk's infinite-dimensional shift witness (`goebelKirkMap`) on $\ell^2(\mathbb{N}; \mathbb{R})$.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2202_12728`.

| Paper Section & Item (`arXiv:2202.12728v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 1**: Asymptotically nonexpansive & regular maps; Bose's Theorem 1.1 | [`AsymptoticallyNonexpansive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/AsymptoticallyNonexpansive.lean), [`MainResults.lean`](Papers/arxiv_2202_12728/MainResults.lean) | `IsAsymptoticallyNonexpansiveOn`, `IsAsymptoticallyRegularOn`, `IsAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`, `exists_fixedPoint_tendsto_toWeakSpace_of_top` |
| **Section 2**: Uniformly convex spaces, weakly continuous duality maps, Hilbert & $\ell^p$ spaces; Lemma 2.1; Lemma 2.2 | [`WeakDualityMap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/WeakDualityMap.lean), [`BrowderGohdeKirk.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/BrowderGohdeKirk.lean), [`AsymptoticallyNonexpansive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/AsymptoticallyNonexpansive.lean) | `NormedSpace.HasWeaklyContinuousDualityMap`, `InnerProductSpace.toHasWeaklyContinuousDualityMap`, `lp.instHasWeaklyContinuousDualityMap`, `existsUnique_asymptoticCenter`, `tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun`, `asymptoticCenter_eq_of_tendsto_toWeakSpace` |
| **Section 3**: Directed graphs, walk-length sets $[x]_G^L$ & $[x]_{G\lvert_K}^L$, Definition 3.1, Remark 3.1 | [`Defs.lean`](Papers/arxiv_2202_12728/Defs.lean) | `Digraph.comparabilityDigraph`, `Digraph.leDigraph`, `Digraph.walkLengthSet`, `Digraph.walkLengthSetOn`, `IsAsymptoticallyGNonexpansiveOn`, `IsMonotoneAsymptoticallyNonexpansiveOn`, `IsMonotoneAsymptoticallyNonexpansiveOn.asymptoticallyGNonexpansive_comparability` |
| **Section 3**: Remark 3.2 & Example 3.1 ($\ell^2$ separation) | [`MainResults.lean`](Papers/arxiv_2202_12728/MainResults.lean), [`Examples.lean`](Papers/arxiv_2202_12728/Examples.lean), [`WalkCounterexample.lean`](Papers/arxiv_2202_12728/WalkCounterexample.lean) | `isAsymptoticallyGNonexpansiveOn_top_iff`, `not_exists_seq_Ioo_tendsto_prod_one`, `not_mapsTo_sultanaLiteralMap`, `sultanaRepairedMap`, `exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn` |
| **Section 3**: Theorem 3.1, Remark 3.3, Theorem 3.2, Corollary 3.1 | [`MainResults.lean`](Papers/arxiv_2202_12728/MainResults.lean), [`WalkCounterexample.lean`](Papers/arxiv_2202_12728/WalkCounterexample.lean) | `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`, `exists_fixedPoint_tendsto_toWeakSpace_of_top`, `walkCexSpiral_counterexample`, `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn`, `exists_fixedPoint_tendsto_toWeakSpace_of_walkLengthSet_of_adj`, `IsMonotoneAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace` |
| **Section 4**: Uniformly locally nonexpansive maps (Eq. (1)) & Theorem 4.1 | [`Defs.lean`](Papers/arxiv_2202_12728/Defs.lean), [`MainResults.lean`](Papers/arxiv_2202_12728/MainResults.lean), [`Examples.lean`](Papers/arxiv_2202_12728/Examples.lean) | `Digraph.ltDistDigraph`, `IsUniformlyLocallyNonexpansiveOn`, `exists_mem_walkLengthSetOn_ltDistDigraph_of_convex`, `IsUniformlyLocallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`, `localWitness_joint_satisfiability` |

## Infinite-Dimensional Witnesses

[`Examples.lean`](Papers/arxiv_2202_12728/Examples.lean) verifies joint hypothesis satisfiability of all main results on infinite-dimensional spaces (`orderedL2Witness_joint_satisfiability` on $L^2(\mathbb{N})$ for Section 3, and `localWitness_joint_satisfiability` on $\ell^2(\mathbb{N}; \mathbb{R})$ for Section 4 with multi-step $L \ge 2$ convex-walk subdivision).

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2202_12728
```
