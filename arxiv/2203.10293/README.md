# A Note on the Canonical Ramsey Theorem and Ramsey Ultrafilters (`arXiv:2203.10293`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of N. L. Polyakov's preprint *A note on the Canonical Ramsey Theorem and Ramsey ultrafilters* (`arXiv:2203.10293v2`, submitted 2022-03-19).

## Formalization Notes

The notes below record mathematical discrepancies observed when formalizing N. L. Polyakov, *A note on the Canonical Ramsey Theorem and Ramsey ultrafilters* (`arXiv:2203.10293v2`, `main.tex`).

### 1. Gap-Radius Bound in Fact 7 (Item 1) at `n = 2`

- **Source location**: `main.tex` (`arXiv:2203.10293v2`), Section 1, Fact 7, Item 1 (line 338) and its proof (lines 343–348, also invoked on lines 360 and 505).
- **Source statement**: Under the standing assumption $n \ge 2$ (line 153), every $t$-cascade $\bm{x}_0, \bm{x}_1, \ldots, \bm{x}_l$ is asserted to satisfy
  $$r(\bm{x}_0, \bm{x}_i) < \frac{n^t}{2} \quad \text{for all } 1 \le i \le l.$$
- **Note**: For $n = 2$, the geometric series
  $$n^{t-1} + n^{t-3} + \cdots + n^{t-2i+1} < \frac{n^{t+1}}{n^2 - 1}$$
  sums to $\frac{2}{3} \cdot 2^t$ in the limit rather than $\frac{1}{2} \cdot 2^t$; in particular, at $i = 1$ the one-step cascade condition $r(\bm{x}_0, \bm{x}_1) \le n^{t-1}$ gives $r(\bm{x}_0, \bm{x}_1) \le 2^{t-1} = \frac{2^t}{2}$, allowing equality $r(\bm{x}_0, \bm{x}_1) = \frac{2^t}{2}$.
- **Lean counterexample**: Proved in [`exists_counterexample_leftbord_two`](Papers/arxiv_2203_10293/Cascade.lean) (`Papers/arxiv_2203_10293/Cascade.lean`) at $n = 2$, $t = 2$, $l = 1$, taking the trivial one-block partition $P = \{[\mathbb{N}]^2\}$, $Q = [\mathbb{N}]^4 \in P^*$, $X = \mathbb{N}$, $\bm{x}_0 = \{4, 8\}$, and $\bm{x}_1 = \{6, 10\}$. All standing and local hypotheses hold ($d(\bm{x}_0) = 4 \ge 2^2$, $r(\bm{x}_0, \bm{x}_1) = 2 \le 2^1$, $\bm{x}_0 \leftrightarrow_Q \bm{x}_1$), yet $2 \, r(\bm{x}_0, \bm{x}_1) = 4 \not< 2^2$.
- **Amended statement and downstream impact**:
  - In [`gapRadius_cascade_sharp_bound`](Papers/arxiv_2203_10293/Cascade.lean) and [`gapRadius_cascade_bound`](Papers/arxiv_2203_10293/Cascade.lean), we prove the sharp bound valid for **all** $n \ge 2$:
    $$(n^2 - 1) \, r(\bm{x}_0, \bm{x}_i) \le n^{t+1} - n^{t + 1 - 2 i} < n^{t+1}.$$
  - In [`two_mul_gapRadius_cascade_lt`](Papers/arxiv_2203_10293/Cascade.lean), we prove that the original bound $2 \, r(\bm{x}_0, \bm{x}_i) < n^t$ holds for all $n \ge 3$.
  - For $n = 2$, replacing $\frac{n^t}{2}$ by $\frac{n^{t+1}}{n^2 - 1}$ (i.e., $\frac{2}{3} \cdot 2^t$) suffices for every downstream step: both Fact 7 Item 2 (`inter_cascade_succ_subset`, since $n^{t-2i+1} + \frac{n^{t+1}}{n^2 - 1} \le n^t$ for all $n \ge 2$ and $i \ge 2$, as in line 360) and Fact 12 (`relEquivQ_shift`, since $\frac{m}{3} \ge 2n$ at $n = 2$, where $m = 2^{2 \cdot 6 \cdot 5} = 2^{60}$, as in lines 505–507). Thus Lemma 1, Theorem 2, Theorem 1, and all results of Section 2 hold without modification.

### 2. Minor Domain Typo in Fact 10

- **Source location**: `main.tex` (`arXiv:2203.10293v2`), Section 1, Fact 10 (line 451).
- **Note**: The source prints $\bm{x} \in [X]^n$ instead of $\bm{x} \in [X^-]^n$, although sparsity $d(\bm{x})$ (line 161) and cascades (Definition 3, line 319) are defined on subsets of $X^- = X \setminus \{\min(X)\}$. In [`exists_fullCascade_inter_set_eq`](Papers/arxiv_2203_10293/Cascade.lean) and [`exists_fullCascade_inter_eq`](Papers/arxiv_2203_10293/Cascade.lean), the formalization accordingly takes `x ∈ Finset.kSubsets (minusMin X) n`.

## Source & Attribution

- **Title**: *A note on the Canonical Ramsey Theorem and Ramsey ultrafilters*
- **Author(s)**: N. L. Polyakov
- **Copyright**: Copyright © 2022 N. L. Polyakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10293 (`arXiv:2203.10293v2`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, facts, propositions, and theorems in Sections 1 and 2 of `arXiv:2203.10293v2` (`main.tex`). Commented-out draft material in the source TeX is excluded.
- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. The existence of Ramsey ultrafilters on $\mathbb{N}$ (`exists_isRamsey_of_continuumHypothesis`) explicitly takes the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`) as an argument, matching the paper.
- **Note**: One intermediate bound in Section 1 (Fact 7, Item 1) fails at $n = 2$ and is formalized via a sharp replacement valid for all $n \ge 2$ together with a compiling Lean counterexample at $n = 2$; see `## Formalization Notes`.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2203_10293` and are re-exported by [`Papers/arxiv_2203_10293.lean`](Papers/arxiv_2203_10293/).

| Module | Contents | Source Location (`main.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2203_10293/Defs.lean) | Partitions (`IsPartition`, `partEquiv`), homogeneity (`IsHomogeneous`), order indexing (`finsetNth`, `setNth`), $I$-canonical and canonical sets (`IsICanonical`, `IsCanonical`), and the finite canonical partition $\mathcal{P}^*$ (`QSet`, `atomPiece`, `canonPartition`, `ncard_canonPartition_le`). | Section 1, lines 54–128 (Definitions 1–2) |
| [`CascadeBase.lean`](Papers/arxiv_2203_10293/CascadeBase.lean) | Index stabilizers (`I_pq`, `IQ`), metric geometry (`minElem`, `minusMin`, `plusMin`, `setPlusMin`, `setDist`, `sparsity`, `setSparsity`, `setSparsity_anti`, `gapRadius`, `gapRadius_eq_sup_inf'`), triangle inequality, arrow and equivalence relations (`RelArrowPQ`, `RelEquivQ`, `relEquivQ_iff_partEquiv`), and partial order-preserving maps (`domPhi`, `phiPQ`). | Section 1, lines 153–285 (Facts 1–4, 8) |
| [`Cascade.lean`](Papers/arxiv_2203_10293/Cascade.lean) | Local cascade construction (`exists_local_cascade_step`), $t$-cascades and cascades (`IsTCascade`, `IsCascade`, `exists_cascade_of_seq`), sharp geometric gap bounds (`gapRadius_cascade_sharp_bound`, `gapRadius_cascade_bound`, `two_mul_gapRadius_cascade_lt`, `exists_counterexample_leftbord_two`), downward closure (`inter_cascade_succ_subset`), full cascades and extrusion (`IsFullCascade`, `mem_fullCascade_last_iff`, `exists_fullCascade_inter_set_eq`, `exists_fullCascade_inter_eq`), and coordinate-shift lemmas (`relArrowPQ_shift_local`, `relEquivQ_shift`). | Section 1, lines 286–508 (Facts 5–7, 9–12; Definitions 3–4) |
| [`CombinatorialTheorem.lean`](Papers/arxiv_2203_10293/CombinatorialTheorem.lean) | Sparsity equivalence on `IQ` (`partEquiv_iff_forall_finsetNth_eq`), residue-class sparsity (`residueBlock`, `setSparsity_residueBlock`), explicit and quantified canonical decomposition theorems (`canonicalPartition_decomp_explicit`, `canonicalPartition_decomp`), finite-union decomposition (`exists_finite_partition_canonical`), Erdős–Rado Canonical Ramsey Theorem (`canonicalRamseyTheorem`), deduction of infinite Ramsey (`ramseyTheorem_of_canonicalRamseyTheorem`), and `[ℕ]^2` witnesses. | Section 1, lines 96–172 & 509–542 (Lemma 1, Theorem 2, Theorem 1, `CRT(n)`, `RT(n)`) |
| [`UltrafilterExt.lean`](Papers/arxiv_2203_10293/UltrafilterExt.lean) | Ramsey, selective, and Rudin–Keisler minimal ultrafilters (`IsRamsey`, `IsRKMinimal`, `isRamsey_iff_isSelective`, `isRamsey_iff_isRKMinimal`), recursive $n$-ary ultrafilter extensions (`ultraExt`, `map_ultraExt`), pairing-based iterated powers (`tupleEncode`, `ultraPow`, `rudinKeislerLt_ultraPow`), and diagonal congruence (`ultraExt_eq_of_eventually_eq`). | Section 2, lines 582–622 & 656–698 (Proposition 1) |
| [`RamseyUltrafilters.lean`](Papers/arxiv_2203_10293/RamseyUltrafilters.lean) | Selectively upward injective and upward constant maps (`IsSelectivelyUpwardInjWrt`, `IsSelectivelyUpwardInj`, `IsUpwardConst`), partition bridge (`funPartition`), four-way characterization of Ramsey ultrafilters (`ramsey_tfae`), fixed extension characterization $\widetilde{f}(u, \ldots, u) = u$ (`ultraExt_eq_self_iff_exists_proj`, `ultraExt_add_ne_self`, `ultraExt_mul_ne_self`), CH witness (`exists_isRamsey_of_continuumHypothesis`), and non-Ramsey witnesses. | Section 2, lines 584 & 623–743 (Definition 5, Theorem 3, Remark & Proposition 2, lines 725–743) |

## Building

```bash
lake build
```
