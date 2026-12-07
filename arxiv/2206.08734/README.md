# Formalization of arXiv:2206.08734

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Afonso S. Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *"A remark on Kashin's discrepancy argument and partial coloring in the Komlós conjecture"* (`arXiv:2206.08734v2`).

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Afonso S. Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *"A remark on Kashin's discrepancy argument and partial coloring in the Komlós conjecture"* (`arXiv:2206.08734v2`, submitted `2022-06-17`, updated `2022-08-25`, staged in `main.tex`).

---

### 1. Line 176 (Proof of Theorem 1): Unfloored Nonzero Integer-Point Count in $(2 - \delta) E_\lambda$

- **Source location**: `main.tex`, lines 172–180 (specifically line 176, within the proof of Theorem 1).
- **Source statement**: With $\delta = 0.01$ and $\lambda > 0$ chosen so that $(1 + \lambda^2)^{-n/2} > (1 - \delta)^n$, Vaaler's theorem gives $\mathrm{vol}((2 - \delta) E_\lambda) > 2^n (2 - \delta)^n (1 - \delta)^n$. Line 176 then invokes the multi-point extension of Minkowski's convex body theorem (van der Corput's theorem) to conclude that $(2 - \delta) E_\lambda$ contains at least
  $$2(2 - \delta)^n (1 - \delta)^n$$
  nonzero points with integer coordinates.

#### Note

Van der Corput's convex body theorem states that for any positive integer $k \ge 1$, a compact, convex, origin-symmetric body $K \subseteq \mathbb{R}^n$ of volume strictly greater than $2^n k$ (or at least $2^n k$ when compact) contains at least $2k$ nonzero integer lattice points ($\pm v_1, \dots, \pm v_k \in K \cap (\mathbb{Z}^n \setminus \{0\})$). When the volume threshold $2^n \alpha$ involves a non-integer real factor $\alpha = (2 - \delta)^n (1 - \delta)^n$, the guaranteed nonzero integer-point count is the floored integer even count
$$2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$$
rather than $2 (2 - \delta)^n (1 - \delta)^n$.

For $n = 1$ and $\delta = 1/100$, the claimed quantity equals $2(2 - \delta)(1 - \delta) = 3.9402$. However, $E_\lambda \subseteq [-1, 1]$, so $(2 - \delta) E_\lambda \subseteq [-1.99, 1.99]$, which can contain at most the two nonzero integers $\pm 1$. At $m = 1$, $n = 1$, and $x_1 = 0 \in \mathbb{R}^1$, every assumption of Theorem 1 and the proof's choices $\delta = 1/100$ and $\lambda = 1/10$ hold (including $(1 + \lambda^2)^{-1/2} > 1 - \delta$ and $\mathrm{vol}((2 - \delta) E_\lambda) = 3.98 > 3.9402$), yet $(2 - \delta) E_\lambda \cap (\mathbb{Z} \setminus \{0\}) = \{-1, 1\}$ has cardinality $2 < 3.9402$.

A similar overshoot occurs for general convex symmetric bodies without the cube containment $E_\lambda \subseteq [-1, 1]^n$: in $\mathbb{R}^2$, the compact convex origin-symmetric rectangle $K = [-0.99, 0.99] \times [-3.94, 3.94]$ satisfies $\mathrm{vol}(K) = 15.6024 > 2^2 (2 - \delta)^2 (1 - \delta)^2 \approx 15.52517604$, yet $K \cap (\mathbb{Z}^2 \setminus \{0\}) = \{(0, \pm 1), (0, \pm 2), (0, \pm 3)\}$ has cardinality $6 < 7.76258802 = 2 (2 - \delta)^2 (1 - \delta)^2$, matching $2 \lfloor (2 - \delta)^2 (1 - \delta)^2 \rfloor = 6$.

#### Machine-Checked Counterexamples (`Papers/arxiv_2206_08734/Errata.lean`)

- `Papers.arxiv_2206_08734.kashin_erratum_nonzero_int_count_counterexample`: verifies at $n = 1$, $m = 1$, $x_1 = 0$, $\delta = 1/100$, and $\lambda = 1/10$ that all theorem and proof hypotheses hold (including convexity, origin symmetry, compactness, $(1 - \delta) < (1 + \lambda^2)^{-1/2}$, and $2^1 (2 - \delta)^1 (1 - \delta)^1 < \mathrm{vol}((2 - \delta) E_\lambda)$), while the nonzero integer-point set in $(2 - \delta) E_\lambda$ equals $\{[-1], [1]\}$ of cardinality $2 < 2(2 - \delta)(1 - \delta) = 3.9402$.
- `Papers.arxiv_2206_08734.vanDerCorput_real_factor_rect_counterexample`: verifies on $K = [-99/100, 99/100] \times [-394/100, 394/100] \subseteq \mathbb{R}^2$ that $K$ is compact, convex, and origin-symmetric with $2^2 (2 - \delta)^2 (1 - \delta)^2 < \mathrm{vol}(K)$, while $K \cap (\mathbb{Z}^2 \setminus \{0\})$ has cardinality $6 < 2(2 - \delta)^2 (1 - \delta)^2$ and equals $2 \lfloor (2 - \delta)^2 (1 - \delta)^2 \rfloor$.

#### Amended Statement (`Papers/arxiv_2206_08734/KashinPartial.lean` and `Errata.lean`)

Replacing $2(2 - \delta)^n (1 - \delta)^n$ by $2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ yields a valid lower bound for all $m, n \ge 1$ (attaining exact equality $2 = 2$ at $n = 1$), and still strictly exceeds $(12 e)^{n/6}$ for all $n \ge 1$, preserving Theorem 1 and its proof intact:

- `Papers.arxiv_2206_08734.two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet` (`KashinPartial.lean`): proves that for all $m, n \ge 1$ and $\sum_{i=1}^m \|x_i\|_2^2 \le m$, the nonzero integer points in $(2 - \delta) E_\lambda$ form a finite set of cardinality at least $2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$.
- `Papers.arxiv_2206_08734.twelve_mul_exp_rpow_lt_two_mul_floor` (`KashinPartial.lean`): proves $(12 e)^{n/6} < 2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ for all $n \ge 1$.
- `Papers.arxiv_2206_08734.kashin_erratum_repaired_step` (`Errata.lean`): packages the repaired count bound, the strict comparison against $(12 e)^{n/6}$ for all $n \ge 1$, and exact equality $2 = 2$ at $n = 1$.

## Source & Attribution

- **Title**: *A remark on Kashin's discrepancy argument and partial coloring in the Komlós conjecture*
- **Authors**: Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2206.08734](https://arxiv.org/abs/2206.08734) (`arXiv:2206.08734v2`, submitted `2022-06-17`, updated `2022-08-25`; staged in `main.tex`, which contains the post-release footnote acknowledging Y. Lonke's 1998 PhD dissertation)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The underlying preprint and adapted formalization are provided without warranties, as described in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2206_08734.lean` and `Papers/arxiv_2206_08734/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint: mathematical definitions, theorem statements, proofs, counterexamples, and non-vacuity witnesses were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all formalizable mathematical results in `main.tex`, proved without `sorry` under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) and zero external axiom extensions:

1. **Vaaler's cube-slicing inequality** (`Vaaler.lean`, built on `PaperLib.NumberTheory.GeometryOfNumbers.Vaaler`): for any real $d \times n$ matrix $A$ of full column rank $n$, $(\det(A^\top A))^{-1/2} \le \mathrm{vol}(\{x \in \mathbb{R}^n : Ax \in [-1/2, 1/2]^d\})$, proved via subspace cube slicing and Gram-determinant Haar volume transport.
2. **Kashin's partial coloring theorem** (`KashinPartial.lean`): for all $n \ge 1$, $m \in \mathbb{N}$, and $x_1, \dots, x_m \in \mathbb{R}^n$ with $\sum_{i=1}^m \|x_i\|_2^2 \le m$, there exists $\varepsilon \in \{-1, 0, 1\}^n$ with $\|\varepsilon\|_1 \ge n/6$ and $\max_i |\langle \varepsilon, x_i \rangle| \le \frac{199}{10} \sqrt{m/n}$, proved via Vaaler's theorem on an $(m+n) \times n$ block matrix, Van der Corput's convex body theorem (`PaperLib.NumberTheory.GeometryOfNumbers.VanDerCorput`), and binomial counting of small-$\ell_1$ partial sign vectors.
3. **Kashin's full coloring argument** (`FullColoring.lean`): iterating partial coloring on uncolored coordinates for $\lceil \log\log n / \log(6/5) \rceil$ stages and completing the remaining at most $n / \log n$ coordinates with a product Rademacher tail and union bound yields a full sign vector $\varepsilon \in \{-1, 1\}^n$ with $\max_i |\langle \varepsilon, x_i \rangle| \le c_{\mathrm{full}} \sqrt{n} \log \log n$ for all $n \ge 3$ and $\|x_i\|_\infty \le 1$.
4. **Komlós partial coloring and iterated bounds** (`KomlosPartial.lean`): transposing and rescaling vectors $u_1, \dots, u_n \in \mathbb{R}^m$ with $\|u_i\|_2 \le 1$ yields a partial sign vector $\varepsilon \in \{-1, 0, 1\}^n$ with $\|\varepsilon\|_1 \ge n/6$ and $\|\sum_{i=1}^n \varepsilon_i u_i\|_\infty \le 199/10$, iterating to partial colorings with at most $n/\log n$ zeros and discrepancy $O(\log\log n)$ (for $n \ge 3$) and full colorings with discrepancy $O(\log n)$ (for $n \ge 2$). Also connects these unconditional bounds to the canonical open-conjecture predicate `Discrepancy.KomlosConjecture` (`PaperLib.Combinatorics.Discrepancy.KomlosConjecture`), taken explicitly as a `Prop` hypothesis where assumed.
5. **Proof-step formalization note** (`Errata.lean`, `## Formalization Notes`): documents, refutes via machine-checked counterexamples at $n = 1$ and in $\mathbb{R}^2$, and repairs the line-176 nonzero integer-point count bound from $2(2-\delta)^n (1-\delta)^n$ to $2\lfloor (2-\delta)^n (1-\delta)^n \rfloor$.

Routine positivity and logarithmic domain conditions—specifically $1 \le n$ for $\sqrt{m/n}$, $3 \le n$ for $\log \log n > 0$, and $2 \le n$ for $\log n > 0$—are stated explicitly in the formal signatures.

## Modules

- [`Papers.arxiv_2206_08734`](Papers/arxiv_2206_08734/): root umbrella module re-exporting all submodules below.
- [`Papers.arxiv_2206_08734.Vaaler`](Papers/arxiv_2206_08734/Vaaler.lean): Vaaler's matrix cube-slicing inequality and tall non-orthogonal witness.
- [`Papers.arxiv_2206_08734.KashinPartial`](Papers/arxiv_2206_08734/KashinPartial.lean): Kashin's partial coloring theorem, explicit level set $E_\lambda$, block matrix $A$, Van der Corput lattice count, binomial comparison, and $6 \times 6$ witness.
- [`Papers.arxiv_2206_08734.FullColoring`](Papers/arxiv_2206_08734/FullColoring.lean): iterated $\ell_\infty$ partial colorings, Rademacher Hoeffding completion, full coloring theorem, and $3 \times 3$ witness.
- [`Papers.arxiv_2206_08734.KomlosPartial`](Papers/arxiv_2206_08734/KomlosPartial.lean): Komlós partial coloring, iterated $O(\log\log n)$ and $O(\log n)$ bounds, `Discrepancy.KomlosConjecture` equivalence/comparison, and $6 \times 6$ witness.
- [`Papers.arxiv_2206_08734.Errata`](Papers/arxiv_2206_08734/Errata.lean): counterexamples to the unfloored line-176 integer-point bound and verification of the repaired floor-adjusted step.

Reusable mathematical prerequisites contributed alongside this formalization live in [`PaperLib.NumberTheory.GeometryOfNumbers.Vaaler`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/GeometryOfNumbers/Vaaler.lean) and [`PaperLib.Combinatorics.Discrepancy.KomlosConjecture`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Discrepancy/KomlosConjecture.lean).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| Theorem 1 (L87–93) | Kashin's partial coloring theorem ($\sum \|x_i\|_2^2 \le m$, $c = 199/10$) | `Papers.arxiv_2206_08734.kashin_partial_coloring_explicit`, `Papers.arxiv_2206_08734.kashin_partial_coloring` |
| Corollary 1 (L96–122) | Kashin's $O(\sqrt{n} \log \log n)$ full coloring for $\|x_i\|_\infty \le 1$ | `Papers.arxiv_2206_08734.exists_partial_coloring_step_linfty`, `Papers.arxiv_2206_08734.exists_iterated_partial_coloring_linfty`, `Papers.arxiv_2206_08734.exists_signVector_linfty_hoeffding`, `Papers.arxiv_2206_08734.kashin_full_coloring_explicit`, `Papers.arxiv_2206_08734.kashin_full_coloring` |
| Corollary 2 (L126–140) | Komlós partial coloring ($\|u_i\|_2 \le 1$, $K = 199/10$) | `Papers.arxiv_2206_08734.komlos_partial_coloring_explicit`, `Papers.arxiv_2206_08734.komlos_partial_coloring` |
| Komlós conjecture discussion (L141) | Full-coloring formulation of Komlós conjecture & improvement over $O(\log n)$ | `Discrepancy.KomlosConjecture`, `Papers.arxiv_2206_08734.komlosConjecture_iff_full_coloring`, `Papers.arxiv_2206_08734.komlosConjecture_strengthens_full_log_bound` |
| Remark 1 (L144–146) | Iterated Komlós partial ($O(\log\log n)$) and full ($O(\log n)$) colorings | `Papers.arxiv_2206_08734.komlos_partial_coloring_iterated`, `Papers.arxiv_2206_08734.komlos_partial_coloring_log_log`, `Papers.arxiv_2206_08734.komlos_full_coloring_log`, `Papers.arxiv_2206_08734.exists_komlos_full_coloring_log`, `Papers.arxiv_2206_08734.komlos_hasDiscrepancyAtMost_log` |
| Theorem 2 (L151–157) | Vaaler's matrix cube-slicing inequality | `Matrix.inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube_of_rank_eq`, `Papers.arxiv_2206_08734.vaaler_theorem`, `Papers.arxiv_2206_08734.vaaler_volume_theorem` |
| Proof of Theorem 1 (L160–174) | Level set $E_\lambda$, block matrix $A$, Gram determinant bound, dilated volume bound | `Papers.arxiv_2206_08734.kashinLevelSet`, `Papers.arxiv_2206_08734.kashinMatrix`, `Papers.arxiv_2206_08734.kashinMatrix_rank`, `Papers.arxiv_2206_08734.det_transpose_mul_kashinMatrix_le`, `Papers.arxiv_2206_08734.two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet` |
| Proof of Theorem 1 (L176–180) | Van der Corput nonzero lattice-point count & small-$\ell_1$ comparison (with L176 floor repair) | `Papers.arxiv_2206_08734.two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet`, `Papers.arxiv_2206_08734.smallL1PartialSignVecs`, `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_eq`, `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_le_twelve_exp`, `Papers.arxiv_2206_08734.twelve_mul_exp_rpow_lt_two_mul_floor`, `Papers.arxiv_2206_08734.kashin_erratum_nonzero_int_count_counterexample`, `Papers.arxiv_2206_08734.kashin_erratum_repaired_step` |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Discrepancy.KomlosConjecture` (`PaperLib.Combinatorics.Discrepancy.KomlosConjecture`), taken explicitly as a `Prop` hypothesis in `Papers.arxiv_2206_08734.komlosConjecture_strengthens_full_log_bound` (and characterized in `Papers.arxiv_2206_08734.komlosConjecture_iff_full_coloring`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2206_08734
```
