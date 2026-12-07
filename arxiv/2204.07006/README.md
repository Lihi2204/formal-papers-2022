# Independent Sequences and Freeness Criteria (`arXiv:2204.07006`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sylvain Brochard, *Independent sequences and freeness
criteria*, `arXiv:2204.07006v1` (2022; published in *Journal of Algebra*, 2023, DOI
`10.1016/j.jalgebra.2023.04.001`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The items below record formalization discrepancies identified when translating the compiled TeX
source (`balanced.tex`, `arXiv:2204.07006v1`, CC BY 4.0) into
Lean 4, together with compiling counterexamples and amended statements proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 2.8(2): Missing Finite-Generation (or Nilpotency / Separatedness) Hypothesis

- **Source location**: `balanced.tex:247–266` (Proposition 2.8(2), `arXiv:2204.07006v1`).
- **Note**: Proposition 2.8 assumes only that $(A, \mathfrak{m}_A)$ is a Noetherian local
  ring, $M$ is an $A$-module (not assumed to be finitely generated), $I \subseteq \mathfrak{m}_A$,
  and $M / I M$ is free over $A / I$. The proof of part (2) invokes SGA 1, IV, 5.6, which requires
  $M$ to be finitely generated (or more generally $I$-adically separated / $I$ nilpotent) in order
  to deduce freeness of $M$ over $A$ from freeness of $M / I^{n+1} M$ over $A / I^{n+1}$ for all
  $n \ge 0$. Without an additional hypothesis on $M$ or $I$, the conclusion fails.
- **Formalized counterexample**: `Papers.arxiv_2204_07006.not_free_rat_over_z_loc_two_despite_stronglyIndependent`
  (and the general DVR theorem `not_free_fractionRing_of_isDiscreteValuationRing`) in
  [`FreenessLifting.lean`](Papers/arxiv_2204_07006/FreenessLifting.lean), taking the discrete valuation ring
  $A = \mathbb{Z}_{(2)}$ with maximal ideal $I = \mathfrak{m}_A = (2)$ and non-finitely-generated
  module $M = \mathbb{Q}$. Here $\mathfrak{m}_A \mathbb{Q} = \mathbb{Q}$, so
  $\mathbb{Q} / \mathfrak{m}_A \mathbb{Q} = 0$ is trivially free over $A / \mathfrak{m}_A$, and
  for every $i \ge 1$ the ideal $\mathfrak{m}_A^i = (2^i)$ has $2^i \cdot m = 0 \implies m = 0$ in
  $\mathbb{Q}$, making $\mathfrak{m}_A$ strongly $\mathbb{Q}$-independent, yet $\mathbb{Q}$ is
  not a free $\mathbb{Z}_{(2)}$-module.
- **Amended statements**:
  - `Papers.arxiv_2204_07006.free_of_isStronglyIndependentIdeal` (assuming `[Module.Finite A M]`,
    matching how Proposition 2.8(2) is cited in Theorem 3.7(4));
  - `Papers.arxiv_2204_07006.free_of_isStronglyIndependentIdeal_of_isNilpotent` (assuming
    `IsNilpotent I` for arbitrary $A$-modules $M$).

### 2. Definition 2.3 and Theorem 1.2(1): Non-Minimal Sequences of Length $\mathrm{edim}(A)$

- **Source location**: `balanced.tex:171–174` (Definition 2.3) and
  `balanced.tex:81–88` (Theorem 1.2(1)), `arXiv:2204.07006v1`.
- **Note**: Definition 2.3 defines a sequence $(x_1, \dots, x_n)$ to be strongly
  $M$-independent solely by requiring that the ideal $I = (x_1, \dots, x_n)$ is strongly
  $M$-independent, without requiring the sequence to be a minimal generating system of $I$ (or,
  equivalently, $M$-independent). Under this literal definition, repeating an element of a
  strongly $M$-independent sequence of smaller length produces a sequence of length $\mathrm{edim}(A)$
  whose generated ideal is strongly $M$-independent even when $M$ is not free, so the reverse
  implication in Theorem 1.2(1) does not hold verbatim for non-minimal sequences. Note that the
  ideal-level statement Theorem 3.7(4) (`balanced.tex:728–738`, requiring $\mu_A(I) \ge
  \mathrm{edim}(A)$) is unaffected and holds as stated.
- **Formalized counterexample**:
  `Papers.arxiv_2204_07006.not_free_despite_isStronglyIndependentSeq_of_nonminimal` in
  [`FreenessCriteria.lean`](Papers/arxiv_2204_07006/FreenessCriteria.lean), taking
  $A = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ ($\mathrm{edim}(A) = 2$), the finite non-free
  module $M = A / (X_1)$, and the length-$2$ sequence $u = (X_0, X_0)$ in $\mathfrak{m}_A$. Since
  $X_0$ is $M$-regular, the ideal $(X_0)$ is strongly $M$-independent, so $u$ satisfies the
  literal Definition 2.3 while $M$ is not free over $A$.
- **Amended statements**:
  - `Papers.arxiv_2204_07006.free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq` (requiring the length-$\mathrm{edim}(A)$ sequence in $\mathfrak{m}_A$ to be both
    $M$-independent and strongly $M$-independent);
  - `Papers.arxiv_2204_07006.free_iff_exists_isStronglyIndependentIdeal` (the ideal-level
    characterization via a strongly $M$-independent ideal $I \subseteq \mathfrak{m}_A$ with
    $\mathrm{edim}(A) \le \mu_A(I)$).

### 3. Example 4.15: Literal Base Ring Has $\mathfrak{m}_A^2 = 0$

- **Source location**: `balanced.tex:1082–1085` (Example 4.15, `arXiv:2204.07006v1`).
- **Note**: Example 4.15 sets
  $A = k[x, y, z] / \bigl((x, y, z)^2 + (y, z)^2 + (x z)\bigr)$ and
  $B = k[u, v] / \bigl((u, v)^6 + (v^2, u v)^2\bigr)$, with the $k$-algebra morphism $A \to B$
  sending $(x, y, z) \mapsto (u^2, u v, v^2)$ and $M = B / (u v^2)$. Because $(y, z)^2 + (x z)
  \subseteq (x, y, z)^2$, the defining ideal of $A$ simplifies to $(x, y, z)^2$, giving
  $\mathfrak{m}_A^2 = 0$ and sending $x^2 = 0$ to $u^4 \notin (u, v)^6 + (v^2, u v)^2$ in $B$, so
  no $k$-algebra homomorphism $A \to B$ maps $x \mapsto u^2$.
- **Formalized counterexample**: `Papers.arxiv_2204_07006.literal_example_4_15_maximalIdeal_sq_zero`
  in [`BalancedExamples.lean`](Papers/arxiv_2204_07006/BalancedExamples.lean), proving that `Ex415LitBaseIdeal k` equals
  $(X_0, X_1, X_2)^2$, that $\mathfrak{m}_A^2 = \perp$, and that no ring homomorphism
  $A \to B$ maps $X_0 \mapsto U^2$.
- **Amended counterexample**: `Papers.arxiv_2204_07006.repaired_example_4_15` in
  [`BalancedExamples.lean`](Papers/arxiv_2204_07006/BalancedExamples.lean), taking $A = k[X] / (X^3)$, $B = k[U] / (U^3)$
  with $X \mapsto U^2$, and $M = B / (U^2)$, where $\mathfrak{m}_A^2 \ne 0$,
  $t_A(M) = t_A(B) = 1$, $M / \mathfrak{m}_A M$ is free over $B / \mathfrak{m}_A B$, and $M$ is
  not free over $B$.

### 4. Example 4.10(b): Missing Nonzero Hypothesis ($M = 0$ Has $t_A(0) = 0 < 1$)

- **Source location**: `balanced.tex:940–942` (Example 4.10(b)) and `balanced.tex:778–781` (Definition 4.2), `arXiv:2204.07006v1`.
- **Note**: Example 4.10(b) states that for
  $A = k[x, y, z] / (x, y, z)^2 \to B' = k[u, v] / ((u, v)^4 + (v^3))$, every finite $B'$-module
  $M$ satisfies $t_A(M) \ge 1$ with equality if and only if $M$ is $B'$-free. However,
  Definition 4.2 sets $t_A(0) = 0$ for the zero module $M = 0$, which is finitely generated and
  free over $B'$ while satisfying $t_A(0) = 0 < 1$.
- **Formalized counterexample**:
  `Papers.arxiv_2204_07006.not_one_le_torsionRatio_punit_ex410RingB` in
  [`CompleteIntersectionExamples.lean`](Papers/arxiv_2204_07006/CompleteIntersectionExamples.lean), taking $M = \mathrm{PUnit}$
  over `Ex410RingB k`, which satisfies `Module.Finite (Ex410RingB k) PUnit.{u + 1}` and
  `Module.Free (Ex410RingB k) PUnit.{u + 1}` while `torsionRatio (Ex410Base k) PUnit.{u + 1} = 0`
  and `¬ 1 ≤ torsionRatio (Ex410Base k) PUnit.{u + 1}`.
- **Amended statements**:
  - `Papers.arxiv_2204_07006.one_le_torsionRatio_of_module_ex410RingB`,
  - `Papers.arxiv_2204_07006.torsionRatio_eq_one_iff_free_ex410RingB`, and
  - `Papers.arxiv_2204_07006.example_4_10_b` in
    [`CompleteIntersectionExamples.lean`](Papers/arxiv_2204_07006/CompleteIntersectionExamples.lean), adding `[Nontrivial M]`
    ($M \ne 0$).

## Source & Attribution

- **Title**: *Independent sequences and freeness criteria*
- **Author(s)**: Sylvain Brochard
- **Copyright**: Copyright © 2022 Sylvain Brochard (preprint `arXiv:2204.07006v1`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07006 (`arXiv:2204.07006v1`, submitted 2022-04-14); published in *Journal of Algebra* (2023), DOI: https://doi.org/10.1016/j.jalgebra.2023.04.001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and examples
in the compiled LaTeX source (`balanced.tex`, lines 1–1093; source
metadata in `SOURCE_LICENSE.txt` identifies `arXiv:2204.07006v1`, submitted 2022-04-14,
published 2023-08-01 in *Journal of Algebra*, DOI `10.1016/j.jalgebra.2023.04.001`) are
formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axioms, subject to four guarded hypotheses or repaired
parameters relative to the literal source wording (documented with compiling counterexamples and
sharp amended statements in `## Formalization Notes`). All paper declarations reside strictly
inside `namespace Papers.arxiv_2204_07006` and are stated on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

General, paper-independent commutative-algebra prerequisites missing upstream are formalized under
standard Lean axioms in `PaperLib/`:

- `PaperLib/RingTheory/Artinian/SocleFreeness.lean`: socle-to-maximal-ideal freeness criterion
  over Gorenstein Artin local rings (Brochard–Mézard 2013, Prop. 3.7), Assmus–Tate invariance of
  minimal regular presentations, and the complete intersection embedding-dimension bound
  $\mu_B(I) \le \mathrm{edim}(B)$ (Brochard–Mézard 2013, Prop. 5.4).
- `PaperLib/RingTheory/Gorenstein/WiebeMatrix.lean`: Wiebe's theorem on matrix-transformed
  maximal-ideal quotients, Artinian complete intersections, Gorenstein Artin rings, and socle
  generation by $\det W$ (Wiebe, *Math. Ann.* 179 (1969), Satz 2).

## Statement Clarifications and Repaired Results

- Four compiled statements require guarded hypotheses or repaired parameters relative to the
  literal source wording (with compiling counterexamples and sharp amended theorems documented in
  `## Formalization Notes`):
  1. `Proposition 2.8(2)` omits finite generation (or $I$-adic separatedness / nilpotency) of $M$.
  2. `Definition 2.3` / `Theorem 1.2(1)` omits minimality / $M$-independence of the generating
     sequence in the sequence-form criterion.
  3. `Example 4.15` prints an ideal $I_A = (x, y, z)^2 + (y, z)^2 + (x z) = (x, y, z)^2$ for which
     $\mathfrak{m}_A^2 = 0$.
  4. `Example 4.10(b)` states $t_A(M) \ge 1$ for every finite $B'$-module $M$, whereas $M = 0$ is
     finite and $B'$-free with $t_A(0) = 0$ under Definition 4.2.
- `Proposition 4.1`, `Theorem 4.12(1)`, and `Theorem 1.4` (`free_and_torResidueFinrank_eq_of_isCompleteIntersection`) hold as stated for arbitrary finite modules (including $M = 0$); `Theorem 4.12(2)` and the rational ratio formulation of `Theorem 1.4` (`free_and_torsionRatio_eq_of_isCompleteIntersection`) guard $M \ne 0$ explicitly via `[Nontrivial M]` matching the source.
- The proof sketch in `Example 4.10(b)` is formalized via an explicit finite-dimensional linear
  algebra rank inequality for arbitrary nontrivial finite modules over
  $B' = k[U, V] / ((U, V)^4 + (V^3))$.

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Defs. 2.1–2.3, Prop. 2.4, Rem. 2.9 | [`Defs.lean`](Papers/arxiv_2204_07006/Defs.lean) | `IsIndependentSeq`, `indepSurjection`, `relationSubmodule`, `IsIndependentIdeal`, `IsStronglyIndependentIdeal`, `IsStronglyIndependentSeq`, `isIndependentSeq_algebraMap_comp_iff`, `isStronglyIndependentSeq_algebraMap_comp_iff`, `isIndependentSeq_and_smul_eq_of_quotient_sq`, `isIndependentSeq_append_iff` |
| §2 Regular seqs, Prop. 2.5, Ex. 2.6 | [`RegularSequences.lean`](Papers/arxiv_2204_07006/RegularSequences.lean) | `isIndependentSeq_of_isWeaklyQuasiRegular`, `isStronglyIndependentSeq_of_isRegular`, `isRegular_iff_finite_projectiveDimension_and_isIndependentSeq`, `dvr_quotient_span_sq_example` |
| §2 Props. 2.7–2.8 (incl. Notes #1) | [`FreenessLifting.lean`](Papers/arxiv_2204_07006/FreenessLifting.lean) | `isIndependentIdeal_maximalIdeal_of_free_quotient_sq`, `isStronglyIndependentIdeal_maximalIdeal_of_free`, `free_quotient_sq_of_isIndependentIdeal`, `free_of_isStronglyIndependentIdeal`, `not_free_rat_over_z_loc_two_despite_stronglyIndependent` |
| §3 Prop. 3.1, Cors. 3.2–3.3 | [`KoszulComplex.lean`](Papers/arxiv_2204_07006/KoszulComplex.lean) | `submoduleColon`, `koszulModuleDifferential`, `koszulModuleComplex`, `isIndependentSeq_iff_ker_koszulModuleDifferential_zero_le`, `exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential`, `exists_homotopy_koszulComplex_values_mem_smul` |
| §1 Thm. 1.1, §3 Thm. 3.4, Rem. 3.6 | [`KoszulLinkage.lean`](Papers/arxiv_2204_07006/KoszulLinkage.lean) | `IsIndependentSeq.of_vecMul`, `submoduleColon_smul_eq_sup_det`, `submoduleColon_smul_sup_det_eq_smul`, `fittingIdeal_quotient_comap_zero_eq_span_det`, `det_notMem_span_of_isIndependentSeq`, `koszulLinkage_mulVec`, `not_isStronglyIndependentSeq_pow_three_mod_pow_eight` |
| §1 Thm. 1.2 & Cor. 1.3, §3 Rem. 3.5, Thm. 3.7, Ex. 3.9 (incl. Notes #2) | [`FreenessCriteria.lean`](Papers/arxiv_2204_07006/FreenessCriteria.lean) | `freeness_criterion_of_isIndependentIdeal`, `freeness_criterion_of_isIndependentSeq`, `faithful_module_not_isIndependentSeq_ring_counterexample`, `free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq`, `free_quotient_maximalIdeal_sq_iff_exists_isIndependentSeq`, `not_free_despite_isStronglyIndependentSeq_of_nonminimal`, `deSmit_free_and_spanFinrank_eq`, `cusp_powerSeries_example` |
| §4 Prop. 4.1, Def. 4.2, Rem. 4.3, Props. 4.4–4.6, Lem. 4.7, Ex. 4.9 | [`TorsionRatio.lean`](Papers/arxiv_2204_07006/TorsionRatio.lean) | `free_of_regularLocalRing_of_torResidueFinrank_one_le_zero`, `torsionRatio`, `IsBalancedModule`, `free_iff_torsionRatio_eq_zero`, `torOneResidueEquivQuotientKer`, `torsionRatio_eq_spanFinrank_ker_div`, `torsionRatio_quotient_le`, `torsionRatio_le_quotient_of_maximalIdeal_sq_eq_bot`, `maximalIdeal_smul_eq_span_drop_iff_surjective`, `torsionRatio_eq_iff_bijective`, `torsionRatio_mvPowerSeries_quotient_maximalIdeal_pow` |
| §1 Thm. 1.4, §4 Cor. 4.8, Prop. 4.11, Thm. 4.12, Rem. 4.13, Prop. 4.14 | [`BalancedFreeness.lean`](Papers/arxiv_2204_07006/BalancedFreeness.lean) | `spanFinrank_maximalIdeal_sub_le_torsionRatio_of_isCompleteIntersection`, `isIndependentSeq_drop_of_torsionRatio_le`, `free_and_isCompleteIntersection_of_torsionRatio_le`, `free_and_torsionRatio_eq_of_isCompleteIntersection`, `free_of_iInf_ker_eq_bot_of_torsionRatio_le`, `free_of_maximalIdeal_sq_eq_bot_of_torsionRatio_le` |
| §4 Ex. 4.10 & Ex. 4.15 utilities | [`AugPolyHelpers.lean`](Papers/arxiv_2204_07006/AugPolyHelpers.lean) | `augQuotHom`, `quotientEquivPiOfMonomials`, `isLocalRing_of_augSpan_pow_le`, `spanFinrank_add_finrank_maximalIdeal_smul` |
| §4 Ex. 4.10(a)–(b) (incl. Notes #4) | [`CompleteIntersectionExamples.lean`](Papers/arxiv_2204_07006/CompleteIntersectionExamples.lean) | `Ex410Base`, `Ex410RingA`, `example_4_10_a`, `Ex410RingB`, `one_le_torsionRatio_of_module_ex410RingB`, `torsionRatio_eq_one_iff_free_ex410RingB`, `not_one_le_torsionRatio_punit_ex410RingB`, `example_4_10_b` |
| §4 Ex. 4.15 (incl. Notes #3) | [`BalancedExamples.lean`](Papers/arxiv_2204_07006/BalancedExamples.lean) | `literal_example_4_15_maximalIdeal_sq_zero`, `Ex415Base`, `Ex415Ring`, `Ex415Module`, `repaired_example_4_15` |
