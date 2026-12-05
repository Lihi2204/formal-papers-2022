module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Liu and Jingzhou Na,
   "A Generalized Hamming Distance of Sequence Patterns", arXiv:2204.01808 (v1),
   https://arxiv.org/abs/2204.01808. Original paper copyright (c) 2022 Pengyu Liu and
   Jingzhou Na, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2204_01808.CrossSections

/-!
# Exact Generalized Hamming Distance via Maximal Connected Subsets and Assignment

Formalizes Section 3.4 (lines 467–499) of Pengyu Liu and Jingzhou Na, *"A Generalized Hamming
Distance of Sequence Patterns"*, `arXiv:2204.01808v1`: maximal pairwise-connected cross-section
index subsets $\mathcal{X}_i(Q)$, the repaired distance formula via $v(\mathcal{X}_i(Q))$,
counterexamples showing the necessity of repairing the literal wording of the maximal-connected
definition, the pair-count matrix $A_Q$ and permutation matrix $P_\Phi$, the pairwise trace formula,
the linear assignment reduction for $k = 2$, and the $k$-dimensional assignment reduction for
$k \ge 1$.

## Main declarations

- `Papers.arxiv_2204_01808.IsPairwiseConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.IsMaxConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.isMaxConnectedIdxSubset_iff_maximal`,
  `Papers.arxiv_2204_01808.exists_superset_isMaxConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.maxConnectedSubsetsAt`,
  `Papers.arxiv_2204_01808.maxConnectedSubsetsAt_nonempty`,
  `Papers.arxiv_2204_01808.maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_le_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.max_constCrossSectionCount_eq_sup_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_maxConnectedMaxCard`:
  pairwise-connected and maximal pairwise-connected cross-section index subsets, extension to
  maximal subsets, and the repaired exact distance formula.
- `Papers.arxiv_2204_01808.IsLitDomConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.litDomConnectedSubsetsAt`,
  `Papers.arxiv_2204_01808.litDomMaxCard`, `Papers.arxiv_2204_01808.errataSmallCounterexQ`,
  `Papers.arxiv_2204_01808.errataSmallCounterexQ_litDom_empty`,
  `Papers.arxiv_2204_01808.errataSmallCounterexQ_dist_ne_litDom`,
  `Papers.arxiv_2204_01808.errataCounterexQ`,
  `Papers.arxiv_2204_01808.errataCounterexQ_rows_injective`,
  `Papers.arxiv_2204_01808.errataCounterexQ_patterns_injective`,
  `Papers.arxiv_2204_01808.errataCounterexQ_litDom_nonempty`,
  `Papers.arxiv_2204_01808.errataCounterexQ_litDom_sup`,
  `Papers.arxiv_2204_01808.errataCounterexQ_dist`,
  `Papers.arxiv_2204_01808.errataCounterexQ_dist_ne_litDom`:
  the literal dominating-clique reading from `arXiv:2204.01808v1`, a 2-sequence length-2
  counterexample with empty $\mathcal{X}_i$, and a 5-sequence length-8 level-7 counterexample with
  distinct cross sections, distinct patterns, and nonempty $\mathcal{X}_i$ for all indices.
- `Papers.arxiv_2204_01808.pairCountMatrix`,
  `Papers.arxiv_2204_01808.trace_pairCountMatrix_eq_constCrossSectionCount`,
  `Papers.arxiv_2204_01808.sum_pairCountMatrix_eq_length`,
  `Papers.arxiv_2204_01808.permPairMatrix`,
  `Papers.arxiv_2204_01808.permPairMatrix_eq_permMatrix`,
  `Papers.arxiv_2204_01808.trace_permPairMatrix_mul_pairCountMatrix`,
  `Papers.arxiv_2204_01808.trace_transpose_mul_pairCountMatrix_mul`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_trace_permPairMatrix`:
  pair-count matrix $A_Q$, permutation matrix $P_\Phi$, and the exact trace formula for $k = 2$.
- `Papers.arxiv_2204_01808.isPermutationMatrix_permPairMatrix`,
  `Papers.arxiv_2204_01808.isPermutationMatrix_iff_zero_one_row_col_sums`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_linearAssignment`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_permMatrix_trace`:
  characterization of 0-1 permutation matrices (`Matrix.IsPermutationMatrix`) and equivalence with
  the linear assignment problem.
- `Papers.arxiv_2204_01808.crossSectionCountTensor`,
  `Papers.arxiv_2204_01808.sum_crossSectionCountTensor_eq_length`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_eq_sum_tensor`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment`,
  `Papers.arxiv_2204_01808.sum_tensor_prod_permMatrix_eq_constCrossSectionCount`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment_tensor`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment_permMatrix`:
  cross-section count tensor and reduction to the axial $k$-dimensional assignment problem for
  $1 \le k$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.01808v1`):

- Section 3.4, maximal connected subsets, Lemma , and Formula `\eqref{eqxiq}`
  (lines 469–481): `Papers.arxiv_2204_01808.IsPairwiseConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.IsMaxConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.isMaxConnectedIdxSubset_iff_maximal`,
  `Papers.arxiv_2204_01808.exists_superset_isMaxConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.maxConnectedSubsetsAt`,
  `Papers.arxiv_2204_01808.maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_le_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.max_constCrossSectionCount_eq_sup_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_maxConnectedMaxCard`.
- Section 3.4, literal definition (line 470) and Lemma  discrepancy:
  `Papers.arxiv_2204_01808.IsLitDomConnectedIdxSubset`,
  `Papers.arxiv_2204_01808.litDomConnectedSubsetsAt`,
  `Papers.arxiv_2204_01808.litDomMaxCard`, `Papers.arxiv_2204_01808.errataSmallCounterexQ`,
  `Papers.arxiv_2204_01808.errataSmallCounterexQ_litDom_empty`,
  `Papers.arxiv_2204_01808.errataSmallCounterexQ_dist_ne_litDom`,
  `Papers.arxiv_2204_01808.errataCounterexQ`,
  `Papers.arxiv_2204_01808.errataCounterexQ_rows_injective`,
  `Papers.arxiv_2204_01808.errataCounterexQ_patterns_injective`,
  `Papers.arxiv_2204_01808.errataCounterexQ_litDom_nonempty`,
  `Papers.arxiv_2204_01808.errataCounterexQ_litDom_sup`,
  `Papers.arxiv_2204_01808.errataCounterexQ_dist`,
  `Papers.arxiv_2204_01808.errataCounterexQ_dist_ne_litDom`.
- Section 3.4, matrix formulation and Formula `\eqref{diffm}` (lines 484–494):
  `Papers.arxiv_2204_01808.pairCountMatrix`, `Papers.arxiv_2204_01808.permPairMatrix`,
  `Papers.arxiv_2204_01808.trace_permPairMatrix_mul_pairCountMatrix`,
  `Papers.arxiv_2204_01808.trace_transpose_mul_pairCountMatrix_mul`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_trace_permPairMatrix`.
- Section 3.4, linear assignment equivalence (line 497):
  `Papers.arxiv_2204_01808.isPermutationMatrix_permPairMatrix`,
  `Papers.arxiv_2204_01808.isPermutationMatrix_iff_zero_one_row_col_sums`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_linearAssignment`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_sub_max_permMatrix_trace`.
- Section 3.4, $k$-dimensional assignment equivalence (line 498):
  `Papers.arxiv_2204_01808.crossSectionCountTensor`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_eq_sum_tensor`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment_tensor`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_eq_sub_max_kdimAssignment_permMatrix`.

## Formalization Notes

In `arXiv:2204.01808v1` (`main.tex` line 470), the prose defines a subset $X(Q) \subset C(Q)$ to
be maximally connected if its cross sections are pairwise connected and *"any cross section in
$C(Q) - X(Q)$ is connected to some cross section in $X(Q)$"* (a clique dominating set), omitting
the negation (*"not connected to some cross section in $X(Q)$"*). Because cross-section
connectedness is non-transitive, a clique dominating set can fail to exist
(`errataSmallCounterexQ`), or all $\mathcal{X}_i(Q)$ can be nonempty while omitting the largest
pairwise-connected clique (`errataCounterexQ`, giving $3 \ne 4$). Replacing *"is connected"* by
*"is not connected"* recovers maximality under `⊆` (`isMaxConnectedIdxSubset_iff_maximal`) and
makes Lemma  and Formula `\eqref{eqxiq}` hold unconditionally. Additionally, the
$k$-dimensional assignment sum over $x \in \mathrm{Fin}\,\ell$ requires $1 \le k$ so constant cross
sections correspond uniquely to target values $x$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01808

open scoped Finset Matrix Papers.arxiv_2204_01808

/-! ### Repaired maximal pairwise-connected index subsets -/

/-- A finset `S` of cross-section positions of `Q` is pairwise connected if every two distinct
indices in `S` have connected cross sections. -/
def IsPairwiseConnectedIdxSubset {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) : Prop :=
  (S : Set (Fin n)).Pairwise fun i₁ i₂ ↦
    CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂)

/-- Unfolding characterization of `IsPairwiseConnectedIdxSubset`. -/
theorem isPairwiseConnectedIdxSubset_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsPairwiseConnectedIdxSubset Q S ↔
      (S : Set (Fin n)).Pairwise fun i₁ i₂ ↦
        CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂) :=
  Iff.rfl

/-- Elementwise characterization of `IsPairwiseConnectedIdxSubset`. -/
@[simp, grind =]
theorem isPairwiseConnectedIdxSubset_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsPairwiseConnectedIdxSubset Q S ↔
      ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ →
        CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂) := by
  rw [isPairwiseConnectedIdxSubset_def]
  simp only [Set.Pairwise, Finset.mem_coe]

/-- Decidability of `IsPairwiseConnectedIdxSubset`. -/
instance instDecidablePredIsPairwiseConnectedIdxSubset {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) : DecidablePred (IsPairwiseConnectedIdxSubset Q) :=
  fun S ↦ decidable_of_iff
    (∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ →
      CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂))
    (isPairwiseConnectedIdxSubset_iff Q S).symm

/-- Any singleton index subset is pairwise connected. -/
theorem isPairwiseConnectedIdxSubset_singleton {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (i : Fin n) :
    IsPairwiseConnectedIdxSubset Q {i} := by
  rw [isPairwiseConnectedIdxSubset_iff]
  intro i₁ hi₁ i₂ hi₂ hne
  rw [Finset.mem_singleton] at hi₁ hi₂
  exact absurd (hi₁.trans hi₂.symm) hne

/-- The constant cross-section indices of `Φ • Q` are pairwise connected in `Q`. -/
theorem isPairwiseConnectedIdxSubset_constCrossSectionFinset {k n ℓ : ℕ}
    (Φ : Fin k → Equiv.Perm (Fin ℓ)) (Q : Fin k → Fin n → Fin ℓ) :
    IsPairwiseConnectedIdxSubset Q (constCrossSectionFinset (Φ • Q)) := by
  rw [isPairwiseConnectedIdxSubset_iff]
  intro i₁ hi₁ i₂ hi₂ _
  rw [mem_constCrossSectionFinset] at hi₁ hi₂
  exact crossSectionConnected_of_isConstSeq_smul hi₁ hi₂

/-- A finset `S` of cross-section positions of `Q` is maximally connected (repaired definition) if
it is pairwise connected and every index `j ∉ S` fails to be connected to some index `i ∈ S`. -/
def IsMaxConnectedIdxSubset {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) : Prop :=
  IsPairwiseConnectedIdxSubset Q S ∧
    ∀ j : Fin n, j ∉ S → ∃ i ∈ S, ¬ CrossSectionConnected (crossSection Q j) (crossSection Q i)

/-- Unfolding characterization of `IsMaxConnectedIdxSubset`. -/
theorem isMaxConnectedIdxSubset_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsMaxConnectedIdxSubset Q S ↔
      IsPairwiseConnectedIdxSubset Q S ∧
        ∀ j : Fin n, j ∉ S →
          ∃ i ∈ S, ¬ CrossSectionConnected (crossSection Q j) (crossSection Q i) :=
  Iff.rfl

/-- Simplification characterization of `IsMaxConnectedIdxSubset`. -/
@[simp, grind =]
theorem isMaxConnectedIdxSubset_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsMaxConnectedIdxSubset Q S ↔
      IsPairwiseConnectedIdxSubset Q S ∧
        ∀ j : Fin n, j ∉ S →
          ∃ i ∈ S, ¬ CrossSectionConnected (crossSection Q j) (crossSection Q i) :=
  Iff.rfl

/-- Decidability of `IsMaxConnectedIdxSubset`. -/
instance instDecidablePredIsMaxConnectedIdxSubset {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) : DecidablePred (IsMaxConnectedIdxSubset Q) :=
  fun S ↦ decidable_of_iff
    (IsPairwiseConnectedIdxSubset Q S ∧
      ∀ j : Fin n, j ∉ S →
        ∃ i ∈ S, ¬ CrossSectionConnected (crossSection Q j) (crossSection Q i))
    (isMaxConnectedIdxSubset_iff Q S).symm

private lemma exists_not_connected_of_not_insert_pairwise {k n ℓ : ℕ}
    {Q : Fin k → Fin n → Fin ℓ} {S : Finset (Fin n)} {j : Fin n}
    (hS : IsPairwiseConnectedIdxSubset Q S)
    (hnot : ¬ IsPairwiseConnectedIdxSubset Q (insert j S)) :
    ∃ i ∈ S, ¬ CrossSectionConnected (crossSection Q j) (crossSection Q i) := by
  rw [isPairwiseConnectedIdxSubset_iff] at hS hnot
  classical
  by_contra hnone
  apply hnot
  intro i₁ hi₁ i₂ hi₂ hne
  rcases Finset.mem_insert.1 hi₁ with rfl | hi₁S <;>
    rcases Finset.mem_insert.1 hi₂ with rfl | hi₂S
  · exact absurd rfl hne
  · by_contra hnc
    exact hnone ⟨i₂, hi₂S, hnc⟩
  · by_contra hnc
    exact hnone ⟨i₁, hi₁S, fun h ↦ hnc (crossSectionConnected_symm h)⟩
  · exact hS i₁ hi₁S i₂ hi₂S hne

/-- `IsMaxConnectedIdxSubset Q S` holds if and only if `S` is maximal under inclusion among
pairwise-connected index subsets of `Q`. -/
theorem isMaxConnectedIdxSubset_iff_maximal {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsMaxConnectedIdxSubset Q S ↔ Maximal (IsPairwiseConnectedIdxSubset Q) S := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hST j hjT ↦ ?_⟩
    by_contra hjS
    obtain ⟨i, hiS, hnc⟩ := hmax j hjS
    have hiT : i ∈ T := hST hiS
    have hne : j ≠ i := fun heq ↦ hjS (heq ▸ hiS)
    exact hnc ((isPairwiseConnectedIdxSubset_iff Q T).1 hT j hjT i hiT hne)
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun j hjS ↦ ?_⟩
    refine exists_not_connected_of_not_insert_pairwise hS fun hins ↦ ?_
    exact hjS ((hmax hins (Finset.subset_insert j S)) (Finset.mem_insert_self j S))

/-- Every pairwise-connected index subset `S` of `Q` extends to a maximal pairwise-connected
index subset `S'` with `S ⊆ S'`. -/
theorem exists_superset_isMaxConnectedIdxSubset {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    {S : Finset (Fin n)} (hS : IsPairwiseConnectedIdxSubset Q S) :
    ∃ S' : Finset (Fin n), S ⊆ S' ∧ IsMaxConnectedIdxSubset Q S' := by
  let C : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T ↦ S ⊆ T ∧ IsPairwiseConnectedIdxSubset Q T
  have hC : C.Nonempty := ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, Finset.Subset.rfl, hS⟩⟩
  obtain ⟨S', hS'mem, hS'max⟩ := Finset.exists_max_image C Finset.card hC
  obtain ⟨-, hSS', hS'pair⟩ := Finset.mem_filter.1 hS'mem
  refine ⟨S', hSS', hS'pair, fun j hj ↦ ?_⟩
  refine exists_not_connected_of_not_insert_pairwise hS'pair fun hins ↦ ?_
  have hinsC : insert j S' ∈ C :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hSS'.trans (Finset.subset_insert j S'), hins⟩
  have hcard := hS'max (insert j S') hinsC
  rw [Finset.card_insert_of_notMem hj] at hcard
  omega

/-- The finset $\mathcal{X}_i(Q)$ of maximal pairwise-connected index subsets containing `i`. -/
def maxConnectedSubsetsAt {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ i ∈ S ∧ IsMaxConnectedIdxSubset Q S

/-- Unfolding characterization of `maxConnectedSubsetsAt`. -/
theorem maxConnectedSubsetsAt_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    maxConnectedSubsetsAt Q i = Finset.univ.filter fun S ↦ i ∈ S ∧ IsMaxConnectedIdxSubset Q S :=
  rfl

/-- Membership characterization for `maxConnectedSubsetsAt`. -/
@[simp, grind =]
theorem mem_maxConnectedSubsetsAt {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n)
    (S : Finset (Fin n)) :
    S ∈ maxConnectedSubsetsAt Q i ↔ i ∈ S ∧ IsMaxConnectedIdxSubset Q S := by
  simp [maxConnectedSubsetsAt_def]

/-- For every cross-section index `i`, `maxConnectedSubsetsAt Q i` is nonempty. -/
theorem maxConnectedSubsetsAt_nonempty {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    (maxConnectedSubsetsAt Q i).Nonempty := by
  obtain ⟨S, hsub, hmax⟩ :=
    exists_superset_isMaxConnectedIdxSubset Q (isPairwiseConnectedIdxSubset_singleton Q i)
  exact ⟨S, (mem_maxConnectedSubsetsAt Q i S).2 ⟨hsub (Finset.mem_singleton_self i), hmax⟩⟩

/-- The maximum cardinality $v(\mathcal{X}_i(Q))$ of a maximal pairwise-connected index subset
containing `i`. -/
def maxConnectedMaxCard {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) : ℕ :=
  (maxConnectedSubsetsAt Q i).sup Finset.card

/-- Unfolding characterization of `maxConnectedMaxCard`. -/
theorem maxConnectedMaxCard_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    maxConnectedMaxCard Q i = (maxConnectedSubsetsAt Q i).sup Finset.card :=
  rfl

/-- Whenever `Φ • Q` has at least one constant cross section, `constCrossSectionCount (Φ • Q)`
is bounded above by `maxConnectedMaxCard Q i` for some index `i`. -/
theorem constCrossSectionCount_smul_le_maxConnectedMaxCard {k n ℓ : ℕ}
    (Φ : Fin k → Equiv.Perm (Fin ℓ)) (Q : Fin k → Fin n → Fin ℓ)
    (hne : (constCrossSectionFinset (Φ • Q)).Nonempty) :
    ∃ i : Fin n, constCrossSectionCount (Φ • Q) ≤ maxConnectedMaxCard Q i := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨S', hsub, hmax⟩ := exists_superset_isMaxConnectedIdxSubset Q
    (isPairwiseConnectedIdxSubset_constCrossSectionFinset Φ Q)
  refine ⟨i, ?_⟩
  have hS'mem : S' ∈ maxConnectedSubsetsAt Q i :=
    (mem_maxConnectedSubsetsAt Q i S').2 ⟨hsub hi, hmax⟩
  calc
    constCrossSectionCount (Φ • Q) = (constCrossSectionFinset (Φ • Q)).card :=
      (card_constCrossSectionFinset (Φ • Q)).symm
    _ ≤ S'.card := Finset.card_le_card hsub
    _ ≤ maxConnectedMaxCard Q i := Finset.le_sup (f := Finset.card) hS'mem

/-- The maximum number of constant cross sections achievable over all permutation tuples `Φ`
equals `Finset.univ.sup (maxConnectedMaxCard Q)`. -/
theorem max_constCrossSectionCount_eq_sup_maxConnectedMaxCard {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) :
    (Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦
      constCrossSectionCount (Φ • Q)).max' (Finset.Nonempty.image Finset.univ_nonempty _) =
      Finset.univ.sup (maxConnectedMaxCard Q) := by
  let Smax := Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦
    constCrossSectionCount (Φ • Q)
  have hSmax : Smax.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  apply le_antisymm
  · obtain ⟨Φ, -, hΦ⟩ := Finset.mem_image.1 (Finset.max'_mem Smax hSmax)
    rw [← hΦ]
    rcases (constCrossSectionFinset (Φ • Q)).eq_empty_or_nonempty with hemp | hne
    · have hzero : constCrossSectionCount (Φ • Q) = 0 := by
        rw [← card_constCrossSectionFinset, hemp, Finset.card_empty]
      rw [hzero]
      exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := constCrossSectionCount_smul_le_maxConnectedMaxCard Φ Q hne
      exact hi.trans (Finset.le_sup (f := maxConnectedMaxCard Q) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ ?_
    obtain ⟨S, hSmem, hScard⟩ :=
      Finset.exists_mem_eq_sup (maxConnectedSubsetsAt Q i) (maxConnectedSubsetsAt_nonempty Q i)
        Finset.card
    obtain ⟨-, hSmaxIdx⟩ := (mem_maxConnectedSubsetsAt Q i S).1 hSmem
    obtain ⟨Φ, hΦ⟩ := exists_permTuple_smul_le_constCrossSectionCount_of_pairwise Q S
      ((isPairwiseConnectedIdxSubset_def Q S).1 ((isMaxConnectedIdxSubset_def Q S).1 hSmaxIdx).1)
    have hle : constCrossSectionCount (Φ • Q) ≤ Smax.max' hSmax :=
      Finset.le_max' Smax _ (Finset.mem_image_of_mem _ (Finset.mem_univ Φ))
    rw [maxConnectedMaxCard_def, hScard]
    exact hΦ.trans hle

/-- Repaired exact distance formula: the generalized Hamming distance of the pattern tuple
generated by `Q` equals `n - Finset.univ.sup (maxConnectedMaxCard Q)`. -/
theorem seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - Finset.univ.sup (maxConnectedMaxCard Q) := by
  rw [seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount,
    max_constCrossSectionCount_eq_sup_maxConnectedMaxCard]

/-- Repaired exact distance formula for `1 ≤ n`: the generalized Hamming distance equals `n` minus
the maximum of `maxConnectedMaxCard Q i` over `i : Fin n`. -/
theorem seqPatternTupleDist_eq_sub_max_maxConnectedMaxCard {k n ℓ : ℕ} (hn : 1 ≤ n)
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - ((Finset.univ : Finset (Fin n)).image (maxConnectedMaxCard Q)).max'
        (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ (⟨0, hn⟩ : Fin n)⟩ _) := by
  rw [seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard]
  congr 1
  symm
  apply le_antisymm
  · refine Finset.max'_le ((Finset.univ : Finset (Fin n)).image (maxConnectedMaxCard Q)) _
      (Finset.univ.sup (maxConnectedMaxCard Q)) fun m hm ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.le_sup (f := maxConnectedMaxCard Q) (Finset.mem_univ i)
  · refine Finset.sup_le fun i _ ↦ ?_
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-! ### Literal line-470 dominating-clique definition and counterexamples -/

/-- The literal wording of the maximal-connected condition in `arXiv:2204.01808v1` (line 470),
requiring `S` to be pairwise connected and every `j ∉ S` to be connected to *some* `i ∈ S`. -/
def IsLitDomConnectedIdxSubset {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) : Prop :=
  IsPairwiseConnectedIdxSubset Q S ∧
    ∀ j : Fin n, j ∉ S → ∃ i ∈ S, CrossSectionConnected (crossSection Q j) (crossSection Q i)

/-- Unfolding characterization of `IsLitDomConnectedIdxSubset`. -/
theorem isLitDomConnectedIdxSubset_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsLitDomConnectedIdxSubset Q S ↔
      IsPairwiseConnectedIdxSubset Q S ∧
        ∀ j : Fin n, j ∉ S →
          ∃ i ∈ S, CrossSectionConnected (crossSection Q j) (crossSection Q i) :=
  Iff.rfl

/-- Simplification characterization of `IsLitDomConnectedIdxSubset`. -/
@[simp, grind =]
theorem isLitDomConnectedIdxSubset_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (S : Finset (Fin n)) :
    IsLitDomConnectedIdxSubset Q S ↔
      IsPairwiseConnectedIdxSubset Q S ∧
        ∀ j : Fin n, j ∉ S →
          ∃ i ∈ S, CrossSectionConnected (crossSection Q j) (crossSection Q i) :=
  Iff.rfl

/-- Decidability of `IsLitDomConnectedIdxSubset`. -/
instance instDecidablePredIsLitDomConnectedIdxSubset {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) : DecidablePred (IsLitDomConnectedIdxSubset Q) :=
  fun S ↦ decidable_of_iff
    (IsPairwiseConnectedIdxSubset Q S ∧
      ∀ j : Fin n, j ∉ S →
        ∃ i ∈ S, CrossSectionConnected (crossSection Q j) (crossSection Q i))
    (isLitDomConnectedIdxSubset_iff Q S).symm

/-- The finset of literal line-470 dominating-clique subsets containing `i`. -/
def litDomConnectedSubsetsAt {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ i ∈ S ∧ IsLitDomConnectedIdxSubset Q S

/-- Unfolding characterization of `litDomConnectedSubsetsAt`. -/
theorem litDomConnectedSubsetsAt_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    litDomConnectedSubsetsAt Q i =
      Finset.univ.filter fun S ↦ i ∈ S ∧ IsLitDomConnectedIdxSubset Q S :=
  rfl

/-- Membership characterization for `litDomConnectedSubsetsAt`. -/
@[simp, grind =]
theorem mem_litDomConnectedSubsetsAt {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n)
    (S : Finset (Fin n)) :
    S ∈ litDomConnectedSubsetsAt Q i ↔ i ∈ S ∧ IsLitDomConnectedIdxSubset Q S := by
  simp [litDomConnectedSubsetsAt_def]

/-- Maximum cardinality of a literal line-470 dominating-clique subset containing `i`
(defaulting to `0` when `litDomConnectedSubsetsAt Q i` is empty). -/
def litDomMaxCard {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) : ℕ :=
  (litDomConnectedSubsetsAt Q i).sup Finset.card

/-- Unfolding characterization of `litDomMaxCard`. -/
theorem litDomMaxCard_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    litDomMaxCard Q i = (litDomConnectedSubsetsAt Q i).sup Finset.card :=
  rfl

/-- Small 2-sequence length-2 level-2 counterexample `Q = [[0, 0], [0, 1]]`, whose cross sections
are `[0, 0]` and `[0, 1]` (not connected). -/
def errataSmallCounterexQ : Fin 2 → Fin 2 → Fin 2 :=
  Fin.cases ![0, 0] (fun _ ↦ ![0, 1])

/-- Every `litDomConnectedSubsetsAt errataSmallCounterexQ i` is empty. -/
theorem errataSmallCounterexQ_litDom_empty :
    ∀ i : Fin 2, litDomConnectedSubsetsAt errataSmallCounterexQ i = ∅ := by
  decide

/-- The literal line-470 formula fails on `errataSmallCounterexQ` (`1 ≠ 2`). -/
theorem errataSmallCounterexQ_dist_ne_litDom :
    seqPatternTupleDist (fun j ↦ toSeqPattern (errataSmallCounterexQ j)) ≠
      2 - Finset.univ.sup (litDomMaxCard errataSmallCounterexQ) := by
  have hdist : seqPatternTupleDist (fun j ↦ toSeqPattern (errataSmallCounterexQ j)) = 1 := by
    rw [show (1 : ℕ) = 2 - 1 from rfl, seqPatternTupleDist_eq_sub_one_iff_no_connected (by omega)]
    decide
  have hsup : Finset.univ.sup (litDomMaxCard errataSmallCounterexQ) = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ ?_)
    rw [litDomMaxCard_def, errataSmallCounterexQ_litDom_empty i, Finset.sup_empty]
    exact le_rfl
  rw [hdist, hsup]
  omega

/-- First sequence of the 5-sequence length-8 level-7 counterexample `errataCounterexQ`. -/
def errataCounterexSeq0 : Fin 8 → Fin 7 := ![0, 0, 1, 2, 3, 4, 5, 6]

/-- Second sequence of the 5-sequence length-8 level-7 counterexample `errataCounterexQ`. -/
def errataCounterexSeq1 : Fin 8 → Fin 7 := ![0, 2, 1, 3, 0, 4, 1, 5]

/-- Third sequence of the 5-sequence length-8 level-7 counterexample `errataCounterexQ`. -/
def errataCounterexSeq2 : Fin 8 → Fin 7 := ![0, 2, 1, 3, 4, 0, 5, 1]

/-- Fourth sequence of the 5-sequence length-8 level-7 counterexample `errataCounterexQ`. -/
def errataCounterexSeq3 : Fin 8 → Fin 7 := ![0, 2, 3, 1, 1, 4, 0, 5]

/-- Fifth sequence of the 5-sequence length-8 level-7 counterexample `errataCounterexQ`. -/
def errataCounterexSeq4 : Fin 8 → Fin 7 := ![0, 2, 3, 1, 4, 1, 5, 0]

/-- 5-sequence length-8 level-7 counterexample whose cross-section rows are
`[0,0,0,0,0]`, `[0,2,2,2,2]`, `[1,1,1,3,3]`, `[2,3,3,1,1]`, `[3,0,4,1,4]`, `[4,4,0,4,1]`,
`[5,1,5,0,5]`, `[6,5,1,5,0]`. -/
def errataCounterexQ : Fin 5 → Fin 8 → Fin 7 :=
  ![errataCounterexSeq0, errataCounterexSeq1, errataCounterexSeq2,
    errataCounterexSeq3, errataCounterexSeq4]

/-- All 8 cross sections of `errataCounterexQ` are pairwise distinct. -/
theorem errataCounterexQ_rows_injective :
    Function.Injective (crossSection errataCounterexQ) := by
  intro i₁ i₂ h
  have hdec : ∀ a b : Fin 8,
      (∀ j : Fin 5, crossSection errataCounterexQ a j = crossSection errataCounterexQ b j) →
        a = b := by
    decide
  exact hdec i₁ i₂ (congrFun h)

/-- All 5 sequence patterns generated by `errataCounterexQ` are pairwise distinct. -/
theorem errataCounterexQ_patterns_injective :
    Function.Injective fun j ↦ toSeqPattern (errataCounterexQ j) := by
  intro j₁ j₂ h
  by_contra hne
  rw [toSeqPattern_eq_iff_forall_eq_iff] at h
  have hsep : ∀ a b : Fin 5, a ≠ b →
      errataCounterexQ a 0 = errataCounterexQ a (![1, 4, 5, 6, 7] a) ∧
        errataCounterexQ b 0 ≠ errataCounterexQ b (![1, 4, 5, 6, 7] a) := by
    decide
  obtain ⟨ha, hb⟩ := hsep j₁ j₂ hne
  exact hb ((h 0 (![1, 4, 5, 6, 7] j₁)).1 ha)

private lemma errataCounterexQ_conn_0 (b : Fin 8) :
    CrossSectionConnected (crossSection errataCounterexQ 0)
      (crossSection errataCounterexQ b) → b = 0 ∨ b = 2 ∨ b = 3 := by
  fin_cases b <;> decide

private lemma errataCounterexQ_conn_2 (b : Fin 8) :
    CrossSectionConnected (crossSection errataCounterexQ 2)
      (crossSection errataCounterexQ b) →
      b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by
  fin_cases b <;> decide

private lemma errataCounterexQ_conn_3 (b : Fin 8) :
    CrossSectionConnected (crossSection errataCounterexQ 3)
      (crossSection errataCounterexQ b) →
      b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 7 := by
  fin_cases b <;> decide

private lemma errataCounterexQ_mem_of_pairwise {S : Finset (Fin 8)}
    (hS : IsPairwiseConnectedIdxSubset errataCounterexQ S)
    {a : Fin 8} (ha : a ∈ S) {b : Fin 8} (hb : b ∈ S) :
    a = b ∨ CrossSectionConnected (crossSection errataCounterexQ a)
      (crossSection errataCounterexQ b) := by
  rcases eq_or_ne a b with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr ((isPairwiseConnectedIdxSubset_iff errataCounterexQ S).1 hS a ha b hb hne)

private lemma errataCounterexQ_card_le_four_of_hit {S : Finset (Fin 8)}
    (hS : IsPairwiseConnectedIdxSubset errataCounterexQ S)
    (hhit : (0 : Fin 8) ∈ S ∨ (2 : Fin 8) ∈ S ∨ (3 : Fin 8) ∈ S) :
    S.card ≤ 4 := by
  by_cases h0 : (0 : Fin 8) ∈ S
  · refine (Finset.card_le_card (t := {0, 2, 3}) fun b hb ↦ ?_).trans (by decide)
    rcases errataCounterexQ_mem_of_pairwise hS h0 hb with rfl | hc
    · simp
    · rcases errataCounterexQ_conn_0 b hc with rfl | rfl | rfl <;> simp
  · by_cases h2 : (2 : Fin 8) ∈ S
    · by_cases h3 : (3 : Fin 8) ∈ S
      · refine (Finset.card_le_card (t := {1, 2, 3}) fun b hb ↦ ?_).trans (by decide)
        rcases errataCounterexQ_mem_of_pairwise hS h2 hb with rfl | hc2
        · simp
        · rcases errataCounterexQ_mem_of_pairwise hS h3 hb with rfl | hc3
          · simp
          · have : b ≠ 0 := fun heq ↦ h0 (heq ▸ hb)
            have := errataCounterexQ_conn_2 b hc2; have := errataCounterexQ_conn_3 b hc3
            fin_cases b <;> simp_all
      · refine (Finset.card_le_card (t := {1, 2, 4, 5}) fun b hb ↦ ?_).trans (by decide)
        rcases errataCounterexQ_mem_of_pairwise hS h2 hb with rfl | hc2
        · simp
        · have : b ≠ 0 := fun heq ↦ h0 (heq ▸ hb)
          have : b ≠ 3 := fun heq ↦ h3 (heq ▸ hb)
          have := errataCounterexQ_conn_2 b hc2
          fin_cases b <;> simp_all
    · have h3 : (3 : Fin 8) ∈ S := by
        rcases hhit with h0' | h2' | h3'
        · exact absurd h0' h0
        · exact absurd h2' h2
        · exact h3'
      refine (Finset.card_le_card (t := {1, 3, 6, 7}) fun b hb ↦ ?_).trans (by decide)
      rcases errataCounterexQ_mem_of_pairwise hS h3 hb with rfl | hc3
      · simp
      · have : b ≠ 0 := fun heq ↦ h0 (heq ▸ hb)
        have : b ≠ 2 := fun heq ↦ h2 (heq ▸ hb)
        have := errataCounterexQ_conn_3 b hc3
        fin_cases b <;> simp_all

private lemma errataCounterexQ_card_le_five {S : Finset (Fin 8)}
    (hS : IsPairwiseConnectedIdxSubset errataCounterexQ S) :
    S.card ≤ 5 := by
  by_cases hhit : (0 : Fin 8) ∈ S ∨ (2 : Fin 8) ∈ S ∨ (3 : Fin 8) ∈ S
  · exact (errataCounterexQ_card_le_four_of_hit hS hhit).trans (by decide)
  · refine (Finset.card_le_card (t := {1, 4, 5, 6, 7}) fun b hb ↦ ?_).trans (by decide)
    have : b ≠ 0 := fun heq ↦ hhit (Or.inl (heq ▸ hb))
    have : b ≠ 2 := fun heq ↦ hhit (Or.inr (Or.inl (heq ▸ hb)))
    have : b ≠ 3 := fun heq ↦ hhit (Or.inr (Or.inr (heq ▸ hb)))
    fin_cases b <;> simp_all

private lemma errataCounterexQ_card_le_four_of_litDom {S : Finset (Fin 8)}
    (hS : IsLitDomConnectedIdxSubset errataCounterexQ S) :
    S.card ≤ 4 := by
  obtain ⟨hpair, hdom⟩ := (isLitDomConnectedIdxSubset_iff errataCounterexQ S).1 hS
  have hhit : (0 : Fin 8) ∈ S ∨ (2 : Fin 8) ∈ S ∨ (3 : Fin 8) ∈ S := by
    by_cases h0 : (0 : Fin 8) ∈ S
    · exact Or.inl h0
    · obtain ⟨i, hiS, hci⟩ := hdom 0 h0
      rcases errataCounterexQ_conn_0 i hci with rfl | rfl | rfl
      · exact Or.inl hiS
      · exact Or.inr (Or.inl hiS)
      · exact Or.inr (Or.inr hiS)
  exact errataCounterexQ_card_le_four_of_hit hpair hhit

private lemma errataCounterexQ_witness_litDom :
    IsLitDomConnectedIdxSubset errataCounterexQ {0, 2, 3} ∧
      IsLitDomConnectedIdxSubset errataCounterexQ {1, 2, 4, 5} ∧
      IsLitDomConnectedIdxSubset errataCounterexQ {1, 3, 6, 7} := by
  decide

/-- Every index `i : Fin 8` belongs to a literal line-470 dominating clique of
`errataCounterexQ`. -/
theorem errataCounterexQ_litDom_nonempty :
    ∀ i : Fin 8, (litDomConnectedSubsetsAt errataCounterexQ i).Nonempty := by
  obtain ⟨hw1, hw2, hw3⟩ := errataCounterexQ_witness_litDom
  intro i
  fin_cases i <;>
    first
    | exact ⟨{0, 2, 3}, (mem_litDomConnectedSubsetsAt _ _ _).2 ⟨by decide, hw1⟩⟩
    | exact ⟨{1, 2, 4, 5}, (mem_litDomConnectedSubsetsAt _ _ _).2 ⟨by decide, hw2⟩⟩
    | exact ⟨{1, 3, 6, 7}, (mem_litDomConnectedSubsetsAt _ _ _).2 ⟨by decide, hw3⟩⟩

/-- The maximum cardinality among all literal line-470 dominating cliques of `errataCounterexQ`
is `4`. -/
theorem errataCounterexQ_litDom_sup :
    Finset.univ.sup (litDomMaxCard errataCounterexQ) = 4 := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [litDomMaxCard_def]
    refine Finset.sup_le fun S hS ↦ ?_
    exact errataCounterexQ_card_le_four_of_litDom ((mem_litDomConnectedSubsetsAt _ _ _).1 hS).2
  · have hw : ({1, 2, 4, 5} : Finset (Fin 8)) ∈ litDomConnectedSubsetsAt errataCounterexQ 1 :=
      (mem_litDomConnectedSubsetsAt _ _ _).2
        ⟨by decide, errataCounterexQ_witness_litDom.2.1⟩
    have h4 : (4 : ℕ) ≤ litDomMaxCard errataCounterexQ 1 := by
      rw [litDomMaxCard_def]
      exact le_trans (by decide) (Finset.le_sup (f := Finset.card) hw)
    exact h4.trans
      (Finset.le_sup (f := litDomMaxCard errataCounterexQ) (Finset.mem_univ (1 : Fin 8)))

/-- The exact generalized Hamming distance of the 5 sequence patterns generated by
`errataCounterexQ` is `3`. -/
theorem errataCounterexQ_dist :
    seqPatternTupleDist (fun j ↦ toSeqPattern (errataCounterexQ j)) = 3 := by
  have hw : IsMaxConnectedIdxSubset errataCounterexQ {1, 4, 5, 6, 7} := by
    decide
  have hsup : Finset.univ.sup (maxConnectedMaxCard errataCounterexQ) = 5 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [maxConnectedMaxCard_def]
      refine Finset.sup_le fun S hS ↦ ?_
      have hmax := ((mem_maxConnectedSubsetsAt _ _ _).1 hS).2
      exact errataCounterexQ_card_le_five ((isMaxConnectedIdxSubset_def _ _).1 hmax).1
    · have hmem : ({1, 4, 5, 6, 7} : Finset (Fin 8)) ∈
          maxConnectedSubsetsAt errataCounterexQ 1 :=
        (mem_maxConnectedSubsetsAt _ _ _).2 ⟨by decide, hw⟩
      have h5 : (5 : ℕ) ≤ maxConnectedMaxCard errataCounterexQ 1 := by
        rw [maxConnectedMaxCard_def]
        exact le_trans (by decide) (Finset.le_sup (f := Finset.card) hmem)
      exact h5.trans
        (Finset.le_sup (f := maxConnectedMaxCard errataCounterexQ) (Finset.mem_univ (1 : Fin 8)))
  rw [seqPatternTupleDist_eq_sub_sup_maxConnectedMaxCard, hsup]

/-- The literal line-470 formula fails on `errataCounterexQ` (`3 ≠ 4`), even though all cross
sections are distinct, all patterns are distinct, and every `litDomConnectedSubsetsAt` is nonempty.
-/
theorem errataCounterexQ_dist_ne_litDom :
    seqPatternTupleDist (fun j ↦ toSeqPattern (errataCounterexQ j)) ≠
      8 - Finset.univ.sup (litDomMaxCard errataCounterexQ) := by
  rw [errataCounterexQ_dist, errataCounterexQ_litDom_sup]
  omega

/-! ### Pair-count matrix, permutation matrix, and linear assignment equivalence -/

/-- The $\ell \times \ell$ pair-count matrix $A_Q$, whose `(a, b)` entry counts the indices
`i : Fin n` with cross section `![a, b]`. -/
def pairCountMatrix {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℕ :=
  Matrix.of fun a b ↦ #{i : Fin n | Q 0 i = a ∧ Q 1 i = b}

/-- Unfolding characterization of `pairCountMatrix`. -/
theorem pairCountMatrix_def {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    pairCountMatrix Q = Matrix.of fun a b ↦ #{i : Fin n | Q 0 i = a ∧ Q 1 i = b} :=
  rfl

/-- Entrywise evaluation of `pairCountMatrix`. -/
@[simp]
theorem pairCountMatrix_apply {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) (a b : Fin ℓ) :
    pairCountMatrix Q a b = #{i : Fin n | Q 0 i = a ∧ Q 1 i = b} :=
  rfl

/-- The trace of `pairCountMatrix Q` equals the number of constant cross sections
`constCrossSectionCount Q`. -/
theorem trace_pairCountMatrix_eq_constCrossSectionCount {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    (pairCountMatrix Q).trace = constCrossSectionCount Q := by
  rw [← card_constCrossSectionFinset, constCrossSectionFinset_def]
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ IsConstSeq (crossSection Q i)),
      Q 0 i ∈ (Finset.univ : Finset (Fin ℓ)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, pairCountMatrix_apply]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConstSeq_iff, crossSection_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun j₁ j₂ ↦ ?_, h0⟩
    fin_cases j₁ <;> fin_cases j₂ <;> simp [h0, h1]
  · rintro ⟨hconst, h0⟩
    exact ⟨h0, (hconst 0 1).symm.trans h0⟩

/-- The sum of all entries of `pairCountMatrix Q` equals the sequence length `n`. -/
theorem sum_pairCountMatrix_eq_length {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    ∑ a : Fin ℓ, ∑ b : Fin ℓ, pairCountMatrix Q a b = n := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (Q 0 i, Q 1 i) ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hsum := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type] at hsum
  exact (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp only [pairCountMatrix_apply, Prod.ext_iff]).trans hsum

/-- The permutation matrix $P_\Phi$ associated to a pair of symbol permutations
`Φ : Fin 2 → Equiv.Perm (Fin ℓ)`. -/
def permPairMatrix {ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ)) : Matrix (Fin ℓ) (Fin ℓ) ℕ :=
  (Φ 1).permMatrix ℕ * ((Φ 0).permMatrix ℕ)ᵀ

/-- Unfolding characterization of `permPairMatrix`. -/
theorem permPairMatrix_def {ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ)) :
    permPairMatrix Φ = (Φ 1).permMatrix ℕ * ((Φ 0).permMatrix ℕ)ᵀ :=
  rfl

/-- `permPairMatrix Φ` equals `(Φ 0)⁻¹ * Φ 1` as a canonical permutation matrix. -/
theorem permPairMatrix_eq_permMatrix {ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ)) :
    permPairMatrix Φ = ((Φ 0)⁻¹ * Φ 1).permMatrix ℕ := by
  rw [permPairMatrix_def, Matrix.transpose_permMatrix, Matrix.permMatrix_mul]

/-- Multiplying `pairCountMatrix Q` on the left by `((Φ 0).permMatrix ℕ)ᵀ` and on the right by
`(Φ 1).permMatrix ℕ` yields `pairCountMatrix (Φ • Q)`. -/
theorem pairCountMatrix_smul {n ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ))
    (Q : Fin 2 → Fin n → Fin ℓ) :
    pairCountMatrix (Φ • Q) =
      ((Φ 0).permMatrix ℕ)ᵀ * pairCountMatrix Q * (Φ 1).permMatrix ℕ := by
  rw [Matrix.transpose_permMatrix]
  change pairCountMatrix (Φ • Q) =
    (Φ 0)⁻¹.toPEquiv.toMatrix * pairCountMatrix Q * (Φ 1).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, pairCountMatrix_apply]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply', Pi.smul_apply,
    Equiv.Perm.smul_def]
  exact and_congr (Equiv.eq_symm_apply (Φ 0)).symm (Equiv.eq_symm_apply (Φ 1)).symm

/-- Conjugated trace identity showing directly that `Φ 0` permutes rows and `Φ 1` permutes columns
of `pairCountMatrix Q`. -/
theorem trace_transpose_mul_pairCountMatrix_mul {n ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ))
    (Q : Fin 2 → Fin n → Fin ℓ) :
    (((Φ 0).permMatrix ℕ)ᵀ * pairCountMatrix Q * (Φ 1).permMatrix ℕ).trace =
      constCrossSectionCount (Φ • Q) := by
  rw [← pairCountMatrix_smul, trace_pairCountMatrix_eq_constCrossSectionCount]

/-- Trace formula `(permPairMatrix Φ * pairCountMatrix Q).trace = constCrossSectionCount (Φ • Q)`.
-/
theorem trace_permPairMatrix_mul_pairCountMatrix {n ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ))
    (Q : Fin 2 → Fin n → Fin ℓ) :
    (permPairMatrix Φ * pairCountMatrix Q).trace = constCrossSectionCount (Φ • Q) := by
  rw [permPairMatrix_def, ← Matrix.trace_mul_cycle, trace_transpose_mul_pairCountMatrix_mul]

/-- Matrix trace formula `\eqref{diffm}` for the generalized Hamming distance of two sequence
patterns. -/
theorem seqPatternDist_eq_sub_max_trace_permPairMatrix {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern (Q 0)) (toSeqPattern (Q 1)) =
      n - (Finset.univ.image fun Φ : Fin 2 → Equiv.Perm (Fin ℓ) ↦
        (permPairMatrix Φ * pairCountMatrix Q).trace).max'
          (Finset.Nonempty.image Finset.univ_nonempty _) := by
  have hpat : (fun j : Fin 2 ↦ toSeqPattern (Q j)) =
      ![toSeqPattern (Q 0), toSeqPattern (Q 1)] := by
    ext j
    fin_cases j <;> rfl
  rw [seqPatternDist_def, ← hpat,
    seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, trace_permPairMatrix_mul_pairCountMatrix]

/-- Every `permPairMatrix Φ` is a permutation matrix (`Matrix.IsPermutationMatrix`). -/
theorem isPermutationMatrix_permPairMatrix {ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ)) :
    (permPairMatrix Φ).IsPermutationMatrix :=
  ⟨(Φ 0)⁻¹ * Φ 1, permPairMatrix_eq_permMatrix Φ⟩

private lemma exists_one_of_zero_one_sum_eq_one {n : ℕ} {v : Fin n → ℕ}
    (h01 : ∀ i : Fin n, v i = 0 ∨ v i = 1) (hsum : ∑ i : Fin n, v i = 1) :
    ∃ i : Fin n, v i = 1 := by
  by_contra hnone
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i = 0 := fun i _ ↦
    (h01 i).resolve_right fun hi ↦ hnone ⟨i, hi⟩
  have h := Finset.sum_eq_zero hzero
  omega

private lemma unique_one_of_sum_eq_one {n : ℕ} {v : Fin n → ℕ}
    (hsum : ∑ i : Fin n, v i = 1) {i₁ i₂ : Fin n} (h₁ : v i₁ = 1) (h₂ : v i₂ = 1) :
    i₁ = i₂ := by
  by_contra hne
  have hle : v i₁ + v i₂ ≤ ∑ i : Fin n, v i :=
    Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne
  omega

/-- A `Matrix (Fin ℓ) (Fin ℓ) ℕ` is a permutation matrix if and only if every entry lies in
`{0, 1}` and every row sum and column sum equals `1`. -/
theorem isPermutationMatrix_iff_zero_one_row_col_sums {ℓ : ℕ} (P : Matrix (Fin ℓ) (Fin ℓ) ℕ) :
    P.IsPermutationMatrix ↔
      (∀ i j : Fin ℓ, P i j = 0 ∨ P i j = 1) ∧
        (∀ i : Fin ℓ, ∑ j : Fin ℓ, P i j = 1) ∧
        (∀ j : Fin ℓ, ∑ i : Fin ℓ, P i j = 1) := by
  rw [Matrix.isPermutationMatrix_iff_unique_one]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀, hzero⟩ := hrow i
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        exact Or.inr hj₀
      · exact Or.inl (hzero j hjj₀)
    · obtain ⟨j₀, hj₀, hzero⟩ := hrow i
      rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ hzero k hk)
        fun hk ↦ absurd (Finset.mem_univ j₀) hk, hj₀]
    · obtain ⟨i₀, hi₀, hzero⟩ := hcol j
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ hzero k hk)
        fun hk ↦ absurd (Finset.mem_univ i₀) hk, hi₀]
  · rintro ⟨h01, hrow, hcol⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀⟩ := exists_one_of_zero_one_sum_eq_one (h01 i) (hrow i)
      exact ⟨j₀, hj₀, fun k hk ↦ (h01 i k).resolve_right fun h1 ↦
        hk (unique_one_of_sum_eq_one (hrow i) h1 hj₀)⟩
    · obtain ⟨i₀, hi₀⟩ := exists_one_of_zero_one_sum_eq_one (fun i ↦ h01 i j) (hcol j)
      exact ⟨i₀, hi₀, fun k hk ↦ (h01 k j).resolve_right fun h1 ↦
        hk (unique_one_of_sum_eq_one (hcol j) h1 hi₀)⟩

/-- Scoped `Fintype` instance on `{P : Matrix (Fin ℓ) (Fin ℓ) ℕ // P.IsPermutationMatrix}`. -/
scoped instance instFintypeSubtypeIsPermutationMatrix (ℓ : ℕ) :
    Fintype {P : Matrix (Fin ℓ) (Fin ℓ) ℕ // P.IsPermutationMatrix} :=
  Fintype.subtype (Finset.univ.image fun σ : Equiv.Perm (Fin ℓ) ↦ σ.permMatrix ℕ) fun P ↦ by
    simp [Matrix.isPermutationMatrix_def, eq_comm]

/-- Scoped `Nonempty` instance on `{P : Matrix (Fin ℓ) (Fin ℓ) ℕ // P.IsPermutationMatrix}`. -/
scoped instance instNonemptySubtypeIsPermutationMatrix (ℓ : ℕ) :
    Nonempty {P : Matrix (Fin ℓ) (Fin ℓ) ℕ // P.IsPermutationMatrix} :=
  ⟨⟨(1 : Equiv.Perm (Fin ℓ)).permMatrix ℕ, 1, rfl⟩⟩

private lemma trace_inv_permMatrix_mul_pairCountMatrix {n ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    (Q : Fin 2 → Fin n → Fin ℓ) :
    (σ⁻¹.permMatrix ℕ * pairCountMatrix Q).trace = ∑ a : Fin ℓ, pairCountMatrix Q a (σ a) := by
  change (σ⁻¹.toPEquiv.toMatrix * pairCountMatrix Q).trace = ∑ a : Fin ℓ, pairCountMatrix Q a (σ a)
  rw [PEquiv.toMatrix_toPEquiv_mul]
  change ∑ x : Fin ℓ, pairCountMatrix Q (σ⁻¹ x) x = ∑ a : Fin ℓ, pairCountMatrix Q a (σ a)
  exact Fintype.sum_equiv σ.symm (fun x ↦ pairCountMatrix Q (σ⁻¹ x) x)
    (fun a ↦ pairCountMatrix Q a (σ a)) fun x ↦ by simp

/-- Linear assignment equivalence for `k = 2`: the generalized Hamming distance between two
length-`n` level-`ℓ` sequence patterns equals `n` minus the maximum linear assignment weight
`∑ a, pairCountMatrix Q a (σ a)` over `σ : Equiv.Perm (Fin ℓ)`. -/
theorem seqPatternDist_eq_sub_max_linearAssignment {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern (Q 0)) (toSeqPattern (Q 1)) =
      n - (Finset.univ.image fun σ : Equiv.Perm (Fin ℓ) ↦
        ∑ a : Fin ℓ, pairCountMatrix Q a (σ a)).max'
          (Finset.Nonempty.image Finset.univ_nonempty _) := by
  rw [seqPatternDist_eq_sub_max_trace_permPairMatrix]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Φ, rfl⟩
    refine ⟨(Φ 1)⁻¹ * Φ 0, ?_⟩
    rw [permPairMatrix_eq_permMatrix]
    have hinv : ((Φ 1)⁻¹ * Φ 0)⁻¹ = (Φ 0)⁻¹ * Φ 1 := by simp [mul_inv_rev]
    rw [← hinv, trace_inv_permMatrix_mul_pairCountMatrix]
  · rintro ⟨σ, rfl⟩
    refine ⟨![σ, 1], ?_⟩
    rw [permPairMatrix_eq_permMatrix]
    have hone : (σ⁻¹ * (1 : Equiv.Perm (Fin ℓ))) = σ⁻¹ := mul_one _
    have h0 : (![σ, (1 : Equiv.Perm (Fin ℓ))] : Fin 2 → Equiv.Perm (Fin ℓ)) 0 = σ := rfl
    have h1 : (![σ, (1 : Equiv.Perm (Fin ℓ))] : Fin 2 → Equiv.Perm (Fin ℓ)) 1 = 1 := rfl
    rw [h0, h1, hone, trace_inv_permMatrix_mul_pairCountMatrix]

/-- Permutation-matrix trace formulation of the linear assignment problem for `k = 2`. -/
theorem seqPatternDist_eq_sub_max_permMatrix_trace {n ℓ : ℕ} (Q : Fin 2 → Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern (Q 0)) (toSeqPattern (Q 1)) =
      n - (Finset.univ.image fun P : {P : Matrix (Fin ℓ) (Fin ℓ) ℕ // P.IsPermutationMatrix} ↦
        (P.1 * pairCountMatrix Q).trace).max'
          (Finset.Nonempty.image Finset.univ_nonempty _) := by
  rw [seqPatternDist_eq_sub_max_trace_permPairMatrix]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨⟨permPairMatrix Φ, isPermutationMatrix_permPairMatrix Φ⟩, rfl⟩
  · rintro ⟨⟨P, σ, rfl⟩, rfl⟩
    refine ⟨![σ⁻¹, 1], ?_⟩
    rw [permPairMatrix_eq_permMatrix]
    have h0 : (![σ⁻¹, (1 : Equiv.Perm (Fin ℓ))] : Fin 2 → Equiv.Perm (Fin ℓ)) 0 = σ⁻¹ := rfl
    have h1 : (![σ⁻¹, (1 : Equiv.Perm (Fin ℓ))] : Fin 2 → Equiv.Perm (Fin ℓ)) 1 = 1 := rfl
    rw [h0, h1, inv_inv, mul_one]

/-! ### Cross-section count tensor and k-dimensional assignment equivalence -/

/-- The cross-section count tensor entry `crossSectionCountTensor Q c`, counting how many times
cross section `c : CrossSection k ℓ` occurs in `Q`. -/
def crossSectionCountTensor {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (c : CrossSection k ℓ) : ℕ :=
  #{i : Fin n | crossSection Q i = c}

/-- Unfolding characterization of `crossSectionCountTensor`. -/
theorem crossSectionCountTensor_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (c : CrossSection k ℓ) :
    crossSectionCountTensor Q c = #{i : Fin n | crossSection Q i = c} :=
  rfl

/-- The sum of `crossSectionCountTensor Q c` over all `c : CrossSection k ℓ` equals `n`. -/
theorem sum_crossSectionCountTensor_eq_length {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    ∑ c : CrossSection k ℓ, crossSectionCountTensor Q c = n := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      crossSection Q i ∈ (Finset.univ : Finset (CrossSection k ℓ)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hsum := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact (Finset.sum_congr rfl fun c _ ↦ crossSectionCountTensor_def Q c).trans hsum

/-- For `1 ≤ k`, the number of constant cross sections in `Φ • Q` equals the sum of
`crossSectionCountTensor Q (fun j ↦ (Φ j)⁻¹ x)` over `x : Fin ℓ`. -/
theorem constCrossSectionCount_smul_eq_sum_tensor {k n ℓ : ℕ} (hk : 1 ≤ k)
    (Φ : Fin k → Equiv.Perm (Fin ℓ)) (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount (Φ • Q) =
      ∑ x : Fin ℓ, crossSectionCountTensor Q (fun j ↦ (Φ j)⁻¹ x) := by
  let j₀ : Fin k := ⟨0, hk⟩
  rw [← card_constCrossSectionFinset, constCrossSectionFinset_def]
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ IsConstSeq (crossSection (Φ • Q) i)),
      crossSection (Φ • Q) i j₀ ∈ (Finset.univ : Finset (Fin ℓ)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [crossSectionCountTensor_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConstSeq_iff, crossSection_smul]
  constructor
  · rintro ⟨hconst, hj₀⟩
    funext j
    exact Equiv.Perm.eq_inv_iff_eq.2 ((hconst j j₀).trans hj₀)
  · intro hcs
    have hcoord : ∀ j : Fin k, Φ j (crossSection Q i j) = x := fun j ↦ by
      have hj := congrFun hcs j
      simpa using Equiv.Perm.eq_inv_iff_eq.1 hj
    exact ⟨fun j₁ j₂ ↦ (hcoord j₁).trans (hcoord j₂).symm, hcoord j₀⟩

/-- $k$-dimensional assignment equivalence (for `1 ≤ k`): `seqPatternTupleDist` equals `n` minus
the maximum of `∑ x, crossSectionCountTensor Q (fun j ↦ π j x)` over all
`π : Fin k → Equiv.Perm (Fin ℓ)`. -/
theorem seqPatternTupleDist_eq_sub_max_kdimAssignment {k n ℓ : ℕ} (hk : 1 ≤ k)
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - (Finset.univ.image fun π : Fin k → Equiv.Perm (Fin ℓ) ↦
        ∑ x : Fin ℓ, crossSectionCountTensor Q (fun j ↦ π j x)).max'
          (Finset.Nonempty.image Finset.univ_nonempty _) := by
  rw [seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨fun j ↦ (Φ j)⁻¹, (constCrossSectionCount_smul_eq_sum_tensor hk Φ Q).symm⟩
  · rintro ⟨π, rfl⟩
    refine ⟨fun j ↦ (π j)⁻¹, ?_⟩
    rw [constCrossSectionCount_smul_eq_sum_tensor hk]
    simp

/-- For `1 ≤ k`, the 0-1 permutation-matrix product weight over `CrossSection k ℓ` recovers
`constCrossSectionCount (P • Q)`. -/
theorem sum_tensor_prod_permMatrix_eq_constCrossSectionCount {k n ℓ : ℕ} (hk : 1 ≤ k)
    (P : Fin k → Equiv.Perm (Fin ℓ)) (Q : Fin k → Fin n → Fin ℓ) :
    (∑ x : Fin ℓ, ∑ c : CrossSection k ℓ,
      crossSectionCountTensor Q c * ∏ j : Fin k, (P j).permMatrix ℕ (c j) x) =
      constCrossSectionCount (P • Q) := by
  rw [constCrossSectionCount_smul_eq_sum_tensor hk P Q]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : ∀ c : CrossSection k ℓ,
      (∏ j : Fin k, ((P j).permMatrix ℕ : Matrix (Fin ℓ) (Fin ℓ) ℕ) (c j) x) =
        if c = (fun j ↦ (P j)⁻¹ x) then 1 else 0 := fun c ↦ by
    by_cases hc : c = (fun j ↦ (P j)⁻¹ x)
    · subst hc
      simp only [↓reduceIte]
      exact Finset.prod_eq_one fun j _ ↦ by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · simp only [hc, ↓reduceIte]
      have hex : ∃ j : Fin k, c j ≠ (P j)⁻¹ x := by
        by_contra hforall
        apply hc
        funext j
        by_contra hne
        exact hforall ⟨j, hne⟩
      obtain ⟨j₀, hj₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      exact ite_eq_right_iff.2 fun h ↦ absurd (Equiv.Perm.eq_inv_iff_eq.2 h) hj₀
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Axial 0-1 assignment-tensor formulation for general `k` (`1 ≤ k`). -/
theorem seqPatternTupleDist_eq_sub_max_kdimAssignment_tensor {k n ℓ : ℕ} (hk : 1 ≤ k)
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - (Finset.univ.image fun P : Fin k → Equiv.Perm (Fin ℓ) ↦
        ∑ x : Fin ℓ, ∑ c : CrossSection k ℓ,
          crossSectionCountTensor Q c * ∏ j : Fin k, (P j).permMatrix ℕ (c j) x).max'
            (Finset.Nonempty.image Finset.univ_nonempty _) := by
  rw [seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and,
    sum_tensor_prod_permMatrix_eq_constCrossSectionCount hk]

/-- Axial 0-1 permutation-matrix tensor formulation of the $k$-dimensional assignment problem for
general `k` (`1 ≤ k`). -/
theorem seqPatternTupleDist_eq_sub_max_kdimAssignment_permMatrix {k n ℓ : ℕ} (hk : 1 ≤ k)
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - (Finset.univ.image
        fun P : Fin k → {M : Matrix (Fin ℓ) (Fin ℓ) ℕ // M.IsPermutationMatrix} ↦
          ∑ x : Fin ℓ, ∑ c : CrossSection k ℓ,
            crossSectionCountTensor Q c * ∏ j : Fin k, (P j).1 (c j) x).max'
              (Finset.Nonempty.image Finset.univ_nonempty _) := by
  rw [seqPatternTupleDist_eq_sub_max_kdimAssignment_tensor hk]
  congr 2
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun j ↦ ⟨(σ j).permMatrix ℕ, σ j, rfl⟩, rfl⟩
  · rintro ⟨P, rfl⟩
    have hex : ∀ j : Fin k, ∃ τ : Equiv.Perm (Fin ℓ), (P j).1 = τ.permMatrix ℕ :=
      fun j ↦ (Matrix.isPermutationMatrix_def _).1 (P j).2
    choose σ hσ using hex
    refine ⟨σ, Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_⟩
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ (congrFun (congrFun (hσ j) (c j)) x).symm

end Papers.arxiv_2204_01808
