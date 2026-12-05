module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AlternatingKL
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Data.Matrix.SupportGraph
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-!
# Matrix Scaling, Support-Stable Sets, and the Sinkhorn Limit

Foundational definitions, matrix scaling characterizations, alternating Kullback–Leibler
minimization properties, convergence of the Sinkhorn pair sequence, and the bipartite neighborhood
polymatroid rank function from Sections 1–3 of Koyo Hayashi, Hiroshi Hirai, and Keiya Sakabe,
*"Finding Hall Blockers by Matrix Scaling"*,
`matrixscaling_rev.tex` (`arXiv:2204.07425v2`). All declarations
are proved under standard Lean axioms.

## Main declarations

- `IsSupportStable`, `neighborColFinset`, `nonadjColFinset`, `neighborColWeight`,
  `isPolymatroidFn_neighborColWeight`: zero-block stability bridged to
  `A.supportGraph.IsIndepSet`, bipartite neighborhood `Γ(X)`, complement `[m] \ Γ(X)`, and
  weighted neighborhood polymatroid rank function `X ↦ c(Γ(X))`.
- `pinsker_ineq`, `pinsker_ineq_klDivWithTop`, `rothblum_schneider_approx`,
  `rothblum_schneider_exact`, `scaling_unique`, `l1_marginals_lower_bound`,
  `l1_marginals_lower_bound_half`, `l1_marginals_ciSup_lower_bound`:
  unnormalized Pinsker inequalities, Rothblum–Schneider scalability characterizations, and the
  `ℓ₁` marginal error lower bound for diagonal scalings via support-stable pairs.
- `alternating_col_min`, `alternating_row_inf`, `alternating_row_min_iff`, `three_point_property`,
  `four_point_property`, `five_point_property`, `antitone_relEntropy_sinkhorn`,
  `sublinear_rate_of_sum_le`, `sublinear_rate_unconditional`: alternating KL minimization,
  Csiszár–Tusnády identities, and `O(1 / ℓ)` objective decay.
- `sinkhornLimit`, `bregman_sinkhorn_knopp_approx`, `bregman_sinkhorn_knopp_exact`: Sinkhorn limit
  pair `(M*, N*)`, joint KL optimality, fixed-point identities, and `(r, c)`-scaling convergence.

## Source correspondence

- `pinsker_ineq`, `pinsker_ineq_klDivWithTop`: Lemma 1.1 / Eq. `(1.1)` (,
  , `matrixscaling_rev.tex:315-320`).
- `IsSupportStable`, `rothblum_schneider_approx`, `rothblum_schneider_exact`, `scaling_unique`:
  Section 2 (`matrixscaling_rev.tex:371-390`, Theorem 2.1 ).
- `l1_marginals_lower_bound`, `l1_marginals_lower_bound_half`, `l1_marginals_ciSup_lower_bound`:
  Lemma 2.2 (, `matrixscaling_rev.tex:394-413`, statement at `394-399`).
- `alternating_col_min`, `alternating_row_inf`, `alternating_row_min_iff`: Lemma 2.7
  (, `matrixscaling_rev.tex:649-655, 1526-1542`).
- `three_point_property`, `four_point_property`, `five_point_property`: Proposition 2.8
  (, `matrixscaling_rev.tex:660-667, 1546-1562`).
- `sublinear_rate_of_sum_le`, `sublinear_rate_unconditional`: Lemma 2.9 (,
  `matrixscaling_rev.tex:689-693`).
- `sinkhornLimit`, `tendsto_sinkhornPair_sinkhornLimit`, `isMinOn_extRelEntropy_sinkhornLimit`,
  `bregman_sinkhorn_knopp_approx`, `bregman_sinkhorn_knopp_exact`: Csiszár–Tusnády and
  Bregman–Sinkhorn–Knopp theorems (`matrixscaling_rev.tex:703-717`).
- `neighborColFinset`, `nonadjColFinset`, `neighborColWeight`,
  `isPolymatroidFn_neighborColWeight`: Section 2/3 (,
  `matrixscaling_rev.tex:415-425, 852-868`).

Note on Theorem 2.11 (`matrixscaling_rev.tex:714-717`): under approximate `(r, c)`-scalability,
`M* = N* ∈ R ∩ C` uniquely minimizes `D(· ‖ A)` on `R ∩ C` (`bregman_sinkhorn_knopp_approx`),
but need not have positive diagonal factors (`approxScalable_not_exact_sinkhornLimit_fin_two`); it
equals the exact `(r, c)`-scaling whenever one exists (`bregman_sinkhorn_knopp_exact`).
-/

public section

namespace Papers.arxiv_2204_07425

open Filter Matrix
open scoped Topology

/-! ### Support-stable vertex pairs, bipartite neighborhoods, and polymatroid rank -/

section SupportStable
variable {ι κ : Type*}
/-- A pair `(X, Y)` of row and column subsets is support-stable if `A` vanishes on `X × Y`. -/
def IsSupportStable (A : Matrix ι κ ℝ) (X : Finset ι) (Y : Finset κ) : Prop :=
  ∀ i ∈ X, ∀ j ∈ Y, A i j = 0
/-- Definitional equality for `IsSupportStable`. -/
theorem isSupportStable_def (A : Matrix ι κ ℝ) (X : Finset ι) (Y : Finset κ) :
    IsSupportStable A X Y = (∀ i ∈ X, ∀ j ∈ Y, A i j = 0) := by rfl
/-- Pointwise zero-entry characterization of `IsSupportStable`. -/
@[simp, grind =] theorem isSupportStable_iff {A : Matrix ι κ ℝ} {X : Finset ι} {Y : Finset κ} :
    IsSupportStable A X Y ↔ ∀ i ∈ X, ∀ j ∈ Y, A i j = 0 := Iff.rfl
/-- `IsSupportStable A X Y` is equivalent to `X ⊔ Y` being independent in `A.supportGraph`. -/
theorem isSupportStable_iff_isIndepSet_supportGraph (A : Matrix ι κ ℝ) (X : Finset ι)
    (Y : Finset κ) : IsSupportStable A X Y ↔
      A.supportGraph.IsIndepSet ((Sum.inl '' (X : Set ι)) ∪ (Sum.inr '' (Y : Set κ))) := by
  rw [SimpleGraph.isIndepSet_iff, isSupportStable_iff]
  refine ⟨fun h v hv w hw _ ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · rcases hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> rcases hw with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
    · exact A.supportGraph_not_adj_inl_inl i i'
    · rw [A.supportGraph_adj_inl_inr]
      exact not_not.mpr (h i (Finset.mem_coe.mp hi) j' (Finset.mem_coe.mp hj'))
    · rw [A.supportGraph_adj_inr_inl]
      exact not_not.mpr (h i' (Finset.mem_coe.mp hi') j (Finset.mem_coe.mp hj))
    · exact A.supportGraph_not_adj_inr_inr j j'
  · have hadj := h (Or.inl ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
      (Or.inr ⟨j, Finset.mem_coe.mpr hj, rfl⟩) Sum.inl_ne_inr
    exact not_ne_iff.mp ((A.supportGraph_adj_inl_inr i j).not.mp hadj)
/-- The empty row set forms a support-stable pair with any column subset. -/
theorem isSupportStable_empty_left (A : Matrix ι κ ℝ) (Y : Finset κ) : IsSupportStable A ∅ Y := by
  simp
/-- Any row subset forms a support-stable pair with the empty column set. -/
theorem isSupportStable_empty_right (A : Matrix ι κ ℝ) (X : Finset ι) :
    IsSupportStable A X ∅ := by simp
/-- Downward closure of `IsSupportStable` in both coordinates. -/
theorem IsSupportStable.mono {A : Matrix ι κ ℝ} {X X' : Finset ι} {Y Y' : Finset κ}
    (h : IsSupportStable A X' Y') (hX : X ⊆ X') (hY : Y ⊆ Y') : IsSupportStable A X Y :=
  fun i hi j hj ↦ h i (hX hi) j (hY hj)
/-- Uncrossing of support-stable pairs via row intersection and column union. -/
theorem IsSupportStable.inter_union [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {X₁ X₂ : Finset ι} {Y₁ Y₂ : Finset κ} (h₁ : IsSupportStable A X₁ Y₁)
    (h₂ : IsSupportStable A X₂ Y₂) : IsSupportStable A (X₁ ∩ X₂) (Y₁ ∪ Y₂) := fun i hi j hj ↦
  let ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
  (Finset.mem_union.mp hj).elim (h₁ i hi₁ j) (h₂ i hi₂ j)
/-- Uncrossing of support-stable pairs via row union and column intersection. -/
theorem IsSupportStable.union_inter [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ}
    {X₁ X₂ : Finset ι} {Y₁ Y₂ : Finset κ} (h₁ : IsSupportStable A X₁ Y₁)
    (h₂ : IsSupportStable A X₂ Y₂) : IsSupportStable A (X₁ ∪ X₂) (Y₁ ∩ Y₂) := fun i hi j hj ↦
  let ⟨hj₁, hj₂⟩ := Finset.mem_inter.mp hj
  (Finset.mem_union.mp hi).elim (fun hi₁ ↦ h₁ i hi₁ j hj₁) fun hi₂ ↦ h₂ i hi₂ j hj₂
end SupportStable

section NeighborhoodAPI
variable {ι κ : Type*} [Fintype κ]
/-- Column neighborhood `Γ(X)` of `X` in the support graph of `A`. -/
noncomputable def neighborColFinset (A : Matrix ι κ ℝ) (X : Finset ι) : Finset κ :=
  @Finset.filter κ (fun j ↦ ∃ i ∈ X, A i j ≠ 0) (Classical.decPred _) Finset.univ
/-- Definitional equality for `neighborColFinset`. -/
theorem neighborColFinset_def (A : Matrix ι κ ℝ) (X : Finset ι) : neighborColFinset A X =
    @Finset.filter κ (fun j ↦ ∃ i ∈ X, A i j ≠ 0) (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `neighborColFinset`. -/
@[simp, grind =] theorem mem_neighborColFinset_iff {A : Matrix ι κ ℝ} {X : Finset ι} {j : κ} :
    j ∈ neighborColFinset A X ↔ ∃ i ∈ X, A i j ≠ 0 := by classical simp [neighborColFinset_def]
/-- The neighborhood of the empty row set is empty. -/
theorem neighborColFinset_empty (A : Matrix ι κ ℝ) : neighborColFinset A ∅ = ∅ := by ext j; simp
/-- `neighborColFinset A` is monotone with respect to row-subset inclusion. -/
theorem neighborColFinset_mono (A : Matrix ι κ ℝ) : Monotone (neighborColFinset A) :=
  fun _ _ hX _ hj ↦ let ⟨i, hi, hij⟩ := mem_neighborColFinset_iff.mp hj
    mem_neighborColFinset_iff.mpr ⟨i, hX hi, hij⟩
/-- `neighborColFinset A` distributes over binary unions of row subsets. -/
theorem neighborColFinset_union [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (X₁ X₂ : Finset ι) :
    neighborColFinset A (X₁ ∪ X₂) = neighborColFinset A X₁ ∪ neighborColFinset A X₂ := by
  ext j; simp [or_and_right, exists_or]
/-- `neighborColFinset A` of an intersection is contained in the intersection of neighborhoods. -/
theorem neighborColFinset_inter_subset [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (X₁ X₂ : Finset ι) :
    neighborColFinset A (X₁ ∩ X₂) ⊆ neighborColFinset A X₁ ∩ neighborColFinset A X₂ :=
  fun _ hj ↦ let ⟨i, hi, hij⟩ := mem_neighborColFinset_iff.mp hj
    let ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
    Finset.mem_inter.mpr
      ⟨mem_neighborColFinset_iff.mpr ⟨i, hi₁, hij⟩, mem_neighborColFinset_iff.mpr ⟨i, hi₂, hij⟩⟩
/-- When every column of `A` has strictly positive sum, `Γ(univ) = univ`. -/
theorem neighborColFinset_univ_of_col_pos [Fintype ι] {A : Matrix ι κ ℝ}
    (hA_col : ∀ j, 0 < ∑ i, A i j) : neighborColFinset A Finset.univ = Finset.univ := by
  ext j; simp only [mem_neighborColFinset_iff, Finset.mem_univ, true_and, iff_true]
  by_contra! hzero; exact (hA_col j).ne' (Finset.sum_eq_zero fun i _ ↦ hzero i)

/-- Non-adjacent column subset `[m] \ Γ(X)` consisting of columns vanishing on `X`. -/
noncomputable def nonadjColFinset (A : Matrix ι κ ℝ) (X : Finset ι) : Finset κ :=
  @Finset.filter κ (fun j ↦ ∀ i ∈ X, A i j = 0) (Classical.decPred _) Finset.univ
/-- Definitional equality for `nonadjColFinset`. -/
theorem nonadjColFinset_def (A : Matrix ι κ ℝ) (X : Finset ι) : nonadjColFinset A X =
    @Finset.filter κ (fun j ↦ ∀ i ∈ X, A i j = 0) (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `nonadjColFinset`. -/
@[simp, grind =] theorem mem_nonadjColFinset_iff {A : Matrix ι κ ℝ} {X : Finset ι} {j : κ} :
    j ∈ nonadjColFinset A X ↔ ∀ i ∈ X, A i j = 0 := by classical simp [nonadjColFinset_def]
/-- `j ∈ nonadjColFinset A X` iff `j ∉ neighborColFinset A X`. -/
theorem mem_nonadjColFinset_iff_notMem_neighborColFinset {A : Matrix ι κ ℝ} {X : Finset ι}
    {j : κ} : j ∈ nonadjColFinset A X ↔ j ∉ neighborColFinset A X := by simp
/-- `neighborColFinset A X` and `nonadjColFinset A X` are disjoint. -/
theorem disjoint_neighborColFinset_nonadjColFinset (A : Matrix ι κ ℝ) (X : Finset ι) :
    Disjoint (neighborColFinset A X) (nonadjColFinset A X) :=
  Finset.disjoint_right.mpr fun _ hj ↦ mem_nonadjColFinset_iff_notMem_neighborColFinset.mp hj
/-- `neighborColFinset A X` and `nonadjColFinset A X` partition `Finset.univ`. -/
theorem union_neighborColFinset_nonadjColFinset [DecidableEq κ] (A : Matrix ι κ ℝ)
    (X : Finset ι) : neighborColFinset A X ∪ nonadjColFinset A X = Finset.univ := by
  ext j; simp only [Finset.mem_union, mem_nonadjColFinset_iff_notMem_neighborColFinset,
    Finset.mem_univ, iff_true]; exact em _
/-- Partition of a column sum across `neighborColFinset A X` and `nonadjColFinset A X`. -/
theorem sum_neighborColFinset_add_sum_nonadjColFinset {M : Type*} [AddCommMonoid M]
    (A : Matrix ι κ ℝ) (X : Finset ι) (f : κ → M) :
    (∑ j ∈ neighborColFinset A X, f j) + ∑ j ∈ nonadjColFinset A X, f j = ∑ j, f j := by
  classical
  have h1 : neighborColFinset A X = Finset.univ.filter fun j ↦ ∃ i ∈ X, A i j ≠ 0 := by
    ext j; simp
  have h2 : nonadjColFinset A X = Finset.univ.filter fun j ↦ ¬∃ i ∈ X, A i j ≠ 0 := by ext j; simp
  rw [h1, h2]; exact Finset.sum_filter_add_sum_filter_not Finset.univ _ f
/-- `(X, Y)` is support-stable if and only if `Y ⊆ nonadjColFinset A X`. -/
theorem isSupportStable_iff_subset_nonadjColFinset {A : Matrix ι κ ℝ} {X : Finset ι}
    {Y : Finset κ} : IsSupportStable A X Y ↔ Y ⊆ nonadjColFinset A X := by
  rw [isSupportStable_iff, Finset.subset_iff]; simp_rw [mem_nonadjColFinset_iff]
  exact ⟨fun h j hj i hi ↦ h i hi j hj, fun h i hi j hj ↦ h hj i hi⟩
/-- `(X, nonadjColFinset A X)` is the maximum support-stable completion of `X`. -/
theorem isSupportStable_nonadjColFinset (A : Matrix ι κ ℝ) (X : Finset ι) :
    IsSupportStable A X (nonadjColFinset A X) :=
  isSupportStable_iff_subset_nonadjColFinset.mpr Finset.Subset.rfl
/-- `(X, Y)` is support-stable if and only if `Y` is disjoint from `neighborColFinset A X`. -/
theorem isSupportStable_iff_disjoint_neighborColFinset {A : Matrix ι κ ℝ} {X : Finset ι}
    {Y : Finset κ} : IsSupportStable A X Y ↔ Disjoint Y (neighborColFinset A X) := by
  rw [isSupportStable_iff_subset_nonadjColFinset, Finset.subset_iff, Finset.disjoint_left]
  simp_rw [mem_nonadjColFinset_iff_notMem_neighborColFinset]

/-- Column-weighted neighborhood function `X ↦ ∑ j ∈ Γ(X), c j`. -/
noncomputable def neighborColWeight (A : Matrix ι κ ℝ) (c : κ → ℝ) (X : Finset ι) : ℝ :=
  ∑ j ∈ neighborColFinset A X, c j
/-- Unapplied definitional equality for `neighborColWeight`. -/
theorem neighborColWeight_def (A : Matrix ι κ ℝ) (c : κ → ℝ) :
    neighborColWeight A c = fun X ↦ ∑ j ∈ neighborColFinset A X, c j := by rfl
/-- Evaluation of `neighborColWeight A c X`. -/
@[simp, grind =] theorem neighborColWeight_apply (A : Matrix ι κ ℝ) (c : κ → ℝ) (X : Finset ι) :
    neighborColWeight A c X = ∑ j ∈ neighborColFinset A X, c j := by rfl
/-- `neighborColWeight A c` vanishes on `∅`. -/
theorem neighborColWeight_empty (A : Matrix ι κ ℝ) (c : κ → ℝ) : neighborColWeight A c ∅ = 0 := by
  rw [neighborColWeight_apply, neighborColFinset_empty, Finset.sum_empty]
/-- When every column of `A` has positive sum, `neighborColWeight A c univ = ∑ j, c j`. -/
theorem neighborColWeight_univ_of_col_pos [Fintype ι] {A : Matrix ι κ ℝ}
    (hA_col : ∀ j, 0 < ∑ i, A i j) (c : κ → ℝ) : neighborColWeight A c Finset.univ = ∑ j, c j := by
  rw [neighborColWeight_apply, neighborColFinset_univ_of_col_pos hA_col]
/-- Complementary column-weight identity `c(Γ(X)) + c([m] \ Γ(X)) = C`. -/
theorem neighborColWeight_add_sum_nonadjColFinset (A : Matrix ι κ ℝ) (c : κ → ℝ)
    (X : Finset ι) : neighborColWeight A c X + ∑ j ∈ nonadjColFinset A X, c j = ∑ j, c j :=
  sum_neighborColFinset_add_sum_nonadjColFinset A X c
/-- For nonnegative column weights `c ≥ 0`, `X ↦ c(Γ(X))` is a polymatroid rank function. -/
theorem isPolymatroidFn_neighborColWeight [DecidableEq ι] (A : Matrix ι κ ℝ) {c : κ → ℝ}
    (hc : ∀ j, 0 ≤ c j) : IsPolymatroidFn (neighborColWeight A c) := by
  refine ⟨neighborColWeight_empty A c, fun X₁ X₂ hX ↦ ?_,
    (TauCeti.isSubmodular_def _).mpr fun X₁ X₂ ↦ ?_⟩
  · rw [neighborColWeight_apply, neighborColWeight_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (neighborColFinset_mono A hX) fun j _ _ ↦ hc j
  · classical
    change neighborColWeight A c (X₁ ∪ X₂) + neighborColWeight A c (X₁ ∩ X₂) ≤
      neighborColWeight A c X₁ + neighborColWeight A c X₂
    simp only [neighborColWeight_apply, neighborColFinset_union]
    have hinter := Finset.sum_le_sum_of_subset_of_nonneg (neighborColFinset_inter_subset A X₁ X₂)
      fun j _ _ ↦ hc j
    linarith [Finset.sum_union_inter (s₁ := neighborColFinset A X₁)
      (s₂ := neighborColFinset A X₂) (f := c)]
end NeighborhoodAPI

/-! ### Pinsker's inequality, Rothblum–Schneider theorems, and alternating KL minimization -/

/-- Unnormalized Pinsker inequality `‖p - q‖₁² / (2 ∑ i, p i) ≤ D(p ‖ q)`. -/
theorem pinsker_ineq {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, p i = ∑ i, q i) (hpos : 0 < ∑ i, p i)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    (∑ i, |p i - q i|) ^ 2 / (2 * ∑ i, p i) ≤ InformationTheory.discreteKLDiv p q := by
  rw [div_le_iff₀ (mul_pos zero_lt_two hpos), mul_comm]
  exact InformationTheory.sum_abs_sub_sq_le_two_mul_sum_mul_discreteKLDiv hp hq hsum hsupp
/-- Extended Pinsker inequality bounding `‖p - q‖₁ ^ 2` by `2 * (∑ i, p i) * B` from
`klDivWithTop p q ≤ ↑B`. -/
theorem pinsker_ineq_klDivWithTop {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, p i = ∑ i, q i)
    {B : ℝ} (hB : InformationTheory.klDivWithTop p q ≤ ↑B) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * (∑ i, p i) * B :=
  InformationTheory.sum_abs_sub_sq_le_of_klDivWithTop_le hp hq hsum hB

section ScalingAndAlternating
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Rothblum–Schneider characterization of approximate `(r, c)`-scalability. -/
theorem rothblum_schneider_approx {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    ApproxScalable A r c ↔ (∑ i, r i = ∑ j, c j) ∧ ∀ (X : Finset ι) (Y : Finset κ),
      IsSupportStable A X Y → ∑ i ∈ X, r i + ∑ j ∈ Y, c j ≤ ∑ j, c j := by
  simpa only [isSupportStable_iff] using
    approxScalable_iff_rothblumSchneider hA (fun i ↦ (hr i).le) (fun j ↦ (hc j).le)
/-- Rothblum–Schneider characterization of exact `(r, c)`-scalability. -/
theorem rothblum_schneider_exact {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    (∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P A u v ∧ HasMarginals P r c) ↔
      (∑ i, r i = ∑ j, c j) ∧
        (∀ (X : Finset ι) (Y : Finset κ), IsSupportStable A X Y →
          ∑ i ∈ X, r i + ∑ j ∈ Y, c j ≤ ∑ j, c j) ∧
        ∀ (X : Finset ι) (Y : Finset κ), IsSupportStable A X Y →
          ∑ i ∈ X, r i + ∑ j ∈ Y, c j = ∑ j, c j → ∀ i ∉ X, ∀ j ∉ Y, A i j = 0 := by
  have hbridge : (∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P A u v ∧ HasMarginals P r c) ↔
      ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        (∀ i, ∑ j, u i * A i j * v j = r i) ∧ ∀ j, ∑ i, u i * A i j * v j = c j :=
    ⟨fun ⟨P, u, v, hu, hv, hP, hPm⟩ ↦ by
      rw [isDiagonalScaling_def] at hP; rw [hasMarginals_def] at hPm
      exact ⟨u, v, hu, hv, fun i ↦ by simpa only [hP] using hPm.1 i,
        fun j ↦ by simpa only [hP] using hPm.2 j⟩,
      fun ⟨u, v, hu, hv, hrow, hcol⟩ ↦ ⟨of fun i j ↦ u i * A i j * v j, u, v, hu, hv,
        (isDiagonalScaling_def _ _ _ _).mpr fun _ _ ↦ rfl,
        (hasMarginals_def _ _ _).mpr ⟨hrow, hcol⟩⟩⟩
  rw [hbridge]; simpa only [isSupportStable_iff] using
    exists_sinkhorn_scaling_iff_rothblumSchneider hA (fun i ↦ (hr i).le) (fun j ↦ (hc j).le)
/-- Uniqueness of an exact `(r, c)`-scaling of a nonnegative matrix `A`. -/
theorem scaling_unique {A P₁ P₂ : Matrix ι κ ℝ} {u₁ u₂ : ι → ℝ} {v₁ v₂ : κ → ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ j, 0 < v₁ j)
    (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ j, 0 < v₂ j) (hP₁ : IsDiagonalScaling P₁ A u₁ v₁)
    (hP₂ : IsDiagonalScaling P₂ A u₂ v₂) (hm₁ : HasMarginals P₁ r c)
    (hm₂ : HasMarginals P₂ r c) : P₁ = P₂ :=
  hP₁.eq_of_hasMarginals_of_nonneg hP₂ hA hu₁ hv₁ hu₂ hv₂ hm₁ hm₂
/-- Column-normalization `C(M)` minimizes `D(M ‖ ·)` over `colMarginSlice A c`. -/
theorem alternating_col_min {A M : Matrix ι κ ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 < c j) (hM : M ∈ supportCone A) :
    IsLeast ((fun N ↦ extRelEntropy M N) '' colMarginSlice A c)
      (extRelEntropy M (colMargScale c M)) :=
  isLeast_extRelEntropy_image_colMarginSlice hA hA_col hc hM
/-- Unconditional row-slice minimum `inf_{M ∈ R} D(M ‖ N) = D(r ‖ N 1)` on `supportCone A`. -/
theorem alternating_row_inf {A N : Matrix ι κ ℝ} {r : ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A) :
    IsLeast ((fun M ↦ extRelEntropy M N) '' rowMarginSlice A r)
      (InformationTheory.klDivWithTop r (fun i ↦ ∑ j, N i j)) :=
  isLeast_extRelEntropy_image_rowMarginSlice hA hA_row hr hN
/-- `R(N)` attains `inf_{M ∈ R} D(M ‖ N)` iff all row sums of `N` are strictly positive. -/
theorem alternating_row_min_iff {A N : Matrix ι κ ℝ} {r : ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A) :
    IsLeast ((fun M ↦ extRelEntropy M N) '' rowMarginSlice A r)
        (extRelEntropy (rowMargScale r N) N) ↔ ∀ i, 0 < ∑ j, N i j :=
  isLeast_extRelEntropy_image_rowMarginSlice_rowMargScale_iff hA hA_row hr hN
/-- The Sinkhorn limit `(M*, N*)` of `Matrix.sinkhornPair A r c` along `Filter.atTop`. -/
noncomputable def sinkhornLimit (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Matrix ι κ ℝ × Matrix ι κ ℝ := limUnder atTop (sinkhornPair A r c)
/-- Definitional equality for `sinkhornLimit`. -/
theorem sinkhornLimit_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    sinkhornLimit A r c = limUnder atTop (sinkhornPair A r c) := by rfl
/-- Under exact `(r, c)`-scalability with `(r, c)`-scaling `P_star`, `sinkhornLimit` equals
`(P_star, P_star)`. -/
theorem bregman_sinkhorn_knopp_exact {A P_star : Matrix ι κ ℝ} {r u : ι → ℝ} {c v : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hP : IsDiagonalScaling P_star A u v) (hPm : HasMarginals P_star r c) :
    (sinkhornLimit A r c).1 = P_star ∧ (sinkhornLimit A r c).2 = P_star := by
  obtain ⟨ht1, ht2⟩ := hP.tendsto_sinkhornPair hA hr hc hu hv hPm
  have heq : sinkhornLimit A r c = (P_star, P_star) := (ht1.prodMk_nhds ht2).limUnder_eq
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
end ScalingAndAlternating

/-! ### Five-point inequalities, sublinear rate, and properties of `sinkhornLimit` -/

section SinkhornStanding
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A M N M_star N_star : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA hA_row hA_col hr hc

/-- Csiszár–Tusnády three-point identity in `extRelEntropy` for `M ∈ rowMarginSlice A r`. -/
theorem three_point_property (hM : M ∈ rowMarginSlice A r) (k : ℕ) :
    extRelEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 +
        extRelEntropy M (sinkhornPair A r c k).1 = extRelEntropy M (sinkhornPair A r c k).2 :=
  extRelEntropy_sinkhornPair_add_extRelEntropy hA hA_row hA_col hr hc hM k
/-- Csiszár–Tusnády three-point identity in finite `Matrix.relEntropy`. -/
theorem three_point_property_relEntropy (hM : M ∈ rowMarginSlice A r) (k : ℕ) :
    relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 +
        relEntropy M (sinkhornPair A r c k).1 = relEntropy M (sinkhornPair A r c k).2 :=
  relEntropy_sinkhornPair_add_relEntropy hA hA_row hA_col hr hc hM k
/-- Csiszár–Tusnády four-point inequality in `extRelEntropy`. -/
theorem four_point_property (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    extRelEntropy M (sinkhornPair A r c (k + 1)).2 ≤
      extRelEntropy M (sinkhornPair A r c k).1 + extRelEntropy M N :=
  extRelEntropy_sinkhornPair_succ_snd_le hA hA_row hA_col hr hc hM hN k
/-- Csiszár–Tusnády four-point inequality in finite `Matrix.relEntropy`. -/
theorem four_point_property_relEntropy (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c)
    (hMN : ∀ i j, N i j = 0 → M i j = 0) (k : ℕ) :
    relEntropy M (sinkhornPair A r c (k + 1)).2 ≤
      relEntropy M (sinkhornPair A r c k).1 + relEntropy M N :=
  relEntropy_sinkhornPair_succ_snd_le hA hA_row hA_col hr hc hM hN hMN k
/-- Csiszár–Tusnády five-point inequality in `extRelEntropy`. -/
theorem five_point_property (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    extRelEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 +
        extRelEntropy M (sinkhornPair A r c (k + 1)).2 ≤
      extRelEntropy M N + extRelEntropy M (sinkhornPair A r c k).2 :=
  extRelEntropy_sinkhornPair_add_succ_snd_le hA hA_row hA_col hr hc hM hN k
/-- Csiszár–Tusnády five-point inequality in finite `Matrix.relEntropy`. -/
theorem five_point_property_relEntropy (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c)
    (hMN : ∀ i j, N i j = 0 → M i j = 0) (k : ℕ) :
    relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 +
        relEntropy M (sinkhornPair A r c (k + 1)).2 ≤
      relEntropy M N + relEntropy M (sinkhornPair A r c k).2 :=
  relEntropy_sinkhornPair_add_succ_snd_le hA hA_row hA_col hr hc hM hN hMN k
/-- Monotonicity of the Sinkhorn pair objective `k ↦ D(M_k ‖ N_k)`. -/
theorem antitone_relEntropy_sinkhorn :
    Antitone fun k ↦ relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2 :=
  antitone_relEntropy_sinkhornPair hA hA_row hA_col hr hc
/-- Sublinear `O(1 / ℓ)` decay `D(M_ℓ ‖ N_ℓ) - D(M* ‖ N*) ≤ D(M* ‖ N_0) / ℓ` when `C ≤ R`. -/
theorem sublinear_rate_of_sum_le (hsum : ∑ j, c j ≤ ∑ i, r i)
    (hM_star : M_star ∈ rowMarginSlice A r) (hN_star : N_star ∈ colMarginSlice A c)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (M_star, N_star)) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    relEntropy (sinkhornPair A r c ℓ).1 (sinkhornPair A r c ℓ).2 - relEntropy M_star N_star ≤
      relEntropy M_star (sinkhornPair A r c 0).2 / (ℓ : ℝ) :=
  relEntropy_sinkhornPair_sub_le_div_of_sum_le hA hA_row hA_col hr hc hsum hM_star hN_star hmin hℓ
/-- Unconditional `O(1 / ℓ)` decay `D(M_ℓ ‖ N_ℓ) - D(M* ‖ N*) ≤ (D(M* ‖ N_0) + C - R) / ℓ`. -/
theorem sublinear_rate_unconditional (hM_star : M_star ∈ rowMarginSlice A r)
    (hN_star : N_star ∈ colMarginSlice A c)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (M_star, N_star)) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    relEntropy (sinkhornPair A r c ℓ).1 (sinkhornPair A r c ℓ).2 - relEntropy M_star N_star ≤
      (relEntropy M_star (sinkhornPair A r c 0).2 + ∑ j, c j - ∑ i, r i) / (ℓ : ℝ) :=
  relEntropy_sinkhornPair_sub_le_div_of_isMinOn hA hA_row hA_col hr hc hM_star hN_star hmin hℓ

private lemma sinkhornLimit_spec :
    sinkhornLimit A r c ∈ rowMarginSlice A r ×ˢ colMarginSlice A c ∧
      IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
        (rowMarginSlice A r ×ˢ colMarginSlice A c) (sinkhornLimit A r c) ∧
      Tendsto (sinkhornPair A r c) atTop (𝓝 (sinkhornLimit A r c)) ∧
      Tendsto (fun k ↦ relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2) atTop
        (𝓝 (relEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2)) := by
  obtain ⟨MN, hmem, hmin, htend, hobj⟩ :=
    exists_isMinOn_and_tendsto_sinkhornPair hA hA_row hA_col hr hc
  have heq : sinkhornLimit A r c = MN := htend.limUnder_eq
  rw [heq]; exact ⟨hmem, hmin, htend, hobj⟩

/-- Convergence of the Sinkhorn pair sequence `(M_k, N_k)` to `sinkhornLimit A r c`. -/
theorem tendsto_sinkhornPair_sinkhornLimit :
    Tendsto (sinkhornPair A r c) atTop (𝓝 (sinkhornLimit A r c)) :=
  (sinkhornLimit_spec hA hA_row hA_col hr hc).2.2.1
/-- Convergence of the row-normalized iterates `M_k` to `(sinkhornLimit A r c).1`. -/
theorem tendsto_sinkhornPair_fst :
    Tendsto (fun k ↦ (sinkhornPair A r c k).1) atTop (𝓝 (sinkhornLimit A r c).1) :=
  continuous_fst.continuousAt.tendsto.comp
    (tendsto_sinkhornPair_sinkhornLimit hA hA_row hA_col hr hc)
/-- Convergence of the column-normalized iterates `N_k` to `(sinkhornLimit A r c).2`. -/
theorem tendsto_sinkhornPair_snd :
    Tendsto (fun k ↦ (sinkhornPair A r c k).2) atTop (𝓝 (sinkhornLimit A r c).2) :=
  continuous_snd.continuousAt.tendsto.comp
    (tendsto_sinkhornPair_sinkhornLimit hA hA_row hA_col hr hc)
/-- `sinkhornLimit A r c` belongs to `rowMarginSlice A r ×ˢ colMarginSlice A c`. -/
theorem sinkhornLimit_mem_prod : sinkhornLimit A r c ∈ rowMarginSlice A r ×ˢ colMarginSlice A c :=
  (sinkhornLimit_spec hA hA_row hA_col hr hc).1
/-- The first component `M*` of `sinkhornLimit A r c` lies in `rowMarginSlice A r`. -/
theorem sinkhornLimit_fst_mem_rowMarginSlice : (sinkhornLimit A r c).1 ∈ rowMarginSlice A r :=
  (sinkhornLimit_mem_prod hA hA_row hA_col hr hc).1
/-- The second component `N*` of `sinkhornLimit A r c` lies in `colMarginSlice A c`. -/
theorem sinkhornLimit_snd_mem_colMarginSlice : (sinkhornLimit A r c).2 ∈ colMarginSlice A c :=
  (sinkhornLimit_mem_prod hA hA_row hA_col hr hc).2
/-- `sinkhornLimit A r c` minimizes `extRelEntropy` on `rowMarginSlice A r ×ˢ colMarginSlice A c`.
-/
theorem isMinOn_extRelEntropy_sinkhornLimit :
    IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (sinkhornLimit A r c) :=
  (sinkhornLimit_spec hA hA_row hA_col hr hc).2.1
/-- Convergence of `D(M_k ‖ N_k)` to `D(M* ‖ N*)` at `sinkhornLimit A r c`. -/
theorem tendsto_relEntropy_sinkhornPair :
    Tendsto (fun k ↦ relEntropy (sinkhornPair A r c k).1 (sinkhornPair A r c k).2) atTop
      (𝓝 (relEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2)) :=
  (sinkhornLimit_spec hA hA_row hA_col hr hc).2.2.2

private lemma sinkhornLimit_fixedPoint :
    extRelEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2 ≠ ⊤ ∧
      (∀ i j, (sinkhornLimit A r c).1 i j = 0 ↔ (sinkhornLimit A r c).2 i j = 0) ∧
      (∀ i, 0 < ∑ j, (sinkhornLimit A r c).2 i j) ∧ (∀ j, 0 < ∑ i, (sinkhornLimit A r c).1 i j) ∧
      (sinkhornLimit A r c).2 = colMargScale c (sinkhornLimit A r c).1 ∧
      (sinkhornLimit A r c).1 = rowMargScale r (sinkhornLimit A r c).2 :=
  eq_zero_iff_and_scale_eq_of_isMinOn_extRelEntropy_prod hA hA_row hA_col hr hc
    (sinkhornLimit_fst_mem_rowMarginSlice hA hA_row hA_col hr hc)
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)
    (isMinOn_extRelEntropy_sinkhornLimit hA hA_row hA_col hr hc)
/-- Extended relative entropy at `sinkhornLimit A r c` equals `↑(Matrix.relEntropy ...)`. -/
theorem extRelEntropy_sinkhornLimit_eq_relEntropy :
    extRelEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2 =
      ↑(relEntropy (sinkhornLimit A r c).1 (sinkhornLimit A r c).2) :=
  extRelEntropy_eq_relEntropy
    ((extRelEntropy_ne_top_iff _ _).mp (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).1)
/-- The two components `(M*, N*)` of `sinkhornLimit A r c` have identical zero patterns. -/
theorem sinkhornLimit_eq_zero_iff (i : ι) (j : κ) :
    (sinkhornLimit A r c).1 i j = 0 ↔ (sinkhornLimit A r c).2 i j = 0 :=
  (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).2.1 i j
/-- Each row `i` of `(sinkhornLimit A r c).1` sums to `r i`. -/
theorem sum_sinkhornLimit_fst_row (i : ι) : ∑ j, (sinkhornLimit A r c).1 i j = r i :=
  (mem_rowMarginSlice_iff.mp (sinkhornLimit_fst_mem_rowMarginSlice hA hA_row hA_col hr hc)).2 i
/-- Each column `j` of `(sinkhornLimit A r c).2` sums to `c j`. -/
theorem sum_sinkhornLimit_snd_col (j : κ) : ∑ i, (sinkhornLimit A r c).2 i j = c j :=
  (mem_colMarginSlice_iff.mp (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).2 j
/-- Every row sum of `(sinkhornLimit A r c).2` is strictly positive. -/
theorem sum_sinkhornLimit_snd_row_pos (i : ι) : 0 < ∑ j, (sinkhornLimit A r c).2 i j :=
  (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).2.2.1 i
/-- Every column sum of `(sinkhornLimit A r c).1` is strictly positive. -/
theorem sum_sinkhornLimit_fst_col_pos (j : κ) : 0 < ∑ i, (sinkhornLimit A r c).1 i j :=
  (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).2.2.2.1 j
/-- Row fixed-point equation `M* = R(N*)` for `sinkhornLimit A r c`. -/
theorem sinkhornLimit_fst_eq_rowMargScale :
    (sinkhornLimit A r c).1 = rowMargScale r (sinkhornLimit A r c).2 :=
  (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).2.2.2.2.2
/-- Column fixed-point equation `N* = C(M*)` for `sinkhornLimit A r c`. -/
theorem sinkhornLimit_snd_eq_colMargScale :
    (sinkhornLimit A r c).2 = colMargScale c (sinkhornLimit A r c).1 :=
  (sinkhornLimit_fixedPoint hA hA_row hA_col hr hc).2.2.2.2.1
/-- Under approximate `(r, c)`-scalability, `M* = N*` belongs to
`rowMarginSlice A r ∩ colMarginSlice A c` and uniquely minimizes `D(· ‖ A)` on that intersection.
-/
theorem bregman_sinkhorn_knopp_approx (happrox : ApproxScalable A r c) :
    (sinkhornLimit A r c).1 = (sinkhornLimit A r c).2 ∧
      (sinkhornLimit A r c).1 ∈ rowMarginSlice A r ∩ colMarginSlice A c ∧
      IsMinOn (fun M ↦ relEntropy M A) (rowMarginSlice A r ∩ colMarginSlice A c)
        (sinkhornLimit A r c).1 ∧
      ∀ Q ∈ rowMarginSlice A r ∩ colMarginSlice A c,
        IsMinOn (fun M ↦ relEntropy M A) (rowMarginSlice A r ∩ colMarginSlice A c) Q →
          Q = (sinkhornLimit A r c).1 := by
  obtain ⟨P_star, ⟨hP_mem, hP_min, ht1, ht2, _⟩, _⟩ :=
    exists_unique_isMinOn_and_tendsto_sinkhornPair_of_approxScalable hA hA_row hA_col hr hc happrox
  have h1 := tendsto_nhds_unique (tendsto_sinkhornPair_fst hA hA_row hA_col hr hc) ht1
  have h2 := tendsto_nhds_unique (tendsto_sinkhornPair_snd hA hA_row hA_col hr hc) ht2
  obtain ⟨_, _, huniq⟩ := exists_unique_relEntropy_minOn_inter ⟨P_star, hP_mem⟩
  rw [h1, h2]; exact ⟨rfl, hP_mem, isMinOn_iff.mpr hP_min, fun Q hQ hQmin ↦
    (huniq Q ⟨hQ, isMinOn_iff.mp hQmin⟩).trans (huniq P_star ⟨hP_mem, hP_min⟩).symm⟩
end SinkhornStanding

/-! ### `ℓ₁` marginal lower bound via support-stable pairs -/

/-- Lower bound on the `ℓ₁` marginal error of a diagonal scaling `Atilde` in terms of any
support-stable pair `(X, Y)`. -/
theorem l1_marginals_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A Atilde : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hA : ∀ i j, 0 ≤ A i j)
    (hscale : IsDiagonalScaling Atilde A x y)
    {X : Finset ι} {Y : Finset κ} (hXY : IsSupportStable A X Y) :
    2 * ∑ i ∈ X, r i + 2 * ∑ j ∈ Y, c j - (∑ i, r i + ∑ j, c j) ≤
      (∑ i, |∑ j, Atilde i j - r i|) + ∑ j, |∑ i, Atilde i j - c j| := by
  classical
  rw [isDiagonalScaling_def] at hscale
  rw [isSupportStable_iff] at hXY
  have hAtilde_nn : ∀ i j, 0 ≤ Atilde i j := fun i j ↦ by
    rw [hscale i j]
    exact mul_nonneg (mul_nonneg (hx i) (hA i j)) (hy j)
  have hAtilde_zero : ∀ i ∈ X, ∀ j ∈ Y, Atilde i j = 0 := fun i hi j hj ↦ by
    rw [hscale i j, hXY i hi j hj, mul_zero, zero_mul]
  have hp_le : ∑ i ∈ X, ∑ j, Atilde i j ≤ ∑ j ∈ Finset.univ \ Y, ∑ i, Atilde i j := by
    calc
      ∑ i ∈ X, ∑ j, Atilde i j
          = ∑ i ∈ X, ((∑ j ∈ Finset.univ \ Y, Atilde i j) + ∑ j ∈ Y, Atilde i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sdiff (Finset.subset_univ Y)]
      _ = ∑ i ∈ X, ∑ j ∈ Finset.univ \ Y, Atilde i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_zero (fun j hj ↦ hAtilde_zero i hi j hj), add_zero]
      _ = ∑ j ∈ Finset.univ \ Y, ∑ i ∈ X, Atilde i j := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.univ \ Y, ∑ i, Atilde i j :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
          fun i _ _ ↦ hAtilde_nn i j
  have hq_le : ∑ j ∈ Y, ∑ i, Atilde i j ≤ ∑ i ∈ Finset.univ \ X, ∑ j, Atilde i j := by
    calc
      ∑ j ∈ Y, ∑ i, Atilde i j
          = ∑ j ∈ Y, ((∑ i ∈ Finset.univ \ X, Atilde i j) + ∑ i ∈ X, Atilde i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sdiff (Finset.subset_univ X)]
      _ = ∑ j ∈ Y, ∑ i ∈ Finset.univ \ X, Atilde i j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_zero (fun i hi ↦ hAtilde_zero i hi j hj), add_zero]
      _ = ∑ i ∈ Finset.univ \ X, ∑ j ∈ Y, Atilde i j := Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.univ \ X, ∑ j, Atilde i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
          fun j _ _ ↦ hAtilde_nn i j
  have hp_X : (∑ i ∈ X, r i) - ∑ i ∈ X, ∑ j, Atilde i j ≤ ∑ i ∈ X, |∑ j, Atilde i j - r i| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  have hp_compl :
      (∑ i ∈ Finset.univ \ X, ∑ j, Atilde i j) - ∑ i ∈ Finset.univ \ X, r i ≤
        ∑ i ∈ Finset.univ \ X, |∑ j, Atilde i j - r i| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ le_abs_self ((∑ j, Atilde i j) - r i)
  have hq_compl :
      (∑ j ∈ Finset.univ \ Y, ∑ i, Atilde i j) - ∑ j ∈ Finset.univ \ Y, c j ≤
        ∑ j ∈ Finset.univ \ Y, |∑ i, Atilde i j - c j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ le_abs_self ((∑ i, Atilde i j) - c j)
  have hq_Y : (∑ j ∈ Y, c j) - ∑ j ∈ Y, ∑ i, Atilde i j ≤ ∑ j ∈ Y, |∑ i, Atilde i j - c j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  have hR_split : (∑ i ∈ Finset.univ \ X, r i) + ∑ i ∈ X, r i = ∑ i, r i :=
    Finset.sum_sdiff (Finset.subset_univ X)
  have hC_split : (∑ j ∈ Finset.univ \ Y, c j) + ∑ j ∈ Y, c j = ∑ j, c j :=
    Finset.sum_sdiff (Finset.subset_univ Y)
  have hp_split :
      (∑ i ∈ Finset.univ \ X, |∑ j, Atilde i j - r i|) + ∑ i ∈ X, |∑ j, Atilde i j - r i| =
        ∑ i, |∑ j, Atilde i j - r i| :=
    Finset.sum_sdiff (Finset.subset_univ X)
  have hq_split :
      (∑ j ∈ Finset.univ \ Y, |∑ i, Atilde i j - c j|) + ∑ j ∈ Y, |∑ i, Atilde i j - c j| =
        ∑ j, |∑ i, Atilde i j - c j| :=
    Finset.sum_sdiff (Finset.subset_univ Y)
  linarith
/-- Half-sum form of the `ℓ₁` marginal error lower bound for any support-stable pair
`(X, Y)`. -/
theorem l1_marginals_lower_bound_half {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A Atilde : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hA : ∀ i j, 0 ≤ A i j)
    (hscale : IsDiagonalScaling Atilde A x y)
    {X : Finset ι} {Y : Finset κ} (hXY : IsSupportStable A X Y) :
    2 * (∑ i ∈ X, r i + ∑ j ∈ Y, c j - (∑ i, r i + ∑ j, c j) / 2) ≤
      (∑ i, |∑ j, Atilde i j - r i|) + ∑ j, |∑ i, Atilde i j - c j| := by
  calc
    2 * (∑ i ∈ X, r i + ∑ j ∈ Y, c j - (∑ i, r i + ∑ j, c j) / 2)
        = 2 * ∑ i ∈ X, r i + 2 * ∑ j ∈ Y, c j - (∑ i, r i + ∑ j, c j) := by ring
    _ ≤ (∑ i, |∑ j, Atilde i j - r i|) + ∑ j, |∑ i, Atilde i j - c j| :=
      l1_marginals_lower_bound hx hy hA hscale hXY
/-- Supremum lower bound on the `ℓ₁` marginal error of a diagonal scaling `Atilde` over all
support-stable pairs `(X, Y)`. -/
theorem l1_marginals_ciSup_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A Atilde : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hA : ∀ i j, 0 ≤ A i j)
    (hscale : IsDiagonalScaling Atilde A x y) :
    2 * ((⨆ p : {p : Finset ι × Finset κ // IsSupportStable A p.1 p.2},
        ∑ i ∈ p.1.1, r i + ∑ j ∈ p.1.2, c j) - (∑ i, r i + ∑ j, c j) / 2) ≤
      (∑ i, |∑ j, Atilde i j - r i|) + ∑ j, |∑ i, Atilde i j - c j| := by
  have : Nonempty {p : Finset ι × Finset κ // IsSupportStable A p.1 p.2} :=
    ⟨⟨(∅, ∅), isSupportStable_empty_left A ∅⟩⟩
  have hsup :
      (⨆ p : {p : Finset ι × Finset κ // IsSupportStable A p.1 p.2},
        ∑ i ∈ p.1.1, r i + ∑ j ∈ p.1.2, c j) ≤
        ((∑ i, |∑ j, Atilde i j - r i|) + ∑ j, |∑ i, Atilde i j - c j|) / 2 +
          (∑ i, r i + ∑ j, c j) / 2 := by
    refine ciSup_le fun p ↦ ?_
    linarith [l1_marginals_lower_bound_half (r := r) (c := c) hx hy hA hscale p.2]
  linarith

/-! ### Boundary counterexample on `Fin 2 × Fin 2` -/

/-- On `Fin 2 × Fin 2`, `[[1, 1], [0, 1]]` with `r = c = (1, 1)` is approximately scalable with
positive row and column sums, yet `(sinkhornLimit A r c).1` is not an exact diagonal scaling. -/
theorem approxScalable_not_exact_sinkhornLimit_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i ≤ j then 1 else 0
    let r : Fin 2 → ℝ := fun _ ↦ 1; let c : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < ∑ j, A i j) ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ApproxScalable A r c ∧
      ¬ ∃ (u v : Fin 2 → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
          IsDiagonalScaling (sinkhornLimit A r c).1 A u v := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i ≤ j then 1 else 0
  let r : Fin 2 → ℝ := fun _ ↦ 1; let c : Fin 2 → ℝ := fun _ ↦ 1
  have hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ by
    simp only [A, of_apply]; split_ifs <;> norm_num
  have hA_row : ∀ i, 0 < ∑ j, A i j := fun i ↦ by
    rw [Fin.sum_univ_two]; fin_cases i <;> norm_num [A]
  have hA_col : ∀ j, 0 < ∑ i, A i j := fun j ↦ by
    rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [A]
  have hr : ∀ i, 0 < r i := fun _ ↦ zero_lt_one; have hc : ∀ j, 0 < c j := fun _ ↦ zero_lt_one
  have happrox : ApproxScalable A r c := approxScalable_upperTri_fin_two
  refine ⟨hA, hA_row, hA_col, hr, hc, happrox, fun ⟨u, v, hu, hv, hscale⟩ ↦ ?_⟩
  have hmarg := (mem_rowMarginSlice_inter_colMarginSlice_iff.mp
    (bregman_sinkhorn_knopp_approx hA hA_row hA_col hr hc happrox).2.1).2
  rw [isDiagonalScaling_def] at hscale; rw [hasMarginals_def] at hmarg
  exact not_exists_sinkhorn_scaling_upperTri_fin_two ⟨u, v, hu, hv,
    fun i ↦ (Finset.sum_congr rfl fun j _ ↦ (hscale i j).symm).trans (hmarg.1 i),
    fun j ↦ (Finset.sum_congr rfl fun i _ ↦ (hscale i j).symm).trans (hmarg.2 j)⟩

end Papers.arxiv_2204_07425
