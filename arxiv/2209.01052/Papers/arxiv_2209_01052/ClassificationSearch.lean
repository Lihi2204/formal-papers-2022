module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Allen Holder, "Classifying
   with Uncertain Data Envelopment Analysis", arXiv:2209.01052 (v1),
   https://arxiv.org/abs/2209.01052v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01052.Classification

/-!
# Adapted $p$-Median Initialization and Single-Object-Move Local Search

This module formalizes the initialization pseudometric, the adapted $p$-median binary integer
program (together with disproof of literal $\{1, \dots, S\}$ indexing and exact equivalence and
attainment for the repaired formulation over the object set), and finite termination of
single-object-move neighborhood descent under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01052.initObjectRadius`, `Papers.arxiv_2209_01052.initDistance`:
  whole-collection single-object proximity radius and pseudometric on objects.
- `Papers.arxiv_2209_01052.uniqueSizes`, `Papers.arxiv_2209_01052.sizeMult`,
  `Papers.arxiv_2209_01052.IsLiteralSPMedianFeasible`,
  `Papers.arxiv_2209_01052.not_isLiteralSPMedianFeasible_of_sum_gt`,
  `Papers.arxiv_2209_01052.not_isLiteralSPMedianFeasible_example_2_2_26`: literal
  $\{1, \dots, S\}$-indexed adapted $p$-median program and infeasibility proof when
  $\sum_{q=1}^S p_q > S$.
- `Papers.arxiv_2209_01052.IsAdaptedPMedianFeasible`,
  `Papers.arxiv_2209_01052.adaptedPMedianObj`,
  `Papers.arxiv_2209_01052.partitionOfAdaptedPMedian`,
  `Papers.arxiv_2209_01052.partitionOfAdaptedPMedian_spec`,
  `Papers.arxiv_2209_01052.exists_isAdaptedPMedianFeasible_of_finpartition`,
  `Papers.arxiv_2209_01052.exists_finpartition_of_card_multiset`,
  `Papers.arxiv_2209_01052.exists_isLeast_adaptedPMedianObj`: repaired adapted $p$-median
  integer program over `O`, exact partition correspondence, and global attainment.
- `Papers.arxiv_2209_01052.moveObjectParts`, `Papers.arxiv_2209_01052.moveObjectFinpartition`,
  `Papers.arxiv_2209_01052.IsNeighborClassification`,
  `Papers.arxiv_2209_01052.neighborClassifications`,
  `Papers.arxiv_2209_01052.IsLocalMinClassification`,
  `Papers.arxiv_2209_01052.IsSteepestNeighborStep`,
  `Papers.arxiv_2209_01052.exists_isLeast_neighborClassificationProximity`,
  `Papers.arxiv_2209_01052.strict_neighbor_descent_len_lt_stirling`,
  `Papers.arxiv_2209_01052.exists_strict_neighbor_descent_to_localMin`,
  `Papers.arxiv_2209_01052.exists_steepest_neighbor_descent_to_localMin`: single-object
  reassignment neighborhood structure, steepest-descent neighbor selection, and Stirling-bounded
  finite termination at a local minimum.

## Source correspondence

- Section 4 (`Classifying_with_Uncertain_Data_Envelopment.tex:790–844`): `initObjectRadius`,
  `initDistance`, `uniqueSizes`, `sizeMult`, `IsLiteralSPMedianFeasible`,
  `not_isLiteralSPMedianFeasible_of_sum_gt`, `IsAdaptedPMedianFeasible`, `adaptedPMedianObj`,
  `partitionOfAdaptedPMedian`, `partitionOfAdaptedPMedian_spec`,
  `exists_isAdaptedPMedianFeasible_of_finpartition`, `exists_isLeast_adaptedPMedianObj`.
- Section 4, single-object-move neighborhood search (Eq. (10), lines 853–879):
  `moveObjectParts`, `moveObjectFinpartition`, `IsNeighborClassification`,
  `neighborClassifications`, `IsLocalMinClassification`, `IsSteepestNeighborStep`,
  `exists_isLeast_neighborClassificationProximity`,
  `strict_neighbor_descent_len_lt_stirling`, `exists_strict_neighbor_descent_to_localMin`,
  `exists_steepest_neighbor_descent_to_localMin`.

## Formalization Notes

- In `arXiv:2209.01052v1`, Section 4 (`Classifying_with_Uncertain_Data_Envelopment.tex:840`), the
  adapted $p$-median binary integer program (lines 823–838) states that $i$ and $j$ index over
  $\{1, 2, \dots, S\}$. Summing $\sum_j \zeta_{ij} = 1$ over $i \in \{1, \dots, S\}$ yields
  $\sum_{i,j} \zeta_{ij} = S$, whereas summing $\sum_i \zeta_{ij} = \sum_k p'_k \omega_{jk}$ and
  $\sum_j \omega_{jk} = |\{q : p_q = p'_k\}|$ yields $\sum_{i,j} \zeta_{ij} = \sum_{q=1}^S p_q$.
  Whenever $\sum_{q=1}^S p_q > S$ (including the paper's example $(p_1, p_2, p_3) = (2, 2, 26)$
  with $S = 3$ on line 821), the literal system over $\{1, \dots, S\}$ is infeasible
  (`not_isLiteralSPMedianFeasible_of_sum_gt`, `not_isLiteralSPMedianFeasible_example_2_2_26`).
  Indexing $i$ and $j$ over the $T$ objects of $\mathcal{O}$ (`IsAdaptedPMedianFeasible`) restores
  exact correspondence with size-constrained $S$-partitions of $\mathcal{O}$ (under the
  standing nonempty-category condition `∀ q, 1 ≤ p q`).
-/

public section

namespace Papers.arxiv_2209_01052

/-! ### Initialization distance and adapted $p$-median binary integer program -/

/-- Single-object proximity radius $\|\sigma^t\|_2$ of object `t : ↥O` evaluated relative to the
entire collection `O` (`\mathcal{C} = \{\mathcal{O}\}`). -/
@[nolint defsWithUnderscore]
noncomputable def initObjectRadius {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t : ↥O) : ℝ :=
  singleObjectProximity (subInputs X O) (subOutputs Y O) (subUncertainty G O) t

/-- Definitional unfolding of `initObjectRadius`. -/
theorem initObjectRadius_def {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t : ↥O) :
    initObjectRadius X Y G O t =
      singleObjectProximity (subInputs X O) (subOutputs Y O) (subUncertainty G O) t := by rfl

/-- Initialization pseudometric $d(t_1, t_2) = |\|\sigma^{t_1}\|_2 - \|\sigma^{t_2}\|_2|$
between two objects `t₁, t₂ : ↥O` evaluated relative to the entire collection `O`. -/
@[nolint defsWithUnderscore]
noncomputable def initDistance {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t₁ t₂ : ↥O) : ℝ :=
  |initObjectRadius X Y G O t₁ - initObjectRadius X Y G O t₂|

/-- Definitional unfolding of `initDistance`. -/
theorem initDistance_def {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t₁ t₂ : ↥O) :
    initDistance X Y G O t₁ t₂ =
      |initObjectRadius X Y G O t₁ - initObjectRadius X Y G O t₂| := by rfl

/-- Nonnegativity of `initDistance`. -/
theorem initDistance_nonneg {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t₁ t₂ : ↥O) :
    0 ≤ initDistance X Y G O t₁ t₂ :=
  abs_nonneg _

/-- Zero self-distance for `initDistance`. -/
@[simp, grind =] theorem initDistance_self {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t : ↥O) :
    initDistance X Y G O t t = 0 := by
  simp [initDistance_def]

/-- Symmetry of `initDistance`. -/
theorem initDistance_symm {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t₁ t₂ : ↥O) :
    initDistance X Y G O t₁ t₂ = initDistance X Y G O t₂ t₁ :=
  abs_sub_comm _ _

/-- Triangle inequality for `initDistance`. -/
theorem initDistance_triangle {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (O : Finset Obj) (t₁ t₂ t₃ : ↥O) :
    initDistance X Y G O t₁ t₃ ≤ initDistance X Y G O t₁ t₂ + initDistance X Y G O t₂ t₃ :=
  abs_sub_le _ _ _

/-- Distinct category sizes `(p'₁, …, p'_{S'})` extracted from a target size tuple
`p : Fin S → ℕ`. -/
@[nolint defsWithUnderscore]
def uniqueSizes {S : ℕ} (p : Fin S → ℕ) : Finset ℕ :=
  Finset.univ.image p

/-- Definitional unfolding of `uniqueSizes`. -/
theorem uniqueSizes_def {S : ℕ} (p : Fin S → ℕ) :
    uniqueSizes p = Finset.univ.image p := by rfl

/-- Multiplicity `|{q : Fin S | p q = u}|` of a target category size `u` in `p : Fin S → ℕ`. -/
@[nolint defsWithUnderscore]
def sizeMult {S : ℕ} (p : Fin S → ℕ) (u : ℕ) : ℕ :=
  (Finset.univ.filter fun q : Fin S ↦ p q = u).card

/-- Definitional unfolding of `sizeMult`. -/
theorem sizeMult_def {S : ℕ} (p : Fin S → ℕ) (u : ℕ) :
    sizeMult p u = (Finset.univ.filter fun q : Fin S ↦ p q = u).card := by rfl

private lemma sum_uniqueSizes_mul_sizeMult {S : ℕ} (p : Fin S → ℕ) :
    (∑ k : ↥(uniqueSizes p), k.1 * sizeMult p k.1) = ∑ q : Fin S, p q := by
  have hpart : (∑ k ∈ uniqueSizes p, k * sizeMult p k) = ∑ q : Fin S, p q := by
    rw [uniqueSizes_def, ← Finset.sum_fiberwise_of_maps_to (f := p)
      (fun _ _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ _))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      calc k * sizeMult p k
          = ∑ _q ∈ Finset.univ.filter (fun q : Fin S ↦ p q = k), k := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, sizeMult_def]
        _ = ∑ q ∈ Finset.univ.filter (fun q : Fin S ↦ p q = k), p q :=
              Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2.symm
  exact (Finset.sum_coe_sort (uniqueSizes p) (fun k ↦ k * sizeMult p k)).trans hpart

private lemma count_ofFn_eq_sizeMult {S : ℕ} (p : Fin S → ℕ) (u : ℕ) :
    Multiset.count u (List.ofFn p : Multiset ℕ) = sizeMult p u := by
  rw [sizeMult_def]
  induction S with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, Multiset.count_cons]
    have hsplit : (Finset.univ.filter fun q : Fin (m + 1) ↦ p q = u).card =
        (if p 0 = u then 1 else 0) +
        (Finset.univ.filter fun q : Fin m ↦ p q.succ = u).card := by
      have hm : Finset.univ.filter (fun q : Fin (m + 1) ↦ p q = u) =
          (if p 0 = u then {0} else ∅) ∪
            (Finset.univ.filter (fun q : Fin m ↦ p q.succ = u)).map
              ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext q
        rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
        · by_cases h0 : p 0 = u <;> simp [h0]
        · by_cases h0 : p 0 = u <;> simp [h0, Fin.succ_ne_zero]
      rw [hm, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]; split_ifs <;> simp
      · split_ifs
        · simp [Fin.succ_ne_zero]
        · exact Finset.disjoint_empty_left _
    rw [hsplit, ← ih (fun q ↦ p q.succ)]
    by_cases h0 : p 0 = u
    · simp [h0, add_comm]
    · simp [h0, Ne.symm h0]

private lemma sum_eq_one_filter_card {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hbin : ∀ i, f i = 0 ∨ f i = 1) :
    (∑ i : ι, f i) = (Finset.univ.filter fun i : ι ↦ f i = 1).card := by
  classical
  have hsp : (∑ i : ι, f i) =
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i = 1), f i) +
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i ≠ 1), f i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ f i = 1) f).symm
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i = 1), f i) =
      (Finset.univ.filter fun i : ι ↦ f i = 1).card := by
    calc (∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i = 1), f i)
        = ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ f i = 1), 1 :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (Finset.univ.filter fun i : ι ↦ f i = 1).card := by simp
  have h0 : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ f i ≠ 1), f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hbin i).resolve_right (Finset.mem_filter.mp hi).2
  omega

private lemma existsUnique_eq_one_of_sum_eq_one {ι : Type*} [Fintype ι]
    (f : ι → ℕ) (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : (∑ i : ι, f i) = 1) :
    ∃! i : ι, f i = 1 := by
  classical
  have hcard : (Finset.univ.filter fun i : ι ↦ f i = 1).card = 1 := by
    rw [← sum_eq_one_filter_card f hbin, hsum]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · have hmem : i ∈ ({i} : Finset ι) := Finset.mem_singleton_self i
    rw [← hi] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · have hm : j ∈ Finset.univ.filter (fun k : ι ↦ f k = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi] at hm
    exact Finset.mem_singleton.mp hm

/-- Literal reading of the adapted $p$-median integer program constraints with `i, j : Fin S`
as stated on line 840 of `arXiv:2209.01052v1`. -/
@[nolint defsWithUnderscore]
def IsLiteralSPMedianFeasible (S : ℕ) (p : Fin S → ℕ)
    (ζ : Fin S → Fin S → ℕ) (ω : Fin S → ↥(uniqueSizes p) → ℕ) : Prop :=
  (∀ i : Fin S, (∑ j : Fin S, ζ i j) = 1) ∧
  (∑ j : Fin S, ζ j j) = S ∧
  (∀ i j : Fin S, i ≠ j → ζ i j ≤ ζ j j) ∧
  (∀ j : Fin S, (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1) ∧
  (∀ j : Fin S, (∑ i : Fin S, ζ i j) = ∑ k : ↥(uniqueSizes p), k.1 * ω j k) ∧
  (∀ k : ↥(uniqueSizes p), (∑ j : Fin S, ω j k) = sizeMult p k.1) ∧
  (∀ i j : Fin S, ζ i j = 0 ∨ ζ i j = 1) ∧
  (∀ j : Fin S, ∀ k : ↥(uniqueSizes p), ω j k = 0 ∨ ω j k = 1)

/-- Definitional unfolding of `IsLiteralSPMedianFeasible`. -/
theorem isLiteralSPMedianFeasible_def (S : ℕ) (p : Fin S → ℕ)
    (ζ : Fin S → Fin S → ℕ) (ω : Fin S → ↥(uniqueSizes p) → ℕ) :
    IsLiteralSPMedianFeasible S p ζ ω ↔
      (∀ i : Fin S, (∑ j : Fin S, ζ i j) = 1) ∧
      (∑ j : Fin S, ζ j j) = S ∧
      (∀ i j : Fin S, i ≠ j → ζ i j ≤ ζ j j) ∧
      (∀ j : Fin S, (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1) ∧
      (∀ j : Fin S, (∑ i : Fin S, ζ i j) = ∑ k : ↥(uniqueSizes p), k.1 * ω j k) ∧
      (∀ k : ↥(uniqueSizes p), (∑ j : Fin S, ω j k) = sizeMult p k.1) ∧
      (∀ i j : Fin S, ζ i j = 0 ∨ ζ i j = 1) ∧
      (∀ j : Fin S, ∀ k : ↥(uniqueSizes p), ω j k = 0 ∨ ω j k = 1) := by rfl

/-- **Infeasibility disproof for literal `Fin S` indexing**: whenever `S < ∑ q, p q`, the literal
system `IsLiteralSPMedianFeasible S p ζ ω` has no feasible solution `(ζ, ω)`. -/
theorem not_isLiteralSPMedianFeasible_of_sum_gt {S : ℕ} {p : Fin S → ℕ}
    (hlt : S < ∑ q : Fin S, p q) :
    ¬ ∃ ζ ω, IsLiteralSPMedianFeasible S p ζ ω := by
  rintro ⟨ζ, ω, hassign, _, _, _, hcap, hmult, _, _⟩
  have h1 : (∑ i : Fin S, ∑ j : Fin S, ζ i j) = S := by simp [hassign]
  have h2 : (∑ i : Fin S, ∑ j : Fin S, ζ i j) = ∑ q : Fin S, p q := by
    calc (∑ i : Fin S, ∑ j : Fin S, ζ i j)
        = ∑ j : Fin S, ∑ i : Fin S, ζ i j := Finset.sum_comm
      _ = ∑ j : Fin S, ∑ k : ↥(uniqueSizes p), k.1 * ω j k :=
            Finset.sum_congr rfl fun j _ ↦ hcap j
      _ = ∑ k : ↥(uniqueSizes p), ∑ j : Fin S, k.1 * ω j k := Finset.sum_comm
      _ = ∑ k : ↥(uniqueSizes p), k.1 * ∑ j : Fin S, ω j k :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : ↥(uniqueSizes p), k.1 * sizeMult p k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hmult k]
      _ = ∑ q : Fin S, p q := sum_uniqueSizes_mul_sizeMult p
  omega

/-- Concrete infeasibility of the paper's `(2, 2, 26)` instance (`S = 3`) under literal `Fin 3`
indexing of `i` and `j`. -/
theorem not_isLiteralSPMedianFeasible_example_2_2_26 :
    ¬ ∃ ζ ω, IsLiteralSPMedianFeasible 3 ![2, 2, 26] ζ ω :=
  not_isLiteralSPMedianFeasible_of_sum_gt (by decide)

/-- Repaired **adapted $p$-median binary integer program** over the objects `↥O`, imposing all
eight binary assignment, median-opening, size-selection, and multiplicity constraints from
Section 4 (`lines 823–838`). -/
@[nolint defsWithUnderscore]
def IsAdaptedPMedianFeasible {Obj : Type*} (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    (ζ : ↥O → ↥O → ℕ) (ω : ↥O → ↥(uniqueSizes p) → ℕ) : Prop :=
  (∀ i : ↥O, (∑ j : ↥O, ζ i j) = 1) ∧
  (∑ j : ↥O, ζ j j) = S ∧
  (∀ i j : ↥O, i ≠ j → ζ i j ≤ ζ j j) ∧
  (∀ j : ↥O, (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1) ∧
  (∀ j : ↥O, (∑ i : ↥O, ζ i j) = ∑ k : ↥(uniqueSizes p), k.1 * ω j k) ∧
  (∀ k : ↥(uniqueSizes p), (∑ j : ↥O, ω j k) = sizeMult p k.1) ∧
  (∀ i j : ↥O, ζ i j = 0 ∨ ζ i j = 1) ∧
  (∀ j : ↥O, ∀ k : ↥(uniqueSizes p), ω j k = 0 ∨ ω j k = 1)

/-- Definitional unfolding of `IsAdaptedPMedianFeasible`. -/
theorem isAdaptedPMedianFeasible_def {Obj : Type*} (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    (ζ : ↥O → ↥O → ℕ) (ω : ↥O → ↥(uniqueSizes p) → ℕ) :
    IsAdaptedPMedianFeasible O S p ζ ω ↔
      (∀ i : ↥O, (∑ j : ↥O, ζ i j) = 1) ∧
      (∑ j : ↥O, ζ j j) = S ∧
      (∀ i j : ↥O, i ≠ j → ζ i j ≤ ζ j j) ∧
      (∀ j : ↥O, (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1) ∧
      (∀ j : ↥O, (∑ i : ↥O, ζ i j) = ∑ k : ↥(uniqueSizes p), k.1 * ω j k) ∧
      (∀ k : ↥(uniqueSizes p), (∑ j : ↥O, ω j k) = sizeMult p k.1) ∧
      (∀ i j : ↥O, ζ i j = 0 ∨ ζ i j = 1) ∧
      (∀ j : ↥O, ∀ k : ↥(uniqueSizes p), ω j k = 0 ∨ ω j k = 1) := by rfl

/-- Linear objective $\sum_{i,j \in \mathcal{O}} d(i, j)\,\zeta_{ij}$ of the adapted $p$-median
integer program. -/
@[nolint defsWithUnderscore]
def adaptedPMedianObj {Obj : Type*} (O : Finset Obj) (d : ↥O → ↥O → ℝ)
    (ζ : ↥O → ↥O → ℕ) : ℝ :=
  ∑ i : ↥O, ∑ j : ↥O, d i j * (ζ i j : ℝ)

/-- Definitional unfolding of `adaptedPMedianObj`. -/
theorem adaptedPMedianObj_def {Obj : Type*} (O : Finset Obj) (d : ↥O → ↥O → ℝ)
    (ζ : ↥O → ↥O → ℕ) :
    adaptedPMedianObj O d ζ = ∑ i : ↥O, ∑ j : ↥O, d i j * (ζ i j : ℝ) := by rfl

private lemma pmedian_self_open_of_assigned {Obj : Type*} (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    {ζ : ↥O → ↥O → ℕ} {ω : ↥O → ↥(uniqueSizes p) → ℕ}
    (hfeas : IsAdaptedPMedianFeasible O S p ζ ω) {i j : ↥O} (hij : ζ i j = 1) :
    ζ j j = 1 := by
  by_cases h : i = j
  · subst h; exact hij
  · have hle := hfeas.2.2.1 i j h
    rcases hfeas.2.2.2.2.2.2.1 j j with h0 | h1 <;> omega

private noncomputable def clusterOfMedian {Obj : Type*} (O : Finset Obj)
    (ζ : ↥O → ↥O → ℕ) (j : ↥O) : Finset Obj :=
  let _ : DecidablePred (fun x : Obj ↦ ∃ hx : x ∈ O, ζ ⟨x, hx⟩ j = 1) :=
    Classical.decPred _
  O.filter fun x : Obj ↦ ∃ hx : x ∈ O, ζ ⟨x, hx⟩ j = 1

private lemma mem_clusterOfMedian_iff {Obj : Type*} {O : Finset Obj}
    {ζ : ↥O → ↥O → ℕ} {j : ↥O} {x : Obj} :
    x ∈ clusterOfMedian O ζ j ↔ ∃ hx : x ∈ O, ζ ⟨x, hx⟩ j = 1 := by
  classical
  simp [clusterOfMedian, Finset.mem_filter]

/-- Partition of `O` induced by a feasible adapted $p$-median solution `(ζ, ω)`, forming one
cluster `{x ∈ O | ζ x j = 1}` for each chosen median `j : ↥O` with `ζ j j = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def partitionOfAdaptedPMedian {Obj : Type*} [DecidableEq Obj] (O : Finset Obj)
    (S : ℕ) (p : Fin S → ℕ) (ζ : ↥O → ↥O → ℕ) (ω : ↥O → ↥(uniqueSizes p) → ℕ)
    (hfeas : IsAdaptedPMedianFeasible O S p ζ ω) : Finpartition O :=
  let _ : DecidablePred (fun j : ↥O ↦ ζ j j = 1) := Classical.decPred _
  let medians := Finset.univ.filter fun j : ↥O ↦ ζ j j = 1
  Finpartition.ofExistsUnique (medians.image (clusterOfMedian O ζ))
    (fun C hC x hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
      exact (mem_clusterOfMedian_iff.mp hx).1)
    (fun x hx ↦ by
      classical
      obtain ⟨j, hj, huniq⟩ := existsUnique_eq_one_of_sum_eq_one (ζ ⟨x, hx⟩)
        (hfeas.2.2.2.2.2.2.1 ⟨x, hx⟩) (hfeas.1 ⟨x, hx⟩)
      have hjj : ζ j j = 1 := pmedian_self_open_of_assigned O S p hfeas hj
      have hj_med : j ∈ medians := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjj⟩
      refine ⟨clusterOfMedian O ζ j,
        ⟨Finset.mem_image_of_mem _ hj_med, mem_clusterOfMedian_iff.mpr ⟨hx, hj⟩⟩, ?_⟩
      rintro C' ⟨hC', hxC'⟩
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨_, hxj'⟩ := mem_clusterOfMedian_iff.mp hxC'
      rw [huniq j' hxj'])
    (fun h ↦ by
      obtain ⟨j, hj_med, heq⟩ := Finset.mem_image.mp h
      have hjj : ζ j j = 1 := (Finset.mem_filter.mp hj_med).2
      have hmem : j.1 ∈ clusterOfMedian O ζ j := mem_clusterOfMedian_iff.mpr ⟨j.2, hjj⟩
      rw [heq] at hmem
      exact Finset.notMem_empty j.1 hmem)

private lemma clusterOfMedian_injOn {Obj : Type*} (O : Finset Obj)
    (S : ℕ) (p : Fin S → ℕ) {ζ : ↥O → ↥O → ℕ} {ω : ↥O → ↥(uniqueSizes p) → ℕ}
    (hfeas : IsAdaptedPMedianFeasible O S p ζ ω) :
    Set.InjOn (clusterOfMedian O ζ) (Finset.univ.filter (fun j : ↥O ↦ ζ j j = 1) : Set ↥O) := by
  classical
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 : ζ j₁ j₁ = 1 := (Finset.mem_filter.mp hj₁).2
  have hmem : j₁.1 ∈ clusterOfMedian O ζ j₂ := by
    rw [← heq]
    exact mem_clusterOfMedian_iff.mpr ⟨j₁.2, h1⟩
  obtain ⟨_, h12⟩ := mem_clusterOfMedian_iff.mp hmem
  obtain ⟨_, _, huniq⟩ := existsUnique_eq_one_of_sum_eq_one (ζ j₁)
    (hfeas.2.2.2.2.2.2.1 j₁) (hfeas.1 j₁)
  exact (huniq j₁ h1).trans (huniq j₂ (by simpa using h12)).symm

private lemma clusterOfMedian_card_eq_sum {Obj : Type*} (O : Finset Obj)
    (S : ℕ) (p : Fin S → ℕ) {ζ : ↥O → ↥O → ℕ} {ω : ↥O → ↥(uniqueSizes p) → ℕ}
    (hfeas : IsAdaptedPMedianFeasible O S p ζ ω) (j : ↥O) :
    (clusterOfMedian O ζ j).card = ∑ i : ↥O, ζ i j := by
  classical
  have hbij : (clusterOfMedian O ζ j).card =
      (Finset.univ.filter fun i : ↥O ↦ ζ i j = 1).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (mem_clusterOfMedian_iff.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_clusterOfMedian_iff.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro i hi
      exact ⟨i.1, mem_clusterOfMedian_iff.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  rw [hbij, ← sum_eq_one_filter_card (fun i ↦ ζ i j) (fun i ↦ hfeas.2.2.2.2.2.2.1 i j)]

/-- **Adapted $p$-median feasibility implies a size-constrained $S$-classification**: every
feasible solution `(ζ, ω)` induces a partition in `classificationsOfSize O S` whose multiset of
category cardinalities equals `(List.ofFn p : Multiset ℕ)`. -/
theorem partitionOfAdaptedPMedian_spec {Obj : Type*} [DecidableEq Obj] (O : Finset Obj) (S : ℕ)
    (p : Fin S → ℕ) (hp : ∀ q : Fin S, 1 ≤ p q) (ζ : ↥O → ↥O → ℕ)
    (ω : ↥O → ↥(uniqueSizes p) → ℕ) (hfeas : IsAdaptedPMedianFeasible O S p ζ ω) :
    partitionOfAdaptedPMedian O S p ζ ω hfeas ∈ classificationsOfSize O S ∧
      (partitionOfAdaptedPMedian O S p ζ ω hfeas).parts.val.map Finset.card =
        (List.ofFn p : Multiset ℕ) := by
  classical
  let medians := Finset.univ.filter fun j : ↥O ↦ ζ j j = 1
  have hinj := clusterOfMedian_injOn O S p hfeas
  have hparts_eq : (partitionOfAdaptedPMedian O S p ζ ω hfeas).parts =
      medians.image (clusterOfMedian O ζ) := by
    ext Cs
    simp [partitionOfAdaptedPMedian, medians]
  have hpart_card : (partitionOfAdaptedPMedian O S p ζ ω hfeas).parts.card = S := by
    rw [hparts_eq, Finset.card_image_of_injOn (by simpa [medians] using hinj),
      ← sum_eq_one_filter_card (fun j ↦ ζ j j) (fun j ↦ hfeas.2.2.2.2.2.2.1 j j), hfeas.2.1]
  refine ⟨mem_classificationsOfSize_iff.mpr hpart_card, ?_⟩
  have hmap_parts : (partitionOfAdaptedPMedian O S p ζ ω hfeas).parts.val.map Finset.card =
      medians.val.map (fun j : ↥O ↦ (clusterOfMedian O ζ j).card) := by
    have hinj' : Function.Injective (fun j : ↥medians ↦ clusterOfMedian O ζ j.1) := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
      exact Subtype.ext (hinj (by simpa [medians] using hj₁) (by simpa [medians] using hj₂) h)
    let emb : ↥medians ↪ Finset Obj :=
      ⟨fun j : ↥medians ↦ clusterOfMedian O ζ j.1, hinj'⟩
    have himg : Finset.image emb Finset.univ = medians.image (clusterOfMedian O ζ) := by
      ext Cs; simp [emb]
    rw [hparts_eq, ← himg, ← Finset.map_eq_image emb Finset.univ]
    change (Finset.univ.val.map emb).map Finset.card = _
    rw [Multiset.map_map]
    have huniv : (Finset.univ : Finset ↥medians).val = medians.attach.val := rfl
    rw [huniv]
    have hcomp :
        Finset.card ∘ emb = (fun j : ↥O ↦ (clusterOfMedian O ζ j).card) ∘ Subtype.val := rfl
    have hattach_val : medians.attach.val.map Subtype.val = medians.val := by
      simpa using congrArg Finset.val medians.attach_map_val
    rw [hcomp, ← Multiset.map_map (fun j : ↥O ↦ (clusterOfMedian O ζ j).card) Subtype.val
      medians.attach.val, hattach_val]
  rw [hmap_parts]
  refine Multiset.ext.mpr fun u ↦ ?_
  rw [count_ofFn_eq_sizeMult]
  have hω_at_med : ∀ j : ↥O, (∑ k : ↥(uniqueSizes p), ω j k) = 1 ↔ j ∈ medians := by
    intro j
    have hω_le := hfeas.2.2.2.1 j
    have hcap := hfeas.2.2.2.2.1 j
    refine ⟨fun hsum ↦ ?_, fun hj ↦ ?_⟩
    · have hex : ∃ k : ↥(uniqueSizes p), ω j k = 1 := by
        by_contra hall
        push Not at hall
        have hz : (∑ k : ↥(uniqueSizes p), ω j k) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ (hfeas.2.2.2.2.2.2.2 j k).resolve_right (hall k)
        omega
      rcases hex with ⟨k₀, hk₀⟩
      have hk₀_pos : 1 ≤ k₀.1 := by
        obtain ⟨q, _, hqk⟩ := Finset.mem_image.mp k₀.2
        exact hqk ▸ hp q
      have hle_cap : k₀.1 ≤ ∑ i : ↥O, ζ i j := by
        calc k₀.1 = k₀.1 * ω j k₀ := by rw [hk₀, mul_one]
          _ ≤ ∑ k : ↥(uniqueSizes p), k.1 * ω j k :=
              Finset.single_le_sum (f := fun k : ↥(uniqueSizes p) ↦ k.1 * ω j k)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
          _ = ∑ i : ↥O, ζ i j := hcap.symm
      have hex_i : ∃ i : ↥O, ζ i j = 1 := by
        by_contra hall
        push Not at hall
        have hz : (∑ i : ↥O, ζ i j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ (hfeas.2.2.2.2.2.2.1 i j).resolve_right (hall i)
        omega
      rcases hex_i with ⟨i, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, pmedian_self_open_of_assigned O S p hfeas hi⟩
    · have hjj : ζ j j = 1 := (Finset.mem_filter.mp hj).2
      have hge1 : 1 ≤ ∑ i : ↥O, ζ i j :=
        hjj ▸ Finset.single_le_sum (f := fun i : ↥O ↦ ζ i j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [hcap] at hge1
      by_contra hne1
      have hz : (∑ k : ↥(uniqueSizes p), ω j k) = 0 := by omega
      have hall0 := (Finset.sum_eq_zero_iff.mp hz)
      have hsum0 : (∑ k : ↥(uniqueSizes p), k.1 * ω j k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hall0 k (Finset.mem_univ k), mul_zero]
      omega
  have hsum_k_eq : ∀ j (k₀ : ↥(uniqueSizes p)),
      (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1 → ω j k₀ = 1 →
      (∑ k : ↥(uniqueSizes p), k.1 * ω j k) = k₀.1 := by
    intro j k₀ hle1 hk₀
    rw [Finset.sum_eq_single k₀
      (fun k _ hk_ne ↦ by
        have hωk : ω j k = 0 := by
          by_contra hnz
          have hk1 := (hfeas.2.2.2.2.2.2.2 j k).resolve_left hnz
          have h2 : ω j k + ω j k₀ ≤ ∑ l : ↥(uniqueSizes p), ω j l := by
            simpa [Finset.sum_pair hk_ne] using
              Finset.sum_le_sum_of_subset (Finset.subset_univ {k, k₀})
          omega
        rw [hωk, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ k₀) h), hk₀, mul_one]
  by_cases hu : u ∈ uniqueSizes p
  · let ku : ↥(uniqueSizes p) := ⟨u, hu⟩
    have hcount_med :
        Multiset.count u (medians.val.map fun j : ↥O ↦ (clusterOfMedian O ζ j).card) =
          (medians.filter fun j : ↥O ↦ (clusterOfMedian O ζ j).card = u).card := by
      rw [Multiset.count_map]
      change (Multiset.filter (fun a : ↥O ↦ u = (clusterOfMedian O ζ a).card) medians.val).card =
        (Multiset.filter (fun j : ↥O ↦ (clusterOfMedian O ζ j).card = u) medians.val).card
      congr 1
      ext j
      simp [eq_comm]
    rw [hcount_med, ← hfeas.2.2.2.2.2.1 ku,
      sum_eq_one_filter_card (fun j ↦ ω j ku) (fun j ↦ hfeas.2.2.2.2.2.2.2 j ku)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hj_med, hcard⟩ ↦ ?_, fun hω1 ↦ ?_⟩
    · obtain ⟨k₀, hk₀, _⟩ := existsUnique_eq_one_of_sum_eq_one (ω j)
        (hfeas.2.2.2.2.2.2.2 j) ((hω_at_med j).mpr hj_med)
      rw [clusterOfMedian_card_eq_sum O S p hfeas j, hfeas.2.2.2.2.1 j,
        hsum_k_eq j k₀ (hfeas.2.2.2.1 j) hk₀] at hcard
      have heq : k₀ = ku := Subtype.ext hcard
      rwa [← heq]
    · have hj_med : j ∈ medians := by
        rw [← hω_at_med j]
        have h1 : 1 ≤ ∑ k : ↥(uniqueSizes p), ω j k :=
          hω1 ▸ Finset.single_le_sum (f := fun k : ↥(uniqueSizes p) ↦ ω j k)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ku)
        have := hfeas.2.2.2.1 j
        omega
      refine ⟨hj_med, ?_⟩
      rw [clusterOfMedian_card_eq_sum O S p hfeas j, hfeas.2.2.2.2.1 j]
      exact hsum_k_eq j ku (hfeas.2.2.2.1 j) hω1
  · have hmult0 : sizeMult p u = 0 := by
      rw [sizeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hqu
      exact hu (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hqu⟩)
    rw [hmult0, Multiset.count_eq_zero_of_notMem]
    intro hmem
    obtain ⟨j, hj_med, hcard⟩ := Multiset.mem_map.mp hmem
    have hsum1 : (∑ k : ↥(uniqueSizes p), ω j k) = 1 := (hω_at_med j).mpr hj_med
    obtain ⟨k₀, hk₀, _⟩ := existsUnique_eq_one_of_sum_eq_one (ω j)
      (hfeas.2.2.2.2.2.2.2 j) hsum1
    rw [clusterOfMedian_card_eq_sum O S p hfeas j, hfeas.2.2.2.2.1 j,
      hsum_k_eq j k₀ (hfeas.2.2.2.1 j) hk₀] at hcard
    exact hu (hcard ▸ k₀.2)

/-- **Size-constrained $S$-classification implies adapted $p$-median feasibility**: given any
`C ∈ classificationsOfSize O S` whose part cardinalities match `(List.ofFn p : Multiset ℕ)` and
any representative medians `med : ∀ Cs ∈ C.parts, {x // x ∈ Cs}`, there exist `(ζ, ω)` satisfying
`IsAdaptedPMedianFeasible O S p ζ ω` whose induced partition equals `C` and whose objective equals
the total distance from every object to its category median. -/
theorem exists_isAdaptedPMedianFeasible_of_finpartition {Obj : Type*} [DecidableEq Obj]
    (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    (C : Finpartition O) (hC : C ∈ classificationsOfSize O S)
    (hcards : C.parts.val.map Finset.card = (List.ofFn p : Multiset ℕ))
    (med : ∀ Cs ∈ C.parts, {x // x ∈ Cs}) (d : ↥O → ↥O → ℝ) :
    ∃ (ζ : ↥O → ↥O → ℕ) (ω : ↥O → ↥(uniqueSizes p) → ℕ)
      (hfeas : IsAdaptedPMedianFeasible O S p ζ ω),
      partitionOfAdaptedPMedian O S p ζ ω hfeas = C ∧
      adaptedPMedianObj O d ζ =
        ∑ Cs ∈ C.parts.attach,
          ∑ x ∈ Cs.1.attach,
            d ⟨x.1, C.le Cs.2 x.2⟩
              ⟨(med Cs.1 Cs.2).1, C.le Cs.2 (med Cs.1 Cs.2).2⟩ := by
  classical
  let medOf : ↥O → ↥O := fun i ↦
    let Cs := C.part i.1
    have hCs : Cs ∈ C.parts := C.part_mem.mpr i.2
    ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩
  let ζ : ↥O → ↥O → ℕ := fun i j ↦ if j = medOf i then 1 else 0
  let ω : ↥O → ↥(uniqueSizes p) → ℕ := fun j k ↦
    if (∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩) ∧
        (C.part j.1).card = k.1 then 1 else 0
  have hmed_eq : ∀ Cs (hCs : Cs ∈ C.parts), C.part (med Cs hCs).1 = Cs :=
    fun Cs hCs ↦ C.part_eq_of_mem hCs (med Cs hCs).2
  have hmed_inj : ∀ {Cs₁} (h₁ : Cs₁ ∈ C.parts) {Cs₂} (h₂ : Cs₂ ∈ C.parts),
      (med Cs₁ h₁).1 = (med Cs₂ h₂).1 → Cs₁ = Cs₂ :=
    fun {Cs₁} h₁ {Cs₂} h₂ heq ↦ C.eq_of_mem_parts h₁ h₂ (med Cs₁ h₁).2 (heq ▸ (med Cs₂ h₂).2)
  have hmedOf_eq : ∀ {i : ↥O} {Cs : Finset Obj} (hCs : Cs ∈ C.parts),
      i.1 ∈ Cs → medOf i = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ := by
    intro i Cs hCs hi
    have hp_eq : C.part i.1 = Cs := C.part_eq_of_mem hCs hi
    apply Subtype.ext
    change (med (C.part i.1) (C.part_mem.mpr i.2)).1 = (med Cs hCs).1
    subst hp_eq
    rfl
  have hmed_fixed : ∀ {Cs} (hCs : Cs ∈ C.parts),
      medOf ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ =
        ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ := fun {Cs} hCs ↦
    hmedOf_eq hCs (med Cs hCs).2
  have hjj_iff : ∀ j : ↥O, ζ j j = 1 ↔
      ∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ := fun j ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨Cs, hCs, hj⟩ ↦ ?_⟩
    · have hj_eq : j = medOf j := by
        by_contra hne; simp [ζ, hne] at h
      exact ⟨C.part j.1, C.part_mem.mpr j.2, hj_eq⟩
    · subst hj; simp [ζ, hmed_fixed hCs]
  have hassign : ∀ i : ↥O, (∑ j : ↥O, ζ i j) = 1 := fun i ↦ by simp [ζ]
  have hmed_card : (∑ j : ↥O, ζ j j) = S := by
    rw [sum_eq_one_filter_card (fun j ↦ ζ j j) (fun j ↦ by dsimp [ζ]; split_ifs <;> simp)]
    have hfeq : Finset.univ.filter (fun j : ↥O ↦ ζ j j = 1) =
        Finset.univ.filter (fun j : ↥O ↦
          ∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩) := by
      ext j; simp [hjj_iff j]
    rw [hfeq, ← mem_classificationsOfSize_iff.mp hC]
    symm
    refine Finset.card_bij (fun Cs hCs ↦ ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩) ?_ ?_ ?_
    · intro Cs hCs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cs, hCs, rfl⟩
    · intro Cs₁ h₁ Cs₂ h₂ h; exact hmed_inj h₁ h₂ (congrArg Subtype.val h)
    · intro j hj
      obtain ⟨Cs, hCs, hjeq⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨Cs, hCs, hjeq.symm⟩
  have hopen : ∀ i j : ↥O, i ≠ j → ζ i j ≤ ζ j j := fun i j _ ↦ by
    by_cases hij : j = medOf i
    · rw [(hjj_iff j).mpr ⟨C.part i.1, C.part_mem.mpr i.2, hij⟩]
      simp [ζ, hij]
    · simp [ζ, hij]
  have hω_le : ∀ j : ↥O, (∑ k : ↥(uniqueSizes p), ω j k) ≤ 1 := fun j ↦ by
    by_cases hj : ∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩
    · have hk_mem : (C.part j.1).card ∈ uniqueSizes p := by
        have hmem : (C.part j.1).card ∈ C.parts.val.map Finset.card :=
          Multiset.mem_map.mpr ⟨C.part j.1, C.part_mem.mpr j.2, rfl⟩
        rw [hcards] at hmem
        obtain ⟨q, hq⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩
      let k₀ : ↥(uniqueSizes p) := ⟨(C.part j.1).card, hk_mem⟩
      have hsum : (∑ k : ↥(uniqueSizes p), ω j k) = 1 := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
          have hne : (C.part j.1).card ≠ k.1 := fun heq ↦ hk_ne (Subtype.ext heq.symm)
          simp [ω, hne]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
        simp [ω, hj, k₀]
      omega
    · have hsum : (∑ k : ↥(uniqueSizes p), ω j k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [ω, hj]
      omega
  have hcap : ∀ j : ↥O, (∑ i : ↥O, ζ i j) = ∑ k : ↥(uniqueSizes p), k.1 * ω j k := fun j ↦ by
    by_cases hj : ∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩
    · obtain ⟨Cs, hCs, rfl⟩ := hj
      have hj_eq : C.part (med Cs hCs).1 = Cs := hmed_eq Cs hCs
      have hlhs : (∑ i : ↥O, ζ i ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩) = Cs.card := by
        rw [sum_eq_one_filter_card (fun i ↦ ζ i ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩)
          (fun i ↦ by dsimp [ζ]; split_ifs <;> simp)]
        have hfeq : Finset.univ.filter
            (fun i : ↥O ↦ ζ i ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ = 1) =
            Finset.univ.filter (fun i : ↥O ↦ i.1 ∈ Cs) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hm ↦ ?_, fun hi ↦ ?_⟩
          · have hmeq : ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ = medOf i := by
              by_contra hne; simp [ζ, hne] at hm
            rw [← hmed_inj (C.part_mem.mpr i.2) hCs (congrArg Subtype.val hmeq.symm)]
            exact C.mem_part i.2
          · simp [ζ, hmedOf_eq hCs hi]
        rw [hfeq]
        symm
        refine Finset.card_bij (fun x hx ↦ ⟨x, C.le hCs hx⟩) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
        · intro i hi; exact ⟨i.1, (Finset.mem_filter.mp hi).2, rfl⟩
      have hk_mem : Cs.card ∈ uniqueSizes p := by
        have hmem : Cs.card ∈ C.parts.val.map Finset.card :=
          Multiset.mem_map.mpr ⟨Cs, hCs, rfl⟩
        rw [hcards] at hmem
        obtain ⟨q, hq⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩
      let k₀ : ↥(uniqueSizes p) := ⟨Cs.card, hk_mem⟩
      have hrhs : (∑ k : ↥(uniqueSizes p),
          k.1 * ω ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ k) = Cs.card := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
          have hne : (C.part (med Cs hCs).1).card ≠ k.1 := by
            rw [hj_eq]; exact fun heq ↦ hk_ne (Subtype.ext heq.symm)
          simp [ω, hne]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
        have hex : ∃ Cs', ∃ hCs' : Cs' ∈ C.parts,
            (⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ : ↥O) =
              ⟨(med Cs' hCs').1, C.le hCs' (med Cs' hCs').2⟩ := ⟨Cs, hCs, rfl⟩
        have hω1 : ω ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ k₀ = 1 :=
          ite_eq_left_iff.mpr fun hnot ↦
            absurd ⟨hex, by change (C.part (med Cs hCs).1).card = Cs.card; rw [hj_eq]⟩ hnot
        rw [hω1, mul_one]
      rw [hlhs, hrhs]
    · have hlhs : (∑ i : ↥O, ζ i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : j ≠ medOf i := fun heq ↦ hj ⟨C.part i.1, C.part_mem.mpr i.2, heq⟩
          simp [ζ, hne]
      have hrhs : (∑ k : ↥(uniqueSizes p), k.1 * ω j k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [ω, hj]
      rw [hlhs, hrhs]
  have hmult : ∀ k : ↥(uniqueSizes p), (∑ j : ↥O, ω j k) = sizeMult p k.1 := fun k ↦ by
    have hcount_p : sizeMult p k.1 = (C.parts.filter fun Cs ↦ Cs.card = k.1).card := by
      have hc := congrArg (Multiset.count k.1) hcards
      rw [count_ofFn_eq_sizeMult, Multiset.count_map] at hc
      change (Multiset.filter (fun a : Finset Obj ↦ k.1 = a.card) C.parts.val).card =
        sizeMult p k.1 at hc
      rw [← hc, Finset.card_def, Finset.filter_val]
      congr 1
      ext Cs
      simp [eq_comm]
    rw [hcount_p, sum_eq_one_filter_card (fun j ↦ ω j k) (fun j ↦ by dsimp [ω]; split_ifs <;> simp)]
    refine Finset.card_bij (fun j hj ↦ C.part j.1) ?_ ?_ ?_
    · intro j hj
      have hω1 : ω j k = 1 := (Finset.mem_filter.mp hj).2
      have hc : (∃ Cs, ∃ hCs : Cs ∈ C.parts, j = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩) ∧
          (C.part j.1).card = k.1 := by
        by_contra hnot; simp [ω, hnot] at hω1
      exact Finset.mem_filter.mpr ⟨C.part_mem.mpr j.2, hc.2⟩
    · intro j₁ hj₁ j₂ hj₂ hpart
      have h1 : ∃ Cs, ∃ hCs : Cs ∈ C.parts, j₁ = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ := by
        have hw := (Finset.mem_filter.mp hj₁).2
        by_contra hnot; simp [ω, hnot] at hw
      have h2 : ∃ Cs, ∃ hCs : Cs ∈ C.parts, j₂ = ⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩ := by
        have hw := (Finset.mem_filter.mp hj₂).2
        by_contra hnot; simp [ω, hnot] at hw
      obtain ⟨Cs₁, hCs₁, rfl⟩ := h1
      obtain ⟨Cs₂, hCs₂, rfl⟩ := h2
      rw [hmed_eq Cs₁ hCs₁, hmed_eq Cs₂ hCs₂] at hpart
      subst hpart
      rfl
    · intro Cs hCs
      obtain ⟨hCsC, hCscard⟩ := Finset.mem_filter.mp hCs
      refine ⟨⟨(med Cs hCsC).1, C.le hCsC (med Cs hCsC).2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, hmed_eq Cs hCsC⟩
      have hex : ∃ Cs', ∃ hCs' : Cs' ∈ C.parts,
          (⟨(med Cs hCsC).1, C.le hCsC (med Cs hCsC).2⟩ : ↥O) =
            ⟨(med Cs' hCs').1, C.le hCs' (med Cs' hCs').2⟩ := ⟨Cs, hCsC, rfl⟩
      exact ite_eq_left_iff.mpr fun hnot ↦
        absurd ⟨hex, by change (C.part (med Cs hCsC).1).card = k.1; rw [hmed_eq Cs hCsC, hCscard]⟩
          hnot
  have hfeas : IsAdaptedPMedianFeasible O S p ζ ω :=
    ⟨hassign, hmed_card, hopen, hω_le, hcap, hmult,
      fun i j ↦ by dsimp [ζ]; split_ifs <;> simp,
      fun j k ↦ by dsimp [ω]; split_ifs <;> simp⟩
  refine ⟨ζ, ω, hfeas, ?_, ?_⟩
  · have hcl : ∀ (Cs' : Finset Obj) (hCs' : Cs' ∈ C.parts),
        clusterOfMedian O ζ ⟨(med Cs' hCs').1, C.le hCs' (med Cs' hCs').2⟩ = Cs' := by
      intro Cs' hCs'
      ext x
      rw [mem_clusterOfMedian_iff]
      refine ⟨fun ⟨hxO, hxζ⟩ ↦ ?_, fun hxCs ↦ ?_⟩
      · have hm : medOf ⟨x, hxO⟩ = ⟨(med Cs' hCs').1, C.le hCs' (med Cs' hCs').2⟩ := by
          by_contra hne; simp [ζ, Ne.symm hne] at hxζ
        rw [← hmed_inj (C.part_mem.mpr hxO) hCs' (congrArg Subtype.val hm)]
        exact C.mem_part hxO
      · exact ⟨C.le hCs' hxCs, by
          have hm := hmedOf_eq (i := ⟨x, C.le hCs' hxCs⟩) hCs' hxCs
          simp [ζ, hm]⟩
    ext Cs
    have hp_mem : Cs ∈ (partitionOfAdaptedPMedian O S p ζ ω hfeas).parts ↔
        Cs ∈ (Finset.univ.filter fun j : ↥O ↦ ζ j j = 1).image (clusterOfMedian O ζ) := by
      simp [partitionOfAdaptedPMedian]
    rw [hp_mem]
    refine ⟨fun h ↦ ?_, fun hCs ↦ Finset.mem_image.mpr
      ⟨⟨(med Cs hCs).1, C.le hCs (med Cs hCs).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hjj_iff _).mpr ⟨Cs, hCs, rfl⟩⟩, hcl Cs hCs⟩⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨Cs', hCs', rfl⟩ := (hjj_iff j).mp (Finset.mem_filter.mp hj).2
    rwa [hcl Cs' hCs']
  · rw [adaptedPMedianObj_def]
    calc (∑ i : ↥O, ∑ j : ↥O, d i j * (ζ i j : ℝ))
        = ∑ i : ↥O, d i (medOf i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (medOf i)
              (fun j _ hj ↦ by simp [ζ, hj])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [ζ]
      _ = ∑ Cs ∈ C.parts.attach, ∑ x ∈ Cs.1.attach,
            d ⟨x.1, C.le Cs.2 x.2⟩ ⟨(med Cs.1 Cs.2).1, C.le Cs.2 (med Cs.1 Cs.2).2⟩ := by
            let e : ↥O ≃ Σ Cs : C.parts, Cs.1 :=
              ⟨fun i ↦ ⟨⟨C.part i.1, C.part_mem.mpr i.2⟩, ⟨i.1, C.mem_part i.2⟩⟩,
               fun y ↦ ⟨y.2.1, C.le y.1.2 y.2.2⟩,
               fun _ ↦ rfl,
               fun ⟨⟨Cs, hCs⟩, ⟨x, hx⟩⟩ ↦ by
                 have hp_eq : C.part x = Cs := C.part_eq_of_mem hCs hx
                 refine Sigma.ext (Subtype.ext hp_eq) ?_
                 change HEq (⟨x, C.mem_part (C.le hCs hx)⟩ : ↥(C.part x)) (⟨x, hx⟩ : ↥Cs)
                 exact (Subtype.heq_iff_coe_eq (fun y ↦ by rw [hp_eq])).mpr rfl⟩
            have hsum_sig := Fintype.sum_equiv e (fun i : ↥O ↦ d i (medOf i))
              (fun y : Σ Cs : C.parts, Cs.1 ↦
                d ⟨y.2.1, C.le y.1.2 y.2.2⟩
                  ⟨(med y.1.1 y.1.2).1, C.le y.1.2 (med y.1.1 y.1.2).2⟩)
              fun _ ↦ rfl
            rw [hsum_sig, Fintype.sum_sigma]
            rfl

/-- **Existence of a size-constrained partition**: whenever every prescribed category size `p q`
is at least `1` and `∑ q, p q = O.card`, there exists `C ∈ classificationsOfSize O S` whose
multiset of part cardinalities equals `(List.ofFn p : Multiset ℕ)`. -/
theorem exists_finpartition_of_card_multiset {Obj : Type*} [DecidableEq Obj]
    (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    (hp : ∀ q : Fin S, 1 ≤ p q) (hsum : (∑ q : Fin S, p q) = O.card) :
    ∃ C ∈ classificationsOfSize O S, C.parts.val.map Finset.card = (List.ofFn p : Multiset ℕ) := by
  induction S generalizing O with
  | zero =>
    have hO : O = ∅ := Finset.card_eq_zero.mp (by simpa using hsum.symm)
    subst hO
    exact ⟨Finpartition.empty (Finset Obj), mem_classificationsOfSize_iff.mpr rfl, by simp⟩
  | succ m ih =>
    have hle : p 0 ≤ O.card := by
      have h0 : p 0 ≤ ∑ q : Fin (m + 1), p q :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      omega
    obtain ⟨A, hAO, hAcard⟩ := Finset.exists_subset_card_eq hle
    let O' := O \ A
    let p' : Fin m → ℕ := fun q ↦ p q.succ
    have hsum' : (∑ q : Fin m, p' q) = O'.card := by
      have hsp : (∑ q : Fin (m + 1), p q) = p 0 + ∑ q : Fin m, p' q := Fin.sum_univ_succ p
      have hcardO' : O'.card = O.card - A.card := Finset.card_sdiff_of_subset hAO
      omega
    obtain ⟨C', hC'mem, hC'cards⟩ := ih O' p' (fun q ↦ hp q.succ) hsum'
    have hAne : A ≠ ⊥ := by
      rw [Finset.bot_eq_empty]
      intro h
      rw [h, Finset.card_empty] at hAcard
      have := hp 0
      omega
    have hdisj : Disjoint O' A := disjoint_sdiff_self_left
    let C := C'.extend hAne hdisj (sdiff_sup_cancel hAO)
    have hA_notMem : A ∉ C'.parts := fun h ↦ hAne (hdisj.symm.eq_bot_of_le (C'.le h))
    refine ⟨C, mem_classificationsOfSize_iff.mpr ?_, ?_⟩
    · rw [Finpartition.card_extend, mem_classificationsOfSize_iff.mp hC'mem]
    · change (insert A C'.parts).val.map Finset.card = _
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem hA_notMem, Multiset.map_cons,
        hC'cards, hAcard, List.ofFn_succ, ← Multiset.cons_coe]

/-- **Existence and global attainment for the repaired adapted $p$-median integer program**:
whenever `∀ q, 1 ≤ p q` and `∑ q, p q = O.card`, the feasible set of `(ζ, ω)` satisfying
`IsAdaptedPMedianFeasible O S p ζ ω` is nonempty and attains its minimum objective value
`adaptedPMedianObj O d ζ`. -/
theorem exists_isLeast_adaptedPMedianObj {Obj : Type*}
    (O : Finset Obj) (S : ℕ) (p : Fin S → ℕ)
    (hp : ∀ q : Fin S, 1 ≤ p q) (hsum : (∑ q : Fin S, p q) = O.card) (d : ↥O → ↥O → ℝ) :
    ∃ (ζ : ↥O → ↥O → ℕ) (ω : ↥O → ↥(uniqueSizes p) → ℕ),
      IsAdaptedPMedianFeasible O S p ζ ω ∧
      IsLeast {v : ℝ | ∃ ζ' ω', IsAdaptedPMedianFeasible O S p ζ' ω' ∧
          v = adaptedPMedianObj O d ζ'}
        (adaptedPMedianObj O d ζ) := by
  classical
  obtain ⟨C, hCmem, hCcards⟩ := exists_finpartition_of_card_multiset O S p hp hsum
  have hmed_ex : ∀ Cs ∈ C.parts, ∃ x, x ∈ Cs := fun Cs hCs ↦ C.nonempty_of_mem_parts hCs
  let med : ∀ Cs ∈ C.parts, {x // x ∈ Cs} := fun Cs hCs ↦
    ⟨Classical.choose (hmed_ex Cs hCs), Classical.choose_spec (hmed_ex Cs hCs)⟩
  obtain ⟨ζ₀, ω₀, hfeas₀, _⟩ :=
    exists_isAdaptedPMedianFeasible_of_finpartition O S p C hCmem hCcards med d
  let validZ : Finset (↥O → ↥O → ℕ) :=
    (Finset.univ : Finset (↥O → ↥O → Fin 2)).image (fun f i j ↦ (f i j).1)
  let validZ_feas := validZ.filter fun ζ ↦ ∃ ω, IsAdaptedPMedianFeasible O S p ζ ω
  have hmem_of : ∀ {ζ ω}, IsAdaptedPMedianFeasible O S p ζ ω → ζ ∈ validZ_feas := by
    intro ζ ω hfeas
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i j ↦ ⟨ζ i j, by
      rcases hfeas.2.2.2.2.2.2.1 i j with hz | ho <;> omega⟩, Finset.mem_univ _, ?_⟩, ω, hfeas⟩
    ext i j; rfl
  obtain ⟨ζStar, hζStar_mem, hmin⟩ :=
    Finset.exists_min_image validZ_feas (adaptedPMedianObj O d) ⟨ζ₀, hmem_of hfeas₀⟩
  obtain ⟨ωStar, hfeasStar⟩ := (Finset.mem_filter.mp hζStar_mem).2
  refine ⟨ζStar, ωStar, hfeasStar, ⟨ζStar, ωStar, hfeasStar, rfl⟩, ?_⟩
  rintro _ ⟨ζ', ω', hfeas', rfl⟩
  exact hmin ζ' (hmem_of hfeas')

/-! ### Single-object-move neighborhood search and finite termination -/

/-- Part family obtained from `C.parts` by moving object `t` out of `Cs'` into `Cs''`
(Eq. (10)). -/
@[nolint defsWithUnderscore]
def moveObjectParts {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C : Finpartition O) (Cs' Cs'' : Finset Obj) (t : Obj) : Finset (Finset Obj) :=
  (C.parts.erase Cs').erase Cs'' ∪ {Cs'.erase t, insert t Cs''}

/-- Definitional unfolding of `moveObjectParts`. -/
theorem moveObjectParts_def {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C : Finpartition O) (Cs' Cs'' : Finset Obj) (t : Obj) :
    moveObjectParts C Cs' Cs'' t =
      (C.parts.erase Cs').erase Cs'' ∪ {Cs'.erase t, insert t Cs''} := by rfl

/-- Moving an object `t ∈ Cs'` from a part `Cs'` of cardinality at least `2` into a distinct part
`Cs''` yields a valid `Finpartition O` with the same number of categories as `C`. -/
@[nolint defsWithUnderscore]
def moveObjectFinpartition {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C : Finpartition O) {Cs' Cs'' : Finset Obj} (hCs' : Cs' ∈ C.parts) (hCs'' : Cs'' ∈ C.parts)
    (hne : Cs' ≠ Cs'') {t : Obj} (ht : t ∈ Cs') (hcard : 2 ≤ Cs'.card) :
    Finpartition O :=
  Finpartition.ofExistsUnique (moveObjectParts C Cs' Cs'' t)
    (fun q hq ↦ by
      rw [moveObjectParts_def] at hq
      rcases Finset.mem_union.mp hq with hrest | hpair
      · exact C.le (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest))
      · rcases Finset.mem_insert.mp hpair with rfl | hins
        · exact (Finset.erase_subset t Cs').trans (C.le hCs')
        · rw [Finset.mem_singleton.mp hins]
          exact Finset.insert_subset_iff.mpr ⟨C.le hCs' ht, C.le hCs''⟩)
    (fun x hx ↦ by
      obtain ⟨q, ⟨hqC, hxq⟩, huniq⟩ := C.existsUnique_mem hx
      by_cases hxt : x = t
      · subst hxt
        refine ⟨insert x Cs'', ⟨?_, Finset.mem_insert_self x Cs''⟩, ?_⟩
        · rw [moveObjectParts_def]
          exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · rintro p ⟨hp, hxp⟩
          rw [moveObjectParts_def] at hp
          rcases Finset.mem_union.mp hp with hrest | hpair
          · obtain ⟨_, hrest1⟩ := Finset.mem_erase.mp hrest
            obtain ⟨hpne1, hpC⟩ := Finset.mem_erase.mp hrest1
            exact absurd (C.eq_of_mem_parts hpC hCs' hxp ht) hpne1
          · rcases Finset.mem_insert.mp hpair with rfl | hins
            · exact absurd hxp (Finset.notMem_erase x Cs')
            · exact Finset.mem_singleton.mp hins
      · by_cases hq' : q = Cs'
        · subst hq'
          refine ⟨q.erase t, ⟨?_, Finset.mem_erase.mpr ⟨hxt, hxq⟩⟩, ?_⟩
          · rw [moveObjectParts_def]
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
          · rintro p ⟨hp, hxp⟩
            rw [moveObjectParts_def] at hp
            rcases Finset.mem_union.mp hp with hrest | hpair
            · obtain ⟨_, hrest1⟩ := Finset.mem_erase.mp hrest
              obtain ⟨hpne1, hpC⟩ := Finset.mem_erase.mp hrest1
              exact absurd (huniq p ⟨hpC, hxp⟩) hpne1
            · rcases Finset.mem_insert.mp hpair with rfl | hins
              · rfl
              · rw [Finset.mem_singleton.mp hins] at hxp
                rcases Finset.mem_insert.mp hxp with rfl | hx''
                · exact absurd rfl hxt
                · exact absurd (huniq Cs'' ⟨hCs'', hx''⟩).symm hne
        · by_cases hq'' : q = Cs''
          · subst hq''
            refine ⟨insert t q, ⟨?_, Finset.mem_insert_of_mem hxq⟩, ?_⟩
            · rw [moveObjectParts_def]
              exact Finset.mem_union.mpr
                (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · rintro p ⟨hp, hxp⟩
              rw [moveObjectParts_def] at hp
              rcases Finset.mem_union.mp hp with hrest | hpair
              · obtain ⟨hpne2, hrest1⟩ := Finset.mem_erase.mp hrest
                exact absurd (huniq p ⟨Finset.mem_of_mem_erase hrest1, hxp⟩) hpne2
              · rcases Finset.mem_insert.mp hpair with rfl | hins
                · exact absurd (huniq Cs' ⟨hCs', Finset.mem_of_mem_erase hxp⟩) (Ne.symm hq')
                · exact Finset.mem_singleton.mp hins
          · refine ⟨q, ⟨?_, hxq⟩, ?_⟩
            · rw [moveObjectParts_def]
              exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_erase.mpr ⟨hq'', Finset.mem_erase.mpr ⟨hq', hqC⟩⟩))
            · rintro p ⟨hp, hxp⟩
              rw [moveObjectParts_def] at hp
              rcases Finset.mem_union.mp hp with hrest | hpair
              · exact huniq p ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest), hxp⟩
              · rcases Finset.mem_insert.mp hpair with rfl | hins
                · exact absurd (huniq Cs' ⟨hCs', Finset.mem_of_mem_erase hxp⟩).symm hq'
                · rw [Finset.mem_singleton.mp hins] at hxp
                  rcases Finset.mem_insert.mp hxp with rfl | hx''
                  · exact absurd rfl hxt
                  · exact absurd (huniq Cs'' ⟨hCs'', hx''⟩).symm hq'')
    (fun h ↦ by
      rw [moveObjectParts_def] at h
      rcases Finset.mem_union.mp h with hrest | hpair
      · exact C.bot_notMem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest))
      · rcases Finset.mem_insert.mp hpair with heq | hins
        · have hcard0 : (Cs'.erase t).card = 0 := by rw [← heq]; rfl
          rw [Finset.card_erase_of_mem ht] at hcard0
          omega
        · have heq := Finset.mem_singleton.mp hins
          exact Finset.notMem_empty t (heq ▸ Finset.mem_insert_self t Cs''))

/-- Cardinality preservation under `moveObjectFinpartition`. -/
@[simp, grind =] theorem card_moveObjectFinpartition {Obj : Type*} [DecidableEq Obj]
    {O : Finset Obj} (C : Finpartition O) {Cs' Cs'' : Finset Obj}
    (hCs' : Cs' ∈ C.parts) (hCs'' : Cs'' ∈ C.parts) (hne : Cs' ≠ Cs'')
    {t : Obj} (ht : t ∈ Cs') (hcard : 2 ≤ Cs'.card) :
    (moveObjectFinpartition C hCs' hCs'' hne ht hcard).parts.card = C.parts.card := by
  change (moveObjectParts C Cs' Cs'' t).card = C.parts.card
  rw [moveObjectParts_def]
  have hne_pair : Cs'.erase t ≠ insert t Cs'' := fun h ↦
    Finset.notMem_erase t Cs' (h ▸ Finset.mem_insert_self t Cs'')
  have h1_notMem : Cs'.erase t ∉ (C.parts.erase Cs').erase Cs'' := by
    intro h
    obtain ⟨_, h1⟩ := Finset.mem_erase.mp h
    obtain ⟨hne', hC⟩ := Finset.mem_erase.mp h1
    have hpos : 0 < (Cs'.erase t).card := by rw [Finset.card_erase_of_mem ht]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact hne' (C.eq_of_mem_parts hC hCs' hx (Finset.mem_of_mem_erase hx))
  have h2_notMem : insert t Cs'' ∉ (C.parts.erase Cs').erase Cs'' := by
    intro h
    obtain ⟨hne'', h1⟩ := Finset.mem_erase.mp h
    obtain ⟨_, hC⟩ := Finset.mem_erase.mp h1
    obtain ⟨x, hx⟩ := C.nonempty_of_mem_parts hCs''
    exact hne'' (C.eq_of_mem_parts hC hCs'' (Finset.mem_insert_of_mem hx) hx)
  have hdisj : Disjoint ((C.parts.erase Cs').erase Cs'') {Cs'.erase t, insert t Cs''} := by
    rw [Finset.disjoint_right]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact h1_notMem
    · rw [Finset.mem_singleton.mp hq']
      exact h2_notMem
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_pair,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hCs''⟩),
    Finset.card_erase_of_mem hCs']
  have h2le : 2 ≤ C.parts.card := by
    have hpair : ({Cs', Cs''} : Finset (Finset Obj)) ⊆ C.parts := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hCs'
      · rw [Finset.mem_singleton.mp hq']
        exact hCs''
    calc 2 = ({Cs', Cs''} : Finset (Finset Obj)).card := (Finset.card_pair hne).symm
      _ ≤ C.parts.card := Finset.card_le_card hpair
  omega

/-- Single-object reassignment neighborhood relation (Eq. (10)): `C'` is a
neighbor of `C` if `C'` arises from moving a single object `t ∈ Cs'` from a category `Cs'` of
size at least `2` into a distinct category `Cs''`. -/
@[nolint defsWithUnderscore]
def IsNeighborClassification {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C C' : Finpartition O) : Prop :=
  ∃ Cs' ∈ C.parts, ∃ Cs'' ∈ C.parts, ∃ t ∈ Cs',
    Cs' ≠ Cs'' ∧ 2 ≤ Cs'.card ∧ C'.parts = moveObjectParts C Cs' Cs'' t

/-- Definitional unfolding of `IsNeighborClassification`. -/
theorem isNeighborClassification_def {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C C' : Finpartition O) :
    IsNeighborClassification C C' =
      (∃ Cs' ∈ C.parts, ∃ Cs'' ∈ C.parts, ∃ t ∈ Cs',
        Cs' ≠ Cs'' ∧ 2 ≤ Cs'.card ∧ C'.parts = moveObjectParts C Cs' Cs'' t) := by rfl

/-- Characterization of `IsNeighborClassification`. -/
@[simp, grind =] theorem isNeighborClassification_iff {Obj : Type*} [DecidableEq Obj]
    {O : Finset Obj} {C C' : Finpartition O} :
    IsNeighborClassification C C' ↔
      ∃ Cs' ∈ C.parts, ∃ Cs'' ∈ C.parts, ∃ t ∈ Cs',
        Cs' ≠ Cs'' ∧ 2 ≤ Cs'.card ∧ C'.parts = moveObjectParts C Cs' Cs'' t := by rfl

/-- Every neighbor classification preserves the total number of categories `S`. -/
theorem card_parts_eq_of_isNeighborClassification {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    {C C' : Finpartition O} (h : IsNeighborClassification C C') :
    C'.parts.card = C.parts.card := by
  obtain ⟨Cs', hCs', Cs'', hCs'', t, ht, hne, hcard, hparts⟩ := h
  have heq : C' = moveObjectFinpartition C hCs' hCs'' hne ht hcard :=
    Finpartition.ext_iff.mpr hparts
  rw [heq]
  exact card_moveObjectFinpartition C hCs' hCs'' hne ht hcard

/-- Finite set of all neighbors of `C` in `classificationsOfSize O C.parts.card`. -/
@[nolint defsWithUnderscore]
noncomputable def neighborClassifications {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C : Finpartition O) : Finset (Finpartition O) :=
  let _ : DecidablePred (IsNeighborClassification C) := Classical.decPred _
  (classificationsOfSize O C.parts.card).filter (IsNeighborClassification C)

/-- Definitional unfolding of `neighborClassifications`. -/
theorem neighborClassifications_def {Obj : Type*} [DecidableEq Obj] {O : Finset Obj}
    (C : Finpartition O) :
    neighborClassifications C =
      let _ : DecidablePred (IsNeighborClassification C) := Classical.decPred _
      (classificationsOfSize O C.parts.card).filter (IsNeighborClassification C) := by rfl

/-- Membership characterization for `neighborClassifications C`. -/
@[simp, grind =] theorem mem_neighborClassifications_iff {Obj : Type*} [DecidableEq Obj]
    {O : Finset Obj} {C C' : Finpartition O} :
    C' ∈ neighborClassifications C ↔ IsNeighborClassification C C' := by
  classical
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  rw [mem_classificationsOfSize_iff]
  exact card_parts_eq_of_isNeighborClassification h

/-- Local optimality with respect to single-object reassignment (Eq. (10)):
`C` is a local minimum if no neighbor `C'` has strictly smaller `classificationProximity`. -/
@[nolint defsWithUnderscore]
def IsLocalMinClassification {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) : Prop :=
  ∀ C', IsNeighborClassification C C' →
    classificationProximity X Y G C ≤ classificationProximity X Y G C'

/-- Definitional unfolding of `IsLocalMinClassification`. -/
theorem isLocalMinClassification_def {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) :
    IsLocalMinClassification X Y G C =
      (∀ C', IsNeighborClassification C C' →
        classificationProximity X Y G C ≤ classificationProximity X Y G C') := by rfl

/-- Characterization of `IsLocalMinClassification`. -/
@[simp, grind =] theorem isLocalMinClassification_iff {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    {X : Matrix (Fin N) Obj ℝ} {Y : Matrix (Fin M) Obj ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ}
    {O : Finset Obj} {C : Finpartition O} :
    IsLocalMinClassification X Y G C ↔
      ∀ C', IsNeighborClassification C C' →
        classificationProximity X Y G C ≤ classificationProximity X Y G C' := by rfl

/-- Steepest-descent neighbor selection for Eq. (10): `C'` is a neighbor of `C` attaining the
minimum of `classificationProximity X Y G` over all neighbors of `C`. -/
@[nolint defsWithUnderscore]
def IsSteepestNeighborStep {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C C' : Finpartition O) : Prop :=
  IsNeighborClassification C C' ∧
    IsLeast ((fun C'' : Finpartition O ↦ classificationProximity X Y G C'') ''
        (neighborClassifications C : Set (Finpartition O)))
      (classificationProximity X Y G C')

/-- Definitional unfolding of `IsSteepestNeighborStep`. -/
theorem isSteepestNeighborStep_def {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C C' : Finpartition O) :
    IsSteepestNeighborStep X Y G C C' =
      (IsNeighborClassification C C' ∧
        IsLeast ((fun C'' : Finpartition O ↦ classificationProximity X Y G C'') ''
            (neighborClassifications C : Set (Finpartition O)))
          (classificationProximity X Y G C')) := by rfl

/-- Characterization of `IsSteepestNeighborStep`: `C'` is a neighbor of `C` whose
`classificationProximity` is at most that of every neighbor `C''`. -/
theorem isSteepestNeighborStep_iff {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    {X : Matrix (Fin N) Obj ℝ} {Y : Matrix (Fin M) Obj ℝ}
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    {G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ}
    {O : Finset Obj} {C C' : Finpartition O} :
    IsSteepestNeighborStep X Y G C C' ↔
      IsNeighborClassification C C' ∧
        ∀ C'', IsNeighborClassification C C'' →
          classificationProximity X Y G C' ≤ classificationProximity X Y G C'' := by
  refine ⟨fun ⟨hnb, _, hlb⟩ ↦ ⟨hnb, fun C'' hC'' ↦
      hlb ⟨C'', mem_neighborClassifications_iff.mpr hC'', rfl⟩⟩,
    fun ⟨hnb, hmin⟩ ↦ ⟨hnb, ⟨C', mem_neighborClassifications_iff.mpr hnb, rfl⟩, ?_⟩⟩
  rintro _ ⟨C'', hC'', rfl⟩
  exact hmin C'' (mem_neighborClassifications_iff.mp hC'')

/-- **Attainment of the neighbor-search subproblem (Eq. (10))**: whenever `C` has at least one
neighbor classification, there exists a steepest-descent neighbor `C'` solving
$\min \{ \mathcal{P}(\mathcal{C}'') \mid \mathcal{C}'' \text{ is a neighbor of } \mathcal{C} \}$. -/
theorem exists_isLeast_neighborClassificationProximity {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) (hne : (neighborClassifications C).Nonempty) :
    ∃ C', IsSteepestNeighborStep X Y G C C' := by
  obtain ⟨C', hC'mem, hmin⟩ :=
    Finset.exists_min_image (neighborClassifications C) (classificationProximity X Y G) hne
  exact ⟨C', isSteepestNeighborStep_iff.mpr
    ⟨mem_neighborClassifications_iff.mp hC'mem,
      fun C'' hC'' ↦ hmin C'' (mem_neighborClassifications_iff.mpr hC'')⟩⟩

/-- **Finite-iteration bound on strict neighbor descent**: any strictly decreasing sequence of
`L + 1` partitions in `classificationsOfSize O S` linked by single-object moves must have length
bounded by `Nat.stirlingSecond O.card S`. -/
theorem strict_neighbor_descent_len_lt_stirling {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} {S L : ℕ} (seq : ℕ → Finpartition O)
    (h0 : seq 0 ∈ classificationsOfSize O S)
    (hstep : ∀ k < L, IsNeighborClassification (seq k) (seq (k + 1)) ∧
      classificationProximity X Y G (seq (k + 1)) <
        classificationProximity X Y G (seq k)) :
    L + 1 ≤ Nat.stirlingSecond O.card S := by
  have hmem : ∀ k ≤ L, seq k ∈ classificationsOfSize O S := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk_prev := ih (Nat.le_of_succ_le hk)
      rw [mem_classificationsOfSize_iff] at hk_prev ⊢
      rw [← hk_prev]
      exact card_parts_eq_of_isNeighborClassification (hstep k (Nat.lt_of_succ_le hk)).1
  have hmono : ∀ a b, a < b → b ≤ L →
      classificationProximity X Y G (seq b) < classificationProximity X Y G (seq a) := by
    intro a b hab hbL
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => exact (hstep a hbL).2
    | succ d ih =>
      have h1 : a + d + 1 ≤ L := by omega
      exact lt_trans (hstep (a + d + 1) (by omega)).2 (ih h1)
  have hinj : Set.InjOn seq (Finset.range (L + 1) : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd (heq ▸ hmono a b hab (Nat.lt_succ_iff.mp hb)) (lt_irrefl _)
    · rfl
    · exact absurd (heq ▸ hmono b a hba (Nat.lt_succ_iff.mp ha)) (lt_irrefl _)
  have hcard : (Finset.range (L + 1)).card ≤ (classificationsOfSize O S).card :=
    Finset.card_le_card_of_injOn seq
      (fun k hk ↦ hmem k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hinj
  rwa [Finset.card_range, card_classificationsOfSize] at hcard

/-- **Finite termination of single-object-move neighborhood descent**: starting from any initial
classification `C₀ ∈ classificationsOfSize O S`, strict-improvement single-object moves terminate
in `L` iterations (`L + 1 ≤ Nat.stirlingSecond O.card S`) at a local minimum `seq L`. -/
theorem exists_strict_neighbor_descent_to_localMin {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} {S : ℕ} (C₀ : Finpartition O)
    (hC₀ : C₀ ∈ classificationsOfSize O S) :
    ∃ (L : ℕ) (seq : ℕ → Finpartition O),
      seq 0 = C₀ ∧
      L + 1 ≤ Nat.stirlingSecond O.card S ∧
      (∀ k < L, IsNeighborClassification (seq k) (seq (k + 1)) ∧
        classificationProximity X Y G (seq (k + 1)) <
          classificationProximity X Y G (seq k)) ∧
      seq L ∈ classificationsOfSize O S ∧
      IsLocalMinClassification X Y G (seq L) ∧
      classificationProximity X Y G (seq L) ≤ classificationProximity X Y G C₀ := by
  classical
  let below : Finpartition O → Finset (Finpartition O) := fun C ↦
    (classificationsOfSize O S).filter fun C' ↦
      classificationProximity X Y G C' < classificationProximity X Y G C
  have hwf : ∀ n : ℕ, ∀ C ∈ classificationsOfSize O S, (below C).card ≤ n →
      ∃ (L : ℕ) (seq : ℕ → Finpartition O),
        seq 0 = C ∧
        (∀ k < L, IsNeighborClassification (seq k) (seq (k + 1)) ∧
          classificationProximity X Y G (seq (k + 1)) <
            classificationProximity X Y G (seq k)) ∧
        seq L ∈ classificationsOfSize O S ∧
        IsLocalMinClassification X Y G (seq L) ∧
        classificationProximity X Y G (seq L) ≤ classificationProximity X Y G C := by
    intro n
    induction n with
    | zero =>
      intro C hC hcard
      refine ⟨0, fun _ ↦ C, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), hC, ?_, le_rfl⟩
      intro C' hnb
      by_contra hlt
      push Not at hlt
      have hC'S : C' ∈ classificationsOfSize O S := by
        rw [mem_classificationsOfSize_iff] at hC ⊢
        rw [← hC]
        exact card_parts_eq_of_isNeighborClassification hnb
      have hpos : 0 < (below C).card :=
        Finset.card_pos.mpr ⟨C', Finset.mem_filter.mpr ⟨hC'S, hlt⟩⟩
      omega
    | succ n ih =>
      intro C hC hcard
      by_cases hloc : IsLocalMinClassification X Y G C
      · exact ⟨0, fun _ ↦ C, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), hC, hloc, le_rfl⟩
      · rw [isLocalMinClassification_iff] at hloc
        push Not at hloc
        obtain ⟨C₁, hnb, hlt⟩ := hloc
        have hC₁S : C₁ ∈ classificationsOfSize O S := by
          rw [mem_classificationsOfSize_iff] at hC ⊢
          rw [← hC]
          exact card_parts_eq_of_isNeighborClassification hnb
        have hsub : below C₁ ⊂ below C := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨C₁, Finset.mem_filter.mpr ⟨hC₁S, hlt⟩, ?_⟩
            intro hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          · intro C₂ hC₂
            obtain ⟨hC₂S, hlt₂⟩ := Finset.mem_filter.mp hC₂
            exact Finset.mem_filter.mpr ⟨hC₂S, hlt₂.trans hlt⟩
        have hcard₁ : (below C₁).card ≤ n := by
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨L₁, seq₁, h0₁, hstep₁, hL₁, hloc₁, hle₁⟩ := ih C₁ hC₁S hcard₁
        let seq : ℕ → Finpartition O
          | 0 => C
          | k + 1 => seq₁ k
        refine ⟨L₁ + 1, seq, rfl, fun k hk ↦ ?_, hL₁, hloc₁, hle₁.trans hlt.le⟩
        rcases k with _ | k
        · simpa [seq, h0₁] using And.intro hnb hlt
        · exact hstep₁ k (Nat.succ_lt_succ_iff.mp hk)
  obtain ⟨L, seq, h0, hstep, hL, hloc, hle⟩ := hwf (below C₀).card C₀ hC₀ le_rfl
  exact ⟨L, seq, h0, strict_neighbor_descent_len_lt_stirling X Y G seq (h0 ▸ hC₀) hstep,
    hstep, hL, hloc, hle⟩

/-- **Finite termination of steepest-descent neighbor search (Eq. (10))**: starting from any
initial classification `C₀ ∈ classificationsOfSize O S`, iteratively selecting a minimizer of
$\min \{ \mathcal{P}(\mathcal{C}') \mid \mathcal{C}' \text{ is a neighbor of } \mathcal{C} \}$
while it strictly improves the objective terminates in `L` iterations
(`L + 1 ≤ Nat.stirlingSecond O.card S`) at a local minimum `seq L`. -/
theorem exists_steepest_neighbor_descent_to_localMin {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} {S : ℕ} (C₀ : Finpartition O)
    (hC₀ : C₀ ∈ classificationsOfSize O S) :
    ∃ (L : ℕ) (seq : ℕ → Finpartition O),
      seq 0 = C₀ ∧
      L + 1 ≤ Nat.stirlingSecond O.card S ∧
      (∀ k < L, IsSteepestNeighborStep X Y G (seq k) (seq (k + 1)) ∧
        classificationProximity X Y G (seq (k + 1)) <
          classificationProximity X Y G (seq k)) ∧
      seq L ∈ classificationsOfSize O S ∧
      IsLocalMinClassification X Y G (seq L) ∧
      classificationProximity X Y G (seq L) ≤ classificationProximity X Y G C₀ := by
  classical
  let below : Finpartition O → Finset (Finpartition O) := fun C ↦
    (classificationsOfSize O S).filter fun C' ↦
      classificationProximity X Y G C' < classificationProximity X Y G C
  have hwf : ∀ n : ℕ, ∀ C ∈ classificationsOfSize O S, (below C).card ≤ n →
      ∃ (L : ℕ) (seq : ℕ → Finpartition O),
        seq 0 = C ∧
        (∀ k < L, IsSteepestNeighborStep X Y G (seq k) (seq (k + 1)) ∧
          classificationProximity X Y G (seq (k + 1)) <
            classificationProximity X Y G (seq k)) ∧
        seq L ∈ classificationsOfSize O S ∧
        IsLocalMinClassification X Y G (seq L) ∧
        classificationProximity X Y G (seq L) ≤ classificationProximity X Y G C := by
    intro n
    induction n with
    | zero =>
      intro C hC hcard
      refine ⟨0, fun _ ↦ C, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), hC, ?_, le_rfl⟩
      intro C' hnb
      by_contra hlt
      push Not at hlt
      have hC'S : C' ∈ classificationsOfSize O S := by
        rw [mem_classificationsOfSize_iff] at hC ⊢
        rw [← hC]
        exact card_parts_eq_of_isNeighborClassification hnb
      have hpos : 0 < (below C).card :=
        Finset.card_pos.mpr ⟨C', Finset.mem_filter.mpr ⟨hC'S, hlt⟩⟩
      omega
    | succ n ih =>
      intro C hC hcard
      by_cases hloc : IsLocalMinClassification X Y G C
      · exact ⟨0, fun _ ↦ C, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), hC, hloc, le_rfl⟩
      · rw [isLocalMinClassification_iff] at hloc
        push Not at hloc
        obtain ⟨C₁, hnb₁, hlt₁⟩ := hloc
        have hne : (neighborClassifications C).Nonempty :=
          ⟨C₁, mem_neighborClassifications_iff.mpr hnb₁⟩
        obtain ⟨CStar, hstepStar⟩ := exists_isLeast_neighborClassificationProximity X Y G C hne
        obtain ⟨hnbStar, hminStar⟩ := isSteepestNeighborStep_iff.mp hstepStar
        have hltStar : classificationProximity X Y G CStar < classificationProximity X Y G C :=
          (hminStar C₁ hnb₁).trans_lt hlt₁
        have hCStarS : CStar ∈ classificationsOfSize O S := by
          rw [mem_classificationsOfSize_iff] at hC ⊢
          rw [← hC]
          exact card_parts_eq_of_isNeighborClassification hnbStar
        have hsub : below CStar ⊂ below C := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨CStar, Finset.mem_filter.mpr ⟨hCStarS, hltStar⟩, ?_⟩
            intro hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          · intro C₂ hC₂
            obtain ⟨hC₂S, hlt₂⟩ := Finset.mem_filter.mp hC₂
            exact Finset.mem_filter.mpr ⟨hC₂S, hlt₂.trans hltStar⟩
        have hcardStar : (below CStar).card ≤ n := by
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨L₁, seq₁, h0₁, hstep₁, hL₁, hloc₁, hle₁⟩ := ih CStar hCStarS hcardStar
        let seq : ℕ → Finpartition O
          | 0 => C
          | k + 1 => seq₁ k
        refine ⟨L₁ + 1, seq, rfl, fun k hk ↦ ?_, hL₁, hloc₁, hle₁.trans hltStar.le⟩
        rcases k with _ | k
        · simpa [seq, h0₁] using And.intro hstepStar hltStar
        · exact hstep₁ k (Nat.succ_lt_succ_iff.mp hk)
  obtain ⟨L, seq, h0, hstep, hL, hloc, hle⟩ := hwf (below C₀).card C₀ hC₀ le_rfl
  exact ⟨L, seq, h0,
    strict_neighbor_descent_len_lt_stirling X Y G seq (h0 ▸ hC₀)
      (fun k hk ↦ ⟨(hstep k hk).1.1, (hstep k hk).2⟩),
    hstep, hL, hloc, hle⟩

end Papers.arxiv_2209_01052
