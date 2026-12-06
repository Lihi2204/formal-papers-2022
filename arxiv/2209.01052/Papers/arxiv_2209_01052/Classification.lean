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

public import Papers.arxiv_2209_01052.Proximity
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Classification with Uncertain Data, Stirling Enumeration, and Singleton Analysis

This module formalizes subset category restriction, identity concomitant uncertainty invariance,
the total classification proximity objective $\mathcal{P}(\mathcal{C})$, exact Stirling
enumeration and global attainment over $S$-part classifications, and singleton and two-element
category proximity properties (including strict-dominance and singleton-exclusion counterexamples)
under standard Lean axioms. The initialization pseudometric, adapted $p$-median integer program,
and single-object-move neighborhood descent live in
`Papers.arxiv_2209_01052.ClassificationSearch`.

## Main declarations

- `Papers.arxiv_2209_01052.subInputs`, `Papers.arxiv_2209_01052.subOutputs`,
  `Papers.arxiv_2209_01052.subUncertainty`, `Papers.arxiv_2209_01052.partProximity`,
  `Papers.arxiv_2209_01052.classificationProximity`: restriction of global DEA data and
  uncertainty matrices to a category `Cs : Finset Obj`, subset proximity $\mathcal{P}^s$, and
  total classification proximity $\mathcal{P}(\mathcal{C}) = \sum_{s=1}^S \mathcal{P}^s$.
- `Papers.arxiv_2209_01052.robustEfficiency_subUncertainty_one_eq`,
  `Papers.arxiv_2209_01052.partProximity_identity_eq`,
  `Papers.arxiv_2209_01052.classificationProximity_identity_eq`,
  `Papers.arxiv_2209_01052.rank_subUncertainty_eq_card`,
  `Papers.arxiv_2209_01052.exists_isFeasibleForClassification_subUncertainty_of_rank_eq_card`:
  invariance of robust efficiency and category proximity between restricted global identity
  uncertainty and category-local identity uncertainty, and inheritance of full column rank.
- `Papers.arxiv_2209_01052.classificationsOfSize`,
  `Papers.arxiv_2209_01052.card_classificationsOfSize`,
  `Papers.arxiv_2209_01052.nonempty_classificationsOfSize_iff`,
  `Papers.arxiv_2209_01052.exists_isLeast_classificationProximity`,
  `Papers.arxiv_2209_01052.stirling_stock_search_space`,
  `Papers.arxiv_2209_01052.stirling_prostate_search_space`: search space of $S$-category
  partitions, Stirling-number cardinality $\left\{\begin{matrix} T \\ S \end{matrix}\right\}$,
  global minimum attainment, and exact search-space sizes for $T = 30, S = 3$ and $T = 42, S = 3$.
- `Papers.arxiv_2209_01052.partProximity_singleton_eq_zero`,
  `Papers.arxiv_2209_01052.partProximity_pair_eq_zero_of_strict_tradeoff`,
  `Papers.arxiv_2209_01052.exists_pair_partProximity_pos`,
  `Papers.arxiv_2209_01052.singletonFree_classificationsOfSize_fin4_eq_empty`,
  `Papers.arxiv_2209_01052.exists_singleton_exclusion_strict_gap`: vanishing proximity on
  singletons and mutually non-dominated pairs, and positive-data counterexamples for dominated
  two-element categories and singleton exclusion.

## Source correspondence

- Section 2 (lines 296–304, 603–617) and Section 5 (lines 904–909): `subInputs`, `subOutputs`,
  `subUncertainty`, `partProximity`, `robustEfficiency_subUncertainty_one_eq`,
  `partProximity_identity_eq`, `rank_subUncertainty_eq_card`, `classificationProximity`,
  `classificationProximity_identity_eq`.
- Section 4 (Eq. (9), `Classifying_with_Uncertain_Data_Envelopment.tex:759–779`):
  `classificationsOfSize`, `card_classificationsOfSize`, `nonempty_classificationsOfSize_iff`,
  `exists_isLeast_classificationProximity`, `stirling_stock_search_space`,
  `stirling_prostate_search_space`.
- Section 4, singleton and two-element category analysis (lines 845–851):
  `partProximity_singleton_eq_zero`, `partProximity_pair_eq_zero_of_strict_tradeoff`,
  `exists_pair_partProximity_pos`, `singletonFree_classificationsOfSize_fin4_eq_empty`,
  `exists_singleton_exclusion_strict_gap`.

## Formalization Notes

- In `arXiv:2209.01052v1`, Section 4 (lines 846–848), excluding
  singletons in the initialization is motivated by stating that any set with one or two elements
  has proximity zero. While every singleton with positive inputs has proximity zero
  (`partProximity_singleton_eq_zero`), a strictly dominated two-element category has positive
  proximity $1 / \sqrt{2} > 0$ (`exists_pair_partProximity_pos`), excluding singletons makes the
  remaining search space empty when $T < 2 S$ such as $T = 4, S = 3$
  (`singletonFree_classificationsOfSize_fin4_eq_empty`), and on $T = 6, S = 3$ with strictly
  positive data $X = \begin{bmatrix} 1 & 2 & 2 & 3 & 3 & 3 \end{bmatrix}$,
  $Y = \begin{bmatrix} 2 & 1 & 1 & 1 & 1 & 1 \end{bmatrix}$, and $R'_i = I$, the global minimum
  $\mathcal{P}(\mathcal{C}) = 0$ is attained using a singleton while every singleton-free
  $3$-partition has $\mathcal{P}(\mathcal{C}) > 0$ (`exists_singleton_exclusion_strict_gap`).
-/

public section

namespace Papers.arxiv_2209_01052

open scoped Matrix

/-! ### Subset category restriction, identity invariance, and total classification proximity -/

/-- Restriction of a global input matrix `X : Matrix (Fin N) Obj ℝ` to a subset category
`Cs : Finset Obj`. -/
@[nolint defsWithUnderscore]
def subInputs {N : ℕ} {Obj : Type*} (X : Matrix (Fin N) Obj ℝ) (Cs : Finset Obj) :
    Matrix (Fin N) ↥Cs ℝ :=
  X.submatrix id Subtype.val

/-- Definitional unfolding of `subInputs`. -/
theorem subInputs_def {N : ℕ} {Obj : Type*} (X : Matrix (Fin N) Obj ℝ) (Cs : Finset Obj) :
    subInputs X Cs = X.submatrix id Subtype.val := by rfl

/-- Entry of `subInputs X Cs` at input `n` and category member `t`. -/
@[simp, grind =] theorem subInputs_apply {N : ℕ} {Obj : Type*} (X : Matrix (Fin N) Obj ℝ)
    (Cs : Finset Obj) (n : Fin N) (t : ↥Cs) :
    subInputs X Cs n t = X n t.1 := by rfl

/-- Restriction of a global output matrix `Y : Matrix (Fin M) Obj ℝ` to a subset category
`Cs : Finset Obj`. -/
@[nolint defsWithUnderscore]
def subOutputs {M : ℕ} {Obj : Type*} (Y : Matrix (Fin M) Obj ℝ) (Cs : Finset Obj) :
    Matrix (Fin M) ↥Cs ℝ :=
  Y.submatrix id Subtype.val

/-- Definitional unfolding of `subOutputs`. -/
theorem subOutputs_def {M : ℕ} {Obj : Type*} (Y : Matrix (Fin M) Obj ℝ) (Cs : Finset Obj) :
    subOutputs Y Cs = Y.submatrix id Subtype.val := by rfl

/-- Entry of `subOutputs Y Cs` at output `m` and category member `t`. -/
@[simp, grind =] theorem subOutputs_apply {M : ℕ} {Obj : Type*} (Y : Matrix (Fin M) Obj ℝ)
    (Cs : Finset Obj) (m : Fin M) (t : ↥Cs) :
    subOutputs Y Cs m t = Y m t.1 := by rfl

/-- Restriction of global row-uncertainty generator matrices
`G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ` to the columns indexed by `Cs : Finset Obj`. -/
@[nolint defsWithUnderscore]
def subUncertainty {M N : ℕ} {Obj : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj) :
    ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) ↥Cs ℝ :=
  fun i ↦ (G i).submatrix id Subtype.val

/-- Definitional unfolding of `subUncertainty`. -/
theorem subUncertainty_def {M N : ℕ} {Obj : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj) :
    subUncertainty G Cs = fun i ↦ (G i).submatrix id Subtype.val := by rfl

/-- Entry of `subUncertainty G Cs i` at row `r` and category member `t`. -/
@[simp, grind =] theorem subUncertainty_apply {M N : ℕ} {Obj : Type*} {ρ : Fin M ⊕ Fin N → Type*}
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj)
    (i : Fin M ⊕ Fin N) (r : ρ i) (t : ↥Cs) :
    subUncertainty G Cs i r t = G i r t.1 := by rfl

/-- Intra-category proximity $\mathcal{P}^s$ of a subset `Cs : Finset Obj` induced by global DEA
data `(X, Y, G)`. -/
@[nolint defsWithUnderscore]
noncomputable def partProximity {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj) : ℝ :=
  categoryProximity (subInputs X Cs) (subOutputs Y Cs) (subUncertainty G Cs)

/-- Definitional unfolding of `partProximity`. -/
theorem partProximity_def {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj) :
    partProximity X Y G Cs =
      categoryProximity (subInputs X Cs) (subOutputs Y Cs) (subUncertainty G Cs) := by rfl

/-- Subset proximity `partProximity X Y G Cs` is always nonnegative. -/
theorem partProximity_nonneg {M N : ℕ} {Obj : Type*}
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (Cs : Finset Obj) :
    0 ≤ partProximity X Y G Cs := by
  rw [partProximity_def]
  exact categoryProximity_nonneg _ _ _

private lemma vecMul_subUncertainty_one_eq {M N : ℕ} {Obj : Type*} [Fintype Obj] [DecidableEq Obj]
    (Cs : Finset Obj) (t : ↥Cs) (i : Fin M ⊕ Fin N) (u : Obj → ℝ) :
    u ᵥ* uncertaintyMatrix
        (subUncertainty (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs) t i =
      (fun c : ↥Cs ↦ u c.1) ᵥ*
        uncertaintyMatrix (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) t i := by
  rcases i with m | n
  · ext (c | k)
    · simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
    · fin_cases k <;> simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
  · ext (c | k)
    · simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
    · fin_cases k <;> simp [Matrix.vecMul, dotProduct, Matrix.one_apply]

private lemma sum_dite_mem_finset {α : Type*} [Fintype α]
    (s : Finset α) [DecidablePred (· ∈ s)] (f : ↥s → ℝ) :
    (∑ x : α, if hx : x ∈ s then f ⟨x, hx⟩ else 0) = ∑ c : ↥s, f c := by
  classical
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have hzero : (∑ x ∈ Finset.univ.filter (· ∉ s),
      (if hx : x ∈ s then f ⟨x, hx⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ dite_eq_right_iff.mpr fun hxs ↦
      absurd hxs (Finset.mem_filter.mp hx).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun c _ ↦ c.1) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c.1, c.2⟩
  · intro c₁ _ c₂ _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  · intro c _
    exact (dite_eq_left_iff.mpr fun h ↦ absurd c.2 h).symm

/-- Projecting the global identity concomitant uncertainty matrix onto `Cs` produces the exact
same ellipsoidal row uncertainty sets as the category-local identity uncertainty matrix on `↥Cs`. -/
theorem rowUncertaintySet_subUncertainty_one_eq {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    (Cs : Finset Obj) (t : ↥Cs) (i : Fin M ⊕ Fin N) (s : ℝ) :
    rowUncertaintySet (subInputs X Cs) (subOutputs Y Cs)
        (subUncertainty (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs) t i s =
      rowUncertaintySet (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) t i s := by
  ext a
  simp only [mem_rowUncertaintySet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    let v : EuclideanSpace ℝ ↥Cs := WithLp.toLp 2 (fun c : ↥Cs ↦ u.ofLp c.1)
    have hv_le : ‖v‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsub : (∑ c : ↥Cs, v.ofLp c ^ 2) ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc (∑ c : ↥Cs, v.ofLp c ^ 2)
            = ∑ x ∈ Cs, u.ofLp x ^ 2 := Finset.sum_coe_sort Cs (fun x ↦ u.ofLp x ^ 2)
          _ ≤ ∑ x : Obj, u.ofLp x ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun x ↦ sq_nonneg (u.ofLp x))
      have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      exact hsub.trans hu_sq
    exact ⟨v, hv_le, by rw [vecMul_subUncertainty_one_eq Cs t i u.ofLp]⟩
  · rintro ⟨v, hv, rfl⟩
    let u : EuclideanSpace ℝ Obj :=
      WithLp.toLp 2 (fun x : Obj ↦ if hx : x ∈ Cs then v.ofLp ⟨x, hx⟩ else 0)
    have hu_eq : (fun c : ↥Cs ↦ u.ofLp c.1) = v.ofLp := by
      ext c
      change (if hx : c.1 ∈ Cs then v.ofLp ⟨c.1, hx⟩ else 0) = v.ofLp c
      simp [c.2]
    have hu_le : ‖u‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum : (∑ x : Obj, u.ofLp x ^ 2) = ∑ c : ↥Cs, v.ofLp c ^ 2 := by
        calc (∑ x : Obj, u.ofLp x ^ 2)
            = ∑ x : Obj, (if hx : x ∈ Cs then v.ofLp ⟨x, hx⟩ ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                change (if hx : x ∈ Cs then v.ofLp ⟨x, hx⟩ else 0) ^ 2 = _
                split_ifs <;> simp
          _ = ∑ c : ↥Cs, v.ofLp c ^ 2 :=
                sum_dite_mem_finset Cs (fun c ↦ v.ofLp c ^ 2)
      rw [hsum, ← EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg v]
    refine ⟨u, hu_le, ?_⟩
    rw [vecMul_subUncertainty_one_eq Cs t i u.ofLp, hu_eq]

/-- **Identity uncertainty restriction invariance (robust efficiency)**: restricting a global
identity concomitant uncertainty structure to `Cs` yields the same robust efficiency score as the
category-local identity uncertainty structure on `↥Cs`. -/
theorem robustEfficiency_subUncertainty_one_eq {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    (Cs : Finset Obj) (t : ↥Cs) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    robustEfficiency (subInputs X Cs) (subOutputs Y Cs)
        (subUncertainty (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs) t σ =
      robustEfficiency (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) t σ := by
  simp only [robustEfficiency_def, rowUncertaintySet_subUncertainty_one_eq]

/-- Classification feasibility on `Cs` is invariant between restricted global identity uncertainty
and category-local identity uncertainty. -/
theorem isFeasibleForClassification_subUncertainty_one_iff {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    (Cs : Finset Obj) (σ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    IsFeasibleForClassification (subInputs X Cs) (subOutputs Y Cs)
        (subUncertainty (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs) σ ↔
      IsFeasibleForClassification (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) σ := by
  simp only [isFeasibleForClassification_iff, robustEfficiency_subUncertainty_one_eq]

/-- **Identity uncertainty restriction invariance (category proximity)**: `partProximity` under
global identity concomitant uncertainty coincides with `categoryProximity` under category-local
identity concomitant uncertainty on `↥Cs`. -/
theorem partProximity_identity_eq {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ) (Cs : Finset Obj) :
    partProximity X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs =
      categoryProximity (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) := by
  simp only [partProximity_def, categoryProximity_def,
    isFeasibleForClassification_subUncertainty_one_iff]

/-- Single-object proximity on `Cs` is invariant between restricted global identity uncertainty
and category-local identity uncertainty. -/
theorem singleObjectProximity_subUncertainty_one_eq {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ) (Cs : Finset Obj) (t : ↥Cs) :
    singleObjectProximity (subInputs X Cs) (subOutputs Y Cs)
        (subUncertainty (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) Cs) t =
      singleObjectProximity (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) t := by
  simp only [singleObjectProximity_def, isSingleObjectFeasible_iff,
    robustEfficiency_subUncertainty_one_eq]

/-- **Full-column-rank inheritance**: if every global uncertainty generator `G i` has full column
rank `Fintype.card Obj`, then its restriction `subUncertainty G Cs i` to any subset category
`Cs : Finset Obj` has full column rank `Fintype.card ↥Cs`. -/
theorem rank_subUncertainty_eq_card {M N : ℕ} {Obj : Type*} [Fintype Obj]
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Finite (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    (hrank : ∀ i, (G i).rank = Fintype.card Obj)
    (Cs : Finset Obj) (i : Fin M ⊕ Fin N) :
    (subUncertainty G Cs i).rank = Fintype.card ↥Cs := by
  classical
  let _ : Fintype (ρ i) := Fintype.ofFinite (ρ i)
  have hinjG : Function.Injective (G i).mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (G i)).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (G i)).mpr (hrank i))
  have hinjSub : Function.Injective (subUncertainty G Cs i).mulVec := by
    intro v₁ v₂ hv
    let ext0 : (↥Cs → ℝ) → (Obj → ℝ) :=
      fun v x ↦ if hx : x ∈ Cs then v ⟨x, hx⟩ else 0
    have hmul : ∀ v : ↥Cs → ℝ, (G i).mulVec (ext0 v) = (subUncertainty G Cs i).mulVec v := by
      intro v
      ext r
      calc ((G i).mulVec (ext0 v)) r
          = ∑ x : Obj, G i r x * (if hx : x ∈ Cs then v ⟨x, hx⟩ else 0) := rfl
        _ = ∑ x : Obj, (if hx : x ∈ Cs then G i r x * v ⟨x, hx⟩ else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ c : ↥Cs, G i r c.1 * v c :=
            sum_dite_mem_finset Cs (fun c ↦ G i r c.1 * v c)
        _ = ((subUncertainty G Cs i).mulVec v) r := rfl
    have hext : ext0 v₁ = ext0 v₂ := hinjG (by rw [hmul, hmul, hv])
    ext c
    have hc := congrFun hext c.1
    simpa [ext0, c.2] using hc
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (subUncertainty G Cs i)).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (subUncertainty G Cs i)).mpr
      hinjSub)

/-- When `0 < N` and every global uncertainty matrix `G i` has full column rank, every subset
category `Cs : Finset Obj` admits a feasible-for-classification uncertainty vector `σ`. -/
theorem exists_isFeasibleForClassification_subUncertainty_of_rank_eq_card
    {M N : ℕ} {Obj : Type*} [Fintype Obj]
    (hN : 0 < N) (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    (hrank : ∀ i, (G i).rank = Fintype.card Obj) (Cs : Finset Obj) :
    ∃ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N),
      IsFeasibleForClassification (subInputs X Cs) (subOutputs Y Cs) (subUncertainty G Cs) σ :=
  exists_isFeasibleForClassification_of_rank_eq_card hN (subInputs X Cs) (subOutputs Y Cs)
    (subUncertainty G Cs) (rank_subUncertainty_eq_card G hrank Cs)

/-- Total classification proximity $\mathcal{P}(\mathcal{C}) = \sum_{C^s \in \mathcal{C}}
\mathcal{P}^s$ summing the intra-category proximities across the parts of a partition
`C : Finpartition O`. -/
@[nolint defsWithUnderscore]
noncomputable def classificationProximity {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) : ℝ :=
  ∑ Cs ∈ C.parts, partProximity X Y G Cs

/-- Definitional unfolding of `classificationProximity`. -/
theorem classificationProximity_def {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) :
    classificationProximity X Y G C = ∑ Cs ∈ C.parts, partProximity X Y G Cs := by rfl

/-- Total classification proximity is always nonnegative. -/
theorem classificationProximity_nonneg {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) :
    0 ≤ classificationProximity X Y G C :=
  Finset.sum_nonneg fun Cs _ ↦ partProximity_nonneg X Y G Cs

/-- **Identity uncertainty restriction invariance (total classification proximity)**: under
global identity concomitant uncertainty `G i = 1`, `classificationProximity` equals the sum of
category-local identity-uncertainty proximities across `C.parts`. -/
theorem classificationProximity_identity_eq {M N : ℕ} {Obj : Type*}
    [Fintype Obj] [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {O : Finset Obj} (C : Finpartition O) :
    classificationProximity X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix Obj Obj ℝ)) C =
      ∑ Cs ∈ C.parts, categoryProximity (subInputs X Cs) (subOutputs Y Cs)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix ↥Cs ↥Cs ℝ)) := by
  rw [classificationProximity_def]
  exact Finset.sum_congr rfl fun Cs _ ↦ partProximity_identity_eq X Y Cs

/-! ### Search space enumeration via Stirling numbers and global attainment -/

/-- Finite collection $\{ \mathcal{C} \in \mathrm{Finpartition}(O) \mid |\mathcal{C}| = S \}$ of
all partitions of `O` into `S` nonempty disjoint categories. -/
@[nolint defsWithUnderscore]
def classificationsOfSize {Obj : Type*} [DecidableEq Obj] (O : Finset Obj) (S : ℕ) :
    Finset (Finpartition O) :=
  Finset.univ.filter fun C : Finpartition O ↦ C.parts.card = S

/-- Definitional unfolding of `classificationsOfSize`. -/
theorem classificationsOfSize_def {Obj : Type*} [DecidableEq Obj] (O : Finset Obj) (S : ℕ) :
    classificationsOfSize O S =
      Finset.univ.filter fun C : Finpartition O ↦ C.parts.card = S := by rfl

/-- Membership characterization for `classificationsOfSize O S`. -/
@[simp, grind =] theorem mem_classificationsOfSize_iff {Obj : Type*} [DecidableEq Obj]
    {O : Finset Obj} {S : ℕ} {C : Finpartition O} :
    C ∈ classificationsOfSize O S ↔ C.parts.card = S := by
  simp [classificationsOfSize]

private def insertSingletonPartition {Obj : Type*} [DecidableEq Obj]
    {a : Obj} {s : Finset Obj} (ha : a ∉ s) (P : Finpartition s) :
    Finpartition (Finset.cons a s ha) :=
  Finpartition.ofExistsUnique (insert {a} P.parts)
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_cons.mpr (Or.inl rfl))
      · exact (P.le hpP).trans (Finset.subset_cons ha))
    (fun x hx ↦ by
      rcases Finset.mem_cons.mp hx with hxa | hxs
      · subst x
        refine ⟨{a}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self a⟩, ?_⟩
        rintro q ⟨hq, hxq⟩
        rcases Finset.mem_insert.mp hq with rfl | hqP
        · rfl
        · exact absurd (P.le hqP hxq) ha
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        obtain ⟨q, ⟨hqP, hxq⟩, huniq⟩ := P.existsUnique_mem hxs
        refine ⟨q, ⟨Finset.mem_insert_of_mem hqP, hxq⟩, ?_⟩
        rintro q' ⟨hq', hxq'⟩
        rcases Finset.mem_insert.mp hq' with rfl | hq'P
        · exact absurd (Finset.mem_singleton.mp hxq') hxa
        · exact huniq q' ⟨hq'P, hxq'⟩)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | hP
      · simp at heq
      · exact P.bot_notMem hP)

private def eraseSingletonPartition {Obj : Type*} [DecidableEq Obj]
    {a : Obj} {s : Finset Obj} (ha : a ∉ s) (C : Finpartition (Finset.cons a s ha))
    (hmem : ({a} : Finset Obj) ∈ C.parts) : Finpartition s :=
  Finpartition.ofExistsUnique (C.parts.erase {a})
    (fun p hp x hxp ↦ by
      obtain ⟨hp_ne, hpC⟩ := Finset.mem_erase.mp hp
      rcases Finset.mem_cons.mp (C.le hpC hxp) with hxa | hxs
      · subst x
        exact absurd (C.eq_of_mem_parts hpC hmem hxp (Finset.mem_singleton_self a)) hp_ne
      · exact hxs)
    (fun x hxs ↦ by
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
      obtain ⟨p, ⟨hpC, hxp⟩, huniq⟩ := C.existsUnique_mem (Finset.mem_cons.mpr (Or.inr hxs))
      have hp_ne : p ≠ {a} := fun h ↦ hxa (Finset.mem_singleton.mp (h ▸ hxp))
      refine ⟨p, ⟨Finset.mem_erase.mpr ⟨hp_ne, hpC⟩, hxp⟩, ?_⟩
      rintro q ⟨hq, hxq⟩
      exact huniq q ⟨Finset.mem_of_mem_erase hq, hxq⟩)
    (fun h ↦ C.bot_notMem (Finset.mem_of_mem_erase h))

private def insertIntoPartPartition {Obj : Type*} [DecidableEq Obj]
    {a : Obj} {s : Finset Obj} (ha : a ∉ s) (P : Finpartition s)
    {p : Finset Obj} (hp : p ∈ P.parts) : Finpartition (Finset.cons a s ha) :=
  Finpartition.ofExistsUnique (insert (insert a p) (P.parts.erase p))
    (fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hqE
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxp
        · subst x
          exact Finset.mem_cons.mpr (Or.inl rfl)
        · exact Finset.mem_cons.mpr (Or.inr (P.le hp hxp))
      · exact (P.le (Finset.mem_of_mem_erase hqE)).trans (Finset.subset_cons ha))
    (fun x hx ↦ by
      rcases Finset.mem_cons.mp hx with hxa | hxs
      · subst x
        refine ⟨insert a p, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self a p⟩, ?_⟩
        rintro q ⟨hq, haq⟩
        rcases Finset.mem_insert.mp hq with rfl | hqE
        · rfl
        · exact absurd (P.le (Finset.mem_of_mem_erase hqE) haq) ha
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        obtain ⟨q, ⟨hqP, hxq⟩, huniq⟩ := P.existsUnique_mem hxs
        by_cases hqp : q = p
        · subst hqp
          refine ⟨insert a q, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxq⟩, ?_⟩
          rintro q' ⟨hq', hxq'⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq'E
          · rfl
          · obtain ⟨hq'ne, hq'P⟩ := Finset.mem_erase.mp hq'E
            exact absurd (huniq q' ⟨hq'P, hxq'⟩) hq'ne
        · refine ⟨q, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqP⟩), hxq⟩, ?_⟩
          rintro q' ⟨hq', hxq'⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq'E
          · rcases Finset.mem_insert.mp hxq' with hxa' | hxp
            · exact absurd hxa' hxa
            · exact absurd (huniq p ⟨hp, hxp⟩).symm hqp
          · exact huniq q' ⟨Finset.mem_of_mem_erase hq'E, hxq'⟩)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | hE
      · exact Finset.notMem_empty a (heq ▸ Finset.mem_insert_self a p)
      · exact P.bot_notMem (Finset.mem_of_mem_erase hE))

private def eraseFromPartPartition {Obj : Type*} [DecidableEq Obj]
    {a : Obj} {s : Finset Obj} (ha : a ∉ s) (C : Finpartition (Finset.cons a s ha))
    (hnot : ({a} : Finset Obj) ∉ C.parts) : Finpartition s :=
  let qa := C.part a
  Finpartition.ofExistsUnique (insert (qa.erase a) (C.parts.erase qa))
    (fun q hq x hxq ↦ by
      have ha_cons : a ∈ Finset.cons a s ha := Finset.mem_cons.mpr (Or.inl rfl)
      have hqa_mem : qa ∈ C.parts := C.part_mem.mpr ha_cons
      have ha_qa : a ∈ qa := C.mem_part ha_cons
      rcases Finset.mem_insert.mp hq with rfl | hqE
      · obtain ⟨hxa, hx_qa⟩ := Finset.mem_erase.mp hxq
        rcases Finset.mem_cons.mp (C.le hqa_mem hx_qa) with hxa' | hxs
        · exact absurd hxa' hxa
        · exact hxs
      · obtain ⟨hq_ne, hqC⟩ := Finset.mem_erase.mp hqE
        rcases Finset.mem_cons.mp (C.le hqC hxq) with hxa' | hxs
        · subst x
          exact absurd (C.eq_of_mem_parts hqC hqa_mem hxq ha_qa) hq_ne
        · exact hxs)
    (fun x hxs ↦ by
      have ha_cons : a ∈ Finset.cons a s ha := Finset.mem_cons.mpr (Or.inl rfl)
      have hqa_mem : qa ∈ C.parts := C.part_mem.mpr ha_cons
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
      obtain ⟨q, ⟨hqC, hxq⟩, huniq⟩ := C.existsUnique_mem (Finset.mem_cons.mpr (Or.inr hxs))
      by_cases hq_qa : q = qa
      · rw [hq_qa] at hxq
        refine ⟨qa.erase a, ⟨Finset.mem_insert_self _ _, Finset.mem_erase.mpr ⟨hxa, hxq⟩⟩, ?_⟩
        rintro q' ⟨hq', hxq'⟩
        rcases Finset.mem_insert.mp hq' with rfl | hq'E
        · rfl
        · obtain ⟨hq'ne, hq'C⟩ := Finset.mem_erase.mp hq'E
          have hqq' : q' = qa := hq_qa ▸ huniq q' ⟨hq'C, hxq'⟩
          exact absurd hqq' hq'ne
      · refine ⟨q, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq_qa, hqC⟩), hxq⟩, ?_⟩
        rintro q' ⟨hq', hxq'⟩
        rcases Finset.mem_insert.mp hq' with rfl | hq'E
        · exact absurd (huniq qa ⟨hqa_mem, Finset.mem_of_mem_erase hxq'⟩).symm hq_qa
        · exact huniq q' ⟨Finset.mem_of_mem_erase hq'E, hxq'⟩)
    (fun h ↦ by
      have ha_cons : a ∈ Finset.cons a s ha := Finset.mem_cons.mpr (Or.inl rfl)
      have hqa_mem : qa ∈ C.parts := C.part_mem.mpr ha_cons
      have ha_qa : a ∈ qa := C.mem_part ha_cons
      rcases Finset.mem_insert.mp h with heq | hE
      · have hsingle : qa = {a} := by
          rw [← Finset.insert_erase ha_qa, heq.symm]
          rfl
        exact hnot (hsingle ▸ hqa_mem)
      · exact C.bot_notMem (Finset.mem_of_mem_erase hE))

/-- **Stirling search-space cardinality**: the number of classifications of `O` into `S` categories
equals the Stirling number of the second kind `Nat.stirlingSecond O.card S`. -/
theorem card_classificationsOfSize {Obj : Type*} [DecidableEq Obj] (O : Finset Obj) (S : ℕ) :
    (classificationsOfSize O S).card = Nat.stirlingSecond O.card S := by
  induction O using Finset.cons_induction generalizing S with
  | empty =>
    rcases S with _ | k
    · have heq : classificationsOfSize (∅ : Finset Obj) 0 = {Finpartition.empty (Finset Obj)} := by
        ext C
        have hC : C = Finpartition.empty (Finset Obj) :=
          Finpartition.ext_iff.mpr (Finpartition.parts_eq_empty_iff.mpr rfl)
        subst hC
        simp
      rw [heq, Finset.card_singleton, Finset.card_empty, Nat.stirlingSecond_zero]
    · have heq : classificationsOfSize (∅ : Finset Obj) (k + 1) = ∅ := by
        ext C
        simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      rw [heq, Finset.card_empty, Finset.card_empty, Nat.stirlingSecond_zero_succ]
  | cons a s ha ih =>
    rcases S with _ | k
    · have hne : Finset.cons a s ha ≠ ∅ := Finset.cons_ne_empty ha
      have heq : classificationsOfSize (Finset.cons a s ha) 0 = ∅ := by
        ext C
        simp only [mem_classificationsOfSize_iff, Finset.card_eq_zero,
          Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty, hne, Finset.notMem_empty]
      rw [heq, Finset.card_empty, Finset.card_cons, Nat.stirlingSecond_succ_zero]
    · rw [Finset.card_cons, Nat.stirlingSecond_succ_succ, ← ih (k + 1), ← ih k]
      let U := classificationsOfSize (Finset.cons a s ha) (k + 1)
      let A₁ := U.filter fun C ↦ ({a} : Finset Obj) ∈ C.parts
      let A₂ := U.filter fun C ↦ ({a} : Finset Obj) ∉ C.parts
      have hsplit : U.card = A₂.card + A₁.card := by
        rw [add_comm]
        exact (Finset.card_filter_add_card_filter_not _).symm
      have hA₁ : A₁.card = (classificationsOfSize s k).card := by
        symm
        refine Finset.card_bij (fun P _ ↦ insertSingletonPartition ha P) ?_ ?_ ?_
        · intro P hP
          rw [mem_classificationsOfSize_iff] at hP
          have hnot_mem : ({a} : Finset Obj) ∉ P.parts := fun h ↦
            ha (P.le h (Finset.mem_singleton_self a))
          refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _⟩
          rw [mem_classificationsOfSize_iff]
          change (insert {a} P.parts).card = k + 1
          rw [Finset.card_insert_of_notMem hnot_mem, hP]
        · intro P₁ _ P₂ _ heq
          have hnot₁ : ({a} : Finset Obj) ∉ P₁.parts := fun h ↦
            ha (P₁.le h (Finset.mem_singleton_self a))
          have hnot₂ : ({a} : Finset Obj) ∉ P₂.parts := fun h ↦
            ha (P₂.le h (Finset.mem_singleton_self a))
          have hparts : insert ({a} : Finset Obj) P₁.parts = insert {a} P₂.parts :=
            congrArg Finpartition.parts heq
          have herase := congrArg (fun ps : Finset (Finset Obj) ↦ ps.erase {a}) hparts
          rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at herase
          exact Finpartition.ext_iff.mpr herase
        · intro C hC
          obtain ⟨hCU, hmem⟩ := Finset.mem_filter.mp hC
          rw [mem_classificationsOfSize_iff] at hCU
          let P := eraseSingletonPartition ha C hmem
          refine ⟨P, ?_, ?_⟩
          · rw [mem_classificationsOfSize_iff]
            change (C.parts.erase {a}).card = k
            rw [Finset.card_erase_of_mem hmem, hCU]
            rfl
          · ext q
            change q ∈ insert {a} (C.parts.erase {a}) ↔ q ∈ C.parts
            rw [Finset.insert_erase hmem]
      have hA₂ : A₂.card = (k + 1) * (classificationsOfSize s (k + 1)).card := by
        let S_sig := (classificationsOfSize s (k + 1)).sigma fun P ↦ P.parts
        have hsig_card : S_sig.card = (k + 1) * (classificationsOfSize s (k + 1)).card := by
          rw [Finset.card_sigma]
          calc (∑ P ∈ classificationsOfSize s (k + 1), P.parts.card)
              = ∑ _P ∈ classificationsOfSize s (k + 1), (k + 1) :=
                  Finset.sum_congr rfl fun P hP ↦ mem_classificationsOfSize_iff.mp hP
            _ = (classificationsOfSize s (k + 1)).card * (k + 1) := by
                  simp [Finset.sum_const, smul_eq_mul]
            _ = (k + 1) * (classificationsOfSize s (k + 1)).card := mul_comm _ _
        rw [← hsig_card]
        symm
        refine Finset.card_bij (fun x hx ↦
          insertIntoPartPartition ha x.1 (Finset.mem_sigma.mp hx).2) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hPx, hpx⟩ := Finset.mem_sigma.mp hx
          rw [mem_classificationsOfSize_iff] at hPx
          have hins_not_mem : insert a x.2 ∉ x.1.parts.erase x.2 := fun h ↦
            ha (x.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a x.2))
          have hnot_sing : ({a} : Finset Obj) ∉ insert (insert a x.2) (x.1.parts.erase x.2) := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hE
            · obtain ⟨b, hb⟩ := x.1.nonempty_of_mem_parts hpx
              have hba : b = a := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hb)
              exact ha (hba ▸ x.1.le hpx hb)
            · exact ha (x.1.le (Finset.mem_of_mem_erase hE) (Finset.mem_singleton_self a))
          refine Finset.mem_filter.mpr ⟨?_, hnot_sing⟩
          rw [mem_classificationsOfSize_iff]
          change (insert (insert a x.2) (x.1.parts.erase x.2)).card = k + 1
          rw [Finset.card_insert_of_notMem hins_not_mem, Finset.card_erase_of_mem hpx,
            Nat.sub_add_cancel (by omega), hPx]
        · intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨_, hpx₁⟩ := Finset.mem_sigma.mp hx₁
          obtain ⟨_, hpx₂⟩ := Finset.mem_sigma.mp hx₂
          let C₁ := insertIntoPartPartition ha x₁.1 hpx₁
          let C₂ := insertIntoPartPartition ha x₂.1 hpx₂
          change C₁ = C₂ at heq
          have hpart₁ : C₁.part a = insert a x₁.2 :=
            C₁.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self a x₁.2)
          have hpart₂ : C₂.part a = insert a x₂.2 :=
            C₂.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self a x₂.2)
          have hap₁ : a ∉ x₁.2 := fun h ↦ ha (x₁.1.le hpx₁ h)
          have hap₂ : a ∉ x₂.2 := fun h ↦ ha (x₂.1.le hpx₂ h)
          have hins_eq : insert a x₁.2 = insert a x₂.2 := by
            rw [← hpart₁, ← hpart₂, heq]
          have hp_eq : x₁.2 = x₂.2 := by
            have her := congrArg (fun q : Finset Obj ↦ q.erase a) hins_eq
            rwa [Finset.erase_insert hap₁, Finset.erase_insert hap₂] at her
          have hins_not₁ : insert a x₁.2 ∉ x₁.1.parts.erase x₁.2 := fun h ↦
            ha (x₁.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a x₁.2))
          have hins_not₂ : insert a x₂.2 ∉ x₂.1.parts.erase x₂.2 := fun h ↦
            ha (x₂.1.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a x₂.2))
          have hCparts : C₁.parts = C₂.parts := congrArg Finpartition.parts heq
          have herase_eq : x₁.1.parts.erase x₁.2 = x₂.1.parts.erase x₂.2 := by
            have h := congrArg (fun ps : Finset (Finset Obj) ↦ ps.erase (insert a x₁.2)) hCparts
            change (insert (insert a x₁.2) (x₁.1.parts.erase x₁.2)).erase (insert a x₁.2) =
              (insert (insert a x₂.2) (x₂.1.parts.erase x₂.2)).erase (insert a x₁.2) at h
            rw [Finset.erase_insert hins_not₁, hins_eq, Finset.erase_insert hins_not₂] at h
            exact h
          have hP_eq : x₁.1 = x₂.1 := by
            refine Finpartition.ext_iff.mpr ?_
            rw [← Finset.insert_erase hpx₁, ← Finset.insert_erase hpx₂, herase_eq, hp_eq]
          cases x₁; cases x₂
          dsimp at hp_eq hP_eq
          subst hP_eq hp_eq
          rfl
        · intro C hC
          obtain ⟨hCU, hnot_sing⟩ := Finset.mem_filter.mp hC
          rw [mem_classificationsOfSize_iff] at hCU
          have ha_cons : a ∈ Finset.cons a s ha := Finset.mem_cons.mpr (Or.inl rfl)
          let qa := C.part a
          have hqa_mem : qa ∈ C.parts := C.part_mem.mpr ha_cons
          have ha_qa : a ∈ qa := C.mem_part ha_cons
          let P := eraseFromPartPartition ha C hnot_sing
          let p := qa.erase a
          have hp_mem : p ∈ P.parts := Finset.mem_insert_self _ _
          have hp_not_erase : p ∉ C.parts.erase qa := by
            intro hpE
            obtain ⟨hp_ne, hpC⟩ := Finset.mem_erase.mp hpE
            have hp_ne_empty : p ≠ ∅ := P.ne_empty hp_mem
            obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hp_ne_empty
            exact hp_ne (C.eq_of_mem_parts hpC hqa_mem hb (Finset.mem_of_mem_erase hb))
          have hP_card : P.parts.card = k + 1 := by
            change (insert p (C.parts.erase qa)).card = k + 1
            rw [Finset.card_insert_of_notMem hp_not_erase, Finset.card_erase_of_mem hqa_mem,
              Nat.sub_add_cancel (by omega), hCU]
          refine ⟨⟨P, p⟩, Finset.mem_sigma.mpr ⟨mem_classificationsOfSize_iff.mpr hP_card, hp_mem⟩,
            ?_⟩
          refine Finpartition.ext_iff.mpr ?_
          change insert (insert a p) ((insert p (C.parts.erase qa)).erase p) = C.parts
          rw [Finset.insert_erase ha_qa, Finset.erase_insert hp_not_erase,
            Finset.insert_erase hqa_mem]
      rw [hsplit, hA₂, hA₁]

private lemma stirlingSecond_pos_iff (n S : ℕ) :
    0 < Nat.stirlingSecond n S ↔ (n = 0 ∧ S = 0) ∨ (1 ≤ S ∧ S ≤ n) := by
  induction n generalizing S with
  | zero =>
    rcases S with _ | k <;> simp
  | succ m ih =>
    rcases S with _ | k
    · simp
    · by_cases hk : k = 0
      · subst hk
        rw [Nat.stirlingSecond_one_right]
        omega
      · rw [Nat.stirlingSecond_succ_succ]
        by_cases hle : k + 1 ≤ m + 1
        · have hpos : 0 < Nat.stirlingSecond m k := (ih k).mpr (Or.inr ⟨by omega, by omega⟩)
          exact iff_of_true (by omega) (Or.inr ⟨by omega, hle⟩)
        · have hzero : Nat.stirlingSecond (m + 1) (k + 1) = 0 :=
            Nat.stirlingSecond_eq_zero_of_lt (by omega)
          rw [← Nat.stirlingSecond_succ_succ, hzero]
          omega

/-- Nonemptiness criterion for `classificationsOfSize O S`: a classification of `O` into `S`
nonempty categories exists if and only if either `O = ∅` and `S = 0`, or `1 ≤ S ≤ O.card`. -/
theorem nonempty_classificationsOfSize_iff {Obj : Type*} [DecidableEq Obj]
    (O : Finset Obj) (S : ℕ) :
    (classificationsOfSize O S).Nonempty ↔ (O = ∅ ∧ S = 0) ∨ (1 ≤ S ∧ S ≤ O.card) := by
  rw [← Finset.card_pos, card_classificationsOfSize, stirlingSecond_pos_iff, Finset.card_eq_zero]

/-- **Global attainment for the $S$-category classification problem**: whenever
`classificationsOfSize O S` is nonempty, there exists an optimal partition
`C ∈ classificationsOfSize O S` attaining the minimum of `classificationProximity X Y G`. -/
theorem exists_isLeast_classificationProximity {M N : ℕ} {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ)
    {O : Finset Obj} {S : ℕ} (hne : (classificationsOfSize O S).Nonempty) :
    ∃ C ∈ classificationsOfSize O S,
      IsLeast ((fun C' : Finpartition O ↦ classificationProximity X Y G C') ''
        (classificationsOfSize O S : Set (Finpartition O)))
        (classificationProximity X Y G C) := by
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (classificationsOfSize O S)
    (fun C' : Finpartition O ↦ classificationProximity X Y G C') hne
  refine ⟨C, hC, ⟨C, hC, rfl⟩, ?_⟩
  rintro _ ⟨C', hC', rfl⟩
  exact hmin C' hC'

private lemma stirlingSecond_two_succ (m : ℕ) :
    Nat.stirlingSecond (m + 1) 2 + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hrec : Nat.stirlingSecond (m + 2) 2 =
        2 * Nat.stirlingSecond (m + 1) 2 + 1 := by
      rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right]
    rw [hrec, pow_succ]
    omega

private lemma six_mul_stirlingSecond_three_succ (m : ℕ) :
    6 * Nat.stirlingSecond (m + 1) 3 + 3 * 2 ^ (m + 1) = 3 ^ (m + 1) + 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hrec : Nat.stirlingSecond (m + 2) 3 =
        3 * Nat.stirlingSecond (m + 1) 3 + Nat.stirlingSecond (m + 1) 2 :=
      Nat.stirlingSecond_succ_succ (m + 1) 2
    have h2 := stirlingSecond_two_succ m
    rw [hrec, pow_succ 2 (m + 1), pow_succ 3 (m + 1)]
    omega

/-- Exact Stirling search-space size for partitioning $30$ Dow Jones stocks into $3$ categories:
$\left\{\begin{matrix} 30 \\ 3 \end{matrix}\right\} = 34{,}314{,}651{,}811{,}530
\approx 3.4 \times 10^{13}$. -/
theorem stirling_stock_search_space :
    Nat.stirlingSecond 30 3 = 34314651811530 := by
  have h := six_mul_stirlingSecond_three_succ 29
  norm_num at h
  omega

/-- Exact Stirling search-space size for partitioning $42$ prostate cancer treatments into $3$
categories:
$\left\{\begin{matrix} 42 \\ 3 \end{matrix}\right\} = 18{,}236{,}495{,}989{,}562{,}137{,}650
\approx 1.8 \times 10^{19}$. -/
theorem stirling_prostate_search_space :
    Nat.stirlingSecond 42 3 = 18236495989562137650 := by
  have h := six_mul_stirlingSecond_three_succ 41
  norm_num at h
  omega

/-! ### Singleton and two-element category proximity analysis and counterexamples -/

/-- **Singleton zero-proximity**: any singleton category `{t}` with strictly positive inputs
`∀ n, 0 < X n t` has `partProximity X Y G {t} = 0`. -/
theorem partProximity_singleton_eq_zero {M N : ℕ} {Obj : Type*}
    (hN : 0 < N) (X : Matrix (Fin N) Obj ℝ) (Y : Matrix (Fin M) Obj ℝ)
    {ρ : Fin M ⊕ Fin N → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin M ⊕ Fin N, Matrix (ρ i) Obj ℝ) (t : Obj)
    (hX : ∀ n : Fin N, 0 < X n t) :
    partProximity X Y G {t} = 0 := by
  classical
  have _ : Subsingleton ↥({t} : Finset Obj) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans
      (Finset.mem_singleton.mp b.2).symm)⟩
  rw [partProximity_def]
  exact categoryProximity_eq_zero_of_subsingleton hN (subOutputs Y {t}) (subUncertainty G {t})
    fun c n ↦ by simpa [Finset.mem_singleton.mp c.2] using hX n

private lemma deaEfficiency_eq_one_of_min_input {C : Type*} [Fintype C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {t : C}
    (hXt : 0 < X 0 t) (hmin : ∀ c : C, X 0 t ≤ X 0 c) :
    deaEfficiency X Y t = 1 := by
  rw [deaEfficiency_eq_one_iff]
  intro η hη
  rw [mem_deaFeasibleSet_iff] at hη
  rcases hη with ⟨hA, hB, hη0⟩
  obtain ⟨hsum, _⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  have hin : deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ 0 := hA (.inr 0)
  rw [deaMatrix_inr_dotProduct] at hin
  have hlb : X 0 t ≤ ∑ c : C, X 0 c * η (.inl c) := by
    calc X 0 t = X 0 t * ∑ c : C, η (.inl c) := by rw [hsum, mul_one]
      _ = ∑ c : C, X 0 t * η (.inl c) := Finset.mul_sum _ _ _
      _ ≤ ∑ c : C, X 0 c * η (.inl c) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hmin c) (hη0 (.inl c))
  have hprod : X 0 t * (1 - η (.inr 1)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod hXt]

private lemma deaEfficiency_eq_one_of_strict_max_output {C : Type*} [Fintype C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {t : C}
    (hXt : 0 < X 0 t) (hmax : ∀ c : C, c ≠ t → Y 0 c < Y 0 t) :
    deaEfficiency X Y t = 1 := by
  classical
  rw [deaEfficiency_eq_one_iff]
  intro η hη
  rw [mem_deaFeasibleSet_iff] at hη
  rcases hη with ⟨hA, hB, hη0⟩
  obtain ⟨hsum, hinr0⟩ := deaB_mulVec_eq_deaRhs_iff.mp hB
  have hout : deaMatrix X Y t (.inl 0) ⬝ᵥ η ≤ 0 := hA (.inl 0)
  rw [deaMatrix_inl_dotProduct, hinr0, mul_one, ← mul_one (Y 0 t), ← hsum, Finset.mul_sum,
    ← Finset.sum_add_distrib] at hout
  have hterm_nonneg : ∀ c ∈ (Finset.univ : Finset C),
      0 ≤ -Y 0 c * η (.inl c) + Y 0 t * η (.inl c) := fun c _ ↦ by
    by_cases hct : c = t
    · subst hct; ring_nf; exact le_rfl
    · have hd : 0 ≤ Y 0 t - Y 0 c := (sub_pos.mpr (hmax c hct)).le
      have heq : -Y 0 c * η (.inl c) + Y 0 t * η (.inl c) = (Y 0 t - Y 0 c) * η (.inl c) := by
        ring
      rw [heq]
      exact mul_nonneg hd (hη0 (.inl c))
  have hsum_zero : (∑ c : C, (-Y 0 c * η (.inl c) + Y 0 t * η (.inl c))) = 0 :=
    le_antisymm hout (Finset.sum_nonneg hterm_nonneg)
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  have hη_zero : ∀ c : C, c ≠ t → η (.inl c) = 0 := fun c hct ↦ by
    have hz := hzero_all c (Finset.mem_univ c)
    have hpos : 0 < Y 0 t - Y 0 c := sub_pos.mpr (hmax c hct)
    nlinarith
  have hηt : η (.inl t) = 1 := by
    rw [← hsum]
    exact (Finset.sum_eq_single t (fun c _ hct ↦ hη_zero c hct)
      (fun ht ↦ absurd (Finset.mem_univ t) ht)).symm
  have hin : deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ 0 := hA (.inr 0)
  rw [deaMatrix_inr_dotProduct] at hin
  have hXsum : (∑ c : C, X 0 c * η (.inl c)) = X 0 t := by
    rw [Finset.sum_eq_single t (fun c _ hct ↦ by rw [hη_zero c hct, mul_zero])
      (fun ht ↦ absurd (Finset.mem_univ t) ht), hηt, mul_one]
  rw [hXsum] at hin
  have hprod : X 0 t * (1 - η (.inr 1)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod hXt]

/-- **Mutually non-dominated two-element zero-proximity**: in single-input single-output VRS DEA,
if `t₁ ≠ t₂`, `0 < X 0 t₁ < X 0 t₂`, and `Y 0 t₁ < Y 0 t₂`, then both objects in `{t₁, t₂}` are
nominally DEA-efficient and `partProximity X Y G {t₁, t₂} = 0`. -/
theorem partProximity_pair_eq_zero_of_strict_tradeoff {Obj : Type*} [DecidableEq Obj]
    (X : Matrix (Fin 1) Obj ℝ) (Y : Matrix (Fin 1) Obj ℝ)
    {ρ : Fin 1 ⊕ Fin 1 → Type*} [∀ i, Fintype (ρ i)]
    (G : ∀ i : Fin 1 ⊕ Fin 1, Matrix (ρ i) Obj ℝ)
    {t₁ t₂ : Obj} (_ : t₁ ≠ t₂)
    (hX₁ : 0 < X 0 t₁) (hX₁₂ : X 0 t₁ < X 0 t₂) (hY₁₂ : Y 0 t₁ < Y 0 t₂) :
    partProximity X Y G {t₁, t₂} = 0 := by
  rw [partProximity_def]
  refine categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one _ fun c ↦ ?_
  rcases Finset.mem_insert.mp c.2 with hc₁ | hc₂
  · refine deaEfficiency_eq_one_of_min_input (by simpa [hc₁] using hX₁) fun d ↦ ?_
    rcases Finset.mem_insert.mp d.2 with hd₁ | hd₂
    · simp [hc₁, hd₁]
    · simp [hc₁, Finset.mem_singleton.mp hd₂, hX₁₂.le]
  · have hc₂' : c.1 = t₂ := Finset.mem_singleton.mp hc₂
    refine deaEfficiency_eq_one_of_strict_max_output
      (by simpa [hc₂'] using hX₁.trans hX₁₂) fun d hdc ↦ ?_
    rcases Finset.mem_insert.mp d.2 with hd₁ | hd₂
    · simpa [hd₁, hc₂'] using hY₁₂
    · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hd₂).trans hc₂'.symm)) hdc

private lemma categoryProximity_equiv_identity {M N : ℕ} {C₁ C₂ : Type*}
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (e : C₁ ≃ C₂) (X : Matrix (Fin N) C₂ ℝ) (Y : Matrix (Fin M) C₂ ℝ) :
    categoryProximity (X.submatrix id e) (Y.submatrix id e)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) =
      categoryProximity X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) := by
  have hfeas : ∀ σ : EuclideanSpace ℝ (Fin M ⊕ Fin N),
      IsFeasibleForClassification (X.submatrix id e) (Y.submatrix id e)
        (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) σ ↔
      IsFeasibleForClassification X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) σ := by
    intro σ
    simp only [isFeasibleForClassification_iff]
    refine and_congr_right fun hσ ↦ ?_
    have hpt : ∀ t : C₁,
        robustEfficiency (X.submatrix id e) (Y.submatrix id e)
          (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t σ =
        robustEfficiency X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t) σ := by
      intro t
      let f : (C₁ ⊕ Fin 2 → ℝ) ≃ (C₂ ⊕ Fin 2 → ℝ) :=
        Equiv.arrowCongr (Equiv.sumCongr e (Equiv.refl (Fin 2))) (Equiv.refl ℝ)
      have hf_inl : ∀ η (s : C₂), f η (.inl s) = η (.inl (e.symm s)) := fun η s ↦ rfl
      have hf_inr : ∀ η (k : Fin 2), f η (.inr k) = η (.inr k) := fun η k ↦ rfl
      have hcost : ∀ η, deaCost C₂ ⬝ᵥ f η = deaCost C₁ ⬝ᵥ η := fun η ↦ by
        simp [deaCost_dotProduct, hf_inr]
      have hsocp : ∀ η,
          η ∈ socpFeasibleSet (X.submatrix id e) (Y.submatrix id e)
            (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t σ ↔
          f η ∈ socpFeasibleSet X Y (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t) σ := by
        intro η
        simp only [mem_socpFeasibleSet_iff, deaB_mulVec_eq_deaRhs_iff]
        have hsum_eq : (∑ s : C₂, f η (.inl s)) = ∑ s : C₁, η (.inl s) := by
          simpa [hf_inl] using (e.sum_comp (fun s : C₂ ↦ η (.inl (e.symm s)))).symm
        have hnonneg : (0 ≤ f η) ↔ (0 ≤ η) := by
          refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
          · rcases j with c | k
            · simpa [hf_inl] using h (.inl (e c))
            · simpa [hf_inr] using h (.inr k)
          · rcases j with c | k
            · simpa [hf_inl] using h (.inl (e.symm c))
            · simpa [hf_inr] using h (.inr k)
        have hrow : ∀ i : Fin M ⊕ Fin N,
            deaMatrix (X.submatrix id e) (Y.submatrix id e) t i ⬝ᵥ η +
              σ i * ‖WithLp.toLp 2 (uncertaintyMatrix
                (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t i *ᵥ η)‖ =
            deaMatrix X Y (e t) i ⬝ᵥ f η +
              σ i * ‖WithLp.toLp 2 (uncertaintyMatrix
                (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t) i *ᵥ f η)‖ := by
          intro i
          congr 1
          · rcases i with m | n
            · rw [deaMatrix_inl_dotProduct, deaMatrix_inl_dotProduct, hf_inr]
              have hs : (∑ s : C₂, -Y m s * f η (.inl s)) =
                  ∑ s : C₁, -Y m (e s) * η (.inl s) := by
                rw [← e.sum_comp]
                exact Finset.sum_congr rfl fun s _ ↦ by simp [hf_inl]
              rw [hs]
              rfl
            · rw [deaMatrix_inr_dotProduct, deaMatrix_inr_dotProduct, hf_inr]
              have hs : (∑ s : C₂, X n s * f η (.inl s)) =
                  ∑ s : C₁, X n (e s) * η (.inl s) := by
                rw [← e.sum_comp]
                exact Finset.sum_congr rfl fun s _ ↦ by simp [hf_inl]
              rw [hs]
              rfl
          · congr 1
            let w₁ : EuclideanSpace ℝ C₁ := WithLp.toLp 2 (uncertaintyMatrix
              (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t i *ᵥ η)
            let w₂ : EuclideanSpace ℝ C₂ := WithLp.toLp 2 (uncertaintyMatrix
              (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t) i *ᵥ f η)
            change ‖w₁‖ = ‖w₂‖
            rw [← Real.sqrt_sq (norm_nonneg w₁), ← Real.sqrt_sq (norm_nonneg w₂)]
            congr 1
            rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← e.sum_comp]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            rcases i with m | n
            · change (uncertaintyMatrix (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t
                  (.inl m) *ᵥ η) r =
                (uncertaintyMatrix (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t)
                  (.inl m) *ᵥ f η) (e r)
              simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
                uncertaintyMatrix_inl_inl, uncertaintyMatrix_inl_inr_zero,
                uncertaintyMatrix_inl_inr_one, zero_mul, add_zero, Matrix.one_apply]
              rw [← e.sum_comp]
              simp [hf_inl, hf_inr]
            · change (uncertaintyMatrix (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₁ C₁ ℝ)) t
                  (.inr n) *ᵥ η) r =
                (uncertaintyMatrix (fun _ : Fin M ⊕ Fin N ↦ (1 : Matrix C₂ C₂ ℝ)) (e t)
                  (.inr n) *ᵥ f η) (e r)
              simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
                uncertaintyMatrix_inr_inl, uncertaintyMatrix_inr_inr_zero,
                uncertaintyMatrix_inr_inr_one, zero_mul, zero_add, Matrix.one_apply]
              rw [← e.sum_comp]
              simp [hf_inl, hf_inr]
        rw [hsum_eq, hf_inr, hnonneg]
        simp only [hrow]
      rw [robustEfficiency_eq_sInf_socpFeasibleSet _ _ _ t hσ,
        robustEfficiency_eq_sInf_socpFeasibleSet _ _ _ (e t) hσ]
      congr 1
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨η, hη, rfl⟩
        exact ⟨f η, (hsocp η).mp hη, hcost η⟩
      · rintro ⟨η', hη', rfl⟩
        refine ⟨f.symm η', (hsocp (f.symm η')).mpr (by simpa using hη'), ?_⟩
        simpa using (hcost (f.symm η')).symm
    simp only [hpt]
    exact ⟨fun h t ↦ by simpa using h (e.symm t), fun h t ↦ h (e t)⟩
  simp only [categoryProximity_def, hfeas]

/-- **Dominated two-element category counterexample**: there exist strictly positive single-input
single-output matrices `(X, Y)` on a two-object set (`card = 2`) whose `partProximity` under
identity concomitant uncertainty equals `1 / √2 > 0`. -/
theorem exists_pair_partProximity_pos :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (Y : Matrix (Fin 1) (Fin 2) ℝ),
      (∀ c : Fin 2, 0 < X 0 c ∧ 0 < Y 0 c) ∧
      (Finset.univ : Finset (Fin 2)).card = 2 ∧
      partProximity X Y (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) Finset.univ =
        1 / Real.sqrt 2 ∧
      0 < partProximity X Y (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        Finset.univ := by
  let e : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨Subtype.val, fun c ↦ ⟨c, Finset.mem_univ c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heq : categoryProximity (subInputs dominatedTwoObjX Finset.univ)
        (subOutputs dominatedTwoObjY Finset.univ)
        (fun _ : Fin 1 ⊕ Fin 1 ↦
          (1 : Matrix ↥(Finset.univ : Finset (Fin 2)) ↥(Finset.univ : Finset (Fin 2)) ℝ)) =
      categoryProximity dominatedTwoObjX dominatedTwoObjY
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    categoryProximity_equiv_identity e dominatedTwoObjX dominatedTwoObjY
  refine ⟨dominatedTwoObjX, dominatedTwoObjY, dominatedTwoObj_entries_pos, by simp, ?_, ?_⟩
  · rw [partProximity_identity_eq, heq]
    exact categoryProximity_dominatedTwoObj
  · rw [partProximity_identity_eq, heq]
    exact categoryProximity_dominatedTwoObj_pos

/-- **Singleton-exclusion infeasibility (`T = 4, S = 3`)**: `classificationsOfSize Finset.univ 3`
on `Fin 4` is nonempty, whereas its restriction to singleton-free classifications (`∀ Cs, 2 ≤ #Cs`)
is empty. -/
theorem singletonFree_classificationsOfSize_fin4_eq_empty :
    (classificationsOfSize (Finset.univ : Finset (Fin 4)) 3).Nonempty ∧
      (classificationsOfSize (Finset.univ : Finset (Fin 4)) 3).filter
        (fun C ↦ ∀ Cs ∈ C.parts, 2 ≤ Cs.card) = ∅ := by
  refine ⟨(nonempty_classificationsOfSize_iff _ _).mpr (Or.inr ⟨by decide, by simp⟩), ?_⟩
  ext C
  simp only [Finset.mem_filter, mem_classificationsOfSize_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hS, hge2⟩
  have hsum : 6 ≤ (Finset.univ : Finset (Fin 4)).card := by
    calc 6 = ∑ _Cs ∈ C.parts, 2 := by rw [Finset.sum_const, hS]; rfl
      _ ≤ ∑ Cs ∈ C.parts, Cs.card := Finset.sum_le_sum hge2
      _ = (Finset.univ : Finset (Fin 4)).card := C.sum_card_parts
  simp at hsum

private lemma categoryProximity_pos_of_dominated_member {C : Type*} [Fintype C] [DecidableEq C]
    {X : Matrix (Fin 1) C ℝ} {Y : Matrix (Fin 1) C ℝ} {s t : C} (hst : s ≠ t)
    (hXs : X 0 s = 1) (hXt : 2 ≤ X 0 t) (hYs : Y 0 s = 2) (hYt : Y 0 t = 1) :
    0 < categoryProximity X Y (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlb_pos : 0 < 1 / (4 * Real.sqrt 2) :=
    div_pos zero_lt_one (mul_pos (by norm_num) hsqrt2_pos)
  refine lt_of_lt_of_le hlb_pos (le_categoryProximity_of_forall_le
    (exists_isFeasibleForClassification_identity zero_lt_one X Y) fun σ hσ ↦ ?_)
  rw [isFeasibleForClassification_iff] at hσ
  by_contra hlt
  push Not at hlt
  have hcoord : ∀ i : Fin 1 ⊕ Fin 1, σ i * Real.sqrt 2 < 1 / 4 := fun i ↦ by
    have hi : σ i ≤ ‖σ‖ := by
      by_cases h0 : σ i ≤ 0
      · exact h0.trans (norm_nonneg σ)
      · push Not at h0
        rw [← Real.sqrt_sq h0.le, ← Real.sqrt_sq (norm_nonneg σ)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ.ofLp j)) (Finset.mem_univ i)
    calc σ i * Real.sqrt 2 ≤ ‖σ‖ * Real.sqrt 2 := mul_le_mul_of_nonneg_right hi hsqrt2_pos.le
      _ < (1 / (4 * Real.sqrt 2)) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlt hsqrt2_pos
      _ = 1 / 4 := by field_simp [hsqrt2_pos.ne']
  let η : C ⊕ Fin 2 → ℝ := fun
    | .inl c => if c = s then 1 else 0
    | .inr k => if k = 0 then 1 else 3 / 4
  have hη_socp : η ∈ socpFeasibleSet X Y (fun _ ↦ (1 : Matrix C C ℝ)) t σ := by
    rw [mem_socpFeasibleSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (m | n)
      · fin_cases m
        have hA : deaMatrix X Y t (.inl 0) ⬝ᵥ η = -1 := by
          rw [deaMatrix_inl_dotProduct]
          have hs : (∑ c : C, -Y 0 c * η (.inl c)) = -Y 0 s := by simp [η]
          rw [hs, hYs, hYt]; norm_num [η]
        let w : EuclideanSpace ℝ C := WithLp.toLp 2 (uncertaintyMatrix
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t (.inl 0) *ᵥ η)
        have hw_sq : ‖w‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hpt : ∀ r : C, w.ofLp r ^ 2 =
              (if r = s then (1 : ℝ) else 0) + (if r = t then 1 else 0) := fun r ↦ by
            have hwr : w.ofLp r = (if r = s then (1 : ℝ) else 0) - (if r = t then 1 else 0) := by
              change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
                (.inl 0) *ᵥ η) r = _
              simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, η,
                Matrix.one_apply, sub_eq_add_neg]
            rw [hwr]
            by_cases hrs : r = s
            · subst hrs; simp [hst]
            · by_cases hrt : r = t
              · subst hrt; simp [Ne.symm hst]
              · simp [hrs, hrt]
          simp [hpt, Finset.sum_add_distrib]; norm_num
        have hw : ‖w‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
        change deaMatrix X Y t (.inl 0) ⬝ᵥ η + σ (.inl 0) * ‖w‖ ≤ 0
        rw [hA, hw]; linarith [hcoord (.inl 0)]
      · fin_cases n
        have hA : deaMatrix X Y t (.inr 0) ⬝ᵥ η ≤ -1 / 2 := by
          rw [deaMatrix_inr_dotProduct]
          have hs : (∑ c : C, X 0 c * η (.inl c)) = X 0 s := by simp [η]
          have hinr1 : η (.inr 1) = 3 / 4 := rfl
          rw [hs, hinr1, hXs]; linarith
        let w : EuclideanSpace ℝ C := WithLp.toLp 2 (uncertaintyMatrix
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t (.inr 0) *ᵥ η)
        have hw_le : ‖w‖ ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg w)]
          refine Real.sqrt_le_sqrt ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          have hpt : ∀ r : C, w.ofLp r ^ 2 =
              (if r = s then (1 : ℝ) else 0) + (if r = t then (3 / 4 : ℝ) ^ 2 else 0) := fun r ↦ by
            have hwr : w.ofLp r =
                (if r = s then (1 : ℝ) else 0) - (if r = t then 1 else 0) * (3 / 4) := by
              change (uncertaintyMatrix (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix C C ℝ)) t
                (.inr 0) *ᵥ η) r = _
              simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, η,
                Matrix.one_apply, sub_eq_add_neg]
            rw [hwr]
            by_cases hrs : r = s
            · subst hrs; simp [hst]
            · by_cases hrt : r = t
              · subst hrt; simp [Ne.symm hst]
              · simp [hrs, hrt]
          simp [hpt, Finset.sum_add_distrib]; norm_num
        change deaMatrix X Y t (.inr 0) ⬝ᵥ η + σ (.inr 0) * ‖w‖ ≤ 0
        have hmul : σ (.inr 0) * ‖w‖ ≤ σ (.inr 0) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left hw_le (hσ.1 (.inr 0))
        linarith [hcoord (.inr 0)]
    · rw [deaB_mulVec_eq_deaRhs_iff]; exact ⟨by simp [η], rfl⟩
    · rintro (c | k)
      · dsimp [η]; split_ifs <;> norm_num
      · fin_cases k <;> norm_num [η]
  have h1 := (robustEfficiency_eq_one_iff_socp X Y _ t hσ.1).mp (hσ.2 t) η hη_socp
  change 1 ≤ (3 / 4 : ℝ) at h1
  norm_num at h1

/-- **Singleton-exclusion strict optimality-gap counterexample (`T = 6, S = 3`)**: there exist
strictly positive single-input single-output matrices `(X, Y)` on `Fin 6` under identity
concomitant uncertainty such that a `3`-partition containing a singleton achieves
`classificationProximity = 0`, whereas every singleton-free `3`-partition (`∀ Cs, 2 ≤ #Cs`) has
strictly positive `classificationProximity > 0`. -/
theorem exists_singleton_exclusion_strict_gap :
    ∃ (X : Matrix (Fin 1) (Fin 6) ℝ) (Y : Matrix (Fin 1) (Fin 6) ℝ)
      (C₀ : Finpartition (Finset.univ : Finset (Fin 6))),
      (∀ c : Fin 6, 0 < X 0 c ∧ 0 < Y 0 c) ∧
      C₀ ∈ classificationsOfSize (Finset.univ : Finset (Fin 6)) 3 ∧
      classificationProximity X Y
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) C₀ = 0 ∧
      ∀ C ∈ classificationsOfSize (Finset.univ : Finset (Fin 6)) 3,
        (∀ Cs ∈ C.parts, 2 ≤ Cs.card) →
        0 < classificationProximity X Y
          (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) C := by
  let X : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of ![![1, 2, 2, 3, 3, 3]]
  let Y : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of ![![2, 1, 1, 1, 1, 1]]
  let p₀ : Finset (Fin 6) := {0}
  let p₁ : Finset (Fin 6) := {1, 2}
  let p₂ : Finset (Fin 6) := {3, 4, 5}
  let C₀ : Finpartition (Finset.univ : Finset (Fin 6)) :=
    Finpartition.ofExistsUnique {p₀, p₁, p₂}
      (fun _ _ _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ by
        fin_cases x
        · refine ⟨p₀, ⟨by decide, by decide⟩, fun q ⟨hq, h0q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · rfl
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact absurd h0q (by decide)
            · rw [Finset.mem_singleton.mp hq] at h0q; exact absurd h0q (by decide)
        · refine ⟨p₁, ⟨by decide, by decide⟩, fun q ⟨hq, h1q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact absurd h1q (by decide)
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · rfl
            · rw [Finset.mem_singleton.mp hq] at h1q; exact absurd h1q (by decide)
        · refine ⟨p₁, ⟨by decide, by decide⟩, fun q ⟨hq, h2q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact absurd h2q (by decide)
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · rfl
            · rw [Finset.mem_singleton.mp hq] at h2q; exact absurd h2q (by decide)
        · refine ⟨p₂, ⟨by decide, by decide⟩, fun q ⟨hq, h3q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact absurd h3q (by decide)
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact absurd h3q (by decide)
            · exact Finset.mem_singleton.mp hq
        · refine ⟨p₂, ⟨by decide, by decide⟩, fun q ⟨hq, h4q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact absurd h4q (by decide)
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact absurd h4q (by decide)
            · exact Finset.mem_singleton.mp hq
        · refine ⟨p₂, ⟨by decide, by decide⟩, fun q ⟨hq, h5q⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact absurd h5q (by decide)
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact absurd h5q (by decide)
            · exact Finset.mem_singleton.mp hq)
      (by decide)
  refine ⟨X, Y, C₀, fun c ↦ by fin_cases c <;> norm_num [X, Y], ?_, ?_, ?_⟩
  · rw [mem_classificationsOfSize_iff]
    change ({p₀, p₁, p₂} : Finset (Finset (Fin 6))).card = 3
    decide
  · rw [classificationProximity_def]
    refine Finset.sum_eq_zero fun Cs hCs ↦ ?_
    change Cs ∈ ({p₀, p₁, p₂} : Finset (Finset (Fin 6))) at hCs
    rcases Finset.mem_insert.mp hCs with rfl | hCs
    · exact partProximity_singleton_eq_zero zero_lt_one X Y _ 0
        fun n ↦ by fin_cases n; norm_num [X]
    · rcases Finset.mem_insert.mp hCs with rfl | hCs
      · rw [partProximity_def]
        refine categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one _ fun c ↦
          deaEfficiency_eq_one_of_min_input ?_ fun d ↦ ?_
        · rcases c with ⟨c, hc⟩
          have hc' : c = 1 ∨ c = 2 := by simpa [p₁] using hc
          rcases hc' with rfl | rfl <;> norm_num [X]
        · rcases c with ⟨c, hc⟩; rcases d with ⟨d, hd⟩
          have hc' : c = 1 ∨ c = 2 := by simpa [p₁] using hc
          have hd' : d = 1 ∨ d = 2 := by simpa [p₁] using hd
          rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> norm_num [X]
      · rw [Finset.mem_singleton.mp hCs, partProximity_def]
        refine categoryProximity_eq_zero_of_forall_deaEfficiency_eq_one _ fun c ↦
          deaEfficiency_eq_one_of_min_input ?_ fun d ↦ ?_
        · rcases c with ⟨c, hc⟩
          have hc' : c = 3 ∨ c = 4 ∨ c = 5 := by simpa [p₂] using hc
          rcases hc' with rfl | rfl | rfl <;> norm_num [X]
        · rcases c with ⟨c, hc⟩; rcases d with ⟨d, hd⟩
          have hc' : c = 3 ∨ c = 4 ∨ c = 5 := by simpa [p₂] using hc
          have hd' : d = 3 ∨ d = 4 ∨ d = 5 := by simpa [p₂] using hd
          rcases hc' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;> norm_num [X]
  · intro C _ hge2
    let Cs := C.part 0
    have hCs_mem : Cs ∈ C.parts := C.part_mem.mpr (Finset.mem_univ 0)
    have h0_Cs : (0 : Fin 6) ∈ Cs := C.mem_part (Finset.mem_univ 0)
    obtain ⟨a, ha_Cs, b, hb_Cs, hab⟩ := Finset.one_lt_card.mp (hge2 Cs hCs_mem)
    have ⟨k, hk_Cs, hk0⟩ : ∃ k ∈ Cs, k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, hb_Cs, fun h ↦ hab (ha0.trans h.symm)⟩
      · exact ⟨a, ha_Cs, ha0⟩
    have hpos_Cs : 0 < partProximity X Y
        (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) Cs := by
      rw [partProximity_identity_eq]
      exact categoryProximity_pos_of_dominated_member (s := ⟨0, h0_Cs⟩) (t := ⟨k, hk_Cs⟩)
        (fun h ↦ hk0 (congrArg Subtype.val h).symm)
        (by norm_num [X])
        (by fin_cases k <;> [exact absurd rfl hk0; norm_num [X]; norm_num [X]; norm_num [X];
          norm_num [X]; norm_num [X]])
        (by norm_num [Y])
        (by fin_cases k <;> [exact absurd rfl hk0; norm_num [Y]; norm_num [Y]; norm_num [Y];
          norm_num [Y]; norm_num [Y]])
    rw [classificationProximity_def]
    exact lt_of_lt_of_le hpos_Cs
      (Finset.single_le_sum (fun q _ ↦ partProximity_nonneg X Y _ q) hCs_mem)

end Papers.arxiv_2209_01052
