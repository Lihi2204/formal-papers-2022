module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "An Efficient Method for Quantifying the Aggregate Flexibility of Plug-in Electric
   Vehicle Populations", arXiv:2207.07067 (v1), https://arxiv.org/abs/2207.07067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07067.InnerApprox
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Analysis.Convex.Combination

/-!
# Outer Approximation of Aggregate EV Flexibility Sets

Formalizes the AH-polytope outer approximation dual containment theorem, invertible linear
specialization, strictly diagonally dominant convex program, and lifted linear-program
equivalence from Feras Al Taha, Tyrone Vincent, and Eilyan Bitar, *"An Efficient Method for
Quantifying the Aggregate Flexibility of Plug-in Electric Vehicle Populations"*
(`arXiv:2207.07067v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `sum_affineImage_inv_card_smul`, `aggregateSet_subset_affineImage_of_forall_subset`,
  `smul_matrixPolyhedron`, `inv_card_smul_matrixPolyhedron`,
  `subset_neg_mulVec_add_inv_card_smul_of_left_inv`.
- `outerContainment_of_feasible`, `outerContainment_fin_of_feasible`,
  `outerContainment_of_isUnit`, `outerContainment_of_det_ne_zero`.
- `IsOuterDiagDomLPFeasible`, `IsOuterDiagDomLPFeasible.isStrictlyRowDiagDominant`,
  `IsOuterDiagDomLPFeasible.subset`, `IsOuterDiagDomLPFeasible.setVolume`,
  `volumeRatio_affine_of_isOuterDiagDomLPFeasible`,
  `isOuterDiagDomLPFeasible_const_of_le_inv_card`.
- `IsOuterDiagDomLPOptimal`, `IsOuterLiftedLPFeasible`, `IsOuterLiftedLPOptimal`,
  `exists_isOuterLiftedLPFeasible_iff`, `exists_isOuterLiftedLPOptimal_iff`,
  `sSup_trace_isOuterLiftedLPFeasible_eq`.

## Source correspondence

- `Outer_Approximation.tex`:
  `\label{sec:outer approximation results}`,
  `\label{eq:outer_LP}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07067

open Set
open scoped Matrix Pointwise

/-! ### 1. Individual-to-Aggregate Closed-Form Minkowski Sum -/

/-- For a nonempty finite index type `ι` and a convex base set `U₀`, the Minkowski sum of
individual affine images `β i + (|ι|⁻¹ • Q) U₀` equals `(∑ i, β i) + Q U₀`. -/
theorem sum_affineImage_inv_card_smul {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n]
    (β : ι → n → ℝ) (Q : Matrix n n ℝ) {U₀ : Set (n → ℝ)} (hU₀ : Convex ℝ U₀) :
    aggregateSet (fun i ↦ affineImage (β i) ((Fintype.card ι : ℝ)⁻¹ • Q) U₀) =
      affineImage (∑ i, β i) Q U₀ := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := hN_pos.ne'
  ext y
  simp only [mem_aggregateSet_iff, mem_affineImage_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    choose u hu hveq using hv
    refine ⟨(Fintype.card ι : ℝ)⁻¹ • ∑ i, u i, ?_, ?_⟩
    · rw [Finset.smul_sum]
      exact hU₀.sum_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN0])
        fun i _ ↦ hu i
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.smul_mulVec, hveq i]
  · rintro ⟨u₀, hu₀, rfl⟩
    refine ⟨fun i ↦ β i + ((Fintype.card ι : ℝ)⁻¹ • Q) *ᵥ u₀, fun i ↦ ⟨u₀, hu₀, rfl⟩, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Matrix.smul_mulVec,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul]

/-- If `U₀` is convex and each `U i` is contained in `β i + (|ι|⁻¹ • Q) U₀`, then the Minkowski
sum `aggregateSet U` is contained in `(∑ i, β i) + Q U₀`. -/
theorem aggregateSet_subset_affineImage_of_forall_subset {ι n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] {U : ι → Set (n → ℝ)} {β : ι → n → ℝ} {Q : Matrix n n ℝ} {U₀ : Set (n → ℝ)}
    (hU₀ : Convex ℝ U₀)
    (hsub : ∀ i, U i ⊆ affineImage (β i) ((Fintype.card ι : ℝ)⁻¹ • Q) U₀) :
    aggregateSet U ⊆ affineImage (∑ i, β i) Q U₀ := by
  rw [← sum_affineImage_inv_card_smul β Q hU₀]
  exact aggregateSet_mono hsub

/-! ### 2. Scaled H-Polyhedra and Left-Inverse Rearrangement -/

/-- Positive scalar dilation of an H-polyhedron scales the right-hand side vector:
`α • {u | H *ᵥ u ≤ h₀} = {u | H *ᵥ u ≤ α • h₀}` for `0 < α`. -/
theorem smul_matrixPolyhedron {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (h₀ : m → ℝ)
    {α : ℝ} (hα : 0 < α) :
    α • Matrix.matrixPolyhedron H h₀ = Matrix.matrixPolyhedron H (α • h₀) := by
  ext y
  simp only [Set.mem_smul_set, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩ r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx r) hα.le
  · intro hy
    refine ⟨α⁻¹ • y, fun r ↦ ?_, smul_inv_smul₀ hα.ne' y⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hα]
    exact hy r

/-- Scaling an H-polyhedron by `|ι|⁻¹` scales its right-hand side vector by `|ι|⁻¹`. -/
theorem inv_card_smul_matrixPolyhedron {ι m n : Type*} [Fintype ι] [Nonempty ι] [Fintype n]
    (H : Matrix m n ℝ) (h₀ : m → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ • Matrix.matrixPolyhedron H h₀ =
      Matrix.matrixPolyhedron H ((Fintype.card ι : ℝ)⁻¹ • h₀) :=
  smul_matrixPolyhedron H h₀ (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Left-multiplying `γᵢ + Γ Uᵢ ⊆ |ι|⁻¹ • U₀` by `Q` when `1 = Q * Γ` yields
`Uᵢ ⊆ -(Q *ᵥ γᵢ) + (|ι|⁻¹ • Q) U₀`. -/
theorem subset_neg_mulVec_add_inv_card_smul_of_left_inv {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {Q Γ : Matrix n n ℝ} (hQΓ : (1 : Matrix n n ℝ) = Q * Γ) {γᵢ : n → ℝ}
    {Uᵢ U₀ : Set (n → ℝ)} (hsub : affineImage γᵢ Γ Uᵢ ⊆ (Fintype.card ι : ℝ)⁻¹ • U₀) :
    Uᵢ ⊆ affineImage (-(Q *ᵥ γᵢ)) ((Fintype.card ι : ℝ)⁻¹ • Q) U₀ := by
  intro uᵢ huᵢ
  obtain ⟨u₀, hu₀, heq⟩ := hsub (mem_affineImage_iff.mpr ⟨uᵢ, huᵢ, rfl⟩)
  refine mem_affineImage_iff.mpr ⟨u₀, hu₀, ?_⟩
  have hmul : Q *ᵥ ((Fintype.card ι : ℝ)⁻¹ • u₀) = Q *ᵥ (γᵢ + Γ *ᵥ uᵢ) :=
    congrArg (Q *ᵥ ·) heq
  rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← hQΓ, Matrix.one_mulVec] at hmul
  rw [hmul, neg_add_cancel_left]

/-! ### 3. Outer Containment of Sums of H-Polytopes in an AH-Polytope -/

/-- Sufficient dual conditions for containing a Minkowski sum of H-polyhedra inside an affine
image `qBar + Q * {u | H *ᵥ u ≤ h₀}`. -/
theorem outerContainment_of_feasible {ι m n : Type*} [Fintype ι] [Nonempty ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {qBar : n → ℝ} {Q : Matrix n n ℝ}
    (hfeas : ∃ (Γ : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ),
      qBar = -(Q *ᵥ ∑ i, γ i) ∧ (1 : Matrix n n ℝ) = Q * Γ ∧
        (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Γ) ∧
        (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i)) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆
      affineImage qBar Q (Matrix.matrixPolyhedron H h₀) := by
  rcases hfeas with ⟨Γ, γ, Λ, rfl, hQΓ, hΛ_nonneg, hΛH, hΛh⟩
  have hindiv : ∀ i, Matrix.matrixPolyhedron H (h i) ⊆
      affineImage (-(Q *ᵥ γ i)) ((Fintype.card ι : ℝ)⁻¹ • Q)
        (Matrix.matrixPolyhedron H h₀) := by
    intro i
    refine subset_neg_mulVec_add_inv_card_smul_of_left_inv hQΓ ?_
    rw [inv_card_smul_matrixPolyhedron]
    exact affineImage_matrixPolyhedron_subset_of_dual ⟨Λ i, hΛ_nonneg i, hΛH i, hΛh i⟩
  have hsum : (∑ i, -(Q *ᵥ γ i)) = -(Q *ᵥ ∑ i, γ i) := by
    rw [Finset.sum_neg_distrib, Matrix.mulVec_sum]
  rw [← hsum]
  exact aggregateSet_subset_affineImage_of_forall_subset
    (Matrix.convex_matrixPolyhedron H h₀) hindiv

/-- Specialization of `outerContainment_of_feasible` to `Fin N` for `0 < N`. -/
theorem outerContainment_fin_of_feasible {N : ℕ} (hN : 0 < N) {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : Fin N → m → ℝ}
    {qBar : n → ℝ} {Q : Matrix n n ℝ}
    (hfeas : ∃ (Γ : Matrix n n ℝ) (γ : Fin N → n → ℝ) (Λ : Fin N → Matrix m m ℝ),
      qBar = -(Q *ᵥ ∑ i, γ i) ∧ (1 : Matrix n n ℝ) = Q * Γ ∧
        (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Γ) ∧
        (∀ i, Λ i *ᵥ h i ≤ (N : ℝ)⁻¹ • h₀ - H *ᵥ γ i)) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆
      affineImage qBar Q (Matrix.matrixPolyhedron H h₀) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine outerContainment_of_feasible ?_
  simpa only [Fintype.card_fin] using hfeas

/-! ### 4. Invertible Linear Outer Containment -/

/-- Sufficient linear conditions in `Q⁻¹`, `γ`, and `Λ` for `∑ i, U i ⊆ Q U₀` when `IsUnit Q`. -/
theorem outerContainment_of_isUnit {ι m n : Type*} [Fintype ι] [Nonempty ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {Q : Matrix n n ℝ} (hQ : IsUnit Q)
    (hfeas : ∃ (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ),
      (0 : n → ℝ) = ∑ i, γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Q⁻¹) ∧
        (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i)) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆
      affineImage 0 Q (Matrix.matrixPolyhedron H h₀) := by
  rcases hfeas with ⟨γ, Λ, hγ, hΛ_nonneg, hΛH, hΛh⟩
  refine outerContainment_of_feasible ⟨Q⁻¹, γ, Λ, ?_, ?_, hΛ_nonneg, hΛH, hΛh⟩
  · rw [← hγ, Matrix.mulVec_zero, neg_zero]
  · exact (Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)).symm

/-- Sufficient linear conditions in `Q⁻¹`, `γ`, and `Λ` for `∑ i, U i ⊆ Q U₀` when
`Q.det ≠ 0`. -/
theorem outerContainment_of_det_ne_zero {ι m n : Type*} [Fintype ι] [Nonempty ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.det ≠ 0)
    (hfeas : ∃ (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ),
      (0 : n → ℝ) = ∑ i, γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Q⁻¹) ∧
        (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i)) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆
      affineImage 0 Q (Matrix.matrixPolyhedron H h₀) :=
  outerContainment_of_isUnit ((Matrix.isUnit_iff_isUnit_det Q).mpr hQ.isUnit) hfeas

/-! ### 5. Strictly Diagonally Dominant Outer Approximation Program -/

/-- Feasibility predicate for the strictly diagonally dominant outer approximation program with
margin parameter `ε > 0` and inverse scaling matrix `Z = Q⁻¹`. -/
def IsOuterDiagDomLPFeasible {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
    (∀ i, Λ i * H = H * Z) ∧
    (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
    (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, |Z j k| ≤ Z j j)

/-- Definitional equality for `IsOuterDiagDomLPFeasible`. -/
lemma isOuterDiagDomLPFeasible_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) :
    IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ = (0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Z) ∧
      (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
      (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, |Z j k| ≤ Z j j)) := by rfl
/-- Characterization of `IsOuterDiagDomLPFeasible`. -/
@[simp, grind =] lemma isOuterDiagDomLPFeasible_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ↔ 0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Z) ∧
      (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
      (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, |Z j k| ≤ Z j j) := by rfl

section DiagDomProjections
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
  {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
  {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ}

/-- Positivity of the diagonal-dominance margin `ε` from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.eps_pos (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    0 < ε := (isOuterDiagDomLPFeasible_iff.mp hf).1
/-- Zero-sum shift condition `0 = ∑ i, γ i` from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.zero_eq_sum (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    (0 : n → ℝ) = ∑ i, γ i := (isOuterDiagDomLPFeasible_iff.mp hf).2.1
/-- Entrywise nonnegativity of dual multipliers from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.nonneg (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    ∀ i r c, 0 ≤ Λ i r c := (isOuterDiagDomLPFeasible_iff.mp hf).2.2.1
/-- Linear compatibility equality `Λ i * H = H * Z` from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.mul_eq (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    ∀ i, Λ i * H = H * Z := (isOuterDiagDomLPFeasible_iff.mp hf).2.2.2.1
/-- Right-hand-side dual inequality from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.mulVec_le (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    ∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i :=
  (isOuterDiagDomLPFeasible_iff.mp hf).2.2.2.2.1
/-- Diagonal-dominance margin inequality from `IsOuterDiagDomLPFeasible`. -/
lemma IsOuterDiagDomLPFeasible.diag_dom_le (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    ∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, |Z j k| ≤ Z j j :=
  (isOuterDiagDomLPFeasible_iff.mp hf).2.2.2.2.2

/-- Every diagonal entry of `Z` in a feasible outer program is strictly positive. -/
theorem IsOuterDiagDomLPFeasible.diag_pos (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ)
    (j : n) : 0 < Z j j := by
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, |Z j k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [hf.eps_pos, hf.diag_dom_le j]

/-- Every row diagonal-dominance margin of `Z` is at least `ε`. -/
theorem IsOuterDiagDomLPFeasible.le_rowDomMargin
    (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) (j : n) : ε ≤ Z.rowDomMargin j := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def, Real.norm_eq_abs,
    abs_of_pos (hf.diag_pos j)]
  simp_rw [Real.norm_eq_abs]; linarith [hf.diag_dom_le j]

/-- Any feasible `Z` in `IsOuterDiagDomLPFeasible` is strictly row diagonally dominant. -/
theorem IsOuterDiagDomLPFeasible.isStrictlyRowDiagDominant
    (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) : Z.IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hf.eps_pos hf.le_rowDomMargin

/-- Any feasible `Z` in `IsOuterDiagDomLPFeasible` has nonzero determinant. -/
theorem IsOuterDiagDomLPFeasible.det_ne_zero (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    Z.det ≠ 0 := hf.isStrictlyRowDiagDominant.det_ne_zero

/-- Any feasible `Z` in `IsOuterDiagDomLPFeasible` is a unit in `Matrix n n ℝ`. -/
theorem IsOuterDiagDomLPFeasible.isUnit (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    IsUnit Z := hf.isStrictlyRowDiagDominant.isUnit

/-- The nonsingular inverse `Z⁻¹` of any feasible `Z` is a unit in `Matrix n n ℝ`. -/
theorem IsOuterDiagDomLPFeasible.isUnit_inv (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    IsUnit Z⁻¹ := by
  have hd : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hf.isUnit
  exact ⟨⟨Z⁻¹, Z, Matrix.nonsing_inv_mul Z hd, Matrix.mul_nonsing_inv Z hd⟩, rfl⟩

/-- Double inverse identity `(Z⁻¹)⁻¹ = Z` for any feasible `Z`. -/
theorem IsOuterDiagDomLPFeasible.inv_inv (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    (Z⁻¹)⁻¹ = Z := by
  have hdZ : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hf.isUnit
  have hdZinv : IsUnit (Z⁻¹).det := (Matrix.isUnit_iff_isUnit_det Z⁻¹).mp hf.isUnit_inv
  calc
    (Z⁻¹)⁻¹ = (Z⁻¹)⁻¹ * (Z⁻¹ * Z) := by rw [Matrix.nonsing_inv_mul Z hdZ, mul_one]
    _ = ((Z⁻¹)⁻¹ * Z⁻¹) * Z := (Matrix.mul_assoc _ _ _).symm
    _ = Z := by rw [Matrix.nonsing_inv_mul Z⁻¹ hdZinv, one_mul]

/-- Soundness of the strictly diagonally dominant outer approximation program:
`∑ i, U i ⊆ Z⁻¹ U₀`. -/
theorem IsOuterDiagDomLPFeasible.subset [Nonempty ι]
    (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆
      affineImage 0 Z⁻¹ (Matrix.matrixPolyhedron H h₀) := by
  refine outerContainment_of_isUnit hf.isUnit_inv ⟨γ, Λ, hf.zero_eq_sum, hf.nonneg, ?_,
    hf.mulVec_le⟩
  intro i; rw [hf.inv_inv]; exact hf.mul_eq i

/-- Volume of the outer approximation `Z⁻¹ U₀` produced by `IsOuterDiagDomLPFeasible`:
`Vol(Z⁻¹ U₀) = |det Z|⁻¹ * Vol(U₀)`. -/
theorem IsOuterDiagDomLPFeasible.setVolume (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    setVolume (affineImage 0 Z⁻¹ (Matrix.matrixPolyhedron H h₀)) =
      |Z.det|⁻¹ * setVolume (Matrix.matrixPolyhedron H h₀) := by
  rw [affineImage_def, setVolume_image_inv 0 hf.det_ne_zero]

/-- Volume ratio between an affine inner approximation `pBar + P U₀` and the outer
approximation `Z⁻¹ U₀` when `Vol(U₀) ≠ 0`. -/
theorem volumeRatio_affine_of_isOuterDiagDomLPFeasible
    (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) (pBar : n → ℝ) (P : Matrix n n ℝ)
    (hU₀ : setVolume (Matrix.matrixPolyhedron H h₀) ≠ 0) :
    volumeRatio (affineImage pBar P (Matrix.matrixPolyhedron H h₀))
        (affineImage 0 Z⁻¹ (Matrix.matrixPolyhedron H h₀)) =
      |P.det| * |Z.det| := by
  rw [volumeRatio_apply, affineImage_def, setVolume_image_affine pBar P, hf.setVolume,
    mul_div_mul_right _ _ hU₀, div_inv_eq_mul]

end DiagDomProjections

/-- Homogeneous-population feasibility witness: for any finite `ι` and any margin
`0 < ε ≤ |ι|⁻¹`, setting `Z = |ι|⁻¹ • I`, `γ = 0`, and `Λ i = |ι|⁻¹ • I` is feasible when
`h i = h₀` for all `i`. -/
theorem isOuterDiagDomLPFeasible_const_of_le_inv_card {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ (Fintype.card ι : ℝ)⁻¹) :
    IsOuterDiagDomLPFeasible H h₀ (fun _ : ι ↦ h₀) ε
      ((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix n n ℝ)) 0
      (fun _ ↦ (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix m m ℝ)) := by
  have hinv_nonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))
  refine isOuterDiagDomLPFeasible_iff.mpr ⟨hε_pos, by simp, fun _ r c ↦ ?_,
    fun _ ↦ by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one],
    fun _ ↦ by
      rw [Pi.zero_apply, Matrix.mulVec_zero, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec],
    fun j ↦ ?_⟩
  · by_cases hrc : r = c <;> simp [hrc, hinv_nonneg]
  · have hsum0 : (∑ k ∈ Finset.univ.erase j,
        |((Fintype.card ι : ℝ)⁻¹ • (1 : Matrix n n ℝ)) j k|) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
    rw [hsum0, add_zero]; simpa using hε_le

/-! ### 6. Linear-Program Epigraph Reformulation and Optimality Equivalence -/

/-- Optimality predicate for the strictly diagonally dominant outer program maximizing
`Tr(Z)`. -/
def IsOuterDiagDomLPOptimal {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ∧
    ∀ Z' γ' Λ', IsOuterDiagDomLPFeasible H h₀ h ε Z' γ' Λ' → Z'.trace ≤ Z.trace
/-- Definitional equality for `IsOuterDiagDomLPOptimal`. -/
lemma isOuterDiagDomLPOptimal_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) :
    IsOuterDiagDomLPOptimal H h₀ h ε Z γ Λ = (IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ∧
      ∀ Z' γ' Λ', IsOuterDiagDomLPFeasible H h₀ h ε Z' γ' Λ' → Z'.trace ≤ Z.trace) := by rfl
/-- Characterization of `IsOuterDiagDomLPOptimal`. -/
@[simp, grind =] lemma isOuterDiagDomLPOptimal_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    IsOuterDiagDomLPOptimal H h₀ h ε Z γ Λ ↔ IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ∧
      ∀ Z' γ' Λ', IsOuterDiagDomLPFeasible H h₀ h ε Z' γ' Λ' → Z'.trace ≤ Z.trace := by rfl

/-- Feasibility predicate for the pure linear-program epigraph reformulation introducing
auxiliary off-diagonal upper bounds `W : Matrix n n ℝ` with `-W j k ≤ Z j k ≤ W j k` (`k ≠ j`)
and `ε + ∑ k ≠ j, W j k ≤ Z j j`. -/
def IsOuterLiftedLPFeasible {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z W : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧ (∀ i r c, 0 ≤ Λ i r c) ∧
    (∀ i, Λ i * H = H * Z) ∧
    (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
    (∀ j k : n, k ≠ j → -W j k ≤ Z j k ∧ Z j k ≤ W j k) ∧
    (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, W j k ≤ Z j j)
/-- Definitional equality for `IsOuterLiftedLPFeasible`. -/
lemma isOuterLiftedLPFeasible_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z W : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) :
    IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ = (0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Z) ∧
      (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
      (∀ j k : n, k ≠ j → -W j k ≤ Z j k ∧ Z j k ≤ W j k) ∧
      (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, W j k ≤ Z j j)) := by rfl
/-- Characterization of `IsOuterLiftedLPFeasible`. -/
@[simp, grind =] lemma isOuterLiftedLPFeasible_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z W : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ↔ 0 < ε ∧ (0 : n → ℝ) = ∑ i, γ i ∧
      (∀ i r c, 0 ≤ Λ i r c) ∧ (∀ i, Λ i * H = H * Z) ∧
      (∀ i, Λ i *ᵥ h i ≤ (Fintype.card ι : ℝ)⁻¹ • h₀ - H *ᵥ γ i) ∧
      (∀ j k : n, k ≠ j → -W j k ≤ Z j k ∧ Z j k ≤ W j k) ∧
      (∀ j : n, ε + ∑ k ∈ Finset.univ.erase j, W j k ≤ Z j j) := by rfl

/-- Projecting out the auxiliary epigraph matrix `W` preserves feasibility for
`IsOuterDiagDomLPFeasible`. -/
theorem IsOuterLiftedLPFeasible.to_isOuterDiagDomLPFeasible {ι m n : Type*} [Fintype ι]
    [Fintype m] [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {ε : ℝ} {Z W : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ}
    (hf : IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ) :
    IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ := by
  rcases isOuterLiftedLPFeasible_iff.mp hf with ⟨hε, hγ, hΛ_nonneg, hΛH, hΛh, hW_abs, hW_dom⟩
  refine isOuterDiagDomLPFeasible_iff.mpr ⟨hε, hγ, hΛ_nonneg, hΛH, hΛh, fun j ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.univ.erase j, |Z j k| ≤ ∑ k ∈ Finset.univ.erase j, W j k :=
    Finset.sum_le_sum fun k hk ↦ abs_le.mpr (hW_abs j k (Finset.ne_of_mem_erase hk))
  linarith [hW_dom j]

/-- Setting `W j k = |Z j k|` lifts any feasible solution of `IsOuterDiagDomLPFeasible` to the
pure linear program `IsOuterLiftedLPFeasible`. -/
theorem IsOuterDiagDomLPFeasible.to_isOuterLiftedLPFeasible {ι m n : Type*} [Fintype ι]
    [Fintype m] [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ}
    {ε : ℝ} {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ}
    (hf : IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ) :
    IsOuterLiftedLPFeasible H h₀ h ε Z (Matrix.of fun j k ↦ |Z j k|) γ Λ :=
  isOuterLiftedLPFeasible_iff.mpr
    ⟨hf.eps_pos, hf.zero_eq_sum, hf.nonneg, hf.mul_eq, hf.mulVec_le,
      fun j k _ ↦ ⟨neg_abs_le (Z j k), le_abs_self (Z j k)⟩, fun j ↦ hf.diag_dom_le j⟩

/-- Epigraph linear-program equivalence: `(Z, γ, Λ)` is feasible for the strictly diagonally
dominant outer program if and only if there exists an auxiliary matrix `W` making
`(Z, W, γ, Λ)` feasible for the lifted linear program. -/
theorem exists_isOuterLiftedLPFeasible_iff {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    (∃ W : Matrix n n ℝ, IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ) ↔
      IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ :=
  ⟨fun ⟨_, hf⟩ ↦ hf.to_isOuterDiagDomLPFeasible,
    fun hf ↦ ⟨Matrix.of fun j k ↦ |Z j k|, hf.to_isOuterLiftedLPFeasible⟩⟩

/-- Optimality predicate for the lifted outer linear program maximizing `Tr(Z)`. -/
def IsOuterLiftedLPOptimal {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z W : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) : Prop :=
  IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ∧
    ∀ Z' W' γ' Λ', IsOuterLiftedLPFeasible H h₀ h ε Z' W' γ' Λ' → Z'.trace ≤ Z.trace
/-- Definitional equality for `IsOuterLiftedLPOptimal`. -/
lemma isOuterLiftedLPOptimal_def {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ)
    (Z W : Matrix n n ℝ) (γ : ι → n → ℝ) (Λ : ι → Matrix m m ℝ) :
    IsOuterLiftedLPOptimal H h₀ h ε Z W γ Λ = (IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ∧
      ∀ Z' W' γ' Λ', IsOuterLiftedLPFeasible H h₀ h ε Z' W' γ' Λ' → Z'.trace ≤ Z.trace) := by rfl
/-- Characterization of `IsOuterLiftedLPOptimal`. -/
@[simp, grind =] lemma isOuterLiftedLPOptimal_iff {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z W : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    IsOuterLiftedLPOptimal H h₀ h ε Z W γ Λ ↔ IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ∧
      ∀ Z' W' γ' Λ', IsOuterLiftedLPFeasible H h₀ h ε Z' W' γ' Λ' → Z'.trace ≤ Z.trace := by rfl

/-- Maximizer equivalence between the lifted linear program and the strictly diagonally
dominant outer program. -/
theorem exists_isOuterLiftedLPOptimal_iff {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] {H : Matrix m n ℝ} {h₀ : m → ℝ} {h : ι → m → ℝ} {ε : ℝ}
    {Z : Matrix n n ℝ} {γ : ι → n → ℝ} {Λ : ι → Matrix m m ℝ} :
    (∃ W : Matrix n n ℝ, IsOuterLiftedLPOptimal H h₀ h ε Z W γ Λ) ↔
      IsOuterDiagDomLPOptimal H h₀ h ε Z γ Λ := by
  constructor
  · rintro ⟨_, hfeas, hmax⟩
    exact ⟨hfeas.to_isOuterDiagDomLPFeasible, fun Z' γ' Λ' hfeas' ↦
      hmax Z' (Matrix.of fun j k ↦ |Z' j k|) γ' Λ' hfeas'.to_isOuterLiftedLPFeasible⟩
  · rintro ⟨hfeas, hmax⟩
    exact ⟨Matrix.of fun j k ↦ |Z j k|, hfeas.to_isOuterLiftedLPFeasible,
      fun Z' _ γ' Λ' hfeas' ↦ hmax Z' γ' Λ' hfeas'.to_isOuterDiagDomLPFeasible⟩

/-- Attainable trace objective values coincide for the lifted LP and the strictly diagonally
dominant outer program. -/
theorem trace_set_isOuterLiftedLPFeasible_eq {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ) :
    {t : ℝ | ∃ Z W γ Λ, IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ∧ Z.trace = t} =
      {t : ℝ | ∃ Z γ Λ, IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ∧ Z.trace = t} := by
  ext t; constructor
  · rintro ⟨Z, _, γ, Λ, hf, rfl⟩
    exact ⟨Z, γ, Λ, hf.to_isOuterDiagDomLPFeasible, rfl⟩
  · rintro ⟨Z, γ, Λ, hf, rfl⟩
    exact ⟨Z, Matrix.of fun j k ↦ |Z j k|, γ, Λ, hf.to_isOuterLiftedLPFeasible, rfl⟩

/-- Optimal trace value (`sSup`) equivalence between the lifted LP and the strictly diagonally
dominant outer program. -/
theorem sSup_trace_isOuterLiftedLPFeasible_eq {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [DecidableEq n] (H : Matrix m n ℝ) (h₀ : m → ℝ) (h : ι → m → ℝ) (ε : ℝ) :
    sSup {t : ℝ | ∃ Z W γ Λ, IsOuterLiftedLPFeasible H h₀ h ε Z W γ Λ ∧ Z.trace = t} =
      sSup {t : ℝ | ∃ Z γ Λ, IsOuterDiagDomLPFeasible H h₀ h ε Z γ Λ ∧ Z.trace = t} := by
  rw [trace_set_isOuterLiftedLPFeasible_eq]

end Papers.arxiv_2207_07067
