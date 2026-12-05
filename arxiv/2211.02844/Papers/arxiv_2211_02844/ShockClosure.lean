module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.ShockProjection
public import Papers.arxiv_2211_02844.ShockProcess

/-!
# Duality Matrices and Uniform Telescoping Closure for Open ASEP Shock Measures

Duality matrices (`Papers.arxiv_2211_02844.shockMeasureMatrix`,
`Papers.arxiv_2211_02844.shockDualityMatrix`, `Papers.arxiv_2211_02844.rwShockMeasureMatrix`,
`Papers.arxiv_2211_02844.rwShockDualityMatrix`), Hamiltonian intertwining bridges, all-false
and current expectation evaluation lemmas, and the uniform `1 ≤ N ≤ L` telescoping closure
theorem (`Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMeasureVec`) establishing forward
reverse duality (`Papers.arxiv_2211_02844.isReverseDualOperator_nShock_of_isShockStable`)
without bunch-partition combinatorics (`arXiv:2211.02844v1`, Sections 3 and 4).

## Main declarations

- **Duality matrices & bridges**: `Papers.arxiv_2211_02844.shockMeasureMatrix`,
  `Papers.arxiv_2211_02844.shockDualityMatrix`,
  `Papers.arxiv_2211_02844.rwShockMeasureMatrix`,
  `Papers.arxiv_2211_02844.rwShockDualityMatrix`,
  `Papers.arxiv_2211_02844.isReverseDualOperator_reindex_iff`,
  `Papers.arxiv_2211_02844.intertwine_iff_asepHamiltonian`,
  `Papers.arxiv_2211_02844.isReverseDualOperator_of_intertwine`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_rwMatrix_of_div_pos`.
- **Boundary and expectation evaluation**:
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_ketProd_allFalse`,
  `Papers.arxiv_2211_02844.sum_shockMeasureVec_mul_occInd`,
  `Papers.arxiv_2211_02844.expectation_instCurrBulk_ketProd`,
  `Papers.arxiv_2211_02844.expectation_leftCurr_ketProd`,
  `Papers.arxiv_2211_02844.expectation_rightCurr_ketProd`,
  `Papers.arxiv_2211_02844.expectations_of_intertwine`.
- **Uniform telescoping closure (`1 ≤ N ≤ L`, `2 ≤ L`)**:
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMeasureVec`,
  `Papers.arxiv_2211_02844.intertwine_nShock_of_isShockStable`,
  `Papers.arxiv_2211_02844.isReverseDualOperator_nShock_of_isShockStable`.

## Source correspondence

`main.tex`:
- Section 3 (`\label{Theo:TRD1shock}`, ll. 1287–1425) and Section 4
  (ll. 1949–2445): `Papers.arxiv_2211_02844.shockMeasureMatrix`,
  `Papers.arxiv_2211_02844.shockDualityMatrix`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMeasureVec`,
  `Papers.arxiv_2211_02844.intertwine_nShock_of_isShockStable`,
  `Papers.arxiv_2211_02844.isReverseDualOperator_nShock_of_isShockStable`.

## Formalization notes

None in the forward closure identity of this module (see `Papers/arxiv_2211_02844/README.md`
`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Duality matrices, reindexing, and Hamiltonian intertwining bridges -/

section DualityMatrices

/-- Shock measure matrix `S_{x,η} = μ^x(η)` with rows indexed by `ShockConfig L N`. -/
noncomputable def shockMeasureMatrix {L N : ℕ} (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) :
    Matrix (ShockConfig L N) (SpinConfig L) ℝ :=
  Matrix.of fun x η ↦ shockMeasureVec x ρ ρStar η

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockMeasureMatrix`. -/
lemma shockMeasureMatrix_def {L N : ℕ} (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) :
    shockMeasureMatrix (L := L) ρ ρStar = Matrix.of fun x η ↦ shockMeasureVec x ρ ρStar η := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.shockMeasureMatrix`. -/
@[simp, grind =]
lemma shockMeasureMatrix_apply {L N : ℕ} (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ)
    (x : ShockConfig L N) (η : SpinConfig L) :
    shockMeasureMatrix ρ ρStar x η = shockMeasureVec x ρ ρStar η := rfl

/-- Shock reverse-duality matrix `R_{x,η} = shockRevWeight d x * μ^x(η)`. -/
noncomputable def shockDualityMatrix {L N : ℕ} (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) : Matrix (ShockConfig L N) (SpinConfig L) ℝ :=
  Matrix.of fun x η ↦ shockRevWeight d x * shockMeasureVec x ρ ρStar η

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockDualityMatrix`. -/
lemma shockDualityMatrix_def {L N : ℕ} (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) :
    shockDualityMatrix (L := L) d ρ ρStar =
      Matrix.of fun x η ↦ shockRevWeight d x * shockMeasureVec x ρ ρStar η := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.shockDualityMatrix`. -/
@[simp, grind =]
lemma shockDualityMatrix_apply {L N : ℕ} (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) (x : ShockConfig L N) (η : SpinConfig L) :
    shockDualityMatrix d ρ ρStar x η = shockRevWeight d x * shockMeasureVec x ρ ρStar η := rfl

/-- Single-shock measure matrix `S_{x,η} = μ^x(η)` indexed by `x : Fin L`. -/
noncomputable def rwShockMeasureMatrix (L : ℕ) (ρ0 ρ1 ρStar : ℝ) :
    Matrix (Fin L) (SpinConfig L) ℝ :=
  Matrix.of fun x η ↦ shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwShockMeasureMatrix`. -/
lemma rwShockMeasureMatrix_def (L : ℕ) (ρ0 ρ1 ρStar : ℝ) :
    rwShockMeasureMatrix L ρ0 ρ1 ρStar =
      Matrix.of fun x η ↦
        shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.rwShockMeasureMatrix`. -/
@[simp, grind =]
lemma rwShockMeasureMatrix_apply (L : ℕ) (ρ0 ρ1 ρStar : ℝ) (x : Fin L) (η : SpinConfig L) :
    rwShockMeasureMatrix L ρ0 ρ1 ρStar x η =
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η := rfl

/-- Single-shock reverse-duality matrix `R_{x,η} = d_1^{2x} * μ^x(η)`. -/
noncomputable def rwShockDualityMatrix (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) :
    Matrix (Fin L) (SpinConfig L) ℝ :=
  Matrix.of fun x η ↦
    d1 ^ (2 * x.val) * shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwShockDualityMatrix`. -/
lemma rwShockDualityMatrix_def (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) :
    rwShockDualityMatrix L d1 ρ0 ρ1 ρStar = Matrix.of fun x η ↦
      d1 ^ (2 * x.val) *
        shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.rwShockDualityMatrix`. -/
@[simp, grind =]
lemma rwShockDualityMatrix_apply (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) (x : Fin L) (η : SpinConfig L) :
    rwShockDualityMatrix L d1 ρ0 ρ1 ρStar x η =
      d1 ^ (2 * x.val) *
        shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] η := rfl

/-- Reindexing invariance of `IsReverseDualOperator` under a row-index equivalence `e : X ≃ X'`.
-/
theorem isReverseDualOperator_reindex_iff {X X' Y : Type*} [Fintype X] [Fintype X']
    [Fintype Y] (e : X ≃ X') (Q : Matrix X X ℝ) (W : Matrix Y Y ℝ) (R : Matrix X Y ℝ) :
    IsReverseDualOperator (Matrix.reindex e e Q) W (Matrix.reindex e (Equiv.refl Y) R) ↔
      IsReverseDualOperator Q W R := by
  rw [isReverseDualOperator_iff, isReverseDualOperator_iff]
  constructor
  · intro h
    ext x y
    have hent := congrFun (congrFun h (e x)) y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply] at hent
    rw [← (Equiv.sum_comp e.symm (fun u : X ↦ Q u x * R u y)).symm] at hent
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hent
  · intro h
    ext x' y
    have hent := congrFun (congrFun h (e.symm x')) y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [← (Equiv.sum_comp e.symm (fun u : X ↦ Q u (e.symm x') * R u y)).symm]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hent

/-- Equivalence between `μ * W = Q * μ` and the row-wise Hamiltonian closure
`asepHamiltonian *ᵥ μ x = - ∑ y, Q x y • μ y`. -/
theorem intertwine_iff_asepHamiltonian {X : Type*} [Fintype X] {L : ℕ} (hL : 2 ≤ L)
    (r ℓ α β γ δ : ℝ) (Q : Matrix X X ℝ) (μ : Matrix X (SpinConfig L) ℝ) :
    μ * asepMatrix hL r ℓ α β γ δ = Q * μ ↔
      ∀ x : X, asepHamiltonian hL r ℓ α β γ δ *ᵥ μ x = -∑ y : X, Q x y • μ y := by
  rw [intertwine_iff_generatorHamiltonian, Matrix.generatorHamiltonian_def,
    ← asepHamiltonian_def]
  constructor
  · intro h x
    ext η
    have hent := congrFun (congrFun h η) x
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.generatorHamiltonian_apply] at hent
    have hLhs : (asepHamiltonian hL r ℓ α β γ δ *ᵥ μ x) η =
        ∑ η', asepHamiltonian hL r ℓ α β γ δ η η' * μ x η' := rfl
    have hRhs : (-∑ y : X, Q x y • μ y) η = -∑ y : X, μ y η * Q x y := by
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [hLhs, hRhs, hent]
    simp [Finset.sum_neg_distrib, mul_neg]
  · intro h
    ext η x
    have hent := congrFun (h x) η
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hent
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Matrix.generatorHamiltonian_apply]; ring

/-- Intertwining `μ * W = Q * μ` plus reversibility of `Q` w.r.t. `π` implies
`IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y)`. -/
theorem isReverseDualOperator_of_intertwine {X Y : Type*} [Fintype X] [Fintype Y]
    {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ} {π : X → ℝ} {μ : Matrix X Y ℝ}
    (hrev : IsReversibleMeasure Q π) (hInt : μ * W = Q * μ) :
    IsReverseDualOperator Q W (Matrix.of fun x y ↦ π x * μ x y) := by
  rw [isReverseDualOperator_iff]
  ext x y
  have hent := congrFun (congrFun hInt x) y
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply] at hent ⊢
  calc ∑ y' : Y, (π x * μ x y') * W y' y
      = π x * ∑ y' : Y, μ x y' * W y' y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = π x * ∑ x' : X, Q x x' * μ x' y := by rw [hent]
    _ = ∑ x' : X, (π x * Q x x') * μ x' y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ x' : X, Q x' x * (π x' * μ x' y) :=
          Finset.sum_congr rfl fun x' _ ↦ by rw [← hrev x' x]; ring

/-- Reversibility of `rwMatrix dL dR L` with respect to `x ↦ rwAsym dL dR ^ (2 * x.val)` whenever
`dL ≠ 0` and `0 ≤ dR / dL`. -/
theorem isReversibleMeasure_rwMatrix_of_div_pos {dL dR : ℝ} {L : ℕ} (hdL : dL ≠ 0)
    (hdiv : 0 ≤ dR / dL) :
    IsReversibleMeasure (rwMatrix dL dR L) (fun x : Fin L ↦ rwAsym dL dR ^ (2 * x.val)) := by
  have hsq : rwAsym dL dR ^ 2 * dL = dR := by
    rw [rwAsym_def, Real.sq_sqrt hdiv, div_mul_cancel₀ _ hdL]
  have hrev := isReversibleMeasure_shockMatrix (L := L)
    (dL := fun _ : Fin 1 ↦ dL) (dR := fun _ : Fin 1 ↦ dR) (d := fun _ : Fin 1 ↦ rwAsym dL dR)
    (fun _ ↦ hsq)
  rw [isReversibleMeasure_iff] at hrev ⊢
  intro x y
  have hxy := hrev ((shockConfigOneEquiv L).symm x) ((shockConfigOneEquiv L).symm y)
  have heq : ∀ u v : Fin L,
      shockMatrix (fun _ : Fin 1 ↦ dL) (fun _ : Fin 1 ↦ dR) L
          ((shockConfigOneEquiv L).symm u) ((shockConfigOneEquiv L).symm v) =
        rwMatrix dL dR L u v := fun u v ↦ by
    have hre := congrFun (congrFun (shockMatrix_one_eq_rwMatrix (fun _ ↦ dL) (fun _ ↦ dR) L) u) v
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hre
  have hw : ∀ u : Fin L,
      shockRevWeight (fun _ : Fin 1 ↦ rwAsym dL dR) ((shockConfigOneEquiv L).symm u) =
        rwAsym dL dR ^ (2 * u.val) := fun u ↦ by
    rw [shockRevWeight_apply, Fin.prod_univ_one, shockConfigOneEquiv_symm_apply]
  rwa [heq, heq, hw, hw] at hxy

end DualityMatrices

/-! ### 2. Boundary and expectation evaluation helpers -/

section EvaluationHelpers

/-- Evaluation of `asepHamiltonian *ᵥ ketProd v` at the all-empty configuration `fun _ ↦ false`.
-/
theorem asepHamiltonian_mulVec_ketProd_allFalse {L : ℕ} (hL : 2 ≤ L)
    (r ℓ α β γ δ : ℝ) (v : Fin L → Bool → ℝ) :
    (asepHamiltonian hL r ℓ α β γ δ *ᵥ ketProd v) (fun _ ↦ false) =
      (α * v ⟨0, by omega⟩ false - γ * v ⟨0, by omega⟩ true) *
          ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, v j false +
        (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩, v j false) *
          (δ * v ⟨L - 1, by omega⟩ false - β * v ⟨L - 1, by omega⟩ true) := by
  let η0 : SpinConfig L := fun _ ↦ false
  rw [asepHamiltonian_eq_sum_hBulk_hEdge, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.sum_mulVec, Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  have hbulk : (∑ k : Fin L,
      ((if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ ketProd v) η0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val + 1 < L
    · rw [dite_eq_left hk, bondOp_mulVec_ketProd_apply, hBulkMat_mulVec_pairKet]; simp [η0]
    · rw [dite_eq_right hk, Matrix.zero_mulVec, Pi.zero_apply]
  have hm : (localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) *ᵥ ketProd v) η0 =
      (α * v ⟨0, by omega⟩ false - γ * v ⟨0, by omega⟩ true) *
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, v j false := by
    rw [localOp_mulVec_ketProd, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩),
      Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          Function.update v ⟨0, by omega⟩ (hMinusMat r ℓ α γ *ᵥ v ⟨0, by omega⟩) j (η0 j) =
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, v j false :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    congr 1
    simp [η0, Matrix.mulVec, dotProduct, hMinusMat_apply]; ring
  have hp : (localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) *ᵥ ketProd v) η0 =
      (∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩, v j false) *
        (δ * v ⟨L - 1, by omega⟩ false - β * v ⟨L - 1, by omega⟩ true) := by
    rw [localOp_mulVec_ketProd, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨L - 1, by omega⟩),
      Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩,
          Function.update v ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ *ᵥ v ⟨L - 1, by omega⟩) j
            (η0 j) =
        ∏ j ∈ Finset.univ.erase ⟨L - 1, by omega⟩, v j false :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, mul_comm]
    congr 1
    simp [η0, Matrix.mulVec, dotProduct, hPlusMat_apply]; ring
  rw [hbulk, zero_add, hm, hp]

/-- Expectation of single-site occupation `occInd (η k)` under `shockMeasureVec x ρ ρStar`. -/
theorem sum_shockMeasureVec_mul_occInd {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (k : Fin L) :
    ∑ η : SpinConfig L, shockMeasureVec x ρ ρStar η * occInd (η k) =
      shockSiteDensity x ρ ρStar k := by
  let v : Fin L → Bool → ℝ := fun j ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar j)
  let w : Fin L → Bool → ℝ := Function.update v k (fun b ↦ v k b * occInd b)
  have hpt : ∀ η : SpinConfig L, shockMeasureVec x ρ ρStar η * occInd (η k) = ketProd w η := by
    intro η
    rw [shockMeasureVec_def, ketProd_apply, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k, w j (η j) =
        ∏ j ∈ Finset.univ.erase k, v j (η j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        dsimp only [w]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    dsimp only [w]
    rw [Function.update_self]
    ring
  simp_rw [hpt, sum_ketProd]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : ∏ j ∈ Finset.univ.erase k, (w j false + w j true) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      dsimp only [w]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact bernoulliMarginal_false_add_true _
  rw [hrest, mul_one]
  dsimp only [w, v]
  rw [Function.update_self, occInd_false, occInd_true, mul_zero, mul_one,
    zero_add, bernoulliMarginal_true]

/-- Expectation of `instCurrBulk r ℓ k hk` under a product ket `ketProd v` with normalized
marginals. -/
theorem expectation_instCurrBulk_ketProd {L : ℕ} (r ℓ : ℝ) (k : Fin L) (hk : k.val + 1 < L)
    (v : Fin L → Bool → ℝ) (hv : ∀ j, v j false + v j true = 1) (p₁ p₂ : ℝ)
    (hk1 : v k = bernoulliMarginal p₁) (hk2 : v ⟨k.val + 1, hk⟩ = bernoulliMarginal p₂) :
    ∑ η : SpinConfig L, ketProd v η * instCurrBulk r ℓ k hk η =
      r * p₁ * (1 - p₂) - ℓ * (1 - p₁) * p₂ := by
  have hne : (⟨k.val + 1, hk⟩ : Fin L) ≠ k := Fin.ext_iff.ne.mpr (by dsimp; omega)
  have hk_mem : k ∈ Finset.univ.erase (⟨k.val + 1, hk⟩ : Fin L) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
  have hterm : ∀ η : SpinConfig L, ketProd v η * instCurrBulk r ℓ k hk η =
      (r * (v k (η k) * occInd (η k)) * (v ⟨k.val + 1, hk⟩ (η ⟨k.val + 1, hk⟩) *
          vacInd (η ⟨k.val + 1, hk⟩)) -
        ℓ * (v k (η k) * vacInd (η k)) * (v ⟨k.val + 1, hk⟩ (η ⟨k.val + 1, hk⟩) *
          occInd (η ⟨k.val + 1, hk⟩))) *
        ∏ j ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v j (η j) := fun η ↦ by
    have hcurr : instCurrBulk r ℓ k hk η =
        r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) -
          ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩) := rfl
    rw [ketProd_apply, hcurr,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem]
    ring
  let w₁ := Function.update (Function.update v k (fun b ↦ v k b * occInd b))
    ⟨k.val + 1, hk⟩ (fun b ↦ v ⟨k.val + 1, hk⟩ b * vacInd b)
  let w₂ := Function.update (Function.update v k (fun b ↦ v k b * vacInd b))
    ⟨k.val + 1, hk⟩ (fun b ↦ v ⟨k.val + 1, hk⟩ b * occInd b)
  have hsplit : ∀ η : SpinConfig L,
      ketProd v η * instCurrBulk r ℓ k hk η = r * ketProd w₁ η - ℓ * ketProd w₂ η := fun η ↦ by
    rw [hterm η, ketProd_apply, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem]
    have hrest : ∀ u₁ u₂ : Bool → ℝ,
        ∏ j ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k,
          Function.update (Function.update v k u₁) ⟨k.val + 1, hk⟩ u₂ j (η j) =
        ∏ j ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, v j (η j) := fun u₁ u₂ ↦
      Finset.prod_congr rfl fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
    simp only [w₁, w₂, Function.update_self, Function.update_of_ne hne.symm, hrest]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ketProd]
  have hp1 : ∏ j : Fin L, (w₁ j false + w₁ j true) = p₁ * (1 - p₂) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem]
    have hrest : ∏ j ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, (w₁ j false + w₁ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        dsimp only [w₁]
        rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
        exact hv j
    rw [hrest, mul_one]
    simp only [w₁, Function.update_self, Function.update_of_ne hne.symm, hk1, hk2,
      occInd_false, occInd_true, vacInd_false, vacInd_true, bernoulliMarginal_false,
      bernoulliMarginal_true]
    ring
  have hp2 : ∏ j : Fin L, (w₂ j false + w₂ j true) = (1 - p₁) * p₂ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k.val + 1, hk⟩),
      ← Finset.mul_prod_erase _ _ hk_mem]
    have hrest : ∏ j ∈ (Finset.univ.erase ⟨k.val + 1, hk⟩).erase k, (w₂ j false + w₂ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        dsimp only [w₂]
        rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
        exact hv j
    rw [hrest, mul_one]
    simp only [w₂, Function.update_self, Function.update_of_ne hne.symm, hk1, hk2,
      occInd_false, occInd_true, vacInd_false, vacInd_true, bernoulliMarginal_false,
      bernoulliMarginal_true]
    ring
  rw [hp1, hp2]
  ring

/-- Expectation of `leftCurr α γ` under a product ket `ketProd v` with normalized marginals. -/
theorem expectation_leftCurr_ketProd {L : ℕ} (hL : 0 < L) (α γ : ℝ)
    (v : Fin L → Bool → ℝ) (hv : ∀ j, v j false + v j true = 1) (p : ℝ)
    (h0 : v ⟨0, hL⟩ = bernoulliMarginal p) :
    ∑ η : SpinConfig L, ketProd v η * leftCurr α γ hL η = α * (1 - p) - γ * p := by
  let w₁ := Function.update v ⟨0, hL⟩ (fun b ↦ v ⟨0, hL⟩ b * vacInd b)
  let w₂ := Function.update v ⟨0, hL⟩ (fun b ↦ v ⟨0, hL⟩ b * occInd b)
  have hsplit : ∀ η : SpinConfig L,
      ketProd v η * leftCurr α γ hL η = α * ketProd w₁ η - γ * ketProd w₂ η := fun η ↦ by
    have hlc : leftCurr α γ hL η = α * vacInd (η ⟨0, hL⟩) - γ * occInd (η ⟨0, hL⟩) := rfl
    rw [hlc, ketProd_apply, ketProd_apply, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hL⟩),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hL⟩),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hL⟩)]
    have hrest : ∀ u, ∏ j ∈ Finset.univ.erase ⟨0, hL⟩, Function.update v ⟨0, hL⟩ u j (η j) =
        ∏ j ∈ Finset.univ.erase ⟨0, hL⟩, v j (η j) := fun u ↦
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [w₁, w₂, Function.update_self, hrest]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ketProd]
  have hp1 : ∏ j : Fin L, (w₁ j false + w₁ j true) = 1 - p := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hL⟩)]
    have hrest : ∏ j ∈ Finset.univ.erase ⟨0, hL⟩, (w₁ j false + w₁ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [w₁]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hv j
    rw [hrest, mul_one]
    simp only [w₁, Function.update_self, h0, vacInd_false, vacInd_true,
      bernoulliMarginal_false, bernoulliMarginal_true]
    ring
  have hp2 : ∏ j : Fin L, (w₂ j false + w₂ j true) = p := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hL⟩)]
    have hrest : ∏ j ∈ Finset.univ.erase ⟨0, hL⟩, (w₂ j false + w₂ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [w₂]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hv j
    rw [hrest, mul_one]
    simp only [w₂, Function.update_self, h0, occInd_false, occInd_true,
      bernoulliMarginal_false, bernoulliMarginal_true]
    ring
  rw [hp1, hp2]

/-- Expectation of `rightCurr β δ` under a product ket `ketProd v` with normalized marginals. -/
theorem expectation_rightCurr_ketProd {L : ℕ} (hL : 0 < L) (β δ : ℝ)
    (v : Fin L → Bool → ℝ) (hv : ∀ j, v j false + v j true = 1) (p : ℝ)
    (hLm : v ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ = bernoulliMarginal p) :
    ∑ η : SpinConfig L, ketProd v η * rightCurr β δ hL η = β * p - δ * (1 - p) := by
  let kL : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  let w₁ := Function.update v kL (fun b ↦ v kL b * occInd b)
  let w₂ := Function.update v kL (fun b ↦ v kL b * vacInd b)
  have hsplit : ∀ η : SpinConfig L,
      ketProd v η * rightCurr β δ hL η = β * ketProd w₁ η - δ * ketProd w₂ η := fun η ↦ by
    have hrc : rightCurr β δ hL η = β * occInd (η kL) - δ * vacInd (η kL) := rfl
    rw [hrc, ketProd_apply, ketProd_apply, ketProd_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kL),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kL),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kL)]
    have hrest : ∀ u, ∏ j ∈ Finset.univ.erase kL, Function.update v kL u j (η j) =
        ∏ j ∈ Finset.univ.erase kL, v j (η j) := fun u ↦
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [w₁, w₂, Function.update_self, hrest]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ketProd]
  have hp1 : ∏ j : Fin L, (w₁ j false + w₁ j true) = p := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kL)]
    have hrest : ∏ j ∈ Finset.univ.erase kL, (w₁ j false + w₁ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [w₁]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hv j
    rw [hrest, mul_one]
    simp only [w₁, Function.update_self, kL, hLm, occInd_false, occInd_true,
      bernoulliMarginal_false, bernoulliMarginal_true]
    ring
  have hp2 : ∏ j : Fin L, (w₂ j false + w₂ j true) = 1 - p := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kL)]
    have hrest : ∏ j ∈ Finset.univ.erase kL, (w₂ j false + w₂ j true) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [w₂]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hv j
    rw [hrest, mul_one]
    simp only [w₂, Function.update_self, kL, hLm, vacInd_false, vacInd_true,
      bernoulliMarginal_false, bernoulliMarginal_true]
    ring
  rw [hp1, hp2]

/-- Generator-expectation identity from `μ * W = Q * μ` against an observable `f`. -/
theorem expectations_of_intertwine {X : Type*} [Fintype X] {L : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ : ℝ} {Q : Matrix X X ℝ} {μ : Matrix X (SpinConfig L) ℝ}
    (hInt : μ * asepMatrix hL r ℓ α β γ δ = Q * μ) (x : X) (f : SpinConfig L → ℝ) :
    ∑ η : SpinConfig L, μ x η * asepGenerator hL r ℓ α β γ δ f η =
      ∑ y : X, Q x y * (∑ η : SpinConfig L, μ y η * f η) := by
  have hvec : μ x ᵥ* asepMatrix hL r ℓ α β γ δ = ∑ y : X, Q x y • μ y := by
    ext η
    have hent := congrFun (congrFun hInt x) η
    simp only [Matrix.mul_apply] at hent
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hent
  have hgen : asepGenerator hL r ℓ α β γ δ f = asepMatrix hL r ℓ α β γ δ *ᵥ f := by
    rw [asepGenerator_def, asepMatrix_def, jumpRateMatrix_mulVec]
  calc ∑ η : SpinConfig L, μ x η * asepGenerator hL r ℓ α β γ δ f η
      = μ x ⬝ᵥ (asepMatrix hL r ℓ α β γ δ *ᵥ f) := by rw [← hgen]; rfl
    _ = (μ x ᵥ* asepMatrix hL r ℓ α β γ δ) ⬝ᵥ f :=
        Matrix.dotProduct_mulVec (μ x) (asepMatrix hL r ℓ α β γ δ) f
    _ = (∑ y : X, Q x y • μ y) ⬝ᵥ f := by rw [hvec]
    _ = ∑ y : X, Q x y * (∑ η : SpinConfig L, μ y η * f η) := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun η _ ↦ mul_assoc _ _ _

end EvaluationHelpers

/-! ### 3. Uniform telescoping closure identity (`1 ≤ N ≤ L`, `2 ≤ L`) -/

section UniformTelescopingClosure

private def e1Vec : Bool → ℝ := fun b ↦ if b then 1 else 0

private lemma e1Vec_false : e1Vec false = 0 := rfl
private lemma e1Vec_true : e1Vec true = 1 := rfl

private lemma vecDet_bernoulliMarginal_e1Vec (p : ℝ) :
    vecDet (bernoulliMarginal p) e1Vec = 1 - p := by
  rw [vecDet_def, bernoulliMarginal_false, bernoulliMarginal_true, e1Vec_false, e1Vec_true]; ring

private lemma dBulkTildeVec_bernoulliMarginal_e1Vec (r ℓ p : ℝ) :
    dBulkTildeVec r ℓ (bernoulliMarginal p) e1Vec = 0 := by
  rw [dBulkTildeVec_def, e1Vec_false]; ring

private lemma dBulkVec_bernoulliMarginal_e1Vec (r ℓ : ℝ) {p : ℝ} (hp : p ≠ 1) :
    dBulkVec r ℓ (bernoulliMarginal p) e1Vec = (r - ℓ) * p := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [dBulkVec_def, vecDet_bernoulliMarginal_e1Vec, bernoulliMarginal_true, bernoulliMarginal_false]
  field_simp

private lemma fugacity_shockDensityStar_last {N : ℕ} (hN : 1 ≤ N) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) :
    fugacity (shockDensityStar α γ r ℓ (N - 1)) = δ / β := by
  have hrat := alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM hr hℓ hα hβ hγ hδ hBM
  have hq : asepQ r ℓ ≠ 0 := asepQ_ne_zero hr hℓ
  have hexp : ((2 * (N - 1) : ℕ) : ℤ) = 2 * ((N : ℤ) - ((1 : ℕ) : ℤ)) := by
    push_cast [hN]; ring
  have hzpow : asepQ r ℓ ^ (2 * (N - 1)) = (asepQ r ℓ ^ (-(2 * ((N : ℤ) - ((1 : ℕ) : ℤ)))))⁻¹ := by
    rw [_root_.zpow_neg, inv_inv, ← zpow_natCast, hexp]
  rw [fugacity_shockDensityStar hα.le hγ, shockFugacityStar_def, hzpow, ← hrat, inv_div]
  field_simp

private lemma hMinusMat_mulVec_shockDensity1 {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    hMinusMat r ℓ α γ *ᵥ bernoulliMarginal (shockDensity1 α γ) =
      ((r - ℓ) * shockDensity1 α γ) • e1Vec := by
  ext s
  have hsum : α + γ ≠ 0 := by linarith
  cases s
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
      bernoulliMarginal_false, bernoulliMarginal_true, shockDensity1_def,
      Pi.smul_apply, smul_eq_mul, e1Vec_false]
    field_simp; ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hMinusMat_apply,
      bernoulliMarginal_false, bernoulliMarginal_true, shockDensity1_def,
      Pi.smul_apply, smul_eq_mul, e1Vec_true]
    field_simp; ring

private lemma hPlusMat_mulVec_of_fugacity_eq_div {r ℓ β δ p : ℝ} (hβ : 0 < β) (hp1 : p ≠ 1)
    (hz : fugacity p = δ / β) :
    hPlusMat r ℓ β δ *ᵥ bernoulliMarginal p = (-(r - ℓ) * p) • e1Vec := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [fugacity_def] at hz
  have hcross : β * p = δ * (1 - p) := by field_simp at hz; linarith
  ext s
  cases s
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
      bernoulliMarginal_false, bernoulliMarginal_true, Pi.smul_apply, smul_eq_mul, e1Vec_false]
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hPlusMat_apply,
      bernoulliMarginal_false, bernoulliMarginal_true, Pi.smul_apply, smul_eq_mul, e1Vec_true]
    linarith

private lemma hMinusMat_mulVec_of_leftDensity {r ℓ α γ p : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hp0 : 0 < p) (hp1 : p < 1) (hbc : fugacity p = (kappaPlus r ℓ α γ)⁻¹) :
    hMinusMat r ℓ α γ *ᵥ bernoulliMarginal p = ((r - ℓ) * p) • bernoulliMarginal p := by
  have ha0 : bernoulliMarginal p false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hp1.ne'
  have hz : 0 < vecFugacity (bernoulliMarginal p) := by
    rw [vecFugacity_bernoulliMarginal]; exact fugacity_pos hp0 hp1
  obtain ⟨heig, heps⟩ := epsMinus_eq_of_eigenvector hα hγ ha0 hz
    (by simpa [vecFugacity_bernoulliMarginal] using hbc)
  have hval : epsMinus α γ (bernoulliMarginal p) = (r - ℓ) * p := by
    rw [heps, vecFugacity_bernoulliMarginal, fugacity_def]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp; ring
  rwa [← hval]

private lemma hPlusMat_mulVec_of_rightDensity {r ℓ β δ p : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hp0 : 0 < p) (hp1 : p < 1) (hbc : fugacity p = kappaPlus r ℓ β δ) :
    hPlusMat r ℓ β δ *ᵥ bernoulliMarginal p = (-(r - ℓ) * p) • bernoulliMarginal p := by
  have ha0 : bernoulliMarginal p false ≠ 0 := by
    rw [bernoulliMarginal_false]; exact sub_ne_zero.mpr hp1.ne'
  have hz : 0 < vecFugacity (bernoulliMarginal p) := by
    rw [vecFugacity_bernoulliMarginal]; exact fugacity_pos hp0 hp1
  obtain ⟨heig, heps⟩ := epsPlus_eq_of_eigenvector hβ hδ ha0 hz
    (by simpa [vecFugacity_bernoulliMarginal] using hbc)
  have hval : epsPlus β δ (bernoulliMarginal p) = -(r - ℓ) * p := by
    rw [heps, vecFugacity_bernoulliMarginal, fugacity_def]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp; ring
  rwa [← hval]

private lemma shockGapIndex_before_shock {L N : ℕ} (x : ShockConfig L N) {k : Fin L}
    (hk : k.val + 1 < L) (hno : ∀ j : Fin N, x.pos j ≠ k) {i : Fin N}
    (hsh : x.pos i = ⟨k.val + 1, hk⟩) :
    shockGapIndex x k = i.castSucc := by
  have hk_lt : k < x.pos i := by rw [hsh, Fin.lt_def]; dsimp; omega
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · have hi0' : i = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext hi0
    have hlt0 : k < x.pos ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := by rwa [← hi0']
    rw [shockGapIndex_lt_first (lt_of_le_of_lt (Nat.zero_le _) i.isLt) x hlt0]
    ext; exact hi0.symm
  · let im : Fin N := ⟨i.val - 1, by omega⟩
    have him_lt : im.val + 1 < N := by dsimp [im]; omega
    have him_succ : (⟨im.val + 1, him_lt⟩ : Fin N) = i := Fin.ext (by dsimp [im]; omega)
    have hlt_m : x.pos im < x.pos i := x.strictMono (Fin.lt_def.mpr (by dsimp [im]; omega))
    have hne_m : x.pos im ≠ k := hno im
    have h1 : x.pos im < k := by
      rw [Fin.lt_def] at hlt_m ⊢; rw [hsh] at hlt_m
      have hne_v : (x.pos im).val ≠ k.val := fun hv ↦ hne_m (Fin.ext hv)
      dsimp at hlt_m; omega
    have h2 : k < x.pos ⟨im.val + 1, him_lt⟩ := by rwa [him_succ]
    rw [shockGapIndex_between x him_lt h1 h2]
    ext; dsimp [im]; omega

private lemma shockGapIndex_after_shock {L N : ℕ} (x : ShockConfig L N) {k : Fin L}
    (hk : k.val + 1 < L) {i : Fin N} (hsh : x.pos i = k)
    (hno : ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩) :
    shockGapIndex x ⟨k.val + 1, hk⟩ = i.succ := by
  have hk_lt : x.pos i < ⟨k.val + 1, hk⟩ := by rw [hsh, Fin.lt_def]; dsimp; omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hiN | hiN
  · have hi_last : (⟨N - 1, by have := i.isLt; omega⟩ : Fin N) = i :=
      Fin.ext (by dsimp; omega)
    have hgt : x.pos ⟨N - 1, by have := i.isLt; omega⟩ < ⟨k.val + 1, hk⟩ := by
      rwa [hi_last]
    rw [shockGapIndex_gt_last (lt_of_le_of_lt (Nat.zero_le _) i.isLt) x hgt]
    ext; dsimp; omega
  · have hlt_next : x.pos i < x.pos ⟨i.val + 1, hiN⟩ :=
      x.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    have hne_next : x.pos ⟨i.val + 1, hiN⟩ ≠ ⟨k.val + 1, hk⟩ := hno ⟨i.val + 1, hiN⟩
    have h2 : (⟨k.val + 1, hk⟩ : Fin L) < x.pos ⟨i.val + 1, hiN⟩ := by
      rw [Fin.lt_def] at hlt_next ⊢; rw [hsh] at hlt_next
      have hne_v : (x.pos ⟨i.val + 1, hiN⟩).val ≠ k.val + 1 := fun hv ↦ hne_next (Fin.ext hv)
      dsimp at hlt_next ⊢; omega
    exact shockGapIndex_between x hiN hk_lt h2

private lemma shockGapIndex_eq_of_bulk_bond {L N : ℕ} (hN : 1 ≤ N) (x : ShockConfig L N)
    {k : Fin L} (hk : k.val + 1 < L) (hno0 : ∀ j : Fin N, x.pos j ≠ k)
    (hno1 : ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩) :
    shockGapIndex x ⟨k.val + 1, hk⟩ = shockGapIndex x k := by
  let k1 : Fin L := ⟨k.val + 1, hk⟩
  by_cases hfirst : k < x.pos ⟨0, hN⟩
  · have h1 : k1 < x.pos ⟨0, hN⟩ := by
      rw [Fin.lt_def] at hfirst ⊢
      have hne : (x.pos ⟨0, hN⟩).val ≠ k1.val := fun hv ↦ hno1 ⟨0, hN⟩ (Fin.ext hv)
      dsimp [k1] at hne ⊢; omega
    rw [shockGapIndex_lt_first hN x hfirst, shockGapIndex_lt_first hN x h1]
  · by_cases hlast : x.pos ⟨N - 1, by omega⟩ < k
    · have h1 : x.pos ⟨N - 1, by omega⟩ < k1 :=
        lt_trans hlast (Fin.lt_def.mpr (by dsimp [k1]; omega))
      rw [shockGapIndex_gt_last hN x hlast, shockGapIndex_gt_last hN x h1]
    · let s := Finset.univ.filter (fun j : Fin N ↦ k < x.pos j)
      have hs : s.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp hlast) (fun he ↦ hno0 ⟨N - 1, by omega⟩ he.symm)⟩⟩
      let j := s.min' hs
      have hj_gt : k < x.pos j := (Finset.mem_filter.mp (s.min'_mem hs)).2
      have hj1_gt : k1 < x.pos j := by
        rw [Fin.lt_def] at hj_gt ⊢
        have hne : (x.pos j).val ≠ k1.val := fun hv ↦ hno1 j (Fin.ext hv)
        dsimp [k1] at hne ⊢; omega
      have hj_pos : 0 < j.val := by
        by_contra h0
        have hj0 : j = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
        exact hfirst (hj0 ▸ hj_gt)
      let jm : Fin N := ⟨j.val - 1, by omega⟩
      have hjm_lt : jm.val + 1 < N := by dsimp [jm]; omega
      have hjm_succ : (⟨jm.val + 1, hjm_lt⟩ : Fin N) = j := Fin.ext (by dsimp [jm]; omega)
      have hjm_not : jm ∉ s := fun hm ↦ by
        have hle := s.min'_le jm hm; change j.val ≤ jm.val at hle; dsimp [jm] at hle; omega
      have hjm_le : x.pos jm ≤ k := by
        by_contra hgt; exact hjm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
      have hjm_lt_k : x.pos jm < k := lt_of_le_of_ne hjm_le (hno0 jm)
      have hjm_lt_k1 : x.pos jm < k1 := lt_trans hjm_lt_k (Fin.lt_def.mpr (by dsimp [k1]; omega))
      rw [shockGapIndex_between x hjm_lt hjm_lt_k1 (by rwa [hjm_succ]),
        shockGapIndex_between x hjm_lt hjm_lt_k (by rwa [hjm_succ])]

private lemma canHopLeft_of_bond {L N : ℕ} (x : ShockConfig L N) {k : Fin L}
    (hk : k.val + 1 < L) (hno : ∀ j : Fin N, x.pos j ≠ k) {i : Fin N}
    (hsh : x.pos i = ⟨k.val + 1, hk⟩) : CanHopLeft x i := by
  refine ⟨by rw [hsh]; dsimp; omega, fun hi0 ↦ ?_⟩
  have hlt := x.strictMono (show (⟨i.val - 1, by omega⟩ : Fin N) < i from
    Fin.lt_def.mpr (by dsimp; omega))
  have hne_k := hno ⟨i.val - 1, by omega⟩
  have hk_val : (x.pos i).val = k.val + 1 := congrArg Fin.val hsh
  have hlt_val : (x.pos ⟨i.val - 1, by omega⟩).val < (x.pos i).val := Fin.lt_def.mp hlt
  have hne_val : (x.pos ⟨i.val - 1, by omega⟩).val ≠ k.val := fun hv ↦ hne_k (Fin.ext hv)
  omega

private lemma canHopRight_of_bond {L N : ℕ} (x : ShockConfig L N) {k : Fin L}
    (hk : k.val + 1 < L) {i : Fin N} (hsh : x.pos i = k)
    (hno : ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩) : CanHopRight x i := by
  refine ⟨by rw [hsh]; exact hk, fun hiN ↦ ?_⟩
  have hlt := x.strictMono (show i < ⟨i.val + 1, hiN⟩ from Fin.lt_def.mpr (by dsimp; omega))
  have hne_k1 := hno ⟨i.val + 1, hiN⟩
  have hlt_val : (x.pos i).val < (x.pos ⟨i.val + 1, hiN⟩).val := Fin.lt_def.mp hlt
  have hk_val : (x.pos i).val = k.val := congrArg Fin.val hsh
  have hne_val : (x.pos ⟨i.val + 1, hiN⟩).val ≠ k.val + 1 := fun hv ↦ hne_k1 (Fin.ext hv)
  omega

private lemma bondOp_hBulkMat_bulkShock {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hs : IsShockStable r ℓ ρ) (hs1 : ∀ j, ρStar j < 1)
    {k : Fin L} (hk : k.val + 1 < L) (hno : ∀ j : Fin N, x.pos j ≠ k) {i : Fin N}
    (hsh : x.pos i = ⟨k.val + 1, hk⟩) :
    let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar m)
    let k1 : Fin L := ⟨k.val + 1, hk⟩
    let hCL := canHopLeft_of_bond x hk hno hsh
    bondOp k hk (hBulkMat r ℓ) *ᵥ shockMeasureVec x ρ ρStar =
      shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ) •
          (shockMeasureVec x ρ ρStar - shockMeasureVec (hopLeft x i hCL) ρ ρStar) +
        (((r - ℓ) * ρStar i) • ketProd (Function.update v k1 e1Vec) -
          ((r - ℓ) * ρ i.castSucc) • shockMeasureVec x ρ ρStar) := by
  intro v k1 hCL
  have hgap : shockGapIndex x k = i.castSucc := shockGapIndex_before_shock x hk hno hsh
  have hvk : v k = bernoulliMarginal (ρ i.castSucc) := by
    dsimp [v]; rw [shockSiteDensity_of_forall_ne x ρ ρStar hno, hgap]
  have hvk1 : v k1 = bernoulliMarginal (ρStar i) := by
    dsimp [v, k1]; rw [← hsh, shockSiteDensity_at_shock]
  let a := bernoulliMarginal (ρ i.castSucc)
  let aTilde := bernoulliMarginal (ρ i.succ)
  let b := bernoulliMarginal (ρStar i)
  have hsi := hs i
  have ha : a false * a true ≠ 0 := by
    dsimp only [a]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hsi.2.1).ne' hsi.1.ne'
  have hat : aTilde false * aTilde true ≠ 0 := by
    dsimp only [aTilde]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hsi.2.2.2.1).ne' hsi.2.2.1.ne'
  have hdet_a : vecDet a aTilde ≠ 0 := by
    rw [vecDet_bernoulliMarginal]; exact sub_ne_zero.mpr (shockStep_ne hr hℓ hne hsi)
  have hdet_b : vecDet b e1Vec ≠ 0 := by
    rw [vecDet_bernoulliMarginal_e1Vec]; exact (sub_pos.mpr (hs1 i)).ne'
  have hz : vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a := by
    simpa [a, aTilde] using hsi.2.2.2.2
  have hproj := (hBulkMat_proj_A_iff hr hℓ hne ha hat hdet_a hdet_b).mpr hz
  rw [dBulkTildeVec_bernoulliMarginal_e1Vec, dBulkVec_bernoulliMarginal_e1Vec r ℓ (hs1 i).ne,
    dBulkVec_bernoulliMarginal, sub_zero] at hproj
  let c : Fin 3 → ℝ := fun m ↦
    if m = 0 then ℓ else if m = 1 then -shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ)
    else (r - ℓ) * ρStar i
  let u : Fin 3 → Bool → ℝ := fun m ↦ if m = 0 then v k else if m = 1 then v k1 else v k
  let w : Fin 3 → Bool → ℝ := fun m ↦ if m = 0 then v k1 else if m = 1 then aTilde else e1Vec
  have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
      ∑ m : Fin 3, c m • pairKet (u m) (w m) := by
    rw [Fin.sum_univ_three]
    simp only [c, u, w, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hvk, hvk1]
    change hBulkMat r ℓ *ᵥ pairKet a b =
      ℓ • pairKet a b + (-shockJumpLeft r ℓ (ρ i.castSucc) (ρ i.succ)) • pairKet b aTilde +
        ((r - ℓ) * ρStar i) • pairKet a e1Vec
    rw [hproj]; ext p; simp; ring
  have hbond := bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v Finset.univ c u w hpair
  rw [Fin.sum_univ_three] at hbond
  have h0 : Function.update (Function.update v k (u 0)) k1 (w 0) = v := by
    dsimp [u, w]; simp [Function.update_eq_self]
  have h2 : Function.update (Function.update v k (u 2)) k1 (w 2) = Function.update v k1 e1Vec := by
    dsimp [u, w]; simp [Function.update_eq_self]
  have h1 : ketProd (Function.update (Function.update v k (u 1)) k1 (w 1)) =
      shockMeasureVec (hopLeft x i hCL) ρ ρStar := by
    ext η; rw [ketProd_apply, shockMeasureVec_apply]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hne_kk1 : k ≠ k1 := Fin.ext_iff.ne.mpr (by dsimp [k1]; omega)
    rw [shockSiteDensity_hopLeft x i hCL ρ ρStar m]
    have hu1 : u 1 = v k1 := rfl
    have hw1 : w 1 = aTilde := rfl
    have hpos_val : (x.pos i).val = k.val + 1 := congrArg Fin.val hsh
    rw [hu1, hw1]
    by_cases hm1 : m = k1
    · have hm_pos : m = x.pos i := hm1.trans hsh.symm
      have hm_val : m.val = k.val + 1 := congrArg Fin.val hm1
      have hm_ne : m ≠ ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ :=
        Fin.ext_iff.ne.mpr (by dsimp; omega)
      rw [ite_eq_right hm_ne, ite_eq_left hm_pos, hm1, Function.update_self]
    · by_cases hm0 : m = k
      · have hm_val : m.val = k.val := congrArg Fin.val hm0
        have hm_eq : m = ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ite_eq_left hm_eq, hm0, Function.update_of_ne hne_kk1, Function.update_self, hvk1]
      · have hm_ne1 : m ≠ ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ :=
          Fin.ext_iff.ne.mpr fun hv ↦ hm0 (Fin.ext (by dsimp at hv; omega))
        have hm_ne2 : m ≠ x.pos i := fun hv ↦ hm1 (hv.trans hsh)
        rw [ite_eq_right hm_ne1, ite_eq_right hm_ne2, Function.update_of_ne hm1,
          Function.update_of_ne hm0]
  change bondOp k hk (hBulkMat r ℓ) *ᵥ ketProd v = _
  rw [hbond, h0, h2, h1]
  have hsub := shockJumpLeft_sub_ell hr hℓ hne hsi
  ext η
  simp only [c, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, shockMeasureVec_def]
  linear_combination -(ketProd v η) * hsub

private lemma bondOp_hBulkMat_shockBulk {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hs : IsShockStable r ℓ ρ) (hs1 : ∀ j, ρStar j < 1)
    {k : Fin L} (hk : k.val + 1 < L) {i : Fin N} (hsh : x.pos i = k)
    (hno : ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩) :
    let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar m)
    let hCR := canHopRight_of_bond x hk hsh hno
    bondOp k hk (hBulkMat r ℓ) *ᵥ shockMeasureVec x ρ ρStar =
      shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ) •
          (shockMeasureVec x ρ ρStar - shockMeasureVec (hopRight x i hCR) ρ ρStar) +
        (((r - ℓ) * ρ i.succ) • shockMeasureVec x ρ ρStar -
          ((r - ℓ) * ρStar i) • ketProd (Function.update v k e1Vec)) := by
  intro v hCR
  let k1 : Fin L := ⟨k.val + 1, hk⟩
  have hgap : shockGapIndex x k1 = i.succ := shockGapIndex_after_shock x hk hsh hno
  have hvk : v k = bernoulliMarginal (ρStar i) := by
    dsimp [v]; rw [← hsh, shockSiteDensity_at_shock]
  have hvk1 : v k1 = bernoulliMarginal (ρ i.succ) := by
    dsimp [v]; rw [shockSiteDensity_of_forall_ne x ρ ρStar hno, hgap]
  let a := bernoulliMarginal (ρ i.castSucc)
  let aTilde := bernoulliMarginal (ρ i.succ)
  let b := bernoulliMarginal (ρStar i)
  have hsi := hs i
  have ha : a false * a true ≠ 0 := by
    dsimp only [a]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hsi.2.1).ne' hsi.1.ne'
  have hat : aTilde false * aTilde true ≠ 0 := by
    dsimp only [aTilde]; rw [bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hsi.2.2.2.1).ne' hsi.2.2.1.ne'
  have hdet_a : vecDet a aTilde ≠ 0 := by
    rw [vecDet_bernoulliMarginal]; exact sub_ne_zero.mpr (shockStep_ne hr hℓ hne hsi)
  have hdet_b : vecDet b e1Vec ≠ 0 := by
    rw [vecDet_bernoulliMarginal_e1Vec]; exact (sub_pos.mpr (hs1 i)).ne'
  have hz : vecFugacity aTilde = asepQ r ℓ ^ 2 * vecFugacity a := by
    simpa [a, aTilde] using hsi.2.2.2.2
  have hproj := (hBulkMat_proj_B_iff hr hℓ hne ha hat hdet_a hdet_b).mpr hz
  rw [dBulkTildeVec_bernoulliMarginal_e1Vec, dBulkVec_bernoulliMarginal_e1Vec r ℓ (hs1 i).ne,
    dBulkVec_bernoulliMarginal_symm, add_zero] at hproj
  let c : Fin 3 → ℝ := fun m ↦
    if m = 0 then r else if m = 1 then -shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ)
    else -(r - ℓ) * ρStar i
  let u : Fin 3 → Bool → ℝ := fun m ↦ if m = 0 then v k else if m = 1 then a else e1Vec
  let w : Fin 3 → Bool → ℝ := fun m ↦ if m = 0 then v k1 else if m = 1 then v k else v k1
  have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
      ∑ m : Fin 3, c m • pairKet (u m) (w m) := by
    rw [Fin.sum_univ_three]
    simp only [c, u, w, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hvk, hvk1]
    change hBulkMat r ℓ *ᵥ pairKet b aTilde =
      r • pairKet b aTilde + (-shockJumpRight r ℓ (ρ i.castSucc) (ρ i.succ)) • pairKet a b +
        (-(r - ℓ) * ρStar i) • pairKet e1Vec aTilde
    rw [hproj]; ext p; simp; ring
  have hbond := bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v Finset.univ c u w hpair
  rw [Fin.sum_univ_three] at hbond
  have h0 : Function.update (Function.update v k (u 0)) k1 (w 0) = v := by
    dsimp [u, w]; simp [Function.update_eq_self]
  have h2 : Function.update (Function.update v k (u 2)) k1 (w 2) = Function.update v k e1Vec := by
    dsimp [u, w]
    have hne_kk1 : k ≠ k1 := Fin.ext_iff.ne.mpr (by dsimp [k1]; omega)
    simp [Function.update_comm hne_kk1, Function.update_eq_self]
  have h1 : ketProd (Function.update (Function.update v k (u 1)) k1 (w 1)) =
      shockMeasureVec (hopRight x i hCR) ρ ρStar := by
    ext η; rw [ketProd_apply, shockMeasureVec_apply]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hne_kk1 : k ≠ k1 := Fin.ext_iff.ne.mpr (by dsimp [k1]; omega)
    rw [shockSiteDensity_hopRight x i hCR ρ ρStar m]
    have hu1 : u 1 = a := rfl
    have hw1 : w 1 = v k := rfl
    have hpos_val : (x.pos i).val = k.val := congrArg Fin.val hsh
    rw [hu1, hw1]
    by_cases hm1 : m = k1
    · have hm_val : m.val = k.val + 1 := congrArg Fin.val hm1
      have hm_eq : m = ⟨(x.pos i).val + 1, hCR.1⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_left hm_eq, hm1, Function.update_self, hvk]
    · by_cases hm0 : m = k
      · have hm_pos : m = x.pos i := hm0.trans hsh.symm
        have hm_val : m.val = k.val := congrArg Fin.val hm0
        have hm_ne : m ≠ ⟨(x.pos i).val + 1, hCR.1⟩ :=
          Fin.ext_iff.ne.mpr (by dsimp; omega)
        rw [ite_eq_right hm_ne, ite_eq_left hm_pos, hm0, Function.update_of_ne hne_kk1,
          Function.update_self]
      · have hm_ne1 : m ≠ ⟨(x.pos i).val + 1, hCR.1⟩ :=
          Fin.ext_iff.ne.mpr fun hv ↦ hm1 (Fin.ext (by dsimp [k1] at hv ⊢; omega))
        have hm_ne2 : m ≠ x.pos i := fun hv ↦ hm0 (hv.trans hsh)
        rw [ite_eq_right hm_ne1, ite_eq_right hm_ne2, Function.update_of_ne hm1,
          Function.update_of_ne hm0]
  change bondOp k hk (hBulkMat r ℓ) *ᵥ ketProd v = _
  rw [hbond, h0, h2, h1]
  have hsub := shockJumpRight_sub_r hr hℓ hne hsi
  ext η
  simp only [c, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, shockMeasureVec_def]
  linear_combination -(ketProd v η) * hsub

private lemma bondOp_hBulkMat_shockShock {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) {r ℓ α γ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hγ : 0 < γ)
    {k : Fin L} (hk : k.val + 1 < L) {i j : Fin N}
    (hshi : x.pos i = k) (hshj : x.pos j = ⟨k.val + 1, hk⟩) :
    let ρStar : Fin N → ℝ := fun m ↦ shockDensityStar α γ r ℓ m.val
    let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar m)
    bondOp k hk (hBulkMat r ℓ) *ᵥ shockMeasureVec x ρ ρStar =
      ((r - ℓ) * ρStar j) • ketProd (Function.update v ⟨k.val + 1, hk⟩ e1Vec) -
        ((r - ℓ) * ρStar i) • ketProd (Function.update v k e1Vec) := by
  intro ρStar v
  let k1 : Fin L := ⟨k.val + 1, hk⟩
  have hji : j.val = i.val + 1 := by
    have hij : i < j := x.strictMono.lt_iff_lt.mp (by rw [hshi, hshj, Fin.lt_def]; dsimp; omega)
    by_contra hne
    have hmid : i < ⟨i.val + 1, by have := j.isLt; omega⟩ ∧
        ⟨i.val + 1, by have := j.isLt; omega⟩ < j :=
      ⟨Fin.lt_def.mpr (by dsimp; omega),
        Fin.lt_def.mpr (by dsimp; have : i.val < j.val := hij; omega)⟩
    have hm1 := Fin.lt_def.mp (x.strictMono hmid.1)
    have hm2 := Fin.lt_def.mp (x.strictMono hmid.2)
    rw [hshi] at hm1; rw [hshj] at hm2; dsimp at hm1 hm2; omega
  have hvk : v k = bernoulliMarginal (ρStar i) := by
    dsimp [v]; rw [← hshi, shockSiteDensity_at_shock]
  have hvk1 : v k1 = bernoulliMarginal (ρStar j) := by
    dsimp [v, k1]; rw [← hshj, shockSiteDensity_at_shock]
  have hstep := isShockStableStep_shockDensityStar hr hℓ hα hγ i.val
  have hρj_eq : ρStar j = shockDensityStar α γ r ℓ (i.val + 1) := by simp [ρStar, hji]
  have ha : v k false * v k true ≠ 0 := by
    rw [hvk, bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hstep.2.1).ne' hstep.1.ne'
  have hat : v k1 false * v k1 true ≠ 0 := by
    rw [hvk1, hρj_eq, bernoulliMarginal_false, bernoulliMarginal_true]
    exact mul_ne_zero (sub_pos.mpr hstep.2.2.2.1).ne' hstep.2.2.1.ne'
  have hdet1 : vecDet (v k) e1Vec ≠ 0 := by
    rw [hvk, vecDet_bernoulliMarginal_e1Vec]; exact (sub_pos.mpr hstep.2.1).ne'
  have hdet2 : vecDet (v k1) e1Vec ≠ 0 := by
    rw [hvk1, hρj_eq, vecDet_bernoulliMarginal_e1Vec]; exact (sub_pos.mpr hstep.2.2.2.1).ne'
  have hz : vecFugacity (v k1) = asepQ r ℓ ^ 2 * vecFugacity (v k) := by
    rw [hvk, hvk1, hρj_eq, vecFugacity_bernoulliMarginal, vecFugacity_bernoulliMarginal]
    exact hstep.2.2.2.2
  have hproj := (hBulkMat_proj_C_iff hr hℓ ha hat hdet1 hdet2).mpr hz
  rw [hvk, hvk1, dBulkTildeVec_bernoulliMarginal_e1Vec, dBulkTildeVec_bernoulliMarginal_e1Vec,
    dBulkVec_bernoulliMarginal_e1Vec r ℓ (by rw [hρj_eq]; exact hstep.2.2.2.1.ne),
    dBulkVec_bernoulliMarginal_e1Vec r ℓ hstep.2.1.ne, sub_self, zero_smul, zero_sub,
    neg_smul, neg_neg, ← hvk, ← hvk1] at hproj
  let c : Fin 2 → ℝ := fun m ↦ if m = 0 then (r - ℓ) * ρStar j else -(r - ℓ) * ρStar i
  let u : Fin 2 → Bool → ℝ := fun m ↦ if m = 0 then v k else e1Vec
  let w : Fin 2 → Bool → ℝ := fun m ↦ if m = 0 then e1Vec else v k1
  have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
      ∑ m : Fin 2, c m • pairKet (u m) (w m) := by
    rw [Fin.sum_univ_two]
    simp only [c, u, w, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
      ((r - ℓ) * ρStar j) • pairKet (v k) e1Vec + (-(r - ℓ) * ρStar i) • pairKet e1Vec (v k1)
    rw [hproj]; ext p; simp; ring
  have hbond := bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v Finset.univ c u w hpair
  rw [Fin.sum_univ_two] at hbond
  have h0 : Function.update (Function.update v k (u 0)) k1 (w 0) = Function.update v k1 e1Vec := by
    dsimp [u, w]; simp [Function.update_eq_self]
  have h1 : Function.update (Function.update v k (u 1)) k1 (w 1) = Function.update v k e1Vec := by
    dsimp [u, w]
    have hne_kk1 : k ≠ k1 := Fin.ext_iff.ne.mpr (by dsimp [k1]; omega)
    simp [Function.update_comm hne_kk1, Function.update_eq_self]
  change bondOp k hk (hBulkMat r ℓ) *ᵥ ketProd v = _
  rw [hbond, h0, h1]
  ext η
  simp only [c, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, k1]
  ring

private lemma bondOp_hBulkMat_bulkBulk {L N : ℕ} (hN : 1 ≤ N) (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (r ℓ : ℝ) {k : Fin L} (hk : k.val + 1 < L)
    (hno0 : ∀ j : Fin N, x.pos j ≠ k) (hno1 : ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩) :
    bondOp k hk (hBulkMat r ℓ) *ᵥ shockMeasureVec x ρ ρStar = 0 := by
  let k1 : Fin L := ⟨k.val + 1, hk⟩
  have hgap : shockGapIndex x k1 = shockGapIndex x k :=
    shockGapIndex_eq_of_bulk_bond hN x hk hno0 hno1
  let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar m)
  have hvk : v k = v k1 := by
    dsimp [v]
    rw [shockSiteDensity_of_forall_ne x ρ ρStar hno0, shockSiteDensity_of_forall_ne x ρ ρStar hno1,
      hgap]
  have hzero : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) = 0 := by
    rw [hvk, hBulkMat_mulVec_pairKet, vecDet_self, zero_smul]
  have hpair : hBulkMat r ℓ *ᵥ pairKet (v k) (v k1) =
      ∑ m ∈ (∅ : Finset (Fin 1)), (0 : ℝ) • pairKet e1Vec e1Vec := by simp [hzero]
  simpa [shockMeasureVec_def] using
    bondOp_mulVec_ketProd_of_eq k hk (hBulkMat r ℓ) v ∅ _ _ _ hpair

private lemma shockGapIndex_zero_of_pos {L N : ℕ} (hN : 1 ≤ N) (x : ShockConfig L N)
    (h0 : ∀ j : Fin N, x.pos j ≠ ⟨0, by have := (x.pos ⟨0, hN⟩).isLt; omega⟩) :
    shockGapIndex x ⟨0, by have := (x.pos ⟨0, hN⟩).isLt; omega⟩ = 0 :=
  shockGapIndex_lt_first hN x (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦
    h0 ⟨0, hN⟩ (Fin.ext hv)))

private lemma shockGapIndex_last_of_lt {L N : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) (x : ShockConfig L N)
    (hLm : ∀ j : Fin N, x.pos j ≠ ⟨L - 1, by omega⟩) :
    shockGapIndex x ⟨L - 1, by omega⟩ = Fin.last N := by
  refine shockGapIndex_gt_last hN x (Fin.lt_def.mpr ?_)
  have hne : (x.pos ⟨N - 1, by omega⟩).val ≠ L - 1 := fun hv ↦ hLm ⟨N - 1, by omega⟩ (Fin.ext hv)
  have hlt : (x.pos ⟨N - 1, by omega⟩).val < L := (x.pos _).isLt
  dsimp; omega

/-- Uniform telescoping closure identity (`1 ≤ N ≤ L`, `2 ≤ L`) for `asepHamiltonian` acting on
Bernoulli shock measures `shockMeasureVec x ρ ρStar`. -/
theorem asepHamiltonian_mulVec_shockMeasureVec {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) (x : ShockConfig L N) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    asepHamiltonian hL r ℓ α β γ δ *ᵥ shockMeasureVec x ρ ρStar =
      -∑ y : ShockConfig L N,
        shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L x y •
          shockMeasureVec y ρ ρStar := by
  classical
  intro ρStar
  let μ : ShockConfig L N → SpinConfig L → ℝ := fun y ↦ shockMeasureVec y ρ ρStar
  let v : Fin L → Bool → ℝ := fun m ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar m)
  let flux : Fin L → SpinConfig L → ℝ := fun k ↦
    if h : ∃ i : Fin N, x.pos i = k then
      ((r - ℓ) * ρStar h.choose) • ketProd (Function.update v k e1Vec)
    else
      ((r - ℓ) * ρ (shockGapIndex x k)) • μ x
  have hflux_shock : ∀ (k : Fin L) (i : Fin N), x.pos i = k →
      flux k = ((r - ℓ) * ρStar i) • ketProd (Function.update v k e1Vec) := fun k i hi ↦ by
    have hex : ∃ j : Fin N, x.pos j = k := ⟨i, hi⟩
    have hch : hex.choose = i := x.strictMono.injective (hex.choose_spec.trans hi.symm)
    dsimp [flux]; rw [dite_eq_left hex, hch]
  have hflux_bulk : ∀ (k : Fin L), (∀ i : Fin N, x.pos i ≠ k) →
      flux k = ((r - ℓ) * ρ (shockGapIndex x k)) • μ x := fun k hno ↦ by
    dsimp [flux]; exact dite_eq_right fun ⟨i, hi⟩ ↦ hno i hi
  have hs1 : ∀ j : Fin N, ρStar j < 1 := fun j ↦ shockDensityStar_lt_one hα hγ hr hℓ j.val
  have hleft : localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) *ᵥ μ x = flux ⟨0, by omega⟩ := by
    change localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) *ᵥ ketProd v = _
    rw [localOp_mulVec_ketProd]
    by_cases h0 : ∃ i : Fin N, x.pos i = ⟨0, by omega⟩
    · obtain ⟨i, hi⟩ := h0
      have hi0 : i = ⟨0, hN⟩ := by
        apply Fin.ext; have hb := (shockConfig_val_bounds x i).1
        have hv := congrArg Fin.val hi; dsimp at hv; omega
      subst hi0
      have hst0 : ρStar ⟨0, hN⟩ = shockDensity1 α γ := by
        dsimp [ρStar]; exact shockDensityStar_zero hγ.ne' (by linarith)
      have hv0 : v ⟨0, by omega⟩ = bernoulliMarginal (shockDensity1 α γ) := by
        dsimp [v]; rw [← hi, shockSiteDensity_at_shock, hst0]
      have hmin := hMinusMat_mulVec_shockDensity1 (r := r) (ℓ := ℓ) hα hγ
      rw [← hv0] at hmin
      rw [hmin, ketProd_update_smul, hflux_shock ⟨0, by omega⟩ ⟨0, hN⟩ hi, hst0]
    · have hno : ∀ j : Fin N, x.pos j ≠ ⟨0, by omega⟩ := fun j hj ↦ h0 ⟨j, hj⟩
      have hgap := shockGapIndex_zero_of_pos hN x hno
      have hv0 : v ⟨0, by omega⟩ = bernoulliMarginal (ρ 0) := by
        dsimp [v]; rw [shockSiteDensity_of_forall_ne x ρ ρStar hno, hgap]
      have hbc : fugacity (ρ 0) = (kappaPlus r ℓ α γ)⁻¹ := by
        rw [hρ0, fugacity_leftDensity hα hγ]
      have hs0 := hs ⟨0, hN⟩
      have h0eq : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
      rw [h0eq] at hs0
      have hmin := hMinusMat_mulVec_of_leftDensity hα hγ hs0.1 hs0.2.1 hbc
      rw [← hv0] at hmin
      rw [hmin, ketProd_update_smul, Function.update_eq_self, hflux_bulk ⟨0, by omega⟩ hno, hgap]
      rfl
  have hright : localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) *ᵥ μ x =
      -flux ⟨L - 1, by omega⟩ := by
    change localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) *ᵥ ketProd v = _
    rw [localOp_mulVec_ketProd]
    by_cases hL1 : ∃ i : Fin N, x.pos i = ⟨L - 1, by omega⟩
    · obtain ⟨i, hi⟩ := hL1
      have hiN : i = ⟨N - 1, by omega⟩ := by
        apply Fin.ext; have hb := (shockConfig_val_bounds x i).2
        have hv := congrArg Fin.val hi; dsimp at hv ⊢; omega
      have hvL : v ⟨L - 1, by omega⟩ = bernoulliMarginal (ρStar i) := by
        dsimp [v]; rw [← hi, shockSiteDensity_at_shock]
      have hival : i.val = N - 1 := congrArg Fin.val hiN
      have hlast_f : fugacity (ρStar i) = δ / β := by
        dsimp [ρStar]; rw [hival]; exact fugacity_shockDensityStar_last hN hr hℓ hα hβ hγ hδ hBM
      have hpl := hPlusMat_mulVec_of_fugacity_eq_div (r := r) (ℓ := ℓ) hβ (hs1 i).ne hlast_f
      rw [← hvL] at hpl
      rw [hpl, ketProd_update_smul, hflux_shock ⟨L - 1, by omega⟩ i hi,
        show (-(r - ℓ) * ρStar i) = -((r - ℓ) * ρStar i) by ring, neg_smul]
    · have hno : ∀ j : Fin N, x.pos j ≠ ⟨L - 1, by omega⟩ := fun j hj ↦ hL1 ⟨j, hj⟩
      have hgap := shockGapIndex_last_of_lt hN hL x hno
      have hvL : v ⟨L - 1, by omega⟩ = bernoulliMarginal (ρ (Fin.last N)) := by
        dsimp [v]; rw [shockSiteDensity_of_forall_ne x ρ ρStar hno, hgap]
      have hlast := fugacity_last_of_isShockStable hs
      have hB : kappaPlus r ℓ α γ * kappaPlus r ℓ β δ = asepQ r ℓ ^ (2 * N) :=
        (inManifoldB_iff N r ℓ α β γ δ).mp hBM.1
      have hbc : fugacity (ρ (Fin.last N)) = kappaPlus r ℓ β δ := by
        rw [hlast, hρ0, fugacity_leftDensity hα hγ, ← hB]
        have hkp : kappaPlus r ℓ α γ ≠ 0 := (kappaPlus_pos hα hγ).ne'
        field_simp
      have hsN := hs ⟨N - 1, by omega⟩
      have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := Fin.ext (by simp; omega)
      rw [hsucc] at hsN
      have hpl := hPlusMat_mulVec_of_rightDensity hβ hδ hsN.2.2.1 hsN.2.2.2.1 hbc
      rw [← hvL] at hpl
      rw [hpl, ketProd_update_smul, Function.update_eq_self, hflux_bulk ⟨L - 1, by omega⟩ hno,
        hgap, show (-(r - ℓ) * ρ (Fin.last N)) = -((r - ℓ) * ρ (Fin.last N)) by ring, neg_smul]
      rfl
  let dL := shockLeftRates r ℓ ρ
  let dR := shockRightRates r ℓ ρ
  let termL : Fin L → Fin N → SpinConfig L → ℝ := fun k i ↦
    if h : ∃ hk : k.val + 1 < L, (∀ j : Fin N, x.pos j ≠ k) ∧ x.pos i = ⟨k.val + 1, hk⟩ then
      dL i • (μ x - μ (hopLeft x i (canHopLeft_of_bond x h.1 h.2.1 h.2.2)))
    else 0
  let termR : Fin L → Fin N → SpinConfig L → ℝ := fun k i ↦
    if h : ∃ hk : k.val + 1 < L, x.pos i = k ∧ ∀ j : Fin N, x.pos j ≠ ⟨k.val + 1, hk⟩ then
      dR i • (μ x - μ (hopRight x i (canHopRight_of_bond x h.1 h.2.1 h.2.2)))
    else 0
  have hbond : ∀ (k : Fin L) (hk : k.val + 1 < L),
      bondOp k hk (hBulkMat r ℓ) *ᵥ μ x =
        (∑ i : Fin N, termL k i) + (∑ i : Fin N, termR k i) +
          (flux ⟨k.val + 1, hk⟩ - flux k) := by
    intro k hk
    let k1 : Fin L := ⟨k.val + 1, hk⟩
    by_cases h0 : ∃ i : Fin N, x.pos i = k <;> by_cases h1 : ∃ j : Fin N, x.pos j = k1
    · obtain ⟨i, hi⟩ := h0; obtain ⟨j, hj⟩ := h1
      have hL0 : ∑ m : Fin N, termL k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termL]; exact dite_eq_right fun hc ↦ hc.2.1 i hi
      have hR0 : ∑ m : Fin N, termR k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termR]; exact dite_eq_right fun hc ↦ hc.2.2 j hj
      rw [hL0, hR0, add_zero, zero_add, hflux_shock k1 j hj, hflux_shock k i hi]
      exact bondOp_hBulkMat_shockShock x ρ hr hℓ hα hγ hk hi hj
    · obtain ⟨i, hi⟩ := h0
      have hno1 : ∀ m : Fin N, x.pos m ≠ k1 := fun m hm ↦ h1 ⟨m, hm⟩
      have hL0 : ∑ m : Fin N, termL k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termL]; exact dite_eq_right fun hc ↦ hc.2.1 i hi
      have hR1 : ∑ m : Fin N, termR k m =
          dR i • (μ x - μ (hopRight x i (canHopRight_of_bond x hk hi hno1))) := by
        refine (Finset.sum_eq_single i (fun m _ hm ↦ ?_) (by simp)).trans ?_
        · dsimp [termR]
          exact dite_eq_right fun hc ↦ hm (x.strictMono.injective (hc.2.1.trans hi.symm))
        · dsimp [termR]; rw [dite_eq_left ⟨hk, hi, hno1⟩]
      have hgap := shockGapIndex_after_shock x hk hi hno1
      rw [hL0, zero_add, hR1, hflux_bulk k1 hno1, hgap, hflux_shock k i hi]
      exact bondOp_hBulkMat_shockBulk x ρ ρStar hr hℓ hne hs hs1 hk hi hno1
    · obtain ⟨i, hi⟩ := h1
      have hno0 : ∀ m : Fin N, x.pos m ≠ k := fun m hm ↦ h0 ⟨m, hm⟩
      have hR0 : ∑ m : Fin N, termR k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termR]; exact dite_eq_right fun hc ↦ hc.2.2 i hi
      have hL1 : ∑ m : Fin N, termL k m =
          dL i • (μ x - μ (hopLeft x i (canHopLeft_of_bond x hk hno0 hi))) := by
        refine (Finset.sum_eq_single i (fun m _ hm ↦ ?_) (by simp)).trans ?_
        · dsimp [termL]
          exact dite_eq_right fun hc ↦ hm (x.strictMono.injective (hc.2.2.trans hi.symm))
        · dsimp [termL]; rw [dite_eq_left ⟨hk, hno0, hi⟩]
      have hgap := shockGapIndex_before_shock x hk hno0 hi
      rw [hR0, add_zero, hL1, hflux_shock k1 i hi, hflux_bulk k hno0, hgap]
      exact bondOp_hBulkMat_bulkShock x ρ ρStar hr hℓ hne hs hs1 hk hno0 hi
    · have hno0 : ∀ m : Fin N, x.pos m ≠ k := fun m hm ↦ h0 ⟨m, hm⟩
      have hno1 : ∀ m : Fin N, x.pos m ≠ k1 := fun m hm ↦ h1 ⟨m, hm⟩
      have hL0 : ∑ m : Fin N, termL k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termL]; exact dite_eq_right fun hc ↦ hno1 m hc.2.2
      have hR0 : ∑ m : Fin N, termR k m = 0 := Finset.sum_eq_zero fun m _ ↦ by
        dsimp [termR]; exact dite_eq_right fun hc ↦ hno0 m hc.2.1
      have hgap : shockGapIndex x k1 = shockGapIndex x k :=
        shockGapIndex_eq_of_bulk_bond hN x hk hno0 hno1
      rw [hL0, hR0, add_zero, zero_add, hflux_bulk k1 hno1, hflux_bulk k hno0, hgap, sub_self]
      exact bondOp_hBulkMat_bulkBulk hN x ρ ρStar r ℓ hk hno0 hno1
  let g : ℕ → SpinConfig L → ℝ := fun n ↦ if hn : n < L then flux ⟨n, hn⟩ else 0
  have htele : (∑ k : Fin L, if hk : k.val + 1 < L then flux ⟨k.val + 1, hk⟩ - flux k else 0) =
      flux ⟨L - 1, by omega⟩ - flux ⟨0, by omega⟩ := by
    let f : ℕ → SpinConfig L → ℝ := fun n ↦
      if hn : n + 1 < L then flux ⟨n + 1, hn⟩ - flux ⟨n, by omega⟩ else 0
    have hf : (∑ k : Fin L, if hk : k.val + 1 < L then flux ⟨k.val + 1, hk⟩ - flux k else 0) =
        ∑ k : Fin L, f k.val := Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k.val + 1 < L <;> simp [f, hk]
    rw [hf, Fin.sum_univ_eq_sum_range,
      show ∑ n ∈ Finset.range L, f n = ∑ n ∈ Finset.range ((L - 1) + 1), f n by congr 2; omega,
      Finset.sum_range_succ, show f (L - 1) = 0 by dsimp [f]; rw [dite_eq_right (by omega)],
      add_zero]
    have hfg : ∑ n ∈ Finset.range (L - 1), f n = ∑ n ∈ Finset.range (L - 1), (g (n + 1) - g n) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn1 : n + 1 < L := by rw [Finset.mem_range] at hn; omega
        simp [f, g, hn1, show n < L by omega]
    rw [hfg, Finset.sum_range_sub g (L - 1)]
    simp [g, show 0 < L by omega, show L - 1 < L by omega]
  have hsum_bonds :
      (∑ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ μ x) =
        (∑ k : Fin L, ∑ i : Fin N, termL k i) + (∑ k : Fin L, ∑ i : Fin N, termR k i) +
          (flux ⟨L - 1, by omega⟩ - flux ⟨0, by omega⟩) := by
    have hpt : ∀ k : Fin L,
        (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) *ᵥ μ x =
          ((∑ i : Fin N, termL k i) + (∑ i : Fin N, termR k i)) +
            (if hk : k.val + 1 < L then flux ⟨k.val + 1, hk⟩ - flux k else 0) := by
      intro k
      by_cases hk : k.val + 1 < L
      · rw [dite_eq_left hk, dite_eq_left hk]; exact hbond k hk
      · rw [dite_eq_right hk, dite_eq_right hk, Matrix.zero_mulVec, add_zero]
        have hL0 : ∑ i : Fin N, termL k i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by dsimp [termL]; exact dite_eq_right fun hc ↦ hk hc.1
        have hR0 : ∑ i : Fin N, termR k i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by dsimp [termR]; exact dite_eq_right fun hc ↦ hk hc.1
        rw [hL0, hR0, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, htele]
  have hLsum : (∑ k : Fin L, ∑ i : Fin N, termL k i) =
      ∑ i : Fin N, if h : CanHopLeft x i then dL i • (μ x - μ (hopLeft x i h)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hCL : CanHopLeft x i
    · have hi_pos : 0 < (x.pos i).val := hCL.1
      have hi_lt : (x.pos i).val < L := (x.pos i).isLt
      let km : Fin L := ⟨(x.pos i).val - 1, by omega⟩
      have hkm : km.val + 1 < L := by dsimp [km]; omega
      have hkm_eq : x.pos i = ⟨km.val + 1, hkm⟩ := Fin.ext (by dsimp [km]; omega)
      have hkm_no : ∀ j : Fin N, x.pos j ≠ km := fun j hj ↦ by
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · have hprev := hCL.2 (by have : j.val < i.val := hlt; omega)
          have hjle := x.strictMono.monotone (show j ≤ ⟨i.val - 1, by omega⟩ from
            by change j.val ≤ i.val - 1; have : j.val < i.val := hlt; omega)
          have hv := congrArg Fin.val hj; dsimp [km] at hv
          have hvle := Fin.le_def.mp hjle; omega
        · have hv := congrArg Fin.val hj; dsimp [km] at hv; omega
        · have hlt := Fin.lt_def.mp (x.strictMono hgt)
          have hv := congrArg Fin.val hj; dsimp [km] at hv; omega
      rw [dite_eq_left hCL]
      refine (Finset.sum_eq_single km (fun k _ hk_ne ↦ ?_) (by simp)).trans ?_
      · dsimp [termL]
        exact dite_eq_right fun hc ↦ hk_ne (Fin.ext (by
          have hv := congrArg Fin.val hc.2.2; dsimp [km] at hv ⊢; omega))
      · dsimp [termL]; rw [dite_eq_left ⟨hkm, hkm_no, hkm_eq⟩]
    · rw [dite_eq_right hCL]
      exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp [termL]; exact dite_eq_right fun hc ↦ hCL (canHopLeft_of_bond x hc.1 hc.2.1 hc.2.2)
  have hRsum : (∑ k : Fin L, ∑ i : Fin N, termR k i) =
      ∑ i : Fin N, if h : CanHopRight x i then dR i • (μ x - μ (hopRight x i h)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hCR : CanHopRight x i
    · have hlt : (x.pos i).val + 1 < L := hCR.1
      have hno : ∀ j : Fin N, x.pos j ≠ ⟨(x.pos i).val + 1, hlt⟩ := fun j hj ↦ by
        rcases lt_trichotomy j i with hltj | rfl | hgtj
        · have hlt1 := Fin.lt_def.mp (x.strictMono hltj)
          have hv := congrArg Fin.val hj; dsimp at hv; omega
        · have hv := congrArg Fin.val hj; dsimp at hv; omega
        · have hiN : i.val + 1 < N := by have : i.val < j.val := hgtj; omega
          have hnext := hCR.2 hiN
          have hjge := x.strictMono.monotone (show ⟨i.val + 1, hiN⟩ ≤ j from
            by change i.val + 1 ≤ j.val; have : i.val < j.val := hgtj; omega)
          have hv := congrArg Fin.val hj; dsimp at hv
          have hvge := Fin.le_def.mp hjge; omega
      rw [dite_eq_left hCR]
      refine (Finset.sum_eq_single (x.pos i) (fun k _ hk_ne ↦ ?_) (by simp)).trans ?_
      · dsimp [termR]; exact dite_eq_right fun hc ↦ hk_ne hc.2.1.symm
      · dsimp [termR]; rw [dite_eq_left ⟨hlt, rfl, hno⟩]
    · rw [dite_eq_right hCR]
      exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp [termR]; exact dite_eq_right fun hc ↦ hCR (canHopRight_of_bond x hc.1 hc.2.1 hc.2.2)
  have hrhs : (-∑ y : ShockConfig L N, shockMatrix dL dR L x y • μ y) =
      (∑ i : Fin N, if h : CanHopLeft x i then dL i • (μ x - μ (hopLeft x i h)) else 0) +
        (∑ i : Fin N, if h : CanHopRight x i then dR i • (μ x - μ (hopRight x i h)) else 0) := by
    have hmat : (∑ y : ShockConfig L N, shockMatrix dL dR L x y • μ y) =
        ∑ i : Fin N,
          ((if h : CanHopLeft x i then dL i • (μ (hopLeft x i h) - μ x) else 0) +
            (if h : CanHopRight x i then dR i • (μ (hopRight x i h) - μ x) else 0)) := by
      have hterm : ∀ y : ShockConfig L N, shockMatrix dL dR L x y • μ y =
          ∑ i : Fin N,
            ((if h : CanHopLeft x i then
                (dL i * ((if y = hopLeft x i h then (1 : ℝ) else 0) - if y = x then 1 else 0)) •
                  μ y
              else 0) +
              (if h : CanHopRight x i then
                (dR i * ((if y = hopRight x i h then (1 : ℝ) else 0) - if y = x then 1 else 0)) •
                  μ y
              else 0)) := fun y ↦ by
        rw [shockMatrix_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_smul]
        congr 1 <;> [by_cases h : CanHopLeft x i; by_cases h : CanHopRight x i] <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hCL : CanHopLeft x i
        · simp_rw [dite_eq_left hCL]
          have hpt : ∀ y : ShockConfig L N,
              (dL i * ((if y = hopLeft x i hCL then (1 : ℝ) else 0) - if y = x then 1 else 0)) •
                μ y =
              (if y = hopLeft x i hCL then dL i • μ y else 0) -
                (if y = x then dL i • μ y else 0) := fun y ↦ by
            by_cases h1 : y = hopLeft x i hCL
            · subst h1; simp [hopLeft_ne_self x i hCL]
            · by_cases h2 : y = x
              · rw [h2]; simp [(hopLeft_ne_self x i hCL).symm]
              · simp [h1, h2]
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            smul_sub]
        · simp_rw [dite_eq_right hCL]; simp
      · by_cases hCR : CanHopRight x i
        · simp_rw [dite_eq_left hCR]
          have hpt : ∀ y : ShockConfig L N,
              (dR i * ((if y = hopRight x i hCR then (1 : ℝ) else 0) - if y = x then 1 else 0)) •
                μ y =
              (if y = hopRight x i hCR then dR i • μ y else 0) -
                (if y = x then dR i • μ y else 0) := fun y ↦ by
            by_cases h1 : y = hopRight x i hCR
            · subst h1; simp [hopRight_ne_self x i hCR]
            · by_cases h2 : y = x
              · rw [h2]; simp [(hopRight_ne_self x i hCR).symm]
              · simp [h1, h2]
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            smul_sub]
        · simp_rw [dite_eq_right hCR]; simp
    rw [hmat, Finset.sum_add_distrib, neg_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · by_cases hCL : CanHopLeft x i
      · rw [dite_eq_left hCL, dite_eq_left hCL, ← smul_neg, neg_sub]
      · simp [hCL]
    · by_cases hCR : CanHopRight x i
      · rw [dite_eq_left hCR, dite_eq_left hCR, ← smul_neg, neg_sub]
      · simp [hCR]
  rw [asepHamiltonian_eq_sum_hBulk_hEdge, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    hsum_bonds, hleft, hright, hLsum, hRsum, hrhs]
  abel

/-- Intertwining relation `S * W = Q * S` (`1 ≤ N ≤ L`, `2 ≤ L`) under bulk shock stability and
`InManifoldBM 1 N`. -/
theorem intertwine_nShock_of_isShockStable {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    shockMeasureMatrix (L := L) ρ ρStar * asepMatrix hL r ℓ α β γ δ =
      shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L *
        shockMeasureMatrix (L := L) ρ ρStar := by
  intro ρStar
  rw [intertwine_iff_asepHamiltonian hL r ℓ α β γ δ]
  intro x
  exact asepHamiltonian_mulVec_shockMeasureVec hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM x

/-- Forward reverse-duality theorem (`1 ≤ N ≤ L`, `2 ≤ L`): bulk shock stability and
`InManifoldBM 1 N` imply `IsReverseDualOperator Q W R`. -/
theorem isReverseDualOperator_nShock_of_isShockStable {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
      (asepMatrix hL r ℓ α β γ δ) (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) :=
  isReverseDualOperator_of_intertwine
    (isReversibleMeasure_shockMatrix_of_isShockStable hr hℓ hne hs)
    (intertwine_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM)

end UniformTelescopingClosure

end Papers.arxiv_2211_02844
