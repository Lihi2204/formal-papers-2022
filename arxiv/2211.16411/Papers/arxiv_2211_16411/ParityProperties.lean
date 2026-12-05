module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. B. Watson, Z. E. Musielak, "On The
   Physical Non-Equivalence of Chiral Bases", arXiv:2211.16411 (v1),
   https://arxiv.org/abs/2211.16411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16411.ChiralDirac

/-!
# Intrinsic Parity Operators, Projectors, and Mixed-Parity Splitting

This module defines the spinor and spacetime intrinsic parity operators `paritySpinorOp` and
`parityFieldOp`, verifies rest-frame parity relations for Dirac and chiral plane-wave spinors,
develops the orthogonal parity projectors `posParityProj` and `negParityProj`, proves the
mixed-parity splitting of rest-frame chiral spinors illustrated in Figure 1
(`Energy_Parity_Diagram.png`), and shows that `chiralSpinorU`/`V` fail to be parity eigenspinors
whenever `sin α ≠ 0`, all under standard Lean axioms.

## Main declarations

* `IsParityPhase`, `paritySpinorOp`, `paritySpinorOp_mem_unitaryGroup`, `paritySpinorOp_unitary`
* `spatialReflect`, `parityFieldOp`, `IsParityEigenspinor`, `paritySpinorOp_eigenvalue_eq`
* `paritySpinorOp_rest_diracU`, `paritySpinorOp_rest_diracV`, `parityFieldOp_rest_psiPlus0`,
  `parityFieldOp_rest_psiMinus0`, `paritySpinorOp_rest_chiralU`, `paritySpinorOp_rest_chiralV`
* `posParityProj`, `negParityProj`, `posParityProj_sq`, `negParityProj_sq`,
  `posParityProj_add_negParityProj`
* `posParityProj_chiralSpinorU_rest`, `negParityProj_chiralSpinorU_rest`,
  `posParityProj_chiralSpinorV_rest`, `negParityProj_chiralSpinorV_rest`
* `chiralSpinorU_rest_not_parityEigen`, `chiralSpinorV_rest_not_parityEigen`

## Source correspondence

* Section 3 (`main.tex:119-128`, Figure 1  at
  `main.tex:137-147`, `arXiv:2211.16411v1`): intrinsic parity `paritySpinorOp`, rest-frame CDE
  parity relations (`paritySpinorOp_rest_chiralU`/`V` retaining the phase factor `lam` from
  `main.tex:120`, suppressed at `main.tex:123-124`), orthogonal projectors
  `posParityProj`/`negParityProj`, mixed-parity decomposition, and failure of rest-frame
  `chiralSpinorU`/`V` to be parity eigenspinors for `sin α ≠ 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Parity operators and eigenspinors -/

/-- Valid intrinsic parity phase factors `λ ∈ {1, -1, i, -i}` for Dirac bi-spinors. -/
def IsParityPhase (lam : ℂ) : Prop :=
  lam ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)

/-- Unapplied defining equation for `IsParityPhase`. -/
theorem isParityPhase_def :
    IsParityPhase = fun lam ↦ lam ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by rfl

/-- Membership characterization of `IsParityPhase`. -/
theorem isParityPhase_iff (lam : ℂ) :
    IsParityPhase lam ↔ lam ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := Iff.rfl

/-- `1` is a valid parity phase factor. -/
@[simp]
theorem isParityPhase_one : IsParityPhase 1 := by simp [isParityPhase_iff]

/-- `-1` is a valid parity phase factor. -/
@[simp]
theorem isParityPhase_neg_one : IsParityPhase (-1) := by simp [isParityPhase_iff]

/-- `i` is a valid parity phase factor. -/
@[simp]
theorem isParityPhase_I : IsParityPhase Complex.I := by simp [isParityPhase_iff]

/-- `-i` is a valid parity phase factor. -/
@[simp]
theorem isParityPhase_neg_I : IsParityPhase (-Complex.I) := by simp [isParityPhase_iff]

/-- Every valid parity phase factor is nonzero. -/
theorem isParityPhase_ne_zero {lam : ℂ} (h : IsParityPhase lam) : lam ≠ 0 := by
  rw [isParityPhase_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact Complex.I_ne_zero
  · exact neg_ne_zero.mpr Complex.I_ne_zero

/-- Every valid parity phase factor satisfies `star lam * lam = 1`. -/
theorem isParityPhase_star_mul_self {lam : ℂ} (h : IsParityPhase lam) : star lam * lam = 1 := by
  rw [isParityPhase_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- The spinor intrinsic parity operator `P̂ = λ γ⁰`. -/
def paritySpinorOp (lam : ℂ) (d : DiracMatrices) : Matrix (Fin 4) (Fin 4) ℂ :=
  lam • d.γ 0

/-- Unapplied defining equation for `paritySpinorOp`. -/
theorem paritySpinorOp_def :
    paritySpinorOp = fun lam d ↦ lam • d.γ 0 := by rfl

/-- Evaluation of `paritySpinorOp`. -/
@[simp]
theorem paritySpinorOp_apply (lam : ℂ) (d : DiracMatrices) :
    paritySpinorOp lam d = lam • d.γ 0 := by rfl

/-- `paritySpinorOp lam d` belongs to `Matrix.unitaryGroup (Fin 4) ℂ` when `IsParityPhase lam`. -/
theorem paritySpinorOp_mem_unitaryGroup {lam : ℂ} (hlam : IsParityPhase lam) (d : DiracMatrices) :
    paritySpinorOp lam d ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change paritySpinorOp lam d * (paritySpinorOp lam d)ᴴ = 1
  have hmul : lam * star lam = 1 := by simpa [mul_comm] using isParityPhase_star_mul_self hlam
  rw [paritySpinorOp_apply, Matrix.conjTranspose_smul, d.γ_conjTranspose_zero,
    Matrix.smul_mul, Matrix.mul_smul, d.γ_sq_zero, smul_smul, hmul, one_smul]

/-- `paritySpinorOp lam d` bundled as an element of `Matrix.unitaryGroup (Fin 4) ℂ`. -/
noncomputable def paritySpinorOp_unitary {lam : ℂ} (hlam : IsParityPhase lam) (d : DiracMatrices) :
    Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨paritySpinorOp lam d, paritySpinorOp_mem_unitaryGroup hlam d⟩

/-- Underlying matrix of `paritySpinorOp_unitary`. -/
@[simp]
theorem coe_paritySpinorOp_unitary {lam : ℂ} (hlam : IsParityPhase lam) (d : DiracMatrices) :
    (paritySpinorOp_unitary hlam d : Matrix (Fin 4) (Fin 4) ℂ) = paritySpinorOp lam d := by rfl

/-- In the standard Dirac representation, `paritySpinorOp lam diracGamma` is never `1`. -/
theorem paritySpinorOp_diracGamma_ne_one (lam : ℂ) :
    paritySpinorOp lam diracGamma ≠ 1 := by
  intro h
  have h00 : paritySpinorOp lam diracGamma 0 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 :=
    congrFun (congrFun h 0) 0
  have h22 : paritySpinorOp lam diracGamma 2 2 = (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 2 :=
    congrFun (congrFun h 2) 2
  rw [paritySpinorOp_apply, Matrix.smul_apply, smul_eq_mul, diracGamma_γ_zero_apply] at h00 h22
  have hz00 :
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] 0 0 = 1 :=
    rfl
  have hz22 :
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] 2 2 = -1 :=
    rfl
  rw [hz00, mul_one, Matrix.one_apply_eq] at h00
  rw [hz22, mul_neg, mul_one, Matrix.one_apply_eq] at h22
  rw [h00] at h22
  norm_num at h22

/-- Spatial reflection `(t, x₁, x₂, x₃) ↦ (t, -x₁, -x₂, -x₃)`. -/
def spatialReflect (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (x 0) (fun i ↦ -x i.succ)

/-- Unapplied defining equation for `spatialReflect`. -/
theorem spatialReflect_def :
    spatialReflect = fun x ↦ Fin.cons (x 0) (fun i ↦ -x i.succ) := by rfl

/-- Evaluation of `spatialReflect`. -/
@[simp]
theorem spatialReflect_apply (x : Fin 4 → ℝ) :
    spatialReflect x = Fin.cons (x 0) (fun i ↦ -x i.succ) := by rfl

/-- Temporal component of `spatialReflect`. -/
theorem spatialReflect_zero (x : Fin 4 → ℝ) : spatialReflect x 0 = x 0 := by
  simp

/-- Spatial components of `spatialReflect`. -/
theorem spatialReflect_succ (x : Fin 4 → ℝ) (i : Fin 3) :
    spatialReflect x i.succ = -x i.succ := by
  simp

/-- Spatial reflection is an involution. -/
theorem spatialReflect_involutive (x : Fin 4 → ℝ) :
    spatialReflect (spatialReflect x) = x := by
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp

/-- The spacetime parity operator `(P̂ ψ)(x) = λ γ⁰ ψ(t, -x⃗)`. -/
def parityFieldOp (lam : ℂ) (d : DiracMatrices) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    Fin 4 → ℂ :=
  lam • (d.γ 0 *ᵥ ψ (spatialReflect x))

/-- Unapplied defining equation for `parityFieldOp`. -/
theorem parityFieldOp_def :
    parityFieldOp = fun lam d ψ x ↦ lam • (d.γ 0 *ᵥ ψ (spatialReflect x)) := by rfl

/-- Evaluation of `parityFieldOp`. -/
@[simp]
theorem parityFieldOp_apply (lam : ℂ) (d : DiracMatrices) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    parityFieldOp lam d ψ x = lam • (d.γ 0 *ᵥ ψ (spatialReflect x)) := by rfl

/-- Predicate expressing that a nonzero 4-spinor `w` is an eigenspinor of `paritySpinorOp`. -/
def IsParityEigenspinor (lam : ℂ) (d : DiracMatrices) (w : Fin 4 → ℂ) : Prop :=
  w ≠ 0 ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w

/-- Unapplied defining equation for `IsParityEigenspinor`. -/
theorem isParityEigenspinor_def :
    IsParityEigenspinor = fun lam d w ↦
      w ≠ 0 ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w := by rfl

/-- Characterization of `IsParityEigenspinor`. -/
theorem isParityEigenspinor_iff (lam : ℂ) (d : DiracMatrices) (w : Fin 4 → ℂ) :
    IsParityEigenspinor lam d w ↔ w ≠ 0 ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w :=
  Iff.rfl

/-- Any eigenvalue `μ` of `paritySpinorOp lam d` on a nonzero spinor satisfies `μ = ±λ`. -/
theorem paritySpinorOp_eigenvalue_eq {lam μ : ℂ} {d : DiracMatrices} {w : Fin 4 → ℂ}
    (hw : w ≠ 0) (heig : paritySpinorOp lam d *ᵥ w = μ • w) :
    μ = lam ∨ μ = -lam := by
  have hsq : (paritySpinorOp lam d * paritySpinorOp lam d) *ᵥ w = (lam ^ 2) • w := by
    rw [paritySpinorOp_apply, Matrix.smul_mul, Matrix.mul_smul, d.γ_sq_zero, smul_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec, sq]
  have hmu : (paritySpinorOp lam d * paritySpinorOp lam d) *ᵥ w = (μ ^ 2) • w := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  have hsub : (μ ^ 2 - lam ^ 2) • w = 0 := by
    rw [sub_smul, ← hmu, ← hsq, sub_self]
  rw [smul_eq_zero] at hsub
  rcases hsub with hdiff | hw0
  · have hfac : (μ - lam) * (μ + lam) = 0 := by linear_combination hdiff
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · exact False.elim (hw hw0)

/-- A nonzero eigenspinor of `paritySpinorOp lam d` (with `lam ≠ 0`) is a `±1` eigenspinor
of `d.γ 0`. -/
theorem gamma_zero_eigen_of_parityEigen {lam : ℂ} (hlam : lam ≠ 0)
    {d : DiracMatrices} {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (heig : ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w) :
    d.γ 0 *ᵥ w = w ∨ d.γ 0 *ᵥ w = -w := by
  rcases heig with ⟨μ, h⟩
  have hmu := paritySpinorOp_eigenvalue_eq hw h
  rw [paritySpinorOp_apply, Matrix.smul_mulVec] at h
  rcases hmu with rfl | rfl
  · exact Or.inl (smul_right_injective (Fin 4 → ℂ) hlam h)
  · rw [show (-lam) • w = lam • (-w) by rw [neg_smul, smul_neg]] at h
    exact Or.inr (smul_right_injective (Fin 4 → ℂ) hlam h)

/-! ## Rest-frame parity and mixed-parity decomposition -/

/-- Action of `diracGamma.γ 0` on rest-frame positive-energy Dirac spinors `u_s(0; 0)`. -/
theorem diracGamma_zero_mulVec_diracSpinorU {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    diracGamma.γ 0 *ᵥ diracSpinorU m 0 s = diracSpinorU m 0 s := by
  rw [diracSpinorU_rest hm s]
  fin_cases s <;> simp [diracGamma_zero_mulVec]

/-- Action of `diracGamma.γ 0` on rest-frame negative-energy Dirac spinors `v_s(0; 0)`. -/
theorem diracGamma_zero_mulVec_diracSpinorV {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    diracGamma.γ 0 *ᵥ diracSpinorV m 0 s = -diracSpinorV m 0 s := by
  rw [diracSpinorV_rest hm s]
  fin_cases s <;> simp [diracGamma_zero_mulVec]

/-- Action of `paritySpinorOp` on rest-frame positive-energy Dirac spinors `u_s(0; 0)`. -/
theorem paritySpinorOp_rest_diracU {m : ℝ} (hm : 0 < m) (lam : ℂ) (s : Fin 2) :
    paritySpinorOp lam diracGamma *ᵥ diracSpinorU m 0 s = lam • diracSpinorU m 0 s := by
  rw [paritySpinorOp_apply, Matrix.smul_mulVec, diracGamma_zero_mulVec_diracSpinorU hm s]

/-- Action of `paritySpinorOp` on rest-frame negative-energy Dirac spinors `v_s(0; 0)`. -/
theorem paritySpinorOp_rest_diracV {m : ℝ} (hm : 0 < m) (lam : ℂ) (s : Fin 2) :
    paritySpinorOp lam diracGamma *ᵥ diracSpinorV m 0 s = (-lam) • diracSpinorV m 0 s := by
  rw [paritySpinorOp_apply, Matrix.smul_mulVec, diracGamma_zero_mulVec_diracSpinorV hm s,
    smul_neg, neg_smul]

/-- Action of `parityFieldOp` on the rest-frame positive-energy Dirac plane wave `psiPlus0`. -/
theorem parityFieldOp_rest_psiPlus0 {m : ℝ} (hm : 0 < m) (lam : ℂ) (s : Fin 2)
    (x : Fin 4 → ℝ) :
    parityFieldOp lam diracGamma (psiPlus0 m 0 s) x = lam • psiPlus0 m 0 s x := by
  rw [parityFieldOp_apply, psiPlus0_apply, psiPlus0_apply, onShellMomentum_zero_of_pos hm,
    planeWavePlus_rest, planeWavePlus_rest, spatialReflect_zero, Matrix.mulVec_smul,
    diracGamma_zero_mulVec_diracSpinorU hm s, smul_comm lam]

/-- Action of `parityFieldOp` on the rest-frame negative-energy Dirac plane wave `psiMinus0`. -/
theorem parityFieldOp_rest_psiMinus0 {m : ℝ} (hm : 0 < m) (lam : ℂ) (s : Fin 2)
    (x : Fin 4 → ℝ) :
    parityFieldOp lam diracGamma (psiMinus0 m 0 s) x = (-lam) • psiMinus0 m 0 s x := by
  rw [parityFieldOp_apply, psiMinus0_apply, psiMinus0_apply, onShellMomentum_zero_of_pos hm,
    planeWaveMinus_rest, planeWaveMinus_rest, spatialReflect_zero, Matrix.mulVec_smul,
    diracGamma_zero_mulVec_diracSpinorV hm s, smul_neg, smul_neg, ← neg_smul]

/-- Rest-frame CDE parity relation `P̂ u_s(0; α) = λ e^{-i α γ⁵} u_s(0; α)`. -/
theorem paritySpinorOp_rest_chiralU {m : ℝ} (hm : 0 < m) (lam : ℂ) (α : ℝ) (s : Fin 2) :
    paritySpinorOp lam diracGamma *ᵥ chiralSpinorU m 0 α s =
      lam • (chiralFactor diracGamma α *ᵥ chiralSpinorU m 0 α s) := by
  rw [paritySpinorOp_apply, Matrix.smul_mulVec, chiralSpinorU_eq_chiralRotation,
    Matrix.mulVec_mulVec, γ_mul_chiralRotation, ← Matrix.mulVec_mulVec,
    diracGamma_zero_mulVec_diracSpinorU hm s, ← chiralFactor_mul_chiralRotation,
    Matrix.mulVec_mulVec]

/-- Rest-frame CDE parity relation `P̂ v_s(0; α) = -λ e^{-i α γ⁵} v_s(0; α)`. -/
theorem paritySpinorOp_rest_chiralV {m : ℝ} (hm : 0 < m) (lam : ℂ) (α : ℝ) (s : Fin 2) :
    paritySpinorOp lam diracGamma *ᵥ chiralSpinorV m 0 α s =
      (-lam) • (chiralFactor diracGamma α *ᵥ chiralSpinorV m 0 α s) := by
  rw [paritySpinorOp_apply, Matrix.smul_mulVec, chiralSpinorV_eq_chiralRotation,
    Matrix.mulVec_mulVec, γ_mul_chiralRotation, ← Matrix.mulVec_mulVec,
    diracGamma_zero_mulVec_diracSpinorV hm s, Matrix.mulVec_neg,
    ← chiralFactor_mul_chiralRotation, Matrix.mulVec_mulVec, smul_neg, neg_smul]

private theorem sin_half_ne_zero_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0) :
    Real.sin (α / 2) ≠ 0 := by
  intro h
  apply hsin
  have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    simpa [two_mul] using Real.sin_two_mul (α / 2)
  rw [h2, h, mul_zero, zero_mul]

private theorem cos_half_ne_zero_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0) :
    Real.cos (α / 2) ≠ 0 := by
  intro h
  apply hsin
  have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    simpa [two_mul] using Real.sin_two_mul (α / 2)
  rw [h2, h, mul_zero]

/-- For `sin α ≠ 0`, `cos (α / 2) ≠ 1`. -/
theorem cos_half_ne_one_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0) :
    Real.cos (α / 2) ≠ 1 := by
  intro h
  apply hsin
  have hsq : Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
  rw [h, one_pow] at hsq
  have hsh : Real.sin (α / 2) = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    simpa [two_mul] using Real.sin_two_mul (α / 2)
  rw [h2, hsh, mul_zero, zero_mul]

/-- The positive-parity projector `(1 / 2) • (1 + γ⁰)`. -/
noncomputable def posParityProj (d : DiracMatrices) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + d.γ 0)

/-- Unapplied defining equation for `posParityProj`. -/
theorem posParityProj_def :
    posParityProj = fun d ↦ (1 / 2 : ℂ) • (1 + d.γ 0) := by rfl

/-- Evaluation of `posParityProj`. -/
@[simp]
theorem posParityProj_apply (d : DiracMatrices) :
    posParityProj d = (1 / 2 : ℂ) • (1 + d.γ 0) := by rfl

/-- The negative-parity projector `(1 / 2) • (1 - γ⁰)`. -/
noncomputable def negParityProj (d : DiracMatrices) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 - d.γ 0)

/-- Unapplied defining equation for `negParityProj`. -/
theorem negParityProj_def :
    negParityProj = fun d ↦ (1 / 2 : ℂ) • (1 - d.γ 0) := by rfl

/-- Evaluation of `negParityProj`. -/
@[simp]
theorem negParityProj_apply (d : DiracMatrices) :
    negParityProj d = (1 / 2 : ℂ) • (1 - d.γ 0) := by rfl

/-- `posParityProj d` is idempotent. -/
theorem posParityProj_sq (d : DiracMatrices) :
    posParityProj d * posParityProj d = posParityProj d := by
  rw [posParityProj_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, d.γ_sq_zero]
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + d.γ 0 + (d.γ 0 + 1) = (2 : ℂ) • (1 + d.γ 0) := by
    module
  rw [h2, smul_smul]
  norm_num

/-- `negParityProj d` is idempotent. -/
theorem negParityProj_sq (d : DiracMatrices) :
    negParityProj d * negParityProj d = negParityProj d := by
  rw [negParityProj_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, d.γ_sq_zero]
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) - d.γ 0 - (d.γ 0 - 1) = (2 : ℂ) • (1 - d.γ 0) := by
    module
  rw [h2, smul_smul]
  norm_num

/-- `posParityProj d` and `negParityProj d` are orthogonal. -/
theorem posParityProj_mul_negParityProj (d : DiracMatrices) :
    posParityProj d * negParityProj d = 0 := by
  rw [posParityProj_apply, negParityProj_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one, d.γ_sq_zero]
  have hzero : (1 : Matrix (Fin 4) (Fin 4) ℂ) + d.γ 0 - (d.γ 0 + 1) = 0 := by abel
  rw [hzero, smul_zero]

/-- `negParityProj d` and `posParityProj d` are orthogonal. -/
theorem negParityProj_mul_posParityProj (d : DiracMatrices) :
    negParityProj d * posParityProj d = 0 := by
  rw [posParityProj_apply, negParityProj_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one, d.γ_sq_zero]
  have hzero : (1 : Matrix (Fin 4) (Fin 4) ℂ) - d.γ 0 + (d.γ 0 - 1) = 0 := by abel
  rw [hzero, smul_zero]

/-- Completeness of the parity projectors: `P_+ + P_- = 1`. -/
theorem posParityProj_add_negParityProj (d : DiracMatrices) :
    posParityProj d + negParityProj d = 1 := by
  rw [posParityProj_apply, negParityProj_apply, ← smul_add]
  have hsum : (1 + d.γ 0) + (1 - d.γ 0) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    module
  rw [hsum, smul_smul]
  norm_num

/-- Positive-parity projection of `diracSpinorU m 0 s`. -/
theorem posParityProj_diracU {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    posParityProj diracGamma *ᵥ diracSpinorU m 0 s = diracSpinorU m 0 s := by
  rw [posParityProj_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    diracGamma_zero_mulVec_diracSpinorU hm s, ← two_smul ℂ, smul_smul]
  norm_num

/-- Negative-parity projection of `diracSpinorU m 0 s` vanishes. -/
theorem negParityProj_diracU {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    negParityProj diracGamma *ᵥ diracSpinorU m 0 s = 0 := by
  rw [negParityProj_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    diracGamma_zero_mulVec_diracSpinorU hm s, sub_self, smul_zero]

/-- Positive-parity projection of `diracSpinorV m 0 s` vanishes. -/
theorem posParityProj_diracV {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    posParityProj diracGamma *ᵥ diracSpinorV m 0 s = 0 := by
  rw [posParityProj_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    diracGamma_zero_mulVec_diracSpinorV hm s, add_neg_cancel, smul_zero]

/-- Negative-parity projection of `diracSpinorV m 0 s`. -/
theorem negParityProj_diracV {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    negParityProj diracGamma *ᵥ diracSpinorV m 0 s = diracSpinorV m 0 s := by
  rw [negParityProj_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    diracGamma_zero_mulVec_diracSpinorV hm s, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- Positive-parity component of `chiralSpinorU` at rest (`fig:Energy_Parity_Diagram`). -/
theorem posParityProj_chiralSpinorU_rest {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    posParityProj diracGamma *ᵥ chiralSpinorU m 0 α s =
      (Real.cos (α / 2) : ℂ) • diracSpinorU m 0 s := by
  rw [chiralSpinorU_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    posParityProj_diracU hm s, posParityProj_diracV hm (1 - s), smul_zero, add_zero]

/-- Negative-parity component of `chiralSpinorU` at rest (`fig:Energy_Parity_Diagram`). -/
theorem negParityProj_chiralSpinorU_rest {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    negParityProj diracGamma *ᵥ chiralSpinorU m 0 α s =
      (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m 0 (1 - s) := by
  rw [chiralSpinorU_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    negParityProj_diracU hm s, negParityProj_diracV hm (1 - s), smul_zero, zero_add]

/-- Positive-parity component of `chiralSpinorV` at rest (`fig:Energy_Parity_Diagram`). -/
theorem posParityProj_chiralSpinorV_rest {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    posParityProj diracGamma *ᵥ chiralSpinorV m 0 α s =
      (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m 0 (1 - s) := by
  rw [chiralSpinorV_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    posParityProj_diracV hm s, posParityProj_diracU hm (1 - s), smul_zero, zero_add]

/-- Negative-parity component of `chiralSpinorV` at rest (`fig:Energy_Parity_Diagram`). -/
theorem negParityProj_chiralSpinorV_rest {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    negParityProj diracGamma *ᵥ chiralSpinorV m 0 α s =
      (Real.cos (α / 2) : ℂ) • diracSpinorV m 0 s := by
  rw [chiralSpinorV_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    negParityProj_diracV hm s, negParityProj_diracU hm (1 - s), smul_zero, add_zero]

/-- Rest-frame `u_s(0; α)` is not a parity eigenspinor whenever `sin α ≠ 0`. -/
theorem chiralSpinorU_rest_not_parityEigen {m : ℝ} (hm : 0 < m) {α : ℝ}
    (hsin : Real.sin α ≠ 0) {lam : ℂ} (hlam : IsParityPhase lam) (s : Fin 2) :
    ¬ IsParityEigenspinor lam diracGamma (chiralSpinorU m 0 α s) := by
  rintro ⟨hw, heig⟩
  rcases gamma_zero_eigen_of_parityEigen (isParityPhase_ne_zero hlam) hw heig with hγ | hγ
  · have hneg : negParityProj diracGamma *ᵥ chiralSpinorU m 0 α s = 0 := by
      rw [negParityProj_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        hγ, sub_self, smul_zero]
    rw [negParityProj_chiralSpinorU_rest hm α s, smul_eq_zero] at hneg
    rcases hneg with hs | hv
    · have hs' : Real.sin (α / 2) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left Complex.I_ne_zero)
      exact sin_half_ne_zero_of_sin_ne_zero hsin hs'
    · exact diracSpinorV_ne_zero 0 (1 - s) hm hv
  · have hpos : posParityProj diracGamma *ᵥ chiralSpinorU m 0 α s = 0 := by
      rw [posParityProj_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        hγ, add_neg_cancel, smul_zero]
    rw [posParityProj_chiralSpinorU_rest hm α s, smul_eq_zero] at hpos
    rcases hpos with hc | hu
    · exact cos_half_ne_zero_of_sin_ne_zero hsin (Complex.ofReal_eq_zero.mp hc)
    · exact diracSpinorU_ne_zero 0 s hm hu

/-- Rest-frame `v_s(0; α)` is not a parity eigenspinor whenever `sin α ≠ 0`. -/
theorem chiralSpinorV_rest_not_parityEigen {m : ℝ} (hm : 0 < m) {α : ℝ}
    (hsin : Real.sin α ≠ 0) {lam : ℂ} (hlam : IsParityPhase lam) (s : Fin 2) :
    ¬ IsParityEigenspinor lam diracGamma (chiralSpinorV m 0 α s) := by
  rintro ⟨hw, heig⟩
  rcases gamma_zero_eigen_of_parityEigen (isParityPhase_ne_zero hlam) hw heig with hγ | hγ
  · have hneg : negParityProj diracGamma *ᵥ chiralSpinorV m 0 α s = 0 := by
      rw [negParityProj_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        hγ, sub_self, smul_zero]
    rw [negParityProj_chiralSpinorV_rest hm α s, smul_eq_zero] at hneg
    rcases hneg with hc | hv
    · exact cos_half_ne_zero_of_sin_ne_zero hsin (Complex.ofReal_eq_zero.mp hc)
    · exact diracSpinorV_ne_zero 0 s hm hv
  · have hpos : posParityProj diracGamma *ᵥ chiralSpinorV m 0 α s = 0 := by
      rw [posParityProj_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        hγ, add_neg_cancel, smul_zero]
    rw [posParityProj_chiralSpinorV_rest hm α s, smul_eq_zero] at hpos
    rcases hpos with hs | hu
    · have hs' : Real.sin (α / 2) = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left Complex.I_ne_zero)
      exact sin_half_ne_zero_of_sin_ne_zero hsin hs'
    · exact diracSpinorU_ne_zero 0 (1 - s) hm hu

end Papers.arxiv_2211_16411
