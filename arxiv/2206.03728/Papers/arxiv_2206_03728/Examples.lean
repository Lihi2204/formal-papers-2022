/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03728.Algorithm
public import Papers.arxiv_2206_03728.Eigenmatrix
public import Papers.arxiv_2206_03728.ExactSolution
public import Papers.arxiv_2206_03728.Transform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Worked Examples: 1D, 2D, and 3D B-Transformable Quadratic Systems

Formalization of the concrete worked examples from Ádám Bácsi and Albert Tihamér Kocsis,
*Exactly solvable quadratic differential equation systems through generalized inversion*
(`arXiv:2206.03728v1`): the 1D scalar QDE (`\eqref{eq:ex1}`), the 2D system of Section 4
(`\eqref{eq:example}` and Fig. 1), and the 3D degenerate-eigenmatrix system of Section 5
(`\eqref{eq:example3d}` and Fig. 2).

## Main declarations

- **1D (`\eqref{eq:ex1}`)**: `Papers.arxiv_2206_03728.ex1d_hasDerivAt_inv`,
  `Papers.arxiv_2206_03728.ex1d_isBTransformLinearizable`,
  `Papers.arxiv_2206_03728.ex1d_qdeSol_closedForm`,
  `Papers.arxiv_2206_03728.ex1d_shift_eliminates_const_iff`,
  `Papers.arxiv_2206_03728.ex1d_shift_ode_of_root`,
  `Papers.arxiv_2206_03728.ex1d_shift_negative_witness`.
- **2D (Section 4, `\eqref{eq:example}`, Fig. 1)**: `Papers.arxiv_2206_03728.ex2dQdeA`,
  `Papers.arxiv_2206_03728.ex2dQdev`, `Papers.arxiv_2206_03728.ex2dQdeV`,
  `Papers.arxiv_2206_03728.ex2dR1`, `Papers.arxiv_2206_03728.ex2dR2`,
  `Papers.arxiv_2206_03728.ex2dP11`, `Papers.arxiv_2206_03728.ex2dP22`,
  `Papers.arxiv_2206_03728.ex2dP12`, `Papers.arxiv_2206_03728.ex2dQdeM`,
  `Papers.arxiv_2206_03728.ex2dQdew`, `Papers.arxiv_2206_03728.ex2d_qdeField_eq`,
  `Papers.arxiv_2206_03728.ex2d_eigenvectors`, `Papers.arxiv_2206_03728.ex2d_eigenmatrices`,
  `Papers.arxiv_2206_03728.ex2d_symmEigenmatrix_classification`,
  `Papers.arxiv_2206_03728.ex2d_step2_delRowCol_table`,
  `Papers.arxiv_2206_03728.ex2d_passesPropCond_p11_iff`,
  `Papers.arxiv_2206_03728.ex2d_passesPropCond_p22_iff`,
  `Papers.arxiv_2206_03728.ex2d_passesPropCond_p12_iff`,
  `Papers.arxiv_2206_03728.ex2d_step3_rhs_table`,
  `Papers.arxiv_2206_03728.ex2d_classification`,
  `Papers.arxiv_2206_03728.ex2d_lde_and_nullLines`,
  `Papers.arxiv_2206_03728.ex2d_nullLines_invariant`,
  `Papers.arxiv_2206_03728.ex2d_fixedPoints_iff`,
  `Papers.arxiv_2206_03728.ex2d_fixedPoints_geometry`,
  `Papers.arxiv_2206_03728.ex2d_trajectories`.
- **3D (Section 5, `\eqref{eq:example3d}`, Fig. 2)**: `Papers.arxiv_2206_03728.ex3dQdeA`,
  `Papers.arxiv_2206_03728.ex3dQdev`, `Papers.arxiv_2206_03728.ex3dQdeV`,
  `Papers.arxiv_2206_03728.ex3dP11`, `Papers.arxiv_2206_03728.ex3dP22`,
  `Papers.arxiv_2206_03728.ex3dP33`, `Papers.arxiv_2206_03728.ex3dP12`,
  `Papers.arxiv_2206_03728.ex3dP13`, `Papers.arxiv_2206_03728.ex3dP23`,
  `Papers.arxiv_2206_03728.ex3dP4`, `Papers.arxiv_2206_03728.ex3dQdeM`,
  `Papers.arxiv_2206_03728.ex3dQdew`, `Papers.arxiv_2206_03728.ex3d_qdeField_eq`,
  `Papers.arxiv_2206_03728.ex3d_qdeV_eq_diagonal`,
  `Papers.arxiv_2206_03728.ex3d_eigenmatrices`,
  `Papers.arxiv_2206_03728.ex3d_symmEigenmatrix_classification`,
  `Papers.arxiv_2206_03728.ex3d_step2_rejections`,
  `Papers.arxiv_2206_03728.ex3d_passesPropCond_p4_iff`,
  `Papers.arxiv_2206_03728.ex3d_step3_p4_rhs`,
  `Papers.arxiv_2206_03728.ex3d_passesColCond_p4_iff`,
  `Papers.arxiv_2206_03728.ex3d_isBTransformLinearizable`,
  `Papers.arxiv_2206_03728.ex3d_classification`,
  `Papers.arxiv_2206_03728.ex3d_lde_and_particularSol`,
  `Papers.arxiv_2206_03728.ex3d_nullCone_and_directions`,
  `Papers.arxiv_2206_03728.ex3d_nullCone_geometry`,
  `Papers.arxiv_2206_03728.ex3d_qdeSol_offCone_witness`,
  `Papers.arxiv_2206_03728.ex3d_qdeSolNull_onCone_witness`.

## Source correspondence

Corresponds to `quadratic.tex`:
Section 1 (`\eqref{eq:ex1}`, lines 95–107), Section 4 (`\eqref{eq:example}` and Fig. 1,
lines 271–418), and Section 5 (`\eqref{eq:example3d}` and Fig. 2, lines 420–533).
-/

public section

namespace Papers.arxiv_2206_03728

open Filter Matrix MeasureTheory Set Topology

private lemma exists_smul_of_pair_uniq {n : ℕ} {B P₀ : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {s : Fin n → ℝ} (e : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hmem : B ∈ Submodule.span ℝ
      { Q | ∃ j m : Fin n, s j + s m = lam ∧ Q = symmDyad (e j) (e m) })
    (j₀ m₀ : Fin n) (hP₀ : symmDyad (e j₀) (e m₀) = P₀) (hjm₀ : s j₀ + s m₀ = lam)
    (huniq : ∀ j' m' : Fin n, s j' + s m' = lam → (j' = j₀ ∧ m' = m₀) ∨ (j' = m₀ ∧ m' = j₀)) :
    ∃ c : ℝ, B = c • P₀ := by
  have hset : { Q : Matrix (Fin n) (Fin n) ℝ |
      ∃ j m : Fin n, s j + s m = lam ∧ Q = symmDyad (e j) (e m) } = {P₀} := by
    ext Q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨j₀, m₀, hjm₀, hP₀.symm⟩⟩
    rintro ⟨j', m', hj'm', rfl⟩
    rcases huniq j' m' hj'm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP₀
    · rw [symmDyad_comm]; exact hP₀
  rw [hset] at hmem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; exact ⟨c, hc.symm⟩

/-! ### 1. One-Dimensional Scalar QDE (`\eqref{eq:ex1}`) -/

section Example1D

/-- Scalar inversion ODE transformation: if `HasDerivAt x (a * x t ^ 2 + v * x t) t` and
`x t ≠ 0`, then `y(s) = (x s)⁻¹` satisfies `HasDerivAt y (-a - v * y t) t`. -/
theorem ex1d_hasDerivAt_inv {a v t : ℝ} {x : ℝ → ℝ}
    (hx : HasDerivAt x (a * x t ^ 2 + v * x t) t) (hx0 : x t ≠ 0) :
    HasDerivAt (fun s ↦ (x s)⁻¹) (-a - v * (x t)⁻¹) t := by
  refine (hx.inv hx0).congr_deriv ?_; field_simp; ring

/-- Matrix-form identification of the 1D QDE `x' = a * x ^ 2 + v * x` with `bTransform 1` and
`lam = 2 * v`. -/
theorem ex1d_isBTransformLinearizable (a v : ℝ) :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ a
    let u : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ v
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w : Fin 1 → ℝ := ![(-a : ℝ)]
    let M : Matrix (Fin 1) (Fin 1) ℝ := coeffMatrix u - (2 * v) • 1
    (∀ x : Fin 1 → ℝ, qdeField A u x 0 = a * x 0 ^ 2 + v * x 0) ∧
      (∀ x : Fin 1 → ℝ, (x ∈ nonNullQuadric B ↔ x 0 ≠ 0) ∧ bTransform B x 0 = (x 0)⁻¹) ∧
      isBTransformLinearizable A u B w (2 * v) ∧ M = -(v • 1) ∧
      (∀ y : Fin 1 → ℝ, ldeField M w y 0 = -a - v * y 0) := by
  intro A u B w M
  have hqde : ∀ x : Fin 1 → ℝ, qdeField A u x 0 = a * x 0 ^ 2 + v * x 0 := fun x ↦ by
    simp only [qdeField_apply, A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
    ring
  have hquad : ∀ x : Fin 1 → ℝ, quadForm B x = x 0 ^ 2 := fun x ↦ by
    simp only [quadForm_def, B, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]; ring
  have hbtr : ∀ x : Fin 1 → ℝ, (x ∈ nonNullQuadric B ↔ x 0 ≠ 0) ∧ bTransform B x 0 = (x 0)⁻¹ :=
    fun x ↦ ⟨by simp [mem_nonNullQuadric_iff, hquad], by
      simp only [bTransform_apply, hquad]; by_cases hx : x 0 = 0 <;> [simp [hx]; field_simp]⟩
  have hV : coeffMatrix u = v • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [coeffMatrix_apply, u]
  have hEig : isSymmEigenmatrix (coeffMatrix u) B (2 * v) := by
    rw [isSymmEigenmatrix_iff, isEigenmatrix_iff, hV]
    exact ⟨Matrix.isSymm_one, by ext i j; fin_cases i; fin_cases j; simp [B]; ring⟩
  have hProp : passesPropCond A B w := passesPropCond_iff.mpr fun i ↦ by
    ext ⟨j, hj⟩ ⟨k, hk⟩; exact False.elim (hj (Subsingleton.elim j i))
  have hCol : passesColCond A B w := passesColCond_iff.mpr fun i ↦ by
    fin_cases i; dsimp
    rw [show B = 1 from rfl, Matrix.one_mulVec, Matrix.one_mulVec, single_dotProduct, one_mul]
    ext j; fin_cases j; dsimp; simp [A, w, Matrix.mulVec, dotProduct]
  have hM : M = -(v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp only [M, hV, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; ring
  have hlde : ∀ y : Fin 1 → ℝ, ldeField M w y 0 = -a - v * y 0 := fun y ↦ by
    simp only [ldeField_apply, hM, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero]; ring
  exact ⟨hqde, hbtr, isBTransformLinearizable_iff.mpr ⟨hEig, hProp, hCol⟩, hM, hlde⟩

/-- Explicit closed-form 1D QDE solution `qdeSol` for `x₀ 0 ≠ 0`, with local ODE verification
and uniqueness on a symmetric interval around `0`. -/
theorem ex1d_qdeSol_closedForm (a v : ℝ) {x₀ : Fin 1 → ℝ} (hx₀ : x₀ 0 ≠ 0) :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ a
    let u : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ v
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w : Fin 1 → ℝ := ![(-a : ℝ)]
    let M : Matrix (Fin 1) (Fin 1) ℝ := coeffMatrix u - (2 * v) • 1
    x₀ ∈ nonNullQuadric B ∧
      (∀ t : ℝ, qdeSol B M w (2 * v) x₀ t 0 =
        if v = 0 then x₀ 0 / (1 - a * x₀ 0 * t)
        else (v * x₀ 0) / (v * Real.exp (-v * t) + a * x₀ 0 * (Real.exp (-v * t) - 1))) ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo (-ε) ε, qdeDenom B M w (2 * v) x₀ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun s ↦ qdeSol B M w (2 * v) x₀ s 0)
            (a * qdeSol B M w (2 * v) x₀ t 0 ^ 2 + v * qdeSol B M w (2 * v) x₀ t 0) t) ∧
        ∀ x : ℝ → Fin 1 → ℝ, x 0 = x₀ →
          (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A u (x t)) t) →
          Set.EqOn x (qdeSol B M w (2 * v) x₀) (Set.Ioo (-ε) ε) := by
  intro A u B w M
  obtain ⟨hqde, hbtr, hlin, hM, _⟩ := ex1d_isBTransformLinearizable a v
  have hx0_mem : x₀ ∈ nonNullQuadric B := (hbtr x₀).1.mpr hx₀
  have hAsymm : ∀ i : Fin 1, (A i).IsSymm := fun i ↦ by ext r c; rfl
  obtain ⟨hEig, _⟩ := (isBTransformLinearizable_iff_conditions hAsymm).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix u) B (2 * v)).mp hEig
  have hM_diag : M = Matrix.diagonal (fun _ : Fin 1 ↦ -v) := by
    rw [show M = -(v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) from hM]
    ext i j; fin_cases i; fin_cases j; simp
  have hclosed : ∀ t : ℝ, qdeSol B M w (2 * v) x₀ t 0 =
      if v = 0 then x₀ 0 / (1 - a * x₀ 0 * t)
      else (v * x₀ 0) / (v * Real.exp (-v * t) + a * x₀ 0 * (Real.exp (-v * t) - 1)) := fun t ↦ by
    have hsol := congrFun (qdeSol_eq_bTransform_ldeSol hSymm hMeig w hx0_mem t) 0
    have hbtr_eval : ∀ z : Fin 1 → ℝ, bTransform B z 0 = (z 0)⁻¹ := fun z ↦ (hbtr z).2
    rw [hsol, hbtr_eval, ldeSol_def, Pi.add_apply,
      show coeffMatrix u - (2 * v) • 1 = Matrix.diagonal (fun _ : Fin 1 ↦ -v) from hM_diag]
    have hsmul : t • Matrix.diagonal (fun _ : Fin 1 ↦ -v) =
        Matrix.diagonal (fun _ : Fin 1 ↦ t * (-v)) := by ext i j; fin_cases i; fin_cases j; simp
    have hexp : (NormedSpace.exp (t • Matrix.diagonal (fun _ : Fin 1 ↦ -v)) *ᵥ
        bTransform B x₀) 0 = Real.exp (-v * t) * (x₀ 0)⁻¹ := by
      rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ,
        hbtr_eval x₀]; ring_nf
    rw [hexp, particularSol_of_diagonal (fun _ : Fin 1 ↦ -v) w t 0]
    simp only [w, Matrix.cons_val_zero, neg_eq_zero]
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero, one_mul]
      rw [show (x₀ 0)⁻¹ + t * -a = (1 - a * x₀ 0 * t) / x₀ 0 by field_simp; ring, inv_div]
    · simp only [hv, ↓reduceIte]
      rw [show Real.exp (-v * t) * (x₀ 0)⁻¹ + ((Real.exp (-v * t) - 1) / -v) * -a =
          (v * Real.exp (-v * t) + a * x₀ 0 * (Real.exp (-v * t) - 1)) / (v * x₀ 0) by
        field_simp, inv_div]
  obtain ⟨ε, hε, hdenom⟩ := qdeDenom_ne_zero_near_zero B M w (2 * v) x₀
  refine ⟨hx0_mem, hclosed, ε, hε, hdenom, fun t ht ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · have hder := (hasDerivAt_pi.mp (hasDerivAt_qdeSol_of_isBTransformLinearizable hAsymm hlin rfl
      (hdenom t ht))) 0; rwa [hqde] at hder
  · exact eqOn_qdeSol_of_isBTransformLinearizable hAsymm hlin rfl
      ⟨neg_lt_zero.mpr hε, hε⟩ hdenom hx hx0

/-- Constant-term elimination by translation: for `a ≠ 0`, `a * α ^ 2 + v * α + c = 0` has a
real root `α` if and only if `0 ≤ v ^ 2 - 4 * a * c`. -/
theorem ex1d_shift_eliminates_const_iff {a v c : ℝ} (ha : a ≠ 0) :
    (∃ α : ℝ, a * α ^ 2 + v * α + c = 0) ↔ 0 ≤ v ^ 2 - 4 * a * c := by
  constructor
  · rintro ⟨α, hα⟩
    rw [show v ^ 2 - 4 * a * c = (2 * a * α + v) ^ 2 by linear_combination -4 * a * hα]
    exact sq_nonneg _
  · intro hdisc; refine ⟨(Real.sqrt (v ^ 2 - 4 * a * c) - v) / (2 * a), ?_⟩
    have hsq : Real.sqrt (v ^ 2 - 4 * a * c) ^ 2 = v ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
    field_simp; rw [show v ^ 2 - a * 4 * c = v ^ 2 - 4 * a * c by ring]; linear_combination hsq

/-- Shifting `x' = a * x ^ 2 + v * x + c` by a root `α` of `a * α ^ 2 + v * α + c = 0` yields
`u' = a * u ^ 2 + (2 * a * α + v) * u` for `u = x - α`. -/
theorem ex1d_shift_ode_of_root {a v c α t : ℝ} {x : ℝ → ℝ}
    (hroot : a * α ^ 2 + v * α + c = 0) (hx : HasDerivAt x (a * x t ^ 2 + v * x t + c) t) :
    HasDerivAt (fun s ↦ x s - α) (a * (x t - α) ^ 2 + (2 * a * α + v) * (x t - α)) t := by
  refine (hx.sub_const α).congr_deriv ?_; linear_combination hroot

/-- Negative sharpness witness: `x' = x ^ 2 + 1` admits no real shift eliminating `1`. -/
theorem ex1d_shift_negative_witness : ¬ ∃ α : ℝ, (1 : ℝ) * α ^ 2 + 0 * α + 1 = 0 := by
  rw [ex1d_shift_eliminates_const_iff (by norm_num)]; norm_num

end Example1D

/-! ### 2. Two-Dimensional System (`\eqref{eq:example}`) -/

section Example2D

/-- Quadratic coefficient matrices `A₁, A₂` for the two-dimensional example in Section 4. -/
def ex2dQdeA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun r c ↦ if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
  | 1 => Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)

@[simp, grind =] theorem ex2dQdeA_apply (k r c : Fin 2) :
    ex2dQdeA k r c =
      if k = 0 then (if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0))
      else (if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)) := by
  fin_cases k <;> rfl

/-- Linear-part row vectors `v₁, v₂` for the two-dimensional example in Section 4. -/
def ex2dQdev : Fin 2 → (Fin 2 → ℝ) | 0 => ![-1, 2] | 1 => ![1, 0]

@[simp, grind =] theorem ex2dQdev_apply (i j : Fin 2) :
    ex2dQdev i j = if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Linear coefficient matrix `V = coeffMatrix ex2dQdev` for Section 4. -/
def ex2dQdeV : Matrix (Fin 2) (Fin 2) ℝ := coeffMatrix ex2dQdev

@[simp, grind =] theorem ex2dQdeV_apply (i j : Fin 2) :
    ex2dQdeV i j = if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> simp [ex2dQdeV, coeffMatrix_apply, ex2dQdev]

/-- First right eigenvector `r₁ = (2, -2)` of `ex2dQdeVᵀ` with eigenvalue `s₁ = -2`. -/
def ex2dR1 : Fin 2 → ℝ := ![2, -2]

@[simp, grind =] theorem ex2dR1_apply (i : Fin 2) :
    ex2dR1 i = if i = 0 then 2 else -2 := by fin_cases i <;> rfl

/-- Second right eigenvector `r₂ = (1, 2)` of `ex2dQdeVᵀ` with eigenvalue `s₂ = 1`. -/
def ex2dR2 : Fin 2 → ℝ := ![1, 2]

@[simp, grind =] theorem ex2dR2_apply (i : Fin 2) :
    ex2dR2 i = if i = 0 then 1 else 2 := by fin_cases i <;> rfl

/-- Symmetric dyadic matrix `P₁₁ = r₁ ∘ r₁ᵀ` from Section 4 (`λ₁₁ = -4`). -/
noncomputable def ex2dP11 : Matrix (Fin 2) (Fin 2) ℝ := symmDyad ex2dR1 ex2dR1

@[simp, grind =] theorem ex2dP11_apply (i j : Fin 2) :
    ex2dP11 i j = if i = j then 4 else -4 := by
  rw [ex2dP11, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Symmetric dyadic matrix `P₂₂ = r₂ ∘ r₂ᵀ` from Section 4 (`λ₂₂ = 2`). -/
noncomputable def ex2dP22 : Matrix (Fin 2) (Fin 2) ℝ := symmDyad ex2dR2 ex2dR2

@[simp, grind =] theorem ex2dP22_apply (i j : Fin 2) :
    ex2dP22 i j = if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 2 else 4) := by
  rw [ex2dP22, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Symmetric dyadic matrix `P₁₂ = (r₁ ∘ r₂ᵀ + r₂ ∘ r₁ᵀ) / 2` from Section 4 (`λ₁₂ = -1`). -/
noncomputable def ex2dP12 : Matrix (Fin 2) (Fin 2) ℝ := symmDyad ex2dR1 ex2dR2

@[simp, grind =] theorem ex2dP12_apply (i j : Fin 2) :
    ex2dP12 i j = if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else -4) := by
  rw [ex2dP12, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Linearized matrix `M = ex2dQdeV - (-1) • 1` for Section 4. -/
def ex2dQdeM : Matrix (Fin 2) (Fin 2) ℝ := ex2dQdeV - (-1 : ℝ) • 1

@[simp, grind =] theorem ex2dQdeM_apply (i j : Fin 2) :
    ex2dQdeM i j = if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 1 else 1) := by
  fin_cases i <;> fin_cases j <;> simp [ex2dQdeM]

/-- Inhomogeneous LDE term `w = ![0, 1 / 2]` for Section 4. -/
noncomputable def ex2dQdew : Fin 2 → ℝ := ![0, 1 / 2]

@[simp, grind =] theorem ex2dQdew_apply (i : Fin 2) :
    ex2dQdew i = if i = 0 then 0 else 1 / 2 := by fin_cases i <;> rfl

/-- Symmetry of the Section 4 quadratic coefficient matrices `ex2dQdeA 0` and `ex2dQdeA 1`. -/
theorem ex2dQdeA_isSymm : ∀ i : Fin 2, (ex2dQdeA i).IsSymm := fun i ↦ by
  ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [ex2dQdeA]

/-- The QDE vector field `qdeField ex2dQdeA ex2dQdev x` reproduces `\eqref{eq:example}`
componentwise. -/
theorem ex2d_qdeField_eq (x : Fin 2 → ℝ) :
    qdeField ex2dQdeA ex2dQdev x 0 = -(x 0) ^ 2 + 4 * x 0 * x 1 - x 0 + 2 * x 1 ∧
      qdeField ex2dQdeA ex2dQdev x 1 = x 0 ^ 2 + 2 * (x 1) ^ 2 + x 0 := by
  constructor <;>
  · simp only [qdeField_apply, ex2dQdeA, ex2dQdev, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num; ring

/-- The vectors `ex2dR1` and `ex2dR2` are right eigenvectors of `ex2dQdeVᵀ` with eigenvalues `-2`
and `1`. -/
theorem ex2d_eigenvectors :
    ex2dQdeVᵀ *ᵥ ex2dR1 = (-2 : ℝ) • ex2dR1 ∧ ex2dQdeVᵀ *ᵥ ex2dR2 = (1 : ℝ) • ex2dR2 := by
  constructor <;> · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num

/-- All three dyadic matrices `ex2dP11`, `ex2dP22`, and `ex2dP12` are symmetric eigenmatrices of
`ex2dQdeV` with eigenvalues `-4`, `2`, and `-1`, respectively, and `ex2dP12 ≠ 0`. -/
theorem ex2d_eigenmatrices :
    isSymmEigenmatrix ex2dQdeV ex2dP11 (-4) ∧ isSymmEigenmatrix ex2dQdeV ex2dP22 2 ∧
      isSymmEigenmatrix ex2dQdeV ex2dP12 (-1) ∧ ex2dP12 ≠ 0 := by
  have hw := ex2d_symmEigenmatrix_witness
  have hVeq : ex2dQdeV = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 1 else 0) := by ext i j; simp
  have h1 := isSymmEigenmatrix_symmDyad ex2d_eigenvectors.1 ex2d_eigenvectors.1
  have h2 := isSymmEigenmatrix_symmDyad ex2d_eigenvectors.2 ex2d_eigenvectors.2
  rw [show (-2 : ℝ) + -2 = -4 by norm_num] at h1; rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
  exact ⟨h1, h2, by rw [hVeq]; exact hw.1, hw.2⟩

/-- Complete Step 1 classification of all nonzero symmetric eigenmatrices of `ex2dQdeV`: every
nonzero `(B, lam)` is a scalar multiple of `ex2dP11` (`-4`), `ex2dP22` (`2`), or `ex2dP12`
(`-1`). -/
theorem ex2d_symmEigenmatrix_classification {B : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hB : B ≠ 0) (hEig : isSymmEigenmatrix ex2dQdeV B lam) :
    (lam = -4 ∧ ∃ c : ℝ, B = c • ex2dP11) ∨ (lam = 2 ∧ ∃ c : ℝ, B = c • ex2dP22) ∨
      (lam = -1 ∧ ∃ c : ℝ, B = c • ex2dP12) := by
  let r : Fin 2 → (Fin 2 → ℝ) := ![ex2dR1, ex2dR2]
  have hli : LinearIndependent ℝ r := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [r] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range r) := fun x _ ↦ by
    have hx : ((2 * x 0 - x 1) / 6) • r 0 + ((2 * x 0 + 2 * x 1) / 6) • r 1 = x := by
      ext i; fin_cases i <;> simp [r] <;> ring
    rw [← hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Module.Basis.mk hli hspan
  let s : Fin 2 → ℝ := ![-2, 1]
  have hb : ∀ j : Fin 2, ex2dQdeVᵀ *ᵥ b j = s j • b j := fun j ↦ by
    fin_cases j <;> simp [b, r, s, ex2d_eigenvectors.1, ex2d_eigenvectors.2]
  have hmem := (isSymmEigenmatrix_iff_mem_span_symmDyad b hb).mp hEig
  obtain ⟨j, m, hjm⟩ := isSymmEigenmatrix_exists_pair_sum_of_ne_zero b hb hB hEig
  have hb0 : b 0 = ex2dR1 := by simp [b, r]
  have hb1 : b 1 = ex2dR2 := by simp [b, r]
  have hlam_cases : lam = -4 ∨ lam = 2 ∨ lam = -1 := by
    fin_cases j <;> fin_cases m <;> rw [← hjm] <;> simp [s] <;> norm_num
  rcases hlam_cases with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, exists_smul_of_pair_uniq b hmem 0 0 (by rw [hb0]; rfl)
      (by simp [s]; norm_num) fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> simp [s] at h <;> norm_num at h
        exact Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨rfl, exists_smul_of_pair_uniq b hmem 1 1 (by rw [hb1]; rfl)
      (by simp [s]; norm_num) fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> simp [s] at h <;> norm_num at h
        exact Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, exists_smul_of_pair_uniq b hmem 0 1 (by rw [hb0, hb1]; rfl)
      (by simp [s]; norm_num) fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> simp [s] at h <;> norm_num at h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩⟩)

private lemma ex2d_passesPropCond_iff (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    passesPropCond ex2dQdeA B w ↔ 0 = w 0 * B 1 1 ∧ 1 = w 1 * B 0 0 := by
  rw [passesPropCond_iff]; constructor
  · intro hw
    have h0 := congrFun₂ (hw 0) ⟨1, by decide⟩ ⟨1, by decide⟩
    have h1 := congrFun₂ (hw 1) ⟨0, by decide⟩ ⟨0, by decide⟩
    simp only [delRowCol_apply, ex2dQdeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i; ext ⟨j, hj⟩ ⟨k, hk⟩; fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact False.elim (hj rfl) | exact False.elim (hk rfl) |
      (simp only [delRowCol_apply, ex2dQdeA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul];
       first | exact h0 | exact h1)

private lemma delRowCol_fin2_eq_smul_one {M : Matrix (Fin 2) (Fin 2) ℝ} {i : Fin 2} {c : ℝ}
    (h : ∀ j : Fin 2, j ≠ i → M j j = c) : delRowCol M i = c • 1 := by
  ext ⟨j, hj⟩ ⟨k, hk⟩
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first | exact False.elim (hj rfl) | exact False.elim (hk rfl) |
    (simp only [delRowCol_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one];
     exact h _ hj)

/-- Step 2 deleted `1 × 1` submatrices from Table 1 of Section 4 (`\tilde{A}_i^i` and
`\tilde{B}^i` for `i = 0, 1` and `B ∈ {ex2dP11, ex2dP22, ex2dP12}`). -/
theorem ex2d_step2_delRowCol_table :
    delRowCol (ex2dQdeA 0) 0 = 0 ∧ delRowCol (ex2dQdeA 1) 1 = 1 ∧
      delRowCol ex2dP11 0 = (4 : ℝ) • 1 ∧ delRowCol ex2dP11 1 = (4 : ℝ) • 1 ∧
      delRowCol ex2dP22 0 = (4 : ℝ) • 1 ∧ delRowCol ex2dP22 1 = 1 ∧
      delRowCol ex2dP12 0 = (-4 : ℝ) • 1 ∧ delRowCol ex2dP12 1 = (2 : ℝ) • 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← zero_smul ℝ (1 : Matrix {r : Fin 2 // r ≠ 0} {r : Fin 2 // r ≠ 0} ℝ)]
    exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all [ex2dQdeA]
  · rw [← one_smul ℝ (1 : Matrix {r : Fin 2 // r ≠ 1} {r : Fin 2 // r ≠ 1} ℝ)]
    exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all [ex2dQdeA]
  · exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all
  · exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all
  · exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all
  · rw [← one_smul ℝ (1 : Matrix {r : Fin 2 // r ≠ 1} {r : Fin 2 // r ≠ 1} ℝ)]
    exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all
  · exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all
  · exact delRowCol_fin2_eq_smul_one fun j hj ↦ by fin_cases j <;> simp_all

/-- Step 2 proportionality characterization for `ex2dP11`: `w = ![0, 1 / 4]`. -/
theorem ex2d_passesPropCond_p11_iff (w : Fin 2 → ℝ) :
    passesPropCond ex2dQdeA ex2dP11 w ↔ w = ![0, 1 / 4] := by
  rw [ex2d_passesPropCond_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by
    simp only [ex2dP11_apply, ↓reduceIte] at h0 h1; ext k; fin_cases k <;> simp <;> linarith,
    by rintro rfl; simp⟩

/-- Step 2 proportionality characterization for `ex2dP22`: `w = ![0, 1]`. -/
theorem ex2d_passesPropCond_p22_iff (w : Fin 2 → ℝ) :
    passesPropCond ex2dQdeA ex2dP22 w ↔ w = ![0, 1] := by
  rw [ex2d_passesPropCond_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by
    simp only [ex2dP22_apply, one_ne_zero, ↓reduceIte] at h0 h1
    ext k; fin_cases k <;> simp <;> linarith, by rintro rfl; simp⟩

/-- Step 2 proportionality characterization for `ex2dP12`: `w = ![0, 1 / 2]`. -/
theorem ex2d_passesPropCond_p12_iff (w : Fin 2 → ℝ) :
    passesPropCond ex2dQdeA ex2dP12 w ↔ w = ![0, 1 / 2] := by
  rw [ex2d_passesPropCond_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by
    simp only [ex2dP12_apply, one_ne_zero, ↓reduceIte] at h0 h1
    ext k; fin_cases k <;> simp <;> linarith, by rintro rfl; simp⟩

/-- Step 3 column check table from Section 4: exact evaluation of `a_i^i` and the right-hand
sides for `ex2dP11`, `ex2dP22`, and `ex2dP12`, showing rejection of `ex2dP11` and `ex2dP22` and
acceptance of `(ex2dP12, ![0, 1 / 2], -1)`. -/
theorem ex2d_step3_rhs_table :
    ex2dQdeA 0 *ᵥ Pi.single 0 1 = ![-1, 2] ∧ ex2dQdeA 1 *ᵥ Pi.single 1 1 = ![0, 2] ∧
      ((0 : ℝ) • (ex2dP11 *ᵥ Pi.single 0 1) - ex2dP11 *ᵥ (![0, 1 / 4] : Fin 2 → ℝ) -
        ((Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP11 *ᵥ ![0, 1 / 4])) • Pi.single 0 1 = ![2, -1]) ∧
      ((1 / 4 : ℝ) • (ex2dP11 *ᵥ Pi.single 1 1) - ex2dP11 *ᵥ (![0, 1 / 4] : Fin 2 → ℝ) -
        ((Pi.single 1 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP11 *ᵥ ![0, 1 / 4])) • Pi.single 1 1 = ![0, -1]) ∧
      ¬ passesColCond ex2dQdeA ex2dP11 ![0, 1 / 4] ∧
      ¬ (∃ w : Fin 2 → ℝ, passesColCond ex2dQdeA ex2dP11 w) ∧
      ((0 : ℝ) • (ex2dP22 *ᵥ Pi.single 0 1) - ex2dP22 *ᵥ (![0, 1] : Fin 2 → ℝ) -
        ((Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP22 *ᵥ ![0, 1])) • Pi.single 0 1 = ![-4, -4]) ∧
      ((1 : ℝ) • (ex2dP22 *ᵥ Pi.single 1 1) - ex2dP22 *ᵥ (![0, 1] : Fin 2 → ℝ) -
        ((Pi.single 1 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP22 *ᵥ ![0, 1])) • Pi.single 1 1 = ![0, -4]) ∧
      ¬ passesColCond ex2dQdeA ex2dP22 ![0, 1] ∧
      ((0 : ℝ) • (ex2dP12 *ᵥ Pi.single 0 1) - ex2dP12 *ᵥ (![0, 1 / 2] : Fin 2 → ℝ) -
        ((Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP12 *ᵥ ![0, 1 / 2])) • Pi.single 0 1 = ![-1, 2]) ∧
      ((1 / 2 : ℝ) • (ex2dP12 *ᵥ Pi.single 1 1) - ex2dP12 *ᵥ (![0, 1 / 2] : Fin 2 → ℝ) -
        ((Pi.single 1 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP12 *ᵥ ![0, 1 / 2])) • Pi.single 1 1 = ![0, 2]) ∧
      isBTransformLinearizable ex2dQdeA ex2dQdev ex2dP12 ![0, 1 / 2] (-1) := by
  have ha0 : ex2dQdeA 0 *ᵥ Pi.single 0 1 = ![-1, 2] := by
    ext i; fin_cases i <;> simp [ex2dQdeA, Matrix.mulVec, dotProduct]
  have hp22_0 : (0 : ℝ) • (ex2dP22 *ᵥ Pi.single 0 1) - ex2dP22 *ᵥ (![0, 1] : Fin 2 → ℝ) -
      ((Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (ex2dP22 *ᵥ ![0, 1])) • Pi.single 0 1 = ![-4, -4] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num
  have hno11 : ¬ (∃ w : Fin 2 → ℝ, passesColCond ex2dQdeA ex2dP11 w) :=
    ex2d_passesPropCond_not_passesColCond.2
  have hno22 : ¬ passesColCond ex2dQdeA ex2dP22 ![0, 1] := fun h ↦ by
    have h0 := congrFun ((passesColCond_iff.mp h) 0) 0
    have ha0_0 := congrFun ha0 0; have hp22_0_0 := congrFun hp22_0 0
    simp only [Matrix.cons_val_zero] at ha0_0 hp22_0_0 h0; linarith
  refine ⟨ha0, ?_, ?_, ?_, fun h ↦ hno11 ⟨_, h⟩, hno11, hp22_0, ?_, hno22, ?_, ?_,
    ex2d_isBTransformLinearizable⟩
  · ext i; fin_cases i <;> simp [ex2dQdeA, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num

/-- Complete uniqueness classification for the Section 4 two-dimensional QDE: a nonzero matrix
`B` and `(w, lam)` satisfy `isBTransformLinearizable ex2dQdeA ex2dQdev B w lam` if and only if
`lam = -1` and `(B, w) = (c • ex2dP12, c⁻¹ • ![0, 1 / 2])` for some `c ≠ 0`. -/
theorem ex2d_classification {B : Matrix (Fin 2) (Fin 2) ℝ} {w : Fin 2 → ℝ} {lam : ℝ}
    (hB : B ≠ 0) :
    isBTransformLinearizable ex2dQdeA ex2dQdev B w lam ↔
      lam = -1 ∧ ∃ c : ℝ, c ≠ 0 ∧ B = c • ex2dP12 ∧ w = c⁻¹ • ![0, 1 / 2] := by
  constructor
  · intro hlin; obtain ⟨hEig, _, _⟩ := isBTransformLinearizable_iff.mp hlin
    have hunscale : ∀ {P : Matrix (Fin 2) (Fin 2) ℝ} {l c : ℝ},
        isBTransformLinearizable ex2dQdeA ex2dQdev (c • P) w l → c • P ≠ 0 →
        c ≠ 0 ∧ isBTransformLinearizable ex2dQdeA ex2dQdev P (c • w) l := fun {P l c} hl hne ↦ by
      have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul _ _)
      exact ⟨hc, by simpa [inv_inv] using (isBTransformLinearizable_smul_iff
        ex2dQdeA ex2dQdev P (c • w) l hc).mp (by simpa [smul_smul, inv_mul_cancel₀ hc] using hl)⟩
    rcases ex2d_symmEigenmatrix_classification hB hEig with
      ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    · obtain ⟨_, hlin'⟩ := hunscale hlin hB
      exact False.elim (ex2d_step3_rhs_table.2.2.2.2.2.1 ⟨c • w,
        (isBTransformLinearizable_iff.mp hlin').2.2⟩)
    · obtain ⟨_, hlin'⟩ := hunscale hlin hB
      obtain ⟨_, hprop, hcol⟩ := isBTransformLinearizable_iff.mp hlin'
      rw [(ex2d_passesPropCond_p22_iff (c • w)).mp hprop] at hcol
      exact False.elim (ex2d_step3_rhs_table.2.2.2.2.2.2.2.2.1 hcol)
    · obtain ⟨hc, hlin'⟩ := hunscale hlin hB
      have hcw := (ex2d_passesPropCond_p12_iff (c • w)).mp
        (isBTransformLinearizable_iff.mp hlin').2.1
      exact ⟨rfl, c, hc, rfl, by rw [← hcw, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  · rintro ⟨rfl, c, hc, rfl, rfl⟩
    exact (isBTransformLinearizable_smul_iff ex2dQdeA ex2dQdev ex2dP12 ![0, 1 / 2] (-1) hc).mpr
      ex2d_isBTransformLinearizable

/-- LDE identification and null-line factorization for Section 4. -/
theorem ex2d_lde_and_nullLines :
    (∀ y : Fin 2 → ℝ, ldeField ex2dQdeM ex2dQdew y 0 = 2 * y 1 ∧
      ldeField ex2dQdeM ex2dQdew y 1 = y 0 + y 1 + 1 / 2) ∧
      (∀ x : Fin 2 → ℝ, quadForm ex2dP12 x = (x ⬝ᵥ ex2dR1) * (x ⬝ᵥ ex2dR2)) ∧
      (∀ x : Fin 2 → ℝ, x ∉ nonNullQuadric ex2dP12 ↔ x ⬝ᵥ ex2dR1 = 0 ∨ x ⬝ᵥ ex2dR2 = 0) := by
  have hlde : ∀ y : Fin 2 → ℝ, ldeField ex2dQdeM ex2dQdew y 0 = 2 * y 1 ∧
      ldeField ex2dQdeM ex2dQdew y 1 = y 0 + y 1 + 1 / 2 := fun y ↦ by
    constructor <;>
    · simp only [ldeField_apply, ex2dQdeM_apply, ex2dQdew_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; norm_num
  have hquad : ∀ x : Fin 2 → ℝ, quadForm ex2dP12 x = (x ⬝ᵥ ex2dR1) * (x ⬝ᵥ ex2dR2) := fun x ↦ by
    simp [quadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  exact ⟨hlde, hquad, fun x ↦ by simp only [mem_nonNullQuadric_iff, not_not, hquad, mul_eq_zero]⟩

/-- Null-line invariance for Section 4's two-dimensional QDE on an order-connected `J`. -/
theorem ex2d_nullLines_invariant {x : ℝ → Fin 2 → ℝ} {J : Set ℝ} (hJc : J.OrdConnected)
    (hx : ∀ u ∈ J, HasDerivWithinAt x (qdeField ex2dQdeA ex2dQdev (x u)) J u)
    {s : ℝ} (hs : s ∈ J) (hnull : x s ⬝ᵥ ex2dR1 = 0 ∨ x s ⬝ᵥ ex2dR2 = 0) :
    ∀ t ∈ J, x t ⬝ᵥ ex2dR1 = 0 ∨ x t ⬝ᵥ ex2dR2 = 0 := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions ex2dQdeA_isSymm).mp
    ex2d_isBTransformLinearizable
  obtain ⟨hSymm, hVcond⟩ := isSymmEigenmatrix_iff.mp hEig; rw [isEigenmatrix_iff] at hVcond
  have hqs : quadForm ex2dP12 (x s) = 0 := by
    rw [ex2d_lde_and_nullLines.2.1]; exact mul_eq_zero.mpr hnull
  intro t ht; rw [← ex2d_lde_and_nullLines.2.2, mem_nonNullQuadric_iff, not_not]
  exact quadForm_eq_zero_of_qde_on_null hSymm hVcond hKer hJc hx hs hqs t ht

/-- Complete classification of the four fixed points of the Section 4 two-dimensional QDE
(`quadratic.tex:403–418`, green dots in Fig. 1): `![0, 0]`, `![-1, 0]`, `![-2 / 3, 1 / 3]`,
and `![-1 / 3, -1 / 3]`. -/
theorem ex2d_fixedPoints_iff (x : Fin 2 → ℝ) :
    qdeField ex2dQdeA ex2dQdev x = 0 ↔
      x = ![0, 0] ∨ x = ![-1, 0] ∨ x = ![-2 / 3, 1 / 3] ∨ x = ![-1 / 3, -1 / 3] := by
  constructor
  · intro hx
    have h0 : -(x 0) ^ 2 + 4 * x 0 * x 1 - x 0 + 2 * x 1 = 0 := by
      have h := congrFun hx 0
      rwa [(ex2d_qdeField_eq x).1] at h
    have h1 : x 0 ^ 2 + 2 * (x 1) ^ 2 + x 0 = 0 := by
      have h := congrFun hx 1
      rwa [(ex2d_qdeField_eq x).2] at h
    have hprod : (x 0 + 2 * x 1) * (x 0 + 2 * x 1 + 1) = 0 := by
      linear_combination h0 + 2 * h1
    rcases mul_eq_zero.mp hprod with hline | hline
    · have hx0 : x 0 = -2 * x 1 := by linarith
      rw [hx0] at h1
      have hx1_prod : x 1 * (3 * x 1 - 1) = 0 := by linear_combination (1 / 2 : ℝ) * h1
      rcases mul_eq_zero.mp hx1_prod with hx1 | hx1
      · exact Or.inl (by ext i; fin_cases i <;> simp <;> linarith)
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp <;> linarith)))
    · have hx0 : x 0 = -2 * x 1 - 1 := by linarith
      rw [hx0] at h1
      have hx1_prod : x 1 * (3 * x 1 + 1) = 0 := by linear_combination (1 / 2 : ℝ) * h1
      rcases mul_eq_zero.mp hx1_prod with hx1 | hx1
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp <;> linarith))
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp <;> linarith)))
  · rintro (rfl | rfl | rfl | rfl) <;>
    · ext i
      fin_cases i <;> dsimp
      · rw [(ex2d_qdeField_eq _).1]; norm_num
      · rw [(ex2d_qdeField_eq _).2]; norm_num

/-- Geometric incidence of the four Section 4 fixed points (`quadratic.tex:403–418`, Fig. 1):
`![0, 0]` lies at the intersection of both null lines `x ⬝ᵥ ex2dR1 = 0` and
`x ⬝ᵥ ex2dR2 = 0`; `![-1, 0]` lies in `nonNullQuadric ex2dP12` and is the `bTransform` image
of the LDE fixed point `![-(1 / 2), 0]`; `![-2 / 3, 1 / 3]` lies on `x ⬝ᵥ ex2dR2 = 0`; and
`![-1 / 3, -1 / 3]` lies on `x ⬝ᵥ ex2dR1 = 0`. -/
theorem ex2d_fixedPoints_geometry :
    ((![0, 0] : Fin 2 → ℝ) ⬝ᵥ ex2dR1 = 0 ∧ (![0, 0] : Fin 2 → ℝ) ⬝ᵥ ex2dR2 = 0) ∧
      ((![-1, 0] : Fin 2 → ℝ) ∈ nonNullQuadric ex2dP12 ∧
        ldeField ex2dQdeM ex2dQdew ![-(1 / 2), 0] = 0 ∧
        bTransform ex2dP12 ![-(1 / 2), 0] = ![-1, 0]) ∧
      (![-2 / 3, 1 / 3] : Fin 2 → ℝ) ⬝ᵥ ex2dR2 = 0 ∧
      (![-1 / 3, -1 / 3] : Fin 2 → ℝ) ⬝ᵥ ex2dR1 = 0 := by
  refine ⟨⟨by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two]⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mem_nonNullQuadric_iff, ex2d_lde_and_nullLines.2.1]
    simp [dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> dsimp
    · rw [(ex2d_lde_and_nullLines.1 _).1]; simp
    · rw [(ex2d_lde_and_nullLines.1 _).2]; simp
  · have hq : quadForm ex2dP12 ![-(1 / 2), 0] = 1 / 2 := by
      rw [ex2d_lde_and_nullLines.2.1]
      simp [dotProduct, Fin.sum_univ_two]
    ext i
    rw [bTransform_apply, hq]
    fin_cases i <;> simp
  · simp [dotProduct, Fin.sum_univ_two]; norm_num
  · simp [dotProduct, Fin.sum_univ_two]

/-- Off-null (`x₀ = ![1, 0]`) and on-null (`x₀ = ![2, 2]`) closed-form trajectory witnesses for
Section 4's two-dimensional QDE. -/
theorem ex2d_trajectories :
    ((![1, 0] : Fin 2 → ℝ) ∈ nonNullQuadric ex2dP12 ∧ quadForm ex2dP12 ![1, 0] = 2 ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo (-ε) ε, qdeDenom ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0] t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε,
          qdeSol ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0] t =
            bTransform ex2dP12 (ldeSol ex2dQdeM ex2dQdew (bTransform ex2dP12 ![1, 0]) t) ∧
          qdeSol ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0] t ∈ nonNullQuadric ex2dP12 ∧
          HasDerivAt (qdeSol ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0])
            (qdeField ex2dQdeA ex2dQdev (qdeSol ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0] t)) t) ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 0] →
          (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField ex2dQdeA ex2dQdev (x t)) t) →
          Set.EqOn x (qdeSol ex2dP12 ex2dQdeM ex2dQdew (-1) ![1, 0]) (Set.Ioo (-ε) ε)) ∧
    (quadForm ex2dP12 ![2, 2] = 0 ∧ ex2dP12 *ᵥ ![2, 2] ≠ 0 ∧
      (∀ t : ℝ, qdeDenomNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2] t =
        Real.exp t * (7 - 6 * Real.exp t)) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) (Real.log (7 / 6)),
        qdeDenomNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2] t ≠ 0 ∧
        qdeSolNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2] t =
          (2 * Real.exp t / (7 - 6 * Real.exp t)) • (![1, 1] : Fin 2 → ℝ) ∧
        HasDerivAt (qdeSolNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2])
          (qdeField ex2dQdeA ex2dQdev (qdeSolNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2] t)) t) ∧
      (∀ t : ℝ, quadForm ex2dP12 (qdeSolNull ex2dP12 ex2dQdeM ex2dQdew (-1) ![2, 2] t) = 0)) :=
  ⟨ex2d_qdeSol_offNull_witness, ex2d_qdeSolNull_onNull_witness⟩

end Example2D

/-! ### 3. Three-Dimensional System (`\eqref{eq:example3d}`) -/

section Example3D

/-- Quadratic coefficient matrices `A₁, A₂, A₃` for the three-dimensional example in Section 5. -/
noncomputable def ex3dQdeA : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -2 else 0)
    else if i = 1 then (if j = 0 then -2 else if j = 1 then 7 else 0) else 0
  | 1 => Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else if j = 1 then 1 / 2 else 1)
    else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then -2 else -7 / 2)
    else (if j = 0 then 1 else if j = 1 then -7 / 2 else 0)
  | 2 => Matrix.of fun i j ↦
    if i = 0 then 0 else if i = 1 then (if j = 0 then 0 else if j = 1 then -1 else -2)
    else (if j = 0 then 0 else if j = 1 then -2 else -7)

@[simp, grind =] theorem ex3dQdeA_apply (k i j : Fin 3) :
    ex3dQdeA k i j =
      if k = 0 then
        (if i = 0 then (if j = 0 then 1 else if j = 1 then -2 else 0)
        else if i = 1 then (if j = 0 then -2 else if j = 1 then 7 else 0)
        else 0)
      else if k = 1 then
        (if i = 0 then (if j = 0 then 0 else if j = 1 then 1 / 2 else 1)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then -2 else -7 / 2)
        else (if j = 0 then 1 else if j = 1 then -7 / 2 else 0))
      else
        (if i = 0 then 0
        else if i = 1 then (if j = 0 then 0 else if j = 1 then -1 else -2)
        else (if j = 0 then 0 else if j = 1 then -2 else -7)) := by
  fin_cases k <;> rfl

/-- Linear-part row vectors `v₁, v₂, v₃` for the three-dimensional example in Section 5. -/
def ex3dQdev : Fin 3 → (Fin 3 → ℝ) | 0 => ![5, 0, 0] | 1 => ![0, 2, 0] | 2 => ![0, 0, -1]

@[simp, grind =] theorem ex3dQdev_apply (i j : Fin 3) :
    ex3dQdev i j =
      if i = 0 then (if j = 0 then 5 else 0)
      else if i = 1 then (if j = 1 then 2 else 0)
      else (if j = 2 then -1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Linear coefficient matrix `V = coeffMatrix ex3dQdev` for Section 5. -/
def ex3dQdeV : Matrix (Fin 3) (Fin 3) ℝ := coeffMatrix ex3dQdev

@[simp, grind =] theorem ex3dQdeV_apply (i j : Fin 3) :
    ex3dQdeV i j = if i = j then (![5, 2, -1] : Fin 3 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex3dQdeV, coeffMatrix_apply, ex3dQdev]

/-- Basis eigenmatrix `P₁₁ = e₀ ∘ e₀ᵀ` for Section 5 (`λ₁₁ = 10`). -/
noncomputable def ex3dP11 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 0)

@[simp, grind =] theorem ex3dP11_apply (i j : Fin 3) :
    ex3dP11 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [ex3dP11, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Basis eigenmatrix `P₂₂ = e₁ ∘ e₁ᵀ` for Section 5 (`λ₂₂ = 4`). -/
noncomputable def ex3dP22 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 1) (Pi.basisFun ℝ (Fin 3) 1)

@[simp, grind =] theorem ex3dP22_apply (i j : Fin 3) :
    ex3dP22 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [ex3dP22, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Basis eigenmatrix `P₃₃ = e₂ ∘ e₂ᵀ` for Section 5 (`λ₃₃ = -2`). -/
noncomputable def ex3dP33 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 2) (Pi.basisFun ℝ (Fin 3) 2)

@[simp, grind =] theorem ex3dP33_apply (i j : Fin 3) :
    ex3dP33 i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  rw [ex3dP33, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Basis eigenmatrix `P₁₂ = (e₀ ∘ e₁ᵀ + e₁ ∘ e₀ᵀ) / 2` for Section 5 (`λ₁₂ = 7`). -/
noncomputable def ex3dP12 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 1)

@[simp, grind =] theorem ex3dP12_apply (i j : Fin 3) :
    ex3dP12 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0 := by
  rw [ex3dP12, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Basis eigenmatrix `P₁₃ = (e₀ ∘ e₂ᵀ + e₂ ∘ e₀ᵀ) / 2` for Section 5 (`λ₁₃ = 4`). -/
noncomputable def ex3dP13 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 0) (Pi.basisFun ℝ (Fin 3) 2)

@[simp, grind =] theorem ex3dP13_apply (i j : Fin 3) :
    ex3dP13 i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 2 else 0 := by
  rw [ex3dP13, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Basis eigenmatrix `P₂₃ = (e₁ ∘ e₂ᵀ + e₂ ∘ e₁ᵀ) / 2` for Section 5 (`λ₂₃ = 1`). -/
noncomputable def ex3dP23 : Matrix (Fin 3) (Fin 3) ℝ :=
  symmDyad (Pi.basisFun ℝ (Fin 3) 1) (Pi.basisFun ℝ (Fin 3) 2)

@[simp, grind =] theorem ex3dP23_apply (i j : Fin 3) :
    ex3dP23 i j = if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2 else 0 := by
  rw [ex3dP23, symmDyad_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Degenerate eigenmatrix family `P₄(b) = P₂₂ + b • P₁₃` for eigenvalue `λ = 4` in Section 5. -/
noncomputable def ex3dP4 (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ex3dP22 + b • ex3dP13

@[simp, grind =] theorem ex3dP4_apply (b : ℝ) (i j : Fin 3) :
    ex3dP4 b i j = ex3dP22 i j + b * ex3dP13 i j := by
  simp only [ex3dP4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Linearized matrix `M = ex3dQdeV - 4 • 1` for Section 5. -/
def ex3dQdeM : Matrix (Fin 3) (Fin 3) ℝ := ex3dQdeV - (4 : ℝ) • 1

@[simp, grind =] theorem ex3dQdeM_apply (i j : Fin 3) :
    ex3dQdeM i j = if i = j then (![1, -2, -5] : Fin 3 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex3dQdeM] <;> norm_num

/-- Inhomogeneous LDE term `w = ![7, 2, -1]` for Section 5. -/
def ex3dQdew : Fin 3 → ℝ := ![7, 2, -1]

@[simp, grind =] theorem ex3dQdew_apply (i : Fin 3) :
    ex3dQdew i = (![7, 2, -1] : Fin 3 → ℝ) i := by
  simp only [ex3dQdew]

/-- Symmetry of the Section 5 quadratic coefficient matrices `ex3dQdeA 0`, `ex3dQdeA 1`,
and `ex3dQdeA 2`. -/
theorem ex3dQdeA_isSymm : ∀ i : Fin 3, (ex3dQdeA i).IsSymm := fun i ↦ by
  ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [ex3dQdeA]

/-- The QDE vector field `qdeField ex3dQdeA ex3dQdev x` reproduces `\eqref{eq:example3d}`
componentwise. -/
theorem ex3d_qdeField_eq (x : Fin 3 → ℝ) :
    qdeField ex3dQdeA ex3dQdev x 0 = x 0 ^ 2 + 7 * x 1 ^ 2 - 4 * x 0 * x 1 + 5 * x 0 ∧
      qdeField ex3dQdeA ex3dQdev x 1 =
        -2 * x 1 ^ 2 + x 0 * x 1 + 2 * x 0 * x 2 - 7 * x 1 * x 2 + 2 * x 1 ∧
      qdeField ex3dQdeA ex3dQdev x 2 = -(x 1 ^ 2) - 7 * x 2 ^ 2 - 4 * x 1 * x 2 - x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [qdeField_apply, ex3dQdeA, ex3dQdev, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num; ring

/-- The linear matrix `ex3dQdeV` equals `Matrix.diagonal ![5, 2, -1]`. -/
theorem ex3d_qdeV_eq_diagonal : ex3dQdeV = Matrix.diagonal ![5, 2, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma ex3d_basis_eigen :
    ∀ j : Fin 3, ex3dQdeVᵀ *ᵥ Pi.basisFun ℝ (Fin 3) j =
      (![5, 2, -1] : Fin 3 → ℝ) j • Pi.basisFun ℝ (Fin 3) j := fun j ↦ by
  ext i; fin_cases j <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Verification of all six basis eigenmatrices (`10, 4, -2, 7, 4, 1`), the degenerate family
`ex3dP4 b` (`4`), and triviality at the non-eigenvalue `lam = 3` for `ex3dQdeV`. -/
theorem ex3d_eigenmatrices (b : ℝ) :
    isSymmEigenmatrix ex3dQdeV ex3dP11 10 ∧ isSymmEigenmatrix ex3dQdeV ex3dP22 4 ∧
      isSymmEigenmatrix ex3dQdeV ex3dP33 (-2) ∧ isSymmEigenmatrix ex3dQdeV ex3dP12 7 ∧
      isSymmEigenmatrix ex3dQdeV ex3dP13 4 ∧ isSymmEigenmatrix ex3dQdeV ex3dP23 1 ∧
      isSymmEigenmatrix ex3dQdeV (ex3dP4 b) 4 ∧
      ∀ B : Matrix (Fin 3) (Fin 3) ℝ, isSymmEigenmatrix ex3dQdeV B 3 → B = 0 := by
  have hp : ∀ j k : Fin 3, ∀ lam : ℝ, (![5, 2, -1] : Fin 3 → ℝ) j + ![5, 2, -1] k = lam →
      isSymmEigenmatrix ex3dQdeV
        (symmDyad (Pi.basisFun ℝ (Fin 3) j) (Pi.basisFun ℝ (Fin 3) k)) lam := fun j k lam h ↦ by
    simpa [h] using isSymmEigenmatrix_symmDyad (ex3d_basis_eigen j) (ex3d_basis_eigen k)
  have h4 : isSymmEigenmatrix ex3dQdeV (ex3dP4 b) 4 := by
    rw [ex3d_qdeV_eq_diagonal]
    exact (mem_symmEigenmatrixSubspace_iff).mp (ex3d_degenerate_mem_subspace b)
  exact ⟨hp 0 0 10 (by norm_num), hp 1 1 4 (by norm_num), hp 2 2 (-2) (by norm_num),
    hp 0 1 7 (by norm_num), hp 0 2 4 (by norm_num), hp 1 2 1 (by norm_num), h4,
    fun B hB ↦ by rw [ex3d_qdeV_eq_diagonal] at hB; exact ex3d_non_eigenvalue_trivial hB⟩

/-- Complete Step 1 classification of all nonzero symmetric eigenmatrices of `ex3dQdeV`. -/
theorem ex3d_symmEigenmatrix_classification {B : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hB : B ≠ 0) (hEig : isSymmEigenmatrix ex3dQdeV B lam) :
    (lam = 10 ∧ ∃ c : ℝ, B = c • ex3dP11) ∨ (lam = 7 ∧ ∃ c : ℝ, B = c • ex3dP12) ∨
      (lam = 4 ∧ ∃ c₁ c₂ : ℝ, B = c₁ • ex3dP22 + c₂ • ex3dP13) ∨
      (lam = 1 ∧ ∃ c : ℝ, B = c • ex3dP23) ∨ (lam = -2 ∧ ∃ c : ℝ, B = c • ex3dP33) := by
  let e := Pi.basisFun ℝ (Fin 3); let s : Fin 3 → ℝ := ![5, 2, -1]
  have hmem := (isSymmEigenmatrix_iff_mem_span_symmDyad e ex3d_basis_eigen).mp hEig
  obtain ⟨j, m, hjm⟩ := isSymmEigenmatrix_exists_pair_sum_of_ne_zero e ex3d_basis_eigen hB hEig
  have hlam_cases : lam = 10 ∨ lam = 7 ∨ lam = 4 ∨ lam = 1 ∨ lam = -2 := by
    fin_cases j <;> fin_cases m <;> rw [← hjm] <;> simp <;> norm_num
  rcases hlam_cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, exists_smul_of_pair_uniq e hmem 0 0 rfl (by norm_num) fun j' m' h ↦ by
      fin_cases j' <;> fin_cases m' <;> dsimp <;> norm_num at h; exact Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨rfl, exists_smul_of_pair_uniq e hmem 0 1 rfl (by norm_num)
      fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> norm_num at h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    have hset : { Q : Matrix (Fin 3) (Fin 3) ℝ |
        ∃ j m : Fin 3, s j + s m = 4 ∧ Q = symmDyad (e j) (e m) } =
        ({ex3dP22, ex3dP13} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
      ext Q; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j', m', hj'm', rfl⟩
        fin_cases j' <;> fin_cases m' <;> dsimp <;> simp [s] at hj'm' <;> norm_num at hj'm'
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr (symmDyad_comm _ _)
      · rintro (rfl | rfl) <;> [exact ⟨1, 1, by simp [s]; norm_num, rfl⟩;
          exact ⟨0, 2, by simp [s]; norm_num, rfl⟩]
    rw [show (![5, 2, -1] : Fin 3 → ℝ) = s from rfl, hset, Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨c₁, c₂, hc⟩; exact ⟨c₁, c₂, hc.symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, exists_smul_of_pair_uniq e hmem 1 2 rfl
      (by norm_num) fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> norm_num at h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, exists_smul_of_pair_uniq e hmem 2 2 rfl
      (by norm_num) fun j' m' h ↦ by
        fin_cases j' <;> fin_cases m' <;> dsimp <;> norm_num at h; exact Or.inl ⟨rfl, rfl⟩⟩)))

/-- Step 2 rejections across `ex3dP11`, `ex3dP33`, `ex3dP12`, `ex3dP23`, and `ex3dP13`. -/
theorem ex3d_step2_rejections :
    (¬ ∃ w : Fin 3 → ℝ, passesPropCond ex3dQdeA ex3dP11 w) ∧
      (¬ ∃ w : Fin 3 → ℝ, passesPropCond ex3dQdeA ex3dP33 w) ∧
      (¬ ∃ w : Fin 3 → ℝ, passesPropCond ex3dQdeA ex3dP12 w) ∧
      (¬ ∃ w : Fin 3 → ℝ, passesPropCond ex3dQdeA ex3dP23 w) ∧
      (¬ ∃ w : Fin 3 → ℝ, passesPropCond ex3dQdeA ex3dP13 w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨w, hw⟩
    have h11 := congrFun₂ ((passesPropCond_iff.mp hw) 0) ⟨1, by decide⟩ ⟨1, by decide⟩
    simp [delRowCol_apply, ex3dQdeA] at h11

/-- Step 2 proportionality characterization for `ex3dP4 b`: `b ≠ 0` and `w = ![7, 2 / b, -1]`. -/
theorem ex3d_passesPropCond_p4_iff (b : ℝ) (w : Fin 3 → ℝ) :
    passesPropCond ex3dQdeA (ex3dP4 b) w ↔ b ≠ 0 ∧ w = ![7, 2 / b, -1] := by
  rw [passesPropCond_iff]; constructor
  · intro hw
    have h0 := congrFun₂ (hw 0) ⟨1, by decide⟩ ⟨1, by decide⟩
    have h1 := congrFun₂ (hw 1) ⟨0, by decide⟩ ⟨2, by decide⟩
    have h2 := congrFun₂ (hw 2) ⟨1, by decide⟩ ⟨1, by decide⟩
    simp only [delRowCol_apply, ex3dQdeA, Matrix.of_apply, Matrix.smul_apply, ex3dP4_apply,
      ex3dP22_apply, ex3dP13_apply, smul_eq_mul] at h0 h1 h2; norm_num at h0 h1 h2
    have hb : b ≠ 0 := by rintro rfl; norm_num at h1
    have hw0 : w 0 = 7 := by linarith
    have hw1 : w 1 = 2 / b := eq_div_of_mul_eq hb (by linarith)
    have hw2 : w 2 = -1 := by linarith
    exact ⟨hb, by ext k; fin_cases k <;> simp [hw0, hw1, hw2]⟩
  · rintro ⟨hb, rfl⟩ i; have hinv : (2 / b) * (b * 2⁻¹) = 1 := by field_simp
    ext ⟨j, hj⟩ ⟨k, hk⟩; fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact False.elim (hj rfl) | exact False.elim (hk rfl) |
      simp [delRowCol_apply, ex3dQdeA, hinv]

/-- Step 3 column evaluation for `ex3dP4 b` with `b ≠ 0` and `w = ![7, 2 / b, -1]`. -/
theorem ex3d_step3_p4_rhs {b : ℝ} (hb : b ≠ 0) :
    let w : Fin 3 → ℝ := ![7, 2 / b, -1]
    ex3dQdeA 0 *ᵥ Pi.single 0 1 = ![1, -2, 0] ∧
      ex3dQdeA 1 *ᵥ Pi.single 1 1 = ![1 / 2, -2, -7 / 2] ∧
      ex3dQdeA 2 *ᵥ Pi.single 2 1 = ![0, -2, -7] ∧
      (w 0 • (ex3dP4 b *ᵥ Pi.single 0 1) - ex3dP4 b *ᵥ w -
        ((Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (ex3dP4 b *ᵥ w)) • Pi.single 0 1 =
          ![b, -(2 / b), 0]) ∧
      (w 1 • (ex3dP4 b *ᵥ Pi.single 1 1) - ex3dP4 b *ᵥ w -
        ((Pi.single 1 1 : Fin 3 → ℝ) ⬝ᵥ (ex3dP4 b *ᵥ w)) • Pi.single 1 1 =
          ![b / 2, -(2 / b), -(7 * b / 2)]) ∧
      (w 2 • (ex3dP4 b *ᵥ Pi.single 2 1) - ex3dP4 b *ᵥ w -
        ((Pi.single 2 1 : Fin 3 → ℝ) ⬝ᵥ (ex3dP4 b *ᵥ w)) • Pi.single 2 1 =
          ![0, -(2 / b), -(7 * b)]) := by
  intro w; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [ex3dQdeA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [ex3dQdeA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [ex3dQdeA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp
  · ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Step 3 equivalence for `ex3dP4 b`: when `b ≠ 0`, `passesColCond` holds iff `b = 1`. -/
theorem ex3d_passesColCond_p4_iff {b : ℝ} (hb : b ≠ 0) :
    passesColCond ex3dQdeA (ex3dP4 b) ![7, 2 / b, -1] ↔ b = 1 := by
  obtain ⟨ha0, ha1, ha2, hr0, hr1, hr2⟩ := ex3d_step3_p4_rhs hb
  rw [passesColCond_iff]; constructor
  · intro h; have h0 := congrFun ((h 0).trans hr0) 0; rw [ha0] at h0
    exact (by simpa using h0 : (1 : ℝ) = b).symm
  · rintro rfl i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2
    fin_cases i <;> dsimp
    · rw [ha0, hr0]; ext k; fin_cases k <;> norm_num
    · rw [ha1, hr1]; ext k; fin_cases k <;> norm_num
    · rw [ha2, hr2]; ext k; fin_cases k <;> norm_num

/-- Non-vacuity witness for Section 5: `(ex3dP4 1, ex3dQdew, 4)` satisfies
`isBTransformLinearizable ex3dQdeA ex3dQdev`. -/
theorem ex3d_isBTransformLinearizable :
    isBTransformLinearizable ex3dQdeA ex3dQdev (ex3dP4 1) ex3dQdew 4 := by
  refine isBTransformLinearizable_iff.mpr ⟨(ex3d_eigenmatrices 1).2.2.2.2.2.2.1, ?_, ?_⟩
  · exact (ex3d_passesPropCond_p4_iff 1 ex3dQdew).mpr ⟨one_ne_zero, by norm_num [ex3dQdew]⟩
  · simpa [ex3dQdew] using (ex3d_passesColCond_p4_iff one_ne_zero).mpr rfl

/-- Complete uniqueness classification for the Section 5 three-dimensional QDE: a nonzero matrix
`B` and `(w, lam)` satisfy `isBTransformLinearizable ex3dQdeA ex3dQdev B w lam` if and only if
`lam = 4` and `(B, w) = (c • ex3dP4 1, c⁻¹ • ![7, 2, -1])` for some `c ≠ 0`. -/
theorem ex3d_classification {B : Matrix (Fin 3) (Fin 3) ℝ} {w : Fin 3 → ℝ} {lam : ℝ}
    (hB : B ≠ 0) :
    isBTransformLinearizable ex3dQdeA ex3dQdev B w lam ↔
      lam = 4 ∧ ∃ c : ℝ, c ≠ 0 ∧ B = c • ex3dP4 1 ∧ w = c⁻¹ • ![7, 2, -1] := by
  constructor
  · intro hlin; obtain ⟨hEig, hprop_B, _⟩ := isBTransformLinearizable_iff.mp hlin
    have hbad : ∀ P : Matrix (Fin 3) (Fin 3) ℝ,
        (¬ ∃ w' : Fin 3 → ℝ, passesPropCond ex3dQdeA P w') →
        ∀ c : ℝ, B = c • P → False := fun P hno c hc ↦ by
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hB hc
      rw [hc] at hprop_B
      exact hno ⟨c • w, (passesPropCond_smul_iff ex3dQdeA P (c • w) hc0).mp
        (by simpa [smul_smul, inv_mul_cancel₀ hc0] using hprop_B)⟩
    rcases ex3d_symmEigenmatrix_classification hB hEig with
      ⟨rfl, c, hc⟩ | ⟨rfl, c, hc⟩ | ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, hc⟩ | ⟨rfl, c, hc⟩
    · exact False.elim (hbad ex3dP11 ex3d_step2_rejections.1 c hc)
    · exact False.elim (hbad ex3dP12 ex3d_step2_rejections.2.2.1 c hc)
    · by_cases hc₁ : c₁ = 0
      · exact False.elim (hbad ex3dP13 ex3d_step2_rejections.2.2.2.2 c₂ (by simp [hc₁]))
      · have hB_eq : c₁ • ex3dP22 + c₂ • ex3dP13 = c₁ • ex3dP4 (c₂ / c₁) := by
          rw [ex3dP4, smul_add, smul_smul, mul_div_cancel₀ _ hc₁]
        rw [hB_eq] at hlin
        have hlin' : isBTransformLinearizable ex3dQdeA ex3dQdev
            (ex3dP4 (c₂ / c₁)) (c₁ • w) 4 := by
          simpa [inv_inv] using (isBTransformLinearizable_smul_iff ex3dQdeA ex3dQdev
            (ex3dP4 (c₂ / c₁)) (c₁ • w) 4 hc₁).mp
            (by simpa [smul_smul, inv_mul_cancel₀ hc₁] using hlin)
        obtain ⟨_, hprop, hcol⟩ := isBTransformLinearizable_iff.mp hlin'
        obtain ⟨hb_ne, hcw⟩ := (ex3d_passesPropCond_p4_iff (c₂ / c₁) (c₁ • w)).mp hprop
        rw [hcw] at hcol
        have hb1 : c₂ / c₁ = 1 := (ex3d_passesColCond_p4_iff hb_ne).mp hcol
        have hcw1 : c₁ • w = ![7, 2, -1] := by simpa [hb1] using hcw
        exact ⟨rfl, c₁, hc₁, by rw [hB_eq, hb1],
          by rw [← hcw1, smul_smul, inv_mul_cancel₀ hc₁, one_smul]⟩
    · exact False.elim (hbad ex3dP23 ex3d_step2_rejections.2.2.2.1 c hc)
    · exact False.elim (hbad ex3dP33 ex3d_step2_rejections.2.1 c hc)
  · rintro ⟨rfl, c, hc, rfl, rfl⟩
    exact (isBTransformLinearizable_smul_iff ex3dQdeA ex3dQdev (ex3dP4 1) ex3dQdew 4 hc).mpr
      ex3d_isBTransformLinearizable

/-- Diagonal LDE and explicit `particularSol` formula for Section 5. -/
theorem ex3d_lde_and_particularSol :
    ex3dQdeM = Matrix.diagonal ![1, -2, -5] ∧
      (∀ y : Fin 3 → ℝ,
        ldeField ex3dQdeM ex3dQdew y = ![y 0 + 7, -2 * y 1 + 2, -5 * y 2 - 1]) ∧
      (∀ t : ℝ, particularSol ex3dQdeM ex3dQdew t =
        ![7 * (Real.exp t - 1), 1 - Real.exp (-2 * t), (Real.exp (-5 * t) - 1) / 5]) := by
  have hM : ex3dQdeM = Matrix.diagonal ![1, -2, -5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hlde : ∀ y : Fin 3 → ℝ,
      ldeField ex3dQdeM ex3dQdew y = ![y 0 + 7, -2 * y 1 + 2, -5 * y 2 - 1] := fun y ↦ by
    ext i; fin_cases i <;> simp [ldeField_apply, hM, Matrix.mulVec_diagonal, ex3dQdew]; ring
  have hpart : ∀ t : ℝ, particularSol ex3dQdeM ex3dQdew t =
      ![7 * (Real.exp t - 1), 1 - Real.exp (-2 * t), (Real.exp (-5 * t) - 1) / 5] := fun t ↦ by
    ext i; rw [hM, particularSol_of_diagonal (![1, -2, -5] : Fin 3 → ℝ) ex3dQdew t i]
    fin_cases i <;> norm_num <;> ring
  exact ⟨hM, hlde, hpart⟩

/-- Null-cone identity `quadForm (ex3dP4 1) x = x 0 * x 2 + x 1 ^ 2` and distinguished cone
directions `![1, 0, 0]` and `![0, 0, 1]` lying on the null cone outside `ker (ex3dP4 1)`. -/
theorem ex3d_nullCone_and_directions :
    (∀ x : Fin 3 → ℝ, quadForm (ex3dP4 1) x = x 0 * x 2 + x 1 ^ 2) ∧
      (∀ x : Fin 3 → ℝ, x ∉ nonNullQuadric (ex3dP4 1) ↔ x 0 * x 2 + x 1 ^ 2 = 0) ∧
      (ex3dP4 1 *ᵥ (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 ∧ quadForm (ex3dP4 1) ![1, 0, 0] = 0) ∧
      (ex3dP4 1 *ᵥ (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 ∧ quadForm (ex3dP4 1) ![0, 0, 1] = 0) := by
  have hq : ∀ x : Fin 3 → ℝ, quadForm (ex3dP4 1) x = x 0 * x 2 + x 1 ^ 2 := fun x ↦ by
    simp [quadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hd1 : ex3dP4 1 *ᵥ (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2; simp [Matrix.mulVec, dotProduct] at h2
  have hd3 : ex3dP4 1 *ᵥ (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0; simp [Matrix.mulVec, dotProduct] at h0'
  exact ⟨hq, fun x ↦ by simp only [mem_nonNullQuadric_iff, not_not, hq],
    ⟨hd1, by rw [hq]; norm_num⟩, ⟨hd3, by rw [hq]; norm_num⟩⟩

private lemma ex3d_exp_mulVec (y₀ : Fin 3 → ℝ) (t : ℝ) :
    NormedSpace.exp (t • ex3dQdeM) *ᵥ y₀ =
      ![Real.exp t * y₀ 0, Real.exp (-2 * t) * y₀ 1, Real.exp (-5 * t) * y₀ 2] := by
  have hsmul : t • ex3dQdeM = Matrix.diagonal (t • (![1, -2, -5] : Fin 3 → ℝ)) := by
    rw [ex3d_lde_and_particularSol.1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  ext i; rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp]
  simp only [← Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> dsimp <;> congr 2 <;> ring

/-- Geometric decomposition of the Section 5 null cone (`quadratic.tex:525–532`, Fig. 2):
`{x | quadForm (ex3dP4 1) x = 0}` is the union of the two cone nappes
`{x | x 0 * x 2 + x 1 ^ 2 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0}` and
`{x | x 0 * x 2 + x 1 ^ 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 2}` meeting solely at `{0}`, contains the full
lines along `![1, 0, 0]` and `![0, 0, 1]`, and admits the explicit on-cone trajectory
`qdeSolNull` along `![0, 0, 1]` on `Set.Ioi (Real.log (7 / 8))`. -/
theorem ex3d_nullCone_geometry :
    ({x : Fin 3 → ℝ | quadForm (ex3dP4 1) x = 0} =
      {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0} ∪
        {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 2}) ∧
      ({x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0} ∩
        {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 2} = {0}) ∧
      (∀ c : ℝ, quadForm (ex3dP4 1) (c • (![1, 0, 0] : Fin 3 → ℝ)) = 0 ∧
        quadForm (ex3dP4 1) (c • (![0, 0, 1] : Fin 3 → ℝ)) = 0) ∧
      (∀ t : ℝ, qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t =
        Real.exp (-5 * t) * (8 * Real.exp t - 7)) ∧
      (∀ t ∈ Set.Ioi (Real.log (7 / 8)),
        qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t ≠ 0 ∧
        qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t =
          (1 / (8 * Real.exp t - 7)) • (![0, 0, 1] : Fin 3 → ℝ) ∧
        HasDerivAt (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1])
          (qdeField ex3dQdeA ex3dQdev
            (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t)) t) := by
  have hunion : {x : Fin 3 → ℝ | quadForm (ex3dP4 1) x = 0} =
      {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0} ∪
        {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 2} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, ex3d_nullCone_and_directions.1]
    constructor
    · intro hx
      have hmul : x 0 * x 2 ≤ 0 := by linarith [sq_nonneg (x 1)]
      rcases mul_nonpos_iff.mp hmul with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hinter : {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0} ∩
      {x : Fin 3 → ℝ | x 0 * x 2 + x 1 ^ 2 = 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 2} = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, hx0_ge, hx2_le⟩, ⟨_, hx0_le, hx2_ge⟩⟩
      have hx0 : x 0 = 0 := le_antisymm hx0_le hx0_ge
      have hx2 : x 2 = 0 := le_antisymm hx2_le hx2_ge
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by rw [hx0, hx2, zero_mul, zero_add] at hx; exact hx)
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · rintro rfl
      norm_num
  have hlines : ∀ c : ℝ, quadForm (ex3dP4 1) (c • (![1, 0, 0] : Fin 3 → ℝ)) = 0 ∧
      quadForm (ex3dP4 1) (c • (![0, 0, 1] : Fin 3 → ℝ)) = 0 := fun c ↦
    ⟨by rw [quadForm_smul, ex3d_nullCone_and_directions.2.2.1.2, mul_zero],
     by rw [quadForm_smul, ex3d_nullCone_and_directions.2.2.2.2, mul_zero]⟩
  have hdenom_eq : ∀ t : ℝ,
      qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t =
        Real.exp (-5 * t) * (8 * Real.exp t - 7) := fun t ↦ by
    rw [qdeDenomNull_def, ex3d_exp_mulVec, ex3d_lde_and_particularSol.2.2 t]
    have hBexp : ex3dP4 1 *ᵥ ![Real.exp t * (![0, 0, 1] : Fin 3 → ℝ) 0,
        Real.exp (-2 * t) * (![0, 0, 1] : Fin 3 → ℝ) 1,
        Real.exp (-5 * t) * (![0, 0, 1] : Fin 3 → ℝ) 2] =
        ![Real.exp (-5 * t) / 2, 0, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; ring
    have hexp_m4 : Real.exp t * Real.exp (-5 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_m4' : Real.exp (-5 * t) * Real.exp t = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdot : (7 * (Real.exp t - 1)) * (Real.exp (-5 * t) / 2) +
        (1 - Real.exp (-2 * t)) * 0 + ((Real.exp (-5 * t) - 1) / 5) * 0 =
        (7 / 2 : ℝ) * (Real.exp (-4 * t) - Real.exp (-5 * t)) := by
      rw [show (7 * (Real.exp t - 1)) * (Real.exp (-5 * t) / 2) =
          (7 / 2 : ℝ) * (Real.exp t * Real.exp (-5 * t) - Real.exp (-5 * t)) by ring, hexp_m4]
      ring
    rw [hBexp]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hdot]
    linear_combination -8 * hexp_m4'
  refine ⟨hunion, hinter, hlines, hdenom_eq, fun t ht ↦ ?_⟩
  have h87_pos : 0 < 8 * Real.exp t - 7 := by
    have hlt : 7 / 8 < Real.exp t := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 7 / 8)] using
        Real.exp_lt_exp.mpr (ht : Real.log (7 / 8) < t)
    linarith
  have h87_ne : 8 * Real.exp t - 7 ≠ 0 := h87_pos.ne'
  have hdt : qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 ![0, 0, 1] t ≠ 0 := by
    rw [hdenom_eq t]
    exact mul_ne_zero (Real.exp_pos _).ne' h87_ne
  refine ⟨hdt, ?_, hasDerivAt_qdeSolNull_of_isBTransformLinearizable ex3dQdeA_isSymm
    ex3d_isBTransformLinearizable rfl ex3d_nullCone_and_directions.2.2.2.2 hdt⟩
  rw [qdeSolNull_def, hdenom_eq t, ex3d_exp_mulVec]
  have hexp_ne : Real.exp (-5 * t) ≠ 0 := (Real.exp_pos _).ne'
  ext i; fin_cases i
  · simp
  · simp
  · dsimp; simp only [mul_one]; field_simp

/-- Explicit off-cone closed-form trajectory witness for Section 5's three-dimensional QDE
starting at `x₀ = ![0, 1, 0]`. -/
theorem ex3d_qdeSol_offCone_witness :
    let x₀ : Fin 3 → ℝ := ![0, 1, 0]
    x₀ ∈ nonNullQuadric (ex3dP4 1) ∧ quadForm (ex3dP4 1) x₀ = 1 ∧
      (∀ t : ℝ, qdeNum (ex3dP4 1) ex3dQdeM ex3dQdew x₀ t =
        ![7 * (Real.exp t - 1), 1, (Real.exp (-5 * t) - 1) / 5]) ∧
      (∀ t : ℝ, qdeDenom (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
        (12 + 7 * Real.exp (-4 * t) - 7 * Real.exp t - 7 * Real.exp (-5 * t)) / 5) ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo (-ε) ε, qdeDenom (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε,
          qdeSol (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
            bTransform (ex3dP4 1) (ldeSol ex3dQdeM ex3dQdew (bTransform (ex3dP4 1) x₀) t) ∧
          qdeSol (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t ∈ nonNullQuadric (ex3dP4 1) ∧
          HasDerivAt (qdeSol (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀)
            (qdeField ex3dQdeA ex3dQdev (qdeSol (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t)) t) ∧
        ∀ x : ℝ → Fin 3 → ℝ, x 0 = x₀ →
          (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField ex3dQdeA ex3dQdev (x t)) t) →
          Set.EqOn x (qdeSol (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀) (Set.Ioo (-ε) ε) := by
  intro x₀
  have hq : quadForm (ex3dP4 1) x₀ = 1 := by rw [ex3d_nullCone_and_directions.1]; norm_num [x₀]
  have hx₀ : x₀ ∈ nonNullQuadric (ex3dP4 1) := by rw [mem_nonNullQuadric_iff, hq]; norm_num
  obtain ⟨hEig, _⟩ := (isBTransformLinearizable_iff_conditions ex3dQdeA_isSymm).mp
    ex3d_isBTransformLinearizable
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix ex3dQdev) (ex3dP4 1) 4).mp
    hEig
  change ex3dQdeMᵀ * ex3dP4 1 + ex3dP4 1 * ex3dQdeM = -((4 : ℝ) • ex3dP4 1) at hMeig
  have hnum : ∀ t : ℝ, qdeNum (ex3dP4 1) ex3dQdeM ex3dQdew x₀ t =
      ![7 * (Real.exp t - 1), 1, (Real.exp (-5 * t) - 1) / 5] := fun t ↦ by
    rw [qdeNum_def, ex3d_exp_mulVec, ex3d_lde_and_particularSol.2.2 t, hq, one_smul]
    ext i; fin_cases i <;> simp [x₀]
  have hdenom_eq : ∀ t : ℝ, qdeDenom (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
      (12 + 7 * Real.exp (-4 * t) - 7 * Real.exp t - 7 * Real.exp (-5 * t)) / 5 := fun t ↦ by
    have hqnum := quadForm_qdeNum hSymm hMeig ex3dQdew x₀ t
    rw [hq, one_mul] at hqnum; rw [← hqnum, hnum t, ex3d_nullCone_and_directions.1]
    have hexp_mul : Real.exp t * Real.exp (-5 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (7 / 5 : ℝ) * hexp_mul
  obtain ⟨ε, hε, hdenom⟩ := qdeDenom_ne_zero_near_zero (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀
  refine ⟨hx₀, hq, hnum, hdenom_eq, ε, hε, hdenom, fun t ht ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · have hdt := hdenom t ht
    refine ⟨qdeSol_eq_bTransform_ldeSol hSymm hMeig ex3dQdew hx₀ t, ?_,
      hasDerivAt_qdeSol_of_isBTransformLinearizable ex3dQdeA_isSymm
        ex3d_isBTransformLinearizable rfl hdt⟩
    rw [mem_nonNullQuadric_iff, quadForm_qdeSol hSymm hMeig hdt, hq]
    exact mul_ne_zero (inv_ne_zero hdt) one_ne_zero
  · exact eqOn_qdeSol_of_isBTransformLinearizable ex3dQdeA_isSymm
      ex3d_isBTransformLinearizable rfl ⟨neg_lt_zero.mpr hε, hε⟩ hdenom hx hx0

/-- Explicit on-cone closed-form trajectory witness for Section 5's three-dimensional QDE
starting at the distinguished null-cone direction `x₀ = ![1, 0, 0]` outside `ker (ex3dP4 1)`. -/
theorem ex3d_qdeSolNull_onCone_witness :
    let x₀ : Fin 3 → ℝ := ![1, 0, 0]
    quadForm (ex3dP4 1) x₀ = 0 ∧ ex3dP4 1 *ᵥ x₀ ≠ 0 ∧
      (∀ t : ℝ, qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
        Real.exp (-4 * t) * (6 - Real.exp (5 * t)) / 5) ∧
      (∀ t ∈ Set.Iio (Real.log 6 / 5),
        qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t ≠ 0 ∧
        qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
          (5 * Real.exp (5 * t) / (6 - Real.exp (5 * t))) • (![1, 0, 0] : Fin 3 → ℝ) ∧
        HasDerivAt (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀)
          (qdeField ex3dQdeA ex3dQdev (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t)) t) ∧
      (∀ t : ℝ, quadForm (ex3dP4 1) (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t) = 0) ∧
      ∀ x : ℝ → Fin 3 → ℝ, x 0 = x₀ →
        (∀ t ∈ Set.Ioo (-1 : ℝ) (Real.log 6 / 5),
          HasDerivAt x (qdeField ex3dQdeA ex3dQdev (x t)) t) →
        Set.EqOn x (qdeSolNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀)
          (Set.Ioo (-1 : ℝ) (Real.log 6 / 5)) := by
  intro x₀
  have hx₀ : quadForm (ex3dP4 1) x₀ = 0 := ex3d_nullCone_and_directions.2.2.1.2
  have hBx₀ : ex3dP4 1 *ᵥ x₀ ≠ 0 := ex3d_nullCone_and_directions.2.2.1.1
  have hdenom_eq : ∀ t : ℝ, qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t =
      Real.exp (-4 * t) * (6 - Real.exp (5 * t)) / 5 := fun t ↦ by
    rw [qdeDenomNull_def, ex3d_exp_mulVec, ex3d_lde_and_particularSol.2.2 t]
    have hBexp : ex3dP4 1 *ᵥ ![Real.exp t * x₀ 0, Real.exp (-2 * t) * x₀ 1,
        Real.exp (-5 * t) * x₀ 2] = ![0, 0, Real.exp t / 2] := by
      ext i; fin_cases i <;> simp [x₀, Matrix.mulVec, dotProduct]; ring
    have hexp_m4 : Real.exp t * Real.exp (-5 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_p : Real.exp (-4 * t) * Real.exp (5 * t) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have hdot : (7 * (Real.exp t - 1)) * 0 + (1 - Real.exp (-2 * t)) * 0 +
        ((Real.exp (-5 * t) - 1) / 5) * (Real.exp t / 2) =
        (Real.exp (-4 * t) - Real.exp t) / 10 := by
      rw [show ((Real.exp (-5 * t) - 1) / 5) * (Real.exp t / 2) =
          (Real.exp t * Real.exp (-5 * t) - Real.exp t) / 10 by ring, hexp_m4]; ring
    rw [hBexp]; simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hdot]; rw [← hexp_p]; ring
  obtain ⟨hEig, _⟩ := (isBTransformLinearizable_iff_conditions ex3dQdeA_isSymm).mp
    ex3d_isBTransformLinearizable
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix ex3dQdev) (ex3dP4 1) 4).mp
    hEig
  change ex3dQdeMᵀ * ex3dP4 1 + ex3dP4 1 * ex3dQdeM = -((4 : ℝ) • ex3dP4 1) at hMeig
  have h6lt : ∀ t ∈ Set.Iio (Real.log 6 / 5), Real.exp (5 * t) < 6 := fun t ht ↦ by
    have ht' : t < Real.log 6 / 5 := ht
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 6)] using
      Real.exp_lt_exp.mpr (show 5 * t < Real.log 6 by linarith)
  have hdt_of_lt : ∀ t ∈ Set.Iio (Real.log 6 / 5),
      qdeDenomNull (ex3dP4 1) ex3dQdeM ex3dQdew 4 x₀ t ≠ 0 := fun t ht ↦ by
    rw [hdenom_eq t]
    exact div_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (by linarith [h6lt t ht])) (by norm_num)
  refine ⟨hx₀, hBx₀, hdenom_eq, fun t ht ↦ ?_, fun t ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · have hdt := hdt_of_lt t ht
    refine ⟨hdt, ?_, hasDerivAt_qdeSolNull_of_isBTransformLinearizable ex3dQdeA_isSymm
      ex3d_isBTransformLinearizable rfl hx₀ hdt⟩
    rw [qdeSolNull_def, hdenom_eq t, ex3d_exp_mulVec]
    have h5t : Real.exp (5 * t) = Real.exp (4 * t) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h4t : Real.exp (-(4 * t)) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_ne : Real.exp (-4 * t) ≠ 0 := (Real.exp_pos _).ne'
    have h6ne : 6 - Real.exp (5 * t) ≠ 0 := by linarith [h6lt t ht]
    ext i; fin_cases i
    · dsimp [x₀]; simp only [mul_one]; rw [h5t]; field_simp; rw [h4t]
    · simp [x₀]
    · simp [x₀]
  · exact quadForm_qdeSolNull_eq_zero_of_quadForm_eq_zero hSymm hMeig ex3dQdew hx₀ t
  · exact eqOn_qdeSolNull_of_isBTransformLinearizable ex3dQdeA_isSymm
      ex3d_isBTransformLinearizable rfl hx₀
      ⟨by norm_num, by have hlog : 0 < Real.log 6 := Real.log_pos (by norm_num); linarith⟩
      (fun t ht ↦ hdt_of_lt t ht.2) hx hx0

end Example3D

end Papers.arxiv_2206_03728
