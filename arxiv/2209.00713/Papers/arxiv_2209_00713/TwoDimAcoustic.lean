module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2209_00713.ExtrapolatingSBP
public import Papers.arxiv_2209_00713.OneDimWave

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Acoustic Wave Equations with Kronecker SBP-SAT and Strong Operators

This module formalizes in Lean under standard Lean axioms 2D staggered SBP discretizations of the
velocity-pressure acoustic wave system via Kronecker products (`⊗ₖ`), comparing strong
free-surface imposition against weak SAT imposition on all four boundaries.

## Main declarations

* `Papers.arxiv_2209_00713.acousticNormP`, `Papers.arxiv_2209_00713.discreteAcousticEnergy2D`,
  `Papers.arxiv_2209_00713.hasDerivAt_discreteAcousticEnergy2D_wo_sat`: 2D Kronecker norms,
  operators, discrete energy, and unpenalized energy-rate identity.
* `Papers.arxiv_2209_00713.acousticStrongDiffPx`,
  `Papers.arxiv_2209_00713.discreteAcousticEnergy2D_conserved_strong`,
  `Papers.arxiv_2209_00713.strong_preserves_boundary_sigma_2D`: strong 2D conservation and
  four-edge boundary preservation.
* `Papers.arxiv_2209_00713.acousticWeakDiffPx`,
  `Papers.arxiv_2209_00713.discreteAcousticEnergy2D_conserved_weak_sat`,
  `Papers.arxiv_2209_00713.exists_smooth_trajectory_acousticWeakLiteral_energy_not_conserved`,
  `Papers.arxiv_2209_00713.acousticWaveOp2D_extrap_weak_left_impulse_ne_zero`: repaired 2D weak
  SAT conservation, swapped-penalty counterexample, and near-surface point-source contrast.

## Source correspondence & errata

* Section 3 and Supplementary Section S5 -> 2D operators,
  conservation, boundary-preservation, and impulse theorems.
* Errata (`arXiv:2209.00713`, `supp.tex` lines 415-440):
  the 2D weak SAT penalties write `[((A_x^M)⁻¹ E_x^{L/R}) ⊗ I_y^N][(P_x^{L/R})ᵀ ⊗ I_y^N]` (and in
  `y`), swapping `E^{L/R}` and `P^{L/R}` relative to 1D Eq. (2.8a). On `Fin 3 × Fin 3` with
  positive weights and constant-exact 1D SBP operators, the literal operators fail skew-adjointness
  and conservation, whereas placing `P^{L/R}` on the `M`-grid side restores `weakDiffN ⊗ₖ 1` /
  `1 ⊗ₖ weakDiffN` and exact conservation.
-/

@[expose] public section
open Matrix (diagonal replicateCol isSymm_diagonal zero_kronecker kronecker_zero mul_kronecker_mul
  add_kronecker kronecker_add kroneckerMap_transpose diagonal_kronecker_diagonal
  diagonal_mul_diagonal mulVec_diagonal zero_mulVec add_mulVec mulVec_mulVec mulVec_single_one)
open scoped Kronecker Matrix
namespace Papers.arxiv_2209_00713

/-! ### Part 1: Kronecker 2D Acoustic SBP Operators and Discrete Energy Balance -/

section KroneckerNormsX
variable {Mx Nx My Ny : ℕ} (AMx : Matrix (Fin Mx) (Fin Mx) ℝ) (ANx : Matrix (Fin Nx) (Fin Nx) ℝ)
  (AMy : Matrix (Fin My) (Fin My) ℝ) (ANy : Matrix (Fin Ny) (Fin Ny) ℝ)
  (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ)
/-- Two-dimensional pressure/stress norm matrix `A^P = A_x^N ⊗ₖ A_y^N`. -/
def acousticNormP : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := ANx ⊗ₖ ANy
theorem acousticNormP_def : acousticNormP ANx ANy = ANx ⊗ₖ ANy := rfl
/-- Two-dimensional horizontal-velocity norm matrix `A^{Vx} = A_x^M ⊗ₖ A_y^N`. -/
def acousticNormVx : Matrix (Fin Mx × Fin Ny) (Fin Mx × Fin Ny) ℝ := AMx ⊗ₖ ANy
theorem acousticNormVx_def : acousticNormVx AMx ANy = AMx ⊗ₖ ANy := rfl
/-- Two-dimensional vertical-velocity norm matrix `A^{Vy} = A_x^N ⊗ₖ A_y^M`. -/
def acousticNormVy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin My) ℝ := ANx ⊗ₖ AMy
theorem acousticNormVy_def : acousticNormVy ANx AMy = ANx ⊗ₖ AMy := rfl
/-- Unpenalized 2D `x`-derivative operator `D_x^P = D_x^N ⊗ₖ I_y^N`. -/
def acousticDiffPx (Ny : ℕ) : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ := DNx ⊗ₖ 1
theorem acousticDiffPx_def (Ny : ℕ) : acousticDiffPx DNx Ny = DNx ⊗ₖ 1 := rfl
/-- Unpenalized 2D `x`-divergence component `D_x^{Vx} = D_x^M ⊗ₖ I_y^N`. -/
def acousticDiffVxx (Ny : ℕ) : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ := DMx ⊗ₖ 1
theorem acousticDiffVxx_def (Ny : ℕ) : acousticDiffVxx DMx Ny = DMx ⊗ₖ 1 := rfl
end KroneckerNormsX
section KroneckerDiffY
variable (Nx : ℕ) {My Ny : ℕ} (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ)
/-- Unpenalized 2D `y`-derivative operator `D_y^P = I_x^N ⊗ₖ D_y^N`. -/
def acousticDiffPy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ := 1 ⊗ₖ DNy
theorem acousticDiffPy_def : acousticDiffPy Nx DNy = 1 ⊗ₖ DNy := rfl
/-- Unpenalized 2D `y`-divergence component `D_y^{Vy} = I_x^N ⊗ₖ D_y^M`. -/
def acousticDiffVyy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ := 1 ⊗ₖ DMy
theorem acousticDiffVyy_def : acousticDiffVyy Nx DMy = 1 ⊗ₖ DMy := rfl
end KroneckerDiffY
section EnergyAndStep
variable {Mx Nx My Ny : ℕ} (AMx : Matrix (Fin Mx) (Fin Mx) ℝ) (ANx : Matrix (Fin Nx) (Fin Nx) ℝ)
  (AMy : Matrix (Fin My) (Fin My) ℝ) (ANy : Matrix (Fin Ny) (Fin Ny) ℝ)
  (ρVx : Fin Mx × Fin Ny → ℝ) (ρVy : Fin Nx × Fin My → ℝ) (βP : Fin Nx × Fin Ny → ℝ)
/-- Discrete 2D acoustic energy summing kinetic (`Vx`, `Vy`) and potential (`sv`) terms. -/
noncomputable def discreteAcousticEnergy2D (Vx : Fin Mx × Fin Ny → ℝ)
    (Vy : Fin Nx × Fin My → ℝ) (sv : Fin Nx × Fin Ny → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Vx ⬝ᵥ ((acousticNormVx AMx ANy * diagonal ρVx) *ᵥ Vx)) +
    (1 / 2 : ℝ) * (Vy ⬝ᵥ ((acousticNormVy ANx AMy * diagonal ρVy) *ᵥ Vy)) +
    (1 / 2 : ℝ) * (sv ⬝ᵥ ((acousticNormP ANx ANy * diagonal βP) *ᵥ sv))
theorem discreteAcousticEnergy2D_def (Vx : Fin Mx × Fin Ny → ℝ) (Vy : Fin Nx × Fin My → ℝ)
    (sv : Fin Nx × Fin Ny → ℝ) : discreteAcousticEnergy2D AMx ANx AMy ANy ρVx ρVy βP Vx Vy sv =
      (1 / 2 : ℝ) * (Vx ⬝ᵥ ((acousticNormVx AMx ANy * diagonal ρVx) *ᵥ Vx)) +
        (1 / 2 : ℝ) * (Vy ⬝ᵥ ((acousticNormVy ANx AMy * diagonal ρVy) *ᵥ Vy)) +
        (1 / 2 : ℝ) * (sv ⬝ᵥ ((acousticNormP ANx ANy * diagonal βP) *ᵥ sv)) := rfl
@[simp, grind =] theorem discreteAcousticEnergy2D_zero :
    discreteAcousticEnergy2D AMx ANx AMy ANy ρVx ρVy βP 0 0 0 = 0 := by
  simp [discreteAcousticEnergy2D]
/-- Pointwise-in-time satisfaction of the source-free semi-discretized 2D acoustic wave system. -/
def IsAcousticSemiDiscreteStep2D (DPx : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ)
    (DVxx : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ)
    (DPy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ)
    (DVyy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ) (Vx : ℝ → Fin Mx × Fin Ny → ℝ)
    (Vy : ℝ → Fin Nx × Fin My → ℝ) (sv : ℝ → Fin Nx × Fin Ny → ℝ) (t : ℝ) : Prop :=
  ∃ (dVx : Fin Mx × Fin Ny → ℝ) (dVy : Fin Nx × Fin My → ℝ) (dsv : Fin Nx × Fin Ny → ℝ),
    (∀ p, HasDerivAt (fun τ ↦ Vx τ p) (dVx p) t) ∧ (∀ p, HasDerivAt (fun τ ↦ Vy τ p) (dVy p) t) ∧
    (∀ p, HasDerivAt (fun τ ↦ sv τ p) (dsv p) t) ∧
    (acousticNormVx AMx ANy * diagonal ρVx) *ᵥ dVx = (acousticNormVx AMx ANy * DPx) *ᵥ sv t ∧
    (acousticNormVy ANx AMy * diagonal ρVy) *ᵥ dVy = (acousticNormVy ANx AMy * DPy) *ᵥ sv t ∧
    (acousticNormP ANx ANy * diagonal βP) *ᵥ dsv =
      (acousticNormP ANx ANy * DVxx) *ᵥ Vx t + (acousticNormP ANx ANy * DVyy) *ᵥ Vy t
end EnergyAndStep
private lemma nonneg_quadForm_diag_kronecker {K L : Type*} [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] {a : K → ℝ} {b : L → ℝ} {w : K × L → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ l, 0 ≤ b l) (hw : ∀ p, 0 ≤ w p) (u : K × L → ℝ) :
    0 ≤ u ⬝ᵥ (((diagonal a ⊗ₖ diagonal b) * diagonal w) *ᵥ u) := by
  rw [diagonal_kronecker_diagonal, diagonal_mul_diagonal]
  refine Finset.sum_nonneg fun p _ ↦ ?_; simp only [mulVec_diagonal]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (ha p.1) (hb p.2)) (hw p)) (mul_self_nonneg (u p))]
/-- Nonnegativity of `discreteAcousticEnergy2D` for nonnegative diagonal weights and parameters. -/
theorem discreteAcousticEnergy2D_diagonal_nonneg {Mx Nx My Ny : ℕ} {aMx : Fin Mx → ℝ}
    {aNx : Fin Nx → ℝ} {aMy : Fin My → ℝ} {aNy : Fin Ny → ℝ} {ρVx : Fin Mx × Fin Ny → ℝ}
    {ρVy : Fin Nx × Fin My → ℝ} {βP : Fin Nx × Fin Ny → ℝ} (haMx : ∀ k, 0 ≤ aMx k)
    (haNx : ∀ i, 0 ≤ aNx i) (haMy : ∀ l, 0 ≤ aMy l) (haNy : ∀ j, 0 ≤ aNy j)
    (hρVx : ∀ p, 0 ≤ ρVx p) (hρVy : ∀ p, 0 ≤ ρVy p) (hβP : ∀ p, 0 ≤ βP p)
    (Vx : Fin Mx × Fin Ny → ℝ) (Vy : Fin Nx × Fin My → ℝ) (sv : Fin Nx × Fin Ny → ℝ) :
    0 ≤ discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy) (diagonal aNy)
      ρVx ρVy βP Vx Vy sv := by
  rw [discreteAcousticEnergy2D_def, acousticNormVx_def, acousticNormVy_def, acousticNormP_def]
  have := nonneg_quadForm_diag_kronecker haMx haNy hρVx Vx
  have := nonneg_quadForm_diag_kronecker haNx haMy hρVy Vy
  have := nonneg_quadForm_diag_kronecker haNx haNy hβP sv; positivity
private lemma dotProduct_mulVec_transpose_comm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
private lemma hasDerivAt_half_kronecker_diag_quadForm {K L : Type*} [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (a : K → ℝ) (b : L → ℝ) (w : K × L → ℝ)
    {u : ℝ → K × L → ℝ} {du : K × L → ℝ} {t : ℝ} (hu : ∀ p, HasDerivAt (fun τ ↦ u τ p) (du p) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (u τ ⬝ᵥ (((diagonal a ⊗ₖ diagonal b) * diagonal w) *ᵥ u τ)))
      (u t ⬝ᵥ (((diagonal a ⊗ₖ diagonal b) * diagonal w) *ᵥ du)) t := by
  simp only [diagonal_kronecker_diagonal, diagonal_mul_diagonal, dotProduct, mulVec_diagonal]
  exact ((HasDerivAt.fun_sum fun p _ ↦
    ((hu p).mul ((hu p).const_mul (a p.1 * b p.2 * w p))).congr_deriv
      (show du p * (a p.1 * b p.2 * w p * u t p) + u t p * (a p.1 * b p.2 * w p * du p) =
        2 * (u t p * (a p.1 * b p.2 * w p * du p)) by ring)).const_mul (1 / 2 : ℝ)).congr_deriv
    (by simp [Finset.mul_sum, ← mul_assoc])
private lemma eq_of_hasDerivAt_zero_2D {g : ℝ → ℝ} (hg : ∀ τ : ℝ, HasDerivAt g 0 τ)
    (t₁ t₂ : ℝ) : g t₁ = g t₂ :=
  is_const_of_deriv_eq_zero (fun τ ↦ (hg τ).differentiableAt) (fun τ ↦ (hg τ).deriv) t₁ t₂
/-- Horizontal 2D Kronecker SBP residual `A^P D_x^{Vx} + (A^{Vx} D_x^P)ᵀ = Q_x ⊗ₖ A_y^N`. -/
theorem acousticDiff_sbp_residual_x {Mx Nx Ny : ℕ} (AMx : Matrix (Fin Mx) (Fin Mx) ℝ)
    (ANx : Matrix (Fin Nx) (Fin Nx) ℝ) {ANy : Matrix (Fin Ny) (Fin Ny) ℝ} (hANy : ANy.IsSymm)
    (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ) :
    acousticNormP ANx ANy * acousticDiffVxx DMx Ny +
      (acousticNormVx AMx ANy * acousticDiffPx DNx Ny)ᵀ = sbpQ AMx ANx DNx DMx ⊗ₖ ANy := by
  rw [acousticNormP_def, acousticDiffVxx_def, acousticNormVx_def, acousticDiffPx_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ← kroneckerMap_transpose,
    hANy.eq, ← add_kronecker, ← sbpQ_def]
/-- Vertical 2D Kronecker SBP residual `A^P D_y^{Vy} + (A^{Vy} D_y^P)ᵀ = A_x^N ⊗ₖ Q_y`. -/
theorem acousticDiff_sbp_residual_y {Nx My Ny : ℕ} {ANx : Matrix (Fin Nx) (Fin Nx) ℝ}
    (hANx : ANx.IsSymm) (AMy : Matrix (Fin My) (Fin My) ℝ) (ANy : Matrix (Fin Ny) (Fin Ny) ℝ)
    (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ) :
    acousticNormP ANx ANy * acousticDiffVyy Nx DMy +
      (acousticNormVy ANx AMy * acousticDiffPy Nx DNy)ᵀ = ANx ⊗ₖ sbpQ AMy ANy DNy DMy := by
  rw [acousticNormP_def, acousticDiffVyy_def, acousticNormVy_def, acousticDiffPy_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ← kroneckerMap_transpose,
    hANx.eq, ← kronecker_add, ← sbpQ_def]
section DiagonalRate
variable {Mx Nx My Ny : ℕ} (aMx : Fin Mx → ℝ) (aNx : Fin Nx → ℝ) (aMy : Fin My → ℝ)
  (aNy : Fin Ny → ℝ) (ρVx : Fin Mx × Fin Ny → ℝ) (ρVy : Fin Nx × Fin My → ℝ)
  (βP : Fin Nx × Fin Ny → ℝ) {Vx : ℝ → Fin Mx × Fin Ny → ℝ} {Vy : ℝ → Fin Nx × Fin My → ℝ}
  {sv : ℝ → Fin Nx × Fin Ny → ℝ} {t : ℝ}
private lemma hasDerivAt_discreteAcousticEnergy2D_of_step
    (DPx : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ)
    (DVxx : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ)
    (DPy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ)
    (DVyy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ)
    (hstep : IsAcousticSemiDiscreteStep2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
      (diagonal aNy) ρVx ρVy βP DPx DVxx DPy DVyy Vx Vy sv t) :
    HasDerivAt (fun τ ↦ discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
        (diagonal aNy) ρVx ρVy βP (Vx τ) (Vy τ) (sv τ))
      (sv t ⬝ᵥ ((acousticNormP (diagonal aNx) (diagonal aNy) * DVxx +
          (acousticNormVx (diagonal aMx) (diagonal aNy) * DPx)ᵀ) *ᵥ Vx t) +
        sv t ⬝ᵥ ((acousticNormP (diagonal aNx) (diagonal aNy) * DVyy +
          (acousticNormVy (diagonal aNx) (diagonal aMy) * DPy)ᵀ) *ᵥ Vy t)) t := by
  obtain ⟨dVx, dVy, dsv, hVx, hVy, hsv, heqVx, heqVy, heqsv⟩ := hstep
  refine (((hasDerivAt_half_kronecker_diag_quadForm aMx aNy ρVx hVx).add
    (hasDerivAt_half_kronecker_diag_quadForm aNx aMy ρVy hVy)).add
    (hasDerivAt_half_kronecker_diag_quadForm aNx aNy βP hsv)).congr_deriv ?_
  change Vx t ⬝ᵥ ((acousticNormVx _ _ * diagonal ρVx) *ᵥ dVx) + Vy t ⬝ᵥ ((acousticNormVy _ _ *
    diagonal ρVy) *ᵥ dVy) + sv t ⬝ᵥ ((acousticNormP _ _ * diagonal βP) *ᵥ dsv) = _
  rw [heqVx, heqVy, heqsv, dotProduct_add, dotProduct_mulVec_transpose_comm (acousticNormVx _ _ *
    DPx), dotProduct_mulVec_transpose_comm (acousticNormVy _ _ * DPy), add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add]; ring
/-- Time derivative of `discreteAcousticEnergy2D` for the unpenalized semi-discretized 2D system. -/
theorem hasDerivAt_discreteAcousticEnergy2D_wo_sat (DNx : Matrix (Fin Mx) (Fin Nx) ℝ)
    (DMx : Matrix (Fin Nx) (Fin Mx) ℝ) (DNy : Matrix (Fin My) (Fin Ny) ℝ)
    (DMy : Matrix (Fin Ny) (Fin My) ℝ) (hstep : IsAcousticSemiDiscreteStep2D (diagonal aMx)
      (diagonal aNx) (diagonal aMy) (diagonal aNy) ρVx ρVy βP (acousticDiffPx DNx Ny)
      (acousticDiffVxx DMx Ny) (acousticDiffPy Nx DNy) (acousticDiffVyy Nx DMy) Vx Vy sv t) :
    HasDerivAt (fun τ ↦ discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
        (diagonal aNy) ρVx ρVy βP (Vx τ) (Vy τ) (sv τ))
      (sv t ⬝ᵥ (((sbpQ (diagonal aMx) (diagonal aNx) DNx DMx) ⊗ₖ diagonal aNy) *ᵥ Vx t) +
        sv t ⬝ᵥ ((diagonal aNx ⊗ₖ sbpQ (diagonal aMy) (diagonal aNy) DNy DMy) *ᵥ Vy t)) t := by
  have hd := hasDerivAt_discreteAcousticEnergy2D_of_step aMx aNx aMy aNy ρVx ρVy βP
    (acousticDiffPx DNx Ny) (acousticDiffVxx DMx Ny) (acousticDiffPy Nx DNy)
    (acousticDiffVyy Nx DMy) hstep
  rwa [acousticDiff_sbp_residual_x _ _ (isSymm_diagonal aNy) DNx DMx,
    acousticDiff_sbp_residual_y (isSymm_diagonal aNx) _ _ DNy DMy] at hd
end DiagonalRate

/-! ### Part 2: Strong 2D Free-Surface Imposition, Conservation, and Boundary Preservation -/

/-- Membership of `p : Fin Nx × Fin Ny` in the four boundary edges of the 2D `N`-grid. -/
def IsBoundaryNode2D {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) : Prop :=
  p.1.1 = 0 ∨ p.1.1 = Nx - 1 ∨ p.2.1 = 0 ∨ p.2.1 = Ny - 1
theorem isBoundaryNode2D_def {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) :
    IsBoundaryNode2D p ↔ p.1.1 = 0 ∨ p.1.1 = Nx - 1 ∨ p.2.1 = 0 ∨ p.2.1 = Ny - 1 := Iff.rfl
@[simp, grind =] theorem isBoundaryNode2D_mk_iff {Nx Ny : ℕ} (i : Fin Nx) (j : Fin Ny) :
    IsBoundaryNode2D (i, j) ↔ i.1 = 0 ∨ i.1 = Nx - 1 ∨ j.1 = 0 ∨ j.1 = Ny - 1 := Iff.rfl
section StrongOperatorsX
variable {Mx Nx : ℕ} (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ) (Ny : ℕ)
/-- Strong 2D `x`-derivative operator `zeroBoundaryCols DNx ⊗ₖ zeroBoundaryDiag Ny`. -/
def acousticStrongDiffPx : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  zeroBoundaryCols DNx ⊗ₖ zeroBoundaryDiag Ny
theorem acousticStrongDiffPx_def :
    acousticStrongDiffPx DNx Ny = zeroBoundaryCols DNx ⊗ₖ zeroBoundaryDiag Ny := rfl
/-- Strong 2D `x`-divergence component `zeroBoundaryRows DMx ⊗ₖ zeroBoundaryDiag Ny`. -/
def acousticStrongDiffVxx : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ :=
  zeroBoundaryRows DMx ⊗ₖ zeroBoundaryDiag Ny
theorem acousticStrongDiffVxx_def :
    acousticStrongDiffVxx DMx Ny = zeroBoundaryRows DMx ⊗ₖ zeroBoundaryDiag Ny := rfl
end StrongOperatorsX
section StrongOperatorsY
variable (Nx : ℕ) {My Ny : ℕ} (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ)
/-- Strong 2D `y`-derivative operator `zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryCols DNy`. -/
def acousticStrongDiffPy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ :=
  zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryCols DNy
theorem acousticStrongDiffPy_def :
    acousticStrongDiffPy Nx DNy = zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryCols DNy := rfl
/-- Strong 2D `y`-divergence component `zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryRows DMy`. -/
def acousticStrongDiffVyy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ :=
  zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryRows DMy
theorem acousticStrongDiffVyy_def :
    acousticStrongDiffVyy Nx DMy = zeroBoundaryDiag Nx ⊗ₖ zeroBoundaryRows DMy := rfl
end StrongOperatorsY
section StrongConservation
variable {Mx Nx My Ny : ℕ} (aMx : Fin Mx → ℝ) (aNx : Fin Nx → ℝ) (aMy : Fin My → ℝ)
  (aNy : Fin Ny → ℝ) (ρVx : Fin Mx × Fin Ny → ℝ) (ρVy : Fin Nx × Fin My → ℝ)
  (βP : Fin Nx × Fin Ny → ℝ) (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ)
  (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ)
/-- Directional 2D skew-adjointness in `x` for the strong free-surface acoustic operators. -/
theorem acousticStrong_skewAdjoint_x (hQx_int : ∀ i : Fin Nx, i.1 ≠ 0 → i.1 ≠ Nx - 1 →
      ∀ k : Fin Mx, sbpQ (diagonal aMx) (diagonal aNx) DNx DMx i k = 0) :
    acousticNormP (diagonal aNx) (diagonal aNy) * acousticStrongDiffVxx DMx Ny +
      (acousticNormVx (diagonal aMx) (diagonal aNy) * acousticStrongDiffPx DNx Ny)ᵀ = 0 := by
  have hsymY : (diagonal aNy * zeroBoundaryDiag Ny)ᵀ = diagonal aNy * zeroBoundaryDiag Ny := by
    rw [zeroBoundaryDiag_def, diagonal_mul_diagonal, Matrix.diagonal_transpose]
  rw [acousticNormP_def, acousticStrongDiffVxx_def, acousticNormVx_def, acousticStrongDiffPx_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← kroneckerMap_transpose, hsymY,
    ← add_kronecker, ← sbpQ_def, sbpQ_strong_eq_zero aMx aNx DNx DMx hQx_int, zero_kronecker]
/-- Directional 2D skew-adjointness in `y` for the strong free-surface acoustic operators. -/
theorem acousticStrong_skewAdjoint_y (hQy_int : ∀ j : Fin Ny, j.1 ≠ 0 → j.1 ≠ Ny - 1 →
      ∀ l : Fin My, sbpQ (diagonal aMy) (diagonal aNy) DNy DMy j l = 0) :
    acousticNormP (diagonal aNx) (diagonal aNy) * acousticStrongDiffVyy Nx DMy +
      (acousticNormVy (diagonal aNx) (diagonal aMy) * acousticStrongDiffPy Nx DNy)ᵀ = 0 := by
  have hsymX : (diagonal aNx * zeroBoundaryDiag Nx)ᵀ = diagonal aNx * zeroBoundaryDiag Nx := by
    rw [zeroBoundaryDiag_def, diagonal_mul_diagonal, Matrix.diagonal_transpose]
  rw [acousticNormP_def, acousticStrongDiffVyy_def, acousticNormVy_def, acousticStrongDiffPy_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← kroneckerMap_transpose, hsymX,
    ← kronecker_add, ← sbpQ_def, sbpQ_strong_eq_zero aMy aNy DNy DMy hQy_int, kronecker_zero]
variable (hQx_int : ∀ i : Fin Nx, i.1 ≠ 0 → i.1 ≠ Nx - 1 →
    ∀ k : Fin Mx, sbpQ (diagonal aMx) (diagonal aNx) DNx DMx i k = 0)
  (hQy_int : ∀ j : Fin Ny, j.1 ≠ 0 → j.1 ≠ Ny - 1 →
    ∀ l : Fin My, sbpQ (diagonal aMy) (diagonal aNy) DNy DMy j l = 0)
  {Vx : ℝ → Fin Mx × Fin Ny → ℝ} {Vy : ℝ → Fin Nx × Fin My → ℝ} {sv : ℝ → Fin Nx × Fin Ny → ℝ}
include hQx_int hQy_int
/-- Zero time derivative of `discreteAcousticEnergy2D` for the strong 2D semi-discretized system. -/
theorem hasDerivAt_discreteAcousticEnergy2D_strong {t : ℝ}
    (hstep : IsAcousticSemiDiscreteStep2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
      (diagonal aNy) ρVx ρVy βP (acousticStrongDiffPx DNx Ny) (acousticStrongDiffVxx DMx Ny)
      (acousticStrongDiffPy Nx DNy) (acousticStrongDiffVyy Nx DMy) Vx Vy sv t) :
    HasDerivAt (fun τ ↦ discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
        (diagonal aNy) ρVx ρVy βP (Vx τ) (Vy τ) (sv τ)) 0 t := by
  simpa only [acousticStrong_skewAdjoint_x aMx aNx aNy DNx DMx hQx_int,
    acousticStrong_skewAdjoint_y aNx aMy aNy DNy DMy hQy_int, zero_mulVec, dotProduct_zero,
    add_zero] using hasDerivAt_discreteAcousticEnergy2D_of_step aMx aNx aMy aNy ρVx ρVy βP
      (acousticStrongDiffPx DNx Ny) (acousticStrongDiffVxx DMx Ny) (acousticStrongDiffPy Nx DNy)
      (acousticStrongDiffVyy Nx DMy) hstep
/-- Exact conservation of `discreteAcousticEnergy2D` across all `t₁, t₂ : ℝ` for strong 2D SBP. -/
theorem discreteAcousticEnergy2D_conserved_strong
    (hsol : ∀ τ, IsAcousticSemiDiscreteStep2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
      (diagonal aNy) ρVx ρVy βP (acousticStrongDiffPx DNx Ny) (acousticStrongDiffVxx DMx Ny)
      (acousticStrongDiffPy Nx DNy) (acousticStrongDiffVyy Nx DMy) Vx Vy sv τ) (t₁ t₂ : ℝ) :
    discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy) (diagonal aNy) ρVx ρVy
        βP (Vx t₁) (Vy t₁) (sv t₁) =
      discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy) (diagonal aNy) ρVx ρVy
        βP (Vx t₂) (Vy t₂) (sv t₂) :=
  eq_of_hasDerivAt_zero_2D (fun τ ↦ hasDerivAt_discreteAcousticEnergy2D_strong
    aMx aNx aMy aNy ρVx ρVy βP DNx DMx DNy DMy hQx_int hQy_int (hsol τ)) t₁ t₂
end StrongConservation
private lemma strong_component_conserved_zero {K L : Type*} [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] {a : K → ℝ} {b : L → ℝ} {w : K × L → ℝ}
    {u du src rhs : ℝ → K × L → ℝ} {p : K × L} (ha : a p.1 ≠ 0) (hb : b p.2 ≠ 0) (hw : w p ≠ 0)
    (hsrc : ∀ τ, src τ p = 0) (hrhs : ∀ τ, rhs τ p = 0)
    (hu : ∀ τ, HasDerivAt (fun s ↦ u s p) (du τ p) τ)
    (heq : ∀ τ, ((diagonal a ⊗ₖ diagonal b) * diagonal w) *ᵥ du τ =
      rhs τ + (diagonal a ⊗ₖ diagonal b) *ᵥ src τ) (hinit : u 0 p = 0) (t : ℝ) : u t p = 0 := by
  have hderiv0 : ∀ τ, HasDerivAt (fun s ↦ u s p) 0 τ := fun τ ↦ by
    have hrow := congr_fun (heq τ) p
    rw [diagonal_kronecker_diagonal, diagonal_mul_diagonal, mulVec_diagonal, Pi.add_apply,
      mulVec_diagonal, hrhs τ, zero_add, hsrc τ, mul_zero] at hrow
    exact ((mul_eq_zero.mp hrow).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hw)) ▸ hu τ
  exact (eq_of_hasDerivAt_zero_2D hderiv0 t 0).trans hinit
private lemma zeroBoundaryDiag_eq_zero_of_or {N : ℕ} {i j : Fin N} (h : i.1 = 0 ∨ i.1 = N - 1) :
    zeroBoundaryDiag N i j = 0 := by rcases h with h | h <;> simp [zeroBoundaryDiag_apply, h]
private lemma acousticStrongDiffVxx_row_zero_of_boundary {Nx Mx Ny : ℕ}
    (DMx : Matrix (Fin Nx) (Fin Mx) ℝ) {p : Fin Nx × Fin Ny} (hp : IsBoundaryNode2D p)
    (q : Fin Mx × Fin Ny) : acousticStrongDiffVxx DMx Ny p q = 0 := by
  rw [acousticStrongDiffVxx_def, Matrix.kroneckerMap_apply]
  rcases hp with h | h | h | h <;> simp [zeroBoundaryRows_apply, zeroBoundaryDiag_apply, h]
private lemma acousticStrongDiffVyy_row_zero_of_boundary {Nx Ny My : ℕ}
    (DMy : Matrix (Fin Ny) (Fin My) ℝ) {p : Fin Nx × Fin Ny} (hp : IsBoundaryNode2D p)
    (q : Fin Nx × Fin My) : acousticStrongDiffVyy Nx DMy p q = 0 := by
  rw [acousticStrongDiffVyy_def, Matrix.kroneckerMap_apply]
  rcases hp with h | h | h | h <;> simp [zeroBoundaryRows_apply, zeroBoundaryDiag_apply, h]
section StrongBoundaryPreservation
variable {Mx Nx My Ny : ℕ} {aMx : Fin Mx → ℝ} {aNx : Fin Nx → ℝ} {aMy : Fin My → ℝ}
  {aNy : Fin Ny → ℝ} {ρVx : Fin Mx × Fin Ny → ℝ} {ρVy : Fin Nx × Fin My → ℝ}
  {βP : Fin Nx × Fin Ny → ℝ} {Vx : ℝ → Fin Mx × Fin Ny → ℝ} {Vy : ℝ → Fin Nx × Fin My → ℝ}
  {sv : ℝ → Fin Nx × Fin Ny → ℝ}
/-- Exact 4-edge boundary stress/pressure preservation under strong 2D imposition. -/
theorem strong_preserves_boundary_sigma_2D (DMx : Matrix (Fin Nx) (Fin Mx) ℝ)
    (DMy : Matrix (Fin Ny) (Fin My) ℝ) {sσ dsv : ℝ → Fin Nx × Fin Ny → ℝ} {p : Fin Nx × Fin Ny}
    (hp : IsBoundaryNode2D p) (haNx : aNx p.1 ≠ 0) (haNy : aNy p.2 ≠ 0) (hβP : βP p ≠ 0)
    (hsσ : ∀ τ, sσ τ p = 0) (hsv : ∀ τ, HasDerivAt (fun s ↦ sv s p) (dsv τ p) τ)
    (heqsv : ∀ τ, (acousticNormP (diagonal aNx) (diagonal aNy) * diagonal βP) *ᵥ dsv τ =
      (acousticNormP (diagonal aNx) (diagonal aNy) * acousticStrongDiffVxx DMx Ny) *ᵥ Vx τ +
        (acousticNormP (diagonal aNx) (diagonal aNy) * acousticStrongDiffVyy Nx DMy) *ᵥ Vy τ +
        acousticNormP (diagonal aNx) (diagonal aNy) *ᵥ sσ τ)
    (hinit : sv 0 p = 0) (t : ℝ) : sv t p = 0 := by
  refine strong_component_conserved_zero haNx haNy hβP hsσ (fun τ ↦ ?_) hsv heqsv hinit t
  simp only [Pi.add_apply, acousticNormP_def, diagonal_kronecker_diagonal, Matrix.mulVec,
    dotProduct, Matrix.diagonal_mul, acousticStrongDiffVxx_row_zero_of_boundary DMx hp, mul_zero,
    acousticStrongDiffVyy_row_zero_of_boundary DMy hp, zero_mul, Finset.sum_const_zero, add_zero]
/-- Surface tangential-velocity preservation in `x` (`j.1 = 0 ∨ j.1 = Ny - 1`). -/
theorem strong_preserves_surface_vx_2D (DNx : Matrix (Fin Mx) (Fin Nx) ℝ)
    {sVx dVx : ℝ → Fin Mx × Fin Ny → ℝ} {k : Fin Mx} {j : Fin Ny} (hj : j.1 = 0 ∨ j.1 = Ny - 1)
    (haMx : aMx k ≠ 0) (haNy : aNy j ≠ 0) (hρVx : ρVx (k, j) ≠ 0) (hsVx : ∀ τ, sVx τ (k, j) = 0)
    (hVx : ∀ τ, HasDerivAt (fun s ↦ Vx s (k, j)) (dVx τ (k, j)) τ)
    (heqVx : ∀ τ, (acousticNormVx (diagonal aMx) (diagonal aNy) * diagonal ρVx) *ᵥ dVx τ =
      (acousticNormVx (diagonal aMx) (diagonal aNy) * acousticStrongDiffPx DNx Ny) *ᵥ sv τ +
        acousticNormVx (diagonal aMx) (diagonal aNy) *ᵥ sVx τ)
    (hinit : Vx 0 (k, j) = 0) (t : ℝ) : Vx t (k, j) = 0 := by
  refine strong_component_conserved_zero haMx haNy hρVx hsVx (fun τ ↦ ?_) hVx heqVx hinit t
  simp only [acousticNormVx_def, acousticStrongDiffPx_def, diagonal_kronecker_diagonal,
    Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.kroneckerMap_apply,
    zeroBoundaryDiag_eq_zero_of_or hj, mul_zero, zero_mul, Finset.sum_const_zero]
/-- Surface tangential-velocity preservation in `y` (`i.1 = 0 ∨ i.1 = Nx - 1`). -/
theorem strong_preserves_surface_vy_2D (DNy : Matrix (Fin My) (Fin Ny) ℝ)
    {sVy dVy : ℝ → Fin Nx × Fin My → ℝ} {i : Fin Nx} {l : Fin My} (hi : i.1 = 0 ∨ i.1 = Nx - 1)
    (haNx : aNx i ≠ 0) (haMy : aMy l ≠ 0) (hρVy : ρVy (i, l) ≠ 0) (hsVy : ∀ τ, sVy τ (i, l) = 0)
    (hVy : ∀ τ, HasDerivAt (fun s ↦ Vy s (i, l)) (dVy τ (i, l)) τ)
    (heqVy : ∀ τ, (acousticNormVy (diagonal aNx) (diagonal aMy) * diagonal ρVy) *ᵥ dVy τ =
      (acousticNormVy (diagonal aNx) (diagonal aMy) * acousticStrongDiffPy Nx DNy) *ᵥ sv τ +
        acousticNormVy (diagonal aNx) (diagonal aMy) *ᵥ sVy τ)
    (hinit : Vy 0 (i, l) = 0) (t : ℝ) : Vy t (i, l) = 0 := by
  refine strong_component_conserved_zero haNx haMy hρVy hsVy (fun τ ↦ ?_) hVy heqVy hinit t
  simp only [acousticNormVy_def, acousticStrongDiffPy_def, diagonal_kronecker_diagonal,
    Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.kroneckerMap_apply,
    zeroBoundaryDiag_eq_zero_of_or hi, zero_mul, mul_zero, Finset.sum_const_zero]
end StrongBoundaryPreservation
private lemma extrap_sbpQ_interior_zero {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : dx ≠ 0)
    (i : Fin (M + 1)) (hi0 : i.1 ≠ 0) (hiM : i.1 ≠ M + 1 - 1) (k : Fin M) :
    sbpQ (diagonal (extrapWeightM M dx)) (diagonal (extrapWeightN M dx))
      (extrapDiffN M dx) (extrapDiffM M dx) i k = 0 := by
  rw [Nat.add_sub_cancel] at hiM; rw [← extrapNormM_def, ← extrapNormN_def, sbpQ_extrap_eq hM hdx]
  simp [leftBasisVec_apply, rightBasisVec_apply, vecOuter_apply, hi0, hiM]
/-- Fourth-order extrapolating SBP instantiation of `discreteAcousticEnergy2D_conserved_strong`. -/
theorem discreteAcousticEnergy2D_conserved_extrap_strong {Mx My : ℕ} (hMx : 7 ≤ Mx) (hMy : 7 ≤ My)
    {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (ρVx : Fin Mx × Fin (My + 1) → ℝ)
    (ρVy : Fin (Mx + 1) × Fin My → ℝ) (βP : Fin (Mx + 1) × Fin (My + 1) → ℝ)
    {Vx : ℝ → Fin Mx × Fin (My + 1) → ℝ} {Vy : ℝ → Fin (Mx + 1) × Fin My → ℝ}
    {sv : ℝ → Fin (Mx + 1) × Fin (My + 1) → ℝ} (hsol : ∀ τ, IsAcousticSemiDiscreteStep2D
      (extrapNormM Mx dx) (extrapNormN Mx dx) (extrapNormM My dy) (extrapNormN My dy) ρVx ρVy βP
      (acousticStrongDiffPx (extrapDiffN Mx dx) (My + 1)) (acousticStrongDiffVxx
        (extrapDiffM Mx dx) (My + 1)) (acousticStrongDiffPy (Mx + 1) (extrapDiffN My dy))
      (acousticStrongDiffVyy (Mx + 1) (extrapDiffM My dy)) Vx Vy sv τ) (t₁ t₂ : ℝ) :
    discreteAcousticEnergy2D (extrapNormM Mx dx) (extrapNormN Mx dx) (extrapNormM My dy)
        (extrapNormN My dy) ρVx ρVy βP (Vx t₁) (Vy t₁) (sv t₁) =
      discreteAcousticEnergy2D (extrapNormM Mx dx) (extrapNormN Mx dx) (extrapNormM My dy)
        (extrapNormN My dy) ρVx ρVy βP (Vx t₂) (Vy t₂) (sv t₂) := by
  simp only [extrapNormM_def, extrapNormN_def] at hsol ⊢
  exact discreteAcousticEnergy2D_conserved_strong (extrapWeightM Mx dx) (extrapWeightN Mx dx)
    (extrapWeightM My dy) (extrapWeightN My dy) ρVx ρVy βP (extrapDiffN Mx dx) (extrapDiffM Mx dx)
    (extrapDiffN My dy) (extrapDiffM My dy) (extrap_sbpQ_interior_zero hMx hdx)
    (extrap_sbpQ_interior_zero hMy hdy) hsol t₁ t₂

/-! ### Part 3: Weak 2D SAT Imposition, Swapped-Penalty Counterexample, and Impulse Contrast -/
private lemma replicateCol_mul_transpose {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    replicateCol (Fin 1) u * (replicateCol (Fin 1) v)ᵀ = vecOuter u v := by
  ext i j; simp [Matrix.mul_apply, vecOuter_apply]
/-- Repaired 2D weak SAT `x`-derivative operator placing `P_x^{L/R}` on the `M_x`-grid side. -/
noncomputable def acousticWeakDiffPx {Mx Nx : ℕ} (aMx : Fin Mx → ℝ)
    (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (PLx PRx : Fin Mx → ℝ) (Ny : ℕ) :
    Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  acousticDiffPx DNx Ny + (replicateCol (Fin 1) (diagonal (fun k ↦ (aMx k)⁻¹) *ᵥ PLx) ⊗ₖ 1) *
      ((replicateCol (Fin 1) (leftBasisVec Nx))ᵀ ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) -
    (replicateCol (Fin 1) (diagonal (fun k ↦ (aMx k)⁻¹) *ᵥ PRx) ⊗ₖ 1) *
      ((replicateCol (Fin 1) (rightBasisVec Nx))ᵀ ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))
/-- Repaired 2D weak SAT `y`-derivative operator placing `P_y^{L/R}` on the `M_y`-grid side. -/
noncomputable def acousticWeakDiffPy (Nx : ℕ) {My Ny : ℕ} (aMy : Fin My → ℝ)
    (DNy : Matrix (Fin My) (Fin Ny) ℝ) (PLy PRy : Fin My → ℝ) :
    Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ :=
  acousticDiffPy Nx DNy + ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      replicateCol (Fin 1) (diagonal (fun l ↦ (aMy l)⁻¹) *ᵥ PLy)) *
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ (replicateCol (Fin 1) (leftBasisVec Ny))ᵀ) -
    ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      replicateCol (Fin 1) (diagonal (fun l ↦ (aMy l)⁻¹) *ᵥ PRy)) *
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ (replicateCol (Fin 1) (rightBasisVec Ny))ᵀ)
/-- Exact Kronecker factorization `acousticWeakDiffPx = weakDiffN ⊗ₖ 1`. -/
theorem acousticWeakDiffPx_eq_kronecker {Mx Nx : ℕ} (aMx : Fin Mx → ℝ)
    (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (PLx PRx : Fin Mx → ℝ) (Ny : ℕ) :
    acousticWeakDiffPx aMx DNx PLx PRx Ny = weakDiffN aMx DNx PLx PRx ⊗ₖ 1 := by
  rw [acousticWeakDiffPx, acousticDiffPx_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, replicateCol_mul_transpose, replicateCol_mul_transpose]
  ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    weakDiffN_apply, vecOuter_apply, mulVec_diagonal]; ring
/-- Exact Kronecker factorization `acousticWeakDiffPy = 1 ⊗ₖ weakDiffN`. -/
theorem acousticWeakDiffPy_eq_kronecker (Nx : ℕ) {My Ny : ℕ} (aMy : Fin My → ℝ)
    (DNy : Matrix (Fin My) (Fin Ny) ℝ) (PLy PRy : Fin My → ℝ) :
    acousticWeakDiffPy Nx aMy DNy PLy PRy = 1 ⊗ₖ weakDiffN aMy DNy PLy PRy := by
  rw [acousticWeakDiffPy, acousticDiffPy_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, replicateCol_mul_transpose, replicateCol_mul_transpose]
  ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    weakDiffN_apply, vecOuter_apply, mulVec_diagonal]; ring
section WeakConservation
variable {Mx Nx My Ny : ℕ} {aMx : Fin Mx → ℝ} {aMy : Fin My → ℝ} (aNx : Fin Nx → ℝ)
  (aNy : Fin Ny → ℝ) (ρVx : Fin Mx × Fin Ny → ℝ) (ρVy : Fin Nx × Fin My → ℝ)
  (βP : Fin Nx × Fin Ny → ℝ) (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ)
  (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ)
  {PLx PRx : Fin Mx → ℝ} {PLy PRy : Fin My → ℝ}
/-- Directional 2D skew-adjointness in `x` for the repaired weak SAT operator. -/
theorem acousticWeak_skewAdjoint_x (haMx : ∀ k, aMx k ≠ 0)
    (hQx : sbpQ (diagonal aMx) (diagonal aNx) DNx DMx =
      -vecOuter (leftBasisVec Nx) PLx + vecOuter (rightBasisVec Nx) PRx) :
    acousticNormP (diagonal aNx) (diagonal aNy) * acousticDiffVxx DMx Ny +
      (acousticNormVx (diagonal aMx) (diagonal aNy) *
        acousticWeakDiffPx aMx DNx PLx PRx Ny)ᵀ = 0 := by
  rw [acousticWeakDiffPx_eq_kronecker, ← acousticDiffPx_def,
    acousticDiff_sbp_residual_x _ _ (isSymm_diagonal aNy),
    sbpQ_weakDiffN_eq_zero haMx aNx DNx DMx hQx, zero_kronecker]
/-- Directional 2D skew-adjointness in `y` for the repaired weak SAT operator. -/
theorem acousticWeak_skewAdjoint_y (haMy : ∀ l, aMy l ≠ 0)
    (hQy : sbpQ (diagonal aMy) (diagonal aNy) DNy DMy =
      -vecOuter (leftBasisVec Ny) PLy + vecOuter (rightBasisVec Ny) PRy) :
    acousticNormP (diagonal aNx) (diagonal aNy) * acousticDiffVyy Nx DMy +
      (acousticNormVy (diagonal aNx) (diagonal aMy) *
        acousticWeakDiffPy Nx aMy DNy PLy PRy)ᵀ = 0 := by
  rw [acousticWeakDiffPy_eq_kronecker, ← acousticDiffPy_def,
    acousticDiff_sbp_residual_y (isSymm_diagonal aNx),
    sbpQ_weakDiffN_eq_zero haMy aNy DNy DMy hQy, kronecker_zero]
/-- Exact conservation of `discreteAcousticEnergy2D` across all `t₁, t₂ : ℝ` for weak 2D SAT. -/
theorem discreteAcousticEnergy2D_conserved_weak_sat (haMx : ∀ k, aMx k ≠ 0)
    (haMy : ∀ l, aMy l ≠ 0) (hQx : sbpQ (diagonal aMx) (diagonal aNx) DNx DMx =
      -vecOuter (leftBasisVec Nx) PLx + vecOuter (rightBasisVec Nx) PRx)
    (hQy : sbpQ (diagonal aMy) (diagonal aNy) DNy DMy =
      -vecOuter (leftBasisVec Ny) PLy + vecOuter (rightBasisVec Ny) PRy)
    {Vx : ℝ → Fin Mx × Fin Ny → ℝ} {Vy : ℝ → Fin Nx × Fin My → ℝ} {sv : ℝ → Fin Nx × Fin Ny → ℝ}
    (hsol : ∀ τ, IsAcousticSemiDiscreteStep2D (diagonal aMx) (diagonal aNx) (diagonal aMy)
      (diagonal aNy) ρVx ρVy βP (acousticWeakDiffPx aMx DNx PLx PRx Ny) (acousticDiffVxx DMx Ny)
      (acousticWeakDiffPy Nx aMy DNy PLy PRy) (acousticDiffVyy Nx DMy) Vx Vy sv τ) (t₁ t₂ : ℝ) :
    discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy) (diagonal aNy) ρVx ρVy
        βP (Vx t₁) (Vy t₁) (sv t₁) =
      discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx) (diagonal aMy) (diagonal aNy) ρVx ρVy
        βP (Vx t₂) (Vy t₂) (sv t₂) := by
  have h0 : ∀ τ, HasDerivAt (fun s ↦ discreteAcousticEnergy2D (diagonal aMx) (diagonal aNx)
      (diagonal aMy) (diagonal aNy) ρVx ρVy βP (Vx s) (Vy s) (sv s)) 0 τ := fun τ ↦ by
    simpa only [acousticWeak_skewAdjoint_x aNx aNy DNx DMx haMx hQx,
      acousticWeak_skewAdjoint_y aNx aNy DNy DMy haMy hQy, zero_mulVec, dotProduct_zero,
      add_zero] using hasDerivAt_discreteAcousticEnergy2D_of_step aMx aNx aMy aNy ρVx ρVy βP
        (acousticWeakDiffPx aMx DNx PLx PRx Ny) (acousticDiffVxx DMx Ny)
        (acousticWeakDiffPy Nx aMy DNy PLy PRy) (acousticDiffVyy Nx DMy) (hsol τ)
  exact eq_of_hasDerivAt_zero_2D h0 t₁ t₂
end WeakConservation
/-- Swapped-vector 2D weak `x`-derivative operator (`Mx = Nx`) placing `E_x^{L/R}` on the left. -/
noncomputable def acousticWeakDiffPxLiteral {M : ℕ} (aMx : Fin M → ℝ)
    (DNx : Matrix (Fin M) (Fin M) ℝ) (PLx PRx : Fin M → ℝ) (Ny : ℕ) :
    Matrix (Fin M × Fin Ny) (Fin M × Fin Ny) ℝ :=
  acousticDiffPx DNx Ny + (replicateCol (Fin 1) (diagonal (fun k ↦ (aMx k)⁻¹) *ᵥ leftBasisVec M) ⊗ₖ
      (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) * ((replicateCol (Fin 1) PLx)ᵀ ⊗ₖ 1) -
    (replicateCol (Fin 1) (diagonal (fun k ↦ (aMx k)⁻¹) *ᵥ rightBasisVec M) ⊗ₖ
      (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) * ((replicateCol (Fin 1) PRx)ᵀ ⊗ₖ 1)
/-- Swapped-vector 2D weak `y`-derivative operator (`My = Ny`) placing `E_y^{L/R}` on the left. -/
noncomputable def acousticWeakDiffPyLiteral (Nx : ℕ) {M : ℕ} (aMy : Fin M → ℝ)
    (DNy : Matrix (Fin M) (Fin M) ℝ) (PLy PRy : Fin M → ℝ) :
    Matrix (Fin Nx × Fin M) (Fin Nx × Fin M) ℝ :=
  acousticDiffPy Nx DNy + ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      replicateCol (Fin 1) (diagonal (fun l ↦ (aMy l)⁻¹) *ᵥ leftBasisVec M)) *
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ (replicateCol (Fin 1) PLy)ᵀ) -
    ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
      replicateCol (Fin 1) (diagonal (fun l ↦ (aMy l)⁻¹) *ᵥ rightBasisVec M)) *
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ (replicateCol (Fin 1) PRy)ᵀ)
/-- Positive uniform `M`-grid quadrature weights `[2/3, 2/3, 2/3]` on `[0, 2]`. -/
noncomputable def threeNodeWeightM : Fin 3 → ℝ := fun _ ↦ 2 / 3
/-- Positive trapezoidal `N`-grid quadrature weights `[1/2, 1, 1/2]` on `[0, 2]`. -/
noncomputable def threeNodeWeightN : Fin 3 → ℝ := fun i ↦ if i.1 = 1 then 1 else 1 / 2
/-- Left boundary extrapolation vector `[2, -1, 0]` on `Fin 3`. -/
noncomputable def threeNodeProjL : Fin 3 → ℝ := fun k ↦ if k = 0 then 2 else if k = 2 then 0 else -1
/-- Right boundary extrapolation vector `[0, -1, 2]` on `Fin 3`. -/
noncomputable def threeNodeProjR : Fin 3 → ℝ := fun k ↦ if k = 2 then 2 else if k = 0 then 0 else -1
/-- Three-node `N`-to-`M` finite-difference matrix with forward, central, and backward stencils. -/
noncomputable def threeNodeDiffN : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j ↦
  if k.1 = 0 then (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0)
  else if k.1 = 1 then (if j.1 = 0 then -(1 / 2) else if j.1 = 2 then 1 / 2 else 0)
  else (if j.1 = 1 then -1 else if j.1 = 2 then 1 else 0)
/-- Paired three-node `M`-to-`N` finite-difference matrix satisfying the staggered SBP identity. -/
noncomputable def threeNodeDiffM : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
  if i.1 = 0 then (if k.1 = 0 then -(8 / 3) else if k.1 = 1 then 8 / 3 else 0)
  else if i.1 = 1 then (if k.1 = 0 then -(2 / 3) else if k.1 = 2 then 2 / 3 else 0)
  else (if k.1 = 1 then -(8 / 3) else if k.1 = 2 then 8 / 3 else 0)
/-- Positivity, constant-exactness, and exact 1D staggered SBP residual identity on `Fin 3`. -/
theorem threeNode_sbp_properties :
    (∀ k : Fin 3, 0 < threeNodeWeightM k) ∧ (∀ i : Fin 3, 0 < threeNodeWeightN i) ∧
    threeNodeDiffN *ᵥ 1 = 0 ∧ threeNodeDiffM *ᵥ 1 = 0 ∧
    sbpQ (diagonal threeNodeWeightM) (diagonal threeNodeWeightN) threeNodeDiffN threeNodeDiffM =
      -vecOuter (leftBasisVec 3) threeNodeProjL + vecOuter (rightBasisVec 3) threeNodeProjR := by
  refine ⟨fun _ ↦ by norm_num [threeNodeWeightM],
    fun i ↦ by fin_cases i <;> norm_num [threeNodeWeightN],
    by ext k; fin_cases k <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      threeNodeDiffN],
    by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      threeNodeDiffM],
    by ext i k; fin_cases i <;> fin_cases k <;> norm_num [sbpQ_diagonal_apply, threeNodeWeightM,
      threeNodeWeightN, threeNodeDiffN, threeNodeDiffM, threeNodeProjL, threeNodeProjR,
      leftBasisVec_apply, rightBasisVec_apply, vecOuter_apply]⟩
/-- Counterexample to 2D skew-adjointness of `acousticWeakDiffPxLiteral` on `Fin 3 × Fin 3`. -/
theorem acousticWeakDiffPxLiteral_not_skewAdjoint_threeNode :
    acousticNormP (diagonal threeNodeWeightN) (diagonal threeNodeWeightN) *
        acousticDiffVxx threeNodeDiffM 3 +
      (acousticNormVx (diagonal threeNodeWeightM) (diagonal threeNodeWeightN) *
        acousticWeakDiffPxLiteral threeNodeWeightM threeNodeDiffN
          threeNodeProjL threeNodeProjR 3)ᵀ ≠ 0 := by
  intro hzero
  have hentry := congr_fun (congr_fun hzero ((1 : Fin 3), (0 : Fin 3))) ((0 : Fin 3), (0 : Fin 3))
  rw [acousticWeakDiffPxLiteral, acousticDiffPx_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, replicateCol_mul_transpose, replicateCol_mul_transpose] at hentry
  simp only [acousticNormP_def, acousticNormVx_def, acousticDiffVxx_def, Matrix.add_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.zero_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.isValue, threeNodeWeightM, threeNodeWeightN, threeNodeDiffN,
    threeNodeDiffM, threeNodeProjL, threeNodeProjR, leftBasisVec_apply, rightBasisVec_apply,
    vecOuter_apply, mulVec_diagonal] at hentry; norm_num at hentry
/-- Smooth global trajectory counterexample on `Fin 3 × Fin 3` solving the swapped-penalty 2D
acoustic system for all `τ : ℝ` with instantaneous energy derivative `-17 / 4 ≠ 0` at `t = 0`. -/
theorem exists_smooth_trajectory_acousticWeakLiteral_energy_not_conserved :
    ∃ (Vx Vy sv : ℝ → Fin 3 × Fin 3 → ℝ),
      (∀ p, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Vx τ p)) ∧ (∀ p, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Vy τ p)) ∧
      (∀ p, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ sv τ p)) ∧
      (∀ τ, IsAcousticSemiDiscreteStep2D (diagonal threeNodeWeightM) (diagonal threeNodeWeightN)
        (diagonal threeNodeWeightM) (diagonal threeNodeWeightN) (fun _ ↦ 8) (fun _ ↦ 8) (fun _ ↦ 1)
        (acousticWeakDiffPxLiteral threeNodeWeightM threeNodeDiffN threeNodeProjL threeNodeProjR 3)
        (acousticDiffVxx threeNodeDiffM 3)
        (acousticWeakDiffPyLiteral 3 threeNodeWeightM threeNodeDiffN threeNodeProjL threeNodeProjR)
        (acousticDiffVyy 3 threeNodeDiffM) Vx Vy sv τ) ∧
      HasDerivAt (fun τ ↦ discreteAcousticEnergy2D (diagonal threeNodeWeightM)
        (diagonal threeNodeWeightN) (diagonal threeNodeWeightM) (diagonal threeNodeWeightN)
        (fun _ ↦ 8) (fun _ ↦ 8) (fun _ ↦ 1) (Vx τ) (Vy τ) (sv τ)) (-(17 / 4 : ℝ)) 0 := by
  let um : Fin 3 → ℝ := fun k ↦ if k.1 = 1 then -1 else 2
  let sm : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 2 then -1 else 0
  let wy : Fin 3 → ℝ := fun j ↦ if j.1 = 1 then 4 else 1
  let Vx := fun τ (p : Fin 3 × Fin 3) ↦ (1 / 8 : ℝ) * (Real.cos τ + Real.sin τ) * um p.1 * wy p.2
  let sv := fun τ (p : Fin 3 × Fin 3) ↦ (Real.cos τ - Real.sin τ) * sm p.1 * wy p.2
  let dVx := fun τ (p : Fin 3 × Fin 3) ↦ (1 / 8 : ℝ) * (Real.cos τ - Real.sin τ) * um p.1 * wy p.2
  let dsv := fun τ (p : Fin 3 × Fin 3) ↦ -(Real.cos τ + Real.sin τ) * sm p.1 * wy p.2
  have hVx_d : ∀ τ p, HasDerivAt (fun s ↦ Vx s p) (dVx τ p) τ := fun τ p ↦
    (((((Real.hasDerivAt_cos τ).add (Real.hasDerivAt_sin τ)).const_mul (1 / 8 : ℝ)).mul_const
      (um p.1)).mul_const (wy p.2)).congr_deriv (by dsimp [dVx]; ring)
  have hsv_d : ∀ τ p, HasDerivAt (fun s ↦ sv s p) (dsv τ p) τ := fun τ p ↦
    ((((Real.hasDerivAt_cos τ).sub (Real.hasDerivAt_sin τ)).mul_const (sm p.1)).mul_const
      (wy p.2)).congr_deriv (by dsimp [dsv]; ring)
  refine ⟨Vx, fun _ _ ↦ 0, sv, fun p ↦ by dsimp [Vx]; fun_prop, fun _ ↦ contDiff_const,
    fun p ↦ by dsimp [sv]; fun_prop, fun τ ↦ ?_, ?_⟩
  · refine ⟨dVx τ, 0, dsv τ, hVx_d τ, fun _ ↦ hasDerivAt_const τ 0, hsv_d τ, ?_, ?_, ?_⟩
    · rw [acousticWeakDiffPxLiteral, acousticDiffPx_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, replicateCol_mul_transpose, replicateCol_mul_transpose]
      ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;> simp only [acousticNormVx_def,
        diagonal_kronecker_diagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_three, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, threeNodeWeightM, threeNodeWeightN,
        threeNodeDiffN, threeNodeProjL, threeNodeProjR, leftBasisVec_apply, rightBasisVec_apply,
        vecOuter_apply, dVx, sv, um, sm, wy] <;> norm_num <;> ring
    · rw [acousticWeakDiffPyLiteral, acousticDiffPy_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, replicateCol_mul_transpose, replicateCol_mul_transpose]
      ext ⟨i, l⟩; fin_cases i <;> fin_cases l <;> simp only [acousticNormVy_def,
        diagonal_kronecker_diagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_three, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, threeNodeWeightM, threeNodeWeightN,
        threeNodeDiffN, threeNodeProjL, threeNodeProjR, leftBasisVec_apply, rightBasisVec_apply,
        vecOuter_apply, Pi.zero_apply, sv, sm, wy] <;> norm_num <;> ring
    · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp only [Pi.add_apply, acousticNormP_def,
        acousticDiffVxx_def, acousticDiffVyy_def, diagonal_kronecker_diagonal, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.diagonal_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply, threeNodeWeightN, threeNodeDiffM,
        dsv, Vx, um, sm, wy] <;> norm_num <;> ring
  · refine (((hasDerivAt_half_kronecker_diag_quadForm threeNodeWeightM threeNodeWeightN
        (fun _ ↦ 8) (hVx_d 0)).add (hasDerivAt_half_kronecker_diag_quadForm threeNodeWeightN
        threeNodeWeightM (fun _ ↦ 8) (fun _ ↦ hasDerivAt_const (0 : ℝ) 0))).add
      (hasDerivAt_half_kronecker_diag_quadForm threeNodeWeightN threeNodeWeightN
        (fun _ ↦ 1) (hsv_d 0))).congr_deriv ?_
    simp only [diagonal_kronecker_diagonal, diagonal_mul_diagonal, dotProduct, mulVec_diagonal,
      Fintype.sum_prod_type, Fin.sum_univ_three, threeNodeWeightM, threeNodeWeightN,
      Vx, sv, dVx, dsv, um, sm, wy, Real.cos_zero, Real.sin_zero]; norm_num
section WaveOperators2D
variable {Mx Nx My Ny : ℕ} (DPx : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ)
  (DVxx : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ)
  (DPy : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ)
  (DVyy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ)
/-- Spatial second-order 2D pressure wave operator `DVxx * DPx + DVyy * DPy` for unit parameters. -/
def acousticWaveOp2D : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ := DVxx * DPx + DVyy * DPy
theorem acousticWaveOp2D_def : acousticWaveOp2D DPx DVxx DPy DVyy = DVxx * DPx + DVyy * DPy := rfl
end WaveOperators2D
/-- Exact left-boundary response `-(540 / 91) * (dx⁻¹)^2` of the fourth-order extrapolating 2D
weak SAT wave operator at `(0, j)` to a unit pressure impulse at `(1, j)`. -/
theorem acousticWaveOp2D_extrap_weak_left_impulse_eq {Mx My : ℕ} (hMx : 7 ≤ Mx) (dx dy : ℝ)
    (j : Fin (My + 1)) :
    (acousticWaveOp2D (acousticWeakDiffPx (extrapWeightM Mx dx) (extrapDiffN Mx dx)
        (extrapProjL Mx) (extrapProjR Mx) (My + 1)) (acousticDiffVxx (extrapDiffM Mx dx) (My + 1))
      (acousticWeakDiffPy (Mx + 1) (extrapWeightM My dy) (extrapDiffN My dy)
        (extrapProjL My) (extrapProjR My)) (acousticDiffVyy (Mx + 1) (extrapDiffM My dy)) *ᵥ
      Pi.single (⟨1, by omega⟩, j) (1 : ℝ)) (⟨0, by omega⟩, j) = -(540 / 91 : ℝ) * (dx⁻¹) ^ 2 := by
  rw [mulVec_single_one, acousticWaveOp2D_def, acousticDiffVxx_def,
    acousticWeakDiffPx_eq_kronecker, acousticDiffVyy_def, acousticWeakDiffPy_eq_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hne : (⟨0, by omega⟩ : Fin (Mx + 1)) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by norm_num)
  simp only [Matrix.col_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    hne, ite_false, ite_true, zero_mul, mul_one, add_zero]
  exact extrap_weak_near_boundary_impulse_eq hMx dx
/-- Nonzero left-boundary pressure acceleration under a near-surface unit impulse at `(1, j)` in
the fourth-order extrapolating 2D weak SAT scheme whenever `7 ≤ Mx` and `dx ≠ 0`. -/
theorem acousticWaveOp2D_extrap_weak_left_impulse_ne_zero {Mx My : ℕ} (hMx : 7 ≤ Mx) {dx : ℝ}
    (hdx : dx ≠ 0) (dy : ℝ) (j : Fin (My + 1)) :
    (acousticWaveOp2D (acousticWeakDiffPx (extrapWeightM Mx dx) (extrapDiffN Mx dx)
        (extrapProjL Mx) (extrapProjR Mx) (My + 1)) (acousticDiffVxx (extrapDiffM Mx dx) (My + 1))
      (acousticWeakDiffPy (Mx + 1) (extrapWeightM My dy) (extrapDiffN My dy)
        (extrapProjL My) (extrapProjR My)) (acousticDiffVyy (Mx + 1) (extrapDiffM My dy)) *ᵥ
      Pi.single (⟨1, by omega⟩, j) (1 : ℝ)) (⟨0, by omega⟩, j) ≠ 0 := by
  rw [acousticWaveOp2D_extrap_weak_left_impulse_eq hMx dx dy j]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hdx))
/-- Identically zero response of `acousticWaveOp2D` with strong 2D operators at every four-edge
boundary node `p` (`IsBoundaryNode2D p`) for every pressure vector `u`. -/
theorem acousticWaveOp2D_strong_mulVec_boundary_eq_zero {Mx Nx My Ny : ℕ}
    (DNx : Matrix (Fin Mx) (Fin Nx) ℝ) (DMx : Matrix (Fin Nx) (Fin Mx) ℝ)
    (DNy : Matrix (Fin My) (Fin Ny) ℝ) (DMy : Matrix (Fin Ny) (Fin My) ℝ)
    (u : Fin Nx × Fin Ny → ℝ) {p : Fin Nx × Fin Ny} (hp : IsBoundaryNode2D p) :
    ((acousticWaveOp2D (acousticStrongDiffPx DNx Ny) (acousticStrongDiffVxx DMx Ny)
      (acousticStrongDiffPy Nx DNy) (acousticStrongDiffVyy Nx DMy)) *ᵥ u) p = 0 := by
  rw [acousticWaveOp2D_def, add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, acousticStrongDiffVxx_row_zero_of_boundary DMx hp,
    acousticStrongDiffVyy_row_zero_of_boundary DMy hp, zero_mul, Finset.sum_const_zero, add_zero]

end Papers.arxiv_2209_00713
