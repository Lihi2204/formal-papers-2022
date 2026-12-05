module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09130.MomentMethod

import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Moment-Method Control Construction and Exact Controllability (Theorems 1.1 and 1.2)

Threshold equivalence `T > 2π / γ'` across `γ' ∈ [0, ∞]`, Step 1–Step 3 Fourier-biorthogonal
control construction and weighted `ℓ²` bounds, bounded linear steering operators under `(H2)` and
`(H3)` via coordinate-swap symmetry, and exact controllability of 2D periodic linear dispersive
PDEs (Theorems 1.1 and 1.2) under standard Lean axioms (`arXiv:2210.09130`, Sections 1 and 4).

## Main declarations

* `Papers.arxiv_2210_09130.two_pi_div_lt_iff`: threshold equivalence `2π / γ' < T`.
* `Papers.arxiv_2210_09130.controlModeCoeffH2`,
  `Papers.arxiv_2210_09130.controlModeCoeffH2_coupled_system`,
  `Papers.arxiv_2210_09130.summable_controlModeCoeffH2_norm_sq`,
  `Papers.arxiv_2210_09130.tsum_controlModeCoeffH2_norm_sq_le`: Step 2 mode system & `ℓ²` bound.
* `Papers.arxiv_2210_09130.modeSpaceTimeControl`,
  `Papers.arxiv_2210_09130.momentZeroInitSteeringH2`,
  `Papers.arxiv_2210_09130.momentSteeringOpH2`, `Papers.arxiv_2210_09130.momentSteeringOpH3`.
* `Papers.arxiv_2210_09130.exactControllability_H2` (Theorem 1.1),
  `Papers.arxiv_2210_09130.exactControllability_H3` (Theorem 1.2).

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Theorem 1.1 (`L223–253`),
  Theorem 1.2 (`L270–286`), and Section 4 Steps 1–3 (`L626–1358`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2210_09130

/-! ### 1. Horizon Threshold Equivalence (`T > 2π / γ'`) -/

/-- Exact equivalence between the extended-real quotient threshold `2π / γ' < T` and
`0 < T ∧ 2π < γ' * T` across all `γ' ∈ [0, ∞]` (`γ' = 0`, `0 < γ' < ⊤`, and `γ' = ⊤`). -/
theorem two_pi_div_lt_iff {γ' : ℝ≥0∞} {T : ℝ} :
    ENNReal.ofReal (2 * Real.pi) / γ' < ENNReal.ofReal T ↔
      0 < T ∧ ENNReal.ofReal (2 * Real.pi) < γ' * ENNReal.ofReal T := by
  have h2pi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.2 Real.two_pi_pos
  rcases le_or_gt T 0 with hT | hT
  · rw [ENNReal.ofReal_eq_zero.2 hT]
    exact ⟨fun h ↦ (not_lt_zero h).elim, fun ⟨hpos, _⟩ ↦ (not_lt_of_ge hT hpos).elim⟩
  · have hofT_pos : (0 : ℝ≥0∞) < ENNReal.ofReal T := ENNReal.ofReal_pos.2 hT
    rcases eq_or_ne γ' 0 with rfl | hγ0
    · rw [ENNReal.div_zero h2pi_pos.ne', zero_mul]
      exact ⟨fun h ↦ (not_top_lt h).elim, fun ⟨_, h⟩ ↦ (not_lt_zero h).elim⟩
    · rcases eq_or_ne γ' ⊤ with rfl | hγtop
      · rw [ENNReal.div_top, ENNReal.top_mul hofT_pos.ne']
        exact ⟨fun _ ↦ ⟨hT, ENNReal.ofReal_lt_top⟩, fun _ ↦ hofT_pos⟩
      · rw [ENNReal.div_lt_iff (Or.inl hγ0) (Or.inl hγtop), mul_comm (ENNReal.ofReal T)]
        exact ⟨fun h ↦ ⟨hT, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-! ### 2. Step 2 Mode Coefficients and Coupled `2 × 2` Algebraic System -/

private theorem norm_exp_neg_I_mul_real (ξ t : ℝ) :
    ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private def offAxisRhs (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s)
    (k₁ k₂ : ℤ) : Fin 2 → ℂ :=
  ![((2 * Real.pi) ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) *
      w.coeff (k₁, k₂),
    ((2 * Real.pi) ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam (-k₁, k₂) : ℂ) * (T : ℂ)) *
      w.coeff (-k₁, k₂)]

/-- Step 2 Fourier mode coefficients `h_j` (`\eqref{h formg3}`, `\eqref{h formg6}`,
`\eqref{hforma}`) associated with target state `w ∈ H_p^s(𝕋²)` under hypothesis `(H2)`. -/
def controlModeCoeffH2 (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w : TorusSobolev2 s) (j : ℤ × ℤ) : ℂ :=
  if j.1 = 0 then
    if j.2 = 0 then 0
    else ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (0, j.2) *
      Complex.exp (-Complex.I * (lam (0, j.2) : ℂ) * (T : ℂ))
  else if j.2 = 0 then
    ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (j.1, 0) *
      Complex.exp (-Complex.I * (lam (j.1, 0) : ℂ) * (T : ℂ))
  else solveCouplingSystem g₁ j.1 (offAxisRhs lam T w j.1 j.2) 0

theorem controlModeCoeffH2_def (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w : TorusSobolev2 s) (j : ℤ × ℤ) :
    controlModeCoeffH2 g₁ lam T w j =
      if j.1 = 0 then
        if j.2 = 0 then 0
        else ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (0, j.2) *
          Complex.exp (-Complex.I * (lam (0, j.2) : ℂ) * (T : ℂ))
      else if j.2 = 0 then
        ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (j.1, 0) *
          Complex.exp (-Complex.I * (lam (j.1, 0) : ℂ) * (T : ℂ))
      else solveCouplingSystem g₁ j.1
        ![((2 * Real.pi) ^ 2 : ℂ) *
            Complex.exp (-Complex.I * (lam (j.1, j.2) : ℂ) * (T : ℂ)) * w.coeff (j.1, j.2),
          ((2 * Real.pi) ^ 2 : ℂ) *
            Complex.exp (-Complex.I * (lam (-j.1, j.2) : ℂ) * (T : ℂ)) * w.coeff (-j.1, j.2)]
        0 := by rfl

@[simp, grind =] theorem controlModeCoeffH2_zero_zero (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ)
    (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) :
    controlModeCoeffH2 g₁ lam T w (0, 0) = 0 := by simp [controlModeCoeffH2_def]
theorem controlModeCoeffH2_snd_zero (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w : TorusSobolev2 s) {k₁ : ℤ} (hk₁ : k₁ ≠ 0) : controlModeCoeffH2 g₁ lam T w (k₁, 0) =
      ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (k₁, 0) *
        Complex.exp (-Complex.I * (lam (k₁, 0) : ℂ) * (T : ℂ)) := by
  simp [controlModeCoeffH2_def, hk₁]
theorem controlModeCoeffH2_fst_zero (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w : TorusSobolev2 s) {k₂ : ℤ} (hk₂ : k₂ ≠ 0) : controlModeCoeffH2 g₁ lam T w (0, k₂) =
      ((2 * Real.pi) ^ 3 : ℂ) * w.coeff (0, k₂) *
        Complex.exp (-Complex.I * (lam (0, k₂) : ℂ) * (T : ℂ)) := by
  simp [controlModeCoeffH2_def, hk₂]
theorem controlModeCoeffH2_off_axis (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w : TorusSobolev2 s) {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    controlModeCoeffH2 g₁ lam T w (k₁, k₂) = solveCouplingSystem g₁ k₁
      ![((2 * Real.pi) ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) * w.coeff (k₁, k₂),
        ((2 * Real.pi) ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (lam (-k₁, k₂) : ℂ) * (T : ℂ)) * w.coeff (-k₁, k₂)] 0 := by
  simp [controlModeCoeffH2_def, hk₁, hk₂]

theorem controlModeCoeffH2_map_add (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (w₁ w₂ : TorusSobolev2 s) (j : ℤ × ℤ) :
    controlModeCoeffH2 g₁ lam T (w₁ + w₂) j =
      controlModeCoeffH2 g₁ lam T w₁ j + controlModeCoeffH2 g₁ lam T w₂ j := by
  simp only [controlModeCoeffH2]; split_ifs
  · simp
  · simp only [add_coeff]; ring
  · simp only [add_coeff]; ring
  · have hrhs : offAxisRhs lam T (w₁ + w₂) j.1 j.2 =
        offAxisRhs lam T w₁ j.1 j.2 + offAxisRhs lam T w₂ j.1 j.2 := by
      ext i; fin_cases i <;> simp only [offAxisRhs, add_coeff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Pi.add_apply] <;>
        ring
    rw [solveCouplingSystem_def, solveCouplingSystem_def, solveCouplingSystem_def, hrhs,
      Matrix.mulVec_add, Pi.add_apply]

theorem controlModeCoeffH2_map_smul (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ}
    (c : ℂ) (w : TorusSobolev2 s) (j : ℤ × ℤ) :
    controlModeCoeffH2 g₁ lam T (c • w) j = c * controlModeCoeffH2 g₁ lam T w j := by
  simp only [controlModeCoeffH2]; split_ifs
  · simp
  · simp only [smul_coeff]; ring
  · simp only [smul_coeff]; ring
  · have hrhs : offAxisRhs lam T (c • w) j.1 j.2 = c • offAxisRhs lam T w j.1 j.2 := by
      ext i; fin_cases i <;> simp only [offAxisRhs, smul_coeff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Pi.smul_apply,
        smul_eq_mul] <;> ring
    rw [solveCouplingSystem_def, solveCouplingSystem_def, hrhs, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]

@[simp, grind =] theorem controlModeCoeffH2_map_zero (g₁ : Circle2Pi → ℝ) (lam : ℤ × ℤ → ℝ)
    (T : ℝ) (s : ℝ) (j : ℤ × ℤ) : controlModeCoeffH2 g₁ lam T (0 : TorusSobolev2 s) j = 0 := by
  simpa using controlModeCoeffH2_map_smul g₁ lam T 0 (0 : TorusSobolev2 s) j

/-- Step 2 coupled `2 × 2` algebraic equations (`\eqref{h formg9}` and `\eqref{h formg12}`) for
off-axis modes `(k₁, k₂) ∈ ℤ* × ℤ*`. -/
theorem controlModeCoeffH2_coupled_system {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (1 / Real.pi : ℂ) * controlModeCoeffH2 g₁ lam T w (k₁, k₂) +
        fourierCoeff (fun z ↦ (g₁ z : ℂ)) (2 * k₁) * controlModeCoeffH2 g₁ lam T w (-k₁, k₂) =
      ((2 * Real.pi) ^ 2 : ℂ) *
        Complex.exp (-Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) * w.coeff (k₁, k₂) ∧
    fourierCoeff (fun z ↦ (g₁ z : ℂ)) (-(2 * k₁)) * controlModeCoeffH2 g₁ lam T w (k₁, k₂) +
        (1 / Real.pi : ℂ) * controlModeCoeffH2 g₁ lam T w (-k₁, k₂) =
      ((2 * Real.pi) ^ 2 : ℂ) *
        Complex.exp (-Complex.I * (lam (-k₁, k₂) : ℂ) * (T : ℂ)) * w.coeff (-k₁, k₂) := by
  have hvec : ![controlModeCoeffH2 g₁ lam T w (k₁, k₂), controlModeCoeffH2 g₁ lam T w (-k₁, k₂)] =
      solveCouplingSystem g₁ k₁ (offAxisRhs lam T w k₁ k₂) := by
    ext i; fin_cases i
    · exact controlModeCoeffH2_off_axis g₁ lam T w hk₁ hk₂
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
      rw [controlModeCoeffH2_off_axis g₁ lam T w (neg_ne_zero.2 hk₁) hk₂, neg_neg, offAxisRhs,
        solveCouplingSystem_one_eq_zero_neg]
  have hmul := couplingMatrix_mulVec_solveCouplingSystem hg₁ k₁ (offAxisRhs lam T w k₁ k₂)
  rw [← hvec] at hmul
  have h0 := congrFun hmul 0; have h1 := congrFun hmul 1
  simp only [couplingMatrix_def, offAxisRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue] at h0 h1
  exact ⟨h0, h1⟩

private theorem norm_sq_controlModeCoeffH2_le {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) (j : ℤ × ℤ) :
    ‖controlModeCoeffH2 g₁ lam T w j‖ ^ 2 ≤
      4 * (2 * Real.pi) ^ 6 * (‖w.coeff j‖ ^ 2 + ‖w.coeff (-j.1, j.2)‖ ^ 2) := by
  have hc (n : ℕ) : ‖((2 * Real.pi) ^ n : ℂ)‖ = (2 * Real.pi) ^ n := by
    rw [norm_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpow : ((2 * Real.pi) ^ 3 * ‖w.coeff j‖) ^ 2 = (2 * Real.pi) ^ 6 * ‖w.coeff j‖ ^ 2 := by ring
  rw [controlModeCoeffH2]; split_ifs with h1 h2 h3
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real, mul_one, hc 3,
      show (0, j.2) = j from Prod.ext h1.symm rfl, hpow]
    nlinarith [sq_nonneg ‖w.coeff j‖, sq_nonneg ‖w.coeff (-j.1, j.2)‖, pow_nonneg Real.pi_pos.le 6]
  · rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real, mul_one, hc 3,
      show (j.1, 0) = j from Prod.ext rfl h3.symm, hpow]
    nlinarith [sq_nonneg ‖w.coeff j‖, sq_nonneg ‖w.coeff (-j.1, j.2)‖, pow_nonneg Real.pi_pos.le 6]
  · have hbound := norm_sq_solveCouplingSystem_le hg₁ j.1 (offAxisRhs lam T w j.1 j.2)
    have hr0 : ‖offAxisRhs lam T w j.1 j.2 0‖ ^ 2 = (2 * Real.pi) ^ 4 * ‖w.coeff j‖ ^ 2 := by
      rw [offAxisRhs, Matrix.cons_val_zero, norm_mul, norm_mul, hc 2, norm_exp_neg_I_mul_real,
        mul_one, Prod.mk.eta]; ring
    have hr1 : ‖offAxisRhs lam T w j.1 j.2 1‖ ^ 2 =
        (2 * Real.pi) ^ 4 * ‖w.coeff (-j.1, j.2)‖ ^ 2 := by
      rw [offAxisRhs, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, norm_mul, hc 2,
        norm_exp_neg_I_mul_real, mul_one]; ring
    rw [hr0, hr1] at hbound
    nlinarith [sq_nonneg ‖solveCouplingSystem g₁ j.1 (offAxisRhs lam T w j.1 j.2) 1‖]

private def negFstEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
  { toFun := fun j ↦ (-j.1, j.2), invFun := fun j ↦ (-j.1, j.2),
    left_inv := fun j ↦ by ext <;> simp, right_inv := fun j ↦ by ext <;> simp }

private theorem weighted_norm_sq_controlModeCoeffH2_le {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) (j : ℤ × ℤ) :
    (1 + freqNorm j) ^ (2 * s) * ‖controlModeCoeffH2 g₁ lam T w j‖ ^ 2 ≤
      4 * (2 * Real.pi) ^ 4 *
        ((2 * Real.pi) ^ 2 * (1 + freqNorm j) ^ (2 * s) * ‖w.coeff j‖ ^ 2 +
          (2 * Real.pi) ^ 2 * (1 + freqNorm (negFstEquiv j)) ^ (2 * s) *
            ‖w.coeff (negFstEquiv j)‖ ^ 2) := by
  change _ ≤ 4 * (2 * Real.pi) ^ 4 * (_ + (2 * Real.pi) ^ 2 * (1 + freqNorm (-j.1, j.2)) ^ (2 * s) *
    ‖w.coeff (-j.1, j.2)‖ ^ 2)
  rw [freqNorm_fst_neg, Prod.mk.eta]
  have hpt := mul_le_mul_of_nonneg_left (norm_sq_controlModeCoeffH2_le hg₁ lam T w j)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_one_add_freqNorm j)) (2 * s))
  linarith [show (1 + freqNorm j) ^ (2 * s) *
      (4 * (2 * Real.pi) ^ 6 * (‖w.coeff j‖ ^ 2 + ‖w.coeff (-j.1, j.2)‖ ^ 2)) =
    4 * (2 * Real.pi) ^ 4 * ((2 * Real.pi) ^ 2 * (1 + freqNorm j) ^ (2 * s) * ‖w.coeff j‖ ^ 2 +
      (2 * Real.pi) ^ 2 * (1 + freqNorm j) ^ (2 * s) * ‖w.coeff (-j.1, j.2)‖ ^ 2) by ring]

/-- Step 3 weighted `ℓ²` summability of `controlModeCoeffH2` (`\eqref{hform5g}`). -/
theorem summable_controlModeCoeffH2_norm_sq {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) :
    Summable (fun j : ℤ × ℤ ↦ (1 + freqNorm j) ^ (2 * s) *
      ‖controlModeCoeffH2 g₁ lam T w j‖ ^ 2) := by
  have hf := (hasSum_norm_sq w).summable
  exact Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (by positivity [freqNorm_nonneg j]) _) (sq_nonneg _))
    (weighted_norm_sq_controlModeCoeffH2_le hg₁ lam T w)
    ((hf.add (negFstEquiv.summable_iff.2 hf)).mul_left (4 * (2 * Real.pi) ^ 4))

/-- Step 3 explicit weighted `ℓ²` norm bound (`\eqref{hform5g}`):
`∑' j, (1 + |j|)^{2s} ‖h_j‖² ≤ 8 (2π)⁴ ‖w‖_{H_p^s}²`, independent of `s`, `g₁`, `g₂`, `T`, `w`. -/
theorem tsum_controlModeCoeffH2_norm_sq_le {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (lam : ℤ × ℤ → ℝ) (T : ℝ) {s : ℝ} (w : TorusSobolev2 s) :
    (∑' j : ℤ × ℤ, (1 + freqNorm j) ^ (2 * s) * ‖controlModeCoeffH2 g₁ lam T w j‖ ^ 2) ≤
      8 * (2 * Real.pi) ^ 4 * ‖w‖ ^ 2 := by
  let f : ℤ × ℤ → ℝ := fun j ↦ (2 * Real.pi) ^ 2 * (1 + freqNorm j) ^ (2 * s) * ‖w.coeff j‖ ^ 2
  have hf : HasSum f (‖w‖ ^ 2) := hasSum_norm_sq w
  have hfe : HasSum (fun j ↦ f (negFstEquiv j)) (‖w‖ ^ 2) := negFstEquiv.hasSum_iff.2 hf
  have hdom : HasSum (fun j ↦ 4 * (2 * Real.pi) ^ 4 * (f j + f (negFstEquiv j)))
      (8 * (2 * Real.pi) ^ 4 * ‖w‖ ^ 2) := by
    convert (hf.add hfe).mul_left (4 * (2 * Real.pi) ^ 4) using 1; ring
  rw [← hdom.tsum_eq]
  exact (summable_controlModeCoeffH2_norm_sq hg₁ lam T w).tsum_le_tsum
    (weighted_norm_sq_controlModeCoeffH2_le hg₁ lam T w) hdom.summable

/-! ### 3. Step 1 & Step 3 Orthogonal Space-Time Series Construction -/

/-- Single-mode space-time `L²([0, T]; H_p^s(𝕋²))` control term `t ↦ c * conj(q(t)) • ψ_j`
(`\eqref{thecontrol}`). -/
def modeSpaceTimeControl (s : ℝ) {T : ℝ} (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))
    (j : ℤ × ℤ) (c : ℂ) : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (c • psiMode s j)).compLp
    (Complex.conjCLE.toContinuousLinearMap.compLp q)

theorem coeFn_modeSpaceTimeControl (s : ℝ) {T : ℝ} (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))
    (j : ℤ × ℤ) (c : ℂ) : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      modeSpaceTimeControl s q j c t = (c * starRingEnd ℂ (q t)) • psiMode s j := by
  let qc := Complex.conjCLE.toContinuousLinearMap.compLp q
  let L := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (c • psiMode s j)
  filter_upwards [L.coeFn_compLp qc, Complex.conjCLE.toContinuousLinearMap.coeFn_compLp q]
    with t ht1 ht2
  change (L.compLp qc) t = _; rw [ht1, ht2]
  simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_smul, mul_comm]

theorem modeSpaceTimeControl_add (s : ℝ) {T : ℝ} (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))
    (j : ℤ × ℤ) (c₁ c₂ : ℂ) : modeSpaceTimeControl s q j (c₁ + c₂) =
      modeSpaceTimeControl s q j c₁ + modeSpaceTimeControl s q j c₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_modeSpaceTimeControl s q j (c₁ + c₂),
    Lp.coeFn_add (modeSpaceTimeControl s q j c₁) (modeSpaceTimeControl s q j c₂),
    coeFn_modeSpaceTimeControl s q j c₁, coeFn_modeSpaceTimeControl s q j c₂] with t h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2, add_mul, add_smul]

theorem modeSpaceTimeControl_smul (s : ℝ) {T : ℝ} (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))
    (j : ℤ × ℤ) (a c : ℂ) :
    modeSpaceTimeControl s q j (a * c) = a • modeSpaceTimeControl s q j c := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_modeSpaceTimeControl s q j (a * c),
    Lp.coeFn_smul a (modeSpaceTimeControl s q j c), coeFn_modeSpaceTimeControl s q j c]
    with t hac hsm hc
  rw [hac, hsm, Pi.smul_apply, hc, mul_assoc, smul_smul]

/-- Spatial mode orthogonality lifts to space-time `L²([0, T]; H_p^s(𝕋²))` orthogonality. -/
theorem inner_modeSpaceTimeControl_eq_zero_of_ne (s : ℝ) {T : ℝ}
    (q₁ q₂ : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) {j k : ℤ × ℤ} (hjk : j ≠ k) (c₁ c₂ : ℂ) :
    ⟪modeSpaceTimeControl s q₁ j c₁, modeSpaceTimeControl s q₂ k c₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ⟪modeSpaceTimeControl s q₁ j c₁ t, modeSpaceTimeControl s q₂ k c₂ t⟫_ℂ = 0 := by
    filter_upwards [coeFn_modeSpaceTimeControl s q₁ j c₁,
      coeFn_modeSpaceTimeControl s q₂ k c₂] with t hj hk
    rw [hj, hk, inner_smul_left, inner_smul_right, inner_psiMode,
      ite_eq_right_iff.2 fun h ↦ (hjk h).elim, mul_zero, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

/-- Exact space-time `L²` norm-squared formula `(1 + |j|)^{2s} ‖c‖² ‖q‖²` (`\eqref{hes}`). -/
theorem norm_sq_modeSpaceTimeControl (s : ℝ) {T : ℝ} (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))
    (j : ℤ × ℤ) (c : ℂ) :
    ‖modeSpaceTimeControl s q j c‖ ^ 2 = (1 + freqNorm j) ^ (2 * s) * ‖c‖ ^ 2 * ‖q‖ ^ 2 := by
  let F := modeSpaceTimeControl s q j c
  have hF_re : ((‖F‖ ^ 2 : ℝ) : ℂ) = ⟪F, F⟫_ℂ := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F]
  have hq_re : ((‖q‖ ^ 2 : ℝ) : ℂ) = ⟪q, q⟫_ℂ := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q]
  apply Complex.ofReal_injective; rw [hF_re, L2.inner_def]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ⟪F t, F t⟫_ℂ = (((1 + freqNorm j) ^ (2 * s) * ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪q t, q t⟫_ℂ := by
    filter_upwards [coeFn_modeSpaceTimeControl s q j c] with t ht
    change ⟪modeSpaceTimeControl s q j c t, modeSpaceTimeControl s q j c t⟫_ℂ = _
    rw [ht, inner_smul_left, inner_smul_right, inner_psiMode,
      ite_eq_left_iff.2 fun h ↦ (h rfl).elim, RCLike.inner_apply, map_mul, RCLike.conj_conj]
    have hc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show starRingEnd ℂ c * q t * (c * starRingEnd ℂ (q t) *
        (((1 + freqNorm j) ^ (2 * s) : ℝ) : ℂ)) =
      (((1 + freqNorm j) ^ (2 * s) : ℝ) : ℂ) * (starRingEnd ℂ c * c) *
        (q t * starRingEnd ℂ (q t)) by ring, hc]; push_cast; ring
  rw [integral_congr_ae hae, integral_const_mul, ← L2.inner_def, ← hq_re]; push_cast; ring

private theorem summable_and_norm_momentControlSeriesH2 {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    {C : ℝ} (hC : 0 < C) (hq_le : ∀ k : ℤ × ℤ, ‖extendedBiorthogonalFamily hT hγ hγ' k‖ ^ 2 ≤ C)
    {s : ℝ} (w : TorusSobolev2 s) :
    let v := fun j : ℤ × ℤ ↦ modeSpaceTimeControl s (extendedBiorthogonalFamily hT hγ hγ' j) j
      (controlModeCoeffH2 g₁ lam T w j)
    Summable v ∧ ‖∑' j, v j‖ ≤ Real.sqrt (8 * (2 * Real.pi) ^ 4 * C) * ‖w‖ := by
  intro v
  have hv_orth : Pairwise fun j k : ℤ × ℤ ↦ ⟪v j, v k⟫_ℂ = 0 :=
    fun j k hjk ↦ inner_modeSpaceTimeControl_eq_zero_of_ne s _ _ hjk _ _
  have hv_dom := (summable_controlModeCoeffH2_norm_sq hg₁ lam T w).mul_left C
  have hv_pt (j : ℤ × ℤ) :
      ‖v j‖ ^ 2 ≤ C * ((1 + freqNorm j) ^ (2 * s) * ‖controlModeCoeffH2 g₁ lam T w j‖ ^ 2) := by
    rw [norm_sq_modeSpaceTimeControl, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hq_le j)
      (mul_nonneg (Real.rpow_nonneg (by positivity [freqNorm_nonneg j]) _) (sq_nonneg _))
  have hv_norm : Summable (fun j ↦ ‖v j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hv_pt hv_dom
  let x : ∀ j, (ℂ ∙ v j) := fun j ↦ ⟨v j, Submodule.mem_span_singleton_self (v j)⟩
  have hsv : Summable v :=
    ((TauCeti.orthogonalFamily_span_singleton_iff.mpr hv_orth).summable_iff_norm_sq_summable x).2
      hv_norm
  have hpyth := (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hv_orth hsv.hasSum).tsum_eq.symm
  refine ⟨hsv, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_⟩
  rw [hpyth, mul_pow, Real.sq_sqrt (by positivity)]
  exact (hv_norm.tsum_le_tsum hv_pt hv_dom).trans (tsum_mul_left.le.trans
    ((mul_le_mul_of_nonneg_left (tsum_controlModeCoeffH2_norm_sq_le hg₁ lam T w) hC.le).trans_eq
      (by ring)))

/-- Step 3 unconditional `L²([0, T]; H_p^s(𝕋²))` summability of `\eqref{thecontrol}`. -/
theorem summable_momentControlSeriesH2 {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    {s : ℝ} (w : TorusSobolev2 s) : Summable (fun j : ℤ × ℤ ↦
      modeSpaceTimeControl s (extendedBiorthogonalFamily hT hγ hγ' j) j
        (controlModeCoeffH2 g₁ lam T w j)) := by
  obtain ⟨C, hC, hq_le⟩ := exists_norm_extendedBiorthogonalFamily_sq_le hT hγ hγ'
  exact (summable_and_norm_momentControlSeriesH2 hg₁ hT hγ hγ' hC (fun k ↦ (hq_le k).1) w).1

/-- Bounded linear zero-initial-state steering operator `w ↦ h` under `(H2)` (`\eqref{thecontrol}`).
-/
def momentZeroInitSteeringH2 {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) {lam : ℤ × ℤ → ℝ}
    {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) (s : ℝ) :
    TorusSobolev2 s →L[ℂ] Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  let hC := exists_norm_extendedBiorthogonalFamily_sq_le hT hγ hγ'
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∑' j : ℤ × ℤ, modeSpaceTimeControl s
        (extendedBiorthogonalFamily hT hγ hγ' j) j (controlModeCoeffH2 g₁ lam T w j)
      map_add' := fun w₁ w₂ ↦ by
        rw [← (summable_momentControlSeriesH2 hg₁ hT hγ hγ' w₁).tsum_add
          (summable_momentControlSeriesH2 hg₁ hT hγ hγ' w₂)]
        exact tsum_congr fun j ↦ by rw [controlModeCoeffH2_map_add, modeSpaceTimeControl_add]
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply,
          ← (summable_momentControlSeriesH2 hg₁ hT hγ hγ' w).tsum_const_smul c]
        exact tsum_congr fun j ↦ by rw [controlModeCoeffH2_map_smul, modeSpaceTimeControl_smul] }
    (Real.sqrt (8 * (2 * Real.pi) ^ 4 * hC.choose))
    (fun w ↦ (summable_and_norm_momentControlSeriesH2 hg₁ hT hγ hγ' hC.choose_spec.1
      (fun k ↦ (hC.choose_spec.2 k).1) w).2)
theorem hasSum_momentZeroInitSteeringH2 {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (w : TorusSobolev2 s) : HasSum (fun j : ℤ × ℤ ↦
      modeSpaceTimeControl s (extendedBiorthogonalFamily hT hγ hγ' j) j
        (controlModeCoeffH2 g₁ lam T w j)) (momentZeroInitSteeringH2 hg₁ hT hγ hγ' s w) :=
  (summable_momentControlSeriesH2 hg₁ hT hγ hγ' w).hasSum

/-- Uniform operator-norm bound on `momentZeroInitSteeringH2` depending only on `(lam, T)`. -/
theorem exists_norm_momentZeroInitSteeringH2_le {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ ν₀ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (s : ℝ) (w : TorusSobolev2 s),
      ‖momentZeroInitSteeringH2 hg₁ hT hγ hγ' s w‖ ≤ ν₀ * ‖w‖ := by
  obtain ⟨C, hC, hq_le⟩ := exists_norm_extendedBiorthogonalFamily_sq_le hT hγ hγ'
  exact ⟨Real.sqrt (8 * (2 * Real.pi) ^ 4 * C), Real.sqrt_pos.2 (by positivity), fun hg₁ s w ↦
    (summable_and_norm_momentControlSeriesH2 hg₁ hT hγ hγ' hC (fun k ↦ (hq_le k).1) w).2⟩

/-! ### 4. Moment Equation Verification for `momentZeroInitSteeringH2` (Steps 1 & 2) -/

private theorem memLp_momentExp (lam : ℤ × ℤ → ℝ) (T : ℝ) (k : ℤ × ℤ) :
    MemLp (fun t : ℝ ↦ Complex.exp (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ))) 2
      (volume.restrict (Set.Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  exact MemLp.of_bound (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ (norm_exp_neg_I_mul_real (lam k) (T - t)).le)
private def momentFunctional {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (lam : ℤ × ℤ → ℝ) {s : ℝ} (hs : 0 ≤ s) (T : ℝ) (k : ℤ × ℤ) :
    Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) →L[ℂ] ℂ :=
  let Lk := (innerSL ℂ (psiMode 0 k)).comp ((inclusion hs).comp (stripOpG hg₁ hg₂ s))
  (innerSL ℂ ((memLp_momentExp lam T k).toLp _)).comp (Lk.compLpL 2 (volume.restrict (Set.Icc 0 T)))
private theorem momentFunctional_apply {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (lam : ℤ × ℤ → ℝ) {s : ℝ} (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T)
    (k : ℤ × ℤ) (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    momentFunctional hg₁ hg₂ lam hs T k h = ∫ t in (0 : ℝ)..T,
      ⟪Complex.exp (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ)) • psiMode 0 k,
        inclusion hs (stripOpG hg₁ hg₂ s (h t))⟫_ℂ := by
  let Lk := (innerSL ℂ (psiMode 0 k)).comp ((inclusion hs).comp (stripOpG hg₁ hg₂ s))
  change ⟪(memLp_momentExp lam T k).toLp _, Lk.compLpL 2 (volume.restrict (Set.Icc 0 T)) h⟫_ℂ = _
  rw [L2.inner_def, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_momentExp lam T k).coeFn_toLp, Lk.coeFn_compLp h] with t ht1 ht2
  change ⟪((memLp_momentExp lam T k).toLp _) t, (Lk.compLp h) t⟫_ℂ = _
  rw [ht1, ht2, RCLike.inner_apply, inner_smul_left]
  simp only [Lk, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; ring
private theorem momentFunctional_modeSpaceTimeControl {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (k j : ℤ × ℤ) (c : ℂ) : momentFunctional hg₁ hg₂ lam hs T k
      (modeSpaceTimeControl s (extendedBiorthogonalFamily hT hγ hγ' j) j c) =
      c * Complex.exp (Complex.I * (lam k : ℂ) * (T : ℂ)) * (if lam k = lam j then 1 else 0) *
        (fourierCoeff (fun y ↦ (g₂ y : ℂ)) (k.2 - j.2) * matrixEntryM1 j.1 k.1 +
          fourierCoeff (fun x ↦ (g₁ x : ℂ)) (k.1 - j.1) * matrixEntryM2 j.2 k.2) := by
  let qj := extendedBiorthogonalFamily hT hγ hγ' j
  rw [momentFunctional_apply hg₁ hg₂ lam hs hT, intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ⟪Complex.exp (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ)) • psiMode 0 k,
          inclusion hs (stripOpG hg₁ hg₂ s (modeSpaceTimeControl s qj j c t))⟫_ℂ =
        (c * Complex.exp (Complex.I * (lam k : ℂ) * (T : ℂ)) *
          (fourierCoeff (fun y ↦ (g₂ y : ℂ)) (k.2 - j.2) * matrixEntryM1 j.1 k.1 +
            fourierCoeff (fun x ↦ (g₁ x : ℂ)) (k.1 - j.1) * matrixEntryM2 j.2 k.2)) *
          (Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) * starRingEnd ℂ (qj t)) := by
    filter_upwards [coeFn_modeSpaceTimeControl s qj j c] with t ht
    rw [ht, map_smul, map_smul, inclusion_stripOpG, inclusion_psiMode, inner_smul_left,
      inner_smul_right, inner_psiMode_stripOpG, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ)) =
        Complex.I * (lam k : ℂ) * (T : ℂ) + (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
      rw [Complex.ofReal_sub]
      simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, neg_neg]; ring
    rw [hconj, Complex.exp_add]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT.le,
    extendedBiorthogonalFamily_intervalIntegral hT hγ hγ' k j]; ring
private theorem exp_neg_mul_exp_pos (ξ T : ℝ) :
    Complex.exp (-Complex.I * (ξ : ℂ) * (T : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (T : ℂ)) =
      1 := by
  rw [← Complex.exp_add, show -Complex.I * (ξ : ℂ) * (T : ℂ) +
    Complex.I * (ξ : ℂ) * (T : ℂ) = 0 by ring, Complex.exp_zero]
private theorem axis_moment_cancel (c : ℂ) (ξ T : ℝ) :
    ((2 * Real.pi) ^ 3 : ℂ) * c * Complex.exp (-Complex.I * (ξ : ℂ) * (T : ℂ)) *
      Complex.exp (Complex.I * (ξ : ℂ) * (T : ℂ)) *
      (1 / (2 * Real.pi) * (1 / (2 * Real.pi))) = (2 * Real.pi : ℂ) * c := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [mul_assoc (((2 * Real.pi) ^ 3 : ℂ) * c), exp_neg_mul_exp_pos ξ T, mul_one]; field_simp

/-- Exact steering from `0` to any zero-mean target `w ∈ H_p^s(𝕋²)` (`ŵ(0, 0) = 0`) by
`momentZeroInitSteeringH2` under `(H2)`. -/
theorem mildEvolution_momentZeroInitSteeringH2 {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} (hlam : IsHypH2 lam) {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (hs : 0 ≤ s) {w : TorusSobolev2 s} (hw : w.coeff (0, 0) = 0) :
    Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s)
      (stripOpG hg₁ hg₂ s) 0 (momentZeroInitSteeringH2 hg₁ hT hγ hγ' s w) T = w := by
  let h := momentZeroInitSteeringH2 hg₁ hT hγ hγ' s w
  rw [momentEquation_phaseGroup lam hs (stripOpG hg₁ hg₂ s) hT (Lp.memLp h) w]; intro ⟨k₁, k₂⟩
  rw [← momentFunctional_apply hg₁ hg₂ lam hs hT (k₁, k₂) h,
    ← ((hasSum_momentZeroInitSteeringH2 hg₁ hT hγ hγ' s w).mapL
      (momentFunctional hg₁ hg₂ lam hs T (k₁, k₂))).tsum_eq]
  simp only [momentFunctional_modeSpaceTimeControl]
  by_cases hk₁ : k₁ = 0
  · subst hk₁; by_cases hk₂ : k₂ = 0
    · subst hk₂; rw [hw, mul_zero]
      exact (tsum_congr fun j ↦ by
        simp [(matrixEntry_properties.1 j.1).1, (matrixEntry_properties.1 j.2).2]).trans tsum_zero
    · rw [tsum_eq_single (0, k₂) fun j hj ↦ ?_]
      · simp only [↓reduceIte, mul_one, (matrixEntry_properties.1 0).1, mul_zero, zero_add,
          sub_self, hg₁.fourierCoeff_zero, matrixEntryM2_eq_ite, hk₂, ne_eq, not_false_eq_true,
          and_self, controlModeCoeffH2_fst_zero g₁ lam T w hk₂]
        exact axis_moment_cancel (w.coeff (0, k₂)) (lam (0, k₂)) T
      · rw [(matrixEntry_properties.1 j.1).1, mul_zero, zero_add, matrixEntryM2_eq_ite]
        by_cases hj2 : j.2 ≠ 0 ∧ k₂ = j.2
        · have hj_eq : j = (j.1, k₂) := Prod.ext rfl hj2.2.symm
          have hj1_ne : j.1 ≠ 0 := fun hj1 ↦ hj (hj_eq.trans (Prod.ext hj1 rfl))
          have hlam_ne : lam (0, k₂) ≠ lam j := fun heq ↦ by
            rw [hj_eq] at heq
            rcases (hlam.eq_iff_of_snd_ne_zero 0 hk₂ j.1).1 heq.symm with h0 | h0 <;>
              exact hj1_ne (by omega)
          simp [hlam_ne]
        · simp [hj2]
  · by_cases hk₂ : k₂ = 0
    · subst hk₂; rw [tsum_eq_single (k₁, 0) fun j hj ↦ ?_]
      · simp only [↓reduceIte, mul_one, (matrixEntry_properties.1 0).2, mul_zero, add_zero,
          sub_self, hg₂.fourierCoeff_zero, matrixEntryM1_eq_ite, hk₁, ne_eq, not_false_eq_true,
          and_self, controlModeCoeffH2_snd_zero g₁ lam T w hk₁]
        exact axis_moment_cancel (w.coeff (k₁, 0)) (lam (k₁, 0)) T
      · rw [(matrixEntry_properties.1 j.2).2, mul_zero, add_zero, matrixEntryM1_eq_ite]
        by_cases hj1 : j.1 ≠ 0 ∧ k₁ = j.1
        · have hj_eq : j = (k₁, j.2) := Prod.ext hj1.2.symm rfl
          have hj2_ne : j.2 ≠ 0 := fun hj2 ↦ hj (hj_eq.trans (Prod.ext rfl hj2))
          have hlam_ne : lam (k₁, 0) ≠ lam j := fun heq ↦ by
            rw [hj_eq] at heq; exact hj2_ne ((hlam.eq_iff_of_fst_ne_zero hk₁ 0 j.2).1 heq.symm)
          simp [hlam_ne]
        · simp [hj1]
    · have hpair_ne : (k₁, k₂) ≠ (-k₁, k₂) := fun heq ↦ hk₁ (by
        have := (Prod.ext_iff.1 heq).1; omega)
      let S : Finset (ℤ × ℤ) := {(k₁, k₂), (-k₁, k₂)}
      rw [tsum_eq_sum (s := S) fun j hj ↦ ?_]
      · rw [Finset.sum_pair hpair_ne]
        have hlam_neg : lam (k₁, k₂) = lam (-k₁, k₂) := (hlam.even_fst k₁ k₂).symm
        have hm1_neg : matrixEntryM1 (-k₁) k₁ = 0 := by
          rw [matrixEntryM1_eq_ite, ite_eq_right_iff.2 fun h ↦ (hk₁ (by omega)).elim]
        simp only [↓reduceIte, hlam_neg, mul_one, sub_self, show k₁ - -k₁ = 2 * k₁ by ring,
          hg₁.fourierCoeff_zero, hg₂.fourierCoeff_zero, hm1_neg, matrixEntryM1_eq_ite,
          matrixEntryM2_eq_ite, hk₁, hk₂, ne_eq, not_false_eq_true, and_self, mul_zero, zero_add]
        have hsys := (controlModeCoeffH2_coupled_system hg₁ lam T w hk₁ hk₂).1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        have hlin : controlModeCoeffH2 g₁ lam T w (k₁, k₂) *
              Complex.exp (Complex.I * (lam (-k₁, k₂) : ℂ) * (T : ℂ)) *
              (1 / (2 * Real.pi) * (1 / (2 * Real.pi)) + 1 / (2 * Real.pi) * (1 / (2 * Real.pi))) +
            controlModeCoeffH2 g₁ lam T w (-k₁, k₂) *
              Complex.exp (Complex.I * (lam (-k₁, k₂) : ℂ) * (T : ℂ)) *
              (fourierCoeff (fun x ↦ (g₁ x : ℂ)) (2 * k₁) * (1 / (2 * Real.pi))) =
            Complex.exp (Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) * (1 / (2 * Real.pi)) *
              ((1 / Real.pi : ℂ) * controlModeCoeffH2 g₁ lam T w (k₁, k₂) +
                fourierCoeff (fun x ↦ (g₁ x : ℂ)) (2 * k₁) *
                  controlModeCoeffH2 g₁ lam T w (-k₁, k₂)) := by rw [← hlam_neg]; field_simp; ring
        rw [hlin, hsys, show Complex.exp (Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) *
            (1 / (2 * Real.pi)) * (((2 * Real.pi) ^ 2 : ℂ) *
              Complex.exp (-Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) * w.coeff (k₁, k₂)) =
          (1 / (2 * Real.pi)) * ((2 * Real.pi) ^ 2 : ℂ) *
            (Complex.exp (-Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ)) *
              Complex.exp (Complex.I * (lam (k₁, k₂) : ℂ) * (T : ℂ))) * w.coeff (k₁, k₂) by ring,
          exp_neg_mul_exp_pos, mul_one]; field_simp
      · have hj_ne1 : j ≠ (k₁, k₂) := fun h ↦ hj (by simp [S, h])
        have hj_ne2 : j ≠ (-k₁, k₂) := fun h ↦ hj (by simp [S, h])
        by_cases hlam_eq : lam (k₁, k₂) = lam j
        · have hm10 : matrixEntryM1 j.1 k₁ = 0 := by
            rw [matrixEntryM1_eq_ite, ite_eq_right_iff]; rintro ⟨_, heq⟩
            have hj_eq : j = (k₁, j.2) := Prod.ext heq.symm rfl
            exact (hj_ne1 (hj_eq.trans (Prod.ext rfl ((hlam.eq_iff_of_fst_ne_zero hk₁ k₂ j.2).1
              (by rw [← hj_eq]; exact hlam_eq.symm))))).elim
          have hm20 : matrixEntryM2 j.2 k₂ = 0 := by
            rw [matrixEntryM2_eq_ite, ite_eq_right_iff]; rintro ⟨_, heq⟩
            have hj_eq : j = (j.1, k₂) := Prod.ext rfl heq.symm
            rcases (hlam.eq_iff_of_snd_ne_zero k₁ hk₂ j.1).1
              (by rw [← hj_eq]; exact hlam_eq.symm) with hj1 | hj1
            · exact (hj_ne1 (hj_eq.trans (Prod.ext hj1 rfl))).elim
            · exact (hj_ne2 (hj_eq.trans (Prod.ext hj1 rfl))).elim
          simp [hm10, hm20]
        · simp [hlam_eq]

/-! ### 5. Full Two-Endpoint Steering Operators & Coordinate-Swap Symmetry (`(H2)` & `(H3)`) -/

/-- Bounded linear steering operator `Φ` under `(H2)` sending `(u₀, u₁)` to `h(u₁ - U(T) u₀)`. -/
def momentSteeringOpH2 {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) {lam : ℤ × ℤ → ℝ} {T : ℝ}
    (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) (s : ℝ) :
    TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  let H := TorusSobolev2 s
  (momentZeroInitSteeringH2 hg₁ hT hγ hγ' s).comp (ContinuousLinearMap.snd ℂ H H -
    ((phaseGroup lam s).unitaryCLM (isUnitary_phaseGroup lam s) T).comp
      (ContinuousLinearMap.fst ℂ H H))
theorem momentSteeringOpH2_apply {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) {lam : ℤ × ℤ → ℝ}
    {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (u₀ u₁ : TorusSobolev2 s) :
    momentSteeringOpH2 hg₁ hT hγ hγ' s (u₀, u₁) = momentZeroInitSteeringH2 hg₁ hT hγ hγ' s
      (u₁ - (phaseGroup lam s).unitaryCLM (isUnitary_phaseGroup lam s) T u₀) := by rfl
theorem mildEvolution_momentSteeringOpH2 {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} (hlam : IsHypH2 lam) {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (hs : 0 ≤ s) {u₀ u₁ : TorusSobolev2 s} (hmean : u₀.coeff (0, 0) = u₁.coeff (0, 0)) :
    Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s)
      (stripOpG hg₁ hg₂ s) u₀ (momentSteeringOpH2 hg₁ hT hγ hγ' s (u₀, u₁)) T = u₁ := by
  rw [Semigroups.mildEvolution_eq_add_zero_init, momentSteeringOpH2_apply,
    mildEvolution_momentZeroInitSteeringH2 hg₁ hg₂ hlam hT hγ hγ' s hs
      (by simp [hlam.zero_zero, hmean]), add_sub_cancel]
theorem exists_norm_momentSteeringOpH2_le {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (s : ℝ) (u₀ u₁ : TorusSobolev2 s),
      ‖momentSteeringOpH2 hg₁ hT hγ hγ' s (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  obtain ⟨ν₀, hν₀, hbound⟩ := exists_norm_momentZeroInitSteeringH2_le hT hγ hγ'
  refine ⟨ν₀, hν₀, fun hg₁ s u₀ u₁ ↦ ?_⟩; rw [momentSteeringOpH2_apply]
  exact (hbound hg₁ s _).trans ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) hν₀.le).trans_eq
    (by rw [(phaseGroup lam s).norm_unitaryCLM_apply, add_comm]))

/-- Coordinate-swap operator lifted to `L²([0, T]; H_p^s(𝕋²))`. -/
def swapLpCLM (s : ℝ) (T : ℝ) :
    Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  ((swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap).compLpL 2
    (volume.restrict (Set.Icc 0 T))
theorem coeFn_swapLpCLM (s : ℝ) (T : ℝ)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), swapLpCLM s T h t = swapSobolev s (h t) :=
  ((swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap).coeFn_compLp h
@[simp, grind =] theorem norm_swapLpCLM_apply (s : ℝ) (T : ℝ)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) : ‖swapLpCLM s T h‖ = ‖h‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
  have hre (x : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
      ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]
  rw [hre, hre, L2.inner_def, L2.inner_def]
  exact integral_congr_ae ((coeFn_swapLpCLM s T h).mono fun t ht ↦ by
    dsimp only; rw [ht, LinearIsometryEquiv.inner_map_map])

/-- Bounded linear zero-initial-state steering operator `w ↦ h` under `(H3)` via coordinate swap. -/
def momentZeroInitSteeringH3 {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ}
    {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) (s : ℝ) :
    TorusSobolev2 s →L[ℂ] Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  (swapLpCLM s T).comp ((momentZeroInitSteeringH2 hg₂ hT (by rwa [eigenvalueGap_swap])
    (by rwa [asymptoticEigenvalueGap_swap]) s).comp
      (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap)
/-- Bounded linear two-endpoint steering operator `Φ` under `(H3)`. -/
def momentSteeringOpH3 {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} {T : ℝ}
    (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) (s : ℝ) :
    TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) :=
  let H := TorusSobolev2 s
  (momentZeroInitSteeringH3 hg₂ hT hγ hγ' s).comp (ContinuousLinearMap.snd ℂ H H -
    ((phaseGroup lam s).unitaryCLM (isUnitary_phaseGroup lam s) T).comp
      (ContinuousLinearMap.fst ℂ H H))
theorem momentSteeringOpH3_apply {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ}
    {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (u₀ u₁ : TorusSobolev2 s) :
    momentSteeringOpH3 hg₂ hT hγ hγ' s (u₀, u₁) = momentZeroInitSteeringH3 hg₂ hT hγ hγ' s
      (u₁ - (phaseGroup lam s).unitaryCLM (isUnitary_phaseGroup lam s) T u₀) := by rfl

/-- Exact steering from `0` to `w` (`ŵ(0, 0) = 0`) by `momentZeroInitSteeringH3` under `(H3)`. -/
theorem mildEvolution_momentZeroInitSteeringH3 {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} (hlam : IsHypH3 lam) {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (hs : 0 ≤ s) {w : TorusSobolev2 s} (hw : w.coeff (0, 0) = 0) :
    Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s)
      (stripOpG hg₁ hg₂ s) 0 (momentZeroInitSteeringH3 hg₂ hT hγ hγ' s w) T = w := by
  let lamSw : ℤ × ℤ → ℝ := fun k ↦ lam k.swap
  have hγSw : 0 < eigenvalueGap lamSw := by rwa [eigenvalueGap_swap]
  have hγ'Sw : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lamSw * ENNReal.ofReal T := by
    rwa [asymptoticEigenvalueGap_swap]
  let hSw := momentZeroInitSteeringH2 hg₂ hT hγSw hγ'Sw s (swapSobolev s w)
  let h := swapLpCLM s T hSw
  change Semigroups.mildEvolution _ _ _ 0 h T = w; apply (swapSobolev s).injective
  have hint := intervalIntegrable_phaseGroup_apply lam s (stripOpG hg₁ hg₂ s) ⟨hT.le, le_rfl⟩
    (Lp.memLp h) T
  let swCLM := (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap
  have hswap_lhs : swapSobolev s (Semigroups.mildEvolution (phaseGroup lam s)
      (isUnitary_phaseGroup lam s) (stripOpG hg₁ hg₂ s) 0 h T) =
      Semigroups.mildEvolution (phaseGroup lamSw s) (isUnitary_phaseGroup lamSw s)
        (stripOpG hg₂ hg₁ s) 0 hSw T := by
    simp only [Semigroups.mildEvolution_apply, map_zero, zero_add]
    change swCLM (∫ τ in (0 : ℝ)..T, _) = _
    rw [← swCLM.intervalIntegral_comp_comm hint, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ((coeFn_swapLpCLM s T hSw).mono fun τ hτ ↦ ?_)
    change swapSobolev s (phaseGroup lam s (T - τ) (stripOpG hg₁ hg₂ s (h τ))) =
      phaseGroup lamSw s (T - τ) (stripOpG hg₂ hg₁ s (hSw τ))
    rw [hτ, swapSobolev_phaseGroup, swapSobolev_stripOpG, swapSobolev_involutive]
  rw [hswap_lhs]
  exact mildEvolution_momentZeroInitSteeringH2 hg₂ hg₁ ((isHypH2_swap_iff lam).2 hlam) hT hγSw
    hγ'Sw s hs (by simp [hw])
theorem mildEvolution_momentSteeringOpH3 {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) {lam : ℤ × ℤ → ℝ} (hlam : IsHypH3 lam) {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (s : ℝ) (hs : 0 ≤ s) {u₀ u₁ : TorusSobolev2 s} (hmean : u₀.coeff (0, 0) = u₁.coeff (0, 0)) :
    Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s)
      (stripOpG hg₁ hg₂ s) u₀ (momentSteeringOpH3 hg₂ hT hγ hγ' s (u₀, u₁)) T = u₁ := by
  rw [Semigroups.mildEvolution_eq_add_zero_init, momentSteeringOpH3_apply,
    mildEvolution_momentZeroInitSteeringH3 hg₁ hg₂ hlam hT hγ hγ' s hs
      (by simp [hlam.zero_zero, hmean]), add_sub_cancel]
theorem exists_norm_momentSteeringOpH3_le {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ) (u₀ u₁ : TorusSobolev2 s),
      ‖momentSteeringOpH3 hg₂ hT hγ hγ' s (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  have hγSw : 0 < eigenvalueGap (fun k : ℤ × ℤ ↦ lam k.swap) := by rwa [eigenvalueGap_swap]
  have hγ'Sw : ENNReal.ofReal (2 * Real.pi) <
      asymptoticEigenvalueGap (fun k : ℤ × ℤ ↦ lam k.swap) * ENNReal.ofReal T := by
    rwa [asymptoticEigenvalueGap_swap]
  obtain ⟨ν₀, hν₀, hbound⟩ := exists_norm_momentZeroInitSteeringH2_le hT hγSw hγ'Sw
  refine ⟨ν₀, hν₀, fun hg₂ s u₀ u₁ ↦ ?_⟩; rw [momentSteeringOpH3_apply]
  let w := u₁ - (phaseGroup lam s).unitaryCLM (isUnitary_phaseGroup lam s) T u₀
  change ‖swapLpCLM s T (momentZeroInitSteeringH2 hg₂ hT hγSw hγ'Sw s (swapSobolev s w))‖ ≤ _
  rw [norm_swapLpCLM_apply]
  exact ((hbound hg₂ s (swapSobolev s w)).trans_eq (by rw [LinearIsometryEquiv.norm_map])).trans
    ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) hν₀.le).trans_eq
      (by rw [(phaseGroup lam s).norm_unitaryCLM_apply, add_comm]))

/-! ### 6. Main Exact Controllability Theorems (Theorem 1.1 & Theorem 1.2) -/

theorem controlledEvolution_eq_mildEvolution_phaseGroup {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    (u₀ : TorusSobolev2 s) (h : ℝ → TorusSobolev2 s) (t : ℝ) :
    controlledEvolution hg₁ hg₂ b s u₀ h t =
      Semigroups.mildEvolution (phaseGroup (dispersionEigenvalue b) s)
        (isUnitary_phaseGroup (dispersionEigenvalue b) s) (stripOpG hg₁ hg₂ s) u₀ h t := by
  simp only [controlledEvolution_def, dispersiveGroup_def]

/-- **Theorem 1.1** (`\label{crtI}`, `L223–253`): Exact controllability of the 2D periodic linear
dispersive PDE `∂_t u = ∂_x L u + G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) under `(H1)`, `(H2)`, `γ > 0`, and
`T > 2π / γ'`, with control norm constant `ν > 0` independent of `g₂`, `u₀`, and `u₁`. -/
theorem exactControllability_H2 {b : ℤ × ℤ → ℝ} {r : ℝ} (hb : IsOrderMultiplier b r)
    (hH2 : HypH2 b) (hγ : 0 < eigenvalueGap (dispersionEigenvalue b))
    {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    let hinc : s - r ≤ s := by linarith [hb.one_le_order]
    ∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁ hg₂ b s u₀ h
        ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        (∀ t ∈ Set.Icc 0 T, inclusion hinc (u t) = inclusion hinc u₀ +
          ∫ τ in (0 : ℝ)..t, (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) ∧
        (∀ v : ℝ → TorusSobolev2 s, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
          (∀ t ∈ Set.Icc 0 T, inclusion hinc (v t) = inclusion hinc u₀ +
            ∫ τ in (0 : ℝ)..t, (dxL b hb s (v τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) →
          ∀ t ∈ Set.Icc 0 T, v t = u t) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  intro hinc
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν, hν, hnorm⟩ := exists_norm_momentSteeringOpH2_le hT_pos hγ hγ'
  refine ⟨ν, hν, fun hg₂ u₀ u₁ hmean ↦ ?_⟩
  let h := momentSteeringOpH2 hg₁ hT_pos hγ hγ' s (u₀, u₁)
  obtain ⟨hcont, hu0, hpde, huniq⟩ := wellPosedness_controlled hg₁ hg₂ b hb s hT_pos u₀ h
  refine ⟨h, hcont, hu0, hpde, huniq, ?_, hnorm hg₁ s u₀ u₁⟩
  rw [controlledEvolution_eq_mildEvolution_phaseGroup]
  exact mildEvolution_momentSteeringOpH2 hg₁ hg₂ ((hypH2_def b).1 hH2) hT_pos hγ hγ' s hs hmean

/-- **Theorem 1.2** (`\label{crtI1}`, `L270–286`): Exact controllability of the 2D periodic linear
dispersive PDE `∂_t u = ∂_x L u + G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) under `(H1)`, `(H3)`, `γ > 0`, and
`T > 2π / γ'`, with control norm constant `ν > 0` independent of `g₁`, `u₀`, and `u₁`. -/
theorem exactControllability_H3 {b : ℤ × ℤ → ℝ} {r : ℝ} (hb : IsOrderMultiplier b r)
    (hH3 : HypH3 b) (hγ : 0 < eigenvalueGap (dispersionEigenvalue b))
    {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    let hinc : s - r ≤ s := by linarith [hb.one_le_order]
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁ hg₂ b s u₀ h
        ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
        (∀ t ∈ Set.Icc 0 T, inclusion hinc (u t) = inclusion hinc u₀ +
          ∫ τ in (0 : ℝ)..t, (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) ∧
        (∀ v : ℝ → TorusSobolev2 s, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
          (∀ t ∈ Set.Icc 0 T, inclusion hinc (v t) = inclusion hinc u₀ +
            ∫ τ in (0 : ℝ)..t, (dxL b hb s (v τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) →
          ∀ t ∈ Set.Icc 0 T, v t = u t) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  intro hinc
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν, hν, hnorm⟩ := exists_norm_momentSteeringOpH3_le hT_pos hγ hγ'
  refine ⟨ν, hν, fun hg₁ u₀ u₁ hmean ↦ ?_⟩
  let h := momentSteeringOpH3 hg₂ hT_pos hγ hγ' s (u₀, u₁)
  obtain ⟨hcont, hu0, hpde, huniq⟩ := wellPosedness_controlled hg₁ hg₂ b hb s hT_pos u₀ h
  refine ⟨h, hcont, hu0, hpde, huniq, ?_, hnorm hg₂ s u₀ u₁⟩
  rw [controlledEvolution_eq_mildEvolution_phaseGroup]
  exact mildEvolution_momentSteeringOpH3 hg₁ hg₂ ((hypH3_def b).1 hH3) hT_pos hγ hγ' s hs hmean

end Papers.arxiv_2210_09130
