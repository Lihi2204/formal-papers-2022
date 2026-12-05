module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v1, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_06753.SpectralAndGlobal

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polarity-Driven Laminar Patterns in a Lateral-Inhibition Hill Crosstalk Bilayer System

Formalizes the three-state two-channel (DIDO) Hill activation-repression input-output system
with diffusive and contact-mediated lateral-inhibition crosstalk, its reduced bilayer quotient
matrices, global existence and uniqueness of intracellular steady states and the homogeneous
steady state, Hurwitz stability and complex spectrum of the intracellular Jacobian, the transfer
Jacobian and checkerboard competitive sign pattern, the DIDO polarity instability inequality, and
contrasting laminar steady-state existence via one-dimensional best-response reduction and
equitable bilayer lifting. Benchmark Table 1 rational verifications and the sixty-cell bilayer
regimes live in `Papers.«arxiv-2209.06753».CrosstalkRegimes`.

## Main declarations

* `Papers.«arxiv-2209.06753».HillCrosstalkParams`, `HillCrosstalkParams.AllPos`, `hillAct`,
  `hillRep`, `hillActDeriv`, `hillRepDeriv`, `crosstalkIOSystem`, `crosstalkReducedW₁`,
  `crosstalkReducedW₂`.
* `Papers.«arxiv-2209.06753».crosstalkSteadyMap`, `crosstalkTransfer`, `crosstalkHSSScalar`,
  `crosstalkHSS`, `crosstalkHSSInput`, `crosstalkJacobianA`, `isHurwitzStable_crosstalkJacobianA`.
* `Papers.«arxiv-2209.06753».crosstalkJacobianB`, `crosstalkJacobianC`,
  `hasFDerivAt_crosstalkIOSystem_f_joint`, `hasFDerivAt_crosstalkIOSystem_h`,
  `hasFDerivAt_vectorField_crosstalkHSS`, `crosstalkTransferJacobian`,
  `hasFDerivAt_crosstalkTransfer`, `hasSignPatternS1_crosstalkTransferJacobian`,
  `det_crosstalkTransferJacobian`, `isHurwitzStable_modePencil_crosstalk_iff`,
  `exists_pos_eigenvalue_globalJacobian_crosstalk_bilayer`, `crosstalkBestResponse`,
  `exists_contrasting_laminar_steadyState_crosstalk`.

## Source correspondence

* `arXiv:2209.06753v1`, Sec. 3.2, Example 3.1 (`\label{example:laminar_existence}`, ll. 767–862).
-/

public section

namespace Papers.arxiv_2209_06753

open Asymptotics Filter Matrix Polynomial Set
open scoped Kronecker Matrix Topology

/-! ### 1. Hill activation-repression kinetics, DIDO crosstalk IO system, and quotient matrices -/

/-- Parameter tuple `(α₁, α₂, β₁, β₂, β₃, k₁, k₂, h₁, h₂, h₃)` for the three-state two-channel
Hill crosstalk input-output kinetics. -/
@[ext]
structure HillCrosstalkParams where
  /-- Half-saturation constant `α₁` of `f₁`. -/ α₁ : ℝ
  /-- Half-saturation constant `α₂` of `f₂`. -/ α₂ : ℝ
  /-- Repression strength `β₁` of `g₁`. -/ β₁ : ℝ
  /-- Repression strength `β₂` of `g₂`. -/ β₂ : ℝ
  /-- Repression strength `β₃` of `g₃`. -/ β₃ : ℝ
  /-- Hill exponent `k₁` of `f₁`. -/ k₁ : ℝ
  /-- Hill exponent `k₂` of `f₂`. -/ k₂ : ℝ
  /-- Hill exponent `h₁` of `g₁`. -/ h₁ : ℝ
  /-- Hill exponent `h₂` of `g₂`. -/ h₂ : ℝ
  /-- Hill exponent `h₃` of `g₃`. -/ h₃ : ℝ

/-- Strict positivity of all ten Hill crosstalk constants and exponents. -/
def HillCrosstalkParams.AllPos (p : HillCrosstalkParams) : Prop :=
  0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.β₃ ∧
    0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.h₁ ∧ 0 < p.h₂ ∧ 0 < p.h₃
theorem HillCrosstalkParams.allPos_def (p : HillCrosstalkParams) :
    p.AllPos ↔ 0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.β₃ ∧
      0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.h₁ ∧ 0 < p.h₂ ∧ 0 < p.h₃ := by rfl
@[simp] theorem HillCrosstalkParams.allPos_iff {p : HillCrosstalkParams} :
    p.AllPos ↔ 0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.β₃ ∧
      0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.h₁ ∧ 0 < p.h₂ ∧ 0 < p.h₃ := by rfl

/-- Nonnegative-clamped Hill activation function `x₊^k / (α + x₊^k)`. -/
noncomputable def hillAct (α k x : ℝ) : ℝ := (max x 0) ^ k / (α + (max x 0) ^ k)
theorem hillAct_def (α k : ℝ) :
    hillAct α k = fun x ↦ (max x 0) ^ k / (α + (max x 0) ^ k) := by rfl
theorem hillAct_apply (α k x : ℝ) : hillAct α k x = (max x 0) ^ k / (α + (max x 0) ^ k) := by rfl
@[simp] theorem hillAct_of_nonneg {x : ℝ} (hx : 0 ≤ x) (α k : ℝ) :
    hillAct α k x = x ^ k / (α + x ^ k) := by rw [hillAct_apply, max_eq_left hx]
theorem hillAct_of_nonpos {α k x : ℝ} (hk : 0 < k) (hx : x ≤ 0) : hillAct α k x = 0 := by
  rw [hillAct_apply, max_eq_right hx, Real.zero_rpow hk.ne', zero_div]
theorem hillAct_zero {α k : ℝ} (hk : 0 < k) : hillAct α k 0 = 0 := hillAct_of_nonpos hk le_rfl

/-- Nonnegative-clamped Hill repression function `1 / (1 + β * x₊^h)`. -/
noncomputable def hillRep (β h x : ℝ) : ℝ := 1 / (1 + β * (max x 0) ^ h)
theorem hillRep_def (β h : ℝ) : hillRep β h = fun x ↦ 1 / (1 + β * (max x 0) ^ h) := by rfl
theorem hillRep_apply (β h x : ℝ) : hillRep β h x = 1 / (1 + β * (max x 0) ^ h) := by rfl
@[simp] theorem hillRep_of_nonneg {x : ℝ} (hx : 0 ≤ x) (β h : ℝ) :
    hillRep β h x = 1 / (1 + β * x ^ h) := by rw [hillRep_apply, max_eq_left hx]
theorem hillRep_of_nonpos {β h x : ℝ} (hh : 0 < h) (hx : x ≤ 0) : hillRep β h x = 1 := by
  rw [hillRep_apply, max_eq_right hx, Real.zero_rpow hh.ne', mul_zero, add_zero, div_one]
theorem hillRep_zero {β h : ℝ} (hh : 0 < h) : hillRep β h 0 = 1 := hillRep_of_nonpos hh le_rfl

theorem hillAct_mem_Ioo {α k x : ℝ} (hα : 0 < α) (hk : 0 < k) (hx : 0 < x) :
    hillAct α k x ∈ Ioo (0 : ℝ) 1 := by
  rw [hillAct_of_nonneg hx.le]; have hp := Real.rpow_pos_of_pos hx k; have _ := hk
  exact ⟨div_pos hp (add_pos hα hp), (div_lt_one (add_pos hα hp)).mpr (by linarith)⟩
theorem hillRep_mem_Ioo {β h x : ℝ} (hβ : 0 < β) (hh : 0 < h) (hx : 0 < x) :
    hillRep β h x ∈ Ioo (0 : ℝ) 1 := by
  rw [hillRep_of_nonneg hx.le]; have hp := mul_pos hβ (Real.rpow_pos_of_pos hx h); have _ := hh
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
theorem hillAct_mem_Ico {α k : ℝ} (hα : 0 < α) (hk : 0 < k) (x : ℝ) :
    hillAct α k x ∈ Ico (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hillAct_of_nonpos hk hx]; exact ⟨le_rfl, zero_lt_one⟩
  · exact Ioo_subset_Ico_self (hillAct_mem_Ioo hα hk hx)
theorem hillRep_mem_Ioc {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (x : ℝ) :
    hillRep β h x ∈ Ioc (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hillRep_of_nonpos hh hx]; exact ⟨zero_lt_one, le_rfl⟩
  · exact Ioo_subset_Ioc_self (hillRep_mem_Ioo hβ hh hx)

theorem strictMonoOn_hillAct {α k : ℝ} (hα : 0 < α) (hk : 0 < k) :
    StrictMonoOn (hillAct α k) (Ici 0) := fun x hx y hy hxy ↦ by
  rw [hillAct_of_nonneg hx, hillAct_of_nonneg hy]
  have hxk := Real.rpow_nonneg hx k; have hyk := Real.rpow_pos_of_pos (lt_of_le_of_lt hx hxy) k
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [Real.rpow_lt_rpow hx hxy hk]
theorem strictAntiOn_hillRep {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    StrictAntiOn (hillRep β h) (Ici 0) := fun x hx y hy hxy ↦ by
  rw [hillRep_of_nonneg hx, hillRep_of_nonneg hy]
  have hxh := Real.rpow_nonneg hx h; have hlt := Real.rpow_lt_rpow hx hxy hh
  exact one_div_lt_one_div_of_lt (by nlinarith) (by nlinarith)
theorem monotone_hillAct {α k : ℝ} (hα : 0 < α) (hk : 0 < k) : Monotone (hillAct α k) :=
  fun x y hxy ↦ by
    simpa [hillAct_apply] using (strictMonoOn_hillAct hα hk).monotoneOn
      (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
theorem antitone_hillRep {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) : Antitone (hillRep β h) :=
  fun x y hxy ↦ by
    simpa [hillRep_apply] using (strictAntiOn_hillRep hβ hh).antitoneOn
      (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
theorem continuous_hillAct {α k : ℝ} (hα : 0 < α) (hk : 0 < k) : Continuous (hillAct α k) := by
  rw [hillAct_def]; have hp : Continuous fun x : ℝ ↦ (max x 0) ^ k :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hk.le
  exact hp.div (continuous_const.add hp) fun x ↦
    (add_pos_of_pos_of_nonneg hα (Real.rpow_nonneg (le_max_right x 0) k)).ne'
theorem continuous_hillRep {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) : Continuous (hillRep β h) := by
  rw [hillRep_def]; have hp : Continuous fun x : ℝ ↦ (max x 0) ^ h :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hh.le
  exact continuous_const.div (continuous_const.add (continuous_const.mul hp)) fun x ↦ by
    have := mul_nonneg hβ.le (Real.rpow_nonneg (le_max_right x 0) h); linarith

/-- Analytic derivative `α * k * x^(k - 1) / (α + x^k)^2` of `hillAct` on `(0, ∞)`. -/
noncomputable def hillActDeriv (α k x : ℝ) : ℝ := α * k * x ^ (k - 1) / (α + x ^ k) ^ 2
theorem hillActDeriv_def (α k x : ℝ) :
    hillActDeriv α k x = α * k * x ^ (k - 1) / (α + x ^ k) ^ 2 := by rfl

/-- Analytic derivative `-β * h * x^(h - 1) / (1 + β * x^h)^2` of `hillRep` on `(0, ∞)`. -/
noncomputable def hillRepDeriv (β h x : ℝ) : ℝ := -β * h * x ^ (h - 1) / (1 + β * x ^ h) ^ 2
theorem hillRepDeriv_def (β h x : ℝ) :
    hillRepDeriv β h x = -β * h * x ^ (h - 1) / (1 + β * x ^ h) ^ 2 := by rfl

theorem hasDerivAt_hillAct {α k x : ℝ} (hα : 0 < α) (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (hillAct α k) (α * k * x ^ (k - 1) / (α + x ^ k) ^ 2) x := by
  have _ := hk; have hr := Real.hasDerivAt_rpow_const (x := x) (p := k) (Or.inl hx.ne')
  have hdiv := hr.div (hr.const_add α) (add_pos hα (Real.rpow_pos_of_pos hx k)).ne'
  have heq : (fun y : ℝ ↦ y ^ k / (α + y ^ k)) =ᶠ[𝓝 x] hillAct α k := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hillAct_of_nonneg hy.le α k).symm
  convert hdiv.congr_of_eventuallyEq heq.symm using 1; ring
theorem hasDerivAt_hillAct_eq {α k x : ℝ} (hα : 0 < α) (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (hillAct α k) (hillActDeriv α k x) x := hasDerivAt_hillAct hα hk hx
theorem hillActDeriv_pos {α k x : ℝ} (hα : 0 < α) (hk : 0 < k) (hx : 0 < x) :
    0 < hillActDeriv α k x :=
  div_pos (mul_pos (mul_pos hα hk) (Real.rpow_pos_of_pos hx (k - 1)))
    (sq_pos_of_pos (add_pos hα (Real.rpow_pos_of_pos hx k)))

theorem hasDerivAt_hillRep {β h x : ℝ} (hβ : 0 < β) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (hillRep β h) (-β * h * x ^ (h - 1) / (1 + β * x ^ h) ^ 2) x := by
  have _ := hh
  have hr := (Real.hasDerivAt_rpow_const (x := x) (p := h) (Or.inl hx.ne')).const_mul β
  have hdiv := (hasDerivAt_const x (1 : ℝ)).div (hr.const_add 1)
    (add_pos one_pos (mul_pos hβ (Real.rpow_pos_of_pos hx h))).ne'
  have heq : (fun y : ℝ ↦ 1 / (1 + β * y ^ h)) =ᶠ[𝓝 x] hillRep β h := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hillRep_of_nonneg hy.le β h).symm
  convert hdiv.congr_of_eventuallyEq heq.symm using 1; ring
theorem hasDerivAt_hillRep_eq {β h x : ℝ} (hβ : 0 < β) (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (hillRep β h) (hillRepDeriv β h x) x := hasDerivAt_hillRep hβ hh hx
theorem hillRepDeriv_neg {β h x : ℝ} (hβ : 0 < β) (hh : 0 < h) (hx : 0 < x) :
    hillRepDeriv β h x < 0 := by
  rw [hillRepDeriv_def]; have := mul_pos (mul_pos hβ hh) (Real.rpow_pos_of_pos hx (h - 1))
  exact div_neg_of_neg_of_pos (by linarith)
    (sq_pos_of_pos (add_pos one_pos (mul_pos hβ (Real.rpow_pos_of_pos hx h))))
/-- Three-state two-channel lateral-inhibition Hill crosstalk `IOSystem (Fin 3) (Fin 2)`. -/
noncomputable def crosstalkIOSystem (p : HillCrosstalkParams) : IOSystem (Fin 3) (Fin 2) where
  f x u := ![hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillAct p.α₁ p.k₁ (u 1) - x 0,
    hillAct p.α₂ p.k₂ (x 0) - x 1, hillRep p.β₃ p.h₃ (x 0) - x 2]
  h x := ![x 1, x 2]
theorem crosstalkIOSystem_f (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (crosstalkIOSystem p).f x u =
      ![hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillAct p.α₁ p.k₁ (u 1) - x 0,
        hillAct p.α₂ p.k₂ (x 0) - x 1, hillRep p.β₃ p.h₃ (x 0) - x 2] := by rfl
@[simp] theorem crosstalkIOSystem_f_zero (p : HillCrosstalkParams) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) : (crosstalkIOSystem p).f x u 0 =
      hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillAct p.α₁ p.k₁ (u 1) - x 0 := by rfl
@[simp] theorem crosstalkIOSystem_f_one (p : HillCrosstalkParams) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) : (crosstalkIOSystem p).f x u 1 = hillAct p.α₂ p.k₂ (x 0) - x 1 := by rfl
@[simp] theorem crosstalkIOSystem_f_two (p : HillCrosstalkParams) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) : (crosstalkIOSystem p).f x u 2 = hillRep p.β₃ p.h₃ (x 0) - x 2 := by rfl
@[simp] theorem crosstalkIOSystem_h (p : HillCrosstalkParams) (x : Fin 3 → ℝ) :
    (crosstalkIOSystem p).h x = ![x 1, x 2] := by rfl
/-- Reduced `2 × 2` bilayer quotient matrix for short-range diffusion (`n₁ = 2, n₂ = 4`). -/
noncomputable def crosstalkReducedW₁ (w₁ w₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  reducedBilayerMatrix (polarityFraction 2 4 w₁ w₂) (polarityFraction 2 4 w₁ w₂)
theorem crosstalkReducedW₁_def (w₁ w₂ : ℝ) : crosstalkReducedW₁ w₁ w₂ =
    reducedBilayerMatrix (polarityFraction 2 4 w₁ w₂) (polarityFraction 2 4 w₁ w₂) := by rfl
/-- Reduced `2 × 2` bilayer quotient matrix for contact-mediated signalling (`n₁ = 2, n₂ = 2`). -/
noncomputable def crosstalkReducedW₂ (w₁ w₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  reducedBilayerMatrix (polarityFraction 2 2 w₁ w₂) (polarityFraction 2 2 w₁ w₂)
theorem crosstalkReducedW₂_def (w₁ w₂ : ℝ) : crosstalkReducedW₂ w₁ w₂ =
    reducedBilayerMatrix (polarityFraction 2 2 w₁ w₂) (polarityFraction 2 2 w₁ w₂) := by rfl
theorem polarityFraction_two_four (w₁ w₂ : ℝ) :
    polarityFraction 2 4 w₁ w₂ = w₁ / (w₁ + 2 * w₂) := by
  rw [polarityFraction_def]; push_cast
  rw [show 2 * w₁ + 4 * w₂ = 2 * (w₁ + 2 * w₂) by ring, mul_div_mul_left _ _ two_ne_zero]
theorem polarityFraction_two_two (w₁ w₂ : ℝ) : polarityFraction 2 2 w₁ w₂ = w₁ / (w₁ + w₂) := by
  rw [polarityFraction_def]; push_cast
  rw [show 2 * w₁ + 2 * w₂ = 2 * (w₁ + w₂) by ring, mul_div_mul_left _ _ two_ne_zero]
theorem laminarEigenvalue_polarityFraction_two_four {w₁ w₂ : ℝ} (hw : w₁ + 2 * w₂ ≠ 0) :
    laminarEigenvalue (polarityFraction 2 4 w₁ w₂) (polarityFraction 2 4 w₁ w₂) =
      (w₁ - 2 * w₂) / (w₁ + 2 * w₂) := by
  rw [laminarEigenvalue_def, polarityFraction_two_four]; field_simp [hw]; ring
theorem laminarEigenvalue_polarityFraction_two_two {w₁ w₂ : ℝ} (hw : w₁ + w₂ ≠ 0) :
    laminarEigenvalue (polarityFraction 2 2 w₁ w₂) (polarityFraction 2 2 w₁ w₂) =
      (w₁ - w₂) / (w₁ + w₂) := by
  rw [laminarEigenvalue_def, polarityFraction_two_two]; field_simp [hw]; ring
theorem two_mul_polarityFraction_two_four_sub_one_nonpos_iff {w₁ w₂ : ℝ} (hd : 0 < w₁ + 2 * w₂) :
    2 * polarityFraction 2 4 w₁ w₂ - 1 ≤ 0 ↔ w₁ ≤ 2 * w₂ := by
  rw [two_mul_polarityFraction_sub_one_nonpos_iff (by push_cast; linarith)]; push_cast
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem two_mul_polarityFraction_two_two_sub_one_nonpos_iff {w₁ w₂ : ℝ} (hd : 0 < w₁ + w₂) :
    2 * polarityFraction 2 2 w₁ w₂ - 1 ≤ 0 ↔ w₁ ≤ w₂ := by
  rw [two_mul_polarityFraction_sub_one_nonpos_iff (by push_cast; linarith)]; push_cast
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Unique intracellular branch, unique HSS, and Hurwitz-stable intracellular Jacobian -/

private lemma prod_three_mem_Icc {a b c : ℝ} (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1)
    (hc : c ∈ Ico 0 1) : a * b * c ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (mul_nonneg ha.1.le hb.1.le) hc.1, by
    have hab : a * b ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [hc.1, hc.2, mul_pos ha.1 hb.1]⟩
private lemma prod_three_mem_Ioo {a b c : ℝ} (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1)
    (hc : c ∈ Ioo 0 1) : a * b * c ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos (mul_pos ha.1 hb.1) hc.1, by
    have hab : a * b ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [hc.1, hc.2, mul_pos ha.1 hb.1]⟩
private lemma existsUnique_antitone_fixedPt {φ : ℝ → ℝ} (hc : Continuous φ) (ha : Antitone φ)
    (h0 : 0 ≤ φ 0) (h1 : φ 1 < 1) : ∃! s : ℝ, φ s - s = 0 := by
  let F : ℝ → ℝ := fun s ↦ φ s - s
  have hF_anti : StrictAnti F := fun _ _ hxy ↦ by dsimp [F]; linarith [ha hxy.le]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' zero_le_one (hc.sub continuous_id).continuousOn
    (⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩ : (0 : ℝ) ∈ Icc (F 1) (F 0))
  exact ⟨s, hs, fun t ht ↦ hF_anti.injective (ht.trans hs.symm)⟩

theorem existsUnique_crosstalkSteadyScalar {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) :
    ∃! s : ℝ, hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ s) *
      hillAct p.α₁ p.k₁ (u 1) - s = 0 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, _, hk₁, hk₂, hh₁, hh₂, _⟩ := hp
  let c : ℝ := hillRep p.β₁ p.h₁ (u 0) * hillAct p.α₁ p.k₁ (u 1)
  have hc : c ∈ Ico (0 : ℝ) 1 := by
    have hg₁ := hillRep_mem_Ioc hβ₁ hh₁ (u 0); have hf₁ := hillAct_mem_Ico hα₁ hk₁ (u 1)
    exact ⟨mul_nonneg hg₁.1.le hf₁.1, by nlinarith [hg₁.1, hg₁.2, hf₁.1, hf₁.2]⟩
  have hg₂ := hillRep_mem_Ioc hβ₂ hh₂ (hillAct p.α₂ p.k₂ 1)
  simp_rw [show ∀ s, hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ s) *
    hillAct p.α₁ p.k₁ (u 1) - s = c * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ s) - s
    from fun _ ↦ by dsimp [c]; ring]
  exact existsUnique_antitone_fixedPt
    (continuous_const.mul ((continuous_hillRep hβ₂ hh₂).comp (continuous_hillAct hα₂ hk₂)))
    (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left
      (antitone_hillRep hβ₂ hh₂ (monotone_hillAct hα₂ hk₂ hxy)) hc.1)
    (mul_nonneg hc.1 (hillRep_mem_Ioc hβ₂ hh₂ _).1.le) (by nlinarith [hc.1, hc.2, hg₂.1, hg₂.2])

theorem existsUnique_crosstalkSteadyState {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) : ∃! x : Fin 3 → ℝ, (crosstalkIOSystem p).f x u = 0 := by
  obtain ⟨s, hs, hs_uniq⟩ := existsUnique_crosstalkSteadyScalar hp u
  refine ⟨![s, hillAct p.α₂ p.k₂ s, hillRep p.β₃ p.h₃ s], by ext i; fin_cases i <;> simp [hs],
    fun x hx ↦ ?_⟩
  have hx0 := sub_eq_zero.mp (by simpa using congr_fun hx 0)
  have hx1 := sub_eq_zero.mp (by simpa using congr_fun hx 1)
  have hx2 := sub_eq_zero.mp (by simpa using congr_fun hx 2)
  have hxs : x 0 = s := hs_uniq (x 0) (by dsimp only; rw [hx1, sub_eq_zero]; exact hx0)
  ext i; match i with | 0 => exact hxs | 1 => simp [← hx1, hxs] | 2 => simp [← hx2, hxs]

/-- Unique intracellular steady-state branch solving `(crosstalkIOSystem p).f (S u) u = 0`. -/
noncomputable def crosstalkSteadyMap (p : HillCrosstalkParams) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  @dite _ p.AllPos (Classical.propDecidable _)
    (fun hp ↦ Classical.choose (existsUnique_crosstalkSteadyState hp u)) (fun _ ↦ 0)
theorem crosstalkSteadyMap_def (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    crosstalkSteadyMap p u = @dite _ p.AllPos (Classical.propDecidable _)
      (fun hp ↦ Classical.choose (existsUnique_crosstalkSteadyState hp u)) (fun _ ↦ 0) := by rfl

theorem crosstalkIOSystem_f_crosstalkSteadyMap {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) : (crosstalkIOSystem p).f (crosstalkSteadyMap p u) u = 0 := by
  rw [crosstalkSteadyMap_def, dite_eq_left_of_eq_true (eq_true hp)]
  exact (Classical.choose_spec (existsUnique_crosstalkSteadyState hp u)).1
theorem crosstalkIOSystem_f_eq_zero_iff {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) (x : Fin 3 → ℝ) :
    (crosstalkIOSystem p).f x u = 0 ↔ x = crosstalkSteadyMap p u := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ crosstalkIOSystem_f_crosstalkSteadyMap hp u⟩
  rw [crosstalkSteadyMap_def, dite_eq_left_of_eq_true (eq_true hp)]
  exact (Classical.choose_spec (existsUnique_crosstalkSteadyState hp u)).2 x hx
theorem crosstalkSteadyMap_zero_eq {p : HillCrosstalkParams} (hp : p.AllPos) (u : Fin 2 → ℝ) :
    crosstalkSteadyMap p u 0 = hillRep p.β₁ p.h₁ (u 0) *
      hillRep p.β₂ p.h₂ (crosstalkSteadyMap p u 1) * hillAct p.α₁ p.k₁ (u 1) :=
  (sub_eq_zero.mp (by simpa using congr_fun (crosstalkIOSystem_f_crosstalkSteadyMap hp u) 0)).symm
theorem crosstalkSteadyMap_one {p : HillCrosstalkParams} (hp : p.AllPos) (u : Fin 2 → ℝ) :
    crosstalkSteadyMap p u 1 = hillAct p.α₂ p.k₂ (crosstalkSteadyMap p u 0) :=
  (sub_eq_zero.mp (by simpa using congr_fun (crosstalkIOSystem_f_crosstalkSteadyMap hp u) 1)).symm
theorem crosstalkSteadyMap_two {p : HillCrosstalkParams} (hp : p.AllPos) (u : Fin 2 → ℝ) :
    crosstalkSteadyMap p u 2 = hillRep p.β₃ p.h₃ (crosstalkSteadyMap p u 0) :=
  (sub_eq_zero.mp (by simpa using congr_fun (crosstalkIOSystem_f_crosstalkSteadyMap hp u) 2)).symm

theorem crosstalkSteadyMap_mem_Icc {p : HillCrosstalkParams} (hp : p.AllPos) (u : Fin 2 → ℝ)
    (i : Fin 3) : crosstalkSteadyMap p u i ∈ Icc (0 : ℝ) 1 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  match i with
  | 0 =>
    rw [crosstalkSteadyMap_zero_eq hp u]; exact prod_three_mem_Icc
      (hillRep_mem_Ioc hβ₁ hh₁ _) (hillRep_mem_Ioc hβ₂ hh₂ _) (hillAct_mem_Ico hα₁ hk₁ _)
  | 1 => rw [crosstalkSteadyMap_one hp u]; exact Ico_subset_Icc_self (hillAct_mem_Ico hα₂ hk₂ _)
  | 2 => rw [crosstalkSteadyMap_two hp u]; exact Ioc_subset_Icc_self (hillRep_mem_Ioc hβ₃ hh₃ _)

theorem crosstalkSteadyMap_mem_Ioo {p : HillCrosstalkParams} (hp : p.AllPos) {u : Fin 2 → ℝ}
    (hu₁ : 0 < u 1) (i : Fin 3) : crosstalkSteadyMap p u i ∈ Ioo (0 : ℝ) 1 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  have hs0 : crosstalkSteadyMap p u 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [crosstalkSteadyMap_zero_eq hp u]; exact prod_three_mem_Ioo
      (hillRep_mem_Ioc hβ₁ hh₁ _) (hillRep_mem_Ioc hβ₂ hh₂ _) (hillAct_mem_Ioo hα₁ hk₁ hu₁)
  match i with
  | 0 => exact hs0
  | 1 => rw [crosstalkSteadyMap_one hp u]; exact hillAct_mem_Ioo hα₂ hk₂ hs0.1
  | 2 => rw [crosstalkSteadyMap_two hp u]; exact hillRep_mem_Ioo hβ₃ hh₃ hs0.1

/-- Input-to-output steady-state transfer function `T(u) = h(S(u))` of `crosstalkIOSystem p`. -/
noncomputable def crosstalkTransfer (p : HillCrosstalkParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (crosstalkIOSystem p).h (crosstalkSteadyMap p u)
theorem crosstalkTransfer_def (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    crosstalkTransfer p u = (crosstalkIOSystem p).h (crosstalkSteadyMap p u) := by rfl
@[simp] theorem crosstalkTransfer_apply_zero (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    crosstalkTransfer p u 0 = crosstalkSteadyMap p u 1 := by simp [crosstalkTransfer_def]
@[simp] theorem crosstalkTransfer_apply_one (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    crosstalkTransfer p u 1 = crosstalkSteadyMap p u 2 := by simp [crosstalkTransfer_def]
theorem crosstalkTransfer_mem_Icc {p : HillCrosstalkParams} (hp : p.AllPos) (u : Fin 2 → ℝ)
    (j : Fin 2) : crosstalkTransfer p u j ∈ Icc (0 : ℝ) 1 := by
  fin_cases j <;> [simpa using crosstalkSteadyMap_mem_Icc hp u 1;
    simpa using crosstalkSteadyMap_mem_Icc hp u 2]

/-- Scalar homogeneous steady-state residual `g₁(f₂(x₁)) * g₂(f₂(x₁)) * f₁(g₃(x₁)) - x₁`. -/
noncomputable def crosstalkHSSResidual (p : HillCrosstalkParams) (x₁ : ℝ) : ℝ :=
  hillRep p.β₁ p.h₁ (hillAct p.α₂ p.k₂ x₁) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ x₁) *
    hillAct p.α₁ p.k₁ (hillRep p.β₃ p.h₃ x₁) - x₁
theorem crosstalkHSSResidual_def (p : HillCrosstalkParams) (x₁ : ℝ) : crosstalkHSSResidual p x₁ =
    hillRep p.β₁ p.h₁ (hillAct p.α₂ p.k₂ x₁) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ x₁) *
      hillAct p.α₁ p.k₁ (hillRep p.β₃ p.h₃ x₁) - x₁ := by rfl

private lemma antitone_hssProduct {p : HillCrosstalkParams} (hp : p.AllPos) :
    Antitone fun s ↦ crosstalkHSSResidual p s + s := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp; intro x y hxy
  simp only [crosstalkHSSResidual_def, sub_add_cancel]
  exact mul_le_mul (mul_le_mul (antitone_hillRep hβ₁ hh₁ (monotone_hillAct hα₂ hk₂ hxy))
    (antitone_hillRep hβ₂ hh₂ (monotone_hillAct hα₂ hk₂ hxy)) (hillRep_mem_Ioc hβ₂ hh₂ _).1.le
    (hillRep_mem_Ioc hβ₁ hh₁ _).1.le) (monotone_hillAct hα₁ hk₁ (antitone_hillRep hβ₃ hh₃ hxy))
    (hillAct_mem_Ico hα₁ hk₁ _).1
    (mul_nonneg (hillRep_mem_Ioc hβ₁ hh₁ _).1.le (hillRep_mem_Ioc hβ₂ hh₂ _).1.le)

theorem strictAnti_crosstalkHSSResidual {p : HillCrosstalkParams} (hp : p.AllPos) :
    StrictAnti (crosstalkHSSResidual p) :=
  fun _ _ hxy ↦ by linarith [antitone_hssProduct hp hxy.le]
theorem existsUnique_crosstalkHSSScalar {p : HillCrosstalkParams} (hp : p.AllPos) :
    ∃! x₁ : ℝ, crosstalkHSSResidual p x₁ = 0 ∧ x₁ ∈ Ioo (0 : ℝ) 1 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  have hcont : Continuous fun s ↦ crosstalkHSSResidual p s + s := by
    rw [show (fun s ↦ crosstalkHSSResidual p s + s) = fun s ↦
      hillRep p.β₁ p.h₁ (hillAct p.α₂ p.k₂ s) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ s) *
        hillAct p.α₁ p.k₁ (hillRep p.β₃ p.h₃ s) by ext s; simp [crosstalkHSSResidual_def]]
    exact (((continuous_hillRep hβ₁ hh₁).comp (continuous_hillAct hα₂ hk₂)).mul
      ((continuous_hillRep hβ₂ hh₂).comp (continuous_hillAct hα₂ hk₂))).mul
      ((continuous_hillAct hα₁ hk₁).comp (continuous_hillRep hβ₃ hh₃))
  have hpos : ∀ s : ℝ, crosstalkHSSResidual p s + s ∈ Ioo (0 : ℝ) 1 := fun s ↦ by
    simp only [crosstalkHSSResidual_def, sub_add_cancel]
    exact prod_three_mem_Ioo (hillRep_mem_Ioc hβ₁ hh₁ (hillAct p.α₂ p.k₂ s))
      (hillRep_mem_Ioc hβ₂ hh₂ (hillAct p.α₂ p.k₂ s))
      (hillAct_mem_Ioo hα₁ hk₁ (hillRep_mem_Ioc hβ₃ hh₃ s).1)
  obtain ⟨s, hs, hs_uniq⟩ :=
    existsUnique_antitone_fixedPt hcont (antitone_hssProduct hp) (hpos 0).1.le (hpos 1).2
  exact ⟨s, ⟨by linarith, by linarith [(hpos s).1], by linarith [(hpos s).2]⟩,
    fun t ⟨ht, _⟩ ↦ hs_uniq t (by linarith)⟩
/-- Unique scalar first-coordinate HSS root `x₁* ∈ (0, 1)`. -/
noncomputable def crosstalkHSSScalar (p : HillCrosstalkParams) : ℝ :=
  @dite _ p.AllPos (Classical.propDecidable _)
    (fun hp ↦ Classical.choose (existsUnique_crosstalkHSSScalar hp)) (fun _ ↦ 0)
theorem crosstalkHSSScalar_def (p : HillCrosstalkParams) : crosstalkHSSScalar p =
    @dite _ p.AllPos (Classical.propDecidable _)
      (fun hp ↦ Classical.choose (existsUnique_crosstalkHSSScalar hp)) (fun _ ↦ 0) := by rfl
theorem crosstalkHSSResidual_crosstalkHSSScalar {p : HillCrosstalkParams} (hp : p.AllPos) :
    crosstalkHSSResidual p (crosstalkHSSScalar p) = 0 := by
  rw [crosstalkHSSScalar_def, dite_eq_left_of_eq_true (eq_true hp)]
  exact (Classical.choose_spec (existsUnique_crosstalkHSSScalar hp)).1.1
theorem crosstalkHSSScalar_mem_Ioo {p : HillCrosstalkParams} (hp : p.AllPos) :
    crosstalkHSSScalar p ∈ Ioo (0 : ℝ) 1 := by
  rw [crosstalkHSSScalar_def, dite_eq_left_of_eq_true (eq_true hp)]
  exact (Classical.choose_spec (existsUnique_crosstalkHSSScalar hp)).1.2
theorem crosstalkHSSResidual_eq_zero_iff {p : HillCrosstalkParams} (hp : p.AllPos) (s : ℝ) :
    crosstalkHSSResidual p s = 0 ↔ s = crosstalkHSSScalar p :=
  ⟨fun hs ↦ (strictAnti_crosstalkHSSResidual hp).injective
    (hs.trans (crosstalkHSSResidual_crosstalkHSSScalar hp).symm),
    fun hs ↦ hs ▸ crosstalkHSSResidual_crosstalkHSSScalar hp⟩
/-- Single-cell homogeneous steady-state vector `![x₁*, f₂(x₁*), g₃(x₁*)]`. -/
noncomputable def crosstalkHSS (p : HillCrosstalkParams) : Fin 3 → ℝ :=
  ![crosstalkHSSScalar p, hillAct p.α₂ p.k₂ (crosstalkHSSScalar p),
    hillRep p.β₃ p.h₃ (crosstalkHSSScalar p)]
theorem crosstalkHSS_def (p : HillCrosstalkParams) : crosstalkHSS p =
    ![crosstalkHSSScalar p, hillAct p.α₂ p.k₂ (crosstalkHSSScalar p),
      hillRep p.β₃ p.h₃ (crosstalkHSSScalar p)] := by rfl
@[simp] theorem crosstalkHSS_zero (p : HillCrosstalkParams) :
    crosstalkHSS p 0 = crosstalkHSSScalar p := by rfl
@[simp] theorem crosstalkHSS_one (p : HillCrosstalkParams) :
    crosstalkHSS p 1 = hillAct p.α₂ p.k₂ (crosstalkHSSScalar p) := by rfl
@[simp] theorem crosstalkHSS_two (p : HillCrosstalkParams) :
    crosstalkHSS p 2 = hillRep p.β₃ p.h₃ (crosstalkHSSScalar p) := by rfl
/-- Homogeneous steady-state channel input `u* = h(x*) = ![f₂(x₁*), g₃(x₁*)]`. -/
noncomputable def crosstalkHSSInput (p : HillCrosstalkParams) : Fin 2 → ℝ :=
  (crosstalkIOSystem p).h (crosstalkHSS p)
theorem crosstalkHSSInput_def (p : HillCrosstalkParams) :
    crosstalkHSSInput p = (crosstalkIOSystem p).h (crosstalkHSS p) := by rfl
@[simp] theorem crosstalkHSSInput_zero (p : HillCrosstalkParams) :
    crosstalkHSSInput p 0 = hillAct p.α₂ p.k₂ (crosstalkHSSScalar p) := by rfl
@[simp] theorem crosstalkHSSInput_one (p : HillCrosstalkParams) :
    crosstalkHSSInput p 1 = hillRep p.β₃ p.h₃ (crosstalkHSSScalar p) := by rfl
theorem crosstalkHSS_mem_Ioo {p : HillCrosstalkParams} (hp : p.AllPos) (i : Fin 3) :
    crosstalkHSS p i ∈ Ioo (0 : ℝ) 1 := by
  have ⟨_, hα₂, _, _, hβ₃, _, hk₂, _, _, hh₃⟩ := hp; have hs := crosstalkHSSScalar_mem_Ioo hp
  fin_cases i; exacts [hs, hillAct_mem_Ioo hα₂ hk₂ hs.1, hillRep_mem_Ioo hβ₃ hh₃ hs.1]
theorem crosstalkHSSInput_mem_Ioo {p : HillCrosstalkParams} (hp : p.AllPos) (j : Fin 2) :
    crosstalkHSSInput p j ∈ Ioo (0 : ℝ) 1 := by
  fin_cases j <;> [simpa using crosstalkHSS_mem_Ioo hp 1; simpa using crosstalkHSS_mem_Ioo hp 2]
theorem crosstalkIOSystem_f_h_eq_zero_iff {p : HillCrosstalkParams} (hp : p.AllPos)
    (x₀ : Fin 3 → ℝ) :
    (crosstalkIOSystem p).f x₀ ((crosstalkIOSystem p).h x₀) = 0 ↔ x₀ = crosstalkHSS p := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 := sub_eq_zero.mp (by simpa using congr_fun hx 0)
    have h1 := sub_eq_zero.mp (by simpa using congr_fun hx 1)
    have h2 := sub_eq_zero.mp (by simpa using congr_fun hx 2)
    have hx0 : x₀ 0 = crosstalkHSSScalar p := (crosstalkHSSResidual_eq_zero_iff hp (x₀ 0)).mp
      (by rw [crosstalkHSSResidual_def, h1, h2, sub_eq_zero]; exact h0)
    ext i; match i with | 0 => exact hx0 | 1 => simp [← h1, hx0] | 2 => simp [← h2, hx0]
  · subst h; ext i; match i with
    | 0 => simpa [crosstalkHSSResidual_def] using crosstalkHSSResidual_crosstalkHSSScalar hp
    | 1 | 2 => simp
theorem crosstalkSteadyMap_crosstalkHSSInput {p : HillCrosstalkParams} (hp : p.AllPos) :
    crosstalkSteadyMap p (crosstalkHSSInput p) = crosstalkHSS p :=
  ((crosstalkIOSystem_f_eq_zero_iff hp (crosstalkHSSInput p) (crosstalkHSS p)).mp
    ((crosstalkIOSystem_f_h_eq_zero_iff hp (crosstalkHSS p)).mpr rfl)).symm
theorem crosstalkTransfer_crosstalkHSSInput {p : HillCrosstalkParams} (hp : p.AllPos) :
    crosstalkTransfer p (crosstalkHSSInput p) = crosstalkHSSInput p := by
  rw [crosstalkTransfer_def, crosstalkSteadyMap_crosstalkHSSInput hp, crosstalkHSSInput_def]
theorem isHomogeneousSteadyState_crosstalkIOSystem_iff {Cell : Type*} [Fintype Cell]
    [Nonempty Cell] {p : HillCrosstalkParams} (hp : p.AllPos) {W : Fin 2 → Matrix Cell Cell ℝ}
    (hW : ∀ j, W j *ᵥ 1 = 1) (x₀ : Fin 3 → ℝ) :
    (crosstalkIOSystem p).IsHomogeneousSteadyState W x₀ ↔ x₀ = crosstalkHSS p := by
  rw [(crosstalkIOSystem p).isHomogeneousSteadyState_iff_f_eq_zero hW,
    crosstalkIOSystem_f_h_eq_zero_iff hp]
theorem isHomogeneousSteadyState_crosstalkIOSystem_of_rowStochastic_iff {Cell : Type*}
    [Fintype Cell] [DecidableEq Cell] [Nonempty Cell] {p : HillCrosstalkParams} (hp : p.AllPos)
    {W : Fin 2 → Matrix Cell Cell ℝ} (hW : ∀ j, W j ∈ Matrix.rowStochastic ℝ Cell)
    (x₀ : Fin 3 → ℝ) :
    (crosstalkIOSystem p).IsHomogeneousSteadyState W x₀ ↔ x₀ = crosstalkHSS p :=
  isHomogeneousSteadyState_crosstalkIOSystem_iff hp
    (fun j ↦ (Matrix.mem_rowStochastic.mp (hW j)).2) x₀
/-- Intracellular Jacobian matrix `A = ∂f/∂x` of `crosstalkIOSystem p` at `(x, u)`. -/
noncomputable def crosstalkJacobianA (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-1, hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) * hillRepDeriv p.β₂ p.h₂ (x 1), 0],
      ![hillActDeriv p.α₂ p.k₂ (x 0), -1, 0], ![hillRepDeriv p.β₃ p.h₃ (x 0), 0, -1]]
theorem crosstalkJacobianA_def (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    crosstalkJacobianA p x u = Matrix.of
      ![![-1, hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) *
          hillRepDeriv p.β₂ p.h₂ (x 1), 0],
        ![hillActDeriv p.α₂ p.k₂ (x 0), -1, 0], ![hillRepDeriv p.β₃ p.h₃ (x 0), 0, -1]] := by rfl
private lemma hasFDerivAt_fin_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : E → Fin n → ℝ} {L : E →L[ℝ] (Fin n → ℝ)} {x : E}
    (h : ∀ i, ∃ Lᵢ : E →L[ℝ] ℝ, HasFDerivAt (fun y ↦ f y i) Lᵢ x ∧ ∀ d, Lᵢ d = L d i) :
    HasFDerivAt f L x := by
  choose φ' hfd heq using h
  rw [show L = ContinuousLinearMap.pi φ' by ext d i; exact (heq i d).symm]
  exact hasFDerivAt_pi.mpr hfd
theorem hasFDerivAt_crosstalkIOSystem_f_state {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ (crosstalkIOSystem p).f y u)
      (LinearMap.toContinuousLinearMap (crosstalkJacobianA p x u).mulVecLin) x := by
  have ⟨_, hα₂, _, hβ₂, hβ₃, _, hk₂, _, hh₂, hh₃⟩ := hp
  let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hd_g2 := (hasDerivAt_hillRep_eq hβ₂ hh₂ hx1).comp_hasFDerivAt x (pr 1).hasFDerivAt
  have hd_f2 := (hasDerivAt_hillAct_eq hα₂ hk₂ hx0).comp_hasFDerivAt x (pr 0).hasFDerivAt
  have hd_g3 := (hasDerivAt_hillRep_eq hβ₃ hh₃ hx0).comp_hasFDerivAt x (pr 0).hasFDerivAt
  refine hasFDerivAt_fin_pi fun i ↦ ?_; fin_cases i
  · exact ⟨_, ((hd_g2.const_mul (hillRep p.β₁ p.h₁ (u 0))).mul_const
        (hillAct p.α₁ p.k₁ (u 1))).sub (pr 0).hasFDerivAt, fun dx ↦ by
      simp [pr, crosstalkJacobianA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
  · exact ⟨_, hd_f2.sub (pr 1).hasFDerivAt, fun dx ↦ by
      simp [pr, crosstalkJacobianA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
  · exact ⟨_, hd_g3.sub (pr 2).hasFDerivAt, fun dx ↦ by
      simp [pr, crosstalkJacobianA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
theorem det_crosstalkJacobianA (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (crosstalkJacobianA p x u).det = hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) *
      hillActDeriv p.α₂ p.k₂ (x 0) * hillRepDeriv p.β₂ p.h₂ (x 1) - 1 := by
  rw [crosstalkJacobianA_def, Matrix.det_fin_three]; simp; ring
theorem det_crosstalkJacobianA_lt_neg_one {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} {u : Fin 2 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hu1 : 0 < u 1) :
    (crosstalkJacobianA p x u).det < -1 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, _, hk₁, hk₂, hh₁, hh₂, _⟩ := hp; rw [det_crosstalkJacobianA]
  linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos (hillAct_mem_Ioo hα₁ hk₁ hu1).1
    (hillRep_mem_Ioc hβ₁ hh₁ (u 0)).1) (hillActDeriv_pos hα₂ hk₂ hx0))
    (hillRepDeriv_neg hβ₂ hh₂ hx1)]
theorem det_crosstalkJacobianA_le_neg_one {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (u : Fin 2 → ℝ) :
    (crosstalkJacobianA p x u).det ≤ -1 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, _, hk₁, hk₂, hh₁, hh₂, _⟩ := hp; rw [det_crosstalkJacobianA]
  have hdf₂ : 0 ≤ hillActDeriv p.α₂ p.k₂ (x 0) := div_nonneg
    (mul_nonneg (mul_pos hα₂ hk₂).le (Real.rpow_nonneg hx0 (p.k₂ - 1))) (sq_nonneg _)
  have hdg₂ : hillRepDeriv p.β₂ p.h₂ (x 1) ≤ 0 := by
    rw [hillRepDeriv_def]
    have := mul_nonneg (mul_pos hβ₂ hh₂).le (Real.rpow_nonneg hx1 (p.h₂ - 1))
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg
    (hillAct_mem_Ico hα₁ hk₁ (u 1)).1 (hillRep_mem_Ioc hβ₁ hh₁ (u 0)).1.le) hdf₂) hdg₂]

private lemma trace_and_minor_crosstalkJacobianA (p : HillCrosstalkParams) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) : (crosstalkJacobianA p x u).trace = -3 ∧
      (crosstalkJacobianA p x u).principalMinorSum 2 = 2 - (crosstalkJacobianA p x u).det := by
  refine ⟨by simp [crosstalkJacobianA_def, Matrix.trace_fin_three]; norm_num, ?_⟩
  rw [Matrix.principalMinorSum_two_fin_three, det_crosstalkJacobianA]
  simp only [crosstalkJacobianA_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

theorem aeval_charpoly_crosstalkJacobianA_eq_zero_iff {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} {u : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (z : ℂ) :
    Polynomial.aeval z (crosstalkJacobianA p x u).charpoly = 0 ↔
      let r := -(hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) *
        hillActDeriv p.α₂ p.k₂ (x 0) * hillRepDeriv p.β₂ p.h₂ (x 1))
      z = -1 ∨ z = -1 + Complex.I * Real.sqrt r ∨ z = -1 - Complex.I * Real.sqrt r := by
  let r := -(hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) *
    hillActDeriv p.α₂ p.k₂ (x 0) * hillRepDeriv p.β₂ p.h₂ (x 1))
  change Polynomial.aeval z (crosstalkJacobianA p x u).charpoly = 0 ↔
    z = -1 ∨ z = -1 + Complex.I * Real.sqrt r ∨ z = -1 - Complex.I * Real.sqrt r
  have hr : 0 ≤ r := by
    have hdet := det_crosstalkJacobianA_le_neg_one hp hx0 hx1 u
    rw [det_crosstalkJacobianA] at hdet; dsimp [r]; linarith
  have hsq : ((Real.sqrt r : ℂ)) ^ 2 = (r : ℂ) := by norm_cast; exact Real.sq_sqrt hr
  obtain ⟨htr, hp2⟩ := trace_and_minor_crosstalkJacobianA p x u
  rw [Matrix.aeval_charpoly_fin_three, htr, hp2, det_crosstalkJacobianA,
    show 2 - (hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) * hillActDeriv p.α₂ p.k₂ (x 0) *
      hillRepDeriv p.β₂ p.h₂ (x 1) - 1) = 3 + r by dsimp [r]; ring,
    show hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) * hillActDeriv p.α₂ p.k₂ (x 0) *
      hillRepDeriv p.β₂ p.h₂ (x 1) - 1 = -(1 + r) by dsimp [r]; ring]
  change (z ^ 3 - ((-3 : ℝ) : ℂ) * z ^ 2 + ((3 + r : ℝ) : ℂ) * z - ((-(1 + r) : ℝ) : ℂ) = 0) ↔ _
  push_cast
  have hfac : z ^ 3 - (-3 : ℂ) * z ^ 2 + (3 + (r : ℂ)) * z - -(1 + (r : ℂ)) =
      (z - (-1)) * (z - (-1 + Complex.I * Real.sqrt r)) *
        (z - (-1 - Complex.I * Real.sqrt r)) := by
    calc z ^ 3 - (-3 : ℂ) * z ^ 2 + (3 + (r : ℂ)) * z - -(1 + (r : ℂ))
        = (z + 1) * ((z + 1) ^ 2 + (Real.sqrt r : ℂ) ^ 2) := by rw [hsq]; ring
      _ = _ := by have hI := Complex.I_sq; linear_combination (z + 1) * (Real.sqrt r : ℂ) ^ 2 * hI
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

theorem isHurwitzStable_crosstalkJacobianA {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (u : Fin 2 → ℝ) :
    (crosstalkJacobianA p x u).IsHurwitzStable := by
  obtain ⟨htr, hp2⟩ := trace_and_minor_crosstalkJacobianA p x u
  have hdet := det_crosstalkJacobianA_le_neg_one hp hx0 hx1 u
  rw [Matrix.isHurwitzStable_fin_three_iff_entries, ← Matrix.principalMinorSum_two_fin_three,
    htr, hp2]; exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-! ### 3. Transfer Jacobian, competitive sign pattern, DIDO instability, and laminar existence -/

/-- Input Jacobian matrix `B = ∂f/∂u` of `crosstalkIOSystem p` at `(x, u)`. -/
noncomputable def crosstalkJacobianB (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) * hillRepDeriv p.β₁ p.h₁ (u 0),
    hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1)],
    ![0, 0], ![0, 0]]
theorem crosstalkJacobianB_def (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    crosstalkJacobianB p x u = Matrix.of
      ![![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) * hillRepDeriv p.β₁ p.h₁ (u 0),
        hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1)],
        ![0, 0], ![0, 0]] := by rfl

/-- Output Jacobian matrix `C = ∂h/∂x` of `crosstalkIOSystem p`. -/
def crosstalkJacobianC : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1]]
theorem crosstalkJacobianC_def :
    crosstalkJacobianC = Matrix.of ![![0, 1, 0], ![0, 0, 1]] := by rfl
/-- Unscaled numerator matrix of the `2 × 2` transfer Jacobian `DT` at `(x, u)`. -/
noncomputable def crosstalkTransferNumer (p : HillCrosstalkParams) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₂ p.k₂ (x 0) *
      hillRepDeriv p.β₁ p.h₁ (u 0),
    hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1) *
      hillActDeriv p.α₂ p.k₂ (x 0)],
    ![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) * hillRepDeriv p.β₁ p.h₁ (u 0) *
        hillRepDeriv p.β₃ p.h₃ (x 0),
      hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1) *
        hillRepDeriv p.β₃ p.h₃ (x 0)]]
theorem crosstalkTransferNumer_def (p : HillCrosstalkParams) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    crosstalkTransferNumer p x u =
      Matrix.of ![![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) *
          hillActDeriv p.α₂ p.k₂ (x 0) * hillRepDeriv p.β₁ p.h₁ (u 0),
        hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1) *
          hillActDeriv p.α₂ p.k₂ (x 0)],
        ![hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) * hillRepDeriv p.β₁ p.h₁ (u 0) *
            hillRepDeriv p.β₃ p.h₃ (x 0),
          hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) * hillActDeriv p.α₁ p.k₁ (u 1) *
            hillRepDeriv p.β₃ p.h₃ (x 0)]] := by rfl
/-- Exact `2 × 2` transfer Jacobian `DT(u)` of `crosstalkIOSystem p`. -/
noncomputable def crosstalkTransferJacobian (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  -(crosstalkJacobianA p (crosstalkSteadyMap p u) u).det⁻¹ •
    crosstalkTransferNumer p (crosstalkSteadyMap p u) u
theorem crosstalkTransferJacobian_def (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    crosstalkTransferJacobian p u = -(crosstalkJacobianA p (crosstalkSteadyMap p u) u).det⁻¹ •
      crosstalkTransferNumer p (crosstalkSteadyMap p u) u := by rfl
theorem inv_crosstalkJacobianA {p : HillCrosstalkParams} {x : Fin 3 → ℝ} {u : Fin 2 → ℝ}
    (hdet : (crosstalkJacobianA p x u).det ≠ 0) :
    (crosstalkJacobianA p x u)⁻¹ =
      let c := hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₁ p.h₁ (u 0) * hillRepDeriv p.β₂ p.h₂ (x 1);
      (crosstalkJacobianA p x u).det⁻¹ • Matrix.of ![![1, c, 0], ![hillActDeriv p.α₂ p.k₂ (x 0),
        1, 0], ![hillRepDeriv p.β₃ p.h₃ (x 0), c * hillRepDeriv p.β₃ p.h₃ (x 0),
          1 - c * hillActDeriv p.α₂ p.k₂ (x 0)]] := by
  set d := (crosstalkJacobianA p x u).det with hd; refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crosstalkJacobianA_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hdet] <;> rw [hd, det_crosstalkJacobianA] <;> ring
theorem neg_mul_inv_mul_eq_crosstalkTransferJacobian {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) :
    -crosstalkJacobianC * (crosstalkJacobianA p (crosstalkSteadyMap p u) u)⁻¹ *
      crosstalkJacobianB p (crosstalkSteadyMap p u) u = crosstalkTransferJacobian p u := by
  have hdet : (crosstalkJacobianA p (crosstalkSteadyMap p u) u).det ≠ 0 := by
    linarith [det_crosstalkJacobianA_le_neg_one hp (crosstalkSteadyMap_mem_Icc hp u 0).1
      (crosstalkSteadyMap_mem_Icc hp u 1).1 u]
  rw [inv_crosstalkJacobianA hdet, crosstalkTransferJacobian_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crosstalkTransferNumer, crosstalkJacobianC_def, crosstalkJacobianB_def,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem hasFDerivAt_crosstalkIOSystem_h (p : HillCrosstalkParams) (x : Fin 3 → ℝ) :
    HasFDerivAt (crosstalkIOSystem p).h
      (LinearMap.toContinuousLinearMap crosstalkJacobianC.mulVecLin) x := by
  rw [show (crosstalkIOSystem p).h = LinearMap.toContinuousLinearMap crosstalkJacobianC.mulVecLin
    by ext y j; fin_cases j <;> simp [crosstalkJacobianC_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]]
  exact ContinuousLinearMap.hasFDerivAt _
theorem hasFDerivAt_crosstalkIOSystem_f_joint {p : HillCrosstalkParams} (hp : p.AllPos)
    {x : Fin 3 → ℝ} {u : Fin 2 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hu0 : 0 < u 0)
    (hu1 : 0 < u 1) :
    HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (crosstalkIOSystem p).f q.1 q.2)
      ((LinearMap.toContinuousLinearMap (crosstalkJacobianA p x u).mulVecLin).coprod
        (LinearMap.toContinuousLinearMap (crosstalkJacobianB p x u).mulVecLin)) (x, u) := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  let px := fun i : Fin 3 ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  let pu := fun j : Fin 2 ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  have hg1 := (hasDerivAt_hillRep_eq hβ₁ hh₁ hu0).comp_hasFDerivAt (x, u) (pu 0).hasFDerivAt
  have hg2 := (hasDerivAt_hillRep_eq hβ₂ hh₂ hx1).comp_hasFDerivAt (x, u) (px 1).hasFDerivAt
  have hf1 := (hasDerivAt_hillAct_eq hα₁ hk₁ hu1).comp_hasFDerivAt (x, u) (pu 1).hasFDerivAt
  have hf2 := (hasDerivAt_hillAct_eq hα₂ hk₂ hx0).comp_hasFDerivAt (x, u) (px 0).hasFDerivAt
  have hg3 := (hasDerivAt_hillRep_eq hβ₃ hh₃ hx0).comp_hasFDerivAt (x, u) (px 0).hasFDerivAt
  refine hasFDerivAt_fin_pi fun i ↦ ?_; fin_cases i
  · exact ⟨_, ((hg1.mul hg2).mul hf1).sub (px 0).hasFDerivAt, fun ⟨dx, du⟩ ↦ by
      simp [px, pu, ContinuousLinearMap.coprod_apply, crosstalkJacobianA_def,
        crosstalkJacobianB_def, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring⟩
  · exact ⟨_, hf2.sub (px 1).hasFDerivAt, fun ⟨dx, du⟩ ↦ by
      simp [px, ContinuousLinearMap.coprod_apply, crosstalkJacobianA_def, crosstalkJacobianB_def,
        dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring⟩
  · exact ⟨_, hg3.sub (px 2).hasFDerivAt, fun ⟨dx, du⟩ ↦ by
      simp [px, ContinuousLinearMap.coprod_apply, crosstalkJacobianA_def, crosstalkJacobianB_def,
        dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring⟩
theorem hasFDerivAt_vectorField_crosstalkHSS {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {p : HillCrosstalkParams} (hp : p.AllPos) {W : Fin 2 → Matrix Cell Cell ℝ}
    (hW : ∀ j, W j *ᵥ 1 = 1) :
    let A := crosstalkJacobianA p (crosstalkHSS p) (crosstalkHSSInput p)
    let B := crosstalkJacobianB p (crosstalkHSS p) (crosstalkHSSInput p)
    HasFDerivAt ((crosstalkIOSystem p).vectorField W)
      (LinearMap.toContinuousLinearMap (globalJacobian W A B crosstalkJacobianC).mulVecLin)
      (homogeneousVec Cell (crosstalkHSS p)) :=
  (crosstalkIOSystem p).hasFDerivAt_vectorField_homogeneousVec hW
    (hasFDerivAt_crosstalkIOSystem_f_joint hp (crosstalkHSS_mem_Ioo hp 0).1
      (crosstalkHSS_mem_Ioo hp 1).1 (crosstalkHSSInput_mem_Ioo hp 0).1
      (crosstalkHSSInput_mem_Ioo hp 1).1) (hasFDerivAt_crosstalkIOSystem_h p (crosstalkHSS p))
private lemma implicit_antitone_lip {α : Type*} {Ψ : ℝ → α → ℝ} {R : α → ℝ} {s₀ : ℝ}
    (hanti : ∀ t, Antitone (fun s ↦ Ψ s t)) (hR : ∀ t, Ψ (R t) t - R t = 0) (t : α) :
    |R t - s₀| ≤ |Ψ s₀ t - s₀| := by
  have hRt : Ψ (R t) t = R t := sub_eq_zero.mp (hR t)
  rcases le_total s₀ (R t) with hle | hle
  · have := hanti t hle; rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self _)
  · have := hanti t hle; rw [abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs _)
private lemma hasFDerivAt_of_implicit_antitone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : ℝ → E → ℝ} {R : E → ℝ} {s₀ Φ₁ : ℝ} {t₀ : E} {L : ℝ × E →L[ℝ] ℝ}
    {L₂ : E →L[ℝ] ℝ} (hanti : ∀ t, Antitone (fun s ↦ Ψ s t)) (hR : ∀ t, Ψ (R t) t - R t = 0)
    (ht₀ : R t₀ = s₀) (hf : HasFDerivAt (fun q : ℝ × E ↦ Ψ q.1 q.2 - q.1) L (s₀, t₀))
    (hL : ∀ (d₁ : ℝ) (d₂ : E), L (d₁, d₂) = Φ₁ * d₁ + L₂ d₂) (hΦ₁ : Φ₁ ≠ 0) :
    HasFDerivAt R ((-Φ₁⁻¹) • L₂) t₀ := by
  have hs₀ : Ψ s₀ t₀ = s₀ := sub_eq_zero.mp (ht₀ ▸ hR t₀)
  have hg_fderiv := hf.comp t₀ ((hasFDerivAt_const s₀ t₀).prodMk (hasFDerivAt_id t₀))
  have hlip := implicit_antitone_lip (s₀ := s₀) hanti hR
  have hRtend : Tendsto R (𝓝 t₀) (𝓝 s₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using hlip t)
      (by simpa [Function.comp_def, hs₀, Real.norm_eq_abs] using
        hg_fderiv.continuousAt.tendsto.norm)
  have hR_bigO : (fun t ↦ R t - s₀) =O[𝓝 t₀] (fun t ↦ t - t₀) :=
    Filter.Eventually.trans_isBigO (Filter.Eventually.of_forall fun t ↦ by
      simpa [Function.comp_def, hs₀, Real.norm_eq_abs] using hlip t) hg_fderiv.isBigO_sub
  have hlo := ((hasFDerivAt_iff_isLittleO.mp hf).comp_tendsto
    (hRtend.prodMk_nhds tendsto_id)).trans_isBigO
    (Asymptotics.IsBigO.prod_left hR_bigO (Asymptotics.isBigO_refl _ _))
  have hlo' : (fun t ↦ -(Φ₁ * (R t - s₀) + L₂ (t - t₀))) =o[𝓝 t₀] (fun t ↦ t - t₀) :=
    hlo.congr' (Filter.Eventually.of_forall fun t ↦ by
      dsimp [Function.comp_def]; rw [hR t, hs₀, hL]; simp only [map_sub]; ring)
      Filter.EventuallyEq.rfl
  rw [hasFDerivAt_iff_isLittleO, ht₀]
  exact (hlo'.const_mul_left (-Φ₁⁻¹)).congr' (Filter.Eventually.of_forall fun t ↦ by
    simp only [smul_apply, smul_eq_mul, map_sub]; field_simp [hΦ₁]; ring) Filter.EventuallyEq.rfl
private lemma hasDerivAt_of_implicit_antitone {Ψ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {s₀ t₀ Φ₁ Φ₂ : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hanti : ∀ t, Antitone (fun s ↦ Ψ s t))
    (hR : ∀ t, Ψ (R t) t - R t = 0) (ht₀ : R t₀ = s₀)
    (hf : HasFDerivAt (fun q : ℝ × ℝ ↦ Ψ q.1 q.2 - q.1) L (s₀, t₀))
    (hL : ∀ d₁ d₂ : ℝ, L (d₁, d₂) = Φ₁ * d₁ + Φ₂ * d₂) (hΦ₁ : Φ₁ ≠ 0) :
    HasDerivAt R (-Φ₂ / Φ₁) t₀ :=
  (hasFDerivAt_of_implicit_antitone (L₂ := Φ₂ • ContinuousLinearMap.id ℝ ℝ) hanti hR ht₀ hf
    (fun d₁ d₂ ↦ by simp [hL d₁ d₂]) hΦ₁).hasDerivAt.congr_deriv (by simp [div_eq_mul_inv]; ring)
theorem hasFDerivAt_crosstalkTransfer {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    HasFDerivAt (crosstalkTransfer p)
      (LinearMap.toContinuousLinearMap (crosstalkTransferJacobian p u).mulVecLin) u := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp; let x := crosstalkSteadyMap p u
  have hx0 := (crosstalkSteadyMap_mem_Ioo hp hu1 0).1
  have hx1 := (crosstalkSteadyMap_mem_Ioo hp hu1 1).1
  let Ψ : ℝ → (Fin 2 → ℝ) → ℝ := fun r v ↦
    hillRep p.β₁ p.h₁ (v 0) * hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ r) * hillAct p.α₁ p.k₁ (v 1)
  let R : (Fin 2 → ℝ) → ℝ := fun v ↦ crosstalkSteadyMap p v 0
  have hanti : ∀ v, Antitone (fun r ↦ Ψ r v) := fun v _ _ hr ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (antitone_hillRep hβ₂ hh₂ (monotone_hillAct hα₂ hk₂ hr))
      (hillRep_mem_Ioc hβ₁ hh₁ _).1.le) (hillAct_mem_Ico hα₁ hk₁ _).1
  have hR : ∀ v, Ψ (R v) v - R v = 0 := fun v ↦ by
    dsimp [Ψ, R]; rw [← crosstalkSteadyMap_one hp v, ← crosstalkSteadyMap_zero_eq hp v, sub_self]
  let p₁ := ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)
  let pu := fun j : Fin 2 ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hg1 := (hasDerivAt_hillRep_eq hβ₁ hh₁ hu0).comp_hasFDerivAt (x 0, u) (pu 0).hasFDerivAt
  have hf2 := (hasDerivAt_hillAct_eq hα₂ hk₂ hx0).comp_hasFDerivAt (x 0, u) p₁.hasFDerivAt
  have hg2 := HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillRep p.β₂ p.h₂) (x 0, u)
    (hasDerivAt_hillRep_eq hβ₂ hh₂ hx1) hf2 (by simp [p₁, x, crosstalkSteadyMap_one hp u])
  have hf1 := (hasDerivAt_hillAct_eq hα₁ hk₁ hu1).comp_hasFDerivAt (x 0, u) (pu 1).hasFDerivAt
  let L₂ : (Fin 2 → ℝ) →L[ℝ] ℝ := crosstalkJacobianB p x u 0 0 • ContinuousLinearMap.proj 0 +
    crosstalkJacobianB p x u 0 1 • ContinuousLinearMap.proj 1
  have hAdet : (crosstalkJacobianA p x u).det ≠ 0 := by
    linarith [det_crosstalkJacobianA_lt_neg_one hp hx0 hx1 hu1]
  have hR_fd := hasFDerivAt_of_implicit_antitone (L₂ := L₂) hanti hR rfl
    (((hg1.mul hg2).mul hf1).sub p₁.hasFDerivAt) (fun d₁ d₂ ↦ by
      dsimp [L₂, p₁, pu]; rw [det_crosstalkJacobianA]
      simp [crosstalkJacobianB_def, x, crosstalkSteadyMap_one hp u]; ring) hAdet
  rw [show crosstalkTransfer p = fun v ↦ ![hillAct p.α₂ p.k₂ (R v), hillRep p.β₃ p.h₃ (R v)] by
    ext v j; fin_cases j <;> simp [R, crosstalkSteadyMap_one hp v, crosstalkSteadyMap_two hp v]]
  refine hasFDerivAt_fin_pi fun j ↦ ?_; fin_cases j
  · exact ⟨_, HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillAct p.α₂ p.k₂) u
        (hasDerivAt_hillAct_eq hα₂ hk₂ hx0) hR_fd rfl, fun du ↦ by
      simp [L₂, x, crosstalkTransferJacobian_def, crosstalkTransferNumer, crosstalkJacobianB_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
  · exact ⟨_, HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillRep p.β₃ p.h₃) u
        (hasDerivAt_hillRep_eq hβ₃ hh₃ hx0) hR_fd rfl, fun du ↦ by
      simp [L₂, x, crosstalkTransferJacobian_def, crosstalkTransferNumer, crosstalkJacobianB_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
private lemma crosstalkTransferJacobian_signs {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    crosstalkTransferJacobian p u 0 0 < 0 ∧ 0 < crosstalkTransferJacobian p u 0 1 ∧
      0 < crosstalkTransferJacobian p u 1 0 ∧ crosstalkTransferJacobian p u 1 1 < 0 := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  have hx0 := (crosstalkSteadyMap_mem_Ioo hp hu1 0).1
  have hx1 := (crosstalkSteadyMap_mem_Ioo hp hu1 1).1
  have hi : 0 < -(crosstalkJacobianA p (crosstalkSteadyMap p u) u).det⁻¹ := by
    rw [neg_pos, inv_lt_zero]; linarith [det_crosstalkJacobianA_lt_neg_one hp hx0 hx1 hu1]
  have hf1 := (hillAct_mem_Ioo hα₁ hk₁ hu1).1; have hg1 := (hillRep_mem_Ioo hβ₁ hh₁ hu0).1
  have hg2 := (hillRep_mem_Ioo hβ₂ hh₂ hx1).1; have hdf1 := hillActDeriv_pos hα₁ hk₁ hu1
  have hdf2 := hillActDeriv_pos hα₂ hk₂ hx0; have hdg1 := hillRepDeriv_neg hβ₁ hh₁ hu0
  have hdg3 := hillRepDeriv_neg hβ₃ hh₃ hx0
  simp only [crosstalkTransferJacobian_def, crosstalkTransferNumer, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg (mul_pos (mul_pos hf1 hg2) hdf2) hdg1),
    mul_pos hi (mul_pos (mul_pos (mul_pos hg1 hg2) hdf1) hdf2),
    mul_pos hi (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hf1 hg2) hdg1) hdg3),
    mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg (mul_pos (mul_pos hg1 hg2) hdf1) hdg3)⟩
theorem crosstalkTransferJacobian_zero_zero_neg {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) : crosstalkTransferJacobian p u 0 0 < 0 :=
  (crosstalkTransferJacobian_signs hp hu0 hu1).1
theorem crosstalkTransferJacobian_zero_one_pos {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) : 0 < crosstalkTransferJacobian p u 0 1 :=
  (crosstalkTransferJacobian_signs hp hu0 hu1).2.1
theorem crosstalkTransferJacobian_one_zero_pos {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) : 0 < crosstalkTransferJacobian p u 1 0 :=
  (crosstalkTransferJacobian_signs hp hu0 hu1).2.2.1
theorem crosstalkTransferJacobian_one_one_neg {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) : crosstalkTransferJacobian p u 1 1 < 0 :=
  (crosstalkTransferJacobian_signs hp hu0 hu1).2.2.2
theorem hasSignPatternS1_crosstalkTransferJacobian {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    HasSignPatternS1 (crosstalkTransferJacobian p u) := by
  obtain ⟨h00, h01, h10, h11⟩ := crosstalkTransferJacobian_signs hp hu0 hu1
  rw [hasSignPatternS1_iff]; refine ⟨fun i j ↦ ?_, fun _ _ ↦ abs_nonneg _, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · let := Matrix.toQuiver ((crosstalkTransferJacobian p u).map abs)
    rw [Quiver.isSStronglyConnected_iff]; intro i j
    have hij : 0 < ((crosstalkTransferJacobian p u).map abs) i j := by
      rw [Matrix.map_apply, abs_pos]
      match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => linarith
    exact ⟨Quiver.Path.nil.cons (PLift.up hij), by
      rw [Quiver.Path.length_cons, Quiver.Path.length_nil]; omega⟩
theorem isCompetitiveTransfer_crosstalkTransferJacobian {p : HillCrosstalkParams}
    (hp : p.AllPos) : IsCompetitiveTransfer (crosstalkTransferJacobian p)
      {u | 0 < u 0 ∧ 0 < u 1} := by
  rw [isCompetitiveTransfer_iff]
  exact Or.inl fun _ ⟨hu0, hu1⟩ ↦ hasSignPatternS1_crosstalkTransferJacobian hp hu0 hu1
theorem det_crosstalkTransferJacobian (p : HillCrosstalkParams) (u : Fin 2 → ℝ) :
    (crosstalkTransferJacobian p u).det = 0 := by
  rw [crosstalkTransferJacobian_def, crosstalkTransferNumer, Matrix.det_fin_two]; simp; ring
theorem det_one_sub_diag_mul_crosstalkTransferJacobian (p : HillCrosstalkParams) (u : Fin 2 → ℝ)
    (lam₁ lam₂ : ℝ) :
    (1 - Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).det =
      1 - (Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).trace := by
  rw [det_one_sub_fin_two, Matrix.det_mul, det_crosstalkTransferJacobian, mul_zero, add_zero]
theorem det_one_sub_diag_mul_crosstalkTransferJacobian_neg_iff (p : HillCrosstalkParams)
    (u : Fin 2 → ℝ) (lam₁ lam₂ : ℝ) :
    (1 - Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).det < 0 ↔
      1 < (Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).trace := by
  rw [det_one_sub_diag_mul_crosstalkTransferJacobian]; constructor <;> intro h <;> linarith
theorem trace_laminarDiag_crosstalkReduced_eq (p : HillCrosstalkParams) (u : Fin 2 → ℝ)
    {w₁₁ w₂₁ w₁₂ w₂₂ : ℝ} (hw₁ : w₁₁ + 2 * w₂₁ ≠ 0) (hw₂ : w₁₂ + w₂₂ ≠ 0) :
    let a : Fin 2 → ℝ := ![polarityFraction 2 4 w₁₁ w₂₁, polarityFraction 2 2 w₁₂ w₂₂]
    let x := crosstalkSteadyMap p u
    (laminarDiag a a * crosstalkTransferJacobian p u).trace = -(crosstalkJacobianA p x u).det⁻¹ *
      (((w₁₁ - 2 * w₂₁) / (w₁₁ + 2 * w₂₁)) * (hillAct p.α₁ p.k₁ (u 1) * hillRep p.β₂ p.h₂ (x 1) *
          hillRepDeriv p.β₁ p.h₁ (u 0) * hillActDeriv p.α₂ p.k₂ (x 0)) +
        ((w₁₂ - w₂₂) / (w₁₂ + w₂₂)) * (hillRep p.β₁ p.h₁ (u 0) * hillRep p.β₂ p.h₂ (x 1) *
          hillActDeriv p.α₁ p.k₁ (u 1) * hillRepDeriv p.β₃ p.h₃ (x 0))) := by
  intro a x; rw [laminarDiag_def, Matrix.trace_fin_two]
  simp only [Matrix.diagonal_mul, a, Matrix.cons_val_zero, Matrix.cons_val_one,
    laminarEigenvalue_polarityFraction_two_four hw₁,
    laminarEigenvalue_polarityFraction_two_two hw₂, crosstalkTransferJacobian_def,
    crosstalkTransferNumer, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, x]; ring

theorem isHurwitzStable_modePencil_crosstalk_iff {p : HillCrosstalkParams} (hp : p.AllPos)
    (u : Fin 2 → ℝ) (lam₁ lam₂ : ℝ) :
    let x := crosstalkSteadyMap p u
    (modePencil (crosstalkJacobianA p x u) (crosstalkJacobianB p x u) crosstalkJacobianC
      (Matrix.diagonal ![lam₁, lam₂])).IsHurwitzStable ↔
      (Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).trace < 1 := by
  intro x; let M := modePencil (crosstalkJacobianA p x u) (crosstalkJacobianB p x u)
    crosstalkJacobianC (Matrix.diagonal ![lam₁, lam₂])
  have htr : M.trace = -3 := by
    simp only [M, modePencil_def, Matrix.trace_fin_three, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, crosstalkJacobianA_def, crosstalkJacobianB_def, crosstalkJacobianC_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; norm_num
  have hp2 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = 2 - M.det := by
    rw [Matrix.det_fin_three]; simp only [M, modePencil_def, crosstalkJacobianA_def,
      crosstalkJacobianB_def, crosstalkJacobianC_def, Matrix.add_apply, Matrix.of_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hA := isHurwitzStable_crosstalkJacobianA hp (crosstalkSteadyMap_mem_Icc hp u 0).1
    (crosstalkSteadyMap_mem_Icc hp u 1).1 u
  have hdetM : M.det = (crosstalkJacobianA p x u).det *
      (1 - (Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).trace) := by
    rw [det_modePencil_eq_det_mul_det_one_sub hA.isUnit
      (neg_mul_inv_mul_eq_crosstalkTransferJacobian hp u).symm,
      det_one_sub_diag_mul_crosstalkTransferJacobian]
  have hAdet := det_crosstalkJacobianA_le_neg_one hp (crosstalkSteadyMap_mem_Icc hp u 0).1
    (crosstalkSteadyMap_mem_Icc hp u 1).1 u
  rw [Matrix.isHurwitzStable_fin_three_iff_entries, htr, hp2,
    show (-3 < (0 : ℝ) ∧ 0 < 2 - M.det ∧ M.det < 0 ∧ -3 * (2 - M.det) < M.det) ↔ M.det < 0 from
      ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨by norm_num, by linarith, h, by linarith⟩⟩, hdetM]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩

theorem trace_diag_mul_crosstalkTransferJacobian_nonpos {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁)
    (h₂ : 0 ≤ lam₂) :
    (Matrix.diagonal ![lam₁, lam₂] * crosstalkTransferJacobian p u).trace ≤ 0 := by
  obtain ⟨h00, _, _, h11⟩ := crosstalkTransferJacobian_signs hp hu0 hu1
  rw [Matrix.trace_fin_two]
  simp only [Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
theorem isHurwitzStable_modePencil_crosstalk_of_nonneg {p : HillCrosstalkParams} (hp : p.AllPos)
    {u : Fin 2 → ℝ} (hu0 : 0 < u 0) (hu1 : 0 < u 1) {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁)
    (h₂ : 0 ≤ lam₂) :
    let x := crosstalkSteadyMap p u
    (modePencil (crosstalkJacobianA p x u) (crosstalkJacobianB p x u) crosstalkJacobianC
      (Matrix.diagonal ![lam₁, lam₂])).IsHurwitzStable :=
  (isHurwitzStable_modePencil_crosstalk_iff hp u lam₁ lam₂).mpr
    (by linarith [trace_diag_mul_crosstalkTransferJacobian_nonpos hp hu0 hu1 h₁ h₂])

theorem exists_pos_eigenvalue_globalJacobian_crosstalk_bilayer {L₁ L₂ : Type*} [Fintype L₁]
    [DecidableEq L₁] [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] {p : HillCrosstalkParams}
    (hp : p.AllPos) {a : Fin 2 → ℝ} {W : Fin 2 → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (a k)) (W k))
    (htr : 1 < (laminarDiag a a * crosstalkTransferJacobian p (crosstalkHSSInput p)).trace) :
    let A := crosstalkJacobianA p (crosstalkHSS p) (crosstalkHSSInput p)
    let B := crosstalkJacobianB p (crosstalkHSS p) (crosstalkHSSInput p)
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian W A B crosstalkJacobianC).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian W A B crosstalkJacobianC).IsHurwitzStable := by
  intro A B; let v : L₁ ⊕ L₂ → ℝ := bilayerLiftMatrix L₁ L₂ *ᵥ ![1, -1]
  obtain ⟨u₁⟩ := ‹Nonempty L₁›
  have hv0 : v ≠ 0 := fun h ↦ by have h1 := congr_fun h (Sum.inl u₁); simp [v] at h1
  have hv_eig : ∀ k : Fin 2, W k *ᵥ v = laminarEigenvalue (a k) (a k) • v := fun k ↦ by
    have hred : reducedBilayerMatrix (a k) (a k) *ᵥ ![1, -1] =
        laminarEigenvalue (a k) (a k) • ![1, -1] := by
      ext c; fin_cases c <;> simp [Matrix.mulVec, dotProduct, laminarEigenvalue_def] <;> ring
    dsimp [v]; rw [Matrix.mulVec_mulVec, mul_bilayerLiftMatrix_iff.mpr (hEq k),
      ← Matrix.mulVec_mulVec, hred, Matrix.mulVec_smul]
  have hA := isHurwitzStable_crosstalkJacobianA hp (crosstalkHSS_mem_Ioo hp 0).1.le
    (crosstalkHSS_mem_Ioo hp 1).1.le (crosstalkHSSInput p)
  have hDT : crosstalkTransferJacobian p (crosstalkHSSInput p) =
      -crosstalkJacobianC * A⁻¹ * B := by
    simpa [A, B, crosstalkSteadyMap_crosstalkHSSInput hp] using
      (neg_mul_inv_mul_eq_crosstalkTransferJacobian hp (crosstalkHSSInput p)).symm
  rw [← show ![W 0, W 1] = W by ext k; fin_cases k <;> rfl]
  refine dido_instability_of_common_eigenvector hA hDT hv0 (hv_eig 0) (hv_eig 1) ?_
  have hd : Matrix.diagonal ![laminarEigenvalue (a 0) (a 0), laminarEigenvalue (a 1) (a 1)] =
      laminarDiag a a := by ext i j; fin_cases i <;> fin_cases j <;> simp [laminarEigenvalue_def]
  rw [hd, Matrix.det_mul, det_crosstalkTransferJacobian, mul_zero, sub_zero]; exact htr
/-- Layer best-response Hill product given self weight `c` and layer states `(s, t)`. -/
noncomputable def crosstalkBestResponseProd (p : HillCrosstalkParams) (c : Fin 2 → ℝ)
    (s t : ℝ) : ℝ :=
  hillRep p.β₁ p.h₁ (c 0 * hillAct p.α₂ p.k₂ s + (1 - c 0) * hillAct p.α₂ p.k₂ t) *
    hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ s) *
    hillAct p.α₁ p.k₁ (c 1 * hillRep p.β₃ p.h₃ s + (1 - c 1) * hillRep p.β₃ p.h₃ t)
private lemma bestResponseProd_props {p : HillCrosstalkParams} (hp : p.AllPos) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) :
    Continuous (fun q : ℝ × ℝ ↦ crosstalkBestResponseProd p c q.1 q.2) ∧
      (∀ t, Antitone (fun s ↦ crosstalkBestResponseProd p c s t)) ∧
      (∀ s, Antitone (fun t ↦ crosstalkBestResponseProd p c s t)) ∧
      (∀ s t, crosstalkBestResponseProd p c s t ∈ Ioo (0 : ℝ) 1) := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  have hc0 := hc 0; have hc1 := hc 1
  have cf₂1 := (continuous_hillAct hα₂ hk₂).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cf₂2 := (continuous_hillAct hα₂ hk₂).comp (continuous_snd (X := ℝ) (Y := ℝ))
  have cg₃1 := (continuous_hillRep hβ₃ hh₃).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cg₃2 := (continuous_hillRep hβ₃ hh₃).comp (continuous_snd (X := ℝ) (Y := ℝ))
  refine ⟨(((continuous_hillRep hβ₁ hh₁).comp
      ((continuous_const.mul cf₂1).add (continuous_const.mul cf₂2))).mul
      ((continuous_hillRep hβ₂ hh₂).comp cf₂1)).mul ((continuous_hillAct hα₁ hk₁).comp
        ((continuous_const.mul cg₃1).add (continuous_const.mul cg₃2))),
    fun t x y hxy ↦ ?_, fun s x y hxy ↦ ?_, fun s t ↦ ?_⟩
  · exact mul_le_mul (mul_le_mul (antitone_hillRep hβ₁ hh₁ (by
        linarith [mul_le_mul_of_nonneg_left (monotone_hillAct hα₂ hk₂ hxy) hc0.1]))
      (antitone_hillRep hβ₂ hh₂ (monotone_hillAct hα₂ hk₂ hxy)) (hillRep_mem_Ioc hβ₂ hh₂ _).1.le
      (hillRep_mem_Ioc hβ₁ hh₁ _).1.le) (monotone_hillAct hα₁ hk₁ (by
        linarith [mul_le_mul_of_nonneg_left (antitone_hillRep hβ₃ hh₃ hxy) hc1.1]))
      (hillAct_mem_Ico hα₁ hk₁ _).1
      (mul_nonneg (hillRep_mem_Ioc hβ₁ hh₁ _).1.le (hillRep_mem_Ioc hβ₂ hh₂ _).1.le)
  · have hm1 := mul_le_mul_of_nonneg_left (monotone_hillAct hα₂ hk₂ hxy) (sub_nonneg.mpr hc0.2)
    have hm2 := mul_le_mul_of_nonneg_left (antitone_hillRep hβ₃ hh₃ hxy) (sub_nonneg.mpr hc1.2)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (antitone_hillRep hβ₁ hh₁ (by linarith))
      (hillRep_mem_Ioc hβ₂ hh₂ _).1.le) (monotone_hillAct hα₁ hk₁ (by linarith))
      (hillAct_mem_Ico hα₁ hk₁ _).1
      (mul_nonneg (hillRep_mem_Ioc hβ₁ hh₁ _).1.le (hillRep_mem_Ioc hβ₂ hh₂ _).1.le)
  · have hg₃s := (hillRep_mem_Ioc hβ₃ hh₃ s).1; have hg₃t := (hillRep_mem_Ioc hβ₃ hh₃ t).1
    have hu1 : 0 < c 1 * hillRep p.β₃ p.h₃ s + (1 - c 1) * hillRep p.β₃ p.h₃ t := by
      rcases eq_or_lt_of_le hc1.1 with h0 | hcpos
      · rw [← h0]; linarith
      · linarith [mul_pos hcpos hg₃s, mul_nonneg (sub_nonneg.mpr hc1.2) hg₃t.le]
    exact prod_three_mem_Ioo
      (hillRep_mem_Ioc hβ₁ hh₁ (c 0 * hillAct p.α₂ p.k₂ s + (1 - c 0) * hillAct p.α₂ p.k₂ t))
      (hillRep_mem_Ioc hβ₂ hh₂ (hillAct p.α₂ p.k₂ s)) (hillAct_mem_Ioo hα₁ hk₁ hu1)
private lemma continuous_fst_of_prod {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun q : ℝ × ℝ ↦ f q.1 q.2) (t : ℝ) : Continuous fun s ↦ f s t :=
  hf.comp (continuous_id.prodMk continuous_const)
theorem existsUnique_crosstalkBestResponse {p : HillCrosstalkParams} (hp : p.AllPos)
    {c : Fin 2 → ℝ} (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃! s : ℝ, crosstalkBestResponseProd p c s t - s = 0 := by
  obtain ⟨hcont, hanti_s, _, hIoo⟩ := bestResponseProd_props hp hc
  exact existsUnique_antitone_fixedPt (continuous_fst_of_prod hcont t)
    (hanti_s t) (hIoo 0 t).1.le (hIoo 1 t).2
/-- One-dimensional layer best-response map solving the reduced first-coordinate steady-state
equation given the opposite layer state `t`. -/
noncomputable def crosstalkBestResponse (p : HillCrosstalkParams) (c : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  @dite _ (p.AllPos ∧ ∀ k, c k ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_crosstalkBestResponse h.1 h.2 t)) (fun _ ↦ 0)
theorem crosstalkBestResponse_def (p : HillCrosstalkParams) (c : Fin 2 → ℝ) (t : ℝ) :
    crosstalkBestResponse p c t = @dite _ (p.AllPos ∧ ∀ k, c k ∈ Icc (0 : ℝ) 1)
      (Classical.propDecidable _)
      (fun h ↦ Classical.choose (existsUnique_crosstalkBestResponse h.1 h.2 t))
      (fun _ ↦ 0) := by rfl
theorem crosstalkBestResponse_spec {p : HillCrosstalkParams} (hp : p.AllPos) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    hillRep p.β₁ p.h₁ (c 0 * hillAct p.α₂ p.k₂ (crosstalkBestResponse p c t) +
        (1 - c 0) * hillAct p.α₂ p.k₂ t) *
      hillRep p.β₂ p.h₂ (hillAct p.α₂ p.k₂ (crosstalkBestResponse p c t)) *
      hillAct p.α₁ p.k₁ (c 1 * hillRep p.β₃ p.h₃ (crosstalkBestResponse p c t) +
        (1 - c 1) * hillRep p.β₃ p.h₃ t) - crosstalkBestResponse p c t = 0 := by
  change crosstalkBestResponseProd p c (crosstalkBestResponse p c t) t -
    crosstalkBestResponse p c t = 0
  rw [crosstalkBestResponse_def, dite_eq_left_of_eq_true (eq_true ⟨hp, hc⟩)]
  exact (Classical.choose_spec (existsUnique_crosstalkBestResponse hp hc t)).1
theorem crosstalkBestResponse_mem_Ioo {p : HillCrosstalkParams} (hp : p.AllPos) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) (t : ℝ) : crosstalkBestResponse p c t ∈ Ioo (0 : ℝ) 1 := by
  rw [← sub_eq_zero.mp (crosstalkBestResponse_spec hp hc t)]
  exact (bestResponseProd_props hp hc).2.2.2 _ t
theorem crosstalkBestResponse_crosstalkHSSScalar {p : HillCrosstalkParams} (hp : p.AllPos)
    {c : Fin 2 → ℝ} (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) :
    crosstalkBestResponse p c (crosstalkHSSScalar p) = crosstalkHSSScalar p := by
  rw [crosstalkBestResponse_def, dite_eq_left_of_eq_true (eq_true ⟨hp, hc⟩)]
  refine ((Classical.choose_spec (existsUnique_crosstalkBestResponse hp hc
    (crosstalkHSSScalar p))).2 (crosstalkHSSScalar p) ?_).symm
  simpa [crosstalkBestResponseProd, ← add_mul, crosstalkHSSResidual_def] using
    crosstalkHSSResidual_crosstalkHSSScalar hp
theorem antitone_crosstalkBestResponse {p : HillCrosstalkParams} (hp : p.AllPos) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) : Antitone (crosstalkBestResponse p c) := by
  obtain ⟨_, hanti_s, hanti_t, _⟩ := bestResponseProd_props hp hc; intro t₁ t₂ ht; by_contra! hlt
  have h1 := sub_eq_zero.mp (crosstalkBestResponse_spec hp hc t₂)
  have h2 := sub_eq_zero.mp (crosstalkBestResponse_spec hp hc t₁)
  change crosstalkBestResponseProd p c _ _ = _ at h1 h2
  linarith [hanti_s t₂ hlt.le, hanti_t (crosstalkBestResponse p c t₁) ht]
theorem continuous_crosstalkBestResponse {p : HillCrosstalkParams} (hp : p.AllPos) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) : Continuous (crosstalkBestResponse p c) := by
  obtain ⟨hcont, hanti_s, _, _⟩ := bestResponseProd_props hp hc
  rw [continuous_iff_continuousAt]; intro t₀; let s₀ := crosstalkBestResponse p c t₀
  have hs₀ : crosstalkBestResponseProd p c s₀ t₀ = s₀ :=
    sub_eq_zero.mp (crosstalkBestResponse_spec hp hc t₀)
  have hlip := implicit_antitone_lip (s₀ := s₀) hanti_s (crosstalkBestResponse_spec hp hc)
  have hgt : Continuous fun t ↦ |crosstalkBestResponseProd p c s₀ t - s₀| :=
    ((hcont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa [Real.norm_eq_abs] using hlip t)
    (by simpa [hs₀] using (hgt.continuousAt (x := t₀)).tendsto)
theorem hasDerivAt_crosstalkBestResponse_crosstalkHSSScalar {p : HillCrosstalkParams}
    (hp : p.AllPos) {c : Fin 2 → ℝ} (hc : ∀ k, c k ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (crosstalkBestResponse p c)
      (((1 - c 0) * crosstalkTransferJacobian p (crosstalkHSSInput p) 0 0 +
          (1 - c 1) * crosstalkTransferJacobian p (crosstalkHSSInput p) 1 1) /
        (1 - c 0 * crosstalkTransferJacobian p (crosstalkHSSInput p) 0 0 -
          c 1 * crosstalkTransferJacobian p (crosstalkHSSInput p) 1 1))
      (crosstalkHSSScalar p) := by
  have ⟨hα₁, hα₂, hβ₁, hβ₂, hβ₃, hk₁, hk₂, hh₁, hh₂, hh₃⟩ := hp
  let s₀ := crosstalkHSSScalar p; let x := crosstalkHSS p; let u := crosstalkHSSInput p
  let DT := crosstalkTransferJacobian p u
  have hs₀_pos : 0 < s₀ := (crosstalkHSSScalar_mem_Ioo hp).1
  have hu0_pos := (crosstalkHSSInput_mem_Ioo hp 0).1
  have hu1_pos := (crosstalkHSSInput_mem_Ioo hp 1).1
  let p₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let p₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf₂1 := (hasDerivAt_hillAct_eq hα₂ hk₂ hs₀_pos).comp_hasFDerivAt (s₀, s₀) p₁.hasFDerivAt
  have hf₂2 := (hasDerivAt_hillAct_eq hα₂ hk₂ hs₀_pos).comp_hasFDerivAt (s₀, s₀) p₂.hasFDerivAt
  have hg₃1 := (hasDerivAt_hillRep_eq hβ₃ hh₃ hs₀_pos).comp_hasFDerivAt (s₀, s₀) p₁.hasFDerivAt
  have hg₃2 := (hasDerivAt_hillRep_eq hβ₃ hh₃ hs₀_pos).comp_hasFDerivAt (s₀, s₀) p₂.hasFDerivAt
  have hg₁ := HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillRep p.β₁ p.h₁) (s₀, s₀)
    (hasDerivAt_hillRep_eq hβ₁ hh₁ hu0_pos)
    ((hf₂1.const_mul (c 0)).add (hf₂2.const_mul (1 - c 0))) (by simp [s₀, p₁, p₂, ← add_mul])
  have hg₂ := HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillRep p.β₂ p.h₂) (s₀, s₀)
    (hasDerivAt_hillRep_eq hβ₂ hh₂ hu0_pos) hf₂1 (by simp [s₀, p₁])
  have hf₁ := HasDerivAt.comp_hasFDerivAt_of_eq (h₂ := hillAct p.α₁ p.k₁) (s₀, s₀)
    (hasDerivAt_hillAct_eq hα₁ hk₁ hu1_pos)
    ((hg₃1.const_mul (c 1)).add (hg₃2.const_mul (1 - c 1))) (by simp [s₀, p₁, p₂, ← add_mul])
  set Adet := (crosstalkJacobianA p x u).det with hAdet_def
  have hAdet_ne : Adet ≠ 0 := by
    rw [hAdet_def]; linarith [det_crosstalkJacobianA_lt_neg_one (x := x) (u := u) hp hs₀_pos
      (by simpa [x, u] using hu0_pos) hu1_pos]
  have hden_pos : 0 < 1 - c 0 * DT 0 0 - c 1 * DT 1 1 := by
    obtain ⟨h00, _, _, h11⟩ := crosstalkTransferJacobian_signs hp hu0_pos hu1_pos
    nlinarith [(hc 0).1, (hc 1).1]
  let Φ₁ := Adet * (1 - c 0 * DT 0 0 - c 1 * DT 1 1)
  let Φ₂ := -Adet * ((1 - c 0) * DT 0 0 + (1 - c 1) * DT 1 1)
  have hd := hasDerivAt_of_implicit_antitone (Φ₁ := Φ₁) (Φ₂ := Φ₂)
    (bestResponseProd_props hp hc).2.1 (crosstalkBestResponse_spec hp hc)
    (crosstalkBestResponse_crosstalkHSSScalar hp hc) (((hg₁.mul hg₂).mul hf₁).sub p₁.hasFDerivAt)
    (fun d₁ d₂ ↦ by
      dsimp [Φ₁, Φ₂, DT, p₁, p₂]
      rw [crosstalkTransferJacobian_def, crosstalkSteadyMap_crosstalkHSSInput hp,
        show (crosstalkJacobianA p (crosstalkHSS p) u).det = Adet from hAdet_def.symm]
      simp only [crosstalkTransferNumer, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, inv_eq_one_div]
      field_simp [hAdet_ne]; rw [hAdet_def, det_crosstalkJacobianA]
      simp only [x, u, s₀, crosstalkHSS_zero, crosstalkHSS_one, crosstalkHSSInput_zero,
        crosstalkHSSInput_one]; ring_nf) (mul_ne_zero hAdet_ne hden_pos.ne')
  exact hd.congr_deriv (by dsimp [Φ₁, Φ₂, DT, u]; field_simp [hAdet_ne, hden_pos.ne'])
theorem exists_contrasting_steadyState_reduced_crosstalk {p : HillCrosstalkParams} (hp : p.AllPos)
    {a b : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1) (hb : ∀ k, b k ∈ Icc (0 : ℝ) 1)
    (htr : 1 < (laminarDiag a b * crosstalkTransferJacobian p (crosstalkHSSInput p)).trace) :
    ∃ s₁ ∈ Ioo (0 : ℝ) (crosstalkHSSScalar p), ∃ s₂ ∈ Ioo (crosstalkHSSScalar p) 1,
      let xRed : Fin 2 × Fin 3 → ℝ := fun q ↦
        if q.1 = 0 then ![s₁, hillAct p.α₂ p.k₂ s₁, hillRep p.β₃ p.h₃ s₁] q.2
        else ![s₂, hillAct p.α₂ p.k₂ s₂, hillRep p.β₃ p.h₃ s₂] q.2
      (crosstalkIOSystem p).IsSteadyState (fun k ↦ reducedBilayerMatrix (a k) (b k)) xRed ∧
        (fun s ↦ xRed (0, s)) ≠ (fun s ↦ xRed (1, s)) := by
  let s₀ := crosstalkHSSScalar p; let DT := crosstalkTransferJacobian p (crosstalkHSSInput p)
  have hs₀_mem := crosstalkHSSScalar_mem_Ioo hp
  obtain ⟨hq0, _, _, hq1⟩ := crosstalkTransferJacobian_signs hp
    (crosstalkHSSInput_mem_Ioo hp 0).1 (crosstalkHSSInput_mem_Ioo hp 1).1
  let da := ((1 - a 0) * DT 0 0 + (1 - a 1) * DT 1 1) / (1 - a 0 * DT 0 0 - a 1 * DT 1 1)
  let db := ((1 - b 0) * DT 0 0 + (1 - b 1) * DT 1 1) / (1 - b 0 * DT 0 0 - b 1 * DT 1 1)
  have hda : HasDerivAt (crosstalkBestResponse p a) da (crosstalkBestResponse p b s₀) := by
    rw [show crosstalkBestResponse p b s₀ = s₀ from
      crosstalkBestResponse_crosstalkHSSScalar hp hb]
    exact hasDerivAt_crosstalkBestResponse_crosstalkHSSScalar hp ha
  let G : ℝ → ℝ := fun s ↦ crosstalkBestResponse p a (crosstalkBestResponse p b s) - s
  have hcomp : HasDerivAt G (da * db - 1) s₀ :=
    (HasDerivAt.comp s₀ hda (hasDerivAt_crosstalkBestResponse_crosstalkHSSScalar hp hb)).sub
      (hasDerivAt_id s₀)
  have hm_pos : 0 < da * db - 1 := by
    have hden_a : 0 < 1 - a 0 * DT 0 0 - a 1 * DT 1 1 := by nlinarith [(ha 0).1, (ha 1).1]
    have hden_b : 0 < 1 - b 0 * DT 0 0 - b 1 * DT 1 1 := by nlinarith [(hb 0).1, (hb 1).1]
    have htr_eq : (laminarDiag a b * DT).trace =
        (a 0 + b 0 - 1) * DT 0 0 + (a 1 + b 1 - 1) * DT 1 1 := by
      rw [laminarDiag_def, Matrix.trace_fin_two]
      simp [Matrix.diagonal_mul, laminarEigenvalue_def]
    have h1lt : 1 < da * db := by
      dsimp [da, db]; rw [div_mul_div_comm, one_lt_div (mul_pos hden_a hden_b)]
      have hpos : 0 < (1 - DT 0 0 - DT 1 1) * ((laminarDiag a b * DT).trace - 1) :=
        mul_pos (by linarith) (by linarith)
      rw [htr_eq] at hpos; linarith [show ((1 - a 0) * DT 0 0 + (1 - a 1) * DT 1 1) *
        ((1 - b 0) * DT 0 0 + (1 - b 1) * DT 1 1) - (1 - a 0 * DT 0 0 - a 1 * DT 1 1) *
          (1 - b 0 * DT 0 0 - b 1 * DT 1 1) = (1 - DT 0 0 - DT 1 1) *
            (((a 0 + b 0 - 1) * DT 0 0 + (a 1 + b 1 - 1) * DT 1 1) - 1) by ring]
    linarith
  have hG0 : 0 < G 0 := by
    dsimp [G]; linarith [(crosstalkBestResponse_mem_Ioo hp ha (crosstalkBestResponse p b 0)).1]
  have hGs₀ : G s₀ = 0 := by dsimp [G, s₀]; simp [crosstalkBestResponse_crosstalkHSSScalar hp ha,
    crosstalkBestResponse_crosstalkHSSScalar hp hb]
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hcomp).bound (half_pos hm_pos))
  let shi : ℝ := s₀ - min (ε / 2) (s₀ / 2)
  have hshi_mem : shi ∈ Ioo 0 s₀ := by
    have hm := lt_min (half_pos hε_pos) (half_pos hs₀_mem.1)
    have hm2 : min (ε / 2) (s₀ / 2) ≤ s₀ / 2 := min_le_right _ _
    exact ⟨by dsimp [shi]; linarith, by dsimp [shi]; linarith⟩
  have hG_shi : G shi < 0 := by
    have hdist : dist shi s₀ < ε := by
      rw [Real.dist_eq, show shi - s₀ = -min (ε / 2) (s₀ / 2) by dsimp [shi]; ring, abs_neg,
        abs_of_pos (lt_min (half_pos hε_pos) (half_pos hs₀_mem.1))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have hbnd_raw := hε hdist
    simp only [hGs₀, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hbnd_raw
    have hbnd := (abs_le.mp hbnd_raw).2
    rw [abs_of_neg (show shi - s₀ < 0 by linarith [hshi_mem.2])] at hbnd
    change G shi - _ ≤ _ at hbnd; nlinarith [hshi_mem.2]
  have hG_cont : Continuous G := ((continuous_crosstalkBestResponse hp ha).comp
    (continuous_crosstalkBestResponse hp hb)).sub continuous_id
  obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ :=
    intermediate_value_Icc' hshi_mem.1.le hG_cont.continuousOn ⟨hG_shi.le, hG0.le⟩
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_Icc.1 fun h0 ↦ by subst h0; linarith
  have hs₁_lt : s₁ < s₀ := lt_of_le_of_lt hs₁_Icc.2 hshi_mem.2
  let s₂ := crosstalkBestResponse p b s₁
  have hs₁_br : crosstalkBestResponse p a s₂ = s₁ := sub_eq_zero.mp hs₁_eq
  have hs₂_gt : s₀ < s₂ := lt_of_le_of_ne
    (by simpa [s₀, s₂, crosstalkBestResponse_crosstalkHSSScalar hp hb] using
      antitone_crosstalkBestResponse hp hb hs₁_lt.le) fun heq ↦ by
      linarith [show s₁ = s₀ by
        rw [← hs₁_br, ← heq, crosstalkBestResponse_crosstalkHSSScalar hp ha]]
  refine ⟨s₁, ⟨hs₁_pos, hs₁_lt⟩, s₂, ⟨hs₂_gt, (crosstalkBestResponse_mem_Ioo hp hb s₁).2⟩, ?_⟩
  intro xRed; refine ⟨?_, fun h ↦ by have h0 := congr_fun h 0; simp [xRed] at h0; linarith⟩
  rw [IOSystem.isSteadyState_iff]; ext ⟨c, i⟩
  have hin0 : ∀ j : Fin 2, (crosstalkIOSystem p).inputVec
      (fun k ↦ reducedBilayerMatrix (a k) (b k)) xRed (0, j) =
      if j = 0 then a 0 * hillAct p.α₂ p.k₂ s₁ + (1 - a 0) * hillAct p.α₂ p.k₂ s₂
      else a 1 * hillRep p.β₃ p.h₃ s₁ + (1 - a 1) * hillRep p.β₃ p.h₃ s₂ := fun j ↦ by
    fin_cases j <;> simp [IOSystem.inputVec_apply, Fin.sum_univ_two, xRed]
  have hin1 : ∀ j : Fin 2, (crosstalkIOSystem p).inputVec
      (fun k ↦ reducedBilayerMatrix (a k) (b k)) xRed (1, j) =
      if j = 0 then b 0 * hillAct p.α₂ p.k₂ s₂ + (1 - b 0) * hillAct p.α₂ p.k₂ s₁
      else b 1 * hillRep p.β₃ p.h₃ s₂ + (1 - b 1) * hillRep p.β₃ p.h₃ s₁ := fun j ↦ by
    fin_cases j <;> simp [IOSystem.inputVec_apply, Fin.sum_univ_two, xRed, add_comm]
  match c, i with
  | 0, 0 => simpa [IOSystem.vectorField_apply, hin0, xRed, hs₁_br] using
      crosstalkBestResponse_spec hp ha s₂
  | 1, 0 => simpa [IOSystem.vectorField_apply, hin1, xRed, s₂] using
      crosstalkBestResponse_spec hp hb s₁
  | 0, 1 | 0, 2 | 1, 1 | 1, 2 => simp [IOSystem.vectorField_apply, xRed]
theorem exists_contrasting_laminar_steadyState_crosstalk {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    {p : HillCrosstalkParams} (hp : p.AllPos) {a b : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1)
    (hb : ∀ k, b k ∈ Icc (0 : ℝ) 1) {W : Fin 2 → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (b k)) (W k))
    (htr : 1 < (laminarDiag a b * crosstalkTransferJacobian p (crosstalkHSSInput p)).trace) :
    ∃ x : (L₁ ⊕ L₂) × Fin 3 → ℝ, (crosstalkIOSystem p).IsSteadyState W x ∧
      (∀ u₁ u₁' : L₁, (fun s ↦ x (Sum.inl u₁, s)) = (fun s ↦ x (Sum.inl u₁', s))) ∧
      (∀ u₂ u₂' : L₂, (fun s ↦ x (Sum.inr u₂, s)) = (fun s ↦ x (Sum.inr u₂', s))) ∧
      (∀ (u₁ : L₁) (u₂ : L₂), (fun s ↦ x (Sum.inl u₁, s)) ≠ (fun s ↦ x (Sum.inr u₂, s))) := by
  obtain ⟨_, _, _, _, hss, hne⟩ := exists_contrasting_steadyState_reduced_crosstalk hp ha hb htr
  obtain ⟨hLift, hContrast⟩ :=
    (crosstalkIOSystem p).contrasting_steadyState_lift_reducedBilayerMatrix hEq hss hne
  exact ⟨_, hLift, fun _ _ ↦ by ext s; simp, fun _ _ ↦ by ext s; simp, hContrast⟩

end Papers.arxiv_2209_06753
