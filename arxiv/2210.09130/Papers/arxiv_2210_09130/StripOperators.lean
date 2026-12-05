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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2210_09130.TorusSobolev

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Circle.Multiplier
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Smooth Strip Profiles and Mass-Conserving Strip Control Operators

Smooth strip profiles `g₁, g₂` on `𝕋` with proper open positivity arcs, the horizontal and
vertical mean-removal operators `G₁, G₂`, the mass-conserving strip control operator `G` on
`H_p^s(𝕋²)`, and its spatial `L²(𝕋²)` integral representation and strip-support property under
standard Lean axioms, formalizing Section 1 (`\eqref{wcont}`–`\eqref{opl}`) of `arXiv:2210.09130`.

## Main declarations

* Strip profiles & concrete witness: `Papers.arxiv_2210_09130.IsStripWeight`,
  `Papers.arxiv_2210_09130.canonicalStripWeight`,
  `Papers.arxiv_2210_09130.isStripWeight_canonicalStripWeight`.
* Strip operators: `Papers.arxiv_2210_09130.stripOpG1`, `Papers.arxiv_2210_09130.stripOpG2`,
  `Papers.arxiv_2210_09130.mulFirstVar`, `Papers.arxiv_2210_09130.mulSecondVar`,
  `Papers.arxiv_2210_09130.stripOpG`, `Papers.arxiv_2210_09130.toL2Equiv_stripOpG_ae`,
  `Papers.arxiv_2210_09130.toL2Equiv_stripOpG_eq_zero_ae_off_strips`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 1
  (`\eqref{wcont}`–`\eqref{opl}`, Figure 1 `\label{regioncontrol}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Smooth Strip Profiles `g₁, g₂` and Concrete Non-Vacuity Witness -/

/-- Smooth strip weight `g ∈ C^∞(𝕋)` with `g ≥ 0`, `∫_𝕋 g dx = 1`, and proper open positivity arc
`(a, b) ⊂ ℝ` of length `< 2π` (`\eqref{med1}`–`\eqref{med2}`). -/
structure IsStripWeight (g : Circle2Pi → ℝ) : Prop where
  /-- Smoothness of the `2π`-periodic lift `x ↦ g(x mod 2π)` on `ℝ`. -/
  contDiff : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))
  /-- Pointwise nonnegativity on `Circle2Pi`. -/
  nonneg : ∀ z : Circle2Pi, 0 ≤ g z
  /-- Unit mass normalization `∫_𝕋 g(x) dx = 1`. -/
  integral_eq_one : ∫ z : Circle2Pi, g z ∂circleLebesgueMeasure = 1
  /-- Positivity set `{z ∈ 𝕋 | g(z) > 0}` is a proper open arc `(a, b)` of length `< 2π`. -/
  pos_arc : ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
    {z : Circle2Pi | 0 < g z} = (fun x : ℝ ↦ (x : Circle2Pi)) '' Set.Ioo a b

theorem isStripWeight_def (g : Circle2Pi → ℝ) : IsStripWeight g ↔
    ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi)) ∧ (∀ z : Circle2Pi, 0 ≤ g z) ∧
      (∫ z : Circle2Pi, g z ∂circleLebesgueMeasure = 1) ∧
      (∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
        {z : Circle2Pi | 0 < g z} = (fun x : ℝ ↦ (x : Circle2Pi)) '' Set.Ioo a b) :=
  ⟨fun h ↦ ⟨h.contDiff, h.nonneg, h.integral_eq_one, h.pos_arc⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem isStripWeight_iff (g : Circle2Pi → ℝ) : IsStripWeight g ↔
    ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi)) ∧ (∀ z : Circle2Pi, 0 ≤ g z) ∧
      (∫ z : Circle2Pi, g z ∂circleLebesgueMeasure = 1) ∧
      (∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
        {z : Circle2Pi | 0 < g z} = (fun x : ℝ ↦ (x : Circle2Pi)) '' Set.Ioo a b) :=
  isStripWeight_def g

theorem IsStripWeight.continuous {g : Circle2Pi → ℝ} (hg : IsStripWeight g) : Continuous g :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hg.contDiff.continuous

theorem IsStripWeight.contDiff_complex {g : Circle2Pi → ℝ} (hg : IsStripWeight g) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ((g (x : Circle2Pi) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg.contDiff

/-- Normalization `2π ĝ(0) = 1` (`\eqref{med1}`–`\eqref{med2}`). -/
theorem IsStripWeight.two_pi_mul_fourierCoeff_zero {g : Circle2Pi → ℝ} (hg : IsStripWeight g) :
    (2 * Real.pi : ℂ) * fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) 0 = 1 := by
  rw [fourierCoeff_circle2Pi_eq_integral, ← mul_assoc,
    mul_one_div_cancel (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')),
    one_mul, show (fun z : Circle2Pi ↦ fourier (-0) z * (g z : ℂ)) = fun z ↦ (g z : ℂ) from
      funext fun _ ↦ by simp,
    integral_complex_ofReal, hg.integral_eq_one, Complex.ofReal_one]

theorem IsStripWeight.fourierCoeff_zero {g : Circle2Pi → ℝ} (hg : IsStripWeight g) :
    fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) 0 = (1 / (2 * Real.pi) : ℂ) := by
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  exact mul_left_cancel₀ h2pi (hg.two_pi_mul_fourierCoeff_zero.trans (mul_one_div_cancel h2pi).symm)

/-- Pointwise Fourier coefficient bound `‖ĝ(m)‖ ≤ (2π)⁻¹` for `g ≥ 0` with `∫_𝕋 g = 1`. -/
theorem IsStripWeight.norm_fourierCoeff_le {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ) :
    ‖fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) m‖ ≤ 1 / (2 * Real.pi) := by
  rw [fourierCoeff_circle2Pi_eq_integral, norm_mul]
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, one_div]
  have hint : Integrable g circleLebesgueMeasure :=
    hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hle : ‖∫ z : Circle2Pi, fourier (-m) z * (g z : ℂ) ∂circleLebesgueMeasure‖ ≤
      ∫ z : Circle2Pi, g z ∂circleLebesgueMeasure :=
    norm_integral_le_of_norm_le hint (ae_of_all _ fun z : Circle2Pi ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hg.nonneg z)])
  rw [hnorm1]; rw [hg.integral_eq_one] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_one _)

theorem IsStripWeight.summable_rpow_mul_norm_fourierCoeff {g : Circle2Pi → ℝ}
    (hg : IsStripWeight g) (r : ℝ) :
    Summable fun m : ℤ ↦
      (1 + |(m : ℝ)|) ^ r * ‖fourierCoeff (fun z : Circle2Pi ↦ (g z : ℂ)) m‖ := by
  simpa only [TauCeti.CircleSobolev.weight_def] using
    TauCeti.CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
      (f := fun z : Circle2Pi ↦ (g z : ℂ)) hg.contDiff_complex r

section CanonicalWitness

private def bumpCenter : ContDiffBump (Real.pi : ℝ) where
  rIn := Real.pi / 4; rOut := Real.pi / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

private def normedBumpPi : ℝ → ℝ := bumpCenter.normed volume

private theorem normedBumpPi_eq_zero_of_notMem {x : ℝ}
    (hx : x ∉ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) : normedBumpPi x = 0 := by
  by_contra hne; have hmem : x ∈ Function.support normedBumpPi := hne
  rw [normedBumpPi, bumpCenter.support_normed_eq (μ := volume), Metric.mem_ball,
    Real.dist_eq, abs_lt] at hmem
  exact hx ⟨by linarith [hmem.1, show bumpCenter.rOut = Real.pi / 2 from rfl],
    by linarith [hmem.2, show bumpCenter.rOut = Real.pi / 2 from rfl]⟩

private theorem normedBumpPi_pos_iff (x : ℝ) :
    0 < normedBumpPi x ↔ x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
  ⟨fun hx ↦ by by_contra hnot; exact hx.ne' (normedBumpPi_eq_zero_of_notMem hnot), fun hx ↦ by
    have hmem : x ∈ Function.support normedBumpPi := by
      rw [normedBumpPi, bumpCenter.support_normed_eq (μ := volume), Metric.mem_ball,
        Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, show bumpCenter.rOut = Real.pi / 2 from rfl],
        by linarith [hx.2, show bumpCenter.rOut = Real.pi / 2 from rfl]⟩
    exact lt_of_le_of_ne (bumpCenter.nonneg_normed x) (Ne.symm hmem)⟩

/-- Concrete smooth strip profile on `Circle2Pi` with proper open positivity arc `(π/2, 3π/2)`. -/
def canonicalStripWeight : Circle2Pi → ℝ := QuotientAddGroup.automorphize normedBumpPi

private theorem canonicalStripWeight_coe (x : ℝ) :
    canonicalStripWeight (x : Circle2Pi) = ∑' k : ℤ, normedBumpPi (x + k • (2 * Real.pi)) :=
  AddCircle.automorphize_coe normedBumpPi x

private theorem canonicalStripWeight_coe_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    canonicalStripWeight (x : Circle2Pi) = normedBumpPi x := by
  rw [canonicalStripWeight_coe, tsum_eq_single 0 fun k hk ↦ ?_]
  · simp
  · refine normedBumpPi_eq_zero_of_notMem fun hmem ↦ hk ?_; rw [zsmul_eq_mul] at hmem
    have h1 : (-1 : ℝ) < k := by nlinarith [hx.2, hmem.1, Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [hx.1, hmem.2, Real.pi_pos]
    have hk1 : -1 < k := by exact_mod_cast h1
    have hk2 : k < 1 := by exact_mod_cast h2
    omega

/-- Positive witness: `canonicalStripWeight` satisfies `IsStripWeight`. -/
theorem isStripWeight_canonicalStripWeight : IsStripWeight canonicalStripWeight where
  contDiff := contDiff_iff_contDiffAt.2 fun x₀ ↦ by
    let N : ℕ := ⌈(|x₀| + 1 + 2 * Real.pi) / (2 * Real.pi)⌉₊
    let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hs : ∀ᶠ x in 𝓝 x₀, ∀ k ∉ s, normedBumpPi (x + k • (2 * Real.pi)) = 0 := by
      filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx k hk
      refine normedBumpPi_eq_zero_of_notMem fun hmem ↦ hk ?_
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hx_abs : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
      have h1 : |x + (k : ℝ) * (2 * Real.pi)| ≤ 3 * Real.pi / 2 := by
        rw [abs_le, ← show x + k • (2 * Real.pi) = x + (k : ℝ) * (2 * Real.pi) by
          simp [zsmul_eq_mul]]
        exact ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2]⟩
      have h2 : |(k : ℝ)| * (2 * Real.pi) ≤ |x + (k : ℝ) * (2 * Real.pi)| + |x| := by
        simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
          using norm_sub_le (x + (k : ℝ) * (2 * Real.pi)) x
      have hk_le : |(k : ℝ)| ≤ (N : ℝ) :=
        ((le_div_iff₀ Real.two_pi_pos).2 (by linarith [Real.pi_pos])).trans (Nat.le_ceil _)
      exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hk_le))
    have hcd : ContDiff ℝ ∞ fun x : ℝ ↦ ∑ k ∈ s, normedBumpPi (x + k • (2 * Real.pi)) :=
      ContDiff.sum fun k _ ↦ bumpCenter.contDiff_normed.comp (contDiff_id.add contDiff_const)
    exact hcd.contDiffAt.congr_of_eventuallyEq
      (hs.mono fun x hx ↦ (canonicalStripWeight_coe x).trans (tsum_eq_sum hx))
  nonneg z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    change 0 ≤ canonicalStripWeight (x : Circle2Pi)
    rw [canonicalStripWeight_coe]; exact tsum_nonneg fun _ ↦ bumpCenter.nonneg_normed _
  integral_eq_one := by
    rw [integral_circleLebesgueMeasure_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        canonicalStripWeight_coe_of_mem_Icc ⟨hx.1.le, hx.2⟩]
    have hfull : ∫ x in Set.Ioc 0 (2 * Real.pi), normedBumpPi x = ∫ x : ℝ, normedBumpPi x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        normedBumpPi_eq_zero_of_notMem fun hmem ↦
          hx ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
    rw [hfull]; exact bumpCenter.integral_normed (μ := volume)
  pos_arc := ⟨Real.pi / 2, 3 * Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    Set.ext fun z ↦ ⟨fun hz ↦ by
      let x : ℝ := AddCircle.equivIco (2 * Real.pi) 0 z
      have hx_coe : (x : Circle2Pi) = z := AddCircle.coe_equivIco
      have hx_mem : x ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨(AddCircle.equivIco (2 * Real.pi) 0 z).2.1,
          by linarith [(AddCircle.equivIco (2 * Real.pi) 0 z).2.2]⟩
      rw [Set.mem_ofPred_eq, ← hx_coe, canonicalStripWeight_coe_of_mem_Icc hx_mem,
        normedBumpPi_pos_iff] at hz; exact ⟨x, hz, hx_coe⟩,
      by rintro ⟨x, hx, rfl⟩
         rw [Set.mem_ofPred_eq, canonicalStripWeight_coe_of_mem_Icc
           ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩,
           normedBumpPi_pos_iff]; exact hx⟩⟩

/-- `canonicalStripWeight` vanishes outside its open positivity arc, e.g. at `0 ∈ 𝕋`. -/
theorem canonicalStripWeight_zero_eq_zero : canonicalStripWeight (0 : Circle2Pi) = 0 := by
  rw [← QuotientAddGroup.mk_zero, canonicalStripWeight_coe_of_mem_Icc ⟨le_rfl, Real.two_pi_pos.le⟩]
  exact normedBumpPi_eq_zero_of_notMem fun h ↦ by linarith [h.1, Real.pi_pos]

/-- Negative benchmark: the identically zero function is not a strip weight. -/
theorem not_isStripWeight_zero : ¬ IsStripWeight (fun _ : Circle2Pi ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h.integral_eq_one; simp at h1

end CanonicalWitness

/-! ### 2. Strip Control Operators `G₁`, `G₂`, Coordinate Multipliers, and `G` -/

private theorem sobolevWeight_stripOpG1_le (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight s k * ‖if k.1 = 0 then (0 : ℂ) else (1 / (2 * Real.pi) : ℂ) * u.coeff k‖ ≤
      (2 * Real.pi)⁻¹ * (sobolevWeight s k * ‖u.coeff k‖) := by
  split_ifs
  · rw [norm_zero, mul_zero]; positivity [sobolevWeight_nonneg s k]
  · rw [norm_mul, one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; exact le_of_eq (by ring)

/-- Horizontal mean-removal operator `G₁ : H_p^s(𝕋²) →L[ℂ] H_p^s(𝕋²)` (`\eqref{opG1}`). -/
def stripOpG1 (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if k.1 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) * u.coeff k,
        memℓp_of_forall_le (by positivity) (sobolevWeight_stripOpG1_le s u)⟩
      map_add' := fun u v ↦ by ext k; simp only [add_coeff]; split_ifs <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [smul_coeff, RingHom.id_apply]; split_ifs <;> simp [mul_left_comm] }
    (2 * Real.pi)⁻¹ fun u ↦ norm_le_of_forall_le (by positivity) (sobolevWeight_stripOpG1_le s u)

theorem stripOpG1_def (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (stripOpG1 s u).coeff k = if k.1 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem stripOpG1_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (stripOpG1 s u).coeff k = if k.1 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) * u.coeff k := by rfl

theorem norm_stripOpG1_le (s : ℝ) (u : TorusSobolev2 s) :
    ‖stripOpG1 s u‖ ≤ (2 * Real.pi)⁻¹ * ‖u‖ :=
  norm_le_of_forall_le (by positivity) (sobolevWeight_stripOpG1_le s u)

/-- Vertical mean-removal operator `G₂ : H_p^s(𝕋²) →L[ℂ] H_p^s(𝕋²)` (`\eqref{opG2}`). -/
def stripOpG2 (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    stripOpG1 s ∘L (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap

theorem stripOpG2_def (s : ℝ) (u : TorusSobolev2 s) :
    stripOpG2 s u = swapSobolev s (stripOpG1 s (swapSobolev s u)) := by rfl

@[simp, grind =] theorem stripOpG2_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (stripOpG2 s u).coeff k = if k.2 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) * u.coeff k := by
  simp [stripOpG2_def]

theorem norm_stripOpG2_le (s : ℝ) (u : TorusSobolev2 s) :
    ‖stripOpG2 s u‖ ≤ (2 * Real.pi)⁻¹ * ‖u‖ := by
  rw [stripOpG2_def, LinearIsometryEquiv.norm_map]
  exact (norm_stripOpG1_le s _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

@[simp, grind =] theorem inclusion_stripOpG1 {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁) :
    inclusion h (stripOpG1 s₁ u) = stripOpG1 s₂ (inclusion h u) := by ext k; simp

@[simp, grind =] theorem inclusion_stripOpG2 {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁) :
    inclusion h (stripOpG2 s₁ u) = stripOpG2 s₂ (inclusion h u) := by ext k; simp

private theorem shift2D_weight_le (s : ℝ) (m : ℤ × ℤ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight s k * ‖u.coeff (k - m)‖ ≤
      (1 + freqNorm m) ^ |s| * (sobolevWeight s (k - m) * ‖u.coeff (k - m)‖) := by
  rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [sub_add_cancel] using sobolevWeight_add_le s (k - m) m

private theorem memℓp_shift2D (s : ℝ) (m : ℤ × ℤ) (u : TorusSobolev2 s) :
    Memℓp (fun k ↦ sobolevWeight s k • u.coeff (k - m)) 2 := by
  have hsub : Memℓp (fun k ↦ sobolevWeight s (k - m) • u.coeff (k - m)) 2 := by
    have hu := u.memℓp; rw [memℓp_gen_iff (by norm_num)] at hu ⊢
    exact (Equiv.subRight m).summable_iff.2 hu
  refine (hsub.const_smul ((1 + freqNorm m) ^ |s|)).mono' fun k ↦ ?_
  have hrp : 0 ≤ (1 + freqNorm m) ^ |s| := Real.rpow_nonneg (by positivity [freqNorm_nonneg m]) |s|
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_sobolevWeight, norm_sobolevWeight,
    Real.norm_of_nonneg hrp]; exact shift2D_weight_le s m u k

private theorem norm_shift2D_le (s : ℝ) (m : ℤ × ℤ) (u : TorusSobolev2 s) :
    ‖(⟨fun k ↦ u.coeff (k - m), memℓp_shift2D s m u⟩ : TorusSobolev2 s)‖ ≤
      (1 + freqNorm m) ^ |s| * ‖u‖ := by
  have hu := (Equiv.subRight m).hasSum_iff.2 (hasSum_sq_sobolevWeight_mul_norm_coeff u)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (by positivity [freqNorm_nonneg m]) |s|) (norm_nonneg _))
    two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hasSum_sq_sobolevWeight_mul_norm_coeff _)
    (hu.mul_left _)
  dsimp only [Function.comp_def, Equiv.subRight_apply]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity [sobolevWeight_nonneg s k]) (shift2D_weight_le s m u k) 2

/-- Frequency shift operator `u ↦ e^{i m · z} u` on `TorusSobolev2 s`. -/
def shift2D (s : ℝ) (m : ℤ × ℤ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ u.coeff (k - m), memℓp_shift2D s m u⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((1 + freqNorm m) ^ |s|) (norm_shift2D_le s m)

theorem shift2D_def (s : ℝ) (m : ℤ × ℤ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (shift2D s m u).coeff k = u.coeff (k - m) := by rfl

@[simp, grind =] theorem shift2D_coeff (s : ℝ) (m : ℤ × ℤ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (shift2D s m u).coeff k = u.coeff (k - m) := by rfl

theorem opNorm_shift2D_le (s : ℝ) (m : ℤ × ℤ) : ‖shift2D s m‖ ≤ (1 + freqNorm m) ^ |s| :=
  ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (by positivity [freqNorm_nonneg m]) |s|) (norm_shift2D_le s m)

@[simp, grind =] theorem inclusion_shift2D {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (m : ℤ × ℤ)
    (u : TorusSobolev2 s₁) : inclusion h (shift2D s₁ m u) = shift2D s₂ m (inclusion h u) := by
  ext k; simp

/-- Multiplication by a smooth function `g(x)` of the first torus variable on `TorusSobolev2 s`. -/
def mulFirstVar (g : Circle2Pi → ℂ) (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  ∑' m : ℤ, fourierCoeff g m • shift2D s (m, 0)

theorem mulFirstVar_def (g : Circle2Pi → ℂ) (s : ℝ) :
    mulFirstVar g s = ∑' m : ℤ, fourierCoeff g m • shift2D s (m, 0) := by rfl

private theorem summable_mulFirstVar (g : Circle2Pi → ℂ)
    (hg : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))) (s : ℝ) :
    Summable fun m : ℤ ↦ fourierCoeff g m • shift2D s (m, 0) := by
  have hd : Summable fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖ := by
    simpa only [TauCeti.CircleSobolev.weight_def] using
      TauCeti.CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff (f := g) hg |s|
  refine Summable.of_norm_bounded hd fun m ↦ ?_
  rw [norm_smul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [freqNorm_snd_zero] using opNorm_shift2D_le s (m, 0)

theorem mulFirstVar_coeff {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))) (s : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (mulFirstVar g s u).coeff k = ∑' m : ℤ, fourierCoeff g m * u.coeff (k.1 - m, k.2) := by
  rw [mulFirstVar_def, ← coeffCLM_apply]
  have hsum := (((summable_mulFirstVar g hg s).hasSum.mapL
    (ContinuousLinearMap.apply ℂ _ u)).mapL (coeffCLM s k)).tsum_eq
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply,
    coeffCLM_apply, smul_coeff, shift2D_coeff, Prod.sub_def, Prod.fst_zero, Prod.snd_zero,
    sub_zero] using hsum.symm

theorem inclusion_mulFirstVar {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))) {s₂ s₁ : ℝ} (h : s₂ ≤ s₁)
    (u : TorusSobolev2 s₁) : inclusion h (mulFirstVar g s₁ u) = mulFirstVar g s₂ (inclusion h u) :=
  by ext k; simp [mulFirstVar_coeff hg]

/-- Multiplication by a smooth function `g(y)` of the second torus variable on `TorusSobolev2 s`. -/
def mulSecondVar (g : Circle2Pi → ℂ) (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    mulFirstVar g s ∘L (swapSobolev s).toContinuousLinearEquiv.toContinuousLinearMap

theorem mulSecondVar_def (g : Circle2Pi → ℂ) (s : ℝ) (u : TorusSobolev2 s) :
    mulSecondVar g s u = swapSobolev s (mulFirstVar g s (swapSobolev s u)) := by rfl

theorem mulSecondVar_coeff {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun y : ℝ ↦ g (y : Circle2Pi))) (s : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (mulSecondVar g s u).coeff k = ∑' m : ℤ, fourierCoeff g m * u.coeff (k.1, k.2 - m) := by
  rw [mulSecondVar_def, swapSobolev_coeff, mulFirstVar_coeff hg]
  exact tsum_congr fun m ↦ by simp

theorem inclusion_mulSecondVar {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun y : ℝ ↦ g (y : Circle2Pi))) {s₂ s₁ : ℝ} (h : s₂ ≤ s₁)
    (u : TorusSobolev2 s₁) :
    inclusion h (mulSecondVar g s₁ u) = mulSecondVar g s₂ (inclusion h u) := by
  ext k; simp [mulSecondVar_coeff hg]

private theorem norm_mulFirstVar_le {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))) (s : ℝ) (u : TorusSobolev2 s) :
    ‖mulFirstVar g s u‖ ≤ (∑' m : ℤ, (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖) * ‖u‖ := by
  have hd : Summable fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖ := by
    simpa only [TauCeti.CircleSobolev.weight_def] using
      TauCeti.CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff (f := g) hg |s|
  have hle (m : ℤ) : ‖fourierCoeff g m • shift2D s (m, 0)‖ ≤
      (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖ := by
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [freqNorm_snd_zero] using opNorm_shift2D_le s (m, 0)
  have hsn : Summable fun m : ℤ ↦ ‖fourierCoeff g m • shift2D s (m, 0)‖ :=
    hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm : ‖mulFirstVar g s‖ ≤ ∑' m : ℤ, (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖ := by
    rw [mulFirstVar_def]
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hd)
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))

private theorem norm_mulSecondVar_le {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun y : ℝ ↦ g (y : Circle2Pi))) (s : ℝ) (u : TorusSobolev2 s) :
    ‖mulSecondVar g s u‖ ≤ (∑' m : ℤ, (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff g m‖) * ‖u‖ := by
  rw [mulSecondVar_def, LinearIsometryEquiv.norm_map]
  exact (norm_mulFirstVar_le hg s (swapSobolev s u)).trans_eq (by
    rw [LinearIsometryEquiv.norm_map])

/-- Mass-conserving strip control operator `G(φ) = g₂(y) G₁(φ) + g₁(x) G₂(φ)` (`\eqref{opdef}`). -/
def stripOpG {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mulSecondVar (fun y ↦ (g₂ y : ℂ)) s (stripOpG1 s φ) +
          mulFirstVar (fun x ↦ (g₁ x : ℂ)) s (stripOpG2 s φ)
      map_add' := fun φ ψ ↦ by simp only [map_add, add_add_add_comm]
      map_smul' := fun c φ ↦ by simp only [RingHom.id_apply, map_smul, smul_add] }
    ((∑' m : ℤ, (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff (fun y ↦ (g₂ y : ℂ)) m‖) *
        (2 * Real.pi)⁻¹ +
      (∑' m : ℤ, (1 + |(m : ℝ)|) ^ |s| * ‖fourierCoeff (fun x ↦ (g₁ x : ℂ)) m‖) *
        (2 * Real.pi)⁻¹)
    fun φ ↦ (norm_add_le _ _).trans <| by
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add
        ((norm_mulSecondVar_le hg₂.contDiff_complex s _).trans
          (mul_le_mul_of_nonneg_left (norm_stripOpG1_le s φ) (tsum_nonneg fun _ ↦ by positivity)))
        ((norm_mulFirstVar_le hg₁.contDiff_complex s _).trans
          (mul_le_mul_of_nonneg_left (norm_stripOpG2_le s φ) (tsum_nonneg fun _ ↦ by positivity)))

theorem stripOpG_def {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) : stripOpG hg₁ hg₂ s =
      (mulSecondVar (fun y ↦ (g₂ y : ℂ)) s).comp (stripOpG1 s) +
        (mulFirstVar (fun x ↦ (g₁ x : ℂ)) s).comp (stripOpG2 s) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

theorem stripOpG_coeff {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) (φ : TorusSobolev2 s) (k : ℤ × ℤ) :
    (stripOpG hg₁ hg₂ s φ).coeff k =
      (if k.1 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) *
        ∑' m : ℤ, fourierCoeff (fun y ↦ (g₂ y : ℂ)) m * φ.coeff (k.1, k.2 - m)) +
      (if k.2 = 0 then 0 else (1 / (2 * Real.pi) : ℂ) *
        ∑' m : ℤ, fourierCoeff (fun x ↦ (g₁ x : ℂ)) m * φ.coeff (k.1 - m, k.2)) := by
  rw [stripOpG_def, add_apply, add_coeff, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    mulSecondVar_coeff (g := fun y ↦ (g₂ y : ℂ)) hg₂.contDiff_complex,
    mulFirstVar_coeff (g := fun x ↦ (g₁ x : ℂ)) hg₁.contDiff_complex]; congr 1
  · by_cases hk1 : k.1 = 0
    · simp [hk1]
    · simp only [stripOpG1_coeff, hk1, ↓reduceIte, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
  · by_cases hk2 : k.2 = 0
    · simp [hk2]
    · simp only [stripOpG2_coeff, hk2, ↓reduceIte, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring

/-- Boundedness of `G` on `H_p^s(𝕋²)` (`\eqref{opl}`). -/
theorem exists_norm_stripOpG_le {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) :
    ∃ C > 0, ∀ φ : TorusSobolev2 s, ‖stripOpG hg₁ hg₂ s φ‖ ≤ C * ‖φ‖ :=
  ⟨‖stripOpG hg₁ hg₂ s‖ + 1, by positivity, fun φ ↦
    (ContinuousLinearMap.le_opNorm _ φ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg φ))⟩

theorem inclusion_stripOpG {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) (φ : TorusSobolev2 s) :
    inclusion hs (stripOpG hg₁ hg₂ s φ) = stripOpG hg₁ hg₂ 0 (inclusion hs φ) := by
  rw [stripOpG_def, stripOpG_def, add_apply, add_apply, map_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    inclusion_mulSecondVar (g := fun y ↦ (g₂ y : ℂ)) hg₂.contDiff_complex hs,
    inclusion_stripOpG1 hs,
    inclusion_mulFirstVar (g := fun x ↦ (g₁ x : ℂ)) hg₁.contDiff_complex hs,
    inclusion_stripOpG2 hs]; rfl

/-- Coordinate-swap equivariance `swapSobolev s (G_{g₁, g₂} φ) = G_{g₂, g₁} (swapSobolev s φ)`. -/
theorem swapSobolev_stripOpG {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (φ : TorusSobolev2 s) :
    swapSobolev s (stripOpG hg₁ hg₂ s φ) = stripOpG hg₂ hg₁ s (swapSobolev s φ) := by
  ext k
  rw [swapSobolev_coeff, stripOpG_coeff, stripOpG_coeff, add_comm]
  congr 1 <;> simp [swapSobolev_coeff]

/-- Zero-mean conservation `(G φ)̂(0, 0) = 0` (`\eqref{wcont}`). -/
@[simp, grind =] theorem stripOpG_coeff_zero {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (φ : TorusSobolev2 s) :
    (stripOpG hg₁ hg₂ s φ).coeff (0, 0) = 0 := by rw [stripOpG_coeff]; simp

theorem stripOpG_mem_zeroMeanSubspace {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (φ : TorusSobolev2 s) :
    stripOpG hg₁ hg₂ s φ ∈ zeroMeanSubspace s := by
  rw [mem_zeroMeanSubspace]; exact stripOpG_coeff_zero hg₁ hg₂ s φ

@[simp, grind =] theorem stripOpG_constSobolev {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (c : ℂ) :
    stripOpG hg₁ hg₂ s (constSobolev s c) = 0 := by
  ext k; rw [stripOpG_coeff, zero_coeff]
  have hz1 (hk1 : k.1 ≠ 0) :
      (∑' m : ℤ, fourierCoeff (fun y ↦ (g₂ y : ℂ)) m * (constSobolev s c).coeff (k.1, k.2 - m)) =
        0 := (tsum_congr fun m ↦ by
    rw [constSobolev_coeff, ite_eq_right_iff.2 fun h ↦ absurd (Prod.ext_iff.1 h).1 hk1,
      mul_zero]).trans tsum_zero
  have hz2 (hk2 : k.2 ≠ 0) :
      (∑' m : ℤ, fourierCoeff (fun x ↦ (g₁ x : ℂ)) m * (constSobolev s c).coeff (k.1 - m, k.2)) =
        0 := (tsum_congr fun m ↦ by
    rw [constSobolev_coeff, ite_eq_right_iff.2 fun h ↦ absurd (Prod.ext_iff.1 h).2 hk2,
      mul_zero]).trans tsum_zero
  have ht1 : (if k.1 = 0 then (0 : ℂ) else (1 / (2 * Real.pi) : ℂ) *
      ∑' m : ℤ, fourierCoeff (fun y ↦ (g₂ y : ℂ)) m * (constSobolev s c).coeff (k.1, k.2 - m)) =
      0 := by
    by_cases hk1 : k.1 = 0 <;> [simp [hk1]; simp only [hk1, ↓reduceIte, hz1 hk1, mul_zero]]
  have ht2 : (if k.2 = 0 then (0 : ℂ) else (1 / (2 * Real.pi) : ℂ) *
      ∑' m : ℤ, fourierCoeff (fun x ↦ (g₁ x : ℂ)) m * (constSobolev s c).coeff (k.1 - m, k.2)) =
      0 := by
    by_cases hk2 : k.2 = 0 <;> [simp [hk2]; simp only [hk2, ↓reduceIte, hz2 hk2, mul_zero]]
  rw [ht1, ht2, add_zero]

@[simp, grind =] theorem adjoint_stripOpG_constSobolev {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (s : ℝ) (c : ℂ) :
    (stripOpG hg₁ hg₂ s).adjoint (constSobolev s c) = 0 := by
  apply ext_inner_right ℂ; intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, ← inner_conj_symm,
    (Submodule.mem_orthogonal _ _).1 (constSobolev_mem_orthogonal_zeroMeanSubspace s c) _
      (stripOpG_mem_zeroMeanSubspace hg₁ hg₂ s φ), map_zero]

/-! ### 3. Spatial `L²(𝕋²)` Integral Representation and Support Property -/

section L2Agreement

private theorem fourierCoeff_const_mul_fourier (c : ℂ) (m j : ℤ) :
    fourierCoeff (fun x : Circle2Pi ↦ c * fourier m x) j = if j = m then c else 0 := by
  have hrew : (fun x : Circle2Pi ↦ fourier (-j) x • (c * fourier m x)) =
      fun x ↦ c * fourier (m - j) x := by
    ext x; simp only [smul_eq_mul, show -j + m = m - j by ring, ← fourier_add, mul_left_comm]
  rw [fourierCoeff, hrew, integral_const_mul]
  have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)) 0 (m - j)
  rw [ContinuousMap.inner_toLp] at horth
  have hiff : (0 = m - j) ↔ (j = m) :=
    ⟨fun h ↦ (sub_eq_zero.1 h.symm).symm, fun h ↦ by rw [h, sub_self]⟩
  rw [show ∫ x : Circle2Pi, fourier (m - j) x ∂AddCircle.haarAddCircle =
    if j = m then 1 else 0 by simpa [fourier_zero, hiff] using horth]; split_ifs <;> simp

private theorem fourierCoeff_mul_fourier (g : Circle2Pi → ℂ) (m j : ℤ) :
    fourierCoeff (fun x : Circle2Pi ↦ g x * fourier m x) j = fourierCoeff g (j - m) := by
  rw [fourierCoeff, fourierCoeff]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_right_comm (fourier (-j) x), ← fourier_add,
    show -j + m = -(j - m) by ring]

/-- On `s = 0`, `mulFirstVar g 0` acts on `L²(𝕋²)` by `z ↦ g(z.1) * f(z)` a.e. -/
theorem toL2Equiv_mulFirstVar_ae {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun x : ℝ ↦ g (x : Circle2Pi))) (u : TorusSobolev2 0) :
    (toL2Equiv (mulFirstVar g 0 u) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ g z.1 * (toL2Equiv u : Torus2 → ℂ) z := by
  have hgc : Continuous g := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hg.continuous
  let gTop := ContinuousMap.toLp ⊤ torusLebesgueMeasure ℂ ⟨fun z ↦ g z.1, hgc.comp continuous_fst⟩
  let M : TorusSobolev2 0 →L[ℂ] TorusSobolev2 0 :=
    toL2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Lp.multiplicationOperator gTop ∘L toL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hM_ae (v : TorusSobolev2 0) :
      (toL2Equiv (M v) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
        fun z ↦ g z.1 * (toL2Equiv v : Torus2 → ℂ) z := by
    rw [show toL2Equiv (M v) = Lp.multiplicationOperator gTop (toL2Equiv v) by simp [M]]
    filter_upwards [Lp.multiplicationOperator_ae gTop (toL2Equiv v),
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) torusLebesgueMeasure
        ⟨fun z ↦ g z.1, hgc.comp continuous_fst⟩] with z hz1 hz2
    rw [hz1, hz2, smul_eq_mul]; rfl
  have hM_eq : mulFirstVar g 0 = M := by
    refine continuousLinearMap_ext_single fun k c ↦ toL2Equiv.injective <|
      eq_of_forall_torusFourierCoeff_eq fun j ↦ ?_
    have h1 : (toL2Equiv (M (single 0 k c)) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
        fun z ↦ (g z.1 * fourier k.1 z.1) * (c * fourier k.2 z.2) := by
      filter_upwards [hM_ae (single 0 k c), toL2Equiv_single_ae k c] with z hz1 hz2
      rw [hz1, hz2, torusChar_apply]; ring
    have hc : torusFourierCoeff (toL2Equiv (M (single 0 k c))) j =
        torusFourierCoeff (fun z ↦ (g z.1 * fourier k.1 z.1) * (c * fourier k.2 z.2)) j := by
      rw [torusFourierCoeff_def, torusFourierCoeff_def]; congr 1
      exact integral_congr_ae (h1.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [torusFourierCoeff_toL2Equiv, mulFirstVar_coeff hg, hc,
      torusFourierCoeff_tensor (fun x ↦ g x * fourier k.1 x) (fun y ↦ c * fourier k.2 y) j,
      fourierCoeff_mul_fourier, fourierCoeff_const_mul_fourier,
      tsum_eq_single (j.1 - k.1) fun m hm ↦ ?_]
    · simp only [single_coeff, sub_sub_cancel]; by_cases hj2 : j.2 = k.2
      · simp [hj2]
      · simp [show (k.1, j.2) ≠ k from fun h ↦ hj2 (Prod.ext_iff.1 h).2, hj2]
    · simp [show (j.1 - m, j.2) ≠ k from fun heq ↦ hm (by have := (Prod.ext_iff.1 heq).1; omega)]
  rw [hM_eq]; exact hM_ae u

/-- On `s = 0`, `mulSecondVar g 0` acts on `L²(𝕋²)` by `z ↦ g(z.2) * f(z)` a.e. -/
theorem toL2Equiv_mulSecondVar_ae {g : Circle2Pi → ℂ}
    (hg : ContDiff ℝ ∞ (fun y : ℝ ↦ g (y : Circle2Pi))) (u : TorusSobolev2 0) :
    (toL2Equiv (mulSecondVar g 0 u) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ g z.2 * (toL2Equiv u : Torus2 → ℂ) z := by
  rw [mulSecondVar_def]
  have hmp : MeasurePreserving Prod.swap torusLebesgueMeasure torusLebesgueMeasure := by
    rw [torusLebesgueMeasure_def]; exact Measure.measurePreserving_swap
  filter_upwards [toL2Equiv_swapSobolev_ae (mulFirstVar g 0 (swapSobolev 0 u)),
    hmp.quasiMeasurePreserving.ae_eq_comp (toL2Equiv_mulFirstVar_ae hg (swapSobolev 0 u)),
    hmp.quasiMeasurePreserving.ae_eq_comp (toL2Equiv_swapSobolev_ae u)] with z hz1 hz2 hz3
  dsimp only [Function.comp_def] at hz1 hz2 hz3; rw [hz1, hz2, hz3]; rfl

private theorem sq_integral_circleLebesgueMeasure_le {u : Circle2Pi → ℂ}
    (hu : Integrable u circleLebesgueMeasure)
    (hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) circleLebesgueMeasure) :
    ‖∫ x : Circle2Pi, u x ∂circleLebesgueMeasure‖ ^ 2 ≤
      2 * Real.pi * ∫ x : Circle2Pi, ‖u x‖ ^ 2 ∂circleLebesgueMeasure := by
  set c : ℝ := ∫ x : Circle2Pi, ‖u x‖ ∂circleLebesgueMeasure
  have hc_le : ‖∫ x : Circle2Pi, u x ∂circleLebesgueMeasure‖ ≤ c := norm_integral_le_integral_norm u
  suffices h : c ^ 2 ≤ 2 * Real.pi * ∫ x : Circle2Pi, ‖u x‖ ^ 2 ∂circleLebesgueMeasure from
    (pow_le_pow_left₀ (norm_nonneg _) hc_le 2).trans h
  have hnonneg : 0 ≤ ∫ x : Circle2Pi, (‖u x‖ - c / (2 * Real.pi)) ^ 2 ∂circleLebesgueMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x : Circle2Pi ↦ (‖u x‖ - c / (2 * Real.pi)) ^ 2) =
      fun x ↦ (‖u x‖ ^ 2 - (c / Real.pi) * ‖u x‖) + (c / (2 * Real.pi)) ^ 2 := by
    ext x; ring
  have hint1 : Integrable (fun x : Circle2Pi ↦ ‖u x‖ ^ 2 - (c / Real.pi) * ‖u x‖)
      circleLebesgueMeasure := hu2.sub (hu.norm.const_mul (c / Real.pi))
  rw [hexp, integral_add hint1 (integrable_const _),
    integral_sub hu2 (hu.norm.const_mul (c / Real.pi)), integral_const_mul, integral_const,
    circleLebesgueMeasure_real_univ, smul_eq_mul] at hnonneg
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have halg : (c / Real.pi) * c - 2 * Real.pi * (c / (2 * Real.pi)) ^ 2 = c ^ 2 / (2 * Real.pi) :=
    by field_simp; ring
  have h2 : c ^ 2 / (2 * Real.pi) ≤ ∫ x : Circle2Pi, ‖u x‖ ^ 2 ∂circleLebesgueMeasure := by
    linarith [hnonneg, halg]
  rwa [div_le_iff₀ Real.two_pi_pos, mul_comm] at h2

/-- On `s = 0`, `stripOpG1 0 φ` agrees a.e. with `(2π)⁻¹ f(x, y) - (2π)⁻² ∫_𝕋 f(x', y) dx'`
(`\eqref{opG1}`). -/
theorem toL2Equiv_stripOpG1_ae (φ : TorusSobolev2 0) :
    (toL2Equiv (stripOpG1 0 φ) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure] fun z ↦
      (1 / (2 * Real.pi) : ℂ) * (toL2Equiv φ : Torus2 → ℂ) z -
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ x' : Circle2Pi, (toL2Equiv φ : Torus2 → ℂ) (x', z.2) ∂circleLebesgueMeasure := by
  let f : Torus2 → ℂ := toL2Equiv φ
  have hf_int0 : Integrable f torusLebesgueMeasure :=
    (Lp.memLp (toL2Equiv φ)).integrable one_le_two
  have hf_int : Integrable f (circleLebesgueMeasure.prod circleLebesgueMeasure) := by
    rwa [← torusLebesgueMeasure_def]
  have hf_sq : Integrable (fun z ↦ ‖f z‖ ^ 2)
      (circleLebesgueMeasure.prod circleLebesgueMeasure) := by
    rw [← torusLebesgueMeasure_def]
    exact (Lp.memLp (toL2Equiv φ)).integrable_norm_pow two_ne_zero
  let gslice : Circle2Pi → ℂ := fun y ↦ ∫ x' : Circle2Pi, f (x', y) ∂circleLebesgueMeasure
  let hslice : Torus2 → ℂ := fun z ↦ gslice z.2
  have hmeas1 : AEStronglyMeasurable gslice circleLebesgueMeasure :=
    hf_int.integral_prod_right.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable hslice torusLebesgueMeasure := by
    rw [torusLebesgueMeasure_def]
    exact hmeas1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hg_sq : Integrable (fun y ↦ ‖gslice y‖ ^ 2) circleLebesgueMeasure := by
    refine Integrable.mono' (hf_sq.integral_prod_right.const_mul (2 * Real.pi))
      (hmeas1.norm.pow 2) ?_
    filter_upwards [((integrable_prod_iff' hf_int.aestronglyMeasurable).1 hf_int).1,
      ((integrable_prod_iff' hf_sq.aestronglyMeasurable).1 hf_sq).1] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_integral_circleLebesgueMeasure_le hy1 hy2
  have hmem : MemLp hslice 2 torusLebesgueMeasure := by
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
    rw [torusLebesgueMeasure_def]
    simpa only [one_mul, hslice] using (integrable_const (1 : ℝ)).mul_prod hg_sq
  let rhsFn : Torus2 → ℂ := fun z ↦
    (1 / (2 * Real.pi) : ℂ) * f z - (1 / (2 * Real.pi) ^ 2 : ℂ) * hslice z
  have hrhs_mem : MemLp rhsFn 2 torusLebesgueMeasure :=
    ((Lp.memLp (toL2Equiv φ)).const_mul _).sub (hmem.const_mul _)
  suffices heq : toL2Equiv (stripOpG1 0 φ) = hrhs_mem.toLp rhsFn by
    rw [heq]; exact hrhs_mem.coeFn_toLp
  refine eq_of_forall_torusFourierCoeff_eq fun k ↦ ?_
  rw [torusFourierCoeff_toL2Equiv, stripOpG1_coeff]
  have hfc : torusFourierCoeff (hrhs_mem.toLp rhsFn) k = torusFourierCoeff rhsFn k := by
    rw [torusFourierCoeff_def, torusFourierCoeff_def]; congr 1
    exact integral_congr_ae (hrhs_mem.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hfc, torusFourierCoeff_def]
  have hf_k : Integrable (fun z ↦ conj (torusChar k z) * f z) torusLebesgueMeasure :=
    hf_int0.norm.mono' ((torusChar k).continuous.star.aestronglyMeasurable.mul
      (Lp.memLp (toL2Equiv φ)).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [norm_mul, RCLike.norm_conj, norm_torusChar_apply, one_mul])
  have hh_k : Integrable (fun z ↦ conj (torusChar k z) * hslice z) torusLebesgueMeasure :=
    (hmem.integrable one_le_two).norm.mono'
      ((torusChar k).continuous.star.aestronglyMeasurable.mul hmeas) (ae_of_all _ fun z ↦ by
        rw [norm_mul, RCLike.norm_conj, norm_torusChar_apply, one_mul])
  have hsplit : (fun z : Torus2 ↦ conj (torusChar k z) * rhsFn z) = fun z ↦
      (1 / (2 * Real.pi) : ℂ) * (conj (torusChar k z) * f z) -
        (1 / (2 * Real.pi) ^ 2 : ℂ) * (conj (torusChar k z) * hslice z) := by
    ext z; dsimp only [rhsFn]; ring
  rw [hsplit, integral_sub (hf_k.const_mul _) (hh_k.const_mul _), integral_const_mul,
    integral_const_mul, mul_sub, ← mul_assoc, ← mul_assoc]
  have hterm1 : (1 / (2 * Real.pi) ^ 2 : ℂ) * (1 / (2 * Real.pi) : ℂ) *
      ∫ z : Torus2, conj (torusChar k z) * f z ∂torusLebesgueMeasure =
      (1 / (2 * Real.pi) : ℂ) * φ.coeff k := by
    rw [mul_comm (1 / (2 * Real.pi) ^ 2 : ℂ), mul_assoc, ← torusFourierCoeff_def,
      torusFourierCoeff_toL2Equiv]
  rw [hterm1]
  have hprod : ∫ z : Torus2, conj (torusChar k z) * hslice z ∂torusLebesgueMeasure =
      (∫ x : Circle2Pi, fourier (-k.1) x ∂circleLebesgueMeasure) *
        ∫ y : Circle2Pi, fourier (-k.2) y * gslice y ∂circleLebesgueMeasure := by
    rw [torusLebesgueMeasure_def, ← integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [hslice]
      rw [← torusChar_neg, torusChar_apply, Prod.fst_neg, Prod.snd_neg]; ring)
  have hint_four : ∫ x : Circle2Pi, fourier (-k.1) x ∂circleLebesgueMeasure =
      if k.1 = 0 then (2 * Real.pi : ℂ) else 0 := by
    rw [integral_circleLebesgueMeasure]
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)) 0 (-k.1)
    rw [ContinuousMap.inner_toLp] at horth
    have h0 : (0 = -k.1) ↔ (k.1 = 0) := ⟨fun h ↦ neg_eq_zero.1 h.symm, fun h ↦ by simp [h]⟩
    rw [show ∫ x : Circle2Pi, fourier (-k.1) x ∂AddCircle.haarAddCircle =
      if k.1 = 0 then (1 : ℂ) else 0 by simpa [fourier_zero, h0] using horth, Complex.real_smul]
    split_ifs <;> simp
  rw [hprod, hint_four]
  by_cases hk1 : k.1 = 0
  · simp only [hk1, ↓reduceIte]
    have hf_0k2 : Integrable (fun z ↦ conj (torusChar (0, k.2) z) * f z)
        (circleLebesgueMeasure.prod circleLebesgueMeasure) := by
      rw [← torusLebesgueMeasure_def]
      exact hf_int0.norm.mono' ((torusChar (0, k.2)).continuous.star.aestronglyMeasurable.mul
        (Lp.memLp (toL2Equiv φ)).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
          rw [norm_mul, RCLike.norm_conj, norm_torusChar_apply, one_mul])
    have hslice_int : ∫ y : Circle2Pi, fourier (-k.2) y * gslice y ∂circleLebesgueMeasure =
        ((2 * Real.pi) ^ 2 : ℂ) * φ.coeff (0, k.2) := by
      have hfub : ∫ y : Circle2Pi, fourier (-k.2) y * gslice y ∂circleLebesgueMeasure =
          ∫ z : Torus2, conj (torusChar (0, k.2) z) * f z ∂torusLebesgueMeasure := by
        rw [torusLebesgueMeasure_def, integral_prod_symm _ hf_0k2]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [gslice]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x' ↦ by
          dsimp only; rw [← torusChar_neg, torusChar_apply]; simp)
      have hcoeff := torusFourierCoeff_toL2Equiv φ (0, k.2)
      rw [torusFourierCoeff_def, one_div] at hcoeff
      have h2pi2 : ((2 * (Real.pi : ℂ)) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne')
      exact hfub.trans ((inv_mul_eq_iff_eq_mul₀ h2pi2).1 hcoeff)
    rw [hslice_int]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hk_eq : φ.coeff (0, k.2) = φ.coeff k := by congr 1; exact Prod.ext hk1.symm rfl
    rw [hk_eq]; field_simp; ring
  · simp [hk1]

/-- On `s = 0`, `stripOpG2 0 φ` agrees a.e. with `(2π)⁻¹ f(x, y) - (2π)⁻² ∫_𝕋 f(x, y') dy'`
(`\eqref{opG2}`). -/
theorem toL2Equiv_stripOpG2_ae (φ : TorusSobolev2 0) :
    (toL2Equiv (stripOpG2 0 φ) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure] fun z ↦
      (1 / (2 * Real.pi) : ℂ) * (toL2Equiv φ : Torus2 → ℂ) z -
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ y' : Circle2Pi, (toL2Equiv φ : Torus2 → ℂ) (z.1, y') ∂circleLebesgueMeasure := by
  rw [stripOpG2_def]
  have hmp : MeasurePreserving Prod.swap torusLebesgueMeasure torusLebesgueMeasure := by
    rw [torusLebesgueMeasure_def]; exact Measure.measurePreserving_swap
  have hswap_u := toL2Equiv_swapSobolev_ae φ
  let gSw : Torus2 → ℂ := toL2Equiv (swapSobolev 0 φ)
  let gOrig : Torus2 → ℂ := toL2Equiv φ
  have hslice_eq : ∀ᵐ x : Circle2Pi ∂circleLebesgueMeasure,
      ∫ y' : Circle2Pi, gSw (y', x) ∂circleLebesgueMeasure =
        ∫ y' : Circle2Pi, gOrig (x, y') ∂circleLebesgueMeasure := by
    have hsw : ∀ᵐ z : Torus2 ∂torusLebesgueMeasure, gSw z.swap = gOrig z :=
      (hmp.quasiMeasurePreserving.ae_eq_comp hswap_u).mono fun z hz ↦ by
        dsimp only [Function.comp_def, gSw, gOrig] at hz ⊢
        simpa only [Prod.swap_swap] using hz
    have hprod_ae : ∀ᵐ z : Circle2Pi × Circle2Pi
        ∂(circleLebesgueMeasure.prod circleLebesgueMeasure), gSw z.swap = gOrig z := by
      rwa [← torusLebesgueMeasure_def]
    exact (Measure.ae_ae_of_ae_prod hprod_ae).mono fun x hx ↦ integral_congr_ae hx
  have hslice_prod : ∀ᵐ z : Torus2 ∂torusLebesgueMeasure,
      ∫ y' : Circle2Pi, gSw (y', z.1) ∂circleLebesgueMeasure =
        ∫ y' : Circle2Pi, gOrig (z.1, y') ∂circleLebesgueMeasure := by
    rw [torusLebesgueMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae hslice_eq
  filter_upwards [toL2Equiv_swapSobolev_ae (stripOpG1 0 (swapSobolev 0 φ)),
    hmp.quasiMeasurePreserving.ae_eq_comp (toL2Equiv_stripOpG1_ae (swapSobolev 0 φ)),
    hmp.quasiMeasurePreserving.ae_eq_comp hswap_u, hslice_prod]
    with z hz1 hz2 hz3 hz4
  dsimp only [Function.comp_def, gSw, gOrig] at hz1 hz2 hz3 hz4
  rw [hz1, hz2, hz3, Prod.swap_swap, Prod.snd_swap, hz4]

/-- On `s = 0`, `stripOpG` agrees a.e. on `𝕋²` with the spatial formula
`g₂(y) G₁(φ)(x, y) + g₁(x) G₂(φ)(x, y)` (`\eqref{opdef}`). -/
theorem toL2Equiv_stripOpG_ae {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 0) :
    (toL2Equiv (stripOpG hg₁ hg₂ 0 φ) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure] fun z ↦
      (g₂ z.2 : ℂ) * ((1 / (2 * Real.pi) : ℂ) * (toL2Equiv φ : Torus2 → ℂ) z -
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ x' : Circle2Pi, (toL2Equiv φ : Torus2 → ℂ) (x', z.2) ∂circleLebesgueMeasure) +
      (g₁ z.1 : ℂ) * ((1 / (2 * Real.pi) : ℂ) * (toL2Equiv φ : Torus2 → ℂ) z -
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ y' : Circle2Pi, (toL2Equiv φ : Torus2 → ℂ) (z.1, y') ∂circleLebesgueMeasure) := by
  rw [stripOpG_def, add_apply, map_add]
  filter_upwards [Lp.coeFn_add (toL2Equiv (mulSecondVar (fun y ↦ (g₂ y : ℂ)) 0 (stripOpG1 0 φ)))
      (toL2Equiv (mulFirstVar (fun x ↦ (g₁ x : ℂ)) 0 (stripOpG2 0 φ))),
    toL2Equiv_mulSecondVar_ae (g := fun y ↦ (g₂ y : ℂ)) hg₂.contDiff_complex (stripOpG1 0 φ),
    toL2Equiv_stripOpG1_ae φ,
    toL2Equiv_mulFirstVar_ae (g := fun x ↦ (g₁ x : ℂ)) hg₁.contDiff_complex (stripOpG2 0 φ),
    toL2Equiv_stripOpG2_ae φ] with z hadd hm2 hg1' hm1 hg2'
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadd, Pi.add_apply,
    hm2, hg1', hm1, hg2']

/-- Support property of `G`: `toL2Equiv (stripOpG hg₁ hg₂ 0 φ)` vanishes a.e. outside the
union of the horizontal and vertical control strips `{z | g₁ z.1 > 0 ∨ g₂ z.2 > 0}`. -/
theorem toL2Equiv_stripOpG_eq_zero_ae_off_strips {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 0) :
    ∀ᵐ z : Torus2 ∂torusLebesgueMeasure,
      ¬ (0 < g₁ z.1 ∨ 0 < g₂ z.2) → (toL2Equiv (stripOpG hg₁ hg₂ 0 φ) : Torus2 → ℂ) z = 0 :=
  (toL2Equiv_stripOpG_ae hg₁ hg₂ φ).mono fun z hz hnot ↦ by
    push Not at hnot
    have hg10 : g₁ z.1 = 0 := le_antisymm hnot.1 (hg₁.nonneg z.1)
    have hg20 : g₂ z.2 = 0 := le_antisymm hnot.2 (hg₂.nonneg z.2)
    dsimp only at hz
    rw [hz, hg10, hg20]; simp

end L2Agreement
end Papers.arxiv_2210_09130
