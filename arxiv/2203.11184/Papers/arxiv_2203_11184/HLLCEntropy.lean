module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_11184.SGEntropyConvexity
public import Papers.arxiv_2203_11184.HLLCPositivity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3.1: HLLC Discrete Entropy Inequality, Entropy Stability, and Minimum Principle

Formalization of Section 5.3.1 (`ssec: chap 5 HLLC Discrete entropy inequality`, eqs. (69)–(71),
Theorem `th:entropy_ineq_HLLC`, Corollary 1) of Abgrall, Rai, Renac (`arXiv:2203.11184`) under
standard Lean axioms:
- HLLC numerical entropy flux `hllcEntropyFlux` (eq. (69)) and consistency `hllcEntropyFlux_self`.
- Piecewise-constant `intervalIntegral` formulas on `(-h / 2)..(h / 2)`, `(-h / 2)..0`, and
  `0..(h / 2)`, and the integral entropy inequality `hllc_integral_entropy_ineq`.
- Theorem 2 (`thm_hllc_entropy_inequality`, `thm_hllc_entropy_inequality_exists`): pure-phase
  discrete entropy inequality for the three-point HLLC scheme.
- Corollary 1 (`cor_threePoint_entropy_ineq_implies_entropyStable`,
  `hllc_entropyStable_of_local_entropy`): discrete entropy inequality implies entropy stability.
- Eq. (71) (`thm_hllc_specificEntropy_min_principle`): specific entropy minimum principle.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Section 5.3.1: HLLC Numerical Entropy Flux and Piecewise-Constant Integrals -/

/-- HLLC numerical entropy flux `Q(u_L, u_R, n)` (eq. (69), `main.tex:1371`). -/
def hllcEntropyFlux {d : ℕ} (Cv dt h : ℝ) (uL uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) (sL sR : ℝ) : ℝ :=
  entropyFluxVec Cv uR ⬝ᵥ n +
    (1 / dt) * (∫ x in (0 : ℝ)..(h / 2),
      entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) -
    (h / (2 * dt)) * entropy Cv uR

lemma hllcEntropyFlux_def {d : ℕ} (Cv dt h : ℝ) (uL uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcEntropyFlux Cv dt h uL uR n sL sR =
      entropyFluxVec Cv uR ⬝ᵥ n +
        (1 / dt) * (∫ x in (0 : ℝ)..(h / 2),
          entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) -
        (h / (2 * dt)) * entropy Cv uR := by rfl

/-- Consistency of `hllcEntropyFlux` on uniform states `u_L = u_R = u` (`main.tex:1369`). -/
theorem hllcEntropyFlux_self {d : ℕ} {Cv dt h : ℝ} {u : Fin (d + 4) → ℝ} (n : Fin d → ℝ)
    {sL sR : ℝ} (hρ : density u ≠ 0) (hsLu : normalVel u n ≠ sL) (hsRu : sR ≠ normalVel u n)
    (hqSum : hllcMassFluxLeft u n sL + hllcMassFluxRight u n sR ≠ 0) :
    hllcEntropyFlux Cv dt h u u n sL sR = entropyFluxVec Cv u ⬝ᵥ n := by
  have hstars := hllcStarStates_of_uniform_vel_press hρ hρ n rfl rfl hsLu hsRu hqSum
  have hconst : ∀ ξ : ℝ, hllcApproxRiemannOfSpeeds u u n sL sR ξ = u := fun ξ => by
    rw [hllcApproxRiemannOfSpeeds_def, hstars.1, hstars.2]; split_ifs <;> rfl
  rw [hllcEntropyFlux_def]; simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  by_cases hdt : dt = 0
  · simp [hdt]
  · field_simp [hdt]; ring

private lemma intervalIntegral_const_of_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f MeasureTheory.volume a b ∧ (∫ x in a..b, f x) = (b - a) * c := by
  have hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∈ Set.uIoc a b → f x = c := by
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {x : ℝ | ¬x ≠ b} = 0)]
      with x hxb hx
    rw [Set.uIoc_of_le hab] at hx; exact hf x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  refine ⟨(intervalIntegrable_const (c := c) (a := a) (b := b)
      (μ := MeasureTheory.volume)).congr_ae (by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae] with x hx hmem; exact (hx hmem).symm),
    by rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]⟩

private lemma lt_of_lt_clamp {a b c x : ℝ} (ha : a < x) (hx : x < max a (min b c)) : x < c := by
  rcases max_cases a (min b c) with ⟨h, _⟩ | ⟨h, _⟩
  · linarith
  · exact lt_of_lt_of_le (h ▸ hx) (min_le_right _ _)

private lemma gt_of_clamp_lt {a b c x : ℝ} (hx : max a (min b c) < x) (hb : x < b) : c < x := by
  have h1 : min b c ≤ max a (min b c) := le_max_right _ _
  rcases min_cases b c with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

private lemma intervalIntegral_piecewise4 {f : ℝ → ℝ} {a b c₁ c₂ c₃ y₁ y₂ y₃ y₄ : ℝ}
    (hab : a ≤ b) (hc₁₂ : c₁ ≤ c₂) (hc₂₃ : c₂ ≤ c₃)
    (h1 : ∀ x, x < c₁ → f x = y₁) (h2 : ∀ x, c₁ < x → x < c₂ → f x = y₂)
    (h3 : ∀ x, c₂ < x → x < c₃ → f x = y₃) (h4 : ∀ x, c₃ < x → f x = y₄) :
    let p₁ := max a (min b c₁); let p₂ := max a (min b c₂); let p₃ := max a (min b c₃)
    IntervalIntegrable f MeasureTheory.volume a b ∧
      (∫ x in a..b, f x) = (p₁ - a) * y₁ + (p₂ - p₁) * y₂ + (p₃ - p₂) * y₃ + (b - p₃) * y₄ := by
  dsimp only; set p₁ := max a (min b c₁); set p₂ := max a (min b c₂); set p₃ := max a (min b c₃)
  have hp01 : a ≤ p₁ := le_max_left _ _
  have hp12 : p₁ ≤ p₂ := max_le_max_left a (min_le_min_left b hc₁₂)
  have hp23 : p₂ ≤ p₃ := max_le_max_left a (min_le_min_left b hc₂₃)
  have hp34 : p₃ ≤ b := max_le hab (min_le_left _ _)
  have hi1 := intervalIntegral_const_of_Ioo hp01 (c := y₁) (f := f) fun x hx =>
    h1 x (lt_of_lt_clamp hx.1 hx.2)
  have hi2 := intervalIntegral_const_of_Ioo hp12 (c := y₂) (f := f) fun x hx =>
    h2 x (gt_of_clamp_lt hx.1 (lt_of_lt_of_le hx.2 (le_trans hp23 hp34)))
      (lt_of_lt_clamp (lt_of_le_of_lt hp01 hx.1) hx.2)
  have hi3 := intervalIntegral_const_of_Ioo hp23 (c := y₃) (f := f) fun x hx =>
    h3 x (gt_of_clamp_lt hx.1 (lt_of_lt_of_le hx.2 hp34))
      (lt_of_lt_clamp (lt_of_le_of_lt (le_trans hp01 hp12) hx.1) hx.2)
  have hi4 := intervalIntegral_const_of_Ioo hp34 (c := y₄) (f := f) fun x hx =>
    h4 x (gt_of_clamp_lt hx.1 hx.2)
  have hint12 := hi1.1.trans hi2.1; have hint13 := hint12.trans hi3.1
  exact ⟨hint13.trans hi4.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint13 hi4.1,
      ← intervalIntegral.integral_add_adjacent_intervals hint12 hi3.1,
      ← intervalIntegral.integral_add_adjacent_intervals hi1.1 hi2.1, hi1.2, hi2.2, hi3.2, hi4.2]⟩

private lemma intervalIntegral_entropy_hllc_general {d : ℕ} (Cv dt : ℝ)
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL sR a b : ℝ} (hdt : 0 < dt) (hab : a ≤ b)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    let p₁ := max a (min b (sL * dt))
    let p₂ := max a (min b (hllcStarSpeed uL uR n sL sR * dt))
    let p₃ := max a (min b (sR * dt))
    IntervalIntegrable (fun x => entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt)))
      MeasureTheory.volume a b ∧
      (∫ x in a..b, entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) =
        (p₁ - a) * entropy Cv uL + (p₂ - p₁) * entropy Cv (hllcStarStateLeft uL uR n sL sR) +
        (p₃ - p₂) * entropy Cv (hllcStarStateRight uL uR n sL sR) + (b - p₃) * entropy Cv uR := by
  dsimp only
  refine intervalIntegral_piecewise4 hab (mul_le_mul_of_nonneg_right hsLs.le hdt.le)
    (mul_le_mul_of_nonneg_right hssR.le hdt.le) ?_ ?_ ?_ ?_
  · intro x hx; have h1 := (div_lt_iff₀ hdt).mpr hx
    rw [hllcApproxRiemannOfSpeeds_def, ite_eq_left_iff.mpr fun h => absurd h1 h]
  · intro x hx1 hx2; have h1 := (lt_div_iff₀ hdt).mpr hx1; have h2 := (div_lt_iff₀ hdt).mpr hx2
    rw [hllcApproxRiemannOfSpeeds_def]; split_ifs <;> first | rfl | linarith
  · intro x hx1 hx2; have h1 := (lt_div_iff₀ hdt).mpr hx1; have h2 := (div_lt_iff₀ hdt).mpr hx2
    rw [hllcApproxRiemannOfSpeeds_def]; split_ifs <;> first | rfl | linarith
  · intro x hx; have h1 := (lt_div_iff₀ hdt).mpr hx
    rw [hllcApproxRiemannOfSpeeds_def]; split_ifs <;> first | rfl | linarith

/-- Exact evaluation of `∫_{-h/2}^{h/2} η(W^{HLLC}(x / Δt)) dx` (`main.tex:1380`). -/
theorem intervalIntegral_entropy_hllcApproxRiemann_full {d : ℕ} (Cv dt h : ℝ)
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL sR : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (hsL_lo : -h / 2 ≤ sL * dt) (hsLs : sL < hllcStarSpeed uL uR n sL sR)
    (hssR : hllcStarSpeed uL uR n sL sR < sR) (hsR_hi : sR * dt ≤ h / 2) :
    let sStar := hllcStarSpeed uL uR n sL sR
    (∫ x in (-h / 2)..(h / 2), entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) =
      (sL * dt + h / 2) * entropy Cv uL +
      (sStar - sL) * dt * entropy Cv (hllcStarStateLeft uL uR n sL sR) +
      (sR - sStar) * dt * entropy Cv (hllcStarStateRight uL uR n sL sR) +
      (h / 2 - sR * dt) * entropy Cv uR := by
  dsimp only
  have hgen := (intervalIntegral_entropy_hllc_general Cv dt uL uR n hdt
    (by linarith : -h / 2 ≤ h / 2) hsLs hssR).2
  have hc₁₂ := mul_le_mul_of_nonneg_right hsLs.le hdt.le
  have hc₂₃ := mul_le_mul_of_nonneg_right hssR.le hdt.le
  rw [min_eq_right (le_trans (le_trans hc₁₂ hc₂₃) hsR_hi), min_eq_right (le_trans hc₂₃ hsR_hi),
    min_eq_right hsR_hi, max_eq_right hsL_lo, max_eq_right (le_trans hsL_lo hc₁₂),
    max_eq_right (le_trans hsL_lo (le_trans hc₁₂ hc₂₃))] at hgen
  rw [hgen]; ring

/-- Exact evaluation of `∫_{-h/2}^{0} η(W^{HLLC}(x / Δt)) dx`. -/
theorem intervalIntegral_entropy_hllcApproxRiemann_left {d : ℕ} (Cv dt h : ℝ)
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL sR : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (hsL_lo : -h / 2 ≤ sL * dt) (hsLs : sL < hllcStarSpeed uL uR n sL sR)
    (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    let sStar := hllcStarSpeed uL uR n sL sR
    (∫ x in (-h / 2)..(0 : ℝ), entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) =
      (h / 2 + dt * min sL 0) * entropy Cv uL +
      dt * (min sStar 0 - min sL 0) * entropy Cv (hllcStarStateLeft uL uR n sL sR) +
      dt * (min sR 0 - min sStar 0) * entropy Cv (hllcStarStateRight uL uR n sL sR) +
      (-(dt * min sR 0)) * entropy Cv uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hgen := (intervalIntegral_entropy_hllc_general Cv dt uL uR n hdt
    (by linarith : -h / 2 ≤ 0) hsLs hssR).2
  have hc₁₂ := mul_le_mul_of_nonneg_right hsLs.le hdt.le
  have hc₂₃ := mul_le_mul_of_nonneg_right hssR.le hdt.le
  have hmin : ∀ s : ℝ, min (0 : ℝ) (s * dt) = dt * min s 0 := fun s => by
    symm; rw [mul_min_of_nonneg s 0 hdt.le, mul_zero, mul_comm, min_comm]
  rw [max_eq_right (le_min (by linarith) hsL_lo),
    max_eq_right (le_min (by linarith) (le_trans hsL_lo hc₁₂)),
    max_eq_right (le_min (by linarith) (le_trans hsL_lo (le_trans hc₁₂ hc₂₃))),
    hmin sL, hmin sStar, hmin sR] at hgen
  rw [hgen]; ring

/-- Exact evaluation of `∫_{0}^{h/2} η(W^{HLLC}(x / Δt)) dx`. -/
theorem intervalIntegral_entropy_hllcApproxRiemann_right {d : ℕ} (Cv dt h : ℝ)
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL sR : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hsR_hi : sR * dt ≤ h / 2) :
    let sStar := hllcStarSpeed uL uR n sL sR
    (∫ x in (0 : ℝ)..(h / 2), entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) =
      (dt * max sL 0) * entropy Cv uL +
      dt * (max sStar 0 - max sL 0) * entropy Cv (hllcStarStateLeft uL uR n sL sR) +
      dt * (max sR 0 - max sStar 0) * entropy Cv (hllcStarStateRight uL uR n sL sR) +
      (h / 2 - dt * max sR 0) * entropy Cv uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hgen := (intervalIntegral_entropy_hllc_general Cv dt uL uR n hdt
    (by linarith : (0 : ℝ) ≤ h / 2) hsLs hssR).2
  have hc₁₂ := mul_le_mul_of_nonneg_right hsLs.le hdt.le
  have hc₂₃ := mul_le_mul_of_nonneg_right hssR.le hdt.le
  have hmax : ∀ s : ℝ, max (0 : ℝ) (s * dt) = dt * max s 0 := fun s => by
    symm; rw [mul_max_of_nonneg s 0 hdt.le, mul_zero, mul_comm, max_comm]
  rw [min_eq_right (le_trans (le_trans hc₁₂ hc₂₃) hsR_hi), min_eq_right (le_trans hc₂₃ hsR_hi),
    min_eq_right hsR_hi, hmax sL, hmax sStar, hmax sR] at hgen
  rw [hgen]; ring

private lemma entropyFluxVec_dotProduct {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    entropyFluxVec Cv u ⬝ᵥ n = entropy Cv u * normalVel u n := by
  rw [entropyFluxVec_def, entropy_def, normalVel_def, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [entropyFlux_def]; ring

private lemma cfl_wave_bounds {dt h sL sR : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    (hcfl : (dt / h) * max |sL| |sR| ≤ 1 / 2) : -h / 2 ≤ sL * dt ∧ sR * dt ≤ h / 2 := by
  have hL : |sL| * dt ≤ h / 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hdt.le hh.le)) hcfl) hh.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hh.ne'] at h1; linarith
  have hR : |sR| * dt ≤ h / 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hdt.le hh.le)) hcfl) hh.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hh.ne'] at h1; linarith
  exact ⟨by nlinarith [neg_abs_le sL], by nlinarith [le_abs_self sR]⟩

/-- Integral entropy inequality for the HLLC approximate Riemann solution (`main.tex:1379–1384`).
-/
theorem hllc_integral_entropy_ineq {d : ℕ} {Cv dt h : ℝ}
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL sR : ℝ}
    (hdt : 0 < dt) (hh : 0 < h) (hcfl : (dt / h) * max |sL| |sR| ≤ 1 / 2)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : 0 ≤ hllcMassFluxLeft uL n sL) (hqR : 0 ≤ hllcMassFluxRight uR n sR)
    (hentL : specificEntropyState Cv uL ≤
      specificEntropyState Cv (hllcStarStateLeft uL uR n sL sR))
    (hentR : specificEntropyState Cv uR ≤
      specificEntropyState Cv (hllcStarStateRight uL uR n sL sR)) :
    (∫ x in (-h / 2)..(h / 2), entropy Cv (hllcApproxRiemannOfSpeeds uL uR n sL sR (x / dt))) ≤
      (h / 2) * (entropy Cv uL + entropy Cv uR) -
        dt * ((entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n) := by
  have hb := cfl_wave_bounds hdt hh hcfl
  rw [intervalIntegral_entropy_hllcApproxRiemann_full Cv dt h uL uR n hdt hh hb.1 hsLs hssR hb.2]
  have hconsL := density_hllcStarStateLeft_mul uL uR n hsLs.ne'
  have hconsR := density_hllcStarStateRight_mul uL uR n hssR.ne'
  have hineqL := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hentL hqL) hdt.le
  have hineqR := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hentR hqR) hdt.le
  rw [sub_dotProduct, entropyFluxVec_dotProduct, entropyFluxVec_dotProduct, entropy_def Cv uL,
    entropy_def Cv uR, entropy_def Cv (hllcStarStateLeft uL uR n sL sR),
    entropy_def Cv (hllcStarStateRight uL uR n sL sR)]
  have hL_rew : (hllcStarSpeed uL uR n sL sR - sL) * dt *
      (-density (hllcStarStateLeft uL uR n sL sR) *
        specificEntropyState Cv (hllcStarStateLeft uL uR n sL sR)) =
      -(dt * (hllcMassFluxLeft uL n sL *
        specificEntropyState Cv (hllcStarStateLeft uL uR n sL sR))) := by rw [← hconsL]; ring
  have hR_rew : (sR - hllcStarSpeed uL uR n sL sR) * dt *
      (-density (hllcStarStateRight uL uR n sL sR) *
        specificEntropyState Cv (hllcStarStateRight uL uR n sL sR)) =
      -(dt * (hllcMassFluxRight uR n sR *
        specificEntropyState Cv (hllcStarStateRight uL uR n sL sR))) := by rw [← hconsR]; ring
  rw [hL_rew, hR_rew, hllcMassFluxLeft_def, hllcMassFluxRight_def]
  rw [hllcMassFluxLeft_def] at hineqL; rw [hllcMassFluxRight_def] at hineqR; linarith

/-! ### Section 5.3.1 (Theorem 2): Discrete Entropy Inequality for the Three-Point HLLC Scheme -/

private lemma half_sub_dHLLCMinus_exact {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {lam sL sR : ℝ} (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    let sStar := hllcStarSpeed uL uR n sL sR
    (1 / 2 : ℝ) • uL - lam • dHLLCMinusOfSpeeds uL uR n sL sR =
      (1 / 2 + lam * min sL 0) • uL + (lam * (min sStar 0 - min sL 0)) •
        hllcStarStateLeft uL uR n sL sR +
      (lam * (min sR 0 - min sStar 0)) • hllcStarStateRight uL uR n sL sR +
      (-(lam * min sR 0)) • uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hcons := hllc_global_consistency_of_speeds uL uR n hρL hρR hsLs.ne' hssR.ne' hqL hqR hqSum
  dsimp only at hcons; rw [dHLLCMinusOfSpeeds_def]; dsimp only; rw [hllcFluxStarRight_def]
  split_ifs with h1 h2 h3
  · rw [min_eq_right h1.le, min_eq_right (lt_trans h1 hsLs).le,
      min_eq_right (lt_trans (lt_trans h1 hsLs) hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  · push Not at h1; rw [min_eq_left h1, min_eq_right h2.le, min_eq_right (lt_trans h2 hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at h1 h2; rw [min_eq_left h1, min_eq_left h2, min_eq_right h3.le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1 h2 h3; rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj

private lemma half_sub_dHLLCPlus_exact {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {lam sL sR : ℝ} (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    let sStar := hllcStarSpeed uL uR n sL sR
    (1 / 2 : ℝ) • uR - lam • dHLLCPlusOfSpeeds uL uR n sL sR =
      (lam * max sL 0) • uL + (lam * (max sStar 0 - max sL 0)) •
        hllcStarStateLeft uL uR n sL sR +
      (lam * (max sR 0 - max sStar 0)) • hllcStarStateRight uL uR n sL sR +
      (1 / 2 - lam * max sR 0) • uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hcons := hllc_global_consistency_of_speeds uL uR n hρL hρR hsLs.ne' hssR.ne' hqL hqR hqSum
  dsimp only at hcons; rw [dHLLCPlusOfSpeeds_def]; dsimp only; rw [hllcFluxStarLeft_def]
  split_ifs with h1 h2 h3
  · rw [max_eq_left h1.le, max_eq_left (lt_trans h1 hsLs).le,
      max_eq_left (lt_trans (lt_trans h1 hsLs) hssR).le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1; rw [max_eq_right h1, max_eq_left h2.le, max_eq_left (lt_trans h2 hssR).le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1 h2; rw [max_eq_right h1, max_eq_right h2, max_eq_left h3.le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at h1 h2 h3; rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

private lemma mem_purePhaseSet_starLeft {d : ℕ} {Γ₀ pi₀ : ℝ} {uL uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (n : Fin d → ℝ) {sL sR : ℝ}
    (hS : Admissible (hllcStarStateLeft uL uR n sL sR)) :
    hllcStarStateLeft uL uR n sL sR ∈ purePhaseSet d Γ₀ pi₀ :=
  mem_purePhaseSet_iff.mpr ⟨hS,
    by rw [gammaParam_hllcStarStateLeft]; exact (mem_purePhaseSet_iff.mp huL).2.1,
    by rw [piParam_hllcStarStateLeft]; exact (mem_purePhaseSet_iff.mp huL).2.2⟩

private lemma mem_purePhaseSet_starRight {d : ℕ} {Γ₀ pi₀ : ℝ} {uL uR : Fin (d + 4) → ℝ}
    (huR : uR ∈ purePhaseSet d Γ₀ pi₀) (n : Fin d → ℝ) {sL sR : ℝ}
    (hS : Admissible (hllcStarStateRight uL uR n sL sR)) :
    hllcStarStateRight uL uR n sL sR ∈ purePhaseSet d Γ₀ pi₀ :=
  mem_purePhaseSet_iff.mpr ⟨hS,
    by rw [gammaParam_hllcStarStateRight]; exact (mem_purePhaseSet_iff.mp huR).2.1,
    by rw [piParam_hllcStarStateRight]; exact (mem_purePhaseSet_iff.mp huR).2.2⟩

/-- Theorem 2 (`th:entropy_ineq_HLLC`, `main.tex:1364–1373`): discrete entropy inequality for the
pure-phase three-point HLLC scheme with numerical entropy flux `hllcEntropyFlux`. -/
theorem thm_hllc_entropy_inequality {d : ℕ} {Cv Γ₀ pi₀ dt h : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uC uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huC : uC ∈ purePhaseSet d Γ₀ pi₀)
    (huR : uR ∈ purePhaseSet d Γ₀ pi₀) (n : Fin d → ℝ) {sL₁ sR₁ sL₂ sR₂ : ℝ}
    (hdt : 0 < dt) (hh : 0 < h)
    (hcfl : (dt / h) * max (max |sL₁| |sR₁|) (max |sL₂| |sR₂|) ≤ 1 / 2)
    (hsL₁ : sL₁ < hllcStarSpeed uL uC n sL₁ sR₁) (hsR₁ : hllcStarSpeed uL uC n sL₁ sR₁ < sR₁)
    (hsL₂ : sL₂ < hllcStarSpeed uC uR n sL₂ sR₂) (hsR₂ : hllcStarSpeed uC uR n sL₂ sR₂ < sR₂)
    (hqL₁ : 0 < hllcMassFluxLeft uL n sL₁) (hqR₁ : 0 < hllcMassFluxRight uC n sR₁)
    (hqL₂ : 0 < hllcMassFluxLeft uC n sL₂) (hqR₂ : 0 < hllcMassFluxRight uR n sR₂)
    (hS1L : Admissible (hllcStarStateLeft uL uC n sL₁ sR₁))
    (hS1R : Admissible (hllcStarStateRight uL uC n sL₁ sR₁))
    (hS2L : Admissible (hllcStarStateLeft uC uR n sL₂ sR₂))
    (hS2R : Admissible (hllcStarStateRight uC uR n sL₂ sR₂))
    (hentL₂ : specificEntropyState Cv uC ≤
      specificEntropyState Cv (hllcStarStateLeft uC uR n sL₂ sR₂))
    (hentR₂ : specificEntropyState Cv uR ≤
      specificEntropyState Cv (hllcStarStateRight uC uR n sL₂ sR₂)) :
    entropy Cv (hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂) ≤
      entropy Cv uC - (dt / h) * (hllcEntropyFlux Cv dt h uC uR n sL₂ sR₂ -
        hllcEntropyFlux Cv dt h uL uC n sL₁ sR₁) := by
  set lam := dt / h; set sStar₁ := hllcStarSpeed uL uC n sL₁ sR₁
  set sStar₂ := hllcStarSpeed uC uR n sL₂ sR₂
  have hlam : 0 < lam := div_pos hdt hh
  have hcfl₁ := le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le) hcfl
  have hcfl₂ := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam.le) hcfl
  have hb₁ := cfl_wave_bounds hdt hh hcfl₁; have hb₂ := cfl_wave_bounds hdt hh hcfl₂
  have hP := half_sub_dHLLCPlus_exact uL uC n (lam := lam)
    (mem_purePhaseSet_iff.mp huL).1.density_ne_zero (mem_purePhaseSet_iff.mp huC).1.density_ne_zero
    hsL₁ hsR₁ hqL₁.ne' hqR₁.ne' (add_pos hqL₁ hqR₁).ne'
  have hM := half_sub_dHLLCMinus_exact uC uR n (lam := lam)
    (mem_purePhaseSet_iff.mp huC).1.density_ne_zero (mem_purePhaseSet_iff.mp huR).1.density_ne_zero
    hsL₂ hsR₂ hqL₂.ne' hqR₂.ne' (add_pos hqL₂ hqR₂).ne'
  dsimp only at hP hM
  let w : Fin 7 → ℝ := ![lam * max sL₁ 0, lam * (max sStar₁ 0 - max sL₁ 0),
    lam * (max sR₁ 0 - max sStar₁ 0), (1 / 2 - lam * max sR₁ 0) + (1 / 2 + lam * min sL₂ 0),
    lam * (min sStar₂ 0 - min sL₂ 0), lam * (min sR₂ 0 - min sStar₂ 0), -(lam * min sR₂ 0)]
  let st : Fin 7 → (Fin (d + 4) → ℝ) :=
    ![uL, hllcStarStateLeft uL uC n sL₁ sR₁, hllcStarStateRight uL uC n sL₁ sR₁, uC,
      hllcStarStateLeft uC uR n sL₂ sR₂, hllcStarStateRight uC uR n sL₂ sR₂, uR]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 7)), 0 ≤ w i := fun i _ => by
    have ha4 : 0 ≤ 1 / 2 - lam * max sR₁ 0 := by
      have h1 := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam.le) hcfl₁
      linarith [mul_le_mul_of_nonneg_left (max_le (le_abs_self sR₁) (abs_nonneg sR₁)) hlam.le]
    have hb1 : 0 ≤ 1 / 2 + lam * min sL₂ 0 := by
      have h1 := le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le) hcfl₂
      linarith [mul_le_mul_of_nonneg_left
        (le_min (neg_abs_le sL₂) (neg_nonpos.mpr (abs_nonneg sL₂))) hlam.le]
    fin_cases i
    · exact mul_nonneg hlam.le (le_max_right _ _)
    · exact mul_nonneg hlam.le (sub_nonneg.mpr (max_le_max_right 0 hsL₁.le))
    · exact mul_nonneg hlam.le (sub_nonneg.mpr (max_le_max_right 0 hsR₁.le))
    · exact add_nonneg ha4 hb1
    · exact mul_nonneg hlam.le (sub_nonneg.mpr (min_le_min_right 0 hsL₂.le))
    · exact mul_nonneg hlam.le (sub_nonneg.mpr (min_le_min_right 0 hsR₂.le))
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le (min_le_right _ _))
  have hst_mem : ∀ i ∈ (Finset.univ : Finset (Fin 7)), st i ∈ purePhaseSet d Γ₀ pi₀ := fun i _ => by
    fin_cases i
    · exact huL
    · exact mem_purePhaseSet_starLeft huL n hS1L
    · exact mem_purePhaseSet_starRight huC n hS1R
    · exact huC
    · exact mem_purePhaseSet_starLeft huC n hS2L
    · exact mem_purePhaseSet_starRight huR n hS2R
    · exact huR
  have hupd_eq : hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂ =
      ∑ i : Fin 7, w i • st i := by
    rw [hllcThreePointUpdateOfSpeeds_def, threePointUpdate_def]
    ext j; have hjP := congrFun hP j; have hjM := congrFun hM j
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, w, st, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hjP hjM ⊢
    linear_combination hjP + hjM
  have hjensen := (convexOn_entropy_purePhase (d := d) hCv hΓ hPi).map_sum_le hw_nonneg
    (by simp [Fin.sum_univ_succ, w]; ring) hst_mem
  rw [← hupd_eq] at hjensen
  set IR₁ := ∫ x in (0 : ℝ)..(h / 2),
    entropy Cv (hllcApproxRiemannOfSpeeds uL uC n sL₁ sR₁ (x / dt))
  set IL₂ := ∫ x in (-h / 2)..(0 : ℝ),
    entropy Cv (hllcApproxRiemannOfSpeeds uC uR n sL₂ sR₂ (x / dt))
  set IR₂ := ∫ x in (0 : ℝ)..(h / 2),
    entropy Cv (hllcApproxRiemannOfSpeeds uC uR n sL₂ sR₂ (x / dt))
  set IF₂ := ∫ x in (-h / 2)..(h / 2),
    entropy Cv (hllcApproxRiemannOfSpeeds uC uR n sL₂ sR₂ (x / dt))
  have hsum_eq : (∑ i : Fin 7, w i • entropy Cv (st i)) = (1 / h) * IR₁ + (1 / h) * IL₂ := by
    rw [show IR₁ = _ from intervalIntegral_entropy_hllcApproxRiemann_right Cv dt h uL uC n
        hdt hh hsL₁ hsR₁ hb₁.2,
      show IL₂ = _ from intervalIntegral_entropy_hllcApproxRiemann_left Cv dt h uC uR n
        hdt hh hb₂.1 hsL₂ hsR₂]
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      w, st, Matrix.cons_val_zero, Matrix.cons_val_succ, smul_eq_mul, lam, sStar₁, sStar₂]
    field_simp [hh.ne']; ring
  have hsplit₂ : IL₂ + IR₂ = IF₂ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegral_entropy_hllc_general Cv dt uC uR n hdt (by linarith) hsL₂ hsR₂).1
    (intervalIntegral_entropy_hllc_general Cv dt uC uR n hdt (by linarith) hsL₂ hsR₂).1
  have hineq₂ : IF₂ ≤ (h / 2) * (entropy Cv uC + entropy Cv uR) -
      dt * (entropyFluxVec Cv uR ⬝ᵥ n - entropyFluxVec Cv uC ⬝ᵥ n) := by
    simpa [IF₂, sub_dotProduct] using hllc_integral_entropy_ineq (Cv := Cv) uC uR n hdt hh
      hcfl₂ hsL₂ hsR₂ hqL₂.le hqR₂.le hentL₂ hentR₂
  have hmul := mul_le_mul_of_nonneg_left hineq₂ (inv_pos.mpr hh).le
  have hident : (1 / h) * IR₁ + (1 / h) * IL₂ -
      (entropy Cv uC - (dt / h) * (hllcEntropyFlux Cv dt h uC uR n sL₂ sR₂ -
        hllcEntropyFlux Cv dt h uL uC n sL₁ sR₁)) =
      h⁻¹ * (IL₂ + IR₂ - ((h / 2) * (entropy Cv uC + entropy Cv uR) -
        dt * (entropyFluxVec Cv uR ⬝ᵥ n - entropyFluxVec Cv uC ⬝ᵥ n))) := by
    rw [hllcEntropyFlux_def, hllcEntropyFlux_def]
    change (1 / h) * IR₁ + (1 / h) * IL₂ - (entropy Cv uC - (dt / h) *
      ((entropyFluxVec Cv uR ⬝ᵥ n + (1 / dt) * IR₂ - h / (2 * dt) * entropy Cv uR) -
      (entropyFluxVec Cv uC ⬝ᵥ n + (1 / dt) * IR₁ - h / (2 * dt) * entropy Cv uC))) = _
    field_simp [hh.ne', hdt.ne']; ring
  rw [hsplit₂] at hident; linarith [hjensen, hsum_eq, hmul, hident]

/-- Existence form of Theorem 2 (`th:entropy_ineq_HLLC` combined with Lemma 5.1). -/
theorem thm_hllc_entropy_inequality_exists {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uC uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huC : uC ∈ purePhaseSet d Γ₀ pi₀)
    (huR : uR ∈ purePhaseSet d Γ₀ pi₀) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) (Λ : ℝ) :
    ∃ sL₁ sR₁ sL₂ sR₂ : ℝ, sL₁ ≤ -Λ ∧ Λ ≤ sR₁ ∧ sL₂ ≤ -Λ ∧ Λ ≤ sR₂ ∧
      sL₁ < hllcStarSpeed uL uC n sL₁ sR₁ ∧ hllcStarSpeed uL uC n sL₁ sR₁ < sR₁ ∧
      sL₂ < hllcStarSpeed uC uR n sL₂ sR₂ ∧ hllcStarSpeed uC uR n sL₂ sR₂ < sR₂ ∧
      0 < hllcMassFluxLeft uL n sL₁ ∧ 0 < hllcMassFluxRight uC n sR₁ ∧
      0 < hllcMassFluxLeft uC n sL₂ ∧ 0 < hllcMassFluxRight uR n sR₂ ∧
      Admissible (hllcStarStateLeft uL uC n sL₁ sR₁) ∧
      Admissible (hllcStarStateRight uL uC n sL₁ sR₁) ∧
      Admissible (hllcStarStateLeft uC uR n sL₂ sR₂) ∧
      Admissible (hllcStarStateRight uC uR n sL₂ sR₂) ∧
      specificEntropyState Cv uL ≤ specificEntropyState Cv (hllcStarStateLeft uL uC n sL₁ sR₁) ∧
      specificEntropyState Cv uC ≤ specificEntropyState Cv (hllcStarStateRight uL uC n sL₁ sR₁) ∧
      specificEntropyState Cv uC ≤ specificEntropyState Cv (hllcStarStateLeft uC uR n sL₂ sR₂) ∧
      specificEntropyState Cv uR ≤ specificEntropyState Cv (hllcStarStateRight uC uR n sL₂ sR₂) ∧
      ∀ {dt h : ℝ}, 0 < dt → 0 < h →
        (dt / h) * max (max |sL₁| |sR₁|) (max |sL₂| |sR₂|) ≤ 1 / 2 →
        entropy Cv (hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂) ≤
          entropy Cv uC - (dt / h) * (hllcEntropyFlux Cv dt h uC uR n sL₂ sR₂ -
            hllcEntropyFlux Cv dt h uL uC n sL₁ sR₁) := by
  obtain ⟨sL₁, sR₁, hbL₁, hbR₁, hsL₁, hsR₁, hqL₁, hqR₁, hS1L, hS1R, hentL₁, hentR₁⟩ :=
    lemma_hllc_wave_speeds_exist hCv (mem_purePhaseSet_iff.mp huL).1
      (mem_purePhaseSet_iff.mp huC).1 n hn Λ
  obtain ⟨sL₂, sR₂, hbL₂, hbR₂, hsL₂, hsR₂, hqL₂, hqR₂, hS2L, hS2R, hentL₂, hentR₂⟩ :=
    lemma_hllc_wave_speeds_exist hCv (mem_purePhaseSet_iff.mp huC).1
      (mem_purePhaseSet_iff.mp huR).1 n hn Λ
  exact ⟨sL₁, sR₁, sL₂, sR₂, hbL₁, hbR₁, hbL₂, hbR₂, hsL₁, hsR₁, hsL₂, hsR₂,
    hqL₁, hqR₁, hqL₂, hqR₂, hS1L, hS1R, hS2L, hS2R, hentL₁, hentR₁, hentL₂, hentR₂,
    fun hdt hh hcfl => thm_hllc_entropy_inequality hCv hΓ hPi huL huC huR n hdt hh hcfl
      hsL₁ hsR₁ hsL₂ hsR₂ hqL₁ hqR₁ hqL₂ hqR₂ hS1L hS1R hS2L hS2R hentL₂ hentR₂⟩

/-! ### Section 5.3.1 (Corollary 1): Discrete Entropy Inequality Implies Entropy Stability -/

/-- Corollary 1 (`main.tex:1426–1446`): any three-point scheme whose pure-phase updates satisfy a
discrete entropy inequality with a consistent numerical entropy flux `Q` for all sufficiently small
`Δt > 0` has entropy-stable fluctuations `(q(u_R) - q(u_L)) · n ≤ ϑ(u_L) · D⁻ + ϑ(u_R) · D⁺`. -/
theorem cor_threePoint_entropy_ineq_implies_entropyStable {d : ℕ} {Cv Γ₀ pi₀ h : ℝ}
    (hCv : 0 < Cv) (hh : 0 < h) {uL uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huR : uR ∈ purePhaseSet d Γ₀ pi₀) (n : Fin d → ℝ)
    (dMinus dPlus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (Q : ℝ → (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → ℝ)
    (hΓM : gammaParam (dMinus uL uR n) = 0) (hPiM : piParam (dMinus uL uR n) = 0)
    (hΓP : gammaParam (dPlus uL uR n) = 0) (hPiP : piParam (dPlus uL uR n) = 0)
    (hconsP : dPlus uL uL n = 0) (hconsM : dMinus uR uR n = 0)
    (hQ_cons : ∀ dt > 0, ∀ u ∈ purePhaseSet d Γ₀ pi₀, Q dt u u n = entropyFluxVec Cv u ⬝ᵥ n)
    (hineqL : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0),
      entropy Cv (threePointUpdate dMinus dPlus dt h uL uL uR n) ≤
        entropy Cv uL - (dt / h) * (Q dt uL uR n - Q dt uL uL n))
    (hineqR : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0),
      entropy Cv (threePointUpdate dMinus dPlus dt h uL uR uR n) ≤
        entropy Cv uR - (dt / h) * (Q dt uR uR n - Q dt uL uR n)) :
    (entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n ≤
      entropyVars Cv uL ⬝ᵥ dMinus uL uR n + entropyVars Cv uR ⬝ᵥ dPlus uL uR n := by
  let gL : ℝ → ℝ := fun t => entropy Cv (uL + t • (-dMinus uL uR n))
  let gR : ℝ → ℝ := fun t => entropy Cv (uR + t • (-dPlus uL uR n))
  let g : ℝ → ℝ := fun t => gL t + gR t
  have hnegΓ : ∀ v : Fin (d + 4) → ℝ, gammaParam v = 0 → gammaParam (-v) = 0 := fun v hv => by
    rw [← neg_one_smul ℝ v, gammaParam_smul, hv, mul_zero]
  have hnegPi : ∀ v : Fin (d + 4) → ℝ, piParam v = 0 → piParam (-v) = 0 := fun v hv => by
    rw [← neg_one_smul ℝ v, piParam_smul, hv, mul_zero]
  have hdL : HasDerivAt gL (-(entropyVars Cv uL ⬝ᵥ dMinus uL uR n)) 0 := by
    simpa [gL, dotProduct_neg] using hasDerivAt_entropy_purePhase_dir hCv
      (mem_purePhaseSet_iff.mp huL).1 (hnegΓ _ hΓM) (hnegPi _ hPiM)
  have hdR : HasDerivAt gR (-(entropyVars Cv uR ⬝ᵥ dPlus uL uR n)) 0 := by
    simpa [gR, dotProduct_neg] using hasDerivAt_entropy_purePhase_dir hCv
      (mem_purePhaseSet_iff.mp huR).1 (hnegΓ _ hΓP) (hnegPi _ hPiP)
  have hdg : HasDerivAt g
      (-(entropyVars Cv uL ⬝ᵥ dMinus uL uR n + entropyVars Cv uR ⬝ᵥ dPlus uL uR n)) 0 := by
    have h := hdL.fun_add hdR
    rwa [show -(entropyVars Cv uL ⬝ᵥ dMinus uL uR n) + -(entropyVars Cv uR ⬝ᵥ dPlus uL uR n) =
      -(entropyVars Cv uL ⬝ᵥ dMinus uL uR n + entropyVars Cv uR ⬝ᵥ dPlus uL uR n) by ring] at h
  have hdiv_tend : Filter.Tendsto (fun dt : ℝ => dt / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using
        (((continuousAt_id (x := (0 : ℝ))).div_const h).tendsto.mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with dt hdt
         exact Set.mem_compl_singleton_iff.mpr (div_pos hdt hh).ne'⟩
  have hle_ev : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0),
      slope g 0 (dt / h) ≤ -((entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n) := by
    filter_upwards [self_mem_nhdsWithin, hineqL, hineqR] with dt hdt hL hR
    rw [threePointUpdate_def, hconsP, add_zero, sub_eq_add_neg, ← smul_neg,
      hQ_cons dt hdt uL huL] at hL
    rw [threePointUpdate_def, hconsM, zero_add, sub_eq_add_neg, ← smul_neg,
      hQ_cons dt hdt uR huR] at hR
    rw [slope_def_field, sub_zero, div_le_iff₀ (div_pos hdt hh),
      show g 0 = entropy Cv uL + entropy Cv uR by simp [g, gL, gR], sub_dotProduct]
    change gL (dt / h) + gR (dt / h) - (entropy Cv uL + entropy Cv uR) ≤ _; linarith
  linarith [le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdg).comp hdiv_tend) hle_ev]

private lemma dHLLC_consistent_of_speeds {d : ℕ} {u : Fin (d + 4) → ℝ} (n : Fin d → ℝ)
    {sL sR : ℝ} (hρ : density u ≠ 0) (hsLu : normalVel u n ≠ sL) (hsRu : sR ≠ normalVel u n)
    (hqSum : hllcMassFluxLeft u n sL + hllcMassFluxRight u n sR ≠ 0) :
    dHLLCMinusOfSpeeds u u n sL sR = 0 ∧ dHLLCPlusOfSpeeds u u n sL sR = 0 := by
  have hstars := hllcStarStates_of_uniform_vel_press hρ hρ n rfl rfl hsLu hsRu hqSum
  rw [dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]; dsimp only
  rw [hllcFluxStarLeft_def, hllcFluxStarRight_def, hstars.1, hstars.2]; simp

private lemma dHLLC_purePhase_of_speeds {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hΓ : gammaParam uL = gammaParam uR) (hPi : piParam uL = piParam uR)
    (n : Fin d → ℝ) (sL sR : ℝ) :
    gammaParam (dHLLCMinusOfSpeeds uL uR n sL sR) = 0 ∧
      piParam (dHLLCMinusOfSpeeds uL uR n sL sR) = 0 ∧
      gammaParam (dHLLCPlusOfSpeeds uL uR n sL sR) = 0 ∧
      piParam (dHLLCPlusOfSpeeds uL uR n sL sR) = 0 := by
  rw [dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]; dsimp only
  rw [hllcFluxStarLeft_def, hllcFluxStarRight_def]
  split_ifs <;> simp [hΓ, hPi, gammaParam_physFluxDot, piParam_physFluxDot]

/-- Entropy stability of the HLLC fluctuations `D^-, D^+` on pure phases under wave interlacing,
positive mass fluxes, admissible intermediate states, and local minimum entropy principles
(Corollary 1 instantiated for HLLC, `main.tex:1426–1446`). -/
theorem hllc_entropyStable_of_local_entropy {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huR : uR ∈ purePhaseSet d Γ₀ pi₀)
    (n : Fin d → ℝ) {sL sR : ℝ}
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : 0 < hllcMassFluxLeft uL n sL) (hqR : 0 < hllcMassFluxRight uR n sR)
    (hSL : Admissible (hllcStarStateLeft uL uR n sL sR))
    (hSR : Admissible (hllcStarStateRight uL uR n sL sR))
    (hentL : specificEntropyState Cv uL ≤
      specificEntropyState Cv (hllcStarStateLeft uL uR n sL sR))
    (hentR : specificEntropyState Cv uR ≤
      specificEntropyState Cv (hllcStarStateRight uL uR n sL sR)) :
    (entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n ≤
      entropyVars Cv uL ⬝ᵥ dHLLCMinusOfSpeeds uL uR n sL sR +
        entropyVars Cv uR ⬝ᵥ dHLLCPlusOfSpeeds uL uR n sL sR := by
  classical
  have huL' := mem_purePhaseSet_iff.mp huL; have huR' := mem_purePhaseSet_iff.mp huR
  by_cases hEq : uL = uR
  · subst hEq
    have hsLu : normalVel uL n ≠ sL :=
      (sub_pos.mp (pos_of_mul_pos_right (hllcMassFluxLeft_def .. ▸ hqL) huL'.1.density_pos.le)).ne'
    have hsRu : sR ≠ normalVel uL n :=
      (sub_pos.mp (pos_of_mul_pos_right (hllcMassFluxRight_def .. ▸ hqR) huL'.1.density_pos.le)).ne'
    have hc := dHLLC_consistent_of_speeds n huL'.1.density_ne_zero hsLu hsRu (add_pos hqL hqR).ne'
    simp [hc.1, hc.2]
  let sLOf := fun (a b : Fin (d + 4) → ℝ) (m : Fin d → ℝ) =>
    if a = uL ∧ b = uR then sL else normalVel a m - 1
  let sROf := fun (a b : Fin (d + 4) → ℝ) (m : Fin d → ℝ) =>
    if a = uL ∧ b = uR then sR else normalVel b m + 1
  let dM := fun a b m => dHLLCMinusOfSpeeds a b m (sLOf a b m) (sROf a b m)
  let dP := fun a b m => dHLLCPlusOfSpeeds a b m (sLOf a b m) (sROf a b m)
  let Q := fun dt a b m => hllcEntropyFlux Cv dt 1 a b m (sLOf a b m) (sROf a b m)
  have hdiag : ∀ u ∈ purePhaseSet d Γ₀ pi₀,
      sLOf u u n = normalVel u n - 1 ∧ sROf u u n = normalVel u n + 1 ∧
      0 < hllcMassFluxLeft u n (sLOf u u n) ∧ 0 < hllcMassFluxRight u n (sROf u u n) ∧
      sLOf u u n < hllcStarSpeed u u n (sLOf u u n) (sROf u u n) ∧
      hllcStarSpeed u u n (sLOf u u n) (sROf u u n) < sROf u u n ∧
      hllcStarStateLeft u u n (sLOf u u n) (sROf u u n) = u ∧
      hllcStarStateRight u u n (sLOf u u n) (sROf u u n) = u := by
    intro u hu; have hu' := mem_purePhaseSet_iff.mp hu
    have hne : ¬(u = uL ∧ u = uR) := fun ⟨h1, h2⟩ => hEq (h1.symm.trans h2)
    have hL : sLOf u u n = normalVel u n - 1 := by simp [sLOf, hne]
    have hR : sROf u u n = normalVel u n + 1 := by simp [sROf, hne]
    rw [hL, hR]
    have hqLp : 0 < hllcMassFluxLeft u n (normalVel u n - 1) := by
      rw [hllcMassFluxLeft_def]; linarith [hu'.1.density_pos]
    have hqRp : 0 < hllcMassFluxRight u n (normalVel u n + 1) := by
      rw [hllcMassFluxRight_def]; linarith [hu'.1.density_pos]
    have hps :=
      hllcStarPressure_and_speed_of_uniform_vel_press u u n rfl rfl (add_pos hqLp hqRp).ne'
    have hst := hllcStarStates_of_uniform_vel_press hu'.1.density_ne_zero hu'.1.density_ne_zero n
      rfl rfl (by linarith) (by linarith) (add_pos hqLp hqRp).ne'
    exact ⟨rfl, rfl, hqLp, hqRp, by linarith [hps.2], by linarith [hps.2], hst.1, hst.2⟩
  have hpure := dHLLC_purePhase_of_speeds (huL'.2.1.trans huR'.2.1.symm)
    (huL'.2.2.trans huR'.2.2.symm) n sL sR
  have hdiagL := hdiag uL huL; have hdiagR := hdiag uR huR
  set M₀ := max (max |sL| |sR|)
    (max (max |sLOf uL uL n| |sROf uL uL n|) (max |sLOf uR uR n| |sROf uR uR n|))
  set M := M₀ + 1
  have hMpos : 0 < M := by
    have : 0 ≤ M₀ := le_trans (le_trans (abs_nonneg sL) (le_max_left _ _)) (le_max_left _ _)
    linarith
  have hsmall : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0), 0 < dt ∧ dt < 1 / (2 * M) :=
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * M))
  have hcfl_of : ∀ {dt a : ℝ}, 0 < dt → dt < 1 / (2 * M) → a ≤ M₀ → (dt / 1) * a ≤ 1 / 2 := by
    intro dt a hdt1 hdt2 ha
    have hdtM : dt * M ≤ 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hdt2; linarith
    rw [div_one]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hdt1.le) hdtM
  have hineqL : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0),
      entropy Cv (threePointUpdate dM dP dt 1 uL uL uR n) ≤
        entropy Cv uL - (dt / 1) * (Q dt uL uR n - Q dt uL uL n) := by
    filter_upwards [hsmall] with dt hdt
    have hthm := thm_hllc_entropy_inequality hCv hΓ hPi huL huL huR n hdt.1 zero_lt_one
      (hcfl_of hdt.1 hdt.2 (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_left _ _)))
      hdiagL.2.2.2.2.1 hdiagL.2.2.2.2.2.1 hsLs hssR hdiagL.2.2.1 hdiagL.2.2.2.1 hqL hqR
      (hdiagL.2.2.2.2.2.2.1.symm ▸ huL'.1) (hdiagL.2.2.2.2.2.2.2.symm ▸ huL'.1) hSL hSR hentL hentR
    simpa [dM, dP, Q, sLOf, sROf, hllcThreePointUpdateOfSpeeds_def, threePointUpdate_def] using hthm
  have hineqR : ∀ᶠ dt in nhdsWithin 0 (Set.Ioi 0),
      entropy Cv (threePointUpdate dM dP dt 1 uL uR uR n) ≤
        entropy Cv uR - (dt / 1) * (Q dt uR uR n - Q dt uL uR n) := by
    filter_upwards [hsmall] with dt hdt
    have hthm := thm_hllc_entropy_inequality hCv hΓ hPi huL huR huR n hdt.1 zero_lt_one
      (hcfl_of hdt.1 hdt.2 (max_le (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
      hsLs hssR hdiagR.2.2.2.2.1 hdiagR.2.2.2.2.2.1 hqL hqR hdiagR.2.2.1 hdiagR.2.2.2.1
      hSL hSR (hdiagR.2.2.2.2.2.2.1.symm ▸ huR'.1) (hdiagR.2.2.2.2.2.2.2.symm ▸ huR'.1)
      (by rw [hdiagR.2.2.2.2.2.2.1]) (by rw [hdiagR.2.2.2.2.2.2.2])
    simpa [dM, dP, Q, sLOf, sROf, hllcThreePointUpdateOfSpeeds_def, threePointUpdate_def] using hthm
  have hcor := cor_threePoint_entropy_ineq_implies_entropyStable hCv zero_lt_one huL huR n dM dP Q
    (by simpa [dM, sLOf, sROf] using hpure.1) (by simpa [dM, sLOf, sROf] using hpure.2.1)
    (by simpa [dP, sLOf, sROf] using hpure.2.2.1) (by simpa [dP, sLOf, sROf] using hpure.2.2.2)
    (dHLLC_consistent_of_speeds n huL'.1.density_ne_zero (by linarith [hdiagL.1])
      (by linarith [hdiagL.2.1]) (add_pos hdiagL.2.2.1 hdiagL.2.2.2.1).ne').2
    (dHLLC_consistent_of_speeds n huR'.1.density_ne_zero (by linarith [hdiagR.1])
      (by linarith [hdiagR.2.1]) (add_pos hdiagR.2.2.1 hdiagR.2.2.2.1).ne').1
    (fun _ _ u hu => by
      have hd := hdiag u hu
      exact hllcEntropyFlux_self n (mem_purePhaseSet_iff.mp hu).1.density_ne_zero
        (by linarith [hd.1]) (by linarith [hd.2.1]) (add_pos hd.2.2.1 hd.2.2.2.1).ne')
    hineqL hineqR
  simpa [dM, dP, sLOf, sROf] using hcor

/-! ### Section 5.3.1 (Eq. (71)): Discrete Specific Entropy Minimum Principle -/

/-- Eq. (71) (`main.tex:1448–1452`): discrete minimum principle for specific physical entropy
`s(u)` on pure phases for the three-point HLLC scheme. -/
theorem thm_hllc_specificEntropy_min_principle {d : ℕ} {Cv Γ₀ pi₀ dt h : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uC uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huC : uC ∈ purePhaseSet d Γ₀ pi₀)
    (huR : uR ∈ purePhaseSet d Γ₀ pi₀) (n : Fin d → ℝ) {sL₁ sR₁ sL₂ sR₂ : ℝ}
    (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : (dt / h) * max (max |sL₁| |sR₁|) (max |sL₂| |sR₂|) ≤ 1 / 2)
    (hsL₁ : sL₁ < hllcStarSpeed uL uC n sL₁ sR₁) (hsR₁ : hllcStarSpeed uL uC n sL₁ sR₁ < sR₁)
    (hsL₂ : sL₂ < hllcStarSpeed uC uR n sL₂ sR₂) (hsR₂ : hllcStarSpeed uC uR n sL₂ sR₂ < sR₂)
    (hqL₁ : 0 < hllcMassFluxLeft uL n sL₁) (hqR₁ : 0 < hllcMassFluxRight uC n sR₁)
    (hqL₂ : 0 < hllcMassFluxLeft uC n sL₂) (hqR₂ : 0 < hllcMassFluxRight uR n sR₂)
    (hS1L : Admissible (hllcStarStateLeft uL uC n sL₁ sR₁))
    (hS1R : Admissible (hllcStarStateRight uL uC n sL₁ sR₁))
    (hS2L : Admissible (hllcStarStateLeft uC uR n sL₂ sR₂))
    (hS2R : Admissible (hllcStarStateRight uC uR n sL₂ sR₂))
    (hentL₁ : specificEntropyState Cv uL ≤
      specificEntropyState Cv (hllcStarStateLeft uL uC n sL₁ sR₁))
    (hentR₁ : specificEntropyState Cv uC ≤
      specificEntropyState Cv (hllcStarStateRight uL uC n sL₁ sR₁))
    (hentL₂ : specificEntropyState Cv uC ≤
      specificEntropyState Cv (hllcStarStateLeft uC uR n sL₂ sR₂))
    (hentR₂ : specificEntropyState Cv uR ≤
      specificEntropyState Cv (hllcStarStateRight uC uR n sL₂ sR₂)) :
    min (min (specificEntropyState Cv uL) (specificEntropyState Cv uC))
        (specificEntropyState Cv uR) ≤
      specificEntropyState Cv (hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂) := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₇, hsum, heq⟩ :=
    hllcThreePointUpdateOfSpeeds_eq_convexComb uL uC uR n hdt hh
      (mem_purePhaseSet_iff.mp huL).1.density_pos (mem_purePhaseSet_iff.mp huC).1.density_pos
      (mem_purePhaseSet_iff.mp huR).1.density_pos hsL₁ hsR₁ hsL₂ hsR₂
      hqL₁.ne' hqR₁.ne' (add_pos hqL₁ hqR₁).ne' hqL₂.ne' hqR₂.ne' (add_pos hqL₂ hqR₂).ne' hcfl
  set s₀ := min (min (specificEntropyState Cv uL) (specificEntropyState Cv uC))
    (specificEntropyState Cv uR)
  have hsL : s₀ ≤ specificEntropyState Cv uL := le_trans (min_le_left _ _) (min_le_left _ _)
  have hsC : s₀ ≤ specificEntropyState Cv uC := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsR : s₀ ≤ specificEntropyState Cv uR := min_le_right _ _
  let w : Fin 7 → ℝ := ![w₁, w₂, w₃, w₄, w₅, w₆, w₇]
  let st : Fin 7 → (Fin (d + 4) → ℝ) :=
    ![uL, hllcStarStateLeft uL uC n sL₁ sR₁, hllcStarStateRight uL uC n sL₁ sR₁, uC,
      hllcStarStateLeft uC uR n sL₂ sR₂, hllcStarStateRight uC uR n sL₂ sR₂, uR]
  have hvec : hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂ =
      ∑ i : Fin 7, w i • st i := by
    rw [heq]; simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, w, st, Matrix.cons_val_zero, Matrix.cons_val_succ]; abel
  have hmem := (convex_specificEntropy_superlevel (d := d) (s₀ := s₀) hCv hΓ hPi).sum_mem
    (t := Finset.univ) (w := w) (z := st) (fun i _ => by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_succ, w]; linarith) (fun i _ => by
      fin_cases i
      · exact ⟨huL, hsL⟩
      · exact ⟨mem_purePhaseSet_starLeft huL n hS1L, le_trans hsL hentL₁⟩
      · exact ⟨mem_purePhaseSet_starRight huC n hS1R, le_trans hsC hentR₁⟩
      · exact ⟨huC, hsC⟩
      · exact ⟨mem_purePhaseSet_starLeft huC n hS2L, le_trans hsC hentL₂⟩
      · exact ⟨mem_purePhaseSet_starRight huR n hS2R, le_trans hsR hentR₂⟩
      · exact ⟨huR, hsR⟩)
  rw [← hvec] at hmem; exact hmem.2

end

end Papers.arxiv_2203_11184
