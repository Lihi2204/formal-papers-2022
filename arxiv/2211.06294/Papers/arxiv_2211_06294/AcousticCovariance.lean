module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.ModulatedSoundSpeeds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Erratum 3, Unit-Cell Covariance, and `O(c)` Expansion at `c = 0`

This module formalizes unit-cell covariance, the first-order `O(c)` expansion of `s_±` around
`c = 0`, and Erratum 3 from Section 4.5 (lines 685--693) of Nassar, Norris, and Huang
(`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Erratum 3 counterexample (`erratum3_counterexample`)**:
   refutes the missing square root in `main.tex:692`, showing that on the constant medium
   `ρ ≡ 4, k ≡ 1, L = 1`, `1 / (⟨ρ⟩ ⟨1 / k⟩) = 1 / 4 ≠ 1 / 2 = s_+(0)`.
2. **Unit-cell covariance (`cellCovariance`)**:
   covariance identity `⟨f⟩ ⟨g⟩ - ⟨f g⟩ = -Cov(f, g)`
   (`cellAvg_mul_sub_cellAvg_mul_eq_neg_cellCovariance`).
3. **First-order `O(c)` expansion at `c = 0`**:
   `hasDerivAt_modulatedAcousticPlus_zero` and `hasDerivAt_modulatedAcousticMinus_zero`
   establishing `s_±'(0) = -Cov(ρ, 1 / k) * ŝ₀^2`, sign consequences
   `slow_modulation_of_cov_pos` and `slow_modulation_of_cov_neg`, and strict anti-correlation
   `cellCovariance_neg_of_const_soundSpeed` for constant local sound speed with nonconstant `ρ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.5
(lines 685--693).

## Formalization Notes

* **Erratum 3 (`main.tex`, line 692)**: `main.tex` writes `ŝ_o = 1 / (⟨ρ⟩ ⟨1/k⟩)` without a square
  root. On the constant medium `ρ ≡ 4, k ≡ 1, L = 1`, `1 / (⟨ρ⟩ ⟨1/k⟩) = 1 / 4` whereas
  `s_+(0) = 1 / 2` (`erratum3_counterexample`). The repaired effective sound speed is
  `effectiveSoundSpeed₀ k ρ L = 1 / √(⟨ρ⟩ ⟨1/k⟩)`.
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology

noncomputable section

/-! ### Erratum 3, Unit-Cell Covariance, and `O(c)` Expansion at `c = 0` -/

section Erratum3AndExpansion

/-- Counterexample to `main.tex:692` (`ŝ_o = 1 / (⟨ρ⟩ ⟨1 / k⟩)`): on `ρ ≡ 4`, `k ≡ 1`, `L = 1`,
the paper's un-rooted formula yields `1 / 4`, whereas `s_+(0) = 1 / 2`. -/
theorem erratum3_counterexample :
    (1 : ℝ) / (cellAvg 1 (fun _ ↦ (4 : ℝ)) * cellAvg 1 (fun _ ↦ ((1 : ℝ)⁻¹))) = 1 / 4 ∧
      modulatedAcousticPlus (fun _ ↦ 1) (fun _ ↦ 4) 1 0 = 1 / 2 ∧
      (1 : ℝ) / (cellAvg 1 (fun _ ↦ (4 : ℝ)) * cellAvg 1 (fun _ ↦ ((1 : ℝ)⁻¹))) ≠
        modulatedAcousticPlus (fun _ ↦ 1) (fun _ ↦ 4) 1 0 := by
  have h1 :
      (1 : ℝ) / (cellAvg 1 (fun _ ↦ (4 : ℝ)) * cellAvg 1 (fun _ ↦ ((1 : ℝ)⁻¹))) = 1 / 4 := by
    rw [cellAvg_const one_ne_zero, cellAvg_const one_ne_zero]; norm_num
  have h2 : modulatedAcousticPlus (fun _ ↦ 1) (fun _ ↦ 4) 1 0 = 1 / 2 := by
    rw [modulatedAcousticPlus_zero one_pos (fun _ _ ↦ one_pos) (fun _ _ ↦ by norm_num),
      effectiveSoundSpeed₀_apply, cellAvg_const one_ne_zero, cellAvg_const one_ne_zero]
    have hsqrt : Real.sqrt (4 * 1⁻¹) = 2 := by
      rw [inv_one, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsqrt]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Unit-cell covariance `Cov(f, g) = ⟨(f - ⟨f⟩)(g - ⟨g⟩)⟩` over `[0, L]`. -/
def cellCovariance (L : ℝ) (f g : ℝ → ℝ) : ℝ :=
  cellAvg L (fun x ↦ (f x - cellAvg L f) * (g x - cellAvg L g))

theorem cellCovariance_def (L : ℝ) (f g : ℝ → ℝ) :
    cellCovariance L f g = cellAvg L (fun x ↦ (f x - cellAvg L f) * (g x - cellAvg L g)) := by
  rfl

@[simp, grind =] theorem cellCovariance_apply (L : ℝ) (f g : ℝ → ℝ) :
    cellCovariance L f g = cellAvg L (fun x ↦ (f x - cellAvg L f) * (g x - cellAvg L g)) := by
  rfl

/-- Algebraic covariance identity `⟨f⟩ ⟨g⟩ - ⟨f g⟩ = -Cov(f, g)` (`main.tex`, lines 687--690). -/
theorem cellAvg_mul_sub_cellAvg_mul_eq_neg_cellCovariance {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L)) :
    cellAvg L f * cellAvg L g - cellAvg L (fun x ↦ f x * g x) = -cellCovariance L f g := by
  set F := cellAvg L f
  set G := cellAvg L g
  have hf_int := hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hg_int := hg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hfg_int := (hf.fun_mul hg).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hc_int : IntervalIntegrable (fun _ ↦ F * G) MeasureTheory.volume 0 L :=
    continuousOn_const.intervalIntegrable_of_Icc hL.le
  have hexpand : cellCovariance L f g = cellAvg L (fun x ↦ f x * g x) - F * G := by
    rw [cellCovariance_apply]
    have hfun : (fun x ↦ (f x - F) * (g x - G)) =
        fun x ↦ f x * g x - G * f x - F * g x + F * G := by funext x; ring
    rw [hfun, cellAvg_add ((hfg_int.sub (hf_int.const_mul G)).sub (hg_int.const_mul F)) hc_int,
      cellAvg_sub (hfg_int.sub (hf_int.const_mul G)) (hg_int.const_mul F),
      cellAvg_sub hfg_int (hf_int.const_mul G),
      cellAvg_const_mul, cellAvg_const_mul, cellAvg_const hL.ne']
    change cellAvg L (fun x ↦ f x * g x) - G * F - F * G + F * G =
      cellAvg L (fun x ↦ f x * g x) - F * G
    ring
  linarith

private lemma exists_bdd_on_Icc {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc 0 L, |f x| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hL) hf.abs
  exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ hx₀ hx⟩

private lemma hasDerivAt_zero_of_sq_bound {g : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ c, |c| < δ → |g c - g 0| ≤ C * c ^ 2) :
    HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hsq : ∀ᶠ c : ℝ in 𝓝[≠] 0, ‖c⁻¹ • (g (0 + c) - g 0)‖ ≤ C * |c| := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with c hc hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, abs_mul, abs_inv]
    calc
      |c|⁻¹ * |g c - g 0| ≤ |c|⁻¹ * (C * c ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound c hc) (inv_nonneg.2 (abs_nonneg c))
      _ = C * |c| := by
        rw [← sq_abs c, sq]; field_simp [(abs_pos.2 hne).ne']
  have ht : Tendsto (fun c : ℝ ↦ C * |c|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun c : ℝ ↦ C * |c|) :=
      continuous_const.fun_mul continuous_abs
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hsq ht

/-- Derivative of `fictitiousAcousticSpeed k ρ L` at `c = 0` vanishes (`O(c^2)` perturbation). -/
private lemma hasDerivAt_fictitiousAcousticSpeed_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (fictitiousAcousticSpeed k ρ L) 0 0 := by
  obtain ⟨smin, hsmin_pos, hsmin⟩ := exists_min_localSoundSpeed hL.le hk_cont hρ_cont hk_pos hρ_pos
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_bdd_on_Icc hL.le hρ_cont
  have hk_inv_cont : ContinuousOn (fun x ↦ (k x)⁻¹) (Set.Icc 0 L) := by
    have hc := hk_cont.inv₀ (fun x hx ↦ (hk_pos x hx).ne')
    rwa [Pi.inv_def] at hc
  obtain ⟨Mk, hMk0, hMk⟩ := exists_bdd_on_Icc hL.le hk_inv_cont
  set δ := smin / 2
  have hδ : 0 < δ := half_pos hsmin_pos
  have hc0_abs : ∀ x ∈ Set.Icc 0 L, |(0 : ℝ)| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_zero]; exact localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)
  have hden_pos : ∀ c, |c| < δ → ∀ x ∈ Set.Icc 0 L, (3 / 4 : ℝ) * smin ^ 2 ≤
      localSoundSpeed k ρ x ^ 2 - c ^ 2 := fun c hc x hx ↦
    sq_sub_sq_ge_three_quarters hsmin_pos hsmin hc hx
  have hc_lt : ∀ c, |c| < δ → ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x :=
    fun c hc x hx ↦ lt_of_lt_of_le hc (by dsimp only [δ]; linarith [hsmin_pos, hsmin x hx])
  have hA1 : HasDerivAt (fun c ↦ cellAvg L (fictitiousDensity k ρ c)) 0 0 := by
    refine hasDerivAt_zero_of_sq_bound (C := Mρ / ((3 / 4) * smin ^ 2)) hδ fun c hc ↦ ?_
    have hc_abs := hc_lt c hc
    have hc_cont := continuousOn_fictitiousDensity hk_cont hρ_cont hk_pos hρ_pos hc_abs
    have h0_cont := continuousOn_fictitiousDensity hk_cont hρ_cont hk_pos hρ_pos hc0_abs
    have hdiff_cont : ContinuousOn
        (fun x ↦ fictitiousDensity k ρ c x - fictitiousDensity k ρ 0 x) (Set.Icc 0 L) :=
      hc_cont.fun_sub h0_cont
    rw [← cellAvg_sub (hc_cont.intervalIntegrable_of_Icc hL.le)
      (h0_cont.intervalIntegrable_of_Icc hL.le)]
    refine (abs_cellAvg_le hL hdiff_cont).trans
      ((cellAvg_mono_on hL.le hdiff_cont.abs continuousOn_const fun x hx ↦ ?_).trans_eq
        (cellAvg_const hL.ne' _))
    have hs_ne := (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne'
    have hdp : 0 < localSoundSpeed k ρ x ^ 2 - c ^ 2 :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_pos c hc x hx)
    have h0_eq : fictitiousDensity k ρ 0 x = ρ x := by
      rw [fictitiousDensity_apply, zero_pow two_ne_zero, sub_zero,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hs_ne)]
    have hEq : fictitiousDensity k ρ c x - fictitiousDensity k ρ 0 x =
        ρ x * c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by
      rw [h0_eq, fictitiousDensity_apply]; field_simp [hdp.ne']; ring
    rw [hEq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_pos hdp]
    exact (div_le_div₀ (mul_nonneg hMρ0 (sq_nonneg c))
      (mul_le_mul_of_nonneg_right (hMρ x hx) (sq_nonneg c))
      (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_pos c hc x hx)).trans_eq
      (div_mul_eq_mul_div _ _ _).symm
  have hA2 : HasDerivAt (fun c ↦ cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) 0 0 := by
    refine hasDerivAt_zero_of_sq_bound (C := Mk / ((3 / 4) * smin ^ 2)) hδ fun c hc ↦ ?_
    have hc_abs := hc_lt c hc
    have hc_cont := continuousOn_fictitiousStiff_inv hk_cont hρ_cont hk_pos hρ_pos hc_abs
    have h0_cont := continuousOn_fictitiousStiff_inv hk_cont hρ_cont hk_pos hρ_pos hc0_abs
    have hdiff_cont : ContinuousOn
        (fun x ↦ (fictitiousStiff k ρ c x)⁻¹ - (fictitiousStiff k ρ 0 x)⁻¹) (Set.Icc 0 L) :=
      hc_cont.fun_sub h0_cont
    rw [← cellAvg_sub (hc_cont.intervalIntegrable_of_Icc hL.le)
      (h0_cont.intervalIntegrable_of_Icc hL.le)]
    refine (abs_cellAvg_le hL hdiff_cont).trans
      ((cellAvg_mono_on hL.le hdiff_cont.abs continuousOn_const fun x hx ↦ ?_).trans_eq
        (cellAvg_const hL.ne' _))
    have hs_ne := (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne'
    have hdp : 0 < localSoundSpeed k ρ x ^ 2 - c ^ 2 :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_pos c hc x hx)
    have h0_eq : (fictitiousStiff k ρ 0 x)⁻¹ = (k x)⁻¹ := by
      rw [fictitiousStiff_apply, zero_pow two_ne_zero, sub_zero,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hs_ne)]
    have hEq : (fictitiousStiff k ρ c x)⁻¹ - (fictitiousStiff k ρ 0 x)⁻¹ =
        (k x)⁻¹ * c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by
      rw [h0_eq, fictitiousStiff_apply]
      field_simp [(hk_pos x hx).ne', hdp.ne']; ring
    rw [hEq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_pos hdp]
    exact (div_le_div₀ (mul_nonneg hMk0 (sq_nonneg c))
      (mul_le_mul_of_nonneg_right (hMk x hx) (sq_nonneg c))
      (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_pos c hc x hx)).trans_eq
      (div_mul_eq_mul_div _ _ _).symm
  have hprod : HasDerivAt (fun c ↦ cellAvg L (fictitiousDensity k ρ c) *
      cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) 0 0 := by
    convert hA1.fun_mul hA2 using 1; ring
  have hprod0_pos : 0 < cellAvg L (fictitiousDensity k ρ 0) *
      cellAvg L (fun x ↦ (fictitiousStiff k ρ 0 x)⁻¹) := by
    have hsqp :=
      sq_pos_of_pos (fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc0_abs)
    rw [fictitiousAcousticSpeed_sq hL hk_pos hρ_pos hc0_abs] at hsqp; exact inv_pos.1 hsqp
  have hsqrt : HasDerivAt (fun c ↦ Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
      cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹))) 0 0 := by
    convert hprod.sqrt hprod0_pos.ne' using 1; simp
  have hinv : HasDerivAt (fun c ↦ (Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
      cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)))⁻¹) 0 0 := by
    convert hsqrt.fun_inv (Real.sqrt_pos.2 hprod0_pos).ne' using 1; simp
  have hfun : fictitiousAcousticSpeed k ρ L = fun c ↦
      (Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)))⁻¹ := by
    funext c; rw [fictitiousAcousticSpeed_apply, one_div]
  rwa [hfun]

private lemma hasDerivAt_cellAvg_soundSq_div_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (fun c ↦ cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
      (localSoundSpeed k ρ x ^ 2 - c ^ 2))) 0 0 := by
  obtain ⟨smin, hsmin_pos, hsmin⟩ := exists_min_localSoundSpeed hL.le hk_cont hρ_cont hk_pos hρ_pos
  refine hasDerivAt_zero_of_sq_bound (C := ((3 / 4) * smin ^ 2)⁻¹)
    (half_pos hsmin_pos) fun c hc ↦ ?_
  have hden_lb : ∀ x ∈ Set.Icc 0 L, (3 / 4 : ℝ) * smin ^ 2 ≤ localSoundSpeed k ρ x ^ 2 - c ^ 2 :=
    fun x hx ↦ sq_sub_sq_ge_three_quarters hsmin_pos hsmin hc hx
  have hs_cont := continuousOn_localSoundSpeed hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_cont := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_ne : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := fun x hx ↦
    (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_lb x hx)).ne'
  have h1_cont : ContinuousOn
      (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) (Set.Icc 0 L) :=
    (hs_cont.fun_pow 2).div₀ hden_cont hden_ne
  rw [cellAvg_soundSq_div_zero hL hk_pos hρ_pos, ← cellAvg_const hL.ne' 1,
    ← cellAvg_sub (h1_cont.intervalIntegrable_of_Icc hL.le)
      ((continuousOn_const (c := (1 : ℝ))).intervalIntegrable_of_Icc hL.le)]
  refine (abs_cellAvg_le hL (h1_cont.fun_sub continuousOn_const)).trans
    ((cellAvg_mono_on hL.le (h1_cont.fun_sub continuousOn_const).abs continuousOn_const
      fun x hx ↦ ?_).trans_eq (cellAvg_const hL.ne' _))
  have hdp : 0 < localSoundSpeed k ρ x ^ 2 - c ^ 2 :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_lb x hx)
  have hEq : localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) - 1 =
      c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by field_simp [hdp.ne']; ring
  rw [hEq, abs_div, abs_of_nonneg (sq_nonneg c), abs_of_pos hdp, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos (by norm_num) (pow_pos hsmin_pos 2))
    (hden_lb x hx)

private lemma hasDerivAt_cellAvg_shearCoeff_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (fun c ↦ cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))
      (cellAvg L (fun x ↦ ρ x / k x)) 0 := by
  obtain ⟨smin, hsmin_pos, hsmin⟩ := exists_min_localSoundSpeed hL.le hk_cont hρ_cont hk_pos hρ_pos
  set δ := smin / 2
  have hden_lb : ∀ c, |c| < δ → ∀ x ∈ Set.Icc 0 L, (3 / 4 : ℝ) * smin ^ 2 ≤
      localSoundSpeed k ρ x ^ 2 - c ^ 2 := fun c hc x hx ↦
    sq_sub_sq_ge_three_quarters hsmin_pos hsmin hc hx
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ c in 𝓝[≠] (0 : ℝ),
      ‖c⁻¹ • (cellAvg L (fun x ↦ (0 + c) / (localSoundSpeed k ρ x ^ 2 - (0 + c) ^ 2)) -
          cellAvg L (fun x ↦ (0 : ℝ) / (localSoundSpeed k ρ x ^ 2 - 0 ^ 2))) -
          cellAvg L (fun x ↦ ρ x / k x)‖ ≤
        ((3 / 4 : ℝ) * smin ^ 4)⁻¹ * c ^ 2 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 (half_pos hsmin_pos)] with c hc hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
    rw [zero_add, Real.norm_eq_abs, cellAvg_shearCoeff_zero, sub_zero]
    have hmul : c⁻¹ • cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
        cellAvg L (fun x ↦ (localSoundSpeed k ρ x ^ 2 - c ^ 2)⁻¹) := by
      have hfun : (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
          fun x ↦ c * (localSoundSpeed k ρ x ^ 2 - c ^ 2)⁻¹ := by funext x; ring
      rw [hfun, cellAvg_const_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hmul]
    have hden_cont := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
    have hden_ne : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := fun x hx ↦
      (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_lb c hc x hx)).ne'
    have hinv_cont : ContinuousOn (fun x ↦ (localSoundSpeed k ρ x ^ 2 - c ^ 2)⁻¹)
        (Set.Icc 0 L) := by
      have hc' := hden_cont.inv₀ hden_ne
      rwa [Pi.inv_def] at hc'
    have hρk_cont := hρ_cont.div₀ hk_cont (fun x hx ↦ (hk_pos x hx).ne')
    rw [← cellAvg_sub (hinv_cont.intervalIntegrable_of_Icc hL.le)
      (hρk_cont.intervalIntegrable_of_Icc hL.le)]
    refine (abs_cellAvg_le hL (hinv_cont.fun_sub hρk_cont)).trans
      ((cellAvg_mono_on hL.le (hinv_cont.fun_sub hρk_cont).abs continuousOn_const
        fun x hx ↦ ?_).trans_eq (cellAvg_const hL.ne' _))
    have hs_sq := sq_localSoundSpeed (hk_pos x hx).le (hρ_pos x hx)
    have hdp : 0 < localSoundSpeed k ρ x ^ 2 - c ^ 2 :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hsmin_pos 2)) (hden_lb c hc x hx)
    have hs_p2 : 0 < localSoundSpeed k ρ x ^ 2 :=
      pow_pos (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)) 2
    have hρk_eq : ρ x / k x = (localSoundSpeed k ρ x ^ 2)⁻¹ := by
      rw [hs_sq]; field_simp [(hk_pos x hx).ne', (hρ_pos x hx).ne']
    have hEq : (localSoundSpeed k ρ x ^ 2 - c ^ 2)⁻¹ - ρ x / k x =
        c ^ 2 / (localSoundSpeed k ρ x ^ 2 * (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
      rw [hρk_eq, inv_sub_inv hdp.ne' hs_p2.ne']; ring
    change |(localSoundSpeed k ρ x ^ 2 - c ^ 2)⁻¹ - ρ x / k x| ≤ _
    rw [hEq, abs_div, abs_of_nonneg (sq_nonneg c), abs_of_pos (mul_pos hs_p2 hdp), inv_mul_eq_div]
    refine div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos (by norm_num) (pow_pos hsmin_pos 4)) ?_
    have hs2_ge : smin ^ 2 ≤ localSoundSpeed k ρ x ^ 2 :=
      sq_le_sq' (by linarith [hsmin_pos, hsmin x hx]) (hsmin x hx)
    linarith [mul_le_mul hs2_ge (hden_lb c hc x hx)
      (mul_pos (by norm_num) (pow_pos hsmin_pos 2)).le hs_p2.le]
  have ht0 : Tendsto (fun c : ℝ ↦ ((3 / 4 : ℝ) * smin ^ 4)⁻¹ * c ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun c : ℝ ↦ ((3 / 4 : ℝ) * smin ^ 4)⁻¹ * c ^ 2) :=
      continuous_const.fun_mul (continuous_id.fun_pow 2)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ht0

private lemma deriv_zero_eval_cov {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    1 - effectiveSoundSpeed₀ k ρ L ^ 2 * cellAvg L (fun x ↦ ρ x / k x) =
      -cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2 := by
  have hk_inv_cont : ContinuousOn (fun x ↦ (k x)⁻¹) (Set.Icc 0 L) := by
    have hc := hk_cont.inv₀ (fun x hx ↦ (hk_pos x hx).ne')
    rwa [Pi.inv_def] at hc
  have hcov := cellAvg_mul_sub_cellAvg_mul_eq_neg_cellCovariance hL hρ_cont hk_inv_cont
  have hρk : cellAvg L (fun x ↦ ρ x * (k x)⁻¹) = cellAvg L (fun x ↦ ρ x / k x) :=
    cellAvg_congr_Icc hL.le fun x _ ↦ (div_eq_mul_inv (ρ x) (k x)).symm
  change cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹) - cellAvg L (fun x ↦ ρ x * (k x)⁻¹) =
    -cellCovariance L ρ (fun x ↦ (k x)⁻¹) at hcov
  rw [hρk] at hcov
  set P := cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹)
  have hprod_ne : P ≠ 0 :=
    (mul_pos (cellAvg_pos hL hρ_cont hρ_pos)
      (cellAvg_pos hL hk_inv_cont (fun x hx ↦ inv_pos.2 (hk_pos x hx)))).ne'
  rw [← hcov, effectiveSoundSpeed₀_sq hL hk_pos hρ_pos]
  change 1 - P⁻¹ * cellAvg L (fun x ↦ ρ x / k x) = (P - cellAvg L (fun x ↦ ρ x / k x)) * P⁻¹
  field_simp [hprod_ne]

private lemma hasDerivAt_modulated_zero {k ρ : ℝ → ℝ} {L : ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hL : 0 < L) (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (fun c ↦
      (c + σ * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))) /
      (1 + σ * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))))
      (-cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2) 0 := by
  have hsHat := hasDerivAt_fictitiousAcousticSpeed_zero hL hk_cont hρ_cont hk_pos hρ_pos
  have hB1 := hasDerivAt_cellAvg_soundSq_div_zero hL hk_cont hρ_cont hk_pos hρ_pos
  have hB2 := hasDerivAt_cellAvg_shearCoeff_zero hL hk_cont hρ_cont hk_pos hρ_pos
  have hsHat0 := fictitiousAcousticSpeed_zero hL hk_pos hρ_pos
  have hB1_0 := cellAvg_soundSq_div_zero hL hk_pos hρ_pos
  have hB2_0 := cellAvg_shearCoeff_zero k ρ L
  have hnum : HasDerivAt (fun c ↦ c + σ * (fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))))
      1 0 := by
    convert (hasDerivAt_id' 0).fun_add ((hsHat.fun_mul hB1).const_mul σ) using 1
    simp
  have hden : HasDerivAt (fun c ↦ 1 + σ * (fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))))
      (σ * (effectiveSoundSpeed₀ k ρ L * cellAvg L (fun x ↦ ρ x / k x))) 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hsHat.fun_mul hB2).const_mul σ) using 1
    rw [hsHat0, hB2_0]; ring
  have hdiv := hnum.fun_div hden (by rw [hB2_0, mul_zero, mul_zero, add_zero]; exact one_ne_zero)
  have hcov := deriv_zero_eval_cov hL hk_cont hρ_cont hk_pos hρ_pos
  convert hdiv using 1
  rw [hsHat0, hB1_0, hB2_0]
  calc
    -cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2
        = 1 - effectiveSoundSpeed₀ k ρ L ^ 2 * cellAvg L (fun x ↦ ρ x / k x) := hcov.symm
    _ = 1 - σ ^ 2 * effectiveSoundSpeed₀ k ρ L ^ 2 * cellAvg L (fun x ↦ ρ x / k x) := by
          rw [hσ, one_mul]
    _ = (1 * (1 + σ * (effectiveSoundSpeed₀ k ρ L * 0)) -
          (0 + σ * (effectiveSoundSpeed₀ k ρ L * 1)) *
            (σ * (effectiveSoundSpeed₀ k ρ L * cellAvg L (fun x ↦ ρ x / k x)))) /
          (1 + σ * (effectiveSoundSpeed₀ k ρ L * 0)) ^ 2 := by ring

/-- First-order `O(c)` derivative of `modulatedAcousticPlus` at `c = 0` (`main.tex`,
lines 686--691): `s_+'(0) = -Cov(ρ, 1/k) * ŝ₀^2`. -/
theorem hasDerivAt_modulatedAcousticPlus_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (modulatedAcousticPlus k ρ L)
      (-cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2) 0 := by
  have h := hasDerivAt_modulated_zero (one_pow 2) hL hk_cont hρ_cont hk_pos hρ_pos
  have hfun : modulatedAcousticPlus k ρ L = fun c ↦
      (c + 1 * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))) /
      (1 + 1 * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))) := by
    funext c; rw [modulatedAcousticPlus_apply, one_mul, one_mul]
  rwa [hfun]

/-- First-order `O(c)` derivative of `modulatedAcousticMinus` at `c = 0` (`main.tex`,
lines 686--691): `s_-'(0) = -Cov(ρ, 1/k) * ŝ₀^2`. -/
theorem hasDerivAt_modulatedAcousticMinus_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    HasDerivAt (modulatedAcousticMinus k ρ L)
      (-cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2) 0 := by
  have h := hasDerivAt_modulated_zero (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hL hk_cont hρ_cont hk_pos hρ_pos
  have hfun : modulatedAcousticMinus k ρ L = fun c ↦
      (c + (-1) * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))) /
      (1 + (-1) * (fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))) := by
    funext c; rw [modulatedAcousticMinus_apply]; ring_nf
  rwa [hfun]

private lemma ev_lt_of_deriv_neg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf' : f' < 0) :
    ∀ᶠ c in 𝓝[>] 0, f c < f 0 := by
  have hgt : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))
  filter_upwards [hgt.eventually (Iio_mem_nhds hf'), self_mem_nhdsWithin] with c hc hpos
  have hc_pos : (0 : ℝ) < c := hpos
  rw [slope_def_field, sub_zero] at hc
  linarith [(div_neg_iff.1 hc).elim (fun h ↦ absurd h.2 hc_pos.asymm) (fun h ↦ h.1)]

private lemma ev_gt_of_deriv_pos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf' : 0 < f') :
    ∀ᶠ c in 𝓝[>] 0, f 0 < f c := by
  have hgt : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))
  filter_upwards [hgt.eventually (Ioi_mem_nhds hf'), self_mem_nhdsWithin] with c hc hpos
  have hc_pos : (0 : ℝ) < c := hpos
  rw [slope_def_field, sub_zero] at hc
  linarith [(div_pos_iff.1 hc).elim (fun h ↦ h.1) (fun h ↦ absurd hc_pos (not_lt.2 h.2.le))]

/-- When `Cov(ρ, 1/k) > 0` (correlated), slow modulations (`0 < c ≪ 1`) decelerate `s_+`
(`s_+(c) < ŝ₀`) and accelerate `|s_-|` (`s_-(c) < -ŝ₀`). -/
theorem slow_modulation_of_cov_pos {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hcov : 0 < cellCovariance L ρ (fun x ↦ (k x)⁻¹)) :
    (∀ᶠ c in 𝓝[>] 0, modulatedAcousticPlus k ρ L c < effectiveSoundSpeed₀ k ρ L ∧
      modulatedAcousticMinus k ρ L c < -effectiveSoundSpeed₀ k ρ L) := by
  have hderiv_neg : -cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hcov)
      (pow_pos (effectiveSoundSpeed₀_pos hL hk_cont hρ_cont hk_pos hρ_pos) 2)
  have hplus := ev_lt_of_deriv_neg
    (hasDerivAt_modulatedAcousticPlus_zero hL hk_cont hρ_cont hk_pos hρ_pos) hderiv_neg
  have hminus := ev_lt_of_deriv_neg
    (hasDerivAt_modulatedAcousticMinus_zero hL hk_cont hρ_cont hk_pos hρ_pos) hderiv_neg
  rw [modulatedAcousticPlus_zero hL hk_pos hρ_pos] at hplus
  rw [modulatedAcousticMinus_zero hL hk_pos hρ_pos] at hminus
  exact hplus.and hminus

/-- When `Cov(ρ, 1/k) < 0` (anti-correlated), slow modulations (`0 < c ≪ 1`) accelerate `s_+`
(`ŝ₀ < s_+(c)`) and decelerate `|s_-|` (`-ŝ₀ < s_-(c) < 0`). -/
theorem slow_modulation_of_cov_neg {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hcov : cellCovariance L ρ (fun x ↦ (k x)⁻¹) < 0) :
    (∀ᶠ c in 𝓝[>] 0, effectiveSoundSpeed₀ k ρ L < modulatedAcousticPlus k ρ L c ∧
      -effectiveSoundSpeed₀ k ρ L < modulatedAcousticMinus k ρ L c ∧
      modulatedAcousticMinus k ρ L c < 0) := by
  have hderiv_pos : 0 < -cellCovariance L ρ (fun x ↦ (k x)⁻¹) * effectiveSoundSpeed₀ k ρ L ^ 2 :=
    mul_pos (neg_pos.2 hcov)
      (pow_pos (effectiveSoundSpeed₀_pos hL hk_cont hρ_cont hk_pos hρ_pos) 2)
  have hplus := ev_gt_of_deriv_pos
    (hasDerivAt_modulatedAcousticPlus_zero hL hk_cont hρ_cont hk_pos hρ_pos) hderiv_pos
  have hminus := ev_gt_of_deriv_pos
    (hasDerivAt_modulatedAcousticMinus_zero hL hk_cont hρ_cont hk_pos hρ_pos) hderiv_pos
  rw [modulatedAcousticPlus_zero hL hk_pos hρ_pos] at hplus
  rw [modulatedAcousticMinus_zero hL hk_pos hρ_pos] at hminus
  have hminus_cont :=
    (hasDerivAt_modulatedAcousticMinus_zero hL hk_cont hρ_cont hk_pos hρ_pos).continuousAt
  have hm0 : modulatedAcousticMinus k ρ L 0 < 0 := by
    rw [modulatedAcousticMinus_zero hL hk_pos hρ_pos]
    exact neg_neg_of_pos (effectiveSoundSpeed₀_pos hL hk_cont hρ_cont hk_pos hρ_pos)
  have hminus_neg : ∀ᶠ c in 𝓝[>] 0, modulatedAcousticMinus k ρ L c < 0 :=
    (hminus_cont.tendsto.eventually (Iio_mem_nhds hm0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hplus, hminus, hminus_neg] with c hc1 hc2 hc3
  exact ⟨hc1, hc2, hc3⟩

/-- Constant local sound speed `k(x) = s₀^2 * ρ(x)` (`0 < s₀`) with continuous positive nonconstant
`ρ` always yields strict anti-correlation `Cov(ρ, 1/k) < 0` (`main.tex`, line 692). -/
theorem cellCovariance_neg_of_const_soundSpeed {k ρ : ℝ → ℝ} {L s₀ : ℝ} (hL : 0 < L)
    (hs₀ : 0 < s₀) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hk_eq : ∀ x ∈ Set.Icc 0 L, k x = s₀ ^ 2 * ρ x)
    (hρ_nonconst : ∃ x₁ ∈ Set.Icc 0 L, ∃ x₂ ∈ Set.Icc 0 L, ρ x₁ ≠ ρ x₂) :
    cellCovariance L ρ (fun x ↦ (k x)⁻¹) < 0 := by
  have hk_cont : ContinuousOn k (Set.Icc 0 L) :=
    (continuousOn_const.fun_mul hρ_cont).congr (fun x hx ↦ hk_eq x hx)
  have hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x := fun x hx ↦ by
    rw [hk_eq x hx]; exact mul_pos (pow_pos hs₀ 2) (hρ_pos x hx)
  have hk_inv_cont : ContinuousOn (fun x ↦ (k x)⁻¹) (Set.Icc 0 L) := by
    have hc := hk_cont.inv₀ (fun x hx ↦ (hk_pos x hx).ne')
    rwa [Pi.inv_def] at hc
  have hcov := cellAvg_mul_sub_cellAvg_mul_eq_neg_cellCovariance hL hρ_cont hk_inv_cont
  change cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹) - cellAvg L (fun x ↦ ρ x * (k x)⁻¹) =
    -cellCovariance L ρ (fun x ↦ (k x)⁻¹) at hcov
  have h1 : cellAvg L (fun x ↦ (k x)⁻¹) = (s₀ ^ 2)⁻¹ * cellAvg L (fun x ↦ (ρ x)⁻¹) := by
    rw [← cellAvg_const_mul]
    exact cellAvg_congr_Icc hL.le fun x hx ↦ by rw [hk_eq x hx, mul_inv]
  have h2 : cellAvg L (fun x ↦ ρ x * (k x)⁻¹) = (s₀ ^ 2)⁻¹ :=
    (cellAvg_congr_Icc hL.le fun x hx ↦ by
      rw [hk_eq x hx]; field_simp [hs₀.ne', (hρ_pos x hx).ne']).trans (cellAvg_const hL.ne' _)
  have hcs := one_lt_cellAvg_mul_cellAvg_inv hL hρ_cont hρ_pos hρ_nonconst
  have hpos :
      0 < cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹) - cellAvg L (fun x ↦ ρ x * (k x)⁻¹) := by
    rw [h1, h2]
    have hs2_pos : 0 < (s₀ ^ 2)⁻¹ := inv_pos.2 (pow_pos hs₀ 2)
    nlinarith [mul_pos hs2_pos (sub_pos.2 hcs)]
  linarith

end Erratum3AndExpansion

end

end Papers.arxiv_2211_06294
