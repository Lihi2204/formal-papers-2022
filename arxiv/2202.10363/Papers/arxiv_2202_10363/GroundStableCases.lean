module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.ArrayCases
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Ground UCA Skewed `α`-Stable Laws (`arXiv:2202.10363v1`, Section 3.2, `h = 0`)

This module formalizes the ground-plane (`h = 0`) sector and continuum UCA characteristic functions,
their exact `TauCeti.Probability.stableMeasure` distribution laws, and finite-sector convolution
closure (`Content/CF.tex`, `subsec:SpecificCases`, `eq:UCA_h=0`, `eq:dispersionStable`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.charFun_losInterference_sector_h0_eq`,
  `Papers.arxiv_2202_10363.law_losInterference_sector_h0_eq_stableMeasure`:
  skewed `α`-stable characteristic function and `stableMeasure` law for a single sector at `h = 0`.
- `Papers.arxiv_2202_10363.charFun_losInterference_uca_h0_eq`,
  `Papers.arxiv_2202_10363.law_losInterference_uca_h0_eq_stableMeasure`:
  continuum UCA characteristic function and `stableMeasure` law at `h = 0` (`eq:UCA_h=0`,
  `eq:dispersionStable`).
- `Papers.arxiv_2202_10363.stableMeasure_sector_sum_eq_uca`:
  convolution closure of `K` independent skewed `α`-stable sector interference laws.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:SpecificCases`: `eq:UCA_h=0`, `eq:dispersionStable`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Ground case `h = 0`: skewed `α`-stable law and convolution closure (`eq:UCA_h=0`) -/

private lemma integral_Ioi_polar_h0_exp_sub_one {b ω u g : ℝ} (hb : 1 < b) (hω : ω ≠ 0)
    (hu : 0 < u) (hg : g ≠ 0) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      -((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * u ^ b⁻¹ * |g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let μ : ℝ := Real.sign ω * u * g ^ 2
  have hμ : μ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hu.ne') (pow_ne_zero 2 hg)
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · simp [Real.sign_of_neg hlt]
    · simp [Real.sign_of_pos hgt]
  have h_rw : EqOn
      (fun r : ℝ ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1))
      (fun r : ℝ ↦ -((r : ℂ) * (1 - Complex.exp (((μ * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ) *
        Complex.I))))
      (Ioi 0) := by
    intro r _
    dsimp only
    have hsign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    have hid : ω * (u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) =
        μ * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) := by
      dsimp only [μ]
      calc
        ω * (u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b)
            = (Real.sign ω * |ω|) * (u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) := by rw [hsign]
        _ = Real.sign ω * u * g ^ 2 * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) := by ring
    have hexp : Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ) =
        ((μ * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
      calc
        Complex.I * (ω : ℂ) * ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)
            = ((ω * (u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
        _ = ((μ * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by rw [hid]
    rw [hexp]
    ring
  have h_ann : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      (∫ r in ε..R, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          ∫ t in (|ω| / (R ^ 2 + 0 ^ 2) ^ b)..(|ω| / (ε ^ 2 + 0 ^ 2) ^ b),
            (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) := by
    intro ε R hε hR
    have h_c : (∫ r in ε..R, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        ∫ r in ε..R, -((r : ℂ) * (1 - Complex.exp (((μ * (|ω| / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ) *
          Complex.I))) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
      rw [uIoc_of_le hR] at hr
      exact h_rw (lt_trans hε hr.1)
    rw [h_c, intervalIntegral.integral_neg,
      radial_substitution_annulus hb hω hε.le hR (Or.inr hε)
        (fun t ↦ 1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I))]
    ring
  let F_t : ℝ → ℂ := fun t ↦
    (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ)
  have hFt_int : IntegrableOn F_t (Ioi 0) :=
    integrableOn_one_sub_exp_div_rpow_Ioi hα0 hα1 μ
  have h_lim_left : Tendsto (fun R : ℝ ↦
      ∫ r in (1 : ℝ)..R, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) atTop
      (𝓝 (∫ r in Ioi (1 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1))) :=
    intervalIntegral_tendsto_integral_Ioi 1
      ((integrableOn_polar_exp_sub_one hb).mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id
  have h_lim_right : Tendsto (fun ε : ℝ ↦
      ∫ r in ε..1, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) (𝓝[>] 0)
      (𝓝 (∫ r in Ioc (0 : ℝ) 1, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1))) := by
    let fr : ℝ → ℂ := fun r ↦ (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)
    have hfr_i : IntervalIntegrable fr volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((integrableOn_polar_exp_sub_one hb).mono_set Ioc_subset_Ioi_self)
    have h_prim : ContinuousOn (fun ε : ℝ ↦ ∫ r in ε..1, fr r) (Icc 0 1) := by
      have h_sub : ContinuousOn
          (fun ε : ℝ ↦ (∫ r in (0 : ℝ)..1, fr r) - ∫ r in (0 : ℝ)..ε, fr r) (Icc 0 1) := by
        refine continuousOn_const.sub ?_
        simpa [uIcc_of_le (zero_le_one' ℝ)] using
          intervalIntegral.continuousOn_primitive_interval' hfr_i
            (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      refine h_sub.congr fun ε hε ↦ ?_
      dsimp only
      have h1 := hfr_i.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hε))
      have h2 := hfr_i.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hε) right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine (h_prim.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.tendsto, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact Ioo_subset_Icc_self hε
  have h_t1 : Tendsto (fun R : ℝ ↦ ∫ t in (|ω| / (R ^ 2 + 0 ^ 2) ^ b)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b),
      F_t t) atTop (𝓝 (∫ t in (0 : ℝ)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t)) := by
    have h_end : Tendsto (fun R : ℝ ↦ |ω| / (R ^ 2 + 0 ^ 2) ^ b) atTop (𝓝 0) := by
      have h_pow : Tendsto (fun R : ℝ ↦ (R ^ 2 + 0 ^ 2) ^ b) atTop atTop :=
        (tendsto_rpow_atTop hb0).comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h_pow
    have h_prim : ContinuousOn
        (fun a : ℝ ↦ ∫ t in a..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t)
        (Icc 0 (|ω| / (1 ^ 2 + 0 ^ 2) ^ b)) := by
      have hFt_i : IntervalIntegrable F_t volume 0 (|ω| / (1 ^ 2 + 0 ^ 2) ^ b) :=
        intervalIntegrable_one_sub_exp_div_rpow hα1 μ (by positivity)
      have h_sub : ContinuousOn
          (fun a : ℝ ↦ (∫ t in (0 : ℝ)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t) -
            ∫ t in (0 : ℝ)..a, F_t t) (Icc 0 (|ω| / (1 ^ 2 + 0 ^ 2) ^ b)) := by
        refine continuousOn_const.sub ?_
        simpa [uIcc_of_le (by positivity : 0 ≤ |ω| / (1 ^ 2 + 0 ^ 2) ^ b)] using
          intervalIntegral.continuousOn_primitive_interval' hFt_i
            (left_mem_uIcc (a := (0 : ℝ)) (b := |ω| / (1 ^ 2 + 0 ^ 2) ^ b))
      refine h_sub.congr fun a ha ↦ ?_
      dsimp only
      have h1 := hFt_i.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (by positivity : 0 ≤ |ω| / (1 ^ 2 + 0 ^ 2) ^ b)]; exact ha))
      have h2 := hFt_i.mono_set (uIcc_subset_uIcc (by
        rw [uIcc_of_le (by positivity : 0 ≤ |ω| / (1 ^ 2 + 0 ^ 2) ^ b)]
        exact ha) right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
    have h_ev : ∀ᶠ R : ℝ in atTop,
        |ω| / (R ^ 2 + 0 ^ 2) ^ b ∈ Icc 0 (|ω| / (1 ^ 2 + 0 ^ 2) ^ b) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      refine ⟨by positivity, div_le_div_of_nonneg_left (abs_nonneg ω)
        (by positivity) (Real.rpow_le_rpow (by positivity) (by nlinarith) hb0.le)⟩
    refine (h_prim.continuousWithinAt (left_mem_Icc.mpr (by positivity))).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨h_end, h_ev⟩
  have h_t2 : Tendsto (fun ε : ℝ ↦ ∫ t in (|ω| / (1 ^ 2 + 0 ^ 2) ^ b)..(|ω| / (ε ^ 2 + 0 ^ 2) ^ b),
      F_t t) (𝓝[>] 0) (𝓝 (∫ t in Ici (|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t)) := by
    have h_end : Tendsto (fun ε : ℝ ↦ |ω| / (ε ^ 2 + 0 ^ 2) ^ b) (𝓝[>] 0) atTop := by
      have hpow2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 + 0 ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg 0)
      have hpowb : Tendsto (fun x : ℝ ↦ x ^ b) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [Real.zero_rpow hb0.ne'] using
            (Real.continuousAt_rpow_const (0 : ℝ) b (Or.inr hb0.le)).tendsto.mono_left
              nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          exact Real.rpow_pos_of_pos hx b
      exact (tendsto_inv_nhdsGT_zero.comp (hpowb.comp hpow2)).const_mul_atTop (abs_pos.mpr hω)
        |>.congr fun _ ↦ (div_eq_mul_inv _ _).symm
    have h_ici := intervalIntegral_tendsto_integral_Ioi (|ω| / (1 ^ 2 + 0 ^ 2) ^ b)
      (hFt_int.mono_set (Ioi_subset_Ioi (by positivity))) h_end
    simpa only [integral_Ici_eq_integral_Ioi] using h_ici
  have h_val1 : ∫ r in Ioi (1 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      -((α / 2 * |ω| ^ α : ℝ) : ℂ) * ∫ t in (0 : ℝ)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t := by
    have h_eq : ∀ᶠ R : ℝ in atTop,
        (∫ r in (1 : ℝ)..R, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          ∫ t in (|ω| / (R ^ 2 + 0 ^ 2) ^ b)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact h_ann one_pos hR
    exact tendsto_nhds_unique (h_lim_left.congr' h_eq) (tendsto_const_nhds.mul h_t1)
  have h_val2 : ∫ r in Ioc (0 : ℝ) 1, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      -((α / 2 * |ω| ^ α : ℝ) : ℂ) * ∫ t in Ici (|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t := by
    have h_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ r in ε..1, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          ∫ t in (|ω| / (1 ^ 2 + 0 ^ 2) ^ b)..(|ω| / (ε ^ 2 + 0 ^ 2) ^ b), F_t t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact h_ann hε.1 hε.2.le
    exact tendsto_nhds_unique (h_lim_right.congr' h_eq) (tendsto_const_nhds.mul h_t2)
  have h_split_r : ∫ r in Ioi (0 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      (∫ r in Ioc (0 : ℝ) 1, (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) +
      (∫ r in Ioi (1 : ℝ), (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((u * g ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) := by
    have hint_r := integrableOn_polar_exp_sub_one (b := b) (h := 0) (ω := ω) (u := u) (g := g) hb
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_r.mono_set Ioc_subset_Ioi_self)
      (hint_r.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h_split_t : (∫ t in (0 : ℝ)..(|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t) +
      (∫ t in Ici (|ω| / (1 ^ 2 + 0 ^ 2) ^ b), F_t t) = ∫ t in Ioi (0 : ℝ), F_t t := by
    let T1 : ℝ := |ω| / (1 ^ 2 + 0 ^ 2) ^ b
    have hT1_pos : 0 < T1 := by positivity
    rw [intervalIntegral.integral_of_le hT1_pos.le, integral_Ici_eq_integral_Ioi,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hFt_int.mono_set Ioc_subset_Ioi_self) (hFt_int.mono_set (Ioi_subset_Ioi hT1_pos.le)),
      Ioc_union_Ioi_eq_Ioi hT1_pos.le]
  rw [h_split_r, h_val2, h_val1, ← mul_add, add_comm (∫ t in Ici _, _), h_split_t]
  dsimp only [F_t]
  rw [integral_Ioi_one_sub_exp_div_rpow_eq_cAlpha hα0 hα1 hμ]
  have h_abs_μ : |μ| ^ α = u ^ α * |g| ^ (2 * α) := by
    dsimp only [μ]
    rw [abs_mul, abs_mul, abs_of_pos hu, abs_sq]
    have hsign_abs : |Real.sign ω| = 1 := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    rw [hsign_abs, one_mul, Real.mul_rpow hu.le (sq_nonneg _), ← sq_abs g,
      ← Real.rpow_natCast |g| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
  have h_sign_μ : Real.sign μ = Real.sign ω := by
    dsimp only [μ]
    have hpos : 0 < u * g ^ 2 := mul_pos hu (sq_pos_of_ne_zero hg)
    rw [mul_assoc]
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · rw [Real.sign_of_neg hlt, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hpos)]
    · rw [Real.sign_of_pos hgt, one_mul, Real.sign_of_pos hpos]
  rw [h_abs_μ, h_sign_μ, ← mul_assoc]
  have h_pref : -((α / 2 * |ω| ^ α : ℝ) : ℂ) *
      ((u ^ α * |g| ^ (2 * α) / (α * cAlpha α) : ℝ) : ℂ) =
      -((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |g| ^ (2 * α) : ℝ) : ℂ) := by
    rw [neg_mul, ← Complex.ofReal_mul]
    congr 2
    field_simp [hα0.ne']
  rw [h_pref]

private lemma charFun_skewed_stable_eq {α γ ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 ≤ γ) :
    let s : ℝ≥0 := ⟨γ ^ α⁻¹, Real.rpow_nonneg hγ _⟩
    MeasureTheory.charFun (stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2))) ω =
      Complex.exp (-((γ * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
  intro s
  have hs_pow : (s : ℝ) ^ α = γ := by
    change (γ ^ α⁻¹) ^ α = γ
    rw [← Real.rpow_mul hγ, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [charFun_stableMeasure ⟨hα0, by linarith⟩ (by norm_num : |(1 : ℝ)| ≤ 1),
    stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1.ne hα0.ne' 1 s _ ω,
    stableS1Location_of_ne_one hα1.ne 1, one_mul, sub_self, zero_mul, zero_add, abs_mul,
    NNReal.abs_eq, Real.mul_rpow s.coe_nonneg (abs_nonneg ω), hs_pow]
  congr 1
  push_cast
  ring

/-- Skewed `α`-stable characteristic function (`CF.tex:134`, `h = 0`) for a sector `S ⊆ Ioc (-π) π`
with constant gain `gc`, arbitrary density `lam ≥ 0`, `1 < b`, and general fading `μβ`. -/
theorem charFun_losInterference_sector_h0_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Ioc (-Real.pi) Real.pi) (gc ω : ℝ) :
    let _ := Classical.propDecidable
    let G : ℂ → ℝ := fun z ↦ if Complex.arg z ∈ S then gc else 0
    let γk : ℝ := (volume.real S / 2) * lam * |gc| ^ (2 * b⁻¹) *
      (∫ u : ℝ, (max u 0) ^ b⁻¹ ∂μβ) / cAlpha b⁻¹
    MeasureTheory.charFun (P.map (losInterference M_ppp b 0 G ⊤)) ω =
      Complex.exp (-((γk * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ))) := by
  intro _ G γk
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hG_meas : Measurable G :=
    Measurable.ite (hS.preimage Complex.measurable_arg) measurable_const measurable_const
  have hG_bd : ∀ z, |G z| ≤ |gc| := fun z ↦ by
    dsimp only [G]
    split_ifs <;> simp [abs_nonneg]
  rcases eq_or_ne ω 0 with rfl | hω
  · let _ := hP.isProbabilityMeasure
    rw [MeasureTheory.charFun_zero, measureReal_def,
      Measure.map_apply (measurable_losInterference hP.measurable b 0 hG_meas ⊤) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, abs_zero, Real.zero_rpow hα0.ne']
    simp
  · rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β 0 hG_meas hG_bd ω]
    congr 1
    have h_u_eq : ∀ u : ℝ,
        (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((volume.real S / (2 * cAlpha α) * |ω| ^ α * (max u 0) ^ α * |gc| ^ (2 * α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
      intro u
      have h_ang : ∀ r : ℝ, 0 < r →
          (∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          ((volume.real S : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * gc ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        intro r hr
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
          integral_Ioc_eq_integral_Ioo]
        have h_eq : EqOn
            (fun φ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)
            (fun φ : ℝ ↦ if φ ∈ S then
              Complex.exp (Complex.I * (ω : ℂ) *
                ((max u 0 * gc ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1 else 0)
            (Ioo (-Real.pi) Real.pi) := by
          intro φ hφ
          have harg : Complex.arg (circleMap 0 r φ) = φ := by
            simpa [circleMap, Complex.exp_mul_I] using
              Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
          dsimp only [G]
          rw [harg]
          split_ifs <;> simp
        rw [setIntegral_congr_fun measurableSet_Ioo h_eq, ← integral_indicator measurableSet_Ioo]
        have h_ite : (fun φ : ℝ ↦ (Ioo (-Real.pi) Real.pi).indicator (fun φ' ↦
            if φ' ∈ S then Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * gc ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1 else 0) φ) =
            fun φ ↦ (S ∩ Ioo (-Real.pi) Real.pi).indicator (fun _ ↦
              Complex.exp (Complex.I * (ω : ℂ) *
                ((max u 0 * gc ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1) φ := by
          ext φ
          by_cases h1 : φ ∈ Ioo (-Real.pi) Real.pi <;> by_cases h2 : φ ∈ S <;> simp [h1, h2]
        rw [h_ite, integral_indicator (hS.inter measurableSet_Ioo), setIntegral_const,
          Complex.real_smul]
        have hvol : volume.real (S ∩ Ioo (-Real.pi) Real.pi) = volume.real S := by
          refine measureReal_congr ?_
          filter_upwards [Ioo_ae_eq_Ioc (a := -Real.pi) (b := Real.pi)] with φ hφ
          by_cases hφS : φ ∈ S
          · simp [hφS, hφ, hS_sub hφS]
          · simp [hφS]
        rw [hvol]
      have h_rad : EqOn
          (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1))
          (fun r : ℝ ↦ ((volume.real S : ℝ) : ℂ) * ((r : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * gc ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)))
          (Ioi 0) := by
        intro r hr
        dsimp only
        rw [h_ang r hr]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_rad, integral_const_mul]
      by_cases hu : 0 < max u 0
      · by_cases hgc : gc = 0
        · subst hgc
          simp [Real.zero_rpow (by positivity : 2 * α ≠ 0)]
        · rw [integral_Ioi_polar_h0_exp_sub_one hb hω hu hgc]
          push_cast [α]
          ring
      · have hu0 : max u 0 = 0 := le_antisymm (not_lt.mp hu) (le_max_right u 0)
        rw [hu0, Real.zero_rpow hα0.ne']
        simp
    simp_rw [h_u_eq]
    have h_out :
        (∫ u : ℝ, -((volume.real S / (2 * cAlpha α) * |ω| ^ α * (max u 0) ^ α * |gc| ^ (2 * α) :
            ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) ∂μβ) =
        -((volume.real S / (2 * cAlpha α) * |ω| ^ α * |gc| ^ (2 * α) *
            (∫ u : ℝ, (max u 0) ^ α ∂μβ) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
      have h_eq : (fun u : ℝ ↦
          -((volume.real S / (2 * cAlpha α) * |ω| ^ α * (max u 0) ^ α * |gc| ^ (2 * α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) =
          fun u : ℝ ↦ (-((volume.real S / (2 * cAlpha α) * |ω| ^ α * |gc| ^ (2 * α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
            (((max u 0) ^ α : ℝ) : ℂ) := by
        ext u
        push_cast
        ring
      have h_int_c : (∫ u : ℝ, (((max u 0) ^ α : ℝ) : ℂ) ∂μβ) =
          ((∫ u : ℝ, (max u 0) ^ α ∂μβ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_β
      rw [h_eq, integral_const_mul, h_int_c]
      push_cast
      ring
    rw [h_out]
    dsimp only [γk]
    push_cast [α]
    ring

/-- Exact `TauCeti.Probability.stableMeasure` distribution equality (`CF.tex:134`, `h = 0`) for a
single angular sector `S ⊆ Ioc (-π) π` under general fading `μβ`. -/
theorem law_losInterference_sector_h0_eq_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Ioc (-Real.pi) Real.pi) (gc : ℝ) :
    let _ := Classical.propDecidable
    let G : ℂ → ℝ := fun z ↦ if Complex.arg z ∈ S then gc else 0
    let γk : ℝ := (volume.real S / 2) * lam * |gc| ^ (2 * b⁻¹) *
      (∫ u : ℝ, (max u 0) ^ b⁻¹ ∂μβ) / cAlpha b⁻¹
    let sk : ℝ≥0 := ⟨γk ^ b, Real.rpow_nonneg
      (div_nonneg (by positivity) (cAlpha_pos (inv_pos.mpr (zero_lt_one.trans hb))
        (inv_lt_one_of_one_lt₀ hb)).le) _⟩
    P.map (losInterference M_ppp b 0 G ⊤) =
      stableMeasure b⁻¹ 1 sk ((sk : ℝ) * Real.tan (Real.pi * b⁻¹ / 2)) := by
  intro _ G γk sk
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hγ_nn : 0 ≤ γk := by
    have hvol : 0 ≤ volume.real S := measureReal_nonneg
    have hint_nn : 0 ≤ ∫ u : ℝ, (max u 0) ^ b⁻¹ ∂μβ :=
      integral_nonneg fun u ↦ Real.rpow_nonneg (le_max_right u 0) _
    exact div_nonneg (by positivity) (cAlpha_pos hα0 hα1).le
  have hG_meas : Measurable G :=
    Measurable.ite (hS.preimage Complex.measurable_arg) measurable_const measurable_const
  let _ : IsProbabilityMeasure (P.map (losInterference M_ppp b 0 G ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_losInterference hP.measurable b 0 hG_meas ⊤).aemeasurable).mpr
      hP.isProbabilityMeasure
  let _ : IsProbabilityMeasure
      (stableMeasure b⁻¹ 1 sk ((sk : ℝ) * Real.tan (Real.pi * b⁻¹ / 2))) :=
    isProbabilityMeasure_stableMeasure ⟨hα0, by linarith⟩ (by norm_num) _ _
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  have h1 := charFun_losInterference_sector_h0_eq hlam hb hP hint_β hS hS_sub gc ω
  have h2 := charFun_skewed_stable_eq hα0 hα1 hγ_nn (ω := ω)
  have hsk : (⟨γk ^ (b⁻¹)⁻¹, Real.rpow_nonneg hγ_nn _⟩ : ℝ≥0) = sk := by
    ext
    simp [sk, inv_inv]
  rw [hsk] at h2
  exact h1.trans h2.symm

/-- Ground (`h = 0`) continuum UCA characteristic function (`CF.tex:141, 146`, `eq:UCA_h=0`,
`eq:dispersionStable`) for bounded measurable `2π`-periodic `Gc` (such as `ucaGain Nc φ₀`) and
general fading `μβ`. -/
theorem charFun_losInterference_uca_h0_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) (hper : Function.Periodic Gc (2 * Real.pi))
    {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG) (ω : ℝ) :
    let γc := ucaDispersion lam b⁻¹ (∫ u : ℝ, (max u 0) ^ b⁻¹ ∂μβ) (angularMeanPowerGain Gc b⁻¹)
    MeasureTheory.charFun (P.map (losInterference M_ppp b 0 (azimuthArrayGain Gc) ⊤)) ω =
      Complex.exp (-((γc * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ))) := by
  intro γc
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  have hG_meas := measurable_azimuthArrayGain hGc
  have hG_bd := abs_azimuthArrayGain_le hMG
  rcases eq_or_ne ω 0 with rfl | hω
  · let _ := hP.isProbabilityMeasure
    rw [MeasureTheory.charFun_zero, measureReal_def,
      Measure.map_apply (measurable_losInterference hP.measurable b 0 hG_meas ⊤) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, abs_zero, Real.zero_rpow hα0.ne']
    simp
  · rw [charFun_losInterference_top_eq_polar hlam hb hP hint_β 0 hG_meas hG_bd ω]
    congr 1
    have h_u_eq : ∀ u : ℝ,
        (∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
        -((Real.pi / cAlpha α * |ω| ^ α * (max u 0) ^ α * angularMeanPowerGain Gc α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
      intro u
      by_cases hu : 0 < max u 0
      · let F : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * Gc p.2 ^ 2 / (p.1 ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1)
        have hF_meas : Measurable F := by
          refine (Complex.continuous_ofReal.measurable.comp measurable_fst).mul ?_
          have harg : Measurable fun p : ℝ × ℝ ↦
              max u 0 * Gc p.2 ^ 2 / (p.1 ^ 2 + 0 ^ 2) ^ b :=
            (measurable_const.mul ((hGc.comp measurable_snd).pow_const 2)).div
              (((measurable_fst.pow_const 2).add measurable_const).pow_const b)
          exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp harg)).cexp.sub
            measurable_const
        have hF_dom : IntegrableOn (fun r : ℝ ↦
            (r : ℝ) * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2) (Ioi 0) := by
          have h1 : IntegrableOn (fun r : ℝ ↦
              (r : ℝ) * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2) (Ioc 0 1) := by
            have hm_dom : Measurable fun r : ℝ ↦
                r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2 :=
              measurable_id.mul ((measurable_const.div
                (((measurable_id.pow_const 2).add measurable_const).pow_const b)).min
                measurable_const)
            refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
              hm_dom.aestronglyMeasurable.restrict ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (le_min (by positivity) zero_le_two))]
            calc
              r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2
                  ≤ 1 * 2 :=
                mul_le_mul hr.2 (min_le_right _ _) (le_min (by positivity) zero_le_two) zero_le_one
              _ = 2 := one_mul 2
          have h2 : IntegrableOn (fun r : ℝ ↦
              (r : ℝ) * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2) (Ioi 1) := by
            have hm_dom : Measurable fun r : ℝ ↦
                r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2 :=
              measurable_id.mul ((measurable_const.div
                (((measurable_id.pow_const 2).add measurable_const).pow_const b)).min
                measurable_const)
            refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1)
              one_pos).const_mul (|ω| * max u 0 * MG ^ 2)).mono'
              hm_dom.aestronglyMeasurable.restrict ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
            have hr0 : 0 < r := zero_lt_one.trans hr
            rw [Real.norm_of_nonneg (mul_nonneg hr0.le (le_min (by positivity) zero_le_two))]
            have hden : r ^ (2 * b) = (r ^ 2 + 0 ^ 2) ^ b := by
              rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
              simp
            calc
              r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2
                  ≤ r * (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hr0.le
              _ = |ω| * max u 0 * MG ^ 2 * (r ^ (1 : ℝ) * r ^ (-(2 * b))) := by
                rw [← hden, div_eq_mul_inv, Real.rpow_neg hr0.le, Real.rpow_one]; ring
              _ = |ω| * max u 0 * MG ^ 2 * r ^ (1 - 2 * b) := by
                rw [← Real.rpow_add hr0, sub_eq_add_neg]
          rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
          exact h1.union h2
        have hF_bd : ∀ r : ℝ, 0 < r → ∀ φ : ℝ,
            ‖F (r, φ)‖ ≤ r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2 := by
          intro r hr φ
          dsimp only [F]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          refine mul_le_mul_of_nonneg_left ?_ hr.le
          have hz : (-Complex.I * (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ))).re =
              0 := by
            rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          have hmin := Complex.norm_exp_neg_sub_one_le_min hz.symm.le
          have harg : -(-Complex.I *
              (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ))) =
              Complex.I * (ω : ℂ) * ((max u 0 * Gc φ ^ 2 / (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ) := by
            push_cast; ring
          have hθ : ‖-Complex.I *
              (((ω * (max u 0 * Gc φ ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) : ℝ) : ℂ))‖ ≤
              |ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b := by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              ← mul_div_assoc, abs_div, abs_mul, abs_mul, abs_of_pos hu,
              abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), ← mul_assoc]
            have hGsq : |Gc φ ^ 2| ≤ MG ^ 2 := by
              rw [abs_sq, ← sq_abs (Gc φ)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMG φ) 2
            gcongr
          rw [harg] at hmin
          exact hmin.trans (min_le_min hθ le_rfl)
        have hF_prod : Integrable F
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
          let _ : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
            ⟨by simp [Real.volume_Ioc]⟩
          rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
          refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
            refine (integrableOn_const (C := 2 * r) (hs := by simp [Real.volume_Ioc])).mono'
              (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
            filter_upwards with φ
            exact (hF_bd r hr φ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
              |>.trans_eq (mul_comm r 2))
          · refine (hF_dom.const_mul (2 * Real.pi)).mono' ?_ ?_
            · exact (hF_meas.norm.stronglyMeasurable :
                StronglyMeasurable (Function.uncurry fun r φ ↦ ‖F (r, φ)‖)).integral_prod_right
                  |>.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
              have h_le : ∫ φ in Ioc (-Real.pi) Real.pi, ‖F (r, φ)‖ ≤
                  ∫ _ in Ioc (-Real.pi) Real.pi,
                    r * min (|ω| * max u 0 * MG ^ 2 / (r ^ 2 + 0 ^ 2) ^ b) 2 := by
                refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun φ _ ↦ hF_bd r hr φ
                · refine (integrableOn_const (C := 2 * r) (hs := by simp [Real.volume_Ioc])).mono'
                    (hF_meas.norm.comp
                      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
                  filter_upwards with φ
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  exact (hF_bd r hr φ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
                    |>.trans_eq (mul_comm r 2))
                · exact integrableOn_const (hs := by simp [Real.volume_Ioc])
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_neg_eq_add,
                ← two_mul, ENNReal.toReal_ofReal (by positivity)] at h_le
              exact h_le
        have h_inner_eq : EqOn
            (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((max u 0 * azimuthArrayGain Gc (circleMap 0 r φ) ^ 2 /
                  (r ^ 2 + 0 ^ 2) ^ b : ℝ) : ℂ)) - 1))
            (fun r : ℝ ↦ ∫ φ in Ioc (-Real.pi) Real.pi, F (r, φ))
            (Ioi 0) := by
          intro r (hr : 0 < r)
          dsimp only [F]
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
            ← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
          have harg : Complex.arg (circleMap 0 r φ) = φ := by
            simpa [circleMap, Complex.exp_mul_I] using
              Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
          simp [azimuthArrayGain_def, harg]
        have h_phi_eq : ∀ φ : ℝ,
            (∫ r in Ioi (0 : ℝ), F (r, φ)) =
              -((1 / (2 * cAlpha α) * |ω| ^ α * (max u 0) ^ α : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
                ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) := by
          intro φ
          by_cases hgc : Gc φ = 0
          · simp [F, hgc, Real.zero_rpow (by positivity : 2 * α ≠ 0)]
          · rw [integral_Ioi_polar_h0_exp_sub_one hb hω hu hgc]
            push_cast [α]
            ring
        rw [setIntegral_congr_fun measurableSet_Ioi h_inner_eq]
        change ∫ r in Ioi (0 : ℝ), ∫ φ in Ioc (-Real.pi) Real.pi, F (r, φ) = _
        rw [integral_integral_swap (f := fun r φ ↦ F (r, φ)) hF_prod]
        have hG_int_ang : IntegrableOn (fun φ : ℝ ↦ |Gc φ| ^ (2 * α))
            (Ioc (-Real.pi) Real.pi) := by
          refine (integrableOn_const (C := MG ^ (2 * α))
            (hs := by simp [Real.volume_Ioc])).mono' ?_ ?_
          · exact ((continuous_abs.measurable.comp hGc).pow_const
              (2 * α)).aestronglyMeasurable.restrict
          · filter_upwards with φ
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hMG φ) (by positivity)
        have h_int_ang : (∫ φ in Ioc (-Real.pi) Real.pi, ((|Gc φ| ^ (2 * α) : ℝ) : ℂ)) =
            ((∫ φ in Ioc (-Real.pi) Real.pi, |Gc φ| ^ (2 * α) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hG_int_ang
        simp_rw [h_phi_eq, integral_const_mul, h_int_ang,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
          angularMeanPowerGain_eq_neg_pi_pi hper α]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast [α]
        field_simp [hpi]
      · have hu0 : max u 0 = 0 := le_antisymm (not_lt.mp hu) (le_max_right u 0)
        rw [hu0, Real.zero_rpow hα0.ne']
        simp
    simp_rw [h_u_eq]
    have h_out :
        (∫ u : ℝ, -((Real.pi / cAlpha α * |ω| ^ α * (max u 0) ^ α *
            angularMeanPowerGain Gc α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) ∂μβ) =
        -((Real.pi / cAlpha α * |ω| ^ α * angularMeanPowerGain Gc α *
            (∫ u : ℝ, (max u 0) ^ α ∂μβ) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
      have h_eq : (fun u : ℝ ↦
          -((Real.pi / cAlpha α * |ω| ^ α * (max u 0) ^ α *
            angularMeanPowerGain Gc α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) =
          fun u : ℝ ↦ (-((Real.pi / cAlpha α * |ω| ^ α * angularMeanPowerGain Gc α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
            (((max u 0) ^ α : ℝ) : ℂ) := by
        ext u
        push_cast
        ring
      have h_int_c : (∫ u : ℝ, (((max u 0) ^ α : ℝ) : ℂ) ∂μβ) =
          ((∫ u : ℝ, (max u 0) ^ α ∂μβ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_β
      rw [h_eq, integral_const_mul, h_int_c]
      push_cast
      ring
    rw [h_out]
    dsimp only [γc]
    rw [ucaDispersion_def]
    push_cast [α]
    ring

/-- Ground (`h = 0`) exact `TauCeti.Probability.stableMeasure` distribution equality (`CF.tex:141,
146`, `eq:UCA_h=0`, `eq:dispersionStable`) for bounded measurable `2π`-periodic `Gc`. -/
theorem law_losInterference_uca_h0_eq_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) (hper : Function.Periodic Gc (2 * Real.pi))
    {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG) :
    let γc := ucaDispersion lam b⁻¹ (∫ u : ℝ, (max u 0) ^ b⁻¹ ∂μβ) (angularMeanPowerGain Gc b⁻¹)
    let sc : ℝ≥0 := ⟨γc ^ b, Real.rpow_nonneg (ucaDispersion_nonneg hlam
      (inv_pos.mpr (zero_lt_one.trans hb)) (inv_lt_one_of_one_lt₀ hb)
      (integral_nonneg fun u ↦ Real.rpow_nonneg (le_max_right u 0) _)
      (by
        rw [angularMeanPowerGain_def]
        exact div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) : 0 ≤ γc) _⟩
    P.map (losInterference M_ppp b 0 (azimuthArrayGain Gc) ⊤) =
      stableMeasure b⁻¹ 1 sc ((sc : ℝ) * Real.tan (Real.pi * b⁻¹ / 2)) := by
  intro γc sc
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hG_nn : 0 ≤ angularMeanPowerGain Gc b⁻¹ := by
    rw [angularMeanPowerGain_def]
    exact div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  have hγ_nn : 0 ≤ γc := ucaDispersion_nonneg hlam hα0 hα1
    (integral_nonneg fun u ↦ Real.rpow_nonneg (le_max_right u 0) _) hG_nn
  let _ : IsProbabilityMeasure
      (P.map (losInterference M_ppp b 0 (azimuthArrayGain Gc) ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_losInterference hP.measurable b 0
        (measurable_azimuthArrayGain hGc) ⊤).aemeasurable).mpr hP.isProbabilityMeasure
  let _ : IsProbabilityMeasure
      (stableMeasure b⁻¹ 1 sc ((sc : ℝ) * Real.tan (Real.pi * b⁻¹ / 2))) :=
    isProbabilityMeasure_stableMeasure ⟨hα0, by linarith⟩ (by norm_num) _ _
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  have h1 := charFun_losInterference_uca_h0_eq hlam hb hP hint_β hGc hper hMG ω
  have h2 := charFun_skewed_stable_eq hα0 hα1 hγ_nn (ω := ω)
  have hsc : (⟨γc ^ (b⁻¹)⁻¹, Real.rpow_nonneg hγ_nn _⟩ : ℝ≥0) = sc := by
    ext
    simp [sc, inv_inv]
  rw [hsc] at h2
  exact h1.trans h2.symm

/-- Convolution closure of `K` independent skewed `α`-stable sector laws (`eq:UCA_h=0`,
`CF.tex:141`) using `TauCeti.Probability.stableMeasure_conv_stableMeasure_of_eq`. -/
theorem stableMeasure_sector_sum_eq_uca {K : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    let sk : Fin K → ℝ≥0 := fun k ↦ ⟨(γ k) ^ α⁻¹, Real.rpow_nonneg (hγ k) _⟩
    let mk : Fin K → ℝ := fun k ↦ (sk k : ℝ) * Real.tan (Real.pi * α / 2)
    let γtot : ℝ := ∑ k : Fin K, γ k
    let stot : ℝ≥0 := ⟨γtot ^ α⁻¹, Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ hγ k) _⟩
    (List.ofFn fun k : Fin K ↦ stableMeasure α 1 (sk k) (mk k)).foldr (· ∗ ·) (Measure.dirac 0) =
      stableMeasure α 1 stot ((stot : ℝ) * Real.tan (Real.pi * α / 2)) := by
  intro sk mk γtot stot
  have hα_mem : α ∈ Ioc (0 : ℝ) 2 := ⟨hα0, by linarith⟩
  have hβ1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h_s1_zero : ∀ r : ℝ≥0,
      stableS1Location α 1 r ((r : ℝ) * Real.tan (Real.pi * α / 2)) = 0 := fun r ↦ by
    rw [stableS1Location_of_ne_one hα1.ne 1, one_mul, sub_self]
  have h_list : ∀ t : List ℝ≥0,
      let S : ℝ := (t.map fun s : ℝ≥0 ↦ (s : ℝ) ^ α).sum
      let hS_nn : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        exact Real.rpow_nonneg s.coe_nonneg α
      let sTot : ℝ≥0 := ⟨S ^ α⁻¹, Real.rpow_nonneg hS_nn α⁻¹⟩
      (t.map fun s ↦ stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2))).foldr (· ∗ ·)
          (Measure.dirac 0) =
        stableMeasure α 1 sTot ((sTot : ℝ) * Real.tan (Real.pi * α / 2)) := by
    intro t
    induction t with
    | nil =>
      dsimp only
      simp only [List.map_nil, List.sum_nil, Real.zero_rpow (inv_ne_zero hα0.ne'),
        List.foldr_nil]
      change Measure.dirac 0 = stableMeasure α 1 0 (0 * Real.tan (Real.pi * α / 2))
      rw [zero_mul, stableMeasure_zero_scale hα_mem hβ1 0]
    | cons s ts ih =>
      dsimp only at ih ⊢
      rw [List.map_cons, List.foldr_cons, ih]
      set St : ℝ := (ts.map fun x : ℝ≥0 ↦ (x : ℝ) ^ α).sum
      have hSt_nn : 0 ≤ St := List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        exact Real.rpow_nonneg r.coe_nonneg α
      set st : ℝ≥0 := ⟨St ^ α⁻¹, Real.rpow_nonneg hSt_nn α⁻¹⟩
      have hS_nn : 0 ≤ (s : ℝ) ^ α + St := add_nonneg (Real.rpow_nonneg s.coe_nonneg α) hSt_nn
      set sTot : ℝ≥0 := ⟨((s : ℝ) ^ α + St) ^ α⁻¹, Real.rpow_nonneg hS_nn α⁻¹⟩
      have hst_pow : (st : ℝ) ^ α = St := by
        change (St ^ α⁻¹) ^ α = St
        rw [← Real.rpow_mul hSt_nn, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
      have hsTot_pow : (sTot : ℝ) ^ α = (s : ℝ) ^ α + (st : ℝ) ^ α := by
        change (((s : ℝ) ^ α + St) ^ α⁻¹) ^ α = (s : ℝ) ^ α + (st : ℝ) ^ α
        rw [← Real.rpow_mul hS_nn, inv_mul_cancel₀ hα0.ne', Real.rpow_one, hst_pow]
      have h_conv := stableMeasure_conv_stableMeasure_of_eq hα_mem hβ1 hβ1 hβ1 hsTot_pow
        (by rw [one_mul, one_mul, one_mul, hsTot_pow])
        (by rw [h_s1_zero sTot, h_s1_zero s, h_s1_zero st, add_zero])
      simpa only [List.map_cons, List.sum_cons] using h_conv
  have h_res := h_list (List.ofFn sk)
  dsimp only at h_res
  have h_sum_eq : (List.map (fun s : ℝ≥0 ↦ (s : ℝ) ^ α) (List.ofFn sk)).sum = γtot := by
    rw [List.map_ofFn]
    change (List.ofFn fun k : Fin K ↦ (sk k : ℝ) ^ α).sum = γtot
    rw [List.sum_ofFn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((γ k) ^ α⁻¹) ^ α = γ k
    rw [← Real.rpow_mul (hγ k), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have h_lhs : (List.ofFn fun k : Fin K ↦ stableMeasure α 1 (sk k) (mk k)) =
      (List.ofFn sk).map fun s ↦ stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2)) := by
    rw [List.map_ofFn]
    rfl
  rw [h_lhs, h_res]
  have hs_eq : (⟨(List.map (fun s : ℝ≥0 ↦ (s : ℝ) ^ α) (List.ofFn sk)).sum ^ α⁻¹,
      Real.rpow_nonneg (List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        exact Real.rpow_nonneg s.coe_nonneg α) α⁻¹⟩ : ℝ≥0) = stot := by
    ext
    dsimp only [stot]
    rw [h_sum_eq]
  rw [hs_eq]

end Papers.arxiv_2202_10363
