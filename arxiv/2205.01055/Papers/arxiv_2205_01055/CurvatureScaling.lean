module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.CurvatureElliptic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Universal Elliptic Blowup Scaling Constant and Rational Enclosures

Positivity, coarse and sharp rational enclosures ($2 < A < 3$ and $253 / 100 < A < 256 / 100$),
and the zero-curvature scaling law for `vTypeScalingConst`
(`main.tex`, Section 2).

## Main declarations

- `Papers.arxiv_2205_01055.vTypeScalingConst_pos`: strict positivity $A > 0$.
- `Papers.arxiv_2205_01055.vTypeScalingConst_mem_Ioo`: coarse bounds $2 < A < 3$.
- `Papers.arxiv_2205_01055.vTypeScalingConst_mem_Ioo_sharp`: tight enclosure
  $253 / 100 < A < 256 / 100$.
- `Papers.arxiv_2205_01055.vTypeBlowupTime_zero_left_eq_scaling`: scaling law
  `vTypeBlowupTime α 0 g₂ = vTypeScalingConst / (α ^ (1 / 3) * g₂ ^ (1 / 3))`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`, lines 437–444):
`vTypeScalingConst_pos`, `vTypeScalingConst_mem_Ioo`, `vTypeScalingConst_mem_Ioo_sharp`,
`vTypeBlowupTime_zero_left_eq_scaling`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open MeasureTheory Set

/-! ### 1. Positivity, Rational Enclosures, and Scaling Law for `vTypeScalingConst` -/

section ScalingConstant

/-- `vTypeScalingConst` is strictly positive. -/
theorem vTypeScalingConst_pos : 0 < vTypeScalingConst := by
  have heq : vTypeScalingConst = vTypeBlowupTime 1 0 1 := by
    rw [vTypeScalingConst_def, vTypeBlowupTime_eq_expanded]; simp
  rw [heq]; exact vTypeBlowupTime_pos one_pos (Or.inl one_ne_zero)

/-- Quantitative enclosure $2 < A < 3$ for the universal elliptic blowup constant
`vTypeScalingConst` ($A \approx 2.5479$). -/
theorem vTypeScalingConst_mem_Ioo : 2 < vTypeScalingConst ∧ vTypeScalingConst < 3 := by
  let g : ℝ → ℝ := fun u ↦ 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_vTypeBlowupTime (α := 1) (f₂ := 0) (g₂ := 1) one_pos
      (Or.inl one_ne_zero)).congr_fun (fun u _ ↦ by simp [g]) measurableSet_Ioi
  have hsplit : vTypeScalingConst = (∫ u in Ioc (0 : ℝ) 1, g u) + ∫ u in Ioi (1 : ℝ), g u := by
    rw [vTypeScalingConst_def, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  constructor
  · have hleft_antideriv : ∫ u in (0 : ℝ)..1, 1 / Real.sqrt ((4 / 3) * u + 1) =
        (3 / 2) * (Real.sqrt (7 / 3) - 1) := by
      let F₁ : ℝ → ℝ := fun u ↦ (3 / 2) * Real.sqrt ((4 / 3) * u + 1)
      have hF₁_cont : ContinuousOn F₁ (Icc 0 1) := by unfold F₁; fun_prop
      have hF₁_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
          HasDerivAt F₁ (1 / Real.sqrt ((4 / 3) * u + 1)) u := by
        intro u hu
        have hpos : 0 < (4 / 3) * u + 1 := by linarith [hu.1]
        have hd_in : HasDerivAt (fun x : ℝ ↦ (4 / 3) * x + 1) (4 / 3) u := by
          simpa using ((hasDerivAt_id u).const_mul (4 / 3 : ℝ)).add_const 1
        convert (hd_in.sqrt hpos.ne').const_mul (3 / 2 : ℝ) using 1
        field_simp; ring
      rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg zero_le_one
        hF₁_cont hF₁_deriv fun _ _ ↦ by positivity]
      unfold F₁; norm_num; ring
    have hleft_le : (3 / 2) * (Real.sqrt (7 / 3) - 1) ≤ ∫ u in Ioc (0 : ℝ) 1, g u := by
      rw [← hleft_antideriv, intervalIntegral.integral_of_le zero_le_one]
      have hcont_lin : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt ((4 / 3) * u + 1)) (Icc 0 1) :=
        continuousOn_const.div
          (((continuousOn_const.mul continuousOn_id).add continuousOn_const).sqrt)
          fun u hu ↦ (Real.sqrt_pos.2 (by linarith [hu.1])).ne'
      refine setIntegral_mono_on (hcont_lin.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      refine div_le_div_of_nonneg_left zero_le_one
        (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      nlinarith [hu.1, hu.2, sq_nonneg u]
    have hright_le : 2 * Real.sqrt (3 / 5) ≤ ∫ u in Ioi (1 : ℝ), g u := by
      have hval : ∫ u in Ioi (1 : ℝ),
          (Real.sqrt (4 / 3))⁻¹ * (u + 1 / 4) ^ (-((3 : ℝ) / 2)) = 2 * Real.sqrt (3 / 5) := by
        rw [integral_const_mul,
          integral_Ioi_add_rpow_neg_three_halves (by norm_num : (0 : ℝ) < 1 + 1 / 4),
          show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num, Real.rpow_neg (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
          Real.sqrt_div (by norm_num),
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        field_simp
      rw [← hval]
      refine setIntegral_mono_on
        ((integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)).const_mul _)
        (hg_int.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      rw [← inv_sqrt_cube_eq_rpow (c := 4 / 3) (by norm_num) (by linarith : 0 < u + 1 / 4)]
      refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - 1)]))
    have hnum1 : (3 / 2 : ℝ) < Real.sqrt (7 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hnum2 : (3 / 2 : ℝ) < 2 * Real.sqrt (3 / 5) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (3 / 5))]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [hsplit, hleft_le, hright_le]
  · have hleft_ub : ∫ u in Ioc (0 : ℝ) 1, g u ≤ 1 := by
      calc ∫ u in Ioc (0 : ℝ) 1, g u
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self)
              (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
              fun u hu ↦ div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
            simpa using Real.sqrt_le_sqrt (by nlinarith [pow_nonneg hu.1.le 3] :
              (1 : ℝ) ≤ (4 / 3) * u ^ 3 + 1)
        _ = 1 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp
    have hright_ub : ∫ u in Ioi (1 : ℝ), g u ≤ Real.sqrt 3 := by
      have hval : ∫ u in Ioi (1 : ℝ),
          (Real.sqrt (4 / 3))⁻¹ * (u + 0) ^ (-((3 : ℝ) / 2)) = Real.sqrt 3 := by
        rw [integral_const_mul,
          integral_Ioi_add_rpow_neg_three_halves (by norm_num : (0 : ℝ) < 1 + 0),
          add_zero, Real.one_rpow, Real.sqrt_div (by norm_num),
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        field_simp
      rw [← hval]
      refine setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi zero_le_one))
        ((integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)).const_mul _)
        measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      rw [add_zero, ← inv_sqrt_cube_eq_rpow (c := 4 / 3) (by norm_num) (zero_lt_one.trans hu)]
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsqrt3_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hsplit, hleft_ub, hright_ub]

private lemma inv_sqrt_between {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : a ^ 2 * b ≤ 1) (h2 : 1 ≤ c ^ 2 * b) :
    a ≤ 1 / Real.sqrt b ∧ 1 / Real.sqrt b ≤ c := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsq1 : (a * Real.sqrt b) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hb.le]; exact h1
  have hsq2 : 1 ≤ (c * Real.sqrt b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]; exact h2
  have hp1 : a * Real.sqrt b ≤ 1 := by by_contra! h; nlinarith
  have hp2 : 1 ≤ c * Real.sqrt b := by
    have hn : 0 ≤ c * Real.sqrt b := mul_nonneg hc hs.le
    by_contra! h; nlinarith
  exact ⟨(le_div_iff₀ hs).2 hp1, (div_le_iff₀ hs).2 hp2⟩

private lemma integrableOn_Ioi_four_inv_sqrt_cube {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt (c * u ^ 3)) (Ioi 4) := by
  refine IntegrableOn.congr_fun ((integrableOn_add_rpow_Ioi_of_lt (a := -((3 : ℝ) / 2))
    (c := 4) (m := 0) (by norm_num) (by norm_num)).const_mul (Real.sqrt c)⁻¹)
    (fun u (hu : 4 < u) ↦ ?_) measurableSet_Ioi
  rw [add_zero, inv_sqrt_cube_eq_rpow hc.le (by linarith)]

private lemma integral_Ioi_four_inv_sqrt_cube {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (4 : ℝ), 1 / Real.sqrt (c * u ^ 3) = 1 / Real.sqrt c := by
  have hcongr : ∫ u in Ioi (4 : ℝ), 1 / Real.sqrt (c * u ^ 3) =
      (Real.sqrt c)⁻¹ * ∫ u in Ioi (4 : ℝ), (u + 0) ^ (-((3 : ℝ) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 4 < u) ↦ ?_
    rw [add_zero, inv_sqrt_cube_eq_rpow hc.le (by linarith)]
  rw [hcongr, integral_Ioi_add_rpow_neg_three_halves (by norm_num : (0 : ℝ) < 4 + 0), add_zero,
    show (4 : ℝ) = 2 ^ 2 by norm_num,
    show ((2 : ℝ) ^ 2) ^ (-((1 : ℝ) / 2)) = (1 / 2 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
  ring

private lemma integral_inv_sqrt_linear {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (ha : 0 < c * a + d) :
    ∫ u in a..b, 1 / Real.sqrt (c * u + d) =
      (2 / c) * (Real.sqrt (c * b + d) - Real.sqrt (c * a + d)) := by
  let F : ℝ → ℝ := fun u ↦ (2 / c) * Real.sqrt (c * u + d)
  have hpos : ∀ u ∈ Icc a b, 0 < c * u + d := fun u hu ↦ by nlinarith [hu.1]
  have hF_cont : ContinuousOn F (Icc a b) :=
    continuousOn_const.mul
      (((continuousOn_const.mul continuousOn_id).add continuousOn_const).sqrt)
  have hF_deriv : ∀ u ∈ Ioo a b, HasDerivAt F (1 / Real.sqrt (c * u + d)) u := by
    intro u hu
    have hd_in : HasDerivAt (fun x : ℝ ↦ c * x + d) c u := by
      simpa using ((hasDerivAt_id u).const_mul c).add_const d
    convert (hd_in.sqrt (hpos u ⟨hu.1.le, hu.2.le⟩).ne').const_mul (2 / c) using 1
    field_simp
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab hF_cont hF_deriv
    fun _ _ ↦ by positivity]
  dsimp [F]; ring

private lemma integral_g_secant_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (2 / ((4 / 3 : ℝ) * (a ^ 2 + a * b + b ^ 2))) *
      (Real.sqrt ((4 / 3) * b ^ 3 + 1) - Real.sqrt ((4 / 3) * a ^ 3 + 1)) ≤
      ∫ u in a..b, 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1) := by
  let s : ℝ := (4 / 3 : ℝ) * (a ^ 2 + a * b + b ^ 2)
  let d : ℝ := (4 / 3) * a ^ 3 + 1 - s * a
  have hs_pos : 0 < s := by dsimp [s]; nlinarith [sq_nonneg a, mul_nonneg ha (ha.trans hab.le)]
  have ha_pos : 0 < s * a + d := by dsimp [d]; nlinarith [pow_nonneg ha 3]
  have hL_cont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (s * u + d)) (Icc a b) :=
    continuousOn_const.div
      (((continuousOn_const.mul continuousOn_id).add continuousOn_const).sqrt)
      fun u hu ↦ (Real.sqrt_pos.2 (by nlinarith [hu.1])).ne'
  have hg_cont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)) (Icc a b) :=
    continuousOn_const.div
      (((continuousOn_const.mul (continuousOn_id.pow 3)).add continuousOn_const).sqrt)
      fun u hu ↦ (Real.sqrt_pos.2 (by have : 0 ≤ u := ha.trans hu.1; positivity)).ne'
  have hmono : ∫ u in a..b, 1 / Real.sqrt (s * u + d) ≤
      ∫ u in a..b, 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1) := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hL_cont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable)
      ((hg_cont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable) fun u hu ↦ ?_
    have hu0 : 0 ≤ u := ha.trans hu.1
    have hle : (4 / 3 : ℝ) * u ^ 3 + 1 ≤ s * u + d := by
      have hid : (4 / 3 : ℝ) * u ^ 3 + 1 - (s * u + d) =
          (4 / 3) * (u - a) * (u - b) * (u + a + b) := by dsimp [s, d]; ring
      nlinarith [hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.1) (by linarith : 0 ≤ u + a + b)]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt hle)
  have heval := integral_inv_sqrt_linear hab.le hs_pos ha_pos
  have hsa : s * a + d = (4 / 3) * a ^ 3 + 1 := by dsimp [d]; ring
  have hsb : s * b + d = (4 / 3) * b ^ 3 + 1 := by dsimp [s, d]; ring
  rw [heval, hsa, hsb] at hmono
  exact hmono

private lemma integral_g_tangent_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hpos : 0 < (4 / 3 : ℝ) * ((a + b) / 2) ^ 3 + 1 +
      4 * ((a + b) / 2) ^ 2 * (a - (a + b) / 2)) :
    ∫ u in a..b, 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1) ≤
      (2 / (4 * ((a + b) / 2) ^ 2)) *
        (Real.sqrt (4 * ((a + b) / 2) ^ 2 * b +
          ((4 / 3) * ((a + b) / 2) ^ 3 + 1 - 4 * ((a + b) / 2) ^ 2 * ((a + b) / 2))) -
          Real.sqrt (4 * ((a + b) / 2) ^ 2 * a +
            ((4 / 3) * ((a + b) / 2) ^ 3 + 1 - 4 * ((a + b) / 2) ^ 2 * ((a + b) / 2)))) := by
  let m : ℝ := (a + b) / 2
  let c : ℝ := 4 * m ^ 2
  let d : ℝ := (4 / 3) * m ^ 3 + 1 - c * m
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have ha_pos : 0 < c * a + d := by dsimp [c, d, m]; linarith
  have hL_cont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (c * u + d)) (Icc a b) :=
    continuousOn_const.div
      (((continuousOn_const.mul continuousOn_id).add continuousOn_const).sqrt)
      fun u hu ↦ (Real.sqrt_pos.2 (by nlinarith [hu.1])).ne'
  have hg_cont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)) (Icc a b) :=
    continuousOn_const.div
      (((continuousOn_const.mul (continuousOn_id.pow 3)).add continuousOn_const).sqrt)
      fun u hu ↦ (Real.sqrt_pos.2 (by have : 0 ≤ u := ha.trans hu.1; positivity)).ne'
  have hmono : ∫ u in a..b, 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1) ≤
      ∫ u in a..b, 1 / Real.sqrt (c * u + d) := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hg_cont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable)
      ((hL_cont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable) fun u hu ↦ ?_
    have hle : c * u + d ≤ (4 / 3 : ℝ) * u ^ 3 + 1 := by
      have hid : (4 / 3 : ℝ) * u ^ 3 + 1 - (c * u + d) =
          (4 / 3) * (u - m) ^ 2 * (u + 2 * m) := by dsimp [c, d]; ring
      have hu0 : 0 ≤ u := ha.trans hu.1
      nlinarith [sq_nonneg (u - m)]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (by nlinarith [hu.1]))
      (Real.sqrt_le_sqrt hle)
  exact hmono.trans_eq (integral_inv_sqrt_linear hab.le hc_pos ha_pos)

private def qLo : ℕ → ℕ
  | 0 => 10000 | 1 => 10103 | 2 => 10801 | 3 => 12500 | 4 => 15275 | 5 => 18984 | 6 => 23452
  | 7 => 28540 | 8 => 34156 | 9 => 40233 | 10 => 46726 | 11 => 53599 | 12 => 60827
  | 13 => 68389 | 14 => 76267 | 15 => 84446 | 16 => 92915 | _ => 0

private def qHi : ℕ → ℕ
  | 0 => 10000 | 1 => 10104 | 2 => 10802 | 3 => 12501 | 4 => 15276 | 5 => 18985 | 6 => 23453
  | 7 => 28541 | 8 => 34157 | 9 => 40234 | 10 => 46727 | 11 => 53600 | 12 => 60828
  | 13 => 68390 | 14 => 76268 | 15 => 84447 | 16 => 92916 | _ => 0

private def vaLo : ℕ → ℕ
  | 1 => 10000 | 2 => 10631 | 3 => 12289 | 4 => 15051 | 5 => 18763 | 6 => 23240 | 7 => 28339
  | 8 => 33965 | 9 => 40052 | 10 => 46553 | 11 => 53434 | 12 => 60669 | 13 => 68236
  | 14 => 76120 | 15 => 84304 | _ => 0

private def vbHi : ℕ → ℕ
  | 1 => 10681 | 2 => 12333 | 3 => 15087 | 4 => 18792 | 5 => 23263 | 6 => 28358 | 7 => 33981
  | 8 => 40066 | 9 => 46565 | 10 => 53444 | 11 => 60678 | 12 => 68245 | 13 => 76127
  | 14 => 84311 | 15 => 92784 | _ => 0

private lemma q_rat_bounds :
    ∀ k : Fin 17,
      qLo k.1 ^ 2 * 48 ≤ (k.1 ^ 3 + 48) * 10000 ^ 2 ∧
        (k.1 ^ 3 + 48) * 10000 ^ 2 ≤ qHi k.1 ^ 2 * 48 := by
  decide

private lemma v_rat_bounds :
    ∀ k : Fin 15,
      let t := 2 * (k.1 + 1) + 1
      3 * t ^ 2 < t ^ 3 + 384 ∧
        vaLo (k.1 + 1) ^ 2 * 384 + 3 * t ^ 2 * 10000 ^ 2 ≤ (t ^ 3 + 384) * 10000 ^ 2 ∧
        (t ^ 3 + 384 + 3 * t ^ 2) * 10000 ^ 2 ≤ vbHi (k.1 + 1) ^ 2 * 384 := by
  decide

private lemma sec_sum_gt :
    (167 : ℚ) / 100 < ∑ k ∈ Finset.range 16,
      ((24 : ℚ) * ((qLo (k + 1) : ℚ) - qHi k) / (10000 * (3 * (k : ℚ) ^ 2 + 3 * k + 1))) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, qLo, qHi]
  norm_num

private lemma tan_sum_lt :
    (1 : ℚ) / 4 + ∑ k ∈ Finset.range 15,
      ((32 : ℚ) * ((vbHi (k + 1) : ℚ) - vaLo (k + 1)) /
        (10000 * (2 * ((k : ℚ) + 1) + 1) ^ 2)) < (169 : ℚ) / 100 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, vaLo, vbHi]
  norm_num

/-- Tight rational enclosure $253 / 100 < A < 256 / 100$ for the universal elliptic blowup
constant `vTypeScalingConst` ($A \approx 2.5479$). -/
theorem vTypeScalingConst_mem_Ioo_sharp :
    253 / 100 < vTypeScalingConst ∧ vTypeScalingConst < 256 / 100 := by
  let g : ℝ → ℝ := fun u ↦ 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_vTypeBlowupTime (α := 1) (f₂ := 0) (g₂ := 1) one_pos
      (Or.inl one_ne_zero)).congr_fun (fun u _ ↦ by simp [g]) measurableSet_Ioi
  have hsplit : vTypeScalingConst = (∫ u in Ioc (0 : ℝ) 4, g u) + ∫ u in Ioi (4 : ℝ), g u := by
    rw [vTypeScalingConst_def, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    continuousOn_const.div
      (((continuous_const.mul (continuous_id.pow 3)).add continuous_const).sqrt.continuousOn)
      fun u (hu : 0 ≤ u) ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) / 4
  have hx_nonneg : ∀ k : ℕ, 0 ≤ x k := fun k ↦ by dsimp [x]; positivity
  have hx_lt : ∀ k : ℕ, x k < x (k + 1) := fun k ↦ by dsimp [x]; push_cast; linarith
  have hg_ii : ∀ k : ℕ, IntervalIntegrable g volume (x k) (x (k + 1)) := fun k ↦
    (hg_cont.mono fun u hu ↦ by
      rw [uIcc_of_le (hx_lt k).le] at hu
      exact (hx_nonneg k).trans hu.1).intervalIntegrable
  have hsum_int : ∫ u in Ioc (0 : ℝ) 4, g u =
      ∑ k ∈ Finset.range 16, ∫ u in (x k)..(x (k + 1)), g u := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := x)
      (n := 16) fun k _ ↦ hg_ii k
    rw [show x 0 = 0 by simp [x], show x 16 = 4 by norm_num [x]] at h
    exact h.symm
  have hleft_lo : (167 : ℝ) / 100 < ∫ u in Ioc (0 : ℝ) 4, g u := by
    rw [hsum_int]
    have hsub : ∀ k ∈ Finset.range 16,
        (24 : ℝ) * ((qLo (k + 1) : ℝ) - qHi k) / (10000 * (3 * (k : ℝ) ^ 2 + 3 * k + 1)) ≤
          ∫ u in (x k)..(x (k + 1)), g u := by
      intro k hk
      have hk_lt : k < 16 := Finset.mem_range.1 hk
      have hsec := integral_g_secant_ge (hx_nonneg k) (hx_lt k)
      have hs_eq : (4 / 3 : ℝ) * ((x k) ^ 2 + x k * x (k + 1) + (x (k + 1)) ^ 2) =
          (3 * (k : ℝ) ^ 2 + 3 * k + 1) / 12 := by
        dsimp [x]; push_cast; ring
      have hqb_lo : (qLo (k + 1) : ℝ) / 10000 ≤
          Real.sqrt ((4 / 3) * (x (k + 1)) ^ 3 + 1) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hnat : ((qLo (k + 1) : ℝ) ^ 2) * 48 ≤
            (((k + 1 : ℕ) : ℝ) ^ 3 + 48) * 10000 ^ 2 := by
          exact_mod_cast (q_rat_bounds ⟨k + 1, by omega⟩).1
        have hq : (4 / 3 : ℝ) * (x (k + 1)) ^ 3 + 1 = (((k + 1 : ℕ) : ℝ) ^ 3 + 48) / 48 := by
          dsimp [x]; ring
        rw [hq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hqa_hi : Real.sqrt ((4 / 3) * (x k) ^ 3 + 1) ≤ (qHi k : ℝ) / 10000 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hnat : ((k : ℝ) ^ 3 + 48) * 10000 ^ 2 ≤ ((qHi k : ℝ) ^ 2) * 48 := by
          exact_mod_cast (q_rat_bounds ⟨k, by omega⟩).2
        have hq : (4 / 3 : ℝ) * (x k) ^ 3 + 1 = ((k : ℝ) ^ 3 + 48) / 48 := by
          dsimp [x]; ring
        rw [hq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hden : (3 * (k : ℝ) ^ 2 + 3 * k + 1 : ℝ) ≠ 0 := by positivity
      calc (24 : ℝ) * ((qLo (k + 1) : ℝ) - qHi k) / (10000 * (3 * (k : ℝ) ^ 2 + 3 * k + 1))
          = (2 / ((3 * (k : ℝ) ^ 2 + 3 * k + 1) / 12)) *
              ((qLo (k + 1) : ℝ) / 10000 - (qHi k : ℝ) / 10000) := by field_simp; ring
        _ ≤ (2 / ((3 * (k : ℝ) ^ 2 + 3 * k + 1) / 12)) *
              (Real.sqrt ((4 / 3) * (x (k + 1)) ^ 3 + 1) -
                Real.sqrt ((4 / 3) * (x k) ^ 3 + 1)) := by
            exact mul_le_mul_of_nonneg_left (sub_le_sub hqb_lo hqa_hi) (by positivity)
        _ ≤ ∫ u in (x k)..(x (k + 1)), g u := by rwa [hs_eq] at hsec
    have hq_lt : ((167 : ℚ) / 100 : ℝ) <
        ((∑ k ∈ Finset.range 16,
          ((24 : ℚ) * ((qLo (k + 1) : ℚ) - qHi k) /
            (10000 * (3 * (k : ℚ) ^ 2 + 3 * k + 1))) : ℚ) : ℝ) := by
      exact_mod_cast sec_sum_gt
    push_cast at hq_lt
    exact hq_lt.trans_le (Finset.sum_le_sum hsub)
  have hleft_hi : ∫ u in Ioc (0 : ℝ) 4, g u < (169 : ℝ) / 100 := by
    rw [hsum_int, Finset.sum_range_eq_add_Ico _ (by norm_num : 1 ≤ 16)]
    have h0_ub : ∫ u in (x 0)..(x 1), g u ≤ 1 / 4 := by
      calc ∫ u in (x 0)..(x 1), g u
          ≤ ∫ _ in (x 0)..(x 1), (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (hx_lt 0).le (hg_ii 0)
              intervalIntegrable_const fun u hu ↦ div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
            simpa using Real.sqrt_le_sqrt (by
              have : 0 ≤ u := (hx_nonneg 0).trans hu.1
              nlinarith [pow_nonneg this 3] : (1 : ℝ) ≤ (4 / 3) * u ^ 3 + 1)
        _ = 1 / 4 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            dsimp [x]; norm_num
    have hIco : ∑ k ∈ Finset.Ico 1 16, ∫ u in (x k)..(x (k + 1)), g u =
        ∑ k ∈ Finset.range 15, ∫ u in (x (k + 1))..(x (k + 2)), g u := by
      rw [← Finset.sum_Ico_add' _ 0 15 1, Nat.Ico_zero_eq_range]
    have hsub : ∀ k ∈ Finset.range 15,
        ∫ u in (x (k + 1))..(x (k + 2)), g u ≤
          (32 : ℝ) * ((vbHi (k + 1) : ℝ) - vaLo (k + 1)) /
            (10000 * (2 * ((k : ℝ) + 1) + 1) ^ 2) := by
      intro k hk
      have hk_lt : k < 15 := Finset.mem_range.1 hk
      obtain ⟨ht_gt, hva_nat, hvb_nat⟩ := v_rat_bounds ⟨k, hk_lt⟩
      have ht_gt' : 3 * (2 * (k + 1) + 1) ^ 2 < (2 * (k + 1) + 1) ^ 3 + 384 := ht_gt
      have hva_nat' : vaLo (k + 1) ^ 2 * 384 + 3 * (2 * (k + 1) + 1) ^ 2 * 10000 ^ 2 ≤
          ((2 * (k + 1) + 1) ^ 3 + 384) * 10000 ^ 2 := hva_nat
      have hvb_nat' : ((2 * (k + 1) + 1) ^ 3 + 384 + 3 * (2 * (k + 1) + 1) ^ 2) * 10000 ^ 2 ≤
          vbHi (k + 1) ^ 2 * 384 := hvb_nat
      let t : ℝ := 2 * ((k : ℝ) + 1) + 1
      have hm_eq : (x (k + 1) + x (k + 2)) / 2 = t / 8 := by
        dsimp [x, t]; push_cast; ring
      have hpos : 0 < (4 / 3 : ℝ) * ((x (k + 1) + x (k + 2)) / 2) ^ 3 + 1 +
          4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 *
            (x (k + 1) - (x (k + 1) + x (k + 2)) / 2) := by
        rw [hm_eq, show x (k + 1) - t / 8 = -(1 / 8 : ℝ) by dsimp [x, t]; push_cast; ring]
        have hgt : 3 * t ^ 2 < t ^ 3 + 384 := by dsimp [t]; exact_mod_cast ht_gt'
        have heq : (4 / 3 : ℝ) * (t / 8) ^ 3 + 1 + 4 * (t / 8) ^ 2 * -(1 / 8) =
            (t ^ 3 + 384 - 3 * t ^ 2) / 384 := by ring
        rw [heq]; linarith
      have htan := integral_g_tangent_le (hx_nonneg (k + 1)) (hx_lt (k + 1)) hpos
      rw [show k + 1 + 1 = k + 2 from rfl] at htan
      have hc_eq : 4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 = t ^ 2 / 16 := by
        rw [hm_eq]; ring
      have hva_eq : 4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 * x (k + 1) +
          ((4 / 3 : ℝ) * ((x (k + 1) + x (k + 2)) / 2) ^ 3 + 1 -
            4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 * ((x (k + 1) + x (k + 2)) / 2)) =
          (t ^ 3 + 384 - 3 * t ^ 2) / 384 := by
        dsimp [x, t]; push_cast; ring
      have hvb_eq : 4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 * x (k + 2) +
          ((4 / 3 : ℝ) * ((x (k + 1) + x (k + 2)) / 2) ^ 3 + 1 -
            4 * ((x (k + 1) + x (k + 2)) / 2) ^ 2 * ((x (k + 1) + x (k + 2)) / 2)) =
          (t ^ 3 + 384 + 3 * t ^ 2) / 384 := by
        dsimp [x, t]; push_cast; ring
      have hva_lo : (vaLo (k + 1) : ℝ) / 10000 ≤
          Real.sqrt ((t ^ 3 + 384 - 3 * t ^ 2) / 384) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hr : ((vaLo (k + 1) : ℝ) ^ 2) * 384 + 3 * t ^ 2 * 10000 ^ 2 ≤
            (t ^ 3 + 384) * 10000 ^ 2 := by dsimp [t]; exact_mod_cast hva_nat'
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hvb_hi : Real.sqrt ((t ^ 3 + 384 + 3 * t ^ 2) / 384) ≤
          (vbHi (k + 1) : ℝ) / 10000 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hr : (t ^ 3 + 384 + 3 * t ^ 2) * 10000 ^ 2 ≤ ((vbHi (k + 1) : ℝ) ^ 2) * 384 := by
          dsimp [t]; exact_mod_cast hvb_nat'
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have ht_ne : t ≠ 0 := by dsimp [t]; positivity
      calc ∫ u in (x (k + 1))..(x (k + 2)), g u
          ≤ (2 / (t ^ 2 / 16)) *
              (Real.sqrt ((t ^ 3 + 384 + 3 * t ^ 2) / 384) -
                Real.sqrt ((t ^ 3 + 384 - 3 * t ^ 2) / 384)) := by
            rw [hva_eq, hvb_eq, hc_eq] at htan; exact htan
        _ ≤ (2 / (t ^ 2 / 16)) * ((vbHi (k + 1) : ℝ) / 10000 - (vaLo (k + 1) : ℝ) / 10000) := by
            exact mul_le_mul_of_nonneg_left (sub_le_sub hvb_hi hva_lo) (by positivity)
        _ = (32 : ℝ) * ((vbHi (k + 1) : ℝ) - vaLo (k + 1)) /
              (10000 * (2 * ((k : ℝ) + 1) + 1) ^ 2) := by
            dsimp [t]; field_simp; ring
    have hq_lt : (((1 : ℚ) / 4 + ∑ k ∈ Finset.range 15,
          ((32 : ℚ) * ((vbHi (k + 1) : ℚ) - vaLo (k + 1)) /
            (10000 * (2 * ((k : ℚ) + 1) + 1) ^ 2)) : ℚ) : ℝ) <
        ((169 : ℚ) / 100 : ℝ) := by
      exact_mod_cast tan_sum_lt
    push_cast at hq_lt
    rw [hIco]
    exact (add_le_add h0_ub (Finset.sum_le_sum hsub)).trans_lt hq_lt
  have hright_lo : (8609 : ℝ) / 10000 ≤ ∫ u in Ioi (4 : ℝ), g u := by
    have hint : ∫ u in Ioi (4 : ℝ), 1 / Real.sqrt ((259 / 192) * u ^ 3) ≤
        ∫ u in Ioi (4 : ℝ), g u := by
      refine setIntegral_mono_on (integrableOn_Ioi_four_inv_sqrt_cube (by norm_num))
        (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi
        fun u (hu : 4 < u) ↦ div_le_div_of_nonneg_left zero_le_one
          (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt
            (by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hu.le 3]))
    rw [integral_Ioi_four_inv_sqrt_cube (by norm_num)] at hint
    have hnum : (8609 : ℝ) / 10000 ≤ 1 / Real.sqrt (259 / 192) :=
      (inv_sqrt_between (by norm_num : (0 : ℝ) < 259 / 192) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num) (by norm_num)).1
    exact hnum.trans hint
  have hright_hi : ∫ u in Ioi (4 : ℝ), g u ≤ (867 : ℝ) / 1000 := by
    have hint : ∫ u in Ioi (4 : ℝ), g u ≤
        ∫ u in Ioi (4 : ℝ), 1 / Real.sqrt ((4 / 3) * u ^ 3) := by
      refine setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi (by norm_num)))
        (integrableOn_Ioi_four_inv_sqrt_cube (by norm_num)) measurableSet_Ioi
        fun u (hu : 4 < u) ↦ div_le_div_of_nonneg_left zero_le_one
          (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by linarith))
    rw [integral_Ioi_four_inv_sqrt_cube (by norm_num)] at hint
    have hnum : 1 / Real.sqrt (4 / 3) ≤ (867 : ℝ) / 1000 :=
      (inv_sqrt_between (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)
        (by norm_num : (0 : ℝ) ^ 2 * (4 / 3) ≤ 1) (by norm_num)).2
    exact hint.trans hnum
  exact ⟨by linarith, by linarith⟩

/-- **Scaling law at zero initial curvature.** For $\alpha > 0$ and $g_2 > 0$,
`vTypeBlowupTime α 0 g₂ = vTypeScalingConst / (α ^ (1 / 3) * g₂ ^ (1 / 3))`. -/
theorem vTypeBlowupTime_zero_left_eq_scaling {α g₂ : ℝ} (hα : 0 < α) (hg₂ : 0 < g₂) :
    vTypeBlowupTime α 0 g₂ =
      vTypeScalingConst / (α ^ ((1 : ℝ) / 3) * g₂ ^ ((1 : ℝ) / 3)) := by
  let k : ℝ := α ^ ((1 : ℝ) / 3) / g₂ ^ ((2 : ℝ) / 3)
  have hk_pos : 0 < k := by unfold k; positivity
  have hk_cube : k ^ 3 = α / g₂ ^ 2 := by
    unfold k
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hg₂.le]
    norm_num
  have hpoint : ∀ b : ℝ, 1 / Real.sqrt ((4 / 3) * α * (b ^ 3 - 0 ^ 3) + g₂ ^ 2) =
      g₂⁻¹ * (1 / Real.sqrt ((4 / 3) * (k * b) ^ 3 + 1)) := by
    intro b
    have hrad : (4 / 3) * α * (b ^ 3 - 0 ^ 3) + g₂ ^ 2 =
        g₂ ^ 2 * ((4 / 3) * (k * b) ^ 3 + 1) := by
      rw [mul_pow, hk_cube]; have := hg₂.ne'; field_simp; ring
    rw [hrad, Real.sqrt_mul (sq_nonneg g₂), Real.sqrt_sq hg₂.le]; field_simp
  rw [vTypeBlowupTime_eq_expanded, vTypeScalingConst_def]
  simp_rw [hpoint]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun u ↦ 1 / Real.sqrt ((4 / 3) * u ^ 3 + 1)) 0 hk_pos,
    mul_zero, smul_eq_mul, ← mul_assoc]
  have hfactor : g₂⁻¹ * k⁻¹ = 1 / (α ^ ((1 : ℝ) / 3) * g₂ ^ ((1 : ℝ) / 3)) := by
    unfold k
    have hg_rpow : g₂ ^ ((2 : ℝ) / 3) * g₂ ^ ((1 : ℝ) / 3) = g₂ := by
      rw [← Real.rpow_add hg₂]; norm_num
    have hα_ne : α ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have hg1_ne : g₂ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hg₂ _).ne'
    have hg2_ne : g₂ ≠ 0 := hg₂.ne'
    field_simp; linarith [hg_rpow]
  rw [hfactor, one_div_mul_eq_div]

end ScalingConstant

end Papers.arxiv_2205_01055
