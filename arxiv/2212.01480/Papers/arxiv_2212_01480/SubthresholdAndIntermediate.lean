module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.Asymptotics
public import Papers.arxiv_2212_01480.MomentActivation

/-!
# Intermediate and Subthreshold Regimes of the Moment Neural Activation

Rational domain compression and exponential primitive scaling in the intermediate input current
regime (`fast_maf.tex` Section 3.4), and super-exponential ISI divergence with vanishing of
$(\mu, \sigma, \chi)$ and all six first-order partial derivatives as $\bar{\mu} \to -\infty$
(`fast_maf.tex` Section 3.3 and `derivatives.tex` line 76).

## Main declarations

- `Papers.«arxiv-2212.01480».rationalTransform`, `rationalTransform_def`, `rationalTransform_zero`,
  `strictMonoOn_rationalTransform`, `bijOn_rationalTransform`, `scaledDawsonIntH`,
  `scaledDawsonIntH_def`, `scaledDawsonIntH_pos`, `tendsto_scaledDawsonIntH_atTop`.
- `Papers.«arxiv-2212.01480».upperBound_sub_lowerBound`, `tendsto_upperBound_atTop_of_mean_atBot`,
  `tendsto_lowerBound_atTop_of_mean_atBot`, `tendsto_meanISI_atTop_of_mean_atBot`,
  `tendsto_varISI_atTop_of_mean_atBot`, `tendsto_firingRate_subthreshold`,
  `tendsto_firingStd_subthreshold`, `tendsto_linearResponse_subthreshold`, and the six
  `tendsto_deriv_*_subthreshold` theorems.

## Source correspondence

- `algorithms/fast_maf.tex` (`arXiv:2212.01480v1`), Sections 3.3–3.4.
- `algorithms/derivatives.tex` (`arXiv:2212.01480v1`), line 76.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

/-! ### 1. Intermediate input current regime (`fast_maf.tex` Section 3.4) -/

/-- Rational domain transformation `x' = 4 / (4 - x)` mapping `(-∞, 0]` to `(0, 1]`. -/
@[expose] def rationalTransform (x : ℝ) : ℝ := 4 / (4 - x)

/-- Unfolding lemma for `rationalTransform`. -/
theorem rationalTransform_def (x : ℝ) : rationalTransform x = 4 / (4 - x) := rfl

/-- Value at the origin: `rationalTransform 0 = 1`. -/
@[simp] theorem rationalTransform_zero : rationalTransform 0 = 1 := by
  rw [rationalTransform_def]; norm_num

/-- `rationalTransform` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_rationalTransform : StrictMonoOn rationalTransform (Set.Iic 0) := by
  intro x _ y (hy : y ≤ 0) hxy; rw [rationalTransform_def, rationalTransform_def]
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by linarith) (by linarith)

/-- `rationalTransform` is a bijection from `(-∞, 0]` onto `(0, 1]`. -/
theorem bijOn_rationalTransform : Set.BijOn rationalTransform (Set.Iic 0) (Set.Ioc 0 1) := by
  refine ⟨fun x (hx : x ≤ 0) ↦ ?_, strictMonoOn_rationalTransform.injOn, fun y hy ↦ ?_⟩
  · rw [rationalTransform_def]
    exact ⟨div_pos (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · refine ⟨4 - 4 / y, ?_, ?_⟩
    · change 4 - 4 / y ≤ 0
      have : 4 ≤ 4 / y := (le_div_iff₀ hy.1).mpr (by linarith [hy.2]); linarith
    · rw [rationalTransform_def]; field_simp [hy.1.ne']; ring

/-- Scaled primitive `H̃(x) = H(x) * exp (-2 * x ^ 2)` for Chebyshev approximation on `(0, c]`. -/
@[expose] def scaledDawsonIntH (x : ℝ) : ℝ := dawsonIntH x * Real.exp (-2 * x ^ 2)

/-- Unfolding lemma for `scaledDawsonIntH`. -/
theorem scaledDawsonIntH_def (x : ℝ) :
    scaledDawsonIntH x = dawsonIntH x * Real.exp (-2 * x ^ 2) := rfl

/-- `scaledDawsonIntH` is strictly positive everywhere on `ℝ`. -/
theorem scaledDawsonIntH_pos (x : ℝ) : 0 < scaledDawsonIntH x := by
  rw [scaledDawsonIntH_def]; exact mul_pos (dawsonIntH_pos x) (Real.exp_pos _)

private theorem erfi_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.erfi x ≤ 2 / Real.sqrt Real.pi * (Real.exp 1 + Real.exp (x ^ 2) / x) := by
  have hcont_exp : Continuous fun t : ℝ ↦ Real.exp (t ^ 2) := by fun_prop
  have hint0 : ∫ t in (0 : ℝ)..1, Real.exp (t ^ 2) ≤ Real.exp 1 := by
    rw [← show ∫ _ in (0 : ℝ)..1, Real.exp 1 = Real.exp 1 by simp]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont_exp.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun t ht ↦
        Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have hF_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2) / (2 * s))
      (Real.exp (t ^ 2) - Real.exp (t ^ 2) / (2 * t ^ 2)) t := by
    intro t ht; rw [Set.uIcc_of_le hx] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) (2 * t * Real.exp (t ^ 2)) t :=
      ((hasDerivAt_pow 2 t).exp).congr_deriv (by simp; ring)
    refine (hexp_d.div ((hasDerivAt_id t).const_mul (2 : ℝ))
      (mul_ne_zero two_ne_zero ht0)).congr_deriv ?_
    simp only [id_eq]; field_simp [ht0]
  have hcont1 := hcont_exp.intervalIntegrable (μ := volume) 1 x
  have hcont2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t ^ 2)) volume 1 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact hcont_exp.continuousWithinAt.div (by fun_prop) (by positivity)
  have hint_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont1.sub hcont2)
  rw [intervalIntegral.integral_sub hcont1 hcont2] at hint_sub
  have htail_le : ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2) ≤
      (1 / 2) * ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx hcont2 (hcont1.const_mul (1 / 2)) fun t ht ↦ ?_
    have : 2 ≤ 2 * t ^ 2 := by nlinarith [ht.1]
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos this).trans_eq (by ring)
  have hint1 : ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) ≤ Real.exp (x ^ 2) / x := by
    have hF1 : 0 < Real.exp (1 ^ 2) / (2 * (1 : ℝ)) := by positivity
    linarith [show Real.exp (x ^ 2) / (2 * x) * 2 = Real.exp (x ^ 2) / x by ring]
  rw [Real.erfi_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_exp.intervalIntegrable 0 1) hcont1]
  exact mul_le_mul_of_nonneg_left (add_le_add hint0 hint1) (by positivity)

/-- `scaledDawsonIntH x = H(x) * exp (-2 * x ^ 2) → 0` as `x → +∞`. -/
theorem tendsto_scaledDawsonIntH_atTop : Tendsto scaledDawsonIntH atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp 1 * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).const_mul (Real.exp 1)
  have hbase : Tendsto (fun x : ℝ ↦
      ((2 / Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-x ^ 2) + 1 / x)) ^ 2) atTop (𝓝 0) := by
    simpa using ((hexp_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).const_mul
      (2 / Real.sqrt Real.pi)).pow 2
  have hsq_lim : Tendsto (fun x : ℝ ↦ (Real.erfi x) ^ 2 * Real.exp (-2 * x ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbase; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hexp_cancel : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.erfi x * Real.exp (-x ^ 2) ≤
        (2 / Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-x ^ 2) + 1 / x) :=
      (mul_le_mul_of_nonneg_right (erfi_le_of_one_le hx) (Real.exp_pos _).le).trans_eq <| by
        rw [show 2 / Real.sqrt Real.pi * (Real.exp 1 + Real.exp (x ^ 2) / x) * Real.exp (-x ^ 2) =
          2 / Real.sqrt Real.pi * (Real.exp 1 * Real.exp (-x ^ 2) +
            (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) / x) by ring, hexp_cancel]
    have hexp2 : Real.exp (-2 * x ^ 2) = (Real.exp (-x ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [show (Real.erfi x) ^ 2 * Real.exp (-2 * x ^ 2) = (Real.erfi x * Real.exp (-x ^ 2)) ^ 2 by
      rw [hexp2]; ring]
    exact pow_le_pow_left₀ (mul_nonneg (Real.erfi_nonneg (by linarith)) (Real.exp_pos _).le) h2 2
  have herfi_sq : Tendsto (fun x : ℝ ↦ Real.pi ^ 2 / 8 *
      ((Real.erfi x) ^ 2 * Real.exp (-2 * x ^ 2))) atTop (𝓝 0) := by
    simpa using hsq_lim.const_mul (Real.pi ^ 2 / 8)
  have hev : ∀ᶠ x : ℝ in atTop, (dawsonIntH x / (Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2)) *
      (Real.pi ^ 2 / 8 * ((Real.erfi x) ^ 2 * Real.exp (-2 * x ^ 2))) = scaledDawsonIntH x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [scaledDawsonIntH_def]; field_simp [(Real.erfi_pos hx).ne']
  simpa using (tendsto_dawsonIntH_div_sq_erfi_atTop.mul herfi_sq).congr' hev

/-! ### 2. Quadratic-exponential decay and Dawson-like bounds -/

private abbrev ub (p : LIFNeuron) (s m : ℝ) : ℝ := upperBound p m s
private abbrev lb (p : LIFNeuron) (s m : ℝ) : ℝ := lowerBound p m s
private abbrev qexp (k : ℕ) (c b : ℝ) : ℝ := b ^ k * Real.exp (-b ^ 2 / 2 + c * b)
private theorem exp_add3 (x y z : ℝ) :
    Real.exp x * Real.exp y * Real.exp z = Real.exp (x + y + z) := by
  rw [← Real.exp_add, ← Real.exp_add]
private theorem tendsto_pow_mul_exp_quad_atTop (k : ℕ) (c : ℝ) :
    Tendsto (fun b : ℝ ↦ qexp k c b) atTop (𝓝 0) := by
  have hev : ∀ᶠ b : ℝ in atTop, ‖qexp k c b‖ ≤ Real.exp (-b) := by
    filter_upwards [eventually_ge_atTop (max (4 * |c|) (4 * ((k : ℝ) + 1)))] with b hb
    have hb_c : 4 * |c| ≤ b := le_trans (le_max_left _ _) hb
    have hb_k : 4 * ((k : ℝ) + 1) ≤ b := le_trans (le_max_right _ _) hb
    have h0 : (0 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by positivity
    have hb_nn : 0 ≤ b := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb_nn k) (Real.exp_pos _).le)]
    have hpow : b ^ k ≤ (Real.exp b) ^ k :=
      pow_le_pow_left₀ hb_nn (by linarith [Real.add_one_le_exp b]) k
    have hcb : c * b ≤ b ^ 2 / 4 := ((mul_le_mul_of_nonneg_right (le_abs_self c) hb_nn).trans
      (mul_le_mul_of_nonneg_right (by linarith : |c| ≤ b / 4) hb_nn)).trans_eq (by ring)
    have hkb : ((k : ℝ) + 1) * b ≤ b ^ 2 / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ b / 4) hb_nn).trans_eq (by ring)
    have hexp : Real.exp (-b ^ 2 / 2 + c * b) ≤ (Real.exp (-b)) ^ (k + 1) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith
    have hexp1 : (Real.exp b) ^ k * (Real.exp (-b)) ^ (k + 1) = Real.exp (-b) := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_pow, one_mul]
    exact (mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le k)).trans_eq
      hexp1
  exact squeeze_zero_norm' hev (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
private theorem dawsonG_ge_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt Real.pi / 2 * Real.exp (u ^ 2) ≤ dawsonG u := by
  have hneg := dawsonG_le_sqrt_pi_div_two (neg_nonpos.mpr hu)
  have hmul : Real.sqrt Real.pi / 2 ≤ Real.sqrt Real.pi / 2 * Real.exp (u ^ 2) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg u))
  linarith [dawsonG_add_neg u]
private theorem dawsonG_le_of_nonneg (u : ℝ) :
    dawsonG u ≤ Real.sqrt Real.pi * Real.exp (u ^ 2) := by
  linarith [dawsonG_pos_eq u, dawsonG_pos (-u)]
private theorem dawsonG_sub_ge_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.sqrt Real.pi * Real.exp (a ^ 2) ≤ dawsonG b - dawsonG a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope dawsonG (fun t ↦ 2 * t * dawsonG t + 1) hlt
      continuous_dawsonG.continuousOn (fun t _ ↦ hasDerivAt_dawsonG t)
    have hdiff : dawsonG b - dawsonG a = (2 * c * dawsonG c + 1) * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hc1 : 1 ≤ c := by linarith [hc.1]
    have hg_le : Real.sqrt Real.pi / 2 * Real.exp (a ^ 2) ≤ dawsonG c :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hc.1]))
        (by positivity)).trans (dawsonG_ge_of_nonneg (by linarith))
    have hmul : Real.sqrt Real.pi * Real.exp (a ^ 2) ≤ 2 * c * dawsonG c :=
      (mul_le_mul (by linarith : 2 * (1 : ℝ) ≤ 2 * c) hg_le (by positivity)
        (by positivity)).trans_eq' (by ring)
    rw [hdiff, show (b - a) * Real.sqrt Real.pi * Real.exp (a ^ 2) =
      (Real.sqrt Real.pi * Real.exp (a ^ 2)) * (b - a) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
private theorem dawsonH_le_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    dawsonH u ≤ 2 * Real.pi * u * Real.exp (2 * u ^ 2) := by
  have hG_pos : dawsonIntG u ≤ u * Real.sqrt Real.pi * Real.exp (u ^ 2) := by
    rw [dawsonIntG_def, ← show ∫ _ in (0 : ℝ)..u, Real.sqrt Real.pi * Real.exp (u ^ 2) =
      u * Real.sqrt Real.pi * Real.exp (u ^ 2) by simp; ring]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_dawsonG.intervalIntegrable 0 u) (continuous_const.intervalIntegrable 0 u)
      fun t ht ↦ (dawsonG_le_of_nonneg t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) (by positivity))
  have hG_neg : dawsonIntG (-u) ≤ 0 := by
    rw [← dawsonIntG_zero]; exact strictMono_dawsonIntG.monotone (by linarith)
  have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hpi_ge : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hexp_ge : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg u)
  have hprod : 1 ≤ u * Real.sqrt Real.pi * Real.exp (u ^ 2) :=
    (by norm_num : (1 : ℝ) = 1 * 1 * 1).trans_le (by gcongr)
  have hbr : 1 / 2 * Real.log 2 + dawsonIntG u + dawsonIntG (-u) ≤
      2 * u * Real.sqrt Real.pi * Real.exp (u ^ 2) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hbr
    (by positivity : 0 ≤ Real.sqrt Real.pi * Real.exp (u ^ 2))
  have hH_ub : dawsonH u ≤ Real.sqrt Real.pi * Real.exp (u ^ 2) *
      (2 * u * Real.sqrt Real.pi * Real.exp (u ^ 2)) := by
    linarith [dawsonH_pos_eq u, dawsonH_pos (-u)]
  refine hH_ub.trans_eq ?_
  rw [show Real.sqrt Real.pi * Real.exp (u ^ 2) * (2 * u * Real.sqrt Real.pi * Real.exp (u ^ 2)) =
    2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * u * (Real.exp (u ^ 2) * Real.exp (u ^ 2)) by ring,
    Real.mul_self_sqrt Real.pi_pos.le, ← Real.exp_add]; congr 2; ring
private theorem dawsonH_ge_of_five_le {u : ℝ} (hu : 5 ≤ u) :
    Real.pi / 16 * Real.exp (2 * u ^ 2 - u) ≤ dawsonH u := by
  have hG_pos : Real.sqrt Real.pi / 4 * Real.exp (u ^ 2 - u) ≤ dawsonIntG u := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_dawsonG.intervalIntegrable (μ := volume) 0 (u - 1 / 2))
      (continuous_dawsonG.intervalIntegrable (μ := volume) (u - 1 / 2) u)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(u - 1 / 2), dawsonG t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ (dawsonG_pos t).le
    have htail : Real.sqrt Real.pi / 4 * Real.exp (u ^ 2 - u) ≤
        ∫ t in (u - 1 / 2)..u, dawsonG t := by
      rw [← show ∫ _ in (u - 1 / 2)..u, Real.sqrt Real.pi / 2 * Real.exp (u ^ 2 - u) =
        Real.sqrt Real.pi / 4 * Real.exp (u ^ 2 - u) by simp [sub_sub_cancel]; ring]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (continuous_dawsonG.intervalIntegrable _ _)
        fun t ht ↦ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
          (by positivity)).trans (dawsonG_ge_of_nonneg (by linarith [ht.1]))
    rw [dawsonIntG_def, ← hsplit]; linarith
  have hG_neg : -(Real.sqrt Real.pi / 2 * u) ≤ dawsonIntG (-u) := by
    rw [dawsonIntG_def, intervalIntegral.integral_symm (-u) 0]
    have hint_le : ∫ t in (-u)..0, dawsonG t ≤ Real.sqrt Real.pi / 2 * u := by
      rw [← show ∫ _ in (-u)..0, Real.sqrt Real.pi / 2 = Real.sqrt Real.pi / 2 * u by simp; ring]
      exact intervalIntegral.integral_mono_on (by linarith)
        (continuous_dawsonG.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun t ht ↦ dawsonG_le_sqrt_pi_div_two ht.2
    linarith
  have hquad_u : 4 * u ≤ Real.exp (u ^ 2 - u) := by
    linarith [Real.add_one_le_exp (u ^ 2 - u), show 4 * u ≤ u ^ 2 - u + 1 by nlinarith]
  have hbracket : Real.sqrt Real.pi / 8 * Real.exp (u ^ 2 - u) ≤
      1 / 2 * Real.log 2 + dawsonIntG u + dawsonIntG (-u) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg Real.pi; nlinarith
  have hH_neg : dawsonH (-u) ≤ 1 := by
    have hle := dawsonH_le_of_neg (by linarith : -u < 0); rw [neg_neg] at hle
    exact hle.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hprod_eq : Real.sqrt Real.pi * Real.exp (u ^ 2) *
      (Real.sqrt Real.pi / 8 * Real.exp (u ^ 2 - u)) = Real.pi / 8 * Real.exp (2 * u ^ 2 - u) := by
    rw [show Real.sqrt Real.pi * Real.exp (u ^ 2) * (Real.sqrt Real.pi / 8 * Real.exp (u ^ 2 - u)) =
        (Real.sqrt Real.pi * Real.sqrt Real.pi) / 8 * (Real.exp (u ^ 2) * Real.exp (u ^ 2 - u))
        by ring, Real.mul_self_sqrt Real.pi_pos.le, ← Real.exp_add]; congr 2; ring
  have hlead : Real.pi / 8 * Real.exp (2 * u ^ 2 - u) ≤ Real.sqrt Real.pi * Real.exp (u ^ 2) *
      (1 / 2 * Real.log 2 + dawsonIntG u + dawsonIntG (-u)) := by rw [← hprod_eq]; gcongr
  have hsmall : 1 ≤ Real.pi / 16 * Real.exp (2 * u ^ 2 - u) := by
    have : (1 / 8 : ℝ) ≤ Real.pi / 16 := by linarith [Real.two_le_pi]
    have : (8 : ℝ) ≤ Real.exp (2 * u ^ 2 - u) := by
      linarith [Real.add_one_le_exp (2 * u ^ 2 - u), show (8 : ℝ) ≤ 2 * u ^ 2 - u + 1 by nlinarith]
    nlinarith
  linarith [dawsonH_pos_eq u]
private theorem integral_sub_ge {F f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hF : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f) (hbound : ∀ u ∈ Set.Icc a b, c ≤ f u) :
    (b - a) * c ≤ F b - F a := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hf.intervalIntegrable a b),
    ← show ∫ _ in a..b, c = (b - a) * c by simp]
  exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
    (hf.intervalIntegrable a b) hbound
private theorem dawsonIntG_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (Real.sqrt Real.pi / 2 * Real.exp (a ^ 2)) ≤ dawsonIntG b - dawsonIntG a :=
  integral_sub_ge hab hasDerivAt_dawsonIntG continuous_dawsonG fun u hu ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ha, hu.1]))
      (by positivity)).trans (dawsonG_ge_of_nonneg (le_trans ha hu.1))
private theorem dawsonIntH_sub_ge {a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) :
    (b - a) * (Real.pi / 16 * Real.exp (2 * a ^ 2 - a)) ≤ dawsonIntH b - dawsonIntH a :=
  integral_sub_ge hab hasDerivAt_dawsonIntH continuous_dawsonH fun u hu ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ha, hu.1]))
      (by positivity)).trans (dawsonH_ge_of_five_le (le_trans ha hu.1))
private theorem dawsonIntH_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    dawsonIntH b - dawsonIntH a ≤ (b - a) * (2 * Real.pi * b * Real.exp (2 * b ^ 2)) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_dawsonIntH t) (continuous_dawsonH.intervalIntegrable a b),
    ← show ∫ _ in a..b, 2 * Real.pi * b * Real.exp (2 * b ^ 2) =
      (b - a) * (2 * Real.pi * b * Real.exp (2 * b ^ 2)) by simp; ring]
  refine intervalIntegral.integral_mono_on hab (continuous_dawsonH.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) fun u hu ↦
    (dawsonH_le_of_one_le (le_trans ha hu.1)).trans ?_
  have hb0 : 0 ≤ b := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu.2 (by positivity))
    (Real.exp_le_exp.mpr (by nlinarith [ha, hu.1, hu.2])) (Real.exp_pos _).le (by positivity)
private theorem abs_sub_mul_self_le {f : ℝ → ℝ} {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x ≤ b, 0 ≤ x → f x ≤ B) : |f b * b - f a * a| ≤ 2 * B * b := by
  have hb : 0 ≤ b := le_trans ha hab
  have h1 : f b * b ≤ B * b := mul_le_mul_of_nonneg_right (hfB b le_rfl hb) hb
  have h2 : f a * a ≤ B * b := mul_le_mul (hfB a hab ha) hab ha (le_trans (hf0 a) (hfB a hab ha))
  have hnn1 : 0 ≤ f b * b := mul_nonneg (hf0 b) hb; have hnn2 : 0 ≤ f a * a := mul_nonneg (hf0 a) ha
  rw [abs_le]; constructor <;> linarith

/-! ### 3. Subthreshold input current regime (`fast_maf.tex` Section 3.3 & `derivatives.tex`) -/

/-- Constant bound gap `I_ub(m, s) - I_lb(m, s) = (V_th - V_res) * √L / s`. -/
theorem upperBound_sub_lowerBound {p : LIFNeuron} (hp : p.Admissible) (m s : ℝ) :
    upperBound p m s - lowerBound p m s = (p.Vth - p.Vres) * Real.sqrt p.L / s := by
  rw [upperBound_def, lowerBound_def]
  have hsqrt : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  rw [show (p.Vth * p.L - m) / (Real.sqrt p.L * s) - (p.Vres * p.L - m) / (Real.sqrt p.L * s) =
    ((p.Vth - p.Vres) * (Real.sqrt p.L * Real.sqrt p.L)) / (Real.sqrt p.L * s) by
      rw [Real.mul_self_sqrt hp.1.le]; ring,
    show ((p.Vth - p.Vres) * (Real.sqrt p.L * Real.sqrt p.L)) / (Real.sqrt p.L * s) =
      ((p.Vth - p.Vres) * Real.sqrt p.L / s) * (Real.sqrt p.L / Real.sqrt p.L) by ring,
    div_self hsqrt, mul_one]

private theorem tendsto_affine_div_atBot {c d : ℝ} (hd : 0 < d) :
    Tendsto (fun m : ℝ ↦ (c - m) / d) atBot atTop := by
  rw [show (fun m : ℝ ↦ (c - m) / d) = fun m ↦ ((-m) + c) / d by ext m; ring]
  exact (tendsto_atTop_add_const_right atBot c tendsto_neg_atBot_atTop).atTop_div_const hd

/-- As `m → -∞` at fixed `s > 0`, the upper integration bound `upperBound p m s → +∞`. -/
theorem tendsto_upperBound_atTop_of_mean_atBot {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ upperBound p m s) atBot atTop := by
  simpa [upperBound_def] using tendsto_affine_div_atBot (mul_pos (Real.sqrt_pos.mpr hp.1) hs)

/-- As `m → -∞` at fixed `s > 0`, the lower integration bound `lowerBound p m s → +∞`. -/
theorem tendsto_lowerBound_atTop_of_mean_atBot {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ lowerBound p m s) atBot atTop := by
  simpa [lowerBound_def] using tendsto_affine_div_atBot (mul_pos (Real.sqrt_pos.mpr hp.1) hs)

private theorem tendsto_isi_atTop {p : LIFNeuron} (hp : p.Admissible) {s : ℝ} (hs : 0 < s)
    (F P : ℝ → ℝ) (K c₀ a₀ : ℝ) (hK : 0 < K) (hc₀ : 0 < c₀) (hP : Tendsto P atTop atTop)
    (hsub : ∀ a b : ℝ, a₀ ≤ a → a ≤ b → (b - a) * (c₀ * Real.exp (P a)) ≤ F b - F a) :
    Tendsto (fun m ↦ K * (F (ub p s m) - F (lb p s m))) atBot atTop := by
  set δ : ℝ := (p.Vth - p.Vres) * Real.sqrt p.L / s
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hp.1)) hs
  have hexp : Tendsto (fun m ↦ K * (δ * (c₀ * Real.exp (P (lb p s m))))) atBot atTop :=
    (Tendsto.const_mul_atTop (mul_pos hK (mul_pos hδ hc₀)) (Real.tendsto_exp_atTop.comp
      (hP.comp (tendsto_lowerBound_atTop_of_mean_atBot hp hs)))).congr fun m ↦ by
        dsimp [Function.comp_def]; ring
  refine tendsto_atTop_mono' atBot ?_ hexp
  filter_upwards [(tendsto_lowerBound_atTop_of_mean_atBot hp hs).eventually
    (eventually_ge_atTop a₀)] with m ha
  rw [show δ = ub p s m - lb p s m from (upperBound_sub_lowerBound hp m s).symm]
  exact mul_le_mul_of_nonneg_left (hsub _ _ ha (lowerBound_lt_upperBound hp m hs).le) hK.le

/-- As `m → -∞` at fixed `s > 0`, the mean inter-spike interval `meanISI p m s → +∞`. -/
theorem tendsto_meanISI_atTop_of_mean_atBot {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ meanISI p m s) atBot atTop := by
  simpa [meanISI_def] using tendsto_isi_atTop hp hs dawsonIntG (fun a ↦ a ^ 2)
    (2 / p.L) (Real.sqrt Real.pi / 2) 0 (div_pos two_pos hp.1) (by positivity)
    (tendsto_pow_atTop two_ne_zero) (fun _ _ ha hab ↦ dawsonIntG_sub_ge ha hab)

/-- As `m → -∞` at fixed `s > 0`, the inter-spike interval variance `varISI p m s → +∞`. -/
theorem tendsto_varISI_atTop_of_mean_atBot {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ varISI p m s) atBot atTop := by
  have hquad : Tendsto (fun a : ℝ ↦ 2 * a ^ 2 - a) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop two_ne_zero)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha; nlinarith
  simpa [varISI_def] using tendsto_isi_atTop hp hs dawsonIntH (fun a ↦ 2 * a ^ 2 - a)
    (8 / p.L ^ 2) (Real.pi / 16) 5 (div_pos (by norm_num) (pow_pos hp.1 2)) (by positivity)
    hquad (fun _ _ ha hab ↦ dawsonIntH_sub_ge ha hab)

/-- Subthreshold vanishing of the mean firing rate: `lim_{m → -∞} μ(m, s) = 0`. -/
theorem tendsto_firingRate_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ firingRate p m s) atBot (𝓝 0) := by
  simpa [firingRate_def] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_left atBot p.Tref (tendsto_meanISI_atTop_of_mean_atBot hp hs))

private theorem linearResponse_sq_eq {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    (linearResponse p m s) ^ 2 = (1 / (2 * p.L)) * firingRate p m s *
      (1 / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m))) *
      (dawsonG (ub p s m) - dawsonG (lb p s m)) ^ 2 := by
  rw [linearResponse_eq_closedForm hp m hs, mul_pow, div_pow, firingStd_sq hp m hs,
    firingVar_def, varISI_def]
  have hdH0 : dawsonIntH (ub p s m) - dawsonIntH (lb p s m) ≠ 0 :=
    (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
  rw [show s ^ 2 / ((firingRate p m s) ^ 3 *
        ((8 / p.L ^ 2) * (dawsonIntH (ub p s m) - dawsonIntH (lb p s m)))) *
      ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
        (dawsonG (ub p s m) - dawsonG (lb p s m))) ^ 2 =
    (s ^ 2 * (4 / (p.L ^ 2 * Real.sqrt p.L ^ 2)) * (firingRate p m s) ^ 4 / s ^ 2 *
      (dawsonG (ub p s m) - dawsonG (lb p s m)) ^ 2) /
    ((firingRate p m s) ^ 3 * (8 / p.L ^ 2) *
      (dawsonIntH (ub p s m) - dawsonIntH (lb p s m))) by ring, Real.sq_sqrt hp.1.le]
  field_simp [hp.1.ne', hs.ne', (firingRate_pos hp m hs).ne', hdH0]; ring
private theorem sub_ge_of_shift {F : ℝ → ℝ} {a b η c₀ Q P : ℝ} (hmono : StrictMono F)
    (habη : a ≤ b - η) (hη : 0 ≤ η) (hQP : Q ≤ P) (hc₀ : 0 ≤ c₀)
    (hsub : (b - (b - η)) * (c₀ * Real.exp P) ≤ F b - F (b - η)) :
    η * c₀ * Real.exp Q ≤ F b - F a := by
  have h1 := hmono.monotone habη
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hQP) hc₀)
    (by linarith : 0 ≤ b - (b - η))
  linarith [show (b - (b - η)) * (c₀ * Real.exp Q) = η * c₀ * Real.exp Q by ring]
private theorem exists_subthreshold_bounds {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) :
    ∃ (Cμ Cσ CH Cχ c : ℝ), 0 < Cμ ∧ 0 < Cσ ∧ 0 < CH ∧ 0 < Cχ ∧ 0 < c ∧
      ∀ᶠ m : ℝ in atBot, 1 ≤ lb p s m ∧ 1 ≤ ub p s m ∧
        firingRate p m s ≤ Cμ * Real.exp (-(ub p s m) ^ 2 + c * ub p s m) ∧
        firingStd p m s ≤ Cσ * qexp 1 c (ub p s m) ∧
        1 / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m)) ≤
          CH * Real.exp (-2 * (ub p s m) ^ 2 + c * ub p s m) ∧
        linearResponse p m s ≤ Cχ * qexp 0 c (ub p s m) := by
  let δ : ℝ := (p.Vth - p.Vres) * Real.sqrt p.L / s
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hp.1)) hs
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ) zero_lt_one
  have hη_half : η ≤ δ / 2 := min_le_left _ _; have hη_one : η ≤ 1 := min_le_right _ _
  let c₀ : ℝ := 4 * η + 1; let c : ℝ := 3 * c₀
  let Cμ : ℝ := 1 / ((2 / p.L) * (η * (Real.sqrt Real.pi / 2)))
  let Cσ_sq : ℝ := Cμ ^ 3 * ((8 / p.L ^ 2) * (δ * (2 * Real.pi)))
  let CH : ℝ := 1 / (η * (Real.pi / 16))
  let Cχ_sq : ℝ := (1 / (2 * p.L)) * Cμ * CH * Real.pi
  have hL := hp.1; have hpi := Real.pi_pos; have hsqrt_pi := Real.sqrt_pos.mpr hpi
  have hCμ : 0 < Cμ := by dsimp [Cμ]; positivity
  have hCσ_sq : 0 < Cσ_sq := by dsimp [Cσ_sq]; positivity
  have hCH : 0 < CH := by dsimp [CH]; positivity
  have hCχ_sq : 0 < Cχ_sq := by dsimp [Cχ_sq]; positivity
  refine ⟨Cμ, Real.sqrt Cσ_sq, CH, Real.sqrt Cχ_sq, c,
    hCμ, Real.sqrt_pos.mpr hCσ_sq, hCH, Real.sqrt_pos.mpr hCχ_sq, by dsimp [c, c₀]; positivity, ?_⟩
  filter_upwards [(tendsto_lowerBound_atTop_of_mean_atBot hp hs).eventually
    (eventually_ge_atTop (5 : ℝ))] with m ha5
  set a : ℝ := lb p s m; set b : ℝ := ub p s m
  have hba : b - a = δ := upperBound_sub_lowerBound hp m s
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have habη : a ≤ b - η := by linarith
  have hdG_ge : η * (Real.sqrt Real.pi / 2) * Real.exp (b ^ 2 - 2 * η * b) ≤
      dawsonIntG b - dawsonIntG a := sub_ge_of_shift strictMono_dawsonIntG habη hη_pos.le
    (by linarith [sq_nonneg η, show (b - η) ^ 2 = b ^ 2 - 2 * η * b + η ^ 2 by ring])
    (by positivity) (dawsonIntG_sub_ge (by linarith : 0 ≤ b - η) (sub_le_self b hη_pos.le))
  have hrate_le_c₀ : firingRate p m s ≤ Cμ * Real.exp (-b ^ 2 + c₀ * b) := by
    have hmisi_pos : 0 < (2 / p.L) * (η * (Real.sqrt Real.pi / 2)) * Real.exp (b ^ 2 - 2 * η * b) :=
      by positivity
    have hmisi : (2 / p.L) * (η * (Real.sqrt Real.pi / 2)) * Real.exp (b ^ 2 - 2 * η * b) ≤
        meanISI p m s := by
      rw [meanISI_def]
      exact (mul_le_mul_of_nonneg_left hdG_ge (div_nonneg zero_le_two hL.le)).trans_eq' (by ring)
    rw [firingRate_def]
    refine (div_le_div_of_nonneg_left zero_le_one hmisi_pos (by linarith [hp.2.2])).trans ?_
    rw [show 1 / ((2 / p.L) * (η * (Real.sqrt Real.pi / 2)) * Real.exp (b ^ 2 - 2 * η * b)) =
      Cμ * Real.exp (-(b ^ 2 - 2 * η * b)) by dsimp [Cμ]; rw [Real.exp_neg]; ring]
    gcongr; dsimp [c₀]; nlinarith
  have hrate_le : firingRate p m s ≤ Cμ * Real.exp (-b ^ 2 + c * b) :=
    hrate_le_c₀.trans (by gcongr; dsimp [c]; nlinarith)
  have hdH_ge : η * (Real.pi / 16) * Real.exp (2 * b ^ 2 - c₀ * b) ≤
      dawsonIntH b - dawsonIntH a := sub_ge_of_shift strictMono_dawsonIntH habη hη_pos.le
    (by dsimp [c₀]; linarith [sq_nonneg η,
      show 2 * (b - η) ^ 2 - (b - η) = 2 * b ^ 2 - (4 * η + 1) * b + (2 * η ^ 2 + η) by ring])
    (by positivity) (dawsonIntH_sub_ge (by linarith : 5 ≤ b - η) (sub_le_self b hη_pos.le))
  have hinvH_le : 1 / (dawsonIntH b - dawsonIntH a) ≤ CH * Real.exp (-2 * b ^ 2 + c * b) := by
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hdH_ge).trans ?_
    rw [show 1 / (η * (Real.pi / 16) * Real.exp (2 * b ^ 2 - c₀ * b)) =
      CH * Real.exp (-2 * b ^ 2 + c₀ * b) by
      dsimp [CH]; rw [show -2 * b ^ 2 + c₀ * b = -(2 * b ^ 2 - c₀ * b) by ring, Real.exp_neg]; ring]
    gcongr; dsimp [c]; nlinarith
  have hstd_le : firingStd p m s ≤ Real.sqrt Cσ_sq * qexp 1 c b := by
    have hvisi : varISI p m s ≤ (8 / p.L ^ 2) * (δ * (2 * Real.pi)) * b * Real.exp (2 * b ^ 2) := by
      rw [varISI_def]; exact (mul_le_mul_of_nonneg_left (dawsonIntH_sub_le ha1 (by linarith))
        (by positivity)).trans_eq (by rw [hba]; ring)
    have hrate3 : (firingRate p m s) ^ 3 ≤ Cμ ^ 3 * Real.exp (-3 * b ^ 2 + c * b) :=
      (pow_le_pow_left₀ (firingRate_pos hp m hs).le hrate_le_c₀ 3).trans_eq <| by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 2; dsimp [c]; ring
    rw [firingStd_def, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rw [firingVar_def]
    calc (firingRate p m s) ^ 3 * varISI p m s ≤ (Cμ ^ 3 * Real.exp (-3 * b ^ 2 + c * b)) *
            ((8 / p.L ^ 2) * (δ * (2 * Real.pi)) * b * Real.exp (2 * b ^ 2)) :=
          mul_le_mul hrate3 hvisi (varISI_pos hp m hs).le (by positivity)
      _ = Cσ_sq * b * Real.exp (-b ^ 2 + c * b) := by
          dsimp [Cσ_sq]; rw [show Real.exp (-b ^ 2 + c * b) =
            Real.exp (-3 * b ^ 2 + c * b) * Real.exp (2 * b ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ Cσ_sq * b ^ 2 * Real.exp (-b ^ 2 + 2 * c * b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hCσ_sq.le)
            (Real.exp_le_exp.mpr (by dsimp [c, c₀]; nlinarith)) (Real.exp_pos _).le (by positivity)
      _ = (Real.sqrt Cσ_sq * qexp 1 c b) ^ 2 := by
          dsimp [qexp]; rw [mul_pow, mul_pow, pow_one, Real.sq_sqrt hCσ_sq.le, ← Real.exp_nat_mul]
          push_cast; rw [show (2 : ℝ) * (-b ^ 2 / 2 + c * b) = -b ^ 2 + 2 * c * b by ring]; ring
  have hdH_pos : 0 < dawsonIntH b - dawsonIntH a :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hchi_le : linearResponse p m s ≤ Real.sqrt Cχ_sq * qexp 0 c b := by
    have hdG_sq : (dawsonG b - dawsonG a) ^ 2 ≤ Real.pi * Real.exp (2 * b ^ 2) := by
      have h0 : 0 ≤ dawsonG b - dawsonG a :=
        sub_nonneg.mpr (strictMono_dawsonG.monotone (by linarith))
      have hle : dawsonG b - dawsonG a ≤ Real.sqrt Real.pi * Real.exp (b ^ 2) := by
        linarith [dawsonG_le_of_nonneg b, dawsonG_pos a]
      refine (pow_le_pow_left₀ h0 hle 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hpi.le, ← Real.exp_nat_mul]; push_cast; ring
    have hsq_le : (linearResponse p m s) ^ 2 ≤ (Real.sqrt Cχ_sq * qexp 0 c b) ^ 2 := by
      rw [linearResponse_sq_eq hp m hs]
      have h123 := mul_le_mul (mul_le_mul_of_nonneg_left hrate_le
        (by positivity : 0 ≤ 1 / (2 * p.L))) hinvH_le (by positivity) (by positivity)
      calc (1 / (2 * p.L)) * firingRate p m s *
            (1 / (dawsonIntH b - dawsonIntH a)) * (dawsonG b - dawsonG a) ^ 2
          ≤ (1 / (2 * p.L)) * (Cμ * Real.exp (-b ^ 2 + c * b)) *
              (CH * Real.exp (-2 * b ^ 2 + c * b)) * (Real.pi * Real.exp (2 * b ^ 2)) :=
            mul_le_mul h123 hdG_sq (sq_nonneg _) (by positivity)
        _ = Cχ_sq * Real.exp (-b ^ 2 + 2 * c * b) := by
            dsimp [Cχ_sq]; rw [show Real.exp (-b ^ 2 + 2 * c * b) = Real.exp (-b ^ 2 + c * b) *
              Real.exp (-2 * b ^ 2 + c * b) * Real.exp (2 * b ^ 2) by
              rw [exp_add3]; congr 1; ring]; ring
        _ = (Real.sqrt Cχ_sq * qexp 0 c b) ^ 2 := by
            dsimp [qexp]; rw [mul_pow, mul_pow, pow_zero, one_pow, one_mul, Real.sq_sqrt hCχ_sq.le,
              ← Real.exp_nat_mul]; push_cast; congr 2; ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  exact ⟨ha1, hb1, hrate_le, hstd_le, hinvH_le, hchi_le⟩
private theorem tendsto_subthreshold_of_bound {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (k : ℕ) (C c : ℝ)
    (hev : ∀ᶠ m : ℝ in atBot, ‖f m‖ ≤ C * qexp k c (ub p s m)) : Tendsto f atBot (𝓝 0) :=
  squeeze_zero_norm' hev <| by simpa using ((tendsto_pow_mul_exp_quad_atTop k c).comp
    (tendsto_upperBound_atTop_of_mean_atBot hp hs)).const_mul C
private theorem bound_rate_sq_mul {b c μ Cμ X CX : ℝ} {k : ℕ}
    (hb : 1 ≤ b) (hCX : 0 ≤ CX) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Cμ * Real.exp (-b ^ 2 + c * b))
    (hX0 : 0 ≤ X) (hX : X ≤ CX * b ^ k * Real.exp (b ^ 2)) :
    μ ^ 2 * X ≤ (Cμ ^ 2 * CX) * qexp k (2 * c) b := by
  calc μ ^ 2 * X ≤ (Cμ * Real.exp (-b ^ 2 + c * b)) ^ 2 * (CX * b ^ k * Real.exp (b ^ 2)) :=
        mul_le_mul (pow_le_pow_left₀ hμ0 hμ 2) hX hX0 (by positivity)
    _ = (Cμ ^ 2 * CX) * (b ^ k * Real.exp (-b ^ 2 + 2 * c * b)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast
        rw [show Cμ ^ 2 * Real.exp (2 * (-b ^ 2 + c * b)) * (CX * b ^ k * Real.exp (b ^ 2)) =
          (Cμ ^ 2 * CX) * (b ^ k * (Real.exp (2 * (-b ^ 2 + c * b)) * Real.exp (b ^ 2))) by ring,
          ← Real.exp_add]; congr 3; ring
    _ ≤ (Cμ ^ 2 * CX) * qexp k (2 * c) b := by dsimp [qexp]; gcongr; nlinarith
private theorem bound_prod_rate_G {b c Y CY μ Cμ Z CZ : ℝ} {j k : ℕ}
    (hb : 1 ≤ b) (hCY : 0 ≤ CY) (hCμ : 0 ≤ Cμ)
    (hY0 : 0 ≤ Y) (hY : Y ≤ CY * qexp j c b) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Cμ * Real.exp (-b ^ 2 + c * b))
    (hZ : |Z| ≤ CZ * b ^ k * Real.exp (b ^ 2)) :
    |Y * μ * Z| ≤ (CY * Cμ * CZ) * qexp (j + k) (2 * c) b := by
  have hY_nn : 0 ≤ CY * qexp j c b := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hY0, abs_of_nonneg hμ0]
  refine (mul_le_mul (mul_le_mul hY hμ hμ0 hY_nn) hZ (abs_nonneg _)
    (mul_nonneg hY_nn (by positivity))).trans_eq ?_
  dsimp [qexp]; rw [pow_add, show Real.exp (-b ^ 2 / 2 + (2 * c) * b) =
    Real.exp (-b ^ 2 / 2 + c * b) * Real.exp (-b ^ 2 + c * b) * Real.exp (b ^ 2) by
    rw [exp_add3]; congr 1; ring]; ring
private theorem bound_prod_invH {b c Y CY W CW D CH : ℝ} {j k : ℕ}
    (hb : 1 ≤ b) (hCY : 0 ≤ CY) (hCW : 0 ≤ CW)
    (hY0 : 0 ≤ Y) (hY : Y ≤ CY * qexp j c b) (hW : |W| ≤ CW * b ^ k * Real.exp (2 * b ^ 2))
    (hD : 0 < D) (hinvD : 1 / D ≤ CH * Real.exp (-2 * b ^ 2 + c * b)) :
    |Y * (W / D)| ≤ (CY * CW * CH) * qexp (j + k) (2 * c) b := by
  have hY_nn : 0 ≤ CY * qexp j c b := by positivity
  have hW_nn : 0 ≤ CW * b ^ k * Real.exp (2 * b ^ 2) := by positivity
  rw [abs_mul, abs_div, abs_of_nonneg hY0, abs_of_pos hD, show |W| / D = |W| * (1 / D) by ring]
  refine (mul_le_mul hY (mul_le_mul hW hinvD (by positivity) hW_nn)
    (by positivity) hY_nn).trans_eq ?_
  dsimp [qexp]; rw [pow_add, show Real.exp (-b ^ 2 / 2 + (2 * c) * b) =
    Real.exp (-b ^ 2 / 2 + c * b) * Real.exp (2 * b ^ 2) * Real.exp (-2 * b ^ 2 + c * b) by
    rw [exp_add3]; congr 1; ring]; ring
private theorem zw_mean_bounds {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s)
    (hb1 : 1 ≤ ub p s m) :
    |dawsonG (ub p s m) - dawsonG (lb p s m)| ≤
      Real.sqrt Real.pi * ub p s m ^ 0 * Real.exp (ub p s m ^ 2) ∧
    |dawsonH (ub p s m) - dawsonH (lb p s m)| ≤
      2 * Real.pi * ub p s m ^ 1 * Real.exp (2 * ub p s m ^ 2) := by
  have hab := (lowerBound_lt_upperBound hp m hs).le
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (strictMono_dawsonG.monotone hab)), pow_zero, mul_one]
    linarith [dawsonG_le_of_nonneg (ub p s m), dawsonG_pos (lb p s m)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (strictMono_dawsonH.monotone hab)), pow_one]
    linarith [dawsonH_le_of_one_le hb1, dawsonH_pos (lb p s m)]
private theorem zw_std_bounds {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s)
    (ha1 : 1 ≤ lb p s m) :
    |dawsonG (ub p s m) * ub p s m - dawsonG (lb p s m) * lb p s m| ≤
      2 * Real.sqrt Real.pi * ub p s m ^ 1 * Real.exp (ub p s m ^ 2) ∧
    |dawsonH (ub p s m) * ub p s m - dawsonH (lb p s m) * lb p s m| ≤
      4 * Real.pi * ub p s m ^ 2 * Real.exp (2 * ub p s m ^ 2) := by
  have hab := (lowerBound_lt_upperBound hp m hs).le
  have hb1 : 1 ≤ ub p s m := le_trans ha1 hab
  have hG := abs_sub_mul_self_le (by linarith : 0 ≤ lb p s m) hab
    (fun x ↦ (dawsonG_pos x).le) fun x hxb _ ↦ (dawsonG_le_of_nonneg x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show x ^ 2 ≤ ub p s m ^ 2 by nlinarith))
        (by positivity))
  have hH := abs_sub_mul_self_le (by linarith : 0 ≤ lb p s m) hab
    (fun x ↦ (dawsonH_pos x).le) fun x hxb hx0 ↦ by
      rcases lt_or_ge x 1 with hx1 | hx1
      · calc dawsonH x ≤ dawsonH 1 := strictMono_dawsonH.monotone hx1.le
          _ ≤ 2 * Real.pi * 1 * Real.exp (2 * 1 ^ 2) := dawsonH_le_of_one_le le_rfl
          _ ≤ 2 * Real.pi * ub p s m * Real.exp (2 * ub p s m ^ 2) := by gcongr
      · exact (dawsonH_le_of_one_le hx1).trans (by gcongr)
  exact ⟨hG.trans_eq (by ring), hH.trans_eq (by ring)⟩

/-- Subthreshold vanishing of the firing standard deviation: `lim_{m → -∞} σ(m, s) = 0`. -/
theorem tendsto_firingStd_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ firingStd p m s) atBot (𝓝 0) := by
  obtain ⟨_, Cσ, _, _, c, _, _, _, _, _, hev⟩ := exists_subthreshold_bounds hp hs
  refine tendsto_subthreshold_of_bound hp hs _ 1 Cσ c <| hev.mono fun m ⟨_, _, _, hstd, _, _⟩ ↦ ?_
  rwa [Real.norm_of_nonneg (firingStd_pos hp m hs).le]

/-- Subthreshold vanishing of the linear response coefficient: `lim_{m → -∞} χ(m, s) = 0`. -/
theorem tendsto_linearResponse_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ linearResponse p m s) atBot (𝓝 0) := by
  obtain ⟨_, _, _, Cχ, c, _, _, _, _, _, hev⟩ := exists_subthreshold_bounds hp hs
  refine tendsto_subthreshold_of_bound hp hs _ 0 Cχ c <| hev.mono fun m ⟨_, _, _, _, _, hchi⟩ ↦ ?_
  rwa [Real.norm_of_nonneg (linearResponse_pos hp m hs).le]

private theorem tendsto_deriv_firingRate_of_bound {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) (f X : ℝ → ℝ) (α CX : ℝ) (k : ℕ) (hα : 0 ≤ α) (hCX : 0 ≤ CX)
    (heq : ∀ m : ℝ, f m = α * ((firingRate p m s) ^ 2 / s) * X m) (hX : ∀ᶠ m : ℝ in atBot,
      1 ≤ ub p s m → |X m| ≤ CX * ub p s m ^ k * Real.exp (ub p s m ^ 2)) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨Cμ, _, _, _, c, _, _, _, _, _, hev⟩ := exists_subthreshold_bounds hp hs
  refine tendsto_subthreshold_of_bound hp hs _ k ((α / s) * (Cμ ^ 2 * CX)) (2 * c) ?_
  filter_upwards [hev, hX] with m ⟨_, hb1, hrate, _, _, _⟩ hXm
  have hbd := bound_rate_sq_mul (k := k) hb1 hCX (firingRate_pos hp m hs).le hrate
    (abs_nonneg _) (hXm hb1)
  rw [heq m, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hα,
    abs_of_pos (div_pos (pow_pos (firingRate_pos hp m hs) 2) hs)]
  exact ((mul_le_mul_of_nonneg_left hbd (div_nonneg hα hs.le)).trans_eq' (by ring)).trans_eq
    (by ring)

/-- Subthreshold vanishing of `∂μ / ∂m` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_firingRate_mean_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ deriv (fun x ↦ firingRate p x s) m) atBot (𝓝 0) := by
  have hL := hp.1; have hsqrtL := Real.sqrt_pos.mpr hL; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  exact tendsto_deriv_firingRate_of_bound hp hs _ _ (2 / (p.L * Real.sqrt p.L))
    (Real.sqrt Real.pi) 0 (by positivity) hpi.le (fun m ↦ deriv_firingRate_mean hp m hs)
    (Eventually.of_forall fun m hb1 ↦ (zw_mean_bounds hp m hs hb1).1)

/-- Subthreshold vanishing of `∂μ / ∂s` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_firingRate_std_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ deriv (fun y ↦ firingRate p m y) s) atBot (𝓝 0) := by
  have hL := hp.1; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  refine tendsto_deriv_firingRate_of_bound hp hs _ _ (2 / p.L) (2 * Real.sqrt Real.pi) 1
    (by positivity) (by positivity) (fun m ↦ deriv_firingRate_std hp m hs) ?_
  exact ((tendsto_lowerBound_atTop_of_mean_atBot hp hs).eventually
    (eventually_ge_atTop (1 : ℝ))).mono fun m ha1 _ ↦ (zw_std_bounds hp m hs ha1).1

private theorem tendsto_deriv_three_term_of_bound {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) (f Y Z T₂ W : ℝ → ℝ) (α₁ α₃ CZ CW : ℝ) (j k₁ k₂ k₃ : ℕ)
    (hα₁ : 0 ≤ α₁) (hCZ : 0 ≤ CZ) (hCW : 0 ≤ CW) (hk₁ : j + k₁ ≤ k₂) (hk₃ : j + k₃ ≤ k₂)
    (heq : ∀ m : ℝ, f m = (α₁ * Y m) * firingRate p m s * Z m - T₂ m +
      (α₃ * (Y m / s)) * (W m / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m))))
    (hY : ∀ Cσ Cχ c : ℝ, 0 < Cσ → 0 < Cχ → 0 < c → ∃ CY : ℝ, 0 < CY ∧ ∀ m : ℝ,
      firingStd p m s ≤ Cσ * qexp 1 c (ub p s m) → linearResponse p m s ≤ Cχ * qexp 0 c (ub p s m) →
      0 ≤ Y m ∧ Y m ≤ CY * qexp j c (ub p s m))
    (hZW : ∀ᶠ m : ℝ in atBot, 1 ≤ lb p s m → 1 ≤ ub p s m →
      |Z m| ≤ CZ * ub p s m ^ k₁ * Real.exp (ub p s m ^ 2) ∧
      |W m| ≤ CW * ub p s m ^ k₃ * Real.exp (2 * ub p s m ^ 2))
    (hT₂ : ∀ Cμ CH Cχ c : ℝ, 0 < Cμ → 0 < CH → 0 < Cχ → 0 < c →
      ∃ K₂ c' : ℝ, 0 ≤ K₂ ∧ 2 * c ≤ c' ∧ ∀ᶠ m : ℝ in atBot, 1 ≤ lb p s m → 1 ≤ ub p s m →
        firingRate p m s ≤ Cμ * Real.exp (-(ub p s m) ^ 2 + c * ub p s m) →
        1 / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m)) ≤
          CH * Real.exp (-2 * (ub p s m) ^ 2 + c * ub p s m) →
        linearResponse p m s ≤ Cχ * qexp 0 c (ub p s m) → |T₂ m| ≤ K₂ * qexp k₂ c' (ub p s m)) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨Cμ, Cσ, CH, Cχ, c, hCμ, hCσ, hCH, hCχ, hc, hev⟩ := exists_subthreshold_bounds hp hs
  obtain ⟨CY, hCY, hYm⟩ := hY Cσ Cχ c hCσ hCχ hc
  obtain ⟨K₂, c', hK₂, hcc', hT₂_ev⟩ := hT₂ Cμ CH Cχ c hCμ hCH hCχ hc
  let K₁ : ℝ := (α₁ * CY) * Cμ * CZ; let K₃ : ℝ := (|α₃| * (CY / s)) * CW * CH
  refine tendsto_subthreshold_of_bound hp hs _ k₂ (K₁ + K₂ + K₃) c' ?_
  filter_upwards [hev, hZW, hT₂_ev] with m ⟨ha1, hb1, hrate, hstd, hinvH, hchi⟩ hZWm hT₂m
  set a : ℝ := lb p s m; set b : ℝ := ub p s m
  obtain ⟨hY0, hYb⟩ := hYm m hstd hchi
  have hdH_den : 0 < dawsonIntH b - dawsonIntH a :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hY₁ : α₁ * Y m ≤ (α₁ * CY) * qexp j c b :=
    (mul_le_mul_of_nonneg_left hYb hα₁).trans_eq (by ring)
  have hY₃ : |α₃| * (Y m / s) ≤ (|α₃| * (CY / s)) * qexp j c b :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hYb (by positivity : 0 ≤ s))
      (abs_nonneg α₃)).trans_eq (by ring)
  have ht1 := bound_prod_rate_G hb1 (j := j) (k := k₁) (by positivity) hCμ.le
    (by positivity) hY₁ (firingRate_pos hp m hs).le hrate (hZWm ha1 hb1).1
  have ht2 := hT₂m ha1 hb1 hrate hinvH hchi
  have ht3 := bound_prod_invH hb1 (j := j) (k := k₃) (by positivity) hCW
    (by positivity) hY₃ (hZWm ha1 hb1).2 hdH_den hinvH
  have ht3_abs : |α₃ * (Y m / s) * (W m / (dawsonIntH b - dawsonIntH a))| ≤
      K₃ * qexp (j + k₃) (2 * c) b := by rw [abs_mul, abs_mul] at ht3 ⊢; rwa [abs_abs] at ht3
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hexp_le : Real.exp (-b ^ 2 / 2 + (2 * c) * b) ≤ Real.exp (-b ^ 2 / 2 + c' * b) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have ht1' : K₁ * qexp (j + k₁) (2 * c) b ≤ K₁ * qexp k₂ c' b := mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_right₀ hb1 hk₁) hexp_le (Real.exp_pos _).le (by positivity)) hK₁
  have ht3' : K₃ * qexp (j + k₃) (2 * c) b ≤ K₃ * qexp k₂ c' b := mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_right₀ hb1 hk₃) hexp_le (Real.exp_pos _).le (by positivity)) hK₃
  rw [heq m, Real.norm_eq_abs]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2))
    ht3_abs)).trans ((add_le_add (add_le_add_left ht1' _) ht3').trans_eq (by ring))
private theorem tendsto_deriv_firingStd_of_bound {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) (f Z W : ℝ → ℝ) (α₁ α₃ CZ CW : ℝ) (k₁ k₂ k₃ : ℕ)
    (hα₁ : 0 ≤ α₁) (hCZ : 0 ≤ CZ) (hCW : 0 ≤ CW) (hk₁ : 1 + k₁ ≤ k₂) (hk₃ : 1 + k₃ ≤ k₂)
    (heq : ∀ m : ℝ, f m = (α₁ * firingStd p m s) * firingRate p m s * Z m - 0 +
      (α₃ * (firingStd p m s / s)) * (W m / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m))))
    (hZW : ∀ᶠ m : ℝ in atBot, 1 ≤ lb p s m → 1 ≤ ub p s m →
      |Z m| ≤ CZ * ub p s m ^ k₁ * Real.exp (ub p s m ^ 2) ∧
      |W m| ≤ CW * ub p s m ^ k₃ * Real.exp (2 * ub p s m ^ 2)) : Tendsto f atBot (𝓝 0) :=
  tendsto_deriv_three_term_of_bound hp hs f (fun m ↦ firingStd p m s) Z (fun _ ↦ 0) W
    α₁ α₃ CZ CW 1 k₁ k₂ k₃ hα₁ hCZ hCW hk₁ hk₃ heq
    (fun Cσ _ _ hCσ _ _ ↦ ⟨Cσ, hCσ, fun m hstd _ ↦ ⟨(firingStd_pos hp m hs).le, hstd⟩⟩) hZW
    (fun _ _ _ c _ _ _ _ ↦ ⟨0, 2 * c, le_rfl, le_rfl,
      Eventually.of_forall fun _ _ _ _ _ _ ↦ by simp⟩)

/-- Subthreshold vanishing of `∂σ / ∂m` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_firingStd_mean_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ deriv (fun x ↦ firingStd p x s) m) atBot (𝓝 0) := by
  have hL := hp.1; have hsqrtL := Real.sqrt_pos.mpr hL
  have hsqrt_pi := Real.sqrt_pos.mpr Real.pi_pos
  exact tendsto_deriv_firingStd_of_bound hp hs _
    (fun m ↦ dawsonG (ub p s m) - dawsonG (lb p s m))
    (fun m ↦ dawsonH (ub p s m) - dawsonH (lb p s m))
    ((3 / (p.L * Real.sqrt p.L)) / s) (-(1 / (2 * Real.sqrt p.L)))
    (Real.sqrt Real.pi) (2 * Real.pi) 0 2 1 (by positivity) hsqrt_pi.le (by positivity)
    (by omega) le_rfl (fun m ↦ by rw [deriv_firingStd_mean hp m hs]; ring)
    (Eventually.of_forall fun m _ hb1 ↦ zw_mean_bounds hp m hs hb1)

/-- Subthreshold vanishing of `∂σ / ∂s` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_firingStd_std_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun m ↦ deriv (fun y ↦ firingStd p m y) s) atBot (𝓝 0) := by
  have hL := hp.1; have hsqrt_pi := Real.sqrt_pos.mpr Real.pi_pos
  exact tendsto_deriv_firingStd_of_bound hp hs _
    (fun m ↦ dawsonG (ub p s m) * ub p s m - dawsonG (lb p s m) * lb p s m)
    (fun m ↦ dawsonH (ub p s m) * ub p s m - dawsonH (lb p s m) * lb p s m)
    ((3 / p.L) / s) (-(1 / 2)) (2 * Real.sqrt Real.pi) (4 * Real.pi) 1 3 2
    (by positivity) (by positivity) (by positivity) (by omega) le_rfl
    (fun m ↦ by rw [deriv_firingStd_std hp m hs]; ring)
    (Eventually.of_forall fun m ha1 _ ↦ zw_std_bounds hp m hs ha1)

/-- Subthreshold vanishing of `∂χ / ∂m` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_linearResponse_mean_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m ↦ deriv (fun x ↦ linearResponse p x s) m) atBot (𝓝 0) := by
  have hL := hp.1; have hsqrtL := Real.sqrt_pos.mpr hL
  have hsqrt_pi := Real.sqrt_pos.mpr Real.pi_pos; have hsqrt2 := Real.sqrt_pos.mpr zero_lt_two
  refine tendsto_deriv_three_term_of_bound hp hs _ (fun m ↦ linearResponse p m s)
    (fun m ↦ dawsonG (ub p s m) - dawsonG (lb p s m))
    (fun m ↦ (Real.sqrt 2 / p.L) *
      Real.sqrt (firingRate p m s / (dawsonIntH (ub p s m) - dawsonIntH (lb p s m))) *
      (ub p s m * dawsonG (ub p s m) - lb p s m * dawsonG (lb p s m)) * (1 / s))
    (fun m ↦ dawsonH (ub p s m) - dawsonH (lb p s m))
    (1 / (p.L * Real.sqrt p.L * s)) (1 / (2 * Real.sqrt p.L))
    (Real.sqrt Real.pi) (2 * Real.pi) 0 0 1 1 (by positivity) hsqrt_pi.le (by positivity)
    zero_le_one le_rfl ?_ (fun _ Cχ _ _ hCχ _ ↦ ⟨Cχ, hCχ, fun m _ hchi ↦
      ⟨(linearResponse_pos hp m hs).le, hchi⟩⟩)
    (Eventually.of_forall fun m _ hb1 ↦ zw_mean_bounds hp m hs hb1) ?_
  · intro m; rw [deriv_linearResponse_mean hp m hs]
    field_simp [(firingRate_pos hp m hs).ne', hL.ne', hsqrtL.ne', hs.ne']
  · intro Cμ CH _ c hCμ hCH _ _
    let K₂ : ℝ := (Real.sqrt 2 / p.L) * Real.sqrt (Cμ * CH) * (2 * Real.sqrt Real.pi) * (1 / s)
    refine ⟨K₂, 2 * c, by dsimp [K₂]; positivity, le_rfl, ?_⟩
    filter_upwards with m ha1 hb1 hrate hinvH _
    set a : ℝ := lb p s m; set b : ℝ := ub p s m
    have hdH_nn : 0 ≤ 1 / (dawsonIntH b - dawsonIntH a) := one_div_nonneg.mpr
      (sub_nonneg.mpr (strictMono_dawsonIntH.monotone (lowerBound_lt_upperBound hp m hs).le))
    have hsqrt_ub : Real.sqrt (firingRate p m s / (dawsonIntH b - dawsonIntH a)) ≤
        Real.sqrt (Cμ * CH) * Real.exp (-3 * b ^ 2 / 2 + c * b) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rw [div_eq_mul_inv, ← one_div]
      refine (mul_le_mul hrate hinvH hdH_nn (by positivity)).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hCμ.le hCH.le), ← Real.exp_nat_mul]; push_cast
      rw [show Cμ * Real.exp (-b ^ 2 + c * b) * (CH * Real.exp (-2 * b ^ 2 + c * b)) =
        Cμ * CH * (Real.exp (-b ^ 2 + c * b) * Real.exp (-2 * b ^ 2 + c * b)) by ring,
        ← Real.exp_add]; congr 2; ring
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hsqrt2 hL),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (one_div_pos.mpr hs),
      show b * dawsonG b - a * dawsonG a = dawsonG b * b - dawsonG a * a by ring]
    calc Real.sqrt 2 / p.L * Real.sqrt (firingRate p m s / (dawsonIntH b - dawsonIntH a)) *
          |dawsonG b * b - dawsonG a * a| * (1 / s)
        ≤ Real.sqrt 2 / p.L * (Real.sqrt (Cμ * CH) * Real.exp (-3 * b ^ 2 / 2 + c * b)) *
            (2 * Real.sqrt Real.pi * b * Real.exp (b ^ 2)) * (1 / s) := by
          gcongr; exact (zw_std_bounds hp m hs ha1).1.trans_eq (by ring)
      _ = K₂ * qexp 1 c b := by
          dsimp [K₂, qexp]; rw [pow_one, show Real.exp (-b ^ 2 / 2 + c * b) =
            Real.exp (-3 * b ^ 2 / 2 + c * b) * Real.exp (b ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ K₂ * qexp 1 (2 * c) b := by dsimp [qexp]; gcongr; nlinarith

/-- Subthreshold vanishing of `∂χ / ∂s` as `m → -∞` (`derivatives.tex` line 76). -/
theorem tendsto_deriv_linearResponse_std_subthreshold {p : LIFNeuron} (hp : p.Admissible)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m ↦ deriv (fun y ↦ linearResponse p m y) s) atBot (𝓝 0) := by
  have hL := hp.1; have hsqrtL := Real.sqrt_pos.mpr hL
  have hsqrt_pi := Real.sqrt_pos.mpr Real.pi_pos
  set δ : ℝ := (p.Vth - p.Vres) * Real.sqrt p.L / s
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hp.2.1) hsqrtL) hs
  refine tendsto_deriv_three_term_of_bound hp hs _ (fun m ↦ linearResponse p m s)
    (fun m ↦ dawsonG (ub p s m) * ub p s m - dawsonG (lb p s m) * lb p s m)
    (fun m ↦ (linearResponse p m s / s) *
      ((2 * (ub p s m) ^ 2 * dawsonG (ub p s m) -
        2 * (lb p s m) ^ 2 * dawsonG (lb p s m) + ub p s m - lb p s m) /
       (dawsonG (ub p s m) - dawsonG (lb p s m))))
    (fun m ↦ dawsonH (ub p s m) * ub p s m - dawsonH (lb p s m) * lb p s m)
    (1 / (p.L * s)) (1 / 2) (2 * Real.sqrt Real.pi) (4 * Real.pi) 0 1 2 2
    (by positivity) (by positivity) (by positivity) (by omega) le_rfl ?_
    (fun _ Cχ _ _ hCχ _ ↦ ⟨Cχ, hCχ, fun m _ hchi ↦
      ⟨(linearResponse_pos hp m hs).le, hchi⟩⟩)
    (Eventually.of_forall fun m ha1 _ ↦ zw_std_bounds hp m hs ha1) ?_
  · intro m; rw [deriv_linearResponse_std hp m hs]
    field_simp [(firingRate_pos hp m hs).ne', hL.ne', hs.ne']
  · intro _ _ Cχ c _ _ _ _
    let K₂ : ℝ := (Cχ / s) * ((2 * Real.sqrt Real.pi + δ) / (δ * Real.sqrt Real.pi))
    let c' : ℝ := 2 * c + 2 * δ
    refine ⟨K₂, c', by dsimp [K₂]; positivity, by dsimp [c']; linarith, ?_⟩
    filter_upwards with m ha1 hb1 _ _ hchi
    set a : ℝ := lb p s m; set b : ℝ := ub p s m
    have hab := (lowerBound_lt_upperBound hp m hs).le
    have hba : b - a = δ := upperBound_sub_lowerBound hp m s
    have hchi_pos := linearResponse_pos hp m hs
    have hdG_den : 0 < dawsonG b - dawsonG a :=
      sub_pos.mpr (strictMono_dawsonG (lowerBound_lt_upperBound hp m hs))
    have hnum_abs : |2 * b ^ 2 * dawsonG b - 2 * a ^ 2 * dawsonG a + b - a| ≤
        (2 * Real.sqrt Real.pi + δ) * b ^ 2 * Real.exp (b ^ 2) := by
      have h1 : 2 * b ^ 2 * dawsonG b ≤ 2 * Real.sqrt Real.pi * b ^ 2 * Real.exp (b ^ 2) :=
        (mul_le_mul_of_nonneg_left (dawsonG_le_of_nonneg b) (by positivity)).trans_eq (by ring)
      have h2 : δ ≤ δ * b ^ 2 * Real.exp (b ^ 2) :=
        (by ring : δ = δ * 1 * 1).trans_le (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith)
          hδ.le) (Real.one_le_exp (sq_nonneg b)) zero_le_one (by positivity))
      have : 0 ≤ 2 * a ^ 2 * dawsonG a := by have := (dawsonG_pos a).le; positivity
      have hmon_sq : a ^ 2 * dawsonG a ≤ b ^ 2 * dawsonG b :=
        mul_le_mul (by nlinarith) (strictMono_dawsonG.monotone hab)
          (dawsonG_pos a).le (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hden_ge : δ * Real.sqrt Real.pi * Real.exp (b ^ 2 - 2 * δ * b) ≤ dawsonG b - dawsonG a :=
      calc δ * Real.sqrt Real.pi * Real.exp (b ^ 2 - 2 * δ * b)
          ≤ δ * Real.sqrt Real.pi * Real.exp (a ^ 2) := by
            gcongr; rw [show a = b - δ by linarith]; nlinarith [sq_nonneg δ]
        _ = (b - a) * Real.sqrt Real.pi * Real.exp (a ^ 2) := by rw [hba]
        _ ≤ dawsonG b - dawsonG a := dawsonG_sub_ge_of_one_le ha1 hab
    have hinv_den : 1 / (dawsonG b - dawsonG a) ≤
        (1 / (δ * Real.sqrt Real.pi)) * Real.exp (-b ^ 2 + 2 * δ * b) := by
      refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge).trans_eq ?_
      rw [show -b ^ 2 + 2 * δ * b = -(b ^ 2 - 2 * δ * b) by ring, Real.exp_neg]; field_simp
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
    have hexp_c' : Real.exp (-b ^ 2 / 2 + (c + 2 * δ) * b) ≤ Real.exp (-b ^ 2 / 2 + c' * b) :=
      Real.exp_le_exp.mpr (by dsimp [c']; nlinarith)
    rw [abs_mul, abs_div, abs_div, abs_of_pos hchi_pos, abs_of_pos hs, abs_of_pos hdG_den,
      show |2 * b ^ 2 * dawsonG b - 2 * a ^ 2 * dawsonG a + b - a| / (dawsonG b - dawsonG a) =
        |2 * b ^ 2 * dawsonG b - 2 * a ^ 2 * dawsonG a + b - a| * (1 / (dawsonG b - dawsonG a)) by
        ring]
    calc linearResponse p m s / s *
          (|2 * b ^ 2 * dawsonG b - 2 * a ^ 2 * dawsonG a + b - a| * (1 / (dawsonG b - dawsonG a)))
        ≤ (Cχ * qexp 0 c b) / s * (((2 * Real.sqrt Real.pi + δ) * b ^ 2 * Real.exp (b ^ 2)) *
            ((1 / (δ * Real.sqrt Real.pi)) * Real.exp (-b ^ 2 + 2 * δ * b))) := by gcongr
      _ = K₂ * qexp 2 (c + 2 * δ) b := by
          dsimp [K₂, qexp]; rw [pow_zero, one_mul, show (Cχ * Real.exp (-b ^ 2 / 2 + c * b)) / s *
              (((2 * Real.sqrt Real.pi + δ) * b ^ 2 * Real.exp (b ^ 2)) *
                ((1 / (δ * Real.sqrt Real.pi)) * Real.exp (-b ^ 2 + 2 * δ * b))) =
            (Cχ / s * ((2 * Real.sqrt Real.pi + δ) / (δ * Real.sqrt Real.pi))) * (b ^ 2 *
              (Real.exp (-b ^ 2 / 2 + c * b) * Real.exp (b ^ 2) * Real.exp (-b ^ 2 + 2 * δ * b)))
            by field_simp, exp_add3]; congr 3; ring
      _ ≤ K₂ * qexp 2 c' b :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_c' (by positivity)) hK₂

end Papers.arxiv_2212_01480
