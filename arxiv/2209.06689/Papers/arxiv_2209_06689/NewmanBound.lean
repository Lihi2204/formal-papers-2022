module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "A Newman type bound
   for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the
   unit circle", arXiv:2209.06689, https://arxiv.org/abs/2209.06689, DOI:
   https://doi.org/10.1007/s00365-023-09622-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06689.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2209_06689.MeasureBound

/-!
# Newman-Type $L_p[-1,1]$ Bounds, Disk Area Corollary, and Sharpness (Theorem 1)

Proof of Theorem 1, its `p = 1` specialization,
Newman's unit-disk area integral bound, and sharpness of Theorem 1 via
`extremalLogDeriv n` from Mikhail A. Komarov, *A Newman type bound for $L_p[-1,1]$-means of the
logarithmic derivative of polynomials having all zeros on the unit circle* (`arXiv:2209.06689`,
`main.tex`, Section 1 lines 100–125 and 147–160).

## Main declarations

* `delta_rpow_mul_komarovK_eq_newmanConstant`: identity `δ ^ p * komarovK δ = newmanConstant p`
  for `δ = p / (2 * (p + 1))` and `0 < p`.
* `theorem1_lintegral_weighted_gt`, `theorem1_lintegral_weighted_le_unweighted`,
  `theorem1_lintegral_gt`, `theorem1_lintegral_weighted_lt_unweighted`,
  `theorem1_integral_gt_of_integrableOn`: Theorem 1 in `ℝ≥0∞` Lebesgue integral
  and Bochner `ℝ`-integral forms.
* `newman_interval_lintegral_gt`: `p = 1` specialization.
* `newman_disk_area_bound`: Newman's disk area bound
  `ENNReal.ofReal (Real.pi / 192) < ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖g_n(w)‖`.
* `extremal_lp_upper_bound`: sharpness upper bound for `extremalLogDeriv n` on `[-1, 1]`.

## Source correspondence

* `main.tex`, Section 1 (`lines 100–106`, `147–150`):
  `delta_rpow_mul_komarovK_eq_newmanConstant`, `theorem1_lintegral_weighted_gt`,
  `theorem1_lintegral_weighted_le_unweighted`, `theorem1_lintegral_gt`,
  `theorem1_lintegral_weighted_lt_unweighted`, `theorem1_integral_gt_of_integrableOn`.
* `main.tex`, Section 1 (`lines 109–114`): `newman_interval_lintegral_gt`.
* `main.tex`, Section 1 (`lines 120–125`):
  `newman_disk_area_bound`.
* `main.tex`, Section 1 (`lines 155–160`):
  `extremal_lp_upper_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06689

open scoped Polynomial Real ENNReal
open MeasureTheory

section ConstantIdentity

/-- For `0 < p` and `δ = p / (2 * (p + 1))`, we have `δ ∈ (0, 1 / 2)` and
`δ ^ p * komarovK δ = newmanConstant p`. -/
theorem delta_rpow_mul_komarovK_eq_newmanConstant {p : ℝ} (hp : 0 < p) :
    let δ := p / (2 * (p + 1))
    δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ δ ^ p * komarovK δ = newmanConstant p := by
  dsimp only
  have hp1 : 0 < p + 1 := by linarith
  have hden_pos : 0 < 2 * (p + 1) := by positivity
  have h12p : 0 < 1 + 2 * p := by linarith
  refine ⟨⟨div_pos hp hden_pos, ?_⟩, ?_⟩
  · rw [div_lt_div_iff₀ hden_pos zero_lt_two]; linarith
  · have hK : komarovK (p / (2 * (p + 1))) = 3 * (p + 1) / (32 * (1 + 2 * p) ^ 2) := by
      rw [komarovK_def]
      have h1 : 1 - 2 * (p / (2 * (p + 1))) = 1 / (p + 1) := by field_simp [hp1.ne']; linarith
      have h2 : 1 + 2 * (p / (2 * (p + 1))) = (1 + 2 * p) / (p + 1) := by
        field_simp [hp1.ne']; linarith
      rw [h1, h2]; field_simp [hp1.ne', h12p.ne']
    have hdelta_pow : (p / (2 * (p + 1))) ^ p = p ^ p / ((2 : ℝ) ^ p * (p + 1) ^ p) := by
      rw [Real.div_rpow hp.le hden_pos.le, Real.mul_rpow zero_le_two hp1.le]
    have hp1_rpow : (p + 1) ^ (1 - p) = (p + 1) / (p + 1) ^ p := by
      rw [Real.rpow_sub hp1, Real.rpow_one]
    have h2_rpow : (2 : ℝ) ^ (p + 5) = (2 : ℝ) ^ p * 32 := by
      rw [Real.rpow_add zero_lt_two]; norm_num
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
    have hp1p_ne : (p + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hp1 p).ne'
    rw [hdelta_pow, hK, newmanConstant_def, hp1_rpow, h2_rpow]
    field_simp [h2p_ne, hp1p_ne, h12p.ne']

end ConstantIdentity

section Theorem1

private lemma measurable_unitCircleLogDeriv_complex {n : ℕ} (z : Fin n → ℂ) :
    Measurable (unitCircleLogDeriv z) := by
  have heq : unitCircleLogDeriv z = fun w : ℂ ↦ ∑ k : Fin n, 1 / (w - z k) := by
    ext w; exact unitCircleLogDeriv_def z w
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.div (measurable_id.sub measurable_const)

private lemma measurable_unitCircleLogDeriv_ofReal {n : ℕ} (z : Fin n → ℂ) :
    Measurable (fun x : ℝ ↦ unitCircleLogDeriv z (x : ℂ)) :=
  (measurable_unitCircleLogDeriv_complex z).comp Complex.measurable_ofReal

private lemma measurableSet_weakZeroSet {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) :
    MeasurableSet (weakZeroSet z δ) := by
  have heq : weakZeroSet z δ = Set.Icc (-1 : ℝ) 1 ∩
      {x : ℝ | δ * (n : ℝ) ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re|} := by
    ext x; simp [weakZeroSet_def]
  rw [heq]
  exact measurableSet_Icc.inter (measurableSet_le measurable_const
    (Complex.measurable_re.comp
      (Complex.measurable_ofReal.mul (measurable_unitCircleLogDeriv_ofReal z))).norm)

private lemma eventually_unitCircleLogDeriv_ne_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    ∀ᵐ x : ℝ, unitCircleLogDeriv z (x : ℂ) ≠ 0 := by
  have hderiv_ne : (unitCirclePoly z).derivative ≠ 0 := by
    intro h0
    have hdeg : (unitCirclePoly z).natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    rw [natDegree_unitCirclePoly] at hdeg; omega
  let Z : Set ℝ := {x : ℝ | (unitCirclePoly z).derivative.eval (x : ℂ) = 0}
  let P : Set ℝ := {x : ℝ | ∃ k, (x : ℂ) = z k}
  have hZ_fin : Z.Finite :=
    ((unitCirclePoly z).derivative.roots.finite_toSet).preimage
      Complex.ofReal_injective.injOn |>.subset fun x hx ↦ by
        change (x : ℂ) ∈ (unitCirclePoly z).derivative.roots
        rw [Polynomial.mem_roots hderiv_ne, Polynomial.IsRoot.def]; exact hx
  have hP_fin : P.Finite :=
    (Set.finite_range z).preimage Complex.ofReal_injective.injOn |>.subset fun x ⟨k, hxk⟩ ↦
      ⟨k, hxk.symm⟩
  filter_upwards [compl_mem_ae_iff.mpr ((hZ_fin.union hP_fin).measure_zero volume)] with x hx hgx
  have hpole : ∀ k, (x : ℂ) ≠ z k := fun k h ↦ hx (Or.inr ⟨k, h⟩)
  rw [unitCircleLogDeriv_eq_derivative_div z hpole, div_eq_zero_iff] at hgx
  rcases hgx with h1 | h2
  · exact hx (Or.inl h1)
  · exact eval_unitCirclePoly_ne_zero hpole h2

private lemma exists_interval_disjoint_weakZeroSet {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {δ : ℝ} (hδ₀ : 0 < δ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, Set.Ioo (-r) r ⊆ Set.Icc (-1 : ℝ) 1 \ weakZeroSet z δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : ContinuousAt (fun x : ℝ ↦ ((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re) 0 := by
    refine Complex.continuous_re.continuousAt.comp (Complex.continuous_ofReal.continuousAt.mul ?_)
    refine (continuousAt_unitCircleLogDeriv z fun k h0 ↦ ?_).comp
      Complex.continuous_ofReal.continuousAt
    have hnorm := hz k; rw [← h0, Complex.ofReal_zero, norm_zero] at hnorm; norm_num at hnorm
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨d, hd_pos, hd⟩ := hcont (δ * (n : ℝ)) (by positivity)
  refine ⟨min (d / 2) (1 / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun x hx ↦ ?_⟩
  set r : ℝ := min (d / 2) (1 / 2)
  have hr_le_half : r ≤ 1 / 2 := min_le_right _ _
  have hr_le_d : r ≤ d / 2 := min_le_left _ _
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun hxE ↦ ?_⟩
  have hlt := hd (x := x) (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [Real.dist_eq, Complex.ofReal_zero, zero_mul, Complex.zero_re, sub_zero] at hlt
  linarith [((mem_weakZeroSet_iff z δ x).mp hxE).2]

/-- Theorem 1 (`\label{th1}`, weighted `ℝ≥0∞` form): for `1 ≤ n`, `‖z k‖ = 1` for all `k`, and
`0 < p`, we have
`ENNReal.ofReal (newmanConstant p * n ^ (p - 1)) <`
`∫⁻ x in [-1, 1], ENNReal.ofReal (‖g_n(x)‖ ^ p * |x| ^ p)`. -/
theorem theorem1_lintegral_weighted_gt {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (newmanConstant p * (n : ℝ) ^ (p - 1)) <
      ∫⁻ x in Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := p / (2 * (p + 1))
  obtain ⟨hδ, hconst⟩ := delta_rpow_mul_komarovK_eq_newmanConstant hp
  set E : Set ℝ := weakZeroSet z δ
  have hE_meas : MeasurableSet E := measurableSet_weakZeroSet z δ
  have hE_sub : E ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ ((mem_weakZeroSet_iff z δ x).mp hx).1
  set c : ℝ := (δ * (n : ℝ)) ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hδ.1 hn_pos) p
  set f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (E.indicator (fun _ ↦ c) x)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (((measurable_unitCircleLogDeriv_ofReal z).norm.pow_const p).mul
        (measurable_id.norm.pow_const p))
  have hfg_le : ∀ x, f x ≤ g x := by
    intro x; by_cases hxE : x ∈ E
    · have hx_bound := ((mem_weakZeroSet_iff z δ x).mp hxE).2
      have hnorm_bound : δ * (n : ℝ) ≤ ‖unitCircleLogDeriv z (x : ℂ)‖ * |x| := by
        calc δ * (n : ℝ)
            ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re| := hx_bound
          _ ≤ ‖(x : ℂ) * unitCircleLogDeriv z (x : ℂ)‖ := Complex.abs_re_le_norm _
          _ = ‖unitCircleLogDeriv z (x : ℂ)‖ * |x| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      have hpow_bound : c ≤ ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p := by
        rw [← Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hnorm_bound hp.le
      dsimp only [f, g]; rw [Set.indicator_of_mem hxE]; exact ENNReal.ofReal_le_ofReal hpow_bound
    · dsimp only [f]; rw [Set.indicator_of_notMem hxE, ENNReal.ofReal_zero]; exact bot_le
  have hE_vol_ne_top : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hE_sub)
  have hf_int : ∫⁻ x in Set.Icc (-1 : ℝ) 1, f x = ENNReal.ofReal c * volume E := by
    have h1 : ∫⁻ x in Set.Icc (-1 : ℝ) 1, f x = ∫⁻ x in E, ENNReal.ofReal c := by
      have hind : f = E.indicator (fun _ ↦ ENNReal.ofReal c) := by
        ext x; by_cases hx : x ∈ E <;> simp [f, hx]
      rw [hind, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hE_meas,
        Set.indicator_indicator, Set.inter_eq_right.mpr hE_sub]
    rw [h1, setLIntegral_const]
  have hconst_eq : newmanConstant p * (n : ℝ) ^ (p - 1) = c * (komarovK δ / (n : ℝ)) := by
    rw [← hconst]; dsimp only [c]
    have hrel : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith)]; ring_nf
    rw [Real.mul_rpow hδ.1.le hn_pos.le, hrel]; field_simp [hn_pos.ne']; ring
  have hlower : ENNReal.ofReal (newmanConstant p * (n : ℝ) ^ (p - 1)) ≤
      ∫⁻ x in Set.Icc (-1 : ℝ) 1, f x := by
    rw [hconst_eq, ENNReal.ofReal_mul hc_pos.le, hf_int]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hmeas := theorem2_measure_ge hn hz hδ.1 hδ.2
    rw [measureReal_def] at hmeas; exact ENNReal.ofReal_le_of_le_toReal hmeas
  obtain ⟨r, hr, hIoo_disj⟩ := exists_interval_disjoint_weakZeroSet hn hz hδ.1
  have hIoo_sub : Set.Ioo (-r) r ⊆ Set.Icc (-1 : ℝ) 1 := hIoo_disj.trans Set.sdiff_subset
  have hstrict_Ioo : ∫⁻ x in Set.Ioo (-r) r, f x < ∫⁻ x in Set.Ioo (-r) r, g x := by
    refine setLIntegral_strict_mono measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [hr.1])).ne')
      hg_meas ?_ ?_
    · have hf_zero_on : Set.EqOn f 0 (Set.Ioo (-r) r) := fun x hx ↦ by
        have hx_notE : x ∉ E := (hIoo_disj hx).2
        simp [f, hx_notE]
      rw [setLIntegral_congr_fun measurableSet_Ioo hf_zero_on]; simp
    · filter_upwards [eventually_unitCircleLogDeriv_ne_zero hn z,
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hgx hx0 hx_mem
      have hx_notE : x ∉ E := (hIoo_disj hx_mem).2
      have hfx : f x = 0 := by simp [f, hx_notE]
      rw [hfx, ENNReal.ofReal_pos]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgx) p)
        (Real.rpow_pos_of_pos (abs_pos.mpr (by simpa using hx0)) p)
  have hsplit_f : ∫⁻ x in Set.Icc (-1 : ℝ) 1, f x =
      (∫⁻ x in Set.Ioo (-r) r, f x) + (∫⁻ x in Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-r) r, f x) := by
    rw [← lintegral_union (measurableSet_Icc.diff measurableSet_Ioo)
      disjoint_sdiff_self_right, Set.union_sdiff_cancel hIoo_sub]
  have hsplit_g : ∫⁻ x in Set.Icc (-1 : ℝ) 1, g x =
      (∫⁻ x in Set.Ioo (-r) r, g x) + (∫⁻ x in Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-r) r, g x) := by
    rw [← lintegral_union (measurableSet_Icc.diff measurableSet_Ioo)
      disjoint_sdiff_self_right, Set.union_sdiff_cancel hIoo_sub]
  have hrest_ne_top : ∫⁻ x in Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-r) r, f x ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ∫⁻ x in Set.Icc (-1 : ℝ) 1, f x)
      (by rw [hf_int]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_vol_ne_top)
      (lintegral_mono_set Set.sdiff_subset)
  refine hlower.trans_lt ?_
  rw [hsplit_f, hsplit_g]
  exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hstrict_Ioo
    (setLIntegral_mono' (measurableSet_Icc.diff measurableSet_Ioo) fun x _ ↦ hfg_le x)

/-- Unconditional monotonicity between the weighted `|x|^p |g_n(x)|^p` and unweighted
`|g_n(x)|^p` `ℝ≥0∞` integrals on `[-1, 1]`. -/
theorem theorem1_lintegral_weighted_le_unweighted {n : ℕ} (z : Fin n → ℂ) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x in Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p) ≤
      ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p) := by
  refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr hx) hp.le)

/-- Theorem 1 (`\label{th1}`, unweighted `ℝ≥0∞` form): for `1 ≤ n`, `‖z k‖ = 1` for all `k`, and
`0 < p`, we have
`ENNReal.ofReal (newmanConstant p * n ^ (p - 1)) <`
`∫⁻ x in [-1, 1], ENNReal.ofReal (‖g_n(x)‖ ^ p)`. -/
theorem theorem1_lintegral_gt {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (newmanConstant p * (n : ℝ) ^ (p - 1)) <
      ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p) :=
  (theorem1_lintegral_weighted_gt hn hz hp).trans_le
    (theorem1_lintegral_weighted_le_unweighted z hp)

/-- Strict inequality between the weighted and unweighted `ℝ≥0∞` integrals on `[-1, 1]` whenever
the unweighted integral is finite (`≠ ⊤`). -/
theorem theorem1_lintegral_weighted_lt_unweighted {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {p : ℝ} (hp : 0 < p)
    (hint : ∫⁻ x in Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p) ≠ ⊤) :
    ∫⁻ x in Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p) <
      ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p) := by
  have hfin_lhs : ∫⁻ x in Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p) ≠ ⊤ :=
    ne_top_of_le_ne_top hint (theorem1_lintegral_weighted_le_unweighted z hp)
  have hg_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ ^ p)) :=
    ENNReal.measurable_ofReal.comp ((measurable_unitCircleLogDeriv_ofReal z).norm.pow_const p)
  have hnull : volume ({-1, 0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  refine setLIntegral_strict_mono measurableSet_Icc
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    hg_meas hfin_lhs ?_
  filter_upwards [eventually_unitCircleLogDeriv_ne_zero hn z,
    compl_mem_ae_iff.mpr hnull] with x hgx hx_pts hx_icc
  have habs_lt : |x| < 1 := abs_lt.mpr
    ⟨lt_of_le_of_ne hx_icc.1 (fun h ↦ hx_pts (Or.inl h.symm)),
     lt_of_le_of_ne hx_icc.2 (fun h ↦ hx_pts (Or.inr (Or.inr h)))⟩
  have hnorm_pos : 0 < ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hgx) p
  exact (ENNReal.ofReal_lt_ofReal_iff hnorm_pos).mpr
    (mul_lt_of_lt_one_right hnorm_pos (Real.rpow_lt_one (abs_nonneg x) habs_lt hp))

/-- Theorem 1 (`\label{th1}`, Bochner `ℝ`-integral form): when
`fun x : ℝ ↦ ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p` is integrable on `[-1, 1]`, both strict
inequalities hold in `ℝ`. -/
theorem theorem1_integral_gt_of_integrableOn {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {p : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun x : ℝ ↦ ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p) (Set.Icc (-1 : ℝ) 1)) :
    newmanConstant p * (n : ℝ) ^ (p - 1) <
        ∫ x in Set.Icc (-1 : ℝ) 1, ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p ∧
      ∫ x in Set.Icc (-1 : ℝ) 1, ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p <
        ∫ x in Set.Icc (-1 : ℝ) 1, ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p := by
  have hint_weighted : IntegrableOn
      (fun x : ℝ ↦ ‖unitCircleLogDeriv z (x : ℂ)‖ ^ p * |x| ^ p) (Set.Icc (-1 : ℝ) 1) := by
    refine hint.mono' (((measurable_unitCircleLogDeriv_ofReal z).norm.pow_const p).mul
      (measurable_id.norm.pow_const p)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (abs_nonneg x) p))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr hx) hp.le)
  have h1 := theorem1_lintegral_weighted_gt hn hz hp
  have h2 := theorem1_lintegral_weighted_lt_unweighted hn z hp hint.setLIntegral_lt_top.ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint_weighted
    (Filter.Eventually.of_forall fun _ ↦ by positivity)] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ by positivity)] at h2
  have hconst_pos : 0 < newmanConstant p * (n : ℝ) ^ (p - 1) :=
    mul_pos (newmanConstant_pos hp)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (p - 1))
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hconst_pos.le).mp h1,
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ ↦ by positivity)).mp h2⟩

end Theorem1

section NewmanCorollaries

/-- Equation `(\ref{Newman type [-1,1]})`: the `p = 1` specialization of Theorem 1 giving the
lower bound `1 / 192` for the weighted and unweighted `L_1[-1, 1]` integrals. -/
theorem newman_interval_lintegral_gt {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) :
    ENNReal.ofReal (1 / 192 : ℝ) <
        ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (‖unitCircleLogDeriv z (x : ℂ)‖ * |x|) ∧
      ENNReal.ofReal (1 / 192 : ℝ) <
        ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ‖unitCircleLogDeriv z (x : ℂ)‖ := by
  have h1 := theorem1_lintegral_weighted_gt hn hz zero_lt_one
  have h2 := theorem1_lintegral_gt hn hz zero_lt_one
  simp only [newmanConstant_one, sub_self, Real.rpow_zero, mul_one, Real.rpow_one] at h1 h2
  exact ⟨h1, h2⟩

private lemma unitCircleLogDeriv_mul_unit_norm {n : ℕ} (z : Fin n → ℂ)
    {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) :
    ‖unitCircleLogDeriv z ((s : ℂ) * u)‖ =
      ‖unitCircleLogDeriv (fun k ↦ u⁻¹ * z k) (s : ℂ)‖ := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hsum : unitCircleLogDeriv z ((s : ℂ) * u) =
      u⁻¹ * unitCircleLogDeriv (fun k ↦ u⁻¹ * z k) (s : ℂ) := by
    rw [unitCircleLogDeriv_def, unitCircleLogDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (s : ℂ) * u - z k = u * ((s : ℂ) - u⁻¹ * z k) := by
      rw [mul_sub, mul_comm (s : ℂ) u, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
    rw [hsub, ← one_div_mul_one_div, inv_eq_one_div]
  rw [hsum, norm_mul, norm_inv, hu, inv_one, one_mul]

private lemma norm_cos_add_sin_mul_I (t : ℝ) :
    ‖(Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I‖ = 1 := by
  have hexp : Complex.exp ((t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← hexp]; exact Complex.norm_exp_ofReal_mul_I t

private lemma polarCoord_symm_sub_pi (r t : ℝ) :
    Complex.polarCoord.symm (r, t - Real.pi) =
      ((-r : ℝ) : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi]; push_cast; ring

private lemma ae_eq_Ioo_union_Ioo {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Set.Ioo a 0 ∪ Set.Ioo 0 b =ᵐ[volume] Set.Ioo a b := by
  have hsub : Set.Ioo a 0 ∪ Set.Ioo 0 b ⊆ Set.Ioo a b :=
    Set.union_subset (fun t ht ↦ ⟨ht.1, ht.2.trans hb⟩) (fun t ht ↦ ⟨ha.trans ht.1, ht.2⟩)
  have hdiff : Set.Ioo a b \ (Set.Ioo a 0 ∪ Set.Ioo 0 b) ⊆ ({0} : Set ℝ) := by
    intro t ⟨h1, h2⟩
    simp only [Set.mem_union, Set.mem_Ioo, not_or] at h2
    by_contra h0
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact h2.1 ⟨h1.1, hlt⟩
    · exact h0 rfl
    · exact h2.2 ⟨hgt, h1.2⟩
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null hdiff (measure_singleton 0)⟩
  rw [Set.sdiff_eq_empty.mpr hsub]; simp

private lemma ae_eq_Icc_neg_one_one :
    Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc (-1 : ℝ) 1 :=
  (ae_eq_Ioo_union_Ioo (by norm_num) zero_lt_one).trans Ioo_ae_eq_Icc

private lemma radial_sum_eq_Icc_lintegral {n : ℕ} (z : Fin n → ℂ) (t : ℝ) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (‖unitCircleLogDeriv z (Complex.polarCoord.symm (r, t))‖ * r)) +
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (‖unitCircleLogDeriv z (Complex.polarCoord.symm (r, t - Real.pi))‖ * r)) =
    ∫⁻ r in Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal
        (‖unitCircleLogDeriv
          (fun k ↦ ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I)⁻¹ * z k) (r : ℂ)‖ * |r|) := by
  set u : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I
  have hu : ‖u‖ = 1 := norm_cos_add_sin_mul_I t
  set z' : Fin n → ℂ := fun k ↦ u⁻¹ * z k
  have hpos :
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (‖unitCircleLogDeriv z (Complex.polarCoord.symm (r, t))‖ * r)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖unitCircleLogDeriv z' (r : ℂ)‖ * |r|) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [Complex.polarCoord_symm_apply, unitCircleLogDeriv_mul_unit_norm z hu r, abs_of_pos hr.1]
  have hneg :
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (‖unitCircleLogDeriv z (Complex.polarCoord.symm (r, t - Real.pi))‖ * r)) =
      ∫⁻ r in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (‖unitCircleLogDeriv z' (r : ℂ)‖ * |r|) := by
    have hrew :
        (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (‖unitCircleLogDeriv z (Complex.polarCoord.symm (r, t - Real.pi))‖ * r)) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖unitCircleLogDeriv z' ((-r : ℝ) : ℂ)‖ * |-r|) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [polarCoord_symm_sub_pi r t, unitCircleLogDeriv_mul_unit_norm z hu (-r),
        abs_neg, abs_of_pos hr.1]
    rw [hrew]
    have hcomp := (Measure.measurePreserving_neg volume).setLIntegral_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun s : ℝ ↦ ENNReal.ofReal (‖unitCircleLogDeriv z' (s : ℂ)‖ * |s|)) (Set.Ioo (0 : ℝ) 1)
    rwa [Set.image_neg_Ioo, neg_zero] at hcomp
  rw [hpos, hneg, add_comm, ← lintegral_union measurableSet_Ioo
    (Set.disjoint_left.mpr fun r h1 h2 ↦ by linarith [h1.2, h2.1])]
  exact setLIntegral_congr ae_eq_Icc_neg_one_one

/-- Newman's disk area bound: for any `1 ≤ n` and any poles `z : Fin n → ℂ` on
the unit circle,
`ENNReal.ofReal (Real.pi / 192) < ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖g_n(w)‖`. -/
theorem newman_disk_area_bound {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    ENNReal.ofReal (Real.pi / 192) <
      ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖unitCircleLogDeriv z w‖ := by
  let F : ℂ → ℝ≥0∞ :=
    (Metric.ball (0 : ℂ) 1).indicator fun w ↦ ENNReal.ofReal ‖unitCircleLogDeriv z w‖
  let G : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖unitCircleLogDeriv z (Complex.polarCoord.symm p)‖ * p.1)
  have hG_meas : Measurable G := by
    have hsymm : Continuous Complex.polarCoord.symm := by
      rw [funext Complex.polarCoord_symm_apply]; fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((measurable_unitCircleLogDeriv_complex z).comp hsymm.measurable).norm.mul measurable_fst)
  have hpolar : ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖unitCircleLogDeriv z w‖ =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
    rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm F]
    have htarget : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) := rfl
    rw [htarget]
    have hrew : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator G p := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      by_cases hp1 : p.1 < 1
      · have hmem2 : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
          ⟨⟨hp.1, hp1⟩, hp.2⟩
        dsimp only [F, G]
        rw [Set.indicator_of_mem (by rw [mem_ball_zero_iff, hnorm]; exact hp1),
          Set.indicator_of_mem hmem2, smul_eq_mul,
          ← ENNReal.ofReal_mul hp.1.le, mul_comm]
      · have hnot2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
          fun h ↦ hp1 h.1.2
        dsimp only [F]
        rw [Set.indicator_of_notMem (by rw [mem_ball_zero_iff, hnorm]; exact hp1), smul_zero,
          Set.indicator_of_notMem hnot2]
    rw [hrew, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.indicator_indicator, Set.inter_eq_right.mpr
        (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)]
  let H : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r in Set.Ioo (0 : ℝ) 1, G (r, t)
  have hH_meas : Measurable H := by
    have heq : (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ G (r, p.2)) p.1) =
        (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)).indicator G := by
      ext p; by_cases hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hp]
    have hind_meas : Measurable
        (fun p : ℝ × ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ G (r, p.2)) p.1) :=
      heq ▸ hG_meas.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
    have hrew : H = fun t ↦ ∫⁻ r, (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ G (r, t)) r := by
      ext t; rw [lintegral_indicator measurableSet_Ioo]
    rw [hrew]; exact hind_meas.lintegral_prod_left'
  have hfubini : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, G p =
      ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, H t := by
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod,
      lintegral_prod_symm _
        (hG_meas.indicator (measurableSet_Ioo.prod measurableSet_Ioo)).aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem ht]; dsimp only [H]; rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hr, ht]
    · rw [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_iff' ?_).mpr (Filter.Eventually.of_forall fun r ↦ ?_)
      · exact ((hG_meas.indicator (measurableSet_Ioo.prod measurableSet_Ioo)).comp
          (measurable_id.prodMk measurable_const)).aemeasurable
      · simp [ht]
  have hsplit_pi : ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, H t =
      ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, (H t + H (t - Real.pi)) := by
    rw [← setLIntegral_congr (ae_eq_Ioo_union_Ioo (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
      lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]), add_comm]
    have hshift : ∫⁻ t in Set.Ioo (-Real.pi) 0, H t =
        ∫⁻ t in Set.Ioo (0 : ℝ) Real.pi, H (t - Real.pi) := by
      have hcomp := (measurePreserving_sub_right volume Real.pi).setLIntegral_comp_emb
        (measurableEmbedding_addRight (-Real.pi)) H (Set.Ioo (0 : ℝ) Real.pi)
      rw [Set.image_sub_const_Ioo, zero_sub, sub_self] at hcomp
      exact hcomp.symm
    rw [hshift, ← lintegral_add_left hH_meas]
  rw [hpolar, hfubini, hsplit_pi]
  have hconst_pi : ENNReal.ofReal (Real.pi / 192) =
      ∫⁻ _ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (1 / 192 : ℝ) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 192)]
    ring_nf
  rw [hconst_pi]
  refine setLIntegral_strict_mono measurableSet_Ioo
    (by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
    (hH_meas.add (hH_meas.comp (measurable_id.sub measurable_const)))
    (by rw [← hconst_pi]; exact ENNReal.ofReal_ne_top) ?_
  refine Filter.Eventually.of_forall fun t _ ↦ ?_
  dsimp only [H, G]; rw [radial_sum_eq_Icc_lintegral z t]
  have hz' : ∀ k, ‖((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I)⁻¹ * z k‖ = 1 := fun k ↦ by
    rw [norm_mul, norm_inv, norm_cos_add_sin_mul_I t, inv_one, one_mul, hz k]
  exact (newman_interval_lintegral_gt hn hz').1

end NewmanCorollaries

section Sharpness

private lemma norm_extremalLogDeriv_ofReal (n : ℕ) (x : ℝ) :
    ‖extremalLogDeriv n (x : ℂ)‖ =
      (n : ℝ) * |x| ^ (n - 1) / Real.sqrt (|x| ^ (2 * n) + 1) := by
  rw [extremalLogDeriv_def, norm_div, norm_mul, Complex.norm_natCast, norm_pow,
    Complex.norm_real, Real.norm_eq_abs]
  congr 1; rw [Complex.norm_def, Complex.normSq_apply]; congr 1
  rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, mul_one, ← sq, ← pow_mul,
    Nat.mul_comm n 2, Even.pow_abs (even_two_mul n)]

private lemma norm_extremalLogDeriv_rpow (n : ℕ) (p : ℝ) (x : ℝ) :
    ‖extremalLogDeriv n (x : ℂ)‖ ^ p =
      ((n : ℝ) * |x| ^ (n - 1)) ^ p / (|x| ^ (2 * n) + 1) ^ (p / 2) := by
  rw [norm_extremalLogDeriv_ofReal n x,
    Real.div_rpow (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (abs_nonneg x) _))
      (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (add_nonneg (pow_nonneg (abs_nonneg x) _) zero_le_one),
    one_div_mul_eq_div]

private lemma integrableOn_extremal_rhs {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ 2 * t ^ min (p - 1) 0 / (t ^ 2 + 1) ^ (p / 2))
      (Set.Ioo (0 : ℝ) 1) := by
  have hneg1 : -1 < min (p - 1) 0 := lt_min (by linarith) (by norm_num)
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hneg1).const_mul 2).mono'
    ((measurable_const.mul (measurable_id.pow_const _)).div
      (((measurable_id.pow_const 2).add measurable_const).pow_const (p / 2))).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hden_ge : 1 ≤ (t ^ 2 + 1) ^ (p / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg t]) (by positivity)
  have hnum_nonneg : 0 ≤ 2 * t ^ min (p - 1) 0 :=
    mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _)
  rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (zero_le_one.trans hden_ge))]
  exact div_le_self hnum_nonneg hden_ge

private lemma extremal_sub_identity {n : ℕ} (hn : 1 ≤ n) (p : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((n : ℝ)⁻¹ * t ^ ((n : ℝ)⁻¹ - 1)) *
        (((n : ℝ) * (t ^ (n : ℝ)⁻¹) ^ (n - 1)) ^ p /
          ((t ^ (n : ℝ)⁻¹) ^ (2 * n) + 1) ^ (p / 2)) =
      (n : ℝ) ^ (p - 1) * (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := ht.1
  have hx_pow_2n : (t ^ (n : ℝ)⁻¹) ^ (2 * n) = t ^ 2 := by
    rw [pow_mul', ← Real.rpow_natCast (t ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul ht_pos.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have hx_pow_n1 : (t ^ (n : ℝ)⁻¹) ^ (n - 1) = t ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    rw [← Real.rpow_natCast (t ^ (n : ℝ)⁻¹) (n - 1), ← Real.rpow_mul ht_pos.le,
      Nat.cast_sub hn, Nat.cast_one, inv_mul_eq_div]
  rw [hx_pow_2n, hx_pow_n1, Real.mul_rpow hn_pos.le (Real.rpow_nonneg ht_pos.le _),
    ← Real.rpow_mul ht_pos.le]
  have hn_factor : (n : ℝ)⁻¹ * (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
  have ht_exp : ((n : ℝ)⁻¹ - 1) + ((n : ℝ) - 1) / (n : ℝ) * p =
      (p - 1) * (1 - 1 / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have ht_factor : t ^ ((n : ℝ)⁻¹ - 1) * t ^ (((n : ℝ) - 1) / (n : ℝ) * p) =
      t ^ ((p - 1) * (1 - 1 / (n : ℝ))) := by rw [← Real.rpow_add ht_pos, ht_exp]
  calc ((n : ℝ)⁻¹ * t ^ ((n : ℝ)⁻¹ - 1)) *
        ((n : ℝ) ^ p * t ^ (((n : ℝ) - 1) / (n : ℝ) * p) / (t ^ 2 + 1) ^ (p / 2))
      = ((n : ℝ)⁻¹ * (n : ℝ) ^ p) *
          ((t ^ ((n : ℝ)⁻¹ - 1) * t ^ (((n : ℝ) - 1) / (n : ℝ) * p)) /
            (t ^ 2 + 1) ^ (p / 2)) := by ring
    _ = (n : ℝ) ^ (p - 1) * (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2)) := by
        rw [hn_factor, ht_factor]

private lemma continuousOn_extremal_integrand (n : ℕ) {p : ℝ} (hp : 0 < p) (s : Set ℝ) :
    ContinuousOn (fun x : ℝ ↦ ((n : ℝ) * |x| ^ (n - 1)) ^ p / (|x| ^ (2 * n) + 1) ^ (p / 2)) s := by
  refine ContinuousOn.div ?_ ?_ fun y _ ↦ ?_
  · exact (continuous_const.mul (continuous_abs.pow (n - 1))).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hp.le
  · exact ((continuous_abs.pow (2 * n)).add continuous_const).continuousOn.rpow_const
      fun y _ ↦ Or.inl (add_pos_of_nonneg_of_pos (pow_nonneg (abs_nonneg y) _) zero_lt_one).ne'
  · exact (Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (pow_nonneg (abs_nonneg y) _) zero_lt_one) (p / 2)).ne'

private lemma min_sub_one_zero_le_mul {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    min (p - 1) 0 ≤ (p - 1) * (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n_nonneg : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn))
  have h1n_le_one : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [show 0 < 1 / (n : ℝ) by positivity]
  rcases le_or_gt (p - 1) 0 with hp1 | hp1
  · rw [min_eq_left hp1]; nlinarith
  · rw [min_eq_right hp1.le]; exact mul_nonneg hp1.le h1n_nonneg

/-- Sharpness of Theorem 1 (`main.tex` lines 155–160): for `1 ≤ n` and `0 < p`,
`∫ x in [-1, 1], ‖extremalLogDeriv n x‖ ^ p ≤`
`(∫ t in [0, 1], 2 * t ^ min (p - 1) 0 / (t ^ 2 + 1) ^ (p / 2)) * n ^ (p - 1)`. -/
theorem extremal_lp_upper_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖extremalLogDeriv n (x : ℂ)‖ ^ p ≤
      (∫ t in Set.Icc (0 : ℝ) 1, 2 * t ^ min (p - 1) 0 / (t ^ 2 + 1) ^ (p / 2)) *
        (n : ℝ) ^ (p - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set g : ℝ → ℝ := fun x ↦ ((n : ℝ) * |x| ^ (n - 1)) ^ p / (|x| ^ (2 * n) + 1) ^ (p / 2)
  simp_rw [norm_extremalLogDeriv_rpow n p]
  have hsymm : ∫ x in Set.Icc (-1 : ℝ) 1, g x = 2 * ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
    rw [← setIntegral_congr_set ae_eq_Icc_neg_one_one,
      setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo
        ((continuousOn_extremal_integrand n hp (Set.Icc (-1 : ℝ) 0)).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self)
        ((continuousOn_extremal_integrand n hp (Set.Icc (0 : ℝ) 1)).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self),
      two_mul (∫ x in Set.Ioo (0 : ℝ) 1, g x)]
    congr 1
    have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ioo (-1 : ℝ) 0)
    have hpreimage : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpreimage] at hcomp; rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp only [g, abs_neg]
  set φ : ℝ → ℝ := fun t ↦ t ^ (n : ℝ)⁻¹
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ]; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos ht0 _, Real.rpow_lt_one ht0.le ht1 (by positivity)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨x ^ n, ⟨pow_pos hx0 n, pow_lt_one₀ hx0.le hx1 (by omega)⟩, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hpow := congrArg (fun u : ℝ ↦ u ^ n) heq; dsimp only [φ] at hpow
    rw [← Real.rpow_natCast (t₁ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul ht₁.1.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (t₂ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul ht₂.1.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hsub_int : ∫ x in Set.Ioo (0 : ℝ) 1, g x =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (n : ℝ) ^ (p - 1) * (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2)) := by
    calc ∫ x in Set.Ioo (0 : ℝ) 1, g x
        = ∫ x in φ '' Set.Ioo (0 : ℝ) 1, g x := by rw [himg]
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, |(n : ℝ)⁻¹ * t ^ ((n : ℝ)⁻¹ - 1)| • g (φ t) :=
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
            (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt) hinj g
      _ = ∫ t in Set.Ioo (0 : ℝ) 1,
            (n : ℝ) ^ (p - 1) *
              (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [smul_eq_mul, abs_of_pos (mul_pos (inv_pos.mpr hn_pos) (Real.rpow_pos_of_pos ht.1 _))]
          dsimp only [g, φ]; rw [abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
          exact extremal_sub_identity hn p ht
  rw [hsymm, hsub_int, integral_const_mul, ← mul_assoc, mul_comm 2 ((n : ℝ) ^ (p - 1)), mul_assoc,
    mul_comm ((n : ℝ) ^ (p - 1)), ← integral_const_mul, integral_Icc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le (p - 1))
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      2 * (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2)) ≤
        2 * t ^ min (p - 1) 0 / (t ^ 2 + 1) ^ (p / 2) := by
    intro t ht
    have hrpow_le : t ^ ((p - 1) * (1 - 1 / (n : ℝ))) ≤ t ^ min (p - 1) 0 :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (min_sub_one_zero_le_mul hn p)
    calc 2 * (t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2))
        = 2 * t ^ ((p - 1) * (1 - 1 / (n : ℝ))) / (t ^ 2 + 1) ^ (p / 2) := by ring
      _ ≤ 2 * t ^ min (p - 1) 0 / (t ^ 2 + 1) ^ (p / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le zero_le_two)
            (Real.rpow_nonneg (by positivity) _)
  refine setIntegral_mono_on ?_ (integrableOn_extremal_rhs hp) measurableSet_Ioo hpt
  refine (integrableOn_extremal_rhs hp).mono'
    (measurable_const.mul ((measurable_id.pow_const _).div
      (((measurable_id.pow_const 2).add measurable_const).pow_const (p / 2)))).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg zero_le_two
    (div_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by positivity) _)))]
  exact hpt t ht

end Sharpness

end Papers.arxiv_2209_06689
