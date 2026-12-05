module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.BesselAsymp

import Papers.arxiv_2204_09306.BranchZeros
import Papers.arxiv_2204_09306.LambertWInversion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Large-Order $\nu$-Zeros of Purely Imaginary-Order Bessel Functions

Existence, branch uniqueness, simplicity, parity symmetry, three-term Lambert $W$ asymptotic
approximations, $o(m_\pm^{-5})$ remainder decay, leading logarithmic asymptotics
$\nu_n \sim m_\pm / \log(\lambda m_\pm) \sim \pi n / \log n$, and infinite positive real zero
sets for the purely imaginary-order Bessel functions $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$,
and $G_{i\nu}(x)$ at every fixed positive argument $x > 0$.

## Main declarations

* `Papers.arxiv_2204_09306.tendsto_lambertW_two_term_asymptotic`,
  `Papers.arxiv_2204_09306.tendsto_inv_lambertW_asymptotic`: two-term and reciprocal asymptotic
  expansions of the principal Lambert $W$ branch at $+\infty$.
* `Papers.arxiv_2204_09306.besselLImag_branch_zeros`,
  `Papers.arxiv_2204_09306.besselLImag_infinite_pos_zeros`,
  `Papers.arxiv_2204_09306.besselI_re_branch_zero_deriv_ne_zero`: branch zero sequence, odd
  parity, simplicity, three-term expansion , leading asymptotics , and
  infinite positive zero set for $L_{i\nu}(x)$.
* `Papers.arxiv_2204_09306.besselKImag_branch_zeros`,
  `Papers.arxiv_2204_09306.besselKImagConn_branch_zeros`,
  `Papers.arxiv_2204_09306.besselKImag_infinite_pos_zeros`,
  `Papers.arxiv_2204_09306.besselI_im_branch_zero_deriv_ne_zero`: branch zero sequence, even
  parity, simplicity, three-term expansion , leading asymptotics , and
  infinite positive zero set for Schläfli's $K_{i\nu}(x)$ and its connection-formula form.
* `Papers.arxiv_2204_09306.besselFImag_branch_zeros`,
  `Papers.arxiv_2204_09306.besselFImag_infinite_pos_zeros`,
  `Papers.arxiv_2204_09306.besselJ_re_branch_zero_deriv_ne_zero`: branch zero sequence, even
  parity, simplicity, three-term expansion , leading asymptotics , and
  infinite positive zero set for $F_{i\nu}(x)$.
* `Papers.arxiv_2204_09306.besselGImag_branch_zeros`,
  `Papers.arxiv_2204_09306.besselGImag_infinite_pos_zeros`,
  `Papers.arxiv_2204_09306.besselJ_im_branch_zero_deriv_ne_zero`: branch zero sequence, even
  parity, simplicity, three-term expansion , leading asymptotics , and
  infinite positive zero set for $G_{i\nu}(x)$.
* `Papers.arxiv_2204_09306.besselLImag_zeros_at_one`,
  `Papers.arxiv_2204_09306.besselKImag_zeros_at_one`,
  `Papers.arxiv_2204_09306.besselFImag_zeros_at_one`,
  `Papers.arxiv_2204_09306.besselGImag_zeros_at_one`: joint intended-domain witnesses at $x = 1$.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Abstract and Section 1 (lines 47, 96–99): infinite simple real $\nu$-zeros and
    $\nu_n \sim \pi n / \log n$ for $L_{i\nu}$, $K_{i\nu}$, $F_{i\nu}$, and $G_{i\nu}$.
  - Section 2.1 (, , , and lines 237–240):
    `tendsto_lambertW_two_term_asymptotic`, `tendsto_inv_lambertW_asymptotic`,
    `besselLImag_branch_zeros`, `besselKImag_branch_zeros`, `besselKImagConn_branch_zeros`.
  - Section 3: `besselFImag_branch_zeros`,
    `besselGImag_branch_zeros`.
  - Section 4 (`x = 1` setting of Tables 1–2): `besselLImag_zeros_at_one`,
    `besselKImag_zeros_at_one`, `besselFImag_zeros_at_one`, `besselGImag_zeros_at_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Lambert $W$ asymptotic refinements and elementary decay estimates -/

private lemma tendsto_lambertW_log_ratio :
    Tendsto (fun z : ℝ ↦ Real.log (Real.lambertW z) / Real.log (Real.log z)) atTop (𝓝 1) := by
  have hlogW_div :
      Tendsto (fun z : ℝ ↦ Real.log (Real.lambertW z / Real.log z)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp Real.tendsto_lambertW_div_log_atTop
  have hloglog : Tendsto (fun z : ℝ ↦ Real.log (Real.log z)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h1 :
      Tendsto (fun z : ℝ ↦ 1 + Real.log (Real.lambertW z / Real.log z) / Real.log (Real.log z))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlogW_div.div_atTop hloglog)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.eventually_gt_atTop 1)] with z hz1 hlog1
  have hz_pos : 0 < z := zero_lt_one.trans hz1
  have hW_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
  have hlog_pos : 0 < Real.log z := zero_lt_one.trans hlog1
  have hloglog_pos : 0 < Real.log (Real.log z) := Real.log_pos hlog1
  rw [Real.log_div hW_pos.ne' hlog_pos.ne']
  field_simp [hloglog_pos.ne']
  ring

/-- Two-term asymptotic expansion for the principal Lambert $W$ branch as $z \to +\infty$:
`(W_0(z) - (log z - log (log z))) / (log (log z) / log z) → 1`. -/
theorem tendsto_lambertW_two_term_asymptotic :
    Tendsto
      (fun z : ℝ ↦
        (Real.lambertW z - (Real.log z - Real.log (Real.log z))) /
          (Real.log (Real.log z) / Real.log z))
      atTop (𝓝 1) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hlog := h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
    convert hlog.neg using 1
    ring
  have hslope : Tendsto (fun s : ℝ ↦ -Real.log (1 - s) / s) (𝓝[≠] 0) (𝓝 1) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
    rw [slope_def_field]
    simp [sub_zero, Real.log_one, div_eq_inv_mul]
  let t : ℝ → ℝ := fun z ↦ Real.log (Real.lambertW z) / Real.log z
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 - Real.lambertW z / Real.log z) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_lambertW_div_log_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with z hz1 hlog1
    have hlog_pos : 0 < Real.log z := zero_lt_one.trans hlog1
    have hadd := Real.lambertW_add_log_eq_log (zero_lt_one.trans hz1)
    dsimp only [t]
    field_simp [hlog_pos.ne']
    linarith
  have ht_ne : ∀ᶠ z : ℝ in atTop, t z ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1,
      tendsto_lambertW_log_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with z hz1 hlog1 hq
    have hlog_pos : 0 < Real.log z := zero_lt_one.trans hlog1
    have hloglog_pos : 0 < Real.log (Real.log z) := Real.log_pos hlog1
    have hW_gt : 1 < Real.lambertW z := by
      have hlogW_pos : 0 < Real.log (Real.lambertW z) := by
        have hmul : (0 : ℝ) < (Real.log (Real.lambertW z) / Real.log (Real.log z)) *
            Real.log (Real.log z) := mul_pos (by linarith [mem_Ioi.mp hq]) hloglog_pos
        rwa [div_mul_cancel₀ _ hloglog_pos.ne'] at hmul
      by_contra hle
      push Not at hle
      have hposW : 0 < Real.lambertW z := Real.lambertW_pos (zero_lt_one.trans hz1)
      linarith [Real.log_nonpos hposW.le hle]
    exact (div_pos (Real.log_pos hW_gt) hlog_pos).ne'
  have hcomp : Tendsto (fun z : ℝ ↦ (-Real.log (1 - t z) / t z) *
      (Real.log (Real.lambertW z) / Real.log (Real.log z))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_one] using
      (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_lim ht_ne)).mul
        tendsto_lambertW_log_ratio
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1, ht_ne] with z hz1 hlog1 htz
  have hz_pos : 0 < z := zero_lt_one.trans hz1
  have hW_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
  have hlog_pos : 0 < Real.log z := zero_lt_one.trans hlog1
  have hloglog_pos : 0 < Real.log (Real.log z) := Real.log_pos hlog1
  have hlogW_ne : Real.log (Real.lambertW z) ≠ 0 := fun h ↦ htz (by simp [t, h])
  have hadd := Real.lambertW_add_log_eq_log hz_pos
  have h1mt : 1 - t z = Real.lambertW z / Real.log z := by
    dsimp only [t]; field_simp [hlog_pos.ne']; linarith
  have hsub : Real.lambertW z - (Real.log z - Real.log (Real.log z)) =
      -Real.log (1 - t z) := by
    rw [h1mt, Real.log_div hW_pos.ne' hlog_pos.ne']; linarith
  rw [hsub]
  dsimp only [t]
  field_simp [hlog_pos.ne', hloglog_pos.ne', hlogW_ne]

/-- Reciprocal asymptotic expansion for the principal Lambert $W$ branch as $z \to +\infty$:
`((W_0(z))⁻¹ - (log z)⁻¹) / ((log z)⁻¹ * (log (log z) / log z)) → 1`. -/
theorem tendsto_inv_lambertW_asymptotic :
    Tendsto
      (fun z : ℝ ↦
        ((Real.lambertW z)⁻¹ - (Real.log z)⁻¹) /
          ((Real.log z)⁻¹ * (Real.log (Real.log z) / Real.log z)))
      atTop (𝓝 1) := by
  have hprod :
      Tendsto
        (fun z : ℝ ↦
          (Real.log (Real.lambertW z) / Real.log (Real.log z)) *
            (Real.lambertW z / Real.log z)⁻¹)
        atTop (𝓝 1) := by
    simpa only [inv_one, mul_one] using
      tendsto_lambertW_log_ratio.mul (Real.tendsto_lambertW_div_log_atTop.inv₀ one_ne_zero)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with z hz1 hlog1
  have hz_pos : 0 < z := zero_lt_one.trans hz1
  have hW_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
  have hlog_pos : 0 < Real.log z := zero_lt_one.trans hlog1
  have hloglog_pos : 0 < Real.log (Real.log z) := Real.log_pos hlog1
  have hadd := Real.lambertW_add_log_eq_log hz_pos
  have hnum : Real.log z - Real.lambertW z = Real.log (Real.lambertW z) := by linarith
  field_simp [hW_pos.ne', hlog_pos.ne', hloglog_pos.ne']
  rw [← hnum]

private lemma tendsto_log_pow_six_div_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ ↦ (Real.log (c * m)) ^ 6 / m ^ 2) atTop (𝓝 0) := by
  let K : ℝ := 4 ^ 6 * c * Real.sqrt c
  have hK_lim : Tendsto (fun m : ℝ ↦ K * (Real.sqrt m)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  refine squeeze_zero' ?_ ?_ hK_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact div_nonneg (pow_nonneg (sq_nonneg _) 3 |>.trans_eq (by ring)) (sq_nonneg m)
  · filter_upwards [eventually_ge_atTop (max 1 c⁻¹)] with m hm
    have hm1 : 1 ≤ m := (le_max_left 1 c⁻¹).trans hm
    have hm_pos : 0 < m := by linarith
    have hcm1 : 1 ≤ c * m := by
      have hcinv : c⁻¹ ≤ m := (le_max_right 1 c⁻¹).trans hm
      rwa [← div_le_iff₀' hc, one_div]
    let u : ℝ := Real.sqrt (Real.sqrt (c * m))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hu4 : u ^ 4 = c * m := by
      calc u ^ 4 = ((u ^ 2) ^ 2) := by ring
        _ = (Real.sqrt (c * m)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = c * m := Real.sq_sqrt (by positivity)
    have hlog_le : Real.log (c * m) ≤ 4 * u := by
      have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have hcm_eq : Real.log (c * m) = 4 * Real.log u := by rw [← hu4, Real.log_pow]; ring
      linarith
    have hlog_nn : 0 ≤ Real.log (c * m) := Real.log_nonneg hcm1
    have hpow6 : (Real.log (c * m)) ^ 6 ≤ 4 ^ 6 * (c * m * Real.sqrt (c * m)) := by
      calc (Real.log (c * m)) ^ 6 ≤ (4 * u) ^ 6 := pow_le_pow_left₀ hlog_nn hlog_le 6
        _ = 4 ^ 6 * (u ^ 4 * u ^ 2) := by ring
        _ = 4 ^ 6 * (c * m * Real.sqrt (c * m)) := by
          rw [hu4, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsqrt_prod : Real.sqrt (c * m) = Real.sqrt c * Real.sqrt m := Real.sqrt_mul hc.le m
    have hsqrt_inv : Real.sqrt m / m = (Real.sqrt m)⁻¹ := by
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
      nth_rw 2 [← Real.mul_self_sqrt hm_pos.le]
      field_simp [hsm.ne']
    calc (Real.log (c * m)) ^ 6 / m ^ 2
        ≤ (4 ^ 6 * (c * m * Real.sqrt (c * m))) / m ^ 2 :=
          div_le_div_of_nonneg_right hpow6 (sq_nonneg m)
      _ = 4 ^ 6 * c * (Real.sqrt c * (Real.sqrt m / m)) := by
          rw [hsqrt_prod]; field_simp [hm_pos.ne']
      _ = K * (Real.sqrt m)⁻¹ := by rw [hsqrt_inv]; dsimp only [K]; ring

private lemma tendsto_of_pow_five_mul_tendsto_zero {m g : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hmg : Tendsto (fun n : ℕ ↦ m n ^ 5 * g n) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (m n ^ 5 * g n) / m n ^ 5) atTop (𝓝 0) :=
    hmg.div_atTop ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp hm)
  refine hdiv.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have hm_ne : m n ^ 5 ≠ 0 := pow_ne_zero 5 hn.ne'
  field_simp [hm_ne]

/-! ### Derivative simplicity transfer and unified branch-zero post-processor -/

private lemma deriv_ne_zero_of_mul_eq {g w f : ℝ → ℝ} {ν : ℝ}
    (hgw : g =ᶠ[𝓝 ν] fun t ↦ w t * f t) (hw : DifferentiableAt ℝ w ν)
    (hf : DifferentiableAt ℝ f ν) (hf0 : f ν = 0) (hg' : deriv g ν ≠ 0) :
    deriv f ν ≠ 0 := by
  have hmul : HasDerivAt (fun t ↦ w t * f t) (deriv w ν * f ν + w ν * deriv f ν) ν :=
    hw.hasDerivAt.mul hf.hasDerivAt
  rw [hf0, mul_zero, zero_add] at hmul
  have hderiv_eq : deriv g ν = w ν * deriv f ν :=
    (hmul.congr_of_eventuallyEq hgw).deriv
  intro hf'
  rw [hf', mul_zero] at hderiv_eq
  exact hg' hderiv_eq

private lemma deriv_ne_zero_neg_of_even {f : ℝ → ℝ} {ν : ℝ}
    (heven : ∀ t, f (-t) = f t) (hf : DifferentiableAt ℝ f ν) (hd : deriv f ν ≠ 0) :
    deriv f (-ν) ≠ 0 := by
  have hf_neg : HasDerivAt f (deriv f ν) (-(-ν)) := by
    rw [neg_neg]; exact hf.hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (-t)) (deriv f ν * (-1)) (-ν) :=
    hf_neg.comp (-ν) (hasDerivAt_neg (-ν))
  have heq : (fun t ↦ f (-t)) = f := funext heven
  rw [heq] at hcomp
  rw [hcomp.deriv]
  exact mul_ne_zero hd (by norm_num)

private lemma deriv_ne_zero_neg_of_odd {f : ℝ → ℝ} {ν : ℝ}
    (hodd : ∀ t, f (-t) = -f t) (hf : DifferentiableAt ℝ f ν) (hd : deriv f ν ≠ 0) :
    deriv f (-ν) ≠ 0 := by
  have hf_neg : HasDerivAt f (deriv f ν) (-(-ν)) := by
    rw [neg_neg]; exact hf.hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ -f (-t)) (-(deriv f ν * (-1))) (-ν) :=
    (hf_neg.comp (-ν) (hasDerivAt_neg (-ν))).neg
  have heq : (fun t ↦ -f (-t)) = f := funext fun t ↦ by rw [hodd, neg_neg]
  rw [heq] at hcomp
  rw [hcomp.deriv]
  simpa using hd

private lemma differentiableAt_normFactor {ν : ℝ} (hν : 0 < ν) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Real.sqrt (2 * Real.pi * t) / Real.exp (Real.pi * t / 2)) ν :=
  ((differentiableAt_id.const_mul (2 * Real.pi)).sqrt (by positivity)).div
    ((Real.differentiable_exp.comp ((differentiable_id.const_mul Real.pi).div_const 2)) ν)
    (Real.exp_pos _).ne'

private lemma differentiableAt_sinhPiFactor {ν : ℝ} (hν : 0 < ν) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ (Real.sinh (Real.pi * t) / Real.pi) *
        (Real.sqrt (2 * Real.pi * t) / Real.exp (Real.pi * t / 2))) ν :=
  (((Real.differentiable_sinh.comp (differentiable_id.const_mul Real.pi)).div_const Real.pi) ν).mul
    (differentiableAt_normFactor hν)

private lemma branch_zeros_of_norm {x s : ℝ} {a : ℕ → ℝ} {g f w : ℝ → ℝ} (hx : 0 < x)
    (hnorm_eq : ∀ ν : ℝ, 0 < ν → (g ν = 0 ↔ f ν = 0))
    (hgw : ∀ ν : ℝ, 0 < ν → g =ᶠ[𝓝 ν] fun t ↦ w t * f t)
    (hw_diff : ∀ ν : ℝ, 0 < ν → DifferentiableAt ℝ w ν)
    (hf_diff : ∀ ν : ℝ, 0 < ν → DifferentiableAt ℝ f ν)
    (hbranch : ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ ≤ n →
      (∃! ν : ℝ, x / 2 < ν ∧
        |phaseFn ν x - (((n : ℝ) + s) * Real.pi + Real.pi / 4)| < Real.pi / 2 ∧ g ν = 0) ∧
      (∀ ν : ℝ, x / 2 < ν →
        |phaseFn ν x - (((n : ℝ) + s) * Real.pi + Real.pi / 4)| < Real.pi / 2 → g ν = 0 →
        deriv g ν ≠ 0 ∧
          |ν - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
              x (((n : ℝ) + s) * Real.pi)| ≤
            C / (asympBaseXi x (((n : ℝ) + s) * Real.pi) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (((n : ℝ) + s) * Real.pi)))))) :
    let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + s) * Real.pi
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (m n + Real.pi / 4)| < Real.pi / 2 ∧
        f (ν n) = 0 ∧
        deriv f (ν n) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' →
          |phaseFn ν' x - (m n + Real.pi / 4)| < Real.pi / 2 → f ν' = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
            x (m n)| ≤
          C / (asympBaseXi x (m n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (m n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
            x (m n)| ≤
          C * (Real.log (phaseParam x * m n)) ^ 6 / m n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          m n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
              x (m n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (m n / Real.log (phaseParam x * m n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  classical
  dsimp only
  let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + s) * Real.pi
  obtain ⟨N₀, C, hC, hEx⟩ := hbranch
  have hm_atTop : Tendsto m atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
  obtain ⟨N_exp, hN_exp⟩ :=
    (hm_atTop.eventually_ge_atTop (Real.exp 1 / phaseParam x)).exists_forall_of_atTop
  let N₁ : ℕ := max N₀ (max 1 N_exp)
  have hN₀₁ : N₀ ≤ N₁ := le_max_left _ _
  have hN_exp₁ : N_exp ≤ N₁ := (le_max_right _ _).trans (le_max_right _ _)
  let ν : ℕ → ℝ := fun n ↦ if hn : N₁ ≤ n then (hEx n (hN₀₁.trans hn)).1.choose else 0
  have hprop : ∀ n : ℕ, N₁ ≤ n →
      x / 2 < ν n ∧
      |phaseFn (ν n) x - (m n + Real.pi / 4)| < Real.pi / 2 ∧
      f (ν n) = 0 ∧
      deriv f (ν n) ≠ 0 ∧
      (∀ ν' : ℝ, x / 2 < ν' →
        |phaseFn ν' x - (m n + Real.pi / 4)| < Real.pi / 2 → f ν' = 0 → ν' = ν n) ∧
      |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a) x (m n)| ≤
        C / (asympBaseXi x (m n) ^ 7 *
          (1 + Real.log (phaseParam x * asympBaseXi x (m n)))) ∧
      |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a) x (m n)| ≤
        C * (Real.log (phaseParam x * m n)) ^ 6 / m n ^ 7 := by
    intro n hn
    have hEx_n := hEx n (hN₀₁.trans hn)
    have hspec := hEx_n.1.choose_spec
    have hν_eq : ν n = hEx_n.1.choose := dite_eq_left hn
    rw [← hν_eq] at hspec
    obtain ⟨hν_x2, hν_ph, hg0⟩ := hspec.1
    have hν_pos : 0 < ν n := lt_trans (half_pos hx) hν_x2
    have hf0 : f (ν n) = 0 := (hnorm_eq (ν n) hν_pos).mp hg0
    obtain ⟨hg', hxi_bd⟩ := hEx_n.2 (ν n) hν_x2 hν_ph hg0
    have hf' : deriv f (ν n) ≠ 0 :=
      deriv_ne_zero_of_mul_eq (hgw (ν n) hν_pos) (hw_diff (ν n) hν_pos) (hf_diff (ν n) hν_pos)
        hf0 hg'
    have huniq : ∀ ν' : ℝ, x / 2 < ν' →
        |phaseFn ν' x - (m n + Real.pi / 4)| < Real.pi / 2 → f ν' = 0 → ν' = ν n := by
      intro ν' hν'x2 hν'ph hf'0
      have hg'0 : g ν' = 0 := (hnorm_eq ν' (lt_trans (half_pos hx) hν'x2)).mpr hf'0
      exact hspec.2 ν' ⟨hν'x2, hν'ph, hg'0⟩
    have hinv_le := inv_asympBaseXi_pow_seven_mul_le hx (hN_exp n (hN_exp₁.trans hn))
    have hlog_bd :
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a) x (m n)| ≤
          C * (Real.log (phaseParam x * m n)) ^ 6 / m n ^ 7 :=
      hxi_bd.trans (by
        rw [div_eq_mul_one_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hinv_le hC)
    exact ⟨hν_x2, hν_ph, hf0, hf', huniq, hxi_bd, hlog_bd⟩
  have hmono_seq : StrictMono (fun k : ℕ ↦ ν (N₁ + k)) := by
    intro j k hjk
    have hj1 : N₁ ≤ N₁ + j := Nat.le_add_right N₁ j
    have hk1 : N₁ ≤ N₁ + k := Nat.le_add_right N₁ k
    obtain ⟨hjx2, hjph, _⟩ := hprop (N₁ + j) hj1
    obtain ⟨hkx2, hkph, _⟩ := hprop (N₁ + k) hk1
    have hjp : ((N₁ + j : ℕ) : ℝ) + 1 ≤ ((N₁ + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N₁ + j + 1 ≤ N₁ + k)
    have hph_lt : phaseFn (ν (N₁ + j)) x < phaseFn (ν (N₁ + k)) x := by
      have h1 : phaseFn (ν (N₁ + j)) x < m (N₁ + j) + Real.pi / 4 + Real.pi / 2 := by
        linarith [(abs_lt.mp hjph).2]
      have h2 : m (N₁ + k) + Real.pi / 4 - Real.pi / 2 < phaseFn (ν (N₁ + k)) x := by
        linarith [(abs_lt.mp hkph).1]
      have hgap : m (N₁ + j) + Real.pi / 4 + Real.pi / 2 ≤
          m (N₁ + k) + Real.pi / 4 - Real.pi / 2 := by
        dsimp only [m]
        nlinarith [Real.pi_pos]
      linarith
    by_contra hle
    push Not at hle
    exact not_le_of_gt hph_lt ((strictMonoOn_phaseFn hx).monotoneOn hkx2 hjx2 hle)
  have hxi_ev : ∀ᶠ n : ℕ in atTop,
      |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a) x (m n)| ≤
        C / (asympBaseXi x (m n) ^ 7 *
          (1 + Real.log (phaseParam x * asympBaseXi x (m n)))) :=
    eventually_atTop.mpr ⟨N₁, fun n hn ↦ (hprop n hn).2.2.2.2.2.1⟩
  have hsub_zero := tendsto_sub_zeroAsympApprox3_of_xi_bound hx hm_atTop hxi_ev
  have hpow5_zero :
      Tendsto
        (fun n : ℕ ↦
          m n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
              x (m n)))
        atTop (𝓝 0) := by
    have hlim :
        Tendsto (fun n : ℕ ↦ C * ((Real.log (phaseParam x * m n)) ^ 6 / m n ^ 2))
          atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul
          ((tendsto_log_pow_six_div_sq_atTop (phaseParam_pos hx)).comp hm_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop N₁, hm_atTop.eventually_gt_atTop 0] with n hn hmn
    have hlog_bd := (hprop n hn).2.2.2.2.2.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hmn 5)]
    calc m n ^ 5 *
          |ν n - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a) x (m n)|
        ≤ m n ^ 5 * (C * (Real.log (phaseParam x * m n)) ^ 6 / m n ^ 7) := by gcongr
      _ = C * ((Real.log (phaseParam x * m n)) ^ 6 / m n ^ 2) := by
          field_simp [hmn.ne']
  exact ⟨N₁, C, hC, ν, hprop, hmono_seq, hpow5_zero,
    tendsto_div_asympBaseXi_div_log_of_asymp hx hm_atTop hsub_zero,
    tendsto_div_pi_mul_div_log_of_asymp s hx (by simpa [m] using hsub_zero)⟩

private lemma infinite_pos_zeros_of_branch {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    {N₀ : ℕ} {ν : ℕ → ℝ} (hpos : ∀ n : ℕ, N₀ ≤ n → x / 2 < ν n ∧ f (ν n) = 0)
    (hmono : StrictMono (fun k : ℕ ↦ ν (N₀ + k))) :
    Set.Infinite {t : ℝ | 0 < t ∧ f t = 0} := by
  have hinj : Function.Injective (fun k : ℕ ↦ ν (N₀ + k)) := hmono.injective
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro t ⟨k, rfl⟩
  obtain ⟨hx2, hf0⟩ := hpos (N₀ + k) (Nat.le_add_right N₀ k)
  exact ⟨lt_trans (half_pos hx) hx2, hf0⟩

/-! ### Branch zeros of $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, and $G_{i\nu}(x)$ -/

/-- Asymptotic branch-zero expansion  and leading asymptotics  for
$L_{i\nu}(x)$ at fixed argument $x > 0$: for all sufficiently large $n$, $L_{i\nu}(x)$ has a
unique simple zero $\nu_n > x/2$ in the branch $|\Phi(\nu, x) - (n + 1/2)\pi| < \pi/2$ (and a
corresponding simple zero at $-\nu_n$ by odd parity), satisfying the three-term Lambert $W$
approximation `zeroAsympApprox3` with $m_+ = (n + 1/4)\pi$ up to
$O((\xi^7(1 + \log(\lambda\xi)))^{-1})$ and $O((\log(\lambda m_+))^6 / m_+^7)$ errors,
$o(m_+^{-5})$ remainder, strict monotonicity in $n$, and
$\nu_n \sim m_+ / \log(\lambda m_+) \sim \pi n / \log n$. -/
theorem besselLImag_branch_zeros {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
        besselLImag (ν n) x = 0 ∧
        besselLImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselLImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselLImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' →
          |phaseFn ν' x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
          besselLImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)| ≤
          C / (asympBaseXi x (mPlus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mPlus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)| ≤
          C * (Real.log (phaseParam x * mPlus n)) ^ 6 / mPlus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          mPlus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mPlus n / Real.log (phaseParam x * mPlus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun k ↦ besselAsympCoeff k (x ^ 2 / 4)
  let w : ℝ → ℝ := fun ν ↦
    (Real.sinh (Real.pi * ν) / Real.pi) *
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2))
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselLNorm_asymp_bounds hx
  have hcos := existsUnique_branch_zero_of_cos_asymp hx a hR₀ hC₀
    (fun ν hν ↦ (hbd ν hν).1)
    (fun ν hν ↦ by dsimp only [a]; exact (hbd ν hν).2.1)
    (fun ν hν ↦ (hbd ν hν).2.2)
  have hcore := branch_zeros_of_norm (s := 1 / 4) (a := a) (g := besselLNorm x)
    (f := fun t ↦ besselLImag t x) (w := w) hx
    (fun ν hν ↦ besselLNorm_eq_zero_iff hν)
    (fun ν _ ↦ Eventually.of_forall fun t ↦ besselLNorm_def x t)
    (fun ν hν ↦ differentiableAt_sinhPiFactor hν)
    (fun ν hν ↦ (differentiableOn_besselLImag_order hx).differentiableAt (isOpen_Ioi.mem_nhds hν))
    (by
      obtain ⟨N₀, C, hC, hEx⟩ := hcos
      refine ⟨N₀, C, hC, fun n hn ↦ ?_⟩
      simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
        ((n : ℝ) + 1 / 2) * Real.pi by ring, mPlus_def n] using hEx n hn)
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := hcore
  refine ⟨N₀, C, hC, ν, fun n hn ↦ ?_, hmono, ?_, ?_, ?_⟩
  · obtain ⟨hx2, hph, hf0, hf', huniq, hxi_bd, hlog_bd⟩ := hprop n hn
    have hν_pos : 0 < ν n := lt_trans (half_pos hx) hx2
    have hf_diff : DifferentiableAt ℝ (fun t ↦ besselLImag t x) (ν n) :=
      (differentiableOn_besselLImag_order hx).differentiableAt (isOpen_Ioi.mem_nhds hν_pos)
    have hf_neg : besselLImag (-(ν n)) x = 0 := by rw [besselLImag_neg_left, hf0, neg_zero]
    have hf'_neg : deriv (fun t ↦ besselLImag t x) (-(ν n)) ≠ 0 :=
      deriv_ne_zero_neg_of_odd (fun t ↦ besselLImag_neg_left t x) hf_diff hf'
    refine ⟨hx2, ?_, hf0, hf_neg, hf', hf'_neg, ?_, ?_, ?_⟩
    · simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
        ((n : ℝ) + 1 / 2) * Real.pi by ring] using hph
    · intro ν' hν'x2 hν'ph hf'0
      exact huniq ν' hν'x2 (by
        simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
          ((n : ℝ) + 1 / 2) * Real.pi by ring] using hν'ph) hf'0
    · dsimp only [a] at hxi_bd
      simpa only [← mPlus_def n] using hxi_bd
    · dsimp only [a] at hlog_bd
      simpa only [← mPlus_def n] using hlog_bd
  · dsimp only [a] at hpow5
    simpa only [← mPlus_def] using hpow5
  · simpa only [← mPlus_def] using hxi
  · exact hpi

/-- Infinite positive $\nu$-zero set of $L_{i\nu}(x)$ for every $x > 0$. -/
theorem besselLImag_infinite_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Infinite {ν : ℝ | 0 < ν ∧ besselLImag ν x = 0} := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, _⟩ := besselLImag_branch_zeros hx
  exact infinite_pos_zeros_of_branch hx
    (fun n hn ↦ ⟨(hprop n hn).1, (hprop n hn).2.2.1⟩) hmono

/-- Simplicity transfer from `besselLImag ν x = 0` and `deriv (besselLImag · x) ν ≠ 0` to
`(Complex.besselI (I * ν) x).re` for `0 < ν` and `0 < x`. -/
theorem besselI_re_branch_zero_deriv_ne_zero {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν)
    (hf0 : besselLImag ν x = 0) (hf' : deriv (fun t ↦ besselLImag t x) ν ≠ 0) :
    (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0 ∧
      deriv (fun t : ℝ ↦ (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).re) ν ≠ 0 := by
  have hre0 : (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0 :=
    (besselLImag_eq_zero_iff hν.ne' hx.le).mp hf0
  let w : ℝ → ℝ := fun t ↦ Real.pi / Real.sinh (Real.pi * t)
  have hw_diff : DifferentiableAt ℝ w ν :=
    (differentiableAt_const Real.pi).div
      ((Real.differentiable_sinh.comp (differentiable_id.const_mul Real.pi)) ν)
      (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν.ne'))
  have hre_diff :
      DifferentiableAt ℝ (fun t : ℝ ↦ (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).re) ν :=
    (Complex.reCLM.differentiable.comp
      (((differentiable_besselI_order hx).restrictScalars ℝ).comp
        (Complex.ofRealCLM.differentiable.const_mul Complex.I))) ν
  have heq : (fun t ↦ besselLImag t x) =ᶠ[𝓝 ν]
      fun t ↦ w t * (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).re :=
    Eventually.of_forall fun t ↦ besselLImag_eq_re_div t hx.le
  exact ⟨hre0, deriv_ne_zero_of_mul_eq heq hw_diff hre_diff hre0 hf'⟩

/-- Asymptotic branch-zero expansion  and leading asymptotics  for
Schläfli's modified Bessel function `Real.besselKImag ν x` at fixed $x > 0$: for all sufficiently
large $n$, `Real.besselKImag · x` has a unique simple zero $\nu_n > x/2$ in the branch
$|\Phi(\nu, x) - n\pi| < \pi/2$ (and a corresponding simple zero at $-\nu_n$ by even parity),
satisfying the three-term Lambert $W$ approximation `zeroAsympApprox3` with $m_- = (n - 1/4)\pi$
up to $O((\xi^7(1 + \log(\lambda\xi)))^{-1})$ and $O((\log(\lambda m_-))^6 / m_-^7)$ errors,
$o(m_-^{-5})$ remainder, strict monotonicity in $n$, and
$\nu_n \sim m_- / \log(\lambda m_-) \sim \pi n / \log n$. -/
theorem besselKImag_branch_zeros {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        Real.besselKImag (ν n) x = 0 ∧
        Real.besselKImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ Real.besselKImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ Real.besselKImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          Real.besselKImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun k ↦ besselAsympCoeff k (x ^ 2 / 4)
  let w : ℝ → ℝ := fun ν ↦
    (Real.sinh (Real.pi * ν) / Real.pi) *
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2))
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselKNorm_asymp_bounds hx
  have hsin := existsUnique_branch_zero_of_sin_asymp hx a hR₀ hC₀
    (fun ν hν ↦ (hbd ν hν).1)
    (fun ν hν ↦ by dsimp only [a]; exact (hbd ν hν).2.1)
    (fun ν hν ↦ (hbd ν hν).2.2)
  have hm_rew (n : ℕ) : ((n : ℝ) + -1 / 4) * Real.pi = mMinus n := by rw [mMinus_def]; ring
  have hcore := branch_zeros_of_norm (s := -1 / 4) (a := a) (g := besselKNorm x)
    (f := fun t ↦ Real.besselKImag t x) (w := w) hx
    (fun ν hν ↦ besselKNorm_eq_zero_iff hν hx)
    (fun ν hν ↦ by
      filter_upwards [eventually_gt_nhds hν] with t (ht : 0 < t)
      rw [besselKNorm_eq_besselKImag ht.ne' hx])
    (fun ν hν ↦ differentiableAt_sinhPiFactor hν)
    (fun ν _ ↦ differentiable_besselKImag_order hx ν)
    (by
      obtain ⟨N₀, C, hC, hEx⟩ := hsin
      refine ⟨N₀, C, hC, fun n hn ↦ ?_⟩
      have hEx_n := hEx n hn
      rw [← hm_rew n] at hEx_n
      rw [show (n : ℝ) * Real.pi = ((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4 by ring] at hEx_n
      exact hEx_n)
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := hcore
  refine ⟨N₀, C, hC, ν, fun n hn ↦ ?_, hmono, ?_, ?_, ?_⟩
  · obtain ⟨hx2, hph, hf0, hf', huniq, hxi_bd, hlog_bd⟩ := hprop n hn
    have hf_diff : DifferentiableAt ℝ (fun t ↦ Real.besselKImag t x) (ν n) :=
      differentiable_besselKImag_order hx (ν n)
    have hf_neg : Real.besselKImag (-(ν n)) x = 0 := by
      rw [Real.besselKImag_neg_left, hf0]
    have hf'_neg : deriv (fun t ↦ Real.besselKImag t x) (-(ν n)) ≠ 0 :=
      deriv_ne_zero_neg_of_even (fun t ↦ Real.besselKImag_neg_left t x) hf_diff hf'
    refine ⟨hx2, ?_, hf0, hf_neg, hf', hf'_neg, ?_, ?_, ?_⟩
    · simpa only [show (((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4) =
        (n : ℝ) * Real.pi by ring] using hph
    · intro ν' hν'x2 hν'ph hf'0
      exact huniq ν' hν'x2 (by
        simpa only [show (((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4) =
          (n : ℝ) * Real.pi by ring] using hν'ph) hf'0
    · dsimp only [a] at hxi_bd
      simpa only [hm_rew n] using hxi_bd
    · dsimp only [a] at hlog_bd
      simpa only [hm_rew n] using hlog_bd
  · dsimp only [a] at hpow5
    simpa only [hm_rew] using hpow5
  · simpa only [hm_rew] using hxi
  · exact hpi

/-- Connection-formula formulation of `besselKImag_branch_zeros` for `besselKImagConn` at fixed
$x > 0$: same branch zeros $\nu_n$, even parity, nonzero derivative of `besselKImagConn · x`,
three-term `zeroAsympApprox3` bounds, and leading asymptotics. -/
theorem besselKImagConn_branch_zeros {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        besselKImagConn (ν n) x = 0 ∧
        besselKImagConn (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselKImagConn t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselKImagConn t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          besselKImagConn ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := besselKImag_branch_zeros hx
  refine ⟨N₀, C, hC, ν, fun n hn ↦ ?_, hmono, hpow5, hxi, hpi⟩
  obtain ⟨hx2, hph, hf0, hf_neg, hf', hf'_neg, huniq, hxi_bd, hlog_bd⟩ := hprop n hn
  have hν_pos : 0 < ν n := lt_trans (half_pos hx) hx2
  have hev_pos : (fun t ↦ besselKImagConn t x) =ᶠ[𝓝 (ν n)] (fun t ↦ Real.besselKImag t x) := by
    filter_upwards [eventually_gt_nhds hν_pos] with t (ht : 0 < t)
    exact besselKImagConn_eq_besselKImag ht.ne' hx
  have hev_neg : (fun t ↦ besselKImagConn t x) =ᶠ[𝓝 (-(ν n))]
      (fun t ↦ Real.besselKImag t x) := by
    filter_upwards [eventually_lt_nhds (neg_lt_zero.mpr hν_pos)] with t (ht : t < 0)
    exact besselKImagConn_eq_besselKImag ht.ne hx
  refine ⟨hx2, hph, ?_, ?_, ?_, ?_, ?_, hxi_bd, hlog_bd⟩
  · rwa [besselKImagConn_eq_besselKImag hν_pos.ne' hx]
  · rwa [besselKImagConn_eq_besselKImag (neg_ne_zero.mpr hν_pos.ne') hx]
  · rwa [hev_pos.deriv_eq]
  · rwa [hev_neg.deriv_eq]
  · intro ν' hν'x2 hν'ph hconn
    have hν'_pos : 0 < ν' := lt_trans (half_pos hx) hν'x2
    rw [besselKImagConn_eq_besselKImag hν'_pos.ne' hx] at hconn
    exact huniq ν' hν'x2 hν'ph hconn

/-- Infinite positive $\nu$-zero set of `Real.besselKImag` for every $x > 0$. -/
theorem besselKImag_infinite_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Infinite {ν : ℝ | 0 < ν ∧ Real.besselKImag ν x = 0} := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, _⟩ := besselKImag_branch_zeros hx
  exact infinite_pos_zeros_of_branch hx
    (fun n hn ↦ ⟨(hprop n hn).1, (hprop n hn).2.2.1⟩) hmono

/-- Simplicity transfer from `Real.besselKImag ν x = 0` and
`deriv (Real.besselKImag · x) ν ≠ 0` to `(Complex.besselI (I * ν) x).im` for `0 < ν` and
`0 < x`. -/
theorem besselI_im_branch_zero_deriv_ne_zero {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν)
    (hf0 : Real.besselKImag ν x = 0) (hf' : deriv (fun t ↦ Real.besselKImag t x) ν ≠ 0) :
    (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0 ∧
      deriv (fun t : ℝ ↦ (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).im) ν ≠ 0 := by
  have him0 : (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0 :=
    (besselKImag_eq_zero_iff hν.ne' hx).mp hf0
  let w : ℝ → ℝ := fun t ↦ -(Real.pi / Real.sinh (Real.pi * t))
  have hw_diff : DifferentiableAt ℝ w ν :=
    ((differentiableAt_const Real.pi).div
      ((Real.differentiable_sinh.comp (differentiable_id.const_mul Real.pi)) ν)
      (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν.ne'))).neg
  have him_diff :
      DifferentiableAt ℝ (fun t : ℝ ↦ (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).im) ν :=
    (Complex.imCLM.differentiable.comp
      (((differentiable_besselI_order hx).restrictScalars ℝ).comp
        (Complex.ofRealCLM.differentiable.const_mul Complex.I))) ν
  have heq : (fun t ↦ Real.besselKImag t x) =ᶠ[𝓝 ν]
      fun t ↦ w t * (Complex.besselI (Complex.I * (t : ℂ)) (x : ℂ)).im := by
    filter_upwards [eventually_gt_nhds hν] with t (ht : 0 < t)
    rw [← besselKImagConn_eq_besselKImag ht.ne' hx, besselKImagConn_eq_neg_im_div t hx.le]
    dsimp only [w]; ring
  exact ⟨him0, deriv_ne_zero_of_mul_eq heq hw_diff him_diff him0 hf'⟩

/-- Asymptotic branch-zero expansion  and leading asymptotics  for
$F_{i\nu}(x)$ at fixed argument $x > 0$: for all sufficiently large $n$, $F_{i\nu}(x)$ has a
unique simple zero $\nu_n > x/2$ in the branch $|\Phi(\nu, x) - (n + 1/2)\pi| < \pi/2$ (and a
corresponding simple zero at $-\nu_n$ by even parity), satisfying the three-term Lambert $W$
approximation `zeroAsympApprox3` with coefficients $\hat{a}_k = a_k(-x^2/4)$ and
$m_+ = (n + 1/4)\pi$ up to $O((\xi^7(1 + \log(\lambda\xi)))^{-1})$ and
$O((\log(\lambda m_+))^6 / m_+^7)$ errors, $o(m_+^{-5})$ remainder, strict monotonicity in $n$,
and $\nu_n \sim m_+ / \log(\lambda m_+) \sim \pi n / \log n$. -/
theorem besselFImag_branch_zeros {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
        besselFImag (ν n) x = 0 ∧
        besselFImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselFImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselFImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' →
          |phaseFn ν' x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
          besselFImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)| ≤
          C / (asympBaseXi x (mPlus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mPlus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)| ≤
          C * (Real.log (phaseParam x * mPlus n)) ^ 6 / mPlus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          mPlus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mPlus n / Real.log (phaseParam x * mPlus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun k ↦ besselAsympCoeff k (-(x ^ 2 / 4))
  let w : ℝ → ℝ := fun ν ↦
    Real.cosh (Real.pi * ν / 2) *
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2))
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselFNorm_asymp_bounds hx
  have hcos := existsUnique_branch_zero_of_cos_asymp hx a hR₀ hC₀
    (fun ν hν ↦ (hbd ν hν).1)
    (fun ν hν ↦ by dsimp only [a]; exact (hbd ν hν).2.1)
    (fun ν hν ↦ (hbd ν hν).2.2)
  have hcore := branch_zeros_of_norm (s := 1 / 4) (a := a) (g := besselFNorm x)
    (f := fun t ↦ besselFImag t x) (w := w) hx
    (fun ν hν ↦ besselFNorm_eq_zero_iff hν)
    (fun ν _ ↦ Eventually.of_forall fun t ↦ besselFNorm_def x t)
    (fun ν hν ↦
      ((Real.differentiable_cosh.comp ((differentiable_id.const_mul Real.pi).div_const 2)) ν).mul
        (differentiableAt_normFactor hν))
    (fun ν _ ↦ differentiable_besselFImag_order hx ν)
    (by
      obtain ⟨N₀, C, hC, hEx⟩ := hcos
      refine ⟨N₀, C, hC, fun n hn ↦ ?_⟩
      simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
        ((n : ℝ) + 1 / 2) * Real.pi by ring, mPlus_def n] using hEx n hn)
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := hcore
  refine ⟨N₀, C, hC, ν, fun n hn ↦ ?_, hmono, ?_, ?_, ?_⟩
  · obtain ⟨hx2, hph, hf0, hf', huniq, hxi_bd, hlog_bd⟩ := hprop n hn
    have hf_diff : DifferentiableAt ℝ (fun t ↦ besselFImag t x) (ν n) :=
      differentiable_besselFImag_order hx (ν n)
    have hf_neg : besselFImag (-(ν n)) x = 0 := by rw [besselFImag_neg_left, hf0]
    have hf'_neg : deriv (fun t ↦ besselFImag t x) (-(ν n)) ≠ 0 :=
      deriv_ne_zero_neg_of_even (fun t ↦ besselFImag_neg_left t x) hf_diff hf'
    refine ⟨hx2, ?_, hf0, hf_neg, hf', hf'_neg, ?_, ?_, ?_⟩
    · simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
        ((n : ℝ) + 1 / 2) * Real.pi by ring] using hph
    · intro ν' hν'x2 hν'ph hf'0
      exact huniq ν' hν'x2 (by
        simpa only [show (((n : ℝ) + 1 / 4) * Real.pi + Real.pi / 4) =
          ((n : ℝ) + 1 / 2) * Real.pi by ring] using hν'ph) hf'0
    · dsimp only [a] at hxi_bd
      simpa only [← mPlus_def n] using hxi_bd
    · dsimp only [a] at hlog_bd
      simpa only [← mPlus_def n] using hlog_bd
  · dsimp only [a] at hpow5
    simpa only [← mPlus_def] using hpow5
  · simpa only [← mPlus_def] using hxi
  · exact hpi

/-- Infinite positive $\nu$-zero set of $F_{i\nu}(x)$ for every $x > 0$. -/
theorem besselFImag_infinite_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Infinite {ν : ℝ | 0 < ν ∧ besselFImag ν x = 0} := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, _⟩ := besselFImag_branch_zeros hx
  exact infinite_pos_zeros_of_branch hx
    (fun n hn ↦ ⟨(hprop n hn).1, (hprop n hn).2.2.1⟩) hmono

/-- Simplicity transfer from `besselFImag ν x = 0` and `deriv (besselFImag · x) ν ≠ 0` to
`(Complex.besselJ (I * ν) x).re` for `0 < x`. -/
theorem besselJ_re_branch_zero_deriv_ne_zero {x ν : ℝ} (hx : 0 < x)
    (hf0 : besselFImag ν x = 0) (hf' : deriv (fun t ↦ besselFImag t x) ν ≠ 0) :
    (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0 ∧
      deriv (fun t : ℝ ↦ (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).re) ν ≠ 0 := by
  have hre0 : (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0 :=
    (besselFImag_eq_zero_iff hx.le).mp hf0
  let w : ℝ → ℝ := fun t ↦ (Real.cosh (Real.pi * t / 2))⁻¹
  have hw_diff : DifferentiableAt ℝ w ν :=
    ((Real.differentiable_cosh.comp ((differentiable_id.const_mul Real.pi).div_const 2)) ν).inv
      (Real.cosh_pos _).ne'
  have hre_diff :
      DifferentiableAt ℝ (fun t : ℝ ↦ (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).re) ν :=
    (Complex.reCLM.differentiable.comp
      (((differentiable_besselJ_order hx).restrictScalars ℝ).comp
        (Complex.ofRealCLM.differentiable.const_mul Complex.I))) ν
  have heq : (fun t ↦ besselFImag t x) =ᶠ[𝓝 ν]
      fun t ↦ w t * (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).re :=
    Eventually.of_forall fun t ↦ by dsimp only; rw [besselFImag_eq_re_div t hx.le, div_eq_inv_mul]
  exact ⟨hre0, deriv_ne_zero_of_mul_eq heq hw_diff hre_diff hre0 hf'⟩

/-- Asymptotic branch-zero expansion  and leading asymptotics  for
$G_{i\nu}(x)$ at fixed argument $x > 0$: for all sufficiently large $n$, $G_{i\nu}(x)$ has a
unique simple zero $\nu_n > x/2$ in the branch $|\Phi(\nu, x) - n\pi| < \pi/2$ (and a
corresponding simple zero at $-\nu_n$ by even parity), satisfying the three-term Lambert $W$
approximation `zeroAsympApprox3` with coefficients $\hat{a}_k = a_k(-x^2/4)$ and
$m_- = (n - 1/4)\pi$ up to $O((\xi^7(1 + \log(\lambda\xi)))^{-1})$ and
$O((\log(\lambda m_-))^6 / m_-^7)$ errors, $o(m_-^{-5})$ remainder, strict monotonicity in $n$,
and $\nu_n \sim m_- / \log(\lambda m_-) \sim \pi n / \log n$. -/
theorem besselGImag_branch_zeros {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        besselGImag (ν n) x = 0 ∧
        besselGImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselGImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselGImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          besselGImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun k ↦ besselAsympCoeff k (-(x ^ 2 / 4))
  let w : ℝ → ℝ := fun ν ↦
    -(Real.sinh (Real.pi * ν / 2) *
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)))
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_neg_besselGNorm_asymp_bounds hx
  have hsin := existsUnique_branch_zero_of_sin_asymp hx a hR₀ hC₀
    (fun ν hν ↦ (hbd ν hν).1)
    (fun ν hν ↦ by dsimp only [a]; exact (hbd ν hν).2.1)
    (fun ν hν ↦ (hbd ν hν).2.2)
  have hm_rew (n : ℕ) : ((n : ℝ) + -1 / 4) * Real.pi = mMinus n := by rw [mMinus_def]; ring
  have hcore := branch_zeros_of_norm (s := -1 / 4) (a := a) (g := fun t ↦ -besselGNorm x t)
    (f := fun t ↦ besselGImag t x) (w := w) hx
    (fun ν hν ↦ neg_besselGNorm_eq_zero_iff hν)
    (fun ν _ ↦ Eventually.of_forall fun t ↦ by
      dsimp only [w]; rw [besselGNorm_def]; ring)
    (fun ν hν ↦
      (((Real.differentiable_sinh.comp ((differentiable_id.const_mul Real.pi).div_const 2)) ν).mul
        (differentiableAt_normFactor hν)).neg)
    (fun ν hν ↦ (differentiableOn_besselGImag_order hx).differentiableAt (isOpen_Ioi.mem_nhds hν))
    (by
      obtain ⟨N₀, C, hC, hEx⟩ := hsin
      refine ⟨N₀, C, hC, fun n hn ↦ ?_⟩
      have hEx_n := hEx n hn
      rw [← hm_rew n] at hEx_n
      rw [show (n : ℝ) * Real.pi = ((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4 by ring] at hEx_n
      exact hEx_n)
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := hcore
  refine ⟨N₀, C, hC, ν, fun n hn ↦ ?_, hmono, ?_, ?_, ?_⟩
  · obtain ⟨hx2, hph, hf0, hf', huniq, hxi_bd, hlog_bd⟩ := hprop n hn
    have hν_pos : 0 < ν n := lt_trans (half_pos hx) hx2
    have hf_diff : DifferentiableAt ℝ (fun t ↦ besselGImag t x) (ν n) :=
      (differentiableOn_besselGImag_order hx).differentiableAt (isOpen_Ioi.mem_nhds hν_pos)
    have hf_neg : besselGImag (-(ν n)) x = 0 := by rw [besselGImag_neg_left, hf0]
    have hf'_neg : deriv (fun t ↦ besselGImag t x) (-(ν n)) ≠ 0 :=
      deriv_ne_zero_neg_of_even (fun t ↦ besselGImag_neg_left t x) hf_diff hf'
    refine ⟨hx2, ?_, hf0, hf_neg, hf', hf'_neg, ?_, ?_, ?_⟩
    · simpa only [show (((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4) =
        (n : ℝ) * Real.pi by ring] using hph
    · intro ν' hν'x2 hν'ph hf'0
      exact huniq ν' hν'x2 (by
        simpa only [show (((n : ℝ) + -1 / 4) * Real.pi + Real.pi / 4) =
          (n : ℝ) * Real.pi by ring] using hν'ph) hf'0
    · dsimp only [a] at hxi_bd
      simpa only [hm_rew n] using hxi_bd
    · dsimp only [a] at hlog_bd
      simpa only [hm_rew n] using hlog_bd
  · dsimp only [a] at hpow5
    simpa only [hm_rew] using hpow5
  · simpa only [hm_rew] using hxi
  · exact hpi

/-- Infinite positive $\nu$-zero set of $G_{i\nu}(x)$ for every $x > 0$. -/
theorem besselGImag_infinite_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Infinite {ν : ℝ | 0 < ν ∧ besselGImag ν x = 0} := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, _⟩ := besselGImag_branch_zeros hx
  exact infinite_pos_zeros_of_branch hx
    (fun n hn ↦ ⟨(hprop n hn).1, (hprop n hn).2.2.1⟩) hmono

/-- Simplicity transfer from `besselGImag ν x = 0` and `deriv (besselGImag · x) ν ≠ 0` to
`(Complex.besselJ (I * ν) x).im` for `0 < ν` and `0 < x`. -/
theorem besselJ_im_branch_zero_deriv_ne_zero {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν)
    (hf0 : besselGImag ν x = 0) (hf' : deriv (fun t ↦ besselGImag t x) ν ≠ 0) :
    (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0 ∧
      deriv (fun t : ℝ ↦ (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).im) ν ≠ 0 := by
  have him0 : (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0 :=
    (besselGImag_eq_zero_iff hν.ne' hx.le).mp hf0
  let w : ℝ → ℝ := fun t ↦ (Real.sinh (Real.pi * t / 2))⁻¹
  have hw_diff : DifferentiableAt ℝ w ν :=
    ((Real.differentiable_sinh.comp ((differentiable_id.const_mul Real.pi).div_const 2)) ν).inv
      (Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hν.ne') two_ne_zero))
  have him_diff :
      DifferentiableAt ℝ (fun t : ℝ ↦ (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).im) ν :=
    (Complex.imCLM.differentiable.comp
      (((differentiable_besselJ_order hx).restrictScalars ℝ).comp
        (Complex.ofRealCLM.differentiable.const_mul Complex.I))) ν
  have heq : (fun t ↦ besselGImag t x) =ᶠ[𝓝 ν]
      fun t ↦ w t * (Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)).im :=
    Eventually.of_forall fun t ↦ by dsimp only; rw [besselGImag_eq_im_div t hx.le, div_eq_inv_mul]
  exact ⟨him0, deriv_ne_zero_of_mul_eq heq hw_diff him_diff him0 hf'⟩

/-! ### Intended-domain witnesses at $x = 1$ -/

/-- Intended-domain non-vacuity check for $L_{i\nu}(1)$: existence of a strictly increasing
sequence of simple positive zeros $\nu_n > 1/2$ with three-term Lambert $W$ asymptotic
approximation at $x = 1$ and leading $\pi n / \log n$ asymptotic. -/
theorem besselLImag_zeros_at_one :
    ∃ N₀ : ℕ, ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        1 / 2 < ν n ∧ besselLImag (ν n) 1 = 0 ∧ deriv (fun t ↦ besselLImag t 1) (ν n) ≠ 0) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3
        (tanInvCoeffA0 (besselAsympCoeff · (1 / 4)))
        (tanInvCoeffA1 (besselAsympCoeff · (1 / 4)))
        (tanInvCoeffA2 (besselAsympCoeff · (1 / 4))) 1 (mPlus n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, hpow5, _, hpi⟩ := besselLImag_branch_zeros one_pos
  simp only [one_pow] at hprop hpow5
  refine ⟨N₀, ν, fun n hn ↦ ?_, hmono, ?_, hpi⟩
  · obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop n hn
    exact ⟨by linarith, hf0, hf'⟩
  · exact tendsto_of_pow_five_mul_tendsto_zero
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 4 : ℝ))))
        |>.atTop_mul_const Real.pi_pos |>.congr fun n ↦ by rw [mPlus_def])
      hpow5

/-- Intended-domain non-vacuity check for `Real.besselKImag · 1`: existence of a strictly
increasing sequence of simple positive zeros $\nu_n > 1/2$ with three-term Lambert $W$ asymptotic
approximation at $x = 1$ and leading $\pi n / \log n$ asymptotic. -/
theorem besselKImag_zeros_at_one :
    ∃ N₀ : ℕ, ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        1 / 2 < ν n ∧ Real.besselKImag (ν n) 1 = 0 ∧
        deriv (fun t ↦ Real.besselKImag t 1) (ν n) ≠ 0) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3
        (tanInvCoeffA0 (besselAsympCoeff · (1 / 4)))
        (tanInvCoeffA1 (besselAsympCoeff · (1 / 4)))
        (tanInvCoeffA2 (besselAsympCoeff · (1 / 4))) 1 (mMinus n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, hpow5, _, hpi⟩ := besselKImag_branch_zeros one_pos
  simp only [one_pow] at hprop hpow5
  refine ⟨N₀, ν, fun n hn ↦ ?_, hmono, ?_, hpi⟩
  · obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop n hn
    exact ⟨by linarith, hf0, hf'⟩
  · exact tendsto_of_pow_five_mul_tendsto_zero
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 / 4 : ℝ))))
        |>.atTop_mul_const Real.pi_pos |>.congr fun n ↦ by rw [mMinus_def]; ring)
      hpow5

/-- Intended-domain non-vacuity check for $F_{i\nu}(1)$: existence of a strictly increasing
sequence of simple positive zeros $\nu_n > 1/2$ with three-term Lambert $W$ asymptotic
approximation at $x = 1$ and leading $\pi n / \log n$ asymptotic. -/
theorem besselFImag_zeros_at_one :
    ∃ N₀ : ℕ, ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        1 / 2 < ν n ∧ besselFImag (ν n) 1 = 0 ∧ deriv (fun t ↦ besselFImag t 1) (ν n) ≠ 0) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3
        (tanInvCoeffA0 (besselAsympCoeff · (-(1 / 4))))
        (tanInvCoeffA1 (besselAsympCoeff · (-(1 / 4))))
        (tanInvCoeffA2 (besselAsympCoeff · (-(1 / 4)))) 1 (mPlus n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, hpow5, _, hpi⟩ := besselFImag_branch_zeros one_pos
  simp only [one_pow] at hprop hpow5
  refine ⟨N₀, ν, fun n hn ↦ ?_, hmono, ?_, hpi⟩
  · obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop n hn
    exact ⟨by linarith, hf0, hf'⟩
  · exact tendsto_of_pow_five_mul_tendsto_zero
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 4 : ℝ))))
        |>.atTop_mul_const Real.pi_pos |>.congr fun n ↦ by rw [mPlus_def])
      hpow5

/-- Intended-domain non-vacuity check for $G_{i\nu}(1)$: existence of a strictly increasing
sequence of simple positive zeros $\nu_n > 1/2$ with three-term Lambert $W$ asymptotic
approximation at $x = 1$ and leading $\pi n / \log n$ asymptotic. -/
theorem besselGImag_zeros_at_one :
    ∃ N₀ : ℕ, ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        1 / 2 < ν n ∧ besselGImag (ν n) 1 = 0 ∧ deriv (fun t ↦ besselGImag t 1) (ν n) ≠ 0) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3
        (tanInvCoeffA0 (besselAsympCoeff · (-(1 / 4))))
        (tanInvCoeffA1 (besselAsympCoeff · (-(1 / 4))))
        (tanInvCoeffA2 (besselAsympCoeff · (-(1 / 4)))) 1 (mMinus n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, _, _, ν, hprop, hmono, hpow5, _, hpi⟩ := besselGImag_branch_zeros one_pos
  simp only [one_pow] at hprop hpow5
  refine ⟨N₀, ν, fun n hn ↦ ?_, hmono, ?_, hpi⟩
  · obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop n hn
    exact ⟨by linarith, hf0, hf'⟩
  · exact tendsto_of_pow_five_mul_tendsto_zero
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 / 4 : ℝ))))
        |>.atTop_mul_const Real.pi_pos |>.congr fun n ↦ by rw [mMinus_def]; ring)
      hpow5

end Papers.arxiv_2204_09306

end
