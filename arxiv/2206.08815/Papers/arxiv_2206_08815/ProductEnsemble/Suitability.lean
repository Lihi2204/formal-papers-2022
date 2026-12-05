module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.MittagLeffler
public import Papers.arxiv_2206_08815.ProductEnsemble
public import Papers.arxiv_2206_08815.ProductEnsemble.SaddlePoint
public import Papers.arxiv_2206_08815.Universality

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Product of Ginibre Matrices: Kernel Bridge, Suitability, and Bulk/Edge Universality

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the bridge
between the iterated Mellin convolution `expMellinIterC` / Meijer weight `productMeijerWeight` and
the logarithmic-coordinate convolution kernel `prodPhi`, verifies `IsSuitablePotential` for
`productPotential β m` (`0 < β`, `1 ≤ m`), proves the unnumbered large-$N$ potential asymptotic
(Section 1.3, lines 608–613), and establishes the Theorem 1.2 bulk and edge number-variance
universality limits for the complex ($\beta = 2$) and symplectic ($\beta = 4$) product Ginibre
ensembles.

## Main declarations

- `Papers.arxiv_2206_08815.expMellinIterC_exp`
- `Papers.arxiv_2206_08815.productMeijerWeight_eq_prodPhi_log`
- `Papers.arxiv_2206_08815.isSuitablePotential_product`
- `Papers.arxiv_2206_08815.tendsto_productPotential_asymptotic`
- `Papers.arxiv_2206_08815.tendsto_product_complexNumberVariance_bulk`
- `Papers.arxiv_2206_08815.tendsto_product_complexNumberVariance_edge`
- `Papers.arxiv_2206_08815.tendsto_product_symplecticNumberVariance_bulk`
- `Papers.arxiv_2206_08815.tendsto_product_symplecticNumberVariance_edge`
- `Papers.arxiv_2206_08815.productComplexExpectedLimit_one_eq_mittagLeffler`
- `Papers.arxiv_2206_08815.productComplexVarianceLimit_one_eq_mittagLeffler`
- `Papers.arxiv_2206_08815.productSymplecticExpectedLimit_one_eq_mittagLeffler`
- `Papers.arxiv_2206_08815.productSymplecticVarianceLimit_one_eq_mittagLeffler`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 526–533;
  unnumbered large-$N$ potential asymptotic, lines 608–613; line 639; Theorem 1.2, lines 422–439).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Bridge from `expMellinIterC` and `productMeijerWeight` to `prodPhi` -/

/-- Logarithmic-coordinate bridge between the $m$-fold multiplicative Mellin convolution
`expMellinIterC m` and `prodPhi m` for all $m \ge 1$ and $u \in \mathbb{R}$. -/
theorem expMellinIterC_exp {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    expMellinIterC m (Real.exp u) = (prodPhi m u : ℂ) := by
  induction m, hm using Nat.le_induction generalizing u with
  | base => simp [expMellinIterC_one, prodPhi_one]
  | succ m hm ih =>
    rw [show m + 1 = (m - 1) + 2 by omega, expMellinIterC_succ_succ,
      show m - 1 + 1 = m by omega, MeasureTheory.mellinMulConv_eq_integral,
      ← MeasureTheory.integral_comp_exp]
    have hcongr : (fun w : ℝ ↦ Real.exp w • ((Real.exp w)⁻¹ •
          (expMellinIterC m (Real.exp u / Real.exp w) * (Real.exp (-Real.exp w) : ℂ)))) =
        fun w : ℝ ↦ ((prodPhi m (u - w) * Real.exp (-Real.exp w) : ℝ) : ℂ) := by
      ext w
      rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos w).ne', one_smul, ← Real.exp_sub, ih (u - w)]
      simp
    rw [hcongr]
    have hint_v : Integrable (fun v : ℝ ↦ prodPhi m v * Real.exp (-Real.exp (u - v))) :=
      (((deriv2_prodLog_succ_eq_sub_exp hm u).1).const_mul (prodPhi (m + 1) u)).congr
        (Eventually.of_forall fun v ↦ by
          dsimp only; rw [mul_div_cancel₀ _ (prodPhi_pos (by omega) u).ne'])
    have hint_w : Integrable (fun w : ℝ ↦ prodPhi m (u - w) * Real.exp (-Real.exp w)) :=
      (hint_v.comp_sub_left u).congr (Eventually.of_forall fun w ↦ by
        dsimp only; rw [sub_sub_cancel])
    have hcomm : (∫ w : ℝ, ((prodPhi m (u - w) * Real.exp (-Real.exp w) : ℝ) : ℂ)) =
        ((∫ w : ℝ, prodPhi m (u - w) * Real.exp (-Real.exp w) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofRealCLM_apply]
      exact Complex.ofRealCLM.integral_comp_comm hint_w
    rw [hcomm]; congr 1
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ ↦ prodPhi m v * Real.exp (-Real.exp (u - v))) volume u
    simp only [sub_sub_cancel] at hsub
    rw [hsub, ← prodPhi_succ_conv_exp hm u, show m - 1 + 2 = m + 1 by omega]

/-- On $(0, \infty)$, `productMeijerWeight m x = prodPhi m (Real.log x)` for every $m \ge 1$. -/
theorem productMeijerWeight_eq_prodPhi_log {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    productMeijerWeight m x = prodPhi m (Real.log x) := by
  rw [productMeijerWeight_def]
  nth_rw 1 [← Real.exp_log hx]
  rw [meijerG_productWeight_eq_expMellinIterC m hm (Real.exp_pos _),
    expMellinIterC_exp hm (Real.log x), Complex.ofReal_re]

/-! ### 2. Logarithmic coordinate representation, derivatives, and suitability -/

private def productLogCoord (β : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  Real.log ((β * (N : ℝ) / 2) ^ m) + 2 * Real.log r

private def productSeq (β : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  (1 / (N : ℝ)) * prodLog m (productLogCoord β m N r)

private lemma productLogCoord_pos {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 < r) :
    Real.log ((β * (N : ℝ) / 2) ^ m * r ^ 2) = productLogCoord β m N r := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.log_mul (by positivity) (sq_pos_of_ne_zero hr.ne').ne', Real.log_pow r 2,
    productLogCoord]
  push_cast; ring

private lemma productPotential_eq_productSeq {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    productPotential β m N r = (productSeq β m N r : EReal) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [productPotential_def, ite_eq_right hr.ne',
    productMeijerWeight_eq_prodPhi_log hm (mul_pos (by positivity) (sq_pos_of_ne_zero hr.ne')),
    productLogCoord_pos hβ hN hr]
  congr 1
  rw [show -(1 / (N : ℝ)) * Real.log (prodPhi m (productLogCoord β m N r)) =
      (1 / (N : ℝ)) * (-Real.log (prodPhi m (productLogCoord β m N r))) by ring,
    ← prodLog_def, productSeq]

private lemma exp_productLogCoord_div {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    Real.exp (productLogCoord β m N r / (m : ℝ)) = (β * (N : ℝ) / 2) * r ^ (2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [productLogCoord, Real.log_pow, add_div, mul_div_cancel_left₀ _ hm_pos.ne',
    Real.exp_add, Real.exp_log (by positivity), Real.rpow_def_of_pos hr]
  ring_nf

private lemma deriv_productLogCoord (β : ℝ) (m N : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (productLogCoord β m N) (2 / r) r := by
  refine ((hasDerivAt_const r _).add ((Real.hasDerivAt_log hr.ne').const_mul 2)).congr_deriv ?_
  ring

private lemma contDiffOn_productSeq (β : ℝ) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ContDiffOn ℝ 2 (productSeq β m N) (Ioi 0) :=
  contDiffOn_const.mul ((prodLog_contDiff hm).contDiffOn.comp
    (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.log fun _ hr ↦ hr.ne')))
    (mapsTo_univ _ _))

private lemma deriv_productSeq_eq (β : ℝ) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (productSeq β m N) r =
      (2 / ((N : ℝ) * r)) * deriv (prodLog m) (productLogCoord β m N r) := by
  have hL : Differentiable ℝ (prodLog m) := (prodLog_contDiff hm).differentiable (by decide)
  have hd := (((hL (productLogCoord β m N r)).hasDerivAt.comp r
    (deriv_productLogCoord β m N hr)).const_mul (1 / (N : ℝ))).deriv
  exact Eq.trans hd (by ring)

private lemma radialLaplacian_productSeq_eq (β : ℝ) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 < r) :
    radialLaplacian (productSeq β m N) r =
      1 / ((N : ℝ) * r ^ 2) * deriv (deriv (prodLog m)) (productLogCoord β m N r) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_cd : ContDiff ℝ 2 (prodLog m) := prodLog_contDiff hm
  have hL'_d : Differentiable ℝ (deriv (prodLog m)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hL_cd).2.2.differentiable (by decide)
  have hmul_eq : (fun x : ℝ ↦ x * deriv (productSeq β m N) x) =ᶠ[𝓝 r]
      fun x : ℝ ↦ (2 / (N : ℝ)) * deriv (prodLog m) (productLogCoord β m N x) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    rw [deriv_productSeq_eq β hm N hx]
    field_simp [hN_pos.ne', hx.ne']
  have hd_lhs := hasDerivAt_mul_deriv_eq_radialLaplacian
    ((contDiffOn_productSeq β hm N).contDiffAt (isOpen_Ioi.mem_nhds hr)) hr.ne'
  have hd_rhs := (((hL'_d (productLogCoord β m N r)).hasDerivAt.comp r
    (deriv_productLogCoord β m N hr)).const_mul (2 / (N : ℝ))).congr_of_eventuallyEq hmul_eq
  have heq := hd_lhs.unique hd_rhs
  field_simp [hN_pos.ne', hr.ne'] at heq ⊢
  linarith

private lemma deriv2_productSeq_eq (β : ℝ) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 < r) :
    deriv (deriv (productSeq β m N)) r =
      4 / ((N : ℝ) * r ^ 2) * deriv (deriv (prodLog m)) (productLogCoord β m N r) -
        deriv (productSeq β m N) r / r := by
  have hlap := radialLaplacian_productSeq_eq β hm hN hr
  rw [radialLaplacian_def] at hlap
  linear_combination 4 * hlap

private lemma deriv_productLimProfile_eq {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    deriv (productLimProfile β m) r =
      (2 / ((N : ℝ) * r)) * Real.exp (productLogCoord β m N r / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : HasDerivAt (fun y : ℝ ↦ (β * (m : ℝ) / 2) * y ^ (2 / (m : ℝ)))
      (β * r ^ (2 / (m : ℝ) - 1)) r :=
    ((Real.hasDerivAt_rpow_const (p := 2 / (m : ℝ)) (Or.inl hr.ne')).const_mul
      (β * (m : ℝ) / 2)).congr_deriv (by field_simp [hm_pos.ne'])
  have hd' : deriv (productLimProfile β m) r = β * r ^ (2 / (m : ℝ) - 1) := by
    rw [funext (productLimProfile_def β m)]
    exact hd.deriv
  rw [hd', exp_productLogCoord_div hβ hm hN hr, Real.rpow_sub_one hr.ne']
  field_simp [hN_pos.ne', hr.ne']

private lemma deriv2_productLimProfile_eq {β : ℝ} (hβ : 0 < β) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (productLimProfile β m)) r =
      4 / ((N : ℝ) * r ^ 2) * ((1 / (m : ℝ)) * Real.exp (productLogCoord β m N r / (m : ℝ))) -
        deriv (productLimProfile β m) r / r := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlap := radialLaplacian_productLimProfile hβ.ne' hm hr
  rw [radialLaplacian_def] at hlap
  have h4 :
      4 * ((deriv (deriv (productLimProfile β m)) r + deriv (productLimProfile β m) r / r) / 4) =
        2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) := by
    have h1 := congrArg (fun t ↦ 2 * β * t) hlap
    rw [show 2 * β * (2 / β * ((deriv (deriv (productLimProfile β m)) r +
        deriv (productLimProfile β m) r / r) / 4)) =
      4 * ((deriv (deriv (productLimProfile β m)) r +
        deriv (productLimProfile β m) r / r) / 4) by field_simp [hβ.ne']; ring] at h1
    rw [h1]; ring
  have hr2 :
      4 / ((N : ℝ) * r ^ 2) *
          ((1 / (m : ℝ)) * Real.exp (productLogCoord β m N r / (m : ℝ))) =
        2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) := by
    rw [exp_productLogCoord_div hβ hm hN hr, Real.rpow_sub hr, Real.rpow_two]
    field_simp [hN_pos.ne', hm_pos.ne', hr.ne']; norm_num
  linarith

private lemma tendsto_productLogCoord_atTop {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    Tendsto (fun N : ℕ ↦ productLogCoord β m N r) atTop atTop := by
  have hN_top : Tendsto (fun N : ℕ ↦ β * (N : ℝ) / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hβ).atTop_div_const two_pos
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (β * (N : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_top
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine (tendsto_atTop_add_const_right _ (2 * Real.log r)
    (hlog_top.const_mul_atTop hm_pos)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  dsimp only [productLogCoord]; rw [Real.log_pow]

/-- The product-of-Ginibre-matrices potential `productPotential β m` is suitable in the sense of
`IsSuitablePotential` for all $\beta > 0$ and $m \ge 1$. -/
theorem isSuitablePotential_product {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    IsSuitablePotential β (productPotential β m) (productLimProfile β m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [isSuitablePotential_iff]
  refine ⟨⊤, productSeq β m, EReal.coe_lt_top 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hmeas_nz : Measurable fun r : ℝ ↦
        (-(1 / (N : ℝ)) * Real.log (prodPhi m (Real.log ((β * (N : ℝ) / 2) ^ m * r ^ 2))) :
          EReal) :=
      measurable_coe_real_ereal.comp (measurable_const.mul (Real.measurable_log.comp
        ((prodPhi_contDiff m).continuous.measurable.comp (Real.measurable_log.comp
          (measurable_const.mul (measurable_id.pow_const 2))))))
    have heq : productPotential β m N = fun r : ℝ ↦ if r = 0 then (0 : EReal) else
        (-(1 / (N : ℝ)) * Real.log (prodPhi m (Real.log ((β * (N : ℝ) / 2) ^ m * r ^ 2))) :
          EReal) := by
      ext r; rw [productPotential_def]; by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right hr, ite_eq_right hr,
          productMeijerWeight_eq_prodPhi_log hm (mul_pos (by positivity) (sq_pos_of_ne_zero hr))]
        rfl
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const hmeas_nz
  · intro N hN r hr
    exact productPotential_eq_productSeq hβ hm hN hr.1
  · intro N _ r _ hge
    exact absurd hge (not_le.mpr (EReal.coe_lt_top r))
  · intro _ N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    obtain ⟨C, hC_pos, hphi⟩ := prodPhi_le_exp_neg hm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hlog_inv : Tendsto (fun r : ℝ ↦ r ^ (2 / (m : ℝ)) / Real.log r) atTop atTop :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (isLittleO_log_rpow_atTop
        (by positivity : 0 < 2 / (m : ℝ))).tendsto_div_nhds_zero ((eventually_gt_atTop 1).mono
          fun r hr ↦ div_pos (Real.log_pos hr) (Real.rpow_pos_of_pos (zero_lt_one.trans hr)
            _))).inv_tendsto_nhdsGT_zero.congr fun _ ↦ by simp only [Pi.inv_apply, inv_div]
    have hmain : Tendsto (fun r : ℝ ↦
        (β * (m : ℝ) / 4) * (r ^ (2 / (m : ℝ)) / Real.log r) -
          Real.log C / ((N : ℝ) * Real.log r)) atTop atTop :=
      (hlog_inv.const_mul_atTop (by positivity : 0 < β * (m : ℝ) / 4)).atTop_add
        (((tendsto_const_nhds (x := Real.log C)).div_atTop
          (Real.tendsto_log_atTop.const_mul_atTop hN_pos)).neg) |>.congr
        fun r ↦ by ring
    refine tendsto_atTop_mono' atTop ?_ hmain
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (Real.tendsto_log_atTop.const_mul_atTop two_pos).eventually_ge_atTop
        (-Real.log ((β * (N : ℝ) / 2) ^ m))] with r hr1 hr_u
    have hu_nn : 0 ≤ productLogCoord β m N r := by
      dsimp only [productLogCoord]; linarith
    have hlog_le := Real.log_le_log (prodPhi_pos hm _) (hphi _ hu_nn)
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hL_ge : 1 / 2 * (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ)) - Real.log C ≤
        prodLog m (productLogCoord β m N r) := by
      rw [prodLog_def]; linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    dsimp only [productSeq]
    rw [exp_productLogCoord_div hβ hm hN (zero_lt_one.trans hr1)] at hL_ge
    calc (β * (m : ℝ) / 4) * (r ^ (2 / (m : ℝ)) / Real.log r) -
          Real.log C / ((N : ℝ) * Real.log r)
        = (1 / (N : ℝ) * (1 / 2 * (m : ℝ) * (β * (N : ℝ) / 2 * r ^ (2 / (m : ℝ))) - Real.log C)) /
            Real.log r := by field_simp [hN_pos.ne', hlogr_pos.ne']; ring
      _ ≤ 1 / (N : ℝ) * prodLog m (productLogCoord β m N r) / Real.log r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_ge (by positivity)) hlogr_pos.le
  · intro N hN
    have hmom := (hasFiniteMoments_iff N 1 (productPotential β m N)).mp
      (hasFiniteMoments_product hβ hm hN 1)
    exact ((hmom.2 0 Nat.zero_lt_one).1.mono_set Ioo_subset_Ioi_self).congr_fun
      (fun r _ ↦ by dsimp only; rw [pow_one]) measurableSet_Ioo
  · have hD : {r : ℝ | 0 < r ∧ (r : EReal) < ⊤} = Ioi 0 := Set.ext fun _ ↦ by simp
    have hc2_lim : ContDiffOn ℝ 2 (productLimProfile β m) (Ioi 0) := by
      rw [funext (productLimProfile_def β m)]
      exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) ↦ hx.ne')
    rw [hD]
    exact ⟨hc2_lim, fun N _ ↦ contDiffOn_productSeq β hm N⟩
  · intro r hr
    have hr_pos : 0 < r := hr.1
    have hlap := radialLaplacian_productLimProfile hβ.ne' hm hr_pos
    have hpos : 0 < (2 / β) * radialLaplacian (productLimProfile β m) r := by
      rw [hlap]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hr_pos _)
    exact pos_of_mul_pos_right hpos (by positivity)
  · intro N hN r hr
    rw [radialLaplacian_productSeq_eq β hm hN hr.1]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hr_pos : 0 < r := hr.1
    exact mul_pos (by positivity) (deriv2_prodLog_pos hm _)
  · refine ⟨?_, ?_⟩
    · have ht : Tendsto (fun r : ℝ ↦ β * r ^ (2 / (m : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ β * r ^ (2 / (m : ℝ))) (𝓝[>] 0)
            (𝓝 (β * (0 : ℝ) ^ (2 / (m : ℝ)))) :=
          tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul
            (Real.continuous_rpow_const (by positivity))).continuousAt.tendsto
        rwa [Real.zero_rpow (by positivity), mul_zero] at h0
      exact ht.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
        dsimp only
        rw [deriv_productLimProfile_eq hβ hm le_rfl hr, exp_productLogCoord_div hβ hm le_rfl hr]
        field_simp [hr.ne'])
    · rw [deriv_productLimProfile_eq hβ hm le_rfl zero_lt_one,
        exp_productLogCoord_div hβ hm le_rfl zero_lt_one, Real.one_rpow, mul_one]
      norm_num; ring
  · intro r₁ r₂ hr₁ hr₁₂ _
    obtain ⟨C₁, hC₁⟩ := (deriv_prodLog_sub_exp_isBigO hm).bound
    let C : ℝ := max C₁ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
    have hC₁_ev : ∀ᶠ u : ℝ in atTop,
        |deriv (prodLog m) u - Real.exp (u / (m : ℝ))| ≤ C := by
      filter_upwards [hC₁] with u hu
      simp only [Real.norm_eq_abs, abs_one, mul_one] at hu
      exact hu.trans (le_max_left C₁ 1)
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hC₁_ev
    have hcoord_r₁ : Tendsto (fun N : ℕ ↦ productLogCoord β m N r₁) atTop atTop :=
      tendsto_productLogCoord_atTop hβ hm r₁
    have hU₁_ev : ∀ᶠ N : ℕ in atTop, U₁ ≤ productLogCoord β m N r₁ :=
      hcoord_r₁.eventually_ge_atTop U₁
    have hderiv1_bd : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r ∈ Icc r₁ r₂,
        |deriv (productSeq β m N) r - deriv (productLimProfile β m) r| ≤
          (2 * C / r₁) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hU₁_ev] with N hN hUr₁
      refine ⟨hN, fun r hr ↦ ?_⟩
      have hr_pos : 0 < r := hr₁.trans_le hr.1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hu_ge : U₁ ≤ productLogCoord β m N r := hUr₁.trans (by
        dsimp only [productLogCoord]
        linarith [Real.log_le_log hr₁ hr.1])
      rw [deriv_productSeq_eq β hm N hr_pos, deriv_productLimProfile_eq hβ hm hN hr_pos, ← mul_sub,
        abs_mul, abs_of_pos (by positivity : 0 < 2 / ((N : ℝ) * r))]
      calc (2 / ((N : ℝ) * r)) * |deriv (prodLog m) (productLogCoord β m N r) -
            Real.exp (productLogCoord β m N r / (m : ℝ))|
          ≤ (2 / ((N : ℝ) * r)) * C :=
            mul_le_mul_of_nonneg_left (hU₁ _ hu_ge) (by positivity)
        _ ≤ (2 * C / r₁) / (N : ℝ) := by
            rw [div_mul_eq_mul_div, div_div]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hr.1])
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    · have hsq_tend : Tendsto (fun N : ℕ ↦ (2 * C / r₁) / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      filter_upwards [hderiv1_bd, hsq_tend.eventually (eventually_lt_nhds hε)] with N ⟨hN, hbd⟩
        hlt r hr
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_of_pos hsq_pos]
      have hm1 := mul_le_mul_of_nonneg_left (hbd r hr) hsq_pos.le
      rw [show Real.sqrt (N : ℝ) * ((2 * C / r₁) / (N : ℝ)) =
        (2 * C / r₁) / Real.sqrt (N : ℝ) by
        rw [eq_div_iff hsq_pos.ne', mul_right_comm, Real.mul_self_sqrt hN_pos.le]
        field_simp [hN_pos.ne']] at hm1
      exact hm1.trans_lt hlt
    · have hratio := deriv2_prodLog_ratio_tendsto hm
      let M_lap : ℝ := (2 * β / (m : ℝ)) * (r₂ ^ (2 / (m : ℝ)) / r₁ ^ 2)
      have hM_lap : 0 < M_lap := by
        have hr₂_pos : 0 < r₂ := hr₁.trans_le hr₁₂
        positivity
      have herr2_ev : ∀ᶠ u : ℝ in atTop,
          |deriv (deriv (prodLog m)) u /
            (1 / (m : ℝ) * Real.exp (u / (m : ℝ))) - 1| < ε / (2 * M_lap) := by
        simpa only [Real.dist_eq] using hratio.eventually (Metric.ball_mem_nhds 1 (by positivity))
      obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp herr2_ev
      have hN1_tend : Tendsto (fun N : ℕ ↦ (2 * C / r₁ ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [hderiv1_bd, hcoord_r₁.eventually_ge_atTop U₂,
        hN1_tend.eventually (eventually_lt_nhds (half_pos hε))] with N ⟨hN, hbd1⟩ hUr₂ hNlt r hr
      have hr_pos : 0 < r := hr₁.trans_le hr.1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hu_ge : U₂ ≤ productLogCoord β m N r := hUr₂.trans (by
        dsimp only [productLogCoord]
        linarith [Real.log_le_log hr₁ hr.1])
      have hexp_pos : 0 < 1 / (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ)) := by
        positivity
      have hdiff2 : deriv (deriv (productLimProfile β m)) r - deriv (deriv (productSeq β m N)) r =
          -(2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) *
            (deriv (deriv (prodLog m)) (productLogCoord β m N r) /
              (1 / (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ))) - 1)) +
            (deriv (productSeq β m N) r - deriv (productLimProfile β m) r) / r := by
        rw [deriv2_productSeq_eq β hm hN hr_pos, deriv2_productLimProfile_eq hβ hm hN hr_pos]
        have heq_fac : 4 / ((N : ℝ) * r ^ 2) *
            (1 / (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ))) =
            2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) := by
          rw [exp_productLogCoord_div hβ hm hN hr_pos, Real.rpow_sub hr_pos, Real.rpow_two]
          field_simp [hN_pos.ne', hm_pos.ne', hr_pos.ne']; norm_num
        rw [← heq_fac]
        field_simp [hexp_pos.ne']
        ring
      have hlap_le : 2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) ≤ M_lap := by
        rw [Real.rpow_sub hr_pos, Real.rpow_two]
        have hrpow_le : r ^ (2 / (m : ℝ)) ≤ r₂ ^ (2 / (m : ℝ)) :=
          Real.rpow_le_rpow hr_pos.le hr.2 (by positivity)
        have hsq_le : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁.le hr.1 2
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (Real.rpow_nonneg (hr₁.le.trans hr₁₂) _)
          hrpow_le (sq_pos_of_pos hr₁) hsq_le) (by positivity)
      have hlap_pos : 0 < 2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hr_pos _)
      have hterm1 : |2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2) *
          (deriv (deriv (prodLog m)) (productLogCoord β m N r) /
            (1 / (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ))) - 1)| < ε / 2 := by
        rw [abs_mul, abs_of_pos hlap_pos]
        calc (2 * β / (m : ℝ) * r ^ (2 / (m : ℝ) - 2)) *
              |deriv (deriv (prodLog m)) (productLogCoord β m N r) /
                (1 / (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ))) - 1|
            < M_lap * (ε / (2 * M_lap)) :=
              mul_lt_mul' hlap_le (hU₂ _ hu_ge) (abs_nonneg _) hM_lap
          _ = ε / 2 := by field_simp [hM_lap.ne']
      have hterm2 : |(deriv (productSeq β m N) r - deriv (productLimProfile β m) r) / r| <
          ε / 2 := by
        rw [abs_div, abs_of_pos hr_pos]
        calc |deriv (productSeq β m N) r - deriv (productLimProfile β m) r| / r
            ≤ ((2 * C / r₁) / (N : ℝ)) / r₁ :=
              div_le_div₀ (by positivity) (hbd1 r hr) hr₁ hr.1
          _ = (2 * C / r₁ ^ 2) / (N : ℝ) := by ring
          _ < ε / 2 := hNlt
      rw [Real.dist_eq, hdiff2]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_neg]
      linarith

/-! ### 3. Unnumbered large-$N$ asymptotic (Sec. 1.3, lines 608–613) and Thm. 1.2 specializations -/

/-- Exact large-$N$ asymptotic (unnumbered display, Section 1.3, lines 608–613) linking
`productPotential β m N` to the Mittag-Leffler potential with $b = 1 / m$ and $c = (1 - m) / (2m)$,
together with pointwise convergence of `(productPotential β m N r).toReal` to
`productLimProfile β m r`. -/
theorem tendsto_productPotential_asymptotic {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (productPotential β m N r).toReal -
      (N : ℝ) *
        (mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r).toReal -
      ((m : ℝ) - 1) / 2 * Real.log (β * (N : ℝ) / 2)) atTop (𝓝 (prodLogAsympConst m)) ∧
    Tendsto (fun N : ℕ ↦ (productPotential β m N r).toReal) atTop
      (𝓝 (productLimProfile β m r)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcoord_top := tendsto_productLogCoord_atTop hβ hm r
  have hml_coe : ∀ (N : ℕ),
      mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r =
        ((mittagLefflerLimProfile β (1 / (m : ℝ)) r -
          (2 * ((1 - (m : ℝ)) / (2 * (m : ℝ))) / (N : ℝ)) * Real.log r : ℝ) : EReal) := by
    intro N; rw [mittagLefflerPotential_def]; push_cast; rfl
  have hid : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * (productPotential β m N r).toReal -
        (N : ℝ) *
          (mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r).toReal -
        ((m : ℝ) - 1) / 2 * Real.log (β * (N : ℝ) / 2) =
      prodLog m (productLogCoord β m N r) -
        (m : ℝ) * Real.exp (productLogCoord β m N r / (m : ℝ)) -
        ((m : ℝ) - 1) / (2 * (m : ℝ)) * productLogCoord β m N r := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [productPotential_eq_productSeq hβ hm hN hr, EReal.toReal_coe,
      hml_coe N, EReal.toReal_coe, mittagLefflerLimProfile_def,
      productSeq, exp_productLogCoord_div hβ hm hN hr]
    have hlog_coord : productLogCoord β m N r =
        (m : ℝ) * Real.log (β * (N : ℝ) / 2) + 2 * Real.log r := by
      dsimp only [productLogCoord]; rw [Real.log_pow]
    rw [hlog_coord, show 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) by ring]
    field_simp [hN_pos.ne', hm_pos.ne']; ring
  have hlim1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (productPotential β m N r).toReal -
      (N : ℝ) *
        (mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r).toReal -
      ((m : ℝ) - 1) / 2 * Real.log (β * (N : ℝ) / 2)) atTop (𝓝 (prodLogAsympConst m)) :=
    ((prodLog_tendsto_const hm).comp hcoord_top).congr' (hid.mono fun _ h ↦ h.symm)
  have hml_lim : Tendsto (fun N : ℕ ↦
      (mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r).toReal +
        ((m : ℝ) - 1) / 2 * (Real.log (β * (N : ℝ) / 2) / (N : ℝ)) +
        (prodLogAsympConst m) / (N : ℝ)) atTop (𝓝 (productLimProfile β m r)) := by
    have h1 : Tendsto (fun N : ℕ ↦ productLimProfile β m r -
        2 * ((1 - (m : ℝ)) / (2 * (m : ℝ))) * Real.log r / (N : ℝ))
        atTop (𝓝 (productLimProfile β m r)) := by
      simpa using (tendsto_const_nhds (x := productLimProfile β m r)).sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 : Tendsto (fun N : ℕ ↦ Real.log (β * (N : ℝ) / 2) / (N : ℝ)) atTop (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (zero_lt_one : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have hN_top : Tendsto (fun N : ℕ ↦ β * (N : ℝ) / 2) atTop atTop :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hβ).atTop_div_const two_pos
      have hcomp := (hc.comp hN_top).const_mul (β / 2)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      dsimp only [Function.comp_apply]; field_simp [hN_pos.ne', hβ.ne']
    have h3 : Tendsto (fun N : ℕ ↦ prodLogAsympConst m / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsum := (h1.add (h2.const_mul (((m : ℝ) - 1) / 2))).add h3
    rw [add_zero, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [hml_coe N, EReal.toReal_coe, mittagLefflerLimProfile_def,
      productLimProfile_def, show 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) by ring]
    field_simp [hN_pos.ne', hm_pos.ne']
  have herr_div : Tendsto (fun N : ℕ ↦ ((N : ℝ) * (productPotential β m N r).toReal -
      (N : ℝ) *
        (mittagLefflerPotential β (1 / (m : ℝ)) ((1 - (m : ℝ)) / (2 * (m : ℝ))) N r).toReal -
      ((m : ℝ) - 1) / 2 * Real.log (β * (N : ℝ) / 2) - prodLogAsympConst m) / (N : ℝ))
      atTop (𝓝 0) := by
    have h0 := (tendsto_sub_nhds_zero_iff.mpr hlim1).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h0
  have hlim2 : Tendsto (fun N : ℕ ↦ (productPotential β m N r).toReal) atTop
      (𝓝 (productLimProfile β m r)) := by
    have hcomb := hml_lim.add herr_div
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    field_simp [hN_pos.ne']; ring
  exact ⟨hlim1, hlim2⟩

/-- Theorem 1.2 (i) (Bulk, $\beta = 2$) for the product of $m \ge 1$ complex Ginibre matrices. -/
theorem tendsto_product_complexNumberVariance_bulk {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ 2 / Real.sqrt ((N : ℝ) * ((1 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2))) *
        complexNumberVariance N (productPotential 2 m N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have h := tendsto_complexNumberVariance_bulk (isSuitablePotential_product two_pos hm) ha
  have hlap : radialLaplacian (productLimProfile 2 m) a =
      (1 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2) := by
    have h1 := radialLaplacian_productLimProfile two_ne_zero hm ha.1
    simpa only [div_self (two_ne_zero (α := ℝ)), one_mul] using h1
  simpa only [hlap] using h

/-- Theorem 1.2 (ii) (Edge, $\beta = 2$) for the product of $m \ge 1$ complex Ginibre matrices. -/
theorem tendsto_product_complexNumberVariance_edge {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    Tendsto (fun N : ℕ ↦ 2 / Real.sqrt ((N : ℝ) * (1 / (m : ℝ))) *
        complexNumberVariance N (productPotential 2 m N)
          (1 - S / Real.sqrt (2 * (1 / (m : ℝ)) * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have h := tendsto_complexNumberVariance_edge (isSuitablePotential_product two_pos hm) S
  have hlap : radialLaplacian (productLimProfile 2 m) 1 = 1 / (m : ℝ) := by
    have h1 := radialLaplacian_productLimProfile two_ne_zero hm zero_lt_one
    simpa only [div_self (two_ne_zero (α := ℝ)), one_mul, Real.one_rpow, mul_one] using h1
  simpa only [hlap] using h

/-- Theorem 1.2 (i) (Bulk, $\beta = 4$) for the product of $m \ge 1$ symplectic Ginibre matrices. -/
theorem tendsto_product_symplecticNumberVariance_bulk {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ 4 / Real.sqrt ((N : ℝ) * ((2 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2))) *
        symplecticNumberVariance N (productPotential 4 m N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have h := tendsto_symplecticNumberVariance_bulk
    (isSuitablePotential_product (by norm_num : (0 : ℝ) < 4) hm) ha
  have hlap : radialLaplacian (productLimProfile 4 m) a =
      (2 / (m : ℝ)) * a ^ (2 / (m : ℝ) - 2) := by
    have h1 := radialLaplacian_productLimProfile (by norm_num : (4 : ℝ) ≠ 0) hm ha.1
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num] at h1
    linear_combination 2 * h1
  simpa only [hlap] using h

/-- Theorem 1.2 (ii) (Edge, $\beta = 4$) for the product of $m \ge 1$ symplectic Ginibre
matrices. -/
theorem tendsto_product_symplecticNumberVariance_edge {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    Tendsto (fun N : ℕ ↦ 4 / Real.sqrt ((N : ℝ) * (2 / (m : ℝ))) *
        symplecticNumberVariance N (productPotential 4 m N)
          (1 - S / Real.sqrt (4 / (m : ℝ) * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have h := tendsto_symplecticNumberVariance_edge
    (isSuitablePotential_product (by norm_num : (0 : ℝ) < 4) hm) S
  have hlap : radialLaplacian (productLimProfile 4 m) 1 = 2 / (m : ℝ) := by
    have h1 := radialLaplacian_productLimProfile (by norm_num : (4 : ℝ) ≠ 0) hm zero_lt_one
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.one_rpow, mul_one] at h1
    linear_combination 2 * h1
  simpa only [hlap, show ∀ N : ℕ, 2 * (2 / (m : ℝ)) * (N : ℝ) = 4 / (m : ℝ) * (N : ℝ) from
    fun _ ↦ by ring] using h

/-- For $m = 1$ and $\mathcal{T} > 0$, `productComplexExpectedLimit 1 T` coincides with the
Mittag-Leffler limit series `\eqref{EN ML micro}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 639). -/
theorem productComplexExpectedLimit_one_eq_mittagLeffler {T : ℝ} (hT : 0 < T) :
    productComplexExpectedLimit 1 T = ∑' k : ℕ,
      TauCeti.regularizedGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (2 / (2 * 1) * T ^ (2 * 1)) := by
  calc productComplexExpectedLimit 1 T
      = T ^ 2 := productComplexExpectedLimit_one hT
    _ = ∑' k : ℕ, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (T ^ 2) :=
        (tsum_regularizedGamma_add_one (sq_nonneg T)).symm
    _ = _ := tsum_congr fun k ↦ by congr 1 <;> (push_cast; norm_num)

/-- For $m = 1$ and $\mathcal{T} > 0$, `productComplexVarianceLimit 1 T` coincides with the
Mittag-Leffler limit series `\eqref{VN ML micro}` at $(b, c) = (1, 0)$ (`ABEv2.tex`, line 639). -/
theorem productComplexVarianceLimit_one_eq_mittagLeffler {T : ℝ} (hT : 0 < T) :
    productComplexVarianceLimit 1 T = ∑' k : ℕ,
      TauCeti.regularizedGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (2 / (2 * 1) * T ^ (2 * 1)) *
      Real.regularizedUpperGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (2 / (2 * 1) * T ^ (2 * 1)) := by
  rw [productComplexVarianceLimit_one hT]
  refine tsum_congr fun k ↦ by congr 2 <;> (push_cast; norm_num)

/-- For $m = 1$ and $\mathcal{T} > 0$, `productSymplecticExpectedLimit 1 T` coincides with the
symplectic Mittag-Leffler limit series `\eqref{EN ML micro}` at $(b, c) = (1, 0)$ (`ABEv2.tex`,
line 639). -/
theorem productSymplecticExpectedLimit_one_eq_mittagLeffler {T : ℝ} (hT : 0 < T) :
    productSymplecticExpectedLimit 1 T = ∑' k : ℕ,
      TauCeti.regularizedGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (4 / (2 * 1) * T ^ (2 * 1)) := by
  calc productSymplecticExpectedLimit 1 T
      = T ^ 2 - (1 - Real.exp (-4 * T ^ 2)) / 4 := productSymplecticExpectedLimit_one hT
    _ = ∑' k : ℕ, TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) (2 * T ^ 2) :=
        (tsum_regularizedGamma_two_mul_add_two (sq_nonneg T)).symm
    _ = _ := tsum_congr fun k ↦ by
        congr 1
        · push_cast; ring
        · norm_num

/-- For $m = 1$ and $\mathcal{T} > 0$, `productSymplecticVarianceLimit 1 T` coincides with the
symplectic Mittag-Leffler limit series `\eqref{VN ML micro}` at $(b, c) = (1, 0)$ (`ABEv2.tex`,
line 639). -/
theorem productSymplecticVarianceLimit_one_eq_mittagLeffler {T : ℝ} (hT : 0 < T) :
    productSymplecticVarianceLimit 1 T = ∑' k : ℕ,
      TauCeti.regularizedGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (4 / (2 * 1) * T ^ (2 * 1)) *
      Real.regularizedUpperGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * 0) / (2 * 1))
        (4 / (2 * 1) * T ^ (2 * 1)) := by
  rw [productSymplecticVarianceLimit_one hT]
  refine tsum_congr fun k ↦ congrArg₂ (· * ·) ?_ ?_
  · congr 1
    · push_cast; ring
    · norm_num
  · congr 1
    · push_cast; ring
    · norm_num

end Papers.arxiv_2206_08815
