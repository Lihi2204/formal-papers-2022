module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14987.MalliavinCalculus
public import Papers.arxiv_2208_14987.PolymerEndpoint
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Malliavin Derivative and Initial Gaussian Law of Smoothed KPZ Slopes

Malliavin derivative pairing for the smoothed KPZ slope $X_t(\phi_2)$ (`Eq. (2.6)`), Cameron–Martin
shifted quenched polymer moment bounds, $L^2(P)$ regularity of $X_t(\phi)$ and finite first moments
of `slopeJointLaw` / `slopeProductLaw`, and the initial Gaussian law $X_0(\phi) \sim
\mathcal{N}(0, \sigma^2 \|\phi\|_{L^2}^2)$ for `arXiv:2208.14987v1` (*On the two-point function
of the one-dimensional KPZ equation* by Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `quenchedExpectation_abs_shift_le`: uniform Cameron–Martin shift bound for
  $E_{z,t}[|Y|](\tau_{\varepsilon h}\omega)$ for $|\varepsilon| < 1$.
* `exists_support_bounds_contDiff_one`: compact-interval support and derivative bounds for
  $\phi \in C_c^1(\mathbb{R})$.
* `inner_malliavinDeriv_kpzSlope_eq`: pairing $\langle DX_t(\phi_2), \phi_1 \rangle =
  -\sigma \int_{\mathbb{R}} \phi'_2(z) E_{z,t}[\psi_1(Y)]\,\mathrm{d}z$ (`Eq. (2.6)`,
  `\label{Fub}`).
* `kpzSlope_zero_ae_eq_isonormal`, `hasLaw_kpzSlope_zero`: almost-sure representation
  $X_0(\phi) = \sigma I(\phi)$ and initial Gaussian law
  $\mathcal{N}(0, \sigma^2 \|\phi\|_{L^2}^2)$.
* `memLp_kpzSlope`, `isProbabilityMeasure_slopeJointLaw`, `isProbabilityMeasure_slopeProductLaw`,
  `hasFiniteMoment_slopeJointLaw`, `hasFiniteMoment_slopeProductLaw`: $L^2(P)$ regularity and
  finite first moments on Euclidean $\mathbb{R}^2$.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Section `2`, Eq. `(2.6)` (`\label{Fub}`): `inner_malliavinDeriv_kpzSlope_eq`.
  - Section `2`, line `364`: `kpzSlope_zero_ae_eq_isonormal`, `hasLaw_kpzSlope_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

section KPZSlopeMalliavin

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-- Uniform Cameron–Martin shift bound for `quenchedExpectation Z W σ z t (fun y ↦ |y|)` when
`|ε| < 1`. -/
theorem quenchedExpectation_abs_shift_le (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) {z : ℝ} (ω : Ω) (h : Lp ℝ 2 (volume : Measure ℝ))
    {ε : ℝ} (hε : |ε| < 1) {C₁ C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₁ : quenchedExpectation Z W σ z t (fun y ↦ Real.exp ((|σ| * ‖h‖ + 1) * |y|)) ω ≤ C₁)
    (hC₂ : quenchedExpectation Z W σ z t (fun y ↦ Real.exp ((|σ| * ‖h‖) * |y|)) ω ≤ C₂) :
    quenchedExpectation Z W σ z t (fun y ↦ |y|) (τ (ε • h) ω) ≤
      Real.exp (2 * |σ| * ‖h‖) * C₁ * C₂ := by
  let M : ℝ := |σ| * ‖h‖
  have hC₁_nn : 0 ≤ C₁ := (show 0 ≤ quenchedExpectation Z W σ z t
      (fun y ↦ Real.exp ((|σ| * ‖h‖ + 1) * |y|)) ω by
    rw [quenchedExpectation_def]; exact integral_nonneg fun y ↦
      mul_nonneg (Real.exp_pos _).le (quenchedDensity_nonneg hZ ht z y ω)).trans hC₁
  have hqd : ∀ (y : ℝ) (ω' : Ω), Z t z y ω' * Real.exp (σ * W y ω') =
      shePartition Z W σ t z ω' * quenchedDensity Z W σ z t y ω' := fun y ω' ↦ by
    rw [quenchedDensity_def, mul_div_cancel₀ _ (shePartition_pos hZ ht z ω').ne']
  have hshift_dens : ∀ y : ℝ, Z t z y (τ (ε • h) ω) * Real.exp (σ * W y (τ (ε • h) ω)) =
        (Z t z y ω * Real.exp (σ * W y ω)) *
          Real.exp (σ * (ε * inner ℝ (signedIndicatorLp y) h)) := fun y ↦ by
    rw [hZ.shift_invariant_kernel ht z y (ε • h) ω, hZ.wiener_shift (ε • h) y ω,
      inner_smul_right, mul_comm ε, mul_add, Real.exp_add]; ring
  have harg_bound : ∀ y : ℝ, |σ * (ε * inner ℝ (signedIndicatorLp y) h)| ≤ M + M * |y| := fun y ↦ by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hε.le (abs_inner_signedIndicatorLp_le y h)
      (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans (by dsimp [M]; ring_nf; rfl)
  have hnum_le : (∫ y : ℝ, |y| * (Z t z y (τ (ε • h) ω) * Real.exp (σ * W y (τ (ε • h) ω)))) ≤
      shePartition Z W σ t z ω * (Real.exp M * C₁) := by
    have hint_l : Integrable (fun y : ℝ ↦
        |y| * (Z t z y (τ (ε • h) ω) * Real.exp (σ * W y (τ (ε • h) ω)))) volume := by
      rw [show (fun y : ℝ ↦ |y| * (Z t z y (τ (ε • h) ω) * Real.exp (σ * W y (τ (ε • h) ω)))) =
          fun y ↦ shePartition Z W σ t z (τ (ε • h) ω) *
            (|y| * quenchedDensity Z W σ z t y (τ (ε • h) ω)) from funext fun y ↦ by
          rw [hqd y (τ (ε • h) ω)]; ring]
      exact (integrable_abs_mul_quenchedDensity hZ ht z (τ (ε • h) ω)).const_mul _
    refine (integral_mono hint_l ((integrable_exp_mul_quenchedDensity hZ ht z (M + 1) ω).const_mul
      (shePartition Z W σ t z ω * Real.exp M)) fun y ↦ ?_).trans
      (by rw [integral_const_mul, ← quenchedExpectation_def, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC₁ (Real.exp_pos M).le)
            (shePartition_pos hZ ht z ω).le)
    rw [hshift_dens y, show shePartition Z W σ t z ω * Real.exp M *
        (Real.exp ((M + 1) * |y|) * quenchedDensity Z W σ z t y ω) =
      Real.exp (1 * |y|) * ((Z t z y ω * Real.exp (σ * W y ω)) *
        (Real.exp M * Real.exp (M * |y|))) from by rw [hqd y ω, add_mul, Real.exp_add]; ring,
      one_mul]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |y|))
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ((le_abs_self _).trans (harg_bound y))).trans
        (by rw [Real.exp_add])) (mul_nonneg (hZ.kernel_pos ht z y ω).le (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg (hZ.kernel_pos ht z y ω).le (Real.exp_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le
  have hden_ge : shePartition Z W σ t z ω * (Real.exp (-M) * C₂⁻¹) ≤
      shePartition Z W σ t z (τ (ε • h) ω) := by
    have hmem_half : ∀ r : ℝ, MemLp (fun y : ℝ ↦
        Real.exp (r * |y| / 2) * Real.sqrt (quenchedDensity Z W σ z t y ω)) 2 volume := fun r ↦ by
      have := measurable_quenchedDensity hZ ht z ω; rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine (integrable_exp_mul_quenchedDensity hZ ht z r ω).congr (Eventually.of_forall fun y ↦
        ?_)
      dsimp only
      rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (quenchedDensity_nonneg hZ ht z y ω)]; ring_nf
    have hnorm_half : ∀ r : ℝ, ‖(hmem_half r).toLp _‖ ^ 2 =
        quenchedExpectation Z W σ z t (fun y ↦ Real.exp (r * |y|)) ω := fun r ↦ by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ((hmem_half r).coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      rw [hy, RCLike.inner_apply, conj_trivial, mul_mul_mul_comm, ← Real.exp_add,
        Real.mul_self_sqrt (quenchedDensity_nonneg hZ ht z y ω)]; ring_nf
    have hcs_inner : inner ℝ ((hmem_half M).toLp _) ((hmem_half (-M)).toLp _) = 1 := by
      rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (integral_quenchedDensity_eq_one hZ ht z ω)
      filter_upwards [(hmem_half M).coeFn_toLp, (hmem_half (-M)).coeFn_toLp] with y hy₁ hy₂
      rw [hy₁, hy₂, RCLike.inner_apply, conj_trivial, mul_mul_mul_comm, ← Real.exp_add,
        Real.mul_self_sqrt (quenchedDensity_nonneg hZ ht z y ω),
        show -M * |y| / 2 + M * |y| / 2 = 0 by ring, Real.exp_zero, one_mul]
    have hcs : 1 ≤ C₂ * quenchedExpectation Z W σ z t (fun y ↦ Real.exp (-M * |y|)) ω := by
      have hle := real_inner_le_norm ((hmem_half M).toLp _) ((hmem_half (-M)).toLp _)
      rw [hcs_inner] at hle; have hsq := pow_le_pow_left₀ zero_le_one hle 2
      rw [one_pow, mul_pow, hnorm_half M, hnorm_half (-M)] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hC₂ (by
        rw [quenchedExpectation_def]; exact integral_nonneg fun y ↦
          mul_nonneg (Real.exp_pos _).le (quenchedDensity_nonneg hZ ht z y ω)))
    rw [shePartition_def]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((inv_le_iff_one_le_mul₀' hC₂_pos).mpr hcs) (Real.exp_pos _).le)
      (shePartition_pos hZ ht z ω).le).trans ?_
    rw [quenchedExpectation_def, ← mul_assoc, ← integral_const_mul]
    refine integral_mono ((integrable_exp_mul_quenchedDensity hZ ht z (-M) ω).const_mul _)
      (by simpa using integrable_kernel_exp_mul_wiener hZ ht z 0 (τ (ε • h) ω)) fun y ↦ ?_
    rw [hshift_dens y, show shePartition Z W σ t z ω * Real.exp (-M) *
        (Real.exp (-M * |y|) * quenchedDensity Z W σ z t y ω) =
      (Z t z y ω * Real.exp (σ * W y ω)) * Real.exp (-M + -M * |y|) from by
      rw [hqd y ω, Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have h1 := neg_le_of_abs_le (harg_bound y); linarith))
      (mul_nonneg (hZ.kernel_pos ht z y ω).le (Real.exp_pos _).le)
  rw [quenchedExpectation_def]; simp_rw [quenchedDensity_def, ← mul_div_assoc]
  rw [integral_div, div_le_iff₀ (shePartition_pos hZ ht z (τ (ε • h) ω))]
  refine hnum_le.trans ?_
  have hexp_eq : Real.exp (2 * |σ| * ‖h‖) * Real.exp (-M) = Real.exp M := by
    rw [← Real.exp_add]; congr 1; dsimp [M]; ring
  calc shePartition Z W σ t z ω * (Real.exp M * C₁)
      = shePartition Z W σ t z ω * ((Real.exp (2 * |σ| * ‖h‖) * Real.exp (-M)) * C₁) *
          (C₂ * C₂⁻¹) := by rw [hexp_eq, mul_inv_cancel₀ hC₂_pos.ne', mul_one]
    _ = (Real.exp (2 * |σ| * ‖h‖) * C₁ * C₂) *
          (shePartition Z W σ t z ω * (Real.exp (-M) * C₂⁻¹)) := by ring
    _ ≤ (Real.exp (2 * |σ| * ‖h‖) * C₁ * C₂) * shePartition Z W σ t z (τ (ε • h) ω) :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC₁_nn) hC₂_pos.le)

/-- Joint `AEStronglyMeasurable` regularity on `volume.prod μ` for a family `f : ℝ → α → ℝ` that
is `AEStronglyMeasurable` in `a` for each `x` and left-continuous in `x` for each `a`. -/
theorem aemeasurable_uncurry_of_tendsto_nhdsLT {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℝ → α → ℝ}
    (hf_meas : ∀ x : ℝ, AEStronglyMeasurable (f x) μ)
    (hf_left : ∀ (x : ℝ) (a : α), Tendsto (fun u : ℝ ↦ f u a) (𝓝[<] x) (𝓝 (f x a))) :
    AEStronglyMeasurable (Function.uncurry f) (volume.prod μ) := by
  let approx : ℕ → ℝ × α → ℝ := fun n p ↦ f (((⌈p.1 * (2 : ℝ) ^ n⌉ - 1 : ℝ) / (2 : ℝ) ^ n)) p.2
  have hlim : Tendsto approx atTop (𝓝 (Function.uncurry f)) := by
    rw [tendsto_pi_nhds]; rintro ⟨x, a⟩
    have hstep_lt : ∀ n : ℕ, ((⌈x * (2 : ℝ) ^ n⌉ - 1 : ℝ) / (2 : ℝ) ^ n) < x := fun n ↦ by
      rw [div_lt_iff₀ (by positivity)]; linarith [Int.ceil_lt_add_one (x * (2 : ℝ) ^ n)]
    have hstep_ge : ∀ n : ℕ, x - 1 / (2 : ℝ) ^ n ≤
        ((⌈x * (2 : ℝ) ^ n⌉ - 1 : ℝ) / (2 : ℝ) ^ n) := fun n ↦ by
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      linarith [Int.le_ceil (x * (2 : ℝ) ^ n)]
    have hsub_lim : Tendsto (fun n : ℕ ↦ x - 1 / (2 : ℝ) ^ n) atTop (𝓝 x) := by
      have hp : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [one_div_pow] using tendsto_const_nhds.sub hp
    exact (hf_left x a).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_lim tendsto_const_nhds hstep_ge
        (fun n ↦ (hstep_lt n).le)) (Eventually.of_forall hstep_lt))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (Eventually.of_forall fun p ↦ tendsto_pi_nhds.mp hlim p)
  rw [show approx n = fun p : ℝ × α ↦
      ∑' k : ℤ, (Set.Ioc (((k - 1 : ℝ) / (2 : ℝ) ^ n)) ((k : ℝ) / (2 : ℝ) ^ n)).indicator
        (fun _ : ℝ ↦ (1 : ℝ)) p.1 * f ((k - 1 : ℝ) / (2 : ℝ) ^ n) p.2 from by
      ext ⟨x, a⟩; set k₀ := ⌈x * (2 : ℝ) ^ n⌉
      have hmem₀ : x ∈ Set.Ioc (((k₀ - 1 : ℝ) / (2 : ℝ) ^ n)) ((k₀ : ℝ) / (2 : ℝ) ^ n) := by
        rw [Set.mem_Ioc, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
        exact ⟨by dsimp [k₀]; linarith [Int.ceil_lt_add_one (x * (2 : ℝ) ^ n)],
          by dsimp [k₀]; exact Int.le_ceil (x * (2 : ℝ) ^ n)⟩
      rw [tsum_eq_single k₀]
      · simp [approx, k₀, hmem₀]
      · intro k hk
        have hnot : x ∉ Set.Ioc (((k - 1 : ℝ) / (2 : ℝ) ^ n)) ((k : ℝ) / (2 : ℝ) ^ n) := fun hm ↦ by
          have h1 : k - 1 < k₀ := by
            exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (hm.1.trans_le hmem₀.2)
          have h2 : k₀ - 1 < k := by
            exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (hmem₀.1.trans_le hm.2)
          omega
        simp [hnot]]
  exact AEStronglyMeasurable.tsum fun k ↦
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).aestronglyMeasurable.mul
      (hf_meas _).comp_snd

/-- Borel measurability of
`z ↦ quenchedExpectation Z W σ z t (fun y ↦ ⟪signedIndicatorLp y, h⟫) ω`. -/
theorem measurable_quenchedExpectation_inner_right
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t)
    (h : Lp ℝ 2 (volume : Measure ℝ)) (ω : Ω) :
    Measurable (fun z : ℝ ↦
      quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω) := by
  have hlim : Tendsto (fun (n : ℕ) (z : ℝ) ↦
      ((n + 1 : ℝ) / σ) * (kpzHeight Z W σ t z (τ ((1 / (n + 1 : ℝ)) • h) ω) -
        kpzHeight Z W σ t z ω)) atTop
      (𝓝 fun z : ℝ ↦
        quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω) := by
    rw [tendsto_pi_nhds]; intro z; have hd := hasDerivAt_kpzHeight_shift hZ ht z ω h 0
    rw [zero_smul, quenchedExpectation_shift_zero hZ ht] at hd
    have hmul := (tendsto_const_nhds (x := (1 / σ))).mul ((hd.tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ (div_pos zero_lt_one (Nat.cast_add_one_pos n)).ne')))
    rw [one_div, inv_mul_cancel_left₀ hZ.sigma_pos.ne'] at hmul
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_smul, zero_add, smul_eq_mul, kpzHeight_shift_zero hZ ht]
    field_simp
  exact measurable_of_tendsto_metrizable (fun n ↦ measurable_const.mul
    ((hZ.height_continuous ht _).measurable.sub (hZ.height_continuous ht _).measurable)) hlim

/-- Any `AEStronglyMeasurable` function `f : ℝ → ℝ` bounded by `C` on `[-R, R]` and vanishing
outside `[-R, R]` is Lebesgue integrable. -/
theorem integrable_of_Icc_bound {f : ℝ → ℝ} (R C : ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_out : ∀ z ∉ Set.Icc (-R) R, f z = 0)
    (hf_bound : ∀ z ∈ Set.Icc (-R) R, |f z| ≤ C) : Integrable f volume := by
  refine ((integrableOn_const (μ := volume) (C := C)
    (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator
    (s := Set.Icc (-R) R) measurableSet_Icc).mono' hf_meas (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Set.Icc (-R) R
  · simpa [hz] using hf_bound z hz
  · simp [hz, hf_out z hz]

/-- Integral bound `|∫ z, f z| ≤ C * (2 * R)` for a function supported on `[-R, R]` and bounded by
`C`. -/
theorem abs_integral_le_of_Icc_bound {f : ℝ → ℝ} {R C : ℝ} (hR : 0 ≤ R)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_out : ∀ z ∉ Set.Icc (-R) R, f z = 0)
    (hf_bound : ∀ z ∈ Set.Icc (-R) R, |f z| ≤ C) :
    |∫ z : ℝ, f z| ≤ C * (2 * R) := by
  have hint := integrable_of_Icc_bound R C hf_meas hf_out hf_bound
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs
    ((integrableOn_const (μ := volume) (C := C)
      (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator
      (s := Set.Icc (-R) R) measurableSet_Icc) fun z ↦ ?_).trans_eq ?_)
  · by_cases hz : z ∈ Set.Icc (-R) R
    · simpa [hz] using hf_bound z hz
    · simp [hz, hf_out z hz]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

private lemma integrableOn_Ioc_const (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc a b) volume :=
  integrableOn_const (hs := measure_Ioc_lt_top.ne)

/-- Borel measurability of `z ↦ quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω`. -/
theorem measurable_quenchedExpectation_signedIndicator_right
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (u : ℝ) (ω : Ω) :
    Measurable (fun z : ℝ ↦ quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos zero_lt_one (Nat.cast_add_one_pos n)
  let h_n : ℕ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun n ↦ (n + 1 : ℝ) • (signedIndicatorLp u - signedIndicatorLp (u - δ n))
  refine measurable_of_tendsto_metrizable
    (fun n ↦ measurable_quenchedExpectation_inner_right hZ ht (h_n n) ω)
    (tendsto_pi_nhds.mpr fun z ↦ ?_)
  have hint_q : Integrable (fun y : ℝ ↦ quenchedDensity Z W σ z t y ω) volume := by
    simpa using integrable_exp_mul_quenchedDensity hZ ht z 0 ω
  have hG_eq : ∀ n : ℕ,
      quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) (h_n n)) ω =
        ∫ y : ℝ, ((n + 1 : ℝ) * ∫ w in Set.Ioc (u - δ n) u, signedIndicator y w) *
          quenchedDensity Z W σ z t y ω := fun n ↦ by
    rw [quenchedExpectation_def]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hdiff : inner ℝ (signedIndicatorLp y) (signedIndicatorLp u) -
        inner ℝ (signedIndicatorLp y) (signedIndicatorLp (u - δ n)) =
        ∫ w in Set.Ioc (u - δ n) u, signedIndicator y w := by
      rw [← inner_sub_right, inner_signedIndicatorLp_eq]
      have hae : (fun w : ℝ ↦ signedIndicator y w *
          (signedIndicatorLp u - signedIndicatorLp (u - δ n)) w) =ᵐ[volume]
          (Set.Ioc (u - δ n) u).indicator (signedIndicator y) := by
        filter_upwards [Lp.coeFn_sub (signedIndicatorLp u) (signedIndicatorLp (u - δ n)),
          coeFn_signedIndicatorLp u, coeFn_signedIndicatorLp (u - δ n)] with w hsub hu1 hu2
        rw [hsub, Pi.sub_apply, hu1, hu2, signedIndicator_sub_sub (hδ_pos n) w,
          Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc]
    dsimp [h_n]; rw [inner_smul_right, inner_sub_right, hdiff]
  simp_rw [hG_eq]; rw [quenchedExpectation_def]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ quenchedDensity Z W σ z t y ω)
    (fun n ↦ ?_) hint_q (fun n ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
  · have hm_int : Measurable (fun y : ℝ ↦ ∫ w in Set.Ioc (u - δ n) u, signedIndicator y w) :=
      (measurable_uncurry_signedIndicator.comp
        (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
    exact ((measurable_const.mul hm_int).mul (measurable_quenchedDensity hZ ht z
      ω)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω), abs_mul,
      abs_of_nonneg (Nat.cast_add_one_pos n).le]
    have hbox : |∫ w in Set.Ioc (u - δ n) u, signedIndicator y w| ≤ δ n :=
      abs_integral_le_integral_abs.trans ((setIntegral_mono_on
        (memLp_integrableOn_Ioc (memLp_signedIndicator y) (u - δ n) u).norm
        (integrableOn_Ioc_const (u - δ n) u 1)
        measurableSet_Ioc fun w _ ↦ abs_signedIndicator_le_one y w).trans_eq (by
          simp [Measure.real, Real.volume_Ioc, (hδ_pos n).le]))
    have hmul1 : (n + 1 : ℝ) * |∫ w in Set.Ioc (u - δ n) u, signedIndicator y w| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hbox (Nat.cast_add_one_pos n).le).trans_eq
        (mul_one_div_cancel (Nat.cast_add_one_pos n).ne')
    exact (mul_le_mul_of_nonneg_right hmul1 (quenchedDensity_nonneg hZ ht z y ω)).trans_eq
      (one_mul _)
  · refine Tendsto.mul ?_ tendsto_const_nhds
    have hlim_u : Tendsto (fun n : ℕ ↦ u - δ n) atTop (𝓝[<] u) := by
      dsimp [δ]; exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := u)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun n ↦ sub_lt_self u (hδ_pos n))
    let a : ℝ := max (if 0 < u then 0 else u - 1) (if y < u then y else u - 1)
    have ha : a < u := max_lt (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    have ht_si := (tendsto_signedIndicator_nhdsLT y u).comp hlim_u
    rw [Metric.tendsto_atTop] at ht_si ⊢
    intro ε hε; rcases ht_si ε hε with ⟨N₁, hN₁⟩
    rcases Filter.eventually_atTop.mp (hlim_u.eventually (Ioo_mem_nhdsLT ha)) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hc : (n + 1 : ℝ) * ∫ _ in Set.Ioc (u - δ n) u, signedIndicator y u =
        signedIndicator y u := by
      simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_sub_cancel,
        ENNReal.toReal_ofReal (hδ_pos n).le, δ]; field_simp [(Nat.cast_add_one_pos n).ne']
    have hsub_le : dist ((n + 1 : ℝ) * ∫ w in Set.Ioc (u - δ n) u, signedIndicator y w)
        (signedIndicator y u) ≤
        (n + 1 : ℝ) * ∫ w in Set.Ioc (u - δ n) u, |signedIndicator y w - signedIndicator y u| := by
      conv_lhs => rw [Real.dist_eq, ← hc]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_add_one_pos n).le, ← integral_sub
          (memLp_integrableOn_Ioc (memLp_signedIndicator y) (u - δ n) u)
          (integrableOn_Ioc_const (u - δ n) u (signedIndicator y u))]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Nat.cast_add_one_pos n).le
    refine hsub_le.trans_lt (lt_of_le_of_lt ?_ (hN₁ n (le_of_max_le_left hn)))
    have ha_lt : a < u - δ n := (hN₂ n (le_of_max_le_right hn)).1
    have hpt : ∀ w ∈ Set.Ioc (u - δ n) u,
        |signedIndicator y w - signedIndicator y u| ≤
          |signedIndicator y (u - δ n) - signedIndicator y u| := fun w hw ↦ by
      have ha0 : (if 0 < u then (0 : ℝ) else u - 1) < u - δ n := (le_max_left _ _).trans_lt ha_lt
      have hay : (if y < u then y else u - 1) < u - δ n := (le_max_right _ _).trans_lt ha_lt
      have hww : signedIndicator y w = signedIndicator y (u - δ n) := by
        rcases lt_trichotomy 0 y with hy | rfl | hy
        · rw [signedIndicator_of_pos hy, signedIndicator_of_pos hy]
          simp only [Set.indicator_apply, Pi.one_apply]
          split_ifs <;> simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at * <;>
            (split_ifs at ha0 <;> split_ifs at hay) <;> norm_num <;>
            (rcases ‹_ ∨ _› with h' | h') <;> linarith [hw.1, hw.2]
        · simp [signedIndicator_zero]
        · rw [signedIndicator_of_neg hy, signedIndicator_of_neg hy]
          simp only [Set.indicator_apply, Pi.one_apply]
          split_ifs <;> simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at * <;>
            (split_ifs at ha0 <;> split_ifs at hay) <;> norm_num <;>
            (rcases ‹_ ∨ _› with h' | h') <;> linarith [hw.1, hw.2]
      simp [hww]
    set C_diff : ℝ := |signedIndicator y (u - δ n) - signedIndicator y u|
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
      ((memLp_integrableOn_Ioc (memLp_signedIndicator y) (u - δ n) u).sub
        (integrableOn_Ioc_const (u - δ n) u (signedIndicator y u))).norm
      (integrableOn_Ioc_const (u - δ n) u C_diff)
      measurableSet_Ioc hpt) (Nat.cast_add_one_pos n).le).trans_eq ?_
    simp only [C_diff, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      sub_sub_cancel, ENNReal.toReal_ofReal (hδ_pos n).le, δ, Real.dist_eq, Function.comp_apply]
    field_simp [(Nat.cast_add_one_pos n).ne']

private lemma aemeasurable_uncurry_quenchedExpectation_signedIndicator
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    AEStronglyMeasurable (Function.uncurry fun u z : ℝ ↦
      quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) (volume.prod volume) :=
  aemeasurable_uncurry_of_tendsto_nhdsLT
    (fun u ↦ (measurable_quenchedExpectation_signedIndicator_right hZ ht u ω).aestronglyMeasurable)
    (fun u z ↦ tendsto_integral_filter_of_dominated_convergence
      (F := fun v y ↦ signedIndicator y v * quenchedDensity Z W σ z t y ω)
      (fun y ↦ quenchedDensity Z W σ z t y ω)
      (Eventually.of_forall fun v ↦
        ((measurable_uncurry_signedIndicator.comp (measurable_const.prodMk measurable_id)).mul
          (measurable_quenchedDensity hZ ht z ω)).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
        exact (mul_le_mul_of_nonneg_right (abs_signedIndicator_le_one y v)
          (quenchedDensity_nonneg hZ ht z y ω)).trans_eq (one_mul _))
      (by simpa using integrable_exp_mul_quenchedDensity hZ ht z 0 ω)
      (Eventually.of_forall fun y ↦ (tendsto_signedIndicator_nhdsLT y u).mul tendsto_const_nhds))

/-- Compact support interval `(-R, R)` and uniform derivative bound `|deriv φ z| ≤ M` for
`φ ∈ C_c^1(ℝ)`. -/
theorem exists_support_bounds_contDiff_one {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ tsupport φ ⊆ Set.Ioo (-R) R ∧ (∀ z ∉ Set.Ioo (-R) R, φ z = 0) ∧
      (∀ z ∉ Set.Icc (-R) R, deriv φ z = 0) ∧
      (∀ z, |deriv φ z| ≤ M) := by
  rcases hc.isCompact.isBounded.subset_ball 0 with ⟨r, hr⟩
  set R : ℝ := max r 1
  have hsupp : tsupport φ ⊆ Set.Ioo (-R) R := fun z hz ↦ by
    have hdist := hr hz; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hdist
    exact ⟨by linarith [le_max_left r 1], by linarith [le_max_left r 1]⟩
  have hd_out : ∀ z ∉ Set.Icc (-R) R, deriv φ z = 0 := fun z hz ↦ by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hz
      (Set.Ioo_subset_Icc_self (hsupp hts))).deriv_eq
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous_deriv le_rfl).continuousOn with ⟨M', hM'⟩
  refine ⟨R, max M' 0, lt_of_lt_of_le zero_lt_one (le_max_right r 1), le_max_right M' 0, hsupp,
    fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ hz (hsupp hts), hd_out, fun z ↦ ?_⟩
  by_cases hz : z ∈ Set.Icc (-R) R
  · exact (hM' z hz).trans (le_max_left M' 0)
  · simp [hd_out z hz]

/-- Pairing of the Malliavin derivative of the smoothed KPZ slope $X_t(\phi_2)$ ($t > 0$) with
$\phi_1 \in C_c^1(\mathbb{R})$ (Eq. `(2.6)`). -/
theorem inner_malliavinDeriv_kpzSlope_eq
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁) (ω : Ω) :
    inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp =
      -σ * ∫ z : ℝ, deriv φ₂ z * quenchedExpectation Z W σ z t (primitiveZero φ₁) ω := by
  rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, hsupp₂, _, hd_out, hM_φ_bound⟩
  have hquench : ∀ M : ℝ, ∃ C : ℝ, ∀ z ∈ tsupport φ₂,
      quenchedExpectation Z W σ z t (fun y ↦ Real.exp (M * |y|)) ω ≤ C := fun M ↦ by
    rcases hZ.memLp_sup_quenched_exp_on_Icc ht (-R) R M with ⟨B, _, hB⟩
    exact ⟨B ω, fun z hz ↦ hB z (Set.Ioo_subset_Icc_self (hsupp₂ hz)) ω⟩
  rcases hquench 1 with ⟨C₁', hC₁'⟩; set C₁ : ℝ := max C₁' 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hmul_b : ∀ u z : ℝ, |u| *
      |deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω| ≤
      M_φ * C₁ := fun u z ↦ by
    by_cases hz : z ∈ tsupport φ₂
    · rw [abs_mul, ← mul_assoc, mul_comm |u|, mul_assoc]
      have h1 : |u| * |quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω| ≤ C₁ :=
        (abs_quenchedExpectation_signedIndicator_le hZ ht z u ω).2.trans
          ((integral_mono (integrable_abs_mul_quenchedDensity hZ ht z ω)
            (integrable_exp_mul_quenchedDensity hZ ht z 1 ω) fun y ↦
              mul_le_mul_of_nonneg_right (by
                rw [one_mul]; exact (le_add_of_nonneg_right zero_le_one).trans
                  (Real.add_one_le_exp |y|))
                (quenchedDensity_nonneg hZ ht z y ω)).trans ((hC₁' z hz).trans (le_max_left _ _)))
      exact mul_le_mul (hM_φ_bound z) h1 (by positivity) hM_φ_nonneg
    · have hd0 : deriv φ₂ z = 0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).deriv_eq
      simp [hd0, mul_nonneg hM_φ_nonneg hC₁_nn]
  have hF_slice : ∀ u : ℝ, AEStronglyMeasurable (fun z : ℝ ↦
      deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) volume :=
    fun u ↦ ((hφ₂.continuous_deriv le_rfl).measurable.mul
      (measurable_quenchedExpectation_signedIndicator_right hZ ht u ω)).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (Function.uncurry fun u z : ℝ ↦
      deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω)
      (volume.prod volume) :=
    ((hφ₂.continuous_deriv le_rfl).measurable.comp measurable_snd).aestronglyMeasurable.mul
      (aemeasurable_uncurry_quenchedExpectation_signedIndicator hZ ht ω)
  let g_slope : ℝ → ℝ := fun u ↦ -σ *
    ∫ z : ℝ, deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω
  have hmem_g : MemLp g_slope 2 volume := by
    refine memLp_two_of_bound_and_mul_bound
      (C₀ := |σ| * (M_φ * (2 * R))) (C₁ := |σ| * (M_φ * C₁ * (2 * R)))
      (hF_meas.integral_prod_right'.const_mul (-σ))
      (by positivity) (by positivity) (fun u ↦ ?_) (fun u ↦ ?_)
    · dsimp [g_slope]; rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_Icc_bound hR_pos.le
        (hF_slice u) (fun z hz ↦ by simp [hd_out z hz]) (fun z _ ↦ by
          rw [abs_mul]; exact (mul_le_mul (hM_φ_bound z)
            (abs_quenchedExpectation_signedIndicator_le hZ ht z u ω).1
            (abs_nonneg _) hM_φ_nonneg).trans_eq (mul_one _))) (abs_nonneg σ)
    · dsimp [g_slope]
      rw [abs_mul, abs_neg, ← mul_assoc, mul_comm |u|, mul_assoc, ← abs_of_nonneg (abs_nonneg u),
        ← abs_mul, ← integral_const_mul]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_of_Icc_bound hR_pos.le
        ((hF_slice u).const_mul |u|) (fun z hz ↦ by simp [hd_out z hz]) (fun z _ ↦ ?_))
        (abs_nonneg σ)
      rw [abs_mul, abs_of_nonneg (abs_nonneg u)]; exact hmul_b u z
  have hinner_g : ∀ h : Lp ℝ 2 (volume : Measure ℝ), inner ℝ (hmem_g.toLp g_slope) h =
      -∫ z : ℝ, deriv φ₂ z *
        (σ * quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω) :=
    fun h ↦ by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae (hmem_g.coeFn_toLp.mono fun u hu ↦ by
      rw [hu, RCLike.inner_apply, conj_trivial])]
    have hprod_meas : AEStronglyMeasurable (Function.uncurry fun u z : ℝ ↦
        (deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u)
        (volume.prod volume) := hF_meas.mul ((Lp.aestronglyMeasurable h).comp_fst)
    have hbound_memLp : MemLp (fun u : ℝ ↦
        ∫ z : ℝ, |deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω|)
        2 volume := by
      refine memLp_two_of_bound_and_mul_bound (C₀ := M_φ * (2 * R)) (C₁ := M_φ * C₁ * (2 * R))
        hF_meas.norm.integral_prod_right' (by positivity) (by positivity) (fun u ↦ ?_) (fun u ↦ ?_)
      · exact abs_integral_le_of_Icc_bound hR_pos.le (hF_slice u).norm
          (fun z hz ↦ by simp [hd_out z hz]) (fun z _ ↦ by
            rw [abs_abs, abs_mul]; exact (mul_le_mul (hM_φ_bound z)
              (abs_quenchedExpectation_signedIndicator_le hZ ht z u ω).1
              (abs_nonneg _) hM_φ_nonneg).trans_eq (mul_one _))
      · rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ abs_nonneg _), ← integral_const_mul]
        exact (le_abs_self (∫ z : ℝ,
            |u| * |deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦
              signedIndicator y u) ω|)).trans
          (abs_integral_le_of_Icc_bound hR_pos.le ((hF_slice u).norm.const_mul |u|)
            (fun z hz ↦ by simp [hd_out z hz])
            (fun z _ ↦ by rw [abs_mul, abs_abs, abs_abs]; exact hmul_b u z))
    have hint_prod : Integrable (Function.uncurry fun u z : ℝ ↦
        (deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u)
        (volume.prod volume) := by
      rw [integrable_prod_iff hprod_meas]
      refine ⟨Eventually.of_forall fun u ↦ integrable_of_Icc_bound R (M_φ * |h u|)
        (((hF_slice u).mul_const (h u)) : AEStronglyMeasurable (fun z ↦
          deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω * h u) volume)
        (fun z hz ↦ by simp [hd_out z hz]) (fun z _ ↦ ?_), ?_⟩
      · dsimp [Function.uncurry]; rw [abs_mul, abs_mul]
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul (hM_φ_bound z)
          (abs_quenchedExpectation_signedIndicator_le hZ ht z u ω).1 (abs_nonneg _) hM_φ_nonneg)
          (abs_nonneg _)
      · refine ((Lp.memLp h).abs.integrable_mul hbound_memLp).mono'
          hprod_meas.norm.integral_prod_right' (Eventually.of_forall fun u ↦ ?_)
        dsimp [Function.uncurry, Pi.mul_apply, Pi.abs_apply]
        rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ abs_nonneg _), ← integral_const_mul]
        exact le_of_eq (integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [abs_mul, mul_comm]))
    have hrew1 : (fun a : ℝ ↦ h a * g_slope a) = fun u : ℝ ↦
        -σ * ∫ z : ℝ, (deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) *
          h u := funext fun u ↦ by
      calc h u * g_slope u = -σ * ((∫ z : ℝ, deriv φ₂ z *
            quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u) := by
              dsimp [g_slope]; ring
        _ = -σ * ∫ z : ℝ, (deriv φ₂ z *
            quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u := by
              rw [integral_mul_const]
    rw [hrew1, integral_const_mul, integral_integral_swap hint_prod, show (fun z : ℝ ↦ ∫ u : ℝ,
          (deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u) =
        fun z : ℝ ↦ deriv φ₂ z * quenchedExpectation Z W σ z t
          (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω from funext fun z ↦ by
          simp_rw [show (fun u : ℝ ↦
              (deriv φ₂ z * quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω) * h u) =
            fun u ↦ deriv φ₂ z *
              (quenchedExpectation Z W σ z t (fun y ↦ signedIndicator y u) ω * h u) from
              funext fun u ↦ by ring,
            integral_const_mul, ← inner_quenchedSignedIndicatorLp_eq hZ ht z ω h,
            MeasureTheory.L2.inner_def]
          exact congrArg (deriv φ₂ z * ·) (integral_congr_ae
            ((coeFn_quenchedSignedIndicatorLp hZ ht z ω).mono fun u hu ↦ by
              dsimp only at hu ⊢; rw [hu, RCLike.inner_apply, conj_trivial, mul_comm])),
      ← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  have hderiv_slope : malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω = hmem_g.toLp g_slope := by
    refine malliavinDeriv_eq_of_hasDerivAt fun h ↦ ?_
    rcases hquench (|σ| * ‖h‖ + 1) with ⟨B₁', hB₁'⟩
    rcases hquench (|σ| * ‖h‖) with ⟨B₂', hB₂'⟩
    set B₁ : ℝ := max B₁' 0; set B₂ : ℝ := max B₂' 1
    let F' : ℝ → ℝ → ℝ := fun ε z ↦ deriv φ₂ z *
      (σ * quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω))
    have hF'_0_meas : AEStronglyMeasurable (F' 0) volume := by
      have heq : F' 0 = fun z ↦ deriv φ₂ z * (σ * quenchedExpectation Z W σ z t
          (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω) := funext fun z ↦ by
        dsimp [F']; rw [zero_smul, quenchedExpectation_shift_zero hZ ht]
      rw [heq]; exact ((hφ₂.continuous_deriv le_rfl).measurable.mul
        (measurable_const.mul (measurable_quenchedExpectation_inner_right hZ ht h
          ω))).aestronglyMeasurable
    set K : ℝ := M_φ * (|σ| * ‖h‖ * (1 + Real.exp (2 * |σ| * ‖h‖) * B₁ * B₂))
    have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun ε ↦ ((hφ₂.continuous_deriv le_rfl).mul
        (hZ.height_continuous ht _)).aestronglyMeasurable)
      (((hφ₂.continuous_deriv le_rfl).mul (hZ.height_continuous ht
        _)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun z hz ↦ by
          simp [hd_out z hz]))
      hF'_0_meas
      (Eventually.of_forall fun z ε hε ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
        by_cases hz : z ∈ Set.Icc (-R) R
        · simp only [hz, Set.indicator_of_mem, Real.norm_eq_abs]
          by_cases hts : z ∈ tsupport φ₂
          · have hq := quenchedExpectation_abs_shift_le hZ ht ω h hε
              (lt_of_lt_of_le zero_lt_one (le_max_right B₂' 1))
              ((hB₁' z hts).trans (le_max_left B₁' 0)) ((hB₂' z hts).trans (le_max_left B₂' 1))
            have hq_abs : |quenchedExpectation Z W σ z t
                (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω)| ≤
                ‖h‖ * (1 + quenchedExpectation Z W σ z t (fun y ↦ |y|) (τ (ε • h) ω)) := by
              have hdom : Integrable (fun y : ℝ ↦
                  ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
                    |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω))) volume :=
                (((integrable_exp_mul_quenchedDensity hZ ht z 0 (τ (ε • h) ω)).congr
                    (Eventually.of_forall fun _ ↦ by simp)).add
                  (integrable_abs_mul_quenchedDensity hZ ht z (τ (ε • h) ω))).const_mul ‖h‖
              have hbound_y : ∀ y : ℝ,
                  |inner ℝ (signedIndicatorLp y) h * quenchedDensity Z W σ z t y (τ (ε • h) ω)| ≤
                    ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
                      |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω)) := fun y ↦ by
                rw [abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y _)]
                calc |inner ℝ (signedIndicatorLp y) h| * quenchedDensity Z W σ z t y (τ (ε • h) ω)
                    ≤ ((1 + |y|) * ‖h‖) * quenchedDensity Z W σ z t y (τ (ε • h) ω) :=
                      mul_le_mul_of_nonneg_right (abs_inner_signedIndicatorLp_le y h)
                        (quenchedDensity_nonneg hZ ht z y _)
                  _ = ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
                        |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω)) := by ring
              rw [quenchedExpectation_def, quenchedExpectation_def,
                ← integral_quenchedDensity_eq_one hZ ht z (τ (ε • h) ω),
                ← integral_add ((integrable_exp_mul_quenchedDensity hZ ht z 0 (τ (ε • h) ω)).congr
                    (Eventually.of_forall fun _ ↦ by simp))
                  (integrable_abs_mul_quenchedDensity hZ ht z (τ (ε • h) ω)),
                ← integral_const_mul]
              refine abs_integral_le_integral_abs.trans (integral_mono
                (hdom.mono' (((continuous_inner_signedIndicatorLp h).measurable.mul
                  (measurable_quenchedDensity hZ ht z (τ (ε • h) ω))).aestronglyMeasurable.norm)
                  (Eventually.of_forall fun y ↦ by
                    rw [Real.norm_eq_abs, abs_abs]; exact hbound_y y))
                hdom hbound_y)
            have hq_b : |quenchedExpectation Z W σ z t
                (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω)| ≤
                ‖h‖ * (1 + Real.exp (2 * |σ| * ‖h‖) * B₁ * B₂) :=
              hq_abs.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
            dsimp [F', K]; rw [abs_mul, abs_mul]
            exact (mul_le_mul (hM_φ_bound z)
              (mul_le_mul_of_nonneg_left hq_b (abs_nonneg σ)) (by positivity) hM_φ_nonneg).trans_eq
              (by ring)
          · have hd0 : deriv φ₂ z = 0 := by
              simpa using (notMem_tsupport_iff_eventuallyEq.mp hts).deriv_eq
            have hB1 : 0 ≤ B₁ := le_max_right _ _
            have hB2 : 0 ≤ B₂ := le_trans zero_le_one (le_max_right _ _)
            have hK_nn : 0 ≤ K := by positivity
            simp [F', hd0, hK_nn]
        · simp [hz, F', hd_out z hz])
      ((integrableOn_const (μ := volume) (C := K)
        (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator
        (s := Set.Icc (-R) R) measurableSet_Icc)
      (Eventually.of_forall fun z ε _ ↦
        (hasDerivAt_kpzHeight_shift hZ ht z ω h ε).const_mul (deriv φ₂ z))).2
    exact hint_deriv.neg.congr_deriv (by
      rw [hinner_g h]; dsimp [F']; simp_rw [zero_smul, quenchedExpectation_shift_zero hZ ht])
  rw [hderiv_slope, hinner_g φ₁_lp]
  have hprim_eq : ∀ y : ℝ, inner ℝ (signedIndicatorLp y) φ₁_lp = primitiveZero φ₁ y := fun y ↦ by
    rw [inner_signedIndicatorLp_eq, primitiveZero_def]
    exact integral_congr_ae (hφ₁_lp.mono fun u hu ↦ by dsimp; rw [hu, mul_comm])
  simp_rw [hprim_eq, ← mul_assoc, mul_comm (deriv φ₂ _) σ, mul_assoc, integral_const_mul]; ring

private lemma aemeasurable_wiener_prod (hτ : IsCameronMartinShift I P τ)
    (hZ : IsSheGreenKernel I P τ Z W σ) :
    AEStronglyMeasurable (Function.uncurry fun z ω ↦ W z ω) (volume.prod P) :=
  aemeasurable_uncurry_of_tendsto_nhdsLT
    (fun z ↦ (hτ.isonormal.measurable (signedIndicatorLp z)).aestronglyMeasurable.congr
      (hZ.wiener_modification z).symm)
    (fun z ω ↦ ((hZ.wiener_continuous ω).tendsto z).mono_left nhdsWithin_le_nhds)

private lemma norm_toLp_wiener_le (hτ : IsCameronMartinShift I P τ)
    (hZ : IsSheGreenKernel I P τ Z W σ) {R z : ℝ} (hz : z ∈ Set.Icc (-R) R)
    (hW : MemLp (W z) 2 P) : ‖hW.toLp (W z)‖ ≤ Real.sqrt R := by
  have hsq : ‖hW.toLp (W z)‖ ^ 2 ≤ R := by
    have hcongr : (fun ω ↦ inner ℝ (hW.toLp (W z) ω) (hW.toLp (W z) ω)) =ᵐ[P]
        fun ω ↦ twoSidedWiener I z ω * twoSidedWiener I z ω := by
      filter_upwards [hW.coeFn_toLp, hZ.wiener_modification z] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, integral_congr_ae hcongr,
      twoSidedWiener_def, hτ.isonormal.integral_mul (signedIndicatorLp z) (signedIndicatorLp z),
      real_inner_self_eq_norm_sq, norm_signedIndicatorLp_sq z]
    exact abs_le.mpr hz
  exact (Real.sqrt_sq (norm_nonneg (hW.toLp (W z)))).symm ▸ Real.sqrt_le_sqrt hsq

private lemma integral_abs_mul_le_norm_mul {P : Measure Ω}
    (f g : Lp ℝ 2 P) : (∫ ω, |f ω| * |g ω| ∂P) ≤ ‖f‖ * ‖g‖ := by
  have hnorm : ∀ u : Lp ℝ 2 P, ‖|u|‖ = ‖u‖ := fun u ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp_rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
      RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ((Lp.coeFn_abs u).mono fun ω hω ↦ ?_)
    dsimp only at hω ⊢; rw [hω, abs_mul_abs_self]
  have hle := real_inner_le_norm (|f|) (|g|)
  have h1 : inner ℝ (|f|) (|g|) = ∫ ω, |f ω| * |g ω| ∂P := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (((Lp.coeFn_abs f).and (Lp.coeFn_abs g)).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    dsimp only at h1 h2 ⊢; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rwa [h1, hnorm f, hnorm g] at hle

private lemma integrable_uncurry_deriv_wiener_mul (hτ : IsCameronMartinShift I P τ)
    (hZ : IsSheGreenKernel I P τ Z W σ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R M_φ : ℝ} (hM_φ : 0 ≤ M_φ)
    (hd_out : ∀ z : ℝ, z ∉ Set.Icc (-R) R → deriv φ z = 0)
    (hM_bound : ∀ z : ℝ, |deriv φ z| ≤ M_φ)
    {G : Ω → ℝ} (hG : MemLp G 2 P) :
    Integrable (Function.uncurry fun z ω ↦ deriv φ z * (W z ω * G ω)) (volume.prod P) := by
  have := hτ.isonormal.isProbabilityMeasure
  have hW_mem : ∀ z : ℝ, MemLp (W z) 2 P := fun z ↦
    (hτ.isonormal.memLp (signedIndicatorLp z) ENNReal.ofNat_ne_top).ae_eq
      (hZ.wiener_modification z).symm
  have hm : AEStronglyMeasurable (Function.uncurry fun z ω ↦
      deriv φ z * (W z ω * G ω)) (volume.prod P) :=
    ((hφ.continuous_deriv le_rfl).measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((aemeasurable_wiener_prod hτ hZ).mul hG.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun z ↦ by
    dsimp [Function.uncurry]; exact ((hW_mem z).integrable_mul hG).const_mul _,
    integrable_of_Icc_bound R (M_φ * (Real.sqrt R * ‖hG.toLp G‖)) hm.norm.integral_prod_right'
      (fun z hz ↦ by dsimp [Function.uncurry]; simp [hd_out z hz])
      (fun z hz ↦ ?_)⟩
  dsimp [Function.uncurry]
  rw [abs_of_nonneg (integral_nonneg fun _ : Ω ↦ abs_nonneg _),
    show (fun ω ↦ |deriv φ z * (W z ω * G ω)|) = fun ω ↦ |deriv φ z| * (|W z ω| * |G ω|) from
      funext fun ω ↦ by rw [abs_mul, abs_mul], integral_const_mul]
  have hcs : (∫ ω, |W z ω| * |G ω| ∂P) ≤ ‖(hW_mem z).toLp (W z)‖ * ‖hG.toLp G‖ := by
    refine (le_of_eq (integral_congr_ae ?_)).trans
      (integral_abs_mul_le_norm_mul ((hW_mem z).toLp (W z)) (hG.toLp G))
    filter_upwards [(hW_mem z).coeFn_toLp, hG.coeFn_toLp] with ω h1 h2; rw [h1, h2]
  exact (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)).trans
    (mul_le_mul (hM_bound z) (mul_le_mul_of_nonneg_right (norm_toLp_wiener_le hτ hZ hz (hW_mem z))
      (norm_nonneg _)) (by positivity) hM_φ)

/-- At `t = 0`, the smoothed KPZ slope $X_0(\phi)$ equals $\sigma I(\phi)$ almost surely. -/
theorem kpzSlope_zero_ae_eq_isonormal
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {φ_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ_lp : ⇑φ_lp =ᵐ[volume] φ) :
    kpzSlope Z W σ 0 φ =ᵐ[P] fun ω ↦ σ * I φ_lp ω := by
  have := hτ.isonormal.isProbabilityMeasure
  rcases exists_support_bounds_contDiff_one hφ hc with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, hsupp, hφ_out, hd_out_Icc, hM_φ_bound⟩
  have hd_out : ∀ z : ℝ, z ∉ Set.Ioo (-R) R → deriv φ z = 0 := fun z hz ↦ by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hz (hsupp hts)).deriv_eq
  have hW_mem : ∀ z : ℝ, MemLp (W z) 2 P := fun z ↦
    (hτ.isonormal.memLp (signedIndicatorLp z) ENNReal.ofNat_ne_top).ae_eq
      (hZ.wiener_modification z).symm
  have hW_cov : ∀ z₁ z₂ : ℝ, (∫ ω, W z₁ ω * W z₂ ω ∂P) =
      inner ℝ (signedIndicatorLp z₁) (signedIndicatorLp z₂) := fun z₁ z₂ ↦ by
    rw [← hτ.isonormal.integral_mul (signedIndicatorLp z₁) (signedIndicatorLp z₂)]
    refine integral_congr_ae ?_
    filter_upwards [hZ.wiener_modification z₁, hZ.wiener_modification z₂] with ω h1 h2; rw [h1,
      h2]; rfl
  have hW_inner_I : ∀ z : ℝ, (∫ ω, W z ω * I φ_lp ω ∂P) = primitiveZero φ z := fun z ↦ by
    have h1 : (∫ ω, W z ω * I φ_lp ω ∂P) = inner ℝ (signedIndicatorLp z) φ_lp := by
      rw [← hτ.isonormal.integral_mul (signedIndicatorLp z) φ_lp]
      refine integral_congr_ae ((hZ.wiener_modification z).mono fun ω hω ↦ by dsimp; rw [hω]; rfl)
    rw [h1, inner_signedIndicatorLp_eq, primitiveZero_def]
    exact integral_congr_ae (hφ_lp.mono fun u hu ↦ by dsimp only; rw [hu, mul_comm])
  have hibp_φ : (∫ z : ℝ, deriv φ z * primitiveZero φ z) = -∫ z : ℝ, φ z ^ 2 := by
    have hprim_eq : primitiveZero φ = fun x ↦ ∫ u in (0 : ℝ)..x, φ u :=
      funext fun x ↦ integral_signedIndicator_mul_eq_intervalIntegral φ x
    have hprim_cont : Continuous (primitiveZero φ) := by
      rw [hprim_eq]
      exact intervalIntegral.continuous_primitive (fun _ _ ↦ hφ.continuous.intervalIntegrable _ _) 0
    have hftc : ∀ z : ℝ, HasDerivAt (primitiveZero φ) (φ z) z := fun z ↦ by
      rw [hprim_eq]
      exact intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable 0 z)
        (hφ.continuous.stronglyMeasurableAtFilter _ _) hφ.continuous.continuousAt
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
      (f := fun z ↦ φ z * primitiveZero φ z)
      (fun z _ ↦ (hφ.differentiable one_ne_zero z).hasDerivAt.mul (hftc z))
      ((((hφ.continuous_deriv le_rfl).mul hprim_cont).add
        (hφ.continuous.mul hφ.continuous)).intervalIntegrable _ _)
    have hadd := intervalIntegral.integral_add (μ := volume)
      (((hφ.continuous_deriv le_rfl).mul hprim_cont).intervalIntegrable (-R) R)
      ((hφ.continuous.mul hφ.continuous).intervalIntegrable (-R) R)
    dsimp only [Pi.add_apply, Pi.mul_apply] at hadd
    rw [hφ_out R (by simp), hφ_out (-R) (by simp), zero_mul, zero_mul, sub_zero, hadd,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
        simp [hd_out z fun h ↦ hz ⟨h.1, h.2.le⟩]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
        simp [hφ_out z fun h ↦ hz ⟨h.1, h.2.le⟩])] at h0
    simp_rw [sq]; linarith
  have hnorm_φ : ‖φ_lp‖ ^ 2 = ∫ z : ℝ, φ z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (hφ_lp.mono fun u hu ↦ by simp [hu, sq])
  have hX_eq : ∀ ω : Ω, kpzSlope Z W σ 0 φ ω = -σ * ∫ z : ℝ, deriv φ z * W z ω := fun ω ↦ by
    calc kpzSlope Z W σ 0 φ ω = -∫ z : ℝ, deriv φ z * (σ * W z ω) := by
          simp_rw [kpzSlope_def, kpzHeight_zero]
      _ = ∫ z : ℝ, -σ * (deriv φ z * W z ω) := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      _ = -σ * ∫ z : ℝ, deriv φ z * W z ω := integral_const_mul _ _
  have hEXY : (∫ ω, kpzSlope Z W σ 0 φ ω * (σ * I φ_lp ω) ∂P) = σ ^ 2 * ‖φ_lp‖ ^ 2 := by
    have hint_prod := integrable_uncurry_deriv_wiener_mul hτ hZ hφ hM_φ_nonneg
      hd_out_Icc hM_φ_bound (hτ.isonormal.memLp φ_lp ENNReal.ofNat_ne_top)
    rw [show (fun ω ↦ kpzSlope Z W σ 0 φ ω * (σ * I φ_lp ω)) =
        fun ω ↦ -σ ^ 2 * ∫ z : ℝ, deriv φ z * (W z ω * I φ_lp ω) from funext fun ω ↦ by
          rw [hX_eq ω]
          calc (-σ * ∫ z : ℝ, deriv φ z * W z ω) * (σ * I φ_lp ω)
              = -σ ^ 2 * ((∫ z : ℝ, deriv φ z * W z ω) * I φ_lp ω) := by ring
            _ = -σ ^ 2 * ∫ z : ℝ, (deriv φ z * W z ω) * I φ_lp ω := by rw [integral_mul_const]
            _ = -σ ^ 2 * ∫ z : ℝ, deriv φ z * (W z ω * I φ_lp ω) :=
              congrArg (-σ ^ 2 * ·) (integral_congr_ae (Eventually.of_forall fun z ↦ by ring)),
      integral_const_mul, ← integral_integral_swap hint_prod]
    simp_rw [integral_const_mul, hW_inner_I, hibp_φ, ← hnorm_φ]; ring
  have hinner_id : ∀ z₁ : ℝ, (∫ z₂ : ℝ, deriv φ z₂ *
      inner ℝ (signedIndicatorLp z₁) (signedIndicatorLp z₂)) = -primitiveZero φ z₁ := fun z₁ ↦ by
    have hint_p : Integrable (Function.uncurry fun z₂ u : ℝ ↦
        deriv φ z₂ * (signedIndicator z₁ u * signedIndicator z₂ u)) (volume.prod volume) := by
      have hm : Measurable (Function.uncurry fun z₂ u : ℝ ↦
          deriv φ z₂ * (signedIndicator z₁ u * signedIndicator z₂ u)) :=
        ((hφ.continuous_deriv le_rfl).measurable.comp measurable_fst).mul
          (((measurable_signedIndicator z₁).comp measurable_snd).mul
            (measurable_uncurry_signedIndicator.comp (measurable_snd.prodMk measurable_fst)))
      rw [integrable_prod_iff hm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun z₂ ↦ by
        dsimp [Function.uncurry]
        exact ((memLp_signedIndicator z₁ : MemLp (signedIndicator z₁) 2 volume).integrable_mul
          (memLp_signedIndicator z₂ : MemLp (signedIndicator z₂) 2 volume)).const_mul _,
        integrable_of_Icc_bound R (M_φ * (2 * R)) hm.aestronglyMeasurable.norm.integral_prod_right'
          (fun z₂ hz₂ ↦ by dsimp [Function.uncurry]; simp [hd_out_Icc z₂ hz₂])
          (fun z₂ hz₂ ↦ ?_)⟩
      dsimp [Function.uncurry]
      rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ abs_nonneg _),
        show (fun u : ℝ ↦ |deriv φ z₂ * (signedIndicator z₁ u * signedIndicator z₂ u)|) =
          fun u ↦ |deriv φ z₂| * (|signedIndicator z₁ u| * |signedIndicator z₂ u|) from
          funext fun u ↦ by rw [abs_mul, abs_mul], integral_const_mul]
      have hbox : (∫ u : ℝ, |signedIndicator z₁ u| * |signedIndicator z₂ u|) ≤ 2 * R :=
        (le_abs_self (∫ u : ℝ, |signedIndicator z₁ u| * |signedIndicator z₂ u|)).trans
          ((abs_integral_le_of_Icc_bound hR_pos.le ((measurable_signedIndicator z₁).norm.mul
              (measurable_signedIndicator z₂).norm).aestronglyMeasurable
            (fun u hu ↦ by
              have hnot : u ∉ Set.Ioc (-R) R := fun hm ↦ hu ⟨hm.1.le, hm.2⟩
              have h0 : signedIndicator z₂ u = 0 := by
                have hxz : |z₂| ≤ R := abs_le.mpr hz₂
                simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
                rcases hnot with hle | hgt
                · rw [signedIndicator_def]; split_ifs with h1 h2
                  · simp [show u ∉ Set.Ioc 0 z₂ from fun hm ↦ by linarith [hm.1]]
                  · simp [show u ∉ Set.Ioc z₂ 0 from fun hm ↦ by linarith [hm.1, (abs_le.mp hxz).1]]
                  · rfl
                · exact signedIndicator_eq_zero_of_abs_gt
                    (hxz.trans_lt (hgt.trans_le (le_abs_self u)))
              simp [h0])
            (fun u _ ↦ by
              rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
              exact (mul_le_mul (abs_signedIndicator_le_one z₁ u)
                (abs_signedIndicator_le_one z₂ u) (abs_nonneg _) zero_le_one).trans_eq
                (mul_one _))).trans_eq (one_mul (2 * R)))
      exact (mul_le_mul (hM_φ_bound z₂) hbox
        (integral_nonneg fun _ : ℝ ↦ by positivity) hM_φ_nonneg).trans_eq (by ring)
    rw [show (fun z₂ : ℝ ↦ deriv φ z₂ * inner ℝ (signedIndicatorLp z₁) (signedIndicatorLp z₂)) =
        fun z₂ ↦ ∫ u : ℝ, deriv φ z₂ * (signedIndicator z₁ u * signedIndicator z₂ u) from
        funext fun z₂ ↦ by
          rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_signedIndicatorLp z₁, coeFn_signedIndicatorLp z₂] with u hu1 hu2
          simp [RCLike.inner_apply, hu1, hu2, mul_comm],
      integral_integral_swap hint_p, primitiveZero_def, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp_rw [show (fun z₂ : ℝ ↦ deriv φ z₂ * (signedIndicator z₁ u * signedIndicator z₂ u)) =
        fun z₂ ↦ signedIndicator z₁ u * (deriv φ z₂ * signedIndicator z₂ u) from
        funext fun z₂ ↦ by ring,
      integral_const_mul]
    have hsi_eq : ∀ z₂ : ℝ, signedIndicator z₂ u =
        if u ≤ 0 then -(Set.Iio u).indicator (1 : ℝ → ℝ) z₂
        else (Set.Ici u).indicator (1 : ℝ → ℝ) z₂ := fun z₂ ↦ by
      rcases lt_trichotomy 0 z₂ with hz | rfl | hz <;> rcases le_or_gt u 0 with hu | hu
      · simp [signedIndicator_of_pos hz, hu, not_lt.mpr hu, not_lt.mpr (hu.trans_lt hz).le]
      · simp [signedIndicator_of_pos hz, not_le.mpr hu, Set.indicator_apply, hu]
      · simp [signedIndicator_zero, hu]
      · simp [signedIndicator_zero, not_le.mpr hu]
      · simp [signedIndicator_of_neg hz, hu, Set.indicator_apply]
      · simp [signedIndicator_of_neg hz, not_le.mpr hu, not_le.mpr (hz.trans hu)]
    have hinner_u : (∫ z₂ : ℝ, deriv φ z₂ * signedIndicator z₂ u) = -φ u := by
      rcases le_or_gt u 0 with hu_le | hu_pos
      · by_cases huR : -R < u
        · have hpt : (fun z₂ : ℝ ↦ deriv φ z₂ * signedIndicator z₂ u) =
              (Set.Ico (-R) u).indicator (fun z₂ ↦ -deriv φ z₂) := funext fun z₂ ↦ by
            rw [hsi_eq z₂]; simp only [hu_le, ↓reduceIte]
            by_cases hz₂ : z₂ ∈ Set.Ico (-R) u
            · simp [hz₂, hz₂.2]
            · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hz₂
              rcases hz₂ with hlt | hge
              · simp [hd_out z₂ (fun hm ↦ not_lt.mpr hlt.le hm.1), hlt]
              · simp [hge]
          rw [hpt, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le huR.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := u)
              (fun z _ ↦ ((hφ.differentiable one_ne_zero z).hasDerivAt).neg)
              ((hφ.continuous_deriv le_rfl).neg.intervalIntegrable _ _),
            Pi.neg_apply, Pi.neg_apply, hφ_out (-R) (by simp)]; ring
        · have h0 : ∀ z₂ : ℝ, deriv φ z₂ * signedIndicator z₂ u = 0 := fun z₂ ↦ by
            rw [hsi_eq z₂]; simp only [hu_le, ↓reduceIte]
            by_cases hz₂ : z₂ < u
            · simp [hd_out z₂ (fun hm ↦ by linarith [hm.1])]
            · simp [hz₂]
          simp [h0, hφ_out u (fun hm ↦ by linarith [hm.1])]
      · by_cases huR : u < R
        · have hpt : (fun z₂ : ℝ ↦ deriv φ z₂ * signedIndicator z₂ u) =
              (Set.Icc u R).indicator (deriv φ) := funext fun z₂ ↦ by
            rw [hsi_eq z₂]; simp only [not_le.mpr hu_pos, ↓reduceIte]
            by_cases hz₂ : z₂ ∈ Set.Icc u R
            · simp [hz₂, hz₂.1]
            · simp only [Set.mem_Icc, not_and_or, not_le] at hz₂
              rcases hz₂ with hlt | hgt
              · simp [hlt]
              · simp [hd_out z₂ (fun hm ↦ by linarith [hm.2]), hgt]
          rw [hpt, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le huR.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := R)
              (fun z _ ↦ (hφ.differentiable one_ne_zero z).hasDerivAt)
              ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _),
            hφ_out R (by simp)]; ring
        · have h0 : ∀ z₂ : ℝ, deriv φ z₂ * signedIndicator z₂ u = 0 := fun z₂ ↦ by
            rw [hsi_eq z₂]; simp only [not_le.mpr hu_pos, ↓reduceIte]
            by_cases hz₂ : u ≤ z₂
            · simp [hd_out z₂ (fun hm ↦ by linarith [hm.2])]
            · simp [hz₂]
          simp [h0, hφ_out u (fun hm ↦ by linarith [hm.2])]
    calc signedIndicator z₁ u * ∫ a : ℝ, deriv φ a * signedIndicator a u
        = signedIndicator z₁ u * (-φ u) := by rw [hinner_u]
      _ = -(φ u * signedIndicator z₁ u) := by ring
  let Y : Ω → ℝ := fun ω ↦ ∫ z : ℝ, deriv φ z * W z ω
  have hY_meas : AEStronglyMeasurable Y P :=
    ((Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
      MeasurableEquiv.prodComm.measurableEmbedding).mpr
      (((hφ.continuous_deriv le_rfl).measurable.comp measurable_fst).aestronglyMeasurable.mul
        (aemeasurable_wiener_prod hτ hZ))).integral_prod_right'
  have hint_z₂ : ∀ z₁ : ℝ, Integrable (Function.uncurry fun z₂ ω ↦
      deriv φ z₂ * (W z₁ ω * W z₂ ω)) (volume.prod P) := fun z₁ ↦
    (integrable_uncurry_deriv_wiener_mul hτ hZ hφ hM_φ_nonneg
      hd_out_Icc hM_φ_bound (hW_mem z₁)).congr
      (Eventually.of_forall fun p ↦ by dsimp [Function.uncurry]; ring)
  have hWY : ∀ z₁ : ℝ, Integrable (fun ω ↦ W z₁ ω * Y ω) P ∧
      (∫ ω, W z₁ ω * Y ω ∂P) = -primitiveZero φ z₁ := fun z₁ ↦ by
    have hpush : (fun ω ↦ W z₁ ω * Y ω) = fun ω ↦ ∫ z₂ : ℝ, deriv φ z₂ * (W z₁ ω * W z₂ ω) :=
      funext fun ω ↦ by
        dsimp [Y]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    refine ⟨hpush ▸ (hint_z₂ z₁).integral_prod_right, ?_⟩
    rw [hpush, ← integral_integral_swap (hint_z₂ z₁)]
    simp_rw [integral_const_mul, hW_cov z₁, hinner_id z₁]
  have hint_prod2 : Integrable (Function.uncurry fun z₁ ω ↦
      deriv φ z₁ * (W z₁ ω * Y ω)) (volume.prod P) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun z₁ ω ↦
        deriv φ z₁ * (W z₁ ω * Y ω)) (volume.prod P) :=
      ((hφ.continuous_deriv le_rfl).measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((aemeasurable_wiener_prod hτ hZ).mul hY_meas.comp_snd)
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun z₁ ↦ by
      dsimp [Function.uncurry]; exact (hWY z₁).1.const_mul (deriv φ z₁),
      integrable_of_Icc_bound R (M_φ * (M_φ * R * (2 * R))) hm.norm.integral_prod_right'
        (fun z₁ hz₁ ↦ by dsimp [Function.uncurry]; simp [hd_out_Icc z₁ hz₁])
        (fun z₁ hz₁ ↦ ?_)⟩
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ : Ω ↦ abs_nonneg _)]
    have hswap_norm : (∫ ω, (∫ z₂ : ℝ, ‖deriv φ z₂ * (W z₁ ω * W z₂ ω)‖) ∂P) ≤
        M_φ * R * (2 * R) := by
      rw [← integral_integral_swap (hint_z₂ z₁).norm]
      refine (le_abs_self (∫ z₂ : ℝ, ∫ ω, ‖Function.uncurry (fun z₂ ω ↦
        deriv φ z₂ * (W z₁ ω * W z₂ ω)) (z₂, ω)‖ ∂P)).trans (abs_integral_le_of_Icc_bound
          hR_pos.le (hint_z₂ z₁).norm.integral_prod_left.aestronglyMeasurable
          (fun z₂ hz₂ ↦ by simp [hd_out_Icc z₂ hz₂])
          (fun z₂ hz₂ ↦ ?_))
      dsimp [Function.uncurry]
      rw [abs_of_nonneg (integral_nonneg fun _ : Ω ↦ abs_nonneg _),
        show (fun ω ↦ |deriv φ z₂ * (W z₁ ω * W z₂ ω)|) =
          fun ω ↦ |deriv φ z₂| * (|W z₁ ω| * |W z₂ ω|) from
          funext fun ω ↦ by rw [abs_mul, abs_mul], integral_const_mul]
      have hcs : (∫ ω, |W z₁ ω| * |W z₂ ω| ∂P) ≤
          ‖(hW_mem z₁).toLp (W z₁)‖ * ‖(hW_mem z₂).toLp (W z₂)‖ := by
        refine (le_of_eq (integral_congr_ae ?_)).trans
          (integral_abs_mul_le_norm_mul ((hW_mem z₁).toLp (W z₁)) ((hW_mem z₂).toLp (W z₂)))
        filter_upwards [(hW_mem z₁).coeFn_toLp, (hW_mem z₂).coeFn_toLp] with ω h1 h2; rw [h1, h2]
      exact (mul_le_mul (hM_φ_bound z₂) (hcs.trans (mul_le_mul
        (norm_toLp_wiener_le hτ hZ hz₁ (hW_mem z₁)) (norm_toLp_wiener_le hτ hZ hz₂ (hW_mem z₂))
        (norm_nonneg _) (Real.sqrt_nonneg R)))
        (integral_nonneg fun _ : Ω ↦ by positivity) hM_φ_nonneg).trans_eq
        (by rw [Real.mul_self_sqrt hR_pos.le])
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ : Ω ↦ abs_nonneg _)
      ((hint_z₂ z₁).norm.integral_prod_right.const_mul |deriv φ z₁|)
      (Eventually.of_forall fun ω ↦ ?_)).trans ?_
    · dsimp [Function.uncurry]; rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
        (abs_nonneg _)).trans_eq ?_) (abs_nonneg _)
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z₂ ↦ by
        dsimp only; rw [abs_mul (deriv φ z₂) (W z₁ ω * W z₂ ω), abs_mul (W z₁ ω) (W z₂ ω),
          abs_mul (deriv φ z₂) (W z₂ ω)]; ring)
    · rw [integral_const_mul]
      exact mul_le_mul (hM_φ_bound z₁) hswap_norm
        (integral_nonneg fun _ : Ω ↦ integral_nonneg fun _ : ℝ ↦ norm_nonneg _) hM_φ_nonneg
  have hY_sq_eq : ∀ ω : Ω, Y ω ^ 2 = ∫ z₁ : ℝ, deriv φ z₁ * (W z₁ ω * Y ω) := fun ω ↦ by
    rw [sq]; dsimp [Y]; rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hY_sq : (∫ ω, Y ω ^ 2 ∂P) = ‖φ_lp‖ ^ 2 := by
    rw [show (∫ ω, Y ω ^ 2 ∂P) = ∫ ω, (∫ z₁ : ℝ, deriv φ z₁ * (W z₁ ω * Y ω)) ∂P from
      integral_congr_ae (Eventually.of_forall hY_sq_eq), ← integral_integral_swap hint_prod2,
      show (∫ z₁ : ℝ, ∫ ω, deriv φ z₁ * (W z₁ ω * Y ω) ∂P) =
        ∫ z₁ : ℝ, deriv φ z₁ * (-primitiveZero φ z₁) from
        integral_congr_ae (Eventually.of_forall fun z₁ ↦ by
          dsimp only; rw [integral_const_mul, (hWY z₁).2])]
    simp only [mul_neg, integral_neg, hibp_φ, ← hnorm_φ]; ring
  have hX_memLp : MemLp (kpzSlope Z W σ 0 φ) 2 P := by
    rw [show kpzSlope Z W σ 0 φ = fun ω ↦ -σ * Y ω from funext hX_eq,
      memLp_two_iff_integrable_sq (hY_meas.const_mul _),
      show (fun ω ↦ (-σ * Y ω) ^ 2) = fun ω ↦ σ ^ 2 * Y ω ^ 2 from funext fun ω ↦ by ring]
    exact ((funext hY_sq_eq) ▸ hint_prod2.integral_prod_right).const_mul _
  have hEX2 : (∫ ω, kpzSlope Z W σ 0 φ ω ^ 2 ∂P) = σ ^ 2 * ‖φ_lp‖ ^ 2 := by
    rw [show (fun ω ↦ kpzSlope Z W σ 0 φ ω ^ 2) = fun ω ↦ σ ^ 2 * Y ω ^ 2 from
      funext fun ω ↦ by rw [hX_eq ω]; ring, integral_const_mul, hY_sq]
  let Z₀ : Ω → ℝ := fun ω ↦ σ * I φ_lp ω
  have hZ₀_memLp : MemLp Z₀ 2 P := (hτ.isonormal.memLp φ_lp ENNReal.ofNat_ne_top).const_mul σ
  have hEZ2 : (∫ ω, Z₀ ω ^ 2 ∂P) = σ ^ 2 * ‖φ_lp‖ ^ 2 := by
    rw [show (fun ω ↦ Z₀ ω ^ 2) = fun ω ↦ σ ^ 2 * I φ_lp ω ^ 2 from
      funext fun ω ↦ by dsimp [Z₀]; ring, integral_const_mul, hτ.isonormal.integral_sq φ_lp]
  have hdiff_sq : (∫ ω, (kpzSlope Z W σ 0 φ ω - Z₀ ω) ^ 2 ∂P) = 0 := by
    rw [show (fun ω ↦ (kpzSlope Z W σ 0 φ ω - Z₀ ω) ^ 2) =
        fun ω ↦ (kpzSlope Z W σ 0 φ ω ^ 2 + Z₀ ω ^ 2) - 2 * (kpzSlope Z W σ 0 φ ω * Z₀ ω) from
        funext fun ω ↦ by ring,
      integral_sub (f := fun ω ↦ kpzSlope Z W σ 0 φ ω ^ 2 + Z₀ ω ^ 2)
        (g := fun ω ↦ 2 * (kpzSlope Z W σ 0 φ ω * Z₀ ω))
        (hX_memLp.integrable_sq.add hZ₀_memLp.integrable_sq)
        ((hX_memLp.integrable_mul hZ₀_memLp).const_mul 2),
      integral_add hX_memLp.integrable_sq hZ₀_memLp.integrable_sq,
      integral_const_mul, hEX2, hEZ2, hEXY]; ring
  have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hX_memLp.sub hZ₀_memLp).integrable_sq).mp hdiff_sq
  filter_upwards [hdiff_ae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- At `t = 0`, the smoothed KPZ slope $X_0(\phi)$ has centered Gaussian distribution
$\mathcal{N}(0, \sigma^2 \|\phi\|_{L^2}^2)$. -/
theorem hasLaw_kpzSlope_zero
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {φ_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ_lp : ⇑φ_lp =ᵐ[volume] φ) :
    HasLaw (kpzSlope Z W σ 0 φ) (gaussianReal 0 ⟨(σ * ‖φ_lp‖) ^ 2, sq_nonneg _⟩) P := by
  have hlaw := hτ.isonormal.hasLaw (σ • φ_lp)
  have hfn : I (σ • φ_lp) = fun ω ↦ σ * I φ_lp ω := funext fun ω ↦ by simp
  have hv : ‖σ • φ_lp‖₊ ^ 2 = ⟨(σ * ‖φ_lp‖) ^ 2, sq_nonneg _⟩ :=
    Subtype.ext (by simp [nnNorm_smul, mul_pow])
  rw [hfn, hv] at hlaw; exact hlaw.congr (kpzSlope_zero_ae_eq_isonormal hτ hZ hφ hc hφ_lp)

/-- For `t > 0` and `φ ∈ C_c^1(ℝ)`, the smoothed KPZ slope `kpzSlope Z W σ t φ` belongs to
`L²(P)`. -/
theorem memLp_kpzSlope [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp (kpzSlope Z W σ t φ) 2 P := by
  rcases exists_support_bounds_contDiff_one hφ hc with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, _, _, hd_out, hM_φ_bound⟩
  rcases hZ.memLp_sup_height_on_Icc ht (-R) R with ⟨B, hB_memLp, hB_bound⟩
  have hmeas : AEStronglyMeasurable (kpzSlope Z W σ t φ) P := by
    have hprod_meas : AEStronglyMeasurable
        (Function.uncurry fun z ω ↦ deriv φ z * kpzHeight Z W σ t z ω) (volume.prod P) :=
      aemeasurable_uncurry_of_tendsto_nhdsLT (f := fun z ω ↦ deriv φ z * kpzHeight Z W σ t z ω)
        (fun z ↦ (hZ.memLp_log_partition ht z).aestronglyMeasurable.const_mul (deriv φ z))
        (fun z ω ↦ (((hφ.continuous_deriv le_rfl).mul (hZ.height_continuous ht ω)).tendsto
          z).mono_left nhdsWithin_le_nhds)
    exact (Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hprod_meas).integral_prod_right'.neg
  refine (hB_memLp.const_mul (M_φ * (2 * R))).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, kpzSlope_def, abs_neg]
  refine (abs_integral_le_of_Icc_bound (f := fun z ↦ deriv φ z * kpzHeight Z W σ t z ω)
    (C := M_φ * B ω) hR_pos.le
    ((hφ.continuous_deriv le_rfl).mul (hZ.height_continuous ht ω)).aestronglyMeasurable
    (fun z hz ↦ by simp [hd_out z hz]) (fun z hz ↦ ?_)).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (hM_φ_bound z) (hB_bound z hz ω) (abs_nonneg _) hM_φ_nonneg

private lemma norm_vec2_le_add (z₁ z₂ : ℝ) : ‖!₂[z₁, z₂]‖ ≤ |z₁| + |z₂| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_sqrt
    (by nlinarith [abs_nonneg z₁, abs_nonneg z₂, sq_abs z₁, sq_abs z₂])).trans_eq
    (Real.sqrt_sq (by positivity))

private lemma continuous_vec2_pair : Continuous (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun z w ↦ by
    rw [dist_eq_norm, NNReal.coe_ofNat,
      show !₂[z.1, z.2] - !₂[w.1, w.2] = !₂[z.1 - w.1, z.2 - w.2] by ext i; fin_cases i <;> simp]
    have h1 : |z.1 - w.1| ≤ dist z w := Real.dist_eq z.1 w.1 ▸ le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := Real.dist_eq z.2 w.2 ▸ le_max_right _ _
    linarith [norm_vec2_le_add (z.1 - w.1) (z.2 - w.2)]).continuous

/-- `slopeJointLaw` is a probability measure on Euclidean $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_slopeJointLaw
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂) :
    IsProbabilityMeasure (slopeJointLaw P Z W σ t φ₁ φ₂) := by
  have := hτ.isonormal.isProbabilityMeasure
  obtain ⟨φ₁_lp, hφ₁_lp⟩ : ∃ φ₁_lp : Lp ℝ 2 (volume : Measure ℝ), ⇑φ₁_lp =ᵐ[volume] φ₁ :=
    ⟨((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).toLp φ₁,
      ((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).coeFn_toLp⟩
  have hm₁ : AEMeasurable (kpzSlope Z W σ 0 φ₁) P :=
    (hasLaw_kpzSlope_zero hτ hZ hφ₁ hc₁ hφ₁_lp).aemeasurable
  have hm₂ : AEMeasurable (kpzSlope Z W σ t φ₂) P :=
    (memLp_kpzSlope hZ ht hφ₂ hc₂).aemeasurable
  have hpair : AEMeasurable (fun ω ↦ !₂[kpzSlope Z W σ 0 φ₁ ω, kpzSlope Z W σ t φ₂ ω]) P :=
    continuous_vec2_pair.measurable.comp_aemeasurable (hm₁.prodMk hm₂)
  rw [slopeJointLaw_def]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hpair MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- `slopeProductLaw` is a probability measure on Euclidean $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_slopeProductLaw
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂) :
    IsProbabilityMeasure (slopeProductLaw P Z W σ t φ₁ φ₂) := by
  have := hτ.isonormal.isProbabilityMeasure
  obtain ⟨φ₁_lp, hφ₁_lp⟩ : ∃ φ₁_lp : Lp ℝ 2 (volume : Measure ℝ), ⇑φ₁_lp =ᵐ[volume] φ₁ :=
    ⟨((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).toLp φ₁,
      ((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).coeFn_toLp⟩
  have hm₁ : AEMeasurable (kpzSlope Z W σ 0 φ₁) P :=
    (hasLaw_kpzSlope_zero hτ hZ hφ₁ hc₁ hφ₁_lp).aemeasurable
  have hm₂ : AEMeasurable (kpzSlope Z W σ t φ₂) P :=
    (memLp_kpzSlope hZ ht hφ₂ hc₂).aemeasurable
  have hP₁ : IsProbabilityMeasure (P.map (kpzSlope Z W σ 0 φ₁)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm₁ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hP₂ : IsProbabilityMeasure (P.map (kpzSlope Z W σ t φ₂)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm₂ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [slopeProductLaw_def]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable continuous_vec2_pair.aemeasurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `slopeJointLaw` has finite first moment on Euclidean $\mathbb{R}^2$. -/
theorem hasFiniteMoment_slopeJointLaw
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂) :
    TauCeti.HasFiniteMoment 1 (slopeJointLaw P Z W σ t φ₁ φ₂) := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_slopeJointLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  obtain ⟨φ₁_lp, hφ₁_lp⟩ : ∃ φ₁_lp : Lp ℝ 2 (volume : Measure ℝ), ⇑φ₁_lp =ᵐ[volume] φ₁ :=
    ⟨((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).toLp φ₁,
      ((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).coeFn_toLp⟩
  have h1 : MemLp (kpzSlope Z W σ 0 φ₁) 1 P :=
    ((hasLaw_kpzSlope_zero hτ hZ hφ₁ hc₁ hφ₁_lp).memLp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)).mono_exponent one_le_two
  have h2 : MemLp (kpzSlope Z W σ t φ₂) 1 P :=
    (memLp_kpzSlope hZ ht hφ₂ hc₂).mono_exponent one_le_two
  have hpair : AEMeasurable (fun ω ↦ !₂[kpzSlope Z W σ 0 φ₁ ω, kpzSlope Z W σ t φ₂ ω]) P :=
    continuous_vec2_pair.measurable.comp_aemeasurable (h1.aemeasurable.prodMk h2.aemeasurable)
  have hint : Integrable (fun ω ↦ !₂[kpzSlope Z W σ 0 φ₁ ω, kpzSlope Z W σ t φ₂ ω]) P := by
    refine ((h1.norm.add h2.norm).integrable le_rfl).mono' hpair.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact norm_vec2_le_add _ _
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0,
    slopeJointLaw_def]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left]
  exact (lintegral_map'
    (measurable_coe_nnreal_ennreal.comp continuous_nnNorm.measurable).aemeasurable hpair).symm ▸
    hint.hasFiniteIntegral.ne

/-- `slopeProductLaw` has finite first moment on Euclidean $\mathbb{R}^2$. -/
theorem hasFiniteMoment_slopeProductLaw
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂) :
    TauCeti.HasFiniteMoment 1 (slopeProductLaw P Z W σ t φ₁ φ₂) := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_slopeProductLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  obtain ⟨φ₁_lp, hφ₁_lp⟩ : ∃ φ₁_lp : Lp ℝ 2 (volume : Measure ℝ), ⇑φ₁_lp =ᵐ[volume] φ₁ :=
    ⟨((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).toLp φ₁,
      ((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).coeFn_toLp⟩
  have h1 : MemLp (kpzSlope Z W σ 0 φ₁) 1 P :=
    ((hasLaw_kpzSlope_zero hτ hZ hφ₁ hc₁ hφ₁_lp).memLp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)).mono_exponent one_le_two
  have h2 : MemLp (kpzSlope Z W σ t φ₂) 1 P :=
    (memLp_kpzSlope hZ ht hφ₂ hc₂).mono_exponent one_le_two
  have hP₁ : IsProbabilityMeasure (P.map (kpzSlope Z W σ 0 φ₁)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h1.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hP₂ : IsProbabilityMeasure (P.map (kpzSlope Z W σ t φ₂)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h2.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hint₁ : Integrable (fun x : ℝ ↦ |x|) (P.map (kpzSlope Z W σ 0 φ₁)) :=
    (integrable_map_measure measurable_norm.aestronglyMeasurable h1.aemeasurable).mpr
      (h1.norm.integrable le_rfl)
  have hint₂ : Integrable (fun y : ℝ ↦ |y|) (P.map (kpzSlope Z W σ t φ₂)) :=
    (integrable_map_measure measurable_norm.aestronglyMeasurable h2.aemeasurable).mpr
      (h2.norm.integrable le_rfl)
  have hint : Integrable (fun p : ℝ × ℝ ↦ !₂[p.1, p.2])
      ((P.map (kpzSlope Z W σ 0 φ₁)).prod (P.map (kpzSlope Z W σ t φ₂))) := by
    refine ((hint₁.comp_fst _).add (hint₂.comp_snd _)).mono'
      continuous_vec2_pair.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]
    exact norm_vec2_le_add p.1 p.2
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0,
    slopeProductLaw_def]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left]
  exact (lintegral_map'
    (measurable_coe_nnreal_ennreal.comp continuous_nnNorm.measurable).aemeasurable
    continuous_vec2_pair.aemeasurable).symm ▸ hint.hasFiniteIntegral.ne

end KPZSlopeMalliavin

end Papers.arxiv_2208_14987
