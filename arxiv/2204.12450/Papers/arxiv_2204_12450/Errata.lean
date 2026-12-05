module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_12450.Calculus
public import Papers.arxiv_2204_12450.FractionalKernels

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Errata Counterexamples for Generalized and Fractional Derivatives

Explicit, machine-checked counterexamples on genuine real-analytic carriers for statement
discrepancies in Zivlaei and Mingarelli, *On the basic theory of some generalized and fractional
derivatives* (`arXiv:2204.12450`, lines 1–664).

## Main declarations

- `Papers.«arxiv-2204.12450».trigKernel_half_pi_counterexample`
- `Papers.«arxiv-2204.12450».vivasCortezKernel_zero_weight_counterexample`
- `Papers.«arxiv-2204.12450».abuShadyKaabarKernel_gamma_pole`
- `Papers.«arxiv-2204.12450».guzmanKernel_line199_typo_witness`
- `Papers.«arxiv-2204.12450».ibp_without_lower_boundary_counterexample`
- `Papers.«arxiv-2204.12450».th5_1xx_counterexample`
- `Papers.«arxiv-2204.12450».riccati_large_u0_blowup_counterexample`
- `Papers.«arxiv-2204.12450».riccati_interior_zero_ph_counterexample`

## Source correspondence

* `main.tex`: Theorem `\ref{th1}` and Corollary `\ref{th2.7}` for
  `\eqref{eq009}` at `t = \pi/2`; Theorems `\ref{th1}`, `\ref{th2}`, and Corollary `\ref{cor01}`
  for `\eqref{eq002y}` when `F(t, \alpha) = 0`; line 139 and `\eqref{eq003}` Gamma-pole witness;
  line 199 Guzmán derivative formula typo for `\eqref{eq002x}`; Section 4 Generalized Integration
  by Parts Corollary (line 440); Section 5 Theorem `\ref{th5.1xx}` (lines 455–460); Section 6
  Riccati Theorem (lines 577–604). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set MeasureTheory
open scoped Topology NNReal

/-! ### 1. Trigonometric Kernel at `t = π / 2` -/

/-- At `α = 1 / 2` and `t = π / 2 ≥ 0`, the trigonometric kernel `trigKernel` maps every `h` to
`π / 2`, so `x ↦ |x - π / 2|` has `p`-derivative `0` at `π / 2` even though it is neither
differentiable there in the ordinary sense nor satisfies Hypothesis `(H)`. -/
theorem trigKernel_half_pi_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 ≤ Real.pi / 2 ∧
      HasPDerivAt (trigKernel (1 / 2 : ℝ)) (fun x : ℝ ↦ |x - Real.pi / 2|) 0 (Real.pi / 2) ∧
      PDifferentiableAt (trigKernel (1 / 2 : ℝ)) (fun x : ℝ ↦ |x - Real.pi / 2|) (Real.pi / 2) ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x - Real.pi / 2|) (Real.pi / 2) ∧
      ¬ HasHypHAt (trigKernel (1 / 2 : ℝ)) (Real.pi / 2) := by
  have htrig : ∀ h : ℝ, trigKernel (1 / 2 : ℝ) (Real.pi / 2) h = Real.pi / 2 := fun h ↦ by
    rw [trigKernel_apply, Real.cos_pi_div_two]
    norm_num
  have hpd : HasPDerivAt (trigKernel (1 / 2 : ℝ))
      (fun x : ℝ ↦ |x - Real.pi / 2|) 0 (Real.pi / 2) := by
    rw [hasPDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [htrig h]
    simp
  have hnot_diff : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x - Real.pi / 2|) (Real.pi / 2) := by
    intro hdiff
    have hshift : DifferentiableAt ℝ (fun y : ℝ ↦ y + Real.pi / 2) 0 := by fun_prop
    have hdiff' : DifferentiableAt ℝ (fun x : ℝ ↦ |x - Real.pi / 2|) ((0 : ℝ) + Real.pi / 2) := by
      simpa using hdiff
    have hcomp : DifferentiableAt ℝ
        ((fun x : ℝ ↦ |x - Real.pi / 2|) ∘ fun y : ℝ ↦ y + Real.pi / 2) 0 :=
      hdiff'.comp (0 : ℝ) hshift
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      simpa [Function.comp_def, add_sub_cancel_right] using hcomp
    exact not_differentiableAt_abs_zero habs
  have hnot_hyp : ¬ HasHypHAt (trigKernel (1 / 2 : ℝ)) (Real.pi / 2) := by
    intro hp
    obtain ⟨hPlus, -, -, -, hhP_eq, -⟩ := hp.exists_sol_plus_minus
    obtain ⟨ε, hε_eq, hε_pos⟩ := (Eventually.and hhP_eq self_mem_nhdsWithin).exists
    rw [htrig] at hε_eq
    linarith [show (0 : ℝ) < ε from hε_pos]
  exact ⟨by norm_num, by norm_num, by positivity, hpd, hasPDerivAt_pDifferentiableAt hpd,
    hnot_diff, hnot_hyp⟩

/-! ### 2. Vivas-Cortez Kernel with Vanishing Weight `F(t, α) = 0` -/

/-- When `F := fun _ _ ↦ 0`, `α = 1 / 2`, and `t = 1 > 0`, the indicator-like function
`x ↦ if x = 1 then 1 else 0` has `vivasCortezKernel F α`-derivative `0` at `1`, yet is neither
continuous nor differentiable at `1`, and `vivasCortezKernel F α` fails Hypothesis `(H)` at `1`. -/
theorem vivasCortezKernel_zero_weight_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      HasPDerivAt (vivasCortezKernel (fun _ _ : ℝ ↦ (0 : ℝ)) (1 / 2 : ℝ))
        (fun x : ℝ ↦ if x = 1 then (1 : ℝ) else 0) 0 1 ∧
      ¬ ContinuousAt (fun x : ℝ ↦ if x = 1 then (1 : ℝ) else 0) 1 ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ ↦ if x = 1 then (1 : ℝ) else 0) 1 ∧
      ¬ HasHypHAt (vivasCortezKernel (fun _ _ : ℝ ↦ (0 : ℝ)) (1 / 2 : ℝ)) 1 := by
  let F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let f : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
  have hpd : HasPDerivAt (vivasCortezKernel F (1 / 2 : ℝ)) f 0 1 := by
    rw [hasPDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [vivasCortezKernel_apply, F, f]
  have hnot_cont : ¬ ContinuousAt f 1 := by
    intro hcont
    have hlim1 : Tendsto f (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      simpa [f] using ht
    have hlim0 : Tendsto f (𝓝[≠] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : x ≠ 1 := hx
      simp [f, hx1]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
    norm_num at h01
  have hnot_diff : ¬ DifferentiableAt ℝ f 1 := fun hd ↦ hnot_cont hd.continuousAt
  have hnot_hyp : ¬ HasHypHAt (vivasCortezKernel F (1 / 2 : ℝ)) 1 := fun hp ↦
    hnot_cont (hp.continuousAt_of_hasPDerivAt hpd)
  exact ⟨by norm_num, by norm_num, by norm_num, hpd, hnot_cont, hnot_diff, hnot_hyp⟩

/-! ### 3. Abu-Shady–Kaabar Kernel Gamma-Pole Witness and Guzmán Line-199 Typo -/

/-- For `α = 1 / 2` and `β = -1 / 2`, all standing constraints `0 < α < 1`, `β ≠ 0`, and
`β ∉ ℤ⁻` hold, yet `β - α + 1 = 0` hits the simple pole of `Real.Gamma` at `0`, where
`|Real.Gamma x| → +∞` as `x → 0` (`x ≠ 0`). -/
theorem abuShadyKaabarKernel_gamma_pole :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (-1 / 2 : ℝ) ≠ 0 ∧
      (∀ n : ℕ, 0 < n → (-1 / 2 : ℝ) ≠ -(n : ℝ)) ∧
      ((-1 / 2 : ℝ) - (1 / 2 : ℝ) + 1 = 0) ∧
      Tendsto (fun x : ℝ ↦ |Real.Gamma x|) (𝓝[≠] (0 : ℝ)) atTop := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun n hn heq ↦ ?_, by ring, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · have hcont1 : ContinuousAt Real.Gamma (1 : ℝ) :=
      (Real.hasDerivAt_Gamma_of_pos zero_lt_one).continuousAt
    have hshift : ContinuousAt (fun x : ℝ ↦ |Real.Gamma (x + 1)|) 0 :=
      (continuous_abs.continuousAt.comp (by simpa using hcont1)).comp
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ x + 1) 0)
    have hnum : Tendsto (fun x : ℝ ↦ |Real.Gamma (x + 1)|) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa [Real.Gamma_one] using hshift.tendsto.mono_left nhdsWithin_le_nhds
    have habs_gt : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hx ↦ abs_pos.mpr hx⟩
    have hinv : Tendsto (fun x : ℝ ↦ |x|⁻¹) (𝓝[≠] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp habs_gt
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hnum hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.Gamma_add_one hx, abs_mul, mul_comm |x| |Real.Gamma x|,
      mul_inv_cancel_right₀ (abs_ne_zero.mpr hx)]

/-- At `α = 1 / 2`, `t = 4`, and `f = id`, the Guzmán `N`-derivative equals
`exp (4 ^ (-1/2)) = exp (1/2)`, refuting the line 199 printed formula `e^{t^α} f'(t)`. -/
theorem guzmanKernel_line199_typo_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧
      pDeriv (guzmanKernel (1 / 2 : ℝ)) id 4 = Real.exp (1 / 2 : ℝ) ∧
      pDeriv (guzmanKernel (1 / 2 : ℝ)) id 4 ≠
        Real.exp ((4 : ℝ) ^ (1 / 2 : ℝ)) * deriv (id : ℝ → ℝ) 4 := by
  have hpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow_neg : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), hpow_half]
    norm_num
  have hpd : HasPDerivAt (guzmanKernel (1 / 2 : ℝ)) id (Real.exp (1 / 2 : ℝ)) 4 := by
    have hcomp := hasPDerivAt_comp_hasDerivAt (p := guzmanKernel (1 / 2 : ℝ))
      (by simp [guzmanKernel_apply]) (hasDerivAt_guzmanKernel (1 / 2 : ℝ) 4 0) (hasDerivAt_id 4)
    rw [hpow_neg, mul_one] at hcomp
    exact hcomp
  have hpDeriv_eq : pDeriv (guzmanKernel (1 / 2 : ℝ)) id 4 = Real.exp (1 / 2 : ℝ) :=
    hasPDerivAt_pDeriv_eq hpd
  refine ⟨by norm_num, by norm_num, by norm_num, hpDeriv_eq, ?_⟩
  rw [hpDeriv_eq, hpow_half, deriv_id, mul_one]
  exact fun h ↦ by linarith [Real.exp_injective h]

/-! ### 4. Integration by Parts Without the Lower Boundary Term -/

private lemma hasDerivAt_add_id (t h : ℝ) : HasDerivAt (fun x : ℝ ↦ t + x) 1 h := by
  simpa using (hasDerivAt_id h).const_add t

private lemma deriv_add_id_zero (t : ℝ) : deriv (fun x : ℝ ↦ t + x) 0 = 1 :=
  (hasDerivAt_add_id t 0).deriv

private lemma hasHypHAt_add_id (t : ℝ) : HasHypHAt (fun t h : ℝ ↦ t + h) t := by
  refine hasHypHAt_of_c1_deriv_ne_zero zero_lt_one (by simp)
    (fun h _ ↦ (hasDerivAt_add_id t h).differentiableAt) ?_ (by simp [deriv_add_id_zero])
  have hd : deriv (fun h : ℝ ↦ t + h) = fun _ ↦ (1 : ℝ) :=
    funext fun h ↦ (hasDerivAt_add_id t h).deriv
  rw [hd]
  exact continuousOn_const

/-- For `p(t, h) = t + h`, `[a, b] = [0, 1]`, and constant functions `f = g = 1`, all regularity
assumptions hold, yet `pIntegral p (f * pDeriv p g) 0 1 = 0` differs from
`f 1 * g 1 - pIntegral p (pDeriv p f * g) 0 1 = 1` because `- f 0 * g 0 = -1` is omitted. -/
theorem ibp_without_lower_boundary_counterexample :
    HasHypHOn (fun t h : ℝ ↦ t + h) (Set.Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (fun h : ℝ ↦ t + h) 0 ≠ 0) ∧
      pIntegral (fun t h : ℝ ↦ t + h)
        (fun x ↦ (1 : ℝ) * pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x) 0 1 = 0 ∧
      (1 : ℝ) * 1 - pIntegral (fun t h : ℝ ↦ t + h)
        (fun x ↦ pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x * 1) 0 1 = 1 ∧
      pIntegral (fun t h : ℝ ↦ t + h)
        (fun x ↦ (1 : ℝ) * pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x) 0 1 ≠
      (1 : ℝ) * 1 - pIntegral (fun t h : ℝ ↦ t + h)
        (fun x ↦ pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x * 1) 0 1 := by
  have hp_on : HasHypHOn (fun t h : ℝ ↦ t + h) (Set.Ioo (0 : ℝ) 1) := by
    rw [hasHypHOn_iff]
    exact fun t _ ↦ hasHypHAt_add_id t
  have hnz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (fun h : ℝ ↦ t + h) 0 ≠ 0 := fun t _ ↦ by
    rw [deriv_add_id_zero]
    norm_num
  have hI1 : pIntegral (fun t h : ℝ ↦ t + h)
      (fun x ↦ (1 : ℝ) * pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x) 0 1 = 0 := by
    simp [pDeriv_const, pIntegral_zero]
  have hI2 : (1 : ℝ) * 1 - pIntegral (fun t h : ℝ ↦ t + h)
      (fun x ↦ pDeriv (fun t h : ℝ ↦ t + h) (fun _ ↦ (1 : ℝ)) x * 1) 0 1 = 1 := by
    simp [pDeriv_const, pIntegral_zero]
  refine ⟨hp_on, hnz, hI1, hI2, ?_⟩
  rw [hI1, hI2]
  norm_num

/-! ### 5. Exceptional Kernel with Nonvanishing `p`-Derivative (`p(t, h) = t + h ^ 3`) -/

private lemma Ioo_mem_nhdsGT_zero {a : ℝ} (ha : 0 < a) : Set.Ioo (0 : ℝ) a ∈ 𝓝[>] (0 : ℝ) :=
  Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha))
    self_mem_nhdsWithin) fun _ h ↦ ⟨h.2, h.1⟩

private lemma hasDerivAt_cubic_kernel (t h : ℝ) :
    HasDerivAt (fun x : ℝ ↦ t + x ^ 3) (3 * h ^ 2) h := by
  simpa using (hasDerivAt_pow 3 h).const_add t

private lemma hasHypHAt_cubic_kernel (t : ℝ) : HasHypHAt (fun t h : ℝ ↦ t + h ^ 3) t := by
  rw [hasHypHAt_iff]
  refine ⟨⟨1, zero_lt_one, fun h _ ↦ (hasDerivAt_cubic_kernel t h).differentiableAt, ?_⟩,
    fun δ hδ ↦ ?_⟩
  · have hd : deriv (fun h : ℝ ↦ t + h ^ 3) = fun h ↦ 3 * h ^ 2 :=
      funext fun h ↦ (hasDerivAt_cubic_kernel t h).deriv
    rw [hd]
    exact Continuous.continuousOn (by fun_prop)
  · filter_upwards [Ioo_mem_nhdsGT_zero (pow_pos hδ 3)] with ε hε
    let r : ℝ := ε ^ (1 / 3 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hε.1 (1 / 3 : ℝ)
    have hr_lt : r < δ := by
      have hpow : r < (δ ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow hε.1.le hε.2 (by norm_num)
      have hδ3 : (δ ^ 3) ^ (1 / 3 : ℝ) = δ := by
        rw [← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ.le]
        norm_num
      exact hpow.trans_eq hδ3
    have hr_cube : r ^ 3 = ε := by
      dsimp only [r]
      rw [← Real.rpow_natCast (ε ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hε.1.le]
      norm_num
    have hball_pos : r ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt
    have hball_neg : -r ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Real.dist_eq, abs_neg, abs_of_pos hr_pos] using hr_lt
    exact ⟨⟨r, hball_pos, by rw [hr_cube]⟩, ⟨-r, hball_neg, by ring_nf; rw [hr_cube]⟩⟩

private noncomputable def signedCubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

private lemma signedCubeRoot_def :
    signedCubeRoot = fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) :=
  rfl

private lemma signedCubeRoot_apply (x : ℝ) :
    signedCubeRoot x = if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) :=
  rfl

private lemma signedCubeRoot_abs_eq (x : ℝ) : |signedCubeRoot x| = |x| ^ (1 / 3 : ℝ) := by
  by_cases hx : 0 ≤ x
  · simp [signedCubeRoot_apply, hx, abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg]
  · have hx_lt : x < 0 := lt_of_not_ge hx
    simp [signedCubeRoot_apply, hx, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hx_lt).le _),
      abs_of_neg hx_lt]

private lemma signedCubeRoot_cube (h : ℝ) : signedCubeRoot (h ^ 3) = h := by
  by_cases hh : 0 ≤ h
  · have h3 : 0 ≤ h ^ 3 := pow_nonneg hh 3
    simp only [signedCubeRoot_apply, h3, ↓reduceIte]
    rw [← Real.rpow_natCast h 3, ← Real.rpow_mul hh]
    norm_num
  · have hh_lt : h < 0 := lt_of_not_ge hh
    have hsq : 0 < h ^ 2 := sq_pos_of_neg hh_lt
    have h3 : h ^ 3 < 0 := by
      rw [show h ^ 3 = h * h ^ 2 by ring]
      exact mul_neg_of_neg_of_pos hh_lt hsq
    simp only [signedCubeRoot_apply, not_le.mpr h3, ↓reduceIte]
    rw [show -(h ^ 3) = (-h) ^ 3 by ring, ← Real.rpow_natCast (-h) 3,
      ← Real.rpow_mul (neg_pos.mpr hh_lt).le]
    norm_num

private lemma continuous_signedCubeRoot : Continuous signedCubeRoot := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : signedCubeRoot =ᶠ[𝓝 x] fun y : ℝ ↦ -((-y) ^ (1 / 3 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      simp [signedCubeRoot_apply, not_le.mpr hy]
    have hcat : ContinuousAt (fun y : ℝ ↦ -((-y) ^ (1 / 3 : ℝ))) x :=
      (ContinuousAt.rpow_const continuousAt_neg (Or.inl (neg_pos.mpr hx_neg).ne')).neg
    exact hcat.congr hev.symm
  · have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (1 / 3 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcat : ContinuousAt (fun y : ℝ ↦ |y| ^ (1 / 3 : ℝ)) 0 :=
        ContinuousAt.rpow_const continuous_abs.continuousAt (Or.inr (by norm_num))
      simpa using hcat.tendsto
    have hzero : signedCubeRoot 0 = 0 := by simp [signedCubeRoot_apply]
    rw [ContinuousAt, hzero, tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs, signedCubeRoot_abs_eq] using hlim
  · have hev : signedCubeRoot =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      simp [signedCubeRoot_apply, hy.le]
    have hcat : ContinuousAt (fun y : ℝ ↦ y ^ (1 / 3 : ℝ)) x :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl hx_pos.ne')
    exact hcat.congr hev.symm

private lemma differentiableAt_signedCubeRoot {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ signedCubeRoot t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : signedCubeRoot =ᶠ[𝓝 t] fun y : ℝ ↦ -((-y) ^ (1 / 3 : ℝ)) := by
      filter_upwards [Iio_mem_nhds ht_neg] with y hy
      simp [signedCubeRoot_apply, not_le.mpr hy]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) t := (hasDerivAt_id t).neg
    have hrpow : HasDerivAt (fun y : ℝ ↦ (-y) ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * (-t) ^ ((1 / 3 : ℝ) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht_neg).ne')).comp t hneg
    exact hrpow.neg.differentiableAt.congr_of_eventuallyEq hev
  · have hev : signedCubeRoot =ᶠ[𝓝 t] fun y : ℝ ↦ y ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with y hy
      simp [signedCubeRoot_apply, hy.le]
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * t ^ ((1 / 3 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    exact hrpow.differentiableAt.congr_of_eventuallyEq hev

/-- For `p(t, h) = t + h ^ 3` and `f(x) = x ^ (1/3)` (odd cube root), `p` satisfies Hypothesis `(H)`
everywhere, `p(t, 0) = t`, `p_h(t, 0) = 0`, the strict ordering conditions around `t` hold for all
`t, h`, `f` is continuous on `ℝ`, and `f` is `p`-differentiable everywhere, yet `D_p f(0) = 1 ≠ 0`.
-/
theorem th5_1xx_counterexample :
    HasHypHOn (fun t h : ℝ ↦ t + h ^ 3) Set.univ ∧
      (∀ t : ℝ, (fun h : ℝ ↦ t + h ^ 3) 0 = t ∧
        DifferentiableAt ℝ (fun h : ℝ ↦ t + h ^ 3) 0 ∧
        deriv (fun h : ℝ ↦ t + h ^ 3) 0 = 0) ∧
      (∀ t h : ℝ, (h < 0 → t + h ^ 3 < t) ∧ (0 < h → t < t + h ^ 3)) ∧
      Continuous (fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))) ∧
      PDifferentiableOn (fun t h : ℝ ↦ t + h ^ 3)
        (fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))) Set.univ ∧
      HasPDerivAt (fun t h : ℝ ↦ t + h ^ 3)
        (fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))) 1 0 ∧
      pDeriv (fun t h : ℝ ↦ t + h ^ 3)
        (fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))) 0 = 1 ∧
      pDeriv (fun t h : ℝ ↦ t + h ^ 3)
        (fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))) 0 ≠ 0 := by
  have hp_on : HasHypHOn (fun t h : ℝ ↦ t + h ^ 3) Set.univ := by
    rw [hasHypHOn_iff]
    exact fun t _ ↦ hasHypHAt_cubic_kernel t
  have hp_zero : ∀ t : ℝ, (fun h : ℝ ↦ t + h ^ 3) 0 = t ∧
      DifferentiableAt ℝ (fun h : ℝ ↦ t + h ^ 3) 0 ∧
      deriv (fun h : ℝ ↦ t + h ^ 3) 0 = 0 := fun t ↦ by
    have hd := hasDerivAt_cubic_kernel t 0
    refine ⟨by ring, hd.differentiableAt, ?_⟩
    simp [hd.deriv]
  have hp_sign : ∀ t h : ℝ, (h < 0 → t + h ^ 3 < t) ∧ (0 < h → t < t + h ^ 3) := fun t h ↦ by
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · have hsq : 0 < h ^ 2 := sq_pos_of_neg hh
      have h3 : h ^ 3 < 0 := by
        rw [show h ^ 3 = h * h ^ 2 by ring]
        exact mul_neg_of_neg_of_pos hh hsq
      linarith
    · have h3 : 0 < h ^ 3 := pow_pos hh 3
      linarith
  have hpd0 : HasPDerivAt (fun t h : ℝ ↦ t + h ^ 3) signedCubeRoot 1 0 := by
    rw [hasPDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    have h0 : signedCubeRoot 0 = 0 := by simp [signedCubeRoot_apply]
    rw [zero_add, signedCubeRoot_cube, h0, sub_zero, div_self hne]
  have hpdiff : PDifferentiableOn (fun t h : ℝ ↦ t + h ^ 3) signedCubeRoot Set.univ := by
    rw [pDifferentiableOn_iff]
    intro t _
    by_cases ht : t = 0
    · subst ht; exact hasPDerivAt_pDifferentiableAt hpd0
    · have hfd := (differentiableAt_signedCubeRoot ht).hasDerivAt
      have hpd_t := hasPDerivAt_comp_hasDerivAt (p := fun t h : ℝ ↦ t + h ^ 3)
        (hp_zero t).1 (hasDerivAt_cubic_kernel t 0) hfd
      exact hasPDerivAt_pDifferentiableAt hpd_t
  rw [← signedCubeRoot_def]
  refine ⟨hp_on, hp_zero, hp_sign, continuous_signedCubeRoot, hpdiff, hpd0,
    hasPDerivAt_pDeriv_eq hpd0, ?_⟩
  rw [hasPDerivAt_pDeriv_eq hpd0]
  norm_num

/-! ### 6. Riccati Equation Blow-Up for Large `|u₀|` -/

/-- For `p(t, h) = t + h`, `T = 1 / 4`, `q = 0`, `b = 1`, and `u₀ = -10`, all standing assumptions
and the integral norm bound `1 / 4 < 1 / 2` hold, yet the Riccati initial value problem
`D_p u(t) + u(t)^2 = 0`, `u(0) = -10` has no continuous solution on `[0, 1 / 4]`. -/
theorem riccati_large_u0_blowup_counterexample :
    HasHypHOn (fun t h : ℝ ↦ t + h) Set.univ ∧
      (∀ t : ℝ, deriv (fun h : ℝ ↦ t + h) 0 = 1) ∧
      ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) (1 / 4)) ∧
      (∫ s in (0 : ℝ)..(1 / 4 : ℝ), |1 / deriv (fun h : ℝ ↦ s + h) 0|) <
        min ((1 : ℝ) / (0 + (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) ∧
      ¬ ∃ u : ℝ → ℝ, ContinuousOn u (Set.Icc (0 : ℝ) (1 / 4)) ∧ u 0 = -10 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4),
          HasPDerivAt (fun t h : ℝ ↦ t + h) u (0 - u t ^ 2) t := by
  have hp_on : HasHypHOn (fun t h : ℝ ↦ t + h) Set.univ := by
    rw [hasHypHOn_iff]
    exact fun t _ ↦ hasHypHAt_add_id t
  have hderiv1 : ∀ t : ℝ, deriv (fun h : ℝ ↦ t + h) 0 = 1 := deriv_add_id_zero
  have hint_lt : (∫ s in (0 : ℝ)..(1 / 4 : ℝ), |1 / deriv (fun h : ℝ ↦ s + h) 0|) <
      min ((1 : ℝ) / (0 + (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) := by
    simp_rw [hderiv1]
    norm_num
  refine ⟨hp_on, hderiv1, continuousOn_const, hint_lt, ?_⟩
  rintro ⟨u, hu_cont, hu0, hu_ode⟩
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt u (-(u t ^ 2)) t := fun t ht ↦ by
    have hd := (hasHypHAt_add_id t).hasDerivAt_of_hasPDerivAt (by rw [hderiv1]; norm_num)
      (hu_ode t ht)
    simpa [hderiv1] using hd
  have hinv_eq : ∀ t : ℝ, (0 : ℝ) < t → t ≤ 1 / 4 →
      (∀ x ∈ Set.Icc (0 : ℝ) t, u x ≠ 0) → (u t)⁻¹ - t = -1 / 10 := fun t ht_pos ht_le hnz ↦ by
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ (u x)⁻¹ - x) (Set.Icc (0 : ℝ) t) :=
      ((hu_cont.mono (Set.Icc_subset_Icc_right ht_le)).inv₀ hnz).sub continuousOn_id
    have hderiv_inv : ∀ x ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun y : ℝ ↦ (u y)⁻¹ - y) 0 x :=
      fun x hx ↦ by
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hx.1, hx.2.trans_le ht_le⟩
        have hux : u x ≠ 0 := hnz x (Ioo_subset_Icc_self hx)
        have h1 : HasDerivAt (fun y : ℝ ↦ (u y)⁻¹) (-(-(u x ^ 2)) / (u x) ^ 2) x :=
          (hu_deriv x hx_mem).inv hux
        have h1' : HasDerivAt (fun y : ℝ ↦ (u y)⁻¹) 1 x := by
          simpa [div_self (pow_ne_zero 2 hux)] using h1
        simpa using h1'.fun_sub (hasDerivAt_id x)
    obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (u y)⁻¹ - y) (fun _ ↦ 0)
      ht_pos hcont_inv hderiv_inv
    have hnum_zero : (u t)⁻¹ - t - ((u 0)⁻¹ - 0) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    linarith [show (u 0)⁻¹ - 0 = -1 / 10 by rw [hu0]; norm_num]
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (1 / 4) | u t = 0}
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S :=
      hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let c : ℝ := sInf S
    have hc_mem : c ∈ S := hS_closed.csInf_mem hS hS_bdd
    have hc_pos : 0 < c := by
      refine lt_of_le_of_ne hc_mem.1.1 ?_
      intro h0
      have hu_c : u c = 0 := hc_mem.2
      rw [← h0, hu0] at hu_c
      norm_num at hu_c
    have hnz_Ico : ∀ x ∈ Set.Ico (0 : ℝ) c, u x ≠ 0 := fun x hx hux ↦ by
      have hx_mem : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hc_mem.1.2⟩, hux⟩
      exact absurd (csInf_le hS_bdd hx_mem) (not_le.mpr hx.2)
    have hprod_ev : ∀ᶠ t in 𝓝[<] c, u t * (t - 1 / 10) = 1 := by
      filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
      have hIcc : Set.Icc (0 : ℝ) t ⊆ Set.Ico (0 : ℝ) c := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht.2⟩
      have heq := hinv_eq t ht.1 (ht.2.le.trans hc_mem.1.2) fun x hx ↦ hnz_Ico x (hIcc hx)
      have hut : u t ≠ 0 := hnz_Ico t ⟨ht.1.le, ht.2⟩
      have hinv : (u t)⁻¹ = t - 1 / 10 := by linarith
      rw [← hinv, mul_inv_cancel₀ hut]
    have hnhds_le : 𝓝[<] c ≤ 𝓝[Set.Icc (0 : ℝ) (1 / 4)] c := by
      refine nhdsWithin_le_iff.mpr ?_
      filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
      exact ⟨ht.1.le, ht.2.le.trans hc_mem.1.2⟩
    have hu_lim : Tendsto u (𝓝[<] c) (𝓝 0) := by
      have hc0 : ContinuousWithinAt u (Set.Icc (0 : ℝ) (1 / 4)) c := hu_cont c hc_mem.1
      rw [ContinuousWithinAt, hc_mem.2] at hc0
      exact hc0.mono_left hnhds_le
    have hlin_lim : Tendsto (fun t : ℝ ↦ t - 1 / 10) (𝓝[<] c) (𝓝 (c - 1 / 10)) := by
      have hc_lin : ContinuousAt (fun t : ℝ ↦ t - 1 / 10) c := by fun_prop
      exact hc_lin.tendsto.mono_left nhdsWithin_le_nhds
    have hzero_lim : Tendsto (fun t : ℝ ↦ u t * (t - 1 / 10)) (𝓝[<] c) (𝓝 0) := by
      simpa using hu_lim.mul hlin_lim
    have hone_lim : Tendsto (fun t : ℝ ↦ u t * (t - 1 / 10)) (𝓝[<] c) (𝓝 1) :=
      tendsto_const_nhds.congr' (hprod_ev.mono fun _ h ↦ h.symm)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero_lim hone_lim
    norm_num at h01
  · have hnz_all : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), u x ≠ 0 := fun x hx hux ↦
      hS ⟨x, hx, hux⟩
    have heq := hinv_eq (1 / 10 : ℝ) (by norm_num) (by norm_num)
      fun x hx ↦ hnz_all x ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hinv0 : (u (1 / 10 : ℝ))⁻¹ = 0 := by linarith
    have hu10 : u (1 / 10 : ℝ) ≠ 0 := hnz_all (1 / 10) ⟨by norm_num, by norm_num⟩
    exact inv_ne_zero hu10 hinv0

/-! ### 7. Riccati Equation with Interior Zero of `p_h(·, 0)` -/

private noncomputable def singMidpointKernel (t h : ℝ) : ℝ :=
  t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3

private lemma singMidpointKernel_apply (t h : ℝ) :
    singMidpointKernel t h = t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3 := rfl

private lemma hasDerivAt_singMidpointKernel (t h : ℝ) :
    HasDerivAt (singMidpointKernel t) (100 * |t - 1 / 2| ^ (1 / 2 : ℝ) + 3 * h ^ 2) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * x)
      (100 * |t - 1 / 2| ^ (1 / 2 : ℝ)) h := by
    simpa using ((hasDerivAt_id h).const_mul (100 * |t - 1 / 2| ^ (1 / 2 : ℝ))).const_add t
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * h ^ 2) h := by
    simpa using hasDerivAt_pow 3 h
  exact h1.add h2

private lemma deriv_singMidpointKernel_zero (t : ℝ) :
    deriv (singMidpointKernel t) 0 = 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) := by
  simpa using (hasDerivAt_singMidpointKernel t 0).deriv

private lemma hasHypHAt_singMidpointKernel (t : ℝ) : HasHypHAt singMidpointKernel t := by
  rw [hasHypHAt_iff]
  refine ⟨⟨1, zero_lt_one, fun h _ ↦ (hasDerivAt_singMidpointKernel t h).differentiableAt, ?_⟩,
    fun δ hδ ↦ ?_⟩
  · have hd : deriv (singMidpointKernel t) =
        fun h ↦ 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) + 3 * h ^ 2 :=
      funext fun h ↦ (hasDerivAt_singMidpointKernel t h).deriv
    rw [hd]
    exact Continuous.continuousOn (by fun_prop)
  · let r : ℝ := min δ 1 / 2
    have hr_pos : 0 < r := half_pos (lt_min hδ zero_lt_one)
    have hr_lt : r < δ := by
      calc r = min δ 1 / 2 := rfl
        _ ≤ δ / 2 := by gcongr; exact min_le_left δ 1
        _ < δ := half_lt_self hδ
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    have hc_nonneg : 0 ≤ 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) := by positivity
    have hcont : ContinuousOn (singMidpointKernel t) (Set.Icc (-r) r) := by
      rw [show singMidpointKernel t = fun h ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3
        from funext (singMidpointKernel_apply t)]
      exact Continuous.continuousOn (by fun_prop)
    have hIVT := intermediate_value_Icc (by linarith : -r ≤ r) hcont
    have hlow : singMidpointKernel t (-r) ≤ t - r ^ 3 := by
      rw [singMidpointKernel_apply]
      have hmul : 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * (-r) ≤ 0 := by nlinarith
      linarith [show (-r) ^ 3 = -(r ^ 3) by ring]
    have hhigh : t + r ^ 3 ≤ singMidpointKernel t r := by
      rw [singMidpointKernel_apply]
      have hmul : 0 ≤ 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * r := mul_nonneg hc_nonneg hr_pos.le
      linarith
    filter_upwards [Ioo_mem_nhdsGT_zero hr3_pos] with ε hε
    have hplus_mem : t + ε ∈ Set.Icc (singMidpointKernel t (-r)) (singMidpointKernel t r) :=
      ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hminus_mem : t - ε ∈ Set.Icc (singMidpointKernel t (-r)) (singMidpointKernel t r) :=
      ⟨by linarith [hε.2], by linarith [hε.1]⟩
    obtain ⟨h₁, hh₁_Icc, hh₁_eq⟩ := hIVT hplus_mem
    obtain ⟨h₂, hh₂_Icc, hh₂_eq⟩ := hIVT hminus_mem
    have hmem_ball : ∀ h ∈ Set.Icc (-r) r, h ∈ Metric.ball (0 : ℝ) δ := fun h hh ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hh.1, hr_lt], by linarith [hh.2, hr_lt]⟩
    exact ⟨⟨h₁, hmem_ball h₁ hh₁_Icc, hh₁_eq⟩, ⟨h₂, hmem_ball h₂ hh₂_Icc, hh₂_eq⟩⟩

private lemma inv_deriv_singMidpointKernel_zero (s : ℝ) :
    (deriv (singMidpointKernel s) 0)⁻¹ = (100 : ℝ)⁻¹ * |s - 1 / 2| ^ (-1 / 2 : ℝ) := by
  rw [deriv_singMidpointKernel_zero, mul_inv, ← Real.rpow_neg (abs_nonneg _),
    show -(1 / 2 : ℝ) = -1 / 2 by ring]

private lemma intervalIntegrable_abs_sub_half_right {c : ℝ} (hc : 1 / 2 ≤ c) :
    IntervalIntegrable (fun s : ℝ ↦ |s - 1 / 2| ^ (-1 / 2 : ℝ)) volume (1 / 2) c := by
  have hrpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 (c - 1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hshift := hrpow.comp_sub_right (1 / 2 : ℝ)
  simp only [zero_add, sub_add_cancel] at hshift
  refine hshift.congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hc] at hs
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]

private lemma intervalIntegrable_abs_sub_half_left {c : ℝ} (hc : c ≤ 1 / 2) :
    IntervalIntegrable (fun s : ℝ ↦ |s - 1 / 2| ^ (-1 / 2 : ℝ)) volume c (1 / 2) := by
  have hrpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 (1 / 2 - c) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hshift := hrpow.comp_sub_left (1 / 2 : ℝ)
  simp only [sub_zero, sub_sub_cancel] at hshift
  refine hshift.symm.congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hc] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]

private lemma intervalIntegrable_abs_sub_half (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ |s - 1 / 2| ^ (-1 / 2 : ℝ)) volume a b := by
  suffices hle : ∀ x y : ℝ, x ≤ y →
      IntervalIntegrable (fun s : ℝ ↦ |s - 1 / 2| ^ (-1 / 2 : ℝ)) volume x y by
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · exact (hle b a hba).symm
  intro x y hxy
  rcases le_total y (1 / 2) with hy | hy
  · have hx : x ≤ 1 / 2 := hxy.trans hy
    exact (intervalIntegrable_abs_sub_half_left hx).mono_set
      (by rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc_right hy)
  · rcases le_total x (1 / 2) with hx | hx
    · exact (intervalIntegrable_abs_sub_half_left hx).trans
        (intervalIntegrable_abs_sub_half_right hy)
    · exact (intervalIntegrable_abs_sub_half_right hy).mono_set
        (by rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hy]; exact Set.Icc_subset_Icc_left hx)

private lemma integral_abs_sub_half_right {c : ℝ} (hc : 1 / 2 ≤ c) :
    ∫ s in (1 / 2 : ℝ)..c, |s - 1 / 2| ^ (-1 / 2 : ℝ) = 2 * (c - 1 / 2) ^ (1 / 2 : ℝ) := by
  have hcongr : ∫ s in (1 / 2 : ℝ)..c, |s - 1 / 2| ^ (-1 / 2 : ℝ) =
      ∫ s in (1 / 2 : ℝ)..c, (s - 1 / 2) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hc] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (1 / 2),
    sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num; ring

private lemma integral_abs_sub_half_left {c : ℝ} (hc : c ≤ 1 / 2) :
    ∫ s in c..(1 / 2 : ℝ), |s - 1 / 2| ^ (-1 / 2 : ℝ) = 2 * (1 / 2 - c) ^ (1 / 2 : ℝ) := by
  have hcongr : ∫ s in c..(1 / 2 : ℝ), |s - 1 / 2| ^ (-1 / 2 : ℝ) =
      ∫ s in c..(1 / 2 : ℝ), (1 / 2 - s) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hc] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (1 / 2),
    sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num; ring

private lemma intervalIntegrable_inv_deriv_singMidpoint (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (deriv (singMidpointKernel s) 0)⁻¹) volume a b := by
  simp_rw [inv_deriv_singMidpointKernel_zero]
  exact (intervalIntegrable_abs_sub_half a b).const_mul _

private lemma integral_inv_deriv_singMidpoint_zero_one_le :
    ∫ s in (0 : ℝ)..1, (deriv (singMidpointKernel s) 0)⁻¹ ≤ 4 / 100 := by
  simp_rw [inv_deriv_singMidpointKernel_zero, intervalIntegral.integral_const_mul]
  have hsplit : ∫ s in (0 : ℝ)..1, |s - 1 / 2| ^ (-1 / 2 : ℝ) =
      (∫ s in (0 : ℝ)..(1 / 2 : ℝ), |s - 1 / 2| ^ (-1 / 2 : ℝ)) +
        ∫ s in (1 / 2 : ℝ)..1, |s - 1 / 2| ^ (-1 / 2 : ℝ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_sub_half 0 (1 / 2))
      (intervalIntegrable_abs_sub_half (1 / 2) 1)).symm
  rw [hsplit, integral_abs_sub_half_left (by norm_num), integral_abs_sub_half_right (by norm_num)]
  have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma singMidpointKernel_deriv_nonneg (s : ℝ) :
    0 ≤ (deriv (singMidpointKernel s) 0)⁻¹ := by
  rw [deriv_singMidpointKernel_zero]
  positivity

private lemma abs_one_sub_sq_div_le (x s : ℝ) (hx : |x| ≤ 1 / 2) :
    |(1 - x ^ 2) / deriv (singMidpointKernel s) 0| ≤ (deriv (singMidpointKernel s) 0)⁻¹ := by
  have hw_nonneg := singMidpointKernel_deriv_nonneg s
  have hsq : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hnum : |1 - x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg x]
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hw_nonneg]
  exact mul_le_of_le_one_left hw_nonneg hnum

private lemma abs_integral_one_sub_sq_div_le {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ 1 / 2)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    |∫ s in a..b, (1 - u s ^ 2) / deriv (singMidpointKernel s) 0| ≤
      ∫ s in a..b, (deriv (singMidpointKernel s) 0)⁻¹ := by
  have hint_w : IntervalIntegrable (fun s ↦ (deriv (singMidpointKernel s) 0)⁻¹) volume a b :=
    intervalIntegrable_inv_deriv_singMidpoint a b
  have hint_sub : IntervalIntegrable
      (fun s ↦ (1 - u s ^ 2) / deriv (singMidpointKernel s) 0) volume a b := by
    simpa [div_eq_mul_inv] using hint_w.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hmono : ∀ s ∈ Set.Icc a b,
      |(1 - u s ^ 2) / deriv (singMidpointKernel s) 0| ≤ (deriv (singMidpointKernel s) 0)⁻¹ :=
    fun s hs ↦ abs_one_sub_sq_div_le (u s) s (hu_bound s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
  calc |∫ s in a..b, (1 - u s ^ 2) / deriv (singMidpointKernel s) 0|
      ≤ ∫ s in a..b, |(1 - u s ^ 2) / deriv (singMidpointKernel s) 0| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, (deriv (singMidpointKernel s) 0)⁻¹ :=
        intervalIntegral.integral_mono_on hab hint_sub.abs hint_w hmono

private noncomputable def singMidpointExt (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : ℝ :=
  v (Set.projIcc (0 : ℝ) 1 (by norm_num) s)

private lemma continuous_singMidpointExt (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (singMidpointExt v) :=
  v.continuous.comp continuous_projIcc

private noncomputable def singMidpointTop (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ pIntegral singMidpointKernel (fun s ↦ 1 - singMidpointExt v s ^ 2) 0 t.1,
    (continuousOn_pIntegral (by norm_num)
      ((continuous_const.fun_sub ((continuous_singMidpointExt v).fun_pow 2)).continuousOn)
      (intervalIntegrable_inv_deriv_singMidpoint 0 1)).domRestrict⟩

private lemma singMidpointTop_mapsTo :
    MapsTo singMidpointTop
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 2))
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 2)) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro t
  rw [Real.norm_eq_abs]
  change |pIntegral singMidpointKernel (fun s ↦ 1 - singMidpointExt v s ^ 2) 0 t.1| ≤ 1 / 2
  rw [pIntegral_def]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |singMidpointExt v s| ≤ 1 / 2 := fun s _ ↦ by
    simpa [singMidpointExt, Real.norm_eq_abs] using
      (v.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 (by norm_num) s)).trans hv
  have hle := abs_integral_one_sub_sq_div_le (continuous_singMidpointExt v) hbound
    ⟨le_refl 0, zero_le_one⟩ t.2 t.2.1
  calc |∫ s in (0 : ℝ)..t.1, (1 - singMidpointExt v s ^ 2) / deriv (singMidpointKernel s) 0|
      ≤ ∫ s in (0 : ℝ)..t.1, (deriv (singMidpointKernel s) 0)⁻¹ := hle
    _ ≤ ∫ s in (0 : ℝ)..1, (deriv (singMidpointKernel s) 0)⁻¹ :=
        intervalIntegral.integral_mono_interval (le_refl 0) t.2.1 t.2.2
          (Eventually.of_forall singMidpointKernel_deriv_nonneg)
          (intervalIntegrable_inv_deriv_singMidpoint 0 1)
    _ ≤ 4 / 100 := integral_inv_deriv_singMidpoint_zero_one_le
    _ ≤ 1 / 2 := by norm_num

private lemma singMidpointTop_contractingWith :
    ContractingWith (1 / 25 : ℝ≥0)
      (singMidpointTop_mapsTo.restrict singMidpointTop
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 2))
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 2))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
  intro t
  rw [Real.dist_eq]
  change |pIntegral singMidpointKernel (fun s ↦ 1 - singMidpointExt v₁.1 s ^ 2) 0 t.1 -
    pIntegral singMidpointKernel (fun s ↦ 1 - singMidpointExt v₂.1 s ^ 2) 0 t.1| ≤
    ((1 / 25 : ℝ≥0) : ℝ) * dist v₁.1 v₂.1
  rw [pIntegral_def, pIntegral_def]
  have hp_int := intervalIntegrable_inv_deriv_singMidpoint 0 1
  have hsub : Set.uIcc 0 t.1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right t.2.2
  have hv₁_norm : ‖v₁.1‖ ≤ 1 / 2 := by
    rw [← dist_zero_right]
    exact Metric.mem_closedBall.mp v₁.2
  have hv₂_norm : ‖v₂.1‖ ≤ 1 / 2 := by
    rw [← dist_zero_right]
    exact Metric.mem_closedBall.mp v₂.2
  have hcont₁ : Continuous (singMidpointExt v₁.1) := continuous_singMidpointExt v₁.1
  have hcont₂ : Continuous (singMidpointExt v₂.1) := continuous_singMidpointExt v₂.1
  have hint1 : IntervalIntegrable
      (fun s ↦ (1 - singMidpointExt v₁.1 s ^ 2) / deriv (singMidpointKernel s) 0) volume 0 t.1 :=
    (hp_int.mono_set hsub).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hint2 : IntervalIntegrable
      (fun s ↦ (1 - singMidpointExt v₂.1 s ^ 2) / deriv (singMidpointKernel s) 0) volume 0 t.1 :=
    (hp_int.mono_set hsub).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hdiff_eq : (fun s : ℝ ↦
      (1 - singMidpointExt v₁.1 s ^ 2) / deriv (singMidpointKernel s) 0 -
        (1 - singMidpointExt v₂.1 s ^ 2) / deriv (singMidpointKernel s) 0) =
      fun s : ℝ ↦ ((singMidpointExt v₂.1 s - singMidpointExt v₁.1 s) *
        (singMidpointExt v₂.1 s + singMidpointExt v₁.1 s)) *
          (deriv (singMidpointKernel s) 0)⁻¹ := by
    ext s; ring
  rw [hdiff_eq]
  have hint_diff : IntervalIntegrable
      (fun s ↦ ((singMidpointExt v₂.1 s - singMidpointExt v₁.1 s) *
        (singMidpointExt v₂.1 s + singMidpointExt v₁.1 s)) *
          (deriv (singMidpointKernel s) 0)⁻¹) volume 0 t.1 :=
    (hp_int.mono_set hsub).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t.1,
      |((singMidpointExt v₂.1 s - singMidpointExt v₁.1 s) *
          (singMidpointExt v₂.1 s + singMidpointExt v₁.1 s)) *
          (deriv (singMidpointKernel s) 0)⁻¹| ≤
        dist v₁.1 v₂.1 * (deriv (singMidpointKernel s) 0)⁻¹ := fun s _ ↦ by
    have hdist_s : |singMidpointExt v₂.1 s - singMidpointExt v₁.1 s| ≤ dist v₁.1 v₂.1 := by
      have h := ContinuousMap.dist_apply_le_dist (f := v₁.1) (g := v₂.1)
        (Set.projIcc (0 : ℝ) 1 (by norm_num) s)
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h
    have h1 : |singMidpointExt v₁.1 s| ≤ 1 / 2 := by
      simpa [singMidpointExt, Real.norm_eq_abs] using
        (v₁.1.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 (by norm_num) s)).trans hv₁_norm
    have h2 : |singMidpointExt v₂.1 s| ≤ 1 / 2 := by
      simpa [singMidpointExt, Real.norm_eq_abs] using
        (v₂.1.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 (by norm_num) s)).trans hv₂_norm
    have hsum : |singMidpointExt v₂.1 s + singMidpointExt v₁.1 s| ≤ 1 :=
      (abs_add_le _ _).trans (by linarith)
    have hw := singMidpointKernel_deriv_nonneg s
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    calc |singMidpointExt v₂.1 s - singMidpointExt v₁.1 s| *
          |singMidpointExt v₂.1 s + singMidpointExt v₁.1 s| *
            (deriv (singMidpointKernel s) 0)⁻¹
        ≤ (dist v₁.1 v₂.1 * 1) * (deriv (singMidpointKernel s) 0)⁻¹ := by gcongr
      _ = dist v₁.1 v₂.1 * (deriv (singMidpointKernel s) 0)⁻¹ := by rw [mul_one]
  calc |∫ s in (0 : ℝ)..t.1,
        ((singMidpointExt v₂.1 s - singMidpointExt v₁.1 s) *
          (singMidpointExt v₂.1 s + singMidpointExt v₁.1 s)) *
            (deriv (singMidpointKernel s) 0)⁻¹|
      ≤ ∫ s in (0 : ℝ)..t.1,
          |((singMidpointExt v₂.1 s - singMidpointExt v₁.1 s) *
            (singMidpointExt v₂.1 s + singMidpointExt v₁.1 s)) *
              (deriv (singMidpointKernel s) 0)⁻¹| :=
        intervalIntegral.abs_integral_le_integral_abs t.2.1
    _ ≤ ∫ s in (0 : ℝ)..t.1, dist v₁.1 v₂.1 * (deriv (singMidpointKernel s) 0)⁻¹ :=
        intervalIntegral.integral_mono_on t.2.1 hint_diff.abs
          ((hp_int.mono_set hsub).const_mul _) hbound
    _ = dist v₁.1 v₂.1 * ∫ s in (0 : ℝ)..t.1, (deriv (singMidpointKernel s) 0)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ dist v₁.1 v₂.1 * ∫ s in (0 : ℝ)..1, (deriv (singMidpointKernel s) 0)⁻¹ := by
        gcongr
        exact intervalIntegral.integral_mono_interval (le_refl 0) t.2.1 t.2.2
          (Eventually.of_forall singMidpointKernel_deriv_nonneg) hp_int
    _ ≤ dist v₁.1 v₂.1 * (4 / 100) := by
        gcongr; exact integral_inv_deriv_singMidpoint_zero_one_le
    _ = ((1 / 25 : ℝ≥0) : ℝ) * dist v₁.1 v₂.1 := by norm_num; ring

private lemma hasPDerivAt_singMidpointKernel_half {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ 1 / 2)
    (hu_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u t = pIntegral singMidpointKernel (fun s ↦ 1 - u s ^ 2) 0 t) :
    HasPDerivAt singMidpointKernel u 0 (1 / 2) := by
  rw [hasPDerivAt_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hlim_sqrt : Tendsto (fun h : ℝ ↦ (2 / 100 : ℝ) * Real.sqrt |h|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcat : ContinuousAt (fun h : ℝ ↦ (2 / 100 : ℝ) * Real.sqrt |h|) 0 := by fun_prop
    simpa using hcat.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_sqrt
  have hball : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) (1 / 2) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
  have hh_abs : |h| < 1 / 2 := by simpa [Real.dist_eq] using hh
  have hh_sq : |h| ^ 2 < 1 / 4 := by nlinarith [abs_nonneg h]
  have hh_cube : |h ^ 3| < 1 / 2 := by rw [abs_pow]; nlinarith [abs_nonneg h]
  have hpt_mem : 1 / 2 + h ^ 3 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [abs_lt] at hh_cube; exact ⟨by linarith, by linarith⟩
  have hmid_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdiff_int : u (1 / 2 + h ^ 3) - u (1 / 2) =
      ∫ s in (1 / 2 : ℝ)..(1 / 2 + h ^ 3),
        (1 - u s ^ 2) / deriv (singMidpointKernel s) 0 := by
    rw [hu_int _ hpt_mem, hu_int _ hmid_mem, pIntegral_def, pIntegral_def]
    have h1' : IntervalIntegrable
        (fun s ↦ (1 - u s ^ 2) / deriv (singMidpointKernel s) 0) volume 0 (1 / 2) := by
      simpa [div_eq_mul_inv] using (intervalIntegrable_inv_deriv_singMidpoint 0
        (1 / 2)).continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have h2' : IntervalIntegrable
        (fun s ↦ (1 - u s ^ 2) / deriv (singMidpointKernel s) 0) volume
        (1 / 2) (1 / 2 + h ^ 3) := by
      simpa [div_eq_mul_inv] using (intervalIntegrable_inv_deriv_singMidpoint (1 / 2)
        (1 / 2 + h ^ 3)).continuousOn_mul (Continuous.continuousOn (by fun_prop))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1' h2', add_sub_cancel_left]
  have hp_val : singMidpointKernel (1 / 2) h = 1 / 2 + h ^ 3 := by
    rw [singMidpointKernel_apply, sub_self, abs_zero, Real.zero_rpow (by norm_num)]
    ring
  have hsqrt_cube : Real.sqrt (|h| ^ 3) = |h| * Real.sqrt |h| := by
    rw [show |h| ^ 3 = |h| ^ 2 * |h| by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (abs_nonneg _)]
  have hpow_sqrt : (|h| ^ 3) ^ (1 / 2 : ℝ) = Real.sqrt (|h| ^ 3) := by rw [Real.sqrt_eq_rpow]
  have hbound_int : |u (1 / 2 + h ^ 3) - u (1 / 2)| ≤ (2 / 100 : ℝ) * |h| * Real.sqrt |h| := by
    rw [hdiff_int]
    rcases le_or_gt 0 h with hh_nonneg | hh_neg
    · have hle : (1 / 2 : ℝ) ≤ 1 / 2 + h ^ 3 := by linarith [pow_nonneg hh_nonneg 3]
      calc |∫ s in (1 / 2 : ℝ)..(1 / 2 + h ^ 3),
            (1 - u s ^ 2) / deriv (singMidpointKernel s) 0|
          ≤ ∫ s in (1 / 2 : ℝ)..(1 / 2 + h ^ 3), (deriv (singMidpointKernel s) 0)⁻¹ :=
            abs_integral_one_sub_sq_div_le hu_cont hu_bound hmid_mem hpt_mem hle
        _ = (100 : ℝ)⁻¹ * (2 * ((1 / 2 + h ^ 3) - 1 / 2) ^ (1 / 2 : ℝ)) := by
            simp_rw [inv_deriv_singMidpointKernel_zero, intervalIntegral.integral_const_mul,
              integral_abs_sub_half_right hle]
        _ = (2 / 100 : ℝ) * |h| * Real.sqrt |h| := by
            rw [add_sub_cancel_left, show h ^ 3 = |h| ^ 3 by rw [abs_of_nonneg hh_nonneg],
              hpow_sqrt, hsqrt_cube]
            ring
    · have hh_sq_pos : 0 < h ^ 2 := sq_pos_of_neg hh_neg
      have hh_cube_neg : h ^ 3 < 0 := by
        rw [show h ^ 3 = h * h ^ 2 by ring]
        exact mul_neg_of_neg_of_pos hh_neg hh_sq_pos
      have hle : 1 / 2 + h ^ 3 ≤ (1 / 2 : ℝ) := by linarith
      rw [intervalIntegral.integral_symm (1 / 2 + h ^ 3) (1 / 2), abs_neg]
      calc |∫ s in (1 / 2 + h ^ 3)..(1 / 2 : ℝ),
            (1 - u s ^ 2) / deriv (singMidpointKernel s) 0|
          ≤ ∫ s in (1 / 2 + h ^ 3)..(1 / 2 : ℝ), (deriv (singMidpointKernel s) 0)⁻¹ :=
            abs_integral_one_sub_sq_div_le hu_cont hu_bound hpt_mem hmid_mem hle
        _ = (100 : ℝ)⁻¹ * (2 * (1 / 2 - (1 / 2 + h ^ 3)) ^ (1 / 2 : ℝ)) := by
            simp_rw [inv_deriv_singMidpointKernel_zero, intervalIntegral.integral_const_mul,
              integral_abs_sub_half_left hle]
        _ = (2 / 100 : ℝ) * |h| * Real.sqrt |h| := by
            rw [show 1 / 2 - (1 / 2 + h ^ 3) = |h| ^ 3 by rw [abs_of_neg hh_neg]; ring,
              hpow_sqrt, hsqrt_cube]
            ring
  rw [Real.norm_eq_abs, hp_val, abs_div]
  calc |u (1 / 2 + h ^ 3) - u (1 / 2)| / |h|
      ≤ ((2 / 100 : ℝ) * |h| * Real.sqrt |h|) / |h| := by gcongr
    _ = (2 / 100 : ℝ) * Real.sqrt |h| := by
        have hne_abs : |h| ≠ 0 := abs_ne_zero.mpr hne
        field_simp [hne_abs]

private lemma deriv_singMidpointKernel_zero_ne_zero {s : ℝ} (hs : s ≠ 1 / 2) :
    deriv (singMidpointKernel s) 0 ≠ 0 := by
  rw [deriv_singMidpointKernel_zero]
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hs)) _).ne'

private lemma pIntegral_eq_of_singMidpoint_sol {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1)) (hv0 : v 0 = 0)
    (hv_ode : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasPDerivAt singMidpointKernel v (1 - v s ^ 2) s)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    v t = pIntegral singMidpointKernel (fun s ↦ 1 - v s ^ 2) 0 t := by
  let g : ℝ → ℝ := fun s ↦ 1 - v s ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := continuousOn_const.sub (hv_cont.pow 2)
  have hp_int := intervalIntegrable_inv_deriv_singMidpoint 0 1
  have hg_int : IntervalIntegrable (fun s ↦ g s / deriv (singMidpointKernel s) 0) volume 0 1 := by
    simpa [div_eq_mul_inv] using hp_int.continuousOn_mul (by rwa [Set.uIcc_of_le zero_le_one])
  have hp_on : HasHypHOn singMidpointKernel Set.univ := by
    rw [hasHypHOn_iff]; exact fun s _ ↦ hasHypHAt_singMidpointKernel s
  have h_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) t,
      v t = v ε + pIntegral singMidpointKernel g 0 t - pIntegral singMidpointKernel g 0 ε := by
    intro ε hε
    have hsub_half : Set.Icc ε t ⊆ Set.Ioo (0 : ℝ) (1 / 2) := fun s hs ↦
      ⟨hε.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    have hsub_01 : Set.Icc ε t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨(hsub_half hs).1.le, (hsub_half hs).2.le.trans (by norm_num)⟩
    have hDp_eq : Set.EqOn (pDeriv singMidpointKernel v) g (Set.Icc ε t) := fun s hs ↦
      hasPDerivAt_pDeriv_eq
        (hv_ode s ⟨(hsub_half hs).1, (hsub_half hs).2.trans (by norm_num)⟩)
    have hftc := pIntegral_pDeriv_eq_sub hε.2.le (hp_on.mono (Set.subset_univ _))
      (fun s hs ↦ deriv_singMidpointKernel_zero_ne_zero
        (hsub_half (Set.Ioo_subset_Icc_self hs)).2.ne)
      (hv_cont.mono hsub_01)
      (fun s hs ↦ hasPDerivAt_pDifferentiableAt
        (hv_ode s ⟨(hsub_half (Set.Ioo_subset_Icc_self hs)).1,
          (hsub_half (Set.Ioo_subset_Icc_self hs)).2.trans (by norm_num)⟩))
      ((hg_cont.mono hsub_01).congr hDp_eq)
      (hp_int.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le zero_le_one]; exact hsub_01))
    rw [pIntegral_congr (by rw [Set.uIcc_of_le hε.2.le]; exact hDp_eq)] at hftc
    have hadd := pIntegral_add_adjacent_intervals
      (hg_int.mono_set (by
        rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (hε.2.le.trans (ht.2.le.trans (by norm_num)))))
      (hg_int.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le zero_le_one]; exact hsub_01))
    linarith
  have hmem : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 0 := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [le_principal_iff]
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT_zero zero_lt_one) Set.Ioo_subset_Icc_self
  have hv_tend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (hv_cont 0 ⟨le_refl 0, zero_le_one⟩).mono_left hmem
    rwa [hv0] at h0
  have hI_tend : Tendsto (fun ε ↦ pIntegral singMidpointKernel g 0 ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [pIntegral_self] using
      ((continuousOn_pIntegral zero_le_one hg_cont hp_int) 0 ⟨le_refl 0,
        zero_le_one⟩).mono_left hmem
  have hlim_rhs : Tendsto (fun ε ↦ v ε + pIntegral singMidpointKernel g 0 t -
      pIntegral singMidpointKernel g 0 ε) (𝓝[>] (0 : ℝ)) (𝓝 (pIntegral singMidpointKernel g 0 t))
        := by
    simpa using (hv_tend.add tendsto_const_nhds).sub hI_tend
  have hlim_const : Tendsto (fun ε ↦ v ε + pIntegral singMidpointKernel g 0 t -
      pIntegral singMidpointKernel g 0 ε) (𝓝[>] (0 : ℝ)) (𝓝 (v t)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT_zero ht.1] with ε hε; exact h_eps ε hε
  exact tendsto_nhds_unique hlim_const hlim_rhs

/-- For `p(t, h) = t + 100 |t - 1/2|^{1/2} h + h^3`, `T = 1`, `q = 1`, `b = 1`, and `u₀ = 0`, `p`
satisfies Hypothesis `(H)` everywhere, `(p_h(·, 0))⁻¹` is integrable on `[0, 1]` with `L¹` norm
below `1 / 2`, and the integral operator has a continuous fixed point `u` on `[0, 1]` solving
`D_p u(t) + u(t)^2 = 1` on `(0, 1) \ {1 / 2}` yet satisfying `D_p u(1 / 2) = 0` and
`D_p u(1 / 2) + u(1 / 2)^2 < 1`; moreover, no continuous function `v` on `[0, 1]` satisfies
`v(0) = 0` and `D_p v(t) + v(t)^2 = 1` at every point `t ∈ (0, 1)`. -/
theorem riccati_interior_zero_ph_counterexample :
    HasHypHOn (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3) Set.univ ∧
      IntervalIntegrable
        (fun s : ℝ ↦ (deriv (fun h : ℝ ↦ s + 100 * |s - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3) 0)⁻¹)
        volume 0 1 ∧
      (∫ s in (0 : ℝ)..(1 : ℝ),
        |1 / deriv (fun h : ℝ ↦ s + 100 * |s - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3) 0|) <
        min ((1 : ℝ) / (1 + (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) ∧
      (∃ u : ℝ → ℝ,
        ContinuousOn u (Set.Icc (0 : ℝ) 1) ∧
        u 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ 1 / 2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          u t = pIntegral (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
            (fun s ↦ 1 - u s ^ 2) 0 t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {1 / 2},
          HasPDerivAt (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
            u (1 - u t ^ 2) t) ∧
        HasPDerivAt (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
          u 0 (1 / 2) ∧
        pDeriv (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
          u (1 / 2) + u (1 / 2) ^ 2 < 1 ∧
        ¬ HasPDerivAt (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
          u (1 - u (1 / 2) ^ 2) (1 / 2)) ∧
      ¬ ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc (0 : ℝ) 1) ∧ v 0 = 0 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasPDerivAt (fun t h : ℝ ↦ t + 100 * |t - 1 / 2| ^ (1 / 2 : ℝ) * h + h ^ 3)
            v (1 - v t ^ 2) t := by
  have hp_on : HasHypHOn singMidpointKernel Set.univ := by
    rw [hasHypHOn_iff]
    exact fun t _ ↦ hasHypHAt_singMidpointKernel t
  have hp_int : IntervalIntegrable (fun s : ℝ ↦ (deriv (singMidpointKernel s) 0)⁻¹) volume 0 1 :=
    intervalIntegrable_inv_deriv_singMidpoint 0 1
  have hnorm_lt : (∫ s in (0 : ℝ)..(1 : ℝ), |1 / deriv (singMidpointKernel s) 0|) <
      min ((1 : ℝ) / (1 + (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) := by
    have habs_eq : (fun s : ℝ ↦ |1 / deriv (singMidpointKernel s) 0|) =
        fun s : ℝ ↦ (deriv (singMidpointKernel s) 0)⁻¹ := by
      ext s
      rw [one_div, abs_of_nonneg (singMidpointKernel_deriv_nonneg s)]
    rw [habs_eq]
    have hle := integral_inv_deriv_singMidpoint_zero_one_le
    have hmin : min ((1 : ℝ) / (1 + (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) = 1 / 2 := by norm_num
    linarith
  let B : Set C(Set.Icc (0 : ℝ) 1, ℝ) := Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) (1 / 2)
  have hB_ne : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  have hB_comp : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let u_sub : B := singMidpointTop_contractingWith.fixedPoint
    (singMidpointTop_mapsTo.restrict singMidpointTop B B)
  have hu_fix : singMidpointTop_mapsTo.restrict singMidpointTop B B u_sub = u_sub :=
    singMidpointTop_contractingWith.fixedPoint_isFixedPt
  let u : ℝ → ℝ := singMidpointExt u_sub.1
  have hu_cont_global : Continuous u := continuous_singMidpointExt u_sub.1
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := hu_cont_global.continuousOn
  have hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ 1 / 2 := fun t _ ↦ by
    have hv : ‖u_sub.1‖ ≤ 1 / 2 := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp u_sub.2
    simpa [u, singMidpointExt, Real.norm_eq_abs] using
      (u_sub.1.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 (by norm_num) t)).trans hv
  have hu_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u t = pIntegral singMidpointKernel (fun s ↦ 1 - u s ^ 2) 0 t := by
    intro t ht
    have ht_proj : Set.projIcc (0 : ℝ) 1 (by norm_num) t = ⟨t, ht⟩ :=
      Set.projIcc_of_mem (by norm_num) ht
    have hfix_val := congrArg (fun (z : B) ↦ z.1 ⟨t, ht⟩) hu_fix
    have hfix_eq : pIntegral singMidpointKernel (fun s ↦ 1 - singMidpointExt u_sub.1 s ^ 2) 0 t =
        u_sub.1 ⟨t, ht⟩ := hfix_val
    calc u t = u_sub.1 ⟨t, ht⟩ := by simp [u, singMidpointExt, ht_proj]
      _ = pIntegral singMidpointKernel (fun s ↦ 1 - u s ^ 2) 0 t := hfix_eq.symm
  have hu0 : u 0 = 0 := by
    rw [hu_int 0 ⟨le_refl 0, zero_le_one⟩, pIntegral_self]
  have hu_sol_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {1 / 2},
      HasPDerivAt singMidpointKernel u (1 - u t ^ 2) t := by
    intro t ht
    have hp_nz := deriv_singMidpointKernel_zero_ne_zero ht.2
    have hp_cont : ContinuousAt (fun x : ℝ ↦ deriv (singMidpointKernel x) 0) t := by
      have heq : (fun x : ℝ ↦ deriv (singMidpointKernel x) 0) =
          fun x ↦ 100 * |x - 1 / 2| ^ (1 / 2 : ℝ) := funext deriv_singMidpointKernel_zero
      rw [heq]
      exact ContinuousAt.mul continuousAt_const
        (ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num)))
    have hpd_int := (hasHypHAt_singMidpointKernel t).hasPDerivAt_pIntegral ht.1 hp_nz hp_cont
      (((continuous_const (y := (1 : ℝ))).fun_sub (hu_cont_global.fun_pow 2)).continuousOn)
      hp_int
    have hev_eq : u =ᶠ[𝓝 t] pIntegral singMidpointKernel (fun s ↦ 1 - u s ^ 2) 0 := by
      filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with s hs
      exact hu_int s (Ioo_subset_Icc_self hs)
    exact hasPDerivAt_congr_of_eventuallyEq_nhds hpd_int
      (hasHypHAt_singMidpointKernel t).tendsto hev_eq.symm
  have hu_mid : HasPDerivAt singMidpointKernel u 0 (1 / 2) :=
    hasPDerivAt_singMidpointKernel_half hu_cont_global hu_bound hu_int
  have hmid_lt : pDeriv singMidpointKernel u (1 / 2) + u (1 / 2) ^ 2 < 1 := by
    rw [hasPDerivAt_pDeriv_eq hu_mid, zero_add, ← sq_abs]
    have h12 := hu_bound (1 / 2) ⟨by norm_num, by norm_num⟩
    nlinarith [abs_nonneg (u (1 / 2))]
  have hmid_not : ¬ HasPDerivAt singMidpointKernel u (1 - u (1 / 2) ^ 2) (1 / 2) := by
    intro hbad
    have heq := hasPDerivAt_unique hu_mid hbad
    rw [← hasPDerivAt_pDeriv_eq hu_mid] at heq
    linarith
  refine ⟨hp_on, hp_int, hnorm_lt, ⟨u, hu_cont, hu0, hu_bound, hu_int, hu_sol_Ioo, hu_mid,
    hmid_lt, hmid_not⟩, ?_⟩
  rintro ⟨v, hv_cont, hv0, hv_ode⟩
  have hv_Icc_half : ContinuousOn v (Set.Icc (0 : ℝ) (1 / 2)) :=
    hv_cont.mono (Set.Icc_subset_Icc_right (by norm_num))
  have hu_Icc_half : ContinuousOn u (Set.Icc (0 : ℝ) (1 / 2)) :=
    hu_cont.mono (Set.Icc_subset_Icc_right (by norm_num))
  let M : ℝ := max (1 / 2) (sSup ((fun t ↦ |v t|) '' Set.Icc (0 : ℝ) (1 / 2)))
  have hv_bdd_half : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), |v s| ≤ M := fun s hs ↦
    (le_csSup (isCompact_Icc.bddAbove_image hv_Icc_half.abs) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  let y : ℝ → ℝ := fun t ↦ |v t - u t|
  let w : ℝ → ℝ := fun s ↦ 2 * M * (deriv (singMidpointKernel s) 0)⁻¹
  have hy_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] y := ae_of_all _ fun _ ↦ abs_nonneg _
  have hy_bdd : ∃ M', ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)), y t ≤ M' := by
    refine ⟨2 * M, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_Icc := Set.Ioo_subset_Icc_self ht
    have hvt : |v t| ≤ M := hv_bdd_half t ht_Icc
    have hut : |u t| ≤ M := (hu_bound t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩).trans
      (le_max_left _ _)
    exact (abs_sub (v t) (u t)).trans (by linarith)
  have hp_int_half : IntervalIntegrable (fun s : ℝ ↦ (deriv (singMidpointKernel s) 0)⁻¹)
      volume 0 (1 / 2) :=
    hp_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have hw : IntegrableOn w (Ioo (0 : ℝ) (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      (hp_int_half.const_mul (2 * M))
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      y t ≤ ∫ s in Ioo 0 t, w s * y s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    have hv_t := pIntegral_eq_of_singMidpoint_sol hv_cont hv0 hv_ode ht
    have hu_t := hu_int t ht_Icc
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right ht_Icc.2
    have hp_int_t := hp_int.mono_set hsub
    have h_v_int : IntervalIntegrable (fun s ↦ (1 - v s ^ 2) / deriv (singMidpointKernel s) 0)
        volume 0 t := by
      simpa [div_eq_mul_inv] using hp_int_t.continuousOn_mul
        (by rw [Set.uIcc_of_le ht.1.le]
            exact (continuousOn_const.sub (hv_cont.pow 2)).mono (Set.Icc_subset_Icc_right ht_Icc.2))
    have h_u_int : IntervalIntegrable (fun s ↦ (1 - u s ^ 2) / deriv (singMidpointKernel s) 0)
        volume 0 t := by
      simpa [div_eq_mul_inv] using hp_int_t.continuousOn_mul
        (by rw [Set.uIcc_of_le ht.1.le]
            exact (continuousOn_const.sub (hu_cont.pow 2)).mono (Set.Icc_subset_Icc_right ht_Icc.2))
    have hdiff_eq : v t - u t = pIntegral singMidpointKernel (fun s ↦ u s ^ 2 - v s ^ 2) 0 t := by
      rw [hv_t, hu_t, ← pIntegral_sub h_v_int h_u_int]
      exact pIntegral_congr fun s _ ↦ by ring
    have hint_lhs : IntervalIntegrable
        (fun s ↦ |(u s ^ 2 - v s ^ 2) / deriv (singMidpointKernel s) 0|) volume 0 t := by
      simpa [div_eq_mul_inv] using (hp_int_t.continuousOn_mul
        (by rw [Set.uIcc_of_le ht.1.le]
            exact ((hu_cont.pow 2).sub (hv_cont.pow 2)).mono
              (Set.Icc_subset_Icc_right ht_Icc.2))).abs
    have hint_rhs : IntervalIntegrable (fun s ↦ w s * y s) volume 0 t := by
      have hy_cont : ContinuousOn y (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1.le]
        exact (hv_cont.sub hu_cont).abs.mono (Set.Icc_subset_Icc_right ht_Icc.2)
      exact ((hp_int_t.const_mul (2 * M)).continuousOn_mul hy_cont).congr fun s _ ↦ by
        dsimp only [w, y]; ring
    have hmono : (∫ s in (0 : ℝ)..t, |(u s ^ 2 - v s ^ 2) / deriv (singMidpointKernel s) 0|) ≤
        ∫ s in (0 : ℝ)..t, w s * y s := by
      refine intervalIntegral.integral_mono_on ht.1.le hint_lhs hint_rhs fun s hs ↦ ?_
      have hs_half : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans ht.2.le⟩
      have hsu : |u s| ≤ M :=
        (hu_bound s ⟨hs.1, hs_half.2.trans (by norm_num)⟩).trans (le_max_left _ _)
      have hsv : |v s| ≤ M := hv_bdd_half s hs_half
      have hsq : u s ^ 2 - v s ^ 2 = (u s - v s) * (u s + v s) := by ring
      have hw_nn := singMidpointKernel_deriv_nonneg s
      rw [div_eq_mul_inv, hsq, abs_mul, abs_mul, abs_of_nonneg hw_nn]
      calc |u s - v s| * |u s + v s| * (deriv (singMidpointKernel s) 0)⁻¹
          ≤ y s * (2 * M) * (deriv (singMidpointKernel s) 0)⁻¹ := by
            gcongr
            · rw [abs_sub_comm]
            · exact (abs_add_le (u s) (v s)).trans (by linarith)
        _ = w s * y s := by dsimp [w]; ring
    dsimp only [y]
    rw [hdiff_eq, pIntegral_def]
    calc |∫ s in (0 : ℝ)..t, (u s ^ 2 - v s ^ 2) / deriv (singMidpointKernel s) 0|
        ≤ ∫ s in (0 : ℝ)..t, |(u s ^ 2 - v s ^ 2) / deriv (singMidpointKernel s) 0| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1.le
      _ ≤ ∫ s in (0 : ℝ)..t, w s * y s := hmono
      _ = ∫ s in Ioo 0 t, w s * y s := by
          rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hae_zero := MeasureTheory.ae_eq_zero_of_ae_le_setIntegral hy_nn hy_bdd hw hineq
  have hae_eq : v =ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 2))] u := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hae_zero] with t ht
    exact sub_eq_zero.mp (abs_eq_zero.mp ht)
  have heq_half : Set.EqOn v u (Set.Icc (0 : ℝ) (1 / 2)) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hae_eq hv_Icc_half hu_Icc_half
  have hv_left : Tendsto (fun h : ℝ ↦ (v (singMidpointKernel (1 / 2) h) - v (1 / 2)) / h)
      (𝓝[<] (0 : ℝ)) (𝓝 (1 - v (1 / 2) ^ 2)) :=
    hasPDerivAt_hasPDerivLeftAt (hv_ode (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hu_left : Tendsto (fun h : ℝ ↦ (u (singMidpointKernel (1 / 2) h) - u (1 / 2)) / h)
      (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    hasPDerivAt_hasPDerivLeftAt hu_mid
  have hv_eq_u_left : Tendsto (fun h : ℝ ↦ (v (singMidpointKernel (1 / 2) h) - v (1 / 2)) / h)
      (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine hu_left.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with h hh
    have hp_val : singMidpointKernel (1 / 2) h = 1 / 2 + h ^ 3 := by
      rw [singMidpointKernel_apply, sub_self, abs_zero, Real.zero_rpow (by norm_num)]; ring
    have hh_sq : 0 < h ^ 2 := sq_pos_of_neg hh.2
    have hh_sq_lt : h ^ 2 < 1 / 4 := by nlinarith [hh.1, hh.2]
    have hh_cube_neg : h ^ 3 < 0 := by
      rw [show h ^ 3 = h * h ^ 2 by ring]; exact mul_neg_of_neg_of_pos hh.2 hh_sq
    have hh_cube_gt : -1 / 8 < h ^ 3 := by
      rw [show h ^ 3 = h * h ^ 2 by ring]; nlinarith [hh.1, hh.2, hh_sq, hh_sq_lt]
    have hp_mem : singMidpointKernel (1 / 2) h ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      rw [hp_val]; exact ⟨by linarith, by linarith⟩
    rw [heq_half hp_mem, heq_half ⟨by norm_num, by norm_num⟩]
  have hzero_eq : (0 : ℝ) = 1 - v (1 / 2) ^ 2 := tendsto_nhds_unique hv_eq_u_left hv_left
  rw [heq_half ⟨by norm_num, by norm_num⟩] at hzero_eq
  rw [hasPDerivAt_pDeriv_eq hu_mid] at hmid_lt
  linarith

end Papers.arxiv_2204_12450
