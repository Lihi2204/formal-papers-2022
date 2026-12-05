module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.OLPFormulation
public import Papers.arxiv_2209_08657.OLPMatrixChernoff
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Local Quadratic Sandwich, Dual Uniqueness, and Compact-Cell Oscillation

Formalization of KKT complementarity and uniqueness from a local quadratic sandwich (Lemma A.2),
conditional survival-growth quadratic sandwiches, Proposition Q2 (local strong convexity,
smoothness, and global dual uniqueness for the regenerative OLP objective), Lemma A.7, and the
compact-cell oscillation functional `cellOsc` with measurability and conditional/cycle expectation
bounds (Lemma A.8(1) on active cells `K ⊆ omegaP d_under rbar`) for Owen Shen, *Online
Regenerative Learning* (`arXiv:2209.08657v1`).

## Main declarations
- Local strong convexity & uniqueness: `unique_minimizer_of_quadratic_sandwich`,
  `unique_minimizer_of_quadratic_sandwich_of_convexOn`, `secondOrderKernel_measure_lower`,
  `secondOrderKernel_measure_upper`, `secondOrderKernel_measure_sandwich`,
  `secondOrderKernel_condDistrib_ae_sandwich`, `secondOrderKernel_cond_sandwich`,
  `condDistrib_cond_ae_eq_of_indepFun`, `prop_Q2_quadratic_sandwich`, `prop_Q2_unique_opt`,
  `lemma_A7_cond_secondOrder_lower`.
- Compact-cell oscillation on `omegaP`: `cellOsc`, `cellOsc_def`, `cellOsc_nonneg`, `cellOsc_le`,
  `secondOrderIntegral_ge_rep_sub_cellOsc`, `cellOsc_eq_max_extr`, `measurable_cellOsc`,
  `cellOsc_measure_upper`, `cellOsc_cycle_upper`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v1`):
- Sec. 3.2 Prop. `\ref{Q2}` (L517–522, L1268–1298), Lems. `\ref{A 2}` & `\ref{A 7}` (L1721–1727,
  L1775–1780): `unique_minimizer_of_quadratic_sandwich`, `secondOrderKernel_cond_sandwich`,
  `prop_Q2_quadratic_sandwich`, `prop_Q2_unique_opt`, `lemma_A7_cond_secondOrder_lower`.
- Appendix Lem. `\ref{A 8}` (1)–(2) (L1782–1792): `cellOsc`, `cellOsc_le`,
  `secondOrderIntegral_ge_rep_sub_cellOsc`, `cellOsc_eq_max_extr`, `measurable_cellOsc`,
  `cellOsc_measure_upper`, `cellOsc_cycle_upper`.

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {m n : ℕ}

private lemma inner_eq_sum_lc (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma inv_tau_mul_tau_cancel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : Ω → ℕ} (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ) (c : ℝ) :
    (1 / ∫ ω, (τ ω : ℝ) ∂μ) * (c * ∫ ω, (τ ω : ℝ) ∂μ) = c := by
  field_simp [hτ_pos.ne']

/-! ### 1. Local Quadratic Sandwich, Uniqueness, and Conditional Lower Bounds -/

section LocalStrongConvexity

/-- **Lemma A.2 (KKT conditions and uniqueness on `Ω_p` from local quadratic sandwich)**: if
`pStar` minimizes `f` over `{p | ∀ i, 0 ≤ p i}` with `∑ i, pStar i < rbar / d_under`, and `f`
satisfies `(c_lo / 2) * ‖p - pStar‖ ^ 2 ≤ f p - f pStar - ⟪g, p - pStar⟫_ℝ ≤
(c_hi / 2) * ‖p - pStar‖ ^ 2` for all `p ∈ omegaP d_under rbar` (`0 < c_lo`, `0 < c_hi`), then
`∀ i, 0 ≤ g i`, `∀ i, pStar i * g i = 0`, and `pStar` is the unique minimizer on `omegaP`. -/
theorem unique_minimizer_of_quadratic_sandwich {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {g pStar : EuclideanSpace ℝ (Fin m)} {d_under rbar c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hc_hi : 0 < c_hi) (hpStar_nn : ∀ i, 0 ≤ pStar i)
    (hpStar_lt : ∑ i : Fin m, pStar i < rbar / d_under)
    (hpStar_min : ∀ p, (∀ i, 0 ≤ p i) → f pStar ≤ f p)
    (hsand : ∀ p ∈ omegaP d_under rbar,
      (c_lo / 2) * ‖p - pStar‖ ^ 2 ≤ f p - f pStar - ⟪g, p - pStar⟫_ℝ ∧
      f p - f pStar - ⟪g, p - pStar⟫_ℝ ≤ (c_hi / 2) * ‖p - pStar‖ ^ 2) :
    (∀ i, 0 ≤ g i) ∧ (∀ i, pStar i * g i = 0) ∧
      ∀ p ∈ omegaP d_under rbar, f p ≤ f pStar → p = pStar := by
  have hp_mem (i : Fin m) (s : ℝ) (hi : 0 ≤ pStar i + s)
      (hs : s ≤ rbar / d_under - ∑ j, pStar j) :
      pStar + s • EuclideanSpace.single i 1 ∈ omegaP d_under rbar :=
    mem_omegaP_iff.mpr ⟨fun j ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs with h
      · rw [mul_one, h]; exact hi
      · rw [mul_zero, add_zero]; exact hpStar_nn j,
     by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
       sum_add_distrib, ← mul_sum, sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]; linarith⟩
  have hstep (i : Fin m) (s : ℝ)
      (hm : pStar + s • EuclideanSpace.single i 1 ∈ omegaP d_under rbar) :
      0 ≤ s * g i + (c_hi / 2) * s ^ 2 := by
    let p := pStar + s • EuclideanSpace.single i 1
    have hdiff : p - pStar = s • EuclideanSpace.single i (1 : ℝ) := add_sub_cancel_left pStar _
    have hnorm : ‖p - pStar‖ = |s| := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    have hinner : ⟪g, p - pStar⟫_ℝ = s * g i := by
      rw [hdiff, inner_smul_right, inner_eq_sum_lc]; simp [PiLp.single_apply, mul_comm]
    have hup := (hsand p hm).2; rw [hnorm, sq_abs, hinner] at hup
    linarith [hpStar_min p (mem_omegaP_iff.mp hm).1]
  have hg_nn (i : Fin m) : 0 ≤ g i := by
    by_contra! hg_lt
    let s := min ((rbar / d_under - ∑ j, pStar j) / 2) ((-g i) / c_hi)
    have hs_pos : 0 < s :=
      lt_min (half_pos (sub_pos.mpr hpStar_lt)) (div_pos (neg_pos.mpr hg_lt) hc_hi)
    have hsc : c_hi * s ≤ -g i := by rw [mul_comm]; exact (le_div_iff₀ hc_hi).mp (min_le_right _ _)
    linarith [hstep i s (hp_mem i s (add_nonneg (hpStar_nn i) hs_pos.le)
      ((min_le_left _ _).trans (half_le_self (sub_pos.mpr hpStar_lt).le))),
      mul_le_mul_of_nonneg_left hsc hs_pos.le, mul_neg_of_pos_of_neg hs_pos hg_lt]
  have hcomp (i : Fin m) : pStar i * g i = 0 := by
    by_contra! hne
    let t := min (pStar i) (g i / c_hi)
    have ht_pos : 0 < t := lt_min (lt_of_le_of_ne (hpStar_nn i) (left_ne_zero_of_mul hne).symm)
      (div_pos (lt_of_le_of_ne (hg_nn i) (right_ne_zero_of_mul hne).symm) hc_hi)
    have htc : c_hi * t ≤ g i := by rw [mul_comm]; exact (le_div_iff₀ hc_hi).mp (min_le_right _ _)
    linarith [hstep i (-t) (hp_mem i (-t) (by linarith [min_le_left (pStar i) (g i / c_hi)])
      (by linarith [hpStar_lt.le])), mul_le_mul_of_nonneg_left htc ht_pos.le,
      mul_pos ht_pos (lt_of_le_of_ne (hg_nn i) (right_ne_zero_of_mul hne).symm)]
  refine ⟨hg_nn, hcomp, fun p hp hle ↦ ?_⟩
  have hinner_nn : 0 ≤ ⟪g, p - pStar⟫_ℝ := by
    rw [inner_eq_sum_lc]; exact sum_nonneg fun i _ ↦ by
      simp only [PiLp.sub_apply, mul_sub]
      linarith [mul_nonneg (hg_nn i) ((mem_omegaP_iff.mp hp).1 i), hcomp i]
  have hsq : ‖p - pStar‖ ^ 2 ≤ 0 := by nlinarith [(hsand p hp).1]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **Global uniqueness on `{p | ∀ i, 0 ≤ p i}` when `f` is convex on `{p | ∀ i, 0 ≤ p i}`**. -/
theorem unique_minimizer_of_quadratic_sandwich_of_convexOn
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {g pStar : EuclideanSpace ℝ (Fin m)}
    {d_under rbar c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hpStar_nn : ∀ i, 0 ≤ pStar i) (hpStar_lt : ∑ i : Fin m, pStar i < rbar / d_under)
    (hpStar_min : ∀ p, (∀ i, 0 ≤ p i) → f pStar ≤ f p)
    (hf_conv : ConvexOn ℝ {p : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ p i} f)
    (hsand : ∀ p ∈ omegaP d_under rbar,
      (c_lo / 2) * ‖p - pStar‖ ^ 2 ≤ f p - f pStar - ⟪g, p - pStar⟫_ℝ ∧
      f p - f pStar - ⟪g, p - pStar⟫_ℝ ≤ (c_hi / 2) * ‖p - pStar‖ ^ 2)
    {p : EuclideanSpace ℝ (Fin m)} (hp_nn : ∀ i, 0 ≤ p i) (hp_le : f p ≤ f pStar) : p = pStar := by
  have huniq := (unique_minimizer_of_quadratic_sandwich hc_lo hc_hi hpStar_nn hpStar_lt hpStar_min
    hsand).2.2
  let S := ∑ i, p i; let t := min 1 ((rbar / d_under - ∑ i, pStar i) / (S + 1))
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ hp_nn i
  have ht_pos : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hpStar_lt) (by linarith))
  have htS : t * S ≤ rbar / d_under - ∑ i, pStar i := by
    have : t * (S + 1) ≤ rbar / d_under - ∑ i, pStar i :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  let q := (1 - t) • pStar + t • p
  have hq_mem : q ∈ omegaP d_under rbar := mem_omegaP_iff.mpr ⟨fun i ↦ add_nonneg
    (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (hpStar_nn i)) (mul_nonneg ht_pos.le (hp_nn i)),
    by simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
       have hpStar_sum_nn : 0 ≤ ∑ i : Fin m, pStar i :=
         Finset.sum_nonneg fun (i : Fin m) _ ↦ hpStar_nn i
       nlinarith⟩
  have hfq : f q ≤ f pStar := by
    have hc := hf_conv.2 hpStar_nn hp_nn (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc; nlinarith
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [show t • (p - pStar) = q - pStar by simp only [q]; module, huniq q hq_mem hfq,
      sub_self])).resolve_left ht_pos.ne')

private lemma integral_secondOrderKernel_eq_abs {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (x p pStar : EuclideanSpace ℝ (Fin m)) :
    ∫ y, secondOrderKernel x p pStar y ∂ν =
      ∫ v in (min ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ)..(max ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ),
        |((ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal)| := by
  let K (v y : ℝ) : ℝ := (if v < y then 1 else 0) - (if ⟪x, pStar⟫_ℝ < y then 1 else 0)
  have : IsFiniteMeasure (volume.restrict (Set.uIoc ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.uIoc ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ)).prod ν) :=
    Integrable.of_bound ((Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const).sub (Measurable.ite (measurableSet_lt measurable_const
      measurable_snd) measurable_const measurable_const)).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Function.uncurry, K]; rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by split_ifs <;> norm_num))
  have hind (c : ℝ) : (fun y : ℝ ↦ if c < y then (1 : ℝ) else 0) =
      (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) := by ext1 y; simp [Set.indicator]
  have hswap : ∫ y, secondOrderKernel x p pStar y ∂ν = ∫ v in ⟪x, p⟫_ℝ..⟪x, pStar⟫_ℝ,
      ((ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal) := by
    simp only [secondOrderKernel_def]; rw [(intervalIntegral_integral_swap hK_int).symm]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hint_ind (c : ℝ) : Integrable (fun y : ℝ ↦ if c < y then (1 : ℝ) else 0) ν := by
      rw [hind c]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hval (c : ℝ) : ∫ y : ℝ, (if c < y then (1 : ℝ) else 0) ∂ν = (ν (Set.Ioi c)).toReal := by
      rw [hind c, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, Measure.real]
    dsimp only [K]; rw [integral_sub (hint_ind v) (hint_ind _), hval v, hval _]
  rw [hswap]
  have hF_anti : Antitone (fun v : ℝ ↦ (ν (Set.Ioi v)).toReal) := fun _ _ hv ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.Ioi_subset_Ioi hv))
  rcases le_total ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ with h | h
  · rw [min_eq_left h, max_eq_right h]; refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le h] at hv; exact (abs_of_nonneg (sub_nonneg.mpr (hF_anti hv.2))).symm
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm,
      ← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le h] at hv
    rw [neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_anti hv.1))]

private lemma intervalIntegral_abs_sub_eq (u uStar : ℝ) :
    ∫ v in (min u uStar)..(max u uStar), |v - uStar| = (u - uStar) ^ 2 / 2 := by
  have hd (v : ℝ) : HasDerivAt (fun x ↦ (x - uStar) ^ 2 / 2) (v - uStar) v :=
    (((hasDerivAt_id v).sub_const uStar).pow 2).div_const 2 |>.congr_deriv
      (by simp only [id_eq]; norm_num)
  have hsub (a b : ℝ) : ∫ v in a..b, (v - uStar) = (b - uStar) ^ 2 / 2 - (a - uStar) ^ 2 / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rcases le_total u uStar with h | h
  · rw [min_eq_left h, max_eq_right h, show ∫ v in u..uStar, |v - uStar| =
      -∫ v in u..uStar, (v - uStar) by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le h] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.2)], hsub u uStar]; ring
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_congr (g := fun v ↦ v - uStar)
      fun v hv ↦ by rw [Set.uIcc_of_le h] at hv; exact abs_of_nonneg (sub_nonneg.mpr hv.1),
      hsub uStar u]; ring

private lemma intervalIntegrable_abs_surv {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b c : ℝ) :
    IntervalIntegrable (fun v ↦ |(ν (Set.Ioi v)).toReal - (ν (Set.Ioi c)).toReal|) volume a b := by
  have hf : IntervalIntegrable (fun v ↦ (ν (Set.Ioi v)).toReal - (ν (Set.Ioi c)).toReal)
      volume a b := Antitone.intervalIntegrable fun _ _ hv ↦ sub_le_sub_right
    (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.Ioi_subset_Ioi hv))) _
  simpa only [Real.norm_eq_abs] using ⟨hf.1.norm, hf.2.norm⟩

/-- Lower bound on `∫ y, secondOrderKernel x p pStar y ∂ν` from conditional survival growth. -/
theorem secondOrderKernel_measure_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (x p pStar : EuclideanSpace ℝ (Fin m)) {lamDens : ℝ}
    (hdens : ∀ v ∈ Set.uIcc ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ,
      lamDens * |v - ⟪x, pStar⟫_ℝ| ≤
        |(ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal|) :
    (lamDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 ≤ ∫ y, secondOrderKernel x p pStar y ∂ν := by
  rw [integral_secondOrderKernel_eq_abs, inner_sub_right]
  have hmono := intervalIntegral.integral_mono_on min_le_max
    (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalIntegrable_abs_surv _ _ _) hdens
  rw [intervalIntegral.integral_const_mul, intervalIntegral_abs_sub_eq] at hmono; linarith

/-- Upper bound on `∫ y, secondOrderKernel x p pStar y ∂ν` from conditional survival growth. -/
theorem secondOrderKernel_measure_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (x p pStar : EuclideanSpace ℝ (Fin m)) {muDens : ℝ}
    (hdens : ∀ v ∈ Set.uIcc ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ,
      |(ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |v - ⟪x, pStar⟫_ℝ|) :
    ∫ y, secondOrderKernel x p pStar y ∂ν ≤ (muDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 := by
  rw [integral_secondOrderKernel_eq_abs, inner_sub_right]
  have hmono := intervalIntegral.integral_mono_on min_le_max (intervalIntegrable_abs_surv _ _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hdens
  rw [intervalIntegral.integral_const_mul, intervalIntegral_abs_sub_eq] at hmono; linarith

/-- Two-sided sandwich on `∫ y, secondOrderKernel x p pStar y ∂ν` from survival bounds. -/
theorem secondOrderKernel_measure_sandwich {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (x p pStar : EuclideanSpace ℝ (Fin m)) {lamDens muDens : ℝ}
    (hdens : ∀ v ∈ Set.uIcc ⟪x, p⟫_ℝ ⟪x, pStar⟫_ℝ,
      lamDens * |v - ⟪x, pStar⟫_ℝ| ≤ |(ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |(ν (Set.Ioi v)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤ muDens * |v - ⟪x, pStar⟫_ℝ|) :
    (lamDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 ≤ ∫ y, secondOrderKernel x p pStar y ∂ν ∧
      ∫ y, secondOrderKernel x p pStar y ∂ν ≤ (muDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 :=
  ⟨secondOrderKernel_measure_lower x p pStar fun v hv ↦ (hdens v hv).1,
    secondOrderKernel_measure_upper x p pStar fun v hv ↦ (hdens v hv).2⟩

/-- Almost-everywhere conditional second-order sandwich for `condDistrib r a μ x` from
assumption-2(b) style bounds on `omegaP d_under rbar`. -/
theorem secondOrderKernel_condDistrib_ae_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ}
    (p pStar : EuclideanSpace ℝ (Fin m)) {d_under rbar lamDens muDens : ℝ}
    (hp : p ∈ omegaP d_under rbar) (hpStar : pStar ∈ omegaP d_under rbar)
    (hdens : ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map a),
      lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
        |((condDistrib r a μ x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |((condDistrib r a μ x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    ∀ᵐ x ∂(μ.map a),
      (lamDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 ≤
        ∫ y, secondOrderKernel x p pStar y ∂(condDistrib r a μ x) ∧
      ∫ y, secondOrderKernel x p pStar y ∂(condDistrib r a μ x) ≤
        (muDens / 2) * ⟪x, p - pStar⟫_ℝ ^ 2 := by
  let γ (t : ℝ) := (1 - t) • pStar + t • p
  have hae : ∀ᵐ x ∂(μ.map a), ∀ q : {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1},
      lamDens * |⟪x, γ q.1⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
        |((condDistrib r a μ x) (Set.Ioi ⟪x, γ q.1⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |((condDistrib r a μ x) (Set.Ioi ⟪x, γ q.1⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, γ q.1⟫_ℝ - ⟪x, pStar⟫_ℝ| :=
    ae_all_iff.mpr fun q ↦ hdens (γ q.1) (convex_omegaP d_under rbar hpStar hp
      (sub_nonneg.mpr (by exact_mod_cast q.2.2)) (by exact_mod_cast q.2.1) (sub_add_cancel _ _))
  filter_upwards [hae] with x hx
  refine secondOrderKernel_measure_sandwich x p pStar fun v hv ↦ ?_
  let F (w : ℝ) := ((condDistrib r a μ x) (Set.Ioi w)).toReal
  have hF_anti : Antitone F := fun _ _ hw ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hw))
  let u := ⟪x, p⟫_ℝ; let uStar := ⟪x, pStar⟫_ℝ; let d := u - uStar
  have hγ_in (t : ℝ) : ⟪x, γ t⟫_ℝ = uStar + t * d := by
    simp only [γ, inner_add_right, inner_smul_right]; ring
  by_cases hd0 : d = 0
  · simp [show v = uStar by
      rwa [show ⟪x, p⟫_ℝ = uStar from sub_eq_zero.mp hd0, Set.uIcc_self] at hv, uStar]
  · let t := (v - uStar) / d
    have hv_eq : uStar + t * d = v := by simp only [t]; rw [div_mul_cancel₀ _ hd0]; ring
    have ht_01 : 0 ≤ t ∧ t ≤ 1 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mp hd0) with hlt | hgt
      · rw [Set.uIcc_of_lt hlt] at hv; rw [show t = (uStar - v) / (uStar - u) by
          dsimp [t, d]; rw [← neg_div_neg_eq]; simp [neg_sub]]
        exact ⟨div_nonneg (sub_nonneg.mpr hv.2) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hv.1])⟩
      · rw [Set.uIcc_comm, Set.uIcc_of_lt hgt] at hv
        exact ⟨div_nonneg (sub_nonneg.mpr hv.1) (sub_pos.mpr hgt).le,
          (div_le_one (sub_pos.mpr hgt)).mpr (by linarith [hv.2])⟩
    rcases eq_or_lt_of_le ht_01.1 with ht0 | ht0
    · simp [show v = uStar by rw [← hv_eq, ← ht0, zero_mul, add_zero], uStar]
    rcases eq_or_lt_of_le ht_01.2 with ht1 | ht1
    · have h1 := hx ⟨1, by norm_num, by norm_num⟩; rwa [Rat.cast_one, hγ_in, ← ht1, hv_eq] at h1
    · suffices hb : ∀ {δ : ℝ}, 0 < δ → lamDens * |v - uStar| ≤ |F v - F uStar| + δ ∧
          |F v - F uStar| ≤ muDens * |v - uStar| + δ from
        ⟨le_of_forall_pos_le_add fun δ hδ ↦ (hb hδ).1, le_of_forall_pos_le_add fun δ hδ ↦ (hb hδ).2⟩
      intro δ hδ
      let D := (|lamDens| + |muDens| + 1) * |d| + 1; have hD : 0 < D := by positivity
      let ε := δ / D; have hε : 0 < ε := div_pos hδ hD
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (max_lt ht0 (sub_lt_self t hε))
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right t hε))
      have hq₁_m : (0 : ℚ) ≤ q₁ ∧ q₁ ≤ 1 := ⟨by exact_mod_cast ((le_max_left 0 _).trans_lt
        hq₁_lo).le, by exact_mod_cast (hq₁_hi.le.trans ht1.le)⟩
      have hq₂_m : (0 : ℚ) ≤ q₂ ∧ q₂ ≤ 1 := ⟨by exact_mod_cast (ht0.le.trans hq₂_lo.le),
        by exact_mod_cast (hq₂_hi.le.trans (min_le_left 1 _))⟩
      have h₁ := hx ⟨q₁, hq₁_m⟩; have h₂ := hx ⟨q₂, hq₂_m⟩; rw [hγ_in] at h₁ h₂
      have hmono_abs {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
          |F (uStar + a * d) - F uStar| ≤ |F (uStar + b * d) - F uStar| := by
        rcases le_total 0 d with hd_nn | hd_np
        · have h1 := hF_anti (by nlinarith : uStar ≤ uStar + a * d)
          have h2 := hF_anti (by nlinarith : uStar + a * d ≤ uStar + b * d)
          rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]
          linarith
        · have h1 := hF_anti (by nlinarith : uStar + a * d ≤ uStar)
          have h2 := hF_anti (by nlinarith : uStar + b * d ≤ uStar + a * d)
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
      have hlin (c s : ℝ) (hc : |c| ≤ |lamDens| + |muDens| + 1) (hs0 : 0 ≤ s) (hs : s ≤ ε) :
          c * (s * |d|) ≤ δ := (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_abs]
        have hcd : |c| * |d| ≤ D := by
          linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg d)]
        calc |c| * (s * |d|) ≤ |c| * (ε * |d|) := by gcongr
          _ = (|c| * |d|) * (δ / D) := by dsimp only [ε]; ring
          _ ≤ D * (δ / D) := mul_le_mul_of_nonneg_right hcd (div_nonneg hδ.le hD.le)
          _ = δ := mul_div_cancel₀ δ hD.ne')
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by exact_mod_cast hq₁_m.1)] at h₁
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by exact_mod_cast hq₂_m.1)] at h₂
      rw [show |v - uStar| = t * |d| by rw [← hv_eq, add_sub_cancel_left, abs_mul,
        abs_of_nonneg ht0.le]]
      have hF₁ := hv_eq ▸ hmono_abs (by exact_mod_cast hq₁_m.1) hq₁_hi.le
      have hF₂ := hv_eq ▸ hmono_abs ht0.le hq₂_lo.le
      have hl₁ := hlin lamDens (t - q₁) (by linarith [abs_nonneg muDens])
        (sub_nonneg.mpr hq₁_hi.le) (by linarith [le_max_right (0 : ℝ) (t - ε)])
      have hl₂ := hlin muDens (q₂ - t) (by linarith [abs_nonneg lamDens])
        (sub_nonneg.mpr hq₂_lo.le) (by linarith [min_le_right (1 : ℝ) (t + ε)])
      exact ⟨by linarith [h₁.1, hF₁, hl₁], by linarith [h₂.2, hF₂, hl₂]⟩

/-- Unconditional second-order sandwich obtained by integrating
`secondOrderKernel_condDistrib_ae_sandwich` over `a` using `M = E[outerProd a]`. -/
theorem secondOrderKernel_cond_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ}
    (ha_meas : AEMeasurable a μ) (hr_meas : AEMeasurable r μ)
    (p pStar : EuclideanSpace ℝ (Fin m)) {d_under rbar abar lamMin lamDens muDens : ℝ}
    (hp : p ∈ omegaP d_under rbar) (hpStar : pStar ∈ omegaP d_under rbar)
    (hlamDens : 0 ≤ lamDens) (hmuDens : 0 ≤ muDens) (ha_bdd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ abar)
    (hM : lamMin ≤ (∫ ω, outerProd (a ω) ∂μ).lambdaMin)
    (hdens : ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map a),
      lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
        |((condDistrib r a μ x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |((condDistrib r a μ x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    (lamDens * lamMin / 2) * ‖p - pStar‖ ^ 2 ≤
        ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ ∧
      ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ ≤
        (muDens * abar ^ 2 / 2) * ‖p - pStar‖ ^ 2 := by
  have hf_meas := measurable_secondOrderKernel p pStar
  have hf_int_μ : Integrable (fun ω ↦ secondOrderKernel (a ω) p pStar (r ω)) μ :=
    Integrable.of_bound (hf_meas.comp_aemeasurable (ha_meas.prodMk hr_meas)).aestronglyMeasurable
      (abar * ‖p - pStar‖) (ha_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (secondOrderKernel_nonneg _ _ _ _)]
        exact (secondOrderKernel_le_abs_inner_sub _ _ _ _).trans (by
          rw [← inner_sub_right]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))))
  have hcomp_eq : ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ =
      ∫ x, ∫ y, secondOrderKernel x p pStar y ∂(condDistrib r a μ x) ∂(μ.map a) := by
    rw [← integral_map (ha_meas.prodMk hr_meas) hf_meas.aestronglyMeasurable,
      ← compProd_map_condDistrib ha_meas hr_meas, Measure.integral_compProd
        (by rwa [compProd_map_condDistrib ha_meas hr_meas,
          integrable_map_measure hf_meas.aestronglyMeasurable (ha_meas.prodMk hr_meas)])]
  have hquad_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, p - pStar⟫_ℝ ^ 2)
      (μ.map a) :=
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable
  have hquad_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, p - pStar⟫_ℝ ^ 2)
      (μ.map a) :=
    Integrable.of_bound hquad_meas ((abar * ‖p - pStar‖) ^ 2)
      (((ae_map_iff ha_meas (isClosed_le continuous_norm continuous_const).measurableSet).mpr
        ha_bdd).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) 2)
  have hcond_int := ((integrable_map_measure hf_meas.aestronglyMeasurable
    (ha_meas.prodMk hr_meas)).mpr hf_int_μ).integral_condDistrib_map ha_meas hr_meas
  have hquad_eq := integral_map ha_meas hquad_meas
  have hae := secondOrderKernel_condDistrib_ae_sandwich p pStar hp hpStar hdens
  have hlo_map : (lamDens / 2) * ∫ ω, ⟪a ω, p - pStar⟫_ℝ ^ 2 ∂μ ≤
      ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ := by
    rw [← hquad_eq, hcomp_eq, ← integral_const_mul]
    exact integral_mono_ae (hquad_int.const_mul _) hcond_int (hae.mono fun _ hx ↦ hx.1)
  have hhi_map : ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ ≤
      (muDens / 2) * ∫ ω, ⟪a ω, p - pStar⟫_ℝ ^ 2 ∂μ := by
    rw [← hquad_eq, hcomp_eq, ← integral_const_mul]
    exact integral_mono_ae hcond_int (hquad_int.const_mul _) (hae.mono fun _ hx ↦ hx.2)
  let Q : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun M ↦ M.mulVec (p - pStar).ofLp ⬝ᵥ (p - pStar).ofLp,
      fun _ _ ↦ by simp only [Matrix.add_mulVec, add_dotProduct]⟩,
      fun _ _ ↦ by simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, RingHom.id_apply]⟩
  have hE_lo : lamMin * ‖p - pStar‖ ^ 2 ≤ ∫ ω, ⟪a ω, p - pStar⟫_ℝ ^ 2 ∂μ := by
    rw [show (fun ω ↦ ⟪a ω, p - pStar⟫_ℝ ^ 2) = fun ω ↦ Q (outerProd (a ω)) from
      funext fun ω ↦ (outerProd_mulVec_dotProduct (a ω) (p - pStar)).symm,
      Q.integral_comp_comm (integrable_outerProd ha_meas ha_bdd)]
    exact (mul_le_mul_of_nonneg_right hM (sq_nonneg _)).trans
      (lambdaMin_le_quadForm (integral_outerProd_isSymm (integrable_outerProd ha_meas ha_bdd)) _)
  have hquad_int_μ : Integrable (fun ω ↦ ⟪a ω, p - pStar⟫_ℝ ^ 2) μ :=
    ((integrable_map_measure hquad_int.1 ha_meas).mp hquad_int).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hE_hi : ∫ ω, ⟪a ω, p - pStar⟫_ℝ ^ 2 ∂μ ≤ abar ^ 2 * ‖p - pStar‖ ^ 2 :=
    (integral_mono_ae hquad_int_μ (integrable_const (abar ^ 2 * ‖p - pStar‖ ^ 2))
      (ha_bdd.mono fun ω hω ↦ by
        have h1 : |⟪a ω, p - pStar⟫_ℝ| ≤ abar * ‖p - pStar‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
    ).trans_eq (by simp [Measure.real])
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hE_lo (by positivity : 0 ≤ lamDens / 2)],
    by linarith [mul_le_mul_of_nonneg_left hE_hi (by positivity : 0 ≤ muDens / 2)]⟩

private lemma cond_map_eq_of_indepFun {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β} {τ : Ω → ℕ} (hX : AEMeasurable X μ)
    (hτ : Measurable τ) (hind : IndepFun τ X μ) (i : ℕ) (hci : μ {ω | i ≤ τ ω} ≠ 0) :
    μ[|{ω | i ≤ τ ω}].map X = μ.map X := by
  let S : Set Ω := {ω | i ≤ τ ω}; let X' := hX.mk X
  have hS : MeasurableSet S := measurableSet_Ici.preimage hτ
  have hmk_eq : μ[|S].map X' = μ.map X' := by
    ext t ht; have hS_eq : S = τ ⁻¹' Set.Ici i := rfl
    rw [Measure.map_apply hX.measurable_mk ht, Measure.map_apply hX.measurable_mk ht,
      cond_apply hS, hS_eq,
      (hind.congr .rfl hX.ae_eq_mk).meas_inter ⟨Set.Ici i, measurableSet_Ici, rfl⟩ ⟨t, ht, rfl⟩,
      ← hS_eq, ← mul_assoc, ENNReal.inv_mul_cancel hci (measure_ne_top μ S), one_mul]
  rw [Measure.map_congr ((@cond_absolutelyContinuous Ω _ μ S).ae_eq hX.ae_eq_mk), hmk_eq,
    ← Measure.map_congr hX.ae_eq_mk]

/-- If `τ` is independent of `(a, r)` under `μ`, conditioning on `{ω | i ≤ τ ω}` (with nonzero
probability) leaves `condDistrib r a` a.e. equal to the unconditioned `condDistrib r a μ`. -/
theorem condDistrib_cond_ae_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} {τ : Ω → ℕ}
    (ha : AEMeasurable a μ) (hr : AEMeasurable r μ) (hτ : Measurable τ)
    (hind : IndepFun τ (fun ω ↦ (a ω, r ω)) μ) (i : ℕ) (hci : μ {ω | i ≤ τ ω} ≠ 0) :
    condDistrib r a μ[|{ω | i ≤ τ ω}] =ᵐ[μ.map a] condDistrib r a μ := by
  let S : Set Ω := {ω | i ≤ τ ω}
  have hmap_a := cond_map_eq_of_indepFun ha hτ (hind.comp measurable_id measurable_fst) i hci
  have hmap_ar := cond_map_eq_of_indepFun (ha.prodMk hr) hτ hind i hci
  have h := condDistrib_ae_eq_of_measure_eq_compProd
    (ha.mono_ac (@cond_absolutelyContinuous Ω _ μ S))
    (hr.mono_ac (@cond_absolutelyContinuous Ω _ μ S)) (κ := condDistrib r a μ)
    (by rw [hmap_ar, hmap_a, compProd_map_condDistrib ha hr])
  rwa [hmap_a] at h

private lemma integral_tau_eq_sum_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : Ω → ℕ} {T : ℕ} (hτ_meas : Measurable τ)
    (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    ∫ ω, (τ ω : ℝ) ∂μ = ∑ i ∈ Finset.Icc 1 T, (μ {ω | i ≤ τ ω}).toReal := by
  rw [show (fun ω ↦ (τ ω : ℝ)) = fun ω ↦ ∑ _ ∈ Finset.Icc 1 (τ ω), (1 : ℝ) by ext1 ω; simp,
    integral_cycleSum_eq T hτ_meas hτ_le _ fun _ _ ↦ integrable_const (1 : ℝ)]
  exact sum_congr rfl fun i _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- **Proposition Q2 (local strong convexity & smoothness of `cycleDualObj`)**: under boundedness
of `a_i`, positive-definiteness of `E[a_i a_iᵀ]`, independence of `τ` and `a_i`, and conditional
density growth on `omegaP d_under rbar`, `cycleDualObj d a r τ μ` satisfies the quadratic sandwich
with constants `lamDens * lamMin` and `muDens * abar ^ 2` on `omegaP`. -/
theorem prop_Q2_quadratic_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ)
    (ha_ind : ∀ i ∈ Finset.Icc 1 T, IndepFun τ (a i) μ)
    {d_under rbar abar lamMin lamDens muDens : ℝ} (hlamDens : 0 ≤ lamDens) (hmuDens : 0 ≤ muDens)
    (ha_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ abar)
    (hM : ∀ i ∈ Finset.Icc 1 T, lamMin ≤ (∫ ω, outerProd (a i ω) ∂μ).lambdaMin)
    {p pStar : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar)
    (hpStar : pStar ∈ omegaP d_under rbar)
    (hdens : ∀ i ∈ Finset.Icc 1 T, μ {ω | i ≤ τ ω} ≠ 0 →
      ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map (a i)),
        lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
          |((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
        |((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    (lamDens * lamMin / 2) * ‖p - pStar‖ ^ 2 ≤
        cycleDualObj d a r τ μ p - cycleDualObj d a r τ μ pStar -
          ⟪cycleDualSubgrad d a r τ μ pStar, p - pStar⟫_ℝ ∧
      cycleDualObj d a r τ μ p - cycleDualObj d a r τ μ pStar -
          ⟪cycleDualSubgrad d a r τ μ pStar, p - pStar⟫_ℝ ≤
        (muDens * abar ^ 2 / 2) * ‖p - pStar‖ ^ 2 := by
  have hQ1 := prop_Q1_cycle_decomp d p pStar a r τ T hτ_meas.aemeasurable hτ_le ha hr
  have hsum_eq := integral_cycleSum_eq T hτ_meas hτ_le
    (fun i ω ↦ secondOrderKernel (a i ω) p pStar (r i ω))
    fun i hi ↦ integrable_secondOrderKernel_of d p pStar (ha i hi) (hr i hi)
  have hterm (i) (hi : i ∈ Finset.Icc 1 T) :
      (μ {ω | i ≤ τ ω}).toReal * ((lamDens * lamMin / 2) * ‖p - pStar‖ ^ 2) ≤
        ∫ ω in {ω | i ≤ τ ω}, secondOrderKernel (a i ω) p pStar (r i ω) ∂μ ∧
      ∫ ω in {ω | i ≤ τ ω}, secondOrderKernel (a i ω) p pStar (r i ω) ∂μ ≤
        (μ {ω | i ≤ τ ω}).toReal * ((muDens * abar ^ 2 / 2) * ‖p - pStar‖ ^ 2) := by
    let S : Set Ω := {ω | i ≤ τ ω}
    by_cases hSi : μ S = 0
    · simp [S, hSi]
    · have : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hSi
      have hmap_eq := cond_map_eq_of_indepFun (ha i hi).aemeasurable hτ_meas (ha_ind i hi) i hSi
      have ha' := (ha i hi).aemeasurable.mono_ac (@cond_absolutelyContinuous Ω _ μ S)
      have hE_eq : ∫ ω, outerProd (a i ω) ∂μ[|S] = ∫ ω, outerProd (a i ω) ∂μ := by
        rw [← integral_map ha' continuous_outerProd.aestronglyMeasurable, hmap_eq,
          integral_map (ha i hi).aemeasurable continuous_outerProd.aestronglyMeasurable]
      have hs := secondOrderKernel_cond_sandwich ha'
        ((hr i hi).aemeasurable.mono_ac (@cond_absolutelyContinuous Ω _ μ S)) p pStar hp hpStar
        hlamDens hmuDens
        (ae_iff.mpr ((@cond_absolutelyContinuous Ω _ μ S) (ae_iff.mp (ha_bdd i hi))))
        (hE_eq ▸ hM i hi) (hmap_eq ▸ hdens i hi hSi)
      rw [show ∫ ω in S, secondOrderKernel (a i ω) p pStar (r i ω) ∂μ =
          (μ S).toReal * ∫ ω, secondOrderKernel (a i ω) p pStar (r i ω) ∂μ[|S] by
        rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hSi, measure_ne_top μ S⟩),
          one_mul]]
      exact ⟨mul_le_mul_of_nonneg_left hs.1 ENNReal.toReal_nonneg,
        mul_le_mul_of_nonneg_left hs.2 ENNReal.toReal_nonneg⟩
  have hτ_sum := integral_tau_eq_sum_measureReal hτ_meas hτ_le
  have hlo := mul_le_mul_of_nonneg_left (show (∫ ω, (τ ω : ℝ) ∂μ) * ((lamDens * lamMin / 2) *
      ‖p - pStar‖ ^ 2) ≤ ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω),
      secondOrderKernel (a i ω) p pStar (r i ω) ∂μ by
    rw [hτ_sum, sum_mul, hsum_eq]; exact sum_le_sum fun i hi ↦ (hterm i hi).1)
    (by positivity : 0 ≤ 1 / ∫ ω, (τ ω : ℝ) ∂μ)
  have hhi := mul_le_mul_of_nonneg_left (show ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω),
      secondOrderKernel (a i ω) p pStar (r i ω) ∂μ ≤ (∫ ω, (τ ω : ℝ) ∂μ) *
      ((muDens * abar ^ 2 / 2) * ‖p - pStar‖ ^ 2) by
    rw [hτ_sum, sum_mul, hsum_eq]; exact sum_le_sum fun i hi ↦ (hterm i hi).2)
    (by positivity : 0 ≤ 1 / ∫ ω, (τ ω : ℝ) ∂μ)
  rw [← mul_assoc, one_div_mul_cancel hτ_pos.ne', one_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma convexOn_cycleDualObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ) :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ p i} (cycleDualObj d a r τ μ) := by
  refine ⟨fun p hp q hq s t hs ht _ i ↦
    add_nonneg (mul_nonneg hs (hp i)) (mul_nonneg ht (hq i)), fun p _ q _ s t hs ht hst ↦ ?_⟩
  have hp_int (q0) := integrable_cycleSum T hτ_meas.aemeasurable hτ_le
    (fun i ω ↦ olpH d q0 (a i ω) (r i ω)) fun i hi ↦ integrable_olpH d q0 (ha i hi) (hr i hi)
  have hpt (ω) : ∑ i ∈ Finset.Icc 1 (τ ω), olpH d (s • p + t • q) (a i ω) (r i ω) ≤
      s * ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) +
        t * ∑ i ∈ Finset.Icc 1 (τ ω), olpH d q (a i ω) (r i ω) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ (convexOn_olpH d (a i ω) (r i ω)).2 trivial trivial hs ht hst
  have hadd : ∫ ω, (s * ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) +
      t * ∑ i ∈ Finset.Icc 1 (τ ω), olpH d q (a i ω) (r i ω)) ∂μ =
      s * ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) ∂μ +
        t * ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d q (a i ω) (r i ω) ∂μ := by
    rw [integral_add ((hp_int p).const_mul s) ((hp_int q).const_mul t), integral_const_mul,
      integral_const_mul]
  have hint := (integral_mono (hp_int _) (((hp_int p).const_mul s).add ((hp_int q).const_mul t))
    hpt).trans_eq hadd
  simp only [cycleDualObj_def, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hτ_pos.le)]

private lemma cycleDualObj_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ) {rbar : ℝ} (hrbar : 0 ≤ rbar)
    (hr_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |r i ω| ≤ rbar) :
    cycleDualObj d a r τ μ 0 ≤ rbar := by
  have h0_pt : (fun ω ↦ ∑ i ∈ Finset.Icc 1 (τ ω), olpH d 0 (a i ω) (r i ω)) ≤ᵐ[μ]
      fun ω ↦ rbar * (τ ω : ℝ) := by
    filter_upwards [hτ_le, (ae_ball_iff (Finset.Icc 1 T).countable_toSet).mpr hr_bdd] with ω hω hri
    rw [show rbar * (τ ω : ℝ) = ∑ _ ∈ Finset.Icc 1 (τ ω), rbar by simp [nsmul_eq_mul, mul_comm]]
    exact sum_le_sum fun i hi ↦ by
      simpa only [olpH_def, inner_zero_right, sub_zero, zero_add, max_le_iff] using
        ⟨(le_abs_self _).trans (hri i (Finset.Icc_subset_Icc_right hω hi)), hrbar⟩
  have hmono := (integral_mono_ae (integrable_cycleSum T hτ_meas.aemeasurable hτ_le
    (fun i ω ↦ olpH d 0 (a i ω) (r i ω)) fun i hi ↦ integrable_olpH d 0 (ha i hi) (hr i hi))
    ((integrable_tau_of_le T hτ_meas hτ_le).const_mul rbar) h0_pt).trans_eq
      (integral_const_mul rbar _)
  rw [cycleDualObj_def]
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / ∫ ω, (τ ω : ℝ) ∂μ),
    inv_tau_mul_tau_cancel hτ_pos rbar]

private lemma inner_le_cycleDualObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d p : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ) :
    ⟪d, p⟫_ℝ ≤ cycleDualObj d a r τ μ p := by
  have hpt (ω) : ⟪d, p⟫_ℝ * (τ ω : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) := by
    rw [show ⟪d, p⟫_ℝ * (τ ω : ℝ) = ∑ _ ∈ Finset.Icc 1 (τ ω), ⟪d, p⟫_ℝ by
      simp [nsmul_eq_mul, mul_comm]]
    exact sum_le_sum fun i _ ↦ by rw [olpH_def]; exact le_add_of_nonneg_right (le_max_right _ _)
  have hmono := (integral_mono ((integrable_tau_of_le T hτ_meas hτ_le).const_mul _)
    (integrable_cycleSum T hτ_meas.aemeasurable hτ_le (fun i ω ↦ olpH d p (a i ω) (r i ω))
      fun i hi ↦ integrable_olpH d p (ha i hi) (hr i hi)) hpt).trans_eq' (integral_const_mul _ _)
  rw [cycleDualObj_def]
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / ∫ ω, (τ ω : ℝ) ∂μ),
    inv_tau_mul_tau_cancel hτ_pos ⟪d, p⟫_ℝ]

/-- **Proposition Q2 (KKT conditions and global uniqueness of `pStar`)**: if `pStar` minimizes
`cycleDualObj d a r τ μ` over `{p | ∀ i, 0 ≤ p i}` under the assumptions of
`prop_Q2_quadratic_sandwich` plus `|r_i| ≤ rbar`, `d_under < d j`, `0 < d_under`, `0 < rbar`,
`0 < lamDens * lamMin`, and `0 < muDens * abar ^ 2`, then `pStar` satisfies KKT complementarity
with `cycleDualSubgrad` and is the unique minimizer over `{p | ∀ j, 0 ≤ p j}`. -/
theorem prop_Q2_unique_opt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ)
    (ha_ind : ∀ i ∈ Finset.Icc 1 T, IndepFun τ (a i) μ)
    {d_under rbar abar lamMin lamDens muDens : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ j, d_under < d j)
    (hrbar_pos : 0 < rbar) (hr_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |r i ω| ≤ rbar)
    (hlam_pos : 0 < lamDens * lamMin) (hlamDens : 0 ≤ lamDens)
    (hmu_pos : 0 < muDens * abar ^ 2) (hmuDens : 0 ≤ muDens)
    (ha_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ abar)
    (hM : ∀ i ∈ Finset.Icc 1 T, lamMin ≤ (∫ ω, outerProd (a i ω) ∂μ).lambdaMin)
    {pStar : EuclideanSpace ℝ (Fin m)} (hpStar_nn : ∀ j, 0 ≤ pStar j)
    (hpStar_min : ∀ p, (∀ j, 0 ≤ p j) → cycleDualObj d a r τ μ pStar ≤ cycleDualObj d a r τ μ p)
    (hdens : ∀ i ∈ Finset.Icc 1 T, μ {ω | i ≤ τ ω} ≠ 0 →
      ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map (a i)),
        lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
          |((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
        |((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    (∀ j, 0 ≤ cycleDualSubgrad d a r τ μ pStar j) ∧
      (∀ j, pStar j * cycleDualSubgrad d a r τ μ pStar j = 0) ∧
      ∀ p, (∀ j, 0 ≤ p j) →
        cycleDualObj d a r τ μ p ≤ cycleDualObj d a r τ μ pStar → p = pStar := by
  have hpStar_lt : ∑ j : Fin m, pStar j < rbar / d_under :=
    sum_lt_div_of_inner_le hpStar_nn hd hd_pos hrbar_pos
      ((inner_le_cycleDualObj d pStar a r τ T hτ_meas hτ_le hτ_pos ha hr).trans
        ((hpStar_min 0 (fun _ ↦ le_rfl)).trans
          (cycleDualObj_zero_le d a r τ T hτ_meas hτ_le hτ_pos ha hr hrbar_pos.le hr_bdd)))
  have hsand := fun (p : EuclideanSpace ℝ (Fin m)) (hp : p ∈ omegaP d_under rbar) ↦
    prop_Q2_quadratic_sandwich d a r τ T hτ_meas hτ_le hτ_pos ha hr ha_ind
      hlamDens hmuDens ha_bdd hM hp (mem_omegaP_iff.mpr ⟨hpStar_nn, hpStar_lt.le⟩) hdens
  obtain ⟨hg, hcomp, _⟩ := unique_minimizer_of_quadratic_sandwich hlam_pos hmu_pos hpStar_nn
    hpStar_lt hpStar_min hsand
  exact ⟨hg, hcomp, fun p hp_nn hp_le ↦ unique_minimizer_of_quadratic_sandwich_of_convexOn hlam_pos
    hmu_pos hpStar_nn hpStar_lt hpStar_min (convexOn_cycleDualObj d a r τ T hτ_meas hτ_le hτ_pos ha
      hr) hsand hp_nn hp_le⟩

/-- **Lemma A.7**: for fixed `a : Fin n → EuclideanSpace ℝ (Fin m)` whose empirical second
moment `sampleSecondMoment a` satisfies `lamMin / 2 ≤ (sampleSecondMoment a).lambdaMin`, if each
`r j` satisfies `lamDens * |v - ⟪a j, pStar⟫_ℝ| ≤ |ℙ(r j > v) - ℙ(r j > ⟪a j, pStar⟫_ℝ)|`, then
`(1 / n) * ∑ j, E[secondOrderKernel (a j) p pStar (r j)] ≥
(lamDens * lamMin / 4) * ‖pStar - p‖ ^ 2`. -/
theorem lemma_A7_cond_secondOrder_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → Ω → ℝ)
    (hr : ∀ j, AEMeasurable (r j) μ) (p pStar : EuclideanSpace ℝ (Fin m))
    {lamDens lamMin : ℝ} (hlamDens : 0 ≤ lamDens)
    (hMn : lamMin / 2 ≤ (sampleSecondMoment a).lambdaMin)
    (hdens : ∀ j : Fin n, ∀ v ∈ Set.uIcc ⟪a j, p⟫_ℝ ⟪a j, pStar⟫_ℝ,
      lamDens * |v - ⟪a j, pStar⟫_ℝ| ≤
        |μ.real {ω | v < r j ω} - μ.real {ω | ⟪a j, pStar⟫_ℝ < r j ω}|) :
    (lamDens * lamMin / 4) * ‖pStar - p‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, secondOrderKernel (a j) p pStar (r j ω) ∂μ := by
  have hj_lo (j : Fin n) :
      (lamDens / 2) * ⟪a j, p - pStar⟫_ℝ ^ 2 ≤ ∫ ω, secondOrderKernel (a j) p pStar (r j ω) ∂μ := by
    have hmap_eq (w : ℝ) : ((μ.map (r j)) (Set.Ioi w)).toReal = μ.real {ω | w < r j ω} := by
      rw [Measure.map_apply₀ (hr j) measurableSet_Ioi.nullMeasurableSet]; rfl
    rw [← integral_map (hr j) (measurable_secondOrderKernel_snd (a j) p pStar).aestronglyMeasurable]
    exact secondOrderKernel_measure_lower (a j) p pStar fun v hv ↦ by
      simpa only [hmap_eq] using hdens j v hv
  have havg_lo : (lamMin / 2) * ‖pStar - p‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ j : Fin n, ⟪a j, p - pStar⟫_ℝ ^ 2 := by
    rw [← show (sampleSecondMoment a).mulVec (p - pStar).ofLp ⬝ᵥ (p - pStar).ofLp =
        (1 / (n : ℝ)) * ∑ j : Fin n, ⟪a j, p - pStar⟫_ℝ ^ 2 by
      rw [sampleSecondMoment_def, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul,
        Matrix.sum_mulVec, sum_dotProduct]
      exact congrArg (_ * ·) (sum_congr rfl fun j _ ↦ outerProd_mulVec_dotProduct _ _),
      norm_sub_rev pStar p]
    exact (mul_le_mul_of_nonneg_right hMn (sq_nonneg _)).trans
      (lambdaMin_le_quadForm (sampleSecondMoment_isSymm a) (p - pStar))
  calc (lamDens * lamMin / 4) * ‖pStar - p‖ ^ 2
      = (lamDens / 2) * ((lamMin / 2) * ‖pStar - p‖ ^ 2) := by ring
    _ ≤ (lamDens / 2) * ((1 / (n : ℝ)) * ∑ j : Fin n, ⟪a j, p - pStar⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left havg_lo (by positivity)
    _ = (1 / (n : ℝ)) * ∑ j : Fin n, (lamDens / 2) * ⟪a j, p - pStar⟫_ℝ ^ 2 := by
        rw [← mul_assoc, mul_comm (lamDens / 2), mul_assoc, mul_sum]
    _ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, secondOrderKernel (a j) p pStar (r j ω) ∂μ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hj_lo j) (by positivity)

end LocalStrongConvexity

/-! ### 2. Compact-Cell Oscillation (`cellOsc`) and Lemma A.8(1) on `omegaP` -/

section CompactCellOscillation

/-- Compact-cell oscillation functional for active cells `K ⊆ omegaP d_under rbar` around a
representative `p_rep`:
`sup_{q ∈ K} ∫_{⟪a, p_rep⟫}^{⟪a, q⟫} (I(v < r) - I(⟪a, pStar⟫ < r)) dv`. -/
def cellOsc (K : Set (EuclideanSpace ℝ (Fin m)))
    (p_rep pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  sSup ((fun q ↦ ∫ v in ⟪a, p_rep⟫_ℝ..⟪a, q⟫_ℝ,
    ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' K)

theorem cellOsc_def (K : Set (EuclideanSpace ℝ (Fin m)))
    (p_rep pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    cellOsc K p_rep pStar a r =
      sSup ((fun q ↦ ∫ v in ⟪a, p_rep⟫_ℝ..⟪a, q⟫_ℝ,
        ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' K) := by
  rfl

private lemma abs_integral_step_sub_cell (p_rep q pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    |∫ v in ⟪a, p_rep⟫_ℝ..⟪a, q⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))| ≤
      ‖a‖ * ‖q - p_rep‖ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ⟪a, p_rep⟫_ℝ) (b := ⟪a, q⟫_ℝ)
    (C := 1) (f := fun v ↦ (if v < r then (1 : ℝ) else 0) -
      (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))
    fun _ _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  rw [Real.norm_eq_abs, one_mul, ← inner_sub_right] at h1
  exact h1.trans (abs_real_inner_le_norm a (q - p_rep))

private lemma bddAbove_cellOsc_of_bounded {K : Set (EuclideanSpace ℝ (Fin m))}
    {p_rep pStar a : EuclideanSpace ℝ (Fin m)} {r ρ : ℝ} (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) :
    BddAbove ((fun q ↦ ∫ v in ⟪a, p_rep⟫_ℝ..⟪a, q⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' K) :=
  ⟨‖a‖ * ρ, fun _ ⟨q, hq, h⟩ ↦ h ▸ (le_abs_self _).trans
    ((abs_integral_step_sub_cell p_rep q pStar a r).trans
      (mul_le_mul_of_nonneg_left (hρ q hq) (norm_nonneg a)))⟩

/-- `cellOsc` is nonnegative whenever `p_rep ∈ K` and `K` is bounded around `p_rep`. -/
theorem cellOsc_nonneg {K : Set (EuclideanSpace ℝ (Fin m))}
    {p_rep pStar a : EuclideanSpace ℝ (Fin m)} {r ρ : ℝ}
    (hp_rep : p_rep ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) :
    0 ≤ cellOsc K p_rep pStar a r := by
  rw [cellOsc_def]
  exact le_csSup (bddAbove_cellOsc_of_bounded hρ) ⟨p_rep, hp_rep, by simp⟩

/-- **Deterministic oscillation bound (Lemma A.8(2) for active cells)**: if `p_rep ∈ K`,
`∀ q ∈ K, ‖q - p_rep‖ ≤ ρ`, and `‖a‖ ≤ abar`, then `cellOsc K p_rep pStar a r ≤ abar * ρ`. -/
theorem cellOsc_le {K : Set (EuclideanSpace ℝ (Fin m))}
    {p_rep pStar a : EuclideanSpace ℝ (Fin m)} {r ρ abar : ℝ}
    (hp_rep : p_rep ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) (ha : ‖a‖ ≤ abar) :
    cellOsc K p_rep pStar a r ≤ abar * ρ := by
  rw [cellOsc_def]
  refine csSup_le ⟨0, p_rep, hp_rep, by simp⟩ fun _ ⟨q, hq, h⟩ ↦ h ▸ (le_abs_self _).trans
    ((abs_integral_step_sub_cell p_rep q pStar a r).trans
      (mul_le_mul ha (hρ q hq) (norm_nonneg _) ((norm_nonneg a).trans ha)))

/-- **Asymmetric splitting inequality**: for any `p ∈ K` on a bounded set `K` (no central symmetry
required), `secondOrderIntegral a p_rep pStar r - cellOsc K p_rep pStar a r ≤
secondOrderIntegral a p pStar r`. -/
theorem secondOrderIntegral_ge_rep_sub_cellOsc {K : Set (EuclideanSpace ℝ (Fin m))}
    {p p_rep pStar a : EuclideanSpace ℝ (Fin m)} {r ρ : ℝ}
    (hp : p ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) :
    secondOrderIntegral a p_rep pStar r - cellOsc K p_rep pStar a r ≤
      secondOrderIntegral a p pStar r := by
  have hint (x y : ℝ) : IntervalIntegrable
      (fun v : ℝ ↦ (if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))
      volume x y :=
    Antitone.intervalIntegrable fun _ _ _ ↦ sub_le_sub_right (by split_ifs <;> linarith) _
  have hdiff : secondOrderIntegral a p_rep pStar r - secondOrderIntegral a p pStar r =
      ∫ v in ⟪a, p_rep⟫_ℝ..⟪a, p⟫_ℝ,
        ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) := by
    rw [secondOrderIntegral_def, secondOrderIntegral_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint ⟪a, p_rep⟫_ℝ ⟪a, p⟫_ℝ) (hint ⟪a, p⟫_ℝ ⟪a, pStar⟫_ℝ)]
  have hle : ∫ v in ⟪a, p_rep⟫_ℝ..⟪a, p⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) ≤
      cellOsc K p_rep pStar a r := by
    rw [cellOsc_def]; exact le_csSup (bddAbove_cellOsc_of_bounded hρ) ⟨p, hp, rfl⟩
  linarith

private lemma exists_min_max_inner_on_compact {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (a : EuclideanSpace ℝ (Fin m)) :
    (∃ qMin ∈ K, ⟪a, qMin⟫_ℝ = sInf ((fun q ↦ ⟪a, q⟫_ℝ) '' K) ∧
      ∀ q ∈ K, ⟪a, qMin⟫_ℝ ≤ ⟪a, q⟫_ℝ) ∧
    (∃ qMax ∈ K, ⟪a, qMax⟫_ℝ = sSup ((fun q ↦ ⟪a, q⟫_ℝ) '' K) ∧
      ∀ q ∈ K, ⟪a, q⟫_ℝ ≤ ⟪a, qMax⟫_ℝ) := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin m) ↦ ⟪a, q⟫_ℝ) :=
    continuous_inner.comp (continuous_const.prodMk continuous_id)
  obtain ⟨qMin, hqMinK, hqMin_le⟩ := hK_cpt.exists_isMinOn hK_ne hcont.continuousOn
  obtain ⟨qMax, hqMaxK, hqMax_ge⟩ := hK_cpt.exists_isMaxOn hK_ne hcont.continuousOn
  have hinf : sInf ((fun q ↦ ⟪a, q⟫_ℝ) '' K) = ⟪a, qMin⟫_ℝ :=
    IsLeast.csInf_eq ⟨⟨qMin, hqMinK, rfl⟩, fun _ ⟨q, hq, h⟩ ↦ h ▸ hqMin_le hq⟩
  have hsup : sSup ((fun q ↦ ⟪a, q⟫_ℝ) '' K) = ⟪a, qMax⟫_ℝ :=
    IsGreatest.csSup_eq ⟨⟨qMax, hqMaxK, rfl⟩, fun _ ⟨q, hq, h⟩ ↦ h ▸ hqMax_ge hq⟩
  exact ⟨⟨qMin, hqMinK, hinf.symm, fun q hq ↦ hqMin_le hq⟩,
    ⟨qMax, hqMaxK, hsup.symm, fun q hq ↦ hqMax_ge hq⟩⟩

/-- **Extreme-value representation of `cellOsc`**: for nonempty compact `K`, the supremum defining
`cellOsc` is attained at the minimum or maximum value of `⟪a, q⟫_ℝ` on `K`. -/
theorem cellOsc_eq_max_extr {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (p_rep pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    cellOsc K p_rep pStar a r =
      max
        (∫ v in ⟪a, p_rep⟫_ℝ..(sInf ((fun q ↦ ⟪a, q⟫_ℝ) '' K)),
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)))
        (∫ v in ⟪a, p_rep⟫_ℝ..(sSup ((fun q ↦ ⟪a, q⟫_ℝ) '' K)),
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) := by
  obtain ⟨⟨qMin, hqMinK, hqMin_eq, hqMin_le⟩, ⟨qMax, hqMaxK, hqMax_eq, hqMax_ge⟩⟩ :=
    exists_min_max_inner_on_compact hK_ne hK_cpt a
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall p_rep
  have hbdd := bddAbove_cellOsc_of_bounded (p_rep := p_rep) (pStar := pStar) (a := a) (r := r)
    (ρ := R) fun q hq ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hq
  rw [cellOsc_def]
  refine le_antisymm ?_ (max_le
    (hqMin_eq ▸ le_csSup hbdd ⟨qMin, hqMinK, rfl⟩)
    (hqMax_eq ▸ le_csSup hbdd ⟨qMax, hqMaxK, rfl⟩))
  refine csSup_le (hK_ne.image _) fun _ ⟨q, hq, h⟩ ↦ ?_
  rw [← h]; dsimp only
  rw [intervalIntegral_step_sub_eq, intervalIntegral_step_sub_eq, intervalIntegral_step_sub_eq]
  have hlo : sInf ((fun q ↦ ⟪a, q⟫_ℝ) '' K) ≤ ⟪a, q⟫_ℝ := hqMin_eq ▸ hqMin_le q hq
  have hhi : ⟪a, q⟫_ℝ ≤ sSup ((fun q ↦ ⟪a, q⟫_ℝ) '' K) := hqMax_eq ▸ hqMax_ge q hq
  by_cases hs : ⟪a, pStar⟫_ℝ < r <;> simp only [hs, ↓reduceIte, mul_one, mul_zero, sub_zero]
  · exact le_trans (by simp only [min_def]; split_ifs <;> linarith) (le_max_left _ _)
  · exact le_trans (by linarith [min_le_min_right r hhi]) (le_max_right _ _)

/-- Joint Borel measurability of `(a, r) ↦ cellOsc K p_rep pStar a r` for nonempty compact `K`. -/
theorem measurable_cellOsc {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (p_rep pStar : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ cellOsc K p_rep pStar z.1 z.2) := by
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let B : ℝ := max R 0
  have hB : 0 ≤ B := le_max_right R 0
  have hqB : ∀ q ∈ K, ‖q‖ ≤ B := fun q hq ↦
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hq : ‖q‖ ≤ R).trans (le_max_left R 0)
  have hcont_min : Continuous (fun a : EuclideanSpace ℝ (Fin m) ↦
      sInf ((fun q ↦ ⟪a, q⟫_ℝ) '' K)) := by
    refine Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε / (B + 1), by positivity, fun a' ha' ↦ ?_⟩
    obtain ⟨⟨q1, hq1K, hq1_eq, hq1_le⟩, _⟩ := exists_min_max_inner_on_compact hK_ne hK_cpt a
    obtain ⟨⟨q2, hq2K, hq2_eq, hq2_le⟩, _⟩ := exists_min_max_inner_on_compact hK_ne hK_cpt a'
    rw [dist_eq_norm, Real.norm_eq_abs, ← hq1_eq, ← hq2_eq]
    have h1 : ⟪a', q2⟫_ℝ - ⟪a, q1⟫_ℝ ≤ B * ‖a' - a‖ := calc
      ⟪a', q2⟫_ℝ - ⟪a, q1⟫_ℝ ≤ ⟪a', q1⟫_ℝ - ⟪a, q1⟫_ℝ := sub_le_sub_right (hq2_le q1 hq1K) _
      _ = ⟪a' - a, q1⟫_ℝ := (inner_sub_left a' a q1).symm
      _ ≤ ‖a' - a‖ * ‖q1‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖a' - a‖ * B := mul_le_mul_of_nonneg_left (hqB q1 hq1K) (norm_nonneg _)
      _ = B * ‖a' - a‖ := mul_comm _ _
    have h2 : ⟪a, q1⟫_ℝ - ⟪a', q2⟫_ℝ ≤ B * ‖a' - a‖ := calc
      ⟪a, q1⟫_ℝ - ⟪a', q2⟫_ℝ ≤ ⟪a, q2⟫_ℝ - ⟪a', q2⟫_ℝ := sub_le_sub_right (hq1_le q2 hq2K) _
      _ = ⟪a - a', q2⟫_ℝ := (inner_sub_left a a' q2).symm
      _ ≤ ‖a - a'‖ * ‖q2‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = ‖a' - a‖ * ‖q2‖ := by rw [norm_sub_rev]
      _ ≤ ‖a' - a‖ * B := mul_le_mul_of_nonneg_left (hqB q2 hq2K) (norm_nonneg _)
      _ = B * ‖a' - a‖ := mul_comm _ _
    have hdist : ‖a' - a‖ < ε / (B + 1) := by rwa [dist_eq_norm] at ha'
    have hlt : B * ‖a' - a‖ < ε := calc
      B * ‖a' - a‖ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hdist.le hB
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcont_max : Continuous (fun a : EuclideanSpace ℝ (Fin m) ↦
      sSup ((fun q ↦ ⟪a, q⟫_ℝ) '' K)) := by
    refine Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε / (B + 1), by positivity, fun a' ha' ↦ ?_⟩
    obtain ⟨_, ⟨q1, hq1K, hq1_eq, hq1_ge⟩⟩ := exists_min_max_inner_on_compact hK_ne hK_cpt a
    obtain ⟨_, ⟨q2, hq2K, hq2_eq, hq2_ge⟩⟩ := exists_min_max_inner_on_compact hK_ne hK_cpt a'
    rw [dist_eq_norm, Real.norm_eq_abs, ← hq1_eq, ← hq2_eq]
    have h1 : ⟪a', q2⟫_ℝ - ⟪a, q1⟫_ℝ ≤ B * ‖a' - a‖ := calc
      ⟪a', q2⟫_ℝ - ⟪a, q1⟫_ℝ ≤ ⟪a', q2⟫_ℝ - ⟪a, q2⟫_ℝ := sub_le_sub_left (hq1_ge q2 hq2K) _
      _ = ⟪a' - a, q2⟫_ℝ := (inner_sub_left a' a q2).symm
      _ ≤ ‖a' - a‖ * ‖q2‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖a' - a‖ * B := mul_le_mul_of_nonneg_left (hqB q2 hq2K) (norm_nonneg _)
      _ = B * ‖a' - a‖ := mul_comm _ _
    have h2 : ⟪a, q1⟫_ℝ - ⟪a', q2⟫_ℝ ≤ B * ‖a' - a‖ := calc
      ⟪a, q1⟫_ℝ - ⟪a', q2⟫_ℝ ≤ ⟪a, q1⟫_ℝ - ⟪a', q1⟫_ℝ := sub_le_sub_left (hq2_ge q1 hq1K) _
      _ = ⟪a - a', q1⟫_ℝ := (inner_sub_left a a' q1).symm
      _ ≤ ‖a - a'‖ * ‖q1‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = ‖a' - a‖ * ‖q1‖ := by rw [norm_sub_rev]
      _ ≤ ‖a' - a‖ * B := mul_le_mul_of_nonneg_left (hqB q1 hq1K) (norm_nonneg _)
      _ = B * ‖a' - a‖ := mul_comm _ _
    have hdist : ‖a' - a‖ < ε / (B + 1) := by rwa [dist_eq_norm] at ha'
    have hlt : B * ‖a' - a‖ < ε := calc
      B * ‖a' - a‖ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hdist.le hB
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  simp_rw [cellOsc_eq_max_extr hK_ne hK_cpt, intervalIntegral_step_sub_eq]
  have hmin_m : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
      sInf ((fun q ↦ ⟪z.1, q⟫_ℝ) '' K)) := (hcont_min.comp continuous_fst).measurable
  have hmax_m : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
      sSup ((fun q ↦ ⟪z.1, q⟫_ℝ) '' K)) := (hcont_max.comp continuous_fst).measurable
  have hrep_m : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ ⟪z.1, p_rep⟫_ℝ) :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).measurable
  have hstar_m : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ ⟪z.1, pStar⟫_ℝ) :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).measurable
  have hind_m : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
      if ⟪z.1, pStar⟫_ℝ < z.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hstar_m measurable_snd) measurable_const measurable_const
  exact (((hmin_m.min measurable_snd).sub (hrep_m.min measurable_snd)).sub
      ((hmin_m.sub hrep_m).mul hind_m)).max
    (((hmax_m.min measurable_snd).sub (hrep_m.min measurable_snd)).sub
      ((hmax_m.sub hrep_m).mul hind_m))

private lemma measureReal_Ioc_le_abs_Ioi {ν : Measure ℝ} [IsProbabilityMeasure ν] (u v : ℝ) :
    ν.real (Set.Ioc u v) ≤ |(ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal| := by
  rcases le_or_gt v u with hvu | huv
  · rw [Set.Ioc_eq_empty (not_lt.mpr hvu), measureReal_empty]; exact abs_nonneg _
  · have hunion : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ by rcases le_or_gt r v with hr | hr; exacts [.inl ⟨h, hr⟩, .inr hr],
        fun h ↦ by rcases h with ⟨h1, _⟩ | h2; exacts [h1, huv.trans h2]⟩
    have hdisj : Disjoint (Set.Ioc u v) (Set.Ioi v) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hadd : ν.real (Set.Ioi u) = ν.real (Set.Ioc u v) + ν.real (Set.Ioi v) := by
      rw [hunion, measureReal_union hdisj measurableSet_Ioi]
    simp only [Measure.real] at hadd ⊢
    exact (by linarith : (ν (Set.Ioc u v)).toReal =
      (ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal) ▸ le_abs_self _

private lemma cellOsc_measure_upper_of_dense {K D : Set (EuclideanSpace ℝ (Fin m))}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    {p_rep pStar x : EuclideanSpace ℝ (Fin m)} {ρ abar muDens : ℝ}
    (hp_rep : p_rep ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ)
    (hmuDens : 0 ≤ muDens) (hx : ‖x‖ ≤ abar)
    (hD_dense : ∀ w ∈ K, ∃ u : ℕ → EuclideanSpace ℝ (Fin m), (∀ k, u k ∈ D) ∧
      Tendsto u atTop (𝓝 w))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdens : ∀ w ∈ D,
      |(ν (Set.Ioi ⟪x, w⟫_ℝ)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, w⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    ∫ r, cellOsc K p_rep pStar x r ∂ν ≤ muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ := by
  have hρ_nn : 0 ≤ ρ := (norm_nonneg (p_rep - p_rep)).trans (hρ p_rep hp_rep)
  have habar_nn : 0 ≤ abar := (norm_nonneg x).trans hx
  let uStar : ℝ := ⟪x, pStar⟫_ℝ
  have hIoc_w (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ K) :
      ν.real (Set.Ioc ⟪x, w⟫_ℝ uStar) ≤ muDens * |⟪x, w⟫_ℝ - uStar| := by
    rcases le_or_gt uStar ⟪x, w⟫_ℝ with hle | hlt
    · rw [Set.Ioc_eq_empty (not_lt.mpr hle), measureReal_empty]; positivity
    · obtain ⟨u, huD, hu_lim⟩ := hD_dense w hw
      have hu_in : Tendsto (fun k ↦ ⟪x, u k⟫_ℝ) atTop (𝓝 ⟪x, w⟫_ℝ) :=
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto).comp
          hu_lim
      let t : ℕ → ℝ := fun k ↦ ⟪x, w⟫_ℝ + (uStar - ⟪x, w⟫_ℝ) / (k + 2 : ℝ)
      have ht_bound (k : ℕ) : ν.real (Set.Ioc (t k) uStar) ≤ muDens * |⟪x, w⟫_ℝ - uStar| := by
        have hd : 0 < (uStar - ⟪x, w⟫_ℝ) / (k + 2 : ℝ) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        have hlt_k : ⟪x, w⟫_ℝ < t k := by dsimp only [t]; linarith
        have hev : ∀ᶠ j in atTop, ν.real (Set.Ioc (t k) uStar) ≤ muDens * |⟪x, u j⟫_ℝ - uStar| :=
          (hu_in.eventually (Iio_mem_nhds hlt_k)).mono fun j hj ↦
            (measureReal_mono (Set.Ioc_subset_Ioc_left hj.le)).trans
              ((measureReal_Ioc_le_abs_Ioi _ _).trans (hdens (u j) (huD j)))
        have hrhs : Tendsto (fun j ↦ muDens * |⟪x, u j⟫_ℝ - uStar|) atTop
            (𝓝 (muDens * |⟪x, w⟫_ℝ - uStar|)) :=
          ((hu_in.sub tendsto_const_nhds).abs).const_mul muDens
        exact ge_of_tendsto hrhs hev
      have ht_mono : Monotone (fun k ↦ Set.Ioc (t k) uStar) := fun a b hab ↦ by
        dsimp only [t]
        refine Set.Ioc_subset_Ioc_left (add_le_add le_rfl ?_)
        exact div_le_div_of_nonneg_left (sub_pos.mpr hlt).le
          (by positivity : (0 : ℝ) < (a : ℝ) + 2) (by gcongr)
      have ht_union : ⋃ k : ℕ, Set.Ioc (t k) uStar = Set.Ioc ⟪x, w⟫_ℝ uStar := by
        ext r; simp only [Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨lt_trans ?_ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hd : 0 < (uStar - ⟪x, w⟫_ℝ) / (k + 2 : ℝ) :=
            div_pos (sub_pos.mpr hlt) (by positivity)
          dsimp only [t]; linarith
        obtain ⟨k, hk⟩ := exists_nat_gt ((uStar - ⟪x, w⟫_ℝ) / (r - ⟪x, w⟫_ℝ))
        refine ⟨k, ?_, h2⟩
        have hdiv : (uStar - ⟪x, w⟫_ℝ) / (k + 2 : ℝ) < r - ⟪x, w⟫_ℝ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1' := (div_lt_iff₀ (sub_pos.mpr h1)).mp hk
          nlinarith [sub_pos.mpr h1]
        dsimp only [t]; linarith
      have htend : Tendsto (fun k ↦ ν.real (Set.Ioc (t k) uStar)) atTop
          (𝓝 (ν.real (Set.Ioc ⟪x, w⟫_ℝ uStar))) := by
        simp only [Measure.real]
        rw [← ht_union]
        exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
          (MeasureTheory.tendsto_measure_iUnion_atTop ht_mono)
      exact le_of_tendsto htend (Eventually.of_forall ht_bound)
  have hIoo_w (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ K) :
      ν.real (Set.Ioo uStar ⟪x, w⟫_ℝ) ≤ muDens * |⟪x, w⟫_ℝ - uStar| := by
    rcases le_or_gt ⟪x, w⟫_ℝ uStar with hle | hlt
    · rw [Set.Ioo_eq_empty (not_lt.mpr hle), measureReal_empty]; positivity
    · obtain ⟨u, huD, hu_lim⟩ := hD_dense w hw
      have hu_in : Tendsto (fun k ↦ ⟪x, u k⟫_ℝ) atTop (𝓝 ⟪x, w⟫_ℝ) :=
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto).comp
          hu_lim
      let s : ℕ → ℝ := fun k ↦ ⟪x, w⟫_ℝ - (⟪x, w⟫_ℝ - uStar) / (k + 2 : ℝ)
      have hs_bound (k : ℕ) : ν.real (Set.Ioc uStar (s k)) ≤ muDens * |⟪x, w⟫_ℝ - uStar| := by
        have hd : 0 < (⟪x, w⟫_ℝ - uStar) / (k + 2 : ℝ) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        have hlt_k : s k < ⟪x, w⟫_ℝ := by dsimp only [s]; linarith
        have hev : ∀ᶠ j in atTop, ν.real (Set.Ioc uStar (s k)) ≤ muDens * |⟪x, u j⟫_ℝ - uStar| :=
          (hu_in.eventually (Ioi_mem_nhds hlt_k)).mono fun j hj ↦
            (measureReal_mono (Set.Ioc_subset_Ioc_right hj.le)).trans
              ((measureReal_Ioc_le_abs_Ioi _ _).trans
                (by rw [abs_sub_comm]; exact hdens (u j) (huD j)))
        have hrhs : Tendsto (fun j ↦ muDens * |⟪x, u j⟫_ℝ - uStar|) atTop
            (𝓝 (muDens * |⟪x, w⟫_ℝ - uStar|)) :=
          ((hu_in.sub tendsto_const_nhds).abs).const_mul muDens
        exact ge_of_tendsto hrhs hev
      have hs_mono : Monotone (fun k ↦ Set.Ioc uStar (s k)) := fun a b hab ↦ by
        dsimp only [s]
        refine Set.Ioc_subset_Ioc_right (sub_le_sub le_rfl ?_)
        exact div_le_div_of_nonneg_left (sub_pos.mpr hlt).le
          (by positivity : (0 : ℝ) < (a : ℝ) + 2) (by gcongr)
      have hs_union : ⋃ k : ℕ, Set.Ioc uStar (s k) = Set.Ioo uStar ⟪x, w⟫_ℝ := by
        ext r; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
        refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt h2 ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hd : 0 < (⟪x, w⟫_ℝ - uStar) / (k + 2 : ℝ) :=
            div_pos (sub_pos.mpr hlt) (by positivity)
          dsimp only [s]; linarith
        obtain ⟨k, hk⟩ := exists_nat_gt ((⟪x, w⟫_ℝ - uStar) / (⟪x, w⟫_ℝ - r))
        refine ⟨k, h1, ?_⟩
        have hdiv : (⟪x, w⟫_ℝ - uStar) / (k + 2 : ℝ) < ⟪x, w⟫_ℝ - r := by
          rw [div_lt_iff₀ (by positivity)]
          have h2' := (div_lt_iff₀ (sub_pos.mpr h2)).mp hk
          nlinarith [sub_pos.mpr h2]
        dsimp only [s]; linarith
      have htend : Tendsto (fun k ↦ ν.real (Set.Ioc uStar (s k))) atTop
          (𝓝 (ν.real (Set.Ioo uStar ⟪x, w⟫_ℝ))) := by
        simp only [Measure.real]
        rw [← hs_union]
        exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
          (MeasureTheory.tendsto_measure_iUnion_atTop hs_mono)
      exact le_of_tendsto htend (Eventually.of_forall hs_bound)
  let E : Set ℝ :=
    if ⟪x, p_rep⟫_ℝ ≤ uStar then Set.Ioc ⟪x, p_rep⟫_ℝ uStar else Set.Ioo uStar ⟪x, p_rep⟫_ℝ
  have hE_meas : MeasurableSet E := by
    dsimp only [E]; split_ifs
    · exact measurableSet_Ioc
    · exact measurableSet_Ioo
  have hE_prob : ν.real E ≤ muDens * abar * ‖p_rep - pStar‖ := by
    have hinner : |⟪x, p_rep⟫_ℝ - uStar| ≤ abar * ‖p_rep - pStar‖ := by
      rw [show ⟪x, p_rep⟫_ℝ - uStar = ⟪x, p_rep - pStar⟫_ℝ from
        (inner_sub_right x p_rep pStar).symm]
      exact (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hE_le : ν.real E ≤ muDens * |⟪x, p_rep⟫_ℝ - uStar| := by
      dsimp only [E]; split_ifs
      · exact hIoc_w p_rep hp_rep
      · exact hIoo_w p_rep hp_rep
    exact hE_le.trans ((mul_le_mul_of_nonneg_left hinner hmuDens).trans_eq (by ring))
  have hcell_int : Integrable (fun r ↦ cellOsc K p_rep pStar x r) ν :=
    Integrable.of_bound
      ((measurable_cellOsc hK_ne hK_cpt p_rep pStar).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (abar * ρ) (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (cellOsc_nonneg hp_rep hρ)]
        exact cellOsc_le hp_rep hρ hx)
  have hpt_cell (r : ℝ) : cellOsc K p_rep pStar x r ≤ E.indicator (fun _ ↦ abar * ρ) r := by
    by_cases hrE : r ∈ E
    · rw [Set.indicator_of_mem hrE]
      exact cellOsc_le hp_rep hρ hx
    · rw [Set.indicator_of_notMem hrE, cellOsc_def]
      refine csSup_le (hK_ne.image _) fun _ ⟨q, _, h⟩ ↦ ?_
      rw [← h]; dsimp only
      rw [intervalIntegral_step_sub_eq]
      dsimp only [E] at hrE
      rcases le_or_gt r uStar with hru | hur
      · have hrep_ge : r ≤ ⟪x, p_rep⟫_ℝ := by
          split_ifs at hrE with hle
          · simp only [Set.mem_Ioc, not_and, not_le] at hrE
            by_contra! hlt
            exact absurd (hrE hlt) (not_lt.mpr hru)
          · linarith [not_le.mp hle]
        simp only [show ¬ (⟪x, pStar⟫_ℝ < r) from not_lt.mpr hru, ↓reduceIte, mul_zero, sub_zero,
          min_eq_right hrep_ge]
        linarith [min_le_right ⟪x, q⟫_ℝ r]
      · have hrep_le : ⟪x, p_rep⟫_ℝ ≤ r := by
          split_ifs at hrE with hle
          · linarith [hle]
          · simp only [Set.mem_Ioo, not_and, not_lt] at hrE
            exact hrE hur
        simp only [show ⟪x, pStar⟫_ℝ < r from hur, ↓reduceIte, mul_one, min_eq_left hrep_le]
        linarith [min_le_left ⟪x, q⟫_ℝ r]
  have hint := (integral_mono hcell_int ((integrable_const (abar * ρ)).indicator hE_meas)
    hpt_cell).trans_eq (by rw [integral_indicator_const _ hE_meas, smul_eq_mul])
  exact hint.trans ((mul_le_mul_of_nonneg_right hE_prob (mul_nonneg habar_nn hρ_nn)).trans_eq
    (by ring))

/-- **Single-distribution Lemma A.8(1) for compact active cells `K ⊆ omegaP d_under rbar`**:
if `ν` satisfies the upper survival-growth bound on `omegaP d_under rbar`, then
`∫ r, cellOsc K p_rep pStar x r ∂ν ≤ muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ`. -/
theorem cellOsc_measure_upper {K : Set (EuclideanSpace ℝ (Fin m))}
    {d_under rbar ρ abar muDens : ℝ} {p_rep pStar x : EuclideanSpace ℝ (Fin m)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sub : K ⊆ omegaP d_under rbar)
    (hp_rep : p_rep ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ)
    (hmuDens : 0 ≤ muDens) (hx : ‖x‖ ≤ abar)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdens : ∀ w ∈ omegaP d_under rbar,
      |(ν (Set.Ioi ⟪x, w⟫_ℝ)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, w⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    ∫ r, cellOsc K p_rep pStar x r ∂ν ≤ muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ :=
  cellOsc_measure_upper_of_dense hK_ne hK_cpt hp_rep hρ hmuDens hx
    (fun w hw ↦ ⟨fun _ ↦ w, fun _ ↦ hw, tendsto_const_nhds⟩) fun w hw ↦ hdens w (hK_sub hw)

/-- **Cycle-averaged Lemma A.8(1) for compact active cells `K ⊆ omegaP d_under rbar`**:
under the regenerative cycle assumptions of `prop_Q2_quadratic_sandwich`, the cycle-averaged
expected cell oscillation satisfies
`(1 / E[τ]) * E[∑_{i=1}^τ cellOsc K p_rep pStar (a_i) (r_i)] ≤
muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ`. -/
theorem cellOsc_cycle_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Set (EuclideanSpace ℝ (Fin m))}
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (hτ_pos : 0 < ∫ ω, (τ ω : ℝ) ∂μ)
    (ha : ∀ i ∈ Finset.Icc 1 T, AEMeasurable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, AEMeasurable (r i) μ)
    (ha_ind : ∀ i ∈ Finset.Icc 1 T, IndepFun τ (a i) μ)
    {d_under rbar ρ abar muDens : ℝ} {p_rep pStar : EuclideanSpace ℝ (Fin m)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sub : K ⊆ omegaP d_under rbar)
    (hp_rep : p_rep ∈ K) (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ)
    (hmuDens : 0 ≤ muDens)
    (ha_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ abar)
    (hdens : ∀ i ∈ Finset.Icc 1 T, μ {ω | i ≤ τ ω} ≠ 0 →
      ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map (a i)),
        |((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (r i) (a i) μ[|{ω | i ≤ τ ω}] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    (1 / ∫ ω, (τ ω : ℝ) ∂μ) *
        ∫ ω, (∑ i ∈ Finset.Icc 1 (τ ω), cellOsc K p_rep pStar (a i ω) (r i ω)) ∂μ ≤
      muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense K
  let D : Set (EuclideanSpace ℝ (Fin m)) := Subtype.val '' s
  have hD_cnt : D.Countable := hs_cnt.image _
  have hD_sub : D ⊆ omegaP d_under rbar := fun _ ⟨y, _, hy⟩ ↦ hy ▸ hK_sub y.2
  have hD_seq : ∀ w ∈ K, ∃ u : ℕ → EuclideanSpace ℝ (Fin m), (∀ k, u k ∈ D) ∧
      Tendsto u atTop (𝓝 w) := fun w hw ↦ by
    have hmem : (⟨w, hw⟩ : K) ∈ closure s := hs_dense ⟨w, hw⟩
    obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    exact ⟨fun k ↦ (v k).1, fun k ↦ ⟨v k, hv_mem k, rfl⟩,
      continuous_subtype_val.continuousAt.tendsto.comp hv_lim⟩
  have hf_meas := measurable_cellOsc hK_ne hK_cpt p_rep pStar
  have hf_int (i) (hi : i ∈ Finset.Icc 1 T) :
      Integrable (fun ω ↦ cellOsc K p_rep pStar (a i ω) (r i ω)) μ :=
    Integrable.of_bound
      (hf_meas.comp_aemeasurable ((ha i hi).prodMk (hr i hi))).aestronglyMeasurable (abar * ρ)
      ((ha_bdd i hi).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (cellOsc_nonneg hp_rep hρ)]
        exact cellOsc_le hp_rep hρ hω)
  have hsum_eq := integral_cycleSum_eq T hτ_meas hτ_le
    (fun i ω ↦ cellOsc K p_rep pStar (a i ω) (r i ω)) hf_int
  let C : ℝ := muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ
  have hterm (i) (hi : i ∈ Finset.Icc 1 T) :
      ∫ ω in {ω | i ≤ τ ω}, cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ ≤
        (μ {ω | i ≤ τ ω}).toReal * C := by
    let S : Set Ω := {ω | i ≤ τ ω}
    by_cases hSi : μ S = 0
    · simp [S, hSi]
    · have : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hSi
      have hmap_eq := cond_map_eq_of_indepFun (ha i hi) hτ_meas (ha_ind i hi) i hSi
      have ha' := (ha i hi).mono_ac (@cond_absolutelyContinuous Ω _ μ S)
      have hr' := (hr i hi).mono_ac (@cond_absolutelyContinuous Ω _ μ S)
      have hbdd_S : ∀ᵐ ω ∂μ[|S], ‖a i ω‖ ≤ abar :=
        ae_iff.mpr ((@cond_absolutelyContinuous Ω _ μ S) (ae_iff.mp (ha_bdd i hi)))
      have hbdd_map : ∀ᵐ x ∂(μ[|S].map (a i)), ‖x‖ ≤ abar :=
        (ae_map_iff ha' (isClosed_le continuous_norm continuous_const).measurableSet).mpr hbdd_S
      have hdens_D : ∀ᵐ x ∂(μ[|S].map (a i)), ∀ w ∈ D,
          |((condDistrib (r i) (a i) μ[|S] x) (Set.Ioi ⟪x, w⟫_ℝ)).toReal -
            ((condDistrib (r i) (a i) μ[|S] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
            muDens * |⟪x, w⟫_ℝ - ⟪x, pStar⟫_ℝ| :=
        (ae_ball_iff hD_cnt).mpr fun w hw ↦ hmap_eq ▸ hdens i hi hSi w (hD_sub hw)
      have hf_int_S : Integrable (fun ω ↦ cellOsc K p_rep pStar (a i ω) (r i ω)) μ[|S] :=
        Integrable.of_bound
          (hf_meas.comp_aemeasurable (ha'.prodMk hr')).aestronglyMeasurable (abar * ρ)
          (hbdd_S.mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (cellOsc_nonneg hp_rep hρ)]
            exact cellOsc_le hp_rep hρ hω)
      have hcomp_eq : ∫ ω, cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ[|S] =
          ∫ x, ∫ y, cellOsc K p_rep pStar x y ∂(condDistrib (r i) (a i) μ[|S] x)
            ∂(μ[|S].map (a i)) := by
        rw [← integral_map (ha'.prodMk hr') hf_meas.aestronglyMeasurable,
          ← compProd_map_condDistrib ha' hr', Measure.integral_compProd
            (by rwa [compProd_map_condDistrib ha' hr',
              integrable_map_measure hf_meas.aestronglyMeasurable (ha'.prodMk hr')])]
      have hcond_int := ((integrable_map_measure hf_meas.aestronglyMeasurable
        (ha'.prodMk hr')).mpr hf_int_S).integral_condDistrib_map ha' hr'
      have hS_le : ∫ ω, cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ[|S] ≤ C := by
        rw [hcomp_eq]
        exact (integral_mono_ae hcond_int (integrable_const C)
          ((hbdd_map.and hdens_D).mono fun x ⟨hx, hxd⟩ ↦
            cellOsc_measure_upper_of_dense hK_ne hK_cpt hp_rep hρ hmuDens hx hD_seq hxd)
        ).trans_eq (by simp)
      rw [show ∫ ω in S, cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ =
          (μ S).toReal * ∫ ω, cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ[|S] by
        rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hSi, measure_ne_top μ S⟩),
          one_mul]]
      exact mul_le_mul_of_nonneg_left hS_le ENNReal.toReal_nonneg
  have hτ_sum := integral_tau_eq_sum_measureReal hτ_meas hτ_le
  have hhi := mul_le_mul_of_nonneg_left (show ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω),
      cellOsc K p_rep pStar (a i ω) (r i ω) ∂μ ≤ (∫ ω, (τ ω : ℝ) ∂μ) * C by
    rw [hτ_sum, sum_mul, hsum_eq]; exact sum_le_sum fun i hi ↦ hterm i hi)
    (by positivity : 0 ≤ 1 / ∫ ω, (τ ω : ℝ) ∂μ)
  rwa [← mul_assoc, one_div_mul_cancel hτ_pos.ne', one_mul] at hhi

end CompactCellOscillation

end Papers.arxiv_2209_08657

end
