module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Probability-Generating Function Boundary Calculus and Nonnegative Laplace Transform

This file develops the boundary calculus and order-isomorphism properties for probability-generating
functions on `[0, 1]`, together with the Laplace transform `t ↦ ∫ x, exp (-(t * x)) ∂ν` and
Laplace determinacy for measures supported on `[0, ∞)`.

## Main declarations

* `Papers.arxiv_2209_08872.hasDerivWithinAt_pgf_Iic_one`,
  `Papers.arxiv_2209_08872.tendsto_pgf_quadratic_remainder_nhdsLT_one`,
  `Papers.arxiv_2209_08872.strictConvexOn_pgf_Icc`, `Papers.arxiv_2209_08872.pgfOrderIso`:
  boundary differentiability, second-order Taylor asymptotics at `1`, strict monotonicity and strict
  convexity on `[0, 1]`, and the resulting order isomorphism for probability-generating functions
  with mean greater than `1`.
* `Papers.arxiv_2209_08872.nonnegLaplace`, `Papers.arxiv_2209_08872.eq_of_nonnegLaplace_eq`:
  the Laplace transform `t ↦ ∫ x, exp (-(t * x)) ∂ν` of a measure supported on `[0, ∞)`, its
  regularity, derivative at `0` and on `(0, ∞)`, limit at `+∞`, and Laplace determinacy.

## Source correspondence

* `main.tex`, lines 41–59 (`\label{equation}`): probability
  generating function `φ(x) = E[x^N]` and `b = φ'(1)`.
* `main.tex`, lines 129–158 (`\label{init}`, `\label{init2}`):
  Laplace transform `g(t) = E[e^{-tY}]`, initial derivative at `0`, limit at `+∞`, and Laplace
  uniqueness on `[0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Probability-generating function boundary calculus and order isomorphism -/

section PGF

/-- The probability-generating function of a finite measure on `ℕ` is continuous on `[-1, 1]`. -/
theorem continuousOn_pgf_Icc (κ : Measure ℕ) [IsFiniteMeasure κ] :
    ContinuousOn (TauCeti.Probability.pgf id κ) (Icc (-1) 1) := by
  have hdom : ContinuousOn (fun t : ℝ ↦ ∫ n : ℕ, t ^ n ∂κ) (Icc (-1) 1) :=
    continuousOn_of_dominated (bound := fun _ : ℕ ↦ (1 : ℝ)) (fun _ _ ↦ by fun_prop)
      (fun t ht ↦ Eventually.of_forall fun n ↦ by
        simpa only [Real.norm_eq_abs, abs_pow] using
          pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun n ↦ (continuous_pow n).continuousOn)
  exact hdom.congr fun t _ ↦ TauCeti.Probability.pgf_def id κ t

/-- Nonnegativity of `pgf id κ t` for `t ∈ [0, 1]`. -/
theorem pgf_nonneg_of_mem_Icc (κ : Measure ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ TauCeti.Probability.pgf id κ t := by
  rw [TauCeti.Probability.pgf_def]
  exact integral_nonneg fun n ↦ pow_nonneg ht.1 n

/-- Under a finite first moment, the probability-generating function of a finite measure on `ℕ`
has left derivative equal to the first moment on `(-∞, 1]` at `1`. -/
theorem hasDerivWithinAt_pgf_Iic_one {κ : Measure ℕ} [IsFiniteMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) :
    HasDerivWithinAt (TauCeti.Probability.pgf id κ) (∫ n : ℕ, (n : ℝ) ∂κ) (Iic 1) 1 := by
  have hdesc : Integrable (fun n : ℕ ↦ (n.descFactorial 1 : ℝ)) κ := by
    simpa only [Nat.descFactorial_one] using hN1
  have hlim : Tendsto (deriv (TauCeti.Probability.pgf id κ)) (𝓝[<] 1)
      (𝓝 (∫ n : ℕ, (n : ℝ) ∂κ)) := by
    simpa only [iteratedDeriv_one, Nat.descFactorial_one] using
      TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one hdesc
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (TauCeti.Probability.analyticOnNhd_pgf κ).differentiableOn
    ((continuousOn_pgf_Icc κ 1 ⟨by norm_num, le_rfl⟩).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT (by norm_num)) hlim

/-- Under a finite first moment, the probability-generating function of a finite measure on `ℕ`
has strict left derivative equal to the first moment on `(-∞, 1)` at `1`. -/
theorem hasDerivWithinAt_pgf_Iio_one {κ : Measure ℕ} [IsFiniteMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) :
    HasDerivWithinAt (TauCeti.Probability.pgf id κ) (∫ n : ℕ, (n : ℝ) ∂κ) (Iio 1) 1 :=
  hasDerivWithinAt_Iio_iff_Iic.mpr (hasDerivWithinAt_pgf_Iic_one hN1)

private lemma sub_one_sq_mul_double_geom_sum (n : ℕ) (x : ℝ) :
    x ^ n - 1 - (n : ℝ) * (x - 1) =
      (1 - x) ^ 2 * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, x ^ j := by
  have hgeom : ∀ k : ℕ, (1 - x) * ∑ j ∈ Finset.range k, x ^ j = 1 - x ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ, Nat.cast_succ]
    have hstep : (1 - x) ^ 2 * ∑ j ∈ Finset.range n, x ^ j = (1 - x) * (1 - x ^ n) := by
      rw [sq, mul_assoc, hgeom n]
    rw [hstep]; ring

private lemma double_geom_sum_one (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, (1 : ℝ) ^ j) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
    ring

private lemma integrable_natCast_of_integrable_sq {κ : Measure ℕ} [IsFiniteMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) κ := by
  refine (hN2.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
    (Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith

/-- Under a finite second moment, the quadratic Taylor remainder of the probability-generating
function at `1` from the left converges to half the second factorial moment. -/
theorem tendsto_pgf_quadratic_remainder_nhdsLT_one {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) :
    Tendsto
      (fun x : ℝ ↦
        (TauCeti.Probability.pgf id κ x - 1 - (∫ n : ℕ, (n : ℝ) ∂κ) * (x - 1)) / (1 - x) ^ 2)
      (𝓝[<] 1) (𝓝 ((∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / 2)) := by
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ := integrable_natCast_of_integrable_sq hN2
  have hNdesc : Integrable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / 2) κ :=
    ((hN2.sub hN1).congr (Eventually.of_forall fun n ↦ by simp only [Pi.sub_apply]; ring)).div_const
      2
  let q : ℕ → ℝ → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, x ^ j
  have hq_bound : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → ∀ n : ℕ,
      ‖q n x‖ ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := fun hx n ↦ by
    have hnonneg : 0 ≤ q n _ :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg hx.1.le j
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← double_geom_sum_one n]
    exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa only [one_pow] using pow_le_one₀ hx.1.le hx.2.le
  have hlim : Tendsto (fun x : ℝ ↦ ∫ n : ℕ, q n x ∂κ) (𝓝[<] 1)
      (𝓝 (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / 2 ∂κ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / 2)
      (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) ?_ hNdesc ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact Eventually.of_forall (hq_bound hx)
    · refine Eventually.of_forall fun n ↦ ?_
      have hcont : Continuous (q n) := by fun_prop
      simpa only [q, double_geom_sum_one n] using
        (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  rw [← integral_div]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  have hp : Integrable (fun n : ℕ ↦ x ^ n) κ := by
    simpa only [id_eq] using
      TauCeti.Probability.integrable_pow_of_abs_le_one (μ := κ) aemeasurable_id hx_abs
  have hsub1 : ∫ n : ℕ, (x ^ n - 1) ∂κ = TauCeti.Probability.pgf id κ x - 1 := by
    simpa [TauCeti.Probability.pgf_def] using integral_sub hp (integrable_const (1 : ℝ))
  have hsub2 : ∫ n : ℕ, (x ^ n - 1 - (n : ℝ) * (x - 1)) ∂κ =
      (∫ n : ℕ, (x ^ n - 1) ∂κ) - (∫ n : ℕ, (n : ℝ) ∂κ) * (x - 1) := by
    simpa only [integral_mul_const] using
      integral_sub (f := fun n : ℕ ↦ x ^ n - 1) (g := fun n : ℕ ↦ (n : ℝ) * (x - 1))
        (hp.sub (integrable_const (1 : ℝ))) (hN1.mul_const (x - 1))
  have hnum : TauCeti.Probability.pgf id κ x - 1 - (∫ n : ℕ, (n : ℝ) ∂κ) * (x - 1) =
      (1 - x) ^ 2 * ∫ n : ℕ, q n x ∂κ := by
    rw [← hsub1, ← hsub2, ← integral_const_mul]
    congr 1; ext n; exact sub_one_sq_mul_double_geom_sum n x
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hx.2.ne'))]

section SupercriticalPGF

variable {κ : Measure ℕ} [IsProbabilityMeasure κ]

/-- A probability measure on `ℕ` whose expectation exceeds `1` assigns positive mass to at least
one natural number `n ≥ 2`. -/
theorem exists_two_le_measure_singleton_ne_zero
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) :
    ∃ n ≥ 2, κ {n} ≠ 0 := by
  by_contra! hzero
  have hnull : κ {n : ℕ | ¬ (n : ℝ) ≤ 1} = 0 := by
    have hsub : {n : ℕ | ¬ (n : ℝ) ≤ 1} ⊆ ⋃ n : {k : ℕ // 2 ≤ k}, ({(n : ℕ)} : Set ℕ) := by
      intro n hn
      change ¬ (n : ℝ) ≤ 1 at hn; push Not at hn
      exact mem_iUnion.mpr ⟨⟨n, by
        exact_mod_cast Int.lt_iff_add_one_le.mp (by exact_mod_cast hn : (1 : ℤ) < n)⟩, rfl⟩
    exact measure_mono_null hsub (measure_iUnion_null fun ⟨n, hn2⟩ ↦ hzero n hn2)
  have hle : ∫ n : ℕ, (n : ℝ) ∂κ ≤ ∫ _ : ℕ, (1 : ℝ) ∂κ :=
    integral_mono_ae hN1 (integrable_const 1) (ae_iff.mpr hnull)
  simp at hle; linarith

/-- If a probability measure on `ℕ` has finite expectation greater than `1`, its
probability-generating function is strictly monotone on `[0, 1]`. -/
theorem strictMonoOn_pgf_Icc
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) :
    StrictMonoOn (TauCeti.Probability.pgf id κ) (Icc 0 1) := by
  obtain ⟨m, hm2, hm_ne⟩ := exists_two_le_measure_singleton_ne_zero hN1 hb
  have hm_pos : 0 < κ.real {m} := ENNReal.toReal_pos hm_ne (measure_ne_top κ {m})
  intro x hx y hy hxy
  have hsum := (TauCeti.Probability.hasSum_pgf κ (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)).sub
    (TauCeti.Probability.hasSum_pgf κ (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ κ.real {n} * y ^ n - κ.real {n} * x ^ n := fun n ↦ by
    rw [← mul_sub]
    exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hxy.le n))
  have hm_diff_pos : 0 < κ.real {m} * y ^ m - κ.real {m} * x ^ m := by
    rw [← mul_sub]; exact mul_pos hm_pos (sub_pos.mpr (pow_lt_pow_left₀ hxy hx.1 (by omega)))
  have hle : κ.real {m} * y ^ m - κ.real {m} * x ^ m ≤
      TauCeti.Probability.pgf id κ y - TauCeti.Probability.pgf id κ x :=
    le_hasSum hsum m (fun n _ ↦ hterm_nonneg n)
  linarith

/-- If a probability measure on `ℕ` has finite expectation greater than `1`, its
probability-generating function is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_pgf_Icc
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) :
    StrictConvexOn ℝ (Icc 0 1) (TauCeti.Probability.pgf id κ) := by
  obtain ⟨m, hm2, hm_ne⟩ := exists_two_le_measure_singleton_ne_zero hN1 hb
  have hm_pos : 0 < κ.real {m} := ENNReal.toReal_pos hm_ne (measure_ne_top κ {m})
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb_pos hab ↦ ?_⟩
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha.le hb_pos.le hab
  have hsum := (((TauCeti.Probability.hasSum_pgf κ
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)).mul_left a).add
    ((TauCeti.Probability.hasSum_pgf κ
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)).mul_left b)).sub
    (TauCeti.Probability.hasSum_pgf κ (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩))
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ a * (κ.real {n} * x ^ n) + b * (κ.real {n} * y ^ n) -
        κ.real {n} * (a * x + b * y) ^ n := fun n ↦ by
    have hconv := (convexOn_pow (𝕜 := ℝ) n).2 hx.1 hy.1 ha.le hb_pos.le hab
    simp only [smul_eq_mul] at hconv
    have hrew : a * (κ.real {n} * x ^ n) + b * (κ.real {n} * y ^ n) -
        κ.real {n} * (a * x + b * y) ^ n =
        κ.real {n} * (a * x ^ n + b * y ^ n - (a * x + b * y) ^ n) := by ring
    rw [hrew]; exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr hconv)
  have hm_strict := (strictConvexOn_pow hm2).2 hx.1 hy.1 hxy ha hb_pos hab
  simp only [smul_eq_mul] at hm_strict
  have hm_diff_pos :
      0 < a * (κ.real {m} * x ^ m) + b * (κ.real {m} * y ^ m) -
        κ.real {m} * (a * x + b * y) ^ m := by
    have hrew : a * (κ.real {m} * x ^ m) + b * (κ.real {m} * y ^ m) -
        κ.real {m} * (a * x + b * y) ^ m =
        κ.real {m} * (a * x ^ m + b * y ^ m - (a * x + b * y) ^ m) := by ring
    rw [hrew]; exact mul_pos hm_pos (sub_pos.mpr hm_strict)
  have hle := le_hasSum hsum m (fun n _ ↦ hterm_nonneg n)
  simp only [smul_eq_mul] at hle ⊢; linarith

variable (κ) in
/-- The order isomorphism `[0, 1] ≃o [φ(0), 1]` induced by the probability-generating function `φ`
of a probability law `κ` on `ℕ` whose expectation exceeds `1`. -/
def pgfOrderIso (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) :
    Icc (0 : ℝ) 1 ≃o Icc (TauCeti.Probability.pgf id κ 0) 1 := by
  have hmono := strictMonoOn_pgf_Icc hN1 hb
  have hcont : ContinuousOn (TauCeti.Probability.pgf id κ) (Icc 0 1) :=
    (continuousOn_pgf_Icc κ).mono (Icc_subset_Icc (by norm_num) le_rfl)
  have himg : TauCeti.Probability.pgf id κ '' Icc 0 1 = Icc (TauCeti.Probability.pgf id κ 0) 1 := by
    simpa using hcont.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn
  exact (hmono.orderIso (TauCeti.Probability.pgf id κ) (Icc 0 1)).trans (orderIsoOfEq _ _ himg)

variable (κ) in
@[simp]
theorem pgfOrderIso_apply_coe (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) (x : Icc (0 : ℝ) 1) :
    ((pgfOrderIso κ hN1 hb x : Icc (TauCeti.Probability.pgf id κ 0) 1) : ℝ) =
      TauCeti.Probability.pgf id κ x := by
  unfold pgfOrderIso; simp; rfl

variable (κ) in
@[simp]
theorem pgf_pgfOrderIso_symm (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ)
    (hb : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) (y : Icc (TauCeti.Probability.pgf id κ 0) 1) :
    TauCeti.Probability.pgf id κ ((pgfOrderIso κ hN1 hb).symm y) = y := by
  simpa only [pgfOrderIso_apply_coe] using
    congrArg Subtype.val ((pgfOrderIso κ hN1 hb).apply_symm_apply y)

end SupercriticalPGF

end PGF

/-! ### Nonnegative Laplace transform -/

section NonnegLaplace

/-- The Laplace transform `t ↦ ∫ x, exp (-(t * x)) ∂ν` of a measure `ν` on `ℝ`. -/
def nonnegLaplace (ν : Measure ℝ) (t : ℝ) : ℝ := ∫ x, Real.exp (-(t * x)) ∂ν

/-- Defining integral formula for `nonnegLaplace`. -/
theorem nonnegLaplace_def (ν : Measure ℝ) (t : ℝ) :
    nonnegLaplace ν t = ∫ x, Real.exp (-(t * x)) ∂ν := (rfl)

private lemma nonnegLaplace_eq_mgf (ν : Measure ℝ) :
    nonnegLaplace ν = mgf (fun x : ℝ ↦ -x) ν := by ext; simp [nonnegLaplace_def, mgf]

@[simp, grind =]
theorem nonnegLaplace_zero (ν : Measure ℝ) : nonnegLaplace ν 0 = ν.real univ := by
  rw [nonnegLaplace_eq_mgf, mgf_zero']

@[simp, grind =]
theorem nonnegLaplace_zero_measure (t : ℝ) : nonnegLaplace (0 : Measure ℝ) t = 0 := by
  simp [nonnegLaplace_def]

@[simp, grind =]
theorem nonnegLaplace_dirac (x t : ℝ) :
    nonnegLaplace (Measure.dirac x) t = Real.exp (-(t * x)) := by
  rw [nonnegLaplace_eq_mgf, mgf_dirac', mul_neg]

/-- Additivity of `nonnegLaplace` in the measure argument when the exponential integrand is
integrable under both measures. -/
theorem nonnegLaplace_add {μ ν : Measure ℝ} {t : ℝ}
    (hμ : Integrable (fun x : ℝ ↦ Real.exp (-(t * x))) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.exp (-(t * x))) ν) :
    nonnegLaplace (μ + ν) t = nonnegLaplace μ t + nonnegLaplace ν t := by
  simp only [nonnegLaplace_eq_mgf]
  exact mgf_add_measure (by simpa [integrableExpSet, mul_neg] using hμ)
    (by simpa [integrableExpSet, mul_neg] using hν)

/-- Scaling a measure by `c : ℝ≥0∞` multiplies `nonnegLaplace` by `c.toReal`. -/
theorem nonnegLaplace_smul (c : ℝ≥0∞) (ν : Measure ℝ) (t : ℝ) :
    nonnegLaplace (c • ν) t = c.toReal * nonnegLaplace ν t := by
  simp only [nonnegLaplace_eq_mgf, mgf_smul_measure]

/-- Left multiplication on `ℝ` acts contravariantly on `nonnegLaplace`. -/
theorem nonnegLaplace_map_mul_left (ν : Measure ℝ) (c t : ℝ) :
    nonnegLaplace (ν.map (c * ·)) t = nonnegLaplace ν (c * t) := by
  rw [nonnegLaplace_def, nonnegLaplace_def,
    integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
  congr 1; ext x; ring_nf

/-- Pointwise nonnegativity of the Laplace transform. -/
theorem nonnegLaplace_nonneg (ν : Measure ℝ) (t : ℝ) : 0 ≤ nonnegLaplace ν t :=
  integral_nonneg fun x ↦ Real.exp_nonneg (-(t * x))

/-- Strong measurability of `nonnegLaplace ν` for any s-finite measure `ν`. -/
@[fun_prop]
theorem stronglyMeasurable_nonnegLaplace (ν : Measure ℝ) [SFinite ν] :
    StronglyMeasurable (nonnegLaplace ν) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 * p.2))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 * p.2))).stronglyMeasurable
  exact hm.integral_prod_right'

private lemma ae_nonneg_of_Iio_zero {ν : Measure ℝ} (hν : ν (Iio 0) = 0) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rwa [hset]

section FiniteSupportedIci

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- For a finite measure vanishing on `(-∞, 0)`, the Laplace kernel `x ↦ exp (-(t * x))` is
integrable for every `t ≥ 0`. -/
theorem integrable_exp_neg_mul_of_Iio_zero (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.exp (-(t * x))) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht hx)

/-- For a finite measure vanishing on `(-∞, 0)` and `t ≥ 0`, `nonnegLaplace ν t` is at most the
total mass of `ν`. -/
theorem nonnegLaplace_le_univ (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    nonnegLaplace ν t ≤ ν.real univ := by
  have hle : (fun x : ℝ ↦ Real.exp (-(t * x))) ≤ᵐ[ν] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))
  simpa [nonnegLaplace_def] using
    integral_mono_ae (integrable_exp_neg_mul_of_Iio_zero hν ht) (integrable_const 1) hle

/-- For a finite measure vanishing on `(-∞, 0)`, `nonnegLaplace ν` is antitone on `[0, ∞)`. -/
theorem antitoneOn_nonnegLaplace (hν : ν (Iio 0) = 0) :
    AntitoneOn (nonnegLaplace ν) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  refine integral_mono_ae (integrable_exp_neg_mul_of_Iio_zero hν ht₂)
    (integrable_exp_neg_mul_of_Iio_zero hν ht₁) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h12 hx))

/-- For a finite measure vanishing on `(-∞, 0)`, `nonnegLaplace ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_nonnegLaplace (hν : ν (Iio 0) = 0) :
    ContinuousOn (nonnegLaplace ν) (Ici 0) := by
  have hdom : ContinuousOn (fun t : ℝ ↦ ∫ x, Real.exp (-(t * x)) ∂ν) (Ici 0) :=
    continuousOn_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ by fun_prop)
      (fun t ht ↦ by
        filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg ht hx))
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun x ↦
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t * x))).continuousOn)
  exact hdom.congr fun t _ ↦ nonnegLaplace_def ν t

private lemma mem_interior_integrableExpSet_neg_of_Iio_zero (hν : ν (Iio 0) = 0)
    {t : ℝ} (ht : 0 < t) : t ∈ interior (integrableExpSet (fun x : ℝ ↦ -x) ν) := by
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ ↦ -x) ν := fun s hs ↦ by
    simpa only [integrableExpSet, mem_ofPred_eq, mul_neg] using
      integrable_exp_neg_mul_of_Iio_zero hν hs.le
  exact interior_mono hsub (by rwa [interior_Ioi])

/-- On `(0, ∞)`, `nonnegLaplace ν` is differentiable with derivative
`∫ x, -x * exp (-(t * x)) ∂ν`. -/
theorem hasDerivAt_nonnegLaplace_Ioi (hν : ν (Iio 0) = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (nonnegLaplace ν) (∫ x, -x * Real.exp (-(t * x)) ∂ν) t := by
  rw [nonnegLaplace_eq_mgf]
  simpa only [mul_neg] using hasDerivAt_mgf (mem_interior_integrableExpSet_neg_of_Iio_zero hν ht)

/-- For a finite measure vanishing on `(-∞, 0)`, `nonnegLaplace ν` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_nonnegLaplace_Ioi (hν : ν (Iio 0) = 0) :
    DifferentiableOn ℝ (nonnegLaplace ν) (Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_nonnegLaplace_Ioi hν ht).differentiableAt.differentiableWithinAt

/-- For a finite measure vanishing on `(-∞, 0)`, `deriv (nonnegLaplace ν)` is continuous on
`(0, ∞)`. -/
theorem continuousOn_deriv_nonnegLaplace_Ioi (hν : ν (Iio 0) = 0) :
    ContinuousOn (deriv (nonnegLaplace ν)) (Ioi 0) := by
  rw [nonnegLaplace_eq_mgf, ← iteratedDeriv_one]
  exact (analyticOnNhd_iteratedDeriv_mgf 1).continuousOn.mono fun _ ht ↦
    mem_interior_integrableExpSet_neg_of_Iio_zero hν ht

/-- As `t → +∞`, `nonnegLaplace ν t` converges to the atom mass `ν.real {0}` at zero. -/
theorem tendsto_nonnegLaplace_atTop (hν : ν (Iio 0) = 0) :
    Tendsto (nonnegLaplace ν) atTop (𝓝 (ν.real {0})) := by
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x, Real.exp (-(t * x)) ∂ν) atTop
      (𝓝 (∫ x, (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (integrable_const (1 : ℝ)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg ht hx)
    · filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
      rcases hx.eq_or_lt with rfl | hx_pos
      · simp
      · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx_pos.ne')]
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx_pos))
  rw [integral_indicator_one (measurableSet_singleton (0 : ℝ))] at hlim
  exact hlim.congr fun t ↦ (nonnegLaplace_def ν t).symm

end FiniteSupportedIci

/-- Initial value `g(0) = 1` of the Laplace transform of a probability measure. -/
theorem nonnegLaplace_zero_of_isProbabilityMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    nonnegLaplace ν 0 = 1 := by simp

/-- Right derivative `g'(0) = -1` on `[0, ∞)` for the Laplace transform of a probability measure
supported on `[0, ∞)` with unit mean. -/
theorem hasDerivWithinAt_nonnegLaplace_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : ∫ x, x ∂ν = 1) :
    HasDerivWithinAt (nonnegLaplace ν) (-1) (Ici 0) 0 := by
  rw [hasDerivWithinAt_Ioi_iff_Ici.symm, hasDerivWithinAt_iff_tendsto_slope,
    Set.sdiff_singleton_eq_self self_notMem_Ioi]
  have hsl : Tendsto (fun t : ℝ ↦ ∫ x, (Real.exp (-(t * x)) - 1) / t ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, -x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖)
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ hint.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards [ae_nonneg_of_Iio_zero hν] with x hx
      have h1 : 1 - t * x ≤ Real.exp (-(t * x)) := by linarith [Real.add_one_le_exp (-(t * x))]
      have h2 : Real.exp (-(t * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_nonneg hx,
        div_le_iff₀ ht, abs_le]
      exact ⟨by linarith, by linarith⟩
    · refine Eventually.of_forall fun x ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * x))) (-x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).neg.exp
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi 0))
      rw [Set.sdiff_singleton_eq_self self_notMem_Ioi] at hslope
      exact hslope.congr fun t ↦ by simp [slope_def_field]
  rw [integral_neg, hmean] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, sub_zero, nonnegLaplace_zero_of_isProbabilityMeasure, nonnegLaplace_def,
    integral_div, integral_sub (integrable_exp_neg_mul_of_Iio_zero hν ht.le) (integrable_const 1)]
  simp

/-- Right derivative value `derivWithin (nonnegLaplace ν) (Ici 0) 0 = -1` for a probability measure
supported on `[0, ∞)` with unit mean. -/
theorem derivWithin_nonnegLaplace_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hint : Integrable id ν) (hmean : ∫ x, x ∂ν = 1) :
    derivWithin (nonnegLaplace ν) (Ici 0) 0 = -1 :=
  (hasDerivWithinAt_nonnegLaplace_zero hν hint hmean).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Two finite measures on `ℝ` vanishing on `(-∞, 0)` with equal Laplace transforms on `[0, ∞)`
are equal. -/
theorem eq_of_nonnegLaplace_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (heq : ∀ t ≥ 0, nonnegLaplace μ t = nonnegLaplace ν t) : μ = ν := by
  have hretract : ∀ {ρ : Measure ℝ}, ρ (Iio 0) = 0 →
      (ρ.map Real.toNNReal).map (fun y : ℝ≥0 ↦ (y : ℝ)) = ρ := fun {ρ} hρ ↦ by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : ((fun y : ℝ≥0 ↦ (y : ℝ)) ∘ Real.toNNReal) =ᵐ[ρ] id := by
      filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hlap : ∀ {ρ : Measure ℝ}, ρ (Iio 0) = 0 → ∀ t ≥ 0,
      (∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂(ρ.map Real.toNNReal)) = nonnegLaplace ρ t := by
    intro ρ hρ t _
    rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop), nonnegLaplace_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hρ] with x hx
    rw [Real.coe_toNNReal x hx, neg_mul]
  have hnn : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ by
      rw [hlap hμ t ht, hlap hν t ht, heq t ht]
  rw [← hretract hμ, ← hretract hν, hnn]

end NonnegLaplace

end Papers.arxiv_2209_08872

end

end
