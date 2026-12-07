module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2204_04436.SobolevUnitInterval
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis

/-!
# Polynomial Approximation on `[0, 1]`: Legendre, Chebyshev, and BOS Sampling

This module formalizes Subsection 4.2 (and the introduction's polynomial examples) from Felix
Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.legendreChristoffel`,
  `Papers.arxiv_2204_04436.legendreChristoffel_zero`,
  `Papers.arxiv_2204_04436.isGreatest_legendreChristoffel`,
  `Papers.arxiv_2204_04436.shiftedLegendreHilbertBasisL2`: quadratic Christoffel growth
  `N(V_m, 0) = m^2` and complete `L₂((0, 1))` Hilbert basis of shifted Legendre polynomials.
* `Papers.arxiv_2204_04436.rauhutWard_shiftedLegendre_bound`,
  `Papers.arxiv_2204_04436.chebSamplingDensity`: unconditional proof of Rauhut–Ward Lemma 5.1
  via the Sonin–Pólya Lyapunov energy and Wallis bounds, yielding bounded Christoffel-to-density
  ratio under Chebyshev sampling.
* `Papers.arxiv_2204_04436.shiftedChebyshevMeasure`,
  `Papers.arxiv_2204_04436.shiftedChebyshevOrthonormal`,
  `Papers.arxiv_2204_04436.shiftedChebyshevHilbertBasisL2`,
  `Papers.arxiv_2204_04436.chebUniformDensity`: shifted Chebyshev measure, BOS bound
  `2 / √π`, Hilbert basis of `L₂((0, 1), μ_cheb)`, boundary divergence of `1 / ϱ`, and border
  padding on `[δ, 1 - δ]`.

## Source correspondence

* `paper_expand.tex`: Section 1 (`\eqref{eq:stupidlegendre}`,
  lines 212–227) and Subsection 4.2 (Remark 4.5, lines 828–860; projection bounds in
  `SplineAndBesovUnitInterval.lean`).

## Formalization Notes

* Line 224: for `dμ = (1 - (2x - 1)²)^{-1/2} dx` on `(0, 1)`, obtaining uniform probability measure
  `ϱ dμ = dx` requires `ϱ(x) = √(1 - (2x - 1)²)` (as in line 835), not `(4 / π) √(1 - (2x - 1)²)`.
* Line 851: the Chebyshev probability density on `(0, 1)` has normalizing factor `2 / π` (matching
  line 883), not `1 / π` (which is the `[-1, 1]` normalization).
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real Polynomial

local instance instFactOneLeTwoENNRealPoly : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private instance instIsFiniteMeasureUnitIntervalPoly :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

/-! ### Shifted Legendre Christoffel Function and `L₂((0, 1))` Hilbert Basis -/

/-- The Christoffel function `N(V_m, x) = ∑_{k=0}^{m-1} |φ_k(x)|²` of the degree-`< m`
shifted Legendre polynomial space on `[0, 1]`. -/
noncomputable def legendreChristoffel (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, |Polynomial.shiftedLegendreOrthonormal k x| ^ 2

theorem legendreChristoffel_def (m : ℕ) (x : ℝ) :
    legendreChristoffel m x =
      ∑ k ∈ Finset.range m, |Polynomial.shiftedLegendreOrthonormal k x| ^ 2 := by
  unfold legendreChristoffel; rfl

@[simp]
theorem legendreChristoffel_apply (m : ℕ) (x : ℝ) :
    legendreChristoffel m x =
      ∑ k ∈ Finset.range m, |Polynomial.shiftedLegendreOrthonormal k x| ^ 2 := by
  unfold legendreChristoffel; rfl

theorem legendreChristoffel_nonneg (m : ℕ) (x : ℝ) : 0 ≤ legendreChristoffel m x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic Christoffel growth at `x = 0` (`\eqref{eq:stupidlegendre}`):
`N(V_m, 0) = ∑_{k=0}^{m-1} (2k + 1) = m²`. -/
theorem legendreChristoffel_zero (m : ℕ) : legendreChristoffel m 0 = (m : ℝ) ^ 2 := by
  rw [legendreChristoffel_apply]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.shiftedLegendreOrthonormal_eval_zero,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    push_cast; ring

/-- Quadratic Christoffel growth at `x = 1`: `N(V_m, 1) = m²`. -/
theorem legendreChristoffel_one (m : ℕ) : legendreChristoffel m 1 = (m : ℝ) ^ 2 := by
  rw [legendreChristoffel_apply]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.shiftedLegendreOrthonormal_one,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    push_cast; ring

/-- Uniform upper bound `N(V_m, x) ≤ m²` on `[0, 1]`. -/
theorem legendreChristoffel_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    legendreChristoffel m x ≤ (m : ℝ) ^ 2 := by
  calc legendreChristoffel m x
      ≤ ∑ k ∈ Finset.range m, (Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (abs_nonneg _)
          (Polynomial.abs_shiftedLegendreOrthonormal_le k hx) 2
    _ = ∑ k ∈ Finset.range m, |Polynomial.shiftedLegendreOrthonormal k 1| ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Polynomial.shiftedLegendreOrthonormal_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = (m : ℝ) ^ 2 := legendreChristoffel_one m

/-- Supremum of `N(V_m, x)` over `x ∈ [0, 1]` equals `m²`. -/
theorem isGreatest_legendreChristoffel (m : ℕ) :
    IsGreatest (legendreChristoffel m '' Set.Icc (0 : ℝ) 1) ((m : ℝ) ^ 2) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, legendreChristoffel_zero m⟩, by
    rintro _ ⟨x, hx, rfl⟩; exact legendreChristoffel_le m hx⟩

/-- Under uniform sampling density `ϱ ≡ 1`, the oversampling condition simplifies to
`10 * m² * (log m + t) ≤ n`. -/
theorem legendre_uniform_oversampling_iff (m n : ℕ) (t : ℝ) :
    10 * sSup ((fun x ↦ legendreChristoffel m x / 1) '' Set.Icc (0 : ℝ) 1) *
        (Real.log (m : ℝ) + t) ≤ (n : ℝ) ↔
      10 * (m : ℝ) ^ 2 * (Real.log (m : ℝ) + t) ≤ (n : ℝ) := by
  simp only [div_one, (isGreatest_legendreChristoffel m).csSup_eq]

/-- The `k`-th orthonormal shifted Legendre polynomial lifted to `L₂((0, 1), dx)`. -/
noncomputable def shiftedLegendreLp (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (MemLp.of_bound
    (Polynomial.continuous_shiftedLegendreOrthonormal k).aestronglyMeasurable
    (Real.sqrt (2 * (k : ℝ) + 1))
    (by
      rw [unitIntervalMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      exact Polynomial.abs_shiftedLegendreOrthonormal_le k (Set.Ioo_subset_Icc_self hx))).toLp
    (Polynomial.shiftedLegendreOrthonormal k)

theorem shiftedLegendreLp_coeFn (k : ℕ) :
    (shiftedLegendreLp k : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      Polynomial.shiftedLegendreOrthonormal k :=
  MemLp.coeFn_toLp _

/-- Orthonormality of `shiftedLegendreLp` in `L₂((0, 1), dx)`. -/
theorem orthonormal_shiftedLegendreLp : Orthonormal ℝ shiftedLegendreLp := by
  rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def]
  have h_ae : (fun x ↦ ⟪(shiftedLegendreLp k : ℝ → ℝ) x, (shiftedLegendreLp l : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      unitIntervalMeasure] fun x ↦
        Polynomial.shiftedLegendreOrthonormal k x * Polynomial.shiftedLegendreOrthonormal l x := by
    filter_upwards [shiftedLegendreLp_coeFn k, shiftedLegendreLp_coeFn l] with x hxk hxl
    simp [hxk, hxl, mul_comm]
  rw [integral_congr_ae h_ae, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    Polynomial.integral_shiftedLegendreOrthonormal_mul]

private lemma coeFn_finsetSum_shiftedLegendre (c : ℕ → ℝ) (n : ℕ) :
    ((∑ k ∈ Finset.range n, c k • shiftedLegendreLp k : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[
      unitIntervalMeasure] fun x ↦
        ∑ k ∈ Finset.range n, c k * Polynomial.shiftedLegendreOrthonormal k x := by
  induction n with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    simpa using hx
  | succ n ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range n, c k • shiftedLegendreLp k)
        (c n • shiftedLegendreLp n), ih, Lp.coeFn_smul (c n) (shiftedLegendreLp n),
      shiftedLegendreLp_coeFn n] with x hadd hih hsmul hk
    rw [hadd, Pi.add_apply, hih, hsmul, Pi.smul_apply, smul_eq_mul, hk, Finset.sum_range_succ]

/-- The shifted Legendre family `{shiftedLegendreLp k}_{k ∈ ℕ}` forms a complete `HilbertBasis`
of `L₂((0, 1), dx)`. -/
noncomputable def shiftedLegendreHilbertBasisL2 :
    HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_shiftedLegendreLp <| by
    rw [Submodule.eq_bot_iff]; intro g hg; apply ext_inner_left ℝ; intro h; rw [inner_zero_right]
    refine (BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ
      (by norm_num)).induction_on h (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) fun b ↦ ?_
    let bLp := BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ b
    let pn (n : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
      ∑ k ∈ Finset.range n, Polynomial.legendreCoeff b k • shiftedLegendreLp k
    have h_orth (n : ℕ) : ⟪pn n, g⟫_ℝ = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [real_inner_smul_left,
        (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩), mul_zero]
    have h_tsq : Tendsto (fun n ↦ ‖bLp - pn n‖ ^ 2) atTop (𝓝 0) := by
      have h_eq (n : ℕ) :
          ‖bLp - pn n‖ ^ 2 = ∫ x in (0 : ℝ)..1, (b x - Polynomial.legendreProj n b x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h_ae : (fun x ↦ ⟪((bLp - pn n : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) x,
            ((bLp - pn n : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) x⟫_ℝ) =ᵐ[unitIntervalMeasure]
            fun x ↦ (b x - Polynomial.legendreProj n b x) ^ 2 := by
          filter_upwards [Lp.coeFn_sub bLp (pn n),
            BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ b,
            coeFn_finsetSum_shiftedLegendre (Polynomial.legendreCoeff b) n] with x hsub hb hpn
          rw [hsub, Pi.sub_apply, show (bLp : ℝ → ℝ) x = b x from hb,
            show (pn n : ℝ → ℝ) x = ∑ k ∈ Finset.range n, Polynomial.legendreCoeff b k *
              Polynomial.shiftedLegendreOrthonormal k x from hpn,
            ← Polynomial.legendreProj_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae h_ae, unitIntervalMeasure_def,
          setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
      simp_rw [h_eq]
      exact Polynomial.tendsto_integral_sub_legendreProj_sq b.continuous.continuousOn
    have h_norm : Tendsto (fun n ↦ ‖bLp - pn n‖) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h_tsq
      rw [Real.sqrt_zero] at h
      exact h.congr fun n ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
    have h_zero : Tendsto (fun _ : ℕ ↦ |⟪bLp, g⟫_ℝ|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h_norm.mul_const ‖g‖) (fun _ ↦ abs_nonneg _) fun n ↦ by
          simpa only [inner_sub_left, h_orth n, sub_zero] using
            abs_real_inner_le_norm (bLp - pn n) g
    exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h_zero)

theorem coe_shiftedLegendreHilbertBasisL2 :
    ⇑shiftedLegendreHilbertBasisL2 = shiftedLegendreLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Remark 4.5: Rauhut–Ward Weighted Legendre Bound via Sonin–Pólya and Wallis -/

private lemma eval_zero_iterate_derivative (f : ℝ[X]) (k : ℕ) :
    (Polynomial.derivative^[k] f).eval 0 = (Nat.factorial k : ℝ) * f.coeff k := by
  induction k generalizing f with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative f), Polynomial.coeff_derivative,
      Nat.factorial_succ]; push_cast; ring

private lemma rodrigues_legendre (n : ℕ) :
    Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
      Polynomial.C ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) * Polynomial.legendre n := by
  have hrod := congrArg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.iterate_derivative_map,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X] at hrod
  set q : ℝ[X] := Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  have hq : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) = q := by
    apply Polynomial.funext; intro t; simp [q]; ring
  have hcomp := congrArg
    (fun p : ℝ[X] ↦ p.comp (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))) hrod
  rw [Polynomial.mul_comp, Polynomial.natCast_comp, ← Polynomial.legendre_def, hq] at hcomp
  have hchain := (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)
    |>.iterate_derivative_comp_C_mul_X_add_C (-1 / 2 : ℝ) (1 / 2 : ℝ) n
  have hbase : (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n).comp q =
      Polynomial.C ((-1 / 4 : ℝ) ^ n) * (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n := by
    apply Polynomial.funext; intro t
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_C, q]
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  rw [hbase, Polynomial.iterate_derivative_C_mul] at hchain
  have hmul := congrArg (fun p : ℝ[X] ↦ Polynomial.C ((-4 : ℝ) ^ n) * p)
    (hchain.trans (congrArg (fun p : ℝ[X] ↦ Polynomial.C ((-1 / 2 : ℝ) ^ n) * p) hcomp.symm))
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, ← mul_pow, ← mul_pow,
    show (-4 : ℝ) * (-1 / 4) = 1 by norm_num, one_pow, map_one, one_mul,
    show (-4 : ℝ) * (-1 / 2) = 2 by norm_num] at hmul
  rw [hmul, show (Nat.factorial n : ℝ[X]) = Polynomial.C (Nat.factorial n : ℝ) by simp,
    ← mul_assoc, ← Polynomial.C_mul]

private lemma coeff_X_sq_sub_one_pow_two_mul (n j : ℕ) :
    ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).coeff (2 * j) =
      if j ≤ n then (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) else 0 := by
  have hpow : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n = ∑ r ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose r : ℝ) * (-1 : ℝ) ^ (n - r)) * Polynomial.X ^ (2 * r) := by
    rw [sub_eq_add_neg, add_pow]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    apply Polynomial.funext; intro t; simp; ring
  rw [hpow, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hjn : j ≤ n
  · simp only [hjn, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [show 2 * j ≠ 2 * r by omega])
      fun hj ↦ absurd (Finset.mem_range.mpr (by omega)) hj]
    simp
  · simp only [hjn, ↓reduceIte]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      simp [show 2 * j ≠ 2 * r by omega]

/-- Central evaluation of even-degree Legendre polynomials:
`P_{2m}(0) = (-1)^m \binom{2m}{m} / 4^m`. -/
theorem legendre_eval_two_mul_zero (m : ℕ) :
    (Polynomial.legendre (2 * m)).eval 0 = (-1 : ℝ) ^ m * ((2 * m).choose m : ℝ) / 4 ^ m := by
  have h := congrArg (Polynomial.eval (0 : ℝ)) (rodrigues_legendre (2 * m))
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_zero_iterate_derivative,
    coeff_X_sq_sub_one_pow_two_mul, ite_eq_left_iff.mpr (fun hk ↦ absurd (by omega) hk),
    show 2 * m - m = m by omega,
    show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num] at h
  have hfac : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff (by positivity)]
  exact mul_left_cancel₀ hfac (by linarith [h])

/-- Vanishing of the derivative of even-degree Legendre polynomials at `0`. -/
theorem derivative_legendre_two_mul_eval_zero (m : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (2 * m))).eval 0 = 0 := by
  have h := congrArg (Polynomial.eval (0 : ℝ))
    (Polynomial.iterate_derivative_legendre_comp_neg (2 * m) 1)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_one, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_zero, Polynomial.eval_mul, Polynomial.eval_C, hpow, neg_one_mul] at h
  linarith

/-- Vanishing of odd-degree Legendre polynomials at `0`. -/
theorem legendre_eval_two_mul_add_one_zero (m : ℕ) :
    (Polynomial.legendre (2 * m + 1)).eval 0 = 0 := by
  have h := Polynomial.legendre_eval_neg (2 * m + 1) 0
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_one, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  rw [neg_zero, hpow, neg_one_mul] at h; linarith

/-- Central derivative evaluation of odd-degree Legendre polynomials:
`P'_{2m+1}(0) = (-1)^m (2m + 1) \binom{2m}{m} / 4^m`. -/
theorem derivative_legendre_two_mul_add_one_eval_zero (m : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (2 * m + 1))).eval 0 =
      (-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) / 4 ^ m := by
  have hrod := congrArg Polynomial.derivative (rodrigues_legendre (2 * m + 1))
  rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative (2 * m + 1)]
    at hrod
  have h := congrArg (Polynomial.eval (0 : ℝ)) hrod
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_zero_iterate_derivative, Nat.succ_eq_add_one,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_X_sq_sub_one_pow_two_mul,
    ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega) hn), show 2 * m + 1 - (m + 1) = m by omega,
    show (2 : ℝ) ^ (2 * m + 1) = (4 : ℝ) ^ m * 2 by rw [pow_succ, pow_mul]; norm_num] at h
  have hbinom : (Nat.factorial (2 * (m + 1)) : ℝ) * ((2 * m + 1).choose (m + 1) : ℝ) =
      (Nat.factorial (2 * m + 1) : ℝ) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) * 2 := by
    have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
    have h3 := Nat.choose_mul_succ_eq (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at h3
    have hnat : (2 * m + 2) * (2 * m + 1).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      nlinarith
    have hfac_nat : Nat.factorial (2 * (m + 1)) = (2 * m + 2) * Nat.factorial (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [hfac_nat]
    exact_mod_cast (by
      calc (2 * m + 2) * Nat.factorial (2 * m + 1) * (2 * m + 1).choose (m + 1)
          = Nat.factorial (2 * m + 1) * ((2 * m + 2) * (2 * m + 1).choose (m + 1)) := by ring
        _ = Nat.factorial (2 * m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) := by rw [hnat]
        _ = Nat.factorial (2 * m + 1) * (2 * m + 1) * (2 * m).choose m * 2 := by ring)
  have hfac : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show (Nat.factorial (2 * m + 1) : ℝ) * 2 ≠ 0 by positivity)
  linear_combination -h + (-1 : ℝ) ^ m * hbinom

private noncomputable def centralRatio (m : ℕ) : ℝ :=
  ((2 * m).choose m : ℝ) / 4 ^ m

private lemma centralRatio_succ (m : ℕ) :
    centralRatio (m + 1) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * centralRatio m := by
  have h2 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ,
      show (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega]
    ring
  have h4 := Nat.choose_mul_succ_eq (2 * m) m
  rw [show 2 * m + 1 - m = m + 1 by omega] at h4
  have hcast : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast (by nlinarith :
      (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m)
  dsimp only [centralRatio]; rw [pow_succ]
  field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (4 : ℝ) ^ m ≠ 0 by positivity]
  linarith [hcast]

private noncomputable def wallisLyapunov (m : ℕ) : ℝ :=
  ((m : ℝ) + 1 / 4) * centralRatio m ^ 2

private lemma wallisLyapunov_le_inv_pi (m : ℕ) : wallisLyapunov m ≤ 1 / Real.pi := by
  have hmono : StrictMono wallisLyapunov := strictMono_nat_of_lt_succ fun n ↦ by
    have hcr : 0 < centralRatio n :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    have h2n2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hdiff : wallisLyapunov (n + 1) - wallisLyapunov n =
        centralRatio n ^ 2 / (4 * (2 * (n : ℝ) + 2) ^ 2) := by
      dsimp only [wallisLyapunov]; rw [centralRatio_succ]; push_cast; field_simp [h2n2]; ring
    linarith [show 0 < centralRatio n ^ 2 / (4 * (2 * (n : ℝ) + 2) ^ 2) by positivity]
  have htend_W : Tendsto (fun n : ℕ ↦ 1 / ((2 * (n : ℝ) + 1) * centralRatio n ^ 2))
      atTop (𝓝 (Real.pi / 2)) := by
    refine Real.Wallis.tendsto_W_nhds_pi_div_two.congr fun n ↦ ?_
    rw [Nat.wallis_W_eq_four_pow_div_centralBinom_sq]; dsimp only [centralRatio, Nat.centralBinom]
    rw [show (4 : ℝ) ^ (2 * n) = ((4 : ℝ) ^ n) ^ 2 by rw [mul_comm, pow_mul], div_pow]
    have hcb : ((2 * n).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [show ((4 : ℝ) ^ n) ^ 2 ≠ 0 by positivity, hcb,
      show 2 * (n : ℝ) + 1 ≠ 0 by positivity]
  have htend_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 4) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / (4 * (n : ℝ))) / (2 + 1 / (n : ℝ)))
        atTop (𝓝 ((1 + 0) / (2 + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))).div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [add_zero, add_zero] at hlim
    refine hlim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [this])
  have htend_l : Tendsto wallisLyapunov atTop (𝓝 (1 / Real.pi)) := by
    have hmul := htend_r.div htend_W (ne_of_gt (by positivity : 0 < Real.pi / 2))
    rw [show (1 / 2 : ℝ) / (Real.pi / 2) = 1 / Real.pi by field_simp [Real.pi_ne_zero]] at hmul
    refine hmul.congr fun n ↦ ?_
    dsimp only [Pi.div_apply, wallisLyapunov]; field_simp [show 2 * (n : ℝ) + 1 ≠ 0 by positivity]
  exact hmono.monotone.ge_of_tendsto htend_l m

private noncomputable def soninV (k : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (Real.sin θ) * (Polynomial.legendre k).eval (Real.cos θ)

private noncomputable def soninV' (k : ℕ) (θ : ℝ) : ℝ :=
  (Real.cos θ / (2 * Real.sqrt (Real.sin θ))) * (Polynomial.legendre k).eval (Real.cos θ) -
    Real.sqrt (Real.sin θ) * Real.sin θ *
      (Polynomial.derivative (Polynomial.legendre k)).eval (Real.cos θ)

private noncomputable def soninOmega (k : ℕ) (θ : ℝ) : ℝ :=
  ((k : ℝ) + 1 / 2) ^ 2 + 1 / (4 * Real.sin θ ^ 2)

private noncomputable def soninEnergy (k : ℕ) (θ : ℝ) : ℝ :=
  soninV k θ ^ 2 + soninV' k θ ^ 2 / soninOmega k θ

private lemma soninEnergy_monoOn (k : ℕ) :
    MonotoneOn (soninEnergy k) (Set.Ioc 0 (Real.pi / 2)) := by
  let P := Polynomial.legendre k; let P' := Polynomial.derivative P
  have hω_pos (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) : 0 < soninOmega k θ := by
    have := Real.sin_pos_of_mem_Ioo hθ; dsimp only [soninOmega]; positivity
  have hv_deriv (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
      HasDerivAt (soninV k) (soninV' k θ) θ := by
    have hsp := Real.sin_pos_of_mem_Ioo hθ
    refine (((Real.hasDerivAt_sqrt hsp.ne').comp θ (Real.hasDerivAt_sin θ)).mul
      ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))).congr_deriv ?_
    dsimp only [soninV', Function.comp_apply, P, P']; ring
  have hv'_deriv (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
      HasDerivAt (soninV' k) (-soninOmega k θ * soninV k θ) θ := by
    have hsp := Real.sin_pos_of_mem_Ioo hθ
    have hsq_pos := Real.sqrt_pos.mpr hsp
    have hsq := (Real.hasDerivAt_sqrt hsp.ne').comp θ (Real.hasDerivAt_sin θ)
    have hp := (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hp' := (P'.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    refine ((((Real.hasDerivAt_cos θ).div (hsq.const_mul 2)
      (mul_ne_zero two_ne_zero hsq_pos.ne')).mul hp).sub
      ((hsq.mul (Real.hasDerivAt_sin θ)).mul hp')).congr_deriv ?_
    have hode := congrArg (Polynomial.eval (Real.cos θ)) (Polynomial.legendre_ode k)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt2 : Real.sqrt (Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt hsp.le
    have hsqrt4 : Real.sqrt (Real.sin θ) ^ 4 = Real.sin θ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqrt2]
    dsimp only [soninV, soninOmega, Function.comp_apply, Pi.mul_apply, Pi.div_apply, P, P']
    field_simp [hsq_pos.ne', hsp.ne']; rw [hsqrt4, hsqrt2]
    linear_combination 16 * Real.sin θ ^ 4 * hode +
      (16 * Real.sin θ ^ 4 * (Polynomial.derivative P').eval (Real.cos θ) -
        4 * Real.sin θ ^ 2 * P.eval (Real.cos θ)) * hcs
  have hE_deriv (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
      HasDerivAt (soninEnergy k)
        (soninV' k θ ^ 2 * Real.cos θ / (2 * Real.sin θ ^ 3 * soninOmega k θ ^ 2)) θ := by
    have hsp := Real.sin_pos_of_mem_Ioo hθ; have hω_p := hω_pos θ hθ
    have h2d : HasDerivAt (soninOmega k) (-Real.cos θ / (2 * Real.sin θ ^ 3)) θ := by
      refine ((hasDerivAt_const θ (((k : ℝ) + 1 / 2) ^ 2)).fun_add ((hasDerivAt_const θ 1).fun_div
        (((Real.hasDerivAt_sin θ).pow 2).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsp.ne')))).congr_deriv ?_
      dsimp only [Pi.pow_apply]; field_simp [hsp.ne']; ring
    refine (((hv_deriv θ hθ).pow 2).fun_add (((hv'_deriv θ hθ).pow 2).fun_div h2d
      hω_p.ne')).congr_deriv ?_
    dsimp only [Pi.pow_apply]; field_simp [hsp.ne', hω_p.ne']; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
    (fun θ hθ ↦ (hE_deriv θ ⟨hθ.1, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩)
      |>.continuousAt.continuousWithinAt)
    (fun θ hθ ↦ let hθ' := interior_subset hθ
      (hE_deriv θ ⟨hθ'.1, lt_of_le_of_lt hθ'.2 (by linarith [Real.pi_pos])⟩)
        |>.differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
  have hθ' := interior_subset hθ
  have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨hθ'.1, lt_of_le_of_lt hθ'.2 (by linarith [Real.pi_pos])⟩
  rw [(hE_deriv θ hθ_ioo).deriv]
  have hsp := Real.sin_pos_of_mem_Ioo hθ_ioo
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ'.1, Real.pi_pos], hθ'.2⟩
  have hω_p := hω_pos θ hθ_ioo; positivity

/-- **Rauhut–Ward (`[RW12, Lemma 5.1]`) weighted Legendre bound** on `[-1, 1]`, proved
unconditionally under standard Lean axioms via the Sonin–Pólya Lyapunov energy and Wallis bounds. -/
theorem rauhutWard_legendre_bound {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) * (2 * (k : ℝ) + 1) * |(Polynomial.legendre k).eval t| ^ 2 ≤
      (2 / Real.pi) * (2 + 1 / (k : ℝ)) := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (1 - s ^ 2) * (2 * (k : ℝ) + 1) * |(Polynomial.legendre k).eval s| ^ 2 ≤
        (2 / Real.pi) * (2 + 1 / (k : ℝ)) by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [neg_sq, Polynomial.legendre_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul] at hneg
  intro s hs; rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [one_pow, sub_self, Real.sqrt_zero, zero_mul, zero_mul]; positivity
  set θ : ℝ := Real.arccos s
  have hθ_pos : 0 < θ := by
    simpa only [Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith [hs.1], hs.2⟩ ⟨by norm_num, le_rfl⟩ hs1
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hs.1
  have hcos : Real.cos θ = s := Real.cos_arccos (by linarith [hs.1]) hs.2
  have hsin : Real.sin θ = Real.sqrt (1 - s ^ 2) := by simpa only [hcos] using Real.sin_arccos s
  have hE_le : soninEnergy k θ ≤ soninEnergy k (Real.pi / 2) :=
    soninEnergy_monoOn k ⟨hθ_pos, hθ_le⟩ ⟨half_pos Real.pi_pos, le_rfl⟩ hθ_le
  have hω_p : 0 < soninOmega k θ := by
    have := Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_le.trans_lt (by linarith [Real.pi_pos])⟩
    dsimp only [soninOmega]; positivity
  have hv_sq_le : Real.sqrt (1 - s ^ 2) * |(Polynomial.legendre k).eval s| ^ 2 ≤
      soninEnergy k (Real.pi / 2) := by
    have hv_eq : Real.sqrt (1 - s ^ 2) * |(Polynomial.legendre k).eval s| ^ 2 = soninV k θ ^ 2 := by
      dsimp only [soninV]; rw [hsin, hcos, sq_abs, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [hv_eq]; exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hω_p.le)).trans hE_le
  have hpi2 : (2 * (k : ℝ) + 1) * soninEnergy k (Real.pi / 2) ≤
      (2 / Real.pi) * (2 + 1 / (k : ℝ)) := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hval : soninEnergy (2 * m) (Real.pi / 2) = centralRatio m ^ 2 := by
        dsimp only [soninEnergy, soninV, soninV', centralRatio]
        rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sqrt_one, legendre_eval_two_mul_zero,
          derivative_legendre_two_mul_eval_zero]
        simp only [one_mul, zero_div, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero]
        rw [div_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_sq, one_pow, one_pow, one_mul,
          div_pow]
      have hlyap : ((2 * (2 * m : ℕ) : ℝ) + 1) * centralRatio m ^ 2 = 4 * wallisLyapunov m := by
        dsimp only [wallisLyapunov]; push_cast; ring
      rw [hval, hlyap]
      have hle := mul_le_mul_of_nonneg_left (wallisLyapunov_le_inv_pi m) (by norm_num : (0 : ℝ) ≤ 4)
      have hpos : 0 ≤ (2 / Real.pi) * (1 / ((2 * m : ℕ) : ℝ)) := by positivity
      linarith [hle, show (4 : ℝ) * (1 / Real.pi) = (2 / Real.pi) * 2 by ring,
        show (2 / Real.pi) * (2 + 1 / ((2 * m : ℕ) : ℝ)) =
          (2 / Real.pi) * 2 + (2 / Real.pi) * (1 / ((2 * m : ℕ) : ℝ)) by ring]
    · have hval : soninEnergy (2 * m + 1) (Real.pi / 2) =
          ((2 * (m : ℝ) + 1) * centralRatio m) ^ 2 / (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2) := by
        dsimp only [soninEnergy, soninV, soninV', soninOmega]
        rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sqrt_one,
          legendre_eval_two_mul_add_one_zero, derivative_legendre_two_mul_add_one_eval_zero]
        have hsq1 : ((-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 =
            ((2 * (m : ℝ) + 1) * centralRatio m) ^ 2 := by
          dsimp only [centralRatio]
          rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_sq, one_pow,
            one_pow, one_mul]; ring
        have hωeq : (((2 * m + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 + 1 / (4 * (1 : ℝ) ^ 2) =
            4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2 := by push_cast; ring
        rw [hωeq]; simp only [one_mul, mul_zero, zero_div, zero_sub, neg_sq, zero_pow two_ne_zero,
          zero_add, hsq1]
      have halg : (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
            ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2)) ≤
          2 * (2 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * ((m : ℝ) + 1 / 4) := by
        have hden1 : 0 < 4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2 := by positivity
        have hden2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        rw [div_eq_mul_one_div, ← mul_assoc]; push_cast; rw [mul_div_assoc', div_le_iff₀ hden1]
        have hdiff : (2 * (2 + 1 / (2 * (m : ℝ) + 1)) * ((m : ℝ) + 1 / 4)) *
              (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2) -
            (2 * (2 * (m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) ^ 2 =
            (4 * (m : ℝ) + 3) / (2 * (m : ℝ) + 1) * (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 / 4) := by
          field_simp [hden2]; ring
        linarith [show 0 ≤ (4 * (m : ℝ) + 3) / (2 * (m : ℝ) + 1) *
          (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 / 4) by positivity]
      rw [hval]
      calc (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
            (((2 * (m : ℝ) + 1) * centralRatio m) ^ 2 / (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2))
          = (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
              ((2 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 5 / 2)) *
              centralRatio m ^ 2 := by ring
        _ ≤ 2 * (2 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * wallisLyapunov m := by
            dsimp only [wallisLyapunov]; nlinarith [halg, sq_nonneg (centralRatio m)]
        _ ≤ 2 * (2 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * (1 / Real.pi) :=
            mul_le_mul_of_nonneg_left (wallisLyapunov_le_inv_pi m) (by positivity)
        _ = (2 / Real.pi) * (2 + 1 / ((2 * m + 1 : ℕ) : ℝ)) := by ring
  exact (mul_le_mul_of_nonneg_left hv_sq_le (by positivity)).trans hpi2 |>.trans_eq' (by ring)

/-- **Rauhut–Ward (`[RW12, Lemma 5.1]`) weighted shifted Legendre bound** on `[0, 1]`
(Remark 4.5): `√(1 - (2x - 1)²) |φ_k(x)|² ≤ (2 / π)(2 + 1/k)` for all `k ≥ 1` and
`x ∈ [0, 1]`. -/
theorem rauhutWard_shiftedLegendre_bound {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - (2 * x - 1) ^ 2) * |Polynomial.shiftedLegendreOrthonormal k x| ^ 2 ≤
      (2 / Real.pi) * (2 + 1 / (k : ℝ)) := by
  have h := rauhutWard_legendre_bound hk (t := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Polynomial.shiftedLegendreOrthonormal_apply, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [h]

/-- The Chebyshev/arcsine probability density `ϱ_cheb(x) = (2 / π) (1 - (2x - 1)²)^{-1/2}` on
`(0, 1)`. -/
noncomputable def chebSamplingDensity (x : ℝ) : ℝ :=
  (2 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2)

theorem chebSamplingDensity_def (x : ℝ) :
    chebSamplingDensity x = (2 / Real.pi) / Real.sqrt (1 - (2 * x - 1) ^ 2) := by
  unfold chebSamplingDensity; rfl

theorem integral_chebSamplingDensity_eq_one :
    ∫ x in (0 : ℝ)..1, chebSamplingDensity x = 1 := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)⁻¹) (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  have h_one : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2)⁻¹ = Real.pi := by
    have h0 := Polynomial.Chebyshev.integral_eval_T_real_measureT_zero
    rw [Polynomial.Chebyshev.integral_measureT] at h0; simpa using h0
  rw [h_one] at hsub
  have h_half : ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - (2 * x - 1) ^ 2) = Real.pi / 2 := by
    have hsqrt : (fun x : ℝ ↦ Real.sqrt (1 - (2 * x - 1) ^ 2)⁻¹) =
        fun x ↦ 1 / Real.sqrt (1 - (2 * x - 1) ^ 2) := by ext x; rw [one_div, Real.sqrt_inv]
    rw [← hsqrt]; linarith [hsub]
  have heq : (fun x : ℝ ↦ chebSamplingDensity x) =
      fun x ↦ (2 / Real.pi) * (1 / Real.sqrt (1 - (2 * x - 1) ^ 2)) := by
    ext x; simp [chebSamplingDensity, div_eq_mul_inv, mul_assoc]
  rw [heq, intervalIntegral.integral_const_mul, h_half]; field_simp [Real.pi_ne_zero]

theorem inv_chebSamplingDensity_le (x : ℝ) : 1 / chebSamplingDensity x ≤ Real.pi / 2 := by
  have hsq : Real.sqrt (1 - (2 * x - 1) ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (2 * x - 1)])
  dsimp only [chebSamplingDensity]
  rw [one_div_div, div_le_div_iff₀ (by positivity) (by positivity),
    show Real.pi * (2 / Real.pi) = 2 by field_simp [Real.pi_ne_zero]]; linarith

/-- Bounded Christoffel-to-density ratio for shifted Legendre polynomials under Chebyshev sampling
(Remark 4.5): `N(V_m, x) / ϱ_cheb(x) ≤ π / 2 + ∑_{k=1}^{m-1} (2 + 1/k)` for all `m ≥ 1` and
`x ∈ (0, 1)`. -/
theorem legendreChristoffel_div_chebSamplingDensity_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    legendreChristoffel m x / chebSamplingDensity x ≤
      Real.pi / 2 + ∑ k ∈ Finset.Ico 1 m, (2 + (k : ℝ)⁻¹) := by
  have hsq_pos : 0 < Real.sqrt (1 - (2 * x - 1) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hdiv (k : ℕ) : |Polynomial.shiftedLegendreOrthonormal k x| ^ 2 / chebSamplingDensity x =
      (Real.pi / 2) * (Real.sqrt (1 - (2 * x - 1) ^ 2) *
        |Polynomial.shiftedLegendreOrthonormal k x| ^ 2) := by
    dsimp only [chebSamplingDensity]; field_simp [Real.pi_ne_zero, hsq_pos.ne']
  rw [legendreChristoffel_apply, Finset.sum_div]; simp_rw [hdiv]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm,
    Polynomial.shiftedLegendreOrthonormal_zero, abs_one, one_pow, mul_one]
  refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
  · have hle1 : Real.sqrt (1 - (2 * x - 1) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (2 * x - 1)])
    nlinarith [Real.pi_pos]
  · have hrw := rauhutWard_shiftedLegendre_bound (Finset.mem_Ico.mp hk).1
      (Set.Ioo_subset_Icc_self hx)
    calc (Real.pi / 2) * (Real.sqrt (1 - (2 * x - 1) ^ 2) *
            |Polynomial.shiftedLegendreOrthonormal k x| ^ 2)
        ≤ (Real.pi / 2) * ((2 / Real.pi) * (2 + 1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hrw (by positivity)
      _ = 2 + (k : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]

/-! ### Shifted Chebyshev Measure, Bounded Orthonormal System, and Border Padding -/

/-- The shifted Chebyshev weight `w(x) = (1 - (2x - 1)²)^{-1/2}` on `(0, 1)`. -/
noncomputable def shiftedChebyshevWeight (x : ℝ) : ℝ :=
  1 / Real.sqrt (1 - (2 * x - 1) ^ 2)

theorem shiftedChebyshevWeight_def (x : ℝ) :
    shiftedChebyshevWeight x = 1 / Real.sqrt (1 - (2 * x - 1) ^ 2) := by
  unfold shiftedChebyshevWeight; rfl

theorem measurable_shiftedChebyshevWeight : Measurable shiftedChebyshevWeight := by
  unfold shiftedChebyshevWeight
  exact measurable_const.div
    ((measurable_const.sub (((measurable_const.mul measurable_id).sub measurable_const).pow_const
      2)).sqrt)

/-- The shifted Chebyshev measure `μ_cheb = (1 - (2x - 1)²)^{-1/2} dx` on `(0, 1)`. -/
noncomputable def shiftedChebyshevMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦
    ENNReal.ofReal (shiftedChebyshevWeight x)

theorem shiftedChebyshevMeasure_def :
    shiftedChebyshevMeasure = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (shiftedChebyshevWeight x) := by
  unfold shiftedChebyshevMeasure; rfl

private noncomputable def chebAffineMap (t : ℝ) : ℝ := (t + 1) / 2

private lemma measurable_chebAffineMap : Measurable chebAffineMap :=
  (measurable_id.add_const 1).div_const 2

/-- Relation `μ_cheb = (1 / 2) • (measureT.map (fun t ↦ (t + 1) / 2))` to `TauCeti`'s Chebyshev
measure on `[-1, 1]`. -/
theorem shiftedChebyshevMeasure_eq_half_map :
    shiftedChebyshevMeasure =
      (1 / 2 : ℝ≥0∞) • Polynomial.Chebyshev.measureT.map (fun t ↦ (t + 1) / 2) := by
  change shiftedChebyshevMeasure = (1 / 2 : ℝ≥0∞) • Polynomial.Chebyshev.measureT.map chebAffineMap
  have hvol : volume.map chebAffineMap = (2 : ℝ≥0∞) • volume := by
    have hcomp : chebAffineMap = (· + (1 / 2 : ℝ)) ∘ ((1 / 2 : ℝ) * ·) := by
      funext t; dsimp only [chebAffineMap, Function.comp_apply]; ring
    have hadd : Measurable (· + (1 / 2 : ℝ)) := measurable_id.add_const _
    have hmul : Measurable ((1 / 2 : ℝ) * ·) := measurable_const_mul _
    rw [hcomp, ← Measure.map_map hadd hmul,
      Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show |(1 / 2 : ℝ)⁻¹| = 2 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num,
      Measure.map_smul, MeasureTheory.map_add_right_eq_self]
    exact hadd.aemeasurable
  have hpre : chebAffineMap ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext t; simp only [chebAffineMap, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hres : (volume.restrict (Set.Ioo (-1 : ℝ) 1)).map chebAffineMap =
      (2 : ℝ≥0∞) • volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply measurable_chebAffineMap hs,
      Measure.restrict_apply (hs.preimage measurable_chebAffineMap),
      ← hpre, ← Set.preimage_inter,
      ← Measure.map_apply measurable_chebAffineMap (hs.inter measurableSet_Ioo), hvol]
    simp only [smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hT : (Polynomial.Chebyshev.measureT : Measure ℝ) =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        ((fun x ↦ ENNReal.ofReal (shiftedChebyshevWeight x)) ∘ chebAffineMap) := by
    rw [TauCeti.chebyshevMeasureT_eq_withDensity, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    congr 1; funext t; dsimp only [Function.comp_apply, shiftedChebyshevWeight, chebAffineMap]
    rw [show 2 * ((t + 1) / 2) - 1 = t by ring, one_div, Real.sqrt_inv]
  have hmap : Polynomial.Chebyshev.measureT.map chebAffineMap =
      (2 : ℝ≥0∞) • shiftedChebyshevMeasure := by
    ext s hs
    rw [Measure.map_apply measurable_chebAffineMap hs, hT,
      withDensity_apply _ (hs.preimage measurable_chebAffineMap), smul_apply,
      shiftedChebyshevMeasure_def, withDensity_apply _ hs, ← setLIntegral_smul_measure, ← hres,
      setLIntegral_map hs measurable_shiftedChebyshevWeight.ennreal_ofReal
        measurable_chebAffineMap]
    rfl
  rw [hmap, smul_smul, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

theorem shiftedChebyshevMeasure_univ :
    shiftedChebyshevMeasure Set.univ = ENNReal.ofReal (Real.pi / 2) := by
  rw [shiftedChebyshevMeasure_eq_half_map, smul_apply]
  change (1 / 2 : ℝ≥0∞) • (Polynomial.Chebyshev.measureT.map chebAffineMap Set.univ) = _
  rw [Measure.map_apply measurable_chebAffineMap MeasurableSet.univ, Set.preimage_univ,
    TauCeti.chebyshevMeasureT_univ, smul_eq_mul, one_div,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      symm
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

instance instIsFiniteMeasureShiftedChebyshev : IsFiniteMeasure shiftedChebyshevMeasure :=
  ⟨by rw [shiftedChebyshevMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The `k`-th `L₂(μ_cheb)`-orthonormal shifted Chebyshev polynomial
`ψ_k(x) = √2 * normalizedChebyshevT k (2x - 1)` (`ψ_0 = √(2/π)`, `ψ_k = (2/√π) T_k(2x - 1)`). -/
noncomputable def shiftedChebyshevOrthonormal (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * TauCeti.normalizedChebyshevT k (2 * x - 1)

theorem shiftedChebyshevOrthonormal_def (k : ℕ) (x : ℝ) :
    shiftedChebyshevOrthonormal k x = Real.sqrt 2 * TauCeti.normalizedChebyshevT k (2 * x - 1) := by
  unfold shiftedChebyshevOrthonormal; rfl

theorem continuous_shiftedChebyshevOrthonormal (k : ℕ) :
    Continuous (shiftedChebyshevOrthonormal k) := by
  unfold shiftedChebyshevOrthonormal
  exact continuous_const.mul
    ((TauCeti.continuous_normalizedChebyshevT k).comp ((continuous_const.mul continuous_id).sub
      continuous_const))

/-- **BOS bound** for shifted Chebyshev polynomials: `|ψ_k(x)| ≤ 2 / √π` for all `k` and
`x ∈ [0, 1]`. -/
theorem abs_shiftedChebyshevOrthonormal_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |shiftedChebyshevOrthonormal k x| ≤ 2 / Real.sqrt Real.pi := by
  set t : ℝ := 2 * x - 1
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT_le (m : ℕ) : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval t| ≤ 1 := by
    rw [← Real.cos_arccos ht.1 ht.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  rw [shiftedChebyshevOrthonormal_def, TauCeti.normalizedChebyshevT_def, abs_mul, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases k with _ | k
  · rw [TauCeti.chebyshevTNormSq_zero]
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h0 : |(Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t| ≤ 1 := hT_le 0
    calc Real.sqrt 2 * (|(Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t| / Real.sqrt Real.pi)
        ≤ Real.sqrt 2 * (1 / Real.sqrt Real.pi) := by gcongr
      _ ≤ 2 * (1 / Real.sqrt Real.pi) := by gcongr
      _ = 2 / Real.sqrt Real.pi := by ring
  · rw [TauCeti.chebyshevTNormSq_of_ne_zero (Nat.succ_ne_zero k)]
    have hk1 : |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t| ≤ 1 := hT_le (k + 1)
    have heq : Real.sqrt 2 * (1 / Real.sqrt (Real.pi / 2)) = 2 / Real.sqrt Real.pi := by
      rw [Real.sqrt_div (le_of_lt Real.pi_pos)]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos,
        Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num)]
    calc Real.sqrt 2 *
          (|(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t| / Real.sqrt (Real.pi / 2))
        ≤ Real.sqrt 2 * (1 / Real.sqrt (Real.pi / 2)) := by gcongr
      _ = 2 / Real.sqrt Real.pi := heq

theorem integral_shiftedChebyshevOrthonormal_mul (m n : ℕ) :
    ∫ x, shiftedChebyshevOrthonormal m x * shiftedChebyshevOrthonormal n x
      ∂shiftedChebyshevMeasure = if m = n then 1 else 0 := by
  have hcont : Continuous fun x ↦
      shiftedChebyshevOrthonormal m x * shiftedChebyshevOrthonormal n x :=
    (continuous_shiftedChebyshevOrthonormal m).mul (continuous_shiftedChebyshevOrthonormal n)
  rw [shiftedChebyshevMeasure_eq_half_map, integral_smul_measure]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  change (1 / 2 : ℝ) * ∫ x, shiftedChebyshevOrthonormal m x *
      shiftedChebyshevOrthonormal n x ∂(Polynomial.Chebyshev.measureT.map chebAffineMap) = _
  rw [integral_map measurable_chebAffineMap.aemeasurable hcont.aestronglyMeasurable]
  have heq : (fun t : ℝ ↦ shiftedChebyshevOrthonormal m (chebAffineMap t) *
      shiftedChebyshevOrthonormal n (chebAffineMap t)) =
      fun t ↦ 2 * (TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t) := by
    funext t; dsimp only [shiftedChebyshevOrthonormal, chebAffineMap]
    rw [show 2 * ((t + 1) / 2) - 1 = t by ring]
    calc Real.sqrt 2 * TauCeti.normalizedChebyshevT m t *
          (Real.sqrt 2 * TauCeti.normalizedChebyshevT n t)
        = (Real.sqrt 2 * Real.sqrt 2) *
          (TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t) := by ring
      _ = 2 * (TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t) := by
          rw [Real.mul_self_sqrt (by norm_num)]
  rw [heq, integral_const_mul,
    TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
  split_ifs <;> ring

private lemma ae_mem_Icc_shiftedChebyshev :
    ∀ᵐ x ∂shiftedChebyshevMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [shiftedChebyshevMeasure_eq_half_map, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0), ← ae_iff]
  change ∀ᵐ x ∂(Polynomial.Chebyshev.measureT.map chebAffineMap), x ∈ Set.Icc (0 : ℝ) 1
  refine (ae_map_iff measurable_chebAffineMap.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
  exact ⟨by dsimp [chebAffineMap]; linarith [ht.1], by dsimp [chebAffineMap]; linarith [ht.2]⟩

/-- The `k`-th orthonormal shifted Chebyshev polynomial lifted to `L₂((0, 1), μ_cheb)`. -/
noncomputable def shiftedChebyshevLp (k : ℕ) : Lp ℝ 2 shiftedChebyshevMeasure :=
  (MemLp.of_bound (continuous_shiftedChebyshevOrthonormal k).aestronglyMeasurable
    (2 / Real.sqrt Real.pi) (by
      filter_upwards [ae_mem_Icc_shiftedChebyshev] with x hx
      rw [Real.norm_eq_abs]; exact abs_shiftedChebyshevOrthonormal_le k hx)).toLp
    (shiftedChebyshevOrthonormal k)

theorem shiftedChebyshevLp_coeFn (k : ℕ) :
    (shiftedChebyshevLp k : ℝ → ℝ) =ᵐ[shiftedChebyshevMeasure] shiftedChebyshevOrthonormal k :=
  MemLp.coeFn_toLp _

theorem orthonormal_shiftedChebyshevLp : Orthonormal ℝ shiftedChebyshevLp := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have h_ae : (fun x ↦ ⟪(shiftedChebyshevLp m : ℝ → ℝ) x, (shiftedChebyshevLp n : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      shiftedChebyshevMeasure] fun x ↦
        shiftedChebyshevOrthonormal m x * shiftedChebyshevOrthonormal n x := by
    filter_upwards [shiftedChebyshevLp_coeFn m, shiftedChebyshevLp_coeFn n] with x hm hn
    simp [hm, hn, mul_comm]
  rw [integral_congr_ae h_ae, integral_shiftedChebyshevOrthonormal_mul]

/-- The shifted Chebyshev family `{shiftedChebyshevLp k}_{k ∈ ℕ}` forms a complete
`HilbertBasis` of `L₂((0, 1), μ_cheb)`. -/
noncomputable def shiftedChebyshevHilbertBasisL2 :
    HilbertBasis ℕ ℝ (Lp ℝ 2 shiftedChebyshevMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_shiftedChebyshevLp <| by
    rw [Submodule.eq_bot_iff]; intro g hg
    have hg_meas : AEStronglyMeasurable (g : ℝ → ℝ)
        (Polynomial.Chebyshev.measureT.map chebAffineMap) := by
      have h0 : AEStronglyMeasurable (g : ℝ → ℝ)
          ((1 / 2 : ℝ≥0∞) • Polynomial.Chebyshev.measureT.map chebAffineMap) :=
        Eq.mp (congrArg (fun ν ↦ AEStronglyMeasurable (g : ℝ → ℝ) ν)
          shiftedChebyshevMeasure_eq_half_map) (Lp.memLp g).aestronglyMeasurable
      exact h0.mono_ac (Measure.absolutelyContinuous_smul (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
    let g0 : ℝ → ℝ := fun t ↦ (g : ℝ → ℝ) (chebAffineMap t)
    have hg0_meas : AEStronglyMeasurable g0 Polynomial.Chebyshev.measureT :=
      hg_meas.comp_measurable measurable_chebAffineMap
    have h_eLpNorm_eq : eLpNorm (g : ℝ → ℝ) 2 shiftedChebyshevMeasure =
        (1 / 2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm g0 2 Polynomial.Chebyshev.measureT := by
      have hmap : eLpNorm g0 2 Polynomial.Chebyshev.measureT =
          eLpNorm (g : ℝ → ℝ) 2 (Polynomial.Chebyshev.measureT.map chebAffineMap) := by
        simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, ↓reduceIte, eLpNorm',
          show (2 : ℝ≥0∞) ≠ ⊤ by norm_num, ENNReal.toReal_ofNat, hg0_meas, hg_meas]
        congr 1
        exact (lintegral_map' (hg_meas.eNorm.pow_const _)
          measurable_chebAffineMap.aemeasurable).symm
      have hsmul : eLpNorm (g : ℝ → ℝ) 2 shiftedChebyshevMeasure =
          (1 / 2 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            eLpNorm (g : ℝ → ℝ) 2 (Polynomial.Chebyshev.measureT.map chebAffineMap) := by
        have h1 := congrArg (fun ν ↦ eLpNorm (g : ℝ → ℝ) 2 ν) shiftedChebyshevMeasure_eq_half_map
        have h2 := eLpNorm_smul_measure_of_ne_zero (f := (g : ℝ → ℝ)) (p := 2)
          (c := (1 / 2 : ℝ≥0∞)) (μ := Polynomial.Chebyshev.measureT.map chebAffineMap)
          (by norm_num)
        rw [smul_eq_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by
          simp [ENNReal.toReal_ofNat]] at h2
        exact h1.trans h2
      rw [hmap, hsmul]
    have hg0_lt : eLpNorm g0 2 Polynomial.Chebyshev.measureT < ⊤ := by
      have hel : eLpNorm (g : ℝ → ℝ) 2 shiftedChebyshevMeasure ≠ ⊤ := (Lp.memLp g).eLpNorm_lt_top.ne
      have hpos_c : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_pos (by norm_num) (by norm_num)
      rw [lt_top_iff_ne_top]; intro htop
      rw [htop, ENNReal.mul_top hpos_c.ne'] at h_eLpNorm_eq
      exact hel h_eLpNorm_eq
    have hg0_mem : MemLp g0 2 Polynomial.Chebyshev.measureT := hg0_lt
    let g0Lp : Lp ℝ 2 Polynomial.Chebyshev.measureT := hg0_mem.toLp g0
    have hbot : g0Lp ∈ (Submodule.span ℝ (Set.range (TauCeti.normalizedChebyshevTLp ℝ)))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      induction hu using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
      | mem _ hx =>
        rcases hx with ⟨k, rfl⟩
        rw [L2.inner_def]
        have h_ae : (fun t ↦ ⟪(TauCeti.normalizedChebyshevTLp ℝ k) t, g0Lp t⟫_ℝ) =ᵐ[
            Polynomial.Chebyshev.measureT] fun t ↦
              (1 / Real.sqrt 2) * (shiftedChebyshevOrthonormal k (chebAffineMap t) * g0 t) := by
          filter_upwards [hg0_mem.coeFn_toLp,
            TauCeti.coeFn_normalizedChebyshevTLp (𝕜 := ℝ) k] with t ht1 ht2
          dsimp only [g0, shiftedChebyshevOrthonormal, chebAffineMap]
          rw [ht1, ht2, Algebra.algebraMap_self, RingHom.id_apply,
            show 2 * ((t + 1) / 2) - 1 = t by ring, real_inner_eq_re_inner,
            RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
          calc g0 t * TauCeti.normalizedChebyshevT k t
              = TauCeti.normalizedChebyshevT k t * (g : ℝ → ℝ) ((t + 1) / 2) := by
                dsimp only [g0, chebAffineMap]; ring
            _ = ((1 / Real.sqrt 2) * Real.sqrt 2) *
                TauCeti.normalizedChebyshevT k t * (g : ℝ → ℝ) ((t + 1) / 2) := by
                rw [one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
            _ = (1 / Real.sqrt 2) *
                (Real.sqrt 2 * TauCeti.normalizedChebyshevT k t * (g : ℝ → ℝ) ((t + 1) / 2)) := by
                ring
        rw [integral_congr_ae h_ae, integral_const_mul]
        have hint : ∫ t, shiftedChebyshevOrthonormal k (chebAffineMap t) * g0 t
            ∂Polynomial.Chebyshev.measureT =
            2 * ⟪shiftedChebyshevLp k, g⟫_ℝ := by
          have h_ae2 : (fun x ↦ shiftedChebyshevOrthonormal k x * (g : ℝ → ℝ) x) =ᵐ[
              shiftedChebyshevMeasure] fun x ↦
                ⟪(shiftedChebyshevLp k : ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ := by
            filter_upwards [shiftedChebyshevLp_coeFn k] with x hxk
            rw [hxk, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
              mul_comm]
          have h_map : ∫ t, shiftedChebyshevOrthonormal k (chebAffineMap t) * (g : ℝ → ℝ)
              (chebAffineMap t) ∂Polynomial.Chebyshev.measureT =
              ∫ x, shiftedChebyshevOrthonormal k x * (g : ℝ → ℝ) x
                ∂(Polynomial.Chebyshev.measureT.map chebAffineMap) := by
            rw [integral_map measurable_chebAffineMap.aemeasurable]
            exact ((continuous_shiftedChebyshevOrthonormal k).aestronglyMeasurable.mul hg_meas)
          have h_smul : ∫ x, shiftedChebyshevOrthonormal k x * (g : ℝ → ℝ) x
              ∂shiftedChebyshevMeasure = (1 / 2 : ℝ) *
              ∫ x, shiftedChebyshevOrthonormal k x * (g : ℝ → ℝ) x
                ∂(Polynomial.Chebyshev.measureT.map chebAffineMap) := by
            have heq := congrArg (fun ν ↦ ∫ x, shiftedChebyshevOrthonormal k x * (g : ℝ → ℝ) x ∂ν)
              shiftedChebyshevMeasure_eq_half_map
            change _ = ∫ x, _ ∂((1 / 2 : ℝ≥0∞) • Polynomial.Chebyshev.measureT.map chebAffineMap)
              at heq
            rw [integral_smul_measure] at heq
            simpa [smul_eq_mul] using heq
          rw [h_map, L2.inner_def, ← integral_congr_ae h_ae2, h_smul]; ring
        have h0 : ⟪shiftedChebyshevLp k, g⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [hint, h0, mul_zero, mul_zero]
    rw [TauCeti.orthogonal_span_normalizedChebyshevTLp_eq_bot] at hbot
    have hg0Lp0 : g0Lp = 0 := (Submodule.mem_bot ℝ).mp hbot
    have hg0_eLpNorm : eLpNorm g0 2 Polynomial.Chebyshev.measureT = 0 := by
      rw [← eLpNorm_congr_ae hg0_mem.coeFn_toLp]
      change eLpNorm (g0Lp : ℝ → ℝ) 2 Polynomial.Chebyshev.measureT = 0
      rw [hg0Lp0, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 Polynomial.Chebyshev.measureT)]
      simp
    have hg_eLpNorm : eLpNorm (g : ℝ → ℝ) 2 shiftedChebyshevMeasure = 0 := by
      rw [h_eLpNorm_eq, hg0_eLpNorm, mul_zero]
    rw [← norm_eq_zero, Lp.norm_def, hg_eLpNorm, ENNReal.toReal_zero]

theorem coe_shiftedChebyshevHilbertBasisL2 :
    ⇑shiftedChebyshevHilbertBasisL2 = shiftedChebyshevLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Compensating uniform-sampling density `ϱ(x) = √(1 - (2x - 1)²)` with respect to
`shiftedChebyshevMeasure` (`ϱ dμ_cheb = dx` on `(0, 1)`, line 835). -/
noncomputable def chebUniformDensity (x : ℝ) : ℝ :=
  Real.sqrt (1 - (2 * x - 1) ^ 2)

theorem chebUniformDensity_def (x : ℝ) :
    chebUniformDensity x = Real.sqrt (1 - (2 * x - 1) ^ 2) := by
  unfold chebUniformDensity; rfl

theorem shiftedChebyshevMeasure_withDensity_chebUniformDensity :
    shiftedChebyshevMeasure.withDensity (fun x ↦ ENNReal.ofReal (chebUniformDensity x)) =
      unitIntervalMeasure := by
  have hmeas_cu : Measurable fun x ↦ ENNReal.ofReal (chebUniformDensity x) := by
    unfold chebUniformDensity; fun_prop
  rw [shiftedChebyshevMeasure_def, ← withDensity_mul _
    measurable_shiftedChebyshevWeight.ennreal_ofReal hmeas_cu]
  change (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (shiftedChebyshevWeight x) * ENNReal.ofReal (chebUniformDensity x)) =
    unitIntervalMeasure
  have hae : (fun x ↦ ENNReal.ofReal (shiftedChebyshevWeight x) *
      ENNReal.ofReal (chebUniformDensity x)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos : 0 < 1 - (2 * x - 1) ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - (2 * x - 1) ^ 2) := Real.sqrt_pos.mpr hpos
    dsimp only [Pi.one_apply, shiftedChebyshevWeight, chebUniformDensity]
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hsq_pos.ne', ENNReal.ofReal_one]
  rw [withDensity_congr_ae hae, withDensity_one, unitIntervalMeasure_def]

/-- Boundary divergence of `1 / ϱ(x)` as `x → 0⁺` (lines 226, 840). -/
theorem tendsto_inv_chebUniformDensity_atTop_zero :
    Tendsto (fun x ↦ 1 / chebUniformDensity x) (𝓝[>] (0 : ℝ)) atTop := by
  simp_rw [one_div, chebUniformDensity]
  refine tendsto_inv_nhdsGT_zero.comp ?_
  have hc : Continuous fun x : ℝ ↦ Real.sqrt (1 - (2 * x - 1) ^ 2) := by fun_prop
  have hc0 := hc.tendsto 0
  have hval : Real.sqrt (1 - (2 * (0 : ℝ) - 1) ^ 2) = 0 := by norm_num
  rw [hval] at hc0
  refine tendsto_nhdsWithin_iff.mpr ⟨hc0.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])

/-- Boundary divergence of `1 / ϱ(x)` as `x → 1⁻` (lines 226, 840). -/
theorem tendsto_inv_chebUniformDensity_atTop_one :
    Tendsto (fun x ↦ 1 / chebUniformDensity x) (𝓝[<] (1 : ℝ)) atTop := by
  simp_rw [one_div, chebUniformDensity]
  refine tendsto_inv_nhdsGT_zero.comp ?_
  have hc : Continuous fun x : ℝ ↦ Real.sqrt (1 - (2 * x - 1) ^ 2) := by fun_prop
  have hc1 := hc.tendsto 1
  have hval : Real.sqrt (1 - (2 * (1 : ℝ) - 1) ^ 2) = 0 := by norm_num
  rw [hval] at hc1
  refine tendsto_nhdsWithin_iff.mpr ⟨hc1.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])

/-- **Border padding** (lines 840–842): excluding `[0, δ) ∪ (1 - δ, 1]` bounds `1 / ϱ(x)`
uniformly on `[δ, 1 - δ]` for `0 < δ < 1`. -/
theorem inv_chebUniformDensity_le_of_mem_Icc {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Set.Icc δ (1 - δ)) :
    1 / chebUniformDensity x ≤ 1 / (2 * Real.sqrt (δ * (1 - δ))) := by
  have h1 : 4 * (δ * (1 - δ)) ≤ 1 - (2 * x - 1) ^ 2 := by
    have hprod : 0 ≤ (x - δ) * (1 - δ - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith
  have hsq : 2 * Real.sqrt (δ * (1 - δ)) ≤ chebUniformDensity x := by
    dsimp only [chebUniformDensity]
    have hmul : 2 * Real.sqrt (δ * (1 - δ)) = Real.sqrt (4 * (δ * (1 - δ))) := by
      calc 2 * Real.sqrt (δ * (1 - δ)) = Real.sqrt 4 * Real.sqrt (δ * (1 - δ)) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (4 * (δ * (1 - δ))) :=
            (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (δ * (1 - δ))).symm
    rw [hmul]
    exact Real.sqrt_le_sqrt h1
  have hpos : 0 < 2 * Real.sqrt (δ * (1 - δ)) := by
    have : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
    positivity
  exact one_div_le_one_div_of_le hpos hsq

/-- Bounded Christoffel-to-density ratio for shifted Chebyshev polynomials on the padded domain
`[δ, 1 - δ]` (`0 < δ < 1`). -/
theorem shiftedChebyshev_padded_ratio_le {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Set.Icc δ (1 - δ)) (k : ℕ) :
    |shiftedChebyshevOrthonormal k x| ^ 2 / chebUniformDensity x ≤
      2 / (Real.pi * Real.sqrt (δ * (1 - δ))) := by
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbos : |shiftedChebyshevOrthonormal k x| ^ 2 ≤ 4 / Real.pi := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_shiftedChebyshevOrthonormal_le k hx01) 2
    rwa [div_pow, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hinv := inv_chebUniformDensity_le_of_mem_Icc hδ0 hδ1 hx
  have hpos_d : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
  rw [div_eq_mul_one_div]
  calc |shiftedChebyshevOrthonormal k x| ^ 2 * (1 / chebUniformDensity x)
      ≤ (4 / Real.pi) * (1 / (2 * Real.sqrt (δ * (1 - δ)))) :=
        mul_le_mul hbos hinv (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (by positivity)
    _ = 2 / (Real.pi * Real.sqrt (δ * (1 - δ))) := by ring

end Papers.arxiv_2204_04436
