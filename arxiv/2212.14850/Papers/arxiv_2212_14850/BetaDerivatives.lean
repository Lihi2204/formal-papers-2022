module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2212_14850.Defs

import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Beta Derivatives, Log-Power Beta Integrals, and Alternating Harmonic Sums

This module establishes the analytic derivative and log-power integral formulas for the shifted
beta sequence $F_n(x) = \int_0^1 (1 - t)^n t^x \, dt$ and the alternating binomial series
identity $\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^r} = r$.

## Main declarations

- `Papers.arxiv_2212_14850.intervalIntegrable_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.intervalIntegrable_one_sub_pow_mul_log_pow_mul_rpow`: interval
  integrability on $[0, 1]$ of $(\log t)^r t^y$ and $(1 - t)^n (\log t)^r t^x$ for $y > -1$ and
  $x > -1$.
- `Papers.arxiv_2212_14850.integral_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.integral_one_sub_pow_mul_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.integral_one_sub_pow_mul_log_pow`: explicit evaluation of the
  log-power integrals on $[0, 1]$ for all $r \in \mathbb{N}$.
- `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_sum`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_sum_zpow`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_integral`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_zero_eq_integral`: higher-order derivatives
  $F_n^{(r)}(x)$ as alternating binomial sums and log-power integrals.
- `Papers.arxiv_2212_14850.hasDerivAt_betaSeq`, `Papers.arxiv_2212_14850.deriv_betaSeq`:
  first-derivative formula $F_n'(x) = -H_n(x, 1) F_n(x)$ for $x > -1$.
- `Papers.arxiv_2212_14850.summable_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.hasSum_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.tsum_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.summable_pnat_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.hasSum_pnat_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.tsum_pnat_one_div_mul_alternating_sum_pow`: convergence and evaluation
  of the series
  $\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^r} = r$ in both
  $\mathbb{N}$-indexed and $\mathbb{N}_+$-indexed forms.

## Source correspondence

- `main.tex`, Section 2, Lemma 2.1(a) (lines 152–161):
  `Papers.arxiv_2212_14850.intervalIntegrable_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.intervalIntegrable_one_sub_pow_mul_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.integral_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.integral_one_sub_pow_mul_log_pow_mul_rpow`,
  `Papers.arxiv_2212_14850.integral_one_sub_pow_mul_log_pow`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_sum`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_sum_zpow`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_eq_integral`,
  `Papers.arxiv_2212_14850.iteratedDeriv_betaSeq_zero_eq_integral`.
- `main.tex`, Section 2, Lemma 2.1(b) (lines 156, 162–167):
  `Papers.arxiv_2212_14850.hasDerivAt_betaSeq`, `Papers.arxiv_2212_14850.deriv_betaSeq`.
- `main.tex`, Section 2, Lemma 2.1(c) (lines 157, 168–173):
  `Papers.arxiv_2212_14850.summable_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.hasSum_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.tsum_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.summable_pnat_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.hasSum_pnat_one_div_mul_alternating_sum_pow`,
  `Papers.arxiv_2212_14850.tsum_pnat_one_div_mul_alternating_sum_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

open scoped Nat Topology

/-! ### Log-Power Beta Integrals and Higher Derivatives of `betaSeq` -/

/-- For $r \in \mathbb{N}$ and $y > -1$, the function $t \mapsto (\log t)^r t^y$ is interval
integrable on $[0, 1]$. -/
theorem intervalIntegrable_log_pow_mul_rpow (r : ℕ) {y : ℝ} (hy : -1 < y) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ r * t ^ y) MeasureTheory.volume 0 1 := by
  have hy1 : 0 < y + 1 := by linarith
  let ε : ℝ := (y + 1) / (2 * ((r : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hr_eps : (r : ℝ) * ε < y + 1 := by
    have hr1 : (r : ℝ) < (r : ℝ) + 1 := lt_add_one _
    have hdiv : (r : ℝ) / ((r : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hr1
    have hmul : (r : ℝ) * ε = ((r : ℝ) / ((r : ℝ) + 1)) * ((y + 1) / 2) := by
      dsimp only [ε]
      field_simp
    rw [hmul]
    nlinarith [show 0 < (y + 1) / 2 by linarith]
  have hdom : IntervalIntegrable (fun t : ℝ ↦ ε⁻¹ ^ r * t ^ (y - (r : ℝ) * ε))
      MeasureTheory.volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom ⊢
  refine hdom.mono'
    (by fun_prop : Measurable fun t : ℝ ↦ Real.log t ^ r * t ^ y).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hlog_bound : |Real.log t| ≤ t ^ (-ε) / ε := by
    rw [abs_of_nonpos hlog_neg]
    have hneg := neg_le_neg (Real.neg_rpow_div_le_log ht0.le hε_pos)
    rwa [neg_div, neg_neg] at hneg
  have hpow_bound : |Real.log t| ^ r ≤ (t ^ (-ε) / ε) ^ r :=
    pow_le_pow_left₀ (abs_nonneg _) hlog_bound r
  have htrpow : (t ^ (-ε)) ^ r = t ^ (-(r : ℝ) * ε) := by
    rw [← Real.rpow_natCast (t ^ (-ε)) r, ← Real.rpow_mul ht0.le]
    ring_nf
  have hmul_rpow : t ^ (-(r : ℝ) * ε) * t ^ y = t ^ (y - (r : ℝ) * ε) := by
    rw [← Real.rpow_add ht0]
    ring_nf
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg ht0.le y)]
  calc
    |Real.log t| ^ r * t ^ y ≤ (t ^ (-ε) / ε) ^ r * t ^ y :=
      mul_le_mul_of_nonneg_right hpow_bound (Real.rpow_nonneg ht0.le y)
    _ = ε⁻¹ ^ r * (t ^ (-(r : ℝ) * ε) * t ^ y) := by
      rw [div_pow, inv_pow, htrpow]
      ring
    _ = ε⁻¹ ^ r * t ^ (y - (r : ℝ) * ε) := by rw [hmul_rpow]

/-- For $n, r \in \mathbb{N}$ and $x > -1$, the function $t \mapsto (1 - t)^n (\log t)^r t^x$
is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_one_sub_pow_mul_log_pow_mul_rpow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n * Real.log t ^ r * t ^ x)
      MeasureTheory.volume 0 1 := by
  have hbase := intervalIntegrable_log_pow_mul_rpow r hx
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n) (Set.uIcc 0 1) := by fun_prop
  simpa only [mul_assoc] using hbase.continuousOn_mul hcont

/-- For $r \in \mathbb{N}$ and $y > -1$,
$\int_0^1 (\log t)^r t^y \, dt = \frac{(-1)^r r!}{(y + 1)^{r + 1}}$. -/
theorem integral_log_pow_mul_rpow (r : ℕ) {y : ℝ} (hy : -1 < y) :
    (∫ t in (0 : ℝ)..1, Real.log t ^ r * t ^ y) =
      (-1 : ℝ) ^ r * (r ! : ℝ) / (y + 1) ^ (r + 1) := by
  have hy1 : 0 < y + 1 := by linarith
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_rpow (Or.inl hy), Real.one_rpow, Real.zero_rpow hy1.ne', sub_zero]
  | succ r ih =>
    let F : ℝ → ℝ := fun t ↦ Real.log t ^ (r + 1) * t ^ (y + 1) / (y + 1)
    let f' : ℝ → ℝ := fun t ↦
      ((r : ℝ) + 1) / (y + 1) * (Real.log t ^ r * t ^ y) + Real.log t ^ (r + 1) * t ^ y
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f' t) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s ^ (r + 1))
          (((r + 1 : ℕ) : ℝ) * Real.log t ^ r * t⁻¹) t := by
        simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_log ht0.ne').fun_pow (r + 1)
      have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (y + 1)) ((y + 1) * t ^ y) t := by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (p := y + 1) (Or.inl ht0.ne')
      have hmul := (hlog.mul hrpow).div_const (y + 1)
      refine hmul.congr_deriv ?_
      have hpow_eq : t⁻¹ * t ^ (y + 1) = t ^ y := by
        rw [Real.rpow_add_one ht0.ne']
        field_simp [ht0.ne']
      dsimp only [f']
      push_cast
      calc
        (((r : ℝ) + 1) * Real.log t ^ r * t⁻¹ * t ^ (y + 1) +
            Real.log t ^ (r + 1) * ((y + 1) * t ^ y)) / (y + 1) =
            ((r : ℝ) + 1) / (y + 1) * (Real.log t ^ r * (t⁻¹ * t ^ (y + 1))) +
              Real.log t ^ (r + 1) * t ^ y := by
          field_simp [hy1.ne']
        _ = ((r : ℝ) + 1) / (y + 1) * (Real.log t ^ r * t ^ y) +
              Real.log t ^ (r + 1) * t ^ y := by rw [hpow_eq]
    have hint_r : IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ r * t ^ y)
        MeasureTheory.volume 0 1 := intervalIntegrable_log_pow_mul_rpow r hy
    have hint_r1 : IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ (r + 1) * t ^ y)
        MeasureTheory.volume 0 1 := intervalIntegrable_log_pow_mul_rpow (r + 1) hy
    have hint : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
      (hint_r.const_mul _).add hint_r1
    have hzero : Filter.Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have ho : (fun t : ℝ ↦ |Real.log t| ^ ((r + 1 : ℕ) : ℝ)) =o[𝓝[>] 0]
          fun t : ℝ ↦ t ^ (-(y + 1)) :=
        isLittleO_abs_log_rpow_rpow_nhdsGT_zero ((r + 1 : ℕ) : ℝ) (by linarith)
      have hdiv := ho.tendsto_div_nhds_zero
      have hnorm : Filter.Tendsto (fun t : ℝ ↦ ‖Real.log t ^ (r + 1) * t ^ (y + 1)‖)
          (𝓝[>] 0) (𝓝 0) := by
        refine hdiv.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.rpow_natCast, Real.rpow_neg ht.le,
          div_inv_eq_mul, abs_of_nonneg (Real.rpow_nonneg ht.le (y + 1))]
      have hprod := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      simpa [F, zero_div] using hprod.div_const (y + 1)
    have hone : Filter.Tendsto F (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt F 1 := by
        have h1 : ContinuousAt (fun t : ℝ ↦ Real.log t ^ (r + 1)) 1 :=
          (Real.continuousAt_log one_ne_zero).pow (r + 1)
        have h2 : ContinuousAt (fun t : ℝ ↦ t ^ (y + 1)) 1 :=
          Real.continuousAt_rpow_const 1 (y + 1) (Or.inl one_ne_zero)
        exact (h1.mul h2).div_const (y + 1)
      simpa [F, Real.log_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
      hzero hone
    rw [sub_zero] at hftc
    change (∫ t in (0 : ℝ)..1,
      ((r : ℝ) + 1) / (y + 1) * (Real.log t ^ r * t ^ y) + Real.log t ^ (r + 1) * t ^ y) = 0
      at hftc
    rw [intervalIntegral.integral_add (hint_r.const_mul _) hint_r1,
      intervalIntegral.integral_const_mul, ih] at hftc
    have hstep : (∫ t in (0 : ℝ)..1, Real.log t ^ (r + 1) * t ^ y) =
        -(((r : ℝ) + 1) / (y + 1) * ((-1 : ℝ) ^ r * (r ! : ℝ) / (y + 1) ^ (r + 1))) := by
      linarith
    rw [hstep, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    push_cast
    field_simp [hy1.ne']
    ring

/-- For $n, r \in \mathbb{N}$ and $x > -1$,
$\int_0^1 (1 - t)^n (\log t)^r t^x \, dt =
r! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k (-1)^r}{(x + k + 1)^{r + 1}}$. -/
theorem integral_one_sub_pow_mul_log_pow_mul_rpow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ r * t ^ x) =
      (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ r / (x + (k : ℝ) + 1) ^ (r + 1) := by
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ r * t ^ x) =
      ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (Real.log t ^ r * t ^ (x + (k : ℝ))) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have hpow : (1 - t) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * t ^ k := by
      rw [show (1 - t : ℝ) = (-t) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hpow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast t k, mul_assoc, mul_assoc, ← mul_assoc (t ^ (k : ℝ)),
      mul_comm (t ^ (k : ℝ)) (Real.log t ^ r), mul_assoc (Real.log t ^ r),
      ← Real.rpow_add ht0, add_comm (k : ℝ) x]
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxk : -1 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [integral_log_pow_mul_rpow r hxk, add_assoc]
    ring
  · intro k _
    have hxk : -1 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (intervalIntegrable_log_pow_mul_rpow r hxk).const_mul _

/-- Specialization of the log-power beta integral at $x = 0$:
$\int_0^1 (1 - t)^n (\log t)^r \, dt =
r! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k (-1)^r}{(k + 1)^{r + 1}}$. -/
theorem integral_one_sub_pow_mul_log_pow (n r : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ r) =
      (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ r / ((k : ℝ) + 1) ^ (r + 1) := by
  have h := integral_one_sub_pow_mul_log_pow_mul_rpow n r (by norm_num : (-1 : ℝ) < 0)
  simpa only [Real.rpow_zero, mul_one, zero_add] using h

/-- For $n, r \in \mathbb{N}$ and $x > -1$, the $r$-th derivative of `betaSeq n` at $x$ equals
$r! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k (-1)^r}{(x + k + 1)^{r + 1}}$. -/
theorem iteratedDeriv_betaSeq_eq_sum (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (betaSeq n) x =
      (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ r / (x + (k : ℝ) + 1) ^ (r + 1) := by
  have hEq : betaSeq n =ᶠ[𝓝 x]
      fun t ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (t + ((k : ℝ) + 1)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [betaSeq_eq_sum_choose n ht]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc]
  rw [hEq.iteratedDeriv_eq r, iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_comp_add_const, TauCeti.iteratedDeriv_const_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc]
    ring
  · intro k _
    have hk : x + ((k : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hk

/-- For $n, r \in \mathbb{N}$ and $x > -1$, the $r$-th derivative of `betaSeq n` at $x$ equals
$r! \sum_{k=0}^n \binom{n}{k} \frac{(-1)^{k - r}}{(x + k + 1)^{r + 1}}$. -/
theorem iteratedDeriv_betaSeq_eq_sum_zpow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (betaSeq n) x =
      (r ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - (r : ℤ)) / (x + (k : ℝ) + 1) ^ (r + 1) := by
  rw [iteratedDeriv_betaSeq_eq_sum n r hx]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hz : (-1 : ℝ) ^ ((k : ℤ) - (r : ℤ)) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ r := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, inv_neg, inv_one]
  rw [hz, mul_assoc]

/-- For $n, r \in \mathbb{N}$ and $x > -1$, the $r$-th derivative of `betaSeq n` at $x$ equals
$\int_0^1 (1 - t)^n (\log t)^r t^x \, dt$. -/
theorem iteratedDeriv_betaSeq_eq_integral (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (betaSeq n) x = ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ r * t ^ x := by
  rw [iteratedDeriv_betaSeq_eq_sum n r hx, integral_one_sub_pow_mul_log_pow_mul_rpow n r hx]

/-- At $x = 0$, the $r$-th derivative of `betaSeq n` equals
$\int_0^1 (1 - t)^n (\log t)^r \, dt$. -/
theorem iteratedDeriv_betaSeq_zero_eq_integral (n r : ℕ) :
    iteratedDeriv r (betaSeq n) 0 = ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ r := by
  have h := iteratedDeriv_betaSeq_eq_integral n r (by norm_num : (-1 : ℝ) < 0)
  simpa only [Real.rpow_zero, mul_one] using h

/-! ### First Derivative of `betaSeq` via `genHarmonicFun` -/

/-- For $n \in \mathbb{N}$ and $x > -1$, `betaSeq n` is differentiable at $x$ with derivative
$-H_n(x, 1) F_n(x)$. -/
theorem hasDerivAt_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (betaSeq n) (-genHarmonicFun n x 1 * betaSeq n x) x := by
  let P : ℝ → ℝ := fun t ↦ ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ) + 1)
  let g : ℝ → ℝ := fun t ↦ (n ! : ℝ) / P t
  have hEq : g =ᶠ[𝓝 x] betaSeq n := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (betaSeq_eq_factorial_div_prod n ht).symm
  have hfac_ne : ∀ k ∈ Finset.range (n + 1), (x + (k : ℝ) + 1) ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hP_ne : P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hfac_diff : ∀ k ∈ Finset.range (n + 1),
      DifferentiableAt ℝ (fun t : ℝ ↦ t + (k : ℝ) + 1) x := fun _ _ ↦ by fun_prop
  have hP_diff : DifferentiableAt ℝ P x := by
    change DifferentiableAt ℝ (fun t ↦ ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ) + 1)) x
    fun_prop
  have hg_diff : DifferentiableAt ℝ g x := differentiableAt_const _ |>.div hP_diff hP_ne
  have hlog_P : logDeriv P x = genHarmonicFun n x 1 := by
    dsimp only [P]
    have hlog_prod := logDeriv_fun_prod (s := Finset.range (n + 1))
      (f := fun k t ↦ t + (k : ℝ) + 1) (x := x) hfac_ne hfac_diff
    rw [hlog_prod, genHarmonicFun_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdk : HasDerivAt (fun t : ℝ ↦ t + (k : ℝ) + 1) 1 x := by
      simpa using ((hasDerivAt_id x).add_const (k : ℝ)).add_const 1
    rw [logDeriv_apply, hdk.deriv, pow_one, add_comm (k : ℝ) x]
  have hlog_g : logDeriv g x = -genHarmonicFun n x 1 := by
    dsimp only [g]
    have hfn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [logDeriv_fun_div x hfn_ne hP_ne (differentiableAt_const _) hP_diff, logDeriv_const,
      Pi.zero_apply, zero_sub, hlog_P]
  have hderiv_g : deriv g x = -genHarmonicFun n x 1 * betaSeq n x := by
    have hfn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hg_ne : g x ≠ 0 := div_ne_zero hfn_ne hP_ne
    calc
      deriv g x = logDeriv g x * g x := by rw [logDeriv_apply, div_mul_cancel₀ _ hg_ne]
      _ = -genHarmonicFun n x 1 * betaSeq n x := by
        rw [hlog_g]
        dsimp only [g, P]
        rw [← betaSeq_eq_factorial_div_prod n hx]
  exact (hg_diff.hasDerivAt.congr_of_eventuallyEq hEq.symm).congr_deriv hderiv_g

/-- For $n \in \mathbb{N}$ and $x > -1$,
$\frac{d}{dx} F_n(x) = -H_n(x, 1) F_n(x)$. -/
theorem deriv_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    deriv (betaSeq n) x = -genHarmonicFun n x 1 * betaSeq n x :=
  (hasDerivAt_betaSeq n hx).deriv

/-! ### Alternating Binomial Harmonic Series -/

private lemma alternating_sum_pow_succ_eq_integral (n s : ℕ) :
    (∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (s + 1)) =
      (1 / (s ! : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) * (-Real.log t) ^ s := by
  have h := integral_one_sub_pow_mul_log_pow (n + 1) s
  have hs_ne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hlog : (∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) * (-Real.log t) ^ s) =
      (-1 : ℝ) ^ s * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) * Real.log t ^ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]
    ring
  rw [hlog, h]
  have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (s + 1) =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) /
            ((k : ℝ) + 1) ^ (s + 1) := by
          simp_rw [hsign, mul_one]
    _ = ((-1 : ℝ) ^ s / (s ! : ℝ)) * ((s ! : ℝ) * ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ s / ((k : ℝ) + 1) ^ (s + 1)) := by
          rw [← mul_assoc, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hs_ne, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (1 / (s ! : ℝ)) * ((-1 : ℝ) ^ s * ((s ! : ℝ) * ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ s / ((k : ℝ) + 1) ^ (s + 1))) := by
          ring

/-- For every $r \in \mathbb{N}$, the series
$\sum_{n=0}^\infty \frac{1}{n + 1} \sum_{k=0}^{n+1} \binom{n+1}{k} \frac{(-1)^k}{(k + 1)^r}$
has sum $r$. -/
theorem hasSum_one_div_mul_alternating_sum_pow (r : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r)
      (r : ℝ) := by
  cases r with
  | zero =>
    have hzero : ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 0 = 0 := by
      intro n
      have hbin := (add_pow (-1 : ℝ) 1 (n + 1)).symm
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero n)] at hbin
      have hsum : (∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 0) = 0 := by
        rw [← hbin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_zero, div_one, one_pow, mul_one, mul_comm]
      rw [hsum, mul_zero]
    simp only [CharP.cast_eq_zero]
    exact hasSum_zero.congr_fun hzero
  | succ s =>
    let F : ℕ → ℝ → ℝ := fun n t ↦
      (1 / (s ! : ℝ)) * (((1 - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (-Real.log t) ^ s)
    let f : ℝ → ℝ := fun t ↦ (1 / (s ! : ℝ)) * (-Real.log t) ^ (s + 1)
    have hF_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n)
        (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
      intro n
      exact (by fun_prop : Measurable (F n)).aestronglyMeasurable
    have hF_nonneg : ∀ n : ℕ, ∀ t ∈ Set.uIoc (0 : ℝ) 1, 0 ≤ F n t := by
      intro n t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
      dsimp only [F]
      positivity
    have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.uIoc (0 : ℝ) 1 → ‖F n t‖ ≤ F n t := by
      intro n
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (hF_nonneg n t ht)]
    have hF_lim : ∀ t ∈ Set.uIoc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ F n t) (f t) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hzero : ∀ n : ℕ, F n 1 = 0 := fun n ↦ by
          simp [F, zero_pow (Nat.succ_ne_zero n)]
        have hf1 : f 1 = 0 := by
          simp [f, Real.log_one, zero_pow (Nat.succ_ne_zero s)]
        rw [hf1]
        exact hasSum_zero.congr_fun hzero
      · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
        have h1t_lt : 1 - t < 1 := by linarith [ht.1]
        have habs : |1 - t| < 1 := by rwa [abs_of_pos h1t_pos]
        have hlog_sum := Real.hasSum_pow_div_log_of_abs_lt_one habs
        rw [sub_sub_cancel] at hlog_sum
        have hscaled := (hlog_sum.mul_right ((-Real.log t) ^ s)).mul_left (1 / (s ! : ℝ))
        have hlim : (1 / (s ! : ℝ)) * ((-Real.log t) * (-Real.log t) ^ s) = f t := by
          dsimp only [f]
          rw [← pow_succ']
        rw [hlim] at hscaled
        refine hscaled.congr_fun fun n ↦ ?_
        dsimp only [F]
        push_cast
        rfl
    have hF_sum : ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun n : ℕ ↦ F n t) :=
      Filter.Eventually.of_forall fun t ht ↦ (hF_lim t ht).summable
    have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 := by
      have hbase := (intervalIntegrable_one_sub_pow_mul_log_pow_mul_rpow 0 (s + 1)
        (by norm_num : (-1 : ℝ) < 0)).const_mul ((1 / (s ! : ℝ)) * (-1 : ℝ) ^ (s + 1))
      refine (intervalIntegrable_congr fun t _ ↦ ?_).mp hbase
      dsimp only [f]
      rw [pow_zero, one_mul, Real.rpow_zero, mul_one,
        show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow, mul_assoc]
    have hbound_int : IntervalIntegrable (fun t : ℝ ↦ ∑' n : ℕ, F n t) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_congr fun t ht ↦ (hF_lim t ht).tsum_eq).mpr hf_int
    have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
      F hF_meas hF_bound hF_sum hbound_int (Filter.Eventually.of_forall hF_lim)
    have hterm : ∀ n : ℕ, (∫ t in (0 : ℝ)..1, F n t) =
        1 / ((n + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (s + 1) := by
      intro n
      have hcongr : (∫ t in (0 : ℝ)..1, F n t) =
          (1 / ((n + 1 : ℕ) : ℝ)) *
            ((1 / (s ! : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) * (-Real.log t) ^ s) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [F]
        ring
      rw [hcongr, alternating_sum_pow_succ_eq_integral n s]
    have htarget : (∫ t in (0 : ℝ)..1, f t) = ((s + 1 : ℕ) : ℝ) := by
      have hf_eq : (∫ t in (0 : ℝ)..1, f t) =
          (1 / (s ! : ℝ)) * ((-1 : ℝ) ^ (s + 1) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ 0 * Real.log t ^ (s + 1)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [f]
        rw [pow_zero, one_mul, show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]
      rw [hf_eq, integral_one_sub_pow_mul_log_pow 0 (s + 1)]
      simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, pow_zero,
        mul_one, Nat.cast_zero, zero_add, one_pow, div_one]
      have hsign : (-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hs_ne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      calc
        (1 / (s ! : ℝ)) * ((-1 : ℝ) ^ (s + 1) * (((s + 1)! : ℝ) * (1 * (-1 : ℝ) ^ (s + 1)))) =
            (((s + 1)! : ℝ) / (s ! : ℝ)) * ((-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1)) := by ring
        _ = ((s + 1 : ℕ) : ℝ) := by
          rw [hsign, mul_one, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hs_ne]
    rw [htarget] at hsum_int
    exact hsum_int.congr_fun fun n ↦ (hterm n).symm

/-- For every $r \in \mathbb{N}$, the series
$\sum_{n=0}^\infty \frac{1}{n + 1} \sum_{k=0}^{n+1} \binom{n+1}{k} \frac{(-1)^k}{(k + 1)^r}$
is summable. -/
theorem summable_one_div_mul_alternating_sum_pow (r : ℕ) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r) :=
  (hasSum_one_div_mul_alternating_sum_pow r).summable

/-- For every $r \in \mathbb{N}$,
$\sum_{n=0}^\infty \frac{1}{n + 1} \sum_{k=0}^{n+1} \binom{n+1}{k} \frac{(-1)^k}{(k + 1)^r} = r$. -/
theorem tsum_one_div_mul_alternating_sum_pow (r : ℕ) :
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r) =
      (r : ℝ) :=
  (hasSum_one_div_mul_alternating_sum_pow r).tsum_eq

/-- For every $r \in \mathbb{N}$, the $\mathbb{N}_+$-indexed series
$\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^r}$
has sum $r$. -/
theorem hasSum_pnat_one_div_mul_alternating_sum_pow (r : ℕ) :
    HasSum (fun n : ℕ+ ↦ 1 / (n : ℝ) *
      ∑ k ∈ Finset.range ((n : ℕ) + 1),
        ((n : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r) (r : ℝ) := by
  have h := (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) *
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r)
    (m := (r : ℝ))).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using h (by
    simpa only [Nat.cast_add, Nat.cast_one] using hasSum_one_div_mul_alternating_sum_pow r)

/-- For every $r \in \mathbb{N}$, the $\mathbb{N}_+$-indexed series
$\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^r}$
is summable. -/
theorem summable_pnat_one_div_mul_alternating_sum_pow (r : ℕ) :
    Summable (fun n : ℕ+ ↦ 1 / (n : ℝ) *
      ∑ k ∈ Finset.range ((n : ℕ) + 1),
        ((n : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r) :=
  (hasSum_pnat_one_div_mul_alternating_sum_pow r).summable

/-- For every $r \in \mathbb{N}$,
$\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^r} = r$. -/
theorem tsum_pnat_one_div_mul_alternating_sum_pow (r : ℕ) :
    (∑' n : ℕ+, 1 / (n : ℝ) *
      ∑ k ∈ Finset.range ((n : ℕ) + 1),
        ((n : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ r) = (r : ℝ) :=
  (hasSum_pnat_one_div_mul_alternating_sum_pow r).tsum_eq

end Papers.arxiv_2212_14850
