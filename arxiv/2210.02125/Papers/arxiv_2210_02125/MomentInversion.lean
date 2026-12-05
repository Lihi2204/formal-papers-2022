module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.MomentsAndBeta
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Moment Integrals and Moment-Matching Density Recovery (`arXiv:2210.02125v1`)

This module provides the analytic moment-inversion toolkit for Section 3 (Corollary 4
) of:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

1. **Logarithmic moment integrals (Section 3, line 422 of `Gilbert.tex`)**:
   * `continuous_pow_mul_log_pow_of_le`: for $b \le a$, $x \mapsto x^a (\log x)^b$ is continuous
     on all of $\mathbb{R}$.
   * `integral_pow_mul_log_pow_eq`: for all $a, b \in \mathbb{N}$,
     $$\int_0^1 x^a (\log x)^b \, dx = (-1)^b \frac{b!}{(a + 1)^{b + 1}}.$$
2. **CDF and Hausdorff moment-matching nonnegativity & density recovery on $[0, 1]$**:
   * `chordalProductCDF`, `measureReal_chordalProduct_le_eq_chordalProductCDF`: canonical CDF of
     the chordal product determinant via `betaProductMeasure`.
   * `nonnegOn_Icc_of_forall_integral_pow_eq`: any continuous function $f_0$ on $\mathbb{R}$ whose
     polynomial moments on $[0, 1]$ match those of `betaProductMeasure M T` is automatically
     nonnegative on $[0, 1]$ (via Weierstrass polynomial approximation).
   * `betaProductMeasure_eq_withDensity_and_cdf_eq` and
     `betaProductMeasure_eq_withDensity_and_cdf_eq_integral`: Hausdorff moment determinacy yields
     the exact Lebesgue density $\mathbf{1}_{(0, 1)} f_0$ and integral CDF representation.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Complex Matrix Real Set Filter Topology
open scoped ENNReal NNReal Real Interval Polynomial
open TauCeti (finiteGrassmannian)

/-! ### 1. Logarithmic Moment Integrals -/

/-- Continuity of $x \mapsto x^k \log x$ on $\mathbb{R}$ for $k \ge 1$. -/
lemma continuous_pow_mul_log {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fun x : ℝ ↦ x ^ k * Real.log x) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hfun : (fun x : ℝ ↦ x ^ k * Real.log x) =
      (fun x : ℝ ↦ x ^ (k - 1) * (x * Real.log x)) := by
    ext x
    conv_lhs => rw [hk_eq, pow_succ, mul_assoc]
  rw [hfun]
  exact (continuous_pow (k - 1)).mul Real.continuous_mul_log

/-- Continuity of $x \mapsto x^k (\log x)^2$ on $\mathbb{R}$ for $k \ge 2$. -/
lemma continuous_pow_mul_log_sq {k : ℕ} (hk : 2 ≤ k) :
    Continuous (fun x : ℝ ↦ x ^ k * (Real.log x) ^ 2) := by
  have hk_eq : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
  have hfun : (fun x : ℝ ↦ x ^ k * (Real.log x) ^ 2) =
      (fun x : ℝ ↦ x ^ (k - 2) * (x * Real.log x) ^ 2) := by
    ext x
    conv_lhs => rw [hk_eq, pow_add]
    ring
  rw [hfun]
  exact (continuous_pow (k - 2)).mul (Real.continuous_mul_log.pow 2)

/-- Continuity of $x \mapsto x^a (\log x)^b$ on all of $\mathbb{R}$ whenever $b \le a$. -/
lemma continuous_pow_mul_log_pow_of_le {a b : ℕ} (hba : b ≤ a) :
    Continuous (fun x : ℝ ↦ x ^ a * (Real.log x) ^ b) := by
  have hfun : (fun x : ℝ ↦ x ^ a * (Real.log x) ^ b) =
      fun x : ℝ ↦ x ^ (a - b) * (x * Real.log x) ^ b := by
    ext x
    conv_lhs => rw [← Nat.sub_add_cancel hba, pow_add, mul_assoc, ← mul_pow]
  rw [hfun]
  exact (continuous_pow (a - b)).mul (Real.continuous_mul_log.pow b)

/-- Continuity of $x \mapsto x^{a + 1} (\log x)^b$ on $[0, \infty)$ for all $a, b \in \mathbb{N}$.
-/
lemma continuousOn_pow_succ_mul_log_pow (a b : ℕ) :
    ContinuousOn (fun x : ℝ ↦ x ^ (a + 1) * (Real.log x) ^ b) (Set.Ici 0) := by
  rcases eq_zero_or_pos b with rfl | hb
  · simpa using (continuous_pow (a + 1)).continuousOn
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have ha_pos : (0 : ℝ) < (a + 1 : ℝ) := by positivity
    have hab_pos : (0 : ℝ) < (a + 1 : ℝ) / (b : ℝ) := div_pos ha_pos hb_pos
    have hcomp : ContinuousOn
        (fun x : ℝ ↦ ((b : ℝ) / (a + 1 : ℝ)) ^ b *
          (x ^ ((a + 1 : ℝ) / (b : ℝ)) * Real.log (x ^ ((a + 1 : ℝ) / (b : ℝ)))) ^ b)
        (Set.Ici 0) := by
      refine continuousOn_const.mul ?_
      have hg : Continuous (fun u : ℝ ↦ (u * Real.log u) ^ b) :=
        Real.continuous_mul_log.pow b
      have hr : ContinuousOn (fun x : ℝ ↦ x ^ ((a + 1 : ℝ) / (b : ℝ))) (Set.Ici 0) :=
        continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hab_pos.le)
      exact hg.comp_continuousOn hr
    refine hcomp.congr (fun x hx ↦ ?_)
    dsimp only
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
    · simp [Real.zero_rpow hab_pos.ne', hb.ne']
    · rw [Real.log_rpow hx_pos, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ _),
        ← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hb_pos.ne']
      have hcast : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast, ← hcast]
      have hdiv : ((b : ℝ) / (a + 1 : ℝ)) ^ b * ((a + 1 : ℝ) / (b : ℝ)) ^ b = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ ha_pos.ne', div_self hb_pos.ne', one_pow]
      calc x ^ (a + 1) * (Real.log x) ^ b
          = (((b : ℝ) / (a + 1 : ℝ)) ^ b * ((a + 1 : ℝ) / (b : ℝ)) ^ b) *
              (x ^ (a + 1) * (Real.log x) ^ b) := by rw [hdiv, one_mul]
        _ = ((b : ℝ) / (a + 1 : ℝ)) ^ b *
              (x ^ (a + 1) * (((a + 1 : ℝ) / (b : ℝ)) ^ b * (Real.log x) ^ b)) := by ring

/-- Explicit antiderivative of $x \mapsto x^a (\log x)^b$ on $(0, \infty)$:
$$F_{a, b}(x) = x^{a + 1} \sum_{k=0}^b
  \frac{(-1)^{b - k} b!}{k! (a + 1)^{b + 1 - k}} (\log x)^k.$$ -/
noncomputable def logPowAntideriv (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    ((-1 : ℝ) ^ (b - k) * (b.factorial : ℝ) /
      ((k.factorial : ℝ) * (a + 1 : ℝ) ^ (b + 1 - k))) *
      (x ^ (a + 1) * (Real.log x) ^ k)

@[simp]
lemma logPowAntideriv_zero (a b : ℕ) : logPowAntideriv a b 0 = 0 := by
  simp [logPowAntideriv]

@[simp]
lemma logPowAntideriv_one (a b : ℕ) :
    logPowAntideriv a b 1 = (-1 : ℝ) ^ b * (b.factorial : ℝ) / (a + 1 : ℝ) ^ (b + 1) := by
  unfold logPowAntideriv
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [Real.log_one, zero_pow hk0]
  · simp

lemma continuousOn_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

lemma continuousOn_logPowAntideriv (a b : ℕ) :
    ContinuousOn (logPowAntideriv a b) (Set.Ici 0) := by
  unfold logPowAntideriv
  exact continuousOn_finset_sum_fun _ (fun k _ ↦
    continuousOn_const.mul (continuousOn_pow_succ_mul_log_pow a k))

/-- Derivative of `logPowAntideriv a b` at $x > 0$ equals $x^a (\log x)^b$. -/
lemma hasDerivAt_logPowAntideriv (a b : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logPowAntideriv a b) (x ^ a * (Real.log x) ^ b) x := by
  induction b with
  | zero =>
    have hfun : logPowAntideriv a 0 = fun y : ℝ ↦ (1 / (a + 1 : ℝ)) * y ^ (a + 1) := by
      ext y
      simp [logPowAntideriv]
    rw [hfun]
    have hd := ((hasDerivAt_pow (a + 1) x).const_mul (1 / (a + 1 : ℝ)))
    convert hd using 1
    push_cast
    have ha : (a + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have hsplit : logPowAntideriv a (b + 1) =
        fun y : ℝ ↦
          (1 / (a + 1 : ℝ)) * (y ^ (a + 1) * (Real.log y) ^ (b + 1)) -
            ((b + 1 : ℝ) / (a + 1 : ℝ)) * logPowAntideriv a b y := by
      ext y
      unfold logPowAntideriv
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
        Nat.add_sub_cancel_left (b + 1) 1, pow_one,
        div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b + 1))),
        Finset.mul_sum]
      have hsum :
          ∑ k ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ (b + 1 - k) * ((b + 1).factorial : ℝ) /
              ((k.factorial : ℝ) * (a + 1 : ℝ) ^ (b + 1 + 1 - k)) *
              (y ^ (a + 1) * (Real.log y) ^ k) =
          -(∑ k ∈ Finset.range (b + 1),
            ((b + 1 : ℝ) / (a + 1 : ℝ)) *
              ((-1 : ℝ) ^ (b - k) * (b.factorial : ℝ) /
                ((k.factorial : ℝ) * (a + 1 : ℝ) ^ (b + 1 - k)) *
                (y ^ (a + 1) * (Real.log y) ^ k))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub1 : b + 1 - k = (b - k) + 1 := Nat.succ_sub hkb
        have hsub2 : b + 1 + 1 - k = (b + 1 - k) + 1 := Nat.succ_sub (Nat.le_succ_of_le hkb)
        have ha : (a + 1 : ℝ) ≠ 0 := by positivity
        have hk_fac : (k.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hsub2, pow_succ (a + 1 : ℝ) (b + 1 - k), hsub1, pow_succ (-1 : ℝ) (b - k),
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hsum]
      ring
    rw [hsplit]
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (a + 1))
        (((a + 1 : ℕ) : ℝ) * x ^ (a + 1 - 1)) x :=
      hasDerivAt_pow (a + 1) x
    have hd_log : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (b + 1))
        (((b + 1 : ℕ) : ℝ) * (Real.log x) ^ (b + 1 - 1) * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').pow (b + 1)
    have hd_term := ((hd_pow.mul hd_log).const_mul (1 / (a + 1 : ℝ))).sub
      (ih.const_mul ((b + 1 : ℝ) / (a + 1 : ℝ)))
    convert hd_term using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have ha : (a + 1 : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx.ne'
    have hpow_mul : x ^ (a + 1) * x⁻¹ = x ^ a := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
    calc x ^ a * (Real.log x) ^ (b + 1)
        = (1 / (a + 1 : ℝ)) * ((a + 1 : ℝ) * x ^ a * (Real.log x) ^ (b + 1) +
            (b + 1 : ℝ) * (Real.log x) ^ b * (x ^ (a + 1) * x⁻¹)) -
          ((b + 1 : ℝ) / (a + 1 : ℝ)) * (x ^ a * (Real.log x) ^ b) := by
          rw [hpow_mul]
          field_simp
          ring
      _ = 1 / (a + 1 : ℝ) *
            ((a + 1 : ℝ) * x ^ a * (Real.log x) ^ (b + 1) +
              x ^ (a + 1) * ((b + 1 : ℝ) * (Real.log x) ^ b * x⁻¹)) -
          (b + 1 : ℝ) / (a + 1 : ℝ) * (x ^ a * (Real.log x) ^ b) := by ring

/-- Interval integrability of $x \mapsto x^a (\log x)^b$ on $[0, 1]$ for all $a, b \in \mathbb{N}$.
-/
lemma intervalIntegrable_pow_mul_log_pow (a b : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ a * (Real.log x) ^ b) volume 0 1 := by
  have hsign : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (-1 : ℝ) ^ b * (x ^ a * (Real.log x) ^ b) := by
    intro x hx
    have hxa : 0 ≤ x ^ a := pow_nonneg hx.1.le a
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    have hlog_neg : 0 ≤ (-1 : ℝ) * Real.log x := by linarith
    have hprod : (-1 : ℝ) ^ b * (Real.log x) ^ b = ((-1 : ℝ) * Real.log x) ^ b :=
      (mul_pow (-1 : ℝ) (Real.log x) b).symm
    calc 0 ≤ x ^ a * ((-1 : ℝ) * Real.log x) ^ b := mul_nonneg hxa (pow_nonneg hlog_neg b)
      _ = (-1 : ℝ) ^ b * (x ^ a * (Real.log x) ^ b) := by rw [← hprod]; ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (-1 : ℝ) ^ b * (x ^ a * (Real.log x) ^ b)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (_root_.intervalIntegral.integrableOn_deriv_of_nonneg
        (continuousOn_const.mul ((continuousOn_logPowAntideriv a b).mono (fun _ hx ↦ hx.1)))
        (fun _ hx ↦ (hasDerivAt_logPowAntideriv a b hx.1).const_mul ((-1 : ℝ) ^ b))
        hsign)
  have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfun : (fun x : ℝ ↦ x ^ a * (Real.log x) ^ b) =
      fun x : ℝ ↦ (-1 : ℝ) ^ b * ((-1 : ℝ) ^ b * (x ^ a * (Real.log x) ^ b)) := by
    ext x
    rw [← mul_assoc, hsq, one_mul]
  rw [hfun]
  exact hint.const_mul ((-1 : ℝ) ^ b)

/-- **Laplace-transform logarithmic moment integral formula**: for all $a, b \in \mathbb{N}$,
$$\int_0^1 x^a (\log x)^b \, dx = (-1)^b \frac{b!}{(a + 1)^{b + 1}}.$$ -/
theorem integral_pow_mul_log_pow_eq (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (Real.log x) ^ b) =
      (-1 : ℝ) ^ b * (b.factorial : ℝ) / (a + 1 : ℝ) ^ (b + 1) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((continuousOn_logPowAntideriv a b).mono (fun _ hx ↦ hx.1))
    (fun _ hx ↦ hasDerivAt_logPowAntideriv a b hx.1)
    (intervalIntegrable_pow_mul_log_pow a b)
  rw [hint, logPowAntideriv_one, logPowAntideriv_zero, sub_zero]

lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | cons c s hc ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons c s hc, f i x) =
        fun x ↦ f c x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf c (Finset.mem_cons_self c s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s hc ih =>
    have hrest : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_finset_sum_fun s (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons c s hc, f i x) =
        fun x ↦ f c x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons,
      intervalIntegral.integral_add (hf c (Finset.mem_cons_self c s)) hrest,
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

/-! ### 2. CDF and Hausdorff Moment-Matching Density Recovery on $[0, 1]$ -/

/-- Continuity of `W ↦ chordalProduct V₀ W` for any fixed $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$. -/
@[fun_prop]
lemma continuous_chordalProduct_right {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) :
    Continuous (fun W : finiteGrassmannian ℂ M T ↦ chordalProduct V₀ W) :=
  continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)

/-- The cumulative distribution function
$F_M(\delta; T) = \mathbb{P}(\det(I_M - B^H A A^H B) \le \delta)$ of the chordal product
determinant on $\mathbb{G}r(M, \mathbb{C}^T)$, defined via its canonical Beta-product law
`betaProductMeasure M T`. -/
noncomputable def chordalProductCDF (M T : ℕ) (δ : ℝ) : ℝ :=
  (betaProductMeasure M T).real (Set.Iic δ)

theorem chordalProductCDF_def (M T : ℕ) (δ : ℝ) :
    chordalProductCDF M T δ = (betaProductMeasure M T).real (Set.Iic δ) := rfl

/-- By `map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure`, for any fixed subspace
$V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$ with $2M \le T$, the Haar probability that a uniformly
chosen $W \in \mathbb{G}r(M, \mathbb{C}^T)$ satisfies $\mathrm{chordalProduct}(V_0, W) \le \delta$
equals `chordalProductCDF M T δ`. -/
theorem measureReal_chordalProduct_le_eq_chordalProductCDF {M T : ℕ} (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).real
        {W : finiteGrassmannian ℂ M T | chordalProduct V₀ W ≤ δ} =
      chordalProductCDF M T δ := by
  unfold chordalProductCDF
  rw [← map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure h2M V₀,
    Measure.real, Measure.real,
    Measure.map_apply (continuous_chordalProduct_right V₀).measurable measurableSet_Iic]
  rfl

private lemma integrable_of_continuous_of_support_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hμ] with y hy
  exact hC y hy

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_measure s (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- General Hausdorff moment-matching nonnegativity on $[0, 1]$: if $\mu$ is a finite Borel
measure supported on $[0, 1]$ and $f_0 : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$\int_0^1 x^n f_0(x) \, dx = \int x^n \, d\mu(x)$ for all $n \in \mathbb{N}$, then $f_0 \ge 0$
everywhere on $[0, 1]$. -/
theorem nonnegOn_Icc_of_forall_integral_pow_eq_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f₀ : ℝ → ℝ} (hf₀_cont : Continuous f₀)
    (hmom : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, x ^ n * f₀ x) = ∫ y, y ^ n ∂μ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x := by
  have hpoly_eq : ∀ P : ℝ[X],
      (∫ x in (0 : ℝ)..1, P.eval x * f₀ x) = ∫ y, P.eval y ∂μ := by
    intro P
    have hlhs : (fun x : ℝ ↦ P.eval x * f₀ x) =
        fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * (x ^ i * f₀ x)) := by
      ext x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrhs : (fun y : ℝ ↦ P.eval y) =
        fun y ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * y ^ i) := by
      ext y
      exact Polynomial.eval_eq_sum_range (p := P) y
    rw [hlhs, hrhs]
    have hint_lhs : ∀ i ∈ Finset.range (P.natDegree + 1),
        IntervalIntegrable (fun x : ℝ ↦ P.coeff i * (x ^ i * f₀ x)) volume 0 1 := fun i _ ↦
      (continuous_const.mul ((continuous_pow i).mul hf₀_cont)).intervalIntegrable 0 1
    have hint_rhs : ∀ i ∈ Finset.range (P.natDegree + 1),
        Integrable (fun y : ℝ ↦ P.coeff i * y ^ i) μ := fun i _ ↦
      integrable_of_continuous_of_support_Icc hμ_supp (continuous_const.mul (continuous_pow i))
    rw [intervalIntegral_finset_sum_fun _ hint_lhs, integral_finset_sum_measure _ hint_rhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_const_mul, hmom i]
  by_contra! hneg
  obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := hneg
  set m : ℝ := -f₀ x₀
  have hm_pos : 0 < m := neg_pos.mpr hx₀_lt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf₀_cont.continuousAt (m / 2)
    (by positivity)
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hf_neg : ∀ x : ℝ, |x - x₀| ≤ δ → f₀ x < -(m / 2) := by
    intro x hx
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hx hδ_lt
    have hfd := hδ₀ hdist
    rw [Real.dist_eq, abs_lt] at hfd
    dsimp only [m] at hfd ⊢
    linarith
  let φ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - x₀| / δ)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ le_max_left 0 _
  have hφ_le_zero : ∀ x, φ x * f₀ x ≤ 0 := by
    intro x
    by_cases hx : |x - x₀| ≤ δ
    · exact mul_nonpos_of_nonneg_of_nonpos (hφ_nonneg x)
        ((hf_neg x hx).le.trans (by linarith))
    · push Not at hx
      have h1 : 1 - |x - x₀| / δ ≤ 0 := by
        rw [sub_nonpos, one_le_div hδ_pos]
        exact hx.le
      simp [φ, h1]
  have hsub_bound : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ b - a = δ / 2 ∧
      ∀ x ∈ Set.Icc a b, φ x * f₀ x ≤ -(m / 4) := by
    by_cases hx₀ : x₀ ≤ 1 / 2
    · refine ⟨x₀, x₀ + δ / 2, hx₀_mem.1, by linarith, by linarith, by ring, fun x hx ↦ ?_⟩
      have hax : |x - x₀| ≤ δ / 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have hax' : |x - x₀| ≤ δ := hax.trans (by linarith)
      have hφ_ge : (1 / 2 : ℝ) ≤ φ x := by
        dsimp only [φ]
        refine le_max_of_le_right ?_
        have hdiv : |x - x₀| / δ ≤ 1 / 2 := by
          rw [div_le_iff₀ hδ_pos]
          linarith
        linarith
      have hfm : f₀ x ≤ -(m / 2) := (hf_neg x hax').le
      nlinarith
    · push Not at hx₀
      refine ⟨x₀ - δ / 2, x₀, by linarith, by linarith, hx₀_mem.2, by ring, fun x hx ↦ ?_⟩
      have hax : |x - x₀| ≤ δ / 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have hax' : |x - x₀| ≤ δ := hax.trans (by linarith)
      have hφ_ge : (1 / 2 : ℝ) ≤ φ x := by
        dsimp only [φ]
        refine le_max_of_le_right ?_
        have hdiv : |x - x₀| / δ ≤ 1 / 2 := by
          rw [div_le_iff₀ hδ_pos]
          linarith
        linarith
      have hfm : f₀ x ≤ -(m / 2) := (hf_neg x hax').le
      nlinarith
  obtain ⟨a, b, ha0, hab, hb1, hba_len, hsub_le⟩ := hsub_bound
  have hint_φf : ∀ u v : ℝ, IntervalIntegrable (fun x ↦ φ x * f₀ x) volume u v := fun u v ↦
    (hφ_cont.mul hf₀_cont).intervalIntegrable u v
  have hint_0a : (∫ x in (0 : ℝ)..a, φ x * f₀ x) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on ha0 (hint_φf 0 a)
      (continuous_const.intervalIntegrable 0 a) (fun x _ ↦ hφ_le_zero x)
    simpa using h
  have hint_b1 : (∫ x in b..1, φ x * f₀ x) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on hb1 (hint_φf b 1)
      (continuous_const.intervalIntegrable b 1) (fun x _ ↦ hφ_le_zero x)
    simpa using h
  have hint_ab : (∫ x in a..b, φ x * f₀ x) ≤ -(m * δ / 8) := by
    have h := intervalIntegral.integral_mono_on hab (hint_φf a b)
      (continuous_const.intervalIntegrable a b) hsub_le
    rw [intervalIntegral.integral_const, smul_eq_mul, hba_len] at h
    linarith
  have hint_01_neg : (∫ x in (0 : ℝ)..1, φ x * f₀ x) ≤ -(m * δ / 8) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_φf 0 a) (hint_φf a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hint_φf 0 a).trans (hint_φf a b)) (hint_φf b 1)
    linarith
  set M₀ : ℝ := ∫ x in (0 : ℝ)..1, |f₀ x|
  have hM₀_nonneg : 0 ≤ M₀ :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ ↦ abs_nonneg (f₀ x))
  set η : ℝ := (m * δ / 8) / (2 * (M₀ + 2))
  have hη_pos : 0 < η := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ_cont.continuousOn η hη_pos
  let Q : ℝ[X] := P + Polynomial.C η
  have hQ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q.eval x := by
    intro x hx
    have hPx := (abs_lt.mp (hP x hx)).1
    have hQx : Q.eval x = P.eval x + η := by
      dsimp only [Q]
      simp
    linarith [hφ_nonneg x]
  have hQ_int_mu : 0 ≤ ∫ y, Q.eval y ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hμ_supp] with y hy
    exact hQ_nonneg y hy
  have hQ_err : (∫ x in (0 : ℝ)..1, (Q.eval x - φ x) * f₀ x) ≤ (2 * η) * M₀ := by
    have hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1, (Q.eval x - φ x) * f₀ x ≤ (2 * η) * |f₀ x| := by
      intro x hx
      have hdiff : |Q.eval x - φ x| < 2 * η := by
        have hQx : Q.eval x - φ x = (P.eval x - φ x) + η := by
          dsimp only [Q]
          simp
          ring
        rw [hQx]
        calc |(P.eval x - φ x) + η|
            ≤ |P.eval x - φ x| + |η| := abs_add_le _ _
          _ < η + η := add_lt_add_of_lt_of_le (hP x hx) (le_of_eq (abs_of_pos hη_pos))
          _ = 2 * η := by ring
      calc (Q.eval x - φ x) * f₀ x
          ≤ |(Q.eval x - φ x) * f₀ x| := le_abs_self _
        _ = |Q.eval x - φ x| * |f₀ x| := abs_mul _ _
        _ ≤ (2 * η) * |f₀ x| := mul_le_mul_of_nonneg_right hdiff.le (abs_nonneg _)
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (Q.eval x - φ x) * f₀ x) volume 0 1 :=
      ((Q.continuous.sub hφ_cont).mul hf₀_cont).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (2 * η) * |f₀ x|) volume 0 1 :=
      (continuous_const.mul hf₀_cont.abs).intervalIntegrable 0 1
    calc (∫ x in (0 : ℝ)..1, (Q.eval x - φ x) * f₀ x)
        ≤ ∫ x in (0 : ℝ)..1, (2 * η) * |f₀ x| :=
          intervalIntegral.integral_mono_on zero_le_one hi1 hi2 hmono
      _ = (2 * η) * M₀ := intervalIntegral.integral_const_mul _ _
  have h2ηM : (2 * η) * M₀ < m * δ / 8 := by
    have hmul : (2 * η) * M₀ = (m * δ / 8) * (M₀ / (M₀ + 2)) := by
      dsimp only [η]
      have hden : M₀ + 2 ≠ 0 := by linarith
      field_simp
    have hfrac : M₀ / (M₀ + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    rw [hmul]
    exact mul_lt_of_lt_one_right (by positivity) hfrac
  have hsplit : (∫ x in (0 : ℝ)..1, Q.eval x * f₀ x) =
      (∫ x in (0 : ℝ)..1, φ x * f₀ x) + ∫ x in (0 : ℝ)..1, (Q.eval x - φ x) * f₀ x := by
    have hi_diff : IntervalIntegrable (fun x : ℝ ↦ (Q.eval x - φ x) * f₀ x) volume 0 1 :=
      ((Q.continuous.sub hφ_cont).mul hf₀_cont).intervalIntegrable 0 1
    have hadd := intervalIntegral.integral_add (hint_φf 0 1) hi_diff
    rw [← hadd]
    refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
    ring
  have hQ_neg : (∫ x in (0 : ℝ)..1, Q.eval x * f₀ x) < 0 := by linarith
  rw [hpoly_eq Q] at hQ_neg
  linarith

/-- Specialization of `nonnegOn_Icc_of_forall_integral_pow_eq_measure` to `betaProductMeasure M T`:
any continuous function $f_0 : \mathbb{R} \to \mathbb{R}$ matching all nonnegative integer moments
$\mathcal{M}_n(T, M)$ on $[0, 1]$ is automatically nonnegative on $[0, 1]$. -/
theorem nonnegOn_Icc_of_forall_integral_pow_eq {M T : ℕ} (h2M : 2 * M ≤ T)
    {f₀ : ℝ → ℝ} (hf₀_cont : Continuous f₀)
    (hmom : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1, x ^ n * f₀ x) = chordalProductMomentFormula M T (n : ℝ)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  refine nonnegOn_Icc_of_forall_integral_pow_eq_measure (μ := betaProductMeasure M T)
    (ae_iff.mp (ae_mem_Icc_betaProductMeasure h2M)) hf₀_cont fun n ↦ ?_
  rw [hmom n, integral_pow_betaProductMeasure h2M n]

/-- General Hausdorff moment-matching density characterization on $[0, 1]$: if
$f_0 : \mathbb{R} \to \mathbb{R}$ is continuous on $\mathbb{R}$, nonnegative on $(0, 1)$, and
satisfies $\int_0^1 x^n f_0(x) \, dx = \mathrm{chordalProductMomentFormula} M T n$ for all
$n \in \mathbb{N}$ ($2M \le T$), then the probability density function
$f(x) = \mathbf{1}_{(0, 1)}(x) f_0(x)$ satisfies
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) = betaProductMeasure M T`, and for any
antiderivative $F$ of $f_0$ on $[0, 1]$ with $F(0) = 0$ and $\delta \in [0, 1]$,
`chordalProductCDF M T δ = F δ`. -/
theorem betaProductMeasure_eq_withDensity_and_cdf_eq {M T : ℕ} (h2M : 2 * M ≤ T)
    {f₀ F : ℝ → ℝ} (hf₀_cont : Continuous f₀)
    (hf₀_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f₀ x)
    (hmom : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1, x ^ n * f₀ x) = chordalProductMomentFormula M T (n : ℝ))
    (hF_cont : ContinuousOn F (Set.Icc 0 1)) (hF0 : F 0 = 0)
    (hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f₀ x) x) :
    let f : ℝ → ℝ := Set.indicator (Set.Ioo 0 1) f₀
    volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) = betaProductMeasure M T ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 1, chordalProductCDF M T δ = F δ := by
  intro f
  have hf_meas : Measurable f := hf₀_cont.measurable.indicator measurableSet_Ioo
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp [f, hx, hf₀_nonneg x hx]
    · simp [f, hx]
  have hint_Ioo : ∀ (n : ℕ),
      (∫ x, x ^ n * f x) = ∫ x in (0 : ℝ)..1, x ^ n * f₀ x := by
    intro n
    have h1 : (fun x : ℝ ↦ x ^ n * f x) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ x ^ n * f₀ x) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f, hx]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hprob_int : (∫ x, f x) = 1 := by
    have h0 := hmom 0
    have hmom0 : chordalProductMomentFormula M T 0 = 1 := by
      rw [chordalProductMomentFormula_def]
      simp only [add_zero]
      refine Finset.prod_eq_one (fun j hj ↦ ?_)
      have hjM : j < M := Finset.mem_range.mp hj
      have hTMj : (0 : ℝ) < ((T - M - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hTj : (0 : ℝ) < ((T - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [mul_comm (Real.Gamma (T - M - j : ℕ))]
      exact div_self (mul_ne_zero (Real.Gamma_pos_of_pos hTj).ne'
        (Real.Gamma_pos_of_pos hTMj).ne')
    simpa [hmom0] using (hint_Ioo 0).trans h0
  have hf_int_on : IntegrableOn f₀ (Set.Ioo 0 1) volume :=
    (hf₀_cont.intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self
  have hf_integrable : Integrable f volume := by
    simpa [f] using hf_int_on.integrable_indicator measurableSet_Ioo
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_univ : ν Set.univ = 1 := by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_integrable
        (Filter.Eventually.of_forall hf_nonneg), hprob_int, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  have hν_supp : ν (Set.Icc 0 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine (lintegral_eq_zero_iff (hf_meas.ennreal_ofReal)).mpr
      ((ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall (fun x hx ↦ ?_)))
    have hx' : x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hx (Set.Ioo_subset_Icc_self h)
    simp [f, hx']
  have hbeta_supp : (betaProductMeasure M T) (Set.Icc 0 1)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Icc_betaProductMeasure h2M)
  have hν_eq : ν = betaProductMeasure M T := by
    refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
      hν_supp hbeta_supp (fun n ↦ ?_)
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)),
      integral_pow_betaProductMeasure h2M n]
    have hsmul : (fun x : ℝ ↦ (ENNReal.ofReal (f x)).toReal • x ^ n) =
        (fun x : ℝ ↦ x ^ n * f x) := by
      ext x
      rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]
    rw [hsmul, hint_Ioo n, hmom n]
  refine ⟨hν_eq, fun δ hδ ↦ ?_⟩
  unfold chordalProductCDF
  rw [← hν_eq, Measure.real, withDensity_apply _ measurableSet_Iic,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_integrable.restrict
      (Filter.Eventually.of_forall hf_nonneg),
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg hf_nonneg)]
  have hIic : (∫ x in Set.Iic δ, f x) = ∫ x in (0 : ℝ)..δ, f₀ x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    have hae_eq : (Set.Iic δ).indicator f =ᵐ[volume] (Set.Ioo (0 : ℝ) δ).indicator f₀ := by
      have hsymm : ({δ} : Set ℝ)ᶜ ⊆
          {x | (Set.Iic δ).indicator f x = (Set.Ioo (0 : ℝ) δ).indicator f₀ x} := by
        intro x hx
        have hxne : x ≠ δ := by simpa using hx
        by_cases h1 : x ∈ Set.Ioo (0 : ℝ) δ
        · have h2 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1.1, lt_of_lt_of_le h1.2 hδ.2⟩
          have h3 : x ∈ Set.Iic δ := h1.2.le
          simp [f, h1, h2, h3]
        · by_cases h3 : x ∈ Set.Iic δ
          · have h2 : x ∉ Set.Ioo (0 : ℝ) 1 := by
              intro h2
              exact h1 ⟨h2.1, lt_of_le_of_ne h3 hxne⟩
            simp [f, h1, h2, h3]
          · simp [f, h1, h3]
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨({δ} : Set ℝ)ᶜ,
          MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton δ), hsymm⟩
    rw [MeasureTheory.integral_congr_ae hae_eq,
      MeasureTheory.integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le hδ.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIic,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.1
      (hF_cont.mono (Set.Icc_subset_Icc_right hδ.2))
      (fun x hx ↦ hF_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 hδ.2⟩)
      (hf₀_cont.intervalIntegrable 0 δ),
    hF0, sub_zero]

/-- Continuous moment-matching density & integral-CDF characterization without pre-assuming
nonnegativity: if $f_0 : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$\int_0^1 x^n f_0(x) \, dx = \mathrm{chordalProductMomentFormula}\ M\ T\ n$ for all
$n \in \mathbb{N}$ ($2M \le T$), then $f_0 \ge 0$ on $[0, 1]$, `betaProductMeasure M T` has
Lebesgue density $\mathbf{1}_{(0, 1)} f_0$, and `chordalProductCDF M T δ = ∫ x in 0..δ, f₀ x`
for all $\delta \in [0, 1]$. -/
theorem betaProductMeasure_eq_withDensity_and_cdf_eq_integral {M T : ℕ} (h2M : 2 * M ≤ T)
    {f₀ : ℝ → ℝ} (hf₀_cont : Continuous f₀)
    (hmom : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1, x ^ n * f₀ x) = chordalProductMomentFormula M T (n : ℝ)) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x) ∧
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioo 0 1) f₀ x)) =
        betaProductMeasure M T) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 1, chordalProductCDF M T δ = ∫ x in (0 : ℝ)..δ, f₀ x := by
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x :=
    nonnegOn_Icc_of_forall_integral_pow_eq h2M hf₀_cont hmom
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f₀ s
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf₀_cont.intervalIntegrable 0 x)
      (hf₀_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf₀_cont.continuousAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hmain := betaProductMeasure_eq_withDensity_and_cdf_eq h2M hf₀_cont
    (fun x hx ↦ hnonneg x (Set.Ioo_subset_Icc_self hx)) hmom hF_cont.continuousOn
    (by simp [F]) (fun x _ ↦ hF_deriv x)
  exact ⟨hnonneg, hmain.1, hmain.2⟩

end Papers.arxiv_2210_02125
