module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.MM1QueueUnbiasedness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Full M/M/1 FCFS Queue Model, Random Interarrival Unbiasedness, and Classical WD Equivalence

Completes Section 3.3 ("ISWD estimator in M/M/1 FCFS queue") of Cheng Jie and Michael C. Fu,
*Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v1`) under standard
Lean axioms:
1. **Joint measurability** (`measurable_fcfsSystemTime`): joint Borel measurability of
   $(X, A) \mapsto T_N(X, A)$ on $(\mathbb{R}^N) \times (\mathbb{R}^N)$.
2. **Uniform moment bounds** (`norm_integral_fcfsSystemTime_exp_le`,
   `norm_integral_mm1ExpIswdEstimator_le`): parameter- and interarrival-uniform bounds
   $\|\mathbb{E}[T_N(\mathbf{X}, \mathbf{A})]\| \le N\theta$ and
   $\|\mathbb{E}[\widehat{\mathrm{ISWD}}(\mathbf{X}, \mathbf{A})]\| \le 3N^2$ for all
   $\theta > 0$ and $A \ge 0$.
3. **Random-interarrival and genuine M/M/1 unbiasedness** (`hasDerivAt_mm1_random_interarrival`,
   `hasDerivAt_mm1_exp_interarrival`): dominated differentiation across random interarrival
   vectors $\mathbf{A}$, specialized to i.i.d. $\mathrm{Exp}(\eta)$ interarrival times.
4. **Classical WD estimator unbiasedness and probability-space equivalence**
   (`hasDerivAt_integral_fcfsSystemTime_exp_wd`, `mm1_wd_eq_iswd_expectation`,
   `integral_mm1ExpIswd_prod_eq`, `mm1_exp_interarrival_wd_eq_iswd`,
   `hasDerivAt_mm1_exp_interarrival_wd`): unbiasedness of the classical weak-derivative estimator
   (Equation (16)) and equality of expectations with the single-run ISWD estimator
   (Equation (17)), both for fixed interarrivals and for full random-interarrival M/M/1 queues.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2209_13184

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

section JointMeasurabilityAndUniformBounds

/-- Joint measurability of `(X, A) ↦ fcfsSystemTime X A` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem measurable_fcfsSystemTime (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fcfsSystemTime p.1 p.2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fcfsSystemTime p.1 p.2) =
          fun p ↦ p.1 0 := funext fun p ↦ fcfsSystemTime_one p.1 p.2
      rw [h1]
      exact (measurable_pi_apply (0 : Fin 1)).comp measurable_fst
    | succ m =>
      have hrec : (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          fcfsSystemTime p.1 p.2) =
          fun p ↦ max 0 (fcfsSystemTime (fun i : Fin (m + 1) ↦ p.1 i.castSucc)
            (fun i : Fin (m + 1) ↦ p.2 i.castSucc) - p.2 ⟨m, by omega⟩) +
            p.1 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
        funext fun p ↦ fcfsSystemTime_succ_succ p.1 p.2
      rw [hrec]
      have hproj1 : Measurable (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          fun i : Fin (m + 1) ↦ p.1 i.castSucc) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst
      have hproj2 : Measurable (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          fun i : Fin (m + 1) ↦ p.2 i.castSucc) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
      exact (measurable_const.max ((ih.comp (hproj1.prodMk hproj2)).sub
        ((measurable_pi_apply ⟨m, by omega⟩).comp measurable_snd))).add
        ((measurable_pi_apply ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).comp measurable_fst)

private lemma exponentialPDFReal_eq_mul_expMomentKernel (r y : ℝ) :
    exponentialPDFReal r y = r * expMomentKernel r 0 y := by
  by_cases hy : 0 ≤ y <;> simp [exponentialPDFReal, gammaPDFReal, expMomentKernel_apply, hy]

private lemma prodDensity_exponentialPDFReal_eq {N : ℕ} (r : ℝ) (x : Fin N → ℝ) :
    prodDensity (fun _ y ↦ exponentialPDFReal r y) x =
      r ^ N * ∏ j : Fin N, expMomentKernel r 0 (x j) := by
  simp only [prodDensity_apply, exponentialPDFReal_eq_mul_expMomentKernel, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin]

private lemma fcfsSystemTime_mul_prod_expMomentKernel_le {N : ℕ} (r : ℝ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (deg : Fin N → ℕ)
    {x : Fin N → ℝ} (hx : ∀ j : Fin N, 0 ≤ x j) :
    fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel r (deg j) (x j) ≤
      ∑ k : Fin N, ∏ j : Fin N, expMomentKernel r (deg j + if j = k then 1 else 0) (x j) := by
  have hp_nonneg : 0 ≤ ∏ j : Fin N, expMomentKernel r (deg j) (x j) :=
    prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _
  calc
    fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel r (deg j) (x j) ≤
        (∑ k : Fin N, x k) * ∏ j : Fin N, expMomentKernel r (deg j) (x j) :=
      mul_le_mul (fcfsSystemTime_le_sum hx hA) le_rfl hp_nonneg (sum_nonneg fun k _ ↦ hx k)
    _ = ∑ k : Fin N, x k * ∏ j : Fin N, expMomentKernel r (deg j) (x j) := sum_mul _ _ _
    _ = ∑ k : Fin N, ∏ j : Fin N, expMomentKernel r (deg j + if j = k then 1 else 0) (x j) :=
      sum_congr rfl fun k _ ↦ mul_prod_expMomentKernel_eq r deg k (hx k)

private lemma integrable_fcfsSystemTime_mul_prod_expMomentKernel {N : ℕ} {r : ℝ} (hr : 0 < r)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (deg : Fin N → ℕ) :
    Integrable (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel r (deg j) (x j)) := by
  have hm : AEStronglyMeasurable (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel r (deg j) (x j)) volume := by
    have hk : ∀ j : Fin N, Measurable (fun y : ℝ ↦ expMomentKernel r (deg j) y) := fun j ↦
      Measurable.ite measurableSet_Ici
        ((measurable_id.pow_const _).mul (measurable_const.mul measurable_id).neg.exp)
        measurable_const
    exact ((measurable_fcfsSystemTime_left N A).mul
      (Finset.measurable_prod univ fun j _ ↦
        (hk j).comp (measurable_pi_apply j))).aestronglyMeasurable
  have hint_dom : Integrable (fun x : Fin N → ℝ ↦ ∑ k : Fin N,
      ∏ j : Fin N, expMomentKernel r (deg j + if j = k then 1 else 0) (x j)) :=
    integrable_sum univ fun k _ ↦ integrable_prod_expMomentKernel hr _
  refine hint_dom.mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : ∀ j : Fin N, 0 ≤ x j
  · have hp_nonneg : 0 ≤ ∏ j : Fin N, expMomentKernel r (deg j) (x j) :=
      prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg (fcfsSystemTime_nonneg hx) hp_nonneg)]
    exact fcfsSystemTime_mul_prod_expMomentKernel_le r hA deg hx
  · push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    have hk0 : expMomentKernel r (deg j₀) (x j₀) = 0 := by
      simp [expMomentKernel_apply, not_le.mpr hj₀]
    rw [prod_eq_zero (mem_univ j₀) hk0, mul_zero, norm_zero]
    exact sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _

private lemma integral_prod_expMomentKernel_single {N : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin N) :
    ∫ x : Fin N → ℝ, ∏ j : Fin N, expMomentKernel r (if j = k then 1 else 0) (x j) =
      (r⁻¹) ^ (N + 1) := by
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun j y ↦ expMomentKernel r (if j = k then 1 else 0) y)]
  have hfac : ∀ j : Fin N,
      ∫ y : ℝ, expMomentKernel r (if j = k then 1 else 0) y =
        r⁻¹ * (if j = k then r⁻¹ else 1) := fun j ↦ by
    rw [integral_expMomentKernel hr _]
    by_cases hjk : j = k
    · subst hjk; simp [pow_two]
    · simp [hjk]
  simp_rw [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_ite_eq' univ k (fun _ ↦ r⁻¹), mem_univ, ite_true, ← pow_succ]

/-- Uniform linear expectation bound for the M/M/1 FCFS system time under i.i.d. exponential
service times with mean `t > 0` and nonnegative interarrival times. -/
theorem norm_integral_fcfsSystemTime_exp_le {N : ℕ} {t : ℝ} (ht : 0 < t)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    ‖∫ x : Fin N → ℝ,
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤
      (N : ℝ) * t := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  let dom : (Fin N → ℝ) → ℝ := fun x ↦
    ∑ k : Fin N, (t⁻¹) ^ N * ∏ j : Fin N, expMomentKernel t⁻¹ (if j = k then 1 else 0) (x j)
  have hint_dom : Integrable dom :=
    integrable_sum univ fun k _ ↦ (integrable_prod_expMomentKernel hr _).const_mul _
  have hbound : ∀ x : Fin N → ℝ,
      ‖fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤ dom x := by
    intro x
    by_cases hx : ∀ j : Fin N, 0 ≤ x j
    · have hp_nonneg : 0 ≤ prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x :=
        prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg hr (x j)
      rw [Real.norm_of_nonneg (mul_nonneg (fcfsSystemTime_nonneg hx) hp_nonneg),
        prodDensity_exponentialPDFReal_eq]
      dsimp only [dom]
      rw [mul_left_comm, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le _)
      simpa using fcfsSystemTime_mul_prod_expMomentKernel_le t⁻¹ hA (fun _ ↦ 0) hx
    · push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have hp0 : prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x = 0 :=
        prod_eq_zero (mem_univ j₀) (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
      rw [hp0, mul_zero, norm_zero]
      exact sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr.le _)
        (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _)
  have hint_val : ∫ x : Fin N → ℝ, dom x = (N : ℝ) * t := by
    simp only [dom]
    rw [integral_sum univ fun k _ ↦ (integrable_prod_expMomentKernel hr _).const_mul _]
    have hterm : ∀ k : Fin N,
        (∫ x : Fin N → ℝ,
          (t⁻¹) ^ N * ∏ j : Fin N, expMomentKernel t⁻¹ (if j = k then 1 else 0) (x j)) = t :=
      fun k ↦ by
        rw [integral_const_mul, integral_prod_expMomentKernel_single hr k, pow_succ, ← mul_assoc,
          inv_inv, inv_pow, inv_mul_cancel₀ (pow_ne_zero N ht.ne'), one_mul]
    rw [sum_congr rfl fun k _ ↦ hterm k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (norm_integral_le_of_norm_le hint_dom (Filter.Eventually.of_forall hbound)).trans
    (le_of_eq hint_val)

private noncomputable def iswdDomTerm {N : ℕ} (r : ℝ) (i k : Fin N) (x : Fin N → ℝ) : ℝ :=
  r ^ (N + 2) * ∏ j : Fin N,
    expMomentKernel r ((if j = k then 1 else 0) + (if j = i then 1 else 0)) (x j) +
  r ^ (N + 1) * ∏ j : Fin N, expMomentKernel r (if j = k then 1 else 0) (x j)

private lemma integrable_iswdDomTerm {N : ℕ} {r : ℝ} (hr : 0 < r) (i k : Fin N) :
    Integrable (iswdDomTerm r i k) :=
  ((integrable_prod_expMomentKernel hr _).const_mul _).add
    ((integrable_prod_expMomentKernel hr _).const_mul _)

private lemma integral_iswdDomTerm_le {N : ℕ} {r : ℝ} (hr : 0 < r) (i k : Fin N) :
    ∫ x : Fin N → ℝ, iswdDomTerm r i k x ≤ 3 := by
  dsimp only [iswdDomTerm]
  rw [integral_add ((integrable_prod_expMomentKernel hr _).const_mul _)
    ((integrable_prod_expMomentKernel hr _).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_expMomentKernel_single hr k]
  have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hsecond : r ^ (N + 1) * (r⁻¹) ^ (N + 1) = 1 := by rw [← mul_pow, hmul, one_pow]
  let deg : Fin N → ℕ := fun j ↦ (if j = k then 1 else 0) + (if j = i then 1 else 0)
  have hfirst_eq : ∫ x : Fin N → ℝ, ∏ j : Fin N, expMomentKernel r (deg j) (x j) =
      (∏ j : Fin N, (Nat.factorial (deg j) : ℝ)) * (r⁻¹) ^ (N + 2) := by
    rw [integral_fintype_prod_volume_eq_prod (f := fun j y ↦ expMomentKernel r (deg j) y)]
    have hfac : ∀ j : Fin N,
        ∫ y : ℝ, expMomentKernel r (deg j) y =
          (Nat.factorial (deg j) : ℝ) * (r⁻¹) ^ (deg j + 1) := fun j ↦ by
      rw [integral_expMomentKernel hr (deg j), div_eq_mul_inv, inv_pow]
    simp_rw [hfac, prod_mul_distrib, prod_pow_eq_pow_sum]
    have hdeg_sum : ∑ j : Fin N, (deg j + 1) = N + 2 := by
      simp only [deg, sum_add_distrib, sum_ite_eq' univ _ (fun _ ↦ 1), mem_univ, ite_true,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    rw [hdeg_sum]
  have hfact_le : ∏ j : Fin N, (Nat.factorial (deg j) : ℝ) ≤ 2 := by
    calc
      ∏ j : Fin N, (Nat.factorial (deg j) : ℝ) ≤
          ∏ j : Fin N, (if j = k then (2 : ℝ) else 1) := by
        refine prod_le_prod_real univ (fun j _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          by_cases hki : j = i
          · subst hki; simp [deg]
          · simp [deg, hki]
        · by_cases hji : j = i
          · subst hji; simp [deg, hjk]
          · simp [deg, hjk, hji]
      _ = 2 := by simp [prod_ite_eq' univ k (fun _ ↦ (2 : ℝ))]
  have hfirst_le : r ^ (N + 2) *
      ∫ x : Fin N → ℝ, ∏ j : Fin N, expMomentKernel r (deg j) (x j) ≤ 2 := by
    rw [hfirst_eq, mul_left_comm, ← mul_pow, hmul, one_pow, mul_one]
    exact hfact_le
  rw [hsecond]
  linarith

private lemma norm_coordIswd_le {N : ℕ} {t : ℝ} (ht : 0 < t) {A : Fin N → ℝ}
    (hA : ∀ i, 0 ≤ A i) (i : Fin N) (x : Fin N → ℝ) :
    ‖fcfsSystemTime x A * (t⁻¹ * (x i / t - 1)) *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤
      ∑ k : Fin N, iswdDomTerm t⁻¹ i k x := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  by_cases hx : ∀ j : Fin N, 0 ≤ x j
  · have hp_nonneg : 0 ≤ prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x :=
      prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg hr (x j)
    have hsub_le : |x i / t - 1| ≤ t⁻¹ * x i + 1 := by
      calc
        |x i / t - 1| ≤ |x i / t| + |1| := abs_sub _ _
        _ = t⁻¹ * x i + 1 := by
          rw [div_eq_mul_inv, abs_of_nonneg (mul_nonneg (hx i) hr.le), abs_one, mul_comm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (fcfsSystemTime_nonneg hx),
      abs_of_pos hr, abs_of_nonneg hp_nonneg, prodDensity_exponentialPDFReal_eq]
    have h1 : fcfsSystemTime x A * (x i * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j)) ≤
        ∑ k : Fin N, ∏ j : Fin N,
          expMomentKernel t⁻¹ ((if j = k then 1 else 0) + (if j = i then 1 else 0)) (x j) := by
      rw [mul_prod_expMomentKernel_eq t⁻¹ (fun _ ↦ 0) i (hx i)]
      simpa only [zero_add, add_comm] using
        fcfsSystemTime_mul_prod_expMomentKernel_le t⁻¹ hA (fun j ↦ if j = i then 1 else 0) hx
    have h2 : fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j) ≤
        ∑ k : Fin N, ∏ j : Fin N, expMomentKernel t⁻¹ (if j = k then 1 else 0) (x j) := by
      simpa only [zero_add] using
        fcfsSystemTime_mul_prod_expMomentKernel_le t⁻¹ hA (fun _ ↦ 0) hx
    calc
      fcfsSystemTime x A * (t⁻¹ * |x i / t - 1|) *
          ((t⁻¹) ^ N * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j)) ≤
          fcfsSystemTime x A * (t⁻¹ * (t⁻¹ * x i + 1)) *
            ((t⁻¹) ^ N * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le hr.le)
            (fcfsSystemTime_nonneg hx))
          (mul_nonneg (pow_nonneg hr.le _) (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _))
      _ = (t⁻¹) ^ (N + 2) *
            (fcfsSystemTime x A * (x i * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j))) +
          (t⁻¹) ^ (N + 1) *
            (fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel t⁻¹ 0 (x j)) := by
        rw [pow_succ, pow_succ]; ring
      _ ≤ (t⁻¹) ^ (N + 2) * (∑ k : Fin N, ∏ j : Fin N,
            expMomentKernel t⁻¹ ((if j = k then 1 else 0) + (if j = i then 1 else 0)) (x j)) +
          (t⁻¹) ^ (N + 1) * (∑ k : Fin N, ∏ j : Fin N,
            expMomentKernel t⁻¹ (if j = k then 1 else 0) (x j)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr.le _))
          (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr.le _))
      _ = ∑ k : Fin N, iswdDomTerm t⁻¹ i k x := by
        simp only [iswdDomTerm, mul_sum, sum_add_distrib]
  · push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    have hp0 : prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x = 0 :=
      prod_eq_zero (mem_univ j₀) (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
    rw [hp0, mul_zero, norm_zero]
    exact sum_nonneg fun _ _ ↦ add_nonneg
      (mul_nonneg (pow_nonneg hr.le _) (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _))
      (mul_nonneg (pow_nonneg hr.le _) (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _))

/-- Uniform $L^1$ bound `≤ 3 * N^2` for the single-run M/M/1 ISWD estimator across all service
means `t > 0` and all nonnegative interarrival vectors `A`. -/
theorem norm_integral_mm1ExpIswdEstimator_le {N : ℕ} {t : ℝ} (ht : 0 < t)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    ‖∫ x : Fin N → ℝ,
      mm1ExpIswdEstimator t x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤
      3 * (N : ℝ) ^ 2 := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  let dom : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, ∑ k : Fin N, iswdDomTerm t⁻¹ i k x
  have hint_dom : Integrable dom :=
    integrable_sum univ fun i _ ↦ integrable_sum univ fun k _ ↦ integrable_iswdDomTerm hr i k
  have hbound : ∀ x : Fin N → ℝ,
      ‖mm1ExpIswdEstimator t x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤
        dom x := by
    intro x
    have hsplit : mm1ExpIswdEstimator t x A *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x =
        ∑ i : Fin N, fcfsSystemTime x A * (t⁻¹ * (x i / t - 1)) *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x := by
      simp only [mm1ExpIswdEstimator_apply, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ norm_coordIswd_le ht hA i x)
  have hint_le : ∫ x : Fin N → ℝ, dom x ≤ 3 * (N : ℝ) ^ 2 := by
    simp only [dom]
    rw [integral_sum univ fun i _ ↦
      integrable_sum univ fun k _ ↦ integrable_iswdDomTerm hr i k]
    calc
      ∑ i : Fin N, ∫ x : Fin N → ℝ, ∑ k : Fin N, iswdDomTerm t⁻¹ i k x =
          ∑ i : Fin N, ∑ k : Fin N, ∫ x : Fin N → ℝ, iswdDomTerm t⁻¹ i k x :=
        sum_congr rfl fun i _ ↦ integral_sum univ fun k _ ↦ integrable_iswdDomTerm hr i k
      _ ≤ ∑ _i : Fin N, ∑ _k : Fin N, (3 : ℝ) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ integral_iswdDomTerm_le hr i k
      _ = 3 * (N : ℝ) ^ 2 := by simp [sq]; ring
  exact (norm_integral_le_of_norm_le hint_dom (Filter.Eventually.of_forall hbound)).trans hint_le

end JointMeasurabilityAndUniformBounds

section RandomInterarrivalUnbiasedness

/-- Almost-everywhere nonnegativity of coordinates under i.i.d. `expMeasure η⁻¹` on `Fin N → ℝ`. -/
lemma ae_pi_expMeasure_nonneg (N : ℕ) {η : ℝ} (hη : 0 < η) :
    let μA : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)
    ∀ᵐ a ∂μA, ∀ i : Fin N, 0 ≤ a i := by
  intro μA
  have hr : 0 < η⁻¹ := inv_pos.mpr hη
  have hprob_coord : IsProbabilityMeasure (expMeasure η⁻¹) := isProbabilityMeasure_expMeasure hr
  have h1d : ∀ᵐ y ∂(expMeasure η⁻¹), 0 ≤ y := by
    have heq : expMeasure η⁻¹ =
        volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (exponentialPDFReal η⁻¹ y)) := rfl
    rw [heq, ae_withDensity_iff (measurable_exponentialPDFReal η⁻¹).ennreal_ofReal]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    by_contra hlt
    apply hy
    simp [exponentialPDFReal, gammaPDFReal, hlt]
  rw [ae_all_iff]
  exact fun i ↦
    (measurePreserving_eval (fun _ : Fin N ↦ expMeasure η⁻¹) i).quasiMeasurePreserving.ae h1d

/-- **M/M/1 Random-Interarrival ISWD Unbiasedness Theorem**: for any probability distribution
`μA` on nonnegative interarrival vectors `A : Fin N → ℝ`, differentiating the unconditional
expected $N$-th customer system time w.r.t. the service mean `θ > 0` equals the unconditional
expectation of the single-run M/M/1 ISWD estimator. -/
theorem hasDerivAt_mm1_random_interarrival {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {μA : Measure (Fin N → ℝ)} [IsProbabilityMeasure μA]
    (hA_nonneg : ∀ᵐ a ∂μA, ∀ i, 0 ≤ a i) :
    HasDerivAt
      (fun t ↦ ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) ∂μA)
      (∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, mm1ExpIswdEstimator θ x a *
          prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) ∂μA)
      θ := by
  have hε : 0 < θ / 2 := half_pos hθ
  have ht_pos : ∀ t ∈ Metric.ball θ (θ / 2), 0 < t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
  let F : ℝ → (Fin N → ℝ) → ℝ := fun t a ↦
    ∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x
  let F' : ℝ → (Fin N → ℝ) → ℝ := fun t a ↦
    ∫ x : Fin N → ℝ, mm1ExpIswdEstimator t x a * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μA := fun t ↦
    ((measurable_fcfsSystemTime N).mul
      ((Finset.measurable_prod univ fun j _ ↦
        (measurable_exponentialPDFReal t⁻¹).comp (measurable_pi_apply j)).comp
        measurable_fst)).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have hF_int : Integrable (F θ) μA := by
    refine (integrable_const ((N : ℝ) * θ)).mono' (hF_meas θ) ?_
    filter_upwards [hA_nonneg] with a ha
    exact norm_integral_fcfsSystemTime_exp_le hθ ha
  have hF'_meas : AEStronglyMeasurable (F' θ) μA := by
    have hiswd_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        mm1ExpIswdEstimator θ p.1 p.2) := by
      simp only [mm1ExpIswdEstimator_apply]
      exact measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
        (measurable_fcfsSystemTime N).mul
          ((((measurable_pi_apply i : Measurable fun x : Fin N → ℝ ↦ x i).comp
            measurable_fst).div_const θ).sub_const 1))
    have hprod_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) p.1) :=
      (Finset.measurable_prod univ fun j _ ↦
        (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply j)).comp measurable_fst
    exact (hiswd_meas.mul hprod_meas).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have hbound : ∀ᵐ a ∂μA, ∀ t ∈ Metric.ball θ (θ / 2), ‖F' t a‖ ≤ 3 * (N : ℝ) ^ 2 := by
    filter_upwards [hA_nonneg] with a ha t ht
    exact norm_integral_mm1ExpIswdEstimator_le (ht_pos t ht) ha
  have hdiff : ∀ᵐ a ∂μA, ∀ t ∈ Metric.ball θ (θ / 2),
      HasDerivAt (fun s ↦ F s a) (F' t a) t := by
    filter_upwards [hA_nonneg] with a ha t ht
    exact hasDerivAt_integral_fcfsSystemTime_exp (ht_pos t ht) ha
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds θ hε) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    hbound (integrable_const (3 * (N : ℝ) ^ 2)) hdiff).2

/-- **Genuine M/M/1 Queue ISWD Unbiasedness Theorem**: with i.i.d. $\mathrm{Exp}(\theta)$ service
times ($\theta > 0$) and i.i.d. $\mathrm{Exp}(\eta)$ interarrival times ($\eta > 0$),
differentiating $\mathbb{E}[T_N(\mathbf{X}, \mathbf{A})]$ w.r.t. $\theta$ equals the expectation
of the single-run M/M/1 ISWD estimator. -/
theorem hasDerivAt_mm1_exp_interarrival {N : ℕ} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    let μA : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)
    HasDerivAt
      (fun t ↦ ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) ∂μA)
      (∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, mm1ExpIswdEstimator θ x a *
          prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) ∂μA)
      θ := by
  intro μA
  have hprob : IsProbabilityMeasure (expMeasure η⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hη)
  have hprob_pi : IsProbabilityMeasure μA := Measure.pi.instIsProbabilityMeasure _
  exact hasDerivAt_mm1_random_interarrival hθ (ae_pi_expMeasure_nonneg N hη)

end RandomInterarrivalUnbiasedness

section ClassicalWeakDerivativeEquivalence

private lemma iswdCoord_exp_mul_prodDensity_eq {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (A : Fin N → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x =
      fcfsSystemTime x A * (θ⁻¹ * (x i / θ - 1)) *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  by_cases hxi_le : 0 ≤ x i
  · by_cases hxi0 : x i = 0
    · have hpos0 : expPosDensity θ 0 = 0 := by
        simp only [expPosDensity_apply, gammaPDFReal]; norm_num
      have hneg0 : expNegDensity θ 0 = θ⁻¹ := by
        simp [expNegDensity_apply, exponentialPDFReal, gammaPDFReal]
      have hf0 : exponentialPDFReal θ⁻¹ 0 = θ⁻¹ := hneg0
      rw [iswdCoordEstimator_apply, expWeakCoeff_apply, hxi0, hpos0, hneg0, hf0]
      field_simp [hr.ne', hθ.ne']; ring
    · have hxi_gt : 0 < x i := lt_of_le_of_ne hxi_le (Ne.symm hxi0)
      simp only [iswdCoordEstimator_apply, expWeakCoeff_apply,
        exp_likelihoodRatio_pos hθ hxi_gt, exp_likelihoodRatio_neg hθ hxi_gt]
      ring
  · have hp0 : prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x = 0 :=
      prod_eq_zero (mem_univ i) (by simp [exponentialPDFReal, gammaPDFReal, hxi_le])
    rw [hp0, mul_zero, mul_zero]

private lemma integrable_iswdCoord_exp {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (i : Fin N) :
    Integrable (fun x : Fin N → ℝ ↦
      iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hm : AEStronglyMeasurable (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * (θ⁻¹ * (x i / θ - 1)) *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) volume :=
    (((measurable_fcfsSystemTime_left N A).mul
      (measurable_const.mul
        (((measurable_pi_apply i : Measurable fun x : Fin N → ℝ ↦ x i).div_const θ).sub_const
          1))).mul
      (Finset.measurable_prod univ fun j _ ↦
        (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply j))).aestronglyMeasurable
  have hint_dom : Integrable (fun x : Fin N → ℝ ↦ ∑ k : Fin N, iswdDomTerm θ⁻¹ i k x) :=
    integrable_sum univ fun k _ ↦ integrable_iswdDomTerm hr i k
  exact (hint_dom.mono' hm
    (Filter.Eventually.of_forall fun x ↦ norm_coordIswd_le hθ hA i x)).congr
    (Filter.Eventually.of_forall fun x ↦ (iswdCoord_exp_mul_prodDensity_eq hθ A i x).symm)

private lemma integral_mm1ExpIswd_eq_wd_sum {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    (∫ x : Fin N → ℝ,
      mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) =
    expWeakCoeff θ * ∑ i : Fin N, ∫ x : Fin N → ℝ, fcfsSystemTime x A *
      (prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
        (expPosDensity θ)) x -
       prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
        (expNegDensity θ)) x) := by
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  let g_i : Fin N → (Fin N → ℝ) → ℝ := fun i x ↦
    iswdCoordEstimator (fun _ ↦ expWeakCoeff θ) f₀
      (fun _ y ↦ expPosDensity θ y) (fun _ y ↦ expNegDensity θ y)
      (fun z ↦ fcfsSystemTime z A) i x * prodDensity f₀ x
  have hfun : (fun x : Fin N → ℝ ↦ mm1ExpIswdEstimator θ x A * prodDensity f₀ x) =
      fun x : Fin N → ℝ ↦ ∑ i : Fin N, g_i i x := by
    ext x
    have hsum : mm1ExpIswdEstimator θ x A * prodDensity f₀ x =
        ∑ i : Fin N, fcfsSystemTime x A * (θ⁻¹ * (x i / θ - 1)) * prodDensity f₀ x := by
      simp only [mm1ExpIswdEstimator_apply, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    exact sum_congr rfl fun i _ ↦ (iswdCoord_exp_mul_prodDensity_eq hθ A i x).symm
  rw [hfun, integral_sum univ fun i _ ↦ integrable_iswdCoord_exp hθ hA i]
  have hsupp : ∀ i : Fin N, ∀ x : Fin N → ℝ,
      fcfsSystemTime x A * (expPosDensity θ (x i) - expNegDensity θ (x i)) *
        prodDensityExcept f₀ i x ≠ 0 → f₀ i (x i) ≠ 0 := by
    intro i x hx h0
    have hxi : ¬ (0 ≤ x i) := by
      intro hge
      by_cases hxi0 : x i = 0
      · rw [hxi0] at h0
        have hpos0 : f₀ i 0 = θ⁻¹ := by simp [f₀, exponentialPDFReal, gammaPDFReal]
        rw [hpos0] at h0
        exact (inv_pos.mpr hθ).ne' h0
      · exact (exponentialPDFReal_pos (inv_pos.mpr hθ)
          (lt_of_le_of_ne hge (Ne.symm hxi0))).ne' h0
    have hpos0 : expPosDensity θ (x i) = 0 := by
      simp only [expPosDensity_apply, gammaPDFReal]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hxi h)
    have hneg0 : expNegDensity θ (x i) = 0 := by
      simp only [expNegDensity_apply, exponentialPDFReal, gammaPDFReal]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hxi h)
    rw [hpos0, hneg0, sub_self, mul_zero, zero_mul] at hx
    exact hx rfl
  have hterm : ∀ i : Fin N,
      (∫ x : Fin N → ℝ, g_i i x) =
      expWeakCoeff θ * ∫ x : Fin N → ℝ, fcfsSystemTime x A *
        (prodDensity (Function.update f₀ i (expPosDensity θ)) x -
         prodDensity (Function.update f₀ i (expNegDensity θ)) x) := fun i ↦
    integral_iswdCoordEstimator_eq_wd (fun _ ↦ expWeakCoeff θ) f₀
      (fun _ y ↦ expPosDensity θ y) (fun _ y ↦ expNegDensity θ y)
      (fun z ↦ fcfsSystemTime z A) i (hsupp i)
  rw [sum_congr rfl fun i _ ↦ hterm i, ← mul_sum]

/-- **Classical M/M/1 Weak Derivative Unbiasedness Theorem**: for any `N : ℕ`, service mean
`θ > 0`, and nonnegative interarrival vector `A`, differentiating $\mathbb{E}[T_N(\mathbf{X},
\mathbf{A})]$ w.r.t. `θ` equals the expectation of the classical weak-derivative estimator. -/
theorem hasDerivAt_integral_fcfsSystemTime_exp_wd {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    HasDerivAt
      (fun t ↦ ∫ x : Fin N → ℝ, fcfsSystemTime x A *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
      (expWeakCoeff θ * ∑ i : Fin N, ∫ x : Fin N → ℝ, fcfsSystemTime x A *
        (prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
          (expPosDensity θ)) x -
         prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
          (expNegDensity θ)) x))
      θ := by
  rw [← integral_mm1ExpIswd_eq_wd_sum hθ hA]
  exact hasDerivAt_integral_fcfsSystemTime_exp hθ hA

private lemma integrable_fcfsSystemTime_mul_exp {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    Integrable (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) := by
  have heq : (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) =
      fun x : Fin N → ℝ ↦ (θ⁻¹) ^ N *
        (fcfsSystemTime x A * ∏ j : Fin N, expMomentKernel θ⁻¹ 0 (x j)) := by
    ext x; rw [prodDensity_exponentialPDFReal_eq]; ring
  rw [heq]
  exact (integrable_fcfsSystemTime_mul_prod_expMomentKernel (inv_pos.mpr hθ) hA
    (fun _ ↦ 0)).const_mul _

private lemma fcfsSystemTime_mul_prod_expPos_eq {N : ℕ} (θ : ℝ) (A : Fin N → ℝ)
    (i : Fin N) (x : Fin N → ℝ) :
    fcfsSystemTime x A *
      prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
        (expPosDensity θ)) x =
      (θ⁻¹) ^ (N + 1) * (fcfsSystemTime x A *
        ∏ j : Fin N, expMomentKernel θ⁻¹ (if j = i then 1 else 0) (x j)) := by
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  rw [prodDensity_update_eq f₀ i (expPosDensity θ) x]
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hpos_eq : expPosDensity θ (x i) = (θ⁻¹) ^ 2 * expMomentKernel θ⁻¹ 1 (x i) := by
    by_cases hxi : 0 ≤ x i
    · simp only [expPosDensity_apply, gammaPDFReal, expMomentKernel_apply, hxi, ite_true, hG2,
        div_one, pow_one]; norm_num; ring
    · simp only [expPosDensity_apply, gammaPDFReal, expMomentKernel_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxi h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hxi h), mul_zero]
  have hex_eq : prodDensityExcept f₀ i x =
      (θ⁻¹) ^ (N - 1) * ∏ j ∈ univ.erase i, expMomentKernel θ⁻¹ 0 (x j) := by
    simp only [prodDensityExcept_apply, f₀, exponentialPDFReal_eq_mul_expMomentKernel,
      prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
  have hprod_split :
      ∏ j : Fin N, expMomentKernel θ⁻¹ (if j = i then 1 else 0) (x j) =
        expMomentKernel θ⁻¹ 1 (x i) *
          ∏ j ∈ univ.erase i, expMomentKernel θ⁻¹ 0 (x j) := by
    rw [← mul_prod_erase univ
      (fun j ↦ expMomentKernel θ⁻¹ (if j = i then 1 else 0) (x j)) (mem_univ i)]
    simp only [ite_true]
    exact congrArg _ (prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj])
  have hpow : (θ⁻¹) ^ 2 * (θ⁻¹) ^ (N - 1) = (θ⁻¹) ^ (N + 1) := by
    have hN : 1 ≤ N := Fin.pos i
    rw [← pow_add]; congr 1; omega
  rw [hpos_eq, hex_eq, hprod_split, ← hpow]; ring

private lemma integrable_fcfsSystemTime_mul_expPos {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (i : Fin N) :
    Integrable (fun x : Fin N → ℝ ↦ fcfsSystemTime x A *
      prodDensity (Function.update (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i
        (expPosDensity θ)) x) := by
  rw [funext (fcfsSystemTime_mul_prod_expPos_eq θ A i)]
  exact (integrable_fcfsSystemTime_mul_prod_expMomentKernel (inv_pos.mpr hθ) hA
    (fun j ↦ if j = i then 1 else 0)).const_mul _

private lemma integral_map_withDensity_prod {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Fin N → ℝ} (hY : AEMeasurable Y P)
    {d : Fin N → ℝ → ℝ} (hd_nonneg : ∀ j y, 0 ≤ d j y) (hd_meas : ∀ j, Measurable (d j))
    (hY_law : P.map Y = volume.withDensity (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (prodDensity d x)))
    {g : (Fin N → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun x : Fin N → ℝ ↦ g x * prodDensity d x) volume) :
    Integrable (fun ω ↦ g (Y ω)) P ∧
      ∫ ω, g (Y ω) ∂P = ∫ x : Fin N → ℝ, g x * prodDensity d x := by
  have hprod_meas : Measurable (prodDensity d) :=
    Finset.measurable_prod univ fun j _ ↦ (hd_meas j).comp (measurable_pi_apply j)
  have hprod_nonneg : ∀ x : Fin N → ℝ, 0 ≤ prodDensity d x :=
    fun x ↦ prod_nonneg fun j _ ↦ hd_nonneg j (x j)
  have hint_wd : Integrable g (volume.withDensity (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (prodDensity d x))) := by
    rw [integrable_withDensity_iff hprod_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hg_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hprod_nonneg x)]
  have hint_map : Integrable g (P.map Y) := by rwa [hY_law]
  have hint_P : Integrable (fun ω ↦ g (Y ω)) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hY).mp hint_map
  have heq : ∫ ω, g (Y ω) ∂P = ∫ x : Fin N → ℝ, g x * prodDensity d x := by
    rw [← integral_map hY hg_meas.aestronglyMeasurable, hY_law]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hprod_meas.real_toNNReal]
    congr 1 with x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hprod_nonneg x), mul_comm]
  exact ⟨hint_P, heq⟩

/-- **Probability-Space Equivalence of M/M/1 Classical WD and ISWD Estimators**: when `X` has
joint i.i.d. $\mathrm{Exp}(\theta)$ density and each coordinate-updated vector `(X[i ↦ X_i^+])`
and `(X[i ↦ X_i^-])` has the corresponding $\mathrm{Erlang}(2, \theta)$ / $\mathrm{Exp}(\theta)$
product density, the classical WD estimator (Equation (16)) and the single-run ISWD estimator
(Equation (17)) have identical expectations. -/
theorem mm1_wd_eq_iswd_expectation {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X XPos XNeg : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P)
    (hXPos_meas : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg_meas : ∀ i, AEMeasurable (XNeg i) P)
    (hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)))
    (hXPos_law : ∀ i : Fin N,
      P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
        volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expPosDensity θ)) x)))
    (hXNeg_law : ∀ i : Fin N,
      P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
        volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x))) :
    ∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
      (fun j ↦ XNeg j ω) A ∂P =
    ∫ ω, mm1ExpIswdEstimator θ (fun j ↦ X j ω) A ∂P := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  let fPos : Fin N → Fin N → ℝ → ℝ := fun i ↦ Function.update f₀ i (expPosDensity θ)
  let fNeg : Fin N → Fin N → ℝ → ℝ := fun i ↦ Function.update f₀ i (expNegDensity θ)
  let Xvec : Ω → Fin N → ℝ := fun ω j ↦ X j ω
  let XPosVec : Fin N → Ω → Fin N → ℝ := fun i ω ↦ Function.update (Xvec ω) i (XPos i ω)
  let XNegVec : Fin N → Ω → Fin N → ℝ := fun i ω ↦ Function.update (Xvec ω) i (XNeg i ω)
  have hupd_meas : ∀ {Y : Ω → ℝ}, AEMeasurable Y P → ∀ i : Fin N,
      AEMeasurable (fun ω ↦ Function.update (Xvec ω) i (Y ω)) P := fun hY i ↦
    aemeasurable_pi_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hY
      · simpa [Function.update_of_ne hji] using hX_meas j
  have hf₀_nonneg : ∀ j y, 0 ≤ f₀ j y := fun _ y ↦ exponentialPDFReal_nonneg hr y
  have hf₀_meas : ∀ j, Measurable (f₀ j) := fun _ ↦ measurable_exponentialPDFReal θ⁻¹
  have hiswd_meas : Measurable (fun x : Fin N → ℝ ↦ mm1ExpIswdEstimator θ x A) := by
    simp only [mm1ExpIswdEstimator_apply]
    exact measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      (measurable_fcfsSystemTime_left N A).mul
        (((measurable_pi_apply i : Measurable fun x : Fin N → ℝ ↦ x i).div_const θ).sub_const 1))
  have hiswd_int : Integrable (fun x : Fin N → ℝ ↦
      mm1ExpIswdEstimator θ x A * prodDensity f₀ x) volume := by
    have hfun : (fun x : Fin N → ℝ ↦ mm1ExpIswdEstimator θ x A * prodDensity f₀ x) =
        fun x : Fin N → ℝ ↦ ∑ i : Fin N,
          iswdCoordEstimator (fun _ ↦ expWeakCoeff θ) f₀
            (fun _ y ↦ expPosDensity θ y) (fun _ y ↦ expNegDensity θ y)
            (fun z ↦ fcfsSystemTime z A) i x * prodDensity f₀ x := by
      ext x
      have hsum : mm1ExpIswdEstimator θ x A * prodDensity f₀ x =
          ∑ i : Fin N, fcfsSystemTime x A * (θ⁻¹ * (x i / θ - 1)) * prodDensity f₀ x := by
        simp only [mm1ExpIswdEstimator_apply, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      exact sum_congr rfl fun i _ ↦ (iswdCoord_exp_mul_prodDensity_eq hθ A i x).symm
    rw [hfun]
    exact integrable_sum univ fun i _ ↦ integrable_iswdCoord_exp hθ hA i
  have hRHS := (integral_map_withDensity_prod (aemeasurable_pi_iff.mpr hX_meas)
    hf₀_nonneg hf₀_meas hX_law hiswd_meas hiswd_int).2
  have hpos_pair : ∀ i : Fin N,
      Integrable (fun ω ↦ fcfsSystemTime (XPosVec i ω) A) P ∧
      ∫ ω, fcfsSystemTime (XPosVec i ω) A ∂P =
        ∫ x : Fin N → ℝ, fcfsSystemTime x A * prodDensity (fPos i) x := fun i ↦ by
    refine integral_map_withDensity_prod (hupd_meas (hXPos_meas i) i) ?_ ?_ (hXPos_law i)
      (measurable_fcfsSystemTime_left N A) (integrable_fcfsSystemTime_mul_expPos hθ hA i)
    · intro j y
      by_cases hji : j = i
      · subst hji; simpa [fPos, expPosDensity_apply] using gammaPDFReal_nonneg (by norm_num) hr y
      · simpa [fPos, Function.update_of_ne hji] using hf₀_nonneg j y
    · intro j
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; exact measurable_gammaPDFReal 2 θ⁻¹
      · simp only [Function.update_of_ne hji]; exact hf₀_meas j
  have hfNeg_eq : ∀ i : Fin N, fNeg i = f₀ := fun i ↦ by
    ext j y
    by_cases hji : j = i
    · subst hji; simp [fNeg, f₀, expNegDensity_apply]
    · simp [fNeg, Function.update_of_ne hji]
  have hneg_pair : ∀ i : Fin N,
      Integrable (fun ω ↦ fcfsSystemTime (XNegVec i ω) A) P ∧
      ∫ ω, fcfsSystemTime (XNegVec i ω) A ∂P =
        ∫ x : Fin N → ℝ, fcfsSystemTime x A * prodDensity (fNeg i) x := fun i ↦ by
    have hlaw_i : P.map (XNegVec i) =
        volume.withDensity (fun x : Fin N → ℝ ↦ ENNReal.ofReal (prodDensity f₀ x)) := by
      have hupd : (fun x : Fin N → ℝ ↦ prodDensity (Function.update
          (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x) = prodDensity f₀ := by
        ext x; exact congr_fun (congr_arg prodDensity (hfNeg_eq i)) x
      simpa only [XNegVec, Xvec, hupd] using hXNeg_law i
    rw [hfNeg_eq i]
    exact integral_map_withDensity_prod (hupd_meas (hXNeg_meas i) i) hf₀_nonneg hf₀_meas hlaw_i
      (measurable_fcfsSystemTime_left N A) (integrable_fcfsSystemTime_mul_exp hθ hA)
  have hLHS :
      (∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
        (fun j ↦ XNeg j ω) A ∂P) =
      expWeakCoeff θ * ∑ i : Fin N, ∫ x : Fin N → ℝ, fcfsSystemTime x A *
        (prodDensity (fPos i) x - prodDensity (fNeg i) x) := by
    simp only [mm1WdEstimator_apply, wdIidEstimator_apply]
    rw [integral_const_mul]
    change expWeakCoeff θ * ∫ ω, ∑ i : Fin N,
      (fcfsSystemTime (XPosVec i ω) A - fcfsSystemTime (XNegVec i ω) A) ∂P = _
    rw [integral_sum univ
      (f := fun i ω ↦ fcfsSystemTime (XPosVec i ω) A - fcfsSystemTime (XNegVec i ω) A)
      fun i _ ↦ (hpos_pair i).1.sub (hneg_pair i).1]
    refine congrArg (expWeakCoeff θ * ·) (sum_congr rfl fun i _ ↦ ?_)
    rw [integral_sub (hpos_pair i).1 (hneg_pair i).1, (hpos_pair i).2, (hneg_pair i).2]
    have hx_neg : Integrable (fun x : Fin N → ℝ ↦
        fcfsSystemTime x A * prodDensity (fNeg i) x) volume := by
      rw [hfNeg_eq i]; exact integrable_fcfsSystemTime_mul_exp hθ hA
    rw [← integral_sub (integrable_fcfsSystemTime_mul_expPos hθ hA i) hx_neg]
    congr 1 with x; ring
  rw [hLHS, hRHS, integral_mm1ExpIswd_eq_wd_sum hθ hA]

private lemma integral_map_prod_withDensity {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → (Fin N → ℝ) × (Fin N → ℝ)} (hZ : AEMeasurable Z P)
    {d : Fin N → ℝ → ℝ} (hd_nonneg : ∀ j y, 0 ≤ d j y) (hd_meas : ∀ j, Measurable (d j))
    {μA : Measure (Fin N → ℝ)} [SFinite μA]
    (hZ_law : P.map Z = (volume.withDensity (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (prodDensity d x))).prod μA)
    {g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hg_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ g p.1 p.2))
    (hg_int_x : ∀ᵐ a ∂μA, Integrable (fun x : Fin N → ℝ ↦ g x a * prodDensity d x) volume)
    (hg_int_a : Integrable (fun a : Fin N → ℝ ↦
      ∫ x : Fin N → ℝ, ‖g x a * prodDensity d x‖) μA) :
    Integrable (fun ω ↦ g (Z ω).1 (Z ω).2) P ∧
      Integrable (fun a : Fin N → ℝ ↦ ∫ x : Fin N → ℝ, g x a * prodDensity d x) μA ∧
      ∫ ω, g (Z ω).1 (Z ω).2 ∂P =
        ∫ a : Fin N → ℝ, (∫ x : Fin N → ℝ, g x a * prodDensity d x) ∂μA := by
  let μX : Measure (Fin N → ℝ) :=
    volume.withDensity (fun x : Fin N → ℝ ↦ ENNReal.ofReal (prodDensity d x))
  have hprod_meas : Measurable (prodDensity d) :=
    Finset.measurable_prod univ fun j _ ↦ (hd_meas j).comp (measurable_pi_apply j)
  have hprod_nonneg : ∀ x : Fin N → ℝ, 0 ≤ prodDensity d x :=
    fun x ↦ prod_nonneg fun j _ ↦ hd_nonneg j (x j)
  have hinner_eq : ∀ a : Fin N → ℝ,
      ∫ x : Fin N → ℝ, g x a ∂μX = ∫ x : Fin N → ℝ, g x a * prodDensity d x := by
    intro a
    dsimp only [μX]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hprod_meas.real_toNNReal]
    congr 1 with x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hprod_nonneg x), mul_comm]
  have hnorm_eq : ∀ a : Fin N → ℝ,
      ∫ x : Fin N → ℝ, ‖g x a‖ ∂μX = ∫ x : Fin N → ℝ, ‖g x a * prodDensity d x‖ := by
    intro a
    dsimp only [μX]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hprod_meas.real_toNNReal]
    congr 1 with x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hprod_nonneg x),
      norm_mul, Real.norm_of_nonneg (hprod_nonneg x), mul_comm]
  have hG_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ g p.1 p.2) (μX.prod μA) := by
    rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
    refine ⟨?_, hg_int_a.congr (Filter.Eventually.of_forall fun a ↦ (hnorm_eq a).symm)⟩
    filter_upwards [hg_int_x] with a ha
    rw [integrable_withDensity_iff hprod_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ha.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hprod_nonneg x)]
  have hG_map : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ g p.1 p.2) (P.map Z) := by
    rwa [hZ_law]
  have hint_P : Integrable (fun ω ↦ g (Z ω).1 (Z ω).2) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hZ).mp hG_map
  have hint_A : Integrable (fun a : Fin N → ℝ ↦ ∫ x : Fin N → ℝ, g x a * prodDensity d x) μA :=
    hG_int.integral_prod_right.congr (Filter.Eventually.of_forall hinner_eq)
  have heq : ∫ ω, g (Z ω).1 (Z ω).2 ∂P =
      ∫ a : Fin N → ℝ, (∫ x : Fin N → ℝ, g x a * prodDensity d x) ∂μA := by
    rw [← integral_map hZ hg_meas.aestronglyMeasurable, hZ_law, integral_prod_symm _ hG_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner_eq)
  exact ⟨hint_P, hint_A, heq⟩

/-- Product-measure expectation identity for the single-run M/M/1 ISWD estimator under joint
i.i.d. $\mathrm{Exp}(\theta)$ service times and i.i.d. $\mathrm{Exp}(\eta)$ interarrival
times. -/
lemma integral_mm1ExpIswd_prod_eq {N : ℕ} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X A : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P)
    (hA_meas : ∀ j, AEMeasurable (A j) P)
    (hXA_law : P.map (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹))) :
    ∫ ω, mm1ExpIswdEstimator θ (fun j ↦ X j ω) (fun j ↦ A j ω) ∂P =
    ∫ a : Fin N → ℝ,
      (∫ x : Fin N → ℝ, mm1ExpIswdEstimator θ x a *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)
      ∂(Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprob : IsProbabilityMeasure (expMeasure η⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hη)
  let μA : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)
  have hprob_pi : IsProbabilityMeasure μA := Measure.pi.instIsProbabilityMeasure _
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  have hf₀_nonneg : ∀ j y, 0 ≤ f₀ j y := fun _ y ↦ exponentialPDFReal_nonneg hr y
  have hf₀_meas : ∀ j, Measurable (f₀ j) := fun _ ↦ measurable_exponentialPDFReal θ⁻¹
  have hiswd_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      mm1ExpIswdEstimator θ p.1 p.2) := by
    simp only [mm1ExpIswdEstimator_apply]
    exact measurable_const.mul (Finset.measurable_sum univ fun i _ ↦
      (measurable_fcfsSystemTime N).mul
        ((((measurable_pi_apply i : Measurable fun x : Fin N → ℝ ↦ x i).comp
          measurable_fst).div_const θ).sub_const 1))
  have hprod_meas : Measurable (prodDensity f₀) :=
    Finset.measurable_prod univ fun j _ ↦ (hf₀_meas j).comp (measurable_pi_apply j)
  let dom : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, ∑ k : Fin N, iswdDomTerm θ⁻¹ i k x
  have hint_dom : Integrable dom :=
    integrable_sum univ fun i _ ↦ integrable_sum univ fun k _ ↦ integrable_iswdDomTerm hr i k
  have hbound : ∀ a : Fin N → ℝ, (∀ j, 0 ≤ a j) → ∀ x : Fin N → ℝ,
      ‖mm1ExpIswdEstimator θ x a * prodDensity f₀ x‖ ≤ dom x := by
    intro a ha x
    have hsplit : mm1ExpIswdEstimator θ x a * prodDensity f₀ x =
        ∑ i : Fin N, fcfsSystemTime x a * (θ⁻¹ * (x i / θ - 1)) * prodDensity f₀ x := by
      simp only [mm1ExpIswdEstimator_apply, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ norm_coordIswd_le hθ ha i x)
  have hg_int_x : ∀ᵐ a ∂μA, Integrable
      (fun x : Fin N → ℝ ↦ mm1ExpIswdEstimator θ x a * prodDensity f₀ x) volume := by
    filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
    have hm : AEStronglyMeasurable
        (fun x : Fin N → ℝ ↦ mm1ExpIswdEstimator θ x a * prodDensity f₀ x) volume :=
      ((hiswd_meas.comp (measurable_id.prodMk measurable_const)).mul
        hprod_meas).aestronglyMeasurable
    exact hint_dom.mono' hm (Filter.Eventually.of_forall (hbound a ha))
  have hg_int_a : Integrable (fun a : Fin N → ℝ ↦
      ∫ x : Fin N → ℝ, ‖mm1ExpIswdEstimator θ x a * prodDensity f₀ x‖) μA := by
    have hφ_meas : AEStronglyMeasurable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, ‖mm1ExpIswdEstimator θ x a * prodDensity f₀ x‖) μA :=
      ((hiswd_meas.mul (hprod_meas.comp measurable_fst)).norm.stronglyMeasurable.integral_prod_left
        ).aestronglyMeasurable
    have hφ_bound : ∀ᵐ a ∂μA,
        ‖∫ x : Fin N → ℝ, ‖mm1ExpIswdEstimator θ x a * prodDensity f₀ x‖‖ ≤
          ∫ x : Fin N → ℝ, dom x := by
      filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_dom (Filter.Eventually.of_forall (hbound a ha))
    exact (integrable_const (∫ x : Fin N → ℝ, dom x)).mono' hφ_meas hφ_bound
  have hZ_meas : AEMeasurable (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) P :=
    (aemeasurable_pi_iff.mpr hX_meas).prodMk (aemeasurable_pi_iff.mpr hA_meas)
  exact (integral_map_prod_withDensity hZ_meas hf₀_nonneg hf₀_meas hXA_law
    hiswd_meas hg_int_x hg_int_a).2.2

/-- **Full Random-Interarrival M/M/1 Classical WD vs. ISWD Equivalence**: for an M/M/1 queue
with i.i.d. $\mathrm{Exp}(\theta)$ service times ($\theta > 0$) and i.i.d. $\mathrm{Exp}(\eta)$
interarrival times ($\eta > 0$), the classical weak-derivative estimator (Equation (16)) and
the single-run ISWD estimator (Equation (17)) have identical expectations. -/
theorem mm1_exp_interarrival_wd_eq_iswd {N : ℕ} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X XPos XNeg A : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P)
    (hXPos_meas : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg_meas : ∀ i, AEMeasurable (XNeg i) P)
    (hA_meas : ∀ j, AEMeasurable (A j) P)
    (hXA_law : P.map (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)))
    (hXPosA_law : ∀ i : Fin N,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XPos i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expPosDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)))
    (hXNegA_law : ∀ i : Fin N,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XNeg i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹))) :
    ∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
      (fun j ↦ XNeg j ω) (fun j ↦ A j ω) ∂P =
    ∫ ω, mm1ExpIswdEstimator θ (fun j ↦ X j ω) (fun j ↦ A j ω) ∂P := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprob : IsProbabilityMeasure (expMeasure η⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hη)
  let μA : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)
  have hprob_pi : IsProbabilityMeasure μA := Measure.pi.instIsProbabilityMeasure _
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  let fPos : Fin N → Fin N → ℝ → ℝ := fun i ↦ Function.update f₀ i (expPosDensity θ)
  let fNeg : Fin N → Fin N → ℝ → ℝ := fun i ↦ Function.update f₀ i (expNegDensity θ)
  have hf₀_nonneg : ∀ j y, 0 ≤ f₀ j y := fun _ y ↦ exponentialPDFReal_nonneg hr y
  have hf₀_meas : ∀ j, Measurable (f₀ j) := fun _ ↦ measurable_exponentialPDFReal θ⁻¹
  have hprod₀_meas : Measurable (prodDensity f₀) :=
    Finset.measurable_prod univ fun j _ ↦ (hf₀_meas j).comp (measurable_pi_apply j)
  have hA_pi_meas : AEMeasurable (fun ω j ↦ A j ω) P := aemeasurable_pi_iff.mpr hA_meas
  have hupd_meas : ∀ {Y : Ω → ℝ}, AEMeasurable Y P → ∀ i : Fin N,
      AEMeasurable (fun ω ↦ Function.update (fun j ↦ X j ω) i (Y ω)) P := fun hY i ↦
    aemeasurable_pi_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hY
      · simpa [Function.update_of_ne hji] using hX_meas j
  have hpos_pair : ∀ i : Fin N,
      Integrable (fun ω ↦
        fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XPos i ω)) (fun j ↦ A j ω)) P ∧
      Integrable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fPos i) x) μA ∧
      ∫ ω, fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XPos i ω)) (fun j ↦ A j ω) ∂P =
        ∫ a : Fin N → ℝ,
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fPos i) x) ∂μA := by
    intro i
    have hfPos_nonneg : ∀ j y, 0 ≤ fPos i j y := fun j y ↦ by
      by_cases hji : j = i
      · subst hji; simpa [fPos, expPosDensity_apply] using gammaPDFReal_nonneg (by norm_num) hr y
      · simpa [fPos, Function.update_of_ne hji] using hf₀_nonneg j y
    have hfPos_meas : ∀ j, Measurable (fPos i j) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [fPos, Function.update_self]; exact measurable_gammaPDFReal 2 θ⁻¹
      · simp only [fPos, Function.update_of_ne hji]; exact hf₀_meas j
    have hprod_pos_meas : Measurable (prodDensity (fPos i)) :=
      Finset.measurable_prod univ fun j _ ↦ (hfPos_meas j).comp (measurable_pi_apply j)
    let domPos : (Fin N → ℝ) → ℝ := fun x ↦ (θ⁻¹) ^ (N + 1) *
      ∑ k : Fin N, ∏ j : Fin N,
        expMomentKernel θ⁻¹ ((if j = i then 1 else 0) + if j = k then 1 else 0) (x j)
    have hint_domPos : Integrable domPos :=
      (integrable_sum univ fun k _ ↦ integrable_prod_expMomentKernel hr _).const_mul _
    have hboundPos : ∀ a : Fin N → ℝ, (∀ j, 0 ≤ a j) → ∀ x : Fin N → ℝ,
        ‖fcfsSystemTime x a * prodDensity (fPos i) x‖ ≤ domPos x := by
      intro a ha x
      by_cases hx : ∀ j : Fin N, 0 ≤ x j
      · have hp_nn : 0 ≤ prodDensity (fPos i) x := prod_nonneg fun j _ ↦ hfPos_nonneg j (x j)
        rw [Real.norm_of_nonneg (mul_nonneg (fcfsSystemTime_nonneg hx) hp_nn),
          fcfsSystemTime_mul_prod_expPos_eq θ a i x]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le _)
        exact fcfsSystemTime_mul_prod_expMomentKernel_le θ⁻¹ ha
          (fun j ↦ if j = i then 1 else 0) hx
      · push Not at hx
        obtain ⟨j₀, hj₀⟩ := hx
        have hf0 : fPos i j₀ (x j₀) = 0 := by
          by_cases hji : j₀ = i
          · subst hji
            simp only [fPos, Function.update_self, expPosDensity_apply, gammaPDFReal]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj₀)
          · simp only [fPos, Function.update_of_ne hji, f₀, exponentialPDFReal, gammaPDFReal]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj₀)
        have hp0 : prodDensity (fPos i) x = 0 := by
          rw [prodDensity_apply]
          exact prod_eq_zero (mem_univ j₀) hf0
        rw [hp0, mul_zero, norm_zero]
        exact mul_nonneg (pow_nonneg hr.le _)
          (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _)
    have hg_int_x : ∀ᵐ a ∂μA,
        Integrable (fun x : Fin N → ℝ ↦ fcfsSystemTime x a * prodDensity (fPos i) x) volume := by
      filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
      exact integrable_fcfsSystemTime_mul_expPos hθ ha i
    have hg_int_a : Integrable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity (fPos i) x‖) μA := by
      have hφ_meas : AEStronglyMeasurable (fun a : Fin N → ℝ ↦
          ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity (fPos i) x‖) μA :=
        (((measurable_fcfsSystemTime N).mul
          (hprod_pos_meas.comp measurable_fst)).norm.stronglyMeasurable.integral_prod_left
          ).aestronglyMeasurable
      have hφ_bound : ∀ᵐ a ∂μA,
          ‖∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity (fPos i) x‖‖ ≤
            ∫ x : Fin N → ℝ, domPos x := by
        filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_domPos (Filter.Eventually.of_forall (hboundPos a ha))
      exact (integrable_const (∫ x : Fin N → ℝ, domPos x)).mono' hφ_meas hφ_bound
    exact integral_map_prod_withDensity ((hupd_meas (hXPos_meas i) i).prodMk hA_pi_meas)
      hfPos_nonneg hfPos_meas (hXPosA_law i) (measurable_fcfsSystemTime N) hg_int_x hg_int_a
  have hfNeg_eq : ∀ i : Fin N, fNeg i = f₀ := fun i ↦ by
    ext j y
    by_cases hji : j = i
    · subst hji; simp [fNeg, f₀, expNegDensity_apply]
    · simp [fNeg, Function.update_of_ne hji]
  have hneg_pair : ∀ i : Fin N,
      Integrable (fun ω ↦
        fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XNeg i ω)) (fun j ↦ A j ω)) P ∧
      Integrable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fNeg i) x) μA ∧
      ∫ ω, fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XNeg i ω)) (fun j ↦ A j ω) ∂P =
        ∫ a : Fin N → ℝ,
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fNeg i) x) ∂μA := by
    intro i
    have hlaw_i :
        P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XNeg i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin N → ℝ ↦ ENNReal.ofReal (prodDensity f₀ x))).prod μA := by
      have hupd : (fun x : Fin N → ℝ ↦ prodDensity (Function.update
          (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x) = prodDensity f₀ := by
        ext x; exact congr_fun (congr_arg prodDensity (hfNeg_eq i)) x
      simpa only [hupd] using hXNegA_law i
    have hg_int_x : ∀ᵐ a ∂μA,
        Integrable (fun x : Fin N → ℝ ↦ fcfsSystemTime x a * prodDensity f₀ x) volume := by
      filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
      exact integrable_fcfsSystemTime_mul_exp hθ ha
    have hg_int_a : Integrable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity f₀ x‖) μA := by
      have hφ_meas : AEStronglyMeasurable (fun a : Fin N → ℝ ↦
          ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity f₀ x‖) μA :=
        (((measurable_fcfsSystemTime N).mul
          (hprod₀_meas.comp measurable_fst)).norm.stronglyMeasurable.integral_prod_left
          ).aestronglyMeasurable
      have hφ_bound : ∀ᵐ a ∂μA,
          ‖∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity f₀ x‖‖ ≤ (N : ℝ) * θ := by
        filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
        have hnn : ∀ x : Fin N → ℝ, 0 ≤ fcfsSystemTime x a * prodDensity f₀ x := fun x ↦ by
          by_cases hx : ∀ j : Fin N, 0 ≤ x j
          · exact mul_nonneg (fcfsSystemTime_nonneg hx)
              (prod_nonneg fun j _ ↦ hf₀_nonneg j (x j))
          · push Not at hx
            obtain ⟨j₀, hj₀⟩ := hx
            have hp0 : prodDensity f₀ x = 0 := by
              rw [prodDensity_apply]
              exact prod_eq_zero (mem_univ j₀)
                (by simp [f₀, exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
            rw [hp0, mul_zero]
        have heq_int : ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a * prodDensity f₀ x‖ =
            ∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity f₀ x :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hnn x))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_int]
        exact (le_abs_self _).trans (norm_integral_fcfsSystemTime_exp_le hθ ha)
      exact (integrable_const ((N : ℝ) * θ)).mono' hφ_meas hφ_bound
    rw [hfNeg_eq i]
    exact integral_map_prod_withDensity ((hupd_meas (hXNeg_meas i) i).prodMk hA_pi_meas)
      hf₀_nonneg hf₀_meas hlaw_i (measurable_fcfsSystemTime N) hg_int_x hg_int_a
  have hLHS :
      (∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
        (fun j ↦ XNeg j ω) (fun j ↦ A j ω) ∂P) =
      ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, mm1ExpIswdEstimator θ x a * prodDensity f₀ x) ∂μA := by
    simp only [mm1WdEstimator_apply, wdIidEstimator_apply]
    rw [integral_const_mul]
    rw [integral_sum univ
      (f := fun i ω ↦
        fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XPos i ω)) (fun j ↦ A j ω) -
        fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XNeg i ω)) (fun j ↦ A j ω))
      fun i _ ↦ (hpos_pair i).1.sub (hneg_pair i).1]
    have hae_diff : ∀ i : Fin N,
        (fun a : Fin N → ℝ ↦
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fPos i) x) -
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * prodDensity (fNeg i) x)) =ᵐ[μA]
        fun a : Fin N → ℝ ↦
          ∫ x : Fin N → ℝ,
            fcfsSystemTime x a * (prodDensity (fPos i) x - prodDensity (fNeg i) x) := by
      intro i
      filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
      have hx_neg : Integrable (fun x : Fin N → ℝ ↦
          fcfsSystemTime x a * prodDensity (fNeg i) x) volume := by
        rw [hfNeg_eq i]; exact integrable_fcfsSystemTime_mul_exp hθ ha
      rw [← integral_sub (integrable_fcfsSystemTime_mul_expPos hθ ha i) hx_neg]
      congr 1 with x; ring
    have hterm : ∀ i : Fin N,
        (∫ ω,
          fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XPos i ω)) (fun j ↦ A j ω) -
          fcfsSystemTime (Function.update (fun j ↦ X j ω) i (XNeg i ω)) (fun j ↦ A j ω) ∂P) =
        ∫ a : Fin N → ℝ,
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * (prodDensity (fPos i) x - prodDensity (fNeg i) x))
          ∂μA := fun i ↦ by
      rw [integral_sub (hpos_pair i).1 (hneg_pair i).1, (hpos_pair i).2.2, (hneg_pair i).2.2,
        ← integral_sub (hpos_pair i).2.1 (hneg_pair i).2.1]
      exact integral_congr_ae (hae_diff i)
    have hint_diff : ∀ i : Fin N, Integrable (fun a : Fin N → ℝ ↦
        ∫ x : Fin N → ℝ, fcfsSystemTime x a * (prodDensity (fPos i) x - prodDensity (fNeg i) x))
        μA := fun i ↦ ((hpos_pair i).2.1.sub (hneg_pair i).2.1).congr (hae_diff i)
    have hsum_int :
        (∑ i : Fin N, ∫ a : Fin N → ℝ,
          (∫ x : Fin N → ℝ, fcfsSystemTime x a * (prodDensity (fPos i) x - prodDensity (fNeg i) x))
          ∂μA) =
        ∫ a : Fin N → ℝ, (∑ i : Fin N,
          ∫ x : Fin N → ℝ, fcfsSystemTime x a * (prodDensity (fPos i) x - prodDensity (fNeg i) x))
          ∂μA :=
      (integral_sum univ fun i _ ↦ hint_diff i).symm
    rw [sum_congr rfl fun i _ ↦ hterm i, hsum_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
    exact (integral_mm1ExpIswd_eq_wd_sum hθ ha).symm
  exact hLHS.trans (integral_mm1ExpIswd_prod_eq hθ hη hX_meas hA_meas hXA_law).symm

/-- **Full Random-Interarrival M/M/1 Classical WD Unbiasedness Theorem**: for an M/M/1 queue
with i.i.d. $\mathrm{Exp}(\theta)$ service times ($\theta > 0$) and i.i.d. $\mathrm{Exp}(\eta)$
interarrival times ($\eta > 0$), differentiating $\mathbb{E}[T_N(\mathbf{X}, \mathbf{A})]$
w.r.t. $\theta$ equals the expectation of the classical weak-derivative estimator. -/
theorem hasDerivAt_mm1_exp_interarrival_wd {N : ℕ} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X XPos XNeg A : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P)
    (hXPos_meas : ∀ i, AEMeasurable (XPos i) P)
    (hXNeg_meas : ∀ i, AEMeasurable (XNeg i) P)
    (hA_meas : ∀ j, AEMeasurable (A j) P)
    (hXA_law : P.map (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)))
    (hXPosA_law : ∀ i : Fin N,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XPos i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expPosDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)))
    (hXNegA_law : ∀ i : Fin N,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XNeg i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin N → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹))) :
    HasDerivAt
      (fun t ↦ ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)))
      (∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
        (fun j ↦ XNeg j ω) (fun j ↦ A j ω) ∂P)
      θ := by
  have hderiv := hasDerivAt_mm1_exp_interarrival (N := N) hθ hη
  dsimp only at hderiv
  have hiswd := integral_mm1ExpIswd_prod_eq hθ hη hX_meas hA_meas hXA_law
  have hwd := mm1_exp_interarrival_wd_eq_iswd hθ hη hX_meas hXPos_meas hXNeg_meas hA_meas
    hXA_law hXPosA_law hXNegA_law
  exact hderiv.congr_deriv (hwd.trans hiswd).symm

end ClassicalWeakDerivativeEquivalence

end Papers.arxiv_2209_13184
