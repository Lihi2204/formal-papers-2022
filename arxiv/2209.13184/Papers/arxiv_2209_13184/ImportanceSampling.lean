module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v3),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Exponential

/-!
# Importance Sampling Estimator, Unbiasedness, and Variance

Formalizes Section 3.1 of Cheng Jie and Michael C. Fu, *Using Importance Sampling in Estimating
Weak Derivative* (`arXiv:2209.13184v3`): basic properties of the likelihood-ratio weight and
sample variance estimator (`Papers.arxiv_2209_13184.Defs`), the two equivalent integral
representations of the importance sampling variance $\sigma_q^2$, and Theorem 1 establishing
unbiasedness and variance $\sigma_q^2 / n$ for i.i.d. draws from the importance density $q$.

## Main declarations

- `Papers.arxiv_2209_13184.isSampleVariance_nonneg`, `Papers.arxiv_2209_13184.isWeight_mul_eq`,
  `Papers.arxiv_2209_13184.isWeight_sq_mul_eq`: basic properties of `isWeight` and
  `isSampleVariance`.
- `Papers.arxiv_2209_13184.integral_isWeight_eq`: single-sample importance sampling identity.
- `Papers.arxiv_2209_13184.isAsymptoticVariance_eq_centered`: equivalence of uncentered and
  centered integral representations of $\sigma_q^2$.
- `Papers.arxiv_2209_13184.integral_isEstimator_eq`,
  `Papers.arxiv_2209_13184.integral_isEstimator_eq_expectation_nominal`, and
  `Papers.arxiv_2209_13184.variance_isEstimator_eq`: Theorem 1 (unbiasedness and variance
  $\sigma_q^2 / n$).
- `Papers.arxiv_2209_13184.integral_isSampleVariance_eq`: unbiasedness factor $(n - 1)/n$ for the
  sample variance estimator $\hat{\sigma}_q^2$.

## Source correspondence

- `main.tex`, Section 3.1 (lines 363–417):
  - Equation (11) (lines 374–378): `integral_isWeight_eq`.
  - Theorem 1 and Equation (13) (lines 393–403): `isAsymptoticVariance_eq_centered`,
    `integral_isEstimator_eq`, `integral_isEstimator_eq_expectation_nominal`,
    `variance_isEstimator_eq`.
  - Sample variance expectation (lines 405–408): `integral_isSampleVariance_eq`.

## Formalization notes

Theorem 1 (`main.tex:395`) contains a subscript typo writing $\mathrm{Var}_q(\hat{\mu}_q) =
\sigma_p^2 / n$ for the estimator $\hat{\mu}_p$ defined on line 388, while equation (13) on lines
398–399 immediately defines $\sigma_q^2$ as the variance under $q$. We formalize the corrected
identity $\mathrm{Var}(\hat{\mu}_p) = \sigma_q^2 / n$.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter

namespace Papers.arxiv_2209_13184

section BasicIdentities

variable {α : Type*}

/-- Nonnegativity of the sample variance estimator:
$\hat{\sigma}_q^2(X_1, \dots, X_n) \ge 0$. -/
theorem isSampleVariance_nonneg {n : ℕ} (Y p q : α → ℝ) (X : Fin n → α) :
    0 ≤ isSampleVariance Y p q X := by
  simp only [isSampleVariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pointwise change-of-density identity: when $q(x) \ne 0$ whenever $Y(x) p(x) \ne 0$,
$(Y(x) p(x) / q(x)) q(x) = Y(x) p(x)$. -/
theorem isWeight_mul_eq {Y p q : α → ℝ}
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0) (x : α) :
    isWeight Y p q x * q x = Y x * p x := by
  rw [isWeight_apply]
  by_cases h : Y x * p x = 0
  · rw [h, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (hsupp x h)

/-- Pointwise second-moment change-of-density identity:
$(Y(x) p(x) / q(x))^2 q(x) = (Y(x) p(x))^2 / q(x)$ whenever $q(x) \ne 0$ on the support of
$Y p$. -/
theorem isWeight_sq_mul_eq {Y p q : α → ℝ}
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0) (x : α) :
    isWeight Y p q x ^ 2 * q x = (Y x * p x) ^ 2 / q x := by
  rw [isWeight_apply]
  by_cases h : Y x * p x = 0
  · rw [h, zero_div]
    ring
  · field_simp [hsupp x h]

end BasicIdentities

section Identities

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Single-sample importance sampling identity (Equation (11)):
$\int \frac{Y(x) p(x)}{q(x)} q(x)\,d\nu(x) = \int Y(x) p(x)\,d\nu(x)$. -/
theorem integral_isWeight_eq {Y p q : α → ℝ}
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0) :
    ∫ x, isWeight Y p q x * q x ∂ν = ∫ x, Y x * p x ∂ν := by
  congr 1 with x
  exact isWeight_mul_eq hsupp x

/-- Equivalence of the two integral representations of $\sigma_q^2$ in Equation (13):
$\int \frac{(Y(x) p(x))^2}{q(x)}\,d\nu(x) - \mu^2 =
\int \frac{(Y(x) p(x) - \mu q(x))^2}{q(x)}\,d\nu(x)$ whenever $q$ integrates to $1$,
$q(x) > 0$ whenever $Y(x) p(x) \ne 0$, and $\mu = \int Y(x) p(x)\,d\nu(x)$. -/
theorem isAsymptoticVariance_eq_centered {Y p q : α → ℝ} {μ : ℝ}
    (hq_int : ∫ x, q x ∂ν = 1)
    (hq_meas : Integrable q ν)
    (hYp_meas : Integrable (fun x ↦ Y x * p x) ν)
    (hsq_meas : Integrable (fun x ↦ (Y x * p x) ^ 2 / q x) ν)
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0)
    (hμ : μ = ∫ x, Y x * p x ∂ν) :
    isAsymptoticVariance ν Y p q μ = ∫ x, (Y x * p x - μ * q x) ^ 2 / q x ∂ν := by
  have hpoint : ∀ x, (Y x * p x - μ * q x) ^ 2 / q x =
      (Y x * p x) ^ 2 / q x - 2 * μ * (Y x * p x) + μ ^ 2 * q x := by
    intro x
    by_cases hq : q x = 0
    · have hYp : Y x * p x = 0 := by
        by_contra hne
        exact hsupp x hne hq
      simp [hq, hYp]
    · field_simp [hq]
      ring
  have hcongr : ∫ x, (Y x * p x - μ * q x) ^ 2 / q x ∂ν =
      ∫ x, ((Y x * p x) ^ 2 / q x - 2 * μ * (Y x * p x) + μ ^ 2 * q x) ∂ν := by
    congr 1 with x
    exact hpoint x
  rw [hcongr]
  have hint1 : Integrable (fun x ↦ (Y x * p x) ^ 2 / q x - 2 * μ * (Y x * p x)) ν :=
    hsq_meas.sub (hYp_meas.const_mul (2 * μ))
  have hint2 : Integrable (fun x ↦ μ ^ 2 * q x) ν := hq_meas.const_mul (μ ^ 2)
  rw [integral_add hint1 hint2, integral_sub hsq_meas (hYp_meas.const_mul (2 * μ)),
    integral_const_mul, integral_const_mul, hq_int, ← hμ]
  simp only [isAsymptoticVariance_def]
  ring

end Identities

section Theorem1

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α}

omit [IsProbabilityMeasure P] in
/-- Single-sample expectation under a random variable $X$ with density $q$ w.r.t. $\nu$:
$\mathbb{E}_P[Y(X) p(X) / q(X)] = \int Y(x) p(x)\,d\nu(x)$. -/
theorem integral_isWeight_comp_eq {Y p q : α → ℝ} {X : Ω → α}
    (hX : AEMeasurable X P)
    (hX_law : P.map X = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_meas : AEStronglyMeasurable (isWeight Y p q)
      (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0) :
    ∫ ω, isWeight Y p q (X ω) ∂P = ∫ x, Y x * p x ∂ν := by
  have hw_map : AEStronglyMeasurable (isWeight Y p q) (P.map X) := by
    rwa [hX_law]
  rw [← integral_map hX hw_map, hX_law]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hq_meas.real_toNNReal]
  have hsmul : ∫ x, (q x).toNNReal • isWeight Y p q x ∂ν =
      ∫ x, isWeight Y p q x * q x ∂ν := by
    congr 1 with x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (q x) (hq_nonneg x), mul_comm]
  rw [hsmul, integral_isWeight_eq hsupp]

/-- Single-sample variance under $X$ with density $q$ w.r.t. $\nu$:
$\mathrm{Var}_P(Y(X) p(X) / q(X)) = \sigma_q^2$. -/
theorem variance_isWeight_comp_eq {Y p q : α → ℝ} {X : Ω → α} {μ : ℝ}
    (hX : AEMeasurable X P)
    (hX_law : P.map X = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_memLp : MemLp (isWeight Y p q) 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0)
    (hμ : μ = ∫ x, Y x * p x ∂ν) :
    variance (fun ω ↦ isWeight Y p q (X ω)) P = isAsymptoticVariance ν Y p q μ := by
  have hw_map : MemLp (isWeight Y p q) 2 (P.map X) := by
    rwa [hX_law]
  have hwX_memLp : MemLp (fun ω ↦ isWeight Y p q (X ω)) 2 P :=
    (memLp_map_measure_iff hw_map.aestronglyMeasurable hX).mp hw_map
  rw [variance_eq_sub hwX_memLp]
  have hmean : P[fun ω ↦ isWeight Y p q (X ω)] = μ := by
    rw [hμ]
    exact integral_isWeight_comp_eq hX hX_law hq_nonneg hq_meas
      hw_memLp.aestronglyMeasurable hsupp
  rw [hmean]
  have hsq_meas : AEStronglyMeasurable (fun x ↦ isWeight Y p q x ^ 2) (P.map X) := by
    rw [hX_law]
    exact hw_memLp.aestronglyMeasurable.pow 2
  have hsq : ∫ ω, (isWeight Y p q (X ω)) ^ 2 ∂P = ∫ x, (Y x * p x) ^ 2 / q x ∂ν := by
    rw [← integral_map hX hsq_meas, hX_law]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hq_meas.real_toNNReal]
    congr 1 with x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (q x) (hq_nonneg x), mul_comm,
      isWeight_sq_mul_eq hsupp x]
  simp only [Pi.pow_apply, hsq, isAsymptoticVariance_def]

/-- **Theorem 1** (`main.tex`, Section 3.1, lines 393–403), Part 1 (Unbiasedness):
For $n \ge 1$ identically distributed draws $X_1, \dots, X_n$ with density $q$ w.r.t. $\nu$,
$\mathbb{E}_P[\hat{\mu}_p(X_1, \dots, X_n)] = \mu$. -/
theorem integral_isEstimator_eq {n : ℕ} (hn : 0 < n) {Y p q : α → ℝ} {X : Fin n → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, P.map (X i) = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_int : Integrable (isWeight Y p q) (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0) :
    ∫ ω, isEstimator Y p q (fun i ↦ X i ω) ∂P = ∫ x, Y x * p x ∂ν := by
  rw [isEstimator_def]
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ isWeight Y p q (X i ω)) P := by
    intro i
    have hw_map : Integrable (isWeight Y p q) (P.map (X i)) := by
      rwa [hX_law i]
    exact (integrable_map_measure hw_map.aestronglyMeasurable (hX i)).mp hw_map
  have hsum_int : ∀ s : Finset (Fin n),
      (∫ ω, ∑ i ∈ s, isWeight Y p q (X i ω) ∂P =
        ∑ i ∈ s, ∫ ω, isWeight Y p q (X i ω) ∂P) ∧
      Integrable (fun ω ↦ ∑ i ∈ s, isWeight Y p q (X i ω)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      refine ⟨?_, (hint_i a).add ih.2⟩
      rw [integral_add (hint_i a) ih.2, ih.1]
  rw [integral_const_mul, (hsum_int univ).1]
  have hsum : ∑ i : Fin n, ∫ ω, isWeight Y p q (X i ω) ∂P =
      (n : ℝ) * ∫ x, Y x * p x ∂ν := by
    simp only [integral_isWeight_comp_eq (hX _) (hX_law _) hq_nonneg hq_meas
      hw_int.aestronglyMeasurable hsupp,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]

/-- **Theorem 1** (`main.tex`, Section 3.1, lines 393–403), nominal expectation form:
under the hypotheses of `integral_isEstimator_eq`, if $Z$ has nominal density $p$ w.r.t. $\nu$,
then $\mathbb{E}_P[\hat{\mu}_p(X_1, \dots, X_n)] = \mathbb{E}_{P'}[Y(Z)]$. -/
theorem integral_isEstimator_eq_expectation_nominal {n : ℕ} (hn : 0 < n) {Y p q : α → ℝ}
    {X : Fin n → Ω → α} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → α}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, P.map (X i) = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_int : Integrable (isWeight Y p q) (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0)
    (hZ : AEMeasurable Z P')
    (hZ_law : P'.map Z = ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_meas : Measurable p)
    (hY_meas : AEStronglyMeasurable Y (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))) :
    ∫ ω, isEstimator Y p q (fun i ↦ X i ω) ∂P = ∫ ω', Y (Z ω') ∂P' := by
  have hY_map : AEStronglyMeasurable Y (P'.map Z) := by
    rwa [hZ_law]
  rw [integral_isEstimator_eq hn hX hX_law hq_nonneg hq_meas hw_int hsupp,
    ← integral_map hZ hY_map, hZ_law]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hp_meas.real_toNNReal]
  congr 1 with x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (p x) (hp_nonneg x), mul_comm]

/-- **Theorem 1** (`main.tex`, Section 3.1, lines 393–403), Part 2 (Variance):
For $n \ge 1$ independent identically distributed draws $X_1, \dots, X_n$ with density $q$
w.r.t. $\nu$, $\mathrm{Var}_P(\hat{\mu}_p(X_1, \dots, X_n)) = \sigma_q^2 / n$. -/
theorem variance_isEstimator_eq {n : ℕ} (hn : 0 < n) {Y p q : α → ℝ} {X : Fin n → Ω → α}
    {μ : ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_meas : Measurable (isWeight Y p q))
    (hw_memLp : MemLp (isWeight Y p q) 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0)
    (hμ : μ = ∫ x, Y x * p x ∂ν) :
    variance (fun ω ↦ isEstimator Y p q (fun i ↦ X i ω)) P =
      isAsymptoticVariance ν Y p q μ / n := by
  have hrew : (fun ω ↦ isEstimator Y p q (fun i ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, isWeight Y p q (X i ω) := by
    rw [isEstimator_def]
  rw [hrew, variance_const_mul]
  have hw_memLp_i : ∀ i : Fin n, MemLp (fun ω ↦ isWeight Y p q (X i ω)) 2 P := by
    intro i
    have hw_map : MemLp (isWeight Y p q) 2 (P.map (X i)) := by
      rwa [hX_law i]
    exact (memLp_map_measure_iff hw_map.aestronglyMeasurable (hX i)).mp hw_map
  have hw_indep : iIndepFun (fun i ω ↦ isWeight Y p q (X i ω)) P :=
    hX_indep.comp (fun _ ↦ isWeight Y p q) (fun _ ↦ hw_meas)
  have hsum_var : ∀ s : Finset (Fin n),
      (variance (fun ω ↦ ∑ i ∈ s, isWeight Y p q (X i ω)) P =
        ∑ i ∈ s, variance (fun ω ↦ isWeight Y p q (X i ω)) P) ∧
      MemLp (fun ω ↦ ∑ i ∈ s, isWeight Y p q (X i ω)) 2 P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by exact variance_zero P, by simp⟩
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      have ha_mem : MemLp (fun ω ↦ isWeight Y p q (X a ω)) 2 P := hw_memLp_i a
      have hind : IndepFun (fun ω ↦ isWeight Y p q (X a ω))
          (fun ω ↦ ∑ i ∈ s, isWeight Y p q (X i ω)) P := by
        convert (hw_indep.indepFun_finsetSum_of_notMem₀
          (fun i ↦ hw_meas.comp_aemeasurable (hX i)) ha).symm using 1
        ext ω
        simp only [Finset.sum_apply]
      refine ⟨?_, ha_mem.add ih.2⟩
      rw [hind.variance_fun_add ha_mem ih.2, ih.1]
  rw [(hsum_var univ).1]
  simp only [variance_isWeight_comp_eq (hX _) (hX_law _) hq_nonneg hq_meas hw_memLp hsupp hμ,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn_ne]

private lemma sum_sub_mean_sq {n : ℕ} (hn : (n : ℝ) ≠ 0) (w : Fin n → ℝ) (μ : ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (w i - (n : ℝ)⁻¹ * ∑ j : Fin n, w j) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (w i - μ) ^ 2 -
        ((n : ℝ)⁻¹ * ∑ j : Fin n, w j - μ) ^ 2 := by
  set m : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, w j
  have hpoint : ∀ i : Fin n,
      (w i - μ) ^ 2 = (w i - m) ^ 2 + 2 * (m - μ) * (w i - m) + (m - μ) ^ 2 := by
    intro i; ring
  have hsum_zero : ∑ i : Fin n, (w i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp [m, mul_inv_cancel_left₀ hn]
  have hsum : ∑ i : Fin n, (w i - μ) ^ 2 =
      ∑ i : Fin n, (w i - m) ^ 2 + (n : ℝ) * (m - μ) ^ 2 := by
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, (w i - μ) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (w i - m) ^ 2 + (m - μ) ^ 2 := by
    rw [hsum, mul_add, inv_mul_cancel_left₀ hn]
  linarith

omit [IsProbabilityMeasure P] in
private lemma memLp_finset_sum_eq {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)))

omit [IsProbabilityMeasure P] in
private lemma integral_finset_sum_eq {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P) ∧
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (mem_insert_self a s)
    have hs_int := ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
    simp only [sum_insert ha]
    exact ⟨by rw [integral_add ha_int hs_int.2, hs_int.1], ha_int.add hs_int.2⟩

/-- Expectation of the sample variance estimator under i.i.d. draws from $q$:
$\mathbb{E}_P[\hat{\sigma}_q^2(X_1, \dots, X_n)] = \frac{n - 1}{n} \sigma_q^2$. -/
theorem integral_isSampleVariance_eq {n : ℕ} (hn : 0 < n) {Y p q : α → ℝ}
    {X : Fin n → Ω → α} {μ : ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q)
    (hw_meas : Measurable (isWeight Y p q))
    (hw_memLp : MemLp (isWeight Y p q) 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0)
    (hμ : μ = ∫ x, Y x * p x ∂ν) :
    ∫ ω, isSampleVariance Y p q (fun i ↦ X i ω) ∂P =
      ((n : ℝ) - 1) / (n : ℝ) * isAsymptoticVariance ν Y p q μ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  let W : Fin n → Ω → ℝ := fun i ω ↦ isWeight Y p q (X i ω)
  let M : Ω → ℝ := fun ω ↦ isEstimator Y p q (fun i ↦ X i ω)
  have hw_memLp_i : ∀ i : Fin n, MemLp (W i) 2 P := by
    intro i
    have hw_map : MemLp (isWeight Y p q) 2 (P.map (X i)) := by rwa [hX_law i]
    exact (memLp_map_measure_iff hw_map.aestronglyMeasurable (hX i)).mp hw_map
  have hint_sq_i : ∀ i : Fin n, Integrable (fun ω ↦ (W i ω - μ) ^ 2) P :=
    fun i ↦ ((hw_memLp_i i).sub (memLp_const μ)).integrable_sq
  have hsum_int_sq : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (W i ω - μ) ^ 2) P :=
    (integral_finset_sum_eq univ (fun i _ ↦ hint_sq_i i)).2.const_mul (n : ℝ)⁻¹
  have hM_mem : MemLp M 2 P := by
    have hrew : M = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω := by
      dsimp only [M, W]
      rw [isEstimator_def]
    rw [hrew]
    exact (memLp_finset_sum_eq univ (fun i _ ↦ hw_memLp_i i)).const_mul (n : ℝ)⁻¹
  have hint_sq_M : Integrable (fun ω ↦ (M ω - μ) ^ 2) P :=
    (hM_mem.sub (memLp_const μ)).integrable_sq
  have hdecomp : (fun ω ↦ isSampleVariance Y p q (fun i ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (W i ω - μ) ^ 2 - (M ω - μ) ^ 2 := by
    ext ω
    simp only [isSampleVariance_apply, isEstimator_def]
    exact sum_sub_mean_sq hn_ne (fun i ↦ W i ω) μ
  rw [hdecomp, integral_sub hsum_int_sq hint_sq_M, integral_const_mul,
    (integral_finset_sum_eq univ (fun i _ ↦ hint_sq_i i)).1]
  have hvar_i : ∀ i : Fin n,
      ∫ ω, (W i ω - μ) ^ 2 ∂P = isAsymptoticVariance ν Y p q μ := by
    intro i
    have hmean_i : ∫ ω, W i ω ∂P = μ := by
      rw [hμ]
      exact integral_isWeight_comp_eq (hX i) (hX_law i) hq_nonneg hq_meas
        hw_memLp.aestronglyMeasurable hsupp
    have hvar_eq := variance_eq_integral (hw_memLp_i i).aestronglyMeasurable.aemeasurable
    rw [hmean_i] at hvar_eq
    rw [← hvar_eq]
    exact variance_isWeight_comp_eq (hX i) (hX_law i) hq_nonneg hq_meas hw_memLp hsupp hμ
  have hq_prob : IsProbabilityMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    ⟨by rw [← hX_law ⟨0, hn⟩,
          Measure.map_apply_of_aemeasurable (hX ⟨0, hn⟩) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have hw_int : Integrable (isWeight Y p q) (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    hw_memLp.integrable one_le_two
  have hmean_M : ∫ ω, M ω ∂P = μ := by
    rw [hμ]
    exact integral_isEstimator_eq hn hX hX_law hq_nonneg hq_meas hw_int hsupp
  have hvar_M : ∫ ω, (M ω - μ) ^ 2 ∂P = isAsymptoticVariance ν Y p q μ / n := by
    have hvar_eq := variance_eq_integral hM_mem.aestronglyMeasurable.aemeasurable
    rw [hmean_M] at hvar_eq
    rw [← hvar_eq]
    exact variance_isEstimator_eq hn hX hX_indep hX_law hq_nonneg hq_meas
      hw_meas hw_memLp hsupp hμ
  simp only [hvar_i, hvar_M, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

end Theorem1

section CounterexampleAndWitness

private lemma integrable_ite_nonneg_pow_mul_exp (c : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ if 0 ≤ x then c * x ^ k * Real.exp (-(r * x)) else 0) volume := by
  have hind : (fun x : ℝ ↦ if 0 ≤ x then c * x ^ k * Real.exp (-(r * x)) else 0) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ ↦ c * x ^ k * Real.exp (-(r * x))) := by
    ext x
    simp [Set.indicator_apply]
  rw [hind, integrable_indicator_iff measurableSet_Ici]
  have hrew : (fun x : ℝ ↦ c * x ^ k * Real.exp (-(r * x))) =
      fun x : ℝ ↦ c * (Real.exp (-r * x) * x ^ k) := by
    ext x; ring
  rw [hrew]
  refine Integrable.const_mul ?_ c
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ x ^ k) (Set.Ici 0) :=
    (continuous_pow k).continuousOn.locallyIntegrableOn measurableSet_Ici
  have hbig : (fun x : ℝ ↦ x ^ k) =O[atTop] fun x : ℝ ↦ Real.exp ((r / 2) * x) := by
    have h1 := ((isLittleO_rpow_exp_atTop (k : ℝ)).comp_tendsto
      (tendsto_id.const_mul_atTop (half_pos hr))).isBigO.const_mul_left ((r / 2) ^ k)⁻¹
    refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [Function.comp_apply, id_eq, Real.rpow_natCast, mul_pow,
      inv_mul_cancel_left₀ (pow_ne_zero k (half_pos hr).ne')]
  exact integrableOn_exp_neg_mul_of_isBigO_exp hloc hbig (half_lt_self hr)

private lemma integral_ite_nonneg_pow_mul_exp (c : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, (if 0 ≤ x then c * x ^ k * Real.exp (-(r * x)) else 0) =
      c * (1 / r) ^ (k + 1) * (Nat.factorial k : ℝ) := by
  have hind : (fun x : ℝ ↦ if 0 ≤ x then c * x ^ k * Real.exp (-(r * x)) else 0) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ ↦ c * x ^ k * Real.exp (-(r * x))) := by
    ext x
    simp [Set.indicator_apply]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hrew : (fun x : ℝ ↦ c * x ^ k * Real.exp (-(r * x))) =
      fun x : ℝ ↦ c * (x ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r * x))) := by
    ext x
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, mul_assoc]
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [hrew, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hr,
    Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, mul_assoc]

/-- Counterexample backing `README.md` (`## Formalization Notes`, `main.tex:395`):
for $Y \equiv 1$, $p = \mathrm{Exp}(1)$, and $q = \mathrm{Exp}(1/2)$, the true importance
sampling variance $\sigma_q^2 / n = 1 / (3n)$ differs from the misprinted nominal variance
$\sigma_p^2 / n = 0$. -/
theorem variance_isEstimator_ne_nominal_variance {n : ℕ} (hn : 0 < n) :
    isAsymptoticVariance volume (fun _ ↦ (1 : ℝ)) (exponentialPDFReal 1)
        (exponentialPDFReal (2 : ℝ)⁻¹) 1 / n ≠
      isAsymptoticVariance volume (fun _ ↦ (1 : ℝ)) (exponentialPDFReal 1)
        (exponentialPDFReal 1) 1 / n := by
  have hq_var : isAsymptoticVariance volume (fun _ ↦ (1 : ℝ)) (exponentialPDFReal 1)
      (exponentialPDFReal (2 : ℝ)⁻¹) 1 = 1 / 3 := by
    have hrew : (fun x : ℝ ↦
        ((1 : ℝ) * exponentialPDFReal 1 x) ^ 2 / exponentialPDFReal (2 : ℝ)⁻¹ x) =
        fun x : ℝ ↦ if 0 ≤ x then 2 * x ^ 0 * Real.exp (-((3 / 2 : ℝ) * x)) else 0 := by
      ext x
      by_cases hx : 0 ≤ x
      · simp only [exponentialPDFReal, gammaPDFReal, hx, ↓reduceIte, Real.rpow_one,
          Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul, pow_zero]
        have hdiv : Real.exp (-x) ^ 2 / ((2 : ℝ)⁻¹ * Real.exp (-((2 : ℝ)⁻¹ * x))) =
            2 * Real.exp (-x * 2 - -((2 : ℝ)⁻¹ * x)) := by
          rw [← Real.exp_nat_mul, Real.exp_sub]; ring
        rw [hdiv]
        congr 2
        ring
      · simp [exponentialPDFReal, gammaPDFReal, hx]
    rw [isAsymptoticVariance_def, hrew, integral_ite_nonneg_pow_mul_exp 2 0 (by norm_num)]
    norm_num
  have hp_var : isAsymptoticVariance volume (fun _ ↦ (1 : ℝ)) (exponentialPDFReal 1)
      (exponentialPDFReal 1) 1 = 0 := by
    have hrew : (fun x : ℝ ↦
        ((1 : ℝ) * exponentialPDFReal 1 x) ^ 2 / exponentialPDFReal 1 x) =
        fun x : ℝ ↦ if 0 ≤ x then 1 * x ^ 0 * Real.exp (-(1 * x)) else 0 := by
      ext x
      by_cases hx : 0 ≤ x
      · simp only [exponentialPDFReal, gammaPDFReal, hx, ↓reduceIte, Real.rpow_one,
          Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul, pow_zero]
        have hne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
        field_simp [hne]
      · simp [exponentialPDFReal, gammaPDFReal, hx]
    rw [isAsymptoticVariance_def, hrew, integral_ite_nonneg_pow_mul_exp 1 0 one_pos]
    norm_num
  rw [hq_var, hp_var]
  simp [hn.ne']

/-- Non-vacuity witness instantiating all hypotheses of `integral_isEstimator_eq`,
`variance_isEstimator_eq`, `isAsymptoticVariance_eq_centered`, and
`integral_isSampleVariance_eq` simultaneously on $\Omega = \mathrm{Fin}\ 2 \to \mathbb{R}$ with
$P = \mathrm{Exp}(1/2)^{\otimes 2}$, $Y = \mathrm{id}$, $p = \mathrm{Exp}(1)$, and
$q = \mathrm{Exp}(1/2)$. -/
theorem theorem1_nonvacuity_witness :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    (∫ ω, isEstimator id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹)
        (fun i ↦ X i ω) ∂P = 1) ∧
    (variance (fun ω ↦ isEstimator id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹)
        (fun i ↦ X i ω)) P = 5 / 54) ∧
    (isAsymptoticVariance volume id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹) 1 =
      ∫ x : ℝ, (id x * exponentialPDFReal 1 x - 1 * exponentialPDFReal (2 : ℝ)⁻¹ x) ^ 2 /
        exponentialPDFReal (2 : ℝ)⁻¹ x) ∧
    ((∫ ω, isSampleVariance id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹)
        (fun i ↦ X i ω) ∂P =
      ((2 : ℝ) - 1) / (2 : ℝ) *
        isAsymptoticVariance volume id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹) 1) ∧
    (∫ ω, isSampleVariance id (exponentialPDFReal 1) (exponentialPDFReal (2 : ℝ)⁻¹)
        (fun i ↦ X i ω) ∂P = 5 / 54)) := by
  intro P X
  let Y : ℝ → ℝ := id
  let p : ℝ → ℝ := exponentialPDFReal 1
  let q : ℝ → ℝ := exponentialPDFReal (2 : ℝ)⁻¹
  have hq_prob : IsProbabilityMeasure (expMeasure (2 : ℝ)⁻¹) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hP_inst : ∀ i : Fin 2, IsProbabilityMeasure ((fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹) i) :=
    fun _ ↦ hq_prob
  have hX : ∀ i : Fin 2, AEMeasurable (X i) P :=
    fun i ↦ (measurable_pi_apply i).aemeasurable
  have hX_indep : iIndepFun X P :=
    iIndepFun_pi (fun _ : Fin 2 ↦ measurable_id.aemeasurable)
  have hX_law : ∀ i : Fin 2, P.map (X i) = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹) i).map_eq
  have hq_nonneg : ∀ x, 0 ≤ q x := exponentialPDFReal_nonneg (by norm_num)
  have hq_meas : Measurable q := measurable_exponentialPDFReal (2 : ℝ)⁻¹
  have hw_meas : Measurable (isWeight Y p q) :=
    (measurable_id.mul (measurable_exponentialPDFReal 1)).div hq_meas
  have hsupp : ∀ x, Y x * p x ≠ 0 → q x ≠ 0 := by
    intro x hx
    by_cases hx_pos : 0 < x
    · exact (exponentialPDFReal_pos (by norm_num) hx_pos).ne'
    · exfalso
      rcases eq_or_lt_of_le (not_lt.mp hx_pos) with rfl | hx_neg
      · simp [Y] at hx
      · have hp0 : p x = 0 := by
          simp [p, exponentialPDFReal, gammaPDFReal, not_le.mpr hx_neg]
        simp [hp0] at hx
  have hq_eq : q = fun x : ℝ ↦ if 0 ≤ x then (2 : ℝ)⁻¹ * x ^ 0 * Real.exp (-((2 : ℝ)⁻¹ * x))
      else 0 := by
    ext x; simp [q, exponentialPDFReal, gammaPDFReal]
  have hq_int_meas : Integrable q volume := by
    rw [hq_eq]; exact integrable_ite_nonneg_pow_mul_exp (2⁻¹) 0 (by norm_num)
  have hq_int : ∫ x, q x ∂volume = 1 := by
    rw [hq_eq, integral_ite_nonneg_pow_mul_exp (2⁻¹) 0 (by norm_num)]; norm_num
  have hYp_eq : (fun x : ℝ ↦ Y x * p x) =
      fun x : ℝ ↦ if 0 ≤ x then 1 * x ^ 1 * Real.exp (-(1 * x)) else 0 := by
    ext x; by_cases hx : 0 ≤ x <;> simp [Y, p, exponentialPDFReal, gammaPDFReal, hx]
  have hYp_meas : Integrable (fun x ↦ Y x * p x) volume := by
    rw [hYp_eq]; exact integrable_ite_nonneg_pow_mul_exp 1 1 one_pos
  have hμ : (1 : ℝ) = ∫ x, Y x * p x ∂volume := by
    rw [hYp_eq, integral_ite_nonneg_pow_mul_exp 1 1 one_pos]; norm_num
  have hsq_eq : (fun x : ℝ ↦ (Y x * p x) ^ 2 / q x) =
      fun x : ℝ ↦ if 0 ≤ x then 2 * x ^ 2 * Real.exp (-((3 / 2 : ℝ) * x)) else 0 := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [Y, p, q, id_eq, exponentialPDFReal, gammaPDFReal, hx, ↓reduceIte, Real.rpow_one,
        Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul]
      have hdiv : (x * Real.exp (-x)) ^ 2 / ((2 : ℝ)⁻¹ * Real.exp (-((2 : ℝ)⁻¹ * x))) =
          2 * x ^ 2 * Real.exp (-x * 2 - -((2 : ℝ)⁻¹ * x)) := by
        rw [mul_pow, ← Real.exp_nat_mul, Real.exp_sub]; ring
      rw [hdiv]; congr 2; ring
    · simp [Y, p, q, exponentialPDFReal, gammaPDFReal, hx]
  have hsq_meas : Integrable (fun x ↦ (Y x * p x) ^ 2 / q x) volume := by
    rw [hsq_eq]; exact integrable_ite_nonneg_pow_mul_exp 2 2 (by norm_num)
  have hsq_val : ∫ x, (Y x * p x) ^ 2 / q x ∂volume = 32 / 27 := by
    rw [hsq_eq, integral_ite_nonneg_pow_mul_exp 2 2 (by norm_num)]; norm_num
  have hw_memLp : MemLp (isWeight Y p q) 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
    rw [memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable,
      integrable_withDensity_iff hq_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hsq_meas.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nonneg x), isWeight_sq_mul_eq hsupp x]
  have hdens_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    hq_prob
  have hw_int : Integrable (isWeight Y p q) (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    hw_memLp.integrable one_le_two
  have hsample :
      ∫ ω, isSampleVariance Y p q (fun i ↦ X i ω) ∂P =
        ((2 : ℝ) - 1) / (2 : ℝ) * isAsymptoticVariance volume Y p q 1 := by
    have h := integral_isSampleVariance_eq (by norm_num : 0 < 2) hX hX_indep hX_law
      hq_nonneg hq_meas hw_meas hw_memLp hsupp hμ
    rw [Nat.cast_ofNat] at h
    exact h
  refine ⟨?_, ?_, ?_, hsample, ?_⟩
  · rw [integral_isEstimator_eq (by norm_num : 0 < 2) hX hX_law hq_nonneg hq_meas hw_int hsupp,
      ← hμ]
  · rw [variance_isEstimator_eq (by norm_num : 0 < 2) hX hX_indep hX_law hq_nonneg hq_meas
      hw_meas hw_memLp hsupp hμ]
    simp only [isAsymptoticVariance_def, hsq_val]
    norm_num
  · exact isAsymptoticVariance_eq_centered hq_int hq_int_meas hYp_meas hsq_meas hsupp hμ
  · rw [hsample]
    simp only [isAsymptoticVariance_def, hsq_val]
    norm_num

end CounterexampleAndWitness

end Papers.arxiv_2209_13184
