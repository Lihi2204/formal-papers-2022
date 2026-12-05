module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2208_02127.CovidGammaKinetics
public import Papers.arxiv_2208_02127.OptimalClassification

import Mathlib.Topology.Order.IntermediateValue

/-!
# SARS-CoV-2 Gamma Kinetics: Likelihood Ratio, Null Boundary, and Threshold Theory

Formalizes the likelihood-ratio decomposition, strict monotonicity, Lebesgue null-boundary
condition $\rho(B(T)) = 0$, day-$0$ / zero-prevalence classification, unique critical threshold
$r^*(T) > 0$, and Figure 10 scaling monotonicity (Subsection 3.2) of Prajakta Bedekar,
Anthony J. Kearsley, and Paul N. Patrone, *Prevalence Estimation and Optimal Classification
Methods to Account for Time Dependence in Antibody Levels* (`arXiv:2208.02127v1`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_02127.covidPosPrefactor`,
  `Papers.arxiv_2208_02127.covidNegDensity_div_eq`,
  `Papers.arxiv_2208_02127.covidLikelihoodRatio`,
  `Papers.arxiv_2208_02127.covidLikelihoodRatio_eq_sum`: dimensionless Gamma prefactor,
  exponential-cancelling density ratio, log-odds likelihood ratio $\Lambda_T(r)$, and its
  positive-exponent power-law expansion on $(0, \infty)$.
- `Papers.arxiv_2208_02127.mem_optimalPosDomain_covid_iff_one_lt_likelihoodRatio`,
  `Papers.arxiv_2208_02127.mem_optimalNegDomain_covid_iff_likelihoodRatio_lt_one`,
  `Papers.arxiv_2208_02127.mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one`:
  characterizations of $D_P^*(T)$, $D_N^*(T)$, and $B(T)$ via $\Lambda_T(r)$.
- `Papers.arxiv_2208_02127.strictMonoOn_covidLikelihoodRatio`,
  `Papers.arxiv_2208_02127.subsingleton_decisionBoundary_covid`,
  `Papers.arxiv_2208_02127.measure_decisionBoundary_covid_eq_zero`,
  `Papers.arxiv_2208_02127.existsUnique_optimalThreshold_covid`: strict monotonicity of
  $\Lambda_T$ on $(0, \infty)$, proof of $\rho(B(T)) = 0$, and existence and uniqueness of the
  critical threshold $r^*(T) > 0$ partitioning $(0, \infty)$.
- `Papers.arxiv_2208_02127.optimalPosDomain_covid_eq_empty_of_prevalence_zero`,
  `Papers.arxiv_2208_02127.optimalNegDomain_covid_eq_of_prevalence_zero`,
  `Papers.arxiv_2208_02127.optimalPosDomain_covid_zero_eq_empty`,
  `Papers.arxiv_2208_02127.optimalNegDomain_covid_zero_eq`,
  `Papers.arxiv_2208_02127.strictMono_scale_optimalThreshold`,
  `Papers.arxiv_2208_02127.strictMono_scalar_multiple_optimalThreshold`: zero-prevalence and
  day-$0$ domain theorems together with Figure 10 downward threshold shift under incidence
  scaling.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset Filter MeasureTheory ProbabilityTheory Real Topology

section LikelihoodRatioAndThreshold

/-- Dimensionless likelihood-ratio prefactor comparing shape $a'$ against baseline shape $a$:
$$c(a, b, a') = \frac{\Gamma(a)}{\Gamma(a')\, b^{a' - a}}.$$ -/
@[expose] noncomputable def covidPosPrefactor (a b a' : ℝ) : ℝ :=
  Real.Gamma a / (Real.Gamma a' * b ^ (a' - a))

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidPosPrefactor`. -/
lemma covidPosPrefactor_def (a b a' : ℝ) :
    covidPosPrefactor a b a' = Real.Gamma a / (Real.Gamma a' * b ^ (a' - a)) := rfl

/-- Positivity of `Papers.arxiv_2208_02127.covidPosPrefactor` when $a, b, a' > 0$. -/
lemma covidPosPrefactor_pos {a b a' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') :
    0 < covidPosPrefactor a b a' := by
  rw [covidPosPrefactor_def]
  exact div_pos (Real.Gamma_pos_of_pos ha)
    (mul_pos (Real.Gamma_pos_of_pos ha') (Real.rpow_pos_of_pos hb _))

/-- Exact pointwise quotient identity cancelling the shared exponential factor $e^{-r / b}$:
$$\frac{N_{a', b}(r)}{N_{a, b}(r)} = \frac{\Gamma(a)}{\Gamma(a')\, b^{a' - a}}\, r^{a' - a}$$
for all $r > 0$. -/
theorem covidNegDensity_div_eq {a a' b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    covidNegDensity a' b r / covidNegDensity a b r =
      covidPosPrefactor a b a' * r ^ (a' - a) := by
  rw [covidNegDensity_eq hb hr.le, covidNegDensity_eq hb hr.le, covidPosPrefactor_def]
  have hexp : Real.exp (-r / b) ≠ 0 := (Real.exp_pos _).ne'
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hba : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb a).ne'
  have hrpow0 : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hpow_r : r ^ (a' - 1) = r ^ (a - 1) * r ^ (a' - a) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hpow_b : b ^ a' = b ^ a * b ^ (a' - a) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [hpow_r, hpow_b]
  field_simp

/-- Strict monotonicity of $r \mapsto r^\delta$ on $(0, \infty)$ for any $\delta > 0$. -/
lemma strictMonoOn_rpow_of_pos {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (fun r : ℝ ↦ r ^ δ) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow (Set.mem_Ioi.mp hx).le hxy hδ

/-- Log-odds likelihood ratio on day $T$ for the COVID-19 Gamma kinetic model:
$$\Lambda_T(r) = \frac{q(T) P(r, T)}{(1 - q(T)) N(r)}.$$ -/
@[expose] noncomputable def covidLikelihoodRatio (a b θ₁ θ₂ : ℝ) (f : ℕ → ℝ) (T : ℕ) (r : ℝ) :
    ℝ :=
  (cumulativePrevalence f T / (1 - cumulativePrevalence f T)) *
    (posCondDensity (fun x (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ x t) f r T /
      covidNegDensity a b r)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.covidLikelihoodRatio`. -/
lemma covidLikelihoodRatio_def (a b θ₁ θ₂ : ℝ) (f : ℕ → ℝ) (T : ℕ) (r : ℝ) :
    covidLikelihoodRatio a b θ₁ θ₂ f T r =
      (cumulativePrevalence f T / (1 - cumulativePrevalence f T)) *
        (posCondDensity (fun x (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ x t) f r T /
          covidNegDensity a b r) := rfl

/-- Pointwise equivalence between membership in `Papers.arxiv_2208_02127.optimalPosDomain` on
$(0, \infty)$ and $\Lambda_T(r) > 1$ whenever $q(T) < 1$ and $a, b > 0$. -/
theorem mem_optimalPosDomain_covid_iff_one_lt_likelihoodRatio {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T < 1)
    {r : ℝ} (hr : 0 < r) :
    r ∈ optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
        (cumulativePrevalence f T) ↔
      1 < covidLikelihoodRatio a b θ₁ θ₂ f T r := by
  have hden : 0 < (1 - cumulativePrevalence f T) * covidNegDensity a b r :=
    mul_pos (sub_pos.mpr hq) (covidNegDensity_pos ha hb hr)
  rw [mem_optimalPosDomain, covidLikelihoodRatio_def, Set.mem_Ioi, and_iff_right hr,
    ← one_lt_div hden, ← div_mul_div_comm]

/-- Pointwise equivalence between membership in `Papers.arxiv_2208_02127.optimalNegDomain` on
$(0, \infty)$ and $\Lambda_T(r) < 1$ whenever $q(T) < 1$ and $a, b > 0$. -/
theorem mem_optimalNegDomain_covid_iff_likelihoodRatio_lt_one {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T < 1)
    {r : ℝ} (hr : 0 < r) :
    r ∈ optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
        (cumulativePrevalence f T) ↔
      covidLikelihoodRatio a b θ₁ θ₂ f T r < 1 := by
  have hden : 0 < (1 - cumulativePrevalence f T) * covidNegDensity a b r :=
    mul_pos (sub_pos.mpr hq) (covidNegDensity_pos ha hb hr)
  rw [mem_optimalNegDomain, covidLikelihoodRatio_def, Set.mem_Ioi, and_iff_right hr,
    ← div_lt_one hden, ← div_mul_div_comm]

/-- Equal-likelihood condition $\Lambda_T(r) = 1$ on $r > 0$. -/
theorem mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T < 1)
    {r : ℝ} (hr : 0 < r) :
    r ∈ decisionBoundary (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
        (cumulativePrevalence f T) ↔
      covidLikelihoodRatio a b θ₁ θ₂ f T r = 1 := by
  have hden : (1 - cumulativePrevalence f T) * covidNegDensity a b r ≠ 0 :=
    (mul_pos (sub_pos.mpr hq) (covidNegDensity_pos ha hb hr)).ne'
  rw [mem_decisionBoundary, covidLikelihoodRatio_def, Set.mem_Ioi, and_iff_right hr,
    ← div_eq_one_iff_eq hden, ← div_mul_div_comm]

/-- Power-law decomposition of `Papers.arxiv_2208_02127.covidLikelihoodRatio` on $r > 0$:
$$\Lambda_T(r) = \frac{f(T)}{1 - q(T)} +
  \sum_{t=1}^T \frac{f(T - t)}{1 - q(T)}\, c(a, b, a(t))\, r^{a(t) - a}.$$ -/
theorem covidLikelihoodRatio_eq_sum {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    {r : ℝ} (hr : 0 < r) :
    covidLikelihoodRatio a b θ₁ θ₂ f T r =
      f T / (1 - cumulativePrevalence f T) +
        ∑ t ∈ Icc 1 T,
          (f (T - t) / (1 - cumulativePrevalence f T)) *
            covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
            r ^ (covidPosShape a θ₁ θ₂ t - a) := by
  let R : ℝ → ℕ → ℝ := fun x t ↦ covidPosResponse a b θ₁ θ₂ x t
  let N : ℝ → ℝ := covidNegDensity a b
  have h1q : 1 - cumulativePrevalence f T ≠ 0 := (sub_pos.mpr hq).ne'
  have hNr : N r ≠ 0 := (covidNegDensity_pos ha hb hr).ne'
  have hrefl : ∑ t ∈ range (T + 1), f t * R r (T - t) =
      ∑ t ∈ range (T + 1), f (T - t) * R r t := by
    rw [← sum_range_reflect (fun t ↦ f (T - t) * R r t) (T + 1)]
    refine sum_congr rfl fun t ht ↦ ?_
    have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [show T + 1 - 1 - t = T - t by omega, Nat.sub_sub_self htT]
  have hsplit : ∑ t ∈ range (T + 1), f (T - t) * R r t =
      f T * N r + ∑ t ∈ Icc 1 T, f (T - t) * N r * (R r t / N r) := by
    rw [sum_range_succ', add_comm]
    have h0 : f (T - 0) * R r 0 = f T * N r := by
      simp [R, N]
    rw [h0]
    congr 1
    refine sum_bij (fun x _ ↦ x + 1)
      (fun _ hx ↦ mem_Icc.mpr ⟨by omega, mem_range.mp hx⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ ⟨t - 1, mem_range.mpr (by have := mem_Icc.mp ht; omega),
        by have := mem_Icc.mp ht; omega⟩)
      (fun _ _ ↦ by rw [mul_assoc, mul_div_cancel₀ _ hNr])
  rw [covidLikelihoodRatio_def, div_mul_div_comm,
    cumulativePrevalence_mul_posCondDensity R r hf, hrefl, hsplit, add_div,
    mul_div_mul_right _ _ hNr, sum_div]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  dsimp only [R, N] at hNr ⊢
  rw [covidPosResponse_def, covidNegDensity_div_eq ha hb hr]
  field_simp

private lemma covidLikelihoodRatio_term_coef_pos {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T < 1)
    {t : ℕ} (ht : 0 < t) (hft : 0 < f (T - t)) :
    0 < (f (T - t) / (1 - cumulativePrevalence f T)) *
      covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) := by
  have ha' : a < covidPosShape a θ₁ θ₂ t := lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr ht)
  exact mul_pos (div_pos hft (sub_pos.mpr hq)) (covidPosPrefactor_pos ha hb (ha.trans ha'))

private lemma covidLikelihoodRatio_term_nonneg {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    0 ≤ (f (T - t) / (1 - cumulativePrevalence f T)) *
      covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
      x ^ (covidPosShape a θ₁ θ₂ t - a) := by
  have hft : 0 ≤ f (T - t) / (1 - cumulativePrevalence f T) :=
    div_nonneg (hf (T - t) (Nat.sub_le T t)) (sub_pos.mpr hq).le
  have ha' : 0 < covidPosShape a θ₁ θ₂ t := covidPosShape_pos ha hθ₁ hθ₂ (Nat.cast_nonneg t)
  exact mul_nonneg (mul_nonneg hft (covidPosPrefactor_pos ha hb ha').le) (Real.rpow_nonneg hx _)

/-- Strict monotonicity of the log-odds likelihood ratio $\Lambda_T$ on $(0, \infty)$ whenever
$a, b, \theta_1 > 0$, $\theta_2 \ge 0$, $f \ge 0$, $q(T) < 1$, and $f(s) > 0$ for at least
one prior infection day $s < T$. -/
theorem strictMonoOn_covidLikelihoodRatio {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    (hs₀ : ∃ s < T, 0 < f s) :
    StrictMonoOn (covidLikelihoodRatio a b θ₁ θ₂ f T) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hrlt
  rw [covidLikelihoodRatio_eq_sum ha hb hf hq hr₁,
    covidLikelihoodRatio_eq_sum ha hb hf hq hr₂, add_lt_add_iff_left]
  obtain ⟨s, hsT, hfs⟩ := hs₀
  set t₁ : ℕ := T - s
  have ht₁_mem : t₁ ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
  have hft₁ : 0 < f (T - t₁) := by rwa [show T - t₁ = s by omega]
  have h1q : 0 < 1 - cumulativePrevalence f T := sub_pos.mpr hq
  refine sum_lt_sum ?_ ⟨t₁, ht₁_mem, ?_⟩
  · intro t _
    have hft : 0 ≤ f (T - t) / (1 - cumulativePrevalence f T) :=
      div_nonneg (hf (T - t) (Nat.sub_le T t)) h1q.le
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [covidPosShape_zero]
    · have ha' : a < covidPosShape a θ₁ θ₂ t :=
        lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0))
      have hc : 0 < covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) :=
        covidPosPrefactor_pos ha hb (ha.trans ha')
      exact mul_le_mul_of_nonneg_left
        (strictMonoOn_rpow_of_pos (sub_pos.mpr ha') hr₁ hr₂ hrlt).le
        (mul_nonneg hft hc.le)
  · have ht₁_pos : 0 < t₁ := (mem_Icc.mp ht₁_mem).1
    have ha' : a < covidPosShape a θ₁ θ₂ t₁ := lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr ht₁_pos)
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_rpow_of_pos (sub_pos.mpr ha') hr₁ hr₂ hrlt)
      (covidLikelihoodRatio_term_coef_pos ha hb hθ₁ hθ₂ hq ht₁_pos hft₁)

/-- The equal-likelihood boundary set $B(T) \subset (0, \infty)$ has at most one element for
any active COVID-19 Gamma kinetic model with $f(s) > 0$ for some $s < T$. -/
theorem subsingleton_decisionBoundary_covid {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    (hs₀ : ∃ s < T, 0 < f s) :
    (decisionBoundary (Set.Ioi 0) (covidNegDensity a b)
      (fun r ↦ posCondDensity (fun x (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ x t) f r T)
      (cumulativePrevalence f T)).Subsingleton := by
  have hmono := strictMonoOn_covidLikelihoodRatio ha hb hθ₁ hθ₂ hf hq hs₀
  exact fun r₁ hr₁ r₂ hr₂ ↦ hmono.injOn hr₁.1 hr₂.1
    (((mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one ha hb hq hr₁.1).mp hr₁).trans
      ((mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one ha hb hq hr₂.1).mp hr₂).symm)

/-- Lebesgue null-boundary property $\rho(B(T)) = 0$ for the COVID-19 Gamma kinetic model on
$\Omega = (0, \infty)$ when $f(s) > 0$ for at least one prior day $s < T$. -/
theorem measure_decisionBoundary_covid_eq_zero {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    (hs₀ : ∃ s < T, 0 < f s) :
    volume (decisionBoundary (Set.Ioi 0) (covidNegDensity a b)
      (fun r ↦ posCondDensity (fun x (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ x t) f r T)
      (cumulativePrevalence f T)) = 0 :=
  (subsingleton_decisionBoundary_covid ha hb hθ₁ hθ₂ hf hq hs₀).measure_zero volume

private lemma continuousOn_covidLikelihoodRatio {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1) :
    ContinuousOn (covidLikelihoodRatio a b θ₁ θ₂ f T) (Set.Ioi 0) := by
  have hsum_only : ContinuousOn (fun x : ℝ ↦
      ∑ t ∈ Icc 1 T,
        (f (T - t) / (1 - cumulativePrevalence f T)) *
          covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
          x ^ (covidPosShape a θ₁ θ₂ t - a)) (Set.Ioi 0) := by
    induction (Icc 1 T) using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      refine (continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne')).add ih
  exact (continuousOn_const.add hsum_only).congr fun _ hx ↦
    covidLikelihoodRatio_eq_sum ha hb hf hq hx

/-- Existence and uniqueness of a positive critical threshold $r^*(T) \in (0, \infty)$ when
$f(T) < 1 - q(T)$ and $f(s) > 0$ for some prior day $s < T$, partitioning $\Omega = (0, \infty)$
into $(r^*(T), \infty)$, $(0, r^*(T))$, and $\{r^*(T)\}$. -/
theorem existsUnique_optimalThreshold_covid {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    (hs₀ : ∃ s < T, 0 < f s)
    (hfT_lt : f T < 1 - cumulativePrevalence f T) :
    ∃ rStar ∈ Set.Ioi (0 : ℝ),
      (∀ r ∈ Set.Ioi (0 : ℝ),
        (r ∈ optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
            (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
            (cumulativePrevalence f T) ↔ rStar < r) ∧
        (r ∈ optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
            (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
            (cumulativePrevalence f T) ↔ r < rStar) ∧
        (r ∈ decisionBoundary (Set.Ioi 0) (covidNegDensity a b)
            (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
            (cumulativePrevalence f T) ↔ r = rStar)) := by
  let Λ : ℝ → ℝ := covidLikelihoodRatio a b θ₁ θ₂ f T
  have hmono : StrictMonoOn Λ (Set.Ioi 0) :=
    strictMonoOn_covidLikelihoodRatio ha hb hθ₁ hθ₂ hf hq hs₀
  have hcont : ContinuousOn Λ (Set.Ioi 0) :=
    continuousOn_covidLikelihoodRatio ha hb hf hq
  obtain ⟨s, hsT, hfs⟩ := hs₀
  set t₁ : ℕ := T - s
  have ht₁_mem : t₁ ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
  have hft₁ : 0 < f (T - t₁) := by rwa [show T - t₁ = s by omega]
  have h1q : 0 < 1 - cumulativePrevalence f T := sub_pos.mpr hq
  have hbase : f T / (1 - cumulativePrevalence f T) < 1 := (div_lt_one h1q).mpr hfT_lt
  have hsum_tendsto0 : Tendsto (fun x : ℝ ↦
      ∑ t ∈ Icc 1 T,
        (f (T - t) / (1 - cumulativePrevalence f T)) *
          covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
          x ^ (covidPosShape a θ₁ θ₂ t - a))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have h0 : (∑ _t ∈ Icc 1 T, (0 : ℝ)) = 0 := sum_const_zero
    conv_rhs => rw [← h0]
    refine tendsto_finsetSum (Icc 1 T) fun t ht ↦ ?_
    have hδ_pos : 0 < covidPosShape a θ₁ θ₂ t - a :=
      sub_pos.mpr (lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr (mem_Icc.mp ht).1))
    have htend_pow : Tendsto (fun x : ℝ ↦ x ^ (covidPosShape a θ₁ θ₂ t - a))
        (𝓝[>] (0 : ℝ)) (nhds 0) := by
      have hcat := (Real.continuousAt_rpow_const 0 (covidPosShape a θ₁ θ₂ t - a)
        (Or.inr hδ_pos.le)).continuousWithinAt (s := Set.Ioi (0 : ℝ))
      dsimp only [ContinuousWithinAt] at hcat
      rwa [Real.zero_rpow hδ_pos.ne'] at hcat
    simpa only [mul_zero] using tendsto_const_nhds.mul htend_pow
  have htend0 : Tendsto Λ (𝓝[>] (0 : ℝ)) (nhds (f T / (1 - cumulativePrevalence f T))) := by
    have heq : Λ =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦
        f T / (1 - cumulativePrevalence f T) +
          ∑ t ∈ Icc 1 T,
            (f (T - t) / (1 - cumulativePrevalence f T)) *
              covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
              x ^ (covidPosShape a θ₁ θ₂ t - a) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact covidLikelihoodRatio_eq_sum ha hb hf hq hx
    refine Tendsto.congr' heq.symm ?_
    simpa using tendsto_const_nhds.add hsum_tendsto0
  obtain ⟨x₁, hx₁_lt, hx₁_pos⟩ :=
    ((htend0.eventually (eventually_lt_nhds hbase)).and self_mem_nhdsWithin).exists
  have ht₁_pos : 0 < t₁ := (mem_Icc.mp ht₁_mem).1
  have ha' : a < covidPosShape a θ₁ θ₂ t₁ := lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr ht₁_pos)
  have hcoef := covidLikelihoodRatio_term_coef_pos ha hb hθ₁ hθ₂ hq ht₁_pos hft₁
  have hlow_tendsto : Tendsto (fun x : ℝ ↦
      ((f (T - t₁) / (1 - cumulativePrevalence f T)) *
        covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t₁)) *
        x ^ (covidPosShape a θ₁ θ₂ t₁ - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha')).const_mul_atTop hcoef
  obtain ⟨x₂, hx₂_gt1, hx₂_ge⟩ :=
    ((hlow_tendsto.eventually (eventually_gt_atTop 1)).and (eventually_ge_atTop x₁)).exists
  have hx₂_pos : x₂ ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le (Set.mem_Ioi.mp hx₁_pos) hx₂_ge
  have hx₂_gt : 1 < Λ x₂ := by
    have hsingle : (fun t : ℕ ↦
        (f (T - t) / (1 - cumulativePrevalence f T)) *
          covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
          x₂ ^ (covidPosShape a θ₁ θ₂ t - a)) t₁ ≤
        ∑ t ∈ Icc 1 T,
          (f (T - t) / (1 - cumulativePrevalence f T)) *
            covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
            x₂ ^ (covidPosShape a θ₁ θ₂ t - a) :=
      single_le_sum (fun t _ ↦ covidLikelihoodRatio_term_nonneg ha hb hθ₁.le hθ₂ hf hq
        (Set.mem_Ioi.mp hx₂_pos).le t) ht₁_mem
    have hΛ_eq := covidLikelihoodRatio_eq_sum (θ₁ := θ₁) (θ₂ := θ₂) ha hb hf hq hx₂_pos
    have hfT_nonneg : 0 ≤ f T / (1 - cumulativePrevalence f T) :=
      div_nonneg (hf T le_rfl) h1q.le
    dsimp only [Λ] at hΛ_eq ⊢
    dsimp only at hsingle
    linarith
  have hIcc_sub : Set.Icc x₁ x₂ ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx ↦ lt_of_lt_of_le (Set.mem_Ioi.mp hx₁_pos) hx.1
  obtain ⟨rStar, hrStar_mem, hrStar_eq⟩ :=
    intermediate_value_Icc hx₂_ge (hcont.mono hIcc_sub) ⟨hx₁_lt.le, hx₂_gt.le⟩
  have hrStar_pos : rStar ∈ Set.Ioi (0 : ℝ) := hIcc_sub hrStar_mem
  refine ⟨rStar, hrStar_pos, fun r hr ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_optimalPosDomain_covid_iff_one_lt_likelihoodRatio ha hb hq hr, ← hrStar_eq]
    exact hmono.lt_iff_lt hrStar_pos hr
  · rw [mem_optimalNegDomain_covid_iff_likelihoodRatio_lt_one ha hb hq hr, ← hrStar_eq]
    exact hmono.lt_iff_lt hr hrStar_pos
  · rw [mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one ha hb hq hr, ← hrStar_eq]
    exact ⟨fun heq ↦ hmono.injOn hr hrStar_pos heq, fun heq ↦ by rw [heq]⟩

/-- Zero-prevalence optimal positive domain: when $q(T) = 0$, $D_P^*(T) = \emptyset$. -/
theorem optimalPosDomain_covid_eq_empty_of_prevalence_zero {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T = 0) :
    optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
        (cumulativePrevalence f T) = ∅ := by
  rw [hq]
  exact optimalPosDomain_zero_eq_empty _ fun _ hr ↦ (covidNegDensity_pos ha hb hr).le

/-- Zero-prevalence optimal negative domain: when $q(T) = 0$, $D_N^*(T) = (0, \infty)$. -/
theorem optimalNegDomain_covid_eq_of_prevalence_zero {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} {T : ℕ} (hq : cumulativePrevalence f T = 0) :
    optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x T)
        (cumulativePrevalence f T) = Set.Ioi 0 := by
  rw [hq]
  exact optimalNegDomain_zero_eq _ fun _ hr ↦ covidNegDensity_pos ha hb hr

private lemma day0_prevalence_mul_posCondDensity (a b θ₁ θ₂ : ℝ) {f : ℕ → ℝ}
    (hf0 : 0 ≤ f 0) (r : ℝ) :
    cumulativePrevalence f 0 *
        posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f r 0 =
      f 0 * covidNegDensity a b r := by
  have hf : ∀ t ≤ 0, 0 ≤ f t := fun t ht ↦ Nat.le_zero.mp ht ▸ hf0
  rw [cumulativePrevalence_mul_posCondDensity _ r hf]
  simp

/-- On day $T = 0$ (where $P(r, 0) = N(r)$), if $0 \le f(0) < 1 / 2$ then
$D_P^*(0) = \emptyset$. -/
theorem optimalPosDomain_covid_zero_eq_empty {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} (hf0_nonneg : 0 ≤ f 0) (hf0_lt : f 0 < 1 / 2) :
    optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x 0)
        (cumulativePrevalence f 0) = ∅ := by
  ext r
  simp only [mem_optimalPosDomain, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hr
  rw [day0_prevalence_mul_posCondDensity a b θ₁ θ₂ hf0_nonneg r, cumulativePrevalence_zero]
  exact mul_le_mul_of_nonneg_right (by linarith) (covidNegDensity_pos ha hb hr).le

/-- On day $T = 0$ (where $P(r, 0) = N(r)$), if $0 \le f(0) < 1 / 2$ then
$D_N^*(0) = (0, \infty)$. -/
theorem optimalNegDomain_covid_zero_eq {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℕ → ℝ} (hf0_nonneg : 0 ≤ f 0) (hf0_lt : f 0 < 1 / 2) :
    optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t) f x 0)
        (cumulativePrevalence f 0) = Set.Ioi 0 := by
  ext r
  simp only [mem_optimalNegDomain, and_iff_left_iff_imp]
  intro hr
  rw [day0_prevalence_mul_posCondDensity a b θ₁ θ₂ hf0_nonneg r, cumulativePrevalence_zero]
  exact mul_lt_mul_of_pos_right (by linarith) (covidNegDensity_pos ha hb hr)

/-- Scale monotonicity of the optimal threshold: odds-weight dominance implies
$r_2^*(T) < r_1^*(T)$. -/
theorem strictMono_scale_optimalThreshold {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {f₁ f₂ : ℕ → ℝ} {T : ℕ}
    (hf₁ : ∀ t ≤ T, 0 ≤ f₁ t) (hf₂ : ∀ t ≤ T, 0 ≤ f₂ t)
    (hq₁ : cumulativePrevalence f₁ T < 1) (hq₂ : cumulativePrevalence f₂ T < 1)
    (hs₂ : ∃ s < T, 0 < f₂ s)
    (hdom_le : ∀ t ≤ T, f₁ t / (1 - cumulativePrevalence f₁ T) ≤
      f₂ t / (1 - cumulativePrevalence f₂ T))
    (hdom_lt : ∃ s < T, f₁ s / (1 - cumulativePrevalence f₁ T) <
      f₂ s / (1 - cumulativePrevalence f₂ T))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbnd₁ : covidLikelihoodRatio a b θ₁ θ₂ f₁ T r₁ = 1)
    (hbnd₂ : covidLikelihoodRatio a b θ₁ θ₂ f₂ T r₂ = 1) :
    r₂ < r₁ := by
  obtain ⟨s, hsT, hlt_s⟩ := hdom_lt
  set t₁ : ℕ := T - s
  have ht₁_mem : t₁ ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
  have hΛ_lt : covidLikelihoodRatio a b θ₁ θ₂ f₁ T r₁ <
      covidLikelihoodRatio a b θ₁ θ₂ f₂ T r₁ := by
    rw [covidLikelihoodRatio_eq_sum ha hb hf₁ hq₁ hr₁,
      covidLikelihoodRatio_eq_sum ha hb hf₂ hq₂ hr₁]
    refine add_lt_add_of_le_of_lt (hdom_le T le_rfl) (sum_lt_sum (fun t _ ↦ ?_) ⟨t₁, ht₁_mem, ?_⟩)
    · have ha' := covidPosShape_pos ha hθ₁.le hθ₂ (Nat.cast_nonneg t)
      have hcoeff : 0 ≤ covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
          r₁ ^ (covidPosShape a θ₁ θ₂ t - a) :=
        mul_nonneg (covidPosPrefactor_pos ha hb ha').le (Real.rpow_nonneg hr₁.le _)
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right (hdom_le (T - t) (Nat.sub_le T t)) hcoeff
    · have ha' := lt_covidPosShape (a := a) hθ₁ hθ₂ (Nat.cast_pos.mpr (mem_Icc.mp ht₁_mem).1)
      have hcoeff : 0 < covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t₁) *
          r₁ ^ (covidPosShape a θ₁ θ₂ t₁ - a) :=
        mul_pos (covidPosPrefactor_pos ha hb (ha.trans ha')) (Real.rpow_pos_of_pos hr₁ _)
      rw [show T - t₁ = s by omega]
      simpa [mul_assoc] using mul_lt_mul_of_pos_right hlt_s hcoeff
  rw [hbnd₁, ← hbnd₂] at hΛ_lt
  exact ((strictMonoOn_covidLikelihoodRatio ha hb hθ₁ hθ₂ hf₂ hq₂ hs₂).lt_iff_lt hr₂ hr₁).mp hΛ_lt

/-- Figure 10 threshold comparison for scaled schedules $f_i = c_i g$ ($0 < c_1 < c_2$):
$r_2^*(T) < r_1^*(T)$. -/
theorem strictMono_scalar_multiple_optimalThreshold {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {g : ℕ → ℝ} {T : ℕ} (hg : ∀ t ≤ T, 0 ≤ g t) (hs : ∃ s < T, 0 < g s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc12 : c₁ < c₂) (hc₂q : c₂ * cumulativePrevalence g T < 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbnd₁ : covidLikelihoodRatio a b θ₁ θ₂ (fun t ↦ c₁ * g t) T r₁ = 1)
    (hbnd₂ : covidLikelihoodRatio a b θ₁ θ₂ (fun t ↦ c₂ * g t) T r₂ = 1) :
    r₂ < r₁ := by
  obtain ⟨s, hsT, hgs⟩ := hs
  have hqg : 0 < cumulativePrevalence g T := by
    rw [cumulativePrevalence_def]
    exact sum_pos' (fun t ht ↦ hg t (Nat.lt_succ_iff.mp (mem_range.mp ht)))
      ⟨s, mem_range.mpr (by omega), hgs⟩
  have hq₁_eq : cumulativePrevalence (fun t ↦ c₁ * g t) T = c₁ * cumulativePrevalence g T := by
    simp [cumulativePrevalence_def, mul_sum]
  have hq₂_eq : cumulativePrevalence (fun t ↦ c₂ * g t) T = c₂ * cumulativePrevalence g T := by
    simp [cumulativePrevalence_def, mul_sum]
  have hq₁_lt : cumulativePrevalence (fun t ↦ c₁ * g t) T < 1 := by
    rw [hq₁_eq]; exact (mul_lt_mul_of_pos_right hc12 hqg).trans hc₂q
  have hq₂_lt : cumulativePrevalence (fun t ↦ c₂ * g t) T < 1 := by rw [hq₂_eq]; exact hc₂q
  have h1 :
      c₁ * (1 - c₂ * cumulativePrevalence g T) < c₂ * (1 - c₁ * cumulativePrevalence g T) := by
    nlinarith
  refine strictMono_scale_optimalThreshold ha hb hθ₁ hθ₂
    (fun t ht ↦ mul_nonneg hc₁.le (hg t ht))
    (fun t ht ↦ mul_nonneg (hc₁.trans hc12).le (hg t ht))
    hq₁_lt hq₂_lt ⟨s, hsT, mul_pos (hc₁.trans hc12) hgs⟩
    (fun t ht ↦ ?_) ⟨s, hsT, ?_⟩ hr₁ hr₂ hbnd₁ hbnd₂
  · rw [hq₁_eq, hq₂_eq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h1.le (hg t ht)]
  · rw [hq₁_eq, hq₂_eq, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_lt_mul_of_pos_right h1 hgs]

end LikelihoodRatioAndThreshold

end Papers.arxiv_2208_02127
