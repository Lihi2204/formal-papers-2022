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

public import Papers.arxiv_2208_02127.CovidLikelihoodRatio
public import Papers.arxiv_2208_02127.PrevalenceUnbiasedness

/-!
# SARS-CoV-2 Gamma Kinetics: Synthetic Schedules, Impulse Comparisons, and Model Witnesses

Formalizes the synthetic epidemic schedules (Equations (36)--(38)), closed-form impulse threshold
(Figures 7--8), Figure 9 threshold comparisons, and end-to-end optimal classification and Monte
Carlo unbiasedness witnesses (Subsections 3.1--3.2) of Prajakta Bedekar, Anthony J. Kearsley, and
Paul N. Patrone (`arXiv:2208.02127v1`), verified under standard Lean axioms.

## Main declarations

- Schedules & impulse threshold (Eqs. (36)--(38), Figs. 7--9): `constIncidence`, `waveIncidence`,
  `impulseIncidence`, `impulseThreshold`, `covidLikelihoodRatio_impulseThreshold_eq_one`,
  `impulse_optimalPosDomain_iff`, `impulse_optimalNegDomain_iff`, `impulse_decisionBoundary_iff`,
  `classified_differently_of_gt_impulseThreshold`, `exists_classified_differently_days`,
  `impulseThreshold_gt_of_same_initial`, `impulseThreshold_gt_const`, `impulseThreshold_gt_wave`.
- Full model witnesses (Subsections 3.1--3.2): `covidGammaModel_valid_and_optimal`,
  `exists_covidGamma_optimalClassification_model`,
  `exists_region_respRegionMass_ne_negRegionMass`, `covidGammaModel_prevalence_unbiased`,
  `covidGammaModel_prevalence_unbiased_const`, `covidGammaModel_prevalence_unbiased_wave`.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset Filter MeasureTheory ProbabilityTheory Real

section SchedulesAndImpulseThreshold

/-- Closed-form optimal classification threshold $r^*(T)$ under impulse incidence
$f(0) = q_0 \in (0, 1)$, $f(t > 0) = 0$. -/
@[expose] noncomputable def impulseThreshold (a b θ₁ θ₂ q₀ : ℝ) (T : ℕ) : ℝ :=
  b * (((1 - q₀) / q₀) * (Real.Gamma (covidPosShape a θ₁ θ₂ T) / Real.Gamma a)) ^
    (1 / (covidPosShape a θ₁ θ₂ T - a))

/-- Definitional unfolding of `Papers.arxiv_2208_02127.impulseThreshold`. -/
lemma impulseThreshold_def (a b θ₁ θ₂ q₀ : ℝ) (T : ℕ) :
    impulseThreshold a b θ₁ θ₂ q₀ T =
      b * (((1 - q₀) / q₀) * (Real.Gamma (covidPosShape a θ₁ θ₂ T) / Real.Gamma a)) ^
        (1 / (covidPosShape a θ₁ θ₂ T - a)) := rfl

/-- Positivity of `Papers.arxiv_2208_02127.impulseThreshold` for $q_0 \in (0, 1)$. -/
lemma impulseThreshold_pos {a b θ₁ θ₂ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 ≤ θ₁)
    (hθ₂ : 0 ≤ θ₂) (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) (T : ℕ) :
    0 < impulseThreshold a b θ₁ θ₂ q₀ T := by
  rw [impulseThreshold_def]
  have haT := covidPosShape_pos ha hθ₁ hθ₂ (Nat.cast_nonneg T)
  exact mul_pos hb (Real.rpow_pos_of_pos (mul_pos (div_pos (sub_pos.mpr hq₀_lt) hq₀_pos)
    (div_pos (Real.Gamma_pos_of_pos haT) (Real.Gamma_pos_of_pos ha))) _)

/-- Constant per-period new-infection incidence schedule $f(i) = \mathrm{scale}$. -/
@[expose] def constIncidence (scale : ℝ) (_ : ℕ) : ℝ := scale

/-- Definitional unfolding of `Papers.arxiv_2208_02127.constIncidence`. -/
lemma constIncidence_def (scale : ℝ) (i : ℕ) : constIncidence scale i = scale := rfl

/-- Cumulative prevalence under constant incidence $f(i) = c$: $q(T) = (T + 1) c$. -/
@[simp] lemma cumulativePrevalence_constIncidence (scale : ℝ) (T : ℕ) :
    cumulativePrevalence (constIncidence scale) T = ((T : ℝ) + 1) * scale := by
  simp [cumulativePrevalence_def, constIncidence_def]

/-- Sinusoidal wave incidence schedule: $f(0) = \mathrm{scale}$ and
$f(i) = \mathrm{scale} \cdot \sin\bigl(\frac{(i - 1)\pi}{10}\bigr)$ for $i \ge 1$. -/
@[expose] noncomputable def waveIncidence (scale : ℝ) : ℕ → ℝ
  | 0 => scale
  | i + 1 => scale * Real.sin ((i : ℝ) * Real.pi / 10)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.waveIncidence` at index $0$. -/
@[simp] lemma waveIncidence_zero (scale : ℝ) : waveIncidence scale 0 = scale := rfl

/-- Definitional unfolding of `Papers.arxiv_2208_02127.waveIncidence` at index $i + 1$. -/
@[simp] lemma waveIncidence_succ (scale : ℝ) (i : ℕ) :
    waveIncidence scale (i + 1) = scale * Real.sin ((i : ℝ) * Real.pi / 10) := rfl

/-- Nonnegativity of `Papers.arxiv_2208_02127.waveIncidence` over $i \le 10$. -/
lemma waveIncidence_nonneg {scale : ℝ} (hscale : 0 ≤ scale) {i : ℕ} (hi : i ≤ 10) :
    0 ≤ waveIncidence scale i := by
  cases i with
  | zero => exact hscale
  | succ k =>
    rw [waveIncidence_succ]
    refine mul_nonneg hscale (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    have hk : (k : ℝ) ≤ 10 := by exact_mod_cast (Nat.le_of_succ_le_succ hi).trans (by decide)
    nlinarith [Real.pi_pos]

/-- Upper bound on cumulative prevalence for `waveIncidence` over $T \le 10$. -/
lemma cumulativePrevalence_waveIncidence_le {scale : ℝ} (hscale : 0 ≤ scale) {T : ℕ}
    (_hT : T ≤ 10) :
    cumulativePrevalence (waveIncidence scale) T ≤ ((T : ℝ) + 1) * scale := by
  rw [cumulativePrevalence_def]
  have hle : ∑ t ∈ range (T + 1), waveIncidence scale t ≤ ∑ _t ∈ range (T + 1), scale := by
    refine sum_le_sum fun t _ ↦ ?_
    cases t with
    | zero => simp
    | succ k => rw [waveIncidence_succ]; exact mul_le_of_le_one_right hscale (Real.sin_le_one _)
  refine hle.trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact le_rfl

/-- Single-day impulse incidence schedule: $f(0) = \mathrm{scale}$ and $f(t) = 0$ for $t > 0$. -/
@[expose] def impulseIncidence (scale : ℝ) : ℕ → ℝ
  | 0 => scale
  | _ + 1 => 0

/-- Definitional unfolding of `Papers.arxiv_2208_02127.impulseIncidence` at index $0$. -/
@[simp] lemma impulseIncidence_zero (scale : ℝ) : impulseIncidence scale 0 = scale := rfl

/-- Definitional unfolding of `Papers.arxiv_2208_02127.impulseIncidence` at index $t + 1$. -/
@[simp]
lemma impulseIncidence_succ (scale : ℝ) (t : ℕ) : impulseIncidence scale (t + 1) = 0 := rfl

/-- Nonnegativity of `Papers.arxiv_2208_02127.impulseIncidence` when $\mathrm{scale} \ge 0$. -/
lemma impulseIncidence_nonneg {scale : ℝ} (hscale : 0 ≤ scale) (t : ℕ) :
    0 ≤ impulseIncidence scale t := by
  cases t with | zero => exact hscale | succ _ => exact le_rfl

/-- Constant cumulative prevalence $q(T) = q_0$ for `impulseIncidence`. -/
@[simp] lemma cumulativePrevalence_impulseIncidence (scale : ℝ) (T : ℕ) :
    cumulativePrevalence (impulseIncidence scale) T = scale := by
  rw [cumulativePrevalence_def, sum_range_succ']; simp

private lemma posCondDensity_impulseIncidence {E : Type*} (R : E → ℕ → ℝ) {q₀ : ℝ}
    (hq₀ : q₀ ≠ 0) (r : E) (T : ℕ) : posCondDensity R (impulseIncidence q₀) r T = R r T := by
  rw [posCondDensity_def, cumulativePrevalence_impulseIncidence, sum_range_succ,
    Nat.sub_self, impulseIncidence_zero, div_self hq₀, mul_one]
  rw [sum_eq_zero fun t ht ↦ by
    obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by have := mem_range.mp ht; omega⟩
    rw [hk, impulseIncidence_succ, zero_div, mul_zero], zero_add]

/-- At $r^*(T)$, the impulse likelihood ratio equals $1$ for every $T \ge 1$ and $0 < q_0 < 1$. -/
theorem covidLikelihoodRatio_impulseThreshold_eq_one {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) {T : ℕ} (hT : 1 ≤ T) :
    covidLikelihoodRatio a b θ₁ θ₂ (impulseIncidence q₀) T
        (impulseThreshold a b θ₁ θ₂ q₀ T) = 1 := by
  let rStar := impulseThreshold a b θ₁ θ₂ q₀ T
  have hrStar_pos : 0 < rStar := impulseThreshold_pos ha hb hθ₁.le hθ₂ hq₀_pos hq₀_lt T
  rw [covidLikelihoodRatio_def, cumulativePrevalence_impulseIncidence,
    posCondDensity_impulseIncidence _ hq₀_pos.ne', covidPosResponse_def,
    covidNegDensity_div_eq ha hb hrStar_pos, covidPosPrefactor_def]
  set δ := covidPosShape a θ₁ θ₂ T - a
  have ha' : a < covidPosShape a θ₁ θ₂ T := lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr hT)
  have hδ : 0 < δ := sub_pos.mpr ha'
  have hbase : 0 ≤ ((1 - q₀) / q₀) * (Real.Gamma (covidPosShape a θ₁ θ₂ T) / Real.Gamma a) :=
    mul_nonneg (div_nonneg (sub_pos.mpr hq₀_lt).le hq₀_pos.le)
      (div_nonneg (Real.Gamma_pos_of_pos (ha.trans ha')).le (Real.Gamma_pos_of_pos ha).le)
  have hrStar_pow : rStar ^ δ =
      b ^ δ * (((1 - q₀) / q₀) * (Real.Gamma (covidPosShape a θ₁ θ₂ T) / Real.Gamma a)) := by
    dsimp only [rStar]
    rw [impulseThreshold_def, Real.mul_rpow hb.le (Real.rpow_nonneg hbase _),
      ← Real.rpow_mul hbase, one_div_mul_cancel hδ.ne', Real.rpow_one]
  rw [hrStar_pow]
  field_simp [hq₀_pos.ne', (sub_pos.mpr hq₀_lt).ne', (Real.Gamma_pos_of_pos ha).ne',
    (Real.Gamma_pos_of_pos (ha.trans ha')).ne', (Real.rpow_pos_of_pos hb δ).ne']

private lemma impulse_threshold_setup {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) {T : ℕ} (hT : 1 ≤ T) :
    cumulativePrevalence (impulseIncidence q₀) T < 1 ∧
      StrictMonoOn (covidLikelihoodRatio a b θ₁ θ₂ (impulseIncidence q₀) T) (Set.Ioi 0) ∧
      impulseThreshold a b θ₁ θ₂ q₀ T ∈ Set.Ioi (0 : ℝ) ∧
      covidLikelihoodRatio a b θ₁ θ₂ (impulseIncidence q₀) T
        (impulseThreshold a b θ₁ θ₂ q₀ T) = 1 := by
  have hq : cumulativePrevalence (impulseIncidence q₀) T < 1 := by simpa using hq₀_lt
  refine ⟨hq, strictMonoOn_covidLikelihoodRatio ha hb hθ₁ hθ₂
    (fun t _ ↦ impulseIncidence_nonneg hq₀_pos.le t) hq ⟨0, hT, hq₀_pos⟩,
    impulseThreshold_pos ha hb hθ₁.le hθ₂ hq₀_pos hq₀_lt T,
    covidLikelihoodRatio_impulseThreshold_eq_one ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt hT⟩

/-- Closed-form optimal positive domain on day $T \ge 1$ for an impulse epidemic:
$r \in D_P^*(T) \iff r > r_{\mathrm{impulse}}^*(T)$ on $r > 0$. -/
theorem impulse_optimalPosDomain_iff {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) {T : ℕ} (hT : 1 ≤ T) {r : ℝ} (hr : 0 < r) :
    r ∈ optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
          (impulseIncidence q₀) x T)
        (cumulativePrevalence (impulseIncidence q₀) T) ↔
      impulseThreshold a b θ₁ θ₂ q₀ T < r := by
  obtain ⟨hq, hmono, hrStar_pos, hΛ_eq⟩ := impulse_threshold_setup ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt hT
  rw [mem_optimalPosDomain_covid_iff_one_lt_likelihoodRatio ha hb hq hr, ← hΛ_eq]
  exact hmono.lt_iff_lt hrStar_pos hr

/-- Closed-form optimal negative domain on day $T \ge 1$ for an impulse epidemic:
$r \in D_N^*(T) \iff r < r_{\mathrm{impulse}}^*(T)$ on $r > 0$. -/
theorem impulse_optimalNegDomain_iff {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) {T : ℕ} (hT : 1 ≤ T) {r : ℝ} (hr : 0 < r) :
    r ∈ optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
          (impulseIncidence q₀) x T)
        (cumulativePrevalence (impulseIncidence q₀) T) ↔
      r < impulseThreshold a b θ₁ θ₂ q₀ T := by
  obtain ⟨hq, hmono, hrStar_pos, hΛ_eq⟩ := impulse_threshold_setup ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt hT
  rw [mem_optimalNegDomain_covid_iff_likelihoodRatio_lt_one ha hb hq hr, ← hΛ_eq]
  exact hmono.lt_iff_lt hr hrStar_pos

/-- Closed-form equal-likelihood boundary on day $T \ge 1$ for an impulse epidemic:
$r \in B(T) \iff r = r_{\mathrm{impulse}}^*(T)$. -/
theorem impulse_decisionBoundary_iff {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) {T : ℕ} (hT : 1 ≤ T) {r : ℝ} :
    r ∈ decisionBoundary (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
          (impulseIncidence q₀) x T)
        (cumulativePrevalence (impulseIncidence q₀) T) ↔
      r = impulseThreshold a b θ₁ θ₂ q₀ T := by
  obtain ⟨hq, hmono, hrStar_pos, hΛ_eq⟩ := impulse_threshold_setup ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt hT
  refine ⟨fun hrB ↦ hmono.injOn hrB.1 hrStar_pos ?_, fun hr ↦ ?_⟩
  · exact ((mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one ha hb hq hrB.1).mp hrB).trans
      hΛ_eq.symm
  · exact hr ▸ (mem_decisionBoundary_covid_iff_likelihoodRatio_eq_one ha hb hq hrStar_pos).mpr
      hΛ_eq

/-- Key time-dependence phenomenon (Subsection 3.2): under an impulse epidemic $f(0) = q_0$ with
$0 < q_0 < 1 / 2$, every $r > r_{\mathrm{impulse}}^*(1)$ is classified negatively on day $0$ and
positively on day $1$. -/
theorem classified_differently_of_gt_impulseThreshold {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1 / 2)
    {r : ℝ} (hr : impulseThreshold a b θ₁ θ₂ q₀ 1 < r) :
    r ∈ optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
          (impulseIncidence q₀) x 0)
        (cumulativePrevalence (impulseIncidence q₀) 0) ∧
      r ∈ optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
        (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
          (impulseIncidence q₀) x 1)
        (cumulativePrevalence (impulseIncidence q₀) 1) := by
  have hq₀_lt1 : q₀ < 1 := by linarith
  have hr_pos : 0 < r := (impulseThreshold_pos ha hb hθ₁.le hθ₂ hq₀_pos hq₀_lt1 1).trans hr
  refine ⟨?_, (impulse_optimalPosDomain_iff ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt1 le_rfl hr_pos).mpr hr⟩
  rw [optimalNegDomain_covid_zero_eq ha hb hq₀_pos.le hq₀_lt]
  exact hr_pos

/-- Existential time-dependence witness (Subsection 3.2): there exists $r > 0$ classified
negatively on day $0$ and positively on day $1$ under an impulse epidemic with $0 < q_0 < 1 / 2$.
-/
theorem exists_classified_differently_days {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1 / 2) :
    ∃ r ∈ Set.Ioi (0 : ℝ),
      r ∈ optimalNegDomain (Set.Ioi 0) (covidNegDensity a b)
          (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
            (impulseIncidence q₀) x 0)
          (cumulativePrevalence (impulseIncidence q₀) 0) ∧
        r ∈ optimalPosDomain (Set.Ioi 0) (covidNegDensity a b)
          (fun x ↦ posCondDensity (fun y (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ y t)
            (impulseIncidence q₀) x 1)
          (cumulativePrevalence (impulseIncidence q₀) 1) := by
  set r₀ := impulseThreshold a b θ₁ θ₂ q₀ 1
  have hr_pos : 0 < r₀ + 1 :=
    add_pos (impulseThreshold_pos ha hb hθ₁.le hθ₂ hq₀_pos (by linarith) 1) zero_lt_one
  exact ⟨r₀ + 1, hr_pos,
    classified_differently_of_gt_impulseThreshold ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt (lt_add_one r₀)⟩

/-- Figure 9 comparison principle: if $f \ge 0$ satisfies $f(0) = q_0 > 0$, $q_f(T) < 1$, and
$f(t_0) > 0$ for some $1 \le t_0 \le T$, then $r^*(T) < r_{\mathrm{impulse}}^*(T)$. -/
theorem impulseThreshold_gt_of_same_initial {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) {f : ℕ → ℝ} {T : ℕ} (hf0 : f 0 = q₀)
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T < 1)
    (ht_pos : ∃ t, 1 ≤ t ∧ t ≤ T ∧ 0 < f t)
    {rStar : ℝ} (hrStar : 0 < rStar) (hbnd : covidLikelihoodRatio a b θ₁ θ₂ f T rStar = 1) :
    rStar < impulseThreshold a b θ₁ θ₂ q₀ T := by
  obtain ⟨t₀, ht₀_ge, ht₀_le, hft₀⟩ := ht_pos
  have hT : 1 ≤ T := ht₀_ge.trans ht₀_le
  have hq_gt : q₀ < cumulativePrevalence f T := by
    have hsub : ({0, t₀} : Finset ℕ) ⊆ range (T + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_range.mpr (Nat.succ_pos T)
      · exact mem_range.mpr (Nat.lt_succ_of_le ht₀_le)
    have hsum := sum_le_sum_of_subset_of_nonneg hsub fun t ht _ ↦
      hf t (Nat.lt_succ_iff.mp (mem_range.mp ht))
    rw [sum_pair (by omega : (0 : ℕ) ≠ t₀), hf0, ← cumulativePrevalence_def] at hsum; linarith
  have hq₀_lt : q₀ < 1 := hq_gt.trans hq
  have h1q : 0 < 1 - cumulativePrevalence f T := sub_pos.mpr hq
  have hfg : ∀ t ≤ T, 0 ≤ impulseIncidence q₀ t := fun t _ ↦ impulseIncidence_nonneg hq₀_pos.le t
  have hqg : cumulativePrevalence (impulseIncidence q₀) T < 1 := by simpa using hq₀_lt
  have hΛ_lt : covidLikelihoodRatio a b θ₁ θ₂ (impulseIncidence q₀) T rStar <
      covidLikelihoodRatio a b θ₁ θ₂ f T rStar := by
    rw [covidLikelihoodRatio_eq_sum ha hb hfg hqg hrStar,
      covidLikelihoodRatio_eq_sum ha hb hf hq hrStar]
    have hT_zero : impulseIncidence q₀ T / (1 - cumulativePrevalence (impulseIncidence q₀) T) ≤
        f T / (1 - cumulativePrevalence f T) := by
      obtain ⟨k, hk⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      have hk' : impulseIncidence q₀ T = 0 := by rw [hk, impulseIncidence_succ]
      rw [hk', zero_div]
      exact div_nonneg (hf _ le_rfl) h1q.le
    refine add_lt_add_of_le_of_lt hT_zero
      (sum_lt_sum (fun t ht ↦ ?_) ⟨T, mem_Icc.mpr ⟨hT, le_rfl⟩, ?_⟩)
    · have hcoeff : 0 ≤ covidPosPrefactor a b (covidPosShape a θ₁ θ₂ t) *
          rStar ^ (covidPosShape a θ₁ θ₂ t - a) :=
        mul_nonneg (covidPosPrefactor_pos ha hb
          (covidPosShape_pos ha hθ₁.le hθ₂ (Nat.cast_nonneg t))).le (Real.rpow_nonneg hrStar.le _)
      have hwt :
          impulseIncidence q₀ (T - t) / (1 - cumulativePrevalence (impulseIncidence q₀) T) ≤
            f (T - t) / (1 - cumulativePrevalence f T) := by
        rcases eq_or_ne t T with rfl | htT
        · rw [Nat.sub_self, impulseIncidence_zero, hf0, cumulativePrevalence_impulseIncidence]
          exact div_le_div_of_nonneg_left hq₀_pos.le h1q (by linarith)
        · obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by have := (mem_Icc.mp ht).2; omega⟩
          rw [hk, impulseIncidence_succ, zero_div]
          exact div_nonneg (hf (k + 1) (hk ▸ Nat.sub_le T t)) h1q.le
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hwt hcoeff
    · rw [Nat.sub_self, impulseIncidence_zero, hf0, cumulativePrevalence_impulseIncidence]
      have hcoeff := mul_pos
        (covidPosPrefactor_pos ha hb (ha.trans (lt_covidPosShape hθ₁ hθ₂ (Nat.cast_pos.mpr hT))))
        (Real.rpow_pos_of_pos hrStar (covidPosShape a θ₁ θ₂ T - a))
      simpa [mul_assoc] using mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left hq₀_pos h1q (by linarith)) hcoeff
  rw [hbnd, ← covidLikelihoodRatio_impulseThreshold_eq_one ha hb hθ₁ hθ₂ hq₀_pos hq₀_lt hT]
    at hΛ_lt
  exact ((strictMonoOn_covidLikelihoodRatio ha hb hθ₁ hθ₂ hfg hqg ⟨0, hT, hq₀_pos⟩).lt_iff_lt
    hrStar (impulseThreshold_pos ha hb hθ₁.le hθ₂ hq₀_pos hq₀_lt T)).mp hΛ_lt

/-- Figure 9 specialization (constant vs. impulse):
$r_{\mathrm{const}}^*(T) < r_{\mathrm{impulse}}^*(T)$ when $T \ge 1$ and $(T + 1) q_0 < 1$. -/
theorem impulseThreshold_gt_const {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) {T : ℕ} (hT : 1 ≤ T) (hq : ((T : ℝ) + 1) * q₀ < 1)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hbnd : covidLikelihoodRatio a b θ₁ θ₂ (constIncidence q₀) T rStar = 1) :
    rStar < impulseThreshold a b θ₁ θ₂ q₀ T := by
  have h0 : constIncidence q₀ 0 = q₀ := constIncidence_def q₀ 0
  have hq' : cumulativePrevalence (constIncidence q₀) T < 1 := by
    rw [cumulativePrevalence_constIncidence]; exact hq
  exact impulseThreshold_gt_of_same_initial ha hb hθ₁ hθ₂ hq₀_pos h0
    (fun _ _ ↦ hq₀_pos.le) hq' ⟨1, le_rfl, hT, hq₀_pos⟩ hrStar hbnd

/-- Figure 9 specialization (wave vs. impulse):
$r_{\mathrm{wave}}^*(T) < r_{\mathrm{impulse}}^*(T)$ for $2 \le T \le 10$ and
$(T + 1) q_0 < 1$. -/
theorem impulseThreshold_gt_wave {a b θ₁ θ₂ q₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hq₀_pos : 0 < q₀) {T : ℕ} (hT : 2 ≤ T) (hT_le : T ≤ 10) (hq : ((T : ℝ) + 1) * q₀ < 1)
    {rStar : ℝ} (hrStar : 0 < rStar)
    (hbnd : covidLikelihoodRatio a b θ₁ θ₂ (waveIncidence q₀) T rStar = 1) :
    rStar < impulseThreshold a b θ₁ θ₂ q₀ T := by
  have hsin : 0 < Real.sin ((1 : ℝ) * Real.pi / 10) := by
    rw [one_mul]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact impulseThreshold_gt_of_same_initial ha hb hθ₁ hθ₂ hq₀_pos (waveIncidence_zero q₀)
    (fun t ht ↦ waveIncidence_nonneg hq₀_pos.le (ht.trans hT_le))
    ((cumulativePrevalence_waveIncidence_le hq₀_pos.le hT_le).trans_lt hq)
    ⟨2, by omega, hT, by simpa [waveIncidence_succ] using mul_pos hq₀_pos hsin⟩ hrStar hbnd

end SchedulesAndImpulseThreshold

section FullModelWitness

/-- Complete end-to-end validation theorem for the COVID-19 Gamma kinetic model on
$\Omega = (0, \infty)$ under constant synthetic incidence $f(t) = c \in (0, 1 / (2(T_0 + 1))]$:
verifies probability measure normalization, null boundaries, optimal partitions, and unique
critical thresholds on days $1 \le T \le T_0$. -/
theorem covidGammaModel_valid_and_optimal {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {T₀ : ℕ} {c : ℝ} (hc_pos : 0 < c) (hc_bound : ((T₀ : ℝ) + 1) * c ≤ 1 / 2) :
    let Ω : Set ℝ := Set.Ioi 0
    let N : ℝ → ℝ := covidNegDensity a b
    let R : ℝ → ℕ → ℝ := fun r t ↦ covidPosResponse a b θ₁ θ₂ r t
    let f : ℕ → ℝ := constIncidence c
    IsProbabilityMeasure (negProbMeasure volume Ω N) ∧
      (∀ T ≤ T₀, IsProbabilityMeasure (posProbMeasure volume Ω R f T)) ∧
      (∀ T ≤ T₀, IsProbabilityMeasure (totalProbMeasure volume Ω N R f T)) ∧
      (∀ T, 1 ≤ T → T ≤ T₀ →
        volume (decisionBoundary Ω N (fun r ↦ posCondDensity R f r T)
          (cumulativePrevalence f T)) = 0) ∧
      (∀ T, 1 ≤ T → T ≤ T₀ →
        IsMeasurePartition
          (domainDensityMeasure volume Ω (fun r ↦ posCondDensity R f r T))
          (domainDensityMeasure volume Ω N) Ω
          (optimalPosDomain Ω N (fun r ↦ posCondDensity R f r T) (cumulativePrevalence f T))
          (optimalNegDomain Ω N (fun r ↦ posCondDensity R f r T) (cumulativePrevalence f T))) ∧
      (∀ T, 1 ≤ T → T ≤ T₀ →
        ∃ rStar ∈ Ω, ∀ r ∈ Ω,
          r ∈ optimalPosDomain Ω N (fun x ↦ posCondDensity R f x T)
            (cumulativePrevalence f T) ↔ rStar < r) := by
  dsimp only
  set Ω : Set ℝ := Set.Ioi 0
  let N : ℝ → ℝ := covidNegDensity a b
  let R : ℝ → ℕ → ℝ := fun r t ↦ covidPosResponse a b θ₁ θ₂ r t
  let f : ℕ → ℝ := constIncidence c
  have hN_nonneg := ae_of_all (volume.restrict Ω) (covidNegDensity_nonneg ha hb)
  have hN_int : IntegrableOn N Ω volume := integrableOn_covidNegDensity_Ioi ha hb
  have hN_one : ∫ r in Ω, N r = 1 := setIntegral_covidNegDensity_Ioi_eq_one ha hb
  have hR_nonneg : ∀ t, ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ R r t := fun t ↦
    ae_of_all _ (covidPosResponse_nonneg ha hb hθ₁.le hθ₂ (Nat.cast_nonneg t))
  have hR_int : ∀ t, IntegrableOn (fun r ↦ R r t) Ω volume := fun t ↦ by
    simpa only [R, covidPosResponse_def] using
      integrableOn_covidNegDensity_Ioi (covidPosShape_pos ha hθ₁.le hθ₂ (Nat.cast_nonneg t)) hb
  have hR_one : ∀ t, ∫ r in Ω, R r t = 1 := fun t ↦
    setIntegral_covidPosResponse_Ioi_eq_one ha hb hθ₁.le hθ₂ (Nat.cast_nonneg t)
  have hR0 : ∀ᵐ r ∂(volume.restrict Ω), R r 0 = N r :=
    ae_of_all _ fun r ↦ by simp [R, N]
  have hf_nn : ∀ t, 0 ≤ f t := fun _ ↦ hc_pos.le
  have hq_pos : ∀ T, 0 < cumulativePrevalence f T := fun T ↦ by
    rw [cumulativePrevalence_constIncidence]; positivity
  have hq_half : ∀ T ≤ T₀, cumulativePrevalence f T ≤ 1 / 2 := fun T hT ↦ by
    rw [cumulativePrevalence_constIncidence]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hT 1)
      hc_pos.le).trans hc_bound
  have hq_one : ∀ T ≤ T₀, cumulativePrevalence f T < 1 := fun T hT ↦ by linarith [hq_half T hT]
  have hbnd : ∀ T, 1 ≤ T → T ≤ T₀ → volume (decisionBoundary Ω N
      (fun r ↦ posCondDensity R f r T) (cumulativePrevalence f T)) = 0 := fun T hT1 hT0 ↦
    measure_decisionBoundary_covid_eq_zero ha hb hθ₁ hθ₂ (fun t _ ↦ hf_nn t)
      (hq_one T hT0) ⟨0, hT1, hc_pos⟩
  refine ⟨isProbabilityMeasure_negProbMeasure hN_nonneg hN_int hN_one,
    fun T _ ↦ isProbabilityMeasure_posProbMeasure (fun t _ ↦ hR_nonneg t) (fun t _ ↦ hR_int t)
      (fun t _ ↦ hR_one t) (fun t _ ↦ hf_nn t) (hq_pos T),
    fun T hT ↦ isProbabilityMeasure_totalProbMeasure hN_nonneg hN_int hN_one
      (fun t _ ↦ hR_nonneg t) (fun t _ ↦ hR_int t) (fun t _ ↦ hR_one t) hR0
      (fun t _ ↦ hf_nn t) (hq_one T hT).le, hbnd, fun T hT1 hT0 ↦ ?_, fun T hT1 hT0 ↦ ?_⟩
  · have hP_nn : ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ posCondDensity R f r T := ae_of_all _ fun r ↦
      posCondDensity_nonneg (fun t _ ↦ covidPosResponse_nonneg ha hb hθ₁.le hθ₂
        (Nat.cast_nonneg t) r) (fun t _ ↦ hf_nn t)
    exact isMeasurePartition_optimalDomains measurableSet_Ioi (measurable_covidNegDensity a b)
      (measurable_posCondDensity f fun t _ ↦ by
        simpa only [R, covidPosResponse_def] using
          measurable_covidNegDensity (covidPosShape a θ₁ θ₂ t) b)
      hN_nonneg hN_int hN_one hP_nn (integrableOn_posCondDensity f fun t _ ↦ hR_int t)
      (setIntegral_posCondDensity_eq_one (fun t _ ↦ hR_int t) (fun t _ ↦ hR_one t)
        (hq_pos T).ne') (hbnd T hT1 hT0)
  · have hfT_lt : f T < 1 - cumulativePrevalence f T := by
      have hTpos : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      have hqT := hq_half T hT0
      rw [cumulativePrevalence_constIncidence] at hqT ⊢
      dsimp only [f, constIncidence]
      nlinarith
    obtain ⟨rStar, hrStar, hiff⟩ := existsUnique_optimalThreshold_covid ha hb hθ₁ hθ₂
      (fun t _ ↦ hf_nn t) (hq_one T hT0) ⟨0, hT1, hc_pos⟩ hfT_lt
    exact ⟨rStar, hrStar, fun r hr ↦ (hiff r hr).1⟩

/-- Explicit intended-domain instantiation at the empirical SARS-CoV-2 MLE fit
`(covidShape0, covidScale, covidTheta1, covidTheta2)` over a $10$-period pandemic with
$c = 1 / 100$. -/
theorem exists_covidGamma_optimalClassification_model :
    let Ω : Set ℝ := Set.Ioi 0
    let N : ℝ → ℝ := covidNegDensity covidShape0 covidScale
    let R : ℝ → ℕ → ℝ :=
      fun r t ↦ covidPosResponse covidShape0 covidScale covidTheta1 covidTheta2 r t
    let f : ℕ → ℝ := constIncidence (1 / 100)
    IsProbabilityMeasure (negProbMeasure volume Ω N) ∧
      (∀ T ≤ 10, IsProbabilityMeasure (posProbMeasure volume Ω R f T)) ∧
      (∀ T ≤ 10, IsProbabilityMeasure (totalProbMeasure volume Ω N R f T)) ∧
      (∀ T, 1 ≤ T → T ≤ 10 →
        volume (decisionBoundary Ω N (fun r ↦ posCondDensity R f r T)
          (cumulativePrevalence f T)) = 0) ∧
      (∀ T, 1 ≤ T → T ≤ 10 →
        IsMeasurePartition
          (domainDensityMeasure volume Ω (fun r ↦ posCondDensity R f r T))
          (domainDensityMeasure volume Ω N) Ω
          (optimalPosDomain Ω N (fun r ↦ posCondDensity R f r T) (cumulativePrevalence f T))
          (optimalNegDomain Ω N (fun r ↦ posCondDensity R f r T) (cumulativePrevalence f T))) ∧
      (∀ T, 1 ≤ T → T ≤ 10 →
        ∃ rStar ∈ Ω, ∀ r ∈ Ω,
          r ∈ optimalPosDomain Ω N (fun x ↦ posCondDensity R f x T)
            (cumulativePrevalence f T) ↔ rStar < r) :=
  covidGammaModel_valid_and_optimal
    (a := covidShape0) (b := covidScale) (θ₁ := covidTheta1) (θ₂ := covidTheta2)
    (by rw [covidShape0_def]; norm_num) (by rw [covidScale_def]; norm_num)
    (by rw [covidTheta1_def]; norm_num) (by rw [covidTheta2_def]; norm_num)
    (T₀ := 10) (c := 1 / 100) (by norm_num) (by norm_num)

/-- Non-degeneracy of $R_P(1) - N_P \neq 0$ for the SARS-CoV-2 Gamma model on $(r_0, \infty)$. -/
theorem exists_region_respRegionMass_ne_negRegionMass {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      respRegionMass volume (Set.Ioi r₀) (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t) 1 -
        negRegionMass volume (Set.Ioi r₀) (covidNegDensity a b) ≠ 0 := by
  have ha₁ : a < covidPosShape a θ₁ θ₂ 1 := lt_covidPosShape hθ₁ hθ₂ (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (sub_pos.mpr ha₁)).const_mul_atTop
    (covidPosPrefactor_pos ha hb (ha.trans ha₁))).eventually (eventually_gt_atTop (1 : ℝ)))
  let r₀ : ℝ := max M 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let g : ℝ → ℝ := fun r ↦ covidPosResponse a b θ₁ θ₂ r ((1 : ℕ) : ℝ) - covidNegDensity a b r
  have hg_pos : ∀ r ∈ Set.Ioi r₀, 0 < g r := fun r hr ↦ by
    have hr_pos := hr₀_pos.trans hr; dsimp only [g]
    rw [Nat.cast_one, covidPosResponse_def, sub_pos,
      ← one_lt_div (covidNegDensity_pos ha hb hr_pos),
      covidNegDensity_div_eq ha hb hr_pos]
    exact hM r ((le_max_left M 1).trans (Set.mem_Ioi.mp hr).le)
  have hR1_sub : IntegrableOn (fun r ↦ covidPosResponse a b θ₁ θ₂ r ((1 : ℕ) : ℝ))
      (Set.Ioi r₀) volume := by
    simpa only [covidPosResponse_def, Nat.cast_one] using (integrableOn_covidNegDensity_Ioi
      (ha.trans ha₁) hb).mono_set (Set.Ioi_subset_Ioi hr₀_pos.le)
  have hN_sub : IntegrableOn (covidNegDensity a b) (Set.Ioi r₀) volume :=
    (integrableOn_covidNegDensity_Ioi ha hb).mono_set (Set.Ioi_subset_Ioi hr₀_pos.le)
  have hg_int : IntegrableOn g (Set.Ioi r₀) volume := hR1_sub.sub hN_sub
  have hint_pos : 0 < ∫ r in Set.Ioi r₀, g r := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hg_pos r hr).le)
      hg_int, show Function.support g ∩ Set.Ioi r₀ = Set.Ioi r₀ from
        Set.inter_eq_right.mpr fun r hr ↦ (hg_pos r hr).ne', Real.volume_Ioi]
    simp
  refine ⟨r₀, hr₀_pos, ?_⟩
  rw [respRegionMass_def, negRegionMass_def, ← integral_sub hR1_sub hN_sub]
  exact hint_pos.ne'

/-- Subsection 3.1 synthetic-data unbiasedness bridge for the SARS-CoV-2 Gamma kinetic model. -/
theorem covidGammaModel_prevalence_unbiased {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {DP : Set ℝ} (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Set.Ioi 0)
    {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T + 1, 0 ≤ f t) (hq : cumulativePrevalence f (T + 1) ≤ 1)
    (hRP1 : respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t) 1 -
      negRegionMass volume DP (covidNegDensity a b) ≠ 0)
    {Ωs : Type*} [MeasurableSpace Ωs] {P : Measure Ωs} [IsProbabilityMeasure P]
    {S : ℕ} (hS : S ≠ 0) (X : ℕ → Fin S → Ωs → ℝ)
    (hindep : ∀ k, 1 ≤ k → k ≤ T + 1 → iIndepFun (X k) P)
    (hX_meas : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, Measurable (X k i))
    (hX_law : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, HasLaw (X k i) (totalProbMeasure volume (Set.Ioi 0)
      (covidNegDensity a b) (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t) f k) P) :
    (∀ t ≤ T, estimatorBias (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
      (negRegionMass volume DP (covidNegDensity a b))
      (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) t)
      (f t) P = 0) ∧
      estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
        (negRegionMass volume DP (covidNegDensity a b))
        (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) T)
        (cumulativePrevalence f T) P = 0 :=
  estimatorBias_mcPrevalenceEst_eq_zero hDP hDPΩ (ae_of_all _ (covidNegDensity_nonneg ha hb))
    (integrableOn_covidNegDensity_Ioi ha hb) (setIntegral_covidNegDensity_Ioi_eq_one ha hb)
    (fun t _ ↦ ae_of_all _ (covidPosResponse_nonneg ha hb hθ₁.le hθ₂ (Nat.cast_nonneg t)))
    (fun t _ ↦ by simpa only [covidPosResponse_def] using
      integrableOn_covidNegDensity_Ioi (covidPosShape_pos ha hθ₁.le hθ₂ (Nat.cast_nonneg t)) hb)
    (fun t _ ↦ setIntegral_covidPosResponse_Ioi_eq_one ha hb hθ₁.le hθ₂ (Nat.cast_nonneg t))
    (ae_of_all _ fun r ↦ by simp) hf hq hRP1 hS X hindep hX_meas hX_law

/-- Subsection 3.1 unbiasedness specialization for `constIncidence` (Figures 3--4). -/
theorem covidGammaModel_prevalence_unbiased_const {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {DP : Set ℝ} (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Set.Ioi 0)
    {c : ℝ} (hc : 0 ≤ c) {T : ℕ} (hc_bound : ((T : ℝ) + 2) * c ≤ 1)
    (hRP1 : respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t) 1 -
      negRegionMass volume DP (covidNegDensity a b) ≠ 0)
    {Ωs : Type*} [MeasurableSpace Ωs] {P : Measure Ωs} [IsProbabilityMeasure P]
    {S : ℕ} (hS : S ≠ 0) (X : ℕ → Fin S → Ωs → ℝ)
    (hindep : ∀ k, 1 ≤ k → k ≤ T + 1 → iIndepFun (X k) P)
    (hX_meas : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, Measurable (X k i))
    (hX_law : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, HasLaw (X k i) (totalProbMeasure volume (Set.Ioi 0)
      (covidNegDensity a b) (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)
      (constIncidence c) k) P) :
    (∀ t ≤ T, estimatorBias (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
      (negRegionMass volume DP (covidNegDensity a b))
      (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) t)
      (constIncidence c t) P = 0) ∧
      estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
        (negRegionMass volume DP (covidNegDensity a b))
        (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) T)
        (cumulativePrevalence (constIncidence c) T) P = 0 := by
  have hq : cumulativePrevalence (constIncidence c) (T + 1) ≤ 1 := by
    rw [cumulativePrevalence_constIncidence]
    push_cast
    linarith
  exact covidGammaModel_prevalence_unbiased ha hb hθ₁ hθ₂ hDP hDPΩ (fun _ _ ↦ hc) hq
    hRP1 hS X hindep hX_meas hX_law

/-- Subsection 3.1 unbiasedness specialization for `waveIncidence` (Figures 5--6) over $T \le 9$.
-/
theorem covidGammaModel_prevalence_unbiased_wave {a b θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    {DP : Set ℝ} (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Set.Ioi 0)
    {c : ℝ} (hc : 0 ≤ c) {T : ℕ} (hT : T ≤ 9) (hc_bound : ((T : ℝ) + 2) * c ≤ 1)
    (hRP1 : respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t) 1 -
      negRegionMass volume DP (covidNegDensity a b) ≠ 0)
    {Ωs : Type*} [MeasurableSpace Ωs] {P : Measure Ωs} [IsProbabilityMeasure P]
    {S : ℕ} (hS : S ≠ 0) (X : ℕ → Fin S → Ωs → ℝ)
    (hindep : ∀ k, 1 ≤ k → k ≤ T + 1 → iIndepFun (X k) P)
    (hX_meas : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, Measurable (X k i))
    (hX_law : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, HasLaw (X k i) (totalProbMeasure volume (Set.Ioi 0)
      (covidNegDensity a b) (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)
      (waveIncidence c) k) P) :
    (∀ t ≤ T, estimatorBias (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
      (negRegionMass volume DP (covidNegDensity a b))
      (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) t)
      (waveIncidence c t) P = 0) ∧
      estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
        (negRegionMass volume DP (covidNegDensity a b))
        (respRegionMass volume DP (fun r (t : ℕ) ↦ covidPosResponse a b θ₁ θ₂ r t)) T)
        (cumulativePrevalence (waveIncidence c) T) P = 0 := by
  have hq : cumulativePrevalence (waveIncidence c) (T + 1) ≤ 1 :=
    (cumulativePrevalence_waveIncidence_le hc (by omega)).trans (by push_cast; linarith)
  exact covidGammaModel_prevalence_unbiased ha hb hθ₁ hθ₂ hDP hDPΩ
    (fun _ _ ↦ waveIncidence_nonneg hc (by omega)) hq hRP1 hS X hindep hX_meas hX_law

end FullModelWitness

end Papers.arxiv_2208_02127
