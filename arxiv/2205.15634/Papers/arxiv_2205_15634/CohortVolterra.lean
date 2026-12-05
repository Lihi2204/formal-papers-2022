module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15634.CohortLimit
public import Papers.arxiv_2205_15634.VolterraWellPosedness

/-!
# Single- and Multi-Cohort Nonlinear Volterra Epidemic Models

Single-cohort nonlinear Volterra convergence from $\kappa$-regularized exponential cohorts,
infected and contagious population functionals, and multi-cohort Dirac measure initial conditions
for the age-structured Kermack–McKendrick epidemic model (`arXiv:2205.15634v2`, Section 4.2):

* **Single-cohort Volterra limit and population functionals**: `IsSingleCohortVolterraSolution`,
  global existence and uniqueness, compact-interval uniform convergence of $(N_\kappa, S_\kappa)$
  and population functionals without assuming $\nu > 0$
  (`tendstoUniformlyOn_singleCohort_of_expCohort`,
  `tendstoUniformlyOn_susceptible_singleCohort_of_expCohort`,
  `tendstoUniformlyOn_totalInfected_expCohort`, `tendstoUniformlyOn_totalContagious_expCohort`),
  and `singleCohortTotalInfected` / `singleCohortTotalContagious`.
* **Multi-cohort Dirac measure initial conditions**: `measureInitialInfectiousLoad`,
  `measureInitialInfectiousLoad_withDensity`, `multiCohortMeasure`, `multiCohortLoad`,
  `measureInitialInfectiousLoad_multiCohortMeasure`, `IsMultiCohortVolterraSolution`,
  `exists_isMultiCohortVolterraSolution`, and single-cohort specialization at $n = 1, a(0) = 0$.

## Main declarations

`IsSingleCohortVolterraSolution`, `exists_isSingleCohortVolterraSolution`,
`exists_expCohortVolterraSolution`, `tendstoUniformlyOn_singleCohort_of_expCohort`,
`tendstoUniformlyOn_susceptible_singleCohort_of_expCohort`, `singleCohortTotalInfected`,
`singleCohortTotalContagious`, `hasDerivWithinAt_singleCohortTotalInfected`,
`IsSingleCohortVolterraSolution.eq_mul_singleCohortTotalContagious`,
`tendstoUniformlyOn_totalInfected_expCohort`, `tendstoUniformlyOn_totalContagious_expCohort`,
`measureInitialInfectiousLoad`, `measureInitialInfectiousLoad_withDensity`, `multiCohortMeasure`,
`multiCohortLoad`, `measureInitialInfectiousLoad_multiCohortMeasure`,
`IsMultiCohortVolterraSolution`, `exists_isMultiCohortVolterraSolution`,
`multiCohortLoad_fin_one_zero`, `isMultiCohortVolterraSolution_fin_one_iff`.

## Source correspondence

`DGMM-Juin-02-2022.tex` (`arXiv:2205.15634v2`,
lines 664–727):
* Single-cohort model (`\label{4.3}`, lines 664–686), Theorem 4.2 (lines 688–693), and Remark 4.3
  (lines 694–702): `IsSingleCohortVolterraSolution`, `exists_isSingleCohortVolterraSolution`,
  `tendstoUniformlyOn_singleCohort_of_expCohort`,
  `tendstoUniformlyOn_susceptible_singleCohort_of_expCohort`, `singleCohortTotalInfected`,
  `singleCohortTotalContagious`, `hasDerivWithinAt_singleCohortTotalInfected`,
  `IsSingleCohortVolterraSolution.eq_mul_singleCohortTotalContagious`,
  `tendstoUniformlyOn_totalInfected_expCohort`, `tendstoUniformlyOn_totalContagious_expCohort`.
* Multi-cohort Dirac model (lines 703–721): `measureInitialInfectiousLoad`, `multiCohortMeasure`,
  `multiCohortLoad`, `measureInitialInfectiousLoad_multiCohortMeasure`,
  `IsMultiCohortVolterraSolution`, `exists_isMultiCohortVolterraSolution`.

## Formalization Notes

None (Theorem 4.2 holds on every compact interval $[t_0, T]$ for all $\nu \ge 0$ via
`tendstoUniformlyOn_expCohortLoad_Icc` in `CohortLimit.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Single-Cohort Volterra Limit and Population Functionals -/

section SingleCohort

/-- Solution predicate for the nonlinear single-cohort Kermack–McKendrick Volterra equation on
$[t_0, \infty)$ starting from $I_0$ individuals of infection age $a = 0$:
$N(t) = \tau(t) S(t) (I_0 \Gamma(t - t_0) + \int_0^{t - t_0} \Gamma(a) N(t - a)\,da)$. -/
def IsSingleCohortVolterraSolution (t₀ S₀ ν I₀ : ℝ) (τ β N : ℝ → ℝ) : Prop :=
  IsVolterraEpidemicSolution t₀ S₀ ν τ β (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N

/-- Definitional expansion of `IsSingleCohortVolterraSolution`. -/
theorem isSingleCohortVolterraSolution_def (t₀ S₀ ν I₀ : ℝ) (τ β N : ℝ → ℝ) :
    IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N =
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N := by
  rfl

@[simp, grind =]
theorem isSingleCohortVolterraSolution_iff {t₀ S₀ ν I₀ : ℝ} {τ β N : ℝ → ℝ} :
    IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N ↔
      ContinuousOn N (Set.Ici t₀) ∧
        ∀ t ≥ t₀, N t = τ t * susceptibleFromFlow t₀ S₀ N t *
          (I₀ * reproductionKernel ν β (t - t₀) +
            ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) :=
  isVolterraEpidemicSolution_iff

private lemma continuousOn_singleCohortLoad (t₀ ν I₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    ContinuousOn (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) (Set.Ici t₀) := by
  have hreprod : ContinuousOn (reproductionKernel ν β) (Set.Ici 0) := by
    rw [reproductionKernel_def]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hβ_cont
  exact continuousOn_const.mul
    (hreprod.comp (continuousOn_id.sub continuousOn_const) fun _ ht ↦ sub_nonneg.mpr ht)

/-- Global existence, nonnegativity, susceptible bounds $0 \le S(t) \le S_0$, and uniqueness on
$[t_0, \infty)$ for `IsSingleCohortVolterraSolution`. -/
theorem exists_isSingleCohortVolterraSolution {t₀ S₀ ν I₀ : ℝ} {τ β : ℝ → ℝ}
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν) :
    ∃ N : ℝ → ℝ, IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N ∧ (∀ t ≥ t₀, 0 ≤ N t) ∧
      (∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀) ∧
      (∀ N', IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N' → Set.EqOn N' N (Set.Ici t₀)) :=
  exists_isVolterraEpidemicSolution hτ hβ hS₀ hν (continuousOn_singleCohortLoad t₀ ν I₀ hβ_cont)
    fun _ ht ↦ mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht))

/-- Global existence, nonnegativity, susceptible bounds $0 \le S_\kappa(t) \le S_0$, and uniqueness
on $[t_0, \infty)$ for the $\kappa$-regularized exponential-cohort Volterra equation ($\kappa > 0$).
-/
theorem exists_expCohortVolterraSolution {t₀ S₀ ν I₀ κ : ℝ} {τ β : ℝ → ℝ}
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν) (hκ : 0 < κ) :
    ∃ N_κ : ℝ → ℝ,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ) N_κ ∧
      (∀ t ≥ t₀, 0 ≤ N_κ t) ∧
      (∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N_κ t ∧ susceptibleFromFlow t₀ S₀ N_κ t ≤ S₀) ∧
      (∀ N', IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ) N' →
        Set.EqOn N' N_κ (Set.Ici t₀)) := by
  have heq : expCohortLoad t₀ ν I₀ β κ = initialInfectiousLoad t₀ ν β (expCohortDensity I₀ κ) :=
    funext fun t ↦ expCohortLoad_eq_initialInfectiousLoad t₀ ν I₀ β κ t
  rw [heq]
  exact exists_kermackMcKendrickVolterra_of_integrableOn hτ hβ hS₀ hν
    (integrableOn_expCohortDensity_Ici I₀ hκ) (fun a _ ↦ expCohortDensity_nonneg hI₀ hκ.le a)

/-- Every solution of `IsSingleCohortVolterraSolution` under nonnegative parameters is nonnegative
on $[t_0, \infty)$. -/
theorem IsSingleCohortVolterraSolution.nonneg {t₀ S₀ ν I₀ : ℝ} {τ β N : ℝ → ℝ}
    (hsol : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    {t : ℝ} (ht : t ≥ t₀) : 0 ≤ N t := by
  obtain ⟨N₀, _, hN₀_nn, _, huniq⟩ :=
    exists_isSingleCohortVolterraSolution hτ hβ hβ_cont hS₀ hI₀ hν
  rw [huniq N hsol ht]; exact hN₀_nn t ht

/-- Uniform convergence on compact intervals $[t_0, T]$ of the exponential-cohort incidence flows
$N_\kappa$ to the unique single-cohort Volterra flow $N$ as $\kappa \to \infty$, valid for all
$S_0 \ge 0$, $I_0 \ge 0$, and $\nu \ge 0$ (including $\nu = 0$). -/
theorem tendstoUniformlyOn_singleCohort_of_expCohort {t₀ T S₀ ν I₀ : ℝ} {τ β N : ℝ → ℝ}
    {N_κ : ℝ → ℝ → ℝ}
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0))
    (hN : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    (hN_κ : ∀ᶠ κ in atTop, IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ)
      (N_κ κ))
    (ht₀T : t₀ ≤ T) :
    TendstoUniformlyOn N_κ N atTop (Set.Icc t₀ T) := by
  obtain ⟨C, hC_nn, hstab⟩ :=
    IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le ht₀T hS₀ hν hI₀ hτ hβ
  let Λ₀ : ℝ → ℝ := fun t ↦ I₀ * reproductionKernel ν β (t - t₀)
  have hΛ₀_cont : ContinuousOn Λ₀ (Set.Ici t₀) := continuousOn_singleCohortLoad t₀ ν I₀ hβ_cont
  have hΛ₀_bdd : ∀ t ∈ Set.Icc t₀ T, 0 ≤ Λ₀ t ∧ Λ₀ t ≤ I₀ := fun t ht ↦
    ⟨mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht.1)),
      mul_le_of_le_one_right hI₀ (reproductionKernel_le_one hν hβ (sub_nonneg.mpr ht.1))⟩
  have hN_nn : ∀ t ≥ t₀, 0 ≤ N t := fun _ ht ↦ hN.nonneg hτ hβ hβ_cont hS₀ hI₀ hν ht
  have hload_uni := tendstoUniformlyOn_expCohortLoad_Icc t₀ T ν I₀ hβ hβ_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [hN_κ, Ici_mem_atTop (1 : ℝ),
    Metric.tendstoUniformlyOn_iff.mp hload_uni δ hδ_pos] with κ hsol_κ hκ_ge1 hload_κ t ht
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
  have heq_load : expCohortLoad t₀ ν I₀ β κ =
      initialInfectiousLoad t₀ ν β (expCohortDensity I₀ κ) :=
    funext fun s ↦ expCohortLoad_eq_initialInfectiousLoad t₀ ν I₀ β κ s
  have hΛκ_cont : ContinuousOn (expCohortLoad t₀ ν I₀ β κ) (Set.Ici t₀) := by
    rw [heq_load]
    exact continuousOn_initialInfectiousLoad t₀ ν hβ (integrableOn_expCohortDensity_Ici I₀ hκ)
  have hΛκ_bdd : ∀ s ∈ Set.Icc t₀ T,
      0 ≤ expCohortLoad t₀ ν I₀ β κ s ∧ expCohortLoad t₀ ν I₀ β κ s ≤ I₀ := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · rw [expCohortLoad_eq_initialInfectiousLoad]
      exact initialInfectiousLoad_nonneg hβ (fun a _ ↦ expCohortDensity_nonneg hI₀ hκ.le a) hs.1
    · exact (le_abs_self _).trans
        ((abs_expCohortLoad_le hν hβ hκ hs.1).trans_eq (abs_of_nonneg hI₀))
  have hNκ_nn : ∀ s ≥ t₀, 0 ≤ N_κ κ s := fun s hs ↦ by
    obtain ⟨u, _, hu_nn, _, huniq⟩ := exists_expCohortVolterraSolution hτ hβ hS₀ hI₀ hν hκ
    rw [huniq (N_κ κ) hsol_κ hs]; exact hu_nn s hs
  have hdiff_Λ : ∀ s ∈ Set.Icc t₀ T, |expCohortLoad t₀ ν I₀ β κ s - Λ₀ s| ≤ δ := fun s hs ↦ by
    have hd := hload_κ s hs
    rw [Real.dist_eq, abs_sub_comm] at hd
    have hΛ₀_eq : Λ₀ s = I₀ * Real.exp (-ν * (s - t₀)) * β (s - t₀) := by
      dsimp [Λ₀]; ring
    rw [hΛ₀_eq]; exact hd.le
  have hbd := hstab hδ_pos.le hΛκ_cont hΛ₀_cont hΛκ_bdd hΛ₀_bdd hsol_κ hN hNκ_nn hN_nn hdiff_Λ t ht
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt hbd ?_
  have hC1 : 0 < C + 1 := by positivity
  calc C * (ε / (2 * (C + 1)))
      ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε / 2 := by field_simp [hC1.ne']
    _ < ε := half_lt_self hε

/-- Uniform convergence on compact intervals $[t_0, T]$ of the exponential-cohort susceptible
trajectories $S_\kappa(t)$ to $S(t)$ as $\kappa \to \infty$. -/
theorem tendstoUniformlyOn_susceptible_singleCohort_of_expCohort {t₀ T S₀ ν I₀ : ℝ}
    {τ β N : ℝ → ℝ} {N_κ : ℝ → ℝ → ℝ} (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hN : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    (hN_κ : ∀ᶠ κ in atTop,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ) (N_κ κ))
    (ht₀T : t₀ ≤ T) :
    TendstoUniformlyOn (fun κ t ↦ susceptibleFromFlow t₀ S₀ (N_κ κ) t)
      (susceptibleFromFlow t₀ S₀ N) atTop (Set.Icc t₀ T) := by
  have hflow := tendstoUniformlyOn_singleCohort_of_expCohort hS₀ hI₀ hν hτ hβ hβ_cont hN hN_κ ht₀T
  have hN_Icc : ContinuousOn N (Set.Icc t₀ T) :=
    (isSingleCohortVolterraSolution_iff.mp hN).1.mono Icc_subset_Ici_self
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let L : ℝ := T - t₀ + 1; have hL_pos : 0 < L := by dsimp [L]; linarith
  filter_upwards [hN_κ, Metric.tendstoUniformlyOn_iff.mp hflow (ε / (2 * L)) (by positivity)]
    with κ hsol_κ hκ t ht
  have hNκ_Icc : ContinuousOn (N_κ κ) (Set.Icc t₀ T) :=
    (isVolterraEpidemicSolution_iff.mp hsol_κ).1.mono Icc_subset_Ici_self
  have hint1 : IntervalIntegrable (N_κ κ) volume t₀ t :=
    (hNκ_Icc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable N volume t₀ t :=
    (hN_Icc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [Real.dist_eq, susceptibleFromFlow_apply, susceptibleFromFlow_apply,
    show (S₀ - ∫ σ in t₀..t, N σ) - (S₀ - ∫ σ in t₀..t, N_κ κ σ) =
      ∫ σ in t₀..t, (N_κ κ σ - N σ) by rw [intervalIntegral.integral_sub hint1 hint2]; ring]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t₀) (b := t) (C := ε / (2 * L)) (f := fun σ ↦ N_κ κ σ - N σ) fun σ hσ ↦ by
      rw [uIoc_of_le ht.1] at hσ
      have hd := hκ σ ⟨hσ.1.le, hσ.2.trans ht.2⟩
      rw [Real.dist_eq, abs_sub_comm] at hd; rw [Real.norm_eq_abs]; exact hd.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
  refine lt_of_le_of_lt hnorm ?_
  calc ε / (2 * L) * (t - t₀)
      ≤ ε / (2 * L) * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith [ht.2]) (by positivity)
    _ = ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-- Total number of infected individuals at time $t$ for a single initial cohort of size $I_0$ at
age $a = 0$: $e^{-\nu(t - t_0)} I_0 + \int_0^{t - t_0} e^{-\nu a} N(t - a)\,da$. -/
def singleCohortTotalInfected (t₀ ν I₀ : ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * (t - t₀)) * I₀ + ∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a)

/-- Function-level definitional equation for `singleCohortTotalInfected`. -/
theorem singleCohortTotalInfected_def (t₀ ν I₀ : ℝ) (N : ℝ → ℝ) :
    singleCohortTotalInfected t₀ ν I₀ N = fun t ↦
      Real.exp (-ν * (t - t₀)) * I₀ + ∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a) := by rfl

@[simp, grind =]
theorem singleCohortTotalInfected_apply (t₀ ν I₀ : ℝ) (N : ℝ → ℝ) (t : ℝ) :
    singleCohortTotalInfected t₀ ν I₀ N t =
      Real.exp (-ν * (t - t₀)) * I₀ + ∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a) := by rfl

/-- Total number of contagious (infectious) individuals at time $t$ for a single initial cohort of
size $I_0$ at age $a = 0$:
$\beta(t - t_0) e^{-\nu(t - t_0)} I_0 + \int_0^{t - t_0} \beta(a) e^{-\nu a} N(t - a)\,da$. -/
def singleCohortTotalContagious (t₀ ν I₀ : ℝ) (β N : ℝ → ℝ) (t : ℝ) : ℝ :=
  β (t - t₀) * Real.exp (-ν * (t - t₀)) * I₀ +
    ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a)

/-- Function-level definitional equation for `singleCohortTotalContagious`. -/
theorem singleCohortTotalContagious_def (t₀ ν I₀ : ℝ) (β N : ℝ → ℝ) :
    singleCohortTotalContagious t₀ ν I₀ β N = fun t ↦
      β (t - t₀) * Real.exp (-ν * (t - t₀)) * I₀ +
        ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a) := by rfl

@[simp, grind =]
theorem singleCohortTotalContagious_apply (t₀ ν I₀ : ℝ) (β N : ℝ → ℝ) (t : ℝ) :
    singleCohortTotalContagious t₀ ν I₀ β N t =
      β (t - t₀) * Real.exp (-ν * (t - t₀)) * I₀ +
        ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a) := by rfl

/-- Balance differential equation on $[t_0, \infty)$ for `singleCohortTotalInfected`:
$(d/dt)^+ I(t) = N(t) - \nu I(t)$ for any continuous incidence flow $N$ on $[t_0, \infty)$. -/
theorem hasDerivWithinAt_singleCohortTotalInfected (ν I₀ : ℝ) {t₀ t : ℝ} {N : ℝ → ℝ}
    (hN : ContinuousOn N (Set.Ici t₀)) (ht : t ≥ t₀) :
    HasDerivWithinAt (singleCohortTotalInfected t₀ ν I₀ N)
      (N t - ν * singleCohortTotalInfected t₀ ν I₀ N t) (Set.Ici t₀) t := by
  have heq : ∀ s ≥ t₀,
      totalInfected (characteristicDensity t₀ ν (expCohortDensity I₀ 1) N) s =
        singleCohortTotalInfected t₀ ν I₀ N s := fun s hs ↦ by
    rw [totalInfected_characteristicDensity_eq (integrableOn_expCohortDensity_Ici I₀ zero_lt_one)
      hN hs, setIntegral_expCohortDensity_Ici I₀ zero_lt_one, singleCohortTotalInfected_apply]
  have hd := hasDerivWithinAt_totalInfected_characteristicDensity (ν := ν)
    (integrableOn_expCohortDensity_Ici I₀ zero_lt_one) hN ht
  rw [heq t ht] at hd
  exact hd.congr (fun s hs ↦ (heq s (mem_Ici.mp hs)).symm) (heq t ht).symm

/-- Incidence relation for any single-cohort Volterra solution:
$N(t) = \tau(t) S(t) \mathrm{singleCohortTotalContagious}\,t_0\,\nu\,I_0\,\beta\,N\,t$ for all
$t \ge t_0$. -/
theorem IsSingleCohortVolterraSolution.eq_mul_singleCohortTotalContagious {t₀ S₀ ν I₀ : ℝ}
    {τ β N : ℝ → ℝ} (hsol : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    {t : ℝ} (ht : t ≥ t₀) :
    N t = τ t * susceptibleFromFlow t₀ S₀ N t * singleCohortTotalContagious t₀ ν I₀ β N t := by
  rw [(isSingleCohortVolterraSolution_iff.mp hsol).2 t ht, singleCohortTotalContagious_apply,
    reproductionKernel_apply]
  congr 1
  have hconv : (∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) =
      ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a) :=
    intervalIntegral.integral_congr fun a _ ↦ by rw [reproductionKernel_apply]; ring
  rw [hconv]; ring

private lemma tendstoUniformlyOn_weighted_conv_Icc {t₀ T : ℝ} {K N : ℝ → ℝ} {N_κ : ℝ → ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hK_cont : ContinuousOn K (Set.Ici 0)) (hK_le : ∀ a ≥ 0, |K a| ≤ 1)
    (hN_cont : ContinuousOn N (Set.Ici t₀))
    (hNκ_cont : ∀ᶠ κ in atTop, ContinuousOn (N_κ κ) (Set.Ici t₀))
    (hflow : TendstoUniformlyOn N_κ N atTop (Set.Icc t₀ T)) :
    TendstoUniformlyOn (fun κ t ↦ ∫ a in 0..(t - t₀), K a * N_κ κ (t - a))
      (fun t ↦ ∫ a in 0..(t - t₀), K a * N (t - a)) atTop (Set.Icc t₀ T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L : ℝ := T - t₀ + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  filter_upwards [hNκ_cont, Metric.tendstoUniformlyOn_iff.mp hflow (ε / (2 * L)) (by positivity)]
    with κ hcont_κ hκ t ht
  have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
  have hint1 : IntervalIntegrable (fun a ↦ K a * N_κ κ (t - a)) volume 0 (t - t₀) :=
    ContinuousOn.intervalIntegrable_of_Icc hs ((hK_cont.mono Icc_subset_Ici_self).mul
      (hcont_κ.comp (continuousOn_const.sub continuousOn_id)
        fun _ ha ↦ mem_Ici.mpr (by linarith [ha.2])))
  have hint2 : IntervalIntegrable (fun a ↦ K a * N (t - a)) volume 0 (t - t₀) :=
    ContinuousOn.intervalIntegrable_of_Icc hs ((hK_cont.mono Icc_subset_Ici_self).mul
      (hN_cont.comp (continuousOn_const.sub continuousOn_id)
        fun _ ha ↦ mem_Ici.mpr (by linarith [ha.2])))
  rw [Real.dist_eq, abs_sub_comm, ← intervalIntegral.integral_sub hint1 hint2]
  have hcongr : (∫ a in 0..(t - t₀), (K a * N_κ κ (t - a) - K a * N (t - a))) =
      ∫ a in 0..(t - t₀), K a * (N_κ κ (t - a) - N (t - a)) :=
    intervalIntegral.integral_congr fun a _ ↦ (mul_sub _ _ _).symm
  rw [hcongr]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t - t₀) (C := ε / (2 * L))
    (f := fun a ↦ K a * (N_κ κ (t - a) - N (t - a))) fun a ha ↦ by
      rw [uIoc_of_le hs] at ha
      have hd := hκ (t - a) ⟨by linarith [ha.2], by linarith [ha.1.le, ht.2]⟩
      rw [Real.dist_eq, abs_sub_comm] at hd; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hK_le a ha.1.le)).trans hd.le
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hnorm
  refine lt_of_le_of_lt hnorm ?_
  calc ε / (2 * L) * (t - t₀)
      ≤ ε / (2 * L) * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith [ht.2]) (by positivity)
    _ = ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-- Uniform convergence on compact intervals $[t_0, T]$ of the exponential-cohort total infected
populations `totalInfected (characteristicDensity t₀ ν (expCohortDensity I₀ κ) (N_κ κ))` to
`singleCohortTotalInfected t₀ ν I₀ N` as $\kappa \to \infty$. -/
theorem tendstoUniformlyOn_totalInfected_expCohort {t₀ T S₀ ν I₀ : ℝ} {τ β N : ℝ → ℝ}
    {N_κ : ℝ → ℝ → ℝ} (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hN : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    (hN_κ : ∀ᶠ κ in atTop,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ) (N_κ κ))
    (ht₀T : t₀ ≤ T) :
    TendstoUniformlyOn
      (fun κ t ↦ totalInfected (characteristicDensity t₀ ν (expCohortDensity I₀ κ) (N_κ κ)) t)
      (singleCohortTotalInfected t₀ ν I₀ N) atTop (Set.Icc t₀ T) := by
  have hflow := tendstoUniformlyOn_singleCohort_of_expCohort hS₀ hI₀ hν hτ hβ hβ_cont hN hN_κ ht₀T
  have hconv := tendstoUniformlyOn_weighted_conv_Icc (K := fun a ↦ Real.exp (-ν * a)) ht₀T
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun a ha ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) ha))
    (isSingleCohortVolterraSolution_iff.mp hN).1
    (hN_κ.mono fun _ hs ↦ (isVolterraEpidemicSolution_iff.mp hs).1) hflow
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hN_κ, Ici_mem_atTop (1 : ℝ),
    Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with κ hsol_κ hκ_ge1 hconv_κ t ht
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
  rw [totalInfected_characteristicDensity_eq (integrableOn_expCohortDensity_Ici I₀ hκ)
    (isVolterraEpidemicSolution_iff.mp hsol_κ).1 ht.1, setIntegral_expCohortDensity_Ici I₀ hκ,
    singleCohortTotalInfected_apply]
  have hd := hconv_κ t ht; rw [Real.dist_eq] at hd ⊢; rwa [add_sub_add_left_eq_sub]

/-- Uniform convergence on compact intervals $[t_0, T]$ of the exponential-cohort total contagious
populations `totalContagious β (characteristicDensity t₀ ν (expCohortDensity I₀ κ) (N_κ κ))` to
`singleCohortTotalContagious t₀ ν I₀ β N` as $\kappa \to \infty$. -/
theorem tendstoUniformlyOn_totalContagious_expCohort {t₀ T S₀ ν I₀ : ℝ} {τ β N : ℝ → ℝ}
    {N_κ : ℝ → ℝ → ℝ} (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hN : IsSingleCohortVolterraSolution t₀ S₀ ν I₀ τ β N)
    (hN_κ : ∀ᶠ κ in atTop,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (expCohortLoad t₀ ν I₀ β κ) (N_κ κ))
    (ht₀T : t₀ ≤ T) :
    TendstoUniformlyOn
      (fun κ t ↦ totalContagious β (characteristicDensity t₀ ν (expCohortDensity I₀ κ) (N_κ κ)) t)
      (singleCohortTotalContagious t₀ ν I₀ β N) atTop (Set.Icc t₀ T) := by
  have hflow :=
    tendstoUniformlyOn_singleCohort_of_expCohort hS₀ hI₀ hν hτ hβ hβ_cont hN hN_κ ht₀T
  have hK_cont : ContinuousOn (fun a ↦ β a * Real.exp (-ν * a)) (Set.Ici 0) :=
    hβ_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hK_le : ∀ a ≥ 0, |β a * Real.exp (-ν * a)| ≤ 1 := fun a ha ↦ by
    have heq : β a * Real.exp (-ν * a) = reproductionKernel ν β a := by
      rw [reproductionKernel_apply, mul_comm]
    rw [heq, abs_of_nonneg (reproductionKernel_nonneg ν hβ ha)]
    exact reproductionKernel_le_one hν hβ ha
  have hconv := tendstoUniformlyOn_weighted_conv_Icc ht₀T hK_cont hK_le
    (isSingleCohortVolterraSolution_iff.mp hN).1
    (hN_κ.mono fun _ hs ↦ (isVolterraEpidemicSolution_iff.mp hs).1) hflow
  have hload := tendstoUniformlyOn_expCohortLoad_Icc t₀ T ν I₀ hβ hβ_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hN_κ, Ici_mem_atTop (1 : ℝ),
    Metric.tendstoUniformlyOn_iff.mp hload (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hconv (ε / 2) (half_pos hε)]
    with κ hsol_κ hκ_ge1 hload_κ hconv_κ t ht
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
  have hinc := incidenceFlow_characteristicDensity_eq (τ := fun _ ↦ 1) (S := fun _ ↦ 1) (ν := ν)
    hβ (integrableOn_expCohortDensity_Ici I₀ hκ) (isVolterraEpidemicSolution_iff.mp hsol_κ).1 ht.1
  simp only [incidenceFlow_apply, one_mul, ← expCohortLoad_eq_initialInfectiousLoad] at hinc
  have hconv_eq : (∫ a in 0..(t - t₀), reproductionKernel ν β a * N_κ κ (t - a)) =
      ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N_κ κ (t - a) :=
    intervalIntegral.integral_congr fun a _ ↦ by rw [reproductionKernel_apply]; ring
  rw [hinc, hconv_eq, singleCohortTotalContagious_apply, Real.dist_eq]
  have hd1 := hload_κ t ht; have hd2 := hconv_κ t ht
  rw [Real.dist_eq] at hd1 hd2
  have hsplit : (β (t - t₀) * Real.exp (-ν * (t - t₀)) * I₀ +
      ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a)) -
      (expCohortLoad t₀ ν I₀ β κ t +
      ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N_κ κ (t - a)) =
      (I₀ * Real.exp (-ν * (t - t₀)) * β (t - t₀) - expCohortLoad t₀ ν I₀ β κ t) +
      ((∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N (t - a)) -
        ∫ a in 0..(t - t₀), β a * Real.exp (-ν * a) * N_κ κ (t - a)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

end SingleCohort

/-! ### 2. Multi-Cohort Dirac Measure Initial Conditions -/

section MultiCohort

/-- Measure-valued initial infectious load
$\Lambda_{\mu_0}(t) = e^{-\nu(t - t_0)} \int_{[0, \infty)} \beta(a + (t - t_0))\,d\mu_0(a)$
generated by a Borel measure $\mu_0$ of initial infection ages on $[0, \infty)$. -/
def measureInitialInfectiousLoad (t₀ ν : ℝ) (β : ℝ → ℝ) (μ₀ : Measure ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, β (a + (t - t₀)) ∂μ₀

/-- Function-level definitional equation for `measureInitialInfectiousLoad`. -/
theorem measureInitialInfectiousLoad_def (t₀ ν : ℝ) (β : ℝ → ℝ) (μ₀ : Measure ℝ) :
    measureInitialInfectiousLoad t₀ ν β μ₀ =
      fun t ↦ Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, β (a + (t - t₀)) ∂μ₀ := by rfl

@[simp, grind =]
theorem measureInitialInfectiousLoad_apply (t₀ ν : ℝ) (β : ℝ → ℝ) (μ₀ : Measure ℝ) (t : ℝ) :
    measureInitialInfectiousLoad t₀ ν β μ₀ t =
      Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, β (a + (t - t₀)) ∂μ₀ := by rfl

/-- Compatibility of `measureInitialInfectiousLoad` with `initialInfectiousLoad` for any
absolutely continuous nonnegative density $i_0$ on $[0, \infty)$. -/
theorem measureInitialInfectiousLoad_withDensity (t₀ ν : ℝ) (β : ℝ → ℝ) {i₀ : ℝ → ℝ}
    (hi₀_meas : AEMeasurable i₀ (volume.restrict (Set.Ici 0))) (hi₀_nn : ∀ a ≥ 0, 0 ≤ i₀ a)
    (t : ℝ) :
    measureInitialInfectiousLoad t₀ ν β (volume.withDensity (fun a ↦ ENNReal.ofReal (i₀ a))) t =
      initialInfectiousLoad t₀ ν β i₀ t := by
  rw [measureInitialInfectiousLoad_apply, initialInfectiousLoad_eq_integral_Ici_zero]
  congr 1
  have hmeas_enn : AEMeasurable (fun a ↦ ENNReal.ofReal (i₀ a)) (volume.restrict (Set.Ici 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hi₀_meas
  have hlt_top : ∀ᵐ a ∂volume.restrict (Set.Ici 0), ENNReal.ofReal (i₀ a) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas_enn hlt_top _ measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ici fun a ha ↦ ?_
  rw [ENNReal.toReal_ofReal (hi₀_nn a (mem_Ici.mp ha)), smul_eq_mul, mul_comm]

/-- Finite multi-cohort initial age measure
$\mu_0 = \sum_{j = 0}^{n - 1} I_0(j)\,\delta_{a(j)}$ representing $n$ discrete cohorts of infected
individuals at ages $a(j)$ with cohort sizes $I_0(j)$. -/
def multiCohortMeasure {n : ℕ} (I₀ a : Fin n → ℝ) : Measure ℝ :=
  ∑ j : Fin n, ENNReal.ofReal (I₀ j) • Measure.dirac (a j)

/-- Function-level definitional equation for `multiCohortMeasure`. -/
theorem multiCohortMeasure_def {n : ℕ} :
    multiCohortMeasure (n := n) =
      fun I₀ a ↦ ∑ j : Fin n, ENNReal.ofReal (I₀ j) • Measure.dirac (a j) := by rfl

@[simp, grind =]
theorem multiCohortMeasure_apply {n : ℕ} (I₀ a : Fin n → ℝ) :
    multiCohortMeasure I₀ a = ∑ j : Fin n, ENNReal.ofReal (I₀ j) • Measure.dirac (a j) := by rfl

/-- Explicit initial infectious load generated by $n$ cohorts at ages $a(j)$ with sizes $I_0(j)$:
$\sum_{j = 0}^{n - 1} \Gamma(t - t_0 + a(j)) (I_0(j) / e^{-\nu a(j)})$. -/
def multiCohortLoad {n : ℕ} (t₀ ν : ℝ) (β : ℝ → ℝ) (I₀ a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, reproductionKernel ν β (t - t₀ + a j) * (I₀ j / Real.exp (-ν * a j))

/-- Function-level definitional equation for `multiCohortLoad`. -/
theorem multiCohortLoad_def {n : ℕ} (t₀ ν : ℝ) (β : ℝ → ℝ) (I₀ a : Fin n → ℝ) :
    multiCohortLoad t₀ ν β I₀ a = fun t ↦
      ∑ j : Fin n, reproductionKernel ν β (t - t₀ + a j) * (I₀ j / Real.exp (-ν * a j)) := by rfl

@[simp, grind =]
theorem multiCohortLoad_apply {n : ℕ} (t₀ ν : ℝ) (β : ℝ → ℝ) (I₀ a : Fin n → ℝ) (t : ℝ) :
    multiCohortLoad t₀ ν β I₀ a t =
      ∑ j : Fin n, reproductionKernel ν β (t - t₀ + a j) * (I₀ j / Real.exp (-ν * a j)) := by rfl

private lemma restrict_finset_sum_measure {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Measure.restrict_add, ih]

/-- Evaluating `measureInitialInfectiousLoad` on `multiCohortMeasure I₀ a` for nonnegative cohort
sizes $I_0(j) \ge 0$ and ages $a(j) \ge 0$ recovers the exact finite sum `multiCohortLoad`. -/
theorem measureInitialInfectiousLoad_multiCohortMeasure {n : ℕ} (t₀ ν : ℝ) (β : ℝ → ℝ)
    {I₀ a : Fin n → ℝ} (hI₀ : ∀ j, 0 ≤ I₀ j) (ha : ∀ j, 0 ≤ a j) (t : ℝ) :
    measureInitialInfectiousLoad t₀ ν β (multiCohortMeasure I₀ a) t =
      multiCohortLoad t₀ ν β I₀ a t := by
  rw [measureInitialInfectiousLoad_apply, multiCohortMeasure_apply, multiCohortLoad_apply,
    restrict_finset_sum_measure]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ β (x + (t - t₀)))
        ((ENNReal.ofReal (I₀ j) • Measure.dirac (a j)).restrict (Set.Ici 0)) := by
    intro j _
    rw [Measure.restrict_smul, restrict_dirac]
    split_ifs with hmem
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact False.elim (hmem (mem_Ici.mpr (ha j)))
  rw [integral_finsetSum_measure hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    setIntegral_dirac _ (a j) (Set.Ici 0)]
  split_ifs with hmem
  · rw [ENNReal.toReal_ofReal (hI₀ j), smul_eq_mul, reproductionKernel_apply,
      show a j + (t - t₀) = t - t₀ + a j by ring,
      show -ν * (t - t₀ + a j) = -ν * (t - t₀) + (-ν * a j) by ring, Real.exp_add]
    have hexp_ne : Real.exp (-ν * a j) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  · exact False.elim (hmem (mem_Ici.mpr (ha j)))

/-- Solution predicate for the nonlinear multi-cohort Kermack–McKendrick Volterra equation on
$[t_0, \infty)$ driven by `multiCohortLoad t₀ ν β I₀ a`. -/
def IsMultiCohortVolterraSolution {n : ℕ} (t₀ S₀ ν : ℝ) (τ β : ℝ → ℝ)
    (I₀ a : Fin n → ℝ) (N : ℝ → ℝ) : Prop :=
  IsVolterraEpidemicSolution t₀ S₀ ν τ β (multiCohortLoad t₀ ν β I₀ a) N

/-- Definitional expansion of `IsMultiCohortVolterraSolution`. -/
theorem isMultiCohortVolterraSolution_def {n : ℕ} (t₀ S₀ ν : ℝ) (τ β : ℝ → ℝ)
    (I₀ a : Fin n → ℝ) (N : ℝ → ℝ) :
    IsMultiCohortVolterraSolution t₀ S₀ ν τ β I₀ a N =
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (multiCohortLoad t₀ ν β I₀ a) N := by rfl

@[simp, grind =]
theorem isMultiCohortVolterraSolution_iff {n : ℕ} {t₀ S₀ ν : ℝ} {τ β : ℝ → ℝ}
    {I₀ a : Fin n → ℝ} {N : ℝ → ℝ} :
    IsMultiCohortVolterraSolution t₀ S₀ ν τ β I₀ a N ↔
      ContinuousOn N (Set.Ici t₀) ∧ ∀ t ≥ t₀, N t = τ t * susceptibleFromFlow t₀ S₀ N t *
        (multiCohortLoad t₀ ν β I₀ a t +
          ∫ s in 0..(t - t₀), reproductionKernel ν β s * N (t - s)) :=
  isVolterraEpidemicSolution_iff

/-- Global existence, nonnegativity, susceptible bounds $0 \le S(t) \le S_0$, and uniqueness on
$[t_0, \infty)$ for the nonlinear multi-cohort Volterra equation. -/
theorem exists_isMultiCohortVolterraSolution {n : ℕ} {t₀ S₀ ν : ℝ} {τ β : ℝ → ℝ}
    {I₀ a : Fin n → ℝ} (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν)
    (hI₀ : ∀ j, 0 ≤ I₀ j) (ha : ∀ j, 0 ≤ a j) :
    ∃ N : ℝ → ℝ, IsMultiCohortVolterraSolution t₀ S₀ ν τ β I₀ a N ∧ (∀ t ≥ t₀, 0 ≤ N t) ∧
      (∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀) ∧
      (∀ N', IsMultiCohortVolterraSolution t₀ S₀ ν τ β I₀ a N' → Set.EqOn N' N (Set.Ici t₀)) := by
  have hreprod_cont : ContinuousOn (reproductionKernel ν β) (Set.Ici 0) := by
    rw [reproductionKernel_def]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hβ_cont
  have hload_cont : ContinuousOn (multiCohortLoad t₀ ν β I₀ a) (Set.Ici t₀) := by
    rw [multiCohortLoad_def]
    have hsum : ∀ s : Finset (Fin n), ContinuousOn
        (fun t ↦ ∑ j ∈ s, reproductionKernel ν β (t - t₀ + a j) * (I₀ j / Real.exp (-ν * a j)))
        (Set.Ici t₀) := fun s ↦ by
      induction s using Finset.cons_induction_on with
      | empty =>
        exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) (Set.Ici t₀)).congr
          fun _ _ ↦ Finset.sum_empty
      | cons j s hj ih =>
        have hterm : ContinuousOn
            (fun t ↦ reproductionKernel ν β (t - t₀ + a j) * (I₀ j / Real.exp (-ν * a j)))
            (Set.Ici t₀) :=
          (hreprod_cont.comp ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
            fun _ ht ↦ add_nonneg (sub_nonneg.mpr ht) (ha j)).mul continuousOn_const
        exact (hterm.add ih).congr fun t _ ↦ by rw [Finset.sum_cons hj]; rfl
    exact hsum Finset.univ
  have hload_nn : ∀ t ≥ t₀, 0 ≤ multiCohortLoad t₀ ν β I₀ a t := fun t ht ↦ by
    rw [multiCohortLoad_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (reproductionKernel_nonneg ν hβ (add_nonneg (sub_nonneg.mpr ht) (ha j)))
      (div_nonneg (hI₀ j) (Real.exp_pos _).le)
  exact exists_isVolterraEpidemicSolution hτ hβ hS₀ hν hload_cont hload_nn

/-- Reduction of `multiCohortLoad` to the single-cohort load when $n = 1$ and $a(0) = 0$. -/
theorem multiCohortLoad_fin_one_zero (t₀ ν : ℝ) (β : ℝ → ℝ) (I₀ : Fin 1 → ℝ) {a : Fin 1 → ℝ}
    (ha0 : a 0 = 0) (t : ℝ) :
    multiCohortLoad t₀ ν β I₀ a t = I₀ 0 * reproductionKernel ν β (t - t₀) := by
  rw [multiCohortLoad_apply, Fin.sum_univ_one, ha0, add_zero, mul_zero, Real.exp_zero, div_one,
    mul_comm]

/-- Equivalence between `IsMultiCohortVolterraSolution` for a single cohort at age $a(0) = 0$ and
`IsSingleCohortVolterraSolution`. -/
theorem isMultiCohortVolterraSolution_fin_one_iff {t₀ S₀ ν : ℝ} {τ β : ℝ → ℝ}
    (I₀ : Fin 1 → ℝ) {a : Fin 1 → ℝ} (ha0 : a 0 = 0) {N : ℝ → ℝ} :
    IsMultiCohortVolterraSolution t₀ S₀ ν τ β I₀ a N ↔
      IsSingleCohortVolterraSolution t₀ S₀ ν (I₀ 0) τ β N := by
  have heq : multiCohortLoad t₀ ν β I₀ a = fun t ↦ I₀ 0 * reproductionKernel ν β (t - t₀) :=
    funext fun t ↦ multiCohortLoad_fin_one_zero t₀ ν β I₀ ha0 t
  rw [isMultiCohortVolterraSolution_def, isSingleCohortVolterraSolution_def, heq]

end MultiCohort

end Papers.arxiv_2205_15634
