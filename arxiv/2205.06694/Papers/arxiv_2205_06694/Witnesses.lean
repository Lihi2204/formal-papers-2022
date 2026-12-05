module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_06694.ClosedFormExamples
public import Papers.arxiv_2205_06694.CopulaBounds
public import Papers.arxiv_2205_06694.OrthantDependence
public import Papers.arxiv_2205_06694.Population
public import Papers.arxiv_2205_06694.SampleAsymptotics
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multivariate Tail Convergence and Intended-Domain Non-Vacuity Witnesses

This module establishes multivariate tail convergence for the localized Gelman--Rubin diagnostic
$R(\boldsymbol{x})$ (extending Proposition 2.2 to $\mathbb{R}^d$ as stated in Section 3.1 of
`arXiv:2205.06694`) together with concrete, non-degenerate, intended-domain joint-hypothesis
non-vacuity witnesses for the main population, asymptotic, copula-invariance, and orthant
dependence theorems of Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard, *"On the use of
a local $\hat{R}$ to improve MCMC convergence diagnostic"* (`arXiv:2205.06694`).

All declarations live in `namespace Papers.arxiv_2205_06694` and rely only on standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2205_06694.tendsto_localR_of_tendsto_zero`,
  `Papers.arxiv_2205_06694.tendsto_localR_of_tendsto_one`,
  `Papers.arxiv_2205_06694.tendsto_localR_pi_atTop`,
  `Papers.arxiv_2205_06694.tendsto_localR_comap_atBot`,
  `Papers.arxiv_2205_06694.tendsto_localR_jointCdf_pi_atTop`,
  `Papers.arxiv_2205_06694.tendsto_localR_jointCdf_comap_atBot`: general filter-level and
  multivariate CDF tail convergence $R(\boldsymbol{x}) \to 1$ as all coordinates tend to $+\infty$
  or any coordinate tends to $-\infty$.
* `Papers.arxiv_2205_06694.witness_population_model_uniform`: explicit two-chain mixture
  probability space witnessing the law of total variance, uniform chain weights, closed-form
  population local $R(1) = \sqrt{7 / 6}$, and strict non-degeneracy $1 < R(1)$.
* `Papers.arxiv_2205_06694.witness_overlapping_continuous_localR`: explicit two-chain
  overlapping-support continuous-CDF witness with continuous $R$, bounded range, and $1 < R_\infty$.
* `Papers.arxiv_2205_06694.witness_iid_estESS_and_typeIError`: explicit i.i.d. uniform two-chain
  witness for the consistent plug-in $\widehat{\mathrm{ESS}}$ $\chi^2_1$ limit and asymptotic
  Type I error calibration at $\alpha = 1/20$.
* `Papers.arxiv_2205_06694.witness_plod_nlod_and_sklar_invariance`: concrete non-degenerate
  PLOD and NLOD copula and random-vector witnesses together with Gaussian-margin Sklar invariance
  yielding $R_\infty(F_1, F_2) = \sqrt{1 / 2 + 1 / \sqrt{3}} > 1$.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* Section 3.1 (`content/multivariate.tex`, line 17): multivariate tail limits
  `tendsto_localR_of_tendsto_zero`, `tendsto_localR_of_tendsto_one`,
  `tendsto_localR_pi_atTop`, `tendsto_localR_comap_atBot`,
  `tendsto_localR_jointCdf_pi_atTop`, `tendsto_localR_jointCdf_comap_atBot`.
* Sections 2.1--2.4 and 3.1--3.3 (`content/local_rhat.tex`, `content/multivariate.tex`):
  non-vacuity witnesses `witness_population_model_uniform`,
  `witness_overlapping_continuous_localR`, `witness_iid_estESS_and_typeIError`, and
  `witness_plod_nlod_and_sklar_invariance`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_06694

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

/-! ### 1. General Filter and Multivariate Tail Convergence (Proposition 2.2 in $\mathbb{R}^d$) -/

section MultivariateTailConvergence

/-- General lower-tail convergence: if `F j x ∈ [0, 1]` everywhere and `F j → 0` along a filter
`l` for every chain `j`, then `localR F → 1` along `l`. -/
theorem tendsto_localR_of_tendsto_zero {m : ℕ} {α : Type*} {l : Filter α} {F : Fin m → α → ℝ}
    (hF01 : ∀ j x, F j x ∈ Set.Icc 0 1) (hF0 : ∀ j, Tendsto (F j) l (𝓝 0)) :
    Tendsto (localR F) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := min (1 / 2) (δ / (2 + 2 * δ))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεδ : ε / (1 - ε) < δ := by
    rw [div_lt_iff₀ (sub_pos.mpr hε_lt1)]
    have hmul : ε * (2 + 2 * δ) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith
  have hev : ∀ᶠ x in l, ∀ j : Fin m, F j x ≤ ε :=
    eventually_all.mpr fun j ↦ (hF0 j).eventually (ge_mem_nhds hε_pos)
  filter_upwards [hev] with x hx
  have hge1 : 1 ≤ localR F x := localR_ge_one fun j ↦ hF01 j x
  have hsq : localR F x ^ 2 - 1 ≤ ε / (1 - ε) := by
    rw [localR_def]
    exact localRVal_sq_sub_one_le_of_le (fun j ↦ ⟨(hF01 j x).1, hx j⟩) hε_pos.le hε_lt1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge1)]
  nlinarith

/-- General upper-tail convergence: if `F j x ∈ [0, 1]` everywhere and `F j → 1` along a filter
`l` for every chain `j`, then `localR F → 1` along `l`. -/
theorem tendsto_localR_of_tendsto_one {m : ℕ} {α : Type*} {l : Filter α} {F : Fin m → α → ℝ}
    (hF01 : ∀ j x, F j x ∈ Set.Icc 0 1) (hF1 : ∀ j, Tendsto (F j) l (𝓝 1)) :
    Tendsto (localR F) l (𝓝 1) := by
  rw [show localR F = localR (fun j x ↦ 1 - F j x) from funext fun x ↦ (localR_one_sub F x).symm]
  refine tendsto_localR_of_tendsto_zero
    (fun j x ↦ ⟨sub_nonneg.mpr (hF01 j x).2, by linarith [(hF01 j x).1]⟩) fun j ↦ ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hF1 j)

/-- Multivariate upper-tail convergence for `F : Fin m → (Fin d → ℝ) → ℝ` along
`Filter.pi (fun _ : Fin d ↦ atTop)` (all coordinates tending to $+\infty$). -/
theorem tendsto_localR_pi_atTop {m d : ℕ} {F : Fin m → (Fin d → ℝ) → ℝ}
    (hF01 : ∀ j x, F j x ∈ Set.Icc 0 1)
    (hF1 : ∀ j, Tendsto (F j) (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 1)) :
    Tendsto (localR F) (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 1) :=
  tendsto_localR_of_tendsto_one hF01 hF1

/-- Multivariate lower-tail convergence for `F : Fin m → (Fin d → ℝ) → ℝ` along
`Filter.comap (fun x : Fin d → ℝ ↦ x i₀) atBot` (coordinate `i₀` tending to $-\infty$). -/
theorem tendsto_localR_comap_atBot {m d : ℕ} {F : Fin m → (Fin d → ℝ) → ℝ} (i₀ : Fin d)
    (hF01 : ∀ j x, F j x ∈ Set.Icc 0 1)
    (hF0 : ∀ j, Tendsto (F j) (Filter.comap (fun x : Fin d → ℝ ↦ x i₀) atBot) (𝓝 0)) :
    Tendsto (localR F) (Filter.comap (fun x : Fin d → ℝ ↦ x i₀) atBot) (𝓝 1) :=
  tendsto_localR_of_tendsto_zero hF01 hF0

private lemma tendsto_jointCdf_comap_atBot {d : ℕ} (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] (i₀ : Fin d) :
    Tendsto (fun x : Fin d → ℝ ↦ ν.real {y : Fin d → ℝ | ∀ i, y i ≤ x i})
      (Filter.comap (fun x : Fin d → ℝ ↦ x i₀) atBot) (𝓝 0) := by
  have _ : IsProbabilityMeasure (ν.map (fun y : Fin d → ℝ ↦ y i₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i₀).aemeasurable).mpr inferInstance
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun x ↦ ?_)
    ((tendsto_cdf_atBot (ν.map (fun y : Fin d → ℝ ↦ y i₀))).comp tendsto_comap)
  dsimp only [Function.comp_def]
  rw [cdf_eq_real, map_measureReal_apply (measurable_pi_apply i₀) measurableSet_Iic]
  exact measureReal_mono fun y hy ↦ hy i₀

private lemma tendsto_jointCdf_pi_atTop {d : ℕ} (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] :
    Tendsto (fun x : Fin d → ℝ ↦ ν.real {y : Fin d → ℝ | ∀ i, y i ≤ x i})
      (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 1) := by
  have hsub_zero :
      Tendsto (fun x : Fin d → ℝ ↦ 1 - ν.real {y : Fin d → ℝ | ∀ i, y i ≤ x i})
        (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
    have hterm : ∀ i : Fin d,
        Tendsto (fun x : Fin d → ℝ ↦ 1 - cdf (ν.map (fun y : Fin d → ℝ ↦ y i)) (x i))
          (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := fun i ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_cdf_atTop (ν.map (fun y : Fin d → ℝ ↦ y i))).comp
          (tendsto_eval_pi (fun _ : Fin d ↦ atTop) i))
    have hsum_lim :
        Tendsto
          (fun x : Fin d → ℝ ↦ ∑ i : Fin d, (1 - cdf (ν.map (fun y : Fin d → ℝ ↦ y i)) (x i)))
          (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
      have hcont : Continuous (fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i) := by fun_prop
      simpa only [Function.comp_def, Finset.sum_const_zero] using
        (hcont.tendsto (fun _ : Fin d ↦ (0 : ℝ))).comp (tendsto_pi_nhds.mpr hterm)
    refine squeeze_zero (fun x ↦ sub_nonneg.mpr measureReal_le_one) (fun x ↦ ?_) hsum_lim
    have hmeas : MeasurableSet {y : Fin d → ℝ | ∀ i, y i ≤ x i} := by
      rw [show {y : Fin d → ℝ | ∀ i, y i ≤ x i} = ⋂ i : Fin d, {y | y i ≤ x i} by ext y; simp]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Iic
    have hcompl :
        {y : Fin d → ℝ | ∀ i, y i ≤ x i}ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin d)), {y | x i < y i} :=
      by ext y; simp
    rw [← probReal_compl_eq_one_sub hmeas, hcompl]
    refine (measureReal_biUnion_finset_le Finset.univ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
    have _ : IsProbabilityMeasure (ν.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have hset_i : {y : Fin d → ℝ | x i < y i} = ((fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Iic (x i))ᶜ := by
      ext y; simp
    rw [hset_i, probReal_compl_eq_one_sub ((measurable_pi_apply i) measurableSet_Iic),
      cdf_eq_real, map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero

/-- Multivariate upper-tail convergence on genuine probability measures
`μ : Fin m → Measure (Fin d → ℝ)`: as all coordinates tend to $+\infty$, the multivariate local
diagnostic $R(\boldsymbol{x}) \to 1$. -/
theorem tendsto_localR_jointCdf_pi_atTop {m d : ℕ} (μ : Fin m → Measure (Fin d → ℝ))
    [∀ j, IsProbabilityMeasure (μ j)] :
    Tendsto (localR (fun j (x : Fin d → ℝ) ↦ (μ j).real {y : Fin d → ℝ | ∀ i, y i ≤ x i}))
      (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 1) :=
  tendsto_localR_pi_atTop
    (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun j ↦ tendsto_jointCdf_pi_atTop (μ j))

/-- Multivariate lower-tail convergence on genuine probability measures
`μ : Fin m → Measure (Fin d → ℝ)`: as any coordinate `i₀` tends to $-\infty$, the multivariate
local diagnostic $R(\boldsymbol{x}) \to 1$. -/
theorem tendsto_localR_jointCdf_comap_atBot {m d : ℕ} (μ : Fin m → Measure (Fin d → ℝ))
    [∀ j, IsProbabilityMeasure (μ j)] (i₀ : Fin d) :
    Tendsto (localR (fun j (x : Fin d → ℝ) ↦ (μ j).real {y : Fin d → ℝ | ∀ i, y i ≤ x i}))
      (Filter.comap (fun x : Fin d → ℝ ↦ x i₀) atBot) (𝓝 1) :=
  tendsto_localR_comap_atBot i₀
    (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun j ↦ tendsto_jointCdf_comap_atBot (μ j) i₀)

end MultivariateTailConvergence

/-! ### 2. Population Model & Overlapping-Support Witnesses (Propositions 2.1 and 2.2) -/

section PopulationWitnesses

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have heq : (cdf (TauCeti.Probability.uniformMeasure a b) : ℝ → ℝ) =
      fun x : ℝ ↦ max 0 (min ((x - a) / (b - a)) 1) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure hab]
    have hba : 0 < b - a := sub_pos.mpr hab
    split_ifs with h1 h2
    · have hle0 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
      rw [min_eq_left (hle0.trans zero_le_one), max_eq_left hle0]
    · have hge1 : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      rw [min_eq_right hge1, max_eq_right zero_le_one]
    · push Not at h1 h2
      rw [min_eq_left ((div_le_one hba).mpr (by linarith)),
        max_eq_right (div_nonneg (by linarith) hba.le)]
  rw [heq]; fun_prop

/-- Concrete non-degenerate joint-hypothesis witness for Proposition 2.1 and the law of total
variance on the explicit two-chain uniform mixture probability space `Fin 2 × ℝ` mixing
`U(-1, 1)` and `U(-2, 2)` with equal weights `1 / 2`. At `x = 1`, the conditional CDFs are
`1` and `3 / 4`, giving `popR = √(7 / 6) > 1`. -/
theorem witness_population_model_uniform :
    let P : Measure (Fin 2 × ℝ) :=
      (1 / 2 : ℝ≥0∞) •
          ((Measure.dirac (0 : Fin 2)).prod (TauCeti.Probability.uniformMeasure (-1) 1)) +
        (1 / 2 : ℝ≥0∞) •
          ((Measure.dirac (1 : Fin 2)).prod (TauCeti.Probability.uniformMeasure (-2) 2))
    let Z : Fin 2 × ℝ → Fin 2 := Prod.fst
    let θ : Fin 2 × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      (∀ j : Fin 2, P.real {ω | Z ω = j} = 1 / 2) ∧
      variance (indLe θ 1) P = popWithinVar P Z (indLe θ 1) + popBetweenVar P Z (indLe θ 1) ∧
      popR P Z (indLe θ 1) = √(7 / 6) ∧
      1 < popR P Z (indLe θ 1) := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let μ₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-2) 2
  have _ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P₀ : Measure (Fin 2 × ℝ) := (Measure.dirac (0 : Fin 2)).prod μ₀
  let P₁ : Measure (Fin 2 × ℝ) := (Measure.dirac (1 : Fin 2)).prod μ₁
  let P : Measure (Fin 2 × ℝ) := (1 / 2 : ℝ≥0∞) • P₀ + (1 / 2 : ℝ≥0∞) • P₁
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, P₀, P₁, ENNReal.inv_two_add_inv_two]⟩
  have hfiber_set : ∀ j : Fin 2,
      {ω : Fin 2 × ℝ | Prod.fst ω = j} = ({j} : Set (Fin 2)) ×ˢ (Set.univ : Set ℝ) := fun j ↦ by
    ext ⟨k, y⟩; simp
  have hP_fiber : ∀ j : Fin 2, P {ω : Fin 2 × ℝ | Prod.fst ω = j} = 1 / 2 := fun j ↦ by
    rw [hfiber_set j]; fin_cases j <;> simp [P, P₀, P₁, Measure.prod_prod]
  have hPZ : ∀ j : Fin 2, P.real {ω : Fin 2 × ℝ | Prod.fst ω = j} = 1 / 2 := fun j ↦ by
    simp [measureReal_def, hP_fiber j]
  have hcond_map : ∀ j : Fin 2,
      (P[|{ω : Fin 2 × ℝ | Prod.fst ω = j}]).map Prod.snd = if j = 0 then μ₀ else μ₁ := fun j ↦ by
    have hP₀_rest : ∀ k : Fin 2, P₀.restrict ({k} ×ˢ Set.univ) = if k = 0 then P₀ else 0 := by
      intro k; fin_cases k
      · refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
        have hset : {a : Fin 2 × ℝ | a ∉ ({(0 : Fin 2)} ×ˢ (Set.univ : Set ℝ))} =
            {(1 : Fin 2)} ×ˢ Set.univ := by ext ⟨a, y⟩; fin_cases a <;> simp
        change P₀ {a : Fin 2 × ℝ | a ∉ ({(0 : Fin 2)} ×ˢ (Set.univ : Set ℝ))} = 0
        rw [hset]; simp [P₀, Measure.prod_prod]
      · exact Measure.restrict_eq_zero.mpr (by simp [P₀, Measure.prod_prod])
    have hP₁_rest : ∀ k : Fin 2, P₁.restrict ({k} ×ˢ Set.univ) = if k = 1 then P₁ else 0 := by
      intro k; fin_cases k
      · exact Measure.restrict_eq_zero.mpr (by simp [P₁, Measure.prod_prod])
      · refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
        have hset : {a : Fin 2 × ℝ | a ∉ ({(1 : Fin 2)} ×ˢ (Set.univ : Set ℝ))} =
            {(0 : Fin 2)} ×ˢ Set.univ := by ext ⟨a, y⟩; fin_cases a <;> simp
        change P₁ {a : Fin 2 × ℝ | a ∉ ({(1 : Fin 2)} ×ˢ (Set.univ : Set ℝ))} = 0
        rw [hset]; simp [P₁, Measure.prod_prod]
    have hrest : P.restrict {ω : Fin 2 × ℝ | Prod.fst ω = j} =
        if j = 0 then (1 / 2 : ℝ≥0∞) • P₀ else (1 / 2 : ℝ≥0∞) • P₁ := by
      rw [hfiber_set j]
      simp only [P, Measure.restrict_add, Measure.restrict_smul, hP₀_rest, hP₁_rest]
      fin_cases j <;> simp
    have hcond_eq : P[|{ω : Fin 2 × ℝ | Prod.fst ω = j}] = if j = 0 then P₀ else P₁ := by
      rw [ProbabilityTheory.cond, hP_fiber j, hrest]
      fin_cases j <;>
        simp [smul_smul, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    rw [hcond_eq]; fin_cases j
    · exact Measure.snd_prod
    · exact Measure.snd_prod
  have hY_mem : MemLp (indLe (Prod.snd : Fin 2 × ℝ → ℝ) 1) 2 P := by
    refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · have hmeas : Measurable (indLe (Prod.snd : Fin 2 × ℝ → ℝ) 1) := by
        rw [show indLe (Prod.snd : Fin 2 × ℝ → ℝ) 1 = fun ω ↦ if ω.2 ≤ 1 then 1 else 0 from
          funext fun ω ↦ indLe_def Prod.snd 1 ω]
        exact Measurable.ite (measurable_snd measurableSet_Iic) measurable_const measurable_const
      exact hmeas.aestronglyMeasurable
    · rw [indLe_def]; split_ifs <;> norm_num
  have hltv : variance (indLe (Prod.snd : Fin 2 × ℝ → ℝ) 1) P =
      popWithinVar P Prod.fst (indLe Prod.snd 1) + popBetweenVar P Prod.fst (indLe Prod.snd 1) :=
    law_of_total_variance P hY_mem measurable_fst fun j ↦ by rw [hP_fiber j]; norm_num
  have hpopR_eq : popR P Prod.fst (indLe Prod.snd 1) = √(7 / 6) := by
    have hcdf_match : ∀ j : Fin 2,
        (cdf ((P[|{ω : Fin 2 × ℝ | Prod.fst ω = j}]).map Prod.snd) 1 : ℝ) =
          uniformChainCdf 2 1 2 j 1 := fun j ↦ by
      rw [hcond_map j]
      fin_cases j
      · dsimp only [μ₀]; simp [uniformChainCdf_apply]
      · dsimp only [μ₁]; simp [uniformChainCdf_apply]
    rw [popR_indLe_cdf_eq_pairwise_sum P (fun j ↦ by simpa using hPZ j) measurable_snd 1]
    simp_rw [hcdf_match]
    rw [← localRVal_eq_pairwise_sum, ← localR_def,
      localR_uniformChainCdf_at_sigma (m := 2) (by decide) (σ := 1) (σm := 2)
        (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hgt1 : 1 < popR P Prod.fst (indLe Prod.snd 1) := by
    rw [hpopR_eq, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hP_prob, hPZ, hltv, hpopR_eq, hgt1⟩

/-- Concrete non-degenerate joint-hypothesis witness for Proposition 2.2(iv) (continuity and
boundedness of $R(x)$ under overlapping continuous supports), using `U(-1, 1)` and `U(-2, 2)`. -/
theorem witness_overlapping_continuous_localR :
    let μ : Fin 2 → Measure ℝ :=
      ![TauCeti.Probability.uniformMeasure (-1 : ℝ) 1,
        TauCeti.Probability.uniformMeasure (-2 : ℝ) 2]
    (∀ j, Continuous (cdf (μ j))) ∧
      (∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) ∧
      Continuous (localR (fun j ↦ cdf (μ j))) ∧
      BddAbove (Set.range (localR (fun j ↦ cdf (μ j)))) ∧
      1 < localRInf (fun j ↦ cdf (μ j)) := by
  let μ : Fin 2 → Measure ℝ :=
    ![TauCeti.Probability.uniformMeasure (-1 : ℝ) 1,
      TauCeti.Probability.uniformMeasure (-2 : ℝ) 2]
  have hcont : ∀ j : Fin 2, Continuous (cdf (μ j)) := fun j ↦ by
    fin_cases j <;> exact continuous_cdf_uniformMeasure (by norm_num)
  have hoverlap : ∃ x₀ : ℝ, ∀ j : Fin 2, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1 := by
    refine ⟨0, fun j ↦ ?_⟩
    fin_cases j
    · change 0 < cdf (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) 0 ∧
        cdf (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) 0 < 1
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    · change 0 < cdf (TauCeti.Probability.uniformMeasure (-2 : ℝ) 2) 0 ∧
        cdf (TauCeti.Probability.uniformMeasure (-2 : ℝ) 2) 0 < 1
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
  have hfun_eq : (fun j : Fin 2 ↦ (cdf (μ j) : ℝ → ℝ)) = uniformChainCdf 2 1 2 := by
    ext j x; fin_cases j <;> simp [μ, uniformChainCdf_apply]
  have hgt1 : 1 < localRInf (fun j ↦ cdf (μ j)) := by
    rw [hfun_eq, localRInf_uniformChainCdf (m := 2) (by decide) (σ := 1) (σm := 2)
      (by norm_num) (by norm_num), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hcont, hoverlap, continuous_localR_of_overlapping hcont hoverlap,
    bddAbove_range_localR_of_overlapping hcont hoverlap, hgt1⟩

end PopulationWitnesses

/-! ### 3. Consistent Plug-In ESS and Type I Error Calibration Witness (Proposition 2.3(ii)) -/

section AsymptoticWitnesses

private lemma iIndepFun_empiricalChainCdf_pi_witness {n m : ℕ} (F : Measure ℝ)
    [IsProbabilityMeasure F] (x : ℝ) :
    iIndepFun (fun j (θ : Fin n → Fin m → ℝ) ↦ empiricalChainCdf θ j x)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F) := by
  let Pn : Measure (Fin n → Fin m → ℝ) :=
    Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F
  let swapSigma : ((_ : Fin n) × Fin m) ≃ ((_ : Fin m) × Fin n) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htranspose : MeasurePreserving (fun (θ : Fin n → Fin m → ℝ) j i ↦ θ i j)
      Pn (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F) := by
    have hm := (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin n) ↦ F)).comp
      ((measurePreserving_piCongrLeft (fun _ : (_ : Fin m) × Fin n ↦ F) swapSigma).comp
        (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ F)).symm)
    have hcomp :
        (⇑(MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin n) ↦ ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) swapSigma) ∘
          ⇑(MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin m) ↦ ℝ).symm) =
            fun (θ : Fin n → Fin m → ℝ) j i ↦ θ i j := by ext θ j i; rfl
    exact hcomp ▸ hm
  let g : (Fin n → ℝ) → ℝ := fun v ↦ (1 / (n : ℝ)) * ∑ i : Fin n, if v i ≤ x then 1 else 0
  have hg_meas : Measurable g := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite ((measurable_pi_apply i) measurableSet_Iic) measurable_const measurable_const)
  have hind_T : iIndepFun (fun j (v : Fin m → Fin n → ℝ) ↦ g (v j))
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F) :=
    iIndepFun_pi (μ := fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F)
      (X := fun _ ↦ g) (fun _ ↦ hg_meas.aemeasurable)
  have hmeas_j : ∀ j : Fin m, Measurable (fun θ : Fin n → Fin m → ℝ ↦ g (fun i ↦ θ i j)) :=
    fun j ↦ hg_meas.comp (Measurable.of_eval fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmeas_vj : ∀ j : Fin m, Measurable (fun v : Fin m → Fin n → ℝ ↦ g (v j)) :=
    fun j ↦ hg_meas.comp (measurable_pi_apply j)
  have hpre : iIndepFun (fun j θ ↦ g (fun i ↦ θ i j)) Pn := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_j j).aemeasurable)]
    have h1 : Pn.map (fun θ j ↦ g (fun i ↦ θ i j)) =
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F).map (fun v j ↦ g (v j)) := by
      change Pn.map ((fun (v : Fin m → Fin n → ℝ) j ↦ g (v j)) ∘ (fun θ j i ↦ θ i j)) = _
      rw [← Measure.map_map (Measurable.of_eval hmeas_vj) htranspose.measurable, htranspose.map_eq]
    have h2 : ∀ j : Fin m, Pn.map (fun θ ↦ g (fun i ↦ θ i j)) =
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F).map (fun v ↦ g (v j)) := fun j ↦
      by
        change Pn.map ((fun (v : Fin m → Fin n → ℝ) ↦ g (v j)) ∘ (fun θ j i ↦ θ i j)) = _
        rw [← Measure.map_map (hmeas_vj j) htranspose.measurable, htranspose.map_eq]
    rw [h1]; simp_rw [h2]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_vj j).aemeasurable)).mp hind_T
  simpa [g, empiricalChainCdf_def] using hpre

private lemma tendstoInDistribution_iid_empiricalChainCdf_witness {m : ℕ} (F : Measure ℝ)
    [IsProbabilityMeasure F] {x : ℝ} (hFx : cdf F x ∈ Set.Ioo (0 : ℝ) 1) (j : Fin m) :
    TendstoInDistribution
      (fun (n : ℕ) (θ : Fin n → Fin m → ℝ) ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x))
      atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F)
      (gaussianReal 0 (NNReal.mk (cdf F x * (1 - cdf F x))
        (mul_pos hFx.1 (sub_pos.mpr hFx.2)).le)) := by
  let σSq : ℝ := cdf F x * (1 - cdf F x)
  have hσSq : 0 < σSq := mul_pos hFx.1 (sub_pos.mpr hFx.2)
  let P : (n : ℕ) → Measure (Fin n → Fin m → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F
  let Pinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ F
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ if ω i ≤ x then 1 else 0
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    Measurable.ite ((measurable_pi_apply i) measurableSet_Iic) measurable_const measurable_const
  have hY_ind : iIndepFun Y Pinf :=
    iIndepFun_infinitePi (X := fun _ (z : ℝ) ↦ if z ≤ x then (1 : ℝ) else 0)
      fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) Pinf Pinf := fun i ↦ by
    have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) Pinf F :=
      fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) k
    have hind_meas : Measurable (fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    refine ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    change Pinf.map ((fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) ∘ fun ω : ℕ → ℝ ↦ ω i) =
      Pinf.map ((fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) ∘ fun ω : ℕ → ℝ ↦ ω 0)
    rw [← Measure.map_map hind_meas (hmp i).measurable,
      ← Measure.map_map hind_meas (hmp 0).measurable, (hmp i).map_eq, (hmp 0).map_eq]
  have hY0_mem : MemLp (Y 0) 2 Pinf :=
    MemLp.of_bound (hY_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [Y]; split_ifs <;> norm_num)
  have hY0_mean : Pinf[Y 0] = cdf F x := by
    have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) 0
    have hY0_ind : Y 0 = ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic x).indicator 1 := by
      ext ω; by_cases h : ω 0 ≤ x <;> simp [Y, h]
    rw [hY0_ind, integral_indicator_one ((measurable_pi_apply 0) measurableSet_Iic), cdf_eq_real,
      ← hmp0.map_eq, map_measureReal_apply hmp0.measurable measurableSet_Iic]
  have hY0_var : Var[Y 0; Pinf] = σSq := by
    rw [variance_eq_sub hY0_mem]
    have hsq : Y 0 ^ 2 = Y 0 := by ext ω; dsimp [Y]; split_ifs <;> norm_num
    change Pinf[Y 0 ^ 2] - Pinf[Y 0] ^ 2 = σSq
    rw [hsq, hY0_mean]; dsimp [σSq]; ring
  have hvar_nn : Var[Y 0; Pinf].toNNReal = NNReal.mk σSq hσSq.le := by
    ext; simp [hY0_var, Real.toNNReal_of_nonneg hσSq.le]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x))
      atTop (id : ℝ → ℝ) (fun _ ↦ Pinf) (gaussianReal 0 (NNReal.mk σSq hσSq.le)) := by
    simpa only [hY0_mean] using tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P := Pinf) (P' := gaussianReal 0 (NNReal.mk σSq hσSq.le)) (X := Y) (Y := id)
      (hvar_nn.symm ▸ HasLaw.id) hY0_mem hY_ind hY_ident
  refine ⟨fun n ↦ (((measurable_empiricalChainCdf j x).sub_const _).const_mul _).aemeasurable,
    aemeasurable_id, ?_⟩
  have hmap_eq : ∀ n : ℕ,
      (P n).map (fun θ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)) =
        Pinf.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)) := by
    intro n
    let f_n : (Fin n → ℝ) → ℝ := fun v ↦
      √(n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, if v i ≤ x then 1 else 0) - cdf F x)
    have hf_n_meas : Measurable f_n := measurable_const.mul
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        Measurable.ite ((measurable_pi_apply i) measurableSet_Iic)
          measurable_const measurable_const)).sub_const _)
    have hproj_P : MeasurePreserving (fun (θ : Fin n → Fin m → ℝ) i ↦ θ i j)
        (P n) (Measure.pi fun _ : Fin n ↦ F) :=
      measurePreserving_pi (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F) (fun _ : Fin n ↦ F)
        (fun _ ↦ measurePreserving_eval (fun _ : Fin m ↦ F) j)
    have hproj_inf : MeasurePreserving (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.val)
        Pinf (Measure.pi fun _ : Fin n ↦ F) := by
      have hrest : MeasurePreserving (Finset.range n).restrict Pinf
          (Measure.pi fun _ : ↥(Finset.range n) ↦ F) :=
        ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict _⟩
      let e : ↥(Finset.range n) ≃ Fin n :=
        ⟨fun k ↦ ⟨k.val, Finset.mem_range.mp k.2⟩, fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩,
          fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩
      exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ F) e).comp hrest
    have hlhs : (fun θ : Fin n → Fin m → ℝ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)) =
        f_n ∘ fun θ i ↦ θ i j := funext fun θ ↦ by simp [f_n, empiricalChainCdf_def]
    have hrhs : (fun ω : ℕ → ℝ ↦
          (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)) =
        f_n ∘ fun ω (i : Fin n) ↦ ω i.val := by
      ext ω; dsimp only [Function.comp_def, f_n, Y]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if ω k ≤ x then (1 : ℝ) else 0) n]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [hsq]
    rw [hlhs, hrhs, ← Measure.map_map hf_n_meas hproj_P.measurable,
      ← Measure.map_map hf_n_meas hproj_inf.measurable, hproj_P.map_eq, hproj_inf.map_eq]
  have hprob_eq :
      (fun n : ℕ ↦ (⟨(P n).map (fun θ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨Pinf.map (fun ω ↦ (√(n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)), inferInstance⟩ := by
    ext1 n; exact ProbabilityMeasure.toMeasure_injective (hmap_eq n)
  rw [hprob_eq]; exact hclt_inf.tendsto

/-- Concrete non-degenerate joint-hypothesis witness for Proposition 2.3(ii) with a non-trivial
consistent plug-in estimator `estESS` and asymptotic Type I error calibration at $\alpha = 1/20$,
using two i.i.d. `U(0, 1)` chains evaluated at $x = 1/2$. -/
theorem witness_iid_estESS_and_typeIError :
    let F : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let P : (n : ℕ) → Measure (Fin n → Fin 2 → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin 2 ↦ F
    let estESS : (n : ℕ) → (Fin n → Fin 2 → ℝ) → ℝ :=
      fun n _ ↦ (1 + 1 / ((n : ℝ) + 1)) * (2 * (n : ℝ))
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    (∀ n, 1 ≤ n → ∀ θ, estESS n θ ≠ localESS n 2 (1 / 2) (1 / 4)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (θ : Fin n → Fin 2 → ℝ) ↦ estESS n θ * (empiricalLocalR θ (1 / 2) ^ 2 - 1))
        atTop (id : ℝ → ℝ) P (TauCeti.Probability.chiSquaredMeasure 1) ∧
      Tendsto
        (fun n ↦ (P n).real
          {θ | empiricalLocalR θ (1 / 2) ≥ localRLim 2 (1 / 20) (localESS n 2 (1 / 2) (1 / 4))})
        atTop (𝓝 (1 / 20)) := by
  let F : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : (n : ℕ) → Measure (Fin n → Fin 2 → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin 2 ↦ F
  let estESS : (n : ℕ) → (Fin n → Fin 2 → ℝ) → ℝ :=
    fun n _ ↦ (1 + 1 / ((n : ℝ) + 1)) * (2 * (n : ℝ))
  have hcdf_half : cdf F (1 / 2) = 1 / 2 := by
    simp only [F, TauCeti.Probability.cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one]
    norm_num
  have hFx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hσSq : (0 : ℝ) < 1 / 4 := by norm_num
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hess_val : ∀ n : ℕ, localESS n 2 (1 / 2) (1 / 4) = 2 * (n : ℝ) := fun n ↦ by
    rw [localESS_def]; norm_num; ring
  have hne : ∀ n, 1 ≤ n → ∀ θ, estESS n θ ≠ localESS n 2 (1 / 2) (1 / 4) := fun n hn θ ↦ by
    rw [hess_val n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [estESS]; nlinarith
  have hind : ∀ n,
      iIndepFun (fun j (θ : Fin n → Fin 2 → ℝ) ↦ empiricalChainCdf θ j (1 / 2)) (P n) :=
    fun n ↦ iIndepFun_empiricalChainCdf_pi_witness F (1 / 2)
  have hclt : ∀ j : Fin 2,
      TendstoInDistribution
        (fun (n : ℕ) (θ : Fin n → Fin 2 → ℝ) ↦ √(n : ℝ) * (empiricalChainCdf θ j (1 / 2) - 1 / 2))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk (1 / 4) hσSq.le)) := fun j ↦ by
    have h := tendstoInDistribution_iid_empiricalChainCdf_witness (m := 2) F
      (x := 1 / 2) (by rw [hcdf_half]; exact hFx) j
    have hnn : NNReal.mk (cdf F (1 / 2) * (1 - cdf F (1 / 2)))
        (mul_pos (by rw [hcdf_half]; norm_num) (sub_pos.mpr (by rw [hcdf_half]; norm_num))).le =
        NNReal.mk (1 / 4) hσSq.le := by
      ext; change cdf F (1 / 2) * (1 - cdf F (1 / 2)) = 1 / 4; rw [hcdf_half]; norm_num
    rw [hnn] at h
    simpa only [hcdf_half] using h
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hQ : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - 1))
      (TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [show (((2 : ℕ) : ℝ) - 1) = (1 : ℝ) by norm_num]; exact HasLaw.id
  have hest_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {θ | ε ≤ |estESS n θ / localESS n 2 (1 / 2) (1 / 4) - 1|})
        atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right N 1).trans hn))
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < ε * (N : ℝ) := (div_lt_iff₀' hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1).trans hn
      nlinarith
    have hemp : {θ : Fin n → Fin 2 → ℝ | ε ≤ |estESS n θ / localESS n 2 (1 / 2) (1 / 4) - 1|} =
        ∅ := Set.eq_empty_of_forall_notMem fun θ hθ ↦ by
      simp only [Set.mem_ofPred_eq, estESS, hess_val n] at hθ
      have hratio : (1 + 1 / ((n : ℝ) + 1)) * (2 * (n : ℝ)) / (2 * (n : ℝ)) - 1 =
          1 / ((n : ℝ) + 1) := by field_simp [hn_pos.ne']; ring
      rw [hratio, abs_of_pos (by positivity)] at hθ; linarith
    rw [hemp, measureReal_empty]
  exact ⟨hne,
    tendstoInDistribution_estESS_empiricalLocalR_sq_sub_one
      (Θ := fun _ ↦ id) hFx hσSq HasLaw.id hQ hind hclt (fun _ ↦ aemeasurable_const) hest_cons,
    tendsto_typeIError_localRLim (Θ := fun _ ↦ id) (by decide) hFx hσSq hα HasLaw.id hind hclt⟩

end AsymptoticWitnesses

/-! ### 4. PLOD/NLOD and Sklar Margin-Invariance Witnesses (Lemma B.1 and Section 3.3) -/

section CopulaAndOrthantWitnesses

private lemma measureReal_copula_marg (C : Copula) (i : Fin 2) (x : ℝ) :
    C.measure.real {ω : ℝ × ℝ | (![ω.1, ω.2] : Fin 2 → ℝ) i ≤ x} = cdf unitUniformMeasure x := by
  rw [cdf_unitUniformMeasure, ← measureReal_Iic_unitUniformMeasure]
  fin_cases i
  · change C.measure.real (Prod.fst ⁻¹' Set.Iic x) = _
    rw [← map_measureReal_apply measurable_fst measurableSet_Iic, ← Measure.fst, C.fst_measure]
  · change C.measure.real (Prod.snd ⁻¹' Set.Iic x) = _
    rw [← map_measureReal_apply measurable_snd measurableSet_Iic, ← Measure.snd, C.snd_measure]

private lemma measureReal_copula_sklar (C : Copula) (x : Fin 2 → ℝ) :
    C.measure.real {ω : ℝ × ℝ | ∀ i : Fin 2, (![ω.1, ω.2] : Fin 2 → ℝ) i ≤ x i} =
      (MultivariateCopula.equivBivariate.symm C)
        (fun i ↦ ⟨cdf unitUniformMeasure (x i), cdf_nonneg _ _, cdf_le_one _ _⟩) := by
  have hset :
      {ω : ℝ × ℝ | ∀ i : Fin 2, (![ω.1, ω.2] : Fin 2 → ℝ) i ≤ x i} =
        Set.Iic (x 0) ×ˢ Set.Iic (x 1) := by ext ⟨a, b⟩; simp [Fin.forall_fin_two]
  have hproj : ∀ r : ℝ,
      (⟨cdf unitUniformMeasure r, cdf_nonneg _ _, cdf_le_one _ _⟩ : unitInterval) =
        Set.projIcc (0 : ℝ) 1 zero_le_one r := fun r ↦ by
    ext; simp [cdf_unitUniformMeasure, Set.coe_projIcc, min_comm]
  rw [hset, ← jointCdf_def, C.jointCdf_measure, C.cdf_def,
    MultivariateCopula.equivBivariate_symm_apply, hproj (x 0), hproj (x 1)]

/-- Concrete non-degenerate joint-hypothesis witness for Lemma B.1 (Sklar standardization of
continuous margins) and Section 3.3 (PLOD/NLOD copulas and random vectors). -/
theorem witness_plod_nlod_and_sklar_invariance :
    let φ : Fin 2 → ℝ → ℝ := fun _ ↦ cdf (gaussianReal 0 1)
    let C : Fin 2 → MultivariateCopula 2 :=
      ![MultivariateCopula.indep 2, MultivariateCopula.frechetUpper 2]
    let F : Fin 2 → (Fin 2 → ℝ) → ℝ :=
      fun j x ↦ C j (fun i ↦ ⟨φ i (x i), cdf_nonneg _ _, cdf_le_one _ _⟩)
    let θ : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
    (IsPLODCopula (MultivariateCopula.frechetUpper 2) ∧
        MultivariateCopula.frechetUpper 2 ≠ MultivariateCopula.indep 2) ∧
      (IsNLODCopula (MultivariateCopula.equivBivariate.symm Copula.frechetLower) ∧
        MultivariateCopula.equivBivariate.symm Copula.frechetLower ≠ MultivariateCopula.indep 2) ∧
      (localRInf F = √(1 / 2 + 1 / √3) ∧ 1 < localRInf F) ∧
      (IsPLODVec θ Copula.frechetUpper.measure ∧ IsNLODVec θ Copula.frechetLower.measure) := by
  let φ : Fin 2 → ℝ → ℝ := fun _ ↦ cdf (gaussianReal 0 1)
  let C : Fin 2 → MultivariateCopula 2 :=
    ![MultivariateCopula.indep 2, MultivariateCopula.frechetUpper 2]
  let F : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    fun j x ↦ C j (fun i ↦ ⟨φ i (x i), cdf_nonneg _ _, cdf_le_one _ _⟩)
  let θ : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
  have hplod_M : IsPLODCopula (MultivariateCopula.frechetUpper 2) :=
    isPLODCopula_iff.mpr (MultivariateCopula.indep 2).le_frechetUpper
  have hne_M : MultivariateCopula.frechetUpper 2 ≠ MultivariateCopula.indep 2 :=
    (MultivariateCopula.indep_ne_frechetUpper (d := 2) (by decide)).symm
  have hnlod_W : IsNLODCopula (MultivariateCopula.equivBivariate.symm Copula.frechetLower) := by
    rw [isNLODCopula_iff]
    intro u
    rw [MultivariateCopula.equivBivariate_symm_apply, Copula.frechetLower_apply,
      MultivariateCopula.indep_apply, Fin.prod_univ_two]
    have h0 : 0 ≤ (u 0 : ℝ) := unitInterval.nonneg (u 0)
    have h1 : 0 ≤ (u 1 : ℝ) := unitInterval.nonneg (u 1)
    have h01 : (u 0 : ℝ) ≤ 1 := unitInterval.le_one (u 0)
    have h11 : (u 1 : ℝ) ≤ 1 := unitInterval.le_one (u 1)
    exact max_le (by nlinarith) (mul_nonneg h0 h1)
  have hne_W :
      MultivariateCopula.equivBivariate.symm Copula.frechetLower ≠ MultivariateCopula.indep 2 := by
    intro heq
    let uHalf : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hval := congrArg (fun D : MultivariateCopula 2 ↦ D uHalf) heq
    simp only [MultivariateCopula.equivBivariate_symm_apply, Copula.frechetLower_apply,
      MultivariateCopula.indep_apply, Fin.prod_univ_two, uHalf] at hval
    norm_num at hval
  have hφ_cont : ∀ i : Fin 2, Continuous (φ i) := fun _ ↦
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hsklar_eq : localRInf F = √(1 / 2 + 1 / √3) := by
    rw [localRInf_eq_copulaRInf_of_sklar hφ_cont (fun _ x ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (fun _ ↦ tendsto_cdf_atBot _) (fun _ ↦ tendsto_cdf_atTop _) (fun _ _ ↦ rfl)]
    have hC_eq :
        (fun j : Fin 2 ↦ (C j : (Fin 2 → unitInterval) → ℝ)) =
          ![(MultivariateCopula.indep 2 : (Fin 2 → unitInterval) → ℝ),
            (MultivariateCopula.frechetUpper 2 : (Fin 2 → unitInterval) → ℝ)] := by
      ext j u; fin_cases j <;> rfl
    rw [hC_eq, ← copulaRInf2_def, copulaRInf2_indep_frechetUpper_two]
  have hsklar_gt1 : 1 < localRInf F := by
    rw [hsklar_eq]
    have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_lt2 : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : (1 / 2 : ℝ) < 1 / √3 :=
      (one_div_lt_one_div (by norm_num) hsqrt3_pos).mpr hsqrt3_lt2
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(1 / 2 + 1 / √3) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hcont_unif : ∀ _i : Fin 2, Continuous (cdf unitUniformMeasure) := fun _ ↦
    Measure.continuous_cdf_of_noAtoms unitUniformMeasure
  have hplod_vec : IsPLODVec θ Copula.frechetUpper.measure := by
    rw [isPLODVec_iff_isPLODCopula hcont_unif (fun _ x ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (fun _ ↦ tendsto_cdf_atBot _) (fun _ ↦ tendsto_cdf_atTop _)
      (measureReal_copula_marg Copula.frechetUpper)
      (measureReal_copula_sklar Copula.frechetUpper)]
    have heq_M :
        MultivariateCopula.equivBivariate.symm Copula.frechetUpper =
          MultivariateCopula.frechetUpper 2 := by
      rw [← MultivariateCopula.equivBivariate_frechetUpper]
      exact OrderIso.symm_apply_apply _ _
    rw [heq_M]; exact hplod_M
  have hnlod_vec : IsNLODVec θ Copula.frechetLower.measure := by
    rw [isNLODVec_iff_isNLODCopula hcont_unif (fun _ x ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (fun _ ↦ tendsto_cdf_atBot _) (fun _ ↦ tendsto_cdf_atTop _)
      (measureReal_copula_marg Copula.frechetLower)
      (measureReal_copula_sklar Copula.frechetLower)]
    exact hnlod_W
  exact ⟨⟨hplod_M, hne_M⟩, ⟨hnlod_W, hne_W⟩, ⟨hsklar_eq, hsklar_gt1⟩, ⟨hplod_vec, hnlod_vec⟩⟩

end CopulaAndOrthantWitnesses

end

end

end Papers.arxiv_2205_06694
