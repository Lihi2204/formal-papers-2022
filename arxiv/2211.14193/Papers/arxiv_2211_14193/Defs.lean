module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.BorelCantelli
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Binomial.Measurability
public import TauCeti.Probability.Distributions.Binomial.Support
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Classification

/-!
# The Binomial Catastrophe Model in Random Environment: Definitions and Kernel

This module formalizes Section 1 ("The model and the results", `main.tex:51-112`) and the process
construction of Section 4 (`main.tex:157-164`) of Fontes, Machado, and Schinazi
(`arXiv:2211.14193v2`).

## Main definitions

* `Papers.arxiv_2211_14193.catastropheStepMeasure`: the one-step transition distribution from
  population size `x : ℕ` given survival probability `β : unitInterval` and influx `z : ℕ`,
  namely `(Bin(x, β)).map (· + z)`.
* `Papers.arxiv_2211_14193.catastropheKernel`: the homogeneous Markov transition kernel on `ℕ`
  associated with a joint environment-influx law `ν : Measure (unitInterval × ℕ)`.
* `Papers.arxiv_2211_14193.populationX` and `Papers.arxiv_2211_14193.survivorsB`: the
  sample-path construction `X_0 = 1`, `B_0 = 0`, `X_{n+1} = B_n + Z_{n+1}`,
  `B_n = ∑_{i=1}^{X_n} ξ_{i,n+1}` (`main.tex:68-70`, `main.tex:158-163`).
* `Papers.arxiv_2211_14193.survivalProd`, `Papers.arxiv_2211_14193.forwardSurvivalProd`,
  `Papers.arxiv_2211_14193.logSurvival`, `Papers.arxiv_2211_14193.meanLogSurvival`,
  `Papers.arxiv_2211_14193.returnExponent`, `Papers.arxiv_2211_14193.returnIntegral`:
  the products `β_{i,n} = ∏_{j=i+1}^n β_j`, log-survival variables `W_j = -ln β_j`, empirical
  averages `W̄_i`, and return expectations `I_n` (`main.tex:228-234`, `main.tex:240-241`).
* `Papers.arxiv_2211_14193.HasFiniteLogEnvironmentMoment`,
  `Papers.arxiv_2211_14193.Hypothesis1`, `Papers.arxiv_2211_14193.Hypothesis2`,
  `Papers.arxiv_2211_14193.logTailProb`, `Papers.arxiv_2211_14193.HasFiniteLogInfluxMoment`:
  standing moment assumption (1), Hypothesis 1 (`main.tex:80`),
  Hypothesis 2 (`main.tex:94`), the logarithmic tail function `P(ln Z > t)`, and the logarithmic
  moment condition `E(ln Z) < +∞`.
* `Papers.arxiv_2211_14193.communicates_catastropheKernel_of_ge`: irreducibility / mutual
  communication of `catastropheKernel ν` on the active state space `{x : ℕ | k₀ ≤ x}` when
  `P(β ∈ (0, 1)) = 1` and `P(Z = k₀) > 0` for `k₀ ≥ 1` (`main.tex:61-62`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology unitInterval

/-! ### Section 1: One-step transition measure and Markov kernel -/

/-- The conditional one-step transition distribution of the binomial catastrophe model from
population size `x : ℕ` given environment-influx pair `q = (β, z) : unitInterval × ℕ`:
`B ~ Bin(x, β)` survivors plus `z` new individuals (`main.tex:68-73`). -/
noncomputable def catastropheStepMeasure (x : ℕ) (q : unitInterval × ℕ) : Measure ℕ :=
  (binomial x q.1).map (· + q.2)

/-- Definitional unfolding of `catastropheStepMeasure`. -/
theorem catastropheStepMeasure_def (x : ℕ) (q : unitInterval × ℕ) :
    catastropheStepMeasure x q = (binomial x q.1).map (· + q.2) := by rfl

/-- From population size `0`, the conditional step distribution is a point mass at the influx
`q.2`. -/
@[simp]
theorem catastropheStepMeasure_zero (q : unitInterval × ℕ) :
    catastropheStepMeasure 0 q = Measure.dirac q.2 := by
  ext s hs
  rw [catastropheStepMeasure_def, binomial_zero, Measure.map_apply (by fun_prop) hs,
    Measure.dirac_apply' _ (hs.preimage (by fun_prop)), Measure.dirac_apply' _ hs]
  by_cases hq : q.2 ∈ s <;> simp [Set.indicator, hq]

/-- Every conditional step distribution `catastropheStepMeasure x q` is a probability measure. -/
instance instIsProbabilityMeasureCatastropheStepMeasure (x : ℕ) (q : unitInterval × ℕ) :
    IsProbabilityMeasure (catastropheStepMeasure x q) := by
  constructor
  rw [catastropheStepMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

/-- Evaluation of `catastropheStepMeasure x q` on a singleton `{y}`. -/
theorem catastropheStepMeasure_singleton (x : ℕ) (q : unitInterval × ℕ) (y : ℕ) :
    catastropheStepMeasure x q {y} =
      if q.2 ≤ y then binomial x q.1 {y - q.2} else 0 := by
  rw [catastropheStepMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  split_ifs with hle
  · congr 1
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · convert measure_empty (μ := binomial x q.1)
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega

/-- Real-valued singleton evaluation of `catastropheStepMeasure x q`. -/
theorem catastropheStepMeasure_real_singleton (x : ℕ) (q : unitInterval × ℕ) (y : ℕ) :
    (catastropheStepMeasure x q).real {y} =
      if q.2 ≤ y then (binomial x q.1).real {y - q.2} else 0 := by
  simp only [Measure.real, catastropheStepMeasure_singleton]
  split_ifs <;> simp

/-- Measurability of `q ↦ binomial x q.1 {b}` for fixed `x b : ℕ`. -/
theorem measurable_binomial_singleton (x b : ℕ) :
    Measurable (fun q : unitInterval × ℕ ↦ binomial x q.1 {b}) := by
  simp_rw [binomial_singleton]
  fun_prop

/-- Measurability of `q ↦ catastropheStepMeasure x q {y}` for fixed `x y : ℕ`. -/
theorem measurable_catastropheStepMeasure_singleton (x y : ℕ) :
    Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x q {y}) := by
  simp_rw [catastropheStepMeasure_singleton]
  refine Measurable.ite (measurableSet_Iic.preimage measurable_snd) ?_ measurable_const
  have hsum : (fun q : unitInterval × ℕ ↦ binomial x q.1 {y - q.2}) =
      fun q ↦ ∑ j ∈ Finset.Iic y,
        if y - q.2 = j then binomial x q.1 {j} else 0 := by
    ext q
    rw [Finset.sum_ite_eq]
    have : y - q.2 ∈ Finset.Iic y := Finset.mem_Iic.mpr (Nat.sub_le _ _)
    simp [this]
  rw [hsum]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  refine Measurable.ite ?_ (measurable_binomial_singleton x j) measurable_const
  exact (measurableSet_singleton j).preimage (measurable_const.sub measurable_snd)

private lemma finset_sum_measure_apply (t : Finset ℕ) (g : ℕ → Measure ℕ) (A : Set ℕ) :
    (∑ k ∈ t, g k) A = ∑ k ∈ t, g k A := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Measurability of the map `q ↦ catastropheStepMeasure x q`. -/
theorem measurable_catastropheStepMeasure (x : ℕ) :
    Measurable (catastropheStepMeasure x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hstep : (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x q s) =
      fun q : unitInterval × ℕ ↦
        ∑ k ∈ Finset.Iic x,
          ENNReal.ofReal ((x.choose k) * (q.1 : ℝ) ^ k * (1 - (q.1 : ℝ)) ^ (x - k)) *
            (s.indicator 1 (k + q.2)) := by
    ext q
    rw [catastropheStepMeasure_def, Measure.map_apply (by fun_prop) hs, binomial_eq_sum_dirac,
      finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs.preimage (by fun_prop))]
    rfl
  rw [hstep]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  refine Measurable.mul (by fun_prop) ?_
  exact (measurable_const.indicator hs).comp (measurable_const.add measurable_snd)

/-- Probability generating function of `catastropheStepMeasure x q` at `t : ℝ`. -/
theorem pgf_catastropheStepMeasure (x : ℕ) (q : unitInterval × ℕ) (t : ℝ) :
    pgf id (catastropheStepMeasure x q) t =
      t ^ q.2 * (1 - (q.1 : ℝ) + (q.1 : ℝ) * t) ^ x := by
  rw [catastropheStepMeasure_def, pgf_def,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, pow_add, mul_comm _ (t ^ q.2)]
  rw [integral_const_mul]
  have hpgf : ∫ a : ℕ, t ^ a ∂binomial x q.1 = pgf id (binomial x q.1) t := by
    simpa only [id_eq] using (pgf_def (id : ℕ → ℕ) (binomial x q.1) t).symm
  rw [hpgf, pgf_binomial]

/-- The homogeneous Markov transition kernel on `ℕ` of the binomial catastrophe model with joint
environment-influx distribution `ν : Measure (unitInterval × ℕ)` (`main.tex:68-73`). -/
noncomputable def catastropheKernel (ν : Measure (unitInterval × ℕ)) : Kernel ℕ ℕ where
  toFun x := ν.bind (catastropheStepMeasure x)
  measurable' := measurable_from_top

/-- Definitional unfolding of `catastropheKernel`. -/
theorem catastropheKernel_def (ν : Measure (unitInterval × ℕ)) (x : ℕ) :
    catastropheKernel ν x = ν.bind (catastropheStepMeasure x) := by rfl

/-- Evaluation of `catastropheKernel ν x` on a set `s : Set ℕ`. -/
@[simp]
theorem catastropheKernel_apply (ν : Measure (unitInterval × ℕ)) (x : ℕ) (s : Set ℕ) :
    catastropheKernel ν x s = ∫⁻ q, catastropheStepMeasure x q s ∂ν := by
  rw [catastropheKernel_def,
    Measure.bind_apply (MeasurableSet.of_discrete)
      (measurable_catastropheStepMeasure x).aemeasurable]

/-- From state `0`, one step of `catastropheKernel ν` has the marginal influx distribution
`ν.map Prod.snd`. -/
@[simp]
theorem catastropheKernel_zero (ν : Measure (unitInterval × ℕ)) :
    catastropheKernel ν 0 = ν.map Prod.snd := by
  ext s hs
  rw [catastropheKernel_apply, Measure.map_apply measurable_snd hs]
  simp_rw [catastropheStepMeasure_zero, Measure.dirac_apply' _ hs]
  change ∫⁻ q, (Prod.snd ⁻¹' s).indicator 1 q ∂ν = _
  rw [lintegral_indicator_one (hs.preimage measurable_snd)]

/-- When `ν` is a probability measure on `unitInterval × ℕ`, `catastropheKernel ν` is a Markov
kernel on `ℕ`. -/
instance instIsMarkovKernelCatastropheKernel (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] : IsMarkovKernel (catastropheKernel ν) := by
  constructor
  intro x
  constructor
  rw [catastropheKernel_apply]
  simp only [measure_univ, lintegral_const, one_mul]

/-- Evaluation of `catastropheKernel ν x` on a singleton `{y}`. -/
theorem catastropheKernel_singleton (ν : Measure (unitInterval × ℕ)) (x y : ℕ) :
    catastropheKernel ν x {y} =
      ∫⁻ q, (if q.2 ≤ y then binomial x q.1 {y - q.2} else 0) ∂ν := by
  rw [catastropheKernel_apply]
  refine lintegral_congr fun q ↦ catastropheStepMeasure_singleton x q y

/-! ### Explicit sample-path construction (`main.tex:68-70`, `main.tex:157-164`) -/

/-- Simultaneous inductive construction of the population size `X_n` and survivor count `B_n` from
an influx sequence `Z : ℕ → Ω → ℕ` and Bernoulli survival indicators `ξ : ℕ → ℕ → Ω → ℕ`
(`main.tex:68-70`, `main.tex:158-163`):
* `X_0 = 1` and `B_0 = 0`,
* `X_{n+1} = B_n + Z_{n+1}`,
* `B_{n+1} = ∑_{i=0}^{X_{n+1}-1} ξ_{i, n+2}`. -/
def populationAndSurvivors {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) :
    ℕ → Ω → ℕ × ℕ
  | 0, _ => (1, 0)
  | n + 1, ω =>
      let prev := populationAndSurvivors Z ξ n ω
      let xNext := prev.2 + Z (n + 1) ω
      let bNext := ∑ i ∈ Finset.range xNext, ξ i (n + 2) ω
      (xNext, bNext)

/-- The population process `X_n` defined by `X_0 = 1` and `X_{n+1} = B_n + Z_{n+1}`
(`main.tex:68-70`, `main.tex:161-163`). -/
def populationX {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (populationAndSurvivors Z ξ n ω).1

/-- The survivor count `B_n` defined by `B_0 = 0` and `B_n = ∑_{i=0}^{X_n - 1} ξ_{i, n+1}` for
`n ≥ 1` (`main.tex:68-70`, `main.tex:158-160`). -/
def survivorsB {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (populationAndSurvivors Z ξ n ω).2

/-- Initial population `X_0 = 1` (`main.tex:68`). -/
@[simp]
theorem populationX_zero {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    populationX Z ξ 0 ω = 1 := by rfl

/-- Initial survivor count `B_0 = 0` (`main.tex:68`). -/
@[simp]
theorem survivorsB_zero {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    survivorsB Z ξ 0 ω = 0 := by rfl

/-- Population recursion `X_{n+1} = B_n + Z_{n+1}` (`main.tex:69`, `main.tex:162`). -/
@[simp]
theorem populationX_succ {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    populationX Z ξ (n + 1) ω = survivorsB Z ξ n ω + Z (n + 1) ω := by rfl

/-- At time `1`, `X_1 = Z_1` since `B_0 = 0` (`main.tex:179`). -/
theorem populationX_one {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    populationX Z ξ 1 ω = Z 1 ω := by
  simp [populationX_succ, survivorsB_zero]

/-- Survivor sum formula `B_{n+1} = ∑_{i=0}^{X_{n+1}-1} ξ_{i, n+2}` (`main.tex:159`). -/
@[simp]
theorem survivorsB_succ {Ω : Type*} (Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    survivorsB Z ξ (n + 1) ω =
      ∑ i ∈ Finset.range (populationX Z ξ (n + 1) ω), ξ i (n + 2) ω := by rfl

/-! ### Survival products, log-survival averages, and return integrals -/

/-- The cumulative survival probability `β_{i,n} = ∏_{j=i+1}^n β_j` from time `i` to time `n`
(`main.tex:172`, `main.tex:492-493`). By convention, `β_{n,n} = 1`. -/
def survivalProd {Ω : Type*} (β : ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.Ico (i + 1) (n + 1), β j ω

/-- Definitional unfolding of `survivalProd`. -/
theorem survivalProd_def {Ω : Type*} (β : ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) :
    survivalProd β i n ω = ∏ j ∈ Finset.Ico (i + 1) (n + 1), β j ω := by rfl

/-- Convention `β_{n,n} = ∏_{j=n+1}^n β_j = 1` (`main.tex:174`, `main.tex:493`). -/
@[simp]
theorem survivalProd_self {Ω : Type*} (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    survivalProd β n n ω = 1 := by
  simp [survivalProd_def]

/-- For `n < i`, `survivalProd β i n ω = 1`. -/
theorem survivalProd_eq_one_of_lt {Ω : Type*} (β : ℕ → Ω → ℝ) {i n : ℕ} (h : n < i) (ω : Ω) :
    survivalProd β i n ω = 1 := by
  rw [survivalProd_def, Finset.Ico_eq_empty (by omega), Finset.prod_empty]

/-- Step recursion `β_{i, n+1} = β_{i, n} * β_{n+1}` for `i ≤ n`. -/
theorem survivalProd_succ_right {Ω : Type*} (β : ℕ → Ω → ℝ) {i n : ℕ} (hin : i ≤ n) (ω : Ω) :
    survivalProd β i (n + 1) ω = survivalProd β i n ω * β (n + 1) ω := by
  rw [survivalProd_def, survivalProd_def, Finset.prod_Ico_succ_top (by omega)]

/-- The forward survival product `∏_{j=1}^i β_j` appearing in the time-reversed return integral
`I_n` (`main.tex:229`, `main.tex:402`). -/
def forwardSurvivalProd {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.Icc 1 i, β j ω

/-- Definitional unfolding of `forwardSurvivalProd`. -/
theorem forwardSurvivalProd_def {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    forwardSurvivalProd β i ω = ∏ j ∈ Finset.Icc 1 i, β j ω := by rfl

/-- At `i = 0`, `forwardSurvivalProd β 0 ω = 1`. -/
@[simp]
theorem forwardSurvivalProd_zero {Ω : Type*} (β : ℕ → Ω → ℝ) (ω : Ω) :
    forwardSurvivalProd β 0 ω = 1 := by
  simp [forwardSurvivalProd_def]

/-- Step recursion `forwardSurvivalProd β (i + 1) ω = forwardSurvivalProd β i ω * β (i + 1) ω`. -/
theorem forwardSurvivalProd_succ {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    forwardSurvivalProd β (i + 1) ω = forwardSurvivalProd β i ω * β (i + 1) ω := by
  rw [forwardSurvivalProd_def, forwardSurvivalProd_def]
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- The log-survival variable `W_j = -ln β_j` (`main.tex:240`). -/
noncomputable def logSurvival {Ω : Type*} (β : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  -Real.log (β j ω)

/-- Definitional unfolding of `logSurvival`. -/
@[simp]
theorem logSurvival_apply {Ω : Type*} (β : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    logSurvival β j ω = -Real.log (β j ω) := by rfl

/-- The empirical average `W̄_i = (1 / i) ∑_{j=1}^i W_j` (`main.tex:241`). -/
noncomputable def meanLogSurvival {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 i, logSurvival β j ω

/-- Definitional unfolding of `meanLogSurvival`. -/
theorem meanLogSurvival_def {Ω : Type*} (β : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    meanLogSurvival β i ω = (i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 i, logSurvival β j ω := by rfl

/-- When `β_j(ω) > 0` for `1 ≤ j ≤ i`,
`forwardSurvivalProd β i ω = exp (-i * meanLogSurvival β i ω)`. -/
theorem forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival {Ω : Type*} (β : ℕ → Ω → ℝ)
    {i : ℕ} (hi : 1 ≤ i) {ω : Ω} (hpos : ∀ j ∈ Finset.Icc 1 i, 0 < β j ω) :
    forwardSurvivalProd β i ω = Real.exp (-(i : ℝ) * meanLogSurvival β i ω) := by
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanLogSurvival_def, neg_mul, mul_inv_cancel_left₀ hi0]
  simp only [logSurvival_apply, Finset.sum_neg_distrib, neg_neg]
  rw [Real.exp_sum, forwardSurvivalProd_def]
  refine Finset.prod_congr rfl fun j hj ↦ (Real.exp_log (hpos j hj)).symm

/-- The exponent `∑_{i=1}^n Z_{i+1} ln(1 - ∏_{j=1}^i β_j)` inside `I_n` (`main.tex:229`). -/
noncomputable def returnExponent {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω)

/-- Definitional unfolding of `returnExponent`. -/
theorem returnExponent_def {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    returnExponent β Z n ω =
      ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω) := by rfl

/-- At `n = 0`, `returnExponent β Z 0 ω = 0`. -/
@[simp]
theorem returnExponent_zero {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (ω : Ω) :
    returnExponent β Z 0 ω = 0 := by
  simp [returnExponent_def]

/-- The expectation `I_n = E[exp(∑_{i=1}^n Z_{i+1} ln(1 - ∏_{j=1}^i β_j))]` governing return
probabilities (`main.tex:229`, `main.tex:402`). -/
noncomputable def returnIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (n : ℕ) : ℝ :=
  ∫ ω, Real.exp (returnExponent β Z n ω) ∂P

/-- Definitional unfolding of `returnIntegral`. -/
theorem returnIntegral_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) (n : ℕ) :
    returnIntegral P β Z n = ∫ ω, Real.exp (returnExponent β Z n ω) ∂P := by rfl

/-- At `n = 0`, `returnIntegral P β Z 0 = P.real Set.univ`. -/
@[simp]
theorem returnIntegral_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) :
    returnIntegral P β Z 0 = P.real Set.univ := by
  simp [returnIntegral_def]

/-! ### Standing assumptions and hypotheses (`main.tex:56-109`) -/

/-- Equation (1) (`\label{eq:logmoment}`, `main.tex:56-59`): the environment survival variable `β`
has finite positive logarithmic moment `μ = E(-ln β) ∈ (0, +∞)`. -/
def HasFiniteLogEnvironmentMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : Ω → ℝ) (μ : ℝ) : Prop :=
  Integrable (fun ω ↦ -Real.log (β ω)) P ∧ μ = ∫ ω, -Real.log (β ω) ∂P ∧ 0 < μ

/-- Definitional unfolding of `HasFiniteLogEnvironmentMoment`. -/
@[simp]
theorem hasFiniteLogEnvironmentMoment_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : Ω → ℝ) (μ : ℝ) :
    HasFiniteLogEnvironmentMoment P β μ ↔
      Integrable (fun ω ↦ -Real.log (β ω)) P ∧ μ = ∫ ω, -Real.log (β ω) ∂P ∧ 0 < μ := by rfl

/-- **Hypothesis 1** (`main.tex:80`): the environment sequence `(β_i)_{i ≥ 1}` and influx sequence
`(Z_i)_{i ≥ 1}` are independent. -/
def Hypothesis1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) : Prop :=
  IndepFun (fun ω i ↦ β i ω) (fun ω i ↦ Z i ω) P

/-- Definitional unfolding of `Hypothesis1`. -/
@[simp]
theorem hypothesis1_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) :
    Hypothesis1 P β Z ↔ IndepFun (fun ω i ↦ β i ω) (fun ω i ↦ Z i ω) P := by rfl

/-- **Hypothesis 2** (`main.tex:94`): `E(β^{-θ}) < +∞` for some `θ > 0`. -/
def Hypothesis2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : Ω → ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ Integrable (fun ω ↦ (β ω) ^ (-θ)) P

/-- Definitional unfolding of `Hypothesis2`. -/
@[simp]
theorem hypothesis2_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : Ω → ℝ) :
    Hypothesis2 P β ↔ ∃ θ : ℝ, 0 < θ ∧ Integrable (fun ω ↦ (β ω) ^ (-θ)) P := by rfl

/-- The logarithmic tail probability `P(ln Z > t)` (`main.tex:87`, `main.tex:99`). -/
noncomputable def logTailProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℕ) (t : ℝ) : ℝ :=
  P.real {ω | t < Real.log (Z ω : ℝ)}

/-- Definitional unfolding of `logTailProb`. -/
@[simp]
theorem logTailProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℕ) (t : ℝ) :
    logTailProb P Z t = P.real {ω | t < Real.log (Z ω : ℝ)} := by rfl

/-- The logarithmic moment condition `E(ln Z) < +∞` of Theorem 3 (`main.tex:107-109`). -/
def HasFiniteLogInfluxMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℕ) : Prop :=
  Integrable (fun ω ↦ Real.log (Z ω : ℝ)) P

/-- Definitional unfolding of `HasFiniteLogInfluxMoment`. -/
@[simp]
theorem hasFiniteLogInfluxMoment_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℕ) :
    HasFiniteLogInfluxMoment P Z ↔ Integrable (fun ω ↦ Real.log (Z ω : ℝ)) P := by rfl

/-! ### Irreducibility and communication on `{x : ℕ | k₀ ≤ x}` (`main.tex:61-62`) -/

/-- If `ν` charges `{q | 0 < q.1 ∧ q.1 < 1 ∧ q.2 = k₀}` positively, then for any `x : ℕ` and any
`b ≤ x`, the one-step transition probability `catastropheKernel ν x {b + k₀}` is strictly
positive. -/
theorem catastropheKernel_singleton_add_pos {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ}
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    (x : ℕ) {b : ℕ} (hbx : b ≤ x) :
    0 < catastropheKernel ν x {b + k₀} := by
  rw [catastropheKernel_apply]
  have hf_meas : Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x q {b + k₀}) :=
    measurable_catastropheStepMeasure_singleton x (b + k₀)
  rw [lintegral_pos_iff_support hf_meas]
  refine lt_of_lt_of_le hν (measure_mono fun q hq ↦ ?_)
  rcases hq with ⟨⟨hq0, hq1⟩, hqz⟩
  simp only [Function.mem_support, ne_eq, catastropheStepMeasure_singleton]
  have hle : k₀ ≤ b + k₀ := Nat.le_add_left k₀ b
  simp only [hqz, hle, ↓reduceIte, Nat.add_sub_cancel]
  refine ne_of_gt ((binomial_singleton_pos_iff x b q.1).mpr ⟨hbx, Or.inl ?_, Or.inl ?_⟩)
  · intro h0
    rw [h0] at hq0
    exact lt_irrefl (0 : ℝ) hq0
  · intro h1
    rw [h1] at hq1
    exact lt_irrefl (1 : ℝ) hq1

/-- From any state `x : ℕ`, `catastropheKernel ν` reaches `k₀` in one step (all `x` individuals die
and `k₀` new individuals arrive). -/
theorem reaches_base_catastropheKernel {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ}
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀}) (x : ℕ) :
    (catastropheKernel ν).Reaches x k₀ := by
  refine Kernel.reaches_of_pos ?_
  simpa using catastropheKernel_singleton_add_pos hν x (Nat.zero_le x)

/-- From any state `x ≥ k₀` (with `k₀ ≥ 1`), `catastropheKernel ν` reaches `x + 1` in one step
(`x + 1 - k₀` individuals survive and `k₀` new individuals arrive). -/
theorem reaches_succ_catastropheKernel {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).Reaches x (x + 1) := by
  refine Kernel.reaches_of_pos ?_
  have hbx : x + 1 - k₀ ≤ x := by omega
  have hadd : x + 1 - k₀ + k₀ = x + 1 := by omega
  simpa [hadd] using catastropheKernel_singleton_add_pos hν x hbx

/-- From `k₀ ≥ 1`, `catastropheKernel ν` reaches every state `y ≥ k₀`. -/
theorem reaches_of_ge_catastropheKernel {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {y : ℕ} (hy : k₀ ≤ y) :
    (catastropheKernel ν).Reaches k₀ y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hy
  clear hy
  induction m with
  | zero =>
    rw [add_zero]
    exact Kernel.Reaches.refl k₀
  | succ m ih =>
    rw [← add_assoc]
    exact ih.trans (reaches_succ_catastropheKernel hk₀ hν (Nat.le_add_right k₀ m))

/-- Every pair of states `x, y ≥ k₀` (with `k₀ ≥ 1`) mutually communicate under
`catastropheKernel ν` (`main.tex:61-62`). -/
theorem communicates_catastropheKernel_of_ge {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x y : ℕ} (hx : k₀ ≤ x) (hy : k₀ ≤ y) :
    (catastropheKernel ν).Communicates x y := by
  rw [Kernel.communicates_def]
  exact ⟨(reaches_base_catastropheKernel hν x).trans (reaches_of_ge_catastropheKernel hk₀ hν hy),
    (reaches_base_catastropheKernel hν y).trans (reaches_of_ge_catastropheKernel hk₀ hν hx)⟩

/-- For any state `x ≥ k₀`, recurrence of `x` under `catastropheKernel ν` is equivalent to
recurrence of the base state `k₀`. -/
theorem isRecurrent_catastropheKernel_iff_base {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsRecurrent x ↔ (catastropheKernel ν).IsRecurrent k₀ :=
  (communicates_catastropheKernel_of_ge hk₀ hν hx le_rfl).isRecurrent_iff

/-- For any state `x ≥ k₀`, transience of `x` under `catastropheKernel ν` is equivalent to
transience of the base state `k₀`. -/
theorem isTransient_catastropheKernel_iff_base {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsTransient x ↔ (catastropheKernel ν).IsTransient k₀ :=
  (communicates_catastropheKernel_of_ge hk₀ hν hx le_rfl).isTransient_iff

/-- For any state `x ≥ k₀`, positive recurrence of `x` under `catastropheKernel ν` is equivalent to
positive recurrence of the base state `k₀`. -/
theorem isPositiveRecurrent_catastropheKernel_iff_base {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsPositiveRecurrent x ↔ (catastropheKernel ν).IsPositiveRecurrent k₀ :=
  (communicates_catastropheKernel_of_ge hk₀ hν hx le_rfl).isPositiveRecurrent_iff

/-- For any state `x ≥ k₀`, null recurrence of `x` under `catastropheKernel ν` is equivalent to
null recurrence of the base state `k₀`. -/
theorem isNullRecurrent_catastropheKernel_iff_base {ν : Measure (unitInterval × ℕ)}
    [IsProbabilityMeasure ν] {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 = k₀})
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsNullRecurrent x ↔ (catastropheKernel ν).IsNullRecurrent k₀ :=
  (communicates_catastropheKernel_of_ge hk₀ hν hx le_rfl).isNullRecurrent_iff

end Papers.arxiv_2211_14193
