module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Rybczyński, Zbigniew Włodarczyk,
   "Non-exponential decay in classical stochastic processes with memory", arXiv:2205.13889 (v1),
   https://arxiv.org/abs/2205.13889, DOI: https://doi.org/10.5506/APhysPolB.54.2-A2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13889.MemoryMaster
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Correlated Measurements and Absence of the Classical Zeno Effect (Section 5)

Formalizes Section 5 (`sec:Memory destroy independence`, Eqs. (15)–(19)) of Rybczyński and
Włodarczyk (`arXiv:2205.13889v1`) on canonical `Mathlib` probability, measure, and matrix
carriers, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main contents

1. **Sequential conditional survival probabilities** (Eqs. (15)–(16), `eq:S_i`, `eq:S_n`):
   `quadSurvival`, `condSurvRatio`, `condSurvivalProb`, `condQuadSurvival`, the measure-theoretic
   conditioning identity `cond_survival_event_eq` for antitone survival events, strict departure
   from memoryless scaling `condQuadSurvival_lt_quadSurvival`, the small-bin limit
   `tendsto_condQuadSurvival_zero`, and the telescoping product `prod_condQuadSurvival_eq`.
2. **Non-factorizability under memory** (Eq. (17), `eq:sum1`):
   multiplicativity of exponential decay `expDecay_add`, strict non-multiplicativity
   `quadSurvival_add_lt_mul` of quadratic survival, and non-multiplicativity of any solution to
   the memory master equation (`isMasterVolterraSol_not_multiplicative`,
   `isDampedDecayODEOn_not_multiplicative`).
3. **Joint multi-time survival and noise covariance** (Eqs. (18)–(19), `eq:joint_S`,
   `eq:joint_delta`): `noiseCovMatrix`, `jointQuadSurvival`, PSD/variance identity
   `noiseCovMatrix_posSemidef` and `jointQuadSurvival_noiseCovMatrix_eq_one_sub_variance`,
   constant vs. uncorrelated covariance comparison `jointQuadSurvival_uncorrelated_lt`, constant
   uniform-partition value `jointQuadSurvival_const_uniform`, and joint probability-space
   witnesses (`exists_antitone_quadSurvival_events`, `exists_correlatedNoise_nonZeno_witness`,
   `exists_uncorrelated_vs_correlated_witness`).
-/

public section

namespace Papers.arxiv_2205_13889

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal NNReal Topology Matrix

/-! ### 1. Quadratic Survival and Sequential Conditional Probabilities (Eqs. (15)–(16)) -/

/-- Short-time quadratic survival approximation $S(t) = 1 - a t^2$ (Eqs. (2) and (12)). -/
def quadSurvival (a t : ℝ) : ℝ := 1 - a * t ^ 2
theorem quadSurvival_def (a : ℝ) : quadSurvival a = fun t ↦ 1 - a * t ^ 2 := by rfl
@[simp, grind =]
theorem quadSurvival_apply (a t : ℝ) : quadSurvival a t = 1 - a * t ^ 2 := by rfl
theorem quadSurvival_zero (a : ℝ) : quadSurvival a 0 = 1 := by simp [quadSurvival_apply]
theorem quadSurvival_neg (a t : ℝ) : quadSurvival a (-t) = quadSurvival a t := by
  simp [quadSurvival_apply]
theorem continuous_quadSurvival (a : ℝ) : Continuous (quadSurvival a) := by
  simp only [quadSurvival_def]; fun_prop
theorem quadSurvival_nonneg {a t : ℝ} (h : a * t ^ 2 ≤ 1) : 0 ≤ quadSurvival a t := by
  rw [quadSurvival_apply]; linarith
theorem quadSurvival_le_one {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : quadSurvival a t ≤ 1 := by
  rw [quadSurvival_apply]; nlinarith [sq_nonneg t]

/-- Conditional survival ratio $S(t_2) / S(t_1)$ for nested survival events. -/
noncomputable def condSurvRatio (S : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := S t₂ / S t₁
theorem condSurvRatio_def (S : ℝ → ℝ) : condSurvRatio S = fun t₁ t₂ ↦ S t₂ / S t₁ := by rfl
@[simp, grind =]
theorem condSurvRatio_apply (S : ℝ → ℝ) (t₁ t₂ : ℝ) : condSurvRatio S t₁ t₂ = S t₂ / S t₁ := by
  rfl

/-- Conditional survival probability $S_i = S(i\delta) / S((i-1)\delta)$ for the $i$-th bin
(Eq. (15)). -/
noncomputable def condSurvivalProb (S : ℝ → ℝ) (δ : ℝ) (i : ℕ) : ℝ :=
  condSurvRatio S (((i - 1 : ℕ) : ℝ) * δ) ((i : ℝ) * δ)
theorem condSurvivalProb_def (S : ℝ → ℝ) (δ : ℝ) :
    condSurvivalProb S δ = fun i ↦ condSurvRatio S (((i - 1 : ℕ) : ℝ) * δ) ((i : ℝ) * δ) := by
  rfl
@[simp, grind =]
theorem condSurvivalProb_apply (S : ℝ → ℝ) (δ : ℝ) (i : ℕ) :
    condSurvivalProb S δ i = S ((i : ℝ) * δ) / S (((i - 1 : ℕ) : ℝ) * δ) := by
  rfl

/-- Conditional survival probability in the $i$-th bin under quadratic decay (Eq. (15)). -/
noncomputable def condQuadSurvival (a δ : ℝ) (i : ℕ) : ℝ :=
  condSurvivalProb (quadSurvival a) δ i
theorem condQuadSurvival_def (a δ : ℝ) :
    condQuadSurvival a δ = fun i ↦ condSurvivalProb (quadSurvival a) δ i := by rfl
@[simp, grind =]
theorem condQuadSurvival_apply (a δ : ℝ) (i : ℕ) :
    condQuadSurvival a δ i = condSurvivalProb (quadSurvival a) δ i := by rfl

/-- Closed-form ratio for `condQuadSurvival` (Eq. (15)):
$S_i = (1 - a \delta^2 i^2) / (1 - a \delta^2 (i-1)^2)$. -/
theorem condQuadSurvival_eq (a δ : ℝ) (i : ℕ) :
    condQuadSurvival a δ i =
      (1 - a * δ ^ 2 * (i : ℝ) ^ 2) / (1 - a * δ ^ 2 * ((i - 1 : ℕ) : ℝ) ^ 2) := by
  simp only [condQuadSurvival_apply, condSurvivalProb_apply, quadSurvival_apply]
  ring

/-- Closed-form ratio for `condQuadSurvival` when `1 ≤ i`. -/
theorem condQuadSurvival_eq_of_pos (a δ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    condQuadSurvival a δ i =
      (1 - a * δ ^ 2 * (i : ℝ) ^ 2) / (1 - a * δ ^ 2 * ((i : ℝ) - 1) ^ 2) := by
  rw [condQuadSurvival_eq, Nat.cast_sub hi, Nat.cast_one]

/-- **Measure-theoretic conditional survival formula (Eq. (15))**: when survival events are
nested ($E(t_2) \subseteq E(t_1)$), conditioning `μ` on $E(t_1)$ gives
$\mu(E(t_2) \cap E(t_1)) / \mu(E(t_1)) = \mu(E(t_2)) / \mu(E(t_1))$. -/
theorem cond_survival_event_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℝ → Set Ω} {t₁ t₂ : ℝ}
    (ht₁ : MeasurableSet (E t₁)) (hsub : E t₂ ⊆ E t₁) :
    ProbabilityTheory.cond μ (E t₁) (E t₂) =
      ENNReal.ofReal (condSurvRatio (fun t ↦ μ.real (E t)) t₁ t₂) := by
  rw [ProbabilityTheory.cond_apply ht₁ μ (E t₂), Set.inter_eq_right.mpr hsub,
    condSurvRatio_apply]
  by_cases h0 : μ (E t₁) = 0
  · have h2 : μ (E t₂) = 0 := measure_mono_null hsub h0
    have hr1 : μ.real (E t₁) = 0 := by simp [Measure.real, h0]
    simp [h0, h2, hr1]
  · have hpos : 0 < μ.real (E t₁) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff).mpr h0))
    rw [ENNReal.ofReal_div_of_pos hpos, ofReal_measureReal, ofReal_measureReal,
      ENNReal.div_eq_inv_mul]

/-- Real-valued conditional survival probability for nested events:
$\mu[E(t_2) \mid E(t_1)] = \mu(E(t_2)) / \mu(E(t_1))$. -/
theorem cond_real_survival_event_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℝ → Set Ω} {t₁ t₂ : ℝ}
    (ht₁ : MeasurableSet (E t₁)) (hsub : E t₂ ⊆ E t₁) :
    (ProbabilityTheory.cond μ (E t₁)).real (E t₂) =
      condSurvRatio (fun t ↦ μ.real (E t)) t₁ t₂ := by
  have hr : 0 ≤ condSurvRatio (fun t ↦ μ.real (E t)) t₁ t₂ := by
    rw [condSurvRatio_apply]; exact div_nonneg measureReal_nonneg measureReal_nonneg
  rw [Measure.real, cond_survival_event_eq ht₁ hsub, ENNReal.toReal_ofReal hr]

/-- Measure-theoretic bin conditioning for an antitone family of survival events on
$[0, \infty)$. -/
theorem cond_survival_bin_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℝ → Set Ω} (hanti : AntitoneOn E (Set.Ici 0))
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), MeasurableSet (E t)) {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) :
    ProbabilityTheory.cond μ (E (((i - 1 : ℕ) : ℝ) * δ)) (E ((i : ℝ) * δ)) =
      ENNReal.ofReal (condSurvivalProb (fun t ↦ μ.real (E t)) δ i) := by
  have ht₁ : ((i - 1 : ℕ) : ℝ) * δ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have ht₂ : (i : ℝ) * δ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hle : ((i - 1 : ℕ) : ℝ) * δ ≤ (i : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hδ
  exact cond_survival_event_eq (hmeas _ ht₁) (hanti ht₁ ht₂ hle)

/-- Real-valued bin conditioning for an antitone family of survival events on $[0, \infty)$. -/
theorem cond_real_survival_bin_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℝ → Set Ω} (hanti : AntitoneOn E (Set.Ici 0))
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), MeasurableSet (E t)) {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) :
    (ProbabilityTheory.cond μ (E (((i - 1 : ℕ) : ℝ) * δ))).real (E ((i : ℝ) * δ)) =
      condSurvivalProb (fun t ↦ μ.real (E t)) δ i := by
  have ht₁ : ((i - 1 : ℕ) : ℝ) * δ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have ht₂ : (i : ℝ) * δ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hle : ((i - 1 : ℕ) : ℝ) * δ ≤ (i : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hδ
  exact cond_real_survival_event_eq (hmeas _ ht₁) (hanti ht₁ ht₂ hle)

/-- Genuine probability-space realization of quadratic survival on $[0, 1]$ via antitone events
$E_t = (\min(1, a t^2), 1]$: for $a \ge 0$ and $a t^2 \le 1$, $\mu(E_t) = 1 - a t^2$ and
conditional probabilities match `condQuadSurvival`. -/
theorem exists_antitone_quadSurvival_events (a : ℝ) (ha : 0 ≤ a) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (E : ℝ → Set ℝ),
      AntitoneOn E (Set.Ici 0) ∧ (∀ t, MeasurableSet (E t)) ∧
        (∀ t, a * t ^ 2 ≤ 1 → μ.real (E t) = quadSurvival a t) ∧
        (∀ δ : ℝ, 0 ≤ δ → ∀ i : ℕ, a * ((i : ℝ) * δ) ^ 2 ≤ 1 →
          (ProbabilityTheory.cond μ (E (((i - 1 : ℕ) : ℝ) * δ))).real
            (E ((i : ℝ) * δ)) = condQuadSurvival a δ i) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let E : ℝ → Set ℝ := fun t ↦ Set.Ioc (min 1 (a * t ^ 2)) 1
  have hanti : AntitoneOn E (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hle
    refine Set.Ioc_subset_Ioc_left (min_le_min le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ici.mp ht₁) hle 2) ha
  have hmeas : ∀ t, MeasurableSet (E t) := fun _ ↦ measurableSet_Ioc
  have hprob : ∀ t, a * t ^ 2 ≤ 1 → μ.real (E t) = quadSurvival a t := fun t ht ↦ by
    have hnn : 0 ≤ a * t ^ 2 := mul_nonneg ha (sq_nonneg t)
    have hsub : E t ⊆ Set.Ioc (0 : ℝ) 1 := by
      simp only [E, min_eq_right ht]; exact Set.Ioc_subset_Ioc_left hnn
    rw [Measure.real, show μ (E t) = volume (E t ∩ Set.Ioc (0 : ℝ) 1) from
        Measure.restrict_apply (hmeas t),
      Set.inter_eq_left.mpr hsub]
    simp only [E, min_eq_right ht, Real.volume_Ioc, quadSurvival_apply]
    rw [ENNReal.toReal_ofReal (by linarith)]
  refine ⟨μ, hμ, E, hanti, hmeas, hprob, fun δ hδ i hbound ↦ ?_⟩
  rw [cond_real_survival_bin_eq hanti (fun t _ ↦ hmeas t) hδ i,
    condQuadSurvival_apply, condSurvivalProb_apply, condSurvivalProb_apply]
  have h1 : a * (((i - 1 : ℕ) : ℝ) * δ) ^ 2 ≤ 1 := by
    have hle : ((i - 1 : ℕ) : ℝ) * δ ≤ (i : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hδ
    have hnn : 0 ≤ ((i - 1 : ℕ) : ℝ) * δ := by positivity
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) ha).trans hbound
  rw [hprob _ hbound, hprob _ h1]

/-- For memoryless exponential decay $S(t) = e^{-r t}$, the conditional survival probability in
every bin $i \ge 1$ equals $S(\delta) = e^{-r \delta}$ (L191). -/
theorem condSurvivalProb_exp (r δ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    condSurvivalProb (fun t ↦ Real.exp (-r * t)) δ i = Real.exp (-r * δ) := by
  rw [condSurvivalProb_apply, Nat.cast_sub hi, Nat.cast_one]
  rw [← Real.exp_sub]
  congr 1
  ring

private lemma condQuadSurvival_defect_pos {a δ : ℝ} (ha : 0 < a) (hδ : δ ≠ 0) {i : ℕ}
    (hi : 2 ≤ i) :
    (1 - a * δ ^ 2 * (i : ℝ) ^ 2) <
      (1 - a * δ ^ 2) * (1 - a * δ ^ 2 * ((i : ℝ) - 1) ^ 2) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi
    linarith
  have hx : 0 < a * δ ^ 2 := mul_pos ha (sq_pos_of_ne_zero hδ)
  have hdiff : (1 - a * δ ^ 2 * (i : ℝ) ^ 2) -
      (1 - a * δ ^ 2) * (1 - a * δ ^ 2 * ((i : ℝ) - 1) ^ 2) =
      -(a * δ ^ 2 * ((i : ℝ) - 1) * (2 + a * δ ^ 2 * ((i : ℝ) - 1))) := by ring
  have hpos : 0 < a * δ ^ 2 * ((i : ℝ) - 1) * (2 + a * δ ^ 2 * ((i : ℝ) - 1)) := by positivity
  linarith

/-- For quadratic decay with $a > 0$, $\delta > 0$, and $i \ge 2$ in the positive-denominator
regime $a \delta^2 (i - 1)^2 < 1$, the conditional survival probability in bin $i$ is strictly
smaller than $S(\delta) = 1 - a \delta^2$ (L191). -/
theorem condQuadSurvival_lt_quadSurvival {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {i : ℕ}
    (hi : 2 ≤ i) (hden : a * δ ^ 2 * ((i : ℝ) - 1) ^ 2 < 1) :
    condQuadSurvival a δ i < quadSurvival a δ := by
  rw [condQuadSurvival_eq_of_pos a δ (le_trans (by decide) hi), quadSurvival_apply,
    div_lt_iff₀ (by linarith)]
  exact condQuadSurvival_defect_pos ha hδ.ne' hi

/-- Non-equality version of `condQuadSurvival_lt_quadSurvival` for any $a > 0$, $\delta \ne 0$,
and $i \ge 2$ with nonvanishing denominator (L191). -/
theorem condQuadSurvival_ne_quadSurvival {a δ : ℝ} (ha : 0 < a) (hδ : δ ≠ 0) {i : ℕ}
    (hi : 2 ≤ i) (hden : 1 - a * δ ^ 2 * ((i : ℝ) - 1) ^ 2 ≠ 0) :
    condQuadSurvival a δ i ≠ quadSurvival a δ := by
  rw [condQuadSurvival_eq_of_pos a δ (le_trans (by decide) hi), quadSurvival_apply]
  intro heq
  rw [div_eq_iff hden] at heq
  exact (condQuadSurvival_defect_pos ha hδ hi).ne heq

/-- As the bin width $\delta \to 0$, every conditional bin survival probability approaches $1$
(L192). -/
theorem tendsto_condQuadSurvival_zero (a : ℝ) (i : ℕ) :
    Tendsto (fun δ ↦ condQuadSurvival a δ i) (𝓝 0) (𝓝 1) := by
  have hfun : (fun δ ↦ condQuadSurvival a δ i) =
      fun δ ↦ (1 - a * δ ^ 2 * (i : ℝ) ^ 2) / (1 - a * δ ^ 2 * ((i - 1 : ℕ) : ℝ) ^ 2) :=
    funext fun δ ↦ condQuadSurvival_eq a δ i
  rw [hfun]
  have hnum : Tendsto (fun δ : ℝ ↦ 1 - a * δ ^ 2 * (i : ℝ) ^ 2) (𝓝 0) (𝓝 1) := by
    have h := (by fun_prop : Continuous fun δ : ℝ ↦ 1 - a * δ ^ 2 * (i : ℝ) ^ 2).tendsto 0
    simpa using h
  have hden : Tendsto (fun δ : ℝ ↦ 1 - a * δ ^ 2 * ((i - 1 : ℕ) : ℝ) ^ 2) (𝓝 0) (𝓝 1) := by
    have h := (by fun_prop :
      Continuous fun δ : ℝ ↦ 1 - a * δ ^ 2 * ((i - 1 : ℕ) : ℝ) ^ 2).tendsto 0
    simpa using h
  have hdiv : Tendsto
      (fun δ ↦ (1 - a * δ ^ 2 * (i : ℝ) ^ 2) / (1 - a * δ ^ 2 * ((i - 1 : ℕ) : ℝ) ^ 2))
      (𝓝 0) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  simpa using hdiv

/-- **Telescoping product identity (Eq. (16), `eq:S_n`)**: under nonvanishing bin denominators,
$\prod_{i=1}^n S_i = 1 - a (n \delta)^2$. -/
theorem prod_condQuadSurvival_eq (a δ : ℝ) : ∀ n : ℕ,
    (∀ k < n, 1 - a * δ ^ 2 * (k : ℝ) ^ 2 ≠ 0) →
    ∏ i ∈ Finset.Icc 1 n, condQuadSurvival a δ i = quadSurvival a ((n : ℝ) * δ)
  | 0, _ => by simp
  | n + 1, hden => by
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnot]
    have ih := prod_condQuadSurvival_eq a δ n (fun k hk ↦ hden k (Nat.lt_succ_of_lt hk))
    rw [ih, quadSurvival_apply, condQuadSurvival_eq_of_pos a δ (Nat.succ_pos n)]
    have hn : 1 - a * δ ^ 2 * (n : ℝ) ^ 2 ≠ 0 := hden n (Nat.lt_succ_self n)
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    have hmul : 1 - a * ((n : ℝ) * δ) ^ 2 = 1 - a * δ ^ 2 * (n : ℝ) ^ 2 := by ring
    rw [hcast, hmul, div_mul_cancel₀ _ hn, quadSurvival_apply]
    push_cast; ring

/-- Uniform partition ($\delta = t / n$) form of Eq. (16): the sequential product equals
$1 - a t^2$, independent of $n \ge 1$. -/
theorem prod_condQuadSurvival_uniform (a t : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hden : ∀ k < n, 1 - a * (t / n) ^ 2 * (k : ℝ) ^ 2 ≠ 0) :
    ∏ i ∈ Finset.Icc 1 n, condQuadSurvival a (t / n) i = quadSurvival a t := by
  rw [prod_condQuadSurvival_eq a (t / n) n hden]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [mul_div_cancel₀ _ hn0]

private lemma quad_partition_denom_pos {a t : ℝ} (hat : a * t ^ 2 ≤ 1) {n k : ℕ}
    (hk : k < n) : 0 < 1 - a * (t / n) ^ 2 * (k : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk)
  rcases le_or_gt a 0 with ha | ha
  · have hle : a * (t / n) ^ 2 * (k : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)) (sq_nonneg _)
    linarith
  · have hk_lt : (k : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_n : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
      nlinarith
    have hratio : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hn)).mpr hk_lt
    have hratio_nn : 0 ≤ (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have heq : a * (t / n) ^ 2 * (k : ℝ) ^ 2 = (a * t ^ 2) * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      ring
    have hle : (a * t ^ 2) * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤ 1 * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hat hratio_nn
    linarith

/-- Under the survival nonnegativity condition $a t^2 \le 1$, every denominator is strictly
positive and $\prod_{i=1}^n S_i = 1 - a t^2$ for all $n \ge 1$. -/
theorem prod_condQuadSurvival_uniform_of_le {a t : ℝ} (hat : a * t ^ 2 ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, condQuadSurvival a (t / n) i = quadSurvival a t :=
  prod_condQuadSurvival_uniform a t hn fun _ hk ↦ (quad_partition_denom_pos hat hk).ne'

/-- Constant limit as $n \to \infty$ (L198): the classical sequential survival product stays
equal to $1 - a t^2$, exhibiting no Zeno freezing to $1$ when $a t^2 \ne 0$. -/
theorem tendsto_prod_condQuadSurvival_uniform {a t : ℝ} (hat : a * t ^ 2 ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.Icc 1 n, condQuadSurvival a (t / n) i) atTop
      (𝓝 (quadSurvival a t)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (prod_condQuadSurvival_uniform_of_le hat hn).symm

/-! ### 2. Memory Destroys Independence / Non-Factorizability (Eq. (17)) -/

/-- Memoryless exponential decay satisfies the semigroup law $S(t_1 + t_2) = S(t_1) S(t_2)$
(L200). -/
theorem expDecay_add (r t₁ t₂ : ℝ) :
    Real.exp (-r * (t₁ + t₂)) = Real.exp (-r * t₁) * Real.exp (-r * t₂) := by
  rw [mul_add, Real.exp_add]

/-- Memoryless conditional ratio satisfies $S(t_1 + t_2 \mid t_1) = S(t_2)$ (L200). -/
theorem condSurvRatio_expDecay (r t₁ t₂ : ℝ) :
    condSurvRatio (fun t ↦ Real.exp (-r * t)) t₁ (t₁ + t₂) = Real.exp (-r * t₂) := by
  rw [condSurvRatio_apply, expDecay_add, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

/-- Exact defect identity for quadratic survival (Eq. (17)):
$S(t_1 + t_2) - S(t_1) S(t_2) = -a t_1 t_2 (2 + a t_1 t_2)$. -/
theorem quadSurvival_add_sub_mul (a t₁ t₂ : ℝ) :
    quadSurvival a (t₁ + t₂) - quadSurvival a t₁ * quadSurvival a t₂ =
      -(a * t₁ * t₂ * (2 + a * t₁ * t₂)) := by
  simp only [quadSurvival_apply]; ring

/-- For $a > 0$ and $t_1, t_2 > 0$, quadratic decay is strictly sub-multiplicative:
$S(t_1 + t_2) < S(t_1) S(t_2)$ (Eq. (17)). -/
theorem quadSurvival_add_lt_mul {a t₁ t₂ : ℝ} (ha : 0 < a) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    quadSurvival a (t₁ + t₂) < quadSurvival a t₁ * quadSurvival a t₂ := by
  have hdiff := quadSurvival_add_sub_mul a t₁ t₂
  have hpos : 0 < a * t₁ * t₂ * (2 + a * t₁ * t₂) := by positivity
  linarith

/-- Non-factorizability of quadratic decay (Eq. (17), `eq:sum1`):
$S(t_1 + t_2) \ne S(t_1) S(t_2)$ for all $a > 0$ and $t_1, t_2 > 0$. -/
theorem quadSurvival_add_ne_mul {a t₁ t₂ : ℝ} (ha : 0 < a) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    quadSurvival a (t₁ + t₂) ≠ quadSurvival a t₁ * quadSurvival a t₂ :=
  (quadSurvival_add_lt_mul ha ht₁ ht₂).ne

/-- Conditional survival non-memorylessness for quadratic decay:
$S(t_1 + t_2) / S(t_1) < S(t_2)$ whenever $a > 0$, $t_1, t_2 > 0$, and $a t_1^2 < 1$. -/
theorem condSurvRatio_quadSurvival_lt {a t₁ t₂ : ℝ} (ha : 0 < a) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h1 : a * t₁ ^ 2 < 1) :
    condSurvRatio (quadSurvival a) t₁ (t₁ + t₂) < quadSurvival a t₂ := by
  rw [condSurvRatio_apply, div_lt_iff₀ (by rw [quadSurvival_apply]; linarith), mul_comm]
  exact quadSurvival_add_lt_mul ha ht₁ ht₂

/-- **Non-factorizability of classical memory ODE solutions**: any solution $S$ of
`IsDampedDecayODEOn γ τ` with $\gamma \ne 0$ satisfies $S(t_1 + t_2) \ne S(t_1) S(t_2)$ at some
times $t_1, t_2 \ge 0$ (since $S(0) = 1$, $S'(0) = 0$, $S''(0) = -\gamma \ne 0$). -/
theorem isDampedDecayODEOn_not_multiplicative {γ τ : ℝ} (hγ : γ ≠ 0) {S : ℝ → ℝ}
    (hS : IsDampedDecayODEOn γ τ S) :
    ∃ t₁ ∈ Set.Ici (0 : ℝ), ∃ t₂ ∈ Set.Ici (0 : ℝ), S (t₁ + t₂) ≠ S t₁ * S t₂ := by
  by_contra hcon
  push Not at hcon
  rcases (isDampedDecayODEOn_iff γ τ S).mp hS with ⟨S', h1, h2, hS0, hS'0⟩
  have hS'_zero : ∀ t₂ ∈ Set.Ici (0 : ℝ), S' t₂ = 0 := fun t₂ ht₂ ↦ by
    have hL : HasDerivWithinAt (fun t₁ ↦ S (t₁ + t₂)) (S' t₂) (Set.Ici 0) 0 := by
      have hshift : HasDerivWithinAt (fun t₁ : ℝ ↦ t₁ + t₂) 1 (Set.Ici 0) 0 :=
        (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).add_const t₂
      have h1t : HasDerivWithinAt S (S' t₂) (Set.Ici 0) (0 + t₂) := by
        simpa only [zero_add] using h1 t₂ ht₂
      have hcomp := h1t.comp (0 : ℝ) hshift fun t₁ ht₁ ↦
        Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp ht₁) (Set.mem_Ici.mp ht₂))
      simpa only [Function.comp_def, mul_one] using hcomp
    have hR : HasDerivWithinAt (fun t₁ ↦ S t₁ * S t₂) 0 (Set.Ici 0) 0 := by
      simpa [hS'0] using (h1 0 le_rfl).mul_const (S t₂)
    have heq : Set.EqOn (fun t₁ ↦ S (t₁ + t₂)) (fun t₁ ↦ S t₁ * S t₂) (Set.Ici 0) :=
      fun t₁ ht₁ ↦ hcon t₁ ht₁ t₂ ht₂
    have hR' := hR.congr heq (heq le_rfl)
    exact (hL.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hR'.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h0deriv : HasDerivWithinAt S' 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
      (fun t ht ↦ hS'_zero t ht) (hS'_zero 0 le_rfl)
  have heq0 : -(1 / τ) * S' 0 - γ * S 0 = 0 :=
    ((h2 0 le_rfl).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h0deriv.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [hS'0, hS0, mul_zero, mul_one, zero_sub] at heq0
  exact hγ (neg_eq_zero.mp heq0)

/-- **Non-factorizability of Volterra memory master solutions**: any solution $S$ of
`IsMasterVolterraSol γ τ` with $\gamma \ne 0$ and $\tau > 0$ fails multiplicativity on
$[0, \infty)$ (Eq. (17)). -/
theorem isMasterVolterraSol_not_multiplicative {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ) {S : ℝ → ℝ}
    (hS : IsMasterVolterraSol γ τ S) :
    ∃ t₁ ∈ Set.Ici (0 : ℝ), ∃ t₂ ∈ Set.Ici (0 : ℝ), S (t₁ + t₂) ≠ S t₁ * S t₂ :=
  isDampedDecayODEOn_not_multiplicative hγ
    ((isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mp hS)

/-- No solution of `IsDampedDecayODEOn γ τ` with $\gamma \ne 0$ agrees with an exponential decay
$e^{-r t}$ on $[0, \infty)$. -/
theorem isDampedDecayODEOn_ne_exp {γ τ : ℝ} (hγ : γ ≠ 0) {S : ℝ → ℝ}
    (hS : IsDampedDecayODEOn γ τ S) (r : ℝ) :
    ∃ t ∈ Set.Ici (0 : ℝ), S t ≠ Real.exp (-r * t) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := isDampedDecayODEOn_not_multiplicative hγ hS
  have h12 : t₁ + t₂ ∈ Set.Ici (0 : ℝ) := add_nonneg ht₁ ht₂
  exact hne (by rw [hcon _ h12, hcon _ ht₁, hcon _ ht₂, expDecay_add])

/-! ### 3. Joint Multi-Time Survival and Noise Covariance Matrix (Eqs. (18)–(19)) -/

/-- Two-time noise covariance matrix $C_{i,j} = \mathrm{Cov}(\eta(t_i), \eta(t_j))$ evaluated at
times $t : \mathrm{Fin}\, n \to \mathbb{R}$ (Eq. (18)). -/
noncomputable def noiseCovMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Ω → ℝ → ℝ) {n : ℕ} (ts : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ memoryKernel μ η (ts i) (ts j)
theorem noiseCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → ℝ → ℝ)
    {n : ℕ} (ts : Fin n → ℝ) :
    noiseCovMatrix μ η ts = Matrix.of fun i j ↦ memoryKernel μ η (ts i) (ts j) := by rfl
@[simp, grind =]
theorem noiseCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → ℝ → ℝ)
    {n : ℕ} (ts : Fin n → ℝ) (i j : Fin n) :
    noiseCovMatrix μ η ts i j = memoryKernel μ η (ts i) (ts j) := by rfl

/-- Symmetry (Hermitianness over `ℝ`) of the noise covariance matrix. -/
theorem noiseCovMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : Ω → ℝ → ℝ) {n : ℕ} (ts : Fin n → ℝ) :
    (noiseCovMatrix μ η ts).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, noiseCovMatrix_apply]
  exact memoryKernel_symm μ η (ts j) (ts i)

/-- Joint multi-time quadratic survival probability (Eq. (18), `eq:joint_S`):
$S(t_1, \dots, t_n) = 1 - \sum_{i=1}^n \sum_{j=1}^n t_i t_j C_{i,j}$. -/
def jointQuadSurvival {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) : ℝ :=
  1 - ∑ i : Fin n, ∑ j : Fin n, t i * t j * C i j
theorem jointQuadSurvival_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    jointQuadSurvival C = fun t ↦ 1 - ∑ i : Fin n, ∑ j : Fin n, t i * t j * C i j := by rfl
@[simp, grind =]
theorem jointQuadSurvival_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :
    jointQuadSurvival C t = 1 - ∑ i : Fin n, ∑ j : Fin n, t i * t j * C i j := by rfl

/-- Equivalence of `jointQuadSurvival` with the matrix quadratic form
$1 - t^\top C t$ (Eq. (18)). -/
theorem jointQuadSurvival_eq_sub_dotProduct {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) :
    jointQuadSurvival C t = 1 - star t ⬝ᵥ (C *ᵥ t) := by
  rw [jointQuadSurvival_apply]
  congr 1
  simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Any positive semidefinite matrix $C$ produces `jointQuadSurvival C t ≤ 1`. -/
theorem jointQuadSurvival_le_one_of_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (t : Fin n → ℝ) : jointQuadSurvival C t ≤ 1 := by
  rw [jointQuadSurvival_eq_sub_dotProduct]
  linarith [hC.dotProduct_mulVec_nonneg t]

/-- Variance identity for a weighted noise sum:
$\mathrm{Var}(\sum_{i=1}^n t_i \eta(t_i^{\mathrm{grid}})) = \sum_{i,j} t_i t_j C_{i,j}$. -/
theorem variance_weighted_noise_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {η : Ω → ℝ → ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hη : ∀ i : Fin n, MemLp (fun ω ↦ η ω (ts i)) 2 μ) (t : Fin n → ℝ) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, t i * η ω (ts i)) μ =
      ∑ i : Fin n, ∑ j : Fin n, t i * t j * noiseCovMatrix μ η ts i j := by
  rw [ProbabilityTheory.variance_fun_sum fun i ↦ (hη i).const_mul (t i)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    noiseCovMatrix_apply, memoryKernel_apply]
  ring

/-- Nonnegativity of the noise covariance quadratic form via variance nonnegativity. -/
theorem noiseCovMatrix_quadratic_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {η : Ω → ℝ → ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hη : ∀ i : Fin n, MemLp (fun ω ↦ η ω (ts i)) 2 μ) (t : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, t i * t j * noiseCovMatrix μ η ts i j := by
  rw [← variance_weighted_noise_eq ts hη t]
  exact ProbabilityTheory.variance_nonneg _ μ

/-- Any finite-measure noise covariance matrix of $L^2$ variables is positive semidefinite. -/
theorem noiseCovMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {η : Ω → ℝ → ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hη : ∀ i : Fin n, MemLp (fun ω ↦ η ω (ts i)) 2 μ) :
    (noiseCovMatrix μ η ts).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (noiseCovMatrix_isHermitian μ η ts) ?_
  intro t
  have h := noiseCovMatrix_quadratic_nonneg ts hη t
  have hq : star t ⬝ᵥ (noiseCovMatrix μ η ts *ᵥ t) =
      ∑ i : Fin n, ∑ j : Fin n, t i * t j * noiseCovMatrix μ η ts i j := by
    have heq := jointQuadSurvival_eq_sub_dotProduct (noiseCovMatrix μ η ts) t
    rw [jointQuadSurvival_apply] at heq
    linarith
  linarith

/-- Joint quadratic survival for an $L^2$ noise equals
$1 - \mathrm{Var}(\sum_i t_i \eta(t_i))$. -/
theorem jointQuadSurvival_noiseCovMatrix_eq_one_sub_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {η : Ω → ℝ → ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hη : ∀ i : Fin n, MemLp (fun ω ↦ η ω (ts i)) 2 μ) (t : Fin n → ℝ) :
    jointQuadSurvival (noiseCovMatrix μ η ts) t =
      1 - ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, t i * η ω (ts i)) μ := by
  rw [jointQuadSurvival_apply, variance_weighted_noise_eq ts hη t]

/-- Joint quadratic survival for an $L^2$ noise covariance matrix is always at most $1$. -/
theorem jointQuadSurvival_noiseCovMatrix_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {η : Ω → ℝ → ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hη : ∀ i : Fin n, MemLp (fun ω ↦ η ω (ts i)) 2 μ) (t : Fin n → ℝ) :
    jointQuadSurvival (noiseCovMatrix μ η ts) t ≤ 1 :=
  jointQuadSurvival_le_one_of_posSemidef (noiseCovMatrix_posSemidef ts hη) t

/-- Constant (fully correlated) covariance $C_{i,j} = c$ reduces `jointQuadSurvival` to
$1 - c (\sum_i t_i)^2 = \text{quadSurvival}\, c\, (\sum_i t_i)$ (Eq. (18), L211). -/
theorem jointQuadSurvival_const {n : ℕ} (c : ℝ) (t : Fin n → ℝ) :
    jointQuadSurvival (Matrix.of fun _ _ ↦ c) t = 1 - c * (∑ i : Fin n, t i) ^ 2 := by
  rw [jointQuadSurvival_apply]
  simp only [Matrix.of_apply]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, t i * t j * c = c * (∑ i : Fin n, t i) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, t i * t j * c
      _ = ∑ i : Fin n, c * (t i * ∑ j : Fin n, t j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c * (∑ i : Fin n, t i) ^ 2 := by rw [sq, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]

/-- Uncorrelated noise ($C_{i,j} = 0$ for $i \ne j$) eliminates cross terms (L212):
$S(t_1, \dots, t_n) = 1 - \sum_i t_i^2 C_{i,i}$. -/
theorem jointQuadSurvival_of_uncorrelated {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j : Fin n, i ≠ j → C i j = 0) (t : Fin n → ℝ) :
    jointQuadSurvival C t = 1 - ∑ i : Fin n, t i ^ 2 * C i i := by
  rw [jointQuadSurvival_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hj; rw [hC i j hj.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For $n \ge 2$, positive bin durations $t_i > 0$, and $c > 0$, uncorrelated noise with
$C_{i,i} = c$ yields strictly larger survival than total-time quadratic decay
$S(\sum_i t_i) = 1 - c (\sum_i t_i)^2$ (L212). -/
theorem jointQuadSurvival_uncorrelated_lt {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {C : Matrix (Fin n) (Fin n) ℝ} (hoff : ∀ i j : Fin n, i ≠ j → C i j = 0)
    (hdiag : ∀ i : Fin n, C i i = c) {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 < t i) :
    quadSurvival c (∑ i : Fin n, t i) < jointQuadSurvival C t := by
  rw [jointQuadSurvival_of_uncorrelated hoff, quadSurvival_apply]
  have heq : ∑ i : Fin n, t i ^ 2 * C i i = c * ∑ i : Fin n, t i ^ 2 :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i, mul_comm]).trans
      (Finset.mul_sum _ _ _).symm
  rw [heq]
  have hsq : ∑ i : Fin n, t i ^ 2 < (∑ i : Fin n, t i) ^ 2 := by
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hexpand : (∑ i : Fin n, t i) ^ 2 =
        (∑ i : Fin n, t i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, t i * t j := by
      rw [sq, Finset.sum_mul]
      have hsplit : ∀ i : Fin n, t i * ∑ j : Fin n, t j =
          t i ^ 2 + ∑ j ∈ Finset.univ.erase i, t i * t j := fun i ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ t i * t j)
          (Finset.mem_univ i), sq]
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross_pos : 0 < ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, t i * t j := by
      refine Finset.sum_pos'
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (ht i).le (ht j).le)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (ht i₀).le (ht j).le)
        ⟨i₁, Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩, mul_pos (ht i₀) (ht i₁)⟩
    linarith
  nlinarith

/-- Non-equality version of `jointQuadSurvival_uncorrelated_lt` (L212):
$1 - \sum_i t_i^2 C_{i,i} \ne S(\sum_i t_i)$. -/
theorem jointQuadSurvival_uncorrelated_ne_total {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {C : Matrix (Fin n) (Fin n) ℝ} (hoff : ∀ i j : Fin n, i ≠ j → C i j = 0)
    (hdiag : ∀ i : Fin n, C i i = c) {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 < t i) :
    jointQuadSurvival C t ≠ quadSurvival c (∑ i : Fin n, t i) :=
  (jointQuadSurvival_uncorrelated_lt hn hc hoff hdiag ht).ne'

/-- Diagonal (uncorrelated) noise on a uniform partition $t_i = t / n$ yields
$1 - c t^2 / n$. -/
theorem jointQuadSurvival_diagonal_uniform (c t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    jointQuadSurvival (Matrix.diagonal fun _ : Fin n ↦ c) (fun _ : Fin n ↦ t / n) =
      1 - c * t ^ 2 / n := by
  rw [jointQuadSurvival_of_uncorrelated (fun i j hij ↦ by simp [hij])]
  simp only [Matrix.diagonal_apply_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  field_simp [hn0]

/-- Uncorrelated uniform-partition survival converges to $1$ as $n \to \infty$ (Zeno-like). -/
theorem tendsto_jointQuadSurvival_diagonal_uniform (c t : ℝ) :
    Tendsto (fun n : ℕ ↦
        jointQuadSurvival (Matrix.diagonal fun _ : Fin n ↦ c) (fun _ : Fin n ↦ t / n))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 - c * t ^ 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (jointQuadSurvival_diagonal_uniform c t hn).symm

/-- **Uniform-partition correlated joint survival (Eq. (19), `eq:joint_delta`)**:
for constant covariance $C_{i,j} = c$ and $n \ge 1$ measurements of duration $t / n$,
$S(t/n, \dots, t/n) = 1 - c t^2$, independent of $n$. -/
theorem jointQuadSurvival_const_uniform (c t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    jointQuadSurvival (Matrix.of fun _ _ : Fin n ↦ c) (fun _ : Fin n ↦ t / n) =
      1 - c * t ^ 2 := by
  rw [jointQuadSurvival_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [mul_div_cancel₀ _ hn0]

/-- **Absence of the classical Zeno effect (Eq. (19))**: under constant noise covariance $c$,
the continuous-observation limit $n \to \infty$ remains $1 - c t^2$ (strictly less than $1$ when
$c > 0$ and $t \ne 0$). -/
theorem tendsto_jointQuadSurvival_const_uniform (c t : ℝ) :
    Tendsto (fun n : ℕ ↦
        jointQuadSurvival (Matrix.of fun _ _ : Fin n ↦ c) (fun _ : Fin n ↦ t / n))
      atTop (𝓝 (1 - c * t ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (jointQuadSurvival_const_uniform c t hn).symm

private noncomputable abbrev fairBernoulli : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private def bernoulliSign (ω : Bool) : ℝ := cond ω 1 (-1)

private lemma integral_fairBernoulli (f : Bool → ℝ) :
    ∫ ω, f ω ∂fairBernoulli = (1 / 2) * f true + (1 / 2) * f false := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]; norm_num

private lemma bernoulliSign_mean : ∫ ω, bernoulliSign ω ∂fairBernoulli = 0 := by
  rw [integral_fairBernoulli]; simp [bernoulliSign]

private lemma bernoulliSign_memLp : MemLp bernoulliSign 2 fairBernoulli :=
  MemLp.of_bound (Measurable.aestronglyMeasurable (by measurability)) 1
    (.of_forall fun ω ↦ by cases ω <;> simp [bernoulliSign])

private lemma bernoulliSign_var : ProbabilityTheory.variance bernoulliSign fairBernoulli = 1 := by
  rw [ProbabilityTheory.variance_of_integral_eq_zero
      bernoulliSign_memLp.aestronglyMeasurable.aemeasurable bernoulliSign_mean,
    integral_fairBernoulli]
  simp [bernoulliSign]; norm_num

/-- **Genuine probability-space witness for correlated noise and absence of the Zeno effect**:
on a fair Bernoulli space `Bool`, a stationary mean-zero noise
$\eta(\omega, s) = \sigma\, \mathrm{sign}(\omega)$ with $\sigma > 0$ produces strictly positive
variance $c = \sigma^2 > 0$, positive semidefinite constant covariance matrix $C_{i,j} = c$ on
any time grid, and uniform-partition joint survival $1 - c t^2 < 1$ for all $n \ge 1$ and
$t \ne 0$. -/
theorem exists_correlatedNoise_nonZeno_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (η : Bool → ℝ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ s : ℝ, ∫ ω, η ω s ∂μ = 0) ∧
      (∀ s : ℝ, MemLp (fun ω ↦ η ω s) 2 μ) ∧
      (∀ {n : ℕ} (ts : Fin n → ℝ), (noiseCovMatrix μ η ts).PosSemidef) ∧
      (∀ {n : ℕ} (ts : Fin n → ℝ), noiseCovMatrix μ η ts = Matrix.of fun _ _ ↦ c) ∧
      (∀ {n : ℕ} (ts : Fin n → ℝ) (t : ℝ), 1 ≤ n →
        jointQuadSurvival (noiseCovMatrix μ η ts) (fun _ : Fin n ↦ t / n) = 1 - c * t ^ 2) ∧
      (∀ (t : ℝ), t ≠ 0 →
        Tendsto (fun n : ℕ ↦
          jointQuadSurvival (noiseCovMatrix μ η (fun i : Fin n ↦ ((i : ℝ) + 1) * (t / n)))
            (fun _ : Fin n ↦ t / n))
          atTop (𝓝 (1 - c * t ^ 2)) ∧ 1 - c * t ^ 2 < 1) := by
  let μ : Measure Bool := fairBernoulli
  have hμ : IsProbabilityMeasure μ := inferInstance
  let η : Bool → ℝ → ℝ := fun ω _ ↦ σ * bernoulliSign ω
  let c : ℝ := σ ^ 2
  have hmean : ∀ s : ℝ, ∫ ω, η ω s ∂μ = 0 := fun s ↦ by
    rw [integral_fairBernoulli]; simp [η, bernoulliSign]
  have hmem : ∀ s : ℝ, MemLp (fun ω ↦ η ω s) 2 μ := fun _ ↦ bernoulliSign_memLp.const_mul σ
  have hcov : ∀ s₁ s₂ : ℝ, memoryKernel μ η s₁ s₂ = c := fun s₁ s₂ ↦ by
    rw [memoryKernel_eq_integral_mul_of_mean_zero (hmem s₁) (hmem s₂) (hmean s₁),
      integral_fairBernoulli]
    simp only [η, bernoulliSign, Bool.cond_true, Bool.cond_false, c]; ring
  have hmat : ∀ {n : ℕ} (ts : Fin n → ℝ), noiseCovMatrix μ η ts = Matrix.of fun _ _ ↦ c :=
    fun ts ↦ by ext i j; rw [noiseCovMatrix_apply, Matrix.of_apply, hcov]
  refine ⟨μ, hμ, η, c, sq_pos_of_pos hσ, hmean, hmem,
    fun ts ↦ noiseCovMatrix_posSemidef ts (fun i ↦ hmem (ts i)), hmat,
    fun ts t hn ↦ by rw [hmat ts, jointQuadSurvival_const_uniform c t hn],
    fun t ht ↦ ⟨(tendsto_jointQuadSurvival_const_uniform c t).congr' ?_, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with n _; rw [hmat]
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    nlinarith [sq_pos_of_pos hσ]

/-- **Two-measurement correlated vs. uncorrelated probability-space witness**: on `Bool × Bool`
with the fair product Bernoulli measure, both noises have marginal variance `1`, but correlated
noise gives strictly smaller joint survival than uncorrelated noise for any positive durations
$t_1, t_2 > 0$. -/
theorem exists_uncorrelated_vs_correlated_witness :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (η_corr η_uncorr : (Bool × Bool) → ℝ → ℝ),
      (∀ s : ℝ, ∫ ω, η_corr ω s ∂μ = 0 ∧ ∫ ω, η_uncorr ω s ∂μ = 0) ∧
      (∀ s : ℝ, ProbabilityTheory.variance (fun ω ↦ η_corr ω s) μ = 1 ∧
        ProbabilityTheory.variance (fun ω ↦ η_uncorr ω s) μ = 1) ∧
      noiseCovMatrix μ η_corr ![0, 1] = Matrix.of (fun _ _ ↦ 1) ∧
      noiseCovMatrix μ η_uncorr ![0, 1] = 1 ∧
      (∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
        jointQuadSurvival (noiseCovMatrix μ η_corr ![0, 1]) ![t₁, t₂] <
          jointQuadSurvival (noiseCovMatrix μ η_uncorr ![0, 1]) ![t₁, t₂]) := by
  let μ : Measure (Bool × Bool) := fairBernoulli.prod fairBernoulli
  let η_corr : (Bool × Bool) → ℝ → ℝ := fun ω _ ↦ bernoulliSign ω.1
  let η_uncorr : (Bool × Bool) → ℝ → ℝ :=
    fun ω s ↦ if s = 0 then bernoulliSign ω.1 else bernoulliSign ω.2
  have hfst_mp : MeasurePreserving Prod.fst μ fairBernoulli := measurePreserving_fst
  have hsnd_mp : MeasurePreserving Prod.snd μ fairBernoulli := measurePreserving_snd
  have hfst_mem : MemLp (fun ω : Bool × Bool ↦ bernoulliSign ω.1) 2 μ :=
    bernoulliSign_memLp.comp_measurePreserving hfst_mp
  have hsnd_mem : MemLp (fun ω : Bool × Bool ↦ bernoulliSign ω.2) 2 μ :=
    bernoulliSign_memLp.comp_measurePreserving hsnd_mp
  have hfst_mean : ∫ ω : Bool × Bool, bernoulliSign ω.1 ∂μ = 0 := by
    have hsm : AEStronglyMeasurable bernoulliSign (μ.map Prod.fst) :=
      hfst_mp.map_eq.symm ▸ bernoulliSign_memLp.aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable hsm, hfst_mp.map_eq]
    exact bernoulliSign_mean
  have hsnd_mean : ∫ ω : Bool × Bool, bernoulliSign ω.2 ∂μ = 0 := by
    have hsm : AEStronglyMeasurable bernoulliSign (μ.map Prod.snd) :=
      hsnd_mp.map_eq.symm ▸ bernoulliSign_memLp.aestronglyMeasurable
    rw [← integral_map measurable_snd.aemeasurable hsm, hsnd_mp.map_eq]
    exact bernoulliSign_mean
  have hfst_var : ProbabilityTheory.variance (fun ω : Bool × Bool ↦ bernoulliSign ω.1) μ = 1 :=
    (hfst_mp.variance_fun_comp bernoulliSign_memLp.aestronglyMeasurable.aemeasurable).trans
      bernoulliSign_var
  have hsnd_var : ProbabilityTheory.variance (fun ω : Bool × Bool ↦ bernoulliSign ω.2) μ = 1 :=
    (hsnd_mp.variance_fun_comp bernoulliSign_memLp.aestronglyMeasurable.aemeasurable).trans
      bernoulliSign_var
  have hcov_01 : ProbabilityTheory.covariance
      (fun ω : Bool × Bool ↦ bernoulliSign ω.1)
      (fun ω : Bool × Bool ↦ bernoulliSign ω.2) μ = 0 :=
    ProbabilityTheory.covariance_fst_snd_prod bernoulliSign_memLp bernoulliSign_memLp
  have hcorr_mat : noiseCovMatrix μ η_corr ![0, 1] = Matrix.of (fun _ _ ↦ 1) := by
    ext i j
    simp only [noiseCovMatrix_apply, Matrix.of_apply, η_corr, memoryKernel_apply]
    exact (ProbabilityTheory.covariance_self hfst_mem.aestronglyMeasurable.aemeasurable).trans
      hfst_var
  have huncorr_mat : noiseCovMatrix μ η_uncorr ![0, 1] = 1 := by
    ext i j
    rw [noiseCovMatrix_apply, memoryKernel_apply]
    fin_cases i <;> fin_cases j
    · simpa [η_uncorr] using
        (ProbabilityTheory.covariance_self hfst_mem.aestronglyMeasurable.aemeasurable).trans
          hfst_var
    · simpa [η_uncorr] using hcov_01
    · simpa [η_uncorr, ProbabilityTheory.covariance_comm] using hcov_01
    · simpa [η_uncorr] using
        (ProbabilityTheory.covariance_self hsnd_mem.aestronglyMeasurable.aemeasurable).trans
          hsnd_var
  refine ⟨μ, inferInstance, η_corr, η_uncorr, fun s ↦ ⟨hfst_mean, ?_⟩,
    fun s ↦ ⟨hfst_var, ?_⟩, hcorr_mat, huncorr_mat, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  · by_cases hs : s = 0 <;> simp [η_uncorr, hs, hfst_mean, hsnd_mean]
  · by_cases hs : s = 0 <;> simp [η_uncorr, hs, hfst_var, hsnd_var]
  · rw [hcorr_mat, huncorr_mat, jointQuadSurvival_const, ← quadSurvival_apply]
    exact jointQuadSurvival_uncorrelated_lt (n := 2) le_rfl one_pos
      (C := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun i j hij ↦ Matrix.one_apply_ne hij)
      (fun i ↦ Matrix.one_apply_eq i) (t := ![t₁, t₂]) (fun i ↦ by fin_cases i <;> simpa)

end Papers.arxiv_2205_13889
