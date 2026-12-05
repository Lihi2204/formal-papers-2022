module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.CrossLevelRepair
public import PaperLib.Probability.MonteCarlo.RheeGlynn.IncrementBounds
public import PaperLib.Probability.MonteCarlo.RheeGlynn.RandomizedTelescoping
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Main Unbiasedness, Finite Variance, and Cost–MSE Complexity Regimes for `arXiv:2206.07202`

Formalizes the multilevel product probability space, positive level distributions, standard and
time-averaged single-term unbiased underdamped Langevin estimators, increment unbiasedness and
quantitative $L^2$ discretization decay, the main unbiasedness and finite-variance theorems
(under both bounded initial $\mathscr{V}$-moments and deterministic initialization), and the
expected-cost and high-probability finite-cost complexity regimes of Ruzayqat, Chada, and
Jasra, *Unbiased Estimation Using Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `MultilevelTrajectorySpace`, `MultilevelSampleSpace`, `levelPMFMeasure`, `multilevelMeasure`,
  `multilevelIIDMeasure`, `IsPositiveLevelPMF`, `isPositiveLevelPMF_geometricLevelPMF`:
  joint multilevel probability space and positive level distributions $\mathbb{P}_L$.
* `multilevelIncrement`, `multilevelTimeAvgIncrement`, `singleTermEstimator`,
  `timeAvgSingleTermEstimator`, `avgSingleTermEstimator`, `avgTimeAvgEstimator`:
  level increments $\xi_l$, single-term estimators, and $M$-replicate sample means.
* `multilevelTimeAvgIncrement_telescoping_and_secondMoment`,
  `prop_main_prop_unbiased_finite_variance`, `remark_time_avg_unbiased_finite_variance`,
  `prop_main_prop_diracInit`, `remark_time_avg_diracInit`:
  increment $L^2$ rate $\mathcal{O}(\Delta_l^{2\beta})$ and observable-independent positive PMF.

## Source correspondence

* `ub_under_damped_06_10.tex:319-342, 481-513` (Sections 2.4.1 & 2.4.4): Section 1.
* `ub_under_damped_06_10.tex:606-635` (Section 3.3, Proposition 3.1 `\label{prop:main_prop}`,
  Remark 3.1 `\label{rem:1}`): Sections 2–3.

## Formalization notes

* In `ub_under_damped_06_10.tex:611`,
  `Assume (A\ref{ass:1}-\ref{ass:4})` omits `(A5)`, which supplies
  $\beta_2, \varepsilon$ and the closeness-ball escape bounds needed in Appendix A (`L875-907`).
* Discrepancy 2 (`ub_under_damped_06_10.tex:525, 587`): literal all-pairs `AssumptionA5`
  (`fourTupleBall`) forces $\pi(\varphi) = \varphi(u_1)$ under lagged deterministic initialization;
  the theorems below use the repaired cross-level `AssumptionA5Cross` (`crossLevelBall`).
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Multilevel Product Probability Space and Single-Term Estimators -/

section MultilevelSpaceAndEstimators

/-- Trajectory space combining the base coupled chain on $\mathsf{U}^2$ with the family of
cross-level four-tuple chains on $\mathsf{U}^4$ across all levels $l \in \mathbb{N}$. -/
abbrev MultilevelTrajectorySpace (U : Type*) : Type _ :=
  (ℕ → U × U) × (ℕ → ℕ → (U × U) × (U × U))

/-- Sample space $\mathbb{N} \times \mathrm{MultilevelTrajectorySpace}\,U$ pairing the random
level $L$ with independent coupled Markov chain trajectories. -/
abbrev MultilevelSampleSpace (U : Type*) : Type _ := ℕ × MultilevelTrajectorySpace U

/-- Discrete measure on $\mathbb{N}$ with density $l \mapsto p(l)$ against counting measure. -/
noncomputable def levelPMFMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun l ↦ ENNReal.ofReal (p l))

lemma levelPMFMeasure_def (p : ℕ → ℝ) :
    levelPMFMeasure p = Measure.count.withDensity (fun l ↦ ENNReal.ofReal (p l)) := by rfl

/-- Joint product measure pairing `levelPMFMeasure p` with `PStar` and
`Measure.infinitePi PLevel`. -/
noncomputable def multilevelMeasure {U : Type*} [MeasurableSpace U] (p : ℕ → ℝ)
    (PStar : Measure (ℕ → U × U)) (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) :
    Measure (MultilevelSampleSpace U) :=
  (levelPMFMeasure p).prod (PStar.prod (Measure.infinitePi PLevel))

lemma multilevelMeasure_def {U : Type*} [MeasurableSpace U] (p : ℕ → ℝ)
    (PStar : Measure (ℕ → U × U)) (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) :
    multilevelMeasure p PStar PLevel =
      (levelPMFMeasure p).prod (PStar.prod (Measure.infinitePi PLevel)) := by rfl

/-- Countable product law of i.i.d. multilevel replicates indexed by $\mathbb{N}$. -/
noncomputable def multilevelIIDMeasure {U : Type*} [MeasurableSpace U] (p : ℕ → ℝ)
    (PStar : Measure (ℕ → U × U)) (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) :
    Measure (ℕ → MultilevelSampleSpace U) :=
  Measure.infinitePi (fun _ : ℕ ↦ multilevelMeasure p PStar PLevel)

lemma multilevelIIDMeasure_def {U : Type*} [MeasurableSpace U] (p : ℕ → ℝ)
    (PStar : Measure (ℕ → U × U)) (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) :
    multilevelIIDMeasure p PStar PLevel =
      Measure.infinitePi (fun _ : ℕ ↦ multilevelMeasure p PStar PLevel) := by rfl

/-- Strictly positive probability mass function on $\{l_*, l_* + 1, \dots\}$ vanishing below
$l_*$. -/
def IsPositiveLevelPMF (lStar : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ l < lStar, p l = 0) ∧ (∀ k : ℕ, 0 < p (lStar + k)) ∧ HasSum (fun k : ℕ ↦ p (lStar + k)) 1

lemma isPositiveLevelPMF_def (lStar : ℕ) (p : ℕ → ℝ) :
    IsPositiveLevelPMF lStar p = ((∀ l < lStar, p l = 0) ∧
      (∀ k : ℕ, 0 < p (lStar + k)) ∧ HasSum (fun k : ℕ ↦ p (lStar + k)) 1) := by rfl

@[simp] lemma isPositiveLevelPMF_iff {lStar : ℕ} {p : ℕ → ℝ} :
    IsPositiveLevelPMF lStar p ↔ ((∀ l < lStar, p l = 0) ∧
      (∀ k : ℕ, 0 < p (lStar + k)) ∧ HasSum (fun k : ℕ ↦ p (lStar + k)) 1) := by rfl

lemma IsPositiveLevelPMF.nonneg {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (l : ℕ) : 0 ≤ p l := by
  rw [isPositiveLevelPMF_iff] at hp; by_cases hlt : l < lStar
  · rw [hp.1 l hlt]
  · rw [← Nat.add_sub_of_le (le_of_not_gt hlt)]; exact (hp.2.1 (l - lStar)).le

/-- Every shifted geometric level distribution with `0 < rate` satisfies `IsPositiveLevelPMF`. -/
theorem isPositiveLevelPMF_geometricLevelPMF (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    IsPositiveLevelPMF lStar (geometricLevelPMF lStar rate) :=
  isPositiveLevelPMF_iff.mpr ⟨fun _ hl ↦ geometricLevelPMF_of_lt rate hl,
    geometricLevelPMF_add_pos lStar hrate, hasSum_geometricLevelPMF_add lStar hrate⟩

theorem levelPMFMeasure_singleton (p : ℕ → ℝ) (l : ℕ) :
    levelPMFMeasure p {l} = ENNReal.ofReal (p l) := by
  rw [levelPMFMeasure_def, withDensity_apply _ (measurableSet_singleton l),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac' l (measurable_of_countable _)]

/-- Whenever `IsPositiveLevelPMF lStar p` holds, `levelPMFMeasure p` is a probability measure. -/
theorem IsPositiveLevelPMF.isProbabilityMeasure_levelPMFMeasure {lStar : ℕ} {p : ℕ → ℝ}
    (hp : IsPositiveLevelPMF lStar p) : IsProbabilityMeasure (levelPMFMeasure p) := by
  have hp_nn : ∀ l, 0 ≤ p l := hp.nonneg; rw [isPositiveLevelPMF_iff] at hp
  have hsum0 : ∑ i ∈ Finset.range lStar, p i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hp.1 i (Finset.mem_range.mp hi)
  have hhas : HasSum p 1 := by
    rw [show (1 : ℝ) = 1 + ∑ i ∈ Finset.range lStar, p i by rw [hsum0, add_zero],
      ← hasSum_nat_add_iff lStar]
    simpa only [Nat.add_comm _ lStar] using hp.2.2
  refine ⟨?_⟩; rw [levelPMFMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hp_nn hhas.summable,
    hhas.tsum_eq, ENNReal.ofReal_one]

/-- Whenever `IsPositiveLevelPMF lStar p` holds, `multilevelMeasure p PStar PLevel` is a
probability measure. -/
theorem IsPositiveLevelPMF.isProbabilityMeasure_multilevelMeasure {U : Type*} [MeasurableSpace U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)] :
    IsProbabilityMeasure (multilevelMeasure p PStar PLevel) := by
  have _ := hp.isProbabilityMeasure_levelPMFMeasure; rw [multilevelMeasure_def]; infer_instance

/-- Exact level mass `(multilevelMeasure p PStar PLevel).real (Prod.fst ⁻¹' {lStar + k}) =
p (lStar + k)`. -/
theorem multilevelMeasure_real_preimage_fst {U : Type*} [MeasurableSpace U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    (k : ℕ) : (multilevelMeasure p PStar PLevel).real (Prod.fst ⁻¹' {lStar + k}) = p (lStar + k) :=
  by
  have hpre : (Prod.fst ⁻¹' ({lStar + k} : Set ℕ) : Set (MultilevelSampleSpace U)) =
      ({lStar + k} : Set ℕ) ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [measureReal_def, hpre, multilevelMeasure_def, Measure.prod_prod, measure_univ, mul_one,
    levelPMFMeasure_singleton, ENNReal.toReal_ofReal (hp.nonneg _)]

/-- Independence of `Prod.fst` and any measurable functional of `Prod.snd`. -/
theorem indepFun_fst_comp_snd_multilevelMeasure {U α : Type*} [MeasurableSpace U]
    [MeasurableSpace α] {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    {g : MultilevelTrajectorySpace U → α} (hg : Measurable g) :
    IndepFun Prod.fst (g ∘ Prod.snd) (multilevelMeasure p PStar PLevel) := by
  have _ := hp.isProbabilityMeasure_levelPMFMeasure
  rw [multilevelMeasure_def]; exact indepFun_prod (X := id) (Y := g) measurable_id hg

private lemma trajectory_prod_map_fst {U : Type*} [MeasurableSpace U] (PStar : Measure (ℕ → U × U))
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)] :
    (PStar.prod (Measure.infinitePi PLevel)).map Prod.fst = PStar :=
  Measure.fst_prod

private lemma trajectory_prod_map_level {U : Type*} [MeasurableSpace U]
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    (l : ℕ) : (PStar.prod (Measure.infinitePi PLevel)).map (fun w ↦ w.2 l) = PLevel l := by
  rw [show (fun w : MultilevelTrajectorySpace U ↦ w.2 l) = (fun f ↦ f l) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply l) measurable_snd]
  change ((PStar.prod (Measure.infinitePi PLevel)).snd).map (fun f ↦ f l) = PLevel l
  rw [Measure.snd_prod]; exact Measure.infinitePi_map_eval (μ := PLevel) l

/-- Joint multilevel marginal law of the base coupled trajectory `ω.2.1` is `PStar`. -/
theorem multilevelMeasure_map_base {U : Type*} [MeasurableSpace U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)] :
    (multilevelMeasure p PStar PLevel).map (fun ω ↦ ω.2.1) = PStar := by
  have _ := hp.isProbabilityMeasure_levelPMFMeasure
  rw [show (fun ω : MultilevelSampleSpace U ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_fst measurable_snd, multilevelMeasure_def]
  change (((levelPMFMeasure p).prod (PStar.prod (Measure.infinitePi PLevel))).snd).map
    Prod.fst = PStar
  rw [Measure.snd_prod, trajectory_prod_map_fst]

/-- Joint multilevel marginal law of the level-$l$ four-chain trajectory `ω.2.2 l` is
`PLevel l`. -/
theorem multilevelMeasure_map_level {U : Type*} [MeasurableSpace U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    (l : ℕ) : (multilevelMeasure p PStar PLevel).map (fun ω ↦ ω.2.2 l) = PLevel l := by
  have _ := hp.isProbabilityMeasure_levelPMFMeasure
  rw [show (fun ω : MultilevelSampleSpace U ↦ ω.2.2 l) =
      (fun w : MultilevelTrajectorySpace U ↦ w.2 l) ∘ Prod.snd from rfl]
  have hm_w : Measurable (fun w : MultilevelTrajectorySpace U ↦ w.2 l) :=
    (measurable_pi_apply l).comp measurable_snd
  rw [← Measure.map_map hm_w measurable_snd, multilevelMeasure_def]
  change (((levelPMFMeasure p).prod (PStar.prod (Measure.infinitePi PLevel))).snd).map
    (fun w : MultilevelTrajectorySpace U ↦ w.2 l) = PLevel l
  rw [Measure.snd_prod, trajectory_prod_map_level]

/-- Standard Glynn–Rhee level increment $\xi_l$ at burn-in $k$. -/
noncomputable def multilevelIncrement {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k l : ℕ)
    (ω : MultilevelSampleSpace U) : ℝ :=
  if l = lStar then glynnRheeEstimator φ k (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1
  else glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
    (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)

lemma multilevelIncrement_def {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k l : ℕ)
    (ω : MultilevelSampleSpace U) : multilevelIncrement lStar φ k l ω =
      if l = lStar then glynnRheeEstimator φ k (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1
      else glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l) := by rfl

@[simp] lemma multilevelIncrement_base {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k : ℕ)
    (ω : MultilevelSampleSpace U) : multilevelIncrement lStar φ k lStar ω =
      glynnRheeEstimator φ k (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 := by
  simp [multilevelIncrement_def]

@[simp] lemma multilevelIncrement_of_ne {U : Type*} {lStar l : ℕ} (hl : l ≠ lStar) (φ : U → ℝ)
    (k : ℕ) (ω : MultilevelSampleSpace U) : multilevelIncrement lStar φ k l ω =
      glynnRheeIncrementEstimator φ k (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l) := by
  simp [multilevelIncrement_def, hl]

/-- Time-averaged Glynn–Rhee level increment $\xi_{T,l}$ over window $[k, m]$. -/
noncomputable def multilevelTimeAvgIncrement {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k m l : ℕ)
    (ω : MultilevelSampleSpace U) : ℝ :=
  if l = lStar then glynnRheeTimeAvgEstimator φ k m (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1
  else glynnRheeTimeAvgIncrementEstimator φ k m (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
    (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)

lemma multilevelTimeAvgIncrement_def {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k m l : ℕ)
    (ω : MultilevelSampleSpace U) : multilevelTimeAvgIncrement lStar φ k m l ω =
      if l = lStar then
        glynnRheeTimeAvgEstimator φ k m (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1
      else glynnRheeTimeAvgIncrementEstimator φ k m (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l) := by rfl

@[simp] lemma multilevelTimeAvgIncrement_base {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k m : ℕ)
    (ω : MultilevelSampleSpace U) : multilevelTimeAvgIncrement lStar φ k m lStar ω =
      glynnRheeTimeAvgEstimator φ k m (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 := by
  simp [multilevelTimeAvgIncrement_def]

@[simp] lemma multilevelTimeAvgIncrement_of_ne {U : Type*} {lStar l : ℕ} (hl : l ≠ lStar)
    (φ : U → ℝ) (k m : ℕ) (ω : MultilevelSampleSpace U) :
    multilevelTimeAvgIncrement lStar φ k m l ω =
      glynnRheeTimeAvgIncrementEstimator φ k m (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l) := by
  simp [multilevelTimeAvgIncrement_def, hl]

@[simp] theorem multilevelTimeAvgIncrement_self {U : Type*} (lStar : ℕ) (φ : U → ℝ) (k : ℕ) :
    multilevelTimeAvgIncrement lStar φ k k = multilevelIncrement lStar φ k := by
  ext l ω; by_cases hl : l = lStar
  · rw [hl]; simp [glynnRheeTimeAvgEstimator_self]
  · simp [hl, glynnRheeTimeAvgIncrementEstimator_self]

/-- Single-term unbiased estimator $\widehat{\pi(\varphi)}_{S,k}$. -/
noncomputable def singleTermEstimator {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k : ℕ) :
    MultilevelSampleSpace U → ℝ :=
  rheeGlynnSingleTerm lStar p Prod.fst (multilevelIncrement lStar φ k)

lemma singleTermEstimator_def {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k : ℕ) :
    singleTermEstimator lStar p φ k =
      rheeGlynnSingleTerm lStar p Prod.fst (multilevelIncrement lStar φ k) := by rfl

@[simp] lemma singleTermEstimator_apply {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k : ℕ)
    (ω : MultilevelSampleSpace U) : singleTermEstimator lStar p φ k ω =
      rheeGlynnSingleTerm lStar p Prod.fst (multilevelIncrement lStar φ k) ω := by rfl

/-- Time-averaged single-term unbiased estimator $\widehat{\pi(\varphi)}_{S,T,k,m}$. -/
noncomputable def timeAvgSingleTermEstimator {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k m : ℕ) : MultilevelSampleSpace U → ℝ :=
  rheeGlynnSingleTerm lStar p Prod.fst (multilevelTimeAvgIncrement lStar φ k m)

lemma timeAvgSingleTermEstimator_def {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k m : ℕ) :
    timeAvgSingleTermEstimator lStar p φ k m =
      rheeGlynnSingleTerm lStar p Prod.fst (multilevelTimeAvgIncrement lStar φ k m) := by rfl

@[simp] lemma timeAvgSingleTermEstimator_apply {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k m : ℕ) (ω : MultilevelSampleSpace U) : timeAvgSingleTermEstimator lStar p φ k m ω =
      rheeGlynnSingleTerm lStar p Prod.fst (multilevelTimeAvgIncrement lStar φ k m) ω := by rfl

/-- When $m = k$, `timeAvgSingleTermEstimator` recovers `singleTermEstimator`. -/
@[simp] theorem timeAvgSingleTermEstimator_self {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k : ℕ) : timeAvgSingleTermEstimator lStar p φ k k = singleTermEstimator lStar p φ k := by
  rw [timeAvgSingleTermEstimator_def, multilevelTimeAvgIncrement_self, singleTermEstimator_def]

/-- Sample-mean estimator $(\widehat{\pi(\varphi)}_{S,k})_{\mathrm{avg}}$ across $M$
replicates. -/
noncomputable def avgSingleTermEstimator {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k M : ℕ) (ω : ℕ → MultilevelSampleSpace U) : ℝ :=
  mcSampleMean M (fun j ↦ singleTermEstimator lStar p φ k (ω j))

lemma avgSingleTermEstimator_def {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k M : ℕ) :
    avgSingleTermEstimator lStar p φ k M =
      fun ω ↦ mcSampleMean M (fun j ↦ singleTermEstimator lStar p φ k (ω j)) := by rfl

@[simp] lemma avgSingleTermEstimator_apply {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k M : ℕ) (ω : ℕ → MultilevelSampleSpace U) : avgSingleTermEstimator lStar p φ k M ω =
      mcSampleMean M (fun j ↦ singleTermEstimator lStar p φ k (ω j)) := by rfl

/-- Sample-mean time-averaged estimator $(\widehat{\pi(\varphi)}_{S,T,k,m})_{\mathrm{avg}}$. -/
noncomputable def avgTimeAvgEstimator {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k m M : ℕ) (ω : ℕ → MultilevelSampleSpace U) : ℝ :=
  mcSampleMean M (fun j ↦ timeAvgSingleTermEstimator lStar p φ k m (ω j))

lemma avgTimeAvgEstimator_def {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ) (k m M : ℕ) :
    avgTimeAvgEstimator lStar p φ k m M =
      fun ω ↦ mcSampleMean M (fun j ↦ timeAvgSingleTermEstimator lStar p φ k m (ω j)) := by rfl

@[simp] lemma avgTimeAvgEstimator_apply {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k m M : ℕ) (ω : ℕ → MultilevelSampleSpace U) : avgTimeAvgEstimator lStar p φ k m M ω =
      mcSampleMean M (fun j ↦ timeAvgSingleTermEstimator lStar p φ k m (ω j)) := by rfl

@[simp] theorem avgTimeAvgEstimator_self {U : Type*} (lStar : ℕ) (p : ℕ → ℝ) (φ : U → ℝ)
    (k M : ℕ) : avgTimeAvgEstimator lStar p φ k k M = avgSingleTermEstimator lStar p φ k M := by
  ext ω; simp

private lemma measurable_base_coords {U : Type*} [MeasurableSpace U] (n : ℕ) :
    Measurable (fun w : ℕ → U × U ↦ (w n).1) ∧
      Measurable (fun w : ℕ → U × U ↦ (w n).2) :=
  ⟨measurable_fst.comp (measurable_pi_apply n), measurable_snd.comp (measurable_pi_apply n)⟩

private lemma measurable_four_coords {U : Type*} [MeasurableSpace U] (n : ℕ) :
    Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).1.1) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).1.2) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).2.1) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).2.2) :=
  ⟨measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)),
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n)),
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n)),
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))⟩

theorem measurable_multilevelTimeAvgIncrement {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    (lStar : ℕ) {φ : U → ℝ} (hφ : Measurable φ) (k m l : ℕ) :
    Measurable (multilevelTimeAvgIncrement lStar φ k m l) := by
  by_cases hl : l = lStar
  · rw [hl]
    have hm_est := measurable_glynnRheeTimeAvgEstimator (φ := φ) (k := k) (m := m)
      (fun n ↦ hφ.comp (measurable_base_coords n).1)
      (fun n ↦ hφ.comp (measurable_base_coords n).2)
      (measurable_coupledMeetingTime (fun n ↦ (measurable_base_coords n).1)
        (fun n ↦ (measurable_base_coords n).2))
    exact (by ext ω; simp : multilevelTimeAvgIncrement lStar φ k m lStar =
      glynnRheeTimeAvgEstimator φ k m (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ∘
        (Prod.fst ∘ Prod.snd)) ▸ hm_est.comp (measurable_fst.comp measurable_snd)
  · have hmF := measurable_glynnRheeTimeAvgEstimator (φ := φ) (k := k) (m := m)
      (fun n ↦ hφ.comp (measurable_four_coords n).1)
      (fun n ↦ hφ.comp (measurable_four_coords n).2.1)
      (measurable_coupledMeetingTime (fun n ↦ (measurable_four_coords n).1)
        (fun n ↦ (measurable_four_coords n).2.1))
    have hmC := measurable_glynnRheeTimeAvgEstimator (φ := φ) (k := k) (m := m)
      (fun n ↦ hφ.comp (measurable_four_coords n).2.2.1)
      (fun n ↦ hφ.comp (measurable_four_coords n).2.2.2)
      (measurable_coupledMeetingTime (fun n ↦ (measurable_four_coords n).2.2.1)
        (fun n ↦ (measurable_four_coords n).2.2.2))
    have hm_inc : Measurable (glynnRheeTimeAvgIncrementEstimator φ k m
        (fun n (w : ℕ → (U × U) × (U × U)) ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2)) := by
      rw [funext (glynnRheeTimeAvgIncrementEstimator_def φ k m _ _ _ _)]; exact hmF.sub hmC
    exact (by ext ω; simp [hl] : multilevelTimeAvgIncrement lStar φ k m l =
      glynnRheeTimeAvgIncrementEstimator φ k m (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2)
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) ∘
        ((fun f : ℕ → ℕ → (U × U) × (U × U) ↦ f l) ∘ Prod.snd ∘ Prod.snd)) ▸
      hm_inc.comp ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))

theorem indepFun_fst_multilevelTimeAvgIncrement {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    {φ : U → ℝ} (hφ : Measurable φ) (k m l : ℕ) :
    IndepFun Prod.fst (multilevelTimeAvgIncrement lStar φ k m l)
      (multilevelMeasure p PStar PLevel) := by
  have hg_eq : multilevelTimeAvgIncrement lStar φ k m l =
      (fun tr ↦ multilevelTimeAvgIncrement lStar φ k m l (0, tr)) ∘ Prod.snd := by
    ext ⟨_, tr⟩; simp [multilevelTimeAvgIncrement_def]
  rw [hg_eq]; exact indepFun_fst_comp_snd_multilevelMeasure hp PStar PLevel
    ((measurable_multilevelTimeAvgIncrement lStar hφ k m l).comp
      (measurable_const.prodMk measurable_id))

end MultilevelSpaceAndEstimators

/-! ### 2. Increment Unbiasedness and Quantitative $L^2$ Discretization Rate -/

section MarginalErgodicity

variable {U : Type*} [MeasurableSpace U]

/-- Under `AssumptionA1`, $(\nu_s K_s^n)(\varphi) \to \pi_s(\varphi)$ whenever $\nu_s(\mathscr{V})
< \infty$ and $\varphi \in \mathcal{B}_b(\mathsf{U})$. -/
theorem AssumptionA1.tendsto_measureEval_pow_comp {lStar : ℕ} {K : ℕ → Kernel U U}
    [∀ s, IsMarkovKernel (K s)] {π_lvl : ℕ → Measure U} {V : U → ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) {s : ℕ} (hs : lStar ≤ s)
    {ν_s : Measure U} [IsProbabilityMeasure ν_s] (hν_int : Integrable V ν_s)
    {φ : U → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun n : ℕ ↦ measureEval ((K s ^ n : Kernel U U) ∘ₘ ν_s) φ)
      atTop (𝓝 (measureEval (π_lvl s) φ)) := by
  rcases hA1.ergodic with ⟨ρ, C, hρ0, hρ1, _, herg⟩
  obtain ⟨hφ_lyap, _⟩ := hφ.memLyapunovWeighted_and_norm_le hA1.isLyapunov
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n : ℕ ↦ ?_) (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
      (tendsto_add_atTop_nat 1)).const_mul (C * lyapunovNorm V φ * ∫ u, V u ∂ν_s))
  have hcomp := measureEval_measureKernelComp ν_s (K s ^ (n + 1)) hφ
  have hk_int := (isBoundedMeasurable_kernelEval (K s ^ (n + 1)) hφ).integrable ν_s
  rw [measureKernelComp_eq_bind] at hcomp
  rw [Real.norm_eq_abs, hcomp, measureEval_apply,
    show measureEval (π_lvl s) φ = ∫ _, measureEval (π_lvl s) φ ∂ν_s by simp,
    ← integral_sub hk_int (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ u, |kernelEval (K s ^ (n + 1)) φ u - measureEval (π_lvl s) φ| ∂ν_s
      ≤ ∫ u, (C * lyapunovNorm V φ * ρ ^ (n + 1)) * V u ∂ν_s :=
        integral_mono (hk_int.sub (integrable_const _)).abs (hν_int.const_mul _) fun u ↦
          (div_le_iff₀ (hA1.isLyapunov.pos u)).mp (herg (n + 1) (by omega) s hs u φ hφ_lyap)
    _ = (C * lyapunovNorm V φ * ∫ u, V u ∂ν_s) * ρ ^ (n + 1) := by rw [integral_const_mul]; ring

/-- Under `AssumptionA4`, $\pi_l(\varphi) \to \pi(\varphi)$ for $\varphi \in \mathcal{B}_b$. -/
theorem AssumptionA4.tendsto_measureEval_π_lvl {lStar : ℕ} {K : ℕ → Kernel U U}
    {π_lvl : ℕ → Measure U} {π : Measure U} {β₁ : ℝ}
    (hA4 : AssumptionA4 lStar K π_lvl π β₁) {φ : U → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun l : ℕ ↦ measureEval (π_lvl l) φ) atTop (𝓝 (measureEval π φ)) := by
  rcases hA4.weak_error with ⟨C₄, _, hbias, _⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat lStar]
  have hpow : Tendsto (fun l : ℕ ↦ (((2 : ℝ)⁻¹) ^ β₁) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hA4.β₁_pos)
  have hlim : Tendsto (fun r : ℕ ↦ C₄ * supNorm φ * dyadicStep (r + lStar) ^ β₁) atTop (𝓝 0) := by
    have heq : (fun r : ℕ ↦ C₄ * supNorm φ * dyadicStep (r + lStar) ^ β₁) =
        fun r : ℕ ↦ C₄ * supNorm φ * (((2 : ℝ)⁻¹) ^ β₁) ^ (r + lStar) := by
      ext r; rw [dyadicStep_def, ← inv_pow, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (r + lStar),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (((2 : ℝ)⁻¹) ^ β₁) (r + lStar),
        ← Real.rpow_mul (by norm_num), mul_comm β₁]
    rw [heq]; simpa using (hpow.comp (tendsto_add_atTop_nat lStar)).const_mul (C₄ * supNorm φ)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun r ↦ by rw [Real.norm_eq_abs]; exact hbias (r + lStar) (by omega) φ hφ) hlim

private lemma integrable_and_integral_pullback {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {π_map : Ω₁ → Ω₂}
    (hπ : Measurable π_map) (hmap : μ₁.map π_map = μ₂) {f : Ω₂ → ℝ} (hf : Integrable f μ₂) :
    Integrable (fun ω ↦ f (π_map ω)) μ₁ ∧ ∫ ω, f (π_map ω) ∂μ₁ = ∫ w, f w ∂μ₂ := by
  have hf_map : Integrable f (μ₁.map π_map) := hmap.symm ▸ hf
  exact ⟨(integrable_map_measure hf_map.aestronglyMeasurable hπ.aemeasurable).mp hf_map,
    by rw [← hmap, integral_map hπ.aemeasurable hf_map.aestronglyMeasurable]⟩

private lemma memLp_two_and_integrals_pullback {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {π_map : Ω₁ → Ω₂} (hπ : Measurable π_map) (hmap : μ₁.map π_map = μ₂) {g : Ω₂ → ℝ}
    (hg : MemLp g 2 μ₂) : MemLp (g ∘ π_map) 2 μ₁ ∧
      (∫ ω, g (π_map ω) ∂μ₁ = ∫ w, g w ∂μ₂) ∧
      (∫ ω, (g (π_map ω)) ^ 2 ∂μ₁ = ∫ w, (g w) ^ 2 ∂μ₂) := by
  have hg_map : MemLp g 2 (μ₁.map π_map) := hmap.symm ▸ hg
  exact ⟨(memLp_map_measure_iff hg_map.aestronglyMeasurable hπ.aemeasurable).mp hg_map,
    (integrable_and_integral_pullback hπ hmap (hg.integrable one_le_two)).2,
    (integrable_and_integral_pullback (f := fun w ↦ (g w) ^ 2) hπ hmap hg.integrable_sq).2⟩

private lemma dirac_lyapunov_mom_bound {V : U → ℝ} (hV : IsLyapunovFun V) (u₀ u₁ : U)
    (lStar : ℕ) : ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s →
      Integrable V (Measure.dirac (if s = lStar then u₀ else u₁)) ∧
      ∫ u, V u ∂(Measure.dirac (if s = lStar then u₀ else u₁)) ≤ M₀ := by
  have hmV : Measurable V := (isLyapunovFun_iff.mp hV).1
  refine ⟨max (V u₀) (V u₁), fun s _ ↦ ?_⟩
  let x : U := if s = lStar then u₀ else u₁
  have hint : Integrable V (Measure.dirac x) := by
    rw [← Measure.map_dirac' (f := fun _ : Unit ↦ x) measurable_const (),
      integrable_map_measure hmV.aestronglyMeasurable measurable_const.aemeasurable]
    exact integrable_const (V x)
  have heval : ∫ u, V u ∂(Measure.dirac x) = V x := by
    rw [← Measure.map_dirac' (f := fun _ : Unit ↦ x) measurable_const (),
      integral_map measurable_const.aemeasurable hmV.aestronglyMeasurable]; simp
  refine ⟨hint, heval.trans_le ?_⟩
  dsimp only [x]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

end MarginalErgodicity

section CoupledMultilevelResults

variable {U : Type*} [MeasurableSpace U] [MeasurableEq U] {lStar : ℕ}
  {K : ℕ → Kernel U U} [∀ s, IsMarkovKernel (K s)] {π_lvl : ℕ → Measure U} {π : Measure U}
  {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)]
  {νCheck : ℕ → Measure (U × U)} [∀ s, IsProbabilityMeasure (νCheck s)]
  {KCheck : ℕ → Kernel (U × U) (U × U)} [∀ s, IsMarkovKernel (KCheck s)]
  {νCheckPair : ℕ → Measure ((U × U) × (U × U))} [∀ l, IsProbabilityMeasure (νCheckPair l)]
  {KBar : ℕ → Kernel (U × U) (U × U)} [∀ l, IsMarkovKernel (KBar l)]
  {KCheckPair : ℕ → Kernel ((U × U) × (U × U)) ((U × U) × (U × U))}
  [∀ l, IsMarkovKernel (KCheckPair l)]
  {PStar : Measure (ℕ → U × U)}
  {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
  {dtilde : U → U → ℝ} {V : U → ℝ} {β₁ β₂ ε : ℝ}

private lemma isFaithfulPair_of_map_traj {P : Measure (ℕ → (U × U) × (U × U))}
    {proj : (U × U) × (U × U) → U × U} (hproj : Measurable proj)
    {ρ : Measure (U × U)} [SFinite ρ] {KCh : Kernel (U × U) (U × U)} [IsMarkovKernel KCh]
    (hmap : P.map (fun ω n ↦ proj (ω n)) = markovChainLaw ρ KCh)
    (hdiag : ∀ u : U, KCh (u, u) {p | p.1 ≠ p.2} = 0) :
    IsFaithfulPair (fun n ω ↦ (proj (ω n)).1) (fun n ω ↦ (proj (ω n)).2) P := by
  have hm_traj : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ fun n ↦ proj (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ hproj.comp (measurable_pi_apply n)
  have hfaith_Q := isFaithfulPair_markovChainLaw_of_offDiag_eq_zero ρ hdiag
  rw [isFaithfulPair_iff] at hfaith_Q ⊢; rw [← hmap] at hfaith_Q
  refine (ae_of_ae_map hm_traj.aemeasurable hfaith_Q).mono fun ω hω n hn ↦ hω n ?_
  have hτ : coupledMeetingTime (fun m w ↦ (w m).1) (fun m w ↦ (w m).2) (fun m ↦ proj (ω m)) =
      coupledMeetingTime (fun m ω' ↦ (proj (ω' m)).1) (fun m ω' ↦ (proj (ω' m)).2) ω := by
    rw [coupledMeetingTime_def, coupledMeetingTime_def]
  exact hτ ▸ hn

omit [MeasurableEq U] in
private lemma lip_rpow_integrable_and_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : IsMetricOn dtilde) {φ : U → ℝ} (hφ_m : Measurable φ) (hφ_lip : IsLipschitz dtilde φ)
    {M : ℝ} (hε : 0 < ε) {A B : Ω → U} (hA : Measurable A) (hB : Measurable B)
    (hd_int : Integrable (fun w ↦ dtilde (A w) (B w) ^ (2 + ε)) P)
    (hd_le : ∫ w, dtilde (A w) (B w) ^ (2 + ε) ∂P ≤ M) :
    Integrable (fun w ↦ |φ (A w) - φ (B w)| ^ (2 + ε)) P ∧
      ∫ w, |φ (A w) - φ (B w)| ^ (2 + ε) ∂P ≤ (lipSeminorm dtilde φ) ^ (2 + ε) * M := by
  let L_φ := lipSeminorm dtilde φ
  have hL_nn : 0 ≤ L_φ := lipSeminorm_nonneg dtilde φ
  have hm : Measurable (fun w ↦ |φ (A w) - φ (B w)| ^ (2 + ε)) :=
    (continuous_abs.measurable.comp ((hφ_m.comp hA).sub (hφ_m.comp hB))).pow_const (2 + ε)
  have hpt : ∀ w, |φ (A w) - φ (B w)| ^ (2 + ε) ≤ L_φ ^ (2 + ε) * dtilde (A w) (B w) ^ (2 + ε) :=
    fun w ↦ (Real.rpow_le_rpow (abs_nonneg _)
      (hφ_lip.abs_sub_le_lipSeminorm hd (A w) (B w)) (by linarith)).trans_eq
      (Real.mul_rpow hL_nn (hd.nonneg _ _))
  have hint : Integrable (fun w ↦ |φ (A w) - φ (B w)| ^ (2 + ε)) P :=
    (hd_int.const_mul (L_φ ^ (2 + ε))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt w)
  refine ⟨hint, (integral_mono hint (hd_int.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg hL_nn _)

omit [MeasurableEq U] in
private lemma conv_and_lag_of_marginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ} (hs : lStar ≤ s) (hA1 : AssumptionA1 lStar K π_lvl V)
    (hν_s : Integrable V (ν s)) {φ : U → ℝ} (hφ : IsBoundedMeasurable φ)
    {X Y : ℕ → Ω → U} (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hXmap : ∀ n, P.map (X n) = (K s ^ (n + 1) : Kernel U U) ∘ₘ (ν s))
    (hYmap : ∀ n, P.map (Y n) = (K s ^ n : Kernel U U) ∘ₘ (ν s)) :
    Tendsto (fun n ↦ ∫ w, φ (X n w) ∂P) atTop (𝓝 (measureEval (π_lvl s) φ)) ∧
      (∀ n, 1 ≤ n → ∫ w, φ (Y n w) ∂P = ∫ w, φ (X (n - 1) w) ∂P) :=
  ⟨((hA1.tendsto_measureEval_pow_comp hs hν_s hφ).comp (tendsto_add_atTop_nat 1)).congr fun n ↦
    by rw [Function.comp_apply, measureEval_apply,
      (integrable_and_integral_pullback (hXm n) (hXmap n) (hφ.integrable _)).2],
  fun n hn ↦ by
    rw [(integrable_and_integral_pullback (hYm n) (hYmap n) (hφ.integrable _)).2,
      (integrable_and_integral_pullback (hXm (n - 1)) (hXmap (n - 1)) (hφ.integrable _)).2,
      show n - 1 + 1 = n by omega]⟩

/-- **Telescoping unbiasedness and quantitative $\mathcal{O}(\Delta_l^{2\beta})$ second-moment
rate** for `multilevelTimeAvgIncrement` ($k \le m$) under `AssumptionA1`–`AssumptionA4` and
`AssumptionA5Cross`. -/
theorem multilevelTimeAvgIncrement_telescoping_and_secondMoment
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    {φ : U → ℝ} (hφ : IsBoundedLipschitz dtilde φ) {k m : ℕ} (hk : k ≤ m) :
    ∃ C_inc > 0,
      Tendsto (fun l : ℕ ↦ measureEval (π_lvl l) φ) atTop (𝓝 (measureEval π φ)) ∧
      (∀ p : ℕ → ℝ, IsPositiveLevelPMF lStar p →
        let μ := multilevelMeasure p PStar PLevel
        ∫ ω, multilevelTimeAvgIncrement lStar φ k m lStar ω ∂μ = measureEval (π_lvl lStar) φ ∧
        (∀ r : ℕ, ∫ ω, multilevelTimeAvgIncrement lStar φ k m (lStar + r + 1) ω ∂μ =
          measureEval (π_lvl (lStar + r + 1)) φ - measureEval (π_lvl (lStar + r)) φ) ∧
        (∀ r : ℕ, MemLp (multilevelTimeAvgIncrement lStar φ k m (lStar + r)) 2 μ ∧
          ∫ ω, (multilevelTimeAvgIncrement lStar φ k m (lStar + r) ω) ^ 2 ∂μ ≤
            C_inc * ((2 : ℝ) ^ (-(lStar + r : ℤ))) ^ (2 * min β₁ (β₂ / 2)))) := by
  have _ : IsProbabilityMeasure PStar := by rw [hPStar]; infer_instance
  obtain ⟨hφ_bdd, hφ_lip⟩ := isBoundedLipschitz_iff.mp hφ
  rcases hν_mom with ⟨M₀, hM₀⟩
  rcases hA2.geom_tails with ⟨C_star, ρ_star, hC_star, hρ_star0, hρ_star1, htail_star, _⟩
  obtain ⟨C_τ, ρ_τ, hC_τ, hρ_τ0, hρ_τ1, htails⟩ :=
    hA2.unconditional_fine_and_coarse_tails hPStar hPLevel hνPair hKBar hKCheckPair
  have hmarg : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω n).1.1) = (K l ^ (n + 1) : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).1.2) = (K l ^ n : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.1) = (K (l - 1) ^ (n + 1) : Kernel U U) ∘ₘ (ν (l - 1)) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.2) = (K (l - 1) ^ n : Kernel U U) ∘ₘ (ν (l - 1)) := by
    intro l n hl; rw [hPLevel l hl]
    exact ⟨markovChainLaw_fourChainLaggedInit_map_fst_fst (hνPair l hl) (hν l (by omega))
        (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).fst_eq) (hKCheck l (by omega)) n,
      markovChainLaw_fourChainLaggedInit_map_fst_snd (hνPair l hl) (hν l (by omega))
        (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).fst_eq) (hKCheck l (by omega)) n,
      markovChainLaw_fourChainLaggedInit_map_snd_fst (hνPair l hl) (hν (l - 1) (by omega))
        (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).snd_eq) (hKCheck (l - 1) (by omega)) n,
      markovChainLaw_fourChainLaggedInit_map_snd_snd (hνPair l hl) (hν (l - 1) (by omega))
        (hKBar l hl) (fun z ↦ (hKCheckPair l hl z).snd_eq) (hKCheck (l - 1) (by omega)) n⟩
  obtain ⟨C_app, hC_app, happ⟩ := appendix_lemma_of_assumptionA5Cross
    hA1 hA3.isMetric hA5 hmarg ⟨M₀, hM₀⟩
  let X0 : ℕ → (ℕ → U × U) → U := fun n w ↦ (w n).1
  let Y0 : ℕ → (ℕ → U × U) → U := fun n w ↦ (w n).2
  have hτ0 := measurable_coupledMeetingTime
    (fun n ↦ (measurable_base_coords (U := U) n).1)
    (fun n ↦ (measurable_base_coords (U := U) n).2)
  have hfaith0 : IsFaithfulPair X0 Y0 PStar := by
    rw [hPStar]
    exact isFaithfulPair_markovChainLaw_of_offDiag_eq_zero _ (hKCheck_diag lStar le_rfl)
  obtain ⟨hconv0, hlag0⟩ := conv_and_lag_of_marginals le_rfl hA1 (hM₀ lStar le_rfl).1 hφ_bdd
    (fun n ↦ (measurable_base_coords (U := U) n).1)
    (fun n ↦ (measurable_base_coords (U := U) n).2)
    (fun n ↦ hPStar ▸ markovChainLaw_laggedCoupledInit_map_fst
      (hν lStar le_rfl) (hKCheck lStar le_rfl) n)
    (fun n ↦ hPStar ▸ markovChainLaw_laggedCoupledInit_map_snd
      (hν lStar le_rfl) (hKCheck lStar le_rfl) n)
  have hφX0 : ∀ n, AEStronglyMeasurable (fun w ↦ φ (X0 n w)) PStar :=
    fun n ↦ (hφ_bdd.measurable.comp (measurable_base_coords (U := U) n).1).aestronglyMeasurable
  have hφY0 : ∀ n, AEStronglyMeasurable (fun w ↦ φ (Y0 n w)) PStar :=
    fun n ↦ (hφ_bdd.measurable.comp (measurable_base_coords (U := U) n).2).aestronglyMeasurable
  have hbase_mem := memLp_glynnRheeTimeAvgEstimator hk hφX0 hφY0 hτ0 hfaith0
    hφ_bdd.abs_le_supNorm hC_star.le hρ_star0.le hρ_star1 htail_star
  have hbase_exp := integral_glynnRheeTimeAvgEstimator_eq hk hφX0 hφY0 hτ0 hfaith0
    hφ_bdd.abs_le_supNorm hC_star.le hρ_star0.le hρ_star1 htail_star hlag0 hconv0
  have hbase_sq := integral_sq_glynnRheeTimeAvgEstimator_le hk hφX0 hφY0 hτ0 hfaith0
    hφ_bdd.abs_le_supNorm hC_star.le hρ_star0.le hρ_star1 htail_star
  let XF : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).1.1
  let YF : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).1.2
  let XC : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).2.1
  let YC : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).2.2
  have hτF := measurable_coupledMeetingTime
    (fun n ↦ (measurable_four_coords (U := U) n).1)
    (fun n ↦ (measurable_four_coords (U := U) n).2.1)
  have hτC := measurable_coupledMeetingTime
    (fun n ↦ (measurable_four_coords (U := U) n).2.2.1)
    (fun n ↦ (measurable_four_coords (U := U) n).2.2.2)
  let C_d : ℝ := (lipSeminorm dtilde φ) ^ (2 + ε) * C_app
  have hC_d_nn : 0 ≤ C_d :=
    mul_nonneg (Real.rpow_nonneg (lipSeminorm_nonneg dtilde φ) _) hC_app.le
  let K_ta : ℝ := glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ_τ C_d
  let β : ℝ := min β₁ (β₂ / 2)
  let B0 : ℝ := glynnRheeSecondMomentBound (supNorm φ) C_star ρ_star k
  let C_inc : ℝ := max 1 (max (B0 / (dyadicStep lStar) ^ (2 * β)) K_ta)
  have hlvl_all : ∀ l, lStar + 1 ≤ l →
      MemLp (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC) 2 (PLevel l) ∧
      (∫ w, glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC w ∂(PLevel l) =
        measureEval (π_lvl l) φ - measureEval (π_lvl (l - 1)) φ) ∧
      (∫ w, (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC w) ^ 2 ∂(PLevel l) ≤
        K_ta * (dyadicStep l) ^ (2 * β)) := fun l hl ↦ by
    have hfaithF := isFaithfulPair_of_map_traj (P := PLevel l) measurable_fst
      (by rw [hPLevel l hl]; exact markovChainLaw_fourChain_map_fst _ (KCheckPair l) (KCheck l)
            (fun z ↦ (hKCheckPair l hl z).fst_eq))
      (hKCheck_diag l (by omega))
    have hfaithC := isFaithfulPair_of_map_traj (P := PLevel l) measurable_snd
      (by rw [hPLevel l hl]
          exact markovChainLaw_fourChain_map_snd _ (KCheckPair l) (KCheck (l - 1))
            fun z ↦ (hKCheckPair l hl z).snd_eq) (hKCheck_diag (l - 1) (by omega))
    have htailF : ∀ n : ℕ, 1 ≤ n →
        (PLevel l).real {w | (n : ℕ∞) < coupledMeetingTime XF YF w} ≤ C_τ * ρ_τ ^ n :=
      fun n hn ↦ (htails l n hl hn).1
    have htailC : ∀ n : ℕ, 1 ≤ n →
        (PLevel l).real {w | (n : ℕ∞) < coupledMeetingTime XC YC w} ≤ C_τ * ρ_τ ^ n :=
      fun n hn ↦ (htails l n hl hn).2.1
    obtain ⟨hconvF, hlagF⟩ := conv_and_lag_of_marginals (by omega) hA1 (hM₀ l (by omega)).1
      hφ_bdd (fun n ↦ (measurable_four_coords n).1) (fun n ↦ (measurable_four_coords n).2.1)
      (fun n ↦ (hmarg l n hl).1) (fun n ↦ (hmarg l n hl).2.1)
    obtain ⟨hconvC, hlagC⟩ := conv_and_lag_of_marginals (by omega) hA1 (hM₀ (l - 1) (by omega)).1
      hφ_bdd (fun n ↦ (measurable_four_coords n).2.2.1) (fun n ↦ (measurable_four_coords n).2.2.2)
      (fun n ↦ (hmarg l n hl).2.2.1) (fun n ↦ (hmarg l n hl).2.2.2)
    have hφXF := fun n ↦
      (hφ_bdd.measurable.comp (measurable_four_coords n).1).aestronglyMeasurable (μ := PLevel l)
    have hφYF := fun n ↦
      (hφ_bdd.measurable.comp (measurable_four_coords n).2.1).aestronglyMeasurable (μ := PLevel l)
    have hφXC := fun n ↦
      (hφ_bdd.measurable.comp (measurable_four_coords n).2.2.1).aestronglyMeasurable (μ := PLevel l)
    have hφYC := fun n ↦
      (hφ_bdd.measurable.comp (measurable_four_coords n).2.2.2).aestronglyMeasurable (μ := PLevel l)
    have hexp_inc : ∫ w, glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC w ∂(PLevel l) =
        measureEval (π_lvl l) φ - measureEval (π_lvl (l - 1)) φ := by
      rw [funext (glynnRheeTimeAvgIncrementEstimator_def φ k m XF YF XC YC),
        integral_sub (integrable_glynnRheeTimeAvgEstimator hk hφXF hφYF hτF hfaithF
          hφ_bdd.abs_le_supNorm hC_τ.le hρ_τ0.le hρ_τ1 htailF)
          (integrable_glynnRheeTimeAvgEstimator hk hφXC hφYC hτC hfaithC
          hφ_bdd.abs_le_supNorm hC_τ.le hρ_τ0.le hρ_τ1 htailC),
        integral_glynnRheeTimeAvgEstimator_eq hk hφXF hφYF hτF hfaithF hφ_bdd.abs_le_supNorm
          hC_τ.le hρ_τ0.le hρ_τ1 htailF hlagF hconvF,
        integral_glynnRheeTimeAvgEstimator_eq hk hφXC hφYC hτC hfaithC hφ_bdd.abs_le_supNorm
          hC_τ.le hρ_τ0.le hρ_τ1 htailC hlagC hconvC]
    let δ : ℝ := dyadicStep l ^ (β₂ / 2)
    have hδ_pow : δ ^ (2 + ε) = dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
      rw [← Real.rpow_mul (dyadicStep_pos l).le,
        show (β₂ / 2) * (2 + ε) = β₂ * (1 + ε / 2) by ring]
    have hX_mom : ∀ n, Integrable (fun w ↦ |φ (XF n w) - φ (XC n w)| ^ (2 + ε)) (PLevel l) ∧
        ∫ w, |φ (XF n w) - φ (XC n w)| ^ (2 + ε) ∂(PLevel l) ≤ C_d * (n + 1 : ℝ) * δ ^ (2 + ε) :=
      fun n ↦ by
        obtain ⟨_, hdX_i, _, hmax⟩ := happ l n hl
        obtain ⟨hi, hle⟩ := lip_rpow_integrable_and_le hA3.isMetric hφ_bdd.measurable hφ_lip
          hA5.ε_pos (measurable_four_coords n).1 (measurable_four_coords n).2.2.1
          hdX_i ((le_max_left _ _).trans hmax)
        exact ⟨hi, hle.trans_eq (by dsimp only [C_d]; rw [hδ_pow]; ring)⟩
    have hY_mom : ∀ n, Integrable (fun w ↦ |φ (YF n w) - φ (YC n w)| ^ (2 + ε)) (PLevel l) ∧
        ∫ w, |φ (YF n w) - φ (YC n w)| ^ (2 + ε) ∂(PLevel l) ≤ C_d * (n + 1 : ℝ) * δ ^ (2 + ε) :=
      fun n ↦ by
        obtain ⟨_, _, hdY_i, hmax⟩ := happ l n hl
        obtain ⟨hi, hle⟩ := lip_rpow_integrable_and_le hA3.isMetric hφ_bdd.measurable hφ_lip
          hA5.ε_pos (measurable_four_coords n).2.1 (measurable_four_coords n).2.2.2
          hdY_i ((le_max_right _ _).trans hmax)
        exact ⟨hi, hle.trans_eq (by dsimp only [C_d]; rw [hδ_pow]; ring)⟩
    have hδ_sq_le : δ ^ 2 ≤ (dyadicStep l) ^ (2 * β) := by
      rw [← Real.rpow_natCast δ 2, Nat.cast_ofNat, ← Real.rpow_mul (dyadicStep_pos l).le,
        div_mul_cancel₀ _ two_ne_zero]
      exact Real.rpow_le_rpow_of_exponent_ge (dyadicStep_pos l) (dyadicStep_le_one l)
        (by linarith [min_le_right β₁ (β₂ / 2)])
    exact ⟨memLp_glynnRheeTimeAvgIncrementEstimator hk hφXF hφYF hφXC hφYC hτF hτC hfaithF
        hfaithC hA5.ε_pos hC_τ.le hρ_τ0.le hρ_τ1 hC_d_nn (Real.rpow_nonneg (dyadicStep_pos l).le _)
        htailF htailC (fun n ↦ (hX_mom n).1) (fun n ↦ (hY_mom n).1) (fun n ↦ (hX_mom n).2)
        (fun n ↦ (hY_mom n).2), hexp_inc,
      (integral_sq_glynnRheeTimeAvgIncrementEstimator_le hk hφXF hφYF hφXC hφYC hτF hτC hfaithF
        hfaithC hA5.ε_pos hC_τ.le hρ_τ0.le hρ_τ1 hC_d_nn (Real.rpow_nonneg (dyadicStep_pos l).le _)
        htailF htailC (fun n ↦ (hX_mom n).1) (fun n ↦ (hY_mom n).1) (fun n ↦ (hX_mom n).2)
        (fun n ↦ (hY_mom n).2)).trans (mul_le_mul_of_nonneg_left hδ_sq_le
        (glynnRheeTimeAvgIncrementL2Const_pos k m ε C_τ ρ_τ C_d).le)⟩
  refine ⟨C_inc, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hA4.tendsto_measureEval_π_lvl hφ_bdd, fun p hp ↦ ?_⟩
  let μ := multilevelMeasure p PStar PLevel
  have hpull0 := memLp_two_and_integrals_pullback (measurable_fst.comp measurable_snd)
    (multilevelMeasure_map_base hp PStar PLevel) hbase_mem
  have heq0 : multilevelTimeAvgIncrement lStar φ k m lStar =
      glynnRheeTimeAvgEstimator φ k m X0 Y0 ∘ (fun ω : MultilevelSampleSpace U ↦ ω.2.1) := by
    ext ω; simp [X0, Y0]
  have hpulll : ∀ l, lStar + 1 ≤ l → MemLp (multilevelTimeAvgIncrement lStar φ k m l) 2 μ ∧
      (∫ ω, multilevelTimeAvgIncrement lStar φ k m l ω ∂μ =
        measureEval (π_lvl l) φ - measureEval (π_lvl (l - 1)) φ) ∧
      (∫ ω, (multilevelTimeAvgIncrement lStar φ k m l ω) ^ 2 ∂μ ≤
        K_ta * (dyadicStep l) ^ (2 * β)) := fun l hl ↦ by
    obtain ⟨hm_l, hexp_l, hsq_l⟩ := hlvl_all l hl
    have hp_l := memLp_two_and_integrals_pullback
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
      (multilevelMeasure_map_level hp PStar PLevel l) hm_l
    have heq_l : multilevelTimeAvgIncrement lStar φ k m l =
        glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ∘
          (fun ω : MultilevelSampleSpace U ↦ ω.2.2 l) := by
      ext ω; simp [show l ≠ lStar by omega, XF, YF, XC, YC]
    rw [heq_l]; exact ⟨hp_l.1, hp_l.2.1.trans hexp_l, hp_l.2.2.trans_le hsq_l⟩
  refine ⟨by rw [heq0]; exact hpull0.2.1.trans hbase_exp,
    fun r ↦ by simpa [show lStar + r + 1 - 1 = lStar + r by omega] using
      (hpulll (lStar + r + 1) (by omega)).2.1, fun r ↦ ?_⟩
  have hzpow : ((2 : ℝ) ^ (-(lStar + r : ℤ))) = dyadicStep (lStar + r) := by
    rw [dyadicStep_def, zpow_neg, zpow_add₀ two_ne_zero]; norm_cast; rw [pow_add]
  rcases r with _ | j
  · rw [Nat.add_zero, hzpow, Nat.add_zero, heq0]
    have hstep_pos : 0 < (dyadicStep lStar) ^ (2 * β) :=
      Real.rpow_pos_of_pos (dyadicStep_pos lStar) _
    refine ⟨hpull0.1, hpull0.2.2.trans_le (hbase_sq.trans ?_)⟩
    calc B0 = (B0 / (dyadicStep lStar) ^ (2 * β)) * (dyadicStep lStar) ^ (2 * β) :=
          (div_mul_cancel₀ B0 hstep_pos.ne').symm
      _ ≤ C_inc * (dyadicStep lStar) ^ (2 * β) := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hstep_pos.le
  · obtain ⟨hm_j, _, hsq_j⟩ := hpulll (lStar + (j + 1)) (by omega)
    rw [hzpow]; exact ⟨hm_j, hsq_j.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (dyadicStep_pos _).le _))⟩

/-- Specialization of `multilevelTimeAvgIncrement_telescoping_and_secondMoment` to $m = k$. -/
theorem multilevelIncrement_telescoping_and_secondMoment
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    {φ : U → ℝ} (hφ : IsBoundedLipschitz dtilde φ) (k : ℕ) :
    ∃ C_inc > 0,
      Tendsto (fun l : ℕ ↦ measureEval (π_lvl l) φ) atTop (𝓝 (measureEval π φ)) ∧
      (∀ p : ℕ → ℝ, IsPositiveLevelPMF lStar p →
        let μ := multilevelMeasure p PStar PLevel
        ∫ ω, multilevelIncrement lStar φ k lStar ω ∂μ = measureEval (π_lvl lStar) φ ∧
        (∀ r : ℕ, ∫ ω, multilevelIncrement lStar φ k (lStar + r + 1) ω ∂μ =
          measureEval (π_lvl (lStar + r + 1)) φ - measureEval (π_lvl (lStar + r)) φ) ∧
        (∀ r : ℕ, MemLp (multilevelIncrement lStar φ k (lStar + r)) 2 μ ∧
          ∫ ω, (multilevelIncrement lStar φ k (lStar + r) ω) ^ 2 ∂μ ≤
            C_inc * ((2 : ℝ) ^ (-(lStar + r : ℤ))) ^ (2 * min β₁ (β₂ / 2)))) := by
  simpa only [multilevelTimeAvgIncrement_self] using
    multilevelTimeAvgIncrement_telescoping_and_secondMoment hA1 hA2 hA3 hA4 hA5 hPStar hPLevel
      hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom hφ (le_rfl : k ≤ k)

/-! ### 3. Main Unbiasedness and Finite-Variance Theorems -/

/-- **Quantitative unbiasedness and finite variance under `geometricLevelPMF lStar rate`** for
any $0 < \mathrm{rate} < 2\min(\beta_1, \beta_2 / 2)$, uniformly across $\varphi$ and $k \le m$. -/
theorem remark_time_avg_geometricLevelPMF {rate : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    (hrate : 0 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) :
    let p := geometricLevelPMF lStar rate
    let μ := multilevelMeasure p PStar PLevel
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
        Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
        ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
        estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
        MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ ∧
        ∃ V_var > 0, variance (timeAvgSingleTermEstimator lStar p φ k m) μ ≤ V_var := by
  have _ : IsProbabilityMeasure PStar := by rw [hPStar]; infer_instance
  let p := geometricLevelPMF lStar rate
  let μ := multilevelMeasure p PStar PLevel
  have hp : IsPositiveLevelPMF lStar p := isPositiveLevelPMF_geometricLevelPMF lStar hrate
  have _ : IsProbabilityMeasure μ := hp.isProbabilityMeasure_multilevelMeasure PStar PLevel
  refine ⟨hp, inferInstance, fun φ hφ {k m} hk ↦ ?_⟩
  have hφ_m : Measurable φ := (isBoundedLipschitz_iff.mp hφ).1.measurable
  obtain ⟨C_inc, hC_inc, hπ_lim, hinc⟩ :=
    multilevelTimeAvgIncrement_telescoping_and_secondMoment hA1 hA2 hA3 hA4 hA5 hPStar hPLevel
      hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom hφ hk
  obtain ⟨ha0, hasucc, hmem_sq⟩ := hinc p hp
  have hp_iff := isPositiveLevelPMF_iff.mp hp
  have hprob := multilevelMeasure_real_preimage_fst hp PStar PLevel
  have hindep := fun r ↦ indepFun_fst_multilevelTimeAvgIncrement hp PStar PLevel hφ_m k m
    (lStar + r)
  have hsum_sq := summable_integral_sq_div_geometricLevelPMF hrate hrate_lt (fun r ↦ (hmem_sq r).2)
  have hsum_abs := summable_integral_abs_of_summable_integral_sq_div hp_iff.2.1 hp_iff.2.2
    (fun r ↦ (hmem_sq r).1) hsum_sq
  have hint_inc := fun r ↦ ((hmem_sq r).1).integrable one_le_two
  rw [timeAvgSingleTermEstimator_def]
  let β := min β₁ (β₂ / 2)
  let V_var := C_inc * ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) /
    ((1 - (2 : ℝ) ^ (-rate)) * (1 - (2 : ℝ) ^ (rate - 2 * β)))
  have hV_pos : 0 < V_var := div_pos
    (mul_pos hC_inc (Real.rpow_pos_of_pos (zpow_pos zero_lt_two _) _))
    (mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hrate)))
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))))
  refine ⟨integrable_rheeGlynnSingleTerm_of_indepFun measurable_fst hprob hp_iff.2.1 hindep
      hint_inc hsum_abs,
    integral_rheeGlynnSingleTerm_eq_of_indepFun measurable_fst hprob hp_iff.2.1 hindep hint_inc
      hsum_abs ha0 hasucc hπ_lim,
    estimatorBias_rheeGlynnSingleTerm_eq_zero_of_indepFun measurable_fst hprob hp_iff.2.1 hindep
      hint_inc hsum_abs ha0 hasucc hπ_lim,
    memLp_rheeGlynnSingleTerm measurable_fst hprob hp_iff.2.1 hindep (fun r ↦ (hmem_sq r).1)
      hsum_sq, V_var, hV_pos, ?_⟩
  rw [variance_rheeGlynnSingleTerm_eq measurable_fst hprob hp_iff.2.1 hindep
    (fun r ↦ (hmem_sq r).1) hsum_sq]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (tsum_integral_sq_div_geometricLevelPMF_le hrate hrate_lt (fun r ↦ (hmem_sq r).2))

/-- **Time-averaged unbiasedness and finite variance**: there exists an observable-independent
positive level distribution `p` making `timeAvgSingleTermEstimator` unbiased with finite variance
across all $\varphi \in \mathcal{B}_b(\mathsf{U}) \cap \mathrm{Lip}_{\tilde{\mathsf{d}}}$
and $k \le m$. -/
theorem remark_time_avg_unbiased_finite_variance
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := multilevelMeasure p PStar PLevel
      IsProbabilityMeasure μ ∧
        ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ := by
  have hβ : 0 < min β₁ (β₂ / 2) := lt_min hA4.β₁_pos (half_pos hA5.β₂_pos)
  obtain ⟨hp, hprob_μ, hall⟩ := remark_time_avg_geometricLevelPMF hA1 hA2 hA3 hA4 hA5
    hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom hβ (by linarith)
  exact ⟨geometricLevelPMF lStar (min β₁ (β₂ / 2)), hp, hprob_μ, fun φ hφ {k m} hk ↦
    let ⟨h1, h2, h3, h4, _⟩ := hall φ hφ hk; ⟨h1, h2, h3, h4⟩⟩

/-- **Main unbiasedness and finite-variance theorem**: there exists an observable-independent
positive level distribution `p` making `singleTermEstimator` unbiased with finite variance across
all $\varphi \in \mathcal{B}_b(\mathsf{U}) \cap \mathrm{Lip}_{\tilde{\mathsf{d}}}(\mathsf{U})$
and $k \in \mathbb{N}$. -/
theorem prop_main_prop_unbiased_finite_variance
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := multilevelMeasure p PStar PLevel
      IsProbabilityMeasure μ ∧
        ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ k : ℕ,
          Integrable (singleTermEstimator lStar p φ k) μ ∧
          ∫ ω, singleTermEstimator lStar p φ k ω ∂μ = measureEval π φ ∧
          estimatorBias (singleTermEstimator lStar p φ k) (measureEval π φ) μ = 0 ∧
          MemLp (singleTermEstimator lStar p φ k) 2 μ := by
  obtain ⟨p, hp, hprob_μ, hall⟩ := remark_time_avg_unbiased_finite_variance hA1 hA2 hA3 hA4 hA5
    hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom
  exact ⟨p, hp, hprob_μ, fun φ hφ k ↦ by
    simpa only [timeAvgSingleTermEstimator_self] using hall φ hφ (le_rfl : k ≤ k)⟩

/-- **Deterministic-initialization time-averaged unbiasedness and finite variance** from initial
states `u₀, u₁ : U` without any external initial-moment hypothesis. -/
theorem remark_time_avg_diracInit (u₀ u₁ : U)
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (Measure.dirac (if s = lStar then u₀ else u₁))
      (Measure.dirac (if s = lStar then u₀ else u₁)))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := multilevelMeasure p PStar PLevel
      IsProbabilityMeasure μ ∧
        ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
          Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
          ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
          estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
          MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ :=
  remark_time_avg_unbiased_finite_variance
    (ν := fun s ↦ Measure.dirac (if s = lStar then u₀ else u₁))
    hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair
    (dirac_lyapunov_mom_bound hA1.isLyapunov u₀ u₁ lStar)

/-- **Deterministic-initialization main unbiasedness and finite-variance theorem** from initial
states `u₀, u₁ : U`. -/
theorem prop_main_prop_diracInit (u₀ u₁ : U)
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (Measure.dirac (if s = lStar then u₀ else u₁))
      (Measure.dirac (if s = lStar then u₀ else u₁)))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) :
    ∃ p : ℕ → ℝ, IsPositiveLevelPMF lStar p ∧
      let μ := multilevelMeasure p PStar PLevel
      IsProbabilityMeasure μ ∧
        ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ k : ℕ,
          Integrable (singleTermEstimator lStar p φ k) μ ∧
          ∫ ω, singleTermEstimator lStar p φ k ω ∂μ = measureEval π φ ∧
          estimatorBias (singleTermEstimator lStar p φ k) (measureEval π φ) μ = 0 ∧
          MemLp (singleTermEstimator lStar p φ k) 2 μ :=
  prop_main_prop_unbiased_finite_variance
    (ν := fun s ↦ Measure.dirac (if s = lStar then u₀ else u₁))
    hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair
    (dirac_lyapunov_mom_bound hA1.isLyapunov u₀ u₁ lStar)

end CoupledMultilevelResults


end Papers.arxiv_2206_07202
