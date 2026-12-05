module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reinforced Chains on Finite Spaces: Core Definitions and Basic API

This module introduces the foundational objects for the empirical measure large deviation theory of
linearly reinforced Markov chains on a finite state space $\Delta^o = \mathrm{Fin}\,d$ following
Budhiraja and Waterbury (`arXiv:2205.09291v1`):

1. **Finite-space probability measures** (`ProbabilityMeasure (Fin d)`): point-mass vectors
   `probVec`, canonical reconstruction `ofProbDist` from `ProbabilityTheory.IsProbDist`, empirical
   measure bridges, the $\ell^1$ metric `l1Dist`, weak-convergence characterizations, compactness
   (`compactSpace_probabilityMeasure_fin`), and convex mixtures `probMix`.
2. **Strictly positive stochastic kernels** (`IsPosStochasticMatrix`, `posLowerBound`,
   `kernelMap`): Assumption 1 of the paper, uniform lower bounds, Dobrushin $\ell^1$-contraction,
   and existence and uniqueness of the stationary distribution `stationaryDist`.
3. **Relative entropy** (`relEnt`): finite-space explicit formula, nonnegativity, zero
   characterization, uniform upper bound $-\log \delta_0$, joint convexity, Lipschitz bounds in
   both arguments, and joint continuity on
   `ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d)`.
4. **Controlled trajectories and rate function** (`SolvesControlEq`, `AdmissibleControls`,
   `controlCost`, `rateFun`, `rateFunENNReal`): uniqueness via Grönwall's inequality, Lipschitz
   regularity, convexity, the exponential integration-by-parts identity, and basic bounds.

## Main declarations

- `Papers.arxiv_2205_09291.probVec`, `ofProbDist`, `l1Dist`, `probMix`,
  `compactSpace_probabilityMeasure_fin`
- `Papers.arxiv_2205_09291.IsPosStochasticMatrix`, `posLowerBound`, `kernelMap`,
  `l1Dist_kernelMap_contraction`, `existsUnique_stationary`, `stationaryDist`
- `Papers.arxiv_2205_09291.relEnt`, `relEnt_eq_sum`, `relEnt_le_neg_log_of_pos`,
  `relEnt_convex`, `relEnt_sub_relEnt_right_le`, `relEnt_sub_relEnt_left_le`,
  `continuous_relEnt_kernelMap`
- `Papers.arxiv_2205_09291.SolvesControlEq`, `AdmissibleControls`, `controlCost`,
  `rateFun`, `rateFunENNReal`, `SolvesControlEq.unique`, `SolvesControlEq.integral_exp_neg_probVec`

## Source correspondence

- Notation: `probVec`, `l1Dist`, `relEnt`.
- Assumption 1: `IsPosStochasticMatrix`, `posLowerBound`,
  `kernelMap`, `posLowerBound_le_probVec_kernelMap`.
- Section 1.3:
  `SolvesControlEq`, `AdmissibleControls`, `controlCost`, `rateFun`, `rateFunENNReal`.
- Section 4.1: `existsUnique_stationary`,
  `stationaryDist`, `SolvesControlEq.convex_comb`, `relEnt_le_neg_log_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

/-! ### 1. Finite-Space Probability Measures on `Fin d` -/

section FiniteProbMeasures

variable {d : ℕ}

/-- Point-mass vector of a probability measure on `Fin d`, given by `x ↦ m.real {x}`. -/
noncomputable def probVec (m : ProbabilityMeasure (Fin d)) (x : Fin d) : ℝ :=
  (m : Measure (Fin d)).real {x}

/-- Unfolding formula for `probVec`. -/
lemma probVec_def (m : ProbabilityMeasure (Fin d)) (x : Fin d) :
    probVec m x = (m : Measure (Fin d)).real {x} := rfl

/-- Every coordinate of `probVec m` is nonnegative. -/
lemma probVec_nonneg (m : ProbabilityMeasure (Fin d)) (x : Fin d) : 0 ≤ probVec m x :=
  ENNReal.toReal_nonneg

/-- The coordinates of `probVec m` sum to `1`. -/
lemma sum_probVec_eq_one (m : ProbabilityMeasure (Fin d)) : ∑ x : Fin d, probVec m x = 1 := by
  have hsum : (∑ x : Fin d, (m : Measure (Fin d)) {x}) = (m : Measure (Fin d)) Set.univ := by
    simpa only [Finset.coe_univ] using
      MeasureTheory.sum_measure_singleton (μ := (m : Measure (Fin d))) (s := Finset.univ)
  have htoReal : ∑ x : Fin d, ((m : Measure (Fin d)) {x}).toReal =
      (∑ x : Fin d, (m : Measure (Fin d)) {x}).toReal :=
    (ENNReal.toReal_sum fun x _ ↦ measure_ne_top (m : Measure (Fin d)) {x}).symm
  simp only [probVec_def, Measure.real, htoReal, hsum, measure_univ, ENNReal.toReal_one]

/-- Every coordinate of `probVec m` is at most `1`. -/
lemma probVec_le_one (m : ProbabilityMeasure (Fin d)) (x : Fin d) : probVec m x ≤ 1 := by
  rw [← sum_probVec_eq_one m]
  exact Finset.single_le_sum (fun y _ ↦ probVec_nonneg m y) (Finset.mem_univ x)

/-- The point-mass vector of a probability measure on `Fin d` satisfies `IsProbDist`. -/
lemma isProbDist_probVec (m : ProbabilityMeasure (Fin d)) : IsProbDist (probVec m) :=
  isProbDist_iff.mpr ⟨probVec_nonneg m, sum_probVec_eq_one m⟩

/-- The map `probVec` is injective on `ProbabilityMeasure (Fin d)`. -/
lemma probVec_injective : Function.Injective (probVec (d := d)) := by
  intro m₁ m₂ h
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hx : ((m₁ : Measure (Fin d)) {x}).toReal = ((m₂ : Measure (Fin d)) {x}).toReal :=
    congrFun h x
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hx

/-- Extensionality for probability measures on `Fin d` via their point-mass vectors. -/
theorem ext_probVec {m₁ m₂ : ProbabilityMeasure (Fin d)}
    (h : ∀ x : Fin d, probVec m₁ x = probVec m₂ x) : m₁ = m₂ :=
  probVec_injective (funext h)

/-- Evaluating `probVec` on a Dirac probability measure gives the Kronecker delta. -/
@[simp]
lemma probVec_dirac (x y : Fin d) :
    probVec (Subtype.mk (Measure.dirac x) inferInstance) y = if y = x then 1 else 0 := by
  change (Measure.dirac x).real {y} = if y = x then 1 else 0
  rw [Measure.real, Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Construct a `ProbabilityMeasure (Fin d)` from a real-valued probability distribution. -/
noncomputable def ofProbDist {p : Fin d → ℝ} (hp : IsProbDist p) : ProbabilityMeasure (Fin d) :=
  ⟨hp.toPMF.toMeasure, inferInstance⟩

/-- Unfolding formula for `ofProbDist`. -/
lemma ofProbDist_def {p : Fin d → ℝ} (hp : IsProbDist p) :
    ofProbDist hp = ⟨hp.toPMF.toMeasure, inferInstance⟩ := rfl

/-- Taking `probVec` of `ofProbDist hp` recovers the distribution `p`. -/
@[simp]
lemma probVec_ofProbDist {p : Fin d → ℝ} (hp : IsProbDist p) (x : Fin d) :
    probVec (ofProbDist hp) x = p x := by
  rw [probVec_def, ofProbDist_def, Measure.real, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton hp.toPMF x (measurableSet_singleton x),
    hp.toReal_toPMF_apply x]

/-- Reconstructing a probability measure from its point-mass vector recovers the measure. -/
@[simp]
lemma ofProbDist_probVec (m : ProbabilityMeasure (Fin d)) :
    ofProbDist (isProbDist_probVec m) = m :=
  ext_probVec fun x ↦ probVec_ofProbDist (isProbDist_probVec m) x

/-- Point-mass vector of a finite-population empirical measure on `Fin d`. -/
lemma probVec_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    (w : κ → Fin d) (y : Fin d) :
    probVec (TauCeti.Probability.empiricalMeasureOfFintype w) y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, if w i = y then (1 : ℝ) else 0 := by
  rw [probVec_def, Measure.real,
    TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton y),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : w i = y <;> simp [h]
  · intro i _
    by_cases h : w i = y <;> simp [h]

/-- Point-mass vector of the empirical measure of the first `n + 1` terms of a sequence. -/
lemma probVec_empiricalMeasure (x : ℕ → Fin d) (n : ℕ) (y : Fin d) :
    probVec (TauCeti.Probability.empiricalMeasure x n) y =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), if x i = y then (1 : ℝ) else 0 := by
  rw [probVec_def, Measure.real,
    TauCeti.Probability.empiricalMeasure_apply_toReal (measurableSet_singleton y)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y <;> simp [h]

/-- The $\ell^1$ distance between two probability measures on `Fin d`. -/
noncomputable def l1Dist (m₁ m₂ : ProbabilityMeasure (Fin d)) : ℝ :=
  ∑ x : Fin d, |probVec m₁ x - probVec m₂ x|

/-- Unfolding formula for `l1Dist`. -/
lemma l1Dist_def (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    l1Dist m₁ m₂ = ∑ x : Fin d, |probVec m₁ x - probVec m₂ x| := rfl

/-- The $\ell^1$ distance is nonnegative. -/
lemma l1Dist_nonneg (m₁ m₂ : ProbabilityMeasure (Fin d)) : 0 ≤ l1Dist m₁ m₂ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^1$ distance from a measure to itself is zero. -/
@[simp]
lemma l1Dist_self (m : ProbabilityMeasure (Fin d)) : l1Dist m m = 0 := by simp [l1Dist_def]

/-- Symmetry of `l1Dist`. -/
lemma l1Dist_comm (m₁ m₂ : ProbabilityMeasure (Fin d)) : l1Dist m₁ m₂ = l1Dist m₂ m₁ := by
  simp only [l1Dist_def, abs_sub_comm]

/-- Triangle inequality for `l1Dist`. -/
lemma l1Dist_triangle (m₁ m₂ m₃ : ProbabilityMeasure (Fin d)) :
    l1Dist m₁ m₃ ≤ l1Dist m₁ m₂ + l1Dist m₂ m₃ := by
  simp only [l1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le (probVec m₁ x) (probVec m₂ x) (probVec m₃ x)

/-- The $\ell^1$ distance between any two probability measures on `Fin d` is at most `2`. -/
lemma l1Dist_le_two (m₁ m₂ : ProbabilityMeasure (Fin d)) : l1Dist m₁ m₂ ≤ 2 := by
  calc
    l1Dist m₁ m₂ ≤ ∑ x : Fin d, (probVec m₁ x + probVec m₂ x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc
        |probVec m₁ x - probVec m₂ x| ≤ |probVec m₁ x| + |probVec m₂ x| := abs_sub _ _
        _ = probVec m₁ x + probVec m₂ x := by
          rw [abs_of_nonneg (probVec_nonneg m₁ x), abs_of_nonneg (probVec_nonneg m₂ x)]
    _ = (∑ x : Fin d, probVec m₁ x) + ∑ x : Fin d, probVec m₂ x := Finset.sum_add_distrib
    _ = 2 := by rw [sum_probVec_eq_one, sum_probVec_eq_one]; norm_num

/-- Two probability measures on `Fin d` have zero $\ell^1$ distance iff they are equal. -/
@[simp]
lemma l1Dist_eq_zero_iff {m₁ m₂ : ProbabilityMeasure (Fin d)} : l1Dist m₁ m₂ = 0 ↔ m₁ = m₂ := by
  rw [l1Dist_def, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg _]
  constructor
  · intro h
    exact ext_probVec fun x ↦
      sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  · rintro rfl x _; simp

/-- Each coordinate difference is bounded by the $\ell^1$ distance. -/
lemma abs_probVec_sub_le_l1Dist (m₁ m₂ : ProbabilityMeasure (Fin d)) (x : Fin d) :
    |probVec m₁ x - probVec m₂ x| ≤ l1Dist m₁ m₂ :=
  Finset.single_le_sum (fun y _ ↦ abs_nonneg (probVec m₁ y - probVec m₂ y)) (Finset.mem_univ x)

/-- Exact relation `l1Dist m₁ m₂ = 2 * tvDistVec (probVec m₁) (probVec m₂)`. -/
lemma l1Dist_eq_two_mul_tvDistVec (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    l1Dist m₁ m₂ = 2 * tvDistVec (probVec m₁) (probVec m₂) := by
  rw [l1Dist_def, tvDistVec_apply]; ring

/-- The point-mass evaluation `m ↦ probVec m x` is continuous for the weak topology. -/
@[fun_prop]
lemma continuous_probVec (x : Fin d) :
    Continuous (fun m : ProbabilityMeasure (Fin d) ↦ probVec m x) := by
  let f : BoundedContinuousFunction (Fin d) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y ↦ if y = x then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
  have hcont : Continuous (fun m : ProbabilityMeasure (Fin d) ↦ ∫ y, f y ∂(m : Measure (Fin d))) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have heq : (fun m : ProbabilityMeasure (Fin d) ↦ ∫ y, f y ∂(m : Measure (Fin d))) =
      (fun m : ProbabilityMeasure (Fin d) ↦ probVec m x) := by
    ext m
    rw [integral_fintype Integrable.of_finite]
    simp [f, probVec_def]
  rwa [← heq]

/-- The point-mass evaluation `m ↦ probVec m x` is measurable for the Giry $\sigma$-algebra. -/
@[fun_prop]
lemma measurable_probVec (x : Fin d) :
    Measurable (fun m : ProbabilityMeasure (Fin d) ↦ probVec m x) := by
  change Measurable (fun m : ProbabilityMeasure (Fin d) ↦ ((m : Measure (Fin d)) {x}).toReal)
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe)

/-- A map into `ProbabilityMeasure (Fin d)` is Giry-measurable iff every coordinate of `probVec`
is measurable. -/
lemma measurable_iff_forall_probVec {α : Type*} [MeasurableSpace α]
    {f : α → ProbabilityMeasure (Fin d)} :
    Measurable f ↔ ∀ x : Fin d, Measurable (fun a ↦ probVec (f a) x) := by
  constructor
  · intro hf x; exact (measurable_probVec x).comp hf
  · intro h
    refine Measurable.subtype_mk
      (Measure.measurable_of_measurable_coe (fun a ↦ (f a : Measure (Fin d))) fun s _ ↦ ?_)
    classical
    have hs : (fun a ↦ (f a : Measure (Fin d)) s) =
        fun a ↦ ∑ x ∈ s.toFinset, ENNReal.ofReal (probVec (f a) x) := by
      ext a
      have hsum := MeasureTheory.sum_measure_singleton
        (μ := (f a : Measure (Fin d))) (s := s.toFinset)
      simp only [Set.coe_toFinset] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [probVec_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hs]
    exact Finset.measurable_sum _ fun x _ ↦ ENNReal.measurable_ofReal.comp (h x)

/-- Weak convergence on `ProbabilityMeasure (Fin d)` is equivalent to coordinatewise convergence
of point-mass vectors along any filter. -/
theorem tendsto_iff_forall_probVec {ι : Type*} {m : ι → ProbabilityMeasure (Fin d)}
    {m₀ : ProbabilityMeasure (Fin d)} {l : Filter ι} :
    Tendsto m l (𝓝 m₀) ↔ ∀ x : Fin d, Tendsto (fun i ↦ probVec (m i) x) l (𝓝 (probVec m₀ x)) := by
  constructor
  · intro hm x; exact ((continuous_probVec x).tendsto m₀).comp hm
  · intro h
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hformula (μ : ProbabilityMeasure (Fin d)) :
        ∫ x, f x ∂(μ : Measure (Fin d)) = ∑ x : Fin d, probVec μ x * f x := by
      rw [integral_fintype Integrable.of_finite]
      simp [probVec_def, smul_eq_mul]
    simp_rw [hformula]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ (h x).mul tendsto_const_nhds

/-- Weak convergence on `ProbabilityMeasure (Fin d)` is equivalent to convergence to `0` in
`l1Dist`. -/
theorem tendsto_iff_l1Dist {ι : Type*} {m : ι → ProbabilityMeasure (Fin d)}
    {m₀ : ProbabilityMeasure (Fin d)} {l : Filter ι} :
    Tendsto m l (𝓝 m₀) ↔ Tendsto (fun i ↦ l1Dist (m i) m₀) l (𝓝 0) := by
  rw [tendsto_iff_forall_probVec]
  constructor
  · intro h
    have h0 : (0 : ℝ) = ∑ _x : Fin d, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ by
      simpa only [sub_self, abs_zero] using ((h x).sub (tendsto_const_nhds (x := probVec m₀ x))).abs
  · intro h x
    have habs : Tendsto (fun i ↦ |probVec (m i) x - probVec m₀ x|) l (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ abs_probVec_sub_le_l1Dist (m i) m₀ x) h
    have hsub : Tendsto (fun i ↦ probVec (m i) x - probVec m₀ x) l (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := probVec m₀ x))

/-- The $\ell^1$ distance is jointly continuous on `ProbabilityMeasure (Fin d)`. -/
@[fun_prop]
theorem continuous_l1Dist :
    Continuous (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
      l1Dist p.1 p.2) := by
  simp only [l1Dist_def]
  exact continuous_finsetSum Finset.univ fun x _ ↦
    ((continuous_probVec x).comp continuous_fst |>.sub
      ((continuous_probVec x).comp continuous_snd)).abs

/-- The space `ProbabilityMeasure (Fin d)` is compact for the weak topology. -/
theorem compactSpace_probabilityMeasure_fin : CompactSpace (ProbabilityMeasure (Fin d)) :=
  inferInstance

/-- Convex mixture `(1 - κ) m₁ + κ m₂` of two probability measures on `Fin d` for `κ ∈ [0, 1]`. -/
noncomputable def probMix (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (m₁ m₂ : ProbabilityMeasure (Fin d)) : ProbabilityMeasure (Fin d) :=
  ofProbDist (p := fun x ↦ (1 - κ) * probVec m₁ x + κ * probVec m₂ x) <| by
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hκ.2) (probVec_nonneg m₁ x))
        (mul_nonneg hκ.1 (probVec_nonneg m₂ x))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_probVec_eq_one, sum_probVec_eq_one]
      ring

/-- Point-mass vector of a convex mixture `probMix`. -/
@[simp]
lemma probVec_probMix (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (m₁ m₂ : ProbabilityMeasure (Fin d)) (x : Fin d) :
    probVec (probMix κ hκ m₁ m₂) x = (1 - κ) * probVec m₁ x + κ * probVec m₂ x :=
  probVec_ofProbDist _ x

/-- Underlying measure identity for `probMix`. -/
lemma toMeasure_probMix (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    (probMix κ hκ m₁ m₂ : Measure (Fin d)) =
      (1 - κ).toNNReal • (m₁ : Measure (Fin d)) + κ.toNNReal • (m₂ : Measure (Fin d)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2
  have h2 : 0 ≤ κ := hκ.1
  have hl : (probMix κ hκ m₁ m₂ : Measure (Fin d)) {x} =
      ENNReal.ofReal ((1 - κ) * probVec m₁ x + κ * probVec m₂ x) := by
    rw [← probVec_probMix κ hκ m₁ m₂ x, probVec_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hm₁ : ENNReal.ofReal (probVec m₁ x) = (m₁ : Measure (Fin d)) {x} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hm₂ : ENNReal.ofReal (probVec m₂ x) = (m₂ : Measure (Fin d)) {x} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hc₁ : ENNReal.ofReal (1 - κ) = ((1 - κ).toNNReal : ℝ≥0∞) := rfl
  have hc₂ : ENNReal.ofReal κ = (κ.toNNReal : ℝ≥0∞) := rfl
  rw [hl, add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul,
    ENNReal.ofReal_add (mul_nonneg h1 (probVec_nonneg m₁ x)) (mul_nonneg h2 (probVec_nonneg m₂ x)),
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, hc₁, hc₂, hm₁, hm₂]

/-- Distance from `m₁` to the mixture `probMix κ hκ m₁ m₂` scales linearly in `κ`. -/
lemma l1Dist_probMix_left (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    l1Dist m₁ (probMix κ hκ m₁ m₂) = κ * l1Dist m₁ m₂ := by
  simp only [l1Dist_def, probVec_probMix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub : probVec m₁ x - ((1 - κ) * probVec m₁ x + κ * probVec m₂ x) =
      κ * (probVec m₁ x - probVec m₂ x) := by ring
  rw [hsub, abs_mul, abs_of_nonneg hκ.1]

/-- Joint continuity of `probMix` in `(m₁, m₂)` for fixed `κ ∈ [0, 1]`. -/
lemma continuous_probMix (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
      probMix κ hκ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_forall_probVec]
  intro x
  simp only [probVec_probMix]
  exact (((continuous_probVec x).comp continuous_fst).continuousAt.const_mul (1 - κ)).add
    (((continuous_probVec x).comp continuous_snd).continuousAt.const_mul κ)

end FiniteProbMeasures

/-! ### 2. Strictly Positive Stochastic Matrices and Stationary Distribution -/

section PosStochasticMatrix

variable {d : ℕ}

/-- Strict positivity and row-stochasticity predicate for a `d × d` transition matrix `A`. -/
def IsPosStochasticMatrix (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ x y : Fin d, 0 < A x y) ∧ (∀ x : Fin d, ∑ y : Fin d, A x y = 1)

/-- Unfolding formula for `IsPosStochasticMatrix`. -/
lemma isPosStochasticMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) :
    IsPosStochasticMatrix A =
      ((∀ x y : Fin d, 0 < A x y) ∧ ∀ x : Fin d, ∑ y : Fin d, A x y = 1) := rfl

/-- Every entry of a strictly positive stochastic matrix is strictly positive. -/
lemma IsPosStochasticMatrix.pos {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsPosStochasticMatrix A)
    (x y : Fin d) : 0 < A x y := hA.1 x y

/-- Every entry of a strictly positive stochastic matrix is nonnegative. -/
lemma IsPosStochasticMatrix.nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsPosStochasticMatrix A)
    (x y : Fin d) : 0 ≤ A x y := (hA.pos x y).le

/-- Every row of a strictly positive stochastic matrix sums to `1`. -/
lemma IsPosStochasticMatrix.row_sum {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsPosStochasticMatrix A)
    (x : Fin d) : ∑ y : Fin d, A x y = 1 := hA.2 x

/-- Minimum entry $\delta_0 = \inf_{x, y} A_{x, y}$ of a `d × d` matrix (`d ≠ 0`). -/
def posLowerBound [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Fin d × Fin d ↦ A p.1 p.2)

/-- Unfolding formula for `posLowerBound`. -/
lemma posLowerBound_def [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    posLowerBound A =
      Finset.univ.inf' Finset.univ_nonempty (fun p : Fin d × Fin d ↦ A p.1 p.2) := rfl

/-- Every entry of `A` is bounded below by `posLowerBound A`. -/
lemma posLowerBound_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d) :
    posLowerBound A ≤ A x y :=
  Finset.inf'_le (fun p : Fin d × Fin d ↦ A p.1 p.2) (Finset.mem_univ (x, y))

/-- For a strictly positive stochastic matrix, `posLowerBound A > 0`. -/
lemma IsPosStochasticMatrix.posLowerBound_pos [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) : 0 < posLowerBound A :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hA.pos p.1 p.2

/-- For a strictly positive stochastic matrix, `d * posLowerBound A ≤ 1`. -/
lemma IsPosStochasticMatrix.mul_posLowerBound_le_one [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) : (d : ℝ) * posLowerBound A ≤ 1 := by
  have hsum : ∑ _y : Fin d, posLowerBound A ≤ ∑ y : Fin d, A 0 y :=
    Finset.sum_le_sum fun y _ ↦ posLowerBound_le A 0 y
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hA.row_sum 0] using hsum

/-- For a strictly positive stochastic matrix, `posLowerBound A ≤ 1`. -/
lemma IsPosStochasticMatrix.posLowerBound_le_one [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) : posLowerBound A ≤ 1 := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  calc
    posLowerBound A = 1 * posLowerBound A := (one_mul _).symm
    _ ≤ (d : ℝ) * posLowerBound A := mul_le_mul_of_nonneg_right hd hA.posLowerBound_pos.le
    _ ≤ 1 := hA.mul_posLowerBound_le_one

/-- The one-step transition map `K(m) = m A` on `ProbabilityMeasure (Fin d)`. -/
noncomputable def kernelMap (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) : ProbabilityMeasure (Fin d) :=
  ofProbDist (p := fun y ↦ ∑ x : Fin d, probVec m x * A x y) <| by
    refine isProbDist_iff.mpr ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg (probVec_nonneg m x) (hA.nonneg x y), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hA.row_sum, mul_one, sum_probVec_eq_one]

/-- Coordinate formula `(K(m))(y) = ∑ x, m(x) * A x y`. -/
@[simp]
lemma probVec_kernelMap (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) (y : Fin d) :
    probVec (kernelMap A hA m) y = ∑ x : Fin d, probVec m x * A x y :=
  probVec_ofProbDist _ y

/-- Uniform positive lower bound `δ₀ ≤ K(m)(y)` (`eq:rhoboundlower`). -/
lemma posLowerBound_le_probVec_kernelMap [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (m : ProbabilityMeasure (Fin d)) (y : Fin d) :
    posLowerBound A ≤ probVec (kernelMap A hA m) y := by
  rw [probVec_kernelMap]
  calc
    posLowerBound A = (∑ x : Fin d, probVec m x) * posLowerBound A := by
      rw [sum_probVec_eq_one, one_mul]
    _ = ∑ x : Fin d, probVec m x * posLowerBound A := Finset.sum_mul _ _ _
    _ ≤ ∑ x : Fin d, probVec m x * A x y :=
      Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (posLowerBound_le A x y) (probVec_nonneg m x)

/-- Every coordinate of `kernelMap A hA m` is strictly positive. -/
lemma probVec_kernelMap_pos (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) (y : Fin d) :
    0 < probVec (kernelMap A hA m) y := by
  have : NeZero d := ⟨by rintro rfl; exact Fin.elim0 y⟩
  exact hA.posLowerBound_pos.trans_le (posLowerBound_le_probVec_kernelMap A hA m y)

/-- `kernelMap` is nonexpansive in `l1Dist`. -/
lemma l1Dist_kernelMap_le (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    l1Dist (kernelMap A hA m₁) (kernelMap A hA m₂) ≤ l1Dist m₁ m₂ := by
  simp only [l1Dist_def, probVec_kernelMap]
  calc
    ∑ y : Fin d, |∑ x : Fin d, probVec m₁ x * A x y - ∑ x : Fin d, probVec m₂ x * A x y|
        = ∑ y : Fin d, |∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * A x y| := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          simp_rw [sub_mul]
    _ ≤ ∑ y : Fin d, ∑ x : Fin d, |(probVec m₁ x - probVec m₂ x) * A x y| :=
          Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin d, ∑ y : Fin d, |probVec m₁ x - probVec m₂ x| * A x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hA.nonneg x y)]
    _ = ∑ x : Fin d, |probVec m₁ x - probVec m₂ x| := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, hA.row_sum, mul_one]

/-- Dobrushin $\ell^1$-contraction: `l1Dist (K m₁) (K m₂) ≤ (1 - d * δ₀) * l1Dist m₁ m₂`. -/
theorem l1Dist_kernelMap_contraction [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    l1Dist (kernelMap A hA m₁) (kernelMap A hA m₂) ≤
      (1 - (d : ℝ) * posLowerBound A) * l1Dist m₁ m₂ := by
  set δ := posLowerBound A
  have hshift (y : Fin d) :
      probVec (kernelMap A hA m₁) y - probVec (kernelMap A hA m₂) y =
        ∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * (A x y - δ) := by
    rw [probVec_kernelMap, probVec_kernelMap, ← Finset.sum_sub_distrib]
    have hzero : ∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * δ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_probVec_eq_one, sum_probVec_eq_one,
        sub_self, zero_mul]
    have hsplit : ∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * (A x y - δ) =
        (∑ x : Fin d, (probVec m₁ x * A x y - probVec m₂ x * A x y)) -
          ∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * δ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit, hzero, sub_zero]
  calc
    l1Dist (kernelMap A hA m₁) (kernelMap A hA m₂)
        = ∑ y : Fin d, |∑ x : Fin d, (probVec m₁ x - probVec m₂ x) * (A x y - δ)| := by
          simp only [l1Dist_def, hshift]
    _ ≤ ∑ y : Fin d, ∑ x : Fin d, |(probVec m₁ x - probVec m₂ x) * (A x y - δ)| :=
          Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin d, ∑ y : Fin d, |probVec m₁ x - probVec m₂ x| * (A x y - δ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (posLowerBound_le A x y))]
    _ = ∑ x : Fin d, |probVec m₁ x - probVec m₂ x| * (1 - (d : ℝ) * δ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hA.row_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (1 - (d : ℝ) * δ) * l1Dist m₁ m₂ := by
          rw [← Finset.sum_mul, mul_comm, l1Dist_def]

/-- `kernelMap` is continuous for the weak topology. -/
@[fun_prop]
lemma continuous_kernelMap (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A) :
    Continuous (kernelMap A hA) := by
  rw [continuous_iff_continuousAt]
  intro m
  rw [ContinuousAt, tendsto_iff_forall_probVec]
  intro y
  simp only [probVec_kernelMap]
  exact tendsto_finsetSum Finset.univ fun x _ ↦
    ((continuous_probVec x).tendsto m).mul tendsto_const_nhds

/-- `kernelMap` preserves convex mixtures. -/
lemma kernelMap_probMix (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) (m₁ m₂ : ProbabilityMeasure (Fin d)) :
    kernelMap A hA (probMix κ hκ m₁ m₂) =
      probMix κ hκ (kernelMap A hA m₁) (kernelMap A hA m₂) := by
  refine ext_probVec fun y ↦ ?_
  simp only [probVec_kernelMap, probVec_probMix, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- Existence and uniqueness of a stationary distribution for any strictly positive stochastic
matrix (`d ≠ 0`). -/
theorem existsUnique_stationary [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) :
    ∃! m : ProbabilityMeasure (Fin d), kernelMap A hA m = m := by
  set q : ℝ := 1 - (d : ℝ) * posLowerBound A
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hq_nonneg : 0 ≤ q := sub_nonneg.mpr hA.mul_posLowerBound_le_one
  have hq_lt_one : q < 1 := sub_lt_self 1 (mul_pos hd_pos hA.posLowerBound_pos)
  have huniq : ∀ m₁ m₂ : ProbabilityMeasure (Fin d),
      kernelMap A hA m₁ = m₁ → kernelMap A hA m₂ = m₂ → m₁ = m₂ := by
    intro m₁ m₂ h₁ h₂
    have hle : l1Dist m₁ m₂ ≤ q * l1Dist m₁ m₂ := by
      simpa only [h₁, h₂] using l1Dist_kernelMap_contraction A hA m₁ m₂
    have hzero : l1Dist m₁ m₂ = 0 := by nlinarith [l1Dist_nonneg m₁ m₂]
    exact l1Dist_eq_zero_iff.mp hzero
  let m₀ : ProbabilityMeasure (Fin d) := ⟨Measure.dirac 0, inferInstance⟩
  let u : ℕ → ProbabilityMeasure (Fin d) := fun n ↦ (kernelMap A hA)^[n] m₀
  have hstep : ∀ n : ℕ, l1Dist (u n) (u (n + 1)) ≤ 2 * q ^ n := by
    intro n
    induction n with
    | zero => simpa [u] using l1Dist_le_two m₀ (kernelMap A hA m₀)
    | succ n ih =>
      have hu : u (n + 1) = kernelMap A hA (u n) := Function.iterate_succ_apply' _ n m₀
      have hu' : u (n + 2) = kernelMap A hA (u (n + 1)) := Function.iterate_succ_apply' _ (n + 1) m₀
      calc
        l1Dist (u (n + 1)) (u (n + 2))
            = l1Dist (kernelMap A hA (u n)) (kernelMap A hA (u (n + 1))) := by
              rw [hu', ← hu]
        _ ≤ q * l1Dist (u n) (u (n + 1)) := l1Dist_kernelMap_contraction A hA (u n) (u (n + 1))
        _ ≤ q * (2 * q ^ n) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = 2 * q ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy (x : Fin d) : CauchySeq (fun n ↦ probVec (u n) x) := by
    refine cauchySeq_of_le_geometric q 2 hq_lt_one fun n ↦ ?_
    rw [Real.dist_eq]
    exact (abs_probVec_sub_le_l1Dist (u n) (u (n + 1)) x).trans (hstep n)
  have hlim (x : Fin d) : ∃ p : ℝ, Tendsto (fun n ↦ probVec (u n) x) atTop (𝓝 p) :=
    cauchySeq_tendsto_of_complete (hcauchy x)
  choose p hp using hlim
  have hp_dist : IsProbDist p := by
    refine isProbDist_iff.mpr ⟨fun x ↦ ge_of_tendsto' (hp x) fun n ↦ probVec_nonneg (u n) x, ?_⟩
    have hsum_tend : Tendsto (fun n ↦ ∑ x : Fin d, probVec (u n) x) atTop (𝓝 (∑ x : Fin d, p x)) :=
      tendsto_finsetSum Finset.univ fun x _ ↦ hp x
    have hconst : (fun n ↦ ∑ x : Fin d, probVec (u n) x) = fun _ ↦ (1 : ℝ) := by
      ext n; exact sum_probVec_eq_one (u n)
    rw [hconst] at hsum_tend
    exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
  let m : ProbabilityMeasure (Fin d) := ofProbDist hp_dist
  have hu_tend : Tendsto u atTop (𝓝 m) :=
    tendsto_iff_forall_probVec.mpr fun x ↦ by simpa only [m, probVec_ofProbDist] using hp x
  have hKm : kernelMap A hA m = m := by
    refine ext_probVec fun x ↦ ?_
    have h1 : Tendsto (fun n ↦ probVec (kernelMap A hA (u n)) x) atTop
        (𝓝 (probVec (kernelMap A hA m) x)) :=
      (((continuous_probVec x).comp (continuous_kernelMap A hA)).tendsto m).comp hu_tend
    have h2 : Tendsto (fun n ↦ probVec (u (n + 1)) x) atTop (𝓝 (probVec m x)) := by
      simpa only [m, probVec_ofProbDist, Function.comp_def] using
        (hp x).comp (tendsto_add_atTop_nat 1)
    have heq : (fun n ↦ probVec (kernelMap A hA (u n)) x) = fun n ↦ probVec (u (n + 1)) x := by
      ext n; simp [u, Function.iterate_succ_apply']
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact ⟨m, hKm, fun m' hm' ↦ huniq m' m hm' hKm⟩

/-- The unique stationary distribution `m_*` of a strictly positive stochastic matrix `A`. -/
noncomputable def stationaryDist [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) : ProbabilityMeasure (Fin d) :=
  (existsUnique_stationary hA).choose

/-- `stationaryDist A hA` is a fixed point of `kernelMap A hA`. -/
@[simp]
lemma kernelMap_stationaryDist [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    kernelMap A hA (stationaryDist A hA) = stationaryDist A hA :=
  (existsUnique_stationary hA).choose_spec.1

/-- Any fixed point of `kernelMap A hA` equals `stationaryDist A hA`. -/
lemma eq_stationaryDist_of_kernelMap_eq [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {m : ProbabilityMeasure (Fin d)}
    (hm : kernelMap A hA m = m) : m = stationaryDist A hA :=
  (existsUnique_stationary hA).choose_spec.2 m hm

/-- Every coordinate of `stationaryDist A hA` is bounded below by `posLowerBound A`. -/
lemma posLowerBound_le_probVec_stationaryDist [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x : Fin d) :
    posLowerBound A ≤ probVec (stationaryDist A hA) x := by
  rw [← kernelMap_stationaryDist A hA]
  exact posLowerBound_le_probVec_kernelMap A hA (stationaryDist A hA) x

/-- Every coordinate of `stationaryDist A hA` is strictly positive. -/
lemma probVec_stationaryDist_pos [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x : Fin d) :
    0 < probVec (stationaryDist A hA) x :=
  hA.posLowerBound_pos.trans_le (posLowerBound_le_probVec_stationaryDist A hA x)

end PosStochasticMatrix

/-! ### 3. Relative Entropy on `ProbabilityMeasure (Fin d)` -/

section RelativeEntropy

variable {d : ℕ}

/-- Relative entropy $R(\nu \Vert \mu)$ on `ProbabilityMeasure (Fin d)` via
`(InformationTheory.klDiv ν μ).toReal`. -/
noncomputable def relEnt (ν μ : ProbabilityMeasure (Fin d)) : ℝ :=
  (InformationTheory.klDiv (ν : Measure (Fin d)) (μ : Measure (Fin d))).toReal

/-- Unfolding formula for `relEnt`. -/
lemma relEnt_def (ν μ : ProbabilityMeasure (Fin d)) :
    relEnt ν μ = (InformationTheory.klDiv (ν : Measure (Fin d)) (μ : Measure (Fin d))).toReal :=
  rfl

/-- Explicit `ENNReal.ofReal` sum formula for `klDiv` when the reference measure is positive. -/
lemma klDiv_eq_ofReal_sum {ν μ : ProbabilityMeasure (Fin d)}
    (hμ : ∀ x : Fin d, 0 < probVec μ x) :
    InformationTheory.klDiv (ν : Measure (Fin d)) (μ : Measure (Fin d)) =
      ENNReal.ofReal (∑ x : Fin d, probVec ν x * Real.log (probVec ν x / probVec μ x)) := by
  have hμ_ne : ∀ x : Fin d, (μ : Measure (Fin d)) {x} ≠ 0 := by
    intro x h0
    have := hμ x
    rw [probVec_def, Measure.real, h0, ENNReal.toReal_zero] at this
    exact lt_irrefl 0 this
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (μ := (ν : Measure (Fin d))) (ν := (μ : Measure (Fin d))) hμ_ne
  rw [hkl]
  have hμu : (μ : Measure (Fin d)).real Set.univ = 1 := by simp [Measure.real]
  have hνu : (ν : Measure (Fin d)).real Set.univ = 1 := by simp [Measure.real]
  rw [hμu, hνu, add_sub_cancel_right]
  rfl

/-- When the reference measure has full support on `Fin d`, `klDiv` is finite. -/
lemma klDiv_ne_top_of_pos {ν μ : ProbabilityMeasure (Fin d)}
    (hμ : ∀ x : Fin d, 0 < probVec μ x) :
    InformationTheory.klDiv (ν : Measure (Fin d)) (μ : Measure (Fin d)) ≠ ⊤ := by
  rw [klDiv_eq_ofReal_sum hμ]
  exact ENNReal.ofReal_ne_top

/-- Relative entropy is nonnegative. -/
lemma relEnt_nonneg (ν μ : ProbabilityMeasure (Fin d)) : 0 ≤ relEnt ν μ := ENNReal.toReal_nonneg

/-- Relative entropy of a measure with respect to itself vanishes. -/
@[simp]
lemma relEnt_self (μ : ProbabilityMeasure (Fin d)) : relEnt μ μ = 0 := by
  simp [relEnt_def, InformationTheory.klDiv_self]

/-- Explicit finite-sum formula for `relEnt` when the reference measure has full support. -/
lemma relEnt_eq_sum {ν μ : ProbabilityMeasure (Fin d)} (hμ : ∀ x : Fin d, 0 < probVec μ x) :
    relEnt ν μ = ∑ x : Fin d, probVec ν x * Real.log (probVec ν x / probVec μ x) := by
  rw [relEnt_def, klDiv_eq_ofReal_sum hμ]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    have : Nonempty (Fin d) := (isProbDist_probVec ν).nonempty
    exact Finset.univ_nonempty
  have hnonneg : 0 ≤ ∑ x : Fin d, probVec ν x * Real.log (probVec ν x / probVec μ x) := by
    have hls := InformationTheory.sum_mul_log_div_le hne
      (a := probVec ν) (b := probVec μ)
      (fun x _ ↦ probVec_nonneg ν x) (fun x _ ↦ hμ x)
    simpa only [sum_probVec_eq_one, div_one, Real.log_one, mul_zero] using hls
  exact ENNReal.toReal_ofReal hnonneg

/-- For a full-support reference measure, `relEnt ν μ = 0` iff `ν = μ`. -/
lemma relEnt_eq_zero_iff {ν μ : ProbabilityMeasure (Fin d)} (hμ : ∀ x : Fin d, 0 < probVec μ x) :
    relEnt ν μ = 0 ↔ ν = μ := by
  rw [relEnt_def, ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_ne_top_of_pos hμ),
    InformationTheory.klDiv_eq_zero_iff, ProbabilityMeasure.toMeasure_injective.eq_iff]

/-- Uniform upper bound `relEnt ν (K m) ≤ -log δ₀` (`eq:relentetarhom1`). -/
lemma relEnt_le_neg_log_of_pos [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (ν m : ProbabilityMeasure (Fin d)) :
    relEnt ν (kernelMap A hA m) ≤ -Real.log (posLowerBound A) := by
  rw [relEnt_eq_sum (probVec_kernelMap_pos A hA m)]
  have hδ : 0 < posLowerBound A := hA.posLowerBound_pos
  calc
    ∑ x : Fin d, probVec ν x * Real.log (probVec ν x / probVec (kernelMap A hA m) x)
        ≤ ∑ x : Fin d, probVec ν x * (-Real.log (posLowerBound A)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases (probVec_nonneg ν x).eq_or_lt with hx0 | hxpos
          · rw [← hx0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ hxpos.le
            rw [← Real.log_inv]
            refine Real.log_le_log (div_pos hxpos (probVec_kernelMap_pos A hA m x)) ?_
            rw [div_eq_mul_inv]
            calc
              probVec ν x * (probVec (kernelMap A hA m) x)⁻¹
                  ≤ 1 * (posLowerBound A)⁻¹ := by
                    refine mul_le_mul (probVec_le_one ν x) ?_
                      (inv_nonneg.mpr (probVec_kernelMap_pos A hA m x).le) zero_le_one
                    exact inv_anti₀ hδ (posLowerBound_le_probVec_kernelMap A hA m x)
              _ = (posLowerBound A)⁻¹ := one_mul _
    _ = -Real.log (posLowerBound A) := by
          rw [← Finset.sum_mul, sum_probVec_eq_one, one_mul]

/-- Joint convexity of `relEnt` for full-support reference measures. -/
theorem relEnt_convex (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    {ν₁ ν₂ μ₁ μ₂ : ProbabilityMeasure (Fin d)}
    (hμ₁ : ∀ x : Fin d, 0 < probVec μ₁ x) (hμ₂ : ∀ x : Fin d, 0 < probVec μ₂ x) :
    relEnt (probMix κ hκ ν₁ ν₂) (probMix κ hκ μ₁ μ₂) ≤
      (1 - κ) * relEnt ν₁ μ₁ + κ * relEnt ν₂ μ₂ := by
  have h1 : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2
  have h2 : 0 ≤ κ := hκ.1
  set a : ℝ≥0 := (1 - κ).toNNReal
  set b : ℝ≥0 := κ.toNNReal
  have hab : a + b = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_one, a, b, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
    ring
  have hkl := InformationTheory.klDiv_smul_add_smul_le_add
    (μ₁ := (ν₁ : Measure (Fin d))) (μ₂ := (ν₂ : Measure (Fin d)))
    (ν₁ := (μ₁ : Measure (Fin d))) (ν₂ := (μ₂ : Measure (Fin d))) hab
  have hne₁ : InformationTheory.klDiv (ν₁ : Measure (Fin d)) (μ₁ : Measure (Fin d)) ≠ ⊤ :=
    klDiv_ne_top_of_pos hμ₁
  have hne₂ : InformationTheory.klDiv (ν₂ : Measure (Fin d)) (μ₂ : Measure (Fin d)) ≠ ⊤ :=
    klDiv_ne_top_of_pos hμ₂
  have hrhs_ne :
      (a : ℝ≥0∞) * InformationTheory.klDiv (ν₁ : Measure (Fin d)) (μ₁ : Measure (Fin d)) +
        (b : ℝ≥0∞) * InformationTheory.klDiv (ν₂ : Measure (Fin d)) (μ₂ : Measure (Fin d)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hne₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hne₂⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne hkl
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hne₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hne₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at htoReal
  have ha_coe : (a : ℝ) = 1 - κ := Real.coe_toNNReal _ h1
  have hb_coe : (b : ℝ) = κ := Real.coe_toNNReal _ h2
  rw [ha_coe, hb_coe] at htoReal
  simpa only [relEnt_def, toMeasure_probMix κ hκ] using htoReal

private lemma abs_log_sub_log_le_inv_mul_abs {δ a b : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.log a - Real.log b| ≤ δ⁻¹ * |a - b| := by
  have hstep (u v : ℝ) (hu : δ ≤ u) (hv : δ ≤ v) : Real.log u - Real.log v ≤ δ⁻¹ * |u - v| := by
    have hu_pos : 0 < u := hδ.trans_le hu
    have hv_pos : 0 < v := hδ.trans_le hv
    calc
      Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu_pos.ne' hv_pos.ne').symm
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      _ = (u - v) * v⁻¹ := by field_simp [hv_pos.ne']
      _ ≤ |u - v| * δ⁻¹ :=
        mul_le_mul (le_abs_self _) (inv_anti₀ hδ hv) (inv_nonneg.mpr hv_pos.le) (abs_nonneg _)
      _ = δ⁻¹ * |u - v| := mul_comm _ _
  rw [abs_le]
  refine ⟨?_, hstep a b ha hb⟩
  have h := hstep b a hb ha
  rw [abs_sub_comm] at h
  linarith

/-- Lipschitz bound on `m ↦ relEnt ν (kernelMap A hA m)` with constant `(posLowerBound A)⁻¹`. -/
theorem relEnt_sub_relEnt_right_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (ν m₁ m₂ : ProbabilityMeasure (Fin d)) :
    |relEnt ν (kernelMap A hA m₁) - relEnt ν (kernelMap A hA m₂)| ≤
      (posLowerBound A)⁻¹ * l1Dist m₁ m₂ := by
  have hdiff : relEnt ν (kernelMap A hA m₁) - relEnt ν (kernelMap A hA m₂) =
      ∑ x : Fin d, probVec ν x *
        (Real.log (probVec (kernelMap A hA m₂) x) - Real.log (probVec (kernelMap A hA m₁) x)) := by
    rw [relEnt_eq_sum (probVec_kernelMap_pos A hA m₁),
      relEnt_eq_sum (probVec_kernelMap_pos A hA m₂), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (probVec_nonneg ν x).eq_or_lt with hx0 | hxpos
    · rw [← hx0]; simp
    · rw [Real.log_div hxpos.ne' (probVec_kernelMap_pos A hA m₁ x).ne',
        Real.log_div hxpos.ne' (probVec_kernelMap_pos A hA m₂ x).ne']
      ring
  rw [hdiff]
  calc
    |∑ x : Fin d, probVec ν x *
        (Real.log (probVec (kernelMap A hA m₂) x) - Real.log (probVec (kernelMap A hA m₁) x))|
        ≤ ∑ x : Fin d, |probVec ν x *
            (Real.log (probVec (kernelMap A hA m₂) x) -
              Real.log (probVec (kernelMap A hA m₁) x))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin d, (posLowerBound A)⁻¹ *
          |probVec (kernelMap A hA m₁) x - probVec (kernelMap A hA m₂) x| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (probVec_nonneg ν x)]
          have hlog := abs_log_sub_log_le_inv_mul_abs hA.posLowerBound_pos
            (posLowerBound_le_probVec_kernelMap A hA m₂ x)
            (posLowerBound_le_probVec_kernelMap A hA m₁ x)
          rw [abs_sub_comm (probVec (kernelMap A hA m₂) x)] at hlog
          calc
            probVec ν x * |Real.log (probVec (kernelMap A hA m₂) x) -
                Real.log (probVec (kernelMap A hA m₁) x)|
                ≤ 1 * ((posLowerBound A)⁻¹ *
                    |probVec (kernelMap A hA m₁) x - probVec (kernelMap A hA m₂) x|) :=
                  mul_le_mul (probVec_le_one ν x) hlog (abs_nonneg _) zero_le_one
            _ = (posLowerBound A)⁻¹ *
                  |probVec (kernelMap A hA m₁) x - probVec (kernelMap A hA m₂) x| := one_mul _
    _ = (posLowerBound A)⁻¹ * l1Dist (kernelMap A hA m₁) (kernelMap A hA m₂) := by
          rw [← Finset.mul_sum, l1Dist_def]
    _ ≤ (posLowerBound A)⁻¹ * l1Dist m₁ m₂ :=
          mul_le_mul_of_nonneg_left (l1Dist_kernelMap_le A hA m₁ m₂)
            (inv_nonneg.mpr hA.posLowerBound_pos.le)

private lemma abs_mul_log_sub_mul_log_le {δ a b : ℝ} (hδ : 0 < δ)
    (ha : a ∈ Set.Icc δ 1) (hb : b ∈ Set.Icc δ 1) :
    |a * Real.log a - b * Real.log b| ≤ (|Real.log δ| + 1) * |a - b| := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hderiv : ∀ t ∈ Set.Icc δ 1, HasDerivAt f (Real.log t + 1) t := by
    intro t ht
    have ht_pos : 0 < t := hδ.trans_le ht.1
    have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht_pos.ne')
    have hcancel : (1 : ℝ) * Real.log t + t * t⁻¹ = Real.log t + 1 := by
      rw [one_mul, mul_inv_cancel₀ ht_pos.ne']
    rw [hcancel] at h
    exact h
  have hbound : ∀ t ∈ Set.Icc δ 1, ‖deriv f t‖ ≤ |Real.log δ| + 1 := by
    intro t ht
    rw [(hderiv t ht).deriv, Real.norm_eq_abs]
    have hlog_le : Real.log t ≤ 0 := Real.log_nonpos (hδ.trans_le ht.1).le ht.2
    have hlog_ge : Real.log δ ≤ Real.log t := Real.log_le_log hδ ht.1
    have habs_log : |Real.log t| ≤ |Real.log δ| := by
      rw [abs_of_nonpos hlog_le, abs_of_nonpos (hlog_ge.trans hlog_le)]
      linarith
    calc
      |Real.log t + 1| ≤ |Real.log t| + |1| := abs_add_le _ _
      _ = |Real.log t| + 1 := by rw [abs_one]
      _ ≤ |Real.log δ| + 1 := by linarith
  have hdiff : ∀ t ∈ Set.Icc δ 1, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hderiv t ht).differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc δ 1) hb ha
  simpa only [f, Real.norm_eq_abs] using hmvt

/-- Lipschitz bound for `ν ↦ relEnt ν (kernelMap A hA m)` on uniformly nondegenerate measures. -/
theorem relEnt_sub_relEnt_left_le [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {δ : ℝ} (hδ : 0 < δ)
    {ν₁ ν₂ : ProbabilityMeasure (Fin d)} (m : ProbabilityMeasure (Fin d))
    (hν₁ : ∀ x : Fin d, δ ≤ probVec ν₁ x) (hν₂ : ∀ x : Fin d, δ ≤ probVec ν₂ x) :
    |relEnt ν₁ (kernelMap A hA m) - relEnt ν₂ (kernelMap A hA m)| ≤
      (|Real.log (posLowerBound A)| + |Real.log δ| + 1) * l1Dist ν₁ ν₂ := by
  have hdiff : relEnt ν₁ (kernelMap A hA m) - relEnt ν₂ (kernelMap A hA m) =
      ∑ x : Fin d,
        ((probVec ν₁ x * Real.log (probVec ν₁ x) - probVec ν₂ x * Real.log (probVec ν₂ x)) -
          (probVec ν₁ x - probVec ν₂ x) * Real.log (probVec (kernelMap A hA m) x)) := by
    rw [relEnt_eq_sum (probVec_kernelMap_pos A hA m),
      relEnt_eq_sum (probVec_kernelMap_pos A hA m), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : 0 < probVec ν₁ x := hδ.trans_le (hν₁ x)
    have h2 : 0 < probVec ν₂ x := hδ.trans_le (hν₂ x)
    have hq : 0 < probVec (kernelMap A hA m) x := probVec_kernelMap_pos A hA m x
    rw [Real.log_div h1.ne' hq.ne', Real.log_div h2.ne' hq.ne']
    ring
  rw [hdiff]
  calc
    |∑ x : Fin d,
        ((probVec ν₁ x * Real.log (probVec ν₁ x) - probVec ν₂ x * Real.log (probVec ν₂ x)) -
          (probVec ν₁ x - probVec ν₂ x) * Real.log (probVec (kernelMap A hA m) x))|
        ≤ ∑ x : Fin d,
            |(probVec ν₁ x * Real.log (probVec ν₁ x) - probVec ν₂ x * Real.log (probVec ν₂ x)) -
              (probVec ν₁ x - probVec ν₂ x) * Real.log (probVec (kernelMap A hA m) x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin d,
          (|Real.log (posLowerBound A)| + |Real.log δ| + 1) * |probVec ν₁ x - probVec ν₂ x| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hterm1 := abs_mul_log_sub_mul_log_le hδ
            ⟨hν₁ x, probVec_le_one ν₁ x⟩ ⟨hν₂ x, probVec_le_one ν₂ x⟩
          have hlog_q_le : Real.log (probVec (kernelMap A hA m) x) ≤ 0 :=
            Real.log_nonpos (probVec_nonneg _ _) (probVec_le_one _ _)
          have hlog_q_ge : Real.log (posLowerBound A) ≤ Real.log (probVec (kernelMap A hA m) x) :=
            Real.log_le_log hA.posLowerBound_pos (posLowerBound_le_probVec_kernelMap A hA m x)
          have habs_log_q :
              |Real.log (probVec (kernelMap A hA m) x)| ≤ |Real.log (posLowerBound A)| := by
            rw [abs_of_nonpos hlog_q_le, abs_of_nonpos (hlog_q_ge.trans hlog_q_le)]
            linarith
          have hterm2 :
              |(probVec ν₁ x - probVec ν₂ x) * Real.log (probVec (kernelMap A hA m) x)| ≤
                |Real.log (posLowerBound A)| * |probVec ν₁ x - probVec ν₂ x| := by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right habs_log_q (abs_nonneg _)
          calc
            |(probVec ν₁ x * Real.log (probVec ν₁ x) - probVec ν₂ x * Real.log (probVec ν₂ x)) -
                (probVec ν₁ x - probVec ν₂ x) * Real.log (probVec (kernelMap A hA m) x)|
                ≤ |probVec ν₁ x * Real.log (probVec ν₁ x) -
                    probVec ν₂ x * Real.log (probVec ν₂ x)| +
                  |(probVec ν₁ x - probVec ν₂ x) *
                    Real.log (probVec (kernelMap A hA m) x)| := abs_sub _ _
            _ ≤ (|Real.log δ| + 1) * |probVec ν₁ x - probVec ν₂ x| +
                  |Real.log (posLowerBound A)| * |probVec ν₁ x - probVec ν₂ x| :=
                add_le_add hterm1 hterm2
            _ = (|Real.log (posLowerBound A)| + |Real.log δ| + 1) *
                  |probVec ν₁ x - probVec ν₂ x| := by ring
    _ = (|Real.log (posLowerBound A)| + |Real.log δ| + 1) * l1Dist ν₁ ν₂ := by
          rw [← Finset.mul_sum, l1Dist_def]

/-- Joint continuity of `(ν, m) ↦ relEnt ν (kernelMap A hA m)`. -/
@[fun_prop]
theorem continuous_relEnt_kernelMap (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    Continuous (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
      relEnt p.1 (kernelMap A hA p.2)) := by
  have heq : (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
        relEnt p.1 (kernelMap A hA p.2)) =
      fun p ↦ ∑ x : Fin d,
        (probVec p.1 x * Real.log (probVec p.1 x) -
          probVec p.1 x * Real.log (probVec (kernelMap A hA p.2) x)) := by
    ext ⟨ν, m⟩
    rw [relEnt_eq_sum (probVec_kernelMap_pos A hA m)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (probVec_nonneg ν x).eq_or_lt with hx0 | hxpos
    · rw [← hx0]; simp
    · rw [Real.log_div hxpos.ne' (probVec_kernelMap_pos A hA m x).ne']
      ring
  rw [heq]
  refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
  have h1 : Continuous (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
      probVec p.1 x * Real.log (probVec p.1 x)) :=
    Real.continuous_mul_log.comp ((continuous_probVec x).comp continuous_fst)
  have h2 : Continuous (fun p : ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d) ↦
      probVec p.1 x * Real.log (probVec (kernelMap A hA p.2) x)) :=
    ((continuous_probVec x).comp continuous_fst).mul <|
      (((continuous_probVec x).comp (continuous_kernelMap A hA)).comp continuous_snd).log
        fun p ↦ (probVec_kernelMap_pos A hA p.2 x).ne'
  exact h1.sub h2

end RelativeEntropy

/-! ### 4. Controlled Trajectories and Rate Function -/

section ControlledTrajectories

variable {d : ℕ}

/-- A continuous path `M : C(ℝ≥0, ProbabilityMeasure (Fin d))` solves the controlled ODE
`M(t) = m - ∫_0^t η(s) ds + ∫_0^t M(s) ds` (`eq:Meq`) for measurable control `η`. -/
def SolvesControlEq (m : ProbabilityMeasure (Fin d)) (η : ℝ → ProbabilityMeasure (Fin d))
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) : Prop :=
  Measurable η ∧
    ∀ (t : ℝ≥0) (x : Fin d),
      probVec (M t) x = probVec m x -
        (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) +
        ∫ s in (0 : ℝ)..(t : ℝ), probVec (M s.toNNReal) x

/-- Unfolding formula for `SolvesControlEq`. -/
lemma solvesControlEq_def (m : ProbabilityMeasure (Fin d)) (η : ℝ → ProbabilityMeasure (Fin d))
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    SolvesControlEq m η M =
      (Measurable η ∧
        ∀ (t : ℝ≥0) (x : Fin d),
          probVec (M t) x = probVec m x -
            (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) +
            ∫ s in (0 : ℝ)..(t : ℝ), probVec (M s.toNNReal) x) := rfl

/-- The set `𝒰(m)` of admissible controls `η : ℝ → ProbabilityMeasure (Fin d)` admitting a
`ProbabilityMeasure (Fin d)`-valued solution `M` to `eq:Meq`. -/
def AdmissibleControls (m : ProbabilityMeasure (Fin d)) : Set (ℝ → ProbabilityMeasure (Fin d)) :=
  {η | ∃ M : C(ℝ≥0, ProbabilityMeasure (Fin d)), SolvesControlEq m η M}

/-- Unfolding formula for `AdmissibleControls`. -/
lemma admissibleControls_def (m : ProbabilityMeasure (Fin d)) :
    AdmissibleControls m = {η | ∃ M : C(ℝ≥0, ProbabilityMeasure (Fin d)), SolvesControlEq m η M} :=
  rfl

private lemma intervalIntegrable_probVec_control {η : ℝ → ProbabilityMeasure (Fin d)}
    (hη : Measurable η) (x : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ probVec (η s) x) volume a b := by
  have hm : AEStronglyMeasurable (fun s ↦ probVec (η s) x) (volume.restrict (uIoc a b)) :=
    ((measurable_probVec x).comp hη).aestronglyMeasurable
  have hbd : ∀ᵐ s ∂(volume.restrict (uIoc a b)), ‖probVec (η s) x‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]
      exact probVec_le_one _ _
  have : Fact (volume (uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
  exact intervalIntegrable_iff.mpr (Integrable.of_bound hm 1 hbd)

private lemma intervalIntegrable_probVec_path (M : C(ℝ≥0, ProbabilityMeasure (Fin d)))
    (x : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ probVec (M s.toNNReal) x) volume a b :=
  ((continuous_probVec x).comp (M.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b

/-- Every solution of `SolvesControlEq m η M` starts at `M 0 = m`. -/
lemma SolvesControlEq.eval_zero {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h : SolvesControlEq m η M) : M 0 = m := by
  refine ext_probVec fun x ↦ ?_
  simpa only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, add_zero] using h.2 0 x

/-- Uniqueness of the controlled trajectory `M` for fixed initial state `m` and control `η`. -/
theorem SolvesControlEq.unique {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M₁ M₂ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h₁ : SolvesControlEq m η M₁) (h₂ : SolvesControlEq m η M₂) : M₁ = M₂ := by
  ext T : 1
  have hdist_zero : l1Dist (M₁ T) (M₂ T) = 0 := by
    let f : ℝ → ℝ := fun t ↦ l1Dist (M₁ t.toNNReal) (M₂ t.toNNReal)
    have hf_cont : ContinuousOn f (Set.Icc 0 (T : ℝ)) :=
      (continuous_l1Dist.comp
        ((M₁.continuous.comp continuous_real_toNNReal).prodMk
          (M₂.continuous.comp continuous_real_toNNReal))).continuousOn
    have hgron : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), f t ≤ 0 + 1 * ∫ s in (0 : ℝ)..t, f s := by
      intro t ht
      let t' : ℝ≥0 := ⟨t, ht.1⟩
      have ht' : t.toNNReal = t' := Real.toNNReal_of_nonneg ht.1
      have hcoord (y : Fin d) :
          probVec (M₁ t') y - probVec (M₂ t') y =
            ∫ s in (0 : ℝ)..t, (probVec (M₁ s.toNNReal) y - probVec (M₂ s.toNNReal) y) := by
        have e1 : probVec (M₁ t') y = probVec m y -
            (∫ s in (0 : ℝ)..t, probVec (η s) y) +
            ∫ s in (0 : ℝ)..t, probVec (M₁ s.toNNReal) y := h₁.2 t' y
        have e2 : probVec (M₂ t') y = probVec m y -
            (∫ s in (0 : ℝ)..t, probVec (η s) y) +
            ∫ s in (0 : ℝ)..t, probVec (M₂ s.toNNReal) y := h₂.2 t' y
        have hsub : probVec (M₁ t') y - probVec (M₂ t') y =
            (∫ s in (0 : ℝ)..t, probVec (M₁ s.toNNReal) y) -
              ∫ s in (0 : ℝ)..t, probVec (M₂ s.toNNReal) y := by
          rw [e1, e2]
          ring
        rw [hsub, ← intervalIntegral.integral_sub (intervalIntegrable_probVec_path M₁ y 0 t)
          (intervalIntegrable_probVec_path M₂ y 0 t)]
      calc
        f t = ∑ y : Fin d, |probVec (M₁ t') y - probVec (M₂ t') y| := by
              simp only [f, l1Dist_def, ht']
        _ = ∑ y : Fin d, |∫ s in (0 : ℝ)..t,
              (probVec (M₁ s.toNNReal) y - probVec (M₂ s.toNNReal) y)| := by
              refine Finset.sum_congr rfl fun y _ ↦ by rw [hcoord y]
        _ ≤ ∑ y : Fin d, ∫ s in (0 : ℝ)..t,
              |probVec (M₁ s.toNNReal) y - probVec (M₂ s.toNNReal) y| :=
              Finset.sum_le_sum fun y _ ↦ intervalIntegral.abs_integral_le_integral_abs ht.1
        _ = ∫ s in (0 : ℝ)..t, ∑ y : Fin d,
              |probVec (M₁ s.toNNReal) y - probVec (M₂ s.toNNReal) y| :=
              (intervalIntegral.integral_finsetSum fun y _ ↦
                ((intervalIntegrable_probVec_path M₁ y 0 t).sub
                  (intervalIntegrable_probVec_path M₂ y 0 t)).abs).symm
        _ = 0 + 1 * ∫ s in (0 : ℝ)..t, f s := by simp only [f, l1Dist_def, zero_add, one_mul]
    have hle := PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
      hf_cont zero_le_one hgron (T : ℝ) ⟨T.2, le_rfl⟩
    simp only [zero_mul, f, Real.toNNReal_coe] at hle
    exact le_antisymm hle (l1Dist_nonneg _ _)
  exact l1Dist_eq_zero_iff.mp hdist_zero

/-- The constant trajectory `M(t) = m` solves `SolvesControlEq m (fun _ ↦ m)`. -/
lemma solvesControlEq_const (m : ProbabilityMeasure (Fin d)) :
    SolvesControlEq m (fun _ ↦ m) (ContinuousMap.const ℝ≥0 m) := by
  refine ⟨measurable_const, fun t x ↦ ?_⟩
  simp only [ContinuousMap.const_apply]
  ring

/-- `AdmissibleControls m` is nonempty for every probability measure `m`. -/
lemma admissibleControls_nonempty (m : ProbabilityMeasure (Fin d)) :
    (AdmissibleControls m).Nonempty :=
  ⟨fun _ ↦ m, ContinuousMap.const ℝ≥0 m, solvesControlEq_const m⟩

/-- Every solution of `SolvesControlEq` is `2`-Lipschitz in `l1Dist`. -/
theorem SolvesControlEq.lipschitz {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h : SolvesControlEq m η M) (t s : ℝ≥0) :
    l1Dist (M t) (M s) ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
  have hle_case (a b : ℝ≥0) (hab : a ≤ b) : l1Dist (M b) (M a) ≤ 2 * ((b : ℝ) - (a : ℝ)) := by
    have hcoord (x : Fin d) :
        probVec (M b) x - probVec (M a) x =
          ∫ u in (a : ℝ)..(b : ℝ), (probVec (M u.toNNReal) x - probVec (η u) x) := by
      have eb := h.2 b x
      have ea := h.2 a x
      have hM_sub := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_probVec_path M x 0 a) (intervalIntegrable_probVec_path M x a b)
      have hη_sub := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_probVec_control h.1 x 0 a)
        (intervalIntegrable_probVec_control h.1 x a b)
      rw [intervalIntegral.integral_sub (intervalIntegrable_probVec_path M x a b)
        (intervalIntegrable_probVec_control h.1 x a b), eb, ea, ← hM_sub, ← hη_sub]
      ring
    have hint_l1 : IntervalIntegrable (fun u : ℝ ↦ l1Dist (M u.toNNReal) (η u)) volume a b := by
      have hsum := IntervalIntegrable.sum (μ := volume) (a := (a : ℝ)) (b := (b : ℝ))
        (Finset.univ : Finset (Fin d))
        (f := fun (x : Fin d) (u : ℝ) ↦ |probVec (M u.toNNReal) x - probVec (η u) x|)
        fun x _ ↦ ((intervalIntegrable_probVec_path M x a b).sub
          (intervalIntegrable_probVec_control h.1 x a b)).abs
      have hfn : (∑ x : Fin d, fun u : ℝ ↦ |probVec (M u.toNNReal) x - probVec (η u) x|) =
          fun u : ℝ ↦ l1Dist (M u.toNNReal) (η u) := by
        ext u; simp [l1Dist_def]
      rwa [hfn] at hsum
    calc
      l1Dist (M b) (M a)
          = ∑ x : Fin d, |∫ u in (a : ℝ)..(b : ℝ),
              (probVec (M u.toNNReal) x - probVec (η u) x)| := by
            simp only [l1Dist_def, hcoord]
      _ ≤ ∑ x : Fin d, ∫ u in (a : ℝ)..(b : ℝ),
            |probVec (M u.toNNReal) x - probVec (η u) x| :=
            Finset.sum_le_sum fun x _ ↦
              intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_le_coe.mpr hab)
      _ = ∫ u in (a : ℝ)..(b : ℝ), l1Dist (M u.toNNReal) (η u) := by
            simp only [l1Dist_def]
            exact (intervalIntegral.integral_finsetSum fun x _ ↦
              ((intervalIntegrable_probVec_path M x a b).sub
                (intervalIntegrable_probVec_control h.1 x a b)).abs).symm
      _ ≤ ∫ _u in (a : ℝ)..(b : ℝ), (2 : ℝ) :=
            intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hab) hint_l1
              intervalIntegrable_const fun u _ ↦ l1Dist_le_two _ _
      _ = 2 * ((b : ℝ) - (a : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] using hle_case s t hst
  · rw [l1Dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact hle_case t s hts

/-- Pointwise convex mixture `(1 - κ) M₁ + κ M₂` of two continuous `ProbabilityMeasure (Fin d)`
paths. -/
noncomputable def probMixPath (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (M₁ M₂ : C(ℝ≥0, ProbabilityMeasure (Fin d))) : C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
  (⟨fun p ↦ probMix κ hκ p.1 p.2, continuous_probMix κ hκ⟩ :
      C(ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d), ProbabilityMeasure (Fin d))).comp
    (M₁.prodMk M₂)

/-- Pointwise evaluation of `probMixPath`. -/
@[simp]
lemma probMixPath_apply (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1)
    (M₁ M₂ : C(ℝ≥0, ProbabilityMeasure (Fin d))) (t : ℝ≥0) :
    probMixPath κ hκ M₁ M₂ t = probMix κ hκ (M₁ t) (M₂ t) := rfl

/-- Convex combinations preserve `SolvesControlEq` (`eq:mkappacomb`). -/
theorem SolvesControlEq.convex_comb {m₁ m₂ : ProbabilityMeasure (Fin d)}
    {η₁ η₂ : ℝ → ProbabilityMeasure (Fin d)} {M₁ M₂ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h₁ : SolvesControlEq m₁ η₁ M₁) (h₂ : SolvesControlEq m₂ η₂ M₂)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    SolvesControlEq (probMix κ hκ m₁ m₂)
      (fun s ↦ probMix κ hκ (η₁ s) (η₂ s))
      (probMixPath κ hκ M₁ M₂) := by
  refine ⟨?_, fun t x ↦ ?_⟩
  · rw [measurable_iff_forall_probVec]
    intro x
    simp only [probVec_probMix]
    exact (((measurable_probVec x).comp h₁.1).const_mul (1 - κ)).add
      (((measurable_probVec x).comp h₂.1).const_mul κ)
  · simp only [probMixPath_apply, probVec_probMix]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_probVec_control h₁.1 x 0 t).const_mul (1 - κ))
        ((intervalIntegrable_probVec_control h₂.1 x 0 t).const_mul κ),
      intervalIntegral.integral_add
        ((intervalIntegrable_probVec_path M₁ x 0 t).const_mul (1 - κ))
        ((intervalIntegrable_probVec_path M₂ x 0 t).const_mul κ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h₁.2 t x, h₂.2 t x]
    ring

/-- Exponential integration-by-parts identity for any controlled trajectory:
`∫ s in Ioi 0, exp (-s) * probVec (η s) x = probVec m x`. -/
theorem SolvesControlEq.integral_exp_neg_probVec {m : ProbabilityMeasure (Fin d)}
    {η : ℝ → ProbabilityMeasure (Fin d)} {M : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (h : SolvesControlEq m η M) (x : Fin d) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probVec (η s) x = probVec m x := by
  let g : ℝ → ℝ := fun s ↦ probVec (M s.toNNReal) x
  let u : ℝ → ℝ := fun s ↦ probVec (η s) x
  have hfinite (T : ℝ) (hT : 0 ≤ T) :
      ∫ s in (0 : ℝ)..T, Real.exp (-s) * u s = probVec m x - Real.exp (-T) * g T := by
    let φ : ℝ → ℝ := fun s ↦ g s - u s
    have hφ_int : IntervalIntegrable φ volume 0 T :=
      (intervalIntegrable_probVec_path M x 0 T).sub (intervalIntegrable_probVec_control h.1 x 0 T)
    let H : ℝ → ℝ := fun r ↦ probVec m x + ∫ s in (0 : ℝ)..r, φ s
    have hH_eq : ∀ r ∈ Set.uIcc (0 : ℝ) T, H r = g r := by
      intro r hr
      rw [Set.uIcc_of_le hT] at hr
      let r' : ℝ≥0 := ⟨r, hr.1⟩
      have hr' : r.toNNReal = r' := Real.toNNReal_of_nonneg hr.1
      have hsub := intervalIntegral.integral_sub
        (intervalIntegrable_probVec_path M x 0 r) (intervalIntegrable_probVec_control h.1 x 0 r)
      have heq : probVec (M r') x = probVec m x -
          (∫ s in (0 : ℝ)..r, probVec (η s) x) +
          ∫ s in (0 : ℝ)..r, probVec (M s.toNNReal) x := h.2 r' x
      dsimp only [H, φ, g, u]
      rw [hsub, hr', heq]
      ring
    have hH_ac : AbsolutelyContinuousOnInterval H 0 T := by
      have hprim : AbsolutelyContinuousOnInterval (fun r ↦ ∫ s in (0 : ℝ)..r, φ s) 0 T :=
        hφ_int.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ probVec m x) 0 T :=
        (contDiff_const (c := probVec m x)).contDiffOn.absolutelyContinuousOnInterval
      exact hconst.add hprim
    have hE_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (-r)) 0 T := by
      have hcd : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-r)) := by fun_prop
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
    let G : ℝ → ℝ := fun r ↦ Real.exp (-r) * H r
    have hG_ac : AbsolutelyContinuousOnInterval G 0 T :=
      (AbsolutelyContinuousOnInterval.prodMk hE_ac hH_ac).comp_of_contDiffAt
        fun _ _ ↦ contDiff_mul.contDiffAt
    have hder : ∀ᵐ r, r ∈ Set.uIoc (0 : ℝ) T → HasDerivAt G (-(Real.exp (-r) * u r)) r := by
      filter_upwards [hφ_int.ae_hasDerivAt_integral] with r hr hmem
      have hmem' : r ∈ Set.uIcc (0 : ℝ) T := Set.uIoc_subset_uIcc hmem
      have hdI : HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, φ s) (φ r) r :=
        hr hmem' 0 Set.left_mem_uIcc
      have hdH : HasDerivAt H (φ r) r := hdI.const_add (probVec m x)
      have hdE : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-r) * (-1)) r :=
        (hasDerivAt_id r).neg.exp
      have hprod : HasDerivAt G (Real.exp (-r) * (-1) * H r + Real.exp (-r) * φ r) r :=
        hdE.mul hdH
      have hHr : H r = g r := hH_eq r hmem'
      convert hprod using 1
      dsimp only [φ]
      rw [hHr]
      ring
    have hftc : ∫ r in (0 : ℝ)..T, -(Real.exp (-r) * u r) = G T - G 0 :=
      hG_ac.integral_eq_sub_of_ae_hasDerivAt hder
    have hG0 : G 0 = probVec m x := by simp [G, H]
    have hGT : G T = Real.exp (-T) * g T := by
      simp only [G, hH_eq T Set.right_mem_uIcc]
    rw [intervalIntegral.integral_neg, hG0, hGT] at hftc
    linarith
  have hint : IntegrableOn (fun s ↦ Real.exp (-s) * u s) (Set.Ioi (0 : ℝ)) volume := by
    have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi (0 : ℝ)) volume := by
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    refine hexp.mono' ?_ ?_
    · exact (Real.continuous_exp.comp continuous_neg).measurable.aestronglyMeasurable.mul
        ((measurable_probVec x).comp h.1).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (probVec_nonneg _ _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (probVec_le_one _ _)
  have htend1 : Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, Real.exp (-s) * u s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * u s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have htend_rem : Tendsto (fun T : ℝ ↦ Real.exp (-T) * g T) atTop (𝓝 0) := by
    refine squeeze_zero (fun T ↦ mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ _))
      (fun T ↦ mul_le_of_le_one_right (Real.exp_pos _).le (probVec_le_one _ _)) ?_
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htend2 : Tendsto (fun T : ℝ ↦ probVec m x - Real.exp (-T) * g T) atTop
      (𝓝 (probVec m x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_rem
  have hev : (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, Real.exp (-s) * u s) =ᶠ[atTop]
      fun T : ℝ ↦ probVec m x - Real.exp (-T) * g T :=
    Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ hfinite T hT⟩
  exact tendsto_nhds_unique (htend1.congr' hev) htend2

/-- Discounted relative-entropy cost of a controlled trajectory `(η, M)` (`def:ratefunction1`). -/
noncomputable def controlCost (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal))

/-- Unfolding formula for `controlCost`. -/
lemma controlCost_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    controlCost A hA η M =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal)) :=
  rfl

/-- Integrability of the discounted relative-entropy integrand for any measurable control `η`. -/
lemma integrableOn_controlCost_integrand [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {η : ℝ → ProbabilityMeasure (Fin d)} (hη : Measurable η)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * (-Real.log (posLowerBound A)))
      (Set.Ioi (0 : ℝ)) volume :=
    (by simpa only [neg_one_mul] using
      integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ) :
        IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) volume).mul_const _
  have hmeas_rel : Measurable (fun s : ℝ ↦ relEnt (η s) (kernelMap A hA (M s.toNNReal))) := by
    have heq : (fun s : ℝ ↦ relEnt (η s) (kernelMap A hA (M s.toNNReal))) =
        fun s ↦ ∑ x : Fin d, probVec (η s) x *
          Real.log (probVec (η s) x / probVec (kernelMap A hA (M s.toNNReal)) x) := by
      ext s; exact relEnt_eq_sum (probVec_kernelMap_pos A hA (M s.toNNReal))
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    have h1 : Measurable (fun s ↦ probVec (η s) x) := (measurable_probVec x).comp hη
    have h2 : Measurable (fun s : ℝ ↦ probVec (kernelMap A hA (M s.toNNReal)) x) :=
      ((continuous_probVec x).comp
        ((continuous_kernelMap A hA).comp (M.continuous.comp continuous_real_toNNReal))).measurable
    exact h1.mul (Real.measurable_log.comp (h1.div h2))
  refine hexp.mono' ?_ ?_
  · exact (Real.continuous_exp.comp continuous_neg).measurable.aestronglyMeasurable.mul
      hmeas_rel.aestronglyMeasurable
  · refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (relEnt_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (relEnt_le_neg_log_of_pos A hA _ _) (Real.exp_pos _).le

/-- The discounted control cost is always nonnegative. -/
lemma controlCost_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    0 ≤ controlCost A hA η M :=
  integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)

/-- The discounted control cost is uniformly bounded above by `-Real.log (posLowerBound A)`. -/
lemma controlCost_le_neg_log [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (η : ℝ → ProbabilityMeasure (Fin d))
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    controlCost A hA η M ≤ -Real.log (posLowerBound A) := by
  have hlog_nn : 0 ≤ -Real.log (posLowerBound A) :=
    neg_nonneg.mpr (Real.log_nonpos hA.posLowerBound_pos.le hA.posLowerBound_le_one)
  by_cases hint : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal)))
      (Set.Ioi (0 : ℝ)) volume
  · have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * (-Real.log (posLowerBound A)))
        (Set.Ioi (0 : ℝ)) volume :=
      (by simpa only [neg_one_mul] using
        integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ) :
          IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) volume).mul_const _
    calc
      controlCost A hA η M
          ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * (-Real.log (posLowerBound A)) :=
            integral_mono hint hdom fun s ↦
              mul_le_mul_of_nonneg_left (relEnt_le_neg_log_of_pos A hA _ _) (Real.exp_pos _).le
      _ = (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s)) * (-Real.log (posLowerBound A)) :=
            integral_mul_const _ _
      _ = -Real.log (posLowerBound A) := by rw [integral_exp_neg_Ioi_zero, one_mul]
  · rw [controlCost_def, integral_undef hint]
    exact hlog_nn

/-- The large deviation rate function `I(m)` (`def:ratefunction1`). -/
noncomputable def rateFun (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) : ℝ :=
  sInf {c : ℝ | ∃ (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))),
    SolvesControlEq m η M ∧ c = controlCost A hA η M}

/-- Unfolding formula for `rateFun`. -/
lemma rateFun_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) :
    rateFun A hA m =
      sInf {c : ℝ | ∃ (η : ℝ → ProbabilityMeasure (Fin d))
        (M : C(ℝ≥0, ProbabilityMeasure (Fin d))),
        SolvesControlEq m η M ∧ c = controlCost A hA η M} := rfl

/-- The `ℝ≥0∞`-valued rate function `ENNReal.ofReal (rateFun A hA m)`. -/
noncomputable def rateFunENNReal (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (rateFun A hA m)

/-- Unfolding formula for `rateFunENNReal`. -/
lemma rateFunENNReal_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) :
    rateFunENNReal A hA m = ENNReal.ofReal (rateFun A hA m) := rfl

/-- The rate function `rateFun` is nonnegative. -/
lemma rateFun_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) : 0 ≤ rateFun A hA m := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨η, M, _, rfl⟩
  exact controlCost_nonneg A hA η M

/-- Every admissible trajectory's cost upper-bounds `rateFun A hA m`. -/
lemma rateFun_le_controlCost (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    {m : ProbabilityMeasure (Fin d)} {η : ℝ → ProbabilityMeasure (Fin d)}
    {M : C(ℝ≥0, ProbabilityMeasure (Fin d))} (h : SolvesControlEq m η M) :
    rateFun A hA m ≤ controlCost A hA η M := by
  refine csInf_le ⟨0, ?_⟩ ⟨η, M, h, rfl⟩
  rintro c ⟨η', M', _, rfl⟩
  exact controlCost_nonneg A hA η' M'

/-- The rate function is uniformly bounded above by `-Real.log (posLowerBound A)`. -/
lemma rateFun_le_neg_log [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) :
    rateFun A hA m ≤ -Real.log (posLowerBound A) :=
  (rateFun_le_controlCost A hA (solvesControlEq_const m)).trans
    (controlCost_le_neg_log A hA _ _)

/-- The rate function vanishes at the stationary distribution `stationaryDist A hA`. -/
@[simp]
lemma rateFun_stationaryDist_eq_zero [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    rateFun A hA (stationaryDist A hA) = 0 := by
  refine le_antisymm ?_ (rateFun_nonneg A hA _)
  calc
    rateFun A hA (stationaryDist A hA)
        ≤ controlCost A hA (fun _ ↦ stationaryDist A hA)
            (ContinuousMap.const ℝ≥0 (stationaryDist A hA)) :=
          rateFun_le_controlCost A hA (solvesControlEq_const (stationaryDist A hA))
    _ = 0 := by simp [controlCost_def]

/-- For every `ε > 0`, there exists an admissible trajectory whose cost is strictly less than
`rateFun A hA m + ε`. -/
lemma exists_admissible_controlCost_lt (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (m : ProbabilityMeasure (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))),
      SolvesControlEq m η M ∧ controlCost A hA η M < rateFun A hA m + ε := by
  let S : Set ℝ := {c : ℝ | ∃ (η : ℝ → ProbabilityMeasure (Fin d))
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))), SolvesControlEq m η M ∧ c = controlCost A hA η M}
  have hne : S.Nonempty :=
    ⟨controlCost A hA (fun _ ↦ m) (ContinuousMap.const ℝ≥0 m),
      fun _ ↦ m, ContinuousMap.const ℝ≥0 m, solvesControlEq_const m, rfl⟩
  obtain ⟨c, ⟨η, M, hsol, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
  exact ⟨η, M, hsol, hlt⟩

end ControlledTrajectories

end Papers.arxiv_2205_09291
