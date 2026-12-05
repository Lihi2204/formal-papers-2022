module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2205_09291.ControlledPaths
public import Papers.arxiv_2205_09291.RateGoodness
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Tightness and Compact Support of Controlled Tuples (`lem:lemtight`)

This module formalizes Section 2.1 of Budhiraja and Waterbury
(`arXiv:2205.09291v1`):

1. **Product path-and-measure carrier (`LimitSpace`, `controlledTuple`, `controlledTupleLaw`)**:
   the canonical 5-tuple `(Ľ^n, Λ̌^n, γ^n, β^n, θ^n)` in
   `C(ℝ≥0, ProbabilityMeasure (Fin d)) × LocallyFiniteMeasure (Fin d × ℝ≥0)` paired with three
   copies of `ProbabilityMeasure (Fin d × ℝ≥0)`, its measurability, and pathwise integration
   identities.
2. **Tightness (`lem:lemtight`)**: `isTightMeasureSet_stepWeightRevMeasure`,
   `isCompact_setOf_lipschitz_paths`, `isTightMeasureSet_controlledTuple`, and
   `isCompact_closure_range_controlledTupleLaw`.

## Main declarations

- `Papers.arxiv_2205_09291.LimitSpace`, `controlledTuple`, `controlledTupleLaw`
- `Papers.arxiv_2205_09291.integral_stepWeightRevMeasure`,
  `integral_swap_compProd_stepWeightRev`, `integral_revActionMeasure`
- `Papers.arxiv_2205_09291.isTightMeasureSet_stepWeightRevMeasure`,
  `isCompact_setOf_lipschitz_paths`, `compactLimitSet`, `isCompact_compactLimitSet`,
  `controlledTuple_mem_compactLimitSet`, `isTightMeasureSet_controlledTuple`,
  `isCompact_closure_range_controlledTupleLaw`

## Source correspondence

- Section 2.1: `isTightMeasureSet_stepWeightRevMeasure`,
  `isCompact_setOf_lipschitz_paths`, `isTightMeasureSet_controlledTuple`,
  `isCompact_closure_range_controlledTupleLaw`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_09291

local instance instSecondCountableProbProdFinNNReal {d : ℕ} :
    SecondCountableTopology (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  MeasureTheory.ProbabilityMeasure.instSecondCountableTopology

local instance instBorelSpaceProbProdFinNNReal {d : ℕ} :
    BorelSpace (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

/-! ### 1. Product Carrier `LimitSpace`, `controlledTuple`, and Pathwise Integral Formulas -/

section Carrier

variable {d : ℕ}

/-- Canonical 5-tuple target space for the time-reversed controlled paths and random measures
`(Ľ^n, Λ̌^n, γ^n, β^n, θ^n)` (`lem:lemtight`). -/
abbrev LimitSpace (d : ℕ) : Type :=
  C(ℝ≥0, ProbabilityMeasure (Fin d)) ×
    LocallyFiniteMeasure (Fin d × ℝ≥0) ×
    ProbabilityMeasure (Fin d × ℝ≥0) ×
    ProbabilityMeasure (Fin d × ℝ≥0) ×
    ProbabilityMeasure (Fin d × ℝ≥0)

/-- The controlled 5-tuple `(Ľ^n, Λ̌^n, γ^n, β^n, θ^n)` evaluated at sample point `ω`
(`lem:lemtight`). -/
@[expose] noncomputable def controlledTuple (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (hn : 1 ≤ n) {Ω : Type*}
    (Y : Fin (n + 1) → Ω → Fin d) (μ : Fin n → Ω → ProbabilityMeasure (Fin d))
    (ω : Ω) : LimitSpace d :=
  (revInterpEmp (fun i ↦ Y i ω),
    revActionMeasure n (fun i ↦ Y i ω),
    gammaMeasure n hn (fun i ↦ Y i ω),
    betaMeasure n hn (fun k ↦ μ k ω),
    thetaMeasure A hA n hn (fun i ↦ Y i ω))

/-- Unfolding formula for `controlledTuple`. -/
lemma controlledTuple_def (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (hn : 1 ≤ n) {Ω : Type*}
    (Y : Fin (n + 1) → Ω → Fin d) (μ : Fin n → Ω → ProbabilityMeasure (Fin d))
    (ω : Ω) :
    controlledTuple A hA n hn Y μ ω =
      (revInterpEmp (fun i ↦ Y i ω),
        revActionMeasure n (fun i ↦ Y i ω),
        gammaMeasure n hn (fun i ↦ Y i ω),
        betaMeasure n hn (fun k ↦ μ k ω),
        thetaMeasure A hA n hn (fun i ↦ Y i ω)) :=
  rfl

private lemma measurable_betaMeasure_process {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hμ : ∀ k : Fin n, Measurable (μ k)) :
    Measurable (fun ω ↦ betaMeasure n hn (fun k ↦ μ k ω)) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_)
  let idx : ℝ≥0 → Fin n := fun s ↦
    ⟨min (timeIndex (timeNode n - (s : ℝ))) (n - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
  have hidx : Measurable idx :=
    (measurable_from_nat (f := fun m : ℕ ↦
      (⟨min m (n - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt hn zero_lt_one)⟩ : Fin n))).comp
      (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe))
  have hS_decomp (ω : Ω) :
      (betaMeasure n hn (fun k ↦ μ k ω) : Measure (Fin d × ℝ≥0)) S =
        ∑ x : Fin d, ∑ k : Fin n,
          ENNReal.ofReal (probVec (μ k ω) x) *
            stepWeightRevMeasure n hn ((Prod.mk x ⁻¹' S) ∩ (idx ⁻¹' {k})) := by
    have hpre : S = ⋃ x : Fin d, ({x} ×ˢ (Prod.mk x ⁻¹' S)) := by ext ⟨x, s⟩; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d ↦
        ({x} ×ˢ (Prod.mk x ⁻¹' S))) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hxy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    have hm (x : Fin d) : MeasurableSet ({x} ×ˢ (Prod.mk x ⁻¹' S)) :=
      (measurableSet_singleton x).prod (hS.preimage (measurable_const.prodMk measurable_id))
    conv_lhs => rw [hpre]
    rw [measure_iUnion hdisj hm, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    set B : Set ℝ≥0 := Prod.mk x ⁻¹' S
    have hB : MeasurableSet B := hS.preimage (measurable_const.prodMk measurable_id)
    have hswap : Prod.swap ⁻¹' ({x} ×ˢ B) = B ×ˢ {x} := by ext ⟨s, y⟩; simp [and_comm]
    rw [betaMeasure_def, Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hB),
      hswap, Measure.compProd_apply_prod hB (measurableSet_singleton x)]
    have hsplit : B = ⋃ k : Fin n, (B ∩ (idx ⁻¹' {k})) := by ext s; simp
    have hdisj_k : Pairwise (Function.onFun Disjoint fun k : Fin n ↦ B ∩ (idx ⁻¹' {k})) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro s ⟨_, h1⟩ ⟨_, h2⟩
      exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hmk (k : Fin n) : MeasurableSet (B ∩ (idx ⁻¹' {k})) :=
      hB.inter (hidx (measurableSet_singleton k))
    conv_lhs => rw [hsplit]
    rw [lintegral_iUnion hmk hdisj_k, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : Set.EqOn
        (fun s : ℝ≥0 ↦ (revPiecewiseKernel n (fun m ↦ μ ⟨min m (n - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩ ω) s) {x})
        (fun _ ↦ ENNReal.ofReal (probVec (μ k ω) x)) (B ∩ (idx ⁻¹' {k})) := by
      intro s hs
      have hks : idx s = k := Set.mem_singleton_iff.mp hs.2
      simp only [revPiecewiseKernel_apply]
      change (μ (idx s) ω : Measure (Fin d)) {x} = _
      rw [hks, probVec_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [setLIntegral_congr_fun (hmk k) hcongr, setLIntegral_const]
  have hfun : (fun ω ↦ (betaMeasure n hn (fun k ↦ μ k ω) : Measure (Fin d × ℝ≥0)) S) =
      fun ω ↦ ∑ x : Fin d, ∑ k : Fin n, ENNReal.ofReal (probVec (μ k ω) x) *
        stepWeightRevMeasure n hn ((Prod.mk x ⁻¹' S) ∩ (idx ⁻¹' {k})) :=
    funext hS_decomp
  change Measurable fun ω ↦ (betaMeasure n hn (fun k ↦ μ k ω) : Measure (Fin d × ℝ≥0)) S
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      (ENNReal.measurable_ofReal.comp ((measurable_probVec x).comp (hμ k))).mul measurable_const

/-- Measurability of `controlledTuple` when the state sequence `Y` and control sequence `μ` are
measurable. -/
@[fun_prop]
theorem measurable_controlledTuple (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin (n + 1) → Ω → Fin d} (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hμ : ∀ k : Fin n, Measurable (μ k)) :
    Measurable (controlledTuple A hA n hn Y μ) := by
  have hY_path : Measurable (fun ω (i : Fin (n + 1)) ↦ Y i ω) := Measurable.of_eval hY
  refine ((measurable_of_countable (revInterpEmp (d := d) (n := n))).comp hY_path).prodMk ?_
  refine ((measurable_of_countable (revActionMeasure (d := d) n)).comp hY_path).prodMk ?_
  refine ((measurable_of_countable (gammaMeasure (d := d) n hn)).comp hY_path).prodMk ?_
  refine (measurable_betaMeasure_process hn hμ).prodMk ?_
  exact (measurable_of_countable (thetaMeasure A hA n hn)).comp hY_path

/-- The law of `controlledTuple A hA n hn Y μ` under `P` as a `ProbabilityMeasure (LimitSpace d)`.
-/
@[expose] noncomputable def controlledTupleLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin (n + 1) → Ω → Fin d) (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (hμ : ∀ k : Fin n, Measurable (μ k)) :
    ProbabilityMeasure (LimitSpace d) :=
  ⟨P.map (controlledTuple A hA n hn Y μ),
    ⟨by
      rw [Measure.map_apply (measurable_controlledTuple A hA hn hY hμ) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩

/-- Underlying measure of `controlledTupleLaw`. -/
lemma toMeasure_controlledTupleLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin (n + 1) → Ω → Fin d) (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (hμ : ∀ k : Fin n, Measurable (μ k)) :
    (controlledTupleLaw A hA hn P Y hY μ hμ : Measure (LimitSpace d)) =
      P.map (controlledTuple A hA n hn Y μ) :=
  rfl

/-- Bochner integration against `stepWeightRevMeasure n hn` for bounded measurable functions. -/
theorem integral_stepWeightRevMeasure {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ}
    (hf : Measurable f) :
    ∫ s, f s ∂stepWeightRevMeasure n hn =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..timeNode n,
        stepWeight (timeNode n - s) * f s.toNNReal := by
  let w : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
      Set.indicator (Set.Ioc (0 : ℝ) (timeNode n)) 1 s)
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (measurable_stepWeight.comp (measurable_const.sub measurable_id))).mul
      (measurable_const.indicator measurableSet_Ioc))
  have hw_lt : ∀ᵐ s ∂volume, w s < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [stepWeightRevMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw hw_lt]
  have hcongr : (fun s : ℝ ↦ (w s).toReal • f s.toNNReal) =
      Set.indicator (Set.Ioc (0 : ℝ) (timeNode n))
        (fun s : ℝ ↦ (n : ℝ)⁻¹ * (stepWeight (timeNode n - s) * f s.toNNReal)) := by
    ext s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (timeNode n)
    · simp only [w, hs, Set.indicator_of_mem, Pi.one_apply, mul_one, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (stepWeight_nonneg _)), mul_assoc]
    · simp [w, hs]
  rw [hcongr, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (timeNode_nonneg n), intervalIntegral.integral_const_mul]

/-- Bochner integration against `(stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map swap`.
-/
theorem integral_swap_compProd_stepWeightRev {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → ProbabilityMeasure (Fin d)) {g : Fin d × ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p : Fin d × ℝ≥0, |g p| ≤ C) :
    ∫ p, g p ∂((stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map Prod.swap) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..timeNode n,
        stepWeight (timeNode n - s) *
          ∑ x : Fin d, probVec (f (timeIndex (timeNode n - s))) x * g (x, s.toNNReal) := by
  rw [integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun q : ℝ≥0 × Fin d ↦ g q.swap)
      (stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f) := by
    refine Integrable.of_bound (hg.comp measurable_swap).aestronglyMeasurable (max C 0) ?_
    exact Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact (hC q.swap).trans (le_max_left _ _)
  rw [Measure.integral_compProd hint]
  have hinner (s : ℝ≥0) :
      ∫ x, g (x, s) ∂(revPiecewiseKernel n f s) =
        ∑ x : Fin d, probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * g (x, s) := by
    rw [revPiecewiseKernel_apply, integral_fintype Integrable.of_finite]
    simp [probVec_def, smul_eq_mul]
  simp_rw [Prod.swap_prod_mk, hinner]
  have hm : Measurable (fun s : ℝ≥0 ↦
      ∑ x : Fin d, probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * g (x, s)) :=
    Finset.measurable_sum Finset.univ fun x _ ↦
      ((measurable_probVec x).comp (measurable_from_nat.comp
        (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe)))).mul
        (hg.comp (measurable_const.prodMk measurable_id))
  have hbd (s : ℝ≥0) :
      |∑ x : Fin d, probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * g (x, s)| ≤ max C 0 := by
    calc
      |∑ x : Fin d, probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * g (x, s)|
          ≤ ∑ x : Fin d, |probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * g (x, s)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin d, probVec (f (timeIndex (timeNode n - (s : ℝ)))) x * max C 0 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (probVec_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left ((hC (x, s)).trans (le_max_left _ _))
              (probVec_nonneg _ _)
      _ = max C 0 := by rw [← Finset.sum_mul, sum_probVec_eq_one, one_mul]
  rw [integral_stepWeightRevMeasure hn hm]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le (timeNode_nonneg n)] at hs
  rw [Real.coe_toNNReal s hs.1.le]

/-- Bochner integral against `revActionMeasure n y` for bounded measurable functions. -/
theorem integral_revActionMeasure (n : ℕ) (y : Fin (n + 1) → Fin d)
    {g : Fin d × ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ p : Fin d × ℝ≥0, |g p| ≤ C) :
    ∫ p, g p ∂(revActionMeasure n y : Measure (Fin d × ℝ≥0)) =
      ∫ s in (0 : ℝ)..timeNode n,
        g (y ⟨min (timeIndex (timeNode n - s) + 1) n,
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, s.toNNReal) := by
  have hfin : IsFiniteMeasure
      ((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      Measure.restrict_apply' measurableSet_Ioc, Set.preimage_univ, Set.univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  rw [revActionMeasure_def, integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun q : ℝ≥0 × Fin d ↦ g q.swap)
      (((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) ⊗ₘ
        revPiecewiseKernel n (revDiracProb y)) := by
    refine Integrable.of_bound (hg.comp measurable_swap).aestronglyMeasurable (max C 0) ?_
    exact Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact (hC q.swap).trans (le_max_left _ _)
  rw [Measure.integral_compProd hint]
  have hinner (s : ℝ≥0) :
      ∫ x, g (x, s) ∂(revPiecewiseKernel n (revDiracProb y) s) =
        g (y ⟨min (timeIndex (timeNode n - (s : ℝ)) + 1) n,
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, s) := by
    rw [revPiecewiseKernel_apply, revDiracProb_def, ProbabilityMeasure.coe_mk]
    exact integral_dirac' (fun x ↦ g (x, s)) _
      (hg.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  simp_rw [Prod.swap_prod_mk, hinner]
  have hm_fn : Measurable (fun s : ℝ≥0 ↦
      g (y ⟨min (timeIndex (timeNode n - (s : ℝ)) + 1) n,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, s)) :=
    hg.comp (((measurable_from_nat (f := fun k : ℕ ↦
      y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)).comp
      (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe))).prodMk
      measurable_id)
  rw [integral_map measurable_real_toNNReal.aemeasurable hm_fn.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (timeNode_nonneg n)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le (timeNode_nonneg n)] at hs
  rw [Real.coe_toNNReal s hs.1.le]

end Carrier

/-! ### 2. Lemma 6 (`lem:lemtight`): Tightness and Compact Support of Controlled Tuples -/

section Tightness

variable {d : ℕ}

/-- Uniform tightness of the deterministic reversed step-weight marginals
`{stepWeightRevMeasure n hn | n ≥ 1}` (`lem:lemtight`). -/
theorem isTightMeasureSet_stepWeightRevMeasure :
    IsTightMeasureSet
      {μ : Measure ℝ≥0 | ∃ (n : ℕ) (hn : 1 ≤ n), μ = stepWeightRevMeasure n hn} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  set δ : ℝ := ε.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨t_raw, ht_raw⟩ :=
    Filter.eventually_atTop.mp ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (show 0 < δ / 3 by positivity)))
  set t : ℝ := max t_raw 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hexp_lt : Real.exp (-t) < δ / 3 := ht_raw t (le_max_left _ _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_timeNode_atTop.eventually_ge_atTop t)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_inv_mul_timeIndex_sub ht0)
    (δ / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < δ / 3 by positivity)))
  set N : ℕ := max 1 (max N₁ (max N₂ N₃))
  set T : ℝ≥0 := (max t (timeNode N)).toNNReal
  have hT_coe : (T : ℝ) = max t (timeNode N) :=
    Real.coe_toNNReal _ (ht0.trans (le_max_left _ _))
  refine ⟨Set.Icc (0 : ℝ≥0) T, isCompact_Icc, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hIcc_eq : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by ext s; simp
  rw [hIcc_eq, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  have hreal_bound : 1 - δ ≤ (stepWeightRevMeasure n hn).real (Set.Iic T) := by
    by_cases hnN : N ≤ n
    · have htn : t ≤ timeNode n := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hnN))
      have hidx := hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hnN)))
      have hinv := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hnN)))
      dsimp only [Function.comp_def] at hinv
      rw [Real.dist_eq, abs_lt] at hidx
      have hsub : t.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0, hT_coe]
        exact le_max_left _ _
      have hge1 := stepWeightRevMeasure_real_Iic_ge hn ht0 htn
      have hmono : (stepWeightRevMeasure n hn).real (Set.Iic t.toNNReal) ≤
          (stepWeightRevMeasure n hn).real (Set.Iic T) :=
        measureReal_mono (Set.Iic_subset_Iic.mpr hsub)
      have hmul : (n : ℝ)⁻¹ * ((timeIndex (timeNode n - t) : ℝ) + 1) =
          (n : ℝ)⁻¹ * (timeIndex (timeNode n - t) : ℝ) + (n : ℝ)⁻¹ := by ring
      linarith
    · push Not at hnN
      have htnT : timeNode n ≤ (T : ℝ) := by
        rw [hT_coe]
        exact (strictMono_timeNode.monotone hnN.le).trans (le_max_right _ _)
      have h1 : (stepWeightRevMeasure n hn).real (Set.Iic T) = 1 := by
        rw [stepWeightRevMeasure_real_Iic hn T, min_eq_right htnT]
        have hcomp := intervalIntegral.integral_comp_sub_left stepWeight (timeNode n)
          (a := (0 : ℝ)) (b := timeNode n)
        simp only [sub_self, sub_zero] at hcomp
        rw [hcomp, inv_mul_integral_stepWeight_zero_timeNode hn]
      linarith
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ stepWeightRevMeasure n hn (Set.Iic T) := by
    have hnn : 0 ≤ (stepWeightRevMeasure n hn).real (Set.Iic T) := measureReal_nonneg
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.le,
      ← ENNReal.ofReal_toReal (measure_ne_top (stepWeightRevMeasure n hn) (Set.Iic T))]
    exact ENNReal.ofReal_le_ofReal hreal_bound
  have h2 : (1 : ℝ≥0∞) - stepWeightRevMeasure n hn (Set.Iic T) ≤ ENNReal.ofReal δ := by
    have hle1 : stepWeightRevMeasure n hn (Set.Iic T) ≤ 1 := by
      rw [← measure_univ (μ := stepWeightRevMeasure n hn)]
      exact measure_mono (Set.subset_univ _)
    have hsub := tsub_le_tsub_left h1 (1 : ℝ≥0∞)
    have hle_δ : (1 : ℝ≥0∞) - ((1 : ℝ≥0∞) - ENNReal.ofReal δ) ≤ ENNReal.ofReal δ := by
      by_cases hδ1 : ENNReal.ofReal δ ≤ 1
      · rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hδ1]
      · exact tsub_le_self.trans (le_of_not_ge hδ1)
    exact hsub.trans hle_δ
  rwa [ENNReal.ofReal_toReal hεtop] at h2

/-- Compactness of the set of globally `2`-Lipschitz trajectories in
`C(ℝ≥0, ProbabilityMeasure (Fin d))` (`lem:lemtight`). -/
theorem isCompact_setOf_lipschitz_paths :
    IsCompact {M : C(ℝ≥0, ProbabilityMeasure (Fin d)) |
      ∀ t s : ℝ≥0, l1Dist (M t) (M s) ≤ 2 * |(t : ℝ) - (s : ℝ)|} := by
  let S : Set C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
    {M | ∀ t s : ℝ≥0, l1Dist (M t) (M s) ≤ 2 * |(t : ℝ) - (s : ℝ)|}
  have hprob_emb : IsEmbedding (probVec (d := d)) :=
    (continuous_pi fun x ↦ continuous_probVec x).isClosedEmbedding probVec_injective |>.isEmbedding
  let Φ : C(ℝ≥0, ProbabilityMeasure (Fin d)) → C(ℝ≥0, Fin d → ℝ) :=
    fun M ↦ ⟨fun t ↦ probVec (M t), (continuous_pi fun x ↦ continuous_probVec x).comp M.continuous⟩
  have hΦ_ind : IsInducing Φ := by
    rw [isInducing_iff]
    rw [ContinuousMap.compactOpen_eq, ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
    refine le_antisymm ?_ ?_
    · refine le_generateFrom ?_
      rintro _ ⟨_, ⟨K, hK, V, hV, rfl⟩, rfl⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨K, hK, probVec ⁻¹' V, hV.preimage (continuous_pi fun x ↦ continuous_probVec x), rfl⟩
    · refine le_generateFrom ?_
      rintro _ ⟨K, hK, U, hU, rfl⟩
      obtain ⟨V, hV, rfl⟩ := hprob_emb.isOpen_iff.mp hU
      exact TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨_, ⟨K, hK, V, hV, rfl⟩, rfl⟩
  refine isCompact_iff_isSeqCompact.mpr fun M hM ↦ ?_
  have hFlip (n : ℕ) : LipschitzWith 2 (Φ (M n)) := by
    refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro x
    rw [Real.dist_eq]
    calc
      |probVec (M n t) x - probVec (M n s) x|
          ≤ l1Dist (M n t) (M n s) := abs_probVec_sub_le_l1Dist (M n t) (M n s) x
      _ ≤ 2 * |(t : ℝ) - (s : ℝ)| := hM n t s
      _ = ((2 : ℝ≥0) : ℝ) * dist t s := by rw [NNReal.dist_eq]; norm_num
  have hequi : Equicontinuous (fun n ↦ ⇑(Φ (M n))) :=
    (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(Φ (M n))) 2 hFlip).equicontinuous
  have hcomp : IsCompact (closure (Set.range (fun n ↦ Φ (M n)))) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc,
        fun n x _ ↦ ⟨probVec_nonneg _ _, probVec_le_one _ _⟩⟩
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hpt (t : ℝ≥0) (x : Fin d) :
      Tendsto (fun k ↦ probVec (M (φ k) t) x) atTop (𝓝 (g t x)) :=
    ((continuous_apply x).comp (continuous_eval_const t)).tendsto g |>.comp hlim
  have hg_dist (t : ℝ≥0) : IsProbDist (g t) := by
    refine isProbDist_iff.mpr ⟨fun x ↦ ge_of_tendsto' (hpt t x) fun k ↦ probVec_nonneg _ _, ?_⟩
    have hsum := tendsto_finsetSum Finset.univ fun x _ ↦ hpt t x
    have hconst : (fun k ↦ ∑ x : Fin d, probVec (M (φ k) t) x) = fun _ ↦ (1 : ℝ) := by
      ext k; exact sum_probVec_eq_one _
    rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  let M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
    ⟨fun t ↦ ofProbDist (hg_dist t), by
      rw [continuous_iff_continuousAt]
      intro t
      rw [ContinuousAt, tendsto_iff_forall_probVec]
      intro x
      simp only [probVec_ofProbDist]
      exact ((continuous_apply x).comp g.continuous).tendsto t⟩
  have hΦM₀ : Φ M₀ = g := by
    ext t x
    simp [Φ, M₀]
  have hM_lim : Tendsto (M ∘ φ) atTop (𝓝 M₀) := by
    rw [hΦ_ind.tendsto_nhds_iff, hΦM₀]
    exact hlim
  have hM₀_mem : M₀ ∈ S := fun t s ↦ by
    have hl := (continuous_l1Dist.comp
      ((continuous_eval_const t).prodMk (continuous_eval_const s))).tendsto M₀ |>.comp hM_lim
    exact le_of_tendsto' hl fun k ↦ hM (φ k) t s
  exact ⟨M₀, hM₀_mem, φ, hφ, hM_lim⟩

/-- Compact subset of `ProbabilityMeasure (Fin d × ℝ≥0)` containing all `γ^n, β^n, θ^n`
(`n ≥ 1`). -/
private noncomputable def compactProdProbSet (d : ℕ) : Set (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  closure {ν : ProbabilityMeasure (Fin d × ℝ≥0) |
    ∃ (n : ℕ) (hn : 1 ≤ n), (ν : Measure (Fin d × ℝ≥0)).snd = stepWeightRevMeasure n hn}

private lemma isCompact_compactProdProbSet : IsCompact (compactProdProbSet d) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hK_bound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      isTightMeasureSet_stepWeightRevMeasure ε hε
  refine ⟨(Set.univ : Set (Fin d)) ×ˢ K, isCompact_univ.prod hK, ?_⟩
  rintro _ ⟨ν, ⟨n, hn, hsnd⟩, rfl⟩
  have hcompl : ((Set.univ : Set (Fin d)) ×ˢ K)ᶜ = Prod.snd ⁻¹' Kᶜ := by ext ⟨x, s⟩; simp
  rw [hcompl, ← Measure.map_apply measurable_snd hK.isClosed.measurableSet.compl]
  change (ν : Measure (Fin d × ℝ≥0)).snd Kᶜ ≤ ε
  rw [hsnd]
  exact hK_bound (stepWeightRevMeasure n hn) ⟨n, hn, rfl⟩

/-- Compact subset of `LimitSpace d` deterministically containing every `controlledTuple`
(`n ≥ 1`, `lem:lemtight`). -/
noncomputable def compactLimitSet (d : ℕ) : Set (LimitSpace d) :=
  {M : C(ℝ≥0, ProbabilityMeasure (Fin d)) |
      ∀ t s : ℝ≥0, l1Dist (M t) (M s) ≤ 2 * |(t : ℝ) - (s : ℝ)|} ×ˢ
    (closure {μ : LocallyFiniteMeasure (Fin d × ℝ≥0) |
        ∀ T : ℝ≥0, (μ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) ≤ (T : ℝ≥0∞)}) ×ˢ
    compactProdProbSet d ×ˢ
    compactProdProbSet d ×ˢ
    compactProdProbSet d

/-- `compactLimitSet d` is compact in `LimitSpace d`. -/
theorem isCompact_compactLimitSet : IsCompact (compactLimitSet d) :=
  isCompact_setOf_lipschitz_paths.prod <|
    isCompact_closure_setOf_revActionMeasure.prod <|
      isCompact_compactProdProbSet.prod <|
        isCompact_compactProdProbSet.prod isCompact_compactProdProbSet

/-- Every sample path of `controlledTuple` (`n ≥ 1`) lies deterministically in
`compactLimitSet d`. -/
theorem controlledTuple_mem_compactLimitSet (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    (Y : Fin (n + 1) → Ω → Fin d) (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (ω : Ω) :
    controlledTuple A hA n hn Y μ ω ∈ compactLimitSet d :=
  ⟨l1Dist_revInterpEmp_le _,
    subset_closure (revActionMeasure_univ_prod_Iic_le n _),
    subset_closure ⟨n, hn, gammaMeasure_snd n hn _⟩,
    subset_closure ⟨n, hn, betaMeasure_snd n hn _⟩,
    subset_closure ⟨n, hn, thetaMeasure_snd A hA n hn _⟩⟩

/-- For any indexed family of controlled systems with horizons `N i ≥ 1`, the laws of
`controlledTuple` form a tight set of probability measures on `LimitSpace d`. -/
theorem isTightMeasureSet_controlledTuple {ι : Type*} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (N : ι → ℕ) (hN : ∀ i, 1 ≤ N i)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i))
    (Y : ∀ i, Fin (N i + 1) → Ω i → Fin d) (hY : ∀ i j, Measurable (Y i j))
    (μ : ∀ i, Fin (N i) → Ω i → ProbabilityMeasure (Fin d)) (hμ : ∀ i k, Measurable (μ i k)) :
    IsTightMeasureSet
      (Set.range fun i : ι ↦ (P i).map (controlledTuple A hA (N i) (hN i) (Y i) (μ i))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨compactLimitSet d, isCompact_compactLimitSet, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Measure.map_apply (measurable_controlledTuple A hA (hN i) (hY i) (hμ i))
    isCompact_compactLimitSet.isClosed.measurableSet.compl]
  have hemp : controlledTuple A hA (N i) (hN i) (Y i) (μ i) ⁻¹' (compactLimitSet d)ᶜ = ∅ := by
    ext ω
    simp [controlledTuple_mem_compactLimitSet A hA (hN i) (Y i) (μ i) ω]
  rw [hemp, measure_empty]
  exact bot_le

/-- **Prokhorov relative compactness (`lem:lemtight`)**: the laws `controlledTupleLaw` have compact
closure in `ProbabilityMeasure (LimitSpace d)`. -/
theorem isCompact_closure_range_controlledTupleLaw {ι : Type*} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (N : ι → ℕ) (hN : ∀ i, 1 ≤ N i)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (Y : ∀ i, Fin (N i + 1) → Ω i → Fin d) (hY : ∀ i j, Measurable (Y i j))
    (μ : ∀ i, Fin (N i) → Ω i → ProbabilityMeasure (Fin d)) (hμ : ∀ i k, Measurable (μ i k)) :
    IsCompact (closure (Set.range fun i : ι ↦
      controlledTupleLaw A hA (hN i) (P i) (Y i) (hY i) (μ i) (hμ i))) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  refine (isTightMeasureSet_controlledTuple A hA N hN P Y hY μ hμ).subset ?_
  rintro _ ⟨ν, ⟨i, rfl⟩, rfl⟩
  exact ⟨i, rfl⟩

end Tightness

end Papers.arxiv_2205_09291
