module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2202_00081.MarkovPrelims
public import Papers.arxiv_2202_00081.MarkovSeries
public import Papers.arxiv_2202_00081.Operator
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Probability.ConditionalProbability

/-!
# Existence and Uniqueness of Solutions to Distributional Bellman Equations

This module formalizes Sections 2 and 3.1 of Julian Gerstenberg, Ralph Neininger, and Denis
Spiegel, *On solutions of the distributional Bellman equation* (`arXiv:2202.00081v1`), in Lean with
standard axioms:

1. **Canonical Markov-modulated Bellman process construction**: `BellmanProcessSpace d`,
   `bellmanTransition`, `bellmanProcessMeasure`, `uniformStateMeasure`, `diracStateMeasure`,
   `bellmanProcessMeasure_unif_cylinder`, `cond_bellmanProcessMeasure_unif_eq_dirac`,
   `hasLaw_bellmanChain`, `hasLaw_bellmanRewardArray`, `iIndepFun_bellmanRewardArray`, and
   `indepFun_chain_bellmanRewardArray`.
2. **Explicit $n$-fold iteration formula**: `bellmanPartialSum`, `bellmanSeriesRV`,
   `iterate_bellmanOp_eq_law`, and `iterate_bellmanOp_eq_cond_law`.
3. **Existence and uniqueness equivalence**: `integrable_logPlus_pairLaw_iff`, `pairStepKernel`,
   `isEssential_pairStepKernel_iff`, `tfae_bellmanOp_existence`,
   `ae_summable_norm_bellmanSeries_iff`, `tendsto_iterate_bellmanOp_of_fixedPoint`,
   `unique_fixedPoint_bellmanOp`, and `hasLaw_bellmanSeriesRV_of_fixedPoint`.

## Source correspondence

- Section 2 (`arXiv:2202.00081v1`): canonical construction (`eq:construction`), $n$-fold
  iteration (`eq:composition`), and Theorem 2 (`thm:existence`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Canonical Markov-Modulated Bellman Process Construction -/

section CanonicalConstruction

/-- Canonical sample space `(ℕ → Fin d) × (((Fin d × Fin d) × ℕ) → ℝ)` supporting the Markov
chain `(I_t)_{t ∈ ℕ}` and the independent reward array `(R_{ijt})_{i,j ∈ Fin d, t ∈ ℕ}`. -/
abbrev BellmanProcessSpace (d : ℕ) : Type :=
  (ℕ → Fin d) × (((Fin d × Fin d) × ℕ) → ℝ)

/-- One-step state transition distributions on `Fin d` extracted from `pairLaw` via second
coordinate projection. -/
noncomputable def bellmanTransition {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) : Fin d → ProbabilityMeasure (Fin d) :=
  fun i ↦ (pairLaw i).map Prod.snd

/-- Definitional unfolding of `bellmanTransition`. -/
lemma bellmanTransition_def {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    bellmanTransition pairLaw i = (pairLaw i).map Prod.snd := rfl

/-- Underlying measure of `bellmanTransition pairLaw i`. -/
@[simp]
lemma toMeasure_bellmanTransition {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    (bellmanTransition pairLaw i : Measure (Fin d)) =
      (pairLaw i : Measure (ℝ × Fin d)).map Prod.snd := rfl

/-- Singleton probability under `bellmanTransition pairLaw i` equals `transProb pairLaw i j`. -/
@[simp]
lemma bellmanTransition_apply_singleton {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    bellmanTransition pairLaw i {j} = transProb pairLaw i j := by
  rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    toMeasure_bellmanTransition, Measure.map_apply measurable_snd (measurableSet_singleton j),
    transProb_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  congr 1; ext ⟨r, k⟩; simp

/-- Underlying singleton measure under `bellmanTransition pairLaw i`. -/
lemma toMeasure_bellmanTransition_apply_singleton {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    (bellmanTransition pairLaw i : Measure (Fin d)) {j} = (transProb pairLaw i j : ℝ≥0∞) := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, bellmanTransition_apply_singleton]

/-- Singleton transition mass of `transitionKernel (bellmanTransition pairLaw)`. -/
lemma transitionKernel_bellmanTransition_apply_singleton {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    transitionKernel (bellmanTransition pairLaw) i {j} = (transProb pairLaw i j : ℝ≥0∞) := by
  rw [transitionKernel_apply, toMeasure_bellmanTransition_apply_singleton]

/-- Canonical product probability measure on `BellmanProcessSpace d` with initial state law `ν₀`,
Markov transition laws `bellmanTransition pairLaw`, and independent reward coordinates
`condRewardLaw pairLaw i j`. -/
noncomputable def bellmanProcessMeasure {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) : Measure (BellmanProcessSpace d) :=
  (markovChainLaw (ν₀ : Measure (Fin d)) (transitionKernel (bellmanTransition pairLaw))).prod
    (Measure.infinitePi fun q ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))

/-- Definitional unfolding of `bellmanProcessMeasure`. -/
lemma bellmanProcessMeasure_def {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    bellmanProcessMeasure ν₀ pairLaw =
      (markovChainLaw (ν₀ : Measure (Fin d)) (transitionKernel (bellmanTransition pairLaw))).prod
        (Measure.infinitePi fun q ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)) := rfl

instance isProbabilityMeasure_bellmanProcessMeasure {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    IsProbabilityMeasure (bellmanProcessMeasure ν₀ pairLaw) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- Uniform probability distribution on `Fin d` for `d ≥ 1`. -/
noncomputable def uniformStateMeasure (d : ℕ) [NeZero d] : ProbabilityMeasure (Fin d) :=
  ⟨(d : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d)), ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d))
      (ENNReal.natCast_ne_top d)⟩⟩

/-- Singleton mass of `uniformStateMeasure d` as a `Measure`. -/
@[simp]
lemma toMeasure_uniformStateMeasure_apply_singleton (d : ℕ) [NeZero d] (i : Fin d) :
    (uniformStateMeasure d : Measure (Fin d)) {i} = (d : ℝ≥0∞)⁻¹ := by
  simp [uniformStateMeasure]

/-- Singleton mass of `uniformStateMeasure d` in `ℝ≥0`. -/
@[simp]
lemma uniformStateMeasure_apply_singleton (d : ℕ) [NeZero d] (i : Fin d) :
    uniformStateMeasure d {i} = (d : ℝ≥0)⁻¹ := by
  rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    toMeasure_uniformStateMeasure_apply_singleton,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne d)), ENNReal.coe_natCast]

/-- Decomposition of `uniformStateMeasure d` into a uniform sum of Dirac measures. -/
lemma toMeasure_uniformStateMeasure_eq_sum_dirac (d : ℕ) [NeZero d] :
    (uniformStateMeasure d : Measure (Fin d)) =
      ∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • Measure.dirac i := by
  ext s _
  rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype,
    ← Measure.tsum_indicator_apply_singleton _ s (MeasurableSet.of_discrete), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [toMeasure_uniformStateMeasure_apply_singleton]
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    by_cases hi : i ∈ s <;> simp [hi]

/-- Dirac probability distribution on `Fin d` concentrated at state `i`. -/
noncomputable def diracStateMeasure {d : ℕ} (i : Fin d) : ProbabilityMeasure (Fin d) :=
  ⟨Measure.dirac i, Measure.dirac.isProbabilityMeasure⟩

/-- Underlying measure of `diracStateMeasure i`. -/
@[simp]
lemma toMeasure_diracStateMeasure {d : ℕ} (i : Fin d) :
    (diracStateMeasure i : Measure (Fin d)) = Measure.dirac i := rfl

private lemma bellmanProcessMeasure_unif_eq_sum_dirac (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    bellmanProcessMeasure (uniformStateMeasure d) pairLaw =
      ∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • bellmanProcessMeasure (diracStateMeasure i) pairLaw := by
  set κ := transitionKernel (bellmanTransition pairLaw)
  have hmc : markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ =
      ∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • markovChainLaw (Measure.dirac i) κ := by
    ext A hA
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hA (Kernel.aemeasurable _),
      toMeasure_uniformStateMeasure_eq_sum_dirac, ← Measure.sum_fintype,
      lintegral_sum_measure, ← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype,
      tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, Kernel.markovChainKernel_apply,
        smul_apply, smul_eq_mul]
  ext E hE
  rw [bellmanProcessMeasure_def, hmc, ← Measure.sum_fintype, Measure.prod_sum_left,
    ← Measure.sum_fintype, Measure.sum_apply _ hE, Measure.sum_apply _ hE]
  exact tsum_congr fun i ↦ by rw [Measure.prod_smul_left]; rfl

/-- Finite-dimensional cylinder probability of a state trajectory `path 0, ..., path T` under
`bellmanProcessMeasure (uniformStateMeasure d) pairLaw`. -/
theorem bellmanProcessMeasure_unif_cylinder (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (T : ℕ) (path : ℕ → Fin d) :
    bellmanProcessMeasure (uniformStateMeasure d) pairLaw
        {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      (d : ℝ≥0∞)⁻¹ *
        ∏ t ∈ Finset.range T, (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞) := by
  rw [show {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} ×ˢ Set.univ from by ext ω; simp,
    bellmanProcessMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  let w_fin : Fin (T + 1) → Fin d := fun i ↦ path i.1
  have hpre : {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} =
      (fun (w : ℕ → Fin d) (i : Fin (T + 1)) ↦ w i.1) ⁻¹' {w_fin} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w_fin]
    exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w_fin),
    markovChainLaw_map_prefix_apply_singleton, toMeasure_uniformStateMeasure_apply_singleton]
  congr 1
  simp only [w_fin, Fin.val_castSucc, Fin.val_succ,
    transitionKernel_bellmanTransition_apply_singleton]
  exact Fin.prod_univ_eq_prod_range
    (fun t ↦ (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞)) T

/-- Conditioning `bellmanProcessMeasure (uniformStateMeasure d) pairLaw` on `{ω | ω.1 0 = i}`
recovers `bellmanProcessMeasure (diracStateMeasure i) pairLaw`. -/
theorem cond_bellmanProcessMeasure_unif_eq_dirac (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ProbabilityTheory.cond (bellmanProcessMeasure (uniformStateMeasure d) pairLaw)
        {ω : BellmanProcessSpace d | ω.1 0 = i} =
      bellmanProcessMeasure (diracStateMeasure i) pairLaw := by
  set κ := transitionKernel (bellmanTransition pairLaw)
  set A : Set (ℕ → Fin d) := {w | w 0 = i}
  have hA_meas : MeasurableSet A := (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  have hA_mass : markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ A = (d : ℝ≥0∞)⁻¹ := by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero,
      show (1 : Kernel (Fin d) (Fin d)) = Kernel.id from rfl,
      Measure.id_comp, toMeasure_uniformStateMeasure_apply_singleton]
  have hdecomp : markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ =
      ∑ j : Fin d, (d : ℝ≥0∞)⁻¹ • markovChainLaw (Measure.dirac j) κ := by
    ext E hE
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.aemeasurable _),
      toMeasure_uniformStateMeasure_eq_sum_dirac, ← Measure.sum_fintype,
      lintegral_sum_measure, ← Measure.sum_fintype, Measure.sum_apply _ hE, tsum_fintype,
      tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, Kernel.markovChainKernel_apply,
        smul_apply, smul_eq_mul]
  have hrest : (markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ).restrict A =
      (d : ℝ≥0∞)⁻¹ • markovChainLaw (Measure.dirac i) κ := by
    ext E hE
    rw [Measure.restrict_apply hE, smul_apply, smul_eq_mul, hdecomp, ← Measure.sum_fintype,
      Measure.sum_apply _ (hE.inter hA_meas), tsum_fintype, Finset.sum_eq_single i]
    · rw [smul_apply, smul_eq_mul, Set.inter_comm E A,
        Measure.measure_inter_eq_of_ae (t := A) (s := E)
          (markovChainLaw_dirac_ae_apply_zero κ i |>.mono fun w (hw : w 0 = i) ↦ hw)]
    · intro j _ hji
      have hnull : markovChainLaw (Measure.dirac j) κ A = 0 := by
        rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero,
          show (1 : Kernel (Fin d) (Fin d)) = Kernel.id from rfl, Measure.id_comp,
          Measure.dirac_apply' _ (measurableSet_singleton i)]; simp [hji]
      rw [smul_apply, smul_eq_mul, measure_mono_null Set.inter_subset_right hnull, mul_zero]
    · simp
  have hrest_prod :
      ((markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ).prod
        (Measure.infinitePi fun q : (Fin d × Fin d) × ℕ ↦
          (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))).restrict (A ×ˢ Set.univ) =
        ((markovChainLaw (uniformStateMeasure d : Measure (Fin d)) κ).restrict A).prod
          (Measure.infinitePi fun q : (Fin d × Fin d) × ℕ ↦
            (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)) := by
    refine (Measure.ext_prod fun {E F} hE hF ↦ ?_).symm
    rw [Measure.prod_prod, Measure.restrict_apply hE,
      Measure.restrict_apply (hE.prod hF), Set.prod_inter_prod, Set.inter_univ, Measure.prod_prod]
  rw [show {ω : BellmanProcessSpace d | ω.1 0 = i} = A ×ˢ Set.univ from by ext ω; simp [A],
    ProbabilityTheory.cond, bellmanProcessMeasure_def, Measure.prod_prod,
    measure_univ, mul_one, hrest_prod, hrest, Measure.prod_smul_left]
  rw [hA_mass, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne d))), one_smul,
    bellmanProcessMeasure_def, toMeasure_diracStateMeasure]

/-- The state-index process `ω ↦ ω.1` under `bellmanProcessMeasure ν₀ pairLaw` has law
`markovChainLaw (ν₀ : Measure (Fin d)) (transitionKernel (bellmanTransition pairLaw))`. -/
theorem hasLaw_bellmanChain {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    HasLaw (fun (ω : BellmanProcessSpace d) t ↦ ω.1 t)
      (markovChainLaw (ν₀ : Measure (Fin d)) (transitionKernel (bellmanTransition pairLaw)))
      (bellmanProcessMeasure ν₀ pairLaw) :=
  ⟨measurable_fst.aemeasurable, by simp [bellmanProcessMeasure_def, Measure.map_fst_prod]⟩

private lemma ae_bellmanChain_dirac_zero {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw, ω.1 0 = i := by
  have h0 : ∀ᵐ x ∂markovChainLaw (diracStateMeasure i : Measure (Fin d))
      (transitionKernel (bellmanTransition pairLaw)), x 0 = i := by
    rw [toMeasure_diracStateMeasure]
    exact markovChainLaw_dirac_ae_apply_zero _ i
  exact ((hasLaw_bellmanChain (diracStateMeasure i) pairLaw).ae_iff
    (p := fun x : ℕ → Fin d ↦ x 0 = i)
    ((Measurable.of_discrete (f := fun s : Fin d ↦ s = i)).comp
      (measurable_pi_apply 0))).mpr h0

/-- Each reward coordinate `ω ↦ ω.2 ((i, j), t)` under `bellmanProcessMeasure ν₀ pairLaw` has
law `condRewardLaw pairLaw i j`. -/
theorem hasLaw_bellmanRewardArray {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) (t : ℕ) :
    HasLaw (fun ω : BellmanProcessSpace d ↦ ω.2 ((i, j), t))
      (condRewardLaw pairLaw i j : Measure ℝ)
      (bellmanProcessMeasure ν₀ pairLaw) := by
  refine ⟨((measurable_pi_apply ((i, j), t)).comp measurable_snd).aemeasurable, ?_⟩
  rw [show (fun ω : BellmanProcessSpace d ↦ ω.2 ((i, j), t)) =
      (fun x : ((Fin d × Fin d) × ℕ) → ℝ ↦ x ((i, j), t)) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply ((i, j), t)) measurable_snd]
  simp [bellmanProcessMeasure_def, Measure.map_snd_prod, Measure.infinitePi_map_eval]

/-- The reward coordinates `(R_{ijt})_{i,j,t}` on `BellmanProcessSpace d` are mutually independent
under `bellmanProcessMeasure ν₀ pairLaw`. -/
theorem iIndepFun_bellmanRewardArray {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    iIndepFun (fun (q : (Fin d × Fin d) × ℕ) (ω : BellmanProcessSpace d) ↦ ω.2 q)
      (bellmanProcessMeasure ν₀ pairLaw) := by
  have hi := iIndepFun_infinitePi
    (P := fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
    (X := fun _ r ↦ r) (fun _ ↦ measurable_id)
  have hmp := measurePreserving_snd
    (μ := markovChainLaw (ν₀ : Measure (Fin d)) (transitionKernel (bellmanTransition pairLaw)))
    (ν := Measure.infinitePi
      (fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hsets
  rw [bellmanProcessMeasure_def,
    show (⋂ q ∈ S, (fun ω : BellmanProcessSpace d ↦ ω.2 q) ⁻¹' sets q) =
      Prod.snd ⁻¹' (⋂ q ∈ S, (fun x : ((Fin d × Fin d) × ℕ) → ℝ ↦ x q) ⁻¹' sets q) from by
        ext; simp,
    hmp.measure_preimage (by measurability), hi (sets := sets) S hsets]
  exact Finset.prod_congr rfl fun q _ ↦ (hmp.measure_preimage (by measurability)).symm

/-- The Markov chain `(I_t)_{t ∈ ℕ}` and the reward array `(R_{ijt})_{i,j,t}` are independent
under `bellmanProcessMeasure ν₀ pairLaw`. -/
theorem indepFun_chain_bellmanRewardArray {d : ℕ} (ν₀ : ProbabilityMeasure (Fin d))
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    IndepFun (fun (ω : BellmanProcessSpace d) (t : ℕ) ↦ ω.1 t)
      (fun (ω : BellmanProcessSpace d) (q : (Fin d × Fin d) × ℕ) ↦ ω.2 q)
      (bellmanProcessMeasure ν₀ pairLaw) :=
  indepFun_prod measurable_id measurable_id

end CanonicalConstruction

/-! ### 2. Explicit `n`-Fold Iteration Formula -/

section IterationFormula

/-- Finite-horizon discounted partial sum $\sum_{t=0}^{n-1} \gamma^t R_{I_t, I_{t+1}, t}$ on
`BellmanProcessSpace d`. -/
def bellmanPartialSum {d : ℕ} (γ : ℝ) (n : ℕ) (ω : BellmanProcessSpace d) : ℝ :=
  ∑ t ∈ Finset.range n, γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)

/-- Definitional unfolding of `bellmanPartialSum`. -/
lemma bellmanPartialSum_def {d : ℕ} (γ : ℝ) (n : ℕ) (ω : BellmanProcessSpace d) :
    bellmanPartialSum γ n ω = ∑ t ∈ Finset.range n, γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t) := rfl

/-- Base case `n = 0` of `bellmanPartialSum`. -/
@[simp]
lemma bellmanPartialSum_zero {d : ℕ} (γ : ℝ) (ω : BellmanProcessSpace d) :
    bellmanPartialSum γ 0 ω = 0 := by simp [bellmanPartialSum]

/-- Inductive step `n + 1` of `bellmanPartialSum`. -/
@[simp]
lemma bellmanPartialSum_succ {d : ℕ} (γ : ℝ) (n : ℕ) (ω : BellmanProcessSpace d) :
    bellmanPartialSum γ (n + 1) ω =
      bellmanPartialSum γ n ω + γ ^ n * ω.2 ((ω.1 n, ω.1 (n + 1)), n) := by
  simp [bellmanPartialSum, Finset.sum_range_succ]

/-- Measurability of `bellmanPartialSum γ n`. -/
@[fun_prop]
lemma measurable_bellmanPartialSum {d : ℕ} (γ : ℝ) (n : ℕ) :
    Measurable (bellmanPartialSum (d := d) γ n) := by
  exact Finset.measurable_sum (Finset.range n) fun t _ ↦
    measurable_const.mul (measurable_modulatedTerm
      (X := fun q (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
      (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp measurable_fst)
      fun q ↦ (measurable_pi_apply (q, t)).comp measurable_snd)

/-- Infinite-horizon discounted return series $\sum_{t=0}^{\infty} \gamma^t R_{I_t, I_{t+1}, t}$
on `BellmanProcessSpace d`. -/
noncomputable def bellmanSeriesRV {d : ℕ} (γ : ℝ) (ω : BellmanProcessSpace d) : ℝ :=
  ∑' t : ℕ, γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)

/-- Definitional unfolding of `bellmanSeriesRV`. -/
lemma bellmanSeriesRV_def {d : ℕ} (γ : ℝ) (ω : BellmanProcessSpace d) :
    bellmanSeriesRV γ ω = ∑' t : ℕ, γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t) := rfl

private lemma measurable_tsum_nat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Measurable (f t)) : Measurable (fun ω ↦ ∑' t : ℕ, f t ω) := by
  let F : Finset ℕ → Ω → ℝ := fun I ω ↦ ∑ t ∈ I, f t ω
  let E : Set Ω := {ω | Summable (fun t ↦ f t ω)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ k : ℕ, ⋃ I₀ : Finset ℕ, ⋂ I ≥ I₀, ⋂ J ≥ I₀,
        {ω : Ω | dist (F I ω) (F J ω) < 1 / ((k : ℝ) + 1)} from by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      rw [show Summable (fun t ↦ f t ω) ↔ CauchySeq (fun I : Finset ℕ ↦ F I ω) from
        ⟨fun h ↦ h.hasSum.cauchySeq, fun h ↦ cauchySeq_tendsto_of_complete h⟩, Metric.cauchySeq_iff]
      refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨I₀, hI₀⟩ := h k
      exact ⟨I₀, fun I hI J hJ ↦ (hI₀ I hI J hJ).trans hk⟩]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun J ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (continuous_dist.measurable.comp
            ((Finset.measurable_sum I fun t _ ↦ hf t).prodMk
              (Finset.measurable_sum J fun t _ ↦ hf t))) measurable_const
  refine measurable_of_tendsto_metrizable
    (fun n ↦ (Finset.measurable_sum (Finset.range n) fun t _ ↦ hf t).indicator hE_meas)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simpa [hω] using (Summable.hasSum hω).tendsto_sum_nat
  · simp [hω, tsum_eq_zero_of_not_summable hω]

/-- Measurability of `bellmanSeriesRV γ`. -/
@[fun_prop]
lemma measurable_bellmanSeriesRV {d : ℕ} (γ : ℝ) : Measurable (bellmanSeriesRV (d := d) γ) :=
  measurable_tsum_nat fun t ↦ measurable_const.mul (measurable_modulatedTerm
    (X := fun (q : Fin d × Fin d) (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)) |>.comp measurable_fst)
    fun q ↦ (measurable_pi_apply (q, t)).comp measurable_snd)

private lemma measure_eq_sum_fintype_fiber {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (M : Measure Ω) {f : Ω → ι} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A) :
    M A = ∑ u : ι, M (A ∩ {z | f z = u}) := by
  classical
  have hUnion : A = ⋃ u ∈ (Finset.univ : Finset ι), (A ∩ {z : Ω | f z = u}) := by
    ext z; simp
  conv_lhs => rw [hUnion]
  exact measure_biUnion_finset
    (fun u₁ _ u₂ _ hu ↦ Set.disjoint_left.mpr fun z ⟨_, h1⟩ ⟨_, h2⟩ ↦ hu (h1.symm.trans h2))
    fun u _ ↦ hA.inter ((measurableSet_singleton u).preimage hf)

private lemma lintegral_prod_prod_slice {α β δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure δ)
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {E : Set α} (hE : MeasurableSet E) {C : Set (β × δ)} (hC : MeasurableSet C) :
    ((μ₁.prod μ₂).prod μ₃) {z : (α × β) × δ | z.1.1 ∈ E ∧ (z.1.2, z.2) ∈ C} =
      μ₁ E * (μ₂.prod μ₃) C := by
  have hS : {z : (α × β) × δ | z.1.1 ∈ E ∧ (z.1.2, z.2) ∈ C} =
      (fun z : (α × β) × δ ↦ z.1.1) ⁻¹' E ∩
        (fun z : (α × β) × δ ↦ (z.1.2, z.2)) ⁻¹' C := rfl
  have hSmeas : MeasurableSet ((fun z : (α × β) × δ ↦ z.1.1) ⁻¹' E ∩
      (fun z : (α × β) × δ ↦ (z.1.2, z.2)) ⁻¹' C) :=
    (hE.preimage (measurable_fst.comp measurable_fst)).inter
      (hC.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hS, Measure.prod_apply hSmeas]
  have h1 : ∀ ω : α × β,
      μ₃ (Prod.mk ω ⁻¹' ((fun z : (α × β) × δ ↦ z.1.1) ⁻¹' E ∩
        (fun z : (α × β) × δ ↦ (z.1.2, z.2)) ⁻¹' C)) =
        E.indicator (fun _ ↦ μ₃ {w : δ | (ω.2, w) ∈ C}) ω.1 := fun ω ↦ by
    by_cases hω : ω.1 ∈ E
    · rw [Set.indicator_of_mem hω]; congr 1; ext w; simp [hω]
    · rw [Set.indicator_of_notMem hω,
        show Prod.mk ω ⁻¹' ((fun z : (α × β) × δ ↦ z.1.1) ⁻¹' E ∩
          (fun z : (α × β) × δ ↦ (z.1.2, z.2)) ⁻¹' C) = ∅ from by
          ext w; simp [hω], measure_empty]
  simp_rw [h1]
  have h1' : (fun x : α × β ↦ E.indicator (fun _ ↦ μ₃ {w : δ | (x.2, w) ∈ C}) x.1) =
      (Prod.fst ⁻¹' E).indicator ((fun y : β ↦ μ₃ (Prod.mk y ⁻¹' C)) ∘ Prod.snd) := by
    ext x; by_cases hx : x.1 ∈ E <;> simp [hx]; rfl
  rw [h1', lintegral_prod _
      (((measurable_measure_prodMk_left hC).comp measurable_snd).indicator
        (hE.preimage measurable_fst)).aemeasurable]
  have h2 : ∀ x : α, (∫⁻ y : β, (Prod.fst ⁻¹' E).indicator
        ((fun b : β ↦ μ₃ (Prod.mk b ⁻¹' C)) ∘ Prod.snd) (x, y) ∂μ₂) =
      E.indicator (fun _ ↦ (μ₂.prod μ₃) C) x := fun x ↦ by
    by_cases hx : x ∈ E <;> simp [hx, Measure.prod_apply hC]
  simp_rw [h2]
  rw [lintegral_indicator_const hE, mul_comm]

private lemma map_bellmanPartialSum_add_eq {d : ℕ} (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (ν : Fin d → ProbabilityMeasure ℝ) (n : ℕ) (i : Fin d) :
    ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).prod
      (Measure.pi fun j ↦ (bellmanOp γ pairLaw ν j : Measure ℝ))).map
      (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
        bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)) =
    ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).prod
      (Measure.pi fun j ↦ (ν j : Measure ℝ))).map
      (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
        bellmanPartialSum γ (n + 1) z.1 + γ ^ (n + 1) * z.2 (z.1.1 (n + 1))) := by
  let P_chain := markovChainLaw (diracStateMeasure i : Measure (Fin d))
    (transitionKernel (bellmanTransition pairLaw))
  let P_rew := Measure.infinitePi fun q : (Fin d × Fin d) × ℕ ↦
    (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ)
  let P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
  let P_ν := Measure.pi fun j : Fin d ↦ (ν j : Measure ℝ)
  let ν₁ := bellmanOp γ pairLaw ν
  let P_ν₁ := Measure.pi fun j : Fin d ↦ (ν₁ j : Measure ℝ)
  let Φ₁ : BellmanProcessSpace d × (Fin d → ℝ) → ℝ :=
    fun z ↦ bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)
  let Φ₂ : BellmanProcessSpace d × (Fin d → ℝ) → ℝ :=
    fun z ↦ bellmanPartialSum γ (n + 1) z.1 + γ ^ (n + 1) * z.2 (z.1.1 (n + 1))
  have hΦ₁ : Measurable Φ₁ := (measurable_bellmanPartialSum γ n).comp measurable_fst |>.add
    (measurable_const.mul (measurable_modulatedTerm
      (X := fun (j : Fin d) (z : BellmanProcessSpace d × (Fin d → ℝ)) ↦ z.2 j)
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst))
      fun j ↦ (measurable_pi_apply j).comp measurable_snd))
  have hΦ₂ : Measurable Φ₂ := (measurable_bellmanPartialSum γ (n + 1)).comp measurable_fst |>.add
    (measurable_const.mul (measurable_modulatedTerm
      (X := fun (j : Fin d) (z : BellmanProcessSpace d × (Fin d → ℝ)) ↦ z.2 j)
      ((measurable_pi_apply (n + 1)).comp (measurable_fst.comp measurable_fst))
      fun j ↦ (measurable_pi_apply j).comp measurable_snd))
  ext B hB; rw [Measure.map_apply hΦ₁ hB, Measure.map_apply hΦ₂ hB]
  let pref : BellmanProcessSpace d × (Fin d → ℝ) → (Fin (n + 1) → Fin d) := fun z t ↦ z.1.1 t.1
  have hpref : Measurable pref :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t.1).comp (measurable_fst.comp measurable_fst)
  rw [measure_eq_sum_fintype_fiber (P_i.prod P_ν₁) hpref (hΦ₁ hB),
    measure_eq_sum_fintype_fiber (P_i.prod P_ν) hpref (hΦ₂ hB)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let j : Fin d := u (Fin.last n)
  let E_u : Set (ℕ → Fin d) := {x | (fun t : Fin (n + 1) ↦ x t.1) = u}
  have hE_meas : MeasurableSet E_u :=
    (measurableSet_singleton u).preimage (measurable_pi_iff.2 fun t ↦ measurable_pi_apply t.1)
  let S_u : (((Fin d × Fin d) × ℕ) → ℝ) → ℝ :=
    fun y ↦ ∑ t : Fin n, γ ^ (t : ℕ) * y ((u t.castSucc, u t.succ), (t : ℕ))
  have hS_u_meas : Measurable S_u :=
    Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hsum_eq : ∀ {x : ℕ → Fin d}, x ∈ E_u →
      ∀ y : ((Fin d × Fin d) × ℕ) → ℝ, bellmanPartialSum γ n (x, y) = S_u y := fun {x} hx y ↦ by
    simp only [bellmanPartialSum_def, S_u, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show x (t : ℕ) = u t.castSucc from congrFun hx t.castSucc,
        show x ((t : ℕ) + 1) = u t.succ from congrFun hx t.succ]
  have hjn_eq : ∀ {x : ℕ → Fin d}, x ∈ E_u → x n = j := fun hx ↦ congrFun hx (Fin.last n)
  have hlhs_u : (P_i.prod P_ν₁) ((Φ₁ ⁻¹' B) ∩ {z | pref z = u}) =
      P_chain E_u * ∫⁻ s : ℝ, (ν₁ j : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
        ∂(P_rew.map S_u) := by
    rw [show ((Φ₁ ⁻¹' B) ∩ {z : BellmanProcessSpace d × (Fin d → ℝ) | pref z = u}) =
        {z | z.1.1 ∈ E_u ∧ S_u z.1.2 + γ ^ n * z.2 j ∈ B} from by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Φ₁]
      exact ⟨fun ⟨_, h2⟩ ↦ ⟨h2, by rwa [← hsum_eq h2 z.1.2, ← hjn_eq h2]⟩,
        fun ⟨h2, _⟩ ↦ ⟨by rwa [hsum_eq h2 z.1.2, hjn_eq h2], h2⟩⟩]
    change ((P_chain.prod P_rew).prod P_ν₁)
      {z | z.1.1 ∈ E_u ∧ (z.1.2, z.2) ∈
        {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) | S_u p.1 + γ ^ n * p.2 j ∈ B}} = _
    have hq_lhs : MeasurableSet
        {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) | S_u p.1 + γ ^ n * p.2 j ∈ B} :=
      (hS_u_meas.comp measurable_fst |>.add
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))) hB
    rw [lintegral_prod_prod_slice P_chain P_rew P_ν₁ hE_meas hq_lhs]
    congr 1
    have hqB : MeasurableSet {q : ℝ × ℝ | q.1 + γ ^ n * q.2 ∈ B} :=
      (measurable_fst.add (measurable_const.mul measurable_snd)) hB
    rw [show {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) | S_u p.1 + γ ^ n * p.2 j ∈ B} =
        (Prod.map S_u (Function.eval j)) ⁻¹' {q : ℝ × ℝ | q.1 + γ ^ n * q.2 ∈ B} from rfl,
      ← Measure.map_apply (hS_u_meas.prodMap (measurable_pi_apply j)) hqB,
      ← Measure.map_prod_map P_rew P_ν₁ hS_u_meas (measurable_pi_apply j),
      (measurePreserving_eval (fun m ↦ (ν₁ m : Measure ℝ)) j).map_eq, Measure.prod_apply hqB]; rfl
  change (P_i.prod P_ν₁) ((Φ₁ ⁻¹' B) ∩ {z | pref z = u}) =
    (P_i.prod P_ν) ((Φ₂ ⁻¹' B) ∩ {z | pref z = u})
  have hΦ₂_u : MeasurableSet ((Φ₂ ⁻¹' B) ∩ {z | pref z = u}) :=
    (hΦ₂ hB).inter ((measurableSet_singleton u).preimage hpref)
  rw [hlhs_u, measure_eq_sum_fintype_fiber (P_i.prod P_ν)
    (f := fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦ z.1.1 (n + 1))
    ((measurable_pi_apply (n + 1)).comp (measurable_fst.comp measurable_fst)) hΦ₂_u]
  have hterm_k : ∀ k : Fin d,
      (P_i.prod P_ν) (((Φ₂ ⁻¹' B) ∩ {z | pref z = u}) ∩ {z | z.1.1 (n + 1) = k}) =
        P_chain E_u * ((transProb pairLaw j k : ℝ≥0∞) *
          ∫⁻ s : ℝ, ∫⁻ r : ℝ,
            (affinePushforward r γ (ν k) : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
            ∂(condRewardLaw pairLaw j k : Measure ℝ) ∂(P_rew.map S_u)) := fun k ↦ by
    let F_k : Set (ℕ → Fin d) := {x | x (n + 1) = k}
    have hF_meas : MeasurableSet F_k := (measurableSet_singleton k).preimage (measurable_pi_apply _)
    rw [show (((Φ₂ ⁻¹' B) ∩ {z : BellmanProcessSpace d × (Fin d → ℝ) | pref z = u}) ∩
        {z | z.1.1 (n + 1) = k}) =
        {z | z.1.1 ∈ E_u ∩ F_k ∧
          S_u z.1.2 + γ ^ n * (z.1.2 ((j, k), n) + γ * z.2 k) ∈ B} from by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Φ₂,
        bellmanPartialSum_succ, F_k]
      refine ⟨fun ⟨⟨hB', hx⟩, hk⟩ ↦ ⟨⟨hx, hk⟩, ?_⟩, fun ⟨⟨hx, hk⟩, hB'⟩ ↦ ⟨⟨?_, hx⟩, hk⟩⟩
      · rw [hsum_eq hx z.1.2, hjn_eq hx, hk] at hB'
        rwa [show S_u z.1.2 + γ ^ n * (z.1.2 ((j, k), n) + γ * z.2 k) =
          S_u z.1.2 + γ ^ n * z.1.2 ((j, k), n) + γ ^ (n + 1) * z.2 k by rw [pow_succ]; ring]
      · rw [hsum_eq hx z.1.2, hjn_eq hx, hk]
        rwa [← show S_u z.1.2 + γ ^ n * (z.1.2 ((j, k), n) + γ * z.2 k) =
          S_u z.1.2 + γ ^ n * z.1.2 ((j, k), n) + γ ^ (n + 1) * z.2 k by rw [pow_succ]; ring]]
    change ((P_chain.prod P_rew).prod P_ν)
      {z | z.1.1 ∈ E_u ∩ F_k ∧ (z.1.2, z.2) ∈
        {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) |
          S_u p.1 + γ ^ n * (p.1 ((j, k), n) + γ * p.2 k) ∈ B}} = _
    have hq_rhs : MeasurableSet
        {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) |
          S_u p.1 + γ ^ n * (p.1 ((j, k), n) + γ * p.2 k) ∈ B} :=
      (hS_u_meas.comp measurable_fst |>.add (measurable_const.mul
        (((measurable_pi_apply ((j, k), n)).comp measurable_fst).add
          (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))))) hB
    rw [lintegral_prod_prod_slice P_chain P_rew P_ν (hE_meas.inter hF_meas) hq_rhs]
    have hchain_uk : P_chain (E_u ∩ F_k) = P_chain E_u * (transProb pairLaw j k : ℝ≥0∞) := by
      rw [show E_u ∩ F_k =
          (fun (x : ℕ → Fin d) (t : Fin (n + 2)) ↦ x t.1) ⁻¹' {Fin.snoc u k} from by
          ext x; simp only [Set.mem_inter_iff, E_u, F_k, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, funext_iff]
          exact ⟨fun ⟨hu, hk⟩ t ↦ Fin.lastCases (by simpa using hk)
              (fun s ↦ by simpa using hu s) t,
            fun h ↦ ⟨fun s ↦ by simpa using h s.castSucc, by simpa using h (Fin.last (n + 1))⟩⟩,
        show E_u = (fun (x : ℕ → Fin d) (t : Fin (n + 1)) ↦ x t.1) ⁻¹' {u} from rfl,
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton,
        Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ ↦ Fin d) u k (0 : Fin (n + 2)) = u 0 := by
        change Fin.snoc (α := fun _ ↦ Fin d) u k (Fin.castSucc (0 : Fin (n + 1))) = u 0
        simp only [Fin.snoc_castSucc]
      have hsucc : ∀ t : Fin n,
          Fin.snoc (α := fun _ ↦ Fin d) u k t.castSucc.succ = u t.succ := fun t ↦ by
        change Fin.snoc (α := fun _ ↦ Fin d) u k (Fin.castSucc t.succ) = u t.succ
        simp only [Fin.snoc_castSucc]
      have hlast : Fin.snoc (α := fun _ ↦ Fin d) u k (Fin.last n).succ = k := by
        change Fin.snoc (α := fun _ ↦ Fin d) u k (Fin.last (n + 1)) = k
        simp only [Fin.snoc_last]
      simp only [h0, hsucc, hlast, Fin.snoc_castSucc,
        transitionKernel_bellmanTransition_apply_singleton, j]
      exact (mul_assoc _ _ _).symm
    rw [hchain_uk, mul_assoc]; congr 1
    let g_rew : (((Fin d × Fin d) × ℕ) → ℝ) → ℝ × ℝ := fun y ↦ (S_u y, y ((j, k), n))
    have hg_rew : Measurable g_rew := hS_u_meas.prodMk (measurable_pi_apply ((j, k), n))
    have hind : IndepFun S_u (fun y : ((Fin d × Fin d) × ℕ) → ℝ ↦ y ((j, k), n)) P_rew := by
      classical
      let I₁ : Finset ((Fin d × Fin d) × ℕ) :=
        Finset.univ.image fun t : Fin n ↦ ((u t.castSucc, u t.succ), (t : ℕ))
      have hdisj : Disjoint I₁ {((j, k), n)} := by
        rw [Finset.disjoint_singleton_right]; rintro hmem
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem; exact t.isLt.ne (congrArg Prod.snd ht)
      have hind_sub := (iIndepFun_infinitePi
        (P := fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
        (X := fun _ r ↦ r) (fun _ ↦ measurable_id)).indepFun_finset I₁ {((j, k), n)} hdisj
        fun q ↦ measurable_pi_apply q
      let φ₁ : (↥I₁ → ℝ) → ℝ := fun w ↦ ∑ t : Fin n,
        γ ^ (t : ℕ) * w ⟨((u t.castSucc, u t.succ), (t : ℕ)),
          Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
      let φ₂ : (↥({((j, k), n)} : Finset ((Fin d × Fin d) × ℕ)) → ℝ) → ℝ := fun w ↦
        w ⟨((j, k), n), Finset.mem_singleton_self _⟩
      have hφ₁ : Measurable φ₁ :=
        Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.mul (measurable_pi_apply _)
      have hφ₂ : Measurable φ₂ := measurable_pi_apply _
      exact hind_sub.comp hφ₁ hφ₂
    have hqB : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 + γ ^ n * (q.1.2 + γ * q.2) ∈ B} :=
      ((measurable_fst.comp measurable_fst).add (measurable_const.mul
        ((measurable_snd.comp measurable_fst).add (measurable_const.mul measurable_snd)))) hB
    rw [show {p : (((Fin d × Fin d) × ℕ) → ℝ) × (Fin d → ℝ) |
          S_u p.1 + γ ^ n * (p.1 ((j, k), n) + γ * p.2 k) ∈ B} =
        (Prod.map g_rew (Function.eval k)) ⁻¹'
          {q : (ℝ × ℝ) × ℝ | q.1.1 + γ ^ n * (q.1.2 + γ * q.2) ∈ B} from rfl,
      ← Measure.map_apply (hg_rew.prodMap (measurable_pi_apply k)) hqB,
      ← Measure.map_prod_map P_rew P_ν hg_rew (measurable_pi_apply k),
      (measurePreserving_eval (fun m ↦ (ν m : Measure ℝ)) k).map_eq,
      hind.map_prod_eq_prod_map_map hS_u_meas.aemeasurable
        (measurable_pi_apply ((j, k), n)).aemeasurable,
      Measure.infinitePi_map_eval
        (fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
        ((j, k), n),
      Measure.prod_apply hqB, lintegral_prod _ (measurable_measure_prodMk_left hqB).aemeasurable]
    dsimp only; congr 1
    refine lintegral_congr fun s ↦ lintegral_congr fun r ↦ ?_
    have hBs : MeasurableSet {x : ℝ | s + γ ^ n * x ∈ B} :=
      ((measurable_const_add s).comp (measurable_const_mul (γ ^ n))) hB
    rw [affinePushforward_toMeasure_apply _ _ _ hBs]; rfl
  simp_rw [hterm_k, ← Finset.mul_sum]; congr 1
  have hmeas_inner : ∀ k : Fin d, Measurable (fun s : ℝ ↦
      ∫⁻ r : ℝ, (affinePushforward r γ (ν k) : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
        ∂(condRewardLaw pairLaw j k : Measure ℝ)) := fun k ↦ by
    let κ : Kernel (ℝ × ℝ) ℝ := ⟨fun p ↦ (affinePushforward p.2 γ (ν k) : Measure ℝ),
      (measurable_toMeasure_affinePushforward γ (ν k)).comp measurable_snd⟩
    have : IsMarkovKernel κ := ⟨fun p ↦ (affinePushforward p.2 γ (ν k)).prop⟩
    have hpre : MeasurableSet
        {q : (ℝ × ℝ) × ℝ | q.1.1 + γ ^ n * q.2 ∈ B} :=
      ((measurable_fst.comp measurable_fst).add (measurable_const.mul measurable_snd)) hB
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ) hpre).lintegral_prod_right'
  have hmeas_int : ∀ k : Fin d, Measurable (fun s : ℝ ↦
      (transProb pairLaw j k : ℝ≥0∞) * ∫⁻ r : ℝ,
        (affinePushforward r γ (ν k) : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
        ∂(condRewardLaw pairLaw j k : Measure ℝ)) := fun k ↦
    Measurable.const_mul (hmeas_inner k) _
  have hpull : ∀ k : Fin d,
      (transProb pairLaw j k : ℝ≥0∞) * ∫⁻ s : ℝ, ∫⁻ r : ℝ,
        (affinePushforward r γ (ν k) : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
        ∂(condRewardLaw pairLaw j k : Measure ℝ) ∂(P_rew.map S_u) =
      ∫⁻ s : ℝ, (transProb pairLaw j k : ℝ≥0∞) * ∫⁻ r : ℝ,
        (affinePushforward r γ (ν k) : Measure ℝ) {x : ℝ | s + γ ^ n * x ∈ B}
        ∂(condRewardLaw pairLaw j k : Measure ℝ) ∂(P_rew.map S_u) :=
    fun k ↦ (lintegral_const_mul _ (hmeas_inner k)).symm
  simp_rw [hpull]
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hmeas_int k]
  refine lintegral_congr fun s ↦ ?_
  dsimp only [ν₁]
  have hBs : MeasurableSet {x : ℝ | s + γ ^ n * x ∈ B} :=
    ((measurable_const_add s).comp (measurable_const_mul (γ ^ n))) hB
  exact bellmanOp_apply_measurableSet γ pairLaw ν j hBs

/-- Explicit $n$-fold iteration representation of `(bellmanOp γ pairLaw)^[n] ν i` as the law of
`bellmanPartialSum γ n ω + γ ^ n * W (ω.1 n)` under
`bellmanProcessMeasure (diracStateMeasure i) pairLaw` coupled independently with `W ~ ∏ j, ν j`. -/
theorem iterate_bellmanOp_eq_law {d : ℕ} (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (ν : Fin d → ProbabilityMeasure ℝ) (n : ℕ) (i : Fin d) :
    ((bellmanOp γ pairLaw)^[n] ν i : Measure ℝ) =
      ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).prod
        (Measure.pi fun j ↦ (ν j : Measure ℝ))).map
        (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
          bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)) := by
  induction n generalizing ν with
  | zero =>
    simp only [Function.iterate_zero, id_eq, bellmanPartialSum_zero, pow_zero, zero_add, one_mul]
    have hae : (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦ z.2 (z.1.1 0)) =ᵐ[
        (bellmanProcessMeasure (diracStateMeasure i) pairLaw).prod
          (Measure.pi fun j ↦ (ν j : Measure ℝ))]
        fun z ↦ z.2 i := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_bellmanChain_dirac_zero pairLaw i)] with z hz
      rw [hz]
    rw [Measure.map_congr hae,
      show (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦ z.2 i) =
        (Function.eval i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, (measurePreserving_eval (fun j ↦ (ν j : Measure ℝ)) i).map_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (bellmanOp γ pairLaw ν)]
    exact map_bellmanPartialSum_add_eq γ pairLaw ν n i

/-- Conditional form of the $n$-fold iteration representation under
`bellmanProcessMeasure (uniformStateMeasure d) pairLaw` conditioned on `ω.1 0 = i`. -/
theorem iterate_bellmanOp_eq_cond_law (d : ℕ) [NeZero d] (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (ν : Fin d → ProbabilityMeasure ℝ) (n : ℕ) (i : Fin d) :
    ((bellmanOp γ pairLaw)^[n] ν i : Measure ℝ) =
      ((ProbabilityTheory.cond (bellmanProcessMeasure (uniformStateMeasure d) pairLaw)
        {ω : BellmanProcessSpace d | ω.1 0 = i}).prod
        (Measure.pi fun j ↦ (ν j : Measure ℝ))).map
        (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
          bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)) := by
  rw [cond_bellmanProcessMeasure_unif_eq_dirac, iterate_bellmanOp_eq_law]

end IterationFormula

/-! ### 3. Existence and Uniqueness Theorem -/

section ExistenceTheorem

/-- Disintegration equivalence for log-moment integrability of `pairLaw i` in terms of the
conditional reward distributions `condRewardLaw pairLaw i j` with `transProb pairLaw i j ≠ 0`. -/
theorem integrable_logPlus_pairLaw_iff {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|) (pairLaw i : Measure (ℝ × Fin d)) ↔
      ∀ j : Fin d, transProb pairLaw i j ≠ 0 →
        Integrable (fun r : ℝ ↦ logPlus |r|) (condRewardLaw pairLaw i j : Measure ℝ) := by
  rw [pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw i, Measure.sum_fintype,
    integrable_finsetSum_measure]
  have hmeas : Measurable (fun r : ℝ ↦ logPlus |r|) :=
    measurable_logPlus.comp continuous_abs.measurable
  refine ⟨fun h j hj ↦ ?_, fun h j _ ↦ ?_⟩
  · have h_prod := (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hj) ENNReal.coe_ne_top).mp
      (h j (Finset.mem_univ j))
    have h_fst : Integrable (fun r : ℝ ↦ logPlus |r|)
        (((condRewardLaw pairLaw i j : Measure ℝ).prod (Measure.dirac j)).map Prod.fst) :=
      (integrable_map_measure hmeas.aestronglyMeasurable measurable_fst.aemeasurable).mpr h_prod
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using h_fst
  · by_cases hj : transProb pairLaw i j = 0
    · simp [hj]
    · refine (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hj) ENNReal.coe_ne_top).mpr ?_
      have h_fst : Integrable (fun r : ℝ ↦ logPlus |r|)
          (((condRewardLaw pairLaw i j : Measure ℝ).prod (Measure.dirac j)).map Prod.fst) := by
        simpa only [Measure.map_fst_prod, measure_univ, one_smul] using h j hj
      exact (integrable_map_measure hmeas.aestronglyMeasurable measurable_fst.aemeasurable).mp
        h_fst

private lemma reaches_iff_reflTransGen {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (Q : κ → ProbabilityMeasure κ) (x y : κ) :
    Reaches Q x y ↔ Relation.ReflTransGen (fun u v : κ ↦ (Q u : Measure κ) {v} ≠ 0) x y := by
  have := Fintype.ofFinite κ
  rw [reaches_def, Kernel.reaches_def]
  constructor
  · rintro ⟨m, hm⟩
    induction m generalizing y with
    | zero =>
      by_cases hxy : x = y
      · subst hxy; exact Relation.ReflTransGen.refl
      · rw [show (transitionKernel Q ^ 0 : Kernel κ κ) = Kernel.id from rfl,
          Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at hm
        simp [hxy] at hm
    | succ m ih =>
      rw [show m + 1 = 1 + m from Nat.add_comm m 1, Kernel.pow_add, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype,
        pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff] at hm
      push Not at hm
      obtain ⟨z, _, hz⟩ := hm
      rw [mul_ne_zero_iff, transitionKernel_apply] at hz
      exact Relation.ReflTransGen.tail (ih z (pos_iff_ne_zero.mpr hz.2)) hz.1
  · intro h
    induction h with
    | refl =>
      exact ⟨0, by rw [show (transitionKernel Q ^ 0 : Kernel κ κ) = Kernel.id from rfl,
        Kernel.id_apply]; simp⟩
    | @tail u v _ huv ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, Kernel.pow_add_apply_pos hm
        (by simpa [pow_one, transitionKernel_apply] using pos_iff_ne_zero.mpr huv)⟩

/-- Homogeneous Markov transition distributions on `Fin d × Fin d` for the consecutive-state
process `K_t = (I_t, I_{t+1})`. -/
noncomputable def pairStepKernel {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    Fin d × Fin d → ProbabilityMeasure (Fin d × Fin d) :=
  fun (_, j) ↦ (bellmanTransition pairLaw j).map (fun k ↦ (j, k))

/-- Definitional unfolding of `pairStepKernel`. -/
lemma pairStepKernel_def {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    pairStepKernel pairLaw (i, j) = (bellmanTransition pairLaw j).map (fun k ↦ (j, k)) := rfl

/-- Singleton transition probability of `transitionKernel (pairStepKernel pairLaw)`. -/
lemma transitionKernel_pairStepKernel_apply_singleton {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j k l : Fin d) :
    transitionKernel (pairStepKernel pairLaw) (i, j) {(k, l)} =
      if j = k then (transProb pairLaw j l : ℝ≥0∞) else 0 := by
  rw [transitionKernel_apply, pairStepKernel_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (k, l))]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show (fun m : Fin d ↦ (j, m)) ⁻¹' {(j, l)} = {l} from by ext m; simp,
      toMeasure_bellmanTransition_apply_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjk h)),
      show (fun m : Fin d ↦ (j, m)) ⁻¹' {(k, l)} = ∅ from by ext m; simp [hjk], measure_empty]

private lemma reaches_pairStepKernel_iff {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (a b c e : Fin d) :
    Reaches (pairStepKernel pairLaw) (a, b) (c, e) ↔
      (a, b) = (c, e) ∨
        (Reaches (bellmanTransition pairLaw) b c ∧ transProb pairLaw c e ≠ 0) := by
  rw [reaches_iff_reflTransGen, reaches_iff_reflTransGen]
  have hstepQ : ∀ p₁ p₂ : Fin d × Fin d,
      (pairStepKernel pairLaw p₁ : Measure (Fin d × Fin d)) {p₂} ≠ 0 ↔
        p₁.2 = p₂.1 ∧ transProb pairLaw p₁.2 p₂.2 ≠ 0 := fun ⟨i, j⟩ ⟨k, l⟩ ↦ by
    rw [← transitionKernel_apply, transitionKernel_pairStepKernel_apply_singleton]
    by_cases hjk : j = k <;> simp [hjk]
  have hstepP : ∀ u v : Fin d,
      (bellmanTransition pairLaw u : Measure (Fin d)) {v} ≠ 0 ↔
        transProb pairLaw u v ≠ 0 := fun u v ↦ by
    rw [toMeasure_bellmanTransition_apply_singleton, ENNReal.coe_ne_zero]
  simp_rw [hstepQ, hstepP]
  constructor
  · intro h
    have hgen : ∀ p₁ p₂ : Fin d × Fin d,
        Relation.ReflTransGen
          (fun u v : Fin d × Fin d ↦ u.2 = v.1 ∧ transProb pairLaw u.2 v.2 ≠ 0) p₁ p₂ →
        p₁ = p₂ ∨ (Relation.ReflTransGen (fun u v : Fin d ↦ transProb pairLaw u v ≠ 0) p₁.2 p₂.1 ∧
          transProb pairLaw p₂.1 p₂.2 ≠ 0) := by
      intro p₁ p₂ h
      induction h with
      | refl => exact Or.inl rfl
      | @tail u v _ huv₂ ih =>
        rcases ih with rfl | ⟨hbu, hvu⟩
        · exact Or.inr ⟨huv₂.1 ▸ Relation.ReflTransGen.refl, huv₂.1 ▸ huv₂.2⟩
        · exact Or.inr ⟨Relation.ReflTransGen.tail hbu (huv₂.1 ▸ hvu), huv₂.1 ▸ huv₂.2⟩
    exact hgen (a, b) (c, e) h
  · intro h
    rcases h with h_eq | ⟨hbc, hce⟩
    · rw [h_eq]
    · have hpath : ∀ w₁ w₂ : Fin d,
          Relation.ReflTransGen (fun u v : Fin d ↦ transProb pairLaw u v ≠ 0) w₁ w₂ →
          ∀ y₁ y₂ : Fin d, transProb pairLaw w₂ y₂ ≠ 0 →
          Relation.ReflTransGen
            (fun u v : Fin d × Fin d ↦ u.2 = v.1 ∧ transProb pairLaw u.2 v.2 ≠ 0)
            (y₁, w₁) (w₂, y₂) := by
        intro w₁ w₂ hw
        induction hw with
        | refl =>
          exact fun y₁ y₂ hy ↦ Relation.ReflTransGen.head ⟨rfl, hy⟩ Relation.ReflTransGen.refl
        | @tail u v _ huv ih =>
          intro y₁ y₂ hy
          exact Relation.ReflTransGen.tail (ih y₁ v huv) ⟨rfl, hy⟩
      exact hpath b c hbc a e hce

private lemma exists_transProb_ne_zero {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∃ j : Fin d, transProb pairLaw i j ≠ 0 := by
  by_contra! h; have hsum := sum_transProb_eq_one pairLaw i; simp [h] at hsum

private lemma reaches_bellmanTransition_of_transProb_ne_zero {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (hij : transProb pairLaw i j ≠ 0) : Reaches (bellmanTransition pairLaw) i j :=
  Kernel.reaches_of_pos (by
    rw [transitionKernel_apply, toMeasure_bellmanTransition_apply_singleton]
    exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hij))

/-- A pair `(i, j)` is essential for `pairStepKernel pairLaw` if and only if `i` is essential
for `bellmanTransition pairLaw` and `transProb pairLaw i j ≠ 0`. -/
theorem isEssential_pairStepKernel_iff {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    IsEssential (pairStepKernel pairLaw) (i, j) ↔
      IsEssential (bellmanTransition pairLaw) i ∧ transProb pairLaw i j ≠ 0 := by
  constructor
  · intro hQ
    obtain ⟨e₀, hje₀⟩ := exists_transProb_ne_zero pairLaw j
    have hback := (reaches_pairStepKernel_iff pairLaw j e₀ i j).mp
      (hQ (j, e₀) ((reaches_pairStepKernel_iff pairLaw i j j e₀).mpr
        (Or.inr ⟨reaches_refl _ j, hje₀⟩)))
    have hij : transProb pairLaw i j ≠ 0 := by
      rcases hback with h_eq | ⟨_, hij⟩
      · have h1 : j = i := (Prod.ext_iff.mp h_eq).1
        have h2 : e₀ = j := (Prod.ext_iff.mp h_eq).2
        rw [← h1]; rwa [h2] at hje₀
      · exact hij
    have hji : Reaches (bellmanTransition pairLaw) j i := by
      rcases hback with h_eq | ⟨he₀i, _⟩
      · have h1 : j = i := (Prod.ext_iff.mp h_eq).1
        rw [h1]
      · exact (reaches_bellmanTransition_of_transProb_ne_zero pairLaw hje₀).trans he₀i
    refine ⟨fun k hik ↦ ?_, hij⟩
    by_cases hki : k = i
    · subst hki; exact reaches_refl _ k
    · obtain ⟨e, hke⟩ := exists_transProb_ne_zero pairLaw k
      rcases (reaches_pairStepKernel_iff pairLaw k e i j).mp
        (hQ (k, e) ((reaches_pairStepKernel_iff pairLaw i j k e).mpr
          (Or.inr ⟨hji.trans hik, hke⟩))) with h_eq | ⟨hei, _⟩
      · exact False.elim (hki (Prod.ext_iff.mp h_eq).1)
      · exact (reaches_bellmanTransition_of_transProb_ne_zero pairLaw hke).trans hei
  · rintro ⟨hP, hij⟩ ⟨c, e⟩ hreach
    rcases (reaches_pairStepKernel_iff pairLaw i j c e).mp hreach with h_eq | ⟨hjc, hce⟩
    · rw [h_eq]; exact reaches_refl _ _
    · exact (reaches_pairStepKernel_iff pairLaw c e i j).mpr (Or.inr
        ⟨hP e (((reaches_bellmanTransition_of_transProb_ne_zero pairLaw hij).trans hjc).trans
          (reaches_bellmanTransition_of_transProb_ne_zero pairLaw hce)), hij⟩)

private noncomputable def pairInitMeasure (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) : ProbabilityMeasure (Fin d × Fin d) :=
  ⟨(uniformStateMeasure d : Measure (Fin d)) ⊗ₘ transitionKernel (bellmanTransition pairLaw),
    inferInstance⟩

@[simp]
private lemma toMeasure_pairInitMeasure_apply_singleton (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    (pairInitMeasure d pairLaw : Measure (Fin d × Fin d)) {(i, j)} =
      (d : ℝ≥0∞)⁻¹ * (transProb pairLaw i j : ℝ≥0∞) := by
  change ((uniformStateMeasure d : Measure (Fin d)) ⊗ₘ
    transitionKernel (bellmanTransition pairLaw)) {(i, j)} = _
  rw [Measure.compProd_apply (measurableSet_singleton (i, j))]
  simp_rw [show ∀ x : Fin d,
      transitionKernel (bellmanTransition pairLaw) x (Prod.mk x ⁻¹' {(i, j)}) =
        ({i} : Set (Fin d)).indicator (fun _ ↦ (transProb pairLaw i j : ℝ≥0∞)) x from fun x ↦ by
      by_cases hxi : x = i
      · subst hxi
        rw [Set.indicator_of_mem (Set.mem_singleton x),
          show Prod.mk x ⁻¹' {(x, j)} = {j} from by ext y; simp,
          transitionKernel_bellmanTransition_apply_singleton]
      · rw [Set.indicator_of_notMem hxi,
          show Prod.mk x ⁻¹' {(i, j)} = ∅ from by ext y; simp [hxi], measure_empty],
    lintegral_indicator_const (measurableSet_singleton i),
    toMeasure_uniformStateMeasure_apply_singleton, mul_comm]

private lemma hasLaw_pairChain_unif (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    HasLaw (fun (ω : BellmanProcessSpace d) t ↦ (ω.1 t, ω.1 (t + 1)))
      (markovChainLaw (pairInitMeasure d pairLaw : Measure (Fin d × Fin d))
        (transitionKernel (pairStepKernel pairLaw)))
      (bellmanProcessMeasure (uniformStateMeasure d) pairLaw) := by
  let P := bellmanProcessMeasure (uniformStateMeasure d) pairLaw
  let K : ℕ → BellmanProcessSpace d → Fin d × Fin d := fun t ω ↦ (ω.1 t, ω.1 (t + 1))
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (pairInitMeasure d pairLaw : Measure (Fin d × Fin d))
    (transitionKernel (pairStepKernel pairLaw)) fun t ↦
      (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp
        measurable_fst).aemeasurable).mpr fun n w ↦ ?_
  rw [prefixLaw_def, blockLaw_def, Measure.map_apply
    (measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t.1).prodMk
      (measurable_pi_apply (t.1 + 1))).comp measurable_fst) (measurableSet_singleton w)]
  change (bellmanProcessMeasure (uniformStateMeasure d) pairLaw)
      ((fun ω (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w}) = _
  by_cases hcompat : ∀ t : Fin n, (w t.castSucc).2 = (w t.succ).1
  · let path : ℕ → Fin d := fun s ↦
      if hs0 : s = 0 then (w 0).1
      else if hs : s - 1 < n + 1 then (w ⟨s - 1, hs⟩).2 else 0
    have hpath0 : path 0 = (w 0).1 := by simp [path]
    have hpath_succ : ∀ t : Fin (n + 1), path (t.1 + 1) = (w t).2 := fun t ↦ by
      simp only [path, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, t.isLt]
    have hpath_cast : ∀ t : Fin (n + 1), path t.1 = (w t).1 := fun t ↦
      Fin.cases hpath0 (fun k ↦ by
        rw [Fin.val_succ, ← hcompat k]; exact hpath_succ k.castSucc) t
    have hpre_eq : (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} =
        {ω : BellmanProcessSpace d | ∀ s ≤ n + 1, ω.1 s = path s} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq, K]
      refine ⟨fun h s hs ↦ ?_, fun h t ↦ Prod.ext
        ((h t.1 (Nat.le_succ_of_le (Nat.lt_succ_iff.mp t.isLt))).trans (hpath_cast t))
        ((h (t.1 + 1) (Nat.add_le_add_right (Nat.lt_succ_iff.mp t.isLt) 1)).trans
          (hpath_succ t))⟩
      rcases s with _ | m
      · exact (congrArg Prod.fst (h 0)).trans hpath0.symm
      · have hm : m < n + 1 := Nat.lt_of_succ_le hs
        exact (congrArg Prod.snd (h ⟨m, hm⟩)).trans (hpath_succ ⟨m, hm⟩).symm
    rw [hpre_eq, bellmanProcessMeasure_unif_cylinder d pairLaw (n + 1) path,
      ← Fin.prod_univ_eq_prod_range _ (n + 1),
      show (∏ t : Fin (n + 1), (transProb pairLaw (path t.1) (path (t.1 + 1)) : ℝ≥0∞)) =
        ∏ t : Fin (n + 1), (transProb pairLaw (w t).1 (w t).2 : ℝ≥0∞) from
        Finset.prod_congr rfl fun t _ ↦ by rw [hpath_cast t, hpath_succ t],
      Fin.prod_univ_succ, ← mul_assoc,
      ← toMeasure_pairInitMeasure_apply_singleton d pairLaw (w 0).1 (w 0).2]
    congr 1
    exact Finset.prod_congr rfl fun t _ ↦ by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hcompat t))), hcompat t]
  · push Not at hcompat; obtain ⟨t₀, ht₀⟩ := hcompat
    rw [show (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} = ∅ from by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          Set.mem_empty_iff_false, iff_false, K]
        intro h; exact ht₀ ((congrArg Prod.snd (h t₀.castSucc)).symm.trans
          (congrArg Prod.fst (h t₀.succ))),
      measure_empty]
    exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t₀) (by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₀ h))]))).symm

private lemma bellmanPairSeries_tfae (d : ℕ) [NeZero d] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (hprob : ∀ n, IsProbabilityMeasure
      ((bellmanProcessMeasure (uniformStateMeasure d) pairLaw).map (bellmanPartialSum γ n))) :
    [ ∃ η : ProbabilityMeasure ℝ, Tendsto
        (fun n ↦ ((bellmanProcessMeasure (uniformStateMeasure d) pairLaw).map
          (bellmanPartialSum γ n)).toProbabilityMeasure) atTop (𝓝 η),
      ∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw,
        ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g),
      ∀ i : Fin d, IsEssential (bellmanTransition pairLaw) i →
        Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
          (pairLaw i : Measure (ℝ × Fin d)) ].TFAE := by
  let P := bellmanProcessMeasure (uniformStateMeasure d) pairLaw
  let K : ℕ → BellmanProcessSpace d → Fin d × Fin d := fun t ω ↦ (ω.1 t, ω.1 (t + 1))
  let X : (Fin d × Fin d) → ℕ → BellmanProcessSpace d → ℝ := fun q t ω ↦ ω.2 (q, t)
  have htfae := tfae_modulatedPartialSum
    (ν₀ := pairInitMeasure d pairLaw) (Q := pairStepKernel pairLaw)
    (μ := fun q : Fin d × Fin d ↦ condRewardLaw pairLaw q.1 q.2) (γ := γ) (K := K) (X := X)
    (hasLaw_pairChain_unif d pairLaw)
    (iIndepFun_bellmanRewardArray (uniformStateMeasure d) pairLaw)
    ((indepFun_chain_bellmanRewardArray (uniformStateMeasure d) pairLaw).comp
      (measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      measurable_id)
    (fun q t ↦ hasLaw_bellmanRewardArray (uniformStateMeasure d) pairLaw q.1 q.2 t) hγ₀ hγ₁
  have h23 : (∀ q : Fin d × Fin d,
      IsAccessible (pairInitMeasure d pairLaw) (pairStepKernel pairLaw) q →
      IsEssential (pairStepKernel pairLaw) q →
      Integrable (fun x : ℝ ↦ max (Real.log |x|) 0)
        (condRewardLaw pairLaw q.1 q.2 : Measure ℝ)) ↔
      ∀ i : Fin d, IsEssential (bellmanTransition pairLaw) i →
        Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
          (pairLaw i : Measure (ℝ × Fin d)) := by
    simp only [Prod.forall]
    have hacc_ess : ∀ i j : Fin d,
        (IsAccessible (pairInitMeasure d pairLaw) (pairStepKernel pairLaw) (i, j) ∧
          IsEssential (pairStepKernel pairLaw) (i, j)) ↔
        (IsEssential (bellmanTransition pairLaw) i ∧ transProb pairLaw i j ≠ 0) := fun i j ↦ by
      rw [isEssential_pairStepKernel_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hi, hij⟩ ↦ ⟨⟨0, ?_⟩, hi, hij⟩⟩
      rw [pow_zero, show (1 : Kernel (Fin d × Fin d) (Fin d × Fin d)) = Kernel.id from rfl,
        Measure.id_comp, toMeasure_pairInitMeasure_apply_singleton]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d))
        (ENNReal.coe_ne_zero.mpr hij)
    constructor
    · intro h i hi; rw [integrable_logPlus_pairLaw_iff]; intro j hij
      simpa only [logPlus_eq_max_of_nonneg (abs_nonneg _)] using
        h i j ((hacc_ess i j).mpr ⟨hi, hij⟩).1 ((hacc_ess i j).mpr ⟨hi, hij⟩).2
    · intro h i j hacc hess
      obtain ⟨hi, hij⟩ := (hacc_ess i j).mp ⟨hacc, hess⟩
      simpa only [logPlus_eq_max_of_nonneg (abs_nonneg _)] using
        (integrable_logPlus_pairLaw_iff pairLaw i).mp (h i hi) j hij
  have h12 : (∃ η : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ (P.map (bellmanPartialSum γ n)).toProbabilityMeasure) atTop (𝓝 η)) ↔
      (∀ᵐ ω ∂P, ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)) := by
    simpa [bellmanPartialSum, modulatedPartialSum_def, P, K, X] using htfae.out 1 2
  have h23' : (∀ᵐ ω ∂P, ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)) ↔
      (∀ i : Fin d, IsEssential (bellmanTransition pairLaw) i →
        Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|) (pairLaw i : Measure (ℝ × Fin d))) := by
    simpa [bellmanPartialSum, modulatedPartialSum_def, P, K, X] using (htfae.out 2 3).trans h23
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23'
  tfae_finish

private lemma ae_bellmanProcessMeasure_dirac_of_unif (d : ℕ) [NeZero d]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {p : BellmanProcessSpace d → Prop}
    (hp : ∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw, p ω) (i : Fin d) :
    ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw, p ω := by
  have hmass_ne : (bellmanProcessMeasure (uniformStateMeasure d) pairLaw)
      {ω : BellmanProcessSpace d | ω.1 0 = i} ≠ 0 := by
    rw [show {ω : BellmanProcessSpace d | ω.1 0 = i} =
        {w : ℕ → Fin d | w 0 = i} ×ˢ Set.univ from by ext ω; simp,
      bellmanProcessMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero,
      show (1 : Kernel (Fin d) (Fin d)) = Kernel.id from rfl, Measure.id_comp,
      toMeasure_uniformStateMeasure_apply_singleton]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)
  rw [← cond_bellmanProcessMeasure_unif_eq_dirac d pairLaw i, ProbabilityTheory.cond, ae_iff]
  rw [smul_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr (ae_iff.mp (ae_restrict_of_ae hp))

private lemma tendsto_weakly_of_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    {η : ProbabilityMeasure ℝ} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, P.map (fun ω ↦ X n ω + Y n ω) = (η : Measure ℝ))
    (hzero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P.map (X n)).toProbabilityMeasure) atTop (𝓝 η) := by
  have : ∀ n, IsProbabilityMeasure (P.map (X n)) := fun n ↦
    ⟨by rw [Measure.map_apply (hX n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp
  let Fk : ℕ → Set ℝ := fun k ↦ {x : ℝ | Metric.infDist x F ≤ 1 / ((k : ℝ) + 1)}
  have hFk_closed : ∀ k, IsClosed (Fk k) := fun k ↦
    isClosed_le (Metric.continuous_infDist_pt F) continuous_const
  have hFk_inter : (⋂ k : ℕ, Fk k) = F := by
    ext x; simp only [Set.mem_iInter, Fk, Set.mem_ofPred_eq, hF.mem_iff_infDist_zero hF_ne]
    refine ⟨fun h ↦ le_antisymm ?_ Metric.infDist_nonneg, fun h k ↦ h ▸ by positivity⟩
    by_contra! hpos; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos; exact (h k).not_gt hk
  have hlim_Fk : Tendsto (fun k ↦ (η : Measure ℝ) (Fk k)) atTop (𝓝 ((η : Measure ℝ) F)) := by
    rw [← hFk_inter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hFk_closed k).measurableSet.nullMeasurableSet)
      (fun k₁ k₂ hk x (hx : Metric.infDist x F ≤ 1 / ((k₂ : ℝ) + 1)) ↦ hx.trans (by gcongr))
      ⟨0, measure_ne_top _ _⟩
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_Fk fun k ↦ ?_
  let ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
  have hle_n : ∀ n : ℕ, (P.map (X n)) F ≤ (η : Measure ℝ) (Fk k) + P {ω | ε < |Y n ω|} :=
    fun n ↦ by
      calc (P.map (X n)) F = P (X n ⁻¹' F) := Measure.map_apply (hX n) hF.measurableSet
        _ ≤ P (((fun ω ↦ X n ω + Y n ω) ⁻¹' Fk k) ∪ {ω | ε < |Y n ω|}) :=
          measure_mono fun ω hω ↦ by
            by_cases hY_le : |Y n ω| ≤ ε
            · left; simp only [Set.mem_preimage, Fk, Set.mem_ofPred_eq]
              calc Metric.infDist (X n ω + Y n ω) F
                  ≤ dist (X n ω + Y n ω) (X n ω) := Metric.infDist_le_dist_of_mem hω
                _ = |Y n ω| := by rw [Real.dist_eq, add_sub_cancel_left]
                _ ≤ ε := hY_le
            · right; exact lt_of_not_ge hY_le
        _ ≤ P ((fun ω ↦ X n ω + Y n ω) ⁻¹' Fk k) + P {ω | ε < |Y n ω|} := measure_union_le _ _
        _ = (η : Measure ℝ) (Fk k) + P {ω | ε < |Y n ω|} := by
            rw [show (fun ω ↦ X n ω + Y n ω) ⁻¹' Fk k = (X n + Y n) ⁻¹' Fk k from rfl,
              ← Measure.map_apply ((hX n).add (hY n)) (hFk_closed k).measurableSet]
            change (P.map (fun ω ↦ X n ω + Y n ω)) (Fk k) + _ = _
            rw [hlaw n]
  have hzero_tail : Tendsto (fun n : ℕ ↦ P {ω | ε < |Y n ω|}) atTop (𝓝 0) := by
    have hind_tend : Tendsto (fun n : ℕ ↦
        ∫ ω, ({ω' : Ω | ε < |Y n ω'|} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hY n)))).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [norm_indicator_eq_indicator_norm]
        exact Set.indicator_le' (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) ω
      · filter_upwards [hzero] with ω hω
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (Metric.ball_mem_nhds 0 hε))
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
        have hnot : ¬ (ε < |Y n ω|) :=
          not_lt.mpr (le_of_lt (by simpa [Real.dist_eq, sub_zero] using hN n hn))
        exact (Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))).symm
    have hreal : Tendsto (fun n : ℕ ↦ P.real {ω | ε < |Y n ω|}) atTop (𝓝 0) :=
      (hind_tend.congr' (Eventually.of_forall fun n ↦ by
        have h_meas_eps : MeasurableSet {ω' : Ω | ε < |Y n ω'|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY n))
        rw [integral_indicator_const (1 : ℝ) h_meas_eps, smul_eq_mul, mul_one])).trans_eq
          (by simp)
    have h_of : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | ε < |Y n ω|})) atTop
        (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using h_of
  exact (limsup_le_limsup (Eventually.of_forall hle_n)).trans_eq
    ((by simpa only [add_zero] using tendsto_const_nhds.add hzero_tail :
      Tendsto (fun n ↦ (η : Measure ℝ) (Fk k) + P {ω | ε < |Y n ω|}) atTop
        (𝓝 ((η : Measure ℝ) (Fk k)))).limsup_eq)

private lemma tendsto_iterate_series_of_ae_summable {d : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (hsumm : ∀ i : Fin d, ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw,
      Summable (fun t : ℕ ↦ γ ^ t * |ω.2 ((ω.1 t, ω.1 (t + 1)), t)|))
    (ν : Fin d → ProbabilityMeasure ℝ) :
    let η : Fin d → ProbabilityMeasure ℝ := fun i ↦
      ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).map
        (bellmanSeriesRV γ)).toProbabilityMeasure
    Tendsto (fun n ↦ (bellmanOp γ pairLaw)^[n] ν) atTop (𝓝 η) := by
  extract_lets η; rw [tendsto_pi_nhds]; intro i
  let P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
  let P_ν := Measure.pi fun j : Fin d ↦ (ν j : Measure ℝ)
  have hae_lim : ∀ᵐ z ∂(P_i.prod P_ν),
      Tendsto (fun n ↦ bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n))
        atTop (𝓝 (bellmanSeriesRV γ z.1)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hsumm i)] with z hz
    have hnorm_sum : Summable (fun t : ℕ ↦ ‖γ ^ t * z.1.2 ((z.1.1 t, z.1.1 (t + 1)), t)‖) :=
      hz.congr fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]
    have hsum : Tendsto (fun n ↦ bellmanPartialSum γ n z.1) atTop (𝓝 (bellmanSeriesRV γ z.1)) :=
      hnorm_sum.of_norm.hasSum.tendsto_sum_nat
    have hrem : Tendsto (fun n ↦ γ ^ n * z.2 (z.1.1 n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const (∑ j : Fin d, |z.2 j|))
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le n)]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin d ↦ |z.2 j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ (z.1.1 n))) (pow_nonneg hγ₀.le n))
    simpa only [add_zero] using hsum.add hrem
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hmeas_n : ∀ n : ℕ, Measurable (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
      bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)) := fun n ↦
    (measurable_bellmanPartialSum γ n).comp measurable_fst |>.add
      (measurable_const.mul (measurable_modulatedTerm
        (X := fun (j : Fin d) (z : BellmanProcessSpace d × (Fin d → ℝ)) ↦ z.2 j)
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst))
        fun j ↦ (measurable_pi_apply j).comp measurable_snd))
  have hint_tend : Tendsto (fun n ↦
      ∫ z, f (bellmanPartialSum γ n z.1 + γ ^ n * z.2 (z.1.1 n)) ∂(P_i.prod P_ν))
      atTop (𝓝 (∫ z, f (bellmanSeriesRV γ z.1) ∂(P_i.prod P_ν))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp (hmeas_n n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun z ↦ f.norm_coe_le_norm _)
      (by filter_upwards [hae_lim] with z hz; exact (f.continuous.tendsto _).comp hz)
  refine hint_tend.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · rw [iterate_bellmanOp_eq_law γ pairLaw ν n i,
      integral_map (hmeas_n n).aemeasurable f.continuous.aestronglyMeasurable]
  · simp only [η, Measure.coe_toProbabilityMeasure]
    have hcomp : (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦ bellmanSeriesRV γ z.1) =
        (bellmanSeriesRV γ) ∘ Prod.fst := rfl
    change 𝓝 (∫ z : BellmanProcessSpace d × (Fin d → ℝ),
        f ((bellmanSeriesRV γ ∘ Prod.fst) z) ∂(P_i.prod P_ν)) = _
    rw [← integral_map ((measurable_bellmanSeriesRV γ).comp measurable_fst).aemeasurable
        f.continuous.aestronglyMeasurable,
      ← Measure.map_map (measurable_bellmanSeriesRV γ) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]

/-- Equivalence between almost-sure convergence and almost-sure absolute convergence of
`bellmanPartialSum γ n` under `bellmanProcessMeasure (uniformStateMeasure d) pairLaw`. -/
theorem ae_summable_norm_bellmanSeries_iff (d : ℕ) [NeZero d] {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    (∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw,
        Summable (fun t : ℕ ↦ γ ^ t * |ω.2 ((ω.1 t, ω.1 (t + 1)), t)|)) ↔
      (∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw,
        ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g)) := by
  simpa [bellmanPartialSum, modulatedPartialSum_def] using ae_summable_norm_modulatedPartialSum_iff
    (ν₀ := pairInitMeasure d pairLaw) (Q := pairStepKernel pairLaw)
    (μ := fun q : Fin d × Fin d ↦ condRewardLaw pairLaw q.1 q.2) (γ := γ)
    (K := fun t (ω : BellmanProcessSpace d) ↦ (ω.1 t, ω.1 (t + 1)))
    (X := fun q t (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
    (hasLaw_pairChain_unif d pairLaw) (iIndepFun_bellmanRewardArray (uniformStateMeasure d) pairLaw)
    ((indepFun_chain_bellmanRewardArray (uniformStateMeasure d) pairLaw).comp
      (measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      measurable_id)
    (fun q t ↦ hasLaw_bellmanRewardArray (uniformStateMeasure d) pairLaw q.1 q.2 t) hγ₀ hγ₁

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ae_summable_of_fixedPoint (d : ℕ) [NeZero d] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) :
    ∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw,
      Summable (fun t : ℕ ↦ γ ^ t * |ω.2 ((ω.1 t, ω.1 (t + 1)), t)|) := by
  have hiter : ∀ n : ℕ, (bellmanOp γ pairLaw)^[n] η = η := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, hfix, ih]
  have hweak_i : ∀ i : Fin d,
      Tendsto (fun n ↦ ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).map
        (bellmanPartialSum γ n)).toProbabilityMeasure) atTop (𝓝 (η i)) := fun i ↦ by
    let P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
    let P_η := Measure.pi fun j : Fin d ↦ (η j : Measure ℝ)
    have hmeas_rem : ∀ n : ℕ, Measurable (fun z : BellmanProcessSpace d × (Fin d → ℝ) ↦
        γ ^ n * z.2 (z.1.1 n)) := fun n ↦
      measurable_const.mul (measurable_modulatedTerm
        (X := fun (j : Fin d) (z : BellmanProcessSpace d × (Fin d → ℝ)) ↦ z.2 j)
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst))
        fun j ↦ (measurable_pi_apply j).comp measurable_snd)
    have htend := tendsto_weakly_of_add_tendsto_zero (P := P_i.prod P_η) (η := η i)
      (fun n ↦ (measurable_bellmanPartialSum γ n).comp measurable_fst) hmeas_rem
      (fun n ↦ (iterate_bellmanOp_eq_law γ pairLaw η n i).symm.trans (by rw [hiter n]))
      (Eventually.of_forall fun z ↦ tendsto_zero_iff_norm_tendsto_zero.2 <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_mul] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const (∑ j : Fin d, |z.2 j|))
          (fun _ ↦ norm_nonneg _) fun n ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le n)]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin d ↦ |z.2 j|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ (z.1.1 n))) (pow_nonneg hγ₀.le n))
    refine htend.congr fun n ↦ ?_
    ext1; simp only [Measure.coe_toProbabilityMeasure]
    rw [← Measure.map_map (measurable_bellmanPartialSum γ n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  let P_unif := bellmanProcessMeasure (uniformStateMeasure d) pairLaw
  have hprob_unif : ∀ n, IsProbabilityMeasure (P_unif.map (bellmanPartialSum γ n)) := fun n ↦
    ⟨by rw [Measure.map_apply (measurable_bellmanPartialSum γ n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • (η i : Measure ℝ), ⟨by
      rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d))
        (ENNReal.natCast_ne_top d)]⟩⟩
  have hweak_unif : Tendsto (fun n ↦ (P_unif.map (bellmanPartialSum γ n)).toProbabilityMeasure)
      atTop (𝓝 μ_lim) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hint_n : ∀ n : ℕ, ∫ x, f x ∂(P_unif.map (bellmanPartialSum γ n)) =
        ∑ i : Fin d, (d : ℝ)⁻¹ * ∫ x, f x ∂((bellmanProcessMeasure (diracStateMeasure i)
          pairLaw).map (bellmanPartialSum γ n)) := fun n ↦ by
      dsimp only [P_unif]
      have hfi : ∀ i : Fin d, Integrable (fun ω ↦ f (bellmanPartialSum γ n ω))
          (bellmanProcessMeasure (diracStateMeasure i) pairLaw) := fun _ ↦
        Integrable.of_bound
          (f.continuous.measurable.comp (measurable_bellmanPartialSum γ n)).aestronglyMeasurable
          ‖f‖ (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
      rw [integral_map (measurable_bellmanPartialSum γ n).aemeasurable
        f.continuous.aestronglyMeasurable, bellmanProcessMeasure_unif_eq_sum_dirac d pairLaw,
        integral_finsetSum_measure (fun i _ ↦ (hfi i).smul_measure
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne d))))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
          integral_map (measurable_bellmanPartialSum γ n).aemeasurable
            f.continuous.aestronglyMeasurable]
    have hint_lim : ∫ x, f x ∂(μ_lim : Measure ℝ) =
        ∑ i : Fin d, (d : ℝ)⁻¹ * ∫ x, f x ∂(η i : Measure ℝ) := by
      change ∫ x, f x ∂(∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • (η i : Measure ℝ)) = _
      rw [integral_finsetSum_measure (fun i _ ↦ (f.integrable _).smul_measure
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne d))))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [hint_lim]
    exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
      Tendsto.const_mul _ (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
        (hweak_i i) f)).congr' (Eventually.of_forall fun n ↦ (hint_n n).symm)
  have hweak_ex : ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ (P_unif.map (bellmanPartialSum γ n)).toProbabilityMeasure)
        atTop (𝓝 μ) := ⟨μ_lim, hweak_unif⟩
  exact (ae_summable_norm_bellmanSeries_iff d hγ₀ hγ₁ pairLaw).mpr
    (((bellmanPairSeries_tfae d hγ₀ hγ₁ pairLaw hprob_unif).out 1 2).mp hweak_ex)

/-- **Existence and uniqueness equivalence for the simplified distributional Bellman operator**:
for `0 < γ < 1` and `d ≥ 1`, existence of a fixed point of `bellmanOp γ pairLaw`, finiteness of
$\mathbb{E}[\log^+ |R_i|]$ for every essential state `i`, almost-sure convergence of
`bellmanPartialSum γ n` under uniform start, global weak convergence of
`(bellmanOp γ pairLaw)^[n] ν` for every `ν`, and weak convergence of `(bellmanOp γ pairLaw)^[n] ν`
for some `ν` are all equivalent. -/
theorem tfae_bellmanOp_existence (d : ℕ) [NeZero d] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    [ ∃ η : Fin d → ProbabilityMeasure ℝ, bellmanOp γ pairLaw η = η,
      ∀ i : Fin d, IsEssential (bellmanTransition pairLaw) i →
        Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
          (pairLaw i : Measure (ℝ × Fin d)),
      ∀ᵐ ω ∂bellmanProcessMeasure (uniformStateMeasure d) pairLaw,
        ∃ g : ℝ, Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 g),
      ∀ ν : Fin d → ProbabilityMeasure ℝ, ∃ η : Fin d → ProbabilityMeasure ℝ,
        Tendsto (fun n ↦ (bellmanOp γ pairLaw)^[n] ν) atTop (𝓝 η),
      ∃ ν η : Fin d → ProbabilityMeasure ℝ,
        Tendsto (fun n ↦ (bellmanOp γ pairLaw)^[n] ν) atTop (𝓝 η) ].TFAE := by
  have hprob : ∀ n, IsProbabilityMeasure
      ((bellmanProcessMeasure (uniformStateMeasure d) pairLaw).map (bellmanPartialSum γ n)) :=
    fun n ↦ ⟨by rw [Measure.map_apply (measurable_bellmanPartialSum γ n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  tfae_have 3 ↔ 2 := (bellmanPairSeries_tfae d hγ₀ hγ₁ pairLaw hprob).out 2 3
  tfae_have 3 → 4 := fun hconv ν ↦ ⟨_, tendsto_iterate_series_of_ae_summable hγ₀ hγ₁ pairLaw
    (fun i ↦ ae_bellmanProcessMeasure_dirac_of_unif d pairLaw
      ((ae_summable_norm_bellmanSeries_iff d hγ₀ hγ₁ pairLaw).mpr hconv) i) ν⟩
  tfae_have 4 → 5 := fun h ↦ ⟨fun _ ↦ ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩, h _⟩
  tfae_have 5 → 1 := fun ⟨ν, η, hη⟩ ↦ ⟨η, tendsto_nhds_unique
    (((continuous_bellmanOp γ pairLaw).tendsto η).comp hη)
    ((hη.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [← Function.iterate_succ_apply' (bellmanOp γ pairLaw) n ν])⟩
  tfae_have 1 → 3 := fun ⟨η, hfix⟩ ↦ (ae_summable_norm_bellmanSeries_iff d hγ₀ hγ₁ pairLaw).mp
    (ae_summable_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix)
  tfae_finish

private lemma fixedPoint_eq_seriesLaw (d : ℕ) [NeZero d] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) :
    η = fun i ↦ ((bellmanProcessMeasure (diracStateMeasure i) pairLaw).map
      (bellmanSeriesRV γ)).toProbabilityMeasure := by
  have hsumm := ae_summable_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix
  have htend_η := tendsto_iterate_series_of_ae_summable hγ₀ hγ₁ pairLaw
    (fun i ↦ ae_bellmanProcessMeasure_dirac_of_unif d pairLaw hsumm i) η
  have hiter : ∀ n : ℕ, (bellmanOp γ pairLaw)^[n] η = η := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, hfix, ih]
  simp_rw [hiter] at htend_η
  exact tendsto_nhds_unique tendsto_const_nhds htend_η

/-- Global weak convergence `(bellmanOp γ pairLaw)^[n] ν → η` for every initial family `ν`
whenever `η` is a fixed point of `bellmanOp γ pairLaw` and `0 < γ < 1`. -/
theorem tendsto_iterate_bellmanOp_of_fixedPoint {d : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    (ν : Fin d → ProbabilityMeasure ℝ) :
    Tendsto (fun n ↦ (bellmanOp γ pairLaw)^[n] ν) atTop (𝓝 η) := by
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim ν η]
    exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  · have : NeZero d := ⟨hd⟩
    have hsumm := ae_summable_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix
    rw [fixedPoint_eq_seriesLaw d hγ₀ hγ₁ pairLaw hfix]
    exact tendsto_iterate_series_of_ae_summable hγ₀ hγ₁ pairLaw
      (fun i ↦ ae_bellmanProcessMeasure_dirac_of_unif d pairLaw hsumm i) ν

/-- Uniqueness of the fixed point of `bellmanOp γ pairLaw` when `0 < γ < 1`. -/
theorem unique_fixedPoint_bellmanOp {d : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η₁ η₂ : Fin d → ProbabilityMeasure ℝ}
    (h₁ : bellmanOp γ pairLaw η₁ = η₁) (h₂ : bellmanOp γ pairLaw η₂ = η₂) :
    η₁ = η₂ := by
  have htend := tendsto_iterate_bellmanOp_of_fixedPoint hγ₀ hγ₁ pairLaw h₁ η₂
  have hiter : ∀ n : ℕ, (bellmanOp γ pairLaw)^[n] η₂ = η₂ := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, h₂, ih]
  simp_rw [hiter] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Representation of the `i`-th component of the unique fixed point `η` of `bellmanOp γ pairLaw`
as the law of the infinite series `bellmanSeriesRV γ` under both Dirac start at `i` and uniform
start conditioned on `ω.1 0 = i`. -/
theorem hasLaw_bellmanSeriesRV_of_fixedPoint (d : ℕ) [NeZero d] {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η) (i : Fin d) :
    (η i : Measure ℝ) =
        (bellmanProcessMeasure (diracStateMeasure i) pairLaw).map (bellmanSeriesRV γ) ∧
      (η i : Measure ℝ) =
        (ProbabilityTheory.cond (bellmanProcessMeasure (uniformStateMeasure d) pairLaw)
          {ω : BellmanProcessSpace d | ω.1 0 = i}).map (bellmanSeriesRV γ) := by
  have h1 : (η i : Measure ℝ) =
      (bellmanProcessMeasure (diracStateMeasure i) pairLaw).map (bellmanSeriesRV γ) := by
    rw [fixedPoint_eq_seriesLaw d hγ₀ hγ₁ pairLaw hfix]; simp
  exact ⟨h1, h1.trans (by rw [cond_bellmanProcessMeasure_unif_eq_dirac])⟩

end ExistenceTheorem


end Papers.arxiv_2202_00081
