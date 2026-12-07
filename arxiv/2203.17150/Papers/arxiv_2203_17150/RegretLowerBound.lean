module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2203_17150.StochasticBounds

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2203_17150.Duality
import Papers.arxiv_2203_17150.SamplePathBounds

/-! # Minimax Regret Lower Bound, Benchmark Counterexamples, and Non-Vacuity Witnesses

Formalizes Section 4.3 of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning for
Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations
* `algZeroToll`, `algZeroToll_pathwiseRegret_le_zero`, `algZeroToll_expectedRegret_le_zero`
* `SingleEdge`, `lbNetwork`, `fairCoinBool`, `fairCoinSeq`,
  `exists_iid_witness_algGradientDescent_sqrt_bounds`
* `algCapacityPool`, `offlineOptCost_lbNetwork`, `algCapacityPool_expectedViolation_eq_zero`,
  `algCapacityPool_expectedRegret_le_zero`
* `exAnteDualObj`, `exAnteFluidOptCost`, `fluidRegret`, `rademacherSum`,
  `lb_fluidRegret_add_expectedViolation_ge`, `lb_max_fluidRegret_expectedViolation_ge`,
  `lb_fluidRegret_ge_of_zero_violation`, `exists_iid_fluidRegret_lower_bound`

## Source correspondence & notes
Formalizes Section 4.3 (Theorem 3, lines 455–470) of
`Arxiv_March_2022.tex` (`arXiv:2203.17150v1`); see `README.md#formalization-notes`:
(1) without a violation constraint, `algZeroToll` achieves `expectedRegret ≤ 0`;
(2) with `pathwiseViolation = 0`, per-period `offlineOptCost` vs. pooled violation lets
`algCapacityPool` achieve `expectedRegret ≤ 0` (`T ≥ 2`), and lines 460/466 vary outside costs
and multiply `(S_1 - T)_+` by `2` instead of `1`; (3) against `T * exAnteFluidOptCost`, every
policy satisfies `fluidRegret + expectedViolation ≥ √T / (2 √3)`. -/

public section
namespace Papers.arxiv_2203_17150
open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Unconstrained zero-toll counterexample (`algZeroToll`) -/

/-- Privacy-preserving tolling policy setting zero tolls on every edge at every period. -/
@[expose] def algZeroToll (V : Type*) (Q : V → V → Type*) : TollingPolicy V Q := ⟨fun _ _ ↦ 0⟩
@[simp] theorem algZeroToll_nextToll (V : Type*) (Q : V → V → Type*) (t : ℕ)
    (hist : Fin t → TauCeti.Assignment Q ℝ) : (algZeroToll V Q).nextToll t hist = 0 := rfl
/-- `algZeroToll` produces nonnegative edge tolls for every history. -/
theorem isNonnegTollPolicy_algZeroToll (V : Type*) (Q : V → V → Type*) :
    IsNonnegTollPolicy (algZeroToll V Q) := fun _ _ _ _ _ ↦ le_rfl
@[simp] theorem algZeroToll_policyToll {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q) {U : Type*} [Finite U] (lam : U → ℝ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (eqChoice : ∀ t τ_t,
      {p : PathFlow V Q U (od t) × (U → ℝ) // IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2})
    (t : ℕ) : policyToll N lam (algZeroToll V Q) od v eqChoice t = 0 := by
  rw [policyToll_eq N, algZeroToll_nextToll]

/-- On every finite road network and sample path, `algZeroToll` achieves `pathwiseRegret ≤ 0`. -/
theorem algZeroToll_pathwiseRegret_le_zero {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (eqChoice : ∀ t τ_t,
      {p : PathFlow V Q U (od t) × (U → ℝ) // IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2})
    (T : ℕ) : pathwiseRegret N lam od v (policyPathFlow N lam (algZeroToll V Q) od v eqChoice)
      (policyOutsideFlow N lam (algZeroToll V Q) od v eqChoice) T ≤ 0 :=
  (pathwiseRegret_le_of_nonneg_tolls N lam od v (policyToll N lam (algZeroToll V Q) od v eqChoice)
    _ _ (policyToll_nonneg N lam (isNonnegTollPolicy_algZeroToll V Q) od v eqChoice)
    (policy_isEquilibrium N lam (algZeroToll V Q) od v eqChoice) T).trans_eq
    (by simp [TauCeti.assignmentCost_def])

/-- On any measure space `(Ω, P)` with integrable closed-loop regret, `algZeroToll` achieves
`expectedRegret ≤ 0` under any equilibrium selector `eqChoice`. -/
theorem algZeroToll_expectedRegret_le_zero {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow V Q U (od t ω) × (U → ℝ) //
      IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2})
    (T : ℕ) (hint_reg : Integrable (fun ω ↦ pathwiseRegret N lam (od · ω) (v · ω)
      (policyPathFlow N lam (algZeroToll V Q) (od · ω) (v · ω) (eqChoice ω))
      (policyOutsideFlow N lam (algZeroToll V Q) (od · ω) (v · ω) (eqChoice ω)) T) P) :
    let π := algZeroToll V Q
    expectedRegret N lam P od v (fun t ω ↦ policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
      (fun t ω ↦ policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) T ≤ 0 := by
  intro π; exact (expectedRegret_le_of_nonneg_tolls N lam P od v
    (fun t ω ↦ policyToll N lam π (od · ω) (v · ω) (eqChoice ω) t) _ _
    (fun t ω _ _ e ↦ policyToll_nonneg N lam (isNonnegTollPolicy_algZeroToll V Q) _ _
      (eqChoice ω) t e)
    (fun t ω ↦ policy_isEquilibrium N lam π _ _ (eqChoice ω) t) T hint_reg
    (by simp [π, TauCeti.assignmentCost_def])).trans_eq (by simp [π, TauCeti.assignmentCost_def])

/-! ### 2. Concrete one-edge, two-user i.i.d. instance and non-vacuity witness -/

/-- Directed arrow family on `Bool` with a single edge `edge : SingleEdge false true`. -/
inductive SingleEdge : Bool → Bool → Type
  /-- The unique directed edge from origin `false` to destination `true`. -/
  | edge : SingleEdge false true
/-- Each hom-type `SingleEdge a b` has at most one inhabitant. -/
instance instSubsingletonSingleEdge (a b : Bool) : Subsingleton (SingleEdge a b) :=
  ⟨fun x y ↦ by cases x; cases y; rfl⟩
/-- Decidable equality on `SingleEdge a b`. -/
instance instDecidableEqSingleEdge (a b : Bool) : DecidableEq (SingleEdge a b) :=
  fun x y ↦ isTrue (Subsingleton.elim x y)
/-- Finite enumeration of `SingleEdge a b` for each vertex pair `(a, b)`. -/
instance instFintypeSingleEdge : ∀ a b : Bool, Fintype (SingleEdge a b)
  | false, true => ⟨{.edge}, fun x ↦ by cases x; simp⟩
  | false, false | true, false | true, true => ⟨∅, fun x ↦ nomatch x⟩

/-- The unique simple directed path from `false` to `true` in `SingleEdge`. -/
def singleEdgePath : TauCeti.SimplePath SingleEdge false true :=
  TauCeti.SimplePath.single .edge Bool.false_ne_true
/-- Every simple directed path from `false` to `true` in `SingleEdge` equals `singleEdgePath`. -/
theorem singleEdge_simplePath_eq (P : TauCeti.SimplePath SingleEdge false true) :
    P = singleEdgePath := by rcases P with ⟨w, _⟩; cases w with | @cons _ _ q e =>
  cases e; cases q with | nil => rfl | cons _ e' => nomatch e'
@[simp] theorem simplePathFinset_singleEdge :
    TauCeti.simplePathFinset SingleEdge false true = {singleEdgePath} := by
  ext P; simp [singleEdge_simplePath_eq P]

private lemma sum_singleEdge (g : ∀ a b : Bool, SingleEdge a b → ℝ) :
    (∑ a : Bool, ∑ b : Bool, ∑ e : SingleEdge a b, g a b e) = g false true .edge := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp [
    show (Finset.univ : Finset (SingleEdge false false)) = ∅ from rfl,
    show (Finset.univ : Finset (SingleEdge false true)) = {.edge} from rfl,
    show (Finset.univ : Finset (SingleEdge true false)) = ∅ from rfl,
    show (Finset.univ : Finset (SingleEdge true true)) = ∅ from rfl]
private lemma walkCost_singleEdgePath (c : TauCeti.Assignment SingleEdge ℝ) :
    TauCeti.walkCost c singleEdgePath.1 = c .edge := by simp [singleEdgePath]

/-- Concrete one-edge road network with unit capacity `1` and unit travel latency `1`. -/
def lbNetwork : RoadNetwork Bool SingleEdge :=
  ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one⟩
/-- Constant outside-option cost `λ_u = 2` for both users `u : Bool`. -/
def lbLam : Bool → ℝ := fun _ ↦ 2
/-- Constant origin-destination pair `(false, true)` for both users across all periods and `ω`. -/
abbrev lbOD : ℕ → (ℕ → Bool) → Bool → Bool × Bool := fun _ _ _ ↦ (false, true)
/-- Stochastic user value-of-time process taking value `1` when `ω t = true` and `3` otherwise. -/
def lbVoT : ℕ → (ℕ → Bool) → Bool → ℝ := fun t ω _ ↦ if ω t then 1 else 3

/-- Symmetric fair-coin probability measure `(1 / 2) • (δ_true + δ_false)` on `Bool`. -/
noncomputable def fairCoinBool : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
/-- `fairCoinBool` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBool : IsProbabilityMeasure fairCoinBool := ⟨by
  simp only [fairCoinBool, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel] <;> simp⟩
/-- Infinite i.i.d. fair-coin product probability measure on `ℕ → Bool`. -/
noncomputable def fairCoinSeq : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairCoinBool)
/-- `fairCoinSeq` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinSeq : IsProbabilityMeasure fairCoinSeq := by
  dsimp only [fairCoinSeq]; infer_instance

private lemma integral_eval_fairCoinSeq (t : ℕ) (g : Bool → ℝ) :
    ∫ ω, g (ω t) ∂fairCoinSeq = (g true + g false) / 2 := by
  have hb : ∫ b, g b ∂fairCoinBool = (g true + g false) / 2 := by
    rw [fairCoinBool, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      show (1 / 2 : ENNReal).toReal = 1 / 2 by norm_num, smul_eq_mul]; ring
  rw [← hb, ← Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinBool) t,
    integral_map (measurable_pi_apply t).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

/-- Under `fairCoinSeq`, `(lbOD t, lbVoT t)` is mutually independent across periods `t : ℕ`. -/
theorem iIndepFun_lbOD_lbVoT : iIndepFun (fun t ω ↦ (lbOD t ω, lbVoT t ω)) fairCoinSeq :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinBool)
    (X := fun _ (b : Bool) ↦ (fun _ ↦ (false, true), fun _ ↦ if b then (1 : ℝ) else 3))
    (fun _ ↦ Measurable.of_discrete)
/-- Under `fairCoinSeq`, `(lbOD t, lbVoT t)` has the same law as `(lbOD 0, lbVoT 0)` for all `t`. -/
theorem identDistrib_lbOD_lbVoT (t : ℕ) : IdentDistrib (fun ω ↦ (lbOD t ω, lbVoT t ω))
    (fun ω ↦ (lbOD 0 ω, lbVoT 0 ω)) fairCoinSeq fairCoinSeq :=
  ({ aemeasurable_fst := (measurable_pi_apply t).aemeasurable
     aemeasurable_snd := (measurable_pi_apply 0).aemeasurable, map_eq := by
       dsimp only [fairCoinSeq]; rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] } :
    IdentDistrib (fun ω : ℕ → Bool ↦ ω t) (fun ω ↦ ω 0) fairCoinSeq fairCoinSeq).comp
    (u := fun b : Bool ↦ (fun _ ↦ (false, true), fun _ ↦ if b then (1 : ℝ) else 3))
    Measurable.of_discrete
/-- Values of time `lbVoT t ω u` are nonnegative. -/
theorem lbVoT_nonneg (t : ℕ) (u : Bool) (ω : ℕ → Bool) : 0 ≤ lbVoT t ω u := by
  simp only [lbVoT]; split_ifs <;> norm_num
/-- Initial values of time `lbVoT 0 · u` are Bochner integrable under `fairCoinSeq`. -/
theorem integrable_lbVoT_zero (u : Bool) : Integrable (fun ω ↦ lbVoT 0 ω u) fairCoinSeq := by
  refine Integrable.of_bound ((Measurable.of_discrete (f := fun b : Bool ↦
    if b then (1 : ℝ) else 3)).comp (measurable_pi_apply 0)).aestronglyMeasurable 3
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [lbVoT, Real.norm_eq_abs]; split_ifs <;> norm_num)
/-- Outside-option costs `lbLam u` are nonnegative. -/
theorem lbLam_nonneg (u : Bool) : 0 ≤ lbLam u := by norm_num [lbLam]

/-- Concrete i.i.d. non-vacuity witness simultaneously inhabiting all hypotheses and `O(√T)`
conclusions of `algGradientDescent_sqrt_regret_and_violation`, including existence of a measurable
equilibrium selector (`canonicalEqChoice`). -/
theorem exists_iid_witness_algGradientDescent_sqrt_bounds :
    ∃ (N : RoadNetwork Bool SingleEdge) (lam : Bool → ℝ) (P : Measure (ℕ → Bool))
      (od : ℕ → (ℕ → Bool) → Bool → Bool × Bool) (v : ℕ → (ℕ → Bool) → Bool → ℝ),
      iIndepFun (fun t ω ↦ (od t ω, v t ω)) P ∧
      (∀ t, IdentDistrib (fun ω ↦ (od t ω, v t ω)) (fun ω ↦ (od 0 ω, v 0 ω)) P P) ∧
      (∀ t u ω, 0 ≤ v t ω u) ∧ (∀ u, Integrable (fun ω ↦ v 0 ω u) P) ∧ (∀ u, 0 ≤ lam u) ∧
      (∃ ω₁ ω₂, v 0 ω₁ ≠ v 0 ω₂) ∧
      (∀ T : ℕ, ∃ eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (od t ω) × (Bool → ℝ) //
        IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2},
        let γ : ℝ := 1 / √(T : ℝ)
        let π := algGradientDescent N.capacity γ
        (∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
          (policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
          (policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)) P) ∧
        (∀ t < T, AEMeasurable (fun ω ↦
          policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) P)) ∧
      ∀ (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (od t ω) × (Bool → ℝ) //
          IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2}) (T : ℕ),
        let γ : ℝ := 1 / √(T : ℝ)
        let π := algGradientDescent N.capacity γ
        (∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
          (policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
          (policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)) P) →
        (∀ t < T, AEMeasurable (fun ω ↦
          policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) P) →
        expectedRegret N lam P od v
            (fun t ω ↦ policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
            (fun t ω ↦ policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) T ≤
          ((edgeCard Bool SingleEdge : ℝ) * (Fintype.card Bool + maxEdgeCapacity N) ^ 2 / 2) *
            √(T : ℝ) ∧
        expectedViolation N P (fun t ω ↦ policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) T ≤
          (edgeCard Bool SingleEdge : ℝ) *
            (maxNonnegVal lam + maxEdgeCapacity N + Fintype.card Bool) * √(T : ℝ) := by
  refine ⟨lbNetwork, lbLam, fairCoinSeq, lbOD, lbVoT, iIndepFun_lbOD_lbVoT,
    identDistrib_lbOD_lbVoT, lbVoT_nonneg, integrable_lbVoT_zero, lbLam_nonneg,
    ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by have h0 := congrFun h false; norm_num [lbVoT] at h0⟩,
    fun T ↦ ?_, fun eqChoice T hsys hflow ↦ algGradientDescent_sqrt_regret_and_violation
      lbNetwork lbLam fairCoinSeq lbOD lbVoT iIndepFun_lbOD_lbVoT identDistrib_lbOD_lbVoT
      lbVoT_nonneg integrable_lbVoT_zero lbLam_nonneg eqChoice T hsys hflow⟩
  have hmeas := aemeasurable_algGradientDescent_canonicalEqChoice lbNetwork lbLam (1 / √(T : ℝ))
    fairCoinSeq lbOD lbVoT (fun t ↦ (identDistrib_lbOD_lbVoT t).aemeasurable_fst)
  exact ⟨fun ω t τ ↦ canonicalEqChoice lbNetwork lbLam (lbOD t ω) (lbVoT t ω) τ,
    fun t _ ↦ hmeas.2.2 t, fun t _ ↦ hmeas.2.1 t⟩

/-! ### Finite-horizon cylinder helpers and single-edge cost identities -/

private def extendRange (T : ℕ) (y : Finset.range T → Bool) (n : ℕ) : Bool :=
  if h : n ∈ Finset.range T then y ⟨n, h⟩ else false
private lemma integrable_of_dependsOn_range (T : ℕ) {G : (ℕ → Bool) → ℝ}
    (hdep : ∀ ω₁ ω₂ : ℕ → Bool, (∀ s < T, ω₁ s = ω₂ s) → G ω₁ = G ω₂) :
    Integrable G fairCoinSeq := by
  let H : (Finset.range T → Bool) → ℝ := fun y ↦ G (extendRange T y)
  have hEq : G = H ∘ (Finset.range T).restrict := funext fun ω ↦
    hdep ω _ fun s hs ↦ by simp [extendRange, Finset.mem_range.mpr hs]
  refine Integrable.of_bound (hEq ▸ Measurable.of_discrete.comp
    (Finset.measurable_restrict _)).aestronglyMeasurable (∑ y, |H y|)
    (Filter.Eventually.of_forall fun ω ↦ ?_); rw [Real.norm_eq_abs, congrFun hEq ω]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (H y)) (Finset.mem_univ _)
private lemma integral_eq_sum_range_restrict (T : ℕ) {G : (ℕ → Bool) → ℝ}
    (hdep : ∀ ω₁ ω₂ : ℕ → Bool, (∀ s < T, ω₁ s = ω₂ s) → G ω₁ = G ω₂) :
    ∫ ω, G ω ∂fairCoinSeq = (1 / 2 : ℝ) ^ T * ∑ y, G (extendRange T y) := by
  let H : (Finset.range T → Bool) → ℝ := fun y ↦ G (extendRange T y)
  have hcongr : ∫ ω, G ω ∂fairCoinSeq = ∫ ω, H ((Finset.range T).restrict ω) ∂fairCoinSeq :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      hdep ω _ fun s hs ↦ by simp [extendRange, Finset.mem_range.mpr hs])
  rw [hcongr]; dsimp only [fairCoinSeq]
  rw [MeasureTheory.integral_restrict_infinitePi (fun _ : ℕ ↦ fairCoinBool)
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  have hsing : ∀ y : Finset.range T → Bool,
      (Measure.pi fun _ : Finset.range T ↦ fairCoinBool).real {y} = (1 / 2 : ℝ) ^ T := fun y ↦ by
    have hb : ∀ b : Bool, fairCoinBool {b} = 1 / 2 := fun b ↦ by
      cases b <;> simp [fairCoinBool, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [hb, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range,
      ENNReal.toReal_pow]; norm_num
  simp only [smul_eq_mul, hsing, ← Finset.mul_sum, H]
private lemma aemeasurable_of_dependsOn_range {α : Type*} [MeasurableSpace α]
    (T : ℕ) {G : (ℕ → Bool) → α}
    (hdep : ∀ ω₁ ω₂ : ℕ → Bool, (∀ s < T, ω₁ s = ω₂ s) → G ω₁ = G ω₂) :
    AEMeasurable G fairCoinSeq := by
  let H : (Finset.range T → Bool) → α := fun y ↦ G (extendRange T y)
  have hEq : G = H ∘ (Finset.range T).restrict := funext fun ω ↦
    hdep ω _ fun s hs ↦ by simp [extendRange, Finset.mem_range.mpr hs]
  exact (hEq ▸ Measurable.of_discrete.comp (Finset.measurable_restrict _)).aemeasurable
private lemma policy_dependsOn_range_of_selector (π : TollingPolicy Bool SingleEdge)
    (eqSel : ℕ → ∀ (od_t : Bool → Bool × Bool) (v_t : Bool → ℝ)
      (τ_t : TauCeti.Assignment SingleEdge ℝ),
      {p : PathFlow Bool SingleEdge Bool od_t × (Bool → ℝ) //
        IsEquilibrium lbNetwork.latency od_t v_t lbLam τ_t p.1 p.2})
    {t : ℕ} {ω₁ ω₂ : ℕ → Bool} (hω : ∀ s ≤ t, ω₁ s = ω₂ s) :
    let eqC := fun ω s τ ↦ eqSel s (lbOD s ω) (lbVoT s ω) τ
    lbVoT t ω₁ = lbVoT t ω₂ ∧
      policyPathFlow lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t =
        policyPathFlow lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t ∧
      policyOutsideFlow lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t =
        policyOutsideFlow lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t ∧
      policyEdgeFlow lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t =
        policyEdgeFlow lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t := by
  intro eqC
  induction t using Nat.strong_induction_on with | ind t ih =>
  have hτ : policyToll lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t =
      policyToll lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t := by
    rw [policyToll_eq, policyToll_eq]; congr 1; funext i
    exact (ih i.1 i.2 (fun s hs ↦ hω s (hs.trans i.2.le))).2.2.2
  have hv : lbVoT t ω₁ = lbVoT t ω₂ := funext fun _ ↦ by simp only [lbVoT, hω t le_rfl]
  have heqC : (eqSel t (fun _ ↦ (false, true)) (lbVoT t ω₁)
      (policyToll lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t)).1 =
      (eqSel t (fun _ ↦ (false, true)) (lbVoT t ω₂)
      (policyToll lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t)).1 := by rw [hv, hτ]
  have hf : policyPathFlow lbNetwork lbLam π (lbOD · ω₁) (lbVoT · ω₁) (eqC ω₁) t =
      policyPathFlow lbNetwork lbLam π (lbOD · ω₂) (lbVoT · ω₂) (eqC ω₂) t :=
    congrArg Prod.fst heqC
  exact ⟨hv, hf, congrArg Prod.snd heqC, by
    rw [policyEdgeFlow_def, policyEdgeFlow_def]; exact congrArg edgeFlow hf⟩
private lemma lb_aemeasurable_of_state_selector (π : TollingPolicy Bool SingleEdge)
    (eqSel : ℕ → ∀ (od_t : Bool → Bool × Bool) (v_t : Bool → ℝ)
      (τ_t : TauCeti.Assignment SingleEdge ℝ),
      {p : PathFlow Bool SingleEdge Bool od_t × (Bool → ℝ) //
        IsEquilibrium lbNetwork.latency od_t v_t lbLam τ_t p.1 p.2}) (T : ℕ) :
    let eqC := fun ω s τ ↦ eqSel s (lbOD s ω) (lbVoT s ω) τ
    (∀ t < T, AEMeasurable (fun ω ↦ systemCost lbNetwork.latency (lbVoT t ω) lbLam
      (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqC ω) t)
      (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqC ω) t)) fairCoinSeq) ∧
    (∀ t < T, AEMeasurable (fun ω ↦
      policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqC ω) t) fairCoinSeq) := by
  intro eqC
  refine ⟨fun t _ ↦ aemeasurable_of_dependsOn_range (t + 1) fun ω₁ ω₂ hω ↦ ?_,
    fun t _ ↦ aemeasurable_of_dependsOn_range (t + 1) fun ω₁ ω₂ hω ↦ ?_⟩
  · obtain ⟨hv, hf, hf₀, _⟩ := policy_dependsOn_range_of_selector π eqSel
      (fun s hs ↦ hω s (Nat.lt_succ_of_le hs))
    rw [hv, hf, hf₀]
  · exact (policy_dependsOn_range_of_selector π eqSel
      (fun s hs ↦ hω s (Nat.lt_succ_of_le hs))).2.2.2
private lemma edgeFlow_lbOD {t : ℕ} {ω : ℕ → Bool} (f : PathFlow Bool SingleEdge Bool (lbOD t ω)) :
    edgeFlow f .edge = f false singleEdgePath + f true singleEdgePath := by
  rw [edgeFlow_apply_eq_sum_filter, Fintype.sum_bool]
  have hmem : (⟨false, true, .edge⟩ : Σ a b : Bool, SingleEdge a b) ∈ singleEdgePath.1.arrows := by
    simp [singleEdgePath]
  simp only [simplePathFinset_singleEdge, Finset.filter_singleton, hmem, ↓reduceIte,
    Finset.sum_singleton]; ring
private lemma isUnitSumFlow_lbOD {t : ℕ} {ω : ℕ → Bool}
    {f : PathFlow Bool SingleEdge Bool (lbOD t ω)} {f₀ : Bool → ℝ}
    (hunit : IsUnitSumFlow (lbOD t ω) f f₀) (u : Bool) : f u singleEdgePath + f₀ u = 1 := by
  simpa [simplePathFinset_singleEdge] using hunit u
private lemma pathCost_singleEdgePath (τ : TauCeti.Assignment SingleEdge ℝ) (vᵤ : ℝ) :
    pathCost lbNetwork.latency τ vᵤ singleEdgePath = vᵤ + τ .edge := by
  rw [pathCost_def, walkCost_singleEdgePath, walkCost_singleEdgePath]; simp [lbNetwork]
private lemma systemCost_lbNetwork_eq {t : ℕ} {ω : ℕ → Bool}
    {f : PathFlow Bool SingleEdge Bool (lbOD t ω)} {f₀ : Bool → ℝ}
    (hunit : IsUnitSumFlow (lbOD t ω) f f₀) : systemCost lbNetwork.latency (lbVoT t ω) lbLam f f₀ =
      4 + ((if ω t then (1 : ℝ) else 3) - 2) * edgeFlow f .edge := by
  have hu : ∀ u : Bool, f₀ u = 1 - f u singleEdgePath := fun u ↦ by
    linarith [isUnitSumFlow_lbOD hunit u]
  rw [edgeFlow_lbOD f, systemCost_def, Fintype.sum_bool]
  simp only [simplePathFinset_singleEdge, Finset.sum_singleton, walkCost_singleEdgePath,
    lbNetwork, RoadNetwork.latency_mk, lbLam, lbVoT, hu]; ring
private lemma pathwiseViolation_lbNetwork_eq (x : ℕ → TauCeti.Assignment SingleEdge ℝ) (T : ℕ) :
    pathwiseViolation lbNetwork x T = max (∑ t ∈ Finset.range T, (x t .edge - 1)) 0 := by
  rw [pathwiseViolation_def, assignmentL2Norm_def, sum_singleEdge,
    Real.sqrt_sq (cumViolationVec_nonneg lbNetwork x T .edge), cumViolationVec_apply]; rfl
private lemma max_zero_eq (x : ℝ) : max x 0 = (|x| + x) / 2 := by rcases le_total 0 x with h | h <;>
  [rw [max_eq_left h, abs_of_nonneg h]; rw [max_eq_right h, abs_of_nonpos h]] <;> ring

/-- Per-period offline optimal system cost on `(lbNetwork, lbLam, lbOD t ω, lbVoT t ω)`: equals
`3` when `ω t = true` and `4` when `ω t = false`. -/
theorem offlineOptCost_lbNetwork (t : ℕ) (ω : ℕ → Bool) :
    offlineOptCost lbNetwork lbLam (lbOD t ω) (lbVoT t ω) = if ω t then 3 else 4 := by
  refine le_antisymm ?_ ?_
  · split_ifs with hω
    · let f : PathFlow Bool SingleEdge Bool (lbOD t ω) := fun u _ ↦ if u = false then 1 else 0
      let f₀ : Bool → ℝ := fun u ↦ if u = false then 0 else 1
      have hfeas : IsIPFeasible lbNetwork (lbOD t ω) f f₀ :=
        ⟨⟨fun u ↦ by cases u <;> simp [f, f₀], fun u _ ↦ by cases u <;> simp [f],
          fun u ↦ by cases u <;> simp [f₀],
          fun _ _ e ↦ by cases e; rw [edgeFlow_lbOD f]; simp [f, lbNetwork]⟩,
         ⟨fun u _ ↦ by cases u <;> simp [f], fun u ↦ by cases u <;> simp [f₀]⟩⟩
      refine (offlineOptCost_le hfeas).trans_eq ?_
      rw [systemCost_lbNetwork_eq hfeas.to_isLPFeasible.unitSum, edgeFlow_lbOD f]; norm_num [f, hω]
    · let f : PathFlow Bool SingleEdge Bool (lbOD t ω) := fun _ _ ↦ 0
      have hfeas : IsIPFeasible lbNetwork (lbOD t ω) f (fun _ ↦ 1) :=
        ⟨⟨fun _ ↦ by simp [f], fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one,
          fun _ _ e ↦ by cases e; rw [edgeFlow_lbOD f]; simp [f, lbNetwork]⟩,
         ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ Or.inr rfl⟩⟩; refine (offlineOptCost_le hfeas).trans_eq ?_
      rw [systemCost_lbNetwork_eq hfeas.to_isLPFeasible.unitSum, edgeFlow_lbOD f]; simp [f, hω]
  · have hspec := (offlineOptCost_spec lbNetwork lbLam (lbOD t ω) (lbVoT t ω)).to_isIPFeasible
    rw [offlineOptCost_def, systemCost_lbNetwork_eq hspec.to_isLPFeasible.unitSum]
    have hcap : edgeFlow _ SingleEdge.edge ≤ 1 := hspec.to_isLPFeasible.capacity_le .edge
    have hnn := edgeFlow_nonneg hspec.to_isLPFeasible.nonneg SingleEdge.edge; split_ifs <;> linarith

/-! ### 3. Zero-violation capacity-pooling counterexample (`algCapacityPool`) -/

/-- Horizon-aware privacy-preserving capacity-pooling policy on `(Bool, SingleEdge)`: sets toll `0`
while cumulative edge flow is `≤ T - 2`, and sets blocking toll `3` thereafter. -/
@[expose] noncomputable def algCapacityPool (T : ℕ) : TollingPolicy Bool SingleEdge :=
  ⟨fun t hist _ _ _ ↦ if (∑ i : Fin t, hist i .edge) ≤ (T : ℝ) - 2 then 0 else 3⟩
@[simp] theorem algCapacityPool_nextToll (T t : ℕ)
    (hist : Fin t → TauCeti.Assignment SingleEdge ℝ) {a b : Bool} (e : SingleEdge a b) :
    (algCapacityPool T).nextToll t hist e =
      if (∑ i : Fin t, hist i .edge) ≤ (T : ℝ) - 2 then 0 else 3 := rfl
/-- `algCapacityPool T` produces nonnegative tolls (`0` or `3`) for every history. -/
theorem isNonnegTollPolicy_algCapacityPool (T : ℕ) : IsNonnegTollPolicy (algCapacityPool T) := by
  intro t hist a b e; simp only [algCapacityPool_nextToll]; split_ifs <;> norm_num

private lemma equilibrium_lbNetwork_of_lt {t : ℕ} {ω : ℕ → Bool}
    {τ : TauCeti.Assignment SingleEdge ℝ} (hlt : (if ω t then (1 : ℝ) else 3) + τ .edge < 2)
    {f : PathFlow Bool SingleEdge Bool (lbOD t ω)} {f₀ : Bool → ℝ}
    (heq : IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ f f₀) :
    edgeFlow f .edge = 2 ∧
      systemCost lbNetwork.latency (lbVoT t ω) lbLam f f₀ = 2 * (if ω t then 1 else 3) := by
  have hf1 : ∀ u : Bool, f u singleEdgePath = 1 := fun u ↦ by
    have hf0 : f₀ u = 0 := (heq.to_isBinaryFlow.2 u).resolve_right fun h1 ↦ by
      have hle := (heq.outside_le h1).trans (minUserCost_le_path _ τ _ _ _ singleEdgePath)
      rw [pathCost_singleEdgePath, lbVoT, lbLam] at hle; linarith
    linarith [isUnitSumFlow_lbOD heq.to_isUnitSumFlow u]
  have hx : edgeFlow f .edge = 2 := by rw [edgeFlow_lbOD, hf1 false, hf1 true]; norm_num
  exact ⟨hx, by rw [systemCost_lbNetwork_eq heq.to_isUnitSumFlow, hx]; ring⟩
private lemma equilibrium_lbNetwork_of_gt {t : ℕ} {ω : ℕ → Bool}
    {τ : TauCeti.Assignment SingleEdge ℝ} (hgt : 2 < (if ω t then (1 : ℝ) else 3) + τ .edge)
    {f : PathFlow Bool SingleEdge Bool (lbOD t ω)} {f₀ : Bool → ℝ}
    (heq : IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ f f₀) :
    edgeFlow f .edge = 0 ∧ systemCost lbNetwork.latency (lbVoT t ω) lbLam f f₀ = 4 := by
  have hf0 : ∀ u : Bool, f u singleEdgePath = 0 := fun u ↦
    (heq.to_isBinaryFlow.1 u singleEdgePath).resolve_right fun h1 ↦ by
      have hle := (heq.pathCost_le h1).trans (minUserCost_le_outside _ τ _ _ _)
      rw [pathCost_singleEdgePath, lbVoT, lbLam] at hle; linarith
  have hx : edgeFlow f .edge = 0 := by rw [edgeFlow_lbOD, hf0 false, hf0 true]; norm_num
  exact ⟨hx, by rw [systemCost_lbNetwork_eq heq.to_isUnitSumFlow, hx]; ring⟩
private def countTrue (t : ℕ) (ω : ℕ → Bool) : ℕ := ∑ s ∈ Finset.range t, if ω s then 1 else 0
private lemma algCapacityPool_trajectory_formulas (T : ℕ) (ω : ℕ → Bool)
    (eqChoice : ∀ t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2}) (t : ℕ) :
    let π := algCapacityPool T; (∑ s ∈ Finset.range t,
        policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice s .edge) =
      2 * ((min (countTrue t ω) (T / 2) : ℕ) : ℝ) ∧
    pathwiseRegret lbNetwork lbLam (lbOD · ω) (lbVoT · ω)
        (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice)
        (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice) t =
      (countTrue t ω : ℝ) - 2 * ((min (countTrue t ω) (T / 2) : ℕ) : ℝ) := by
  intro π; induction t with | zero => simp [countTrue, pathwiseRegret_def] | succ t ih =>
  obtain ⟨ihS, ihR⟩ := ih; let Kt := countTrue t ω
  have hK_succ : countTrue (t + 1) ω = Kt + if ω t then 1 else 0 :=
    Finset.sum_range_succ (fun s ↦ if ω s then 1 else 0) t
  have hiff : ∀ m : ℕ, 2 * (m : ℝ) ≤ (T : ℝ) - 2 ↔ m < T / 2 := fun m ↦ by
    rw [show (2 * (m : ℝ) ≤ (T : ℝ) - 2) ↔ (((2 * m + 2 : ℕ) : ℝ) ≤ (T : ℝ)) by
      push_cast; constructor <;> intro h <;> linarith, Nat.cast_le]; omega
  have htoll : policyToll lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice t .edge =
      if min Kt (T / 2) < T / 2 then 0 else 3 := by
    rw [policyToll_eq, algCapacityPool_nextToll, Fin.sum_univ_eq_sum_range
      (fun s ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice s .edge) t, ihS]
    simp only [hiff]; rfl
  have heq := policy_isEquilibrium lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice t
  rw [Finset.sum_range_succ, pathwiseRegret_def, Finset.sum_range_succ, ← pathwiseRegret_def,
    ihS, ihR, offlineOptCost_lbNetwork, hK_succ, policyEdgeFlow_def]
  by_cases hlt : min Kt (T / 2) < T / 2
  · cases hω : ω t
    · obtain ⟨hx, hsys⟩ := equilibrium_lbNetwork_of_gt
        (by simp only [htoll, hlt, hω, Bool.false_eq_true, ↓reduceIte]; norm_num) heq
      rw [hx, hsys]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; constructor <;> ring
    · obtain ⟨hx, hsys⟩ := equilibrium_lbNetwork_of_lt (by simp [htoll, hlt, hω]) heq
      rw [hx, hsys]; simp only [hω, ↓reduceIte]
      rw [min_eq_left (by omega : Kt ≤ T / 2), min_eq_left (by omega : Kt + 1 ≤ T / 2)]
      push_cast; constructor <;> ring
  · obtain ⟨hx, hsys⟩ := equilibrium_lbNetwork_of_gt
      (by simp only [htoll, hlt, ↓reduceIte]; split_ifs <;> norm_num) heq
    rw [hx, hsys, min_eq_right (by omega : T / 2 ≤ Kt)]; cases hω : ω t
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [min_eq_right (by omega : T / 2 ≤ Kt)]; constructor <;> ring
    · simp only [↓reduceIte]; rw [min_eq_right (by omega : T / 2 ≤ Kt + 1)]
      push_cast; constructor <;> ring

/-- For every `T : ℕ` and every `ω`, `algCapacityPool T` incurs `pathwiseViolation = 0`. -/
theorem algCapacityPool_pathwiseViolation_eq_zero (T : ℕ) (ω : ℕ → Bool)
    (eqChoice : ∀ t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2}) :
    pathwiseViolation lbNetwork
      (policyEdgeFlow lbNetwork lbLam (algCapacityPool T) (lbOD · ω) (lbVoT · ω) eqChoice)
      T = 0 := by
  rw [pathwiseViolation_lbNetwork_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, (algCapacityPool_trajectory_formulas T ω eqChoice T).1]
  exact max_eq_right <| sub_nonpos.mpr <| by
    exact_mod_cast (Nat.mul_le_mul_left 2 (min_le_right _ _)).trans (Nat.mul_div_le T 2)

/-- Under `fairCoinSeq`, `algCapacityPool T` achieves `expectedViolation = 0` for every `T : ℕ`
and every equilibrium selector `eqChoice`. -/
theorem algCapacityPool_expectedViolation_eq_zero (T : ℕ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2}) :
    let π := algCapacityPool T
    expectedViolation lbNetwork fairCoinSeq
      (fun t ω ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t) T = 0 := by
  intro π; have h0 : ∀ ω, pathwiseViolation lbNetwork
      (fun t ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t) T = 0 :=
    fun ω ↦ algCapacityPool_pathwiseViolation_eq_zero T ω (eqChoice ω)
  rw [expectedViolation_def]; simp [h0]

/-- For every `T ≥ 2` and every equilibrium selector `eqChoice`, `algCapacityPool T` achieves
`expectedRegret ≤ 0` relative to per-period `offlineOptCost` on
`(lbNetwork, lbLam, fairCoinSeq, lbOD, lbVoT)`. -/
theorem algCapacityPool_expectedRegret_le_zero {T : ℕ} (hT : 2 ≤ T)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2}) :
    let π := algCapacityPool T
    expectedRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT
      (fun t ω ↦ policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)
      (fun t ω ↦ policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)
      T ≤ 0 := by
  intro π; let R : (ℕ → Bool) → ℝ := fun ω ↦
    pathwiseRegret lbNetwork lbLam (lbOD · ω) (lbVoT · ω)
      (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω))
      (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω)) T
  have hR : ∀ ω, R ω = (countTrue T ω : ℝ) - 2 * ((min (countTrue T ω) (T / 2) : ℕ) : ℝ) :=
    fun ω ↦ (algCapacityPool_trajectory_formulas T ω (eqChoice ω) T).2
  have hdep : ∀ ω₁ ω₂ : ℕ → Bool, (∀ s < T, ω₁ s = ω₂ s) → R ω₁ = R ω₂ := fun ω₁ ω₂ hω ↦ by
    rw [hR, hR, show countTrue T ω₁ = countTrue T ω₂ from
      Finset.sum_congr rfl fun s hs ↦ by rw [hω s (Finset.mem_range.mp hs)]]
  rw [expectedRegret_def]; change ∫ ω, R ω ∂fairCoinSeq ≤ 0
  rw [integral_eq_sum_range_restrict T hdep]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  let k : (Finset.range T → Bool) → ℕ := fun y ↦ ∑ i, if y i then 1 else 0
  have hRy : ∀ y, R (extendRange T y) = (k y : ℝ) - 2 * ((min (k y) (T / 2) : ℕ) : ℝ) := fun y ↦ by
    rw [hR, show countTrue T (extendRange T y) = k y by
      simp only [countTrue, ← Finset.sum_attach (Finset.range T), Finset.attach_eq_univ, k]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [extendRange, i.2]]
  have hk_le : ∀ y, k y ≤ T := fun y ↦
    (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)
  have hnonpos : ∀ y, k y ≤ 2 * (T / 2) → R (extendRange T y) ≤ 0 := fun y hky ↦ by
    rw [hRy]; rcases le_or_gt (k y) (T / 2) with hle | hgt
    · rw [min_eq_left hle]; linarith [Nat.cast_nonneg (α := ℝ) (k y)]
    · rw [min_eq_right hgt.le]
      linarith [show (k y : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) by exact_mod_cast hky]
  rcases Nat.even_or_odd' T with ⟨m, rfl | rfl⟩
  · exact Finset.sum_nonpos fun y _ ↦ hnonpos y (by have := hk_le y; omega)
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    let yAll : Finset.range (2 * m + 1) → Bool := fun _ ↦ true
    let yOne : Finset.range (2 * m + 1) → Bool := fun i ↦ decide (i.1 = 0)
    have hne : yAll ≠ yOne := fun hEq ↦ by
      have h1 := congrFun hEq ⟨1, Finset.mem_range.mpr (by omega)⟩; simp [yAll, yOne] at h1
    have hall : R (extendRange (2 * m + 1) yAll) = 1 := by
      rw [hRy, show k yAll = 2 * m + 1 by simp [k, yAll], hdiv, min_eq_right (by omega)]
      push_cast; ring
    have hone : R (extendRange (2 * m + 1) yOne) = -1 := by
      let i0 : Finset.range (2 * m + 1) := ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hk1 : k yOne = 1 := by
        dsimp only [k]; simp only [show ∀ i, (if yOne i then 1 else 0) = if i = i0 then 1 else 0
          from fun ⟨s, _⟩ ↦ by simp [yOne, i0, Subtype.ext_iff], Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hRy, hk1, hdiv, min_eq_left hm]; norm_num
    let pair : Finset (Finset.range (2 * m + 1) → Bool) := {yAll, yOne}
    rw [← Finset.sum_sdiff (Finset.subset_univ pair), Finset.sum_pair hne, hall, hone]
    have hrest : ∑ y ∈ Finset.univ \ pair, R (extendRange (2 * m + 1) y) ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ hnonpos y <| by
        have hy_ne : y ≠ yAll := fun h ↦ (Finset.mem_sdiff.mp hy).2 (by simp [pair, h])
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ true := by by_contra! hall'; exact hy_ne (funext hall')
        have hlt : k y < 2 * m + 1 := (Finset.sum_lt_sum
          (g := fun _ : Finset.range (2 * m + 1) ↦ 1) (fun _ _ ↦ by split_ifs <;> omega)
          ⟨i, Finset.mem_univ i, by simp [hi]⟩).trans_eq (by simp); omega
    linarith

/-! ### 4. Ex-ante fluid benchmark and sharp `Ω(√T)` regret-violation lower bound -/

section FluidBenchmark
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
  {U : Type*} [Fintype U] (lam : U → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
/-- Ex-ante dual objective `E[tollDualObj N (od 0 ω) (v 0 ω) lam τ]` at static toll vector `τ`. -/
noncomputable def exAnteDualObj (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) : ℝ := ∫ ω, tollDualObj N (od 0 ω) (v 0 ω) lam τ ∂P
/-- Ex-ante per-period fluid optimal cost `sup_{τ ≥ 0} exAnteDualObj N lam P od v τ`. -/
noncomputable def exAnteFluidOptCost (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ τ : TauCeti.Assignment Q ℝ,
    (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧ val = exAnteDualObj N lam P od v τ}
/-- Expected cumulative regret over horizon `T` relative to `T * exAnteFluidOptCost`. -/
noncomputable def fluidRegret (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ) (T : ℕ) : ℝ :=
  (∫ ω, (∑ t ∈ Finset.range T, systemCost N.latency (v t ω) lam (f t ω) (f₀ t ω)) ∂P) -
    (T : ℝ) * exAnteFluidOptCost N lam P od v
@[simp] theorem fluidRegret_zero (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ) :
    fluidRegret N lam P od v f f₀ 0 = 0 := by simp [fluidRegret]
end FluidBenchmark

private lemma minUserCost_lbNetwork (τ : TauCeti.Assignment SingleEdge ℝ) (vᵤ : ℝ) :
    minUserCost lbNetwork.latency τ vᵤ 2 (false, true) = min (vᵤ + τ .edge) 2 := by
  refine le_antisymm (le_min ((minUserCost_le_path lbNetwork.latency τ vᵤ 2 (false, true)
    singleEdgePath).trans_eq (pathCost_singleEdgePath τ vᵤ))
    (minUserCost_le_outside lbNetwork.latency τ vᵤ 2 (false, true))) ?_
  rw [le_minUserCost_iff]; exact ⟨fun P ↦ by
    rw [singleEdge_simplePath_eq P, pathCost_singleEdgePath]; exact min_le_left _ _,
    min_le_right _ _⟩

/-- On `(lbNetwork, lbLam, fairCoinSeq, lbOD, lbVoT)`, `exAnteFluidOptCost` equals `3`. -/
theorem exAnteFluidOptCost_lbNetwork :
    exAnteFluidOptCost lbNetwork lbLam fairCoinSeq lbOD lbVoT = 3 := by
  have hval : ∀ τ : TauCeti.Assignment SingleEdge ℝ, 0 ≤ τ .edge →
      exAnteDualObj lbNetwork lbLam fairCoinSeq lbOD lbVoT τ =
        min (1 + τ .edge) 2 + 2 - τ .edge := fun τ hτ ↦ by
    let g : Bool → ℝ := fun b ↦ if b then 2 * min (1 + τ .edge) 2 - τ .edge else 4 - τ .edge
    have hpt : (fun ω : ℕ → Bool ↦ tollDualObj lbNetwork (lbOD 0 ω) (lbVoT 0 ω) lbLam τ) =
        fun ω ↦ g (ω 0) := funext fun ω ↦ by
      rw [tollDualObj_def, Fintype.sum_bool, TauCeti.assignmentCost_def, sum_singleEdge]
      dsimp only [lbOD, lbLam, lbVoT, g]; rw [minUserCost_lbNetwork,
        show lbNetwork.capacity SingleEdge.edge = 1 from rfl, one_smul]
      cases ω 0 <;> [simp only [Bool.false_eq_true, ↓reduceIte,
        min_eq_right (by linarith : 2 ≤ 3 + τ .edge)]; simp only [↓reduceIte]] <;> ring
    rw [exAnteDualObj, hpt, integral_eval_fairCoinSeq 0 g]
    simp only [g, ↓reduceIte, Bool.false_eq_true]; ring
  let S : Set ℝ := {val : ℝ | ∃ τ : TauCeti.Assignment SingleEdge ℝ,
    (∀ ⦃a b : Bool⦄ (e : SingleEdge a b), 0 ≤ τ e) ∧
    val = exAnteDualObj lbNetwork lbLam fairCoinSeq lbOD lbVoT τ}
  have h3 : (3 : ℝ) ∈ S := ⟨0, fun _ _ _ ↦ le_rfl, by rw [hval 0 le_rfl]; norm_num⟩
  have hup : ∀ val ∈ S, val ≤ 3 := by
    rintro val ⟨τ, hτ, hEq⟩; rw [hEq, hval τ (hτ .edge)]; linarith [min_le_left (1 + τ .edge) 2]
  exact le_antisymm (csSup_le ⟨3, h3⟩ hup) (le_csSup ⟨3, hup⟩ h3)

/-- Coordinatewise Rademacher step variable `ξ_t(ω) ∈ {-1, +1}` at period `t`. -/
def rademacherStep (t : ℕ) (ω : ℕ → Bool) : ℝ := if ω t then 1 else -1
/-- Partial Rademacher sum `∑_{t < T} ξ_t(ω)` over the first `T` periods. -/
def rademacherSum (T : ℕ) (ω : ℕ → Bool) : ℝ := ∑ t ∈ Finset.range T, rademacherStep t ω
/-- Cumulative Type-I user arrivals `S_1(ω) = ∑_{t < T} (if ω t then 2 else 0)` over `T` periods. -/
def typeOneArrivals (T : ℕ) (ω : ℕ → Bool) : ℝ := ∑ t ∈ Finset.range T, if ω t then 2 else 0

private lemma integral_rademacherStep (t : ℕ) : ∫ ω, rademacherStep t ω ∂fairCoinSeq = 0 := by
  simpa [rademacherStep] using
    integral_eval_fairCoinSeq t (fun b : Bool ↦ if b then (1 : ℝ) else -1)
private lemma rademacherStep_sq (t : ℕ) (ω : ℕ → Bool) : (rademacherStep t ω) ^ 2 = 1 := by
  simp only [rademacherStep]; split_ifs <;> norm_num
private lemma integrable_rad (T : ℕ) (F : ℝ → ℝ → ℝ) :
    Integrable (fun ω ↦ F (rademacherSum T ω) (rademacherStep T ω)) fairCoinSeq :=
  integrable_of_dependsOn_range (T + 1) fun ω₁ ω₂ hω ↦ by
    have h1 : rademacherSum T ω₁ = rademacherSum T ω₂ := Finset.sum_congr rfl fun t ht ↦ by
      dsimp only [rademacherStep]; rw [hω t ((Finset.mem_range.mp ht).trans (Nat.lt_succ_self T))]
    rw [h1, show rademacherStep T ω₁ = rademacherStep T ω₂ by
      dsimp only [rademacherStep]; rw [hω T (Nat.lt_succ_self T)]]
private lemma integral_rad_step (T : ℕ) (P Q : ℝ → ℝ) (hQ : Continuous Q) :
    ∫ ω, (P (rademacherSum T ω) + Q (rademacherSum T ω) * rademacherStep T ω) ∂fairCoinSeq =
      ∫ ω, P (rademacherSum T ω) ∂fairCoinSeq := by
  have hm : ∀ t, Measurable (rademacherStep t) := fun t ↦ (Measurable.of_discrete
    (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherStep fairCoinSeq :=
    iIndepFun_infinitePi (P := fun _ ↦ fairCoinBool)
      (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ Measurable.of_discrete)
  have hsum : ∑ j ∈ Finset.range T, rademacherStep j = rademacherSum T := by
    funext ω; simp [rademacherSum]
  have hindS : IndepFun (rademacherSum T) (rademacherStep T) fairCoinSeq := by
    simpa [hsum] using hind.indepFun_sum_range_succ hm T
  have hmeasS := Finset.measurable_sum (Finset.range T) fun t _ ↦ hm t
  have h0 : ∫ ω, Q (rademacherSum T ω) * rademacherStep T ω ∂fairCoinSeq = 0 := by
    simpa only [Function.comp_apply, id_eq, integral_rademacherStep T, mul_zero] using
      (hindS.comp hQ.measurable measurable_id).integral_fun_mul_eq_mul_integral
        (hQ.measurable.comp hmeasS).aestronglyMeasurable (hm T).aestronglyMeasurable
  rw [integral_add (integrable_rad T fun s _ ↦ P s) (integrable_rad T fun s ξ ↦ Q s * ξ), h0,
    add_zero]

/-- First moment of the Rademacher partial sum: `E[rademacherSum T] = 0`. -/
theorem integral_rademacherSum (T : ℕ) : ∫ ω, rademacherSum T ω ∂fairCoinSeq = 0 := by
  induction T with | zero => simp [rademacherSum] | succ T ih =>
  rw [show (fun ω ↦ rademacherSum (T + 1) ω) = fun ω ↦ rademacherSum T ω + 1 * rademacherStep T ω
    from funext fun ω ↦ by rw [one_mul]; exact Finset.sum_range_succ (rademacherStep · ω) T,
    integral_rad_step T (fun s ↦ s) (fun _ ↦ 1) continuous_const, ih]

/-- Second moment of the Rademacher partial sum: `E[(rademacherSum T)²] = T`. -/
theorem integral_rademacherSum_sq (T : ℕ) :
    ∫ ω, (rademacherSum T ω) ^ 2 ∂fairCoinSeq = (T : ℝ) := by
  induction T with | zero => simp [rademacherSum] | succ T ih =>
  have hsucc : (fun ω ↦ (rademacherSum (T + 1) ω) ^ 2) = fun ω ↦ ((rademacherSum T ω) ^ 2 + 1) +
      (2 * rademacherSum T ω) * rademacherStep T ω := funext fun ω ↦ by
    rw [show rademacherSum (T + 1) ω = rademacherSum T ω + rademacherStep T ω from
      Finset.sum_range_succ (rademacherStep · ω) T]; linear_combination rademacherStep_sq T ω
  rw [hsucc, integral_rad_step T (fun s ↦ s ^ 2 + 1) (fun s ↦ 2 * s) (by fun_prop),
    integral_add (integrable_rad T fun s _ ↦ s ^ 2) (integrable_const 1), ih]; simp [integral_const]

/-- Fourth moment of the Rademacher partial sum: `E[(rademacherSum T)⁴] = 3 * T² - 2 * T`. -/
theorem integral_rademacherSum_pow_four (T : ℕ) :
    ∫ ω, (rademacherSum T ω) ^ 4 ∂fairCoinSeq = 3 * (T : ℝ) ^ 2 - 2 * (T : ℝ) := by
  induction T with | zero => simp [rademacherSum] | succ T ih =>
  have hsucc : (fun ω ↦ (rademacherSum (T + 1) ω) ^ 4) =
      fun ω ↦ (((rademacherSum T ω) ^ 4 + 6 * (rademacherSum T ω) ^ 2) + 1) +
        (4 * (rademacherSum T ω) ^ 3 + 4 * rademacherSum T ω) * rademacherStep T ω :=
    funext fun ω ↦ by
      have h2 := rademacherStep_sq T ω
      rw [show rademacherSum (T + 1) ω = rademacherSum T ω + rademacherStep T ω from
        Finset.sum_range_succ (rademacherStep · ω) T]
      linear_combination (6 * (rademacherSum T ω) ^ 2 +
        4 * rademacherSum T ω * rademacherStep T ω + (rademacherStep T ω ^ 2 + 1)) * h2
  rw [hsucc, integral_rad_step T (fun s ↦ (s ^ 4 + 6 * s ^ 2) + 1)
      (fun s ↦ 4 * s ^ 3 + 4 * s) (by fun_prop),
    integral_add (integrable_rad T fun s _ ↦ s ^ 4 + 6 * s ^ 2) (integrable_const 1),
    integral_add (integrable_rad T fun s _ ↦ s ^ 4) (integrable_rad T fun s _ ↦ 6 * s ^ 2),
    integral_const_mul, ih, integral_rademacherSum_sq T,
    show ∫ _ω : ℕ → Bool, (1 : ℝ) ∂fairCoinSeq = 1 by simp]; push_cast; ring

/-- Elementary fourth-moment Rademacher lower bound: `√T / √3 ≤ E[|rademacherSum T|]`. -/
theorem sqrt_div_sqrt_three_le_integral_abs_rademacherSum (T : ℕ) :
    √(T : ℝ) / √3 ≤ ∫ ω, |rademacherSum T ω| ∂fairCoinSeq := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp [rademacherSum]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let s : ℝ := √(3 * (T : ℝ)); have hs_sq : s ^ 2 = 3 * (T : ℝ) := Real.sq_sqrt (by positivity)
  have hpw : ∀ ω, 3 * s ^ 2 * (rademacherSum T ω) ^ 2 - (rademacherSum T ω) ^ 4 ≤
      2 * s ^ 3 * |rademacherSum T ω| := fun ω ↦ by
    have hp : 0 ≤ |rademacherSum T ω| * (|rademacherSum T ω| + 2 * s) *
        (|rademacherSum T ω| - s) ^ 2 := by positivity
    have hsq : |rademacherSum T ω| ^ 2 = (rademacherSum T ω) ^ 2 := sq_abs _
    linear_combination hp - (3 * s ^ 2 - |rademacherSum T ω| ^ 2 - (rademacherSum T ω) ^ 2) * hsq
  have hint_ineq := integral_mono
    (f := fun ω ↦ 3 * s ^ 2 * (rademacherSum T ω) ^ 2 - (rademacherSum T ω) ^ 4)
    (g := fun ω ↦ 2 * s ^ 3 * |rademacherSum T ω|)
    (integrable_rad T fun x _ ↦ 3 * s ^ 2 * x ^ 2 - x ^ 4)
    (integrable_rad T fun x _ ↦ 2 * s ^ 3 * |x|) hpw
  rw [integral_sub (integrable_rad T fun x _ ↦ 3 * s ^ 2 * x ^ 2)
    (integrable_rad T fun x _ ↦ x ^ 4), integral_const_mul, integral_const_mul,
    integral_rademacherSum_sq T, integral_rademacherSum_pow_four T] at hint_ineq
  have hlhs : 6 * (T : ℝ) ^ 2 ≤ 3 * s ^ 2 * (T : ℝ) - (3 * (T : ℝ) ^ 2 - 2 * (T : ℝ)) := by
    rw [hs_sq]; linarith
  have halg : 2 * s ^ 3 * (√(T : ℝ) / √3) = 6 * (T : ℝ) ^ 2 := by
    have hs_mul : s = √3 * √(T : ℝ) := Real.sqrt_mul (by norm_num) (T : ℝ)
    have h3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc 2 * s ^ 3 * (√(T : ℝ) / √3) = 2 * s ^ 2 * (s * √(T : ℝ) / √3) := by ring
      _ = 2 * (3 * (T : ℝ)) * (√(T : ℝ) * √(T : ℝ)) := by rw [hs_sq, hs_mul]; field_simp
      _ = 6 * (T : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hT_pos.le]; ring
  exact le_of_mul_le_mul_left (halg.trans_le (hlhs.trans hint_ineq)) (by positivity)

private lemma typeOneArrivals_sub_eq_rademacherSum (T : ℕ) (ω : ℕ → Bool) :
    typeOneArrivals T ω - (T : ℝ) = rademacherSum T ω := by
  have hterm : ∀ t, (if ω t then (2 : ℝ) else 0) = 1 + rademacherStep t ω := fun t ↦ by
    simp only [rademacherStep]; split_ifs <;> norm_num
  simp only [typeOneArrivals, hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, rademacherSum]; ring

/-- Expected positive excess of Type-I arrivals: `√T / (2 * √3) ≤ E[max (S_1 - T) 0]`. -/
theorem sqrt_div_two_sqrt_three_le_integral_excess (T : ℕ) :
    √(T : ℝ) / (2 * √3) ≤ ∫ ω, max (typeOneArrivals T ω - (T : ℝ)) 0 ∂fairCoinSeq := by
  simp only [typeOneArrivals_sub_eq_rademacherSum, max_zero_eq, add_div]
  rw [integral_add (integrable_rad T fun x _ ↦ |x| / 2) (integrable_rad T fun x _ ↦ x / 2),
    integral_div, integral_div, integral_rademacherSum T, zero_div, add_zero]
  exact (by ring : √(T : ℝ) / (2 * √3) = (√(T : ℝ) / √3) / 2).trans_le
    (div_le_div_of_nonneg_right (sqrt_div_sqrt_three_le_integral_abs_rademacherSum T) (by norm_num))

private lemma lb_sample_path_tradeoff (π : TollingPolicy Bool SingleEdge) (T : ℕ) (ω : ℕ → Bool)
    (eqChoice : ∀ t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2}) :
    let f := policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice
    let f₀ := policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice
    let x := policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) eqChoice
    (|rademacherSum T ω| - rademacherSum T ω) / 2 ≤ ((∑ t ∈ Finset.range T,
          systemCost lbNetwork.latency (lbVoT t ω) lbLam (f t) (f₀ t)) -
        (T : ℝ) * 3) + pathwiseViolation lbNetwork x T := by
  intro f f₀ x
  let x_e : ℕ → ℝ := fun t ↦ x t .edge; let X : ℝ := ∑ t ∈ Finset.range T, x_e t
  let X_I : ℝ := ∑ t ∈ Finset.range T, if ω t then x_e t else 0
  have hx_nn : ∀ t, 0 ≤ x_e t := fun t ↦
    policyEdgeFlow_nonneg lbNetwork lbLam π _ _ eqChoice t .edge
  have hx_le2 : ∀ t, x_e t ≤ 2 := fun t ↦ by
    simpa using policyEdgeFlow_le_card lbNetwork lbLam π _ _ eqChoice t SingleEdge.edge
  have hC_ge : 4 * (T : ℝ) - X_I ≤ ∑ t ∈ Finset.range T,
      systemCost lbNetwork.latency (lbVoT t ω) lbLam (f t) (f₀ t) := by
    rw [show 4 * (T : ℝ) - X_I = ∑ t ∈ Finset.range T, (4 - if ω t then x_e t else 0) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun t _ ↦ ?_; rw [systemCost_lbNetwork_eq
      (policy_isEquilibrium lbNetwork lbLam π _ _ eqChoice t).to_isUnitSumFlow,
      show edgeFlow (f t) .edge = x_e t by dsimp only [x_e, x]; rw [policyEdgeFlow_def]]
    have := hx_nn t; split_ifs <;> linarith
  have hXI_le_X : X_I ≤ X := Finset.sum_le_sum fun t _ ↦ by have := hx_nn t; split_ifs <;> linarith
  have hXI_le_S1 : X_I ≤ typeOneArrivals T ω := Finset.sum_le_sum fun t _ ↦ by
    have := hx_le2 t; split_ifs <;> linarith
  rw [pathwiseViolation_lbNetwork_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  have hV_ge : X_I - (T : ℝ) ≤ max (X - (T : ℝ)) 0 :=
    (sub_le_sub_right hXI_le_X _).trans (le_max_left _ _)
  have hrad := typeOneArrivals_sub_eq_rademacherSum T ω
  have hmax_id : (|rademacherSum T ω| - rademacherSum T ω) / 2 = max (-rademacherSum T ω) 0 := by
    rw [max_zero_eq, abs_neg]; ring
  exact hmax_id.trans_le (max_le (by linarith [le_max_right (X - (T : ℝ)) 0]) (by linarith))

/-- Repaired minimax lower bound (sum form): for **every** privacy-preserving tolling policy `π`,
**every** horizon `T : ℕ`, and **every** measurable equilibrium selector `eqChoice`,
`fluidRegret + expectedViolation ≥ √T / (2 * √3)`. -/
theorem lb_fluidRegret_add_expectedViolation_ge (π : TollingPolicy Bool SingleEdge) (T : ℕ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2})
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost lbNetwork.latency (lbVoT t ω) lbLam
      (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)
      (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)) fairCoinSeq)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦
      policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t) fairCoinSeq) :
    let f := fun t ω ↦ policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let f₀ := fun t ω ↦ policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let x := fun t ω ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    √(T : ℝ) / (2 * √3) ≤ fluidRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT f f₀ T +
      expectedViolation lbNetwork fairCoinSeq x T := by
  intro f f₀ x; let V : (ℕ → Bool) → ℝ := fun ω ↦ pathwiseViolation lbNetwork (fun t ↦ x t ω) T
  let C : (ℕ → Bool) → ℝ := fun ω ↦
    ∑ t ∈ Finset.range T, systemCost lbNetwork.latency (lbVoT t ω) lbLam (f t ω) (f₀ t ω)
  have hC_aes : AEStronglyMeasurable C fairCoinSeq :=
    (Finset.aemeasurable_fun_sum _ fun t ht ↦
      hmeas_sys t (Finset.mem_range.mp ht)).aestronglyMeasurable
  have hC_int : Integrable C fairCoinSeq :=
    Integrable.of_bound hC_aes ((T : ℝ) * 6) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range T, |systemCost lbNetwork.latency (lbVoT t ω) lbLam (f t ω) (f₀ t ω)|
          ≤ ∑ _t ∈ Finset.range T, (6 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have heq := policy_isEquilibrium lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
            rw [systemCost_lbNetwork_eq heq.to_isUnitSumFlow]
            have hx_nn := policyEdgeFlow_nonneg lbNetwork lbLam π _ _ (eqChoice ω) t .edge
            have hx_le := policyEdgeFlow_le_card lbNetwork lbLam π _ _ (eqChoice ω) t .edge
            have hxe : edgeFlow (f t ω) .edge = x t ω .edge := by
              dsimp only [f, x]; rw [policyEdgeFlow_def]
            rw [hxe]; simp only [Fintype.card_bool, Nat.cast_ofNat] at hx_le
            rw [abs_le]; split_ifs <;> constructor <;> linarith
        _ = (T : ℝ) * 6 := by simp)
  have hV_aes : AEStronglyMeasurable V fairCoinSeq := by
    have hV_eq : V = fun ω ↦ max (∑ t ∈ Finset.range T, (x t ω .edge - 1)) 0 :=
      funext fun ω ↦ pathwiseViolation_lbNetwork_eq (fun t ↦ x t ω) T
    rw [hV_eq]
    have hme : Measurable (fun τ : TauCeti.Assignment SingleEdge ℝ ↦ τ .edge) :=
      (measurable_pi_apply SingleEdge.edge).comp
        ((measurable_pi_apply true).comp (measurable_pi_apply false))
    have hxe : ∀ t ∈ Finset.range T, AEMeasurable (fun ω ↦ x t ω .edge) fairCoinSeq := fun t ht ↦
      hme.comp_aemeasurable (hmeas_flow t (Finset.mem_range.mp ht))
    exact ((Finset.aemeasurable_fun_sum _ fun t ht ↦
      (hxe t ht).sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  have hV_int : Integrable V fairCoinSeq :=
    Integrable.of_bound hV_aes (T : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pathwiseViolation_nonneg lbNetwork _ T),
        pathwiseViolation_lbNetwork_eq]
      refine max_le ?_ (Nat.cast_nonneg T)
      calc ∑ t ∈ Finset.range T, (x t ω .edge - 1)
          ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have hx_le := policyEdgeFlow_le_card lbNetwork lbLam π _ _ (eqChoice ω) t .edge
            simp only [Fintype.card_bool, Nat.cast_ofNat] at hx_le; linarith
        _ = (T : ℝ) := by simp)
  have hmono := integral_mono (f := fun ω ↦ (|rademacherSum T ω| - rademacherSum T ω) / 2)
    (g := fun ω ↦ (C ω - (T : ℝ) * 3) + V ω) (integrable_rad T fun x _ ↦ (|x| - x) / 2)
    ((hC_int.sub (integrable_const _)).add hV_int) (fun ω ↦
      lb_sample_path_tradeoff π T ω (eqChoice ω))
  simp only [sub_div] at hmono
  rw [integral_sub (integrable_rad T fun x _ ↦ |x| / 2) (integrable_rad T fun x _ ↦ x / 2),
    integral_div, integral_div, integral_rademacherSum T, zero_div, sub_zero,
    integral_add (f := fun ω ↦ C ω - (T : ℝ) * 3) (g := V)
      (hC_int.sub (integrable_const _)) hV_int, integral_sub hC_int (integrable_const _),
    show ∫ _ω : ℕ → Bool, (T : ℝ) * 3 ∂fairCoinSeq = (T : ℝ) * 3 by simp] at hmono
  rw [fluidRegret, exAnteFluidOptCost_lbNetwork, expectedViolation_def]
  exact ((by ring : √(T : ℝ) / (2 * √3) = (√(T : ℝ) / √3) / 2).trans_le
    (div_le_div_of_nonneg_right (sqrt_div_sqrt_three_le_integral_abs_rademacherSum T)
      (by norm_num))).trans hmono

/-- Repaired minimax lower bound (max form): for **every** privacy-preserving policy `π`,
horizon `T : ℕ`, and measurable equilibrium selector `eqChoice`,
`max fluidRegret expectedViolation ≥ √T / (4 * √3)`. -/
theorem lb_max_fluidRegret_expectedViolation_ge (π : TollingPolicy Bool SingleEdge) (T : ℕ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2})
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost lbNetwork.latency (lbVoT t ω) lbLam
      (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)
      (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)) fairCoinSeq)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦
      policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t) fairCoinSeq) :
    let f := fun t ω ↦ policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let f₀ := fun t ω ↦ policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let x := fun t ω ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    √(T : ℝ) / (4 * √3) ≤ max (fluidRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT f f₀ T)
      (expectedViolation lbNetwork fairCoinSeq x T) := by
  intro f f₀ x
  linarith [lb_fluidRegret_add_expectedViolation_ge π T eqChoice hmeas_sys hmeas_flow,
    le_max_left (fluidRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT f f₀ T)
      (expectedViolation lbNetwork fairCoinSeq x T),
    le_max_right (fluidRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT f f₀ T)
      (expectedViolation lbNetwork fairCoinSeq x T),
    show √(T : ℝ) / (4 * √3) = (√(T : ℝ) / (2 * √3)) / 2 by ring]

/-- Repaired minimax lower bound under zero expected violation: any policy `π` and measurable
equilibrium selector `eqChoice` with `expectedViolation = 0` at horizon `T` incur
`fluidRegret ≥ √T / (2 * √3)`. -/
theorem lb_fluidRegret_ge_of_zero_violation (π : TollingPolicy Bool SingleEdge) (T : ℕ)
    (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (lbOD t ω) × (Bool → ℝ) //
      IsEquilibrium lbNetwork.latency (lbOD t ω) (lbVoT t ω) lbLam τ_t p.1 p.2})
    (hmeas_sys : ∀ t < T, AEMeasurable (fun ω ↦ systemCost lbNetwork.latency (lbVoT t ω) lbLam
      (policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)
      (policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t)) fairCoinSeq)
    (hmeas_flow : ∀ t < T, AEMeasurable (fun ω ↦
      policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t) fairCoinSeq) :
    let f := fun t ω ↦ policyPathFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let f₀ := fun t ω ↦ policyOutsideFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    let x := fun t ω ↦ policyEdgeFlow lbNetwork lbLam π (lbOD · ω) (lbVoT · ω) (eqChoice ω) t
    expectedViolation lbNetwork fairCoinSeq x T = 0 →
      √(T : ℝ) / (2 * √3) ≤ fluidRegret lbNetwork lbLam fairCoinSeq lbOD lbVoT f f₀ T := by
  intro _ _ _ hvio
  linarith [lb_fluidRegret_add_expectedViolation_ge π T eqChoice hmeas_sys hmeas_flow]

/-- Existential i.i.d. minimax lower bound: there exist a finite road network, nonnegative
outside-option costs, and an i.i.d. distribution over O-D pairs and nonnegative integrable values
of time under which for **every** privacy-preserving tolling policy `π` and horizon `T : ℕ`,
there exists a measurable equilibrium selector (witnessed by `canonicalEqChoice`) and **every**
measurable equilibrium selector satisfies `fluidRegret + expectedViolation ≥ √T / (2 * √3)`. -/
theorem exists_iid_fluidRegret_lower_bound :
    ∃ (N : RoadNetwork Bool SingleEdge) (lam : Bool → ℝ) (P : Measure (ℕ → Bool))
      (od : ℕ → (ℕ → Bool) → Bool → Bool × Bool) (v : ℕ → (ℕ → Bool) → Bool → ℝ),
      iIndepFun (fun t ω ↦ (od t ω, v t ω)) P ∧
      (∀ t, IdentDistrib (fun ω ↦ (od t ω, v t ω)) (fun ω ↦ (od 0 ω, v 0 ω)) P P) ∧
      (∀ t u ω, 0 ≤ v t ω u) ∧ (∀ u, Integrable (fun ω ↦ v 0 ω u) P) ∧ (∀ u, 0 ≤ lam u) ∧
      (∀ (π : TollingPolicy Bool SingleEdge) (T : ℕ),
        ∃ eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (od t ω) × (Bool → ℝ) //
          IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2},
          (∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
            (policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
            (policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)) P) ∧
          (∀ t < T, AEMeasurable (fun ω ↦
            policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) P)) ∧
      ∀ (π : TollingPolicy Bool SingleEdge) (T : ℕ)
        (eqChoice : ∀ ω t τ_t, {p : PathFlow Bool SingleEdge Bool (od t ω) × (Bool → ℝ) //
          IsEquilibrium N.latency (od t ω) (v t ω) lam τ_t p.1 p.2}),
        (∀ t < T, AEMeasurable (fun ω ↦ systemCost N.latency (v t ω) lam
          (policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)
          (policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t)) P) →
        (∀ t < T, AEMeasurable (fun ω ↦
          policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t) P) →
        let f := fun t ω ↦ policyPathFlow N lam π (od · ω) (v · ω) (eqChoice ω) t
        let f₀ := fun t ω ↦ policyOutsideFlow N lam π (od · ω) (v · ω) (eqChoice ω) t
        let x := fun t ω ↦ policyEdgeFlow N lam π (od · ω) (v · ω) (eqChoice ω) t
        √(T : ℝ) / (2 * √3) ≤ fluidRegret N lam P od v f f₀ T + expectedViolation N P x T ∧
        √(T : ℝ) / (4 * √3) ≤ max (fluidRegret N lam P od v f f₀ T) (expectedViolation N P x T) ∧
        (expectedViolation N P x T = 0 → √(T : ℝ) / (2 * √3) ≤ fluidRegret N lam P od v f f₀ T) :=
  ⟨lbNetwork, lbLam, fairCoinSeq, lbOD, lbVoT, iIndepFun_lbOD_lbVoT, identDistrib_lbOD_lbVoT,
    lbVoT_nonneg, integrable_lbVoT_zero, lbLam_nonneg,
    fun π T ↦ ⟨fun ω t τ ↦ canonicalEqChoice lbNetwork lbLam (lbOD t ω) (lbVoT t ω) τ,
      lb_aemeasurable_of_state_selector π
        (fun _ od_t v_t τ ↦ canonicalEqChoice lbNetwork lbLam od_t v_t τ) T⟩,
    fun π T eqChoice hsys hflow ↦
      ⟨lb_fluidRegret_add_expectedViolation_ge π T eqChoice hsys hflow,
       lb_max_fluidRegret_expectedViolation_ge π T eqChoice hsys hflow,
       lb_fluidRegret_ge_of_zero_violation π T eqChoice hsys hflow⟩⟩

end Papers.arxiv_2203_17150
