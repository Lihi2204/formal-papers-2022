module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v1), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.TwoModuleSeparation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Misspecified Longitudinal Gaussian Regression Model and Cut Inference Bias

Formalizes the sequential longitudinal directed acyclic graph, nonlinear continuous Gaussian Markov
model, exact bivariate Gaussian conditional module posterior density, and single-step and multi-step
cut inference bias analysis of Section 3.2.1
(`\label{SE3.3}`, Figure 10, `\label{E15}`–`\label{E16}`)
of Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback within Modularised
Bayesian Inference"* (`arXiv:2211.03274v1`), under standard Lean axioms.

## Main declarations

- `LongitudinalNode`, `longitudinalDAG`, `isAcyclic_longitudinalDAG`,
  `ruleOneModule_longitudinal_zero`, `ruleOneModule_longitudinal_pos`,
  `modulePrecedes_longitudinal_succ`, `modulesUnordered_longitudinal_of_lt`
- `longitudinalModelMean`, `longitudinalGaussianModel`, `longitudinalGaussianModel_factor_pos`
- `longitudinalPrecision`, `longitudinalPrecision_posDef`, `longitudinalPrecisionInv`,
  `longitudinalPrecisionInv_posDef`, `longitudinalCutPostMean`, `longitudinalCutLogPosterior_eq`,
  `longitudinalGaussianModel_moduleCondPosterior_eq`,
  `longitudinalGaussianModel_misspecified_cutPostMean`
- `cutBiasVec`, `cutBiasIntercept`, `cutBiasParam`, `integral_cutBiasIntercept_eq_zero`,
  `integral_cutBiasParam_eq_zero`, `accumulatedBiasUpsilon`, `one_sub_accumulatedBiasUpsilon_succ`,
  `linearizedStepThetaBias`, `linearizedStepVecBias`,
  `linearizedStepVecBias_eq_accumulatedBiasUpsilon`,
  `integral_one_sub_accumulatedBiasUpsilon_eq_one`

## Source correspondence

- `\label{SE3.3}`, Figure 10, Section 3.2.1 sequential module splits: `LongitudinalNode`,
  `longitudinalDAG`, `longitudinalObs`, `longitudinalSuffixObs`, `isAcyclic_longitudinalDAG`,
  `ruleOneModule_longitudinal_zero`, `ruleOneModule_longitudinal_pos`,
  `ruleOneModule_longitudinalSuffixObs`, `moduleInter_longitudinal_succ`,
  `modulePrecedes_longitudinal_succ`, `modulePrecedes_longitudinal_pred`,
  `moduleInter_longitudinal_eq_empty_of_lt`, `modulesUnordered_longitudinal_of_lt`.
- `\label{E15}` (nonlinear longitudinal Gaussian regression model): `LongitudinalSpace`,
  `longitudinalModelMean`, `measurable_longitudinalModelMean`, `longitudinalGaussianModel`,
  `longitudinalGaussianModel_factor_pos`.
- `\label{E16}` (conditional module posterior Gaussian density and single-step cut bias):
  `longitudinalDesignP`, `longitudinalPrecision`, `longitudinalPrecision_posDef`, `longitudinalDet`,
  `longitudinalDet_pos`, `longitudinalPrecisionInv`, `longitudinalPrecisionInv_inv_eq`,
  `longitudinalPrecisionInv_posDef`, `cutBiasVec`, `cutBiasIntercept`, `cutBiasParam`,
  `longitudinalCutQuadratic`, `longitudinalCutPostMean`, `longitudinalCutPostMean_eq_sub_bias`,
  `longitudinalCutLogPosterior_eq`, `longitudinalGaussianModel_moduleCondPosterior_eq`,
  `longitudinalGaussianModel_misspecified_cutPostMean`, `integral_cutBiasIntercept_eq_zero`,
  `integral_cutBiasParam_eq_zero`, `integral_prod_cutBiasParam_eq_zero`.
- Section 3.2.1 multi-step linearized cut bias recursion (`manuscript.tex` lines 1272–1293):
  `accumulatedBiasUpsilon`, `one_sub_accumulatedBiasUpsilon_two`,
  `one_sub_accumulatedBiasUpsilon_succ`, `linearizedStepThetaBias`, `linearizedStepVecBias`,
  `longitudinalCutPostMean_linearized_step`, `linearizedStepVecBias_one_eq`,
  `linearizedStepThetaBias_eq_accumulatedBiasUpsilon`,
  `linearizedStepVecBias_eq_accumulatedBiasUpsilon`,
  `longitudinalCutPostMean_linearized_eq_sub_accumulatedBiasUpsilon`,
  `integral_one_sub_accumulatedBiasUpsilon_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Finset Function Matrix MeasureTheory ProbabilityTheory Relation
open scoped ENNReal NNReal Matrix

section Helpers
private lemma isAcyclic_of_rank {V : Type*} {G : Digraph V} (r : V → ℕ)
    (hr : ∀ {u v : V}, G.Adj u v → r u < r v) : G.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen G.Adj u v → r u < r v := fun huv ↦ by
    induction huv with | single h => exact hr h | tail _ h ih => exact ih.trans (hr h)
  exact fun _ hvv ↦ (hlt hvv).ne rfl
private lemma mem_ruleOneModule_iff_of_no_two_step {V : Type*} {G : Digraph V}
    (hno : ∀ {a b c : V}, G.Adj a b → ¬ G.Adj b c) (X X_star : Set V) (u : V) :
    u ∈ ruleOneModule G X X_star ↔ u ∈ X_star ∨ ∃ v ∈ X_star, G.Adj u v := by
  rw [mem_ruleOneModule_iff]; refine ⟨?_, fun h ↦ h.elim (fun hu ↦ ⟨u, hu, .refl⟩)
    fun ⟨v, hv, huv⟩ ↦ ⟨v, hv, .single ⟨fun hx ↦ hx.2 hv, huv⟩⟩⟩
  rintro ⟨v, hv, huv⟩; induction huv using ReflTransGen.head_induction_on with
  | refl => exact .inl hv
  | head hxy _ ih =>
    exact ih.elim (fun hy ↦ .inr ⟨_, hy, hxy.2⟩) fun ⟨_, _, hyw⟩ ↦ (hno hxy.2 hyw).elim
private lemma ext_fin_two {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by ext i; fin_cases i <;> assumption
private lemma matrix_ext_fin_two {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := ext_fin_two (ext_fin_two h00 h01) (ext_fin_two h10 h11)
private lemma fin_two_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide
private lemma fin_two_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]
end Helpers

-- 1. Sequential longitudinal DAG and minimal self-contained modules
section LongitudinalDAG
/-- Nodes of the $T$-period longitudinal directed graph ($\theta_t$, $a_t$, and $X_t$). -/
inductive LongitudinalNode (T : ℕ) : Type
  /-- Slope parameter $\theta_t$ at period `t`. -/
  | theta (t : Fin T)
  /-- Intercept parameter $a_t$ at period `t`. -/
  | intercept (t : Fin T)
  /-- Observable response vector $X_t$ at period `t`. -/
  | obsX (t : Fin T)
  deriving DecidableEq
/-- Finite enumeration of `LongitudinalNode T` via `Fin T ⊕ Fin T ⊕ Fin T`. -/
instance instFintypeLongitudinalNode (T : ℕ) : Fintype (LongitudinalNode T) :=
  Fintype.ofEquiv (Fin T ⊕ Fin T ⊕ Fin T)
    { toFun := fun | .inl t => .theta t | .inr (.inl t) => .intercept t | .inr (.inr t) => .obsX t
      invFun := fun | .theta t => .inl t | .intercept t => .inr (.inl t) | .obsX t => .inr (.inr t)
      left_inv := fun x ↦ by rcases x with t | (t | t) <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
/-- Sequential longitudinal directed graph with arcs $\theta_t, a_t \to X_t$ and
$\theta_t \to X_{t+1}$. -/
def longitudinalDAG (T : ℕ) : Digraph (LongitudinalNode T) where
  Adj u v := (∃ t : Fin T, u = .theta t ∧ v = .obsX t) ∨
    (∃ t : Fin T, u = .intercept t ∧ v = .obsX t) ∨
    (∃ t s : Fin T, s.val = t.val + 1 ∧ u = .theta t ∧ v = .obsX s)
@[simp] private lemma longitudinalDAG_adj {T : ℕ} (u v : LongitudinalNode T) :
    (longitudinalDAG T).Adj u v ↔
      (∃ t : Fin T, u = .theta t ∧ v = .obsX t) ∨ (∃ t : Fin T, u = .intercept t ∧ v = .obsX t) ∨
      (∃ t s : Fin T, s.val = t.val + 1 ∧ u = .theta t ∧ v = .obsX s) := .rfl
/-- Full observable vertex set $X_{1:T} = \{X_t \mid t \in \mathrm{Fin}\ T\}$. -/
def longitudinalObs (T : ℕ) : Set (LongitudinalNode T) := {v | ∃ t : Fin T, v = .obsX t}
/-- Suffix observable target set $X_{t:T}^\ast = \{X_s \mid t \le s\}$. -/
def longitudinalSuffixObs (T t : ℕ) : Set (LongitudinalNode T) :=
  {v | ∃ s : Fin T, t ≤ s.val ∧ v = .obsX s}
private lemma longitudinalDAG_no_two_step {T : ℕ} {a b c : LongitudinalNode T}
    (hab : (longitudinalDAG T).Adj a b) : ¬ (longitudinalDAG T).Adj b c := by
  rcases hab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
private lemma longitudinalDAG_adj_obsX_iff {T : ℕ} (u : LongitudinalNode T) (r : Fin T) :
    (longitudinalDAG T).Adj u (.obsX r) ↔
      u = .theta r ∨ u = .intercept r ∨ ∃ t : Fin T, r.val = t.val + 1 ∧ u = .theta t := by
  simp only [longitudinalDAG_adj, LongitudinalNode.obsX.injEq]; refine ⟨?_, ?_⟩
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨t, _, hs, rfl, rfl⟩)
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨t, hs, rfl⟩)]
  · rintro (rfl | rfl | ⟨t, hs, rfl⟩)
    exacts [.inl ⟨r, rfl, rfl⟩, .inr (.inl ⟨r, rfl, rfl⟩), .inr (.inr ⟨t, r, hs, rfl, rfl⟩)]
private lemma mem_ruleOneModule_longitudinal_singleton_iff {T : ℕ} (r : Fin T)
    (u : LongitudinalNode T) :
    u ∈ ruleOneModule (longitudinalDAG T) (longitudinalObs T) {.obsX r} ↔
      u = .obsX r ∨ u = .theta r ∨ u = .intercept r ∨
        ∃ t : Fin T, r.val = t.val + 1 ∧ u = .theta t := by
  rw [mem_ruleOneModule_iff_of_no_two_step longitudinalDAG_no_two_step]
  simp only [Set.mem_singleton_iff, exists_eq_left, longitudinalDAG_adj_obsX_iff]
private lemma obsX_not_mem_singleton_module {T : ℕ} {r s : Fin T} (hrs : r ≠ s) :
    .obsX r ∉ ruleOneModule (longitudinalDAG T) (longitudinalObs T) {.obsX s} := by
  rw [mem_ruleOneModule_longitudinal_singleton_iff]
  rintro (h | h | h | ⟨_, _, h⟩) <;> simp [hrs] at h
/-- For every horizon $T$, `longitudinalDAG T` is acyclic. -/
theorem isAcyclic_longitudinalDAG (T : ℕ) : (longitudinalDAG T).IsAcyclic := by
  refine isAcyclic_of_rank (fun | .theta _ | .intercept _ => 0 | .obsX _ => 1) ?_
  rintro u v (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩) <;> exact Nat.zero_lt_one
/-- At $t = 0$, the single-timepoint module for $\{X_0\}$ is $\{\theta_0, a_0, X_0\}$. -/
theorem ruleOneModule_longitudinal_zero {T : ℕ} (h0 : 0 < T) :
    ruleOneModule (longitudinalDAG T) (longitudinalObs T) {.obsX ⟨0, h0⟩} =
      {.theta ⟨0, h0⟩, .intercept ⟨0, h0⟩, .obsX ⟨0, h0⟩} := by
  ext u; rw [mem_ruleOneModule_longitudinal_singleton_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | ⟨t, ht, _⟩)
    exacts [.inr (.inr rfl), .inl rfl, .inr (.inl rfl), (Nat.succ_ne_zero t.val ht.symm).elim]
  · rintro (rfl | rfl | rfl); exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inl rfl]
/-- For $0 < t < T$, the single-timepoint module for $\{X_t\}$ is
$\{\theta_{t-1}, \theta_t, a_t, X_t\}$. -/
theorem ruleOneModule_longitudinal_pos {T t : ℕ} (ht0 : 0 < t) (ht : t < T) :
    ruleOneModule (longitudinalDAG T) (longitudinalObs T) {.obsX ⟨t, ht⟩} =
      {.theta ⟨t - 1, Nat.sub_lt_of_lt ht⟩, .theta ⟨t, ht⟩, .intercept ⟨t, ht⟩, .obsX ⟨t, ht⟩} := by
  ext u; rw [mem_ruleOneModule_longitudinal_singleton_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | ⟨s, hs, rfl⟩)
    exacts [.inr (.inr (.inr rfl)), .inr (.inl rfl), .inr (.inr (.inl rfl)),
      .inl (congrArg LongitudinalNode.theta (Fin.ext (by dsimp at hs ⊢; omega)))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [.inr (.inr (.inr ⟨⟨t - 1, Nat.sub_lt_of_lt ht⟩, (Nat.sub_add_cancel ht0).symm, rfl⟩)),
      .inr (.inl rfl), .inr (.inr (.inl rfl)), .inl rfl]
/-- Suffix module associated with `longitudinalSuffixObs T t` for $0 < t < T$. -/
theorem ruleOneModule_longitudinalSuffixObs {T t : ℕ} (ht0 : 0 < t) (ht : t < T) :
    ruleOneModule (longitudinalDAG T) (longitudinalObs T) (longitudinalSuffixObs T t) =
      {v | ∃ s : Fin T, t - 1 ≤ s.val ∧ v = .theta s} ∪
        {v | ∃ s : Fin T, t ≤ s.val ∧ v = .intercept s} ∪ longitudinalSuffixObs T t := by
  ext u; rw [mem_ruleOneModule_iff_of_no_two_step longitudinalDAG_no_two_step]
  simp only [Set.mem_union, Set.mem_ofPred_eq, longitudinalSuffixObs]; refine ⟨?_, ?_⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, hur⟩)
    · exact .inr ⟨s, hs, rfl⟩
    · rw [longitudinalDAG_adj_obsX_iff] at hur; rcases hur with rfl | rfl | ⟨s, _, rfl⟩
      exacts [.inl (.inl ⟨r, Nat.le_trans (Nat.sub_le t 1) hr, rfl⟩), .inl (.inr ⟨r, hr, rfl⟩),
        .inl (.inl ⟨s, by omega, rfl⟩)]
  · rintro ((⟨s, _, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · by_cases hts : t ≤ s.val
      · exact .inr ⟨.obsX s, ⟨s, hts, rfl⟩, (longitudinalDAG_adj_obsX_iff _ _).mpr (.inl rfl)⟩
      · have hs_eq : s.val + 1 = t := by have := Nat.sub_add_cancel ht0; omega
        have hsucc : s.val + 1 < T := hs_eq.symm ▸ ht
        exact .inr ⟨.obsX ⟨s.val + 1, hsucc⟩, ⟨⟨s.val + 1, hsucc⟩, hs_eq.ge, rfl⟩,
          (longitudinalDAG_adj_obsX_iff _ _).mpr (.inr (.inr ⟨s, rfl, rfl⟩))⟩
    · exact .inr ⟨.obsX s, ⟨s, hs, rfl⟩, (longitudinalDAG_adj_obsX_iff _ _).mpr (.inr (.inl rfl))⟩
    · exact .inl ⟨s, hs, rfl⟩
/-- Adjacent single-timepoint longitudinal modules intersect in $\{\theta_t\}$. -/
theorem moduleInter_longitudinal_succ {T t : ℕ} (ht : t + 1 < T) :
    moduleInter (longitudinalDAG T) (longitudinalObs T)
      {.obsX ⟨t, Nat.lt_of_succ_lt ht⟩} {.obsX ⟨t + 1, ht⟩} =
      {.theta ⟨t, Nat.lt_of_succ_lt ht⟩} := by
  have ht' : t < T := Nat.lt_of_succ_lt ht
  ext u; rw [mem_moduleInter_iff, mem_ruleOneModule_longitudinal_singleton_iff,
    mem_ruleOneModule_longitudinal_singleton_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by subst h; exact ⟨.inr (.inl rfl), .inr (.inr (.inr ⟨⟨t, ht'⟩, rfl, rfl⟩))⟩⟩
  rintro ⟨rfl | rfl | rfl | ⟨s1, hs1, rfl⟩, h2⟩
  · rcases h2 with h | h | h | ⟨_, _, h⟩ <;> simp [Fin.ext_iff] at h
  · rfl
  · rcases h2 with h | h | h | ⟨_, _, h⟩ <;> simp [Fin.ext_iff] at h
  · dsimp at hs1; rcases h2 with h | h | h | ⟨s2, hs2, h⟩ <;> simp [Fin.ext_iff] at h
    · omega
    · dsimp at hs2; omega
/-- Consecutive single-timepoint longitudinal modules satisfy forward `ModulePrecedes`. -/
theorem modulePrecedes_longitudinal_succ {T t : ℕ} (ht : t + 1 < T) :
    ModulePrecedes (longitudinalDAG T) (longitudinalObs T)
      {.obsX ⟨t, Nat.lt_of_succ_lt ht⟩} {.obsX ⟨t + 1, ht⟩} := by
  have ht' : t < T := Nat.lt_of_succ_lt ht
  rw [modulePrecedes_iff, moduleInter_longitudinal_succ ht]
  refine ⟨.theta ⟨t, ht'⟩, rfl, .obsX ⟨t + 1, ht⟩, ?_,
    (longitudinalDAG_adj_obsX_iff _ _).mpr (.inr (.inr ⟨⟨t, ht'⟩, rfl, rfl⟩))⟩
  rw [mem_moduleDiff_iff, mem_ruleOneModule_longitudinal_singleton_iff]
  exact ⟨.inl rfl, obsX_not_mem_singleton_module (by simp [Fin.ext_iff])⟩
/-- Consecutive single-timepoint longitudinal modules also satisfy reverse `ModulePrecedes`. -/
theorem modulePrecedes_longitudinal_pred {T t : ℕ} (ht : t + 1 < T) :
    ModulePrecedes (longitudinalDAG T) (longitudinalObs T)
      {.obsX ⟨t + 1, ht⟩} {.obsX ⟨t, Nat.lt_of_succ_lt ht⟩} := by
  have ht' : t < T := Nat.lt_of_succ_lt ht
  rw [modulePrecedes_iff, moduleInter_comm, moduleInter_longitudinal_succ ht]
  refine ⟨.theta ⟨t, ht'⟩, rfl, .obsX ⟨t, ht'⟩, ?_,
    (longitudinalDAG_adj_obsX_iff _ _).mpr (.inl rfl)⟩
  rw [mem_moduleDiff_iff, mem_ruleOneModule_longitudinal_singleton_iff]
  exact ⟨.inl rfl, obsX_not_mem_singleton_module (by simp [Fin.ext_iff])⟩
/-- Non-adjacent single-timepoint longitudinal modules ($s + 1 < t$) have empty overlap. -/
theorem moduleInter_longitudinal_eq_empty_of_lt {T s t : ℕ} (hst : s + 1 < t) (ht : t < T) :
    moduleInter (longitudinalDAG T) (longitudinalObs T) {.obsX ⟨s, by omega⟩} {.obsX ⟨t, ht⟩} =
      ∅ := by
  ext u; rw [mem_moduleInter_iff, mem_ruleOneModule_longitudinal_singleton_iff,
    mem_ruleOneModule_longitudinal_singleton_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  rintro (rfl | rfl | rfl | ⟨r1, hr1, rfl⟩) (h | h | h | ⟨r2, hr2, h⟩) <;>
    simp [Fin.ext_iff] at * <;> omega
/-- Non-adjacent single-timepoint longitudinal modules ($s + 1 < t$) are mutually unordered. -/
theorem modulesUnordered_longitudinal_of_lt {T s t : ℕ} (hst : s + 1 < t) (ht : t < T) :
    ModulesUnordered (longitudinalDAG T) (longitudinalObs T)
      {.obsX ⟨s, by omega⟩} {.obsX ⟨t, ht⟩} := by
  have hinter := moduleInter_longitudinal_eq_empty_of_lt (T := T) hst ht
  have hinter' : moduleInter (longitudinalDAG T) (longitudinalObs T)
      {.obsX ⟨t, ht⟩} {.obsX ⟨s, by omega⟩} = ∅ := by rw [moduleInter_comm, hinter]
  rw [modulesUnordered_iff, modulePrecedes_iff, modulePrecedes_iff, hinter, hinter']; simp
end LongitudinalDAG

-- 2. Continuous nonlinear Gaussian `DAGMarkovModel` instantiation
section LongitudinalGaussianModel
/-- Coordinate state spaces (`ℝ` for $\theta_t, a_t$ and `EuclideanSpace ℝ (Fin n)` for $X_t$). -/
abbrev LongitudinalSpace (T n : ℕ) : LongitudinalNode T → Type
  | .theta _ | .intercept _ => ℝ | .obsX _ => EuclideanSpace ℝ (Fin n)
/-- Borel measurable space on each coordinate `LongitudinalSpace T n v`. -/
@[reducible] instance instMeasurableSpaceLongitudinalSpace (T n : ℕ) :
    ∀ v : LongitudinalNode T, MeasurableSpace (LongitudinalSpace T n v)
  | .theta _ | .intercept _ | .obsX _ => inferInstance
/-- Nonlinear longitudinal regression mean vector $P_t \nu_t + Q_t f(\theta_{t-1})$ at period `t`
(with $Q_t f(\theta_{t-1})$ omitted at $t = 0$). -/
noncomputable def longitudinalModelMean {T n : ℕ} (p q : Fin T → Fin n → ℝ) (f : ℝ → ℝ)
    (t : Fin T) (x : ∀ v, LongitudinalSpace T n v) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ x (.intercept t) + p t i * x (.theta t) +
    if ht : 0 < t.val then q t i * f (x (.theta ⟨t.val - 1, by omega⟩)) else 0
/-- Joint measurability of `longitudinalModelMean p q f t` for any measurable link `f : ℝ → ℝ`. -/
theorem measurable_longitudinalModelMean {T n : ℕ} (p q : Fin T → Fin n → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (t : Fin T) : Measurable (longitudinalModelMean p q f t) := by
  unfold longitudinalModelMean; rw [← MeasurableEquiv.coe_toLp 2 (Fin n → ℝ)]
  refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases ht : 0 < t.val <;> simp only [ht, ↓reduceDIte, add_zero]
  · exact ((measurable_pi_apply (LongitudinalNode.intercept t)).add
      ((measurable_pi_apply (LongitudinalNode.theta t)).const_mul _)).add
      ((hf.comp (measurable_pi_apply (LongitudinalNode.theta ⟨t.val - 1, _⟩))).const_mul _)
  · exact (measurable_pi_apply (LongitudinalNode.intercept t)).add
      ((measurable_pi_apply (LongitudinalNode.theta t)).const_mul _)
/-- Continuous Gaussian `DAGMarkovModel` on `longitudinalDAG T` with standard Gaussian priors
$\theta_t, a_t \sim \mathcal{N}(0, 1)$ and Gaussian observation likelihood
$X_t \mid \nu_t, \theta_{t-1} \sim \mathcal{N}(P_t \nu_t + Q_t f(\theta_{t-1}), I_n)$. -/
noncomputable def longitudinalGaussianModel (T n : ℕ) (p q : Fin T → Fin n → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    DAGMarkovModel (longitudinalDAG T) (LongitudinalSpace T n) where
  μ | .theta _ | .intercept _ => (volume : Measure ℝ)
    | .obsX _ => (volume : Measure (EuclideanSpace ℝ (Fin n)))
  sigmaFinite v := by cases v <;> infer_instance
  factor v x := match v with
    | .theta t => gaussianPDFReal 0 1 (x (.theta t))
    | .intercept t => gaussianPDFReal 0 1 (x (.intercept t))
    | .obsX t => TauCeti.Probability.multivariateGaussianPDFReal (longitudinalModelMean p q f t x)
        (1 : Matrix (Fin n) (Fin n) ℝ) (x (.obsX t))
  factor_measurable v := by
    cases v with
    | theta _ | intercept _ => exact (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply _)
    | obsX t =>
      have hshift : (fun x : ∀ w, LongitudinalSpace T n w ↦
          TauCeti.Probability.multivariateGaussianPDFReal (longitudinalModelMean p q f t x)
            (1 : Matrix (Fin n) (Fin n) ℝ) (x (.obsX t))) = fun x ↦
          TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℝ)
            (x (.obsX t) - longitudinalModelMean p q f t x) := by
        ext x; simp [TauCeti.Probability.multivariateGaussianPDFReal_def]
      rw [hshift]
      exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp
        ((measurable_pi_apply (LongitudinalNode.obsX t)).sub
          (measurable_longitudinalModelMean p q hf t))
  factor_nonneg v x := by
    cases v with
    | theta _ | intercept _ => exact gaussianPDFReal_nonneg 0 1 _
    | obsX _ => exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ 1 _
  factor_congr v {x y} hxy hpa := by
    cases v with | theta _ | intercept _ => dsimp; rw [hxy] | obsX t =>
      dsimp; rw [hxy]; congr 1; unfold longitudinalModelMean; congr 1; ext i
      rw [hpa (.intercept t) (by simp [Digraph.mem_inNeighborSet_iff]),
        hpa (.theta t) (by simp [Digraph.mem_inNeighborSet_iff])]
      by_cases ht : 0 < t.val <;> simp only [ht, ↓reduceDIte]
      rw [hpa (.theta ⟨t.val - 1, by omega⟩) (by
        rw [Digraph.mem_inNeighborSet_iff, longitudinalDAG_adj]
        exact .inr (.inr ⟨⟨t.val - 1, by omega⟩, t, by dsimp; omega, rfl, rfl⟩))]
  factor_lintegral_eq_one v x := by
    have hupd : ∀ z : LongitudinalSpace T n v,
        @Function.update (LongitudinalNode T) (LongitudinalSpace T n) (Classical.decEq _) x v z =
          Function.update x v z := fun z ↦ by
      ext w; by_cases hw : w = v <;> simp [Function.update, hw]
    simp_rw [hupd]; cases v with
    | theta _ | intercept _ =>
      dsimp; simp_rw [Function.update_self]; exact lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
    | obsX t =>
      dsimp; simp_rw [show ∀ z : EuclideanSpace ℝ (Fin n),
        longitudinalModelMean p q f t (Function.update x (.obsX t) z) =
          longitudinalModelMean p q f t x from fun _ ↦ rfl, Function.update_self]
      set m₀ := longitudinalModelMean p q f t x
      rw [(TauCeti.Probability.multivariateGaussianPDF_def m₀ 1).symm,
        ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m₀,
        measure_univ]
/-- Strict positivity of every local conditional density factor in `longitudinalGaussianModel`. -/
theorem longitudinalGaussianModel_factor_pos (T n : ℕ) (p q : Fin T → Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (v : LongitudinalNode T) (x : ∀ w, LongitudinalSpace T n w) :
    0 < (longitudinalGaussianModel T n p q f hf).factor v x := by
  cases v with | theta _ | intercept _ => exact gaussianPDFReal_pos 0 1 _ one_ne_zero | obsX _ =>
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos
      (S := (1 : Matrix (Fin n) (Fin n) ℝ)) (by rw [Matrix.det_one]; exact zero_lt_one) _ _
end LongitudinalGaussianModel

-- 3. Cut inference posterior Gaussian density, completion of squares, and multi-step bias
section LongitudinalCutInference
/-- The $n \times 2$ current covariate design matrix $P_t$ with columns $1$ and $p$. -/
@[simp] def longitudinalDesignP (n : ℕ) (p : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else p i
/-- The $2 \times 2$ cut precision matrix $\Lambda_t = P_t^\mathsf{T} P_t + I_2$. -/
def longitudinalPrecision (n : ℕ) (p : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (n : ℝ) + 1 else ∑ k : Fin n, p k)
    else (if j = 0 then ∑ k : Fin n, p k else (∑ k : Fin n, p k ^ 2) + 1)
/-- The matrix $\Lambda_t$ coincides with $P_t^\mathsf{T} P_t + I_2$. -/
theorem longitudinalPrecision_eq_transpose_mul_add_one (n : ℕ) (p : Fin n → ℝ) :
    longitudinalPrecision n p = (longitudinalDesignP n p)ᵀ * longitudinalDesignP n p + 1 := by
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;> simp [longitudinalPrecision, Matrix.mul_apply, sq]
/-- Positive definiteness of the cut precision matrix $\Lambda_t$. -/
theorem longitudinalPrecision_posDef (n : ℕ) (p : Fin n → ℝ) :
    (longitudinalPrecision n p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨matrix_ext_fin_two rfl rfl rfl rfl, fun x hx ↦ ?_⟩
  rw [longitudinalPrecision_eq_transpose_mul_add_one, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, show star x = x from rfl,
    Matrix.vecMul_transpose]
  have h1 : 0 ≤ (longitudinalDesignP n p *ᵥ x) ⬝ᵥ (longitudinalDesignP n p *ᵥ x) :=
    sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hx_nz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by by_contra! h; exact hx (ext_fin_two h.1 h.2)
  have h2 : 0 < x ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact hx_nz.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _))
      fun h1 ↦ add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)
  linarith
/-- Determinant $\det(\Lambda_t) = (n + 1)(\sum_{i=1}^n p_i^2 + 1) - (\sum_{i=1}^n p_i)^2$. -/
def longitudinalDet (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + 1) * ((∑ i : Fin n, p i ^ 2) + 1) - (∑ i : Fin n, p i) ^ 2
/-- Strict positivity of the cut precision determinant $\det(\Lambda_t) > 0$. -/
theorem longitudinalDet_pos (n : ℕ) (p : Fin n → ℝ) : 0 < longitudinalDet n p := by
  rw [← show (longitudinalPrecision n p).det = longitudinalDet n p by
    rw [Matrix.det_fin_two]; simp [longitudinalPrecision, longitudinalDet]; ring]
  exact (longitudinalPrecision_posDef n p).det_pos
/-- Closed-form inverse $\Lambda_t^{-1}$ of the $2 \times 2$ longitudinal precision matrix. -/
noncomputable def longitudinalPrecisionInv (n : ℕ) (p : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then ((∑ k, p k ^ 2) + 1) / longitudinalDet n p
    else -(∑ k, p k) / longitudinalDet n p) else (if j = 0 then -(∑ k, p k) / longitudinalDet n p
    else ((n : ℝ) + 1) / longitudinalDet n p)
/-- Right-inverse identity $\Lambda_t \Lambda_t^{-1} = I_2$. -/
theorem longitudinalPrecision_mul_inv (n : ℕ) (p : Fin n → ℝ) :
    longitudinalPrecision n p * longitudinalPrecisionInv n p = 1 := by
  have hdet : longitudinalDet n p ≠ 0 := (longitudinalDet_pos n p).ne'
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, longitudinalPrecision, longitudinalPrecisionInv,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte, fin_two_one_ne_zero, fin_two_zero_ne_one]
    field_simp [hdet]; unfold longitudinalDet; ring
/-- Left-inverse identity $\Lambda_t^{-1} \Lambda_t = I_2$. -/
theorem longitudinalPrecisionInv_mul (n : ℕ) (p : Fin n → ℝ) :
    longitudinalPrecisionInv n p * longitudinalPrecision n p = 1 := by
  have h := congrArg Matrix.transpose (longitudinalPrecision_mul_inv n p)
  rwa [Matrix.transpose_mul, show (longitudinalPrecision n p)ᵀ = _ from
    matrix_ext_fin_two rfl rfl rfl rfl, show (longitudinalPrecisionInv n p)ᵀ = _ from
    matrix_ext_fin_two rfl rfl rfl rfl, Matrix.transpose_one] at h
/-- Matrix-inverse identity $(\Lambda_t^{-1})^{-1} = \Lambda_t$. -/
theorem longitudinalPrecisionInv_inv_eq (n : ℕ) (p : Fin n → ℝ) :
    (longitudinalPrecisionInv n p)⁻¹ = longitudinalPrecision n p :=
  Matrix.inv_eq_right_inv (longitudinalPrecisionInv_mul n p)
/-- Positive definiteness of the cut posterior covariance matrix $\Lambda_t^{-1}$. -/
theorem longitudinalPrecisionInv_posDef (n : ℕ) (p : Fin n → ℝ) :
    (longitudinalPrecisionInv n p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨matrix_ext_fin_two rfl rfl rfl rfl, fun x hx ↦ ?_⟩
  set y := (longitudinalPrecisionInv n p).mulVec x
  have hxy : (longitudinalPrecision n p).mulVec y = x := by
    rw [Matrix.mulVec_mulVec, longitudinalPrecision_mul_inv, Matrix.one_mulVec]
  have hy : y ≠ 0 := fun h0 ↦ hx (by rw [← hxy, h0, Matrix.mulVec_zero])
  rw [show star x = x from rfl, ← hxy, dotProduct_comm]
  exact (longitudinalPrecision_posDef n p).dotProduct_mulVec_pos hy
/-- Two-component cut estimation bias vector $K_t = \Lambda_t^{-1} P_t^\mathsf{T} Q_t$. -/
noncomputable def cutBiasVec (n : ℕ) (p q : Fin n → ℝ) : Fin 2 → ℝ :=
  (longitudinalPrecisionInv n p * (longitudinalDesignP n p)ᵀ).mulVec q
/-- Closed-form cut estimation bias factor $K_{t1}$ for the intercept parameter $a_t$. -/
noncomputable def cutBiasIntercept (n : ℕ) (p q : Fin n → ℝ) : ℝ :=
  (((∑ i : Fin n, p i ^ 2) + 1) * (∑ i : Fin n, q i) -
    (∑ i : Fin n, p i) * ∑ i : Fin n, p i * q i) / longitudinalDet n p
/-- Closed-form cut estimation bias factor $K_{t2}$ for the slope parameter $\theta_t$. -/
noncomputable def cutBiasParam (n : ℕ) (p q : Fin n → ℝ) : ℝ :=
  (((n : ℝ) + 1) * (∑ i : Fin n, p i * q i) -
    (∑ i : Fin n, p i) * ∑ i : Fin n, q i) / longitudinalDet n p
/-- The first component of $K_t = \Lambda_t^{-1} P_t^\mathsf{T} Q_t$ equals $K_{t1}$. -/
theorem cutBiasVec_zero_eq_cutBiasIntercept (n : ℕ) (p q : Fin n → ℝ) :
    cutBiasVec n p q 0 = cutBiasIntercept n p q := by
  unfold cutBiasVec cutBiasIntercept; rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, longitudinalPrecisionInv,
    longitudinalDesignP, of_apply, ↓reduceIte, fin_two_one_ne_zero, transpose_apply, one_mul]; ring
/-- The second component of $K_t = \Lambda_t^{-1} P_t^\mathsf{T} Q_t$ equals $K_{t2}$. -/
theorem cutBiasVec_one_eq_cutBiasParam (n : ℕ) (p q : Fin n → ℝ) :
    cutBiasVec n p q 1 = cutBiasParam n p q := by
  unfold cutBiasVec cutBiasParam; rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, longitudinalPrecisionInv,
    longitudinalDesignP, of_apply, ↓reduceIte, fin_two_one_ne_zero, transpose_apply, one_mul]; ring
/-- Negative twice-log-posterior quadratic potential
$\sum_{i=1}^n (x_i - (\nu_0 + p_i \nu_1 + q_i f_{\mathrm{val}}))^2 + \nu_0^2 + \nu_1^2$ for the
augmented parameter $\nu_t = (a_t, \theta_t)^\mathsf{T}$. -/
def longitudinalCutQuadratic (n : ℕ) (p q x : Fin n → ℝ) (fVal : ℝ) (ν : Fin 2 → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - (ν 0 + p i * ν 1 + q i * fVal)) ^ 2) + (ν 0 ^ 2 + ν 1 ^ 2)
/-- Conditional module posterior mean
$\Lambda_t^{-1} P_t^\mathsf{T} (x - f_{\mathrm{val}} q)$ for $\nu_t = (a_t, \theta_t)^\mathsf{T}$
given response vector `x` and upstream link evaluation `fVal`. -/
noncomputable def longitudinalCutPostMean (n : ℕ) (p q x : Fin n → ℝ) (fVal : ℝ) : Fin 2 → ℝ :=
  (longitudinalPrecisionInv n p * (longitudinalDesignP n p)ᵀ).mulVec fun i ↦ x i - q i * fVal
/-- Additive misspecification decomposition: shifting the link value by `delta` shifts
`longitudinalCutPostMean` by $-\delta K_t = -\delta \Lambda_t^{-1} P_t^\mathsf{T} Q_t$. -/
theorem longitudinalCutPostMean_eq_sub_bias (n : ℕ) (p q x : Fin n → ℝ) (fStar delta : ℝ) :
    longitudinalCutPostMean n p q x (fStar + delta) =
      longitudinalCutPostMean n p q x fStar - delta • cutBiasVec n p q := by
  unfold longitudinalCutPostMean cutBiasVec
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Completion of squares for `longitudinalCutQuadratic` around `longitudinalCutPostMean`. -/
theorem longitudinalCutLogPosterior_eq (n : ℕ) (p q x : Fin n → ℝ) (fVal : ℝ)
    (ν : Fin 2 → ℝ) : longitudinalCutQuadratic n p q x fVal ν =
      (ν - longitudinalCutPostMean n p q x fVal) ⬝ᵥ
        ((longitudinalPrecision n p).mulVec (ν - longitudinalCutPostMean n p q x fVal)) +
        longitudinalCutQuadratic n p q x fVal (longitudinalCutPostMean n p q x fVal) := by
  set μ := longitudinalCutPostMean n p q x fVal
  set y : Fin n → ℝ := fun i ↦ x i - q i * fVal
  have hμ : (longitudinalPrecision n p).mulVec μ = (longitudinalDesignP n p)ᵀ.mulVec y := by
    change (longitudinalPrecision n p).mulVec
      ((longitudinalPrecisionInv n p * (longitudinalDesignP n p)ᵀ).mulVec y) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, longitudinalPrecision_mul_inv, Matrix.one_mul]
  have hL0 : ((n : ℝ) + 1) * μ 0 + (∑ i : Fin n, p i) * μ 1 = ∑ i : Fin n, y i := by
    have h0 := congr_fun hμ 0; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      longitudinalPrecision, longitudinalDesignP, of_apply, ↓reduceIte, fin_two_one_ne_zero,
      transpose_apply, one_mul] at h0; linarith
  have hL1 : (∑ i : Fin n, p i) * μ 0 + ((∑ i : Fin n, p i ^ 2) + 1) * μ 1 =
      ∑ i : Fin n, p i * y i := by
    have h1 := congr_fun hμ 1; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      longitudinalPrecision, longitudinalDesignP, of_apply, ↓reduceIte, fin_two_one_ne_zero,
      transpose_apply] at h1; linarith
  have hquad : ∀ v : Fin 2 → ℝ, longitudinalCutQuadratic n p q x fVal v =
      (∑ i : Fin n, y i ^ 2) + (((n : ℝ) + 1) * v 0 ^ 2 + 2 * (∑ i : Fin n, p i) * v 0 * v 1 +
        ((∑ i : Fin n, p i ^ 2) + 1) * v 1 ^ 2) -
        2 * (v 0 * (∑ i : Fin n, y i) + v 1 * (∑ i : Fin n, p i * y i)) := fun v ↦ by
    unfold longitudinalCutQuadratic
    simp_rw [show ∀ i : Fin n, (x i - (v 0 + p i * v 1 + q i * fVal)) ^ 2 =
      y i ^ 2 + (v 0 ^ 2 + 2 * v 0 * v 1 * p i + v 1 ^ 2 * p i ^ 2) -
        (2 * v 0 * y i + 2 * v 1 * (p i * y i)) from fun _ ↦ by dsimp [y]; ring,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [hquad ν, hquad μ, ← hL0, ← hL1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply, longitudinalPrecision,
    Matrix.of_apply, ↓reduceIte, fin_two_one_ne_zero]; ring

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∫ z : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal m₀ S z ∂volume) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S z)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S).aestronglyMeasurable]
  have hlin : (∫⁻ z, ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal m₀ S z) ∂volume) = 1 := by
    rw [(TauCeti.Probability.multivariateGaussianPDF_def m₀ S).symm,
      ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₀, measure_univ]
  rw [hlin, ENNReal.toReal_one]

private lemma longitudinalGaussianNumerator_eq_const_mul_pdf (n : ℕ) (p_t q_t xVec : Fin n → ℝ)
    (fVal : ℝ) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ ν : Fin 2 → ℝ,
      gaussianPDFReal 0 1 (ν 0) * (gaussianPDFReal 0 1 (ν 1) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 fun i ↦ ν 0 + p_t i * ν 1 + q_t i * fVal)
          (1 : Matrix (Fin n) (Fin n) ℝ) (WithLp.toLp 2 xVec)) =
      C * TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (longitudinalCutPostMean n p_t q_t xVec fVal))
        (longitudinalPrecisionInv n p_t) (WithLp.toLp 2 ν) := by
  set μ := longitudinalCutPostMean n p_t q_t xVec fVal
  set c₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
    (1 : Matrix (Fin n) (Fin n) ℝ).det ^ (-(1 : ℝ) / 2)
  set cNum : ℝ := (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * c₁
  set cPhi : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
    (longitudinalPrecisionInv n p_t).det ^ (-(1 : ℝ) / 2)
  set qMin : ℝ := longitudinalCutQuadratic n p_t q_t xVec fVal μ
  have hcNum : 0 < cNum := by
    have hdet1 : 0 < (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [Matrix.det_one]; exact one_pos
    positivity
  have hcPhi : 0 < cPhi := by
    have hdetS : 0 < (longitudinalPrecisionInv n p_t).det :=
      (longitudinalPrecisionInv_posDef n p_t).det_pos
    positivity
  refine ⟨cNum * Real.exp (-qMin / 2) / cPhi, by positivity, fun ν ↦ ?_⟩
  have hInnerObs : inner ℝ
      (WithLp.toLp 2 xVec - WithLp.toLp 2 fun i ↦ ν 0 + p_t i * ν 1 + q_t i * fVal)
      ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 xVec - WithLp.toLp 2 fun i ↦ ν 0 + p_t i * ν 1 + q_t i * fVal)) =
      ∑ i : Fin n, (xVec i - (ν 0 + p_t i * ν 1 + q_t i * fVal)) ^ 2 := by
    rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.inner_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hInnerParam : inner ℝ (WithLp.toLp 2 ν - WithLp.toLp 2 μ)
      ((longitudinalPrecisionInv n p_t)⁻¹.toEuclideanLin (WithLp.toLp 2 ν - WithLp.toLp 2 μ)) =
      (ν - μ) ⬝ᵥ (longitudinalPrecision n p_t).mulVec (ν - μ) := by
    rw [longitudinalPrecisionInv_inv_eq, show WithLp.toLp 2 ν - WithLp.toLp 2 μ =
        WithLp.toLp 2 (ν - μ) from rfl, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  simp_rw [ProbabilityTheory.gaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [hInnerObs, hInnerParam]
  have hexp1 : Real.exp (-(ν 0) ^ 2 / 2) *
      (Real.exp (-(ν 1) ^ 2 / 2) *
        Real.exp (-(∑ i : Fin n, (xVec i - (ν 0 + p_t i * ν 1 + q_t i * fVal)) ^ 2) / 2)) =
      Real.exp (-longitudinalCutQuadratic n p_t q_t xVec fVal ν / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold longitudinalCutQuadratic; ring
  have hexp2 : Real.exp (-longitudinalCutQuadratic n p_t q_t xVec fVal ν / 2) =
      Real.exp (-qMin / 2) *
        Real.exp (-((ν - μ) ⬝ᵥ (longitudinalPrecision n p_t).mulVec (ν - μ)) / 2) := by
    rw [longitudinalCutLogPosterior_eq n p_t q_t xVec fVal ν, ← Real.exp_add]
    congr 1; dsimp [μ, qMin]; ring
  calc ((√(2 * Real.pi))⁻¹ * Real.exp (-(ν 0) ^ 2 / 2)) *
        (((√(2 * Real.pi))⁻¹ * Real.exp (-(ν 1) ^ 2 / 2)) *
          (c₁ * Real.exp (-(∑ i, (xVec i - (ν 0 + p_t i * ν 1 + q_t i * fVal)) ^ 2) / 2)))
      = cNum * (Real.exp (-(ν 0) ^ 2 / 2) * (Real.exp (-(ν 1) ^ 2 / 2) *
          Real.exp (-(∑ i, (xVec i - (ν 0 + p_t i * ν 1 + q_t i * fVal)) ^ 2) / 2))) := by
        dsimp [cNum]; ring
    _ = cNum * (Real.exp (-qMin / 2) *
          Real.exp (-((ν - μ) ⬝ᵥ (longitudinalPrecision n p_t).mulVec (ν - μ)) / 2)) := by
        rw [hexp1, hexp2]
    _ = cNum * Real.exp (-qMin / 2) / cPhi *
          (cPhi * Real.exp (-((ν - μ) ⬝ᵥ (longitudinalPrecision n p_t).mulVec (ν - μ)) / 2)) := by
        field_simp [hcPhi.ne']

private def paramNodeRealEquiv {T n : ℕ} {t : Fin T} :
    ∀ {w : LongitudinalNode T}, w ∈ ({.intercept t, .theta t} : Set (LongitudinalNode T)) →
      LongitudinalSpace T n w ≃ᵐ ℝ
  | .theta _, _ => MeasurableEquiv.refl ℝ
  | .intercept _, _ => MeasurableEquiv.refl ℝ
  | .obsX _, h => by simp at h

private lemma longitudinalSubFactorProd_div_marginalize_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (t : Fin T) (x : ∀ v, LongitudinalSpace T n v) (fVal : ℝ)
    (hMean : ∀ z : (∀ v, LongitudinalSpace T n v),
      (∀ v ∉ ({.intercept t, .theta t} : Set (LongitudinalNode T)), z v = x v) →
      longitudinalModelMean p q f t z =
        WithLp.toLp 2 fun i ↦ z (.intercept t) + p t i * z (.theta t) + q t i * fVal) :
    let M := longitudinalGaussianModel T n p q f hf
    M.subFactorProd {.intercept t, .theta t, .obsX t} x /
      M.marginalize {.intercept t, .theta t}
        (M.subFactorProd {.intercept t, .theta t, .obsX t}) x =
    TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (longitudinalCutPostMean n (p t) (q t) (WithLp.ofLp (x (.obsX t))) fVal))
      (longitudinalPrecisionInv n (p t))
      (WithLp.toLp 2 ![x (.intercept t), x (.theta t)]) := by
  set M := longitudinalGaussianModel T n p q f hf
  set S : Set (LongitudinalNode T) := {.intercept t, .theta t}
  set C : Set (LongitudinalNode T) := {.intercept t, .theta t, .obsX t}
  set xVec : Fin n → ℝ := WithLp.ofLp (x (.obsX t))
  set Φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (longitudinalCutPostMean n (p t) (q t) xVec fVal))
      (longitudinalPrecisionInv n (p t))
  obtain ⟨cPos, hcNe, hNum⟩ :=
    longitudinalGaussianNumerator_eq_const_mul_pdf n (p t) (q t) xVec fVal
  have hSub : ∀ z : (∀ v, LongitudinalSpace T n v), (∀ v ∉ S, z v = x v) →
      M.subFactorProd C z = cPos * Φ (WithLp.toLp 2 ![z (.intercept t), z (.theta t)]) := by
    intro z hz
    have hDisj1 : Disjoint ({.intercept t} : Set (LongitudinalNode T))
        ({.theta t} ∪ {.obsX t}) := by simp
    have hDisj2 : Disjoint ({.theta t} : Set (LongitudinalNode T)) {.obsX t} := by simp
    have hC_eq : C = {.intercept t} ∪ ({.theta t} ∪ {.obsX t}) := rfl
    rw [hC_eq, M.subFactorProd_union_of_disjoint hDisj1, M.subFactorProd_union_of_disjoint hDisj2,
      M.subFactorProd_singleton, M.subFactorProd_singleton, M.subFactorProd_singleton]
    have hzObs : z (.obsX t) = WithLp.toLp 2 xVec :=
      (hz (.obsX t) (by simp [S])).trans (WithLp.toLp_ofLp 2 (x (.obsX t))).symm
    change gaussianPDFReal 0 1 (z (.intercept t)) * (gaussianPDFReal 0 1 (z (.theta t)) *
      TauCeti.Probability.multivariateGaussianPDFReal (longitudinalModelMean p q f t z) 1
        (z (.obsX t))) = _
    rw [hMean z hz, hzObs]
    exact hNum ![z (.intercept t), z (.theta t)]
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  let e1 : (∀ v : S, LongitudinalSpace T n v.1) ≃ᵐ (S → ℝ) :=
    MeasurableEquiv.piCongrRight fun v ↦ paramNodeRealEquiv v.2
  let eIdx : S ≃ Fin 2 :=
    { toFun := fun v ↦ if v.1 = .intercept t then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨.intercept t, .inl rfl⟩ else ⟨.theta t, .inr rfl⟩
      left_inv := by rintro ⟨v, rfl | rfl⟩ <;> simp
      right_inv := fun i ↦ by fin_cases i <;> simp }
  let e2 : (S → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eIdx
  let e : (∀ v : S, LongitudinalSpace T n v.1) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (e1.trans e2).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp1 : MeasurePreserving e1 (M.sliceMeasure S) (volume : Measure (S → ℝ)) :=
    measurePreserving_pi (fun v : S ↦ M.μ v.1) (fun _ : S ↦ (volume : Measure ℝ)) fun ⟨v, hv⟩ ↦ by
      rcases hv with rfl | rfl <;> exact MeasurePreserving.id volume
  have hmp : MeasurePreserving e (M.sliceMeasure S) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ ℝ) eIdx).comp hmp1)
  have he_eq : ∀ u : (∀ v : S, LongitudinalSpace T n v.1),
      WithLp.toLp 2 ![updateSlice S x u (.intercept t), updateSlice S x u (.theta t)] = e u :=
    fun u ↦ WithLp.ofLp_injective 2 <| ext_fin_two
      (by
        have h0 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ) eIdx
          (e1 u) ⟨.intercept t, .inl rfl⟩
        simp only [eIdx, Equiv.coe_fn_mk, ↓reduceIte] at h0
        change updateSlice S x u (.intercept t) = e2 (e1 u) 0
        rw [updateSlice_of_mem (by simp [S]), h0]; rfl)
      (by
        have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ) eIdx
          (e1 u) ⟨.theta t, .inr rfl⟩
        change e2 (e1 u) 1 = e1 u ⟨.theta t, .inr rfl⟩ at h1
        change updateSlice S x u (.theta t) = e2 (e1 u) 1
        rw [updateSlice_of_mem (by simp [S]), h1]; rfl)
  have hMarg : M.marginalize S (M.subFactorProd C) x = cPos := by
    rw [DAGMarkovModel.marginalize_def]
    have hFun : (fun u : (∀ v : S, LongitudinalSpace T n v.1) ↦
        M.subFactorProd C (updateSlice S x u)) = fun u ↦ cPos * Φ (e u) := funext fun u ↦ by
      rw [hSub (updateSlice S x u) fun _ hv ↦ updateSlice_of_notMem hv, he_eq u]
    rw [hFun, integral_const_mul, hmp.integral_comp' Φ,
      integral_multivariateGaussianPDFReal_eq_one _ (longitudinalPrecisionInv_posDef n (p t)),
      mul_one]
  dsimp only [M, C] at hSub ⊢
  rw [hSub x fun _ _ ↦ rfl, hMarg, mul_div_cancel_left₀ _ hcNe]

private lemma longitudinal_unfixParams_eq {T : ℕ} (t : Fin T) (ht : 0 < t.val) :
    ruleOneParams (longitudinalDAG T) (longitudinalObs T) {.obsX t} \
      {.theta ⟨t.val - 1, by omega⟩} = {.intercept t, .theta t} := by
  have hmod := ruleOneModule_longitudinal_pos ht t.isLt
  ext u
  simp only [mem_ruleOneParams_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hmod]
  simp only [longitudinalObs, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨rfl | rfl | rfl | rfl, huX⟩, huPrev⟩
    exacts [(huPrev rfl).elim, .inr rfl, .inl rfl, (huX ⟨t, rfl⟩).elim]
  · rintro (rfl | rfl)
    · exact ⟨⟨.inr (.inr (.inl rfl)), by rintro ⟨_, h⟩; cases h⟩, by simp⟩
    · refine ⟨⟨.inr (.inl rfl), by rintro ⟨_, h⟩; cases h⟩, ?_⟩
      intro h; have h1 := LongitudinalNode.theta.inj h; simp [Fin.ext_iff] at h1; omega

private lemma longitudinal_unfixCore_eq {T : ℕ} (t : Fin T) (ht : 0 < t.val) :
    ruleOneCore (longitudinalDAG T) (longitudinalObs T) {.obsX t} \
      {.theta ⟨t.val - 1, by omega⟩} = {.intercept t, .theta t, .obsX t} := by
  have hX : ({.obsX t} : Set (LongitudinalNode T)) ⊆ longitudinalObs T := by
    rintro _ rfl; exact ⟨t, rfl⟩
  rw [ruleOneCore_eq_params_union hX, Set.union_sdiff_distrib, longitudinal_unfixParams_eq t ht]
  ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by tauto, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

/-- At the initial period $t = 0$, the single-timepoint module posterior density
`modulePosterior` of `longitudinalGaussianModel` for $\{X_0\}$ equals the bivariate Gaussian density
$\mathcal{N}(\Lambda_0^{-1} P_0^\mathsf{T} X_0, \Lambda_0^{-1})$ independently of the link function
`f`. -/
theorem longitudinalGaussianModel_modulePosterior_zero_eq {T n : ℕ} (h0 : 0 < T)
    (p q : Fin T → Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q f hf).modulePosterior
      (longitudinalObs T) {.obsX ⟨0, h0⟩} x =
    TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (longitudinalCutPostMean n (p ⟨0, h0⟩) (q ⟨0, h0⟩)
        (WithLp.ofLp (x (.obsX ⟨0, h0⟩))) 0))
      (longitudinalPrecisionInv n (p ⟨0, h0⟩))
      (WithLp.toLp 2 ![x (.intercept ⟨0, h0⟩), x (.theta ⟨0, h0⟩)]) := by
  let t0 : Fin T := ⟨0, h0⟩
  have hX : ({.obsX t0} : Set (LongitudinalNode T)) ⊆ longitudinalObs T := by
    rintro _ rfl; exact ⟨t0, rfl⟩
  have hParams : ruleOneParams (longitudinalDAG T) (longitudinalObs T) {.obsX t0} =
      {.intercept t0, .theta t0} := by
    ext u
    simp only [mem_ruleOneParams_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show t0 = ⟨0, h0⟩ from rfl, ruleOneModule_longitudinal_zero h0]
    simp only [longitudinalObs, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, huX⟩
      exacts [.inr rfl, .inl rfl, (huX ⟨t0, rfl⟩).elim]
    · rintro (rfl | rfl)
      · exact ⟨.inr (.inl rfl), by rintro ⟨_, h⟩; cases h⟩
      · exact ⟨.inl rfl, by rintro ⟨_, h⟩; cases h⟩
  have hCore : ruleOneCore (longitudinalDAG T) (longitudinalObs T) {.obsX t0} =
      {.intercept t0, .theta t0, .obsX t0} := by
    rw [ruleOneCore_eq_params_union hX, hParams]
    ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [DAGMarkovModel.modulePosterior_def, DAGMarkovModel.moduleNorm_def, hParams, hCore]
  refine longitudinalSubFactorProd_div_marginalize_eq p q hf t0 x 0 fun z _ ↦ ?_
  unfold longitudinalModelMean; congr 1; ext i; simp [t0]

/-- Exact bivariate Gaussian conditional module posterior density for `longitudinalGaussianModel`:
for every period `t` with `0 < t.val`, the conditional self-contained module posterior density
`moduleCondPosterior` for $\{X_t\}$ given $\{\theta_{t-1}\}$ equals the multivariate Gaussian
density with mean $\Lambda_t^{-1} P_t^\mathsf{T} (X_t - Q_t f(\theta_{t-1}))$ and covariance
$\Lambda_t^{-1}$ evaluated at $\nu_t = (a_t, \theta_t)^\mathsf{T}$. -/
theorem longitudinalGaussianModel_moduleCondPosterior_eq
    {T n : ℕ} (p q : Fin T → Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (t : Fin T) (ht : 0 < t.val) (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q f hf).moduleCondPosterior
      (longitudinalObs T) {.obsX t} {.theta ⟨t.val - 1, by omega⟩} x =
    TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (longitudinalCutPostMean n (p t) (q t)
        (WithLp.ofLp (x (.obsX t))) (f (x (.theta ⟨t.val - 1, by omega⟩)))))
      (longitudinalPrecisionInv n (p t))
      (WithLp.toLp 2 ![x (.intercept t), x (.theta t)]) := by
  rw [DAGMarkovModel.moduleCondPosterior_def, DAGMarkovModel.moduleCondNorm_def,
    longitudinal_unfixParams_eq t ht, longitudinal_unfixCore_eq t ht]
  refine longitudinalSubFactorProd_div_marginalize_eq p q hf t x
    (f (x (.theta ⟨t.val - 1, by omega⟩))) fun z hz ↦ ?_
  have hzPrev : z (.theta ⟨t.val - 1, by omega⟩) = x (.theta ⟨t.val - 1, by omega⟩) :=
    hz _ (by simp [Fin.ext_iff]; omega)
  unfold longitudinalModelMean; congr 1; ext i; simp [ht, hzPrev]

/-- Under additive link misspecification $f(\theta) = f^\ast(\theta) + \delta$, the conditional
module posterior density of `longitudinalGaussianModel` for $\{X_t\}$ ($t > 0$) given
$\{\theta_{t-1}\}$ is the bivariate Gaussian density with mean shifted from the correctly specified
posterior mean by $-\delta K_t = -\delta \Lambda_t^{-1} P_t^\mathsf{T} Q_t$ and covariance
$\Lambda_t^{-1}$. -/
theorem longitudinalGaussianModel_misspecified_cutPostMean
    {T n : ℕ} (p q : Fin T → Fin n → ℝ) {fStar : ℝ → ℝ} (hfStar : Measurable fStar)
    (delta : ℝ) (t : Fin T) (ht : 0 < t.val) (x : ∀ v, LongitudinalSpace T n v) :
    (longitudinalGaussianModel T n p q (fun θ ↦ fStar θ + delta)
        (hfStar.add_const delta)).moduleCondPosterior
      (longitudinalObs T) {.obsX t} {.theta ⟨t.val - 1, by omega⟩} x =
    TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (longitudinalCutPostMean n (p t) (q t)
          (WithLp.ofLp (x (.obsX t))) (fStar (x (.theta ⟨t.val - 1, by omega⟩))) -
        delta • cutBiasVec n (p t) (q t)))
      (longitudinalPrecisionInv n (p t))
      (WithLp.toLp 2 ![x (.intercept t), x (.theta t)]) := by
  rw [longitudinalGaussianModel_moduleCondPosterior_eq _ _ _ _ ht,
    longitudinalCutPostMean_eq_sub_bias]

/-- Linearity of the intercept cut bias $K_{t1}(p, q)$ in $q$. -/
theorem cutBiasIntercept_linear_q (n : ℕ) (p q₁ q₂ : Fin n → ℝ) (c₁ c₂ : ℝ) :
    cutBiasIntercept n p (c₁ • q₁ + c₂ • q₂) =
      c₁ * cutBiasIntercept n p q₁ + c₂ * cutBiasIntercept n p q₂ := by
  simp only [← cutBiasVec_zero_eq_cutBiasIntercept, cutBiasVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
/-- Linearity of the slope cut bias $K_{t2}(p, q)$ in $q$. -/
theorem cutBiasParam_linear_q (n : ℕ) (p q₁ q₂ : Fin n → ℝ) (c₁ c₂ : ℝ) :
    cutBiasParam n p (c₁ • q₁ + c₂ • q₂) =
      c₁ * cutBiasParam n p q₁ + c₂ * cutBiasParam n p q₂ := by
  simp only [← cutBiasVec_one_eq_cutBiasParam, cutBiasVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
/-- Odd symmetry of $K_{t1}(p, q)$ under negation of $q$. -/
theorem cutBiasIntercept_neg_q (n : ℕ) (p q : Fin n → ℝ) :
    cutBiasIntercept n p (-q) = -cutBiasIntercept n p q := by
  unfold cutBiasIntercept; simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]; ring
/-- Odd symmetry of $K_{t2}(p, q)$ under negation of $q$. -/
theorem cutBiasParam_neg_q (n : ℕ) (p q : Fin n → ℝ) :
    cutBiasParam n p (-q) = -cutBiasParam n p q := by
  unfold cutBiasParam; simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]; ring
private lemma integral_linear_q_eq_zero {n : ℕ} (p : Fin n → ℝ) (a b d : ℝ)
    {μQ : Measure (Fin n → ℝ)} (hq_int : ∀ i : Fin n, Integrable (fun q ↦ q i) μQ)
    (hq_zero : ∀ i : Fin n, ∫ q, q i ∂μQ = 0) :
    ∫ q, (a * (∑ i : Fin n, q i) + b * ∑ i : Fin n, p i * q i) / d ∂μQ = 0 := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add
      ((integrable_sum_finset _ fun i _ ↦ hq_int i).const_mul a)
      ((integrable_sum_finset _ fun i _ ↦ (hq_int i).const_mul (p i)).const_mul b),
    integral_const_mul, integral_const_mul, integral_sum_finset _ fun i _ ↦ hq_int i,
    integral_sum_finset _ fun i _ ↦ (hq_int i).const_mul (p i),
    sum_eq_zero fun i _ ↦ hq_zero i,
    sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hq_zero i, mul_zero]]; ring
/-- Bochner zero expected intercept cut bias $\mathbb{E}_{Q_t}[K_{t1}] = 0$ for centered integrable
past covariates $Q_t$. -/
theorem integral_cutBiasIntercept_eq_zero {n : ℕ} (p : Fin n → ℝ) {μQ : Measure (Fin n → ℝ)}
    (hq_int : ∀ i : Fin n, Integrable (fun q ↦ q i) μQ)
    (hq_zero : ∀ i : Fin n, ∫ q, q i ∂μQ = 0) :
    ∫ q, cutBiasIntercept n p q ∂μQ = 0 := by
  rw [show (fun q ↦ cutBiasIntercept n p q) = fun q ↦ (((∑ i : Fin n, p i ^ 2) + 1) *
    (∑ i : Fin n, q i) + (-(∑ i : Fin n, p i)) * ∑ i : Fin n, p i * q i) / longitudinalDet n p
    by ext; unfold cutBiasIntercept; ring]
  exact integral_linear_q_eq_zero p _ _ _ hq_int hq_zero
/-- Bochner zero expected slope cut bias $\mathbb{E}_{Q_t}[K_{t2}] = 0$ for centered integrable
past covariates $Q_t$. -/
theorem integral_cutBiasParam_eq_zero {n : ℕ} (p : Fin n → ℝ) {μQ : Measure (Fin n → ℝ)}
    (hq_int : ∀ i : Fin n, Integrable (fun q ↦ q i) μQ)
    (hq_zero : ∀ i : Fin n, ∫ q, q i ∂μQ = 0) :
    ∫ q, cutBiasParam n p q ∂μQ = 0 := by
  rw [show (fun q ↦ cutBiasParam n p q) = fun q ↦ ((-(∑ i : Fin n, p i)) * (∑ i : Fin n, q i) +
    ((n : ℝ) + 1) * ∑ i : Fin n, p i * q i) / longitudinalDet n p
    by ext; unfold cutBiasParam; ring]
  exact integral_linear_q_eq_zero p _ _ _ hq_int hq_zero
/-- Joint product-measure zero expected slope cut bias $\mathbb{E}_{P_t, Q_t}[K_{t2}] = 0$. -/
theorem integral_prod_cutBiasParam_eq_zero {n : ℕ} {μP μQ : Measure (Fin n → ℝ)}
    [SigmaFinite μP] [SigmaFinite μQ] (hq_int : ∀ i : Fin n, Integrable (fun q ↦ q i) μQ)
    (hq_zero : ∀ i : Fin n, ∫ q, q i ∂μQ = 0)
    (hprod_int : Integrable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦
      cutBiasParam n pq.1 pq.2) (μP.prod μQ)) :
    ∫ pq, cutBiasParam n pq.1 pq.2 ∂(μP.prod μQ) = 0 := by
  rw [integral_prod _ hprod_int]
  simp_rw [integral_cutBiasParam_eq_zero _ hq_int hq_zero, integral_zero]

/-- Multi-step accumulated bias perturbation sum
$\Upsilon_{t-1} = \sum_{i=1}^{t-2} (-1)^{i+1}
\prod_{j=t-i}^{t-1} f^\ast{}'(\theta_j^\ast) K_{j2}$. -/
def accumulatedBiasUpsilon (t : ℕ) (fDeriv kParam : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 (t - 2), (-1 : ℝ) ^ (i + 1) * ∏ j ∈ Icc (t - i) (t - 1), fDeriv j * kParam j
/-- Base case at $t = 2$:
the multi-step bias perturbation multiplier $1 - \Upsilon_1$ equals $1$. -/
theorem one_sub_accumulatedBiasUpsilon_two (fDeriv kParam : ℕ → ℝ) :
    1 - accumulatedBiasUpsilon 2 fDeriv kParam = 1 := by
  simp [accumulatedBiasUpsilon]
/-- One-step recurrence for the accumulated bias multiplier: for every $t \ge 2$,
$1 - \Upsilon_t = 1 - (f^\ast{}'(\theta_t^\ast) K_{t2}) (1 - \Upsilon_{t-1})$. -/
theorem one_sub_accumulatedBiasUpsilon_succ (fDeriv kParam : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    1 - accumulatedBiasUpsilon (t + 1) fDeriv kParam =
      1 - (fDeriv t * kParam t) * (1 - accumulatedBiasUpsilon t fDeriv kParam) := by
  suffices h : accumulatedBiasUpsilon (t + 1) fDeriv kParam =
      (fDeriv t * kParam t) * (1 - accumulatedBiasUpsilon t fDeriv kParam) by linarith
  unfold accumulatedBiasUpsilon
  have ht1 : (t + 1) - 2 = t - 1 := by omega
  have ht2 : (t + 1) - 1 = t := by omega
  rw [ht1, ht2]
  have hSplit : Icc 1 (t - 1) = insert 1 (Icc 2 (t - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hSplit, sum_insert (by simp), show t + 1 - 1 = t by omega, Icc_self, prod_singleton]
  have h1 : (-1 : ℝ) ^ (1 + 1) * (fDeriv t * kParam t) = fDeriv t * kParam t := by ring
  rw [h1]
  have hShift : (∑ x ∈ Icc 2 (t - 1), (-1 : ℝ) ^ (x + 1) *
      ∏ j ∈ Icc (t + 1 - x) t, fDeriv j * kParam j) =
      -(fDeriv t * kParam t) * ∑ k ∈ Icc 1 (t - 2),
        (-1 : ℝ) ^ (k + 1) * ∏ j ∈ Icc (t - k) (t - 1), fDeriv j * kParam j := by
    rw [mul_sum]
    refine sum_bij (fun x _ ↦ x - 1) (fun x hx ↦ by rw [mem_Icc] at hx ⊢; omega)
      (fun a ha b hb hab ↦ by rw [mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨k + 1, by rw [mem_Icc] at hk ⊢; omega, Nat.add_sub_cancel k 1⟩) fun x hx ↦ ?_
    rw [mem_Icc] at hx
    have hIcc : Icc (t + 1 - x) t = insert t (Icc (t - (x - 1)) (t - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have ht_notMem : t ∉ Icc (t - (x - 1)) (t - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, prod_insert ht_notMem, show x + 1 = ((x - 1) + 1) + 1 by omega,
      pow_succ (-1 : ℝ) ((x - 1) + 1)]
    ring
  rw [hShift]; ring
/-- Inductive step-by-step first-order linearized slope cut bias sequence: zero at $t \le 1$, and
$b_{t+1} = -K_{t+1,2}(f^\ast{}'(\theta_t^\ast) b_t + \delta)$ for $t \ge 1$. -/
def linearizedStepThetaBias (fDeriv kParam : ℕ → ℝ) (delta : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | t + 2 => -kParam (t + 2) *
      (fDeriv (t + 1) * linearizedStepThetaBias fDeriv kParam delta (t + 1) + delta)
/-- Inductive step-by-step first-order linearized two-component cut posterior bias sequence
$\nu_t^{\mathrm{bias}} \in \mathbb{R}^2$: zero at $t \le 1$, and
$\nu_{t+1}^{\mathrm{bias}} = -(f^\ast{}'(\theta_t^\ast) \nu_{t,1}^{\mathrm{bias}} + \delta) K_{t+1}$
for $t \ge 1$. -/
noncomputable def linearizedStepVecBias (n : ℕ) (p q : ℕ → Fin n → ℝ) (fDeriv : ℕ → ℝ)
    (delta : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => 0
  | 1 => 0
  | t + 2 => -(fDeriv (t + 1) * linearizedStepVecBias n p q fDeriv delta (t + 1) 1 + delta) •
      cutBiasVec n (p (t + 2)) (q (t + 2))
/-- Substituting the first-order Taylor expansion
$f^\ast(\theta_t^\ast) + f^\ast{}'(\theta_t^\ast)(\theta_t - \theta_t^\ast) + \delta$ with upstream
slope bias $\nu_{t,1}^{\mathrm{bias}}$ into `longitudinalCutPostMean` at step $t + 1$ ($t \ge 1$)
adds `linearizedStepVecBias` to the unperturbed posterior mean. -/
theorem longitudinalCutPostMean_linearized_step (n : ℕ) (p q : ℕ → Fin n → ℝ)
    (x : Fin n → ℝ) (fStarVal : ℝ) (fDeriv : ℕ → ℝ) (delta : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    longitudinalCutPostMean n (p (t + 1)) (q (t + 1)) x
        (fStarVal + (fDeriv t * linearizedStepVecBias n p q fDeriv delta t 1 + delta)) =
      longitudinalCutPostMean n (p (t + 1)) (q (t + 1)) x fStarVal +
        linearizedStepVecBias n p q fDeriv delta (t + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [longitudinalCutPostMean_eq_sub_bias, sub_eq_add_neg, ← neg_smul]; rfl
/-- The slope coordinate of `linearizedStepVecBias` coincides with `linearizedStepThetaBias`. -/
theorem linearizedStepVecBias_one_eq (n : ℕ) (p q : ℕ → Fin n → ℝ) (fDeriv : ℕ → ℝ)
    (delta : ℝ) (t : ℕ) :
    linearizedStepVecBias n p q fDeriv delta t 1 =
      linearizedStepThetaBias fDeriv (fun j ↦ cutBiasParam n (p j) (q j)) delta t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 | 1 => rfl
    | m + 2 =>
      simp only [linearizedStepVecBias, linearizedStepThetaBias, Pi.smul_apply, smul_eq_mul,
        cutBiasVec_one_eq_cutBiasParam, ih (m + 1) (by omega)]
      ring
/-- Closed-form solution of `linearizedStepThetaBias` for all $t \ge 2$:
$b_t = -K_{t2} (1 - \Upsilon_{t-1}) \delta$. -/
theorem linearizedStepThetaBias_eq_accumulatedBiasUpsilon (fDeriv kParam : ℕ → ℝ)
    (delta : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    linearizedStepThetaBias fDeriv kParam delta t =
      -kParam t * (1 - accumulatedBiasUpsilon t fDeriv kParam) * delta := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp only [linearizedStepThetaBias, one_sub_accumulatedBiasUpsilon_two]; ring
  | succ s hs ih =>
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
    change -kParam (m + 3) *
        (fDeriv (m + 2) * linearizedStepThetaBias fDeriv kParam delta (m + 2) + delta) =
      -kParam (m + 3) * (1 - accumulatedBiasUpsilon (m + 2 + 1) fDeriv kParam) * delta
    rw [ih, one_sub_accumulatedBiasUpsilon_succ fDeriv kParam hs]; ring
/-- Closed-form solution of the two-component linearized cut bias vector for all $t \ge 2$:
$\nu_t^{\mathrm{bias}} = -((1 - \Upsilon_{t-1}) \delta) K_t$. -/
theorem linearizedStepVecBias_eq_accumulatedBiasUpsilon (n : ℕ) (p q : ℕ → Fin n → ℝ)
    (fDeriv : ℕ → ℝ) (delta : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    linearizedStepVecBias n p q fDeriv delta t =
      -((1 - accumulatedBiasUpsilon t fDeriv (fun j ↦ cutBiasParam n (p j) (q j))) * delta) •
        cutBiasVec n (p t) (q t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  cases m with
  | zero =>
    simp [linearizedStepVecBias, one_sub_accumulatedBiasUpsilon_two]
  | succ s =>
    have hs : 2 ≤ s + 2 := by omega
    change -(fDeriv (s + 2) * linearizedStepVecBias n p q fDeriv delta (s + 2) 1 + delta) •
        cutBiasVec n (p (s + 3)) (q (s + 3)) =
      -((1 - accumulatedBiasUpsilon (s + 2 + 1) fDeriv (fun j ↦ cutBiasParam n (p j) (q j))) *
        delta) • cutBiasVec n (p (s + 3)) (q (s + 3))
    rw [linearizedStepVecBias_one_eq,
      linearizedStepThetaBias_eq_accumulatedBiasUpsilon _ _ delta hs,
      one_sub_accumulatedBiasUpsilon_succ _ _ hs]
    congr 1; ring
/-- Multi-step linearized conditional cut posterior mean decomposition for all $t \ge 2$:
under iterated first-order Taylor expansion with additive misspecification $\delta$, the conditional
cut posterior mean equals the true posterior mean minus $((1 - \Upsilon_{t-1}) \delta) K_t$. -/
theorem longitudinalCutPostMean_linearized_eq_sub_accumulatedBiasUpsilon (n : ℕ)
    (p q : ℕ → Fin n → ℝ) (x : Fin n → ℝ) (fStarVal : ℝ) (fDeriv : ℕ → ℝ) (delta : ℝ)
    {t : ℕ} (ht : 2 ≤ t) :
    longitudinalCutPostMean n (p t) (q t) x
        (fStarVal + (fDeriv (t - 1) * linearizedStepVecBias n p q fDeriv delta (t - 1) 1 +
          delta)) =
      longitudinalCutPostMean n (p t) (q t) x fStarVal -
        ((1 - accumulatedBiasUpsilon t fDeriv (fun j ↦ cutBiasParam n (p j) (q j))) * delta) •
          cutBiasVec n (p t) (q t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have hm1 : 1 ≤ m + 1 := by omega
  simpa [sub_eq_add_neg, neg_smul] using
    (longitudinalCutPostMean_linearized_step n p q x fStarVal fDeriv delta hm1).trans
      (congrArg (longitudinalCutPostMean n (p (m + 2)) (q (m + 2)) x fStarVal + ·)
        (linearizedStepVecBias_eq_accumulatedBiasUpsilon n p q fDeriv delta ht))
/-- Multi-step unattenuated expectation $\mathbb{E}[1 - \Upsilon_{t-1}] = 1$ under an independent
product probability measure `Measure.pi μStep` when every step slope bias factor has mean zero. -/
theorem integral_one_sub_accumulatedBiasUpsilon_eq_one {T : ℕ} {Ωs : Fin T → Type*}
    [∀ j, MeasurableSpace (Ωs j)] (μStep : ∀ j, Measure (Ωs j))
    [∀ j, IsProbabilityMeasure (μStep j)] (fDeriv : ℕ → ℝ) (kStep : ∀ j, Ωs j → ℝ)
    (hk_int : ∀ j, Integrable (kStep j) (μStep j))
    (hk_zero : ∀ j, ∫ x, kStep j x ∂(μStep j) = 0) {t : ℕ} (ht : t - 1 < T) :
    (∫ ω : (∀ j, Ωs j), (1 - accumulatedBiasUpsilon t fDeriv
      (fun j ↦ if hj : j < T then kStep ⟨j, hj⟩ (ω ⟨j, hj⟩) else 0)) ∂(Measure.pi μStep)) = 1 := by
  let g : ℕ → ∀ j : Fin T, Ωs j → ℝ := fun i j x ↦
    if t - i ≤ j.val ∧ j.val ≤ t - 1 then fDeriv j.val * kStep j x else 1
  have hprod_eq : ∀ i ∈ Icc 1 (t - 2), ∀ ω : (∀ j, Ωs j),
      (∏ j ∈ Icc (t - i) (t - 1),
        fDeriv j * (if hj : j < T then kStep ⟨j, hj⟩ (ω ⟨j, hj⟩) else 0)) =
      ∏ j : Fin T, g i j (ω j) := fun i hi ω ↦ by
    rw [mem_Icc] at hi; dsimp [g]; rw [← prod_filter]
    refine prod_bij (fun j hj ↦ (⟨j, by rw [mem_Icc] at hj; omega⟩ : Fin T))
      (fun j hj ↦ by simp only [mem_filter, mem_univ, true_and]; exact mem_Icc.mp hj)
      (fun a _ b _ hab ↦ congrArg Fin.val hab)
      (fun b hb ↦ ⟨b.val, mem_Icc.mpr (mem_filter.mp hb).2, Fin.ext rfl⟩) fun j hj ↦ ?_
    have hjT : j < T := by rw [mem_Icc] at hj; omega
    simp [hjT]
  have hg_int : ∀ (i : ℕ) (j : Fin T), Integrable (g i j) (μStep j) := fun i j ↦ by
    dsimp [g]; split_ifs; exacts [(hk_int j).const_mul (fDeriv j.val), integrable_const 1]
  have hterm_int : ∀ i ∈ Icc 1 (t - 2), Integrable (fun ω : (∀ j, Ωs j) ↦
      (-1 : ℝ) ^ (i + 1) * ∏ j : Fin T, g i j (ω j)) (Measure.pi μStep) :=
    fun i _ ↦ (MeasureTheory.Integrable.fin_nat_prod (hg_int i)).const_mul _
  simp_rw [show ∀ ω : (∀ j, Ωs j), accumulatedBiasUpsilon t fDeriv
      (fun j ↦ if hj : j < T then kStep ⟨j, hj⟩ (ω ⟨j, hj⟩) else 0) =
      ∑ i ∈ Icc 1 (t - 2), (-1 : ℝ) ^ (i + 1) * ∏ j : Fin T, g i j (ω j) from
    fun ω ↦ sum_congr rfl fun i hi ↦ by rw [hprod_eq i hi ω]]
  rw [integral_sub (integrable_const 1) (integrable_sum_finset _ hterm_int),
    integral_const, probReal_univ, one_smul, integral_sum_finset _ hterm_int,
    sum_eq_zero fun i hi ↦ ?_, sub_zero]
  rw [integral_const_mul, MeasureTheory.integral_fin_nat_prod_eq_prod]
  have hj0 : ∫ x, g i ⟨t - 1, ht⟩ x ∂(μStep ⟨t - 1, ht⟩) = 0 := by
    have hcond : t - i ≤ t - 1 ∧ t - 1 ≤ t - 1 := by rw [mem_Icc] at hi; omega
    dsimp [g]; simp only [hcond, and_self, ↓reduceIte, integral_const_mul, hk_zero, mul_zero]
  rw [prod_eq_zero (mem_univ (⟨t - 1, ht⟩ : Fin T)) hj0, mul_zero]
end LongitudinalCutInference

end Papers.arxiv_2211_03274
