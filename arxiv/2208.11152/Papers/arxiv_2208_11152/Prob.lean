module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Filter
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Probability Primitives, XOR Functions, and Divergences

This module provides the discrete finite-probability toolkit and basic Section 3 (`notations.tex`)
definitions used throughout the formalization of Huacheng Yu, *Strong XOR Lemma for Communication
with Bounded Rounds* (`arXiv:2208.11152`):

* Event probabilities (`evProb`, `evProbCond`), point-mass and conditional probabilities (`probEq`,
  `probEqOn`, `condProbEq`, `condProbEqOn`), and expectations (`expect`, `expectCond`).
* Conditioning identities for `PMF.filter`, Jensen's inequality for `x ↦ x⁻¹`
  (`inv_expect_le_expect_inv`, `inv_expectCond_le_expectCond_inv`), and Markov's inequality
  (`evProb_ge_le_expect_div`, `evProbCond_ge_le_expectCond_div`).
* The $n$-fold XOR function `xorFun` ($f^{\oplus n}$), product distributions `prodDist` ($\mu^n$),
  $\chi^2$-divergence `chiSqDiv`, base-2 KL-divergence `klDivBase2`, and Proposition `prop_xor`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Finite-probability primitives -/

section DiscreteProb

variable {Ω α β γ : Type*}

/-- Real-valued probability of an event `W` under a `PMF`. -/
noncomputable def evProb [Fintype Ω] (p : PMF Ω) (W : Set Ω) : ℝ :=
  let _ := Classical.decPred (· ∈ W)
  ∑ ω, if ω ∈ W then (p ω).toReal else 0

/-- Real-valued probability that an observable `φ` equals `a` under `p`. -/
noncomputable def probEq [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) : ℝ :=
  evProb p {ω | φ ω = a}

/-- Real-valued probability that `φ ω = a` and `ω ∈ W` under `p`. -/
noncomputable def probEqOn [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α) : ℝ :=
  evProb p {ω | ω ∈ W ∧ φ ω = a}

/-- Conditional probability `Pr_p[ψ = b | φ = a]`. -/
noncomputable def condProbEq [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    ℝ :=
  probEq p (fun ω => (ψ ω, φ ω)) (b, a) / probEq p φ a

/-- Conditional probability `Pr_p[ψ = b | φ = a, W]`. -/
noncomputable def condProbEqOn [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) : ℝ :=
  probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) / probEqOn p W φ a

/-- Expectation `E_{ω ~ p}[g ω]`. -/
noncomputable def expect [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ) : ℝ :=
  ∑ ω, (p ω).toReal * g ω

/-- Conditional expectation `E_{ω ~ p | W}[g ω]`. -/
noncomputable def expectCond [Fintype Ω] (p : PMF Ω) (W : Set Ω) (g : Ω → ℝ) : ℝ :=
  let _ := Classical.decPred (· ∈ W)
  (∑ ω, if ω ∈ W then (p ω).toReal * g ω else 0) / evProb p W

/-- Conditional probability `Pr_p[A | W]`. -/
noncomputable def evProbCond [Fintype Ω] (p : PMF Ω) (A W : Set Ω) : ℝ :=
  evProb p (A ∩ W) / evProb p W

/-- Defining equation of `evProb` in terms of `PMF.toOuterMeasure`. -/
theorem evProb_eq_toOuterMeasure [Fintype Ω] (p : PMF Ω) (W : Set Ω) :
    evProb p W = (p.toOuterMeasure W).toReal := by
  classical
  unfold evProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]

/-- Defining equation of `evProbCond` as a ratio of event probabilities. -/
theorem evProbCond_eq_div [Fintype Ω] (p : PMF Ω) (A W : Set Ω) :
    evProbCond p A W = evProb p (A ∩ W) / evProb p W := by
  unfold evProbCond; rfl

/-- Defining equation of `probEq` in terms of `evProb`. -/
theorem probEq_eq_evProb [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) :
    probEq p φ a = evProb p {ω | φ ω = a} := by
  unfold probEq; rfl

/-- Defining equation of `probEqOn` in terms of `evProb`. -/
theorem probEqOn_eq_evProb [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α) :
    probEqOn p W φ a = evProb p {ω | ω ∈ W ∧ φ ω = a} := by
  unfold probEqOn; rfl

/-- Defining equation of `condProbEq` as a ratio of `probEq` values. -/
theorem condProbEq_eq_div [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    condProbEq p ψ φ b a = probEq p (fun ω => (ψ ω, φ ω)) (b, a) / probEq p φ a := by
  unfold condProbEq; rfl

/-- Defining equation of `condProbEqOn` as a ratio of `probEqOn` values. -/
theorem condProbEqOn_eq_div [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) :
    condProbEqOn p W ψ φ b a = probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) / probEqOn p W φ a := by
  unfold condProbEqOn; rfl

/-- Defining equation of `expect` as a finite sum. -/
theorem expect_eq_sum [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ) :
    expect p g = ∑ ω, (p ω).toReal * g ω := by
  unfold expect; rfl

/-- Defining equation of `expectCond` as a normalized finite indicator sum. -/
theorem expectCond_eq_sum [Fintype Ω] (p : PMF Ω) (W : Set Ω) (g : Ω → ℝ)
    [DecidablePred (· ∈ W)] :
    expectCond p W g = (∑ ω, if ω ∈ W then (p ω).toReal * g ω else 0) / evProb p W := by
  classical
  unfold expectCond
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl

/-- Congruence for `probEq` under pointwise equivalent predicates. -/
theorem probEq_congr [Fintype Ω] (p : PMF Ω) {φ₁ : Ω → α} {φ₂ : Ω → β} {a₁ : α} {a₂ : β}
    (h : ∀ ω, φ₁ ω = a₁ ↔ φ₂ ω = a₂) : probEq p φ₁ a₁ = probEq p φ₂ a₂ := by
  unfold probEq; congr 1; ext ω; exact h ω

/-- Congruence for `probEqOn` under pointwise equivalent predicates. -/
theorem probEqOn_congr [Fintype Ω] (p : PMF Ω) {W₁ W₂ : Set Ω} {φ₁ : Ω → α} {φ₂ : Ω → β}
    {a₁ : α} {a₂ : β} (h : ∀ ω, (ω ∈ W₁ ∧ φ₁ ω = a₁) ↔ (ω ∈ W₂ ∧ φ₂ ω = a₂)) :
    probEqOn p W₁ φ₁ a₁ = probEqOn p W₂ φ₂ a₂ := by
  unfold probEqOn; congr 1; ext ω; exact h ω

/-- Expansion of `evProb` as a finite indicator sum. -/
theorem evProb_eq_sum [Fintype Ω] (p : PMF Ω) (W : Set Ω) [DecidablePred (· ∈ W)] :
    evProb p W = ∑ ω, if ω ∈ W then (p ω).toReal else 0 := by
  unfold evProb
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- Nonnegativity of `evProb`. -/
theorem evProb_nonneg [Fintype Ω] (p : PMF Ω) (W : Set Ω) : 0 ≤ evProb p W := by
  rw [evProb_eq_toOuterMeasure]; exact ENNReal.toReal_nonneg

/-- Upper bound `evProb p W ≤ 1`. -/
theorem evProb_le_one [Fintype Ω] (p : PMF Ω) (W : Set Ω) : evProb p W ≤ 1 := by
  rw [evProb_eq_toOuterMeasure]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using Cslib.Probability.PMF.toOuterMeasure_le_one p W)

/-- Probability of the whole space is `1`. -/
theorem evProb_univ [Fintype Ω] (p : PMF Ω) : evProb p Set.univ = 1 := by
  classical
  rw [evProb_eq_sum]
  simp [Cslib.Probability.PMF.sum_toReal]

/-- Probability of the empty event is `0`. -/
theorem evProb_empty [Fintype Ω] (p : PMF Ω) : evProb p ∅ = 0 := by
  classical
  rw [evProb_eq_sum]
  simp

/-- Monotonicity of `evProb` with respect to set inclusion. -/
theorem evProb_mono [Fintype Ω] (p : PMF Ω) {W₁ W₂ : Set Ω} (h : W₁ ⊆ W₂) :
    evProb p W₁ ≤ evProb p W₂ := by
  classical
  rw [evProb_eq_sum, evProb_eq_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h h₁) h₂
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Additivity of `evProb` on disjoint events. -/
theorem evProb_union_of_disjoint [Fintype Ω] (p : PMF Ω) {W₁ W₂ : Set Ω}
    (h : Disjoint W₁ W₂) : evProb p (W₁ ∪ W₂) = evProb p W₁ + evProb p W₂ := by
  classical
  rw [evProb_eq_sum, evProb_eq_sum, evProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h₁ : ω ∈ W₁
  · have h₂ : ω ∉ W₂ := Set.disjoint_left.mp h h₁
    simp [h₁, h₂]
  · by_cases h₂ : ω ∈ W₂ <;> simp [h₁, h₂]

/-- Finite subadditivity of `evProb`. -/
theorem evProb_union_le [Fintype Ω] (p : PMF Ω) (W₁ W₂ : Set Ω) :
    evProb p (W₁ ∪ W₂) ≤ evProb p W₁ + evProb p W₂ := by
  classical
  rw [evProb_eq_sum, evProb_eq_sum, evProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h₁ : ω ∈ W₁ <;> by_cases h₂ : ω ∈ W₂ <;> simp [h₁, h₂, ENNReal.toReal_nonneg]

/-- Complement rule for `evProb`. -/
theorem evProb_compl [Fintype Ω] (p : PMF Ω) (W : Set Ω) :
    evProb p Wᶜ = 1 - evProb p W := by
  have h := evProb_union_of_disjoint p (disjoint_compl_right (a := W))
  rw [Set.union_compl_self, evProb_univ] at h
  linarith

/-- Lower bound for set difference probability. -/
theorem evProb_diff_ge [Fintype Ω] (p : PMF Ω) (A B : Set Ω) :
    evProb p A - evProb p B ≤ evProb p (A \ B) := by
  have hsub : A ⊆ (A \ B) ∪ B := fun ω h => by
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl ⟨h, hb⟩
  linarith [evProb_mono p hsub, evProb_union_le p (A \ B) B]

/-- Finite union bound for `evProb`. -/
theorem evProb_biUnion_le [Fintype Ω] {ι : Type*} (p : PMF Ω) (s : Finset ι) (A : ι → Set Ω) :
    evProb p (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, evProb p (A i) := by
  classical
  rw [evProb_eq_sum]
  simp_rw [evProb_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ ⋃ i ∈ s, A i
  · rw [ite_eq_left h]
    obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.mp h
    have hle := Finset.single_le_sum (f := fun j => if ω ∈ A j then (p ω).toReal else 0)
      (fun j _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]) hi
    simpa [hωi] using hle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]

/-- Strict positivity characterization of `evProb`. -/
theorem evProb_pos_iff [Fintype Ω] (p : PMF Ω) (W : Set Ω) :
    0 < evProb p W ↔ ∃ ω ∈ W, ω ∈ p.support := by
  rw [evProb_eq_toOuterMeasure]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff p W

/-- Probability of a singleton equals the point mass. -/
theorem evProb_singleton [Fintype Ω] (p : PMF Ω) (ω : Ω) : evProb p {ω} = (p ω).toReal := by
  classical
  rw [evProb_eq_sum, Finset.sum_eq_single ω]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Event probability under `PMF.filter` equals `evProbCond`. -/
theorem evProb_filter_apply [Fintype Ω] (p : PMF Ω) (W : Set Ω)
    (hW : ∃ ω ∈ W, ω ∈ p.support) (A : Set Ω) :
    evProb (p.filter W hW) A = evProbCond p A W := by
  classical
  rw [evProb_eq_sum, evProbCond, evProb_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hωW : ω ∈ W
  · simp only [hA, hωW, Set.mem_inter_iff, and_self, ↓reduceIte,
      Cslib.Probability.PMF.filter_apply_toReal, evProb_eq_toOuterMeasure, div_eq_mul_inv]
  · simp only [hA, hωW, Set.mem_inter_iff, and_false, ↓reduceIte,
      Cslib.Probability.PMF.filter_apply_toReal, zero_div]
  · simp [hA]
  · simp [hA]

/-- Pushforward event probability under `PMF.map`. -/
theorem evProb_map [Fintype Ω] [Fintype α] (p : PMF Ω) (f : Ω → α) (A : Set α) :
    evProb (p.map f) A = evProb p (f ⁻¹' A) := by
  rw [evProb_eq_toOuterMeasure, evProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]

/-- Nonnegativity of `evProbCond`. -/
theorem evProbCond_nonneg [Fintype Ω] (p : PMF Ω) (A W : Set Ω) : 0 ≤ evProbCond p A W :=
  div_nonneg (evProb_nonneg p _) (evProb_nonneg p _)

/-- Upper bound `evProbCond p A W ≤ 1`. -/
theorem evProbCond_le_one [Fintype Ω] (p : PMF Ω) (A W : Set Ω) : evProbCond p A W ≤ 1 := by
  unfold evProbCond
  by_cases hW : evProb p W = 0
  · simp [hW]
  · exact (div_le_one (lt_of_le_of_ne (evProb_nonneg p W) (Ne.symm hW))).mpr
      (evProb_mono p Set.inter_subset_right)

/-- Subadditivity of `evProbCond`. -/
theorem evProbCond_union_le [Fintype Ω] (p : PMF Ω) (A B W : Set Ω) :
    evProbCond p (A ∪ B) W ≤ evProbCond p A W + evProbCond p B W := by
  unfold evProbCond
  rw [Set.union_inter_distrib_right, ← add_div]
  exact div_le_div_of_nonneg_right (evProb_union_le p (A ∩ W) (B ∩ W)) (evProb_nonneg p W)

/-- Conditional complement identity when `0 < evProb p W`. -/
theorem evProbCond_compl [Fintype Ω] (p : PMF Ω) (A W : Set Ω) (hW : 0 < evProb p W) :
    evProbCond p Aᶜ W = 1 - evProbCond p A W := by
  unfold evProbCond
  have hpart : evProb p (A ∩ W) + evProb p (Aᶜ ∩ W) = evProb p W := by
    rw [← evProb_union_of_disjoint p
      (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left),
      ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have h1 : evProb p (Aᶜ ∩ W) = evProb p W - evProb p (A ∩ W) := by linarith
  rw [h1, sub_div, div_self hW.ne']

/-- Expansion of `probEq` as a finite sum. -/
theorem probEq_eq_sum [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) [DecidableEq α] :
    probEq p φ a = ∑ ω, if φ ω = a then (p ω).toReal else 0 := by
  classical
  rw [probEq, evProb_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by simp only [Set.mem_ofPred_eq]

/-- Nonnegativity of `probEq`. -/
theorem probEq_nonneg [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) : 0 ≤ probEq p φ a :=
  evProb_nonneg p _

/-- Upper bound `probEq p φ a ≤ 1`. -/
theorem probEq_le_one [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) : probEq p φ a ≤ 1 :=
  evProb_le_one p _

/-- `probEq` for the identity map is the point mass. -/
theorem probEq_id [Fintype Ω] (p : PMF Ω) (ω : Ω) : probEq p id ω = (p ω).toReal := by
  simpa [probEq] using evProb_singleton p ω

/-- Pushforward rule for `probEq`. -/
theorem probEq_map [Fintype Ω] [Fintype β] (p : PMF Ω) (f : Ω → β) (φ : β → α) (a : α) :
    probEq (p.map f) φ a = probEq p (φ ∘ f) a := by
  simpa [probEq, Set.preimage] using evProb_map p f {b | φ b = a}

/-- Invariance of `probEq` under post-composition by an equivalence. -/
theorem probEq_comp_equiv [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (e : α ≃ β) (a : α) :
    probEq p (e ∘ φ) (e a) = probEq p φ a := by
  unfold probEq
  congr 1
  ext ω
  exact e.apply_eq_iff_eq

/-- Expansion of `probEqOn` as a finite sum. -/
theorem probEqOn_eq_sum [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α)
    [DecidablePred (· ∈ W)] [DecidableEq α] :
    probEqOn p W φ a = ∑ ω, if ω ∈ W ∧ φ ω = a then (p ω).toReal else 0 := by
  classical
  rw [probEqOn, evProb_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by simp only [Set.mem_ofPred_eq]

/-- Nonnegativity of `probEqOn`. -/
theorem probEqOn_nonneg [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α) :
    0 ≤ probEqOn p W φ a :=
  evProb_nonneg p _

/-- Restricting to an event `W` does not increase `probEq`. -/
theorem probEqOn_le_probEq [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α) :
    probEqOn p W φ a ≤ probEq p φ a :=
  evProb_mono p fun _ h => h.2

/-- `probEqOn` over `Set.univ` reduces to `probEq`. -/
theorem probEqOn_univ [Fintype Ω] (p : PMF Ω) (φ : Ω → α) (a : α) :
    probEqOn p Set.univ φ a = probEq p φ a := by
  simp [probEqOn, probEq]

/-- `probEqOn` is bounded above by the event probability `evProb p W`. -/
theorem probEqOn_le_evProb [Fintype Ω] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) (a : α) :
    probEqOn p W φ a ≤ evProb p W :=
  evProb_mono p fun _ h => h.1

/-- Additivity of `probEqOn` over disjoint events. -/
theorem probEqOn_union_of_disjoint [Fintype Ω] (p : PMF Ω) {W₁ W₂ : Set Ω}
    (hdisj : Disjoint W₁ W₂) (φ : Ω → α) (a : α) :
    probEqOn p (W₁ ∪ W₂) φ a = probEqOn p W₁ φ a + probEqOn p W₂ φ a := by
  unfold probEqOn
  rw [show {ω | ω ∈ W₁ ∪ W₂ ∧ φ ω = a} =
      {ω | ω ∈ W₁ ∧ φ ω = a} ∪ {ω | ω ∈ W₂ ∧ φ ω = a} by ext ω; simp [and_or_right]]
  exact evProb_union_of_disjoint p (hdisj.mono (fun _ h => h.1) (fun _ h => h.1))

/-- `probEqOn` under a filtered `PMF`. -/
theorem probEqOn_filter [Fintype Ω] (p : PMF Ω) (G W : Set Ω) (hG : ∃ ω ∈ G, ω ∈ p.support)
    (φ : Ω → α) (a : α) :
    probEqOn (p.filter G hG) W φ a = probEqOn p (G ∩ W) φ a / evProb p G := by
  unfold probEqOn
  rw [evProb_filter_apply, evProbCond]
  congr 2; ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

/-- Total probability sum for `probEq`. -/
theorem sum_probEq [Fintype Ω] [Fintype α] (p : PMF Ω) (φ : Ω → α) :
    ∑ a, probEq p φ a = 1 := by
  classical
  simp_rw [probEq_eq_sum]
  rw [Finset.sum_comm]
  simp [Cslib.Probability.PMF.sum_toReal]

/-- Total probability sum for `probEqOn`. -/
theorem sum_probEqOn [Fintype Ω] [Fintype α] (p : PMF Ω) (W : Set Ω) (φ : Ω → α) :
    ∑ a, probEqOn p W φ a = evProb p W := by
  classical
  simp_rw [probEqOn_eq_sum]
  rw [Finset.sum_comm, evProb_eq_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ W <;> simp [hω]

/-- Marginalization over the first component of a pair for `probEq`. -/
theorem sum_probEq_pair [Fintype Ω] [Fintype β] (p : PMF Ω) (φ : Ω → α) (ψ : Ω → β) (a : α) :
    ∑ b, probEq p (fun ω => (ψ ω, φ ω)) (b, a) = probEq p φ a := by
  classical
  simp_rw [probEq_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : φ ω = a <;> simp [h]

/-- Marginalization over the first component of a pair for `probEqOn`. -/
theorem sum_probEqOn_pair [Fintype Ω] [Fintype β] (p : PMF Ω) (W : Set Ω)
    (φ : Ω → α) (ψ : Ω → β) (a : α) :
    ∑ b, probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) = probEqOn p W φ a := by
  classical
  simp_rw [probEqOn_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hW : ω ∈ W
  · by_cases h : φ ω = a <;> simp [hW, h]
  · simp [hW]

/-- Joint probability is bounded by marginal probability. -/
theorem probEq_pair_le_snd [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    probEq p (fun ω => (ψ ω, φ ω)) (b, a) ≤ probEq p φ a :=
  evProb_mono p fun _ h => congrArg Prod.snd h

/-- Joint probability on `W` is bounded by marginal probability on `W`. -/
theorem probEqOn_pair_le_snd [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) :
    probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) ≤ probEqOn p W φ a :=
  evProb_mono p fun _ h => ⟨h.1, congrArg Prod.snd h.2⟩

/-- Chain rule `Pr[φ = a] * Pr[ψ = b | φ = a] = Pr[ψ = b, φ = a]`. -/
theorem probEq_mul_condProbEq [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    probEq p φ a * condProbEq p ψ φ b a = probEq p (fun ω => (ψ ω, φ ω)) (b, a) := by
  unfold condProbEq
  by_cases h : probEq p φ a = 0
  · have h0 : probEq p (fun ω => (ψ ω, φ ω)) (b, a) = 0 :=
      le_antisymm (h ▸ probEq_pair_le_snd p ψ φ b a) (probEq_nonneg p _ _)
    simp [h, h0]
  · exact mul_div_cancel₀ _ h

/-- Chain rule on an event `W`. -/
theorem probEqOn_mul_condProbEqOn [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) :
    probEqOn p W φ a * condProbEqOn p W ψ φ b a =
      probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) := by
  unfold condProbEqOn
  by_cases h : probEqOn p W φ a = 0
  · have h0 : probEqOn p W (fun ω => (ψ ω, φ ω)) (b, a) = 0 :=
      le_antisymm (h ▸ probEqOn_pair_le_snd p W ψ φ b a) (probEqOn_nonneg p _ _ _)
    simp [h, h0]
  · exact mul_div_cancel₀ _ h

/-- Nonnegativity of `condProbEq`. -/
theorem condProbEq_nonneg [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    0 ≤ condProbEq p ψ φ b a :=
  div_nonneg (probEq_nonneg p _ _) (probEq_nonneg p _ _)

/-- Upper bound `condProbEq ≤ 1`. -/
theorem condProbEq_le_one [Fintype Ω] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    condProbEq p ψ φ b a ≤ 1 := by
  unfold condProbEq
  by_cases h : probEq p φ a = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (probEq_nonneg p _ _) (Ne.symm h))).mpr
      (probEq_pair_le_snd p ψ φ b a)

/-- Nonnegativity of `condProbEqOn`. -/
theorem condProbEqOn_nonneg [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) : 0 ≤ condProbEqOn p W ψ φ b a :=
  div_nonneg (probEqOn_nonneg p _ _ _) (probEqOn_nonneg p _ _ _)

/-- Upper bound `condProbEqOn ≤ 1`. -/
theorem condProbEqOn_le_one [Fintype Ω] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    (b : β) (a : α) : condProbEqOn p W ψ φ b a ≤ 1 := by
  unfold condProbEqOn
  by_cases h : probEqOn p W φ a = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (probEqOn_nonneg p W φ a) (Ne.symm h))).mpr
      (probEqOn_pair_le_snd p W ψ φ b a)

/-- Conditional probabilities sum to `1` when the conditioning event has positive probability. -/
theorem sum_condProbEq [Fintype Ω] [Fintype β] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α) {a : α}
    (ha : 0 < probEq p φ a) :
    ∑ b, condProbEq p ψ φ b a = 1 := by
  unfold condProbEq
  rw [← Finset.sum_div, sum_probEq_pair, div_self ha.ne']

/-- Conditional probabilities always sum to at most `1`. -/
theorem sum_condProbEq_le_one [Fintype Ω] [Fintype β] (p : PMF Ω) (ψ : Ω → β) (φ : Ω → α)
    (a : α) : ∑ b, condProbEq p ψ φ b a ≤ 1 := by
  by_cases ha : probEq p φ a = 0
  · simp [condProbEq, ha]
  · exact (sum_condProbEq p ψ φ (lt_of_le_of_ne (probEq_nonneg p _ _) (Ne.symm ha))).le

/-- Conditional probabilities on `W` sum to `1` when `probEqOn p W φ a > 0`. -/
theorem sum_condProbEqOn [Fintype Ω] [Fintype β] (p : PMF Ω) (W : Set Ω) (ψ : Ω → β) (φ : Ω → α)
    {a : α} (ha : 0 < probEqOn p W φ a) :
    ∑ b, condProbEqOn p W ψ φ b a = 1 := by
  unfold condProbEqOn
  rw [← Finset.sum_div, sum_probEqOn_pair, div_self ha.ne']

/-- Pushforward rule for `condProbEq`. -/
theorem condProbEq_map [Fintype Ω] [Fintype γ] (p : PMF Ω) (f : Ω → γ) (ψ : γ → β) (φ : γ → α)
    (b : β) (a : α) :
    condProbEq (p.map f) ψ φ b a = condProbEq p (ψ ∘ f) (φ ∘ f) b a := by
  simp only [condProbEq, probEq_map, Function.comp_def]

/-- `probEq` under a filtered `PMF`. -/
theorem probEq_filter [Fintype Ω] (p : PMF Ω) (W : Set Ω) (hW : ∃ ω ∈ W, ω ∈ p.support)
    (φ : Ω → α) (a : α) :
    probEq (p.filter W hW) φ a = probEqOn p W φ a / evProb p W := by
  simpa [probEq, probEqOn, evProbCond, Set.inter_comm, Set.ofPred_and] using
    evProb_filter_apply p W hW {ω | φ ω = a}

/-- `condProbEq` under a filtered `PMF` equals `condProbEqOn`. -/
theorem condProbEq_filter [Fintype Ω] (p : PMF Ω) (W : Set Ω) (hW : ∃ ω ∈ W, ω ∈ p.support)
    (ψ : Ω → β) (φ : Ω → α) (b : β) (a : α) :
    condProbEq (p.filter W hW) ψ φ b a = condProbEqOn p W ψ φ b a := by
  have hpos : 0 < evProb p W := (evProb_pos_iff p W).mpr hW
  unfold condProbEq condProbEqOn
  rw [probEq_filter, probEq_filter, div_div_div_cancel_right₀ hpos.ne']

/-- Nonnegativity of `expect`. -/
theorem expect_nonneg [Fintype Ω] (p : PMF Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) :
    0 ≤ expect p g :=
  Finset.sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hg ω)

/-- Monotonicity of `expect`. -/
theorem expect_mono [Fintype Ω] (p : PMF Ω) {g₁ g₂ : Ω → ℝ} (h : ∀ ω, g₁ ω ≤ g₂ ω) :
    expect p g₁ ≤ expect p g₂ :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

/-- Constant expectation. -/
theorem expect_const [Fintype Ω] (p : PMF Ω) (c : ℝ) : expect p (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal p, one_mul]

/-- Linearity (addition) of `expect`. -/
theorem expect_add [Fintype Ω] (p : PMF Ω) (g₁ g₂ : Ω → ℝ) :
    expect p (fun ω => g₁ ω + g₂ ω) = expect p g₁ + expect p g₂ := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Linearity (scalar multiplication) of `expect`. -/
theorem expect_mul_left [Fintype Ω] (p : PMF Ω) (c : ℝ) (g : Ω → ℝ) :
    expect p (fun ω => c * g ω) = c * expect p g := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Expectation under `PMF.map`. -/
theorem expect_map [Fintype Ω] [Fintype α] (p : PMF Ω) (f : Ω → α) (g : α → ℝ) :
    expect (p.map f) g = expect p (g ∘ f) := by
  classical
  unfold expect
  simp_rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · simp
  · intro a _ ha; simp [ha]
  · simp

/-- Nonnegativity of `expectCond`. -/
theorem expectCond_nonneg [Fintype Ω] (p : PMF Ω) (W : Set Ω) {g : Ω → ℝ}
    (hg : ∀ ω ∈ W, 0 ≤ g ω) : 0 ≤ expectCond p W g := by
  classical
  unfold expectCond
  refine div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (evProb_nonneg p W)
  split_ifs with h
  · exact mul_nonneg ENNReal.toReal_nonneg (hg ω h)
  · exact le_rfl

/-- Monotonicity of `expectCond`. -/
theorem expectCond_mono [Fintype Ω] (p : PMF Ω) (W : Set Ω) {g₁ g₂ : Ω → ℝ}
    (h : ∀ ω ∈ W, g₁ ω ≤ g₂ ω) : expectCond p W g₁ ≤ expectCond p W g₂ := by
  classical
  unfold expectCond
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (evProb_nonneg p W)
  split_ifs with hω
  · exact mul_le_mul_of_nonneg_left (h ω hω) ENNReal.toReal_nonneg
  · exact le_rfl

/-- `expectCond` over `Set.univ` reduces to `expect`. -/
theorem expectCond_univ [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ) :
    expectCond p Set.univ g = expect p g := by
  classical
  simp [expectCond, expect, evProb_univ]

/-- Expectation under `PMF.filter` equals `expectCond`. -/
theorem expectCond_filter [Fintype Ω] (p : PMF Ω) (W : Set Ω) (hW : ∃ ω ∈ W, ω ∈ p.support)
    (g : Ω → ℝ) :
    expect (p.filter W hW) g = expectCond p W g := by
  classical
  unfold expect expectCond
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ W
  · rw [ite_eq_left hω, Cslib.Probability.PMF.filter_apply_toReal, ite_eq_left hω,
      evProb_eq_toOuterMeasure]
    ring
  · rw [ite_eq_right hω, Cslib.Probability.PMF.filter_apply_toReal, ite_eq_right hω]
    simp

/-- Conditioning a nonnegative expectation on a sub-event scales it by at most `1 / Pr[W₂|W₁]`. -/
theorem expectCond_mono_event [Fintype Ω] (p : PMF Ω) {W₁ W₂ : Set Ω} {g : Ω → ℝ}
    (hg : ∀ ω ∈ W₁, 0 ≤ g ω) (hW : 0 < evProb p (W₁ ∩ W₂)) :
    expectCond p (W₁ ∩ W₂) g ≤ expectCond p W₁ g / evProbCond p W₂ W₁ := by
  classical
  have hW₁ : 0 < evProb p W₁ :=
    lt_of_lt_of_le hW (evProb_mono p Set.inter_subset_left)
  unfold expectCond evProbCond
  rw [Set.inter_comm W₂ W₁, div_div_div_cancel_right₀ hW₁.ne']
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) hW.le
  by_cases h₁ : ω ∈ W₁
  · by_cases h₂ : ω ∈ W₂
    · simp [h₁, h₂]
    · simp [h₁, h₂, mul_nonneg ENNReal.toReal_nonneg (hg ω h₁)]
  · simp [h₁]

/-- Conditioning a nonnegative expectation on `W` increases it by at most `Pr[W]⁻¹`. -/
theorem expectCond_le_inv_mul_expect [Fintype Ω] (p : PMF Ω) (W : Set Ω) {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hW : 0 < evProb p W) :
    expectCond p W g ≤ (evProb p W)⁻¹ * expect p g := by
  have h := expectCond_mono_event p (W₁ := Set.univ) (W₂ := W) (fun ω _ => hg ω) (by simpa)
  simpa [expectCond_univ, evProbCond, evProb_univ, div_eq_inv_mul] using h

/-- Jensen's inequality for `x ↦ x⁻¹` on a finite probability space. -/
theorem inv_expect_le_expect_inv [Fintype Ω] (p : PMF Ω) {g : Ω → ℝ}
    (hg : ∀ ω ∈ p.support, 0 < g ω) :
    (expect p g)⁻¹ ≤ expect p (fun ω => (g ω)⁻¹) := by
  classical
  have hEpos : 0 < expect p g := by
    unfold expect
    obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
    have hterm : 0 < (p ω₀).toReal * g ω₀ :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff p ω₀).mp hω₀) (p.apply_ne_top ω₀))
        (hg ω₀ hω₀)
    refine lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun ω => (p ω).toReal * g ω) (fun ω _ => ?_) (Finset.mem_univ ω₀))
    by_cases hω : ω ∈ p.support
    · exact mul_nonneg ENNReal.toReal_nonneg (hg ω hω).le
    · simp [(PMF.apply_eq_zero_iff p ω).mpr hω]
  rw [inv_le_iff_one_le_mul₀ hEpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt ((p ω).toReal * g ω))
    (fun ω => Real.sqrt ((p ω).toReal * (g ω)⁻¹))
  have hlhs : ∑ ω, Real.sqrt ((p ω).toReal * g ω) * Real.sqrt ((p ω).toReal * (g ω)⁻¹) = 1 := by
    rw [← Cslib.Probability.PMF.sum_toReal p]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ p.support
    · have hgω : 0 < g ω := hg ω hω
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg hgω.le),
        show (p ω).toReal * g ω * ((p ω).toReal * (g ω)⁻¹) = (p ω).toReal ^ 2 by
          field_simp [hgω.ne'],
        Real.sqrt_sq ENNReal.toReal_nonneg]
    · simp [(PMF.apply_eq_zero_iff p ω).mpr hω]
  have hrhs1 : ∑ ω, Real.sqrt ((p ω).toReal * g ω) ^ 2 = expect p g := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ p.support
    · exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hg ω hω).le)
    · simp [(PMF.apply_eq_zero_iff p ω).mpr hω]
  have hrhs2 : ∑ ω, Real.sqrt ((p ω).toReal * (g ω)⁻¹) ^ 2 = expect p (fun ω => (g ω)⁻¹) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ p.support
    · exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hg ω hω).le))
    · simp [(PMF.apply_eq_zero_iff p ω).mpr hω]
  rw [hlhs, hrhs1, hrhs2, one_pow, mul_comm] at hcs
  exact hcs

/-- Conditional Jensen's inequality for `x ↦ x⁻¹`. -/
theorem inv_expectCond_le_expectCond_inv [Fintype Ω] (p : PMF Ω) (W : Set Ω)
    (hW : 0 < evProb p W) {g : Ω → ℝ} (hg : ∀ ω ∈ W, ω ∈ p.support → 0 < g ω) :
    (expectCond p W g)⁻¹ ≤ expectCond p W (fun ω => (g ω)⁻¹) := by
  classical
  have hW' : ∃ ω ∈ W, ω ∈ p.support := (evProb_pos_iff p W).mp hW
  rw [← expectCond_filter p W hW', ← expectCond_filter p W hW']
  refine inv_expect_le_expect_inv (p.filter W hW') fun ω hω => ?_
  have hne0 : ((p.filter W hW') ω).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hω) (PMF.apply_ne_top _ _)).ne'
  rw [Cslib.Probability.PMF.filter_apply_toReal] at hne0
  have hωW : ω ∈ W := by
    by_contra hnot
    simp [hnot] at hne0
  have hωsupp : ω ∈ p.support := by
    rw [PMF.mem_support_iff]
    intro hp0
    simp [hωW, hp0] at hne0
  exact hg ω hωW hωsupp

/-- Markov's inequality for nonnegative real functions on finite `PMF`s. -/
theorem evProb_ge_le_expect_div [Fintype Ω] (p : PMF Ω) {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) {t : ℝ} (ht : 0 < t) :
    evProb p {ω | t ≤ g ω} ≤ expect p g / t := by
  classical
  rw [le_div_iff₀ ht, evProb_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : t ≤ g ω
  · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hg ω)

/-- Conditional Markov's inequality on an event `W` of positive probability. -/
theorem evProbCond_ge_le_expectCond_div [Fintype Ω] (p : PMF Ω) (W : Set Ω)
    (hW : 0 < evProb p W) {g : Ω → ℝ} (hg : ∀ ω ∈ W, 0 ≤ g ω) {t : ℝ} (ht : 0 < t) :
    evProbCond p {ω | t ≤ g ω} W ≤ expectCond p W g / t := by
  classical
  have hW' : ∃ ω ∈ W, ω ∈ p.support := (evProb_pos_iff p W).mp hW
  rw [← evProb_filter_apply p W hW', ← expectCond_filter p W hW']
  rw [le_div_iff₀ ht, evProb_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ W
  · by_cases h : t ≤ g ω
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (hg ω hω)
  · simp [hω]

end DiscreteProb

/-! ### XOR functions, product distributions, and divergences -/

section BasicDefs

variable {X Y : Type*}

/-- The $n$-fold XOR function $f^{\oplus n} : X^n \times Y^n \to \mathrm{Bool}$. -/
def xorFun (f : X → Y → Bool) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : Bool :=
  Fin.foldl n (fun acc i => xor acc (f (x i) (y i))) false

/-- Product distribution $\mu^n$ on $(X^n) \times (Y^n)$ from $\mu$ on $X \times Y$. -/
noncomputable def prodDist (μ : PMF (X × Y)) (n : ℕ) : PMF ((Fin n → X) × (Fin n → Y)) :=
  (Cslib.Probability.PMF.iid μ n).map fun v => (fun i => (v i).1, fun i => (v i).2)

/-- Point mass of `prodDist μ n` factors across coordinates. -/
theorem prodDist_apply (μ : PMF (X × Y)) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    prodDist μ n (x, y) = ∏ i : Fin n, μ (x i, y i) := by
  classical
  unfold prodDist
  rw [PMF.map_apply, tsum_eq_single (fun i => (x i, y i))]
  · simp [Cslib.Probability.PMF.iid_apply]
  · intro v hv
    have hne : (x, y) ≠ (fun i => (v i).1, fun i => (v i).2) := fun heq => hv <| by
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst heq) i).symm
        (congrFun (congrArg Prod.snd heq) i).symm
    simp [hne]

/-- Real-valued point mass of `prodDist μ n`. -/
theorem prodDist_apply_toReal (μ : PMF (X × Y)) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (prodDist μ n (x, y)).toReal = ∏ i : Fin n, (μ (x i, y i)).toReal := by
  rw [prodDist_apply, ENNReal.toReal_prod]

/-- The 0-fold XOR function is identically `false`. -/
theorem xorFun_zero (f : X → Y → Bool) (x : Fin 0 → X) (y : Fin 0 → Y) :
    xorFun f 0 x y = false :=
  Fin.foldl_zero _ _

/-- Recursive splitting of `xorFun` at the last coordinate. -/
theorem xorFun_succ_last (f : X → Y → Bool) (n : ℕ) (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) :
    xorFun f (n + 1) x y =
      xor (xorFun f n (fun i => x i.castSucc) (fun i => y i.castSucc))
        (f (x (Fin.last n)) (y (Fin.last n))) :=
  Fin.foldl_succ_last (fun acc i => xor acc (f (x i) (y i))) false

/-- The 1-fold XOR function evaluates `f` at coordinate `0`. -/
theorem xorFun_one (f : X → Y → Bool) (x : Fin 1 → X) (y : Fin 1 → Y) :
    xorFun f 1 x y = f (x 0) (y 0) := by
  have h := xorFun_succ_last f 0 x y
  rw [xorFun_zero, Bool.false_xor] at h
  exact h

/-- $\chi^2$-divergence $\mathbf{D}_{\chi^2}(P \| Q) = \sum_x P(x)^2 / Q(x) - 1$. -/
noncomputable def chiSqDiv [Fintype X] (P Q : PMF X) : ℝ :=
  (∑ x, (P x).toReal ^ 2 / (Q x).toReal) - 1

/-- Base-2 KL-divergence $\mathbf{D}_{\mathrm{KL}}(P \| Q) = \sum_x P(x) \log_2(P(x) / Q(x))$. -/
noncomputable def klDivBase2 [Fintype X] (P Q : PMF X) : ℝ :=
  ∑ x, (P x).toReal * Real.logb 2 ((P x).toReal / (Q x).toReal)

/-- Proposition `prop_xor` (`notations.tex:50-53`): for independent binary random variables
`R₁, R₂` with `Pr[R₁ = false] = 1/2 + σ₁/2` and `Pr[R₂ = false] = 1/2 + σ₂/2`,
`Pr[xor R₁ R₂ = false] = 1/2 + σ₁ * σ₂ / 2`. -/
theorem prop_xor {Ω : Type*} [Fintype Ω] (p : PMF Ω) (R₁ R₂ : Ω → Bool) {σ₁ σ₂ : ℝ}
    (hindep : ∀ b₁ b₂ : Bool,
      probEq p (fun ω => (R₁ ω, R₂ ω)) (b₁, b₂) = probEq p R₁ b₁ * probEq p R₂ b₂)
    (h₁ : probEq p R₁ false = 1 / 2 + σ₁ / 2)
    (h₂ : probEq p R₂ false = 1 / 2 + σ₂ / 2) :
    probEq p (fun ω => xor (R₁ ω) (R₂ ω)) false = 1 / 2 + σ₁ * σ₂ / 2 := by
  have hsum1 : probEq p R₁ false + probEq p R₁ true = 1 := by
    have := sum_probEq p R₁; simpa [Fintype.sum_bool, add_comm] using this
  have hsum2 : probEq p R₂ false + probEq p R₂ true = 1 := by
    have := sum_probEq p R₂; simpa [Fintype.sum_bool, add_comm] using this
  have h₁t : probEq p R₁ true = 1 / 2 - σ₁ / 2 := by linarith
  have h₂t : probEq p R₂ true = 1 / 2 - σ₂ / 2 := by linarith
  have hset : {ω | xor (R₁ ω) (R₂ ω) = false} =
      {ω | (R₁ ω, R₂ ω) = (false, false)} ∪ {ω | (R₁ ω, R₂ ω) = (true, true)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.mk.injEq]
    cases R₁ ω <;> cases R₂ ω <;> simp
  have hdisj : Disjoint {ω | (R₁ ω, R₂ ω) = (false, false)}
      {ω | (R₁ ω, R₂ ω) = (true, true)} := by
    rw [Set.disjoint_left]
    intro ω hA hB
    simp_all
  unfold probEq
  rw [hset, evProb_union_of_disjoint p hdisj]
  change probEq p (fun ω => (R₁ ω, R₂ ω)) (false, false) +
    probEq p (fun ω => (R₁ ω, R₂ ω)) (true, true) = _
  rw [hindep false false, hindep true true, h₁, h₂, h₁t, h₂t]
  ring

end BasicDefs

end Papers.arxiv_2208_11152
