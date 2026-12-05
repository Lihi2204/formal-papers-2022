module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumukha Udupa, Abhishek N. Kulkarni, Shuo
   Han, Nandi O. Leslie, Charles A. Kamhoua, Jie Fu, "Synthesizing Attack-Aware Control and
   Active Sensing Strategies under Reactive Sensor Attacks", arXiv:2204.01584 (v2),
   https://arxiv.org/abs/2204.01584, DOI: https://doi.org/10.1109/LCSYS.2022.3187313. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01584.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Belief Invariant and Strategy Reduction from the Augmented Game

Formalization of Lemma 1 and Theorem 1 from Section III of *Synthesizing Attack-Aware Control and
Active Sensing Strategies under Reactive Sensor Attacks* (`arXiv:2204.01584v2`).

## Main declarations

- `Papers.«arxiv-2204.01584».StochasticSensorGame.AugStepRel`, `AugReachable`,
  `IsConsistentAugState`: reachability graph and belief-consistency invariant in `𝒢`.
- `Papers.«arxiv-2204.01584».StochasticSensorGame.reachable_mem_belief` (**Lemma 1**),
  `reachable_mem_belief_of_isSensorInduced`, `reachable_qN_goal_inter_nonempty`: under jamming
  observations, every reachable `(s, B) ∈ Q₁` satisfies `s ∈ B`, every reachable `(s, B', a, σ)`
  satisfies `Post_G(s, a) ⊆ B'`, and `Post_G(s, a) ∩ F ≠ ∅` implies `B' ∩ F ≠ ∅`.
- `Papers.«arxiv-2204.01584».StochasticSensorGame.isAugASWWith_iff_of_same_support`,
  `isAugASWWith_naturePMFWithEps_iff`: support-invariance of almost-sure winning for memoryless
  belief-based strategies in `𝒢` (including `naturePMFWithEps ε` for `ε ∈ (0, 1)`).
- `Papers.«arxiv-2204.01584».StochasticSensorGame.asw_belief_strategy_imp_asw_in_game`
  (**Theorem 1**), `asw_belief_strategy_eps_imp_asw_in_game`: every memoryless belief-based
  almost-sure winning strategy from `q₀` in `𝒢` lifts via `ofBeliefStrategy` to an
  observation-based almost-sure winning strategy in `G`.

## Source correspondence

Corresponds to `main_lcss_2022_revision.tex` (`arXiv:2204.01584v2`):
- Section III, Lemma 1 (`\label{lma:containment}`) and following remark.
- Section III, Theorem 1 (`\label{thm:belief-based-asw}`).

See `README.md#formalization-notes` for Case 3 normalization of Nature's kernel in Definition 2.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2204_01584

namespace StochasticSensorGame

section Lemma1

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

/-- One-step positive-probability transition relation of the augmented game `𝒢`. -/
inductive AugStepRel [Fintype S] [DecidableEq S] : AugState G → AugState G → Prop
  /-- P1 chooses `(a, σ) ∈ A × Σ`, deterministically reaching `(s, Post_G(B, a), a, σ) ∈ Q_N`. -/
  | p1 (s : S) (B : Finset S) (a : A) (σ : G.SenseAct) :
      AugStepRel (.q1 s B) (.qN s (G.postBelief B a) a σ)
  /-- Nature transitions from `(s, B', a, σ) ∈ Q_N` to any support successor of `naturePMF`. -/
  | nature (s : S) (B' : Finset S) (a : A) (σ : G.SenseAct) (q' : AugState G)
      (h : G.naturePMF s B' a σ q' ≠ 0) :
      AugStepRel (.qN s B' a σ) q'
  /-- P2 chooses an attack `β ∈ ℬ`, updating P1's belief to `B' ∩ Obs(s', σ, β)`. -/
  | p2 (s' : S) (B' : Finset S) (σ : G.SenseAct) (β : G.P2Act) :
      AugStepRel (.q2 s' B' σ) (.q1 s' (B' ∩ G.obs s' σ.1 β.1))
  /-- Absorbing self-loop at `q_F`. -/
  | qF : AugStepRel .qF .qF

/-- Reflexive-transitive reachability relation in the augmented game `𝒢`. -/
def AugReachable [Fintype S] [DecidableEq S] : AugState G → AugState G → Prop :=
  Relation.ReflTransGen G.AugStepRel

/-- Definitional unfolding of `AugReachable`. -/
lemma AugReachable_def [Fintype S] [DecidableEq S] :
    G.AugReachable = Relation.ReflTransGen G.AugStepRel := rfl

/-- Belief-consistency invariant across the four components of `AugState G`. -/
def IsConsistentAugState [Fintype S] : AugState G → Prop
  | .q1 s B => s ∈ B
  | .qN s B' a _ => G.postState s a ⊆ B'
  | .q2 s' B' _ => s' ∈ B'
  | .qF => True

private lemma naturePMF_eq [DecidableEq S] (s : S) (B' : Finset S) (a : A) (σ : G.SenseAct) :
    G.naturePMF s B' a σ = (G.P s a).map fun s' ↦ if s' ∈ G.goal then .qF else .q2 s' B' σ := rfl

/-- Every support successor of `naturePMF s B' a σ` is either `q_F` (when `Post_G(s, a) ∩ F ≠ ∅`)
or `(s', B', σ)` for some `s' ∈ Post_G(s, a) \ F`. -/
lemma eq_qF_or_q2_of_naturePMF_ne_zero [Fintype S] [DecidableEq S]
    {s : S} {B' : Finset S} {a : A} {σ : G.SenseAct} {q' : AugState G}
    (hq' : G.naturePMF s B' a σ q' ≠ 0) :
    (q' = .qF ∧ (G.postState s a ∩ G.goal).Nonempty) ∨
      ∃ s' ∈ G.postState s a, s' ∉ G.goal ∧ q' = .q2 s' B' σ := by
  have hmem : q' ∈ (G.naturePMF s B' a σ).support := (PMF.mem_support_iff _ _).2 hq'
  rw [G.naturePMF_eq, PMF.support_map] at hmem; rcases hmem with ⟨s', hs', hEq⟩; dsimp only at hEq
  have hpost : s' ∈ G.postState s a := (G.mem_postState_iff_mem_support s s' a).2 hs'
  by_cases hgoal : s' ∈ G.goal
  · rw [ite_eq_left hgoal] at hEq
    exact Or.inl ⟨hEq.symm, ⟨s', Finset.mem_inter.2 ⟨hpost, hgoal⟩⟩⟩
  · rw [ite_eq_right hgoal] at hEq; exact Or.inr ⟨s', hpost, hgoal, hEq.symm⟩

/-- Under jamming observations, every step of `AugStepRel` preserves `IsConsistentAugState`. -/
lemma isConsistentAugState_of_augStepRel [Fintype S] [DecidableEq S]
    (hJam : G.IsJammingObs) {q q' : AugState G}
    (hq : G.IsConsistentAugState q) (hstep : G.AugStepRel q q') :
    G.IsConsistentAugState q' := by
  cases hstep with
  | p1 s B a σ => exact G.postState_subset_postBelief hq a
  | nature s B' a σ q' hpos =>
    rcases G.eq_qF_or_q2_of_naturePMF_ne_zero hpos with ⟨rfl, _⟩ | ⟨s', hpost, _, rfl⟩
    · trivial
    · exact hq hpost
  | p2 s' B' σ β => exact Finset.mem_inter.2 ⟨hq, hJam s' σ.1 σ.2 β.1 β.2⟩
  | qF => trivial

/-- Under jamming observations, every state reachable from `q₀ = (s₀, o₀)` in `𝒢` satisfies
`IsConsistentAugState`. -/
theorem reachable_isConsistentAugState [Fintype S] [DecidableEq S]
    (hJam : G.IsJammingObs) {q : AugState G}
    (hReach : G.AugReachable G.initialAugState q) :
    G.IsConsistentAugState q := by
  induction hReach with
  | refl => exact G.s₀_mem_o₀
  | tail _ hstep ih => exact G.isConsistentAugState_of_augStepRel hJam ih hstep

/-- Under jamming observations, every reachable P1 state `(s, B)` in `𝒢` satisfies `s ∈ B`. -/
theorem reachable_mem_belief [Fintype S] [DecidableEq S]
    (hJam : G.IsJammingObs) {s : S} {B : Finset S}
    (hReach : G.AugReachable G.initialAugState (.q1 s B)) :
    s ∈ B :=
  G.reachable_isConsistentAugState hJam hReach

/-- Under Boolean sensor-induced observations (`sensorObs`), every reachable P1 state `(s, B)` in
`𝒢` satisfies `s ∈ B`, using the jamming inclusion `obs(s, σ, ∅) ⊆ obs(s, σ, β)`. -/
theorem reachable_mem_belief_of_isSensorInduced [Fintype S] [DecidableEq S] [DecidableEq Γ]
    (hSens : G.IsSensorInduced) {s : S} {B : Finset S}
    (hReach : G.AugReachable G.initialAugState (.q1 s B)) :
    s ∈ B := by
  have hJam : G.IsJammingObs := fun t σ hσ β hβ ↦ by
    rw [hSens t σ hσ β hβ]
    exact sensorObs_empty_subset G.sensorCover t σ β (self_mem_sensorObs G.sensorCover t σ ∅)
  exact G.reachable_mem_belief hJam hReach

/-- Under jamming observations, at any reachable Nature state `(s, B', a, σ)`, if
`Post_G(s, a) ∩ F ≠ ∅`, then `B' ∩ F ≠ ∅`. -/
theorem reachable_qN_goal_inter_nonempty [Fintype S] [DecidableEq S]
    (hJam : G.IsJammingObs) {s : S} {B' : Finset S} {a : A} {σ : G.SenseAct}
    (hReach : G.AugReachable G.initialAugState (.qN s B' a σ))
    (hGoal : (G.postState s a ∩ G.goal).Nonempty) :
    (B' ∩ G.goal).Nonempty := by
  obtain ⟨s', hs'⟩ := hGoal; obtain ⟨hpost, hmem⟩ := Finset.mem_inter.1 hs'
  exact ⟨s', Finset.mem_inter.2 ⟨G.reachable_isConsistentAugState hJam hReach hpost, hmem⟩⟩

end Lemma1

section SupportInvarianceAndTheorem1

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

private lemma augStepPMFWith_eq [Fintype S] [DecidableEq S]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) (n : ℕ) (h : (i : Iic n) → AugState G) :
    G.augStepPMFWith natPMF π₁ π₂ n h =
      match h ⟨n, mem_Iic.2 le_rfl⟩ with
      | .q1 s B => (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2
      | .qN s B' a σ => natPMF s B' a σ
      | .q2 s' B' σ => (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1)
      | .qF => PMF.pure .qF := rfl

private lemma augPlayMeasureWith_eq
    [Fintype S] [DecidableEq S] [Fintype A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasureWith natPMF q π₁ π₂ =
      Kernel.trajMeasure (Measure.dirac q)
        (fun n ↦ Kernel.ofPMF (G.augStepPMFWith natPMF π₁ π₂ n)) := rfl

private lemma playState_eq (ρ : (n : ℕ) → PlayCoord G n) (k : ℕ) :
    G.playState ρ k = (ρ k).state := rfl

private lemma stepPMF_eq (π₁ : G.P1Strategy) (π₂ : G.P2Strategy)
    (n : ℕ) (h : (i : Iic n) → PlayCoord G i) :
    G.stepPMF π₁ π₂ n h = (π₁ n h).bind fun act₁ ↦
      (G.P (G.prefixLastState h) act₁.1).bind fun s' ↦
        (π₂ n h act₁ s').map fun β ↦ PlayCoord.step act₁ s' β := rfl

private lemma playMeasure_eq [Fintype S] [Fintype A]
    (π₁ : G.P1Strategy) (π₂ : G.P2Strategy) :
    G.playMeasure π₁ π₂ = Kernel.trajMeasure (Measure.dirac (PlayCoord.init G.s₀))
      (fun n ↦ Kernel.ofPMF (G.stepPMF π₁ π₂ n)) := rfl

private lemma ofBeliefStrategy_eq [Fintype S] [DecidableEq S] (π₁ : G.BeliefStrategy)
    (n : ℕ) (h : (i : Iic n) → PlayCoord G i) :
    G.ofBeliefStrategy π₁ n h = π₁ (G.beliefOfObs n (G.obsPrefix h)) := rfl

private lemma prefixLastState_extendPrefix (n : ℕ) (h : (i : Iic n) → PlayCoord G i)
    (act₁ : G.P1Act) (s' : S) (β : G.P2Act) :
    G.prefixLastState (extendPrefix n h (PlayCoord.step act₁ s' β)) = s' := by
  change (extendPrefix n h (PlayCoord.step act₁ s' β) ⟨n + 1, mem_Iic.2 le_rfl⟩).state = s'
  rw [extendPrefix_last]; rfl

private lemma exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ≥0∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ η ≤ 1 ∧ ∀ i, f i ≠ 0 → η ≤ f i := by
  let _ : Fintype ι := Fintype.ofFinite ι; classical
  let vals : Finset ℝ≥0∞ := (Finset.univ.filter fun i ↦ f i ≠ 0).image f ∪ {1}
  have hne : vals.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  refine ⟨vals.min' hne, ?_,
    Finset.min'_le vals 1 (Finset.mem_union_right _ (Finset.mem_singleton_self 1)),
    fun i hi ↦ Finset.min'_le vals (f i) (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩))⟩
  rcases Finset.mem_union.1 (Finset.min'_mem vals hne) with h1 | h2
  · rcases Finset.mem_image.1 h1 with ⟨i, hi, hEq⟩
    exact hEq ▸ pos_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
  · rw [Finset.mem_singleton.1 h2]; exact zero_lt_one

private lemma le_pmf_map_apply {α β : Type*} (d : PMF α) (f : α → β) (a : α) :
    d a ≤ d.map f (f a) := by
  rw [PMF.map_apply]; exact le_trans (by simp) (le_tsum _ a)

private lemma sum_pmf_mul_le_sub_mul {α : Type*} [Fintype α]
    (d : PMF α) (g : α → ℝ≥0∞) (hg : ∀ y, g y ≤ 1)
    (y₀ : α) {a b : ℝ≥0∞} (ha : a ≤ d y₀) (hb : b ≤ 1) (hgy₀ : g y₀ ≤ 1 - b) :
    ∑ y : α, d y * g y ≤ 1 - a * b := by
  classical
  have hdy₀ : d y₀ ≤ 1 := (sum_pmf_eq_one d) ▸
    Finset.single_le_sum (f := fun y : α ↦ d y) (fun _ _ ↦ bot_le) (Finset.mem_univ y₀)
  have hsum : (∑ y : α, d y * g y) + a * b ≤ 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
    calc d y₀ * g y₀ + (∑ y ∈ Finset.univ.erase y₀, d y * g y) + a * b
        ≤ d y₀ * g y₀ + (∑ y ∈ Finset.univ.erase y₀, d y * 1) + d y₀ * b := by
          gcongr with y _; exact hg y
      _ = d y₀ * (g y₀ + b) + ∑ y ∈ Finset.univ.erase y₀, d y := by
          simp only [mul_one, mul_add]; ac_rfl
      _ ≤ d y₀ * 1 + ∑ y ∈ Finset.univ.erase y₀, d y := by
          gcongr; exact (by gcongr : g y₀ + b ≤ (1 - b) + b).trans (tsub_add_cancel_of_le hb).le
      _ = 1 := by rw [mul_one, Finset.add_sum_erase _ _ (Finset.mem_univ y₀), sum_pmf_eq_one]
  exact ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (ha.trans hdy₀))
      (ne_top_of_le_ne_top ENNReal.one_ne_top hb)) hsum

private abbrev initAugPrefix (q : AugState G) : (i : Iic 0) → AugState G :=
  (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm q

private lemma initAugPrefix_zero (q : AugState G) :
    G.initAugPrefix q ⟨0, mem_Iic.2 le_rfl⟩ = q := rfl

private def tailPrefix {Q : Type*} {n : ℕ} (h : (i : Iic (n + 1)) → Q) : (i : Iic n) → Q :=
  fun i ↦ h ⟨i.1 + 1, mem_Iic.2 (Nat.add_le_add_right (mem_Iic.1 i.2) 1)⟩

private def shiftAugP2 (d₀ : PMF G.P2Act) (π₂' : G.AugP2Strategy) : G.AugP2Strategy
  | 0, _ => d₀
  | n + 1, h => π₂' n (tailPrefix h)

private lemma augReachEvent_eq_iff_avoidFrom_eq_zero
    [Fintype S] [DecidableEq S] [Fintype A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasureWith natPMF q π₁ π₂ G.augReachEvent = 1 ↔
      G.augPlayMeasureWith natPMF q π₁ π₂ (avoidFrom 0 {.qF}) = 0 :=
  prob_reach_eq_one_iff_avoidFrom_eq_zero (G.augPlayMeasureWith natPMF q π₁ π₂) {AugState.qF}

private lemma isAugASWWith_of_step_pos
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.BeliefStrategy) {q q' : AugState G}
    (hq : G.IsAugASWWith natPMF q (G.toAugP1Strategy π₁)) (d₀ : PMF G.P2Act)
    (hpos : G.augStepPMFWith natPMF (G.toAugP1Strategy π₁) (fun _ _ ↦ d₀) 0
      (G.initAugPrefix q) q' ≠ 0) :
    G.IsAugASWWith natPMF q' (G.toAugP1Strategy π₁) := by
  by_cases hqF : q = .qF
  · subst hqF
    have hq'F : q' = .qF := by
      simp only [augStepPMFWith_eq, initAugPrefix_zero] at hpos
      by_contra hne; exact hpos (PMF.pure_apply_of_ne .qF q' hne)
    exact hq'F.symm ▸ hq
  · intro π₂'; rw [G.augReachEvent_eq_iff_avoidFrom_eq_zero]
    let π₂s := G.shiftAugP2 d₀ π₂'
    let ps := fun m h ↦ G.augStepPMFWith natPMF (G.toAugP1Strategy π₁) π₂s m h
    let p' := fun m h ↦ G.augStepPMFWith natPMF (G.toAugP1Strategy π₁) π₂' m h
    let Ts := Kernel.traj (X := fun _ ↦ AugState G) (fun m ↦ Kernel.ofPMF (ps m))
    let T' := Kernel.traj (X := fun _ ↦ AugState G) (fun m ↦ Kernel.ofPMF (p' m))
    have htail_ext : ∀ (n : ℕ) (h : (i : Iic (n + 1)) → AugState G) (y : AugState G),
        tailPrefix (extendHom (n + 1) h y) = extendHom n (tailPrefix h) y := by
      intro n h y; ext ⟨i, hi⟩
      rcases eq_or_lt_of_le (mem_Iic.1 hi) with rfl | hlt
      · simp [tailPrefix]
      · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hlt
        simp [tailPrefix, extendHom_of_le (n + 1) h y (Nat.add_le_add_right hi_le 1),
          extendHom_of_le n (tailPrefix h) y hi_le]
    have htail0 : tailPrefix (extendHom 0 (G.initAugPrefix q) q') = G.initAugPrefix q' := by
      ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.le_zero.mp (mem_Iic.1 hi)
      simp [tailPrefix, initAugPrefix_zero]
    have htraj_shift : ∀ k n (h : (i : Iic (n + 1)) → AugState G),
        Ts (n + 1) h (avoidAfter (n + 1) k {.qF}) = T' n (tailPrefix h) (avoidAfter n k {.qF}) := by
      intro k; induction k with
      | zero =>
        intro n h; by_cases hF : h ⟨n + 1, mem_Iic.2 le_rfl⟩ ∈ ({AugState.qF} : Set (AugState G))
        · rw [traj_avoidAfter_zero_of_mem _ _ _ hF,
            traj_avoidAfter_zero_of_mem _ _ _ (show tailPrefix h ⟨n, _⟩ ∈ _ from hF)]
        · rw [traj_avoidAfter_zero_of_notMem _ _ _ hF,
            traj_avoidAfter_zero_of_notMem _ _ _ (show tailPrefix h ⟨n, _⟩ ∉ _ from hF)]
      | succ k ih =>
        intro n h; by_cases hF : h ⟨n + 1, mem_Iic.2 le_rfl⟩ ∈ ({AugState.qF} : Set (AugState G))
        · rw [traj_avoidAfter_of_mem _ _ _ _ hF,
            traj_avoidAfter_of_mem _ _ _ _ (show tailPrefix h ⟨n, _⟩ ∈ _ from hF)]
        · rw [traj_avoidAfter_succ_of_notMem _ _ _ _ hF,
            traj_avoidAfter_succ_of_notMem _ _ _ _ (show tailPrefix h ⟨n, _⟩ ∉ _ from hF)]
          have hst : ps (n + 1) h = p' n (tailPrefix h) := by
            have hl : tailPrefix h ⟨n, mem_Iic.2 le_rfl⟩ = h ⟨n + 1, mem_Iic.2 le_rfl⟩ := rfl
            simp only [ps, p', augStepPMFWith_eq, hl]
            cases hq' : h ⟨n + 1, mem_Iic.2 le_rfl⟩ with
            | q1 s B =>
              rw [G.toAugP1Strategy_q1 π₁ (n + 1) h s B hq',
                G.toAugP1Strategy_q1 π₁ n (tailPrefix h) s B (hl.trans hq')]
            | qN _ _ _ _ => rfl
            | q2 _ _ _ => rfl
            | qF => rfl
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hst, ih (n + 1) (extendHom (n + 1) h y), htail_ext]
    have hq_zero := (G.augReachEvent_eq_iff_avoidFrom_eq_zero natPMF q _ π₂s).1 (hq π₂s)
    have hstep0 : ps 0 (G.initAugPrefix q) q' =
        G.augStepPMFWith natPMF (G.toAugP1Strategy π₁) (fun _ _ ↦ d₀) 0 (G.initAugPrefix q) q' := by
      simp [ps, augStepPMFWith_eq, π₂s, shiftAugP2]
    have hmul_le : ∀ k : ℕ,
        ps 0 (G.initAugPrefix q) q' * T' 0 (G.initAugPrefix q') (avoidFrom 0 {.qF}) ≤
          Ts 0 (G.initAugPrefix q) (avoidAfter 0 k {.qF}) := by
      intro k; cases k with
      | zero =>
        rw [traj_avoidAfter_zero_of_notMem _ _ _ (by simp [initAugPrefix_zero, hqF])]
        have h1 : ps 0 (G.initAugPrefix q) q' ≤ 1 := (sum_pmf_eq_one (ps 0 (G.initAugPrefix q))) ▸
          Finset.single_le_sum (f := fun y ↦ ps 0 (G.initAugPrefix q) y)
            (fun _ _ ↦ bot_le) (Finset.mem_univ q')
        exact (mul_le_mul' h1 prob_le_one).trans (by simp)
      | succ k =>
        rw [traj_avoidAfter_succ_of_notMem _ _ _ _ (by simp [initAugPrefix_zero, hqF])]
        calc ps 0 (G.initAugPrefix q) q' * T' 0 (G.initAugPrefix q') (avoidFrom 0 {.qF})
            ≤ ps 0 (G.initAugPrefix q) q' * T' 0 (G.initAugPrefix q') (avoidAfter 0 k {.qF}) := by
              gcongr; rw [avoidFrom_eq_iInter]; exact Set.iInter_subset _ k
          _ = ps 0 (G.initAugPrefix q) q' *
                Ts 1 (extendHom 0 (G.initAugPrefix q) q') (avoidAfter 1 k {.qF}) := by
              rw [htraj_shift k 0 (extendHom 0 (G.initAugPrefix q) q'), htail0]
          _ ≤ ∑ y : AugState G, ps 0 (G.initAugPrefix q) y *
                Ts 1 (extendHom 0 (G.initAugPrefix q) y) (avoidAfter 1 k {.qF}) :=
              Finset.single_le_sum (f := fun y : AugState G ↦ ps 0 (G.initAugPrefix q) y *
                Ts 1 (extendHom 0 (G.initAugPrefix q) y) (avoidAfter 1 k {.qF}))
                (fun _ _ ↦ bot_le) (Finset.mem_univ q')
    have hprod_le : ps 0 (G.initAugPrefix q) q' *
        G.augPlayMeasureWith natPMF q' (G.toAugP1Strategy π₁) π₂' (avoidFrom 0 {.qF}) ≤ 0 := by
      rw [← hq_zero, G.augPlayMeasureWith_eq, G.augPlayMeasureWith_eq,
        trajMeasure_dirac_eq_traj, trajMeasure_dirac_eq_traj]
      conv_rhs => rw [measure_avoidFrom_eq_iInf]
      exact le_iInf hmul_le
    exact (mul_eq_zero.mp (le_antisymm hprod_le bot_le)).resolve_left (hstep0.symm ▸ hpos)

private lemma isAugASWWith_of_step_ne_zero
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {n1 n2 : S → Finset S → A → G.SenseAct → PMF (AugState G)}
    (hs : ∀ s B' a σ, (n1 s B' a σ).support = (n2 s B' a σ).support)
    (π₁ : G.BeliefStrategy) (π₂ : G.AugP2Strategy) (n : ℕ) (h : (i : Iic n) → AugState G)
    (hhW : G.IsAugASWWith n1 (h ⟨n, mem_Iic.2 le_rfl⟩) (G.toAugP1Strategy π₁))
    {y : AugState G} (hy : G.augStepPMFWith n2 (G.toAugP1Strategy π₁) π₂ n h y ≠ 0) :
    G.IsAugASWWith n1 y (G.toAugP1Strategy π₁) := by
  cases hq : h ⟨n, mem_Iic.2 le_rfl⟩ with
  | qF =>
    simp only [augStepPMFWith_eq, hq] at hy
    have hyEq : y = .qF := by by_contra hne; exact hy (PMF.pure_apply_of_ne .qF y hne)
    exact hyEq.symm ▸ (hq ▸ hhW)
  | q1 s B =>
    simp only [augStepPMFWith_eq, hq, G.toAugP1Strategy_q1 π₁ n h s B hq] at hy
    refine G.isAugASWWith_of_step_pos n1 π₁ (hq ▸ hhW) (PMF.pure (Classical.arbitrary G.P2Act)) ?_
    simpa [augStepPMFWith_eq, initAugPrefix_zero,
      G.toAugP1Strategy_q1 π₁ 0 (G.initAugPrefix (.q1 s B)) s B rfl] using hy
  | qN s B' a σ =>
    simp only [augStepPMFWith_eq, hq] at hy
    have hmem1 : y ∈ (n1 s B' a σ).support := (hs s B' a σ) ▸ (PMF.mem_support_iff _ _).2 hy
    refine G.isAugASWWith_of_step_pos n1 π₁ (hq ▸ hhW) (PMF.pure (Classical.arbitrary G.P2Act)) ?_
    simpa [augStepPMFWith_eq, initAugPrefix_zero] using (PMF.mem_support_iff _ _).1 hmem1
  | q2 s' B' σ =>
    simp only [augStepPMFWith_eq, hq] at hy
    have hmem := (PMF.mem_support_iff _ _).2 hy
    rw [PMF.support_map] at hmem; rcases hmem with ⟨β, _, rfl⟩
    refine G.isAugASWWith_of_step_pos n1 π₁ (hq ▸ hhW) (PMF.pure β) ?_
    simp only [augStepPMFWith_eq, initAugPrefix_zero]
    rw [← PMF.mem_support_iff, PMF.support_map, PMF.support_pure]; exact ⟨β, rfl, rfl⟩

private def augPre [Fintype S] [DecidableEq S]
    (natSupp : S → Finset S → A → G.SenseAct → Set (AugState G))
    (π₁ : G.BeliefStrategy) (R : Set (AugState G)) : Set (AugState G) :=
  {q | match q with
    | .q1 s B => ∃ act₁ : G.P1Act, π₁ B act₁ ≠ 0 ∧
        .qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R
    | .qN s B' a σ => ∃ q' ∈ natSupp s B' a σ, q' ∈ R
    | .q2 s' B' σ => ∀ β : G.P2Act, .q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R
    | .qF => True}

private def augAttractor [Fintype S] [DecidableEq S]
    (natSupp : S → Finset S → A → G.SenseAct → Set (AugState G))
    (π₁ : G.BeliefStrategy) : ℕ → Set (AugState G)
  | 0 => {.qF}
  | k + 1 => augAttractor natSupp π₁ k ∪ G.augPre natSupp π₁ (augAttractor natSupp π₁ k)

private lemma augAttractor_mono [Fintype S] [DecidableEq S]
    (natSupp : S → Finset S → A → G.SenseAct → Set (AugState G)) (π₁ : G.BeliefStrategy) :
    Monotone (G.augAttractor natSupp π₁) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private lemma mem_augAttractor_of_ne_qF [Fintype S] [DecidableEq S]
    (natSupp : S → Finset S → A → G.SenseAct → Set (AugState G))
    (π₁ : G.BeliefStrategy) {j : ℕ} {q : AugState G}
    (hq : q ∈ G.augAttractor natSupp π₁ j) (hne : q ≠ .qF) :
    ∃ m < j, q ∈ G.augPre natSupp π₁ (G.augAttractor natSupp π₁ m) := by
  induction j with
  | zero => exact absurd hq hne
  | succ j ih =>
    rcases hq with hprev | hpre
    · obtain ⟨m, hm, hmem⟩ := ih hprev; exact ⟨m, hm.trans (Nat.lt_succ_self j), hmem⟩
    · exact ⟨j, Nat.lt_succ_self j, hpre⟩

private lemma isAugASWWith_subset_augAttractor
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G)) (π₁ : G.BeliefStrategy) :
    {q | G.IsAugASWWith natPMF q (G.toAugP1Strategy π₁)} ⊆
      G.augAttractor (fun s B' a σ ↦ (natPMF s B' a σ).support) π₁ (Fintype.card (AugState G)) := by
  classical
  set natSupp : S → Finset S → A → G.SenseAct → Set (AugState G) :=
    fun s B' a σ ↦ (natPMF s B' a σ).support
  set W : Set (AugState G) := {q | G.IsAugASWWith natPMF q (G.toAugP1Strategy π₁)}
  set K := Fintype.card (AugState G)
  set R : Set (AugState G) := G.augAttractor natSupp π₁ K
  have hpre : G.augPre natSupp π₁ R ⊆ R := by
    have hfix : G.augAttractor natSupp π₁ (K + 1) = R := by
      by_contra hne
      have hstep : ∀ k ≤ K, G.augAttractor natSupp π₁ k ⊂ G.augAttractor natSupp π₁ (k + 1) := by
        intro k hk; refine lt_of_le_of_ne Set.subset_union_left fun heq ↦ ?_
        have hconst : ∀ m, G.augAttractor natSupp π₁ (k + m) = G.augAttractor natSupp π₁ k := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            exact (show G.augAttractor natSupp π₁ (k + m + 1) =
              G.augAttractor natSupp π₁ (k + 1) by simp only [augAttractor, ih]).trans heq.symm
        have hK1 := hconst (K + 1 - k); rw [Nat.add_sub_cancel' (hk.trans (Nat.le_succ K))] at hK1
        have hK := hconst (K - k); rw [Nat.add_sub_cancel' hk] at hK
        exact hne (hK1.trans hK.symm)
      have hcard : ∀ k ≤ K, k + 1 ≤ (G.augAttractor natSupp π₁ k).toFinset.card := by
        intro k; induction k with
        | zero => intro _; exact Finset.one_le_card.2 ⟨.qF, Set.mem_toFinset.2 rfl⟩
        | succ k ih =>
          intro hk
          have hlt := Finset.card_lt_card
            (Set.toFinset_ssubset_toFinset.2 (hstep k (Nat.le_of_succ_le hk)))
          have hprev := ih (Nat.le_of_succ_le hk); omega
      have hbig := hcard K le_rfl
      have hle : (G.augAttractor natSupp π₁ K).toFinset.card ≤ K := Finset.card_le_univ _
      omega
    intro q hq; rw [← hfix]; exact Or.inr hq
  set U : Set (AugState G) := W \ R
  let π₂_trap : G.AugP2Strategy := fun n h ↦
    match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q2 s' B' σ =>
        if hex : ∃ β : G.P2Act, .q1 s' (B' ∩ G.obs s' σ.1 β.1) ∉ R then PMF.pure hex.choose
        else PMF.pure (Classical.arbitrary G.P2Act)
    | _ => PMF.pure (Classical.arbitrary G.P2Act)
  have hdisj : Disjoint U {.qF} := Set.disjoint_left.2 fun q hq hqF ↦
    (Set.mem_singleton_iff.1 hqF ▸ hq).2 (G.augAttractor_mono natSupp π₁ (Nat.zero_le _) rfl)
  have hinv : ∀ n ≥ 0, ∀ (h : (i : Iic n) → AugState G), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ U →
      ∀ y, G.augStepPMFWith natPMF (G.toAugP1Strategy π₁) π₂_trap n h y ≠ 0 → y ∈ U := by
    intro n _ h ⟨hhW, hhR⟩ y hy
    refine ⟨G.isAugASWWith_of_step_ne_zero (fun _ _ _ _ ↦ rfl) π₁ π₂_trap n h hhW hy, ?_⟩
    cases hq : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF => exact absurd (G.augAttractor_mono natSupp π₁ (Nat.zero_le _) rfl) (hq ▸ hhR)
    | q1 s B =>
      simp only [augStepPMFWith_eq, hq, G.toAugP1Strategy_q1 π₁ n h s B hq] at hy
      have hmem := (PMF.mem_support_iff _ _).2 hy
      rw [PMF.support_map] at hmem; rcases hmem with ⟨act₁, hact₁, rfl⟩
      exact fun hR ↦ hhR (hq.symm ▸ hpre ⟨act₁, (PMF.mem_support_iff _ _).1 hact₁, hR⟩)
    | qN s B' a σ =>
      simp only [augStepPMFWith_eq, hq] at hy
      exact fun hR ↦ hhR (hq.symm ▸ hpre ⟨y, (PMF.mem_support_iff _ _).2 hy, hR⟩)
    | q2 s' B' σ =>
      have hex : ∃ β : G.P2Act, .q1 s' (B' ∩ G.obs s' σ.1 β.1) ∉ R := by
        by_contra hall; push Not at hall; exact hhR (hq.symm ▸ hpre hall)
      simp only [augStepPMFWith_eq, hq, π₂_trap, dite_eq_left hex] at hy
      have hmem := (PMF.mem_support_iff _ _).2 hy
      rw [PMF.support_map, PMF.support_pure] at hmem; rcases hmem with ⟨β, hβ, rfl⟩
      exact (Set.mem_singleton_iff.1 hβ) ▸ hex.choose_spec
  intro q hqW; by_contra hqR
  have h1 : G.augPlayMeasureWith natPMF q (G.toAugP1Strategy π₁) π₂_trap (avoidFrom 0 {.qF}) = 1 :=
    by
    rw [G.augPlayMeasureWith_eq, trajMeasure_dirac_eq_traj]
    exact traj_avoidFrom_eq_one_of_invariant _ {.qF} U hdisj 0 hinv (G.initAugPrefix q) ⟨hqW, hqR⟩
  exact one_ne_zero (h1.symm.trans
    ((G.augReachEvent_eq_iff_avoidFrom_eq_zero natPMF q _ π₂_trap).1 (hqW π₂_trap)))

/-- Support-invariance in `𝒢`: two Nature transition kernels with identical supports yield the
exact same almost-sure winning states for any memoryless belief-based strategy `π₁`. -/
theorem isAugASWWith_iff_of_same_support
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {natPMF₁ natPMF₂ : S → Finset S → A → G.SenseAct → PMF (AugState G)}
    (hsupp : ∀ s B' a σ, (natPMF₁ s B' a σ).support = (natPMF₂ s B' a σ).support)
    (q : AugState G) (π₁ : G.BeliefStrategy) :
    G.IsAugASWWith natPMF₁ q (G.toAugP1Strategy π₁) ↔
      G.IsAugASWWith natPMF₂ q (G.toAugP1Strategy π₁) := by
  have hmp : ∀ (n1 n2 : S → Finset S → A → G.SenseAct → PMF (AugState G)),
      (∀ s B' a σ, (n1 s B' a σ).support = (n2 s B' a σ).support) →
      G.IsAugASWWith n1 q (G.toAugP1Strategy π₁) →
      G.IsAugASWWith n2 q (G.toAugP1Strategy π₁) := by
    intro n1 n2 hs hq1
    set natSupp : S → Finset S → A → G.SenseAct → Set (AugState G) :=
      fun s B' a σ ↦ (n1 s B' a σ).support
    set W : Set (AugState G) := {x | G.IsAugASWWith n1 x (G.toAugP1Strategy π₁)}
    set K := Fintype.card (AugState G)
    have hWsub : W ⊆ G.augAttractor natSupp π₁ K := G.isAugASWWith_subset_augAttractor n1 π₁
    let f : (Finset S × G.P1Act) ⊕ (S × Finset S × A × G.SenseAct × AugState G) → ℝ≥0∞
      | Sum.inl (B, act₁) => π₁ B act₁
      | Sum.inr (s, B', a, σ, q') => n2 s B' a σ q'
    obtain ⟨η, hη0, hη1, hηle⟩ := exists_pos_le_of_finite f
    intro π₂
    rw [G.augReachEvent_eq_iff_avoidFrom_eq_zero, G.augPlayMeasureWith_eq,
      trajMeasure_dirac_eq_traj]
    let p := fun m h ↦ G.augStepPMFWith n2 (G.toAugP1Strategy π₁) π₂ m h
    let T := Kernel.traj (X := fun _ ↦ AugState G) (fun m ↦ Kernel.ofPMF (p m))
    have hhit : ∀ j n (h : (i : Iic n) → AugState G),
        h ⟨n, mem_Iic.2 le_rfl⟩ ∈ G.augAttractor natSupp π₁ j →
        T n h (avoidAfter n j {.qF}) ≤ 1 - η ^ j := by
      intro j; induction j with
      | zero =>
        intro n h hh
        change h ⟨n, mem_Iic.2 le_rfl⟩ ∈ ({AugState.qF} : Set (AugState G)) at hh
        rw [traj_avoidAfter_zero_of_mem _ _ _ hh]; exact bot_le
      | succ j ih =>
        intro n h hh
        have hpow : η ^ (j + 1) ≤ η ^ j := by rw [pow_succ]; exact mul_le_of_le_one_right bot_le hη1
        rcases hh with hprev | hpre
        · exact ((measure_mono (avoidAfter_antitone n {AugState.qF} (Nat.le_succ j))).trans
            (ih n h hprev)).trans (tsub_le_tsub_left hpow 1)
        · have hsingle : h ⟨n, mem_Iic.2 le_rfl⟩ ≠ .qF → ∀ y₀, η ≤ p n h y₀ →
              y₀ ∈ G.augAttractor natSupp π₁ j →
              T n h (avoidAfter n (j + 1) {.qF}) ≤ 1 - η ^ (j + 1) := fun hne y₀ hpy₀ hy₀ ↦ by
            rw [traj_avoidAfter_succ_of_notMem _ _ _ _ hne]
            simpa [pow_succ, mul_comm] using sum_pmf_mul_le_sub_mul (p n h)
              (fun y ↦ T (n + 1) (extendHom n h y) (avoidAfter (n + 1) j {.qF}))
              (fun _ ↦ prob_le_one) y₀ hpy₀ (pow_le_one' hη1 j)
              (ih (n + 1) (extendHom n h y₀) (by simpa using hy₀))
          cases hq' : h ⟨n, mem_Iic.2 le_rfl⟩ with
          | qF => rw [traj_avoidAfter_of_mem _ _ _ _ (by simp [hq'])]; exact bot_le
          | q1 s B =>
            rw [hq'] at hpre; rcases hpre with ⟨act₁, hact₁, hmemR⟩
            refine hsingle (by simp [hq']) (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2) ?_ hmemR
            refine (hηle (Sum.inl (B, act₁)) hact₁).trans ?_
            simp only [p, augStepPMFWith_eq, hq', G.toAugP1Strategy_q1 π₁ n h s B hq']
            exact le_pmf_map_apply (π₁ B) _ act₁
          | qN s B' a σ =>
            rw [hq'] at hpre; rcases hpre with ⟨y₀, hy₀Supp, hmemR⟩
            dsimp only [natSupp] at hy₀Supp; rw [hs s B' a σ] at hy₀Supp
            refine hsingle (by simp [hq']) y₀ ?_ hmemR
            simpa [p, augStepPMFWith_eq, hq'] using
              hηle (Sum.inr (s, B', a, σ, y₀)) ((PMF.mem_support_iff _ _).1 hy₀Supp)
          | q2 s' B' σ =>
            rw [hq'] at hpre; rw [traj_avoidAfter_succ_of_notMem _ _ _ _ (by simp [hq'])]
            calc
              ∑ y : AugState G, p n h y * T (n + 1) (extendHom n h y) (avoidAfter (n + 1) j {.qF})
                ≤ ∑ y : AugState G, p n h y * (1 - η ^ (j + 1)) := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  by_cases hy : p n h y = 0
                  · simp [hy]
                  · simp only [p, augStepPMFWith_eq, hq'] at hy
                    have hmem := (PMF.mem_support_iff _ _).2 hy
                    rw [PMF.support_map] at hmem; rcases hmem with ⟨β, _, rfl⟩
                    have hih := (ih (n + 1) (extendHom n h (.q1 s' (B' ∩ G.obs s' σ.1 β.1)))
                      (by simpa using hpre β)).trans (tsub_le_tsub_left hpow 1)
                    gcongr
              _ = 1 - η ^ (j + 1) := by rw [← Finset.sum_mul, sum_pmf_eq_one, one_mul]
    exact traj_avoidFrom_eq_zero_of_uniform_hit p {.qF} W 0
      (fun n _ h hhW y hy ↦ G.isAugASWWith_of_step_ne_zero hs π₁ π₂ n h hhW hy)
      K (η ^ K) (pos_iff_ne_zero.2 (pow_ne_zero K hη0.ne'))
      (fun n _ h hh ↦ hhit K n h (hWsub hh)) (G.initAugPrefix q) hq1
  exact ⟨hmp natPMF₁ natPMF₂ hsupp, hmp natPMF₂ natPMF₁ fun s B' a σ ↦ (hsupp s B' a σ).symm⟩

/-- Almost-sure winning for a memoryless belief-based strategy under `naturePMFWithEps ε`
(`ε ∈ (0, 1)`) is equivalent to almost-sure winning under `naturePMF`. -/
theorem isAugASWWith_naturePMFWithEps_iff
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε1 : ε < 1)
    (q : AugState G) (π₁ : G.BeliefStrategy) :
    G.IsAugASWWith (G.naturePMFWithEps ε hε1.le) q (G.toAugP1Strategy π₁) ↔
      G.IsAugASW q (G.toAugP1Strategy π₁) :=
  G.isAugASWWith_iff_of_same_support (G.support_naturePMFWithEps_eq ε hε0 hε1) q π₁

/-! ### Theorem 1: Strategy Transfer from `𝒢` to `G` -/

private def playAvoidAfter (a k : ℕ) : Set ((n : ℕ) → PlayCoord G n) :=
  {ρ | ∀ t, a ≤ t → t ≤ a + k → G.playState ρ t ∉ G.goal}

private lemma playAvoidAfter_zero (a : ℕ) :
    G.playAvoidAfter a 0 = {ρ | G.playState ρ a ∉ G.goal} := by
  ext ρ; simp only [playAvoidAfter, Nat.add_zero, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h a le_rfl le_rfl, fun h t h1 h2 ↦ le_antisymm h2 h1 ▸ h⟩

private lemma playAvoidAfter_succ (a k : ℕ) :
    G.playAvoidAfter a (k + 1) = {ρ | G.playState ρ a ∉ G.goal} ∩ G.playAvoidAfter (a + 1) k := by
  ext ρ; simp only [playAvoidAfter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨h a le_rfl (by omega), fun t h1 h2 ↦ h t (by omega) (by omega)⟩, ?_⟩
  rintro ⟨ha, hrest⟩ t h1 h2; rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact ha
  · exact hrest t hlt (by omega)

private lemma playAvoidAfter_antitone (a : ℕ) : Antitone (fun k ↦ G.playAvoidAfter a k) :=
  fun _ _ hk _ hρ t h1 h2 ↦ hρ t h1 (h2.trans (Nat.add_le_add_left hk a))

private lemma measurableSet_playAvoidAfter (a k : ℕ) : MeasurableSet (G.playAvoidAfter a k) := by
  have heq : G.playAvoidAfter a k = ⋂ t ∈ Set.Icc a (a + k),
      (fun ρ : (n : ℕ) → PlayCoord G n ↦ ρ t) ⁻¹' {c : PlayCoord G t | c.state ∉ G.goal} := by
    ext ρ; simp [playAvoidAfter, playState_eq, Set.mem_Icc]
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
    (measurable_pi_apply t) MeasurableSet.of_discrete

private lemma stepPMF_apply_step (π₁ : G.P1Strategy) (π₂ : G.P2Strategy)
    (n : ℕ) (h : (i : Iic n) → PlayCoord G i) (act₁ : G.P1Act) (s' : S) (β : G.P2Act) :
    G.stepPMF π₁ π₂ n h (@PlayCoord.step _ _ _ G n act₁ s' β) =
      π₁ n h act₁ * G.P (G.prefixLastState h) act₁.1 s' * π₂ n h act₁ s' β := by
  rw [G.stepPMF_eq, PMF.bind_apply, tsum_eq_single act₁]
  · rw [PMF.bind_apply, tsum_eq_single s']
    · rw [PMF.map_apply, tsum_eq_single β]
      · simp [mul_assoc]
      · intro β' hβ'; simp [show (@PlayCoord.step _ _ _ G n act₁ s' β) ≠
          PlayCoord.step act₁ s' β' from fun e ↦ hβ' (PlayCoord.step.inj e).2.2.symm]
    · intro s'' hs''
      rw [PMF.map_apply, tsum_eq_zero_iff.2 fun β' ↦ by
        simp [show (@PlayCoord.step _ _ _ G n act₁ s' β) ≠ PlayCoord.step act₁ s'' β' from
          fun e ↦ hs'' (PlayCoord.step.inj e).2.1.symm], mul_zero]
  · intro a' ha'
    rw [PMF.bind_apply, tsum_eq_zero_iff.2 fun s'' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.2 fun β' ↦ by
        simp [show (@PlayCoord.step _ _ _ G n act₁ s' β) ≠ PlayCoord.step a' s'' β' from
          fun e ↦ ha' (PlayCoord.step.inj e).1.symm], mul_zero], mul_zero]

private lemma sum_stepPMF_mul [Fintype S] [Fintype A]
    (π₁ : G.P1Strategy) (π₂ : G.P2Strategy)
    (n : ℕ) (h : (i : Iic n) → PlayCoord G i) (f : PlayCoord G (n + 1) → ℝ≥0∞) :
    ∑ y : PlayCoord G (n + 1), G.stepPMF π₁ π₂ n h y * f y =
      ∑ act₁ : G.P1Act, π₁ n h act₁ *
        ∑ s' : S, G.P (G.prefixLastState h) act₁.1 s' *
          ∑ β : G.P2Act, π₂ n h act₁ s' β * f (PlayCoord.step act₁ s' β) := by
  rw [Fintype.sum_equiv (PlayCoord.equivSucc n) _ (fun x ↦
    G.stepPMF π₁ π₂ n h (PlayCoord.step x.1 x.2.1 x.2.2) * f (PlayCoord.step x.1 x.2.1 x.2.2))
    (fun y ↦ by cases y; rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun act₁ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [stepPMF_apply_step]; ring

private def trackedAugState [Fintype S] [DecidableEq S]
    {n : ℕ} (h : (i : Iic n) → PlayCoord G i) : AugState G :=
  .q1 (G.prefixLastState h) (G.beliefOfObs n (G.obsPrefix h))

private lemma trackedAugState_extendPrefix [Fintype S] [DecidableEq S]
    (n : ℕ) (h : (i : Iic n) → PlayCoord G i) (act₁ : G.P1Act) (s' : S) (β : G.P2Act) :
    G.trackedAugState (extendPrefix n h (PlayCoord.step act₁ s' β)) =
      .q1 s' (G.postBelief (G.beliefOfObs n (G.obsPrefix h)) act₁.1 ∩ G.obs s' act₁.2.1 β.1) := by
  rw [trackedAugState, G.prefixLastState_extendPrefix, G.beliefOfObs_extendPrefix]

/-- If a memoryless belief-based strategy `π₁` is almost-sure winning from `q₀ = (s₀, o₀)` in the
augmented game `𝒢`, then its lifted strategy `ofBeliefStrategy π₁` is observation-based and
almost-sure winning against every perfect-observation P2 strategy in the original game `G`. -/
theorem asw_belief_strategy_imp_asw_in_game
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (π₁ : G.BeliefStrategy)
    (hASW : G.IsAugASW G.initialAugState (G.toAugP1Strategy π₁)) :
    G.IsObsBased (G.ofBeliefStrategy π₁) ∧ G.IsASW (G.ofBeliefStrategy π₁) := by
  refine ⟨G.isObsBased_ofBeliefStrategy π₁, fun π₂ ↦ ?_⟩
  set natSupp : S → Finset S → A → G.SenseAct → Set (AugState G) :=
    fun s B' a σ ↦ (G.naturePMF s B' a σ).support
  set W : Set (AugState G) := {q | G.IsAugASW q (G.toAugP1Strategy π₁)}
  set K := Fintype.card (AugState G)
  have hWsub : W ⊆ G.augAttractor natSupp π₁ K :=
    G.isAugASWWith_subset_augAttractor G.naturePMF π₁
  let f : (Finset S × G.P1Act) ⊕ (S × A × S) → ℝ≥0∞
    | Sum.inl (B, act₁) => π₁ B act₁
    | Sum.inr (s, a, s') => G.P s a s'
  obtain ⟨η, hη0, hη1, hηle⟩ := exists_pos_le_of_finite f
  let μ := fun (n : ℕ) (h : (i : Iic n) → PlayCoord G i) (k : ℕ) ↦
    Kernel.traj (fun m ↦ Kernel.ofPMF (G.stepPMF (G.ofBeliefStrategy π₁) π₂ m)) n h
      (G.playAvoidAfter n k)
  have hμ_mem : ∀ n k (h : (i : Iic n) → PlayCoord G i), G.prefixLastState h ∈ G.goal →
      μ n h k = 0 := fun n k h hs ↦ by
    have hle : μ n h k ≤ μ n h 0 := measure_mono (G.playAvoidAfter_antitone n (Nat.zero_le k))
    simp only [μ, playAvoidAfter_zero] at hle
    have h0 := traj_apply_coord_inter_of_neg
      (fun m ↦ Kernel.ofPMF (G.stepPMF (G.ofBeliefStrategy π₁) π₂ m)) n h (i := n) le_rfl
      (fun c ↦ c.state ∉ G.goal) (not_not.2 hs) Set.univ
    simp only [Set.inter_univ] at h0; exact le_antisymm (hle.trans_eq h0) bot_le
  have hμ_succ : ∀ n k (h : (i : Iic n) → PlayCoord G i), G.prefixLastState h ∉ G.goal →
      μ n h (k + 1) = ∑ y : PlayCoord G (n + 1),
        G.stepPMF (G.ofBeliefStrategy π₁) π₂ n h y * μ (n + 1) (extendPrefix n h y) k := by
    intro n k h hs; simp only [μ, playAvoidAfter_succ]
    have h1 := traj_apply_coord_inter_of_pos
      (fun m ↦ Kernel.ofPMF (G.stepPMF (G.ofBeliefStrategy π₁) π₂ m)) n h (i := n) le_rfl
      (fun c ↦ c.state ∉ G.goal) hs (G.playAvoidAfter (n + 1) k)
    change Kernel.traj (fun m ↦ Kernel.ofPMF (G.stepPMF (G.ofBeliefStrategy π₁) π₂ m)) n h
      ({ρ | (ρ n).state ∉ G.goal} ∩ G.playAvoidAfter (n + 1) k) = _
    rw [h1]; exact traj_ofPMF_apply_eq_sum _ n h (G.measurableSet_playAvoidAfter (n + 1) k)
  have hhit : ∀ j n (h : (i : Iic n) → PlayCoord G i),
      G.trackedAugState h ∈ G.augAttractor natSupp π₁ j → μ n h j ≤ 1 - η ^ j := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro n h hmem
      set s := G.prefixLastState h; set B := G.beliefOfObs n (G.obsPrefix h)
      by_cases hs : s ∈ G.goal
      · rw [hμ_mem n j h hs]; exact bot_le
      · obtain ⟨m₁, hm₁j, act₁, hact₁, hqN⟩ :=
          G.mem_augAttractor_of_ne_qF natSupp π₁ hmem (by simp [trackedAugState])
        obtain ⟨m₂, hm₂m₁, q', hq'Supp, hq'Mem⟩ :=
          G.mem_augAttractor_of_ne_qF natSupp π₁ hqN (by simp)
        let gβ (act : G.P1Act) (s' : S) : ℝ≥0∞ := ∑ β : G.P2Act,
          π₂ n h act s' β * μ (n + 1) (extendPrefix n h (PlayCoord.step act s' β)) (j - 1)
        let gS (act : G.P1Act) : ℝ≥0∞ := ∑ s' : S, G.P s act.1 s' * gβ act s'
        have hstep : μ n h j = ∑ act : G.P1Act, π₁ B act * gS act := by
          rw [show j = (j - 1) + 1 by omega, hμ_succ n (j - 1) h hs, G.sum_stepPMF_mul]; rfl
        have hinner1 : ∀ act s', gβ act s' ≤ 1 := fun act s' ↦
          (Finset.sum_le_sum fun β _ ↦ mul_le_of_le_one_right bot_le prob_le_one).trans
            (sum_pmf_eq_one _).le
        have hmid1 : ∀ act, gS act ≤ 1 := fun act ↦
          (Finset.sum_le_sum fun s' _ ↦ mul_le_of_le_one_right bot_le (hinner1 act s')).trans
            (sum_pmf_eq_one _).le
        have htwo : ∀ (s₀' : S) (b : ℝ≥0∞), s₀' ∈ G.postState s act₁.1 → b ≤ 1 →
            gβ act₁ s₀' ≤ 1 - b → η ^ j ≤ η * (η * b) → μ n h j ≤ 1 - η ^ j :=
          fun s₀' b hpost hb hgb hpow ↦ by
            have hmid := sum_pmf_mul_le_sub_mul (G.P s act₁.1) (gβ act₁) (hinner1 act₁) s₀'
              (hηle (Sum.inr (s, act₁.1, s₀')) ((G.mem_postState_iff s s₀' act₁.1).1 hpost)) hb hgb
            have hout := sum_pmf_mul_le_sub_mul (π₁ B) gS hmid1 act₁
              (hηle (Sum.inl (B, act₁)) hact₁) (mul_le_of_le_one_right bot_le hb |>.trans hη1) hmid
            rw [hstep]; exact hout.trans (tsub_le_tsub_left hpow 1)
        rcases G.eq_qF_or_q2_of_naturePMF_ne_zero ((PMF.mem_support_iff _ _).1 hq'Supp) with
          ⟨rfl, s₀', hs₀'Inter⟩ | ⟨s₀', hs₀'Post, _, rfl⟩
        · obtain ⟨hs₀'Post, hs₀'Goal⟩ := Finset.mem_inter.1 hs₀'Inter
          refine htwo s₀' 1 hs₀'Post le_rfl ?_ (by
            rw [mul_one, ← sq]; exact pow_le_pow_of_le_one bot_le hη1 (by omega))
          rw [tsub_self]; refine le_of_eq (Finset.sum_eq_zero fun β _ ↦ ?_)
          rw [hμ_mem (n + 1) (j - 1) (extendPrefix n h (PlayCoord.step act₁ s₀' β))
            (by rw [G.prefixLastState_extendPrefix]; exact hs₀'Goal), mul_zero]
        · obtain ⟨m₃, hm₃m₂, hpre₃⟩ := G.mem_augAttractor_of_ne_qF natSupp π₁ hq'Mem (by simp)
          refine htwo s₀' (η ^ m₃) hs₀'Post (pow_le_one' hη1 m₃) ?_ (by
            have h2 : η * (η * η ^ m₃) = η ^ (m₃ + 2) := by ring
            rw [h2]; exact pow_le_pow_of_le_one bot_le hη1 (by omega))
          calc gβ act₁ s₀' ≤ ∑ β : G.P2Act, π₂ n h act₁ s₀' β * (1 - η ^ m₃) := by
                refine Finset.sum_le_sum fun β _ ↦ ?_; gcongr
                exact (measure_mono (G.playAvoidAfter_antitone (n + 1) (by omega))).trans
                  (ih m₃ (by omega) (n + 1) (extendPrefix n h (PlayCoord.step act₁ s₀' β))
                    (by rw [G.trackedAugState_extendPrefix]; exact hpre₃ β))
            _ = 1 - η ^ m₃ := by rw [← Finset.sum_mul, sum_pmf_eq_one, one_mul]
  have hstepW : ∀ n (h : (i : Iic n) → PlayCoord G i), G.trackedAugState h ∈ W →
      ∀ (act₁ : G.P1Act) (s' : S) (β : G.P2Act),
        G.stepPMF (G.ofBeliefStrategy π₁) π₂ n h (PlayCoord.step act₁ s' β) ≠ 0 →
        s' ∉ G.goal → G.trackedAugState (extendPrefix n h (PlayCoord.step act₁ s' β)) ∈ W := by
    intro n h hhW act₁ s' β hpos hs'Goal
    rw [stepPMF_apply_step] at hpos
    have hqN := G.isAugASWWith_of_step_pos G.naturePMF π₁ hhW
      (PMF.pure (Classical.arbitrary G.P2Act)) (q' := .qN (G.prefixLastState h)
        (G.postBelief (G.beliefOfObs n (G.obsPrefix h)) act₁.1) act₁.1 act₁.2) <| by
      simp only [trackedAugState, augStepPMFWith_eq, initAugPrefix_zero,
        G.toAugP1Strategy_q1 π₁ 0
          (G.initAugPrefix (.q1 (G.prefixLastState h) (G.beliefOfObs n (G.obsPrefix h))))
          (G.prefixLastState h) (G.beliefOfObs n (G.obsPrefix h)) rfl]
      exact (PMF.mem_support_iff _ _).1 (PMF.support_map _ _ ▸
        ⟨act₁, (PMF.mem_support_iff _ _).2 fun h0 ↦
          hpos (by rw [G.ofBeliefStrategy_eq, h0, zero_mul, zero_mul]), rfl⟩)
    have hq2 := G.isAugASWWith_of_step_pos G.naturePMF π₁ hqN
      (PMF.pure (Classical.arbitrary G.P2Act))
      (q' := .q2 s' (G.postBelief (G.beliefOfObs n (G.obsPrefix h)) act₁.1) act₁.2) <| by
      simp only [augStepPMFWith_eq, initAugPrefix_zero]
      exact (G.naturePMF_apply_q2_ne_zero_iff _ _ _ _ _).2
        ⟨(G.mem_postState_iff _ _ _).2 fun h0 ↦ hpos (by simp [h0]), hs'Goal⟩
    rw [G.trackedAugState_extendPrefix]
    refine G.isAugASWWith_of_step_pos G.naturePMF π₁ hq2 (PMF.pure β) ?_
    simp only [augStepPMFWith_eq, initAugPrefix_zero]
    rw [← PMF.mem_support_iff, PMF.support_map, PMF.support_pure]; exact ⟨β, rfl, rfl⟩
  have hadd : ∀ k₁ n (h : (i : Iic n) → PlayCoord G i), G.trackedAugState h ∈ W →
      μ n h (k₁ + K) ≤ μ n h k₁ * (1 - η ^ K) := by
    intro k₁; induction k₁ with
    | zero =>
      intro n h hhW; simp only [Nat.zero_add]
      by_cases hs : G.prefixLastState h ∈ G.goal
      · rw [hμ_mem n K h hs]; exact bot_le
      · have h0 : μ n h 0 = 1 := by
          simp only [μ, playAvoidAfter_zero]
          simpa [playState_eq] using traj_apply_coord_inter_of_pos
            (fun m ↦ Kernel.ofPMF (G.stepPMF (G.ofBeliefStrategy π₁) π₂ m)) n h (i := n) le_rfl
            (fun c ↦ c.state ∉ G.goal) hs Set.univ
        rw [h0, one_mul]; exact hhit K n h (hWsub hhW)
    | succ k₁ ih =>
      intro n h hhW
      by_cases hs : G.prefixLastState h ∈ G.goal
      · rw [hμ_mem n (k₁ + 1 + K) h hs]; exact bot_le
      · rw [show k₁ + 1 + K = (k₁ + K) + 1 by omega, hμ_succ n (k₁ + K) h hs,
          hμ_succ n k₁ h hs, Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        cases y with
        | step act₁ s' β =>
          by_cases hpos : G.stepPMF (G.ofBeliefStrategy π₁) π₂ n h (PlayCoord.step act₁ s' β) = 0
          · simp [hpos]
          · by_cases hs' : s' ∈ G.goal
            · rw [hμ_mem (n + 1) (k₁ + K) (extendPrefix n h (PlayCoord.step act₁ s' β))
                (by rw [G.prefixLastState_extendPrefix]; exact hs'), mul_zero]; exact bot_le
            · rw [mul_assoc]; gcongr
              exact ih (n + 1) (extendPrefix n h (PlayCoord.step act₁ s' β))
                (hstepW n h hhW act₁ s' β hpos hs')
  let h₀ := (MeasurableEquiv.piUnique fun i : Iic 0 ↦ PlayCoord G i).symm (PlayCoord.init G.s₀)
  have hpow : ∀ r : ℕ, μ 0 h₀ (r * K) ≤ (1 - η ^ K) ^ r := by
    intro r; induction r with
    | zero => simp only [Nat.zero_mul, pow_zero]; exact prob_le_one
    | succ r ih =>
      rw [show (r + 1) * K = r * K + K by ring, pow_succ]
      exact (hadd (r * K) 0 h₀ hASW).trans (by gcongr)
  have hcompl : G.reachEvent = (⋂ k : ℕ, G.playAvoidAfter 0 k)ᶜ := by
    ext ρ; change (∃ k, G.playState ρ k ∈ G.goal) ↔ _
    simp only [playAvoidAfter, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      not_forall, not_not]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, Nat.zero_le k, (Nat.zero_add k).symm.le, hk⟩,
      fun ⟨_, t, _, _, ht⟩ ↦ ⟨t, ht⟩⟩
  have havoid0 : G.playMeasure (G.ofBeliefStrategy π₁) π₂ (⋂ k : ℕ, G.playAvoidAfter 0 k) = 0 := by
    have hinf : G.playMeasure (G.ofBeliefStrategy π₁) π₂ (⋂ k : ℕ, G.playAvoidAfter 0 k) =
        ⨅ k : ℕ, μ 0 h₀ k := by
      rw [(G.playAvoidAfter_antitone 0).measure_iInter
        (fun k ↦ (G.measurableSet_playAvoidAfter 0 k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
      simp [playMeasure_eq, trajMeasure_dirac_eq_traj, μ, h₀]
    have hlt1 : (1 - η ^ K : ℝ≥0∞) < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pow_ne_zero K hη0.ne')
    exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
      (Filter.Eventually.of_forall fun r ↦ by rw [hinf]; exact (iInf_le _ (r * K)).trans (hpow r)))
      bot_le
  rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.iInter (G.measurableSet_playAvoidAfter 0)),
    havoid0, tsub_zero]

/-- If a memoryless belief-based strategy `π₁` is almost-sure winning from `q₀ = (s₀, o₀)` under
the $\epsilon$-rescaled Nature kernel `naturePMFWithEps` (`ε ∈ (0, 1)`), then `ofBeliefStrategy π₁`
is observation-based and almost-sure winning in `G`. -/
theorem asw_belief_strategy_eps_imp_asw_in_game
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε1 : ε < 1)
    (π₁ : G.BeliefStrategy)
    (hASW : G.IsAugASWWith (G.naturePMFWithEps ε hε1.le)
      G.initialAugState (G.toAugP1Strategy π₁)) :
    G.IsObsBased (G.ofBeliefStrategy π₁) ∧ G.IsASW (G.ofBeliefStrategy π₁) :=
  G.asw_belief_strategy_imp_asw_in_game π₁
    ((G.isAugASWWith_naturePMFWithEps_iff ε hε0 hε1 G.initialAugState π₁).1 hASW)

/-- If `q₀ ∈ beliefASWRegion`, then P1 admits an observation-based almost-sure winning strategy
in `G`. -/
theorem hasObsBasedASW_of_initialAugState_mem_beliefASWRegion
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (hmem : G.initialAugState ∈ G.beliefASWRegion) :
    G.HasObsBasedASW := by
  rcases hmem with ⟨W, π₁, hq₀W, _, _, _, hWin⟩
  exact ⟨G.ofBeliefStrategy π₁, G.asw_belief_strategy_imp_asw_in_game π₁ (hWin _ hq₀W)⟩

end SupportInvarianceAndTheorem1

end StochasticSensorGame

end Papers.arxiv_2204_01584
