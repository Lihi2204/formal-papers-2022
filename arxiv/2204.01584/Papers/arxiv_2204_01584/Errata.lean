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

public import Papers.arxiv_2204_01584.AlgCorrectness

/-!
# Source Discrepancies and Counterexamples (`arXiv:2204.01584v2`)

Concrete `StochasticSensorGame` instances (satisfying all standing assumptions of Definition 1:
`IsSensorInduced`, `IsEquivClassObs`, `IsAbsorbingGoal`, and `s₀ ∈ o₀`) witnessing the two
mathematical discrepancies recorded for `arXiv:2204.01584v2`:

1. **Belief equivalence class `[q]~` and per-state vs. belief-closed `Win₁^{=1}`**
   (`main_lcss_2022_revision.tex`, Section III, Definition 2, Definition 3, and Lemma 2):
   - **Part 1(a)** (`unrestrictedCounterexGame`): with `[q]~ = {(s', B) | s' ∈ S}`
     (`unrestrictedBeliefClass`), an unreachable losing sink `2` forces
     `unrestrictedAllowBelief G G.initSafeSet {0} = ∅` at `Y₀`, whereas `beliefClass` keeps
     `q₀ ∈ algOutput` and yields an almost-sure winning strategy `optimalStrategy`.
   - **Part 1(b)** (`perStateCounterexGame`): `.q1 1 {1, 2}` is individually almost-sure winning
     under `perStateWitnessStrat`, yet `.q1 1 {1, 2} ∉ algOutput` because no single control action
     avoids the losing sink `3` across `{1, 2}` (`AlgCorrectness.lean` proves `algOutput =
     beliefASWRegion` and completeness when `o₀ = {s₀}`).
2. **Case 3 normalization of Nature's transition function**
   (`main_lcss_2022_revision.tex`, Section III, Definition 2, Case 3):
   - For `k ≥ 2` non-goal successors and `ε ∈ (0, 1)`, `paperCase3TotalMass ε k = ε + k * (1 - ε)`
     exceeds `1` (`one_lt_paperCase3TotalMass`, instantiated on `case3MassCounterexGame`), whereas
     `naturePMF` and `naturePMFWithEps` normalize to genuine `PMF`s summing to `1`.

## Main declarations

- `StochasticSensorGame.unrestrictedBeliefClass`, `StochasticSensorGame.unrestrictedAllowBelief`.
- `unrestrictedCounterexGame`, `unrestrictedCounterexGame_initial_mem_algOutput`,
  `unrestrictedCounterexGame_unrestrictedAllowBelief_empty`.
- `perStateCounterexGame`, `perStateCounterexGame_q0_isAugASW`,
  `perStateCounterexGame_q0_notMem_algOutput`.
- `paperCase3TotalMass`, `one_lt_paperCase3TotalMass`, `case3MassCounterexGame`,
  `case3MassCounterexGame_one_lt_totalMass`.

## Source correspondence

Corresponds to `main_lcss_2022_revision.tex` (`arXiv:2204.01584v2`),
Section III (Definition 2, Definition 3, `[q]_~` / `Allow([q]_~, Y)` / `Prog_1(R, Y)`, and Lemma 2).

Formalizes the compiling counterexamples documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2204_01584

/-! ### Shared Generic Helpers on `StochasticSensorGame` -/

namespace StochasticSensorGame

section CounterexHelpers

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

/-- Unrestricted belief equivalence class `{(s', B) | s' ∈ S}` over all states in `S`. -/
def unrestrictedBeliefClass [Fintype S] (B : Finset S) : Finset (AugState G) :=
  by classical exact Finset.univ.image fun s' : S ↦ AugState.q1 s' B

/-- Allowed action set intersecting `allowState Y (.q1 s' B)` over all states `s' ∈ S` rather than
only belief-consistent states `s' ∈ B`. -/
def unrestrictedAllowBelief [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) : Finset G.P1Act :=
  by classical
  exact Finset.univ.filter fun act₁ : G.P1Act ↦
    ∀ s' : S, AugState.qN s' (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ Y

@[simp]
lemma mem_unrestrictedBeliefClass_iff [Fintype S] (B : Finset S) (q : AugState G) :
    q ∈ G.unrestrictedBeliefClass B ↔ ∃ s' : S, AugState.q1 s' B = q := by
  classical simp [unrestrictedBeliefClass]

@[simp]
lemma mem_unrestrictedAllowBelief_iff [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) (act₁ : G.P1Act) :
    act₁ ∈ G.unrestrictedAllowBelief Y B ↔
      ∀ s' : S, AugState.qN s' (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ Y := by
  classical simp [unrestrictedAllowBelief]

/-- Set-intersection identity showing `unrestrictedAllowBelief` equals the intersection of
`allowState Y q'` over `q' ∈ unrestrictedBeliefClass B`. -/
lemma unrestrictedAllowBelief_eq_biInter [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) :
    (G.unrestrictedAllowBelief Y B : Set G.P1Act) =
      ⋂ q' ∈ G.unrestrictedBeliefClass B, (G.allowState Y q' : Set G.P1Act) := by
  ext act₁
  simp only [Finset.mem_coe, mem_unrestrictedAllowBelief_iff, Set.mem_iInter,
    mem_unrestrictedBeliefClass_iff]
  exact ⟨fun h _ ⟨s', hq⟩ ↦ hq ▸ (G.mem_allowState_q1_iff Y s' B act₁).2 (h s'),
    fun h s' ↦ (G.mem_allowState_q1_iff Y s' B act₁).1 (h (.q1 s' B) ⟨s', rfl⟩)⟩

private lemma postState_eq_singleton_of_pure [Fintype S]
    {s t : S} {a : A} (hP : G.P s a = PMF.pure t) :
    G.postState s a = {t} := by
  classical
  ext s'
  rw [G.mem_postState_iff, hP, Finset.mem_singleton, PMF.pure_apply]
  by_cases h : s' = t <;> simp [h]

variable [Fintype S] [DecidableEq S] [Fintype A]

private lemma qN_sink_notMem_initSafeSet [Nonempty A]
    {z : S} (hzG : z ∉ G.goal) (hzLoop : ∀ a : A, G.postState z a = {z})
    (B' : Finset S) (a : A) (σ : G.SenseAct) :
    AugState.qN z B' a σ ∉ G.initSafeSet := by
  intro hmem
  have hperf : AugState.qN z B' a σ ∈ G.perfP1ASW :=
    G.perfOuterGfp_eq_perfP1ASW ▸ Finset.mem_coe.2 hmem
  obtain ⟨π₁, hasw⟩ := hperf
  let π₂ : G.AugP2Strategy := fun _ _ ↦ PMF.pure (Classical.arbitrary G.P2Act)
  let U : Set (AugState G) :=
    {q | match q with | .q1 s _ | .qN s _ _ _ | .q2 s _ _ => s = z | .qF => False}
  have hinv : ∀ n ≥ 0, ∀ (h : (i : Iic n) → AugState G), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ U →
      ∀ y, G.augStepPMF π₁ π₂ n h y ≠ 0 → y ∈ U := by
    intro n _ h hh y hy
    cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF => rw [hlast] at hh; exact False.elim hh
    | q1 s B =>
      rw [hlast] at hh
      rw [G.augStepPMF_q1 π₁ π₂ n h hlast, ← PMF.mem_support_iff, PMF.support_map,
        Set.mem_image] at hy
      obtain ⟨_, _, rfl⟩ := hy; exact hh
    | qN s B'' a' σ' =>
      rw [hlast] at hh
      have hsz : s = z := hh
      rw [G.augStepPMF_qN π₁ π₂ n h hlast, hsz] at hy
      have hdisjG : Disjoint (G.postState z a') G.goal := by
        rw [hzLoop a', Finset.disjoint_singleton_left]; exact hzG
      rw [G.naturePMF_of_disjoint_goal hdisjG B'' σ', ← PMF.mem_support_iff,
        PMF.support_map, Set.mem_image] at hy
      obtain ⟨s', hs', rfl⟩ := hy
      have hs'post := (G.mem_postState_iff_mem_support z s' a').2 hs'
      rw [hzLoop a'] at hs'post
      exact Finset.mem_singleton.1 hs'post
    | q2 s' B'' σ' =>
      rw [hlast] at hh
      rw [G.augStepPMF_q2 π₁ π₂ n h hlast, ← PMF.mem_support_iff, PMF.support_map,
        Set.mem_image] at hy
      obtain ⟨_, _, rfl⟩ := hy; exact hh
  have havoid1 : G.augPlayMeasure (.qN z B' a σ) π₁ π₂ (avoidFrom 0 {.qF}) = 1 := by
    rw [G.augPlayMeasure_eq_traj]
    exact traj_avoidFrom_eq_one_of_invariant (G.augStepPMF π₁ π₂) {.qF} U
      (Set.disjoint_singleton_right.2 id) 0 hinv
      ((MeasurableEquiv.piUnique _).symm (.qN z B' a σ)) (by simp [U])
  have havoid0 : G.augPlayMeasure (.qN z B' a σ) π₁ π₂ (avoidFrom 0 {.qF}) = 0 :=
    (G.augPlayMeasure_augReachEvent_eq_one_iff _ π₁ π₂).1 (hasw π₂)
  exact one_ne_zero (havoid1.symm.trans havoid0)

private lemma qN_to_sink_notMem_algOutput [Nonempty A]
    {z : S} (hzG : z ∉ G.goal) (hzLoop : ∀ a' : A, G.postState z a' = {z})
    {s : S} {a : A} (hpost : G.postState s a = {z}) (B' : Finset S) (σ : G.SenseAct) :
    AugState.qN s B' a σ ∉ G.algOutput := by
  have hinv := G.algOutput_isBeliefStrategyInvariant G.optimalStrategy
    fun u B h ↦ (G.support_optimalStrategy_of_mem_algOutput h).subset
  intro hqN
  have hq2 : AugState.q2 z B' σ ∈ G.algOutput :=
    hinv.2.1 s B' a σ hqN (.q2 z B' σ) (by
      rw [PMF.mem_support_iff, G.naturePMF_apply_q2_ne_zero_iff, hpost]
      exact ⟨Finset.mem_singleton_self z, hzG⟩)
  let β₀ : G.P2Act := Classical.arbitrary G.P2Act
  set B'' := B' ∩ G.obs z σ.1 β₀.1
  obtain ⟨act₁, hact⟩ := (G.optimalStrategy B'').support_nonempty
  exact G.qN_sink_notMem_initSafeSet hzG hzLoop _ act₁.1 act₁.2
    (G.outerIter_anti (Nat.zero_le _) (hinv.1 z B'' (hinv.2.2 z B' σ hq2 β₀) act₁ hact))

private lemma isAugASW_q1_of_pure_to_goal [Nonempty A]
    (π₁ : G.BeliefStrategy) {s : S} {B : Finset S} {act₀ : G.P1Act}
    (hπ : π₁ B = PMF.pure act₀) (hgoal : G.postState s act₀.1 ⊆ G.goal) :
    G.IsAugASW (.q1 s B) (G.toAugP1Strategy π₁) := by
  intro π₂
  rw [G.augPlayMeasureWith_augReachEvent_eq_one_iff, G.augPlayMeasureWith_eq_traj,
    measure_avoidFrom_eq_iInf]
  refine le_antisymm ((iInf_le _ 2).trans_eq ?_) bot_le
  set π₁' := G.toAugP1Strategy π₁
  set x₀ : (i : Iic 0) → AugState G :=
    (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm (.q1 s B)
  have hx₀ : x₀ ⟨0, mem_Iic.2 le_rfl⟩ = .q1 s B := rfl
  rw [traj_avoidAfter_succ_of_notMem _ 0 1 x₀ (by simp [hx₀])]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : G.augStepPMFWith G.naturePMF π₁' π₂ 0 x₀ y = 0
  · rw [hy, zero_mul]
  · have hy_mem : y ∈ ((G.toAugP1Strategy π₁ 0 x₀).map
        (fun act₁ ↦ AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2)).support :=
      (PMF.mem_support_iff _ _).2 (by rwa [G.augStepPMFWith_q1 G.naturePMF π₁' π₂ 0 x₀ hx₀] at hy)
    rw [G.toAugP1Strategy_q1 π₁ 0 x₀ s B hx₀, hπ, PMF.support_map, Set.mem_image] at hy_mem
    obtain ⟨act₁, hact, rfl⟩ := hy_mem
    have hact_eq : act₁ = act₀ := by simpa using hact
    subst hact_eq
    have hstep1 : Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMFWith G.naturePMF π₁' π₂ m)) 1
        (extendHom 0 x₀ (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2))
        (avoidAfter 1 1 {.qF}) = 0 := by
      rw [traj_avoidAfter_succ_of_notMem _ 1 0 _ (by simp)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = .qF
      · subst hz; rw [traj_avoidAfter_zero_of_mem _ 2 _ (by simp), mul_zero]
      · rw [G.augStepPMFWith_qN G.naturePMF π₁' π₂ 1 _ (extendHom_last 0 x₀ _),
          G.naturePMF_of_subset_goal hgoal _ _, PMF.pure_apply_of_ne _ _ hz, zero_mul]
    rw [hstep1, mul_zero]

private lemma q1_singleton_mem_algOutput_of_to_goal
    {s : S} (act₀ : G.P1Act) (hgoal : G.postState s act₀.1 ⊆ G.goal) :
    AugState.q1 s {s} ∈ G.algOutput := by
  classical
  let W : Finset (AugState G) :=
    {AugState.q1 s {s}, AugState.qN s (G.postBelief {s} act₀.1) act₀.1 act₀.2, AugState.qF}
  have h1 : AugState.qN s (G.postBelief {s} act₀.1) act₀.1 act₀.2 ∈ G.innerIter W 1 := by
    rw [G.innerIter_succ, G.mem_innerStep_iff]
    refine Or.inr (Or.inr (Or.inr ((G.mem_progN_iff _ _ _).2 ?_)))
    have hnat := G.naturePMF_of_subset_goal hgoal (G.postBelief {s} act₀.1) act₀.2
    refine ⟨⟨.qF, by simp, by simp [hnat]⟩, fun q' hq' ↦ ?_⟩
    rw [hnat] at hq'
    have hq'F : q' = .qF := by by_contra hne; exact hq' (PMF.pure_apply_of_ne _ _ hne)
    simp [W, hq'F]
  have h2 : AugState.q1 s {s} ∈ G.innerIter W 2 := by
    rw [G.innerIter_succ, G.mem_innerStep_iff]
    refine Or.inr (Or.inl ((G.mem_prog1_iff _ _ _).2 ⟨Finset.mem_singleton_self s, act₀, ?_, h1⟩))
    rw [G.mem_allowBelief_iff]
    intro s' hs'
    rcases Finset.mem_singleton.1 hs' with rfl
    simp [W]
  have hcard : 2 ≤ Fintype.card (AugState G) := by
    have hsub2 : ({AugState.q1 s {s}, AugState.qF} : Finset (AugState G)).card = 2 :=
      Finset.card_pair (by simp)
    exact hsub2 ▸ Finset.card_le_univ _
  have hsub : W ⊆ G.innerLfp W := by
    intro q hq
    change q ∈ G.innerIter W (Fintype.card (AugState G))
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact G.innerIter_mono_step W hcard h2
    · exact G.innerIter_mono_step W (by omega) h1
    · exact G.qF_mem_innerIter W _
  exact G.subset_algOutput_of_subset_innerLfp hsub (Finset.mem_insert_self _ _)

end CounterexHelpers

end StochasticSensorGame

/-! ### Erratum 1(a): Unrestricted `[q]~` Collapses `Allow([q]~, Y₀)` Under Any Losing Sink -/

section Erratum1a

/-- Three-state deterministic game where state `0` steps to the absorbing goal `1`, while state `2`
is an unreachable absorbing losing sink, with full-state-space sensor distinguishability and known
initial state `s₀ = 0`, `o₀ = {0}`. -/
@[irreducible] def unrestrictedCounterexGame : StochasticSensorGame (Fin 3) (Fin 1) (Fin 3) where
  P | 0, _ => PMF.pure 1 | 1, _ => PMF.pure 1 | 2, _ => PMF.pure 2
  s₀ := 0
  sensorCover i := {i}
  senseActs := {{0, 1, 2}}
  senseActs_nonempty := ⟨{0, 1, 2}, Finset.mem_singleton_self _⟩
  attackActs := {∅}
  attackActs_nonempty := ⟨∅, Finset.mem_singleton_self _⟩
  obsSet := Finset.univ
  obs s σ β := sensorObs (fun i : Fin 3 ↦ ({i} : Finset (Fin 3))) s σ β
  obs_mem_obsSet _ _ _ _ _ := Finset.mem_univ _
  o₀ := {0}
  o₀_mem_obsSet := Finset.mem_univ _
  s₀_mem_o₀ := Finset.mem_singleton_self 0
  goal := {1}

lemma unrestrictedCounterexGame_isSensorInduced :
    unrestrictedCounterexGame.IsSensorInduced := by
  unfold unrestrictedCounterexGame; intro _ _ _ _ _; rfl

lemma unrestrictedCounterexGame_isEquivClassObs :
    unrestrictedCounterexGame.IsEquivClassObs :=
  unrestrictedCounterexGame_isSensorInduced.isEquivClassObs

lemma unrestrictedCounterexGame_isAbsorbingGoal :
    unrestrictedCounterexGame.IsAbsorbingGoal := by
  intro s hs a
  have hg : unrestrictedCounterexGame.goal = {1} := by unfold unrestrictedCounterexGame; rfl
  rw [hg] at hs ⊢
  rcases Finset.mem_singleton.1 hs with rfl
  rw [unrestrictedCounterexGame.postState_eq_singleton_of_pure
    (by unfold unrestrictedCounterexGame; rfl)]

lemma unrestrictedCounterexGame_s0_mem_o0 :
    unrestrictedCounterexGame.s₀ ∈ unrestrictedCounterexGame.o₀ :=
  unrestrictedCounterexGame.s₀_mem_o₀

/-- Witness sensor query action `{0, 1, 2}` in `unrestrictedCounterexGame`. -/
def unrestrictedCounterexSenseAct : unrestrictedCounterexGame.SenseAct :=
  ⟨{0, 1, 2}, by unfold unrestrictedCounterexGame; exact Finset.mem_singleton_self _⟩

/-- In `unrestrictedCounterexGame`, the initial state `q₀ = (0, {0})` lies in `algOutput` (using
the belief-consistent class `beliefClass`). -/
theorem unrestrictedCounterexGame_initial_mem_algOutput :
    unrestrictedCounterexGame.initialAugState ∈ unrestrictedCounterexGame.algOutput := by
  have hinit : unrestrictedCounterexGame.initialAugState = .q1 0 {0} := by
    change AugState.q1 unrestrictedCounterexGame.s₀ unrestrictedCounterexGame.o₀ = .q1 0 {0}
    unfold unrestrictedCounterexGame; rfl
  rw [hinit]
  refine unrestrictedCounterexGame.q1_singleton_mem_algOutput_of_to_goal
    (0, unrestrictedCounterexSenseAct) ?_
  have hg : unrestrictedCounterexGame.goal = {1} := by unfold unrestrictedCounterexGame; rfl
  rw [unrestrictedCounterexGame.postState_eq_singleton_of_pure
    (by unfold unrestrictedCounterexGame; rfl), hg]

/-- Consequently, `optimalStrategy` is belief-based almost-sure winning from `q₀ = (0, {0})` in
`unrestrictedCounterexGame`. -/
theorem unrestrictedCounterexGame_initial_isAugASW :
    unrestrictedCounterexGame.IsAugASW unrestrictedCounterexGame.initialAugState
      (unrestrictedCounterexGame.toAugP1Strategy unrestrictedCounterexGame.optimalStrategy) :=
  unrestrictedCounterexGame.optimalStrategy_is_asw
    unrestrictedCounterexGame.initialAugState unrestrictedCounterexGame_initial_mem_algOutput

/-- Under the unrestricted belief equivalence class `{(s', B) | s' ∈ S}`, the allowed action set at
the initial belief `{0}` in `unrestrictedCounterexGame` is empty even at `Y₀ = initSafeSet`,
despite `q₀` being winning. -/
theorem unrestrictedCounterexGame_unrestrictedAllowBelief_empty :
    unrestrictedCounterexGame.unrestrictedAllowBelief
      unrestrictedCounterexGame.initSafeSet {0} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro act₁ hmem
  have h2 := (unrestrictedCounterexGame.mem_unrestrictedAllowBelief_iff
    unrestrictedCounterexGame.initSafeSet {0} act₁).1 hmem 2
  have hzG : (2 : Fin 3) ∉ unrestrictedCounterexGame.goal := by
    have hg : unrestrictedCounterexGame.goal = {1} := by unfold unrestrictedCounterexGame; rfl
    rw [hg]; decide
  exact unrestrictedCounterexGame.qN_sink_notMem_initSafeSet hzG
    (fun a ↦ unrestrictedCounterexGame.postState_eq_singleton_of_pure
      (by unfold unrestrictedCounterexGame; rfl)) _ act₁.1 act₁.2 h2

end Erratum1a

/-! ### Erratum 1(b): Per-State Definition 3 Reading vs. Belief-Closed `algOutput` -/

section Erratum1b

/-- Four-state game where `0` is an absorbing goal, `3` is an absorbing losing sink, states `1` and
`2` are indistinguishable (`o₀ = {1, 2}`), action `0` wins from `1` but loses from `2`, and action
`1` wins from `2` but loses from `1`. -/
@[irreducible] def perStateCounterexGame : StochasticSensorGame (Fin 4) (Fin 2) (Fin 2) where
  P | 0, _ => PMF.pure 0 | 1, 0 => PMF.pure 0 | 1, 1 => PMF.pure 3
    | 2, 0 => PMF.pure 3 | 2, 1 => PMF.pure 0 | 3, _ => PMF.pure 3
  s₀ := 1
  sensorCover | 0 => {1, 2} | 1 => {0, 3}
  senseActs := {{0}}
  senseActs_nonempty := ⟨{0}, Finset.mem_singleton_self _⟩
  attackActs := {∅}
  attackActs_nonempty := ⟨∅, Finset.mem_singleton_self _⟩
  obsSet := Finset.univ
  obs s σ β :=
    sensorObs (fun i : Fin 2 ↦ match i with | 0 => ({1, 2} : Finset (Fin 4)) | 1 => {0, 3}) s σ β
  obs_mem_obsSet _ _ _ _ _ := Finset.mem_univ _
  o₀ := {1, 2}
  o₀_mem_obsSet := Finset.mem_univ _
  s₀_mem_o₀ := by decide
  goal := {0}

lemma perStateCounterexGame_isSensorInduced :
    perStateCounterexGame.IsSensorInduced := by
  unfold perStateCounterexGame; intro _ _ _ _ _; rfl

lemma perStateCounterexGame_isEquivClassObs :
    perStateCounterexGame.IsEquivClassObs :=
  perStateCounterexGame_isSensorInduced.isEquivClassObs

private lemma perStateCounterexGame_goal : perStateCounterexGame.goal = {0} := by
  unfold perStateCounterexGame; rfl

private lemma perStateCounterexGame_postState_three (a : Fin 2) :
    perStateCounterexGame.postState 3 a = {3} :=
  perStateCounterexGame.postState_eq_singleton_of_pure (by unfold perStateCounterexGame; rfl)

lemma perStateCounterexGame_isAbsorbingGoal :
    perStateCounterexGame.IsAbsorbingGoal := by
  intro s hs a
  rw [perStateCounterexGame_goal] at hs ⊢
  rcases Finset.mem_singleton.1 hs with rfl
  rw [perStateCounterexGame.postState_eq_singleton_of_pure (by unfold perStateCounterexGame; rfl)]

lemma perStateCounterexGame_s0_mem_o0 :
    perStateCounterexGame.s₀ ∈ perStateCounterexGame.o₀ :=
  perStateCounterexGame.s₀_mem_o₀

/-- Unique sensor query action `{0}` in `perStateCounterexGame`. -/
def perStateCounterexSenseAct : perStateCounterexGame.SenseAct :=
  ⟨{0}, by unfold perStateCounterexGame; exact Finset.mem_singleton_self _⟩

/-- Constant belief-based strategy always playing control action `0` and sensor query `{0}`. -/
def perStateWitnessStrat : perStateCounterexGame.BeliefStrategy :=
  fun _ ↦ PMF.pure (0, perStateCounterexSenseAct)

/-- The augmented state `q₀ = .q1 1 {1, 2}` is individually almost-sure winning under the
belief-based strategy `perStateWitnessStrat` (reaching `q_F` in two augmented steps). -/
theorem perStateCounterexGame_q0_isAugASW :
    perStateCounterexGame.IsAugASW (.q1 1 {1, 2})
      (perStateCounterexGame.toAugP1Strategy perStateWitnessStrat) := by
  refine perStateCounterexGame.isAugASW_q1_of_pure_to_goal perStateWitnessStrat rfl ?_
  rw [perStateCounterexGame.postState_eq_singleton_of_pure (by unfold perStateCounterexGame; rfl),
    perStateCounterexGame_goal]

/-- At belief `{1, 2}` in `perStateCounterexGame`, `allowBelief algOutput {1, 2}` is empty because
`a = 0` sends state `2` to sink `3` and `a = 1` sends state `1` to sink `3`. -/
theorem perStateCounterexGame_allowBelief_empty :
    perStateCounterexGame.allowBelief perStateCounterexGame.algOutput {1, 2} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨a, σ⟩ hmem
  have hzG : (3 : Fin 4) ∉ perStateCounterexGame.goal := by
    rw [perStateCounterexGame_goal]; decide
  fin_cases a
  · have h2 := (perStateCounterexGame.mem_allowBelief_iff
      perStateCounterexGame.algOutput {1, 2} (0, σ)).1 hmem 2 (by decide)
    rw [StochasticSensorGame.mem_allowState_q1_iff] at h2
    exact perStateCounterexGame.qN_to_sink_notMem_algOutput hzG
      perStateCounterexGame_postState_three
      (perStateCounterexGame.postState_eq_singleton_of_pure
        (by unfold perStateCounterexGame; rfl)) _ σ h2
  · have h1 := (perStateCounterexGame.mem_allowBelief_iff
      perStateCounterexGame.algOutput {1, 2} (1, σ)).1 hmem 1 (by decide)
    rw [StochasticSensorGame.mem_allowState_q1_iff] at h1
    exact perStateCounterexGame.qN_to_sink_notMem_algOutput hzG
      perStateCounterexGame_postState_three
      (perStateCounterexGame.postState_eq_singleton_of_pure
        (by unfold perStateCounterexGame; rfl)) _ σ h1

/-- Although `.q1 1 {1, 2}` is individually almost-sure winning under the belief-based strategy
`perStateWitnessStrat`, `algOutput` excludes `.q1 1 {1, 2}` because no belief-based strategy wins
uniformly across the belief `{1, 2}`. -/
theorem perStateCounterexGame_q0_notMem_algOutput :
    AugState.q1 1 {1, 2} ∉ perStateCounterexGame.algOutput := by
  intro hmem
  obtain ⟨act₁, hact⟩ := perStateCounterexGame.optimalAllowSet_nonempty_of_mem_algOutput hmem
  have hempty : perStateCounterexGame.optimalAllowSet {1, 2} = ∅ :=
    perStateCounterexGame_allowBelief_empty
  exact Finset.notMem_empty act₁ (hempty ▸ hact)

end Erratum1b

/-! ### Note 2: Unnormalized Case 3 Mass in Definition 2 -/

section Erratum2

/-- Unnormalized total transition mass `ε + k * (1 - ε)` obtained when a Nature state with
`k = |Post_G(s, a) \ F|` non-goal successors assigns `ε` to `q_F` and `1 - ε` to each non-goal
successor `(s', B', σ)`. -/
def paperCase3TotalMass (ε : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ε + (k : ℝ≥0∞) * (1 - ε)

/-- For any `k ≥ 2` non-goal successors and any `ε ∈ (0, 1)`, the unnormalized weights
`paperCase3TotalMass ε k` sum to strictly more than `1`, so they cannot define a probability
distribution. -/
theorem one_lt_paperCase3TotalMass {ε : ℝ≥0∞} {k : ℕ}
    (hk : 2 ≤ k) : 0 < ε → ε < 1 → 1 < paperCase3TotalMass ε k := by
  intro _ hε1
  unfold paperCase3TotalMass
  have hlt1 : 1 - ε < (2 : ℝ≥0∞) * (1 - ε) := by
    rw [two_mul]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (tsub_pos_iff_lt.2 hε1).ne'
  have h2le : (2 : ℝ≥0∞) * (1 - ε) ≤ (k : ℝ≥0∞) * (1 - ε) := by gcongr; exact_mod_cast hk
  calc
    1 = ε + (1 - ε) := (add_tsub_cancel_of_le hε1.le).symm
    _ < ε + (2 : ℝ≥0∞) * (1 - ε) := ENNReal.add_lt_add_left (ne_top_of_lt hε1) hlt1
    _ ≤ ε + (k : ℝ≥0∞) * (1 - ε) := add_le_add_right h2le ε

/-- Uniform 3-state game where state `2` is an absorbing goal, state `1` self-loops, and state `0`
transitions uniformly over `{0, 1, 2}`, giving two non-goal successors `{0, 1}` alongside the goal
successor `2`. -/
@[irreducible] def case3MassCounterexGame : StochasticSensorGame (Fin 3) (Fin 1) (Fin 1) where
  P | 0, _ => uniformFinsetPMF Finset.univ Finset.univ_nonempty
    | 1, _ => PMF.pure 1 | 2, _ => PMF.pure 2
  s₀ := 0
  sensorCover _ := {0, 1, 2}
  senseActs := {{0}}
  senseActs_nonempty := ⟨{0}, Finset.mem_singleton_self _⟩
  attackActs := {∅}
  attackActs_nonempty := ⟨∅, Finset.mem_singleton_self _⟩
  obsSet := Finset.univ
  obs s σ β := sensorObs (fun _ : Fin 1 ↦ ({0, 1, 2} : Finset (Fin 3))) s σ β
  obs_mem_obsSet _ _ _ _ _ := Finset.mem_univ _
  o₀ := {0}
  o₀_mem_obsSet := Finset.mem_univ _
  s₀_mem_o₀ := Finset.mem_singleton_self 0
  goal := {2}

lemma case3MassCounterexGame_isSensorInduced :
    case3MassCounterexGame.IsSensorInduced := by
  unfold case3MassCounterexGame; intro _ _ _ _ _; rfl

lemma case3MassCounterexGame_isEquivClassObs :
    case3MassCounterexGame.IsEquivClassObs :=
  case3MassCounterexGame_isSensorInduced.isEquivClassObs

lemma case3MassCounterexGame_isAbsorbingGoal :
    case3MassCounterexGame.IsAbsorbingGoal := by
  intro s hs a
  have hg : case3MassCounterexGame.goal = {2} := by unfold case3MassCounterexGame; rfl
  rw [hg] at hs ⊢
  rcases Finset.mem_singleton.1 hs with rfl
  rw [case3MassCounterexGame.postState_eq_singleton_of_pure (by unfold case3MassCounterexGame; rfl)]

lemma case3MassCounterexGame_s0_mem_o0 :
    case3MassCounterexGame.s₀ ∈ case3MassCounterexGame.o₀ :=
  case3MassCounterexGame.s₀_mem_o₀

private lemma case3MassCounterexGame_postState_zero :
    case3MassCounterexGame.postState 0 0 = Finset.univ := by
  ext s'
  rw [StochasticSensorGame.mem_postState_iff_mem_support]
  have hP0 : case3MassCounterexGame.P 0 0 =
      uniformFinsetPMF (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty := by
    unfold case3MassCounterexGame; rfl
  rw [hP0, support_uniformFinsetPMF]
  simp

/-- At `(s, a) = (0, 0)`, `Post_G(0, 0) ∩ F = {2}` is nonempty. -/
theorem case3MassCounterexGame_post_inter_goal_nonempty :
    (case3MassCounterexGame.postState 0 0 ∩ case3MassCounterexGame.goal).Nonempty := by
  have hg : case3MassCounterexGame.goal = {2} := by unfold case3MassCounterexGame; rfl
  rw [case3MassCounterexGame_postState_zero, hg]
  exact ⟨2, by decide⟩

/-- At `(s, a) = (0, 0)`, `Post_G(0, 0) \ F = {0, 1}` has cardinality `2`. -/
theorem case3MassCounterexGame_card_post_sdiff_goal :
    (case3MassCounterexGame.postState 0 0 \ case3MassCounterexGame.goal).card = 2 := by
  have hg : case3MassCounterexGame.goal = {2} := by unfold case3MassCounterexGame; rfl
  rw [case3MassCounterexGame_postState_zero, hg]
  decide

/-- In `case3MassCounterexGame`, at `(s, a) = (0, 0)` (which has both goal and non-goal
successors), for every `ε : ℝ≥0∞` with `0 < ε` and `ε < 1`, the unnormalized weights exceed total
mass `1`. -/
theorem case3MassCounterexGame_one_lt_totalMass {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < paperCase3TotalMass ε
      (case3MassCounterexGame.postState 0 0 \ case3MassCounterexGame.goal).card := by
  rw [case3MassCounterexGame_card_post_sdiff_goal]
  exact one_lt_paperCase3TotalMass le_rfl hε0 hε1

/-- Both normalized Nature transition kernels `naturePMF` and `naturePMFWithEps` are genuine
probability mass functions summing to `1` over `AugState`. -/
theorem case3MassCounterexGame_repaired_naturePMF_sum_eq_one
    (ε : ℝ≥0∞) (hε1 : ε ≤ 1) (B' : Finset (Fin 3)) (σ : case3MassCounterexGame.SenseAct) :
    (∑ q : AugState case3MassCounterexGame,
      case3MassCounterexGame.naturePMF 0 B' 0 σ q = 1) ∧
    (∑ q : AugState case3MassCounterexGame,
      case3MassCounterexGame.naturePMFWithEps ε hε1 0 B' 0 σ q = 1) :=
  ⟨sum_pmf_eq_one _, sum_pmf_eq_one _⟩

end Erratum2

end Papers.arxiv_2204_01584
