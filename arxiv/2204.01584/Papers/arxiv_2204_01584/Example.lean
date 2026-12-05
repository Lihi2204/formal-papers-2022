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
public import Papers.arxiv_2204_01584.BeliefReduction

/-!
# Section IV Example: 8-State Stochastic Sensor Game under Three Attack Regimes

Formalization of the concrete 8-state stochastic sensor game and qualitative analysis from
Section IV (Figure 1 in `figures/example_base_graph.tex` and Table 1) of *Synthesizing
Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks*
(`arXiv:2204.01584v2`).

## Main declarations

- `exampleSensorCover`, `exampleSenseActs`, `examplePost`, `exampleGame`, `exampleCase1`,
  `exampleCase2`, `exampleCase3`: MDP transitions, sensors `A..E`, queries `σ0..σ3`, and Cases 1–3.
- `exampleGame_isSensorInduced`, `exampleGame_isEquivClassObs`, `exampleGame_isAbsorbingGoal`,
  `exampleGame_postState`: structural properties of `exampleGame`.
- `exampleGame_not_mem_algOutput_of_state_five`, `exampleGame_s3_not_mem_algOutput`,
  `exampleGame_allowBelief_pair12_eq_empty`, `exampleGame_allowBelief_pair17_eq_empty`:
  shared losing-state lemmas valid across attack sets.
- `exampleCase1_table1`, `exampleCase1_mem_algOutput_iff`, `exampleCase1_optimalAllowSet_s6`,
  `exampleCase2_table1`, `exampleCase2_mem_algOutput_iff`, `exampleCase2_optimalAllowSet_s6`,
  `exampleCase3_table1`, `exampleCase3_mem_algOutput_iff`,
  `exampleCase3_optimalAllowSet_s6_eq_empty`: Table 1 and optimal actions at `s₆` across Cases 1–3.
- `exampleCase1_s6_hasObsBasedASW`, `exampleCase2_s6_hasObsBasedASW`,
  `exampleCase3_s6_not_exists_beliefASW`: end-to-end Problem 1 corollaries from initial state `s₆`.

## Source correspondence

Corresponds to `main_lcss_2022_revision.tex` (`arXiv:2204.01584v2`), Section IV
(`\label{sec:Example}`), Figure 1 (`\label{fig:example_base_game}`,
`figures/example_base_graph.tex`), and Table 1 (`\label{tab:1}`).

See `README.md#formalization-notes` for Section III notes.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2204_01584

/-! ### Part 1: Concrete Model & Structural Properties -/

/-- Sensor coverage `γ : Fin 5 → Finset (Fin 8)` for sensors `A=0, B=1, C=2, D=3, E=4`. -/
def exampleSensorCover : Fin 5 → Finset (Fin 8)
  | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2, 3} | 3 => {4, 5} | 4 => {2, 6, 7}

/-- Sensor query `σ₀ = {A, B}`. -/
def σ0 : Finset (Fin 5) := {0, 1}
/-- Sensor query `σ₁ = {A, C}`. -/
def σ1 : Finset (Fin 5) := {0, 2}
/-- Sensor query `σ₂ = {B}`. -/
def σ2 : Finset (Fin 5) := {1}
/-- Sensor query `σ₃ = {B, E}`. -/
def σ3 : Finset (Fin 5) := {1, 4}

/-- P1's four sensor query actions `Σ = {σ₀, σ₁, σ₂, σ₃}`. -/
def exampleSenseActs : Finset (Finset (Fin 5)) := {σ0, σ1, σ2, σ3}

lemma exampleSenseActs_nonempty : exampleSenseActs.Nonempty := by decide

/-- Successor states `Post_G(s, a)` of the 8-state MDP, with unavailable actions totalized to the
losing sink `s₅ = 5`. -/
def examplePost : Fin 8 → Fin 4 → Finset (Fin 8)
  | 0, 0 | 0, 1 => {0, 1, 2} | 0, 2 => {2, 6} | 0, 3 => {3}
  | 1, 0 | 2, 1 | 4, _ => {4} | 6, 0 => {0, 1, 2, 7} | 7, 1 => {0} | _, _ => {5}

lemma examplePost_nonempty (s : Fin 8) (a : Fin 4) : (examplePost s a).Nonempty := by
  decide +revert

/-- Case 1 attack actions: no sensor attack (`ℬ = {∅}`). -/
def case1AttackActs : Finset (Finset (Fin 5)) := {∅}
/-- Case 2 attack actions: restricted attack on `{B, E}` (`ℬ = {∅, {1}, {4}}`). -/
def case2AttackActs : Finset (Finset (Fin 5)) := {∅, {1}, {4}}
/-- Case 3 attack actions: unrestricted single-sensor attack (`{∅, {0}, {1}, {2}, {3}, {4}}`). -/
def case3AttackActs : Finset (Finset (Fin 5)) := {∅, {0}, {1}, {2}, {3}, {4}}

lemma case1AttackActs_nonempty : case1AttackActs.Nonempty := by decide
lemma case2AttackActs_nonempty : case2AttackActs.Nonempty := by decide
lemma case3AttackActs_nonempty : case3AttackActs.Nonempty := by decide

/-- Concrete 8-state stochastic sensor game for attack set `ℬ` and known initial state `s₀`
(`o₀ = {s₀}`, goal `F = {4}`). -/
def exampleGame (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty) (s₀ : Fin 8) :
    StochasticSensorGame (Fin 8) (Fin 4) (Fin 5) where
  P s a := uniformFinsetPMF (examplePost s a) (examplePost_nonempty s a)
  s₀ := s₀
  sensorCover := exampleSensorCover
  senseActs := exampleSenseActs
  senseActs_nonempty := exampleSenseActs_nonempty
  attackActs := ℬ
  attackActs_nonempty := hℬ
  obsSet := (Finset.univ : Finset (Fin 8)).powerset
  obs := sensorObs exampleSensorCover
  obs_mem_obsSet _ _ _ _ _ := Finset.mem_powerset.2 (Finset.subset_univ _)
  o₀ := {s₀}
  o₀_mem_obsSet := Finset.mem_powerset.2 (Finset.subset_univ _)
  s₀_mem_o₀ := Finset.mem_singleton_self s₀
  goal := {4}

/-- Case 1 game instance (No Attack) from initial state `s₀`. -/
def exampleCase1 (s₀ : Fin 8) : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5) :=
  exampleGame case1AttackActs case1AttackActs_nonempty s₀

/-- Case 2 game instance (Restricted Attack on `{B, E}`) from initial state `s₀`. -/
def exampleCase2 (s₀ : Fin 8) : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5) :=
  exampleGame case2AttackActs case2AttackActs_nonempty s₀

/-- Case 3 game instance (Unrestricted Single-Sensor Attack) from initial state `s₀`. -/
def exampleCase3 (s₀ : Fin 8) : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5) :=
  exampleGame case3AttackActs case3AttackActs_nonempty s₀

section Structural
variable (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty) (s₀ : Fin 8)

/-- `exampleGame` has Boolean sensor-induced observations (`IsSensorInduced`). -/
theorem exampleGame_isSensorInduced : (exampleGame ℬ hℬ s₀).IsSensorInduced := fun _ _ _ _ _ ↦ rfl

/-- `exampleGame` satisfies the equivalence-class observation property (`IsEquivClassObs`). -/
theorem exampleGame_isEquivClassObs : (exampleGame ℬ hℬ s₀).IsEquivClassObs :=
  (exampleGame_isSensorInduced ℬ hℬ s₀).isEquivClassObs

/-- The transition support `postState` of `exampleGame` equals `examplePost`. -/
@[simp] theorem exampleGame_postState (s : Fin 8) (a : Fin 4) :
    (exampleGame ℬ hℬ s₀).postState s a = examplePost s a := by
  ext s'; rw [(exampleGame ℬ hℬ s₀).mem_postState_iff_mem_support]; simp [exampleGame]

/-- Goal state `F = {4}` is absorbing in `exampleGame`. -/
theorem exampleGame_isAbsorbingGoal : (exampleGame ℬ hℬ s₀).IsAbsorbingGoal := fun s hs a ↦ by
  rw [exampleGame_postState, Finset.mem_singleton.1 hs]
  change examplePost 4 a ⊆ {4}; decide +revert

end Structural

/-! ### Part 2: Finite Observation Tables, Opaque-Game Interface & Winning Invariants -/

/-- Predicate selecting augmented states whose underlying true MDP state is `t`. -/
def AugStateHasTrueState {S A Γ : Type*} {G : StochasticSensorGame S A Γ} (t : S) :
    AugState G → Prop
  | .q1 s _ | .qN s _ _ _ | .q2 s _ _ => s = t | .qF => False

private def examplePostBelief (B : Finset (Fin 8)) (a : Fin 4) : Finset (Fin 8) :=
  B.biUnion fun t ↦ examplePost t a

private def coreWinBelief : Fin 12 → Finset (Fin 8)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {4} | 4 => {7} | 5 => {0, 1}
  | 6 => {0, 2} | 7 => {0, 7} | 8 => {1, 4} | 9 => {2, 4} | 10 => {2, 7} | 11 => {0, 2, 7}

private def coreQ2Belief : Fin 4 → Finset (Fin 8)
  | 0 => {0} | 1 => {0, 4} | 2 => {0, 1, 2} | 3 => {0, 1, 2, 4}

private def coreIdxAct : Fin 12 → Fin 4 | 1 | 5 | 8 => 0 | _ => 1

private lemma core_q2_obs (j : Fin 4) {s' : Fin 8} (hs' : s' ∈ coreQ2Belief j) (hne4 : s' ≠ 4)
    {β : Finset (Fin 5)} (hβ : β ∈ case3AttackActs) :
    ∃ i : Fin 12, coreQ2Belief j ∩ sensorObs exampleSensorCover s' σ1 β = coreWinBelief i := by
  decide +revert

private lemma s6_obs_case2 {σ : Finset (Fin 5)} (hσ : σ = σ0 ∨ σ = σ1)
    {s' : Fin 8} (hs' : s' ∈ ({0, 1, 2, 7} : Finset (Fin 8)))
    {β : Finset (Fin 5)} (hβ : β ∈ case2AttackActs) :
    ∃ i : Fin 12, ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' σ β =
      coreWinBelief i := by rcases hσ with rfl | rfl <;> (revert s' hs' β hβ; decide)

private lemma s6_obs_case1_sigma3 {s' : Fin 8} (hs' : s' ∈ ({0, 1, 2, 7} : Finset (Fin 8)))
    {β : Finset (Fin 5)} (hβ : β ∈ case1AttackActs) :
    ∃ i : Fin 12, ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' σ3 β =
      coreWinBelief i := by decide +revert

private structure IsExampleGame (G : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5)) : Prop where
  post_eq : ∀ s a, G.postState s a = examplePost s a
  goal_eq : G.goal = {4}
  cover_eq : G.sensorCover = exampleSensorCover
  obs_eq : G.obs = sensorObs exampleSensorCover
  sense_eq : G.senseActs = exampleSenseActs

private lemma isExampleGame_exampleGame (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ : Fin 8) : IsExampleGame (exampleGame ℬ hℬ s₀) :=
  ⟨exampleGame_postState ℬ hℬ s₀, rfl, rfl, rfl, rfl⟩

section AbstractExample
variable {G : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5)}

private lemma innerIter_subset_innerLfp (W : Finset (AugState G)) :
    ∀ k : ℕ, G.innerIter W k ⊆ G.innerLfp W
  | 0 => Finset.singleton_subset_iff.2 (G.qF_mem_innerLfp W)
  | k + 1 => (G.innerStep_mono Subset.rfl (innerIter_subset_innerLfp W k)).trans_eq
      (G.innerStep_innerLfp W)

private lemma subset_algOutput_of_subset_innerIter {W : Finset (AugState G)} {k : ℕ}
    (hW : W ⊆ G.innerIter W k) : W ⊆ G.algOutput :=
  G.subset_algOutput_of_subset_innerLfp (hW.trans (innerIter_subset_innerLfp W k))

private lemma postBelief_eq_examplePostBelief (hG : IsExampleGame G) (B : Finset (Fin 8))
    (a : Fin 4) : G.postBelief B a = examplePostBelief B a := by
  ext s'; simp [StochasticSensorGame.mem_postBelief_iff, hG.post_eq, examplePostBelief]

private lemma inv_qN_algOutput {s : Fin 8} {B' : Finset (Fin 8)} {a : Fin 4} {σ : G.SenseAct}
    (hqN : .qN s B' a σ ∈ G.algOutput) {q' : AugState G} (hq' : G.naturePMF s B' a σ q' ≠ 0) :
    q' ∈ G.algOutput := by
  have hmem : AugState.qN s B' a σ ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
    change AugState.qN s B' a σ ∈ G.innerLfp G.algOutput; rwa [G.innerLfp_algOutput]
  obtain ⟨_, _, hnotk, hmemk⟩ := exists_min_iter (G.innerIter G.algOutput) _ hmem (by simp)
  rcases (G.mem_innerStep_iff _ _ _).1 hmemk with h1 | h1 | h1 | h1
  · exact absurd h1 hnotk
  · exact False.elim ((G.mem_prog1_iff _ _ _).1 h1)
  · exact False.elim ((G.mem_prog2_iff _ _).1 h1)
  · exact ((G.mem_progN_iff _ _ _).1 h1).2 q' hq'

private lemma inv_q2_algOutput {s' : Fin 8} {B' : Finset (Fin 8)} {σ : G.SenseAct}
    (hq2 : .q2 s' B' σ ∈ G.algOutput) (β : G.P2Act) :
    .q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ G.algOutput := by
  have hmem : AugState.q2 s' B' σ ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
    change AugState.q2 s' B' σ ∈ G.innerLfp G.algOutput; rwa [G.innerLfp_algOutput]
  obtain ⟨k, hkK, hnotk, hmemk⟩ := exists_min_iter (G.innerIter G.algOutput) _ hmem (by simp)
  rcases (G.mem_innerStep_iff _ _ _).1 hmemk with h1 | h1 | h1 | h1
  · exact absurd h1 hnotk
  · exact False.elim ((G.mem_prog1_iff _ _ _).1 h1)
  · rw [← G.innerLfp_algOutput]
    exact G.innerIter_mono_step _ hkK.le ((G.mem_prog2_iff _ (.q2 s' B' σ)).1 h1 β)
  · exact False.elim ((G.mem_progN_iff _ _ _).1 h1)

private lemma examplePost_five_mem {a : Fin 4} {x : Fin 8} (hx : x ∈ examplePost 5 a) : x = 5 := by
  decide +revert

private lemma not_mem_algOutput_of_state_five (hG : IsExampleGame G) {q : AugState G}
    (hq5 : AugStateHasTrueState 5 q) : q ∉ G.algOutput := by
  have hind : ∀ k : ℕ, ∀ u ∈ G.innerIter G.algOutput k, ¬ AugStateHasTrueState 5 u := by
    intro k; induction k with
    | zero =>
      intro u hu hu5; rw [G.innerIter_zero, Finset.mem_singleton] at hu; subst hu; exact hu5
    | succ k ih =>
      intro u hu hu5
      rcases (G.mem_innerStep_iff _ _ _).1 hu with h | h | h | h
      · exact ih u h hu5
      · cases u with
        | q1 s B =>
          change s = 5 at hu5; subst hu5
          obtain ⟨_, _, _, hmem⟩ := (G.mem_prog1_iff _ _ _).1 h; exact ih _ hmem rfl
        | _ => exact (G.mem_prog1_iff _ _ _).1 h
      · cases u with
        | q2 s' B' σ =>
          change s' = 5 at hu5; subst hu5
          obtain ⟨β₀, hβ₀⟩ := G.attackActs_nonempty
          exact ih _ ((G.mem_prog2_iff _ _).1 h ⟨β₀, hβ₀⟩) rfl
        | _ => exact (G.mem_prog2_iff _ _).1 h
      · cases u with
        | qN s B' a σ =>
          change s = 5 at hu5; subst hu5
          obtain ⟨⟨q', hq'R, hpos⟩, _⟩ := (G.mem_progN_iff _ _ _).1 h
          rcases G.eq_qF_or_q2_of_naturePMF_ne_zero hpos with
            ⟨rfl, x, hx⟩ | ⟨x, hxPost, _, rfl⟩
          · rw [hG.post_eq, hG.goal_eq] at hx
            have hx5 := examplePost_five_mem (Finset.mem_inter.1 hx).1
            exact absurd (hx5.symm.trans (Finset.mem_singleton.1 (Finset.mem_inter.1 hx).2))
              (by decide)
          · rw [hG.post_eq] at hxPost; exact ih _ hq'R (examplePost_five_mem hxPost)
        | _ => exact (G.mem_progN_iff _ _ _).1 h
  intro hmem
  have hmem' : q ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
    change q ∈ G.innerLfp G.algOutput; rwa [G.innerLfp_algOutput]
  exact hind _ q hmem' hq5

private structure IsAlgSet (G : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5))
    (Y : Finset (AugState G)) : Prop where
  allow_nonempty : ∀ {s : Fin 8} {B : Finset (Fin 8)}, .q1 s B ∈ Y → (G.allowBelief Y B).Nonempty
  inv_qN : ∀ {s : Fin 8} {B' : Finset (Fin 8)} {a : Fin 4} {σ : G.SenseAct}, .qN s B' a σ ∈ Y →
    ∀ {q' : AugState G}, G.naturePMF s B' a σ q' ≠ 0 → q' ∈ Y
  inv_q2 : ∀ {s' : Fin 8} {B' : Finset (Fin 8)} {σ : G.SenseAct}, .q2 s' B' σ ∈ Y →
    ∀ β : G.P2Act, .q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ Y
  no_five : ∀ {q : AugState G}, AugStateHasTrueState 5 q → q ∉ Y
  gfp : ∀ {W : Finset (AugState G)} {k : ℕ}, W ⊆ G.innerIter W k → W ⊆ Y

private lemma isAlgSet_algOutput (hG : IsExampleGame G) : IsAlgSet G G.algOutput :=
  ⟨fun h ↦ G.optimalAllowSet_nonempty_of_mem_algOutput h, fun h _ hq' ↦ inv_qN_algOutput h hq',
    fun h β ↦ inv_q2_algOutput h β, fun hq ↦ not_mem_algOutput_of_state_five hG hq,
    fun hW ↦ subset_algOutput_of_subset_innerIter hW⟩

private lemma q2_mem_of_qN (hG : IsExampleGame G) {Y : Finset (AugState G)} (hY : IsAlgSet G Y)
    {s s' : Fin 8} {B' : Finset (Fin 8)} {a : Fin 4} {σ : G.SenseAct} (hqN : .qN s B' a σ ∈ Y)
    (hpost : s' ∈ examplePost s a) (hne4 : s' ≠ 4) : .q2 s' B' σ ∈ Y :=
  hY.inv_qN hqN ((G.naturePMF_apply_q2_ne_zero_iff s s' B' a σ).2
    ⟨by rwa [hG.post_eq], by simpa [hG.goal_eq] using hne4⟩)

private lemma allowBelief_eq_empty_of_forced_five (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) {B : Finset (Fin 8)} (hB : ∀ a : Fin 4, ∃ u ∈ B, 5 ∈ examplePost u a) :
    G.allowBelief Y B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro act₁ hallow
  obtain ⟨u, huB, h5⟩ := hB act₁.1
  have hqN := (G.mem_allowState_q1_iff Y u B act₁).1
    ((G.mem_allowBelief_iff Y B act₁).1 hallow u huB)
  exact hY.no_five (q := .q2 5 _ act₁.2) rfl (q2_mem_of_qN hG hY hqN h5 (by decide))

private lemma pair_not_mem_of_allowBelief_empty {Y : Finset (AugState G)} (hY : IsAlgSet G Y)
    {B : Finset (Fin 8)} (hempty : G.allowBelief Y B = ∅) (s : Fin 8) :
    AugState.q1 s B ∉ Y := fun hmem ↦ by
  obtain ⟨act₁, hact₁⟩ := hY.allow_nonempty hmem; rw [hempty] at hact₁
  exact Finset.notMem_empty act₁ hact₁

private lemma s3_not_mem_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) : AugState.q1 3 {3} ∉ Y :=
  pair_not_mem_of_allowBelief_empty hY (allowBelief_eq_empty_of_forced_five hG hY (by decide)) 3

private lemma q1_mem_innerIter_succ {Y : Finset (AugState G)} {k : ℕ} {s : Fin 8}
    {B : Finset (Fin 8)} (hsB : s ∈ B) (act₁ : G.P1Act)
    (hall : ∀ t ∈ B, AugState.qN t (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ Y)
    (hprog : AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ G.innerIter Y k) :
    AugState.q1 s B ∈ G.innerIter Y (k + 1) := by
  rw [G.innerIter_succ, G.mem_innerStep_iff]
  refine Or.inr (Or.inl ((G.mem_prog1_iff _ _ _).2 ⟨hsB, act₁, ?_, hprog⟩))
  rw [G.mem_allowBelief_iff]; exact fun t ht ↦ (G.mem_allowState_q1_iff Y t B act₁).2 (hall t ht)

private lemma q2_mem_innerIter_succ (hG : IsExampleGame G) {Y : Finset (AugState G)} {k : ℕ}
    {s' : Fin 8} {B' : Finset (Fin 8)} {σ : G.SenseAct}
    (hall : ∀ β ∈ G.attackActs,
      AugState.q1 s' (B' ∩ sensorObs exampleSensorCover s' σ.1 β) ∈ G.innerIter Y k) :
    AugState.q2 s' B' σ ∈ G.innerIter Y (k + 1) := by
  rw [G.innerIter_succ, G.mem_innerStep_iff]
  exact Or.inr (Or.inr (Or.inl ((G.mem_prog2_iff _ _).2 fun β ↦ hG.obs_eq ▸ hall β.1 β.2)))

private lemma qN_mem_innerIter_succ (hG : IsExampleGame G) {Y : Finset (AugState G)} {k : ℕ}
    (hqFY : .qF ∈ Y) {s : Fin 8} {B' : Finset (Fin 8)} {a : Fin 4} (σ : G.SenseAct)
    (hprog : (4 ∈ examplePost s a) ∨
      ∃ x ∈ examplePost s a, x ≠ 4 ∧ AugState.q2 x B' σ ∈ G.innerIter Y k)
    (hsafe : ∀ x ∈ examplePost s a, x ≠ 4 → AugState.q2 x B' σ ∈ Y) :
    AugState.qN s B' a σ ∈ G.innerIter Y (k + 1) := by
  rw [G.innerIter_succ, G.mem_innerStep_iff]
  refine Or.inr (Or.inr (Or.inr ((G.mem_progN_iff _ _ _).2 ⟨?_, ?_⟩)))
  · rcases hprog with h4 | ⟨x, hxPost, hne4, hxR⟩
    · refine ⟨.qF, G.qF_mem_innerIter Y k, ?_⟩
      rw [G.naturePMF_qF_ne_zero_iff, hG.post_eq, hG.goal_eq]
      exact ⟨4, Finset.mem_inter.2 ⟨h4, Finset.mem_singleton_self 4⟩⟩
    · refine ⟨.q2 x B' σ, hxR, ?_⟩
      rw [G.naturePMF_apply_q2_ne_zero_iff, hG.post_eq, hG.goal_eq]
      exact ⟨hxPost, by simpa using hne4⟩
  · intro q' hpos
    rcases G.eq_qF_or_q2_of_naturePMF_ne_zero hpos with ⟨rfl, _⟩ | ⟨x, hxPost, hxGoal, rfl⟩
    · exact hqFY
    · rw [hG.post_eq] at hxPost; rw [hG.goal_eq] at hxGoal
      exact hsafe x hxPost (by simpa using hxGoal)

private def sigma1Act (hG : IsExampleGame G) : G.SenseAct :=
  ⟨σ1, hG.sense_eq ▸ (by decide : σ1 ∈ exampleSenseActs)⟩

private def IsCoreQN (s : Fin 8) (B' : Finset (Fin 8)) (a : Fin 4) : Prop :=
  (examplePost s a = {4} ∧ (B' = {4} ∨ ∃ j : Fin 4, B' = coreQ2Belief j)) ∨
  (s = 0 ∧ (a = 0 ∨ a = 1) ∧ (B' = coreQ2Belief 2 ∨ B' = coreQ2Belief 3)) ∨
  (s = 7 ∧ a = 1 ∧ ∃ j : Fin 4, B' = coreQ2Belief j)

private def coreWinPred (hG : IsExampleGame G) : AugState G → Prop
  | .qF => True
  | .q1 s B => (∃ i : Fin 12, B = coreWinBelief i) ∧ s ∈ B
  | .q2 s' B' σ => σ = sigma1Act hG ∧ (∃ j : Fin 4, B' = coreQ2Belief j) ∧ s' ∈ B' ∧ s' ≠ 4
  | .qN s B' a σ => σ = sigma1Act hG ∧ IsCoreQN s B' a

private def coreWinSet (hG : IsExampleGame G) : Finset (AugState G) := by
  classical exact Finset.univ.filter (coreWinPred hG)

private lemma mem_coreWinSet_iff (hG : IsExampleGame G) (q : AugState G) :
    q ∈ coreWinSet hG ↔ coreWinPred hG q := by classical simp [coreWinSet]

private lemma core_idx_allow (i : Fin 12) {t : Fin 8} (ht : t ∈ coreWinBelief i) :
    IsCoreQN t (examplePostBelief (coreWinBelief i) (coreIdxAct i)) (coreIdxAct i) := by
  unfold IsCoreQN; decide +revert

private lemma coreWinSet_subset_innerIter_of_superset (hG : IsExampleGame G)
    (hℬ : G.attackActs ⊆ case3AttackActs) {Z : Finset (AugState G)} (hWZ : coreWinSet hG ⊆ Z) :
    coreWinSet hG ⊆ G.innerIter Z 8 := by
  refine Subset.trans ?_ (G.innerIter_mono_set hWZ 8)
  set W := coreWinSet hG; set σ₁ := sigma1Act hG
  have hσ₁ : σ₁.1 = σ1 := rfl
  have hmono := G.innerIter_mono_step W
  have hqFW : AugState.qF ∈ W := (mem_coreWinSet_iff hG .qF).2 trivial
  have hAllow : ∀ (i : Fin 12) (t : Fin 8), t ∈ coreWinBelief i →
      AugState.qN t (G.postBelief (coreWinBelief i) (coreIdxAct i)) (coreIdxAct i) σ₁ ∈ W :=
    fun i t ht ↦ by rw [postBelief_eq_examplePostBelief hG, mem_coreWinSet_iff]; exact
      ⟨rfl, core_idx_allow i ht⟩
  have hR1 : ∀ s B' a, examplePost s a = {4} → AugState.qN s B' a σ₁ ∈ G.innerIter W 1 :=
    fun s B' a hpost4 ↦ qN_mem_innerIter_succ hG hqFW σ₁ (Or.inl (by rw [hpost4]; decide))
      fun x hx hne4 ↦ absurd (Finset.mem_singleton.1 (hpost4 ▸ hx)) hne4
  have hR2 : ∀ (i : Fin 12) (s : Fin 8), s ∈ coreWinBelief i →
      (s = 1 ∨ s = 2 ∨ s = 4) → AugState.q1 s (coreWinBelief i) ∈ G.innerIter W 2 := by
    intro i s hs hs124
    have hpost4 : examplePost s (coreIdxAct i) = {4} := by revert i s hs hs124; decide
    exact q1_mem_innerIter_succ hs (coreIdxAct i, σ₁) (hAllow i) (hR1 s _ _ hpost4)
  have hR3 : ∀ (j : Fin 4) (s' : Fin 8), s' ∈ coreQ2Belief j → (s' = 1 ∨ s' = 2) →
      AugState.q2 s' (coreQ2Belief j) σ₁ ∈ G.innerIter W 3 := fun j s' hs'B' hs' ↦
    q2_mem_innerIter_succ hG fun β hβ ↦ by
      rw [hσ₁]
      obtain ⟨i, hi⟩ := core_q2_obs j hs'B' (by rcases hs' with rfl | rfl <;> decide) (hℬ hβ)
      rw [hi]
      exact hR2 i s' (hi ▸ Finset.mem_inter.2 ⟨hs'B', self_mem_sensorObs _ _ _ _⟩)
        (hs'.imp id Or.inl)
  have hR4 : ∀ (B' : Finset (Fin 8)) (a : Fin 4),
      (a = 0 ∨ a = 1) → (B' = coreQ2Belief 2 ∨ B' = coreQ2Belief 3) →
      AugState.qN 0 B' a σ₁ ∈ G.innerIter W 4 := by
    intro B' a ha hB'
    have h1post : (1 : Fin 8) ∈ examplePost 0 a := by rcases ha with rfl | rfl <;> decide
    obtain ⟨j, hjB, hj23⟩ : ∃ j : Fin 4, B' = coreQ2Belief j ∧ (j = 2 ∨ j = 3) :=
      hB'.elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
    subst hjB
    have h1j : (1 : Fin 8) ∈ coreQ2Belief j := by rcases hj23 with rfl | rfl <;> decide
    refine qN_mem_innerIter_succ hG hqFW σ₁
      (Or.inr ⟨1, h1post, by decide, hR3 j 1 h1j (Or.inl rfl)⟩) fun x hx hne4 ↦ ?_
    rw [mem_coreWinSet_iff]
    exact ⟨rfl, ⟨j, rfl⟩, (by decide : ∀ (u v : Fin 4) (y : Fin 8),
      (u = 2 ∨ u = 3) → (v = 0 ∨ v = 1) → y ∈ examplePost 0 v → y ∈ coreQ2Belief u) j a x
      hj23 ha hx, hne4⟩
  have hR5 : ∀ i : Fin 12, (0 : Fin 8) ∈ coreWinBelief i →
      AugState.q1 0 (coreWinBelief i) ∈ G.innerIter W 5 := fun i h0 ↦ by
    have hc : (coreIdxAct i = 0 ∨ coreIdxAct i = 1) ∧
        (examplePostBelief (coreWinBelief i) (coreIdxAct i) = coreQ2Belief 2 ∨
         examplePostBelief (coreWinBelief i) (coreIdxAct i) = coreQ2Belief 3) := by
      revert i h0; decide
    refine q1_mem_innerIter_succ h0 (coreIdxAct i, σ₁) (hAllow i) ?_
    change AugState.qN 0 (G.postBelief (coreWinBelief i) (coreIdxAct i)) (coreIdxAct i) σ₁ ∈ _
    rw [postBelief_eq_examplePostBelief hG]; exact hR4 _ _ hc.1 hc.2
  have hR6 : ∀ j : Fin 4, AugState.q2 0 (coreQ2Belief j) σ₁ ∈ G.innerIter W 6 := fun j ↦
    q2_mem_innerIter_succ hG fun β hβ ↦ by
      rw [hσ₁]
      have h0j : (0 : Fin 8) ∈ coreQ2Belief j := by revert j; decide
      obtain ⟨i, hi⟩ := core_q2_obs j h0j (by decide) (hℬ hβ)
      rw [hi]; exact hR5 i (hi ▸ Finset.mem_inter.2 ⟨h0j, self_mem_sensorObs _ _ _ _⟩)
  have hR7 : ∀ j : Fin 4, AugState.qN 7 (coreQ2Belief j) 1 σ₁ ∈ G.innerIter W 7 := fun j ↦ by
    refine qN_mem_innerIter_succ hG hqFW σ₁
      (Or.inr ⟨0, by decide, by decide, hR6 j⟩) fun x hx hne4 ↦ ?_
    have hx0 : x = 0 := by revert x hx; decide
    subst hx0; rw [mem_coreWinSet_iff]; exact ⟨rfl, ⟨j, rfl⟩, by revert j; decide, hne4⟩
  have hR8 : ∀ i : Fin 12, (7 : Fin 8) ∈ coreWinBelief i →
      AugState.q1 7 (coreWinBelief i) ∈ G.innerIter W 8 := fun i h7 ↦ by
    obtain ⟨ha1, j, hj⟩ : coreIdxAct i = 1 ∧
        ∃ j : Fin 4, examplePostBelief (coreWinBelief i) 1 = coreQ2Belief j := by
      revert i h7; decide
    refine q1_mem_innerIter_succ h7 (coreIdxAct i, σ₁) (hAllow i) ?_
    change AugState.qN 7 (G.postBelief (coreWinBelief i) (coreIdxAct i)) (coreIdxAct i) σ₁ ∈ _
    rw [postBelief_eq_examplePostBelief hG, ha1, hj]; exact hR7 j
  intro q hq; rw [mem_coreWinSet_iff] at hq
  cases q with
  | qF => exact G.qF_mem_innerIter W 8
  | q1 s B =>
    obtain ⟨⟨i, rfl⟩, hs⟩ := hq
    have hs_cases : (s = 1 ∨ s = 2 ∨ s = 4) ∨ s = 0 ∨ s = 7 := by revert i s hs; decide
    rcases hs_cases with h124 | rfl | rfl
    · exact hmono (by decide : 2 ≤ 8) (hR2 i s hs h124)
    · exact hmono (by decide : 5 ≤ 8) (hR5 i hs)
    · exact hR8 i hs
  | q2 s' B' σ =>
    obtain ⟨rfl, ⟨j, rfl⟩, hs'B', hne4⟩ := hq
    have hs'_cases : s' = 0 ∨ (s' = 1 ∨ s' = 2) := by revert j s' hs'B' hne4; decide
    rcases hs'_cases with rfl | h12
    · exact hmono (by decide : 6 ≤ 8) (hR6 j)
    · exact hmono (by decide : 3 ≤ 8) (hR3 j s' hs'B' h12)
  | qN s B' a σ =>
    obtain ⟨rfl, ⟨h4, _⟩ | ⟨rfl, ha, hB'⟩ | ⟨rfl, rfl, ⟨j, rfl⟩⟩⟩ := hq
    · exact hmono (by decide : 1 ≤ 8) (hR1 s B' a h4)
    · exact hmono (by decide : 4 ≤ 8) (hR4 B' a ha hB')
    · exact hmono (by decide : 7 ≤ 8) (hR7 j)

private lemma coreWinBelief_mem_of_subset_case3 (hG : IsExampleGame G)
    {Y : Finset (AugState G)} (hY : IsAlgSet G Y) (hℬ : G.attackActs ⊆ case3AttackActs)
    (i : Fin 12) {s : Fin 8} (hs : s ∈ coreWinBelief i) :
    AugState.q1 s (coreWinBelief i) ∈ Y :=
  hY.gfp (coreWinSet_subset_innerIter_of_superset hG hℬ Subset.rfl)
    ((mem_coreWinSet_iff hG _).2 ⟨⟨i, rfl⟩, hs⟩)

private def extS6Set (hG : IsExampleGame G) (σ : G.SenseAct) : Finset (AugState G) := by
  classical
  exact coreWinSet hG ∪
    {.q1 6 {6}, .qN 6 {0, 1, 2, 7} 0 σ,
     .q2 0 {0, 1, 2, 7} σ, .q2 1 {0, 1, 2, 7} σ, .q2 2 {0, 1, 2, 7} σ, .q2 7 {0, 1, 2, 7} σ}

private lemma s6_action_mem_allowBelief (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs ⊆ case3AttackActs) (σ : G.SenseAct)
    (hobs : ∀ s' ∈ ({0, 1, 2, 7} : Finset (Fin 8)), ∀ β ∈ G.attackActs,
      ∃ i : Fin 12,
        ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' σ.1 β =
          coreWinBelief i) :
    AugState.q1 6 {6} ∈ Y ∧ ((0 : Fin 4), σ) ∈ G.allowBelief Y {6} := by
  classical
  set Z := extS6Set hG σ
  have hWZ : coreWinSet hG ⊆ Z := Finset.subset_union_left
  have hcore8 := coreWinSet_subset_innerIter_of_superset hG hℬ hWZ
  have hmono := G.innerIter_mono_step Z
  have hqFZ : AugState.qF ∈ Z := hWZ ((mem_coreWinSet_iff hG .qF).2 trivial)
  have hq2_9 : ∀ s' ∈ ({0, 1, 2, 7} : Finset (Fin 8)),
      AugState.q2 s' {0, 1, 2, 7} σ ∈ G.innerIter Z 9 := fun s' hs' ↦
    q2_mem_innerIter_succ hG fun β hβ ↦ by
      obtain ⟨i, hi⟩ := hobs s' hs' β hβ; rw [hi]
      exact hcore8 ((mem_coreWinSet_iff hG _).2
        ⟨⟨i, rfl⟩, hi ▸ Finset.mem_inter.2 ⟨hs', self_mem_sensorObs _ _ _ _⟩⟩)
  have hqN_10 : AugState.qN 6 {0, 1, 2, 7} 0 σ ∈ G.innerIter Z 10 := by
    refine qN_mem_innerIter_succ hG hqFZ σ
      (Or.inr ⟨1, by decide, by decide, hq2_9 1 (by decide)⟩) fun x hx _ ↦ ?_
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 7 := by revert x hx; decide
    refine Finset.subset_union_right ?_; rcases hx_cases with rfl | rfl | rfl | rfl <;> simp
  have hpost6 : G.postBelief {6} 0 = {0, 1, 2, 7} := by
    rw [postBelief_eq_examplePostBelief hG]; decide
  have hq1_11 : AugState.q1 6 {6} ∈ G.innerIter Z 11 := by
    refine q1_mem_innerIter_succ (by decide) (0, σ) (fun t ht ↦ ?_) ?_
    · rw [Finset.mem_singleton.1 ht, hpost6]; exact Finset.subset_union_right (by simp)
    · change AugState.qN 6 (G.postBelief {6} 0) 0 σ ∈ G.innerIter Z 10; rwa [hpost6]
  have hZ11 : Z ⊆ G.innerIter Z 11 := fun q hq ↦ by
    rcases Finset.mem_union.1 hq with hcore | hextra
    · exact hmono (by decide : 8 ≤ 11) (hcore8 hcore)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hextra
      rcases hextra with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq1_11
      · exact hmono (by decide : 10 ≤ 11) hqN_10
      · exact hmono (by decide : 9 ≤ 11) (hq2_9 0 (by decide))
      · exact hmono (by decide : 9 ≤ 11) (hq2_9 1 (by decide))
      · exact hmono (by decide : 9 ≤ 11) (hq2_9 2 (by decide))
      · exact hmono (by decide : 9 ≤ 11) (hq2_9 7 (by decide))
  have hZY : Z ⊆ Y := hY.gfp hZ11
  refine ⟨hZY (Finset.subset_union_right (by simp)), (G.mem_allowBelief_iff _ _ _).2 fun t ht ↦ ?_⟩
  rw [Finset.mem_singleton.1 ht, G.mem_allowState_q1_iff, hpost6]
  exact hZY (Finset.subset_union_right (by simp))

private lemma s6_allow_imp_a_eq_zero (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) {act₁ : G.P1Act} (hallow : act₁ ∈ G.allowBelief Y {6}) :
    act₁.1 = 0 := by
  by_contra hne0
  have hqN := (G.mem_allowState_q1_iff Y 6 {6} act₁).1
    ((G.mem_allowBelief_iff Y {6} act₁).1 hallow 6 (by decide))
  have h5 : (5 : Fin 8) ∈ examplePost 6 act₁.1 := by generalize act₁.1 = a at hne0 ⊢; decide +revert
  exact hY.no_five (q := .q2 5 _ act₁.2) rfl (q2_mem_of_qN hG hY hqN h5 (by decide))

private lemma s6_not_mem_allowBelief_of_bad_obs (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) {σ : G.SenseAct} {s' : Fin 8}
    (hs' : s' ∈ ({0, 1, 2, 7} : Finset (Fin 8))) {β₀ : Finset (Fin 5)} (hβ₀ : β₀ ∈ G.attackActs)
    (hbad : ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' σ.1 β₀ = {1, 2} ∨
      ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' σ.1 β₀ = {1, 7}) :
    ((0 : Fin 4), σ) ∉ G.allowBelief Y {6} := fun hallow ↦ by
  have hqN : AugState.qN 6 (G.postBelief {6} 0) 0 σ ∈ Y :=
    (G.mem_allowState_q1_iff Y 6 {6} (0, σ)).1
      ((G.mem_allowBelief_iff Y {6} (0, σ)).1 hallow 6 (by decide))
  have hpost6 : G.postBelief {6} 0 = {0, 1, 2, 7} := by
    rw [postBelief_eq_examplePostBelief hG]; decide
  rw [hpost6] at hqN
  have hne4 : s' ≠ 4 := (by decide : ∀ u ∈ ({0, 1, 2, 7} : Finset (Fin 8)), u ≠ 4) s' hs'
  have hq1 := hY.inv_q2 (q2_mem_of_qN hG hY hqN hs' hne4) ⟨β₀, hβ₀⟩
  rw [hG.obs_eq] at hq1
  rcases hbad with h12 | h17
  · exact pair_not_mem_of_allowBelief_empty hY
      (allowBelief_eq_empty_of_forced_five hG hY (by decide)) s' (h12 ▸ hq1)
  · exact pair_not_mem_of_allowBelief_empty hY
      (allowBelief_eq_empty_of_forced_five hG hY (by decide)) s' (h17 ▸ hq1)

private lemma sense_cases_of_senseAct (hG : IsExampleGame G) (σ : G.SenseAct) :
    σ.1 = σ0 ∨ σ.1 = σ1 ∨ σ.1 = σ2 ∨ σ.1 = σ3 := by
  have hmem : σ.1 ∈ exampleSenseActs := hG.sense_eq ▸ σ.2
  generalize σ.1 = u at hmem ⊢; revert u hmem; decide

private lemma s6_allow_mem_of_no_bad_obs (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) {S : Finset (Finset (Fin 5))} {act₁ : G.P1Act}
    (hallow : act₁ ∈ G.allowBelief Y {6})
    (hcheck : ∀ u ∈ exampleSenseActs, u ∉ S →
      ∃ s' ∈ ({0, 1, 2, 7} : Finset (Fin 8)), ∃ β₀ ∈ G.attackActs,
        ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' u β₀ = {1, 2} ∨
        ({0, 1, 2, 7} : Finset (Fin 8)) ∩ sensorObs exampleSensorCover s' u β₀ = {1, 7}) :
    act₁.1 = 0 ∧ act₁.2.1 ∈ S := by
  have ha0 := s6_allow_imp_a_eq_zero hG hY hallow
  refine ⟨ha0, by_contra fun hnot ↦ ?_⟩
  obtain ⟨s', hs', β₀, hβ₀, hbad⟩ := hcheck act₁.2.1 (hG.sense_eq ▸ act₁.2.2) hnot
  have hallow0 : ((0 : Fin 4), act₁.2) ∈ G.allowBelief Y {6} := by
    rcases act₁ with ⟨a, σ⟩; dsimp at ha0; subst ha0; exact hallow
  exact s6_not_mem_allowBelief_of_bad_obs hG hY hs' hβ₀ hbad hallow0

private lemma optimalAllowSet_s6_case1_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs = case1AttackActs) (act₁ : G.P1Act) :
    act₁ ∈ G.allowBelief Y {6} ↔
      act₁.1 = 0 ∧ act₁.2.1 ∈ ({σ0, σ1, σ3} : Finset (Finset (Fin 5))) := by
  have hsub3 : G.attackActs ⊆ case3AttackActs := by rw [hℬ]; decide
  have hsub2 : G.attackActs ⊆ case2AttackActs := by rw [hℬ]; decide
  refine ⟨fun hallow ↦ s6_allow_mem_of_no_bad_obs hG hY hallow (by rw [hℬ]; decide), ?_⟩
  rintro ⟨ha0, hσ⟩
  rcases act₁ with ⟨a, σ⟩; dsimp at ha0 hσ; subst ha0
  have hc : (σ.1 = σ0 ∨ σ.1 = σ1) ∨ σ.1 = σ3 := by generalize σ.1 = u at hσ ⊢; revert u hσ; decide
  rcases hc with h01 | h3
  · exact (s6_action_mem_allowBelief hG hY hsub3 σ fun s' hs' β hβ ↦
      s6_obs_case2 h01 hs' (hsub2 hβ)).2
  · exact (s6_action_mem_allowBelief hG hY hsub3 σ fun s' hs' β hβ ↦
      h3 ▸ s6_obs_case1_sigma3 hs' (hℬ ▸ hβ)).2

private lemma optimalAllowSet_s6_case2_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs = case2AttackActs) (act₁ : G.P1Act) :
    act₁ ∈ G.allowBelief Y {6} ↔
      act₁.1 = 0 ∧ act₁.2.1 ∈ ({σ0, σ1} : Finset (Finset (Fin 5))) := by
  have hsub3 : G.attackActs ⊆ case3AttackActs := by rw [hℬ]; decide
  refine ⟨fun hallow ↦ s6_allow_mem_of_no_bad_obs hG hY hallow (by rw [hℬ]; decide), ?_⟩
  rintro ⟨ha0, hσ⟩
  rcases act₁ with ⟨a, σ⟩; dsimp at ha0 hσ; subst ha0
  have h01 : σ.1 = σ0 ∨ σ.1 = σ1 := by generalize σ.1 = u at hσ ⊢; revert u hσ; decide
  exact (s6_action_mem_allowBelief hG hY hsub3 σ fun s' hs' β hβ ↦
    s6_obs_case2 h01 hs' (hℬ ▸ hβ)).2

private lemma allowBelief_s6_case3_eq_empty_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs = case3AttackActs) :
    G.allowBelief Y {6} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro act₁ hallow
  exact Finset.notMem_empty _
    (s6_allow_mem_of_no_bad_obs hG hY (S := ∅) hallow (by rw [hℬ]; decide)).2

private lemma singleton_mem_case12_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs ⊆ case2AttackActs) (s : Fin 8) :
    AugState.q1 s {s} ∈ Y ↔ s ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) := by
  have hsub3 : G.attackActs ⊆ case3AttackActs := hℬ.trans (by decide)
  have hs_all : s ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) ∨ s = 3 ∨ s = 5 := by revert s; decide
  rcases hs_all with hwin | rfl | rfl
  · refine iff_of_true ?_ hwin
    have hc : s = 6 ∨ ∃ i : Fin 12, {s} = coreWinBelief i ∧ s ∈ coreWinBelief i := by
      revert s hwin; decide
    rcases hc with rfl | ⟨i, hB, hs⟩
    · exact (s6_action_mem_allowBelief hG hY hsub3 (sigma1Act hG) fun s' hs' β hβ ↦
        s6_obs_case2 (Or.inr rfl) hs' (hℬ hβ)).1
    · exact hB.symm ▸ coreWinBelief_mem_of_subset_case3 hG hY hsub3 i hs
  · exact iff_of_false (s3_not_mem_aux hG hY) (by decide)
  · exact iff_of_false (hY.no_five rfl) (by decide)

private lemma singleton_table_case12_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs ⊆ case2AttackActs) {s : Fin 8} (hs4 : s ≠ 4) :
    AugState.q1 s {s} ∈ Y ↔ s ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8)) :=
  (singleton_mem_case12_aux hG hY hℬ s).trans
    ((by decide : ∀ x : Fin 8, x ≠ 4 →
      (x ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) ↔ x ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8)))) s hs4)

private lemma singleton_mem_case3_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs = case3AttackActs) (s : Fin 8) :
    AugState.q1 s {s} ∈ Y ↔ s ∈ ({0, 1, 2, 4, 7} : Finset (Fin 8)) := by
  have hs_all : s ∈ ({0, 1, 2, 4, 7} : Finset (Fin 8)) ∨ s = 3 ∨ s = 5 ∨ s = 6 := by
    revert s; decide
  rcases hs_all with hwin | rfl | rfl | rfl
  · obtain ⟨i, hB, hs⟩ : ∃ i : Fin 12, {s} = coreWinBelief i ∧ s ∈ coreWinBelief i := by
      revert s hwin; decide
    exact iff_of_true (hB.symm ▸ coreWinBelief_mem_of_subset_case3 hG hY hℬ.le i hs) hwin
  · exact iff_of_false (s3_not_mem_aux hG hY) (by decide)
  · exact iff_of_false (hY.no_five rfl) (by decide)
  · exact iff_of_false
      (pair_not_mem_of_allowBelief_empty hY (allowBelief_s6_case3_eq_empty_aux hG hY hℬ) 6)
      (by decide)

private lemma singleton_table_case3_aux (hG : IsExampleGame G) {Y : Finset (AugState G)}
    (hY : IsAlgSet G Y) (hℬ : G.attackActs = case3AttackActs) {s : Fin 8} (hs4 : s ≠ 4) :
    AugState.q1 s {s} ∈ Y ↔ s ∈ ({0, 1, 2, 7} : Finset (Fin 8)) :=
  (singleton_mem_case3_aux hG hY hℬ s).trans
    ((by decide : ∀ x : Fin 8, x ≠ 4 →
      (x ∈ ({0, 1, 2, 4, 7} : Finset (Fin 8)) ↔ x ∈ ({0, 1, 2, 7} : Finset (Fin 8)))) s hs4)

end AbstractExample

/-! ### Part 3: Public Theorems — Shared Losing States, Table 1 & Problem 1 Corollaries -/

/-- No augmented state with true MDP state `s₅ = 5` belongs to `algOutput`. -/
theorem exampleGame_not_mem_algOutput_of_state_five (ℬ : Finset (Finset (Fin 5)))
    (hℬ : ℬ.Nonempty) (s₀ : Fin 8) {q : AugState (exampleGame ℬ hℬ s₀)}
    (hq : AugStateHasTrueState 5 q) : q ∉ (exampleGame ℬ hℬ s₀).algOutput :=
  not_mem_algOutput_of_state_five (isExampleGame_exampleGame ℬ hℬ s₀) hq

/-- State `s₅ = 5` with known belief `{5}` is losing under any nonempty attack set `ℬ`. -/
theorem exampleGame_s5_not_mem_algOutput (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ : Fin 8) : AugState.q1 5 {5} ∉ (exampleGame ℬ hℬ s₀).algOutput :=
  exampleGame_not_mem_algOutput_of_state_five ℬ hℬ s₀ rfl

/-- State `s₃ = 3` with known belief `{3}` is losing under any nonempty attack set `ℬ`. -/
theorem exampleGame_s3_not_mem_algOutput (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ : Fin 8) : AugState.q1 3 {3} ∉ (exampleGame ℬ hℬ s₀).algOutput :=
  s3_not_mem_aux (isExampleGame_exampleGame ℬ hℬ s₀)
    (isAlgSet_algOutput (isExampleGame_exampleGame ℬ hℬ s₀))

/-- At belief `{1, 2}`, P1 has no allowed action (`allowBelief algOutput {1, 2} = ∅`). -/
theorem exampleGame_allowBelief_pair12_eq_empty (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ : Fin 8) :
    (exampleGame ℬ hℬ s₀).allowBelief (exampleGame ℬ hℬ s₀).algOutput {1, 2} = ∅ :=
  allowBelief_eq_empty_of_forced_five (isExampleGame_exampleGame ℬ hℬ s₀)
    (isAlgSet_algOutput (isExampleGame_exampleGame ℬ hℬ s₀)) (by decide)

/-- Neither `(s₁, {s₁, s₂})` nor `(s₂, {s₁, s₂})` belongs to `algOutput`. -/
theorem exampleGame_pair12_not_mem_algOutput (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ s : Fin 8) : AugState.q1 s {1, 2} ∉ (exampleGame ℬ hℬ s₀).algOutput :=
  pair_not_mem_of_allowBelief_empty (isAlgSet_algOutput (isExampleGame_exampleGame ℬ hℬ s₀))
    (exampleGame_allowBelief_pair12_eq_empty ℬ hℬ s₀) s

/-- At belief `{1, 7}`, P1 has no allowed action (`allowBelief algOutput {1, 7} = ∅`). -/
theorem exampleGame_allowBelief_pair17_eq_empty (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ : Fin 8) :
    (exampleGame ℬ hℬ s₀).allowBelief (exampleGame ℬ hℬ s₀).algOutput {1, 7} = ∅ :=
  allowBelief_eq_empty_of_forced_five (isExampleGame_exampleGame ℬ hℬ s₀)
    (isAlgSet_algOutput (isExampleGame_exampleGame ℬ hℬ s₀)) (by decide)

/-- Neither `(s₁, {s₁, s₇})` nor `(s₇, {s₁, s₇})` belongs to `algOutput`. -/
theorem exampleGame_pair17_not_mem_algOutput (ℬ : Finset (Finset (Fin 5))) (hℬ : ℬ.Nonempty)
    (s₀ s : Fin 8) : AugState.q1 s {1, 7} ∉ (exampleGame ℬ hℬ s₀).algOutput :=
  pair_not_mem_of_allowBelief_empty (isAlgSet_algOutput (isExampleGame_exampleGame ℬ hℬ s₀))
    (exampleGame_allowBelief_pair17_eq_empty ℬ hℬ s₀) s

/-- In Case 1 (no attack), `(s, {s}) ∈ algOutput` iff `s ∈ {0, 1, 2, 4, 6, 7}`. -/
theorem exampleCase1_mem_algOutput_iff (s : Fin 8) :
    AugState.q1 s {s} ∈ (exampleCase1 s).algOutput ↔
      s ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) :=
  singleton_mem_case12_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s))
    (by decide : case1AttackActs ⊆ case2AttackActs) s

/-- In Case 1 (no attack), among non-goal initial states `s ≠ 4`, `(s, {s}) ∈ algOutput` iff
`s ∈ {0, 1, 2, 6, 7}`. -/
theorem exampleCase1_table1 {s : Fin 8} (hs4 : s ≠ 4) :
    AugState.q1 s {s} ∈ (exampleCase1 s).algOutput ↔ s ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8)) :=
  singleton_table_case12_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s))
    (by decide : case1AttackActs ⊆ case2AttackActs) hs4

/-- In Case 1 (no attack), at belief `{6}`, P1's optimal allowed actions are `(a₀, σ₀)`,
`(a₀, σ₁)`, and `(a₀, σ₃)`, excluding `(a₀, σ₂)`. -/
theorem exampleCase1_optimalAllowSet_s6 (act₁ : (exampleCase1 6).P1Act) :
    act₁ ∈ (exampleCase1 6).optimalAllowSet {6} ↔
      act₁.1 = 0 ∧ act₁.2.1 ∈ ({σ0, σ1, σ3} : Finset (Finset (Fin 5))) :=
  optimalAllowSet_s6_case1_aux (isExampleGame_exampleGame _ _ 6)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ 6)) rfl act₁

/-- In Case 2 (restricted attack on `{B, E}`), `(s, {s}) ∈ algOutput` iff
`s ∈ {0, 1, 2, 4, 6, 7}`. -/
theorem exampleCase2_mem_algOutput_iff (s : Fin 8) :
    AugState.q1 s {s} ∈ (exampleCase2 s).algOutput ↔
      s ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) :=
  singleton_mem_case12_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s)) Subset.rfl s

/-- In Case 2 (restricted attack on `{B, E}`), among non-goal initial states `s ≠ 4`,
`(s, {s}) ∈ algOutput` iff `s ∈ {0, 1, 2, 6, 7}`. -/
theorem exampleCase2_table1 {s : Fin 8} (hs4 : s ≠ 4) :
    AugState.q1 s {s} ∈ (exampleCase2 s).algOutput ↔ s ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8)) :=
  singleton_table_case12_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s)) Subset.rfl hs4

/-- In Case 2 (restricted attack on `{B, E}`), at belief `{6}`, P1's optimal allowed actions are
`(a₀, σ₀)` and `(a₀, σ₁)`, excluding `(a₀, σ₃)` and `(a₀, σ₂)`. -/
theorem exampleCase2_optimalAllowSet_s6 (act₁ : (exampleCase2 6).P1Act) :
    act₁ ∈ (exampleCase2 6).optimalAllowSet {6} ↔
      act₁.1 = 0 ∧ act₁.2.1 ∈ ({σ0, σ1} : Finset (Finset (Fin 5))) :=
  optimalAllowSet_s6_case2_aux (isExampleGame_exampleGame _ _ 6)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ 6)) rfl act₁

/-- In Case 3 (unrestricted single-sensor attack), P1 has no allowed actions at belief `{6}`. -/
theorem exampleCase3_optimalAllowSet_s6_eq_empty :
    (exampleCase3 6).optimalAllowSet {6} = ∅ :=
  allowBelief_s6_case3_eq_empty_aux (isExampleGame_exampleGame _ _ 6)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ 6)) rfl

/-- In Case 3 (unrestricted single-sensor attack), `(s, {s}) ∈ algOutput` iff
`s ∈ {0, 1, 2, 4, 7}` (excluding `s₆`). -/
theorem exampleCase3_mem_algOutput_iff (s : Fin 8) :
    AugState.q1 s {s} ∈ (exampleCase3 s).algOutput ↔
      s ∈ ({0, 1, 2, 4, 7} : Finset (Fin 8)) :=
  singleton_mem_case3_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s)) rfl s

/-- In Case 3 (unrestricted single-sensor attack), among non-goal initial states `s ≠ 4`,
`(s, {s}) ∈ algOutput` iff `s ∈ {0, 1, 2, 7}` (excluding `s₆`). -/
theorem exampleCase3_table1 {s : Fin 8} (hs4 : s ≠ 4) :
    AugState.q1 s {s} ∈ (exampleCase3 s).algOutput ↔ s ∈ ({0, 1, 2, 7} : Finset (Fin 8)) :=
  singleton_table_case3_aux (isExampleGame_exampleGame _ _ s)
    (isAlgSet_algOutput (isExampleGame_exampleGame _ _ s)) rfl hs4

private lemma s6_hasObsBasedASW_of_subset_case2
    {G : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5)} (hG : IsExampleGame G)
    (hℬ : G.attackActs ⊆ case2AttackActs) (hs₀ : G.s₀ = 6) (ho₀ : G.o₀ = {6}) :
    G.HasObsBasedASW := by
  have hinit : G.initialAugState ∈ G.algOutput := by
    change AugState.q1 G.s₀ G.o₀ ∈ G.algOutput; rw [hs₀, ho₀]
    exact (singleton_table_case12_aux hG (isAlgSet_algOutput hG) hℬ (by decide)).2 (by decide)
  exact G.hasObsBasedASW_of_initialAugState_mem_beliefASWRegion
    (G.algOutput_subset_beliefASWRegion (Finset.mem_coe.2 hinit))

/-- In Case 1 (no attack), P1 has an observation-based almost-sure winning strategy from initial
state `s₆`. -/
theorem exampleCase1_s6_hasObsBasedASW : (exampleCase1 6).HasObsBasedASW :=
  s6_hasObsBasedASW_of_subset_case2 (isExampleGame_exampleGame _ _ 6)
    (by decide : case1AttackActs ⊆ case2AttackActs) rfl rfl

/-- In Case 2 (restricted attack on `{B, E}`), P1 has an observation-based almost-sure winning
strategy from initial state `s₆`. -/
theorem exampleCase2_s6_hasObsBasedASW : (exampleCase2 6).HasObsBasedASW :=
  s6_hasObsBasedASW_of_subset_case2 (isExampleGame_exampleGame _ _ 6) Subset.rfl rfl rfl

private lemma s6_not_exists_beliefASW_of_case3
    {G : StochasticSensorGame (Fin 8) (Fin 4) (Fin 5)} (hG : IsExampleGame G)
    (hℬ : G.attackActs = case3AttackActs) (hs₀ : G.s₀ = 6) (ho₀ : G.o₀ = {6}) :
    ¬ ∃ π₁ : G.BeliefStrategy, G.IsAugASW G.initialAugState (G.toAugP1Strategy π₁) := by
  have heq : G.IsEquivClassObs :=
    (show G.IsSensorInduced from fun _ _ _ _ _ ↦ by rw [hG.obs_eq, hG.cover_eq]).isEquivClassObs
  have habs : G.IsAbsorbingGoal := fun s hs a ↦ by
    rw [hG.goal_eq] at hs ⊢; rw [hG.post_eq, Finset.mem_singleton.1 hs]; decide +revert
  have hnot : G.initialAugState ∉ G.algOutput := by
    change AugState.q1 G.s₀ G.o₀ ∉ G.algOutput; rw [hs₀, ho₀]
    exact fun hq1 ↦ absurd
      ((singleton_table_case3_aux hG (isAlgSet_algOutput hG) hℬ (by decide)).1 hq1) (by decide)
  exact fun hex ↦ hnot
    ((G.mem_algOutput_iff_exists_beliefASW_of_known_init heq habs (by rw [hs₀, ho₀])).2 hex)

/-- In Case 3 (unrestricted single-sensor attack), P1 has no belief-based almost-sure winning
strategy from initial state `s₆`. -/
theorem exampleCase3_s6_not_exists_beliefASW :
    ¬ ∃ π₁ : (exampleCase3 6).BeliefStrategy,
      (exampleCase3 6).IsAugASW (exampleCase3 6).initialAugState
        ((exampleCase3 6).toAugP1Strategy π₁) :=
  s6_not_exists_beliefASW_of_case3 (isExampleGame_exampleGame _ _ 6) rfl rfl rfl

end Papers.arxiv_2204_01584
