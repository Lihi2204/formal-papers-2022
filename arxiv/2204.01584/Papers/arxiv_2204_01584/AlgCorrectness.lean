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

public import Papers.arxiv_2204_01584.Algorithm

import Papers.arxiv_2204_01584.BeliefReduction

/-!
# Correctness of Algorithm 1: Theorem 2, Lemma 2, and Known-Initial-State Completeness

Correctness and strategy synthesis theorems for Algorithm 1 in Section III of *Synthesizing
Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks*
(`arXiv:2204.01584v2`):

- **Theorem 2**: optimal belief-based randomized strategy `optimalStrategy` (`π₁*`), invariance
  and belief-closure properties of `algOutput`, and almost-sure winning proofs
  `beliefStrategy_is_asw_of_support_eq_optimalAllowSet` and `optimalStrategy_is_asw`.
- **Lemma 2 (`\label{lemma:YisASW}`)**: exact equality `algOutput_eq_beliefASWRegion` between
  Algorithm 1's output and P1's belief-closed, belief-consistent, forward-invariant almost-sure
  winning region `beliefASWRegion`.
- **Problem 1 bridge (`\label{prob:main}`)**: `hasObsBasedASW_of_initialAugState_mem_algOutput`
  combines Lemma 2, Theorem 2, and Theorem 1 to yield an observation-based almost-sure winning
  strategy in `G` whenever `q₀ ∈ algOutput`.
- **Known-initial-state completeness**: under equivalence-class observations (`IsEquivClassObs`),
  absorbing goals (`IsAbsorbingGoal`), and a known initial state (`o₀ = {s₀}`),
  `G.initialAugState ∈ G.algOutput` iff there exists a belief-based almost-sure winning strategy
  from `G.initialAugState` (`mem_algOutput_iff_exists_beliefASW_of_known_init`).

## Main declarations

- `StochasticSensorGame.optimalAllowSet`, `StochasticSensorGame.optimalStrategy`: optimal
  belief-based randomized strategy `π₁*`.
- `StochasticSensorGame.beliefStrategy_is_asw_of_support_eq_optimalAllowSet`,
  `StochasticSensorGame.optimalStrategy_is_asw`: Theorem 2.
- `StochasticSensorGame.algOutput_isBeliefClosed`,
  `StochasticSensorGame.algOutput_isBeliefConsistent`,
  `StochasticSensorGame.algOutput_isBeliefStrategyInvariant`,
  `StochasticSensorGame.algOutput_eq_beliefASWRegion`: Lemma 2.
- `StochasticSensorGame.hasObsBasedASW_of_initialAugState_mem_algOutput`: Problem 1 bridge.
- `StochasticSensorGame.mem_algOutput_iff_exists_beliefASW_of_known_init`: known-initial-state
  completeness corollary.

## Source correspondence

Corresponds to `main_lcss_2022_revision.tex` (`arXiv:2204.01584v2`):
- Section II, Problem 1 (`\label{prob:main}`):
  `hasObsBasedASW_of_initialAugState_mem_algOutput`.
- Section III, Lemma 2 (`\label{lemma:YisASW}`): `algOutput_eq_beliefASWRegion`.
- Section III, Strategy construction & Theorem 2: `optimalAllowSet`,
  `optimalStrategy`, `beliefStrategy_is_asw_of_support_eq_optimalAllowSet`,
  `optimalStrategy_is_asw`.

See `README.md#formalization-notes` for the belief-closed, belief-consistent,
forward-invariant specification of `Win₁^{=1}` and `s ∈ B` in `prog1`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2204_01584

namespace StochasticSensorGame

/-! ### Part 3: Optimal Belief-Based Strategy `π₁*` and Theorem 2 -/

section Theorem2

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)
variable [Fintype S] [DecidableEq S] [Fintype A]

/-- Allowed action set `Allow([q]~, Win₁^{=1})` for belief `B` with respect to `algOutput`. -/
def optimalAllowSet (B : Finset S) : Finset G.P1Act :=
  G.allowBelief G.algOutput B

private lemma pmf_map_pure' {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) :=
  PMF.pure_bind a (PMF.pure ∘ f)

private lemma mem_prog1_of_q1_mem_algOutput {s : S} {B : Finset S}
    (h : AugState.q1 s B ∈ G.algOutput) :
    AugState.q1 s B ∈ G.prog1 G.algOutput G.algOutput := by
  have hmemLfp : AugState.q1 s B ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
    change AugState.q1 s B ∈ G.innerLfp G.algOutput
    rwa [G.innerLfp_algOutput]
  have hnot0 : AugState.q1 s B ∉ G.innerIter G.algOutput 0 := by simp
  obtain ⟨k, hkK, hnotk, hmemk⟩ :=
    exists_min_iter (G.innerIter G.algOutput) (Fintype.card (AugState G)) hmemLfp hnot0
  rcases (G.mem_innerStep_iff G.algOutput (G.innerIter G.algOutput k) _).1 hmemk with
    h1 | h1 | h1 | h1
  · exact absurd h1 hnotk
  · obtain ⟨hsB, act₁, hallow, hmem⟩ := (G.mem_prog1_iff _ _ _).1 h1
    rw [mem_prog1_iff]
    refine ⟨hsB, act₁, hallow, ?_⟩
    rw [← G.innerLfp_algOutput]
    exact G.innerIter_mono_step _ hkK.le hmem
  · exact False.elim ((G.mem_prog2_iff _ _).1 h1)
  · exact False.elim ((G.mem_progN_iff _ _ _).1 h1)

/-- Every P1 state `(s, B)` in `algOutput` is belief-consistent (`s ∈ B`). -/
theorem algOutput_isBeliefConsistent : G.IsBeliefConsistent G.algOutput := by
  intro s B h
  exact ((G.mem_prog1_iff G.algOutput G.algOutput (.q1 s B)).1
    (G.mem_prog1_of_q1_mem_algOutput h)).1

/-- `algOutput` is belief-closed: if `(s, B) ∈ algOutput`, then `(s', B) ∈ algOutput` for every
`s' ∈ B`. -/
theorem algOutput_isBeliefClosed : G.IsBeliefClosed G.algOutput := by
  intro s B h s' hs'
  obtain ⟨_, act₁, hallow, _⟩ :=
    (G.mem_prog1_iff G.algOutput G.algOutput (.q1 s B)).1 (G.mem_prog1_of_q1_mem_algOutput h)
  have hqN : AugState.qN s' (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ G.algOutput :=
    (G.mem_allowState_q1_iff G.algOutput s' B act₁).1
      ((G.mem_allowBelief_iff G.algOutput B act₁).1 hallow s' hs')
  rw [← G.innerStep_algOutput, mem_innerStep_iff]
  exact Or.inr (Or.inl ((G.mem_prog1_iff _ _ _).2 ⟨hs', act₁, hallow, hqN⟩))

/-- Every P1 state `(s, B) ∈ algOutput` has a nonempty optimal allowed action set. -/
theorem optimalAllowSet_nonempty_of_mem_algOutput {s : S} {B : Finset S}
    (h : AugState.q1 s B ∈ G.algOutput) :
    (G.optimalAllowSet B).Nonempty := by
  obtain ⟨_, act₁, hallow, _⟩ :=
    (G.mem_prog1_iff G.algOutput G.algOutput (.q1 s B)).1 (G.mem_prog1_of_q1_mem_algOutput h)
  exact ⟨act₁, hallow⟩

/-- Optimal belief-based randomized strategy `π₁*`: chooses uniformly over `optimalAllowSet B`
whenever nonempty. -/
def optimalStrategy [Nonempty A] : G.BeliefStrategy :=
  fun B ↦
    if h : (G.optimalAllowSet B).Nonempty then
      uniformFinsetPMF (G.optimalAllowSet B) h
    else
      PMF.pure (Classical.arbitrary A, Classical.arbitrary G.SenseAct)

lemma support_optimalStrategy_of_mem_algOutput [Nonempty A] {s : S} {B : Finset S}
    (h : AugState.q1 s B ∈ G.algOutput) :
    (G.optimalStrategy B).support = (G.optimalAllowSet B : Set G.P1Act) := by
  simp [optimalStrategy, G.optimalAllowSet_nonempty_of_mem_algOutput h]

/-- `algOutput` is forward-invariant under any belief-based strategy whose support on winning
beliefs is contained in `optimalAllowSet B`. -/
theorem algOutput_isBeliefStrategyInvariant (π₁ : G.BeliefStrategy)
    (hsupp : ∀ s B, AugState.q1 s B ∈ G.algOutput →
      (π₁ B).support ⊆ (G.optimalAllowSet B : Set G.P1Act)) :
    G.IsBeliefStrategyInvariant G.algOutput π₁ := by
  refine ⟨?_, ?_, ?_⟩
  · intro s B hq1 act₁ hact
    have hsB : s ∈ B := G.algOutput_isBeliefConsistent s B hq1
    have hallow : act₁ ∈ G.allowBelief G.algOutput B :=
      Finset.mem_coe.1 (hsupp s B hq1 hact)
    exact (G.mem_allowState_q1_iff G.algOutput s B act₁).1
      ((G.mem_allowBelief_iff G.algOutput B act₁).1 hallow s hsB)
  · intro s B' a σ hqN q' hq'
    have hmemLfp : AugState.qN s B' a σ ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
      change AugState.qN s B' a σ ∈ G.innerLfp G.algOutput
      rwa [G.innerLfp_algOutput]
    have hnot0 : AugState.qN s B' a σ ∉ G.innerIter G.algOutput 0 := by simp
    obtain ⟨k, _, hnotk, hmemk⟩ :=
      exists_min_iter (G.innerIter G.algOutput) (Fintype.card (AugState G)) hmemLfp hnot0
    rcases (G.mem_innerStep_iff G.algOutput (G.innerIter G.algOutput k) _).1 hmemk with
      h1 | h1 | h1 | h1
    · exact absurd h1 hnotk
    · exact False.elim ((G.mem_prog1_iff _ _ _).1 h1)
    · exact False.elim ((G.mem_prog2_iff _ _).1 h1)
    · exact ((G.mem_progN_iff _ _ _).1 h1).2 q' ((PMF.mem_support_iff _ _).1 hq')
  · intro s' B' σ hq2 β
    have hmemLfp : AugState.q2 s' B' σ ∈ G.innerIter G.algOutput (Fintype.card (AugState G)) := by
      change AugState.q2 s' B' σ ∈ G.innerLfp G.algOutput
      rwa [G.innerLfp_algOutput]
    have hnot0 : AugState.q2 s' B' σ ∉ G.innerIter G.algOutput 0 := by simp
    obtain ⟨k, hkK, hnotk, hmemk⟩ :=
      exists_min_iter (G.innerIter G.algOutput) (Fintype.card (AugState G)) hmemLfp hnot0
    rcases (G.mem_innerStep_iff G.algOutput (G.innerIter G.algOutput k) _).1 hmemk with
      h1 | h1 | h1 | h1
    · exact absurd h1 hnotk
    · exact False.elim ((G.mem_prog1_iff _ _ _).1 h1)
    · rw [← G.innerLfp_algOutput]
      exact G.innerIter_mono_step _ hkK.le ((G.mem_prog2_iff _ _).1 h1 β)
    · exact False.elim ((G.mem_progN_iff _ _ _).1 h1)

/-- Any belief-based randomized strategy `π₁` whose support at every winning P1 state
`(s, B) ∈ algOutput` equals `optimalAllowSet B` is almost-sure winning from every state in
`algOutput`. -/
theorem beliefStrategy_is_asw_of_support_eq_optimalAllowSet [Nonempty A]
    (π₁ : G.BeliefStrategy)
    (hsupp : ∀ s B, AugState.q1 s B ∈ G.algOutput →
      (π₁ B).support = (G.optimalAllowSet B : Set G.P1Act)) :
    ∀ q ∈ G.algOutput, G.IsAugASW q (G.toAugP1Strategy π₁) := by
  set Y : Finset (AugState G) := G.algOutput
  set K : ℕ := Fintype.card (AugState G)
  set R : ℕ → Finset (AugState G) := G.innerIter Y
  have hRK : R K = Y := G.innerLfp_algOutput
  have hRmono : Monotone R := G.innerIter_mono_step Y
  have hinv_struct : G.IsBeliefStrategyInvariant Y π₁ :=
    G.algOutput_isBeliefStrategyInvariant π₁ (fun s B h ↦ (hsupp s B h).subset)
  set η : ℝ≥0∞ := min G.natureMinProb (minPosVal fun x : Finset S × G.P1Act ↦ π₁ x.1 x.2)
  have hη_pos : 0 < η := lt_min G.natureMinProb_pos (minPosVal_pos _)
  have hη_le : η ≤ 1 := (min_le_left _ _).trans G.natureMinProb_le_one
  intro q₀ hq₀ π₂
  change G.augPlayMeasure q₀ (G.toAugP1Strategy π₁) π₂ G.augReachEvent = 1
  refine G.aug_asw_of_rank_progress (G.toAugP1Strategy π₁) π₂ R K rfl hRmono ?_
    hη_pos hη_le ?_ (hRK.symm ▸ hq₀)
  · intro n h hh y hy
    rw [hRK] at hh ⊢
    cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF =>
      rw [G.augStepPMF_qF _ π₂ n h hlast] at hy
      have hyF : y = .qF := by
        by_contra hne; exact hy (PMF.pure_apply_of_ne _ _ hne)
      rw [hyF]; exact G.qF_mem_algOutput
    | q1 s B =>
      rw [G.augStepPMF_q1 _ π₂ n h hlast, G.toAugP1Strategy_q1 π₁ n h s B hlast,
        ← PMF.mem_support_iff, PMF.support_map, Set.mem_image] at hy
      rw [hlast] at hh
      obtain ⟨act₁, hact, rfl⟩ := hy
      exact hinv_struct.1 s B hh act₁ hact
    | qN s B' a σ =>
      rw [G.augStepPMF_qN _ π₂ n h hlast] at hy
      rw [hlast] at hh
      exact hinv_struct.2.1 s B' a σ hh y ((PMF.mem_support_iff _ _).2 hy)
    | q2 s' B' σ =>
      rw [G.augStepPMF_q2 _ π₂ n h hlast, ← PMF.mem_support_iff, PMF.support_map,
        Set.mem_image] at hy
      rw [hlast] at hh
      obtain ⟨β, _, rfl⟩ := hy
      exact hinv_struct.2.2 s' B' σ hh β
  · intro k hkK n h hh hprev
    cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF => exact absurd (G.qF_mem_innerIter Y k) (hlast ▸ hprev)
    | q1 s B =>
      have hd : G.augStepPMF (G.toAugP1Strategy π₁) π₂ n h =
          (π₁ B).map fun act ↦ AugState.qN s (G.postBelief B act.1) act.1 act.2 := by
        rw [G.augStepPMF_q1 _ π₂ n h hlast, G.toAugP1Strategy_q1 π₁ n h s B hlast]
      rw [hlast] at hh hprev
      left
      have hex : ∃ act₁ ∈ G.allowBelief Y B,
          AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R k := by
        rcases (G.mem_innerStep_iff Y (R k) _).1 hh with h1 | h1 | h1 | h1
        · exact absurd h1 hprev
        · exact ((G.mem_prog1_iff (R k) Y _).1 h1).2
        · exact False.elim ((G.mem_prog2_iff (R k) _).1 h1)
        · exact False.elim ((G.mem_progN_iff (R k) Y _).1 h1)
      obtain ⟨act₁, hallow, hy₀R⟩ := hex
      have hq1Y : AugState.q1 s B ∈ Y := hRK ▸ hRmono hkK hh
      have hact_supp : π₁ B act₁ ≠ 0 := by
        rw [← PMF.mem_support_iff, hsupp s B hq1Y]
        exact Finset.mem_coe.2 hallow
      refine ⟨.qN s (G.postBelief B act₁.1) act₁.1 act₁.2, hy₀R, ?_⟩
      have h1 : η ≤ π₁ B act₁ :=
        (min_le_right _ _).trans
          (minPosVal_le_of_ne_zero (fun x : Finset S × G.P1Act ↦ π₁ x.1 x.2)
            (x := (B, act₁)) hact_supp)
      have h2 : π₁ B act₁ ≤ G.augStepPMF (G.toAugP1Strategy π₁) π₂ n h
          (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2) := by
        rw [hd]
        exact pmf_le_map_apply (π₁ B)
          (fun act ↦ AugState.qN s (G.postBelief B act.1) act.1 act.2) act₁
      exact h1.trans h2
    | q2 s' B' σ =>
      have hd := G.augStepPMF_q2 (G.toAugP1Strategy π₁) π₂ n h hlast
      rw [hlast] at hh hprev
      right
      have hall : ∀ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R k := by
        rcases (G.mem_innerStep_iff Y (R k) _).1 hh with h1 | h1 | h1 | h1
        · exact absurd h1 hprev
        · exact False.elim ((G.mem_prog1_iff (R k) Y _).1 h1)
        · exact (G.mem_prog2_iff (R k) _).1 h1
        · exact False.elim ((G.mem_progN_iff (R k) Y _).1 h1)
      intro y hy
      rw [hd, ← PMF.mem_support_iff, PMF.support_map, Set.mem_image] at hy
      obtain ⟨β, _, rfl⟩ := hy
      exact hall β
    | qN s B' a σ =>
      have hd := G.augStepPMF_qN (G.toAugP1Strategy π₁) π₂ n h hlast
      rw [hlast] at hh hprev
      left
      have hex : ∃ y₀ ∈ R k, G.naturePMF s B' a σ y₀ ≠ 0 := by
        rcases (G.mem_innerStep_iff Y (R k) _).1 hh with h1 | h1 | h1 | h1
        · exact absurd h1 hprev
        · exact False.elim ((G.mem_prog1_iff (R k) Y _).1 h1)
        · exact False.elim ((G.mem_prog2_iff (R k) _).1 h1)
        · exact ((G.mem_progN_iff (R k) Y _).1 h1).1
      obtain ⟨y₀, hy₀R, hpos⟩ := hex
      refine ⟨y₀, hy₀R, ?_⟩
      rw [hd]
      exact (min_le_left _ _).trans (G.natureMinProb_le s B' a σ hpos)

/-- The explicit belief-based randomized strategy `optimalStrategy` is almost-sure winning from
every state in `algOutput`. -/
theorem optimalStrategy_is_asw [Nonempty A] :
    ∀ q ∈ G.algOutput, G.IsAugASW q (G.toAugP1Strategy G.optimalStrategy) :=
  G.beliefStrategy_is_asw_of_support_eq_optimalAllowSet G.optimalStrategy
    fun _ _ h ↦ G.support_optimalStrategy_of_mem_algOutput h

end Theorem2

/-! ### Part 4: Lemma 2 (`\label{lemma:YisASW}`) and Known-Initial-State Completeness -/

section Lemma2

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

section Lemma2Core

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- Soundness inclusion: `algOutput ⊆ beliefASWRegion`. -/
theorem algOutput_subset_beliefASWRegion [Nonempty A] :
    (G.algOutput : Set (AugState G)) ⊆ G.beliefASWRegion := by
  intro q hq
  refine ⟨G.algOutput, G.optimalStrategy, Finset.mem_coe.1 hq, G.algOutput_isBeliefClosed,
    G.algOutput_isBeliefConsistent, ?_, G.optimalStrategy_is_asw⟩
  exact G.algOutput_isBeliefStrategyInvariant G.optimalStrategy
    fun s B h ↦ (G.support_optimalStrategy_of_mem_algOutput h).subset

/-- Completeness inclusion: `beliefASWRegion ⊆ algOutput`. -/
theorem beliefASWRegion_subset_algOutput [Nonempty A] :
    G.beliefASWRegion ⊆ (G.algOutput : Set (AugState G)) := by
  rintro q ⟨W, π₁, hqW, hclosed, hcons, hinv, hasw⟩
  have hsub : ∀ j : ℕ, W ⊆ G.outerIter j := by
    intro j
    induction j with
    | zero =>
      intro w hw
      have hwP1 : w ∈ G.perfP1ASW := ⟨G.toAugP1Strategy π₁, hasw w hw⟩
      rw [← G.perfOuterGfp_eq_perfP1ASW] at hwP1
      exact Finset.mem_coe.1 hwP1
    | succ j ih =>
      set Y : Finset (AugState G) := G.outerIter j
      set R : Finset (AugState G) := G.innerLfp Y
      have hfix : G.innerStep Y R = R := G.innerStep_innerLfp Y
      intro q₀ hq₀W
      by_contra hq₀R
      have htrap2 : ∀ s' B' σ, AugState.q2 s' B' σ ∉ R →
          ∃ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∉ R := by
        intro s' B' σ hnot
        by_contra hall
        push Not at hall
        have hmem : AugState.q2 s' B' σ ∈ G.innerStep Y R :=
          (G.mem_innerStep_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ((G.mem_prog2_iff _ _).2 hall))))
        exact hnot (hfix ▸ hmem)
      let π₂ : G.AugP2Strategy := fun n h ↦
        match h ⟨n, mem_Iic.2 le_rfl⟩ with
        | .q2 s' B' σ =>
            by classical exact (
              if hnot : AugState.q2 s' B' σ ∉ R then
                PMF.pure (htrap2 s' B' σ hnot).choose
              else
                PMF.pure (Classical.arbitrary G.P2Act))
        | _ => PMF.pure (Classical.arbitrary G.P2Act)
      set U : Set (AugState G) := (W : Set (AugState G)) \ (R : Set (AugState G))
      have hdisj : Disjoint U {.qF} := by
        rw [Set.disjoint_singleton_right]
        intro hF
        exact hF.2 (Finset.mem_coe.2 (G.qF_mem_innerLfp Y))
      have hUinv : ∀ n ≥ 0, ∀ (h : (i : Iic n) → AugState G), h ⟨n, mem_Iic.2 le_rfl⟩ ∈ U →
          ∀ y, G.augStepPMF (G.toAugP1Strategy π₁) π₂ n h y ≠ 0 → y ∈ U := by
        intro n _ h hh y hy
        obtain ⟨hW, hnotR⟩ := hh
        simp only [Finset.mem_coe] at hW hnotR
        simp only [U, Set.mem_sdiff, Finset.mem_coe]
        cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
        | qF => exact absurd (G.qF_mem_innerLfp Y) (hlast ▸ hnotR)
        | q1 s B =>
          rw [G.augStepPMF_q1 _ π₂ n h hlast, G.toAugP1Strategy_q1 π₁ n h s B hlast,
            ← PMF.mem_support_iff, PMF.support_map, Set.mem_image] at hy
          rw [hlast] at hW hnotR
          obtain ⟨act₁, hact, rfl⟩ := hy
          refine ⟨hinv.1 s B hW act₁ hact, fun hyR ↦ hnotR ?_⟩
          have hsB : s ∈ B := hcons s B hW
          have hallow : act₁ ∈ G.allowBelief Y B := by
            rw [mem_allowBelief_iff]
            intro s' hs'
            rw [mem_allowState_q1_iff]
            exact ih (hinv.1 s' B (hclosed s B hW s' hs') act₁ hact)
          have hmem : AugState.q1 s B ∈ G.innerStep Y R :=
            (G.mem_innerStep_iff _ _ _).2
              (Or.inr (Or.inl ((G.mem_prog1_iff _ _ _).2 ⟨hsB, act₁, hallow, hyR⟩)))
          exact hfix ▸ hmem
        | qN s B' a σ =>
          rw [G.augStepPMF_qN _ π₂ n h hlast] at hy
          rw [hlast] at hW hnotR
          refine ⟨hinv.2.1 s B' a σ hW y ((PMF.mem_support_iff _ _).2 hy), fun hyR ↦ hnotR ?_⟩
          have hmem : AugState.qN s B' a σ ∈ G.innerStep Y R :=
            (G.mem_innerStep_iff _ _ _).2
              (Or.inr (Or.inr (Or.inr ((G.mem_progN_iff _ _ _).2
                ⟨⟨y, hyR, hy⟩, fun u hu ↦ ih (hinv.2.1 s B' a σ hW u
                  ((PMF.mem_support_iff _ _).2 hu))⟩))))
          exact hfix ▸ hmem
        | q2 s' B' σ =>
          have hd := G.augStepPMF_q2 (G.toAugP1Strategy π₁) π₂ n h hlast
          rw [hlast] at hW hnotR
          have hstep_eq : G.augStepPMF (G.toAugP1Strategy π₁) π₂ n h =
              PMF.pure (.q1 s' (B' ∩ G.obs s' σ.1 (htrap2 s' B' σ hnotR).choose.1)) := by
            rw [hd]
            simp [π₂, hlast, hnotR, pmf_map_pure']
          rw [hstep_eq] at hy
          have hy_eq : y = .q1 s' (B' ∩ G.obs s' σ.1 (htrap2 s' B' σ hnotR).choose.1) := by
            by_contra hne; exact hy (PMF.pure_apply_of_ne _ _ hne)
          rw [hy_eq]
          exact ⟨hinv.2.2 s' B' σ hW _, (htrap2 s' B' σ hnotR).choose_spec⟩
      have h1 : G.augPlayMeasure q₀ (G.toAugP1Strategy π₁) π₂ (avoidFrom 0 {.qF}) = 1 := by
        rw [G.augPlayMeasure_eq_traj]
        exact traj_avoidFrom_eq_one_of_invariant (G.augStepPMF (G.toAugP1Strategy π₁) π₂)
          {.qF} U hdisj 0 hUinv ((MeasurableEquiv.piUnique _).symm q₀)
          (by simpa [U] using ⟨hq₀W, hq₀R⟩)
      have h0 : G.augPlayMeasure q₀ (G.toAugP1Strategy π₁) π₂ (avoidFrom 0 {.qF}) = 0 :=
        (G.augPlayMeasure_augReachEvent_eq_one_iff q₀ (G.toAugP1Strategy π₁) π₂).1
          (hasw q₀ hq₀W π₂)
      exact one_ne_zero (h1.symm.trans h0)
  exact Finset.mem_coe.2 (hsub (Fintype.card (AugState G)) hqW)

/-- The fixed point `algOutput` equals P1's belief-closed, belief-consistent, forward-invariant
almost-sure winning region `beliefASWRegion`. -/
theorem algOutput_eq_beliefASWRegion [Nonempty A] :
    (G.algOutput : Set (AugState G)) = G.beliefASWRegion :=
  Set.Subset.antisymm G.algOutput_subset_beliefASWRegion G.beliefASWRegion_subset_algOutput

/-- End-to-end synthesis bridge: if `G.initialAugState ∈ G.algOutput`, then P1 admits an
observation-based almost-sure winning strategy in the original game `G`. -/
theorem hasObsBasedASW_of_initialAugState_mem_algOutput [Nonempty A]
    (hmem : G.initialAugState ∈ G.algOutput) :
    G.HasObsBasedASW :=
  G.hasObsBasedASW_of_initialAugState_mem_beliefASWRegion
    (G.algOutput_subset_beliefASWRegion (Finset.mem_coe.2 hmem))

end Lemma2Core

/-! #### Known-Initial-State Completeness (`G.o₀ = {G.s₀}`) -/

private def prependPrefix {Q : Type*} (q : Q) {n : ℕ} (h : (i : Iic n) → Q) :
    (i : Iic (n + 1)) → Q
  | ⟨0, _⟩ => q
  | ⟨i + 1, hi⟩ => h ⟨i, mem_Iic.2 (Nat.le_of_succ_le_succ (mem_Iic.1 hi))⟩

private def shiftP2 (β₀ : G.P2Act) (π₂' : G.AugP2Strategy) : G.AugP2Strategy
  | 0, _ => PMF.pure β₀
  | n + 1, h => π₂' n fun i ↦ h ⟨i.1 + 1, mem_Iic.2 (Nat.add_le_add_right (mem_Iic.1 i.2) 1)⟩

private lemma extendHom_prependPrefix {Q : Type*} [MeasurableSpace Q] (q : Q) (n : ℕ)
    (h : (i : Iic n) → Q) (y : Q) :
    extendHom (n + 1) (prependPrefix q h) y = prependPrefix q (extendHom n h y) := by
  ext ⟨i, hi⟩
  cases i with
  | zero =>
    simp [prependPrefix, extendHom_of_le (n + 1) _ y (Nat.zero_le (n + 1))]
  | succ i =>
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ (mem_Iic.1 hi)) with rfl | hlt
    · simp [prependPrefix]
    · have hle : i ≤ n := Nat.le_of_lt_succ hlt
      simp [prependPrefix, extendHom_of_le (n + 1) _ y (Nat.succ_le_succ hle),
        extendHom_of_le n _ y hle]

private lemma extendHom_zero_eq_prependPrefix {Q : Type*} [MeasurableSpace Q] (q q' : Q) :
    extendHom 0 ((MeasurableEquiv.piUnique fun _ : Iic 0 ↦ Q).symm q) q' =
      prependPrefix q ((MeasurableEquiv.piUnique fun _ : Iic 0 ↦ Q).symm q') := by
  ext ⟨i, hi⟩
  have hi' : i ≤ 1 := mem_Iic.1 hi
  cases i with
  | zero => simp [prependPrefix, extendHom_of_le 0 _ q' le_rfl]
  | succ i =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [prependPrefix]

private lemma augStepPMF_shiftP2 [Fintype S] [DecidableEq S] [Nonempty A]
    (π₁ : G.BeliefStrategy) (β₀ : G.P2Act) (π₂' : G.AugP2Strategy)
    (q : AugState G) (n : ℕ) (h : (i : Iic n) → AugState G) :
    G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') (n + 1) (prependPrefix q h) =
      G.augStepPMF (G.toAugP1Strategy π₁) π₂' n h := by
  have hlast : prependPrefix q h ⟨n + 1, mem_Iic.2 le_rfl⟩ = h ⟨n, mem_Iic.2 le_rfl⟩ := rfl
  cases hcur : h ⟨n, mem_Iic.2 le_rfl⟩ with
  | qF =>
    rw [G.augStepPMF_qF _ _ (n + 1) _ (hlast.trans hcur), G.augStepPMF_qF _ _ n h hcur]
  | q1 s B =>
    rw [G.augStepPMF_q1 _ _ (n + 1) _ (hlast.trans hcur), G.augStepPMF_q1 _ _ n h hcur,
      G.toAugP1Strategy_q1 π₁ (n + 1) (prependPrefix q h) s B (hlast.trans hcur),
      G.toAugP1Strategy_q1 π₁ n h s B hcur]
  | qN s B' a σ =>
    rw [G.augStepPMF_qN _ _ (n + 1) _ (hlast.trans hcur), G.augStepPMF_qN _ _ n h hcur]
  | q2 s' B' σ =>
    have hshift : G.shiftP2 β₀ π₂' (n + 1) (prependPrefix q h) = π₂' n h := by
      simp [shiftP2, prependPrefix]
    rw [G.augStepPMF_q2 _ _ (n + 1) _ (hlast.trans hcur), G.augStepPMF_q2 _ _ n h hcur, hshift]

private lemma isAugASW_of_step [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] (π₁ : G.BeliefStrategy) {q q' : AugState G}
    (hasw : G.IsAugASW q (G.toAugP1Strategy π₁)) (hqF : q ≠ .qF) (β₀ : G.P2Act)
    (hstep : G.augStepPMF (G.toAugP1Strategy π₁)
      (fun _ _ ↦ PMF.pure β₀) 0 ((MeasurableEquiv.piUnique _).symm q) q' ≠ 0) :
    G.IsAugASW q' (G.toAugP1Strategy π₁) := by
  intro π₂'
  have hshift_traj : ∀ (k n : ℕ) (h : (i : Iic n) → AugState G),
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') m))
        (n + 1) (prependPrefix q h) (avoidAfter (n + 1) k {.qF}) =
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMF (G.toAugP1Strategy π₁) π₂' m))
        n h (avoidAfter n k {.qF}) := by
    intro k
    induction k with
    | zero =>
      intro n h
      have hlast : prependPrefix q h ⟨n + 1, mem_Iic.2 le_rfl⟩ = h ⟨n, mem_Iic.2 le_rfl⟩ := rfl
      by_cases hF : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ ({.qF} : Set (AugState G))
      · rw [traj_avoidAfter_zero_of_mem _ (n + 1) _ (hlast.symm ▸ hF),
          traj_avoidAfter_zero_of_mem _ n _ hF]
      · rw [traj_avoidAfter_zero_of_notMem _ (n + 1) _ (hlast.symm ▸ hF),
          traj_avoidAfter_zero_of_notMem _ n _ hF]
    | succ k ih =>
      intro n h
      have hlast : prependPrefix q h ⟨n + 1, mem_Iic.2 le_rfl⟩ = h ⟨n, mem_Iic.2 le_rfl⟩ := rfl
      by_cases hF : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ ({.qF} : Set (AugState G))
      · rw [traj_avoidAfter_of_mem _ (n + 1) (k + 1) _ (hlast.symm ▸ hF),
          traj_avoidAfter_of_mem _ n (k + 1) _ hF]
      · rw [traj_avoidAfter_succ_of_notMem _ (n + 1) k _ (hlast.symm ▸ hF),
          traj_avoidAfter_succ_of_notMem _ n k _ hF]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [G.augStepPMF_shiftP2 π₁ β₀ π₂' q n h, extendHom_prependPrefix,
          ih (n + 1) (extendHom n h y)]
  change G.augPlayMeasure q' (G.toAugP1Strategy π₁) π₂' G.augReachEvent = 1
  rw [G.augPlayMeasure_augReachEvent_eq_one_iff]
  have h0 : G.augPlayMeasure q (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') (avoidFrom 0 {.qF}) = 0 :=
    (G.augPlayMeasure_augReachEvent_eq_one_iff q _ _).1 (hasw (G.shiftP2 β₀ π₂'))
  rw [G.augPlayMeasure_eq_traj, avoidFrom_zero_eq_inter,
    traj_apply_coord_inter_of_pos (X := fun _ ↦ AugState G) _ 0 _ le_rfl
      (fun x ↦ x ∉ ({.qF} : Set (AugState G))) (by simpa using hqF) (avoidFrom 1 {.qF}),
    traj_ofPMF_apply_eq_sum (X := fun _ ↦ AugState G) _ 0 _ (measurableSet_avoidFrom 1 {.qF})] at h0
  have hterm0 : G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') 0
      ((MeasurableEquiv.piUnique _).symm q) q' *
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') m))
        1 (extendHom 0 ((MeasurableEquiv.piUnique _).symm q) q') (avoidFrom 1 {.qF}) = 0 :=
    Finset.sum_eq_zero_iff.1 h0 q' (Finset.mem_univ q')
  have hstep' : G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') 0
      ((MeasurableEquiv.piUnique _).symm q) q' ≠ 0 := by
    have heq : G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') 0
        ((MeasurableEquiv.piUnique _).symm q) =
        G.augStepPMF (G.toAugP1Strategy π₁) (fun _ _ ↦ PMF.pure β₀) 0
        ((MeasurableEquiv.piUnique _).symm q) := by
      set x₀ := (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm q
      cases q with
      | q1 s B =>
        rw [G.augStepPMF_q1 _ _ 0 x₀ rfl, G.augStepPMF_q1 _ _ 0 x₀ rfl]
      | qN s B' a σ =>
        rw [G.augStepPMF_qN _ _ 0 x₀ rfl, G.augStepPMF_qN _ _ 0 x₀ rfl]
      | q2 s' B' σ =>
        rw [G.augStepPMF_q2 _ _ 0 x₀ rfl, G.augStepPMF_q2 _ _ 0 x₀ rfl]
        rfl
      | qF =>
        rw [G.augStepPMF_qF _ _ 0 x₀ rfl, G.augStepPMF_qF _ _ 0 x₀ rfl]
    rwa [heq]
  have htail0 : Kernel.traj (X := fun _ ↦ AugState G)
      (fun m ↦ Kernel.ofPMF (G.augStepPMF (G.toAugP1Strategy π₁) (G.shiftP2 β₀ π₂') m))
      1 (extendHom 0 ((MeasurableEquiv.piUnique _).symm q) q') (avoidFrom 1 {.qF}) = 0 :=
    (mul_eq_zero.1 hterm0).resolve_left hstep'
  rw [G.augPlayMeasure_eq_traj, measure_avoidFrom_eq_iInf]
  rw [measure_avoidFrom_eq_iInf] at htail0
  rw [← htail0]
  refine iInf_congr fun k ↦ ?_
  rw [extendHom_zero_eq_prependPrefix, hshift_traj k 0 ((MeasurableEquiv.piUnique _).symm q')]

/-- Reachability closure from `G.initialAugState` under a memoryless belief-based strategy `π₁`
and all P2 attacks. -/
private inductive ReachableUnder [Fintype S] [DecidableEq S] (π₁ : G.BeliefStrategy) :
    AugState G → Prop
  | init : ReachableUnder π₁ G.initialAugState
  | step1 {s B act₁} : ReachableUnder π₁ (.q1 s B) → act₁ ∈ (π₁ B).support →
      ReachableUnder π₁ (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2)
  | stepN {s B' a σ q'} : ReachableUnder π₁ (.qN s B' a σ) →
      q' ∈ (G.naturePMF s B' a σ).support → ReachableUnder π₁ q'
  | step2 {s' B' σ} : ReachableUnder π₁ (.q2 s' B' σ) → ∀ β : G.P2Act,
      ReachableUnder π₁ (.q1 s' (B' ∩ G.obs s' σ.1 β.1))

private lemma reachableUnder_invariant [Fintype S] [DecidableEq S] (π₁ : G.BeliefStrategy)
    (heq : G.IsEquivClassObs) (habs : G.IsAbsorbingGoal) (ho₀ : G.o₀ = {G.s₀}) :
    ∀ {q : AugState G}, G.ReachableUnder π₁ q →
      match q with
      | .q1 s B => s ∈ B ∧ ∀ s' ∈ B, s' ∉ G.goal → G.ReachableUnder π₁ (.q1 s' B)
      | .qN s B' a σ =>
          G.postState s a ⊆ B' ∧ ∀ s' ∈ B', s' ∉ G.goal → G.ReachableUnder π₁ (.q2 s' B' σ)
      | .q2 s' B' σ =>
          s' ∈ B' ∧ ∀ s'' ∈ B', s'' ∉ G.goal → G.ReachableUnder π₁ (.q2 s'' B' σ)
      | .qF => True := by
  intro q hreach
  induction hreach with
  | init =>
    refine ⟨G.s₀_mem_o₀, fun s' hs' _ ↦ ?_⟩
    have hs'_eq : s' = G.s₀ := by simpa [ho₀] using hs'
    subst hs'_eq
    exact ReachableUnder.init
  | @step1 s B act₁ _ hact ih =>
    refine ⟨G.postState_subset_postBelief ih.1 act₁.1, fun s' hs' hnotG ↦ ?_⟩
    obtain ⟨t, htB, hs'post⟩ := (G.mem_postBelief_iff B act₁.1 s').1 hs'
    have htnotG : t ∉ G.goal := fun htG ↦ hnotG (habs t htG act₁.1 hs'post)
    have htReach : G.ReachableUnder π₁ (.q1 t B) := ih.2 t htB htnotG
    have hqNReach := ReachableUnder.step1 htReach hact
    have hnat : AugState.q2 s' (G.postBelief B act₁.1) act₁.2 ∈
        (G.naturePMF t (G.postBelief B act₁.1) act₁.1 act₁.2).support := by
      rw [PMF.mem_support_iff, G.naturePMF_apply_q2_ne_zero_iff]
      exact ⟨hs'post, hnotG⟩
    exact ReachableUnder.stepN hqNReach hnat
  | @stepN s B' a σ q' _ hnat ih =>
    cases q' with
    | q1 t B =>
      exact absurd (G.naturePMF_apply_q1 s t B' B a σ) ((PMF.mem_support_iff _ _).1 hnat)
    | qN t B'' a' σ' =>
      exact absurd (G.naturePMF_apply_qN s t B' B'' a a' σ σ') ((PMF.mem_support_iff _ _).1 hnat)
    | qF => trivial
    | q2 s' B'' σ' =>
      have hmatch : B'' = B' ∧ σ' = σ := by
        by_contra hne
        have hor : B'' ≠ B' ∨ σ' ≠ σ := not_and_or.1 hne
        exact (PMF.mem_support_iff _ _).1 hnat
          (G.naturePMF_apply_q2_eq_zero_of_ne s s' B' B'' a σ σ' hor)
      rcases hmatch with ⟨rfl, rfl⟩
      have hpost : s' ∈ G.postState s a :=
        ((G.naturePMF_apply_q2_ne_zero_iff s s' B'' a σ').1 ((PMF.mem_support_iff _ _).1 hnat)).1
      exact ⟨ih.1 hpost, ih.2⟩
  | @step2 s' B' σ _ β ih =>
    have hjam : s' ∈ G.obs s' σ.1 β.1 :=
      IsEquivClassObs.isJammingObs G heq s' σ.1 σ.2 β.1 β.2
    refine ⟨Finset.mem_inter.2 ⟨ih.1, hjam⟩, fun s'' hs'' hnotG ↦ ?_⟩
    obtain ⟨hs''B', hs''obs⟩ := Finset.mem_inter.1 hs''
    have hq2Reach : G.ReachableUnder π₁ (.q2 s'' B' σ) := ih.2 s'' hs''B' hnotG
    have hobs_eq : G.obs s'' σ.1 β.1 = G.obs s' σ.1 β.1 :=
      (heq s' s'' σ.1 σ.2 β.1 β.2).1 hs''obs
    simpa [hobs_eq] using ReachableUnder.step2 hq2Reach β

private lemma reachableUnder_isAugASW [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] (π₁ : G.BeliefStrategy)
    (hinit : G.IsAugASW G.initialAugState (G.toAugP1Strategy π₁)) :
    ∀ {q : AugState G}, G.ReachableUnder π₁ q → G.IsAugASW q (G.toAugP1Strategy π₁) := by
  intro q hreach
  induction hreach with
  | init => exact hinit
  | @step1 s B act₁ _ hact ih =>
    refine G.isAugASW_of_step π₁ ih (by simp) (Classical.arbitrary G.P2Act) ?_
    have hpos : 0 < π₁ B act₁ := pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 hact)
    have hle : π₁ B act₁ ≤ G.augStepPMF (G.toAugP1Strategy π₁)
        (fun _ _ ↦ PMF.pure (Classical.arbitrary G.P2Act)) 0
        ((MeasurableEquiv.piUnique _).symm (.q1 s B))
        (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2) := by
      have hq1_last : ((MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm (.q1 s B))
          ⟨0, mem_Iic.2 le_rfl⟩ = .q1 s B := rfl
      rw [G.augStepPMF_q1 _ _ 0 _ hq1_last, G.toAugP1Strategy_q1 π₁ 0 _ s B hq1_last]
      exact pmf_le_map_apply (π₁ B)
        (fun act ↦ AugState.qN s (G.postBelief B act.1) act.1 act.2) act₁
    exact (lt_of_lt_of_le hpos hle).ne'
  | @stepN s B' a σ q' _ hnat ih =>
    refine G.isAugASW_of_step π₁ ih (by simp) (Classical.arbitrary G.P2Act) ?_
    rw [G.augStepPMF_qN _ _ 0 _ rfl]
    exact (PMF.mem_support_iff _ _).1 hnat
  | @step2 s' B' σ _ β ih =>
    refine G.isAugASW_of_step π₁ ih (by simp) β ?_
    rw [G.augStepPMF_q2 _ _ 0 _ rfl, pmf_map_pure']
    simp

private lemma isAugASW_qF [Fintype S] [DecidableEq S] [Fintype A]
    (π₁ : G.AugP1Strategy) :
    G.IsAugASW .qF π₁ := by
  intro π₂
  rw [G.augPlayMeasureWith_augReachEvent_eq_one_iff, G.augPlayMeasureWith_eq_traj,
    measure_avoidFrom_eq_iInf]
  exact le_antisymm
    ((iInf_le _ 0).trans_eq (traj_avoidAfter_zero_of_mem _ 0 _ (by simp))) bot_le

private lemma isAugASW_qN_of_mem_goal [Fintype S] [DecidableEq S] [Fintype A]
    (habs : G.IsAbsorbingGoal) (π₁ : G.AugP1Strategy)
    {s : S} (hs : s ∈ G.goal) (B' : Finset S) (a : A) (σ : G.SenseAct) :
    G.IsAugASW (.qN s B' a σ) π₁ := by
  intro π₂
  rw [G.augPlayMeasureWith_augReachEvent_eq_one_iff, G.augPlayMeasureWith_eq_traj,
    measure_avoidFrom_eq_iInf]
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) bot_le
  rw [traj_avoidAfter_succ_of_notMem _ 0 0 _ (by simp)]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y = .qF
  · subst hy
    rw [traj_avoidAfter_zero_of_mem _ 1 _ (by simp), mul_zero]
  · have hnat : G.naturePMF s B' a σ = PMF.pure .qF :=
      G.naturePMF_of_subset_goal (habs s hs a) B' σ
    rw [G.augStepPMFWith_qN G.naturePMF π₁ π₂ 0 _ rfl, hnat,
      PMF.pure_apply_of_ne _ _ hy, zero_mul]

private lemma isAugASW_q1_of_mem_goal [Fintype S] [DecidableEq S] [Fintype A]
    (habs : G.IsAbsorbingGoal) (π₁ : G.AugP1Strategy)
    {s : S} (hs : s ∈ G.goal) (B : Finset S) :
    G.IsAugASW (.q1 s B) π₁ := by
  intro π₂
  rw [G.augPlayMeasureWith_augReachEvent_eq_one_iff, G.augPlayMeasureWith_eq_traj,
    measure_avoidFrom_eq_iInf]
  refine le_antisymm ((iInf_le _ 2).trans_eq ?_) bot_le
  set x₀ : (i : Iic 0) → AugState G :=
    (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm (.q1 s B)
  have hx₀ : x₀ ⟨0, mem_Iic.2 le_rfl⟩ = .q1 s B := rfl
  rw [traj_avoidAfter_succ_of_notMem _ 0 1 x₀ (by simp [hx₀])]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : G.augStepPMFWith G.naturePMF π₁ π₂ 0 x₀ y = 0
  · rw [hy, zero_mul]
  · have hy_mem : y ∈ ((π₁ 0 x₀).map
        (fun act₁ ↦ AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2)).support :=
      (PMF.mem_support_iff _ _).2 (by rwa [G.augStepPMFWith_q1 G.naturePMF π₁ π₂ 0 x₀ hx₀] at hy)
    rw [PMF.support_map, Set.mem_image] at hy_mem
    obtain ⟨act₁, _, rfl⟩ := hy_mem
    have hstep1 : Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMFWith G.naturePMF π₁ π₂ m)) 1
        (extendHom 0 x₀ (.qN s (G.postBelief B act₁.1) act₁.1 act₁.2))
        (avoidAfter 1 1 {.qF}) = 0 := by
      rw [traj_avoidAfter_succ_of_notMem _ 1 0 _ (by simp)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = .qF
      · subst hz
        rw [traj_avoidAfter_zero_of_mem _ 2 _ (by simp), mul_zero]
      · have hnat : G.naturePMF s (G.postBelief B act₁.1) act₁.1 act₁.2 = PMF.pure .qF :=
          G.naturePMF_of_subset_goal (habs s hs act₁.1) _ _
        rw [G.augStepPMFWith_qN G.naturePMF π₁ π₂ 1 _ (extendHom_last 0 x₀ _), hnat,
          PMF.pure_apply_of_ne _ _ hz, zero_mul]
    rw [hstep1, mul_zero]

/-- Known-initial-state completeness: when observations form equivalence classes, the goal set is
absorbing, and the initial state is known (`o₀ = {s₀}`), `q₀ ∈ algOutput` iff there exists a
belief-based almost-sure winning strategy from `q₀`. -/
theorem mem_algOutput_iff_exists_beliefASW_of_known_init [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A]
    (heq : G.IsEquivClassObs) (habs : G.IsAbsorbingGoal) (ho₀ : G.o₀ = {G.s₀}) :
    G.initialAugState ∈ G.algOutput ↔
      ∃ π₁ : G.BeliefStrategy, G.IsAugASW G.initialAugState (G.toAugP1Strategy π₁) := by
  constructor
  · intro h
    exact ⟨G.optimalStrategy, G.optimalStrategy_is_asw G.initialAugState h⟩
  · rintro ⟨π₁, hinit⟩
    let W : Finset (AugState G) :=
      by classical exact Finset.univ.filter fun q ↦
        G.ReachableUnder π₁ q ∨
          match q with
          | .q1 s B => s ∈ G.goal ∧ s ∈ B ∧ ∃ s₀' ∈ B, G.ReachableUnder π₁ (.q1 s₀' B)
          | .qN s _ _ _ => s ∈ G.goal
          | .qF => True
          | .q2 _ _ _ => False
    have hmemW : ∀ q, q ∈ W ↔
        G.ReachableUnder π₁ q ∨
          match q with
          | .q1 s B => s ∈ G.goal ∧ s ∈ B ∧ ∃ s₀' ∈ B, G.ReachableUnder π₁ (.q1 s₀' B)
          | .qN s _ _ _ => s ∈ G.goal
          | .qF => True
          | .q2 _ _ _ => False := fun q ↦ by classical simp [W]
    have hinitW : G.initialAugState ∈ W := (hmemW _).2 (Or.inl ReachableUnder.init)
    have hcons : G.IsBeliefConsistent W := by
      intro s B h
      rcases (hmemW _).1 h with hreach | ⟨_, hsB, _⟩
      · exact (G.reachableUnder_invariant π₁ heq habs ho₀ hreach).1
      · exact hsB
    have hclosed : G.IsBeliefClosed W := by
      intro s B h s' hs'
      have hexReach : ∃ s₀' ∈ B, G.ReachableUnder π₁ (.q1 s₀' B) := by
        rcases (hmemW _).1 h with hreach | ⟨_, _, hex⟩
        · exact ⟨s, (G.reachableUnder_invariant π₁ heq habs ho₀ hreach).1, hreach⟩
        · exact hex
      obtain ⟨s₀', hs₀'B, hreach⟩ := hexReach
      rw [hmemW]
      by_cases hs'G : s' ∈ G.goal
      · exact Or.inr ⟨hs'G, hs', s₀', hs₀'B, hreach⟩
      · exact Or.inl ((G.reachableUnder_invariant π₁ heq habs ho₀ hreach).2 s' hs' hs'G)
    have hinv : G.IsBeliefStrategyInvariant W π₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro s B h act₁ hact
        rw [hmemW]
        rcases (hmemW _).1 h with hreach | ⟨hsG, _, _⟩
        · exact Or.inl (ReachableUnder.step1 hreach hact)
        · exact Or.inr hsG
      · intro s B' a σ h q' hq'
        rw [hmemW]
        rcases (hmemW _).1 h with hreach | hsG
        · exact Or.inl (ReachableUnder.stepN hreach hq')
        · have hnat : G.naturePMF s B' a σ = PMF.pure .qF :=
            G.naturePMF_of_subset_goal (habs s hsG a) B' σ
          have hq'F : q' = .qF := by
            by_contra hne
            exact (PMF.mem_support_iff _ _).1 hq'
              (by rw [hnat]; exact PMF.pure_apply_of_ne _ _ hne)
          rw [hq'F]
          exact Or.inr trivial
      · intro s' B' σ h β
        rw [hmemW]
        rcases (hmemW _).1 h with hreach | hfalse
        · exact Or.inl (ReachableUnder.step2 hreach β)
        · exact False.elim hfalse
    have hasw : ∀ q ∈ W, G.IsAugASW q (G.toAugP1Strategy π₁) := by
      intro q hq
      rcases (hmemW q).1 hq with hreach | haux
      · exact G.reachableUnder_isAugASW π₁ hinit hreach
      · cases q with
        | qF => exact G.isAugASW_qF (G.toAugP1Strategy π₁)
        | q1 s B => exact G.isAugASW_q1_of_mem_goal habs (G.toAugP1Strategy π₁) haux.1 B
        | qN s B' a σ => exact G.isAugASW_qN_of_mem_goal habs (G.toAugP1Strategy π₁) haux B' a σ
        | q2 _ _ _ => exact False.elim haux
    have hmem : G.initialAugState ∈ G.beliefASWRegion :=
      ⟨W, π₁, hinitW, hclosed, hcons, hinv, hasw⟩
    exact Finset.mem_coe.1 (G.algOutput_eq_beliefASWRegion ▸ hmem)

end Lemma2

end StochasticSensorGame

end Papers.arxiv_2204_01584
