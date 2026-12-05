module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# General Result on Maximizing Utilitarian Welfare

Formalizes Appendix Section C (`sup:sec:gen_util_theorem`, `main.tex:2975-3061`) of
Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz, *"Resource Sharing Through Multi-Round Matchings"*
(`arXiv:2211.17199`).

## Main definitions

* `Papers.«arxiv-2211.17199».IsStrictlyIncreasingBenefit`: strict monotonicity of a benefit
  function `μ_i` on `{0, …, ρ_i}`.
* `Papers.«arxiv-2211.17199».commonEdgeCount`: number of edges shared by `M*` and `M'` across all
  `k` rounds (the termination measure).
* `Papers.«arxiv-2211.17199».modifyStep`: one outer iteration of the modification algorithm
  (`main.tex:3003-3020`), aligning an under-served agent `i` (`γ_i(M') < γ_i(M*)`) with `M*`.

## Main results

* `Papers.«arxiv-2211.17199».modifyStep_totalAssigned_ge` (Lemma at `main.tex:3022-3031`): in each
  iteration, total assigned rounds do not decrease.
* `Papers.«arxiv-2211.17199».modifySol_terminates` (Lemma at `main.tex:3033-3041`): every edge
  copied from `M*` persists and the modification algorithm terminates with
  `∀ i, γ_i(M*) ≤ γ_i(M')`.
* `Papers.«arxiv-2211.17199».modifySol_benefit_gt` (Lemma at `main.tex:3043-3056`): if
  `totalAssigned M* < totalAssigned M` and all `μ_i` are valid and strictly increasing, then
  `totalBenefit μ M* < totalBenefit μ M'`.
* `Papers.«arxiv-2211.17199».strictlyIncreasing_opt_maximizes_utilitarian` (Theorem `thm:total`,
  `main.tex:2980-3060`): any optimal `MaxTB-MRM` solution for valid strictly increasing benefit
  functions maximizes utilitarian welfare.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset

/-- A benefit function `μ` is strictly monotone increasing on `{0, …, ρ}` (`main.tex:2983-2984`). -/
def IsStrictlyIncreasingBenefit (ρ : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a < b → b ≤ ρ → μ a < μ b

/-- Characterization of `IsStrictlyIncreasingBenefit`. -/
theorem isStrictlyIncreasingBenefit_iff {ρ : ℕ} {μ : ℕ → ℝ} :
    IsStrictlyIncreasingBenefit ρ μ ↔ ∀ ⦃a b : ℕ⦄, a < b → b ≤ ρ → μ a < μ b := by rfl

/-- Number of edges shared between `M*` and `M'` across all `k` rounds. -/
def commonEdgeCount {inst : MRMInstance} (Mstar M' : KRoundMatching inst) : ℕ :=
  ∑ r : Fin inst.k, (Mstar.round r ∩ M'.round r).card

/-- `commonEdgeCount Mstar M'` is bounded above by `Mstar.totalAssigned`. -/
theorem commonEdgeCount_le_totalAssigned {inst : MRMInstance}
    (Mstar M' : KRoundMatching inst) :
    commonEdgeCount Mstar M' ≤ Mstar.totalAssigned := by
  rw [← Mstar.sum_card_round_eq_totalAssigned, commonEdgeCount]
  exact Finset.sum_le_sum fun r _ => Finset.card_le_card Finset.inter_subset_left

/-! ### Single-round edge copy and full agent iteration (`main.tex:3003-3020`) -/

/-- Copy agent `i`'s matched edge `(i, j)` in round `r` from `Mstar` into `M'`, removing any
conflicting edge incident to `j` in `M'.round r` (`main.tex:3013-3016`). -/
private noncomputable def copyRoundEdge {inst : MRMInstance} (Mstar M' : KRoundMatching inst)
    (i : Fin inst.n) (r : Fin inst.k)
    (hrStar : r ∈ Mstar.matchedRounds i) (hrNot : r ∉ M'.matchedRounds i) :
    KRoundMatching inst := by
  classical
  let j : Fin inst.m := ((Mstar.mem_matchedRounds_iff).1 hrStar).choose
  have hij : (i, j) ∈ Mstar.round r := ((Mstar.mem_matchedRounds_iff).1 hrStar).choose_spec
  exact {
    round := fun r' =>
      if r' = r then insert (i, j) ((M'.round r).filter fun e => e.2 ≠ j) else M'.round r'
    isMatching := fun r' => by
      split_ifs with hr'
      · rcases hr' with rfl
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases mem_insert.1 he with rfl | he
          · exact (Mstar.isMatching r').1 _ hij
          · exact (M'.isMatching r').1 _ (mem_filter.1 he).1
        · intro a b₁ b₂ h₁ h₂
          rcases mem_insert.1 h₁ with h₁ | h₁ <;> rcases mem_insert.1 h₂ with h₂ | h₂
          · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
          · exfalso
            have ha : a = i := (Prod.mk.inj h₁).1
            subst ha
            exact hrNot ((M'.mem_matchedRounds_iff).2 ⟨b₂, (mem_filter.1 h₂).1⟩)
          · exfalso
            have ha : a = i := (Prod.mk.inj h₂).1
            subst ha
            exact hrNot ((M'.mem_matchedRounds_iff).2 ⟨b₁, (mem_filter.1 h₁).1⟩)
          · exact (M'.isMatching r').2.1 a b₁ b₂ (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
        · intro a₁ a₂ b h₁ h₂
          rcases mem_insert.1 h₁ with h₁ | h₁ <;> rcases mem_insert.1 h₂ with h₂ | h₂
          · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
          · exfalso
            have hb : b = j := (Prod.mk.inj h₁).2
            exact (mem_filter.1 h₂).2 hb
          · exfalso
            have hb : b = j := (Prod.mk.inj h₂).2
            exact (mem_filter.1 h₁).2 hb
          · exact (M'.isMatching r').2.2 a₁ a₂ b (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
      · exact M'.isMatching r'
    mem_permRounds := fun r' e he => by
      split_ifs at he with hr'
      · rcases hr' with rfl
        rcases mem_insert.1 he with rfl | he
        · exact Mstar.mem_permRounds r' _ hij
        · exact M'.mem_permRounds r' _ (mem_filter.1 he).1
      · exact M'.mem_permRounds r' _ he
  }

private theorem copyRoundEdge_props {inst : MRMInstance} (Mstar M' : KRoundMatching inst)
    (i : Fin inst.n) (r : Fin inst.k)
    (hrStar : r ∈ Mstar.matchedRounds i) (hrNot : r ∉ M'.matchedRounds i) :
    let M'' := copyRoundEdge Mstar M' i r hrStar hrNot
    (M'.totalAssigned ≤ M''.totalAssigned) ∧
    (commonEdgeCount Mstar M'' = commonEdgeCount Mstar M' + 1) ∧
    (M''.matchedRounds i = insert r (M'.matchedRounds i)) ∧
    (∀ i' : Fin inst.n, i' ≠ i → M''.matchedRounds i' ⊆ M'.matchedRounds i') ∧
    (∀ r' : Fin inst.k, Mstar.round r' ∩ M'.round r' ⊆ Mstar.round r' ∩ M''.round r') := by
  classical
  dsimp only [copyRoundEdge]
  set j : Fin inst.m := ((Mstar.mem_matchedRounds_iff).1 hrStar).choose
  have hij : (i, j) ∈ Mstar.round r := ((Mstar.mem_matchedRounds_iff).1 hrStar).choose_spec
  set M'' : KRoundMatching inst := copyRoundEdge Mstar M' i r hrStar hrNot
  have hround_r : M''.round r = insert (i, j) ((M'.round r).filter fun e => e.2 ≠ j) := by
    simp [M'', copyRoundEdge, j]
  have hround_ne : ∀ r' ≠ r, M''.round r' = M'.round r' := by
    intro r' hr'; simp [M'', copyRoundEdge, hr']
  -- `(i, j)` is not in the filtered set
  have hnotmem_filt : (i, j) ∉ (M'.round r).filter (fun e => e.2 ≠ j) := by simp
  -- At most one edge in `M'.round r` has second coordinate `j`
  have hremoved_le : ((M'.round r).filter fun e => e.2 = j).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    have he₁ := (mem_filter.1 h₁).2
    have he₂ := (mem_filter.1 h₂).2
    have ha := (M'.isMatching r).2.2 e₁.1 e₂.1 j
      (he₁ ▸ (mem_filter.1 h₁).1) (he₂ ▸ (mem_filter.1 h₂).1)
    exact Prod.ext ha (he₁.trans he₂.symm)
  have hcard_r : (M'.round r).card ≤ (M''.round r).card := by
    rw [hround_r, Finset.card_insert_of_notMem hnotmem_filt]
    have hdisj : Disjoint ((M'.round r).filter fun e => e.2 = j)
        ((M'.round r).filter fun e => e.2 ≠ j) := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
    have hunion : ((M'.round r).filter fun e => e.2 = j) ∪
        ((M'.round r).filter fun e => e.2 ≠ j) = M'.round r := by
      ext e; simp only [mem_union, mem_filter]; tauto
    have hsplit : ((M'.round r).filter fun e => e.2 = j).card +
        ((M'.round r).filter fun e => e.2 ≠ j).card = (M'.round r).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  -- 1. Total assigned does not decrease
  have htot : M'.totalAssigned ≤ M''.totalAssigned := by
    rw [← M'.sum_card_round_eq_totalAssigned, ← M''.sum_card_round_eq_totalAssigned]
    refine Finset.sum_le_sum fun r' _ => ?_
    by_cases hr' : r' = r
    · subst hr'; exact hcard_r
    · rw [hround_ne r' hr']
  -- 2. Intersection in round `r` gains exactly `(i, j)` and loses nothing
  have hinter_r : Mstar.round r ∩ M''.round r = insert (i, j) (Mstar.round r ∩ M'.round r) := by
    ext e
    simp only [mem_inter, hround_r, mem_insert, mem_filter]
    constructor
    · rintro ⟨hStar, rfl | ⟨hM', _⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hStar, hM'⟩
    · rintro (rfl | ⟨hStar, hM'⟩)
      · exact ⟨hij, Or.inl rfl⟩
      · refine ⟨hStar, Or.inr ⟨hM', ?_⟩⟩
        intro hej
        have ha := (Mstar.isMatching r).2.2 e.1 i j (hej ▸ hStar) hij
        exact hrNot ((M'.mem_matchedRounds_iff).2 ⟨e.2, ha ▸ hM'⟩)
  have hnot_inter : (i, j) ∉ Mstar.round r ∩ M'.round r := by
    intro h
    exact hrNot ((M'.mem_matchedRounds_iff).2 ⟨j, (mem_inter.1 h).2⟩)
  have hcomm : commonEdgeCount Mstar M'' = commonEdgeCount Mstar M' + 1 := by
    simp only [commonEdgeCount]
    rw [← Finset.add_sum_erase _ _ (mem_univ r),
      ← Finset.add_sum_erase _ (fun r' => (Mstar.round r' ∩ M'.round r').card) (mem_univ r)]
    have hrest : ∑ r' ∈ univ.erase r, (Mstar.round r' ∩ M''.round r').card =
        ∑ r' ∈ univ.erase r, (Mstar.round r' ∩ M'.round r').card := by
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [hround_ne r' (mem_erase.1 hr').1]
    rw [hrest, hinter_r, Finset.card_insert_of_notMem hnot_inter]
    omega
  -- 3. `M''.matchedRounds i = insert r (M'.matchedRounds i)`
  have hmr_i : M''.matchedRounds i = insert r (M'.matchedRounds i) := by
    ext r'
    simp only [KRoundMatching.mem_matchedRounds_iff, mem_insert]
    by_cases hr' : r' = r
    · subst hr'
      simp only [hround_r, mem_insert, mem_filter, true_or, iff_true]
      exact ⟨j, Or.inl rfl⟩
    · simp only [hround_ne r' hr', hr', false_or]
  -- 4. For `i' ≠ i`, `M''.matchedRounds i' ⊆ M'.matchedRounds i'`
  have hmr_ne : ∀ i' : Fin inst.n, i' ≠ i → M''.matchedRounds i' ⊆ M'.matchedRounds i' := by
    intro i' hi' r' hr'
    rw [KRoundMatching.mem_matchedRounds_iff] at hr' ⊢
    obtain ⟨j', hj'⟩ := hr'
    by_cases heq : r' = r
    · subst heq
      rw [hround_r, mem_insert] at hj'
      rcases hj' with h1 | h2
      · exact absurd (Prod.mk.inj h1).1 hi'
      · exact ⟨j', (mem_filter.1 h2).1⟩
    · rw [hround_ne r' heq] at hj'
      exact ⟨j', hj'⟩
  -- 5. Edges from `Mstar` already in `M'` are preserved
  have hpres : ∀ r' : Fin inst.k,
      Mstar.round r' ∩ M'.round r' ⊆ Mstar.round r' ∩ M''.round r' := by
    intro r'
    by_cases heq : r' = r
    · subst heq
      rw [hinter_r]
      exact Finset.subset_insert _ _
    · rw [hround_ne r' heq]
  exact ⟨htot, hcomm, hmr_i, hmr_ne, hpres⟩

/-- Apply `copyRoundEdge` sequentially across a list `L` of distinct rounds in
`Mstar.matchedRounds i \ M'.matchedRounds i` (`main.tex:3011-3016`). -/
private theorem copyRoundList_exists {inst : MRMInstance} (Mstar M' : KRoundMatching inst)
    (i : Fin inst.n) (R : Finset (Fin inst.k))
    (hR : R ⊆ Mstar.matchedRounds i \ M'.matchedRounds i) :
    ∃ M'' : KRoundMatching inst,
      M'.totalAssigned ≤ M''.totalAssigned ∧
      commonEdgeCount Mstar M'' = commonEdgeCount Mstar M' + R.card ∧
      M''.matchedRounds i = M'.matchedRounds i ∪ R ∧
      (∀ i' : Fin inst.n, i' ≠ i → M''.matchedRounds i' ⊆ M'.matchedRounds i') ∧
      (∀ r' : Fin inst.k, Mstar.round r' ∩ M'.round r' ⊆ Mstar.round r' ∩ M''.round r') := by
  classical
  induction R using Finset.induction_on generalizing M' with
  | empty =>
    exact ⟨M', le_rfl, by simp, by simp, fun _ _ => Subset.rfl, fun _ => Subset.rfl⟩
  | insert r S hrS ih =>
    have hr_mem : r ∈ Mstar.matchedRounds i \ M'.matchedRounds i := hR (mem_insert_self r S)
    have hrStar : r ∈ Mstar.matchedRounds i := (mem_sdiff.1 hr_mem).1
    have hrNot : r ∉ M'.matchedRounds i := (mem_sdiff.1 hr_mem).2
    let M1 := copyRoundEdge Mstar M' i r hrStar hrNot
    obtain ⟨htot1, hcomm1, hmr1_i, hmr1_ne, hpres1⟩ :=
      copyRoundEdge_props Mstar M' i r hrStar hrNot
    have hSsub : S ⊆ Mstar.matchedRounds i \ M1.matchedRounds i := by
      intro s hs
      have hs_mem := hR (mem_insert_of_mem hs)
      rw [mem_sdiff, hmr1_i, mem_insert]
      exact ⟨(mem_sdiff.1 hs_mem).1,
        fun h => h.elim (fun heq => hrS (heq ▸ hs)) (mem_sdiff.1 hs_mem).2⟩
    obtain ⟨M2, htot2, hcomm2, hmr2_i, hmr2_ne, hpres2⟩ := ih M1 hSsub
    refine ⟨M2, htot1.trans htot2, ?_, ?_, fun i' hi' => (hmr2_ne i' hi').trans (hmr1_ne i' hi'),
      fun r' => (hpres1 r').trans (hpres2 r')⟩
    · rw [hcomm2, hcomm1, Finset.card_insert_of_notMem hrS]; omega
    · rw [hmr2_i, hmr1_i]
      ext x
      simp [mem_union, mem_insert]

/-- One outer iteration of the modification algorithm (`main.tex:3007-3018`): given `Mstar` and
bounded `M'` with an agent `i` satisfying `M'.assignedCount i < Mstar.assignedCount i`, copy
`Mstar.assignedCount i - M'.assignedCount i` rounds of `i` from `Mstar` into `M'`. -/
theorem modifyStep_exists {inst : MRMInstance} {Mstar M' : KRoundMatching inst}
    (hStarB : Mstar.IsBounded) (hB : M'.IsBounded)
    {i : Fin inst.n} (hlt : M'.assignedCount i < Mstar.assignedCount i) :
    ∃ M'' : KRoundMatching inst,
      M''.IsBounded ∧
      M'.totalAssigned ≤ M''.totalAssigned ∧
      commonEdgeCount Mstar M'' =
        commonEdgeCount Mstar M' + (Mstar.assignedCount i - M'.assignedCount i) ∧
      M''.assignedCount i = Mstar.assignedCount i ∧
      (∀ r' : Fin inst.k, Mstar.round r' ∩ M'.round r' ⊆ Mstar.round r' ∩ M''.round r') := by
  classical
  have hdiff_ge : Mstar.assignedCount i - M'.assignedCount i ≤
      (Mstar.matchedRounds i \ M'.matchedRounds i).card := by
    have h1 : (Mstar.matchedRounds i).card ≤
        (Mstar.matchedRounds i \ M'.matchedRounds i).card + (M'.matchedRounds i).card := by
      have hsub : Mstar.matchedRounds i ⊆
          (Mstar.matchedRounds i \ M'.matchedRounds i) ∪ M'.matchedRounds i := by
        intro x hx
        by_cases hx' : x ∈ M'.matchedRounds i
        · exact mem_union_right _ hx'
        · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hx'⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [KRoundMatching.assignedCount_eq_card] at hlt ⊢
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff_ge
  obtain ⟨M'', htot, hcomm, hmr_i, hmr_ne, hpres⟩ := copyRoundList_exists Mstar M' i R hRsub
  have hdisj : Disjoint (M'.matchedRounds i) R := by
    rw [Finset.disjoint_left]
    intro r hrM hrR
    exact (mem_sdiff.1 (hRsub hrR)).2 hrM
  have hcnt_i : M''.assignedCount i = Mstar.assignedCount i := by
    rw [KRoundMatching.assignedCount_eq_card, hmr_i, Finset.card_union_of_disjoint hdisj, hRcard,
      ← KRoundMatching.assignedCount_eq_card]
    omega
  have hB'' : M''.IsBounded := by
    rw [KRoundMatching.isBounded_iff]
    intro i'
    by_cases hi' : i' = i
    · subst hi'; rw [hcnt_i]; exact (KRoundMatching.isBounded_iff Mstar).1 hStarB i'
    · rw [KRoundMatching.assignedCount_eq_card]
      exact (Finset.card_le_card (hmr_ne i' hi')).trans
        ((KRoundMatching.assignedCount_eq_card M' i') ▸ (KRoundMatching.isBounded_iff M').1 hB i')
  exact ⟨M'', hB'', htot, by rw [hcomm, hRcard], hcnt_i, hpres⟩

/-- **Lemmas at `main.tex:3022-3041` (non-decreasing total assignments & termination)**:
iterating `modifyStep_exists` from any bounded `M` terminates in at most
`Mstar.totalAssigned - commonEdgeCount Mstar M` steps at a bounded `k`-round matching `M'` with
`M.totalAssigned ≤ M'.totalAssigned` and `∀ i, Mstar.assignedCount i ≤ M'.assignedCount i`. -/
theorem modifySol_terminates {inst : MRMInstance} {Mstar M : KRoundMatching inst}
    (hStarB : Mstar.IsBounded) (hB : M.IsBounded) :
    ∃ M' : KRoundMatching inst,
      M'.IsBounded ∧
      M.totalAssigned ≤ M'.totalAssigned ∧
      ∀ i : Fin inst.n, Mstar.assignedCount i ≤ M'.assignedCount i := by
  -- Strong induction on the remaining gap `d = Mstar.totalAssigned - commonEdgeCount Mstar M`
  suffices ∀ d : ℕ, ∀ M₀ : KRoundMatching inst,
      M₀.IsBounded → Mstar.totalAssigned - commonEdgeCount Mstar M₀ ≤ d →
      ∃ M' : KRoundMatching inst,
        M'.IsBounded ∧ M₀.totalAssigned ≤ M'.totalAssigned ∧
        ∀ i : Fin inst.n, Mstar.assignedCount i ≤ M'.assignedCount i from
    this (Mstar.totalAssigned - commonEdgeCount Mstar M) M hB le_rfl
  intro d
  induction d with
  | zero =>
    intro M₀ hB₀ hgap
    by_cases hdone : ∀ i : Fin inst.n, Mstar.assignedCount i ≤ M₀.assignedCount i
    · exact ⟨M₀, hB₀, le_rfl, hdone⟩
    · exfalso
      push Not at hdone
      obtain ⟨i, hlt⟩ := hdone
      obtain ⟨M₁, _, _, hcomm, _, _⟩ := modifyStep_exists hStarB hB₀ hlt
      have hle1 := commonEdgeCount_le_totalAssigned Mstar M₁
      omega
  | succ d ih =>
    intro M₀ hB₀ hgap
    by_cases hdone : ∀ i : Fin inst.n, Mstar.assignedCount i ≤ M₀.assignedCount i
    · exact ⟨M₀, hB₀, le_rfl, hdone⟩
    · push Not at hdone
      obtain ⟨i, hlt⟩ := hdone
      obtain ⟨M₁, hB₁, htot₁, hcomm₁, _, _⟩ := modifyStep_exists hStarB hB₀ hlt
      have hgap₁ : Mstar.totalAssigned - commonEdgeCount Mstar M₁ ≤ d := by
        rw [hcomm₁]
        omega
      obtain ⟨M', hB', htot', hge'⟩ := ih M₁ hB₁ hgap₁
      exact ⟨M', hB', htot₁.trans htot', hge'⟩

/-- **Lemma at `main.tex:3043-3056`**: if `M'` is bounded, satisfies
`∀ i, Mstar.assignedCount i ≤ M'.assignedCount i`, and has strictly larger total assigned rounds
than `Mstar`, then `totalBenefit μ Mstar < totalBenefit μ M'` for any strictly increasing benefit
family `μ`. -/
theorem modifySol_benefit_gt {inst : MRMInstance} {μ : BenefitFamily inst}
    (hstrict : ∀ i, IsStrictlyIncreasingBenefit (inst.req i) (μ i))
    {Mstar M' : KRoundMatching inst} (hB' : M'.IsBounded)
    (hge : ∀ i : Fin inst.n, Mstar.assignedCount i ≤ M'.assignedCount i)
    (htot : Mstar.totalAssigned < M'.totalAssigned) :
    totalBenefit μ Mstar < totalBenefit μ M' := by
  have hex : ∃ i : Fin inst.n, Mstar.assignedCount i < M'.assignedCount i := by
    by_contra hall
    push Not at hall
    have heq : M'.totalAssigned ≤ Mstar.totalAssigned := by
      rw [KRoundMatching.totalAssigned_eq_sum, KRoundMatching.totalAssigned_eq_sum]
      exact Finset.sum_le_sum fun i _ => hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  rw [totalBenefit_eq_sum, totalBenefit_eq_sum]
  have hB'' := (KRoundMatching.isBounded_iff M').1 hB'
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, mem_univ i₀, hstrict i₀ hi₀ (hB'' i₀)⟩
  rcases eq_or_lt_of_le (hge i) with heq | hlt
  · rw [heq]
  · exact le_of_lt (hstrict i hlt (hB'' i))

/-- **Theorem `thm:total` (`main.tex:2980-3060`)**: Suppose the benefit function `μ_i` of each agent
`x_i` is valid and strictly monotone increasing on `{0, …, ρ_i}`. Then any bounded `k`-round
matching `M*` that maximizes total benefit `totalBenefit μ` also maximizes utilitarian welfare
`totalAssigned` over all bounded `k`-round matchings. -/
theorem strictlyIncreasing_opt_maximizes_utilitarian {inst : MRMInstance} {μ : BenefitFamily inst}
    (_hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    (hstrict : ∀ i, IsStrictlyIncreasingBenefit (inst.req i) (μ i))
    {Mstar : KRoundMatching inst} (hopt : IsOptimalMaxTB μ Mstar) :
    ∀ M : KRoundMatching inst, M.IsBounded → M.totalAssigned ≤ Mstar.totalAssigned := by
  intro M hB
  by_contra hlt
  push Not at hlt
  obtain ⟨M', hB', htot', hge'⟩ := modifySol_terminates hopt.bounded hB
  have hgt : totalBenefit μ Mstar < totalBenefit μ M' :=
    modifySol_benefit_gt hstrict hB' hge' (lt_of_lt_of_le hlt htot')
  have hle : totalBenefit μ M' ≤ totalBenefit μ Mstar := hopt.le_of_bounded M' hB'
  linarith

end Papers.arxiv_2211_17199
