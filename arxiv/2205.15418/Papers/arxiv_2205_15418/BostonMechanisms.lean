module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.PreferencesAndSD

/-!
# Naive and Adaptive Boston Assignment Mechanisms

This module formalizes the concrete round-by-round executions and structural invariants of the
Naive Boston (`nb*`) and Adaptive Boston (`ab*`) assignment algorithms of Pritchard and Wilson
(`arXiv:2205.15418v1`, Section 2.1).

## Main declarations

- `Papers.arxiv_2205_15418.nbState`, `nbUnmatched`, `nbAvail`, `nbMatchedAt`, `nbExitRound`,
  `nbPrefRank`, `nbAgentCount`, `nbTotalCount`, `nbObtainedCount`, `nbIndivExitRound`:
  Naive Boston state evolution, round matching, exit round, and population/individual counts.
- `Papers.arxiv_2205_15418.abState`, `abUnmatched`, `abAvail`, `abMatchedAt`, `abExitRound`,
  `abAgentBidRank`, `abPrefRank`, `abAgentCount`, `abTotalCount`, `abBiddingCount`,
  `abUnmatchedBiddingCount`, `abMatchedBiddingCount`, `abObtainedCount`, `abIndivExitRound`,
  `abIndivBidRank`:
  Adaptive Boston state evolution, bid ranks, exit rounds, and population/individual counts.

## Source correspondence

- `arxiv.tex`, Section 2.1

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

private lemma filter_Icc_eq_Icc_card_of_downward {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hmono : ∀ r, 1 ≤ r → P (r + 1) → P r) :
    (Finset.Icc 1 n).filter P = Finset.Icc 1 ((Finset.Icc 1 n).filter P).card := by
  let S := (Finset.Icc 1 n).filter P
  have h_down : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → P r₂ → P r₁ := by
    intro r₁ r₂ hr1 hle
    induction r₂, hle using Nat.le_induction with
    | base => exact id
    | succ k hle ih => exact fun hk1 ↦ ih (hmono k (hr1.trans hle) hk1)
  have h_sub_r : ∀ r ∈ S, Finset.Icc 1 r ⊆ S := by
    intro r hr k hk
    rw [Finset.mem_Icc] at hk
    rcases Finset.mem_filter.mp hr with ⟨hrI, hPr⟩
    rw [Finset.mem_Icc] at hrI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans hrI.2⟩,
      h_down k r hk.1 hk.2 hPr⟩
  have h_sub : S ⊆ Finset.Icc 1 S.card := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have h_card : r ≤ S.card := by
      have := Finset.card_le_card (h_sub_r r hr)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact Finset.mem_Icc.mpr ⟨hr1, h_card⟩
  exact Finset.eq_of_subset_of_card_le h_sub (by rw [Nat.card_Icc, Nat.add_sub_cancel])

/-! ### Mechanism 1: Naive Boston (`nb*`) -/

/-- Round-`r` bid of agent `a : Fin n` in Naive Boston (`1 ≤ r ≤ n`): his `r`-th preference
`π a ⟨r - 1, _⟩`. -/
def nbBid (n : ℕ) (π : Profile n) (r : ℕ) (hr : r ≤ n) (a : Fin n) : Fin n :=
  π a ⟨r - 1, by have := a.isLt; omega⟩

/-- Unmatched agents in `st.1` matched during a Naive Boston round `r` from state `st`. -/
def nbMatchedFrom (n : ℕ) (π : Profile n) (r : ℕ) (hr : r ≤ n)
    (st : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
  st.1.filter (fun a ↦
    nbBid n π r hr a ∈ st.2 ∧ ∀ b ∈ st.1, b < a → nbBid n π r hr b ≠ nbBid n π r hr a)

/-- One round step of Naive Boston from state `(U, A)` at round `r`. -/
def nbStep (n : ℕ) (π : Profile n) (r : ℕ)
    (st : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if h : 1 ≤ r ∧ r ≤ n then
    let matched := nbMatchedFrom n π r h.2 st
    (st.1 \ matched, st.2 \ matched.image (nbBid n π r h.2))
  else
    st

/-- State `(unmatched agents, available items)` of Naive Boston at the start of round `r`. -/
def nbState (n : ℕ) (π : Profile n) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (Finset.univ, Finset.univ)
  | r + 1 => nbStep n π r (nbState n π r)

/-- Equation lemma for `nbState` at `r + 1`. -/
theorem nbState_succ (n : ℕ) (π : Profile n) (r : ℕ) :
    nbState n π (r + 1) = nbStep n π r (nbState n π r) := rfl

/-- Unmatched agents remaining at the start of round `r` in Naive Boston. -/
def nbUnmatched (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  (nbState n π r).1

/-- Available items remaining at the start of round `r` in Naive Boston. -/
def nbAvail (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  (nbState n π r).2

/-- Set of agents permanently matched during round `r` in Naive Boston. -/
def nbMatchedAt (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  if h : 1 ≤ r ∧ r ≤ n then nbMatchedFrom n π r h.2 (nbState n π r) else ∅

@[simp]
theorem nbUnmatched_zero (n : ℕ) (π : Profile n) : nbUnmatched n π 0 = Finset.univ := rfl

@[simp]
theorem nbAvail_zero (n : ℕ) (π : Profile n) : nbAvail n π 0 = Finset.univ := rfl

@[simp]
theorem nbUnmatched_one (n : ℕ) (π : Profile n) : nbUnmatched n π 1 = Finset.univ := rfl

@[simp]
theorem nbAvail_one (n : ℕ) (π : Profile n) : nbAvail n π 1 = Finset.univ := rfl

/-- Characterization of agents matched at round `r` (`1 ≤ r ≤ n`) in Naive Boston. -/
theorem mem_nbMatchedAt_iff_of_le (n : ℕ) (π : Profile n) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ n) (a : Fin n) :
    a ∈ nbMatchedAt n π r ↔
      a ∈ nbUnmatched n π r ∧ nbBid n π r hr a ∈ nbAvail n π r ∧
        ∀ b ∈ nbUnmatched n π r, b < a → nbBid n π r hr b ≠ nbBid n π r hr a := by
  have h : 1 ≤ r ∧ r ≤ n := ⟨hr1, hr⟩
  unfold nbMatchedAt
  rw [dite_eq_left h]
  exact Finset.mem_filter

/-- Every agent matched at round `r` in Naive Boston was unmatched at the start of round `r`. -/
theorem nbMatchedAt_subset_nbUnmatched (n : ℕ) (π : Profile n) (r : ℕ) :
    nbMatchedAt n π r ⊆ nbUnmatched n π r := by
  unfold nbMatchedAt; split_ifs with h
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- At round `r + 1`, the unmatched agents in Naive Boston are those from round `r` minus
`nbMatchedAt n π r`. -/
theorem nbUnmatched_succ (n : ℕ) (π : Profile n) (r : ℕ) :
    nbUnmatched n π (r + 1) = nbUnmatched n π r \ nbMatchedAt n π r := by
  dsimp only [nbUnmatched, nbMatchedAt]
  rw [nbState_succ, nbStep]
  split_ifs with h <;> simp

/-- Available items at round `r + 1` (`1 ≤ r ≤ n`) in Naive Boston. -/
theorem nbAvail_succ_of_le (n : ℕ) (π : Profile n) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) :
    nbAvail n π (r + 1) = nbAvail n π r \ (nbMatchedAt n π r).image (nbBid n π r hr) := by
  have h : 1 ≤ r ∧ r ≤ n := ⟨hr1, hr⟩
  dsimp only [nbAvail, nbMatchedAt]
  rw [nbState_succ, nbStep, dite_eq_left h, dite_eq_left h]

/-- Membership in `nbMatchedAt n π r` is equivalent to being present at round `r` and not present
at round `r + 1`. -/
theorem mem_nbMatchedAt_iff (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) :
    a ∈ nbMatchedAt n π r ↔ a ∈ nbUnmatched n π r ∧ a ∉ nbUnmatched n π (r + 1) := by
  have h_sub := nbMatchedAt_subset_nbUnmatched n π r
  rw [nbUnmatched_succ, Finset.mem_sdiff]
  exact ⟨fun ha ↦ ⟨h_sub ha, fun h ↦ h.2 ha⟩, fun ⟨ha, hnot⟩ ↦ by_contra fun h ↦ hnot ⟨ha, h⟩⟩

/-- The set of unmatched agents in Naive Boston decreases monotonically with the round number. -/
theorem nbUnmatched_subset_of_le (n : ℕ) (π : Profile n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    nbUnmatched n π r₂ ⊆ nbUnmatched n π r₁ := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => rw [nbUnmatched_succ]; exact Finset.sdiff_subset.trans ih

/-- The set of available items in Naive Boston decreases monotonically with the round number. -/
theorem nbAvail_subset_of_le (n : ℕ) (π : Profile n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    nbAvail n π r₂ ⊆ nbAvail n π r₁ := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    have h_step : nbAvail n π (k + 1) ⊆ nbAvail n π k := by
      dsimp only [nbAvail]
      rw [nbState_succ, nbStep]
      split_ifs
      · exact Finset.sdiff_subset
      · exact Finset.Subset.rfl
    exact h_step.trans ih

/-- At every round `r`, the number of unmatched agents in Naive Boston equals the number of
available items. -/
theorem card_nbUnmatched_eq_card_nbAvail (n : ℕ) (π : Profile n) (r : ℕ) :
    (nbUnmatched n π r).card = (nbAvail n π r).card := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : 1 ≤ r ∧ r ≤ n
    · rw [nbUnmatched_succ, nbAvail_succ_of_le n π h.1 h.2]
      have h_sub_U := nbMatchedAt_subset_nbUnmatched n π r
      have h_sub_A : (nbMatchedAt n π r).image (nbBid n π r h.2) ⊆ nbAvail n π r := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
        exact ((mem_nbMatchedAt_iff_of_le n π h.1 h.2 a).mp ha).2.1
      have h_inj : Set.InjOn (nbBid n π r h.2) (nbMatchedAt n π r) := by
        intro a₁ ha₁ a₂ ha₂ h_eq
        have h₁ := (mem_nbMatchedAt_iff_of_le n π h.1 h.2 a₁).mp ha₁
        have h₂ := (mem_nbMatchedAt_iff_of_le n π h.1 h.2 a₂).mp ha₂
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact absurd h_eq (h₂.2.2 a₁ h₁.1 hlt)
        · rfl
        · exact absurd h_eq.symm (h₁.2.2 a₂ h₂.1 hgt)
      rw [Finset.card_sdiff_of_subset h_sub_U, Finset.card_sdiff_of_subset h_sub_A,
        Finset.card_image_of_injOn h_inj, ih]
    · have hU : nbUnmatched n π (r + 1) = nbUnmatched n π r := by
        dsimp only [nbUnmatched]; rw [nbState_succ, nbStep, dite_eq_right h]
      have hA : nbAvail n π (r + 1) = nbAvail n π r := by
        dsimp only [nbAvail]; rw [nbState_succ, nbStep, dite_eq_right h]
      rw [hU, hA, ih]

/-- If agent `a` is present at round `r` (`1 ≤ r ≤ n`) in Naive Boston, then his round-`r` bid item
is not available at round `r + 1`. -/
theorem not_mem_nbAvail_succ_of_mem_nbUnmatched (n : ℕ) (π : Profile n) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ n) {a : Fin n} (ha : a ∈ nbUnmatched n π r) :
    nbBid n π r hr a ∉ nbAvail n π (r + 1) := by
  rw [nbAvail_succ_of_le n π hr1 hr, Finset.mem_sdiff, not_and]
  intro h_in_avail
  rw [not_not, Finset.mem_image]
  let S := (nbUnmatched n π r).filter (fun b ↦ nbBid n π r hr b = nbBid n π r hr a)
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let b₀ := S.min' hS
  rcases Finset.mem_filter.mp (Finset.min'_mem S hS) with ⟨hb₀_U, hb₀_bid⟩
  refine ⟨b₀, (mem_nbMatchedAt_iff_of_le n π hr1 hr b₀).mpr ⟨hb₀_U, hb₀_bid.symm ▸ h_in_avail,
    fun c hc_U hcb₀ h_eq ↦ ?_⟩, hb₀_bid⟩
  exact not_le_of_gt hcb₀ (Finset.min'_le S c (Finset.mem_filter.mpr ⟨hc_U, h_eq.trans hb₀_bid⟩))

/-- If agent `a` is still unmatched at round `r` in Naive Boston, then none of his first `r - 1`
preferences (`k.val + 1 < r`) is available at round `r`. -/
theorem not_mem_nbAvail_of_lt (n : ℕ) (π : Profile n) {r : ℕ} {a : Fin n}
    (ha : a ∈ nbUnmatched n π r) (k : Fin n) (hk : (k : ℕ) + 1 < r) :
    π a k ∉ nbAvail n π r := by
  let r₀ := (k : ℕ) + 1
  have hr₀1 : 1 ≤ r₀ := by omega
  have hr₀n : r₀ ≤ n := by have := k.isLt; omega
  have ha₀ : a ∈ nbUnmatched n π r₀ := nbUnmatched_subset_of_le n π (by omega) ha
  have h_not := not_mem_nbAvail_succ_of_mem_nbUnmatched n π hr₀1 hr₀n ha₀
  have h_bid : nbBid n π r₀ hr₀n a = π a k := by dsimp [nbBid]; congr 1
  rw [h_bid] at h_not
  exact fun h_mem ↦ h_not (nbAvail_subset_of_le n π hk h_mem)

/-- By round `n + 1`, Naive Boston has matched all agents (`nbUnmatched n π (n + 1) = ∅`). -/
theorem nbUnmatched_add_one_eq_empty (n : ℕ) (π : Profile n) :
    nbUnmatched n π (n + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h_pos : 0 < (nbAvail n π (n + 1)).card := by
    rw [← card_nbUnmatched_eq_card_nbAvail]; exact Finset.card_pos.mpr ⟨a, ha⟩
  rcases Finset.card_pos.mp h_pos with ⟨i, hi⟩
  let k : Fin n := (π a).symm i
  have h_not := not_mem_nbAvail_of_lt n π ha k (by have := k.isLt; omega)
  rw [Equiv.apply_symm_apply] at h_not
  exact h_not hi

/-- The round number `1 ≤ r ≤ n` at which agent `a` is matched in Naive Boston. -/
def nbExitRound (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r ↦ a ∈ nbUnmatched n π r)).card

/-- For every agent `a : Fin n`, `1 ≤ nbExitRound n π a ≤ n`. -/
theorem nbExitRound_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ nbExitRound n π a ∧ nbExitRound n π a ≤ n := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  have h_eq := filter_Icc_eq_Icc_card_of_downward (n := n) (fun r ↦ a ∈ nbUnmatched n π r)
    (fun r _ hr1 ↦ nbUnmatched_subset_of_le n π (Nat.le_succ r) hr1)
  have h1 : 1 ∈ (Finset.Icc 1 n).filter (fun r ↦ a ∈ nbUnmatched n π r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, Finset.mem_univ a⟩
  rw [h_eq, Finset.mem_Icc] at h1
  have h_le : nbExitRound n π a ≤ n := by
    have := Finset.card_filter_le (Finset.Icc 1 n) (fun r ↦ a ∈ nbUnmatched n π r)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact ⟨h1.2, h_le⟩

/-- For `1 ≤ r`, agent `a` is present at round `r` in Naive Boston if and only if
`r ≤ nbExitRound n π a`. -/
theorem mem_nbUnmatched_iff_le_nbExitRound (n : ℕ) (π : Profile n) (a : Fin n) {r : ℕ}
    (hr : 1 ≤ r) :
    a ∈ nbUnmatched n π r ↔ r ≤ nbExitRound n π a := by
  have h_eq := filter_Icc_eq_Icc_card_of_downward (n := n) (fun k ↦ a ∈ nbUnmatched n π k)
    (fun k _ hk1 ↦ nbUnmatched_subset_of_le n π (Nat.le_succ k) hk1)
  by_cases hrn : r ≤ n
  · have h_iff : r ∈ (Finset.Icc 1 n).filter (fun k ↦ a ∈ nbUnmatched n π k) ↔
        r ∈ Finset.Icc 1 (nbExitRound n π a) := by rw [h_eq, nbExitRound]
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, and_iff_right ⟨hr, hrn⟩,
      and_iff_right hr] at h_iff
    exact h_iff
  · have h_gt : n + 1 ≤ r := by omega
    have h_not_mem : a ∉ nbUnmatched n π r := fun ha ↦ by
      have := nbUnmatched_subset_of_le n π h_gt ha
      rw [nbUnmatched_add_one_eq_empty] at this
      exact Finset.notMem_empty a this
    exact iff_of_false h_not_mem (by have := (nbExitRound_bounds n π a).2; omega)

/-- Agent `a` is matched at round `r` in Naive Boston if and only if `nbExitRound n π a = r`. -/
theorem mem_nbMatchedAt_iff_nbExitRound_eq (n : ℕ) (π : Profile n) (a : Fin n) (r : ℕ) :
    a ∈ nbMatchedAt n π r ↔ nbExitRound n π a = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h_empty : nbMatchedAt n π 0 = ∅ := by unfold nbMatchedAt; simp
    rw [h_empty]
    exact iff_of_false (Finset.notMem_empty a) (by have := (nbExitRound_bounds n π a).1; omega)
  · rw [mem_nbMatchedAt_iff, mem_nbUnmatched_iff_le_nbExitRound n π a hr,
      mem_nbUnmatched_iff_le_nbExitRound n π a (by omega : 1 ≤ r + 1)]
    omega

/-- The 1-based preference rank of the item obtained by agent `a` in Naive Boston (equal to his
exit round `nbExitRound n π a`). -/
def nbPrefRank (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  nbExitRound n π a

/-- The first agent in the tiebreak order `ρ` always obtains his first preference in Naive
Boston. -/
theorem nbPrefRank_zero (n : ℕ) (π : Profile n) (hn : 0 < n) :
    nbPrefRank n π ⟨0, hn⟩ = 1 := by
  rw [nbPrefRank, ← mem_nbMatchedAt_iff_nbExitRound_eq,
    mem_nbMatchedAt_iff_of_le n π le_rfl hn]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun b _ hb ↦ (Nat.not_lt_zero (b : ℕ) hb).elim⟩

/-- Number `N_n(r, θ)` of members of `initialAgents n θ` still present at round `r` in Naive
Boston. -/
noncomputable def nbAgentCount (n r : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((nbUnmatched n π r) ∩ initialAgents n θ).card : ℝ)

/-- Total number `N_n(r)` of agents (and items) still present at round `r` in Naive Boston. -/
def nbTotalCount (n r : ℕ) (π : Profile n) : ℝ :=
  ((nbUnmatched n π r).card : ℝ)

/-- Number `S_n(s, θ)` of members of `initialAgents n θ` matched to their `s`-th preference in
Naive Boston. -/
noncomputable def nbObtainedCount (n s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((initialAgents n θ).filter (fun a ↦ nbPrefRank n π a = s)).card : ℝ)

/-- Exit round `R_n(θ)` (and preference rank obtained) of the individual agent `lastAgent n θ` in
Naive Boston. -/
noncomputable def nbIndivExitRound (n : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) : ℕ :=
  nbExitRound n π (lastAgent n θ)

/-! ### Mechanism 2: Adaptive Boston (`ab*`) -/

/-- Unmatched agents in `st.1` matched during an Adaptive Boston round from state `st`. -/
def abMatchedFrom (n : ℕ) (π : Profile n)
    (st : Finset (Fin n) × Finset (Fin n)) (hA : st.2.Nonempty) : Finset (Fin n) :=
  st.1.filter (fun a ↦ ∀ b ∈ st.1, b < a → bestItem (π b) st.2 hA ≠ bestItem (π a) st.2 hA)

/-- One round step of Adaptive Boston from state `(U, A)` at round `r`. -/
def abStep (n : ℕ) (π : Profile n) (r : ℕ)
    (st : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if h : 1 ≤ r ∧ st.2.Nonempty then
    let matched := abMatchedFrom n π st h.2
    (st.1 \ matched, st.2 \ matched.image (fun a ↦ bestItem (π a) st.2 h.2))
  else
    st

/-- State `(unmatched agents, available items)` of Adaptive Boston at the start of round `r`. -/
def abState (n : ℕ) (π : Profile n) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (Finset.univ, Finset.univ)
  | r + 1 => abStep n π r (abState n π r)

/-- Equation lemma for `abState` at `r + 1`. -/
theorem abState_succ (n : ℕ) (π : Profile n) (r : ℕ) :
    abState n π (r + 1) = abStep n π r (abState n π r) := rfl

/-- Unmatched agents remaining at the start of round `r` in Adaptive Boston. -/
def abUnmatched (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  (abState n π r).1

/-- Available items remaining at the start of round `r` in Adaptive Boston. -/
def abAvail (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  (abState n π r).2

/-- Set of agents permanently matched during round `r` in Adaptive Boston. -/
def abMatchedAt (n : ℕ) (π : Profile n) (r : ℕ) : Finset (Fin n) :=
  if h : 1 ≤ r ∧ (abState n π r).2.Nonempty then abMatchedFrom n π (abState n π r) h.2 else ∅

@[simp]
theorem abUnmatched_zero (n : ℕ) (π : Profile n) : abUnmatched n π 0 = Finset.univ := rfl

@[simp]
theorem abAvail_zero (n : ℕ) (π : Profile n) : abAvail n π 0 = Finset.univ := rfl

@[simp]
theorem abUnmatched_one (n : ℕ) (π : Profile n) : abUnmatched n π 1 = Finset.univ := rfl

@[simp]
theorem abAvail_one (n : ℕ) (π : Profile n) : abAvail n π 1 = Finset.univ := rfl

/-- Characterization of agents matched at round `r` (`1 ≤ r`) when `abAvail n π r` is nonempty. -/
theorem mem_abMatchedAt_iff_of_nonempty (n : ℕ) (π : Profile n) {r : ℕ} (hr1 : 1 ≤ r)
    (hA : (abAvail n π r).Nonempty) (a : Fin n) :
    a ∈ abMatchedAt n π r ↔
      a ∈ abUnmatched n π r ∧
        ∀ b ∈ abUnmatched n π r, b < a →
          bestItem (π b) (abAvail n π r) hA ≠ bestItem (π a) (abAvail n π r) hA := by
  have h : 1 ≤ r ∧ (abState n π r).2.Nonempty := ⟨hr1, hA⟩
  unfold abMatchedAt
  rw [dite_eq_left h]
  exact Finset.mem_filter

/-- Every agent matched at round `r` in Adaptive Boston was unmatched at the start of round `r`. -/
theorem abMatchedAt_subset_abUnmatched (n : ℕ) (π : Profile n) (r : ℕ) :
    abMatchedAt n π r ⊆ abUnmatched n π r := by
  unfold abMatchedAt; split_ifs with h
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- At round `r + 1`, the unmatched agents in Adaptive Boston are those from round `r` minus
`abMatchedAt n π r`. -/
theorem abUnmatched_succ (n : ℕ) (π : Profile n) (r : ℕ) :
    abUnmatched n π (r + 1) = abUnmatched n π r \ abMatchedAt n π r := by
  dsimp only [abUnmatched, abMatchedAt]
  rw [abState_succ, abStep]
  split_ifs with h <;> simp

/-- Available items at round `r + 1` in Adaptive Boston when `abAvail n π r` is nonempty. -/
theorem abAvail_succ_of_nonempty (n : ℕ) (π : Profile n) {r : ℕ} (hr1 : 1 ≤ r)
    (hA : (abAvail n π r).Nonempty) :
    abAvail n π (r + 1) =
      abAvail n π r \ (abMatchedAt n π r).image (fun a ↦ bestItem (π a) (abAvail n π r) hA) := by
  have h : 1 ≤ r ∧ (abState n π r).2.Nonempty := ⟨hr1, hA⟩
  dsimp only [abAvail, abMatchedAt]
  rw [abState_succ, abStep, dite_eq_left h, dite_eq_left h]

/-- Membership in `abMatchedAt n π r` is equivalent to being present at round `r` and not present
at round `r + 1`. -/
theorem mem_abMatchedAt_iff (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) :
    a ∈ abMatchedAt n π r ↔ a ∈ abUnmatched n π r ∧ a ∉ abUnmatched n π (r + 1) := by
  have h_sub := abMatchedAt_subset_abUnmatched n π r
  rw [abUnmatched_succ, Finset.mem_sdiff]
  exact ⟨fun ha ↦ ⟨h_sub ha, fun h ↦ h.2 ha⟩, fun ⟨ha, hnot⟩ ↦ by_contra fun h ↦ hnot ⟨ha, h⟩⟩

/-- The set of unmatched agents in Adaptive Boston decreases monotonically with the round number. -/
theorem abUnmatched_subset_of_le (n : ℕ) (π : Profile n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    abUnmatched n π r₂ ⊆ abUnmatched n π r₁ := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => rw [abUnmatched_succ]; exact Finset.sdiff_subset.trans ih

/-- The set of available items in Adaptive Boston decreases monotonically with the round number. -/
theorem abAvail_subset_of_le (n : ℕ) (π : Profile n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    abAvail n π r₂ ⊆ abAvail n π r₁ := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    have h_step : abAvail n π (k + 1) ⊆ abAvail n π k := by
      dsimp only [abAvail]
      rw [abState_succ, abStep]
      split_ifs
      · exact Finset.sdiff_subset
      · exact Finset.Subset.rfl
    exact h_step.trans ih

/-- At every round `r`, the number of unmatched agents in Adaptive Boston equals the number of
available items. -/
theorem card_abUnmatched_eq_card_abAvail (n : ℕ) (π : Profile n) (r : ℕ) :
    (abUnmatched n π r).card = (abAvail n π r).card := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : 1 ≤ r ∧ (abState n π r).2.Nonempty
    · rw [abUnmatched_succ n π r, abAvail_succ_of_nonempty n π h.1 h.2]
      have h_sub_U := abMatchedAt_subset_abUnmatched n π r
      have h_sub_A : (abMatchedAt n π r).image (fun a ↦ bestItem (π a) (abAvail n π r) h.2) ⊆
          abAvail n π r := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
        exact bestItem_mem (π a) (abAvail n π r) h.2
      have h_inj : Set.InjOn (fun a ↦ bestItem (π a) (abAvail n π r) h.2)
          (abMatchedAt n π r) := by
        intro a₁ ha₁ a₂ ha₂ h_eq
        have h₁ := (mem_abMatchedAt_iff_of_nonempty n π h.1 h.2 a₁).mp ha₁
        have h₂ := (mem_abMatchedAt_iff_of_nonempty n π h.1 h.2 a₂).mp ha₂
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact absurd h_eq (h₂.2 a₁ h₁.1 hlt)
        · rfl
        · exact absurd h_eq.symm (h₁.2 a₂ h₂.1 hgt)
      rw [Finset.card_sdiff_of_subset h_sub_U, Finset.card_sdiff_of_subset h_sub_A,
        Finset.card_image_of_injOn h_inj, ih]
    · have hU : abUnmatched n π (r + 1) = abUnmatched n π r := by
        dsimp only [abUnmatched]; rw [abState_succ, abStep, dite_eq_right h]
      have hA : abAvail n π (r + 1) = abAvail n π r := by
        dsimp only [abAvail]; rw [abState_succ, abStep, dite_eq_right h]
      rw [hU, hA, ih]

/-- By round `n + 1`, Adaptive Boston has matched all agents (`abUnmatched n π (n + 1) = ∅`). -/
theorem abUnmatched_add_one_eq_empty (n : ℕ) (π : Profile n) :
    abUnmatched n π (n + 1) = ∅ := by
  suffices h_bound : ∀ r : ℕ, (abUnmatched n π (r + 1)).card ≤ n - r by
    have h_n := h_bound n
    rw [Nat.sub_self, Nat.le_zero] at h_n
    exact Finset.card_eq_zero.mp h_n
  intro r
  induction r with
  | zero => rw [abUnmatched_one, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
  | succ r _ =>
    rcases (abUnmatched n π (r + 1)).eq_empty_or_nonempty with h_emp | hU_ne
    · rw [abUnmatched_succ, h_emp]; simp
    · have hA_ne : (abAvail n π (r + 1)).Nonempty := by
        rw [← Finset.card_pos, ← card_abUnmatched_eq_card_abAvail]
        exact Finset.card_pos.mpr hU_ne
      let a₀ := (abUnmatched n π (r + 1)).min' hU_ne
      have ha₀_U : a₀ ∈ abUnmatched n π (r + 1) := Finset.min'_mem _ hU_ne
      have ha₀_M : a₀ ∈ abMatchedAt n π (r + 1) := by
        rw [mem_abMatchedAt_iff_of_nonempty n π (by omega) hA_ne]
        exact ⟨ha₀_U, fun b hb hba₀ ↦ absurd (Finset.min'_le _ b hb) (not_le_of_gt hba₀)⟩
      have h_sub := abMatchedAt_subset_abUnmatched n π (r + 1)
      have h_pos_M : 1 ≤ (abMatchedAt n π (r + 1)).card := Finset.card_pos.mpr ⟨a₀, ha₀_M⟩
      have h_pos_U : 1 ≤ (abUnmatched n π (r + 1)).card := Finset.card_pos.mpr hU_ne
      rw [abUnmatched_succ, Finset.card_sdiff_of_subset h_sub]
      omega

/-- The round number `1 ≤ r ≤ n` at which agent `a` is matched in Adaptive Boston. -/
def abExitRound (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r ↦ a ∈ abUnmatched n π r)).card

/-- For every agent `a : Fin n`, `1 ≤ abExitRound n π a ≤ n`. -/
theorem abExitRound_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ abExitRound n π a ∧ abExitRound n π a ≤ n := by
  have hn : 1 ≤ n := by have := a.isLt; omega
  have h_eq := filter_Icc_eq_Icc_card_of_downward (n := n) (fun r ↦ a ∈ abUnmatched n π r)
    (fun r _ hr1 ↦ abUnmatched_subset_of_le n π (Nat.le_succ r) hr1)
  have h1 : 1 ∈ (Finset.Icc 1 n).filter (fun r ↦ a ∈ abUnmatched n π r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, Finset.mem_univ a⟩
  rw [h_eq, Finset.mem_Icc] at h1
  have h_le : abExitRound n π a ≤ n := by
    have := Finset.card_filter_le (Finset.Icc 1 n) (fun r ↦ a ∈ abUnmatched n π r)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact ⟨h1.2, h_le⟩

/-- For `1 ≤ r`, agent `a` is present at round `r` in Adaptive Boston if and only if
`r ≤ abExitRound n π a`. -/
theorem mem_abUnmatched_iff_le_abExitRound (n : ℕ) (π : Profile n) (a : Fin n) {r : ℕ}
    (hr : 1 ≤ r) :
    a ∈ abUnmatched n π r ↔ r ≤ abExitRound n π a := by
  have h_eq := filter_Icc_eq_Icc_card_of_downward (n := n) (fun k ↦ a ∈ abUnmatched n π k)
    (fun k _ hk1 ↦ abUnmatched_subset_of_le n π (Nat.le_succ k) hk1)
  by_cases hrn : r ≤ n
  · have h_iff : r ∈ (Finset.Icc 1 n).filter (fun k ↦ a ∈ abUnmatched n π k) ↔
        r ∈ Finset.Icc 1 (abExitRound n π a) := by rw [h_eq, abExitRound]
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, and_iff_right ⟨hr, hrn⟩,
      and_iff_right hr] at h_iff
    exact h_iff
  · have h_gt : n + 1 ≤ r := by omega
    have h_not_mem : a ∉ abUnmatched n π r := fun ha ↦ by
      have := abUnmatched_subset_of_le n π h_gt ha
      rw [abUnmatched_add_one_eq_empty] at this
      exact Finset.notMem_empty a this
    exact iff_of_false h_not_mem (by have := (abExitRound_bounds n π a).2; omega)

/-- Agent `a` is matched at round `r` in Adaptive Boston if and only if
`abExitRound n π a = r`. -/
theorem mem_abMatchedAt_iff_abExitRound_eq (n : ℕ) (π : Profile n) (a : Fin n) (r : ℕ) :
    a ∈ abMatchedAt n π r ↔ abExitRound n π a = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h_empty : abMatchedAt n π 0 = ∅ := by unfold abMatchedAt; simp
    rw [h_empty]
    exact iff_of_false (Finset.notMem_empty a) (by have := (abExitRound_bounds n π a).1; omega)
  · rw [mem_abMatchedAt_iff, mem_abUnmatched_iff_le_abExitRound n π a hr,
      mem_abUnmatched_iff_le_abExitRound n π a (by omega : 1 ≤ r + 1)]
    omega

/-- The 1-based preference rank of the item for which agent `a` bids at round `r` in Adaptive
Boston (and `0` if agent `a` is not present at round `r`). -/
def abAgentBidRank (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) : ℕ :=
  if h : a ∈ abUnmatched n π r ∧ (abAvail n π r).Nonempty then
    (bestRankIdx (π a) (abAvail n π r) h.2 : ℕ) + 1
  else
    0

/-- The 1-based preference rank of the item obtained by agent `a` in Adaptive Boston. -/
def abPrefRank (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  abAgentBidRank n π (abExitRound n π a) a

/-- At round `1`, every agent in Adaptive Boston bids for his first preference. -/
theorem abAgentBidRank_one (n : ℕ) (π : Profile n) (a : Fin n) :
    abAgentBidRank n π 1 a = 1 := by
  have : NeZero n := ⟨by have := a.isLt; omega⟩
  have hA : (abAvail n π 1).Nonempty := ⟨a, Finset.mem_univ a⟩
  have h : a ∈ abUnmatched n π 1 ∧ (abAvail n π 1).Nonempty := ⟨Finset.mem_univ a, hA⟩
  unfold abAgentBidRank
  rw [dite_eq_left h]
  have h_min : bestRankIdx (π a) (abAvail n π 1) hA = ⟨0, NeZero.pos n⟩ := by
    have h_le := bestRankIdx_le_symm_of_mem (π a) (abAvail n π 1) hA
      (Finset.mem_univ (π a ⟨0, NeZero.pos n⟩))
    rw [Equiv.symm_apply_apply] at h_le
    exact le_antisymm h_le (Fin.zero_le _)
  rw [h_min]

/-- The first agent in the tiebreak order `ρ` always obtains his first preference in Adaptive
Boston. -/
theorem abPrefRank_zero (n : ℕ) (π : Profile n) (hn : 0 < n) :
    abPrefRank n π ⟨0, hn⟩ = 1 := by
  have hA : (abAvail n π 1).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h_exit : abExitRound n π ⟨0, hn⟩ = 1 := by
    rw [← mem_abMatchedAt_iff_abExitRound_eq,
      mem_abMatchedAt_iff_of_nonempty n π le_rfl hA]
    exact ⟨Finset.mem_univ _, fun b _ hb ↦ (Nat.not_lt_zero (b : ℕ) hb).elim⟩
  rw [abPrefRank, h_exit, abAgentBidRank_one]

/-- If agent `a` is present at round `r` (`1 ≤ r`) in Adaptive Boston, then his round-`r` bid item
is not available at round `r + 1`. -/
theorem not_mem_abAvail_succ_of_mem_abUnmatched (n : ℕ) (π : Profile n) {r : ℕ}
    (hr : 1 ≤ r) {a : Fin n} (ha : a ∈ abUnmatched n π r)
    (hA : (abAvail n π r).Nonempty) :
    bestItem (π a) (abAvail n π r) hA ∉ abAvail n π (r + 1) := by
  rw [abAvail_succ_of_nonempty n π hr hA, Finset.mem_sdiff, not_and]
  intro h_in_avail
  rw [not_not, Finset.mem_image]
  let S := (abUnmatched n π r).filter
    (fun b ↦ bestItem (π b) (abAvail n π r) hA = bestItem (π a) (abAvail n π r) hA)
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let b₀ := S.min' hS
  rcases Finset.mem_filter.mp (Finset.min'_mem S hS) with ⟨hb₀_U, hb₀_bid⟩
  refine ⟨b₀, (mem_abMatchedAt_iff_of_nonempty n π hr hA b₀).mpr ⟨hb₀_U,
    fun c hc_U hcb₀ h_eq ↦ ?_⟩, hb₀_bid⟩
  exact not_le_of_gt hcb₀ (Finset.min'_le S c (Finset.mem_filter.mpr ⟨hc_U, h_eq.trans hb₀_bid⟩))

/-- If agent `a` is present at round `r`, then `(abAvail n π r).Nonempty`. -/
theorem abAvail_nonempty_of_mem_abUnmatched (n : ℕ) (π : Profile n) {r : ℕ} {a : Fin n}
    (ha : a ∈ abUnmatched n π r) : (abAvail n π r).Nonempty := by
  rw [← Finset.card_pos, ← card_abUnmatched_eq_card_abAvail]
  exact Finset.card_pos.mpr ⟨a, ha⟩

/-- When agent `a` is present at round `r` (`1 ≤ r`), `abAgentBidRank n π r a` is at least `r`. -/
theorem le_abAgentBidRank_of_mem (n : ℕ) (π : Profile n) {r : ℕ} (hr : 1 ≤ r) {a : Fin n}
    (ha : a ∈ abUnmatched n π r) :
    r ≤ abAgentBidRank n π r a := by
  induction r, hr using Nat.le_induction with
  | base =>
    have hA := abAvail_nonempty_of_mem_abUnmatched n π ha
    unfold abAgentBidRank; rw [dite_eq_left ⟨ha, hA⟩]; omega
  | succ k hk ih =>
    have hak : a ∈ abUnmatched n π k := abUnmatched_subset_of_le n π (Nat.le_succ k) ha
    have hAk := abAvail_nonempty_of_mem_abUnmatched n π hak
    have hAk1 := abAvail_nonempty_of_mem_abUnmatched n π ha
    have ihk := ih hak
    unfold abAgentBidRank at ihk ⊢
    rw [dite_eq_left ⟨hak, hAk⟩] at ihk
    rw [dite_eq_left ⟨ha, hAk1⟩]
    have h_mem_k : bestItem (π a) (abAvail n π (k + 1)) hAk1 ∈ abAvail n π k :=
      abAvail_subset_of_le n π (Nat.le_succ k) (bestItem_mem _ _ hAk1)
    have h_le : bestRankIdx (π a) (abAvail n π k) hAk ≤
        bestRankIdx (π a) (abAvail n π (k + 1)) hAk1 := by
      simpa using bestRankIdx_le_symm_of_mem (π a) (abAvail n π k) hAk h_mem_k
    have h_ne : bestRankIdx (π a) (abAvail n π k) hAk ≠
        bestRankIdx (π a) (abAvail n π (k + 1)) hAk1 := by
      intro h_eq
      have h_item : bestItem (π a) (abAvail n π k) hAk =
          bestItem (π a) (abAvail n π (k + 1)) hAk1 := by
        rw [bestItem_def, bestItem_def, h_eq]
      exact not_mem_abAvail_succ_of_mem_abUnmatched n π hk hak hAk
        (h_item ▸ bestItem_mem _ _ hAk1)
    have h_lt : (bestRankIdx (π a) (abAvail n π k) hAk : ℕ) <
        (bestRankIdx (π a) (abAvail n π (k + 1)) hAk1 : ℕ) :=
      lt_of_le_of_ne h_le (Fin.val_ne_of_ne h_ne)
    omega

/-- Unfolding lemma for `nbBid`. -/
theorem nbBid_def (n : ℕ) (π : Profile n) (r : ℕ) (hr : r ≤ n) (a : Fin n) :
    nbBid n π r hr a = π a ⟨r - 1, by have := a.isLt; omega⟩ := rfl

/-- Unfolding lemma for `nbPrefRank`. -/
theorem nbPrefRank_def (n : ℕ) (π : Profile n) (a : Fin n) :
    nbPrefRank n π a = nbExitRound n π a := rfl

/-- Unfolding lemma for `abAgentBidRank`. -/
theorem abAgentBidRank_def (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) :
    abAgentBidRank n π r a =
      if h : a ∈ abUnmatched n π r ∧ (abAvail n π r).Nonempty then
        (bestRankIdx (π a) (abAvail n π r) h.2 : ℕ) + 1
      else 0 := rfl

/-- Unfolding lemma for `abPrefRank`. -/
theorem abPrefRank_def (n : ℕ) (π : Profile n) (a : Fin n) :
    abPrefRank n π a = abAgentBidRank n π (abExitRound n π a) a := rfl

/-- Number `N_n(r, θ)` of members of `initialAgents n θ` still present at round `r` in Adaptive
Boston. -/
noncomputable def abAgentCount (n r : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((abUnmatched n π r) ∩ initialAgents n θ).card : ℝ)

/-- Total number `N_n(r)` of agents (and items) still present at round `r` in Adaptive Boston. -/
def abTotalCount (n r : ℕ) (π : Profile n) : ℝ :=
  ((abUnmatched n π r).card : ℝ)

/-- Number `N_n(r, s, θ)` of members of `initialAgents n θ` bidding for their `s`-th preference at
round `r` in Adaptive Boston. -/
noncomputable def abBiddingCount (n r s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  ((((abUnmatched n π r) ∩ initialAgents n θ).filter
    (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)

/-- Number `U_n(r, s, θ)` of members of `initialAgents n θ` making an unsuccessful bid for their
`s`-th preference at round `r` in Adaptive Boston. -/
noncomputable def abUnmatchedBiddingCount (n r s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  ((((abUnmatched n π (r + 1)) ∩ initialAgents n θ).filter
    (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)

/-- Number `S_n(r, s, θ)` of members of `initialAgents n θ` making a successful bid for their
`s`-th preference at round `r` in Adaptive Boston. -/
noncomputable def abMatchedBiddingCount (n r s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  ((((abMatchedAt n π r) ∩ initialAgents n θ).filter
    (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)

/-- Number `S_n(s, θ)` of members of `initialAgents n θ` matched to their `s`-th preference in
Adaptive Boston. -/
noncomputable def abObtainedCount (n s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((initialAgents n θ).filter (fun a ↦ abPrefRank n π a = s)).card : ℝ)

/-- Exit round `R_n(θ)` of the individual agent `lastAgent n θ` in Adaptive Boston. -/
noncomputable def abIndivExitRound (n : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) : ℕ :=
  abExitRound n π (lastAgent n θ)

/-- Preference rank `V_n(r, θ)` of the item for which `lastAgent n θ` bids at round `r` in Adaptive
Boston (`0` if not present at round `r`). -/
noncomputable def abIndivBidRank (n r : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) : ℕ :=
  abAgentBidRank n π r (lastAgent n θ)

/-- Unfolding lemma for `nbAgentCount`. -/
theorem nbAgentCount_def (n r : ℕ) (θ : ℝ) (π : Profile n) :
    nbAgentCount n r θ π = (((nbUnmatched n π r) ∩ initialAgents n θ).card : ℝ) := rfl

/-- Unfolding lemma for `nbTotalCount`. -/
theorem nbTotalCount_def (n r : ℕ) (π : Profile n) :
    nbTotalCount n r π = ((nbUnmatched n π r).card : ℝ) := rfl

/-- Unfolding lemma for `nbObtainedCount`. -/
theorem nbObtainedCount_def (n s : ℕ) (θ : ℝ) (π : Profile n) :
    nbObtainedCount n s θ π =
      (((initialAgents n θ).filter (fun a ↦ nbPrefRank n π a = s)).card : ℝ) := rfl

/-- Unfolding lemma for `nbIndivExitRound`. -/
theorem nbIndivExitRound_def (n : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) :
    nbIndivExitRound n θ π = nbExitRound n π (lastAgent n θ) := rfl

/-- Unfolding lemma for `abAgentCount`. -/
theorem abAgentCount_def (n r : ℕ) (θ : ℝ) (π : Profile n) :
    abAgentCount n r θ π = (((abUnmatched n π r) ∩ initialAgents n θ).card : ℝ) := rfl

/-- Unfolding lemma for `abTotalCount`. -/
theorem abTotalCount_def (n r : ℕ) (π : Profile n) :
    abTotalCount n r π = ((abUnmatched n π r).card : ℝ) := rfl

/-- Unfolding lemma for `abBiddingCount`. -/
theorem abBiddingCount_def (n r s : ℕ) (θ : ℝ) (π : Profile n) :
    abBiddingCount n r s θ π =
      ((((abUnmatched n π r) ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ) := rfl

/-- Unfolding lemma for `abUnmatchedBiddingCount`. -/
theorem abUnmatchedBiddingCount_def (n r s : ℕ) (θ : ℝ) (π : Profile n) :
    abUnmatchedBiddingCount n r s θ π =
      ((((abUnmatched n π (r + 1)) ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ) := rfl

/-- Unfolding lemma for `abMatchedBiddingCount`. -/
theorem abMatchedBiddingCount_def (n r s : ℕ) (θ : ℝ) (π : Profile n) :
    abMatchedBiddingCount n r s θ π =
      ((((abMatchedAt n π r) ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ) := rfl

/-- Unfolding lemma for `abObtainedCount`. -/
theorem abObtainedCount_def (n s : ℕ) (θ : ℝ) (π : Profile n) :
    abObtainedCount n s θ π =
      (((initialAgents n θ).filter (fun a ↦ abPrefRank n π a = s)).card : ℝ) := rfl

/-- Unfolding lemma for `abIndivExitRound`. -/
theorem abIndivExitRound_def (n : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) :
    abIndivExitRound n θ π = abExitRound n π (lastAgent n θ) := rfl

/-- Unfolding lemma for `abIndivBidRank`. -/
theorem abIndivBidRank_def (n r : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) :
    abIndivBidRank n r θ π = abAgentBidRank n π r (lastAgent n θ) := rfl

end Papers.arxiv_2205_15418
