module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Iterative Demand-Query Auction (Section 4.1)

Formalization of Section 4.1 of Batziou, Bichler, and Fichtl, *Assignment Markets with Budget
Constraints* (`arXiv:2205.06132`): restricted competitive equilibria, existence of market-clearing
assignments from absence of overdemanded/underdemanded sets, Algorithm 1 (Iterative Auction),
invariants, termination, and core-stability of the returned outcome.

## Main definitions

* `Papers.arxiv_2205_06132.AuctionState`: state of Algorithm 1 at iteration `t`, storing current
  and previous integer prices, bidder restriction sets `R_i^t`, and previous minimally
  overdemanded set `O^{t-1}`.
* `Papers.arxiv_2205_06132.AssignmentMarket.step3Bidders`,
  `Papers.arxiv_2205_06132.AssignmentMarket.droppedItems`: the sets `I^t` and `J_i^t` of
  Algorithm 1 (`alg:auction`).
* `Papers.arxiv_2205_06132.AssignmentMarket.AuctionTrace`,
  `Papers.arxiv_2205_06132.AssignmentMarket.Step3Policy`,
  `Papers.arxiv_2205_06132.AssignmentMarket.Step4Policy`,
  `Papers.arxiv_2205_06132.AssignmentMarket.runState`: reachable states and deterministic runs
  of Algorithm 1.

## Main results

* `Papers.arxiv_2205_06132.AssignmentMarket.isCoreOutcome_iff_exists_restricted`:
  Lemma 1 (`lem:resticted_ce`).
* `Papers.arxiv_2205_06132.AssignmentMarket.exists_assignment_of_no_over_underdemanded`:
  Proposition 2 (`prop:oudem_assignment`), proved via Hall's Marriage Theorem and
  Mendelsohn–Dulmage.
* `Papers.arxiv_2205_06132.AssignmentMarket.overdemanded_not_underdemanded`:
  Lemma 2 (`lem:overdem_not_underdem`).
* `Papers.arxiv_2205_06132.AssignmentMarket.AuctionTrace.strictBudgetSet_subset_restr`,
  `Papers.arxiv_2205_06132.AssignmentMarket.AuctionTrace.restr_nonempty`:
  Lemma 3 (`lem:restr_nonempty`).
* `Papers.arxiv_2205_06132.AssignmentMarket.AuctionTrace.underdemanded_implies_step3`,
  `Papers.arxiv_2205_06132.AssignmentMarket.AuctionTrace.no_underdemanded_after_step3`:
  Proposition 3 (`prop:underdem_implies_3`).
* `Papers.arxiv_2205_06132.AssignmentMarket.auction_correctness`:
  Proposition 4 (`prop:alg_correctness`), proving finite termination, existence of the Step 5
  assignment, and core-stability of the returned outcome.
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

/-- State of Algorithm 1 (`alg:auction`, `main.tex:419-432`) at iteration `t = stepNum + 1`. -/
@[ext]
structure AuctionState (B : Type u) (S : Type v) where
  /-- Zero-based iteration counter (`t = stepNum + 1`). -/
  stepNum : ℕ
  /-- Current integer price vector `p^t`. -/
  price : Option S → ℕ
  /-- Previous integer price vector `p^{t-1}`. -/
  prevPrice : Option S → ℕ
  /-- Current restriction sets `R_i^t`. -/
  restr : B → Finset (Option S)
  /-- Previous restriction sets `R_i^{t-1}`. -/
  prevRestr : B → Finset (Option S)
  /-- Previous minimally overdemanded set `O^{t-1}` (`∅` initially and right after Step 3). -/
  prevOver : Finset (Option S)

/-- Cast an integer price vector `Option S → ℕ` to a real price vector `Option S → ℝ`. -/
@[expose] def priceReal {S : Type v} (p : Option S → ℕ) : Option S → ℝ :=
  fun j => (p j : ℝ)

@[simp] theorem priceReal_apply {S : Type v} (p : Option S → ℕ) (j : Option S) :
    priceReal p j = (p j : ℝ) := rfl

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-! ### Lemma 1 (`lem:resticted_ce`) -/

/-- **Lemma 1 (`lem:resticted_ce`, `main.tex:401-408`)**: an outcome `(μ, p)` is in the core if
and only if there exist restriction sets `R_i ⊆ Option S` such that `B_i(p) ⊆ R_i` and
`μ(i) ∈ D_i(p, R_i)` for all bidders `i`. -/
theorem isCoreOutcome_iff_exists_restricted [Fintype S] (M : AssignmentMarket B S)
    {μ : B → Option S} {p : Option S → ℝ} (ho : M.IsOutcome μ p) :
    M.IsCoreOutcome μ p ↔
      ∃ R : B → Finset (Option S),
        ∀ i : B, M.strictBudgetSet i p ⊆ R i ∧ μ i ∈ M.restrictedDemandSet i p (R i) := by
  classical
  constructor
  · intro hc
    refine ⟨fun i => insert (μ i) (M.strictBudgetSet i p), fun i => ?_⟩
    refine ⟨Finset.subset_insert _ _, M.mem_restrictedDemandSet.mpr ?_⟩
    refine ⟨Finset.mem_insert_self _ _, ho.budget_feasible i, fun k hkR _ => ?_⟩
    rcases Finset.mem_insert.mp hkR with rfl | hkb
    · exact le_rfl
    · exact hc.le_of_lt_budget (M.mem_strictBudgetSet.mp hkb)
  · rintro ⟨R, hR⟩
    refine ⟨ho, fun i j ⟨hutil, hlt⟩ => ?_⟩
    have hjR : j ∈ R i := (hR i).1 (M.mem_strictBudgetSet.mpr hlt)
    have hle := (M.mem_restrictedDemandSet.mp (hR i).2).2.2 j hjR (le_of_lt hlt)
    exact not_lt_of_ge hle hutil

/-! ### Proposition 2 (`prop:oudem_assignment`) via Hall's Marriage Theorem -/

/-- Mendelsohn–Dulmage reachability predicate on `B` for partial matchings `M₁ : B → Option S`
and `M₂ : S → Option B`. -/
private inductive MDReach {B : Type u} {S : Type v} (A : Finset B)
    (M₁ : B → Option S) (M₂ : S → Option B) : B → Prop
  | base {i : B} (hi : i ∈ A) (hunm : ∀ j : S, M₂ j ≠ some i) : MDReach A M₁ M₂ i
  | step {i i' : B} {j : S} (hr : MDReach A M₁ M₂ i) (h1 : M₁ i = some j)
      (h2 : M₂ j = some i') : MDReach A M₁ M₂ i'

/-- **Proposition 2 (`prop:oudem_assignment`, `main.tex:414-417`, Mishra & Talman 2006)**:
if there is neither an overdemanded nor an underdemanded set with respect to `D_i(p, R_i)`,
then there exists an assignment `μ : B → Option S` such that `μ(i) ∈ D_i(p, R_i)` for all `i`,
and every item `j` with `p(j) > 0` is assigned to some bidder. -/
theorem exists_assignment_of_no_over_underdemanded [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) {p : Option S → ℝ} {R : B → Finset (Option S)}
    (hnoOver : ∀ T : Finset (Option S), ¬ M.IsOverdemanded p R T)
    (hnoUnder : ∀ T : Finset (Option S), ¬ M.IsUnderdemanded p R T) :
    ∃ μ : B → Option S,
      IsAssignment μ ∧
      (∀ i : B, μ i ∈ M.restrictedDemandSet i p (R i)) ∧
      (∀ j : S, 0 < p (some j) → ∃ i : B, μ i = some j) := by
  classical
  -- Step 1: Every bidder demanding only real items (`A`) has a matching `M₁` via Hall's theorem.
  let A : Finset B := Finset.univ.filter fun i => none ∉ M.restrictedDemandSet i p (R i)
  let realDem : B → Finset S := fun i =>
    Finset.univ.filter fun s => some s ∈ M.restrictedDemandSet i p (R i)
  have hHallA : ∀ s : Finset {i : B // i ∈ A},
      s.card ≤ (s.biUnion fun x => realDem x.1).card := by
    intro s
    let U : Finset S := s.biUnion fun x => realDem x.1
    let T : Finset (Option S) := U.image some
    have hnoneT : none ∉ T := by
      simp only [T, Finset.mem_image, not_exists, not_and]
      intro _ _ h
      cases h
    have hcardT : T.card = U.card :=
      Finset.card_image_of_injective U (Option.some_injective S)
    have hnotOver := M.card_exclusiveDemanders_le_of_not_isOverdemanded hnoneT (hnoOver T)
    have hsub : s.image Subtype.val ⊆ M.exclusiveDemanders p R T := by
      intro i hi
      obtain ⟨⟨i', hi'A⟩, hx, rfl⟩ := Finset.mem_image.mp hi
      rw [M.mem_exclusiveDemanders]
      intro j hj
      cases j with
      | none =>
        have hnot := (Finset.mem_filter.mp hi'A).2
        exact False.elim (hnot hj)
      | some a =>
        exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr
          ⟨⟨i', hi'A⟩, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩
    have hcard_s : s.card = (s.image Subtype.val).card :=
      (Finset.card_image_of_injective s Subtype.val_injective).symm
    calc s.card = (s.image Subtype.val).card := hcard_s
      _ ≤ (M.exclusiveDemanders p R T).card := Finset.card_le_card hsub
      _ ≤ T.card := hnotOver
      _ = U.card := hcardT
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ := HallMarriageTheorem.hall_hard_inductive hHallA
  -- Step 2: Every positive-price item (`C`) has a matching `M₂` via Hall's theorem.
  let C : Finset S := Finset.univ.filter fun s => 0 < p (some s)
  let demBy : S → Finset B := fun s =>
    Finset.univ.filter fun i => some s ∈ M.restrictedDemandSet i p (R i)
  have hHallC : ∀ s : Finset {j : S // j ∈ C},
      s.card ≤ (s.biUnion fun x => demBy x.1).card := by
    intro s
    let T : Finset (Option S) := s.image (fun x => some x.1)
    have hposT : ∀ j ∈ T, 0 < p j := by
      intro j hj
      obtain ⟨⟨a, haC⟩, _, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp haC).2
    have hcardT : T.card = s.card := by
      refine Finset.card_image_of_injective s ?_
      intro x y h
      exact Subtype.ext (Option.some.inj h)
    have hnotUnder : T.card ≤ (M.touchingDemanders p R T).card :=
      not_lt.mp fun hlt => hnoUnder T ⟨hposT, hlt⟩
    have hsub : M.touchingDemanders p R T ⊆ s.biUnion fun x => demBy x.1 := by
      intro i hi
      obtain ⟨j, hjD, hjT⟩ := M.mem_touchingDemanders.mp hi
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hjT
      exact Finset.mem_biUnion.mpr ⟨x, hxs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩⟩
    calc s.card = T.card := hcardT.symm
      _ ≤ (M.touchingDemanders p R T).card := hnotUnder
      _ ≤ (s.biUnion fun x => demBy x.1).card := Finset.card_le_card hsub
  obtain ⟨g₁, hg₁_inj, hg₁_mem⟩ := HallMarriageTheorem.hall_hard_inductive hHallC
  -- Step 3: Build partial matchings `M₁ : B → Option S` and `M₂ : S → Option B`.
  let M₁ : B → Option S := fun i => if hi : i ∈ A then some (f₁ ⟨i, hi⟩) else none
  let M₂ : S → Option B := fun j => if hj : j ∈ C then some (g₁ ⟨j, hj⟩) else none
  have hM₁_inj : ∀ i₁ i₂ j, M₁ i₁ = some j → M₁ i₂ = some j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    simp only [M₁] at h1 h2
    split_ifs at h1 h2 with hi₁ hi₂
    have heq : f₁ ⟨i₁, hi₁⟩ = f₁ ⟨i₂, hi₂⟩ := Option.some.inj (h1.trans h2.symm)
    exact congrArg Subtype.val (hf₁_inj heq)
  have hM₂_inj : ∀ j₁ j₂ i, M₂ j₁ = some i → M₂ j₂ = some i → j₁ = j₂ := by
    intro j₁ j₂ i h1 h2
    simp only [M₂] at h1 h2
    split_ifs at h1 h2 with hj₁ hj₂
    have heq : g₁ ⟨j₁, hj₁⟩ = g₁ ⟨j₂, hj₂⟩ := Option.some.inj (h1.trans h2.symm)
    exact congrArg Subtype.val (hg₁_inj heq)
  have hM₁_mem : ∀ i j, M₁ i = some j → some j ∈ M.restrictedDemandSet i p (R i) := by
    intro i j h1
    simp only [M₁] at h1
    split_ifs at h1 with hi
    have hj := Option.some.inj h1
    rw [← hj]
    exact (Finset.mem_filter.mp (hf₁_mem ⟨i, hi⟩)).2
  have hM₂_mem : ∀ j i, M₂ j = some i → some j ∈ M.restrictedDemandSet i p (R i) := by
    intro j i h2
    simp only [M₂] at h2
    split_ifs at h2 with hj
    have hi := Option.some.inj h2
    rw [← hi]
    exact (Finset.mem_filter.mp (hg₁_mem ⟨j, hj⟩)).2
  -- Partial inverse `invM₂ : B → Option S` of `M₂`.
  let invM₂ : B → Option S := fun i =>
    if h : ∃ j : S, M₂ j = some i then some (Classical.choose h) else none
  have hinvM₂_some : ∀ i j, invM₂ i = some j ↔ M₂ j = some i := by
    intro i j
    simp only [invM₂]
    constructor
    · intro h
      split_ifs at h with hex
      · rw [← Option.some.inj h]
        exact Classical.choose_spec hex
    · intro h
      have hex : ∃ j' : S, M₂ j' = some i := ⟨j, h⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg some (hM₂_inj _ j i (Classical.choose_spec hex) h)
  have hinvM₂_none : ∀ i, invM₂ i = none ↔ ∀ j : S, M₂ j ≠ some i := by
    intro i
    simp only [invM₂]
    constructor
    · intro h j hj
      have hex : ∃ j' : S, M₂ j' = some i := ⟨j, hj⟩
      simp only [hex, ↓reduceDIte] at h
      cases h
    · intro h
      have hnot : ¬ ∃ j : S, M₂ j = some i := by push Not; exact h
      simp only [hnot, ↓reduceDIte]
  -- Step 4: Combine via Mendelsohn–Dulmage reachability `MDReach A M₁ M₂`.
  let μ : B → Option S := fun i => if MDReach A M₁ M₂ i then M₁ i else invM₂ i
  refine ⟨μ, ?_, ?_, ?_⟩
  · -- `IsAssignment μ`
    intro i₁ i₂ j h1 h2
    by_cases hr1 : MDReach A M₁ M₂ i₁ <;> by_cases hr2 : MDReach A M₁ M₂ i₂
    · simp only [μ, hr1, hr2, ↓reduceIte] at h1 h2
      exact hM₁_inj i₁ i₂ j h1 h2
    · simp only [μ, hr1, hr2, ↓reduceIte] at h1 h2
      have hM2 : M₂ j = some i₂ := (hinvM₂_some i₂ j).mp h2
      exact False.elim (hr2 (MDReach.step hr1 h1 hM2))
    · simp only [μ, hr1, hr2, ↓reduceIte] at h1 h2
      have hM2 : M₂ j = some i₁ := (hinvM₂_some i₁ j).mp h1
      exact False.elim (hr1 (MDReach.step hr2 h2 hM2))
    · simp only [μ, hr1, hr2, ↓reduceIte] at h1 h2
      have h1' := (hinvM₂_some i₁ j).mp h1
      have h2' := (hinvM₂_some i₂ j).mp h2
      exact Option.some.inj (h1'.symm.trans h2')
  · -- `∀ i, μ i ∈ D_i(p, R_i)`
    intro i
    cases hμ : μ i with
    | some j =>
      simp only [μ] at hμ
      split_ifs at hμ with hr
      · exact hM₁_mem i j hμ
      · exact hM₂_mem j i ((hinvM₂_some i j).mp hμ)
    | none =>
      have hiA : i ∉ A := by
        intro hiA
        simp only [μ] at hμ
        split_ifs at hμ with hr
        · simp only [M₁, hiA, ↓reduceDIte] at hμ
          cases hμ
        · exact hr (MDReach.base hiA ((hinvM₂_none i).mp hμ))
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hiA
  · -- `∀ j, 0 < p (some j) → ∃ i, μ i = some j`
    intro j hjpos
    have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjpos⟩
    let i' := g₁ ⟨j, hjC⟩
    have hM2j : M₂ j = some i' := by simp only [M₂, hjC, ↓reduceDIte, i']
    by_cases hr : MDReach A M₁ M₂ i'
    · cases hr with
      | base _ hunm => exact False.elim (hunm j hM2j)
      | step hr0 h1 h2 =>
        rename_i i₀ j₀
        have hj0 : j₀ = j := hM₂_inj j₀ j i' h2 hM2j
        subst hj0
        exact ⟨i₀, by simp only [μ, hr0, ↓reduceIte, h1]⟩
    · exact ⟨i', by simp only [μ, hr, ↓reduceIte]; exact (hinvM₂_some i' j).mpr hM2j⟩

/-! ### Lemma 2 (`lem:overdem_not_underdem`) -/

/-- Bidders whose restricted demand set lies inside `O` and intersects `T`. -/
noncomputable def exclusiveTouchingDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (p : Option S → ℝ) (R : B → Finset (Option S)) (O T : Finset (Option S)) : Finset B := by
  classical
  exact Finset.univ.filter fun i : B =>
    M.restrictedDemandSet i p (R i) ⊆ O ∧
      ∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ T

theorem mem_exclusiveTouchingDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {O T : Finset (Option S)} {i : B} :
    i ∈ M.exclusiveTouchingDemanders p R O T ↔
      M.restrictedDemandSet i p (R i) ⊆ O ∧
        ∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ T := by
  classical
  simp only [exclusiveTouchingDemanders, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Lemma 2 (`lem:overdem_not_underdem`, `main.tex:435-441`)**: if `O` is minimally
overdemanded and `T ⊆ O` is nonempty, then strictly more than `|T|` bidders have their
restricted demand set contained in `O` and intersecting `T`. In particular, `T` is not
underdemanded. -/
theorem overdemanded_not_underdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {O T : Finset (Option S)}
    (hO : M.IsMinimallyOverdemanded p R O) (hTO : T ⊆ O) (hTne : T.Nonempty) :
    T.card < (M.exclusiveTouchingDemanders p R O T).card := by
  classical
  have hsub : O \ T ⊂ O := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
    obtain ⟨x, hxT⟩ := hTne
    have hxO : x ∈ O := hTO hxT
    rw [← heq] at hxO
    exact (Finset.mem_sdiff.mp hxO).2 hxT
  have hnoneOT : none ∉ O \ T := fun h => hO.1.1 (Finset.mem_sdiff.mp h).1
  have hnotOver :=
    M.card_exclusiveDemanders_le_of_not_isOverdemanded hnoneOT (hO.2 (O \ T) hsub)
  let E₁ := M.exclusiveDemanders p R (O \ T)
  let E₂ := M.exclusiveTouchingDemanders p R O T
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := M.mem_exclusiveDemanders.mp hi1
    obtain ⟨_, j, hjD, hjT⟩ := M.mem_exclusiveTouchingDemanders.mp hi2
    exact (Finset.mem_sdiff.mp (h1 hjD)).2 hjT
  have hunion : M.exclusiveDemanders p R O ⊆ E₁ ∪ E₂ := by
    intro i hi
    have hiO := M.mem_exclusiveDemanders.mp hi
    by_cases hex : ∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ T
    · exact Finset.mem_union_right _ (M.mem_exclusiveTouchingDemanders.mpr ⟨hiO, hex⟩)
    · refine Finset.mem_union_left _ (M.mem_exclusiveDemanders.mpr fun j hj => ?_)
      refine Finset.mem_sdiff.mpr ⟨hiO hj, fun hjT => hex ⟨j, hj, hjT⟩⟩
  have hcardU : (M.exclusiveDemanders p R O).card ≤
      (M.exclusiveDemanders p R (O \ T)).card + (M.exclusiveTouchingDemanders p R O T).card := by
    calc (M.exclusiveDemanders p R O).card
        ≤ (E₁ ∪ E₂).card := Finset.card_le_card hunion
      _ = E₁.card + E₂.card := Finset.card_union_of_disjoint hdisj
  have hcardDiff : (O \ T).card + T.card = O.card := Finset.card_sdiff_add_card_eq_card hTO
  have hOcard : O.card < (M.exclusiveDemanders p R O).card := hO.1.2
  omega

/-- Corollary of Lemma 2: no nonempty subset `T ⊆ O` of a minimally overdemanded set `O`
is underdemanded (`main.tex:440`). -/
theorem not_isUnderdemanded_of_subset_minimallyOverdemanded [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) {p : Option S → ℝ} {R : B → Finset (Option S)}
    {O T : Finset (Option S)} (hO : M.IsMinimallyOverdemanded p R O)
    (hTO : T ⊆ O) (hTne : T.Nonempty) :
    ¬ M.IsUnderdemanded p R T := by
  classical
  intro hU
  have hgt := M.overdemanded_not_underdemanded hO hTO hTne
  have hsub : M.exclusiveTouchingDemanders p R O T ⊆ M.touchingDemanders p R T := by
    intro i hi
    exact M.mem_touchingDemanders.mpr (M.mem_exclusiveTouchingDemanders.mp hi).2
  have hle := Finset.card_le_card hsub
  have hlt := hU.2
  omega

/-! ### Algorithm 1 (`alg:auction`) and its invariants -/

/-- Initial state of Algorithm 1: `p¹ = 0`, `R_i¹ = Option S`, `O⁰ = ∅` (`main.tex:423`). -/
noncomputable def initState [Fintype S] : AuctionState B S where
  stepNum := 0
  price := fun _ => 0
  prevPrice := fun _ => 0
  restr := fun _ => Finset.univ
  prevRestr := fun _ => Finset.univ
  prevOver := ∅

@[simp] theorem initState_stepNum [Fintype S] :
    (initState (B := B) (S := S)).stepNum = 0 := by rfl
@[simp] theorem initState_price [Fintype S] (j : Option S) :
    (initState (B := B) (S := S)).price j = 0 := by rfl
@[simp] theorem mem_initState_restr [Fintype S] (i : B) (j : Option S) :
    j ∈ (initState (B := B) (S := S)).restr i := by exact Finset.mem_univ j
@[simp] theorem initState_prevOver [Fintype S] :
    (initState (B := B) (S := S)).prevOver = ∅ := by rfl

/-- The set `J_i^t = D_i(p^{t-1}, R_i^{t-1}) \ D_i(p^t, R_i^t)` of items dropped from bidder
`i`'s demand set (`main.tex:429`). -/
noncomputable def droppedItems [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) (i : B) : Finset (Option S) := by
  classical
  exact (M.restrictedDemandSet i (priceReal st.prevPrice) (st.prevRestr i)).filter fun j =>
    j ∉ M.restrictedDemandSet i (priceReal st.price) (st.restr i)

theorem mem_droppedItems [Fintype S] (M : AssignmentMarket B S)
    {st : AuctionState B S} {i : B} {j : Option S} :
    j ∈ M.droppedItems st i ↔
      j ∈ M.restrictedDemandSet i (priceReal st.prevPrice) (st.prevRestr i) ∧
      j ∉ M.restrictedDemandSet i (priceReal st.price) (st.restr i) := by
  classical
  simp only [droppedItems, Finset.mem_filter]

/-- The Step-3 candidate bidder set
`I^t = {i ∈ B : D_i(p^{t-1}, R_i^{t-1}) ⊆ O^{t-1} ∧ J_i^t ≠ ∅}` for `t > 1`, and `∅` for `t = 1`
(`main.tex:424-428`). -/
noncomputable def step3Bidders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) : Finset B := by
  classical
  exact if st.stepNum = 0 then ∅
    else Finset.univ.filter fun i =>
      M.restrictedDemandSet i (priceReal st.prevPrice) (st.prevRestr i) ⊆ st.prevOver ∧
        (M.droppedItems st i).Nonempty

theorem mem_step3Bidders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {st : AuctionState B S} {i : B} :
    i ∈ M.step3Bidders st ↔
      st.stepNum ≠ 0 ∧
      M.restrictedDemandSet i (priceReal st.prevPrice) (st.prevRestr i) ⊆ st.prevOver ∧
      (M.droppedItems st i).Nonempty := by
  classical
  unfold step3Bidders
  split_ifs with h0
  · simp [h0]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h0, not_false_eq_true]

/-- Step 3 state transition of Algorithm 1: exclude `J_i^t` from `R_i`, reset prices to
`p^{t-1}`, and set `O^t = ∅` (`main.tex:429`). -/
noncomputable def step3 [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) (i : B) : AuctionState B S := by
  classical
  exact {
    stepNum := st.stepNum + 1
    price := st.prevPrice
    prevPrice := st.price
    restr := fun i' => if i' = i then st.restr i \ M.droppedItems st i else st.restr i'
    prevRestr := st.restr
    prevOver := ∅
  }

@[simp] theorem step3_price [Fintype S] (M : AssignmentMarket B S) (st : AuctionState B S) (i : B) :
    (M.step3 st i).price = st.prevPrice := by rfl
@[simp] theorem step3_prevOver [Fintype S] (M : AssignmentMarket B S) (st : AuctionState B S)
    (i : B) : (M.step3 st i).prevOver = ∅ := by rfl
theorem mem_step3_restr_self [Fintype S] (M : AssignmentMarket B S) (st : AuctionState B S)
    (i : B) (j : Option S) :
    j ∈ (M.step3 st i).restr i ↔ j ∈ st.restr i ∧ j ∉ M.droppedItems st i := by
  classical
  simp only [step3, ↓reduceIte, Finset.mem_sdiff]
theorem step3_restr_of_ne [Fintype S] (M : AssignmentMarket B S) (st : AuctionState B S)
    {i i' : B} (hne : i' ≠ i) :
    (M.step3 st i).restr i' = st.restr i' := by
  classical
  simp only [step3, hne, ↓reduceIte]

/-- Step 4 state transition of Algorithm 1: raise prices of items in `O` by `1`
(`main.tex:430`). -/
noncomputable def step4 (st : AuctionState B S) (O : Finset (Option S)) : AuctionState B S := by
  classical
  exact {
    stepNum := st.stepNum + 1
    price := fun j => if j ∈ O then st.price j + 1 else st.price j
    prevPrice := st.price
    restr := st.restr
    prevRestr := st.restr
    prevOver := O
  }

@[simp] theorem step4_stepNum (st : AuctionState B S) (O : Finset (Option S)) :
    (step4 st O).stepNum = st.stepNum + 1 := by rfl
@[simp] theorem step4_prevPrice (st : AuctionState B S) (O : Finset (Option S)) :
    (step4 st O).prevPrice = st.price := by rfl
@[simp] theorem step4_restr (st : AuctionState B S) (O : Finset (Option S)) :
    (step4 st O).restr = st.restr := by rfl
@[simp] theorem step4_prevRestr (st : AuctionState B S) (O : Finset (Option S)) :
    (step4 st O).prevRestr = st.restr := by rfl
@[simp] theorem step4_prevOver (st : AuctionState B S) (O : Finset (Option S)) :
    (step4 st O).prevOver = O := by rfl
theorem step4_price_of_mem (st : AuctionState B S) {O : Finset (Option S)} {j : Option S}
    (hj : j ∈ O) : (step4 st O).price j = st.price j + 1 := by
  classical
  simp only [step4, hj, ↓reduceIte]
theorem step4_price_of_notMem (st : AuctionState B S) {O : Finset (Option S)} {j : Option S}
    (hj : j ∉ O) : (step4 st O).price j = st.price j := by
  classical
  simp only [step4, hj, ↓reduceIte]

/-- Termination condition (Step 5) of Algorithm 1: `I^t = ∅` and no overdemanded set exists
(`main.tex:428, 431`). -/
@[expose] def IsTerminal [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) : Prop :=
  M.step3Bidders st = ∅ ∧
    ∀ T : Finset (Option S), ¬ M.IsOverdemanded (priceReal st.price) st.restr T

/-- Reachable states of Algorithm 1 (`alg:auction`) under arbitrary valid choices of
`i ∈ I^t` in Step 3 and minimally overdemanded sets `O^t` in Step 4. -/
inductive AuctionTrace [Fintype B] [Fintype S] (M : AssignmentMarket B S) :
    AuctionState B S → Prop where
  /-- Initial state at iteration `t = 1`. -/
  | init : AuctionTrace M initState
  /-- Execution of Step 3 with chosen bidder `i ∈ I^t`. -/
  | step3 {st : AuctionState B S} {i : B} (htr : AuctionTrace M st)
      (hi : i ∈ M.step3Bidders st) : AuctionTrace M (M.step3 st i)
  /-- Execution of Step 4 with chosen minimally overdemanded set `O`. -/
  | step4 {st : AuctionState B S} {O : Finset (Option S)} (htr : AuctionTrace M st)
      (hI : M.step3Bidders st = ∅)
      (hO : M.IsMinimallyOverdemanded (priceReal st.price) st.restr O) :
      AuctionTrace M (step4 st O)

/-- Key structural invariant of `AuctionTrace` describing the previous step:
either `prevOver = ∅` (initial state or immediately after Step 3), or the previous step was
Step 4 (`stepNum ≠ 0`) with minimally overdemanded `prevOver` and no underdemanded set at
`(prevPrice, prevRestr)`. Also records `price none = 0`, `prevPrice none = 0`, and
`B_i(p) ⊆ R_i` (Lemma 3). -/
private structure TraceInv [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) : Prop where
  price_none : st.price none = 0
  prevPrice_none : st.prevPrice none = 0
  restr_budget : ∀ i : B, M.strictBudgetSet i (priceReal st.price) ⊆ st.restr i
  prevRestr_budget : ∀ i : B, M.strictBudgetSet i (priceReal st.prevPrice) ⊆ st.prevRestr i
  prev_step :
    (st.prevOver = ∅ ∧ ∀ T, ¬ M.IsUnderdemanded (priceReal st.price) st.restr T) ∨
    (st.stepNum ≠ 0 ∧
      M.IsMinimallyOverdemanded (priceReal st.prevPrice) st.prevRestr st.prevOver ∧
      st.restr = st.prevRestr ∧
      (∀ j ∈ st.prevOver, st.price j = st.prevPrice j + 1) ∧
      (∀ j ∉ st.prevOver, st.price j = st.prevPrice j) ∧
      ∀ T, ¬ M.IsUnderdemanded (priceReal st.prevPrice) st.prevRestr T)

/-- Helper: when prices increase by `1` on `O` (integer prices) and `D_i(p, R_i) ⊆ O`,
any item `j ∈ D_i(p, R_i)` with `p(j) < b^i` remains in `D_i(p', R_i)`. -/
private theorem mem_restrictedDemandSet_after_raise [Fintype S] (M : AssignmentMarket B S)
    {p p' : Option S → ℕ} {R : Finset (Option S)} {O : Finset (Option S)} {i : B} {j : Option S}
    (hinc : ∀ k ∈ O, p' k = p k + 1) (heq : ∀ k ∉ O, p' k = p k)
    (hsubO : M.restrictedDemandSet i (priceReal p) R ⊆ O)
    (hjD : j ∈ M.restrictedDemandSet i (priceReal p) R)
    (hjlt : p j < M.budget i) :
    j ∈ M.restrictedDemandSet i (priceReal p') R := by
  have hjO : j ∈ O := hsubO hjD
  have hjR : j ∈ R := (M.mem_restrictedDemandSet.mp hjD).1
  have hjp' : p' j = p j + 1 := hinc j hjO
  have hjle' : priceReal p' j ≤ M.budget i := by
    simp only [priceReal_apply, hjp']
    exact_mod_cast Nat.succ_le_of_lt hjlt
  refine M.mem_restrictedDemandSet.mpr ⟨hjR, hjle', fun k hkR hkp' => ?_⟩
  have hkp : priceReal p k ≤ M.budget i := by
    have hle : p k ≤ p' k := by
      by_cases hkO : k ∈ O
      · rw [hinc k hkO]; omega
      · rw [heq k hkO]
    exact le_trans (Nat.cast_le.mpr hle) hkp'
  rw [M.utility_le_utility_iff_of_le hkp' hjle']
  have hj_opt := (M.mem_restrictedDemandSet.mp hjD).2.2 k hkR hkp
  rw [M.utility_le_utility_iff_of_le hkp (le_of_lt (Nat.cast_lt.mpr hjlt))] at hj_opt
  by_cases hkO : k ∈ O
  · have hkp'_eq : p' k = p k + 1 := hinc k hkO
    simp only [priceReal_apply, hjp', hkp'_eq, Nat.cast_add, Nat.cast_one]
    simp only [priceReal_apply] at hj_opt
    linarith
  · have hkp'_eq : p' k = p k := heq k hkO
    have hk_notD : k ∉ M.restrictedDemandSet i (priceReal p) R := fun hkD => hkO (hsubO hkD)
    have hstrict : (M.itemVal i k : ℝ) - (p k : ℝ) < (M.itemVal i j : ℝ) - (p j : ℝ) := by
      by_contra hge
      push Not at hge
      refine hk_notD (M.mem_restrictedDemandSet.mpr ⟨hkR, hkp, fun l hlR hlp => ?_⟩)
      have hl_opt := (M.mem_restrictedDemandSet.mp hjD).2.2 l hlR hlp
      rw [M.utility_le_utility_iff_of_le hlp hkp]
      rw [M.utility_le_utility_iff_of_le hlp (le_of_lt (Nat.cast_lt.mpr hjlt))] at hl_opt
      simp only [priceReal_apply] at hl_opt ⊢
      linarith
    have hstrictZ : (M.itemVal i k : ℤ) - (p k : ℤ) < (M.itemVal i j : ℤ) - (p j : ℤ) := by
      exact_mod_cast hstrict
    have hleZ : (M.itemVal i k : ℤ) - (p k : ℤ) ≤ (M.itemVal i j : ℤ) - ((p j : ℤ) + 1) := by
      omega
    have hleR : (M.itemVal i k : ℝ) - (p k : ℝ) ≤ (M.itemVal i j : ℝ) - ((p j : ℝ) + 1) := by
      exact_mod_cast hleZ
    simp only [priceReal_apply, hjp', hkp'_eq, Nat.cast_add, Nat.cast_one]
    exact hleR

/-- Helper: when prices rise by `1` on `O` and stay unchanged outside `O`, any item `c ∉ O`
demanded at `p` remains demanded at `p'`, and no item `a ∈ O` is demanded at `p'` by the same
bidder. -/
private theorem demand_outside_after_raise [Fintype S] (M : AssignmentMarket B S)
    {p p' : Option S → ℕ} {R : Finset (Option S)} {O : Finset (Option S)} {i : B} {c : Option S}
    (hinc : ∀ k ∈ O, p' k = p k + 1) (heq : ∀ k ∉ O, p' k = p k)
    (hcD : c ∈ M.restrictedDemandSet i (priceReal p) R) (hcO : c ∉ O) :
    c ∈ M.restrictedDemandSet i (priceReal p') R ∧
      ∀ a ∈ O, a ∉ M.restrictedDemandSet i (priceReal p') R := by
  have hcR : c ∈ R := (M.mem_restrictedDemandSet.mp hcD).1
  have hcp : priceReal p c ≤ M.budget i := (M.mem_restrictedDemandSet.mp hcD).2.1
  have hcp'_eq : p' c = p c := heq c hcO
  have hcp' : priceReal p' c ≤ M.budget i := by simpa only [priceReal_apply, hcp'_eq] using hcp
  refine ⟨M.mem_restrictedDemandSet.mpr ⟨hcR, hcp', fun k hkR hkp' => ?_⟩, fun a haO haD' => ?_⟩
  · have hle : p k ≤ p' k := by
      by_cases hkO : k ∈ O
      · rw [hinc k hkO]; omega
      · rw [heq k hkO]
    have hkp : priceReal p k ≤ M.budget i := le_trans (Nat.cast_le.mpr hle) hkp'
    have hopt := (M.mem_restrictedDemandSet.mp hcD).2.2 k hkR hkp
    rw [M.utility_le_utility_iff_of_le hkp' hcp']
    rw [M.utility_le_utility_iff_of_le hkp hcp] at hopt
    have hleR : (p k : ℝ) ≤ (p' k : ℝ) := Nat.cast_le.mpr hle
    simp only [priceReal_apply, hcp'_eq] at hopt ⊢
    linarith
  · have haR : a ∈ R := (M.mem_restrictedDemandSet.mp haD').1
    have hap' : priceReal p' a ≤ M.budget i := (M.mem_restrictedDemandSet.mp haD').2.1
    have hap'_eq : p' a = p a + 1 := hinc a haO
    have hap : priceReal p a ≤ M.budget i := by
      have : (p a : ℝ) ≤ (p' a : ℝ) := by
        simp only [hap'_eq, Nat.cast_add, Nat.cast_one]; linarith
      exact le_trans this hap'
    have hopt1 := (M.mem_restrictedDemandSet.mp hcD).2.2 a haR hap
    have hopt2 := (M.mem_restrictedDemandSet.mp haD').2.2 c hcR hcp'
    rw [M.utility_le_utility_iff_of_le hap hcp] at hopt1
    rw [M.utility_le_utility_iff_of_le hcp' hap'] at hopt2
    simp only [priceReal_apply, hcp'_eq, hap'_eq, Nat.cast_add, Nat.cast_one] at hopt1 hopt2
    linarith

/-- Helper proving part (1) of Proposition 3 for any state satisfying `TraceInv`. -/
private theorem traceInv_underdemanded_implies_step3 [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) {st : AuctionState B S} (hinv : TraceInv M st)
    {T : Finset (Option S)} (hT : M.IsMinimallyUnderdemanded (priceReal st.price) st.restr T) :
    T ⊆ st.prevOver ∧ (M.step3Bidders st).Nonempty := by
  classical
  rcases hinv.prev_step with ⟨_, hnoU⟩ | ⟨hstepPos, hOmin, hreq, hinc, heq, hnoUprev⟩
  · exact False.elim (hnoU T hT.1)
  have hTO : T ⊆ st.prevOver := by
    by_contra hnotSub
    let T₁ := T.filter fun j => j ∈ st.prevOver
    let T₂ := T.filter fun j => j ∉ st.prevOver
    have hT2ne : T₂.Nonempty := by
      rw [Finset.subset_iff] at hnotSub
      push Not at hnotSub
      obtain ⟨j, hjT, hjO⟩ := hnotSub
      exact ⟨j, Finset.mem_filter.mpr ⟨hjT, hjO⟩⟩
    have hT1sub : T₁ ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq' => ?_⟩
      obtain ⟨j, hj2⟩ := hT2ne
      have hjT : j ∈ T := (Finset.mem_filter.mp hj2).1
      rw [← heq'] at hjT
      exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hjT).2
    have hT1_pos : ∀ j ∈ T₁, 0 < priceReal st.price j := fun j hj =>
      hT.1.1 j (Finset.mem_filter.mp hj).1
    have hT1_notU : T₁.card ≤ (M.touchingDemanders (priceReal st.price) st.restr T₁).card :=
      not_lt.mp fun hlt => hT.2 T₁ hT1sub ⟨hT1_pos, hlt⟩
    have hT2_pos : ∀ j ∈ T₂, 0 < priceReal st.prevPrice j := by
      intro j hj
      have hjT := (Finset.mem_filter.mp hj).1
      have hjO := (Finset.mem_filter.mp hj).2
      have hpos := hT.1.1 j hjT
      have hpeq : st.price j = st.prevPrice j := heq j hjO
      simpa only [priceReal_apply, hpeq] using hpos
    have hT2_notU : T₂.card ≤ (M.touchingDemanders (priceReal st.prevPrice) st.prevRestr T₂).card :=
      not_lt.mp fun hlt => hnoUprev T₂ ⟨hT2_pos, hlt⟩
    let A₁ := M.touchingDemanders (priceReal st.price) st.restr T₁
    let A₂ := M.touchingDemanders (priceReal st.prevPrice) st.prevRestr T₂
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨a, haD, haT1⟩ := M.mem_touchingDemanders.mp hi1
      obtain ⟨c, hcD, hcT2⟩ := M.mem_touchingDemanders.mp hi2
      have hcO : c ∉ st.prevOver := (Finset.mem_filter.mp hcT2).2
      have haO : a ∈ st.prevOver := (Finset.mem_filter.mp haT1).2
      have hnoa := (M.demand_outside_after_raise hinc heq hcD hcO).2 a haO
      rw [hreq] at haD
      exact hnoa haD
    have hA1sub : A₁ ⊆ M.touchingDemanders (priceReal st.price) st.restr T := by
      intro i hi
      obtain ⟨a, haD, haT1⟩ := M.mem_touchingDemanders.mp hi
      exact M.mem_touchingDemanders.mpr ⟨a, haD, (Finset.mem_filter.mp haT1).1⟩
    have hA2sub : A₂ ⊆ M.touchingDemanders (priceReal st.price) st.restr T := by
      intro i hi
      obtain ⟨c, hcD, hcT2⟩ := M.mem_touchingDemanders.mp hi
      have hcO : c ∉ st.prevOver := (Finset.mem_filter.mp hcT2).2
      have hcD' := (M.demand_outside_after_raise hinc heq hcD hcO).1
      rw [← hreq] at hcD'
      exact M.mem_touchingDemanders.mpr ⟨c, hcD', (Finset.mem_filter.mp hcT2).1⟩
    have hcard_union :
        (M.touchingDemanders (priceReal st.price) st.restr T₁).card +
        (M.touchingDemanders (priceReal st.prevPrice) st.prevRestr T₂).card ≤
          (M.touchingDemanders (priceReal st.price) st.restr T).card := by
      change A₁.card + A₂.card ≤ _
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hA1sub hA2sub)
    have hTcard : T₁.card + T₂.card = T.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hTlt := hT.1.2
    omega
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hlt := hT.1.2
    rw [hne, Finset.card_empty] at hlt
    omega
  have hgt := M.overdemanded_not_underdemanded hOmin hTO hTne
  have hlt := hT.1.2
  have hne_diff :
      (M.exclusiveTouchingDemanders (priceReal st.prevPrice) st.prevRestr st.prevOver T \
        M.touchingDemanders (priceReal st.price) st.restr T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi⟩ := hne_diff
  obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hsubO, j, hjDprev, hjT⟩ := M.mem_exclusiveTouchingDemanders.mp hi1
  have hjnotD : j ∉ M.restrictedDemandSet i (priceReal st.price) (st.restr i) := fun hjD =>
    hi2 (M.mem_touchingDemanders.mpr ⟨j, hjD, hjT⟩)
  exact ⟨hTO, ⟨i, M.mem_step3Bidders.mpr
    ⟨hstepPos, hsubO, ⟨j, M.mem_droppedItems.mpr ⟨hjDprev, hjnotD⟩⟩⟩⟩⟩

private theorem auctionTrace_inv [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {st : AuctionState B S} (htr : M.AuctionTrace st) : TraceInv M st := by
  classical
  induction htr with
  | init =>
    refine ⟨rfl, rfl, fun _ _ _ => Finset.mem_univ _, fun _ _ _ => Finset.mem_univ _,
      Or.inl ⟨rfl, ?_⟩⟩
    intro T hU
    by_cases hT : T.Nonempty
    · obtain ⟨j, hjT⟩ := hT
      have hpos := hU.1 j hjT
      simp [initState] at hpos
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hlt := hU.2
      rw [hT, Finset.card_empty] at hlt
      omega
  | @step3 st i htr hi ih =>
    obtain ⟨_, hsubO, ⟨j₀, hj₀⟩⟩ := M.mem_step3Bidders.mp hi
    rcases ih.prev_step with ⟨hOemp, _⟩ | ⟨_, hOmin, hreq, hinc, heq, hnoUprev⟩
    · rw [hOemp] at hsubO
      exact False.elim (Finset.notMem_empty j₀ (hsubO (M.mem_droppedItems.mp hj₀).1))
    -- Prove `B_k(p^{t+1}) ⊆ R_k^{t+1}` where `p^{t+1} = st.prevPrice`.
    have hbud_next : ∀ k : B, M.strictBudgetSet k (priceReal (M.step3 st i).price) ⊆
        (M.step3 st i).restr k := by
      intro k j hj
      have hjprev : j ∈ st.prevRestr k := ih.prevRestr_budget k hj
      have hjcurr : j ∈ st.restr k := by rw [hreq]; exact hjprev
      simp only [step3]
      split_ifs with hki
      · subst hki
        refine Finset.mem_sdiff.mpr ⟨hjcurr, fun hjdrop => ?_⟩
        obtain ⟨hjDprev, hjnotD⟩ := M.mem_droppedItems.mp hjdrop
        have hjlt : st.prevPrice j < M.budget k := by
          have := M.mem_strictBudgetSet.mp hj
          simpa only [step3, priceReal_apply, Nat.cast_lt] using this
        have hjD := M.mem_restrictedDemandSet_after_raise hinc heq hsubO hjDprev hjlt
        rw [← hreq] at hjD
        exact hjnotD hjD
      · exact hjcurr
    -- Prove there is no underdemanded set after Step 3 (Proposition 3, part 2).
    have hnoU_next : ∀ T : Finset (Option S),
        ¬ M.IsUnderdemanded (priceReal (M.step3 st i).price) (M.step3 st i).restr T := by
      intro T hU
      let T₁ := T.filter fun j => j ∈ st.prevOver
      let T₂ := T.filter fun j => j ∉ st.prevOver
      have hTcard : T₁.card + T₂.card = T.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hT2_pos : ∀ j ∈ T₂, 0 < priceReal st.prevPrice j := fun j hj =>
        hU.1 j (Finset.mem_filter.mp hj).1
      have hT2_notU :
          T₂.card ≤ (M.touchingDemanders (priceReal st.prevPrice) st.prevRestr T₂).card :=
        not_lt.mp fun hlt => hnoUprev T₂ ⟨hT2_pos, hlt⟩
      let B₂ := M.touchingDemanders (priceReal st.prevPrice) st.prevRestr T₂
      have hB2_sub : B₂ ⊆ M.touchingDemanders (priceReal (M.step3 st i).price)
          (M.step3 st i).restr T := by
        intro k hk
        obtain ⟨j, hjD, hjT2⟩ := M.mem_touchingDemanders.mp hk
        have hki : k ≠ i := by
          rintro rfl
          exact (Finset.mem_filter.mp hjT2).2 (hsubO hjD)
        have hRk : (M.step3 st i).restr k = st.prevRestr k := by
          simp only [step3, hki, ↓reduceIte, hreq]
        refine M.mem_touchingDemanders.mpr ⟨j, ?_, (Finset.mem_filter.mp hjT2).1⟩
        rw [hRk]
        exact hjD
      by_cases hT1ne : T₁.Nonempty
      · let B₁ := (M.exclusiveTouchingDemanders (priceReal st.prevPrice) st.prevRestr
            st.prevOver T₁).erase i
        have hB1_card : T₁.card ≤ B₁.card := by
          have hT1O : T₁ ⊆ st.prevOver := fun j hj => (Finset.mem_filter.mp hj).2
          have hgt := M.overdemanded_not_underdemanded hOmin hT1O hT1ne
          have herase :
              (M.exclusiveTouchingDemanders (priceReal st.prevPrice) st.prevRestr
                st.prevOver T₁).card - 1 ≤ B₁.card :=
            Finset.pred_card_le_card_erase
          omega
        have hB1_sub : B₁ ⊆ M.touchingDemanders (priceReal (M.step3 st i).price)
            (M.step3 st i).restr T := by
          intro k hk
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          obtain ⟨_, j, hjD, hjT1⟩ :=
            M.mem_exclusiveTouchingDemanders.mp (Finset.mem_of_mem_erase hk)
          have hRk : (M.step3 st i).restr k = st.prevRestr k := by
            simp only [step3, hki, ↓reduceIte, hreq]
          refine M.mem_touchingDemanders.mpr ⟨j, ?_, (Finset.mem_filter.mp hjT1).1⟩
          rw [hRk]
          exact hjD
        have hdisj : Disjoint B₁ B₂ := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have hkO := (M.mem_exclusiveTouchingDemanders.mp (Finset.mem_of_mem_erase hk1)).1
          obtain ⟨j, hjD, hjT2⟩ := M.mem_touchingDemanders.mp hk2
          exact (Finset.mem_filter.mp hjT2).2 (hkO hjD)
        have hsum : B₁.card + B₂.card ≤
            (M.touchingDemanders (priceReal (M.step3 st i).price) (M.step3 st i).restr T).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hB1_sub hB2_sub)
        have hB2_card : T₂.card ≤ B₂.card := hT2_notU
        have hlt := hU.2
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT1ne
        have hcard1 : T₁.card = 0 := by rw [hT1ne, Finset.card_empty]
        have hle : B₂.card ≤
            (M.touchingDemanders (priceReal (M.step3 st i).price) (M.step3 st i).restr T).card :=
          Finset.card_le_card hB2_sub
        have hB2_card : T₂.card ≤ B₂.card := hT2_notU
        have hlt := hU.2
        omega
    exact ⟨ih.prevPrice_none, ih.price_none, hbud_next, ih.restr_budget, Or.inl ⟨rfl, hnoU_next⟩⟩
  | @step4 st O htr hI hO ih =>
    have hnoU : ∀ T : Finset (Option S), ¬ M.IsUnderdemanded (priceReal st.price) st.restr T := by
      intro T hU
      obtain ⟨U, _, hUmin⟩ := M.exists_isMinimallyUnderdemanded hU
      have hne := (M.traceInv_underdemanded_implies_step3 ih hUmin).2
      rw [hI] at hne
      exact Finset.not_nonempty_empty hne
    have hprice_none : (step4 st O).price none = 0 := by
      simp only [step4, hO.1.1, ↓reduceIte, ih.price_none]
    have hbud_next : ∀ i : B, M.strictBudgetSet i (priceReal (step4 st O).price) ⊆
        (step4 st O).restr i := by
      intro i j hj
      have hjlt : (step4 st O).price j < M.budget i := by
        have := M.mem_strictBudgetSet.mp hj
        simpa only [priceReal_apply, Nat.cast_lt] using this
      have hle : st.price j ≤ (step4 st O).price j := by
        simp only [step4]; split_ifs <;> omega
      exact ih.restr_budget i (M.mem_strictBudgetSet.mpr (by
        simp only [priceReal_apply, Nat.cast_lt]; omega))
    refine ⟨hprice_none, ih.price_none, hbud_next, ih.restr_budget,
      Or.inr ⟨?_, hO, rfl, ?_, ?_, hnoU⟩⟩
    · simp [step4]
    · intro j hjO
      have hjO' : j ∈ O := hjO
      simp only [step4, hjO', ↓reduceIte]
    · intro j hjO
      have hjO' : j ∉ O := hjO
      simp only [step4, hjO', ↓reduceIte]

namespace AuctionTrace

/-- The dummy item always has price `0` along any execution of Algorithm 1. -/
theorem price_none [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) : st.price none = 0 :=
  (M.auctionTrace_inv htr).price_none

/-- **Lemma 3 (`lem:restr_nonempty`, `main.tex:443-448`)**: at every iteration `t` of Algorithm 1,
`B_i(p^t) ⊆ R_i^t` for all bidders `i`. -/
theorem strictBudgetSet_subset_restr [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) (i : B) :
    M.strictBudgetSet i (priceReal st.price) ⊆ st.restr i :=
  (M.auctionTrace_inv htr).restr_budget i

/-- **Lemma 3 corollary (`lem:restr_nonempty`, `main.tex:444`)**: at every iteration `t`,
`none ∈ R_i^t`, so `R_i^t ≠ ∅` for all bidders `i`. -/
theorem none_mem_restr [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) (i : B) :
    none ∈ st.restr i :=
  htr.strictBudgetSet_subset_restr i (M.none_mem_strictBudgetSet
    (by simp [htr.price_none]) i)

/-- **Lemma 3 corollary (`lem:restr_nonempty`, `main.tex:444`)**: `R_i^t` is always nonempty. -/
theorem restr_nonempty [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) (i : B) :
    (st.restr i).Nonempty :=
  ⟨none, htr.none_mem_restr i⟩

/-- **Proposition 3, part 1 (`prop:underdem_implies_3`, `main.tex:450-456`)**: if `T` is a
minimally underdemanded set at iteration `t`, then `T ⊆ O^{t-1}` and Step 3 is executed
(`I^t ≠ ∅`). -/
theorem underdemanded_implies_step3 [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st)
    {T : Finset (Option S)} (hT : M.IsMinimallyUnderdemanded (priceReal st.price) st.restr T) :
    T ⊆ st.prevOver ∧ (M.step3Bidders st).Nonempty :=
  M.traceInv_underdemanded_implies_step3 (M.auctionTrace_inv htr) hT

/-- **Proposition 3, part 2 (`prop:underdem_implies_3`, `main.tex:454`)**: whenever Step 3 is
executed with `i ∈ I^t`, there is no underdemanded set at the next iteration `t + 1`. -/
theorem no_underdemanded_after_step3 [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st)
    {i : B} (hi : i ∈ M.step3Bidders st) :
    ∀ T : Finset (Option S),
      ¬ M.IsUnderdemanded (priceReal (M.step3 st i).price) (M.step3 st i).restr T := by
  have hinv := M.auctionTrace_inv (htr.step3 hi)
  rcases hinv.prev_step with ⟨_, hnoU⟩ | ⟨_, hOmin, _, _, _⟩
  · exact hnoU
  · exfalso
    have hlt := hOmin.1.2
    have hOemp : (M.step3 st i).prevOver = ∅ := rfl
    rw [hOemp, Finset.card_empty] at hlt
    have hzero : (M.exclusiveDemanders (priceReal (M.step3 st i).prevPrice)
        (M.step3 st i).prevRestr ∅).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hsub := M.mem_exclusiveDemanders.mp hk
      have hne : (M.restrictedDemandSet k (priceReal st.price) (st.restr k)).Nonempty :=
        M.restrictedDemandSet_nonempty ⟨none, htr.none_mem_restr k, by
          simp [htr.price_none]⟩
      obtain ⟨x, hx⟩ := hne
      exact Finset.notMem_empty x (hsub hx)
    omega

/-- At any terminal state of Algorithm 1, there is no underdemanded set. -/
theorem no_underdemanded_of_isTerminal [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) (hterm : M.IsTerminal st) :
    ∀ T : Finset (Option S), ¬ M.IsUnderdemanded (priceReal st.price) st.restr T := by
  intro T hU
  obtain ⟨U, _, hUmin⟩ := M.exists_isMinimallyUnderdemanded hU
  have hne := (htr.underdemanded_implies_step3 hUmin).2
  rw [hterm.1] at hne
  exact Finset.not_nonempty_empty hne

/-- Key property of Step 3: whenever `i ∈ I^t` and `j ∈ J_i^t`, bidder `i`'s budget is
exact/tight at `p^{t-1}(j) = b^i` (`main.tex:1431`, `main.tex:1449`). -/
theorem prevPrice_eq_budget_of_mem_droppedItems [Fintype B] [Fintype S]
    {M : AssignmentMarket B S} {st : AuctionState B S} (htr : M.AuctionTrace st)
    {i : B} (hi : i ∈ M.step3Bidders st) {j : Option S} (hj : j ∈ M.droppedItems st i) :
    st.prevPrice j = M.budget i := by
  obtain ⟨_, hsubO, _⟩ := M.mem_step3Bidders.mp hi
  obtain ⟨hjDprev, hjnotD⟩ := M.mem_droppedItems.mp hj
  have hle : st.prevPrice j ≤ M.budget i := by
    have := (M.mem_restrictedDemandSet.mp hjDprev).2.1
    simpa only [priceReal_apply, Nat.cast_le] using this
  rcases (M.auctionTrace_inv htr).prev_step with ⟨hOemp, _⟩ | ⟨_, _, hreq, hinc, heq, _⟩
  · rw [hOemp] at hsubO
    exact False.elim (Finset.notMem_empty j (hsubO hjDprev))
  · by_contra hne
    have hlt : st.prevPrice j < M.budget i := lt_of_le_of_ne hle hne
    have hjD := M.mem_restrictedDemandSet_after_raise hinc heq hsubO hjDprev hlt
    rw [← hreq] at hjD
    exact hjnotD hjD

/-- Structural characterization when Step 3 is reached (`I^t ≠ ∅`): the previous step was Step 4
with a minimally overdemanded `O^{t-1}`, `R^t = R^{t-1}`, and prices increased by `1` on
`O^{t-1}`. -/
theorem prev_step_of_step3 [Fintype B] [Fintype S] {M : AssignmentMarket B S}
    {st : AuctionState B S} (htr : M.AuctionTrace st) (hI : (M.step3Bidders st).Nonempty) :
    M.IsMinimallyOverdemanded (priceReal st.prevPrice) st.prevRestr st.prevOver ∧
      st.restr = st.prevRestr ∧
      (∀ j ∈ st.prevOver, st.price j = st.prevPrice j + 1) ∧
      (∀ j ∉ st.prevOver, st.price j = st.prevPrice j) := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨_, hsubO, ⟨j, hj⟩⟩ := M.mem_step3Bidders.mp hi
  rcases (M.auctionTrace_inv htr).prev_step with ⟨hOemp, _⟩ | ⟨_, hOmin, hreq, hinc, heq, _⟩
  · rw [hOemp] at hsubO
    exact False.elim (Finset.notMem_empty j (hsubO (M.mem_droppedItems.mp hj).1))
  · exact ⟨hOmin, hreq, hinc, heq⟩

end AuctionTrace

/-! ### Finite termination and Proposition 4 (`prop:alg_correctness`) -/

/-- Upper bound on valuations `max_{i, j} v_i(j)`. -/
noncomputable def maxVal [Fintype B] [Fintype S] (M : AssignmentMarket B S) : ℕ :=
  (Finset.univ : Finset (B × S)).sup fun p => M.val p.1 p.2

private theorem itemVal_le_maxVal [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (i : B) (j : Option S) : M.itemVal i j ≤ M.maxVal := by
  cases j with
  | none => exact Nat.zero_le _
  | some s =>
    exact Finset.le_sup (f := fun p : B × S => M.val p.1 p.2) (Finset.mem_univ (i, s))

/-- An item whose price strictly exceeds `maxVal` is never demanded when `none ∈ R_i`,
so it cannot belong to any minimally overdemanded set. -/
private theorem price_le_maxVal_of_mem_minimallyOverdemanded [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) {p : Option S → ℕ} {R : B → Finset (Option S)}
    {O : Finset (Option S)} (hp0 : p none = 0) (hnoneR : ∀ i, none ∈ R i)
    (hO : M.IsMinimallyOverdemanded (priceReal p) R O) {j : Option S} (hjO : j ∈ O) :
    p j ≤ M.maxVal := by
  classical
  by_contra hgt
  push Not at hgt
  have hnoDem : ∀ i : B, j ∉ M.restrictedDemandSet i (priceReal p) (R i) := by
    intro i hjD
    have hjp := (M.mem_restrictedDemandSet.mp hjD).2.1
    have h0p : priceReal p none ≤ M.budget i := by
      simp only [priceReal_apply, hp0, Nat.cast_zero]
      exact Nat.cast_nonneg _
    have hopt := (M.mem_restrictedDemandSet.mp hjD).2.2 none (hnoneR i) h0p
    rw [M.utility_le_utility_iff_of_le h0p hjp] at hopt
    have hvle : M.itemVal i j ≤ M.maxVal := M.itemVal_le_maxVal i j
    simp only [itemVal_none, Nat.cast_zero, priceReal_apply, hp0, sub_self] at hopt
    have : (M.itemVal i j : ℝ) < (p j : ℝ) := by exact_mod_cast lt_of_le_of_lt hvle hgt
    linarith
  have hsub : O.erase j ⊂ O := Finset.erase_ssubset hjO
  have hnotOver := hO.2 (O.erase j) hsub
  have hnone' : none ∉ O.erase j := fun h => hO.1.1 (Finset.mem_of_mem_erase h)
  have hEsub : M.exclusiveDemanders (priceReal p) R O ⊆
      M.exclusiveDemanders (priceReal p) R (O.erase j) := by
    intro i hi
    rw [M.mem_exclusiveDemanders] at hi ⊢
    intro k hk
    refine Finset.mem_erase.mpr ⟨fun hkj => hnoDem i (hkj ▸ hk), hi hk⟩
  have hcard1 : (O.erase j).card < O.card := Finset.card_lt_card hsub
  have hcard2 : O.card < (M.exclusiveDemanders (priceReal p) R O).card := hO.1.2
  have hcard3 := Finset.card_le_card hEsub
  exact hnotOver ⟨hnone', by omega⟩

/-- Every reachable state of Algorithm 1 has all prices bounded by `maxVal + 1`. -/
theorem AuctionTrace.price_le_maxVal_add_one [Fintype B] [Fintype S]
    {M : AssignmentMarket B S} {st : AuctionState B S} (htr : M.AuctionTrace st) :
    (∀ j : Option S, st.price j ≤ M.maxVal + 1) ∧
    (∀ j : Option S, st.prevPrice j ≤ M.maxVal + 1) := by
  classical
  induction htr with
  | init => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | step3 _ _ ih => exact ⟨ih.2, ih.1⟩
  | @step4 st O htr _ hO ih =>
    refine ⟨fun j => ?_, ih.1⟩
    unfold AssignmentMarket.step4
    dsimp only
    split_ifs with hjO
    · exact Nat.add_le_add_right
        (M.price_le_maxVal_of_mem_minimallyOverdemanded htr.price_none htr.none_mem_restr hO hjO) 1
    · exact ih.1 j

/-- A deterministic choice rule for Step 3 of Algorithm 1 (picking `i ∈ I^t`). -/
structure Step3Policy [Fintype B] [Fintype S] (M : AssignmentMarket B S) where
  /-- Bidder chosen in Step 3 whenever `I^t` is nonempty. -/
  choose : ∀ st : AuctionState B S, (M.step3Bidders st).Nonempty → B
  /-- The chosen bidder belongs to `I^t`. -/
  choose_mem : ∀ st h, choose st h ∈ M.step3Bidders st

/-- A deterministic choice rule for Step 4 of Algorithm 1 (picking a minimally overdemanded
set `O^t`). -/
structure Step4Policy [Fintype B] [Fintype S] (M : AssignmentMarket B S) where
  /-- Minimally overdemanded set chosen in Step 4 whenever some overdemanded set exists. -/
  choose : ∀ st : AuctionState B S,
    (∃ T, M.IsOverdemanded (priceReal st.price) st.restr T) → Finset (Option S)
  /-- The chosen set is minimally overdemanded. -/
  choose_spec : ∀ st h,
    M.IsMinimallyOverdemanded (priceReal st.price) st.restr (choose st h)

/-- Canonical Step-4 policy using `exists_isMinimallyOverdemanded`. -/
noncomputable def defaultStep4Policy [Fintype B] [Fintype S] (M : AssignmentMarket B S) :
    M.Step4Policy where
  choose _ h := Classical.choose (M.exists_isMinimallyOverdemanded (Classical.choose_spec h))
  choose_spec _ h :=
    (Classical.choose_spec (M.exists_isMinimallyOverdemanded (Classical.choose_spec h))).2

/-- Canonical Step-3 policy picking any element of `I^t`. -/
noncomputable def defaultStep3Policy [Fintype B] [Fintype S] (M : AssignmentMarket B S) :
    M.Step3Policy where
  choose _ h := Classical.choose h
  choose_mem _ h := Classical.choose_spec h

/-- Single iteration step of Algorithm 1 under policies `π3` and `π4` (idempotent at terminal
states). -/
noncomputable def runStep [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) (st : AuctionState B S) : AuctionState B S := by
  classical
  exact if h3 : (M.step3Bidders st).Nonempty then
    M.step3 st (π3.choose st h3)
  else if h4 : ∃ T, M.IsOverdemanded (priceReal st.price) st.restr T then
    step4 st (π4.choose st h4)
  else
    st

/-- State at iteration `k` (zero-indexed) of Algorithm 1 under policies `π3` and `π4`. -/
noncomputable def runState [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) : ℕ → AuctionState B S
  | 0 => initState
  | k + 1 => M.runStep π3 π4 (M.runState π3 π4 k)

@[simp] theorem runState_zero [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) :
    M.runState π3 π4 0 = initState := by rfl

@[simp] theorem runState_succ [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) (k : ℕ) :
    M.runState π3 π4 (k + 1) = M.runStep π3 π4 (M.runState π3 π4 k) := by rfl

theorem runStep_of_step3 [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) {st : AuctionState B S}
    (h3 : (M.step3Bidders st).Nonempty) :
    M.runStep π3 π4 st = M.step3 st (π3.choose st h3) := by
  classical
  simp only [runStep, h3, ↓reduceDIte]

theorem runStep_of_step4 [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) {st : AuctionState B S}
    (h3 : ¬ (M.step3Bidders st).Nonempty)
    (h4 : ∃ T, M.IsOverdemanded (priceReal st.price) st.restr T) :
    M.runStep π3 π4 st = step4 st (π4.choose st h4) := by
  classical
  simp only [runStep, h3, h4, ↓reduceDIte]

theorem runStep_of_isTerminal [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) {st : AuctionState B S}
    (h3 : ¬ (M.step3Bidders st).Nonempty)
    (h4 : ¬ ∃ T, M.IsOverdemanded (priceReal st.price) st.restr T) :
    M.runStep π3 π4 st = st := by
  classical
  simp only [runStep, h3, h4, ↓reduceDIte]

/-- Every state produced by `runState` is a valid reachable state (`AuctionTrace`). -/
theorem runState_trace [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) (k : ℕ) :
    M.AuctionTrace (M.runState π3 π4 k) := by
  induction k with
  | zero => exact AuctionTrace.init
  | succ k ih =>
    simp only [runState, runStep]
    split_ifs with h3 h4
    · exact ih.step3 (π3.choose_mem _ h3)
    · exact ih.step4 (Finset.not_nonempty_iff_eq_empty.mp h3) (π4.choose_spec _ h4)
    · exact ih

/-- Lexicographic termination potential for Algorithm 1. -/
private noncomputable def auctionMeasure [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (st : AuctionState B S) : ℕ :=
  let P := Fintype.card (Option S) * (M.maxVal + 1) + 1
  (∑ i : B, (st.restr i).card) * P +
    ∑ j : Option S, (M.maxVal + 1 - st.price j)

private theorem auctionMeasure_step3_lt [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {st : AuctionState B S} (htr : M.AuctionTrace st) {i : B} (hi : i ∈ M.step3Bidders st) :
    M.auctionMeasure (M.step3 st i) < M.auctionMeasure st := by
  classical
  have hprev := htr.prev_step_of_step3 ⟨i, hi⟩
  obtain ⟨_, _, ⟨j₀, hj₀⟩⟩ := M.mem_step3Bidders.mp hi
  have hj₀R : j₀ ∈ st.restr i := by
    rw [hprev.2.1]
    exact (M.mem_restrictedDemandSet.mp (M.mem_droppedItems.mp hj₀).1).1
  have hcard_lt : ((M.step3 st i).restr i).card < (st.restr i).card := by
    simp only [step3, ↓reduceIte]
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
    have hmem : j₀ ∈ st.restr i \ M.droppedItems st i := heq.symm ▸ hj₀R
    exact (Finset.mem_sdiff.mp hmem).2 hj₀
  have hsumR_lt : ∑ k : B, ((M.step3 st i).restr k).card < ∑ k : B, (st.restr k).card := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, hcard_lt⟩
    simp only [step3]
    split_ifs with hki
    · subst hki
      exact Finset.card_le_card Finset.sdiff_subset
    · exact le_rfl
  have hPbound : ∑ j : Option S, (M.maxVal + 1 - (M.step3 st i).price j) <
      Fintype.card (Option S) * (M.maxVal + 1) + 1 := by
    have hle : ∑ j : Option S, (M.maxVal + 1 - (M.step3 st i).price j) ≤
        ∑ _j : Option S, (M.maxVal + 1) :=
      Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  simp only [auctionMeasure]
  set P := Fintype.card (Option S) * (M.maxVal + 1) + 1
  have h1 : (∑ k : B, ((M.step3 st i).restr k).card) + 1 ≤ ∑ k : B, (st.restr k).card := hsumR_lt
  have hmul : ((∑ k : B, ((M.step3 st i).restr k).card) + 1) * P ≤
      (∑ k : B, (st.restr k).card) * P := Nat.mul_le_mul_right P h1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem auctionMeasure_step4_lt [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {st : AuctionState B S} (htr : M.AuctionTrace st) {O : Finset (Option S)}
    (hO : M.IsMinimallyOverdemanded (priceReal st.price) st.restr O) :
    M.auctionMeasure (step4 st O) < M.auctionMeasure st := by
  classical
  have hOne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlt := hO.1.2
    rw [hemp, Finset.card_empty] at hlt
    have hzero : (M.exclusiveDemanders (priceReal st.price) st.restr ∅).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hne := M.restrictedDemandSet_nonempty (i := i) (p := priceReal st.price)
        (R := st.restr i) ⟨none, htr.none_mem_restr i, by simp [htr.price_none]⟩
      obtain ⟨x, hx⟩ := hne
      exact Finset.notMem_empty x (M.mem_exclusiveDemanders.mp hi hx)
    omega
  obtain ⟨j₀, hj₀O⟩ := hOne
  have hj₀le := M.price_le_maxVal_of_mem_minimallyOverdemanded htr.price_none
    htr.none_mem_restr hO hj₀O
  have hsumP_lt : ∑ j : Option S, (M.maxVal + 1 - (step4 st O).price j) <
      ∑ j : Option S, (M.maxVal + 1 - st.price j) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · simp only [step4]
      split_ifs <;> omega
    · simp only [step4, hj₀O, ↓reduceIte]
      omega
  have hrestr : (step4 st O).restr = st.restr := rfl
  simp only [auctionMeasure, hrestr]
  exact Nat.add_lt_add_left hsumP_lt _

/-- **Proposition 4, termination (`prop:alg_correctness`, `main.tex:475-480`)**:
for any Step-3 and Step-4 policies, Algorithm 1 terminates in finitely many iterations. -/
theorem auction_terminates [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (π3 : M.Step3Policy) (π4 : M.Step4Policy) :
    ∃ k : ℕ, M.IsTerminal (M.runState π3 π4 k) := by
  classical
  suffices ∀ n k : ℕ, M.auctionMeasure (M.runState π3 π4 k) ≤ n →
      ∃ k' : ℕ, M.IsTerminal (M.runState π3 π4 k') by
    exact this (M.auctionMeasure initState) 0 le_rfl
  intro n
  induction n with
  | zero =>
    intro k hk
    by_cases hterm : M.IsTerminal (M.runState π3 π4 k)
    · exact ⟨k, hterm⟩
    · exfalso
      have hlt : M.auctionMeasure (M.runState π3 π4 (k + 1)) <
          M.auctionMeasure (M.runState π3 π4 k) := by
        simp only [runState, runStep]
        split_ifs with h3 h4
        · exact M.auctionMeasure_step3_lt (M.runState_trace π3 π4 k) (π3.choose_mem _ h3)
        · exact M.auctionMeasure_step4_lt (M.runState_trace π3 π4 k) (π4.choose_spec _ h4)
        · exfalso
          exact hterm ⟨Finset.not_nonempty_iff_eq_empty.mp h3, fun T hT => h4 ⟨T, hT⟩⟩
      omega
  | succ n ih =>
    intro k hk
    by_cases hterm : M.IsTerminal (M.runState π3 π4 k)
    · exact ⟨k, hterm⟩
    · have hlt : M.auctionMeasure (M.runState π3 π4 (k + 1)) <
          M.auctionMeasure (M.runState π3 π4 k) := by
        simp only [runState, runStep]
        split_ifs with h3 h4
        · exact M.auctionMeasure_step3_lt (M.runState_trace π3 π4 k) (π3.choose_mem _ h3)
        · exact M.auctionMeasure_step4_lt (M.runState_trace π3 π4 k) (π4.choose_spec _ h4)
        · exfalso
          exact hterm ⟨Finset.not_nonempty_iff_eq_empty.mp h3, fun T hT => h4 ⟨T, hT⟩⟩
      exact ih (k + 1) (by omega)

/-- At any reachable terminal state (Step 5) of Algorithm 1, an assignment `μ` as in Step 5
exists, and `(μ, p)` is a core outcome (when reserve prices are zero). -/
theorem AuctionTrace.exists_step5_coreOutcome [Fintype B] [Fintype S]
    {M : AssignmentMarket B S} (hr : ∀ j : S, M.reserve j = 0)
    {st : AuctionState B S} (htr : M.AuctionTrace st) (hterm : M.IsTerminal st) :
    ∃ μ : B → Option S,
      IsAssignment μ ∧
      (∀ i : B, μ i ∈ M.restrictedDemandSet i (priceReal st.price) (st.restr i)) ∧
      (∀ j : S, 0 < st.price (some j) → ∃ i : B, μ i = some j) ∧
      M.IsCoreOutcome μ (priceReal st.price) := by
  have hp0 : priceReal st.price none = 0 := by simp [htr.price_none]
  obtain ⟨μ, hAssign, hDem, hPos⟩ := M.exists_assignment_of_no_over_underdemanded
    hterm.2 (htr.no_underdemanded_of_isTerminal hterm)
  have hOut : M.IsOutcome μ (priceReal st.price) := by
    refine ⟨hAssign, ⟨hp0, fun j => by simp [hr j]⟩,
      fun i => (M.mem_restrictedDemandSet.mp (hDem i)).2.1, fun j hunm => ?_⟩
    rw [hr j, Nat.cast_zero]
    by_contra hne
    have hpos : 0 < priceReal st.price (some j) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
    obtain ⟨i, hi⟩ := hPos j hpos
    exact hunm i hi
  have hCore : M.IsCoreOutcome μ (priceReal st.price) :=
    (M.isCoreOutcome_iff_exists_restricted hOut).mpr
      ⟨st.restr, fun i => ⟨htr.strictBudgetSet_subset_restr i, hDem i⟩⟩
  refine ⟨μ, hAssign, hDem, fun j hj => hPos j (Nat.cast_pos.mpr hj), hCore⟩

/-- **Proposition 4 (`prop:alg_correctness`, `main.tex:475-480`)**:
for any valid Step-3 and Step-4 policies, Algorithm 1 terminates in finitely many iterations
at a state `st`, a Step-5 assignment `μ` exists, and `(μ, p)` is a core outcome. -/
theorem auction_correctness [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) (π3 : M.Step3Policy) (π4 : M.Step4Policy) :
    ∃ (k : ℕ) (μ : B → Option S),
      M.IsTerminal (M.runState π3 π4 k) ∧
      IsAssignment μ ∧
      (∀ i : B, μ i ∈ M.restrictedDemandSet i (priceReal (M.runState π3 π4 k).price)
        ((M.runState π3 π4 k).restr i)) ∧
      (∀ j : S, 0 < (M.runState π3 π4 k).price (some j) → ∃ i : B, μ i = some j) ∧
      M.IsCoreOutcome μ (priceReal (M.runState π3 π4 k).price) := by
  obtain ⟨k, hk⟩ := M.auction_terminates π3 π4
  obtain ⟨μ, hAssign, hDem, hPos, hCore⟩ :=
    (M.runState_trace π3 π4 k).exists_step5_coreOutcome hr hk
  exact ⟨k, μ, hk, hAssign, hDem, hPos, hCore⟩

/-- Corollary of Proposition 4: every finite assignment market with zero reserve prices admits a
core outcome (and hence the core is always nonempty). -/
theorem exists_coreOutcome [Finite B] [Finite S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) :
    ∃ (μ : B → Option S) (p : Option S → ℝ), M.IsCoreOutcome μ p := by
  have : Fintype B := Fintype.ofFinite B
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨k, μ, _, _, _, _, hCore⟩ :=
    M.auction_correctness hr M.defaultStep3Policy M.defaultStep4Policy
  exact ⟨μ, priceReal (M.runState M.defaultStep3Policy M.defaultStep4Policy k).price, hCore⟩

end AssignmentMarket

end Papers.arxiv_2205_06132
