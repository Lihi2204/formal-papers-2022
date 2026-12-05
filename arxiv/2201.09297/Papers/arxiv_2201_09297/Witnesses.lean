module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "State Complexity
   of Chromatic Memory in Infinite-Duration Games", arXiv:2201.09297,
   https://arxiv.org/abs/2201.09297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09297.LowerBound
public import Papers.arxiv_2201_09297.UpperBound

/-!
# Concrete Non-Degenerate Witnesses for Chromatic Memory Bounds

Joint-hypothesis non-vacuity witnesses for the main upper and lower bounds of
Alexander Kozachinskiy, *"State Complexity of Chromatic Memory in Infinite-Duration Games"*
(`arXiv:2201.09297`), instantiated on the genuine two-player, five-node, five-color arena
`lowerArena 2` with the 2-state strategy `lowerStrategy 2 2`.

## Main results

* `witness_upper_and_lower_bounds_nondegenerate`: jointly witnesses that `lowerArena 2` has 5 nodes
  with nonempty Player 0 and Player 1 node sets, `lowerStrategy 2 2` is a 2-state strategy,
  Theorem 1 / Corollary 2 produce a chromatic `(2 + 1)^5`-state winning strategy, and Theorem 5
  forbids any chromatic 3-state strategy from matching `col(S₁, u)`.
* `witness_preference_bound_nondegenerate`: jointly witnesses Theorem 3 and Corollary 4 on
  `lowerArena 2` with a nontrivial preference relation separating winning and losing plays.
-/

public section

namespace Papers.arxiv_2201_09297

open Cslib

/-- Joint non-vacuity witness for Theorem 1 (`thm:first_upper`), Corollary 2 (`col:condition`), and
Theorem 5 (`thm:lower_bound`) on the concrete two-player 5-node arena `lowerArena 2` with
`q = 2`. -/
theorem witness_upper_and_lower_bounds_nondegenerate :
    let A := lowerArena 2
    let S₁ := lowerStrategy 2 2 (by decide)
    let W := A.colorsFrom S₁ .u
    Nat.card (LowerNode 2) = 5 ∧
    A.player0.Nonempty ∧
    A.player1.Nonempty ∧
    S₁.IsStateStrategy 2 ∧
    (∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((2 + 1) ^ 5) ∧
      ∀ v : LowerNode 2, A.IsWinningFrom S₁ v W → A.IsWinningFrom S₂ v W) ∧
    (¬ ∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy 3 ∧ A.colorsFrom S₂ .u ⊆ A.colorsFrom S₁ .u) := by
  let A := lowerArena 2
  let S₁ := lowerStrategy 2 2 (by decide)
  let W := A.colorsFrom S₁ .u
  have hcard : Nat.card (LowerNode 2) = 5 := card_lowerNode 2
  have hS₁ : S₁.IsStateStrategy 2 := lowerStrategy_isStateStrategy 2 2 (by decide)
  refine ⟨hcard, ⟨LowerNode.t, lowerArena_t_mem_player0 2⟩,
    ⟨LowerNode.u, lowerArena_u_mem_player1 2⟩, hS₁, ?_, ?_⟩
  · exact exists_chromatic_strategy_winning W A hcard S₁ hS₁
  · rintro ⟨S₂, hS₂Chr, hSub⟩
    have hge := lowerArena_chromatic_state_lower_bound 2 2 (by decide) S₂ hS₂Chr hSub
    omega

/-- Joint non-vacuity witness for Theorem 3 (`thm:second_upper`) and Corollary 4 (`col:pref`) on
`lowerArena 2` with a nontrivial preference relation `α ⊑ β ↔ (α ∈ W → β ∈ W)`. -/
theorem witness_preference_bound_nondegenerate :
    let A := lowerArena 2
    let S₁ := lowerStrategy 2 2 (by decide)
    let W := A.colorsFrom S₁ .u
    let pref : ωSequence LowerColor → ωSequence LowerColor → Prop :=
      fun α β ↦ α ∈ W → β ∈ W
    IsPreorder (ωSequence LowerColor) pref ∧
    Std.Total pref ∧
    (∃ α β : ωSequence LowerColor, ¬ pref α β ∧ pref β α) ∧
    (∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((2 * 5 + 1) ^ 5) ∧
      ∀ v : LowerNode 2, A.IsAtLeastAsGoodFrom pref S₂ S₁ v) := by
  let A := lowerArena 2
  let S₁ := lowerStrategy 2 2 (by decide)
  let W := A.colorsFrom S₁ .u
  let pref : ωSequence LowerColor → ωSequence LowerColor → Prop :=
    fun α β ↦ α ∈ W → β ∈ W
  have hpre : IsPreorder (ωSequence LowerColor) pref :=
    { refl := fun _ h ↦ h
      trans := fun _ _ _ h₁ h₂ h ↦ h₂ (h₁ h) }
  have htot : Std.Total pref :=
    { total := fun α β ↦ by
        by_cases h : α ∈ W
        · by_cases h' : β ∈ W
          · exact Or.inl (fun _ ↦ h')
          · exact Or.inr (fun hb ↦ absurd hb h')
        · exact Or.inl (fun ha ↦ absurd ha h) }
  have hsep : ∃ α β : ωSequence LowerColor, ¬ pref α β ∧ pref β α := by
    obtain ⟨α, hα⟩ := A.colorsFrom_nonempty S₁ .u
    let β : ωSequence LowerColor := ωSequence.const LowerColor.c
    have hβNot : β ∉ W := by
      intro hmem
      obtain ⟨P, hPsrc, _, hPcol⟩ := (Arena.mem_colorsFrom_iff S₁ .u β).mp hmem
      have h0 : (P.edges 0).val.col = LowerColor.c := by
        have := congrArg (fun s : ωSequence LowerColor ↦ s 0) hPcol
        simpa [β] using this
      have hsrc0 : (P.edges 0).val.source = LowerNode.u := (InfPath.source_eq P).symm.trans hPsrc
      rcases (mem_lowerArena_edges_iff 2 (P.edges 0).val).mp (P.edges 0).property with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h | h <;> simp [h] at h0 hsrc0
    exact ⟨α, β, fun h ↦ hβNot (h hα), fun hb ↦ absurd hb hβNot⟩
  have hcard : Nat.card (LowerNode 2) = 5 := card_lowerNode 2
  have hS₁ : S₁.IsStateStrategy 2 := lowerStrategy_isStateStrategy 2 2 (by decide)
  exact ⟨hpre, htot, hsep,
    exists_chromatic_strategy_atLeastAsGood pref hpre htot A hcard S₁ hS₁⟩

end Papers.arxiv_2201_09297
