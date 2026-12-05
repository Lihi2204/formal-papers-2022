module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.Defs

import Mathlib.Tactic.Linarith

/-!
# Winning Strategies and Matchings from Graph Assignments

This module formalizes Propositions 1 and 2 from Section 2.2 of Sylvain Guillemot,
*"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`,
`main.tex:74-107`).

## Main results

* `Papers.«arxiv-2211.00711».prop1_player1`, `Papers.«arxiv-2211.00711».prop1_player2`, and
  `Papers.«arxiv-2211.00711».prop1` (`\label{prop1}`, `main.tex:74-79`): an assignment `(R, σ)`
  yields a winning strategy for Player 1 when `σ v₀ ≠ none` and for Player 2 when `σ v₀ = none`.
* `Papers.«arxiv-2211.00711».prop2_matching`, `Papers.«arxiv-2211.00711».prop2_obstruction`, and
  `Papers.«arxiv-2211.00711».prop2` (`\label{prop2}`, `main.tex:91-96`): an assignment `(R, σ)`
  for `(G', v₀)` yields either a matching of `G` covering `V₁` (when `σ v₀ ≠ none`) or a Hall
  obstruction `S ⊆ V₁` with `|N_G(S)| < |S|` (when `σ v₀ = none`).
-/

public section

namespace Papers.arxiv_2211_00711

section Proposition1

variable {V' : Type*} {G' : SimpleGraph V'} {v₀ : V'}

/-- Invariant maintained by Player 1's memoryless strategy induced by `A` (`main.tex:81`). -/
private def Inv1 (A : GraphAssignment G' v₀) (P : List V') : Prop :=
  IsGamePlay G' v₀ P ∧
  (∀ i (hi : i < P.length), P[i] ∈ A.R) ∧
  (∀ i (hi : i < P.length), i % 2 = 0 →
    A.σ P[i] ≠ none ∧ ∀ (hi' : i + 1 < P.length), A.σ P[i] = some P[i + 1]) ∧
  (∀ i (hi : i < P.length), i % 2 = 1 → A.σ P[i] = none)

/-- Invariant maintained by Player 2's memoryless strategy induced by `A` (`main.tex:81`). -/
private def Inv2 (A : GraphAssignment G' v₀) (P : List V') : Prop :=
  IsGamePlay G' v₀ P ∧
  (∀ i (hi : i < P.length), P[i] ∈ A.R) ∧
  (∀ i (hi : i < P.length), i % 2 = 0 → A.σ P[i] = none) ∧
  (∀ i (hi : i < P.length), i % 2 = 1 →
    A.σ P[i] ≠ none ∧ ∀ (hi' : i + 1 < P.length), A.σ P[i] = some P[i + 1])

/-- Helper: `getLast?` of a nonempty list equals `some P[P.length - 1]`. -/
private theorem getLast?_eq_some_getElem {α : Type*} {P : List α} (h : 0 < P.length) :
    P.getLast? = some P[P.length - 1] := by
  rw [List.getLast?_eq_getElem?]
  exact List.getElem?_eq_getElem (by omega)

/-- Helper: `head?` of a nonempty list equals `some P[0]`. -/
private theorem head?_eq_some_getElem {α : Type*} {P : List α} (h : 0 < P.length) :
    P.head? = some P[0] := by
  cases P with
  | nil => simp at h
  | cons a l => rfl

/-- Helper: at an even-indexed step of `Inv1`, `A.σ` selects a legal move. -/
private theorem inv1_legal_step (A : GraphAssignment G' v₀) {P : List V'}
    (hInv : Inv1 A P) (hpar : (P.length - 1) % 2 = 0) :
    ∃ v, P.getLast?.bind A.σ = some v ∧ IsLegalMove G' P v := by
  rcases hInv with ⟨hplay, hmemR, heven, hodd⟩
  have hpos : 0 < P.length := hplay.length_pos
  rcases isGamePlay_iff.mp hplay with ⟨_, hnodup, _⟩
  have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
  have hk_lt : P.length - 1 < P.length := by omega
  have hne : A.σ P[P.length - 1] ≠ none := (heven (P.length - 1) hk_lt hpar).1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  have hc1 := A.c1 P[P.length - 1] (hmemR _ hk_lt) v hv
  refine ⟨v, by simp [hlast, hv], isLegalMove_iff.mpr ⟨?_, P[P.length - 1], hlast, hc1.1⟩⟩
  intro hvmem
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvmem
  by_cases hjpar : j % 2 = 0
  · exact (heven j hj hjpar).1 (hjv.symm ▸ hc1.2.2)
  · have hjpos : 0 < j := by omega
    have hi_lt : j - 1 < P.length := by omega
    have hi_par : (j - 1) % 2 = 0 := by omega
    have hi_succ : j - 1 + 1 < P.length := by omega
    have hσi : A.σ P[j - 1] = some v := by
      have h1 := (heven (j - 1) hi_lt hi_par).2 hi_succ
      simpa [Nat.sub_add_cancel hjpos, hjv] using h1
    have heq : P[j - 1] = P[P.length - 1] := A.c3_card v hc1.2.1 hσi hv
    have hidx : j - 1 = P.length - 1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega

/-- Helper: at an odd-indexed step of `Inv2`, `A.σ` selects a legal move. -/
private theorem inv2_legal_step (A : GraphAssignment G' v₀) {P : List V'}
    (hInv : Inv2 A P) (hpar : (P.length - 1) % 2 = 1) :
    ∃ v, P.getLast?.bind A.σ = some v ∧ IsLegalMove G' P v := by
  rcases hInv with ⟨hplay, hmemR, heven, hodd⟩
  have hpos : 0 < P.length := hplay.length_pos
  rcases isGamePlay_iff.mp hplay with ⟨hhead, hnodup, _⟩
  have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
  have hk_lt : P.length - 1 < P.length := by omega
  have hne : A.σ P[P.length - 1] ≠ none := (hodd (P.length - 1) hk_lt hpar).1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  have hc1 := A.c1 P[P.length - 1] (hmemR _ hk_lt) v hv
  refine ⟨v, by simp [hlast, hv], isLegalMove_iff.mpr ⟨?_, P[P.length - 1], hlast, hc1.1⟩⟩
  intro hvmem
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvmem
  by_cases hjpar : j % 2 = 1
  · exact (hodd j hj hjpar).1 (hjv.symm ▸ hc1.2.2)
  · by_cases hj0 : j = 0
    · subst hj0
      have hp0 : P[0] = v₀ := by
        rw [head?_eq_some_getElem hpos] at hhead
        exact Option.some.inj hhead
      exact A.c3_v₀ P[P.length - 1] (by simpa [← hjv, hp0] using hv)
    · have hjpos : 0 < j := by omega
      have hi_lt : j - 1 < P.length := by omega
      have hi_par : (j - 1) % 2 = 1 := by omega
      have hi_succ : j - 1 + 1 < P.length := by omega
      have hσi : A.σ P[j - 1] = some v := by
        have h1 := (hodd (j - 1) hi_lt hi_par).2 hi_succ
        simpa [Nat.sub_add_cancel hjpos, hjv] using h1
      have heq : P[j - 1] = P[P.length - 1] := A.c3_card v hc1.2.1 hσi hv
      have hidx : j - 1 = P.length - 1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega

/-- **Proposition 1, Part 1** (`\label{prop1}`, `main.tex:74-76`): if `(R, σ)` is an assignment
for `(G', v₀)` with `σ(v₀) ≠ ⊥`, then Player 1 has a winning strategy in `𝒢(G', v₀)`. -/
theorem prop1_player1 (A : GraphAssignment G' v₀) (h₀ : A.σ v₀ ≠ none) :
    Player1HasWinningStrategy G' v₀ := by
  let f : List V' → Option V' := fun P ↦ P.getLast?.bind A.σ
  refine player1HasWinningStrategy_of f ?_
  have hinv : ∀ P, Player1Reachable G' v₀ f P → Inv1 A P := by
    intro P hr
    induction hr with
    | base =>
      refine ⟨isGamePlay_iff.mpr ⟨rfl, List.nodup_singleton v₀, List.isChain_singleton v₀⟩,
        ?_, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by simpa using hi
        subst this; exact A.v₀_mem
      · intro i hi _
        have : i = 0 := by simpa using hi
        subst this
        exact ⟨h₀, fun hi' ↦ by simp at hi'⟩
      · intro i hi hodd
        have : i = 0 := by simpa using hi
        subst this; simp at hodd
    | @p1_step P v _ hpar hfv hmov ih =>
      rcases ih with ⟨hplay, hmemR, heven, hodd⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
      have hσlast : A.σ P[P.length - 1] = some v := by
        simpa [f, hlast] using hfv
      have hc1 := A.c1 P[P.length - 1] (hmemR _ (by omega)) v hσlast
      refine ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hmemR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq
          simpa using hc1.2.1
      · intro i hi hipar
        have hilt : i < P.length := by simp at hi; omega
        rw [List.getElem_append_left hilt]
        refine ⟨(heven i hilt hipar).1, fun hi' ↦ ?_⟩
        by_cases hisucc : i + 1 < P.length
        · rw [List.getElem_append_left hisucc]
          exact (heven i hilt hipar).2 hisucc
        · have hieq : i = P.length - 1 := by simp at hi'; omega
          have hi1 : i + 1 = P.length := by omega
          have hget : (P ++ [v])[i + 1] = v := by simp [hi1]
          rw [hget]
          simpa [hieq] using hσlast
      · intro i hi hipar
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hodd i hilt hipar
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq
          simpa using hc1.2.2
    | @p2_step P v _ hpar hmov ih =>
      rcases ih with ⟨hplay, hmemR, heven, hodd⟩
      rcases isLegalMove_iff.mp hmov with ⟨hnotmem, last, hlast', hadj⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
      have hlast_eq : last = P[P.length - 1] := Option.some.inj (hlast'.symm.trans hlast)
      subst hlast_eq
      have hσlast : A.σ P[P.length - 1] = none := hodd (P.length - 1) (by omega) hpar
      have hc2 := A.c2 P[P.length - 1] (hmemR _ (by omega)) hσlast v hadj
      refine ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hmemR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc2.1
      · intro i hi hipar
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]
          refine ⟨(heven i hilt hipar).1, fun hi' ↦ ?_⟩
          have hisucc : i + 1 < P.length := by omega
          rw [List.getElem_append_left hisucc]
          exact (heven i hilt hipar).2 hisucc
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq
          refine ⟨by simpa using hc2.2, fun hi' ↦ ?_⟩
          simp at hi'
      · intro i hi hipar
        have hilt : i < P.length := by simp at hi; omega
        rw [List.getElem_append_left hilt]
        exact hodd i hilt hipar
  intro P hr hpar
  exact inv1_legal_step A (hinv P hr) hpar

/-- **Proposition 1, Part 2** (`\label{prop1}`, `main.tex:74-77`): if `(R, σ)` is an assignment
for `(G', v₀)` with `σ(v₀) = ⊥`, then Player 2 has a winning strategy in `𝒢(G', v₀)`. -/
theorem prop1_player2 (A : GraphAssignment G' v₀) (h₀ : A.σ v₀ = none) :
    Player2HasWinningStrategy G' v₀ := by
  let f : List V' → Option V' := fun P ↦ P.getLast?.bind A.σ
  refine player2HasWinningStrategy_of f ?_
  have hinv : ∀ P, Player2Reachable G' v₀ f P → Inv2 A P := by
    intro P hr
    induction hr with
    | base =>
      refine ⟨isGamePlay_iff.mpr ⟨rfl, List.nodup_singleton v₀, List.isChain_singleton v₀⟩,
        ?_, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by simpa using hi
        subst this; exact A.v₀_mem
      · intro i hi _
        have : i = 0 := by simpa using hi
        subst this; exact h₀
      · intro i hi hodd
        have : i = 0 := by simpa using hi
        subst this; simp at hodd
    | @p1_step P v _ hpar hmov ih =>
      rcases ih with ⟨hplay, hmemR, heven, hodd⟩
      rcases isLegalMove_iff.mp hmov with ⟨hnotmem, last, hlast', hadj⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
      have hlast_eq : last = P[P.length - 1] := Option.some.inj (hlast'.symm.trans hlast)
      subst hlast_eq
      have hσlast : A.σ P[P.length - 1] = none := heven (P.length - 1) (by omega) hpar
      have hc2 := A.c2 P[P.length - 1] (hmemR _ (by omega)) hσlast v hadj
      refine ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hmemR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc2.1
      · intro i hi hipar
        have hilt : i < P.length := by simp at hi; omega
        rw [List.getElem_append_left hilt]
        exact heven i hilt hipar
      · intro i hi hipar
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]
          refine ⟨(hodd i hilt hipar).1, fun hi' ↦ ?_⟩
          have hisucc : i + 1 < P.length := by omega
          rw [List.getElem_append_left hisucc]
          exact (hodd i hilt hipar).2 hisucc
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq
          refine ⟨by simpa using hc2.2, fun hi' ↦ ?_⟩
          simp at hi'
    | @p2_step P v _ hpar hfv hmov ih =>
      rcases ih with ⟨hplay, hmemR, heven, hodd⟩
      have hpos : 0 < P.length := hplay.length_pos
      have hlast : P.getLast? = some P[P.length - 1] := getLast?_eq_some_getElem hpos
      have hσlast : A.σ P[P.length - 1] = some v := by
        simpa [f, hlast] using hfv
      have hc1 := A.c1 P[P.length - 1] (hmemR _ (by omega)) v hσlast
      refine ⟨hplay.append_legal hmov, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact hmemR i hilt
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.2.1
      · intro i hi hipar
        by_cases hilt : i < P.length
        · rw [List.getElem_append_left hilt]; exact heven i hilt hipar
        · have hieq : i = P.length := by simp at hi; omega
          subst hieq; simpa using hc1.2.2
      · intro i hi hipar
        have hilt : i < P.length := by simp at hi; omega
        rw [List.getElem_append_left hilt]
        refine ⟨(hodd i hilt hipar).1, fun hi' ↦ ?_⟩
        by_cases hisucc : i + 1 < P.length
        · rw [List.getElem_append_left hisucc]
          exact (hodd i hilt hipar).2 hisucc
        · have hieq : i = P.length - 1 := by simp at hi'; omega
          have hi1 : i + 1 = P.length := by omega
          have hget : (P ++ [v])[i + 1] = v := by simp [hi1]
          rw [hget]
          simpa [hieq] using hσlast
  intro P hr hpar
  exact inv2_legal_step A (hinv P hr) hpar

/-- **Proposition 1** (`\label{prop1}`, `main.tex:74-79`): combined statement of both parts. -/
theorem prop1 (A : GraphAssignment G' v₀) :
    (A.σ v₀ ≠ none → Player1HasWinningStrategy G' v₀) ∧
    (A.σ v₀ = none → Player2HasWinningStrategy G' v₀) :=
  ⟨prop1_player1 A, prop1_player2 A⟩

end Proposition1

section Proposition2

variable {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}

/-- **Proposition 2, Part 1** (`\label{prop2}`, `main.tex:91-93`): given an assignment `(R, σ)`
for `(G', v₀)` with `σ(v₀) ≠ ⊥`, we obtain a matching `M` of `G` covering `V₁`. -/
theorem prop2_matching (hG : G.IsBipartiteWith V₁ V₂)
    (A : GraphAssignment (augGraph G V₁) .v₀) (h₀ : A.σ .v₀ ≠ none) :
    ∃ M : G.Subgraph, M.IsMatching ∧ V₁ ⊆ M.verts := by
  obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.mp h₀
  have hc1₀ := A.c1 .v₀ A.v₀_mem w₀ hw₀
  have hw₀_eq : w₀ = .v₁ := augGraph_adj_v₀_iff.mp hc1₀.1
  subst hw₀_eq
  have hv₁R : AugVertex.v₁ ∈ A.R := hc1₀.2.1
  have hσv₁ : A.σ .v₁ = none := hc1₀.2.2
  have hmatch : ∀ u ∈ V₁, ∃ u' ∈ V₂,
      A.σ (.orig u) = some (.orig u') ∧ G.Adj u u' ∧ AugVertex.orig u' ∈ A.R := by
    intro u hu
    have hadj1 : (augGraph G V₁).Adj .v₁ (.orig u) := (augGraph_adj_v₁_orig G V₁ u).mpr hu
    have hc2 := A.c2 .v₁ hv₁R hσv₁ (.orig u) hadj1
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hc2.2
    have hc1u := A.c1 (.orig u) hc2.1 w hw
    cases w with
    | v₀ => exact False.elim (A.c3_v₀ (.orig u) hw)
    | v₁ =>
      have hcontr : AugVertex.orig u = AugVertex.v₀ := A.c3_card .v₁ hv₁R hw hw₀
      cases hcontr
    | orig u' =>
      have hadju : G.Adj u u' := (augGraph_adj_orig_orig G V₁ u u').mp hc1u.1
      exact ⟨u', hG.mem_of_mem_adj hu hadju, hw, hadju, hc1u.2.1⟩
  let M : G.Subgraph :=
    { verts := V₁ ∪ {u' : V | ∃ u ∈ V₁, A.σ (.orig u) = some (.orig u')}
      Adj := fun x y ↦
        (x ∈ V₁ ∧ A.σ (.orig x) = some (.orig y)) ∨
        (y ∈ V₁ ∧ A.σ (.orig y) = some (.orig x))
      adj_sub := by
        rintro x y (⟨hx, hσ⟩ | ⟨hy, hσ⟩)
        · obtain ⟨u', _, hσ', hadj, _⟩ := hmatch x hx
          cases Option.some.inj (hσ.symm.trans hσ')
          exact hadj
        · obtain ⟨u', _, hσ', hadj, _⟩ := hmatch y hy
          cases Option.some.inj (hσ.symm.trans hσ')
          exact hadj.symm
      edge_vert := by
        rintro x y (⟨hx, _⟩ | ⟨hy, hσ⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨y, hy, hσ⟩
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  refine ⟨M, ?_, Set.subset_union_left⟩
  intro x hx
  rcases hx with hx₁ | ⟨u, hu₁, hσu⟩
  · obtain ⟨u', _, hσx, _, _⟩ := hmatch x hx₁
    refine ⟨u', Or.inl ⟨hx₁, hσx⟩, ?_⟩
    rintro y (⟨_, hσy⟩ | ⟨hy₁, hσy⟩)
    · have : AugVertex.orig y = AugVertex.orig u' := Option.some.inj (hσy.symm.trans hσx)
      exact AugVertex.orig.inj this
    · obtain ⟨u'', hu''₂, hσy', _, _⟩ := hmatch y hy₁
      have : AugVertex.orig x = AugVertex.orig u'' := Option.some.inj (hσy.symm.trans hσy')
      have hx₂ : x ∈ V₂ := AugVertex.orig.inj this ▸ hu''₂
      exact False.elim (Set.disjoint_left.mp hG.disjoint hx₁ hx₂)
  · obtain ⟨u', hu'₂, hσu', _, hR'⟩ := hmatch u hu₁
    have hxeq : x = u' := AugVertex.orig.inj (Option.some.inj (hσu.symm.trans hσu'))
    subst hxeq
    refine ⟨u, Or.inr ⟨hu₁, hσu⟩, ?_⟩
    rintro y (⟨hx₁, _⟩ | ⟨hy₁, hσy⟩)
    · exact False.elim (Set.disjoint_left.mp hG.disjoint hx₁ hu'₂)
    · have heq : AugVertex.orig y = AugVertex.orig u := A.c3_card (.orig x) hR' hσy hσu
      exact AugVertex.orig.inj heq

/-- **Proposition 2, Part 2** (`\label{prop2}`, `main.tex:91-94`): given an assignment `(R, σ)`
for `(G', v₀)` with `σ(v₀) = ⊥` on a finite bipartite graph `G`, there exists `S ⊆ V₁` such
that `|N_G(S)| < |S|`. -/
theorem prop2_obstruction [Finite V] (hG : G.IsBipartiteWith V₁ V₂)
    (A : GraphAssignment (augGraph G V₁) .v₀) (h₀ : A.σ .v₀ = none) :
    ∃ S : Set V, S ⊆ V₁ ∧ (graphNeighborSet G S).ncard < S.ncard := by
  classical
  have hc2₀ := A.c2 .v₀ A.v₀_mem h₀ .v₁ (augGraph_adj_v₀_v₁ G V₁)
  obtain ⟨w₁, hw₁⟩ := Option.ne_none_iff_exists'.mp hc2₀.2
  have hc1₁ := A.c1 .v₁ hc2₀.1 w₁ hw₁
  have hr_ex : ∃ r : V, w₁ = .orig r ∧ r ∈ V₁ := by
    cases w₁ with
    | v₀ => exact False.elim (A.c3_v₀ .v₁ hw₁)
    | v₁ => exact False.elim ((augGraph G V₁).loopless.irrefl _ hc1₁.1)
    | orig r => exact ⟨r, rfl, (augGraph_adj_v₁_orig G V₁ r).mp hc1₁.1⟩
  obtain ⟨r, rfl, hrV₁⟩ := hr_ex
  let S : Set V := {u : V | u ∈ V₁ ∧ AugVertex.orig u ∈ A.R ∧ A.σ (.orig u) = none}
  let T : Set V := graphNeighborSet G S
  have hSV₁ : S ⊆ V₁ := fun _ hu ↦ hu.1
  have hrS : r ∈ S := ⟨hrV₁, hc1₁.2.1, hc1₁.2.2⟩
  have hT_map : ∀ v ∈ T, ∃ u' ∈ S, u' ≠ r ∧ A.σ (.orig v) = some (.orig u') := by
    intro v hv
    obtain ⟨u, huS, hadj⟩ := (mem_graphNeighborSet_of_bipartite hG hSV₁).mp hv
    have hv₂ : v ∈ V₂ := hG.mem_of_mem_adj huS.1 hadj
    have hc2u := A.c2 (.orig u) huS.2.1 huS.2.2 (.orig v)
      ((augGraph_adj_orig_orig G V₁ u v).mpr hadj)
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hc2u.2
    have hc1v := A.c1 (.orig v) hc2u.1 w hw
    cases w with
    | v₀ => exact False.elim (A.c3_v₀ (.orig v) hw)
    | v₁ =>
      have hv₁ : v ∈ V₁ := (augGraph_adj_orig_v₁ G V₁ v).mp hc1v.1
      exact False.elim (Set.disjoint_left.mp hG.disjoint hv₁ hv₂)
    | orig u' =>
      have hadjv : G.Adj v u' := (augGraph_adj_orig_orig G V₁ v u').mp hc1v.1
      have hu'₁ : u' ∈ V₁ := hG.mem_of_mem_adj' hv₂ hadjv.symm
      have hu'S : u' ∈ S := ⟨hu'₁, hc1v.2.1, hc1v.2.2⟩
      have hne_r : u' ≠ r := by
        intro heq
        subst heq
        have hcontr : AugVertex.orig v = AugVertex.v₁ := A.c3_card (.orig u') hc1₁.2.1 hw hw₁
        cases hcontr
      exact ⟨u', hu'S, hne_r, hw⟩
  let φ : T → (S \ {r} : Set V) := fun v ↦
    ⟨(hT_map v.1 v.2).choose,
      (hT_map v.1 v.2).choose_spec.1,
      (hT_map v.1 v.2).choose_spec.2.1⟩
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hEq
    have hval : (hT_map v₁.1 v₁.2).choose = (hT_map v₂.1 v₂.2).choose :=
      Subtype.ext_iff.mp hEq
    have hσ₁ := (hT_map v₁.1 v₁.2).choose_spec.2.2
    have hσ₂ := (hT_map v₂.1 v₂.2).choose_spec.2.2
    have hR : AugVertex.orig (hT_map v₁.1 v₁.2).choose ∈ A.R :=
      (hT_map v₁.1 v₁.2).choose_spec.1.2.1
    rw [← hval] at hσ₂
    have heq : AugVertex.orig v₁.1 = AugVertex.orig v₂.1 := A.c3_card _ hR hσ₁ hσ₂
    exact Subtype.ext (AugVertex.orig.inj heq)
  have hle : T.ncard ≤ (S \ {r}).ncard := by
    have hTfin : T.Finite := Set.toFinite T
    have hSfin : (S \ {r}).Finite := Set.toFinite (S \ {r})
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have _ : Finite T := hTfin.to_subtype
    have _ : Finite (S \ {r} : Set V) := hSfin.to_subtype
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hlt : (S \ {r}).ncard < S.ncard :=
    Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hrS) (Set.toFinite S)
  exact ⟨S, hSV₁, lt_of_le_of_lt hle hlt⟩

/-- **Proposition 2** (`\label{prop2}`, `main.tex:91-96`): combined statement of both parts. -/
theorem prop2 [Finite V] (hG : G.IsBipartiteWith V₁ V₂)
    (A : GraphAssignment (augGraph G V₁) .v₀) :
    (A.σ .v₀ ≠ none → ∃ M : G.Subgraph, M.IsMatching ∧ V₁ ⊆ M.verts) ∧
    (A.σ .v₀ = none → ∃ S : Set V, S ⊆ V₁ ∧ (graphNeighborSet G S).ncard < S.ncard) :=
  ⟨prop2_matching hG A, prop2_obstruction hG A⟩

end Proposition2

end Papers.arxiv_2211_00711
