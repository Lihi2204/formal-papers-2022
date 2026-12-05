module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.SemiorderNetwork
public import Papers.arxiv_2207_06925.FacetAdjacency

/-!
# Semiorder Flow Polytopes: Corridors, Good Arcs, and Facet Adjacency

Formalization of the facet and adjacency characterizations in Section 9.3 of Jean-Paul Doignon and
Kota Saito, *Adjacencies on random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`),
establishing the repaired good-arc characterization (`pro_SO_good`) and facet non-adjacency
characterization (`prop_SO_facet_adj`) on $\mathcal{F}(\mathcal{D}_{SO}^C)$ for $|C| \ge 3$
together with explicit `Fin 3` counterexamples to the un-repaired source statements.

## Main declarations

- `Papers.«arxiv-2207.06925».IsBadSOArc`, `Papers.«arxiv-2207.06925».pro_SO_good`:
  corridor sizes (`1` or `2`), size-`2` corridor characterization (`X = C, Y = ∅`), good-arc
  characterization for `3 ≤ Fintype.card C`, and `Fin 3` counterexamples
  `pro_SO_good_{alpha,gamma,delta}_counterexample`.
- `Papers.«arxiv-2207.06925».IsNonAdjSOArcPair`, `Papers.«arxiv-2207.06925».prop_SO_facet_adj`:
  repaired facet non-adjacency characterization for `3 ≤ Fintype.card C`, with `Fin 3`
  counterexamples `pro_SO_facet_adj_{same,i,ii}_counterexample`.

## Source correspondence

- `pro_SO_good`: `IsBadSOArc`, `pro_SO_good`, `pro_SO_good_iff`.
- Semiorder facet non-adjacency proposition: `IsNonAdjSOArcPair`, `prop_SO_facet_adj`.

## Formalization notes

- For bad arcs (`|C| ≥ 3`), the source omits `|X| < |C| - 1` in `(α)`, allows arbitrary `X ⊆ C`
  in `(γ)`, and omits `Y ≠ ∅` in `(δ)` (`pro_SO_good_{alpha,gamma,delta}_counterexample`).
- For facet non-adjacency (`|C| ≥ 3`), the source omits `F_a ≠ F_b`, `Y ≠ ∅` in `(i)`, and
  `X ≠ C` in `(ii)` (`pro_SO_facet_adj_{same,i,ii}_counterexample`).
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Corridors, good arcs, and facet non-adjacency on $\mathcal{D}_{SO}^C$ -/

section SemiorderFacets

variable {C : Type*}

private lemma so_deg_one_one_iff [Fintype C] (hC : 3 ≤ Fintype.card C) (u : SONode C) :
    redInDeg (soDigraph C) (soSource C) (soSink C) u = 1 ∧
      redOutDeg (soDigraph C) (soSource C) (soSink C) u = 1 ↔ u.X = Finset.univ ∧ u.Y = ∅ := by
  constructor
  · rintro ⟨hin, hout⟩
    by_cases hxy : u.X = u.Y
    · rw [redInDeg_soDigraph_of_eq hxy] at hin; rw [redOutDeg_soDigraph_of_eq hxy] at hout
      have hcard : u.X.card = 1 := by rw [hxy, hin]
      have := Finset.card_le_univ u.X; omega
    · rw [redInDeg_soDigraph_of_ne hxy] at hin; rw [redOutDeg_soDigraph_of_ne hxy] at hout
      have := Finset.card_le_univ u.X
      exact ⟨Finset.eq_univ_of_card u.X (by omega), Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨hX, hY⟩
    have hxy : u.X ≠ u.Y := fun h ↦ by
      have hc := congrArg Finset.card h; rw [hX, hY, Finset.card_univ, Finset.card_empty] at hc
      omega
    rw [redInDeg_soDigraph_of_ne hxy, redOutDeg_soDigraph_of_ne hxy, hX, hY,
      Finset.card_univ, Finset.card_empty, Nat.sub_self]; exact ⟨rfl, rfl⟩

private lemma so_twoArc_corridor [Fintype C] (hC : 3 ≤ Fintype.card C)
    {u₁ u u₂ : SONode C} (a₁ a₂ : Arc (soDigraph C))
    (ha₁₁ : a₁.1.1 = u₁) (ha₁₂ : a₁.1.2 = u) (ha₂₁ : a₂.1.1 = u) (ha₂₂ : a₂.1.2 = u₂)
    (hu : u.X = Finset.univ ∧ u.Y = ∅)
    (hout1 : redOutDeg (soDigraph C) (soSource C) (soSink C) u₁ = 2)
    (hin2 : redInDeg (soDigraph C) (soSource C) (soSink C) u₂ = 2) :
    IsCorridorBetween (soDigraph C) (soSource C) (soSink C) u₁ u₂ {a₁, a₂} ∧
      corridorOf (soDigraph C) (soSource C) (soSink C) a₁ = {a₁, a₂} ∧
      corridorOf (soDigraph C) (soSource C) (soSink C) a₂ = {a₁, a₂} ∧
      IsGoodCorridor (soDigraph C) (soSource C) (soSink C) {a₁, a₂} := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hred := isReduced_soDigraph (C := C)
  have h1 : (soDigraph C).Adj u₁ u := ha₁₁ ▸ ha₁₂ ▸ a₁.2
  have h2 : (soDigraph C).Adj u u₂ := ha₂₁ ▸ ha₂₂ ▸ a₂.2
  let p : ArrowWalk (soDigraph C).AdjHom u₁ u₂ := ((ArrowWalk.nil u₁).cons ⟨h1⟩).cons ⟨h2⟩
  have hp_set : arcSetOfWalk p = {a₁, a₂} := by
    ext x; simp only [p, arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
    have e1 : (⟨(u₁, u), h1⟩ : Arc (soDigraph C)) = a₁ :=
      Subtype.ext (Prod.ext ha₁₁.symm ha₁₂.symm)
    have e2 : (⟨(u, u₂), h2⟩ : Arc (soDigraph C)) = a₂ :=
      Subtype.ext (Prod.ext ha₂₁.symm ha₂₂.symm)
    rw [e1, e2]; tauto
  have hlen : 0 < p.length := by
    dsimp only [p, ArrowWalk.length, ArrowWalk.cons]
    rw [@Quiver.Path.length_cons (SONode C) ⟨(soDigraph C).AdjHom⟩]; exact Nat.succ_pos _
  have hcorr : IsCorridorBetween (soDigraph C) (soSource C) (soSink C) u₁ u₂ {a₁, a₂} := by
    refine ⟨p, hlen, (soDigraph_isAcyclic C).isPath_arrowWalk p, hp_set.symm, fun x _ ↦ hred.2 x,
      ?_, Or.inr (by omega), Or.inl (by omega)⟩
    intro w hw hw1 hw2
    have hverts : w = u₁ ∨ w = u ∨ w = u₂ := by
      simpa [p, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append] using hw
    rcases hverts with rfl | hwu | rfl
    · exact absurd rfl hw1
    · rw [hwu]; exact (so_deg_one_one_iff hC u).mpr hu
    · exact absurd rfl hw2
  exact ⟨hcorr,
    corridorOf_eq_of_mem (soDigraph_isAcyclic C) ⟨u₁, u₂, hcorr⟩ (Set.mem_insert a₁ {a₂}),
    corridorOf_eq_of_mem (soDigraph_isAcyclic C) ⟨u₁, u₂, hcorr⟩
      (Set.mem_insert_of_mem a₁ (Set.mem_singleton a₂)),
    u₁, u₂, hcorr, by omega, by omega⟩

private lemma so_corridor_case_head [Fintype C] (hC : 3 ≤ Fintype.card C)
    (a : Arc (soDigraph C)) (h2 : a.1.2.X = Finset.univ ∧ a.1.2.Y = ∅) :
    ∃ (u₂ : SONode C) (a₂ : Arc (soDigraph C)),
      a₂.1.1 = a.1.2 ∧ a₂.1.2 = u₂ ∧ a ≠ a₂ ∧
      IsCorridorBetween (soDigraph C) (soSource C) (soSink C) a.1.1 u₂ {a, a₂} ∧
      corridorOf (soDigraph C) (soSource C) (soSink C) a = {a, a₂} ∧
      corridorInit (soDigraph C) (soSource C) (soSink C) a = a.1.1 ∧
      corridorTerm (soDigraph C) (soSource C) (soSink C) a = u₂ ∧
      IsGoodCorridor (soDigraph C) (soSource C) (soSink C) {a, a₂} ∧
      2 ≤ redOutDeg (soDigraph C) (soSource C) (soSink C) a.1.1 ∧
      2 ≤ redInDeg (soDigraph C) (soSource C) (soSink C) u₂ := by
  let u := a.1.2; let u₁ := a.1.1
  have hu_ne : u.X ≠ u.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [h2.1, h2.2, Finset.card_univ, Finset.card_empty] at hc
    omega
  obtain ⟨j, hj⟩ := exists_soIsFirst hu_ne
  let u₂ := soRemove u j; let a₂ : Arc (soDigraph C) := ⟨(u, u₂), Or.inr ⟨j, hj, rfl⟩⟩
  obtain ⟨i, hi, hu_eq⟩ : ∃ (i : C) (hi : i ∉ u₁.X), u = soAppend u₁ i hi := by
    rcases a.2 with ⟨i, hi, hi_eq⟩ | ⟨j', hj', hj_eq⟩
    · exact ⟨i, hi, hi_eq⟩
    · exfalso; have := congrArg (fun x : SONode C ↦ x.Y) hj_eq
      exact Finset.notMem_empty j' (h2.2 ▸ (this ▸ (mem_soRemove_Y u₁ hj'.1 j').mpr (Or.inl rfl)))
  have hu₁_Y : u₁.Y = ∅ := by
    have := congrArg (fun x : SONode C ↦ x.Y) hu_eq; rw [soAppend_Y] at this
    exact h2.2 ▸ this.symm
  have hu₁_Xcard : u₁.X.card + 1 = Fintype.card C := by
    have := congrArg (fun x : SONode C ↦ x.X.card) hu_eq
    rw [soAppend_X_card, h2.1, Finset.card_univ] at this; exact this.symm
  have hne_a : a ≠ a₂ := fun h ↦ by
    have hc := congrArg (fun x : Arc (soDigraph C) ↦ x.1.1.X.card) h
    change u₁.X.card = u.X.card at hc; rw [h2.1, Finset.card_univ] at hc; omega
  have hu₁_ne : u₁.X ≠ u₁.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [hu₁_Y, Finset.card_empty] at hc; omega
  have hu₁_out : redOutDeg (soDigraph C) (soSource C) (soSink C) u₁ = 2 := by
    rw [redOutDeg_soDigraph_of_ne hu₁_ne]; omega
  have hu₂_X : u₂.X = Finset.univ := by dsimp only [u₂]; rw [soRemove_X, h2.1]
  have hu₂_Ycard : u₂.Y.card = 1 := by
    dsimp only [u₂]; rw [soRemove_Y_card u hj.1 hj.2.1, h2.2, Finset.card_empty]
  have hu₂_ne : u₂.X ≠ u₂.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [hu₂_X, Finset.card_univ, hu₂_Ycard] at hc; omega
  have hu₂_in : redInDeg (soDigraph C) (soSource C) (soSink C) u₂ = 2 := by
    rw [redInDeg_soDigraph_of_ne hu₂_ne, hu₂_Ycard]
  obtain ⟨hcorr, hof, _, hgood⟩ :=
    so_twoArc_corridor hC a a₂ rfl rfl rfl rfl h2 hu₁_out hu₂_in
  have hend := isCorridorBetween_corridorInit_term (soDigraph_isAcyclic C) hcorr
    (Set.mem_insert a {a₂})
  exact ⟨u₂, a₂, rfl, rfl, hne_a, hcorr, hof, hend.1, hend.2, hgood, hu₁_out.ge, hu₂_in.ge⟩

private lemma so_corridor_case_tail [Fintype C] (hC : 3 ≤ Fintype.card C)
    (a : Arc (soDigraph C)) (h1 : a.1.1.X = Finset.univ ∧ a.1.1.Y = ∅) :
    ∃ (u₁ : SONode C) (a₁ : Arc (soDigraph C)),
      a₁.1.1 = u₁ ∧ a₁.1.2 = a.1.1 ∧ a₁ ≠ a ∧
      IsCorridorBetween (soDigraph C) (soSource C) (soSink C) u₁ a.1.2 {a₁, a} ∧
      corridorOf (soDigraph C) (soSource C) (soSink C) a = {a₁, a} ∧
      corridorInit (soDigraph C) (soSource C) (soSink C) a = u₁ ∧
      corridorTerm (soDigraph C) (soSource C) (soSink C) a = a.1.2 ∧
      IsGoodCorridor (soDigraph C) (soSource C) (soSink C) {a₁, a} ∧
      2 ≤ redOutDeg (soDigraph C) (soSource C) (soSink C) u₁ ∧
      2 ≤ redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 := by
  let u := a.1.1; let u₂ := a.1.2
  have hu_ne : u.X ≠ u.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [h1.1, h1.2, Finset.card_univ, Finset.card_empty] at hc
    omega
  obtain ⟨i, hi⟩ := exists_soIsLast hu_ne
  let u₁ := soPopLast u i
  let a₁ : Arc (soDigraph C) :=
    ⟨(u₁, u), Or.inl ⟨i, notMem_soPopLast_X u hi.1 hi.2.1, (soAppend_soPopLast u hi).symm⟩⟩
  have hu₁_Xcard : u₁.X.card + 1 = Fintype.card C := by
    have hc := soPopLast_X_card u hi.1 hi.2.1
    change u₁.X.card + 1 = u.X.card at hc; rw [h1.1, Finset.card_univ] at hc; exact hc
  have hne_a : a₁ ≠ a := fun h ↦ by
    have hc := congrArg (fun x : Arc (soDigraph C) ↦ x.1.1.X.card) h
    change u₁.X.card = u.X.card at hc; rw [h1.1, Finset.card_univ] at hc; omega
  obtain ⟨j, hj, hu₂_eq⟩ : ∃ j, soIsFirst u j ∧ u₂ = soRemove u j := by
    rcases a.2 with ⟨i', hi', _⟩ | ⟨j, hj, hj_eq⟩
    · exact absurd (h1.1 ▸ Finset.mem_univ i') hi'
    · exact ⟨j, hj, hj_eq⟩
  have hu₂_X : u₂.X = Finset.univ := by rw [hu₂_eq, soRemove_X, h1.1]
  have hu₂_Ycard : u₂.Y.card = 1 := by
    rw [hu₂_eq, soRemove_Y_card u hj.1 hj.2.1, h1.2, Finset.card_empty]
  have hu₂_ne : u₂.X ≠ u₂.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [hu₂_X, Finset.card_univ, hu₂_Ycard] at hc; omega
  have hu₂_in : redInDeg (soDigraph C) (soSource C) (soSink C) u₂ = 2 := by
    rw [redInDeg_soDigraph_of_ne hu₂_ne, hu₂_Ycard]
  have hu₁_Y : u₁.Y = ∅ := by dsimp only [u₁]; rw [soPopLast_Y, h1.2]
  have hu₁_ne : u₁.X ≠ u₁.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [hu₁_Y, Finset.card_empty] at hc; omega
  have hu₁_out : redOutDeg (soDigraph C) (soSource C) (soSink C) u₁ = 2 := by
    rw [redOutDeg_soDigraph_of_ne hu₁_ne]; omega
  obtain ⟨hcorr, _, hof, hgood⟩ := so_twoArc_corridor hC a₁ a rfl rfl rfl rfl h1 hu₁_out hu₂_in
  have hend := isCorridorBetween_corridorInit_term (soDigraph_isAcyclic C) hcorr
    (Set.mem_insert_of_mem a₁ (Set.mem_singleton a))
  exact ⟨u₁, a₁, rfl, rfl, hne_a, hcorr, hof, hend.1, hend.2, hgood, hu₁_out.ge, hu₂_in.ge⟩

private lemma so_corridor_case_single [Fintype C] (hC : 3 ≤ Fintype.card C)
    (a : Arc (soDigraph C))
    (h1 : ¬ (a.1.1.X = Finset.univ ∧ a.1.1.Y = ∅))
    (h2 : ¬ (a.1.2.X = Finset.univ ∧ a.1.2.Y = ∅)) :
    IsCorridorBetween (soDigraph C) (soSource C) (soSink C) a.1.1 a.1.2 {a} ∧
      corridorOf (soDigraph C) (soSource C) (soSink C) a = {a} ∧
      corridorInit (soDigraph C) (soSource C) (soSink C) a = a.1.1 ∧
      corridorTerm (soDigraph C) (soSource C) (soSink C) a = a.1.2 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hred := isReduced_soDigraph (C := C)
  have hnot1 := mt (so_deg_one_one_iff hC a.1.1).mp h1
  have hnot2 := mt (so_deg_one_one_iff hC a.1.2).mp h2
  push Not at hnot1 hnot2
  let p : ArrowWalk (soDigraph C).AdjHom a.1.1 a.1.2 := (ArrowWalk.nil a.1.1).cons ⟨a.2⟩
  have hp_set : arcSetOfWalk p = {a} := by
    ext x; simp only [p, arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
  have hlen : 0 < p.length := by
    dsimp only [p, ArrowWalk.length, ArrowWalk.cons]
    rw [@Quiver.Path.length_cons (SONode C) ⟨(soDigraph C).AdjHom⟩]; exact Nat.succ_pos _
  have hcorr : IsCorridorBetween (soDigraph C) (soSource C) (soSink C) a.1.1 a.1.2 {a} := by
    refine ⟨p, hlen, (soDigraph_isAcyclic C).isPath_arrowWalk p, hp_set.symm, fun x _ ↦ hred.2 x,
      ?_, by by_cases h : redInDeg (soDigraph C) (soSource C) (soSink C) a.1.1 = 1
             · exact Or.inr (hnot1 h)
             · exact Or.inl h,
          by by_cases h : redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 = 1
             · exact Or.inr (hnot2 h)
             · exact Or.inl h⟩
    intro w hw hw1 hw2
    have hverts : w = a.1.1 ∨ w = a.1.2 := by
      simpa [p, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append] using hw
    rcases hverts with rfl | rfl <;> contradiction
  have hof := corridorOf_eq_of_mem (soDigraph_isAcyclic C) ⟨a.1.1, a.1.2, hcorr⟩
    (Set.mem_singleton a)
  have hend := isCorridorBetween_corridorInit_term (soDigraph_isAcyclic C) hcorr
    (Set.mem_singleton a)
  exact ⟨hcorr, hof, hend.1, hend.2⟩

/-- Repaired predicate for the four classes of bad arcs `(α)`, `(β)`, `(γ)`, `(δ)` of
$\mathcal{D}_{SO}^C$. -/
def IsBadSOArc [Fintype C] (a : Arc (soDigraph C)) : Prop :=
  let u := a.1.1; let v := a.1.2
  (∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi ∧ u.Y = ∅ ∧ u.X.card < Fintype.card C - 1) ∨
  (∃ (i : C) (hi : i ∉ u.X), v = soAppend u i hi ∧ u.X = u.Y ∧ u.X.card = Fintype.card C - 1) ∨
  (∃ j : C, soIsFirst u j ∧ v = soRemove u j ∧ u.Y = ∅ ∧ u.X = {j}) ∨
  (∃ j : C, soIsFirst u j ∧ v = soRemove u j ∧ u.X = Finset.univ ∧ u.Y.Nonempty)

lemma isBadSOArc_def [Fintype C] (a : Arc (soDigraph C)) :
    IsBadSOArc a ↔
      (∃ (i : C) (hi : i ∉ a.1.1.X),
        a.1.2 = soAppend a.1.1 i hi ∧ a.1.1.Y = ∅ ∧ a.1.1.X.card < Fintype.card C - 1) ∨
      (∃ (i : C) (hi : i ∉ a.1.1.X),
        a.1.2 = soAppend a.1.1 i hi ∧ a.1.1.X = a.1.1.Y ∧
          a.1.1.X.card = Fintype.card C - 1) ∨
      (∃ j : C, soIsFirst a.1.1 j ∧ a.1.2 = soRemove a.1.1 j ∧
        a.1.1.Y = ∅ ∧ a.1.1.X = {j}) ∨
      (∃ j : C, soIsFirst a.1.1 j ∧ a.1.2 = soRemove a.1.1 j ∧
        a.1.1.X = Finset.univ ∧ a.1.1.Y.Nonempty) := Iff.rfl

/-- Characterization of corridors (`1` or `2` arcs, size-`2` corridors through `(C, ∅, L)`) and
good arcs of $\mathcal{D}_{SO}^C$ when `3 ≤ Fintype.card C`. -/
theorem pro_SO_good [Fintype C] (hC : 3 ≤ Fintype.card C) :
    (∀ K, IsCorridor (soDigraph C) (soSource C) (soSink C) K →
      (K.ncard = 1 ∨ K.ncard = 2) ∧
      (K.ncard = 2 → IsGoodCorridor (soDigraph C) (soSource C) (soSink C) K ∧
        ∃ u : SONode C, u.X = Finset.univ ∧ u.Y = ∅ ∧
          ∃ a₁ a₂ : Arc (soDigraph C), a₁.1.2 = u ∧ a₂.1.1 = u ∧ K = {a₁, a₂})) ∧
    (∀ u : SONode C, u.X = Finset.univ → u.Y = ∅ →
      ∃ K, IsCorridor (soDigraph C) (soSource C) (soSink C) K ∧ K.ncard = 2 ∧
        ∃ a₁ a₂ : Arc (soDigraph C), a₁.1.2 = u ∧ a₂.1.1 = u ∧ K = {a₁, a₂}) ∧
    (∀ a : Arc (soDigraph C),
      IsGoodArc (soDigraph C) (soSource C) (soSink C) a ↔ ¬ IsBadSOArc a) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hred := isReduced_soDigraph (C := C)
  have hgood_iff : ∀ a : Arc (soDigraph C),
      IsGoodArc (soDigraph C) (soSource C) (soSink C) a ↔ ¬ IsBadSOArc a := by
    intro a; rw [isGoodArc_iff (soDigraph_isAcyclic C) (hred.2 a)]
    by_cases h2 : a.1.2.X = Finset.univ ∧ a.1.2.Y = ∅
    · obtain ⟨_, _, _, _, _, _, _, hu₁, hu₂, _, hout2, hin2⟩ := so_corridor_case_head hC a h2
      have hnbad : ¬ IsBadSOArc a := by
        rintro (⟨i, hi, hi_eq, _, _⟩ | ⟨i, hi, hi_eq, hxy, _⟩ |
          ⟨j, hj, hj_eq, _, _⟩ | ⟨j, hj, hj_eq, _, ⟨y, hy⟩⟩)
        · have hc := congrArg (fun x : SONode C ↦ x.X.card) hi_eq
          rw [soAppend_X_card, h2.1, Finset.card_univ] at hc; omega
        · have hc := congrArg (fun x : SONode C ↦ x.Y) hi_eq; rw [soAppend_Y, h2.2] at hc
          have hcX := congrArg Finset.card (hxy.trans hc.symm)
          have hcx := congrArg (fun x : SONode C ↦ x.X.card) hi_eq
          rw [soAppend_X_card, h2.1, Finset.card_univ] at hcx; rw [Finset.card_empty] at hcX; omega
        · have hc := congrArg (fun x : SONode C ↦ x.Y) hj_eq
          exact Finset.notMem_empty j
            (h2.2 ▸ (hc ▸ (mem_soRemove_Y a.1.1 hj.1 j).mpr (Or.inl rfl)))
        · have hc := congrArg (fun x : SONode C ↦ x.Y) hj_eq
          exact Finset.notMem_empty y
            (h2.2 ▸ (hc ▸ (mem_soRemove_Y a.1.1 hj.1 y).mpr (Or.inr hy)))
      exact iff_of_true (by rw [hu₁, hu₂]; exact ⟨hout2, hin2⟩) hnbad
    · by_cases h1 : a.1.1.X = Finset.univ ∧ a.1.1.Y = ∅
      · obtain ⟨_, _, _, _, _, _, _, hu₁, hu₂, _, hout2, hin2⟩ := so_corridor_case_tail hC a h1
        have hnbad : ¬ IsBadSOArc a := by
          rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨j, _, _, _, hX⟩ | ⟨j, _, _, _, ⟨y, hy⟩⟩)
          · exact hi (h1.1 ▸ Finset.mem_univ i)
          · exact hi (h1.1 ▸ Finset.mem_univ i)
          · have hc := congrArg Finset.card hX
            rw [h1.1, Finset.card_univ, Finset.card_singleton] at hc; omega
          · exact Finset.notMem_empty y (h1.2 ▸ hy)
        exact iff_of_true (by rw [hu₁, hu₂]; exact ⟨hout2, hin2⟩) hnbad
      · obtain ⟨_, _, hinit, hterm⟩ := so_corridor_case_single hC a h1 h2
        rw [hinit, hterm, ← not_iff_not, not_not, not_and_or, Nat.not_le, Nat.not_le]
        have hpos := redArcs_deg_pos (hred.2 a)
        have hlt_iff : redOutDeg (soDigraph C) (soSource C) (soSink C) a.1.1 < 2 ∨
            redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 < 2 ↔
            redOutDeg (soDigraph C) (soSource C) (soSink C) a.1.1 = 1 ∨
              redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 = 1 := by
          have := hpos.1; have := hpos.2; omega
        rw [hlt_iff]
        rcases a.2 with ⟨i, hi, hi_eq⟩ | ⟨j, hj, hj_eq⟩
        · have hnot_rem : ∀ j', ¬ (soIsFirst a.1.1 j' ∧ a.1.2 = soRemove a.1.1 j') := by
            rintro j' ⟨_, heq⟩
            have hc := congrArg (fun x : SONode C ↦ x.X.card) (hi_eq.symm.trans heq)
            rw [soAppend_X_card, soRemove_X] at hc; omega
          have ha2_ne : a.1.2.X ≠ a.1.2.Y := fun hxy ↦ by
            have hiX : i ∈ a.1.2.X := hi_eq ▸ (mem_soAppend_X a.1.1 i hi i).mpr (Or.inl rfl)
            have hiY : i ∉ a.1.2.Y := by
              rw [hi_eq, soAppend_Y]; exact (hi <| a.1.1.sub ·)
            exact hiY (hxy ▸ hiX)
          have hin_eq : redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 = 1 ↔ a.1.1.Y = ∅ := by
            rw [redInDeg_soDigraph_of_ne ha2_ne, hi_eq, soAppend_Y, ← Finset.card_eq_zero]; omega
          have hout_eq : redOutDeg (soDigraph C) (soSource C) (soSink C) a.1.1 = 1 ↔
              a.1.1.X = a.1.1.Y ∧ a.1.1.X.card = Fintype.card C - 1 := by
            have hlt : a.1.1.X.card < Fintype.card C := by
              rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_univ _, fun h ↦ hi (h ▸ Finset.mem_univ i)⟩)
            by_cases hxy : a.1.1.X = a.1.1.Y
            · rw [redOutDeg_soDigraph_of_eq hxy]; simp only [hxy, true_and]; omega
            · rw [redOutDeg_soDigraph_of_ne hxy]
              exact ⟨fun h ↦ False.elim (by omega), fun ⟨h, _⟩ ↦ absurd h hxy⟩
          constructor
          · rintro (hout | hin)
            · obtain ⟨hxy, hcard⟩ := hout_eq.mp hout
              exact Or.inr (Or.inl ⟨i, hi, hi_eq, hxy, hcard⟩)
            · have hY := hin_eq.mp hin
              have hne_u : a.1.2.X ≠ Finset.univ := fun h ↦
                h2 ⟨h, by rw [hi_eq, soAppend_Y]; exact hY⟩
              have hcard_lt : a.1.2.X.card < Fintype.card C := by
                rw [← Finset.card_univ]
                exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
              have hc : a.1.2.X.card = a.1.1.X.card + 1 := by
                rw [hi_eq, soAppend_X_card]
              exact Or.inl ⟨i, hi, hi_eq, hY, by omega⟩
          · rintro (⟨_, _, _, hY, _⟩ | ⟨_, _, _, hxy, hcard⟩ |
              ⟨j', hj', heq, _⟩ | ⟨j', hj', heq, _⟩)
            · exact Or.inr (hin_eq.mpr hY)
            · exact Or.inl (hout_eq.mpr ⟨hxy, hcard⟩)
            · exact absurd ⟨hj', heq⟩ (hnot_rem j')
            · exact absurd ⟨hj', heq⟩ (hnot_rem j')
        · have hnot_app : ∀ (i' : C) (hi' : i' ∉ a.1.1.X), a.1.2 ≠ soAppend a.1.1 i' hi' := by
            intro i' hi' heq
            have hc := congrArg (fun x : SONode C ↦ x.X.card) (hj_eq.symm.trans heq)
            rw [soRemove_X, soAppend_X_card] at hc; omega
          have ha1_ne : a.1.1.X ≠ a.1.1.Y := fun h ↦ hj.2.1 (h ▸ hj.1)
          have hout_eq : redOutDeg (soDigraph C) (soSource C) (soSink C) a.1.1 = 1 ↔
              a.1.1.X = Finset.univ ∧ a.1.1.Y.Nonempty := by
            rw [redOutDeg_soDigraph_of_ne ha1_ne]; have := Finset.card_le_univ a.1.1.X
            constructor
            · intro h; have hX : a.1.1.X = Finset.univ := Finset.eq_univ_of_card _ (by omega)
              exact ⟨hX, Finset.nonempty_iff_ne_empty.mpr (fun hY ↦ h1 ⟨hX, hY⟩)⟩
            · rintro ⟨hX, _⟩; rw [hX, Finset.card_univ, Nat.sub_self]
          have hin_eq : redInDeg (soDigraph C) (soSource C) (soSink C) a.1.2 = 1 ↔
              a.1.1.Y = ∅ ∧ a.1.1.X = {j} := by
            by_cases hxy : a.1.2.X = a.1.2.Y
            · rw [redInDeg_soDigraph_of_eq hxy, hj_eq, soRemove_Y_card a.1.1 hj.1 hj.2.1]
              constructor
              · intro h; have hY : a.1.1.Y = ∅ := Finset.card_eq_zero.mp (by omega)
                have hX : a.1.1.X = {j} := by
                  have hxy' : a.1.1.X = (soRemove a.1.1 j).Y := by
                    rw [← hj_eq, ← hxy, hj_eq, soRemove_X]
                  ext x; rw [hxy', mem_soRemove_Y a.1.1 hj.1, hY]; simp
                exact ⟨hY, hX⟩
              · rintro ⟨hY, _⟩; rw [hY, Finset.card_empty]
            · rw [redInDeg_soDigraph_of_ne hxy, hj_eq, soRemove_Y_card a.1.1 hj.1 hj.2.1]
              refine ⟨fun h ↦ False.elim (by omega), fun ⟨hY, hX⟩ ↦ False.elim (hxy ?_)⟩
              ext x; rw [hj_eq, soRemove_X, mem_soRemove_Y a.1.1 hj.1, hX, hY]; simp
          constructor
          · rintro (hout | hin)
            · obtain ⟨hX, hYne⟩ := hout_eq.mp hout
              exact Or.inr (Or.inr (Or.inr ⟨j, hj, hj_eq, hX, hYne⟩))
            · obtain ⟨hY, hX⟩ := hin_eq.mp hin
              exact Or.inr (Or.inr (Or.inl ⟨j, hj, hj_eq, hY, hX⟩))
          · rintro (⟨i', hi', heq, _⟩ | ⟨i', hi', heq, _⟩ |
              ⟨j', hj', _, hY, hX⟩ | ⟨j', hj', _, hX, hYne⟩)
            · exact absurd heq (hnot_app i' hi')
            · exact absurd heq (hnot_app i' hi')
            · obtain rfl := soIsFirst_unique hj hj'; exact Or.inr (hin_eq.mpr ⟨hY, hX⟩)
            · exact Or.inl (hout_eq.mpr ⟨hX, hYne⟩)
  refine ⟨fun K ⟨u₁, uₘ, hK⟩ ↦ ?_, fun u hX hY ↦ ?_, hgood_iff⟩
  · obtain ⟨a, haK⟩ := hK.nonempty
    have hKeq := corridorOf_eq_of_mem (soDigraph_isAcyclic C) ⟨u₁, uₘ, hK⟩ haK
    by_cases h2 : a.1.2.X = Finset.univ ∧ a.1.2.Y = ∅
    · obtain ⟨_, a₂, ha₂_t, _, hne, _, hof, _, _, hgood, _⟩ := so_corridor_case_head hC a h2
      have hK_pair : K = {a, a₂} := hKeq.symm.trans hof
      refine ⟨Or.inr (by rw [hK_pair, Set.ncard_pair hne]),
        fun _ ↦ ⟨hK_pair ▸ hgood, a.1.2, h2.1, h2.2, a, a₂, rfl, ha₂_t, hK_pair⟩⟩
    · by_cases h1 : a.1.1.X = Finset.univ ∧ a.1.1.Y = ∅
      · obtain ⟨_, a₁, _, ha₁_h, hne, _, hof, _, _, hgood, _⟩ := so_corridor_case_tail hC a h1
        have hK_pair : K = {a₁, a} := hKeq.symm.trans hof
        refine ⟨Or.inr (by rw [hK_pair, Set.ncard_pair hne]),
          fun _ ↦ ⟨hK_pair ▸ hgood, a.1.1, h1.1, h1.2, a₁, a, ha₁_h, rfl, hK_pair⟩⟩
      · obtain ⟨_, hof, _⟩ := so_corridor_case_single hC a h1 h2
        have hK_sing : K = {a} := hKeq.symm.trans hof
        exact ⟨Or.inl (by rw [hK_sing, Set.ncard_singleton]),
          fun h ↦ by rw [hK_sing, Set.ncard_singleton] at h; omega⟩
  · have hxy : u.X ≠ u.Y := fun h ↦ by
      have hc : u.X.card = u.Y.card := congrArg Finset.card h
      rw [hX, hY, Finset.card_univ, Finset.card_empty] at hc; omega
    obtain ⟨j, hj⟩ := exists_soIsFirst hxy
    let a : Arc (soDigraph C) := ⟨(u, soRemove u j), Or.inr ⟨j, hj, rfl⟩⟩
    obtain ⟨u₁, a₁, _, ha₁_h, hne, hcorr, _, _, _, _⟩ := so_corridor_case_tail hC a ⟨hX, hY⟩
    exact ⟨{a₁, a}, ⟨u₁, a.1.2, hcorr⟩, Set.ncard_pair hne, a₁, a, ha₁_h, rfl, rfl⟩

/-- Good-arc characterization on $\mathcal{D}_{SO}^C$ when `3 ≤ Fintype.card C`. -/
theorem pro_SO_good_iff [Fintype C] (hC : 3 ≤ Fintype.card C) (a : Arc (soDigraph C)) :
    IsGoodArc (soDigraph C) (soSource C) (soSink C) a ↔ ¬ IsBadSOArc a := (pro_SO_good hC).2.2 a

/-! ### Explicit `Fin 3` counterexamples to un-repaired `pro_SO_good` -/

/-- Benchmark `Fin 3` node `({0, 1}, ∅, 0 < 1)`. -/
def fin3Node01 : SONode (Fin 3) :=
  ⟨{0, 1}, ∅, Finset.empty_subset _,
    fun a b ↦ (a ∈ ({0, 1} : Finset (Fin 3)) ∧ a = b) ∨ (a = 0 ∧ b = 1),
    fun _ _ h ↦ by
      rcases h with ⟨ha, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, Finset.notMem_empty _, ha, Finset.notMem_empty _⟩
      · simp,
    fin_pair_isLinear {0, 1} 0 1 (by decide) (fun x ↦ by fin_cases x <;> decide)⟩

/-- Benchmark `Fin 3` node `({0, 1, 2}, ∅, 0 < 1 < 2)`. -/
def fin3Node012 : SONode (Fin 3) := soAppend fin3Node01 2 (by decide)

lemma fin3Node01_isFirst0 : soIsFirst fin3Node01 0 :=
  ⟨by decide, Finset.notMem_empty 0, fun b hb _ ↦ by
    rcases (by simpa [fin3Node01] using hb : b = 0 ∨ b = 1) with rfl | rfl <;>
      simp [fin3Node01]⟩

lemma fin3Node012_isFirst0 : soIsFirst fin3Node012 0 := by
  refine ⟨(mem_soAppend_X fin3Node01 2 (by decide) 0).mpr (Or.inr (by decide)),
    Finset.notMem_empty 0, fun b _ _ ↦ ?_⟩
  dsimp only [fin3Node012]; rw [soAppend_rel_iff]
  fin_cases b
  · exact Or.inl (Or.inl ⟨by decide, rfl⟩)
  · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨⟨by decide, Finset.notMem_empty 0⟩, rfl⟩)

lemma fin3Node012_X : fin3Node012.X = Finset.univ := by
  ext x; dsimp only [fin3Node012]; rw [mem_soAppend_X]; fin_cases x <;> decide

private lemma fin3_good_and_facet {a : Arc (soDigraph (Fin 3))} (hnbad : ¬ IsBadSOArc a) :
    IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsPaperFacet (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a) :=
  have hg := (pro_SO_good_iff (C := Fin 3) (by decide) a).mpr hnbad
  ⟨hg, (prop_FDI (soDigraph_isAcyclic (Fin 3)) a).mpr ⟨isReduced_soDigraph.2 a, Or.inr hg⟩⟩

/-- Counterexample on `Fin 3` to omitting `|X| < |C| - 1` in `(α)` of the bad-arc
characterization. -/
theorem pro_SO_good_alpha_counterexample :
    let u := fin3Node01; let hi : (2 : Fin 3) ∉ u.X := by decide
    let a : Arc (soDigraph (Fin 3)) := ⟨(u, soAppend u 2 hi), Or.inl ⟨2, hi, rfl⟩⟩
    u.Y = ∅ ∧ u.X ⊂ Finset.univ ∧ u.X.card = Fintype.card (Fin 3) - 1 ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsPaperFacet (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a) := by
  intro u hi a
  have hnbad : ¬ IsBadSOArc a := by
    rintro (⟨_, _, _, _, hlt⟩ | ⟨_, _, _, hxy, _⟩ | ⟨_, _, hj, _⟩ | ⟨_, _, hj, _⟩)
    · change u.X.card < Fintype.card (Fin 3) - 1 at hlt
      have : u.X.card = 2 := by decide
      have : Fintype.card (Fin 3) = 3 := by decide
      omega
    · exact Finset.notMem_empty 0 (hxy ▸ (by decide : (0 : Fin 3) ∈ u.X))
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      rw [soAppend_X_card, soRemove_X] at hc; change u.X.card + 1 = u.X.card at hc; omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      rw [soAppend_X_card, soRemove_X] at hc; change u.X.card + 1 = u.X.card at hc; omega
  exact ⟨rfl, by decide, by decide, fin3_good_and_facet hnbad⟩

/-- Counterexample on `Fin 3` to allowing arbitrary `X ⊆ C` in `(γ)` of the bad-arc
characterization. -/
theorem pro_SO_good_gamma_counterexample :
    let u := fin3Node01
    let a : Arc (soDigraph (Fin 3)) := ⟨(u, soRemove u 0), Or.inr ⟨0, fin3Node01_isFirst0, rfl⟩⟩
    (0 : Fin 3) ∈ u.X ∧ u.Y = ∅ ∧ a.1.2 = soRemove u 0 ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsPaperFacet (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a) := by
  intro u a
  have hnbad : ¬ IsBadSOArc a := by
    rintro (⟨_, _, hi, _⟩ | ⟨_, _, hi, _⟩ | ⟨_, _, _, _, hX⟩ | ⟨_, _, _, hX, _⟩)
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hi
      rw [soRemove_X, soAppend_X_card] at hc; change u.X.card = u.X.card + 1 at hc; omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hi
      rw [soRemove_X, soAppend_X_card] at hc; change u.X.card = u.X.card + 1 at hc; omega
    · have hc := congrArg Finset.card hX; rw [Finset.card_singleton] at hc
      have : u.X.card = 2 := by decide
      change u.X.card = 1 at hc; omega
    · have hc := congrArg Finset.card hX; rw [Finset.card_univ] at hc
      have : u.X.card = 2 := by decide
      have : Fintype.card (Fin 3) = 3 := by decide
      change u.X.card = Fintype.card (Fin 3) at hc; omega
  exact ⟨by decide, rfl, rfl, fin3_good_and_facet hnbad⟩

/-- Counterexample on `Fin 3` to omitting `Y ≠ ∅` in `(δ)` of the bad-arc characterization. -/
theorem pro_SO_good_delta_counterexample :
    let u := fin3Node012
    let a : Arc (soDigraph (Fin 3)) := ⟨(u, soRemove u 0), Or.inr ⟨0, fin3Node012_isFirst0, rfl⟩⟩
    u.X = Finset.univ ∧ u.Y = ∅ ∧ (0 : Fin 3) ∉ u.Y ∧ a.1.2 = soRemove u 0 ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsPaperFacet (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a) := by
  intro u a
  have hnbad : ¬ IsBadSOArc a := by
    rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨_, _, _, _, hX⟩ | ⟨_, _, _, _, ⟨y, hy⟩⟩)
    · exact hi (fin3Node012_X ▸ Finset.mem_univ i)
    · exact hi (fin3Node012_X ▸ Finset.mem_univ i)
    · have hc := congrArg Finset.card hX; change u.X.card = ({_} : Finset (Fin 3)).card at hc
      rw [fin3Node012_X, Finset.card_univ, Finset.card_singleton] at hc; revert hc; decide
    · change y ∈ u.Y at hy; exact Finset.notMem_empty y hy
  exact ⟨fin3Node012_X, rfl, Finset.notMem_empty 0, rfl, fin3_good_and_facet hnbad⟩

/-! ### Facet non-adjacency on $\mathcal{F}(\mathcal{D}_{SO}^C)$ (`prop_SO_facet_adj`) -/

/-- Repaired non-adjacency condition for two distinct facets `F_a ≠ F_b` defined by good arcs `a`
and `b` of $\mathcal{D}_{SO}^C$. -/
def IsNonAdjSOArcPair [Fintype C] (a b : Arc (soDigraph C)) : Prop :=
  let s := soSource C; let t := soSink C; let n := Fintype.card C
  (corridorInit (soDigraph C) s t a = corridorInit (soDigraph C) s t b ∧
    let v := corridorInit (soDigraph C) s t a
    (v.X = v.Y ∧ v.X.card + 2 = n ∧ 4 ≤ n) ∨
    (v.X ≠ v.Y ∧ v.X.card = n - 1 ∧ v.Y.Nonempty)) ∨
  (corridorTerm (soDigraph C) s t a = corridorTerm (soDigraph C) s t b ∧
    let u := corridorTerm (soDigraph C) s t a
    (u.X = u.Y ∧ u.X.card = 2 ∧ 4 ≤ n) ∨
    (u.X ≠ u.Y ∧ u.Y.card = 1 ∧ u.X ≠ Finset.univ))

lemma isNonAdjSOArcPair_def [Fintype C] (a b : Arc (soDigraph C)) :
    IsNonAdjSOArcPair a b ↔
      (corridorInit (soDigraph C) (soSource C) (soSink C) a =
          corridorInit (soDigraph C) (soSource C) (soSink C) b ∧
        let v := corridorInit (soDigraph C) (soSource C) (soSink C) a
        (v.X = v.Y ∧ v.X.card + 2 = Fintype.card C ∧ 4 ≤ Fintype.card C) ∨
        (v.X ≠ v.Y ∧ v.X.card = Fintype.card C - 1 ∧ v.Y.Nonempty)) ∨
      (corridorTerm (soDigraph C) (soSource C) (soSink C) a =
          corridorTerm (soDigraph C) (soSource C) (soSink C) b ∧
        let u := corridorTerm (soDigraph C) (soSource C) (soSink C) a
        (u.X = u.Y ∧ u.X.card = 2 ∧ 4 ≤ Fintype.card C) ∨
        (u.X ≠ u.Y ∧ u.Y.card = 1 ∧ u.X ≠ Finset.univ)) := Iff.rfl

private lemma not_so_bridge_init [Fintype C] (hC : 3 ≤ Fintype.card C)
    {v : SONode C} (hout2 : redOutDeg (soDigraph C) (soSource C) (soSink C) v = 2)
    (hin1 : redInDeg (soDigraph C) (soSource C) (soSink C) v = 1)
    {e : Arc (soDigraph C)} (he_h : e.1.2 = v) :
    ¬ (2 ≤ redInDeg (soDigraph C) (soSource C) (soSink C)
        (corridorInit (soDigraph C) (soSource C) (soSink C) e)) := by
  have hred_in_le : ∀ w : SONode C, w.Y = ∅ →
      redInDeg (soDigraph C) (soSource C) (soSink C) w ≤ 1 := fun w hwY ↦ by
    by_cases hxy : w.X = w.Y
    · rw [redInDeg_soDigraph_of_eq hxy, hwY, Finset.card_empty]; omega
    · rw [redInDeg_soDigraph_of_ne hxy, hwY, Finset.card_empty]
  by_cases hxy : v.X = v.Y
  · rw [redOutDeg_soDigraph_of_eq hxy] at hout2; rw [redInDeg_soDigraph_of_eq hxy] at hin1
    have hcard_n : Fintype.card C = 3 := by
      have h1 : v.X.card = 1 := by rw [hxy, hin1]
      have := Finset.card_le_univ v.X; omega
    have hv_X1 : v.X.card = 1 := by rw [hxy, hin1]
    obtain ⟨j, hj, hv_eq⟩ : ∃ j, soIsFirst e.1.1 j ∧ v = soRemove e.1.1 j := by
      rcases e.2 with ⟨i, hi, hi_eq⟩ | ⟨j, hj, hj_eq⟩
      · exfalso; have heq := he_h.symm.trans hi_eq
        have hiX : i ∈ v.X := heq ▸ (mem_soAppend_X e.1.1 i hi i).mpr (Or.inl rfl)
        have hiY : i ∉ v.Y := by rw [heq, soAppend_Y]; exact (hi <| e.1.1.sub ·)
        exact hiY (hxy ▸ hiX)
      · exact ⟨j, hj, he_h.symm.trans hj_eq⟩
    have he1_X : e.1.1.X.card = 1 := by
      have := congrArg (fun x : SONode C ↦ x.X.card) hv_eq; rw [soRemove_X] at this; omega
    have he1_Y : e.1.1.Y = ∅ := by
      have hc := congrArg (fun x : SONode C ↦ x.Y.card) hv_eq
      rw [soRemove_Y_card e.1.1 hj.1 hj.2.1] at hc; exact Finset.card_eq_zero.mp (by omega)
    have hnot1 : ¬ (e.1.1.X = Finset.univ ∧ e.1.1.Y = ∅) := fun ⟨hX, _⟩ ↦ by
      have hc := congrArg Finset.card hX; rw [he1_X, Finset.card_univ, hcard_n] at hc; omega
    have hnot2 : ¬ (e.1.2.X = Finset.univ ∧ e.1.2.Y = ∅) := fun ⟨hX, _⟩ ↦ by
      have hc := congrArg Finset.card hX; rw [he_h, hv_X1, Finset.card_univ, hcard_n] at hc; omega
    rw [(so_corridor_case_single hC e hnot1 hnot2).2.2.1]
    have := hred_in_le e.1.1 he1_Y; omega
  · rw [redOutDeg_soDigraph_of_ne hxy] at hout2; rw [redInDeg_soDigraph_of_ne hxy] at hin1
    have hvY : v.Y = ∅ := Finset.card_eq_zero.mp (by omega)
    have hvX : v.X.card + 1 = Fintype.card C := by have := Finset.card_le_univ v.X; omega
    obtain ⟨i, hi, hv_eq⟩ : ∃ (i : C) (hi : i ∉ e.1.1.X), v = soAppend e.1.1 i hi := by
      rcases e.2 with ⟨i, hi, hi_eq⟩ | ⟨j, hj, hj_eq⟩
      · exact ⟨i, hi, he_h.symm.trans hi_eq⟩
      · exfalso; have := congrArg (fun x : SONode C ↦ x.Y) (he_h.symm.trans hj_eq)
        exact Finset.notMem_empty j (hvY ▸ (this ▸ (mem_soRemove_Y e.1.1 hj.1 j).mpr (Or.inl rfl)))
    have he1_Y : e.1.1.Y = ∅ := by
      have := congrArg (fun x : SONode C ↦ x.Y) hv_eq; rw [soAppend_Y] at this
      exact hvY ▸ this.symm
    have he1_X : e.1.1.X.card + 2 = Fintype.card C := by
      have := congrArg (fun x : SONode C ↦ x.X.card) hv_eq; rw [soAppend_X_card] at this; omega
    have hnot1 : ¬ (e.1.1.X = Finset.univ ∧ e.1.1.Y = ∅) := fun ⟨hX, _⟩ ↦ by
      have hc := congrArg Finset.card hX; rw [Finset.card_univ] at hc; omega
    have hnot2 : ¬ (e.1.2.X = Finset.univ ∧ e.1.2.Y = ∅) := fun ⟨hX, _⟩ ↦ by
      have hc := congrArg Finset.card hX; rw [he_h, Finset.card_univ] at hc; omega
    rw [(so_corridor_case_single hC e hnot1 hnot2).2.2.1]
    have := hred_in_le e.1.1 he1_Y; omega

private lemma not_so_bridge_term [Fintype C] (hC : 3 ≤ Fintype.card C)
    {u : SONode C} (hin2 : redInDeg (soDigraph C) (soSource C) (soSink C) u = 2)
    (hout1 : redOutDeg (soDigraph C) (soSource C) (soSink C) u = 1)
    {e : Arc (soDigraph C)} (he_t : e.1.1 = u) :
    ¬ (2 ≤ redOutDeg (soDigraph C) (soSource C) (soSink C)
        (corridorTerm (soDigraph C) (soSource C) (soSink C) e)) := by
  have hred_out_le : ∀ w : SONode C, w.X = Finset.univ →
      redOutDeg (soDigraph C) (soSource C) (soSink C) w ≤ 1 := fun w hwX ↦ by
    by_cases hxy : w.X = w.Y
    · rw [redOutDeg_soDigraph_of_eq hxy, hwX, Finset.card_univ, Nat.sub_self]; omega
    · rw [redOutDeg_soDigraph_of_ne hxy, hwX, Finset.card_univ, Nat.sub_self]
  by_cases hxy : u.X = u.Y
  · rw [redInDeg_soDigraph_of_eq hxy] at hin2; rw [redOutDeg_soDigraph_of_eq hxy] at hout1
    have hcard_n : Fintype.card C = 3 := by
      have := Finset.card_le_univ u.X; have : u.X.card = 2 := by rw [hxy, hin2]
      omega
    have hu_X2 : u.X.card = 2 := by rw [hxy, hin2]
    obtain ⟨i, hi, he2_eq⟩ : ∃ (i : C) (hi : i ∉ u.X), e.1.2 = soAppend u i hi := by
      rcases e.2 with ⟨i, hi, hi_eq⟩ | ⟨j, hj, _⟩
      · exact ⟨i, he_t ▸ hi, he_t ▸ hi_eq⟩
      · exfalso; exact hj.2.1 ((he_t ▸ hxy) ▸ hj.1)
    have he2_X : e.1.2.X = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [he2_eq, soAppend_X_card, hu_X2, hcard_n]
    have he2_Ycard : e.1.2.Y.card = 2 := by rw [he2_eq, soAppend_Y, hin2]
    have hnot1 : ¬ (e.1.1.X = Finset.univ ∧ e.1.1.Y = ∅) := fun ⟨hX, _⟩ ↦ by
      have hc := congrArg Finset.card hX; rw [he_t, hu_X2, Finset.card_univ, hcard_n] at hc; omega
    have hnot2 : ¬ (e.1.2.X = Finset.univ ∧ e.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
      rw [hY, Finset.card_empty] at he2_Ycard; omega
    rw [(so_corridor_case_single hC e hnot1 hnot2).2.2.2]
    have := hred_out_le e.1.2 he2_X; omega
  · rw [redInDeg_soDigraph_of_ne hxy] at hin2; rw [redOutDeg_soDigraph_of_ne hxy] at hout1
    have huYcard : u.Y.card = 1 := by omega
    have huX : u.X = Finset.univ := by
      have := Finset.card_le_univ u.X; exact Finset.eq_univ_of_card u.X (by omega)
    obtain ⟨j, hj, he2_eq⟩ : ∃ j, soIsFirst u j ∧ e.1.2 = soRemove u j := by
      rcases e.2 with ⟨i, hi, _⟩ | ⟨j, hj, hj_eq⟩
      · exact absurd ((he_t ▸ huX) ▸ Finset.mem_univ i) hi
      · exact ⟨j, he_t ▸ hj, he_t ▸ hj_eq⟩
    have he2_X : e.1.2.X = Finset.univ := by rw [he2_eq, soRemove_X, huX]
    have he2_Ycard : e.1.2.Y.card = 2 := by rw [he2_eq, soRemove_Y_card u hj.1 hj.2.1, huYcard]
    have hnot1 : ¬ (e.1.1.X = Finset.univ ∧ e.1.1.Y = ∅) := fun ⟨_, hY⟩ ↦ by
      rw [he_t] at hY; rw [hY, Finset.card_empty] at huYcard; omega
    have hnot2 : ¬ (e.1.2.X = Finset.univ ∧ e.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
      rw [hY, Finset.card_empty] at he2_Ycard; omega
    rw [(so_corridor_case_single hC e hnot1 hnot2).2.2.2]
    have := hred_out_le e.1.2 he2_X; omega

private lemma so_init_deg_iff [Fintype C] (hC : 3 ≤ Fintype.card C) (v : SONode C) :
    (redOutDeg (soDigraph C) (soSource C) (soSink C) v = 2 ∧
        2 ≤ redInDeg (soDigraph C) (soSource C) (soSink C) v) ↔
      ((v.X = v.Y ∧ v.X.card + 2 = Fintype.card C ∧ 4 ≤ Fintype.card C) ∨
        (v.X ≠ v.Y ∧ v.X.card = Fintype.card C - 1 ∧ v.Y.Nonempty)) := by
  by_cases hxy : v.X = v.Y
  · rw [redOutDeg_soDigraph_of_eq hxy, redInDeg_soDigraph_of_eq hxy]
    have := Finset.card_le_univ v.X; have hvX : v.X.card = v.Y.card := congrArg Finset.card hxy
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨hxy, by omega, by omega⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, hadd, h4⟩ | ⟨hne, _⟩
    · exact ⟨by omega, by omega⟩
    · exact absurd hxy hne
  · rw [redOutDeg_soDigraph_of_ne hxy, redInDeg_soDigraph_of_ne hxy]
    have := Finset.card_le_univ v.X
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨hxy, by omega, Finset.card_pos.mp (by omega)⟩, fun h ↦ ?_⟩
    rcases h with ⟨heq, _⟩ | ⟨_, hsub, hYne⟩
    · exact absurd heq hxy
    · have := Finset.card_pos.mpr hYne; exact ⟨by omega, by omega⟩

private lemma so_term_deg_iff [Fintype C] (hC : 3 ≤ Fintype.card C) (u : SONode C) :
    (redInDeg (soDigraph C) (soSource C) (soSink C) u = 2 ∧
        2 ≤ redOutDeg (soDigraph C) (soSource C) (soSink C) u) ↔
      ((u.X = u.Y ∧ u.X.card = 2 ∧ 4 ≤ Fintype.card C) ∨
        (u.X ≠ u.Y ∧ u.Y.card = 1 ∧ u.X ≠ Finset.univ)) := by
  by_cases hxy : u.X = u.Y
  · rw [redInDeg_soDigraph_of_eq hxy, redOutDeg_soDigraph_of_eq hxy]
    have := Finset.card_le_univ u.X; have huX : u.X.card = u.Y.card := congrArg Finset.card hxy
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨hxy, by omega, by omega⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, h2, h4⟩ | ⟨hne, _⟩
    · exact ⟨by omega, by omega⟩
    · exact absurd hxy hne
  · rw [redInDeg_soDigraph_of_ne hxy, redOutDeg_soDigraph_of_ne hxy]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨hxy, by omega, fun h ↦ by
        rw [h, Finset.card_univ, Nat.sub_self] at h2; omega⟩, fun h ↦ ?_⟩
    rcases h with ⟨heq, _⟩ | ⟨_, h1, hne_u⟩
    · exact absurd heq hxy
    · have hlt : u.X.card < Fintype.card C := by
        rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
      exact ⟨by omega, by omega⟩

/-- Characterization of non-adjacency for distinct good-arc facets of
$\mathcal{F}(\mathcal{D}_{SO}^C)$ when `3 ≤ Fintype.card C`. -/
theorem prop_SO_facet_adj [Fintype C] (hC : 3 ≤ Fintype.card C)
    {a b : Arc (soDigraph C)}
    (ha : IsGoodArc (soDigraph C) (soSource C) (soSink C) a)
    (hb : IsGoodArc (soDigraph C) (soSource C) (soSink C) b)
    (hne : arcZeroFace (soDigraph C) (soSource C) (soSink C) a ≠
      arcZeroFace (soDigraph C) (soSource C) (soSink C) b) :
    ¬ IsAdjacentFacets (flowPolytope (soDigraph C) (soSource C) (soSink C))
        (arcZeroFace (soDigraph C) (soSource C) (soSink C) a)
        (arcZeroFace (soDigraph C) (soSource C) (soSink C) b) ↔ IsNonAdjSOArcPair a b := by
  rw [pro_non_adjacency_of_facets (soDigraph_isAcyclic C) ha hb hne, isNonAdjFacetPair_def,
    isNonAdjSOArcPair_def]
  constructor
  · rintro (⟨hinit, hout2, hcase⟩ | ⟨hterm, hin2, hcase⟩)
    · have hin2 : 2 ≤ redInDeg (soDigraph C) (soSource C) (soSink C)
          (corridorInit (soDigraph C) (soSource C) (soSink C) a) := by
        rcases hcase with h2 | ⟨e, _, he_h, hin1, he2, _⟩
        · exact h2
        · exact absurd he2 (not_so_bridge_init hC hout2 hin1 he_h)
      exact Or.inl ⟨hinit, (so_init_deg_iff hC _).mp ⟨hout2, hin2⟩⟩
    · have hout2 : 2 ≤ redOutDeg (soDigraph C) (soSource C) (soSink C)
          (corridorTerm (soDigraph C) (soSource C) (soSink C) a) := by
        rcases hcase with h2 | ⟨e, _, he_t, hout1, he2, _⟩
        · exact h2
        · exact absurd he2 (not_so_bridge_term hC hin2 hout1 he_t)
      exact Or.inr ⟨hterm, (so_term_deg_iff hC _).mp ⟨hin2, hout2⟩⟩
  · rintro (⟨hinit, hcase⟩ | ⟨hterm, hcase⟩)
    · obtain ⟨hout2, hin2⟩ := (so_init_deg_iff hC _).mpr hcase
      exact Or.inl ⟨hinit, hout2, Or.inl hin2⟩
    · obtain ⟨hin2, hout2⟩ := (so_term_deg_iff hC _).mpr hcase
      exact Or.inr ⟨hterm, hin2, Or.inl hout2⟩

/-! ### Explicit `Fin 3` counterexamples to un-repaired `prop_SO_facet_adj` -/

private lemma fin3_ne_facets_of_ne_corridor {a b : Arc (soDigraph (Fin 3))}
    (ha : IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
    (hb : IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b)
    (hne : corridorOf (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
      corridorOf (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) :
    arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b :=
  mt (lem_AequalB (soDigraph_isAcyclic (Fin 3)) (isReduced_soDigraph.2 a) (isReduced_soDigraph.2 b)
    ((prop_FDI (soDigraph_isAcyclic (Fin 3)) a).mpr ⟨isReduced_soDigraph.2 a, Or.inr ha⟩)
    ((prop_FDI (soDigraph_isAcyclic (Fin 3)) b).mpr ⟨isReduced_soDigraph.2 b, Or.inr hb⟩)).mp hne

private lemma fin3_adj_of_not_nonAdjPair {a b : Arc (soDigraph (Fin 3))}
    (ha : IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
    (hb : IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b)
    (hne : arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b)
    (hnot : ¬ IsNonAdjSOArcPair a b) :
    IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
      (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
      (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) := by
  by_contra hnadj
  exact hnot ((prop_SO_facet_adj (by decide : 3 ≤ Fintype.card (Fin 3)) ha hb hne).mp hnadj)

/-- Counterexample on `Fin 3` showing `F_a ≠ F_b` is required for facet non-adjacency. -/
theorem pro_SO_facet_adj_same_counterexample :
    let u₀ := fin3Node01; let u₁ := fin3Node012
    let a : Arc (soDigraph (Fin 3)) := ⟨(u₀, u₁), Or.inl ⟨2, by decide, rfl⟩⟩
    let b : Arc (soDigraph (Fin 3)) := ⟨(u₁, soRemove u₁ 0), Or.inr ⟨0, fin3Node012_isFirst0, rfl⟩⟩
    a ≠ b ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a =
        arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      ¬ IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
          (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
          (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) ∧
      ¬ IsNonAdjSOArcPair a b := by
  intro u₀ u₁ a b
  have hga := pro_SO_good_alpha_counterexample.2.2.2.1
  have hgb := pro_SO_good_delta_counterexample.2.2.2.2.1
  obtain ⟨u₂, a₂, ha₂_t, ha₂_h, hne_a2, _, hof_a, hinit_a, hterm_a, _⟩ :=
    so_corridor_case_head (by decide : 3 ≤ Fintype.card (Fin 3)) a ⟨fin3Node012_X, rfl⟩
  have ha₂_eq : a₂ = b := by
    rcases a₂.2 with ⟨i', hi', _⟩ | ⟨j', hj', hj_eq⟩
    · exact absurd (ha₂_t ▸ fin3Node012_X ▸ Finset.mem_univ i') hi'
    · have hj0 : j' = 0 := soIsFirst_unique (by rwa [ha₂_t] at hj') fin3Node012_isFirst0
      subst hj0; exact Subtype.ext (Prod.ext ha₂_t (hj_eq.trans (by rw [ha₂_t])))
  have hcorr_eq : corridorOf (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a =
      corridorOf (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b := by
    rw [corridorOf_eq_iff (soDigraph_isAcyclic (Fin 3))
      (isReduced_soDigraph.2 a) (isReduced_soDigraph.2 b), hof_a, ← ha₂_eq]
    exact Set.mem_insert_of_mem a (Set.mem_singleton a₂)
  have hFeq : arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a =
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b :=
    (lem_AequalB (soDigraph_isAcyclic (Fin 3)) (isReduced_soDigraph.2 a) (isReduced_soDigraph.2 b)
      ((prop_FDI (soDigraph_isAcyclic (Fin 3)) a).mpr ⟨isReduced_soDigraph.2 a, Or.inr hga⟩)
      ((prop_FDI (soDigraph_isAcyclic (Fin 3)) b).mpr ⟨isReduced_soDigraph.2 b, Or.inr hgb⟩)).mpr
      hcorr_eq
  have hnotPair : ¬ IsNonAdjSOArcPair a b := by
    rw [isNonAdjSOArcPair_def]; rintro (⟨_, hcase⟩ | ⟨_, hcase⟩)
    · rw [hinit_a] at hcase
      rcases hcase with ⟨_, _, h4⟩ | ⟨_, _, ⟨y, hy⟩⟩
      · revert h4; decide
      · exact Finset.notMem_empty y hy
    · rw [hterm_a] at hcase
      rcases hcase with ⟨_, _, h4⟩ | ⟨_, _, hne_u⟩
      · revert h4; decide
      · apply hne_u; rcases a₂.2 with ⟨i', hi', _⟩ | ⟨_, _, hj_eq⟩
        · exact absurd (ha₂_t ▸ fin3Node012_X ▸ Finset.mem_univ i') hi'
        · rw [← ha₂_h, hj_eq, soRemove_X, ha₂_t, fin3Node012_X]
  exact ⟨ha₂_eq ▸ hne_a2, hga, hgb, hFeq, fun h ↦ h.2.2.1 hFeq, hnotPair⟩

/-- Counterexample on `Fin 3` showing `Y ≠ ∅` is required in subcase `(i)` of facet
non-adjacency. -/
theorem pro_SO_facet_adj_i_counterexample :
    let v := fin3Node01; let hi : (2 : Fin 3) ∉ v.X := by decide
    let a : Arc (soDigraph (Fin 3)) := ⟨(v, soAppend v 2 hi), Or.inl ⟨2, hi, rfl⟩⟩
    let b : Arc (soDigraph (Fin 3)) := ⟨(v, soRemove v 0), Or.inr ⟨0, fin3Node01_isFirst0, rfl⟩⟩
    IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
        arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      corridorInit (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a = v ∧
      corridorInit (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b = v ∧
      v.X.card = Fintype.card (Fin 3) - 1 ∧ v.X ≠ v.Y ∧ v.Y = ∅ ∧
      IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) := by
  intro v hi a b
  have hga := pro_SO_good_alpha_counterexample.2.2.2.1
  have hgb := pro_SO_good_gamma_counterexample.2.2.2.1
  obtain ⟨u₂, a₂, ha₂_t, ha₂_h, _, _, hof_a, hinit_a, hterm_a, _⟩ :=
    so_corridor_case_head (by decide : 3 ≤ Fintype.card (Fin 3)) a ⟨fin3Node012_X, rfl⟩
  have hb1 : ¬ (b.1.1.X = Finset.univ ∧ b.1.1.Y = ∅) := fun ⟨hX, _⟩ ↦ by
    have hc := congrArg Finset.card hX; rw [Finset.card_univ] at hc
    have : v.X.card = 2 := by decide
    change v.X.card = 3 at hc; omega
  have hb2 : ¬ (b.1.2.X = Finset.univ ∧ b.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
    have h0 : (0 : Fin 3) ∈ b.1.2.Y := (mem_soRemove_Y v fin3Node01_isFirst0.1 0).mpr (Or.inl rfl)
    exact Finset.notMem_empty 0 (hY ▸ h0)
  obtain ⟨_, hof_b, hinit_b, hterm_b⟩ :=
    so_corridor_case_single (by decide : 3 ≤ Fintype.card (Fin 3)) b hb1 hb2
  have hne := fin3_ne_facets_of_ne_corridor hga hgb fun h ↦ by
    have ha_in : a ∈ ({b} : Set (Arc (soDigraph (Fin 3)))) := by
      rw [← hof_b, ← h, hof_a]; exact Set.mem_insert a {a₂}
    have hc := congrArg (fun x : Arc (soDigraph (Fin 3)) ↦ x.1.2.X.card)
      (Set.mem_singleton_iff.mp ha_in)
    change (soAppend v 2 hi).X.card = (soRemove v 0).X.card at hc
    rw [soAppend_X_card, soRemove_X] at hc; omega
  have hnotPair : ¬ IsNonAdjSOArcPair a b := by
    rw [isNonAdjSOArcPair_def]; rintro (⟨_, hcase⟩ | ⟨hterm_eq, _⟩)
    · rw [hinit_a] at hcase
      rcases hcase with ⟨_, _, h4⟩ | ⟨_, _, ⟨y, hy⟩⟩
      · revert h4; decide
      · exact Finset.notMem_empty y hy
    · rw [hterm_a, hterm_b] at hterm_eq
      have hcard := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hterm_eq
      have hu2X : u₂.X = Finset.univ := by
        rcases a₂.2 with ⟨i', hi', _⟩ | ⟨_, _, hj_eq⟩
        · exact absurd (ha₂_t ▸ fin3Node012_X ▸ Finset.mem_univ i') hi'
        · rw [← ha₂_h, hj_eq, soRemove_X, ha₂_t]; exact fin3Node012_X
      have hbX : b.1.2.X.card = 2 := by change (soRemove v 0).X.card = 2; rw [soRemove_X]; decide
      rw [hu2X, Finset.card_univ, hbX] at hcard; revert hcard; decide
  exact ⟨hga, hgb, hne, hinit_a, hinit_b, by decide,
    fun h ↦ Finset.notMem_empty 0 (h ▸ (by decide : (0 : Fin 3) ∈ v.X)), rfl,
    fin3_adj_of_not_nonAdjPair hga hgb hne hnotPair⟩

/-- Last element of `(fin3Node012 \ {0})` is `2`. -/
lemma fin3NodeU_isLast2 : soIsLast (soRemove fin3Node012 0) 2 := by
  let u₁ := fin3Node012; let u := soRemove u₁ 0
  have h2X : (2 : Fin 3) ∈ u.X := by rw [soRemove_X, fin3Node012_X]; exact Finset.mem_univ 2
  have h2Y : (2 : Fin 3) ∉ u.Y := fun h ↦ by
    rcases (mem_soRemove_Y u₁ (fin3Node012_X ▸ Finset.mem_univ 0) 2).mp h with h20 | h20
    · exact (by decide : (2 : Fin 3) ≠ 0) h20
    · exact Finset.notMem_empty 2 h20
  refine ⟨h2X, h2Y, fun a haX haY ↦ ?_⟩
  have h2_last := soIsLast_soAppend fin3Node01 2 (by decide)
  have haY' : a ∉ u₁.Y := fun h ↦
    haY ((mem_soRemove_Y u₁ (fin3Node012_X ▸ Finset.mem_univ 0) a).mpr (Or.inr h))
  have ha0 : a ≠ 0 := fun h ↦
    haY (h ▸ (mem_soRemove_Y u₁ (fin3Node012_X ▸ Finset.mem_univ 0) 0).mpr (Or.inl rfl))
  exact ⟨h2_last.2.2 a (by rw [soRemove_X] at haX; exact haX) haY', ha0, by decide⟩

/-- Counterexample on `Fin 3` showing `X ≠ C` is required in subcase `(ii)` of facet
non-adjacency. -/
theorem pro_SO_facet_adj_ii_counterexample :
    let u₁ := fin3Node012; let u := soRemove u₁ 0; let hi2 := fin3NodeU_isLast2
    let a : Arc (soDigraph (Fin 3)) := ⟨(u₁, u), Or.inr ⟨0, fin3Node012_isFirst0, rfl⟩⟩
    let b : Arc (soDigraph (Fin 3)) :=
      ⟨(soPopLast u 2, u), Or.inl ⟨2, notMem_soPopLast_X u hi2.1 hi2.2.1,
        (soAppend_soPopLast u hi2).symm⟩⟩
    IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
        arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      corridorTerm (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a = u ∧
      corridorTerm (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b = u ∧
      u.Y.card = 1 ∧ u.X ≠ u.Y ∧ u.X = Finset.univ ∧
      IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) := by
  intro u₁ u hi2 a b
  have hga := pro_SO_good_delta_counterexample.2.2.2.2.1
  have huX : u.X = Finset.univ := by rw [soRemove_X, fin3Node012_X]
  have huYcard : u.Y.card = 1 := by
    rw [soRemove_Y_card u₁ fin3Node012_isFirst0.1 fin3Node012_isFirst0.2.1]; rfl
  have hu_ne : u.X ≠ u.Y := fun h ↦ by
    have hc := congrArg Finset.card h; rw [huX, Finset.card_univ, huYcard] at hc; revert hc; decide
  have hb1 : ¬ (b.1.1.X = Finset.univ ∧ b.1.1.Y = ∅) := fun ⟨hX, _⟩ ↦ by
    have hc := congrArg Finset.card hX; have hpop := soPopLast_X_card u hi2.1 hi2.2.1
    change (soPopLast u 2).X.card = Fintype.card (Fin 3) at hc
    rw [huX, Finset.card_univ] at hpop; omega
  have hb2 : ¬ (b.1.2.X = Finset.univ ∧ b.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
    change u.Y = ∅ at hY; rw [hY, Finset.card_empty] at huYcard; omega
  obtain ⟨_, hof_b, hinit_b, hterm_b⟩ :=
    so_corridor_case_single (by decide : 3 ≤ Fintype.card (Fin 3)) b hb1 hb2
  have hnbad_b : ¬ IsBadSOArc b := by
    have hpop := soPopLast_X_card u hi2.1 hi2.2.1
    have hbY : (soPopLast u 2).Y.card = 1 := by rw [soPopLast_Y]; exact huYcard
    rintro (⟨_, _, _, hY, _⟩ | ⟨_, _, _, hxy, _⟩ | ⟨_, _, hj, _⟩ | ⟨_, _, hj, _⟩)
    · change (soPopLast u 2).Y = ∅ at hY; rw [hY, Finset.card_empty] at hbY; omega
    · have hc' := congrArg Finset.card hxy
      change (soPopLast u 2).X.card = (soPopLast u 2).Y.card at hc'
      rw [huX, Finset.card_univ] at hpop
      have : Fintype.card (Fin 3) = 3 := by decide
      omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      change u.X.card = (soPopLast u 2).X.card at hc; omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      change u.X.card = (soPopLast u 2).X.card at hc; omega
  have hgb := (pro_SO_good_iff (C := Fin 3) (by decide) b).mpr hnbad_b
  obtain ⟨u₀', a₁, ha₁_t, ha₁_h, _, _, hof_a, hinit_a, hterm_a, _⟩ :=
    so_corridor_case_tail (by decide : 3 ≤ Fintype.card (Fin 3)) a ⟨fin3Node012_X, rfl⟩
  have hne := fin3_ne_facets_of_ne_corridor hga hgb fun h ↦ by
    have ha_in : a ∈ ({b} : Set (Arc (soDigraph (Fin 3)))) := by
      rw [← hof_b, ← h, hof_a]; exact Set.mem_insert_of_mem a₁ (Set.mem_singleton a)
    have hc := congrArg (fun x : Arc (soDigraph (Fin 3)) ↦ x.1.1.X.card)
      (Set.mem_singleton_iff.mp ha_in)
    change u₁.X.card = (soPopLast u 2).X.card at hc
    have hpop := soPopLast_X_card u hi2.1 hi2.2.1
    rw [fin3Node012_X, Finset.card_univ] at hc; rw [huX, Finset.card_univ] at hpop; omega
  have hnotPair : ¬ IsNonAdjSOArcPair a b := by
    rw [isNonAdjSOArcPair_def]; rintro (⟨hinit_eq, _⟩ | ⟨_, hcase⟩)
    · rw [hinit_a, hinit_b] at hinit_eq
      have hu0Y : u₀'.Y = ∅ := by
        rcases a₁.2 with ⟨_, _, hi_eq⟩ | ⟨j', hj', hj_eq⟩
        · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.Y) (ha₁_h.symm.trans hi_eq)
          rw [soAppend_Y] at hc; exact (ha₁_t ▸ hc).symm
        · exfalso
          have hY0 : j' ∈ a₁.1.2.Y :=
            hj_eq ▸ (mem_soRemove_Y a₁.1.1 hj'.1 j').mpr (Or.inl rfl)
          rw [ha₁_h] at hY0; exact Finset.notMem_empty j' hY0
      have hbY : (soPopLast u 2).Y.card = 1 := by rw [soPopLast_Y]; exact huYcard
      have hcY := congrArg (fun x : SONode (Fin 3) ↦ x.Y.card) hinit_eq
      change u₀'.Y.card = (soPopLast u 2).Y.card at hcY
      rw [hu0Y, Finset.card_empty] at hcY; omega
    · rw [hterm_a] at hcase
      rcases hcase with ⟨_, _, h4⟩ | ⟨_, _, hne_u⟩
      · revert h4; decide
      · exact hne_u huX
  exact ⟨hga, hgb, hne, hterm_a, hterm_b, huYcard, hu_ne, huX,
    fin3_adj_of_not_nonAdjPair hga hgb hne hnotPair⟩

/-- Unconditional non-vacuity witness for `prop_SO_facet_adj` on `Fin 3`, exhibiting both a
non-adjacent pair of distinct good-arc facets (`IsNonAdjSOArcPair a b` and `¬ IsAdjacentFacets ...`)
and an adjacent pair of distinct good-arc facets (`IsAdjacentFacets ...`). -/
theorem prop_SO_facet_adj_witness :
    ∃ a b a' b' : Arc (soDigraph (Fin 3)),
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a ≠
        arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b ∧
      IsNonAdjSOArcPair a b ∧
      ¬ IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
          (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a)
          (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b) ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a' ∧
      IsGoodArc (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b' ∧
      arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a' ≠
        arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b' ∧
      IsAdjacentFacets (flowPolytope (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)))
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) a')
        (arcZeroFace (soDigraph (Fin 3)) (soSource (Fin 3)) (soSink (Fin 3)) b') := by
  let v := soRemove fin3Node01 0
  have hvX : v.X = {0, 1} := by dsimp only [v]; rw [soRemove_X]; rfl
  have hv0Y : (0 : Fin 3) ∈ v.Y := by
    dsimp only [v]; exact (mem_soRemove_Y fin3Node01 (by decide) 0).mpr (Or.inl rfl)
  have hv1Y : (1 : Fin 3) ∉ v.Y := fun h ↦ by
    rcases (mem_soRemove_Y fin3Node01 (by decide) 1).mp h with h10 | h10
    · exact (by decide : (1 : Fin 3) ≠ 0) h10
    · exact Finset.notMem_empty 1 h10
  have hvYcard : v.Y.card = 1 := by
    dsimp only [v]; rw [soRemove_Y_card fin3Node01 (by decide) (Finset.notMem_empty 0)]; rfl
  have hi2 : (2 : Fin 3) ∉ v.X := by rw [hvX]; decide
  have hv_first1 : soIsFirst v 1 := by
    refine ⟨by rw [hvX]; decide, hv1Y, fun b hbX hbY ↦ ?_⟩
    rw [hvX] at hbX
    rcases (by simpa using hbX : b = 0 ∨ b = 1) with rfl | rfl
    · exact absurd hv0Y hbY
    · exact soNode_rel_refl v (by rw [hvX]; decide) hv1Y
  let a : Arc (soDigraph (Fin 3)) := ⟨(v, soAppend v 2 hi2), Or.inl ⟨2, hi2, rfl⟩⟩
  let b : Arc (soDigraph (Fin 3)) := ⟨(v, soRemove v 1), Or.inr ⟨1, hv_first1, rfl⟩⟩
  have hnbad_a : ¬ IsBadSOArc a := by
    rintro (⟨_, _, _, hY, _⟩ | ⟨_, _, _, hxy, _⟩ | ⟨_, _, hj, _⟩ | ⟨_, _, hj, _⟩)
    · change v.Y = ∅ at hY; rw [hY] at hv0Y; exact Finset.notMem_empty 0 hv0Y
    · have hc := congrArg Finset.card hxy
      change v.X.card = v.Y.card at hc; rw [hvX, hvYcard] at hc; revert hc; decide
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      change (soAppend v 2 hi2).X.card = (soRemove v _).X.card at hc
      rw [soAppend_X_card, soRemove_X] at hc; change v.X.card + 1 = v.X.card at hc; omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hj
      change (soAppend v 2 hi2).X.card = (soRemove v _).X.card at hc
      rw [soAppend_X_card, soRemove_X] at hc; change v.X.card + 1 = v.X.card at hc; omega
  have hnbad_b : ¬ IsBadSOArc b := by
    rintro (⟨_, _, hi, _⟩ | ⟨_, _, hi, _⟩ | ⟨_, _, _, hY, _⟩ | ⟨_, _, _, hX, _⟩)
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hi
      change (soRemove v 1).X.card = (soAppend v _ _).X.card at hc
      rw [soRemove_X, soAppend_X_card] at hc; omega
    · have hc := congrArg (fun x : SONode (Fin 3) ↦ x.X.card) hi
      change (soRemove v 1).X.card = (soAppend v _ _).X.card at hc
      rw [soRemove_X, soAppend_X_card] at hc; omega
    · change v.Y = ∅ at hY; rw [hY] at hv0Y; exact Finset.notMem_empty 0 hv0Y
    · have hc := congrArg Finset.card hX
      change v.X.card = Fintype.card (Fin 3) at hc
      rw [hvX] at hc; revert hc; decide
  have hga := (pro_SO_good_iff (C := Fin 3) (by decide) a).mpr hnbad_a
  have hgb := (pro_SO_good_iff (C := Fin 3) (by decide) b).mpr hnbad_b
  have hv_not : ¬ (v.X = Finset.univ ∧ v.Y = ∅) := fun ⟨_, hY⟩ ↦ by
    change v.Y = ∅ at hY; rw [hY] at hv0Y; exact Finset.notMem_empty 0 hv0Y
  have ha2_not : ¬ (a.1.2.X = Finset.univ ∧ a.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
    change v.Y = ∅ at hY; rw [hY] at hv0Y; exact Finset.notMem_empty 0 hv0Y
  have hb2_not : ¬ (b.1.2.X = Finset.univ ∧ b.1.2.Y = ∅) := fun ⟨_, hY⟩ ↦ by
    have h0 : (0 : Fin 3) ∈ b.1.2.Y :=
      (mem_soRemove_Y v (by rw [hvX]; decide) 0).mpr (Or.inr hv0Y)
    rw [hY] at h0; exact Finset.notMem_empty 0 h0
  obtain ⟨_, hof_a, hinit_a, _⟩ :=
    so_corridor_case_single (by decide : 3 ≤ Fintype.card (Fin 3)) a hv_not ha2_not
  obtain ⟨_, hof_b, hinit_b, _⟩ :=
    so_corridor_case_single (by decide : 3 ≤ Fintype.card (Fin 3)) b hv_not hb2_not
  have hne := fin3_ne_facets_of_ne_corridor hga hgb fun h ↦ by
    have ha_in : a ∈ ({b} : Set (Arc (soDigraph (Fin 3)))) := by
      rw [← hof_b, ← h, hof_a]; exact Set.mem_singleton a
    have hc := congrArg (fun x : Arc (soDigraph (Fin 3)) ↦ x.1.2.X.card)
      (Set.mem_singleton_iff.mp ha_in)
    change (soAppend v 2 hi2).X.card = (soRemove v 1).X.card at hc
    rw [soAppend_X_card, soRemove_X] at hc
    change v.X.card + 1 = v.X.card at hc; omega
  have hpair : IsNonAdjSOArcPair a b := by
    refine Or.inl ⟨hinit_a.trans hinit_b.symm, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [hinit_a]; intro h
      have hc := congrArg Finset.card h; rw [hvX, hvYcard] at hc; revert hc; decide
    · rw [hinit_a, hvX]; decide
    · rw [hinit_a]; exact ⟨0, hv0Y⟩
  have hnadj := (prop_SO_facet_adj (by decide : 3 ≤ Fintype.card (Fin 3)) hga hgb hne).mpr hpair
  obtain ⟨hga', hgb', hne', _, _, _, _, _, hadj'⟩ := pro_SO_facet_adj_i_counterexample
  exact ⟨a, b, _, _, hga, hgb, hne, hpair, hnadj, hga', hgb', hne', hadj'⟩

end SemiorderFacets

end Papers.arxiv_2207_06925
