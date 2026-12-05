module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Generalized Desks and Alternative-Set Reductions for Vertex Cover

This module formalizes Appendix C (*Generalized Desks*, `main.tex:243-264`) and the desk
discussion in Section 3.3 (`main.tex:143, 153`) of Alex Meiburg, *Reduction Rules and ILP Are All
You Need: Minimal Directed Feedback Vertex Set* (`arXiv:2208.01119`).

## Main definitions

* `Papers.arxiv_2208_01119.IsAlternativeSets`: two vertex sets `A`, `B` are alternative sets
  for minimum vertex cover (`main.tex:244`).
* `Papers.arxiv_2208_01119.IsInducedFourCycle`: induced 4-cycle `(a, b, c, d)`.
* `Papers.arxiv_2208_01119.IsGeneralizedDesk`: generalized desk definition
  (Appendix C Definition, `main.tex:250-258`).
* `Papers.arxiv_2208_01119.IsDesk`: classical Xiao–Nagamochi desk (`main.tex:153, 244`).
* `Papers.arxiv_2208_01119.alternativeReducedGraph`: graph obtained by applying the
  alternative-set reduction (removing `A ∪ B ∪ C` where `C = (N(A) \ B) ∩ (N(B) \ A)` and
  connecting `(N(A) \ B) \ C` to `(N(B) \ A) \ C`).

## Main results

* `IsDesk.isGeneralizedDesk`: every classical desk is a generalized desk.
* `generalizedDesk_isAlternativeSets`: **Appendix C Proposition (Part 1, `main.tex:262-263`)**:
  if `(a, b, c, d)` is a generalized desk, then `{a, c}` and `{b, d}` are alternative sets.
* `alternativeSets_vertexCoverNum_eq`, `generalizedDesk_reduction`,
  `generalizedDesk_reduction_of_disjoint`: **Appendix C Proposition (Part 2, sharp repair)**:
  reducing alternative sets `(A, B)` shifts `G.vertexCoverNum` by `A.encard + C.encard`
  (so by `2 + C.encard` for a generalized desk, and by `2` when external neighborhoods are
  disjoint).
* `generalizedDesk_literal_reduction_counterexample` and
  `generalizedDesk_bipartite_without_common_counterexample`: compiling counterexamples to the
  literal wording of the second sentence of the Appendix C Proposition (`main.tex:263`), which
  prints `u ∈ N({a, c})` and `v ∈ N({a, c})` (instead of `v ∈ N({b, d})`) and omits the common
  external neighbors `C`.
* `generalizedDesk_strict_generalization_witness`: concrete non-degenerate 9-vertex graph
  containing a generalized desk of degree 5 that is not a classical desk.
-/

public section

namespace Papers.arxiv_2208_01119

variable {V : Type*}

/-! ### Neighborhoods, alternative sets, and generalized desks -/

/-- Open neighborhood of a set of vertices `A` in a simple graph `G`:
`N(A) = ⋃ v ∈ A, N(v)`. -/
def setNeighborhood (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃ v ∈ A, G.neighborSet v

theorem mem_setNeighborhood_iff {G : SimpleGraph V} {A : Set V} {w : V} :
    w ∈ setNeighborhood G A ↔ ∃ v ∈ A, G.Adj v w := by
  simp [setNeighborhood]

theorem setNeighborhood_pair (G : SimpleGraph V) (a c : V) :
    setNeighborhood G {a, c} = G.neighborSet a ∪ G.neighborSet c := by
  ext w
  simp [setNeighborhood]

/-- Two vertex sets `A` and `B` form *alternative sets* in `G` if there exists a minimum vertex
cover `S` containing all of `A` and none of `B`, or all of `B` and none of `A`
(`main.tex:244`). -/
def IsAlternativeSets (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ S : Set V, G.IsVertexCover S ∧ S.encard = G.vertexCoverNum ∧
    ((A ⊆ S ∧ Disjoint B S) ∨ (B ⊆ S ∧ Disjoint A S))

/-- Four vertices `(a, b, c, d)` form an *induced 4-cycle* in `G` if they are pairwise distinct
and induce the cycle `a - b - c - d - a` with no chords `a - c` or `b - d`. -/
structure IsInducedFourCycle (G : SimpleGraph V) (a b c d : V) : Prop where
  /-- `a ≠ b`. -/
  hab_ne : a ≠ b
  /-- `a ≠ c`. -/
  hac_ne : a ≠ c
  /-- `a ≠ d`. -/
  had_ne : a ≠ d
  /-- `b ≠ c`. -/
  hbc_ne : b ≠ c
  /-- `b ≠ d`. -/
  hbd_ne : b ≠ d
  /-- `c ≠ d`. -/
  hcd_ne : c ≠ d
  /-- Edge `a ~ b`. -/
  hab : G.Adj a b
  /-- Edge `b ~ c`. -/
  hbc : G.Adj b c
  /-- Edge `c ~ d`. -/
  hcd : G.Adj c d
  /-- Edge `d ~ a`. -/
  hda : G.Adj d a
  /-- Non-edge `a ≁ c`. -/
  hnac : ¬ G.Adj a c
  /-- Non-edge `b ≁ d`. -/
  hnbd : ¬ G.Adj b d

/-- **Generalized desk** (Appendix C Definition, `main.tex:250-258`): an induced 4-cycle
`(a, b, c, d)` such that each vertex has degree at least `3`, `|N(a) ∪ N(c)| ≤ 4`,
`|N(b) \ N(d)| ≤ 1`, and `|N(d) \ N(b)| ≤ 1`. -/
structure IsGeneralizedDesk (G : SimpleGraph V) (a b c d : V) : Prop
    extends IsInducedFourCycle G a b c d where
  /-- Degree of `a` is at least `3`. -/
  hdeg_a : 3 ≤ (G.neighborSet a).encard
  /-- Degree of `b` is at least `3`. -/
  hdeg_b : 3 ≤ (G.neighborSet b).encard
  /-- Degree of `c` is at least `3`. -/
  hdeg_c : 3 ≤ (G.neighborSet c).encard
  /-- Degree of `d` is at least `3`. -/
  hdeg_d : 3 ≤ (G.neighborSet d).encard
  /-- `|N(a) ∪ N(c)| ≤ 4`. -/
  hun_ac : (G.neighborSet a ∪ G.neighborSet c).encard ≤ 4
  /-- `|N(b) \ N(d)| ≤ 1`. -/
  hdiff_bd : (G.neighborSet b \ G.neighborSet d).encard ≤ 1
  /-- `|N(d) \ N(b)| ≤ 1`. -/
  hdiff_db : (G.neighborSet d \ G.neighborSet b).encard ≤ 1

/-- Classical Xiao–Nagamochi **desk** (`main.tex:153, 244`): an induced 4-cycle `(a, b, c, d)`
with every vertex of degree `3` or `4` and both `|N(a) ∪ N(c)| ≤ 4` and `|N(b) ∪ N(d)| ≤ 4`. -/
structure IsDesk (G : SimpleGraph V) (a b c d : V) : Prop
    extends IsInducedFourCycle G a b c d where
  /-- Degree of `a` is at least `3`. -/
  hdeg_a_ge : 3 ≤ (G.neighborSet a).encard
  /-- Degree of `a` is at most `4`. -/
  hdeg_a_le : (G.neighborSet a).encard ≤ 4
  /-- Degree of `b` is at least `3`. -/
  hdeg_b_ge : 3 ≤ (G.neighborSet b).encard
  /-- Degree of `b` is at most `4`. -/
  hdeg_b_le : (G.neighborSet b).encard ≤ 4
  /-- Degree of `c` is at least `3`. -/
  hdeg_c_ge : 3 ≤ (G.neighborSet c).encard
  /-- Degree of `c` is at most `4`. -/
  hdeg_c_le : (G.neighborSet c).encard ≤ 4
  /-- Degree of `d` is at least `3`. -/
  hdeg_d_ge : 3 ≤ (G.neighborSet d).encard
  /-- Degree of `d` is at most `4`. -/
  hdeg_d_le : (G.neighborSet d).encard ≤ 4
  /-- `|N(a) ∪ N(c)| ≤ 4`. -/
  hun_ac : (G.neighborSet a ∪ G.neighborSet c).encard ≤ 4
  /-- `|N(b) ∪ N(d)| ≤ 4`. -/
  hun_bd : (G.neighborSet b ∪ G.neighborSet d).encard ≤ 4

private theorem enat_le_of_add_le {x : ℕ∞} {a b : ℕ} (h : x + (a : ℕ∞) ≤ (b : ℕ∞)) :
    x ≤ ((b - a : ℕ) : ℕ∞) := by
  cases x with
  | top =>
    simp at h
  | coe n =>
    have hnat : n + a ≤ b := by exact_mod_cast h
    exact_mod_cast (show n ≤ b - a by omega)

private theorem encard_diff_le_one_of_union_le_four {s t : Set V}
    (ht : 3 ≤ t.encard) (hun : (s ∪ t).encard ≤ 4) :
    (s \ t).encard ≤ 1 := by
  have hsum : (s \ t).encard + t.encard = (s ∪ t).encard := by
    rw [← Set.encard_union_eq disjoint_sdiff_self_left, Set.sdiff_union_self]
  have hle : (s \ t).encard + (3 : ℕ) ≤ (4 : ℕ) := by
    calc
      (s \ t).encard + 3 ≤ (s \ t).encard + t.encard := add_le_add_right ht _
      _ = (s ∪ t).encard := hsum
      _ ≤ 4 := hun
  simpa using enat_le_of_add_le hle

/-- Every classical desk is a generalized desk (`main.tex:153, 248`). -/
theorem IsDesk.isGeneralizedDesk {G : SimpleGraph V} {a b c d : V} (h : IsDesk G a b c d) :
    IsGeneralizedDesk G a b c d where
  toIsInducedFourCycle := h.toIsInducedFourCycle
  hdeg_a := h.hdeg_a_ge
  hdeg_b := h.hdeg_b_ge
  hdeg_c := h.hdeg_c_ge
  hdeg_d := h.hdeg_d_ge
  hun_ac := h.hun_ac
  hdiff_bd := encard_diff_le_one_of_union_le_four h.hdeg_d_ge h.hun_bd
  hdiff_db := encard_diff_le_one_of_union_le_four h.hdeg_b_ge (Set.union_comm _ _ ▸ h.hun_bd)

/-! ### Proof of Appendix C Proposition (Part 1): Generalized Desks Are Alternative Sets -/

private theorem isVertexCover_swap_single {G : SimpleGraph V} {S : Set V} (hS : G.IsVertexCover S)
    (v : V) : G.IsVertexCover ((S \ {v}) ∪ G.neighborSet v) := by
  intro x y hadj
  by_cases hx : x = v
  · subst hx
    exact Or.inr (Or.inr hadj)
  · by_cases hy : y = v
    · subst hy
      exact Or.inl (Or.inr hadj.symm)
    · rcases hS hadj with hxS | hyS
      · exact Or.inl (Or.inl ⟨hxS, hx⟩)
      · exact Or.inr (Or.inl ⟨hyS, hy⟩)

private theorem encard_swap_single_le_of_not_mem {S T : Set V} {v : V} (hv : v ∈ S) (hvT : v ∉ T)
    (hdiff : (T \ S).encard ≤ 1) : ((S \ {v}) ∪ T).encard ≤ S.encard := by
  have hsub : (S \ {v}) ∪ T ⊆ (S \ {v}) ∪ (T \ S) := by
    intro x hx
    rcases hx with hx1 | hxT
    · exact Or.inl hx1
    · by_cases hxS : x ∈ S
      · refine Or.inl ⟨hxS, ?_⟩
        rintro rfl
        exact hvT hxT
      · exact Or.inr ⟨hxT, hxS⟩
  have hSsplit : (S \ {v}).encard + 1 = S.encard := by
    have hdisj : Disjoint (S \ {v}) {v} := disjoint_sdiff_self_left
    have hun : (S \ {v}) ∪ {v} = S := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hv)
    calc
      (S \ {v}).encard + 1 = (S \ {v}).encard + ({v} : Set V).encard := by simp
      _ = ((S \ {v}) ∪ {v}).encard := (Set.encard_union_eq hdisj).symm
      _ = S.encard := by rw [hun]
  calc
    ((S \ {v}) ∪ T).encard ≤ ((S \ {v}) ∪ (T \ S)).encard := Set.encard_le_encard hsub
    _ ≤ (S \ {v}).encard + (T \ S).encard := Set.encard_union_le _ _
    _ ≤ (S \ {v}).encard + 1 := add_le_add_right hdiff _
    _ = S.encard := hSsplit

private theorem isVertexCover_swap_pair {G : SimpleGraph V} {S : Set V} (hS : G.IsVertexCover S)
    (a c : V) : G.IsVertexCover ((S \ {a, c}) ∪ (G.neighborSet a ∪ G.neighborSet c)) := by
  intro x y hadj
  by_cases hxa : x = a
  · subst hxa
    exact Or.inr (Or.inr (Or.inl hadj))
  · by_cases hxc : x = c
    · subst hxc
      exact Or.inr (Or.inr (Or.inr hadj))
    · by_cases hya : y = a
      · subst hya
        exact Or.inl (Or.inr (Or.inl hadj.symm))
      · by_cases hyc : y = c
        · subst hyc
          exact Or.inl (Or.inr (Or.inr hadj.symm))
        · rcases hS hadj with hxS | hyS
          · exact Or.inl (Or.inl ⟨hxS, by simp [hxa, hxc]⟩)
          · exact Or.inr (Or.inl ⟨hyS, by simp [hya, hyc]⟩)

/-- Normalization lemma for generalized desks: any vertex cover `S` of `G` can be replaced by a
vertex cover `S'` with `S'.encard ≤ S.encard` and `S \ {a, b, c, d} ⊆ S'` that respects the
alternative sets `({a, c}, {b, d})`. -/
theorem generalizedDesk_normalize_cover {G : SimpleGraph V} {a b c d : V}
    (h : IsGeneralizedDesk G a b c d) {S : Set V} (hScov : G.IsVertexCover S) :
    ∃ S' : Set V, G.IsVertexCover S' ∧ S'.encard ≤ S.encard ∧ (S \ {a, b, c, d}) ⊆ S' ∧
      (({a, c} ⊆ S' ∧ Disjoint {b, d} S') ∨ ({b, d} ⊆ S' ∧ Disjoint {a, c} S')) := by
  have hnbr : ∀ x : V, x ∉ S → G.neighborSet x ⊆ S := by
    intro x hx y hy
    rcases hScov hy with hxS | hyS
    · exact (hx hxS).elim
    · exact hyS
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
  · -- Case 4: `a, b, c, d ∈ S`. Replace `S` by `(S \ {a, c}) ∪ (N(a) ∪ N(c))`.
    let T := G.neighborSet a ∪ G.neighborSet c
    let S' := (S \ {a, c}) ∪ T
    have hS'cov : G.IsVertexCover S' := isVertexCover_swap_pair hScov a c
    have haT : a ∉ T := by
      rintro (haa | hca)
      · exact G.loopless.irrefl a haa
      · exact h.hnac hca.symm
    have hcT : c ∉ T := by
      rintro (hac | hcc)
      · exact h.hnac hac
      · exact G.loopless.irrefl c hcc
    have hbdT : {b, d} ⊆ T := by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl h.hab
      · exact Or.inl h.hda.symm
    have hTdiff : (T \ S).encard ≤ 2 := by
      have hsub : T \ S ⊆ T \ {b, d} := by
        intro x ⟨hxT, hxS⟩
        refine ⟨hxT, ?_⟩
        rintro (rfl | rfl)
        · exact hxS hb
        · exact hxS hd
      have hbd_card : ({b, d} : Set V).encard = 2 := Set.encard_pair h.hbd_ne
      have hsum : (T \ {b, d}).encard + 2 = T.encard := by
        rw [← hbd_card, ← Set.encard_union_eq disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset hbdT]
      have hle : (T \ {b, d}).encard + (2 : ℕ) ≤ (4 : ℕ) := hsum.le.trans h.hun_ac
      have hle2 : (T \ {b, d}).encard ≤ 2 := by simpa using enat_le_of_add_le hle
      exact (Set.encard_le_encard hsub).trans hle2
    have hS'le : S'.encard ≤ S.encard := by
      have hsub : S' ⊆ (S \ {a, c}) ∪ (T \ S) := by
        intro x hx
        rcases hx with hx1 | hxT
        · exact Or.inl hx1
        · by_cases hxS : x ∈ S
          · refine Or.inl ⟨hxS, ?_⟩
            rintro (rfl | rfl)
            · exact haT hxT
            · exact hcT hxT
          · exact Or.inr ⟨hxT, hxS⟩
      have hac_sub : {a, c} ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hc
      have hSsplit : (S \ {a, c}).encard + 2 = S.encard := by
        rw [← Set.encard_pair h.hac_ne, ← Set.encard_union_eq disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset hac_sub]
      calc
        S'.encard ≤ ((S \ {a, c}) ∪ (T \ S)).encard := Set.encard_le_encard hsub
        _ ≤ (S \ {a, c}).encard + (T \ S).encard := Set.encard_union_le _ _
        _ ≤ (S \ {a, c}).encard + 2 := add_le_add_right hTdiff _
        _ = S.encard := hSsplit
    refine ⟨S', hS'cov, hS'le, fun x ⟨hxS, hx4⟩ ↦ Or.inl ⟨hxS, fun hx ↦
      hx4 (hx.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr (Or.inr (Or.inl h2))))⟩, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      exact Or.inr (hbdT hx)
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨_, hna⟩ | hxT)
      · exact hna (Or.inl rfl)
      · exact haT hxT
      · exact hna (Or.inr rfl)
      · exact hcT hxT
  · -- Case 3A: `a, b, c ∈ S`, `d ∉ S`. Swap `b` for `N(b)`.
    let S' := (S \ {b}) ∪ G.neighborSet b
    have hS'cov : G.IsVertexCover S' := isVertexCover_swap_single hScov b
    have hdiff : (G.neighborSet b \ S).encard ≤ 1 :=
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_right (hnbr d hd))).trans h.hdiff_bd
    have hS'le : S'.encard ≤ S.encard :=
      encard_swap_single_le_of_not_mem hb (G.loopless.irrefl b) hdiff
    refine ⟨S', hS'cov, hS'le, fun x ⟨hxS, hx4⟩ ↦ Or.inl ⟨hxS, fun hxb ↦
      hx4 (Or.inr (Or.inl hxb))⟩, Or.inl ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl)
      · exact Or.inl ⟨ha, h.hab_ne⟩
      · exact Or.inl ⟨hc, h.hbc_ne.symm⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨hxS, hxb⟩ | hxN)
      · exact hxb rfl
      · exact G.loopless.irrefl _ hxN
      · exact hd hxS
      · exact h.hnbd hxN
  · -- Case 3B: `a, b, d ∈ S`, `c ∉ S`. Swap `a` for `N(a)`.
    let S' := (S \ {a}) ∪ G.neighborSet a
    have hS'cov : G.IsVertexCover S' := isVertexCover_swap_single hScov a
    have hdiff_ac : (G.neighborSet a \ G.neighborSet c).encard ≤ 1 :=
      encard_diff_le_one_of_union_le_four h.hdeg_c h.hun_ac
    have hdiff : (G.neighborSet a \ S).encard ≤ 1 :=
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_right (hnbr c hc))).trans hdiff_ac
    have hS'le : S'.encard ≤ S.encard :=
      encard_swap_single_le_of_not_mem ha (G.loopless.irrefl a) hdiff
    refine ⟨S', hS'cov, hS'le, fun x ⟨hxS, hx4⟩ ↦ Or.inl ⟨hxS, fun hxa ↦
      hx4 (Or.inl hxa)⟩, Or.inr ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl)
      · exact Or.inl ⟨hb, h.hab_ne.symm⟩
      · exact Or.inl ⟨hd, h.had_ne.symm⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨hxS, hxa⟩ | hxN)
      · exact hxa rfl
      · exact G.loopless.irrefl _ hxN
      · exact hc hxS
      · exact h.hnac hxN
  · exact False.elim ((hScov h.hcd).elim hc hd)
  · -- Case 3C: `a, c, d ∈ S`, `b ∉ S`. Swap `d` for `N(d)`.
    let S' := (S \ {d}) ∪ G.neighborSet d
    have hS'cov : G.IsVertexCover S' := isVertexCover_swap_single hScov d
    have hdiff : (G.neighborSet d \ S).encard ≤ 1 :=
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_right (hnbr b hb))).trans h.hdiff_db
    have hS'le : S'.encard ≤ S.encard :=
      encard_swap_single_le_of_not_mem hd (G.loopless.irrefl d) hdiff
    refine ⟨S', hS'cov, hS'le, fun x ⟨hxS, hx4⟩ ↦ Or.inl ⟨hxS, fun hxd ↦
      hx4 (Or.inr (Or.inr (Or.inr hxd)))⟩, Or.inl ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl)
      · exact Or.inl ⟨ha, h.had_ne⟩
      · exact Or.inl ⟨hc, h.hcd_ne⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨hxS, hxd⟩ | hxN)
      · exact hb hxS
      · exact h.hnbd hxN.symm
      · exact hxd rfl
      · exact G.loopless.irrefl _ hxN
  · -- Case 2A: `a, c ∈ S`, `b, d ∉ S`.
    refine ⟨S, hScov, le_rfl, Set.sdiff_subset, Or.inl ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl) <;> assumption
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) hxS <;> contradiction
  · exact False.elim ((hScov h.hbc).elim hb hc)
  · exact False.elim ((hScov h.hbc).elim hb hc)
  · -- Case 3D: `b, c, d ∈ S`, `a ∉ S`. Swap `c` for `N(c)`.
    let S' := (S \ {c}) ∪ G.neighborSet c
    have hS'cov : G.IsVertexCover S' := isVertexCover_swap_single hScov c
    have hdiff_ca : (G.neighborSet c \ G.neighborSet a).encard ≤ 1 :=
      encard_diff_le_one_of_union_le_four h.hdeg_a (Set.union_comm _ _ ▸ h.hun_ac)
    have hdiff : (G.neighborSet c \ S).encard ≤ 1 :=
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_right (hnbr a ha))).trans hdiff_ca
    have hS'le : S'.encard ≤ S.encard :=
      encard_swap_single_le_of_not_mem hc (G.loopless.irrefl c) hdiff
    refine ⟨S', hS'cov, hS'le, fun x ⟨hxS, hx4⟩ ↦ Or.inl ⟨hxS, fun hxc ↦
      hx4 (Or.inr (Or.inr (Or.inl hxc)))⟩, Or.inr ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl)
      · exact Or.inl ⟨hb, h.hbc_ne⟩
      · exact Or.inl ⟨hd, h.hcd_ne.symm⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) (⟨hxS, hxc⟩ | hxN)
      · exact ha hxS
      · exact h.hnac hxN.symm
      · exact hxc rfl
      · exact G.loopless.irrefl _ hxN
  · exact False.elim ((hScov h.hda).elim hd ha)
  · -- Case 2B: `b, d ∈ S`, `a, c ∉ S`.
    refine ⟨S, hScov, le_rfl, Set.sdiff_subset, Or.inr ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl) <;> assumption
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) hxS <;> contradiction
  · exact False.elim ((hScov h.hda).elim hd ha)
  · exact False.elim ((hScov h.hab).elim ha hb)
  · exact False.elim ((hScov h.hab).elim ha hb)
  · exact False.elim ((hScov h.hab).elim ha hb)
  · exact False.elim ((hScov h.hab).elim ha hb)

/-- **Appendix C Proposition (Part 1, `main.tex:262-263`)**: if `(a, b, c, d)` forms a generalized
desk in `G`, then `{a, c}` and `{b, d}` are alternative sets for minimum vertex cover. -/
theorem generalizedDesk_isAlternativeSets {G : SimpleGraph V} {a b c d : V}
    (h : IsGeneralizedDesk G a b c d) :
    IsAlternativeSets G {a, c} {b, d} := by
  obtain ⟨S, hScard, hScov⟩ := G.vertexCoverNum_exists
  obtain ⟨S', hS'cov, hS'le, _, halt⟩ := generalizedDesk_normalize_cover h hScov
  exact ⟨S', hS'cov, le_antisymm (hS'le.trans_eq hScard) hS'cov.vertexCoverNum_le, halt⟩

/-! ### Alternative-Set Reduction (Sharp Repair of Appendix C Proposition Part 2) -/

/-- Common external neighbors of alternative sets `A` and `B`:
`C = (N(A) \ B) ∩ (N(B) \ A)`. -/
def altCommonNeighbors (G : SimpleGraph V) (A B : Set V) : Set V :=
  (setNeighborhood G A \ B) ∩ (setNeighborhood G B \ A)

theorem mem_altCommonNeighbors_iff {G : SimpleGraph V} {A B : Set V} {x : V} :
    x ∈ altCommonNeighbors G A B ↔
      (x ∈ setNeighborhood G A ∧ x ∉ B) ∧ (x ∈ setNeighborhood G B ∧ x ∉ A) :=
  Iff.rfl

/-- Exclusive external neighbors of `A` relative to `B`: `(N(A) \ B) \ C`. -/
def altExclusiveNeighbors (G : SimpleGraph V) (A B : Set V) : Set V :=
  (setNeighborhood G A \ B) \ altCommonNeighbors G A B

theorem mem_altExclusiveNeighbors_iff {G : SimpleGraph V} {A B : Set V} {x : V} :
    x ∈ altExclusiveNeighbors G A B ↔
      (x ∈ setNeighborhood G A ∧ x ∉ B) ∧ x ∉ altCommonNeighbors G A B :=
  Iff.rfl

/-- The reduced graph for alternative sets `(A, B)`: delete `A ∪ B ∪ C` (where `C` are the common
external neighbors) and add all edges between the exclusive external neighbors of `A` and the
exclusive external neighbors of `B`. -/
def alternativeReducedGraph (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧
    u ∉ A ∪ B ∪ altCommonNeighbors G A B ∧
    v ∉ A ∪ B ∪ altCommonNeighbors G A B ∧
    (G.Adj u v ∨
      (u ∈ altExclusiveNeighbors G A B ∧ v ∈ altExclusiveNeighbors G B A) ∨
      (u ∈ altExclusiveNeighbors G B A ∧ v ∈ altExclusiveNeighbors G A B))
  symm := ⟨by
    intro u v ⟨hne, hu, hv, h⟩
    refine ⟨hne.symm, hv, hu, ?_⟩
    rcases h with hadj | h1 | h2
    · exact Or.inl hadj.symm
    · exact Or.inr (Or.inr ⟨h1.2, h1.1⟩)
    · exact Or.inr (Or.inl ⟨h2.2, h2.1⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem alternativeReducedGraph_adj {G : SimpleGraph V} {A B : Set V} {u v : V} :
    (alternativeReducedGraph G A B).Adj u v ↔
      u ≠ v ∧
      u ∉ A ∪ B ∪ altCommonNeighbors G A B ∧
      v ∉ A ∪ B ∪ altCommonNeighbors G A B ∧
      (G.Adj u v ∨
        (u ∈ altExclusiveNeighbors G A B ∧ v ∈ altExclusiveNeighbors G B A) ∨
        (u ∈ altExclusiveNeighbors G B A ∧ v ∈ altExclusiveNeighbors G A B)) :=
  Iff.rfl

/-- General alternative-set reduction theorem (Xiao–Nagamochi): if `A` and `B` are independent
alternative sets of equal cardinality in `G`, then
`G.vertexCoverNum = (alternativeReducedGraph G A B).vertexCoverNum + A.encard + C.encard`,
where `C = (N(A) \ B) ∩ (N(B) \ A)`. -/
theorem alternativeSets_vertexCoverNum_eq {G : SimpleGraph V} {A B : Set V}
    (hAind : G.IsIndepSet A) (hBind : G.IsIndepSet B)
    (hcard : A.encard = B.encard) (halt : IsAlternativeSets G A B) :
    G.vertexCoverNum =
      (alternativeReducedGraph G A B).vertexCoverNum + A.encard +
        (altCommonNeighbors G A B).encard := by
  let C := altCommonNeighbors G A B
  let X := altExclusiveNeighbors G A B
  let Y := altExclusiveNeighbors G B A
  let R := A ∪ B ∪ C
  let G' := alternativeReducedGraph G A B
  have hA_disj_NA : Disjoint A (setNeighborhood G A) := by
    rw [Set.disjoint_left]
    intro x hxA hxN
    obtain ⟨a, haA, hadj⟩ := mem_setNeighborhood_iff.mp hxN
    exact hAind haA hxA hadj.ne hadj
  have hB_disj_NB : Disjoint B (setNeighborhood G B) := by
    rw [Set.disjoint_left]
    intro x hxB hxN
    obtain ⟨b, hbB, hadj⟩ := mem_setNeighborhood_iff.mp hxN
    exact hBind hbB hxB hadj.ne hadj
  have hX_disj_R : Disjoint X R := by
    rw [Set.disjoint_left]
    intro x hxX hxR
    obtain ⟨⟨hxNA, hxB⟩, hxC⟩ := hxX
    rcases hxR with (hxA | hxB') | hxC'
    · exact Set.disjoint_left.mp hA_disj_NA hxA hxNA
    · exact hxB hxB'
    · exact hxC hxC'
  have hY_disj_R : Disjoint Y R := by
    rw [Set.disjoint_left]
    intro x hxY hxR
    obtain ⟨⟨hxNB, hxA⟩, hxC⟩ := hxY
    rcases hxR with (hxA' | hxB) | hxC'
    · exact hxA hxA'
    · exact Set.disjoint_left.mp hB_disj_NB hxB hxNB
    · exact hxC ⟨hxC'.2, hxC'.1⟩
  have hX_disj_Y : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hxX hxY
    exact hxX.2 ⟨hxX.1, hxY.1⟩
  apply le_antisymm
  · -- Direction 1: `G.vertexCoverNum ≤ G'.vertexCoverNum + A.encard + C.encard`.
    obtain ⟨S', hS'card, hS'cov⟩ := G'.vertexCoverNum_exists
    by_cases hXS' : X ⊆ S'
    · have hScov : G.IsVertexCover (S' ∪ B ∪ C) := by
        intro u v hadj
        by_cases huBC : u ∈ B ∪ C
        · rcases huBC with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        · by_cases hvBC : v ∈ B ∪ C
          · rcases hvBC with h | h
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
          · by_cases huA : u ∈ A
            · have hvNA : v ∈ setNeighborhood G A := mem_setNeighborhood_iff.mpr ⟨u, huA, hadj⟩
              have hvB : v ∉ B := fun h ↦ hvBC (Or.inl h)
              have hvC : v ∉ C := fun h ↦ hvBC (Or.inr h)
              exact Or.inr (Or.inl (Or.inl (hXS' ⟨⟨hvNA, hvB⟩, hvC⟩)))
            · by_cases hvA : v ∈ A
              · have huNA : u ∈ setNeighborhood G A :=
                  mem_setNeighborhood_iff.mpr ⟨v, hvA, hadj.symm⟩
                have huB : u ∉ B := fun h ↦ huBC (Or.inl h)
                have huC : u ∉ C := fun h ↦ huBC (Or.inr h)
                exact Or.inl (Or.inl (Or.inl (hXS' ⟨⟨huNA, huB⟩, huC⟩)))
              · have huR : u ∉ R := by
                  rintro ((h | h) | h)
                  · exact huA h
                  · exact huBC (Or.inl h)
                  · exact huBC (Or.inr h)
                have hvR : v ∉ R := by
                  rintro ((h | h) | h)
                  · exact hvA h
                  · exact hvBC (Or.inl h)
                  · exact hvBC (Or.inr h)
                rcases hS'cov ⟨hadj.ne, huR, hvR, Or.inl hadj⟩ with h | h
                · exact Or.inl (Or.inl (Or.inl h))
                · exact Or.inr (Or.inl (Or.inl h))
      calc
        G.vertexCoverNum ≤ (S' ∪ B ∪ C).encard := hScov.vertexCoverNum_le
        _ ≤ (S' ∪ B).encard + C.encard := Set.encard_union_le _ _
        _ ≤ (S'.encard + B.encard) + C.encard := add_le_add_left (Set.encard_union_le _ _) _
        _ = G'.vertexCoverNum + A.encard + C.encard := by rw [hS'card, hcard]
    · obtain ⟨x₀, hx₀X, hx₀S'⟩ := Set.not_subset.mp hXS'
      have hYS' : Y ⊆ S' := by
        intro y hyY
        have hne : x₀ ≠ y := fun heq ↦ Set.disjoint_left.mp hX_disj_Y hx₀X (heq ▸ hyY)
        have hx₀R : x₀ ∉ R := Set.disjoint_left.mp hX_disj_R hx₀X
        have hyR : y ∉ R := Set.disjoint_left.mp hY_disj_R hyY
        rcases hS'cov ⟨hne, hx₀R, hyR, Or.inr (Or.inl ⟨hx₀X, hyY⟩)⟩ with h | h
        · exact (hx₀S' h).elim
        · exact h
      have hScov : G.IsVertexCover (S' ∪ A ∪ C) := by
        intro u v hadj
        by_cases huAC : u ∈ A ∪ C
        · rcases huAC with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        · by_cases hvAC : v ∈ A ∪ C
          · rcases hvAC with h | h
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
          · by_cases huB : u ∈ B
            · have hvNB : v ∈ setNeighborhood G B := mem_setNeighborhood_iff.mpr ⟨u, huB, hadj⟩
              have hvA : v ∉ A := fun h ↦ hvAC (Or.inl h)
              have hvC : v ∉ altCommonNeighbors G B A := fun h ↦
                hvAC (Or.inr ⟨h.2, h.1⟩)
              exact Or.inr (Or.inl (Or.inl (hYS' ⟨⟨hvNB, hvA⟩, hvC⟩)))
            · by_cases hvB : v ∈ B
              · have huNB : u ∈ setNeighborhood G B :=
                  mem_setNeighborhood_iff.mpr ⟨v, hvB, hadj.symm⟩
                have huA : u ∉ A := fun h ↦ huAC (Or.inl h)
                have huC : u ∉ altCommonNeighbors G B A := fun h ↦
                  huAC (Or.inr ⟨h.2, h.1⟩)
                exact Or.inl (Or.inl (Or.inl (hYS' ⟨⟨huNB, huA⟩, huC⟩)))
              · have huR : u ∉ R := by
                  rintro ((h | h) | h)
                  · exact huAC (Or.inl h)
                  · exact huB h
                  · exact huAC (Or.inr h)
                have hvR : v ∉ R := by
                  rintro ((h | h) | h)
                  · exact hvAC (Or.inl h)
                  · exact hvB h
                  · exact hvAC (Or.inr h)
                rcases hS'cov ⟨hadj.ne, huR, hvR, Or.inl hadj⟩ with h | h
                · exact Or.inl (Or.inl (Or.inl h))
                · exact Or.inr (Or.inl (Or.inl h))
      calc
        G.vertexCoverNum ≤ (S' ∪ A ∪ C).encard := hScov.vertexCoverNum_le
        _ ≤ (S' ∪ A).encard + C.encard := Set.encard_union_le _ _
        _ ≤ (S'.encard + A.encard) + C.encard := add_le_add_left (Set.encard_union_le _ _) _
        _ = G'.vertexCoverNum + A.encard + C.encard := by rw [hS'card]
  · -- Direction 2: `G'.vertexCoverNum + A.encard + C.encard ≤ G.vertexCoverNum`.
    obtain ⟨S, hScov, hScard, hcase⟩ := halt
    rcases hcase with ⟨hAS, hBS⟩ | ⟨hBS, hAS⟩
    · have hNBS : setNeighborhood G B ⊆ S := by
        intro w hw
        obtain ⟨b, hbB, hadj⟩ := mem_setNeighborhood_iff.mp hw
        exact (hScov hadj).resolve_left (Set.disjoint_left.mp hBS hbB)
      have hCS : C ⊆ S := fun w hw ↦ hNBS hw.2.1
      have hYS : Y ⊆ S := fun w hw ↦ hNBS hw.1.1
      have hAC_disj : Disjoint A C :=
        Set.disjoint_left.mpr fun x hxA hxC ↦ hxC.2.2 hxA
      have hS'cov : G'.IsVertexCover (S \ (A ∪ C)) := by
        intro u v ⟨_, huR, hvR, hedge⟩
        have huAC : u ∉ A ∪ C := fun h ↦ huR (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)
        have hvAC : v ∉ A ∪ C := fun h ↦ hvR (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)
        rcases hedge with hadj | ⟨_, hvY⟩ | ⟨huY, _⟩
        · rcases hScov hadj with huS | hvS
          · exact Or.inl ⟨huS, huAC⟩
          · exact Or.inr ⟨hvS, hvAC⟩
        · exact Or.inr ⟨hYS hvY, hvAC⟩
        · exact Or.inl ⟨hYS huY, huAC⟩
      have hsum : (S \ (A ∪ C)).encard + A.encard + C.encard = S.encard := by
        rw [add_assoc, ← Set.encard_union_eq hAC_disj,
          ← Set.encard_union_eq disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset (Set.union_subset hAS hCS)]
      calc
        G'.vertexCoverNum + A.encard + C.encard
            ≤ (S \ (A ∪ C)).encard + A.encard + C.encard :=
          add_le_add_left (add_le_add_left hS'cov.vertexCoverNum_le _) _
        _ = S.encard := hsum
        _ = G.vertexCoverNum := hScard
    · have hNAS : setNeighborhood G A ⊆ S := by
        intro w hw
        obtain ⟨a, haA, hadj⟩ := mem_setNeighborhood_iff.mp hw
        exact (hScov hadj).resolve_left (Set.disjoint_left.mp hAS haA)
      have hCS : C ⊆ S := fun w hw ↦ hNAS hw.1.1
      have hXS : X ⊆ S := fun w hw ↦ hNAS hw.1.1
      have hBC_disj : Disjoint B C :=
        Set.disjoint_left.mpr fun x hxB hxC ↦ hxC.1.2 hxB
      have hS'cov : G'.IsVertexCover (S \ (B ∪ C)) := by
        intro u v ⟨_, huR, hvR, hedge⟩
        have huBC : u ∉ B ∪ C := fun h ↦ huR (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)
        have hvBC : v ∉ B ∪ C := fun h ↦ hvR (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)
        rcases hedge with hadj | ⟨huX, _⟩ | ⟨_, hvX⟩
        · rcases hScov hadj with huS | hvS
          · exact Or.inl ⟨huS, huBC⟩
          · exact Or.inr ⟨hvS, hvBC⟩
        · exact Or.inl ⟨hXS huX, huBC⟩
        · exact Or.inr ⟨hXS hvX, hvBC⟩
      have hsum : (S \ (B ∪ C)).encard + B.encard + C.encard = S.encard := by
        rw [add_assoc, ← Set.encard_union_eq hBC_disj,
          ← Set.encard_union_eq disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset (Set.union_subset hBS hCS)]
      calc
        G'.vertexCoverNum + A.encard + C.encard
            = G'.vertexCoverNum + B.encard + C.encard := by rw [hcard]
        _ ≤ (S \ (B ∪ C)).encard + B.encard + C.encard :=
          add_le_add_left (add_le_add_left hS'cov.vertexCoverNum_le _) _
        _ = S.encard := hsum
        _ = G.vertexCoverNum := hScard

/-- **Appendix C Proposition (Part 2, sharp repair)**: reducing a generalized desk `(a, b, c, d)`
via `alternativeReducedGraph G {a, c} {b, d}` shifts `G.vertexCoverNum` by
`2 + |C|`, where `C = (N({a, c}) \ {b, d}) ∩ (N({b, d}) \ {a, c})` is the set of common external
neighbors. -/
theorem generalizedDesk_reduction {G : SimpleGraph V} {a b c d : V}
    (h : IsGeneralizedDesk G a b c d) :
    G.vertexCoverNum =
      (alternativeReducedGraph G {a, c} {b, d}).vertexCoverNum + 2 +
        (altCommonNeighbors G {a, c} {b, d}).encard := by
  have hAind : G.IsIndepSet {a, c} := by
    rintro x (rfl | rfl) y (rfl | rfl) hne hadj
    · exact hne rfl
    · exact h.hnac hadj
    · exact h.hnac hadj.symm
    · exact hne rfl
  have hBind : G.IsIndepSet {b, d} := by
    rintro x (rfl | rfl) y (rfl | rfl) hne hadj
    · exact hne rfl
    · exact h.hnbd hadj
    · exact h.hnbd hadj.symm
    · exact hne rfl
  have hcardA : ({a, c} : Set V).encard = 2 := Set.encard_pair h.hac_ne
  have hcardB : ({b, d} : Set V).encard = 2 := Set.encard_pair h.hbd_ne
  have hred := alternativeSets_vertexCoverNum_eq hAind hBind (hcardA.trans hcardB.symm)
    (generalizedDesk_isAlternativeSets h)
  rwa [hcardA] at hred

/-- When the external neighborhoods of `{a, c}` and `{b, d}` are disjoint, reducing a generalized
desk shifts `G.vertexCoverNum` by exactly `2`. -/
theorem generalizedDesk_reduction_of_disjoint {G : SimpleGraph V} {a b c d : V}
    (h : IsGeneralizedDesk G a b c d)
    (hdisj : Disjoint (setNeighborhood G {a, c} \ {b, d}) (setNeighborhood G {b, d} \ {a, c})) :
    G.vertexCoverNum = (alternativeReducedGraph G {a, c} {b, d}).vertexCoverNum + 2 := by
  have hC : altCommonNeighbors G {a, c} {b, d} = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp hdisj
  rw [generalizedDesk_reduction h, hC, Set.encard_empty, add_zero]

/-! ### Counterexamples to Literal Appendix C Proposition Part 2 (`main.tex:263`) & Non-Vacuity -/

/-- The literal reduction printed in `main.tex:263`: delete `{a, b, c, d}` and add edges `(u, v)`
for `u, v ∈ N({a, c}) \ {a, b, c, d}` (printing `N({a, c})` twice instead of `N({b, d})`). -/
def literalDeskReducedGraph (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ u ∉ ({a, b, c, d} : Set V) ∧ v ∉ ({a, b, c, d} : Set V) ∧
      (G.Adj u v ∨ (u ∈ setNeighborhood G {a, c} ∧ v ∈ setNeighborhood G {a, c}))
  symm := ⟨fun _ _ ⟨hne, hu, hv, h⟩ ↦
    ⟨hne.symm, hv, hu, h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The simple-edge bipartite reduction connecting `N({a, c}) \ {b, d}` to `N({b, d}) \ {a, c}`
without placing common external neighbors `C` into the cover. -/
def bipartiteNoCommonDeskReducedGraph (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ u ∉ ({a, b, c, d} : Set V) ∧ v ∉ ({a, b, c, d} : Set V) ∧
      (G.Adj u v ∨
        (u ∈ setNeighborhood G {a, c} \ {b, d} ∧ v ∈ setNeighborhood G {b, d} \ {a, c}) ∨
        (u ∈ setNeighborhood G {b, d} \ {a, c} ∧ v ∈ setNeighborhood G {a, c} \ {b, d}))
  symm := ⟨by
    intro u v ⟨hne, hu, hv, h⟩
    refine ⟨hne.symm, hv, hu, ?_⟩
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h2.2, h2.1⟩)
    · exact Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Boolean adjacency predicate for the 8-vertex counterexample graph. -/
private def deskCounterexAdj8 (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 0 && b == 3) ||
  (a == 0 && b == 4) || (a == 2 && b == 5) ||
  (a == 1 && b == 6) || (a == 3 && b == 6) || (a == 1 && b == 7) || (a == 3 && b == 7)

/-- 8-vertex graph on `Fin 8` with generalized desk `(0, 1, 2, 3)` and disjoint external
neighborhoods `N({0, 2}) \ {1, 3} = {4, 5}` and `N({1, 3}) \ {0, 2} = {6, 7}`. -/
private def deskCounterexGraph8 : SimpleGraph (Fin 8) where
  Adj u v := deskCounterexAdj8 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelDeskCounterex8 :
    DecidableRel deskCounterexGraph8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (deskCounterexAdj8 u v = true))

/-- **Counterexample 1 to literal `main.tex:263`**: there exists a finite graph `G` with a
generalized desk `(a, b, c, d)` and disjoint external neighborhoods (`C = ∅`) such that
`G.vertexCoverNum ≠ (literalDeskReducedGraph G a b c d).vertexCoverNum + 2` (`4 ≠ 3`). -/
theorem generalizedDesk_literal_reduction_counterexample :
    ∃ (G : SimpleGraph (Fin 8)) (a b c d : Fin 8),
      IsGeneralizedDesk G a b c d ∧
      Disjoint (setNeighborhood G {a, c} \ {b, d}) (setNeighborhood G {b, d} \ {a, c}) ∧
      G.vertexCoverNum = 4 ∧
      (literalDeskReducedGraph G a b c d).vertexCoverNum + 2 = 3 ∧
      G.vertexCoverNum ≠ (literalDeskReducedGraph G a b c d).vertexCoverNum + 2 := by
  have hN0 : deskCounterexGraph8.neighborSet 0 = {1, 3, 4} := by
    ext x
    change deskCounterexAdj8 0 x = true ↔ _
    fin_cases x <;> decide
  have hN1 : deskCounterexGraph8.neighborSet 1 = {0, 2, 6, 7} := by
    ext x
    change deskCounterexAdj8 1 x = true ↔ _
    fin_cases x <;> decide
  have hN2 : deskCounterexGraph8.neighborSet 2 = {1, 3, 5} := by
    ext x
    change deskCounterexAdj8 2 x = true ↔ _
    fin_cases x <;> decide
  have hN3 : deskCounterexGraph8.neighborSet 3 = {0, 2, 6, 7} := by
    ext x
    change deskCounterexAdj8 3 x = true ↔ _
    fin_cases x <;> decide
  have hun02 : deskCounterexGraph8.neighborSet 0 ∪ deskCounterexGraph8.neighborSet 2 =
      {1, 3, 4, 5} := by
    rw [hN0, hN2]
    ext x; fin_cases x <;> simp
  have hgd : IsGeneralizedDesk deskCounterexGraph8 0 1 2 3 := by
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hN0]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN2]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN3]; norm_num [Set.encard_insert_of_notMem]
    · rw [hun02]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1, hN3, Set.sdiff_self]; simp
    · rw [hN1, hN3, Set.sdiff_self]; simp
  have hdisj : Disjoint (setNeighborhood deskCounterexGraph8 {0, 2} \ {1, 3})
      (setNeighborhood deskCounterexGraph8 {1, 3} \ {0, 2}) := by
    rw [setNeighborhood_pair, setNeighborhood_pair, hN0, hN1, hN2, hN3, Set.disjoint_left]
    intro x hx1 hx2
    fin_cases x <;> simp at hx1 hx2
  have hvc4 : deskCounterexGraph8.vertexCoverNum = 4 := by
    apply le_antisymm
    · have hcov : deskCounterexGraph8.IsVertexCover ({0, 2, 6, 7} : Set (Fin 8)) := by
        intro u v hadj
        change deskCounterexAdj8 u v = true at hadj
        revert u v hadj
        decide
      calc
        deskCounterexGraph8.vertexCoverNum ≤ ({0, 2, 6, 7} : Set (Fin 8)).encard :=
          hcov.vertexCoverNum_le
        _ = 4 := by norm_num [Set.encard_insert_of_notMem]
    · obtain ⟨S, hScard, hScov⟩ := deskCounterexGraph8.vertexCoverNum_exists
      rw [← hScard]
      have h04 : (0 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S := hScov (by decide)
      have h25 : (2 : Fin 8) ∈ S ∨ (5 : Fin 8) ∈ S := hScov (by decide)
      have h16 : (1 : Fin 8) ∈ S ∨ (6 : Fin 8) ∈ S := hScov (by decide)
      have h37 : (3 : Fin 8) ∈ S ∨ (7 : Fin 8) ∈ S := hScov (by decide)
      -- Partition `S` across the 4 disjoint pairs `{0, 4}`, `{2, 5}`, `{1, 6}`, `{3, 7}`.
      have hsub : (S ∩ {0, 4}) ∪ (S ∩ {2, 5}) ∪ (S ∩ {1, 6}) ∪ (S ∩ {3, 7}) ⊆ S := by
        intro x hx; simp only [Set.mem_union, Set.mem_inter_iff] at hx; tauto
      have hge1 : ∀ a b : Fin 8, a ∈ S ∨ b ∈ S → (1 : ℕ∞) ≤ (S ∩ {a, b}).encard := by
        intro a b hab
        rcases hab with ha | hb
        · exact (Set.encard_singleton a).symm.le.trans
            (Set.encard_le_encard (Set.singleton_subset_iff.mpr ⟨ha, Or.inl rfl⟩))
        · exact (Set.encard_singleton b).symm.le.trans
            (Set.encard_le_encard (Set.singleton_subset_iff.mpr ⟨hb, Or.inr rfl⟩))
      have hd12 : Disjoint (S ∩ {0, 4}) (S ∩ {2, 5}) := by
        rw [Set.disjoint_left]; rintro x ⟨_, hx1⟩ ⟨_, hx2⟩; fin_cases x <;> simp at hx1 hx2
      have hd12_3 : Disjoint ((S ∩ {0, 4}) ∪ (S ∩ {2, 5})) (S ∩ {1, 6}) := by
        rw [Set.disjoint_left]; rintro x (⟨_, hx1⟩ | ⟨_, hx1⟩) ⟨_, hx2⟩ <;>
          fin_cases x <;> simp at hx1 hx2
      have hd123_4 : Disjoint (((S ∩ {0, 4}) ∪ (S ∩ {2, 5})) ∪ (S ∩ {1, 6})) (S ∩ {3, 7}) := by
        rw [Set.disjoint_left]
        rintro x ((⟨_, hx1⟩ | ⟨_, hx1⟩) | ⟨_, hx1⟩) ⟨_, hx2⟩ <;>
          fin_cases x <;> simp at hx1 hx2
      calc
        (4 : ℕ∞) = 1 + 1 + 1 + 1 := by norm_num
        _ ≤ (S ∩ {0, 4}).encard + (S ∩ {2, 5}).encard +
              (S ∩ {1, 6}).encard + (S ∩ {3, 7}).encard :=
          add_le_add (add_le_add (add_le_add (hge1 0 4 h04) (hge1 2 5 h25)) (hge1 1 6 h16))
            (hge1 3 7 h37)
        _ = ((S ∩ {0, 4}) ∪ (S ∩ {2, 5}) ∪ (S ∩ {1, 6}) ∪ (S ∩ {3, 7})).encard := by
          rw [Set.encard_union_eq hd123_4, Set.encard_union_eq hd12_3, Set.encard_union_eq hd12]
        _ ≤ S.encard := Set.encard_le_encard hsub
  have hred3 : (literalDeskReducedGraph deskCounterexGraph8 0 1 2 3).vertexCoverNum + 2 = 3 := by
    have hred1 : (literalDeskReducedGraph deskCounterexGraph8 0 1 2 3).vertexCoverNum = 1 := by
      apply le_antisymm
      · have hcov : (literalDeskReducedGraph deskCounterexGraph8 0 1 2 3).IsVertexCover
            ({4} : Set (Fin 8)) := by
          intro u v hadj
          simp only [literalDeskReducedGraph, setNeighborhood_pair, hN0, hN2] at hadj
          change _ ∧ _ ∧ _ ∧ (deskCounterexAdj8 u v = true ∨ _) at hadj
          fin_cases u <;> fin_cases v <;> simp [deskCounterexAdj8] at hadj ⊢
        simpa using hcov.vertexCoverNum_le
      · obtain ⟨S, hScard, hScov⟩ :=
          (literalDeskReducedGraph deskCounterexGraph8 0 1 2 3).vertexCoverNum_exists
        rw [← hScard]
        have h45 : (literalDeskReducedGraph deskCounterexGraph8 0 1 2 3).Adj 4 5 := by
          refine ⟨by decide, by decide, by decide, Or.inr ⟨?_, ?_⟩⟩
          · rw [setNeighborhood_pair, hN0, hN2]; simp
          · rw [setNeighborhood_pair, hN0, hN2]; simp
        rcases hScov h45 with h4 | h5
        · exact (Set.encard_singleton (4 : Fin 8)).symm.le.trans
            (Set.encard_le_encard (Set.singleton_subset_iff.mpr h4))
        · exact (Set.encard_singleton (5 : Fin 8)).symm.le.trans
            (Set.encard_le_encard (Set.singleton_subset_iff.mpr h5))
    rw [hred1]
    norm_num
  refine ⟨deskCounterexGraph8, 0, 1, 2, 3, hgd, hdisj, hvc4, hred3, ?_⟩
  rw [hvc4, hred3]
  decide

/-- Boolean adjacency predicate for the 5-vertex wheel graph `W₄`. -/
private def wheelFourAdj (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 0 && b == 3) ||
  (a == 0 && b == 4) || (a == 1 && b == 4) || (a == 2 && b == 4) || (a == 3 && b == 4)

/-- 5-vertex wheel graph `W₄` on `Fin 5`: 4-cycle `0 - 1 - 2 - 3 - 0` plus hub `4` adjacent to
all four cycle vertices. -/
private def wheelFourGraph : SimpleGraph (Fin 5) where
  Adj u v := wheelFourAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelWheelFour :
    DecidableRel wheelFourGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (wheelFourAdj u v = true))

/-- **Counterexample 2 to `main.tex:263`**: on the 5-vertex wheel `W₄`, `(0, 1, 2, 3)` is a
classical (hence generalized) desk with common external neighbor `4`. Even after correcting
`N({a, c}) × N({a, c})` to simple bipartite edges between `N({a, c}) \ {b, d}` and
`N({b, d}) \ {a, c}`, omitting common-neighbor removal gives `0 + 2 = 2 ≠ 3 = W₄.vertexCoverNum`. -/
theorem generalizedDesk_bipartite_without_common_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (a b c d : Fin 5),
      IsDesk G a b c d ∧
      IsGeneralizedDesk G a b c d ∧
      G.vertexCoverNum = 3 ∧
      (bipartiteNoCommonDeskReducedGraph G a b c d).vertexCoverNum + 2 = 2 ∧
      G.vertexCoverNum ≠ (bipartiteNoCommonDeskReducedGraph G a b c d).vertexCoverNum + 2 := by
  have hN0 : wheelFourGraph.neighborSet 0 = {1, 3, 4} := by
    ext x; change wheelFourAdj 0 x = true ↔ _; fin_cases x <;> decide
  have hN1 : wheelFourGraph.neighborSet 1 = {0, 2, 4} := by
    ext x; change wheelFourAdj 1 x = true ↔ _; fin_cases x <;> decide
  have hN2 : wheelFourGraph.neighborSet 2 = {1, 3, 4} := by
    ext x; change wheelFourAdj 2 x = true ↔ _; fin_cases x <;> decide
  have hN3 : wheelFourGraph.neighborSet 3 = {0, 2, 4} := by
    ext x; change wheelFourAdj 3 x = true ↔ _; fin_cases x <;> decide
  have hdesk : IsDesk wheelFourGraph 0 1 2 3 := by
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hN0]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN0]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN2]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN2]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN3]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN3]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN0, hN2, Set.union_self]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1, hN3, Set.union_self]; norm_num [Set.encard_insert_of_notMem]
  have hvc3 : wheelFourGraph.vertexCoverNum = 3 := by
    apply le_antisymm
    · have hcov : wheelFourGraph.IsVertexCover ({0, 2, 4} : Set (Fin 5)) := by
        intro u v hadj
        change wheelFourAdj u v = true at hadj
        revert u v hadj
        decide
      calc
        wheelFourGraph.vertexCoverNum ≤ ({0, 2, 4} : Set (Fin 5)).encard := hcov.vertexCoverNum_le
        _ = 3 := by norm_num [Set.encard_insert_of_notMem]
    · obtain ⟨S, hScard, hScov⟩ := wheelFourGraph.vertexCoverNum_exists
      rw [← hScard]
      have h01 : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S := hScov (by decide)
      have h23 : (2 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S := hScov (by decide)
      have h3 : ∃ x y z : Fin 5, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
        by_cases h4 : (4 : Fin 5) ∈ S
        · rcases h01 with h0 | h1
          · rcases h23 with h2 | h3'
            · exact ⟨0, 2, 4, h0, h2, h4, by decide, by decide, by decide⟩
            · exact ⟨0, 3, 4, h0, h3', h4, by decide, by decide, by decide⟩
          · rcases h23 with h2 | h3'
            · exact ⟨1, 2, 4, h1, h2, h4, by decide, by decide, by decide⟩
            · exact ⟨1, 3, 4, h1, h3', h4, by decide, by decide, by decide⟩
        · have h0 : (0 : Fin 5) ∈ S := (hScov (by decide)).resolve_right h4
          have h1 : (1 : Fin 5) ∈ S := (hScov (by decide)).resolve_right h4
          have h2 : (2 : Fin 5) ∈ S := (hScov (by decide)).resolve_right h4
          exact ⟨0, 1, 2, h0, h1, h2, by decide, by decide, by decide⟩
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := h3
      have hsub : ({x, y, z} : Set (Fin 5)) ⊆ S := by
        rintro t (rfl | rfl | rfl) <;> assumption
      calc
        (3 : ℕ∞) = ({x, y, z} : Set (Fin 5)).encard := by
          rw [Set.encard_insert_of_notMem (by simp [hxy, hxz]),
            Set.encard_insert_of_notMem (by simp [hyz]), Set.encard_singleton]
          norm_num
        _ ≤ S.encard := Set.encard_le_encard hsub
  have hred0 : (bipartiteNoCommonDeskReducedGraph wheelFourGraph 0 1 2 3).vertexCoverNum = 0 := by
    rw [SimpleGraph.vertexCoverNum_eq_zero, SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v ⟨hne, hu, hv, _⟩
    fin_cases u <;> fin_cases v <;> simp at hne hu hv
  refine ⟨wheelFourGraph, 0, 1, 2, 3, hdesk, hdesk.isGeneralizedDesk, hvc3, ?_, ?_⟩
  · rw [hred0]; norm_num
  · rw [hvc3, hred0]; decide

/-- Boolean adjacency predicate for the 9-vertex strict-generalization witness. -/
private def strictGenDeskAdj9 (u v : Fin 9) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 0 && b == 3) ||
  (a == 0 && b == 4) || (a == 2 && b == 5) ||
  (a == 1 && b == 6) || (a == 3 && b == 6) ||
  (a == 1 && b == 7) || (a == 3 && b == 7) ||
  (a == 1 && b == 8) || (a == 3 && b == 8)

/-- 9-vertex graph witnessing that `IsGeneralizedDesk` strictly generalizes `IsDesk`:
`(0, 1, 2, 3)` is an induced 4-cycle where `0` and `2` have degree `3` (neighbors `4` and `5`),
while `1` and `3` have degree `5` (common external neighbors `6, 7, 8`). -/
private def strictGenDeskGraph9 : SimpleGraph (Fin 9) where
  Adj u v := strictGenDeskAdj9 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelStrictGenDesk9 :
    DecidableRel strictGenDeskGraph9.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (strictGenDeskAdj9 u v = true))

/-- **Non-vacuity & strictness witness**: there exists a non-degenerate graph containing a
generalized desk `(a, b, c, d)` (with `deg(b) = deg(d) = 5 > 4`) that is not a classical desk. -/
theorem generalizedDesk_strict_generalization_witness :
    ∃ (G : SimpleGraph (Fin 9)) (a b c d : Fin 9),
      IsGeneralizedDesk G a b c d ∧ ¬ IsDesk G a b c d := by
  have hN0 : strictGenDeskGraph9.neighborSet 0 = {1, 3, 4} := by
    ext x; change strictGenDeskAdj9 0 x = true ↔ _; fin_cases x <;> decide
  have hN1 : strictGenDeskGraph9.neighborSet 1 = {0, 2, 6, 7, 8} := by
    ext x; change strictGenDeskAdj9 1 x = true ↔ _; fin_cases x <;> decide
  have hN2 : strictGenDeskGraph9.neighborSet 2 = {1, 3, 5} := by
    ext x; change strictGenDeskAdj9 2 x = true ↔ _; fin_cases x <;> decide
  have hN3 : strictGenDeskGraph9.neighborSet 3 = {0, 2, 6, 7, 8} := by
    ext x; change strictGenDeskAdj9 3 x = true ↔ _; fin_cases x <;> decide
  have hun02 : strictGenDeskGraph9.neighborSet 0 ∪ strictGenDeskGraph9.neighborSet 2 =
      {1, 3, 4, 5} := by
    rw [hN0, hN2]
    ext x; fin_cases x <;> simp
  refine ⟨strictGenDeskGraph9, 0, 1, 2, 3, ?_, ?_⟩
  · refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hN0]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN2]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN3]; norm_num [Set.encard_insert_of_notMem]
    · rw [hun02]; norm_num [Set.encard_insert_of_notMem]
    · rw [hN1, hN3, Set.sdiff_self]; simp
    · rw [hN1, hN3, Set.sdiff_self]; simp
  · intro hdesk
    have hle := hdesk.hdeg_b_le
    rw [hN1] at hle
    have hcard : ({0, 2, 6, 7, 8} : Set (Fin 9)).encard = 5 := by
      norm_num [Set.encard_insert_of_notMem]
    rw [hcard] at hle
    have h54 : (5 : ℕ) ≤ 4 := by exact_mod_cast hle
    omega

end Papers.arxiv_2208_01119
