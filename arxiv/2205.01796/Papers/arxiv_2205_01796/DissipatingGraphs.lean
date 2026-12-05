module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.Defs
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.FlowSeparability
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases

/-!
# Dissipating Graphs and Exact Dissipation Numbers

This module formalizes finite and infinite-family graphs with finite dissipation number from
Section 3 and the diameter-case classifications in Section 4.3 and Section 5 of Fran Herr and
Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), under standard Lean axioms:

1. **Support-covering jump transport**: `dissipationNumber_eq_two_of_jumpGraph_eq_bot` and
   `dissipationNumber_eq_one_add_of_jumpEmbedding_support`.
2. **Concrete basic graphs**: exact dissipation numbers for `K_1..K_4` (`1, 2, 2, 4`), `twoK2`
   (`3`), `threeK2` (`3`), `pathGraph 3..5` (`2, 3, 4`), `cycleGraph 3..4` (`2, 4`),
   `diamondGraph` (`4`), `hShape` (`5`), `bowtieGraph` (`6`), and `c4PlusK2` (`7`).
3. **Infinite dissipating families**: `starGraph (0 : Fin (n + 1))` (`≤ 2`, `= 2` for `1 ≤ n`),
   `broomGraph n` (`≤ 3`, `= 3` for `1 ≤ n`), and `triStarLeaves n` (`≤ 3`, `= 3` for `1 ≤ n`).
4. **Diameter-case dissipating graphs**: `c4Leaf` (`5`), `almostPendant` (`4`), `eShape` (`5`),
   `diam4FiveEdgesA` (`6`), `diagSquareLeaf` (`5`), `diam3FiveEdgesB` (`4`),
   `diam3FiveEdgesC` (`5`), `weirdGraph2` (`6`), `diam3SixEdgesB` (`7`),
   `diam3SixEdgesC` (`6`), and `diam3SixEdgesD` (`6`).

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`):
  - Section 1 (`fig:jump_ex`): `c4PlusK2` (`d = 7`).
  - Section 3 (`fig:dissipating_graphs`): basic graphs and trees (`K_1..K_4`, `threeK2`,
    `twoK2`, `pathGraph 3..5`, `cycleGraph 3..4`, `diamondGraph`, `hShape`, `bowtieGraph`,
    `c4PlusK2`, `starGraph`, `broomGraph`, `triStarLeaves`, `c4Leaf`, `almostPendant`,
    `eShape`, `diam4FiveEdgesA`, `diagSquareLeaf`, `weirdGraph2`, `diam3SixEdgesB`,
    `diam3SixEdgesD`).
  - Section 4.3 (`fig:exception_family`, `fig:diam=3,4edges`, `fig: diam=3, 5 edges`,
    `fig:diam3-6edges`, `fig:diam4-5edges`, `fig:dissipate_diam2`): `broomGraph`,
    `triStarLeaves`, `almostPendant`, `eShape`, `diam4FiveEdgesA`, `diagSquareLeaf`,
    `diam3FiveEdgesB`, `diam3FiveEdgesC`, `diam3SixEdgesB`, `diam3SixEdgesC`,
    `diam3SixEdgesD`.
  - Section 5 (`Theorem: accumulating`): `K_1..K_4` finite-dissipation base cases.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset

public section

/-! ### 1. Dissipation Transport Along Jump Embeddings -/

section Transport

/-- If `G` has at least one edge and `G.jumpGraph = ⊥`, then `d(G) = 2`. -/
theorem dissipationNumber_eq_two_of_jumpGraph_eq_bot {V : Type*} [Nonempty V]
    {G : SimpleGraph V} (he : G.edgeSet.Nonempty) (hbot : G.jumpGraph = ⊥) :
    dissipationNumber G = 2 := by
  have : Nonempty G.edgeSet := he.to_subtype
  rw [dissipationNumber_succ G, hbot, dissipationNumber_bot]
  norm_num

/-- If `G` has at least one edge and `f : H ↪g G.jumpGraph` is an induced embedding from a
nonempty graph `H` covering all non-isolated vertices of `G.jumpGraph`, then
`d(G) = 1 + d(H)`. -/
theorem dissipationNumber_eq_one_add_of_jumpEmbedding_support {V W : Type*}
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (he : G.edgeSet.Nonempty) (f : H ↪g G.jumpGraph)
    (hsupp : ∀ e : G.edgeSet, (∃ e', G.jumpGraph.Adj e e') → ∃ w : W, f w = e) :
    dissipationNumber G = 1 + dissipationNumber H := by
  have : Nonempty G.edgeSet := he.to_subtype
  by_cases hJ : G.jumpGraph.edgeSet.Nonempty
  · have hmem_J : ∀ w : W, w ∈ H.support → f w ∈ G.jumpGraph.support := by
      intro w hw
      obtain ⟨w', hww'⟩ := H.mem_support.mp hw
      exact G.jumpGraph.mem_support.mpr ⟨f w', f.map_adj_iff.mpr hww'⟩
    have hinv_mem : ∀ e : G.jumpGraph.support,
        (hsupp e.1 (G.jumpGraph.mem_support.mp e.2)).choose ∈ H.support := by
      intro e
      have hspec := (hsupp e.1 (G.jumpGraph.mem_support.mp e.2)).choose_spec
      obtain ⟨e', hee'⟩ := G.jumpGraph.mem_support.mp e.2
      obtain ⟨w', hw'⟩ := hsupp e' ⟨e.1, hee'.symm⟩
      refine H.mem_support.mpr ⟨w', f.map_adj_iff.mp ?_⟩
      rwa [hspec, hw']
    let iso : H.induce H.support ≃g G.jumpGraph.induce G.jumpGraph.support :=
      { toFun := fun w ↦ ⟨f w.1, hmem_J w.1 w.2⟩
        invFun := fun e ↦
          ⟨(hsupp e.1 (G.jumpGraph.mem_support.mp e.2)).choose, hinv_mem e⟩
        left_inv := fun w ↦ Subtype.ext <| f.injective
          (hsupp (f w.1) (G.jumpGraph.mem_support.mp (hmem_J w.1 w.2))).choose_spec
        right_inv := fun e ↦ Subtype.ext
          (hsupp e.1 (G.jumpGraph.mem_support.mp e.2)).choose_spec
        map_rel_iff' := fun {_ _} ↦ f.map_adj_iff }
    have hiso_jj : G.jumpGraph.jumpGraph ≃g H.jumpGraph :=
      G.jumpGraph.jumpGraphSupportIso.symm.trans
        ((SimpleGraph.Iso.jumpGraph iso.symm).trans H.jumpGraphSupportIso)
    rw [dissipationNumber_succ G, dissipationNumber_succ G.jumpGraph,
      Papers.arxiv_2205_01796.Iso.dissipationNumber_eq hiso_jj, ← dissipationNumber_succ H]
  · have hGbot : G.jumpGraph = ⊥ := by
      ext e₁ e₂; simp only [bot_adj, iff_false]
      exact fun hadj ↦ hJ ⟨s(e₁, e₂), hadj⟩
    have hHbot : H = ⊥ := by
      ext w₁ w₂; simp only [bot_adj, iff_false]
      exact fun hadj ↦ hJ ⟨s(f w₁, f w₂), f.map_adj_iff.mpr hadj⟩
    rw [dissipationNumber_succ G, hGbot, dissipationNumber_bot, hHbot, dissipationNumber_bot]

/-- Any graph whose dissipation number is bounded by a natural number `k` dissipates. -/
theorem dissipates_of_dissipationNumber_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : dissipationNumber G ≤ k) : Dissipates G :=
  (dissipationNumber_ne_top_iff G).mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) h)

private lemma disjoint_sym2_iff {V : Type*} {a b c d : V} :
    Disjoint (s(a, b) : Set V) (s(c, d) : Set V) ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  rw [Set.disjoint_left]
  refine ⟨fun h ↦ ⟨fun hac ↦ h (Sym2.mem_mk_left a b) (hac ▸ Sym2.mem_mk_left c d),
      fun had ↦ h (Sym2.mem_mk_left a b) (had ▸ Sym2.mem_mk_right c d),
      fun hbc ↦ h (Sym2.mem_mk_right a b) (hbc ▸ Sym2.mem_mk_left c d),
      fun hbd ↦ h (Sym2.mem_mk_right a b) (hbd ▸ Sym2.mem_mk_right c d)⟩, ?_⟩
  rintro ⟨hac, had, hbc, hbd⟩ x hx1 hx2
  rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
    first | exact hac h | exact had h | exact hbc h | exact hbd h

private lemma dissipationNumber_eq_two_of_finBot {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (e : Fin (n + 1) × Fin (n + 1)) (he : G.Adj e.1 e.2)
    (hbot : ∀ a b c d : Fin (n + 1), G.Adj a b → G.Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d) :
    dissipationNumber G = 2 := by
  refine dissipationNumber_eq_two_of_jumpGraph_eq_bot ⟨s(e.1, e.2), he⟩ ?_
  ext ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
  induction z₁ using Sym2.ind with | _ a b =>
  induction z₂ using Sym2.ind with | _ c d =>
  simp only [bot_adj, iff_false, jumpGraph_adj, disjoint_sym2_iff]
  intro ⟨hac, had, hbc, hbd⟩
  rcases hbot a b c d hz₁ hz₂ with rfl | rfl | rfl | rfl <;> contradiction

private def finJumpEmb {m n : ℕ} {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin (m + 1))}
    (f : Fin (m + 1) → Fin (n + 1) × Fin (n + 1))
    (hf_adj : ∀ i, G.Adj (f i).1 (f i).2)
    (hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2))
    (hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ H.Adj i j) :
    H ↪g G.jumpGraph where
  toFun i := ⟨s((f i).1, (f i).2), hf_adj i⟩
  inj' i j hij := by by_contra hne; exact hf_inj i j hne (congrArg Subtype.val hij)
  map_rel_iff' {i j} := by
    change G.jumpGraph.Adj ⟨s((f i).1, (f i).2), hf_adj i⟩
      ⟨s((f j).1, (f j).2), hf_adj j⟩ ↔ H.Adj i j
    rw [jumpGraph_adj, disjoint_sym2_iff]
    exact hf_map i j

private lemma finJumpIso_eq {m n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {H : SimpleGraph (Fin (m + 1))} {d k : ℕ∞}
    (hd : dissipationNumber H = d) (hk : 1 + d = k)
    (f : Fin (m + 1) → Fin (n + 1) × Fin (n + 1))
    (hf_adj : ∀ i, G.Adj (f i).1 (f i).2)
    (hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2))
    (hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ H.Adj i j)
    (hsurj : ∀ u v : Fin (n + 1), G.Adj u v →
      ∃ i : Fin (m + 1), s((f i).1, (f i).2) = s(u, v)) :
    dissipationNumber G = k := by
  have h := dissipationNumber_eq_one_add_of_jumpEmbedding_support ⟨s((f 0).1, (f 0).2), hf_adj 0⟩
    (finJumpEmb f hf_adj hf_inj hf_map) fun ⟨z, hz⟩ _ ↦ by
      induction z using Sym2.ind with | _ u v =>
      obtain ⟨i, hi⟩ := hsurj u v hz
      exact ⟨i, Subtype.ext hi⟩
  rw [h, hd, hk]

private lemma finJumpDrop_eq {m n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {H : SimpleGraph (Fin (m + 1))} {d k : ℕ∞}
    (hd : dissipationNumber H = d) (hk : 1 + d = k)
    (a b : Fin (n + 1)) (f : Fin (m + 1) → Fin (n + 1) × Fin (n + 1))
    (hf_adj : ∀ i, G.Adj (f i).1 (f i).2)
    (hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2))
    (hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ H.Adj i j)
    (hcover : ∀ u v : Fin (n + 1), G.Adj u v →
      s(u, v) = s(a, b) ∨ ∃ i : Fin (m + 1), s((f i).1, (f i).2) = s(u, v))
    (hisol : ∀ x y : Fin (n + 1), G.Adj x y → x = a ∨ x = b ∨ y = a ∨ y = b) :
    dissipationNumber G = k := by
  have h := dissipationNumber_eq_one_add_of_jumpEmbedding_support ⟨s((f 0).1, (f 0).2), hf_adj 0⟩
    (finJumpEmb f hf_adj hf_inj hf_map) ?_
  · rw [h, hd, hk]
  rintro ⟨z, hz⟩ ⟨⟨z', hz'⟩, hadj⟩
  induction z using Sym2.ind with | _ u v =>
  induction z' using Sym2.ind with | _ x y =>
  rcases hcover u v hz with hdrop | ⟨i, hi⟩
  · exfalso
    rw [jumpGraph_adj, disjoint_sym2_iff] at hadj
    have huva : a ∈ s(u, v) := hdrop ▸ Sym2.mem_mk_left a b
    have huvb : b ∈ s(u, v) := hdrop ▸ Sym2.mem_mk_right a b
    rcases hisol x y hz' with rfl | rfl | rfl | rfl <;>
      first | (rcases Sym2.mem_iff.mp huva with rfl | rfl <;> tauto)
            | (rcases Sym2.mem_iff.mp huvb with rfl | rfl <;> tauto)
  · exact ⟨i, Subtype.ext hi⟩

end Transport

/-! ### 2. Concrete Basic Dissipating Graphs -/

section ConcreteBasic

/-- The `4`-vertex matching `2 K_2` (`0-1` and `2-3`). -/
@[expose] def twoK2 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem twoK2_adj {u v : Fin 4} :
    twoK2.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) := Iff.rfl
instance instDecidableRelTwoK2 : DecidableRel twoK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ twoK2_adj

/-- The `6`-vertex matching `3 K_2` (`0-1`, `2-3`, and `4-5`). -/
@[expose] def threeK2 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem threeK2_adj {u v : Fin 6} :
    threeK2.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5) := Iff.rfl
instance instDecidableRelThreeK2 : DecidableRel threeK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ threeK2_adj

/-- The `6`-vertex H-shaped tree (`0-1-2-3` with pendants `1-4` and `2-5`). -/
@[expose] def hShape : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem hShape_adj {u v : Fin 6} :
    hShape.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5) := Iff.rfl
instance instDecidableRelHShape : DecidableRel hShape.Adj :=
  fun _ _ ↦ decidable_of_iff' _ hShape_adj

/-- The `6`-vertex graph `C_4 + K_2` (`0-1-2-3-0` together with `4-5`). -/
@[expose] def c4PlusK2 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 0) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem c4PlusK2_adj {u v : Fin 6} :
    c4PlusK2.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(4, 5) := Iff.rfl
instance instDecidableRelC4PlusK2 : DecidableRel c4PlusK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ c4PlusK2_adj

/-- `d(K_1) = 1`. -/
theorem dissipationNumber_complete_one : dissipationNumber (⊤ : SimpleGraph (Fin 1)) = 1 := by
  rw [Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥, dissipationNumber_bot]

/-- `d(K_2) = 2`. -/
theorem dissipationNumber_complete_two : dissipationNumber (⊤ : SimpleGraph (Fin 2)) = 2 :=
  dissipationNumber_eq_two_of_finBot (0, 1) (by decide) (by decide)

/-- `d(K_3) = 2`. -/
theorem dissipationNumber_complete_three : dissipationNumber (⊤ : SimpleGraph (Fin 3)) = 2 :=
  dissipationNumber_eq_two_of_finBot (0, 1) (by decide) (by decide)

/-- `d(2 K_2) = 3`. -/
theorem dissipationNumber_twoK2 : dissipationNumber twoK2 = 3 :=
  finJumpIso_eq dissipationNumber_complete_two (by norm_num)
    ![(0, 1), (2, 3)] (by decide) (by decide) (by decide) (by decide)

/-- `d(3 K_2) = 3`. -/
theorem dissipationNumber_threeK2 : dissipationNumber threeK2 = 3 :=
  finJumpIso_eq dissipationNumber_complete_three (by norm_num)
    ![(0, 1), (2, 3), (4, 5)] (by decide) (by decide) (by decide) (by decide)

/-- `d(K_4) = 4`. -/
theorem dissipationNumber_complete_four : dissipationNumber (⊤ : SimpleGraph (Fin 4)) = 4 :=
  finJumpIso_eq dissipationNumber_threeK2 (by norm_num)
    ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    (by decide) (by decide) (by decide) (by decide)

/-- `d(P_3) = 2`. -/
theorem dissipationNumber_pathGraph_three : dissipationNumber (pathGraph 3) = 2 :=
  dissipationNumber_eq_two_of_finBot (0, 1) (by decide) (by decide)

/-- `d(P_4) = 3`. -/
theorem dissipationNumber_pathGraph_four : dissipationNumber (pathGraph 4) = 3 :=
  finJumpDrop_eq dissipationNumber_complete_two (by norm_num) 1 2
    ![(0, 1), (2, 3)] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(P_5) = 4`. -/
theorem dissipationNumber_pathGraph_five : dissipationNumber (pathGraph 5) = 4 :=
  finJumpIso_eq dissipationNumber_pathGraph_four (by norm_num)
    ![(2, 3), (0, 1), (3, 4), (1, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `d(C_3) = 2`. -/
theorem dissipationNumber_cycleGraph_three : dissipationNumber (cycleGraph 3) = 2 := by
  rw [cycleGraph_three_eq_top, dissipationNumber_complete_three]

/-- `d(C_4) = 4`. -/
theorem dissipationNumber_cycleGraph_four : dissipationNumber (cycleGraph 4) = 4 :=
  finJumpIso_eq dissipationNumber_twoK2 (by norm_num)
    ![(0, 1), (2, 3), (1, 2), (3, 0)] (by decide) (by decide) (by decide) (by decide)

/-- `d(diamondGraph) = 4`. -/
theorem dissipationNumber_diamondGraph : dissipationNumber diamondGraph = 4 :=
  finJumpDrop_eq dissipationNumber_twoK2 (by norm_num) 1 2
    ![(0, 1), (2, 3), (1, 3), (0, 2)] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(hShape) = 5`. -/
theorem dissipationNumber_hShape : dissipationNumber hShape = 5 :=
  finJumpDrop_eq dissipationNumber_cycleGraph_four (by norm_num) 1 2
    ![(0, 1), (2, 3), (1, 4), (2, 5)] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(bowtieGraph) = 6`. -/
theorem dissipationNumber_bowtieGraph : dissipationNumber bowtieGraph = 6 :=
  finJumpIso_eq dissipationNumber_hShape (by norm_num)
    ![(0, 2), (3, 4), (0, 1), (2, 3), (1, 2), (2, 4)]
    (by decide) (by decide) (by decide) (by decide)

/-- `d(c4PlusK2) = 7`. -/
theorem dissipationNumber_c4PlusK2 : dissipationNumber c4PlusK2 = 7 :=
  finJumpIso_eq dissipationNumber_bowtieGraph (by norm_num)
    ![(0, 1), (2, 3), (4, 5), (1, 2), (0, 3)] (by decide) (by decide) (by decide) (by decide)

end ConcreteBasic

/-! ### 3. Infinite Dissipating Families -/

section InfiniteFamilies

/-- The `n`-broom graph on `Fin (n + 3)`: path `0-1-2` together with `n` leaves `3..n+2`
attached to `0`. -/
@[expose] def broomGraph (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ (v = 1 ∨ 3 ≤ v.val)) ∨
    (v = 0 ∧ (u = 1 ∨ 3 ≤ u.val)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp] theorem broomGraph_adj {n : ℕ} {u v : Fin (n + 3)} :
    (broomGraph n).Adj u v ↔ u ≠ v ∧ ((u = 0 ∧ (v = 1 ∨ 3 ≤ v.val)) ∨
      (v = 0 ∧ (u = 1 ∨ 3 ≤ u.val)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) := Iff.rfl
instance instDecidableRelBroomGraph (n : ℕ) : DecidableRel (broomGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ broomGraph_adj

/-- The triangle-with-leaves graph on `Fin (n + 3)`: triangle `{0, 1, 2}` together with `n`
leaves `3..n+2` attached to `0`. -/
@[expose] def triStarLeaves (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (u = 0 ∧ 3 ≤ v.val) ∨ (v = 0 ∧ 3 ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp] theorem triStarLeaves_adj {n : ℕ} {u v : Fin (n + 3)} :
    (triStarLeaves n).Adj u v ↔ u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
      (u = 0 ∧ 3 ≤ v.val) ∨ (v = 0 ∧ 3 ≤ u.val)) := Iff.rfl
instance instDecidableRelTriStarLeaves (n : ℕ) : DecidableRel (triStarLeaves n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ triStarLeaves_adj

/-- The jump graph of any star graph `starGraph r` is edgeless (`⊥`). -/
theorem jumpGraph_starGraph_eq_bot {V : Type*} (r : V) : (starGraph r).jumpGraph = ⊥ := by
  ext ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
  simp only [bot_adj, iff_false, jumpGraph_adj, Set.disjoint_left]
  intro hdisj
  induction z₁ using Sym2.ind with | _ a b =>
  induction z₂ using Sym2.ind with | _ c d =>
  rw [mem_edgeSet, starGraph_adj] at hz₁ hz₂
  have hr₁ : r ∈ s(a, b) := by rcases hz₁.2 with rfl | rfl <;> simp
  have hr₂ : r ∈ s(c, d) := by rcases hz₂.2 with rfl | rfl <;> simp
  exact hdisj hr₁ hr₂

/-- Every nonempty star graph satisfies `d(starGraph r) ≤ 2`. -/
theorem dissipationNumber_starGraph_le_two {V : Type*} [Nonempty V] (r : V) :
    dissipationNumber (starGraph r) ≤ 2 := by
  by_cases hnt : Nontrivial V
  · obtain ⟨x, hxr⟩ := exists_ne r
    have he : (starGraph r).edgeSet.Nonempty :=
      ⟨s(r, x), starGraph_adj.mpr ⟨hxr.symm, Or.inl rfl⟩⟩
    exact le_of_eq
      (dissipationNumber_eq_two_of_jumpGraph_eq_bot he (jumpGraph_starGraph_eq_bot r))
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim (starGraph r) ⊥, dissipationNumber_bot]; norm_num

/-- Every nontrivial star graph has dissipation number `2`. -/
theorem dissipationNumber_starGraph_eq_two {V : Type*} [Nontrivial V] (r : V) :
    dissipationNumber (starGraph r) = 2 := by
  obtain ⟨x, hxr⟩ := exists_ne r
  have he : (starGraph r).edgeSet.Nonempty :=
    ⟨s(r, x), starGraph_adj.mpr ⟨hxr.symm, Or.inl rfl⟩⟩
  exact dissipationNumber_eq_two_of_jumpGraph_eq_bot he (jumpGraph_starGraph_eq_bot r)

/-- For every `n : ℕ`, `d(starGraph (0 : Fin (n + 1))) ≤ 2`. -/
theorem dissipationNumber_starGraph_le (n : ℕ) :
    dissipationNumber (starGraph (0 : Fin (n + 1))) ≤ 2 :=
  dissipationNumber_starGraph_le_two 0

/-- For `1 ≤ n`, `d(starGraph (0 : Fin (n + 1))) = 2`. -/
theorem dissipationNumber_starGraph_eq {n : ℕ} (hn : 1 ≤ n) :
    dissipationNumber (starGraph (0 : Fin (n + 1))) = 2 := by
  have : Nontrivial (Fin (n + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact dissipationNumber_starGraph_eq_two 0

/-- Every finite star graph `starGraph (0 : Fin (n + 1))` dissipates. -/
theorem dissipates_starGraph (n : ℕ) : Dissipates (starGraph (0 : Fin (n + 1))) :=
  dissipates_of_dissipationNumber_le (dissipationNumber_starGraph_le n)

private lemma dissipationNumber_starLeafFamily {n : ℕ} (G : SimpleGraph (Fin (n + 3)))
    (a b c : Fin (n + 3)) (hab : G.Adj a b) (ha3 : a.val < 3) (hb3 : b.val < 3)
    (hc3 : c.val < 3) (hac : a ≠ c) (hbc : b ≠ c)
    (hleaf : ∀ k : Fin (n + 3), 3 ≤ k.val → G.Adj c k)
    (hsupp : ∀ u v : Fin (n + 3), G.Adj u v →
      s(u, v) = s(a, b) ∨ (u = c ∧ 3 ≤ v.val) ∨ (v = c ∧ 3 ≤ u.val) ∨
      ∀ x y : Fin (n + 3), G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v) :
    dissipationNumber G = 1 + dissipationNumber (starGraph (0 : Fin (n + 1))) := by
  let f : Fin (n + 1) → Fin (n + 3) × Fin (n + 3) :=
    fun k ↦ if k = 0 then (a, b) else (c, ⟨k.val + 2, by omega⟩)
  have hf0 : f 0 = (a, b) := by simp [f]
  have hfne : ∀ {k : Fin (n + 1)}, k ≠ 0 → f k = (c, ⟨k.val + 2, by omega⟩) :=
    fun hk ↦ by simp [f, hk]
  have hval_ne : ∀ {k : Fin (n + 1)}, k ≠ 0 → k.val ≠ 0 :=
    fun hk h ↦ hk (Fin.ext (by simpa using h))
  have hf_adj : ∀ i, G.Adj (f i).1 (f i).2 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [hf0]; exact hab
    · have hi0 := hval_ne hi; rw [hfne hi]; exact hleaf _ (by dsimp; omega)
  have hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2) := by
    intro i j hij heq
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hij (hi.trans hj.symm)
    · subst hi; rw [hf0, hfne hj] at heq; dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, h⟩ <;> [exact hac rfl; exact hbc h]
    · subst hj; rw [hfne hi, hf0] at heq; dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h, _⟩ <;> [exact hac rfl; exact hbc h.symm]
    · have hi0 := hval_ne hi; have hj0 := hval_ne hj
      rw [hfne hi, hfne hj] at heq; dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · have := congrArg Fin.val h; dsimp at this; omega
  have hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ (starGraph (0 : Fin (n + 1))).Adj i j := by
    intro i j; rw [starGraph_adj]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp [f]
    · subst hi; have hj0 := hval_ne hj; rw [hf0, hfne hj]
      refine ⟨fun _ ↦ ⟨Ne.symm hj, Or.inl rfl⟩, fun _ ↦ ⟨hac, ?_, hbc, ?_⟩⟩ <;>
        exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    · subst hj; have hi0 := hval_ne hi; rw [hfne hi, hf0]
      refine ⟨fun _ ↦ ⟨hi, Or.inr rfl⟩, fun _ ↦ ⟨hac.symm, hbc.symm, ?_, ?_⟩⟩ <;>
        exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    · rw [hfne hi, hfne hj]; simp [hi, hj]
  refine dissipationNumber_eq_one_add_of_jumpEmbedding_support ⟨s(a, b), hab⟩
    (finJumpEmb f hf_adj hf_inj hf_map) ?_
  rintro ⟨z, hz⟩ ⟨⟨z', hz'⟩, hadj⟩
  induction z using Sym2.ind with | _ u v =>
  induction z' using Sym2.ind with | _ x y =>
  rcases hsupp u v hz with hsab | ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | hisol
  · exact ⟨0, Subtype.ext (by change s((f 0).1, (f 0).2) = s(u, v); rw [hf0, hsab])⟩
  · have hne : (⟨v.val - 2, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
    exact ⟨⟨v.val - 2, by omega⟩, Subtype.ext (by
      change s((f _).1, (f _).2) = s(u, v); rw [hfne hne]
      exact congrArg (s(u, ·)) (Fin.ext (by dsimp; omega)))⟩
  · have hne : (⟨u.val - 2, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
    exact ⟨⟨u.val - 2, by omega⟩, Subtype.ext (by
      change s((f _).1, (f _).2) = s(u, v); rw [hfne hne]
      exact (congrArg (s(v, ·)) (Fin.ext (by dsimp; omega))).trans Sym2.eq_swap)⟩
  · exfalso; rw [jumpGraph_adj, disjoint_sym2_iff] at hadj
    rcases hisol x y hz' with rfl | rfl | rfl | rfl <;> tauto

/-- Exact jump recurrence `d(broomGraph n) = 1 + d(starGraph (0 : Fin (n + 1)))`. -/
theorem dissipationNumber_broomGraph_eq_one_add (n : ℕ) :
    dissipationNumber (broomGraph n) =
      1 + dissipationNumber (starGraph (0 : Fin (n + 1))) := by
  let a : Fin (n + 3) := ⟨1, by omega⟩
  let b : Fin (n + 3) := ⟨2, by omega⟩
  let c : Fin (n + 3) := ⟨0, by omega⟩
  have h12 : (broomGraph n).Adj a b := by
    refine ⟨by simp [a, b, Fin.ext_iff], Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩ <;>
      exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  refine dissipationNumber_starLeafFamily (broomGraph n) a b c h12
    (by simp [a]) (by simp [b]) (by simp [c]) (by simp [a, c]) (by simp [b, c]) ?_ ?_
  · intro k hk
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [c] at this; omega,
      Or.inl ⟨Fin.ext rfl, Or.inr hk⟩⟩
  · intro u v huv
    rcases huv.2 with ⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inr fun x y hxy ↦ ?_))
      rcases hxy.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · refine Or.inr (Or.inr (Or.inr fun x y hxy ↦ ?_))
      rcases hxy.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩))
    · exact Or.inl (by simp [a, b, Fin.ext_iff])
    · exact Or.inl (by rw [Sym2.eq_swap]; simp [a, b, Fin.ext_iff])

/-- For every `n : ℕ`, `d(broomGraph n) ≤ 3`. -/
theorem dissipationNumber_broomGraph_le (n : ℕ) : dissipationNumber (broomGraph n) ≤ 3 := by
  rw [dissipationNumber_broomGraph_eq_one_add]
  calc (1 : ℕ∞) + dissipationNumber (starGraph (0 : Fin (n + 1))) ≤ 1 + 2 :=
      add_le_add_right (dissipationNumber_starGraph_le n) 1
    _ = 3 := by norm_num

/-- For `1 ≤ n`, `d(broomGraph n) = 3`. -/
theorem dissipationNumber_broomGraph_eq {n : ℕ} (hn : 1 ≤ n) :
    dissipationNumber (broomGraph n) = 3 := by
  rw [dissipationNumber_broomGraph_eq_one_add, dissipationNumber_starGraph_eq hn]; norm_num

/-- Every `broomGraph n` dissipates. -/
theorem dissipates_broomGraph (n : ℕ) : Dissipates (broomGraph n) :=
  dissipates_of_dissipationNumber_le (dissipationNumber_broomGraph_le n)

private lemma triStarLeaves_hit {n : ℕ} {p q x y : Fin (n + 3)} (hp0 : p.val = 0)
    (hq3 : q.val < 3) (hpq : (triStarLeaves n).Adj p q) (hxy : (triStarLeaves n).Adj x y) :
    x = p ∨ x = q ∨ y = p ∨ y = q := by
  rcases hpq.2 with ⟨_, _⟩ | ⟨_, hq⟩ | ⟨hq0, _⟩
  · have hpqn : p.val ≠ q.val := fun h ↦ hpq.1 (Fin.ext h)
    rcases hxy.2 with ⟨hx3, hy3⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hxyn : x.val ≠ y.val := fun h ↦ hxy.1 (Fin.ext h)
      have h : x.val = p.val ∨ x.val = q.val ∨ y.val = p.val ∨ y.val = q.val := by omega
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    · exact Or.inl (Fin.ext hp0.symm)
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hp0.symm)))
  · omega
  · omega

/-- Exact jump recurrence `d(triStarLeaves n) = 1 + d(starGraph (0 : Fin (n + 1)))`. -/
theorem dissipationNumber_triStarLeaves_eq_one_add (n : ℕ) :
    dissipationNumber (triStarLeaves n) =
      1 + dissipationNumber (starGraph (0 : Fin (n + 1))) := by
  let a : Fin (n + 3) := ⟨1, by omega⟩
  let b : Fin (n + 3) := ⟨2, by omega⟩
  let c : Fin (n + 3) := ⟨0, by omega⟩
  have h12 : (triStarLeaves n).Adj a b :=
    ⟨by simp [a, b, Fin.ext_iff], Or.inl ⟨by simp [a], by simp [b]⟩⟩
  refine dissipationNumber_starLeafFamily (triStarLeaves n) a b c h12
    (by simp [a]) (by simp [b]) (by simp [c]) (by simp [a, c]) (by simp [b, c]) ?_ ?_
  · intro k hk
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [c] at this; omega,
      Or.inr (Or.inl ⟨Fin.ext rfl, hk⟩)⟩
  · intro u v huv
    rcases huv.2 with ⟨hu3, hv3⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · have hne : u.val ≠ v.val := fun h ↦ huv.1 (Fin.ext h)
      have hc : (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
          u.val = 0 ∨ v.val = 0 := by omega
      rcases hc with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩ | hu0 | hv0
      · exact Or.inl (congrArg₂ Sym2.mk (Fin.ext (by simpa [a])) (Fin.ext (by simpa [b])))
      · exact Or.inl (Sym2.eq_swap.trans
          (congrArg₂ Sym2.mk (Fin.ext (by simpa [a])) (Fin.ext (by simpa [b]))))
      · exact Or.inr (Or.inr (Or.inr fun x y hxy ↦ triStarLeaves_hit hu0 hv3 huv hxy))
      · refine Or.inr (Or.inr (Or.inr fun x y hxy ↦ ?_))
        rcases triStarLeaves_hit hv0 hu3 huv.symm hxy with h | h | h | h <;> tauto
    · exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩))

/-- For every `n : ℕ`, `d(triStarLeaves n) ≤ 3`. -/
theorem dissipationNumber_triStarLeaves_le (n : ℕ) : dissipationNumber (triStarLeaves n) ≤ 3 := by
  rw [dissipationNumber_triStarLeaves_eq_one_add]
  calc (1 : ℕ∞) + dissipationNumber (starGraph (0 : Fin (n + 1))) ≤ 1 + 2 :=
      add_le_add_right (dissipationNumber_starGraph_le n) 1
    _ = 3 := by norm_num

/-- For `1 ≤ n`, `d(triStarLeaves n) = 3`. -/
theorem dissipationNumber_triStarLeaves_eq {n : ℕ} (hn : 1 ≤ n) :
    dissipationNumber (triStarLeaves n) = 3 := by
  rw [dissipationNumber_triStarLeaves_eq_one_add, dissipationNumber_starGraph_eq hn]; norm_num

/-- Every `triStarLeaves n` dissipates. -/
theorem dissipates_triStarLeaves (n : ℕ) : Dissipates (triStarLeaves n) :=
  dissipates_of_dissipationNumber_le (dissipationNumber_triStarLeaves_le n)

end InfiniteFamilies

/-! ### 4. Diameter-Case Small Dissipating Graphs -/

section SmallDiameterCases

/-- The `5`-vertex graph `C_4` with a single leaf (`0-1-2-3-0` and `2-4`). -/
@[expose] def c4Leaf : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 0) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem c4Leaf_adj {u v : Fin 5} :
    c4Leaf.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(2, 4) := Iff.rfl
instance instDecidableRelC4Leaf : DecidableRel c4Leaf.Adj :=
  fun _ _ ↦ decidable_of_iff' _ c4Leaf_adj

/-- The `5`-vertex "almost pendant" graph (`0-1-2-3` with `1-4` and `2-4`). -/
@[expose] def almostPendant : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem almostPendant_adj {u v : Fin 5} :
    almostPendant.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) := Iff.rfl
instance instDecidableRelAlmostPendant : DecidableRel almostPendant.Adj :=
  fun _ _ ↦ decidable_of_iff' _ almostPendant_adj

/-- The `6`-vertex E-shape tree (`0-1-2-3-4` with central pendant `2-5`). -/
@[expose] def eShape : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(2, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem eShape_adj {u v : Fin 6} :
    eShape.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(2, 5) := Iff.rfl
instance instDecidableRelEShape : DecidableRel eShape.Adj :=
  fun _ _ ↦ decidable_of_iff' _ eShape_adj

/-- The `6`-vertex diameter-`4`, `5`-edge tree (`0-1-2-3-4` with off-center pendant `3-5`). -/
@[expose] def diam4FiveEdgesA : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam4FiveEdgesA_adj {u v : Fin 6} :
    diam4FiveEdgesA.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 5) := Iff.rfl
instance instDecidableRelDiam4FiveEdgesA : DecidableRel diam4FiveEdgesA.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam4FiveEdgesA_adj

/-- The `5`-vertex diagonal square with leaf at `0` (`0-1-2-3-0`, `0-2`, `0-4`). -/
@[expose] def diagSquareLeaf : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diagSquareLeaf_adj {u v : Fin 5} :
    diagSquareLeaf.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 4) := Iff.rfl
instance instDecidableRelDiagSquareLeaf : DecidableRel diagSquareLeaf.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diagSquareLeaf_adj

/-- The `5`-vertex triangle with length-`2` tail (`0-1-2-3`, `0-4`, `1-4`). -/
@[expose] def diam3FiveEdgesB : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam3FiveEdgesB_adj {u v : Fin 5} :
    diam3FiveEdgesB.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) := Iff.rfl
instance instDecidableRelDiam3FiveEdgesB : DecidableRel diam3FiveEdgesB.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3FiveEdgesB_adj

/-- The `5`-vertex diameter-`3`, `5`-edge graph (`0-1-2-3` with `0-4` and `2-4`). -/
@[expose] def diam3FiveEdgesC : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam3FiveEdgesC_adj {u v : Fin 5} :
    diam3FiveEdgesC.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4) := Iff.rfl
instance instDecidableRelDiam3FiveEdgesC : DecidableRel diam3FiveEdgesC.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3FiveEdgesC_adj

/-- The `6`-vertex triangle `{1, 2, 5}` with leaves `0-1`, `1-4`, and `2-3`. -/
@[expose] def weirdGraph2 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(2, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem weirdGraph2_adj {u v : Fin 6} :
    weirdGraph2.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(2, 5) := Iff.rfl
instance instDecidableRelWeirdGraph2 : DecidableRel weirdGraph2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ weirdGraph2_adj

/-- The `6`-vertex diameter-`3`, `6`-edge graph (`0-1-2-3` with `0-4`, `1-4`, `1-5`). -/
@[expose] def diam3SixEdgesB : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam3SixEdgesB_adj {u v : Fin 6} :
    diam3SixEdgesB.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) := Iff.rfl
instance instDecidableRelDiam3SixEdgesB : DecidableRel diam3SixEdgesB.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3SixEdgesB_adj

/-- The `6`-vertex diameter-`3`, `6`-edge graph (`0-1-2-3` with `1-4`, `2-4`, `1-5`). -/
@[expose] def diam3SixEdgesC : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(1, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam3SixEdgesC_adj {u v : Fin 6} :
    diam3SixEdgesC.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(1, 5) := Iff.rfl
instance instDecidableRelDiam3SixEdgesC : DecidableRel diam3SixEdgesC.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3SixEdgesC_adj

/-- The `5`-vertex diameter-`3`, `6`-edge graph (`0-1-2-3` with `0-4`, `1-4`, `2-4`). -/
@[expose] def diam3SixEdgesD : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem diam3SixEdgesD_adj {u v : Fin 5} :
    diam3SixEdgesD.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 4) := Iff.rfl
instance instDecidableRelDiam3SixEdgesD : DecidableRel diam3SixEdgesD.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diam3SixEdgesD_adj

/-- `d(c4Leaf) = 5`. -/
theorem dissipationNumber_c4Leaf : dissipationNumber c4Leaf = 5 :=
  finJumpIso_eq dissipationNumber_pathGraph_five (by norm_num)
    ![(2, 3), (0, 1), (2, 4), (3, 0), (1, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `d(almostPendant) = 4`. -/
theorem dissipationNumber_almostPendant : dissipationNumber almostPendant = 4 :=
  finJumpDrop_eq dissipationNumber_pathGraph_four (by norm_num) 1 2
    ![(1, 4), (2, 3), (0, 1), (2, 4)] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(eShape) = 5`. -/
theorem dissipationNumber_eShape : dissipationNumber eShape = 5 :=
  finJumpIso_eq dissipationNumber_almostPendant (by norm_num)
    ![(2, 3), (0, 1), (3, 4), (1, 2), (2, 5)] (by decide) (by decide) (by decide) (by decide)

/-- `d(diam4FiveEdgesA) = 6`. -/
theorem dissipationNumber_diam4FiveEdgesA : dissipationNumber diam4FiveEdgesA = 6 :=
  finJumpIso_eq dissipationNumber_c4Leaf (by norm_num)
    ![(1, 2), (3, 4), (0, 1), (3, 5), (2, 3)] (by decide) (by decide) (by decide) (by decide)

/-- `d(diagSquareLeaf) = 5`. -/
theorem dissipationNumber_diagSquareLeaf : dissipationNumber diagSquareLeaf = 5 :=
  finJumpDrop_eq dissipationNumber_pathGraph_five (by norm_num) 0 2
    ![(0, 1), (2, 3), (0, 4), (1, 2), (3, 0)]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(diam3FiveEdgesB) = 4`. -/
theorem dissipationNumber_diam3FiveEdgesB : dissipationNumber diam3FiveEdgesB = 4 :=
  finJumpIso_eq (dissipationNumber_broomGraph_eq (n := 2) (by decide)) (by norm_num)
    ![(2, 3), (0, 4), (1, 2), (0, 1), (1, 4)] (by decide) (by decide) (by decide) (by decide)

/-- `d(diam3FiveEdgesC) = 5`. -/
theorem dissipationNumber_diam3FiveEdgesC : dissipationNumber diam3FiveEdgesC = 5 := by
  let perm : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 1, 2, 4, 3], invFun := ![0, 1, 2, 4, 3],
      left_inv := by decide, right_inv := by decide }
  let iso : c4Leaf ≃g diam3FiveEdgesC := { toEquiv := perm, map_rel_iff' := by decide }
  rw [← Papers.arxiv_2205_01796.Iso.dissipationNumber_eq iso, dissipationNumber_c4Leaf]

/-- `d(weirdGraph2) = 6`. -/
theorem dissipationNumber_weirdGraph2 : dissipationNumber weirdGraph2 = 6 :=
  finJumpDrop_eq dissipationNumber_c4Leaf (by norm_num) 1 2
    ![(2, 5), (0, 1), (2, 3), (1, 4), (1, 5)]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(diam3SixEdgesB) = 7`. -/
theorem dissipationNumber_diam3SixEdgesB : dissipationNumber diam3SixEdgesB = 7 :=
  finJumpIso_eq dissipationNumber_weirdGraph2 (by norm_num)
    ![(0, 1), (2, 3), (0, 4), (1, 2), (1, 4), (1, 5)]
    (by decide) (by decide) (by decide) (by decide)

/-- `d(diam3SixEdgesC) = 6`. -/
theorem dissipationNumber_diam3SixEdgesC : dissipationNumber diam3SixEdgesC = 6 :=
  finJumpDrop_eq dissipationNumber_c4Leaf (by norm_num) 1 2
    ![(2, 4), (0, 1), (2, 3), (1, 5), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `d(diam3SixEdgesD) = 6`. -/
theorem dissipationNumber_diam3SixEdgesD : dissipationNumber diam3SixEdgesD = 6 :=
  finJumpIso_eq dissipationNumber_eShape (by norm_num)
    ![(2, 4), (0, 1), (2, 3), (0, 4), (1, 2), (1, 4)]
    (by decide) (by decide) (by decide) (by decide)

end SmallDiameterCases

end

end Papers.arxiv_2205_01796
