module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2212_12630.Defs

import Mathlib.Tactic.Abel

/-!
# Cyclic Structure of $\mathrm{Cyclic}(43)$ and Exoo's 42-Vertex Graph $\mathrm{Exoo}(42)$

This module formalizes Section 1 of `arXiv:2212.12630`:
- Characterization of the minor-arc distance `ZMod.cyclicDist` on `ZMod 43` as the unique
  length `m ∈ {1, …, 21}` matching `±(a - b)` modulo `43`, and as `min |a - b| (43 - |a - b|)`.
- Partition of `{1, …, 21}` into `redLengths` (11 lengths) and `blueLengths` (10 lengths),
  complementarity of `cyclic43Red` and `cyclic43Blue`, and translation/reflection invariance.
- Proposition 1.1 (`\label{2.1}`): the 43 canonical red 5-cliques `cyclicRedK5 i` in
  `cyclic43Red` and their distinctness.
- Section 1.2 and Lemma 1.1 (`\label{colourChanges43RedK5Removed}`): properties of the 16
  colour-changed edges, complementarity of `exoo43Red`/`exoo43Blue` and `exoo42Red`/`exoo42Blue`,
  vertex-count lemma `card_exoo42Vertex` (`42` vertices in `Exoo(42)`), and disruption of all 43
  canonical red 5-cliques upon deleting `0` and recolouring those 16 edges.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### Section 1.1: Cyclic Distance and Partition of Edge Lengths in $\mathrm{Cyclic}(43)$ -/

private lemma cyclicDist_sub_zero_aux (a b : ZMod 43) :
    ZMod.cyclicDist (a - b) 0 = ZMod.cyclicDist a b := by
  simpa using (ZMod.cyclicDist_add_right (a - b) 0 b).symm

/-- For distinct vertices `a ≠ b` in `ZMod 43`, `ZMod.cyclicDist a b` is the unique integer
`m ∈ {1, …, 21}` such that `a - b ≡ m (mod 43)` or `b - a ≡ m (mod 43)`. -/
theorem cyclicDist_unique_spec {a b : ZMod 43} (hab : a ≠ b) :
    (ZMod.cyclicDist a b ∈ Finset.Icc 1 21 ∧
      (a - b = (ZMod.cyclicDist a b : ZMod 43) ∨ b - a = (ZMod.cyclicDist a b : ZMod 43))) ∧
    ∀ m ∈ Finset.Icc (1 : ℕ) 21,
      (a - b = (m : ZMod 43) ∨ b - a = (m : ZMod 43)) → m = ZMod.cyclicDist a b := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Finset.mem_Icc]
    refine ⟨(ZMod.cyclicDist_pos_iff a b).mpr hab, ?_⟩
    exact Nat.le_trans (ZMod.cyclicDist_le_half a b) (by decide)
  · rw [ZMod.cyclicDist_eq_min_val]
    by_cases hle : (a - b).val ≤ (b - a).val
    · left
      rw [Nat.min_eq_left hle, ZMod.natCast_zmod_val]
    · right
      rw [Nat.min_eq_right (Nat.le_of_not_ge hle), ZMod.natCast_zmod_val]
  · intro m hm heq
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < 43 := Nat.lt_of_le_of_lt hm.2 (by decide)
    have hcast : ZMod.cyclicDist (m : ZMod 43) 0 = m := by
      rw [ZMod.cyclicDist_natCast_eq_min hm_lt]
      exact Nat.min_eq_left (by omega)
    rcases heq with h1 | h2
    · rw [← hcast, ← h1, cyclicDist_sub_zero_aux]
    · rw [← hcast, ← h2, cyclicDist_sub_zero_aux, ZMod.cyclicDist_comm]

private lemma val_sub_eq_of_le {a b : ZMod 43} (hle : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  have ha : a.val < 43 := ZMod.val_lt a
  have hab : (a - b).val < 43 := ZMod.val_lt (a - b)
  have h1 : ((a - b).val + b.val) % 43 = a.val := by
    rw [← ZMod.val_add, sub_add_cancel]
  have hsum : (a - b).val + b.val < 86 := by omega
  omega

private lemma val_sub_eq_of_lt {a b : ZMod 43} (hlt : a.val < b.val) :
    (a - b).val = 43 - (b.val - a.val) := by
  have hb : b.val < 43 := ZMod.val_lt b
  have hab : (a - b).val < 43 := ZMod.val_lt (a - b)
  have h1 : ((a - b).val + b.val) % 43 = a.val := by
    rw [← ZMod.val_add, sub_add_cancel]
  have hsum : (a - b).val + b.val < 86 := by omega
  omega

/-- `ZMod.cyclicDist a b` equals `min (Nat.dist a.val b.val) (43 - Nat.dist a.val b.val)`. -/
theorem cyclicDist_eq_min_dist_nat (a b : ZMod 43) :
    ZMod.cyclicDist a b = min (Nat.dist a.val b.val) (43 - Nat.dist a.val b.val) := by
  rw [ZMod.cyclicDist_eq_min_val]
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · have hdist : Nat.dist a.val b.val = b.val - a.val := Nat.dist_eq_sub_of_le hlt.le
    rw [val_sub_eq_of_lt hlt, val_sub_eq_of_le hlt.le, hdist, Nat.min_comm]
  · obtain rfl := ZMod.val_injective 43 heq
    simp [Nat.dist_self]
  · have hdist : Nat.dist a.val b.val = a.val - b.val := by
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hgt.le]
    rw [val_sub_eq_of_le hgt.le, val_sub_eq_of_lt hgt, hdist]

/-- `redLengths` and `blueLengths` are disjoint. -/
theorem disjoint_redLengths_blueLengths : Disjoint redLengths blueLengths := by
  decide

/-- The union of `redLengths` and `blueLengths` is `{1, …, 21}`. -/
theorem redLengths_union_blueLengths : redLengths ∪ blueLengths = Finset.Icc 1 21 := by
  decide

/-- `redLengths` contains 11 lengths. -/
theorem card_redLengths : redLengths.card = 11 := by
  decide

/-- `blueLengths` contains 10 lengths. -/
theorem card_blueLengths : blueLengths.card = 10 := by
  decide

/-- An edge length `d ∈ {1, …, 21}` is a blue-length iff it is not a red-length. -/
theorem mem_blueLengths_iff_not_mem_redLengths {d : ℕ} (hd : d ∈ Finset.Icc 1 21) :
    d ∈ blueLengths ↔ d ∉ redLengths := by
  rw [← redLengths_union_blueLengths, Finset.mem_union] at hd
  have hdisj := Finset.disjoint_left.mp disjoint_redLengths_blueLengths
  exact ⟨fun hb hr ↦ hdisj hr hb, fun hnr ↦ hd.resolve_left hnr⟩

/-- Explicit enumeration of the 20 blue jumps in `ZMod 43`. -/
theorem blueJumps_eq :
    blueJumps =
      ({3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40} :
        Finset (ZMod 43)) := by
  decide

/-- `cyclic43Blue` is the graph complement of `cyclic43Red`. -/
theorem cyclic43Blue_eq_compl : cyclic43Blue = cyclic43Redᶜ := by
  ext a b
  rw [SimpleGraph.compl_adj, cyclic43Blue_adj_iff, cyclic43Red_adj_iff]
  by_cases hab : a = b
  · subst hab
    rw [ZMod.cyclicDist_self, blueLengths_def]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd rfl h.1⟩
  · have hd := (cyclicDist_unique_spec hab).1.1
    rw [mem_blueLengths_iff_not_mem_redLengths hd]
    exact ⟨fun h ↦ ⟨hab, h⟩, And.right⟩

/-- `cyclic43Red` is the graph complement of `cyclic43Blue`. -/
theorem cyclic43Red_eq_compl : cyclic43Red = cyclic43Blueᶜ := by
  rw [cyclic43Blue_eq_compl, compl_compl]

/-- Right translation by `d` preserves adjacency in `cyclic43Red`. -/
theorem cyclic43Red_adj_add_right (a b d : ZMod 43) :
    cyclic43Red.Adj (a + d) (b + d) ↔ cyclic43Red.Adj a b := by
  rw [cyclic43Red_adj_iff, cyclic43Red_adj_iff, ZMod.cyclicDist_add_right]

/-- Right translation by `d` preserves adjacency in `cyclic43Blue`. -/
theorem cyclic43Blue_adj_add_right (a b d : ZMod 43) :
    cyclic43Blue.Adj (a + d) (b + d) ↔ cyclic43Blue.Adj a b := by
  rw [cyclic43Blue_adj_iff, cyclic43Blue_adj_iff, ZMod.cyclicDist_add_right]

/-- Negation preserves adjacency in `cyclic43Red`. -/
theorem cyclic43Red_adj_neg (a b : ZMod 43) :
    cyclic43Red.Adj (-a) (-b) ↔ cyclic43Red.Adj a b := by
  rw [cyclic43Red_adj_iff, cyclic43Red_adj_iff, ZMod.cyclicDist_neg_neg]

/-- Negation preserves adjacency in `cyclic43Blue`. -/
theorem cyclic43Blue_adj_neg (a b : ZMod 43) :
    cyclic43Blue.Adj (-a) (-b) ↔ cyclic43Blue.Adj a b := by
  rw [cyclic43Blue_adj_iff, cyclic43Blue_adj_iff, ZMod.cyclicDist_neg_neg]

/-! ### Proposition 1.1 (`\label{2.1}`): The 43 Canonical Red $K_5$'s in $\mathrm{Cyclic}(43)$ -/

/-- Shifting the index of `cyclicRedK5` by `d` translates the vertex set by `· + d`. -/
theorem cyclicRedK5_add (i d : ZMod 43) :
    cyclicRedK5 (i + d) = (cyclicRedK5 i).image (· + d) := by
  simp only [cyclicRedK5_def, Finset.image_insert, Finset.image_singleton, add_right_comm]

/-- Negating `cyclicRedK5 0` yields `cyclicRedK5 41`. -/
theorem cyclicRedK5_neg_zero : (cyclicRedK5 0).image (-·) = cyclicRedK5 41 := by
  decide

/-- Each canonical 5-subset `cyclicRedK5 i` has cardinality `5`. -/
theorem card_cyclicRedK5 (i : ZMod 43) : (cyclicRedK5 i).card = 5 := by
  have h0 : (cyclicRedK5 0).card = 5 := by decide
  have hi : cyclicRedK5 i = (cyclicRedK5 0).image (· + i) := by
    simpa using cyclicRedK5_add 0 i
  rw [hi, Finset.card_image_of_injective _ (add_left_injective i), h0]

/-- Proposition 1.1 (`\label{2.1}`): for every `i : ZMod 43`, `cyclicRedK5 i` is a 5-clique in
`cyclic43Red`. -/
theorem isNClique_cyclicRedK5 (i : ZMod 43) : cyclic43Red.IsNClique 5 (cyclicRedK5 i) := by
  have h0 : cyclic43Red.IsNClique 5 (cyclicRedK5 0) := by
    refine ⟨?_, by decide⟩
    decide
  have hi : cyclicRedK5 i = (cyclicRedK5 0).image (· + i) := by
    simpa using cyclicRedK5_add 0 i
  rw [hi]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg (· + i) h)
    exact (cyclic43Red_adj_add_right u v i).mpr (h0.1 hu hv huv)
  · rw [Finset.card_image_of_injective _ (add_left_injective i)]
    exact h0.2

private lemma mem_image_add_right_iff {s : Finset (ZMod 43)} (a i : ZMod 43) :
    a + i ∈ s.image (· + i) ↔ a ∈ s := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨b, hb, hbi⟩ ↦ add_right_cancel hbi ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma cyclicRedK5_center_spec (i x : ZMod 43) (hx : x ∈ cyclicRedK5 i) :
    (x - 1 ∈ cyclicRedK5 i ∧ x + 1 ∈ cyclicRedK5 i) ↔ x = i + 1 := by
  have hi : cyclicRedK5 i = (cyclicRedK5 0).image (· + i) := by
    simpa using cyclicRedK5_add 0 i
  rw [hi, Finset.mem_image] at hx
  rcases hx with ⟨u, hu, rfl⟩
  have h0 : ∀ y ∈ cyclicRedK5 0,
      (y - 1 ∈ cyclicRedK5 0 ∧ y + 1 ∈ cyclicRedK5 0) ↔ y = 1 := by
    decide
  have hsub : u + i - 1 = (u - 1) + i := by abel
  have hadd : u + i + 1 = (u + 1) + i := by abel
  have h1 : (1 : ZMod 43) + i = i + 1 := add_comm 1 i
  rw [hi, hsub, hadd, mem_image_add_right_iff, mem_image_add_right_iff, h0 u hu, ← h1]
  exact ⟨fun h ↦ congrArg (· + i) h, add_right_cancel⟩

/-- Proposition 1.1 (`\label{2.1}`, uniqueness): the map `i ↦ cyclicRedK5 i` is injective, as
`i + 1` is the unique vertex in `cyclicRedK5 i` whose two consecutive neighbours also lie in
`cyclicRedK5 i`. -/
theorem cyclicRedK5_injective : Function.Injective cyclicRedK5 := by
  intro i j hij
  have hmem : i + 1 ∈ cyclicRedK5 i := by
    simp [cyclicRedK5_def]
  have hpred : (i + 1) - 1 ∈ cyclicRedK5 i := by
    have : (i + 1) - 1 = i := by abel
    rw [this]
    simp [cyclicRedK5_def]
  have hsucc : (i + 1) + 1 ∈ cyclicRedK5 i := by
    have : (i + 1) + 1 = i + 2 := by abel
    rw [this]
    simp [cyclicRedK5_def]
  rw [hij] at hmem hpred hsucc
  have heq := (cyclicRedK5_center_spec j (i + 1) hmem).mp ⟨hpred, hsucc⟩
  exact add_right_cancel heq

/-- There are `43` distinct canonical red 5-cliques in `cyclic43Red`. -/
theorem card_image_cyclicRedK5 : (Finset.univ.image cyclicRedK5).card = 43 := by
  rw [Finset.card_image_of_injective _ cyclicRedK5_injective, Finset.card_univ, ZMod.card]

/-! ### Section 1.2 & Lemma 1.1 (`\label{colourChanges43RedK5Removed}`): $\mathrm{Exoo}(42)$ -/

/-- There are `15` starting vertices for consecutive colour-changed edges. -/
theorem card_consecFlipStarts : consecFlipStarts.card = 15 := by
  decide

/-- There are `16` colour-changed edges in total (`15` of length `1` and `s(11, 32)` of length
`21`). -/
theorem card_colorChangeEdges : colorChangeEdges.card = 16 := by
  decide

/-- Every colour-changed edge is a red edge of `cyclic43Red`. -/
theorem colorChangeEdges_subset_cyclic43Red :
    (colorChangeEdges : Set (Sym2 (ZMod 43))) ⊆ cyclic43Red.edgeSet := by
  intro e he
  rw [Finset.mem_coe, colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at he
  rcases he with rfl | ⟨a, ha, rfl⟩
  · decide
  · revert a ha
    decide

/-- None of the 16 colour-changed edges is incident to vertex `0`. -/
theorem colorChangeEdges_ne_zero : ∀ e ∈ colorChangeEdges, (0 : ZMod 43) ∉ e := by
  intro e he
  rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at he
  rcases he with rfl | ⟨a, ha, rfl⟩
  · decide
  · revert a ha
    decide

/-- `exoo43Blue` is the graph complement of `exoo43Red`. -/
theorem exoo43Blue_eq_compl : exoo43Blue = exoo43Redᶜ := by
  ext a b
  rw [SimpleGraph.compl_adj, exoo43Blue_adj_iff, exoo43Red_adj_iff, cyclic43Blue_eq_compl,
    SimpleGraph.compl_adj]
  by_cases hmem : s(a, b) ∈ colorChangeEdges
  · have hadj : cyclic43Red.Adj a b := colorChangeEdges_subset_cyclic43Red hmem
    exact ⟨fun _ ↦ ⟨hadj.ne, fun h ↦ h.2 hmem⟩, fun _ ↦ Or.inr hmem⟩
  · simp [hmem]

/-- `exoo43Red` is the graph complement of `exoo43Blue`. -/
theorem exoo43Red_eq_compl : exoo43Red = exoo43Blueᶜ := by
  rw [exoo43Blue_eq_compl, compl_compl]

/-- The vertex set `{ v : ZMod 43 // v ≠ 0 }` of `Exoo(42)` has cardinality `42`. -/
theorem card_exoo42Vertex : Fintype.card { v : ZMod 43 // v ≠ 0 } = 42 := by
  decide

/-- `exoo42Blue` is the graph complement of `exoo42Red`. -/
theorem exoo42Blue_eq_compl : exoo42Blue = exoo42Redᶜ := by
  ext a b
  rw [SimpleGraph.compl_adj, exoo42Blue_adj_iff, exoo42Red_adj_iff, exoo43Blue_eq_compl,
    SimpleGraph.compl_adj, Subtype.val_injective.ne_iff]

/-- `exoo42Red` is the graph complement of `exoo42Blue`. -/
theorem exoo42Red_eq_compl : exoo42Red = exoo42Blueᶜ := by
  rw [exoo42Blue_eq_compl, compl_compl]

/-- Vertex `0` belongs to `cyclicRedK5 i` iff `i ∈ {0, 20, 21, 41, 42}`. -/
theorem zero_mem_cyclicRedK5_iff (i : ZMod 43) :
    (0 : ZMod 43) ∈ cyclicRedK5 i ↔ i ∈ ({0, 20, 21, 41, 42} : Finset (ZMod 43)) := by
  revert i
  decide

private lemma exists_nonadj_exoo43Red_in_cyclicRedK5 :
    ∀ i : ZMod 43, i ∉ ({0, 20, 21, 41, 42} : Finset (ZMod 43)) →
      ∃ u ∈ cyclicRedK5 i, ∃ v ∈ cyclicRedK5 i, u ≠ v ∧ ¬ exoo43Red.Adj u v := by
  decide

/-- Lemma 1.1 (`\label{colourChanges43RedK5Removed}`, Part 1): each of the 38 canonical red
5-cliques `cyclicRedK5 i` not containing `0` contains at least one of the 16 colour-changed edges
and therefore fails to be a 5-clique in `exoo43Red`. -/
theorem not_isNClique_exoo43Red_cyclicRedK5_of_zero_notMem {i : ZMod 43}
    (h0 : (0 : ZMod 43) ∉ cyclicRedK5 i) :
    ¬ exoo43Red.IsNClique 5 (cyclicRedK5 i) := by
  intro hs
  have hi : i ∉ ({0, 20, 21, 41, 42} : Finset (ZMod 43)) :=
    fun h ↦ h0 ((zero_mem_cyclicRedK5_iff i).mpr h)
  obtain ⟨u, hu, v, hv, huv, hnonadj⟩ := exists_nonadj_exoo43Red_in_cyclicRedK5 i hi
  exact hnonadj (hs.1 hu hv huv)

/-- Lemma 1.1 (`\label{colourChanges43RedK5Removed}`, Part 2): none of the 43 canonical red
5-cliques `cyclicRedK5 i` lifts to a 5-clique in `exoo42Red`. -/
theorem not_isNClique_exoo42Red_cyclicRedK5 (i : ZMod 43)
    (s : Finset { v : ZMod 43 // v ≠ 0 }) (hs : s.image Subtype.val = cyclicRedK5 i) :
    ¬ exoo42Red.IsNClique 5 s := by
  intro hclique
  have h0 : (0 : ZMod 43) ∉ cyclicRedK5 i := by
    rw [← hs, Finset.mem_image]
    rintro ⟨v, _, hv0⟩
    exact v.2 hv0
  refine not_isNClique_exoo43Red_cyclicRedK5_of_zero_notMem h0 ?_
  rw [← hs]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
    exact (exoo42Red_adj_iff u v).mp (hclique.1 hu hv huv)
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hclique.2

end Papers.arxiv_2212_12630
