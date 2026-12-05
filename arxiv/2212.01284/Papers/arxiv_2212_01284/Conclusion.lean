module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Mulry, Mia DeStefano, Mason Nakamura,
Rodrigo Rios, and Nathan Shank, "Graph Coloring as a Measure of Network Vulnerability",
arXiv:2212.01284 (v1), https://arxiv.org/abs/2212.01284. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2212_01284.ChromaticNumber

/-!
# Suboptimality of Color-Class Deletion for Chromatic Vertex Removal

Explicit `10`-vertex witness for the strict-inequality observation in Section 4 of Grace Mulry,
Mia DeStefano, Mason Nakamura, Rodrigo Rios, and Nathan Shank,
*Graph Coloring as a Measure of Network Vulnerability*, `arXiv:2212.01284v1`
(`GraphColorV1.tex`), showing that deleting all vertices outside
at most `k` color classes of a proper coloring need not attain `chromaticVertexRemoval G k`.

All theorems are proved in Lean under standard Lean axioms.

## Main declarations

- `conclusionWitnessGraph`: explicit `10`-vertex simple graph on `Fin 10` consisting
  of four disjoint `P_2` edges on `0..7` together with two adjacent vertices `8, 9` joined to
  `{0, 1, 2, 3, 4, 6}` and `{4, 5, 6, 7, 0, 2}`, respectively.
- `chromaticNumber_conclusionWitnessGraph`: `conclusionWitnessGraph` has chromatic number `3`.
- `three_le_card_colorFiber_conclusionWitnessGraph`: every proper `3`-coloring of
  `conclusionWitnessGraph` uses each of the three colors at least `3` times.
- `chromaticVertexRemoval_conclusionWitnessGraph_two`:
  `chromaticVertexRemoval conclusionWitnessGraph 2 = 2`, attained by deleting `{8, 9}` to leave
  four disjoint `P_2` edges.
- `chromaticVertexRemoval_lt_compl_colorSet_conclusionWitnessGraph`: for every proper
  `3`-coloring `c` of `conclusionWitnessGraph` and every retained color set `S : Set (Fin 3)` with
  `S.ncard ≤ 2`, `chromaticVertexRemoval conclusionWitnessGraph 2 < (c ⁻¹' Sᶜ).ncard`.

## Source correspondence

Anchored to `GraphColorV1.tex`:

- §4 (`\label{Conclusion}`, line 731): explicit `10`-vertex `3`-chromatic witness in which every
  proper `3`-coloring uses each color at least `3` times while removing two vertices leaves four
  disjoint `P_2` graphs and gives `chromaticVertexRemoval G 2 = 2`, demonstrating strict
  inequality in `chromaticVertexRemoval_le_ncard_compl_colorSet`.

-/

public section

namespace Papers.arxiv_2212_01284

open SimpleGraph

/-- Explicit `10`-vertex simple graph on `Fin 10` witnessing strict suboptimality of color-class
deletion for `chromaticVertexRemoval`: vertices `0..7` form four disjoint `P_2` edges `(0, 1)`,
`(2, 3)`, `(4, 5)`, `(6, 7)`, vertex `8` is adjacent to `{0, 1, 2, 3, 4, 6, 9}`, and vertex `9`
is adjacent to `{4, 5, 6, 7, 0, 2, 8}`. -/
def conclusionWitnessGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7) ∨
      (u = 8 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 ∨ v = 9)) ∨
      (u = 9 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 0 ∨ v = 2 ∨ v = 8))) ∨
    ((v = 0 ∧ u = 1) ∨ (v = 2 ∧ u = 3) ∨ (v = 4 ∧ u = 5) ∨ (v = 6 ∧ u = 7) ∨
      (v = 8 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6 ∨ u = 9)) ∨
      (v = 9 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 0 ∨ u = 2 ∨ u = 8)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;>
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp at h⟩

private def witnessHalfAdj (u v : Fin 10) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7) ∨
    (u = 8 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 ∨ v = 9)) ∨
    (u = 9 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 0 ∨ v = 2 ∨ v = 8))

private lemma conclusionWitnessGraph_adj_iff (u v : Fin 10) :
    conclusionWitnessGraph.Adj u v ↔ witnessHalfAdj u v ∨ witnessHalfAdj v u := by
  change (((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7) ∨
      (u = 8 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 ∨ v = 9)) ∨
      (u = 9 ∧ (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 0 ∨ v = 2 ∨ v = 8))) ∨
    ((v = 0 ∧ u = 1) ∨ (v = 2 ∧ u = 3) ∨ (v = 4 ∧ u = 5) ∨ (v = 6 ∧ u = 7) ∨
      (v = 8 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6 ∨ u = 9)) ∨
      (v = 9 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 0 ∨ u = 2 ∨ u = 8)))) ↔ _
  rfl

private def witnessColorFn : Fin 10 → Fin 3
  | 0 | 2 | 4 | 6 => 2
  | 1 | 3 | 9 => 1
  | 5 | 7 | 8 => 0

private lemma witnessColorFn_ne_of_halfAdj {u v : Fin 10} (h : witnessHalfAdj u v) :
    witnessColorFn u ≠ witnessColorFn v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  iterate 4 decide
  all_goals rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def witnessThreeColoring : conclusionWitnessGraph.Coloring (Fin 3) where
  toFun := witnessColorFn
  map_rel' := fun {_ _} huv ↦ by
    rcases (conclusionWitnessGraph_adj_iff _ _).mp huv with h | h
    · exact witnessColorFn_ne_of_halfAdj h
    · exact (witnessColorFn_ne_of_halfAdj h).symm

private lemma fin3_eq_of_ne {a b x y : Fin 3} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  have := a.isLt; have := b.isLt; have := x.isLt; have := y.isLt
  rw [Fin.ne_iff_vne] at hab hxa hxb hya hyb; ext; omega

private lemma card_le_colorFiber {c : conclusionWitnessGraph.Coloring (Fin 3)} {k : Fin 3}
    (s : Finset (Fin 10)) (hs : ∀ v ∈ s, c v = k) :
    s.card ≤ (Finset.univ.filter fun v ↦ c v = k).card :=
  Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs v hv⟩

private lemma mod_two_ne_of_halfAdj {u w : Fin 10}
    (hu8 : u ≠ 8) (hu9 : u ≠ 9) (h : witnessHalfAdj u w) :
    u.val % 2 ≠ w.val % 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  iterate 4 decide
  · exact absurd rfl hu8
  · exact absurd rfl hu9

private lemma exists_mem_of_triangle {V' : Set (Fin 10)}
    (c : (conclusionWitnessGraph.induce V'ᶜ).Coloring (Fin 2)) {a b d : Fin 10}
    (hab : conclusionWitnessGraph.Adj a b) (had : conclusionWitnessGraph.Adj a d)
    (hbd : conclusionWitnessGraph.Adj b d) :
    ∃ u ∈ ({a, b, d} : Set (Fin 10)), u ∈ V' := by
  by_contra hnot
  push Not at hnot
  have ha : a ∉ V' := hnot a (by simp)
  have hb : b ∉ V' := hnot b (by simp)
  have hd : d ∉ V' := hnot d (by simp)
  have h1 : c ⟨a, ha⟩ ≠ c ⟨b, hb⟩ := c.valid hab
  have h2 : c ⟨a, ha⟩ ≠ c ⟨d, hd⟩ := c.valid had
  have h3 : c ⟨b, hb⟩ ≠ c ⟨d, hd⟩ := c.valid hbd
  have := (c ⟨a, ha⟩).isLt; have := (c ⟨b, hb⟩).isLt; have := (c ⟨d, hd⟩).isLt
  rw [Fin.ne_iff_vne] at h1 h2 h3; omega

/-- `conclusionWitnessGraph` has chromatic number `3`. -/
theorem chromaticNumber_conclusionWitnessGraph :
    conclusionWitnessGraph.chromaticNumber = 3 := by
  have h3 : (3 : ℕ∞) = (2 : ℕ) + 1 := rfl
  rw [h3, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨witnessThreeColoring.colorable, fun ⟨c⟩ ↦ ?_⟩
  have h01 : c 0 ≠ c 1 := c.valid (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
  have h08 : c 0 ≠ c 8 := c.valid (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
  have h18 : c 1 ≠ c 8 := c.valid (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
  have := (c 0).isLt; have := (c 1).isLt; have := (c 8).isLt
  rw [Fin.ne_iff_vne] at h01 h08 h18; omega

/-- Every proper `3`-coloring of `conclusionWitnessGraph` uses each color in `Fin 3` at least
`3` times. -/
theorem three_le_card_colorFiber_conclusionWitnessGraph
    (c : conclusionWitnessGraph.Coloring (Fin 3)) (k : Fin 3) :
    3 ≤ (Finset.univ.filter fun v ↦ c v = k).card := by
  have hadj : ∀ u v, witnessHalfAdj u v → c v ≠ c u := fun u v h ↦
    (c.valid ((conclusionWitnessGraph_adj_iff u v).mpr (Or.inl h))).symm
  have h89 : c 8 ≠ c 9 := (hadj 8 9 (by simp [witnessHalfAdj])).symm
  have h08 : c 0 ≠ c 8 := hadj 8 0 (by simp [witnessHalfAdj])
  have h09 : c 0 ≠ c 9 := hadj 9 0 (by simp [witnessHalfAdj])
  have hc2 : c 2 = c 0 := fin3_eq_of_ne h89 (hadj 8 2 (by simp [witnessHalfAdj]))
    (hadj 9 2 (by simp [witnessHalfAdj])) h08 h09
  have hc4 : c 4 = c 0 := fin3_eq_of_ne h89 (hadj 8 4 (by simp [witnessHalfAdj]))
    (hadj 9 4 (by simp [witnessHalfAdj])) h08 h09
  have hc6 : c 6 = c 0 := fin3_eq_of_ne h89 (hadj 8 6 (by simp [witnessHalfAdj]))
    (hadj 9 6 (by simp [witnessHalfAdj])) h08 h09
  have hc1 : c 1 = c 9 := fin3_eq_of_ne h08 (hadj 0 1 (by simp [witnessHalfAdj]))
    (hadj 8 1 (by simp [witnessHalfAdj])) h09.symm h89.symm
  have hc3 : c 3 = c 9 := fin3_eq_of_ne h08 (hc2 ▸ hadj 2 3 (by simp [witnessHalfAdj]))
    (hadj 8 3 (by simp [witnessHalfAdj])) h09.symm h89.symm
  have hc5 : c 5 = c 8 := fin3_eq_of_ne h09 (hc4 ▸ hadj 4 5 (by simp [witnessHalfAdj]))
    (hadj 9 5 (by simp [witnessHalfAdj])) h08.symm h89
  have hc7 : c 7 = c 8 := fin3_eq_of_ne h09 (hc6 ▸ hadj 6 7 (by simp [witnessHalfAdj]))
    (hadj 9 7 (by simp [witnessHalfAdj])) h08.symm h89
  by_cases hk8 : k = c 8
  · refine (by decide : 3 ≤ ({5, 7, 8} : Finset (Fin 10)).card).trans (card_le_colorFiber _ ?_)
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [hc5, hc7, hk8]
  · by_cases hk9 : k = c 9
    · refine (by decide : 3 ≤ ({1, 3, 9} : Finset (Fin 10)).card).trans (card_le_colorFiber _ ?_)
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [hc1, hc3, hk9]
    · have hk0 : c 0 = k := fin3_eq_of_ne h89 h08 h09 hk8 hk9
      refine (by decide : 3 ≤ ({0, 2, 4, 6} : Finset (Fin 10)).card).trans
        (card_le_colorFiber _ ?_)
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hc2, hc4, hc6, hk0]

/-- Removing `{8, 9}` leaves four disjoint `P_2` edges while `{0, 1, 8}` and `{4, 5, 9}` are two
vertex-disjoint triangles, so `chromaticVertexRemoval conclusionWitnessGraph 2 = 2`. -/
theorem chromaticVertexRemoval_conclusionWitnessGraph_two :
    chromaticVertexRemoval conclusionWitnessGraph 2 = 2 := by
  apply le_antisymm
  · let V' : Set (Fin 10) := {8, 9}
    have hV' : IsChromaticVertexRemovalSet conclusionWitnessGraph 2 V' := by
      rw [isChromaticVertexRemovalSet_iff, chromaticNumber_le_iff_colorable]
      refine ⟨{
        toFun := fun v ↦ ⟨v.1.val % 2, Nat.mod_lt _ (by omega)⟩
        map_rel' := fun {u w} hadj heq ↦ ?_ }⟩
      have hmod : u.1.val % 2 ≠ w.1.val % 2 := by
        rcases (conclusionWitnessGraph_adj_iff _ _).mp hadj with h | h
        · exact mod_two_ne_of_halfAdj (fun h8 ↦ u.2 (Or.inl h8)) (fun h9 ↦ u.2 (Or.inr h9)) h
        · exact (mod_two_ne_of_halfAdj
            (fun h8 ↦ w.2 (Or.inl h8)) (fun h9 ↦ w.2 (Or.inr h9)) h).symm
      exact hmod (congrArg Fin.val heq)
    exact (chromaticVertexRemoval_le_ncard hV').trans_eq (Set.ncard_pair (by decide))
  · refine le_chromaticVertexRemoval_of_forall fun V' hV' ↦ ?_
    rw [isChromaticVertexRemovalSet_iff, chromaticNumber_le_iff_colorable] at hV'
    obtain ⟨c⟩ := hV'
    obtain ⟨u, huT, huV⟩ := exists_mem_of_triangle c (a := 0) (b := 1) (d := 8)
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
    obtain ⟨w, hwT, hwV⟩ := exists_mem_of_triangle c (a := 4) (b := 5) (d := 9)
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
      (by simp [conclusionWitnessGraph_adj_iff, witnessHalfAdj])
    have huw : u ≠ w := by
      rcases huT with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl <;> decide
    rw [← Set.ncard_pair huw]
    exact Set.ncard_le_ncard (Set.pair_subset huV hwV) (Set.toFinite V')

/-- Strict suboptimality of color-class deletion on `conclusionWitnessGraph`: for every proper
`3`-coloring `c` and every retained color set `S : Set (Fin 3)` of size at most `2`, deleting
all vertices outside `S` removes strictly more than
`chromaticVertexRemoval conclusionWitnessGraph 2` vertices. -/
theorem chromaticVertexRemoval_lt_compl_colorSet_conclusionWitnessGraph
    (c : conclusionWitnessGraph.Coloring (Fin 3)) (S : Set (Fin 3)) (hS : S.ncard ≤ 2) :
    chromaticVertexRemoval conclusionWitnessGraph 2 < (c ⁻¹' Sᶜ).ncard := by
  have hk : ∃ k : Fin 3, k ∉ S := by
    by_contra hall
    push Not at hall
    have hSu : S = Set.univ := Set.eq_univ_of_forall hall
    rw [hSu, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hS
    omega
  obtain ⟨k, hk⟩ := hk
  let F : Finset (Fin 10) := Finset.univ.filter fun v ↦ c v = k
  have hF3 : 3 ≤ F.card := three_le_card_colorFiber_conclusionWitnessGraph c k
  have hsub : (F : Set (Fin 10)) ⊆ c ⁻¹' Sᶜ := by
    intro v hv
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simpa [hv] using hk
  have hle : F.card ≤ (c ⁻¹' Sᶜ).ncard := by
    rw [← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [chromaticVertexRemoval_conclusionWitnessGraph_two]
  omega

end Papers.arxiv_2212_01284
