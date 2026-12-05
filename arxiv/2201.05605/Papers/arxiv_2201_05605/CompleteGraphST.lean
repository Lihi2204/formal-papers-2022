module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "On the number of
   star-shaped classes in optimal colorings of Kneser graphs", arXiv:2201.05605 (v2),
   https://arxiv.org/abs/2201.05605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05605.STPartition

import Papers.arxiv_2201_05605.RemarkColoring

/-!
# Optimal ST-Partitions of Complete Graphs and Unique Triangle Structure

This module establishes the chromatic number of `(⊤ : SimpleGraph V).lineGraphᶜ`, the optimal
`ST`-partition size `Nat.card V - 2` for `⊤ : SimpleGraph V` (`3 ≤ Nat.card V`), the main
uniqueness theorem that every optimal `ST`-partition of `⊤ : SimpleGraph V` contains at most one
triangle (and exactly one triangle when `3 ≤ Nat.card V`), and the `4 ≤ Nat.card V` structural
dichotomy separating triangle vertices from star centers.

## Main declarations

- `Papers.arxiv_2201_05605.chromaticNumber_compl_lineGraph_top`
- `Papers.arxiv_2201_05605.STPartition.parts_encard_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.parts_encard_of_isOptimal_top_fin`,
  `Papers.arxiv_2201_05605.STPartition.parts_ncard_of_isOptimal_top`
- `Papers.arxiv_2201_05605.STPartition.triangles_encard_le_one_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.triangles_encard_le_one_of_isOptimal_top_fin`,
  `Papers.arxiv_2201_05605.STPartition.triangles_encard_eq_one_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.triangles_encard_eq_one_of_isOptimal_top_fin`
- `Papers.arxiv_2201_05605.STPartition.exists_unique_triangle_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.not_isStarCenter_of_mem_triangle_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.isStarCenter_of_not_mem_triangle_of_isOptimal_top`,
  `Papers.arxiv_2201_05605.STPartition.partOfEdge_isStarAt_of_mem_triangle_of_not_mem`
- `Papers.arxiv_2201_05605.exists_optimal_stPartition_top_fin_three`,
  `Papers.arxiv_2201_05605.exists_optimal_stPartition_top_fin_four_dichotomy`

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 1 (lines 152–229):
    `Papers.arxiv_2201_05605.STPartition.triangles_encard_le_one_of_isOptimal_top`,
    `Papers.arxiv_2201_05605.STPartition.triangles_encard_eq_one_of_isOptimal_top`,
    and `Fin n` specializations.
  - Section 2, Corollaries 1 & 2 structural setup (lines 234–254):
    `Papers.arxiv_2201_05605.STPartition.exists_unique_triangle_of_isOptimal_top`,
    `Papers.arxiv_2201_05605.STPartition.not_isStarCenter_of_mem_triangle_of_isOptimal_top`,
    `Papers.arxiv_2201_05605.STPartition.isStarCenter_of_not_mem_triangle_of_isOptimal_top`,
    `Papers.arxiv_2201_05605.STPartition.partOfEdge_isStarAt_of_mem_triangle_of_not_mem`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05605

open SimpleGraph

/-! ### 1. Chromatic Number and Optimal `ST`-Partition Size for `⊤` -/

section OptimalSize

/-- For any finite type `V` with `3 ≤ Nat.card V`, the chromatic number of
`(⊤ : SimpleGraph V).lineGraphᶜ` equals `Nat.card V - 2`. -/
theorem chromaticNumber_compl_lineGraph_top {V : Type*} [Finite V] (hn : 3 ≤ Nat.card V) :
    ((⊤ : SimpleGraph V).lineGraphᶜ).chromaticNumber = ((Nat.card V - 2 : ℕ) : ℕ∞) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card (α := V)).symm
  have hn' : 3 ≤ Fintype.card V := hcard ▸ hn
  rw [← chromaticNumber_congr (kneserGraphTwoIsoComplLineGraphTop V),
    chromaticNumber_congr (kneserGraphIso (Fintype.equivFin V) 2),
    chromaticNumber_kneserGraph_fin_two hn', hcard]

/-- Any optimal `ST`-partition of `⊤ : SimpleGraph V` on a finite vertex type `V` with
`3 ≤ Nat.card V` has `Nat.card V - 2` parts (`encard` form). -/
theorem STPartition.parts_encard_of_isOptimal_top {V : Type*} [Finite V] (hn : 3 ≤ Nat.card V)
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) :
    P.parts.encard = ((Nat.card V - 2 : ℕ) : ℕ∞) := by
  rw [(STPartition.isOptimal_iff_parts_encard_eq P).mp hopt,
    chromaticNumber_compl_lineGraph_top hn]

/-- Any optimal `ST`-partition of `⊤ : SimpleGraph (Fin n)` (`3 ≤ n`) has `n - 2` parts
(`encard` form). -/
theorem STPartition.parts_encard_of_isOptimal_top_fin {n : ℕ} (hn : 3 ≤ n)
    {P : STPartition (⊤ : SimpleGraph (Fin n))} (hopt : P.IsOptimal) :
    P.parts.encard = (n - 2 : ℕ) := by
  simpa [Nat.card_fin] using
    P.parts_encard_of_isOptimal_top (by simpa [Nat.card_fin] using hn) hopt

/-- Any optimal `ST`-partition of `⊤ : SimpleGraph V` on a finite vertex type `V` with
`3 ≤ Nat.card V` has `Nat.card V - 2` parts (`ncard` form). -/
theorem STPartition.parts_ncard_of_isOptimal_top {V : Type*} [Finite V] (hn : 3 ≤ Nat.card V)
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) :
    P.parts.ncard = Nat.card V - 2 := by
  rw [Set.ncard_def, P.parts_encard_of_isOptimal_top hn hopt, ENat.toNat_natCast]

end OptimalSize

/-! ### 2. Internal `STPart` Helpers and Vertex Deletion -/

section VertexDeletion

private lemma mem_edgeSet_triangle_top_iff {V : Type*} {verts : Finset V}
    {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts} {u v : V} :
    s(u, v) ∈ (STPart.triangle verts hclique).edgeSet ↔ u ∈ verts ∧ v ∈ verts ∧ u ≠ v := by
  rw [STPart.mem_edgeSet_triangle_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨ha, hb, hab⟩, ⟨hb, ha, hab.symm⟩]
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩

private lemma mem_of_mem_edgeSet_triangle {V : Type*} {H : SimpleGraph V} {verts : Finset V}
    {hclique : H.IsNClique 3 verts} {u v : V}
    (h : s(u, v) ∈ (STPart.triangle verts hclique).edgeSet) : u ∈ verts ∧ v ∈ verts := by
  rw [STPart.mem_edgeSet_triangle_iff] at h
  obtain ⟨a, ha, b, hb, _, heq⟩ := h
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨ha, hb⟩, ⟨hb, ha⟩]

private lemma center_mem_of_mem_edgeSet_star {V : Type*} {H : SimpleGraph V} {c : V} {L : Set V}
    {hne : L.Nonempty} {hadj : ∀ v ∈ L, H.Adj c v} {e : Sym2 V}
    (he : e ∈ (STPart.star c L hne hadj).edgeSet) : c ∈ e := by
  rw [STPart.mem_edgeSet_star_iff] at he
  obtain ⟨v, _, rfl⟩ := he
  exact Sym2.mem_mk_left c v

private lemma isStarCenter_mem_of_partOfEdge_isStar {V : Type*} {H : SimpleGraph V}
    {P : STPartition H} {u v : V} (huv : s(u, v) ∈ H.edgeSet)
    (hstar : (P.partOfEdge s(u, v) huv).IsStar) : P.IsStarCenter u ∨ P.IsStarCenter v := by
  obtain ⟨c, hc⟩ := STPart.exists_center_of_isStar hstar
  have hmem := P.partOfEdge_mem huv
  have hep := P.mem_partOfEdge_edgeSet huv
  cases hp : P.partOfEdge s(u, v) huv with
  | triangle => rw [hp, STPart.isStar_triangle] at hstar; exact hstar.elim
  | star c' L hne hadj =>
    rw [hp, STPart.isStarAt_star] at hc
    subst hc
    rw [hp] at hep
    rcases Sym2.mem_iff.mp (center_mem_of_mem_edgeSet_star hep) with rfl | rfl
    · exact Or.inl ⟨P.partOfEdge s(c', v) huv, hmem, by rw [hp, STPart.isStarAt_star]⟩
    · exact Or.inr ⟨P.partOfEdge s(u, c') huv, hmem, by rw [hp, STPart.isStarAt_star]⟩

private lemma two_distinct_of_isNClique_three {V : Type*} {H : SimpleGraph V} {verts : Finset V}
    (hclique : H.IsNClique 3 verts) : ∃ a ∈ verts, ∃ b ∈ verts, a ≠ b := by
  classical
  obtain ⟨a, b, _, hab, _, _, rfl⟩ := Finset.card_eq_three.mp hclique.card_eq
  exact ⟨a, by simp, b, by simp, hab⟩

private lemma natCard_subtype_ne {V : Type*} [Finite V] (x : V) :
    Nat.card {v : V // v ≠ x} = Nat.card V - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard1 : Fintype.card {v : V // v = x} = 1 := Fintype.card_unique
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun v : V ↦ v = x), hcard1]

private noncomputable def filterNe {V : Type*} (x : V) (verts : Finset V) :
    Finset {v : V // v ≠ x} :=
  @Finset.subtype V (fun v ↦ v ≠ x) (Classical.decPred _) verts

private lemma mem_filterNe {V : Type*} {x : V} {verts : Finset V} {u : {v : V // v ≠ x}} :
    u ∈ filterNe x verts ↔ u.1 ∈ verts := by
  simp [filterNe]

private lemma subtype_card_of_mem {V : Type*} {x : V} {verts : Finset V}
    (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts) (hx : x ∈ verts) :
    (filterNe x verts).card = 2 := by
  classical
  have hmap : (filterNe x verts).map ⟨Subtype.val, Subtype.val_injective⟩ =
      verts.erase x := by
    ext w
    simp only [Finset.mem_map, mem_filterNe, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
    Finset.card_erase_of_mem hx, hclique.card_eq]

private lemma subtype_card_of_notMem {V : Type*} {x : V} {verts : Finset V}
    (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts) (hx : x ∉ verts) :
    (filterNe x verts).card = 3 := by
  classical
  have hmap : (filterNe x verts).map ⟨Subtype.val, Subtype.val_injective⟩ = verts := by
    ext w
    simp only [Finset.mem_map, mem_filterNe, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨ne_of_mem_of_not_mem hw hx, hw⟩⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, hclique.card_eq]

private noncomputable def deleteTrianglePart {V : Type*} (x : V) (verts : Finset V)
    (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts) (hx : x ∈ verts) :
    STPart (⊤ : SimpleGraph {v : V // v ≠ x}) := by
  classical
  let h2 := Finset.card_eq_two.mp (subtype_card_of_mem hclique hx)
  exact .star h2.choose {h2.choose_spec.choose} (Set.singleton_nonempty _) fun _ hw ↦
    (Set.mem_singleton_iff.mp hw) ▸ h2.choose_spec.choose_spec.1

private lemma deleteTrianglePart_not_isTriangle {V : Type*} (x : V) (verts : Finset V)
    (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts) (hx : x ∈ verts) :
    ¬ (deleteTrianglePart x verts hclique hx).IsTriangle := by
  classical
  simp [deleteTrianglePart]

private lemma deleteTrianglePart_edgeSet {V : Type*} (x : V) (verts : Finset V)
    (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts) (hx : x ∈ verts) :
    (deleteTrianglePart x verts hclique hx).edgeSet =
      {e' : Sym2 {v : V // v ≠ x} |
        Sym2.map Subtype.val e' ∈ (STPart.triangle verts hclique).edgeSet} := by
  classical
  let S : Finset {v : V // v ≠ x} := filterNe x verts
  let h2 := Finset.card_eq_two.mp (subtype_card_of_mem hclique hx)
  let a := h2.choose
  let b := h2.choose_spec.choose
  have hab : a ≠ b := h2.choose_spec.choose_spec.1
  have hSab : S = {a, b} := h2.choose_spec.choose_spec.2
  ext e'
  induction e' using Sym2.ind with | _ u v =>
  simp only [deleteTrianglePart, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Sym2.map_mk, mem_edgeSet_triangle_top_iff, STPart.mem_edgeSet_star_iff]
  change s(u, v) = s(a, b) ↔ u.1 ∈ verts ∧ v.1 ∈ verts ∧ u.1 ≠ v.1
  constructor
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have haS : a ∈ S := hSab ▸ Finset.mem_insert_self a {b}
      have hbS : b ∈ S := hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact ⟨mem_filterNe.mp haS, mem_filterNe.mp hbS, fun h ↦ hab (Subtype.ext h)⟩
    · have haS : a ∈ S := hSab ▸ Finset.mem_insert_self a {b}
      have hbS : b ∈ S := hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact ⟨mem_filterNe.mp hbS, mem_filterNe.mp haS, fun h ↦ hab (Subtype.ext h.symm)⟩
  · rintro ⟨hu, hv, huv⟩
    have huS : u ∈ ({a, b} : Finset {v : V // v ≠ x}) := hSab ▸ mem_filterNe.mpr hu
    have hvS : v ∈ ({a, b} : Finset {v : V // v ≠ x}) := hSab ▸ mem_filterNe.mpr hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS hvS
    rcases huS with rfl | rfl <;> rcases hvS with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

private noncomputable def deleteVertexPart {V : Type*} (x : V) :
    STPart (⊤ : SimpleGraph V) → Option (STPart (⊤ : SimpleGraph {v : V // v ≠ x}))
  | .star c L _ hadj => by
    classical
    exact if hc : c = x then none
    else
      let L' : Set {v : V // v ≠ x} := {w | w.1 ∈ L}
      if hne' : L'.Nonempty then
        some (.star ⟨c, hc⟩ L' hne' fun w hw hce ↦ hadj w.1 hw (congrArg Subtype.val hce))
      else none
  | .triangle verts hclique => by
    classical
    exact if hx : x ∈ verts then
      some (deleteTrianglePart x verts hclique hx)
    else
      some (.triangle (filterNe x verts)
        ⟨fun _ _ _ _ huv ↦ huv, subtype_card_of_notMem hclique hx⟩)

private lemma deleteVertexPart_star_at_self {V : Type*} {x : V}
    {p : STPart (⊤ : SimpleGraph V)} (hp : p.IsStarAt x) :
    deleteVertexPart x p = none := by
  cases p with
  | star c L hne hadj =>
    rw [STPart.isStarAt_star] at hp
    subst hp
    simp [deleteVertexPart]
  | triangle => rw [STPart.isStarAt_triangle] at hp; exact hp.elim

private lemma deleteVertexPart_spec {V : Type*} (x : V) (p : STPart (⊤ : SimpleGraph V)) :
    (deleteVertexPart x p = none ∧
        {e' : Sym2 {v : V // v ≠ x} | Sym2.map Subtype.val e' ∈ p.edgeSet} = ∅) ∨
      ∃ q : STPart (⊤ : SimpleGraph {v : V // v ≠ x}),
        deleteVertexPart x p = some q ∧
          q.edgeSet = {e' : Sym2 {v : V // v ≠ x} | Sym2.map Subtype.val e' ∈ p.edgeSet} := by
  classical
  cases p with
  | star c L hne hadj =>
    by_cases hc : c = x
    · subst hc
      left
      refine ⟨by simp [deleteVertexPart], Set.eq_empty_iff_forall_notMem.mpr fun e' he' ↦ ?_⟩
      induction e' using Sym2.ind with | _ u v =>
      simp only [Set.mem_ofPred_eq, Sym2.map_mk, STPart.mem_edgeSet_star_iff] at he'
      obtain ⟨w, _, heq⟩ := he'
      have hx_mem : c ∈ s(u.1, v.1) := heq ▸ Sym2.mem_mk_left c w
      rcases Sym2.mem_iff.mp hx_mem with hux | hvx
      exacts [u.2 hux.symm, v.2 hvx.symm]
    · let L' : Set {v : V // v ≠ x} := {w | w.1 ∈ L}
      have hpre : {e' : Sym2 {v : V // v ≠ x} |
          Sym2.map Subtype.val e' ∈ (STPart.star c L hne hadj).edgeSet} =
          {e' | ∃ w ∈ L', e' = s(⟨c, hc⟩, w)} := by
        ext e'
        induction e' using Sym2.ind with | _ u v =>
        simp only [Set.mem_ofPred_eq, Sym2.map_mk, STPart.mem_edgeSet_star_iff, L']
        constructor
        · rintro ⟨w, hwL, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨huc, hvw⟩ | ⟨huw, hvc⟩
          · exact ⟨v, hvw ▸ hwL, congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext huc) rfl⟩
          · exact ⟨u, huw ▸ hwL,
              (congrArg₂ (fun a b ↦ s(a, b)) rfl (Subtype.ext hvc)).trans Sym2.eq_swap⟩
        · rintro ⟨w, hwL, heq⟩
          exact ⟨w.1, hwL, by simpa using congrArg (Sym2.map Subtype.val) heq⟩
      by_cases hne' : L'.Nonempty
      · right
        refine ⟨.star ⟨c, hc⟩ L' hne' fun w hw hce ↦ hadj w.1 hw (congrArg Subtype.val hce), ?_, ?_⟩
        · simp [deleteVertexPart, hc, hne', L']
        · rw [hpre, STPart.edgeSet_star]
      · left
        refine ⟨by simp [deleteVertexPart, hc, hne', L'], ?_⟩
        rw [hpre]
        exact Set.eq_empty_iff_forall_notMem.mpr fun e' ⟨w, hw, _⟩ ↦ hne' ⟨w, hw⟩
  | triangle verts hclique =>
    by_cases hx : x ∈ verts
    · right
      exact ⟨deleteTrianglePart x verts hclique hx, by simp [deleteVertexPart, hx],
        deleteTrianglePart_edgeSet x verts hclique hx⟩
    · right
      refine ⟨.triangle (filterNe x verts)
        ⟨fun _ _ _ _ huv ↦ huv, subtype_card_of_notMem hclique hx⟩,
        by simp [deleteVertexPart, hx], ?_⟩
      ext e'
      induction e' using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, Set.mem_ofPred_eq, mem_edgeSet_triangle_top_iff, mem_filterNe]
      exact ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, fun h ↦ huv (Subtype.ext h)⟩,
        fun ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, fun h ↦ huv (congrArg Subtype.val h)⟩⟩

private lemma deleteVertexPart_triangle_iff {V : Type*} (x : V)
    (p : STPart (⊤ : SimpleGraph V)) (q : STPart (⊤ : SimpleGraph {v : V // v ≠ x})) :
    (deleteVertexPart x p = some q ∧ q.IsTriangle) ↔
      ∃ (verts : Finset V) (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts)
        (hx : x ∉ verts),
        p = STPart.triangle verts hclique ∧
        q = STPart.triangle (filterNe x verts)
          ⟨fun _ _ _ _ huv ↦ huv, subtype_card_of_notMem hclique hx⟩ := by
  classical
  constructor
  · rintro ⟨hpq, hqtri⟩
    cases p with
    | star c L hne hadj =>
      by_cases hc : c = x
      · simp [deleteVertexPart, hc] at hpq
      · by_cases hne' : ({w : {v : V // v ≠ x} | w.1 ∈ L}).Nonempty
        · simp only [deleteVertexPart, hc, ↓reduceDIte, hne', Option.some.injEq] at hpq
          rw [← hpq, STPart.isTriangle_star] at hqtri
          exact hqtri.elim
        · simp [deleteVertexPart, hc, hne'] at hpq
    | triangle verts hclique =>
      by_cases hx : x ∈ verts
      · simp only [deleteVertexPart, hx, ↓reduceDIte, Option.some.injEq] at hpq
        exact absurd (hpq ▸ hqtri) (deleteTrianglePart_not_isTriangle x verts hclique hx)
      · simp only [deleteVertexPart, hx, ↓reduceDIte, Option.some.injEq] at hpq
        exact ⟨verts, hclique, hx, rfl, hpq.symm⟩
  · rintro ⟨verts, hclique, hx, rfl, rfl⟩
    exact ⟨by simp [deleteVertexPart, hx], trivial⟩

private noncomputable def deleteVertex {V : Type*} (P : STPartition (⊤ : SimpleGraph V))
    (x : V) : STPartition (⊤ : SimpleGraph {v : V // v ≠ x}) where
  parts := {q | ∃ p ∈ P.parts, deleteVertexPart x p = some q}
  pairwiseDisjoint := by
    rintro q₁ ⟨p₁, hp₁, hq₁⟩ q₂ ⟨p₂, hp₂, hq₂⟩ hne
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (Option.some.inj (hq₁.symm.trans (h ▸ hq₂)))
    rcases deleteVertexPart_spec x p₁ with ⟨hnone, _⟩ | ⟨q₁', hq₁', he₁⟩
    · exact absurd (hq₁.symm.trans hnone) (Option.some_ne_none _)
    · rcases deleteVertexPart_spec x p₂ with ⟨hnone, _⟩ | ⟨q₂', hq₂', he₂⟩
      · exact absurd (hq₂.symm.trans hnone) (Option.some_ne_none _)
      · cases Option.some.inj (hq₁.symm.trans hq₁')
        cases Option.some.inj (hq₂.symm.trans hq₂')
        change Disjoint q₁.edgeSet q₂.edgeSet
        rw [he₁, he₂]
        exact (P.pairwiseDisjoint hp₁ hp₂ hpne).preimage (Sym2.map Subtype.val)
  biUnion_edgeSet := by
    ext e'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨q, ⟨p, _, hpq⟩, he'⟩
      rcases deleteVertexPart_spec x p with ⟨hnone, _⟩ | ⟨q', hq', heq'⟩
      · exact absurd (hpq.symm.trans hnone) (Option.some_ne_none _)
      · cases Option.some.inj (hpq.symm.trans hq')
        rw [heq'] at he'
        have hed : Sym2.map Subtype.val e' ∈ (⊤ : SimpleGraph V).edgeSet := p.edgeSet_subset he'
        induction e' using Sym2.ind with | _ u v =>
        simpa [Subtype.ext_iff] using hed
    · intro he'
      have hed : Sym2.map Subtype.val e' ∈ (⊤ : SimpleGraph V).edgeSet := by
        induction e' using Sym2.ind with | _ u v =>
        simpa [Subtype.ext_iff] using he'
      let p := P.partOfEdge (Sym2.map Subtype.val e') hed
      have hp_mem : p ∈ P.parts := P.partOfEdge_mem hed
      have hep : Sym2.map Subtype.val e' ∈ p.edgeSet := P.mem_partOfEdge_edgeSet hed
      rcases deleteVertexPart_spec x p with ⟨_, hemp⟩ | ⟨q, hpq, heq⟩
      · exfalso
        have : e' ∈ (∅ : Set (Sym2 {v : V // v ≠ x})) := hemp ▸ hep
        exact this
      · exact ⟨q, ⟨p, hp_mem, hpq⟩, heq ▸ hep⟩

private lemma deleteVertex_parts_encard_add_one_le {V : Type*}
    (P : STPartition (⊤ : SimpleGraph V)) {x : V} (hx : P.IsStarCenter x) :
    (deleteVertex P x).parts.encard + 1 ≤ P.parts.encard := by
  classical
  obtain ⟨p₀, hp₀_mem, hp₀_star⟩ := hx
  have hp₀_none : deleteVertexPart x p₀ = none := deleteVertexPart_star_at_self hp₀_star
  let R : Set (STPart (⊤ : SimpleGraph V)) := P.parts \ {p₀}
  have hP_eq : P.parts = insert p₀ R := by
    ext p
    simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ by by_cases h : p = p₀ <;> simp [h, hp],
      fun h ↦ h.elim (fun heq ↦ heq ▸ hp₀_mem) (fun hr ↦ hr.1)⟩
  have hP_card : P.parts.encard = R.encard + 1 := by
    rw [hP_eq, Set.encard_insert_of_notMem fun hr ↦ (Set.mem_sdiff _).mp hr |>.2 rfl]
  let f : (deleteVertex P x).parts → R := fun q ↦
    let hq : ∃ p ∈ P.parts, deleteVertexPart x p = some q.1 := q.2
    ⟨hq.choose, hq.choose_spec.1, fun hp0 ↦ by
      have hs := hq.choose_spec.2
      rw [hp0, hp₀_none] at hs
      cases hs⟩
  have hinj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hpeq : q₁.2.choose = q₂.2.choose := congrArg Subtype.val h
    have hs₁ := q₁.2.choose_spec.2
    have hs₂ := q₂.2.choose_spec.2
    rw [hpeq] at hs₁
    exact Subtype.ext (Option.some.inj (hs₁.symm.trans hs₂))
  rw [hP_card]
  exact add_le_add (ENat.card_le_card_of_injective hinj) le_rfl

private lemma deleteVertex_triangles_encard {V : Type*}
    (P : STPartition (⊤ : SimpleGraph V)) (x : V) :
    (deleteVertex P x).triangles.encard =
      {p ∈ P.triangles | ¬ p.InTriangle x}.encard := by
  classical
  let A : Set (STPart (⊤ : SimpleGraph V)) := {p ∈ P.triangles | ¬ p.InTriangle x}
  let g : (deleteVertex P x).triangles → A := fun q ↦
    let hq : q.1 ∈ (deleteVertex P x).parts ∧ q.1.IsTriangle := q.2
    let p := hq.1.choose
    have hp_mem : p ∈ P.parts := hq.1.choose_spec.1
    have hpq : deleteVertexPart x p = some q.1 := hq.1.choose_spec.2
    have htri := (deleteVertexPart_triangle_iff x p q.1).mp ⟨hpq, hq.2⟩
    let verts := htri.choose
    let hclique := htri.choose_spec.choose
    let hx := htri.choose_spec.choose_spec.choose
    have hp_eq : p = STPart.triangle verts hclique := htri.choose_spec.choose_spec.choose_spec.1
    ⟨p, ⟨hp_mem, by rw [hp_eq, STPart.isTriangle_triangle]; trivial⟩, by
      rw [hp_eq, STPart.inTriangle_triangle]; exact hx⟩
  have hbij : Function.Bijective g := by
    constructor
    · rintro q₁ q₂ h
      have hpeq : q₁.2.1.choose = q₂.2.1.choose := congrArg Subtype.val h
      have hs₁ := q₁.2.1.choose_spec.2
      have hs₂ := q₂.2.1.choose_spec.2
      rw [hpeq] at hs₁
      exact Subtype.ext (Option.some.inj (hs₁.symm.trans hs₂))
    · rintro ⟨p, ⟨hp_mem, hp_tri⟩, hp_not⟩
      cases p with
      | star => rw [STPart.isTriangle_star] at hp_tri; exact hp_tri.elim
      | triangle verts hclique =>
        rw [STPart.inTriangle_triangle] at hp_not
        let q : STPart (⊤ : SimpleGraph {v : V // v ≠ x}) :=
          .triangle (filterNe x verts)
            ⟨fun _ _ _ _ huv ↦ huv, subtype_card_of_notMem hclique hp_not⟩
        have hdel : deleteVertexPart x (.triangle verts hclique) = some q := by
          simp [deleteVertexPart, hp_not, q]
        have hq_mem : q ∈ (deleteVertex P x).triangles :=
          ⟨⟨_, hp_mem, hdel⟩, trivial⟩
        refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
        have hspec := (deleteVertexPart_triangle_iff x _ q).mp
          ⟨hq_mem.1.choose_spec.2, hq_mem.2⟩
        obtain ⟨verts', hclique', hx', hp'_eq, hq_eq⟩ := hspec
        have hsub_eq : filterNe x verts' = filterNe x verts := by
          have := congrArg (fun t : STPart (⊤ : SimpleGraph {v : V // v ≠ x}) ↦
            match t with | .triangle vs _ => vs | .star _ _ _ _ => ∅) hq_eq.symm
          exact this
        have hverts_eq : verts' = verts := by
          ext w
          constructor
          · intro hw
            have hne : w ≠ x := ne_of_mem_of_not_mem hw hx'
            have hmem : (⟨w, hne⟩ : {v : V // v ≠ x}) ∈ filterNe x verts :=
              hsub_eq ▸ mem_filterNe.mpr hw
            exact mem_filterNe.mp hmem
          · intro hw
            have hne : w ≠ x := ne_of_mem_of_not_mem hw hp_not
            have hmem : (⟨w, hne⟩ : {v : V // v ≠ x}) ∈ filterNe x verts' :=
              hsub_eq.symm ▸ mem_filterNe.mpr hw
            exact mem_filterNe.mp hmem
        subst hverts_eq
        dsimp only [g]
        rw [hp'_eq]
  exact ENat.card_congr (Equiv.ofBijective g hbij)

private lemma deleteVertex_isOptimal {V : Type*} [Finite V] (hn : 4 ≤ Nat.card V)
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) {x : V}
    (hx : P.IsStarCenter x) : (deleteVertex P x).IsOptimal := by
  let V' := {v : V // v ≠ x}
  have hcard' : Nat.card V' = Nat.card V - 1 := natCard_subtype_ne x
  have hn' : 3 ≤ Nat.card V' := by omega
  have hle : (deleteVertex P x).parts.encard + 1 ≤ ((Nat.card V - 2 : ℕ) : ℕ∞) := by
    rw [← P.parts_encard_of_isOptimal_top (by omega) hopt]
    exact deleteVertex_parts_encard_add_one_le P hx
  have hcast : ((Nat.card V - 2 : ℕ) : ℕ∞) = ((Nat.card V' - 2 : ℕ) : ℕ∞) + 1 := by
    norm_cast
    omega
  rw [hcast] at hle
  have hle' : (deleteVertex P x).parts.encard ≤ ((Nat.card V' - 2 : ℕ) : ℕ∞) :=
    (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hle
  have hge' : ((Nat.card V' - 2 : ℕ) : ℕ∞) ≤ (deleteVertex P x).parts.encard := by
    rw [← chromaticNumber_compl_lineGraph_top hn',
      ← (deleteVertex P x).toColoring_colorClasses_encard]
    exact Coloring.chromaticNumber_le_encard_colorClasses (deleteVertex P x).toColoring
  exact ((deleteVertex P x).isOptimal_iff_parts_encard_eq).mpr
    (le_antisymm (hle'.trans (chromaticNumber_compl_lineGraph_top hn').symm.le)
      ((chromaticNumber_compl_lineGraph_top hn').le.trans hge'))

end VertexDeletion

/-! ### 3. Main Theorem (`\label{The:main}`) -/

section MainTheorem

private lemma triangle_inter_card_le_one {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {P : STPartition H} {verts₁ verts₂ : Finset V}
    {h₁ : H.IsNClique 3 verts₁} {h₂ : H.IsNClique 3 verts₂}
    (hT₁ : STPart.triangle verts₁ h₁ ∈ P.parts)
    (hT₂ : STPart.triangle verts₂ h₂ ∈ P.parts)
    (hne : STPart.triangle verts₁ h₁ ≠ STPart.triangle verts₂ h₂) :
    (verts₁ ∩ verts₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  have ha₁ : a ∈ verts₁ := (Finset.mem_inter.mp ha).1
  have ha₂ : a ∈ verts₂ := (Finset.mem_inter.mp ha).2
  have hb₁ : b ∈ verts₁ := (Finset.mem_inter.mp hb).1
  have hb₂ : b ∈ verts₂ := (Finset.mem_inter.mp hb).2
  have he₁ : s(a, b) ∈ (STPart.triangle verts₁ h₁).edgeSet :=
    ⟨a, ha₁, b, hb₁, hab, rfl⟩
  have he₂ : s(a, b) ∈ (STPart.triangle verts₂ h₂).edgeSet :=
    ⟨a, ha₂, b, hb₂, hab, rfl⟩
  exact Set.disjoint_left.mp (P.pairwiseDisjoint hT₁ hT₂ hne) he₁ he₂

private lemma distinct_stars_of_disjoint_edges {V : Type*} {P : STPartition (⊤ : SimpleGraph V)}
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hd : Disjoint ({u₁, v₁} : Set V) {u₂, v₂}) :
    P.partOfEdge s(u₁, v₁) ((⊤ : SimpleGraph V).mem_edgeSet.mpr h₁) ≠
      P.partOfEdge s(u₂, v₂) ((⊤ : SimpleGraph V).mem_edgeSet.mpr h₂) := by
  intro heq
  have he₁ := P.mem_partOfEdge_edgeSet ((⊤ : SimpleGraph V).mem_edgeSet.mpr h₁)
  have he₂ := P.mem_partOfEdge_edgeSet ((⊤ : SimpleGraph V).mem_edgeSet.mpr h₂)
  rw [← heq] at he₂
  obtain ⟨w, hw₁, hw₂⟩ := (P.partOfEdge s(u₁, v₁) _).pairwise_inter_nonempty_of_mem_edgeSet he₁ he₂
  have hw₁' : w ∈ ({u₁, v₁} : Set V) := by
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> simp
  have hw₂' : w ∈ ({u₂, v₂} : Set V) := by
    rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> simp
  exact Set.disjoint_left.mp hd hw₁' hw₂'

private lemma triangles_encard_le_one_case_two {V : Type*} [Finite V]
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    (htri_card : P.triangles.encard = 2)
    (hall_tri : ∀ x : V, P.InAnyTriangle x) : False := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hgt1 : 1 < P.triangles.encard := by
    rw [htri_card]
    exact (Nat.cast_lt (α := ℕ∞)).mpr (by decide : 1 < 2)
  obtain ⟨T₁, T₂, hT₁, hT₂, hne⟩ := Set.one_lt_encard_iff.mp hgt1
  have hT_fin : P.triangles.Finite := P.parts_finite.subset fun _ hp ↦ hp.1
  have hT_eq : P.triangles = {T₁, T₂} := by
    have hsub : ({T₁, T₂} : Finset (STPart (⊤ : SimpleGraph V))) ⊆ hT_fin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hT₁
      · rw [Finset.mem_singleton.mp hp]; exact hT₂
    have hcard : hT_fin.toFinset.card = 2 := by
      have hcast : (hT_fin.toFinset.card : ℕ∞) = 2 := by
        rw [← Set.Finite.encard_eq_coe_toFinset_card, htri_card]
      exact Nat.cast_injective hcast
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
    ext p
    rw [← hT_fin.mem_toFinset, ← heq]
    simp
  cases hT₁_eq : T₁ with
  | star => rw [hT₁_eq] at hT₁; have h := hT₁.2; rw [STPart.isTriangle_star] at h; exact h.elim
  | triangle verts₁ h₁ =>
    cases hT₂_eq : T₂ with
    | star => rw [hT₂_eq] at hT₂; have h := hT₂.2; rw [STPart.isTriangle_star] at h; exact h.elim
    | triangle verts₂ h₂ =>
      subst hT₁_eq hT₂_eq
      have huniv : verts₁ ∪ verts₂ = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        obtain ⟨p, hp, hpx⟩ := hall_tri x
        have hp_tri : p ∈ P.triangles := by
          refine ⟨hp, ?_⟩
          cases hp_eq : p with
          | star => rw [hp_eq, STPart.inTriangle_star] at hpx; exact hpx.elim
          | triangle => rw [STPart.isTriangle_triangle]; trivial
        rw [hT_eq] at hp_tri
        rcases hp_tri with rfl | rfl
        · left; rwa [STPart.inTriangle_triangle] at hpx
        · right; rwa [STPart.inTriangle_triangle] at hpx
      have hinter_le := triangle_inter_card_le_one hT₁.1 hT₂.1 hne
      by_cases hdisj : Disjoint verts₁ verts₂
      · have hcardV : Nat.card V = 6 := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv,
            Finset.card_union_of_disjoint hdisj, h₁.card_eq, h₂.card_eq]
        have hP_card : P.parts.ncard = 4 := by
          rw [P.parts_ncard_of_isOptimal_top (by omega) hopt, hcardV]
        obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, hva⟩ := Finset.card_eq_three.mp h₁.card_eq
        obtain ⟨b₀, b₁, b₂, hb01, hb02, hb12, hvb⟩ := Finset.card_eq_three.mp h₂.card_eq
        have ha0 : a₀ ∈ verts₁ := hva ▸ by simp
        have ha1 : a₁ ∈ verts₁ := hva ▸ by simp
        have ha2 : a₂ ∈ verts₁ := hva ▸ by simp
        have hb0 : b₀ ∈ verts₂ := hvb ▸ by simp
        have hb1 : b₁ ∈ verts₂ := hvb ▸ by simp
        have hb2 : b₂ ∈ verts₂ := hvb ▸ by simp
        have hnab : ∀ {a b}, a ∈ verts₁ → b ∈ verts₂ → a ≠ b := fun ha hb heq ↦
          Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
        let e₀ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hnab ha0 hb0)
        let e₁ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hnab ha1 hb1)
        let e₂ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hnab ha2 hb2)
        let p₀ := P.partOfEdge s(a₀, b₀) e₀
        let p₁ := P.partOfEdge s(a₁, b₁) e₁
        let p₂ := P.partOfEdge s(a₂, b₂) e₂
        have hp_not_tri : ∀ {a b} (ha : a ∈ verts₁) (hb : b ∈ verts₂)
            (h : s(a, b) ∈ (⊤ : SimpleGraph V).edgeSet),
            P.partOfEdge s(a, b) h ≠ .triangle verts₁ h₁ ∧
            P.partOfEdge s(a, b) h ≠ .triangle verts₂ h₂ := fun ha hb h ↦ by
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hm := P.mem_partOfEdge_edgeSet h
            rw [heq] at hm
            exact Finset.disjoint_left.mp hdisj (mem_of_mem_edgeSet_triangle hm).2 hb
          · have hm := P.mem_partOfEdge_edgeSet h
            rw [heq] at hm
            exact Finset.disjoint_left.mp hdisj ha (mem_of_mem_edgeSet_triangle hm).1
        have hp01 : p₀ ≠ p₁ := distinct_stars_of_disjoint_edges (hnab ha0 hb0) (hnab ha1 hb1)
          (Set.disjoint_left.mpr fun w hw0 hw1 ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 hw1
            rcases hw0 with rfl | rfl <;> rcases hw1 with h | h
            · exact ha01 h
            · exact hnab ha0 hb1 h
            · exact hnab ha1 hb0 h.symm
            · exact hb01 h)
        have hp02 : p₀ ≠ p₂ := distinct_stars_of_disjoint_edges (hnab ha0 hb0) (hnab ha2 hb2)
          (Set.disjoint_left.mpr fun w hw0 hw2 ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 hw2
            rcases hw0 with rfl | rfl <;> rcases hw2 with h | h
            · exact ha02 h
            · exact hnab ha0 hb2 h
            · exact hnab ha2 hb0 h.symm
            · exact hb02 h)
        have hp12 : p₁ ≠ p₂ := distinct_stars_of_disjoint_edges (hnab ha1 hb1) (hnab ha2 hb2)
          (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
            · exact ha12 h
            · exact hnab ha1 hb2 h
            · exact hnab ha2 hb1 h.symm
            · exact hb12 h)
        let S : Finset (STPart (⊤ : SimpleGraph V)) :=
          {.triangle verts₁ h₁, .triangle verts₂ h₂, p₀, p₁, p₂}
        have hS_sub : S ⊆ P.parts_finite.toFinset := fun p hp ↦ by
          rw [Set.Finite.mem_toFinset]
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          exacts [hT₁.1, hT₂.1, P.partOfEdge_mem e₀, P.partOfEdge_mem e₁, P.partOfEdge_mem e₂]
        have hS_card : S.card = 5 := by
          have hn0 := hp_not_tri ha0 hb0 e₀
          have hn1 := hp_not_tri ha1 hb1 e₁
          have hn2 := hp_not_tri ha2 hb2 e₂
          dsimp only [S]
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hne, hn0.1.symm, hn1.1.symm, hn2.1.symm⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hn0.2.symm, hn1.2.symm, hn2.2.symm⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hp01, hp02⟩),
            Finset.card_pair hp12]
        have hle5 : 5 ≤ P.parts.ncard := by
          rw [← P.parts_finite.coe_toFinset, Set.ncard_coe_finset, ← hS_card]
          exact Finset.card_le_card hS_sub
        omega
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨w, hw₁, hw₂⟩ := hdisj
        have hinter_eq : verts₁ ∩ verts₂ = {w} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_inter.mpr ⟨hw₁, hw₂⟩, fun z hz ↦ ?_⟩
          exact Finset.card_le_one.mp hinter_le z hz w (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
        have hcardV : Nat.card V = 5 := by
          have hadd := Finset.card_union_add_card_inter verts₁ verts₂
          rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card, h₁.card_eq, h₂.card_eq,
            hinter_eq, Finset.card_singleton] at hadd
          omega
        have hP_card : P.parts.ncard = 3 := by
          rw [P.parts_ncard_of_isOptimal_top (by omega) hopt, hcardV]
        have ha_card : (verts₁.erase w).card = 2 := by rw [Finset.card_erase_of_mem hw₁, h₁.card_eq]
        have hb_card : (verts₂.erase w).card = 2 := by rw [Finset.card_erase_of_mem hw₂, h₂.card_eq]
        obtain ⟨a₁, a₂, ha12, hva⟩ := Finset.card_eq_two.mp ha_card
        obtain ⟨b₁, b₂, hb12, hvb⟩ := Finset.card_eq_two.mp hb_card
        have ha1 : a₁ ∈ verts₁ ∧ a₁ ≠ w := by
          have h := Finset.mem_erase.mp (hva ▸ Finset.mem_insert_self a₁ {a₂})
          exact ⟨h.2, h.1⟩
        have ha2 : a₂ ∈ verts₁ ∧ a₂ ≠ w := by
          have h := Finset.mem_erase.mp
            (hva ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
          exact ⟨h.2, h.1⟩
        have hb1 : b₁ ∈ verts₂ ∧ b₁ ≠ w := by
          have h := Finset.mem_erase.mp (hvb ▸ Finset.mem_insert_self b₁ {b₂})
          exact ⟨h.2, h.1⟩
        have hb2 : b₂ ∈ verts₂ ∧ b₂ ≠ w := by
          have h := Finset.mem_erase.mp
            (hvb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
          exact ⟨h.2, h.1⟩
        have hnab : ∀ {a b}, (a ∈ verts₁ ∧ a ≠ w) → (b ∈ verts₂ ∧ b ≠ w) → a ≠ b :=
          fun {a b} ha hb heq ↦ by
            have hinter_m : a ∈ verts₁ ∩ verts₂ := Finset.mem_inter.mpr ⟨ha.1, heq ▸ hb.1⟩
            rw [hinter_eq, Finset.mem_singleton] at hinter_m
            exact ha.2 hinter_m
        let e₁ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hnab ha1 hb1)
        let e₂ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hnab ha2 hb2)
        let p₁ := P.partOfEdge s(a₁, b₁) e₁
        let p₂ := P.partOfEdge s(a₂, b₂) e₂
        have hp_not_tri : ∀ {a b} (ha : a ∈ verts₁ ∧ a ≠ w) (hb : b ∈ verts₂ ∧ b ≠ w)
            (h : s(a, b) ∈ (⊤ : SimpleGraph V).edgeSet),
            P.partOfEdge s(a, b) h ≠ .triangle verts₁ h₁ ∧
            P.partOfEdge s(a, b) h ≠ .triangle verts₂ h₂ := fun ha hb h ↦ by
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hm := P.mem_partOfEdge_edgeSet h
            rw [heq] at hm
            have hb_inter : _ ∈ verts₁ ∩ verts₂ :=
              Finset.mem_inter.mpr ⟨(mem_of_mem_edgeSet_triangle hm).2, hb.1⟩
            rw [hinter_eq, Finset.mem_singleton] at hb_inter
            exact hb.2 hb_inter
          · have hm := P.mem_partOfEdge_edgeSet h
            rw [heq] at hm
            have ha_inter : _ ∈ verts₁ ∩ verts₂ :=
              Finset.mem_inter.mpr ⟨ha.1, (mem_of_mem_edgeSet_triangle hm).1⟩
            rw [hinter_eq, Finset.mem_singleton] at ha_inter
            exact ha.2 ha_inter
        have hp12 : p₁ ≠ p₂ := distinct_stars_of_disjoint_edges (hnab ha1 hb1) (hnab ha2 hb2)
          (Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
            · exact ha12 h
            · exact hnab ha1 hb2 h
            · exact hnab ha2 hb1 h.symm
            · exact hb12 h)
        let S : Finset (STPart (⊤ : SimpleGraph V)) :=
          {.triangle verts₁ h₁, .triangle verts₂ h₂, p₁, p₂}
        have hS_sub : S ⊆ P.parts_finite.toFinset := fun p hp ↦ by
          rw [Set.Finite.mem_toFinset]
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          exacts [hT₁.1, hT₂.1, P.partOfEdge_mem e₁, P.partOfEdge_mem e₂]
        have hS_card : S.card = 4 := by
          have hn1 := hp_not_tri ha1 hb1 e₁
          have hn2 := hp_not_tri ha2 hb2 e₂
          dsimp only [S]
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hne, hn1.1.symm, hn2.1.symm⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hn1.2.symm, hn2.2.symm⟩),
            Finset.card_pair hp12]
        have hle4 : 4 ≤ P.parts.ncard := by
          rw [← P.parts_finite.coe_toFinset, Set.ncard_coe_finset, ← hS_card]
          exact Finset.card_le_card hS_sub
        omega

private lemma no_starCenter_of_three_triangles {V : Type*} [Finite V]
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    (htri3 : 3 ≤ P.triangles.encard)
    (hdel : ∀ x : V, P.IsStarCenter x → {p ∈ P.triangles | ¬ p.InTriangle x}.encard ≤ 1) :
    ∀ x : V, ¬ P.IsStarCenter x := by
  classical
  intro x hx_center
  have havoid := hdel x hx_center
  have hT_fin : P.triangles.Finite := P.parts_finite.subset fun _ hp ↦ hp.1
  let A := {p ∈ P.triangles | p.InTriangle x}
  let B := {p ∈ P.triangles | ¬ p.InTriangle x}
  have hA_fin : A.Finite := hT_fin.subset fun _ hp ↦ hp.1
  have hB_fin : B.Finite := hT_fin.subset fun _ hp ↦ hp.1
  have htri_union : P.triangles = A ∪ B := by
    ext p; simp [A, B]; tauto
  have hcard_le := Set.encard_union_le A B
  rw [← htri_union] at hcard_le
  have hA_card : 2 ≤ A.encard := by
    have hT3 : 3 ≤ P.triangles.ncard := by
      have h3 : ((3 : ℕ) : ℕ∞) ≤ (P.triangles.ncard : ℕ∞) := by
        simpa [hT_fin.cast_ncard_eq] using htri3
      exact Nat.cast_le.mp h3
    have hB1 : B.ncard ≤ 1 := by
      have h1 : (B.ncard : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := hB_fin.cast_ncard_eq.symm ▸ havoid
      exact Nat.cast_le.mp h1
    have hsum : P.triangles.ncard ≤ A.ncard + B.ncard := by
      rw [← hT_fin.cast_ncard_eq, ← hA_fin.cast_ncard_eq, ← hB_fin.cast_ncard_eq] at hcard_le
      exact Nat.cast_le.mp (hcard_le.trans_eq (Nat.cast_add _ _).symm)
    have hA2 : 2 ≤ A.ncard := by omega
    simpa [← hA_fin.cast_ncard_eq] using (Nat.cast_le (α := ℕ∞)).mpr hA2
  have hgt1 : (1 : ℕ∞) < A.encard :=
    lt_of_lt_of_le ((Nat.cast_lt (α := ℕ∞)).mpr (by decide : 1 < 2)) hA_card
  obtain ⟨T₀, T₁, hT₀A, hT₁A, hT01⟩ := Set.one_lt_encard_iff.mp hgt1
  cases hT₀_eq : T₀ with
  | star =>
    rw [hT₀_eq] at hT₀A
    have h := hT₀A.2
    rw [STPart.inTriangle_star] at h
    exact h.elim
  | triangle verts₀ h₀ =>
    cases hT₁_eq : T₁ with
    | star =>
      rw [hT₁_eq] at hT₁A
      have h := hT₁A.2
      rw [STPart.inTriangle_star] at h
      exact h.elim
    | triangle verts₁ h₁ =>
      subst hT₀_eq hT₁_eq
      have hx₀ : x ∈ verts₀ := by simpa using hT₀A.2
      have hx₁ : x ∈ verts₁ := by simpa using hT₁A.2
      have hinter_le := triangle_inter_card_le_one hT₀A.1.1 hT₁A.1.1 hT01
      have hinter_eq : verts₀ ∩ verts₁ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_inter.mpr ⟨hx₀, hx₁⟩, fun z hz ↦
          Finset.card_le_one.mp hinter_le z hz x (Finset.mem_inter.mpr ⟨hx₀, hx₁⟩)⟩
      obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp
        (show (verts₀.erase x).card = 2 by rw [Finset.card_erase_of_mem hx₀, h₀.card_eq])
      obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp
        (show (verts₁.erase x).card = 2 by rw [Finset.card_erase_of_mem hx₁, h₁.card_eq])
      have hy0 : y ∈ verts₀ ∧ y ≠ x := by
        have h := Finset.mem_erase.mp (hyz_eq ▸ Finset.mem_insert_self y {z}); exact ⟨h.2, h.1⟩
      have hz0 : z ∈ verts₀ ∧ z ≠ x := by
        have h := Finset.mem_erase.mp
          (hyz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
        exact ⟨h.2, h.1⟩
      have hu1 : u ∈ verts₁ ∧ u ≠ x := by
        have h := Finset.mem_erase.mp (huv_eq ▸ Finset.mem_insert_self u {v}); exact ⟨h.2, h.1⟩
      have hv1 : v ∈ verts₁ ∧ v ≠ x := by
        have h := Finset.mem_erase.mp
          (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        exact ⟨h.2, h.1⟩
      have hdisj01 : ∀ {a b}, (a ∈ verts₀ ∧ a ≠ x) → (b ∈ verts₁ ∧ b ≠ x) → a ≠ b :=
        fun {a b} ha hb heq ↦ by
          have hm : a ∈ verts₀ ∩ verts₁ := Finset.mem_inter.mpr ⟨ha.1, heq ▸ hb.1⟩
          rw [hinter_eq, Finset.mem_singleton] at hm
          exact ha.2 hm
      let e₁ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hdisj01 hy0 hu1)
      let e₂ := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hdisj01 hz0 hv1)
      let p₁ := P.partOfEdge s(y, u) e₁
      let p₂ := P.partOfEdge s(z, v) e₂
      have hp12 : p₁ ≠ p₂ := distinct_stars_of_disjoint_edges (hdisj01 hy0 hu1) (hdisj01 hz0 hv1)
        (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact hyz h
          · exact hdisj01 hy0 hv1 h
          · exact hdisj01 hz0 hu1 h.symm
          · exact huv h)
      have hnot_tri_x : ∀ {a b} (ha : a ∈ verts₀ ∧ a ≠ x) (hb : b ∈ verts₁ ∧ b ≠ x),
          let h := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hdisj01 ha hb)
          ¬ (P.partOfEdge s(a, b) h).InTriangle x := fun {a b} ha hb hinx ↦ by
        let h := (⊤ : SimpleGraph V).mem_edgeSet.mpr (hdisj01 ha hb)
        have hp_mem : P.partOfEdge s(a, b) h ∈ P.parts := P.partOfEdge_mem h
        have hep : s(a, b) ∈ (P.partOfEdge s(a, b) h).edgeSet := P.mem_partOfEdge_edgeSet h
        cases hp_eq : P.partOfEdge s(a, b) h with
        | star => rw [hp_eq, STPart.inTriangle_star] at hinx; exact hinx.elim
        | triangle verts hclique =>
          rw [hp_eq, STPart.inTriangle_triangle] at hinx
          rw [hp_eq] at hep hp_mem
          have hm := mem_of_mem_edgeSet_triangle hep
          have heqT : STPart.triangle verts hclique = STPart.triangle verts₀ h₀ := by
            by_contra hneT
            have hsax : s(a, x) ∈ (STPart.triangle verts hclique).edgeSet :=
              ⟨a, hm.1, x, hinx, ha.2, rfl⟩
            have hsax0 : s(a, x) ∈ (STPart.triangle verts₀ h₀).edgeSet :=
              ⟨a, ha.1, x, hx₀, ha.2, rfl⟩
            exact Set.disjoint_left.mp (P.pairwiseDisjoint hp_mem hT₀A.1.1 hneT) hsax hsax0
          have hverts_eq : verts = verts₀ := by
            have := congrArg (fun t : STPart (⊤ : SimpleGraph V) ↦
              match t with | .triangle vs _ => vs | .star _ _ _ _ => ∅) heqT
            exact this
          have hb_in0 : _ ∈ verts₀ := hverts_eq ▸ hm.2
          exact hdisj01 ⟨hb_in0, hb.2⟩ hb rfl
      have hnot_both_B : ¬ (p₁ ∈ B ∧ p₂ ∈ B) := by
        rintro ⟨h1B, h2B⟩
        exact hp12 (Set.encard_le_one_iff.mp havoid p₁ p₂ h1B h2B)
      have hor_star : p₁.IsStar ∨ p₂.IsStar := by
        rcases not_and_or.mp hnot_both_B with hn1 | hn2
        · left
          rcases p₁.isStar_or_isTriangle with hs | ht
          · exact hs
          · exact absurd ⟨⟨P.partOfEdge_mem e₁, ht⟩, hnot_tri_x hy0 hu1⟩ hn1
        · right
          rcases p₂.isStar_or_isTriangle with hs | ht
          · exact hs
          · exact absurd ⟨⟨P.partOfEdge_mem e₂, ht⟩, hnot_tri_x hz0 hv1⟩ hn2
      rcases hor_star with hp1_star | hp2_star
      · rcases isStarCenter_mem_of_partOfEdge_isStar e₁ hp1_star with hyc | huc
        · exact hy0.2 (P.eq_of_isStarCenter_of_triangle_mem hopt hT₀A.1.1 hy0.1 hx₀ hyc hx_center)
        · exact hu1.2 (P.eq_of_isStarCenter_of_triangle_mem hopt hT₁A.1.1 hu1.1 hx₁ huc hx_center)
      · rcases isStarCenter_mem_of_partOfEdge_isStar e₂ hp2_star with hzc | hvc
        · exact hz0.2 (P.eq_of_isStarCenter_of_triangle_mem hopt hT₀A.1.1 hz0.1 hx₀ hzc hx_center)
        · exact hv1.2 (P.eq_of_isStarCenter_of_triangle_mem hopt hT₁A.1.1 hv1.1 hx₁ hvc hx_center)

private lemma triangles_encard_le_one_case_three {V : Type*} [Finite V]
    (hn : 5 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    (htri3 : 3 ≤ P.triangles.encard)
    (hdel : ∀ x : V, P.IsStarCenter x → {p ∈ P.triangles | ¬ p.InTriangle x}.encard ≤ 1) :
    False := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hno_center := no_starCenter_of_three_triangles hopt htri3 hdel
  have hall_tri : ∀ p ∈ P.parts, p.IsTriangle := fun p hp ↦ by
    rcases p.isStar_or_isTriangle with hs | ht
    · obtain ⟨c, hc⟩ := STPart.exists_center_of_isStar hs
      exact absurd ⟨p, hp, hc⟩ (hno_center c)
    · exact ht
  let partsFin := P.parts_finite.toFinset
  let edgeFin (p : STPart (⊤ : SimpleGraph V)) : Finset (Sym2 V) :=
    ((⊤ : SimpleGraph V).edgeFinset.finite_toSet.subset
      (by simpa [coe_edgeFinset] using p.edgeSet_subset)).toFinset
  have hedgeFin_coe : ∀ p, (edgeFin p : Set (Sym2 V)) = p.edgeSet := fun p ↦ by
    simp [edgeFin]
  have hpw : (partsFin : Set (STPart (⊤ : SimpleGraph V))).PairwiseDisjoint edgeFin := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, hedgeFin_coe, hedgeFin_coe]
    exact P.pairwiseDisjoint (P.parts_finite.mem_toFinset.mp hp₁)
      (P.parts_finite.mem_toFinset.mp hp₂) hne
  have hbi : partsFin.biUnion edgeFin = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    rw [Finset.mem_biUnion, mem_edgeFinset]
    constructor
    · rintro ⟨p, _, hep⟩
      rw [Set.Finite.mem_toFinset] at hep
      exact p.edgeSet_subset hep
    · intro he
      exact ⟨P.partOfEdge e he, (Set.Finite.mem_toFinset _).mpr (P.partOfEdge_mem he),
        (Set.Finite.mem_toFinset _).mpr (P.mem_partOfEdge_edgeSet he)⟩
  have hcard_each : ∀ p ∈ partsFin, (edgeFin p).card = 3 := fun p hp ↦ by
    have hp_mem : p ∈ P.parts := P.parts_finite.mem_toFinset.mp hp
    have htri := hall_tri p hp_mem
    cases p with
    | star => rw [STPart.isTriangle_star] at htri; exact htri.elim
    | triangle verts hclique =>
      have hcast : ((edgeFin (.triangle verts hclique)).card : ℕ∞) = 3 := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hedgeFin_coe]
        exact STPart.edgeSet_triangle_encard verts hclique
      exact Nat.cast_injective hcast
  have hsum_edges : (⊤ : SimpleGraph V).edgeFinset.card = 3 * partsFin.card := by
    rw [← hbi, Finset.card_biUnion hpw, Finset.sum_congr rfl hcard_each, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hparts_card : partsFin.card = Nat.card V - 2 := by
    rw [← Set.ncard_coe_finset P.parts_finite.toFinset, P.parts_finite.coe_toFinset]
    exact P.parts_ncard_of_isOptimal_top (by omega) hopt
  have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = (Nat.card V).choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]
  rw [htop_card, hparts_card, Nat.choose_two_right] at hsum_edges
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  rw [hk] at hsum_edges
  have hmul := congrArg (· * 2) hsum_edges
  have hparity : 2 ∣ (k + 5) * (k + 5 - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m + 2, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m + 3, by omega⟩ _
  rw [Nat.div_mul_cancel hparity] at hmul
  have hexpand : (k + 5) * (k + 5 - 1) = k * k + 9 * k + 20 := by
    rw [show k + 5 - 1 = k + 4 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [hexpand] at hmul
  have hk2 : 0 ≤ k * k := Nat.zero_le _
  omega

universe u

private lemma triangles_encard_le_one_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V], Nat.card V = n →
      ∀ P : STPartition (⊤ : SimpleGraph V), P.IsOptimal → P.triangles.encard ≤ 1 := by
  intro n
  refine @Nat.strong_induction_on
    (fun m ↦ ∀ {V : Type u} [Finite V], Nat.card V = m →
      ∀ P : STPartition (⊤ : SimpleGraph V), P.IsOptimal → P.triangles.encard ≤ 1) n ?_
  intro n ih V _ hcardV P hopt
  by_contra! hgt
  have hge2 : 2 ≤ P.triangles.encard := Order.add_one_le_of_lt hgt
  obtain ⟨T₁, T₂, hT₁, hT₂, hne⟩ := Set.one_lt_encard_iff.mp hgt
  have hn5 : 5 ≤ n := by
    classical
    have : Fintype V := Fintype.ofFinite V
    cases hT₁_eq : T₁ with
    | star => rw [hT₁_eq] at hT₁; have h := hT₁.2; rw [STPart.isTriangle_star] at h; exact h.elim
    | triangle verts₁ h₁ =>
      cases hT₂_eq : T₂ with
      | star => rw [hT₂_eq] at hT₂; have h := hT₂.2; rw [STPart.isTriangle_star] at h; exact h.elim
      | triangle verts₂ h₂ =>
        subst hT₁_eq hT₂_eq
        have hinter := triangle_inter_card_le_one hT₁.1 hT₂.1 hne
        have hadd := Finset.card_union_add_card_inter verts₁ verts₂
        have huniv : (verts₁ ∪ verts₂).card ≤ n := by
          rw [← hcardV, Nat.card_eq_fintype_card]
          exact Finset.card_le_univ _
        rw [h₁.card_eq, h₂.card_eq] at hadd
        omega
  have hdel : ∀ x : V, P.IsStarCenter x →
      {p ∈ P.triangles | ¬ p.InTriangle x}.encard ≤ 1 := by
    intro x hx
    have hV' : Nat.card {v : V // v ≠ x} = n - 1 := by rw [natCard_subtype_ne x, hcardV]
    have hopt' := deleteVertex_isOptimal (by omega) hopt hx
    rw [← deleteVertex_triangles_encard P x]
    exact ih (n - 1) (by omega) hV' (deleteVertex P x) hopt'
  have hall_tri : ∀ x : V, P.InAnyTriangle x := by
    intro x
    by_contra hx_not
    have hx_not_star : ¬ P.IsStarCenter x := by
      intro hx_star
      have havoid : {p ∈ P.triangles | ¬ p.InTriangle x} = P.triangles := by
        ext p
        simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hp hp_in
        exact hx_not ⟨p, hp.1, hp_in⟩
      have hle1 := hdel x hx_star
      rw [havoid] at hle1
      exact absurd (hge2.trans hle1) (by decide)
    cases hT₁_eq : T₁ with
    | star => rw [hT₁_eq] at hT₁; have h := hT₁.2; rw [STPart.isTriangle_star] at h; exact h.elim
    | triangle verts₁ h₁ =>
      subst hT₁_eq
      obtain ⟨a, ha, b, hb, hab⟩ := two_distinct_of_isNClique_three h₁
      have hxa : (⊤ : SimpleGraph V).Adj x a := fun heq ↦
        hx_not ⟨.triangle verts₁ h₁, hT₁.1, by rw [STPart.inTriangle_triangle]; exact heq ▸ ha⟩
      have hxb : (⊤ : SimpleGraph V).Adj x b := fun heq ↦
        hx_not ⟨.triangle verts₁ h₁, hT₁.1, by rw [STPart.inTriangle_triangle]; exact heq ▸ hb⟩
      exact hx_not_star (P.isStarCenter_of_not_inAnyTriangle_of_two_adj hopt hT₁.1 hx_not
        hab ha hb hxa hxb)
  rcases eq_or_lt_of_le hge2 with h2 | hgt2
  · exact triangles_encard_le_one_case_two hopt h2.symm hall_tri
  · exact triangles_encard_le_one_case_three (hcardV ▸ hn5) hopt
      (Order.add_one_le_of_lt hgt2) hdel

/-- Every optimal `ST`-partition `P` of `⊤ : SimpleGraph V` on a finite vertex type `V` contains
at most one triangle. -/
theorem STPartition.triangles_encard_le_one_of_isOptimal_top {V : Type*} [Finite V]
    {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) :
    P.triangles.encard ≤ 1 :=
  triangles_encard_le_one_aux (Nat.card V) rfl P hopt

/-- Every optimal `ST`-partition `P` of `⊤ : SimpleGraph (Fin n)` contains at most one
triangle. -/
theorem STPartition.triangles_encard_le_one_of_isOptimal_top_fin {n : ℕ}
    {P : STPartition (⊤ : SimpleGraph (Fin n))} (hopt : P.IsOptimal) :
    P.triangles.encard ≤ 1 :=
  P.triangles_encard_le_one_of_isOptimal_top hopt

/-- Every optimal `ST`-partition `P` of `⊤ : SimpleGraph V` on a finite vertex type `V` with
`3 ≤ Nat.card V` contains exactly one triangle. -/
theorem STPartition.triangles_encard_eq_one_of_isOptimal_top {V : Type*} [Finite V]
    (hn : 3 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) :
    P.triangles.encard = 1 := by
  classical
  have hle := P.triangles_encard_le_one_of_isOptimal_top hopt
  by_contra hne
  have htri0 : P.triangles.encard = 0 := by
    have hfin : P.triangles.Finite := P.parts_finite.subset fun _ hp ↦ hp.1
    rw [← hfin.cast_ncard_eq] at hle hne ⊢
    norm_cast at hle hne ⊢
    omega
  have hemp : P.triangles = ∅ := Set.encard_eq_zero.mp htri0
  have hstars_eq : P.stars = P.parts := by
    ext p
    rw [STPartition.mem_stars_iff, and_iff_left_iff_imp]
    intro hp
    rcases p.isStar_or_isTriangle with hs | ht
    · exact hs
    · have : p ∈ P.triangles := ⟨hp, ht⟩
      rw [hemp] at this
      exact this.elim
  have hnot_two : ∀ u v : V, ¬ P.IsStarCenter u → ¬ P.IsStarCenter v → u = v := by
    intro u v hu hv
    by_contra huv
    have hed : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet := (⊤ : SimpleGraph V).mem_edgeSet.mpr huv
    have hp_star : (P.partOfEdge s(u, v) hed).IsStar := by
      have hp_mem : P.partOfEdge s(u, v) hed ∈ P.stars := hstars_eq ▸ P.partOfEdge_mem hed
      rw [STPartition.mem_stars_iff] at hp_mem
      exact hp_mem.2
    rcases isStarCenter_mem_of_partOfEdge_isStar hed hp_star with hcu | hcv
    · exact hu hcu
    · exact hv hcv
  have hcenters : ((Nat.card V - 1 : ℕ) : ℕ∞) ≤ {x : V | P.IsStarCenter x}.encard := by
    have : Fintype V := Fintype.ofFinite V
    by_cases hall : ∀ x : V, P.IsStarCenter x
    · have huniv : {x : V | P.IsStarCenter x} = Set.univ := Set.eq_univ_of_forall hall
      rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    · push Not at hall
      obtain ⟨w, hw⟩ := hall
      have hsub : (Set.univ \ {w} : Set V) ⊆ {x : V | P.IsStarCenter x} := fun x hx ↦ by
        by_contra hnx
        exact hx.2 (hnot_two x w hnx hw)
      have hcard_w : (Set.univ \ {w} : Set V).encard = ((Nat.card V - 1 : ℕ) : ℕ∞) := by
        have heq : (Set.univ \ {w} : Set V) = ((Finset.univ.erase w : Finset V) : Set V) := by
          ext x; simp
        rw [heq, Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ w),
          Finset.card_univ, ← Nat.card_eq_fintype_card]
      rw [← hcard_w]
      exact Set.encard_le_encard hsub
  have hchain : ((Nat.card V - 1 : ℕ) : ℕ∞) ≤ ((Nat.card V - 2 : ℕ) : ℕ∞) :=
    hcenters.trans (P.card_starCenters_le.trans
      (by rw [hstars_eq, P.parts_encard_of_isOptimal_top hn hopt]))
  norm_cast at hchain
  omega

/-- Every optimal `ST`-partition `P` of `⊤ : SimpleGraph (Fin n)` (`3 ≤ n`) contains exactly one
triangle. -/
theorem STPartition.triangles_encard_eq_one_of_isOptimal_top_fin {n : ℕ} (hn : 3 ≤ n)
    {P : STPartition (⊤ : SimpleGraph (Fin n))} (hopt : P.IsOptimal) :
    P.triangles.encard = 1 := by
  simpa [Nat.card_fin] using
    P.triangles_encard_eq_one_of_isOptimal_top (by simpa [Nat.card_fin] using hn) hopt

end MainTheorem

/-! ### 4. `4 ≤ Nat.card V` Structural Dichotomy and Non-Vacuity Witnesses -/

section DichotomyAndWitnesses

/-- When `3 ≤ Nat.card V`, any optimal `ST`-partition `P` of `⊤ : SimpleGraph V` has a unique
triangle `STPart.triangle verts hclique`. -/
theorem STPartition.exists_unique_triangle_of_isOptimal_top {V : Type*} [Finite V]
    (hn : 3 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal) :
    ∃ verts : Finset V, ∃ hclique : (⊤ : SimpleGraph V).IsNClique 3 verts,
      P.triangles = {STPart.triangle verts hclique} := by
  obtain ⟨p, hp⟩ := Set.encard_eq_one.mp (P.triangles_encard_eq_one_of_isOptimal_top hn hopt)
  have hp_mem : p ∈ P.triangles := hp ▸ Set.mem_singleton p
  cases p with
  | star =>
    have h := hp_mem.2
    rw [STPart.isTriangle_star] at h
    exact h.elim
  | triangle verts hclique => exact ⟨verts, hclique, hp⟩

/-- When `4 ≤ Nat.card V`, no vertex of the unique triangle in an optimal `ST`-partition `P` of
`⊤ : SimpleGraph V` can be the center of a star in `P`. -/
theorem STPartition.not_isStarCenter_of_mem_triangle_of_isOptimal_top {V : Type*} [Finite V]
    (hn : 4 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    {verts : Finset V} {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ P.parts) {x : V} (hx : x ∈ verts) :
    ¬ P.IsStarCenter x := by
  intro hx_center
  have hopt' := deleteVertex_isOptimal hn hopt hx_center
  have hn' : 3 ≤ Nat.card {v : V // v ≠ x} := by rw [natCard_subtype_ne x]; omega
  have htri1 := (deleteVertex P x).triangles_encard_eq_one_of_isOptimal_top hn' hopt'
  obtain ⟨verts₀, h₀, huniq⟩ := P.exists_unique_triangle_of_isOptimal_top (by omega) hopt
  have hTeq : STPart.triangle verts hclique = STPart.triangle verts₀ h₀ := by
    have hmem : STPart.triangle verts hclique ∈ P.triangles :=
      ⟨hT, by rw [STPart.isTriangle_triangle]; trivial⟩
    rw [huniq, Set.mem_singleton_iff] at hmem
    exact hmem
  have hemp : {p ∈ P.triangles | ¬ p.InTriangle x} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hp
    rw [huniq, Set.mem_singleton_iff] at hp
    rw [hp, ← hTeq, STPart.inTriangle_triangle]
    exact hx
  rw [deleteVertex_triangles_encard, hemp, Set.encard_empty] at htri1
  exact zero_ne_one htri1

/-- When `4 ≤ Nat.card V`, every vertex outside the unique triangle in an optimal `ST`-partition
`P` of `⊤ : SimpleGraph V` is the center of a star in `P`. -/
theorem STPartition.isStarCenter_of_not_mem_triangle_of_isOptimal_top {V : Type*} [Finite V]
    (hn : 4 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    {verts : Finset V} {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ P.parts) {y : V} (hy : y ∉ verts) :
    P.IsStarCenter y := by
  obtain ⟨verts₀, h₀, huniq⟩ := P.exists_unique_triangle_of_isOptimal_top (by omega) hopt
  have hTeq : STPart.triangle verts hclique = STPart.triangle verts₀ h₀ := by
    have hmem : STPart.triangle verts hclique ∈ P.triangles :=
      ⟨hT, by rw [STPart.isTriangle_triangle]; trivial⟩
    rw [huniq, Set.mem_singleton_iff] at hmem
    exact hmem
  have hy_not : ¬ P.InAnyTriangle y := by
    rintro ⟨p, hp, hpy⟩
    have hp_tri : p ∈ P.triangles := by
      refine ⟨hp, ?_⟩
      cases hp_eq : p with
      | star => rw [hp_eq, STPart.inTriangle_star] at hpy; exact hpy.elim
      | triangle => rw [STPart.isTriangle_triangle]; trivial
    rw [huniq, Set.mem_singleton_iff] at hp_tri
    rw [hp_tri, ← hTeq, STPart.inTriangle_triangle] at hpy
    exact hy hpy
  obtain ⟨a, ha, b, hb, hab⟩ := two_distinct_of_isNClique_three hclique
  exact P.isStarCenter_of_not_inAnyTriangle_of_two_adj hopt hT hy_not hab ha hb
    (ne_of_mem_of_not_mem ha hy).symm (ne_of_mem_of_not_mem hb hy).symm

/-- When `4 ≤ Nat.card V`, every cross-edge `s(a, y)` joining a vertex `a` of the unique triangle
in an optimal `ST`-partition `P` of `⊤ : SimpleGraph V` to a vertex `y` outside it belongs to a
star centered at `y`. -/
theorem STPartition.partOfEdge_isStarAt_of_mem_triangle_of_not_mem {V : Type*} [Finite V]
    (hn : 4 ≤ Nat.card V) {P : STPartition (⊤ : SimpleGraph V)} (hopt : P.IsOptimal)
    {verts : Finset V} {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ P.parts) {a y : V} (ha : a ∈ verts) (hy : y ∉ verts) :
    (P.partOfEdge s(a, y)
      ((⊤ : SimpleGraph V).mem_edgeSet.mpr (ne_of_mem_of_not_mem ha hy))).IsStarAt y := by
  let hay : s(a, y) ∈ (⊤ : SimpleGraph V).edgeSet :=
    (⊤ : SimpleGraph V).mem_edgeSet.mpr (ne_of_mem_of_not_mem ha hy)
  have hp_mem : P.partOfEdge s(a, y) hay ∈ P.parts := P.partOfEdge_mem hay
  have hep : s(a, y) ∈ (P.partOfEdge s(a, y) hay).edgeSet := P.mem_partOfEdge_edgeSet hay
  have hp_star : (P.partOfEdge s(a, y) hay).IsStar := by
    rcases (P.partOfEdge s(a, y) hay).isStar_or_isTriangle with hs | ht
    · exact hs
    · exfalso
      obtain ⟨verts₀, h₀, huniq⟩ := P.exists_unique_triangle_of_isOptimal_top (by omega) hopt
      have hp_eq : P.partOfEdge s(a, y) hay = STPart.triangle verts₀ h₀ := by
        have h : P.partOfEdge s(a, y) hay ∈ P.triangles := ⟨hp_mem, ht⟩
        rwa [huniq, Set.mem_singleton_iff] at h
      have hT_eq : STPart.triangle verts hclique = STPart.triangle verts₀ h₀ := by
        have h : STPart.triangle verts hclique ∈ P.triangles :=
          ⟨hT, by rw [STPart.isTriangle_triangle]; trivial⟩
        rwa [huniq, Set.mem_singleton_iff] at h
      rw [hp_eq, ← hT_eq] at hep
      exact hy (mem_of_mem_edgeSet_triangle hep).2
  obtain ⟨c, hc⟩ := STPart.exists_center_of_isStar hp_star
  cases hp_eq : P.partOfEdge s(a, y) hay with
  | triangle => rw [hp_eq, STPart.isStar_triangle] at hp_star; exact hp_star.elim
  | star c' L hne hadj =>
    rw [hp_eq, STPart.isStarAt_star] at hc
    subst hc
    rw [hp_eq] at hep
    rcases Sym2.mem_iff.mp (center_mem_of_mem_edgeSet_star hep) with hca | hcy
    · exfalso
      exact P.not_isStarCenter_of_mem_triangle_of_isOptimal_top hn hopt hT (hca ▸ ha)
        ⟨P.partOfEdge s(a, y) hay, hp_mem, by rw [hp_eq, STPart.isStarAt_star]⟩
    · rw [STPart.isStarAt_star]
      exact hcy

/-- Non-vacuity boundary witness on `Fin 3`: the single-triangle `ST`-partition of
`⊤ : SimpleGraph (Fin 3)` is optimal with `parts.encard = 1`, `triangles.encard = 1`, and no star
centers. -/
theorem exists_optimal_stPartition_top_fin_three :
    ∃ (P : STPartition (⊤ : SimpleGraph (Fin 3)))
      (hclique : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 ({0, 1, 2} : Finset (Fin 3))),
      P.IsOptimal ∧ P.triangles = {STPart.triangle {0, 1, 2} hclique} ∧
        P.parts.encard = 1 ∧ P.triangles.encard = 1 ∧ ∀ x : Fin 3, ¬ P.IsStarCenter x := by
  have hclique : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 ({0, 1, 2} : Finset (Fin 3)) :=
    ⟨fun _ _ _ _ huv ↦ huv, by decide⟩
  let T : STPart (⊤ : SimpleGraph (Fin 3)) := STPart.triangle {0, 1, 2} hclique
  let P : STPartition (⊤ : SimpleGraph (Fin 3)) :=
    { parts := {T}
      pairwiseDisjoint := Set.pairwiseDisjoint_singleton T _
      biUnion_edgeSet := by
        ext e
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        induction e using Sym2.ind with | _ u v =>
        dsimp only [T]
        simp only [exists_eq_left, mem_edgeSet_triangle_top_iff, mem_edgeSet]
        exact ⟨fun ⟨_, _, huv⟩ ↦ huv, fun huv ↦ ⟨by fin_cases u <;> decide,
          by fin_cases v <;> decide, huv⟩⟩ }
  have hparts : P.parts.encard = 1 := Set.encard_singleton T
  have hopt : P.IsOptimal := by
    rw [P.isOptimal_iff_parts_encard_eq, hparts,
      chromaticNumber_compl_lineGraph_top (by simp)]
    simp
  have htri : P.triangles = {T} := by
    ext p
    rw [STPartition.mem_triangles_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ ⟨hp, by rw [hp, STPart.isTriangle_triangle]; trivial⟩⟩
  refine ⟨P, hclique, hopt, htri, hparts, by rw [htri, Set.encard_singleton], ?_⟩
  rintro x ⟨p, hp, hstar⟩
  rw [Set.mem_singleton_iff.mp hp, STPart.isStarAt_triangle] at hstar
  exact hstar

/-- Joint non-vacuity witness on `Fin 4`: applying the `4 ≤ Nat.card V` dichotomy theorems to
`exists_optimal_stPartition_top_fin_four` verifies `IsStarCenter 3`, `¬ IsStarCenter 0`, unique
triangle `{0, 1, 2}`, and star ownership of cross-edge `s(0, 3)`. -/
theorem exists_optimal_stPartition_top_fin_four_dichotomy :
    ∃ (P : STPartition (⊤ : SimpleGraph (Fin 4)))
      (hclique : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4))),
      P.IsOptimal ∧ P.triangles = {STPart.triangle {0, 1, 2} hclique} ∧
        P.triangles.encard = 1 ∧ ¬ P.IsStarCenter 0 ∧ P.IsStarCenter 3 ∧
        (P.partOfEdge s(0, 3)
          ((⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr (by decide))).IsStarAt 3 := by
  obtain ⟨P, hclique, hopt, hT, _, h3_star, _⟩ := exists_optimal_stPartition_top_fin_four
  have hn4 : 4 ≤ Nat.card (Fin 4) := by simp
  have h0_mem : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have h3_nmem : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have htri1 : P.triangles.encard = 1 :=
    P.triangles_encard_eq_one_of_isOptimal_top_fin (by decide) hopt
  obtain ⟨verts₀, h₀, huniq⟩ := P.exists_unique_triangle_of_isOptimal_top (by simp) hopt
  have hT_eq : STPart.triangle {0, 1, 2} hclique = STPart.triangle verts₀ h₀ := by
    have hmem : STPart.triangle {0, 1, 2} hclique ∈ P.triangles :=
      ⟨hT, by rw [STPart.isTriangle_triangle]; trivial⟩
    rwa [huniq, Set.mem_singleton_iff] at hmem
  refine ⟨P, hclique, hopt, hT_eq ▸ huniq, htri1,
    P.not_isStarCenter_of_mem_triangle_of_isOptimal_top hn4 hopt hT h0_mem,
    h3_star,
    P.partOfEdge_isStarAt_of_mem_triangle_of_not_mem hn4 hopt hT h0_mem h3_nmem⟩

end DichotomyAndWitnesses

end Papers.arxiv_2201_05605
