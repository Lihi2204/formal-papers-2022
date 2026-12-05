module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2208_03194.Graphs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint

/-!
# Creating and Combining Logical Graphs

Formalizes Section 5 of Lucas Dixon, "Basic Elements of Logical Graphs" (`arXiv:2208.03194`,
`paper.md`, Definitions 7–12 and Equations (5)–(12)).

## Main definitions

- `VertexNameSpace`: infinite ambient vertex-name supply (`base`, disjoint embeddings `inl`/`inr`),
  canonically instantiated on `ℕ` (`0`, `2n + 1`, `2n + 2`).
- `LabelledGraph.empty` (`0`) and `LabelledGraph.singleton` (Definition 7, `paper.md:288`).
- `LabelledGraph.VertexEquiv` (`=_v`, Definition 8, `paper.md:290`).
- `LabelledGraph.mapEmb`, `LabelledGraph.mapLeft` (`H₁`), `LabelledGraph.mapRight` (`K₂`).
- `LabelledGraph.add` (`H + K`, Definition 10) and `LabelledGraph.IsVertexAdd` (`=_v H + K`,
  Definition 9, `paper.md:294-305`).
- `LabelledGraph.sub` (`H - K`, Definition 11, `paper.md:308`).
- `LabelledGraph.implies` (`H → K`, Definition 12, `paper.md:336`).
- `LabelledGraph.addSum`, `LabelledGraph.impliesSum`: polymorphic `V₁ ⊕ V₂` counterparts.
- `LabelledGraph.addList`: finite graph sum `Σ` used in Section 6.

## Main results

- `eq5_sub_add_ne`, `eq6_sub_add_assoc_ne`: non-stability of vertex-sensitive subtraction
  (`paper.md:313-314`).
- `eq7_add_sub_left`, `eq8_add_sub_right`: cancellation after disjoint-union renaming
  (`paper.md:321-322`).
- `eq9_empty_add`, `eq10_add_comm`, `eq11_add_assoc`, `eq12_sub_self`: monoid and subtraction
  identities (`paper.md:329-332`).
- `LabelledGraph.add_isLogicalGraph`, `LabelledGraph.implies_isLogicalGraph`: closure of logical
  graphs under `+` and `→`.
- `LabelledGraph.implies_assoc_curry`: currying `(G + H) → K ≃ G → (H → K)` when `K` has at least
  one conclusion.
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ v

/-- Ambient vertex-name universe supporting a base vertex and disjoint left/right renamings,
modelling the countable supply of fresh vertex names required by Definition 1 (`paper.md:96`)
and Section 5 (`paper.md:296`). -/
public class VertexNameSpace (V : Type u) where
  /-- Distinguished vertex name used for singleton graphs. -/
  base : V
  /-- Left disjoint-union renaming `v ↦ v₁`. -/
  inl : V ↪ V
  /-- Right disjoint-union renaming `v ↦ v₂`. -/
  inr : V ↪ V
  /-- Left and right renamings have disjoint images. -/
  disjoint : ∀ x y : V, inl x ≠ inr y

/-- Canonical `VertexNameSpace` on `ℕ`: `base = 0`, `inl n = 2n + 1`, `inr n = 2n + 2`. -/
public instance instVertexNameSpaceNat : VertexNameSpace ℕ where
  base := 0
  inl := ⟨fun n => 2 * n + 1, fun _ _ h => by dsimp only at h; omega⟩
  inr := ⟨fun n => 2 * n + 2, fun _ _ h => by dsimp only at h; omega⟩
  disjoint := fun x y h => by change 2 * x + 1 = 2 * y + 2 at h; omega

namespace LabelledGraph

variable {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}

/-- The empty logical graph `0` (`paper.md:326,349`). -/
public def empty : LabelledGraph V L where
  verts := ∅
  label := fun _ => none
  edges := ⊥
  mem_verts_iff := fun _ => by simp only [Finset.notMem_empty, Option.isSome_none,
    Bool.false_eq_true]
  edges_mem := fun h => False.elim h

@[simp]
public theorem empty_verts : (empty : LabelledGraph V L).verts = ∅ := by rfl

@[simp]
public theorem empty_label (x : V) : (empty : LabelledGraph V L).label x = none := by rfl

@[simp]
public theorem empty_adj (x y : V) : ¬ (empty : LabelledGraph V L).edges.Adj x y := fun h => h

/-- The empty graph is a strong logical graph. -/
public theorem empty_isStrongLogicalGraph :
    (empty : LabelledGraph V L).IsStrongLogicalGraph := by
  rw [isStrongLogicalGraph_iff, isStrongWellFormed_iff, isWellFormed_iff, isInWellFormed_iff]
  refine ⟨?_, fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
  rw [isStrict_iff_acyclic]
  refine ⟨fun _ hx => ?_⟩
  cases hx with
  | single h => exact h
  | tail _ h => exact h

/-- The empty graph has no conclusions. -/
@[simp]
public theorem conclusions_empty : (empty : LabelledGraph V L).conclusions = ∅ := by
  ext x
  simp only [mem_conclusions, isConclusion_iff, empty_verts, Finset.notMem_empty, false_and]

/-- Definition 7 (Singleton graph, `paper.md:288`): the single-vertex graph `({base ↦ l}, ∅)`. -/
public noncomputable def singleton [VertexNameSpace V] (l : L) : LabelledGraph V L := by
  classical
  exact
    { verts := {VertexNameSpace.base}
      label := fun x => if x = VertexNameSpace.base then some l else none
      edges := ⊥
      mem_verts_iff := fun x => by
        by_cases hx : x = VertexNameSpace.base
        · simp only [Finset.mem_singleton, hx, ↓reduceIte, Option.isSome_some]
        · simp only [Finset.mem_singleton, hx, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      edges_mem := fun h => False.elim h }

@[simp]
public theorem singleton_verts [VertexNameSpace V] (l : L) :
    (singleton (V := V) l).verts = {VertexNameSpace.base} := by
  classical
  rfl

@[simp]
public theorem singleton_label_base [VertexNameSpace V] (l : L) :
    (singleton (V := V) l).label VertexNameSpace.base = some l := by
  classical
  simp only [singleton, ↓reduceIte]

public theorem singleton_label_of_ne [VertexNameSpace V] (l : L) {x : V}
    (hx : x ≠ VertexNameSpace.base) : (singleton (V := V) l).label x = none := by
  classical
  simp only [singleton, hx, ↓reduceIte]

@[simp]
public theorem singleton_adj [VertexNameSpace V] (l : L) (x y : V) :
    ¬ (singleton (V := V) l).edges.Adj x y := by
  classical
  exact fun h => h

/-- Every singleton graph is a strong logical graph. -/
public theorem singleton_isStrongLogicalGraph [VertexNameSpace V] (l : L) :
    (singleton (V := V) l).IsStrongLogicalGraph := by
  rw [isStrongLogicalGraph_iff, isStrongWellFormed_iff, isWellFormed_iff, isInWellFormed_iff]
  refine ⟨?_, fun _ _ _ h => False.elim (singleton_adj l _ _ h),
    fun _ _ _ h => False.elim (singleton_adj l _ _ h)⟩
  rw [isStrict_iff_acyclic]
  refine ⟨fun _ hx => ?_⟩
  cases hx with
  | single h => exact singleton_adj l _ _ h
  | tail _ h => exact singleton_adj l _ _ h

/-- The unique conclusion of `singleton l` is `VertexNameSpace.base`. -/
@[simp]
public theorem conclusions_singleton [VertexNameSpace V] (l : L) :
    (singleton (V := V) l).conclusions = {VertexNameSpace.base} := by
  ext x
  simp only [mem_conclusions, isConclusion_iff, singleton_verts, Finset.mem_singleton,
    singleton_adj, not_false_eq_true, implies_true, and_true]

/-- Definition 7 uniqueness (`paper.md:288`): any single-vertex edgeless graph with label `l`
is vertex alpha-equivalent to `singleton l`. -/
public theorem isAlphaEquiv_singleton_of_verts_eq_singleton [VertexNameSpace V₂]
    {G : LabelledGraph V₁ L} {v : V₁} {l : L}
    (hv : G.verts = {v}) (hl : G.label v = some l) (he : G.edges = ⊥) :
    IsAlphaEquiv G (singleton (V := V₂) l) :=
  IsAlphaEquiv.of_equiv
    { toEquiv :=
        { toFun := fun _ => ⟨VertexNameSpace.base, by simp only [singleton_verts,
            Finset.mem_singleton]⟩
          invFun := fun _ => ⟨v, by rw [hv]; exact Finset.mem_singleton_self v⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            rw [hv, Finset.mem_singleton] at hx
            exact hx.symm
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            rw [singleton_verts, Finset.mem_singleton] at hy
            exact hy.symm }
      map_label := fun ⟨x, hx⟩ => by
        rw [hv, Finset.mem_singleton] at hx
        subst hx
        change (singleton (V := V₂) l).label VertexNameSpace.base = G.label x
        rw [singleton_label_base, hl]
      map_adj := fun _ _ => by
        simp only [singleton_adj, he, Digraph.bot_adj] }

/-- Definition 8 (Vertex-equivalent, `paper.md:290`): `G =_v H` when `l_G = l_H`. -/
public def VertexEquiv (G H : LabelledGraph V L) : Prop :=
  G.label = H.label

/-- Rename the vertices of a labelled graph along an injective embedding `e : V₁ ↪ V₂`. -/
public noncomputable def mapEmb (e : V₁ ↪ V₂) (G : LabelledGraph V₁ L) : LabelledGraph V₂ L := by
  classical
  exact
    { verts := G.verts.map e
      label := fun y => if h : ∃ x, e x = y then G.label h.choose else none
      edges := ⟨fun x' y' => ∃ x y, e x = x' ∧ e y = y' ∧ G.edges.Adj x y⟩
      mem_verts_iff := fun y => by
        simp only [Finset.mem_map]
        by_cases h : ∃ x, e x = y
        · simp only [h, ↓reduceDIte]
          constructor
          · rintro ⟨x, hx, hxy⟩
            have hchoose : h.choose = x := e.injective (h.choose_spec.trans hxy.symm)
            rw [hchoose]
            exact (G.mem_verts_iff x).mp hx
          · intro hsome
            exact ⟨h.choose, (G.mem_verts_iff _).mpr hsome, h.choose_spec⟩
        · simp only [h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, iff_false]
          rintro ⟨x, _, hxy⟩
          exact h ⟨x, hxy⟩
      edges_mem := by
        rintro x' y' ⟨x, y, rfl, rfl, hadj⟩
        exact ⟨Finset.mem_map.mpr ⟨x, (G.edges_mem hadj).1, rfl⟩,
          Finset.mem_map.mpr ⟨y, (G.edges_mem hadj).2, rfl⟩⟩ }

@[simp]
public theorem mem_mapEmb_verts {e : V₁ ↪ V₂} {G : LabelledGraph V₁ L} {y : V₂} :
    y ∈ (G.mapEmb e).verts ↔ ∃ x ∈ G.verts, e x = y := by
  classical
  simp only [mapEmb, Finset.mem_map]

@[simp]
public theorem mapEmb_label_apply {e : V₁ ↪ V₂} {G : LabelledGraph V₁ L} (x : V₁) :
    (G.mapEmb e).label (e x) = G.label x := by
  classical
  have hex : ∃ u, e u = e x := ⟨x, rfl⟩
  simp only [mapEmb, hex, ↓reduceDIte]
  have hch : hex.choose = x := e.injective hex.choose_spec
  rw [hch]

public theorem mapEmb_adj_iff {e : V₁ ↪ V₂} {G : LabelledGraph V₁ L} {x' y' : V₂} :
    (G.mapEmb e).edges.Adj x' y' ↔ ∃ x y, e x = x' ∧ e y = y' ∧ G.edges.Adj x y := by
  classical
  rfl

@[simp]
public theorem mapEmb_adj_apply {e : V₁ ↪ V₂} {G : LabelledGraph V₁ L} (x y : V₁) :
    (G.mapEmb e).edges.Adj (e x) (e y) ↔ G.edges.Adj x y := by
  rw [mapEmb_adj_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [← e.injective ha, ← e.injective hb]
    exact hab
  · intro h
    exact ⟨x, y, rfl, rfl, h⟩

/-- Renaming along an embedding produces a vertex alpha-equivalent graph. -/
public noncomputable def mapEmbAlphaEquiv (e : V₁ ↪ V₂) (G : LabelledGraph V₁ L) :
    AlphaEquiv G (G.mapEmb e) where
  toEquiv :=
    { toFun := fun x => ⟨e x.val, mem_mapEmb_verts.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y =>
        ⟨(mem_mapEmb_verts.mp y.property).choose, (mem_mapEmb_verts.mp y.property).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hy : e x ∈ (G.mapEmb e).verts := mem_mapEmb_verts.mpr ⟨x, hx, rfl⟩
        exact e.injective (mem_mapEmb_verts.mp hy).choose_spec.2
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        exact (mem_mapEmb_verts.mp hy).choose_spec.2 }
  map_label := fun x => mapEmb_label_apply x.val
  map_adj := fun x y => mapEmb_adj_apply x.val y.val

/-- `G.mapEmb e` is vertex alpha-equivalent to `G`. -/
public theorem isAlphaEquiv_mapEmb (e : V₁ ↪ V₂) (G : LabelledGraph V₁ L) :
    IsAlphaEquiv G (G.mapEmb e) :=
  IsAlphaEquiv.of_equiv (G.mapEmbAlphaEquiv e)

/-- Left-indexed copy `H₁` of a graph `H` (`paper.md:296,321`). -/
public noncomputable def mapLeft [VertexNameSpace V] (H : LabelledGraph V L) : LabelledGraph V L :=
  H.mapEmb VertexNameSpace.inl

/-- Right-indexed copy `K₂` of a graph `K` (`paper.md:296,322`). -/
public noncomputable def mapRight [VertexNameSpace V] (K : LabelledGraph V L) : LabelledGraph V L :=
  K.mapEmb VertexNameSpace.inr

/-- Left- and right-indexed copies have disjoint vertex sets. -/
public theorem disjoint_mapLeft_mapRight [VertexNameSpace V] (H K : LabelledGraph V L) :
    Disjoint H.mapLeft.verts K.mapRight.verts := by
  rw [Finset.disjoint_left]
  intro y hyH hyK
  obtain ⟨u, _, rfl⟩ := mem_mapEmb_verts.mp hyH
  obtain ⟨w, _, hw⟩ := mem_mapEmb_verts.mp hyK
  exact VertexNameSpace.disjoint u w hw.symm

/-- Disjoint union of two vertex-disjoint graphs on the same ambient vertex type. -/
public noncomputable def disjointUnion (G H : LabelledGraph V L)
    (_hdisj : Disjoint G.verts H.verts) : LabelledGraph V L := by
  classical
  exact
    { verts := G.verts ∪ H.verts
      label := fun x => if x ∈ G.verts then G.label x else H.label x
      edges := G.edges ⊔ H.edges
      mem_verts_iff := fun x => by
        by_cases hx : x ∈ G.verts
        · simp only [Finset.mem_union, hx, true_or, ↓reduceIte, ← G.mem_verts_iff]
        · simp only [Finset.mem_union, hx, false_or, ↓reduceIte, H.mem_verts_iff]
      edges_mem := by
        intro u w huw
        rw [Digraph.sup_adj] at huw
        rcases huw with hG | hH
        · exact ⟨Finset.mem_union_left _ (G.edges_mem hG).1,
            Finset.mem_union_left _ (G.edges_mem hG).2⟩
        · exact ⟨Finset.mem_union_right _ (H.edges_mem hH).1,
            Finset.mem_union_right _ (H.edges_mem hH).2⟩ }

@[simp]
public theorem mem_disjointUnion_verts {G H : LabelledGraph V L}
    {hdisj : Disjoint G.verts H.verts} {x : V} :
    x ∈ (G.disjointUnion H hdisj).verts ↔ x ∈ G.verts ∨ x ∈ H.verts := by
  classical
  simp only [disjointUnion, Finset.mem_union]

public theorem disjointUnion_label_left {G H : LabelledGraph V L}
    {hdisj : Disjoint G.verts H.verts} {x : V} (hx : x ∈ G.verts) :
    (G.disjointUnion H hdisj).label x = G.label x := by
  classical
  simp only [disjointUnion, hx, ↓reduceIte]

public theorem disjointUnion_label_right {G H : LabelledGraph V L}
    {hdisj : Disjoint G.verts H.verts} {x : V} (hx : x ∈ H.verts) :
    (G.disjointUnion H hdisj).label x = H.label x := by
  classical
  have hnot : x ∉ G.verts := Finset.disjoint_right.mp hdisj hx
  simp only [disjointUnion, hnot, ↓reduceIte]

@[simp]
public theorem disjointUnion_adj {G H : LabelledGraph V L}
    {hdisj : Disjoint G.verts H.verts} {x y : V} :
    (G.disjointUnion H hdisj).edges.Adj x y ↔ G.edges.Adj x y ∨ H.edges.Adj x y := by
  classical
  simp only [disjointUnion, Digraph.sup_adj]

/-- Definition 10 (Graph Addition `H + K`, `paper.md:304`): disjoint union of the left-indexed
copy `H₁` and the right-indexed copy `K₂`. -/
public noncomputable def add [VertexNameSpace V] (H K : LabelledGraph V L) : LabelledGraph V L :=
  H.mapLeft.disjointUnion K.mapRight (disjoint_mapLeft_mapRight H K)

/-- Definition 9 (Graph equivalence up to vertex-addition `G =_v H + K`, `paper.md:294-302`). -/
public def IsVertexAdd [VertexNameSpace V] (G H K : LabelledGraph V L) : Prop :=
  G.VertexEquiv (H.add K)

@[simp]
public theorem mem_add_verts [VertexNameSpace V] {H K : LabelledGraph V L} {y : V} :
    y ∈ (H.add K).verts ↔
      (∃ u ∈ H.verts, VertexNameSpace.inl u = y) ∨
      (∃ w ∈ K.verts, VertexNameSpace.inr w = y) := by
  simp only [add, mem_disjointUnion_verts, mapLeft, mapRight, mem_mapEmb_verts]

@[simp]
public theorem add_label_inl [VertexNameSpace V] (H K : LabelledGraph V L) (u : V) :
    (H.add K).label (VertexNameSpace.inl u) = H.label u := by
  by_cases hu : u ∈ H.verts
  · have hmem : VertexNameSpace.inl u ∈ H.mapLeft.verts :=
      mem_mapEmb_verts.mpr ⟨u, hu, rfl⟩
    rw [add, disjointUnion_label_left hmem, mapLeft, mapEmb_label_apply]
  · have hnot : VertexNameSpace.inl u ∉ (H.add K).verts := by
      rw [mem_add_verts]
      rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
      · exact hu (VertexNameSpace.inl.injective h ▸ ha)
      · exact VertexNameSpace.disjoint u b h.symm
    rw [label_eq_none_of_notMem hnot, H.label_eq_none_of_notMem hu]

@[simp]
public theorem add_label_inr [VertexNameSpace V] (H K : LabelledGraph V L) (w : V) :
    (H.add K).label (VertexNameSpace.inr w) = K.label w := by
  by_cases hw : w ∈ K.verts
  · have hmem : VertexNameSpace.inr w ∈ K.mapRight.verts :=
      mem_mapEmb_verts.mpr ⟨w, hw, rfl⟩
    rw [add, disjointUnion_label_right hmem, mapRight, mapEmb_label_apply]
  · have hnot : VertexNameSpace.inr w ∉ (H.add K).verts := by
      rw [mem_add_verts]
      rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
      · exact VertexNameSpace.disjoint a w h
      · exact hw (VertexNameSpace.inr.injective h ▸ hb)
    rw [label_eq_none_of_notMem hnot, K.label_eq_none_of_notMem hw]

@[simp]
public theorem add_adj [VertexNameSpace V] {H K : LabelledGraph V L} {x y : V} :
    (H.add K).edges.Adj x y ↔
      (∃ u v, VertexNameSpace.inl u = x ∧ VertexNameSpace.inl v = y ∧ H.edges.Adj u v) ∨
      (∃ u v, VertexNameSpace.inr u = x ∧ VertexNameSpace.inr v = y ∧ K.edges.Adj u v) := by
  simp only [add, disjointUnion_adj, mapLeft, mapRight, mapEmb_adj_iff]

/-- Definition 9 characterization (`paper.md:299-301`): `G =_v H + K` implies `l_G(v₁) = l_H(v)`
and `l_G(w₂) = l_K(w)`. -/
public theorem IsVertexAdd.labels [VertexNameSpace V] {G H K : LabelledGraph V L}
    (h : G.IsVertexAdd H K) :
    (∀ u, G.label (VertexNameSpace.inl u) = H.label u) ∧
    (∀ w, G.label (VertexNameSpace.inr w) = K.label w) := by
  refine ⟨fun u => ?_, fun w => ?_⟩
  · rw [show G.label = (H.add K).label from h, add_label_inl]
  · rw [show G.label = (H.add K).label from h, add_label_inr]

/-- Conclusions of a graph sum: `C_{H+K} = inl(C_H) ∪ inr(C_K)`. -/
public theorem mem_conclusions_add [VertexNameSpace V] {H K : LabelledGraph V L} {y : V} :
    y ∈ (H.add K).conclusions ↔
      (∃ u ∈ H.conclusions, VertexNameSpace.inl u = y) ∨
      (∃ w ∈ K.conclusions, VertexNameSpace.inr w = y) := by
  simp only [mem_conclusions, isConclusion_iff, mem_add_verts, add_adj]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩, hno⟩
    · left
      refine ⟨u, ⟨hu, fun v huv => ?_⟩, rfl⟩
      exact hno (VertexNameSpace.inl v) (Or.inl ⟨u, v, rfl, rfl, huv⟩)
    · right
      refine ⟨w, ⟨hw, fun v hwv => ?_⟩, rfl⟩
      exact hno (VertexNameSpace.inr v) (Or.inr ⟨w, v, rfl, rfl, hwv⟩)
  · rintro (⟨u, ⟨hu, hno⟩, rfl⟩ | ⟨w, ⟨hw, hno⟩, rfl⟩)
    · refine ⟨Or.inl ⟨u, hu, rfl⟩, fun z hz => ?_⟩
      rcases hz with ⟨a, b, ha, _, hab⟩ | ⟨a, _, ha, _, _⟩
      · exact hno b (VertexNameSpace.inl.injective ha ▸ hab)
      · exact VertexNameSpace.disjoint u a ha.symm
    · refine ⟨Or.inr ⟨w, hw, rfl⟩, fun z hz => ?_⟩
      rcases hz with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, _, hab⟩
      · exact VertexNameSpace.disjoint a w ha
      · exact hno b (VertexNameSpace.inr.injective ha ▸ hab)

/-- Definition 11 (Graph Vertex-Sensitive Subtraction `H - K`, `paper.md:308`): removes all
vertices belonging to `K` (and edges incident to them) from `H`. -/
public noncomputable def sub (H K : LabelledGraph V L) : LabelledGraph V L := by
  classical
  exact H.induce (H.verts \ K.verts)

@[simp]
public theorem mem_sub_verts {H K : LabelledGraph V L} {x : V} :
    x ∈ (H.sub K).verts ↔ x ∈ H.verts ∧ x ∉ K.verts := by
  classical
  simp only [sub, mem_induce_verts, Finset.mem_sdiff, and_self_left]

@[simp]
public theorem sub_adj {H K : LabelledGraph V L} {x y : V} :
    (H.sub K).edges.Adj x y ↔ x ∉ K.verts ∧ y ∉ K.verts ∧ H.edges.Adj x y := by
  classical
  simp only [sub, induce_adj, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨_, hx⟩, ⟨_, hy⟩, hxy⟩
    exact ⟨hx, hy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨(H.edges_mem hxy).1, hx⟩, ⟨(H.edges_mem hxy).2, hy⟩, hxy⟩

/-- Subtraction preserves logical-graph structure. -/
public theorem sub_isLogicalGraph {H K : LabelledGraph V L} (hH : H.IsLogicalGraph) :
    (H.sub K).IsLogicalGraph := by
  classical
  exact H.induce_isLogicalGraph _ hH

/-- Subtraction preserves strong logical-graph structure. -/
public theorem sub_isStrongLogicalGraph {H K : LabelledGraph V L} (hH : H.IsStrongLogicalGraph) :
    (H.sub K).IsStrongLogicalGraph := by
  classical
  exact H.induce_isStrongLogicalGraph _ hH

/-- Definition 12 (Graph Implies `H → K`, `paper.md:336`): vertex-equivalent to `H + K`, with
additional directed edges from every conclusion of `H` to every conclusion of `K`. -/
public noncomputable def implies [VertexNameSpace V] (H K : LabelledGraph V L) :
    LabelledGraph V L where
  verts := (H.add K).verts
  label := (H.add K).label
  edges :=
    (H.add K).edges ⊔
      ⟨fun x y => ∃ u ∈ H.conclusions, ∃ w ∈ K.conclusions,
        VertexNameSpace.inl u = x ∧ VertexNameSpace.inr w = y⟩
  mem_verts_iff := (H.add K).mem_verts_iff
  edges_mem := by
    intro x y hxy
    rw [Digraph.sup_adj] at hxy
    rcases hxy with hadd | ⟨u, hu, w, hw, rfl, rfl⟩
    · exact (H.add K).edges_mem hadd
    · exact ⟨mem_add_verts.mpr (Or.inl ⟨u, H.conclusions_subset_verts hu, rfl⟩),
        mem_add_verts.mpr (Or.inr ⟨w, K.conclusions_subset_verts hw, rfl⟩)⟩

@[simp]
public theorem implies_verts [VertexNameSpace V] (H K : LabelledGraph V L) :
    (H.implies K).verts = (H.add K).verts := by rfl

@[simp]
public theorem implies_label [VertexNameSpace V] (H K : LabelledGraph V L) :
    (H.implies K).label = (H.add K).label := by rfl

/-- `H → K` is vertex-equivalent to `H + K` (`H → K =_v H + K`). -/
public theorem implies_isVertexAdd [VertexNameSpace V] (H K : LabelledGraph V L) :
    (H.implies K).IsVertexAdd H K := by rfl

@[simp]
public theorem implies_adj [VertexNameSpace V] {H K : LabelledGraph V L} {x y : V} :
    (H.implies K).edges.Adj x y ↔
      (∃ u v, VertexNameSpace.inl u = x ∧ VertexNameSpace.inl v = y ∧ H.edges.Adj u v) ∨
      (∃ u v, VertexNameSpace.inr u = x ∧ VertexNameSpace.inr v = y ∧ K.edges.Adj u v) ∨
      (∃ u ∈ H.conclusions, ∃ w ∈ K.conclusions,
        VertexNameSpace.inl u = x ∧ VertexNameSpace.inr w = y) := by
  simp only [implies, Digraph.sup_adj, add_adj, or_assoc]

/-- When `K` has a conclusion (in particular when `K` is strict and nonempty), the conclusions
of `H → K` are precisely `inr(C_K)`. -/
public theorem mem_conclusions_implies_of_nonempty [VertexNameSpace V] {H K : LabelledGraph V L}
    (hK : K.conclusions.Nonempty) {y : V} :
    y ∈ (H.implies K).conclusions ↔ ∃ w ∈ K.conclusions, VertexNameSpace.inr w = y := by
  obtain ⟨k₀, hk₀⟩ := hK
  constructor
  · intro hy
    rw [mem_conclusions, isConclusion_iff, implies_verts, mem_add_verts] at hy
    rcases hy with ⟨⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩, hno⟩
    · exfalso
      by_cases huc : u ∈ H.conclusions
      · exact hno (VertexNameSpace.inr k₀)
          (implies_adj.mpr (Or.inr (Or.inr ⟨u, huc, k₀, hk₀, rfl, rfl⟩)))
      · rw [mem_conclusions, isConclusion_iff] at huc
        push Not at huc
        obtain ⟨v, huv⟩ := huc hu
        exact hno (VertexNameSpace.inl v) (implies_adj.mpr (Or.inl ⟨u, v, rfl, rfl, huv⟩))
    · refine ⟨w, mem_conclusions.mpr (isConclusion_iff.mpr ⟨hw, fun v hwv => ?_⟩), rfl⟩
      exact hno (VertexNameSpace.inr v) (implies_adj.mpr (Or.inr (Or.inl ⟨w, v, rfl, rfl, hwv⟩)))
  · rintro ⟨w, hw, rfl⟩
    rw [mem_conclusions, isConclusion_iff] at hw ⊢
    refine ⟨by rw [implies_verts, mem_add_verts]; exact Or.inr ⟨w, hw.1, rfl⟩, fun z hz => ?_⟩
    rw [implies_adj] at hz
    rcases hz with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, _, hab⟩ | ⟨a, _, _, _, ha, _⟩
    · exact VertexNameSpace.disjoint a w ha
    · exact hw.2 b (VertexNameSpace.inr.injective ha ▸ hab)
    · exact VertexNameSpace.disjoint a w ha

/-- When `K` is empty, `H → 0` equals `H + 0`. -/
public theorem implies_empty_eq_add [VertexNameSpace V] (H : LabelledGraph V L) :
    H.implies empty = H.add empty := by
  apply ext_label_edges (implies_label H empty)
  ext x y
  simp only [implies_adj, add_adj, conclusions_empty, Finset.notMem_empty, false_and, exists_false,
    and_false, or_false]

/-- When `H` is empty, `0 → K` equals `0 + K`. -/
public theorem empty_implies_eq_add [VertexNameSpace V] (K : LabelledGraph V L) :
    empty.implies K = empty.add K := by
  apply ext_label_edges (implies_label empty K)
  ext x y
  simp only [implies_adj, add_adj, conclusions_empty, Finset.notMem_empty, false_and, exists_false,
    or_false]

/-! ### Polymorphic `V₁ ⊕ V₂` Operations (`addSum`, `impliesSum`) -/

/-- Polymorphic disjoint union on `V₁ ⊕ V₂`. -/
public def addSum (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) :
    LabelledGraph (V₁ ⊕ V₂) L where
  verts := H.verts.disjSum K.verts
  label := Sum.elim H.label K.label
  edges := ⟨fun x y =>
    match x, y with
    | .inl a, .inl b => H.edges.Adj a b
    | .inr a, .inr b => K.edges.Adj a b
    | _, _ => False⟩
  mem_verts_iff := fun x => by
    cases x with
    | inl a => simp only [Finset.inl_mem_disjSum, Sum.elim_inl, H.mem_verts_iff]
    | inr b => simp only [Finset.inr_mem_disjSum, Sum.elim_inr, K.mem_verts_iff]
  edges_mem := fun {x y} hxy => by
    cases x <;> cases y
    · exact ⟨Finset.inl_mem_disjSum.mpr (H.edges_mem hxy).1,
        Finset.inl_mem_disjSum.mpr (H.edges_mem hxy).2⟩
    · exact False.elim hxy
    · exact False.elim hxy
    · exact ⟨Finset.inr_mem_disjSum.mpr (K.edges_mem hxy).1,
        Finset.inr_mem_disjSum.mpr (K.edges_mem hxy).2⟩

@[simp] public theorem addSum_verts (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) :
    (H.addSum K).verts = H.verts.disjSum K.verts := by rfl

@[simp] public theorem addSum_label_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) (a : V₁) :
    (H.addSum K).label (.inl a) = H.label a := by rfl

@[simp] public theorem addSum_label_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) (b : V₂) :
    (H.addSum K).label (.inr b) = K.label b := by rfl

@[simp] public theorem addSum_adj_inl_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a b : V₁) : (H.addSum K).edges.Adj (.inl a) (.inl b) ↔ H.edges.Adj a b := by rfl

@[simp] public theorem addSum_adj_inr_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a b : V₂) : (H.addSum K).edges.Adj (.inr a) (.inr b) ↔ K.edges.Adj a b := by rfl

@[simp] public theorem addSum_adj_inl_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a : V₁) (b : V₂) : ¬ (H.addSum K).edges.Adj (.inl a) (.inr b) := by intro h; exact h

@[simp] public theorem addSum_adj_inr_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a : V₂) (b : V₁) : ¬ (H.addSum K).edges.Adj (.inr a) (.inl b) := by intro h; exact h

/-- Polymorphic graph implication on `V₁ ⊕ V₂`. -/
public noncomputable def impliesSum (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) :
    LabelledGraph (V₁ ⊕ V₂) L where
  verts := H.verts.disjSum K.verts
  label := Sum.elim H.label K.label
  edges := ⟨fun x y =>
    match x, y with
    | .inl a, .inl b => H.edges.Adj a b
    | .inr a, .inr b => K.edges.Adj a b
    | .inl a, .inr b => a ∈ H.conclusions ∧ b ∈ K.conclusions
    | .inr _, .inl _ => False⟩
  mem_verts_iff := (H.addSum K).mem_verts_iff
  edges_mem := fun {x y} hxy => by
    cases x <;> cases y
    · exact ⟨Finset.inl_mem_disjSum.mpr (H.edges_mem hxy).1,
        Finset.inl_mem_disjSum.mpr (H.edges_mem hxy).2⟩
    · exact ⟨Finset.inl_mem_disjSum.mpr (H.conclusions_subset_verts hxy.1),
        Finset.inr_mem_disjSum.mpr (K.conclusions_subset_verts hxy.2)⟩
    · exact False.elim hxy
    · exact ⟨Finset.inr_mem_disjSum.mpr (K.edges_mem hxy).1,
        Finset.inr_mem_disjSum.mpr (K.edges_mem hxy).2⟩

@[simp] public theorem impliesSum_verts (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L) :
    (H.impliesSum K).verts = H.verts.disjSum K.verts := by rfl

@[simp] public theorem impliesSum_label_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a : V₁) : (H.impliesSum K).label (.inl a) = H.label a := by rfl

@[simp] public theorem impliesSum_label_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (b : V₂) : (H.impliesSum K).label (.inr b) = K.label b := by rfl

@[simp] public theorem impliesSum_adj_inl_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a b : V₁) : (H.impliesSum K).edges.Adj (.inl a) (.inl b) ↔ H.edges.Adj a b := by rfl

@[simp] public theorem impliesSum_adj_inr_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a b : V₂) : (H.impliesSum K).edges.Adj (.inr a) (.inr b) ↔ K.edges.Adj a b := by rfl

@[simp] public theorem impliesSum_adj_inl_inr (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a : V₁) (b : V₂) :
    (H.impliesSum K).edges.Adj (.inl a) (.inr b) ↔ a ∈ H.conclusions ∧ b ∈ K.conclusions := by rfl

@[simp] public theorem impliesSum_adj_inr_inl (H : LabelledGraph V₁ L) (K : LabelledGraph V₂ L)
    (a : V₂) (b : V₁) : ¬ (H.impliesSum K).edges.Adj (.inr a) (.inl b) := by intro h; exact h

/-- Explicit vertex alpha-equivalence between `H.addSum K` and `H.add K`. -/
public noncomputable def addAlphaEquivSum [VertexNameSpace V] (H K : LabelledGraph V L) :
    AlphaEquiv (H.addSum K) (H.add K) := by
  classical
  let toF : {x : V ⊕ V // x ∈ (H.addSum K).verts} → {y : V // y ∈ (H.add K).verts} :=
    fun ⟨x, hx⟩ => match x with
      | .inl a => ⟨VertexNameSpace.inl a,
          mem_add_verts.mpr (Or.inl ⟨a, Finset.inl_mem_disjSum.mp hx, rfl⟩)⟩
      | .inr b => ⟨VertexNameSpace.inr b,
          mem_add_verts.mpr (Or.inr ⟨b, Finset.inr_mem_disjSum.mp hx, rfl⟩)⟩
  let invF : {y : V // y ∈ (H.add K).verts} → {x : V ⊕ V // x ∈ (H.addSum K).verts} :=
    fun ⟨y, hy⟩ =>
      if h : ∃ a ∈ H.verts, VertexNameSpace.inl a = y then
        ⟨.inl h.choose, Finset.inl_mem_disjSum.mpr h.choose_spec.1⟩
      else
        have h' : ∃ b ∈ K.verts, VertexNameSpace.inr b = y :=
          (mem_add_verts.mp hy).resolve_left h
        ⟨.inr h'.choose, Finset.inr_mem_disjSum.mpr h'.choose_spec.1⟩
  refine
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl a =>
                have ha : a ∈ H.verts := Finset.inl_mem_disjSum.mp hx
                have hex : ∃ u ∈ H.verts, VertexNameSpace.inl u = VertexNameSpace.inl a :=
                  ⟨a, ha, rfl⟩
                apply Subtype.ext
                simp only [toF, invF, hex, ↓reduceDIte]
                exact congr_arg Sum.inl (VertexNameSpace.inl.injective hex.choose_spec.2)
            | inr b =>
                have hb : b ∈ K.verts := Finset.inr_mem_disjSum.mp hx
                have hno : ¬ ∃ u ∈ H.verts, VertexNameSpace.inl u = VertexNameSpace.inr b := by
                  rintro ⟨u, _, hu⟩; exact VertexNameSpace.disjoint u b hu
                apply Subtype.ext
                simp only [toF, invF, hno, ↓reduceDIte]
                exact congr_arg Sum.inr (VertexNameSpace.inr.injective
                  ((mem_add_verts.mp (mem_add_verts.mpr (Or.inr ⟨b, hb, rfl⟩))).resolve_left
                    hno).choose_spec.2)
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            simp only [invF]
            split_ifs with h
            · exact h.choose_spec.2
            · exact ((mem_add_verts.mp hy).resolve_left h).choose_spec.2 }
      map_label := fun ⟨x, _⟩ => by
        cases x with
        | inl a =>
            change (H.add K).label (VertexNameSpace.inl a) = H.label a
            exact add_label_inl H K a
        | inr b =>
            change (H.add K).label (VertexNameSpace.inr b) = K.label b
            exact add_label_inr H K b
      map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by
        cases x <;> cases y <;> simp only [toF, add_adj, addSum]
        · constructor
          · rintro (⟨a, b, ha, hb, hab⟩ | ⟨a, _, ha, _, _⟩)
            · rw [← VertexNameSpace.inl.injective ha, ← VertexNameSpace.inl.injective hb]
              exact hab
            · exact False.elim (VertexNameSpace.disjoint _ a ha.symm)
          · intro h; exact Or.inl ⟨_, _, rfl, rfl, h⟩
        · simp only [iff_false]
          rintro (⟨_, b, _, hb, _⟩ | ⟨a, _, ha, _, _⟩)
          · exact VertexNameSpace.disjoint b _ hb
          · exact VertexNameSpace.disjoint _ a ha.symm
        · simp only [iff_false]
          rintro (⟨a, _, ha, _, _⟩ | ⟨_, b, _, hb, _⟩)
          · exact VertexNameSpace.disjoint a _ ha
          · exact VertexNameSpace.disjoint _ b hb.symm
        · constructor
          · rintro (⟨a, _, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩)
            · exact False.elim (VertexNameSpace.disjoint a _ ha)
            · rw [← VertexNameSpace.inr.injective ha, ← VertexNameSpace.inr.injective hb]
              exact hab
          · intro h; exact Or.inr ⟨_, _, rfl, rfl, h⟩ }

/-- Explicit vertex alpha-equivalence between `H.impliesSum K` and `H.implies K`. -/
public noncomputable def impliesAlphaEquivSum [VertexNameSpace V] (H K : LabelledGraph V L) :
    AlphaEquiv (H.impliesSum K) (H.implies K) where
  toEquiv := (addAlphaEquivSum H K).toEquiv
  map_label := (addAlphaEquivSum H K).map_label
  map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by
    cases x with
    | inl a =>
        cases y with
        | inl b =>
            change (H.implies K).edges.Adj (VertexNameSpace.inl a) (VertexNameSpace.inl b) ↔
              H.edges.Adj a b
            rw [implies_adj]
            constructor
            · rintro (⟨u, v, hu, hv, huv⟩ | ⟨u, _, hu, _, _⟩ | ⟨_, _, _, _, _, hv⟩)
              · rw [← VertexNameSpace.inl.injective hu, ← VertexNameSpace.inl.injective hv]
                exact huv
              · exact False.elim (VertexNameSpace.disjoint a u hu.symm)
              · exact False.elim (VertexNameSpace.disjoint b _ hv.symm)
            · intro h; exact Or.inl ⟨a, b, rfl, rfl, h⟩
        | inr b =>
            change (H.implies K).edges.Adj (VertexNameSpace.inl a) (VertexNameSpace.inr b) ↔
              a ∈ H.conclusions ∧ b ∈ K.conclusions
            rw [implies_adj]
            constructor
            · rintro (⟨_, v, _, hv, _⟩ | ⟨u, _, hu, _, _⟩ | ⟨u, hu, w, hw, hua, hwb⟩)
              · exact False.elim (VertexNameSpace.disjoint v b hv)
              · exact False.elim (VertexNameSpace.disjoint a u hu.symm)
              · rw [← VertexNameSpace.inl.injective hua, ← VertexNameSpace.inr.injective hwb]
                exact ⟨hu, hw⟩
            · rintro ⟨ha', hb'⟩; exact Or.inr (Or.inr ⟨a, ha', b, hb', rfl, rfl⟩)
    | inr a =>
        cases y with
        | inl b =>
            change (H.implies K).edges.Adj (VertexNameSpace.inr a) (VertexNameSpace.inl b) ↔ False
            rw [implies_adj]
            simp only [iff_false]
            rintro (⟨u, _, hu, _, _⟩ | ⟨_, v, _, hv, _⟩ | ⟨u, _, _, _, hu, _⟩)
            · exact VertexNameSpace.disjoint u a hu
            · exact VertexNameSpace.disjoint b v hv.symm
            · exact VertexNameSpace.disjoint u a hu
        | inr b =>
            change (H.implies K).edges.Adj (VertexNameSpace.inr a) (VertexNameSpace.inr b) ↔
              K.edges.Adj a b
            rw [implies_adj]
            constructor
            · rintro (⟨u, _, hu, _, _⟩ | ⟨u, v, hu, hv, huv⟩ | ⟨u, _, _, _, hu, _⟩)
              · exact False.elim (VertexNameSpace.disjoint u a hu)
              · rw [← VertexNameSpace.inr.injective hu, ← VertexNameSpace.inr.injective hv]
                exact huv
              · exact False.elim (VertexNameSpace.disjoint u a hu)
            · intro h; exact Or.inr (Or.inl ⟨a, b, rfl, rfl, h⟩)

/-- Congruence of `addSum` with respect to `AlphaEquiv`. -/
public def addSumCongr {V₁ V₂ V₃ V₄ : Type*}
    {H₁ : LabelledGraph V₁ L} {H₂ : LabelledGraph V₂ L}
    {K₁ : LabelledGraph V₃ L} {K₂ : LabelledGraph V₄ L}
    (eH : AlphaEquiv H₁ H₂) (eK : AlphaEquiv K₁ K₂) :
    AlphaEquiv (H₁.addSum K₁) (H₂.addSum K₂) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl a => ⟨.inl (eH.toEquiv ⟨a, Finset.inl_mem_disjSum.mp hx⟩).val,
            Finset.inl_mem_disjSum.mpr (eH.toEquiv ⟨a, Finset.inl_mem_disjSum.mp hx⟩).property⟩
        | .inr b => ⟨.inr (eK.toEquiv ⟨b, Finset.inr_mem_disjSum.mp hx⟩).val,
            Finset.inr_mem_disjSum.mpr (eK.toEquiv ⟨b, Finset.inr_mem_disjSum.mp hx⟩).property⟩
      invFun := fun ⟨y, hy⟩ => match y with
        | .inl a => ⟨.inl (eH.toEquiv.symm ⟨a, Finset.inl_mem_disjSum.mp hy⟩).val,
            Finset.inl_mem_disjSum.mpr (eH.toEquiv.symm ⟨a, Finset.inl_mem_disjSum.mp hy⟩).property⟩
        | .inr b => ⟨.inr (eK.toEquiv.symm ⟨b, Finset.inr_mem_disjSum.mp hy⟩).val,
            Finset.inr_mem_disjSum.mpr (eK.toEquiv.symm ⟨b, Finset.inr_mem_disjSum.mp hy⟩).property⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | inl a =>
            apply Subtype.ext
            exact congr_arg (fun z => Sum.inl z.val)
              (eH.toEquiv.symm_apply_apply ⟨a, Finset.inl_mem_disjSum.mp hx⟩)
        | inr b =>
            apply Subtype.ext
            exact congr_arg (fun z => Sum.inr z.val)
              (eK.toEquiv.symm_apply_apply ⟨b, Finset.inr_mem_disjSum.mp hx⟩)
      right_inv := fun ⟨y, hy⟩ => by
        cases y with
        | inl a =>
            apply Subtype.ext
            exact congr_arg (fun z => Sum.inl z.val)
              (eH.toEquiv.apply_symm_apply ⟨a, Finset.inl_mem_disjSum.mp hy⟩)
        | inr b =>
            apply Subtype.ext
            exact congr_arg (fun z => Sum.inr z.val)
              (eK.toEquiv.apply_symm_apply ⟨b, Finset.inr_mem_disjSum.mp hy⟩) }
  map_label := fun ⟨x, hx⟩ => by
    cases x with
    | inl a => exact eH.map_label ⟨a, Finset.inl_mem_disjSum.mp hx⟩
    | inr b => exact eK.map_label ⟨b, Finset.inr_mem_disjSum.mp hx⟩
  map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
    cases x <;> cases y
    · exact eH.map_adj ⟨_, Finset.inl_mem_disjSum.mp hx⟩ ⟨_, Finset.inl_mem_disjSum.mp hy⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · exact eK.map_adj ⟨_, Finset.inr_mem_disjSum.mp hx⟩ ⟨_, Finset.inr_mem_disjSum.mp hy⟩

/-- Congruence of `impliesSum` with respect to `AlphaEquiv`. -/
public noncomputable def impliesSumCongr {V₁ V₂ V₃ V₄ : Type*}
    {H₁ : LabelledGraph V₁ L} {H₂ : LabelledGraph V₂ L}
    {K₁ : LabelledGraph V₃ L} {K₂ : LabelledGraph V₄ L}
    (eH : AlphaEquiv H₁ H₂) (eK : AlphaEquiv K₁ K₂) :
    AlphaEquiv (H₁.impliesSum K₁) (H₂.impliesSum K₂) where
  toEquiv := (addSumCongr eH eK).toEquiv
  map_label := (addSumCongr eH eK).map_label
  map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
    cases x <;> cases y
    · exact eH.map_adj ⟨_, Finset.inl_mem_disjSum.mp hx⟩ ⟨_, Finset.inl_mem_disjSum.mp hy⟩
    · exact and_congr (map_conclusions_alphaEquiv eH ⟨_, Finset.inl_mem_disjSum.mp hx⟩)
        (map_conclusions_alphaEquiv eK ⟨_, Finset.inr_mem_disjSum.mp hy⟩)
    · exact Iff.rfl
    · exact eK.map_adj ⟨_, Finset.inr_mem_disjSum.mp hx⟩ ⟨_, Finset.inr_mem_disjSum.mp hy⟩

/-- Congruence of `add` with respect to `IsAlphaEquiv`. -/
public theorem add_congr [VertexNameSpace V] {H₁ H₂ K₁ K₂ : LabelledGraph V L}
    (hH : IsAlphaEquiv H₁ H₂) (hK : IsAlphaEquiv K₁ K₂) :
    IsAlphaEquiv (H₁.add K₁) (H₂.add K₂) := by
  obtain ⟨eH⟩ := isAlphaEquiv_iff.mp hH
  obtain ⟨eK⟩ := isAlphaEquiv_iff.mp hK
  exact IsAlphaEquiv.of_equiv
    (((addAlphaEquivSum H₁ K₁).symm.trans (addSumCongr eH eK)).trans (addAlphaEquivSum H₂ K₂))

/-- Congruence of `implies` with respect to `IsAlphaEquiv`. -/
public theorem implies_congr [VertexNameSpace V] {H₁ H₂ K₁ K₂ : LabelledGraph V L}
    (hH : IsAlphaEquiv H₁ H₂) (hK : IsAlphaEquiv K₁ K₂) :
    IsAlphaEquiv (H₁.implies K₁) (H₂.implies K₂) := by
  obtain ⟨eH⟩ := isAlphaEquiv_iff.mp hH
  obtain ⟨eK⟩ := isAlphaEquiv_iff.mp hK
  exact IsAlphaEquiv.of_equiv
    (((impliesAlphaEquivSum H₁ K₁).symm.trans (impliesSumCongr eH eK)).trans
      (impliesAlphaEquivSum H₂ K₂))

/-! ### Closure of Strictness and Well-Formedness Under `+` and `→` -/

private theorem transGen_implies_cases [VertexNameSpace V] {H K : LabelledGraph V L}
    {x y : V} (h : Relation.TransGen (H.implies K).edges.Adj x y) :
    (∃ u v, VertexNameSpace.inl u = x ∧ VertexNameSpace.inl v = y ∧
        Relation.TransGen H.edges.Adj u v) ∨
    (∃ u v, VertexNameSpace.inr u = x ∧ VertexNameSpace.inr v = y ∧
        Relation.TransGen K.edges.Adj u v) ∨
    (∃ u w, VertexNameSpace.inl u = x ∧ VertexNameSpace.inr w = y) := by
  induction h with
  | single h1 =>
      rw [implies_adj] at h1
      rcases h1 with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, _, w, _, rfl, rfl⟩
      · exact Or.inl ⟨u, v, rfl, rfl, .single huv⟩
      · exact Or.inr (Or.inl ⟨u, v, rfl, rfl, .single huv⟩)
      · exact Or.inr (Or.inr ⟨u, w, rfl, rfl⟩)
  | tail _ h2 ih =>
      rw [implies_adj] at h2
      rcases ih with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩ | ⟨u, w, rfl, rfl⟩
      · rcases h2 with ⟨a, b, ha, rfl, hab⟩ | ⟨a, _, ha, _, _⟩ | ⟨a, _, b, _, ha, rfl⟩
        · exact Or.inl ⟨u, b, rfl, rfl, huv.tail (VertexNameSpace.inl.injective ha ▸ hab)⟩
        · exact False.elim (VertexNameSpace.disjoint v a ha.symm)
        · exact Or.inr (Or.inr ⟨u, b, rfl, rfl⟩)
      · rcases h2 with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, rfl, hab⟩ | ⟨a, _, _, _, ha, _⟩
        · exact False.elim (VertexNameSpace.disjoint a v ha)
        · exact Or.inr (Or.inl ⟨u, b, rfl, rfl, huv.tail (VertexNameSpace.inr.injective ha ▸ hab)⟩)
        · exact False.elim (VertexNameSpace.disjoint a v ha)
      · rcases h2 with ⟨a, _, ha, _, _⟩ | ⟨a, b, ha, rfl, _⟩ | ⟨a, _, _, _, ha, _⟩
        · exact False.elim (VertexNameSpace.disjoint a w ha)
        · exact Or.inr (Or.inr ⟨u, b, rfl, rfl⟩)
        · exact False.elim (VertexNameSpace.disjoint a w ha)

/-- `H → K` preserves strictness (acyclicity). -/
public theorem implies_isStrict [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsStrict) (hK : K.IsStrict) : (H.implies K).IsStrict := by
  rw [isStrict_iff_acyclic]
  refine ⟨fun x hx => ?_⟩
  rcases transGen_implies_cases hx with ⟨u, v, hu, hv, huv⟩ | ⟨u, v, hu, hv, huv⟩ | ⟨u, w, hu, hw⟩
  · have heq : u = v := VertexNameSpace.inl.injective (hu.trans hv.symm)
    subst heq
    exact hH.transGen_irrefl u huv
  · have heq : u = v := VertexNameSpace.inr.injective (hu.trans hv.symm)
    subst heq
    exact hK.transGen_irrefl u huv
  · exact VertexNameSpace.disjoint u w (hu.trans hw.symm)

/-- `H + K` preserves strictness (acyclicity). -/
public theorem add_isStrict [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsStrict) (hK : K.IsStrict) : (H.add K).IsStrict := by
  have hsub : (H.add K).IsVertexSubgraph (H.implies K) :=
    isVertexSubgraph_iff.mpr ⟨fun _ _ h => h, fun _ _ h => (Digraph.sup_adj ..).mpr (Or.inl h)⟩
  exact hsub.isStrict (implies_isStrict hH hK)

/-- `H + K` preserves well-formedness. -/
public theorem add_isWellFormed [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsWellFormed) (hK : K.IsWellFormed) : (H.add K).IsWellFormed := by
  apply (IsAlphaEquiv.of_equiv (addAlphaEquivSum H K)).isWellFormed
  rw [isWellFormed_iff] at hH hK ⊢
  intro x y z hxy hxz w
  cases x <;> cases y <;> cases z <;> cases w
  · exact hH _ _ _ hxy hxz _
  · exact Iff.rfl
  · exact False.elim hxz
  · exact False.elim hxz
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxy
  · exact False.elim hxz
  · exact False.elim hxz
  · exact Iff.rfl
  · exact hK _ _ _ hxy hxz _

/-- `H + K` preserves dual well-formedness. -/
public theorem add_isInWellFormed [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsInWellFormed) (hK : K.IsInWellFormed) : (H.add K).IsInWellFormed := by
  apply (IsAlphaEquiv.of_equiv (addAlphaEquivSum H K)).isInWellFormed
  rw [isInWellFormed_iff] at hH hK ⊢
  intro x y z hyx hzx w
  cases x <;> cases y <;> cases z <;> cases w
  · exact hH _ _ _ hyx hzx _
  · exact Iff.rfl
  · exact False.elim hzx
  · exact False.elim hzx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hyx
  · exact False.elim hzx
  · exact False.elim hzx
  · exact Iff.rfl
  · exact hK _ _ _ hyx hzx _

/-- `H + K` preserves strong logical-graph structure. -/
public theorem add_isStrongLogicalGraph [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsStrongLogicalGraph) (hK : K.IsStrongLogicalGraph) :
    (H.add K).IsStrongLogicalGraph := by
  rw [isStrongLogicalGraph_iff, isStrongWellFormed_iff] at hH hK ⊢
  exact ⟨add_isStrict hH.1 hK.1, ⟨add_isWellFormed hH.2.1 hK.2.1, add_isInWellFormed hH.2.2 hK.2.2⟩⟩

/-- `H + K` preserves logical-graph structure. -/
public theorem add_isLogicalGraph [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsLogicalGraph) (hK : K.IsLogicalGraph) : (H.add K).IsLogicalGraph := by
  rw [isLogicalGraph_iff] at hH hK ⊢
  exact ⟨add_isStrict hH.1 hK.1, add_isWellFormed hH.2 hK.2⟩

/-- `H → K` preserves well-formedness. -/
public theorem implies_isWellFormed [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsWellFormed) (hK : K.IsWellFormed) : (H.implies K).IsWellFormed := by
  apply (IsAlphaEquiv.of_equiv (impliesAlphaEquivSum H K)).isWellFormed
  rw [isWellFormed_iff] at hH hK ⊢
  intro x y z hxy hxz w
  cases x with
  | inl a =>
      cases y with
      | inl b =>
          cases z with
          | inl c =>
              have hwf := hH a b c hxy hxz
              have hconc : b ∈ H.conclusions ↔ c ∈ H.conclusions := by
                simp only [mem_conclusions, isConclusion_iff, (H.edges_mem hxy).2,
                  (H.edges_mem hxz).2, true_and]
                exact forall_congr' fun t => not_congr (hwf t)
              cases w with
              | inl d => exact hwf d
              | inr d => exact and_congr_left' hconc
          | inr c =>
              exact False.elim ((isConclusion_iff.mp (mem_conclusions.mp hxz.1)).2 b hxy)
      | inr b =>
          cases z with
          | inl c =>
              exact False.elim ((isConclusion_iff.mp (mem_conclusions.mp hxy.1)).2 c hxz)
          | inr c =>
              cases w with
              | inl _ => exact Iff.rfl
              | inr d =>
                  have hb := (isConclusion_iff.mp (mem_conclusions.mp hxy.2)).2 d
                  have hc := (isConclusion_iff.mp (mem_conclusions.mp hxz.2)).2 d
                  exact iff_of_false hb hc
  | inr a =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr b =>
          cases z with
          | inl _ => exact False.elim hxz
          | inr c =>
              cases w with
              | inl _ => exact Iff.rfl
              | inr d => exact hK a b c hxy hxz d

/-- `H → K` preserves logical-graph structure (Definition 12). -/
public theorem implies_isLogicalGraph [VertexNameSpace V] {H K : LabelledGraph V L}
    (hH : H.IsLogicalGraph) (hK : K.IsLogicalGraph) : (H.implies K).IsLogicalGraph := by
  rw [isLogicalGraph_iff] at hH hK ⊢
  exact ⟨implies_isStrict hH.1 hK.1, implies_isWellFormed hH.2 hK.2⟩

/-- When `K` is edgeless (`K.edges = ⊥`), `H → K` preserves strong logical-graph structure. -/
public theorem implies_isStrongLogicalGraph_of_edges_bot [VertexNameSpace V]
    {H K : LabelledGraph V L} (hH : H.IsStrongLogicalGraph) (hK : K.edges = ⊥) :
    (H.implies K).IsStrongLogicalGraph := by
  rw [isStrongLogicalGraph_iff, isStrongWellFormed_iff] at hH ⊢
  have hKstrict : K.IsStrict := by
    rw [isStrict_iff_acyclic]
    refine ⟨fun _ hx => ?_⟩
    cases hx with
    | single h => rw [hK] at h; exact h
    | tail _ h => rw [hK] at h; exact h
  have hKwf : K.IsWellFormed := by
    rw [isWellFormed_iff]; intro _ _ _ h; rw [hK] at h; exact False.elim h
  refine ⟨implies_isStrict hH.1 hKstrict, implies_isWellFormed hH.2.1 hKwf, ?_⟩
  apply (IsAlphaEquiv.of_equiv (impliesAlphaEquivSum H K)).isInWellFormed
  rw [isInWellFormed_iff]
  have hHin := isInWellFormed_iff.mp hH.2.2
  intro x y z hyx hzx w
  cases x with
  | inl a =>
      cases y with
      | inl b =>
          cases z with
          | inl c =>
              have hnb : b ∉ H.conclusions :=
                fun hc => (isConclusion_iff.mp (mem_conclusions.mp hc)).2 a hyx
              have hnc : c ∉ H.conclusions :=
                fun hc => (isConclusion_iff.mp (mem_conclusions.mp hc)).2 a hzx
              cases w with
              | inl d => exact hHin a b c hyx hzx d
              | inr d => exact iff_of_false (fun h => hnb h.1) (fun h => hnc h.1)
          | inr _ => exact False.elim hzx
      | inr _ => exact False.elim hyx
  | inr a =>
      cases y with
      | inl b =>
          cases z with
          | inl c =>
              cases w with
              | inl d =>
                  exact iff_of_false ((isConclusion_iff.mp (mem_conclusions.mp hyx.1)).2 d)
                    ((isConclusion_iff.mp (mem_conclusions.mp hzx.1)).2 d)
              | inr d =>
                  exact ⟨fun h => ⟨hzx.1, h.2⟩, fun h => ⟨hyx.1, h.2⟩⟩
          | inr _ => rw [impliesSum] at hzx; dsimp only at hzx; rw [hK] at hzx; exact False.elim hzx
      | inr _ => rw [impliesSum] at hyx; dsimp only at hyx; rw [hK] at hyx; exact False.elim hyx

/-! ### Section 5: Equations (5)–(12) and Currying -/

/-- Equation (5) (`paper.md:313`): vertex-sensitive subtraction is not stable against unrenamed
graph addition (`(H + K) - H ≠ K`, and in fact they need not even be alpha-equivalent). -/
public theorem eq5_sub_add_ne :
    ∃ H K : LabelledGraph ℕ String,
      H.IsStrongLogicalGraph ∧ K.IsStrongLogicalGraph ∧
      (H.add K).sub H ≠ K ∧ ¬ IsAlphaEquiv ((H.add K).sub H) K := by
  let H : LabelledGraph ℕ String := singleton "p"
  let K : LabelledGraph ℕ String := singleton "q"
  refine ⟨H, K, singleton_isStrongLogicalGraph "p", singleton_isStrongLogicalGraph "q", ?_, ?_⟩
  · intro heq
    have h1 : (1 : ℕ) ∈ ((H.add K).sub H).verts := by
      rw [mem_sub_verts, mem_add_verts]
      refine ⟨Or.inl ⟨0, by simp [H, VertexNameSpace.base], rfl⟩, ?_⟩
      simp [H, VertexNameSpace.base]
    rw [heq] at h1
    simp [K, VertexNameSpace.base] at h1
  · intro hα
    have hcard := hα.card_verts
    have hsub : ((H.add K).sub H).verts = {1, 2} := by
      ext x
      rw [mem_sub_verts, mem_add_verts]
      simp only [H, K, singleton_verts, Finset.mem_singleton, Finset.mem_insert,
        exists_eq_left]
      change (1 = x ∨ 2 = x) ∧ x ≠ 0 ↔ x = 1 ∨ x = 2
      omega
    rw [hsub] at hcard
    have hKcard : K.verts.card = 1 := by simp [K]
    rw [hKcard] at hcard
    have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
    omega

/-- Equation (6) (`paper.md:314`): `G - (H + K) ≠ (G - H) - K` in general (even up to vertex
alpha-equivalence). -/
public theorem eq6_sub_add_assoc_ne :
    ∃ G H K : LabelledGraph ℕ String,
      G.IsStrongLogicalGraph ∧ H.IsStrongLogicalGraph ∧ K.IsStrongLogicalGraph ∧
      G.sub (H.add K) ≠ (G.sub H).sub K ∧ ¬ IsAlphaEquiv (G.sub (H.add K)) ((G.sub H).sub K) := by
  let H : LabelledGraph ℕ String := singleton "p"
  let K : LabelledGraph ℕ String := empty
  let G : LabelledGraph ℕ String := H.mapLeft
  have hG : G.IsStrongLogicalGraph :=
    (isAlphaEquiv_mapEmb VertexNameSpace.inl H).isStrongLogicalGraph
      (singleton_isStrongLogicalGraph "p")
  have hL : (G.sub (H.add K)).verts = ∅ := by
    ext x
    rw [mem_sub_verts, mem_add_verts]
    simp only [G, H, K, mapLeft, mem_mapEmb_verts, singleton_verts, empty_verts,
      Finset.notMem_empty, false_and, exists_false, or_false, and_not_self]
  have hR : ((G.sub H).sub K).verts = {1} := by
    ext x
    rw [mem_sub_verts, mem_sub_verts]
    simp only [G, H, K, mapLeft, mem_mapEmb_verts, singleton_verts, empty_verts,
      Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true, and_true, exists_eq_left]
    change 1 = x ∧ x ≠ 0 ↔ x = 1
    omega
  refine ⟨G, H, K, hG, singleton_isStrongLogicalGraph "p", empty_isStrongLogicalGraph, ?_, ?_⟩
  · intro heq
    have hverts := congr_arg LabelledGraph.verts heq
    rw [hL, hR] at hverts
    exact Finset.empty_ne_singleton 1 hverts
  · intro hα
    have hcard := hα.card_verts
    rw [hL, hR, Finset.card_empty, Finset.card_singleton] at hcard
    omega

/-- Equation (7) (`paper.md:321`): `(H + K) - H₁ ≃ K` modulo vertex alpha-equivalence. -/
public theorem eq7_add_sub_left [VertexNameSpace V] (H K : LabelledGraph V L) :
    IsAlphaEquiv ((H.add K).sub H.mapLeft) K := by
  classical
  have heq : (H.add K).sub H.mapLeft = K.mapRight := by
    apply ext_label_edges
    · funext y
      by_cases hy : y ∈ K.mapRight.verts
      · have hnotH : y ∉ H.mapLeft.verts :=
          Finset.disjoint_right.mp (disjoint_mapLeft_mapRight H K) hy
        have hmem : y ∈ (H.add K).verts \ H.mapLeft.verts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy, hnotH⟩
        rw [sub, induce_label_of_mem hmem, add, disjointUnion_label_right hy]
      · have hnot : y ∉ ((H.add K).sub H.mapLeft).verts := by
          rw [mem_sub_verts]
          rintro ⟨h1, h2⟩
          rw [add, mem_disjointUnion_verts] at h1
          exact hy (h1.resolve_left h2)
        rw [label_eq_none_of_notMem hnot, label_eq_none_of_notMem hy]
    · ext x y
      rw [sub_adj, add, disjointUnion_adj]
      constructor
      · rintro ⟨hx, _, hH | hK⟩
        · exact False.elim (hx (H.mapLeft.edges_mem hH).1)
        · exact hK
      · intro hK
        exact ⟨Finset.disjoint_right.mp (disjoint_mapLeft_mapRight H K) (K.mapRight.edges_mem hK).1,
          Finset.disjoint_right.mp (disjoint_mapLeft_mapRight H K) (K.mapRight.edges_mem hK).2,
          Or.inr hK⟩
  rw [heq]
  exact (isAlphaEquiv_mapEmb VertexNameSpace.inr K).symm

/-- Equation (8) (`paper.md:322`): `(K + H) - H₂ ≃ K` modulo vertex alpha-equivalence. -/
public theorem eq8_add_sub_right [VertexNameSpace V] (K H : LabelledGraph V L) :
    IsAlphaEquiv ((K.add H).sub H.mapRight) K := by
  classical
  have heq : (K.add H).sub H.mapRight = K.mapLeft := by
    apply ext_label_edges
    · funext y
      by_cases hy : y ∈ K.mapLeft.verts
      · have hnotH : y ∉ H.mapRight.verts :=
          Finset.disjoint_left.mp (disjoint_mapLeft_mapRight K H) hy
        have hmem : y ∈ (K.add H).verts \ H.mapRight.verts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hy, hnotH⟩
        rw [sub, induce_label_of_mem hmem, add, disjointUnion_label_left hy]
      · have hnot : y ∉ ((K.add H).sub H.mapRight).verts := by
          rw [mem_sub_verts]
          rintro ⟨h1, h2⟩
          rw [add, mem_disjointUnion_verts] at h1
          exact hy (h1.resolve_right h2)
        rw [label_eq_none_of_notMem hnot, label_eq_none_of_notMem hy]
    · ext x y
      rw [sub_adj, add, disjointUnion_adj]
      constructor
      · rintro ⟨hx, _, hK | hH⟩
        · exact hK
        · exact False.elim (hx (H.mapRight.edges_mem hH).1)
      · intro hK
        exact ⟨Finset.disjoint_left.mp (disjoint_mapLeft_mapRight K H) (K.mapLeft.edges_mem hK).1,
          Finset.disjoint_left.mp (disjoint_mapLeft_mapRight K H) (K.mapLeft.edges_mem hK).2,
          Or.inl hK⟩
  rw [heq]
  exact (isAlphaEquiv_mapEmb VertexNameSpace.inl K).symm

/-- Equation (9) (`paper.md:329`): `0 + H ≃ H` modulo vertex alpha-equivalence. -/
public theorem eq9_empty_add [VertexNameSpace V] (H : LabelledGraph V L) :
    IsAlphaEquiv (empty.add H) H := by
  have heq : empty.add H = H.mapRight := by
    apply ext_label_edges
    · funext y
      by_cases hy : y ∈ H.mapRight.verts
      · rw [add, disjointUnion_label_right hy]
      · have hnot : y ∉ (empty.add H).verts := by
          rw [add, mem_disjointUnion_verts]
          simp only [mapLeft, mem_mapEmb_verts, empty_verts, Finset.notMem_empty, false_and,
            exists_false, false_or]
          exact hy
        rw [label_eq_none_of_notMem hnot, label_eq_none_of_notMem hy]
    · ext x y
      simp only [add_adj, mapRight, mapEmb_adj_iff, empty_adj, and_false, exists_false, false_or]
  rw [heq]
  exact (isAlphaEquiv_mapEmb VertexNameSpace.inr H).symm

/-- Right unit law for `0`: `H + 0 ≃ H` modulo vertex alpha-equivalence. -/
public theorem add_empty [VertexNameSpace V] (H : LabelledGraph V L) :
    IsAlphaEquiv (H.add empty) H := by
  have heq : H.add empty = H.mapLeft := by
    apply ext_label_edges
    · funext y
      by_cases hy : y ∈ H.mapLeft.verts
      · rw [add, disjointUnion_label_left hy]
      · have hnot : y ∉ (H.add empty).verts := by
          rw [add, mem_disjointUnion_verts]
          simp only [mapRight, mem_mapEmb_verts, empty_verts, Finset.notMem_empty, false_and,
            exists_false, or_false]
          exact hy
        rw [label_eq_none_of_notMem hnot, label_eq_none_of_notMem hy]
    · ext x y
      simp only [add_adj, mapLeft, mapEmb_adj_iff, empty_adj, and_false, exists_false, or_false]
  rw [heq]
  exact (isAlphaEquiv_mapEmb VertexNameSpace.inl H).symm

/-- Equation (10) (`paper.md:330`): `G + H ≃ H + G` modulo vertex alpha-equivalence. -/
public theorem eq10_add_comm [VertexNameSpace V] (G H : LabelledGraph V L) :
    IsAlphaEquiv (G.add H) (H.add G) := by
  let eSum : AlphaEquiv (G.addSum H) (H.addSum G) :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ => match x with
            | .inl a => ⟨.inr a, Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hx)⟩
            | .inr b => ⟨.inl b, Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hx)⟩
          invFun := fun ⟨y, hy⟩ => match y with
            | .inl b => ⟨.inr b, Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hy)⟩
            | .inr a => ⟨.inl a, Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hy)⟩
          left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
          right_inv := fun ⟨y, _⟩ => by cases y <;> rfl }
      map_label := fun ⟨x, _⟩ => by cases x <;> rfl
      map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by cases x <;> cases y <;> exact Iff.rfl }
  exact IsAlphaEquiv.of_equiv
    (((addAlphaEquivSum G H).symm.trans eSum).trans (addAlphaEquivSum H G))

private def addSumAssocEquiv {V₁ V₂ V₃ : Type*} (G : LabelledGraph V₁ L)
    (H : LabelledGraph V₂ L) (K : LabelledGraph V₃ L) :
    {x // x ∈ ((G.addSum H).addSum K).verts} ≃ {y // y ∈ (G.addSum (H.addSum K)).verts} where
  toFun := fun ⟨x, hx⟩ => match x with
    | .inl (.inl a) =>
        ⟨.inl a, Finset.inl_mem_disjSum.mpr
          (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hx))⟩
    | .inl (.inr b) =>
        ⟨.inr (.inl b), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
          (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hx)))⟩
    | .inr c =>
        ⟨.inr (.inr c), Finset.inr_mem_disjSum.mpr
          (Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hx))⟩
  invFun := fun ⟨y, hy⟩ => match y with
    | .inl a =>
        ⟨.inl (.inl a), Finset.inl_mem_disjSum.mpr
          (Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hy))⟩
    | .inr (.inl b) =>
        ⟨.inl (.inr b), Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hy)))⟩
    | .inr (.inr c) =>
        ⟨.inr c, Finset.inr_mem_disjSum.mpr
          (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hy))⟩
  left_inv := fun ⟨x, _⟩ => by rcases x with (a | b) | c <;> rfl
  right_inv := fun ⟨y, _⟩ => by rcases y with a | (b | c) <;> rfl

/-- Equation (11) (`paper.md:331`): `(G + H) + K ≃ G + (H + K)` modulo vertex alpha-equivalence. -/
public theorem eq11_add_assoc [VertexNameSpace V] (G H K : LabelledGraph V L) :
    IsAlphaEquiv ((G.add H).add K) (G.add (H.add K)) := by
  let e1 : AlphaEquiv ((G.addSum H).addSum K) ((G.add H).add K) :=
    (addSumCongr (addAlphaEquivSum G H) (AlphaEquiv.refl K)).trans
      (addAlphaEquivSum (G.add H) K)
  let e2 : AlphaEquiv (G.addSum (H.addSum K)) (G.add (H.add K)) :=
    (addSumCongr (AlphaEquiv.refl G) (addAlphaEquivSum H K)).trans
      (addAlphaEquivSum G (H.add K))
  let eAssoc : AlphaEquiv ((G.addSum H).addSum K) (G.addSum (H.addSum K)) :=
    { toEquiv := addSumAssocEquiv G H K
      map_label := fun ⟨x, _⟩ => by rcases x with (a | b) | c <;> rfl
      map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by
        rcases x with (a | b) | c <;> rcases y with (a' | b') | c' <;> exact Iff.rfl }
  exact IsAlphaEquiv.of_equiv ((e1.symm.trans eAssoc).trans e2)

/-- Equation (12) (`paper.md:332`): `H - H = 0` (exact equality, hence also alpha-equivalent). -/
public theorem eq12_sub_self (H : LabelledGraph V L) : H.sub H = empty := by
  apply ext_label_edges
  · funext x
    have hnot : x ∉ (H.sub H).verts := by
      rw [mem_sub_verts]
      exact fun ⟨h1, h2⟩ => h2 h1
    rw [label_eq_none_of_notMem hnot, empty_label]
  · ext x y
    rw [sub_adj]
    simp only [empty_adj, iff_false, not_and]
    intro hx _ hxy
    exact hx (H.edges_mem hxy).1

/-- `0 → K ≃ K` modulo vertex alpha-equivalence. -/
public theorem empty_implies [VertexNameSpace V] (K : LabelledGraph V L) :
    IsAlphaEquiv (empty.implies K) K := by
  rw [empty_implies_eq_add]
  exact eq9_empty_add K

/-- `H → 0 ≃ H` modulo vertex alpha-equivalence. -/
public theorem implies_empty [VertexNameSpace V] (H : LabelledGraph V L) :
    IsAlphaEquiv (H.implies empty) H := by
  rw [implies_empty_eq_add]
  exact add_empty H

private theorem mem_conclusions_addSum {G : LabelledGraph V₁ L} {H : LabelledGraph V₂ L}
    {x : V₁ ⊕ V₂} :
    x ∈ (G.addSum H).conclusions ↔
      match x with
      | .inl a => a ∈ G.conclusions
      | .inr b => b ∈ H.conclusions := by
  cases x with
  | inl a =>
      simp only [mem_conclusions, isConclusion_iff, addSum, Finset.inl_mem_disjSum]
      constructor
      · rintro ⟨ha, hno⟩; exact ⟨ha, fun w => hno (.inl w)⟩
      · rintro ⟨ha, hno⟩; refine ⟨ha, fun w => ?_⟩
        cases w with
        | inl b => exact hno b
        | inr _ => exact fun h => h
  | inr b =>
      simp only [mem_conclusions, isConclusion_iff, addSum, Finset.inr_mem_disjSum]
      constructor
      · rintro ⟨hb, hno⟩; exact ⟨hb, fun w => hno (.inr w)⟩
      · rintro ⟨hb, hno⟩; refine ⟨hb, fun w => ?_⟩
        cases w with
        | inl _ => exact fun h => h
        | inr c => exact hno c

private theorem mem_conclusions_impliesSum_of_nonempty {H : LabelledGraph V₁ L}
    {K : LabelledGraph V₂ L} (hK : K.conclusions.Nonempty) {x : V₁ ⊕ V₂} :
    x ∈ (H.impliesSum K).conclusions ↔
      match x with
      | .inl _ => False
      | .inr b => b ∈ K.conclusions := by
  obtain ⟨k₀, hk₀⟩ := hK
  cases x with
  | inl a =>
      rw [mem_conclusions, isConclusion_iff]
      simp only [iff_false, not_and, not_forall, not_not]
      intro ha
      have ha' : a ∈ H.verts := Finset.inl_mem_disjSum.mp ha
      by_cases hac : a ∈ H.conclusions
      · exact ⟨.inr k₀, ⟨hac, hk₀⟩⟩
      · rw [mem_conclusions, isConclusion_iff] at hac
        push Not at hac
        obtain ⟨b, hab⟩ := hac ha'
        exact ⟨.inl b, hab⟩
  | inr b =>
      dsimp only
      rw [mem_conclusions, isConclusion_iff, mem_conclusions, isConclusion_iff]
      change (Sum.inr b ∈ H.verts.disjSum K.verts ∧ _) ↔ _
      rw [Finset.inr_mem_disjSum]
      constructor
      · rintro ⟨hb, hno⟩; exact ⟨hb, fun w => hno (.inr w)⟩
      · rintro ⟨hb, hno⟩; refine ⟨hb, fun w => ?_⟩
        cases w with
        | inl _ => exact fun h => h
        | inr c => exact hno c

/-- Currying for logical graphs: `(G + H) → K ≃ G → (H → K)` whenever `K` has at least one
conclusion (in particular for any nonempty strict graph `K`). -/
public theorem implies_assoc_curry [VertexNameSpace V] {G H K : LabelledGraph V L}
    (hK : K.conclusions.Nonempty) :
    IsAlphaEquiv ((G.add H).implies K) (G.implies (H.implies K)) := by
  let e1 : AlphaEquiv ((G.addSum H).impliesSum K) ((G.add H).implies K) :=
    (impliesSumCongr (addAlphaEquivSum G H) (AlphaEquiv.refl K)).trans
      (impliesAlphaEquivSum (G.add H) K)
  let e2 : AlphaEquiv (G.impliesSum (H.impliesSum K)) (G.implies (H.implies K)) :=
    (impliesSumCongr (AlphaEquiv.refl G) (impliesAlphaEquivSum H K)).trans
      (impliesAlphaEquivSum G (H.implies K))
  let eAssoc : AlphaEquiv ((G.addSum H).impliesSum K) (G.impliesSum (H.impliesSum K)) :=
    { toEquiv := addSumAssocEquiv G H K
      map_label := fun ⟨x, _⟩ => by rcases x with (a | b) | c <;> rfl
      map_adj := fun ⟨x, _⟩ ⟨y, _⟩ => by
        rcases x with (a | b) | c <;> rcases y with (a' | b') | c'
        · exact Iff.rfl
        · exact iff_of_false (fun h => (mem_conclusions_impliesSum_of_nonempty hK).mp h.2)
            (fun h => h)
        · exact and_congr (mem_conclusions_addSum (x := .inl a)).symm
            (mem_conclusions_impliesSum_of_nonempty hK (x := .inr c'))
        · exact Iff.rfl
        · exact Iff.rfl
        · exact and_congr_left' (mem_conclusions_addSum (x := .inr b)).symm
        · exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl }
  exact IsAlphaEquiv.of_equiv ((e1.symm.trans eAssoc).trans e2)

/-- Finite graph addition `Σ` over a list of labelled graphs (used in Section 6, `paper.md:361`). -/
public noncomputable def addList [VertexNameSpace V] :
    List (LabelledGraph V L) → LabelledGraph V L
  | [] => empty
  | [G] => G
  | G :: Gs => G.add (addList Gs)

@[simp]
public theorem addList_nil [VertexNameSpace V] :
    (addList [] : LabelledGraph V L) = empty := by rfl

@[simp]
public theorem addList_singleton [VertexNameSpace V] (G : LabelledGraph V L) :
    addList [G] = G := by rfl

/-- `addList (G :: Gs)` is always vertex alpha-equivalent to `G.add (addList Gs)`. -/
public theorem addList_cons_isAlphaEquiv [VertexNameSpace V] (G : LabelledGraph V L)
    (Gs : List (LabelledGraph V L)) :
    IsAlphaEquiv (addList (G :: Gs)) (G.add (addList Gs)) := by
  cases Gs with
  | nil => exact (add_empty G).symm
  | cons H Hs => exact .refl _

/-- `addList` preserves `IsAlphaEquiv` pointwise along two lists. -/
public theorem addList_congr [VertexNameSpace V] {Gs Hs : List (LabelledGraph V L)}
    (h : List.Forall₂ IsAlphaEquiv Gs Hs) : IsAlphaEquiv (addList Gs) (addList Hs) := by
  induction h with
  | nil => exact .refl empty
  | cons hhead _ ih =>
      exact (addList_cons_isAlphaEquiv _ _).trans
        ((add_congr hhead ih).trans (addList_cons_isAlphaEquiv _ _).symm)

/-- `addList` of `Gs ++ Hs` is alpha-equivalent to `(addList Gs).add (addList Hs)`. -/
public theorem addList_append_isAlphaEquiv [VertexNameSpace V]
    (Gs Hs : List (LabelledGraph V L)) :
    IsAlphaEquiv (addList (Gs ++ Hs)) ((addList Gs).add (addList Hs)) := by
  induction Gs with
  | nil => exact (eq9_empty_add (addList Hs)).symm
  | cons G Gs ih =>
      exact (addList_cons_isAlphaEquiv G (Gs ++ Hs)).trans
        ((add_congr (.refl G) ih).trans
          ((eq11_add_assoc G (addList Gs) (addList Hs)).symm.trans
            (add_congr (addList_cons_isAlphaEquiv G Gs).symm (.refl (addList Hs)))))

/-- `addList` preserves strong logical-graph structure. -/
public theorem addList_isStrongLogicalGraph [VertexNameSpace V] {Gs : List (LabelledGraph V L)}
    (h : ∀ G ∈ Gs, G.IsStrongLogicalGraph) : (addList Gs).IsStrongLogicalGraph := by
  induction Gs with
  | nil => exact empty_isStrongLogicalGraph
  | cons G Gs ih =>
      have hG := h G List.mem_cons_self
      have hGs := ih (fun K hK => h K (List.mem_cons_of_mem G hK))
      exact (addList_cons_isAlphaEquiv G Gs).symm.isStrongLogicalGraph
        (add_isStrongLogicalGraph hG hGs)

end LabelledGraph

end

end Papers.arxiv_2208_03194
