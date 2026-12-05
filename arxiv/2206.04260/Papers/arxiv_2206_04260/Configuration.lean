module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Configurations, Caps, and Cups

This module develops the foundational combinatorial model of convexity on finite linearly ordered
vertex sets in Lean with standard axioms:

1. **Combinatorial configurations**: `Configuration V` equipping a finite vertex set `verts` in a
   linear order `V` with a 3-cap assignment on 3-element subsets (with complementary 3-cups),
   induced subconfigurations (`Configuration.restrict`), order-isomorphism transport
   (`Configuration.mapOrderIso`), canonical `Fin`-indexed normalization (`Configuration.toFin`), and
   mirror reflection (`finsetOp`, `Configuration.op`).
2. **Caps, cups, endpoints, and edges**: consecutive triples (`IsConsecutiveTriple`) and their
   equivalence with `Finset.orderEmbOfFin` consecutive indices, general and sized caps and cups
   (`IsCap`, `IsCup`, `IsACap`, `IsACup`), endpoint and edge predicates (`IsCapFromTo`,
   `IsCupFromTo`, `IsCupEndingAt`, `IsCupStartingAt`, `IsCapEndingAt`, `IsCapStartingAt`,
   `IsEdge`, `StartsWithEdge`, `EndsWithEdge`), left and right single-vertex extensions, minimum and
   maximum vertex peeling, prefix and suffix truncations, and cup gluing across a shared endpoint.

## Main declarations

- `Papers.arxiv_2206_04260.Configuration`: finite linearly ordered 3-uniform cap/cup
  configuration, with `Configuration.restrict`, `Configuration.mapOrderIso`, `Configuration.toFin`,
  and `Configuration.op`.
- `Papers.arxiv_2206_04260.IsConsecutiveTriple`, `Papers.arxiv_2206_04260.StartsWithEdge`,
  `Papers.arxiv_2206_04260.EndsWithEdge`: consecutive triple and starting/ending edge predicates
  on finite subsets of a linear order.
- `Papers.arxiv_2206_04260.Configuration.IsCap`,
  `Papers.arxiv_2206_04260.Configuration.IsCup`,
  `Papers.arxiv_2206_04260.Configuration.IsACap`,
  `Papers.arxiv_2206_04260.Configuration.IsACup`,
  `Papers.arxiv_2206_04260.Configuration.IsCapFromTo`,
  `Papers.arxiv_2206_04260.Configuration.IsCupFromTo`: cap and cup predicates and structural
  operations (extensions, peeling, prefix/suffix extraction, shared-endpoint gluing, and reflection
  invariance).

## Source correspondence

- Section `\label{sec:set}`: `Configuration`, `Configuration.IsThreeCup`, `Configuration.op`,
  `Configuration.IsCap`, `Configuration.IsCup`, `Configuration.IsACap`, `Configuration.IsACup`,
  `Configuration.IsCapFromTo`, `Configuration.IsCupFromTo`, `StartsWithEdge`, `EndsWithEdge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_04260

/-! ### Combinatorial configurations -/

section ConfigurationBasic

/-- A combinatorial configuration on a linearly ordered type `V`: a finite vertex set `verts`
together with a predicate `isThreeCap` selecting which 3-element subsets of `verts` form a 3-cap
(with all remaining 3-element subsets of `verts` forming 3-cups). -/
@[ext]
structure Configuration (V : Type*) [LinearOrder V] where
  /-- The finite vertex set of the configuration. -/
  verts : Finset V
  /-- Predicate selecting which 3-element subsets of `verts` form a 3-cap (all other 3-element
  subsets of `verts` form a 3-cup). -/
  isThreeCap : Finset V → Prop
  /-- Every 3-cap is a 3-element subset of `verts`. -/
  isThreeCap_subset_card : ∀ ⦃T : Finset V⦄, isThreeCap T → T ⊆ verts ∧ T.card = 3

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The size (number of vertices) of a combinatorial configuration. -/
def Configuration.card (S : Configuration V) : ℕ := S.verts.card

@[grind =] lemma Configuration.card_def (S : Configuration V) : S.card = S.verts.card := by rfl
lemma Configuration.card_verts (S : Configuration V) : S.verts.card = S.card := by rfl
lemma Configuration.isThreeCap_subset {S : Configuration V} {T : Finset V} (h : S.isThreeCap T) :
    T ⊆ S.verts := (S.isThreeCap_subset_card h).1
lemma Configuration.isThreeCap_card {S : Configuration V} {T : Finset V} (h : S.isThreeCap T) :
    T.card = 3 := (S.isThreeCap_subset_card h).2

/-- A 3-element subset `T` of `S.verts` forms a 3-cup when it is not assigned to be a 3-cap. -/
def Configuration.IsThreeCup (S : Configuration V) (T : Finset V) : Prop :=
  T ⊆ S.verts ∧ T.card = 3 ∧ ¬ S.isThreeCap T

@[grind =] lemma Configuration.isThreeCup_iff {S : Configuration V} {T : Finset V} :
    S.IsThreeCup T ↔ T ⊆ S.verts ∧ T.card = 3 ∧ ¬ S.isThreeCap T := by rfl
lemma Configuration.IsThreeCup.subset {S : Configuration V} {T : Finset V} (h : S.IsThreeCup T) :
    T ⊆ S.verts := h.1
lemma Configuration.IsThreeCup.card_eq {S : Configuration V} {T : Finset V} (h : S.IsThreeCup T) :
    T.card = 3 := h.2.1
lemma Configuration.IsThreeCup.not_isThreeCap {S : Configuration V} {T : Finset V}
    (h : S.IsThreeCup T) : ¬ S.isThreeCap T := h.2.2

/-- Three strictly increasing vertices `x < y < z` of `S` form an ordered 3-cap. -/
def Configuration.IsOrderedCap3 (S : Configuration V) (x y z : V) : Prop :=
  x ∈ S.verts ∧ y ∈ S.verts ∧ z ∈ S.verts ∧ x < y ∧ y < z ∧ S.isThreeCap {x, y, z}

/-- Three strictly increasing vertices `x < y < z` of `S` form an ordered 3-cup. -/
def Configuration.IsOrderedCup3 (S : Configuration V) (x y z : V) : Prop :=
  x ∈ S.verts ∧ y ∈ S.verts ∧ z ∈ S.verts ∧ x < y ∧ y < z ∧ S.IsThreeCup {x, y, z}

@[grind =] lemma Configuration.isOrderedCap3_iff {S : Configuration V} {x y z : V} :
    S.IsOrderedCap3 x y z ↔
      x ∈ S.verts ∧ y ∈ S.verts ∧ z ∈ S.verts ∧ x < y ∧ y < z ∧ S.isThreeCap {x, y, z} := by rfl

@[grind =] lemma Configuration.isOrderedCup3_iff {S : Configuration V} {x y z : V} :
    S.IsOrderedCup3 x y z ↔
      x ∈ S.verts ∧ y ∈ S.verts ∧ z ∈ S.verts ∧ x < y ∧ y < z ∧ S.IsThreeCup {x, y, z} := by rfl

lemma card_triple_of_lt {x y z : V} (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset V).card = 3 := by
  have hxz : x < z := hxy.trans hyz
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hyz.ne]
  · simp [hxy.ne, hxz.ne]

lemma subset_triple {S' : Finset V} {x y z : V} (hx : x ∈ S') (hy : y ∈ S') (hz : z ∈ S') :
    ({x, y, z} : Finset V) ⊆ S' := by
  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> assumption

lemma subset_pair {S' : Finset V} {x y : V} (hx : x ∈ S') (hy : y ∈ S') :
    ({x, y} : Finset V) ⊆ S' := by
  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> assumption

/-- For strictly increasing vertices `x < y < z` in `S`, `{x, y, z}` is either an ordered 3-cap or
an ordered 3-cup, exclusively. -/
lemma Configuration.isOrderedCap3_iff_not_isOrderedCup3 {S : Configuration V} {x y z : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hz : z ∈ S.verts) (hxy : x < y) (hyz : y < z) :
    S.IsOrderedCap3 x y z ↔ ¬ S.IsOrderedCup3 x y z := by
  simp [IsOrderedCap3, IsOrderedCup3, IsThreeCup, hx, hy, hz, hxy, hyz,
    subset_triple hx hy hz, card_triple_of_lt hxy hyz]

lemma Configuration.isOrderedCup3_iff_not_isOrderedCap3 {S : Configuration V} {x y z : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hz : z ∈ S.verts) (hxy : x < y) (hyz : y < z) :
    S.IsOrderedCup3 x y z ↔ ¬ S.IsOrderedCap3 x y z := by
  rw [S.isOrderedCap3_iff_not_isOrderedCup3 hx hy hz hxy hyz, not_not]

lemma Configuration.isOrderedCap3_or_isOrderedCup3 {S : Configuration V} {x y z : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hz : z ∈ S.verts) (hxy : x < y) (hyz : y < z) :
    S.IsOrderedCap3 x y z ∨ S.IsOrderedCup3 x y z := by
  by_cases h : S.IsOrderedCup3 x y z
  · exact .inr h
  · exact .inl ((S.isOrderedCap3_iff_not_isOrderedCup3 hx hy hz hxy hyz).mpr h)

lemma Configuration.IsOrderedCap3.not_isOrderedCup3 {S : Configuration V} {x y z : V}
    (h : S.IsOrderedCap3 x y z) : ¬ S.IsOrderedCup3 x y z :=
  fun hcup ↦ hcup.2.2.2.2.2.2.2 h.2.2.2.2.2

/-- The subconfiguration of `S` induced by intersecting its vertex set with `S'`. -/
def Configuration.restrict (S : Configuration V) (S' : Finset V) : Configuration V where
  verts := S.verts ∩ S'
  isThreeCap T := T ⊆ S' ∧ S.isThreeCap T
  isThreeCap_subset_card := fun _ ⟨hTS', hcap⟩ ↦
    ⟨Finset.subset_inter (S.isThreeCap_subset hcap) hTS', S.isThreeCap_card hcap⟩

@[simp] lemma Configuration.restrict_verts (S : Configuration V) (S' : Finset V) :
    (S.restrict S').verts = S.verts ∩ S' := by rfl
lemma Configuration.restrict_verts_of_subset {S : Configuration V} {S' : Finset V}
    (h : S' ⊆ S.verts) : (S.restrict S').verts = S' := by
  rw [restrict_verts, Finset.inter_eq_right.mpr h]
lemma Configuration.restrict_card_of_subset {S : Configuration V} {S' : Finset V}
    (h : S' ⊆ S.verts) : (S.restrict S').card = S'.card := by
  rw [card_def, S.restrict_verts_of_subset h]
@[simp] lemma Configuration.restrict_isThreeCap_iff {S : Configuration V} {S' T : Finset V} :
    (S.restrict S').isThreeCap T ↔ T ⊆ S' ∧ S.isThreeCap T := by rfl

lemma Configuration.restrict_isThreeCup_iff {S : Configuration V} {S' T : Finset V} :
    (S.restrict S').IsThreeCup T ↔ T ⊆ S' ∧ S.IsThreeCup T :=
  ⟨fun ⟨hsub, hc, hn⟩ ↦ by
     rw [restrict_verts, Finset.subset_inter_iff] at hsub
     exact ⟨hsub.2, hsub.1, hc, fun hcap ↦ hn ⟨hsub.2, hcap⟩⟩,
   fun ⟨hTS', hTS, hc, hn⟩ ↦ ⟨Finset.subset_inter hTS hTS', hc, fun h ↦ hn h.2⟩⟩

lemma Configuration.restrict_isOrderedCap3_iff {S : Configuration V} {S' : Finset V}
    {x y z : V} : (S.restrict S').IsOrderedCap3 x y z ↔
      x ∈ S' ∧ y ∈ S' ∧ z ∈ S' ∧ S.IsOrderedCap3 x y z :=
  ⟨fun ⟨hx, hy, hz, hxy, hyz, _, hcap⟩ ↦ by
     rw [restrict_verts, Finset.mem_inter] at hx hy hz
     exact ⟨hx.2, hy.2, hz.2, hx.1, hy.1, hz.1, hxy, hyz, hcap⟩,
   fun ⟨hx', hy', hz', hx, hy, hz, hxy, hyz, hcap⟩ ↦
     ⟨Finset.mem_inter.mpr ⟨hx, hx'⟩, Finset.mem_inter.mpr ⟨hy, hy'⟩,
      Finset.mem_inter.mpr ⟨hz, hz'⟩, hxy, hyz, subset_triple hx' hy' hz', hcap⟩⟩

lemma Configuration.restrict_isOrderedCup3_iff {S : Configuration V} {S' : Finset V}
    {x y z : V} : (S.restrict S').IsOrderedCup3 x y z ↔
      x ∈ S' ∧ y ∈ S' ∧ z ∈ S' ∧ S.IsOrderedCup3 x y z :=
  ⟨fun ⟨hx, hy, hz, hxy, hyz, hcup⟩ ↦ by
     rw [restrict_verts, Finset.mem_inter] at hx hy hz; rw [restrict_isThreeCup_iff] at hcup
     exact ⟨hx.2, hy.2, hz.2, hx.1, hy.1, hz.1, hxy, hyz, hcup.2⟩,
   fun ⟨hx', hy', hz', hx, hy, hz, hxy, hyz, hcup⟩ ↦
     ⟨Finset.mem_inter.mpr ⟨hx, hx'⟩, Finset.mem_inter.mpr ⟨hy, hy'⟩,
      Finset.mem_inter.mpr ⟨hz, hz'⟩, hxy, hyz,
      restrict_isThreeCup_iff.mpr ⟨subset_triple hx' hy' hz', hcup⟩⟩⟩

/-- Transport a configuration along an order isomorphism `e : V ≃o W`. -/
def Configuration.mapOrderIso (e : V ≃o W) (S : Configuration V) : Configuration W where
  verts := S.verts.map e.toEquiv.toEmbedding
  isThreeCap T := S.isThreeCap (T.map e.symm.toEquiv.toEmbedding)
  isThreeCap_subset_card := fun _ hcap ↦ by
    rcases S.isThreeCap_subset_card hcap with ⟨hsub, hcard⟩
    refine ⟨fun w hw ↦ ?_, by rwa [Finset.card_map] at hcard⟩
    simpa using Finset.mem_map_of_mem e.toEquiv.toEmbedding (hsub (Finset.mem_map_of_mem _ hw))

@[simp] lemma Configuration.mapOrderIso_verts (e : V ≃o W) (S : Configuration V) :
    (S.mapOrderIso e).verts = S.verts.map e.toEquiv.toEmbedding := by rfl
lemma Configuration.mapOrderIso_card (e : V ≃o W) (S : Configuration V) :
    (S.mapOrderIso e).card = S.card := by
  rw [card_def, mapOrderIso_verts, Finset.card_map, card_def]

@[simp] lemma Configuration.mapOrderIso_isThreeCap_map (e : V ≃o W) (S : Configuration V)
    (T : Finset V) :
    (S.mapOrderIso e).isThreeCap (T.map e.toEquiv.toEmbedding) ↔ S.isThreeCap T := by
  change S.isThreeCap ((T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding) ↔
    S.isThreeCap T
  have hmap : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T := by ext x; simp
  rw [hmap]

lemma Configuration.mapOrderIso_isThreeCup_map (e : V ≃o W) (S : Configuration V)
    (T : Finset V) :
    (S.mapOrderIso e).IsThreeCup (T.map e.toEquiv.toEmbedding) ↔ S.IsThreeCup T := by
  simp only [isThreeCup_iff, mapOrderIso_verts, Finset.map_subset_map, Finset.card_map,
    mapOrderIso_isThreeCap_map]

/-- Canonical normalization of a configuration `S` onto `Fin S.card` via `orderIsoOfFin`. -/
noncomputable def Configuration.toFin (S : Configuration V) : Configuration (Fin S.card) where
  verts := Finset.univ
  isThreeCap T := S.isThreeCap (T.map (S.verts.orderEmbOfFin S.card_verts).toEmbedding)
  isThreeCap_subset_card := fun T hcap ↦ by
    have hcard := S.isThreeCap_card hcap; rw [Finset.card_map] at hcard
    exact ⟨Finset.subset_univ T, hcard⟩

@[simp] lemma Configuration.toFin_verts (S : Configuration V) : S.toFin.verts = Finset.univ := by
  rfl
lemma Configuration.toFin_card (S : Configuration V) : S.toFin.card = S.card := by
  rw [card_def, toFin_verts, Finset.card_univ, Fintype.card_fin]

end ConfigurationBasic

/-! ### Mirror reflection (`finsetOp` and `Configuration.op`) -/

section FinsetOp

variable {V : Type*}

/-- Mirror reflection of a finite subset `C` of `V` into the dual order `Vᵒᵈ`. -/
def finsetOp (C : Finset V) : Finset Vᵒᵈ := C.map OrderDual.toDual.toEmbedding

lemma mem_finsetOp_toDual {C : Finset V} {x : V} :
    OrderDual.toDual x ∈ finsetOp C ↔ x ∈ C := by simp [finsetOp]
@[simp] lemma mem_finsetOp_iff {C : Finset V} {x : Vᵒᵈ} :
    x ∈ finsetOp C ↔ OrderDual.ofDual x ∈ C := by simp [finsetOp]
@[simp] lemma card_finsetOp (C : Finset V) : (finsetOp C).card = C.card := by simp [finsetOp]
@[simp] lemma nonempty_finsetOp {C : Finset V} : (finsetOp C).Nonempty ↔ C.Nonempty := by
  simp [finsetOp]
@[simp] lemma finsetOp_empty : finsetOp (∅ : Finset V) = ∅ := by simp [finsetOp]
@[simp] lemma finsetOp_singleton (x : V) : finsetOp ({x} : Finset V) = {OrderDual.toDual x} := by
  ext y; simp [← OrderDual.ofDual_inj]
@[simp] lemma finsetOp_insert [DecidableEq V] (x : V) (C : Finset V) :
    finsetOp (insert x C) = insert (OrderDual.toDual x) (finsetOp C) := by
  ext y; simp [← OrderDual.ofDual_inj]
@[simp] lemma finsetOp_erase [DecidableEq V] (x : V) (C : Finset V) :
    finsetOp (C.erase x) = (finsetOp C).erase (OrderDual.toDual x) := by
  ext y; simp [← OrderDual.ofDual_inj]
@[simp] lemma finsetOp_subset_finsetOp {C₁ C₂ : Finset V} :
    finsetOp C₁ ⊆ finsetOp C₂ ↔ C₁ ⊆ C₂ := by simp [finsetOp]
@[simp] lemma finsetOp_inj {C₁ C₂ : Finset V} : finsetOp C₁ = finsetOp C₂ ↔ C₁ = C₂ := by
  simp [finsetOp]
@[simp] lemma finsetOp_union [DecidableEq V] (C₁ C₂ : Finset V) :
    finsetOp (C₁ ∪ C₂) = finsetOp C₁ ∪ finsetOp C₂ := by ext y; simp
@[simp] lemma finsetOp_inter [DecidableEq V] (C₁ C₂ : Finset V) :
    finsetOp (C₁ ∩ C₂) = finsetOp C₁ ∩ finsetOp C₂ := by ext y; simp
@[simp] lemma finsetOp_finsetOp (C : Finset V) : finsetOp (finsetOp C) = C := by
  ext x; exact mem_finsetOp_iff.trans mem_finsetOp_iff
@[simp] lemma finsetOp_map_ofDual (C : Finset Vᵒᵈ) :
    finsetOp (C.map OrderDual.ofDual.toEmbedding) = C := by
  ext x; simp [finsetOp]

end FinsetOp

section MirrorConfiguration

variable {V : Type*} [LinearOrder V]

@[simp] lemma min'_finsetOp (C : Finset V) (h : (finsetOp C).Nonempty) :
    (finsetOp C).min' h = OrderDual.toDual (C.max' (nonempty_finsetOp.mp h)) := by
  have hc := nonempty_finsetOp.mp h
  refine (Finset.min'_eq_iff _ h _).mpr ⟨mem_finsetOp_toDual.mpr (C.max'_mem hc), fun y hy ↦ ?_⟩
  rw [← OrderDual.toDual_ofDual y, OrderDual.toDual_le_toDual]
  exact C.le_max' (OrderDual.ofDual y) (mem_finsetOp_iff.mp hy)

@[simp] lemma max'_finsetOp (C : Finset V) (h : (finsetOp C).Nonempty) :
    (finsetOp C).max' h = OrderDual.toDual (C.min' (nonempty_finsetOp.mp h)) := by
  have hc := nonempty_finsetOp.mp h
  refine (Finset.max'_eq_iff _ h _).mpr ⟨mem_finsetOp_toDual.mpr (C.min'_mem hc), fun y hy ↦ ?_⟩
  rw [← OrderDual.toDual_ofDual y, OrderDual.toDual_le_toDual]
  exact C.min'_le (OrderDual.ofDual y) (mem_finsetOp_iff.mp hy)

/-- The mirror reflection `S.op` of a configuration `S`, reversing the linear order via `Vᵒᵈ` while
preserving the underlying 3-cap and 3-cup assignments. -/
def Configuration.op (S : Configuration V) : Configuration Vᵒᵈ where
  verts := finsetOp S.verts
  isThreeCap T := S.isThreeCap (T.map OrderDual.ofDual.toEmbedding)
  isThreeCap_subset_card := fun T hcap ↦ by
    rcases S.isThreeCap_subset_card hcap with ⟨hsub, hcard⟩; rw [Finset.card_map] at hcard
    exact ⟨fun x hx ↦ mem_finsetOp_iff.mpr (hsub (Finset.mem_map_of_mem _ hx)), hcard⟩

@[simp] lemma Configuration.op_verts (S : Configuration V) : S.op.verts = finsetOp S.verts := by rfl
lemma Configuration.op_card (S : Configuration V) : S.op.card = S.card := by
  rw [card_def, op_verts, card_finsetOp, card_def]

@[simp] lemma Configuration.op_op (S : Configuration V) : S.op.op = S := by
  ext x
  · exact mem_finsetOp_iff.trans mem_finsetOp_iff
  · change S.isThreeCap ((x.map OrderDual.ofDual.toEmbedding).map OrderDual.ofDual.toEmbedding) ↔
      S.isThreeCap x
    have hmap : (x.map OrderDual.ofDual.toEmbedding).map OrderDual.ofDual.toEmbedding = x := by
      ext y; exact Finset.mem_map_equiv.trans Finset.mem_map_equiv
    rw [hmap]

@[simp] lemma Configuration.op_isThreeCap_finsetOp (S : Configuration V) (T : Finset V) :
    S.op.isThreeCap (finsetOp T) ↔ S.isThreeCap T := by
  change S.isThreeCap ((finsetOp T).map OrderDual.ofDual.toEmbedding) ↔ S.isThreeCap T
  have hmap : (finsetOp T).map OrderDual.ofDual.toEmbedding = T := by ext x; simp [finsetOp]
  rw [hmap]

lemma Configuration.op_isThreeCup_finsetOp (S : Configuration V) (T : Finset V) :
    S.op.IsThreeCup (finsetOp T) ↔ S.IsThreeCup T := by
  simp only [isThreeCup_iff, op_verts, finsetOp_subset_finsetOp, card_finsetOp,
    op_isThreeCap_finsetOp]

private lemma finsetOp_triple (x y z : V) :
    ({OrderDual.toDual z, OrderDual.toDual y, OrderDual.toDual x} : Finset Vᵒᵈ) =
      finsetOp {x, y, z} := by
  classical ext w
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_finsetOp_iff, ← OrderDual.ofDual_inj]
  tauto

lemma Configuration.isOrderedCap3_op_iff (S : Configuration V) (x y z : V) :
    S.op.IsOrderedCap3 (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) ↔
      S.IsOrderedCap3 x y z := by
  rw [isOrderedCap3_iff, isOrderedCap3_iff, finsetOp_triple, op_verts, mem_finsetOp_toDual,
    mem_finsetOp_toDual, mem_finsetOp_toDual, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_lt_toDual, op_isThreeCap_finsetOp]; tauto

lemma Configuration.isOrderedCup3_op_iff (S : Configuration V) (x y z : V) :
    S.op.IsOrderedCup3 (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) ↔
      S.IsOrderedCup3 x y z := by
  rw [isOrderedCup3_iff, isOrderedCup3_iff, finsetOp_triple, op_verts, mem_finsetOp_toDual,
    mem_finsetOp_toDual, mem_finsetOp_toDual, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_lt_toDual, op_isThreeCup_finsetOp]; tauto

end MirrorConfiguration

/-! ### Caps, cups, endpoints, edges, and structural operations -/

section CapsCups

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- Three elements `x < y < z` of a finite set `C` form a consecutive triple in `C` when no element
of `C` lies strictly between `x` and `y` or strictly between `y` and `z`. -/
def IsConsecutiveTriple (C : Finset V) (x y z : V) : Prop :=
  x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x < y ∧ y < z ∧
    (∀ w ∈ C, ¬ (x < w ∧ w < y)) ∧ (∀ w ∈ C, ¬ (y < w ∧ w < z))

@[grind =] lemma isConsecutiveTriple_iff {C : Finset V} {x y z : V} :
    IsConsecutiveTriple C x y z ↔
      x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ x < y ∧ y < z ∧
        (∀ w ∈ C, ¬ (x < w ∧ w < y)) ∧ (∀ w ∈ C, ¬ (y < w ∧ w < z)) := by rfl

/-- Equivalence between `IsConsecutiveTriple C x y z` and consecutive indices `(i - 1, i, i + 1)`
under `C.orderEmbOfFin`. -/
lemma isConsecutiveTriple_iff_orderEmbOfFin {C : Finset V} {k : ℕ} (hk : C.card = k) {x y z : V} :
    IsConsecutiveTriple C x y z ↔
      ∃ (i : ℕ) (hi1 : 1 ≤ i) (hik : i + 1 < k),
        C.orderEmbOfFin hk ⟨i - 1, by omega⟩ = x ∧
        C.orderEmbOfFin hk ⟨i, by omega⟩ = y ∧
        C.orderEmbOfFin hk ⟨i + 1, hik⟩ = z := by
  let f := C.orderEmbOfFin hk
  constructor
  · rintro ⟨hx, hy, hz, hxy, hyz, hno1, hno2⟩
    have hx' : x ∈ Set.range f := by simpa [f] using hx
    have hy' : y ∈ Set.range f := by simpa [f] using hy
    have hz' : z ∈ Set.range f := by simpa [f] using hz
    rcases hx' with ⟨ix, rfl⟩; rcases hy' with ⟨iy, rfl⟩; rcases hz' with ⟨iz, rfl⟩
    have hxy_idx : (ix : ℕ) < iy := f.lt_iff_lt.mp hxy
    have hyz_idx : (iy : ℕ) < iz := f.lt_iff_lt.mp hyz
    have h1 : (ix : ℕ) + 1 = (iy : ℕ) := by
      by_contra hne; let mid : Fin k := ⟨(ix : ℕ) + 1, by omega⟩
      exact hno1 (f mid) (Finset.orderEmbOfFin_mem C hk mid)
        ⟨f.lt_iff_lt.mpr (Nat.lt_succ_self _), f.lt_iff_lt.mpr (by change (ix : ℕ) + 1 < iy; omega)⟩
    have h2 : (iy : ℕ) + 1 = (iz : ℕ) := by
      by_contra hne; let mid : Fin k := ⟨(iy : ℕ) + 1, by omega⟩
      exact hno2 (f mid) (Finset.orderEmbOfFin_mem C hk mid)
        ⟨f.lt_iff_lt.mpr (Nat.lt_succ_self _), f.lt_iff_lt.mpr (by change (iy : ℕ) + 1 < iz; omega)⟩
    exact ⟨iy, by omega, by omega,
      congrArg f (Fin.ext (by change (iy : ℕ) - 1 = ix; omega)), rfl,
      congrArg f (Fin.ext (by change (iy : ℕ) + 1 = iz; omega))⟩
  · rintro ⟨i, hi1, hik, rfl, rfl, rfl⟩
    refine ⟨Finset.orderEmbOfFin_mem C hk _, Finset.orderEmbOfFin_mem C hk _,
      Finset.orderEmbOfFin_mem C hk _, f.lt_iff_lt.mpr (by change i - 1 < i; omega),
      f.lt_iff_lt.mpr (by change i < i + 1; omega), ?_, ?_⟩ <;> intro w hw ⟨hw1, hw2⟩
    · have hw' : w ∈ Set.range f := by simpa [f] using hw
      rcases hw' with ⟨iw, rfl⟩
      have := f.lt_iff_lt.mp hw1; have := f.lt_iff_lt.mp hw2
      change i - 1 < (iw : ℕ) at *; change (iw : ℕ) < i at *; omega
    · have hw' : w ∈ Set.range f := by simpa [f] using hw
      rcases hw' with ⟨iw, rfl⟩
      have := f.lt_iff_lt.mp hw1; have := f.lt_iff_lt.mp hw2
      change i < (iw : ℕ) at *; change (iw : ℕ) < i + 1 at *; omega

lemma isConsecutiveTriple_finsetOp_iff {C : Finset V} {x y z : V} :
    IsConsecutiveTriple (finsetOp C)
        (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) ↔
      IsConsecutiveTriple C x y z := by
  simp only [isConsecutiveTriple_iff, mem_finsetOp_toDual, OrderDual.toDual_lt_toDual,
    OrderDual.forall]
  exact ⟨fun ⟨hz, hy, hx, hyz, hxy, h2, h1⟩ ↦ ⟨hx, hy, hz, hxy, hyz,
      fun w hw ⟨a, b⟩ ↦ h1 w hw ⟨b, a⟩, fun w hw ⟨a, b⟩ ↦ h2 w hw ⟨b, a⟩⟩,
    fun ⟨hx, hy, hz, hxy, hyz, h1, h2⟩ ↦ ⟨hz, hy, hx, hyz, hxy,
      fun w hw ⟨a, b⟩ ↦ h2 w hw ⟨b, a⟩, fun w hw ⟨a, b⟩ ↦ h1 w hw ⟨b, a⟩⟩⟩

lemma isConsecutiveTriple_mapOrderIso_iff (e : V ≃o W) {C : Finset V} {x y z : V} :
    IsConsecutiveTriple (C.map e.toEquiv.toEmbedding) (e x) (e y) (e z) ↔
      IsConsecutiveTriple C x y z := by
  constructor
  · rintro ⟨hx, hy, hz, hxy, hyz, h1, h2⟩
    refine ⟨by simpa using hx, by simpa using hy, by simpa using hz,
      e.lt_iff_lt.mp hxy, e.lt_iff_lt.mp hyz, ?_, ?_⟩
    · intro w hw ⟨a, b⟩
      exact h1 (e w) (Finset.mem_map_of_mem _ hw) ⟨e.lt_iff_lt.mpr a, e.lt_iff_lt.mpr b⟩
    · intro w hw ⟨a, b⟩
      exact h2 (e w) (Finset.mem_map_of_mem _ hw) ⟨e.lt_iff_lt.mpr a, e.lt_iff_lt.mpr b⟩
  · rintro ⟨hx, hy, hz, hxy, hyz, h1, h2⟩
    refine ⟨Finset.mem_map_of_mem _ hx, Finset.mem_map_of_mem _ hy, Finset.mem_map_of_mem _ hz,
      e.lt_iff_lt.mpr hxy, e.lt_iff_lt.mpr hyz, ?_, ?_⟩
    · intro w hw ⟨hw1, hw2⟩; rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact h1 u hu ⟨e.lt_iff_lt.mp hw1, e.lt_iff_lt.mp hw2⟩
    · intro w hw ⟨hw1, hw2⟩; rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact h2 u hu ⟨e.lt_iff_lt.mp hw1, e.lt_iff_lt.mp hw2⟩

/-- A nonempty subset `C ⊆ S.verts` forms a cap in `S` when every consecutive triple in `C` is a
3-cap of `S`. -/
def Configuration.IsCap (S : Configuration V) (C : Finset V) : Prop :=
  C.Nonempty ∧ C ⊆ S.verts ∧ ∀ ⦃x y z : V⦄, IsConsecutiveTriple C x y z → S.isThreeCap {x, y, z}

/-- A nonempty subset `C ⊆ S.verts` forms a cup in `S` when every consecutive triple in `C` is a
3-cup of `S`. -/
def Configuration.IsCup (S : Configuration V) (C : Finset V) : Prop :=
  C.Nonempty ∧ C ⊆ S.verts ∧ ∀ ⦃x y z : V⦄, IsConsecutiveTriple C x y z → S.IsThreeCup {x, y, z}

@[grind =] lemma Configuration.isCap_iff {S : Configuration V} {C : Finset V} :
    S.IsCap C ↔ C.Nonempty ∧ C ⊆ S.verts ∧
      ∀ ⦃x y z : V⦄, IsConsecutiveTriple C x y z → S.isThreeCap {x, y, z} := by rfl
@[grind =] lemma Configuration.isCup_iff {S : Configuration V} {C : Finset V} :
    S.IsCup C ↔ C.Nonempty ∧ C ⊆ S.verts ∧
      ∀ ⦃x y z : V⦄, IsConsecutiveTriple C x y z → S.IsThreeCup {x, y, z} := by rfl
lemma Configuration.IsCap.nonempty {S : Configuration V} {C : Finset V} (h : S.IsCap C) :
    C.Nonempty := h.1
lemma Configuration.IsCap.subset {S : Configuration V} {C : Finset V} (h : S.IsCap C) :
    C ⊆ S.verts := h.2.1
lemma Configuration.IsCup.nonempty {S : Configuration V} {C : Finset V} (h : S.IsCup C) :
    C.Nonempty := h.1
lemma Configuration.IsCup.subset {S : Configuration V} {C : Finset V} (h : S.IsCup C) :
    C ⊆ S.verts := h.2.1

/-- Characterization of `IsCap` via consecutive triples in `C.orderEmbOfFin rfl`. -/
lemma Configuration.isCap_iff_orderEmbOfFin {S : Configuration V} {C : Finset V} :
    S.IsCap C ↔ C.Nonempty ∧ C ⊆ S.verts ∧
      ∀ (i : ℕ) (hi : 1 ≤ i) (hik : i + 1 < C.card),
        S.isThreeCap {C.orderEmbOfFin rfl ⟨i - 1, by omega⟩,
          C.orderEmbOfFin rfl ⟨i, by omega⟩, C.orderEmbOfFin rfl ⟨i + 1, hik⟩} := by
  rw [isCap_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i hi1 hik ↦
       h ((isConsecutiveTriple_iff_orderEmbOfFin rfl).mpr ⟨i, hi1, hik, rfl, rfl, rfl⟩),
     fun h _ _ _ ht ↦ by
       rcases (isConsecutiveTriple_iff_orderEmbOfFin rfl).mp ht with ⟨i, hi1, hik, rfl, rfl, rfl⟩
       exact h i hi1 hik⟩

/-- Characterization of `IsCup` via consecutive triples in `C.orderEmbOfFin rfl`. -/
lemma Configuration.isCup_iff_orderEmbOfFin {S : Configuration V} {C : Finset V} :
    S.IsCup C ↔ C.Nonempty ∧ C ⊆ S.verts ∧
      ∀ (i : ℕ) (hi : 1 ≤ i) (hik : i + 1 < C.card),
        S.IsThreeCup {C.orderEmbOfFin rfl ⟨i - 1, by omega⟩,
          C.orderEmbOfFin rfl ⟨i, by omega⟩, C.orderEmbOfFin rfl ⟨i + 1, hik⟩} := by
  rw [isCup_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i hi1 hik ↦
       h ((isConsecutiveTriple_iff_orderEmbOfFin rfl).mpr ⟨i, hi1, hik, rfl, rfl, rfl⟩),
     fun h _ _ _ ht ↦ by
       rcases (isConsecutiveTriple_iff_orderEmbOfFin rfl).mp ht with ⟨i, hi1, hik, rfl, rfl, rfl⟩
       exact h i hi1 hik⟩

/-- A subset `C` is an `a`-cap in `S` if it is a cap of cardinality `a`. -/
def Configuration.IsACap (S : Configuration V) (a : ℕ) (C : Finset V) : Prop :=
  S.IsCap C ∧ C.card = a

/-- A subset `C` is an `a`-cup in `S` if it is a cup of cardinality `a`. -/
def Configuration.IsACup (S : Configuration V) (a : ℕ) (C : Finset V) : Prop :=
  S.IsCup C ∧ C.card = a

@[grind =] lemma Configuration.isACap_iff {S : Configuration V} {a : ℕ} {C : Finset V} :
    S.IsACap a C ↔ S.IsCap C ∧ C.card = a := by rfl
@[grind =] lemma Configuration.isACup_iff {S : Configuration V} {a : ℕ} {C : Finset V} :
    S.IsACup a C ↔ S.IsCup C ∧ C.card = a := by rfl
lemma Configuration.IsACap.isCap {S : Configuration V} {a : ℕ} {C : Finset V} (h : S.IsACap a C) :
    S.IsCap C := h.1
lemma Configuration.IsACap.card_eq {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACap a C) : C.card = a := h.2
lemma Configuration.IsACup.isCup {S : Configuration V} {a : ℕ} {C : Finset V} (h : S.IsACup a C) :
    S.IsCup C := h.1
lemma Configuration.IsACup.card_eq {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACup a C) : C.card = a := h.2
lemma Configuration.IsACap.nonempty {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACap a C) : C.Nonempty := h.1.nonempty
lemma Configuration.IsACup.nonempty {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACup a C) : C.Nonempty := h.1.nonempty
lemma Configuration.IsACap.subset {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACap a C) : C ⊆ S.verts := h.1.subset
lemma Configuration.IsACup.subset {S : Configuration V} {a : ℕ} {C : Finset V}
    (h : S.IsACup a C) : C ⊆ S.verts := h.1.subset
lemma Configuration.IsACap.pos {S : Configuration V} {a : ℕ} {C : Finset V} (h : S.IsACap a C) :
    0 < a := h.2 ▸ Finset.card_pos.mpr h.1.nonempty
lemma Configuration.IsACup.pos {S : Configuration V} {a : ℕ} {C : Finset V} (h : S.IsACup a C) :
    0 < a := h.2 ▸ Finset.card_pos.mpr h.1.nonempty

private lemma no_consecutiveTriple_of_card_le_two {C : Finset V} (h : C.card ≤ 2)
    {x y z : V} (ht : IsConsecutiveTriple C x y z) : False := by
  have hcard := Finset.card_le_card (subset_triple ht.1 ht.2.1 ht.2.2.1)
  rw [card_triple_of_lt ht.2.2.2.1 ht.2.2.2.2.1] at hcard; omega

lemma Configuration.isCap_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsCap {x} :=
  ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx, fun _ _ _ ht ↦
    (no_consecutiveTriple_of_card_le_two (by simp) ht).elim⟩
lemma Configuration.isCup_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsCup {x} :=
  ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx, fun _ _ _ ht ↦
    (no_consecutiveTriple_of_card_le_two (by simp) ht).elim⟩
lemma Configuration.isACap_one_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsACap 1 {x} := ⟨S.isCap_singleton hx, Finset.card_singleton x⟩
lemma Configuration.isACup_one_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsACup 1 {x} := ⟨S.isCup_singleton hx, Finset.card_singleton x⟩
lemma Configuration.isCap_pair {S : Configuration V} {x y : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hxy : x < y) : S.IsCap {x, y} :=
  ⟨⟨x, by simp⟩, subset_pair hx hy, fun _ _ _ ht ↦
    (no_consecutiveTriple_of_card_le_two (by rw [Finset.card_pair hxy.ne]) ht).elim⟩
lemma Configuration.isCup_pair {S : Configuration V} {x y : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hxy : x < y) : S.IsCup {x, y} :=
  ⟨⟨x, by simp⟩, subset_pair hx hy, fun _ _ _ ht ↦
    (no_consecutiveTriple_of_card_le_two (by rw [Finset.card_pair hxy.ne]) ht).elim⟩
lemma Configuration.isACap_two_pair {S : Configuration V} {x y : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hxy : x < y) : S.IsACap 2 {x, y} :=
  ⟨S.isCap_pair hx hy hxy, Finset.card_pair hxy.ne⟩
lemma Configuration.isACup_two_pair {S : Configuration V} {x y : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hxy : x < y) : S.IsACup 2 {x, y} :=
  ⟨S.isCup_pair hx hy hxy, Finset.card_pair hxy.ne⟩

private lemma eq_triple_of_isConsecutiveTriple {x y z a b c : V}
    (hxy : x < y) (hyz : y < z) (ht : IsConsecutiveTriple ({x, y, z} : Finset V) a b c) :
    ({a, b, c} : Finset V) = {x, y, z} :=
  Finset.eq_of_subset_of_card_le (subset_triple ht.1 ht.2.1 ht.2.2.1)
    (by rw [card_triple_of_lt ht.2.2.2.1 ht.2.2.2.2.1, card_triple_of_lt hxy hyz])

private lemma isConsecutiveTriple_self {x y z : V} (hxy : x < y) (hyz : y < z) :
    IsConsecutiveTriple ({x, y, z} : Finset V) x y z := by
  refine ⟨by simp, by simp, by simp, hxy, hyz, ?_, ?_⟩ <;> intro w hw ⟨hw1, hw2⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl | rfl; exacts [lt_irrefl _ hw1, lt_irrefl _ hw2, lt_asymm hyz hw2]
  · rcases hw with rfl | rfl | rfl; exacts [lt_asymm hxy hw1, lt_irrefl _ hw1, lt_irrefl _ hw2]

lemma Configuration.isACap_three_iff {S : Configuration V} {x y z : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hz : z ∈ S.verts) (hxy : x < y) (hyz : y < z) :
    S.IsACap 3 {x, y, z} ↔ S.IsOrderedCap3 x y z :=
  ⟨fun ⟨hcap, _⟩ ↦ ⟨hx, hy, hz, hxy, hyz, hcap.2.2 (isConsecutiveTriple_self hxy hyz)⟩,
   fun ⟨_, _, _, _, _, h3⟩ ↦ ⟨⟨⟨x, by simp⟩, subset_triple hx hy hz,
     fun _ _ _ ht ↦ eq_triple_of_isConsecutiveTriple hxy hyz ht ▸ h3⟩, card_triple_of_lt hxy hyz⟩⟩

lemma Configuration.isACup_three_iff {S : Configuration V} {x y z : V}
    (hx : x ∈ S.verts) (hy : y ∈ S.verts) (hz : z ∈ S.verts) (hxy : x < y) (hyz : y < z) :
    S.IsACup 3 {x, y, z} ↔ S.IsOrderedCup3 x y z :=
  ⟨fun ⟨hcup, _⟩ ↦ ⟨hx, hy, hz, hxy, hyz, hcup.2.2 (isConsecutiveTriple_self hxy hyz)⟩,
   fun ⟨_, _, _, _, _, h3⟩ ↦ ⟨⟨⟨x, by simp⟩, subset_triple hx hy hz,
     fun _ _ _ ht ↦ eq_triple_of_isConsecutiveTriple hxy hyz ht ▸ h3⟩, card_triple_of_lt hxy hyz⟩⟩

/-- `C` is an `a`-cap in `S` starting at `x` and ending at `y`. -/
def Configuration.IsCapFromTo (S : Configuration V) (a : ℕ) (x y : V) (C : Finset V) : Prop :=
  S.IsACap a C ∧ ∃ h : C.Nonempty, C.min' h = x ∧ C.max' h = y

/-- `C` is an `a`-cup in `S` starting at `x` and ending at `y`. -/
def Configuration.IsCupFromTo (S : Configuration V) (a : ℕ) (x y : V) (C : Finset V) : Prop :=
  S.IsACup a C ∧ ∃ h : C.Nonempty, C.min' h = x ∧ C.max' h = y

/-- `C` is a cup in `S` ending at `x` (`max' = x`). -/
def Configuration.IsCupEndingAt (S : Configuration V) (x : V) (C : Finset V) : Prop :=
  S.IsCup C ∧ ∃ h : C.Nonempty, C.max' h = x

/-- `C` is a cup in `S` starting at `x` (`min' = x`). -/
def Configuration.IsCupStartingAt (S : Configuration V) (x : V) (C : Finset V) : Prop :=
  S.IsCup C ∧ ∃ h : C.Nonempty, C.min' h = x

/-- `C` is a cap in `S` ending at `x` (`max' = x`). -/
def Configuration.IsCapEndingAt (S : Configuration V) (x : V) (C : Finset V) : Prop :=
  S.IsCap C ∧ ∃ h : C.Nonempty, C.max' h = x

/-- `C` is a cap in `S` starting at `x` (`min' = x`). -/
def Configuration.IsCapStartingAt (S : Configuration V) (x : V) (C : Finset V) : Prop :=
  S.IsCap C ∧ ∃ h : C.Nonempty, C.min' h = x

@[grind =] lemma Configuration.isCapFromTo_iff {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} :
    S.IsCapFromTo a x y C ↔ S.IsACap a C ∧ ∃ h : C.Nonempty, C.min' h = x ∧ C.max' h = y := by rfl
@[grind =] lemma Configuration.isCupFromTo_iff {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} :
    S.IsCupFromTo a x y C ↔ S.IsACup a C ∧ ∃ h : C.Nonempty, C.min' h = x ∧ C.max' h = y := by rfl
@[grind =] lemma Configuration.isCupEndingAt_iff {S : Configuration V} {x : V}
    {C : Finset V} : S.IsCupEndingAt x C ↔ S.IsCup C ∧ ∃ h : C.Nonempty, C.max' h = x := by rfl
@[grind =] lemma Configuration.isCupStartingAt_iff {S : Configuration V} {x : V}
    {C : Finset V} : S.IsCupStartingAt x C ↔ S.IsCup C ∧ ∃ h : C.Nonempty, C.min' h = x := by rfl
@[grind =] lemma Configuration.isCapEndingAt_iff {S : Configuration V} {x : V}
    {C : Finset V} : S.IsCapEndingAt x C ↔ S.IsCap C ∧ ∃ h : C.Nonempty, C.max' h = x := by rfl
@[grind =] lemma Configuration.isCapStartingAt_iff {S : Configuration V} {x : V}
    {C : Finset V} : S.IsCapStartingAt x C ↔ S.IsCap C ∧ ∃ h : C.Nonempty, C.min' h = x := by rfl

lemma Configuration.IsCapFromTo.isACap {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : S.IsACap a C := h.1
lemma Configuration.IsCupFromTo.isACup {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : S.IsACup a C := h.1
lemma Configuration.IsCapFromTo.pos {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : 0 < a := h.1.pos
lemma Configuration.IsCupFromTo.pos {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : 0 < a := h.1.pos
lemma Configuration.IsCapFromTo.card_eq {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : C.card = a := h.1.2
lemma Configuration.IsCupFromTo.card_eq {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : C.card = a := h.1.2

lemma min'_lt_max'_of_two_le_card {C : Finset V} (hne : C.Nonempty) (h2 : 2 ≤ C.card) :
    C.min' hne < C.max' hne := by
  rcases Finset.one_lt_card.mp (by omega : 1 < C.card) with ⟨u, hu, v, hv, huv⟩
  exact C.min'_lt_max' hu hv huv

lemma Configuration.IsCapFromTo.le {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : x ≤ y := by
  rcases h.2 with ⟨hne, rfl, rfl⟩; exact Finset.min'_le_max' C hne
lemma Configuration.IsCupFromTo.le {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : x ≤ y := by
  rcases h.2 with ⟨hne, rfl, rfl⟩; exact Finset.min'_le_max' C hne
lemma Configuration.IsCapFromTo.lt_of_two_le {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} (h : S.IsCapFromTo a x y C) (ha : 2 ≤ a) : x < y := by
  rcases h with ⟨⟨_, hcard⟩, hne, rfl, rfl⟩; exact min'_lt_max'_of_two_le_card hne (by omega)
lemma Configuration.IsCupFromTo.lt_of_two_le {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} (h : S.IsCupFromTo a x y C) (ha : 2 ≤ a) : x < y := by
  rcases h with ⟨⟨_, hcard⟩, hne, rfl, rfl⟩; exact min'_lt_max'_of_two_le_card hne (by omega)
lemma Configuration.IsCapFromTo.left_mem {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : x ∈ C := by rcases h.2 with ⟨hne, rfl, _⟩; exact C.min'_mem hne
lemma Configuration.IsCapFromTo.right_mem {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCapFromTo a x y C) : y ∈ C := by rcases h.2 with ⟨hne, _, rfl⟩; exact C.max'_mem hne
lemma Configuration.IsCupFromTo.left_mem {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : x ∈ C := by rcases h.2 with ⟨hne, rfl, _⟩; exact C.min'_mem hne
lemma Configuration.IsCupFromTo.right_mem {S : Configuration V} {a : ℕ} {x y : V} {C : Finset V}
    (h : S.IsCupFromTo a x y C) : y ∈ C := by rcases h.2 with ⟨hne, _, rfl⟩; exact C.max'_mem hne
lemma Configuration.IsCupFromTo.isCupStartingAt {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} (h : S.IsCupFromTo a x y C) : S.IsCupStartingAt x C :=
  ⟨h.1.1, let ⟨hne, hx, _⟩ := h.2; ⟨hne, hx⟩⟩
lemma Configuration.IsCupFromTo.isCupEndingAt {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} (h : S.IsCupFromTo a x y C) : S.IsCupEndingAt y C :=
  ⟨h.1.1, let ⟨hne, _, hy⟩ := h.2; ⟨hne, hy⟩⟩

/-- An edge in a configuration `S` is a strictly ordered pair `x < y` of vertices in `S.verts`. -/
def Configuration.IsEdge (S : Configuration V) (x y : V) : Prop :=
  x ∈ S.verts ∧ y ∈ S.verts ∧ x < y

@[grind =] lemma Configuration.isEdge_iff {S : Configuration V} {x y : V} :
    S.IsEdge x y ↔ x ∈ S.verts ∧ y ∈ S.verts ∧ x < y := by rfl

/-- A finite set `C` starts with the edge `x < y` when `x` is the minimum of `C` and `y` is the
minimum of `C \ {x}`. -/
def StartsWithEdge (x y : V) (C : Finset V) : Prop :=
  x ∈ C ∧ y ∈ C ∧ x < y ∧ (∀ w ∈ C, x ≤ w) ∧ (∀ w ∈ C, w ≠ x → y ≤ w)

/-- A finite set `C` ends with the edge `x < y` when `y` is the maximum of `C` and `x` is the
maximum of `C \ {y}`. -/
def EndsWithEdge (x y : V) (C : Finset V) : Prop :=
  x ∈ C ∧ y ∈ C ∧ x < y ∧ (∀ w ∈ C, w ≤ y) ∧ (∀ w ∈ C, w ≠ y → w ≤ x)

@[grind =] lemma startsWithEdge_iff {x y : V} {C : Finset V} :
    StartsWithEdge x y C ↔
      x ∈ C ∧ y ∈ C ∧ x < y ∧ (∀ w ∈ C, x ≤ w) ∧ (∀ w ∈ C, w ≠ x → y ≤ w) := by rfl
@[grind =] lemma endsWithEdge_iff {x y : V} {C : Finset V} :
    EndsWithEdge x y C ↔
      x ∈ C ∧ y ∈ C ∧ x < y ∧ (∀ w ∈ C, w ≤ y) ∧ (∀ w ∈ C, w ≠ y → w ≤ x) := by rfl
lemma StartsWithEdge.two_le_card {x y : V} {C : Finset V} (h : StartsWithEdge x y C) :
    2 ≤ C.card := Finset.one_lt_card.mpr ⟨x, h.1, y, h.2.1, h.2.2.1.ne⟩
lemma EndsWithEdge.two_le_card {x y : V} {C : Finset V} (h : EndsWithEdge x y C) :
    2 ≤ C.card := Finset.one_lt_card.mpr ⟨x, h.1, y, h.2.1, h.2.2.1.ne⟩
lemma StartsWithEdge.min'_eq {x y : V} {C : Finset V} (h : StartsWithEdge x y C)
    (hne : C.Nonempty) : C.min' hne = x := (Finset.min'_eq_iff C hne x).mpr ⟨h.1, h.2.2.2.1⟩
lemma EndsWithEdge.max'_eq {x y : V} {C : Finset V} (h : EndsWithEdge x y C)
    (hne : C.Nonempty) : C.max' hne = y := (Finset.max'_eq_iff C hne y).mpr ⟨h.2.1, h.2.2.2.1⟩

lemma StartsWithEdge.unique {x₁ y₁ x₂ y₂ : V} {C : Finset V}
    (h₁ : StartsWithEdge x₁ y₁ C) (h₂ : StartsWithEdge x₂ y₂ C) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := le_antisymm (h₁.2.2.2.1 x₂ h₂.1) (h₂.2.2.2.1 x₁ h₁.1); subst hx
  exact ⟨rfl, le_antisymm (h₁.2.2.2.2 y₂ h₂.2.1 h₂.2.2.1.ne') (h₂.2.2.2.2 y₁ h₁.2.1 h₁.2.2.1.ne')⟩

lemma EndsWithEdge.unique {x₁ y₁ x₂ y₂ : V} {C : Finset V}
    (h₁ : EndsWithEdge x₁ y₁ C) (h₂ : EndsWithEdge x₂ y₂ C) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := le_antisymm (h₂.2.2.2.1 y₁ h₁.2.1) (h₁.2.2.2.1 y₂ h₂.2.1); subst hy
  exact ⟨le_antisymm (h₂.2.2.2.2 x₁ h₁.1 h₁.2.2.1.ne) (h₁.2.2.2.2 x₂ h₂.1 h₂.2.2.1.ne), rfl⟩

/-- The second smallest vertex of a finite set `C` with `2 ≤ C.card`. -/
def secondPt (C : Finset V) (h : 2 ≤ C.card) : V := C.orderEmbOfFin rfl ⟨1, by omega⟩

/-- The second largest (penultimate) vertex of a finite set `C` with `2 ≤ C.card`. -/
def penultPt (C : Finset V) (h : 2 ≤ C.card) : V := C.orderEmbOfFin rfl ⟨C.card - 2, by omega⟩

/-- Every finite set `C` with `2 ≤ C.card` has the canonical starting edge
`(C.min' _, secondPt C h)`. -/
lemma startsWithEdge_min'_secondPt {C : Finset V} (h : 2 ≤ C.card) :
    StartsWithEdge (C.min' (Finset.card_pos.mp (by omega))) (secondPt C h) C := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have h0 : C.orderEmbOfFin rfl ⟨0, by omega⟩ = C.min' hne :=
    Finset.orderEmbOfFin_zero rfl (by omega)
  refine ⟨C.min'_mem hne, Finset.orderEmbOfFin_mem C rfl _, ?_, fun w hw ↦ C.min'_le w hw, ?_⟩
  · rw [← h0, secondPt]; exact (C.orderEmbOfFin rfl).lt_iff_lt.mpr Nat.zero_lt_one
  · intro w hw hwne
    have hw' : w ∈ Set.range (C.orderEmbOfFin rfl) := by simpa using hw
    rcases hw' with ⟨i, rfl⟩
    have hi0 : (i : ℕ) ≠ 0 := fun hz ↦ hwne (by rw [← h0]; congr 1; exact Fin.ext hz)
    rw [secondPt]; exact (C.orderEmbOfFin rfl).le_iff_le.mpr (by change 1 ≤ (i : ℕ); omega)

/-- Every finite set `C` with `2 ≤ C.card` has the canonical ending edge
`(penultPt C h, C.max' _)`. -/
lemma endsWithEdge_penultPt_max' {C : Finset V} (h : 2 ≤ C.card) :
    EndsWithEdge (penultPt C h) (C.max' (Finset.card_pos.mp (by omega))) C := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hlast : C.orderEmbOfFin rfl ⟨C.card - 1, by omega⟩ = C.max' hne :=
    Finset.orderEmbOfFin_last rfl (by omega)
  refine ⟨Finset.orderEmbOfFin_mem C rfl _, C.max'_mem hne, ?_, fun w hw ↦ C.le_max' w hw, ?_⟩
  · rw [← hlast, penultPt]
    exact (C.orderEmbOfFin rfl).lt_iff_lt.mpr (by change C.card - 2 < C.card - 1; omega)
  · intro w hw hwne
    have hw' : w ∈ Set.range (C.orderEmbOfFin rfl) := by simpa using hw
    rcases hw' with ⟨i, rfl⟩
    have hil : (i : ℕ) ≠ C.card - 1 := fun heq ↦
      hwne (by rw [← hlast]; congr 1; exact Fin.ext heq)
    rw [penultPt]; exact (C.orderEmbOfFin rfl).le_iff_le.mpr (by change (i : ℕ) ≤ C.card - 2; omega)

lemma exists_startsWithEdge_of_two_le_card {C : Finset V} (h : 2 ≤ C.card) :
    ∃ x y : V, StartsWithEdge x y C := ⟨_, _, startsWithEdge_min'_secondPt h⟩
lemma exists_endsWithEdge_of_two_le_card {C : Finset V} (h : 2 ≤ C.card) :
    ∃ x y : V, EndsWithEdge x y C := ⟨_, _, endsWithEdge_penultPt_max' h⟩

lemma startsWithEdge_finsetOp_iff {x y : V} {C : Finset V} :
    StartsWithEdge (OrderDual.toDual y) (OrderDual.toDual x) (finsetOp C) ↔ EndsWithEdge x y C := by
  simp only [startsWithEdge_iff, endsWithEdge_iff, mem_finsetOp_toDual,
    OrderDual.toDual_lt_toDual, OrderDual.forall, OrderDual.toDual_le_toDual]; tauto

lemma endsWithEdge_finsetOp_iff {x y : V} {C : Finset V} :
    EndsWithEdge (OrderDual.toDual y) (OrderDual.toDual x) (finsetOp C) ↔ StartsWithEdge x y C := by
  simp only [startsWithEdge_iff, endsWithEdge_iff, mem_finsetOp_toDual,
    OrderDual.toDual_lt_toDual, OrderDual.forall, OrderDual.toDual_le_toDual]; tauto

/-! #### Subconfiguration restriction, mirror reflection, and `OrderIso` transport -/

lemma Configuration.restrict_isCap_iff {S : Configuration V} {S' C : Finset V} :
    (S.restrict S').IsCap C ↔ C ⊆ S' ∧ S.IsCap C :=
  ⟨fun ⟨hne, hsub, h3⟩ ↦ by
     rw [restrict_verts, Finset.subset_inter_iff] at hsub
     exact ⟨hsub.2, hne, hsub.1, fun _ _ _ ht ↦ (h3 ht).2⟩,
   fun ⟨hCS', hne, hCS, h3⟩ ↦ ⟨hne, Finset.subset_inter hCS hCS',
     fun _ _ _ ht ↦ ⟨subset_triple (hCS' ht.1) (hCS' ht.2.1) (hCS' ht.2.2.1), h3 ht⟩⟩⟩

lemma Configuration.restrict_isCup_iff {S : Configuration V} {S' C : Finset V} :
    (S.restrict S').IsCup C ↔ C ⊆ S' ∧ S.IsCup C :=
  ⟨fun ⟨hne, hsub, h3⟩ ↦ by
     rw [restrict_verts, Finset.subset_inter_iff] at hsub
     exact ⟨hsub.2, hne, hsub.1, fun _ _ _ ht ↦ (restrict_isThreeCup_iff.mp (h3 ht)).2⟩,
   fun ⟨hCS', hne, hCS, h3⟩ ↦ ⟨hne, Finset.subset_inter hCS hCS', fun _ _ _ ht ↦
     restrict_isThreeCup_iff.mpr ⟨subset_triple (hCS' ht.1) (hCS' ht.2.1) (hCS' ht.2.2.1), h3 ht⟩⟩⟩

lemma Configuration.restrict_isACap_iff {S : Configuration V} {S' C : Finset V} {a : ℕ} :
    (S.restrict S').IsACap a C ↔ C ⊆ S' ∧ S.IsACap a C := by
  rw [isACap_iff, isACap_iff, restrict_isCap_iff, and_assoc]
lemma Configuration.restrict_isACup_iff {S : Configuration V} {S' C : Finset V} {a : ℕ} :
    (S.restrict S').IsACup a C ↔ C ⊆ S' ∧ S.IsACup a C := by
  rw [isACup_iff, isACup_iff, restrict_isCup_iff, and_assoc]
lemma Configuration.restrict_isCapFromTo_iff {S : Configuration V} {S' C : Finset V}
    {a : ℕ} {x y : V} : (S.restrict S').IsCapFromTo a x y C ↔ C ⊆ S' ∧ S.IsCapFromTo a x y C := by
  rw [isCapFromTo_iff, isCapFromTo_iff, restrict_isACap_iff, and_assoc]
lemma Configuration.restrict_isCupFromTo_iff {S : Configuration V} {S' C : Finset V}
    {a : ℕ} {x y : V} : (S.restrict S').IsCupFromTo a x y C ↔ C ⊆ S' ∧ S.IsCupFromTo a x y C := by
  rw [isCupFromTo_iff, isCupFromTo_iff, restrict_isACup_iff, and_assoc]

lemma Configuration.op_isCap_finsetOp_iff {S : Configuration V} {C : Finset V} :
    S.op.IsCap (finsetOp C) ↔ S.IsCap C := by
  rw [isCap_iff, isCap_iff, nonempty_finsetOp, op_verts, finsetOp_subset_finsetOp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y z ht ↦ ?_, fun h x y z ht ↦ ?_⟩
  · have hcap := h (isConsecutiveTriple_finsetOp_iff.mpr ht)
    rwa [finsetOp_triple, op_isThreeCap_finsetOp] at hcap
  · rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← OrderDual.toDual_ofDual z]
      at ht ⊢
    rw [finsetOp_triple, op_isThreeCap_finsetOp]; exact h (isConsecutiveTriple_finsetOp_iff.mp ht)

lemma Configuration.op_isCup_finsetOp_iff {S : Configuration V} {C : Finset V} :
    S.op.IsCup (finsetOp C) ↔ S.IsCup C := by
  rw [isCup_iff, isCup_iff, nonempty_finsetOp, op_verts, finsetOp_subset_finsetOp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y z ht ↦ ?_, fun h x y z ht ↦ ?_⟩
  · have hcup := h (isConsecutiveTriple_finsetOp_iff.mpr ht)
    rwa [finsetOp_triple, op_isThreeCup_finsetOp] at hcup
  · rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← OrderDual.toDual_ofDual z]
      at ht ⊢
    rw [finsetOp_triple, op_isThreeCup_finsetOp]; exact h (isConsecutiveTriple_finsetOp_iff.mp ht)

lemma Configuration.op_isACap_finsetOp_iff {S : Configuration V} {a : ℕ} {C : Finset V} :
    S.op.IsACap a (finsetOp C) ↔ S.IsACap a C := by
  rw [isACap_iff, isACap_iff, op_isCap_finsetOp_iff, card_finsetOp]
lemma Configuration.op_isACup_finsetOp_iff {S : Configuration V} {a : ℕ} {C : Finset V} :
    S.op.IsACup a (finsetOp C) ↔ S.IsACup a C := by
  rw [isACup_iff, isACup_iff, op_isCup_finsetOp_iff, card_finsetOp]

lemma Configuration.op_isCapFromTo_finsetOp_iff {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} :
    S.op.IsCapFromTo a (OrderDual.toDual y) (OrderDual.toDual x) (finsetOp C) ↔
      S.IsCapFromTo a x y C := by
  rw [isCapFromTo_iff, isCapFromTo_iff, op_isACap_finsetOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmin, hmax⟩ ↦ ?_, fun ⟨hne, hmin, hmax⟩ ↦ ?_⟩
  · rw [min'_finsetOp, OrderDual.toDual_inj] at hmin
    rw [max'_finsetOp, OrderDual.toDual_inj] at hmax
    exact ⟨nonempty_finsetOp.mp hne, hmax, hmin⟩
  · exact ⟨nonempty_finsetOp.mpr hne, by rw [min'_finsetOp, hmax], by rw [max'_finsetOp, hmin]⟩

lemma Configuration.op_isCupFromTo_finsetOp_iff {S : Configuration V} {a : ℕ} {x y : V}
    {C : Finset V} :
    S.op.IsCupFromTo a (OrderDual.toDual y) (OrderDual.toDual x) (finsetOp C) ↔
      S.IsCupFromTo a x y C := by
  rw [isCupFromTo_iff, isCupFromTo_iff, op_isACup_finsetOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmin, hmax⟩ ↦ ?_, fun ⟨hne, hmin, hmax⟩ ↦ ?_⟩
  · rw [min'_finsetOp, OrderDual.toDual_inj] at hmin
    rw [max'_finsetOp, OrderDual.toDual_inj] at hmax
    exact ⟨nonempty_finsetOp.mp hne, hmax, hmin⟩
  · exact ⟨nonempty_finsetOp.mpr hne, by rw [min'_finsetOp, hmax], by rw [max'_finsetOp, hmin]⟩

lemma Configuration.op_isCupEndingAt_finsetOp_iff {S : Configuration V} {x : V}
    {C : Finset V} :
    S.op.IsCupEndingAt (OrderDual.toDual x) (finsetOp C) ↔ S.IsCupStartingAt x C := by
  rw [isCupEndingAt_iff, isCupStartingAt_iff, op_isCup_finsetOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmax⟩ ↦ ?_, fun ⟨hne, hmin⟩ ↦ ?_⟩
  · rw [max'_finsetOp, OrderDual.toDual_inj] at hmax; exact ⟨nonempty_finsetOp.mp hne, hmax⟩
  · exact ⟨nonempty_finsetOp.mpr hne, by rw [max'_finsetOp, hmin]⟩

lemma Configuration.op_isCupStartingAt_finsetOp_iff {S : Configuration V} {x : V}
    {C : Finset V} :
    S.op.IsCupStartingAt (OrderDual.toDual x) (finsetOp C) ↔ S.IsCupEndingAt x C := by
  rw [isCupStartingAt_iff, isCupEndingAt_iff, op_isCup_finsetOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hmin⟩ ↦ ?_, fun ⟨hne, hmax⟩ ↦ ?_⟩
  · rw [min'_finsetOp, OrderDual.toDual_inj] at hmin; exact ⟨nonempty_finsetOp.mp hne, hmin⟩
  · exact ⟨nonempty_finsetOp.mpr hne, by rw [min'_finsetOp, hmax]⟩

private lemma map_triple_orderIso (e : V ≃o W) (x y z : V) :
    ({e x, e y, e z} : Finset W) = ({x, y, z} : Finset V).map e.toEquiv.toEmbedding := by
  classical ext w; simp

lemma Configuration.mapOrderIso_isCap_map_iff (e : V ≃o W) {S : Configuration V}
    {C : Finset V} : (S.mapOrderIso e).IsCap (C.map e.toEquiv.toEmbedding) ↔ S.IsCap C := by
  rw [isCap_iff, isCap_iff, Finset.map_nonempty, mapOrderIso_verts, Finset.map_subset_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y z ht ↦ ?_, fun h x y z ht ↦ ?_⟩
  · have hcap := h ((isConsecutiveTriple_mapOrderIso_iff e).mpr ht)
    rwa [map_triple_orderIso, mapOrderIso_isThreeCap_map] at hcap
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z] at ht ⊢
    rw [map_triple_orderIso, mapOrderIso_isThreeCap_map]
    exact h ((isConsecutiveTriple_mapOrderIso_iff e).mp ht)

lemma Configuration.mapOrderIso_isCup_map_iff (e : V ≃o W) {S : Configuration V}
    {C : Finset V} : (S.mapOrderIso e).IsCup (C.map e.toEquiv.toEmbedding) ↔ S.IsCup C := by
  rw [isCup_iff, isCup_iff, Finset.map_nonempty, mapOrderIso_verts, Finset.map_subset_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y z ht ↦ ?_, fun h x y z ht ↦ ?_⟩
  · have hcup := h ((isConsecutiveTriple_mapOrderIso_iff e).mpr ht)
    rwa [map_triple_orderIso, mapOrderIso_isThreeCup_map] at hcup
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z] at ht ⊢
    rw [map_triple_orderIso, mapOrderIso_isThreeCup_map]
    exact h ((isConsecutiveTriple_mapOrderIso_iff e).mp ht)

lemma Configuration.mapOrderIso_isACap_map_iff (e : V ≃o W) {S : Configuration V} {a : ℕ}
    {C : Finset V} : (S.mapOrderIso e).IsACap a (C.map e.toEquiv.toEmbedding) ↔ S.IsACap a C := by
  rw [isACap_iff, isACap_iff, mapOrderIso_isCap_map_iff, Finset.card_map]
lemma Configuration.mapOrderIso_isACup_map_iff (e : V ≃o W) {S : Configuration V} {a : ℕ}
    {C : Finset V} : (S.mapOrderIso e).IsACup a (C.map e.toEquiv.toEmbedding) ↔ S.IsACup a C := by
  rw [isACup_iff, isACup_iff, mapOrderIso_isCup_map_iff, Finset.card_map]

private lemma min'_map_orderIso (e : V ≃o W) {C : Finset V} (h : C.Nonempty) :
    (C.map e.toEquiv.toEmbedding).min' (Finset.map_nonempty.mpr h) = e (C.min' h) := by
  refine (Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_map_of_mem _ (C.min'_mem h), fun w hw ↦ ?_⟩
  rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩; exact e.le_iff_le.mpr (C.min'_le u hu)

private lemma max'_map_orderIso (e : V ≃o W) {C : Finset V} (h : C.Nonempty) :
    (C.map e.toEquiv.toEmbedding).max' (Finset.map_nonempty.mpr h) = e (C.max' h) := by
  refine (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_map_of_mem _ (C.max'_mem h), fun w hw ↦ ?_⟩
  rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩; exact e.le_iff_le.mpr (C.le_max' u hu)

lemma Configuration.mapOrderIso_isCapFromTo_map_iff (e : V ≃o W) {S : Configuration V}
    {a : ℕ} {x y : V} {C : Finset V} :
    (S.mapOrderIso e).IsCapFromTo a (e x) (e y) (C.map e.toEquiv.toEmbedding) ↔
      S.IsCapFromTo a x y C := by
  rw [isCapFromTo_iff, isCapFromTo_iff, mapOrderIso_isACap_map_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hne, hmin, hmax⟩; have hc := Finset.map_nonempty.mp hne
    rw [min'_map_orderIso e hc, e.eq_iff_eq] at hmin
    rw [max'_map_orderIso e hc, e.eq_iff_eq] at hmax; exact ⟨hc, hmin, hmax⟩
  · rintro ⟨hc, rfl, rfl⟩
    exact ⟨Finset.map_nonempty.mpr hc, min'_map_orderIso e hc, max'_map_orderIso e hc⟩

lemma Configuration.mapOrderIso_isCupFromTo_map_iff (e : V ≃o W) {S : Configuration V}
    {a : ℕ} {x y : V} {C : Finset V} :
    (S.mapOrderIso e).IsCupFromTo a (e x) (e y) (C.map e.toEquiv.toEmbedding) ↔
      S.IsCupFromTo a x y C := by
  rw [isCupFromTo_iff, isCupFromTo_iff, mapOrderIso_isACup_map_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hne, hmin, hmax⟩; have hc := Finset.map_nonempty.mp hne
    rw [min'_map_orderIso e hc, e.eq_iff_eq] at hmin
    rw [max'_map_orderIso e hc, e.eq_iff_eq] at hmax; exact ⟨hc, hmin, hmax⟩
  · rintro ⟨hc, rfl, rfl⟩
    exact ⟨Finset.map_nonempty.mpr hc, min'_map_orderIso e hc, max'_map_orderIso e hc⟩

/-! #### Extensions, peeling, truncations, and gluing -/

private lemma consecutiveTriple_insert_left {C : Finset V} {p x y z : V}
    (hne : C.Nonempty) (hp : p < C.min' hne) (ht : IsConsecutiveTriple (insert p C) x y z) :
    (x = p ∧ StartsWithEdge y z C) ∨ IsConsecutiveTriple C x y z := by
  rcases ht with ⟨hx, hy, hz, hxy, hyz, hno1, hno2⟩
  have hyC : y ∈ C := (Finset.mem_insert.mp hy).elim (fun h ↦ (Finset.mem_insert.mp hx).elim
    (fun h' ↦ (lt_irrefl _ (h' ▸ h ▸ hxy)).elim)
    (fun hxC ↦ (lt_asymm (h ▸ hxy) (hp.trans_le (C.min'_le x hxC))).elim)) id
  have hzC : z ∈ C := (Finset.mem_insert.mp hz).elim
    (fun h ↦ (lt_asymm (h ▸ hyz) (hp.trans_le (C.min'_le y hyC))).elim) id
  rcases Finset.mem_insert.mp hx with rfl | hxC
  · left
    have hle : ∀ w ∈ C, y ≤ w := fun w hw ↦ by
      by_contra hlt; push Not at hlt
      exact hno1 w (Finset.mem_insert_of_mem hw) ⟨hp.trans_le (C.min'_le w hw), hlt⟩
    refine ⟨rfl, hyC, hzC, hyz, hle, fun w hw hwne ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact hno2 w (Finset.mem_insert_of_mem hw) ⟨lt_of_le_of_ne (hle w hw) hwne.symm, hlt⟩
  · exact .inr ⟨hxC, hyC, hzC, hxy, hyz, fun w hw ↦ hno1 w (Finset.mem_insert_of_mem hw),
      fun w hw ↦ hno2 w (Finset.mem_insert_of_mem hw)⟩

private lemma consecutiveTriple_insert_right {C : Finset V} {p x y z : V}
    (hne : C.Nonempty) (hp : C.max' hne < p) (ht : IsConsecutiveTriple (insert p C) x y z) :
    (z = p ∧ EndsWithEdge x y C) ∨ IsConsecutiveTriple C x y z := by
  have hop : (finsetOp C).Nonempty := nonempty_finsetOp.mpr hne
  have hp' : OrderDual.toDual p < (finsetOp C).min' hop := by
    rw [min'_finsetOp, OrderDual.toDual_lt_toDual]; exact hp
  have ht' : IsConsecutiveTriple (insert (OrderDual.toDual p) (finsetOp C))
      (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) := by
    rw [← finsetOp_insert, isConsecutiveTriple_finsetOp_iff]; exact ht
  rcases consecutiveTriple_insert_left hop hp' ht' with ⟨hz, hstart⟩ | htC
  · exact .inl ⟨OrderDual.toDual_inj.mp hz, startsWithEdge_finsetOp_iff.mp hstart⟩
  · exact .inr (isConsecutiveTriple_finsetOp_iff.mp htC)

lemma card_insert_of_lt_min' {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : p < C.min' hne) : (insert p C).card = C.card + 1 :=
  Finset.card_insert_of_notMem fun hmem ↦ lt_irrefl p (hp.trans_le (C.min'_le p hmem))
lemma card_insert_of_max'_lt {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : C.max' hne < p) : (insert p C).card = C.card + 1 :=
  Finset.card_insert_of_notMem fun hmem ↦ lt_irrefl p ((C.le_max' p hmem).trans_lt hp)
lemma min'_insert_of_lt_min' {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : p < C.min' hne) (hi : (insert p C).Nonempty) :
    (insert p C).min' hi = p :=
  (Finset.min'_eq_iff _ hi p).mpr ⟨Finset.mem_insert_self p C, fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ h.symm.le) (fun hwC ↦ hp.le.trans (C.min'_le w hwC))⟩
lemma max'_insert_of_lt_min' {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : p < C.min' hne) (hi : (insert p C).Nonempty) :
    (insert p C).max' hi = C.max' hne :=
  (Finset.max'_eq_iff _ hi _).mpr ⟨Finset.mem_insert_of_mem (C.max'_mem hne), fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hp.le.trans (Finset.min'_le_max' C hne))
      (C.le_max' w)⟩
lemma min'_insert_of_max'_lt {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : C.max' hne < p) (hi : (insert p C).Nonempty) :
    (insert p C).min' hi = C.min' hne :=
  (Finset.min'_eq_iff _ hi _).mpr ⟨Finset.mem_insert_of_mem (C.min'_mem hne), fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ (Finset.min'_le_max' C hne).trans hp.le)
      (C.min'_le w)⟩
lemma max'_insert_of_max'_lt {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : C.max' hne < p) (hi : (insert p C).Nonempty) :
    (insert p C).max' hi = p :=
  (Finset.max'_eq_iff _ hi p).mpr ⟨Finset.mem_insert_self p C, fun w hw ↦
    (Finset.mem_insert.mp hw).elim le_of_eq (fun hwC ↦ (C.le_max' w hwC).trans hp.le)⟩
lemma startsWithEdge_insert_left {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : p < C.min' hne) : StartsWithEdge p (C.min' hne) (insert p C) :=
  ⟨Finset.mem_insert_self p C, Finset.mem_insert_of_mem (C.min'_mem hne), hp,
    fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h.symm.le)
      (fun hwC ↦ hp.le.trans (C.min'_le w hwC)),
    fun w hw hwne ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ (hwne h).elim) (C.min'_le w)⟩
lemma endsWithEdge_insert_right {C : Finset V} {p : V}
    (hne : C.Nonempty) (hp : C.max' hne < p) : EndsWithEdge (C.max' hne) p (insert p C) :=
  ⟨Finset.mem_insert_of_mem (C.max'_mem hne), Finset.mem_insert_self p C, hp,
    fun w hw ↦ (Finset.mem_insert.mp hw).elim le_of_eq (fun hwC ↦ (C.le_max' w hwC).trans hp.le),
    fun w hw hwne ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ (hwne h).elim) (C.le_max' w)⟩

/-- Extending a cup `C` on the left by `p < C.min'` yields a cup `insert p C` provided `p` forms an
ordered 3-cup with any starting edge of `C`. -/
lemma Configuration.IsCup.insert_left {S : Configuration V} {C : Finset V} {p : V}
    (hC : S.IsCup C) (hp_mem : p ∈ S.verts) (hne : C.Nonempty) (hp_lt : p < C.min' hne)
    (hext : ∀ q r : V, StartsWithEdge q r C → S.IsOrderedCup3 p q r) : S.IsCup (insert p C) :=
  ⟨Finset.insert_nonempty p C, Finset.insert_subset_iff.mpr ⟨hp_mem, hC.subset⟩, fun _ _ _ ht ↦
    (consecutiveTriple_insert_left hne hp_lt ht).elim
      (fun ⟨hx, hs⟩ ↦ hx ▸ (hext _ _ hs).2.2.2.2.2) (fun htC ↦ hC.2.2 htC)⟩

/-- Extending a cap `C` on the left by `p < C.min'` yields a cap `insert p C` provided `p` forms an
ordered 3-cap with any starting edge of `C`. -/
lemma Configuration.IsCap.insert_left {S : Configuration V} {C : Finset V} {p : V}
    (hC : S.IsCap C) (hp_mem : p ∈ S.verts) (hne : C.Nonempty) (hp_lt : p < C.min' hne)
    (hext : ∀ q r : V, StartsWithEdge q r C → S.IsOrderedCap3 p q r) : S.IsCap (insert p C) :=
  ⟨Finset.insert_nonempty p C, Finset.insert_subset_iff.mpr ⟨hp_mem, hC.subset⟩, fun _ _ _ ht ↦
    (consecutiveTriple_insert_left hne hp_lt ht).elim
      (fun ⟨hx, hs⟩ ↦ hx ▸ (hext _ _ hs).2.2.2.2.2) (fun htC ↦ hC.2.2 htC)⟩

/-- Extending a cup `C` on the right by `p > C.max'` yields a cup `insert p C` provided `p` forms
an ordered 3-cup with any ending edge of `C`. -/
lemma Configuration.IsCup.insert_right {S : Configuration V} {C : Finset V} {p : V}
    (hC : S.IsCup C) (hp_mem : p ∈ S.verts) (hne : C.Nonempty) (hp_gt : C.max' hne < p)
    (hext : ∀ u v : V, EndsWithEdge u v C → S.IsOrderedCup3 u v p) : S.IsCup (insert p C) :=
  ⟨Finset.insert_nonempty p C, Finset.insert_subset_iff.mpr ⟨hp_mem, hC.subset⟩, fun _ _ _ ht ↦
    (consecutiveTriple_insert_right hne hp_gt ht).elim
      (fun ⟨hz, he⟩ ↦ hz ▸ (hext _ _ he).2.2.2.2.2) (fun htC ↦ hC.2.2 htC)⟩

/-- Extending a cap `C` on the right by `p > C.max'` yields a cap `insert p C` provided `p` forms
an ordered 3-cap with any ending edge of `C`. -/
lemma Configuration.IsCap.insert_right {S : Configuration V} {C : Finset V} {p : V}
    (hC : S.IsCap C) (hp_mem : p ∈ S.verts) (hne : C.Nonempty) (hp_gt : C.max' hne < p)
    (hext : ∀ u v : V, EndsWithEdge u v C → S.IsOrderedCap3 u v p) : S.IsCap (insert p C) :=
  ⟨Finset.insert_nonempty p C, Finset.insert_subset_iff.mpr ⟨hp_mem, hC.subset⟩, fun _ _ _ ht ↦
    (consecutiveTriple_insert_right hne hp_gt ht).elim
      (fun ⟨hz, he⟩ ↦ hz ▸ (hext _ _ he).2.2.2.2.2) (fun htC ↦ hC.2.2 htC)⟩

private lemma consecutiveTriple_of_erase_min' {C : Finset V} {x y z : V}
    (hne : C.Nonempty) (ht : IsConsecutiveTriple (C.erase (C.min' hne)) x y z) :
    IsConsecutiveTriple C x y z := by
  rcases ht with ⟨hx, hy, hz, hxy, hyz, hno1, hno2⟩
  refine ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, Finset.mem_of_mem_erase hz,
    hxy, hyz, fun w hw h ↦ hno1 w (Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl _
      ((C.min'_le x (Finset.mem_of_mem_erase hx)).trans_lt (heq ▸ h.1)), hw⟩) h,
    fun w hw h ↦ hno2 w (Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl _
      ((C.min'_le y (Finset.mem_of_mem_erase hy)).trans_lt (heq ▸ h.1)), hw⟩) h⟩

private lemma consecutiveTriple_of_erase_max' {C : Finset V} {x y z : V}
    (hne : C.Nonempty) (ht : IsConsecutiveTriple (C.erase (C.max' hne)) x y z) :
    IsConsecutiveTriple C x y z := by
  have hop : (finsetOp C).Nonempty := nonempty_finsetOp.mpr hne
  have ht' : IsConsecutiveTriple ((finsetOp C).erase ((finsetOp C).min' hop))
      (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) := by
    rw [min'_finsetOp, ← finsetOp_erase, isConsecutiveTriple_finsetOp_iff]; exact ht
  exact isConsecutiveTriple_finsetOp_iff.mp (consecutiveTriple_of_erase_min' hop ht')

private lemma min'_erase_min'_of_startsWithEdge {C : Finset V} {x v : V}
    (hne : C.Nonempty) (hstart : StartsWithEdge x v C) :
    ∃ hne' : (C.erase (C.min' hne)).Nonempty,
      (C.erase (C.min' hne)).min' hne' = v ∧ (C.erase (C.min' hne)).max' hne' = C.max' hne := by
  have hx : C.min' hne = x := hstart.min'_eq hne
  have hv_mem : v ∈ C.erase (C.min' hne) :=
    hx ▸ Finset.mem_erase.mpr ⟨hstart.2.2.1.ne', hstart.2.1⟩
  have hne' : (C.erase (C.min' hne)).Nonempty := ⟨v, hv_mem⟩
  refine ⟨hne', (Finset.min'_eq_iff _ hne' v).mpr ⟨hv_mem, fun w hw ↦ ?_⟩,
    (Finset.max'_eq_iff _ hne' _).mpr ⟨Finset.mem_erase.mpr
      ⟨hx ▸ ne_of_gt (hstart.2.2.1.trans_le (C.le_max' v hstart.2.1)), C.max'_mem hne⟩,
      fun w hw ↦ C.le_max' w (Finset.mem_of_mem_erase hw)⟩⟩
  rw [hx, Finset.mem_erase] at hw; exact hstart.2.2.2.2 w hw.2 hw.1

private lemma max'_erase_max'_of_endsWithEdge {C : Finset V} {u y : V}
    (hne : C.Nonempty) (hend : EndsWithEdge u y C) :
    ∃ hne' : (C.erase (C.max' hne)).Nonempty,
      (C.erase (C.max' hne)).min' hne' = C.min' hne ∧ (C.erase (C.max' hne)).max' hne' = u := by
  have hy : C.max' hne = y := hend.max'_eq hne
  have hu_mem : u ∈ C.erase (C.max' hne) :=
    hy ▸ Finset.mem_erase.mpr ⟨hend.2.2.1.ne, hend.1⟩
  have hne' : (C.erase (C.max' hne)).Nonempty := ⟨u, hu_mem⟩
  refine ⟨hne', (Finset.min'_eq_iff _ hne' _).mpr ⟨Finset.mem_erase.mpr
      ⟨hy ▸ ne_of_lt ((C.min'_le u hend.1).trans_lt hend.2.2.1), C.min'_mem hne⟩,
      fun w hw ↦ C.min'_le w (Finset.mem_of_mem_erase hw)⟩,
    (Finset.max'_eq_iff _ hne' u).mpr ⟨hu_mem, fun w hw ↦ ?_⟩⟩
  rw [hy, Finset.mem_erase] at hw; exact hend.2.2.2.2 w hw.2 hw.1

/-- Peeling the minimum vertex from an `a`-cup `C` (`2 ≤ a`) produces an `(a - 1)`-cup starting at
the second vertex `v` (`StartsWithEdge (C.min' hne) v C`). -/
lemma Configuration.IsCup.erase_min {S : Configuration V} {a : ℕ} {C : Finset V}
    (hC : S.IsACup a C) (ha : 2 ≤ a) (hne : C.Nonempty) :
    ∃ v : V, StartsWithEdge (C.min' hne) v C ∧
      S.IsCupFromTo (a - 1) v (C.max' hne) (C.erase (C.min' hne)) := by
  have h2 : 2 ≤ C.card := hC.2 ▸ ha; have hstart := startsWithEdge_min'_secondPt h2
  rcases min'_erase_min'_of_startsWithEdge hne hstart with ⟨hne', hmin', hmax'⟩
  exact ⟨secondPt C h2, hstart, ⟨⟨hne', (Finset.erase_subset _ _).trans hC.1.subset,
    fun _ _ _ ht ↦ hC.1.2.2 (consecutiveTriple_of_erase_min' hne ht)⟩,
    by rw [Finset.card_erase_of_mem (C.min'_mem hne), hC.2]⟩, hne', hmin', hmax'⟩

/-- Peeling the maximum vertex from an `a`-cup `C` (`2 ≤ a`) produces an `(a - 1)`-cup ending at
the penultimate vertex `u` (`EndsWithEdge u (C.max' hne) C`). -/
lemma Configuration.IsCup.erase_max {S : Configuration V} {a : ℕ} {C : Finset V}
    (hC : S.IsACup a C) (ha : 2 ≤ a) (hne : C.Nonempty) :
    ∃ u : V, EndsWithEdge u (C.max' hne) C ∧
      S.IsCupFromTo (a - 1) (C.min' hne) u (C.erase (C.max' hne)) := by
  have h2 : 2 ≤ C.card := hC.2 ▸ ha; have hend := endsWithEdge_penultPt_max' h2
  rcases max'_erase_max'_of_endsWithEdge hne hend with ⟨hne', hmin', hmax'⟩
  exact ⟨penultPt C h2, hend, ⟨⟨hne', (Finset.erase_subset _ _).trans hC.1.subset,
    fun _ _ _ ht ↦ hC.1.2.2 (consecutiveTriple_of_erase_max' hne ht)⟩,
    by rw [Finset.card_erase_of_mem (C.max'_mem hne), hC.2]⟩, hne', hmin', hmax'⟩

/-- Peeling the minimum vertex from an `a`-cap `C` (`2 ≤ a`) produces an `(a - 1)`-cap starting at
the second vertex `v`. -/
lemma Configuration.IsCap.erase_min {S : Configuration V} {a : ℕ} {C : Finset V}
    (hC : S.IsACap a C) (ha : 2 ≤ a) (hne : C.Nonempty) :
    ∃ v : V, StartsWithEdge (C.min' hne) v C ∧
      S.IsCapFromTo (a - 1) v (C.max' hne) (C.erase (C.min' hne)) := by
  have h2 : 2 ≤ C.card := hC.2 ▸ ha; have hstart := startsWithEdge_min'_secondPt h2
  rcases min'_erase_min'_of_startsWithEdge hne hstart with ⟨hne', hmin', hmax'⟩
  exact ⟨secondPt C h2, hstart, ⟨⟨hne', (Finset.erase_subset _ _).trans hC.1.subset,
    fun _ _ _ ht ↦ hC.1.2.2 (consecutiveTriple_of_erase_min' hne ht)⟩,
    by rw [Finset.card_erase_of_mem (C.min'_mem hne), hC.2]⟩, hne', hmin', hmax'⟩

/-- Peeling the maximum vertex from an `a`-cap `C` (`2 ≤ a`) produces an `(a - 1)`-cap ending at
the penultimate vertex `u`. -/
lemma Configuration.IsCap.erase_max {S : Configuration V} {a : ℕ} {C : Finset V}
    (hC : S.IsACap a C) (ha : 2 ≤ a) (hne : C.Nonempty) :
    ∃ u : V, EndsWithEdge u (C.max' hne) C ∧
      S.IsCapFromTo (a - 1) (C.min' hne) u (C.erase (C.max' hne)) := by
  have h2 : 2 ≤ C.card := hC.2 ▸ ha; have hend := endsWithEdge_penultPt_max' h2
  rcases max'_erase_max'_of_endsWithEdge hne hend with ⟨hne', hmin', hmax'⟩
  exact ⟨penultPt C h2, hend, ⟨⟨hne', (Finset.erase_subset _ _).trans hC.1.subset,
    fun _ _ _ ht ↦ hC.1.2.2 (consecutiveTriple_of_erase_max' hne ht)⟩,
    by rw [Finset.card_erase_of_mem (C.max'_mem hne), hC.2]⟩, hne', hmin', hmax'⟩

/-- Any cup `C` starting at `q` with `1 ≤ k ≤ C.card` contains a prefix `k`-cup `C' ⊆ C` starting
at `q` (and preserving any starting edge of `C` when `2 ≤ k`). -/
lemma Configuration.IsCup.exists_prefix_of_le {S : Configuration V} {C : Finset V} {q : V} {k : ℕ}
    (hC : S.IsCupStartingAt q C) (hk1 : 1 ≤ k) (hkc : k ≤ C.card) :
    ∃ C' ⊆ C, S.IsACup k C' ∧ S.IsCupStartingAt q C' ∧
      (2 ≤ k → ∀ r : V, StartsWithEdge q r C → StartsWithEdge q r C') := by
  classical
  rcases hC with ⟨hcup, hne, hmin⟩
  let e : Fin k ↪o V := (Fin.castLEOrderEmb hkc).trans (C.orderEmbOfFin rfl)
  let C' : Finset V := Finset.univ.map e.toEmbedding
  have hsub : C' ⊆ C := fun w hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem C rfl (Fin.castLE hkc i)
  have hcard : C'.card = k := by simp [C']
  have hne' : C'.Nonempty := Finset.card_pos.mp (by omega)
  have h0 : e ⟨0, by omega⟩ = q := by
    change C.orderEmbOfFin rfl ⟨0, by omega⟩ = q
    rw [Finset.orderEmbOfFin_zero rfl (by omega), hmin]
  have hmin' : C'.min' hne' = q := (Finset.min'_eq_iff C' hne' q).mpr
    ⟨h0 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _), fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩; exact h0 ▸ e.le_iff_le.mpr (Nat.zero_le _)⟩
  have hcup' : S.IsCup C' := by
    refine ⟨hne', hsub.trans hcup.subset, fun x y z ⟨hx, hy, hz, hxy, hyz, hno1, hno2⟩ ↦ ?_⟩
    rcases Finset.mem_map.mp hx with ⟨ix, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨iy, _, rfl⟩
    rcases Finset.mem_map.mp hz with ⟨iz, _, rfl⟩
    refine hcup.2.2 ⟨hsub hx, hsub hy, hsub hz, hxy, hyz, ?_, ?_⟩ <;> intro w hw ⟨hw1, hw2⟩
    · have hw' : w ∈ Set.range (C.orderEmbOfFin rfl) := by simpa using hw
      rcases hw' with ⟨jw, rfl⟩; have : (jw : ℕ) < iy := (C.orderEmbOfFin rfl).lt_iff_lt.mp hw2
      exact hno1 (e ⟨jw, by omega⟩) (Finset.mem_map_of_mem _ (Finset.mem_univ _)) ⟨hw1, hw2⟩
    · have hw' : w ∈ Set.range (C.orderEmbOfFin rfl) := by simpa using hw
      rcases hw' with ⟨jw, rfl⟩; have : (jw : ℕ) < iz := (C.orderEmbOfFin rfl).lt_iff_lt.mp hw2
      exact hno2 (e ⟨jw, by omega⟩) (Finset.mem_map_of_mem _ (Finset.mem_univ _)) ⟨hw1, hw2⟩
  refine ⟨C', hsub, ⟨hcup', hcard⟩, ⟨hcup', hne', hmin'⟩, fun hk2 r hstart ↦ ?_⟩
  have h2C : 2 ≤ C.card := by omega
  have hcanon := startsWithEdge_min'_secondPt h2C; rw [hmin] at hcanon
  obtain ⟨_, rfl⟩ := hstart.unique hcanon
  have hr_mem : secondPt C h2C ∈ C' :=
    Finset.mem_map_of_mem e.toEmbedding (Finset.mem_univ ⟨1, by omega⟩)
  exact ⟨hmin' ▸ C'.min'_mem hne', hr_mem, hcanon.2.2.1, fun w hw ↦ hcanon.2.2.2.1 w (hsub hw),
    fun w hw hwne ↦ hcanon.2.2.2.2 w (hsub hw) hwne⟩

/-- Any cup `C` ending at `p` with `1 ≤ k ≤ C.card` contains a suffix `k`-cup `C' ⊆ C` ending at
`p` (and preserving any ending edge of `C` when `2 ≤ k`). -/
lemma Configuration.IsCup.exists_suffix_of_le {S : Configuration V} {C : Finset V} {p : V} {k : ℕ}
    (hC : S.IsCupEndingAt p C) (hk1 : 1 ≤ k) (hkc : k ≤ C.card) :
    ∃ C' ⊆ C, S.IsACup k C' ∧ S.IsCupEndingAt p C' ∧
      (2 ≤ k → ∀ u : V, EndsWithEdge u p C → EndsWithEdge u p C') := by
  have hop : S.op.IsCupStartingAt (OrderDual.toDual p) (finsetOp C) :=
    S.op_isCupStartingAt_finsetOp_iff.mpr hC
  rcases Configuration.IsCup.exists_prefix_of_le hop hk1 (by simpa using hkc) with
    ⟨D, hDsub, hDcup, hDstart, hDedge⟩
  let C' : Finset V := D.map OrderDual.ofDual.toEmbedding
  have hDC' : finsetOp C' = D := by ext x; simp [C', finsetOp]
  refine ⟨C', finsetOp_subset_finsetOp.mp (hDC' ▸ hDsub),
    S.op_isACup_finsetOp_iff.mp (hDC' ▸ hDcup),
    S.op_isCupStartingAt_finsetOp_iff.mp (hDC' ▸ hDstart), fun hk2 u hend ↦ ?_⟩
  rw [← startsWithEdge_finsetOp_iff, hDC']
  exact hDedge hk2 (OrderDual.toDual u) (startsWithEdge_finsetOp_iff.mpr hend)

private lemma consecutiveTriple_union_of_shared {C₁ C₂ : Finset V} {q x y z : V}
    (h₁ : C₁.Nonempty) (hmax₁ : C₁.max' h₁ = q) (h₂ : C₂.Nonempty) (hmin₂ : C₂.min' h₂ = q)
    (ht : IsConsecutiveTriple (C₁ ∪ C₂) x y z) :
    IsConsecutiveTriple C₁ x y z ∨ IsConsecutiveTriple C₂ x y z ∨
      (y = q ∧ EndsWithEdge x q C₁ ∧ StartsWithEdge q z C₂) := by
  have hle₁ : ∀ w ∈ C₁, w ≤ q := fun w hw ↦ hmax₁ ▸ C₁.le_max' w hw
  have hle₂ : ∀ w ∈ C₂, q ≤ w := fun w hw ↦ hmin₂ ▸ C₂.min'_le w hw
  have hq₁ : q ∈ C₁ := hmax₁ ▸ C₁.max'_mem h₁; have hq₂ : q ∈ C₂ := hmin₂ ▸ C₂.min'_mem h₂
  rcases ht with ⟨hx, hy, hz, hxy, hyz, hno1, hno2⟩
  rcases lt_trichotomy y q with hy_lt | rfl | hy_gt
  · left
    have hy₁ : y ∈ C₁ := (Finset.mem_union.mp hy).elim id fun h ↦
      (lt_irrefl _ (hy_lt.trans_le (hle₂ y h))).elim
    have hx₁ : x ∈ C₁ := (Finset.mem_union.mp hx).elim id fun h ↦
      (lt_irrefl _ ((hxy.trans hy_lt).trans_le (hle₂ x h))).elim
    have hz₁ : z ∈ C₁ := (Finset.mem_union.mp hz).elim id fun h ↦
      (eq_or_lt_of_le (hle₂ z h)).elim (· ▸ hq₁) fun hlt ↦
        (hno2 q (Finset.mem_union_left _ hq₁) ⟨hy_lt, hlt⟩).elim
    exact ⟨hx₁, hy₁, hz₁, hxy, hyz, fun w hw ↦ hno1 w (Finset.mem_union_left _ hw),
      fun w hw ↦ hno2 w (Finset.mem_union_left _ hw)⟩
  · right; right
    have hx₁ : x ∈ C₁ := (Finset.mem_union.mp hx).elim id fun h ↦
      (lt_irrefl _ (hxy.trans_le (hle₂ x h))).elim
    have hz₂ : z ∈ C₂ := (Finset.mem_union.mp hz).elim
      (fun h ↦ (lt_irrefl _ ((hle₁ z h).trans_lt hyz)).elim) id
    refine ⟨rfl, ⟨hx₁, hq₁, hxy, hle₁, fun w hw hwne ↦ ?_⟩,
      ⟨hq₂, hz₂, hyz, hle₂, fun w hw hwne ↦ ?_⟩⟩
    · by_contra hgt; push Not at hgt
      exact hno1 w (Finset.mem_union_left _ hw) ⟨hgt, lt_of_le_of_ne (hle₁ w hw) hwne⟩
    · by_contra hlt; push Not at hlt
      exact hno2 w (Finset.mem_union_right _ hw) ⟨lt_of_le_of_ne (hle₂ w hw) hwne.symm, hlt⟩
  · right; left
    have hy₂ : y ∈ C₂ := (Finset.mem_union.mp hy).elim
      (fun h ↦ (lt_irrefl _ ((hle₁ y h).trans_lt hy_gt)).elim) id
    have hz₂ : z ∈ C₂ := (Finset.mem_union.mp hz).elim
      (fun h ↦ (lt_irrefl _ ((hle₁ z h).trans_lt (hy_gt.trans hyz))).elim) id
    have hx₂ : x ∈ C₂ := (Finset.mem_union.mp hx).elim
      (fun h ↦ (eq_or_lt_of_le (hle₁ x h)).elim (· ▸ hq₂) fun hlt ↦
        (hno1 q (Finset.mem_union_right _ hq₂) ⟨hlt, hy_gt⟩).elim) id
    exact ⟨hx₂, hy₂, hz₂, hxy, hyz, fun w hw ↦ hno1 w (Finset.mem_union_right _ hw),
      fun w hw ↦ hno2 w (Finset.mem_union_right _ hw)⟩

private lemma inter_eq_singleton_of_max'_eq_min' {C₁ C₂ : Finset V} {q : V}
    (h₁ : C₁.Nonempty) (hmax₁ : C₁.max' h₁ = q)
    (h₂ : C₂.Nonempty) (hmin₂ : C₂.min' h₂ = q) : C₁ ∩ C₂ = {q} := by
  ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun ⟨hw₁, hw₂⟩ ↦ le_antisymm (hmax₁ ▸ C₁.le_max' w hw₁) (hmin₂ ▸ C₂.min'_le w hw₂),
    fun h ↦ h ▸ ⟨hmax₁ ▸ C₁.max'_mem h₁, hmin₂ ▸ C₂.min'_mem h₂⟩⟩

lemma card_union_of_max'_eq_min' {C₁ C₂ : Finset V} {q : V}
    (h₁ : C₁.Nonempty) (hmax₁ : C₁.max' h₁ = q)
    (h₂ : C₂.Nonempty) (hmin₂ : C₂.min' h₂ = q) :
    (C₁ ∪ C₂).card = C₁.card + C₂.card - 1 := by
  have hcard := Finset.card_union_add_card_inter C₁ C₂
  rw [inter_eq_singleton_of_max'_eq_min' h₁ hmax₁ h₂ hmin₂, Finset.card_singleton] at hcard; omega

lemma min'_union_of_max'_eq_min' {C₁ C₂ : Finset V} {q : V}
    (h₁ : C₁.Nonempty) (hmax₁ : C₁.max' h₁ = q)
    (h₂ : C₂.Nonempty) (hmin₂ : C₂.min' h₂ = q) (hu : (C₁ ∪ C₂).Nonempty) :
    (C₁ ∪ C₂).min' hu = C₁.min' h₁ :=
  (Finset.min'_eq_iff _ hu _).mpr ⟨Finset.mem_union_left _ (C₁.min'_mem h₁), fun w hw ↦
    (Finset.mem_union.mp hw).elim (C₁.min'_le w) fun hw₂ ↦ calc
      C₁.min' h₁ ≤ C₁.max' h₁ := Finset.min'_le_max' C₁ h₁
      _ = q := hmax₁
      _ = C₂.min' h₂ := hmin₂.symm
      _ ≤ w := C₂.min'_le w hw₂⟩

lemma max'_union_of_max'_eq_min' {C₁ C₂ : Finset V} {q : V}
    (h₁ : C₁.Nonempty) (hmax₁ : C₁.max' h₁ = q)
    (h₂ : C₂.Nonempty) (hmin₂ : C₂.min' h₂ = q) (hu : (C₁ ∪ C₂).Nonempty) :
    (C₁ ∪ C₂).max' hu = C₂.max' h₂ :=
  (Finset.max'_eq_iff _ hu _).mpr ⟨Finset.mem_union_right _ (C₂.max'_mem h₂), fun w hw ↦
    (Finset.mem_union.mp hw).elim (fun hw₁ ↦ calc
      w ≤ C₁.max' h₁ := C₁.le_max' w hw₁
      _ = q := hmax₁
      _ = C₂.min' h₂ := hmin₂.symm
      _ ≤ C₂.max' h₂ := Finset.min'_le_max' C₂ h₂) (C₂.le_max' w)⟩

/-- Gluing two cups `C₁` (ending at `q`) and `C₂` (starting at `q`) yields a cup `C₁ ∪ C₂`
whenever any ending edge `(p, q)` of `C₁` and starting edge `(q, r)` of `C₂` form an ordered 3-cup
`p < q < r`. -/
lemma Configuration.IsCup.union_of_shared_endpoint {S : Configuration V}
    {C₁ C₂ : Finset V} {q : V}
    (h₁ : S.IsCupEndingAt q C₁) (h₂ : S.IsCupStartingAt q C₂)
    (hglue : ∀ p r : V, EndsWithEdge p q C₁ → StartsWithEdge q r C₂ → S.IsOrderedCup3 p q r) :
    S.IsCup (C₁ ∪ C₂) := by
  rcases h₁ with ⟨hcup₁, hne₁, hmax₁⟩; rcases h₂ with ⟨hcup₂, hne₂, hmin₂⟩
  refine ⟨hne₁.mono Finset.subset_union_left, Finset.union_subset hcup₁.subset hcup₂.subset,
    fun x y z ht ↦ ?_⟩
  rcases consecutiveTriple_union_of_shared hne₁ hmax₁ hne₂ hmin₂ ht with
    ht₁ | ht₂ | ⟨rfl, hend, hstart⟩
  · exact hcup₁.2.2 ht₁
  · exact hcup₂.2.2 ht₂
  · exact (hglue x z hend hstart).2.2.2.2.2

end CapsCups

end Papers.arxiv_2206_04260
