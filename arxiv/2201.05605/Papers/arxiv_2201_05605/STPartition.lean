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

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# ST-Partitions, Line-Graph Complement Colorings, and General Optimal ST-Partition Lemmas

This module develops star-and-triangle edge partitions (`STPartition`) of a simple graph `H`,
their correspondence with proper colorings of `(H.lineGraph)ᶜ` and `kneserGraph V 2`, and the
general local structure lemmas for optimal `ST`-partitions (`eq_of_isStarCenter_of_triangle_mem`,
`isStarCenter_of_not_inAnyTriangle_of_two_adj`).

## Main declarations (in `Papers.arxiv_2201_05605`)

- `IsStarShaped`, `isStarShaped_def`, `isStarShaped_iff`, `isStarShaped_iff_biInter_nonempty`,
  `isStarShaped_singleton`
- `Coloring.IsOptimal`, `Coloring.isOptimal_def`, `Coloring.isOptimal_iff`,
  `Coloring.colorClasses_finite_of_finite`, `Coloring.chromaticNumber_le_encard_colorClasses`,
  `Coloring.isOptimal_of_card_eq`, `Coloring.comap_iso_isOptimal_iff`
- `Copy.IsColorful`, `Copy.isColorful_def`, `Copy.isColorful_iff`
- `nonStarShapedColorClasses`, `nonStarShapedColorClasses_def`, `mem_nonStarShapedColorClasses_iff`
- `STPart`, `STPartition`, `STPartition.mapIso`, `kneserGraphTwoIsoComplLineGraphTop`,
  `STPartition.toColoring`, `STPartition.ofColoring`, `STPartition.isOptimal_iff_parts_encard_eq`,
  `STPartition.exists_optimal`, `STPartition.ofKneserColoring`
- `STPartition.eq_of_isStarCenter_of_triangle_mem`,
  `STPartition.isStarCenter_of_not_inAnyTriangle_of_two_adj`

## Source correspondence

- `main.tex`:
  - Introduction (lines 104–118): `Coloring.IsOptimal`, `Copy.IsColorful`, `IsStarShaped`.
  - Section 2 (lines 129–131): `STPart`, `STPartition`, `kneserGraphTwoIsoComplLineGraphTop`,
    `STPartition.toColoring`, `STPartition.ofColoring`, `STPartition.ofKneserColoring`.
  - Section 2, Lemma 1 (lines 135–141):
    `Papers.arxiv_2201_05605.STPartition.eq_of_isStarCenter_of_triangle_mem`.
  - Section 2, Lemma 2 (lines 143–148):
    `Papers.arxiv_2201_05605.STPartition.isStarCenter_of_not_inAnyTriangle_of_two_adj`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05605

open SimpleGraph

/-! ### 1. Optimality, Colorfulness, and Star-Shaped Families -/

section OptimalityAndStarShaped

/-- A family `F` of finite subsets of `V` is star-shaped if all members of `F` share a common
element. -/
def IsStarShaped {V : Type*} (F : Set (Finset V)) : Prop :=
  ∃ x : V, ∀ s ∈ F, x ∈ s

/-- Definitional equality for `SimpleGraph.IsStarShaped`. -/
theorem isStarShaped_def {V : Type*} (F : Set (Finset V)) :
    IsStarShaped F = ∃ x : V, ∀ s ∈ F, x ∈ s := rfl

@[simp, grind =]
theorem isStarShaped_iff {V : Type*} (F : Set (Finset V)) :
    IsStarShaped F ↔ ∃ x : V, ∀ s ∈ F, x ∈ s := Iff.rfl

/-- A family `F` of finite subsets is star-shaped iff its total intersection is nonempty. -/
theorem isStarShaped_iff_biInter_nonempty {V : Type*} (F : Set (Finset V)) :
    IsStarShaped F ↔ (⋂ s ∈ F, (s : Set V)).Nonempty := by
  simp [isStarShaped_iff, Set.Nonempty]

/-- Any singleton family `{s}` with `s` nonempty is star-shaped. -/
theorem isStarShaped_singleton {V : Type*} {s : Finset V} (hs : s.Nonempty) :
    IsStarShaped ({s} : Set (Finset V)) := by
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, fun t ht ↦ (Set.mem_singleton_iff.mp ht) ▸ hx⟩

/-- A singleton family `{s}` is star-shaped iff `s` is nonempty. -/
theorem isStarShaped_singleton_iff {V : Type*} (s : Finset V) :
    IsStarShaped ({s} : Set (Finset V)) ↔ s.Nonempty := by
  simp [isStarShaped_iff, Finset.Nonempty]

/-- A proper coloring `C` of `G` is optimal if `C.colorClasses.encard = G.chromaticNumber`. -/
def Coloring.IsOptimal {V α : Type*} {G : SimpleGraph V} (C : G.Coloring α) : Prop :=
  C.colorClasses.encard = G.chromaticNumber

/-- Definitional equality for `Papers.arxiv_2201_05605.Coloring.IsOptimal`. -/
theorem Coloring.isOptimal_def {V α : Type*} {G : SimpleGraph V} (C : G.Coloring α) :
    Coloring.IsOptimal C = (C.colorClasses.encard = G.chromaticNumber) := rfl

@[simp, grind =]
theorem Coloring.isOptimal_iff {V α : Type*} {G : SimpleGraph V} (C : G.Coloring α) :
    Coloring.IsOptimal C ↔ C.colorClasses.encard = G.chromaticNumber := Iff.rfl

/-- Every coloring of a graph on a finite vertex type `V` has finitely many color classes. -/
theorem Coloring.colorClasses_finite_of_finite {V α : Type*} [Finite V] {G : SimpleGraph V}
    (C : G.Coloring α) : C.colorClasses.Finite :=
  Set.toFinite C.colorClasses

/-- `G.chromaticNumber ≤ C.colorClasses.encard` for any proper coloring `C` of `G`. -/
theorem Coloring.chromaticNumber_le_encard_colorClasses {V α : Type*} {G : SimpleGraph V}
    (C : G.Coloring α) : G.chromaticNumber ≤ C.colorClasses.encard := by
  classical
  by_cases hfin : C.colorClasses.Finite
  · have : Fintype C.colorClasses := hfin.fintype
    let D : G.Coloring C.colorClasses := Coloring.mk
      (fun v ↦ ⟨C.colorClass (C v), C.mem_colorClasses⟩)
      (fun {u v} huv heq ↦ by
        have hclass : C.colorClass (C u) = C.colorClass (C v) := congrArg Subtype.val heq
        have hu : u ∈ C.colorClass (C v) := hclass ▸ C.mem_colorClass u
        exact C.valid huv hu)
    calc
      G.chromaticNumber ≤ (Fintype.card C.colorClasses : ℕ∞) := D.colorable.chromaticNumber_le
      _ = C.colorClasses.encard := Set.coe_fintypeCard C.colorClasses
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

/-- A coloring with colors in a finite type `α` of cardinality `G.chromaticNumber` is optimal. -/
theorem Coloring.isOptimal_of_card_eq {V α : Type*} [Fintype α] {G : SimpleGraph V}
    (C : G.Coloring α) (h : (Fintype.card α : ℕ∞) = G.chromaticNumber) :
    Coloring.IsOptimal C := by
  classical
  refine le_antisymm ?_ (h ▸ Coloring.chromaticNumber_le_encard_colorClasses C)
  have : Fintype C.colorClasses := C.colorClasses_finite.fintype
  calc
    C.colorClasses.encard = (Fintype.card C.colorClasses : ℕ∞) :=
      (Set.coe_fintypeCard C.colorClasses).symm
    _ ≤ (Fintype.card α : ℕ∞) := Nat.cast_le.mpr C.card_colorClasses_le
    _ = G.chromaticNumber := h

private lemma colorClasses_comap_iso {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : H.Coloring α) :
    (C.comap e.toHom).colorClasses = (Set.preimage e) '' C.colorClasses := by
  ext S
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨C.colorClass (C (e v)), C.mem_colorClasses, ?_⟩
    rw [hv]; ext u; rfl
  · rintro ⟨K, ⟨w, hw⟩, rfl⟩
    refine ⟨e.symm w, ?_⟩
    ext u
    change e u ∈ K ↔ C (e u) = C (e (e.symm w))
    rw [hw, e.apply_symm_apply]
    rfl

/-- Composing a coloring with a graph isomorphism preserves optimality. -/
theorem Coloring.comap_iso_isOptimal_iff {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : H.Coloring α) :
    Coloring.IsOptimal (C.comap e.toHom) ↔ Coloring.IsOptimal C := by
  have henc : (C.comap e.toHom).colorClasses.encard = C.colorClasses.encard :=
    (colorClasses_comap_iso e C) ▸ e.surjective.preimage_injective.injOn.encard_image
  rw [Coloring.isOptimal_iff, Coloring.isOptimal_iff, henc, chromaticNumber_congr e]

/-- A subgraph copy `f : Copy K G` is colorful under `C` if `C ∘ f` is injective. -/
def Copy.IsColorful {W V α : Type*} {K : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy K G) (C : G.Coloring α) : Prop :=
  Function.Injective (C ∘ f)

/-- Definitional equality for `Papers.arxiv_2201_05605.Copy.IsColorful`. -/
theorem Copy.isColorful_def {W V α : Type*} {K : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy K G) (C : G.Coloring α) :
    Copy.IsColorful f C = Function.Injective (C ∘ f) := rfl

@[simp, grind =]
theorem Copy.isColorful_iff {W V α : Type*} {K : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy K G) (C : G.Coloring α) :
    Copy.IsColorful f C ↔ Function.Injective (C ∘ f) := Iff.rfl

/-- The set of color classes of a coloring `C` of `kneserGraph V r` that are not star-shaped. -/
def nonStarShapedColorClasses {V α : Type*} {r : ℕ} (C : (kneserGraph V r).Coloring α) :
    Set (Set {s : Finset V // s.card = r}) :=
  {K ∈ C.colorClasses | ¬ IsStarShaped (Subtype.val '' K)}

/-- Definitional equality for `SimpleGraph.nonStarShapedColorClasses`. -/
theorem nonStarShapedColorClasses_def {V α : Type*} {r : ℕ}
    (C : (kneserGraph V r).Coloring α) :
    nonStarShapedColorClasses C = {K ∈ C.colorClasses | ¬ IsStarShaped (Subtype.val '' K)} := rfl

@[simp, grind =]
theorem mem_nonStarShapedColorClasses_iff {V α : Type*} {r : ℕ}
    (C : (kneserGraph V r).Coloring α) (K : Set {s : Finset V // s.card = r}) :
    K ∈ nonStarShapedColorClasses C ↔ K ∈ C.colorClasses ∧ ¬ IsStarShaped (Subtype.val '' K) :=
  Iff.rfl

end OptimalityAndStarShaped

/-! ### 2. `STPart` and `STPartition` -/

section STPartitionDefs

variable {V W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}

/-- A part in an `ST`-partition of a simple graph `H`: either a star with a designated `center`
and a nonempty set of `leaves` adjacent to `center`, or a triangle (`3`-clique) in `H`. -/
inductive STPart {V : Type*} (H : SimpleGraph V) : Type _
  | star (center : V) (leaves : Set V) (hne : leaves.Nonempty)
      (hadj : ∀ v ∈ leaves, H.Adj center v) : STPart H
  | triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) : STPart H

/-- The set of edges of `H` belonging to an `STPart H`. -/
def STPart.edgeSet : STPart H → Set (Sym2 V)
  | .star c L _ _ => {e | ∃ v ∈ L, e = s(c, v)}
  | .triangle verts _ => {e | ∃ u ∈ verts, ∃ v ∈ verts, u ≠ v ∧ e = s(u, v)}

/-- Edge set of a star part. -/
theorem STPart.edgeSet_star (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) :
    (STPart.star c L hne hadj).edgeSet = {e | ∃ v ∈ L, e = s(c, v)} := rfl

/-- Edge set of a triangle part. -/
theorem STPart.edgeSet_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) :
    (STPart.triangle verts hclique).edgeSet =
      {e | ∃ u ∈ verts, ∃ v ∈ verts, u ≠ v ∧ e = s(u, v)} := rfl

@[simp, grind =]
theorem STPart.mem_edgeSet_star_iff (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) (e : Sym2 V) :
    e ∈ (STPart.star c L hne hadj).edgeSet ↔ ∃ v ∈ L, e = s(c, v) := Iff.rfl

@[simp, grind =]
theorem STPart.mem_edgeSet_triangle_iff (verts : Finset V) (hclique : H.IsNClique 3 verts)
    (e : Sym2 V) :
    e ∈ (STPart.triangle verts hclique).edgeSet ↔
      ∃ u ∈ verts, ∃ v ∈ verts, u ≠ v ∧ e = s(u, v) := Iff.rfl

/-- Every part in an `ST`-partition contains at least one edge. -/
theorem STPart.edgeSet_nonempty (p : STPart H) : p.edgeSet.Nonempty := by
  cases p with
  | star c L hne _ => obtain ⟨v, hv⟩ := hne; exact ⟨s(c, v), v, hv, rfl⟩
  | triangle verts hclique =>
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hclique.card_eq]; decide)
    exact ⟨s(u, v), u, hu, v, hv, huv, rfl⟩

/-- Every edge of an `STPart H` is an edge of `H`. -/
theorem STPart.edgeSet_subset (p : STPart H) : p.edgeSet ⊆ H.edgeSet := fun e he ↦ by
  cases p with
  | star _ _ _ hadj => obtain ⟨v, hv, rfl⟩ := he; exact hadj v hv
  | triangle _ hclique => obtain ⟨u, hu, v, hv, huv, rfl⟩ := he; exact hclique.isClique hu hv huv

/-- Any two edges belonging to the same `STPart H` share a vertex. -/
theorem STPart.pairwise_inter_nonempty_of_mem_edgeSet (p : STPart H) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ p.edgeSet) (he₂ : e₂ ∈ p.edgeSet) : (e₁ ∩ e₂ : Set V).Nonempty := by
  classical
  cases p with
  | star c _ _ _ =>
    obtain ⟨v₁, _, rfl⟩ := he₁; obtain ⟨v₂, _, rfl⟩ := he₂
    exact ⟨c, Sym2.mem_mk_left c v₁, Sym2.mem_mk_left c v₂⟩
  | triangle verts hclique =>
    obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩ := he₁
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂, rfl⟩ := he₂
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hdj : Disjoint ({u₁, v₁} : Finset V) {u₂, v₂} :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
        have hw : w ∈ (s(u₁, v₁) ∩ s(u₂, v₂) : Set V) :=
          ⟨by rcases hw₁ with rfl | rfl <;> simp, by rcases hw₂ with rfl | rfl <;> simp⟩
        rwa [hdisj] at hw
    have hsub : ({u₁, v₁} : Finset V) ∪ {u₂, v₂} ⊆ verts := fun w hw ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, Finset.card_pair huv₁, Finset.card_pair huv₂,
      hclique.card_eq] at hcard
    omega

/-- Predicate asserting that `p : STPart H` is a star. -/
def STPart.IsStar : STPart H → Prop
  | .star _ _ _ _ => True
  | .triangle _ _ => False

/-- Predicate asserting that `p : STPart H` is a triangle. -/
def STPart.IsTriangle : STPart H → Prop
  | .star _ _ _ _ => False
  | .triangle _ _ => True

/-- Predicate asserting that `p : STPart H` is a star centered at `x`. -/
def STPart.IsStarAt : STPart H → V → Prop
  | .star c _ _ _, x => c = x
  | .triangle _ _, _ => False

/-- Predicate asserting that `p : STPart H` is a triangle having `x` as a vertex. -/
def STPart.InTriangle : STPart H → V → Prop
  | .star _ _ _ _, _ => False
  | .triangle verts _, x => x ∈ verts

@[simp, grind =]
theorem STPart.isStar_star (c : V) (L : Set V) (hne : L.Nonempty) (hadj : ∀ v ∈ L, H.Adj c v) :
    (STPart.star c L hne hadj).IsStar ↔ True := Iff.rfl

@[simp, grind =]
theorem STPart.isStar_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) :
    (STPart.triangle verts hclique).IsStar ↔ False := Iff.rfl

@[simp, grind =]
theorem STPart.isTriangle_star (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) :
    (STPart.star c L hne hadj).IsTriangle ↔ False := Iff.rfl

@[simp, grind =]
theorem STPart.isTriangle_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) :
    (STPart.triangle verts hclique).IsTriangle ↔ True := Iff.rfl

@[simp, grind =]
theorem STPart.isStarAt_star (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) (x : V) :
    (STPart.star c L hne hadj).IsStarAt x ↔ c = x := Iff.rfl

@[simp, grind =]
theorem STPart.isStarAt_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) (x : V) :
    (STPart.triangle verts hclique).IsStarAt x ↔ False := Iff.rfl

@[simp, grind =]
theorem STPart.inTriangle_star (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) (x : V) :
    (STPart.star c L hne hadj).InTriangle x ↔ False := Iff.rfl

@[simp, grind =]
theorem STPart.inTriangle_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) (x : V) :
    (STPart.triangle verts hclique).InTriangle x ↔ x ∈ verts := Iff.rfl

/-- A triangle part is not a star. -/
theorem STPart.not_isStar_triangle (verts : Finset V) (hclique : H.IsNClique 3 verts) :
    ¬ (STPart.triangle verts hclique).IsStar := id

/-- A star part is not a triangle. -/
theorem STPart.not_isTriangle_star (c : V) (L : Set V) (hne : L.Nonempty)
    (hadj : ∀ v ∈ L, H.Adj c v) :
    ¬ (STPart.star c L hne hadj).IsTriangle := id

/-- Every `STPart H` is either a star or a triangle. -/
theorem STPart.isStar_or_isTriangle (p : STPart H) : p.IsStar ∨ p.IsTriangle := by
  cases p <;> simp

/-- Every star part has a center vertex. -/
theorem STPart.exists_center_of_isStar {p : STPart H} (hp : p.IsStar) : ∃ x : V, p.IsStarAt x := by
  cases p with
  | star c _ _ _ => exact ⟨c, rfl⟩
  | triangle _ _ => exact hp.elim

/-- A star part has at most one center. -/
theorem STPart.eq_of_isStarAt_of_isStarAt {p : STPart H} {x y : V}
    (hx : p.IsStarAt x) (hy : p.IsStarAt y) : x = y := by
  cases p with
  | star _ _ _ _ => exact hx.symm.trans hy
  | triangle _ _ => exact hx.elim

private lemma edgeSet_triangle_eq_triple {verts : Finset V} (hclique : H.IsNClique 3 verts)
    {a b c : V} (ha : a ∈ verts) (hb : b ∈ verts) (hc : c ∈ verts)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (STPart.triangle verts hclique).edgeSet = {s(a, b), s(a, c), s(b, c)} := by
  classical
  have hsub : {a, b, c} ⊆ verts := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hverts : verts = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hclique.card_eq, hcard])).symm
  ext e
  simp only [STPart.mem_edgeSet_triangle_iff, hverts, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
        exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
        exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, rfl⟩
    · exact ⟨a, Or.inl rfl, c, Or.inr (Or.inr rfl), hac, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), c, Or.inr (Or.inr rfl), hbc, rfl⟩

/-- A triangle part contains exactly `3` edges. -/
theorem STPart.edgeSet_triangle_encard (verts : Finset V) (hclique : H.IsNClique 3 verts) :
    (STPart.triangle verts hclique).edgeSet.encard = 3 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hclique.card_eq
  rw [edgeSet_triangle_eq_triple hclique (by simp) (by simp) (by simp) hab hac hbc]
  have h1 : s(a, b) ∉ ({s(a, c), s(b, c)} : Set (Sym2 V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    grind
  have h2 : s(a, c) ≠ s(b, c) := fun h ↦ by rw [Sym2.eq_iff] at h; grind
  rw [Set.encard_insert_of_notMem h1, Set.encard_pair h2]
  rfl

/-- Two triangle parts with equal edge sets are identical. -/
theorem STPart.triangle_eq_of_edgeSet_eq {verts₁ verts₂ : Finset V}
    {h₁ : H.IsNClique 3 verts₁} {h₂ : H.IsNClique 3 verts₂}
    (heq : (STPart.triangle verts₁ h₁).edgeSet = (STPart.triangle verts₂ h₂).edgeSet) :
    STPart.triangle verts₁ h₁ = STPart.triangle verts₂ h₂ := by
  classical
  have hsub : ∀ {s₁ s₂ : Finset V} {hs₁ : H.IsNClique 3 s₁} {hs₂ : H.IsNClique 3 s₂},
      (STPart.triangle s₁ hs₁).edgeSet = (STPart.triangle s₂ hs₂).edgeSet →
      ∀ u ∈ s₁, u ∈ s₂ := by
    intro s₁ s₂ hs₁ hs₂ h u hu
    obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne (by rw [hs₁.card_eq]; decide) u
    have hedge : s(u, v) ∈ (STPart.triangle s₂ hs₂).edgeSet := h ▸ ⟨u, hu, v, hv, huv.symm, rfl⟩
    obtain ⟨_, _, _, _, _, hsu⟩ := hedge
    rcases Sym2.eq_iff.mp hsu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hv : verts₁ = verts₂ := Finset.ext fun u ↦ ⟨hsub heq u, hsub heq.symm u⟩
  subst hv; rfl

/-- No star part can have the same edge set as a triangle part. -/
theorem STPart.not_isStar_of_edgeSet_eq_triangle {p : STPart H} {verts : Finset V}
    {hclique : H.IsNClique 3 verts}
    (heq : p.edgeSet = (STPart.triangle verts hclique).edgeSet) : ¬ p.IsStar := by
  classical
  cases p with
  | star z L hne hadj =>
    intro _
    obtain ⟨a, b, c, hab, hac, hbc, hverts⟩ := Finset.card_eq_three.mp hclique.card_eq
    rw [edgeSet_triangle_eq_triple hclique (hverts ▸ by simp) (hverts ▸ by simp)
      (hverts ▸ by simp) hab hac hbc] at heq
    obtain ⟨v₁, _, hv₁⟩ : s(a, b) ∈ (STPart.star z L hne hadj).edgeSet := heq ▸ Or.inl rfl
    obtain ⟨v₂, _, hv₂⟩ : s(a, c) ∈ (STPart.star z L hne hadj).edgeSet := heq ▸ Or.inr (Or.inl rfl)
    obtain ⟨v₃, _, hv₃⟩ : s(b, c) ∈ (STPart.star z L hne hadj).edgeSet := heq ▸ Or.inr (Or.inr rfl)
    have hz1 : z = a ∨ z = b := Sym2.mem_iff.mp (hv₁ ▸ Sym2.mem_mk_left z v₁)
    have hz2 : z = a ∨ z = c := Sym2.mem_iff.mp (hv₂ ▸ Sym2.mem_mk_left z v₂)
    have hz3 : z = b ∨ z = c := Sym2.mem_iff.mp (hv₃ ▸ Sym2.mem_mk_left z v₃)
    grind
  | triangle _ _ => simp

/-- Transport an `STPart H` along a graph isomorphism `e : H ≃g H'`. -/
def STPart.mapIso (e : H ≃g H') : STPart H → STPart H'
  | .star c L hne hadj =>
    .star (e c) (e '' L) (hne.image e) fun _ ⟨v, hv, hv'⟩ ↦ hv' ▸ e.map_adj_iff.mpr (hadj v hv)
  | .triangle verts hclique =>
    .triangle (verts.map e.toEquiv.toEmbedding)
      ⟨fun x hx y hy hxy ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
          at hx hy
        obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
        exact e.map_adj_iff.mpr (hclique.isClique hu hv fun huv ↦ hxy (congrArg e huv)),
       (Finset.card_map e.toEquiv.toEmbedding).trans hclique.card_eq⟩

@[simp]
theorem STPart.edgeSet_mapIso (e : H ≃g H') (p : STPart H) :
    (p.mapIso e).edgeSet = Sym2.map e '' p.edgeSet := by
  cases p with
  | star c L hne hadj =>
    ext e'; simp only [STPart.mapIso, STPart.mem_edgeSet_star_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨s(c, v), ⟨v, hv, rfl⟩, Sym2.map_mk ..⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨e v, ⟨v, hv, rfl⟩, Sym2.map_mk ..⟩
  | triangle verts hclique =>
    ext e'; simp only [STPart.mapIso, STPart.mem_edgeSet_triangle_iff, Finset.mem_map,
      Equiv.coe_toEmbedding, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, rfl⟩
      exact ⟨s(u, v), ⟨u, hu, v, hv, fun h ↦ huv (congrArg e h), rfl⟩, Sym2.map_mk ..⟩
    · rintro ⟨_, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, fun h ↦ huv (e.injective h), Sym2.map_mk ..⟩

@[simp]
theorem STPart.isStar_mapIso (e : H ≃g H') (p : STPart H) : (p.mapIso e).IsStar ↔ p.IsStar := by
  cases p <;> simp [STPart.mapIso]

@[simp]
theorem STPart.isTriangle_mapIso (e : H ≃g H') (p : STPart H) :
    (p.mapIso e).IsTriangle ↔ p.IsTriangle := by
  cases p <;> simp [STPart.mapIso]

@[simp]
theorem STPart.isStarAt_mapIso (e : H ≃g H') (p : STPart H) (x : V) :
    (p.mapIso e).IsStarAt (e x) ↔ p.IsStarAt x := by
  cases p <;> simp [STPart.mapIso, e.injective.eq_iff]

@[simp]
theorem STPart.inTriangle_mapIso (e : H ≃g H') (p : STPart H) (x : V) :
    (p.mapIso e).InTriangle (e x) ↔ p.InTriangle x := by
  cases p with
  | star => simp [STPart.mapIso]
  | triangle verts _ => exact Finset.mem_map' e.toEquiv.toEmbedding

@[simp]
theorem STPart.mapIso_symm_mapIso (e : H ≃g H') (p : STPart H) :
    (p.mapIso e).mapIso e.symm = p := by
  cases p with
  | star c L _ _ => simp only [STPart.mapIso, RelIso.symm_apply_apply]; congr 1; ext; simp
  | triangle verts _ =>
    simp only [STPart.mapIso]; congr 1; ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      change e.symm (e u) = v at h
      rw [e.symm_apply_apply] at h
      exact h ▸ hu
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩

/-- An `ST`-partition of a simple graph `H`: a collection of pairwise edge-disjoint stars and
triangles whose edge sets cover `H.edgeSet`. -/
@[ext]
structure STPartition {V : Type*} (H : SimpleGraph V) where
  /-- The set of star and triangle parts forming the partition. -/
  parts : Set (STPart H)
  /-- Distinct parts have disjoint edge sets. -/
  pairwiseDisjoint : parts.PairwiseDisjoint STPart.edgeSet
  /-- The union of the edge sets of all parts equals `H.edgeSet`. -/
  biUnion_edgeSet : ⋃ p ∈ parts, p.edgeSet = H.edgeSet

/-- In an `STPartition`, distinct parts have distinct edge sets. -/
theorem STPartition.edgeSet_injOn (P : STPartition H) : Set.InjOn STPart.edgeSet P.parts := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  have hdj : Disjoint p₁.edgeSet p₂.edgeSet := P.pairwiseDisjoint hp₁ hp₂ hne
  rw [heq] at hdj
  obtain ⟨e, he⟩ := p₂.edgeSet_nonempty
  exact Set.disjoint_left.mp hdj he he

/-- Any `STPartition` of a graph on a finite vertex type `V` has finitely many parts. -/
theorem STPartition.parts_finite [Finite V] (P : STPartition H) : P.parts.Finite :=
  (Set.toFinite (STPart.edgeSet '' P.parts)).of_finite_image P.edgeSet_injOn

/-- The subset of triangle parts in `P : STPartition H`. -/
def STPartition.triangles (P : STPartition H) : Set (STPart H) := {p ∈ P.parts | p.IsTriangle}

/-- Definitional equality for `SimpleGraph.STPartition.triangles`. -/
theorem STPartition.triangles_def (P : STPartition H) :
    P.triangles = {p ∈ P.parts | p.IsTriangle} := rfl

@[simp, grind =]
theorem STPartition.mem_triangles_iff (P : STPartition H) (p : STPart H) :
    p ∈ P.triangles ↔ p ∈ P.parts ∧ p.IsTriangle := Iff.rfl

/-- The subset of star parts in `P : STPartition H`. -/
def STPartition.stars (P : STPartition H) : Set (STPart H) := {p ∈ P.parts | p.IsStar}

/-- Definitional equality for `SimpleGraph.STPartition.stars`. -/
theorem STPartition.stars_def (P : STPartition H) : P.stars = {p ∈ P.parts | p.IsStar} := rfl

@[simp, grind =]
theorem STPartition.mem_stars_iff (P : STPartition H) (p : STPart H) :
    p ∈ P.stars ↔ p ∈ P.parts ∧ p.IsStar := Iff.rfl

/-- A vertex `x` is a star center in `P` if some part in `P.parts` is a star centered at `x`. -/
def STPartition.IsStarCenter (P : STPartition H) (x : V) : Prop := ∃ p ∈ P.parts, p.IsStarAt x

/-- Definitional equality for `SimpleGraph.STPartition.IsStarCenter`. -/
theorem STPartition.isStarCenter_def (P : STPartition H) (x : V) :
    P.IsStarCenter x = ∃ p ∈ P.parts, p.IsStarAt x := rfl

@[simp, grind =]
theorem STPartition.isStarCenter_iff (P : STPartition H) (x : V) :
    P.IsStarCenter x ↔ ∃ p ∈ P.parts, p.IsStarAt x := Iff.rfl

/-- A vertex `x` lies in a triangle of `P` if some triangle part in `P.parts` contains `x`. -/
def STPartition.InAnyTriangle (P : STPartition H) (x : V) : Prop := ∃ p ∈ P.parts, p.InTriangle x

/-- Definitional equality for `SimpleGraph.STPartition.InAnyTriangle`. -/
theorem STPartition.inAnyTriangle_def (P : STPartition H) (x : V) :
    P.InAnyTriangle x = ∃ p ∈ P.parts, p.InTriangle x := rfl

@[simp, grind =]
theorem STPartition.inAnyTriangle_iff (P : STPartition H) (x : V) :
    P.InAnyTriangle x ↔ ∃ p ∈ P.parts, p.InTriangle x := Iff.rfl

/-- An `ST`-partition `P` of `H` is optimal if `P.parts.encard ≤ Q.parts.encard` for all `Q`. -/
def STPartition.IsOptimal (P : STPartition H) : Prop :=
  ∀ Q : STPartition H, P.parts.encard ≤ Q.parts.encard

/-- Definitional equality for `SimpleGraph.STPartition.IsOptimal`. -/
theorem STPartition.isOptimal_def (P : STPartition H) :
    P.IsOptimal = ∀ Q : STPartition H, P.parts.encard ≤ Q.parts.encard := rfl

@[simp, grind =]
theorem STPartition.isOptimal_iff (P : STPartition H) :
    P.IsOptimal ↔ ∀ Q : STPartition H, P.parts.encard ≤ Q.parts.encard := Iff.rfl

private theorem exists_part_mem_of_edge (P : STPartition H) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ p, p ∈ P.parts ∧ e ∈ p.edgeSet := by
  have h : e ∈ ⋃ p ∈ P.parts, p.edgeSet := P.biUnion_edgeSet ▸ he
  simpa only [Set.mem_iUnion, exists_prop] using h

/-- The unique part of `P : STPartition H` containing the edge `e ∈ H.edgeSet`. -/
noncomputable def STPartition.partOfEdge (P : STPartition H) (e : Sym2 V) (he : e ∈ H.edgeSet) :
    STPart H :=
  (show ∃ p, p ∈ P.parts ∧ e ∈ p.edgeSet from by
    have h : e ∈ ⋃ p ∈ P.parts, p.edgeSet := P.biUnion_edgeSet ▸ he
    simpa only [Set.mem_iUnion, exists_prop] using h).choose

/-- `P.partOfEdge e he` belongs to `P.parts`. -/
theorem STPartition.partOfEdge_mem (P : STPartition H) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    P.partOfEdge e he ∈ P.parts :=
  (exists_part_mem_of_edge P he).choose_spec.1

/-- `e` belongs to `(P.partOfEdge e he).edgeSet`. -/
theorem STPartition.mem_partOfEdge_edgeSet (P : STPartition H) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    e ∈ (P.partOfEdge e he).edgeSet :=
  (exists_part_mem_of_edge P he).choose_spec.2

/-- If `p ∈ P.parts` contains `e ∈ H.edgeSet`, then `P.partOfEdge e he = p`. -/
theorem STPartition.partOfEdge_eq_of_mem (P : STPartition H) {e : Sym2 V} (he : e ∈ H.edgeSet)
    {p : STPart H} (hp : p ∈ P.parts) (hep : e ∈ p.edgeSet) : P.partOfEdge e he = p := by
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint (P.partOfEdge_mem he) hp hne)
    (P.mem_partOfEdge_edgeSet he) hep

/-- Two edges belong to the same part of `P` iff there is a part of `P` containing both. -/
theorem STPartition.partOfEdge_eq_iff (P : STPartition H) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet) :
    P.partOfEdge e₁ he₁ = P.partOfEdge e₂ he₂ ↔
      ∃ p ∈ P.parts, e₁ ∈ p.edgeSet ∧ e₂ ∈ p.edgeSet :=
  ⟨fun heq ↦ ⟨P.partOfEdge e₁ he₁, P.partOfEdge_mem he₁, P.mem_partOfEdge_edgeSet he₁,
      heq ▸ P.mem_partOfEdge_edgeSet he₂⟩,
   fun ⟨p, hp, h1, h2⟩ ↦ by
     rw [P.partOfEdge_eq_of_mem he₁ hp h1, P.partOfEdge_eq_of_mem he₂ hp h2]⟩

/-- The number of star centers in `P` is at most the number of stars in `P`. -/
theorem STPartition.card_starCenters_le (P : STPartition H) :
    {x : V | P.IsStarCenter x}.encard ≤ P.stars.encard := by
  classical
  let f : {x : V | P.IsStarCenter x} → P.stars := fun x ↦
    ⟨x.2.choose, x.2.choose_spec.1, by
      cases hp : x.2.choose with
      | star => simp
      | triangle => have h := x.2.choose_spec.2; rw [hp] at h; exact h.elim⟩
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hpeq : x.2.choose = y.2.choose := congrArg Subtype.val hxy
    have hpy := y.2.choose_spec.2
    rw [← hpeq] at hpy
    exact Subtype.ext (STPart.eq_of_isStarAt_of_isStarAt x.2.choose_spec.2 hpy)
  exact ENat.card_le_card_of_injective hinj

/-- In an optimal `ST`-partition on a finite vertex type, at most one star is centered at `x`. -/
theorem STPartition.eq_of_isStarAt_of_isOptimal [Finite V] {P : STPartition H}
    (hopt : P.IsOptimal) {x : V} {p₁ p₂ : STPart H}
    (hp₁ : p₁ ∈ P.parts) (hp₂ : p₂ ∈ P.parts) (hx₁ : p₁.IsStarAt x) (hx₂ : p₂.IsStarAt x) :
    p₁ = p₂ := by
  classical
  by_contra hne
  cases hp₁_eq : p₁ with
  | triangle => rw [hp₁_eq] at hx₁; exact hx₁.elim
  | star c₁ L₁ hne₁ hadj₁ =>
    cases hp₂_eq : p₂ with
    | triangle => rw [hp₂_eq] at hx₂; exact hx₂.elim
    | star c₂ L₂ hne₂ hadj₂ =>
      rw [hp₁_eq, STPart.isStarAt_star] at hx₁
      rw [hp₂_eq, STPart.isStarAt_star] at hx₂
      cases hx₁; cases hx₂; subst hp₁_eq hp₂_eq
      let S₁ := STPart.star x L₁ hne₁ hadj₁
      let S₂ := STPart.star x L₂ hne₂ hadj₂
      let q := STPart.star x (L₁ ∪ L₂) (hne₁.mono Set.subset_union_left)
        (fun v hv ↦ hv.elim (hadj₁ v) (hadj₂ v))
      have hq_edge : q.edgeSet = S₁.edgeSet ∪ S₂.edgeSet := by
        ext e; simp only [q, S₁, S₂, STPart.mem_edgeSet_star_iff, Set.mem_union]
        exact ⟨fun ⟨v, hv, he⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨v, h, he⟩) (fun h ↦ Or.inr ⟨v, h, he⟩),
          fun h ↦ h.elim (fun ⟨v, hv, he⟩ ↦ ⟨v, Or.inl hv, he⟩)
            (fun ⟨v, hv, he⟩ ↦ ⟨v, Or.inr hv, he⟩)⟩
      let R : Set (STPart H) := P.parts \ {S₁, S₂}
      have hdisj_q : ∀ r ∈ R, Disjoint q.edgeSet r.edgeSet := fun r hr ↦ hq_edge ▸
        Disjoint.union_left (P.pairwiseDisjoint hp₁ hr.1 fun h ↦ hr.2 (Or.inl h.symm))
          (P.pairwiseDisjoint hp₂ hr.1 fun h ↦ hr.2 (Or.inr h.symm))
      let Q : STPartition H :=
        { parts := insert q R
          pairwiseDisjoint := fun a ha b hb hab ↦ by
            rcases ha with rfl | haR <;> rcases hb with rfl | hbR
            · exact absurd rfl hab
            · exact hdisj_q b hbR
            · exact (hdisj_q a haR).symm
            · exact P.pairwiseDisjoint haR.1 hbR.1 hab
          biUnion_edgeSet := by
            rw [← P.biUnion_edgeSet]; ext e
            simp only [Set.mem_iUnion, Set.mem_insert_iff, exists_prop]
            refine ⟨fun ⟨r, hr, he⟩ ↦ hr.elim (fun h ↦ (hq_edge ▸ h ▸ he).elim
                (fun h1 ↦ ⟨S₁, hp₁, h1⟩) (fun h2 ↦ ⟨S₂, hp₂, h2⟩)) (fun hR ↦ ⟨r, hR.1, he⟩),
              fun ⟨r, hrP, he⟩ ↦ ?_⟩
            by_cases hr1 : r = S₁
            · exact ⟨q, Or.inl rfl, hq_edge.symm ▸ Or.inl (hr1 ▸ he)⟩
            · by_cases hr2 : r = S₂
              · exact ⟨q, Or.inl rfl, hq_edge.symm ▸ Or.inr (hr2 ▸ he)⟩
              · exact ⟨r, Or.inr ⟨hrP, fun h ↦ by simp [hr1, hr2] at h⟩, he⟩ }
      have hRfin : R.Finite := P.parts_finite.subset Set.sdiff_subset
      have hP_eq : P.parts = insert S₁ (insert S₂ R) := by
        ext r; simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hr ↦ by by_cases h1 : r = S₁ <;> by_cases h2 : r = S₂ <;> simp_all,
          fun h ↦ by rcases h with rfl | rfl | hrR; exacts [hp₁, hp₂, hrR.1]⟩
      obtain ⟨n, hn⟩ := hRfin.exists_encard_eq_coe
      have hPcard : P.parts.encard = (n : ℕ∞) + 2 := by
        rw [hP_eq, Set.encard_insert_of_notMem (by
              rintro (h | h)
              · exact hne h
              · exact h.2 (Or.inl rfl)),
          Set.encard_insert_of_notMem (by intro hR; exact hR.2 (Or.inr rfl)), hn, add_assoc]
        rfl
      have hQcard : Q.parts.encard ≤ (n : ℕ∞) + 1 := hn ▸ Set.encard_insert_le R q
      exact absurd (hopt Q) (not_le_of_gt (lt_of_le_of_lt hQcard
        (hPcard ▸ by exact_mod_cast (by omega : n + 1 < n + 2))))

/-- Transport an `STPartition H` along a graph isomorphism `e : H ≃g H'`. -/
def STPartition.mapIso (e : H ≃g H') (P : STPartition H) : STPartition H' where
  parts := STPart.mapIso e '' P.parts
  pairwiseDisjoint := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
    change Disjoint (p₁.mapIso e).edgeSet (p₂.mapIso e).edgeSet
    rw [STPart.edgeSet_mapIso, STPart.edgeSet_mapIso]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective)
      (P.pairwiseDisjoint hp₁ hp₂ fun h ↦ hne (congrArg (STPart.mapIso e) h))
  biUnion_edgeSet := by
    ext e'; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨_, ⟨p, _, rfl⟩, he'⟩
      rw [STPart.edgeSet_mapIso] at he'
      obtain ⟨e₀, he₀, rfl⟩ := he'
      exact e.map_mem_edgeSet_iff.mpr (p.edgeSet_subset he₀)
    · intro he'
      have he₀ : Sym2.map e.symm e' ∈ H.edgeSet := e.symm.map_mem_edgeSet_iff.mpr he'
      rw [← P.biUnion_edgeSet, Set.mem_iUnion₂] at he₀
      obtain ⟨p, hp, hep⟩ := he₀
      exact ⟨p.mapIso e, ⟨p, hp, rfl⟩, STPart.edgeSet_mapIso e p ▸
        ⟨Sym2.map e.symm e', hep, by simp [Sym2.map_map]⟩⟩

@[simp]
theorem STPartition.mapIso_parts (e : H ≃g H') (P : STPartition H) :
    (P.mapIso e).parts = STPart.mapIso e '' P.parts := rfl

@[simp]
theorem STPartition.mapIso_symm_mapIso (e : H ≃g H') (P : STPartition H) :
    (P.mapIso e).mapIso e.symm = P := by
  ext p
  rw [STPartition.mapIso_parts, Set.mem_image]
  constructor
  · rintro ⟨_, hq, rfl⟩
    rw [STPartition.mapIso_parts, Set.mem_image] at hq
    obtain ⟨q, hq', rfl⟩ := hq
    simpa [STPart.mapIso_symm_mapIso] using hq'
  · intro hp
    exact ⟨p.mapIso e, ⟨p, hp, rfl⟩, STPart.mapIso_symm_mapIso e p⟩

private lemma stPart_mapIso_injective (e : H ≃g H') :
    Function.Injective (STPart.mapIso e) := fun p₁ p₂ h ↦ by
  have h' := congrArg (STPart.mapIso e.symm) h
  simpa [STPart.mapIso_symm_mapIso] using h'

/-- The number of parts in `P.mapIso e` equals `P.parts.encard`. -/
theorem STPartition.mapIso_parts_encard (e : H ≃g H') (P : STPartition H) :
    (P.mapIso e).parts.encard = P.parts.encard :=
  (stPart_mapIso_injective e).encard_image P.parts

@[simp]
theorem STPartition.mapIso_triangles_encard (e : H ≃g H') (P : STPartition H) :
    (P.mapIso e).triangles.encard = P.triangles.encard := by
  have himg : (P.mapIso e).triangles = STPart.mapIso e '' P.triangles := by
    ext q
    rw [STPartition.mem_triangles_iff, STPartition.mapIso_parts, Set.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, htri⟩
      exact ⟨p, ⟨hp, (STPart.isTriangle_mapIso e p).mp htri⟩, rfl⟩
    · rintro ⟨p, ⟨hp, htri⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (STPart.isTriangle_mapIso e p).mpr htri⟩
  rw [himg]
  exact (stPart_mapIso_injective e).encard_image P.triangles

/-- `P.mapIso e` is optimal iff `P` is optimal. -/
theorem STPartition.mapIso_isOptimal_iff (e : H ≃g H') (P : STPartition H) :
    (P.mapIso e).IsOptimal ↔ P.IsOptimal :=
  ⟨fun hopt Q ↦ (P.mapIso_parts_encard e).symm ▸ (Q.mapIso_parts_encard e) ▸ hopt (Q.mapIso e),
   fun hopt Q ↦ (P.mapIso_parts_encard e).symm ▸ (Q.mapIso_parts_encard e.symm) ▸
     hopt (Q.mapIso e.symm)⟩

/-- `e x` is a star center of `P.mapIso e` iff `x` is a star center of `P`. -/
theorem STPartition.mapIso_isStarCenter_iff (e : H ≃g H') (P : STPartition H) (x : V) :
    (P.mapIso e).IsStarCenter (e x) ↔ P.IsStarCenter x := by
  rw [STPartition.isStarCenter_iff, STPartition.isStarCenter_iff]
  constructor
  · rintro ⟨_, hq, hstar⟩
    rw [STPartition.mapIso_parts, Set.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hp, (STPart.isStarAt_mapIso e p x).mp hstar⟩
  · rintro ⟨p, hp, hstar⟩
    exact ⟨p.mapIso e, ⟨p, hp, rfl⟩, (STPart.isStarAt_mapIso e p x).mpr hstar⟩

/-- `e x` lies in a triangle of `P.mapIso e` iff `x` lies in a triangle of `P`. -/
theorem STPartition.mapIso_inAnyTriangle_iff (e : H ≃g H') (P : STPartition H) (x : V) :
    (P.mapIso e).InAnyTriangle (e x) ↔ P.InAnyTriangle x := by
  rw [STPartition.inAnyTriangle_iff, STPartition.inAnyTriangle_iff]
  constructor
  · rintro ⟨_, hq, htri⟩
    rw [STPartition.mapIso_parts, Set.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hp, (STPart.inTriangle_mapIso e p x).mp htri⟩
  · rintro ⟨p, hp, htri⟩
    exact ⟨p.mapIso e, ⟨p, hp, rfl⟩, (STPart.inTriangle_mapIso e p x).mpr htri⟩

end STPartitionDefs

/-! ### 3. Complement-of-Line-Graph and Kneser Bridge -/

section LineGraphAndKneserBridge

private lemma sym2_eq_of_toFinset_eq_of_not_isDiag {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.mk_isDiag_iff] at h₁
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
  have ha : a ∈ ({c, d} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h₁ | rfl | exact Sym2.eq_swap

/-- Canonical graph isomorphism between `kneserGraph V 2` and `(⊤ : SimpleGraph V).lineGraphᶜ`. -/
noncomputable def kneserGraphTwoIsoComplLineGraphTop (V : Type*) [DecidableEq V] :
    kneserGraph V 2 ≃g (⊤ : SimpleGraph V).lineGraphᶜ where
  toFun s :=
    let h := Finset.card_eq_two.mp s.2
    ⟨s(h.choose, h.choose_spec.choose), by simp [h.choose_spec.choose_spec.1]⟩
  invFun e :=
    ⟨e.1.toFinset, Sym2.card_toFinset_of_not_isDiag _
      ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2)⟩
  left_inv s := Subtype.ext (by
    dsimp only; rw [Sym2.toFinset_mk_eq]
    exact (Finset.card_eq_two.mp s.2).choose_spec.choose_spec.2.symm)
  right_inv e := Subtype.ext (by
    dsimp only
    let s : {s : Finset V // s.card = 2} := ⟨e.1.toFinset,
      Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.2)⟩
    have hs := Finset.card_eq_two.mp s.2
    refine sym2_eq_of_toFinset_eq_of_not_isDiag
      (by simp [Sym2.mk_isDiag_iff, hs.choose_spec.choose_spec.1]) ?_
    rw [Sym2.toFinset_mk_eq]; exact hs.choose_spec.choose_spec.2.symm)
  map_rel_iff' {s t} := by
    let hs := Finset.card_eq_two.mp s.2
    let ht := Finset.card_eq_two.mp t.2
    let e₁ : (⊤ : SimpleGraph V).edgeSet :=
      ⟨s(hs.choose, hs.choose_spec.choose), by simp [hs.choose_spec.choose_spec.1]⟩
    let e₂ : (⊤ : SimpleGraph V).edgeSet :=
      ⟨s(ht.choose, ht.choose_spec.choose), by simp [ht.choose_spec.choose_spec.1]⟩
    have he₁ : e₁.1.toFinset = s.1 := by
      dsimp [e₁]; rw [Sym2.toFinset_mk_eq]; exact hs.choose_spec.choose_spec.2.symm
    have he₂ : e₂.1.toFinset = t.1 := by
      dsimp [e₂]; rw [Sym2.toFinset_mk_eq]; exact ht.choose_spec.choose_spec.2.symm
    have hmem₁ : ∀ v, v ∈ e₁.1 ↔ v ∈ s.1 := fun v ↦ by rw [← Sym2.mem_toFinset, he₁]
    have hmem₂ : ∀ v, v ∈ e₂.1 ↔ v ∈ t.1 := fun v ↦ by rw [← Sym2.mem_toFinset, he₂]
    have hne_iff : e₁ ≠ e₂ ↔ s ≠ t :=
      ⟨fun hne heq ↦ hne (by subst heq; rfl),
       fun hne heq ↦ hne (Subtype.ext (by rw [← he₁, ← he₂, congrArg Subtype.val heq]))⟩
    change (⊤ : SimpleGraph V).lineGraphᶜ.Adj e₁ e₂ ↔ (kneserGraph V 2).Adj s t
    rw [compl_adj, lineGraph, kneserGraph_adj_iff_disjoint (by decide)]
    simp only [ne_eq, Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hne, hnot⟩
      exact Finset.disjoint_left.mpr fun v hvs hvt ↦
        hnot ⟨hne, v, (hmem₁ v).mpr hvs, (hmem₂ v).mpr hvt⟩
    · intro hdisj
      refine ⟨hne_iff.mpr fun heq ↦ ?_, fun ⟨_, v, hv₁, hv₂⟩ ↦
        Finset.disjoint_left.mp hdisj ((hmem₁ v).mp hv₁) ((hmem₂ v).mp hv₂)⟩
      subst heq
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [s.2]; decide)
      exact Finset.disjoint_left.mp hdisj hv hv

@[simp, grind =]
theorem kneserGraphTwoIsoComplLineGraphTop_apply_toFinset (V : Type*) [DecidableEq V]
    (s : {s : Finset V // s.card = 2}) :
    (kneserGraphTwoIsoComplLineGraphTop V s).1.toFinset = s.1 :=
  congrArg Subtype.val ((kneserGraphTwoIsoComplLineGraphTop V).left_inv s)

@[simp, grind =]
theorem kneserGraphTwoIsoComplLineGraphTop_symm_apply_val (V : Type*) [DecidableEq V]
    (e : (⊤ : SimpleGraph V).edgeSet) :
    ((kneserGraphTwoIsoComplLineGraphTop V).symm e).1 = e.1.toFinset := rfl

@[simp, grind =]
theorem mem_kneserGraphTwoIsoComplLineGraphTop_iff (V : Type*) [DecidableEq V]
    (s : {s : Finset V // s.card = 2}) (v : V) :
    v ∈ (kneserGraphTwoIsoComplLineGraphTop V s).1 ↔ v ∈ s.1 := by
  rw [← Sym2.mem_toFinset, kneserGraphTwoIsoComplLineGraphTop_apply_toFinset]

@[simp, grind =]
theorem kneserGraphTwoIsoComplLineGraphTop_apply_pair (V : Type*) [DecidableEq V]
    {x y : V} (h : ({x, y} : Finset V).card = 2) :
    (kneserGraphTwoIsoComplLineGraphTop V ⟨{x, y}, h⟩).1 = s(x, y) := by
  refine sym2_eq_of_toFinset_eq_of_not_isDiag
    ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
      (kneserGraphTwoIsoComplLineGraphTop V ⟨{x, y}, h⟩).2) ?_
  rw [kneserGraphTwoIsoComplLineGraphTop_apply_toFinset, Sym2.toFinset_mk_eq]

/-- Any `ST`-partition `P` of `H` induces a proper `P.parts`-coloring of `(H.lineGraph)ᶜ`. -/
noncomputable def STPartition.toColoring {V : Type*} {H : SimpleGraph V} (P : STPartition H) :
    (H.lineGraph)ᶜ.Coloring P.parts :=
  Coloring.mk
    (fun e ↦ ⟨P.partOfEdge e.1 e.2, P.partOfEdge_mem e.2⟩)
    (fun {e₁ e₂} hadj heq ↦ by
      rw [compl_adj] at hadj
      have hpeq : P.partOfEdge e₁.1 e₁.2 = P.partOfEdge e₂.1 e₂.2 := congrArg Subtype.val heq
      have h1 : e₁.1 ∈ (P.partOfEdge e₁.1 e₁.2).edgeSet := P.mem_partOfEdge_edgeSet e₁.2
      have h2 : e₂.1 ∈ (P.partOfEdge e₁.1 e₁.2).edgeSet := hpeq ▸ P.mem_partOfEdge_edgeSet e₂.2
      exact hadj.2 ⟨hadj.1, (P.partOfEdge e₁.1 e₁.2).pairwise_inter_nonempty_of_mem_edgeSet h1 h2⟩)

/-- The number of color classes of `P.toColoring` equals `P.parts.encard`. -/
theorem STPartition.toColoring_colorClasses_encard {V : Type*} {H : SimpleGraph V}
    (P : STPartition H) : P.toColoring.colorClasses.encard = P.parts.encard := by
  have hsurj : Function.Surjective P.toColoring := by
    rintro ⟨p, hp⟩
    obtain ⟨e, hep⟩ := p.edgeSet_nonempty
    exact ⟨⟨e, p.edgeSet_subset hep⟩,
      Subtype.ext (P.partOfEdge_eq_of_mem (p.edgeSet_subset hep) hp hep)⟩
  let φ : P.parts → P.toColoring.colorClasses := fun p ↦
    ⟨P.toColoring.colorClass p, by obtain ⟨e, rfl⟩ := hsurj p; exact P.toColoring.mem_colorClasses⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨K, e, hK⟩ ↦ ⟨P.toColoring e, Subtype.ext ?_⟩⟩
    · obtain ⟨e, he⟩ := hsurj p₁
      have he_mem : e ∈ P.toColoring.colorClass p₁ := he
      have hset : P.toColoring.colorClass p₁ = P.toColoring.colorClass p₂ := congrArg Subtype.val hp
      rw [hset] at he_mem
      exact he.symm.trans he_mem
    · change P.toColoring.colorClass (P.toColoring e) = K
      rw [hK]
      ext x
      rfl
  rw [Set.encard, ENat.card_congr (Equiv.ofBijective φ hbij).symm, ENat.card_coe_set_eq]

/-- Any nonempty set of pairwise intersecting edges of `H` is the edge set of either a star or
a triangle in `H`. -/
theorem STPart.exists_of_pairwise_inter_nonempty {V : Type*} {H : SimpleGraph V}
    (E : Set (Sym2 V)) (hE_ne : E.Nonempty) (hE_sub : E ⊆ H.edgeSet)
    (hinter : ∀ e₁ ∈ E, ∀ e₂ ∈ E, (e₁ ∩ e₂ : Set V).Nonempty) :
    ∃ p : STPart H, p.edgeSet = E ∧ (p.IsStar ↔ ∃ c : V, ∀ e ∈ E, c ∈ e) := by
  classical
  by_cases hstar : ∃ c : V, ∀ e ∈ E, c ∈ e
  · obtain ⟨c, hc⟩ := hstar
    let L : Set V := {v : V | s(c, v) ∈ E}
    have hL_ne : L.Nonempty := by
      obtain ⟨e, he⟩ := hE_ne
      induction e using Sym2.ind with | _ u v =>
      rcases Sym2.mem_iff.mp (hc _ he) with rfl | rfl
      · exact ⟨v, he⟩
      · exact ⟨u, by rwa [Sym2.eq_swap] at he⟩
    refine ⟨STPart.star c L hL_ne (fun v hv ↦ hE_sub hv), ?_,
      ⟨fun _ ↦ ⟨c, hc⟩, fun _ ↦ trivial⟩⟩
    ext e; constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro he
      induction e using Sym2.ind with | _ u v =>
      rcases Sym2.mem_iff.mp (hc _ he) with rfl | rfl
      · exact ⟨v, he, rfl⟩
      · exact ⟨u, by rwa [Sym2.eq_swap] at he, Sym2.eq_swap⟩
  · have hno : ∀ c : V, ∃ e ∈ E, c ∉ e := by push Not at hstar; exact hstar
    obtain ⟨e₁, he₁⟩ := hE_ne
    induction e₁ using Sym2.ind with | _ a b =>
    have hab : a ≠ b := H.ne_of_adj (hE_sub he₁)
    obtain ⟨e₂, he₂, hae₂⟩ := hno a
    have hbe₂ : b ∈ e₂ := by
      obtain ⟨w, hw₁, hw₂⟩ := hinter s(a, b) he₁ e₂ he₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> first | exact absurd hw₂ hae₂ | exact hw₂
    induction e₂ using Sym2.ind with | _ x y =>
    obtain ⟨c, hbc, hac, he₂_eq⟩ : ∃ c : V, b ≠ c ∧ a ≠ c ∧ s(x, y) = s(b, c) := by
      have hxy : x ≠ y := H.ne_of_adj (hE_sub he₂)
      rcases Sym2.mem_iff.mp hbe₂ with rfl | rfl
      · exact ⟨y, hxy, fun h ↦ hae₂ (h ▸ Sym2.mem_mk_right b y), rfl⟩
      · exact ⟨x, hxy.symm, fun h ↦ hae₂ (h ▸ Sym2.mem_mk_left x b), Sym2.eq_swap⟩
    rw [he₂_eq] at he₂
    obtain ⟨e₃, he₃, hbe₃⟩ := hno b
    have hae₃ : a ∈ e₃ := by
      obtain ⟨w, hw₁, hw₃⟩ := hinter s(a, b) he₁ e₃ he₃
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> first | exact hw₃ | exact absurd hw₃ hbe₃
    have hce₃ : c ∈ e₃ := by
      obtain ⟨w, hw₂, hw₃⟩ := hinter s(b, c) he₂ e₃ he₃
      rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> first | exact absurd hw₃ hbe₃ | exact hw₃
    have he₃_eq : e₃ = s(a, c) := by
      induction e₃ using Sym2.ind with | _ u v =>
      rcases Sym2.mem_iff.mp hae₃ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hce₃ with rfl | rfl <;>
        first | exact absurd rfl hac | rfl | exact Sym2.eq_swap
    rw [he₃_eq] at he₃
    have hclique : H.IsNClique 3 ({a, b, c} : Finset V) :=
      is3Clique_triple_iff.mpr ⟨hE_sub he₁, hE_sub he₃, hE_sub he₂⟩
    refine ⟨STPart.triangle {a, b, c} hclique, ?_, by
      simp only [STPart.isStar_triangle, false_iff]; exact hstar⟩
    ext e; constructor
    · intro he
      rw [edgeSet_triangle_eq_triple hclique (by simp) (by simp) (by simp) hab hac hbc] at he
      rcases he with rfl | rfl | rfl; exacts [he₁, he₃, he₂]
    · intro he
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := H.ne_of_adj (hE_sub he)
      have hmem_tri : ∀ z : V, z ∈ s(u, v) → z = a ∨ z = b ∨ z = c := fun z hz ↦ by
        by_contra hnz
        obtain ⟨w₁, hw₁e, hw₁⟩ := hinter s(u, v) he s(a, b) he₁
        obtain ⟨w₂, hw₂e, hw₂⟩ := hinter s(u, v) he s(b, c) he₂
        obtain ⟨w₃, hw₃e, hw₃⟩ := hinter s(u, v) he s(a, c) he₃
        have hzuv : z = u ∨ z = v := Sym2.mem_iff.mp hz
        have h1uv : w₁ = u ∨ w₁ = v := Sym2.mem_iff.mp hw₁e
        have h2uv : w₂ = u ∨ w₂ = v := Sym2.mem_iff.mp hw₂e
        have h3uv : w₃ = u ∨ w₃ = v := Sym2.mem_iff.mp hw₃e
        have h1ab : w₁ = a ∨ w₁ = b := Sym2.mem_iff.mp hw₁
        have h2bc : w₂ = b ∨ w₂ = c := Sym2.mem_iff.mp hw₂
        have h3ac : w₃ = a ∨ w₃ = c := Sym2.mem_iff.mp hw₃
        grind
      have hu : u ∈ ({a, b, c} : Finset V) := by
        simpa using hmem_tri u (Sym2.mem_mk_left u v)
      have hv : v ∈ ({a, b, c} : Finset V) := by
        simpa using hmem_tri v (Sym2.mem_mk_right u v)
      exact ⟨u, hu, v, hv, huv, rfl⟩

/-- Every color class of a proper coloring of `(H.lineGraph)ᶜ` corresponds to an `STPart H`. -/
theorem STPart.exists_of_colorClass {V α : Type*} {H : SimpleGraph V}
    (C : (H.lineGraph)ᶜ.Coloring α) {K : Set H.edgeSet} (hK : K ∈ C.colorClasses) :
    ∃ p : STPart H, p.edgeSet = Subtype.val '' K ∧
      (p.IsStar ↔ ∃ c : V, ∀ e ∈ Subtype.val '' K, c ∈ e) := by
  refine STPart.exists_of_pairwise_inter_nonempty (Subtype.val '' K)
    ((Setoid.nonempty_of_mem_partition C.colorClasses_isPartition hK).image Subtype.val)
    (by rintro _ ⟨e, _, rfl⟩; exact e.2) ?_
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
  by_cases h12 : e₁ = e₂
  · subst h12
    induction e₁.1 using Sym2.ind with | _ u v =>
    exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩
  · obtain ⟨e₀, rfl⟩ := hK
    have hnot := C.not_adj_of_mem_colorClass he₁ he₂
    rw [compl_adj, not_and, not_not] at hnot
    exact (hnot h12).2

/-- Any proper coloring `C` of `(H.lineGraph)ᶜ` induces an `ST`-partition of `H` whose parts
correspond bijectively to the color classes of `C`. -/
noncomputable def STPartition.ofColoring {V α : Type*} {H : SimpleGraph V}
    (C : (H.lineGraph)ᶜ.Coloring α) : STPartition H where
  parts := Set.range fun K : C.colorClasses ↦ (STPart.exists_of_colorClass C K.2).choose
  pairwiseDisjoint := by
    rintro _ ⟨⟨K₁, hK₁⟩, rfl⟩ _ ⟨⟨K₂, hK₂⟩, rfl⟩ hne
    have hKne : K₁ ≠ K₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint (STPart.exists_of_colorClass C hK₁).choose.edgeSet
      (STPart.exists_of_colorClass C hK₂).choose.edgeSet
    rw [(STPart.exists_of_colorClass C hK₁).choose_spec.1,
      (STPart.exists_of_colorClass C hK₂).choose_spec.1]
    exact Set.disjoint_image_of_injective Subtype.val_injective
      (C.colorClasses_isPartition.pairwiseDisjoint hK₁ hK₂ hKne)
  biUnion_edgeSet := by
    ext e; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨_, ⟨⟨K, hK⟩, rfl⟩, he⟩
      rw [(STPart.exists_of_colorClass C hK).choose_spec.1] at he
      obtain ⟨e', _, rfl⟩ := he; exact e'.2
    · intro he
      have hK := C.mem_colorClasses (v := ⟨e, he⟩)
      refine ⟨_, ⟨⟨_, hK⟩, rfl⟩, ?_⟩
      rw [(STPart.exists_of_colorClass C hK).choose_spec.1]
      exact ⟨⟨e, he⟩, C.mem_colorClass ⟨e, he⟩, rfl⟩

/-- The number of parts in `STPartition.ofColoring C` equals `C.colorClasses.encard`. -/
theorem STPartition.ofColoring_parts_encard {V α : Type*} {H : SimpleGraph V}
    (C : (H.lineGraph)ᶜ.Coloring α) :
    (STPartition.ofColoring C).parts.encard = C.colorClasses.encard := by
  have hinj : Function.Injective (fun K : C.colorClasses ↦
      (STPart.exists_of_colorClass C K.2).choose) := by
    intro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ h
    have he := congrArg STPart.edgeSet h
    rw [(STPart.exists_of_colorClass C hK₁).choose_spec.1,
      (STPart.exists_of_colorClass C hK₂).choose_spec.1] at he
    exact Subtype.ext (Set.image_injective.mpr Subtype.val_injective he)
  change ENat.card (Set.range fun K : C.colorClasses ↦
    (STPart.exists_of_colorClass C K.2).choose) = ENat.card C.colorClasses
  exact ENat.card_congr (Equiv.ofInjective _ hinj).symm

/-- An `ST`-partition `P` of `H` is optimal if and only if `P.parts.encard` equals the chromatic
number of `(H.lineGraph)ᶜ`. -/
theorem STPartition.isOptimal_iff_parts_encard_eq {V : Type*} {H : SimpleGraph V}
    (P : STPartition H) :
    P.IsOptimal ↔ P.parts.encard = (H.lineGraph)ᶜ.chromaticNumber := by
  have hle : (H.lineGraph)ᶜ.chromaticNumber ≤ P.parts.encard := by
    rw [← P.toColoring_colorClasses_encard]
    exact Coloring.chromaticNumber_le_encard_colorClasses P.toColoring
  constructor
  · intro hopt
    by_cases htop : (H.lineGraph)ᶜ.chromaticNumber = ⊤
    · rw [htop] at hle ⊢; exact top_unique hle
    · obtain ⟨C⟩ := colorable_of_chromaticNumber_ne_top htop
      have hQle : (STPartition.ofColoring C).parts.encard = (H.lineGraph)ᶜ.chromaticNumber := by
        rw [STPartition.ofColoring_parts_encard]
        exact Coloring.isOptimal_of_card_eq C
          (by rw [Fintype.card_fin, ENat.natCast_toNat_eq_self.mpr htop])
      exact le_antisymm ((hopt _).trans_eq hQle) hle
  · intro heq Q
    rw [heq, ← Q.toColoring_colorClasses_encard]
    exact Coloring.chromaticNumber_le_encard_colorClasses Q.toColoring

/-- Every simple graph `H` admits an optimal `ST`-partition. -/
theorem STPartition.exists_optimal {V : Type*} (H : SimpleGraph V) :
    ∃ P : STPartition H, P.IsOptimal := by
  by_cases htop : (H.lineGraph)ᶜ.chromaticNumber = ⊤
  · refine ⟨STPartition.ofColoring (H.lineGraph)ᶜ.selfColoring, fun Q ↦ ?_⟩
    by_cases hfin : Q.parts.Finite
    · have : Fintype Q.parts := hfin.fintype
      have hle : (H.lineGraph)ᶜ.chromaticNumber ≤ (Fintype.card Q.parts : ℕ∞) :=
        Q.toColoring.colorable.chromaticNumber_le
      rw [htop, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top _)
    · rw [Set.Infinite.encard_eq hfin]; exact le_top
  · obtain ⟨C⟩ := colorable_of_chromaticNumber_ne_top htop
    refine ⟨STPartition.ofColoring C, (STPartition.isOptimal_iff_parts_encard_eq _).mpr ?_⟩
    rw [STPartition.ofColoring_parts_encard]
    exact Coloring.isOptimal_of_card_eq C
      (by rw [Fintype.card_fin, ENat.natCast_toNat_eq_self.mpr htop])

/-- Convert a proper coloring of `kneserGraph V 2` into an `ST`-partition of `⊤`. -/
noncomputable def STPartition.ofKneserColoring {V α : Type*} [DecidableEq V]
    (C : (kneserGraph V 2).Coloring α) : STPartition (⊤ : SimpleGraph V) :=
  STPartition.ofColoring (C.comap (kneserGraphTwoIsoComplLineGraphTop V).symm.toHom)

/-- The number of parts in `STPartition.ofKneserColoring C` equals `C.colorClasses.encard`. -/
theorem STPartition.ofKneserColoring_parts_encard {V α : Type*} [DecidableEq V]
    (C : (kneserGraph V 2).Coloring α) :
    (STPartition.ofKneserColoring C).parts.encard = C.colorClasses.encard := by
  let e := kneserGraphTwoIsoComplLineGraphTop V
  rw [STPartition.ofKneserColoring, STPartition.ofColoring_parts_encard,
    colorClasses_comap_iso e.symm C]
  exact e.symm.surjective.preimage_injective.injOn.encard_image

/-- `STPartition.ofKneserColoring C` is optimal iff `C` is optimal. -/
theorem STPartition.ofKneserColoring_isOptimal_iff {V α : Type*} [DecidableEq V]
    (C : (kneserGraph V 2).Coloring α) :
    (STPartition.ofKneserColoring C).IsOptimal ↔ Coloring.IsOptimal C := by
  rw [STPartition.isOptimal_iff_parts_encard_eq, STPartition.ofKneserColoring_parts_encard,
    Coloring.isOptimal_iff, chromaticNumber_congr (kneserGraphTwoIsoComplLineGraphTop V)]

/-- The triangles of `STPartition.ofKneserColoring C` correspond bijectively to the
non-star-shaped color classes of `C`. -/
theorem STPartition.ofKneserColoring_triangles_encard {V α : Type*} [DecidableEq V]
    (C : (kneserGraph V 2).Coloring α) :
    (STPartition.ofKneserColoring C).triangles.encard = (nonStarShapedColorClasses C).encard := by
  let e := kneserGraphTwoIsoComplLineGraphTop V
  let C' := C.comap e.symm.toHom
  have hC' : C'.colorClasses = (Set.preimage e.symm) '' C.colorClasses :=
    colorClasses_comap_iso e.symm C
  let φ : nonStarShapedColorClasses C → (STPartition.ofKneserColoring C).triangles := fun K ↦
    let K' : Set (⊤ : SimpleGraph V).edgeSet := e.symm ⁻¹' K.1
    have hK' : K' ∈ C'.colorClasses := hC' ▸ Set.mem_image_of_mem _ K.2.1
    have htri : (STPart.exists_of_colorClass C' hK').choose.IsTriangle := by
      rcases (STPart.exists_of_colorClass C' hK').choose.isStar_or_isTriangle with hstar | htri
      · rw [(STPart.exists_of_colorClass C' hK').choose_spec.2] at hstar
        exfalso; apply K.2.2
        obtain ⟨c, hc⟩ := hstar
        refine ⟨c, by
          rintro _ ⟨s, hs, rfl⟩
          exact (mem_kneserGraphTwoIsoComplLineGraphTop_iff V s c).mp
            (hc (e s).1 ⟨e s, by simpa [K'] using hs, rfl⟩)⟩
      · exact htri
    ⟨(STPart.exists_of_colorClass C' hK').choose,
      ⟨by change _ ∈ (STPartition.ofColoring C').parts; exact ⟨⟨K', hK'⟩, rfl⟩, htri⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ h
      have he := congrArg (fun x ↦ x.1.edgeSet) h
      dsimp [φ] at he
      have hK1' : e.symm ⁻¹' K₁ ∈ C'.colorClasses := hC' ▸ Set.mem_image_of_mem _ hK₁.1
      have hK2' : e.symm ⁻¹' K₂ ∈ C'.colorClasses := hC' ▸ Set.mem_image_of_mem _ hK₂.1
      rw [(STPart.exists_of_colorClass C' hK1').choose_spec.1,
        (STPart.exists_of_colorClass C' hK2').choose_spec.1] at he
      exact Subtype.ext (e.symm.surjective.preimage_injective
        (Set.image_injective.mpr Subtype.val_injective he))
    · rintro ⟨p, hp, htri⟩
      change p ∈ (STPartition.ofColoring C').parts at hp
      obtain ⟨⟨K', hK'⟩, rfl⟩ := hp
      have hK'_img : K' ∈ (Set.preimage e.symm) '' C.colorClasses := hC' ▸ hK'
      obtain ⟨K, hK_mem, rfl⟩ := hK'_img
      have hK_nstar : ¬ IsStarShaped (Subtype.val '' K) := by
        rintro ⟨c, hc⟩
        have hstar : (STPart.exists_of_colorClass C' hK').choose.IsStar := by
          rw [(STPart.exists_of_colorClass C' hK').choose_spec.2]
          refine ⟨c, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          exact Sym2.mem_toFinset.mp (hc (e.symm x).1 ⟨e.symm x, hx, rfl⟩)
        dsimp only at htri
        cases hp' : (STPart.exists_of_colorClass C' hK').choose with
        | star => rw [hp'] at htri; exact htri.elim
        | triangle => rw [hp'] at hstar; exact hstar.elim
      exact ⟨⟨K, hK_mem, hK_nstar⟩, Subtype.ext rfl⟩
  exact ENat.card_congr (Equiv.ofBijective φ hbij).symm

/-- Two edges `(x₁, y₁)` and `(x₂, y₂)` of `⊤` corresponding to `2`-subsets `s` and `t` receive
the same color under `C` iff they lie in the same part of `STPartition.ofKneserColoring C`. -/
theorem STPartition.ofKneserColoring_color_eq_iff {V α : Type*} [DecidableEq V]
    (C : (kneserGraph V 2).Coloring α) {s t : {s : Finset V // s.card = 2}}
    {x₁ y₁ x₂ y₂ : V} (hx₁ : x₁ ∈ s.1) (hy₁ : y₁ ∈ s.1) (hxy₁ : x₁ ≠ y₁)
    (hx₂ : x₂ ∈ t.1) (hy₂ : y₂ ∈ t.1) (hxy₂ : x₂ ≠ y₂) :
    C s = C t ↔
      (STPartition.ofKneserColoring C).partOfEdge s(x₁, y₁)
          ((⊤ : SimpleGraph V).mem_edgeSet.mpr hxy₁) =
        (STPartition.ofKneserColoring C).partOfEdge s(x₂, y₂)
          ((⊤ : SimpleGraph V).mem_edgeSet.mpr hxy₂) := by
  let e := kneserGraphTwoIsoComplLineGraphTop V
  let C' := C.comap e.symm.toHom
  let P := STPartition.ofKneserColoring C
  let e₁ : (⊤ : SimpleGraph V).edgeSet := ⟨s(x₁, y₁), (⊤ : SimpleGraph V).mem_edgeSet.mpr hxy₁⟩
  let e₂ : (⊤ : SimpleGraph V).edgeSet := ⟨s(x₂, y₂), (⊤ : SimpleGraph V).mem_edgeSet.mpr hxy₂⟩
  have hs_pair : s.1 = {x₁, y₁} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx₁, Finset.singleton_subset_iff.mpr hy₁⟩)
    (by rw [s.2, Finset.card_pair hxy₁])).symm
  have ht_pair : t.1 = {x₂, y₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx₂, Finset.singleton_subset_iff.mpr hy₂⟩)
    (by rw [t.2, Finset.card_pair hxy₂])).symm
  have he₁_symm : e.symm e₁ = s := Subtype.ext (by
    rw [kneserGraphTwoIsoComplLineGraphTop_symm_apply_val]
    dsimp [e₁]; rw [Sym2.toFinset_mk_eq, hs_pair])
  have he₂_symm : e.symm e₂ = t := Subtype.ext (by
    rw [kneserGraphTwoIsoComplLineGraphTop_symm_apply_val]
    dsimp [e₂]; rw [Sym2.toFinset_mk_eq, ht_pair])
  have hK1 : C'.colorClass (C' e₁) ∈ C'.colorClasses := C'.mem_colorClasses
  have hK2 : C'.colorClass (C' e₂) ∈ C'.colorClasses := C'.mem_colorClasses
  have hp1 : P.partOfEdge e₁.1 e₁.2 = (STPart.exists_of_colorClass C' hK1).choose :=
    P.partOfEdge_eq_of_mem e₁.2 ⟨⟨_, hK1⟩, rfl⟩ (by
      rw [(STPart.exists_of_colorClass C' hK1).choose_spec.1]
      exact ⟨e₁, C'.mem_colorClass e₁, rfl⟩)
  have hp2 : P.partOfEdge e₂.1 e₂.2 = (STPart.exists_of_colorClass C' hK2).choose :=
    P.partOfEdge_eq_of_mem e₂.2 ⟨⟨_, hK2⟩, rfl⟩ (by
      rw [(STPart.exists_of_colorClass C' hK2).choose_spec.1]
      exact ⟨e₂, C'.mem_colorClass e₂, rfl⟩)
  change C s = C t ↔ P.partOfEdge e₁.1 e₁.2 = P.partOfEdge e₂.1 e₂.2
  rw [hp1, hp2, ← congrArg C he₁_symm, ← congrArg C he₂_symm]
  constructor
  · intro h
    have h' : C' e₁ = C' e₂ := h
    have hK_eq : C'.colorClass (C' e₁) = C'.colorClass (C' e₂) := by rw [h']
    have he_part : ∀ {K₁ K₂ : Set (⊤ : SimpleGraph V).edgeSet}
        (h1 : K₁ ∈ C'.colorClasses) (h2 : K₂ ∈ C'.colorClasses), K₁ = K₂ →
        (STPart.exists_of_colorClass C' h1).choose =
          (STPart.exists_of_colorClass C' h2).choose := fun h1 h2 hK ↦ by subst hK; rfl
    exact he_part hK1 hK2 hK_eq
  · intro h
    have he := congrArg STPart.edgeSet h
    rw [(STPart.exists_of_colorClass C' hK1).choose_spec.1,
      (STPart.exists_of_colorClass C' hK2).choose_spec.1] at he
    have he1_mem : e₁ ∈ C'.colorClass (C' e₂) :=
      (Set.image_injective.mpr Subtype.val_injective he) ▸ C'.mem_colorClass e₁
    exact he1_mem

end LineGraphAndKneserBridge

/-! ### 4. General Optimal `ST`-Partition Lemmas (`lem:min-tri`, `lem:min-tri1`) -/

section OptimalSTPartitionLemmas

private lemma third_vertex_of_triangle {V : Type*} {H : SimpleGraph V} {verts : Finset V}
    (hclique : H.IsNClique 3 verts) {x y : V} (hx : x ∈ verts) (hy : y ∈ verts) (hxy : x ≠ y) :
    ∃ z ∈ verts, x ≠ z ∧ y ≠ z := by
  classical
  have hsub : ({x, y} : Finset V) ⊂ verts :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, fun h ↦ by
        have := congrArg Finset.card h; rw [Finset.card_pair hxy, hclique.card_eq] at this; omega⟩
  obtain ⟨z, hz, hnz⟩ := Finset.exists_of_ssubset hsub
  exact ⟨z, hz, fun h ↦ hnz (by simp [h]), fun h ↦ hnz (by simp [h])⟩

/-- In an optimal `ST`-partition `P` of a finite graph `H`, at most one vertex of each triangle
in `P` can be the center of a star. -/
theorem STPartition.eq_of_isStarCenter_of_triangle_mem {V : Type*} [Finite V]
    {H : SimpleGraph V} {P : STPartition H} (hopt : P.IsOptimal)
    {verts : Finset V} {hclique : H.IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ P.parts)
    {x y : V} (hx : x ∈ verts) (hy : y ∈ verts)
    (hcx : P.IsStarCenter x) (hcy : P.IsStarCenter y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨pₓ, hpₓ, hstar_x⟩ := hcx
  obtain ⟨pᵧ, hpᵧ, hstar_y⟩ := hcy
  cases hpx_eq : pₓ with
  | triangle => rw [hpx_eq] at hstar_x; exact hstar_x.elim
  | star cₓ Lₓ hneₓ hadjₓ =>
    cases hpy_eq : pᵧ with
    | triangle => rw [hpy_eq] at hstar_y; exact hstar_y.elim
    | star cᵧ Lᵧ hneᵧ hadjᵧ =>
      rw [hpx_eq, STPart.isStarAt_star] at hstar_x
      rw [hpy_eq, STPart.isStarAt_star] at hstar_y
      cases hstar_x; cases hstar_y; subst hpx_eq hpy_eq
      obtain ⟨z, hz, hxz, hyz⟩ := third_vertex_of_triangle hclique hx hy hxy
      let T := STPart.triangle verts hclique
      let Sₓ := STPart.star x Lₓ hneₓ hadjₓ
      let Sᵧ := STPart.star y Lᵧ hneᵧ hadjᵧ
      let qₓ := STPart.star x (Lₓ ∪ {y, z}) (hneₓ.mono Set.subset_union_left) fun v hv ↦
        hv.elim (hadjₓ v) fun h ↦ h.elim (fun h1 ↦ h1 ▸ hclique.isClique hx hy hxy)
          (fun h2 ↦ h2 ▸ hclique.isClique hx hz hxz)
      let qᵧ := STPart.star y (Lᵧ ∪ {z}) (hneᵧ.mono Set.subset_union_left) fun v hv ↦
        hv.elim (hadjᵧ v) fun h ↦ h ▸ hclique.isClique hy hz hyz
      have hT_ne_x : T ≠ Sₓ := fun h ↦ by have := congrArg STPart.IsStar h; simp [T, Sₓ] at this
      have hT_ne_y : T ≠ Sᵧ := fun h ↦ by have := congrArg STPart.IsStar h; simp [T, Sᵧ] at this
      have hx_ne_y : Sₓ ≠ Sᵧ := fun h ↦ hxy (STPart.eq_of_isStarAt_of_isStarAt
        (p := Sₓ) (x := x) (y := y) rfl (h ▸ rfl))
      have hT_edge : T.edgeSet = {s(x, y), s(x, z), s(y, z)} :=
        edgeSet_triangle_eq_triple hclique hx hy hz hxy hxz hyz
      have hqx_edge : qₓ.edgeSet = Sₓ.edgeSet ∪ {s(x, y), s(x, z)} := by
        ext e; simp only [qₓ, Sₓ, STPart.mem_edgeSet_star_iff, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨v, hv, he⟩; rcases hv with h | rfl | rfl
          exacts [Or.inl ⟨v, h, he⟩, Or.inr (Or.inl he), Or.inr (Or.inr he)]
        · rintro (⟨v, hvL, he⟩ | he | he)
          exacts [⟨v, Or.inl hvL, he⟩, ⟨y, Or.inr (Or.inl rfl), he⟩, ⟨z, Or.inr (Or.inr rfl), he⟩]
      have hqy_edge : qᵧ.edgeSet = Sᵧ.edgeSet ∪ {s(y, z)} := by
        ext e; simp only [qᵧ, Sᵧ, STPart.mem_edgeSet_star_iff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨v, hv, he⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨v, h, he⟩) (fun h ↦ Or.inr (h ▸ he)),
          fun h ↦ h.elim (fun ⟨v, hvL, he⟩ ↦ ⟨v, Or.inl hvL, he⟩) (fun he ↦ ⟨z, Or.inr rfl, he⟩)⟩
      have hqx_sub : qₓ.edgeSet ⊆ Sₓ.edgeSet ∪ T.edgeSet := by
        rw [hqx_edge, hT_edge]; rintro e (he | rfl | rfl)
        exacts [Or.inl he, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
      have hqy_sub : qᵧ.edgeSet ⊆ Sᵧ.edgeSet ∪ T.edgeSet := by
        rw [hqy_edge, hT_edge]; rintro e (he | rfl)
        exacts [Or.inl he, Or.inr (Or.inr (Or.inr rfl))]
      have hqxy_disj : Disjoint qₓ.edgeSet qᵧ.edgeSet := by
        rw [hqx_edge, hqy_edge]; refine Disjoint.union_left ?_ ?_
        · refine Disjoint.union_right (P.pairwiseDisjoint hpₓ hpᵧ hx_ne_y) ?_
          rw [Set.disjoint_singleton_right]
          exact fun hm ↦ Set.disjoint_left.mp (P.pairwiseDisjoint hpₓ hT hT_ne_x.symm) hm
            (hT_edge ▸ by simp)
        · refine Disjoint.union_right ?_ ?_
          · rw [Set.disjoint_left]; intro e he1 he2
            exact Set.disjoint_left.mp (P.pairwiseDisjoint hT hpᵧ hT_ne_y)
              (hT_edge ▸ by rcases he1 with rfl | rfl <;> simp) he2
          · rw [Set.disjoint_singleton_right]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; grind
      let R : Set (STPart H) := P.parts \ {T, Sₓ, Sᵧ}
      have hdisj_R : ∀ r ∈ R, Disjoint qₓ.edgeSet r.edgeSet ∧ Disjoint qᵧ.edgeSet r.edgeSet :=
        fun r hr ↦
          ⟨Disjoint.mono_left hqx_sub (Disjoint.union_left
              (P.pairwiseDisjoint hpₓ hr.1 fun h ↦ hr.2 (Or.inr (Or.inl h.symm)))
              (P.pairwiseDisjoint hT hr.1 fun h ↦ hr.2 (Or.inl h.symm))),
            Disjoint.mono_left hqy_sub (Disjoint.union_left
              (P.pairwiseDisjoint hpᵧ hr.1 fun h ↦ hr.2 (Or.inr (Or.inr h.symm)))
              (P.pairwiseDisjoint hT hr.1 fun h ↦ hr.2 (Or.inl h.symm)))⟩
      let Q : STPartition H :=
        { parts := insert qₓ (insert qᵧ R)
          pairwiseDisjoint := fun a ha b hb hab ↦ by
            rcases ha with rfl | rfl | haR <;> rcases hb with rfl | rfl | hbR
            · exact absurd rfl hab
            · exact hqxy_disj
            · exact (hdisj_R b hbR).1
            · exact hqxy_disj.symm
            · exact absurd rfl hab
            · exact (hdisj_R b hbR).2
            · exact (hdisj_R a haR).1.symm
            · exact (hdisj_R a haR).2.symm
            · exact P.pairwiseDisjoint haR.1 hbR.1 hab
          biUnion_edgeSet := by
            rw [← P.biUnion_edgeSet]; ext e
            simp only [Set.mem_iUnion, Set.mem_insert_iff, exists_prop]
            constructor
            · rintro ⟨r, rfl | rfl | hrR, he⟩
              exacts [(hqx_sub he).elim (fun h ↦ ⟨Sₓ, hpₓ, h⟩) (fun h ↦ ⟨T, hT, h⟩),
                (hqy_sub he).elim (fun h ↦ ⟨Sᵧ, hpᵧ, h⟩) (fun h ↦ ⟨T, hT, h⟩), ⟨r, hrR.1, he⟩]
            · rintro ⟨r, hrP, he⟩
              by_cases hrT : r = T
              · rw [hrT, hT_edge] at he; rcases he with rfl | rfl | rfl
                exacts [⟨qₓ, Or.inl rfl, hqx_edge.symm ▸ Or.inr (Or.inl rfl)⟩,
                  ⟨qₓ, Or.inl rfl, hqx_edge.symm ▸ Or.inr (Or.inr rfl)⟩,
                  ⟨qᵧ, Or.inr (Or.inl rfl), hqy_edge.symm ▸ Or.inr rfl⟩]
              · by_cases hrX : r = Sₓ
                · exact ⟨qₓ, Or.inl rfl, hqx_edge.symm ▸ Or.inl (hrX ▸ he)⟩
                · by_cases hrY : r = Sᵧ
                  · exact ⟨qᵧ, Or.inr (Or.inl rfl), hqy_edge.symm ▸ Or.inl (hrY ▸ he)⟩
                  · exact ⟨r, Or.inr (Or.inr ⟨hrP, fun h ↦ by simp [hrT, hrX, hrY] at h⟩), he⟩ }
      have hRfin : R.Finite := P.parts_finite.subset Set.sdiff_subset
      have hP_eq : P.parts = insert T (insert Sₓ (insert Sᵧ R)) := by
        ext r; simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hr ↦ by by_cases h1 : r = T <;> by_cases h2 : r = Sₓ <;>
            by_cases h3 : r = Sᵧ <;> simp_all,
          fun h ↦ by rcases h with rfl | rfl | rfl | hrR; exacts [hT, hpₓ, hpᵧ, hrR.1]⟩
      obtain ⟨n, hn⟩ := hRfin.exists_encard_eq_coe
      have hPcard : P.parts.encard = (n : ℕ∞) + 3 := by
        rw [hP_eq, Set.encard_insert_of_notMem (by
              rintro (h | h | h); exacts [hT_ne_x h, hT_ne_y h, h.2 (Or.inl rfl)]),
          Set.encard_insert_of_notMem (by
              rintro (h | h); exacts [hx_ne_y h, h.2 (Or.inr (Or.inl rfl))]),
          Set.encard_insert_of_notMem (by intro hR; exact hR.2 (Or.inr (Or.inr rfl))),
          hn, add_assoc, add_assoc]; rfl
      have hQcard : Q.parts.encard ≤ (n : ℕ∞) + 2 :=
        (Set.encard_insert_le _ _).trans (add_le_add (Set.encard_insert_le R qᵧ) le_rfl) |>.trans
          (by rw [hn, add_assoc]; rfl)
      exact absurd (hopt Q) (not_le_of_gt (lt_of_le_of_lt hQcard
        (hPcard ▸ by exact_mod_cast (by omega : n + 2 < n + 3))))

private lemma isStarCenter_of_edge_not_inAnyTriangle {V : Type*} {H : SimpleGraph V}
    {P : STPartition H} {x a : V} (hx_tri : ¬ P.InAnyTriangle x)
    (hx_star : ¬ P.IsStarCenter x) (hxa : H.Adj x a) : P.IsStarCenter a := by
  let p := P.partOfEdge s(x, a) hxa
  have hp_mem : p ∈ P.parts := P.partOfEdge_mem hxa
  have hep : s(x, a) ∈ p.edgeSet := P.mem_partOfEdge_edgeSet hxa
  cases hp : p with
  | triangle verts hclique =>
    rw [hp, STPart.mem_edgeSet_triangle_iff] at hep
    obtain ⟨u, hu, v, hv, _, heq⟩ := hep
    have hx_verts : x ∈ verts := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    exact absurd ⟨p, hp_mem, by rw [hp]; exact hx_verts⟩ hx_tri
  | star c L hne hadj =>
    rw [hp, STPart.mem_edgeSet_star_iff] at hep
    obtain ⟨v, _, heq⟩ := hep
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd ⟨p, hp_mem, by rw [hp, STPart.isStarAt_star]; exact h1.symm⟩ hx_star
    · exact ⟨p, hp_mem, by rw [hp, STPart.isStarAt_star]; exact h2.symm⟩

/-- In an optimal `ST`-partition `P` of a finite graph `H` containing a triangle `T`, every
vertex `x` not belonging to any triangle of `P` that is adjacent to at least two distinct
vertices of `T` must be the center of a star in `P`. -/
theorem STPartition.isStarCenter_of_not_inAnyTriangle_of_two_adj {V : Type*} [Finite V]
    {H : SimpleGraph V} {P : STPartition H} (hopt : P.IsOptimal)
    {verts : Finset V} {hclique : H.IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ P.parts)
    {x : V} (hx : ¬ P.InAnyTriangle x) {a b : V} (hab : a ≠ b) (ha : a ∈ verts) (hb : b ∈ verts)
    (hxa : H.Adj x a) (hxb : H.Adj x b) : P.IsStarCenter x := by
  by_contra hncx
  exact hab (P.eq_of_isStarCenter_of_triangle_mem hopt hT ha hb
    (isStarCenter_of_edge_not_inAnyTriangle hx hncx hxa)
    (isStarCenter_of_edge_not_inAnyTriangle hx hncx hxb))

end OptimalSTPartitionLemmas

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive and negative witnesses for `SimpleGraph.IsStarShaped` on `Fin 4`. -/
theorem exists_isStarShaped_and_not_isStarShaped_fin_four :
    IsStarShaped ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Set (Finset (Fin 4))) ∧
      ¬ IsStarShaped ({({0, 1} : Finset (Fin 4)), {0, 2}, {1, 2}} : Set (Finset (Fin 4))) := by
  refine ⟨⟨0, fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> decide⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h01 : x ∈ ({0, 1} : Finset (Fin 4)) := hx {0, 1} (Or.inl rfl)
  have h02 : x ∈ ({0, 2} : Finset (Fin 4)) := hx {0, 2} (Or.inr (Or.inl rfl))
  have h12 : x ∈ ({1, 2} : Finset (Fin 4)) := hx {1, 2} (Or.inr (Or.inr rfl))
  fin_cases x <;> simp at h01 h02 h12

/-- Joint non-vacuity witness on `⊤ : SimpleGraph (Fin 4)`: an optimal `ST`-partition `P`
consisting of one triangle `{0, 1, 2}` and one star centered at `3` with leaves `{0, 1, 2}`. -/
theorem exists_optimal_stPartition_top_fin_four :
    ∃ (P : STPartition (⊤ : SimpleGraph (Fin 4)))
      (hclique : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4))),
      P.IsOptimal ∧ STPart.triangle {0, 1, 2} hclique ∈ P.parts ∧
        ¬ P.InAnyTriangle 3 ∧ P.IsStarCenter 3 ∧ P.parts.encard = 2 := by
  have hclique : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) :=
    ⟨fun _ _ _ _ huv ↦ huv, by decide⟩
  let T : STPart (⊤ : SimpleGraph (Fin 4)) := STPart.triangle {0, 1, 2} hclique
  let S : STPart (⊤ : SimpleGraph (Fin 4)) :=
    STPart.star 3 {0, 1, 2} ⟨0, Or.inl rfl⟩ fun v hv ↦ by rcases hv with rfl | rfl | rfl <;> decide
  have hTS : T ≠ S := fun h ↦ by dsimp [T, S] at h; cases h
  have hdisjTS : Disjoint T.edgeSet S.edgeSet := Set.disjoint_left.mpr fun e heT heS ↦ by
    obtain ⟨u, hu, v, hv, _, rfl⟩ := heT
    obtain ⟨w, _, heq⟩ := heS
    have h3 : (3 : Fin 4) ∈ s(u, v) := heq ▸ Sym2.mem_mk_left 3 w
    rcases Sym2.mem_iff.mp h3 with h3u | h3v
    · rw [← h3u] at hu; simp at hu
    · rw [← h3v] at hv; simp at hv
  let P : STPartition (⊤ : SimpleGraph (Fin 4)) :=
    { parts := {T, S}
      pairwiseDisjoint := fun a ha b hb hab ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hdisjTS
        · exact hdisjTS.symm
        · exact absurd rfl hab
      biUnion_edgeSet := by
        ext e; simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
        refine ⟨fun ⟨p, hp, hep⟩ ↦ hp.elim (fun h ↦ T.edgeSet_subset (h ▸ hep))
            (fun h ↦ S.edgeSet_subset (h ▸ hep)), fun he ↦ ?_⟩
        induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := he
        by_cases hu3 : u = 3
        · subst hu3; refine ⟨S, Or.inr rfl, v, ?_, rfl⟩; fin_cases v <;> simp_all
        · by_cases hv3 : v = 3
          · subst hv3; refine ⟨S, Or.inr rfl, u, ?_, Sym2.eq_swap⟩; fin_cases u <;> simp_all
          · refine ⟨T, Or.inl rfl, u, ?_, v, ?_, huv, rfl⟩ <;>
              (fin_cases u <;> fin_cases v <;> simp_all) }
  have hcard : P.parts.encard = 2 := Set.encard_pair hTS
  have hopt : P.IsOptimal := by
    rw [P.isOptimal_iff_parts_encard_eq, hcard]
    have hle : (2 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 4)).lineGraphᶜ.chromaticNumber := by
      rw [← chromaticNumber_congr (kneserGraphTwoIsoComplLineGraphTop (Fin 4))]
      exact two_le_chromaticNumber_of_adj
        ((kneserGraph_adj_iff_disjoint (V := Fin 4) (r := 2) (by decide)
          ⟨{0, 1}, by decide⟩ ⟨{2, 3}, by decide⟩).mpr (by decide))
    have hge : (⊤ : SimpleGraph (Fin 4)).lineGraphᶜ.chromaticNumber ≤ 2 := by
      rw [← hcard, ← P.toColoring_colorClasses_encard]
      exact Coloring.chromaticNumber_le_encard_colorClasses P.toColoring
    exact (le_antisymm hge hle).symm
  refine ⟨P, hclique, hopt, Or.inl rfl, ?_, ⟨S, Or.inr rfl, rfl⟩, hcard⟩
  rintro ⟨p, rfl | rfl, hp⟩
  · simp [T] at hp
  · exact hp

end NonVacuityWitnesses

end Papers.arxiv_2201_05605
