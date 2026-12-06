module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02599.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort

/-!
# Permutation Graphs, Bipartite Permutation Graphs, and Strong Bipartite Orderings

This module formalizes permutation graphs, bipartite permutation graphs, strong bipartite
orderings, and the Spinrad–Brandstädt–Stewart characterization from Gómez and Gutiérrez, *Path
eccentricity of graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Permutation and bipartite permutation graphs**: `IsPermutationGraph`,
  `isPermutationGraph_def`, `isPermutationGraph_iff`, `iso_isPermutationGraph_iff`,
  `IsPermutationGraph.induce`, `IsBipartitePermutationGraph`, `isBipartitePermutationGraph_def`,
  `isBipartitePermutationGraph_iff`, `iso_isBipartitePermutationGraph_iff`,
  `IsBipartitePermutationGraph.induce`.
- **Strong bipartite orderings and Spinrad–Brandstädt–Stewart characterization**:
  `IsStrongBipartiteOrdering`, `isStrongBipartiteOrdering_iff`,
  `IsStrongBipartiteOrdering.of_forall_exists_adj`, `IsStrongBipartiteOrdering.of_connected`,
  `IsStrongBipartiteOrdering.symm`, `IsStrongBipartiteOrdering.rev`,
  `IsStrongBipartiteOrdering.adj_zero`,
  `IsBipartitePermutationGraph.exists_strongBipartiteOrdering`,
  `IsStrongBipartiteOrdering.isBipartitePermutationGraph`,
  `spinrad_bipartitePermutation_iff_strongOrdering`,
  `spinrad_bipartitePermutation_iff_strongOrdering_of_connected`.

## Source correspondence

- `convex.tex` lines 151–165: `IsPermutationGraph`, `IsBipartitePermutationGraph`,
  `IsStrongBipartiteOrdering`, `IsStrongBipartiteOrdering.of_connected`,
  `spinrad_bipartitePermutation_iff_strongOrdering`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 1. Permutation Graphs and Bipartite Permutation Graphs -/

section PermutationGraphs

variable {V W : Type*}

/-- A simple graph `G` is a **permutation graph** if its vertices can be identified with `Fin n`
so that adjacency is given by inversions of some permutation `π : Equiv.Perm (Fin n)`. -/
@[expose]
def IsPermutationGraph (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (e : V ≃ Fin n) (π : Equiv.Perm (Fin n)),
    ∀ u v : V, G.Adj u v ↔
      (e u < e v ∧ π (e v) < π (e u)) ∨ (e v < e u ∧ π (e u) < π (e v))

/-- Definitional expansion of `IsPermutationGraph`. -/
theorem isPermutationGraph_def (G : SimpleGraph V) :
    IsPermutationGraph G =
      ∃ (n : ℕ) (e : V ≃ Fin n) (π : Equiv.Perm (Fin n)),
        ∀ u v : V, G.Adj u v ↔
          (e u < e v ∧ π (e v) < π (e u)) ∨ (e v < e u ∧ π (e u) < π (e v)) := rfl

/-- Logical characterization of `IsPermutationGraph`. -/
@[grind =]
theorem isPermutationGraph_iff {G : SimpleGraph V} :
    IsPermutationGraph G ↔
      ∃ (n : ℕ) (e : V ≃ Fin n) (π : Equiv.Perm (Fin n)),
        ∀ u v : V, G.Adj u v ↔
          (e u < e v ∧ π (e v) < π (e u)) ∨ (e v < e u ∧ π (e u) < π (e v)) := Iff.rfl

/-- Graph isomorphisms preserve permutation graphs. -/
theorem IsPermutationGraph.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : IsPermutationGraph G) : IsPermutationGraph H := by
  obtain ⟨n, e, π, hadj⟩ := hG
  exact ⟨n, f.toEquiv.symm.trans e, π, fun u v ↦ (f.symm.map_adj_iff).symm.trans (hadj _ _)⟩

/-- Graph isomorphisms preserve and reflect `IsPermutationGraph`. -/
theorem iso_isPermutationGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsPermutationGraph G ↔ IsPermutationGraph H :=
  ⟨IsPermutationGraph.map_iso f, IsPermutationGraph.map_iso f.symm⟩

/-- Every edgeless finite graph is a permutation graph witnessed by the identity permutation. -/
theorem IsPermutationGraph.bot [Finite V] : IsPermutationGraph (⊥ : SimpleGraph V) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, Fintype.equivFin V, Equiv.refl _, fun u v ↦ ?_⟩
  simp only [bot_adj, Equiv.refl_apply, false_iff]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact lt_asymm h1 h2

private theorem exists_orderEquivFin_of_injective {α β : Type*} [Fintype α] [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ x y : α, e x < e y ↔ f x < f y := by
  classical
  let S : Finset β := Finset.univ.image f
  let iso : Fin (Fintype.card α) ≃o ↑S := S.orderIsoOfFin (Finset.card_image_of_injective _ hf)
  let eqS : α ≃ ↑S := Equiv.ofBijective
    (fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)
    ⟨fun x y h ↦ hf (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy; exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨eqS.trans iso.toEquiv.symm, fun x y ↦ ?_⟩
  change iso.symm (eqS x) < iso.symm (eqS y) ↔ f x < f y
  exact OrderIso.lt_iff_lt iso.symm

/-- Induced subgraphs of permutation graphs are permutation graphs. -/
theorem IsPermutationGraph.induce {G : SimpleGraph V} (hG : IsPermutationGraph G) (S : Set V) :
    IsPermutationGraph (G.induce S) := by
  classical
  obtain ⟨n, e, π, hadj⟩ := hG
  have : Finite V := Finite.of_equiv (Fin n) e.symm
  let _ : Fintype ↑S := Fintype.ofFinite ↑S
  obtain ⟨eS, heS_lt⟩ := exists_orderEquivFin_of_injective (fun x : ↑S ↦ e x.1)
    (fun x y hxy ↦ Subtype.ext (e.injective hxy))
  obtain ⟨eS₂, heS₂_lt⟩ := exists_orderEquivFin_of_injective (fun x : ↑S ↦ π (e x.1))
    (fun x y hxy ↦ Subtype.ext (e.injective (π.injective hxy)))
  let πS : Equiv.Perm (Fin (Fintype.card ↑S)) := eS.symm.trans eS₂
  have hπS_lt : ∀ x y : ↑S, πS (eS x) < πS (eS y) ↔ π (e x.1) < π (e y.1) := fun x y ↦ by
    have hx : πS (eS x) = eS₂ x := by simp [πS]
    have hy : πS (eS y) = eS₂ y := by simp [πS]
    rw [hx, hy, heS₂_lt]
  refine ⟨Fintype.card ↑S, eS, πS, fun x y ↦ ?_⟩
  change G.Adj x.1 y.1 ↔ _
  rw [hadj x.1 y.1, heS_lt, heS_lt, hπS_lt, hπS_lt]

/-- A simple graph `G` is a **bipartite permutation graph** if it is both bipartite and a
permutation graph. -/
@[expose]
def IsBipartitePermutationGraph (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ IsPermutationGraph G

/-- Definitional expansion of `IsBipartitePermutationGraph`. -/
theorem isBipartitePermutationGraph_def (G : SimpleGraph V) :
    IsBipartitePermutationGraph G = (G.IsBipartite ∧ IsPermutationGraph G) := rfl

/-- Logical characterization of `IsBipartitePermutationGraph`. -/
@[simp, grind =]
theorem isBipartitePermutationGraph_iff {G : SimpleGraph V} :
    IsBipartitePermutationGraph G ↔ G.IsBipartite ∧ IsPermutationGraph G := Iff.rfl

/-- Graph isomorphisms preserve bipartite permutation graphs. -/
theorem IsBipartitePermutationGraph.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : IsBipartitePermutationGraph G) : IsBipartitePermutationGraph H := by
  obtain ⟨⟨c⟩, hperm⟩ := hG
  exact ⟨⟨c.comp f.symm.toHom⟩, hperm.map_iso f⟩

/-- Graph isomorphisms preserve and reflect `IsBipartitePermutationGraph`. -/
theorem iso_isBipartitePermutationGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsBipartitePermutationGraph G ↔ IsBipartitePermutationGraph H :=
  ⟨IsBipartitePermutationGraph.map_iso f, IsBipartitePermutationGraph.map_iso f.symm⟩

/-- Induced subgraphs of bipartite permutation graphs are bipartite permutation graphs. -/
theorem IsBipartitePermutationGraph.induce {G : SimpleGraph V} (hG : IsBipartitePermutationGraph G)
    (S : Set V) : IsBipartitePermutationGraph (G.induce S) := by
  obtain ⟨⟨c⟩, hperm⟩ := hG
  exact ⟨⟨c.comp (Embedding.induce S).toHom⟩, hperm.induce S⟩

end PermutationGraphs

/-! ### 2. Strong Bipartite Orderings and Spinrad–Brandstädt–Stewart Characterization -/

section StrongOrdering

variable {V : Type*}

/-- A **strong bipartite ordering** of a bipartite graph `G` with covering bipartition `(X, Y)`
consists of linear orderings `xOrd : Fin n ≃ ↑X` and `yOrd : Fin m ≃ ↑Y` satisfying both the
cross-closure property $(\star)$ and biconvexity ($X$-convexity and $Y$-convexity). -/
structure IsStrongBipartiteOrdering (G : SimpleGraph V) (X Y : Set V) {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Prop where
  bipartite : G.IsBipartiteWith X Y
  cover : X ∪ Y = Set.univ
  cross : ∀ ⦃i k : Fin n⦄ ⦃a c : Fin m⦄, i ≤ k → a ≤ c →
    G.Adj (xOrd i).1 (yOrd c).1 → G.Adj (xOrd k).1 (yOrd a).1 →
    G.Adj (xOrd i).1 (yOrd a).1 ∧ G.Adj (xOrd k).1 (yOrd c).1
  xConvex : ∀ ⦃i j k : Fin n⦄ ⦃a : Fin m⦄, i ≤ j → j ≤ k →
    G.Adj (xOrd i).1 (yOrd a).1 → G.Adj (xOrd k).1 (yOrd a).1 →
    G.Adj (xOrd j).1 (yOrd a).1
  yConvex : ∀ ⦃i : Fin n⦄ ⦃a b c : Fin m⦄, a ≤ b → b ≤ c →
    G.Adj (xOrd i).1 (yOrd a).1 → G.Adj (xOrd i).1 (yOrd c).1 →
    G.Adj (xOrd i).1 (yOrd b).1

/-- Logical characterization of `IsStrongBipartiteOrdering`. -/
@[grind =]
theorem isStrongBipartiteOrdering_iff {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} :
    IsStrongBipartiteOrdering G X Y xOrd yOrd ↔
      G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
      (∀ ⦃i k : Fin n⦄ ⦃a c : Fin m⦄, i ≤ k → a ≤ c →
        G.Adj (xOrd i).1 (yOrd c).1 → G.Adj (xOrd k).1 (yOrd a).1 →
        G.Adj (xOrd i).1 (yOrd a).1 ∧ G.Adj (xOrd k).1 (yOrd c).1) ∧
      (∀ ⦃i j k : Fin n⦄ ⦃a : Fin m⦄, i ≤ j → j ≤ k →
        G.Adj (xOrd i).1 (yOrd a).1 → G.Adj (xOrd k).1 (yOrd a).1 →
        G.Adj (xOrd j).1 (yOrd a).1) ∧
      (∀ ⦃i : Fin n⦄ ⦃a b c : Fin m⦄, a ≤ b → b ≤ c →
        G.Adj (xOrd i).1 (yOrd a).1 → G.Adj (xOrd i).1 (yOrd c).1 →
        G.Adj (xOrd i).1 (yOrd b).1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

theorem mem_xOrd_of_mem {X : Set V} {n : ℕ} (xOrd : Fin n ≃ ↑X) {v : V} (hv : v ∈ X) :
    ∃ i : Fin n, v = (xOrd i).1 :=
  ⟨xOrd.symm ⟨v, hv⟩, (Subtype.ext_iff.mp (xOrd.apply_symm_apply ⟨v, hv⟩)).symm⟩

theorem IsStrongBipartiteOrdering.exists_ord {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (v : V) :
    (∃ i : Fin n, v = (xOrd i).1) ∨ (∃ a : Fin m, v = (yOrd a).1) := by
  rcases hS.cover ▸ Set.mem_univ v with hvX | hvY
  · exact Or.inl (mem_xOrd_of_mem xOrd hvX)
  · exact Or.inr (mem_xOrd_of_mem yOrd hvY)

theorem IsStrongBipartiteOrdering.xOrd_ne_yOrd {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin n) (a : Fin m) :
    (xOrd i).1 ≠ (yOrd a).1 :=
  fun h ↦ Set.disjoint_left.mp hS.bipartite.disjoint (xOrd i).2 (h ▸ (yOrd a).2)

theorem IsStrongBipartiteOrdering.adj_xOrd_imp {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin n} {w : V}
    (h : G.Adj (xOrd i).1 w) : ∃ a : Fin m, w = (yOrd a).1 ∧ G.Adj (xOrd i).1 (yOrd a).1 := by
  obtain ⟨a, rfl⟩ := mem_xOrd_of_mem yOrd (hS.bipartite.mem_of_mem_adj (xOrd i).2 h)
  exact ⟨a, rfl, h⟩

theorem IsStrongBipartiteOrdering.adj_yOrd_imp {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {a : Fin m} {w : V}
    (h : G.Adj w (yOrd a).1) : ∃ i : Fin n, w = (xOrd i).1 ∧ G.Adj (xOrd i).1 (yOrd a).1 := by
  obtain ⟨i, rfl⟩ := mem_xOrd_of_mem xOrd (hS.bipartite.mem_of_mem_adj' (yOrd a).2 h)
  exact ⟨i, rfl, h⟩

/-- In any bipartite graph without isolated vertices, the cross-closure property $(\star)$ alone
implies both $X$-convexity and $Y$-convexity (Yu and Chen). -/
theorem IsStrongBipartiteOrdering.of_forall_exists_adj {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hnoIso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcross : ∀ ⦃i k : Fin n⦄ ⦃a c : Fin m⦄, i ≤ k → a ≤ c →
      G.Adj (xOrd i).1 (yOrd c).1 → G.Adj (xOrd k).1 (yOrd a).1 →
      G.Adj (xOrd i).1 (yOrd a).1 ∧ G.Adj (xOrd k).1 (yOrd c).1) :
    IsStrongBipartiteOrdering G X Y xOrd yOrd where
  bipartite := hbip
  cover := hcov
  cross := hcross
  xConvex i j k a hij hjk hia hka := by
    obtain ⟨w, hjw⟩ := hnoIso (xOrd j).1
    obtain ⟨b, rfl⟩ := mem_xOrd_of_mem yOrd (hbip.mem_of_mem_adj (xOrd j).2 hjw)
    rcases le_total b a with hba | hab
    · exact (hcross hij hba hia hjw).2
    · exact (hcross hjk hab hjw hka).1
  yConvex i a b c hab hbc hia hic := by
    obtain ⟨w, hbw⟩ := hnoIso (yOrd b).1
    obtain ⟨j, rfl⟩ := mem_xOrd_of_mem xOrd (hbip.mem_of_mem_adj' (yOrd b).2 hbw.symm)
    rcases le_total j i with hji | hij
    · exact (hcross hji hab hbw.symm hia).2
    · exact (hcross hij hbc hic hbw.symm).1

theorem exists_adj_of_ne {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hne : u ≠ v) : ∃ w : V, G.Adj u w := by
  obtain ⟨W⟩ := hconn u v
  cases W with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

private theorem forall_exists_adj_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) (v : V) : ∃ w : V, G.Adj v w := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  exact exists_adj_of_ne hconn huv.symm

/-- In a finite connected bipartite graph on at least two vertices, the cross-closure property
$(\star)$ alone gives a strong bipartite ordering. -/
theorem IsStrongBipartiteOrdering.of_connected [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V)
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hcross : ∀ ⦃i k : Fin n⦄ ⦃a c : Fin m⦄, i ≤ k → a ≤ c →
      G.Adj (xOrd i).1 (yOrd c).1 → G.Adj (xOrd k).1 (yOrd a).1 →
      G.Adj (xOrd i).1 (yOrd a).1 ∧ G.Adj (xOrd k).1 (yOrd c).1) :
    IsStrongBipartiteOrdering G X Y xOrd yOrd :=
  of_forall_exists_adj hbip hcov (forall_exists_adj_of_connected hconn hcard) hcross

/-- Swapping the two parts `(X, Y)` and their orderings preserves strong bipartite orderings. -/
theorem IsStrongBipartiteOrdering.symm {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) :
    IsStrongBipartiteOrdering G Y X yOrd xOrd where
  bipartite := hS.bipartite.symm
  cover := Set.union_comm X Y ▸ hS.cover
  cross _ _ _ _ hac hik hai hck :=
    ⟨(hS.cross hik hac hck.symm hai.symm).1.symm, (hS.cross hik hac hck.symm hai.symm).2.symm⟩
  xConvex _ _ _ _ hab hbc hai hci := (hS.yConvex hab hbc hai.symm hci.symm).symm
  yConvex _ _ _ _ hij hjk hai hka := (hS.xConvex hij hjk hai.symm hka.symm).symm

/-- Simultaneously reversing both `xOrd` and `yOrd` preserves strong bipartite orderings. -/
theorem IsStrongBipartiteOrdering.rev {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) :
    IsStrongBipartiteOrdering G X Y (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) where
  bipartite := hS.bipartite
  cover := hS.cover
  cross _ _ _ _ hik hac hic hka :=
    ⟨(hS.cross (Fin.rev_le_rev.mpr hik) (Fin.rev_le_rev.mpr hac) hka hic).2,
      (hS.cross (Fin.rev_le_rev.mpr hik) (Fin.rev_le_rev.mpr hac) hka hic).1⟩
  xConvex _ _ _ _ hij hjk hia hka :=
    hS.xConvex (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hka hia
  yConvex _ _ _ _ hab hbc hia hic :=
    hS.yConvex (Fin.rev_le_rev.mpr hbc) (Fin.rev_le_rev.mpr hab) hic hia

/-- In a connected graph with a strong bipartite ordering and both parts nonempty, the first vertex
of `X` is adjacent to the first vertex of `Y`. -/
theorem IsStrongBipartiteOrdering.adj_zero {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (hn : 0 < n) (hm : 0 < m) :
    G.Adj (xOrd ⟨0, hn⟩).1 (yOrd ⟨0, hm⟩).1 := by
  have hne := hS.xOrd_ne_yOrd ⟨0, hn⟩ ⟨0, hm⟩
  obtain ⟨w₁, hw₁⟩ := exists_adj_of_ne hconn hne
  obtain ⟨w₂, hw₂⟩ := exists_adj_of_ne hconn hne.symm
  obtain ⟨c, _, hadj1⟩ := hS.adj_xOrd_imp hw₁
  obtain ⟨k, _, hadj2⟩ := hS.adj_yOrd_imp hw₂.symm
  exact (hS.cross (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    hadj1 hadj2).1

private theorem not_triangle_of_isBipartite {G : SimpleGraph V} (hbip : G.IsBipartite)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  obtain ⟨c⟩ := hbip
  have h1 : (c u).1 ≠ (c v).1 := fun h ↦ c.valid huv (Fin.ext h)
  have h2 : (c v).1 ≠ (c w).1 := fun h ↦ c.valid hvw (Fin.ext h)
  have h3 : (c u).1 ≠ (c w).1 := fun h ↦ c.valid huw (Fin.ext h)
  have := (c u).2; have := (c v).2; have := (c w).2; omega

/-- Forward direction of Spinrad–Brandstädt–Stewart: every finite connected bipartite permutation
graph on at least two vertices admits a covering bipartition with both parts nonempty and a strong
bipartite ordering. -/
theorem IsBipartitePermutationGraph.exists_strongBipartiteOrdering [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) (hG : IsBipartitePermutationGraph G) :
    ∃ (X Y : Set V) (n m : ℕ) (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y),
      X.Nonempty ∧ Y.Nonempty ∧ IsStrongBipartiteOrdering G X Y xOrd yOrd := by
  classical
  obtain ⟨hbip, N, e, π, hadj⟩ := hG
  have hnoIso : ∀ v : V, ∃ w : V, G.Adj v w := forall_exists_adj_of_connected hconn hcard
  let X : Set V := {v : V | ∃ w : V, G.Adj v w ∧ e v < e w}
  let Y : Set V := {v : V | ∃ w : V, G.Adj v w ∧ e w < e v}
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]
    rintro v ⟨u, hvu, hevu⟩ ⟨w, hvw, hewv⟩
    have hπuv : π (e u) < π (e v) :=
      ((hadj v u).mp hvu).elim And.right fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt_of_gt hevu)
    have hπvw : π (e v) < π (e w) :=
      ((hadj w v).mp hvw.symm).elim And.right fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt_of_gt hewv)
    exact not_triangle_of_isBipartite hbip hvw.symm hvu
      ((hadj w u).mpr (Or.inl ⟨lt_trans hewv hevu, lt_trans hπuv hπvw⟩))
  have hcov : X ∪ Y = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨w, hvw⟩ := hnoIso v
    rcases lt_trichotomy (e v) (e w) with hlt | heq | hgt
    · exact Or.inl ⟨w, hvw, hlt⟩
    · exact absurd (e.injective heq) (G.ne_of_adj hvw)
    · exact Or.inr ⟨w, hvw, hgt⟩
  have hbipXY : G.IsBipartiteWith X Y := ⟨hdisj, fun u v huv ↦ by
    rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
    · exact Or.inl ⟨⟨v, huv, hlt⟩, ⟨u, huv.symm, hlt⟩⟩
    · exact absurd (e.injective heq) (G.ne_of_adj huv)
    · exact Or.inr ⟨⟨v, huv, hgt⟩, ⟨u, huv.symm, hgt⟩⟩⟩
  have := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hvw₀⟩ := hnoIso v₀
  have ⟨hXne, hYne⟩ : X.Nonempty ∧ Y.Nonempty :=
    (hbipXY.mem_of_adj hvw₀).elim (fun ⟨h1, h2⟩ ↦ ⟨⟨v₀, h1⟩, ⟨w₀, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨⟨w₀, h2⟩, ⟨v₀, h1⟩⟩)
  let _ : Fintype ↑X := Fintype.ofFinite ↑X
  let _ : Fintype ↑Y := Fintype.ofFinite ↑Y
  let n := Fintype.card ↑X
  let m := Fintype.card ↑Y
  obtain ⟨eX, heX_lt⟩ := exists_orderEquivFin_of_injective (fun x : ↑X ↦ e x.1)
    (fun x y hxy ↦ Subtype.ext (e.injective hxy))
  let xOrd : Fin n ≃ ↑X := eX.symm
  have hxOrd_le : ∀ i k : Fin n, i ≤ k ↔ e (xOrd i).1 ≤ e (xOrd k).1 := fun i k ↦ by
    have h := (heX_lt (xOrd k) (xOrd i)).not
    simpa [not_lt, xOrd] using h
  obtain ⟨eY, heY_lt⟩ := exists_orderEquivFin_of_injective (fun y : ↑Y ↦ e y.1)
    (fun x y hxy ↦ Subtype.ext (e.injective hxy))
  let yOrd : Fin m ≃ ↑Y := eY.symm
  have hyOrd_le : ∀ a c : Fin m, a ≤ c ↔ e (yOrd a).1 ≤ e (yOrd c).1 := fun a c ↦ by
    have h := (heY_lt (yOrd c) (yOrd a)).not
    simpa [not_lt, yOrd] using h
  have hmono_π : ∀ {S : Set V}, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      ∀ u ∈ S, ∀ v ∈ S, e u ≤ e v → π (e u) ≤ π (e v) := by
    intro S hind u hu v hv heuv
    rcases eq_or_lt_of_le heuv with heq | helt
    · exact heq ▸ le_rfl
    · by_contra hnot
      exact hind u hu v hv ((hadj u v).mpr (Or.inl ⟨helt, lt_of_not_ge hnot⟩))
  have hxInd : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := fun u hu v hv h ↦
    Set.disjoint_left.mp hdisj hv (hbipXY.mem_of_mem_adj hu h)
  have hyInd : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := fun u hu v hv h ↦
    Set.disjoint_left.mp hdisj (hbipXY.mem_of_mem_adj' hv h) hu
  have hadj_XY : ∀ (i : Fin n) (a : Fin m),
      G.Adj (xOrd i).1 (yOrd a).1 ↔
        e (xOrd i).1 < e (yOrd a).1 ∧ π (e (yOrd a).1) < π (e (xOrd i).1) := by
    intro i a; rw [hadj]; refine ⟨fun h ↦ h.elim id fun ⟨helt, hπ⟩ ↦ ?_, Or.inl⟩
    have haX : (yOrd a).1 ∈ X := ⟨(xOrd i).1, ((hadj _ _).mpr (Or.inr ⟨helt, hπ⟩)).symm, helt⟩
    exact absurd (yOrd a).2 (Set.disjoint_left.mp hdisj haX)
  refine ⟨X, Y, n, m, xOrd, yOrd, hXne, hYne,
    IsStrongBipartiteOrdering.of_forall_exists_adj hbipXY hcov hnoIso ?_⟩
  intro i k a c hik hac hic hka
  rw [hadj_XY] at hic hka ⊢; rw [hadj_XY]
  have hei := (hxOrd_le i k).mp hik
  have hea := (hyOrd_le a c).mp hac
  have hπi := hmono_π hxInd _ (xOrd i).2 _ (xOrd k).2 hei
  have hπa := hmono_π hyInd _ (yOrd a).2 _ (yOrd c).2 hea
  exact ⟨⟨lt_of_le_of_lt hei hka.1, lt_of_le_of_lt hπa hic.2⟩,
    ⟨lt_of_lt_of_le hka.1 hea, lt_of_lt_of_le hic.2 hπi⟩⟩

private def stepEncode {n m : ℕ} (r : Fin m → Fin n) : Fin n ⊕ Fin m → ℕ
  | Sum.inl i => i.1 * (m + 1)
  | Sum.inr a => (r a).1 * (m + 1) + (a.1 + 1)

private theorem stepEncode_props {n m : ℕ} {r : Fin m → Fin n} (hr : Monotone r) :
    Function.Injective (stepEncode r) ∧
      (∀ i k : Fin n, stepEncode r (.inl i) < stepEncode r (.inl k) ↔ i < k) ∧
      (∀ a c : Fin m, stepEncode r (.inr a) < stepEncode r (.inr c) ↔ a < c) ∧
      (∀ (i : Fin n) (a : Fin m), stepEncode r (.inl i) < stepEncode r (.inr a) ↔ i ≤ r a) := by
  have hinl : ∀ i k : Fin n, stepEncode r (.inl i) < stepEncode r (.inl k) ↔ i < k :=
    fun _ _ ↦ Nat.mul_lt_mul_right (Nat.succ_pos m)
  have hinr : ∀ a c : Fin m, stepEncode r (.inr a) < stepEncode r (.inr c) ↔ a < c := by
    intro a c; simp only [stepEncode]; refine ⟨fun h ↦ ?_, fun hac ↦ ?_⟩
    · by_contra hnot; have hca := le_of_not_gt hnot
      have := Nat.mul_le_mul_right (m + 1) (Fin.le_iff_val_le_val.mp (hr hca))
      have : c.1 ≤ a.1 := hca; omega
    · rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp (hr hac.le)) with heq | hlt
      · rw [heq]; have : a.1 < c.1 := hac; omega
      · have := Nat.mul_le_mul_right (m + 1) hlt; have := a.2; linarith [add_mul (r a).1 1 (m + 1)]
  have hmix : ∀ (i : Fin n) (a : Fin m),
      stepEncode r (.inl i) < stepEncode r (.inr a) ↔ i ≤ r a := by
    intro i a; simp only [stepEncode, Fin.le_iff_val_le_val]; have := a.2
    refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
    · by_contra hnot
      have := Nat.mul_le_mul_right (m + 1) (show (r a).1 + 1 ≤ i.1 by omega)
      linarith [add_mul (r a).1 1 (m + 1)]
    · have := Nat.mul_le_mul_right (m + 1) hle; omega
  have hne : ∀ (i : Fin n) (a : Fin m), stepEncode r (.inl i) ≠ stepEncode r (.inr a) := by
    intro i a h; have hmod := congr_arg (· % (m + 1)) h
    simp only [stepEncode, Nat.mul_mod_left, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ a.2)] at hmod; omega
  refine ⟨fun u v huv ↦ ?_, hinl, hinr, hmix⟩
  cases u with
  | inl i => cases v with
    | inl k =>
      rcases lt_trichotomy i k with h | rfl | h
      · exact absurd huv (ne_of_lt ((hinl i k).mpr h))
      · rfl
      · exact absurd huv (ne_of_gt ((hinl k i).mpr h))
    | inr a => exact absurd huv (hne i a)
  | inr a => cases v with
    | inl i => exact absurd huv.symm (hne i a)
    | inr c =>
      rcases lt_trichotomy a c with h | rfl | h
      · exact absurd huv (ne_of_lt ((hinr a c).mpr h))
      · rfl
      · exact absurd huv (ne_of_gt ((hinr c a).mpr h))

/-- Backward direction of Spinrad–Brandstädt–Stewart: every connected graph admitting a strong
bipartite ordering is a bipartite permutation graph. -/
theorem IsStrongBipartiteOrdering.isBipartitePermutationGraph {G : SimpleGraph V} {X Y : Set V}
    {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected) :
    IsBipartitePermutationGraph G := by
  classical
  have hXfin : X.Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin n) xOrd)
  have hYfin : Y.Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin m) yOrd)
  have : Finite V := Set.finite_univ_iff.mp (hS.cover ▸ hXfin.union hYfin)
  refine ⟨hS.bipartite.isBipartite, ?_⟩
  by_cases hnm : n = 0 ∨ m = 0
  · have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro huv
      rcases hS.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩ <;>
        rcases hnm with rfl | rfl
      · exact isEmptyElim (xOrd.symm ⟨u, huX⟩)
      · exact isEmptyElim (yOrd.symm ⟨v, hvY⟩)
      · exact isEmptyElim (xOrd.symm ⟨v, hvX⟩)
      · exact isEmptyElim (yOrd.symm ⟨u, huY⟩)
    exact hbot ▸ IsPermutationGraph.bot
  · push Not at hnm
    have hn : 0 < n := Nat.pos_of_ne_zero hnm.1
    have hm : 0 < m := Nat.pos_of_ne_zero hnm.2
    have hcard : 2 ≤ Nat.card V := by
      let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hS.xOrd_ne_yOrd ⟨0, hn⟩ ⟨0, hm⟩⟩⟩
    have hnoIso := forall_exists_adj_of_connected hconn hcard
    let SY (i : Fin n) : Finset (Fin m) := Finset.univ.filter (fun a ↦ G.Adj (xOrd i).1 (yOrd a).1)
    have hSYne : ∀ i, (SY i).Nonempty := fun i ↦ by
      obtain ⟨w, hw⟩ := hnoIso (xOrd i).1; obtain ⟨a, _, ha⟩ := hS.adj_xOrd_imp hw
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    let rY (i : Fin n) : Fin m := (SY i).max' (hSYne i)
    have hadj_rY : ∀ i, G.Adj (xOrd i).1 (yOrd (rY i)).1 :=
      fun i ↦ (Finset.mem_filter.mp ((SY i).max'_mem (hSYne i))).2
    have hle_rY : ∀ {i a}, G.Adj (xOrd i).1 (yOrd a).1 → a ≤ rY i :=
      fun h ↦ (SY _).le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let SX (a : Fin m) : Finset (Fin n) := Finset.univ.filter (fun i ↦ G.Adj (xOrd i).1 (yOrd a).1)
    have hSXne : ∀ a, (SX a).Nonempty := fun a ↦ by
      obtain ⟨w, hw⟩ := hnoIso (yOrd a).1; obtain ⟨i, _, hi⟩ := hS.adj_yOrd_imp hw.symm
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let rX (a : Fin m) : Fin n := (SX a).max' (hSXne a)
    have hadj_rX : ∀ a, G.Adj (xOrd (rX a)).1 (yOrd a).1 :=
      fun a ↦ (Finset.mem_filter.mp ((SX a).max'_mem (hSXne a))).2
    have hle_rX : ∀ {i a}, G.Adj (xOrd i).1 (yOrd a).1 → i ≤ rX a :=
      fun h ↦ (SX _).le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hadj_iff : ∀ i a, G.Adj (xOrd i).1 (yOrd a).1 ↔ i ≤ rX a ∧ a ≤ rY i :=
      fun i a ↦ ⟨fun h ↦ ⟨hle_rX h, hle_rY h⟩, fun ⟨hi, ha⟩ ↦
        (hS.cross hi ha (hadj_rY i) (hadj_rX a)).1⟩
    have hnot_both : ∀ i a, ¬ (rX a < i ∧ rY i < a) := fun i a ⟨h1, h2⟩ ↦
      not_lt_of_ge (hle_rX ((hS.cross h1.le h2.le (hadj_rX a) (hadj_rY i)).2)) h1
    have hrX_mono : Monotone rX := fun a c hac ↦ le_of_not_gt fun hlt ↦
      not_lt_of_ge (hle_rX ((hS.cross hlt.le hac (hadj_rX c) (hadj_rX a)).2)) hlt
    have hrY_mono : Monotone rY := fun i k hik ↦ le_of_not_gt fun hlt ↦
      not_lt_of_ge (hle_rY ((hS.cross hik hlt.le (hadj_rY i) (hadj_rY k)).2)) hlt
    let φ : V ≃ Fin n ⊕ Fin m :=
      { toFun := fun v ↦ if hv : v ∈ X then .inl (xOrd.symm ⟨v, hv⟩)
          else .inr (yOrd.symm ⟨v, (hS.cover ▸ Set.mem_univ v).resolve_left hv⟩)
        invFun := Sum.elim (fun i ↦ (xOrd i).1) (fun a ↦ (yOrd a).1)
        left_inv := fun v ↦ by by_cases hv : v ∈ X <;> simp [hv]
        right_inv := fun s ↦ by
          cases s with
          | inl i => simp [(xOrd i).2]
          | inr a => simp [Set.disjoint_right.mp hS.bipartite.disjoint (yOrd a).2] }
    let g₁ := stepEncode rX
    let g₂ := stepEncode rY ∘ Equiv.sumComm (Fin n) (Fin m)
    obtain ⟨hg₁_inj, hg₁_inl, hg₁_inr, hg₁_mix⟩ := stepEncode_props hrX_mono
    obtain ⟨hg₂_inj0, hg₂_inr, hg₂_inl, hg₂_mix⟩ := stepEncode_props hrY_mono
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨e₁, he₁_lt⟩ := exists_orderEquivFin_of_injective (g₁ ∘ φ) (hg₁_inj.comp φ.injective)
    obtain ⟨e₂, he₂_lt⟩ := exists_orderEquivFin_of_injective (g₂ ∘ φ)
      ((hg₂_inj0.comp (Equiv.sumComm _ _).injective).comp φ.injective)
    let π : Equiv.Perm (Fin (Fintype.card V)) := e₁.symm.trans e₂
    have hπ_lt : ∀ u v : V, π (e₁ u) < π (e₁ v) ↔ g₂ (φ u) < g₂ (φ v) := fun u v ↦ by
      have hu : π (e₁ u) = e₂ u := by simp [π]
      have hv : π (e₁ v) = e₂ v := by simp [π]
      rw [hu, hv]; exact he₂_lt u v
    refine ⟨Fintype.card V, e₁, π, fun u v ↦ ?_⟩
    rw [he₁_lt, he₁_lt, hπ_lt, hπ_lt]; dsimp [Function.comp_def, g₁, g₂]
    conv_lhs => rw [← φ.symm_apply_apply u, ← φ.symm_apply_apply v]
    cases φ u with
    | inl i => cases φ v with
      | inl k =>
        have hnotadj : ¬ G.Adj (φ.symm (.inl i)) (φ.symm (.inl k)) := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint (xOrd k).2
            (hS.bipartite.mem_of_mem_adj (xOrd i).2 h)
        simp only [Equiv.sumComm_apply, Sum.swap_inl, hnotadj, hg₁_inl, hg₂_inl, false_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact lt_asymm h1 h2
      | inr a =>
        change G.Adj (xOrd i).1 (yOrd a).1 ↔ _
        simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, hadj_iff, hg₁_mix, hg₂_mix]
        refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ absurd
          ⟨lt_of_not_ge fun hle ↦ lt_asymm h1 ((hg₁_mix i a).mpr hle),
           lt_of_not_ge fun hle ↦ lt_asymm h2 ((hg₂_mix a i).mpr hle)⟩ (hnot_both i a)⟩
    | inr a => cases φ v with
      | inl i =>
        change G.Adj (yOrd a).1 (xOrd i).1 ↔ _
        simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, adj_comm, hadj_iff,
          hg₁_mix, hg₂_mix]
        refine ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd
          ⟨lt_of_not_ge fun hle ↦ lt_asymm h1 ((hg₁_mix i a).mpr hle),
           lt_of_not_ge fun hle ↦ lt_asymm h2 ((hg₂_mix a i).mpr hle)⟩ (hnot_both i a)) id⟩
      | inr c =>
        have hnotadj : ¬ G.Adj (φ.symm (.inr a)) (φ.symm (.inr c)) := fun h ↦
          Set.disjoint_left.mp hS.bipartite.disjoint
            (hS.bipartite.mem_of_mem_adj' (yOrd a).2 h.symm) (yOrd c).2
        simp only [Equiv.sumComm_apply, Sum.swap_inr, hnotadj, hg₁_inr, hg₂_inr, false_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact lt_asymm h1 h2

/-- **Spinrad–Brandstädt–Stewart characterization**: a finite connected graph on at least two
vertices is a bipartite permutation graph if and only if it admits a covering bipartition `(X, Y)`
with both parts nonempty and a strong bipartite ordering. -/
theorem spinrad_bipartitePermutation_iff_strongOrdering [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) :
    IsBipartitePermutationGraph G ↔
      ∃ (X Y : Set V) (n m : ℕ) (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y),
        X.Nonempty ∧ Y.Nonempty ∧ IsStrongBipartiteOrdering G X Y xOrd yOrd :=
  ⟨IsBipartitePermutationGraph.exists_strongBipartiteOrdering hconn hcard,
    fun ⟨_, _, _, _, _, _, _, _, hS⟩ ↦ hS.isBipartitePermutationGraph hconn⟩

/-- Connected Spinrad–Brandstädt–Stewart characterization valid for all finite connected graphs
(including the single-vertex graph). -/
theorem spinrad_bipartitePermutation_iff_strongOrdering_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsBipartitePermutationGraph G ↔
      ∃ (X Y : Set V) (n m : ℕ) (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y),
        IsStrongBipartiteOrdering G X Y xOrd yOrd := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, _, _, _, _, _, hS⟩ ↦ hS.isBipartitePermutationGraph hconn⟩
  by_cases hcard : 2 ≤ Nat.card V
  · obtain ⟨X, Y, n, m, xOrd, yOrd, _, _, hS⟩ :=
      hG.exists_strongBipartiteOrdering hconn hcard
    exact ⟨X, Y, n, m, xOrd, yOrd, hS⟩
  · have := hconn.nonempty
    let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hcard
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have huniv : ({v₀} : Set V) = Set.univ := by ext v; simp [Subsingleton.elim v v₀]
    let xOrd : Fin 1 ≃ ↑({v₀} : Set V) :=
      { toFun := fun _ ↦ ⟨v₀, Set.mem_singleton v₀⟩, invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
    refine ⟨{v₀}, ∅, 1, 0, xOrd, Equiv.equivOfIsEmpty (Fin 0) ↑(∅ : Set V),
      ⟨Set.disjoint_empty _, fun u v huv ↦ absurd (Subsingleton.elim u v) (G.ne_of_adj huv)⟩,
      by simp [huniv], fun _ _ a ↦ Fin.elim0 a, fun _ _ _ a ↦ Fin.elim0 a,
      fun _ a ↦ Fin.elim0 a⟩

end StrongOrdering


end Papers.arxiv_2202_02599
