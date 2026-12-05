module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.ModelTheory.Graph
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Finite Homomorphism-Count Algorithms

This module defines the finite nonempty graph carrier, graph morphisms (homomorphisms,
embeddings, epimorphisms, strong homomorphisms, strong embeddings, strong epimorphisms, and
automorphisms), morphism counts, standard graph constructions (disjoint union, replicated copies,
direct/tensor product, paths, cycles, cliques, and stars), canonical graph enumerations, and
non-adaptive/adaptive left and right homomorphism-count algorithms from *On Algorithms Based on
Finitely Many Homomorphism Counts* (MFCS 2022, DOI: 10.4230/LIPIcs.MFCS.2022.32).

## Main definitions

- `FinGraph`: finite nonempty simple graphs on `Fin n` (`0 < n`), with `FinGraph.Iso`,
  `FinGraph.edgeCount`, `FinGraph.le`, and standard graph constructors.
- `StrongHom`, `Epi`, `StrongEpi`: strong homomorphisms, epimorphisms, and strong epimorphisms
  (Definition 2.1).
- `homCount`, `embCount`, `epiCount`, `sHomCount`, `sEmbCount`, `sEpiCount`, `autCount`:
  cardinality of morphism sets on finite graphs (with finiteness witnesses `finite_hom`,
  `finite_copy`, `finite_embedding`, `finite_iso`).
- `disjointCopy`, `tensorProd`, `starGraph`: replicated disjoint unions, tensor products, and
  star graphs.
- `GraphEnumeration`: canonical size-and-edge-monotone enumeration of isomorphism classes (3).
- `HasHomAlgorithm`, `HasEmbAlgorithm`, `HasSHomAlgorithm`, `HasSEmbAlgorithm` (Definition 3.1),
  `HasAdaptiveHomAlgorithm` (Definition 7.2), `HasRightHomAlgorithm`, and
  `HasAdaptiveRightHomAlgorithm` (Definition 8.1).

## Main results

- `homCount_sum_left`, `homCount_disjointCopy_left`: multiplicativity of left homomorphism counts
  under disjoint unions (Equation (1)).
- `homCount_sum_right_of_connected`, `embCount_sum_right_of_connected`: additivity of morphism
  counts from connected graphs into disjoint unions (Equation (2)).
- `homCount_tensorProd_right`: multiplicativity of homomorphism counts into tensor products
  (Equation (6)).
- `nonempty_graphEnumeration`: existence of a canonical graph enumeration `F₀` with `F₀ 0 ≃ K₁`.
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph

section GraphConstructions

variable {V W : Type*}

/-- Disjoint union of `ℓ` copies of a simple graph `G`, on vertex type `Fin ℓ × V`. -/
@[expose]
def disjointCopy (ℓ : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin ℓ × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization in `disjointCopy`. -/
theorem disjointCopy_adj {ℓ : ℕ} {G : SimpleGraph V} {x y : Fin ℓ × V} :
    (disjointCopy ℓ G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := Iff.rfl

/-- Tensor (direct / categorical) product `G × H` of simple graphs on `V × W`. -/
@[expose]
def tensorProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization in `tensorProd`. -/
theorem tensorProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (tensorProd G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

/-- Star graph `S_r` on `r` vertices (`Fin r`), with center `0` adjacent to every `i ≠ 0`. -/
@[expose]
def starGraph (r : ℕ) : SimpleGraph (Fin r) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (u.val ≠ 0 ∧ v.val = 0)
  symm := ⟨fun _ _ h ↦ h.symm.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h1 h2)⟩

/-- Adjacency characterization in `starGraph`. -/
theorem starGraph_adj {r : ℕ} {u v : Fin r} :
    (starGraph r).Adj u v ↔ (u.val = 0 ∧ v.val ≠ 0) ∨ (u.val ≠ 0 ∧ v.val = 0) := Iff.rfl

/-- `starGraph r` is connected whenever `0 < r`. -/
theorem connected_starGraph {r : ℕ} (hr : 0 < r) : (starGraph r).Connected := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin r, (starGraph r).Reachable ⟨0, hr⟩ w := fun w ↦ by
    by_cases hw : w.val = 0
    · have : w = ⟨0, hr⟩ := Fin.ext hw
      subst this; exact Reachable.refl _
    · exact Adj.reachable (Or.inl ⟨rfl, hw⟩)
  exact (h0 u).symm.trans (h0 v)

/-- `starGraph r` is bipartite for every `r`. -/
theorem isBipartite_starGraph (r : ℕ) : (starGraph r).IsBipartite := by
  refine ⟨Coloring.mk (fun u : Fin r ↦ if u.val = 0 then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, hv]
  · simp [hu, hv]

/-- Copy embedding of the `i`-th summand into `disjointCopy ℓ G`. -/
@[expose]
def disjointCopyEmbedding {ℓ : ℕ} (G : SimpleGraph V) (i : Fin ℓ) : G ↪g disjointCopy ℓ G where
  toFun v := (i, v)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := by
    intro a b
    change (i, a).1 = (i, b).1 ∧ G.Adj (i, a).2 (i, b).2 ↔ G.Adj a b
    simp

end GraphConstructions

section Morphisms

variable {U V W : Type*}

/-- Strong homomorphism between simple graphs: `f : V → W` preserving both adjacency and
non-adjacency (Definition 2.1). -/
structure StrongHom (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying vertex map. -/
  toFun : V → W
  /-- Adjacency reflection and preservation. -/
  map_rel_iff' : ∀ {a b : V}, H.Adj (toFun a) (toFun b) ↔ G.Adj a b

instance {G : SimpleGraph V} {H : SimpleGraph W} : FunLike (StrongHom G H) V W where
  coe := StrongHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `StrongHom`. -/
@[ext]
theorem StrongHom.ext {G : SimpleGraph V} {H : SimpleGraph W} {f g : StrongHom G H}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Adjacency biconditional for a `StrongHom`. -/
theorem StrongHom.map_rel_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : StrongHom G H)
    {a b : V} : H.Adj (f a) (f b) ↔ G.Adj a b := f.map_rel_iff'

/-- Underlying `SimpleGraph.Hom` of a `StrongHom`. -/
@[expose]
def StrongHom.toHom {G : SimpleGraph V} {H : SimpleGraph W} (f : StrongHom G H) : G →g H where
  toFun := f
  map_rel' h := f.map_rel_iff.mpr h

/-- Composition of `StrongHom`s. -/
@[expose]
def StrongHom.comp {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (g : StrongHom H K) (f : StrongHom G H) : StrongHom G K where
  toFun := g ∘ f
  map_rel_iff' := by intro a b; exact g.map_rel_iff.trans f.map_rel_iff

/-- Conversion from `SimpleGraph.Embedding` to `StrongHom`. -/
@[expose]
def embeddingToStrongHom {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    StrongHom G H where
  toFun := f
  map_rel_iff' := f.map_rel_iff

/-- Conversion from `SimpleGraph.Iso` to `StrongHom`. -/
@[expose]
def isoToStrongHom {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : StrongHom G H where
  toFun := e
  map_rel_iff' := e.map_rel_iff

/-- Graph epimorphism: a homomorphism surjective on both vertices and edges (Definition 2.1). -/
structure Epi (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying graph homomorphism. -/
  toHom : G →g H
  /-- Vertex surjectivity. -/
  surjective' : Function.Surjective toHom
  /-- Edge surjectivity. -/
  map_edge_surj' :
    ∀ {u' v' : W}, H.Adj u' v' → ∃ u v : V, G.Adj u v ∧ toHom u = u' ∧ toHom v = v'

instance {G : SimpleGraph V} {H : SimpleGraph W} : FunLike (Epi G H) V W where
  coe f := f.toHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Extensionality for `Epi`. -/
@[ext]
theorem Epi.ext {G : SimpleGraph V} {H : SimpleGraph W} {f g : Epi G H}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Vertex surjectivity of an `Epi`. -/
theorem Epi.surjective {G : SimpleGraph V} {H : SimpleGraph W} (f : Epi G H) :
    Function.Surjective f := f.surjective'

/-- Edge surjectivity of an `Epi`. -/
theorem Epi.map_edge_surj {G : SimpleGraph V} {H : SimpleGraph W} (f : Epi G H)
    {u' v' : W} (h : H.Adj u' v') : ∃ u v : V, G.Adj u v ∧ f u = u' ∧ f v = v' :=
  f.map_edge_surj' h

/-- Strong epimorphism: a vertex-surjective strong homomorphism (Definition 2.1). Note that edge
surjectivity follows automatically from vertex surjectivity and adjacency reflection. -/
structure StrongEpi (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying strong homomorphism. -/
  toStrongHom : StrongHom G H
  /-- Vertex surjectivity. -/
  surjective' : Function.Surjective toStrongHom

instance {G : SimpleGraph V} {H : SimpleGraph W} : FunLike (StrongEpi G H) V W where
  coe f := f.toStrongHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Extensionality for `StrongEpi`. -/
@[ext]
theorem StrongEpi.ext {G : SimpleGraph V} {H : SimpleGraph W} {f g : StrongEpi G H}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Every `StrongEpi` is automatically an `Epi`. -/
@[expose]
def StrongEpi.toEpi {G : SimpleGraph V} {H : SimpleGraph W} (f : StrongEpi G H) : Epi G H where
  toHom := f.toStrongHom.toHom
  surjective' := f.surjective'
  map_edge_surj' := by
    intro u' v' hadj
    obtain ⟨u, rfl⟩ := f.surjective' u'
    obtain ⟨v, rfl⟩ := f.surjective' v'
    exact ⟨u, v, f.toStrongHom.map_rel_iff.mp hadj, rfl, rfl⟩

/-- Number of graph homomorphisms `hom(G, H)` from `G` to `H` (Definition 2.1). -/
@[expose]
noncomputable def homCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (G →g H)

/-- Cardinality characterization of `homCount`. -/
theorem homCount_eq_card_hom (G : SimpleGraph V) (H : SimpleGraph W) :
    homCount G H = Nat.card (G →g H) := by rfl

/-- Number of graph embeddings (injective homomorphisms) `emb(G, H)` from `G` to `H`. -/
@[expose]
noncomputable def embCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (G.Copy H)

/-- Cardinality characterization of `embCount`. -/
theorem embCount_eq_card_copy (G : SimpleGraph V) (H : SimpleGraph W) :
    embCount G H = Nat.card (G.Copy H) := by rfl

/-- Number of graph epimorphisms `epi(G, H)` from `G` to `H`. -/
@[expose]
noncomputable def epiCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (Epi G H)

/-- Number of strong homomorphisms `s-hom(G, H)` from `G` to `H`. -/
@[expose]
noncomputable def sHomCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (StrongHom G H)

/-- Number of strong embeddings `s-emb(G, H)` from `G` to `H`. -/
@[expose]
noncomputable def sEmbCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (G ↪g H)

/-- Number of strong epimorphisms `s-epi(G, H)` from `G` to `H`. -/
@[expose]
noncomputable def sEpiCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card (StrongEpi G H)

/-- Number of automorphisms `aut(G)` of `G`. -/
@[expose]
noncomputable def autCount (G : SimpleGraph V) : ℕ :=
  Nat.card (G ≃g G)

/-- Finiteness of `G →g H` for finite vertex types. -/
theorem finite_hom [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (G →g H) :=
  Finite.of_injective (fun f : G →g H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `G.Copy H` for finite vertex types. -/
theorem finite_copy [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (G.Copy H) :=
  Finite.of_injective (fun f : G.Copy H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `StrongHom G H` for finite vertex types. -/
theorem finite_strongHom [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (StrongHom G H) :=
  Finite.of_injective (fun f : StrongHom G H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `G ↪g H` for finite vertex types. -/
theorem finite_embedding [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (G ↪g H) :=
  Finite.of_injective (fun f : G ↪g H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `Epi G H` for finite vertex types. -/
theorem finite_epi [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (Epi G H) :=
  Finite.of_injective (fun f : Epi G H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `StrongEpi G H` for finite vertex types. -/
theorem finite_strongEpi [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (StrongEpi G H) :=
  Finite.of_injective (fun f : StrongEpi G H ↦ (f : V → W)) DFunLike.coe_injective

/-- Finiteness of `G ≃g H` for finite vertex types. -/
theorem finite_iso [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (G ≃g H) :=
  Finite.of_injective (fun f : G ≃g H ↦ (f : V → W)) DFunLike.coe_injective

/-- Positive characterization of `homCount`. -/
theorem homCount_pos_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    0 < homCount G H ↔ Nonempty (G →g H) := by
  have := finite_hom G H
  exact Nat.card_pos_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Zero characterization of `homCount`. -/
theorem homCount_eq_zero_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    homCount G H = 0 ↔ IsEmpty (G →g H) := by
  constructor
  · intro h; rw [← not_nonempty_iff, ← homCount_pos_iff]; omega
  · intro h; by_contra hne
    exact not_nonempty_iff.mpr h (homCount_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- Positive characterization of `embCount`. -/
theorem embCount_pos_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    0 < embCount G H ↔ Nonempty (G.Copy H) := by
  have := finite_copy G H
  exact Nat.card_pos_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Zero characterization of `embCount`. -/
theorem embCount_eq_zero_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    embCount G H = 0 ↔ IsEmpty (G.Copy H) := by
  constructor
  · intro h; rw [← not_nonempty_iff, ← embCount_pos_iff]; omega
  · intro h; by_contra hne
    exact not_nonempty_iff.mpr h (embCount_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- Positive characterization of `sEmbCount`. -/
theorem sEmbCount_pos_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    0 < sEmbCount G H ↔ Nonempty (G ↪g H) := by
  have := finite_embedding G H
  exact Nat.card_pos_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Zero characterization of `sEmbCount`. -/
theorem sEmbCount_eq_zero_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    sEmbCount G H = 0 ↔ IsEmpty (G ↪g H) := by
  constructor
  · intro h; rw [← not_nonempty_iff, ← sEmbCount_pos_iff]; omega
  · intro h; by_contra hne
    exact not_nonempty_iff.mpr h (sEmbCount_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- `autCount G` is always positive on a finite graph. -/
theorem autCount_pos [Finite V] (G : SimpleGraph V) : 0 < autCount G := by
  have := finite_iso G G
  exact Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, inferInstance⟩

/-- `homCount` is invariant under graph isomorphism on both sides. -/
theorem homCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    homCount G₁ H₁ = homCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (eH.toHom.comp f).comp eG.symm.toHom
      invFun := fun g ↦ (eH.symm.toHom.comp g).comp eG.toHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }

/-- `embCount` is invariant under graph isomorphism on both sides. -/
theorem embCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    embCount G₁ H₁ = embCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (eH.toCopy.comp f).comp eG.symm.toCopy
      invFun := fun g ↦ (eH.symm.toCopy.comp g).comp eG.toCopy
      left_inv := fun f ↦ by ext x; simp [Copy.comp_apply]
      right_inv := fun g ↦ by ext x; simp [Copy.comp_apply] }

/-- `sHomCount` is invariant under graph isomorphism on both sides. -/
theorem sHomCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    sHomCount G₁ H₁ = sHomCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ ((isoToStrongHom eH).comp f).comp (isoToStrongHom eG.symm)
      invFun := fun g ↦ ((isoToStrongHom eH.symm).comp g).comp (isoToStrongHom eG)
      left_inv := fun f ↦ by ext x; change eH.symm (eH (f (eG.symm (eG x)))) = f x; simp
      right_inv := fun g ↦ by ext x; change eH (eH.symm (g (eG (eG.symm x)))) = g x; simp }

/-- `sEmbCount` is invariant under graph isomorphism on both sides. -/
theorem sEmbCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    sEmbCount G₁ H₁ = sEmbCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (eH.toEmbedding.comp f).comp eG.symm.toEmbedding
      invFun := fun g ↦ (eH.symm.toEmbedding.comp g).comp eG.toEmbedding
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }

/-- `epiCount` is invariant under graph isomorphism on both sides. -/
theorem epiCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    epiCount G₁ H₁ = epiCount G₂ H₂ := by
  let fwd : Epi G₁ H₁ → Epi G₂ H₂ := fun f ↦
    { toHom := (eH.toHom.comp f.toHom).comp eG.symm.toHom
      surjective' := eH.surjective.comp (f.surjective.comp eG.symm.surjective)
      map_edge_surj' := by
        intro u' v' hadj
        have h1 : H₁.Adj (eH.symm u') (eH.symm v') := by
          simpa using eH.symm.map_rel_iff.mpr hadj
        obtain ⟨u, v, huv, hu, hv⟩ := f.map_edge_surj h1
        refine ⟨eG u, eG v, eG.map_rel_iff.mpr huv, ?_, ?_⟩
        · change eH (f (eG.symm (eG u))) = u'; simp [hu]
        · change eH (f (eG.symm (eG v))) = v'; simp [hv] }
  let bwd : Epi G₂ H₂ → Epi G₁ H₁ := fun g ↦
    { toHom := (eH.symm.toHom.comp g.toHom).comp eG.toHom
      surjective' := eH.symm.surjective.comp (g.surjective.comp eG.surjective)
      map_edge_surj' := by
        intro u' v' hadj
        have h1 : H₂.Adj (eH u') (eH v') := eH.map_rel_iff.mpr hadj
        obtain ⟨u, v, huv, hu, hv⟩ := g.map_edge_surj h1
        refine ⟨eG.symm u, eG.symm v, eG.symm.map_rel_iff.mpr huv, ?_, ?_⟩
        · change eH.symm (g (eG (eG.symm u))) = u'; simp [hu]
        · change eH.symm (g (eG (eG.symm v))) = v'; simp [hv] }
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := fun f ↦ by ext x; change eH.symm (eH (f (eG.symm (eG x)))) = f x; simp
      right_inv := fun g ↦ by ext x; change eH (eH.symm (g (eG (eG.symm x)))) = g x; simp }

/-- `autCount` is invariant under graph isomorphism. -/
theorem autCount_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : autCount G₁ = autCount G₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (e.symm.trans f).trans e
      invFun := fun g ↦ (e.trans g).trans e.symm
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }

/-- Strong embedding counts are preserved by taking graph complements. -/
theorem sEmbCount_compl {G : SimpleGraph V} {H : SimpleGraph W} :
    sEmbCount Gᶜ Hᶜ = sEmbCount G H :=
  Nat.card_congr Embedding.complEquiv.symm

/-- Self-embedding count equals automorphism count on a finite graph. -/
theorem embCount_self [Finite V] (G : SimpleGraph V) : embCount G G = autCount G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine Nat.card_congr
    { toFun := fun f ↦
        have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
        let e : V ≃ V := Equiv.ofBijective f hbij
        have hsurj : Function.Surjective f.mapEdgeSet :=
          Finite.injective_iff_surjective.mp f.mapEdgeSet.injective
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            constructor
            · intro hadj
              obtain ⟨⟨s, hs⟩, hse⟩ := hsurj ⟨s(f a, f b), hadj⟩
              obtain ⟨x, y⟩ := s
              have hxy : G.Adj x y := hs
              have hsym : s(f x, f y) = s(f a, f b) := congrArg Subtype.val hse
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · rw [← f.injective hx, ← f.injective hy]; exact hxy
              · rw [← f.injective hx, ← f.injective hy]; exact hxy.symm
            · exact fun h ↦ f.toHom.map_rel h }
      invFun := fun e ↦ e.toCopy
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun e ↦ by ext x; rfl }

/-- Homomorphisms from a single vertex `K₁` count the vertices of `G`. -/
theorem homCount_complete_one_left (G : SimpleGraph V) :
    homCount (completeGraph (Fin 1)) G = Nat.card V := by
  refine Nat.card_congr
    { toFun := fun f ↦ f 0
      invFun := fun v ↦ ⟨fun _ ↦ v, fun {a b} h ↦ (h (Subsingleton.elim a b)).elim⟩
      left_inv := fun f ↦ by ext x; rw [Subsingleton.elim x 0]; rfl
      right_inv := fun _ ↦ rfl }

/-- Embeddings from a single vertex `K₁` count the vertices of `G`. -/
theorem embCount_complete_one_left (G : SimpleGraph V) :
    embCount (completeGraph (Fin 1)) G = Nat.card V := by
  refine Nat.card_congr
    { toFun := fun f ↦ f 0
      invFun := fun v ↦
        ⟨⟨fun _ ↦ v, fun {a b} h ↦ (h (Subsingleton.elim a b)).elim⟩,
          fun _ _ _ ↦ Subsingleton.elim _ _⟩
      left_inv := fun f ↦ by ext x; rw [Subsingleton.elim x 0]; rfl
      right_inv := fun _ ↦ rfl }

/-- Embeddings into a complete graph `K_n` equal the falling factorial `n.descFactorial |V(F)|`. -/
theorem embCount_complete_right [Fintype V] (F : SimpleGraph V) (n : ℕ) :
    embCount F (completeGraph (Fin n)) = n.descFactorial (Fintype.card V) := by
  have h1 : embCount F (completeGraph (Fin n)) = Nat.card (V ↪ Fin n) :=
    Nat.card_congr
      { toFun := fun f ↦ ⟨f, f.injective⟩
        invFun := fun f ↦ ⟨⟨f, fun {_ _} h ↦ f.injective.ne h.ne⟩, f.injective⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Upper bound `homCount F G ≤ |V(G)| ^ |V(F)|`. -/
theorem homCount_le_card_pow [Fintype V] [Fintype W] (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G ≤ Fintype.card W ^ Fintype.card V := by
  have := finite_hom F G
  calc
    homCount F G = Nat.card (F →g G) := rfl
    _ ≤ Nat.card (V → W) :=
      Nat.card_le_card_of_injective (fun f : F →g G ↦ (f : V → W)) DFunLike.coe_injective
    _ = Fintype.card W ^ Fintype.card V := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Equation (1): `hom(F₁ ⊕g F₂, G) = hom(F₁, G) * hom(F₂, G)`. -/
theorem homCount_sum_left {V₁ V₂ : Type*} (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (G : SimpleGraph W) :
    homCount (F₁ ⊕g F₂) G = homCount F₁ G * homCount F₂ G := by
  have e : (F₁ ⊕g F₂ →g G) ≃ (F₁ →g G) × (F₂ →g G) :=
    { toFun := fun f ↦
        (⟨fun x ↦ f (.inl x), fun h ↦ f.map_rel (by simpa using h)⟩,
         ⟨fun y ↦ f (.inr y), fun h ↦ f.map_rel (by simpa using h)⟩)
      invFun := fun ⟨f₁, f₂⟩ ↦
        ⟨Sum.elim f₁ f₂, by
          intro a b hab
          cases a <;> cases b
          · exact f₁.map_rel (by simpa using hab)
          · simp at hab
          · simp at hab
          · exact f₂.map_rel (by simpa using hab)⟩
      left_inv := fun f ↦ by ext x; cases x <;> rfl
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext x <;> rfl }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_prod]

/-- Multiplicativity of `homCount` on `disjointCopy ℓ F`: `hom(ℓ F, G) = hom(F, G) ^ ℓ`. -/
theorem homCount_disjointCopy_left (ℓ : ℕ) (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount (disjointCopy ℓ F) G = homCount F G ^ ℓ := by
  have e : (disjointCopy ℓ F →g G) ≃ (Fin ℓ → (F →g G)) :=
    { toFun := fun f i ↦ ⟨fun v ↦ f (i, v), fun h ↦ f.map_rel ⟨rfl, h⟩⟩
      invFun := fun g ↦ ⟨fun p ↦ g p.1 p.2, fun {x y} ⟨h1, h2⟩ ↦ by
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; dsimp at h1 h2; subst h1
        exact (g i).map_rel h2⟩
      left_inv := fun f ↦ by ext ⟨i, v⟩; rfl
      right_inv := fun g ↦ by ext i v; rfl }
  rw [homCount, homCount, Nat.card_congr e, Nat.card_fun]
  simp

/-- A homomorphism from a connected graph into `F₁ ⊕g F₂` lands entirely in one summand. -/
theorem hom_sum_lands_left_or_right {W₁ W₂ : Type*} {G : SimpleGraph V}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (hG : G.Connected) (f : G →g F₁ ⊕g F₂) :
    (∀ v, ∃ w, f v = .inl w) ∨ (∀ v, ∃ w, f v = .inr w) := by
  obtain ⟨v₀⟩ := hG.nonempty
  cases hv₀ : f v₀ with
  | inl w₀ =>
    left
    intro v
    have hreach : (F₁ ⊕g F₂).Reachable (f v₀) (f v) := (hG v₀ v).map f
    rw [hv₀] at hreach
    cases hv : f v with
    | inl w => exact ⟨w, rfl⟩
    | inr w => rw [hv] at hreach; exact (not_reachable_sum_inl_inr w₀ w hreach).elim
  | inr w₀ =>
    right
    intro v
    have hreach : (F₁ ⊕g F₂).Reachable (f v₀) (f v) := (hG v₀ v).map f
    rw [hv₀] at hreach
    cases hv : f v with
    | inl w => rw [hv] at hreach; exact (not_reachable_sum_inl_inr w w₀ hreach.symm).elim
    | inr w => exact ⟨w, rfl⟩

/-- Equation (2) for `hom`: if `G` is connected, `hom(G, F₁ ⊕g F₂) = hom(G, F₁) + hom(G, F₂)`. -/
theorem homCount_sum_right_of_connected {W₁ W₂ : Type*} [Finite V] [Finite W₁] [Finite W₂]
    {G : SimpleGraph V} (hG : G.Connected) (F₁ : SimpleGraph W₁) (F₂ : SimpleGraph W₂) :
    homCount G (F₁ ⊕g F₂) = homCount G F₁ + homCount G F₂ := by
  classical
  have := finite_hom G F₁
  have := finite_hom G F₂
  let fwd : (G →g F₁ ⊕g F₂) → (G →g F₁) ⊕ (G →g F₂) := fun f ↦
    if h : ∀ v, ∃ w, f v = .inl w then
      .inl ⟨fun v ↦ (h v).choose, fun {a b} hab ↦ by
        have h1 := f.map_rel hab
        rw [(h a).choose_spec, (h b).choose_spec] at h1
        simpa using h1⟩
    else
      have h' : ∀ v, ∃ w, f v = .inr w := (hom_sum_lands_left_or_right hG f).resolve_left h
      .inr ⟨fun v ↦ (h' v).choose, fun {a b} hab ↦ by
        have h1 := f.map_rel hab
        rw [(h' a).choose_spec, (h' b).choose_spec] at h1
        simpa using h1⟩
  let bwd : (G →g F₁) ⊕ (G →g F₂) → (G →g F₁ ⊕g F₂) :=
    Sum.elim (fun f ↦ Embedding.sumInl.toHom.comp f) (fun f ↦ Embedding.sumInr.toHom.comp f)
  have e : (G →g F₁ ⊕g F₂) ≃ (G →g F₁) ⊕ (G →g F₂) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun f ↦ by
        ext v
        dsimp only [fwd, bwd]
        split_ifs with h
        · exact ((h v).choose_spec).symm
        · exact (((hom_sum_lands_left_or_right hG f).resolve_left h v).choose_spec).symm
      right_inv := fun x ↦ by
        cases x with
        | inl f =>
          dsimp only [fwd, bwd, Sum.elim_inl]
          split_ifs with h
          · congr 1; ext v; exact Sum.inl.inj (h v).choose_spec.symm
          · exact (h fun v ↦ ⟨f v, rfl⟩).elim
        | inr f =>
          dsimp only [fwd, bwd, Sum.elim_inr]
          split_ifs with h
          · obtain ⟨v₀⟩ := hG.nonempty; obtain ⟨w, hw⟩ := h v₀; simp at hw
          · congr 1; ext v
            exact Sum.inr.inj
              ((hom_sum_lands_left_or_right hG (bwd (.inr f))).resolve_left h v).choose_spec.symm }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_sum]

/-- Equation (2) for `emb`: if `G` is connected, `emb(G, F₁ ⊕g F₂) = emb(G, F₁) + emb(G, F₂)`. -/
theorem embCount_sum_right_of_connected {W₁ W₂ : Type*} [Finite V] [Finite W₁] [Finite W₂]
    {G : SimpleGraph V} (hG : G.Connected) (F₁ : SimpleGraph W₁) (F₂ : SimpleGraph W₂) :
    embCount G (F₁ ⊕g F₂) = embCount G F₁ + embCount G F₂ := by
  classical
  have := finite_copy G F₁
  have := finite_copy G F₂
  let fwd : G.Copy (F₁ ⊕g F₂) → G.Copy F₁ ⊕ G.Copy F₂ := fun f ↦
    if h : ∀ v, ∃ w, f v = .inl w then
      .inl ⟨⟨fun v ↦ (h v).choose, fun {a b} hab ↦ by
        have h1 := f.toHom.map_rel hab
        rw [Copy.toHom_apply, Copy.toHom_apply, (h a).choose_spec, (h b).choose_spec] at h1
        simpa using h1⟩, fun a b hab ↦ by
          have hab' : (h a).choose = (h b).choose := hab
          exact f.injective (by
            rw [Copy.toHom_apply, Copy.toHom_apply, (h a).choose_spec, (h b).choose_spec, hab'])⟩
    else
      have h' : ∀ v, ∃ w, f v = .inr w :=
        (hom_sum_lands_left_or_right hG f.toHom).resolve_left h
      .inr ⟨⟨fun v ↦ (h' v).choose, fun {a b} hab ↦ by
        have h1 := f.toHom.map_rel hab
        rw [Copy.toHom_apply, Copy.toHom_apply, (h' a).choose_spec, (h' b).choose_spec] at h1
        simpa using h1⟩, fun a b hab ↦ by
          have hab' : (h' a).choose = (h' b).choose := hab
          exact f.injective (by
            rw [Copy.toHom_apply, Copy.toHom_apply, (h' a).choose_spec,
              (h' b).choose_spec, hab'])⟩
  let bwd : G.Copy F₁ ⊕ G.Copy F₂ → G.Copy (F₁ ⊕g F₂) :=
    Sum.elim (fun f ↦ Embedding.sumInl.toCopy.comp f) (fun f ↦ Embedding.sumInr.toCopy.comp f)
  have e : G.Copy (F₁ ⊕g F₂) ≃ G.Copy F₁ ⊕ G.Copy F₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun f ↦ by
        ext v
        dsimp only [fwd, bwd]
        split_ifs with h
        · exact ((h v).choose_spec).symm
        · exact (((hom_sum_lands_left_or_right hG f.toHom).resolve_left h v).choose_spec).symm
      right_inv := fun x ↦ by
        cases x with
        | inl f =>
          dsimp only [fwd, bwd, Sum.elim_inl]
          split_ifs with h
          · congr 1; ext v; exact Sum.inl.inj (h v).choose_spec.symm
          · exact (h fun v ↦ ⟨f v, rfl⟩).elim
        | inr f =>
          dsimp only [fwd, bwd, Sum.elim_inr]
          split_ifs with h
          · obtain ⟨v₀⟩ := hG.nonempty; obtain ⟨w, hw⟩ := h v₀; simp at hw
          · congr 1; ext v
            exact Sum.inr.inj
              ((hom_sum_lands_left_or_right hG
                (bwd (.inr f)).toHom).resolve_left h v).choose_spec.symm }
  rw [embCount, embCount, embCount, Nat.card_congr e, Nat.card_sum]

private lemma disjointCopy_walk_fst_eq {ℓ : ℕ} {F : SimpleGraph W} {x y : Fin ℓ × W}
    (w : (disjointCopy ℓ F).Walk x y) : x.1 = y.1 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- For connected `G`, `emb(G, ℓ F) = ℓ * emb(G, F)`. -/
theorem embCount_disjointCopy_right_of_connected [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (ℓ : ℕ) (F : SimpleGraph W) :
    embCount G (disjointCopy ℓ F) = ℓ * embCount G F := by
  have := finite_copy G F
  have hconst : ∀ (f : G →g disjointCopy ℓ F) (u v : V), (f u).1 = (f v).1 := fun f u v ↦ by
    obtain ⟨w⟩ := (hG u v).map f
    exact disjointCopy_walk_fst_eq w
  obtain ⟨v₀⟩ := hG.nonempty
  have e : G.Copy (disjointCopy ℓ F) ≃ Fin ℓ × G.Copy F :=
    { toFun := fun f ↦
        ((f v₀).1,
         ⟨⟨fun v ↦ (f v).2, fun hadj ↦ (f.toHom.map_rel hadj).2⟩,
          fun a b hab ↦ f.injective (Prod.ext
            ((hconst f.toHom v₀ a).symm.trans (hconst f.toHom v₀ b)) hab)⟩)
      invFun := fun ⟨i, f⟩ ↦ (disjointCopyEmbedding F i).toCopy.comp f
      left_inv := fun f ↦ by
        apply Copy.ext
        intro v
        exact Prod.ext (hconst f.toHom v₀ v) rfl
      right_inv := fun ⟨i, f⟩ ↦ by
        ext
        · rfl
        · rfl }
  rw [embCount, embCount, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- For connected `G`, `hom(G, ℓ F) = ℓ * hom(G, F)`. -/
theorem homCount_disjointCopy_right_of_connected [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) (ℓ : ℕ) (F : SimpleGraph W) :
    homCount G (disjointCopy ℓ F) = ℓ * homCount G F := by
  have := finite_hom G F
  have hconst : ∀ (f : G →g disjointCopy ℓ F) (u v : V), (f u).1 = (f v).1 := fun f u v ↦ by
    obtain ⟨w⟩ := (hG u v).map f
    exact disjointCopy_walk_fst_eq w
  obtain ⟨v₀⟩ := hG.nonempty
  have e : (G →g disjointCopy ℓ F) ≃ Fin ℓ × (G →g F) :=
    { toFun := fun f ↦ ((f v₀).1, ⟨fun v ↦ (f v).2, fun hadj ↦ (f.map_rel hadj).2⟩)
      invFun := fun ⟨i, f⟩ ↦ (disjointCopyEmbedding F i).toHom.comp f
      left_inv := fun f ↦ by
        apply RelHom.ext
        intro v
        exact Prod.ext (hconst f v₀ v) rfl
      right_inv := fun ⟨i, f⟩ ↦ by ext <;> rfl }
  rw [homCount, homCount, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Equation (6): `hom(F, G × H) = hom(F, G) * hom(F, H)`. -/
theorem homCount_tensorProd_right (F : SimpleGraph U) (G : SimpleGraph V) (H : SimpleGraph W) :
    homCount F (tensorProd G H) = homCount F G * homCount F H := by
  have e : (F →g tensorProd G H) ≃ (F →g G) × (F →g H) :=
    { toFun := fun f ↦
        (⟨fun x ↦ (f x).1, fun h ↦ (f.map_rel h).1⟩,
         ⟨fun x ↦ (f x).2, fun h ↦ (f.map_rel h).2⟩)
      invFun := fun ⟨f₁, f₂⟩ ↦
        ⟨fun x ↦ (f₁ x, f₂ x), fun h ↦ ⟨f₁.map_rel h, f₂.map_rel h⟩⟩
      left_inv := fun f ↦ by ext x <;> rfl
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext x <;> rfl }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_prod]

end Morphisms

section FinGraphCarrier

/-- A finite nonempty simple graph on canonical vertex set `Fin n` (`0 < n`), matching the
paper's standing convention that all graphs are finite, simple, undirected, and nonempty. -/
structure FinGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Positivity of the vertex count (nonempty vertex set). -/
  hn : 0 < n
  /-- Simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)

/-- Every `FinGraph` has a nonempty vertex set. -/
theorem FinGraph.nonempty (G : FinGraph) : Nonempty (Fin G.n) :=
  ⟨⟨0, G.hn⟩⟩

/-- Canonical `FinGraph` associated with any finite nonempty `SimpleGraph V`. -/
noncomputable def FinGraph.ofSimpleGraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : FinGraph where
  n := Fintype.card V
  hn := Fintype.card_pos
  graph := G.map (Fintype.equivFin V).toEmbedding

/-- Vertex count of `FinGraph.ofSimpleGraph G`. -/
@[simp]
theorem FinGraph.ofSimpleGraph_n {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (FinGraph.ofSimpleGraph G).n = Fintype.card V := by rfl

/-- The canonical `FinGraph` of `G` is isomorphic to `G`. -/
noncomputable def FinGraph.isoOfSimpleGraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : (FinGraph.ofSimpleGraph G).graph ≃g G :=
  (Iso.map (Fintype.equivFin V) G).symm

/-- Isomorphism relation on `FinGraph`. -/
def FinGraph.Iso (G H : FinGraph) : Prop :=
  Nonempty (G.graph ≃g H.graph)

/-- Characterization of `FinGraph.Iso`. -/
theorem FinGraph.iso_iff {G H : FinGraph} : G.Iso H ↔ Nonempty (G.graph ≃g H.graph) := Iff.rfl

/-- Reflexivity of `FinGraph.Iso`. -/
theorem FinGraph.Iso.refl (G : FinGraph) : G.Iso G :=
  ⟨SimpleGraph.Iso.refl⟩

/-- Symmetry of `FinGraph.Iso`. -/
theorem FinGraph.Iso.symm {G H : FinGraph} (h : G.Iso H) : H.Iso G :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `FinGraph.Iso`. -/
theorem FinGraph.Iso.trans {G H K : FinGraph} (h1 : G.Iso H) (h2 : H.Iso K) : G.Iso K :=
  let ⟨e1⟩ := h1; let ⟨e2⟩ := h2; ⟨e1.trans e2⟩

/-- Number of edges `|E(G)|` of a `FinGraph`. -/
noncomputable def FinGraph.edgeCount (G : FinGraph) : ℕ :=
  Nat.card G.graph.edgeSet

/-- Characterization of `FinGraph.edgeCount`. -/
theorem FinGraph.edgeCount_eq_card_edgeSet (G : FinGraph) :
    G.edgeCount = Nat.card G.graph.edgeSet := by rfl

/-- Isomorphic `FinGraph`s have the same vertex count. -/
theorem FinGraph.Iso.card_eq {G H : FinGraph} (h : G.Iso H) : G.n = H.n := by
  obtain ⟨e⟩ := h
  simpa using Fintype.card_congr e.toEquiv

/-- Isomorphic `FinGraph`s have the same edge count. -/
theorem FinGraph.Iso.edgeCount_eq {G H : FinGraph} (h : G.Iso H) :
    G.edgeCount = H.edgeCount := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.mapEdgeSet

/-- The graph preorder `F ≤ G` from Section 2: `|V(F)| < |V(G)|` or (`|V(F)| = |V(G)|` and
`|E(F)| ≤ |E(G)|`). -/
def FinGraph.le (F G : FinGraph) : Prop :=
  F.n < G.n ∨ (F.n = G.n ∧ F.edgeCount ≤ G.edgeCount)

/-- Characterization of `FinGraph.le`. -/
theorem FinGraph.le_iff {F G : FinGraph} :
    F.le G ↔ F.n < G.n ∨ (F.n = G.n ∧ F.edgeCount ≤ G.edgeCount) := Iff.rfl

/-- Reflexivity of `FinGraph.le`. -/
theorem FinGraph.le_refl (G : FinGraph) : G.le G :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

/-- Transitivity of `FinGraph.le`. -/
theorem FinGraph.le_trans {F G H : FinGraph} (h1 : F.le G) (h2 : G.le H) : F.le H := by
  rcases h1 with h1 | ⟨hn1, he1⟩ <;> rcases h2 with h2 | ⟨hn2, he2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hn2 ▸ h1)
  · exact Or.inl (hn1.symm ▸ h2)
  · exact Or.inr ⟨hn1.trans hn2, Nat.le_trans he1 he2⟩

/-- `FinGraph.le` is preserved by isomorphism. -/
theorem FinGraph.le_congr {F₁ F₂ G₁ G₂ : FinGraph} (hF : F₁.Iso F₂) (hG : G₁.Iso G₂) :
    F₁.le G₁ ↔ F₂.le G₂ := by
  simp only [FinGraph.le, hF.card_eq, hG.card_eq, hF.edgeCount_eq, hG.edgeCount_eq]

/-- Complete graph `K_n` as a `FinGraph` (`0 < n`). -/
@[expose]
def FinGraph.complete (n : ℕ) (hn : 0 < n) : FinGraph :=
  ⟨n, hn, completeGraph (Fin n)⟩

/-- Vertex count of `FinGraph.complete n hn`. -/
theorem FinGraph.complete_n (n : ℕ) (hn : 0 < n) : (FinGraph.complete n hn).n = n := by rfl

/-- Canonical isomorphism `(FinGraph.complete n hn).graph ≃g completeGraph (Fin n)`. -/
def FinGraph.isoComplete (n : ℕ) (hn : 0 < n) :
    (FinGraph.complete n hn).graph ≃g completeGraph (Fin n) := SimpleGraph.Iso.refl

/-- Adjacency in `FinGraph.complete n hn`. -/
theorem FinGraph.complete_adj (n : ℕ) (hn : 0 < n) {u v : Fin (FinGraph.complete n hn).n} :
    (FinGraph.complete n hn).graph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Edge count of `FinGraph.complete n hn`. -/
theorem FinGraph.complete_edgeCount (n : ℕ) (hn : 0 < n) :
    (FinGraph.complete n hn).edgeCount = Nat.card (completeGraph (Fin n)).edgeSet := by rfl

/-- Homomorphisms from `FinGraph.complete 1 _` count the vertices of `G`. -/
theorem homCount_finGraph_complete_one_left {V : Type*} (G : SimpleGraph V) (h1 : 0 < 1) :
    homCount (FinGraph.complete 1 h1).graph G = Nat.card V :=
  homCount_complete_one_left G

/-- Edgeless graph `E_n` on `n` isolated vertices (`0 < n`). -/
@[expose]
def FinGraph.edgeless (n : ℕ) (hn : 0 < n) : FinGraph :=
  ⟨n, hn, ⊥⟩

/-- Vertex count of `FinGraph.edgeless n hn`. -/
theorem FinGraph.edgeless_n (n : ℕ) (hn : 0 < n) : (FinGraph.edgeless n hn).n = n := by rfl

/-- Canonical isomorphism `(FinGraph.edgeless n hn).graph ≃g (⊥ : SimpleGraph (Fin n))`. -/
def FinGraph.isoEdgeless (n : ℕ) (hn : 0 < n) :
    (FinGraph.edgeless n hn).graph ≃g (⊥ : SimpleGraph (Fin n)) := SimpleGraph.Iso.refl

/-- Path graph `P_n` on `n` vertices (`0 < n`). -/
@[expose]
def FinGraph.path (n : ℕ) (hn : 0 < n) : FinGraph :=
  ⟨n, hn, SimpleGraph.pathGraph n⟩

/-- Cycle graph `C_n` on `n` vertices (`0 < n`). -/
@[expose]
def FinGraph.cycle (n : ℕ) (hn : 0 < n) : FinGraph :=
  ⟨n, hn, SimpleGraph.cycleGraph n⟩

/-- Star graph `S_n` on `n` vertices (`0 < n`). -/
@[expose]
def FinGraph.star (n : ℕ) (hn : 0 < n) : FinGraph :=
  ⟨n, hn, starGraph n⟩

/-- Canonical isomorphism `(FinGraph.star n hn).graph ≃g starGraph n`. -/
def FinGraph.isoStar (n : ℕ) (hn : 0 < n) :
    (FinGraph.star n hn).graph ≃g starGraph n := SimpleGraph.Iso.refl

/-- Complement graph `G^c` of a `FinGraph`. -/
@[expose]
def FinGraph.compl (G : FinGraph) : FinGraph :=
  ⟨G.n, G.hn, G.graphᶜ⟩

/-- Double complement of a `FinGraph` is the original graph. -/
@[simp]
theorem FinGraph.compl_compl (G : FinGraph) : G.compl.compl = G := by
  cases G; dsimp only [FinGraph.compl]; congr 1; exact _root_.compl_compl _

/-- Disjoint union `G ⊔ H` of two `FinGraph`s on `Fin (G.n + H.n)`. -/
@[expose]
def FinGraph.disjUnion (G H : FinGraph) : FinGraph :=
  ⟨G.n + H.n, Nat.add_pos_left G.hn H.n, (G.graph ⊕g H.graph).map finSumFinEquiv.toEmbedding⟩

/-- `G.disjUnion H` is isomorphic to `G.graph ⊕g H.graph`. -/
def FinGraph.isoDisjUnion (G H : FinGraph) : (G.disjUnion H).graph ≃g G.graph ⊕g H.graph :=
  (Iso.map finSumFinEquiv (G.graph ⊕g H.graph)).symm

/-- Disjoint union of `ℓ` copies of `G` (`0 < ℓ`) on `Fin (ℓ * G.n)`. -/
@[expose]
def FinGraph.mulCopy (ℓ : ℕ) (hℓ : 0 < ℓ) (G : FinGraph) : FinGraph :=
  ⟨ℓ * G.n, Nat.mul_pos hℓ G.hn, (disjointCopy ℓ G.graph).map finProdFinEquiv.toEmbedding⟩

/-- `G.mulCopy ℓ hℓ` is isomorphic to `disjointCopy ℓ G.graph`. -/
def FinGraph.isoMulCopy (ℓ : ℕ) (hℓ : 0 < ℓ) (G : FinGraph) :
    (G.mulCopy ℓ hℓ).graph ≃g disjointCopy ℓ G.graph :=
  (Iso.map finProdFinEquiv (disjointCopy ℓ G.graph)).symm

/-- Tensor product `G × H` of two `FinGraph`s on `Fin (G.n * H.n)`. -/
@[expose]
def FinGraph.tensorProd (G H : FinGraph) : FinGraph :=
  ⟨G.n * H.n, Nat.mul_pos G.hn H.hn,
    (Papers.lipics_mfcs_2022_32.tensorProd G.graph H.graph).map finProdFinEquiv.toEmbedding⟩

/-- `G.tensorProd H` is isomorphic to `tensorProd G.graph H.graph`. -/
def FinGraph.isoTensorProd (G H : FinGraph) :
    (G.tensorProd H).graph ≃g Papers.lipics_mfcs_2022_32.tensorProd G.graph H.graph :=
  (Iso.map finProdFinEquiv (Papers.lipics_mfcs_2022_32.tensorProd G.graph H.graph)).symm

/-- A canonical enumeration `F₀ : ℕ → FinGraph` of all finite nonempty graphs up to isomorphism,
monotone with respect to `FinGraph.le` and starting with the singleton graph `K₁` (Equation (3)).
-/
structure GraphEnumeration where
  /-- The `i`-th graph `F_i^0` in the enumeration (0-indexed, with `enum 0 ≃ K₁`). -/
  enum : ℕ → FinGraph
  /-- Every finite nonempty graph is isomorphic to a unique entry in the enumeration. -/
  iso_unique : ∀ G : FinGraph, ∃! i : ℕ, (enum i).Iso G
  /-- Monotonicity with respect to vertex count and edge count (`FinGraph.le`). -/
  mono : ∀ {i j : ℕ}, i ≤ j → (enum i).le (enum j)
  /-- The initial graph `enum 0` has a single vertex. -/
  zero_n : (enum 0).n = 1

private noncomputable def graphsOfSize (k : ℕ) : List FinGraph := by
  classical
  let s : Setoid (SimpleGraph (Fin (k + 1))) :=
    ⟨fun G H ↦ Nonempty (G ≃g H),
     ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
  let Q := Quotient s
  have : Fintype (SimpleGraph (Fin (k + 1))) := inferInstance
  have : Fintype Q := Quotient.fintype s
  let reps : List FinGraph :=
    (Finset.univ : Finset Q).toList.map fun q ↦ ⟨k + 1, Nat.succ_pos k, q.out⟩
  exact reps.mergeSort (fun A B ↦ decide (A.edgeCount ≤ B.edgeCount))

private lemma graphsOfSize_n {k : ℕ} {G : FinGraph}
    (hG : G ∈ graphsOfSize k) : G.n = k + 1 := by
  classical
  simp only [graphsOfSize] at hG
  have hmem := (List.mem_mergeSort).mp hG
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
  rfl

private lemma graphsOfSize_length_pos (k : ℕ) : 0 < (graphsOfSize k).length := by
  classical
  simp only [graphsOfSize, List.length_mergeSort, List.length_map, Finset.length_toList]
  have : Nonempty (SimpleGraph (Fin (k + 1))) := ⟨⊥⟩
  exact Fintype.card_pos

private lemma graphsOfSize_pairwise_le (k : ℕ) :
    (graphsOfSize k).Pairwise (fun A B ↦ A.edgeCount ≤ B.edgeCount) := by
  classical
  have hp := List.pairwise_mergeSort
    (le := fun A B : FinGraph ↦ decide (A.edgeCount ≤ B.edgeCount))
    (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b ↦ by rcases le_total a.edgeCount b.edgeCount with h | h <;> simp [h])
    ((Finset.univ : Finset (Quotient
      ⟨fun G H : SimpleGraph (Fin (k + 1)) ↦ Nonempty (G ≃g H),
       ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩)).toList.map
      fun q ↦ ⟨k + 1, Nat.succ_pos k, q.out⟩)
  exact hp.imp fun h ↦ of_decide_eq_true h

private lemma graphsOfSize_exists_iso (k : ℕ) (G : SimpleGraph (Fin (k + 1))) :
    ∃ H ∈ graphsOfSize k, H.Iso ⟨k + 1, Nat.succ_pos k, G⟩ := by
  classical
  let s : Setoid (SimpleGraph (Fin (k + 1))) :=
    ⟨fun A B ↦ Nonempty (A ≃g B),
     ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
  let q : Quotient s := Quotient.mk s G
  refine ⟨⟨k + 1, Nat.succ_pos k, q.out⟩, ?_, ?_⟩
  · simp only [graphsOfSize]
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩
  · exact Quotient.exact (Quotient.out_eq q)

private lemma graphsOfSize_pairwise_not_iso (k : ℕ) :
    (graphsOfSize k).Pairwise (fun A B ↦ ¬ A.Iso B) := by
  classical
  let s : Setoid (SimpleGraph (Fin (k + 1))) :=
    ⟨fun A B ↦ Nonempty (A ≃g B),
     ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
  have hnodup_q : (Finset.univ : Finset (Quotient s)).toList.Nodup := Finset.nodup_toList _
  have hpw_raw : ((Finset.univ : Finset (Quotient s)).toList.map
      fun q ↦ (⟨k + 1, Nat.succ_pos k, q.out⟩ : FinGraph)).Pairwise (fun A B ↦ ¬ A.Iso B) := by
    rw [List.pairwise_map]
    exact hnodup_q.imp fun {q₁ q₂} hne hiso ↦
      hne (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hiso)
  have hperm := List.mergeSort_perm
    ((Finset.univ : Finset (Quotient s)).toList.map
      fun q ↦ (⟨k + 1, Nat.succ_pos k, q.out⟩ : FinGraph))
    (fun A B ↦ decide (A.edgeCount ≤ B.edgeCount))
  exact (List.Perm.pairwise_iff (fun {_ _} h h' ↦ h h'.symm) hperm).mpr hpw_raw

private noncomputable def cumulativeCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumulativeCount k + (graphsOfSize k).length

private lemma cumulativeCount_strictMono : StrictMono cumulativeCount :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hpos := graphsOfSize_length_pos k
    change cumulativeCount k < cumulativeCount k + (graphsOfSize k).length
    omega

private lemma exists_block_of_lt {m i : ℕ} (hi : i < cumulativeCount m) :
    ∃ k : ℕ, cumulativeCount k ≤ i ∧ i < cumulativeCount (k + 1) := by
  induction m with
  | zero => simp [cumulativeCount] at hi
  | succ m ih =>
    by_cases h : cumulativeCount m ≤ i
    · exact ⟨m, h, hi⟩
    · exact ih (Nat.lt_of_not_ge h)

private lemma exists_block (i : ℕ) :
    ∃ k : ℕ, cumulativeCount k ≤ i ∧ i < cumulativeCount (k + 1) :=
  exists_block_of_lt (lt_of_le_of_lt (cumulativeCount_strictMono.id_le i)
    (cumulativeCount_strictMono (Nat.lt_succ_self i)))

private lemma block_unique {i k₁ k₂ : ℕ}
    (h1 : cumulativeCount k₁ ≤ i ∧ i < cumulativeCount (k₁ + 1))
    (h2 : cumulativeCount k₂ ≤ i ∧ i < cumulativeCount (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁ + 1 ≤ k₂ := hlt
    have hm := cumulativeCount_strictMono.monotone hle
    omega
  · have hle : k₂ + 1 ≤ k₁ := hgt
    have hm := cumulativeCount_strictMono.monotone hle
    omega

private noncomputable def enumAt (k j : ℕ) : FinGraph :=
  (graphsOfSize k).getD j (FinGraph.complete 1 Nat.one_pos)

private lemma enumAt_eq_get {k : ℕ} (j : Fin (graphsOfSize k).length) :
    enumAt k j.val = (graphsOfSize k).get j := by
  simp [enumAt, List.getD_eq_getElem?_getD, j.isLt]

/-- Existence of a canonical `GraphEnumeration`. -/
theorem nonempty_graphEnumeration : Nonempty GraphEnumeration := by
  classical
  let blk (i : ℕ) : ℕ := (exists_block i).choose
  have hblk (i : ℕ) : cumulativeCount (blk i) ≤ i ∧ i < cumulativeCount (blk i + 1) :=
    (exists_block i).choose_spec
  have hlt_len (i : ℕ) : i - cumulativeCount (blk i) < (graphsOfSize (blk i)).length := by
    have h1 := (hblk i).1; have h2 := (hblk i).2
    simp only [cumulativeCount] at h2; omega
  let enum (i : ℕ) : FinGraph := enumAt (blk i) (i - cumulativeCount (blk i))
  have henum_mem (i : ℕ) : enum i ∈ graphsOfSize (blk i) := by
    dsimp only [enum]
    rw [enumAt_eq_get ⟨i - cumulativeCount (blk i), hlt_len i⟩]
    exact List.get_mem _ _
  have henum_n (i : ℕ) : (enum i).n = blk i + 1 := graphsOfSize_n (henum_mem i)
  have hblk_eq : ∀ {k j : ℕ}, j < (graphsOfSize k).length →
      blk (cumulativeCount k + j) = k := fun {k j} hj ↦
    block_unique (hblk _) ⟨Nat.le_add_right _ _, by simpa [cumulativeCount] using hj⟩
  refine ⟨⟨enum, ?_, ?_, ?_⟩⟩
  · intro G
    have hkn : G.n = (G.n - 1) + 1 := by have := G.hn; omega
    let k := G.n - 1
    let eG : G.graph ≃g G.graph.map (finCongr hkn).toEmbedding :=
      Iso.map (finCongr hkn) G.graph
    obtain ⟨H, hHmem, hHiso⟩ := graphsOfSize_exists_iso k (G.graph.map (finCongr hkn).toEmbedding)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hHmem
    refine ⟨cumulativeCount k + j.val, ?_, ?_⟩
    · have hb : blk (cumulativeCount k + j.val) = k := hblk_eq j.isLt
      have heq : enum (cumulativeCount k + j.val) = (graphsOfSize k).get j := by
        dsimp only [enum]
        rw [hb, Nat.add_sub_cancel_left, enumAt_eq_get j]
      change (enum (cumulativeCount k + j.val)).Iso G
      rw [heq]
      exact hHiso.trans (show (⟨k + 1, Nat.succ_pos k,
        G.graph.map (finCongr hkn).toEmbedding⟩ : FinGraph).Iso G from ⟨eG.symm⟩)
    · intro i hi
      have hbi : blk i = k := by
        have h1 := hi.card_eq; rw [henum_n i] at h1; omega
      have hlt_i : i - cumulativeCount k < (graphsOfSize k).length := by
        have := hlt_len i; rwa [hbi] at this
      have heq_i : enum i = (graphsOfSize k).get ⟨i - cumulativeCount k, hlt_i⟩ := by
        dsimp only [enum]; rw [hbi, enumAt_eq_get ⟨i - cumulativeCount k, hlt_i⟩]
      have hidx_eq : i - cumulativeCount k = j.val := by
        by_contra hne
        have hiso2 : ((graphsOfSize k).get ⟨i - cumulativeCount k, hlt_i⟩).Iso
            ((graphsOfSize k).get j) :=
          (heq_i ▸ hi).trans ((show G.Iso ⟨k + 1, Nat.succ_pos k,
            G.graph.map (finCongr hkn).toEmbedding⟩ from ⟨eG⟩).trans hHiso.symm)
        have hpw := graphsOfSize_pairwise_not_iso k
        rw [List.pairwise_iff_get] at hpw
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw ⟨i - cumulativeCount k, hlt_i⟩ j hlt hiso2
        · exact hpw j ⟨i - cumulativeCount k, hlt_i⟩ hgt hiso2.symm
      have hle := (hblk i).1; rw [hbi] at hle; omega
  · intro i j hij
    by_cases hbeq : blk i = blk j
    · refine Or.inr ⟨by rw [henum_n, henum_n, hbeq], ?_⟩
      have hpw := graphsOfSize_pairwise_le (blk j)
      rw [List.pairwise_iff_get] at hpw
      have hlt_i : i - cumulativeCount (blk j) < (graphsOfSize (blk j)).length := by
        have := hlt_len i; rwa [hbeq] at this
      have hlt_j : j - cumulativeCount (blk j) < (graphsOfSize (blk j)).length := hlt_len j
      have heq_i : enum i = (graphsOfSize (blk j)).get ⟨i - cumulativeCount (blk j), hlt_i⟩ := by
        dsimp only [enum]; rw [hbeq, enumAt_eq_get ⟨i - cumulativeCount (blk j), hlt_i⟩]
      have heq_j : enum j = (graphsOfSize (blk j)).get ⟨j - cumulativeCount (blk j), hlt_j⟩ := by
        dsimp only [enum]; rw [enumAt_eq_get ⟨j - cumulativeCount (blk j), hlt_j⟩]
      rw [heq_i, heq_j]
      by_cases hsub : i - cumulativeCount (blk j) = j - cumulativeCount (blk j)
      · simp [hsub]
      · have hle_sub : i - cumulativeCount (blk j) < j - cumulativeCount (blk j) :=
          lt_of_le_of_ne (Nat.sub_le_sub_right hij _) hsub
        exact hpw ⟨i - cumulativeCount (blk j), hlt_i⟩ ⟨j - cumulativeCount (blk j), hlt_j⟩ hle_sub
    · have hlt : blk i < blk j := by
        by_contra hge
        have hgt : blk j + 1 ≤ blk i := lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm hbeq)
        have h1 := cumulativeCount_strictMono.monotone hgt
        have h2 := (hblk i).1
        have h3 := (hblk j).2
        omega
      exact Or.inl (by rw [henum_n, henum_n]; omega)
  · have hb0 : blk 0 = 0 := by
      refine block_unique (hblk 0) ⟨Nat.le_refl 0, ?_⟩
      simp only [cumulativeCount, zero_add]
      exact graphsOfSize_length_pos 0
    rw [henum_n 0, hb0]

end FinGraphCarrier

section AlgorithmsAndClasses

/-- A graph class `C : FinGraph → Prop` is closed under isomorphism. -/
def IsIsoClosed (C : FinGraph → Prop) : Prop :=
  ∀ ⦃G H : FinGraph⦄, G.Iso H → (C G ↔ C H)

/-- Characterization of `IsIsoClosed`. -/
theorem isIsoClosed_iff {C : FinGraph → Prop} :
    IsIsoClosed C ↔ ∀ ⦃G H : FinGraph⦄, G.Iso H → (C G ↔ C H) := Iff.rfl

/-- Applying an `IsIsoClosed` witness across an isomorphism. -/
theorem IsIsoClosed.iff_of_iso {C : FinGraph → Prop} (hC : IsIsoClosed C)
    {G H : FinGraph} (h : G.Iso H) : C G ↔ C H := hC h

/-- Complement of every graph in `C`: `C^c := {G | G^c ∈ C}` (Proposition 3.4(e)). -/
def complClass (C : FinGraph → Prop) : FinGraph → Prop :=
  fun G ↦ C G.compl

/-- Membership characterization for `complClass`. -/
@[simp]
theorem complClass_iff {C : FinGraph → Prop} {G : FinGraph} :
    complClass C G ↔ C G.compl := Iff.rfl

/-- Logical complement of a graph class: `C^{comp} := {G | G ∉ C}` (Examples 3.3(c)). -/
def negClass (C : FinGraph → Prop) : FinGraph → Prop :=
  fun G ↦ ¬ C G

/-- Membership characterization for `negClass`. -/
@[simp]
theorem negClass_iff {C : FinGraph → Prop} {G : FinGraph} :
    negClass C G ↔ ¬ C G := Iff.rfl

/-- A non-adaptive `hom` algorithm for `C` (Definition 3.1). -/
def HasHomAlgorithm (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasHomAlgorithm`. -/
theorem hasHomAlgorithm_iff {C : FinGraph → Prop} :
    HasHomAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `hom` algorithm for `C` whose queried graphs all have at most `m` vertices
(Remark 3.5). -/
def HasHomAlgorithmBounded (m : ℕ) (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    (∀ i, (F i).n ≤ m) ∧
    ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasHomAlgorithmBounded`. -/
theorem hasHomAlgorithmBounded_iff {m : ℕ} {C : FinGraph → Prop} :
    HasHomAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `emb` algorithm for `C` (Definition 3.1). -/
def HasEmbAlgorithm (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    ∀ G : FinGraph, C G ↔ (fun i ↦ embCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasEmbAlgorithm`. -/
theorem hasEmbAlgorithm_iff {C : FinGraph → Prop} :
    HasEmbAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        ∀ G : FinGraph, C G ↔ (fun i ↦ embCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `emb` algorithm for `C` whose queried graphs all have at most `m` vertices. -/
def HasEmbAlgorithmBounded (m : ℕ) (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    (∀ i, (F i).n ≤ m) ∧
    ∀ G : FinGraph, C G ↔ (fun i ↦ embCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasEmbAlgorithmBounded`. -/
theorem hasEmbAlgorithmBounded_iff {m : ℕ} {C : FinGraph → Prop} :
    HasEmbAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G : FinGraph, C G ↔ (fun i ↦ embCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `s-hom` algorithm for `C` (Definition 3.1). -/
def HasSHomAlgorithm (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    ∀ G : FinGraph, C G ↔ (fun i ↦ sHomCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasSHomAlgorithm`. -/
theorem hasSHomAlgorithm_iff {C : FinGraph → Prop} :
    HasSHomAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        ∀ G : FinGraph, C G ↔ (fun i ↦ sHomCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `s-hom` algorithm for `C` whose queried graphs all have at most `m` vertices. -/
def HasSHomAlgorithmBounded (m : ℕ) (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    (∀ i, (F i).n ≤ m) ∧
    ∀ G : FinGraph, C G ↔ (fun i ↦ sHomCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasSHomAlgorithmBounded`. -/
theorem hasSHomAlgorithmBounded_iff {m : ℕ} {C : FinGraph → Prop} :
    HasSHomAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G : FinGraph, C G ↔ (fun i ↦ sHomCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `s-emb` algorithm for `C` (Definition 3.1). -/
def HasSEmbAlgorithm (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    ∀ G : FinGraph, C G ↔ (fun i ↦ sEmbCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasSEmbAlgorithm`. -/
theorem hasSEmbAlgorithm_iff {C : FinGraph → Prop} :
    HasSEmbAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        ∀ G : FinGraph, C G ↔ (fun i ↦ sEmbCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- A non-adaptive `s-emb` algorithm for `C` whose queried graphs all have at most `m` vertices. -/
def HasSEmbAlgorithmBounded (m : ℕ) (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    (∀ i, (F i).n ≤ m) ∧
    ∀ G : FinGraph, C G ↔ (fun i ↦ sEmbCount (F i).graph G.graph) ∈ X

/-- Characterization of `HasSEmbAlgorithmBounded`. -/
theorem hasSEmbAlgorithmBounded_iff {m : ℕ} {C : FinGraph → Prop} :
    HasSEmbAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G : FinGraph, C G ↔ (fun i ↦ sEmbCount (F i).graph G.graph) ∈ X := Iff.rfl

/-- Answer vector `(n₀, ..., n_{k-1})` produced by a `k`-step adaptive left homomorphism query
strategy `g` on input graph `G` (Definition 7.2). -/
noncomputable def adaptiveHomTrace (E : GraphEnumeration) :
    ∀ {k : ℕ}, (∀ i : Fin k, (Fin i.val → ℕ) → ℕ) → FinGraph → (Fin k → ℕ)
  | 0, _, _ => Fin.elim0
  | k + 1, g, G =>
    let prev : Fin k → ℕ := adaptiveHomTrace E (fun i ↦ g i.castSucc) G
    Fin.snoc prev (homCount (E.enum (g (Fin.last k) prev)).graph G.graph)

/-- Zero-step equation for `adaptiveHomTrace`. -/
@[simp]
theorem adaptiveHomTrace_zero (E : GraphEnumeration)
    (g : ∀ i : Fin 0, (Fin i.val → ℕ) → ℕ) (G : FinGraph) :
    adaptiveHomTrace E g G = Fin.elim0 := by rfl

/-- Inductive step equation for `adaptiveHomTrace`. -/
theorem adaptiveHomTrace_succ (E : GraphEnumeration) {k : ℕ}
    (g : ∀ i : Fin (k + 1), (Fin i.val → ℕ) → ℕ) (G : FinGraph) :
    adaptiveHomTrace E g G =
      Fin.snoc (adaptiveHomTrace E (fun i ↦ g i.castSucc) G)
        (homCount (E.enum (g (Fin.last k) (adaptiveHomTrace E (fun i ↦ g i.castSucc) G))).graph
          G.graph) := by rfl

/-- A `k`-adaptive left `hom` algorithm for `C` (Definition 7.2). -/
def HasAdaptiveHomAlgorithm (E : GraphEnumeration) (k : ℕ) (C : FinGraph → Prop) : Prop :=
  1 ≤ k ∧
    ∃ (g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ) (X : Set (Fin k → ℕ)),
      ∀ G : FinGraph, C G ↔ adaptiveHomTrace E g G ∈ X

/-- Characterization of `HasAdaptiveHomAlgorithm`. -/
theorem hasAdaptiveHomAlgorithm_iff {E : GraphEnumeration} {k : ℕ} {C : FinGraph → Prop} :
    HasAdaptiveHomAlgorithm E k C ↔
      1 ≤ k ∧
        ∃ (g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ) (X : Set (Fin k → ℕ)),
          ∀ G : FinGraph, C G ↔ adaptiveHomTrace E g G ∈ X := Iff.rfl

/-- A non-adaptive right `hom` algorithm for `C` (Definition 8.1). -/
def HasRightHomAlgorithm (C : FinGraph → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
    ∀ G : FinGraph, C G ↔ (fun i ↦ homCount G.graph (F i).graph) ∈ X

/-- Characterization of `HasRightHomAlgorithm`. -/
theorem hasRightHomAlgorithm_iff {C : FinGraph → Prop} :
    HasRightHomAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph) (X : Set (Fin k → ℕ)),
        ∀ G : FinGraph, C G ↔ (fun i ↦ homCount G.graph (F i).graph) ∈ X := Iff.rfl

/-- Answer vector `(n₀, ..., n_{k-1})` produced by a `k`-step adaptive right homomorphism query
strategy `g` on input graph `G` (Section 8). -/
noncomputable def adaptiveRightHomTrace (E : GraphEnumeration) :
    ∀ {k : ℕ}, (∀ i : Fin k, (Fin i.val → ℕ) → ℕ) → FinGraph → (Fin k → ℕ)
  | 0, _, _ => Fin.elim0
  | k + 1, g, G =>
    let prev : Fin k → ℕ := adaptiveRightHomTrace E (fun i ↦ g i.castSucc) G
    Fin.snoc prev (homCount G.graph (E.enum (g (Fin.last k) prev)).graph)

/-- Zero-step equation for `adaptiveRightHomTrace`. -/
@[simp]
theorem adaptiveRightHomTrace_zero (E : GraphEnumeration)
    (g : ∀ i : Fin 0, (Fin i.val → ℕ) → ℕ) (G : FinGraph) :
    adaptiveRightHomTrace E g G = Fin.elim0 := by rfl

/-- Inductive step equation for `adaptiveRightHomTrace`. -/
theorem adaptiveRightHomTrace_succ (E : GraphEnumeration) {k : ℕ}
    (g : ∀ i : Fin (k + 1), (Fin i.val → ℕ) → ℕ) (G : FinGraph) :
    adaptiveRightHomTrace E g G =
      Fin.snoc (adaptiveRightHomTrace E (fun i ↦ g i.castSucc) G)
        (homCount G.graph
          (E.enum (g (Fin.last k) (adaptiveRightHomTrace E (fun i ↦ g i.castSucc) G))).graph) := by
  rfl

/-- A `k`-adaptive right `hom` algorithm for `C` (Section 8). -/
def HasAdaptiveRightHomAlgorithm (E : GraphEnumeration) (k : ℕ) (C : FinGraph → Prop) : Prop :=
  1 ≤ k ∧
    ∃ (g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ) (X : Set (Fin k → ℕ)),
      ∀ G : FinGraph, C G ↔ adaptiveRightHomTrace E g G ∈ X

/-- Characterization of `HasAdaptiveRightHomAlgorithm`. -/
theorem hasAdaptiveRightHomAlgorithm_iff {E : GraphEnumeration} {k : ℕ} {C : FinGraph → Prop} :
    HasAdaptiveRightHomAlgorithm E k C ↔
      1 ≤ k ∧
        ∃ (g : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ) (X : Set (Fin k → ℕ)),
          ∀ G : FinGraph, C G ↔ adaptiveRightHomTrace E g G ∈ X := Iff.rfl

/-- Class `Forb(F)` of graphs with no induced subgraph isomorphic to any member of `F`
(Section 4). -/
def forbClass (F : Finset FinGraph) : FinGraph → Prop :=
  fun G ↦ ∀ H ∈ F, IsEmpty (H.graph ↪g G.graph)

/-- Membership characterization for `forbClass`. -/
theorem forbClass_iff {F : Finset FinGraph} {G : FinGraph} :
    forbClass F G ↔ ∀ H ∈ F, IsEmpty (H.graph ↪g G.graph) := Iff.rfl

/-- Class `C(φ)` of finite nonempty graphs satisfying a first-order sentence `φ` in
`FirstOrder.Language.graph` (Section 4). -/
def foClass (φ : FirstOrder.Language.graph.Sentence) : FinGraph → Prop :=
  fun G ↦ let _ := G.graph.structure; Fin G.n ⊨ φ

/-- Membership characterization for `foClass`. -/
theorem foClass_iff {φ : FirstOrder.Language.graph.Sentence} {G : FinGraph} :
    foClass φ G ↔ (let _ := G.graph.structure; Fin G.n ⊨ φ) := Iff.rfl

/-- Class `P` of topologically planar graphs (Section 5). -/
def planarClass : FinGraph → Prop :=
  fun G ↦ G.graph.IsTopologicallyPlanar

/-- Membership characterization for `planarClass`. -/
@[simp]
theorem planarClass_iff {G : FinGraph} :
    planarClass G ↔ G.graph.IsTopologicallyPlanar := Iff.rfl

/-- Class `C(3-col)` of 3-colorable graphs (Section 5). -/
def threeColorableClass : FinGraph → Prop :=
  fun G ↦ G.graph.Colorable 3

/-- Membership characterization for `threeColorableClass`. -/
@[simp]
theorem threeColorableClass_iff {G : FinGraph} :
    threeColorableClass G ↔ G.graph.Colorable 3 := Iff.rfl

/-- Class `C(∀ x ∃ y E x y)` of graphs with no isolated vertices (Section 6). -/
def noIsolatedClass : FinGraph → Prop :=
  fun G ↦ ∀ v : Fin G.n, ¬ G.graph.IsIsolated v

/-- Membership characterization for `noIsolatedClass`. -/
theorem noIsolatedClass_iff {G : FinGraph} :
    noIsolatedClass G ↔ ∀ v : Fin G.n, ¬ G.graph.IsIsolated v := Iff.rfl

/-- Class `C(3)` of 3-regular graphs (Remark 4.5). -/
def threeRegularClass : FinGraph → Prop :=
  fun G ↦ ∀ v : Fin G.n, Nat.card (G.graph.neighborSet v) = 3

/-- Membership characterization for `threeRegularClass`. -/
theorem threeRegularClass_iff {G : FinGraph} :
    threeRegularClass G ↔ ∀ v : Fin G.n, Nat.card (G.graph.neighborSet v) = 3 := Iff.rfl

/-- Equivalence between `threeRegularClass` and Mathlib's `SimpleGraph.IsRegularOfDegree 3`. -/
theorem threeRegularClass_iff_isRegularOfDegree (G : FinGraph) [DecidableRel G.graph.Adj] :
    threeRegularClass G ↔ G.graph.IsRegularOfDegree 3 := by
  refine forall_congr' fun v ↦ ?_
  rw [Nat.card_eq_fintype_card, G.graph.card_neighborSet_eq_degree]

/-- Class `K(3)` of graphs containing a triangle / clique of size 3 (Proposition 8.2). -/
def hasTriangleClass : FinGraph → Prop :=
  fun G ↦ ¬ G.graph.CliqueFree 3

/-- Membership characterization for `hasTriangleClass`. -/
@[simp]
theorem hasTriangleClass_iff {G : FinGraph} :
    hasTriangleClass G ↔ ¬ G.graph.CliqueFree 3 := Iff.rfl

end AlgorithmsAndClasses

end Papers.lipics_mfcs_2022_32
