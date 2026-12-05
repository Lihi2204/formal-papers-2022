module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Setoid.Partition

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Directed Multigraph Homomorphisms, Embeddings, Quotients, and Kronecker Blow-Ups

This module formalizes the directed-multigraph homomorphism and embedding framework in Lean with
standard axioms for Radu Curticapean, *Determinants from homomorphisms* (`arXiv:2204.10718v1`,
Sections 2.2 and 2.3):

1. **Weighted homomorphism and embedding counts on finite quivers and digraphs**:
   `quiverHomCount`, `quiverEmbCount`, `digraphHomCount`, and `digraphEmbCount`, together with
   multiplicity-exponent formulas, ring-homomorphism preservation, disjoint-union multiplicativity
   for binary (`Digraph.sum`) and indexed (`sigmaDigraph`) unions, and simplified formulas on
   functional digraphs.
2. **Small isomorphism-class carrier `DiMultigraph`**:
   isomorphism classes of finite directed multigraphs represented as vertex-relabeled adjacency
   multiplicity matrices, equipped with constructors `DiMultigraph.ofMatrix`,
   `DiMultigraph.ofQuiver`, and `DiMultigraph.ofDigraph`, vertex and edge cardinalities, and
   well-defined homomorphism and embedding count functionals.
3. **Quotient multigraphs and homomorphism-to-embedding inversion**:
   the quotient multigraph `QuotientQuiver V ρ` retaining emerging self-loops and parallel edges,
   partition expansion of homomorphism counts into quotient embedding counts, recursive
   inversion expressing embedding counts as homomorphism counts plus strictly smaller-order
   terms, and its specialization to finite quivers.
4. **Kronecker blow-ups with all-ones matrices**:
   `allOnesMatrix`, `kroneckerBlowup`, and the polynomial scaling law
   `hom(F → A ⊗ J_t) = t ^ |V(F)| * hom(F → A)` across quivers, isomorphism classes, and digraphs.

## Main declarations

- `Papers.arxiv_2204_10718.quiverHomCount`, `Papers.arxiv_2204_10718.quiverEmbCount`,
  `Papers.arxiv_2204_10718.digraphHomCount`, `Papers.arxiv_2204_10718.digraphEmbCount`,
  `Papers.arxiv_2204_10718.sigmaDigraph`
- `Papers.arxiv_2204_10718.DiMultigraph`, `Papers.arxiv_2204_10718.DiMultigraph.ofMatrix`,
  `Papers.arxiv_2204_10718.DiMultigraph.ofQuiver`,
  `Papers.arxiv_2204_10718.DiMultigraph.ofDigraph`,
  `Papers.arxiv_2204_10718.DiMultigraph.vertexCard`,
  `Papers.arxiv_2204_10718.DiMultigraph.edgeCard`,
  `Papers.arxiv_2204_10718.DiMultigraph.homCount`,
  `Papers.arxiv_2204_10718.DiMultigraph.embCount`
- `Papers.arxiv_2204_10718.QuotientQuiver`,
  `Papers.arxiv_2204_10718.quiverHomCount_eq_sum_setoid_embCount`,
  `Papers.arxiv_2204_10718.quiverEmbCount_eq_homCount_sub_sum_ne_bot`,
  `Papers.arxiv_2204_10718.exists_embCount_eq_homCount_add_lowerOrder`,
  `Papers.arxiv_2204_10718.exists_quiverEmbCount_eq_quiverHomCount_add_lowerOrder`
- `Papers.arxiv_2204_10718.allOnesMatrix`, `Papers.arxiv_2204_10718.kroneckerBlowup`,
  `Papers.arxiv_2204_10718.quiverHomCount_kroneckerBlowup`,
  `Papers.arxiv_2204_10718.DiMultigraph.homCount_kroneckerBlowup`,
  `Papers.arxiv_2204_10718.digraphHomCount_kroneckerBlowup`

## Source correspondence

- `\label{eq: hom-def}` (Section 2.2, eqs. (6)–(7)): `quiverHomCount`, `quiverEmbCount`,
  `digraphHomCount`, `digraphEmbCount`, `DiMultigraph.homCount`, `DiMultigraph.embCount`.
- `\label{eq: hom-cc}` (Section 2.2, component independence): `digraphHomCount_sum`,
  `sigmaDigraph`, `digraphHomCount_sigma`, `digraphHomCount_of_functional`,
  `digraphEmbCount_of_functional`.
- `\label{eq: hom-emb-1}` (Section 2.2, eq. (11)): `QuotientQuiver`,
  `quiverHomCount_eq_sum_setoid_embCount`.
- `\label{eq: emb-hom-1}` (Section 2.2, eq. (12)): `ofQuiver_quotientQuiver_bot`,
  `quiverEmbCount_quotientQuiver_bot`, `card_quotientQuiver_lt`,
  `quiverEmbCount_eq_homCount_sub_sum_ne_bot`.
- `\label{lem: emb-hom}` (Section 2.2, Lemma 1): `exists_embCount_eq_homCount_add_lowerOrder`,
  `exists_quiverEmbCount_eq_quiverHomCount_add_lowerOrder`.
- `\label{claim: hom-blowup}` (Section 2.3, Claim 3): `allOnesMatrix`, `kroneckerBlowup`,
  `quiverHomCount_kroneckerBlowup`, `DiMultigraph.homCount_kroneckerBlowup`,
  `digraphHomCount_kroneckerBlowup`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2204_10718

/-! ### 1. Weighted Homomorphism and Embedding Counts on Finite Quivers and Digraphs -/

section QuiverCounts

/-- Classical `Fintype` instance on function spaces `V → ι` between finite types without requiring
`[DecidableEq V]` from callers. -/
noncomputable scoped instance instFintypeFunOfFintype {V ι : Type*} [Fintype V] [Fintype ι] :
    Fintype (V → ι) := by
  classical exact Pi.instFintype

/-- Weighted homomorphism count $\hom(L \to A)$ from a finite quiver on vertex type `V` into a
square matrix `A`, summing edge-weight products over all vertex maps `f : V → ι`. -/
noncomputable def quiverHomCount (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  ∑ f : V → ι, ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (f u) (f v)

/-- Definitional unfolding of `quiverHomCount`. -/
theorem quiverHomCount_def (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverHomCount V A = ∑ f : V → ι, ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (f u) (f v) := rfl

/-- Weighted embedding count $\mathrm{emb}(L \to A)$ from a finite quiver on vertex type `V` into a
square matrix `A`, summing edge-weight products over all injective vertex maps `f : V ↪ ι`. -/
noncomputable def quiverEmbCount (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  ∑ f : V ↪ ι, ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (f u) (f v)

/-- Definitional unfolding of `quiverEmbCount`. -/
theorem quiverEmbCount_def (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverEmbCount V A = ∑ f : V ↪ ι, ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (f u) (f v) := rfl

/-- Expresses `quiverHomCount` in terms of arrow-multiplicity powers `A (f u) (f v) ^ card (u ⟶ v)`.
-/
theorem quiverHomCount_eq_sum_pow_card (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverHomCount V A = ∑ f : V → ι, ∏ u : V, ∏ v : V, A (f u) (f v) ^ Fintype.card (u ⟶ v) := by
  simp [quiverHomCount_def]

/-- Expresses `quiverEmbCount` in terms of arrow-multiplicity powers `A (f u) (f v) ^ card (u ⟶ v)`.
-/
theorem quiverEmbCount_eq_sum_pow_card (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverEmbCount V A = ∑ f : V ↪ ι, ∏ u : V, ∏ v : V, A (f u) (f v) ^ Fintype.card (u ⟶ v) := by
  simp [quiverEmbCount_def]

/-- Semiring homomorphisms commute with `quiverHomCount`. -/
theorem map_quiverHomCount (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R S F : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (φ : F) (A : Matrix ι ι R) :
    φ (quiverHomCount V A) = quiverHomCount V (A.map φ) := by
  simp [quiverHomCount_def, map_sum, map_prod]

/-- Semiring homomorphisms commute with `quiverEmbCount`. -/
theorem map_quiverEmbCount (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R S F : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (φ : F) (A : Matrix ι ι R) :
    φ (quiverEmbCount V A) = quiverEmbCount V (A.map φ) := by
  simp [quiverEmbCount_def, map_sum, map_prod]

private lemma quiverHomCount_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Quiver V₁] [Quiver V₂] [∀ u v : V₁, Fintype (u ⟶ v)] [∀ u v : V₂, Fintype (u ⟶ v)]
    (e : V₁ ≃ V₂) (he : ∀ u v : V₁, (u ⟶ v) ≃ (e u ⟶ e v))
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverHomCount V₁ A = quiverHomCount V₂ A := by
  rw [quiverHomCount_eq_sum_pow_card, quiverHomCount_eq_sum_pow_card]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι))
    (fun f : V₁ → ι ↦ ∏ u : V₁, ∏ v : V₁, A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun g : V₂ → ι ↦ ∏ u : V₂, ∏ v : V₂, A (g u) (g v) ^ Fintype.card (u ⟶ v)) fun f ↦ ?_
  refine Fintype.prod_equiv e
    (fun u : V₁ ↦ ∏ v : V₁, A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun u₂ : V₂ ↦ ∏ v₂ : V₂, A ((e.arrowCongr (Equiv.refl ι) f) u₂)
      ((e.arrowCongr (Equiv.refl ι) f) v₂) ^ Fintype.card (u₂ ⟶ v₂)) fun u ↦ ?_
  refine Fintype.prod_equiv e
    (fun v : V₁ ↦ A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun v₂ : V₂ ↦ A ((e.arrowCongr (Equiv.refl ι) f) (e u))
      ((e.arrowCongr (Equiv.refl ι) f) v₂) ^ Fintype.card (e u ⟶ v₂)) fun v ↦ ?_
  simp [Equiv.arrowCongr, Fintype.card_congr (he u v)]

private lemma quiverEmbCount_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Quiver V₁] [Quiver V₂] [∀ u v : V₁, Fintype (u ⟶ v)] [∀ u v : V₂, Fintype (u ⟶ v)]
    (e : V₁ ≃ V₂) (he : ∀ u v : V₁, (u ⟶ v) ≃ (e u ⟶ e v))
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverEmbCount V₁ A = quiverEmbCount V₂ A := by
  rw [quiverEmbCount_eq_sum_pow_card, quiverEmbCount_eq_sum_pow_card]
  refine Fintype.sum_equiv (Equiv.embeddingCongr e (Equiv.refl ι))
    (fun f : V₁ ↪ ι ↦ ∏ u : V₁, ∏ v : V₁, A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun g : V₂ ↪ ι ↦ ∏ u : V₂, ∏ v : V₂, A (g u) (g v) ^ Fintype.card (u ⟶ v)) fun f ↦ ?_
  refine Fintype.prod_equiv e
    (fun u : V₁ ↦ ∏ v : V₁, A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun u₂ : V₂ ↦ ∏ v₂ : V₂, A ((e.embeddingCongr (Equiv.refl ι) f) u₂)
      ((e.embeddingCongr (Equiv.refl ι) f) v₂) ^ Fintype.card (u₂ ⟶ v₂)) fun u ↦ ?_
  refine Fintype.prod_equiv e
    (fun v : V₁ ↦ A (f u) (f v) ^ Fintype.card (u ⟶ v))
    (fun v₂ : V₂ ↦ A ((e.embeddingCongr (Equiv.refl ι) f) (e u))
      ((e.embeddingCongr (Equiv.refl ι) f) v₂) ^ Fintype.card (e u ⟶ v₂)) fun v ↦ ?_
  simp [Equiv.embeddingCongr, Fintype.card_congr (he u v)]

end QuiverCounts

section DigraphCounts

/-- Type wrapper equipping a vertex type `V` with the arrow quiver `PLift (P.Adj u v)` of a
digraph `P : Digraph V`. -/
def DigraphQuiver {V : Type*} (_ : Digraph V) : Type _ := V

/-- Finite vertex instance on `DigraphQuiver P`. -/
instance instFintypeDigraphQuiver {V : Type*} [Fintype V] (P : Digraph V) :
    Fintype (DigraphQuiver P) := inferInstanceAs (Fintype V)

/-- Arrow quiver instance on `DigraphQuiver P` with arrows `PLift (P.Adj u v)`. -/
instance instQuiverDigraphQuiver {V : Type*} (P : Digraph V) : Quiver (DigraphQuiver P) where
  Hom u v := PLift (P.Adj u v)

/-- Classical finite arrow-set instance on `DigraphQuiver P` without requiring decidable adjacency
from callers. -/
noncomputable instance instFintypeHomDigraphQuiver {V : Type*} (P : Digraph V)
    (u v : DigraphQuiver P) : Fintype (u ⟶ v) := by
  classical exact inferInstanceAs (Fintype (PLift (P.Adj u v)))

/-- Weighted homomorphism count $\hom(P \to A)$ from a finite digraph `P : Digraph V` into a
square matrix `A`, defined via the arrow quiver `PLift (P.Adj u v)` on `DigraphQuiver P`. -/
noncomputable def digraphHomCount {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) (A : Matrix ι ι R) : R :=
  quiverHomCount (DigraphQuiver P) A

/-- Definitional bridge from `digraphHomCount P A` to `quiverHomCount (DigraphQuiver P) A`. -/
theorem digraphHomCount_def {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) (A : Matrix ι ι R) :
    digraphHomCount P A = quiverHomCount (DigraphQuiver P) A := rfl

/-- Weighted embedding count $\mathrm{emb}(P \to A)$ from a finite digraph `P : Digraph V` into a
square matrix `A`, defined via the arrow quiver `PLift (P.Adj u v)` on `DigraphQuiver P`. -/
noncomputable def digraphEmbCount {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) (A : Matrix ι ι R) : R :=
  quiverEmbCount (DigraphQuiver P) A

/-- Definitional bridge from `digraphEmbCount P A` to `quiverEmbCount (DigraphQuiver P) A`. -/
theorem digraphEmbCount_def {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) (A : Matrix ι ι R) :
    digraphEmbCount P A = quiverEmbCount (DigraphQuiver P) A := rfl

/-- Semiring homomorphisms commute with `digraphHomCount`. -/
theorem map_digraphHomCount {V ι R S F : Type*} [Fintype V] [Fintype ι]
    [CommSemiring R] [CommSemiring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (P : Digraph V) (A : Matrix ι ι R) :
    φ (digraphHomCount P A) = digraphHomCount P (A.map φ) :=
  map_quiverHomCount (DigraphQuiver P) φ A

/-- Semiring homomorphisms commute with `digraphEmbCount`. -/
theorem map_digraphEmbCount {V ι R S F : Type*} [Fintype V] [Fintype ι]
    [CommSemiring R] [CommSemiring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (P : Digraph V) (A : Matrix ι ι R) :
    φ (digraphEmbCount P A) = digraphEmbCount P (A.map φ) :=
  map_quiverEmbCount (DigraphQuiver P) φ A

private lemma card_hom_digraphQuiver_eq_ite {V : Type*} (P : Digraph V) (u v : V)
    [Decidable (P.Adj u v)] :
    @Fintype.card (PLift (P.Adj u v)) (instFintypeHomDigraphQuiver P u v) =
      if P.Adj u v then 1 else 0 := by
  split_ifs with h
  · let _ : Fintype (PLift (P.Adj u v)) := instFintypeHomDigraphQuiver P u v
    have _ : Unique (PLift (P.Adj u v)) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    exact Fintype.card_unique
  · let _ : Fintype (PLift (P.Adj u v)) := instFintypeHomDigraphQuiver P u v
    have _ : IsEmpty (PLift (P.Adj u v)) := ⟨fun ⟨hadj⟩ ↦ h hadj⟩
    exact Fintype.card_eq_zero

/-- Rewrites `digraphHomCount P A` using conditional edge weights `if P.Adj u v then A (f u) (f v)
else 1` when `P.Adj` is decidable. -/
theorem digraphHomCount_eq_sum_ite {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) [DecidableRel P.Adj] (A : Matrix ι ι R) :
    digraphHomCount P A =
      ∑ f : V → ι, ∏ u : V, ∏ v : V, if P.Adj u v then A (f u) (f v) else 1 := by
  rw [digraphHomCount_def, quiverHomCount_eq_sum_pow_card]
  refine Finset.sum_congr rfl fun (f : V → ι) _ ↦ Finset.prod_congr rfl fun (u : V) _ ↦
    Finset.prod_congr rfl fun (v : V) _ ↦ ?_
  change A (f u) (f v) ^ @Fintype.card (PLift (P.Adj u v)) (instFintypeHomDigraphQuiver P u v) =
    if P.Adj u v then A (f u) (f v) else 1
  rw [card_hom_digraphQuiver_eq_ite P u v]
  split_ifs <;> simp

/-- Rewrites `digraphEmbCount P A` using conditional edge weights `if P.Adj u v then A (f u) (f v)
else 1` when `P.Adj` is decidable. -/
theorem digraphEmbCount_eq_sum_ite {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) [DecidableRel P.Adj] (A : Matrix ι ι R) :
    digraphEmbCount P A =
      ∑ f : V ↪ ι, ∏ u : V, ∏ v : V, if P.Adj u v then A (f u) (f v) else 1 := by
  rw [digraphEmbCount_def, quiverEmbCount_eq_sum_pow_card]
  refine Finset.sum_congr rfl fun (f : V ↪ ι) _ ↦ Finset.prod_congr rfl fun (u : V) _ ↦
    Finset.prod_congr rfl fun (v : V) _ ↦ ?_
  change A (f u) (f v) ^ @Fintype.card (PLift (P.Adj u v)) (instFintypeHomDigraphQuiver P u v) =
    if P.Adj u v then A (f u) (f v) else 1
  rw [card_hom_digraphQuiver_eq_ite P u v]
  split_ifs <;> simp

/-- Digraph isomorphism preserves `digraphHomCount`. -/
theorem digraphHomCount_congr_iso {V₁ V₂ ι R : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    [CommSemiring R] {P₁ : Digraph V₁} {P₂ : Digraph V₂} (φ : P₁.Iso P₂) (A : Matrix ι ι R) :
    digraphHomCount P₁ A = digraphHomCount P₂ A :=
  quiverHomCount_congr (V₁ := DigraphQuiver P₁) (V₂ := DigraphQuiver P₂) φ.toEquiv
    (fun u v ↦ Equiv.plift.trans ((Equiv.ofIff (φ.map_rel_iff (a := u) (b := v)).symm).trans
      Equiv.plift.symm)) A

/-- Digraph isomorphism preserves `digraphEmbCount`. -/
theorem digraphEmbCount_congr_iso {V₁ V₂ ι R : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    [CommSemiring R] {P₁ : Digraph V₁} {P₂ : Digraph V₂} (φ : P₁.Iso P₂) (A : Matrix ι ι R) :
    digraphEmbCount P₁ A = digraphEmbCount P₂ A :=
  quiverEmbCount_congr (V₁ := DigraphQuiver P₁) (V₂ := DigraphQuiver P₂) φ.toEquiv
    (fun u v ↦ Equiv.plift.trans ((Equiv.ofIff (φ.map_rel_iff (a := u) (b := v)).symm).trans
      Equiv.plift.symm)) A

/-- Homomorphism count from a binary disjoint union `P₁.sum P₂` factors as the product of the
homomorphism counts of its components. -/
theorem digraphHomCount_sum {V₁ V₂ ι R : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    [CommSemiring R] (P₁ : Digraph V₁) (P₂ : Digraph V₂) (A : Matrix ι ι R) :
    digraphHomCount (P₁.sum P₂) A = digraphHomCount P₁ A * digraphHomCount P₂ A := by
  classical
  rw [digraphHomCount_eq_sum_ite, digraphHomCount_eq_sum_ite, digraphHomCount_eq_sum_ite,
    Fintype.sum_mul_sum]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V₁ V₂ ι)
    (fun f : V₁ ⊕ V₂ → ι ↦ ∏ u : V₁ ⊕ V₂, ∏ v : V₁ ⊕ V₂,
      if (P₁.sum P₂).Adj u v then A (f u) (f v) else 1)
    (fun p : (V₁ → ι) × (V₂ → ι) ↦
      (∏ u : V₁, ∏ v : V₁, if P₁.Adj u v then A (p.1 u) (p.1 v) else 1) *
        (∏ u : V₂, ∏ v : V₂, if P₂.Adj u v then A (p.2 u) (p.2 v) else 1)) fun f ↦ ?_).trans
    (Fintype.sum_prod_type _)
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun u₁ _ ↦ ?_
    rw [Fintype.prod_sum_type]
    have h_inr : ∏ w : V₂, (if (P₁.sum P₂).Adj (.inl u₁) (.inr w)
        then A (f (.inl u₁)) (f (.inr w)) else 1) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
    rw [h_inr, mul_one]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [Equiv.sumArrowEquivProdArrow]
  · refine Finset.prod_congr rfl fun w₁ _ ↦ ?_
    rw [Fintype.prod_sum_type]
    have h_inl : ∏ u : V₁, (if (P₁.sum P₂).Adj (.inr w₁) (.inl u)
        then A (f (.inr w₁)) (f (.inl u)) else 1) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
    rw [h_inl, one_mul]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [Equiv.sumArrowEquivProdArrow]

/-- Indexed disjoint union of a family of digraphs `D : ∀ a, Digraph (β a)` on the sigma type
`Σ a, β a`, with arcs only within individual fibers. -/
def sigmaDigraph {α : Type*} {β : α → Type*} (D : ∀ a, Digraph (β a)) : Digraph (Σ a, β a) where
  Adj x y := ∃ h : x.1 = y.1, (D y.1).Adj (h ▸ x.2) y.2

/-- Definitional unfolding of `sigmaDigraph`. -/
theorem sigmaDigraph_def {α : Type*} {β : α → Type*} (D : ∀ a, Digraph (β a)) :
    sigmaDigraph D = ⟨fun x y ↦ ∃ h : x.1 = y.1, (D y.1).Adj (h ▸ x.2) y.2⟩ := rfl

/-- Adjacency characterization in `sigmaDigraph D`. -/
@[simp, grind =]
theorem sigmaDigraph_adj {α : Type*} {β : α → Type*} (D : ∀ a, Digraph (β a)) (x y : Σ a, β a) :
    (sigmaDigraph D).Adj x y ↔ ∃ h : x.1 = y.1, (D y.1).Adj (h ▸ x.2) y.2 := .rfl

/-- Within a single fiber `a`, adjacency in `sigmaDigraph D` reduces to `(D a).Adj`. -/
theorem sigmaDigraph_adj_mk_mk {α : Type*} {β : α → Type*} (D : ∀ a, Digraph (β a))
    (a : α) (u v : β a) :
    (sigmaDigraph D).Adj ⟨a, u⟩ ⟨a, v⟩ ↔ (D a).Adj u v :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Homomorphism count from an indexed disjoint union `sigmaDigraph D` factors as the product of
the component homomorphism counts over all `a : α`. -/
theorem digraphHomCount_sigma {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (D : ∀ a, Digraph (β a)) (A : Matrix ι ι R) :
    digraphHomCount (sigmaDigraph D) A = ∏ a : α, digraphHomCount (D a) A := by
  classical
  simp_rw [digraphHomCount_eq_sum_ite]
  rw [Finset.prod_univ_sum]
  let e : ((Σ a, β a) → ι) ≃ ∀ a, β a → ι := Equiv.piCurry fun _ _ ↦ ι
  refine Fintype.sum_equiv e
    (fun f : (Σ a, β a) → ι ↦ ∏ x : Σ a, β a, ∏ y : Σ a, β a,
      if (sigmaDigraph D).Adj x y then A (f x) (f y) else 1)
    (fun g : ∀ a, β a → ι ↦ ∏ a : α, ∏ u : β a, ∏ v : β a,
      if (D a).Adj u v then A (g a u) (g a v) else 1) fun f ↦ ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Fintype.prod_sigma, Finset.prod_eq_single a]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [e, Sigma.curry]
  · intro b _ hba
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hab : a ≠ b := hba.symm
    simp [hab]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- For a functional digraph `P` whose arcs from each `u` go solely to `g u`, `digraphHomCount P A`
simplifies to `∑ f : V → ι, ∏ u : V, A (f u) (f (g u))`. -/
theorem digraphHomCount_of_functional {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    {P : Digraph V} {g : V → V} (hg : ∀ u v, P.Adj u v ↔ v = g u) (A : Matrix ι ι R) :
    digraphHomCount P A = ∑ f : V → ι, ∏ u : V, A (f u) (f (g u)) := by
  classical
  rw [digraphHomCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  simp [hg]

/-- For a functional digraph `P` whose arcs from each `u` go solely to `g u`, `digraphEmbCount P A`
simplifies to `∑ f : V ↪ ι, ∏ u : V, A (f u) (f (g u))`. -/
theorem digraphEmbCount_of_functional {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    {P : Digraph V} {g : V → V} (hg : ∀ u v, P.Adj u v ↔ v = g u) (A : Matrix ι ι R) :
    digraphEmbCount P A = ∑ f : V ↪ ι, ∏ u : V, A (f u) (f (g u)) := by
  classical
  rw [digraphEmbCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  simp [hg]

end DigraphCounts

/-! ### 2. Small Isomorphism-Class Carrier `DiMultigraph` -/

section DiMultigraph

/-- Vertex-relabeled adjacency-matrix equivalence on `Σ m : ℕ, Matrix (Fin m) (Fin m) ℕ`. -/
def diMultigraphSetoid : Setoid (Σ m : ℕ, Matrix (Fin m) (Fin m) ℕ) where
  r x y := ∃ h : x.1 = y.1, ∃ σ : Equiv.Perm (Fin x.1),
    ∀ i j : Fin x.1, x.2 i j = y.2 (Fin.cast h (σ i)) (Fin.cast h (σ j))
  iseqv := by
    refine ⟨fun ⟨_, _⟩ ↦ ⟨rfl, 1, fun _ _ ↦ rfl⟩, ?_, ?_⟩
    · rintro ⟨m₁, M₁⟩ ⟨m₂, M₂⟩ ⟨h, σ, hM⟩
      dsimp only at h σ hM ⊢; cases h
      exact ⟨rfl, σ.symm, fun i j ↦ by simpa using (hM (σ.symm i) (σ.symm j)).symm⟩
    · rintro ⟨m₁, M₁⟩ ⟨m₂, M₂⟩ ⟨m₃, M₃⟩ ⟨h₁₂, σ₁, hM₁⟩ ⟨h₂₃, σ₂, hM₂⟩
      dsimp only at h₁₂ σ₁ hM₁ h₂₃ σ₂ hM₂ ⊢; cases h₁₂; cases h₂₃
      exact ⟨rfl, σ₁.trans σ₂, fun i j ↦ (hM₁ i j).trans (hM₂ (σ₁ i) (σ₁ j))⟩

/-- Characterization of equivalence in `diMultigraphSetoid`. -/
theorem diMultigraphSetoid_iff (x y : Σ m : ℕ, Matrix (Fin m) (Fin m) ℕ) :
    diMultigraphSetoid x y ↔ ∃ h : x.1 = y.1, ∃ σ : Equiv.Perm (Fin x.1),
      ∀ i j : Fin x.1, x.2 i j = y.2 (Fin.cast h (σ i)) (Fin.cast h (σ j)) := .rfl

/-- Small type of isomorphism classes of finite directed multigraphs, defined as the quotient of
`Σ m : ℕ, Matrix (Fin m) (Fin m) ℕ` by vertex-relabeling equivalence. -/
def DiMultigraph : Type := Quotient diMultigraphSetoid

namespace DiMultigraph

/-- Type wrapper equipping `Fin m` with the `Fin (M i j)` arrow quiver of a multiplicity matrix
`M : Matrix (Fin m) (Fin m) ℕ`. -/
def MatrixQuiver {m : ℕ} (_ : Matrix (Fin m) (Fin m) ℕ) : Type := Fin m

/-- Finite vertex instance on `MatrixQuiver M`. -/
instance instFintypeMatrixQuiver {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    Fintype (MatrixQuiver M) := inferInstanceAs (Fintype (Fin m))

/-- Quiver structure on `MatrixQuiver M` with `Fin (M i j)` arrows from `i` to `j`. -/
instance instQuiverMatrixQuiver {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    Quiver (MatrixQuiver M) where
  Hom i j := Fin (M i j)

/-- Finite arrow-set instance on `MatrixQuiver M`. -/
instance instFintypeHomMatrixQuiver {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ)
    (i j : MatrixQuiver M) : Fintype (i ⟶ j) := inferInstanceAs (Fintype (Fin (M i j)))

/-- Constructs the isomorphism class of the directed multigraph with adjacency-multiplicity matrix
`M : Matrix (Fin m) (Fin m) ℕ`. -/
def ofMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) : DiMultigraph :=
  Quotient.mk diMultigraphSetoid ⟨m, M⟩

/-- Definitional unfolding of `DiMultigraph.ofMatrix`. -/
theorem ofMatrix_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    ofMatrix M = Quotient.mk diMultigraphSetoid ⟨m, M⟩ := rfl

/-- Two multiplicity matrices define the same `DiMultigraph` iff they have equal dimension and are
related by a permutation of `Fin m`. -/
theorem ofMatrix_eq_iff {m₁ m₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin m₁) ℕ)
    (M₂ : Matrix (Fin m₂) (Fin m₂) ℕ) :
    ofMatrix M₁ = ofMatrix M₂ ↔ ∃ h : m₁ = m₂, ∃ σ : Equiv.Perm (Fin m₁),
      ∀ i j : Fin m₁, M₁ i j = M₂ (Fin.cast h (σ i)) (Fin.cast h (σ j)) := Quotient.eq

/-- Constructs the `DiMultigraph` isomorphism class of a finite quiver on vertex type `V`. -/
noncomputable def ofQuiver (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    DiMultigraph :=
  let e := Fintype.equivFin V
  ofMatrix (Matrix.of fun i j : Fin (Fintype.card V) ↦ Fintype.card (e.symm i ⟶ e.symm j))

/-- Constructs the `DiMultigraph` isomorphism class of a finite digraph `P : Digraph V`. -/
noncomputable def ofDigraph {V : Type*} [Fintype V] (P : Digraph V) : DiMultigraph :=
  ofQuiver (DigraphQuiver P)

/-- Definitional unfolding of `DiMultigraph.ofDigraph` via `DigraphQuiver P`. -/
theorem ofDigraph_def {V : Type*} [Fintype V] (P : Digraph V) :
    ofDigraph P = ofQuiver (DigraphQuiver P) := rfl

/-- Two finite quivers have the same `DiMultigraph` isomorphism class if and only if there is a
vertex equivalence `e : V₁ ≃ V₂` and arrow equivalences `(u ⟶ v) ≃ (e u ⟶ e v)` for all `u, v`. -/
theorem ofQuiver_eq_iff (V₁ : Type*) [Fintype V₁] [Quiver V₁] [∀ u v : V₁, Fintype (u ⟶ v)]
    (V₂ : Type*) [Fintype V₂] [Quiver V₂] [∀ u v : V₂, Fintype (u ⟶ v)] :
    ofQuiver V₁ = ofQuiver V₂ ↔
      ∃ e : V₁ ≃ V₂, ∀ u v : V₁, Nonempty ((u ⟶ v) ≃ (e u ⟶ e v)) := by
  dsimp [ofQuiver]; rw [ofMatrix_eq_iff]
  set e₁ := Fintype.equivFin V₁; set e₂ := Fintype.equivFin V₂
  constructor
  · rintro ⟨hcard, σ, hM⟩
    let e : V₁ ≃ V₂ := e₁.trans ((σ.trans (Fin.castOrderIso hcard).toEquiv).trans e₂.symm)
    refine ⟨e, fun u v ↦ ⟨Fintype.equivOfCardEq ?_⟩⟩
    have hu : e₂.symm (Fin.cast hcard (σ (e₁ u))) = e u := rfl
    have hv : e₂.symm (Fin.cast hcard (σ (e₁ v))) = e v := rfl
    simpa [Matrix.of_apply, hu, hv] using hM (e₁ u) (e₁ v)
  · rintro ⟨e, he⟩
    have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e
    let σ : Equiv.Perm (Fin (Fintype.card V₁)) :=
      e₁.symm.trans (e.trans (e₂.trans (Fin.castOrderIso hcard.symm).toEquiv))
    refine ⟨hcard, σ, fun i j ↦ ?_⟩
    obtain ⟨hij⟩ := he (e₁.symm i) (e₁.symm j)
    have hi : e₂.symm (Fin.cast hcard (σ i)) = e (e₁.symm i) := by simp [σ]
    have hj : e₂.symm (Fin.cast hcard (σ j)) = e (e₁.symm j) := by simp [σ]
    simp only [Matrix.of_apply, hi, hj]; exact Fintype.card_congr hij

/-- `ofQuiver (MatrixQuiver M)` recovers `ofMatrix M`. -/
@[simp]
theorem ofQuiver_matrixQuiver {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    ofQuiver (MatrixQuiver M) = ofMatrix M := by
  dsimp [ofQuiver]; rw [ofMatrix_eq_iff]
  set e : Fin m ≃ Fin (Fintype.card (MatrixQuiver M)) := Fintype.equivFin (MatrixQuiver M)
  have hm : Fintype.card (MatrixQuiver M) = m := Fintype.card_fin m
  let σ : Equiv.Perm (Fin (Fintype.card (MatrixQuiver M))) :=
    e.symm.trans (Fin.castOrderIso hm.symm).toEquiv
  refine ⟨hm, σ, fun i j ↦ ?_⟩
  have hσ : ∀ k, Fin.cast hm (σ k) = e.symm k := fun k ↦ by simp [σ]
  rw [hσ i, hσ j, Matrix.of_apply]; exact Fintype.card_fin (M (e.symm i) (e.symm j))

/-- Number of vertices $|V(F)|$ of an isomorphism class `F : DiMultigraph`. -/
def vertexCard (F : DiMultigraph) : ℕ :=
  Quotient.liftOn F (fun x ↦ x.1) fun _ _ ⟨h, _, _⟩ ↦ h

/-- Vertex cardinality of `ofMatrix M` is `m`. -/
@[simp]
theorem vertexCard_ofMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    (ofMatrix M).vertexCard = m := rfl

/-- Vertex cardinality of `ofQuiver V` is `Fintype.card V`. -/
@[simp]
theorem vertexCard_ofQuiver (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    (ofQuiver V).vertexCard = Fintype.card V := rfl

/-- Vertex cardinality of `ofDigraph P` is `Fintype.card V`. -/
@[simp]
theorem vertexCard_ofDigraph {V : Type*} [Fintype V] (P : Digraph V) :
    (ofDigraph P).vertexCard = Fintype.card V := rfl

/-- Total number of directed edges (counting parallel edges and self-loops) of `F : DiMultigraph`.
-/
def edgeCard (F : DiMultigraph) : ℕ :=
  Quotient.liftOn F (fun x ↦ ∑ i : Fin x.1, ∑ j : Fin x.1, x.2 i j) <| by
    rintro ⟨m₁, M₁⟩ ⟨m₂, M₂⟩ ⟨h, σ, hM⟩
    dsimp only at h σ hM ⊢; cases h
    refine Fintype.sum_equiv σ (fun i ↦ ∑ j : Fin m₁, M₁ i j) (fun i ↦ ∑ j : Fin m₁, M₂ i j)
      fun i ↦ Fintype.sum_equiv σ (fun j ↦ M₁ i j) (fun j ↦ M₂ (σ i) j) fun j ↦ hM i j

/-- Edge cardinality of `ofMatrix M` is the sum of all entries of `M`. -/
@[simp]
theorem edgeCard_ofMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    (ofMatrix M).edgeCard = ∑ i : Fin m, ∑ j : Fin m, M i j := rfl

/-- Edge cardinality of `ofQuiver V` is the sum of arrow cardinalities over all pairs `(u, v)`. -/
@[simp]
theorem edgeCard_ofQuiver (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    (ofQuiver V).edgeCard = ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v) := by
  change ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
      Fintype.card ((Fintype.equivFin V).symm i ⟶ (Fintype.equivFin V).symm j) =
    ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v)
  set e := Fintype.equivFin V
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Weighted homomorphism count $\hom(F \to A)$ from an isomorphism class `F : DiMultigraph` into a
square matrix `A`. -/
noncomputable def homCount (F : DiMultigraph) {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A : Matrix ι ι R) : R :=
  Quotient.liftOn F (fun x ↦ quiverHomCount (MatrixQuiver x.2) A) <| by
    rintro ⟨m₁, M₁⟩ ⟨m₂, M₂⟩ ⟨h, σ, hM⟩
    dsimp only at h σ hM ⊢; cases h
    exact quiverHomCount_congr (V₁ := MatrixQuiver M₁) (V₂ := MatrixQuiver M₂) σ
      (fun i j ↦ finCongr (hM i j)) A

/-- Homomorphism count of `ofMatrix M` agrees with `quiverHomCount (MatrixQuiver M) A`. -/
@[simp]
theorem homCount_ofMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) {ι R : Type*} [Fintype ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    (ofMatrix M).homCount A = quiverHomCount (MatrixQuiver M) A := rfl

/-- Homomorphism count of `ofQuiver V` agrees with `quiverHomCount V A`. -/
@[simp]
theorem homCount_ofQuiver (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    (ofQuiver V).homCount A = quiverHomCount V A := by
  set e := Fintype.equivFin V
  exact quiverHomCount_congr
    (V₁ := MatrixQuiver (Matrix.of fun i j ↦ Fintype.card (e.symm i ⟶ e.symm j)))
    (V₂ := V) e.symm (fun i j ↦ (Fintype.equivFin (e.symm i ⟶ e.symm j)).symm) A

/-- Homomorphism count of `ofDigraph P` agrees with `digraphHomCount P A`. -/
@[simp]
theorem homCount_ofDigraph {V : Type*} [Fintype V] (P : Digraph V) {ι R : Type*} [Fintype ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    (ofDigraph P).homCount A = digraphHomCount P A :=
  homCount_ofQuiver (DigraphQuiver P) A

/-- Weighted embedding count $\mathrm{emb}(F \to A)$ from an isomorphism class `F : DiMultigraph`
into a square matrix `A`. -/
noncomputable def embCount (F : DiMultigraph) {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A : Matrix ι ι R) : R :=
  Quotient.liftOn F (fun x ↦ quiverEmbCount (MatrixQuiver x.2) A) <| by
    rintro ⟨m₁, M₁⟩ ⟨m₂, M₂⟩ ⟨h, σ, hM⟩
    dsimp only at h σ hM ⊢; cases h
    exact quiverEmbCount_congr (V₁ := MatrixQuiver M₁) (V₂ := MatrixQuiver M₂) σ
      (fun i j ↦ finCongr (hM i j)) A

/-- Embedding count of `ofMatrix M` agrees with `quiverEmbCount (MatrixQuiver M) A`. -/
@[simp]
theorem embCount_ofMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) {ι R : Type*} [Fintype ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    (ofMatrix M).embCount A = quiverEmbCount (MatrixQuiver M) A := rfl

/-- Embedding count of `ofQuiver V` agrees with `quiverEmbCount V A`. -/
@[simp]
theorem embCount_ofQuiver (V : Type*) [Fintype V] [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    (ofQuiver V).embCount A = quiverEmbCount V A := by
  set e := Fintype.equivFin V
  exact quiverEmbCount_congr
    (V₁ := MatrixQuiver (Matrix.of fun i j ↦ Fintype.card (e.symm i ⟶ e.symm j)))
    (V₂ := V) e.symm (fun i j ↦ (Fintype.equivFin (e.symm i ⟶ e.symm j)).symm) A

/-- Embedding count of `ofDigraph P` agrees with `digraphEmbCount P A`. -/
@[simp]
theorem embCount_ofDigraph {V : Type*} [Fintype V] (P : Digraph V) {ι R : Type*} [Fintype ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    (ofDigraph P).embCount A = digraphEmbCount P A :=
  embCount_ofQuiver (DigraphQuiver P) A

/-- Semiring homomorphisms commute with `DiMultigraph.homCount`. -/
@[simp]
theorem map_homCount (F : DiMultigraph) {ι R S G : Type*} [Fintype ι]
    [CommSemiring R] [CommSemiring S] [FunLike G R S] [RingHomClass G R S]
    (φ : G) (A : Matrix ι ι R) :
    φ (F.homCount A) = F.homCount (A.map φ) := by
  induction F using Quotient.inductionOn with
  | h x => exact map_quiverHomCount (MatrixQuiver x.2) φ A

/-- Semiring homomorphisms commute with `DiMultigraph.embCount`. -/
@[simp]
theorem map_embCount (F : DiMultigraph) {ι R S G : Type*} [Fintype ι]
    [CommSemiring R] [CommSemiring S] [FunLike G R S] [RingHomClass G R S]
    (φ : G) (A : Matrix ι ι R) :
    φ (F.embCount A) = F.embCount (A.map φ) := by
  induction F using Quotient.inductionOn with
  | h x => exact map_quiverEmbCount (MatrixQuiver x.2) φ A

/-- For single-vertex multigraphs (`F.vertexCard ≤ 1`), `embCount` and `homCount` coincide because
every vertex map from a subsingleton type is injective. -/
theorem embCount_eq_homCount_of_vertexCard_le_one {F : DiMultigraph} (hF : F.vertexCard ≤ 1)
    {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    F.embCount A = F.homCount A := by
  induction F using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨m, M⟩
    change m ≤ 1 at hF
    change quiverEmbCount (MatrixQuiver M) A = quiverHomCount (MatrixQuiver M) A
    have _ : Subsingleton (MatrixQuiver M) := by
      change Subsingleton (Fin m); exact Fin.subsingleton_iff_le_one.mpr hF
    rw [quiverEmbCount_def, quiverHomCount_def]
    let embEquiv : (MatrixQuiver M ↪ ι) ≃ (MatrixQuiver M → ι) :=
      { toFun := fun f ↦ f
        invFun := fun f ↦ ⟨f, injective_of_subsingleton f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv embEquiv _ _ fun _ ↦ rfl

end DiMultigraph

end DiMultigraph

/-! ### 3. Quotient Multigraphs $H / \rho$ and Homomorphism-Embedding Inversion -/

section QuotientQuiver

/-- Classical `Fintype` instance on `Setoid V` for any finite type `V`, constructed via the
injection of `Setoid V` into binary relations `V → V → Prop`. -/
noncomputable scoped instance instFintypeSetoidOfFintype (V : Type*) [Fintype V] :
    Fintype (Setoid V) := by
  classical
  have _ : Finite (Setoid V) :=
    Finite.of_injective (fun r : Setoid V ↦ (r : V → V → Prop))
      fun _ _ h ↦ Setoid.eq_iff_rel_eq.mpr h
  exact Fintype.ofFinite (Setoid V)

/-- Classical `Fintype` instance on non-discrete equivalence relations `{ρ : Setoid V // ρ ≠ ⊥}`.
-/
noncomputable scoped instance instFintypeNeBotSetoid (V : Type*) [Fintype V] :
    Fintype {ρ : Setoid V // ρ ≠ ⊥} := by
  classical exact Subtype.fintype (fun ρ : Setoid V ↦ ρ ≠ ⊥)

/-- The quotient multigraph $H / \rho$ of a quiver on `V` modulo an equivalence relation
`ρ : Setoid V`, identifying vertices within each `ρ`-block while retaining all emerging self-loops
and parallel arrows. -/
def QuotientQuiver (V : Type*) (ρ : Setoid V) : Type _ := Quotient ρ

/-- Projection from `V` onto `QuotientQuiver V ρ`. -/
def QuotientQuiver.mk {V : Type*} (ρ : Setoid V) (u : V) : QuotientQuiver V ρ :=
  Quotient.mk ρ u

/-- Classical `Fintype` instance on `QuotientQuiver V ρ` for `[Fintype V]`. -/
noncomputable instance instFintypeQuotientQuiver (V : Type*) [Fintype V] (ρ : Setoid V) :
    Fintype (QuotientQuiver V ρ) := by
  classical exact @Quotient.fintype V _ ρ (Classical.decRel ρ.r)

/-- Canonical `Quiver` structure on `QuotientQuiver V ρ` whose arrows from `B₁` to `B₂` are triples
`(u, v, e)` with `e : u ⟶ v` projecting to `B₁` and `B₂`. -/
instance instQuiverQuotientQuiver (V : Type*) [Quiver V] (ρ : Setoid V) :
    Quiver (QuotientQuiver V ρ) where
  Hom B₁ B₂ := { e : Σ u v : V, (u ⟶ v) // Quotient.mk ρ e.1 = B₁ ∧ Quotient.mk ρ e.2.1 = B₂ }

/-- Classical `Fintype` instance on arrow types `(B₁ ⟶ B₂)` in `QuotientQuiver V ρ`. -/
noncomputable instance instFintypeHomQuotientQuiver (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] (ρ : Setoid V) (B₁ B₂ : QuotientQuiver V ρ) :
    Fintype (B₁ ⟶ B₂) := by
  classical
  exact Fintype.ofFinite
    { e : Σ u v : V, (u ⟶ v) // Quotient.mk ρ e.1 = B₁ ∧ Quotient.mk ρ e.2.1 = B₂ }

private def sigmaHomQuotientQuiverEquiv (V : Type*) [Quiver V] (ρ : Setoid V) :
    (Σ B₁ B₂ : QuotientQuiver V ρ, (B₁ ⟶ B₂)) ≃ (Σ u v : V, (u ⟶ v)) where
  toFun x := x.2.2.1
  invFun e := ⟨QuotientQuiver.mk ρ e.1, QuotientQuiver.mk ρ e.2.1, ⟨e, rfl, rfl⟩⟩
  left_inv := by rintro ⟨_, _, ⟨_, rfl, rfl⟩⟩; rfl
  right_inv _ := rfl

private lemma prod_triple_quiver_eq_sigma {W R : Type*} [Fintype W] [Quiver W]
    [∀ u v : W, Fintype (u ⟶ v)] [CommSemiring R] (w : W → W → R) :
    (∏ u : W, ∏ v : W, ∏ _ : (u ⟶ v), w u v) =
      ∏ x : (Σ u v : W, (u ⟶ v)), w x.1 x.2.1 := by
  rw [Fintype.prod_sigma (fun x : Σ u v : W, (u ⟶ v) ↦ w x.1 x.2.1)]
  exact Finset.prod_congr rfl fun u _ ↦
    (Fintype.prod_sigma (fun y : Σ v : W, (u ⟶ v) ↦ w u y.1)).symm

private lemma prod_quotientQuiver_eq (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] (ρ : Setoid V) {ι R : Type*} [CommSemiring R]
    (A : Matrix ι ι R) (g : QuotientQuiver V ρ → ι) :
    (∏ B₁ : QuotientQuiver V ρ, ∏ B₂ : QuotientQuiver V ρ, ∏ _ : (B₁ ⟶ B₂), A (g B₁) (g B₂)) =
      ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v),
        A (g (QuotientQuiver.mk ρ u)) (g (QuotientQuiver.mk ρ v)) := by
  rw [prod_triple_quiver_eq_sigma (W := QuotientQuiver V ρ) (fun B₁ B₂ ↦ A (g B₁) (g B₂)),
    prod_triple_quiver_eq_sigma (W := V)
      (fun u v ↦ A (g (QuotientQuiver.mk ρ u)) (g (QuotientQuiver.mk ρ v)))]
  refine Fintype.prod_equiv (sigmaHomQuotientQuiverEquiv V ρ)
    (fun x ↦ A (g x.1) (g x.2.1))
    (fun e ↦ A (g (QuotientQuiver.mk ρ e.1)) (g (QuotientQuiver.mk ρ e.2.1))) fun x ↦ ?_
  rcases x with ⟨_, _, ⟨_, rfl, rfl⟩⟩; rfl

/-- Bijection between pairs `(ρ, g)` consisting of a partition `ρ : Setoid V` and an injective map
`g : QuotientQuiver V ρ ↪ ι` and arbitrary functions `V → ι`. -/
private noncomputable def sigmaSetoidEmbEquivFun (V ι : Type*) :
    (Σ ρ : Setoid V, (QuotientQuiver V ρ ↪ ι)) ≃ (V → ι) :=
  Equiv.ofBijective (fun x u ↦ x.2 (QuotientQuiver.mk x.1 u))
    ⟨by
      rintro ⟨ρ₁, g₁⟩ ⟨ρ₂, g₂⟩ hfg
      have hρ : ρ₁ = ρ₂ := by
        ext u v
        have hu : g₁ (QuotientQuiver.mk ρ₁ u) = g₂ (QuotientQuiver.mk ρ₂ u) := congr_fun hfg u
        have hv : g₁ (QuotientQuiver.mk ρ₁ v) = g₂ (QuotientQuiver.mk ρ₂ v) := congr_fun hfg v
        have h1 : ρ₁ u v ↔ g₁ (QuotientQuiver.mk ρ₁ u) = g₁ (QuotientQuiver.mk ρ₁ v) :=
          (Quotient.eq (r := ρ₁)).symm.trans g₁.injective.eq_iff.symm
        have h2 : ρ₂ u v ↔ g₂ (QuotientQuiver.mk ρ₂ u) = g₂ (QuotientQuiver.mk ρ₂ v) :=
          (Quotient.eq (r := ρ₂)).symm.trans g₂.injective.eq_iff.symm
        rw [h1, h2, hu, hv]
      subst hρ
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext q
      induction q using Quotient.inductionOn with
      | h u => exact congr_fun hfg u,
    fun f ↦ ⟨⟨Setoid.ker f, ⟨Setoid.kerLift f, Setoid.kerLift_injective f⟩⟩, rfl⟩⟩

/-- Partition expansion of homomorphism counts into quotient embedding counts:
`hom(H → A) = ∑_{ρ} emb(H / ρ → A)`. -/
theorem quiverHomCount_eq_sum_setoid_embCount (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverHomCount V A = ∑ ρ : Setoid V, quiverEmbCount (QuotientQuiver V ρ) A := by
  let w : ∀ ρ : Setoid V, (QuotientQuiver V ρ ↪ ι) → R := fun ρ g ↦
    ∏ B₁ : QuotientQuiver V ρ, ∏ B₂ : QuotientQuiver V ρ, ∏ _ : (B₁ ⟶ B₂), A (g B₁) (g B₂)
  have hrhs : (∑ ρ : Setoid V, quiverEmbCount (QuotientQuiver V ρ) A) =
      ∑ ρ : Setoid V, ∑ g : QuotientQuiver V ρ ↪ ι, w ρ g := rfl
  have hsigma :
      (∑ ρ : Setoid V, ∑ g : QuotientQuiver V ρ ↪ ι, w ρ g) =
        ∑ x : Σ ρ : Setoid V, (QuotientQuiver V ρ ↪ ι), w x.1 x.2 :=
    (@Fintype.sum_sigma (Setoid V) (fun ρ ↦ QuotientQuiver V ρ ↪ ι) R
      (instFintypeSetoidOfFintype V)
      (fun ρ ↦ @Function.Embedding.fintype (QuotientQuiver V ρ) ι
        (instFintypeQuotientQuiver V ρ) _) _ (fun x ↦ w x.1 x.2)).symm
  rw [quiverHomCount_def, hrhs, hsigma]
  refine (Fintype.sum_equiv (sigmaSetoidEmbEquivFun V ι)
    (fun x : Σ ρ : Setoid V, (QuotientQuiver V ρ ↪ ι) ↦ w x.1 x.2)
    (fun f : V → ι ↦ ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (f u) (f v)) fun x ↦ ?_).symm
  exact prod_quotientQuiver_eq V x.1 A x.2

private def homQuotientQuiverBotEquiv (V : Type*) [Quiver V] (u v : V) :
    (QuotientQuiver.mk (⊥ : Setoid V) u ⟶ QuotientQuiver.mk (⊥ : Setoid V) v) ≃ (u ⟶ v) where
  toFun x := Quiver.homOfEq x.1.2.2
    (Quotient.exact (s := (⊥ : Setoid V)) x.2.1)
    (Quotient.exact (s := (⊥ : Setoid V)) x.2.2)
  invFun e := ⟨⟨u, v, e⟩, rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨u', v', e⟩, hu, hv⟩
    have hu' : u' = u := Quotient.exact (s := (⊥ : Setoid V)) hu
    have hv' : v' = v := Quotient.exact (s := (⊥ : Setoid V)) hv
    cases hu'; cases hv'; rfl
  right_inv _ := rfl

/-- Taking the quotient of a finite quiver by the discrete equivalence relation `⊥ : Setoid V`
preserves its `DiMultigraph` isomorphism class: `H / ⊥ = H`. -/
@[simp]
theorem ofQuiver_quotientQuiver_bot (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    DiMultigraph.ofQuiver (QuotientQuiver V (⊥ : Setoid V)) = DiMultigraph.ofQuiver V := by
  symm
  rw [DiMultigraph.ofQuiver_eq_iff]
  let eBot : V ≃ QuotientQuiver V (⊥ : Setoid V) :=
    { toFun := QuotientQuiver.mk (⊥ : Setoid V)
      invFun := Quotient.lift id fun _ _ h ↦ h
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn with | h _ => rfl }
  exact ⟨eBot, fun u v ↦ ⟨(homQuotientQuiverBotEquiv V u v).symm⟩⟩

/-- Embedding count from `QuotientQuiver V ⊥` equals `quiverEmbCount V A`. -/
@[simp]
theorem quiverEmbCount_quotientQuiver_bot (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    quiverEmbCount (QuotientQuiver V (⊥ : Setoid V)) A = quiverEmbCount V A := by
  rw [← DiMultigraph.embCount_ofQuiver, ← DiMultigraph.embCount_ofQuiver V,
    ofQuiver_quotientQuiver_bot]

/-- For any non-discrete equivalence relation `ρ ≠ ⊥`, the quotient multigraph `QuotientQuiver V ρ`
has strictly fewer vertices than `V`. -/
theorem card_quotientQuiver_lt (V : Type*) [Fintype V] {ρ : Setoid V} (hρ : ρ ≠ ⊥) :
    Fintype.card (QuotientQuiver V ρ) < Fintype.card V := by
  refine Fintype.card_lt_of_surjective_not_injective (Quotient.mk ρ) Quotient.mk_surjective ?_
  intro hinj; apply hρ; ext u v; simp only [Setoid.bot_def]
  exact ⟨fun huv ↦ hinj (Quotient.sound huv), fun huv ↦ huv ▸ ρ.refl u⟩

/-- If `V` has at least one vertex, then every quotient `QuotientQuiver V ρ` also has at least one
vertex. -/
theorem one_le_card_quotientQuiver (V : Type*) [Fintype V] (ρ : Setoid V)
    (hV : 1 ≤ Fintype.card V) :
    1 ≤ Fintype.card (QuotientQuiver V ρ) :=
  Fintype.card_pos_iff.mpr ((Fintype.card_pos_iff.mp hV).map (Quotient.mk ρ))

/-- Over a commutative ring, the embedding count from a finite quiver equals its homomorphism count
minus the sum of embedding counts over all non-discrete quotients `ρ ≠ ⊥`. -/
theorem quiverEmbCount_eq_homCount_sub_sum_ne_bot (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R) :
    quiverEmbCount V A =
      quiverHomCount V A -
        ∑ ρ : {ρ : Setoid V // ρ ≠ ⊥}, quiverEmbCount (QuotientQuiver V ρ.1) A := by
  classical
  have hsum := quiverHomCount_eq_sum_setoid_embCount V A
  have hsplit :
      (∑ ρ : Setoid V, quiverEmbCount (QuotientQuiver V ρ) A) =
        quiverEmbCount (QuotientQuiver V (⊥ : Setoid V)) A +
          ∑ ρ ∈ Finset.univ.erase (⊥ : Setoid V), quiverEmbCount (QuotientQuiver V ρ) A := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊥ : Setoid V))]
  have herase :
      (∑ ρ ∈ Finset.univ.erase (⊥ : Setoid V), quiverEmbCount (QuotientQuiver V ρ) A) =
        ∑ ρ : {ρ : Setoid V // ρ ≠ ⊥}, quiverEmbCount (QuotientQuiver V ρ.1) A := by
    refine Finset.sum_bij (fun ρ hρ ↦ ⟨ρ, Finset.ne_of_mem_erase hρ⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun ρ _ ↦ ⟨ρ.1, Finset.mem_erase.mpr ⟨ρ.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, hsplit, quiverEmbCount_quotientQuiver_bot, herase]
  ring

private lemma exists_beta_lowerOrder_aux.{u, v} :
    ∀ n : ℕ, ∀ H : DiMultigraph, H.vertexCard = n →
      ∃ β : DiMultigraph →₀ ℤ,
        (∀ F ∈ β.support, F.vertexCard < H.vertexCard ∧ (1 ≤ H.vertexCard → 1 ≤ F.vertexCard)) ∧
        ∀ {ι : Type u} {R : Type v} [Fintype ι] [CommRing R] (A : Matrix ι ι R),
          H.embCount A = H.homCount A + β.sum (fun F c ↦ c • F.homCount A) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H hHn
    by_cases hn1 : n ≤ 1
    · refine ⟨0, by simp, fun A ↦ ?_⟩
      simp [DiMultigraph.embCount_eq_homCount_of_vertexCard_le_one (hHn ▸ hn1)]
    · push Not at hn1
      induction H using Quotient.inductionOn with
      | h x =>
        rcases x with ⟨k, M⟩
        change k = n at hHn; subst hHn
        classical
        let SType := {ρ : Setoid (DiMultigraph.MatrixQuiver M) // ρ ≠ ⊥}
        let qGraph : SType → DiMultigraph :=
          fun ρ ↦ DiMultigraph.ofQuiver (QuotientQuiver (DiMultigraph.MatrixQuiver M) ρ.1)
        have hcardM : Fintype.card (DiMultigraph.MatrixQuiver M) = k := Fintype.card_fin k
        have hlt : ∀ ρ : SType, (qGraph ρ).vertexCard < k := fun ρ ↦ by
          simpa [qGraph, hcardM] using card_quotientQuiver_lt (DiMultigraph.MatrixQuiver M) ρ.2
        have hpos : ∀ ρ : SType, 1 ≤ (qGraph ρ).vertexCard := fun ρ ↦ by
          have hk1 : 1 ≤ Fintype.card (DiMultigraph.MatrixQuiver M) := by omega
          simpa [qGraph] using one_le_card_quotientQuiver (DiMultigraph.MatrixQuiver M) ρ.1 hk1
        choose β_sub hβ_supp hβ_eq using fun (ρ : SType) ↦
          ih (qGraph ρ).vertexCard (hlt ρ) (qGraph ρ) rfl
        let γ : SType → (DiMultigraph →₀ ℤ) :=
          fun ρ ↦ -(Finsupp.single (qGraph ρ) (1 : ℤ) + β_sub ρ)
        let β : DiMultigraph →₀ ℤ := ∑ ρ : SType, γ ρ
        refine ⟨β, ?_, ?_⟩
        · intro F hF
          have hβne : (∑ ρ : SType, γ ρ F) ≠ 0 := by
            rw [← Finset.sum_apply']; exact Finsupp.mem_support_iff.mp hF
          obtain ⟨ρ, -, hγne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβne
          have hsum_ne : (Finsupp.single (qGraph ρ) (1 : ℤ) + β_sub ρ) F ≠ 0 := by
            intro hz; apply hγne
            change -((Finsupp.single (qGraph ρ) (1 : ℤ) + β_sub ρ) F) = 0
            rw [hz, neg_zero]
          rw [Finsupp.add_apply] at hsum_ne
          by_cases hFq : F = qGraph ρ
          · subst hFq; exact ⟨hlt ρ, fun _ ↦ hpos ρ⟩
          · have hsingle0 : Finsupp.single (qGraph ρ) (1 : ℤ) F = 0 :=
              Finsupp.single_eq_of_ne hFq
            rw [hsingle0, zero_add] at hsum_ne
            obtain ⟨hFlt, hF1⟩ := hβ_supp ρ F (Finsupp.mem_support_iff.mpr hsum_ne)
            exact ⟨lt_trans hFlt (hlt ρ), fun _ ↦ hF1 (hpos ρ)⟩
        · intro ι R _ _ A
          change (DiMultigraph.ofMatrix M).embCount A =
            (DiMultigraph.ofMatrix M).homCount A + β.sum (fun F c ↦ c • F.homCount A)
          rw [DiMultigraph.embCount_ofMatrix, DiMultigraph.homCount_ofMatrix,
            quiverEmbCount_eq_homCount_sub_sum_ne_bot]
          have hsum_eq :
              (∑ ρ : SType, quiverEmbCount (QuotientQuiver (DiMultigraph.MatrixQuiver M) ρ.1) A) =
                ∑ ρ : SType, (qGraph ρ).embCount A :=
            Finset.sum_congr rfl fun ρ _ ↦
              (DiMultigraph.embCount_ofQuiver
                (QuotientQuiver (DiMultigraph.MatrixQuiver M) ρ.1) A).symm
          let evalHom : (DiMultigraph →₀ ℤ) →+ R :=
            Finsupp.liftAddHom (fun F : DiMultigraph ↦
              { toFun := fun c : ℤ ↦ c • F.homCount A
                map_zero' := zero_smul ℤ _
                map_add' := fun a b ↦ add_smul a b _ })
          have heval_eq : ∀ μ : DiMultigraph →₀ ℤ,
              μ.sum (fun F c ↦ c • F.homCount A) = evalHom μ := fun _ ↦ rfl
          rw [hsum_eq, heval_eq β, map_sum evalHom]
          have hterm : ∀ ρ : SType, evalHom (γ ρ) = -((qGraph ρ).embCount A) := by
            intro ρ
            dsimp [γ]
            have hsingle_eval :
                evalHom (Finsupp.single (qGraph ρ) (1 : ℤ)) = (qGraph ρ).homCount A := by
              simp [evalHom]
            rw [map_neg, map_add, hsingle_eval, ← heval_eq (β_sub ρ), ← hβ_eq ρ A]
          simp_rw [hterm, Finset.sum_neg_distrib]
          ring

/-- **Homomorphism-embedding linear expansion on `DiMultigraph`**: every directed multigraph
isomorphism class `H` admits finitely supported integer coefficients `β : DiMultigraph →₀ ℤ`
supported strictly below `H.vertexCard` (and on nonempty graphs whenever `1 ≤ H.vertexCard`) such
that `emb(H → A) = hom(H → A) + ∑ F, β_F • hom(F → A)` universally over all finite index types `ι`
and commutative rings `R`. -/
theorem exists_embCount_eq_homCount_add_lowerOrder (H : DiMultigraph) :
    ∃ β : DiMultigraph →₀ ℤ,
      (∀ F ∈ β.support, F.vertexCard < H.vertexCard ∧ (1 ≤ H.vertexCard → 1 ≤ F.vertexCard)) ∧
      ∀ {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R),
        H.embCount A = H.homCount A + β.sum (fun F c ↦ c • F.homCount A) :=
  exists_beta_lowerOrder_aux H.vertexCard H rfl

/-- Finite-quiver specialization of `exists_embCount_eq_homCount_add_lowerOrder`: for any finite
quiver on `V`, there exist finitely supported integer coefficients `β : DiMultigraph →₀ ℤ` on
isomorphism classes with strictly fewer than `Fintype.card V` vertices such that
`quiverEmbCount V A = quiverHomCount V A + ∑ F, β_F • F.homCount A`. -/
theorem exists_quiverEmbCount_eq_quiverHomCount_add_lowerOrder (V : Type*) [Fintype V]
    [Quiver V] [∀ u v : V, Fintype (u ⟶ v)] :
    ∃ β : DiMultigraph →₀ ℤ,
      (∀ F ∈ β.support, F.vertexCard < Fintype.card V ∧ (1 ≤ Fintype.card V → 1 ≤ F.vertexCard)) ∧
      ∀ {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R),
        quiverEmbCount V A = quiverHomCount V A + β.sum (fun F c ↦ c • F.homCount A) := by
  obtain ⟨β, hsupp, heq⟩ :=
    exists_embCount_eq_homCount_add_lowerOrder (DiMultigraph.ofQuiver V)
  exact ⟨β, by simpa using hsupp, fun A ↦ by simpa using heq A⟩

end QuotientQuiver

/-! ### 4. Kronecker Blow-Up $A \otimes J_t$ and Polynomial Scaling of Homomorphism Counts -/

section KroneckerBlowup

/-- The $t \times t$ all-ones matrix $J_t$ over a type `R` equipped with `1`. -/
def allOnesMatrix (t : ℕ) (R : Type*) [One R] : Matrix (Fin t) (Fin t) R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (t : ℕ) (R : Type*) [One R] :
    allOnesMatrix t R = Matrix.of (fun _ _ ↦ 1) := rfl

/-- Every entry of `allOnesMatrix t R` equals `1`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (t : ℕ) (R : Type*) [One R] (a b : Fin t) :
    allOnesMatrix t R a b = 1 := rfl

/-- The Kronecker blow-up $A \otimes J_t$ of a matrix `A : Matrix ι ι R` with the $t \times t$
all-ones matrix, indexed by `ι × Fin t`. -/
def kroneckerBlowup {ι R : Type*} [Mul R] [One R] (t : ℕ) (A : Matrix ι ι R) :
    Matrix (ι × Fin t) (ι × Fin t) R :=
  Matrix.kroneckerMap (· * ·) A (allOnesMatrix t R)

/-- Definitional unfolding of `kroneckerBlowup`. -/
theorem kroneckerBlowup_def {ι R : Type*} [Mul R] [One R] (t : ℕ) (A : Matrix ι ι R) :
    kroneckerBlowup t A = Matrix.kroneckerMap (· * ·) A (allOnesMatrix t R) := rfl

/-- Entrywise evaluation of `kroneckerBlowup t A`: the entry at `(p, q)` depends only on
`(p.1, q.1)` and equals `A p.1 q.1`. -/
@[simp, grind =]
theorem kroneckerBlowup_apply {ι R : Type*} [MulOneClass R] (t : ℕ) (A : Matrix ι ι R)
    (p q : ι × Fin t) :
    kroneckerBlowup t A p q = A p.1 q.1 := by
  simp [kroneckerBlowup]

private def arrowProdEquiv (V ι : Type*) (t : ℕ) :
    (V → ι × Fin t) ≃ (V → ι) × (V → Fin t) where
  toFun g := (fun v ↦ (g v).1, fun v ↦ (g v).2)
  invFun p v := (p.1 v, p.2 v)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scaling of weighted quiver homomorphism counts under Kronecker blow-up with $J_t$:
$\hom(V \to A \otimes J_t) = t^{|V|} \hom(V \to A)$. -/
theorem quiverHomCount_kroneckerBlowup (V : Type*) [Fintype V] [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] {ι R : Type*} [Fintype ι] [CommSemiring R]
    (t : ℕ) (A : Matrix ι ι R) :
    quiverHomCount V (kroneckerBlowup t A) = (t : R) ^ Fintype.card V * quiverHomCount V A := by
  classical
  rw [quiverHomCount_def, quiverHomCount_def]
  have hsum :
      (∑ g : V → ι × Fin t, ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), kroneckerBlowup t A (g u) (g v)) =
        ∑ p : (V → ι) × (V → Fin t),
          ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (p.1 u) (p.1 v) := by
    refine Fintype.sum_equiv (arrowProdEquiv V ι t)
      (fun g : V → ι × Fin t ↦
        ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), kroneckerBlowup t A (g u) (g v))
      (fun p : (V → ι) × (V → Fin t) ↦
        ∏ u : V, ∏ v : V, ∏ _ : (u ⟶ v), A (p.1 u) (p.1 v)) fun g ↦ ?_
    refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦
      Finset.prod_congr rfl fun _ _ ↦ ?_
    simp [arrowProdEquiv]
  rw [hsum, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (V → Fin t) = t ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Finset.mul_sum]

/-- Scaling of `DiMultigraph.homCount` under Kronecker blow-up with $J_t$:
$\hom(F \to A \otimes J_t) = t^{|V(F)|} \hom(F \to A)$. -/
@[simp]
theorem DiMultigraph.homCount_kroneckerBlowup (F : DiMultigraph) {ι R : Type*} [Fintype ι]
    [CommSemiring R] (t : ℕ) (A : Matrix ι ι R) :
    F.homCount (kroneckerBlowup t A) = (t : R) ^ F.vertexCard * F.homCount A := by
  induction F using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨m, M⟩
    change quiverHomCount (DiMultigraph.MatrixQuiver M) (kroneckerBlowup t A) =
      (t : R) ^ m * quiverHomCount (DiMultigraph.MatrixQuiver M) A
    have hcard : Fintype.card (DiMultigraph.MatrixQuiver M) = m := Fintype.card_fin m
    rw [quiverHomCount_kroneckerBlowup (DiMultigraph.MatrixQuiver M) t A, hcard]

/-- Scaling of `digraphHomCount` under Kronecker blow-up with $J_t$:
$\hom(P \to A \otimes J_t) = t^{|V|} \hom(P \to A)$. -/
@[simp]
theorem digraphHomCount_kroneckerBlowup {V ι R : Type*} [Fintype V] [Fintype ι] [CommSemiring R]
    (P : Digraph V) (t : ℕ) (A : Matrix ι ι R) :
    digraphHomCount P (kroneckerBlowup t A) = (t : R) ^ Fintype.card V * digraphHomCount P A :=
  quiverHomCount_kroneckerBlowup (DigraphQuiver P) t A

end KroneckerBlowup

end Papers.arxiv_2204_10718
