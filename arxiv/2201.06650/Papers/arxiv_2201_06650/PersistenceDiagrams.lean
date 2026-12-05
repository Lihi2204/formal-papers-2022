module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06650.BirthDeathKernel

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Basic

/-!
# Persistence Diagrams, $\mathsf{Dgm}$, Functoriality, and Positivity

This module formalizes Subsection 5.2 of Gülen and McCleary, *Galois Connections in Persistent
Homology* (`arXiv:2201.06650`), under standard Lean axioms:

- **Persistence diagrams and the category $\mathsf{Dgm}$** (`main.tex:741–797`):
  `PersistenceDiagram`, diagonal equivalence `DiagEquiv`, `diagEquivSetoid`, `DiagramClass`,
  `DiagramCat` with `OrderHom` morphisms and `Category DiagramCat`, plus
  `erratum_diagramCat_nonmonotone_counterexample` documenting why non-monotone maps fail
  `ProdInterval` image well-typedness and category composition.
- **Main structural theorems** (`main.tex:754–829`): `diagOfModule` (Definition 5.5),
  `diagEquiv_birthDeath_kernel` (Proposition 5.6, ),
  `diagEquiv_freePresentations` (Corollary 5.7, ), `diagramFunctor`
  (Proposition 5.8, ), and positivity on finite and arbitrary linear
  orders (`positivity_finite_linearOrder`, `positivity_linearOrder`, Proposition 5.9,
  ).

## Main declarations

- `Papers.arxiv_2201_06650.PersistenceDiagram`,
  `Papers.arxiv_2201_06650.DiagEquiv`, `Papers.arxiv_2201_06650.DiagramClass`,
  `Papers.arxiv_2201_06650.DiagramCat`
- `Papers.arxiv_2201_06650.diagOfModule`,
  `Papers.arxiv_2201_06650.diagEquiv_birthDeath_kernel`,
  `Papers.arxiv_2201_06650.diagEquiv_freePresentations`
- `Papers.arxiv_2201_06650.diagramFunctor`
- `Papers.arxiv_2201_06650.positivity_finite_linearOrder`,
  `Papers.arxiv_2201_06650.positivity_linearOrder`

## Source correspondence

- `main.tex` (`arXiv:2201.06650`):
  - Subsection 5.2 (`main.tex:741–830`, , ,
    , , ): `DiagEquiv`,
    `DiagramClass`, `DiagramCat`, `diagOfModule`, `diagEquiv_birthDeath_kernel`,
    `diagEquiv_freePresentations`, `diagramFunctor`, `positivity_finite_linearOrder`,
    `positivity_linearOrder`.

## Formalization Notes

- `main.tex:750` states that a morphism $[w] \to [v]$ in $\mathsf{Dgm}$ is a "(not necessarily
  order-preserving) function $f : P \to Q$ such that there exist $w' \in [w]$ and $v' \in [v]$
  with $\bar f_\sharp w' = v'$". Without monotonicity of $f$, $\bar f(a, b) = (f(a), f(b))$ need
  not lie in $\bar Q$ and category composition fails (see
  `erratum_diagramCat_nonmonotone_counterexample`). `DiagramCat.Hom` requires `OrderHom`
  (`C.Poset →o D.Poset`), which suffices for Proposition 5.8 and all later sections.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### 1. Persistence Diagrams and the Category $\mathsf{Dgm}$ (Subsection 5.2) -/

section PersistenceDiagrams

/-- A persistence diagram on a poset $P$ (`main.tex:747`): a finitely supported function
$w : \bar P \to \mathbb{Z}$. -/
abbrev PersistenceDiagram (P : Type v) [PartialOrder P] : Type v :=
  ProdInterval P →₀ ℤ

/-- Diagonal equivalence relation on persistence diagrams (`main.tex:748`): two diagrams
$w_1, w_2 : \bar P \to_0 \mathbb{Z}$ are equivalent iff $w_1(I) = w_2(I)$ for all off-diagonal
intervals $I \in \bar P \setminus \Delta_P$. -/
def DiagEquiv {P : Type v} [PartialOrder P] (w₁ w₂ : PersistenceDiagram P) : Prop :=
  ∀ I : ProdInterval P, ¬ I.IsDiag → w₁ I = w₂ I

theorem diagEquiv_iff {P : Type v} [PartialOrder P] (w₁ w₂ : PersistenceDiagram P) :
    DiagEquiv w₁ w₂ ↔ ∀ I : ProdInterval P, ¬ I.IsDiag → w₁ I = w₂ I := by
  unfold DiagEquiv; rfl

theorem diagEquiv_iff_mem_support {P : Type v} [PartialOrder P] (w₁ w₂ : PersistenceDiagram P) :
    DiagEquiv w₁ w₂ ↔ ∀ I ∈ (w₁ - w₂).support, I.IsDiag := by
  rw [diagEquiv_iff]
  constructor
  · intro h I hI
    by_contra hnd
    have hsub := h I hnd
    have hmem := Finsupp.mem_support_iff.mp hI
    rw [Finsupp.sub_apply] at hmem
    exact hmem (sub_eq_zero.mpr hsub)
  · intro h I hnd
    by_contra hne
    have hmem : I ∈ (w₁ - w₂).support := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply]
      exact sub_ne_zero.mpr hne
    exact hnd (h I hmem)

namespace DiagEquiv

variable {P : Type v} [PartialOrder P]

@[refl]
theorem refl (w : PersistenceDiagram P) : DiagEquiv w w := fun _ _ ↦ rfl

@[symm]
theorem symm {w₁ w₂ : PersistenceDiagram P} (h : DiagEquiv w₁ w₂) : DiagEquiv w₂ w₁ :=
  fun I hI ↦ (h I hI).symm

@[trans]
theorem trans {w₁ w₂ w₃ : PersistenceDiagram P} (h₁ : DiagEquiv w₁ w₂) (h₂ : DiagEquiv w₂ w₃) :
    DiagEquiv w₁ w₃ :=
  fun I hI ↦ (h₁ I hI).trans (h₂ I hI)

theorem add {w₁ w₂ v₁ v₂ : PersistenceDiagram P} (hw : DiagEquiv w₁ w₂) (hv : DiagEquiv v₁ v₂) :
    DiagEquiv (w₁ + v₁) (w₂ + v₂) := fun I hI ↦ by
  simp only [Finsupp.add_apply, hw I hI, hv I hI]

theorem sub {w₁ w₂ v₁ v₂ : PersistenceDiagram P} (hw : DiagEquiv w₁ w₂) (hv : DiagEquiv v₁ v₂) :
    DiagEquiv (w₁ - v₁) (w₂ - v₂) := fun I hI ↦ by
  simp only [Finsupp.sub_apply, hw I hI, hv I hI]

theorem neg {w₁ w₂ : PersistenceDiagram P} (hw : DiagEquiv w₁ w₂) :
    DiagEquiv (-w₁) (-w₂) := fun I hI ↦ by
  simp only [Finsupp.neg_apply, hw I hI]

theorem pushforward_diag (ℓ : P →₀ ℤ) :
    DiagEquiv (pushforward ProdInterval.diag ℓ) 0 := by
  classical
  intro I hI
  rw [pushforward_apply, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  exfalso
  rw [Finset.mem_filter] at ha
  have hdiag : (ProdInterval.diag a).IsDiag := ProdInterval.isDiag_diag a
  rw [ha.2] at hdiag
  exact hI hdiag

theorem pushforward_map {Q : Type v} [PartialOrder Q] (f : P →o Q)
    {w₁ w₂ : PersistenceDiagram P} (h : DiagEquiv w₁ w₂) :
    DiagEquiv (pushforward (ProdInterval.map f) w₁) (pushforward (ProdInterval.map f) w₂) := by
  classical
  intro J hJ
  rw [pushforward_apply, pushforward_apply]
  have hsub :
      (∑ I ∈ w₁.support with ProdInterval.map f I = J, w₁ I) -
        (∑ I ∈ w₂.support with ProdInterval.map f I = J, w₂ I) = 0 := by
    let S := (w₁.support ∪ w₂.support).filter (fun I ↦ ProdInterval.map f I = J)
    have h1 : (∑ I ∈ w₁.support with ProdInterval.map f I = J, w₁ I) = ∑ I ∈ S, w₁ I :=
      Finset.sum_subset
        (Finset.filter_subset_filter _ Finset.subset_union_left)
        fun I hIS hIw ↦ by
          simp only [Finset.mem_filter] at hIS hIw
          exact Finsupp.notMem_support_iff.mp fun hw ↦ hIw ⟨hw, (Finset.mem_filter.mp hIS).2⟩
    have h2 : (∑ I ∈ w₂.support with ProdInterval.map f I = J, w₂ I) = ∑ I ∈ S, w₂ I :=
      Finset.sum_subset
        (Finset.filter_subset_filter _ Finset.subset_union_right)
        fun I hIS hIw ↦ by
          simp only [Finset.mem_filter] at hIS hIw
          exact Finsupp.notMem_support_iff.mp fun hw ↦ hIw ⟨hw, (Finset.mem_filter.mp hIS).2⟩
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun I hIS ↦ ?_
    have hmap : ProdInterval.map f I = J := (Finset.mem_filter.mp hIS).2
    have hnd : ¬ I.IsDiag := fun hd ↦ hJ (hmap ▸ ProdInterval.isDiag_map f hd)
    exact sub_eq_zero.mpr (h I hnd)
  exact sub_eq_zero.mp hsub

end DiagEquiv

/-- Setoid on `PersistenceDiagram P` induced by `DiagEquiv`. -/
def diagEquivSetoid (P : Type v) [PartialOrder P] : Setoid (PersistenceDiagram P) where
  r := DiagEquiv
  iseqv := ⟨DiagEquiv.refl, DiagEquiv.symm, DiagEquiv.trans⟩

@[simp]
theorem diagEquivSetoid_r {P : Type v} [PartialOrder P] (w₁ w₂ : PersistenceDiagram P) :
    (diagEquivSetoid P).r w₁ w₂ ↔ DiagEquiv w₁ w₂ := Iff.rfl

/-- Equivalence classes `[w]` of persistence diagrams on $P$ (`main.tex:749`). -/
abbrev DiagramClass (P : Type v) [PartialOrder P] : Type v :=
  Quotient (diagEquivSetoid P)

theorem diagramClass_mk_eq_iff {P : Type v} [PartialOrder P] (w₁ w₂ : PersistenceDiagram P) :
    (Quotient.mk (diagEquivSetoid P) w₁ : DiagramClass P) =
      Quotient.mk (diagEquivSetoid P) w₂ ↔ DiagEquiv w₁ w₂ :=
  Quotient.eq

/-- Objects of the category $\mathsf{Dgm}$ of persistence diagram equivalence classes
(`main.tex:751`): a poset $P$ equipped with an equivalence class `[w] : DiagramClass P`. -/
structure DiagramCat : Type (v + 1) where
  /-- Underlying indexing poset $P$. -/
  Poset : Type v
  /-- Partial order on `Poset`. -/
  [instPartialOrder : PartialOrder Poset]
  /-- Equivalence class `[w]` of persistence diagrams on $P$. -/
  diagClass : DiagramClass Poset

scoped[Papers.arxiv_2201_06650] attribute [instance] DiagramCat.instPartialOrder

namespace DiagramCat

/-- Construct a `DiagramCat` object from a persistence diagram $w : \bar P \to_0 \mathbb{Z}$. -/
@[expose]
def of {P : Type v} [PartialOrder P] (w : PersistenceDiagram P) : DiagramCat.{v} :=
  ⟨P, Quotient.mk (diagEquivSetoid P) w⟩

@[simp]
theorem of_poset {P : Type v} [PartialOrder P] (w : PersistenceDiagram P) :
    (of w).Poset = P := rfl

theorem of_diagClass {P : Type v} [PartialOrder P] (w : PersistenceDiagram P) :
    (of w).diagClass = Quotient.mk (diagEquivSetoid P) w := rfl

/-- A morphism in $\mathsf{Dgm}$ from `[w] : DiagramClass P` to `[v] : DiagramClass Q`
(`main.tex:750`, with monotonicity required so $\bar f : \bar P \to \bar Q$ is well-typed and
composition is associative): an order-preserving map $f : P \to_o Q$ admitting representatives
$w' \in [w]$ and $v' \in [v]$ with $\bar f_\sharp w' = v'$. -/
@[ext]
structure Hom (C D : DiagramCat.{v}) : Type v where
  /-- Order-preserving map $f : P \to_o Q$. -/
  toOrderHom : C.Poset →o D.Poset
  /-- Pushforward witness $\bar f_\sharp w' = v'$ for representatives $w' \in [w]$ and
  $v' \in [v]$. -/
  exists_pushforward :
    ∃ (w' : PersistenceDiagram C.Poset) (v' : PersistenceDiagram D.Poset),
      Quotient.mk (diagEquivSetoid C.Poset) w' = C.diagClass ∧
      Quotient.mk (diagEquivSetoid D.Poset) v' = D.diagClass ∧
      pushforward (ProdInterval.map toOrderHom) w' = v'

theorem exists_pushforward_iff_diagEquiv {C D : DiagramCat.{v}} (f : C.Poset →o D.Poset)
    {w : PersistenceDiagram C.Poset} {v : PersistenceDiagram D.Poset}
    (hw : Quotient.mk (diagEquivSetoid C.Poset) w = C.diagClass)
    (hv : Quotient.mk (diagEquivSetoid D.Poset) v = D.diagClass) :
    (∃ (w' : PersistenceDiagram C.Poset) (v' : PersistenceDiagram D.Poset),
        Quotient.mk (diagEquivSetoid C.Poset) w' = C.diagClass ∧
        Quotient.mk (diagEquivSetoid D.Poset) v' = D.diagClass ∧
        pushforward (ProdInterval.map f) w' = v') ↔
      DiagEquiv (pushforward (ProdInterval.map f) w) v := by
  constructor
  · rintro ⟨w', v', hw', hv', hpf⟩
    have hweq : DiagEquiv w w' := (diagramClass_mk_eq_iff w w').mp (hw.trans hw'.symm)
    have hveq : DiagEquiv v' v := (diagramClass_mk_eq_iff v' v).mp (hv'.trans hv.symm)
    exact (DiagEquiv.pushforward_map f hweq).trans (hpf.symm ▸ hveq)
  · intro h
    refine ⟨w, pushforward (ProdInterval.map f) w, hw, ?_, rfl⟩
    rw [← hv, diagramClass_mk_eq_iff]
    exact h

/-- Smart constructor for `DiagramCat.Hom` from `DiagEquiv` on chosen representatives. -/
@[expose] def Hom.ofDiagEquiv {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    {w : PersistenceDiagram P} {v : PersistenceDiagram Q} (f : P →o Q)
    (h : DiagEquiv (pushforward (ProdInterval.map f) w) v) :
    Hom (of w) (of v) where
  toOrderHom := f
  exists_pushforward :=
    (exists_pushforward_iff_diagEquiv (C := of w) (D := of v) f
      (of_diagClass w).symm (of_diagClass v).symm).mpr h

@[simp]
theorem Hom.ofDiagEquiv_toOrderHom {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    {w : PersistenceDiagram P} {v : PersistenceDiagram Q} (f : P →o Q)
    (h : DiagEquiv (pushforward (ProdInterval.map f) w) v) :
    (Hom.ofDiagEquiv f h).toOrderHom = f := by
  unfold Hom.ofDiagEquiv; rfl

/-- Identity morphism in $\mathsf{Dgm}$. -/
def Hom.id (C : DiagramCat.{v}) : Hom C C where
  toOrderHom := OrderHom.id
  exists_pushforward := by
    refine ⟨C.diagClass.out, C.diagClass.out, Quotient.out_eq _, Quotient.out_eq _, ?_⟩
    rw [ProdInterval.map_id]
    exact pushforward_id _

/-- Composition of morphisms in $\mathsf{Dgm}$. -/
def Hom.comp {B C D : DiagramCat.{v}} (φ : Hom B C) (ψ : Hom C D) : Hom B D where
  toOrderHom := ψ.toOrderHom.comp φ.toOrderHom
  exists_pushforward := by
    rcases φ.exists_pushforward with ⟨w', v', hw', hv', hpf₁⟩
    rcases ψ.exists_pushforward with ⟨v'', u'', hv'', hu'', hpf₂⟩
    have hv_eq : DiagEquiv v' v'' :=
      (diagramClass_mk_eq_iff v' v'').mp (hv'.trans hv''.symm)
    have hpf_comp : pushforward (ProdInterval.map (ψ.toOrderHom.comp φ.toOrderHom)) w' =
        pushforward (ProdInterval.map ψ.toOrderHom) v' := by
      rw [ProdInterval.map_comp, ← hpf₁]
      exact pushforward_comp (ProdInterval.map ψ.toOrderHom) (ProdInterval.map φ.toOrderHom) w'
    have hu_eq : DiagEquiv (pushforward (ProdInterval.map ψ.toOrderHom) v') u'' := by
      rw [← hpf₂]
      exact DiagEquiv.pushforward_map ψ.toOrderHom hv_eq
    refine ⟨w', pushforward (ProdInterval.map (ψ.toOrderHom.comp φ.toOrderHom)) w', hw', ?_, rfl⟩
    rw [← hu'', diagramClass_mk_eq_iff, hpf_comp]
    exact hu_eq

/-- Category instance on `DiagramCat` ($\mathsf{Dgm}$, `main.tex:751`). -/
instance instCategory : Category (DiagramCat.{v}) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp]
theorem id_toOrderHom (C : DiagramCat.{v}) :
    (𝟙 C : C ⟶ C).toOrderHom = OrderHom.id := by
  change (Hom.id C).toOrderHom = OrderHom.id; rfl

@[simp]
theorem comp_toOrderHom {B C D : DiagramCat.{v}} (φ : B ⟶ C) (ψ : C ⟶ D) :
    (φ ≫ ψ).toOrderHom = ψ.toOrderHom.comp φ.toOrderHom := by
  change (Hom.comp φ ψ).toOrderHom = ψ.toOrderHom.comp φ.toOrderHom; rfl

end DiagramCat

/-- Putative non-monotone morphism condition matching the literal wording of `main.tex:750`:
there exist $w' \in [w]$ and $v' \in [v]$ on whose support $f$ preserves $\le$ and pushes $w'$
forward to $v'$. -/
def NonMonotoneDiagMor {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (w : PersistenceDiagram P) (v : PersistenceDiagram Q) (f : P → Q) : Prop := by
  classical
  exact ∃ (w' : PersistenceDiagram P) (v' : PersistenceDiagram Q),
    DiagEquiv w' w ∧ DiagEquiv v' v ∧
      (∀ I ∈ w'.support, f I.fst ≤ f I.snd) ∧
      ∀ J : ProdInterval Q, v' J =
        ∑ I ∈ w'.support with (f I.fst = J.fst ∧ f I.snd = J.snd), w' I

/-- **Source erratum (`main.tex:750`)**: allowing non-monotone functions $f : P \to Q$ in
Definition 5.4 fails both well-typedness of $\bar f : \bar P \to \bar Q$ on off-diagonal support
and associativity/closure of composition in $\mathsf{Dgm}$:
1. For $f = \mathrm{not} : \mathrm{Bool} \to \mathrm{Bool}$ and the off-diagonal diagram
   $\delta_{(\mathrm{false}, \mathrm{true})}$, $(f(\mathrm{false}), f(\mathrm{true})) =
   (\mathrm{true}, \mathrm{false}) \notin \overline{\mathrm{Bool}}$.
2. Even when $f : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$ and $g : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$
   satisfy `NonMonotoneDiagMor` for $w = \delta_{(0,2)} - \delta_{(1,3)} \to 0 \to 0$ (because
   $f$ collapses $(0,2)$ and $(1,3)$ to $(0,1)$ with cancelling signs), $g \circ f$ reverses
   $(0,2)$ to $(1,0) \notin \overline{\mathrm{Fin}\,2}$, so `NonMonotoneDiagMor w 0 (g ∘ f)`
   fails. -/
theorem erratum_diagramCat_nonmonotone_counterexample :
    (∃ (I : ProdInterval Bool) (f : Bool → Bool), ¬ f I.fst ≤ f I.snd) ∧
    (∃ (P Q R : Type) (_ : PartialOrder P) (_ : PartialOrder Q) (_ : PartialOrder R)
        (w : PersistenceDiagram P) (v : PersistenceDiagram Q) (u : PersistenceDiagram R)
        (f : P → Q) (g : Q → R),
      NonMonotoneDiagMor w v f ∧ NonMonotoneDiagMor v u g ∧
        ¬ NonMonotoneDiagMor w u (g ∘ f)) := by
  classical
  refine ⟨⟨⟨false, true, Bool.false_le true⟩, Bool.not, by decide⟩, ?_⟩
  let P := Fin 4
  let Q := Fin 2
  let R := Fin 2
  let I02 : ProdInterval P := ⟨0, 2, by decide⟩
  let I13 : ProdInterval P := ⟨1, 3, by decide⟩
  let w : PersistenceDiagram P := Finsupp.single I02 1 - Finsupp.single I13 1
  let v : PersistenceDiagram Q := 0
  let u : PersistenceDiagram R := 0
  let f : P → Q := fun i ↦ if i.1 < 2 then 0 else 1
  let g : Q → R := fun j ↦ 1 - j
  refine ⟨P, Q, R, inferInstance, inferInstance, inferInstance, w, v, u, f, g, ?_, ?_, ?_⟩
  · refine ⟨w, 0, DiagEquiv.refl w, DiagEquiv.refl 0, ?_, ?_⟩
    · intro I hI
      have hsub := Finsupp.support_sub (f := Finsupp.single I02 (1 : ℤ)) (g := Finsupp.single I13 1)
      have hmem := hsub hI
      rw [Finset.mem_union, Finsupp.support_single _ one_ne_zero,
        Finsupp.support_single _ one_ne_zero, Finset.mem_singleton, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp [I02, I13, f]
    · intro J
      have hJ : ∑ I ∈ w.support with (f I.fst = J.fst ∧ f I.snd = J.snd), w I = 0 := by
        have hsub : w.support ⊆ {I02, I13} := by
          intro I hI
          have hmem := Finsupp.support_sub hI
          rw [Finset.mem_union, Finsupp.support_single _ one_ne_zero,
            Finsupp.support_single _ one_ne_zero] at hmem
          simpa using hmem
        have hne : I02 ≠ I13 := by
          intro h
          have hfst := congrArg ProdInterval.fst h
          simp [I02, I13] at hfst
        by_cases hJ01 : J.fst = 0 ∧ J.snd = 1
        · have hmem1 : I02 ∈ w.support := by
            rw [Finsupp.mem_support_iff]
            simp [w, hne]
          have hmem2 : I13 ∈ w.support := by
            rw [Finsupp.mem_support_iff]
            simp [w, hne.symm]
          have hset : (w.support.filter fun I ↦ f I.fst = J.fst ∧ f I.snd = J.snd) =
              {I02, I13} := by
            ext I
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hI, _⟩
              simpa using hsub hI
            · rintro (rfl | rfl)
              · exact ⟨hmem1, by simp [I02, f, hJ01.1, hJ01.2]⟩
              · exact ⟨hmem2, by simp [I13, f, hJ01.1, hJ01.2]⟩
          rw [hset, Finset.sum_pair hne]
          simp [w, hne, hne.symm]
        · refine Finset.sum_eq_zero fun I hI ↦ ?_
          rw [Finset.mem_filter] at hI
          have hI' := hsub hI.1
          rw [Finset.mem_insert, Finset.mem_singleton] at hI'
          exfalso
          rcases hI' with rfl | rfl
          · exact hJ01 ⟨by simpa [I02, f] using hI.2.1.symm, by simpa [I02, f] using hI.2.2.symm⟩
          · exact hJ01 ⟨by simpa [I13, f] using hI.2.1.symm, by simpa [I13, f] using hI.2.2.symm⟩
      rw [Finsupp.zero_apply]
      change (0 : ℤ) = _
      convert hJ.symm
  · refine ⟨0, 0, DiagEquiv.refl 0, DiagEquiv.refl 0, fun _ h ↦ ?_, fun _ ↦ ?_⟩
    · simp at h
    · change (0 : ℤ) = _
      simp
  · rintro ⟨w', _, hw', _, hmono, _⟩
    have hnd : ¬ I02.IsDiag := by
      intro h
      rw [ProdInterval.isDiag_iff] at h
      have hfst : (0 : P) = 2 := h
      exact absurd (congrArg Fin.val hfst) (by decide)
    have hne : I13 ≠ I02 := by
      intro h
      have hfst : (1 : P) = 0 := congrArg ProdInterval.fst h
      exact absurd (congrArg Fin.val hfst) (by decide)
    have hw'02 : w' I02 = 1 := by
      rw [hw' I02 hnd]
      simp [w, hne]
    have hmem : I02 ∈ w'.support := Finsupp.mem_support_iff.mpr (by omega)
    have hle := hmono I02 hmem
    simp [I02, f, g] at hle

end PersistenceDiagrams

/-! ### 2. Module Diagrams and Functoriality (Def 5.5, Prop 5.6, Cor 5.7, Prop 5.8) -/

section DiagramFunctor

variable {K : Type u} [Field K]

/-- **Definition 5.5**: the persistence diagram $\partial m_\varphi$
associated to a free presentation $\varphi : F \Rightarrow M$ of a persistence module $M$. -/
@[expose] noncomputable def diagOfModule {P : Type v} [PartialOrder P] {M : P ⥤ FGModuleCat.{u} K}
    (φ : FreePresentation M) : PersistenceDiagram P :=
  moebiusInv (birthDeathFun φ)

theorem diagOfModule_def {P : Type v} [PartialOrder P] {M : P ⥤ FGModuleCat.{u} K}
    (φ : FreePresentation M) : diagOfModule φ = moebiusInv (birthDeathFun φ) := by
  unfold diagOfModule; rfl

/-- **Proposition 5.6**: for any free presentation
$\varphi : F \Rightarrow M$ of a persistence module $M \in \mathsf{PMod}$, the persistence diagrams
$\partial m_\varphi$ and $\partial \ker_M$ are diagonally equivalent. -/
theorem diagEquiv_birthDeath_kernel (M : PersistenceModule.{u, v} K)
    (φ : FreePresentation M.functor) :
    DiagEquiv (moebiusInv (birthDeathFun φ)) (moebiusInv (kernelFun M.functor)) := by
  obtain ⟨wDiag, hmi, _⟩ := moebiusInv_birthDeathFun_eq_add_diag φ
  intro I hI
  rw [hmi, Finsupp.add_apply, DiagEquiv.pushforward_diag wDiag I hI, Finsupp.zero_apply, add_zero]

/-- **Corollary 5.7**: any two free presentations $\varphi, \psi$ of the same
persistence module $M \in \mathsf{PMod}$ induce equivalent persistence diagrams
$[\partial m_\varphi] = [\partial m_\psi]$. -/
theorem diagEquiv_freePresentations (M : PersistenceModule.{u, v} K)
    (φ ψ : FreePresentation M.functor) :
    DiagEquiv (moebiusInv (birthDeathFun φ)) (moebiusInv (birthDeathFun ψ)) :=
  (diagEquiv_birthDeath_kernel M φ).trans (diagEquiv_birthDeath_kernel M ψ).symm

theorem diagOfModule_class_eq (M : PersistenceModule.{u, v} K)
    (φ ψ : FreePresentation M.functor) :
    (Quotient.mk (diagEquivSetoid M.Poset) (diagOfModule φ) : DiagramClass M.Poset) =
      Quotient.mk (diagEquivSetoid M.Poset) (diagOfModule ψ) :=
  (diagramClass_mk_eq_iff _ _).mpr (diagEquiv_freePresentations M φ ψ)

/-- Birth-death function of a pulled-back free presentation `φ.pullback α` along a morphism
$\alpha : M \to N$ in $\mathsf{PMod}$ satisfies $m_{\varphi.\mathrm{pullback}\,\alpha} =
g^\sharp m_\varphi$, matching `main.tex:792–796`. -/
theorem birthDeathFun_pullback {M N : PersistenceModule.{u, v} K}
    (φ : FreePresentation M.functor) (α : M ⟶ N) :
    birthDeathFun (φ.pullback α) =
      pullback (ProdInterval.map ⟨α.rightAdj, α.gc.monotone_u⟩) (birthDeathFun φ) := by
  classical
  funext I
  rw [pullback_apply, birthDeathFun_def, birthDeathFun_def]
  congr 1
  obtain ⟨e, hhom⟩ := FreePresentation.pullback_hom_exists φ α
  have hfree : (φ.pullback α).free = α.gc.monotone_u.functor ⋙ φ.free :=
    FreePresentation.pullback_free φ α
  let eF : (φ.pullback α).free ≅ α.gc.monotone_u.functor ⋙ φ.free := eqToIso hfree
  let eqA := FGModuleCat.isoToLinearEquiv (eF.app I.fst)
  let eqB := FGModuleCat.isoToLinearEquiv (eF.app I.snd)
  let g : N.Poset →o M.Poset := ⟨α.rightAdj, α.gc.monotone_u⟩
  have hker :
      (LinearMap.ker (((φ.pullback α).hom.app I.snd).hom.hom)).map eqB.toLinearMap =
        LinearMap.ker ((φ.hom.app (g I.snd)).hom.hom) := by
    have hcomp :
        (((φ.pullback α).hom.app I.snd).hom.hom) =
          ((FGModuleCat.isoToLinearEquiv (e.app I.snd)).toLinearMap).comp
            ((φ.hom.app (g I.snd)).hom.hom.comp eqB.toLinearMap) := by
      apply LinearMap.ext
      intro x
      have hnatApp : (φ.pullback α).hom.app I.snd =
          eF.hom.app I.snd ≫ φ.hom.app (g I.snd) ≫ e.hom.app I.snd := by
        exact congrArg (fun nt : (φ.pullback α).free ⟶ N.functor ↦ nt.app I.snd) hhom
      exact congrArg (fun m : (φ.pullback α).free.obj I.snd ⟶ N.functor.obj I.snd ↦
        m.hom.hom x) hnatApp
    have hker1 :
        LinearMap.ker (((φ.pullback α).hom.app I.snd).hom.hom) =
          (LinearMap.ker ((φ.hom.app (g I.snd)).hom.hom)).comap eqB.toLinearMap := by
      rw [hcomp, ← LinearMap.ker_comp, LinearEquiv.ker_comp, LinearMap.ker_comp]
    rw [hker1, Submodule.map_comap_eq_of_surjective eqB.surjective]
  let J : ProdInterval M.Poset := ⟨g I.fst, g I.snd, α.gc.monotone_u I.fst_le_snd⟩
  have hJ_eq : ProdInterval.map g I = J := by
    apply ProdInterval.ext
    · exact ProdInterval.map_fst g I
    · exact ProdInterval.map_snd g I
  rw [hJ_eq]
  have hrange :
      (LinearMap.range (((φ.pullback α).free.map (homOfLE I.fst_le_snd)).hom.hom)).map
          eqB.toLinearMap =
        LinearMap.range ((φ.free.map (homOfLE J.fst_le_snd)).hom.hom) := by
    rw [← LinearMap.range_comp]
    have hnat : (φ.pullback α).free.map (homOfLE I.fst_le_snd) ≫ eF.hom.app I.snd =
        eF.hom.app I.fst ≫ φ.free.map (homOfLE J.fst_le_snd) := by
      have hnat0 := eF.hom.naturality (homOfLE I.fst_le_snd)
      have hle : α.gc.monotone_u.functor.map (homOfLE I.fst_le_snd) =
          homOfLE J.fst_le_snd := Subsingleton.elim _ _
      change (φ.pullback α).free.map (homOfLE I.fst_le_snd) ≫ eF.hom.app I.snd =
          eF.hom.app I.fst ≫
            φ.free.map (α.gc.monotone_u.functor.map (homOfLE I.fst_le_snd)) at hnat0
      rwa [hle] at hnat0
    have hcomp : eqB.toLinearMap.comp
          (((φ.pullback α).free.map (homOfLE I.fst_le_snd)).hom.hom) =
        ((φ.free.map (homOfLE J.fst_le_snd)).hom.hom).comp eqA.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact congrArg (fun m : (φ.pullback α).free.obj I.fst ⟶ φ.free.obj (g I.snd) ↦
        m.hom.hom x) hnat
    rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eqA.surjective)]
  have hSub :
      (birthDeathSubmodule (φ.pullback α) I).map eqB.toLinearMap =
        birthDeathSubmodule φ J := by
    rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker,
      Submodule.map_inf _ eqB.injective, hrange, hker]
  rw [← hSub]
  exact (LinearEquiv.finrank_map_eq eqB _).symm

private theorem moebiusInv_kernelFun_pullback_eq_pushforward {M N : PersistenceModule.{u, v} K}
    (α : M ⟶ N) :
    pushforward (ProdInterval.map ⟨α.leftAdj, α.gc.monotone_l⟩) (moebiusInv (kernelFun M.functor)) =
      moebiusInv (kernelFun N.functor) := by
  obtain ⟨e⟩ := α.iso_exists
  have hpull : kernelFun N.functor =
      pullback (ProdInterval.map ⟨α.rightAdj, α.gc.monotone_u⟩) (kernelFun M.functor) := by
    funext J
    rw [pullback_apply, ← kernelFun_comp_monotone ⟨α.rightAdj, α.gc.monotone_u⟩ M.functor J]
    exact (kernelFun_eq_of_natIso e J).symm
  rw [hpull]
  exact (moebiusInv_pullback_constructible (ProdInterval.galoisConnection α.gc)
    (isConstructibleFun_kernelFun M)).symm

/-- **Proposition 5.8**: the functor
$\mathsf{PMod} \to \mathsf{Dgm}$ taking a persistence module $M$ to its persistence diagram
class $[\partial m_\varphi] = [\partial \ker_M]$. -/
@[expose] noncomputable def diagramFunctor : PersistenceModule.{u, v} K ⥤ DiagramCat.{v} where
  obj M := DiagramCat.of (moebiusInv (kernelFun M.functor))
  map {M N} α :=
    DiagramCat.Hom.ofDiagEquiv ⟨α.leftAdj, α.gc.monotone_l⟩ <| by
      rw [moebiusInv_kernelFun_pullback_eq_pushforward α]
  map_id M := by
    apply DiagramCat.Hom.ext
    ext x
    simp
    rfl
  map_comp {L M N} α β := by
    apply DiagramCat.Hom.ext
    ext x
    simp
    rfl

@[simp]
theorem diagramFunctor_obj_poset (M : PersistenceModule.{u, v} K) :
    (diagramFunctor.obj M).Poset = M.Poset := rfl

@[simp]
theorem diagramFunctor_obj_diagClass (M : PersistenceModule.{u, v} K) :
    (diagramFunctor.obj M).diagClass =
      Quotient.mk (diagEquivSetoid M.Poset) (moebiusInv (kernelFun M.functor)) := rfl

@[simp]
theorem diagramFunctor_map_toOrderHom {M N : PersistenceModule.{u, v} K} (α : M ⟶ N) :
    (diagramFunctor.map α).toOrderHom = ⟨α.leftAdj, α.gc.monotone_l⟩ := rfl

theorem diagramFunctor_obj_eq_of_freePresentation (M : PersistenceModule.{u, v} K)
    (φ : FreePresentation M.functor) :
    diagramFunctor.obj M = DiagramCat.of (moebiusInv (birthDeathFun φ)) := by
  change DiagramCat.of (moebiusInv (kernelFun M.functor)) =
    DiagramCat.of (moebiusInv (birthDeathFun φ))
  unfold DiagramCat.of
  congr 1
  exact (diagramClass_mk_eq_iff _ _).mpr (diagEquiv_birthDeath_kernel M φ).symm

theorem diagramFunctor_obj_diagClass_eq_of_freePresentation (M : PersistenceModule.{u, v} K)
    (φ : FreePresentation M.functor) :
    (diagramFunctor.obj M).diagClass =
      Quotient.mk (diagEquivSetoid M.Poset) (moebiusInv (birthDeathFun φ)) :=
  (diagramClass_mk_eq_iff _ _).mpr (diagEquiv_birthDeath_kernel M φ).symm

theorem diagramFunctor_map_birthDeath {M N : PersistenceModule.{u, v} K}
    (φ : FreePresentation M.functor) (α : M ⟶ N) :
    pushforward (ProdInterval.map ⟨α.leftAdj, α.gc.monotone_l⟩) (moebiusInv (birthDeathFun φ)) =
      moebiusInv (birthDeathFun (φ.pullback α)) := by
  rw [birthDeathFun_pullback φ α]
  exact (moebiusInv_pullback_eq_pushforward_of_isMoebiusInversion
    (ProdInterval.galoisConnection α.gc) (isMoebiusInversion_birthDeathFun M φ)).symm

end DiagramFunctor

/-! ### 3. Positivity on Totally Ordered Sets (Proposition 5.9) -/

section Positivity

variable {K : Type u} [Field K]

private def predWB {n : ℕ} (i : Fin n) : WithBot (Fin n) :=
  match i with
  | ⟨0, _⟩ => ⊥
  | ⟨k + 1, hk⟩ => ↑(⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n)

private theorem predWB_zero {n : ℕ} (h : 0 < n) :
    predWB (⟨0, h⟩ : Fin n) = ⊥ := rfl

private theorem predWB_succ {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    predWB (⟨k + 1, hk⟩ : Fin n) = ↑(⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) := rfl

private theorem sum_filter_le_telescope {n : ℕ} (f : WithBot (Fin n) → ℤ) (hf : f ⊥ = 0)
    (k : Fin n) :
    (∑ i : Fin n with i ≤ k, (f (i : WithBot (Fin n)) - f (predWB i))) =
      f (k : WithBot (Fin n)) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    have hset : (Finset.univ.filter fun i : Fin n ↦ i ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]
    change f ↑(⟨0, hm⟩ : Fin n) - f (predWB ⟨0, hm⟩) = f ↑(⟨0, hm⟩ : Fin n)
    rw [predWB_zero hm, hf, sub_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hset : (Finset.univ.filter fun i : Fin n ↦ i ≤ ⟨m + 1, hm⟩) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter fun i : Fin n ↦ i ≤ ⟨m, hm'⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff]
      omega
    have hnot : (⟨m + 1, hm⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨m, hm'⟩) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih hm', predWB_succ]
    ring

private theorem birthDeathFun_mono_fst {P : Type v} [PartialOrder P]
    {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) {a a' b : P}
    (ha : a ≤ a') (hab : a' ≤ b) :
    birthDeathFun φ ⟨a, b, ha.trans hab⟩ ≤ birthDeathFun φ ⟨a', b, hab⟩ := by
  rw [birthDeathFun_def, birthDeathFun_def]
  apply Int.ofNat_le.mpr
  apply Submodule.finrank_mono
  rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
  refine inf_le_inf_right _ ?_
  have hcomp : homOfLE ha ≫ homOfLE hab = homOfLE (ha.trans hab) := Subsingleton.elim _ _
  have hmap : (φ.free.map (homOfLE (ha.trans hab))).hom.hom =
      (φ.free.map (homOfLE hab)).hom.hom.comp (φ.free.map (homOfLE ha)).hom.hom := by
    rw [← hcomp, φ.free.map_comp]
    rfl
  rw [hmap]
  exact LinearMap.range_comp_le_range _ _

private theorem birthDeathFun_mono_snd {P : Type v} [PartialOrder P]
    {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) {a b b' : P}
    (ha : a ≤ b) (hb : b ≤ b') :
    birthDeathFun φ ⟨a, b, ha⟩ ≤ birthDeathFun φ ⟨a, b', ha.trans hb⟩ := by
  rw [birthDeathFun_def, birthDeathFun_def]
  apply Int.ofNat_le.mpr
  let h : (φ.free.obj b : Type u) →ₗ[K] (φ.free.obj b' : Type u) :=
    (φ.free.map (homOfLE hb)).hom.hom
  have hinj : Function.Injective h := φ.free_map_injective hb
  have heq_fr :
      Module.finrank K (birthDeathSubmodule φ ⟨a, b, ha⟩) =
        Module.finrank K (Submodule.map h (birthDeathSubmodule φ ⟨a, b, ha⟩)) :=
    LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective h hinj (birthDeathSubmodule φ ⟨a, b, ha⟩))
  rw [heq_fr]
  apply Submodule.finrank_mono
  rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
  refine le_inf ?_ ?_
  · refine le_trans (Submodule.map_mono inf_le_left) ?_
    have hcomp : homOfLE ha ≫ homOfLE hb = homOfLE (ha.trans hb) := Subsingleton.elim _ _
    have hmap : h.comp (φ.free.map (homOfLE ha)).hom.hom =
        (φ.free.map (homOfLE (ha.trans hb))).hom.hom := by
      rw [← hcomp, φ.free.map_comp]
      rfl
    rw [← LinearMap.range_comp, hmap]
  · refine le_trans (Submodule.map_mono inf_le_right) ?_
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker] at hx ⊢
    have hnat := congrArg (fun m : φ.free.obj b ⟶ M.obj b' ↦ m.hom.hom x)
      (φ.hom.naturality (homOfLE hb))
    change (φ.hom.app b').hom.hom (h x) =
      (M.map (homOfLE hb)).hom.hom ((φ.hom.app b).hom.hom x) at hnat
    rw [hnat, hx, map_zero]

private theorem birthDeathFun_square_ineq {P : Type v} [PartialOrder P]
    {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) {a a' b b' : P}
    (haa' : a ≤ a') (ha'b : a' ≤ b) (hbb' : b ≤ b') :
    birthDeathFun φ ⟨a, b', haa'.trans (ha'b.trans hbb')⟩ + birthDeathFun φ ⟨a', b, ha'b⟩ ≤
      birthDeathFun φ ⟨a', b', ha'b.trans hbb'⟩ + birthDeathFun φ ⟨a, b, haa'.trans ha'b⟩ := by
  let h : (φ.free.obj b : Type u) →ₗ[K] (φ.free.obj b' : Type u) :=
    (φ.free.map (homOfLE hbb')).hom.hom
  have hinj : Function.Injective h := φ.free_map_injective hbb'
  let S_ab' := birthDeathSubmodule φ ⟨a, b', haa'.trans (ha'b.trans hbb')⟩
  let S_a'b' := birthDeathSubmodule φ ⟨a', b', ha'b.trans hbb'⟩
  let S_a'b := birthDeathSubmodule φ ⟨a', b, ha'b⟩
  let S_ab := birthDeathSubmodule φ ⟨a, b, haa'.trans ha'b⟩
  let A : Submodule K (φ.free.obj b') := S_ab'
  let B : Submodule K (φ.free.obj b') := S_a'b.map h
  have hA : A ≤ S_a'b' := by
    change S_ab' ≤ S_a'b'
    dsimp only [S_ab', S_a'b']
    rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
    refine inf_le_inf_right _ ?_
    have hcomp : homOfLE haa' ≫ homOfLE (ha'b.trans hbb') =
        homOfLE (haa'.trans (ha'b.trans hbb')) := Subsingleton.elim _ _
    have hmap : (φ.free.map (homOfLE (haa'.trans (ha'b.trans hbb')))).hom.hom =
        (φ.free.map (homOfLE (ha'b.trans hbb'))).hom.hom.comp
          (φ.free.map (homOfLE haa')).hom.hom := by
      rw [← hcomp, φ.free.map_comp]
      rfl
    rw [hmap]
    exact LinearMap.range_comp_le_range _ _
  have hB : B ≤ S_a'b' := by
    change S_a'b.map h ≤ S_a'b'
    dsimp only [S_a'b, S_a'b']
    rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
    refine le_inf ?_ ?_
    · refine le_trans (Submodule.map_mono inf_le_left) ?_
      have hcomp : homOfLE ha'b ≫ homOfLE hbb' = homOfLE (ha'b.trans hbb') :=
        Subsingleton.elim _ _
      have hmap : h.comp (φ.free.map (homOfLE ha'b)).hom.hom =
          (φ.free.map (homOfLE (ha'b.trans hbb'))).hom.hom := by
        rw [← hcomp, φ.free.map_comp]
        rfl
      rw [← LinearMap.range_comp, hmap]
    · refine le_trans (Submodule.map_mono inf_le_right) ?_
      intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker] at hx ⊢
      have hnat := congrArg (fun m : φ.free.obj b ⟶ M.obj b' ↦ m.hom.hom x)
        (φ.hom.naturality (homOfLE hbb'))
      change (φ.hom.app b').hom.hom (h x) =
        (M.map (homOfLE hbb')).hom.hom ((φ.hom.app b).hom.hom x) at hnat
      rw [hnat, hx, map_zero]
  have hSub_ab : S_ab ≤ S_a'b := by
    dsimp only [S_ab, S_a'b]
    rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
    refine inf_le_inf_right _ ?_
    have hcomp : homOfLE haa' ≫ homOfLE ha'b = homOfLE (haa'.trans ha'b) := Subsingleton.elim _ _
    have hmap : (φ.free.map (homOfLE (haa'.trans ha'b))).hom.hom =
        (φ.free.map (homOfLE ha'b)).hom.hom.comp (φ.free.map (homOfLE haa')).hom.hom := by
      rw [← hcomp, φ.free.map_comp]
      rfl
    rw [hmap]
    exact LinearMap.range_comp_le_range _ _
  have hSub_ab' : S_ab.map h ≤ S_ab' := by
    dsimp only [S_ab, S_ab']
    rw [birthDeathSubmodule_eq_range_inf_ker, birthDeathSubmodule_eq_range_inf_ker]
    refine le_inf ?_ ?_
    · refine le_trans (Submodule.map_mono inf_le_left) ?_
      have hcomp : homOfLE (haa'.trans ha'b) ≫ homOfLE hbb' =
          homOfLE (haa'.trans (ha'b.trans hbb')) := Subsingleton.elim _ _
      have hmap : h.comp (φ.free.map (homOfLE (haa'.trans ha'b))).hom.hom =
          (φ.free.map (homOfLE (haa'.trans (ha'b.trans hbb')))).hom.hom := by
        rw [← hcomp, φ.free.map_comp]
        rfl
      rw [← LinearMap.range_comp, hmap]
    · refine le_trans (Submodule.map_mono inf_le_right) ?_
      intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker] at hx ⊢
      have hnat := congrArg (fun m : φ.free.obj b ⟶ M.obj b' ↦ m.hom.hom x)
        (φ.hom.naturality (homOfLE hbb'))
      change (φ.hom.app b').hom.hom (h x) =
        (M.map (homOfLE hbb')).hom.hom ((φ.hom.app b).hom.hom x) at hnat
      rw [hnat, hx, map_zero]
  have hAB_inf : A ⊓ B = S_ab.map h := by
    apply le_antisymm
    · intro y ⟨hyA, hyB⟩
      rcases Submodule.mem_map.mp hyB with ⟨x, hxB, rfl⟩
      change h x ∈ S_ab' at hyA
      dsimp only [S_ab'] at hyA
      rw [mem_birthDeathSubmodule_iff] at hyA
      rcases LinearMap.mem_range.mp hyA.1 with ⟨z, hz⟩
      have hcomp : homOfLE (haa'.trans ha'b) ≫ homOfLE hbb' =
          homOfLE (haa'.trans (ha'b.trans hbb')) := Subsingleton.elim _ _
      have hmap : h.comp (φ.free.map (homOfLE (haa'.trans ha'b))).hom.hom =
          (φ.free.map (homOfLE (haa'.trans (ha'b.trans hbb')))).hom.hom := by
        rw [← hcomp, φ.free.map_comp]
        rfl
      rw [← hmap] at hz
      have hxz : (φ.free.map (homOfLE (haa'.trans ha'b))).hom.hom z = x := hinj hz
      refine Submodule.mem_map.mpr ⟨x, ?_, rfl⟩
      change x ∈ S_ab
      dsimp only [S_ab]
      rw [mem_birthDeathSubmodule_iff]
      refine ⟨⟨z, hxz⟩, ?_⟩
      exact LinearMap.mem_ker.mp ((mem_birthDeathSubmodule_iff φ ⟨a', b, ha'b⟩ x).mp hxB).2
    · exact le_inf hSub_ab' (Submodule.map_mono hSub_ab)
  have : FiniteDimensional K A := FiniteDimensional.of_injective A.subtype Subtype.val_injective
  have : FiniteDimensional K B := FiniteDimensional.of_injective B.subtype Subtype.val_injective
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup : Module.finrank K (A ⊔ B : Submodule K (φ.free.obj b')) ≤
      Module.finrank K S_a'b' :=
    Submodule.finrank_mono (sup_le hA hB)
  have hfinB : Module.finrank K B = Module.finrank K S_a'b :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective h hinj S_a'b)).symm
  have hfinInf : Module.finrank K (A ⊓ B : Submodule K (φ.free.obj b')) =
      Module.finrank K S_ab := by
    rw [hAB_inf]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective h hinj S_ab)).symm
  have hnat : Module.finrank K S_ab' + Module.finrank K S_a'b ≤
      Module.finrank K S_a'b' + Module.finrank K S_ab := by
    dsimp only [A] at hmod
    linarith [hmod, hsup, hfinB, hfinInf]
  rw [birthDeathFun_def, birthDeathFun_def, birthDeathFun_def, birthDeathFun_def]
  exact Int.ofNat_le.mpr hnat

/-- **Proposition 5.9 (finite case, )**: if $P$ is a finite totally
ordered set and $\varphi : F \Rightarrow M$ is any free presentation of $M$, then
$\partial m_\varphi(I) \ge 0$ for every $I \in \bar P$. -/
theorem positivity_finite_linearOrder {P : Type v} [LinearOrder P] [Finite P]
    {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) (I : ProdInterval P) :
    0 ≤ moebiusInv (birthDeathFun φ) I := by
  classical
  cases nonempty_fintype P
  let n : ℕ := Fintype.card P
  let e : Fin n ≃o P := Fintype.orderIsoFinOfCardEq P rfl
  let bd0 : WithBot (Fin n) × WithBot (Fin n) → ℤ := fun p ↦
    match p.1, p.2 with
    | ⊥, _ => 0
    | _, ⊥ => 0
    | (a : Fin n), (b : Fin n) =>
      birthDeathFun φ ⟨e (min a b), e b, e.monotone (min_le_right a b)⟩
  let wFin (a b : Fin n) : ℤ :=
    bd0 (↑a, ↑b) - bd0 (predWB a, ↑b) - bd0 (↑a, predWB b) + bd0 (predWB a, predWB b)
  have hw_lt : ∀ a b : Fin n, b < a → wFin a b = 0 := by
    intro a b hba
    rcases a with ⟨ak, hak⟩
    have hpos : 0 < ak := lt_of_le_of_lt (Nat.zero_le b.1) hba
    cases ak with
    | zero => exact absurd hpos (lt_irrefl 0)
    | succ ak =>
      have hba' : b ≤ (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) := Nat.le_of_lt_succ hba
      have h1 : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), ↑b) =
          bd0 (predWB (⟨ak + 1, hak⟩ : Fin n), ↑b) := by
        rw [predWB_succ]
        change birthDeathFun φ ⟨e (min ⟨ak + 1, hak⟩ b), e b, _⟩ =
          birthDeathFun φ ⟨e (min ⟨ak, Nat.lt_of_succ_lt hak⟩ b), e b, _⟩
        have hm1 : min (⟨ak + 1, hak⟩ : Fin n) b = b := min_eq_right hba.le
        have hm2 : min (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) b = b := min_eq_right hba'
        simp only [hm1, hm2]
      have h2 : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), predWB b) =
          bd0 (predWB (⟨ak + 1, hak⟩ : Fin n), predWB b) := by
        rcases b with ⟨bk, hbk⟩
        cases bk with
        | zero => rfl
        | succ bk =>
          rw [predWB_succ, predWB_succ]
          have hb1 : (⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n) ≤ ⟨ak + 1, hak⟩ :=
            le_trans (Nat.le_succ bk) hba.le
          have hb2 : (⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n) ≤ ⟨ak, Nat.lt_of_succ_lt hak⟩ :=
            le_trans (Nat.le_succ bk) hba'
          change birthDeathFun φ ⟨e (min ⟨ak + 1, hak⟩ ⟨bk, _⟩), e ⟨bk, _⟩, _⟩ =
            birthDeathFun φ ⟨e (min ⟨ak, _⟩ ⟨bk, _⟩), e ⟨bk, _⟩, _⟩
          have hm1 : min (⟨ak + 1, hak⟩ : Fin n) ⟨bk, Nat.lt_of_succ_lt hbk⟩ =
              ⟨bk, Nat.lt_of_succ_lt hbk⟩ := min_eq_right hb1
          have hm2 : min (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ⟨bk, Nat.lt_of_succ_lt hbk⟩ =
              ⟨bk, Nat.lt_of_succ_lt hbk⟩ := min_eq_right hb2
          simp only [hm1, hm2]
      dsimp only [wFin]
      omega
  have hbd_congr : ∀ {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
      birthDeathFun φ ⟨e a₁, e b₁, e.monotone h₁⟩ =
        birthDeathFun φ ⟨e a₂, e b₂, e.monotone h₂⟩ := fun ha hb _ _ ↦ by
    subst ha; subst hb; rfl
  have hw_nonneg : ∀ a b : Fin n, a ≤ b → 0 ≤ wFin a b := by
    intro a b hab
    rcases a with ⟨ak, hak⟩
    rcases b with ⟨bk, hbk⟩
    cases ak with
    | zero =>
      cases bk with
      | zero =>
        change 0 ≤ bd0 (↑(⟨0, hak⟩ : Fin n), ↑(⟨0, hbk⟩ : Fin n)) - 0 - 0 + 0
        have hbd : 0 ≤ birthDeathFun φ
            ⟨e (min ⟨0, hak⟩ ⟨0, hbk⟩), e ⟨0, hbk⟩, e.monotone (min_le_right _ _)⟩ :=
          birthDeathFun_nonneg φ _
        change 0 ≤ birthDeathFun φ
            ⟨e (min ⟨0, hak⟩ ⟨0, hbk⟩), e ⟨0, hbk⟩, e.monotone (min_le_right _ _)⟩ - 0 - 0 + 0
        linarith
      | succ bk =>
        have hle : (⟨0, hak⟩ : Fin n) ≤ ⟨bk, Nat.lt_of_succ_lt hbk⟩ := Nat.zero_le _
        have hle' : (⟨0, hak⟩ : Fin n) ≤ ⟨bk + 1, hbk⟩ := Nat.zero_le _
        have h0 : predWB (⟨0, hak⟩ : Fin n) = ⊥ := rfl
        have hbk_succ : (⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n) ≤ ⟨bk + 1, hbk⟩ := Nat.le_succ bk
        dsimp only [wFin]
        rw [h0, predWB_succ]
        have hbd0 : bd0 (⊥, ↑(⟨bk + 1, hbk⟩ : Fin n)) = 0 := rfl
        change 0 ≤ bd0 (↑(⟨0, hak⟩ : Fin n), ↑(⟨bk + 1, hbk⟩ : Fin n)) -
            bd0 (⊥, ↑(⟨bk + 1, hbk⟩ : Fin n)) -
            bd0 (↑(⟨0, hak⟩ : Fin n), ↑(⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n)) +
            bd0 (⊥, ↑(⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n))
        rw [hbd0]
        have hmono : birthDeathFun φ ⟨e ⟨0, hak⟩, e ⟨bk, Nat.lt_of_succ_lt hbk⟩,
              e.monotone hle⟩ ≤
            birthDeathFun φ ⟨e ⟨0, hak⟩, e ⟨bk + 1, hbk⟩, e.monotone hle'⟩ :=
          birthDeathFun_mono_snd φ (e.monotone hle) (e.monotone hbk_succ)
        have heqA : bd0 (↑(⟨0, hak⟩ : Fin n), ↑(⟨bk + 1, hbk⟩ : Fin n)) =
            birthDeathFun φ ⟨e ⟨0, hak⟩, e ⟨bk + 1, hbk⟩, e.monotone hle'⟩ :=
          hbd_congr (min_eq_left hle') rfl (min_le_right _ _) hle'
        have heqB : bd0 (↑(⟨0, hak⟩ : Fin n), ↑(⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n)) =
            birthDeathFun φ ⟨e ⟨0, hak⟩, e ⟨bk, Nat.lt_of_succ_lt hbk⟩, e.monotone hle⟩ :=
          hbd_congr (min_eq_left hle) rfl (min_le_right _ _) hle
        rw [heqA, heqB]
        omega
    | succ ak =>
      cases bk with
      | zero =>
        exfalso
        exact Nat.not_succ_le_zero ak hab
      | succ bk =>
        have hba : (⟨ak + 1, hak⟩ : Fin n) ≤ ⟨bk + 1, hbk⟩ := hab
        rcases lt_or_eq_of_le hba with hlt | heq
        · have hak' : (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ≤ ⟨ak + 1, hak⟩ := Nat.le_succ ak
          have hbk' : (⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n) ≤ ⟨bk + 1, hbk⟩ := Nat.le_succ bk
          have h1 : (⟨ak + 1, hak⟩ : Fin n) ≤ ⟨bk, Nat.lt_of_succ_lt hbk⟩ := Nat.lt_succ_iff.mp hlt
          have h2 : (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ≤ ⟨bk, Nat.lt_of_succ_lt hbk⟩ :=
            hak'.trans h1
          have h3 : (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ≤ ⟨bk + 1, hbk⟩ :=
            hak'.trans hba
          dsimp only [wFin]
          rw [predWB_succ, predWB_succ]
          have hsq := birthDeathFun_square_ineq φ
            (e.monotone hak') (e.monotone h1) (e.monotone hbk')
          have heq11 : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), ↑(⟨bk + 1, hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak + 1, hak⟩, e ⟨bk + 1, hbk⟩, e.monotone hba⟩ :=
            hbd_congr (min_eq_left hba) rfl (min_le_right _ _) hba
          have heq01 : bd0 (↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n), ↑(⟨bk + 1, hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak, Nat.lt_of_succ_lt hak⟩, e ⟨bk + 1, hbk⟩, e.monotone h3⟩ :=
            hbd_congr (min_eq_left h3) rfl (min_le_right _ _) h3
          have heq10 : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), ↑(⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak + 1, hak⟩, e ⟨bk, Nat.lt_of_succ_lt hbk⟩, e.monotone h1⟩ :=
            hbd_congr (min_eq_left h1) rfl (min_le_right _ _) h1
          have heq00 : bd0 (↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n),
                ↑(⟨bk, Nat.lt_of_succ_lt hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak, Nat.lt_of_succ_lt hak⟩,
                e ⟨bk, Nat.lt_of_succ_lt hbk⟩, e.monotone h2⟩ :=
            hbd_congr (min_eq_left h2) rfl (min_le_right _ _) h2
          rw [heq11, heq01, heq10, heq00]
          omega
        · have hakeq : ak = bk := Nat.succ.inj (congrArg Fin.val heq)
          subst hakeq
          have hak_succ : (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ≤ ⟨ak + 1, hak⟩ := Nat.le_succ ak
          have hbk_succ : (⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n) ≤ ⟨ak + 1, hbk⟩ := Nat.le_succ ak
          dsimp only [wFin]
          rw [predWB_succ]
          have h10 : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), ↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n)) =
              bd0 (↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n),
                ↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n)) :=
            hbd_congr ((min_eq_right hak_succ).trans (min_self _).symm) rfl
              (min_le_right _ _) (min_le_right _ _)
          have hmono :
              birthDeathFun φ ⟨e ⟨ak, Nat.lt_of_succ_lt hak⟩, e ⟨ak + 1, hbk⟩,
                e.monotone hbk_succ⟩ ≤
              birthDeathFun φ ⟨e ⟨ak + 1, hak⟩, e ⟨ak + 1, hbk⟩, le_rfl⟩ :=
            birthDeathFun_mono_fst φ (e.monotone hak_succ) le_rfl
          have heqA : bd0 (↑(⟨ak + 1, hak⟩ : Fin n), ↑(⟨ak + 1, hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak + 1, hak⟩, e ⟨ak + 1, hbk⟩, le_rfl⟩ :=
            hbd_congr (min_self _) rfl (min_le_right _ _) le_rfl
          have heqB : bd0 (↑(⟨ak, Nat.lt_of_succ_lt hak⟩ : Fin n), ↑(⟨ak + 1, hbk⟩ : Fin n)) =
              birthDeathFun φ ⟨e ⟨ak, Nat.lt_of_succ_lt hak⟩, e ⟨ak + 1, hbk⟩,
                e.monotone hbk_succ⟩ :=
            hbd_congr (min_eq_left hbk_succ) rfl (min_le_right _ _) hbk_succ
          omega
  let w : PersistenceDiagram P :=
    Finsupp.equivFunOnFinite.symm fun J ↦ wFin (e.symm J.fst) (e.symm J.snd)
  have hmi : IsMoebiusInversion (birthDeathFun φ) w := by
    rw [isMoebiusInversion_iff]
    intro J
    rw [zetaSum_eq_sum_fintype]
    let k := e.symm J.fst
    let l := e.symm J.snd
    have hkl : k ≤ l := e.symm.monotone J.fst_le_snd
    have hsum_pair :
        (∑ J' : ProdInterval P with J' ≤ J, w J') =
          ∑ a : Fin n with a ≤ k, ∑ b : Fin n with b ≤ l, wFin a b := by
      have h1 : (∑ J' : ProdInterval P with J' ≤ J, w J') =
          ∑ p ∈ (Finset.univ.filter (fun a : Fin n ↦ a ≤ k) ×ˢ
              Finset.univ.filter (fun b : Fin n ↦ b ≤ l)).filter
              (fun p : Fin n × Fin n ↦ p.1 ≤ p.2), wFin p.1 p.2 := by
        refine Finset.sum_bij
          (fun J' _ ↦ (e.symm J'.fst, e.symm J'.snd))
          (fun J' hJ' ↦ by
            have hle := (Finset.mem_filter.mp hJ').2
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨⟨e.symm.monotone hle.1, e.symm.monotone hle.2⟩, e.symm.monotone J'.fst_le_snd⟩)
          (fun J₁ _ J₂ _ h ↦ by
            ext
            · exact e.symm.injective (congrArg Prod.fst h)
            · exact e.symm.injective (congrArg Prod.snd h))
          (fun p hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
            refine ⟨⟨e p.1, e p.2, e.monotone hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by ext <;> simp⟩
            exact ⟨by simpa [k] using e.monotone hp.1.1, by simpa [l] using e.monotone hp.1.2⟩)
          fun J' _ ↦ rfl
      rw [h1, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hab
      · rfl
      · exact (hw_lt a b (not_le.mp hab)).symm
    have htele : (∑ a : Fin n with a ≤ k, ∑ b : Fin n with b ≤ l, wFin a b) =
        bd0 (↑k, ↑l) := by
      have hinner : ∀ a : Fin n,
          (∑ b : Fin n with b ≤ l, wFin a b) =
            (bd0 (↑a, ↑l) - bd0 (predWB a, ↑l)) := by
        intro a
        let g : WithBot (Fin n) → ℤ := fun y ↦ bd0 (↑a, y) - bd0 (predWB a, y)
        have hg0 : g ⊥ = 0 := by
          change bd0 (↑a, ⊥) - bd0 (predWB a, ⊥) = 0
          cases predWB a <;> rfl
        have hstep := sum_filter_le_telescope g hg0 l
        have hcongr : (∑ b : Fin n with b ≤ l, wFin a b) =
            ∑ b : Fin n with b ≤ l, (g ↑b - g (predWB b)) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [wFin, g]
          ring
        rw [hcongr, hstep]
      calc
        (∑ a : Fin n with a ≤ k, ∑ b : Fin n with b ≤ l, wFin a b)
          = ∑ a : Fin n with a ≤ k, (bd0 (↑a, ↑l) - bd0 (predWB a, ↑l)) :=
            Finset.sum_congr rfl fun a _ ↦ hinner a
        _ = bd0 (↑k, ↑l) := sum_filter_le_telescope (fun x ↦ bd0 (x, ↑l)) rfl k
    rw [hsum_pair, htele]
    change birthDeathFun φ ⟨e (min k l), e l, _⟩ = birthDeathFun φ J
    have hmin : min k l = k := min_eq_left hkl
    have heqJ : (⟨e (min k l), e l, e.monotone (min_le_right k l)⟩ : ProdInterval P) = J := by
      ext <;> simp [hmin, k, l]
    rw [heqJ]
  rw [moebiusInv_eq_of_isMoebiusInversion hmi]
  exact hw_nonneg (e.symm I.fst) (e.symm I.snd) (e.symm.monotone I.fst_le_snd)

private theorem pushforward_nonneg {P Q : Type*} (f : P → Q) {w : P →₀ ℤ}
    (hw : ∀ p : P, 0 ≤ w p) (q : Q) : 0 ≤ pushforward f w q := by
  classical
  rw [pushforward_apply]
  exact Finset.sum_nonneg fun p _ ↦ hw p

private theorem bijective_free_map_of_mem_range {P : Type v} [PartialOrder P]
    {F : P ⥤ FGModuleCat.{u} K} {n : ℕ} {gen : Fin n → P} (eF : F ≅ freeModelFunctor K gen)
    {p' p : P} (hle : p' ≤ p) (hactive : ∀ i : Fin n, gen i ≤ p → gen i ≤ p') :
    Function.Bijective ((F.map (homOfLE hle)).hom.hom) := by
  have hnat : F.map (homOfLE hle) ≫ eF.hom.app p =
      eF.hom.app p' ≫ (freeModelFunctor K gen).map (homOfLE hle) :=
    eF.hom.naturality (homOfLE hle)
  let hModel := ((freeModelFunctor K gen).map (homOfLE hle)).hom.hom
  have hModel_surj : Function.Surjective hModel := by
    intro v
    let u₀ : ActiveGen gen p' → K := fun j ↦
      freeModelFunctorObjEquiv K gen p v ⟨j.1, j.2.trans hle⟩
    refine ⟨(freeModelFunctorObjEquiv K gen p').symm u₀, ?_⟩
    apply (freeModelFunctorObjEquiv K gen p).injective
    funext i
    rw [freeModelFunctor_map_apply_of_le K gen hle _ i (hactive i.1 i.2)]
    exact congrArg (fun u : ActiveGen gen p' → K ↦ u ⟨i.1, hactive i.1 i.2⟩)
      ((freeModelFunctorObjEquiv K gen p').apply_symm_apply u₀)
  have hModel_bij : Function.Bijective hModel :=
    ⟨freeModelFunctor_map_injective K gen hle, hModel_surj⟩
  let e1 := FGModuleCat.isoToLinearEquiv (eF.app p')
  let e2 := FGModuleCat.isoToLinearEquiv (eF.app p)
  have hEq : (F.map (homOfLE hle)).hom.hom =
      e2.symm.toLinearMap.comp (hModel.comp e1.toLinearMap) := by
    apply LinearMap.ext
    intro x
    have hc := congrArg (fun m : F.obj p' ⟶ (freeModelFunctor K gen).obj p ↦
      (eF.inv.app p).hom.hom (m.hom.hom x)) hnat
    change (eF.inv.app p).hom.hom ((eF.hom.app p).hom.hom ((F.map (homOfLE hle)).hom.hom x)) =
        (eF.inv.app p).hom.hom (hModel (e1 x)) at hc
    have hid :
        (eF.inv.app p).hom.hom ((eF.hom.app p).hom.hom ((F.map (homOfLE hle)).hom.hom x)) =
          (F.map (homOfLE hle)).hom.hom x :=
      congrArg (fun m : F.obj p ⟶ F.obj p ↦ m.hom.hom ((F.map (homOfLE hle)).hom.hom x))
        (eF.hom_inv_id_app p)
    rw [hid] at hc
    exact hc
  rw [hEq]
  exact e2.symm.bijective.comp (hModel_bij.comp e1.bijective)

private theorem bijective_constructible_map_of_eq {P : Type v} [PartialOrder P]
    {S : Type} [PartialOrder S] {α : S → P} {β : P → S} (gc : GaloisConnection α β)
    {M' : S ⥤ FGModuleCat.{u} K} {M : P ⥤ FGModuleCat.{u} K}
    (eM : gc.monotone_u.functor ⋙ M' ≅ M) {p' p : P} (hle : p' ≤ p) (hβ : β p' = β p) :
    Function.Bijective ((M.map (homOfLE hle)).hom.hom) := by
  have hnat : (gc.monotone_u.functor ⋙ M').map (homOfLE hle) ≫ eM.hom.app p =
      eM.hom.app p' ≫ M.map (homOfLE hle) := eM.hom.naturality (homOfLE hle)
  let m'Iso : M'.obj (β p') ≅ M'.obj (β p) := eqToIso (congrArg M'.obj hβ)
  have hm' : (gc.monotone_u.functor ⋙ M').map (homOfLE hle) = m'Iso.hom := by
    have hs : β p' ≤ β p := gc.monotone_u hle
    change M'.map (homOfLE hs) = (eqToIso (congrArg M'.obj hβ)).hom
    generalize hx : β p' = x at hs hβ ⊢
    generalize hy : β p = y at hs hβ ⊢
    subst hβ
    have hid : (homOfLE hs : x ⟶ x) = 𝟙 x := Subsingleton.elim _ _
    rw [hid, M'.map_id]
    rfl
  have hmIso : M.map (homOfLE hle) = (eM.app p').inv ≫ m'Iso.hom ≫ (eM.app p).hom := by
    have hnat' : eM.hom.app p' ≫ M.map (homOfLE hle) =
        m'Iso.hom ≫ eM.hom.app p := by
      rw [← hnat, hm']
    calc
      M.map (homOfLE hle) = (eM.app p').inv ≫ (eM.hom.app p' ≫ M.map (homOfLE hle)) := by simp
      _ = (eM.app p').inv ≫ (m'Iso.hom ≫ eM.hom.app p) := by rw [hnat']
      _ = (eM.app p').inv ≫ m'Iso.hom ≫ (eM.app p).hom := rfl
  have hiso : IsIso (M.map (homOfLE hle)) := by
    rw [hmIso]
    infer_instance
  let e : M.obj p' ≅ M.obj p := asIso (M.map (homOfLE hle))
  exact (FGModuleCat.isoToLinearEquiv e).bijective

/-- **Proposition 5.9 (general linear order case, )**: for any
constructible persistence module $M : P \to \mathsf{Vec}_K$ on an arbitrary (possibly infinite)
totally ordered set `[LinearOrder P]` and any free presentation $\varphi : F \Rightarrow M$,
$\partial m_\varphi(I) \ge 0$ for every $I \in \bar P$ (`main.tex:829`). -/
theorem positivity_linearOrder {P : Type v} [LinearOrder P]
    {M : P ⥤ FGModuleCat.{u} K} (hM : IsConstructibleFunctor M) (φ : FreePresentation M)
    (I : ProdInterval P) :
    0 ≤ moebiusInv (birthDeathFun φ) I := by
  classical
  rcases hM.elim with ⟨S, instS, hfin, α, β, gc, M', ⟨eM⟩⟩
  let _ : PartialOrder S := instS
  let _ : Finite S := hfin
  have hFree := φ.isFree
  rw [isFreeFunctor_iff_exists_freeModel] at hFree
  rcases hFree with ⟨n, gen, ⟨eF⟩⟩
  let T : Set P := Set.range (α ∘ β)
  have hTfin : T.Finite :=
    (Set.finite_range α).subset fun _ ⟨p, hp⟩ ↦ ⟨β p, hp⟩
  have hTne : T.Nonempty := ⟨α (β I.fst), ⟨I.fst, rfl⟩⟩
  let U : Set P := T ∪ Set.range gen
  have hUfin : U.Finite := hTfin.union (Set.finite_range gen)
  let _ : Fintype T := hTfin.fintype
  let _ : Fintype U := hUfin.fintype
  let tFin : Finset P := T.toFinset
  have htNe : tFin.Nonempty := by
    rcases hTne with ⟨x, hx⟩
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  let t₀ : P := tFin.min' htNe
  have ht₀_memT : t₀ ∈ T := Set.mem_toFinset.mp (Finset.min'_mem tFin htNe)
  have ht₀_le : ∀ p : P, t₀ ≤ p := fun p ↦ by
    have hpT : α (β p) ∈ tFin := Set.mem_toFinset.mpr ⟨p, rfl⟩
    exact (Finset.min'_le tFin (α (β p)) hpT).trans (gc.l_u_le p)
  let αU : U → P := Subtype.val
  let βU : P → U := fun p ↦
    (Finset.univ.filter fun u : U ↦ u.1 ≤ p).max' ⟨⟨t₀, Set.mem_union_left _ ht₀_memT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_le p⟩⟩
  have hgcU : GaloisConnection αU βU := fun u p ↦ by
    constructor
    · intro hup
      exact Finset.le_max' (Finset.univ.filter fun w : U ↦ w.1 ≤ p) u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩)
    · intro hub
      have hmax : (βU p).1 ≤ p :=
        (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun w : U ↦ w.1 ≤ p)
          ⟨⟨t₀, Set.mem_union_left _ ht₀_memT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_le p⟩⟩)).2
      exact le_trans hub hmax
  let ι : U →o P := ⟨αU, Subtype.mono_coe (· ∈ U)⟩
  let βU_hom : P →o U := ⟨βU, hgcU.monotone_u⟩
  let MU : U ⥤ FGModuleCat.{u} K := ι.monotone.functor ⋙ M
  let genU : Fin n → U := fun i ↦ ⟨gen i, Set.mem_union_right _ ⟨i, rfl⟩⟩
  have hFU : IsFreeFunctor K (ι.monotone.functor ⋙ φ.free) := by
    rw [isFreeFunctor_iff_exists_freeModel]
    refine ⟨n, genU, ⟨Functor.isoWhiskerLeft ι.monotone.functor eF ≪≫ ?_⟩⟩
    let eqU (u : U) : ((freeModelFunctor K gen).obj u.1 : Type u) ≃ₗ[K]
        ((freeModelFunctor K genU).obj u : Type u) :=
      (freeModelFunctorObjEquiv K gen u.1).trans
        ((LinearEquiv.funCongrLeft K K
          { toFun := fun i ↦ ⟨i.1, i.2⟩
            invFun := fun i ↦ ⟨i.1, i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }).trans
          (freeModelFunctorObjEquiv K genU u).symm)
    exact NatIso.ofComponents (fun u ↦ LinearEquiv.toFGModuleCatIso (eqU u)) fun {u₁ u₂} f ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply (freeModelFunctorObjEquiv K genU u₂).injective
      funext i
      have hfP : ι.monotone.functor.map f = homOfLE f.le := Subsingleton.elim _ _
      have hfU : f = homOfLE f.le := Subsingleton.elim _ _
      have hLHS :
          (freeModelFunctorObjEquiv K genU u₂)
            ((((ι.monotone.functor ⋙ freeModelFunctor K gen).map f ≫
              (LinearEquiv.toFGModuleCatIso (eqU u₂)).hom).hom.hom) v) i =
          if h : gen i.1 ≤ u₁.1 then freeModelFunctorObjEquiv K gen u₁.1 v ⟨i.1, h⟩ else 0 := by
        change (freeModelFunctorObjEquiv K genU u₂)
          (eqU u₂ (((freeModelFunctor K gen).map (ι.monotone.functor.map f)).hom.hom v)) i = _
        rw [hfP]
        dsimp [eqU]
        rw [LinearEquiv.apply_symm_apply]
        change freeModelFunctorObjEquiv K gen u₂.1
            (((freeModelFunctor K gen).map (homOfLE f.le)).hom.hom v) ⟨i.1, i.2⟩ = _
        by_cases hi : gen i.1 ≤ u₁.1
        · rw [freeModelFunctor_map_apply_of_le (P := P) K gen f.le v ⟨i.1, i.2⟩ hi,
            dite_eq_left (c := gen i.1 ≤ u₁.1)
              (t := fun h ↦ freeModelFunctorObjEquiv K gen u₁.1 v ⟨i.1, h⟩) hi]
        · rw [freeModelFunctor_map_apply_of_not_le (P := P) K gen f.le v ⟨i.1, i.2⟩ hi,
            dite_eq_right (c := gen i.1 ≤ u₁.1) (e := fun _ ↦ 0) hi]
      have hRHS :
          (freeModelFunctorObjEquiv K genU u₂)
            ((((LinearEquiv.toFGModuleCatIso (eqU u₁)).hom ≫
              (freeModelFunctor K genU).map f).hom.hom) v) i =
          freeModelFunctorObjEquiv K genU u₂
            (((freeModelFunctor K genU).map (homOfLE f.le)).hom.hom (eqU u₁ v)) i := by
        conv_lhs => rw [hfU]
        rfl
      rw [hLHS, hRHS]
      by_cases hi : gen i.1 ≤ u₁.1
      · have hiU : genU i.1 ≤ u₁ := hi
        rw [freeModelFunctor_map_apply_of_le (P := U) K genU f.le _ i hiU,
          dite_eq_left (c := gen i.1 ≤ u₁.1)
            (t := fun h ↦ freeModelFunctorObjEquiv K gen u₁.1 v ⟨i.1, h⟩) hi]
        dsimp [eqU]
        rw [LinearEquiv.apply_symm_apply]
        rfl
      · have hiU : ¬ genU i.1 ≤ u₁ := hi
        rw [freeModelFunctor_map_apply_of_not_le (P := U) K genU f.le _ i hiU,
          dite_eq_right (c := gen i.1 ≤ u₁.1) (e := fun _ ↦ 0) hi]
  let φU : FreePresentation MU :=
    { free := ι.monotone.functor ⋙ φ.free
      isFree := hFU
      hom := Functor.whiskerLeft ι.monotone.functor φ.hom
      epi := fun u ↦ φ.epi u.1 }
  have hpull : birthDeathFun φ = pullback (ProdInterval.map βU_hom) (birthDeathFun φU) := by
    funext J
    let p := J.fst
    let q := J.snd
    let p' := αU (βU p)
    let q' := αU (βU q)
    have hJ_eq : ProdInterval.map βU_hom J = ⟨βU p, βU q, hgcU.monotone_u J.fst_le_snd⟩ := by
      apply ProdInterval.ext
      · exact ProdInterval.map_fst βU_hom J
      · exact ProdInterval.map_snd βU_hom J
    rw [pullback_apply, hJ_eq, birthDeathFun_def, birthDeathFun_def]
    congr 1
    have hact_p : ∀ i : Fin n, gen i ≤ p → gen i ≤ p' := fun i hi ↦
      hgcU (genU i) p |>.mp hi
    have hact_q : ∀ i : Fin n, gen i ≤ q → gen i ≤ q' := fun i hi ↦
      hgcU (genU i) q |>.mp hi
    have hFp_bij : Function.Bijective ((φ.free.map (homOfLE (hgcU.l_u_le p))).hom.hom) :=
      bijective_free_map_of_mem_range eF (hgcU.l_u_le p) hact_p
    have hFq_bij : Function.Bijective ((φ.free.map (homOfLE (hgcU.l_u_le q))).hom.hom) :=
      bijective_free_map_of_mem_range eF (hgcU.l_u_le q) hact_q
    have hβq : β q' = β q := by
      apply le_antisymm
      · exact gc.monotone_u (hgcU.l_u_le q)
      · have hleU : (⟨α (β q), Set.mem_union_left _ ⟨q, rfl⟩⟩ : U) ≤ βU q :=
          (hgcU ⟨α (β q), _⟩ q).mp (gc.l_u_le q)
        exact (gc (β q) q').mp hleU
    have hMq_bij : Function.Bijective ((M.map (homOfLE (hgcU.l_u_le q))).hom.hom) :=
      bijective_constructible_map_of_eq gc eM (hgcU.l_u_le q) hβq
    let fQ : (φ.free.obj q' : Type u) →ₗ[K] (φ.free.obj q : Type u) :=
      (φ.free.map (homOfLE (hgcU.l_u_le q))).hom.hom
    let fP : (φ.free.obj p' : Type u) →ₗ[K] (φ.free.obj p : Type u) :=
      (φ.free.map (homOfLE (hgcU.l_u_le p))).hom.hom
    let eqQ := LinearEquiv.ofBijective fQ hFq_bij
    have hSub :
        (birthDeathSubmodule φU ⟨βU p, βU q, hgcU.monotone_u J.fst_le_snd⟩).map eqQ.toLinearMap =
          birthDeathSubmodule φ J := by
      have hp'q' : p' ≤ q' := hgcU.monotone_l (hgcU.monotone_u J.fst_le_snd)
      have hU_eq : birthDeathSubmodule φU ⟨βU p, βU q, hgcU.monotone_u J.fst_le_snd⟩ =
          LinearMap.range ((φ.free.map (homOfLE hp'q')).hom.hom) ⊓
            LinearMap.ker ((φ.hom.app q').hom.hom) := by
        rw [birthDeathSubmodule_eq_range_inf_ker]
        have heq_r : (φU.free.map (homOfLE (hgcU.monotone_u J.fst_le_snd))).hom.hom =
            (φ.free.map (homOfLE hp'q')).hom.hom := by
          have hs : ι.monotone.functor.map (homOfLE (hgcU.monotone_u J.fst_le_snd)) =
              homOfLE hp'q' := Subsingleton.elim _ _
          change (φ.free.map (ι.monotone.functor.map _)).hom.hom = _
          rw [hs]
        rw [heq_r]
        rfl
      rw [hU_eq, Submodule.map_inf _ eqQ.injective, birthDeathSubmodule_eq_range_inf_ker]
      have hR : (LinearMap.range ((φ.free.map (homOfLE hp'q')).hom.hom)).map eqQ.toLinearMap =
          LinearMap.range ((φ.free.map (homOfLE J.fst_le_snd)).hom.hom) := by
        rw [← LinearMap.range_comp]
        have hcomp1 : homOfLE hp'q' ≫ homOfLE (hgcU.l_u_le q) =
            homOfLE (hgcU.l_u_le p) ≫ homOfLE J.fst_le_snd := Subsingleton.elim _ _
        have hcomp2 : eqQ.toLinearMap.comp (φ.free.map (homOfLE hp'q')).hom.hom =
            (φ.free.map (homOfLE J.fst_le_snd)).hom.hom.comp fP := by
          change fQ.comp (φ.free.map (homOfLE hp'q')).hom.hom = _
          have hc : φ.free.map (homOfLE hp'q') ≫ φ.free.map (homOfLE (hgcU.l_u_le q)) =
              φ.free.map (homOfLE (hgcU.l_u_le p)) ≫ φ.free.map (homOfLE J.fst_le_snd) := by
            rw [← φ.free.map_comp, ← φ.free.map_comp, hcomp1]
          exact congrArg (fun m : φ.free.obj p' ⟶ φ.free.obj q ↦ m.hom.hom) hc
        rw [hcomp2, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hFp_bij.2)]
      have hK : (LinearMap.ker ((φ.hom.app q').hom.hom)).map eqQ.toLinearMap =
          LinearMap.ker ((φ.hom.app q).hom.hom) := by
        have hnat : (φ.hom.app q).hom.hom.comp eqQ.toLinearMap =
            (M.map (homOfLE (hgcU.l_u_le q))).hom.hom.comp (φ.hom.app q').hom.hom := by
          apply LinearMap.ext
          intro x
          exact congrArg (fun m : φ.free.obj q' ⟶ M.obj q ↦ m.hom.hom x)
            (φ.hom.naturality (homOfLE (hgcU.l_u_le q)))
        have hker : LinearMap.ker ((φ.hom.app q').hom.hom) =
            (LinearMap.ker ((φ.hom.app q).hom.hom)).comap eqQ.toLinearMap := by
          have hkerM : LinearMap.ker ((M.map (homOfLE (hgcU.l_u_le q))).hom.hom) = ⊥ :=
            LinearMap.ker_eq_bot.mpr hMq_bij.1
          rw [← LinearMap.ker_comp, hnat]
          exact (LinearMap.ker_comp_of_ker_eq_bot _ hkerM).symm
        rw [hker, Submodule.map_comap_eq_of_surjective eqQ.surjective]
      rw [hR, hK]
    rw [← hSub]
    exact LinearEquiv.finrank_map_eq eqQ _
  rw [hpull, moebiusInv_constructible_eq (ProdInterval.galoisConnection hgcU) (birthDeathFun φU)]
  exact pushforward_nonneg _ (positivity_finite_linearOrder φU) I

end Positivity

end Papers.arxiv_2201_06650
