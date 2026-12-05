module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.Frames

/-!
# Heyting Algebras with Operator, Auxiliary BAO $\mathbb{B}_K$, and $\Diamondblack$

This module formalizes Section 4 (`Sec:Semantic:Environment`) and the relational characterizations
from Section 5.1 of `arXiv:2210.02216`: Heyting algebras with operator (HAOs), complete
multiplicativity of $\mathbb{H}_{\mathsf{RO}_{12}}$, the auxiliary complex Boolean algebra with
three operators $\mathbb{B}_{\mathsf{K}} = (\mathcal{P}(X), \emptyset, X, \cap, \cup, -,
\Box_{\mathsf{K}}, \Box_{\le_1}, \Box_{\le_2})$, the embedding $e : \mathbb{H}_{\mathsf{RO}_{12}}
\hookrightarrow \mathbb{B}_{\mathsf{K}}$ and its left adjoint $c$, join-density of singleton
closures $\mathsf{Nom}(\mathbb{H}_{\mathsf{RO}_{12}})$, and the adjoint black diamond operators
$\Diamondblack_{\mathsf{K}}$ and $\Diamondblack_{\mathsf{RO}_{12}}$.

## Main declarations

- `Papers.arxiv_2210_02216.HeytingAlgebraWithOp`: Heyting algebras equipped with $\Box$ preserving
  $\top$ and binary meets, together with `IsCompletelyMultiplicative` (preservation of all existing
  meets, equivalent to `sInf` preservation on locales via `isCompletelyMultiplicative_iff_sInf`).
- `Papers.arxiv_2210_02216.FMModalFrame.boxRO12`,
  `Papers.arxiv_2210_02216.FMModalFrame.toHeytingAlgebraWithOp`,
  `Papers.arxiv_2210_02216.FMModalFrame.isCompletelyMultiplicative_toHeytingAlgebraWithOp`: the
  dual complete and completely multiplicative HAO $\mathbb{H}_{\mathsf{RO}_{12}}$ of a modal FM
  frame.
- `Papers.arxiv_2210_02216.FMModalFrame.ComplexBAO`: the complex Boolean algebra $\mathbb{B}_K$
  on $\mathcal{P}(X)$ with operators `boxK`, `boxLe1`, `boxLe2` and adjoint `blackDiamondK`.
- `Papers.arxiv_2210_02216.FMModalFrame.ro12Embed`,
  `Papers.arxiv_2210_02216.FMModalFrame.ro12EmbedBAO`,
  `Papers.arxiv_2210_02216.FMModalFrame.ro12Closure`,
  `Papers.arxiv_2210_02216.FMModalFrame.ro12ClosureBAO`: the order embedding $e$ and its left
  adjoint $c(A) = \mathsf{I}_1 \mathsf{C}_2(\uparrow_1 A)$.
- `Papers.arxiv_2210_02216.FMModalFrame.nomSet`,
  `Papers.arxiv_2210_02216.FMModalFrame.ro12_eq_sSup_singletonClosures`: join-density of
  refined regular open closures of singletons.
- `Papers.arxiv_2210_02216.FMModalFrame.blackDiamondRO12`,
  `Papers.arxiv_2210_02216.FMModalFrame.blackDiamondRO12_eq_closure_image`,
  `Papers.arxiv_2210_02216.FMModalFrame.mem_blackDiamondRO12_iff`: adjoint black diamond
  $\Diamondblack_{\mathsf{RO}_{12}} = c \circ \Diamondblack_{\mathsf{K}} \circ e$.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 4 (, lines 276–387): `HeytingAlgebraWithOp`,
  `FMModalFrame.toHeytingAlgebraWithOp` (, Proposition lines 290–292),
  `FMModalFrame.ComplexBAO` (lines 296–305), `FMModalFrame.ro12Embed`,
  `FMModalFrame.ro12Closure`,
  `FMModalFrame.ro12_eq_sSup_singletonClosures`,
  `FMModalFrame.galoisConnection_blackDiamondK_boxK`, and
  `FMModalFrame.blackDiamondRO12_eq_closure_image`.
- Section 5.1 (lines 401–409): `FMModalFrame.mem_ro12Closure_singleton_iff`,
  `FMModalFrame.mem_blackDiamondRO12_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

universe u

/-! ### Heyting algebras with operator (HAOs) -/

/-- A *Heyting algebra with operator* (HAO) is a Heyting algebra equipped with a unary operation
$\Box$ preserving $\top$ and binary meets. -/
structure HeytingAlgebraWithOp (H : Type u) [HeytingAlgebra H] where
  /-- The modal operator $\Box : H \to H$. -/
  box : H → H
  /-- $\Box \top = \top$. -/
  map_top : box ⊤ = ⊤
  /-- $\Box (a \land b) = \Box a \land \Box b$. -/
  map_inf : ∀ a b : H, box (a ⊓ b) = box a ⊓ box b

namespace HeytingAlgebraWithOp

/-- An HAO is *completely multiplicative* if $\Box$ preserves all existing meets. -/
def IsCompletelyMultiplicative {H : Type u} [HeytingAlgebra H] (A : HeytingAlgebraWithOp H) :
    Prop :=
  ∀ ⦃S : Set H⦄ ⦃m : H⦄, IsGLB S m → IsGLB (A.box '' S) (A.box m)

/-- Definitional expansion of `HeytingAlgebraWithOp.IsCompletelyMultiplicative`. -/
lemma isCompletelyMultiplicative_def {H : Type u} [HeytingAlgebra H]
    (A : HeytingAlgebraWithOp H) :
    A.IsCompletelyMultiplicative =
      (∀ ⦃S : Set H⦄ ⦃m : H⦄, IsGLB S m → IsGLB (A.box '' S) (A.box m)) := by rfl

@[simp, grind =]
lemma isCompletelyMultiplicative_iff {H : Type u} [HeytingAlgebra H]
    (A : HeytingAlgebraWithOp H) :
    A.IsCompletelyMultiplicative ↔
      ∀ ⦃S : Set H⦄ ⦃m : H⦄, IsGLB S m → IsGLB (A.box '' S) (A.box m) := Iff.rfl

/-- On a complete Heyting algebra (`Order.Frame`), complete multiplicativity is equivalent to
preserving arbitrary `sInf`. -/
theorem isCompletelyMultiplicative_iff_sInf {H : Type u} [Order.Frame H]
    (A : HeytingAlgebraWithOp H) :
    A.IsCompletelyMultiplicative ↔ ∀ S : Set H, A.box (sInf S) = sInf (A.box '' S) := by
  constructor
  · intro h S
    exact (h (isGLB_sInf S)).sInf_eq.symm
  · intro h S m hm
    rw [← hm.sInf_eq, h S]
    exact isGLB_sInf (A.box '' S)

/-- The operator $\Box$ of any HAO is monotone. -/
lemma box_mono {H : Type u} [HeytingAlgebra H] (A : HeytingAlgebraWithOp H) : Monotone A.box := by
  intro a b hab
  have h : a ⊓ b = a := inf_eq_left.mpr hab
  calc A.box a
    _ = A.box (a ⊓ b) := by rw [h]
    _ = A.box a ⊓ A.box b := A.map_inf a b
    _ ≤ A.box b := inf_le_right

end HeytingAlgebraWithOp

/-! ### Dual HAO $\mathbb{H}_{\mathsf{RO}_{12}}$, auxiliary BAO $\mathbb{B}_{\mathsf{K}}$,
adjunctions, nominals, and $\Diamondblack$ -/

namespace FMModalFrame

variable {X : Type u}

/-- Relational accessibility `le1Rel` on `X` associated to `F.le1` as a `SetRel X X`. -/
def le1Rel (F : FMModalFrame X) : SetRel X X := {p | F.le1 p.1 p.2}

/-- Relational accessibility `le2Rel` on `X` associated to `F.le2` as a `SetRel X X`. -/
def le2Rel (F : FMModalFrame X) : SetRel X X := {p | F.le2 p.1 p.2}

@[simp, grind =]
lemma mem_le1Rel {F : FMModalFrame X} {w v : X} : (w, v) ∈ F.le1Rel ↔ F.le1 w v := by rfl

@[simp, grind =]
lemma mem_le2Rel {F : FMModalFrame X} {w v : X} : (w, v) ∈ F.le2Rel ↔ F.le2 w v := by rfl

/-- The modal operator $\Box_{\mathsf{RO}_{12}}$ on `F.toFMFrame.RO12`. -/
def boxRO12 (F : FMModalFrame X) (Y : F.toFMFrame.RO12) : F.toFMFrame.RO12 :=
  ⟨F.rel.core Y.1, F.box_mem_ro12 Y.2⟩

/-- Definitional expansion of `FMModalFrame.boxRO12`. -/
lemma boxRO12_def (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    (F.boxRO12 Y).1 = F.rel.core Y.1 := by rfl

@[simp, grind =]
lemma mem_boxRO12 (F : FMModalFrame X) (Y : F.toFMFrame.RO12) (w : X) :
    w ∈ (F.boxRO12 Y).1 ↔ ∀ v, (w, v) ∈ F.rel → v ∈ Y.1 := by
  rw [boxRO12_def, SetRel.mem_core]

/-- The dual Heyting algebra with operator $\mathbb{H}_{\mathsf{RO}_{12}}$ of a modal FM frame. -/
def toHeytingAlgebraWithOp (F : FMModalFrame X) : HeytingAlgebraWithOp F.toFMFrame.RO12 where
  box := F.boxRO12
  map_top := by
    apply FMFrame.RO12.ext
    rw [boxRO12_def, FMFrame.RO12.top_val, SetRel.core_univ]
  map_inf Y Z := by
    apply FMFrame.RO12.ext
    rw [boxRO12_def, FMFrame.RO12.inf_val, SetRel.core_inter, FMFrame.RO12.inf_val,
      boxRO12_def, boxRO12_def]

@[simp, grind =]
lemma toHeytingAlgebraWithOp_box (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.toHeytingAlgebraWithOp.box Y = F.boxRO12 Y := by rfl

/-- For any modal FM frame $\mathbb{F}$, $\mathbb{H}_{\mathsf{RO}_{12}}$ is a complete
(`Order.Frame`) and completely multiplicative HAO. -/
theorem isCompletelyMultiplicative_toHeytingAlgebraWithOp (F : FMModalFrame X) :
    F.toHeytingAlgebraWithOp.IsCompletelyMultiplicative := by
  rw [HeytingAlgebraWithOp.isCompletelyMultiplicative_iff_sInf]
  intro S
  apply FMFrame.RO12.ext
  rw [toHeytingAlgebraWithOp_box, boxRO12_def, FMFrame.RO12.sInf_val, setRel_core_sInter,
    FMFrame.RO12.sInf_val]
  ext w
  simp only [Set.mem_iInter, Set.mem_sInter]
  constructor
  · rintro h _ ⟨_, ⟨Y, hYS, rfl⟩, rfl⟩
    exact h Y.1 ⟨Y, hYS, rfl⟩
  · rintro h _ ⟨Y, hYS, rfl⟩
    exact h (F.boxRO12 Y).1 ⟨F.boxRO12 Y, ⟨Y, hYS, rfl⟩, rfl⟩

/-- The auxiliary complex Boolean algebra with three operators
$\mathbb{B}_{\mathsf{K}} = (\mathcal{P}(X), \emptyset, X, \cap, \cup, -, \Box_{\mathsf{K}},
\Box_{\le_1}, \Box_{\le_2})$ of a modal FM frame, modeled as a canonical type synonym of `Set X`.
-/
@[expose] def ComplexBAO (_F : FMModalFrame X) : Type u := Set X

namespace ComplexBAO

variable {F : FMModalFrame X}

/-- Complete Boolean algebra structure on `F.ComplexBAO` ($\mathcal{P}(X)$). -/
instance instCompleteBooleanAlgebra (F : FMModalFrame X) :
    CompleteBooleanAlgebra F.ComplexBAO :=
  inferInstanceAs (CompleteBooleanAlgebra (Set X))

/-- World membership on `F.ComplexBAO` inherited from `Set X`. -/
instance instMembership (F : FMModalFrame X) : Membership X F.ComplexBAO :=
  inferInstanceAs (Membership X (Set X))

/-- Order isomorphism identifying `F.ComplexBAO` with `Set X`. -/
def orderIsoSet (F : FMModalFrame X) : F.ComplexBAO ≃o Set X :=
  OrderIso.refl (Set X)

/-- Equivalence viewing a subset of `X` as an element of `F.ComplexBAO`. -/
def ofSet (F : FMModalFrame X) : Set X ≃o F.ComplexBAO :=
  (orderIsoSet F).symm

@[ext]
lemma ext {A B : F.ComplexBAO} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  Set.ext h

@[grind =]
lemma orderIsoSet_apply (A : F.ComplexBAO) :
    orderIsoSet F A = (A : Set X) := by rfl

@[simp, grind =]
lemma mem_orderIsoSet {A : F.ComplexBAO} {w : X} :
    w ∈ orderIsoSet F A ↔ w ∈ A := by rfl

@[simp, grind =]
lemma mem_ofSet {S : Set X} {w : X} :
    w ∈ ofSet F S ↔ w ∈ S := by rfl

@[simp] lemma mem_bot {w : X} : w ∈ (⊥ : F.ComplexBAO) ↔ False := by rfl
@[simp] lemma mem_top {w : X} : w ∈ (⊤ : F.ComplexBAO) ↔ True := by rfl
@[simp, grind =] lemma mem_inf {A B : F.ComplexBAO} {w : X} :
    w ∈ A ⊓ B ↔ w ∈ A ∧ w ∈ B := by rfl
@[simp, grind =] lemma mem_sup {A B : F.ComplexBAO} {w : X} :
    w ∈ A ⊔ B ↔ w ∈ A ∨ w ∈ B := by rfl
@[simp, grind =] lemma mem_compl {A : F.ComplexBAO} {w : X} :
    w ∈ Aᶜ ↔ w ∉ A := by rfl
@[simp, grind =] lemma mem_sInf {S : Set F.ComplexBAO} {w : X} :
    w ∈ sInf S ↔ ∀ A ∈ S, w ∈ A := Set.mem_sInter
@[simp, grind =] lemma mem_sSup {S : Set F.ComplexBAO} {w : X} :
    w ∈ sSup S ↔ ∃ A ∈ S, w ∈ A := Set.mem_sUnion

/-- Operator $\Box_{\mathsf{K}}$ on `F.ComplexBAO` via `SetRel.core`. -/
def boxK (A : F.ComplexBAO) : F.ComplexBAO :=
  ofSet F (F.rel.core (orderIsoSet F A))

/-- Operator $\Box_{\le_1}$ on `F.ComplexBAO` via `SetRel.core`. -/
def boxLe1 (A : F.ComplexBAO) : F.ComplexBAO :=
  ofSet F (F.le1Rel.core (orderIsoSet F A))

/-- Operator $\Box_{\le_2}$ on `F.ComplexBAO` via `SetRel.core`. -/
def boxLe2 (A : F.ComplexBAO) : F.ComplexBAO :=
  ofSet F (F.le2Rel.core (orderIsoSet F A))

/-- Left adjoint $\Diamondblack_{\mathsf{K}}$ on `F.ComplexBAO` via `SetRel.image`. -/
def blackDiamondK (A : F.ComplexBAO) : F.ComplexBAO :=
  ofSet F (F.rel.image (orderIsoSet F A))

@[simp, grind =]
lemma mem_boxK {A : F.ComplexBAO} {w : X} :
    w ∈ A.boxK ↔ ∀ ⦃v⦄, (w, v) ∈ F.rel → v ∈ A := by
  change w ∈ F.rel.core (orderIsoSet F A) ↔ _
  exact SetRel.mem_core

@[simp, grind =]
lemma mem_boxLe1 {A : F.ComplexBAO} {w : X} :
    w ∈ A.boxLe1 ↔ ∀ v, F.le1 w v → v ∈ A := by
  change w ∈ F.le1Rel.core (orderIsoSet F A) ↔ _
  rw [SetRel.mem_core]
  rfl

@[simp, grind =]
lemma mem_boxLe2 {A : F.ComplexBAO} {w : X} :
    w ∈ A.boxLe2 ↔ ∀ v, F.le2 w v → v ∈ A := by
  change w ∈ F.le2Rel.core (orderIsoSet F A) ↔ _
  rw [SetRel.mem_core]
  rfl

@[simp, grind =]
lemma mem_blackDiamondK {A : F.ComplexBAO} {w : X} :
    w ∈ A.blackDiamondK ↔ ∃ x ∈ A, (x, w) ∈ F.rel := by
  change w ∈ F.rel.image (orderIsoSet F A) ↔ _
  exact SetRel.mem_image

/-- `ComplexBAO.blackDiamondK` is left adjoint to `ComplexBAO.boxK`. -/
theorem galoisConnection_blackDiamondK_boxK (F : FMModalFrame X) :
    GaloisConnection (blackDiamondK (F := F)) (boxK (F := F)) :=
  F.rel.image_core_gc

/-- `ComplexBAO.boxK` is completely meet-preserving on `F.ComplexBAO`. -/
theorem boxK_sInf (F : FMModalFrame X) (S : Set F.ComplexBAO) :
    (sInf S).boxK = sInf (boxK '' S) := by
  simpa [sInf_image] using (galoisConnection_blackDiamondK_boxK F).u_sInf (s := S)

/-- Explicit left-adjoint formula for `ComplexBAO.blackDiamondK` (`alem:Diamond:Full`):
$\bigwedge \{B \in \mathbb{B}_{\mathsf{K}} \mid A \le \Box_{\mathsf{K}}(B)\} = R[A]$. -/
theorem sInf_le_boxK_eq_blackDiamondK (F : FMModalFrame X) (A : F.ComplexBAO) :
    sInf {B : F.ComplexBAO | A ≤ B.boxK} = A.blackDiamondK := by
  apply le_antisymm
  · exact sInf_le ((galoisConnection_blackDiamondK_boxK F A A.blackDiamondK).mp le_rfl)
  · exact le_sInf fun _ hB ↦ (galoisConnection_blackDiamondK_boxK F A _).mpr hB

end ComplexBAO

/-- Canonical order-embedding $e : \mathbb{H}_{\mathsf{RO}_{12}} \hookrightarrow \mathcal{P}(X)$.
-/
def ro12Embed (F : FMModalFrame X) : F.toFMFrame.RO12 ↪o Set X where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- Canonical order-embedding $e : \mathbb{H}_{\mathsf{RO}_{12}} \hookrightarrow
F.\mathrm{ComplexBAO}$ into the complex BAO $\mathbb{B}_{\mathsf{K}}$. -/
def ro12EmbedBAO (F : FMModalFrame X) : F.toFMFrame.RO12 ↪o F.ComplexBAO :=
  F.ro12Embed.trans (ComplexBAO.ofSet F).toOrderEmbedding

lemma ro12Embed_def (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12Embed Y = Y.1 := by rfl

@[simp, grind =]
lemma ro12Embed_apply (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12Embed Y = Y.1 := by rfl

@[simp, grind =]
lemma mem_ro12EmbedBAO {F : FMModalFrame X} {Y : F.toFMFrame.RO12} {w : X} :
    w ∈ F.ro12EmbedBAO Y ↔ w ∈ Y.1 := by
  change w ∈ Y.1 ↔ w ∈ Y.1
  rfl

/-- $e : \mathbb{H}_{\mathsf{RO}_{12}} \hookrightarrow \mathcal{P}(X)$ preserves arbitrary
infima. -/
theorem ro12Embed_sInf (F : FMModalFrame X) (S : Set F.toFMFrame.RO12) :
    F.ro12Embed (sInf S) = sInf (F.ro12Embed '' S) := by rfl

/-- $e : \mathbb{H}_{\mathsf{RO}_{12}} \hookrightarrow F.\mathrm{ComplexBAO}$ preserves
arbitrary infima. -/
theorem ro12EmbedBAO_sInf (F : FMModalFrame X) (S : Set F.toFMFrame.RO12) :
    F.ro12EmbedBAO (sInf S) = sInf (F.ro12EmbedBAO '' S) := by
  apply ComplexBAO.ext
  intro x
  rw [mem_ro12EmbedBAO, FMFrame.RO12.sInf_val, ComplexBAO.mem_sInf, Set.mem_sInter]
  constructor
  · rintro h A ⟨Y, hYS, rfl⟩
    exact h Y.1 ⟨Y, hYS, rfl⟩
  · rintro h _ ⟨Y, hYS, rfl⟩
    exact h (F.ro12EmbedBAO Y) ⟨Y, hYS, rfl⟩

/-- Intertwining equation $e \circ \Box_{\mathsf{RO}_{12}} = \Box_{\mathsf{K}} \circ e$ on
`Set X`. -/
theorem ro12Embed_boxRO12 (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12Embed (F.boxRO12 Y) = F.rel.core (F.ro12Embed Y) := by rfl

/-- Intertwining equation on `ComplexBAO`: $e \circ \Box_{\mathsf{RO}_{12}} =
\Box_{\mathsf{K}} \circ e$. -/
theorem ro12EmbedBAO_boxRO12 (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12EmbedBAO (F.boxRO12 Y) = (F.ro12EmbedBAO Y).boxK := by rfl

/-- The refined regular open closure map $c : \mathcal{P}(X) \to \mathbb{H}_{\mathsf{RO}_{12}}$,
defined as the left adjoint $c(A) = \bigwedge \{Y \in \mathbb{H}_{\mathsf{RO}_{12}} \mid
A \subseteq e(Y)\}$. -/
def ro12Closure (F : FMModalFrame X) (A : Set X) : F.toFMFrame.RO12 :=
  sInf {Y : F.toFMFrame.RO12 | A ⊆ F.ro12Embed Y}

/-- Refined regular open closure map $c : \mathbb{B}_{\mathsf{K}} \to \mathbb{H}_{\mathsf{RO}_{12}}$
acting directly on `F.ComplexBAO`. -/
def ro12ClosureBAO (F : FMModalFrame X) (A : F.ComplexBAO) : F.toFMFrame.RO12 :=
  F.ro12Closure (ComplexBAO.orderIsoSet F A)

/-- Definitional expansion of `FMModalFrame.ro12Closure`. -/
lemma ro12Closure_def (F : FMModalFrame X) (A : Set X) :
    F.ro12Closure A = sInf {Y : F.toFMFrame.RO12 | A ⊆ F.ro12Embed Y} := by rfl

/-- `ro12Closure` is left adjoint to `ro12Embed`. -/
theorem galoisConnection_ro12Closure_ro12Embed (F : FMModalFrame X) :
    GaloisConnection F.ro12Closure F.ro12Embed := by
  intro A Y
  constructor
  · intro h a ha
    have hmem : a ∈ (F.ro12Closure A).1 := by
      rw [ro12Closure_def, FMFrame.RO12.sInf_val]
      rintro _ ⟨Z, hZ, rfl⟩
      exact hZ ha
    exact h hmem
  · intro h
    exact sInf_le h

/-- `ro12ClosureBAO` is left adjoint to `ro12EmbedBAO`. -/
theorem galoisConnection_ro12ClosureBAO_ro12EmbedBAO (F : FMModalFrame X) :
    GaloisConnection F.ro12ClosureBAO F.ro12EmbedBAO :=
  fun A Y ↦ F.galoisConnection_ro12Closure_ro12Embed (ComplexBAO.orderIsoSet F A) Y

/-- Every subset is contained in its refined regular open closure: $A \subseteq e(c(A))$. -/
lemma subset_ro12Closure (F : FMModalFrame X) (A : Set X) :
    A ⊆ (F.ro12Closure A).1 :=
  (F.galoisConnection_ro12Closure_ro12Embed A (F.ro12Closure A)).mp le_rfl

/-- `ro12Closure` fixes refined regular open sets: $c(Y) = Y$. -/
@[simp, grind =]
theorem ro12Closure_val (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12Closure Y.1 = Y := by
  apply le_antisymm
  · exact (F.galoisConnection_ro12Closure_ro12Embed _ _).mpr le_rfl
  · exact F.subset_ro12Closure Y.1

/-- `ro12Closure` fixes refined regular open sets: $c(e(Y)) = Y$. -/
@[grind =]
theorem ro12Closure_ro12Embed (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.ro12Closure (F.ro12Embed Y) = Y := by
  rw [ro12Embed_apply, ro12Closure_val]

/-- Explicit formula: $c(A) = \mathsf{I}_1 \mathsf{C}_2(\uparrow_1 A)$ for every subset
$A \subseteq X$. -/
theorem ro12Closure_val_eq_ro12Op_up1 (F : FMModalFrame X) (A : Set X) :
    (F.ro12Closure A).1 = F.toFMFrame.toRefinedBitopSpace.ro12Op (F.toFMFrame.up1 A) := by
  have hup_open : F.toFMFrame.toRefinedBitopSpace.top1.IsOpen (F.toFMFrame.up1 A) := by
    rw [FMFrame.toRefinedBitopSpace_top1, FMFrame.isOpen_top1_iff]
    intro x y hxy hx
    rw [FMFrame.mem_up1] at hx ⊢
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, F.le1_trans hax hxy⟩
  have hro : F.toFMFrame.toRefinedBitopSpace.IsRO12
      (F.toFMFrame.toRefinedBitopSpace.ro12Op (F.toFMFrame.up1 A)) :=
    (RefinedBitopSpace.isRO12_iff _ _).mpr (F.toFMFrame.toRefinedBitopSpace.ro12Op_idem _).symm
  let Z : F.toFMFrame.RO12 := ⟨_, hro⟩
  have hAZ : A ⊆ Z.1 := fun a ha ↦
    F.toFMFrame.toRefinedBitopSpace.subset_ro12Op_of_isOpen1 hup_open
      (FMFrame.mem_up1.mpr ⟨a, ha, F.le1_refl a⟩)
  apply Set.Subset.antisymm
  · exact (F.galoisConnection_ro12Closure_ro12Embed A Z).mpr hAZ
  · have hup_sub : F.toFMFrame.up1 A ⊆ (F.ro12Closure A).1 := by
      intro z hz
      rw [FMFrame.mem_up1] at hz
      obtain ⟨a, ha, haz⟩ := hz
      exact F.toFMFrame.isUpper1_of_isRO12 (F.ro12Closure A).2 haz (F.subset_ro12Closure A ha)
    exact F.toFMFrame.ro12Op_subset_of_subset (F.ro12Closure A).2 hup_sub

/-- For any $\le_1$-upset $Y \subseteq X$, $c(Y) = \mathsf{I}_1 \mathsf{C}_2(Y)$. -/
theorem ro12Closure_val_eq_ro12Op_of_isUpper1 (F : FMModalFrame X) {Y : Set X}
    (hY : ∀ ⦃x y : X⦄, F.le1 x y → x ∈ Y → y ∈ Y) :
    (F.ro12Closure Y).1 = F.toFMFrame.toRefinedBitopSpace.ro12Op Y := by
  have hup : F.toFMFrame.up1 Y = Y := by
    ext z
    simp only [FMFrame.mem_up1]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hY hyz hy, fun hz ↦ ⟨z, hz, F.le1_refl z⟩⟩
  rw [F.ro12Closure_val_eq_ro12Op_up1, hup]

/-- Relational membership characterization of $c(A)$:
$w \in c(A) \iff \forall v \ge_1 w,\ \exists u \ge_2 v,\ \exists z' \le_1 u,\ z' \in A$. -/
theorem mem_ro12Closure_iff (F : FMModalFrame X) (A : Set X) (w : X) :
    w ∈ (F.ro12Closure A).1 ↔
      ∀ v, F.le1 w v → ∃ u, F.le2 v u ∧ ∃ z', F.le1 z' u ∧ z' ∈ A := by
  rw [F.ro12Closure_val_eq_ro12Op_up1, F.toFMFrame.mem_ro12Op_up1_iff]

/-- Relational membership characterization of the singleton closure $c(\{i\})$:
$w \in c(\{i\}) \iff \forall v \ge_1 w,\ \exists u \ge_2 v,\ i \le_1 u$. -/
theorem mem_ro12Closure_singleton_iff (F : FMModalFrame X) (i w : X) :
    w ∈ (F.ro12Closure {i}).1 ↔ ∀ v, F.le1 w v → ∃ u, F.le2 v u ∧ F.le1 i u := by
  rw [F.mem_ro12Closure_iff]
  simp only [Set.mem_singleton_iff, exists_eq_right]

/-- The set of nominal elements $\mathsf{Nom}(\mathbb{H}_{\mathsf{RO}_{12}}) =
\{c(\{x\}) \mid x \in X\}$. -/
def nomSet (F : FMModalFrame X) : Set F.toFMFrame.RO12 :=
  {Z | ∃ x : X, Z = F.ro12Closure {x}}

/-- Definitional expansion of `FMModalFrame.nomSet`. -/
lemma nomSet_def (F : FMModalFrame X) :
    F.nomSet = {Z | ∃ x : X, Z = F.ro12Closure {x}} := by rfl

@[simp, grind =]
lemma mem_nomSet (F : FMModalFrame X) (Z : F.toFMFrame.RO12) :
    Z ∈ F.nomSet ↔ ∃ x : X, Z = F.ro12Closure {x} := by rfl

/-- Every refined regular open set $Y$ is the join in $\mathbb{H}_{\mathsf{RO}_{12}}$ of the
singleton closures $\{c(\{x\}) \mid x \in Y\}$. -/
theorem ro12_eq_sSup_singletonClosures (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    Y = sSup {Z : F.toFMFrame.RO12 | ∃ x ∈ Y.1, Z = F.ro12Closure {x}} := by
  apply le_antisymm
  · intro x hx
    have hle : F.ro12Closure {x} ≤
        sSup {Z : F.toFMFrame.RO12 | ∃ x ∈ Y.1, Z = F.ro12Closure {x}} :=
      le_sSup ⟨x, hx, rfl⟩
    exact hle (F.subset_ro12Closure {x} rfl)
  · refine sSup_le ?_
    rintro Z ⟨x, hx, rfl⟩
    exact (F.galoisConnection_ro12Closure_ro12Embed {x} Y).mpr
      (Set.singleton_subset_iff.mpr hx)

/-- Every refined regular open set $Y$ is the join in $\mathbb{H}_{\mathsf{RO}_{12}}$ of all
nominal elements below it. -/
theorem ro12_eq_sSup_nomBelow (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    Y = sSup {Z : F.toFMFrame.RO12 | Z ∈ F.nomSet ∧ Z ≤ Y} := by
  apply le_antisymm
  · calc Y
      _ = sSup {Z : F.toFMFrame.RO12 | ∃ x ∈ Y.1, Z = F.ro12Closure {x}} :=
        F.ro12_eq_sSup_singletonClosures Y
      _ ≤ sSup {Z : F.toFMFrame.RO12 | Z ∈ F.nomSet ∧ Z ≤ Y} := by
        refine sSup_le ?_
        rintro Z ⟨x, hx, rfl⟩
        exact le_sSup ⟨⟨x, rfl⟩,
          (F.galoisConnection_ro12Closure_ro12Embed {x} Y).mpr
            (Set.singleton_subset_iff.mpr hx)⟩
  · refine sSup_le ?_
    rintro Z ⟨_, hZY⟩
    exact hZY

/-- The black diamond $\Diamondblack_{\mathsf{RO}_{12}}$ on $\mathbb{H}_{\mathsf{RO}_{12}}$,
defined as the left adjoint of $\Box_{\mathsf{RO}_{12}}$:
$\Diamondblack_{\mathsf{RO}_{12}}(Y) = \bigwedge \{Z \in \mathbb{H}_{\mathsf{RO}_{12}} \mid
Y \le \Box_{\mathsf{RO}_{12}}(Z)\}$. -/
def blackDiamondRO12 (F : FMModalFrame X) (Y : F.toFMFrame.RO12) : F.toFMFrame.RO12 :=
  sInf {Z : F.toFMFrame.RO12 | Y ≤ F.boxRO12 Z}

/-- Definitional expansion of `FMModalFrame.blackDiamondRO12`. -/
lemma blackDiamondRO12_def (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.blackDiamondRO12 Y = sInf {Z : F.toFMFrame.RO12 | Y ≤ F.boxRO12 Z} := by rfl

/-- Adjunction property: $\Diamondblack_{\mathsf{RO}_{12}}$ is left adjoint to
$\Box_{\mathsf{RO}_{12}}$. -/
theorem galoisConnection_blackDiamondRO12_boxRO12 (F : FMModalFrame X) :
    GaloisConnection F.blackDiamondRO12 F.boxRO12 := by
  intro Y Z
  constructor
  · intro h
    have hYle : Y ≤ F.boxRO12 (F.blackDiamondRO12 Y) := by
      rw [blackDiamondRO12_def]
      have hmult := (HeytingAlgebraWithOp.isCompletelyMultiplicative_iff_sInf _).mp
        F.isCompletelyMultiplicative_toHeytingAlgebraWithOp
        {W : F.toFMFrame.RO12 | Y ≤ F.boxRO12 W}
      change Y ≤ F.toHeytingAlgebraWithOp.box (sInf {W | Y ≤ F.boxRO12 W})
      rw [hmult]
      refine le_sInf ?_
      rintro _ ⟨W, hW, rfl⟩
      exact hW
    exact hYle.trans (F.toHeytingAlgebraWithOp.box_mono h)
  · intro h
    exact sInf_le h

/-- $\Diamondblack_{\mathsf{RO}_{12}}(Y) = c(R[Y])$. -/
theorem blackDiamondRO12_eq_closure_image (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.blackDiamondRO12 Y = F.ro12Closure (F.rel.image (F.ro12Embed Y)) := by
  have hcomp : GaloisConnection (F.ro12Closure ∘ F.rel.image ∘ F.ro12Embed) F.boxRO12 := by
    intro A B
    change F.ro12Closure (F.rel.image (F.ro12Embed A)) ≤ B ↔ A ≤ F.boxRO12 B
    rw [F.galoisConnection_ro12Closure_ro12Embed, F.rel.image_core_gc,
      ← F.ro12Embed_boxRO12]
    rfl
  exact F.galoisConnection_blackDiamondRO12_boxRO12.l_unique hcomp (fun _ ↦ rfl)

/-- On `ComplexBAO`: $\Diamondblack_{\mathsf{RO}_{12}}(Y) =
(c \circ \Diamondblack_{\mathsf{K}} \circ e)(Y)$. -/
theorem blackDiamondRO12_eq_closureBAO_image (F : FMModalFrame X) (Y : F.toFMFrame.RO12) :
    F.blackDiamondRO12 Y = F.ro12ClosureBAO (ComplexBAO.blackDiamondK (F.ro12EmbedBAO Y)) :=
  F.blackDiamondRO12_eq_closure_image Y

/-- Relational membership characterization of $\Diamondblack_{\mathsf{RO}_{12}}(Y)$:
$w \in \Diamondblack_{\mathsf{RO}_{12}}(Y) \iff
\forall v \ge_1 w,\ \exists u \ge_2 v,\ \exists t \le_1 u,\ \exists s,\ R s t \land s \in Y$. -/
theorem mem_blackDiamondRO12_iff (F : FMModalFrame X) (Y : F.toFMFrame.RO12) (w : X) :
    w ∈ (F.blackDiamondRO12 Y).1 ↔
      ∀ v, F.le1 w v → ∃ u, F.le2 v u ∧ ∃ t, F.le1 t u ∧ ∃ s, (s, t) ∈ F.rel ∧ s ∈ Y.1 := by
  rw [F.blackDiamondRO12_eq_closure_image, F.mem_ro12Closure_iff]
  simp only [ro12Embed_apply, SetRel.mem_image]
  constructor
  · intro h v hv
    obtain ⟨u, hvu, t, htu, s, hs, hst⟩ := h v hv
    exact ⟨u, hvu, t, htu, s, hst, hs⟩
  · intro h v hv
    obtain ⟨u, hvu, t, htu, s, hst, hs⟩ := h v hv
    exact ⟨u, hvu, t, htu, s, hs, hst⟩

end FMModalFrame

end Papers.arxiv_2210_02216
