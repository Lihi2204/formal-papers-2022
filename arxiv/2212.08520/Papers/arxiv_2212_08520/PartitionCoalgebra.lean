module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.CoalgebraEquivalence
public import Papers.arxiv_2212_08520.PartitionCategories

/-!
# Centered $L$-Fuzzy Partition Spaces, Induced $T_1$-Coalgebras, and $(T_2, T_3)$-Dialgebras

This module formalizes the centered $L$-fuzzy partition category $\mathbf{FPS^1}$, the direct upper
$F$-transform operator $F^\uparrow_{X, \mathcal{P}'_X}$, the induced $T_1$-coalgebras and
$(T_2, T_3)$-dialgebras, the partition-to-coalgebra/dialgebra functors $F$ and $F'$, and the
commutative triangle $T \circ F = F'$ from Section 5 (lines 536–545, 585–606, 647–668, and 744–761)
of Abha Tripathi and S. P. Tiwari, *On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy
closure system spaces and coalgebras (dialgebras)* (`arXiv:2212.08520v1`), under standard Lean
axioms:

1. **Category $\mathbf{FPS^1}$ and direct upper $F$-transform**
   (`CenteredLFuzzyPartitionSpace`): spaces $(X, \mathcal{P}'_X)$ indexed by $J = X$ with
   $\xi = \mathrm{id}_X$ (`part x z = 1 ↔ z = x`), embedding into `LFuzzyPartitionSpace L` and
   `IdxLFuzzyPartitionSpace L` (`fps1ToIdxFpsFunctor`), operator `directUpperFOp`, and
   existential-scale pullback and pushforward bounds (lines 543–544).
2. **Induced coalgebras/dialgebras, `[0, 1]` counterexamples, and repaired functors $F, F'$**:
   induced monotone coalgebras and dialgebras (lines 585, 647), counterexamples on `unitInterval`
   for $0 < l < 1$, strict $l = 1$ functors on `StrictCenteredLFuzzyPartitionSpace`, and
   positively graded functors on full `CenteredLFuzzyPartitionSpace` ($l > \bot$).
3. **Commutative triangle $T \circ F = F'$ and intended-domain non-vacuity**: definitional
   commutativity of Proposition 5.16 (`\label{com}`) in both strict and graded settings,
   compatibility with `monoCoaDiaAdjunction`, and a `[0, 1]`-valued witness on `Bool`.

## Source correspondence

- **Category $\mathbf{FPS^1}$ and $F^\uparrow_{X, \mathcal{P}'_X}$ (Section 5, lines 538–545)**:
  `CenteredLFuzzyPartitionSpace`, `toLFuzzyPartitionSpace`, `indexMap_toLFuzzyPartitionSpace`,
  `Hom`, `instCategory`, `fps1ToIdxFpsFunctor` (Definition 3.2 / `\label{par}` with $\phi = \psi$),
  `directUpperFOp` (line 539), `Hom.exists_directUpperFOp_zadehPull_le`,
  `Hom.exists_directUpperFOp_zadehPush_le` (`\label{1}`, `\label{11}`; see `Source notes`), and
  `not_forall_scale_directUpperFOp_{zadehPull,zadehPush}_le_unitInterval`.
- **Induced $T_1$-coalgebras and functor $F$ (Propositions 5.3 `\label{T_1fp}`, 5.4,
  lines 585–606)**: `toT1Coalgebra`, `toMonoT1Coalgebra`, `toGradedT1Coalgebra`,
  `toGradedMonoT1Coalgebra`, `boolHalfCenteredPartition`, `boolQuarterCenteredPartition`,
  `boolHalfToQuarterHom`, `exists_fps1Hom_not_coaHom_unitInterval`, `strictFps1ToMonoCoaFunctor`,
  `strictFps1ToCoaFunctor`, `fps1ToGradedMonoCoaFunctor`, `fps1ToGradedCoaFunctor`.
- **Induced $(T_2, T_3)$-dialgebras and functor $F'$ (Propositions 5.8 `\label{T_2fp}`, 5.9,
  lines 647–668)**: `toT2T3Dialgebra`, `toMonoT2T3Dialgebra`, `toGradedT2T3Dialgebra`,
  `toGradedMonoT2T3Dialgebra`, `exists_fps1Hom_not_diaHom_unitInterval`,
  `StrictCenteredLFuzzyPartitionSpace`, `strictFps1ToFps1Functor`, `strictFps1ToMonoDiaFunctor`,
  `strictFps1ToDiaFunctor`, `fps1ToGradedMonoDiaFunctor`, `fps1ToGradedDiaFunctor`.
- **Commutative triangle $T \circ F = F'$ and non-vacuity (Proposition 5.16 `\label{com}`, Figure 4
  `\label{fig,6}`, lines 744–761)**: `strictFps1ToMonoCoaFunctor_comp_monoCoaToDiaFunctor`,
  `strictFps1ToMonoDiaFunctor_comp_monoDiaToCoaFunctor`,
  `fps1ToGradedMonoCoaFunctor_comp_gradedMonoCoaToDiaFunctor`,
  `fps1ToGradedMonoDiaFunctor_comp_gradedMonoDiaToCoaFunctor`,
  `monoCoaDiaAdjunction_homEquiv_strictFps1`, `monoCoaDiaAdjunction_homEquiv_symm_strictFps1`,
  `boolQuarterSymStrictPartition`, `boolHalfSymStrictPartition`, `boolSwapStrictHom`,
  `boolSwapStrictHom_triangle_and_adjunction`,
  `exists_strictFps1Hom_triangle_adjunction_unitInterval`.

## Source notes

- **Lines 541–545 (inequalities (i) and (ii))**: line 541 quantifies over all $l \in L \setminus 0$
  rather than carrying the existential witness $l > 0$ from Definition 3.2 (`\label{par}`). On
  `[0, 1]`, the identity map from $A_{\mathrm{false}} = (1, 1/2), A_{\mathrm{true}} = (0, 1)$ to
  $B_{\mathrm{false}} = (1, 1/4), B_{\mathrm{true}} = (0, 1)$ is valid at $l = 1/2$ yet fails both
  (i) and (ii) at $l = 1$ (`not_forall_scale_directUpperFOp_zadehPull_le_unitInterval`,
  `not_forall_scale_directUpperFOp_zadehPush_le_unitInterval`).
- **Propositions 5.3 (`\label{T_1fp}`), 5.4, 5.8 (`\label{T_2fp}`), and 5.9 (lines 586–606,
  648–668)**: specializing (i) and (ii) to $l = 1$ on lines 595–596 and 659–660 fails on `[0, 1]`
  at $l = 1/2$ (`exists_fps1Hom_not_coaHom_unitInterval`,
  `exists_fps1Hom_not_diaHom_unitInterval`). Restricting to $l = 1$
  (`StrictCenteredLFuzzyPartitionSpace`) or grading coalgebra/dialgebra morphisms by $l > \bot$
  (`GradedMonoT1Coalgebra`, `GradedMonoT2T3Dialgebra`) restores both functors and $T \circ F = F'$.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

universe u

/-! ### 1. Centered $L$-Fuzzy Partition Spaces and the Category `FPS¹` -/

/-- A centered space `(X, P'_X)` with an $L$-fuzzy partition indexed by `carrier` itself (`J = X`)
whose core-index map is the identity (`part x z = 1 ↔ z = x`), i.e., `z ∈ core(A_x) ↔ z = x`. -/
@[ext] structure CenteredLFuzzyPartitionSpace (L : Type u) [CompleteLattice L] [One L] where
  /-- The underlying carrier set `X`, serving also as the partition index set `J = X`. -/
  carrier : Type u
  /-- The centered family `x ↦ A_x` of $L$-fuzzy partition blocks on `carrier`. -/
  part : carrier → FuzzySet.LFuzzySet L carrier
  /-- Centered core condition `ξ = id_X`: `A_x(z) = 1` holds if and only if `z = x`. -/
  part_eq_one_iff : ∀ x z : carrier, part x z = 1 ↔ z = x

namespace CenteredLFuzzyPartitionSpace

section Basic

variable {L : Type u} [CompleteLattice L] [One L] (P : CenteredLFuzzyPartitionSpace.{u} L)

/-- Every point `x` has membership degree `1` in its own centered block `P.part x`. -/
@[simp, grind =] theorem part_self (x : P.carrier) : P.part x x = 1 :=
  (P.part_eq_one_iff x x).mpr rfl

/-- Off the diagonal (`z ≠ x`), `P.part x z` is distinct from `1`. -/
theorem part_ne_one_of_ne {x z : P.carrier} (h : z ≠ x) : P.part x z ≠ 1 :=
  fun h1 ↦ h ((P.part_eq_one_iff x z).mp h1)

/-- The crisp core of each block `P.part x` in a centered $L$-fuzzy partition space is `{x}`. -/
@[simp] theorem fuzzyCore_part (x : P.carrier) : fuzzyCore (P.part x) = {x} := by
  ext z; rw [mem_fuzzyCore_iff, P.part_eq_one_iff, Set.mem_singleton_iff]

/-- Canonical `LFuzzyPartitionSpace` underlying a centered $L$-fuzzy partition space, with
`idx = carrier`. -/
@[expose] def toLFuzzyPartitionSpace : LFuzzyPartitionSpace.{u, u} L where
  carrier := P.carrier
  idx := P.carrier
  part := P.part
  normal x := isNormalFuzzySet_iff.mpr ⟨x, mem_fuzzyCore_iff.mpr (P.part_self x)⟩
  unique_core z := ⟨z, mem_fuzzyCore_iff.mpr (P.part_self z),
    fun x hx ↦ ((P.part_eq_one_iff x z).mp (mem_fuzzyCore_iff.mp hx)).symm⟩

/-- Definitional unfolding of `CenteredLFuzzyPartitionSpace.toLFuzzyPartitionSpace`. -/
lemma toLFuzzyPartitionSpace_def :
    P.toLFuzzyPartitionSpace =
      ⟨P.carrier, P.carrier, P.part,
        fun x ↦ isNormalFuzzySet_iff.mpr ⟨x, mem_fuzzyCore_iff.mpr (P.part_self x)⟩,
        fun z ↦ ⟨z, mem_fuzzyCore_iff.mpr (P.part_self z),
          fun x hx ↦ ((P.part_eq_one_iff x z).mp (mem_fuzzyCore_iff.mp hx)).symm⟩⟩ := rfl

@[simp, grind =] lemma toLFuzzyPartitionSpace_carrier :
    P.toLFuzzyPartitionSpace.carrier = P.carrier := rfl
@[simp, grind =] lemma toLFuzzyPartitionSpace_idx :
    P.toLFuzzyPartitionSpace.idx = P.carrier := rfl
@[simp, grind =] lemma toLFuzzyPartitionSpace_part :
    P.toLFuzzyPartitionSpace.part = P.part := rfl

/-- The core-index map `ξ : X → X` of `P.toLFuzzyPartitionSpace` is the identity `ξ(x) = x`. -/
@[simp, grind =] theorem indexMap_toLFuzzyPartitionSpace (x : P.carrier) :
    P.toLFuzzyPartitionSpace.indexMap x = x :=
  P.toLFuzzyPartitionSpace.indexMap_eq_iff.mpr (P.part_self x)

/-- The partition relation induced by `P.toLFuzzyPartitionSpace` coincides with `P.part`. -/
@[simp, grind =] theorem partitionRel_toLFuzzyPartitionSpace (x z : P.carrier) :
    P.toLFuzzyPartitionSpace.partitionRel x z = P.part x z := by
  refine (LFuzzyPartitionSpace.partitionRel_apply P.toLFuzzyPartitionSpace x z).trans ?_
  change P.part (P.toLFuzzyPartitionSpace.indexMap x) z = P.part x z
  rw [P.indexMap_toLFuzzyPartitionSpace]

end Basic

/-- An `FPS¹`-morphism `(φ, φ, W)` between centered $L$-fuzzy partition spaces `P` and `Q`,
consisting of a carrier/index map `toFun : P.carrier → Q.carrier` and a block relation `rel`
containing the graph of `toFun` and witnessing a positive scaling bound
`P.part x z * l ≤ Q.part (toFun x) (toFun z)`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (P Q : CenteredLFuzzyPartitionSpace.{u} L) where
  /-- The underlying carrier and block-index function `φ : X → Y`. -/
  toFun : P.carrier → Q.carrier
  /-- The block relation `W ⊆ P'_X × P'_Y`. -/
  rel : Set (P.toLFuzzyPartitionSpace.partSet × Q.toLFuzzyPartitionSpace.partSet)
  /-- Every centered pair `(A_x, B_{φ(x)})` belongs to `rel`. -/
  graph_mem : ∀ x : P.carrier,
    (P.toLFuzzyPartitionSpace.partMem x, Q.toLFuzzyPartitionSpace.partMem (toFun x)) ∈ rel
  /-- Existence of `⊥ < l` bounding `P.part x z * l ≤ Q.part (toFun x) (toFun z)`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧ ∀ z x : P.carrier, P.part x z * l ≤ Q.part (toFun x) (toFun z)

namespace Hom

section QuantaleAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  {P Q : CenteredLFuzzyPartitionSpace.{u} L}

/-- Residuated form of `CenteredLFuzzyPartitionSpace.Hom.exists_scale`. -/
theorem exists_scale_rightMulResiduation (m : Hom P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ z x : P.carrier, P.part x z ≤ l ⇨ᵣ Q.part (m.toFun x) (m.toFun z) :=
  let ⟨l, hl, hle⟩ := m.exists_scale
  ⟨l, hl, fun z x ↦ le_rightMulResiduation_iff.mpr (hle z x)⟩

/-- Underlying `FPMap` `(φ, φ, W)` of a centered partition morphism `m : Hom P Q`. -/
@[expose] def toFPMap (m : Hom P Q) : FPMap P.toLFuzzyPartitionSpace Q.toLFuzzyPartitionSpace :=
  ⟨m.toFun, m.toFun, m.rel, m.graph_mem, m.exists_scale⟩

/-- Definitional unfolding of `CenteredLFuzzyPartitionSpace.Hom.toFPMap`. -/
lemma toFPMap_def (m : Hom P Q) :
    m.toFPMap = ⟨m.toFun, m.toFun, m.rel, m.graph_mem, m.exists_scale⟩ := rfl

@[simp, grind =] lemma toFPMap_toFun (m : Hom P Q) : m.toFPMap.toFun = m.toFun := rfl
@[simp, grind =] lemma toFPMap_idxMap (m : Hom P Q) : m.toFPMap.idxMap = m.toFun := rfl
@[simp, grind =] lemma toFPMap_rel (m : Hom P Q) : m.toFPMap.rel = m.rel := rfl

/-- Every `FPS¹`-morphism is automatically index-compatible (`ξ_Q ∘ φ = φ = φ ∘ ξ_P`), even for
strictly sub-unit scales `0 < l < 1`. -/
theorem isIndexCompatible_toFPMap (m : Hom P Q) : m.toFPMap.IsIndexCompatible :=
  FPMap.isIndexCompatible_iff.mpr <| funext fun x : P.carrier ↦
    (Q.indexMap_toLFuzzyPartitionSpace (m.toFun x)).trans
      (congr_arg m.toFun (P.indexMap_toLFuzzyPartitionSpace x)).symm

/-- Identity `FPS¹`-morphism on `P` over a nontrivial integral commutative quantale. -/
@[expose] def id [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) : Hom P P where
  toFun := _root_.id
  rel := {p | p.1 = p.2}
  graph_mem _ := rfl
  exists_scale := ⟨1, bot_lt_one, fun _ _ ↦ by rw [mul_one]; exact le_rfl⟩

/-- Composition of two `FPS¹`-morphisms over a commutative quantale without bottom divisors. -/
@[expose] def comp [Fact (MultiplicativeLattice.IsDomain L)]
    {P Q R : CenteredLFuzzyPartitionSpace.{u} L} (f : Hom P Q) (g : Hom Q R) : Hom P R where
  toFun := g.toFun ∘ f.toFun
  rel := relComp f.rel g.rel
  graph_mem x := ⟨Q.toLFuzzyPartitionSpace.partMem (f.toFun x), f.graph_mem x,
    g.graph_mem (f.toFun x)⟩
  exists_scale :=
    let ⟨l₁, hl₁, h₁⟩ := f.exists_scale
    let ⟨l₂, hl₂, h₂⟩ := g.exists_scale
    ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun z x ↦ by
      rw [← mul_assoc]
      exact (mul_le_mul_left (h₁ z x) l₂).trans (h₂ (f.toFun z) (f.toFun x))⟩

@[simp] lemma toFPMap_id [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) :
    (Hom.id P).toFPMap = FPMap.id P.toLFuzzyPartitionSpace := rfl
@[simp] lemma toFPMap_comp [Fact (MultiplicativeLattice.IsDomain L)]
    {P Q R : CenteredLFuzzyPartitionSpace.{u} L} (f : Hom P Q) (g : Hom Q R) :
    (f.comp g).toFPMap = f.toFPMap.comp g.toFPMap := rfl
@[simp] lemma id_comp [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] (f : Hom P Q) :
    (Hom.id P).comp f = f :=
  Hom.ext rfl (congr_arg FPMap.rel f.toFPMap.id_comp)
@[simp] lemma comp_id [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] (f : Hom P Q) :
    f.comp (Hom.id Q) = f :=
  Hom.ext rfl (congr_arg FPMap.rel f.toFPMap.comp_id)
lemma comp_assoc [Fact (MultiplicativeLattice.IsDomain L)]
    {P Q R S : CenteredLFuzzyPartitionSpace.{u} L} (f : Hom P Q) (g : Hom Q R) (h : Hom R S) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext rfl (congr_arg FPMap.rel (f.toFPMap.comp_assoc g.toFPMap h.toFPMap))

end QuantaleAPI

end Hom

/-- Centered $L$-fuzzy partition spaces and their `FPS¹`-morphisms form a category. -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Category (CenteredLFuzzyPartitionSpace.{u} L) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
  {P Q R : CenteredLFuzzyPartitionSpace.{u} L}

@[ext] lemma hom_ext {f g : P ⟶ Q} (h₁ : f.toFun = g.toFun) (h₂ : f.rel = g.rel) : f = g :=
  Hom.ext h₁ h₂
@[simp, grind =] lemma id_toFun (P : CenteredLFuzzyPartitionSpace.{u} L) :
    (𝟙 P : P ⟶ P).toFun = _root_.id := rfl
@[simp, grind =] lemma id_rel (P : CenteredLFuzzyPartitionSpace.{u} L) :
    (𝟙 P : P ⟶ P).rel = {p | p.1 = p.2} := rfl
@[simp, grind =] lemma comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
@[simp, grind =] lemma comp_rel (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).rel = relComp f.rel g.rel := rfl

end CategoryAPI

/-- The direct upper $F$-transform operator $F^\uparrow_{X, \mathcal{P}'_X} : L^X \to L^X$ on a
centered $L$-fuzzy partition space `P`, sending `f` and `x` to
`P.toLFuzzyPartitionSpace.upperFTransform x f`. -/
@[expose] def directUpperFOp {L : Type u} [CompleteLattice L] [Mul L] [One L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) (f : FuzzySet.LFuzzySet L P.carrier) :
    FuzzySet.LFuzzySet L P.carrier :=
  ⟨fun x ↦ P.toLFuzzyPartitionSpace.upperFTransform x f⟩

/-- Definitional unfolding of `CenteredLFuzzyPartitionSpace.directUpperFOp`. -/
lemma directUpperFOp_def {L : Type u} [CompleteLattice L] [Mul L] [One L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.directUpperFOp f = ⟨fun x ↦ P.toLFuzzyPartitionSpace.upperFTransform x f⟩ := rfl

@[simp, grind =] lemma directUpperFOp_apply {L : Type u} [CompleteLattice L] [Mul L] [One L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) (f : FuzzySet.LFuzzySet L P.carrier)
    (x : P.carrier) :
    P.directUpperFOp f x = P.toLFuzzyPartitionSpace.upperFTransform x f := rfl

/-- `P.directUpperFOp` coincides with the relational upper approximation
`upperApprox (fun x z ↦ P.part x z)`. -/
theorem directUpperFOp_eq_upperApprox {L : Type u} [CompleteLattice L] [Mul L] [One L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.directUpperFOp f = upperApprox (fun x z ↦ P.part x z) f := by
  ext x
  rw [P.directUpperFOp_apply f x,
    LFuzzyPartitionSpace.upperFTransform_apply P.toLFuzzyPartitionSpace x f,
    upperApprox_apply]
  rfl

/-- Monotonicity of the direct upper $F$-transform operator `P.directUpperFOp`. -/
theorem directUpperFOp_mono {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (P : CenteredLFuzzyPartitionSpace.{u} L) : Monotone P.directUpperFOp :=
  fun _ _ hfg x ↦ P.toLFuzzyPartitionSpace.upperFTransform_mono x hfg

/-- Evaluating `P.directUpperFOp` on the crisp indicator of `{z}` recovers `P.part x z`. -/
theorem directUpperFOp_crispIndicator_singleton {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] (P : CenteredLFuzzyPartitionSpace.{u} L) (z x : P.carrier) :
    P.directUpperFOp (crispIndicator (L := L) {z}) x = P.part x z := by
  rw [directUpperFOp_apply]
  exact P.toLFuzzyPartitionSpace.upperFTransform_crispIndicator_singleton x z

/-- Existential-scale pullback bound for `directUpperFOp` along any `FPS¹`-morphism `m`:
there exists `⊥ < l` such that
`P.directUpperFOp (zadehPull m.toFun g) x * l ≤ zadehPull m.toFun (Q.directUpperFOp g) x`. -/
theorem Hom.exists_directUpperFOp_zadehPull_le {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {P Q : CenteredLFuzzyPartitionSpace.{u} L} (m : Hom P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (x : P.carrier) (g : FuzzySet.LFuzzySet L Q.carrier),
      P.directUpperFOp (zadehPull m.toFun g) x * l ≤ zadehPull m.toFun (Q.directUpperFOp g) x :=
  m.toFPMap.exists_upperFTransform_zadehPull_le

/-- Existential-scale pushforward bound for `directUpperFOp` along any `FPS¹`-morphism `m`:
there exists `⊥ < l` such that
`P.directUpperFOp f x * l ≤ zadehPull m.toFun (Q.directUpperFOp (zadehPush m.toFun f)) x`. -/
theorem Hom.exists_directUpperFOp_zadehPush_le {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {P Q : CenteredLFuzzyPartitionSpace.{u} L} (m : Hom P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (x : P.carrier) (f : FuzzySet.LFuzzySet L P.carrier),
      P.directUpperFOp f x * l ≤
        zadehPull m.toFun (Q.directUpperFOp (zadehPush m.toFun f)) x :=
  m.toFPMap.exists_upperFTransform_zadehPush_le

end CenteredLFuzzyPartitionSpace

/-- Canonical faithful functor embedding `CenteredLFuzzyPartitionSpace L` (`FPS¹`) into the
index-compatible partition category `IdxLFuzzyPartitionSpace L`. -/
@[simps, expose] def fps1ToIdxFpsFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    CenteredLFuzzyPartitionSpace.{u} L ⥤ IdxLFuzzyPartitionSpace.{u, u} L where
  obj P := ⟨P.toLFuzzyPartitionSpace⟩
  map m := ⟨m.toFPMap, m.isIndexCompatible_toFPMap⟩
  map_id _ := IdxLFuzzyPartitionSpace.hom_ext rfl
  map_comp _ _ := IdxLFuzzyPartitionSpace.hom_ext rfl

/-- `fps1ToIdxFpsFunctor` is a faithful functor. -/
instance instFaithfulFps1ToIdxFpsFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    (fps1ToIdxFpsFunctor (L := L)).Faithful where
  map_injective h :=
    let hm := congr_arg IdxLFuzzyPartitionSpace.Hom.map h
    CenteredLFuzzyPartitionSpace.hom_ext (congr_arg FPMap.toFun hm) (congr_arg FPMap.rel hm)

/-! ### 2. Induced $T_1$-Coalgebras and $(T_2, T_3)$-Dialgebras, Counterexamples, and Functors -/

namespace CenteredLFuzzyPartitionSpace

section InducedUngradedAndGraded
variable {L : Type u} [CompleteLattice L] [Mul L] [One L] (P : CenteredLFuzzyPartitionSpace.{u} L)

/-- Induced $T_1$-coalgebra `(X, α_{P'_X})` of `P`, with `α_{P'_X}(x)(f) = P.directUpperFOp f x`. -/
@[expose] def toT1Coalgebra : T1Coalgebra.{u} L := ⟨P.carrier, fun x f ↦ P.directUpperFOp f x⟩

/-- Definitional unfolding of `CenteredLFuzzyPartitionSpace.toT1Coalgebra`. -/
lemma toT1Coalgebra_def : P.toT1Coalgebra = ⟨P.carrier, fun x f ↦ P.directUpperFOp f x⟩ := rfl
@[simp, grind =] lemma toT1Coalgebra_carrier : P.toT1Coalgebra.carrier = P.carrier := rfl
@[simp, grind =] lemma toT1Coalgebra_str (x : P.carrier) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.toT1Coalgebra.str x f = P.directUpperFOp f x := rfl

/-- Induced positively graded $T_1$-coalgebra of `P`. -/
@[expose] def toGradedT1Coalgebra : GradedT1Coalgebra.{u} L := P.toT1Coalgebra.toGraded
@[simp, grind =] lemma toGradedT1Coalgebra_carrier :
    P.toGradedT1Coalgebra.carrier = P.carrier := rfl
@[simp, grind =] lemma toGradedT1Coalgebra_str (x : P.carrier)
    (f : FuzzySet.LFuzzySet L P.carrier) : P.toGradedT1Coalgebra.str x f = P.directUpperFOp f x :=
      rfl

/-- Induced $(T_2, T_3)$-dialgebra `(X, β_{P'_X})` of `P`, with
`β_{P'_X}(x, f) = P.directUpperFOp f x`. -/
@[expose] def toT2T3Dialgebra : T2T3Dialgebra.{u} L :=
  ⟨P.carrier, fun p ↦ P.directUpperFOp p.2 p.1⟩

/-- Definitional unfolding of `CenteredLFuzzyPartitionSpace.toT2T3Dialgebra`. -/
lemma toT2T3Dialgebra_def :
    P.toT2T3Dialgebra = ⟨P.carrier, fun p ↦ P.directUpperFOp p.2 p.1⟩ := rfl
@[simp, grind =] lemma toT2T3Dialgebra_carrier : P.toT2T3Dialgebra.carrier = P.carrier := rfl
@[simp, grind =] lemma toT2T3Dialgebra_str (p : P.carrier × FuzzySet.LFuzzySet L P.carrier) :
    P.toT2T3Dialgebra.str p = P.directUpperFOp p.2 p.1 := rfl

/-- Induced positively graded $(T_2, T_3)$-dialgebra of `P`. -/
@[expose] def toGradedT2T3Dialgebra : GradedT2T3Dialgebra.{u} L := P.toT2T3Dialgebra.toGraded
@[simp, grind =] lemma toGradedT2T3Dialgebra_carrier :
    P.toGradedT2T3Dialgebra.carrier = P.carrier := rfl
@[simp, grind =] lemma toGradedT2T3Dialgebra_str
    (p : P.carrier × FuzzySet.LFuzzySet L P.carrier) :
    P.toGradedT2T3Dialgebra.str p = P.directUpperFOp p.2 p.1 := rfl
@[simp] lemma toDialgebra_toT1Coalgebra : P.toT1Coalgebra.toDialgebra = P.toT2T3Dialgebra := rfl
@[simp] lemma toCoalgebra_toT2T3Dialgebra : P.toT2T3Dialgebra.toCoalgebra = P.toT1Coalgebra := rfl
end InducedUngradedAndGraded

section InducedMonotone
variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  (P : CenteredLFuzzyPartitionSpace.{u} L)

/-- Induced monotone $T_1$-coalgebra `(X, α_{P'_X})` of `P`. -/
@[expose] def toMonoT1Coalgebra : MonoT1Coalgebra.{u} L :=
  ⟨P.toT1Coalgebra, fun x _ _ hfg ↦ P.directUpperFOp_mono hfg x⟩
@[simp, grind =] lemma toMonoT1Coalgebra_toT1Coalgebra :
    P.toMonoT1Coalgebra.toT1Coalgebra = P.toT1Coalgebra := rfl

/-- Induced positively graded monotone $T_1$-coalgebra of `P`. -/
@[expose] def toGradedMonoT1Coalgebra : GradedMonoT1Coalgebra.{u} L :=
  ⟨P.toGradedT1Coalgebra, fun x _ _ hfg ↦ P.directUpperFOp_mono hfg x⟩
@[simp, grind =] lemma toGradedMonoT1Coalgebra_toGradedT1Coalgebra :
    P.toGradedMonoT1Coalgebra.toGradedT1Coalgebra = P.toGradedT1Coalgebra := rfl

/-- Induced monotone $(T_2, T_3)$-dialgebra `(X, β_{P'_X})` of `P`. -/
@[expose] def toMonoT2T3Dialgebra : MonoT2T3Dialgebra.{u} L :=
  ⟨P.toT2T3Dialgebra, fun x _ _ hfg ↦ P.directUpperFOp_mono hfg x⟩
@[simp, grind =] lemma toMonoT2T3Dialgebra_toT2T3Dialgebra :
    P.toMonoT2T3Dialgebra.toT2T3Dialgebra = P.toT2T3Dialgebra := rfl

/-- Induced positively graded monotone $(T_2, T_3)$-dialgebra of `P`. -/
@[expose] def toGradedMonoT2T3Dialgebra : GradedMonoT2T3Dialgebra.{u} L :=
  ⟨P.toGradedT2T3Dialgebra, fun x _ _ hfg ↦ P.directUpperFOp_mono hfg x⟩
@[simp, grind =] lemma toGradedMonoT2T3Dialgebra_toGradedT2T3Dialgebra :
    P.toGradedMonoT2T3Dialgebra.toGradedT2T3Dialgebra = P.toGradedT2T3Dialgebra := rfl
end InducedMonotone

end CenteredLFuzzyPartitionSpace

section UnitIntervalCounterexamples

private lemma boolCentered_part_eq_one_iff {a : unitInterval} (ha : a ≠ 1) :
    ∀ x z : Bool,
      (match x with
        | false => ⟨fun | false => 1 | true => a⟩
        | true => ⟨fun | false => 0 | true => 1⟩ :
        FuzzySet.LFuzzySet unitInterval Bool) z = 1 ↔ z = x
  | false, false => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | false, true => ⟨fun h ↦ False.elim (ha h), Bool.noConfusion⟩
  | true, false => ⟨fun h ↦ False.elim (zero_ne_one h), Bool.noConfusion⟩
  | true, true => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Centered `unitInterval`-fuzzy partition space on `Bool` with blocks `A_false = (1, 1/2)` and
`A_true = (0, 1)`. -/
noncomputable def boolHalfCenteredPartition : CenteredLFuzzyPartitionSpace.{0} unitInterval where
  carrier := Bool
  part
    | false => ⟨fun | false => 1 | true => ⟨1 / 2, by norm_num, by norm_num⟩⟩
    | true => ⟨fun | false => 0 | true => 1⟩
  part_eq_one_iff := boolCentered_part_eq_one_iff fun h ↦ by
    have hv := congr_arg Subtype.val h; norm_num at hv

/-- Centered `unitInterval`-fuzzy partition space on `Bool` with blocks `B_false = (1, 1/4)` and
`B_true = (0, 1)`. -/
noncomputable def boolQuarterCenteredPartition : CenteredLFuzzyPartitionSpace.{0} unitInterval where
  carrier := Bool
  part
    | false => ⟨fun | false => 1 | true => ⟨1 / 4, by norm_num, by norm_num⟩⟩
    | true => ⟨fun | false => 0 | true => 1⟩
  part_eq_one_iff := boolCentered_part_eq_one_iff fun h ↦ by
    have hv := congr_arg Subtype.val h; norm_num at hv

/-- Identity `FPS¹`-morphism `boolHalfCenteredPartition ⟶ boolQuarterCenteredPartition`, valid at
scale `l = 1/2`. -/
noncomputable def boolHalfToQuarterHom :
    boolHalfCenteredPartition ⟶ boolQuarterCenteredPartition where
  toFun := id
  rel := Set.range fun x : Bool ↦
    (boolHalfCenteredPartition.toLFuzzyPartitionSpace.partMem x,
     boolQuarterCenteredPartition.toLFuzzyPartitionSpace.partMem x)
  graph_mem x := ⟨x, rfl⟩
  exists_scale := ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    by rw [← Subtype.coe_lt_coe]; norm_num,
    fun (z : Bool) (x : Bool) ↦ by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
      dsimp [boolHalfCenteredPartition, boolQuarterCenteredPartition]
      cases x <;> cases z <;> norm_num⟩

private lemma not_boolHalf_le_boolQuarter :
    ¬ boolHalfCenteredPartition.part false true ≤
        boolQuarterCenteredPartition.part false true := by
  intro hle
  have hv := Subtype.coe_le_coe.mpr hle
  dsimp [boolHalfCenteredPartition, boolQuarterCenteredPartition] at hv
  norm_num at hv

/-- Counterexample on `unitInterval` showing that the pullback inequality for `directUpperFOp`
along an `FPS¹`-morphism holds for *some* `l > ⊥` rather than for *all* `l > ⊥`:
`boolHalfToQuarterHom` is valid at `l = 1/2` yet fails at `l = 1`. -/
theorem not_forall_scale_directUpperFOp_zadehPull_le_unitInterval :
    ¬ ∀ (P Q : CenteredLFuzzyPartitionSpace.{0} unitInterval) (m : P ⟶ Q) (l : unitInterval),
        ⊥ < l → ∀ (x : P.carrier) (g : FuzzySet.LFuzzySet unitInterval Q.carrier),
          P.directUpperFOp (zadehPull m.toFun g) x * l ≤
            zadehPull m.toFun (Q.directUpperFOp g) x := by
  intro h
  let x₀ : boolHalfCenteredPartition.carrier := false
  let x₁ : boolQuarterCenteredPartition.carrier := false
  let z₀ : boolHalfCenteredPartition.carrier := true
  let z₁ : boolQuarterCenteredPartition.carrier := true
  have h1 := h boolHalfCenteredPartition boolQuarterCenteredPartition boolHalfToQuarterHom 1
    bot_lt_one x₀ (crispIndicator (L := unitInterval) {z₁})
  change boolHalfCenteredPartition.directUpperFOp
      (crispIndicator (L := unitInterval) {z₀}) x₀ * 1 ≤
    boolQuarterCenteredPartition.directUpperFOp
      (crispIndicator (L := unitInterval) {z₁}) x₁ at h1
  rw [mul_one, boolHalfCenteredPartition.directUpperFOp_crispIndicator_singleton,
    boolQuarterCenteredPartition.directUpperFOp_crispIndicator_singleton] at h1
  exact not_boolHalf_le_boolQuarter h1

/-- Counterexample on `unitInterval` showing that the pushforward inequality for `directUpperFOp`
along an `FPS¹`-morphism holds for *some* `l > ⊥` rather than for *all* `l > ⊥`:
`boolHalfToQuarterHom` is valid at `l = 1/2` yet fails at `l = 1`. -/
theorem not_forall_scale_directUpperFOp_zadehPush_le_unitInterval :
    ¬ ∀ (P Q : CenteredLFuzzyPartitionSpace.{0} unitInterval) (m : P ⟶ Q) (l : unitInterval),
        ⊥ < l → ∀ (x : P.carrier) (f : FuzzySet.LFuzzySet unitInterval P.carrier),
          P.directUpperFOp f x * l ≤
            zadehPull m.toFun (Q.directUpperFOp (zadehPush m.toFun f)) x := by
  intro h
  let x₀ : boolHalfCenteredPartition.carrier := false
  let z₀ : boolHalfCenteredPartition.carrier := true
  have h1 := h boolHalfCenteredPartition boolQuarterCenteredPartition boolHalfToQuarterHom 1
    bot_lt_one x₀ (crispIndicator (L := unitInterval) {z₀})
  rw [zadehPush_crispIndicator_singleton, zadehPull_apply, mul_one,
    boolHalfCenteredPartition.directUpperFOp_crispIndicator_singleton,
    boolQuarterCenteredPartition.directUpperFOp_crispIndicator_singleton] at h1
  exact not_boolHalf_le_boolQuarter h1

/-- Counterexample on `unitInterval` showing that an `FPS¹`-morphism with `0 < l < 1` (`l = 1/2`)
need not induce an ungraded `T1Coalgebra` (`COA`) morphism on underlying carrier maps. -/
theorem exists_fps1Hom_not_coaHom_unitInterval :
    ∃ (P Q : CenteredLFuzzyPartitionSpace.{0} unitInterval) (m : P ⟶ Q),
      ¬ ∃ φ : P.toT1Coalgebra ⟶ Q.toT1Coalgebra, φ.toFun = m.toFun := by
  refine ⟨boolHalfCenteredPartition, boolQuarterCenteredPartition, boolHalfToQuarterHom, ?_⟩
  rintro ⟨φ, hφ⟩
  let x₀ : boolHalfCenteredPartition.carrier := false
  let x₁ : boolQuarterCenteredPartition.carrier := false
  let z₀ : boolHalfCenteredPartition.carrier := true
  let z₁ : boolQuarterCenteredPartition.carrier := true
  have hle : doubleZadehPull boolHalfToQuarterHom.toFun
      (boolHalfCenteredPartition.toT1Coalgebra.str x₀) (crispIndicator (L := unitInterval) {z₁}) ≤
    boolQuarterCenteredPartition.toT1Coalgebra.str
      (boolHalfToQuarterHom.toFun x₀) (crispIndicator (L := unitInterval) {z₁}) :=
    hφ ▸ φ.hom_le x₀ (crispIndicator (L := unitInterval) {z₁})
  change boolHalfCenteredPartition.directUpperFOp (crispIndicator (L := unitInterval) {z₀}) x₀ ≤
    boolQuarterCenteredPartition.directUpperFOp (crispIndicator (L := unitInterval) {z₁}) x₁ at hle
  rw [boolHalfCenteredPartition.directUpperFOp_crispIndicator_singleton,
    boolQuarterCenteredPartition.directUpperFOp_crispIndicator_singleton] at hle
  exact not_boolHalf_le_boolQuarter hle

/-- Counterexample on `unitInterval` showing that an `FPS¹`-morphism with `0 < l < 1` (`l = 1/2`)
need not induce an ungraded `T2T3Dialgebra` (`DIA`) morphism on underlying carrier maps. -/
theorem exists_fps1Hom_not_diaHom_unitInterval :
    ∃ (P Q : CenteredLFuzzyPartitionSpace.{0} unitInterval) (m : P ⟶ Q),
      ¬ ∃ φ : P.toT2T3Dialgebra ⟶ Q.toT2T3Dialgebra, φ.toFun = m.toFun := by
  refine ⟨boolHalfCenteredPartition, boolQuarterCenteredPartition, boolHalfToQuarterHom, ?_⟩
  rintro ⟨φ, hφ⟩
  let x₀ : boolHalfCenteredPartition.carrier := false
  let z₀ : boolHalfCenteredPartition.carrier := true
  have hle : boolHalfCenteredPartition.directUpperFOp
      (crispIndicator (L := unitInterval) {z₀}) x₀ ≤
    boolQuarterCenteredPartition.directUpperFOp
      (zadehPush boolHalfToQuarterHom.toFun (crispIndicator (L := unitInterval) {z₀}))
      (boolHalfToQuarterHom.toFun x₀) :=
    hφ ▸ φ.hom_le x₀ (crispIndicator (L := unitInterval) {z₀})
  rw [zadehPush_crispIndicator_singleton,
    boolHalfCenteredPartition.directUpperFOp_crispIndicator_singleton,
    boolQuarterCenteredPartition.directUpperFOp_crispIndicator_singleton] at hle
  exact not_boolHalf_le_boolQuarter hle

end UnitIntervalCounterexamples

/-! #### Sharp Repair 1: Strict (`l = 1`) Centered $L$-Fuzzy Partition Category -/

/-- A centered $L$-fuzzy partition space viewed as an object of the strict (`l = 1`, Močkoř)
category `StrictCenteredLFuzzyPartitionSpace L`. -/
@[ext] structure StrictCenteredLFuzzyPartitionSpace (L : Type u) [CompleteLattice L] [One L]
    extends CenteredLFuzzyPartitionSpace.{u} L

namespace StrictCenteredLFuzzyPartitionSpace

/-- A strict (`l = 1`, Močkoř) morphism `φ : P → Q` between centered $L$-fuzzy partition spaces,
satisfying `P.part x z ≤ Q.part (toFun x) (toFun z)` for all `z, x : P.carrier`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [One L]
    (P Q : StrictCenteredLFuzzyPartitionSpace.{u} L) where
  /-- The underlying function `φ : X → Y`. -/
  toFun : P.carrier → Q.carrier
  /-- Strict (`l = 1`) block-preservation inequality `A_x(z) ≤ B_{φ(x)}(φ(z))`. -/
  part_le : ∀ z x : P.carrier, P.part x z ≤ Q.part (toFun x) (toFun z)

/-- Category instance on `StrictCenteredLFuzzyPartitionSpace L`. -/
instance instCategory {L : Type u} [CompleteLattice L] [One L] :
    Category (StrictCenteredLFuzzyPartitionSpace.{u} L) where
  Hom := Hom
  id _ := ⟨id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    fun z x ↦ (f.part_le z x).trans (g.part_le (f.toFun z) (f.toFun x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [One L]
  {P Q R : StrictCenteredLFuzzyPartitionSpace.{u} L}

@[ext] lemma hom_ext {f g : P ⟶ Q} (h : f.toFun = g.toFun) : f = g := Hom.ext h
@[simp, grind =] lemma id_toFun (P : StrictCenteredLFuzzyPartitionSpace.{u} L) :
    (𝟙 P : P ⟶ P).toFun = id := rfl
@[simp, grind =] lemma comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

end CategoryAPI

section QuantaleMorphisms

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  {P Q : StrictCenteredLFuzzyPartitionSpace.{u} L}

/-- Unscaled (`l = 1`) Zadeh-pullback inequality for `directUpperFOp` along a strict centered
partition morphism `m : P ⟶ Q`. -/
theorem Hom.directUpperFOp_zadehPull_le (m : P ⟶ Q) (x : P.carrier)
    (g : FuzzySet.LFuzzySet L Q.carrier) :
    P.directUpperFOp (zadehPull m.toFun g) x ≤ zadehPull m.toFun (Q.directUpperFOp g) x := by
  have h1 : ∀ z y : P.carrier, P.part y z * 1 ≤ Q.part (m.toFun y) (m.toFun z) :=
    fun z y ↦ (mul_one _).trans_le (m.part_le z y)
  have hpull := (part_mul_le_iff_upperFTransform_zadehPull_mul_le
    (P := P.toLFuzzyPartitionSpace) (Q := Q.toLFuzzyPartitionSpace) m.toFun m.toFun 1).mp h1 x g
  rw [mul_one] at hpull
  exact hpull

/-- Unscaled (`l = 1`) Zadeh-pushforward inequality for `directUpperFOp` along a strict centered
partition morphism `m : P ⟶ Q`. -/
theorem Hom.directUpperFOp_zadehPush_le (m : P ⟶ Q) (x : P.carrier)
    (f : FuzzySet.LFuzzySet L P.carrier) :
    P.directUpperFOp f x ≤ zadehPull m.toFun (Q.directUpperFOp (zadehPush m.toFun f)) x :=
  (P.directUpperFOp_mono (le_zadehPull_zadehPush m.toFun f) x).trans
    (m.directUpperFOp_zadehPull_le x (zadehPush m.toFun f))

/-- Every strict (`l = 1`) centered partition morphism `m : P ⟶ Q` induces a monotone
$T_1$-coalgebra homomorphism `P.toMonoT1Coalgebra ⟶ Q.toMonoT1Coalgebra`. -/
@[expose] def Hom.toMonoT1CoalgebraHom (m : P ⟶ Q) : P.toMonoT1Coalgebra ⟶ Q.toMonoT1Coalgebra :=
  ⟨m.toFun, fun x g ↦ m.directUpperFOp_zadehPull_le x g⟩
@[simp, grind =] lemma Hom.toMonoT1CoalgebraHom_toFun (m : P ⟶ Q) :
    m.toMonoT1CoalgebraHom.toFun = m.toFun := rfl

/-- Every strict (`l = 1`) centered partition morphism `m : P ⟶ Q` induces a `T1Coalgebra` (`COA`)
morphism `P.toT1Coalgebra ⟶ Q.toT1Coalgebra`. -/
@[expose] def Hom.toT1CoalgebraHom (m : P ⟶ Q) : P.toT1Coalgebra ⟶ Q.toT1Coalgebra :=
  m.toMonoT1CoalgebraHom
@[simp, grind =] lemma Hom.toT1CoalgebraHom_toFun (m : P ⟶ Q) :
    m.toT1CoalgebraHom.toFun = m.toFun := rfl

/-- Every strict (`l = 1`) centered partition morphism `m : P ⟶ Q` induces a monotone
$(T_2, T_3)$-dialgebra homomorphism `P.toMonoT2T3Dialgebra ⟶ Q.toMonoT2T3Dialgebra`. -/
@[expose] def Hom.toMonoT2T3DialgebraHom (m : P ⟶ Q) :
    P.toMonoT2T3Dialgebra ⟶ Q.toMonoT2T3Dialgebra :=
  ⟨m.toFun, fun x f ↦ m.directUpperFOp_zadehPush_le x f⟩
@[simp, grind =] lemma Hom.toMonoT2T3DialgebraHom_toFun (m : P ⟶ Q) :
    m.toMonoT2T3DialgebraHom.toFun = m.toFun := rfl

/-- Every strict (`l = 1`) centered partition morphism `m : P ⟶ Q` induces a `T2T3Dialgebra`
(`DIA`) morphism `P.toT2T3Dialgebra ⟶ Q.toT2T3Dialgebra`. -/
@[expose] def Hom.toT2T3DialgebraHom (m : P ⟶ Q) : P.toT2T3Dialgebra ⟶ Q.toT2T3Dialgebra :=
  m.toMonoT2T3DialgebraHom
@[simp, grind =] lemma Hom.toT2T3DialgebraHom_toFun (m : P ⟶ Q) :
    m.toT2T3DialgebraHom.toFun = m.toFun := rfl

/-- Embedding of a strict (`l = 1`) centered partition morphism into `CenteredLFuzzyPartitionSpace`
via its functional graph relation and unit scale `l = 1`. -/
@[expose] def Hom.toCenteredHom [MultiplicativeLattice.IsIntegral L] [Nontrivial L] (m : P ⟶ Q) :
    CenteredLFuzzyPartitionSpace.Hom P.toCenteredLFuzzyPartitionSpace
      Q.toCenteredLFuzzyPartitionSpace where
  toFun := m.toFun
  rel := Set.range fun x : P.carrier ↦
    (P.toLFuzzyPartitionSpace.partMem x, Q.toLFuzzyPartitionSpace.partMem (m.toFun x))
  graph_mem x := ⟨x, rfl⟩
  exists_scale := ⟨1, bot_lt_one, fun z x ↦ (mul_one _).trans_le (m.part_le z x)⟩

@[simp, grind =] lemma Hom.toCenteredHom_toFun [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    (m : P ⟶ Q) : m.toCenteredHom.toFun = m.toFun := rfl

end QuantaleMorphisms

end StrictCenteredLFuzzyPartitionSpace

/-- Canonical faithful functor embedding `StrictCenteredLFuzzyPartitionSpace L` into
`CenteredLFuzzyPartitionSpace L` (`FPS¹`) via functional graph relations at unit scale `l = 1`. -/
@[simps, expose] def strictFps1ToFps1Functor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    StrictCenteredLFuzzyPartitionSpace.{u} L ⥤ CenteredLFuzzyPartitionSpace.{u} L where
  obj P := P.toCenteredLFuzzyPartitionSpace
  map m := m.toCenteredHom
  map_id P := CenteredLFuzzyPartitionSpace.hom_ext rfl
    (FPMap.isGraphRel_id P.toLFuzzyPartitionSpace).symm
  map_comp f g := CenteredLFuzzyPartitionSpace.hom_ext rfl
    (FPMap.IsGraphRel.comp (f := f.toCenteredHom.toFPMap) (g := g.toCenteredHom.toFPMap)
      rfl rfl).symm

/-- Functor $F : \mathbf{StrictFPS^1} \to \mathbf{MonoCOA}$ via `toMonoT1Coalgebra`. -/
@[simps, expose] def strictFps1ToMonoCoaFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] : StrictCenteredLFuzzyPartitionSpace.{u} L ⥤ MonoT1Coalgebra.{u} L where
  obj P := P.toMonoT1Coalgebra; map m := m.toMonoT1CoalgebraHom
  map_id _ := MonoT1Coalgebra.hom_ext rfl; map_comp _ _ := MonoT1Coalgebra.hom_ext rfl

/-- Functor $F : \mathbf{StrictFPS^1} \to \mathbf{COA}$ via `toT1Coalgebra`. -/
@[simps, expose] def strictFps1ToCoaFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] : StrictCenteredLFuzzyPartitionSpace.{u} L ⥤ T1Coalgebra.{u} L where
  obj P := P.toT1Coalgebra; map m := m.toT1CoalgebraHom
  map_id _ := T1Coalgebra.hom_ext rfl; map_comp _ _ := T1Coalgebra.hom_ext rfl

/-- Functor $F' : \mathbf{StrictFPS^1} \to \mathbf{MonoDIA}$ via `toMonoT2T3Dialgebra`. -/
@[simps, expose] def strictFps1ToMonoDiaFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] : StrictCenteredLFuzzyPartitionSpace.{u} L ⥤ MonoT2T3Dialgebra.{u} L where
  obj P := P.toMonoT2T3Dialgebra; map m := m.toMonoT2T3DialgebraHom
  map_id _ := MonoT2T3Dialgebra.hom_ext rfl; map_comp _ _ := MonoT2T3Dialgebra.hom_ext rfl

/-- Functor $F' : \mathbf{StrictFPS^1} \to \mathbf{DIA}$ via `toT2T3Dialgebra`. -/
@[simps, expose] def strictFps1ToDiaFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] : StrictCenteredLFuzzyPartitionSpace.{u} L ⥤ T2T3Dialgebra.{u} L where
  obj P := P.toT2T3Dialgebra; map m := m.toT2T3DialgebraHom
  map_id _ := T2T3Dialgebra.hom_ext rfl; map_comp _ _ := T2T3Dialgebra.hom_ext rfl

/-! #### Sharp Repair 2: Graded Functors on Full `CenteredLFuzzyPartitionSpace L` (`l > ⊥`) -/

section GradedFunctors
variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Graded functor $F : \mathbf{FPS^1} \to \mathbf{GradedMonoCOA}$ (`l > ⊥`). -/
@[simps, expose] def fps1ToGradedMonoCoaFunctor :
    CenteredLFuzzyPartitionSpace.{u} L ⥤ GradedMonoT1Coalgebra.{u} L where
  obj P := P.toGradedMonoT1Coalgebra; map m := ⟨m.toFun, m.exists_directUpperFOp_zadehPull_le⟩
  map_id _ := GradedT1Coalgebra.hom_ext rfl; map_comp _ _ := GradedT1Coalgebra.hom_ext rfl

/-- Graded functor $F : \mathbf{FPS^1} \to \mathbf{GradedCOA}$ (`l > ⊥`). -/
@[simps, expose] def fps1ToGradedCoaFunctor :
    CenteredLFuzzyPartitionSpace.{u} L ⥤ GradedT1Coalgebra.{u} L where
  obj P := P.toGradedT1Coalgebra; map m := ⟨m.toFun, m.exists_directUpperFOp_zadehPull_le⟩
  map_id _ := GradedT1Coalgebra.hom_ext rfl; map_comp _ _ := GradedT1Coalgebra.hom_ext rfl

/-- Graded functor $F' : \mathbf{FPS^1} \to \mathbf{GradedMonoDIA}$ (`l > ⊥`). -/
@[simps, expose] def fps1ToGradedMonoDiaFunctor :
    CenteredLFuzzyPartitionSpace.{u} L ⥤ GradedMonoT2T3Dialgebra.{u} L where
  obj P := P.toGradedMonoT2T3Dialgebra; map m := ⟨m.toFun, m.exists_directUpperFOp_zadehPush_le⟩
  map_id _ := GradedT2T3Dialgebra.hom_ext rfl; map_comp _ _ := GradedT2T3Dialgebra.hom_ext rfl

/-- Graded functor $F' : \mathbf{FPS^1} \to \mathbf{GradedDIA}$ (`l > ⊥`). -/
@[simps, expose] def fps1ToGradedDiaFunctor :
    CenteredLFuzzyPartitionSpace.{u} L ⥤ GradedT2T3Dialgebra.{u} L where
  obj P := P.toGradedT2T3Dialgebra; map m := ⟨m.toFun, m.exists_directUpperFOp_zadehPush_le⟩
  map_id _ := GradedT2T3Dialgebra.hom_ext rfl; map_comp _ _ := GradedT2T3Dialgebra.hom_ext rfl

end GradedFunctors

/-! ### 3. Commutative Triangle $T \circ F = F'$ and Intended-Domain Non-Vacuity -/

section CommutativeTriangles
variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]

/-- Strict commutative triangle $T \circ F = F'$ between `StrictCenteredLFuzzyPartitionSpace L`,
`MonoT1Coalgebra L`, and `MonoT2T3Dialgebra L`. -/
@[simp] theorem strictFps1ToMonoCoaFunctor_comp_monoCoaToDiaFunctor :
    strictFps1ToMonoCoaFunctor ⋙ monoCoaToDiaFunctor L =
      strictFps1ToMonoDiaFunctor (L := L) := rfl

/-- Inverse strict commutative triangle $T' \circ F' = F$ between
`StrictCenteredLFuzzyPartitionSpace L`, `MonoT2T3Dialgebra L`, and `MonoT1Coalgebra L`. -/
@[simp] theorem strictFps1ToMonoDiaFunctor_comp_monoDiaToCoaFunctor :
    strictFps1ToMonoDiaFunctor ⋙ monoDiaToCoaFunctor L =
      strictFps1ToMonoCoaFunctor (L := L) := rfl

/-- Compatibility of `strictFps1ToMonoCoaFunctor` with `monoCoaInclusion L`. -/
@[simp] theorem strictFps1ToMonoCoaFunctor_comp_monoCoaInclusion :
    strictFps1ToMonoCoaFunctor ⋙ monoCoaInclusion L = strictFps1ToCoaFunctor (L := L) := rfl

/-- Compatibility of `strictFps1ToMonoDiaFunctor` with `monoDiaInclusion L`. -/
@[simp] theorem strictFps1ToMonoDiaFunctor_comp_monoDiaInclusion :
    strictFps1ToMonoDiaFunctor ⋙ monoDiaInclusion L = strictFps1ToDiaFunctor (L := L) := rfl

/-- Universal-arrow unit equation transporting `strictFps1ToMonoDiaFunctor.map m` to
`strictFps1ToMonoCoaFunctor.map m` along `(monoCoaDiaAdjunction L).unit`. -/
theorem monoCoaDiaAdjunction_homEquiv_strictFps1
    {P₁ P₂ : StrictCenteredLFuzzyPartitionSpace.{u} L} (m : P₁ ⟶ P₂) :
    (monoCoaDiaAdjunction L).homEquiv
      (strictFps1ToMonoCoaFunctor.obj P₁) (strictFps1ToMonoDiaFunctor.obj P₂)
      (strictFps1ToMonoDiaFunctor.map m) = strictFps1ToMonoCoaFunctor.map m :=
  MonoT1Coalgebra.hom_ext rfl

/-- The hom-equivalence of `monoCoaDiaAdjunction L` transports `strictFps1ToMonoCoaFunctor.map m`
to `strictFps1ToMonoDiaFunctor.map m`. -/
theorem monoCoaDiaAdjunction_homEquiv_symm_strictFps1
    {P₁ P₂ : StrictCenteredLFuzzyPartitionSpace.{u} L} (m : P₁ ⟶ P₂) :
    ((monoCoaDiaAdjunction L).homEquiv
      (strictFps1ToMonoCoaFunctor.obj P₁) (strictFps1ToMonoDiaFunctor.obj P₂)).symm
      (strictFps1ToMonoCoaFunctor.map m) = strictFps1ToMonoDiaFunctor.map m :=
  MonoT2T3Dialgebra.hom_ext rfl

/-- Graded commutative triangle $T \circ F = F'$ on `CenteredLFuzzyPartitionSpace L` (`l > ⊥`). -/
@[simp] theorem fps1ToGradedMonoCoaFunctor_comp_gradedMonoCoaToDiaFunctor
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    fps1ToGradedMonoCoaFunctor ⋙ gradedMonoCoaToDiaFunctor L =
      fps1ToGradedMonoDiaFunctor (L := L) := rfl

/-- Inverse graded commutative triangle $T' \circ F' = F$ on `CenteredLFuzzyPartitionSpace L`. -/
@[simp] theorem fps1ToGradedMonoDiaFunctor_comp_gradedMonoDiaToCoaFunctor
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    fps1ToGradedMonoDiaFunctor ⋙ gradedMonoDiaToCoaFunctor L =
      fps1ToGradedMonoCoaFunctor (L := L) := rfl

end CommutativeTriangles

section NonVacuityUnitInterval

/-- Non-crisp symmetric centered `unitInterval`-fuzzy partition space on `Bool` with diagonal `1`
and off-diagonal `1/4`. -/
@[expose] noncomputable def boolQuarterSymStrictPartition :
    StrictCenteredLFuzzyPartitionSpace.{0} unitInterval where
  carrier := Bool
  part x := ⟨fun z ↦ if z = x then 1 else ⟨1 / 4, by norm_num, by norm_num⟩⟩
  part_eq_one_iff x z := by
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte]
      exact ⟨fun h ↦ False.elim (by have hv := congr_arg Subtype.val h; norm_num at hv), False.elim⟩

/-- Non-crisp symmetric centered `unitInterval`-fuzzy partition space on `Bool` with diagonal `1`
and off-diagonal `1/2`. -/
@[expose] noncomputable def boolHalfSymStrictPartition :
    StrictCenteredLFuzzyPartitionSpace.{0} unitInterval where
  carrier := Bool
  part x := ⟨fun z ↦ if z = x then 1 else ⟨1 / 2, by norm_num, by norm_num⟩⟩
  part_eq_one_iff x z := by
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte]
      exact ⟨fun h ↦ False.elim (by have hv := congr_arg Subtype.val h; norm_num at hv), False.elim⟩

/-- Non-identity strict (`l = 1`) centered partition morphism `Bool.not` from
`boolQuarterSymStrictPartition` (`1/4`) to `boolHalfSymStrictPartition` (`1/2`). -/
@[expose] noncomputable def boolSwapStrictHom :
    boolQuarterSymStrictPartition ⟶ boolHalfSymStrictPartition where
  toFun := Bool.not
  part_le z x := by
    rw [← Subtype.coe_le_coe]
    dsimp [boolQuarterSymStrictPartition, boolHalfSymStrictPartition]
    cases x <;> cases z <;> norm_num

/-- Explicit joint verification on `boolSwapStrictHom` over `unitInterval`: both centered partition
spaces have strictly interior off-diagonal values in `(0, 1)`, the morphism has non-identity
carrier map `Bool.not`, `strictFps1ToMonoCoaFunctor.map boolSwapStrictHom` satisfies the lax
`MonoT1Coalgebra` homomorphism inequality, the functorial triangle `T ∘ F = F'` holds on
`boolSwapStrictHom`, and `monoCoaDiaAdjunction unitInterval` transports
`strictFps1ToMonoCoaFunctor.map boolSwapStrictHom` across the unit and hom-equivalence to
`strictFps1ToMonoDiaFunctor.map boolSwapStrictHom`. -/
theorem boolSwapStrictHom_triangle_and_adjunction :
    ((0 : unitInterval) < boolQuarterSymStrictPartition.part false true ∧
      boolQuarterSymStrictPartition.part false true < 1) ∧
    ((0 : unitInterval) < boolHalfSymStrictPartition.part false true ∧
      boolHalfSymStrictPartition.part false true < 1) ∧
    boolSwapStrictHom.toFun ≠ id ∧
    (∀ (x : Bool) (g : FuzzySet.LFuzzySet unitInterval Bool),
      doubleZadehPull (strictFps1ToMonoCoaFunctor.map boolSwapStrictHom).toFun
        ((strictFps1ToMonoCoaFunctor.obj boolQuarterSymStrictPartition).str x) g ≤
        (strictFps1ToMonoCoaFunctor.obj boolHalfSymStrictPartition).str
          ((strictFps1ToMonoCoaFunctor.map boolSwapStrictHom).toFun x) g) ∧
    (strictFps1ToMonoCoaFunctor ⋙ monoCoaToDiaFunctor unitInterval).map boolSwapStrictHom =
      strictFps1ToMonoDiaFunctor.map boolSwapStrictHom ∧
    ((monoCoaDiaAdjunction unitInterval).homEquiv
      (strictFps1ToMonoCoaFunctor.obj boolQuarterSymStrictPartition)
      (strictFps1ToMonoDiaFunctor.obj boolHalfSymStrictPartition)).symm
      (strictFps1ToMonoCoaFunctor.map boolSwapStrictHom) =
      strictFps1ToMonoDiaFunctor.map boolSwapStrictHom ∧
    (monoCoaDiaAdjunction unitInterval).unit.app
        (strictFps1ToMonoCoaFunctor.obj boolQuarterSymStrictPartition) ≫
      (monoDiaToCoaFunctor unitInterval).map
        (strictFps1ToMonoDiaFunctor.map boolSwapStrictHom) =
      strictFps1ToMonoCoaFunctor.map boolSwapStrictHom := by
  refine ⟨?_, ?_, ?_, (strictFps1ToMonoCoaFunctor.map boolSwapStrictHom).hom_le, rfl,
    monoCoaDiaAdjunction_homEquiv_symm_strictFps1 boolSwapStrictHom, Category.id_comp _⟩
  · constructor <;> (rw [← Subtype.coe_lt_coe]; dsimp [boolQuarterSymStrictPartition]; norm_num)
  · constructor <;> (rw [← Subtype.coe_lt_coe]; dsimp [boolHalfSymStrictPartition]; norm_num)
  · intro h; have hf := congr_fun h false; dsimp [boolSwapStrictHom] at hf; cases hf

/-- Existential intended-domain joint non-vacuity witness in
`StrictCenteredLFuzzyPartitionSpace.{0} unitInterval` simultaneously exercising non-crisp `(0, 1)`
membership grades, distinct objects, a non-constant strict partition morphism,
`strictFps1ToMonoCoaFunctor`, the commutative triangle `T ∘ F = F'`, and
`monoCoaDiaAdjunction`. -/
theorem exists_strictFps1Hom_triangle_adjunction_unitInterval :
    ∃ (P₁ P₂ : StrictCenteredLFuzzyPartitionSpace.{0} unitInterval) (m : P₁ ⟶ P₂),
      P₁ ≠ P₂ ∧
      (∃ x z : P₁.carrier, 0 < P₁.part x z ∧ P₁.part x z < 1) ∧
      (∃ y w : P₂.carrier, 0 < P₂.part y w ∧ P₂.part y w < 1) ∧
      (∃ x₁ x₂ : P₁.carrier,
        (strictFps1ToMonoCoaFunctor.map m).toFun x₁ ≠
          (strictFps1ToMonoCoaFunctor.map m).toFun x₂) ∧
      (strictFps1ToMonoCoaFunctor ⋙ monoCoaToDiaFunctor unitInterval).map m =
        strictFps1ToMonoDiaFunctor.map m ∧
      ((monoCoaDiaAdjunction unitInterval).homEquiv
        (strictFps1ToMonoCoaFunctor.obj P₁) (strictFps1ToMonoDiaFunctor.obj P₂)).symm
        (strictFps1ToMonoCoaFunctor.map m) = strictFps1ToMonoDiaFunctor.map m := by
  obtain ⟨h₁, h₂, _, _, htri, hadj, _⟩ := boolSwapStrictHom_triangle_and_adjunction
  refine ⟨boolQuarterSymStrictPartition, boolHalfSymStrictPartition, boolSwapStrictHom,
    ?_, ⟨false, true, h₁⟩, ⟨false, true, h₂⟩, ⟨false, true, Bool.noConfusion⟩, htri, hadj⟩
  intro hEq
  have hHalf : ∀ x z : boolHalfSymStrictPartition.carrier,
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≤ boolHalfSymStrictPartition.part x z :=
    fun x z ↦ by
      rw [← Subtype.coe_le_coe]; dsimp [boolHalfSymStrictPartition]
      cases x <;> cases z <;> norm_num
  have hv := Subtype.coe_le_coe.mpr ((hEq.symm ▸ hHalf) false true)
  dsimp [boolQuarterSymStrictPartition] at hv
  norm_num at hv

end NonVacuityUnitInterval

end

end Papers.arxiv_2212_08520
