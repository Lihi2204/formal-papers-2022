module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14518.Defs
public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.Composition
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Hom.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Examples of Topological Quandles, Directed Graphs, and Posets

This module formalizes the illustrative examples in Sections 2 and 3 of Mohamed Elhamdadi,
Tushar Gona, and Hitakshi Lahrani, "Topologies, Posets and Finite Quandles" (`arXiv:2209.14518v1`),
under standard Lean axioms:

1. **Conjugation and core quandles (Section 2)**: `conjOp_qMul`, `conjOp_qMul_eq`,
   `conjOp_qRightMul`, `conjEquivOpposite_qMul`, `core_qMul`, `core_qRightMul`,
   `core_qMul_involutory` (`(Quandle.Conj G)ᵐᵒᵖ` with `qMul x y = y⁻¹ * x * y` and
   `Quandle.Core G` with `qMul x y = y * x⁻¹ * y`).
2. **Topological Alexander quandles (Example 2.2)**: `addAlexanderHomeomorph`,
   `addAlexander_qMul`, `isTopologicalQuandle_addAlexander`, `alexanderHomeomorph`,
   `alexander_qMul`, `isTopologicalQuandle_alexander`, `realScaleContinuousAddEquiv`,
   `realAlexanderEquiv`, `real_alexander_qMul`, `isTopologicalQuandle_real_alexander`,
   `isTopologicalQuandle_real_alexander_of_ne_zero`.
3. **Spherical and projective topological quandles (Example 2.3)**: `SphereQuandle`,
   `sphereHomeomorph`, `sphereVecMul`, `sphereVecMul_smul`, `sphereQuandle_qMul_coe`,
   `sphereQuandle_qMul_smul_scale`, `sphereQuandle_neg_qMul`, `sphereQuandle_qMul_neg`,
   `sphereQuandle_neg_qMul_neg`, `sphereQuandle_intUnits_smul_qMul`,
   `isTopologicalQuandle_sphereQuandle`, `RPQuandle`, `rpHomeomorph`, `rpMk`,
   `isOpenQuotientMap_rpMk`, `rpQuandle_qMul_mk`, `rpMkHom`, `isTopologicalQuandle_rpQuandle`.
4. **Finite 4-vertex digraph and poset (Example 3.2)**: `Ex32Vertex`, `ex32Digraph`,
   `ex32Digraph_adj_iff`, `ex32Rel_acyclic`, `ex32PartialOrder`, `ex32_order_relations`,
   `isBipartite_ex32Digraph`, `isConnectedPoset_ex32`.
5. **Complete bipartite graph $K_{2,3}$ (Example 3.5)**: `Ex35Vertex`, `ex35V₁`, `ex35V₂`,
   `isBipartiteWith_ex35Digraph`, `isCompleteBipartiteWith_ex35Digraph`,
   `isCompleteBipartite_ex35Digraph`, `ex35SimpleGraph`, `isBipartiteWith_ex35SimpleGraph`,
   `isCompleteBetween_ex35SimpleGraph`, `ex35IsoCompleteBipartite`.
6. **Power set poset (Example 3.6)**: `digraphOfPartialOrder_set_adj`, `isConnectedPoset_set`.
7. **`ZMod 8` poset isomorphism (Example 3.7)**: `zmod8Map`, `zmod8Map_involutive`, `zmod8Equiv`,
   `zmod8PartialOrderOne`, `zmod8PartialOrderThree`, `orderIso_of_acyclic_rel_equiv`,
   `zmod8OrderIso`, `zmod8OrderIso_apply`, `zmod8OrderIso_symm_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles InnerProductSpace

/-! ### 1. Conjugation and Core Quandles (Section 2) -/

section ConjugationAndCore

/-- In the opposite conjugation quandle `(Quandle.Conj G)ᵐᵒᵖ`, the right-distributive operation
`qMul` agrees with group conjugation `x * y = y⁻¹ * x * y`. -/
theorem conjOp_qMul {G : Type*} [Group G] (x y : Quandle.Conj G) :
    qMul (MulOpposite.op x) (MulOpposite.op y) =
      MulOpposite.op (((y : G)⁻¹ * (x : G) * (y : G) : G) : Quandle.Conj G) := by
  rw [qMul_eq_act, Rack.op_act_op_eq, Quandle.conj_invAct_eq]

/-- General formula for `qMul` on `(Quandle.Conj G)ᵐᵒᵖ` in terms of `MulOpposite.unop`. -/
theorem conjOp_qMul_eq {G : Type*} [Group G] (x y : (Quandle.Conj G)ᵐᵒᵖ) :
    qMul x y = MulOpposite.op
      ((((MulOpposite.unop y : Quandle.Conj G) : G)⁻¹ *
        ((MulOpposite.unop x : Quandle.Conj G) : G) *
        ((MulOpposite.unop y : Quandle.Conj G) : G) : G) : Quandle.Conj G) := by
  induction x using MulOpposite.rec'
  induction y using MulOpposite.rec'
  exact conjOp_qMul _ _

/-- Right multiplication on `(Quandle.Conj G)ᵐᵒᵖ` acts by conjugation `x ↦ y⁻¹ * x * y`. -/
theorem conjOp_qRightMul {G : Type*} [Group G] (y x : Quandle.Conj G) :
    qRightMul (MulOpposite.op y) (MulOpposite.op x) =
      MulOpposite.op (((y : G)⁻¹ * (x : G) * (y : G) : G) : Quandle.Conj G) :=
  conjOp_qMul x y

/-- The inversion isomorphism `Quandle.conjEquivOpposite G : Conj G ≃◃ (Conj G)ᵐᵒᵖ` intertwines
`qMul`. -/
theorem conjEquivOpposite_qMul {G : Type*} [Group G] (x y : Quandle.Conj G) :
    Quandle.conjEquivOpposite G (qMul x y) =
      qMul (Quandle.conjEquivOpposite G x) (Quandle.conjEquivOpposite G y) :=
  qMul_eq_of_shelfHom (Quandle.conjEquivOpposite G).toShelfHom x y

/-- In the core quandle `Quandle.Core G`, the right-distributive operation `qMul` agrees with
`x * y = y * x⁻¹ * y`. -/
theorem core_qMul {G : Type*} [Group G] (x y : Quandle.Core G) :
    qMul x y = Quandle.Core.ofVal (y.val * x.val⁻¹ * y.val) := by
  rw [qMul_eq_act, Quandle.Core.act_eq]

/-- Right multiplication on `Quandle.Core G` sends `x` to `y * x⁻¹ * y`. -/
theorem core_qRightMul {G : Type*} [Group G] (y x : Quandle.Core G) :
    qRightMul y x = Quandle.Core.ofVal (y.val * x.val⁻¹ * y.val) :=
  core_qMul x y

/-- The core quandle `Quandle.Core G` is involutory in the right-distributive convention:
`(x * y) * y = x`. -/
theorem core_qMul_involutory {G : Type*} [Group G] (x y : Quandle.Core G) :
    qMul (qMul x y) y = x := by
  rw [qMul_eq_act, qMul_eq_act]
  exact Rack.isInvolutory_core y x

end ConjugationAndCore

/-! ### 2. Topological Alexander Quandles (Example 2.2) -/

section TopologicalAlexander

/-- Scoped topology on `Quandle.AddAlexander G φ` transferred along `Quandle.AddAlexander.equiv`. -/
scoped instance instTopologicalSpaceAddAlexander (G : Type*) [AddCommGroup G]
    [tG : TopologicalSpace G] (φ : AddAut G) : TopologicalSpace (Quandle.AddAlexander G φ) :=
  TopologicalSpace.induced (Quandle.AddAlexander.equiv G φ) tG

/-- Canonical homeomorphism `Quandle.AddAlexander G φ ≃ₜ G`. -/
def addAlexanderHomeomorph (G : Type*) [AddCommGroup G] [tG : TopologicalSpace G] (φ : AddAut G) :
    Quandle.AddAlexander G φ ≃ₜ G where
  toEquiv := Quandle.AddAlexander.equiv G φ
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (id : G → G)
    exact continuous_id)

/-- Evaluation of `addAlexanderHomeomorph G φ`. -/
@[simp] theorem addAlexanderHomeomorph_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {φ : AddAut G} (x : Quandle.AddAlexander G φ) :
    addAlexanderHomeomorph G φ x = x.val := rfl

/-- Evaluation of `(addAlexanderHomeomorph G φ).symm`. -/
@[simp] theorem addAlexanderHomeomorph_symm_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {φ : AddAut G} (g : G) :
    (addAlexanderHomeomorph G φ).symm g = Quandle.AddAlexander.ofVal g := rfl

/-- In `Quandle.AddAlexander G σ.toAddEquiv`, `qMul x y` equals `σ x + (Id - σ)(y)`. -/
theorem addAlexander_qMul {G : Type*} [AddCommGroup G] [TopologicalSpace G] (σ : G ≃ₜ+ G)
    (x y : Quandle.AddAlexander G σ.toAddEquiv) :
    qMul x y = Quandle.AddAlexander.ofVal (σ x.val + (y.val - σ y.val)) := by
  rw [qMul_eq_act, Quandle.AddAlexander.act_eq, add_sub_assoc]
  rfl

/-- Any topological abelian group `G` and continuous automorphism `σ : G ≃ₜ+ G` form a
topological Alexander quandle (Example 2.2). -/
theorem isTopologicalQuandle_addAlexander {G : Type*} [AddCommGroup G] [tG : TopologicalSpace G]
    [IsTopologicalAddGroup G] (σ : G ≃ₜ+ G) :
    IsTopologicalQuandle (Quandle.AddAlexander G σ.toAddEquiv) := by
  have hval : Continuous (fun x : Quandle.AddAlexander G σ.toAddEquiv ↦ x.val) :=
    continuous_induced_dom
  rw [isTopologicalQuandle_iff]
  refine ⟨continuous_induced_rng.mpr ?_, fun y ↦ ?_⟩
  · have hmul : (fun p : Quandle.AddAlexander G σ.toAddEquiv ×
        Quandle.AddAlexander G σ.toAddEquiv ↦ (qMul p.1 p.2).val) =
        fun p ↦ σ p.1.val + (p.2.val - σ p.2.val) := by
      funext p
      rw [addAlexander_qMul, Quandle.AddAlexander.val_ofVal]
    change Continuous (fun p : Quandle.AddAlexander G σ.toAddEquiv ×
      Quandle.AddAlexander G σ.toAddEquiv ↦ (qMul p.1 p.2).val)
    rw [hmul]
    exact (σ.continuous.comp (hval.comp continuous_fst)).add
      ((hval.comp continuous_snd).sub (σ.continuous.comp (hval.comp continuous_snd)))
  · rw [qRightMul_eq_innerAut]
    refine ((Rack.innerAut y).toEquiv.isHomeomorph_iff).mpr
      ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
    · have hf : (fun x : Quandle.AddAlexander G σ.toAddEquiv ↦
          ((Rack.innerAut y).toEquiv x).val) = fun x ↦ σ x.val + (y.val - σ y.val) := by
        funext x
        change (y ◃ x).val = σ x.val + (y.val - σ y.val)
        rw [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, add_sub_assoc]
        rfl
      change Continuous (fun x : Quandle.AddAlexander G σ.toAddEquiv ↦
        ((Rack.innerAut y).toEquiv x).val)
      rw [hf]
      exact (σ.continuous.comp hval).add continuous_const
    · have hg : (fun x : Quandle.AddAlexander G σ.toAddEquiv ↦
          ((Rack.innerAut y).toEquiv.symm x).val) =
          fun x ↦ σ.symm x.val + (y.val - σ.symm y.val) := by
        funext x
        change (y ◃⁻¹ x).val = σ.symm x.val + (y.val - σ.symm y.val)
        rw [Quandle.AddAlexander.invAct_eq, Quandle.AddAlexander.val_ofVal, add_sub_assoc]
        rfl
      change Continuous (fun x : Quandle.AddAlexander G σ.toAddEquiv ↦
        ((Rack.innerAut y).toEquiv.symm x).val)
      rw [hg]
      exact (σ.continuous_invFun.comp hval).add continuous_const

/-- Scoped topology on `Quandle.Alexander R M t` transferred along `Quandle.Alexander.equiv`. -/
scoped instance instTopologicalSpaceAlexander (R M : Type*) [Ring R] [AddCommGroup M]
    [tM : TopologicalSpace M] [Module R M] (t : Rˣ) :
    TopologicalSpace (Quandle.Alexander R M t) :=
  TopologicalSpace.induced (Quandle.Alexander.equiv R M t) tM

/-- Canonical homeomorphism `Quandle.Alexander R M t ≃ₜ M`. -/
def alexanderHomeomorph (R M : Type*) [Ring R] [AddCommGroup M] [tM : TopologicalSpace M]
    [Module R M] (t : Rˣ) : Quandle.Alexander R M t ≃ₜ M where
  toEquiv := Quandle.Alexander.equiv R M t
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (id : M → M)
    exact continuous_id)

/-- Evaluation of `alexanderHomeomorph R M t`. -/
@[simp] theorem alexanderHomeomorph_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [TopologicalSpace M] [Module R M] {t : Rˣ} (x : Quandle.Alexander R M t) :
    alexanderHomeomorph R M t x = x.val := rfl

/-- Evaluation of `(alexanderHomeomorph R M t).symm`. -/
@[simp] theorem alexanderHomeomorph_symm_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [TopologicalSpace M] [Module R M] {t : Rˣ} (m : M) :
    (alexanderHomeomorph R M t).symm m = Quandle.Alexander.ofVal m := rfl

/-- In `Quandle.Alexander R M t`, `qMul x y` equals `t • x + (1 - t) • y`. -/
theorem alexander_qMul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (t : Rˣ)
    (x y : Quandle.Alexander R M t) :
    qMul x y = Quandle.Alexander.ofVal ((t : R) • x.val + (1 - (t : R)) • y.val) := by
  rw [qMul_eq_act, Quandle.Alexander.act_eq]

/-- Any topological `R`-module `M` with continuous scalar multiplication by `R` yields a
topological Alexander quandle `Quandle.Alexander R M t`. -/
theorem isTopologicalQuandle_alexander (R M : Type*) [Ring R] [AddCommGroup M]
    [tM : TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [ContinuousConstSMul R M]
    (t : Rˣ) : IsTopologicalQuandle (Quandle.Alexander R M t) := by
  have hval : Continuous (fun x : Quandle.Alexander R M t ↦ x.val) := continuous_induced_dom
  rw [isTopologicalQuandle_iff]
  refine ⟨continuous_induced_rng.mpr ?_, fun y ↦ ?_⟩
  · change Continuous (fun p : Quandle.Alexander R M t × Quandle.Alexander R M t ↦
        (qMul p.1 p.2).val)
    have hmul : (fun p : Quandle.Alexander R M t × Quandle.Alexander R M t ↦
        (qMul p.1 p.2).val) =
        fun p ↦ (t : R) • p.1.val + (1 - (t : R)) • p.2.val := by
      funext p
      rw [alexander_qMul, Quandle.Alexander.val_ofVal]
    rw [hmul]
    exact ((hval.comp continuous_fst).const_smul (t : R)).add
      ((hval.comp continuous_snd).const_smul (1 - (t : R)))
  · rw [qRightMul_eq_innerAut]
    refine ((Rack.innerAut y).toEquiv.isHomeomorph_iff).mpr
      ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
    · change Continuous (fun x : Quandle.Alexander R M t ↦ ((Rack.innerAut y).toEquiv x).val)
      have hf : (fun x : Quandle.Alexander R M t ↦ ((Rack.innerAut y).toEquiv x).val) =
          fun x ↦ (t : R) • x.val + (1 - (t : R)) • y.val := funext fun _ ↦ rfl
      rw [hf]
      exact (hval.const_smul (t : R)).add continuous_const
    · change Continuous
        (fun x : Quandle.Alexander R M t ↦ ((Rack.innerAut y).toEquiv.symm x).val)
      have hg : (fun x : Quandle.Alexander R M t ↦ ((Rack.innerAut y).toEquiv.symm x).val) =
          fun x ↦ (↑t⁻¹ : R) • x.val + (1 - (↑t⁻¹ : R)) • y.val := funext fun _ ↦ rfl
      rw [hg]
      exact (hval.const_smul (↑t⁻¹ : R)).add continuous_const

/-- Multiplication by a unit `t : ℝˣ` as a continuous additive automorphism `ℝ ≃ₜ+ ℝ`. -/
def realScaleContinuousAddEquiv (t : ℝˣ) : ℝ ≃ₜ+ ℝ where
  toAddEquiv := DistribMulAction.toAddEquiv ℝ t
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Evaluation of `realScaleContinuousAddEquiv t`. -/
@[simp] theorem realScaleContinuousAddEquiv_apply (t : ℝˣ) (x : ℝ) :
    realScaleContinuousAddEquiv t x = (t : ℝ) * x := rfl

/-- Quandle isomorphism identifying `AddAlexander ℝ (realScaleContinuousAddEquiv t).toAddEquiv`
with `Quandle.Alexander ℝ ℝ t`. -/
def realAlexanderEquiv (t : ℝˣ) :
    Quandle.AddAlexander ℝ (realScaleContinuousAddEquiv t).toAddEquiv ≃◃
      Quandle.Alexander ℝ ℝ t :=
  Quandle.AddAlexander.equivAlexander ℝ ℝ t

/-- On `Quandle.Alexander ℝ ℝ t`, the quandle operation is `x * y = t * x + (1 - t) * y`. -/
theorem real_alexander_qMul (t : ℝˣ) (x y : Quandle.Alexander ℝ ℝ t) :
    qMul x y = Quandle.Alexander.ofVal ((t : ℝ) * x.val + (1 - (t : ℝ)) * y.val) :=
  alexander_qMul t x y

/-- For every unit `t : ℝˣ`, `Quandle.Alexander ℝ ℝ t` is a topological quandle. -/
theorem isTopologicalQuandle_real_alexander (t : ℝˣ) :
    IsTopologicalQuandle (Quandle.Alexander ℝ ℝ t) :=
  isTopologicalQuandle_alexander ℝ ℝ t

/-- For any nonzero real number `t ≠ 0`, `x * y = t * x + (1 - t) * y` defines a topological
Alexander quandle on `ℝ`. -/
theorem isTopologicalQuandle_real_alexander_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    IsTopologicalQuandle (Quandle.Alexander ℝ ℝ (Units.mk0 t ht)) :=
  isTopologicalQuandle_real_alexander (Units.mk0 t ht)

end TopologicalAlexander

/-! ### 3. Spherical Quandle $\mathbb{S}^n$ and Projective Quandle $\mathbb{RP}^n$ (Ex. 2.3) -/

section SphereAndProjective

/-- Unit sphere $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ equipped with the spherical topological
quandle structure `qMul x y = 2 * ⟪x, y⟫_ℝ • y - x`. -/
@[ext]
structure SphereQuandle (n : ℕ) where
  /-- Wraps a unit vector from `Metric.sphere` into `SphereQuandle n`. -/
  ofVal ::
  /-- Underlying unit vector in `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`. -/
  val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Extracting `.val` after `SphereQuandle.ofVal` recovers `x`. -/
@[simp] theorem SphereQuandle.val_ofVal {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (SphereQuandle.ofVal x).val = x := rfl

/-- Wrapping `x.val` via `SphereQuandle.ofVal` recovers `x`. -/
@[simp] theorem SphereQuandle.ofVal_val {n : ℕ} (x : SphereQuandle n) :
    SphereQuandle.ofVal x.val = x := rfl

noncomputable instance instTopologicalSpaceSphereQuandle (n : ℕ) :
    TopologicalSpace (SphereQuandle n) :=
  TopologicalSpace.induced SphereQuandle.val inferInstance

/-- Canonical homeomorphism from `SphereQuandle n` onto the unit sphere in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def sphereHomeomorph (n : ℕ) :
    SphereQuandle n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun := SphereQuandle.val
  invFun := SphereQuandle.ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- `SphereQuandle n` is nonempty for every `n : ℕ`. -/
instance instNonemptySphereQuandle (n : ℕ) : Nonempty (SphereQuandle n) :=
  (TauCeti.RealProjectiveSpace.instNonemptySphere n).map SphereQuandle.ofVal

/-- `SphereQuandle n` is compact for every `n : ℕ`. -/
instance instCompactSpaceSphereQuandle (n : ℕ) : CompactSpace (SphereQuandle n) :=
  (sphereHomeomorph n).symm.compactSpace

/-- `SphereQuandle n` is Hausdorff for every `n : ℕ`. -/
instance instT2SpaceSphereQuandle (n : ℕ) : T2Space (SphereQuandle n) :=
  (sphereHomeomorph n).isEmbedding.t2Space

/-- Antipodal negation `-x` on `SphereQuandle n`. -/
noncomputable instance instNegSphereQuandle (n : ℕ) : Neg (SphereQuandle n) :=
  ⟨fun x ↦ SphereQuandle.ofVal (-x.val)⟩

/-- Extracting `.val` of `-x` on `SphereQuandle n`. -/
@[simp] theorem SphereQuandle.val_neg {n : ℕ} (x : SphereQuandle n) :
    (-x).val = -x.val := rfl

/-- Negation commutes with `SphereQuandle.ofVal`. -/
@[simp] theorem SphereQuandle.ofVal_neg {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    SphereQuandle.ofVal (-x) = -SphereQuandle.ofVal x := rfl

/-- Antipodal negation on `SphereQuandle n` is involutive. -/
@[simp] theorem SphereQuandle.neg_neg {n : ℕ} (x : SphereQuandle n) : -(-x) = x := by
  ext; simp

/-- Integer-unit antipodal action of `ℤˣ` on `SphereQuandle n`. -/
noncomputable instance instMulActionIntUnitsSphereQuandle (n : ℕ) :
    MulAction ℤˣ (SphereQuandle n) where
  smul a x := SphereQuandle.ofVal (a • x.val)
  one_smul x := SphereQuandle.ext (one_smul ℤˣ x.val)
  mul_smul a b x := SphereQuandle.ext (mul_smul a b x.val)

/-- Underlying sphere point of `a • x` on `SphereQuandle n`. -/
@[simp] theorem SphereQuandle.val_intUnits_smul {n : ℕ} (a : ℤˣ) (x : SphereQuandle n) :
    (a • x).val = a • x.val := rfl

/-- Action of `-1 : ℤˣ` on `SphereQuandle n` is antipodal negation `-x`. -/
@[simp] theorem SphereQuandle.neg_one_smul {n : ℕ} (x : SphereQuandle n) :
    (-1 : ℤˣ) • x = -x :=
  SphereQuandle.ext (TauCeti.Sphere.neg_one_smul x.val)

/-- Ambient Euclidean reflection formula `x * y = 2 * ⟪x, y⟫_ℝ • y - x` on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def sphereVecMul {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 * ⟪x, y⟫_ℝ) • y - x

/-- Definitional unfolding of `sphereVecMul`. -/
theorem sphereVecMul_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereVecMul x y = (2 * ⟪x, y⟫_ℝ) • y - x := rfl

/-- Scaling identity `(c₁ • x) * (c₂ • y) = c₁ • (2 * c₂^2 * ⟪x, y⟫_ℝ • y - x)` for
`sphereVecMul`. -/
theorem sphereVecMul_smul {n : ℕ} (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereVecMul (c₁ • x) (c₂ • y) = c₁ • ((2 * c₂ ^ 2 * ⟪x, y⟫_ℝ) • y - x) := by
  rw [sphereVecMul_def, real_inner_smul_left, real_inner_smul_right, smul_smul, smul_sub, smul_smul]
  congr 1
  congr 1
  ring

private lemma sphereVecMul_norm_eq_one {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖sphereVecMul x y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ← real_inner_self_eq_norm_sq, sphereVecMul_def]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
  ring

/-- Unit-sphere closure of the Euclidean reflection operation `sphereVecMul`. -/
theorem sphereVecMul_mem_sphere {n : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereVecMul x.1 y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact sphereVecMul_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2) (mem_sphere_zero_iff_norm.mp y.2)

private lemma inner_sphereVecMul {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : ‖z‖ = 1) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪sphereVecMul x z, sphereVecMul y z⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [sphereVecMul_def, sphereVecMul_def]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm z x, real_inner_comm z y, real_inner_self_eq_norm_sq, hz]
  ring

private lemma sphereVecMul_cancel {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : ‖y‖ = 1) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereVecMul (sphereVecMul x y) y = x := by
  rw [sphereVecMul_def, sphereVecMul_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hy]
  have hcoeff : 2 * (2 * ⟪x, y⟫_ℝ * 1 ^ 2 - ⟪x, y⟫_ℝ) = 2 * ⟪x, y⟫_ℝ := by ring
  rw [hcoeff, sub_sub_cancel]

private lemma sphereVecMul_right_distrib {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : ‖z‖ = 1) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereVecMul (sphereVecMul x y) z = sphereVecMul (sphereVecMul x z) (sphereVecMul y z) := by
  rw [sphereVecMul_def (sphereVecMul x z) (sphereVecMul y z), inner_sphereVecMul hz]
  rw [sphereVecMul_def x y, sphereVecMul_def _ z, sphereVecMul_def x z, sphereVecMul_def y z]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_comm z y, smul_sub, smul_smul]
  have h1 : 2 * ((2 * ⟪x, y⟫_ℝ) * ⟪z, y⟫_ℝ - ⟪x, z⟫_ℝ) =
      (2 * ⟪x, y⟫_ℝ) * (2 * ⟪z, y⟫_ℝ) - 2 * ⟪x, z⟫_ℝ := by ring
  rw [h1, sub_smul]
  abel

/-- Quandle structure on `SphereQuandle n` with `y ◃ x = qMul x y = 2 * ⟪x, y⟫_ℝ • y - x`. -/
noncomputable instance instQuandleSphereQuandle (n : ℕ) : Quandle (SphereQuandle n) where
  act y x := SphereQuandle.ofVal ⟨sphereVecMul x.val.1 y.val.1, sphereVecMul_mem_sphere x.val y.val⟩
  invAct y x :=
    SphereQuandle.ofVal ⟨sphereVecMul x.val.1 y.val.1, sphereVecMul_mem_sphere x.val y.val⟩
  self_distrib {z y x} := by
    ext : 2
    exact sphereVecMul_right_distrib (mem_sphere_zero_iff_norm.mp z.val.2) x.val.1 y.val.1
  left_inv y x := by
    ext : 2
    exact sphereVecMul_cancel (mem_sphere_zero_iff_norm.mp y.val.2) x.val.1
  right_inv y x := by
    ext : 2
    exact sphereVecMul_cancel (mem_sphere_zero_iff_norm.mp y.val.2) x.val.1
  fix {x} := by
    ext : 2
    dsimp [sphereVecMul]
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.val.2]
    rw [show (2 * (1 : ℝ) ^ 2) • x.val.1 - x.val.1 = (2 : ℝ) • x.val.1 - (1 : ℝ) • x.val.1 by
      simp, ← sub_smul]
    norm_num

/-- Underlying Euclidean coordinate formula for `qMul` on `SphereQuandle n`. -/
theorem sphereQuandle_qMul_coe {n : ℕ} (x y : SphereQuandle n) :
    (qMul x y).val.1 = (2 * ⟪x.val.1, y.val.1⟫_ℝ) • y.val.1 - x.val.1 := rfl

/-- Scaling identity `(c₁ • x) * (c₂ • y) = c₁ • (2 * c₂^2 * ⟪x, y⟫_ℝ • y - x)` for unit vectors
`x, y : SphereQuandle n`. -/
theorem sphereQuandle_qMul_smul_scale {n : ℕ} (c₁ c₂ : ℝ) (x y : SphereQuandle n) :
    sphereVecMul (c₁ • x.val.1) (c₂ • y.val.1) =
      c₁ • ((2 * c₂ ^ 2 * ⟪x.val.1, y.val.1⟫_ℝ) • y.val.1 - x.val.1) :=
  sphereVecMul_smul c₁ c₂ x.val.1 y.val.1

/-- Sign invariance: `(-x) * y = -(x * y)` on `SphereQuandle n`. -/
theorem sphereQuandle_neg_qMul {n : ℕ} (x y : SphereQuandle n) :
    qMul (-x) y = -(qMul x y) := by
  refine SphereQuandle.ext (Subtype.ext ?_)
  change (qMul (-x) y).val.1 = -(qMul x y).val.1
  rw [sphereQuandle_qMul_coe, SphereQuandle.val_neg, sphereQuandle_qMul_coe]
  simp [inner_neg_left, neg_smul, sub_eq_add_neg]
  abel

/-- Sign invariance: `x * (-y) = x * y` on `SphereQuandle n`. -/
theorem sphereQuandle_qMul_neg {n : ℕ} (x y : SphereQuandle n) :
    qMul x (-y) = qMul x y := by
  refine SphereQuandle.ext (Subtype.ext ?_)
  rw [sphereQuandle_qMul_coe, SphereQuandle.val_neg, sphereQuandle_qMul_coe]
  simp [inner_neg_right, smul_neg]

/-- Sign invariance: `(-x) * (-y) = -(x * y)` on `SphereQuandle n`. -/
theorem sphereQuandle_neg_qMul_neg {n : ℕ} (x y : SphereQuandle n) :
    qMul (-x) (-y) = -(qMul x y) := by
  rw [sphereQuandle_neg_qMul, sphereQuandle_qMul_neg]

/-- Unified antipodal sign invariance `(a • x) * (b • y) = a • (x * y)` for `a b : ℤˣ` on
`SphereQuandle n`. -/
theorem sphereQuandle_intUnits_smul_qMul {n : ℕ} (a b : ℤˣ) (x y : SphereQuandle n) :
    qMul (a • x) (b • y) = a • qMul x y := by
  obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b
  · simp
  · simp only [one_smul, SphereQuandle.neg_one_smul, sphereQuandle_qMul_neg]
  · simp only [one_smul, SphereQuandle.neg_one_smul, sphereQuandle_neg_qMul]
  · simp only [SphereQuandle.neg_one_smul, sphereQuandle_neg_qMul_neg]

/-- `SphereQuandle n` is a topological quandle for every `n : ℕ`. -/
theorem isTopologicalQuandle_sphereQuandle (n : ℕ) : IsTopologicalQuandle (SphereQuandle n) := by
  have hvec : Continuous (fun x : SphereQuandle n ↦ x.val.1) :=
    continuous_subtype_val.comp continuous_induced_dom
  have hinner : Continuous (fun p : SphereQuandle n × SphereQuandle n ↦ ⟪p.1.val.1, p.2.val.1⟫_ℝ) :=
    by fun_prop
  have hcont : Continuous (fun p : SphereQuandle n × SphereQuandle n ↦ qMul p.1 p.2) := by
    refine continuous_induced_rng.mpr (Continuous.subtype_mk ?_ _)
    change Continuous (fun p : SphereQuandle n × SphereQuandle n ↦
      (2 * ⟪p.1.val.1, p.2.val.1⟫_ℝ) • p.2.val.1 - p.1.val.1)
    exact ((continuous_const.mul hinner).smul
      (hvec.comp continuous_snd)).sub (hvec.comp continuous_fst)
  rw [isTopologicalQuandle_iff]
  refine ⟨hcont, fun y ↦ ?_⟩
  rw [qRightMul_eq_innerAut]
  have hr : Continuous (fun x : SphereQuandle n ↦ qMul x y) := by
    refine continuous_induced_rng.mpr (Continuous.subtype_mk ?_ _)
    change Continuous (fun x : SphereQuandle n ↦
      (2 * ⟪x.val.1, y.val.1⟫_ℝ) • y.val.1 - x.val.1)
    fun_prop
  refine ((Rack.innerAut y).toEquiv.isHomeomorph_iff).mpr ⟨hr, ?_⟩
  have hsymm : ⇑(Rack.innerAut y).toEquiv.symm = fun x ↦ qMul x y := by
    funext x
    refine ((Rack.innerAut y).toEquiv.symm_apply_eq).mpr ?_
    refine SphereQuandle.ext (Subtype.ext ?_)
    change x.val.1 = (qMul (qMul x y) y).val.1
    rw [sphereQuandle_qMul_coe, sphereQuandle_qMul_coe]
    exact (sphereVecMul_cancel (mem_sphere_zero_iff_norm.mp y.val.2) x.val.1).symm
  rw [hsymm]
  exact hr

/-- Real projective space $\mathbb{RP}^n$ equipped with the topological quandle structure induced
from `SphereQuandle n` modulo antipodes. -/
@[ext]
structure RPQuandle (n : ℕ) where
  /-- Wraps a point of `TauCeti.RealProjectiveSpace n` into `RPQuandle n`. -/
  ofVal ::
  /-- Underlying point in `TauCeti.RealProjectiveSpace n`. -/
  val : TauCeti.RealProjectiveSpace n

/-- Extracting `.val` after `RPQuandle.ofVal` recovers `p`. -/
@[simp] theorem RPQuandle.val_ofVal {n : ℕ} (p : TauCeti.RealProjectiveSpace n) :
    (RPQuandle.ofVal p).val = p := rfl

/-- Wrapping `p.val` via `RPQuandle.ofVal` recovers `p`. -/
@[simp] theorem RPQuandle.ofVal_val {n : ℕ} (p : RPQuandle n) :
    RPQuandle.ofVal p.val = p := rfl

noncomputable instance instTopologicalSpaceRPQuandle (n : ℕ) :
    TopologicalSpace (RPQuandle n) :=
  TopologicalSpace.induced RPQuandle.val inferInstance

/-- Canonical homeomorphism `RPQuandle n ≃ₜ TauCeti.RealProjectiveSpace n`. -/
noncomputable def rpHomeomorph (n : ℕ) : RPQuandle n ≃ₜ TauCeti.RealProjectiveSpace n where
  toFun := RPQuandle.val
  invFun := RPQuandle.ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- `RPQuandle n` is nonempty for every `n : ℕ`. -/
instance instNonemptyRPQuandle (n : ℕ) : Nonempty (RPQuandle n) :=
  ⟨RPQuandle.ofVal (Classical.arbitrary (TauCeti.RealProjectiveSpace n))⟩

/-- `RPQuandle n` is compact for every `n : ℕ`. -/
instance instCompactSpaceRPQuandle (n : ℕ) : CompactSpace (RPQuandle n) :=
  (rpHomeomorph n).symm.compactSpace

/-- `RPQuandle n` is Hausdorff for every `n : ℕ`. -/
instance instT2SpaceRPQuandle (n : ℕ) : T2Space (RPQuandle n) :=
  (rpHomeomorph n).isEmbedding.t2Space

/-- Canonical antipodal quotient projection `SphereQuandle n → RPQuandle n`. -/
noncomputable def rpMk (n : ℕ) (x : SphereQuandle n) : RPQuandle n :=
  RPQuandle.ofVal (TauCeti.RealProjectiveSpace.mk n x.val)

/-- Antipodal unit vectors map to the same point under `rpMk n`. -/
@[simp] theorem rpMk_neg {n : ℕ} (x : SphereQuandle n) : rpMk n (-x) = rpMk n x := by
  exact congrArg RPQuandle.ofVal (TauCeti.RealProjectiveSpace.mk_neg n x.val)

/-- Two points of `SphereQuandle n` project to the same point of `RPQuandle n` iff they are
equal or antipodal. -/
theorem rpMk_eq_rpMk_iff {n : ℕ} (x y : SphereQuandle n) :
    rpMk n x = rpMk n y ↔ x = y ∨ x = -y := by
  simp only [rpMk, RPQuandle.ext_iff,
    TauCeti.RealProjectiveSpace.mk_eq_mk_iff, SphereQuandle.ext_iff, SphereQuandle.val_neg]

/-- Induction principle for `RPQuandle n` along `rpMk n`. -/
@[elab_as_elim] theorem rpInd {n : ℕ} {motive : RPQuandle n → Prop}
    (h : ∀ x : SphereQuandle n, motive (rpMk n x)) (p : RPQuandle n) : motive p := by
  obtain ⟨q⟩ := p
  induction q using TauCeti.RealProjectiveSpace.inductionOn with
  | h x => exact h (.ofVal x)

/-- Lifting an antipodal-invariant function `SphereQuandle n → α` to `RPQuandle n → α`. -/
noncomputable def rpLift {α : Sort*} {n : ℕ} (f : SphereQuandle n → α)
    (hf : ∀ x : SphereQuandle n, f (-x) = f x) (p : RPQuandle n) : α :=
  TauCeti.RealProjectiveSpace.lift n (fun x ↦ f (.ofVal x)) (fun x ↦ hf (.ofVal x)) p.val

/-- Evaluation of `rpLift` on `rpMk n x`. -/
@[simp] theorem rpLift_mk {α : Sort*} {n : ℕ} (f : SphereQuandle n → α)
    (hf : ∀ x : SphereQuandle n, f (-x) = f x) (x : SphereQuandle n) :
    rpLift f hf (rpMk n x) = f x :=
  TauCeti.RealProjectiveSpace.lift_mk n (fun u ↦ f (.ofVal u)) (fun u ↦ hf (.ofVal u)) x.val

/-- The projection `rpMk n : SphereQuandle n → RPQuandle n` is an open quotient map (via
`TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk`). -/
theorem isOpenQuotientMap_rpMk (n : ℕ) : IsOpenQuotientMap (rpMk n) := by
  have hcomp : rpMk n =
      (rpHomeomorph n).symm ∘ TauCeti.RealProjectiveSpace.mk n ∘ (sphereHomeomorph n) := rfl
  rw [hcomp]
  exact (rpHomeomorph n).symm.isOpenQuotientMap.comp
    ((TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n).comp
      (sphereHomeomorph n).isOpenQuotientMap)

/-- Auxiliary lifted action for a fixed sphere element on `RPQuandle n`. -/
noncomputable def rpActAux {n : ℕ} (x : SphereQuandle n) : RPQuandle n → RPQuandle n :=
  rpLift (fun y ↦ rpMk n (x ◃ y)) fun y ↦ by
    change rpMk n (qMul (-y) x) = rpMk n (qMul y x)
    rw [sphereQuandle_neg_qMul, rpMk_neg]

/-- Quandle action on `RPQuandle n` descended from `SphereQuandle n`. -/
noncomputable def rpAct {n : ℕ} (p q : RPQuandle n) : RPQuandle n :=
  rpLift (fun x ↦ rpActAux x q) (fun x ↦ by
    induction q using rpInd with | h y =>
    simp only [rpActAux, rpLift_mk]
    change rpMk n (qMul y (-x)) = rpMk n (qMul y x)
    rw [sphereQuandle_qMul_neg]) p

/-- Evaluation of `rpAct` on `rpMk n` representatives. -/
theorem rpAct_mk_mk {n : ℕ} (x y : SphereQuandle n) :
    rpAct (rpMk n x) (rpMk n y) = rpMk n (x ◃ y) := by
  simp only [rpAct, rpActAux, rpLift_mk]

/-- Quotient quandle structure on `RPQuandle n` induced by `SphereQuandle n`. -/
noncomputable instance instQuandleRPQuandle (n : ℕ) : Quandle (RPQuandle n) where
  act := rpAct
  invAct := rpAct
  self_distrib {p q r} := by
    induction p using rpInd with | h x =>
    induction q using rpInd with | h y =>
    induction r using rpInd with | h z =>
    simp only [rpAct_mk_mk]
    exact congrArg (rpMk n) Shelf.self_distrib
  left_inv p q := by
    induction p using rpInd with | h x =>
    induction q using rpInd with | h y =>
    rw [rpAct_mk_mk, rpAct_mk_mk]
    exact congrArg (rpMk n) (Rack.invAct_act_eq x y)
  right_inv p q := by
    induction p using rpInd with | h x =>
    induction q using rpInd with | h y =>
    rw [rpAct_mk_mk, rpAct_mk_mk]
    exact congrArg (rpMk n) (Rack.act_invAct_eq x y)
  fix {p} := by
    induction p using rpInd with | h x =>
    rw [rpAct_mk_mk, Quandle.fix]

/-- Multiplication on `RPQuandle n` satisfies `[x] * [y] = [x * y]`. -/
theorem rpQuandle_qMul_mk {n : ℕ} (x y : SphereQuandle n) :
    qMul (rpMk n x) (rpMk n y) = rpMk n (qMul x y) := by
  rw [qMul_eq_act, qMul_eq_act]
  exact rpAct_mk_mk y x

/-- Canonical surjective quandle homomorphism `SphereQuandle n →◃ RPQuandle n`. -/
noncomputable def rpMkHom (n : ℕ) : SphereQuandle n →◃ RPQuandle n where
  toFun := rpMk n
  map_act' {x y} := (rpAct_mk_mk x y).symm

/-- `RPQuandle n` is a topological quandle for every `n : ℕ`, using openness of the quotient map
`TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk`. -/
theorem isTopologicalQuandle_rpQuandle (n : ℕ) : IsTopologicalQuandle (RPQuandle n) := by
  have hq : IsOpenQuotientMap (rpMk n) := isOpenQuotientMap_rpMk n
  have hprod : IsOpenQuotientMap (Prod.map (rpMk n) (rpMk n)) := hq.prodMap hq
  have hs : IsTopologicalQuandle (SphereQuandle n) := isTopologicalQuandle_sphereQuandle n
  have hcont : Continuous (fun p : RPQuandle n × RPQuandle n ↦ qMul p.1 p.2) := by
    rw [← hprod.continuous_comp_iff]
    have hcomm : (fun p : RPQuandle n × RPQuandle n ↦ qMul p.1 p.2) ∘
        Prod.map (rpMk n) (rpMk n) =
        rpMk n ∘ (fun p : SphereQuandle n × SphereQuandle n ↦ qMul p.1 p.2) := by
      funext p
      exact rpQuandle_qMul_mk p.1 p.2
    rw [hcomm]
    exact hq.continuous.comp hs.continuous_qMul
  rw [isTopologicalQuandle_iff]
  refine ⟨hcont, fun y ↦ ?_⟩
  rw [qRightMul_eq_innerAut]
  have hr : Continuous (fun x : RPQuandle n ↦ qMul x y) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  refine ((Rack.innerAut y).toEquiv.isHomeomorph_iff).mpr ⟨hr, ?_⟩
  have hsymm : ⇑(Rack.innerAut y).toEquiv.symm = fun x ↦ qMul x y := funext fun _ ↦ rfl
  rw [hsymm]
  exact hr

end SphereAndProjective

/-! ### 4. Finite 4-Vertex Directed Graph and Poset (Example 3.2) -/

section Example32

/-- Four-element vertex set `V = {a, b, c, d}`. -/
inductive Ex32Vertex : Type
  | a
  | b
  | c
  | d
  deriving DecidableEq

/-- Canonical equivalence `Ex32Vertex ≃ Fin 4`. -/
def ex32EquivFin4 : Ex32Vertex ≃ Fin 4 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
  invFun
    | 0 => .a
    | 1 => .b
    | 2 => .c
    | 3 => .d
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeEx32Vertex : Fintype Ex32Vertex :=
  Fintype.ofEquiv (Fin 4) ex32EquivFin4.symm

/-- Edge relation `E = {b < a, c < a, a < d}` on `Ex32Vertex`. -/
def ex32Rel : Ex32Vertex → Ex32Vertex → Prop
  | .b, .a => True
  | .c, .a => True
  | .a, .d => True
  | _, _ => False

instance instDecidableRelEx32Rel : DecidableRel ex32Rel
  | .b, .a => isTrue trivial
  | .c, .a => isTrue trivial
  | .a, .d => isTrue trivial
  | .a, .a | .a, .b | .a, .c | .b, .b | .b, .c | .b, .d | .c, .b | .c, .c | .c, .d
  | .d, .a | .d, .b | .d, .c | .d, .d => isFalse id

/-- Directed graph `G = (V, E)` with arc set `{b < a, c < a, a < d}`. -/
def ex32Digraph : Digraph Ex32Vertex := ⟨ex32Rel⟩

/-- Explicit arc listing `{b < a, c < a, a < d}` for `ex32Digraph`. -/
theorem ex32Digraph_adj_iff (u v : Ex32Vertex) :
    ex32Digraph.Adj u v ↔ (u = .b ∧ v = .a) ∨ (u = .c ∧ v = .a) ∨ (u = .a ∧ v = .d) := by
  cases u <;> cases v <;> simp [ex32Digraph, ex32Rel]

private def ex32Rank : Ex32Vertex → ℕ
  | .b => 0
  | .c => 0
  | .a => 1
  | .d => 2

/-- Acyclicity of `ex32Rel`. -/
theorem ex32Rel_acyclic : ∀ x : Ex32Vertex, ¬ Relation.TransGen ex32Rel x x :=
  acyclic_of_rank ex32Rel ex32Rank fun x y hxy ↦ by
    cases x <;> cases y <;> simp_all [ex32Rel, ex32Rank]

/-- Transitive-closure partial order on `Ex32Vertex` induced by `ex32Rel`. -/
@[instance_reducible]
def ex32PartialOrder : PartialOrder Ex32Vertex :=
  acyclic_reflTransGen_partialOrder ex32Rel ex32Rel_acyclic

/-- Strict comparability relations in `ex32PartialOrder`. -/
theorem ex32_order_relations :
    ex32PartialOrder.lt .b .a ∧ ex32PartialOrder.lt .c .a ∧ ex32PartialOrder.lt .a .d ∧
      ex32PartialOrder.lt .b .d ∧ ex32PartialOrder.lt .c .d ∧
      ¬ ex32PartialOrder.lt .b .c ∧ ¬ ex32PartialOrder.lt .a .b := by
  have hlt_iff (u v : Ex32Vertex) : ex32PartialOrder.lt u v ↔ Relation.TransGen ex32Rel u v :=
    acyclic_reflTransGen_partialOrder_lt_iff_transGen ex32Rel_acyclic u v
  simp only [hlt_iff]
  have hstep : ∀ u v : Ex32Vertex, ex32Rel u v → ex32Rank u < ex32Rank v := by
    intro u v huv
    cases u <;> cases v <;> simp_all [ex32Rel, ex32Rank]
  have hlt : ∀ u v : Ex32Vertex, Relation.TransGen ex32Rel u v → ex32Rank u < ex32Rank v := by
    intro u v huv
    induction huv with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  exact ⟨Relation.TransGen.single trivial, Relation.TransGen.single trivial,
    Relation.TransGen.single trivial,
    Relation.TransGen.tail (Relation.TransGen.single (show ex32Rel .b .a from trivial))
      (show ex32Rel .a .d from trivial),
    Relation.TransGen.tail (Relation.TransGen.single (show ex32Rel .c .a from trivial))
      (show ex32Rel .a .d from trivial),
    fun h ↦ absurd (hlt .b .c h) (by decide),
    fun h ↦ absurd (hlt .a .b h) (by decide)⟩

/-- The directed graph `ex32Digraph` is bipartite with parts `{b, c, d}` and `{a}`. -/
theorem isBipartite_ex32Digraph : Digraph.IsBipartite ex32Digraph := by
  rw [Digraph.isBipartite_iff]
  refine ⟨{.b, .c, .d}, {.a}, ?_⟩
  rw [Digraph.isBipartiteWith_iff_mem_of_adj_of_loopless (fun x hx ↦ by cases x <;> exact hx)]
  refine ⟨Set.disjoint_left.mpr fun x hx hxa ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun u v huv ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl <;> simp at hxa
  · cases x <;> simp
  · rw [ex32Digraph_adj_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The induced poset `ex32PartialOrder` is connected. -/
theorem isConnectedPoset_ex32 : @IsConnectedPoset Ex32Vertex ex32PartialOrder := by
  let _ := ex32PartialOrder
  rw [isConnectedPoset_iff]
  have hab : (Order.comparabilityGraph Ex32Vertex).Adj .b .a :=
    Or.inl ((acyclic_reflTransGen_partialOrder_lt_iff_transGen ex32Rel_acyclic .b .a).mpr
      (Relation.TransGen.single trivial))
  have hac : (Order.comparabilityGraph Ex32Vertex).Adj .c .a :=
    Or.inl ((acyclic_reflTransGen_partialOrder_lt_iff_transGen ex32Rel_acyclic .c .a).mpr
      (Relation.TransGen.single trivial))
  have had : (Order.comparabilityGraph Ex32Vertex).Adj .a .d :=
    Or.inl ((acyclic_reflTransGen_partialOrder_lt_iff_transGen ex32Rel_acyclic .a .d).mpr
      (Relation.TransGen.single trivial))
  have reach_a (v : Ex32Vertex) : (Order.comparabilityGraph Ex32Vertex).Reachable v .a := by
    cases v
    · exact SimpleGraph.Reachable.refl Ex32Vertex.a
    · exact hab.reachable
    · exact hac.reachable
    · exact had.symm.reachable
  exact fun u v ↦ (reach_a u).trans (reach_a v).symm

end Example32

/-! ### 5. Complete Bipartite Graph $K_{2,3}$ on $\{4, 5\} \cup \{1, 2, 3\}$ (Example 3.5) -/

section Example35

/-- Five-element vertex set `V = {1, 2, 3, 4, 5}` of $K_{2,3}$. -/
abbrev Ex35Vertex : Type := {k : ℕ // k ∈ Finset.Icc 1 5}

/-- First part `V₁ = {4, 5}` of the $K_{2,3}$ bipartition. -/
def ex35V₁ : Set Ex35Vertex := {v | v.1 = 4 ∨ v.1 = 5}

/-- Second part `V₂ = {1, 2, 3}` of the $K_{2,3}$ bipartition. -/
def ex35V₂ : Set Ex35Vertex := {v | v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3}

/-- The two parts `V₁ = {4, 5}` and `V₂ = {1, 2, 3}` are disjoint. -/
theorem ex35V₁_disjoint_ex35V₂ : Disjoint ex35V₁ ex35V₂ := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rcases hv₁ with h | h <;> rcases hv₂ with h' | h' | h' <;> omega

/-- The union `V₁ ∪ V₂` covers `Ex35Vertex`. -/
theorem ex35V₁_union_ex35V₂ : ex35V₁ ∪ ex35V₂ = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true, ex35V₁, ex35V₂, Set.mem_ofPred_eq]
  have hv := Finset.mem_Icc.mp v.2
  omega

/-- Complete bipartite directed graph on `V = {4, 5} ∪ {1, 2, 3}` oriented from `V₁` to `V₂`. -/
def ex35Digraph : Digraph Ex35Vertex := ⟨fun u v ↦ u ∈ ex35V₁ ∧ v ∈ ex35V₂⟩

/-- `ex35Digraph` is bipartite with parts `V₁` and `V₂`. -/
theorem isBipartiteWith_ex35Digraph :
    Digraph.IsBipartiteWith ex35Digraph ex35V₁ ex35V₂ := by
  rw [Digraph.isBipartiteWith_iff_mem_of_adj_of_loopless]
  · exact ⟨ex35V₁_disjoint_ex35V₂, ex35V₁_union_ex35V₂, fun _ _ huv ↦ Or.inl huv⟩
  · intro x hx
    exact Set.disjoint_left.mp ex35V₁_disjoint_ex35V₂ hx.1 hx.2

/-- `ex35Digraph` is complete bipartite with parts `V₁` and `V₂`. -/
theorem isCompleteBipartiteWith_ex35Digraph :
    Digraph.IsCompleteBipartiteWith ex35Digraph ex35V₁ ex35V₂ := by
  rw [Digraph.isCompleteBipartiteWith_iff]
  exact ⟨isBipartiteWith_ex35Digraph, fun _ _ hu hv ↦ Or.inl ⟨hu, hv⟩⟩

/-- `ex35Digraph` is a complete bipartite digraph. -/
theorem isCompleteBipartite_ex35Digraph : Digraph.IsCompleteBipartite ex35Digraph := by
  rw [Digraph.isCompleteBipartite_iff]
  exact ⟨ex35V₁, ex35V₂, isCompleteBipartiteWith_ex35Digraph⟩

/-- Underlying undirected simple graph $K_{2,3}$ on `V = {4, 5} ∪ {1, 2, 3}`. -/
def ex35SimpleGraph : SimpleGraph Ex35Vertex where
  Adj u v := (u ∈ ex35V₁ ∧ v ∈ ex35V₂) ∨ (u ∈ ex35V₂ ∧ v ∈ ex35V₁)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ Set.disjoint_left.mp ex35V₁_disjoint_ex35V₂ h1.1 h1.2)
    (fun h2 ↦ Set.disjoint_left.mp ex35V₁_disjoint_ex35V₂ h2.2 h2.1)⟩

/-- `ex35SimpleGraph` satisfies `SimpleGraph.IsBipartiteWith` with parts `V₁` and `V₂`. -/
theorem isBipartiteWith_ex35SimpleGraph :
    ex35SimpleGraph.IsBipartiteWith ex35V₁ ex35V₂ :=
  ⟨ex35V₁_disjoint_ex35V₂, fun _ _ h ↦ h⟩

/-- Every vertex in `V₁ = {4, 5}` is adjacent in `ex35SimpleGraph` to every vertex in
`V₂ = {1, 2, 3}`. -/
theorem isCompleteBetween_ex35SimpleGraph :
    ex35SimpleGraph.IsCompleteBetween ex35V₁ ex35V₂ :=
  fun _ hu _ hv ↦ Or.inl ⟨hu, hv⟩

/-- Explicit graph isomorphism identifying `ex35SimpleGraph` with Mathlib's
`completeBipartiteGraph (Fin 2) (Fin 3)` ($K_{2,3}$). -/
def ex35IsoCompleteBipartite :
    ex35SimpleGraph ≃g completeBipartiteGraph (Fin 2) (Fin 3) where
  toFun v :=
    match v.1 with
    | 4 => .inl 0
    | 5 => .inl 1
    | 1 => .inr 0
    | 2 => .inr 1
    | _ => .inr 2
  invFun
    | .inl 0 => ⟨4, by decide⟩
    | .inl 1 => ⟨5, by decide⟩
    | .inr 0 => ⟨1, by decide⟩
    | .inr 1 => ⟨2, by decide⟩
    | .inr 2 => ⟨3, by decide⟩
  left_inv := fun ⟨k, hk⟩ ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk5⟩
    interval_cases k <;> rfl
  right_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  map_rel_iff' {u v} := by
    obtain ⟨ku, hku⟩ := u
    obtain ⟨kv, hkv⟩ := v
    rcases Finset.mem_Icc.mp hku with ⟨hu1, hu5⟩
    rcases Finset.mem_Icc.mp hkv with ⟨hv1, hv5⟩
    interval_cases ku <;> interval_cases kv <;>
      simp [ex35SimpleGraph, ex35V₁, ex35V₂]

end Example35

/-! ### 6. Power Set Poset $(\mathcal{P}(X), \subseteq)$ (Example 3.6) -/

section PowerSetPoset

/-- Adjacency in `digraphOfPartialOrder (Set X)` is strict inclusion `A ⊂ B`. -/
theorem digraphOfPartialOrder_set_adj {X : Type*} (A B : Set X) :
    (digraphOfPartialOrder (Set X)).Adj A B ↔ A ⊂ B := by
  rw [digraphOfPartialOrder_adj]

/-- For every type `X`, the power set `(Set X, ⊆)` is a connected poset: any two subsets
`A, B : Set X` are connected through `∅`. -/
theorem isConnectedPoset_set (X : Type*) : IsConnectedPoset (Set X) := by
  rw [isConnectedPoset_iff]
  have reach_empty (A : Set X) :
      (Order.comparabilityGraph (Set X)).Reachable A ∅ := by
    by_cases hA : A = ∅
    · subst hA
      exact SimpleGraph.Reachable.refl ∅
    · refine SimpleGraph.Adj.reachable ?_
      rw [Order.comparabilityGraph_adj]
      exact Or.inr (ssubset_iff_subset_ne.mpr ⟨Set.empty_subset A, Ne.symm hA⟩)
  exact fun A B ↦ (reach_empty A).trans (reach_empty B).symm

end PowerSetPoset

/-! ### 7. Poset Isomorphism on $\mathbb{Z}_8$ via $f(x) = 3x - 2$ (Example 3.7) -/

section ZMod8Iso

/-- Involution `f(x) = 3x - 2` on `ZMod 8`. -/
def zmod8Map (x : ZMod 8) : ZMod 8 := 3 * x - 2

/-- `zmod8Map` is an involution (`f (f x) = x`) on `ZMod 8`. -/
theorem zmod8Map_involutive : Function.Involutive zmod8Map := by
  intro x
  dsimp [zmod8Map]
  ring_nf
  rw [(by decide : (9 : ZMod 8) = 1), (by decide : (8 : ZMod 8) = 0)]
  ring

/-- `zmod8Map` bundled as a bijection `ZMod 8 ≃ ZMod 8`. -/
def zmod8Equiv : ZMod 8 ≃ ZMod 8 :=
  zmod8Map_involutive.toPerm zmod8Map

/-- Evaluation of `zmod8Equiv`. -/
@[simp] theorem zmod8Equiv_apply (x : ZMod 8) : zmod8Equiv x = 3 * x - 2 := rfl

/-- Evaluation of `zmod8Equiv.symm`. -/
@[simp] theorem zmod8Equiv_symm_apply (x : ZMod 8) : zmod8Equiv.symm x = 3 * x - 2 := rfl

/-- Generating cover relation `<₁` on `ZMod 8`: `2k < 2k + 1` and `2k < 2k - 1`. -/
def zmod8RelOne (x y : ZMod 8) : Prop :=
  x.val % 2 = 0 ∧ (y = x + 1 ∨ y = x - 1)

/-- Generating cover relation `<₃` on `ZMod 8`: `2k < 2k + 3` and `2k < 2k - 3`. -/
def zmod8RelThree (x y : ZMod 8) : Prop :=
  x.val % 2 = 0 ∧ (y = x + 3 ∨ y = x - 3)

instance instDecidableRelZMod8RelOne : DecidableRel zmod8RelOne := fun x y ↦
  inferInstanceAs (Decidable (x.val % 2 = 0 ∧ (y = x + 1 ∨ y = x - 1)))

instance instDecidableRelZMod8RelThree : DecidableRel zmod8RelThree := fun x y ↦
  inferInstanceAs (Decidable (x.val % 2 = 0 ∧ (y = x + 3 ∨ y = x - 3)))

/-- Acyclicity of `zmod8RelOne`. -/
theorem zmod8RelOne_acyclic : ∀ x : ZMod 8, ¬ Relation.TransGen zmod8RelOne x x :=
  acyclic_of_rank zmod8RelOne (fun x : ZMod 8 ↦ x.val % 2) fun x y hxy ↦ by
    revert x y hxy
    decide

/-- Acyclicity of `zmod8RelThree`. -/
theorem zmod8RelThree_acyclic : ∀ x : ZMod 8, ¬ Relation.TransGen zmod8RelThree x x :=
  acyclic_of_rank zmod8RelThree (fun x : ZMod 8 ↦ x.val % 2) fun x y hxy ↦ by
    revert x y hxy
    decide

/-- Partial order `(ZMod 8, ≤₁)` generated by `zmod8RelOne`. -/
@[instance_reducible]
def zmod8PartialOrderOne : PartialOrder (ZMod 8) :=
  acyclic_reflTransGen_partialOrder zmod8RelOne zmod8RelOne_acyclic

/-- Partial order `(ZMod 8, ≤₃)` generated by `zmod8RelThree`. -/
@[instance_reducible]
def zmod8PartialOrderThree : PartialOrder (ZMod 8) :=
  acyclic_reflTransGen_partialOrder zmod8RelThree zmod8RelThree_acyclic

/-- `zmod8Map` intertwines `zmod8RelOne` and `zmod8RelThree` (`x <₁ y ↔ f(x) <₃ f(y)`). -/
theorem zmod8Map_preserves_relOne_relThree (x y : ZMod 8) :
    zmod8RelOne x y ↔ zmod8RelThree (zmod8Map x) (zmod8Map y) := by
  revert x y
  decide

private lemma reflTransGen_map_iff {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (e : α ≃ β) (he : ∀ x y : α, r₁ x y ↔ r₂ (e x) (e y)) (x y : α) :
    Relation.ReflTransGen r₁ x y ↔ Relation.ReflTransGen r₂ (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ((he _ _).mp hbc)
  · intro h
    have hinv : ∀ u v : β, r₂ u v → r₁ (e.symm u) (e.symm v) := fun u v huv ↦
      (he (e.symm u) (e.symm v)).mpr (by simpa using huv)
    have hback : ∀ u v : β, Relation.ReflTransGen r₂ u v →
        Relation.ReflTransGen r₁ (e.symm u) (e.symm v) := fun u v huv ↦ by
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail (hinv _ _ hbc)
    simpa only [Equiv.symm_apply_apply] using hback (e x) (e y) h

/-- Any bijection `e : α ≃ β` intertwining two acyclic generating relations `r₁, r₂` induces a
poset isomorphism between their transitive-closure partial orders. -/
def orderIso_of_acyclic_rel_equiv {α β : Type*} (r₁ : α → α → Prop) (r₂ : β → β → Prop)
    (h₁ : ∀ x : α, ¬ Relation.TransGen r₁ x x) (h₂ : ∀ y : β, ¬ Relation.TransGen r₂ y y)
    (e : α ≃ β) (he : ∀ x y : α, r₁ x y ↔ r₂ (e x) (e y)) :
    @OrderIso α β (acyclic_reflTransGen_partialOrder r₁ h₁).toLE
      (acyclic_reflTransGen_partialOrder r₂ h₂).toLE where
  toEquiv := e
  map_rel_iff' {x y} := by
    rw [acyclic_reflTransGen_partialOrder_le_iff, acyclic_reflTransGen_partialOrder_le_iff]
    exact (reflTransGen_map_iff e he x y).symm

/-- `f(x) = 3x - 2` induces a poset isomorphism `(ZMod 8, ≤₁) ≃o (ZMod 8, ≤₃)`. -/
def zmod8OrderIso :
    @OrderIso (ZMod 8) (ZMod 8) zmod8PartialOrderOne.toLE zmod8PartialOrderThree.toLE :=
  orderIso_of_acyclic_rel_equiv zmod8RelOne zmod8RelThree zmod8RelOne_acyclic zmod8RelThree_acyclic
    zmod8Equiv zmod8Map_preserves_relOne_relThree

/-- Evaluation of `zmod8OrderIso`. -/
@[simp] theorem zmod8OrderIso_apply (x : ZMod 8) : zmod8OrderIso x = 3 * x - 2 := rfl

/-- Evaluation of `zmod8OrderIso.symm`. -/
@[simp] theorem zmod8OrderIso_symm_apply (x : ZMod 8) :
    @OrderIso.symm (ZMod 8) (ZMod 8) zmod8PartialOrderOne.toLE zmod8PartialOrderThree.toLE
      zmod8OrderIso x = 3 * x - 2 := rfl

end ZMod8Iso

end Papers.arxiv_2209_14518
