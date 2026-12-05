module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.ProperCartan
public import Papers.arxiv_2203_15620.StronglyPrincipal
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Étale Groupoids and Equivalence

This module formalizes the Appendix (`\label{sec:etale}`, `main.tex:1625–1694`) of van Wyk and
Williams (*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Rieffel Situation 4 / Subgroup Action Groupoid Equivalence (`\label{ex-sit-8}`,
   `main.tex:1637–1660`)**: for a closed subgroup `H ≤ G` and a right `H`-space `P`, the space
   `Z = G × P` implements a `(G ⋉ (Z / H), H ⋉ (G \ Z))`-equivalence
   (`SubgroupEquivalence.groupoidEquivalence`, `SubgroupEquivalence.equivalentGroupoids`); when `H`
   is discrete and `G` is non-discrete, `ActionCategory H (SubgroupLeftOrbit G H P)` is étale while
   the equivalent groupoid `ActionCategory G (SubgroupRightOrbit G H P)` is not étale
   (`SubgroupEquivalence.etale_vs_nonEtale`).
2. **Irrational Rotation vs Kronecker Flow on the Torus (`\label{ex-sit-8}`,
   `main.tex:1662–1668`)**: for `G = Multiplicative ℝ`, `H = IntSubgroupReal` (`ℤ ≤ ℝ`), and
   `P = RotatedCircle α`, `G \ Z ≃ₜ Circle` intertwines the `ℤ`-action with rotation by `α`
   (`irrationalRotationLeftOrbitHomeomorphCircle`), `Z / H ≃ₜ Circle × Circle` intertwines the
   `ℝ`-action with the Kronecker flow along `(1, α)`
   (`irrationalRotationRightOrbitHomeomorphTorus`), the `ℤ`-action groupoid is étale whereas the
   equivalent `ℝ`-action groupoid is not étale (`irrationalRotation_etale_vs_nonEtale_equivalence`),
   and when `Irrational α` both equivalent groupoids are principal
   (`irrationalRotation_isPrincipalGroupoid`).
3. **Non-Étale Blow-Ups (`\label{lem-gx-converse}`, `main.tex:1674–1693`)**: open source plus open
   unit space characterizes étale groupoids
   (`isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit`, Williams *Tool Kit* Lemma 1.26),
   and if `f : X → G` is a continuous open surjection with `G` non-étale then `BlowUp G f` is
   never étale (`not_isEtaleCategory_blowUp_of_not_isEtaleCategory`,
   `isEtaleGroupoid_blowUp_iff_of_isLocalHomeomorph`).

## Main declarations

- `Papers.arxiv_2203_15620.SubgroupRightOrbit`,
  `Papers.arxiv_2203_15620.SubgroupLeftOrbit`,
  `Papers.arxiv_2203_15620.SubgroupEquivalence.leftOrbitHomeomorph`,
  `Papers.arxiv_2203_15620.SubgroupEquivalence.groupoidEquivalence`,
  `Papers.arxiv_2203_15620.SubgroupEquivalence.equivalentGroupoids`,
  `Papers.arxiv_2203_15620.SubgroupEquivalence.etale_vs_nonEtale`.
- `Papers.arxiv_2203_15620.IntSubgroupReal`,
  `Papers.arxiv_2203_15620.RotatedCircle`,
  `Papers.arxiv_2203_15620.irrationalRotationLeftOrbitHomeomorphCircle`,
  `Papers.arxiv_2203_15620.irrationalRotationRightOrbitHomeomorphTorus`,
  `Papers.arxiv_2203_15620.irrationalRotation_etale_vs_nonEtale_equivalence`,
  `Papers.arxiv_2203_15620.irrationalRotation_isPrincipalGroupoid`.
- `Papers.arxiv_2203_15620.isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit`,
  `Papers.arxiv_2203_15620.not_isEtaleCategory_blowUp_of_not_isEtaleCategory`,
  `Papers.arxiv_2203_15620.isEtaleGroupoid_blowUp_iff_of_isLocalHomeomorph`.

## Source correspondence

- `\label{ex-sit-8}` (`main.tex:1637–1668`):
  `Papers.arxiv_2203_15620.SubgroupEquivalence.groupoidEquivalence`,
  `Papers.arxiv_2203_15620.SubgroupEquivalence.etale_vs_nonEtale`,
  `Papers.arxiv_2203_15620.irrationalRotationLeftOrbitHomeomorphCircle`,
  `Papers.arxiv_2203_15620.irrationalRotationRightOrbitHomeomorphTorus`,
  `Papers.arxiv_2203_15620.irrationalRotation_etale_vs_nonEtale_equivalence`,
  `Papers.arxiv_2203_15620.irrationalRotation_isPrincipalGroupoid`.
- `\label{lem-gx-converse}` (`main.tex:1674–1693`):
  `Papers.arxiv_2203_15620.isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit`,
  `Papers.arxiv_2203_15620.not_isEtaleCategory_blowUp_of_not_isEtaleCategory`,
  `Papers.arxiv_2203_15620.isEtaleGroupoid_blowUp_iff_of_isLocalHomeomorph`.
-/

public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

private def actionLabel {M X : Type*} [Monoid M] [MulAction M X]
    (a : Quiver.Total (ActionCategory M X)) : M :=
  a.hom.hom

private theorem actionLabel_id {M X : Type*} [Monoid M] [MulAction M X]
    (u : ActionCategory M X) :
    actionLabel (⟨u, u, 𝟙 u⟩ : Quiver.Total (ActionCategory M X)) = 1 :=
  rfl

private theorem actionLabel_comp {M X : Type*} [Monoid M] [MulAction M X]
    (a b : Quiver.Total (ActionCategory M X)) (hab : a.right = b.left) :
    actionLabel (a.comp b hab) = actionLabel b * actionLabel a := by
  rcases a with ⟨x, y, f⟩; rcases b with ⟨y', z, g⟩
  dsimp only at hab; subst hab
  dsimp only [actionLabel]
  rw [Quiver.Total.comp_def]
  simp only [eqToHom_refl, Category.id_comp, ActionCategory.comp_hom]

/-! ### 1. Rieffel Situation 4: Subgroup Action Equivalence (`\label{ex-sit-8}`) -/

/-- Right `H`-orbit equivalence on `G × P` (`\label{ex-sit-8}`, `main.tex:1639–1642`):
`gp₁ ≈ gp₂` iff there exists `h : Hᵐᵒᵖ` with `(gp₂.1 * h.unop, h • gp₂.2) = gp₁`. -/
def subgroupRightSetoid (G : Type*) [Group G] (H : Subgroup G) (P : Type*)
    [MulAction Hᵐᵒᵖ P] : Setoid (G × P) where
  r gp₁ gp₂ := ∃ h : Hᵐᵒᵖ, gp₂.1 * (h.unop : G) = gp₁.1 ∧ h • gp₂.2 = gp₁.2
  iseqv :=
    { refl gp := ⟨1, mul_one gp.1, one_smul Hᵐᵒᵖ gp.2⟩
      symm := fun ⟨h, hg, hp⟩ ↦
        ⟨h⁻¹, by rw [← hg, mul_assoc, MulOpposite.unop_inv, Subgroup.coe_inv, mul_inv_cancel,
          mul_one], inv_smul_eq_iff.mpr hp.symm⟩
      trans := fun ⟨h₁, hg₁, hp₁⟩ ⟨h₂, hg₂, hp₂⟩ ↦
        ⟨h₁ * h₂, by rw [MulOpposite.unop_mul, Subgroup.coe_mul, ← mul_assoc, hg₂, hg₁],
          by rw [mul_smul, hp₂, hp₁]⟩ }

/-- Left `G`-orbit equivalence `(g₁, p₁) ≈ (g₂, p₂)` iff `∃ g : G, g * g₁ = g₂ ∧ p₁ = p₂`
(`main.tex:1642–1643`). -/
def subgroupLeftSetoid (G : Type*) [Group G] (P : Type*) : Setoid (G × P) where
  r gp₁ gp₂ := ∃ g : G, g * gp₁.1 = gp₂.1 ∧ gp₁.2 = gp₂.2
  iseqv :=
    { refl _ := ⟨1, one_mul _, rfl⟩
      symm := fun ⟨g, hg, hp⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_mul_cancel_left], hp.symm⟩
      trans := fun ⟨g₁, hg₁, hp₁⟩ ⟨g₂, hg₂, hp₂⟩ ↦
        ⟨g₂ * g₁, by rw [mul_assoc, hg₁, hg₂], hp₁.trans hp₂⟩ }

/-- Right-orbit quotient `(G × P) / H` (`Z / H` in `\label{ex-sit-8}`, `main.tex:1647`). -/
@[expose]
def SubgroupRightOrbit (G : Type*) [Group G] (H : Subgroup G) (P : Type*)
    [MulAction Hᵐᵒᵖ P] : Type _ :=
  Quotient (subgroupRightSetoid G H P)

/-- Left-orbit quotient `G \ (G × P)` (`G \ Z` in `\label{ex-sit-8}`, `main.tex:1647`), indexed
by `(G, H, P)` so that it carries the canonical induced action of `H`. -/
@[expose]
def SubgroupLeftOrbit (G : Type*) [Group G] (_H : Subgroup G) (P : Type*) : Type _ :=
  Quotient (subgroupLeftSetoid G P)

namespace SubgroupEquivalence

section AlgebraicActions

variable (G : Type*) [Group G] (H : Subgroup G) (P : Type*)

/-- Canonical quotient map `G × P → SubgroupRightOrbit G H P`. -/
@[expose]
def mkRightOrbit [MulAction Hᵐᵒᵖ P] (gp : G × P) : SubgroupRightOrbit G H P :=
  Quotient.mk (subgroupRightSetoid G H P) gp

/-- Canonical quotient map `G × P → SubgroupLeftOrbit G H P`. -/
@[expose]
def mkLeftOrbit (gp : G × P) : SubgroupLeftOrbit G H P :=
  Quotient.mk (subgroupLeftSetoid G P) gp

/-- Left `G`-action on `(G × P) / H` via `g' • [g, p] = [g' * g, p]` (`main.tex:1642–1651`). -/
instance instMulActionRightOrbit [MulAction Hᵐᵒᵖ P] :
    MulAction G (SubgroupRightOrbit G H P) where
  smul g' := Quotient.lift (s := subgroupRightSetoid G H P)
    (fun gp : G × P ↦ mkRightOrbit G H P (g' * gp.1, gp.2))
    (by
      rintro gp₁ gp₂ ⟨h, hg, hp⟩
      exact Quotient.sound ⟨h, by dsimp only; rw [mul_assoc, hg], hp⟩)
  one_smul := by
    intro q
    induction q using Quotient.inductionOn with | h gp =>
    exact congrArg (mkRightOrbit G H P) (Prod.ext (one_mul gp.1) rfl)
  mul_smul := by
    intro g₁ g₂ q
    induction q using Quotient.inductionOn with | h gp =>
    exact congrArg (mkRightOrbit G H P) (Prod.ext (mul_assoc g₁ g₂ gp.1) rfl)

@[simp]
theorem smul_mkRightOrbit [MulAction Hᵐᵒᵖ P] (g' : G) (gp : G × P) :
    g' • mkRightOrbit G H P gp = mkRightOrbit G H P (g' * gp.1, gp.2) := by
  exact rfl

/-- Induced `H`-action on `G \ (G × P)` via `h • [g, p] = [g * h⁻¹, p · h⁻¹]`
(`main.tex:1640–1652`). -/
instance instMulActionLeftOrbit [MulAction Hᵐᵒᵖ P] :
    MulAction H (SubgroupLeftOrbit G H P) where
  smul h := Quotient.lift (s := subgroupLeftSetoid G P)
    (fun gp : G × P ↦ mkLeftOrbit G H P
      (gp.1 * ((h⁻¹ : H) : G), MulOpposite.op (h⁻¹ : H) • gp.2))
    (by
      rintro gp₁ gp₂ ⟨g, hg, hp⟩
      exact Quotient.sound
        ⟨g, by dsimp only; rw [← mul_assoc, hg], congrArg (MulOpposite.op (h⁻¹ : H) • ·) hp⟩)
  one_smul := by
    intro q
    induction q using Quotient.inductionOn with | h gp =>
    refine congrArg (mkLeftOrbit G H P) (Prod.ext ?_ ?_)
    · simp only [inv_one, OneMemClass.coe_one, mul_one]
    · simp only [inv_one, MulOpposite.op_one, one_smul]
  mul_smul := by
    intro h₁ h₂ q
    induction q using Quotient.inductionOn with | h gp =>
    refine congrArg (mkLeftOrbit G H P) (Prod.ext ?_ ?_)
    · simp only [mul_inv_rev, Subgroup.coe_mul, mul_assoc]
    · simp only [mul_inv_rev, MulOpposite.op_mul, mul_smul]

@[simp]
theorem smul_mkLeftOrbit [MulAction Hᵐᵒᵖ P] (h : H) (gp : G × P) :
    h • mkLeftOrbit G H P gp =
      mkLeftOrbit G H P (gp.1 * ((h⁻¹ : H) : G), MulOpposite.op (h⁻¹ : H) • gp.2) := by
  exact rfl

end AlgebraicActions

section LeftOrbitHomeomorph

variable (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G)
  (P : Type*) [TopologicalSpace P]

instance instTopologicalSpaceLeftOrbit :
    TopologicalSpace (SubgroupLeftOrbit G H P) :=
  TopologicalSpace.coinduced (mkLeftOrbit G H P) inferInstance

/-- Homeomorphism `G \ (G × P) ≃ₜ P` identifying `[g, p]` with `p` (`main.tex:1663`). -/
def leftOrbitHomeomorph : SubgroupLeftOrbit G H P ≃ₜ P where
  toFun := Quotient.lift (s := subgroupLeftSetoid G P) Prod.snd (by rintro _ _ ⟨_, _, hp⟩; exact hp)
  invFun p := mkLeftOrbit G H P (1, p)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | h gp =>
    exact Quotient.sound ⟨gp.1, mul_one gp.1, rfl⟩
  right_inv _ := rfl
  continuous_toFun := continuous_coinduced_dom.mpr continuous_snd
  continuous_invFun := continuous_coinduced_rng.comp (continuous_const.prodMk continuous_id)

@[simp]
theorem leftOrbitHomeomorph_mk (gp : G × P) :
    leftOrbitHomeomorph G H P (mkLeftOrbit G H P gp) = gp.2 := by
  exact rfl

@[simp]
theorem leftOrbitHomeomorph_symm_apply (p : P) :
    (leftOrbitHomeomorph G H P).symm p = mkLeftOrbit G H P (1, p) := by
  exact rfl

/-- `leftOrbitHomeomorph` intertwines the left `H`-action on `G \ (G × P)` with `p ↦ p · h⁻¹`. -/
theorem leftOrbitHomeomorph_smul [MulAction Hᵐᵒᵖ P]
    (h : H) (q : SubgroupLeftOrbit G H P) :
    leftOrbitHomeomorph G H P (h • q) = MulOpposite.op (h⁻¹ : H) • leftOrbitHomeomorph G H P q := by
  induction q using Quotient.inductionOn with | h _ =>
  rfl

instance instLocallyCompactSpaceLeftOrbit [LocallyCompactSpace P] :
    LocallyCompactSpace (SubgroupLeftOrbit G H P) :=
  (leftOrbitHomeomorph G H P).isClosedEmbedding.locallyCompactSpace

instance instT2SpaceLeftOrbit [T2Space P] :
    T2Space (SubgroupLeftOrbit G H P) :=
  (leftOrbitHomeomorph G H P).symm.t2Space

instance instSecondCountableTopologyLeftOrbit [SecondCountableTopology P] :
    SecondCountableTopology (SubgroupLeftOrbit G H P) :=
  (leftOrbitHomeomorph G H P).isInducing.secondCountableTopology

end LeftOrbitHomeomorph

section Topology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (P : Type*) [TopologicalSpace P]

instance instTopologicalSpaceRightOrbit [MulAction Hᵐᵒᵖ P] :
    TopologicalSpace (SubgroupRightOrbit G H P) :=
  TopologicalSpace.coinduced (mkRightOrbit G H P) inferInstance

/-- The quotient projection `G × P → SubgroupRightOrbit G H P` is an open quotient map. -/
theorem isOpenQuotientMap_mkRightOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P] :
    IsOpenQuotientMap (mkRightOrbit G H P) := by
  refine ⟨Quotient.mk_surjective, continuous_coinduced_rng, fun U hU ↦ ?_⟩
  have heq : mkRightOrbit G H P ⁻¹' (mkRightOrbit G H P '' U) =
      ⋃ h : Hᵐᵒᵖ, (fun gp : G × P ↦ (gp.1 * (h.unop : G), h • gp.2)) ⁻¹' U := by
    ext ⟨g₀, p₀⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨⟨g₁, p₁⟩, huU, hmk⟩ ↦ ?_, fun ⟨h, hhU⟩ ↦ ?_⟩
    · obtain ⟨h, hg, hp⟩ := Quotient.exact hmk
      dsimp only at hg hp
      refine ⟨h, ?_⟩
      change (g₀ * (h.unop : G), h • p₀) ∈ U
      rwa [hg, hp]
    · exact ⟨(g₀ * (h.unop : G), h • p₀), hhU, Quotient.sound ⟨h, rfl, rfl⟩⟩
  change IsOpen (mkRightOrbit G H P ⁻¹' (mkRightOrbit G H P '' U))
  rw [heq]
  exact isOpen_iUnion fun h ↦
    hU.preimage ((continuous_fst.mul continuous_const).prodMk
      ((continuous_const_smul h).comp continuous_snd))

/-- The quotient projection `G × P → SubgroupLeftOrbit G H P` is an open quotient map. -/
theorem isOpenQuotientMap_mkLeftOrbit :
    IsOpenQuotientMap (mkLeftOrbit G H P) := by
  refine ⟨Quotient.mk_surjective, continuous_coinduced_rng, fun U hU ↦ ?_⟩
  have heq : mkLeftOrbit G H P ⁻¹' (mkLeftOrbit G H P '' U) =
      ⋃ g : G, (fun gp : G × P ↦ (g * gp.1, gp.2)) ⁻¹' U := by
    ext ⟨g₀, p₀⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨⟨g₁, p₁⟩, hp₁U, hmk⟩ ↦ ?_, fun ⟨g, hgU⟩ ↦ ?_⟩
    · obtain ⟨g, hg, hp⟩ := Quotient.exact hmk
      dsimp only at hg hp
      refine ⟨g⁻¹, ?_⟩
      change (g⁻¹ * g₀, p₀) ∈ U
      have hg' : g⁻¹ * g₀ = g₁ := by rw [← hg, inv_mul_cancel_left]
      rwa [hg', ← hp]
    · exact ⟨(g * g₀, p₀), hgU, Quotient.sound ⟨g⁻¹, inv_mul_cancel_left g g₀, rfl⟩⟩
  change IsOpen (mkLeftOrbit G H P ⁻¹' (mkLeftOrbit G H P '' U))
  rw [heq]
  exact isOpen_iUnion fun g ↦
    hU.preimage ((continuous_const.mul continuous_fst).prodMk continuous_snd)

instance instLocallyCompactSpaceRightOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P]
    [LocallyCompactSpace G] [LocallyCompactSpace P] :
    LocallyCompactSpace (SubgroupRightOrbit G H P) :=
  (isOpenQuotientMap_mkRightOrbit G H P).locallyCompactSpace

instance instSecondCountableTopologyRightOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P]
    [SecondCountableTopology G] [SecondCountableTopology P] :
    SecondCountableTopology (SubgroupRightOrbit G H P) :=
  (isOpenQuotientMap_mkRightOrbit G H P).secondCountableTopology

/-- When `H` is a closed subgroup of `G` and `P` is Hausdorff, the right-orbit space
`SubgroupRightOrbit G H P` is Hausdorff. -/
theorem t2Space_rightOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P]
    [T2Space P] (hH : IsClosed (H : Set G)) :
    T2Space (SubgroupRightOrbit G H P) := by
  let s := subgroupRightSetoid G H P
  have hclosed : IsClosed { q : (G × P) × (G × P) | s q.1 q.2 } := by
    let S : Set ((G × P) × (G × P)) := { q | (q.1.1)⁻¹ * q.2.1 ∈ (H : Set G) }
    have hS : IsClosed S :=
      hH.preimage ((continuous_fst.comp continuous_fst).inv.mul
        (continuous_fst.comp continuous_snd))
    let toH : S → H := fun q ↦ ⟨(q.1.1.1)⁻¹ * q.1.2.1, q.2⟩
    have htoH : Continuous toH :=
      ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).inv.mul
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have hsub : IsClosed { q : S | MulOpposite.op (toH q) • q.1.1.2 = q.1.2.2 } :=
      isClosed_eq
        ((MulOpposite.continuous_op.comp htoH).smul
          (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have heq : { q : (G × P) × (G × P) | s q.1 q.2 } =
        Subtype.val '' { q : S | MulOpposite.op (toH q) • q.1.1.2 = q.1.2.2 } := by
      ext ⟨⟨g₁, p₁⟩, ⟨g₂, p₂⟩⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      refine ⟨?_, fun ⟨_, hmem, hact, rfl⟩ ↦
        ⟨MulOpposite.op (⟨g₁⁻¹ * g₂, hmem⟩ : H)⁻¹, ?_, ?_⟩⟩
      · rintro ⟨h, hg, hp⟩
        dsimp only at hg hp
        have h1 : g₁⁻¹ * g₂ = (h.unop : G)⁻¹ := by
          calc g₁⁻¹ * g₂ = (g₂ * (h.unop : G))⁻¹ * g₂ := by rw [← hg]
            _ = (h.unop : G)⁻¹ * (g₂⁻¹ * g₂) := by rw [mul_inv_rev, mul_assoc]
            _ = (h.unop : G)⁻¹ := by simp
        have hmem : g₁⁻¹ * g₂ ∈ (H : Set G) := by rw [h1]; exact H.inv_mem h.unop.2
        refine ⟨((g₁, p₁), (g₂, p₂)), hmem, ?_, rfl⟩
        have heq_h : MulOpposite.op (⟨g₁⁻¹ * g₂, hmem⟩ : H) = h⁻¹ :=
          MulOpposite.unop_injective (Subtype.ext h1)
        dsimp only [toH]
        rw [heq_h]; exact inv_smul_eq_iff.mpr hp.symm
      · change g₂ * ((⟨g₁⁻¹ * g₂, hmem⟩ : H)⁻¹ : G) = g₁
        simp only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      · dsimp only [toH] at hact
        change MulOpposite.op (⟨g₁⁻¹ * g₂, hmem⟩ : H)⁻¹ • p₂ = p₁
        rw [MulOpposite.op_inv]
        exact inv_smul_eq_iff.mpr hact.symm
    rw [heq]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
  have hoqm := isOpenQuotientMap_mkRightOrbit G H P
  have hpre : Prod.map (mkRightOrbit G H P) (mkRightOrbit G H P) ⁻¹'
      Set.diagonal (SubgroupRightOrbit G H P) = { q : (G × P) × (G × P) | s q.1 q.2 } :=
    Set.ext fun ⟨_, _⟩ ↦ Quotient.eq
  have hdiag : IsClosed (Set.diagonal (SubgroupRightOrbit G H P)) :=
    (hoqm.prodMap hoqm).isQuotientMap.isClosed_preimage.mp (hpre.symm ▸ hclosed)
  exact t2_iff_isClosed_diagonal.mpr hdiag

instance instContinuousSMulRightOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P] :
    ContinuousSMul G (SubgroupRightOrbit G H P) := by
  refine ⟨(IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_mkRightOrbit G H P)).isQuotientMap.continuous_iff.mpr ?_⟩
  have hcomm : (fun p : G × SubgroupRightOrbit G H P ↦ p.1 • p.2) ∘
      Prod.map id (mkRightOrbit G H P) =
      mkRightOrbit G H P ∘ fun p : G × (G × P) ↦ (p.1 * p.2.1, p.2.2) :=
    funext fun ⟨_, _⟩ ↦ smul_mkRightOrbit G H P _ _
  rw [hcomm]
  exact (isOpenQuotientMap_mkRightOrbit G H P).continuous.comp
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

instance instContinuousSMulLeftOrbit [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P] :
    ContinuousSMul H (SubgroupLeftOrbit G H P) := by
  refine ⟨(IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_mkLeftOrbit G H P)).isQuotientMap.continuous_iff.mpr ?_⟩
  have hcomm : (fun p : H × SubgroupLeftOrbit G H P ↦ p.1 • p.2) ∘
      Prod.map id (mkLeftOrbit G H P) =
      mkLeftOrbit G H P ∘
        fun p : H × (G × P) ↦ (p.2.1 * ((p.1⁻¹ : H) : G), MulOpposite.op (p.1⁻¹ : H) • p.2.2) :=
    funext fun ⟨_, _⟩ ↦ smul_mkLeftOrbit G H P _ _
  rw [hcomm]
  exact continuous_coinduced_rng.comp
    (((continuous_fst.comp continuous_snd).mul
      (continuous_subtype_val.comp (continuous_inv.comp continuous_fst))).prodMk
      ((MulOpposite.continuous_op.comp (continuous_inv.comp continuous_fst)).smul
        (continuous_snd.comp continuous_snd)))

end Topology

section Equivalence

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  (H : Subgroup G)
  (P : Type*) [TopologicalSpace P] [LocallyCompactSpace P] [T2Space P]
  [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P]

/-- For a closed subgroup `H ≤ G` of a locally compact Hausdorff group `G` and a locally compact
Hausdorff right `H`-space `P`, `ActionCategory G (SubgroupRightOrbit G H P)` is an open locally
compact Hausdorff groupoid. -/
theorem isOpenGroupoid_rightOrbit (hH : IsClosed (H : Set G)) :
    IsOpenGroupoid (ActionCategory G (SubgroupRightOrbit G H P)) := by
  have : T2Space (SubgroupRightOrbit G H P) := t2Space_rightOrbit G H P hH
  exact actionGroupoid_isOpenGroupoid G (SubgroupRightOrbit G H P)

/-- For a closed subgroup `H ≤ G` of a locally compact Hausdorff group `G` and a locally compact
Hausdorff right `H`-space `P`, `ActionCategory H (SubgroupLeftOrbit G H P)` is an open locally
compact Hausdorff groupoid. -/
theorem isOpenGroupoid_leftOrbit (hH : IsClosed (H : Set G)) :
    IsOpenGroupoid (ActionCategory H (SubgroupLeftOrbit G H P)) := by
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact actionGroupoid_isOpenGroupoid H (SubgroupLeftOrbit G H P)

/-- **Situation 4 / Example A.1 (`\label{ex-sit-8}`, `main.tex:1637–1655`)**: for a closed
subgroup `H ≤ G` and a right `H`-space `P`, `Z = G × P` is an
`(ActionCategory G (SubgroupRightOrbit G H P), ActionCategory H (SubgroupLeftOrbit G H P))`
groupoid equivalence. -/
noncomputable def groupoidEquivalence (hH : IsClosed (H : Set G)) :
    GroupoidEquivalence (ActionCategory G (SubgroupRightOrbit G H P))
      (ActionCategory H (SubgroupLeftOrbit G H P)) (G × P) := by
  let ancL : G × P → ActionCategory G (SubgroupRightOrbit G H P) := fun gp ↦
    (TauCeti.ActionGroupoid.objectHomeomorph G (SubgroupRightOrbit G H P)).symm
      (mkRightOrbit G H P gp)
  let ancR : G × P → ActionCategory H (SubgroupLeftOrbit G H P) := fun gp ↦
    (TauCeti.ActionGroupoid.objectHomeomorph H (SubgroupLeftOrbit G H P)).symm
      (mkLeftOrbit G H P gp)
  let leftAct : LeftGroupoidAction (ActionCategory G (SubgroupRightOrbit G H P)) (G × P) :=
    { anchor := ancL
      continuous_anchor :=
        (TauCeti.ActionGroupoid.objectHomeomorph G _).symm.continuous.comp continuous_coinduced_rng
      act := fun q ↦ (actionLabel q.1.1 * q.1.2.1, q.1.2.2)
      continuous_act :=
        (((TauCeti.ActionGroupoid.continuous_label G _).comp
          (continuous_fst.comp continuous_subtype_val)).mul
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      anchor_act := fun q ↦ by
        apply (TauCeti.ActionGroupoid.objectHomeomorph G _).injective
        dsimp only [ancL]
        rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply]
        have h1 : q.1.1.right.back = actionLabel q.1.1 • q.1.1.left.back :=
          q.1.1.hom.map_val.symm
        have h2 : q.1.1.left.back = mkRightOrbit G H P q.1.2 := by
          have hq2 := congrArg (TauCeti.ActionGroupoid.objectHomeomorph G _) q.2
          dsimp only [ancL] at hq2
          rwa [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply] at hq2
        rw [h1, h2]
        exact (smul_mkRightOrbit G H P (actionLabel q.1.1) q.1.2).symm
      one_act := fun gp ↦ Prod.ext (by rw [actionLabel_id, one_mul]) rfl
      comp_act := fun a b gp hab _ ↦
        Prod.ext (by dsimp only; rw [actionLabel_comp, mul_assoc]) rfl }
  let rightAct : RightGroupoidAction (ActionCategory H (SubgroupLeftOrbit G H P)) (G × P) :=
    { anchor := ancR
      continuous_anchor :=
        (TauCeti.ActionGroupoid.objectHomeomorph H _).symm.continuous.comp continuous_coinduced_rng
      act := fun q ↦
        (q.1.1.1 * (actionLabel q.1.2).val, MulOpposite.op (actionLabel q.1.2) • q.1.1.2)
      continuous_act :=
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).mul
          (continuous_subtype_val.comp ((TauCeti.ActionGroupoid.continuous_label H _).comp
            (continuous_snd.comp continuous_subtype_val)))).prodMk
          ((MulOpposite.continuous_op.comp ((TauCeti.ActionGroupoid.continuous_label H _).comp
            (continuous_snd.comp continuous_subtype_val))).smul
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
      anchor_act := fun q ↦ by
        apply (TauCeti.ActionGroupoid.objectHomeomorph H _).injective
        dsimp only [ancR]
        rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply]
        have h1 : q.1.2.right.back = actionLabel q.1.2 • q.1.2.left.back :=
          q.1.2.hom.map_val.symm
        have h2 : mkLeftOrbit G H P q.1.1 = q.1.2.right.back := by
          have hq2 := congrArg (TauCeti.ActionGroupoid.objectHomeomorph H _) q.2
          dsimp only [ancR] at hq2
          rwa [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply] at hq2
        have h3 : (actionLabel q.1.2)⁻¹ • (actionLabel q.1.2 • q.1.2.left.back) =
            q.1.2.left.back := inv_smul_smul _ _
        rw [← h1, ← h2, smul_mkLeftOrbit, inv_inv] at h3
        exact h3
      act_one := fun gp ↦ Prod.ext
        (by dsimp only; rw [actionLabel_id, OneMemClass.coe_one, mul_one])
        (by dsimp only; rw [actionLabel_id, MulOpposite.op_one, one_smul])
      act_comp := fun gp b₁ b₂ hb12 _ ↦ Prod.ext
        (by dsimp only; rw [actionLabel_comp, Subgroup.coe_mul, mul_assoc])
        (by dsimp only; rw [actionLabel_comp, MulOpposite.op_mul, mul_smul]) }
  refine
    { left := leftAct
      right := rightAct
      locallyCompactSpace := inferInstance
      t2Space := inferInstance
      left_free := fun a gp hag hact ↦ by
        have hg : actionLabel a = 1 := by simpa using (Prod.mk.inj hact).1
        apply (TauCeti.ActionGroupoid.arrowHomeomorph G _).injective
        rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply,
          TauCeti.ActionGroupoid.arrowHomeomorph_apply]
        exact Prod.ext (hg.trans (ActionCategory.id_hom _).symm)
          (congrArg ActionCategory.back hag)
      left_proper := by
        rw [LeftGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨leftAct.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val), ?_⟩
        rintro 𝒰 ⟨⟨g₁, p₁⟩, ⟨g₂, p₂⟩⟩ hlim
        have hp_eq : p₁ = p₂ := tendsto_nhds_unique
          ((continuous_snd.comp continuous_fst).tendsto _ |>.comp hlim)
          ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hlim)
        subst hp_eq
        have hg_lim : Tendsto (fun q : LeftActionPair _ leftAct.anchor ↦ actionLabel q.1.1)
            (𝒰 : Filter _) (𝓝 (g₁ * g₂⁻¹)) := by
          have h1 : Tendsto (fun q : LeftActionPair _ leftAct.anchor ↦
              (actionLabel q.1.1 * q.1.2.1) * (q.1.2.1)⁻¹) (𝒰 : Filter _) (𝓝 (g₁ * g₂⁻¹)) :=
            ((continuous_fst.comp continuous_fst).tendsto _ |>.comp hlim).mul
              (((continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim).inv)
          exact h1.congr fun q ↦ mul_inv_cancel_right _ _
        let a₀ : Quiver.Total (ActionCategory G (SubgroupRightOrbit G H P)) :=
          (TauCeti.ActionGroupoid.arrowHomeomorph G _).symm
            (g₁ * g₂⁻¹, mkRightOrbit G H P (g₂, p₁))
        have ha₀_img : (TauCeti.ActionGroupoid.arrowHomeomorph G _) a₀ =
            (g₁ * g₂⁻¹, mkRightOrbit G H P (g₂, p₁)) := Homeomorph.apply_symm_apply _ _
        have ha₀_hom : actionLabel a₀ = g₁ * g₂⁻¹ := by
          have h1 := ha₀_img
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at h1
          exact (Prod.mk.inj h1).1
        have ha₀_left : a₀.left = leftAct.anchor (g₂, p₁) := by
          apply (TauCeti.ActionGroupoid.objectHomeomorph G _).injective
          dsimp only [leftAct, ancL]
          rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply]
          have h1 := ha₀_img
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at h1
          exact (Prod.mk.inj h1).2
        have hlim_a : Tendsto (fun q : LeftActionPair _ leftAct.anchor ↦ q.1.1)
            (𝒰 : Filter _) (𝓝 a₀) := by
          have hpair : Tendsto
              (fun q : LeftActionPair _ leftAct.anchor ↦
                (actionLabel q.1.1, mkRightOrbit G H P q.1.2))
              (𝒰 : Filter _) (𝓝 (g₁ * g₂⁻¹, mkRightOrbit G H P (g₂, p₁))) :=
            hg_lim.prodMk_nhds (continuous_coinduced_rng.continuousAt.tendsto.comp
              ((continuous_snd.tendsto _).comp hlim))
          refine (((TauCeti.ActionGroupoid.arrowHomeomorph G _).symm.continuous.tendsto _).comp
            hpair).congr fun q ↦ ?_
          apply (TauCeti.ActionGroupoid.arrowHomeomorph G _).injective
          dsimp only [Function.comp_apply]
          rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply]
          have hq2 := congrArg (TauCeti.ActionGroupoid.objectHomeomorph G _) q.2
          dsimp only [leftAct, ancL] at hq2
          rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply] at hq2
          exact Prod.ext rfl hq2.symm
        refine ⟨⟨(a₀, (g₂, p₁)), ha₀_left⟩, ?_, tendsto_subtype_rng.mpr
          (hlim_a.prodMk_nhds ((continuous_snd.tendsto _).comp hlim))⟩
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        change actionLabel a₀ * g₂ = g₁
        rw [ha₀_hom, inv_mul_cancel_right]
      right_free := fun gp b hgb hact ↦ by
        have hh : actionLabel b = 1 := Subtype.ext (by simpa using (Prod.mk.inj hact).1)
        apply (TauCeti.ActionGroupoid.arrowHomeomorph H _).injective
        rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply,
          TauCeti.ActionGroupoid.arrowHomeomorph_apply]
        have hleft : b.left.back = b.right.back := by
          have h1 : b.right.back = actionLabel b • b.left.back := b.hom.map_val.symm
          rw [h1, hh, one_smul]
        exact Prod.ext (hh.trans (ActionCategory.id_hom _).symm)
          (hleft.trans (congrArg ActionCategory.back hgb).symm)
      right_proper := by
        rw [RightGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨(continuous_fst.comp continuous_subtype_val).prodMk rightAct.continuous_act, ?_⟩
        rintro 𝒰 ⟨⟨g₁, p₁⟩, ⟨g₂, p₂⟩⟩ hlim
        have hg_lim : Tendsto
            (fun q : RightActionPair _ rightAct.anchor ↦ (actionLabel q.1.2).val)
            (𝒰 : Filter _) (𝓝 (g₁⁻¹ * g₂)) := by
          have h1 : Tendsto (fun q : RightActionPair _ rightAct.anchor ↦
              (q.1.1.1)⁻¹ * (q.1.1.1 * (actionLabel q.1.2).val))
              (𝒰 : Filter _) (𝓝 (g₁⁻¹ * g₂)) :=
            (((continuous_fst.comp continuous_fst).tendsto _ |>.comp hlim).inv).mul
              ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim)
          exact h1.congr fun q ↦ inv_mul_cancel_left _ _
        have hmem_H : g₁⁻¹ * g₂ ∈ (H : Set G) :=
          hH.mem_of_tendsto hg_lim (Eventually.of_forall fun q ↦ (actionLabel q.1.2).2)
        let h₀ : H := ⟨g₁⁻¹ * g₂, hmem_H⟩
        have hh_lim : Tendsto (fun q : RightActionPair _ rightAct.anchor ↦ actionLabel q.1.2)
            (𝒰 : Filter _) (𝓝 h₀) :=
          tendsto_subtype_rng.mpr hg_lim
        let b₀ : Quiver.Total (ActionCategory H (SubgroupLeftOrbit G H P)) :=
          (TauCeti.ActionGroupoid.arrowHomeomorph H _).symm
            (h₀, mkLeftOrbit G H P (g₂, p₂))
        have hb₀_img : (TauCeti.ActionGroupoid.arrowHomeomorph H _) b₀ =
            (h₀, mkLeftOrbit G H P (g₂, p₂)) := Homeomorph.apply_symm_apply _ _
        have hb₀_hom : actionLabel b₀ = h₀ := by
          have h1 := hb₀_img
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at h1
          exact (Prod.mk.inj h1).1
        have hb₀_left : b₀.left.back = mkLeftOrbit G H P (g₂, p₂) := by
          have h1 := hb₀_img
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at h1
          exact (Prod.mk.inj h1).2
        have hp₂ : MulOpposite.op h₀ • p₁ = p₂ := tendsto_nhds_unique
          (((MulOpposite.continuous_op.tendsto h₀).comp hh_lim).smul
            ((continuous_snd.comp continuous_fst).tendsto _ |>.comp hlim))
          ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hlim)
        have hb₀_right : rightAct.anchor (g₁, p₁) = b₀.right := by
          apply (TauCeti.ActionGroupoid.objectHomeomorph H _).injective
          dsimp only [rightAct, ancR]
          have hb₀_map : b₀.right.back = actionLabel b₀ • b₀.left.back := b₀.hom.map_val.symm
          rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply,
            hb₀_map, hb₀_hom, hb₀_left, smul_mkLeftOrbit]
          refine Quotient.sound ⟨g₂ * ((h₀⁻¹ : H) : G) * g₁⁻¹, ?_, ?_⟩
          · dsimp only; simp only [Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]
          · dsimp only
            rw [← hp₂, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
              one_smul]
        have hlim_b : Tendsto (fun q : RightActionPair _ rightAct.anchor ↦ q.1.2)
            (𝒰 : Filter _) (𝓝 b₀) := by
          have hpair : Tendsto
              (fun q : RightActionPair _ rightAct.anchor ↦ (actionLabel q.1.2, mkLeftOrbit G H P
                (q.1.1.1 * (actionLabel q.1.2).val,
                  MulOpposite.op (actionLabel q.1.2) • q.1.1.2)))
              (𝒰 : Filter _) (𝓝 (h₀, mkLeftOrbit G H P (g₂, p₂))) :=
            hh_lim.prodMk_nhds (continuous_coinduced_rng.continuousAt.tendsto.comp
              ((continuous_snd.tendsto _).comp hlim))
          refine (((TauCeti.ActionGroupoid.arrowHomeomorph H _).symm.continuous.tendsto _).comp
            hpair).congr fun q ↦ ?_
          apply (TauCeti.ActionGroupoid.arrowHomeomorph H _).injective
          dsimp only [Function.comp_apply]
          rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply]
          refine Prod.ext rfl ?_
          have h1 : q.1.2.right.back = actionLabel q.1.2 • q.1.2.left.back :=
            q.1.2.hom.map_val.symm
          have h2 : mkLeftOrbit G H P q.1.1 = q.1.2.right.back := by
            have hq2 := congrArg (TauCeti.ActionGroupoid.objectHomeomorph H _) q.2
            dsimp only [rightAct, ancR] at hq2
            rwa [Homeomorph.apply_symm_apply,
              TauCeti.ActionGroupoid.objectHomeomorph_apply] at hq2
          have h3 : (actionLabel q.1.2)⁻¹ • (actionLabel q.1.2 • q.1.2.left.back) =
              q.1.2.left.back := inv_smul_smul _ _
          rw [← h1, ← h2, smul_mkLeftOrbit, inv_inv] at h3
          exact h3
        refine ⟨⟨((g₁, p₁), b₀), hb₀_right⟩, ?_, tendsto_subtype_rng.mpr
          (((continuous_fst.tendsto _).comp hlim).prodMk_nhds hlim_b)⟩
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · change g₁ * (actionLabel b₀).val = g₂
          rw [hb₀_hom]; exact mul_inv_cancel_left g₁ g₂
        · change MulOpposite.op (actionLabel b₀) • p₁ = p₂
          rwa [hb₀_hom]
      left_anchor_right_smul := fun gp b _ ↦ by
        apply (TauCeti.ActionGroupoid.objectHomeomorph G _).injective
        dsimp only [leftAct, ancL]
        rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
        exact Quotient.sound ⟨MulOpposite.op (actionLabel b), rfl, rfl⟩
      right_anchor_left_smul := fun a gp _ ↦ by
        apply (TauCeti.ActionGroupoid.objectHomeomorph H _).injective
        dsimp only [rightAct, ancR]
        rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
        exact Quotient.sound ⟨(actionLabel a)⁻¹, inv_mul_cancel_left (actionLabel a) gp.1, rfl⟩
      smul_comm := fun _ _ _ _ _ ↦ Prod.ext (mul_assoc _ _ _) rfl
      isOpenMap_left_anchor :=
        (TauCeti.ActionGroupoid.objectHomeomorph G _).symm.isOpenMap.comp
          (isOpenQuotientMap_mkRightOrbit G H P).isOpenMap
      bijective_left_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun x ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h gp₁ =>
          induction q₂ using Quotient.inductionOn with | h gp₂ =>
          have hq := congrArg
            (TauCeti.ActionGroupoid.objectHomeomorph G (SubgroupRightOrbit G H P)) h
          rw [Quotient.lift_mk, Quotient.lift_mk] at hq
          dsimp only [leftAct, ancL] at hq
          rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hq
          obtain ⟨h₀, hg₀, hp₀⟩ := Quotient.exact hq
          let b₀ : Quiver.Total (ActionCategory H (SubgroupLeftOrbit G H P)) :=
            (TauCeti.ActionGroupoid.arrowHomeomorph H _).symm
              ((h₀.unop)⁻¹, mkLeftOrbit G H P gp₂)
          have hb₀_img := (TauCeti.ActionGroupoid.arrowHomeomorph H _).apply_symm_apply
            ((h₀.unop)⁻¹, mkLeftOrbit G H P gp₂)
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at hb₀_img
          have hb₀_hom : actionLabel b₀ = (h₀.unop)⁻¹ := (Prod.mk.inj hb₀_img).1
          have hb₀_left : b₀.left.back = mkLeftOrbit G H P gp₂ := (Prod.mk.inj hb₀_img).2
          have hb₀ : rightAct.anchor gp₁ = b₀.right := by
            apply (TauCeti.ActionGroupoid.objectHomeomorph H _).injective
            dsimp only [rightAct, ancR]
            have hb₀_map : b₀.right.back = actionLabel b₀ • b₀.left.back := b₀.hom.map_val.symm
            rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply,
              hb₀_map, hb₀_hom, hb₀_left, smul_mkLeftOrbit, inv_inv]
            exact congrArg (mkLeftOrbit G H P) (Prod.ext hg₀.symm hp₀.symm)
          refine Quotient.sound ⟨b₀, hb₀, Prod.ext ?_ ?_⟩
          · change gp₁.1 * (actionLabel b₀).val = gp₂.1
            rw [hb₀_hom, Subgroup.coe_inv, ← hg₀, mul_inv_cancel_right]
          · change MulOpposite.op (actionLabel b₀) • gp₁.2 = gp₂.2
            rw [hb₀_hom, MulOpposite.op_inv, MulOpposite.op_unop, ← hp₀, inv_smul_smul]
        · obtain ⟨gp, hgp⟩ : ∃ gp, mkRightOrbit G H P gp =
              TauCeti.ActionGroupoid.objectHomeomorph G (SubgroupRightOrbit G H P) x :=
            Quotient.mk_surjective _
          refine ⟨Quotient.mk _ gp, ?_⟩
          apply (TauCeti.ActionGroupoid.objectHomeomorph G (SubgroupRightOrbit G H P)).injective
          rw [Quotient.lift_mk]
          dsimp only [leftAct, ancL]
          rw [Homeomorph.apply_symm_apply]
          exact hgp
      isOpenMap_right_anchor :=
        (TauCeti.ActionGroupoid.objectHomeomorph H _).symm.isOpenMap.comp
          (isOpenQuotientMap_mkLeftOrbit G H P).isOpenMap
      bijective_right_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun y ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h gp₁ =>
          induction q₂ using Quotient.inductionOn with | h gp₂ =>
          have hq := congrArg
            (TauCeti.ActionGroupoid.objectHomeomorph H (SubgroupLeftOrbit G H P)) h
          rw [Quotient.lift_mk, Quotient.lift_mk] at hq
          dsimp only [rightAct, ancR] at hq
          rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hq
          obtain ⟨g₀, hg₀, hp₀⟩ := Quotient.exact hq
          let a₀ : Quiver.Total (ActionCategory G (SubgroupRightOrbit G H P)) :=
            (TauCeti.ActionGroupoid.arrowHomeomorph G _).symm
              (g₀, mkRightOrbit G H P gp₁)
          have ha₀_img := (TauCeti.ActionGroupoid.arrowHomeomorph G _).apply_symm_apply
            (g₀, mkRightOrbit G H P gp₁)
          rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply] at ha₀_img
          have ha₀_hom : actionLabel a₀ = g₀ := (Prod.mk.inj ha₀_img).1
          have ha₀_left : a₀.left = leftAct.anchor gp₁ := by
            apply (TauCeti.ActionGroupoid.objectHomeomorph G _).injective
            dsimp only [leftAct, ancL]
            rw [Homeomorph.apply_symm_apply, TauCeti.ActionGroupoid.objectHomeomorph_apply]
            exact (Prod.mk.inj ha₀_img).2
          apply Eq.symm
          refine Quotient.sound ⟨a₀, ha₀_left, ?_⟩
          change (actionLabel a₀ * gp₁.1, gp₁.2) = gp₂
          rw [ha₀_hom]; exact Prod.ext hg₀ hp₀
        · obtain ⟨gp, hgp⟩ : ∃ gp, mkLeftOrbit G H P gp =
              TauCeti.ActionGroupoid.objectHomeomorph H (SubgroupLeftOrbit G H P) y :=
            Quotient.mk_surjective _
          refine ⟨Quotient.mk _ gp, ?_⟩
          apply (TauCeti.ActionGroupoid.objectHomeomorph H (SubgroupLeftOrbit G H P)).injective
          rw [Quotient.lift_mk]
          dsimp only [rightAct, ancR]
          rw [Homeomorph.apply_symm_apply]
          exact hgp }

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace P] [T2Space P] in
/-- **Example A.1 (`\label{ex-sit-8}`, `main.tex:1656–1660`)**: when `H` is a discrete subgroup of
a non-discrete topological group `G` and `P` is nonempty, the `H`-action groupoid on
`G \ (G × P)` is étale whereas `ActionCategory G (SubgroupRightOrbit G H P)` is not étale. -/
theorem etale_vs_nonEtale [DiscreteTopology H] (hG_nd : ¬ DiscreteTopology G) [Nonempty P] :
    IsEtaleGroupoid (ActionCategory H (SubgroupLeftOrbit G H P)) ∧
      ¬ IsEtaleGroupoid (ActionCategory G (SubgroupRightOrbit G H P)) := by
  refine ⟨?_, fun het ↦ hG_nd ?_⟩
  · rw [isEtaleGroupoid_iff, CategoryTheory.isEtaleCategory_iff_isLocalHomeomorph_source]
    exact TauCeti.ActionGroupoid.isLocalHomeomorph_source H (SubgroupLeftOrbit G H P)
  · rw [isEtaleGroupoid_iff] at het
    have hu_open := CategoryTheory.IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory
      (C := ActionCategory G (SubgroupRightOrbit G H P))
    obtain ⟨p₀⟩ := ‹Nonempty P›
    let x₀ : SubgroupRightOrbit G H P := mkRightOrbit G H P (1, p₀)
    let slice : G → Quiver.Total (ActionCategory G (SubgroupRightOrbit G H P)) := fun g ↦
      (TauCeti.ActionGroupoid.arrowHomeomorph G (SubgroupRightOrbit G H P)).symm (g, x₀)
    have hslice_cont : Continuous slice :=
      (TauCeti.ActionGroupoid.arrowHomeomorph G _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hpre : slice ⁻¹' Set.range (fun u : ActionCategory G (SubgroupRightOrbit G H P) ↦
        (⟨u, u, 𝟙 u⟩ : Quiver.Total (ActionCategory G (SubgroupRightOrbit G H P)))) =
        {(1 : G)} := by
      ext g; simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun hg ↦ ⟨(TauCeti.ActionGroupoid.objectHomeomorph G _).symm x₀, ?_⟩⟩
      · rintro ⟨u, hu⟩
        have h1 := congrArg (Prod.fst ∘ TauCeti.ActionGroupoid.arrowHomeomorph G _) hu
        simp only [Function.comp_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply,
          ActionCategory.id_hom, slice, Homeomorph.apply_symm_apply] at h1
        exact h1.symm
      · subst hg
        apply (TauCeti.ActionGroupoid.arrowHomeomorph G _).injective
        simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply, ActionCategory.id_hom, slice,
          Homeomorph.apply_symm_apply]
        rw [← TauCeti.ActionGroupoid.objectHomeomorph_apply, Homeomorph.apply_symm_apply]
    have hone_open : IsOpen {(1 : G)} := hpre ▸ hu_open.isOpen_range.preimage hslice_cont
    rw [discreteTopology_iff_isOpen_singleton]
    intro g
    have hinv_img : (fun x : G ↦ g⁻¹ * x) ⁻¹' {(1 : G)} = {g} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, inv_mul_eq_one, eq_comm]
    exact hinv_img ▸ hone_open.preimage (continuous_const.mul continuous_id)

end Equivalence

/-- Groupoid equivalence `EquivalentGroupoids` between `ActionCategory G (SubgroupRightOrbit G H P)`
and `ActionCategory H (SubgroupLeftOrbit G H P)` (`\label{ex-sit-8}`, `main.tex:1650–1653`). -/
theorem equivalentGroupoids (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (P : Type*) [TopologicalSpace P] [LocallyCompactSpace P] [T2Space P]
    [MulAction Hᵐᵒᵖ P] [ContinuousSMul Hᵐᵒᵖ P] (hH : IsClosed (H : Set G)) :
    EquivalentGroupoids (ActionCategory G (SubgroupRightOrbit G H P))
      (ActionCategory H (SubgroupLeftOrbit G H P)) :=
  ⟨G × P, inferInstance, ⟨groupoidEquivalence G H P hH⟩⟩

end SubgroupEquivalence

/-! ### 2. Irrational Rotation vs Kronecker Flow on the Torus (`\label{ex-sit-8}`,
`main.tex:1662–1668`) -/

/-- The integer subgroup `ℤ ≤ Multiplicative ℝ` (`H = ℤ` in `G = ℝ`, `main.tex:1662`). -/
def IntSubgroupReal : Subgroup (Multiplicative ℝ) :=
  (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup

@[simp]
theorem mem_intSubgroupReal_iff (x : Multiplicative ℝ) :
    x ∈ IntSubgroupReal ↔ ∃ n : ℤ, Multiplicative.toAdd x = (n : ℝ) := by
  change Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩⟩

/-- Canonical element of `IntSubgroupReal` corresponding to `n : ℤ`. -/
def intSubgroupRealOfInt (n : ℤ) : IntSubgroupReal :=
  ⟨Multiplicative.ofAdd (n : ℝ), (mem_intSubgroupReal_iff _).mpr ⟨n, rfl⟩⟩

@[simp]
theorem toAdd_coe_intSubgroupRealOfInt (n : ℤ) :
    Multiplicative.toAdd ((intSubgroupRealOfInt n : IntSubgroupReal) : Multiplicative ℝ) =
      (n : ℝ) := by
  exact rfl

/-- `IntSubgroupReal` is a closed subgroup of `Multiplicative ℝ`. -/
theorem isClosed_intSubgroupReal : IsClosed (IntSubgroupReal : Set (Multiplicative ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let k : ℤ := ⌊Multiplicative.toAdd x⌋
  have hk_lt : (k : ℝ) < Multiplicative.toAdd x := by
    refine lt_of_le_of_ne (Int.floor_le (Multiplicative.toAdd x)) fun heq ↦
      hx ((mem_intSubgroupReal_iff x).mpr ⟨k, heq.symm⟩)
  have hlt_k1 : Multiplicative.toAdd x < (k : ℝ) + 1 :=
    Int.lt_floor_add_one (Multiplicative.toAdd x)
  refine Filter.mem_of_superset ((Homeomorph.ofAdd.isOpenMap _
    (isOpen_Ioo (a := (k : ℝ)) (b := (k : ℝ) + 1))).mem_nhds
    ⟨Multiplicative.toAdd x, ⟨hk_lt, hlt_k1⟩, rfl⟩) ?_
  rintro y ⟨r, ⟨hr1, hr2⟩, rfl⟩ hy
  obtain ⟨m, hm⟩ := (mem_intSubgroupReal_iff _).mp hy
  change r = (m : ℝ) at hm; subst hm
  have hkm : k < m := by exact_mod_cast hr1
  have hmk1 : m < k + 1 := by exact_mod_cast hr2
  omega

/-- `IntSubgroupReal` carries the discrete subspace topology inside `Multiplicative ℝ`. -/
instance instDiscreteTopologyIntSubgroupReal : DiscreteTopology IntSubgroupReal := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hx⟩
  obtain ⟨n, hxn⟩ := (mem_intSubgroupReal_iff x).mp hx
  have hopen : IsOpen (Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := isOpen_Ioo
  have hpre : (Subtype.val : IntSubgroupReal → Multiplicative ℝ) ⁻¹'
      (Multiplicative.ofAdd '' Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) =
      {intSubgroupRealOfInt n} := by
    ext ⟨y, hy⟩
    obtain ⟨m, hym⟩ := (mem_intSubgroupReal_iff y).mp hy
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff,
      intSubgroupRealOfInt, Subtype.mk.injEq]
    refine ⟨fun ⟨r, ⟨hr1, hr2⟩, hrm⟩ ↦ ?_, fun hyn ↦
      ⟨(n : ℝ), ⟨by linarith, by linarith⟩, Multiplicative.toAdd.injective (by simp [hyn])⟩⟩
    have hrm' : r = (m : ℝ) := (congrArg Multiplicative.toAdd hrm).trans hym
    subst hrm'
    have h1 : (n : ℤ) - 1 < (m : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) - 1 < (m : ℝ))
    have h2 : (m : ℤ) < (n : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
    have hmn : m = n := by omega
    exact Multiplicative.toAdd.injective
      (hym.trans ((congrArg (Int.cast : ℤ → ℝ) hmn).trans (by simp)))
  have hxeq : (⟨x, hx⟩ : IntSubgroupReal) = intSubgroupRealOfInt n :=
    Subtype.ext (Multiplicative.toAdd.injective (by simpa [intSubgroupRealOfInt] using hxn))
  rw [hxeq, ← hpre]
  exact (Homeomorph.ofAdd.isOpenMap _ hopen).preimage continuous_subtype_val

/-- The unit circle `P = 𝕋` equipped with the right `ℤ`-action by rotation of angle `α ∈ ℝ`
(`w · n = e^{-2π i n α} w`, so the induced left `ℤ`-action on `G \ Z ≃ₜ Circle` is rotation by
`+ n α`; `\label{ex-sit-8}`, `main.tex:1662–1665`). -/
@[ext]
structure RotatedCircle (α : ℝ) where
  /-- Underlying point on the unit circle `Circle`. -/
  toCircle : Circle

namespace RotatedCircle

noncomputable instance instTopologicalSpace (α : ℝ) : TopologicalSpace (RotatedCircle α) :=
  TopologicalSpace.induced RotatedCircle.toCircle inferInstance

/-- Canonical homeomorphism `RotatedCircle α ≃ₜ Circle`. -/
noncomputable def homeomorphCircle (α : ℝ) : RotatedCircle α ≃ₜ Circle where
  toFun := RotatedCircle.toCircle
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem homeomorphCircle_apply (α : ℝ) (w : RotatedCircle α) :
    homeomorphCircle α w = w.toCircle := by
  exact rfl

@[simp]
theorem homeomorphCircle_symm_apply (α : ℝ) (z : Circle) :
    (homeomorphCircle α).symm z = ⟨z⟩ := by
  exact rfl

instance instCompactSpace (α : ℝ) : CompactSpace (RotatedCircle α) :=
  (homeomorphCircle α).symm.compactSpace

instance instT2Space (α : ℝ) : T2Space (RotatedCircle α) :=
  (homeomorphCircle α).symm.t2Space

instance instLocallyCompactSpace (α : ℝ) : LocallyCompactSpace (RotatedCircle α) :=
  inferInstance

instance instSecondCountableTopology (α : ℝ) : SecondCountableTopology (RotatedCircle α) :=
  (homeomorphCircle α).isInducing.secondCountableTopology

instance instNonempty (α : ℝ) : Nonempty (RotatedCircle α) :=
  ⟨⟨1⟩⟩

noncomputable instance instMulActionIntOp (α : ℝ) :
    MulAction IntSubgroupRealᵐᵒᵖ (RotatedCircle α) where
  smul h w :=
    ⟨Real.fourierChar (-(Multiplicative.toAdd (h.unop : Multiplicative ℝ) * α)) * w.toCircle⟩
  one_smul w := RotatedCircle.ext (by
    change Real.fourierChar (-(Multiplicative.toAdd (1 : Multiplicative ℝ) * α)) * w.toCircle =
      w.toCircle
    simp only [toAdd_one, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul])
  mul_smul h₁ h₂ w := RotatedCircle.ext (by
    change Real.fourierChar
        (-(Multiplicative.toAdd ((h₂.unop : Multiplicative ℝ) * (h₁.unop : Multiplicative ℝ)) *
          α)) * w.toCircle =
      Real.fourierChar (-(Multiplicative.toAdd (h₁.unop : Multiplicative ℝ) * α)) *
        (Real.fourierChar (-(Multiplicative.toAdd (h₂.unop : Multiplicative ℝ) * α)) * w.toCircle)
    rw [toAdd_mul, add_mul, neg_add, Real.fourierChar.map_add_eq_mul, mul_left_comm, mul_assoc])

@[simp]
theorem toCircle_smul (α : ℝ) (h : IntSubgroupRealᵐᵒᵖ) (w : RotatedCircle α) :
    (h • w).toCircle =
      Real.fourierChar (-(Multiplicative.toAdd (h.unop : Multiplicative ℝ) * α)) * w.toCircle := by
  exact rfl

instance instContinuousSMulIntOp (α : ℝ) :
    ContinuousSMul IntSubgroupRealᵐᵒᵖ (RotatedCircle α) where
  continuous_smul := continuous_induced_rng.mpr (by
    change Continuous (fun p : IntSubgroupRealᵐᵒᵖ × RotatedCircle α ↦
      Real.fourierChar (-(Multiplicative.toAdd (p.1.unop : Multiplicative ℝ) * α)) * p.2.toCircle)
    refine (Real.continuous_fourierChar.comp ?_).mul
      ((homeomorphCircle α).continuous.comp continuous_snd)
    exact ((((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.continuous.comp
      (continuous_subtype_val.comp (MulOpposite.continuous_unop.comp continuous_fst))).mul
        continuous_const)).neg)

end RotatedCircle

private theorem fourierChar_int (n : ℤ) : Real.fourierChar (n : ℝ) = 1 := by
  rw [Real.fourierChar_apply']
  exact Circle.exp_two_pi_mul_int n

private theorem fourierChar_eq_one_iff (x : ℝ) :
    Real.fourierChar x = 1 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  rw [Real.fourierChar_apply', Circle.exp_eq_one]
  refine ⟨fun ⟨n, h⟩ ↦ ⟨n, ?_⟩, fun ⟨n, h⟩ ↦ ⟨n, by rw [h]; ring⟩⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact mul_left_cancel₀ hpi (by linarith)

private theorem fourierChar_surjective : Function.Surjective Real.fourierChar := fun z ↦
  ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
    rw [Real.fourierChar_apply', mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      Circle.exp_arg]⟩

/-- Identification `G \ Z ≃ₜ Circle` for `G = ℝ`, `H = ℤ`, `P = RotatedCircle α`
(`main.tex:1663–1665`). -/
noncomputable def irrationalRotationLeftOrbitHomeomorphCircle (α : ℝ) :
    SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α) ≃ₜ Circle :=
  (SubgroupEquivalence.leftOrbitHomeomorph
    (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α)).trans
    (RotatedCircle.homeomorphCircle α)

/-- Under `irrationalRotationLeftOrbitHomeomorphCircle α`, `n ∈ ℤ` acts on `Circle` by rotation
`z ↦ e^{2π i n α} z` (`main.tex:1662–1665`). -/
theorem irrationalRotationLeftOrbitHomeomorphCircle_smul (α : ℝ) (n : ℤ)
    (q : SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α)) :
    irrationalRotationLeftOrbitHomeomorphCircle α (intSubgroupRealOfInt n • q) =
      Real.fourierChar ((n : ℝ) * α) * irrationalRotationLeftOrbitHomeomorphCircle α q := by
  change (RotatedCircle.homeomorphCircle α)
      (SubgroupEquivalence.leftOrbitHomeomorph _ _ _ (intSubgroupRealOfInt n • q)) = _
  rw [SubgroupEquivalence.leftOrbitHomeomorph_smul, RotatedCircle.homeomorphCircle_apply,
    RotatedCircle.toCircle_smul]
  simp only [MulOpposite.unop_op, Subgroup.coe_inv, toAdd_inv, toAdd_coe_intSubgroupRealOfInt,
    neg_mul, neg_neg]
  rfl

private noncomputable def torusDesc (α : ℝ) :
    SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α) → Circle × Circle :=
  Quotient.lift (s := subgroupRightSetoid (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))
    (fun gp ↦ (Real.fourierChar (Multiplicative.toAdd gp.1),
      Real.fourierChar (Multiplicative.toAdd gp.1 * α) * gp.2.toCircle))
    (by
      rintro gp₁ gp₂ ⟨h, hg, hp⟩
      obtain ⟨n, hn⟩ := (mem_intSubgroupReal_iff (h.unop : Multiplicative ℝ)).mp h.unop.2
      have ht : Multiplicative.toAdd gp₁.1 = Multiplicative.toAdd gp₂.1 + (n : ℝ) := by
        have h1 := congrArg Multiplicative.toAdd hg.symm
        rwa [toAdd_mul, hn] at h1
      have hw : gp₁.2.toCircle =
          Real.fourierChar (-((n : ℝ) * α)) * gp₂.2.toCircle := by
        have h2 := congrArg RotatedCircle.toCircle hp.symm
        rwa [RotatedCircle.toCircle_smul, hn] at h2
      refine Prod.ext ?_ ?_
      · change Real.fourierChar (Multiplicative.toAdd gp₁.1) =
          Real.fourierChar (Multiplicative.toAdd gp₂.1)
        rw [ht, Real.fourierChar.map_add_eq_mul, fourierChar_int, mul_one]
      · change Real.fourierChar (Multiplicative.toAdd gp₁.1 * α) * gp₁.2.toCircle =
          Real.fourierChar (Multiplicative.toAdd gp₂.1 * α) * gp₂.2.toCircle
        rw [ht, hw, add_mul, Real.fourierChar.map_add_eq_mul, Real.fourierChar.map_neg_eq_inv,
          ← mul_assoc, mul_inv_cancel_right])

private theorem continuous_torusDesc (α : ℝ) : Continuous (torusDesc α) :=
  continuous_coinduced_dom.mpr <|
    (Real.continuous_fourierChar.comp
      ((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.continuous.comp continuous_fst)).prodMk
      ((Real.continuous_fourierChar.comp
        (((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.continuous.comp continuous_fst).mul
          continuous_const)).mul
        ((RotatedCircle.homeomorphCircle α).continuous.comp continuous_snd))

private theorem bijective_torusDesc (α : ℝ) : Function.Bijective (torusDesc α) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨z₁, z₂⟩ ↦ ?_⟩
  · obtain ⟨gp₁, rfl⟩ : ∃ gp₁, SubgroupEquivalence.mkRightOrbit _ _ _ gp₁ = q₁ :=
      Quotient.mk_surjective q₁
    obtain ⟨gp₂, rfl⟩ : ∃ gp₂, SubgroupEquivalence.mkRightOrbit _ _ _ gp₂ = q₂ :=
      Quotient.mk_surjective q₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change Real.fourierChar (Multiplicative.toAdd gp₁.1) =
      Real.fourierChar (Multiplicative.toAdd gp₂.1) at h1
    change Real.fourierChar (Multiplicative.toAdd gp₁.1 * α) * gp₁.2.toCircle =
      Real.fourierChar (Multiplicative.toAdd gp₂.1 * α) * gp₂.2.toCircle at h2
    have hdiff1 : Real.fourierChar (Multiplicative.toAdd gp₁.1 - Multiplicative.toAdd gp₂.1) =
        1 := by
      rw [sub_eq_add_neg, Real.fourierChar.map_add_eq_mul, Real.fourierChar.map_neg_eq_inv,
        h1, mul_inv_cancel]
    obtain ⟨n, hn⟩ := (fourierChar_eq_one_iff _).mp hdiff1
    have ht : Multiplicative.toAdd gp₁.1 = Multiplicative.toAdd gp₂.1 + (n : ℝ) := by linarith
    refine Quotient.sound ⟨MulOpposite.op (intSubgroupRealOfInt n), ?_, RotatedCircle.ext ?_⟩
    · apply Multiplicative.toAdd.injective
      rw [toAdd_mul, MulOpposite.unop_op, toAdd_coe_intSubgroupRealOfInt, ht]
    · rw [RotatedCircle.toCircle_smul, MulOpposite.unop_op, toAdd_coe_intSubgroupRealOfInt]
      have hcalc : Real.fourierChar (Multiplicative.toAdd gp₁.1 * α) * gp₁.2.toCircle =
          Real.fourierChar (Multiplicative.toAdd gp₂.1 * α) *
            (Real.fourierChar ((n : ℝ) * α) * gp₁.2.toCircle) := by
        rw [ht, add_mul, Real.fourierChar.map_add_eq_mul, mul_assoc]
      have heq_w : Real.fourierChar ((n : ℝ) * α) * gp₁.2.toCircle = gp₂.2.toCircle :=
        mul_left_cancel (hcalc.symm.trans h2)
      rw [← heq_w, Real.fourierChar.map_neg_eq_inv, inv_mul_cancel_left]
  · obtain ⟨t, rfl⟩ := fourierChar_surjective z₁
    refine ⟨SubgroupEquivalence.mkRightOrbit _ _ _
      (Multiplicative.ofAdd t, ⟨(Real.fourierChar (t * α))⁻¹ * z₂⟩), ?_⟩
    exact Prod.ext rfl (mul_inv_cancel_left _ _)

private theorem compactSpace_irrationalRotationRightOrbit (α : ℝ) :
    CompactSpace (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α)) := by
  rw [← isCompact_univ_iff]
  let K : Set (Multiplicative ℝ × RotatedCircle α) :=
    (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) ×ˢ Set.univ
  have hK : IsCompact K :=
    (isCompact_Icc.image (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).continuous).prod isCompact_univ
  have hsurj : SubgroupEquivalence.mkRightOrbit
      (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α) '' K = Set.univ := by
    ext q; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    induction q using Quotient.inductionOn with | h gp =>
    let k : ℤ := ⌊Multiplicative.toAdd gp.1⌋
    let r : ℝ := Multiplicative.toAdd gp.1 - (k : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
    have hr1 : r ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
    let w' : RotatedCircle α := MulOpposite.op (intSubgroupRealOfInt (-k)) • gp.2
    refine ⟨(Multiplicative.ofAdd r, w'), ⟨⟨r, ⟨hr0, hr1⟩, rfl⟩, trivial⟩,
      Quotient.sound ⟨MulOpposite.op (intSubgroupRealOfInt (-k)), ?_, rfl⟩⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, MulOpposite.unop_op, toAdd_coe_intSubgroupRealOfInt, Int.cast_neg]
    exact (sub_eq_add_neg _ _).symm
  rw [← hsurj]
  exact hK.image continuous_coinduced_rng

/-- Identification `Z / H ≃ₜ Circle × Circle` of `(ℝ × RotatedCircle α) / ℤ` with the 2-torus
`𝕋²` via `[t, w] ↦ (e^{2π i t}, e^{2π i t α} w)` (`\label{ex-sit-8}`, `main.tex:1665–1667`). -/
noncomputable def irrationalRotationRightOrbitHomeomorphTorus (α : ℝ) :
    SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α) ≃ₜ Circle × Circle :=
  have := compactSpace_irrationalRotationRightOrbit α
  let e := Equiv.ofBijective (torusDesc α) (bijective_torusDesc α)
  Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_torusDesc α)

@[simp]
theorem irrationalRotationRightOrbitHomeomorphTorus_mk (α : ℝ) (t : ℝ) (w : RotatedCircle α) :
    irrationalRotationRightOrbitHomeomorphTorus α
      (SubgroupEquivalence.mkRightOrbit _ _ _ (Multiplicative.ofAdd t, w)) =
      (Real.fourierChar t, Real.fourierChar (t * α) * w.toCircle) := by
  rfl

/-- Under `irrationalRotationRightOrbitHomeomorphTorus α`, the left `ℝ`-action is the Kronecker
flow `(z₁, z₂) ↦ (e^{2π i s} z₁, e^{2π i s α} z₂)` along angle `α` (`main.tex:1665–1667`). -/
theorem irrationalRotationRightOrbitHomeomorphTorus_smul (α s : ℝ)
    (q : SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α)) :
    irrationalRotationRightOrbitHomeomorphTorus α (Multiplicative.ofAdd s • q) =
      (Real.fourierChar s * (irrationalRotationRightOrbitHomeomorphTorus α q).1,
        Real.fourierChar (s * α) * (irrationalRotationRightOrbitHomeomorphTorus α q).2) := by
  obtain ⟨⟨g, w⟩, rfl⟩ : ∃ gp, SubgroupEquivalence.mkRightOrbit _ _ _ gp = q :=
    Quotient.mk_surjective q
  rw [SubgroupEquivalence.smul_mkRightOrbit]
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  rw [← ofAdd_add, irrationalRotationRightOrbitHomeomorphTorus_mk,
    irrationalRotationRightOrbitHomeomorphTorus_mk]
  exact Prod.ext (Real.fourierChar.map_add_eq_mul s _)
    (by dsimp only; rw [add_mul, Real.fourierChar.map_add_eq_mul, mul_assoc])

private theorem not_discreteTopology_multiplicative_real :
    ¬ DiscreteTopology (Multiplicative ℝ) := fun _ ↦ by
  have hconn : ConnectedSpace (Multiplicative ℝ) := connectedSpace_iff_univ.mpr (by
    rw [← (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).surjective.range_eq]
    exact isConnected_range (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).continuous)
  have : T1Space (Multiplicative ℝ) := (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.t1Space
  have hclopen : IsClopen ({Multiplicative.ofAdd (0 : ℝ)} : Set (Multiplicative ℝ)) :=
    ⟨isClosed_singleton, isOpen_discrete _⟩
  have huniv : ({Multiplicative.ofAdd (0 : ℝ)} : Set (Multiplicative ℝ)) = Set.univ :=
    hclopen.eq_univ (Set.singleton_nonempty _)
  have hmem : Multiplicative.ofAdd (1 : ℝ) ∈
      ({Multiplicative.ofAdd (0 : ℝ)} : Set (Multiplicative ℝ)) := by
    rw [huniv]; trivial
  exact zero_ne_one (congrArg Multiplicative.toAdd (Set.mem_singleton_iff.mp hmem).symm)

/-- **Specific irrational-rotation witness (`\label{ex-sit-8}`, `main.tex:1662–1668`)**: for
`G = Multiplicative ℝ`, `H = IntSubgroupReal`, and `P = RotatedCircle α`, both action groupoids
satisfy `IsOpenGroupoid`, the `ℤ`-action groupoid is étale, the `ℝ`-action groupoid is not étale,
and the two groupoids are equivalent (`EquivalentGroupoids`). -/
theorem irrationalRotation_etale_vs_nonEtale_equivalence (α : ℝ) :
    IsOpenGroupoid (ActionCategory IntSubgroupReal
      (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    IsOpenGroupoid (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    IsEtaleGroupoid (ActionCategory IntSubgroupReal
      (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    ¬ IsEtaleGroupoid (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    EquivalentGroupoids
      (ActionCategory (Multiplicative ℝ)
        (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α)))
      (ActionCategory IntSubgroupReal
        (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) := by
  obtain ⟨het, hnot⟩ := SubgroupEquivalence.etale_vs_nonEtale
    (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α) not_discreteTopology_multiplicative_real
  exact ⟨SubgroupEquivalence.isOpenGroupoid_leftOrbit _ _ _ isClosed_intSubgroupReal,
    SubgroupEquivalence.isOpenGroupoid_rightOrbit _ _ _ isClosed_intSubgroupReal,
    het, hnot,
    SubgroupEquivalence.equivalentGroupoids _ _ _ isClosed_intSubgroupReal⟩

/-- When `α` is irrational (`Irrational α`), both the étale `ℤ`-action groupoid and the equivalent
non-étale Kronecker-flow `ℝ`-action groupoid on the torus are principal groupoids
(`IsPrincipalGroupoid`, `main.tex:1662–1668`). -/
theorem irrationalRotation_isPrincipalGroupoid {α : ℝ} (hα : Irrational α) :
    IsPrincipalGroupoid (ActionCategory IntSubgroupReal
      (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    IsPrincipalGroupoid (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) := by
  have hprinZ : IsPrincipalGroupoid (ActionCategory IntSubgroupReal
      (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) := by
    intro u f
    let m : IntSubgroupReal := f.hom
    obtain ⟨n, hn⟩ := (mem_intSubgroupReal_iff (m : Multiplicative ℝ)).mp m.2
    have hf_int : m = intSubgroupRealOfInt n :=
      Subtype.ext (Multiplicative.toAdd.injective hn)
    have hfix : m • u.back = u.back := f.map_val
    rw [hf_int] at hfix
    have hcirc := congrArg (irrationalRotationLeftOrbitHomeomorphCircle α) hfix
    rw [irrationalRotationLeftOrbitHomeomorphCircle_smul] at hcirc
    have hmul_one : Real.fourierChar ((n : ℝ) * α) = 1 := by simpa using hcirc
    obtain ⟨k, hk⟩ := (fourierChar_eq_one_iff _).mp hmul_one
    have hn0 : n = 0 := by
      by_contra hne
      have hrat : α = ((k : ℚ) / (n : ℚ) : ℚ) := by
        have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
        push_cast
        exact eq_div_of_mul_eq hn_real (by linarith)
      exact hα ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩
    have hf1 : m = 1 := by
      rw [hf_int, hn0]
      exact Subtype.ext (Multiplicative.toAdd.injective (by simp [intSubgroupRealOfInt]))
    exact Functor.Elements.Hom.ext hf1
  exact ⟨hprinZ, (isPrincipalGroupoid_iff_of_equivalence
    (SubgroupEquivalence.equivalentGroupoids _ _ _ isClosed_intSubgroupReal).symm).mp hprinZ⟩

/-- When `α` is irrational (`Irrational α`), both the étale `ℤ`-action groupoid and the equivalent
non-étale Kronecker-flow `ℝ`-action groupoid on the torus are strongly essentially principal (and
hence strongly topologically principal). -/
theorem irrationalRotation_isStronglyEssentiallyPrincipal {α : ℝ} (hα : Irrational α) :
    IsStronglyEssentiallyPrincipal (ActionCategory IntSubgroupReal
      (SubgroupLeftOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) ∧
    IsStronglyEssentiallyPrincipal (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) := by
  obtain ⟨hopenZ, hopenR, hetZ, _, heq⟩ := irrationalRotation_etale_vs_nonEtale_equivalence α
  obtain ⟨_, hprinR⟩ := irrationalRotation_isPrincipalGroupoid hα
  have hessR : IsEssentiallyPrincipal (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) := by
    intro F _ _
    have huniv : { u : F | Subsingleton (u.1 ⟶ u.1) } = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ ⟨fun f g ↦ (hprinR u.1 f).trans (hprinR u.1 g).symm⟩
    rw [huniv]
    exact dense_univ
  have hstrR : IsStronglyEssentiallyPrincipal (ActionCategory (Multiplicative ℝ)
      (SubgroupRightOrbit (Multiplicative ℝ) IntSubgroupReal (RotatedCircle α))) :=
    (isStronglyEssentiallyPrincipal_iff_isEssentiallyPrincipal_of_equivalent_etale heq hetZ).mpr
      hessR
  exact ⟨(strongly_topologically_and_essentially_principal_of_equivalence heq).2.mp hstrR, hstrR⟩

/-! ### 3. Non-Étale Blow-Ups (`\label{lem-gx-converse}`, `main.tex:1674–1693`) -/

/-- **Williams *Tool Kit* Lemma 1.26 (`main.tex:1680–1682`)**: if `G` is a topological groupoid
with open source map and open unit space `G^{(0)} ⊆ Quiver.Total G`, then `G` is étale. -/
theorem isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit (G : Type*) [Category G]
    [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G]
    (hs_open : IsOpenMap (Quiver.Total.left : Quiver.Total G → G))
    (hu_open : IsOpen (Set.range (fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)))) :
    IsEtaleGroupoid G := by
  rw [isEtaleGroupoid_iff, CategoryTheory.isEtaleCategory_iff_isLocalHomeomorph_source,
    isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro a₀
  let PairL := { p : Quiver.Total G × Quiver.Total G // p.1.left = p.2.left }
  let mkPair : PairL → { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } :=
    fun p ↦ ⟨(⟨p.1.1.right, p.1.1.left, inv p.1.1.hom⟩, p.1.2), p.2⟩
  let divMap : PairL → Quiver.Total G := fun p ↦
    (⟨p.1.1.right, p.1.1.left, inv p.1.1.hom⟩ : Quiver.Total G).comp p.1.2 p.2
  have hmk_cont : Continuous mkPair := Continuous.subtype_mk
    ((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) fun p ↦ p.2
  have hdiv_cont : Continuous divMap :=
    TauCeti.IsTopologicalGroupoid.continuous_comp.comp hmk_cont
  have hdiv0 : divMap ⟨(a₀, a₀), rfl⟩ ∈
      Set.range (fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)) := by
    refine ⟨a₀.right, ?_⟩
    rcases a₀ with ⟨u, v, φ⟩
    dsimp only [divMap]; rw [Quiver.Total.comp_def]; simp
  obtain ⟨W, hW, hW_sub⟩ := Filter.mem_comap.mp
    (nhds_induced (Subtype.val : PairL → Quiver.Total G × Quiver.Total G) ⟨(a₀, a₀), rfl⟩ ▸
      (hdiv_cont.continuousAt.preimage_mem_nhds (hu_open.mem_nhds hdiv0)))
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨V₁, hV₁_sub, hV₁_open, ha₀V₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂_sub, hV₂_open, ha₀V₂⟩ := mem_nhds_iff.mp hU₂
  let U := V₁ ∩ V₂
  have hU_open : IsOpen U := hV₁_open.inter hV₂_open
  refine ⟨U, hU_open.mem_nhds ⟨ha₀V₁, ha₀V₂⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val) ?_
    (hs_open.comp hU_open.isOpenEmbedding_subtypeVal.isOpenMap)
  rintro ⟨a, haU⟩ ⟨b, hbU⟩ hab
  have hmem : divMap ⟨(a, b), hab⟩ ∈
      Set.range (fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)) :=
    hW_sub (hU₁₂ (Set.mk_mem_prod (hV₁_sub haU.1) (hV₂_sub hbU.2)))
  obtain ⟨u, hu⟩ := hmem
  rcases a with ⟨x, y₁, φ⟩; rcases b with ⟨x', y₂, ψ⟩
  change x = x' at hab; subst hab
  dsimp only [divMap] at hu
  rw [Quiver.Total.comp_def] at hu
  simp only [eqToHom_refl, Category.id_comp, Quiver.Total.mk.injEq] at hu
  obtain ⟨hy₁, hy₂, hhom⟩ := hu
  subst hy₁ hy₂
  rw [heq_eq_eq] at hhom
  have hφψ : φ = ψ := by
    calc φ = φ ≫ 𝟙 u := (Category.comp_id φ).symm
      _ = φ ≫ (inv φ ≫ ψ) := by rw [hhom]
      _ = (φ ≫ inv φ) ≫ ψ := (Category.assoc _ _ _).symm
      _ = ψ := by rw [IsIso.hom_inv_id, Category.id_comp]
  subst hφψ; rfl

/-- **Lemma A.2 (`\label{lem-gx-converse}`, `main.tex:1674–1693`)**: if `f : X → G` is a continuous
open surjection and `G` is not étale, then the blow-up `BlowUp G f` is not étale. -/
theorem not_isEtaleCategory_blowUp_of_not_isEtaleCategory {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hG : ¬ IsEtaleGroupoid G) :
    ¬ IsEtaleGroupoid (BlowUp G f) := by
  intro hetX
  rw [isEtaleGroupoid_iff] at hetX
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  apply hG
  refine isEtaleGroupoid_of_isOpenMap_source_of_isOpen_range_unit G
    (IsOpenGroupoid.isOpenMap_source (G := G)) ?_
  have huX_open := CategoryTheory.IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory
    (C := BlowUp G f)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u₀, rfl⟩
  obtain ⟨x₀, rfl⟩ := hf_surj u₀
  let P := (Prod.map f f).Pullback (fun b : Quiver.Total G ↦ (b.left, b.right))
  let y₀ : BlowUp G f := (InducedCategory.objectHomeomorph f).symm x₀
  have hy₀ : (y₀ : X) = x₀ := InducedCategory.objectHomeomorph_symm_apply f x₀
  let p₀ : P := ⟨((x₀, x₀), ⟨f x₀, f x₀, 𝟙 (f x₀)⟩), rfl⟩
  have hp₀_mem : (InducedCategory.totalHomeomorph f).symm p₀ ∈
      Set.range (fun x : BlowUp G f ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (BlowUp G f))) := by
    refine ⟨y₀, ?_⟩
    apply (InducedCategory.totalHomeomorph f).injective
    rw [Homeomorph.apply_symm_apply, InducedCategory.totalHomeomorph_apply]
    apply Subtype.ext
    refine Prod.ext (Prod.ext hy₀ hy₀) ?_
    change (⟨f y₀, f y₀, InducedCategory.Hom.hom (𝟙 y₀)⟩ : Quiver.Total G) =
      ⟨f x₀, f x₀, 𝟙 (f x₀)⟩
    rw [InducedCategory.id_hom, hy₀]
  obtain ⟨W_P, hW_P, hW_P_sub⟩ := Filter.mem_comap.mp
    (nhds_induced (Subtype.val : P → (X × X) × Quiver.Total G) p₀ ▸
      ((InducedCategory.totalHomeomorph f).symm.continuous.continuousAt.preimage_mem_nhds
        (huX_open.isOpen_range.mem_nhds hp₀_mem)))
  obtain ⟨W_XX, hW_XX, W_G, hW_G, hW_prod⟩ := mem_nhds_prod_iff.mp hW_P
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.mp hW_XX
  refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hW_G
    (TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds
      (hf_open.image_mem_nhds hU₁)))
    (TauCeti.IsTopologicalGroupoid.continuous_target.continuousAt.preimage_mem_nhds
      (hf_open.image_mem_nhds hU₂))) ?_
  rintro b ⟨⟨hbW, x, hxU₁, hfx⟩, y, hyU₂, hfy⟩
  have hz_mem : ⟨((x, y), b), Prod.ext hfx hfy⟩ ∈
      (Subtype.val : P → (X × X) × Quiver.Total G) ⁻¹' W_P :=
    hW_prod (Set.mk_mem_prod (hU₁₂ (Set.mk_mem_prod hxU₁ hyU₂)) hbW)
  obtain ⟨z, hz⟩ := hW_P_sub hz_mem
  have hz' := congrArg (InducedCategory.totalHomeomorph f) hz
  rw [Homeomorph.apply_symm_apply, InducedCategory.totalHomeomorph_apply] at hz'
  have hb_eq : (⟨f z, f z, InducedCategory.Hom.hom (𝟙 z)⟩ : Quiver.Total G) = b :=
    congrArg Prod.snd (congrArg Subtype.val hz')
  rw [InducedCategory.id_hom] at hb_eq
  exact ⟨f z, hb_eq⟩

/-- Combining Lemma A.2 (`not_isEtaleCategory_blowUp_of_not_isEtaleCategory`) with étale base
change (`InducedCategory.isEtaleCategory_of_isLocalHomeomorph`): along a surjective local
homeomorphism `f : X → G`, `BlowUp G f` is étale if and only if `G` is étale. -/
theorem isEtaleGroupoid_blowUp_iff_of_isLocalHomeomorph {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf : IsLocalHomeomorph f) (hf_surj : Function.Surjective f) :
    IsEtaleGroupoid (BlowUp G f) ↔ IsEtaleGroupoid G := by
  refine ⟨fun hBX ↦ by_contra fun hG ↦
    not_isEtaleCategory_blowUp_of_not_isEtaleCategory hf.continuous hf.isOpenMap hf_surj hG hBX,
    fun hG ↦ ?_⟩
  rw [isEtaleGroupoid_iff] at hG ⊢
  exact InducedCategory.isEtaleCategory_of_isLocalHomeomorph hf

end Papers.arxiv_2203_15620
end
