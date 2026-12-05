module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hines, "From a conjecture of Collatz
   to Thompson's group F, via a conjunction of Girard", arXiv:2202.04443,
   https://arxiv.org/abs/2202.04443. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04443.Basic
public import PaperLib.GroupTheory.SpecificGroups.ThompsonFPresentation
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Products.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Categorical Coherence, Thompson's Group $F$, and the Pentagram over $\mathcal{S}(\mathbb{N})$

Formalizes Section 3 of Peter M. Hines, *"From a conjecture of Collatz to Thompson's group
$\mathcal{F}$, via a conjunction of Girard"* (`arXiv:2202.04443`), under standard Lean axioms.

## Source correspondence (`arXiv_version.tex`)

- Def (`L328-334`): `SemiMonoidalCategory`, `SemiMonoidalMonoid`, `toSemiMonoidalCategory`.
- Thm `noSS-thm` (`L337-343`): `abelian_quotient_of_ker_ne_bot`, `noSS_part_one`, `noSS_part_two`,
  `noSS_thm`.
- Thm (`L346-348`) & Remark (`L351`): `girardSemiMonoidal`, `girardStar_unique_assoc`,
  `lambda_ne_rho_of_noSS`, `girard_canonicalAssocSubgroup_iso`.
- Prop (`L369-402`), Corol (`L414-421`), & Fig. 1 (`L425-496`): `starThreeLeftNatIso`,
  `starThreeRightNatIso`, `starAssocNatIso_eq_comp`, `pentagramV0`–`V4`, `pentagramE0`–`E4`,
  red/olive/blue `NatIso`s, and all 12 face commutativity theorems.

## Formalization Notes

- Proof of Prop (`arXiv_version.tex:383,393`): prints `(f ⋆ (g ⋆ h)) ρ⁻¹ (n)` and
  `((f ⋆ g) ⋆ h) λ⁻¹ (n)` instead of `ρ` and `λ`; the statement itself is true and proved below.
-/

public section

namespace Papers.arxiv_2202_04443

open CategoryTheory
open scoped CategoryTheory.Prod commutatorElement

universe u v

/-! ### 1. Semi-Monoidal Categories and Semi-Monoidal Monoids -/

/-- The right-associated triple tensor functor `(_ ⊗ (_ ⊗ _)) : C × C × C ⥤ C`. -/
@[expose] def tensorRightAssocFunctor {C : Type u} [Category.{v} C] (tensor : C × C ⥤ C) :
    C × C × C ⥤ C where
  obj X := tensor.obj (X.1, tensor.obj (X.2.1, X.2.2))
  map f := tensor.map (f.1 ×ₘ tensor.map (f.2.1 ×ₘ f.2.2))
  map_id := fun ⟨A, B, C'⟩ ↦ by
    change tensor.map (𝟙 A ×ₘ tensor.map (𝟙 B ×ₘ 𝟙 C')) = _
    rw [← prod_id, tensor.map_id, ← prod_id, tensor.map_id]
  map_comp f g := by
    rw [← tensor.map_comp (f.1 ×ₘ _) (g.1 ×ₘ _)]
    exact congrArg tensor.map (Prod.ext rfl (tensor.map_comp (f.2.1 ×ₘ f.2.2) (g.2.1 ×ₘ g.2.2)))

/-- The left-associated triple tensor functor `((_ ⊗ _) ⊗ _) : C × C × C ⥤ C`. -/
@[expose] def tensorLeftAssocFunctor {C : Type u} [Category.{v} C] (tensor : C × C ⥤ C) :
    C × C × C ⥤ C where
  obj X := tensor.obj (tensor.obj (X.1, X.2.1), X.2.2)
  map f := tensor.map (tensor.map (f.1 ×ₘ f.2.1) ×ₘ f.2.2)
  map_id := fun ⟨A, B, C'⟩ ↦ by
    change tensor.map (tensor.map (𝟙 A ×ₘ 𝟙 B) ×ₘ 𝟙 C') = _
    rw [← prod_id, tensor.map_id, ← prod_id, tensor.map_id]
  map_comp f g := by
    rw [← tensor.map_comp (_ ×ₘ f.2.2) (_ ×ₘ g.2.2)]
    exact congrArg tensor.map (Prod.ext (tensor.map_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)) rfl)

/-- A semi-monoidal category `(C, ⊗)`: a category with a bifunctor `tensor : C × C ⥤ C` and a
natural associativity isomorphism `A ⊗ (B ⊗ C) ≅ (A ⊗ B) ⊗ C` satisfying MacLane's pentagon
condition, without requiring a unit object. -/
structure SemiMonoidalCategory (C : Type u) [Category.{v} C] where
  /-- The tensor product bifunctor `⊗ : C × C ⥤ C`. -/
  tensor : C × C ⥤ C
  /-- The natural associativity isomorphism `(_ ⊗ (_ ⊗ _)) ≅ ((_ ⊗ _) ⊗ _)`. -/
  assoc : tensorRightAssocFunctor tensor ≅ tensorLeftAssocFunctor tensor
  /-- MacLane's pentagon condition on the object-indexed associator components. -/
  pentagon : ∀ A B C' D : C,
    tensor.map (𝟙 A ×ₘ assoc.hom.app (B, C', D)) ≫ assoc.hom.app (A, tensor.obj (B, C'), D) ≫
      tensor.map (assoc.hom.app (A, B, C') ×ₘ 𝟙 D) =
    assoc.hom.app (A, B, tensor.obj (C', D)) ≫ assoc.hom.app (tensor.obj (A, B), C', D)

/-- A semi-monoidal monoid `(M, ⊗)`: a single-object semi-monoidal category given by a monoid
homomorphism `tensor : M × M →* M` and invertible associator `assoc : Mˣ`. -/
structure SemiMonoidalMonoid (M : Type u) [Monoid M] where
  /-- The tensor product homomorphism `M × M →* M`. -/
  tensor : M × M →* M
  /-- The invertible associator `τ ∈ Mˣ`. -/
  assoc : Mˣ
  /-- Naturality of the associator: `τ * (f ⊗ (g ⊗ h)) = ((f ⊗ g) ⊗ h) * τ`. -/
  naturality : ∀ f g h : M,
    (assoc : M) * tensor (f, tensor (g, h)) = tensor (tensor (f, g), h) * (assoc : M)
  /-- MacLane's pentagon identity: `τ * τ = (τ ⊗ 1) * τ * (1 ⊗ τ)`. -/
  pentagon : (assoc : M) * (assoc : M) = tensor (assoc, 1) * (assoc : M) * tensor (1, assoc)

/-- Bifunctor `SingleObj M × SingleObj M ⥤ SingleObj M` induced by `φ : M × M →* M`. -/
def singleObjProdFunctor {M : Type u} [Monoid M] (φ : M × M →* M) :
    SingleObj M × SingleObj M ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map f := φ f
  map_id _ := φ.map_one
  map_comp f g := φ.map_mul g f

/-- Every semi-monoidal monoid `(M, ⊗)` defines a semi-monoidal category on `SingleObj M`. -/
def SemiMonoidalMonoid.toSemiMonoidalCategory {M : Type u} [Monoid M]
    (S : SemiMonoidalMonoid M) : SemiMonoidalCategory (SingleObj M) where
  tensor := singleObjProdFunctor S.tensor
  assoc :=
    { hom := { app := fun _ ↦ (S.assoc : M)
               naturality := fun _ _ f ↦ S.naturality f.1 f.2.1 f.2.2 }
      inv := { app := fun _ ↦ ((S.assoc⁻¹ : Mˣ) : M)
               naturality := fun _ _ f ↦ by
                 change ((S.assoc⁻¹ : Mˣ) : M) * S.tensor (S.tensor (f.1, f.2.1), f.2.2) =
                   S.tensor (f.1, S.tensor (f.2.1, f.2.2)) * ((S.assoc⁻¹ : Mˣ) : M)
                 simpa [mul_assoc] using congrArg
                   (fun x ↦ ((S.assoc⁻¹ : Mˣ) : M) * x * ((S.assoc⁻¹ : Mˣ) : M))
                   (S.naturality f.1 f.2.1 f.2.2).symm }
      hom_inv_id := by ext; exact S.assoc.inv_mul
      inv_hom_id := by ext; exact S.assoc.mul_inv }
  pentagon _ _ _ _ := S.pentagon.symm

/-! ### 2. Direct Proof of Cannon–Floyd–Parry Theorem 4.3 on `ThompsonFPresented` -/

private noncomputable def toReal (g : ThompsonFPresented) : ℝ ≃o ℝ :=
  (ThompsonFPresented.mulEquivReal g : ℝ ≃o ℝ)
private noncomputable def cfpElemC : ThompsonFPresented :=
  ThompsonFPresented.gen 1 * (ThompsonFPresented.gen 4)⁻¹
private noncomputable def cfpElemD : ThompsonFPresented :=
  (ThompsonFPresented.gen 0 ^ (2 : ℤ) * ThompsonFPresented.gen 1 *
    ThompsonFPresented.gen 0 ^ (-2 : ℤ)) * (ThompsonFPresented.gen 4)⁻¹
private theorem gamma1_eq_tau : (ThompsonGroupFReal.gamma 1 : ℝ ≃o ℝ) = thompsonTauReal := by
  ext y; rw [ThompsonGroupFReal.gamma_apply_of_pos Nat.one_pos]; simp
private theorem gamma4_inv_apply (x : ℝ) :
    ((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) x = thompsonTauReal.symm (x - 3) + 3 := by
  rw [ThompsonGroupFReal.gamma_inv_apply_of_pos (n := 4) (by omega),
    show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
private theorem cfpElemC_real_apply (x : ℝ) :
    toReal cfpElemC x = thompsonTauReal (((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) x) := by
  simp only [toReal, cfpElemC, map_mul, map_inv, ThompsonFPresented.mulEquivReal_gen,
    Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply, gamma1_eq_tau]
private theorem cfpElemD_real_apply (x : ℝ) :
    toReal cfpElemD x =
      thompsonTauReal (((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) x + 2) - 2 := by
  simp only [toReal, cfpElemD, map_mul, map_inv, map_zpow, ThompsonFPresented.mulEquivReal_gen,
    ThompsonGroupFReal.gamma_zero, Subgroup.coe_mul, Subgroup.coe_zpow, InvMemClass.coe_inv,
    ThompsonGroupFReal.coe_sigma, RelIso.mul_apply, thompsonSigmaReal_zpow_apply, gamma1_eq_tau]
  push_cast; ring_nf
private theorem toReal_commutator (a b : ThompsonFPresented) (x : ℝ) :
    toReal ⁅a, b⁆ x = toReal a (toReal b ((toReal a).symm ((toReal b).symm x))) := by
  simp only [toReal, commutatorElement_def, map_mul, map_inv, Subgroup.coe_mul,
    InvMemClass.coe_inv, RelIso.mul_apply]; rfl

private theorem commutator_cfpElemD_cfpElemC :
    ⁅cfpElemD, cfpElemC⁆ = ⁅ThompsonFPresented.genA, ThompsonFPresented.genB⁆ := by
  set t := thompsonTauReal; set s := thompsonSigmaReal
  have hg3 : ∀ y ≤ 3, ((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) y = y := fun y hy ↦ by
    rw [gamma4_inv_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith
  have hc3 : ∀ y ≤ 3, toReal cfpElemC y = t y := fun y hy ↦ by rw [cfpElemC_real_apply, hg3 y hy]
  have hd03 : ∀ y, 0 ≤ y → y ≤ 3 → toReal cfpElemD y = s y := fun y h0 h3 ↦ by
    rw [cfpElemD_real_apply, hg3 y h3, thompsonTauReal_of_two_le (by linarith),
      thompsonSigmaReal_apply]; ring
  apply ThompsonFPresented.mulEquivReal.injective; apply Subtype.ext; ext x
  change toReal ⁅cfpElemD, cfpElemC⁆ x =
    toReal ⁅ThompsonFPresented.genA, ThompsonFPresented.genB⁆ x
  rw [toReal_commutator, toReal_commutator,
    show toReal ThompsonFPresented.genA = s by
      simp only [toReal, s, ThompsonFPresented.mulEquivReal_genA, ThompsonGroupFReal.coe_sigma],
    show toReal ThompsonFPresented.genB = t by
      simp only [toReal, t, ThompsonFPresented.mulEquivReal_genB, ThompsonGroupFReal.coe_tau]]
  set cR := toReal cfpElemC; set dR := toReal cfpElemD
  by_cases hx1 : x ≤ -1
  · have hfix : ∀ y ≤ 0, cR y = y := fun y hy ↦ by
      rw [hc3 y (by linarith), thompsonTauReal_of_nonpos hy]
    have hdx : dR.symm x ≤ 0 := by
      rw [← dR.le_iff_le, dR.apply_symm_apply, hd03 0 le_rfl (by norm_num),
        thompsonSigmaReal_apply]; linarith
    rw [cR.symm_apply_eq.mpr (hfix x (by linarith)).symm, hfix _ hdx, dR.apply_symm_apply,
      thompsonTauReal_symm_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
      thompsonSigmaReal_symm_apply, thompsonTauReal_of_nonpos (by linarith),
      thompsonSigmaReal_apply]; ring
  · push Not at hx1; by_cases hx2 : x ≤ 1
    · have hty : -1 ≤ t.symm x ∧ t.symm x ≤ 2 := by
        rw [thompsonTauReal_symm_apply]; split_ifs <;> constructor <;> linarith
      have hsy : 0 ≤ s.symm (t.symm x) ∧ s.symm (t.symm x) ≤ 3 := by
        rw [thompsonSigmaReal_symm_apply]; constructor <;> linarith
      have htsy : 0 ≤ t (s.symm (t.symm x)) ∧ t (s.symm (t.symm x)) ≤ 3 := by
        rw [thompsonTauReal_apply]; split_ifs <;> constructor <;> linarith
      rw [show cR.symm x = t.symm x from
          cR.symm_apply_eq.mpr (by rw [hc3 _ (by linarith), t.apply_symm_apply]),
        show dR.symm (t.symm x) = s.symm (t.symm x) from
          dR.symm_apply_eq.mpr (by rw [hd03 _ hsy.1 hsy.2, s.apply_symm_apply]),
        hc3 _ hsy.2, hd03 _ htsy.1 htsy.2]
    · push Not at hx2
      have hcd : ∀ y, 2 ≤ y → cR y = dR y := fun y hy ↦ by
        have hz : 2 ≤ ((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) y := by
          rw [gamma4_inv_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith
        rw [cfpElemC_real_apply, cfpElemD_real_apply, thompsonTauReal_of_two_le hz,
          thompsonTauReal_of_two_le (by linarith)]; ring
      have hy2 : 2 ≤ cR.symm x := by
        rw [← cR.le_iff_le, cR.apply_symm_apply, hc3 2 (by norm_num),
          thompsonTauReal_of_two_le le_rfl]; linarith
      have hw3 : 3 ≤ dR.symm (cR.symm x) := by
        rw [← dR.le_iff_le, dR.apply_symm_apply, hd03 3 (by norm_num) le_rfl,
          thompsonSigmaReal_apply]; linarith
      rw [hcd _ (by linarith), dR.apply_symm_apply, ← hcd _ hy2, cR.apply_symm_apply,
        thompsonTauReal_symm_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith), thompsonSigmaReal_symm_apply,
        thompsonTauReal_of_two_le (by linarith), thompsonSigmaReal_apply]; ring

/-- **Cannon–Floyd–Parry Theorem 4.3**: every proper quotient of Thompson's group $F$ is abelian.
Equivalently, if `φ : ThompsonFPresented →* G` has nontrivial kernel, then its image is
commutative. -/
theorem abelian_quotient_of_ker_ne_bot {G : Type*} [Group G]
    (φ : ThompsonFPresented →* G) (hker : φ.ker ≠ ⊥) :
    ∀ a b : ThompsonFPresented, Commute (φ a) (φ b) := by
  set e := ThompsonFPresented.mulEquivReal
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ : ∃ k ∈ φ.ker, k ≠ 1 := by
    by_contra h; push Not at h
    exact hker (le_antisymm (fun k hk ↦ Subgroup.mem_bot.mpr (h k hk)) bot_le)
  obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : DyadicRational, e k₀ • x₀ ≠ x₀ := by
    by_contra h; push Not at h
    exact hk₀_ne (e.injective (by
      rw [map_one]; apply ThompsonGroupFReal.toDyadicOrderIsoHom_injective
      ext x; exact congrArg Subtype.val (h x)))
  obtain ⟨k, hk_mem, x₁, hx₁_lt⟩ : ∃ k ∈ φ.ker, ∃ x : DyadicRational, x < e k • x := by
    rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
    · refine ⟨k₀⁻¹, φ.ker.inv_mem hk₀_mem, x₀,
        (ThompsonGroupFReal.toDyadicOrderIsoHom (e k₀)).lt_iff_lt.mp ?_⟩
      change e k₀ • x₀ < e k₀ • (e k₀⁻¹ • x₀); rwa [map_inv, smul_inv_smul]
    · exact ⟨k₀, hk₀_mem, x₀, hgt⟩
  let u : DyadicRational := ⟨-2, by simp⟩; let v : DyadicRational := ⟨4, by simp⟩
  have hxs : StrictMono ![x₁, e k • x₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hys : StrictMono ![u, v] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> rw [Fin.lt_def] at hij <;>
      first | exact absurd hij (by decide) | (change (-2 : ℝ) < 4; norm_num)
  obtain ⟨hR, hhR⟩ := ThompsonGroupFReal.exists_smul_strictMono_eq hxs hys
  let k' : ThompsonFPresented := e.symm hR * k * (e.symm hR)⁻¹
  have hk'_mem : k' ∈ φ.ker := by rw [MonoidHom.mem_ker] at hk_mem ⊢; simp [k', hk_mem]
  have hk'_u : toReal k' (-2) = 4 := by
    have hk'R : e k' = hR * e k * hR⁻¹ := by
      dsimp only [k']; rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val (show e k' • u = v by
      rw [hk'R, mul_smul, mul_smul, ← (by simpa using hhR 0 : hR • x₁ = u), inv_smul_smul]
      simpa using hhR 1)
  let y : ThompsonFPresented := k' * cfpElemD⁻¹ * k'⁻¹
  have hc4 : ∀ z, 4 ≤ z → toReal cfpElemC z = z := fun z hz ↦ by
    have h4 : ((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) z = z + 1 := by
      rw [gamma4_inv_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith
    rw [cfpElemC_real_apply, h4, thompsonTauReal_of_two_le (by linarith)]; ring
  have hy4 : ∀ z ≤ 4, toReal y z = z := fun z hz ↦ by
    have hact : toReal y z = toReal k' ((toReal cfpElemD).symm ((toReal k').symm z)) := by
      simp only [toReal, y, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        RelIso.mul_apply]; rfl
    have hkz : (toReal k').symm z ≤ -2 := by
      rw [← (toReal k').le_iff_le, (toReal k').apply_symm_apply, hk'_u]; exact hz
    have hd_fix : toReal cfpElemD ((toReal k').symm z) = (toReal k').symm z := by
      rw [cfpElemD_real_apply, show ((ThompsonGroupFReal.gamma 4 : ℝ ≃o ℝ)⁻¹) ((toReal k').symm z)
          = (toReal k').symm z by
        rw [gamma4_inv_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith,
        thompsonTauReal_of_nonpos (by linarith)]; ring
    rw [hact, (toReal cfpElemD).symm_apply_eq.mpr hd_fix.symm, (toReal k').apply_symm_apply]
  have hcy : Commute cfpElemC y := by
    apply e.injective; apply Subtype.ext; ext z
    simp only [map_mul, Subgroup.coe_mul, RelIso.mul_apply]
    change toReal cfpElemC (toReal y z) = toReal y (toReal cfpElemC z)
    rcases le_total z 4 with hz4 | h4z
    · rw [hy4 z hz4, hy4 _ (by rw [← hc4 4 le_rfl]; exact (toReal cfpElemC).monotone hz4)]
    · rw [hc4 z h4z, hc4 _ (by rw [← hy4 4 le_rfl]; exact (toReal y).monotone h4z)]
  have hcomm : Commute (φ ThompsonFPresented.genA) (φ ThompsonFPresented.genB) := by
    have hcomm_eq : ⁅⁅cfpElemD, k'⁆, cfpElemC⁆ =
        ⁅ThompsonFPresented.genA, ThompsonFPresented.genB⁆ := by
      rw [← commutator_cfpElemD_cfpElemC,
        show ⁅cfpElemD, k'⁆ = cfpElemD * y by simp only [commutatorElement_def, y, mul_assoc]]
      simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
      rw [← mul_assoc y cfpElemC, hcy.symm.eq]; group
    have h1 : φ ⁅ThompsonFPresented.genA, ThompsonFPresented.genB⁆ = 1 := by
      rw [← hcomm_eq]; rw [MonoidHom.mem_ker] at hk'_mem; simp [commutatorElement_def, hk'_mem]
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    exact eq_mul_of_mul_inv_eq (mul_inv_eq_one.mp h1)
  have hgen : ∀ z : G, Commute (φ ThompsonFPresented.genA) z →
      Commute (φ ThompsonFPresented.genB) z → ∀ x, Commute (φ x) z := fun z hA hB x ↦
    (Subgroup.mem_centralizer_iff.mp (PresentedGroup.generated_by _
      ((Subgroup.centralizer {z}).comap φ)
      (fun i ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
        subst h; fin_cases i <;> [exact hA.symm.eq; exact hB.symm.eq]) x) z rfl).symm
  exact fun a b ↦ hgen (φ b)
    (hgen _ (Commute.refl _) hcomm.symm b).symm (hgen _ hcomm (Commute.refl _) b).symm a

/-! ### 3. Dichotomy Theorem `noSS-thm` for Faithful Semi-Monoidal Monoids -/

namespace SemiMonoidalMonoid

variable {M : Type u} [Monoid M] (S : SemiMonoidalMonoid M)

private theorem tensor_one_one : S.tensor (1, 1) = 1 := S.tensor.map_one
/-- The right-shift endomorphism `b ↦ 1 ⊗ b` of a semi-monoidal monoid. -/
def rightHom : M →* M :=
  ⟨⟨fun b ↦ S.tensor (1, b), S.tensor.map_one⟩, fun _ _ ↦ by rw [← S.tensor.map_mul]; simp⟩
/-- Evaluation formula for `SemiMonoidalMonoid.rightHom`. -/
@[simp] theorem rightHom_apply (b : M) : S.rightHom b = S.tensor (1, b) := by rfl
/-- The left-shift endomorphism `a ↦ a ⊗ 1` of a semi-monoidal monoid. -/
def leftHom : M →* M :=
  ⟨⟨fun a ↦ S.tensor (a, 1), S.tensor.map_one⟩, fun _ _ ↦ by rw [← S.tensor.map_mul]; simp⟩
/-- Evaluation formula for `SemiMonoidalMonoid.leftHom`. -/
@[simp] theorem leftHom_apply (a : M) : S.leftHom a = S.tensor (a, 1) := by rfl
/-- The infinite family of canonical associators `X₀ = τ`, `X_{n+1} = 1 ⊗ X_n` in `Mˣ`. -/
def canonAssoc : ℕ → Mˣ
  | 0 => S.assoc
  | n + 1 => Units.map S.rightHom (canonAssoc n)
/-- Base case `S.canonAssoc 0 = S.assoc`. -/
@[simp] theorem canonAssoc_zero : S.canonAssoc 0 = S.assoc := by rfl
/-- Recursive step `S.canonAssoc (n + 1) = Units.map S.rightHom (S.canonAssoc n)`. -/
@[simp] theorem canonAssoc_succ (n : ℕ) :
    S.canonAssoc (n + 1) = Units.map S.rightHom (S.canonAssoc n) := by rfl
/-- Underlying monoid element of `S.canonAssoc (n + 1)`. -/
theorem coe_canonAssoc_succ (n : ℕ) :
    (S.canonAssoc (n + 1) : M) = S.tensor (1, S.canonAssoc n) := by rfl
/-- The subgroup of `Mˣ` generated by the canonical associators `{τ, 1 ⊗ τ}`. -/
def canonicalAssocSubgroup : Subgroup Mˣ := Subgroup.closure {S.canonAssoc 0, S.canonAssoc 1}
/-- Right-shift naturality: `τ * (1 ⊗ (1 ⊗ b)) = (1 ⊗ b) * τ`. -/
theorem naturality_rightShift (b : M) :
    (S.assoc : M) * S.rightHom (S.rightHom b) = S.rightHom b * (S.assoc : M) := by
  have h := S.naturality 1 1 b; rw [S.tensor_one_one] at h; exact h
private theorem rightShift_units_conj (u : Mˣ) :
    S.assoc⁻¹ * Units.map S.rightHom u * S.assoc =
      Units.map S.rightHom (Units.map S.rightHom u) := Units.ext (by
  change ((S.assoc⁻¹ : Mˣ) : M) * S.rightHom u * (S.assoc : M) = S.rightHom (S.rightHom u)
  rw [mul_assoc, ← S.naturality_rightShift (u : M)]; simp [← mul_assoc])
private theorem commute_relator_core (u : Mˣ) :
    ⁅S.canonAssoc 0 * (S.canonAssoc 1)⁻¹,
      Units.map S.rightHom (Units.map S.rightHom u)⁆ = 1 := by
  have hp : S.assoc * S.assoc = Units.map S.leftHom S.assoc * S.assoc * S.canonAssoc 1 :=
    Units.ext S.pentagon
  have hconj : S.assoc * (S.canonAssoc 1)⁻¹ = S.assoc⁻¹ * Units.map S.leftHom S.assoc * S.assoc :=
    by simpa [mul_assoc] using congrArg (fun x ↦ S.assoc⁻¹ * x * (S.canonAssoc 1)⁻¹) hp
  rw [canonAssoc_zero, hconj, ← S.rightShift_units_conj u,
    commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have hcomm : Units.map S.leftHom S.assoc * Units.map S.rightHom u =
      Units.map S.rightHom u * Units.map S.leftHom S.assoc := Units.ext (by
    change S.tensor (S.assoc, 1) * S.tensor (1, u) = S.tensor (1, u) * S.tensor (S.assoc, 1)
    rw [← S.tensor.map_mul, ← S.tensor.map_mul]; simp)
  calc _ = S.assoc⁻¹ * (Units.map S.leftHom S.assoc * Units.map S.rightHom u) * S.assoc := by
        group
    _ = S.assoc⁻¹ * (Units.map S.rightHom u * Units.map S.leftHom S.assoc) * S.assoc := by
        rw [hcomm]
    _ = _ := by group

/-- The canonical group homomorphism `ThompsonFPresented →* Mˣ` sending `genA ↦ τ` and
`genB ↦ 1 ⊗ τ`. -/
def thompsonHom : ThompsonFPresented →* Mˣ :=
  PresentedGroup.toGroup (f := ![S.canonAssoc 0, S.canonAssoc 1]) (by
    let f := ![S.canonAssoc 0, S.canonAssoc 1]
    rintro r (rfl | rfl)
    · rw [show FreeGroup.lift f thompsonRelatorOne =
          ⁅S.canonAssoc 0 * (S.canonAssoc 1)⁻¹,
            (S.canonAssoc 0)⁻¹ * S.canonAssoc 1 * S.canonAssoc 0⁆ by
        change FreeGroup.lift f ⁅FreeGroup.of 0 * (FreeGroup.of 1)⁻¹,
          (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0⁆ = _
        simp [f, commutatorElement_def]]
      rw [S.canonAssoc_zero, S.canonAssoc_succ, S.canonAssoc_zero,
        S.rightShift_units_conj S.assoc]
      exact S.commute_relator_core S.assoc
    · rw [show FreeGroup.lift f thompsonRelatorTwo =
          ⁅S.canonAssoc 0 * (S.canonAssoc 1)⁻¹,
            (S.canonAssoc 0) ^ (-2 : ℤ) * S.canonAssoc 1 * (S.canonAssoc 0) ^ (2 : ℤ)⁆ by
        change FreeGroup.lift f ⁅FreeGroup.of 0 * (FreeGroup.of 1)⁻¹,
          (FreeGroup.of 0) ^ (-2 : ℤ) * FreeGroup.of 1 * (FreeGroup.of 0) ^ (2 : ℤ)⁆ = _
        simp [f, commutatorElement_def]]
      rw [show (S.canonAssoc 0) ^ (-2 : ℤ) * S.canonAssoc 1 * (S.canonAssoc 0) ^ (2 : ℤ) =
          S.assoc⁻¹ * (S.assoc⁻¹ * Units.map S.rightHom S.assoc * S.assoc) * S.assoc by
        rw [S.canonAssoc_zero, S.canonAssoc_succ, S.canonAssoc_zero,
          show (-2 : ℤ) = -1 + -1 by norm_num, show (2 : ℤ) = 1 + 1 by norm_num,
          zpow_add, zpow_add, zpow_neg_one, zpow_one]; group]
      rw [S.rightShift_units_conj S.assoc, S.rightShift_units_conj (Units.map S.rightHom S.assoc)]
      exact S.commute_relator_core (S.canonAssoc 1))

/-- Action of `thompsonHom` on the first generator `genA`. -/
@[simp] theorem thompsonHom_genA : S.thompsonHom ThompsonFPresented.genA = S.canonAssoc 0 := by
  rw [ThompsonFPresented.genA_def]; simp [thompsonHom]
/-- Action of `thompsonHom` on the second generator `genB`. -/
@[simp] theorem thompsonHom_genB : S.thompsonHom ThompsonFPresented.genB = S.canonAssoc 1 := by
  rw [ThompsonFPresented.genB_def]; simp [thompsonHom]
/-- `thompsonHom` sends every Cannon–Floyd–Parry generator `gen n` to `canonAssoc n`. -/
theorem thompsonHom_gen (n : ℕ) : S.thompsonHom (ThompsonFPresented.gen n) = S.canonAssoc n := by
  induction n with
  | zero => exact S.thompsonHom_genA
  | succ k ih => cases k with
    | zero => exact S.thompsonHom_genB
    | succ m =>
      have hmap := congrArg S.thompsonHom
        (ThompsonFPresented.gen_conj_eq (k := 0) (n := m + 1) (Nat.succ_pos m))
      simp only [map_mul, map_inv, ThompsonFPresented.gen_zero, S.thompsonHom_genA, ih] at hmap
      rw [← hmap, S.canonAssoc_zero, S.canonAssoc_succ, S.canonAssoc_succ, S.canonAssoc_succ]
      exact S.rightShift_units_conj (S.canonAssoc m)
/-- The canonical associators `canonAssoc n` satisfy `Xᵢ⁻¹ * Xⱼ * Xᵢ = X_{j+1}` for `i < j`. -/
theorem canonAssoc_conj_eq {i j : ℕ} (h : i < j) :
    (S.canonAssoc i)⁻¹ * S.canonAssoc j * S.canonAssoc i = S.canonAssoc (j + 1) := by
  rw [← S.thompsonHom_gen i, ← S.thompsonHom_gen j, ← S.thompsonHom_gen (j + 1),
    ← map_inv, ← map_mul, ← map_mul, ThompsonFPresented.gen_conj_eq h]
/-- The range of `S.thompsonHom` is precisely `S.canonicalAssocSubgroup`. -/
theorem range_thompsonHom : S.thompsonHom.range = S.canonicalAssocSubgroup := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨g, rfl⟩
    refine PresentedGroup.generated_by _ (S.canonicalAssocSubgroup.comap S.thompsonHom) ?_ g
    intro i; fin_cases i
    · change S.thompsonHom ThompsonFPresented.genA ∈ S.canonicalAssocSubgroup
      rw [S.thompsonHom_genA]; exact Subgroup.subset_closure (by simp)
    · change S.thompsonHom ThompsonFPresented.genB ∈ S.canonicalAssocSubgroup
      rw [S.thompsonHom_genB]; exact Subgroup.subset_closure (by simp)
  · rintro _ (rfl | rfl) <;>
      [exact ⟨ThompsonFPresented.genA, S.thompsonHom_genA⟩;
        exact ⟨ThompsonFPresented.genB, S.thompsonHom_genB⟩]
/-- Every `canonAssoc n` belongs to `S.canonicalAssocSubgroup`. -/
theorem canonAssoc_mem_canonicalAssocSubgroup (n : ℕ) :
    S.canonAssoc n ∈ S.canonicalAssocSubgroup :=
  S.range_thompsonHom ▸ ⟨ThompsonFPresented.gen n, S.thompsonHom_gen n⟩
/-- `S.canonicalAssocSubgroup` is closed under `b ↦ 1 ⊗ b`. -/
theorem rightHom_mem_canonicalAssocSubgroup {x : Mˣ} (hx : x ∈ S.canonicalAssocSubgroup) :
    Units.map S.rightHom x ∈ S.canonicalAssocSubgroup :=
  ((Subgroup.closure_le _).mpr (by
    rintro _ (rfl | rfl) <;>
      [exact S.canonAssoc_mem_canonicalAssocSubgroup 1;
        exact S.canonAssoc_mem_canonicalAssocSubgroup 2]) :
      S.canonicalAssocSubgroup ≤ S.canonicalAssocSubgroup.comap (Units.map S.rightHom)) hx
/-- `S.canonicalAssocSubgroup` is closed under `a ↦ a ⊗ 1`. -/
theorem leftHom_mem_canonicalAssocSubgroup {x : Mˣ} (hx : x ∈ S.canonicalAssocSubgroup) :
    Units.map S.leftHom x ∈ S.canonicalAssocSubgroup := by
  set G := S.canonicalAssocSubgroup
  have ha := S.canonAssoc_mem_canonicalAssocSubgroup 0
  have hb := S.canonAssoc_mem_canonicalAssocSubgroup 1
  have h0 : Units.map S.leftHom (S.canonAssoc 0) ∈ G := by
    have hp : S.assoc * S.assoc = Units.map S.leftHom S.assoc * S.assoc * S.canonAssoc 1 :=
      Units.ext S.pentagon
    have heq : Units.map S.leftHom S.assoc = S.assoc * S.assoc * (S.canonAssoc 1)⁻¹ * S.assoc⁻¹ :=
      by simpa [mul_assoc] using congrArg (fun z ↦ z * (S.canonAssoc 1)⁻¹ * S.assoc⁻¹) hp.symm
    rw [S.canonAssoc_zero, heq]
    exact G.mul_mem (G.mul_mem (G.mul_mem ha ha) (G.inv_mem hb)) (G.inv_mem ha)
  have h1 : Units.map S.leftHom (S.canonAssoc 1) ∈ G := by
    have heq : Units.map S.leftHom (S.canonAssoc 1) =
        S.assoc * Units.map S.rightHom (Units.map S.leftHom S.assoc) * S.assoc⁻¹ := Units.ext (by
      simpa [mul_assoc] using
        congrArg (fun z ↦ z * ((S.assoc⁻¹ : Mˣ) : M)) (S.naturality 1 (S.assoc : M) 1).symm)
    rw [heq]
    exact G.mul_mem (G.mul_mem ha (S.rightHom_mem_canonicalAssocSubgroup h0)) (G.inv_mem ha)
  exact ((Subgroup.closure_le _).mpr (by rintro _ (rfl | rfl) <;> [exact h0; exact h1]) :
    G ≤ G.comap (Units.map S.leftHom)) hx

end SemiMonoidalMonoid

/-- **Theorem `noSS-thm`, Part 1**: if a faithful semi-monoidal monoid `(M, ⊗)` has trivial
associator `S.assoc = 1`, then `1` acts strictly as a two-sided unit for `⊗` and `M` is
commutative. -/
theorem noSS_part_one {M : Type u} [Monoid M] (S : SemiMonoidalMonoid M)
    (hL : Function.Injective fun b : M ↦ S.tensor (1, b))
    (hR : Function.Injective fun a : M ↦ S.tensor (a, 1)) (hassoc : S.assoc = 1) :
    (∀ a : M, S.tensor (a, 1) = a ∧ S.tensor (1, a) = a) ∧ (∀ a b : M, a * b = b * a) := by
  have hstrict : ∀ f g h : M, S.tensor (f, S.tensor (g, h)) = S.tensor (S.tensor (f, g), h) :=
    fun f g h ↦ by simpa [hassoc] using S.naturality f g h
  have hunit : ∀ a : M, S.tensor (a, 1) = a ∧ S.tensor (1, a) = a := fun a ↦
    ⟨(hR (by simpa [S.tensor_one_one] using hstrict a 1 1)).symm,
      hL (by simpa [S.tensor_one_one] using hstrict 1 1 a)⟩
  refine ⟨hunit, fun a b ↦ ?_⟩
  have h1 := S.tensor.map_mul (a, (1 : M)) ((1 : M), b)
  have h2 := S.tensor.map_mul ((1 : M), b) (a, (1 : M))
  simp only [Prod.mk_mul_mk, mul_one, one_mul, (hunit a).1, (hunit b).2] at h1 h2
  exact h1.symm.trans h2

/-- **Theorem `noSS-thm`, Part 2**: if a faithful semi-monoidal monoid `(M, ⊗)` has nontrivial
associator `S.assoc ≠ 1`, then `S.canonicalAssocSubgroup` is isomorphic to
`ThompsonFPresented`. -/
noncomputable def noSS_part_two {M : Type u} [Monoid M] (S : SemiMonoidalMonoid M)
    (hL : Function.Injective fun b : M ↦ S.tensor (1, b))
    (hR : Function.Injective fun a : M ↦ S.tensor (a, 1)) (hassoc : S.assoc ≠ 1) :
    ThompsonFPresented ≃* S.canonicalAssocSubgroup := by
  have hnc : ¬ Commute (S.thompsonHom ThompsonFPresented.genA)
      (S.thompsonHom ThompsonFPresented.genB) := fun hcomm ↦ by
    rw [S.thompsonHom_genA, S.thompsonHom_genB, SemiMonoidalMonoid.canonAssoc_zero,
      SemiMonoidalMonoid.canonAssoc_succ, SemiMonoidalMonoid.canonAssoc_zero] at hcomm
    have h1a : S.tensor (1, S.assoc) = (S.assoc : M) := hL (by
      simpa [← mul_assoc] using congrArg (((S.assoc⁻¹ : Mˣ) : M) * ·)
        ((S.naturality_rightShift S.assoc).trans (congrArg Units.val hcomm.eq).symm))
    have hmul : (1 : M) = S.tensor (S.assoc, 1) := by
      have hp := S.pentagon; rw [h1a] at hp
      simpa [mul_assoc] using
        congrArg (fun z ↦ z * ((S.assoc⁻¹ : Mˣ) : M) * ((S.assoc⁻¹ : Mˣ) : M)) hp
    exact hassoc (Units.ext (hR (by
      change S.tensor (S.assoc, 1) = S.tensor (1, 1); rw [← hmul, S.tensor_one_one])))
  have hinj := (MonoidHom.ker_eq_bot_iff S.thompsonHom).mp (Classical.byContradiction fun hne ↦
    hnc (abelian_quotient_of_ker_ne_bot S.thompsonHom hne _ _))
  exact (MulEquiv.ofBijective S.thompsonHom.rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), S.thompsonHom.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr S.range_thompsonHom)

/-- **Theorem `noSS-thm`**: full dichotomy for a faithful semi-monoidal monoid `(M, ⊗)`. -/
theorem noSS_thm {M : Type u} [Monoid M] (S : SemiMonoidalMonoid M)
    (hL : Function.Injective fun b : M ↦ S.tensor (1, b))
    (hR : Function.Injective fun a : M ↦ S.tensor (a, 1)) :
    (S.assoc = 1 ∧ (∀ a : M, S.tensor (a, 1) = a ∧ S.tensor (1, a) = a) ∧
        (∀ a b : M, a * b = b * a)) ∨
      Nonempty (ThompsonFPresented ≃* S.canonicalAssocSubgroup) := by
  by_cases h : S.assoc = 1
  · exact Or.inl ⟨h, noSS_part_one S hL hR h⟩
  · exact Or.inr ⟨noSS_part_two S hL hR h⟩

/-! ### 4. Girard's Conjunction as a Semi-Monoidal Monoid and Uniqueness of `α` -/

/-- Girard's conjunction `⋆` with associator `α = λ ρ⁻¹` as a semi-monoidal monoid on
`Equiv.Perm ℕ`. -/
def girardSemiMonoidal : SemiMonoidalMonoid (Equiv.Perm ℕ) where
  tensor := girardStarHom
  assoc := ⟨alpha, alpha⁻¹, mul_inv_cancel alpha, inv_mul_cancel alpha⟩
  naturality f g h := by simpa only [girardStarHom_apply] using alpha_nat f g h
  pentagon := by simpa only [girardStarHom_apply, pow_two] using alpha_pentagon

/-- The tensor homomorphism of `girardSemiMonoidal` is `girardStarHom`. -/
@[simp] theorem girardSemiMonoidal_tensor : girardSemiMonoidal.tensor = girardStarHom := by rfl
/-- The associator of `girardSemiMonoidal` is `alpha`. -/
@[simp] theorem girardSemiMonoidal_assoc_val :
    (girardSemiMonoidal.assoc : Equiv.Perm ℕ) = alpha := by rfl

/-- **Uniqueness of the associator for Girard's conjunction**: `alpha` is the unique permutation
`τ ∈ Equiv.Perm ℕ` satisfying `τ * (f ⋆ (g ⋆ h)) = ((f ⋆ g) ⋆ h) * τ` for all `f, g, h`. -/
theorem girardStar_unique_assoc (τ : Equiv.Perm ℕ)
    (hnat : ∀ f g h : Equiv.Perm ℕ, τ * (f ⋆ (g ⋆ h)) = ((f ⋆ g) ⋆ h) * τ) : τ = alpha := by
  set σ : Equiv.Perm ℕ := alpha⁻¹ * τ
  have hcomm : ∀ f g h : Equiv.Perm ℕ, σ * (f ⋆ (g ⋆ h)) = (f ⋆ (g ⋆ h)) * σ := fun f g h ↦ by
    calc σ * (f ⋆ (g ⋆ h)) = alpha⁻¹ * (((f ⋆ g) ⋆ h) * τ) := by rw [mul_assoc, hnat]
      _ = alpha⁻¹ * (((f ⋆ g) ⋆ h) * alpha) * σ := by dsimp only [σ]; group
      _ = alpha⁻¹ * (alpha * (f ⋆ (g ⋆ h))) * σ := by rw [← alpha_nat]
      _ = (f ⋆ (g ⋆ h)) * σ := by group
  have h1 : σ = 1 := by
    ext n; rw [Equiv.Perm.one_apply]; by_contra hne; set m : ℕ := σ n
    have hkill : ∀ p : Equiv.Perm ℕ, σ * p = p * σ → p n = n → p m ≠ m → False :=
      fun p hcp hpn hpm ↦ hpm (by
        have h := DFunLike.congr_fun hcp n
        simp only [Equiv.Perm.mul_apply, hpn] at h; exact h.symm)
    rcases (by omega : m % 2 = 0 ∨ m % 4 = 1 ∨ m % 4 = 3) with hm | hm | hm
    · set k := m / 2; set k' := max k n + 1
      refine hkill (Equiv.swap k k' ⋆ (1 ⋆ 1)) (hcomm _ 1 1) ?_
        (by rw [show m = 2 * k by omega, girardStar_two_mul, Equiv.swap_apply_left]; omega)
      rw [girardStar_apply]; split_ifs <;>
        [rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; simp] <;> omega
    · set k := m / 4; set k' := max k n + 1
      refine hkill (1 ⋆ (Equiv.swap k k' ⋆ 1)) (hcomm 1 _ 1) ?_ (by
        rw [show m = 2 * (2 * k) + 1 by omega, girardStar_two_mul_add_one, girardStar_two_mul,
          Equiv.swap_apply_left]; omega)
      rw [girardStar_apply]; split_ifs <;>
        [simp; (rw [girardStar_apply]; split_ifs <;>
          [rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; simp])] <;> omega
    · set k := m / 4; set k' := max k n + 1
      refine hkill (1 ⋆ (1 ⋆ Equiv.swap k k')) (hcomm 1 1 _) ?_ (by
        rw [show m = 2 * (2 * k + 1) + 1 by omega, girardStar_two_mul_add_one,
          girardStar_two_mul_add_one, Equiv.swap_apply_left]; omega)
      rw [girardStar_apply]; split_ifs <;>
        [simp; (rw [girardStar_apply]; split_ifs <;>
          [simp; rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]])] <;> omega
  exact (inv_mul_eq_one.mp h1).symm

private theorem girard_right_inj :
    Function.Injective fun b : Equiv.Perm ℕ ↦ girardSemiMonoidal.tensor (1, b) := by
  simpa only [girardSemiMonoidal_tensor, girardStarHom_apply] using girardStar_right_injective
private theorem girard_left_inj :
    Function.Injective fun a : Equiv.Perm ℕ ↦ girardSemiMonoidal.tensor (a, 1) := by
  simpa only [girardSemiMonoidal_tensor, girardStarHom_apply] using girardStar_left_injective

/-- **Remark (categorical proof of `lambda ≠ rho`)**: `lambda = rho` would make `alpha = 1`,
forcing `Equiv.Perm ℕ` commutative by `noSS_part_one`, contradicting `(0 1)(1 2) ≠ (1 2)(0 1)`. -/
theorem lambda_ne_rho_of_noSS : lambda ≠ rho := fun h ↦ by
  have hα : girardSemiMonoidal.assoc = 1 := Units.ext (by
    rw [girardSemiMonoidal_assoc_val, alpha_def, h, mul_inv_cancel]; rfl)
  have h0 := DFunLike.congr_fun
    ((noSS_part_one girardSemiMonoidal girard_right_inj girard_left_inj hα).2
      (Equiv.swap 0 1) (Equiv.swap 1 2)) 0
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0

/-- The canonical associativity subgroup of Girard's conjunction on `Equiv.Perm ℕ` is
canonically isomorphic to Thompson's group `ThompsonFPresented`. -/
noncomputable def girard_canonicalAssocSubgroup_iso :
    ThompsonFPresented ≃* girardSemiMonoidal.canonicalAssocSubgroup :=
  noSS_part_two girardSemiMonoidal girard_right_inj girard_left_inj (fun h ↦ by
    have hα : alpha = 1 := congrArg Units.val h
    rw [alpha_def, mul_inv_eq_one] at hα; exact lambda_ne_rho_of_noSS hα)

/-! ### 5. Ternary Conjunction Functors and Decomposition of the Associator -/

/-- Naturality of `rho` between `starThree` and right-associated binary conjunction. -/
theorem rho_starThree_nat (f g h : Equiv.Perm ℕ) :
    rho * starThree f g h = (f ⋆ (g ⋆ h)) * rho := by
  ext n; simp only [Equiv.Perm.mul_apply]; set k := n / 3
  rcases (by omega : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2) with hn | hn | hn
  · rw [hn, starThree_three_mul, rho_three_mul, rho_three_mul, girardStar_two_mul]
  · rw [hn, starThree_three_mul_add_one, rho_three_mul_add_one, rho_three_mul_add_one,
      show 4 * k + 1 = 2 * (2 * k) + 1 by omega, girardStar_two_mul_add_one,
      girardStar_two_mul]; omega
  · rw [hn, starThree_three_mul_add_two, rho_three_mul_add_two, rho_three_mul_add_two,
      show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, girardStar_two_mul_add_one,
      girardStar_two_mul_add_one]; omega
/-- Naturality of `lambda` between `starThree` and left-associated binary conjunction. -/
theorem lambda_starThree_nat (f g h : Equiv.Perm ℕ) :
    lambda * starThree f g h = ((f ⋆ g) ⋆ h) * lambda := by
  ext n; simp only [Equiv.Perm.mul_apply]; set k := n / 3
  rcases (by omega : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2) with hn | hn | hn
  · rw [hn, starThree_three_mul, lambda_three_mul, lambda_three_mul,
      show 4 * k = 2 * (2 * k) by omega, girardStar_two_mul, girardStar_two_mul]; omega
  · rw [hn, starThree_three_mul_add_one, lambda_three_mul_add_one, lambda_three_mul_add_one,
      show 4 * k + 2 = 2 * (2 * k + 1) by omega, girardStar_two_mul,
      girardStar_two_mul_add_one]; omega
  · rw [hn, starThree_three_mul_add_two, lambda_three_mul_add_two, lambda_three_mul_add_two,
      girardStar_two_mul_add_one]

private def asPerm {X Y : SingleObj (Equiv.Perm ℕ)} (f : X ⟶ Y) : Equiv.Perm ℕ := f
private def singleObjNatIso {D : Type*} [Category D] {F G : D ⥤ SingleObj (Equiv.Perm ℕ)}
    (τ : Equiv.Perm ℕ)
    (hnat : ∀ {X Y : D} (f : X ⟶ Y), τ * asPerm (F.map f) = asPerm (G.map f) * τ) : F ≅ G where
  hom := { app := fun _ ↦ τ, naturality := fun _ _ f ↦ hnat f }
  inv := { app := fun _ ↦ (τ⁻¹ : Equiv.Perm ℕ)
           naturality := fun _ _ f ↦ by
             change τ⁻¹ * asPerm (G.map f) = asPerm (F.map f) * τ⁻¹
             simpa [mul_assoc] using congrArg (fun x ↦ τ⁻¹ * x * τ⁻¹) (hnat f).symm }
  hom_inv_id := by ext; exact inv_mul_cancel τ
  inv_hom_id := by ext; exact mul_inv_cancel τ

/-- Three-fold product of `SingleObj (Equiv.Perm ℕ)`. -/
abbrev SingleObjPerm3 : Type :=
  SingleObj (Equiv.Perm ℕ) × SingleObj (Equiv.Perm ℕ) × SingleObj (Equiv.Perm ℕ)
/-- The ternary conjunction functor `(_ ⋆₃ _ ⋆₃ _)` on `SingleObj (Equiv.Perm ℕ)`. -/
def starThreeFunctor : SingleObjPerm3 ⥤ SingleObj (Equiv.Perm ℕ) where
  obj _ := SingleObj.star (Equiv.Perm ℕ)
  map f := starThree f.1 f.2.1 f.2.2
  map_id _ := starThree_one
  map_comp f g := starThree_mul g.1 g.2.1 g.2.2 f.1 f.2.1 f.2.2
/-- The left-associated binary conjunction functor `((_ ⋆ _) ⋆ _)`. -/
def starLeftAssocFunctor : SingleObjPerm3 ⥤ SingleObj (Equiv.Perm ℕ) :=
  tensorLeftAssocFunctor (singleObjProdFunctor girardStarHom)
/-- The right-associated binary conjunction functor `(_ ⋆ (_ ⋆ _))`. -/
def starRightAssocFunctor : SingleObjPerm3 ⥤ SingleObj (Equiv.Perm ℕ) :=
  tensorRightAssocFunctor (singleObjProdFunctor girardStarHom)
/-- **Proposition (Part 1)**: `(_ ⋆₃ _ ⋆₃ _) ≅ ((_ ⋆ _) ⋆ _)` with component `lambda`. -/
def starThreeLeftNatIso : starThreeFunctor ≅ starLeftAssocFunctor :=
  singleObjNatIso lambda fun f ↦ by
    change lambda * starThree f.1 f.2.1 f.2.2 =
      girardStarHom (girardStarHom (f.1, f.2.1), f.2.2) * lambda
    simpa only [girardStarHom_apply] using lambda_starThree_nat f.1 f.2.1 f.2.2
/-- **Proposition (Part 2)**: `(_ ⋆₃ _ ⋆₃ _) ≅ (_ ⋆ (_ ⋆ _))` with component `rho`. -/
def starThreeRightNatIso : starThreeFunctor ≅ starRightAssocFunctor :=
  singleObjNatIso rho fun f ↦ by
    change rho * starThree f.1 f.2.1 f.2.2 =
      girardStarHom (f.1, girardStarHom (f.2.1, f.2.2)) * rho
    simpa only [girardStarHom_apply] using rho_starThree_nat f.1 f.2.1 f.2.2
/-- **Corollary**: `starThreeRightNatIso.symm ≪≫ starThreeLeftNatIso` has component `alpha`. -/
theorem starAssocNatIso_eq_comp (X : SingleObjPerm3) :
    (starThreeRightNatIso.symm ≪≫ starThreeLeftNatIso).hom.app X = alpha := alpha_def.symm

/-! ### 6. Figure 1: The Commuting Pentagram over $\mathcal{S}(\mathbb{N})$ -/

/-- Four-fold product of `SingleObj (Equiv.Perm ℕ)`. -/
abbrev SingleObjPerm4 : Type := SingleObj (Equiv.Perm ℕ) × SingleObjPerm3

private def p4F (F : Equiv.Perm ℕ → Equiv.Perm ℕ → Equiv.Perm ℕ → Equiv.Perm ℕ → Equiv.Perm ℕ)
    (h1 : F 1 1 1 1 = 1 := by simp)
    (hmul : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      F (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) (d₁ * d₂) = F a₁ b₁ c₁ d₁ * F a₂ b₂ c₂ d₂ := by
        intros; simp only [girardStar_mul, starThree_mul]) :
    SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) where
  obj _ := SingleObj.star (Equiv.Perm ℕ)
  map f := F f.1 f.2.1 f.2.2.1 f.2.2.2
  map_id _ := h1
  map_comp f g := hmul g.1 g.2.1 g.2.2.1 g.2.2.2 f.1 f.2.1 f.2.2.1 f.2.2.2
private theorem wL {τ a b : Equiv.Perm ℕ} (h : τ * a = b * τ) (c : Equiv.Perm ℕ) :
    (1 ⋆ τ) * (c ⋆ a) = (c ⋆ b) * (1 ⋆ τ) := by
  rw [← girardStar_mul, ← girardStar_mul, one_mul, mul_one, h]
private theorem wR {τ a b : Equiv.Perm ℕ} (h : τ * a = b * τ) (c : Equiv.Perm ℕ) :
    (τ ⋆ 1) * (a ⋆ c) = (b ⋆ c) * (τ ⋆ 1) := by
  rw [← girardStar_mul, ← girardStar_mul, one_mul, mul_one, h]
private theorem rho_inv_nat (f g h : Equiv.Perm ℕ) :
    rho⁻¹ * (f ⋆ (g ⋆ h)) = starThree f g h * rho⁻¹ := by
  simpa [mul_assoc] using congrArg (fun x ↦ rho⁻¹ * x * rho⁻¹) (rho_starThree_nat f g h).symm

/-- Outer vertex `V0` of Figure 1: `a ⋆ (b ⋆ (c ⋆ d))`. -/
def pentagramV0 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ a ⋆ (b ⋆ (c ⋆ d))
/-- Outer vertex `V1` of Figure 1: `(a ⋆ b) ⋆ (c ⋆ d)`. -/
def pentagramV1 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ (a ⋆ b) ⋆ (c ⋆ d)
/-- Outer vertex `V2` of Figure 1: `((a ⋆ b) ⋆ c) ⋆ d`. -/
def pentagramV2 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ ((a ⋆ b) ⋆ c) ⋆ d
/-- Outer vertex `V3` of Figure 1: `(a ⋆ (b ⋆ c)) ⋆ d`. -/
def pentagramV3 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ (a ⋆ (b ⋆ c)) ⋆ d
/-- Outer vertex `V4` of Figure 1: `a ⋆ ((b ⋆ c) ⋆ d)`. -/
def pentagramV4 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ a ⋆ ((b ⋆ c) ⋆ d)
/-- Inner vertex `E0` of Figure 1: `a ⋆₃ b ⋆₃ (c ⋆ d)`. -/
def pentagramE0 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ starThree a b (c ⋆ d)
/-- Inner vertex `E1` of Figure 1: `(a ⋆ b) ⋆₃ c ⋆₃ d`. -/
def pentagramE1 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ starThree (a ⋆ b) c d
/-- Inner vertex `E2` of Figure 1: `(a ⋆₃ b ⋆₃ c) ⋆ d`. -/
def pentagramE2 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ starThree a b c ⋆ d
/-- Inner vertex `E3` of Figure 1: `a ⋆₃ (b ⋆ c) ⋆₃ d`. -/
def pentagramE3 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ starThree a (b ⋆ c) d
/-- Inner vertex `E4` of Figure 1: `a ⋆ (b ⋆₃ c ⋆₃ d)`. -/
def pentagramE4 : SingleObjPerm4 ⥤ SingleObj (Equiv.Perm ℕ) :=
  p4F fun a b c d ↦ a ⋆ starThree b c d

/-- Red edge `V0 ≅ V1` with component `alpha`. -/
def pentagramRedV0V1 : pentagramV0 ≅ pentagramV1 :=
  singleObjNatIso alpha fun f ↦ alpha_nat f.1 f.2.1 (f.2.2.1 ⋆ f.2.2.2)
/-- Red edge `V1 ≅ V2` with component `alpha`. -/
def pentagramRedV1V2 : pentagramV1 ≅ pentagramV2 :=
  singleObjNatIso alpha fun f ↦ alpha_nat (f.1 ⋆ f.2.1) f.2.2.1 f.2.2.2
/-- Red edge `V0 ≅ V4` with component `1 ⋆ alpha`. -/
def pentagramRedV0V4 : pentagramV0 ≅ pentagramV4 :=
  singleObjNatIso (1 ⋆ alpha) fun f ↦ wL (alpha_nat f.2.1 f.2.2.1 f.2.2.2) f.1
/-- Red edge `V4 ≅ V3` with component `alpha`. -/
def pentagramRedV4V3 : pentagramV4 ≅ pentagramV3 :=
  singleObjNatIso alpha fun f ↦ alpha_nat f.1 (f.2.1 ⋆ f.2.2.1) f.2.2.2
/-- Red edge `V3 ≅ V2` with component `alpha ⋆ 1`. -/
def pentagramRedV3V2 : pentagramV3 ≅ pentagramV2 :=
  singleObjNatIso (alpha ⋆ 1) fun f ↦ wR (alpha_nat f.1 f.2.1 f.2.2.1) f.2.2.2

/-- Olive edge `V0 ≅ E0` with component `rho⁻¹`. -/
def pentagramOliveV0E0 : pentagramV0 ≅ pentagramE0 :=
  singleObjNatIso rho⁻¹ fun f ↦ rho_inv_nat f.1 f.2.1 (f.2.2.1 ⋆ f.2.2.2)
/-- Olive edge `E0 ≅ V1` with component `lambda`. -/
def pentagramOliveE0V1 : pentagramE0 ≅ pentagramV1 :=
  singleObjNatIso lambda fun f ↦ lambda_starThree_nat f.1 f.2.1 (f.2.2.1 ⋆ f.2.2.2)
/-- Olive edge `V1 ≅ E1` with component `rho⁻¹`. -/
def pentagramOliveV1E1 : pentagramV1 ≅ pentagramE1 :=
  singleObjNatIso rho⁻¹ fun f ↦ rho_inv_nat (f.1 ⋆ f.2.1) f.2.2.1 f.2.2.2
/-- Olive edge `E1 ≅ V2` with component `lambda`. -/
def pentagramOliveE1V2 : pentagramE1 ≅ pentagramV2 :=
  singleObjNatIso lambda fun f ↦ lambda_starThree_nat (f.1 ⋆ f.2.1) f.2.2.1 f.2.2.2
/-- Olive edge `V0 ≅ E4` with component `1 ⋆ rho⁻¹`. -/
def pentagramOliveV0E4 : pentagramV0 ≅ pentagramE4 :=
  singleObjNatIso (1 ⋆ rho⁻¹) fun f ↦ wL (rho_inv_nat f.2.1 f.2.2.1 f.2.2.2) f.1
/-- Olive edge `E4 ≅ V4` with component `1 ⋆ lambda`. -/
def pentagramOliveE4V4 : pentagramE4 ≅ pentagramV4 :=
  singleObjNatIso (1 ⋆ lambda) fun f ↦ wL (lambda_starThree_nat f.2.1 f.2.2.1 f.2.2.2) f.1
/-- Olive edge `V4 ≅ E3` with component `rho⁻¹`. -/
def pentagramOliveV4E3 : pentagramV4 ≅ pentagramE3 :=
  singleObjNatIso rho⁻¹ fun f ↦ rho_inv_nat f.1 (f.2.1 ⋆ f.2.2.1) f.2.2.2
/-- Olive edge `E3 ≅ V3` with component `lambda`. -/
def pentagramOliveE3V3 : pentagramE3 ≅ pentagramV3 :=
  singleObjNatIso lambda fun f ↦ lambda_starThree_nat f.1 (f.2.1 ⋆ f.2.2.1) f.2.2.2
/-- Olive edge `V3 ≅ E2` with component `rho⁻¹ ⋆ 1`. -/
def pentagramOliveV3E2 : pentagramV3 ≅ pentagramE2 :=
  singleObjNatIso (rho⁻¹ ⋆ 1) fun f ↦ wR (rho_inv_nat f.1 f.2.1 f.2.2.1) f.2.2.2
/-- Olive edge `E2 ≅ V2` with component `lambda ⋆ 1`. -/
def pentagramOliveE2V2 : pentagramE2 ≅ pentagramV2 :=
  singleObjNatIso (lambda ⋆ 1) fun f ↦ wR (lambda_starThree_nat f.1 f.2.1 f.2.2.1) f.2.2.2

/-- Blue edge `E0 ≅ E1` with component `rho⁻¹ * lambda`. -/
def pentagramBlueE0E1 : pentagramE0 ≅ pentagramE1 := pentagramOliveE0V1 ≪≫ pentagramOliveV1E1
/-- Blue edge `E1 ≅ E2` with component `(lambda⁻¹ ⋆ 1) * lambda`. -/
def pentagramBlueE1E2 : pentagramE1 ≅ pentagramE2 := pentagramOliveE1V2 ≪≫ pentagramOliveE2V2.symm
/-- Blue edge `E3 ≅ E2` with component `(rho⁻¹ ⋆ 1) * lambda`. -/
def pentagramBlueE3E2 : pentagramE3 ≅ pentagramE2 := pentagramOliveE3V3 ≪≫ pentagramOliveV3E2
/-- Blue edge `E4 ≅ E3` with component `rho⁻¹ * (1 ⋆ lambda)`. -/
def pentagramBlueE4E3 : pentagramE4 ≅ pentagramE3 := pentagramOliveE4V4 ≪≫ pentagramOliveV4E3
/-- Blue edge `E4 ≅ E0` with component `rho⁻¹ * (1 ⋆ rho)`. -/
def pentagramBlueE4E0 : pentagramE4 ≅ pentagramE0 := pentagramOliveV0E4.symm ≪≫ pentagramOliveV0E0

/-- Component formula for `pentagramBlueE0E1`: `rho⁻¹ * lambda`. -/
@[simp] theorem pentagramBlueE0E1_hom_app (X : SingleObjPerm4) :
    pentagramBlueE0E1.hom.app X = rho⁻¹ * lambda := by rfl
/-- Component formula for `pentagramBlueE1E2`: `(lambda⁻¹ ⋆ 1) * lambda`. -/
@[simp] theorem pentagramBlueE1E2_hom_app (X : SingleObjPerm4) :
    pentagramBlueE1E2.hom.app X = (lambda⁻¹ ⋆ 1) * lambda := by
  change (lambda ⋆ 1)⁻¹ * lambda = _; simp only [girardStar_inv, inv_one]
/-- Component formula for `pentagramBlueE3E2`: `(rho⁻¹ ⋆ 1) * lambda`. -/
@[simp] theorem pentagramBlueE3E2_hom_app (X : SingleObjPerm4) :
    pentagramBlueE3E2.hom.app X = (rho⁻¹ ⋆ 1) * lambda := by rfl
/-- Component formula for `pentagramBlueE4E3`: `rho⁻¹ * (1 ⋆ lambda)`. -/
@[simp] theorem pentagramBlueE4E3_hom_app (X : SingleObjPerm4) :
    pentagramBlueE4E3.hom.app X = rho⁻¹ * (1 ⋆ lambda) := by rfl
/-- Component formula for `pentagramBlueE4E0`: `rho⁻¹ * (1 ⋆ rho)`. -/
@[simp] theorem pentagramBlueE4E0_hom_app (X : SingleObjPerm4) :
    pentagramBlueE4E0.hom.app X = rho⁻¹ * (1 ⋆ rho) := by
  change rho⁻¹ * (1 ⋆ rho⁻¹)⁻¹ = _; simp only [girardStar_inv, inv_one, inv_inv]

/-- Commutativity of the outer red pentagon (MacLane's pentagon) in Figure 1. -/
theorem pentagram_red_pentagon :
    pentagramRedV0V1 ≪≫ pentagramRedV1V2 =
      pentagramRedV0V4 ≪≫ pentagramRedV4V3 ≪≫ pentagramRedV3V2 := by
  ext X; change alpha * alpha = (alpha ⋆ 1) * (alpha * (1 ⋆ alpha))
  rw [← mul_assoc]; simpa [pow_two] using alpha_pentagon
/-- Commutativity of red-olive outer triangle 1: `(V0 → E0 → V1) = (V0 → V1)`. -/
theorem pentagram_red_olive_V0E0V1 :
    pentagramOliveV0E0 ≪≫ pentagramOliveE0V1 = pentagramRedV0V1 := by ext X; exact alpha_def.symm
/-- Commutativity of red-olive outer triangle 2: `(V1 → E1 → V2) = (V1 → V2)`. -/
theorem pentagram_red_olive_V1E1V2 :
    pentagramOliveV1E1 ≪≫ pentagramOliveE1V2 = pentagramRedV1V2 := by ext X; exact alpha_def.symm
/-- Commutativity of red-olive outer triangle 3: `(V0 → E4 → V4) = (V0 → V4)`. -/
theorem pentagram_red_olive_V0E4V4 :
    pentagramOliveV0E4 ≪≫ pentagramOliveE4V4 = pentagramRedV0V4 := by
  ext X; exact (girardStar_mul _ _ _ _).symm.trans (by rw [mul_one, ← alpha_def]; rfl)
/-- Commutativity of red-olive outer triangle 4: `(V4 → E3 → V3) = (V4 → V3)`. -/
theorem pentagram_red_olive_V4E3V3 :
    pentagramOliveV4E3 ≪≫ pentagramOliveE3V3 = pentagramRedV4V3 := by ext X; exact alpha_def.symm
/-- Commutativity of red-olive outer triangle 5: `(V3 → E2 → V2) = (V3 → V2)`. -/
theorem pentagram_red_olive_V3E2V2 :
    pentagramOliveV3E2 ≪≫ pentagramOliveE2V2 = pentagramRedV3V2 := by
  ext X; exact (girardStar_mul _ _ _ _).symm.trans (by rw [mul_one, ← alpha_def]; rfl)
/-- Commutativity of olive-blue inner triangle 1: `(E0 → V1 → E1) = (E0 → E1)`. -/
theorem pentagram_olive_blue_E0V1E1 :
    pentagramOliveE0V1 ≪≫ pentagramOliveV1E1 = pentagramBlueE0E1 := by rfl
/-- Commutativity of olive-blue inner triangle 2: `(E1 → E2 → V2) = (E1 → V2)`. -/
theorem pentagram_olive_blue_E1E2V2 :
    pentagramBlueE1E2 ≪≫ pentagramOliveE2V2 = pentagramOliveE1V2 := by simp [pentagramBlueE1E2]
/-- Commutativity of olive-blue inner triangle 3: `(E3 → V3 → E2) = (E3 → E2)`. -/
theorem pentagram_olive_blue_E3V3E2 :
    pentagramOliveE3V3 ≪≫ pentagramOliveV3E2 = pentagramBlueE3E2 := by rfl
/-- Commutativity of olive-blue inner triangle 4: `(E4 → V4 → E3) = (E4 → E3)`. -/
theorem pentagram_olive_blue_E4V4E3 :
    pentagramOliveE4V4 ≪≫ pentagramOliveV4E3 = pentagramBlueE4E3 := by rfl
/-- Commutativity of olive-blue inner triangle 5: `(V0 → E4 → E0) = (V0 → E0)`. -/
theorem pentagram_olive_blue_V0E4E0 :
    pentagramOliveV0E4 ≪≫ pentagramBlueE4E0 = pentagramOliveV0E0 := by simp [pentagramBlueE4E0]

/-- Commutativity of the inner blue pentagon `(E4 → E0 → E1 → E2) = (E4 → E3 → E2)`. -/
theorem pentagram_blue_pentagon :
    pentagramBlueE4E0 ≪≫ pentagramBlueE0E1 ≪≫ pentagramBlueE1E2 =
      pentagramBlueE4E3 ≪≫ pentagramBlueE3E2 := by
  have hred := pentagram_red_pentagon
  rw [← pentagram_red_olive_V0E0V1, ← pentagram_red_olive_V1E1V2, ← pentagram_red_olive_V0E4V4,
    ← pentagram_red_olive_V4E3V3, ← pentagram_red_olive_V3E2V2] at hred
  simpa only [pentagramBlueE4E0, pentagramBlueE0E1, pentagramBlueE1E2, pentagramBlueE4E3,
    pentagramBlueE3E2, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
    Iso.trans_refl] using
      congrArg (fun e ↦ (pentagramOliveV0E4.symm ≪≫ e) ≪≫ pentagramOliveE2V2.symm) hred

end Papers.arxiv_2202_04443
