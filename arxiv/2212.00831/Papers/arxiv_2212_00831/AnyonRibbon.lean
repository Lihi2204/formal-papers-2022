module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00831.AnyonBraided
public import Papers.arxiv_2212_00831.AnyonPivotal
public import Papers.arxiv_2212_00831.ExamplesData
public import Papers.arxiv_2212_00831.GaugeEquivalence
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all Papers.arxiv_2212_00831.ExamplesData

/-!
# Balanced, Spherical, and Ribbon Category Structures on `AnyonCat A`

This module equips `AnyonCat A` with its balanced twist (`TauCeti.BalancedCategory`) from
`TauCeti.balancedOfBraidedPivotal`, relates it to the explicit simple-object tangle
`anyonPsiSimple` (`\psi_a`, `source/anyon_systems.tex`, lines 473–490) and explicit twist scalar
`twistScalar A a`, establishes `TauCeti.SphericalCategory` and `TauCeti.RibbonCategory`, proves
`anyon_quantumDim_simpleObj_mat`, and instantiates semion, Fibonacci, and pointed `Vec(G)`.

## Main declarations

* `anyonBalancedCategory`, `twistScalar`, `anyonPsiSimple`, `balanced_twist_simpleObj_mat_apply`,
  `balanced_twist_mat_apply`: balanced twist and diagonal matrix formula on arbitrary objects.
* `anyonSphericalCategory`, `anyonRibbonCategory`, `anyonSphericalCategory_of_twist_dual`,
  `anyon_quantumDim_simpleObj_mat`, `spherical_and_twist_dual_refuted`: spherical/ribbon
  structures, simple quantum dimensions, and gauge-twisted `ZMod 3` counterexample showing
  `hsymm_diag` and `htwist_dual` are independent of Definition 2.1.
* `semion*`, `fibonacci*`, `pointedTrivial*`: semion (`θ_1 = i`, `d_1 = 1`), Fibonacci
  (`θ_τ = e^{4πi/5}`, `d_τ = φ`), and pointed `Vec(G)` (`θ_g = 1`, `d_g = 1`) instantiations.

## Source correspondence

* `source/anyon_systems.tex` (Subsection 2.1, lines 473–491) and `source/numerical_ex.tex`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing
open scoped Matrix

universe u

/-! ### 1. Balanced structure, tangle `\psi_a`, and explicit twist scalar -/

section BalancedAndTwist

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Balanced monoidal structure on `AnyonCat A` induced by `anyonBraiding` and
`anyonPivotalCategory` via `TauCeti.balancedOfBraidedPivotal`. -/
@[expose, instance_reducible]
def anyonBalancedCategory (A : AnyonSystem I) :
    TauCeti.BalancedCategory (AnyonCat A) :=
  let := anyonRigidCategory A; let := anyonPivotalCategory A
  TauCeti.balancedOfBraidedPivotal (AnyonCat A)

/-- Explicit twist scalar `θ_a = t_a (∑_c [(F^{aa a*}_a)⁻¹]_{1c} R^{aa}_c F^{aa a*}_{a; c1}) *
(F^{a a* a}_{a; 11})⁻¹` on a simple object `simpleObj A a`. -/
def twistScalar (A : AnyonSystem I) (a : I) : ℂ :=
  A.pivotal a *
    (∑ c : I, A.fInv a a (A.dual a) a A.one c * A.rSym a a c * A.F a a (A.dual a) a c A.one) *
    (A.F a (A.dual a) a a A.one A.one)⁻¹

/-- Canonical trivial-scalar isomorphism `simpleObj A a ≅ (simpleObj A a)**` identifying
`a** = a` without the pivotal sign. -/
def anyonDoubleDualCanonIso (A : AnyonSystem I) (a : I) :
    simpleObj A a ≅ anyonDualObj (anyonDualObj (simpleObj A a)) where
  hom := ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1⟩
  inv := ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1⟩
  hom_inv_id := by
    ext c p' p; rcases p' with ⟨⟨rfl⟩⟩; rcases p with ⟨⟨h⟩⟩
    rw [comp_mat, id_mat, Matrix.mul_apply, Finset.sum_eq_single
      (ULift.up (PLift.up (A.dual_dual c))) (fun q _ hq ↦ absurd (Subsingleton.elim q _) hq)
      (fun hq ↦ absurd (Finset.mem_univ _) hq)]
    simp [Subsingleton.elim (α := (simpleObj A c).Idx c) ⟨⟨rfl⟩⟩ ⟨⟨h⟩⟩]
  inv_hom_id := by
    ext c q' q; rcases q' with ⟨⟨h'⟩⟩; rcases q with ⟨⟨h⟩⟩
    obtain rfl : c = a := by simpa [A.dual_dual] using h
    rw [comp_mat, id_mat, Matrix.mul_apply, Finset.sum_eq_single (simpleIdx A c)
      (fun p _ hp ↦ absurd (Subsingleton.elim p _) hp) (fun hp ↦ absurd (Finset.mem_univ _) hp)]
    simp [Subsingleton.elim (α := (simpleObj A c).Idx (A.dual (A.dual c))) ⟨⟨h'⟩⟩ ⟨⟨h⟩⟩]

@[simp]
theorem anyonDoubleDualCanonIso_hom_mat_apply (A : AnyonSystem I) (a c : I)
    (q : (anyonDualObj (anyonDualObj (simpleObj A a))).Idx c) (p : (simpleObj A a).Idx c) :
    (anyonDoubleDualCanonIso A a).hom.mat c q p = 1 := (rfl)

@[simp]
theorem anyonDoubleDualCanonIso_inv_mat_apply (A : AnyonSystem I) (a c : I)
    (p : (simpleObj A a).Idx c) (q : (anyonDualObj (anyonDualObj (simpleObj A a))).Idx c) :
    (anyonDoubleDualCanonIso A a).inv.mat c p q = 1 := (rfl)

/-- On `simpleObj A a`, `(anyonDoubleDualObjIso (simpleObj A a)).hom` equals
`A.pivotal a • (anyonDoubleDualCanonIso A a).hom`. -/
theorem anyonDoubleDualObjIso_simpleObj_hom (A : AnyonSystem I) (a : I) :
    (anyonDoubleDualObjIso (simpleObj A a)).hom =
      A.pivotal a • (anyonDoubleDualCanonIso A a).hom := by
  ext c q p; rcases p with ⟨⟨rfl⟩⟩
  rw [anyonDoubleDualObjIso_hom_mat_apply, hom_smul_mat, Matrix.smul_apply, smul_eq_mul,
    anyonDoubleDualCanonIso_hom_mat_apply, mul_one,
    ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ (simpleIdx A c)) h]

/-- Explicit tangle `\psi_a : simpleObj A a ⟶ simpleObj A a` (`anyon_systems.tex` L473–488):
`(\id_a \otimes d_{a^*}) (c_{a, a^{**}} \otimes \id_{a^*}) (\id_{a^{**}} \otimes b_a)` under the
canonical identification `a^{**} = a`. -/
def anyonPsiSimple (A : AnyonSystem I) (a : I) :
    simpleObj A a ⟶ simpleObj A a :=
  let := anyonRigidCategory A
  let X := simpleObj A a
  let j := anyonDoubleDualCanonIso A a
  (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : AnyonCat A) ≫ (α_ X X (Xᘁ : AnyonCat A)).inv ≫
    (β_ X X).hom ▷ (Xᘁ : AnyonCat A) ≫ (α_ X X (Xᘁ : AnyonCat A)).hom ≫
    X ◁ (j.hom ▷ (Xᘁ : AnyonCat A) ≫
      ε_ (Xᘁ : AnyonCat A) ((Xᘁ : AnyonCat A)ᘁ : AnyonCat A)) ≫ (ρ_ X).hom

private lemma comp_drinfeldIso_inv {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)]
    (j : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
      (β_ X X).hom ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫
      X ◁ (j ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ (ρ_ X).hom =
      j ≫ (TauCeti.drinfeldIso X).inv := by
  rw [TauCeti.drinfeldIso_inv_eq]; symm
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]

/-- `anyonPsiSimple A a` equals `(anyonDoubleDualCanonIso A a).hom` followed by
`(TauCeti.drinfeldIso (simpleObj A a)).inv`. -/
theorem anyonPsiSimple_eq_canon_comp_drinfeldIso_inv (A : AnyonSystem I) (a : I) :
    let := anyonRigidCategory A
    anyonPsiSimple A a =
      (anyonDoubleDualCanonIso A a).hom ≫ (TauCeti.drinfeldIso (simpleObj A a)).inv := by
  dsimp only; let := anyonRigidCategory A
  exact comp_drinfeldIso_inv (simpleObj A a) (anyonDoubleDualCanonIso A a).hom

/-- On `simpleObj A a`, the balanced twist equals `A.pivotal a • anyonPsiSimple A a`
(`θ_a = t_a ψ_a`, `anyon_systems.tex` L489). -/
theorem balanced_twist_simpleObj_eq_smul_psi (A : AnyonSystem I) (a : I) :
    let := anyonBalancedCategory A
    TauCeti.BalancedCategory.twist.hom.app (simpleObj A a) =
      A.pivotal a • anyonPsiSimple A a := by
  dsimp only; let := anyonRigidCategory A; let := anyonPivotalCategory A
  change (TauCeti.balancedOfBraidedPivotal (AnyonCat A)).twist.hom.app (simpleObj A a) = _
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app, anyonPivotalCategory_pivotalIsoApp,
    anyonDoubleDualObjIso_simpleObj_hom, Linear.smul_comp,
    anyonPsiSimple_eq_canon_comp_drinfeldIso_inv]

/-- Explicit matrix value of `anyonPsiSimple A a` on `(simpleIdx A a, simpleIdx A a)`. -/
theorem anyonPsiSimple_mat_apply (A : AnyonSystem I) (a : I) :
    (anyonPsiSimple A a).mat a (simpleIdx A a) (simpleIdx A a) =
      (∑ c : I, A.fInv a a (A.dual a) a A.one c * A.rSym a a c *
          A.F a a (A.dual a) a c A.one) *
        (A.F a (A.dual a) a a A.one A.one)⁻¹ := by
  let := anyonRigidCategory A
  let X := simpleObj A a; let Xd : AnyonCat A := anyonDualObj X
  let Xdd : AnyonCat A := anyonDualObj Xd; let u₁ := simpleIdx A a
  let uDual : Xd.Idx (A.dual a) := ULift.up (PLift.up (A.dual_dual a))
  let u₀ : Xdd.Idx a := ULift.up (PLift.up (A.dual_dual a))
  let dStar : anyonTensorObj X Xd ⟶ 𝟙_ (AnyonCat A) :=
    anyonTensorHom (anyonDoubleDualCanonIso A a).hom (𝟙 Xd) ≫ anyonEval Xd
  have hdStar : ∀ (adm : A.AdmissibleTriple a (A.dual a) A.one),
      dStar.mat A.one (simpleIdx A A.one) ⟨a, A.dual a, adm, u₁, uDual⟩ =
        (A.F a (A.dual a) a a A.one A.one)⁻¹ := fun adm ↦ by
    simp only [dStar, comp_mat]
    rw [mul_whiskerRight_id_apply (X := X) (Z := Xdd) (Y := Xd) _
        (anyonDoubleDualCanonIso A a).hom (simpleIdx A A.one) adm u₁ uDual, Finset.sum_eq_single u₀
      (fun y _ hy ↦ absurd (Subsingleton.elim y u₀) hy) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [anyonEval_mat_apply, anyonDoubleDualCanonIso_hom_mat_apply, mul_one, ↓reduceDIte]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim (α := Xd.Idx (A.dual a)) uDual u₀) h]
  let coev : simpleObj A A.one ⟶ anyonTensorObj X Xd := anyonCoeval X
  let pref : X ⟶ anyonTensorObj X (anyonTensorObj X Xd) :=
    (anyonRightUnitor X).inv ≫ anyonTensorHom (𝟙 X) coev
  let mid : anyonTensorObj X (anyonTensorObj X Xd) ⟶ anyonTensorObj (anyonTensorObj X X) Xd :=
    anyonAssociatorInv X X Xd
  let br : anyonTensorObj (anyonTensorObj X X) Xd ⟶ anyonTensorObj (anyonTensorObj X X) Xd :=
    anyonTensorHom (anyonBraidingHom X X) (𝟙 Xd)
  have hpref : ∀ s : TensorIdx A X (anyonTensorObj X Xd) a,
      pref.mat a s u₁ = if s.right = A.one then 1 else 0 := by
    rintro ⟨sl, sr, sadm, ⟨⟨hsl⟩⟩, sy⟩; subst sl
    simp only [pref, comp_mat]
    rw [anyon_whiskerLeft_mul_apply coev _ sadm u₁ sy u₁]
    by_cases hsr : sr = A.one
    · subst hsr
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single (simpleIdx A A.one)
        (fun v _ hv ↦ absurd (Subsingleton.elim (α := (simpleObj A A.one).Idx A.one) v _) hv)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      change (anyonCoeval X).mat A.one sy (simpleIdx A A.one) * _ = 1
      rcases sy with ⟨syl, syr, syadm, ⟨⟨hsyl⟩⟩, syy⟩; subst syl
      have hsyr : syr = A.dual a := A.admissibleTriple_one_out.mp syadm; subst hsyr
      rw [anyonCoeval_mat_apply, anyonRightUnitor_inv_mat_simple]
      have hsy : u₁ = (A.dual_dual a ▸ syy : X.Idx a) := Subsingleton.elim _ _
      change (if h : A.dual (A.dual a) = a then
          if (h ▸ syy : X.Idx a) = u₁ then 1 else 0 else 0) *
        (if u₁ = u₁ then 1 else 0) = 1
      simp [A.dual_dual, hsy.symm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
      exact Finset.sum_eq_zero fun ⟨⟨h⟩⟩ _ ↦ absurd h hsr
  have hadm1 : A.AdmissibleTriple a A.one a := by simp
  have hadm2 : A.AdmissibleTriple a (A.dual a) A.one := by simp
  let r₀ : TensorIdx A X Xd A.one := ⟨a, A.dual a, hadm2, u₁, uDual⟩
  let s₀ : TensorIdx A X (anyonTensorObj X Xd) a := ⟨a, A.one, hadm1, u₁, r₀⟩
  have hmid : ∀ {c : I} (hc1 : A.AdmissibleTriple a a c) (hc2 : A.AdmissibleTriple c (A.dual a) a),
      (pref ≫ mid).mat a ⟨c, A.dual a, hc2, ⟨a, a, hc1, u₁, u₁⟩, uDual⟩ u₁ =
        A.F a a (A.dual a) a c A.one := fun hc1 hc2 ↦ by
    rw [comp_mat, Matrix.mul_apply, Finset.sum_eq_single s₀]
    · rw [hpref, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, anyonAssociatorInv_mat_apply]
      simp [s₀, r₀]
    · intro s _ hs; by_cases hsr : s.right = A.one
      · rcases s with ⟨sa, sr, sadm, ⟨⟨hsa⟩⟩, ⟨syl, syr, syadm, ⟨⟨hsyl⟩⟩, syy⟩⟩
        subst sa; subst syl; dsimp only at hsr; subst sr
        have hsyr : syr = A.dual a := A.admissibleTriple_one_out.mp syadm; subst hsyr
        cases Subsingleton.elim (α := Xd.Idx (A.dual a)) syy uDual; exact absurd rfl hs
      · rw [hpref, ite_eq_right_iff.mpr fun h ↦ absurd h hsr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbr : ∀ {c : I} (hc1 : A.AdmissibleTriple a a c) (hc2 : A.AdmissibleTriple c (A.dual a) a),
      ((pref ≫ mid) ≫ br).mat a ⟨c, A.dual a, hc2, ⟨a, a, hc1, u₁, u₁⟩, uDual⟩ u₁ =
        A.rSym a a c * A.F a a (A.dual a) a c A.one := fun hc1 hc2 ↦ by
    rw [comp_mat, anyon_whiskerRight_mul_apply (anyonBraidingHom X X) _ hc2
        ⟨a, a, hc1, u₁, u₁⟩ uDual u₁,
      Finset.sum_eq_single ⟨a, a, hc1, u₁, u₁⟩
        (fun ⟨_, _, _, ⟨⟨h1⟩⟩, ⟨⟨h2⟩⟩⟩ _ hz ↦ by subst h1; subst h2; exact absurd rfl hz)
        (fun h ↦ absurd (Finset.mem_univ _) h), hmid hc1 hc2]
    simp [anyonBraidingHom_mat_apply]
  have hpsi : anyonPsiSimple A a =
      ((((pref ≫ mid) ≫ br) ≫ anyonAssociatorHom X X Xd) ≫ anyonTensorHom (𝟙 X) dStar) ≫
        (anyonRightUnitor X).hom := by
    simp only [anyonPsiSimple, dStar, pref, coev, mid, br, anyonRigid_rightCoevaluation,
      anyonRigid_rightEvaluation, rightUnitor_inv_eq, rightUnitor_hom_eq, associator_inv_eq,
      associator_hom_eq, braiding_hom_eq, whiskerLeft_eq_anyonTensorHom,
      whiskerRight_eq_anyonTensorHom, Category.assoc]; rfl
  rw [hpsi, comp_mat, Matrix.mul_apply,
    Finset.sum_eq_single ⟨a, A.one, hadm1, u₁, simpleIdx A A.one⟩]
  · rw [anyonRightUnitor_hom_mat_simple, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
      comp_mat, anyon_whiskerLeft_mul_apply dStar _ hadm1 u₁ (simpleIdx A A.one) u₁,
      Finset.sum_eq_single r₀]
    · rw [hdStar hadm2, mul_comm]; congr 1
      rw [comp_mat, Matrix.mul_apply, sum_tensorIdx]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : A.AdmissibleTriple a a c ∧ A.AdmissibleTriple c (A.dual a) a
      · rcases hc with ⟨hc1, hc2⟩
        let x₀ : TensorIdx A X X c := ⟨a, a, hc1, u₁, u₁⟩
        have hx_eq : ∀ x : TensorIdx A X X c, x = x₀ := fun ⟨_, _, _, ⟨⟨h1⟩⟩, ⟨⟨h2⟩⟩⟩ ↦ by
          subst h1; subst h2; rfl
        rw [Finset.sum_eq_single (A.dual a) (fun b _ hb ↦ by
            split_ifs with h
            · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun ⟨⟨hy⟩⟩ _ ↦
                absurd (A.dual_eq_iff.mp hy) hb
            · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [hc2, ↓reduceDIte]
        rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ absurd (hx_eq x) hx) (fun h ↦ absurd
            (Finset.mem_univ _) h), Finset.sum_eq_single uDual (fun y _ hy ↦ absurd
            (Subsingleton.elim (α := Xd.Idx (A.dual a)) y uDual) hy) (fun h ↦ absurd
            (Finset.mem_univ _) h), hbr hc1 hc2, anyonAssociatorHom_mat_apply]
        simp only [r₀, x₀, ↓reduceDIte, ↓reduceIte, and_self]; ring
      · rw [Finset.sum_eq_zero fun b _ ↦ by
          split_ifs with hc2
          · exact Finset.sum_eq_zero fun ⟨_, _, hc1, ⟨⟨h1⟩⟩, ⟨⟨h2⟩⟩⟩ _ ↦
              Finset.sum_eq_zero fun ⟨⟨hy⟩⟩ _ ↦ by
                subst h1; subst h2; exact (hc ⟨hc1, (A.dual_eq_iff.mp hy).symm ▸ hc2⟩).elim
          · rfl, show A.F a a (A.dual a) a c A.one = 0 from A.sixJ.admissible_zero _ _ _ _ _ _
            fun hs ↦ hc ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩,
          mul_zero]
    · rintro ⟨ra, rb, radm, ⟨⟨hra⟩⟩, ry⟩ _ hr; subst ra
      have hrb : rb = A.dual a := A.admissibleTriple_one_out.mp radm; subst rb
      exact absurd (by cases Subsingleton.elim (α := Xd.Idx (A.dual a)) ry uDual; rfl) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq; rcases q with ⟨qa, qb, qadm, qx, ⟨⟨hqb⟩⟩⟩; subst qb
    have hqa : qa = a := A.admissibleTriple_one_right.mp qadm; subst qa
    cases Subsingleton.elim (α := X.Idx a) qx u₁; exact absurd rfl hq
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix entry of the balanced twist on `simpleObj A a` equals `twistScalar A a`. -/
theorem balanced_twist_simpleObj_mat_apply (A : AnyonSystem I) (a : I) :
    let := anyonBalancedCategory A
    (TauCeti.BalancedCategory.twist.hom.app (simpleObj A a)).mat a
        (simpleIdx A a) (simpleIdx A a) = twistScalar A a := by
  dsimp only; let := anyonBalancedCategory A
  rw [balanced_twist_simpleObj_eq_smul_psi, hom_smul_mat, Matrix.smul_apply, smul_eq_mul,
    anyonPsiSimple_mat_apply, twistScalar, mul_assoc]

/-- On `simpleObj A a`, the balanced twist acts as `twistScalar A a • 𝟙 (simpleObj A a)`. -/
theorem balanced_twist_simpleObj_eq_smul_id (A : AnyonSystem I) (a : I) :
    let := anyonBalancedCategory A
    TauCeti.BalancedCategory.twist.hom.app (simpleObj A a) =
      twistScalar A a • 𝟙 (simpleObj A a) := by
  dsimp only; let := anyonBalancedCategory A
  ext c r p; rcases r with ⟨⟨rfl⟩⟩; rcases p with ⟨⟨h⟩⟩; cases h
  simp only [show (⟨⟨rfl⟩⟩ : (simpleObj A c).Idx c) = simpleIdx A c from rfl,
    balanced_twist_simpleObj_mat_apply, hom_smul_mat, Matrix.smul_apply, id_mat,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]

private def simpleIncl {A : AnyonSystem I} (X : AnyonCat A) {c : I} (p : X.Idx c) :
    simpleObj A c ⟶ X where
  mat d := Matrix.of fun q _ ↦ if h : d = c then if h ▸ q = p then 1 else 0 else 0

/-- Balanced twist matrix `(twist.hom.app X).mat c q p` is diagonal with `twistScalar A c`. -/
theorem balanced_twist_mat_apply (A : AnyonSystem I)
    (X : AnyonCat A) (c : I) (q p : X.Idx c) :
    let := anyonBalancedCategory A
    (TauCeti.BalancedCategory.twist.hom.app X).mat c q p =
      if q = p then twistScalar A c else 0 := by
  dsimp only; let := anyonBalancedCategory A
  let θX : X ⟶ X := TauCeti.BalancedCategory.twist.hom.app X
  let θc : simpleObj A c ⟶ simpleObj A c := TauCeti.BalancedCategory.twist.hom.app (simpleObj A c)
  have hnat : simpleIncl X p ≫ θX = θc ≫ simpleIncl X p :=
    TauCeti.BalancedCategory.twist.hom.naturality (simpleIncl X p)
  have hmat := congrArg (fun φ ↦ φ.mat c q (simpleIdx A c)) hnat
  simp only [comp_mat, Matrix.mul_apply] at hmat
  rw [Finset.sum_eq_single p (fun y _ hy ↦ by simp [simpleIncl, hy]) (fun h ↦ absurd
      (Finset.mem_univ _) h), Finset.sum_eq_single (simpleIdx A c) (fun z _ hz ↦ absurd
      (Subsingleton.elim (α := (simpleObj A c).Idx c) z _) hz) (fun h ↦ absurd
      (Finset.mem_univ _) h)] at hmat
  simp only [θc, simpleIncl, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, mul_one,
    balanced_twist_simpleObj_mat_apply] at hmat
  rw [show (TauCeti.BalancedCategory.twist.hom.app X).mat c q p = θX.mat c q p from rfl, hmat]
  split_ifs <;> ring

end BalancedAndTwist

/-! ### 2. Spherical and ribbon structures and simple quantum dimensions -/

section SphericalAndRibbon

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- `AnyonCat A` is spherical whenever the vacuum diagonal $6j$-entries are dual-symmetric. -/
theorem anyonSphericalCategory (A : AnyonSystem I)
    (hsymm_diag : ∀ a : I,
      A.F a (A.dual a) a a A.one A.one =
        A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    TauCeti.SphericalCategory (AnyonCat A) := by
  dsimp only; let := anyonRigidCategory A; let := anyonPivotalCategory A
  refine ⟨fun {X} f ↦ ?_⟩
  ext c q p; rcases q with ⟨⟨rfl⟩⟩; rcases p with ⟨⟨h⟩⟩; cases h
  change (TauCeti.leftTrace f).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
    (TauCeti.rightTrace f).mat A.one (simpleIdx A A.one) (simpleIdx A A.one)
  rw [anyon_leftTrace_mat_apply, anyon_rightTrace_mat_apply]; simp_rw [hsymm_diag]

/-- `AnyonCat A` is a ribbon category whenever `twistScalar A` is invariant under duality. -/
theorem anyonRibbonCategory (A : AnyonSystem I)
    (htwist_dual : ∀ a : I, twistScalar A (A.dual a) = twistScalar A a) :
    let := anyonRigidCategory A
    let := anyonBalancedCategory A
    TauCeti.RibbonCategory (AnyonCat A) := by
  dsimp only; let := anyonRigidCategory A; let := anyonBalancedCategory A
  refine ⟨fun X ↦ ?_⟩; ext c q p
  rw [anyon_rightAdjointMate_mat_apply, balanced_twist_mat_apply, balanced_twist_mat_apply,
    htwist_dual]; simp [eq_comm]

/-- A dual-invariant twist induces a spherical category structure on `AnyonCat A` via
`TauCeti.sphericalCategory_of_ribbonCategory`. -/
theorem anyonSphericalCategory_of_twist_dual (A : AnyonSystem I)
    (htwist_dual : ∀ a : I, twistScalar A (A.dual a) = twistScalar A a) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    TauCeti.SphericalCategory (AnyonCat A) := by
  dsimp only; let := anyonRigidCategory A; let := anyonPivotalCategory A
  exact TauCeti.sphericalCategory_of_ribbonCategory (anyonRibbonCategory A htwist_dual)

/-- Quantum dimension of `simpleObj A a` on the vacuum sector equals
`A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹`. -/
@[simp]
theorem anyon_quantumDim_simpleObj_mat {A : AnyonSystem I}
    (hsph : let := anyonRigidCategory A; let := anyonPivotalCategory A
      TauCeti.SphericalCategory (AnyonCat A))
    (a : I) :
    let := anyonRigidCategory A; let := anyonPivotalCategory A; let := hsph
    (TauCeti.quantumDim (simpleObj A a)).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
      A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹ := by
  dsimp only; let := anyonRigidCategory A; let := anyonPivotalCategory A; let := hsph
  rw [TauCeti.quantumDim_eq_rightDim, rightDim_simpleObj_mat]

private lemma zmod3_pointed_admTriple_iff (a b c : ZMod 3) :
    (pointedTrivialAnyonSystem (ZMod 3)).AdmissibleTriple a b c ↔ a + b = c := by
  simp [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_admissibleTriple_iff]

private lemma zmod3_pointed_admSextuple (a b c d e f : ZMod 3) :
    AdmissibleSextuple (pointedTrivialAnyonSystem (ZMod 3)).toMultiplicityFreeFusionRing
      a b c d e f ↔
      a + b = e ∧ e + c = d ∧ b + c = f ∧ a + f = d := by
  simp [admissibleSextuple_iff, pointedTrivialAnyonSystem_toFusionRing,
    pointedFusionRing_admissibleTriple_iff]

/-- In [aboumrad2022, Definition 2.1, `anyon_systems.tex` lines 5–59, and `anyon_systems.tex`
lines 489–492], the paper asserts that every multiplicity-free anyon system defines a ribbon
fusion category. While pivotality and balancing do hold for every `AnyonSystem` (proved above in
`anyonPivotalCategory` and `anyonBalancedCategory`), the paper's axioms do not imply either
the spherical condition or twist duality $\theta_{a^*} = \theta_a$: twisting the trivial pointed
system on $\mathbb{Z}/3\mathbb{Z}$ (with $\eta \equiv 1$) by the cap gauge transformation
$g(1, 2, 0) = \omega = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$ (a primitive cube root of unity,
so $\omega^3 = 1$) and $g = 1$ on all other admissible triples satisfies all axioms of
`AnyonSystem` (including `pivotal_compat`, since the $(1, 1, 2)$ and $(2, 2, 1)$ instances reduce
to $\omega^3 = 1$ and $\omega^{-3} = 1$), yet yields
$F^{1,2,1}_1{}_{0,0} = \omega^{-1} \neq \omega = F^{2,1,2}_2{}_{0,0}$ and
$\theta_1 = \omega \neq \omega^{-1} = \theta_2$. -/
theorem spherical_and_twist_dual_refuted :
    ∃ A : AnyonSystem (ZMod 3),
      (A.F 1 (A.dual 1) 1 1 A.one A.one = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ ∧
        A.F (A.dual 1) 1 (A.dual 1) (A.dual 1) A.one A.one = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∧
        ¬ ∀ a : ZMod 3,
          A.F a (A.dual a) a a A.one A.one =
            A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one) ∧
      (twistScalar A 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∧
        twistScalar A (A.dual 1) = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ ∧
        ¬ ∀ a : ZMod 3, twistScalar A (A.dual a) = twistScalar A a) := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let ωbar : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩
  have hmul_bar : ω * ωbar = 1 := by
    rw [Complex.ext_iff]
    constructor <;> simp only [ω, ωbar, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im]
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring
  have homega_ne : ω ≠ 0 := left_ne_zero_of_mul_eq_one hmul_bar
  have homega_inv : ω⁻¹ = ωbar := inv_eq_of_mul_eq_one_right hmul_bar
  have hsq : ω ^ 2 = ωbar := by
    rw [Complex.ext_iff]
    constructor <;> simp only [ω, ωbar, sq, Complex.mul_re, Complex.mul_im]
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring
  have homega_cube : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ = ωbar * ω := by rw [hsq]
      _ = 1 := by rw [mul_comm, hmul_bar]
  have homega_inv_cube : (ω⁻¹) ^ 3 = 1 := by
    calc (ω⁻¹) ^ 3 = (ω ^ 3)⁻¹ := by ring
      _ = (1 : ℂ)⁻¹ := by rw [homega_cube]
      _ = 1 := inv_one
  let A₀ := pointedTrivialAnyonSystem (ZMod 3)
  let g : GaugeTransform A₀.toMultiplicityFreeFusionRing :=
    { val := fun a b c ↦
        if a + b = c then
          if a = 1 ∧ b = 2 ∧ c = 0 then ω else 1
        else 0
      ne_zero_iff := fun a b c ↦ by
        rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_admissibleTriple_iff]
        split_ifs with hab h120
        · simp [hab, homega_ne]
        · simp [hab]
        · simp [hab]
      one_left := fun a ↦ by
        have hone : A₀.one = (0 : ZMod 3) := by simp [A₀]
        rw [hone]
        have h0 : (0 : ZMod 3) ≠ 1 := by decide
        simp [h0]
      one_right := fun a ↦ by
        have hone : A₀.one = (0 : ZMod 3) := by simp [A₀]
        rw [hone]
        have h0 : (0 : ZMod 3) ≠ 2 := by decide
        simp [h0] }
  have hg120 : g.val 1 2 0 = ω := by
    have h1 : (1 : ZMod 3) + 2 = 0 := by decide
    have h2 : (1 : ZMod 3) = 1 ∧ (2 : ZMod 3) = 2 ∧ (0 : ZMod 3) = 0 := ⟨rfl, rfl, rfl⟩
    change (if (1 : ZMod 3) + 2 = 0 then
      if (1 : ZMod 3) = 1 ∧ (2 : ZMod 3) = 2 ∧ (0 : ZMod 3) = 0 then ω else 1 else 0) = ω
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
  have hg_other : ∀ x y z : ZMod 3, x + y = z → (x, y, z) ≠ (1, 2, 0) → g.val x y z = 1 := by
    intro x y z hxy hne
    change (if x + y = z then if x = 1 ∧ y = 2 ∧ z = 0 then ω else 1 else 0) = 1
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxy hn), ite_eq_right_iff.mpr]
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd rfl hne
  have hg000 : g.val 0 0 0 = 1 := hg_other 0 0 0 (by decide) (by decide)
  have hg011 : g.val 0 1 1 = 1 := hg_other 0 1 1 (by decide) (by decide)
  have hg101 : g.val 1 0 1 = 1 := hg_other 1 0 1 (by decide) (by decide)
  have hg022 : g.val 0 2 2 = 1 := hg_other 0 2 2 (by decide) (by decide)
  have hg202 : g.val 2 0 2 = 1 := hg_other 2 0 2 (by decide) (by decide)
  have hg112 : g.val 1 1 2 = 1 := hg_other 1 1 2 (by decide) (by decide)
  have hg221 : g.val 2 2 1 = 1 := hg_other 2 2 1 (by decide) (by decide)
  have hg210 : g.val 2 1 0 = 1 := hg_other 2 1 0 (by decide) (by decide)
  have hA0_F : ∀ a b c d e f : ZMod 3,
      A₀.sixJ.F a b c d e f =
        if AdmissibleSextuple A₀.toMultiplicityFreeFusionRing a b c d e f then 1 else 0 := by
    intro a b c d e f
    change A₀.F a b c d e f = _
    rw [pointedTrivialAnyonSystem_F, pointedTrivialSixJ_F, pointedTrivialAnyonSystem_toFusionRing]
  let A : AnyonSystem (ZMod 3) :=
    { toMultiplicityFreeFusionRing := A₀.toMultiplicityFreeFusionRing
      sixJ := g.applySixJ A₀.sixJ
      rSym := g.applyRSym A₀.rSym
      rSym_ne_zero := g.applyRSym_ne_zero A₀.rSym_ne_zero
      hexagon_pos := g.applyRSym_hexagon_pos A₀.hexagon_pos
      hexagon_neg := g.applyRSym_hexagon_neg A₀.hexagon_neg
      pivotal := A₀.pivotal
      pivotal_eq_one_or_neg_one := A₀.pivotal_eq_one_or_neg_one
      pivotal_one := A₀.pivotal_one
      pivotal_compat := fun {a b c} hadm ↦ by
        rw [zmod3_pointed_admTriple_iff] at hadm
        have hone0 : A₀.one = (0 : ZMod 3) := by simp [A₀]
        have hdual0 : ∀ x : ZMod 3, A₀.dual x = -x := fun _ ↦ by simp [A₀]
        have hpiv1 : ∀ x : ZMod 3, A₀.pivotal x = 1 := fun _ ↦ by simp [A₀]
        rw [hpiv1, hpiv1, hpiv1, mul_one, mul_one]
        change 1 = (g.applySixJ A₀.sixJ).F a b (A₀.dual c) A₀.one c (A₀.dual a) *
          (g.applySixJ A₀.sixJ).F b (A₀.dual c) a A₀.one (A₀.dual a) (A₀.dual b) *
          (g.applySixJ A₀.sixJ).F (A₀.dual c) a b A₀.one (A₀.dual b) c
        simp only [GaugeTransform.applySixJ_F, hA0_F, hone0, hdual0]
        have hs1 : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing a b (-c) 0 c (-a) :=
          (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr
            ⟨hadm, by ring, by rw [← hadm]; ring, by ring⟩
        have hs2 : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing b (-c) a 0 (-a) (-b) :=
          (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr
            ⟨by rw [← hadm]; ring, by ring, by rw [← hadm]; ring, by ring⟩
        have hs3 : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing (-c) a b 0 (-b) c :=
          (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr
            ⟨by rw [← hadm]; ring, by ring, hadm, by ring⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hs2 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hs3 hn)]
        have z0 : (0 : ZMod 3) + 0 = 0 := by decide
        have z1 : (0 : ZMod 3) + 1 = 1 := by decide
        have z2 : (0 : ZMod 3) + 2 = 2 := by decide
        have z3 : (1 : ZMod 3) + 0 = 1 := by decide
        have z4 : (1 : ZMod 3) + 1 = 2 := by decide
        have z5 : (1 : ZMod 3) + 2 = 0 := by decide
        have z6 : (2 : ZMod 3) + 0 = 2 := by decide
        have z7 : (2 : ZMod 3) + 1 = 0 := by decide
        have z8 : (2 : ZMod 3) + 2 = 1 := by decide
        have n0 : -(0 : ZMod 3) = 0 := by decide
        have n1 : -(1 : ZMod 3) = 2 := by decide
        have n2 : -(2 : ZMod 3) = 1 := by decide
        subst hadm
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by clear * - a; revert a; decide
        have hb : b = 0 ∨ b = 1 ∨ b = 2 := by clear * - b; revert b; decide
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, n0, n1, n2,
            hg000, hg011, hg101, hg022, hg202, hg112, hg221, hg210, hg120,
            mul_inv_cancel₀ homega_ne, mul_one, one_mul, inv_one]
        all_goals
          first
          | exact (show ω * ω * ω = 1 by linear_combination homega_cube).symm
          | exact (show ω⁻¹ * ω⁻¹ * ω⁻¹ = 1 by linear_combination homega_inv_cube).symm }
  have hone0 : A.one = (0 : ZMod 3) := by
    rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_one]
  have hdual2 : A.dual 1 = (2 : ZMod 3) := by
    rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_dual]
    decide
  have hdual1 : A.dual 2 = (1 : ZMod 3) := by
    rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_dual]
    decide
  have hF1 : A.F 1 (A.dual 1) 1 1 A.one A.one = ωbar := by
    rw [hone0, hdual2]
    have hs : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 1 2 1 1 0 0 :=
      (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr (by decide)
    change (g.applySixJ A₀.sixJ).F 1 2 1 1 0 0 = ωbar
    rw [GaugeTransform.applySixJ_F, hA0_F, ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn), hg120,
      hg_other 2 1 0 (by decide) (by decide), hg_other 1 0 1 (by decide) (by decide),
      hg_other 0 1 1 (by decide) (by decide), mul_one, one_mul, one_mul, mul_one, homega_inv]
  have hF2 : A.F (A.dual 1) 1 (A.dual 1) (A.dual 1) A.one A.one = ω := by
    rw [hone0, hdual2]
    have hs : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 2 1 2 2 0 0 :=
      (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr (by decide)
    change (g.applySixJ A₀.sixJ).F 2 1 2 2 0 0 = ω
    rw [GaugeTransform.applySixJ_F, hA0_F, ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn), hg120,
      hg_other 2 0 2 (by decide) (by decide), hg_other 2 1 0 (by decide) (by decide),
      hg_other 0 2 2 (by decide) (by decide)]
    ring
  have hadm112 : A.AdmissibleTriple 1 1 2 := by
    rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_admissibleTriple_iff]
    decide
  have hadm221 : A.AdmissibleTriple 2 2 1 := by
    rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_admissibleTriple_iff]
    decide
  have hT1 : twistScalar A 1 = ω := by
    simp only [twistScalar, hF1]
    rw [hone0, hdual2]
    have hsum1 : (∑ c : ZMod 3, A.fInv 1 1 2 1 0 c * A.rSym 1 1 c * A.F 1 1 2 1 c 0) = 1 := by
      rw [Finset.sum_eq_single (2 : ZMod 3)]
      · have hs : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 1 1 2 1 2 0 :=
          (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr (by decide)
        have hF112 : A.F 1 1 2 1 2 0 = ω := by
          change (g.applySixJ A₀.sixJ).F 1 1 2 1 2 0 = ω
          rw [GaugeTransform.applySixJ_F, hA0_F, ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn),
            hg120, hg_other 1 0 1 (by decide) (by decide),
            hg_other 1 1 2 (by decide) (by decide), hg_other 2 2 1 (by decide) (by decide)]
          ring
        have hmul := A.sixJ.mul_fInv (a := (1 : ZMod 3)) (b := 1) (c := 2) (d := 1) (e := 2)
          (e' := 2) hadm112 hadm221 hadm112 hadm221
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
          Finset.sum_eq_single (0 : ZMod 3)] at hmul
        · change A.F 1 1 2 1 2 0 * A.fInv 1 1 2 1 0 2 = 1 at hmul
          rw [hF112] at hmul
          have hinv112 : A.fInv 1 1 2 1 0 2 = ω⁻¹ :=
            eq_comm.mp (inv_eq_of_mul_eq_one_right hmul)
          have hR112 : A.rSym 1 1 2 = 1 := by
            change (g.applyRSym A₀.rSym) 1 1 2 = 1
            rw [GaugeTransform.applyRSym_apply, pointedTrivialAnyonSystem_rSym,
              hg_other 1 1 2 (by decide) (by decide)]
            ring
          rw [hinv112, hR112, hF112, mul_one, inv_mul_cancel₀ homega_ne]
        · intro f _ hf
          have hnot : ¬ AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 1 1 2 1 2 f := by
            rw [zmod3_pointed_admSextuple]
            rintro ⟨_, _, h12f, _⟩
            have h120 : (1 : ZMod 3) + 2 = 0 := by decide
            exact hf (h12f.symm.trans h120)
          exact mul_eq_zero_of_left
            ((g.applySixJ A₀.sixJ).admissible_zero 1 1 2 1 2 f hnot) _
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have hnot : ¬ AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 1 1 2 1 c 0 := by
          rw [zmod3_pointed_admSextuple]
          rintro ⟨h11c, _, _, _⟩
          have h112 : (1 : ZMod 3) + 1 = 2 := by decide
          exact hc (h11c.symm.trans h112)
        change A.fInv 1 1 2 1 0 c * A.rSym 1 1 c * (g.applySixJ A₀.sixJ).F 1 1 2 1 c 0 = 0
        rw [(g.applySixJ A₀.sixJ).admissible_zero 1 1 2 1 c 0 hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, pointedTrivialAnyonSystem_pivotal, mul_one, one_mul, ← homega_inv, inv_inv]
  have hT2 : twistScalar A (A.dual 1) = ωbar := by
    rw [hdual2]
    simp only [twistScalar]
    rw [hdual1]
    have hF2' : A.F 2 1 2 2 0 0 = ω := by
      rw [← hdual2, ← hone0]
      exact hF2
    rw [hone0, hF2']
    have hsum2 : (∑ c : ZMod 3, A.fInv 2 2 1 2 0 c * A.rSym 2 2 c * A.F 2 2 1 2 c 0) = 1 := by
      rw [Finset.sum_eq_single (1 : ZMod 3)]
      · have hs : AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 2 2 1 2 1 0 :=
          (zmod3_pointed_admSextuple _ _ _ _ _ _).mpr (by decide)
        have hF221 : A.F 2 2 1 2 1 0 = 1 := by
          change (g.applySixJ A₀.sixJ).F 2 2 1 2 1 0 = 1
          rw [GaugeTransform.applySixJ_F, hA0_F, ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn),
            hg_other 2 1 0 (by decide) (by decide), hg_other 2 0 2 (by decide) (by decide),
            hg_other 2 2 1 (by decide) (by decide), hg_other 1 1 2 (by decide) (by decide)]
          ring
        have hmul := A.sixJ.mul_fInv (a := (2 : ZMod 3)) (b := 2) (c := 1) (d := 2) (e := 1)
          (e' := 1) hadm221 hadm112 hadm221 hadm112
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
          Finset.sum_eq_single (0 : ZMod 3)] at hmul
        · change A.F 2 2 1 2 1 0 * A.fInv 2 2 1 2 0 1 = 1 at hmul
          rw [hF221, one_mul] at hmul
          have hR221 : A.rSym 2 2 1 = 1 := by
            change (g.applyRSym A₀.rSym) 2 2 1 = 1
            rw [GaugeTransform.applyRSym_apply, pointedTrivialAnyonSystem_rSym,
              hg_other 2 2 1 (by decide) (by decide)]
            ring
          rw [hmul, hR221, hF221]
          ring
        · intro f _ hf
          have hnot : ¬ AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 2 2 1 2 1 f := by
            rw [zmod3_pointed_admSextuple]
            rintro ⟨_, _, h21f, _⟩
            have h210 : (2 : ZMod 3) + 1 = 0 := by decide
            exact hf (h21f.symm.trans h210)
          exact mul_eq_zero_of_left
            ((g.applySixJ A₀.sixJ).admissible_zero 2 2 1 2 1 f hnot) _
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have hnot : ¬ AdmissibleSextuple A₀.toMultiplicityFreeFusionRing 2 2 1 2 c 0 := by
          rw [zmod3_pointed_admSextuple]
          rintro ⟨h22c, _, _, _⟩
          have h221 : (2 : ZMod 3) + 2 = 1 := by decide
          exact hc (h22c.symm.trans h221)
        change A.fInv 2 2 1 2 0 c * A.rSym 2 2 c * (g.applySixJ A₀.sixJ).F 2 2 1 2 c 0 = 0
        rw [(g.applySixJ A₀.sixJ).admissible_zero 2 2 1 2 c 0 hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum2, pointedTrivialAnyonSystem_pivotal, mul_one, one_mul, homega_inv]
  have hne_im : ωbar ≠ ω := by
    intro heq
    have him := congrArg Complex.im heq
    simp [ω, ωbar] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨A, ⟨hF1, hF2, fun hall ↦ ?_⟩, ⟨hT1, hT2, fun hall ↦ ?_⟩⟩
  · have hbad := hall 1
    rw [hF1, hF2] at hbad
    exact absurd hbad hne_im
  · have hbad := hall 1
    rw [hT1, hT2] at hbad
    exact absurd hbad hne_im

end SphericalAndRibbon

/-! ### 3. Concrete instantiations: semion, Fibonacci, and pointed $\mathrm{Vec}(G)$ -/

section Examples

private lemma sum_zmod2 (g : ZMod 2 → ℂ) : ∑ c : ZMod 2, g c = g 0 + g 1 := Fin.sum_univ_two g

private lemma semionF_def (a b c d e f : ZMod 2) : semionF a b c d e f =
    if AdmissibleSextuple semionFusionRing a b c d e f then
      if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1 else 0 := rfl
private lemma semionRSym_def (a b c : ZMod 2) :
    semionRSym a b c = if a = 1 ∧ b = 1 ∧ c = 0 then Complex.I else 1 := rfl
private lemma semionPivotal_def (a : ZMod 2) : semionPivotal a = if a = 0 then 1 else -1 := rfl

/-- Nonvanishing vacuum diagonal $6j$-entries for `semionAnyonSystem`. -/
theorem semion_hdiag (a : ZMod 2) :
    semionAnyonSystem.F (semionAnyonSystem.dual a) a
      (semionAnyonSystem.dual a) (semionAnyonSystem.dual a)
      semionAnyonSystem.one semionAnyonSystem.one ≠ 0 :=
  vacuum_diag_ne_zero semionAnyonSystem a

/-- Dual symmetry of vacuum diagonal $6j$-entries for `semionAnyonSystem`. -/
theorem semion_hsymm_diag (a : ZMod 2) :
    semionAnyonSystem.F a (semionAnyonSystem.dual a) a a
      semionAnyonSystem.one semionAnyonSystem.one =
      semionAnyonSystem.F (semionAnyonSystem.dual a) a (semionAnyonSystem.dual a)
        (semionAnyonSystem.dual a) semionAnyonSystem.one semionAnyonSystem.one := by
  rw [show semionAnyonSystem.dual a = a from semionFusionRing_dual a]

/-- Twist scalar of the vacuum sector in `semionAnyonSystem`: `θ_0 = 1`. -/
@[simp]
theorem semion_twistScalar_zero : twistScalar semionAnyonSystem 0 = 1 := by
  simp only [twistScalar]; rw [show semionAnyonSystem.dual 0 = 0 from semionFusionRing_dual 0]
  change semionPivotal 0 * (∑ c : ZMod 2,
      semionF 0 0 0 0 0 c * semionRSym 0 0 c * semionF 0 0 0 0 c 0) * (semionF 0 0 0 0 0 0)⁻¹ = 1
  rw [sum_zmod2]; simp [semionPivotal_def, semionF_def, semionRSym_def, admissibleSextuple_iff,
    semionFusionRing_admissibleTriple_iff]

/-- Semion topological spin `θ_1 = i` (`twistScalar semionAnyonSystem 1 = Complex.I`). -/
@[simp]
theorem semion_twistScalar_one : twistScalar semionAnyonSystem 1 = Complex.I := by
  simp only [twistScalar]; rw [show semionAnyonSystem.dual 1 = 1 from semionFusionRing_dual 1]
  change semionPivotal 1 * (∑ c : ZMod 2,
      semionF 1 1 1 1 0 c * semionRSym 1 1 c * semionF 1 1 1 1 c 0) *
    (semionF 1 1 1 1 0 0)⁻¹ = Complex.I
  rw [sum_zmod2]; simp [semionPivotal_def, semionF_def, semionRSym_def, admissibleSextuple_iff,
    (by decide : ¬ semionFusionRing.AdmissibleTriple 1 1 1),
    (by decide : semionFusionRing.AdmissibleTriple 1 1 0),
    (by decide : semionFusionRing.AdmissibleTriple 0 1 1), (by decide : (1 : ZMod 2) ≠ 0)]

/-- Duality invariance of `twistScalar` on `semionAnyonSystem`. -/
theorem semion_twist_dual (a : ZMod 2) :
    twistScalar semionAnyonSystem (semionAnyonSystem.dual a) = twistScalar semionAnyonSystem a := by
  rw [show semionAnyonSystem.dual a = a from semionFusionRing_dual a]

/-- Concrete `TauCeti.RibbonCategory` instance on `AnyonCat semionAnyonSystem`. -/
theorem semionRibbonCategory :
    let := anyonRigidCategory semionAnyonSystem
    let := anyonBalancedCategory semionAnyonSystem
    TauCeti.RibbonCategory (AnyonCat semionAnyonSystem) :=
  anyonRibbonCategory semionAnyonSystem semion_twist_dual

/-- Concrete `TauCeti.SphericalCategory` instance on `AnyonCat semionAnyonSystem`. -/
theorem semionSphericalCategory :
    let := anyonRigidCategory semionAnyonSystem
    let := anyonPivotalCategory semionAnyonSystem
    TauCeti.SphericalCategory (AnyonCat semionAnyonSystem) :=
  anyonSphericalCategory semionAnyonSystem semion_hsymm_diag

/-- Semion balanced twist on `simpleObj semionAnyonSystem 1` equals `Complex.I`. -/
theorem semion_balanced_twist_one :
    let := anyonBalancedCategory semionAnyonSystem
    (TauCeti.BalancedCategory.twist.hom.app (simpleObj semionAnyonSystem 1)).mat 1
        (simpleIdx semionAnyonSystem 1) (simpleIdx semionAnyonSystem 1) = Complex.I := by
  dsimp only; rw [balanced_twist_simpleObj_mat_apply, semion_twistScalar_one]

/-- Semion quantum dimension `d_1 = 1` on `simpleObj semionAnyonSystem 1`. -/
theorem semion_quantumDim_one :
    let := anyonRigidCategory semionAnyonSystem
    let := anyonPivotalCategory semionAnyonSystem
    let := semionSphericalCategory
    (TauCeti.quantumDim (simpleObj semionAnyonSystem 1)).mat semionAnyonSystem.one
        (simpleIdx semionAnyonSystem semionAnyonSystem.one)
        (simpleIdx semionAnyonSystem semionAnyonSystem.one) = 1 := by
  dsimp only; rw [anyon_quantumDim_simpleObj_mat semionSphericalCategory,
    semionAnyonSystem_pivotal_semion, show semionAnyonSystem.dual 1 = 1 from rfl,
    show semionAnyonSystem.one = 0 from rfl, semionAnyonSystem_F_semion]; norm_num

private lemma phiC_def : phiC = (Real.goldenRatio : ℂ) := rfl
private lemma fibonacciF_def (a b c d e f : Bool) : fibonacciF a b c d e f =
    if AdmissibleSextuple fibonacciFusionRing a b c d e f then
      if a && b && c && d then
        match e, f with
        | false, false => phiC⁻¹ | false, true | true, false => sqrtPhiInvC
        | true, true => -phiC⁻¹
      else 1 else 0 := rfl
private lemma fibonacciRSym_def (a b c : Bool) : fibonacciRSym a b c = if a && b then
    if c then Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5)
    else Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) else 1 := rfl

private lemma fib_adm_iff (a b c : Bool) :
    fibonacciFusionRing.AdmissibleTriple a b c ↔
      ((a && b && !c) || (!a && !b && !c) || (a && !b && c) || (!a && b && c) ||
        (a && b && c)) = true := by
  rw [MultiplicityFreeFusionRing.admissibleTriple_iff]
  change CategoryTheory.ModularFusionRing.fibonacci.fusion a b c ≠ 0 ↔ _
  cases a <;> cases b <;> cases c <;> decide

private lemma fib_adm (a b c : Bool)
    (h : ((a && b && !c) || (!a && !b && !c) || (a && !b && c) || (!a && b && c) ||
      (a && b && c)) = true := by rfl) : fibonacciFusionRing.AdmissibleTriple a b c :=
  (fib_adm_iff a b c).mpr h

/-- Nonvanishing vacuum diagonal $6j$-entries for `fibonacciAnyonSystem`. -/
theorem fibonacci_hdiag (a : Bool) :
    fibonacciAnyonSystem.F (fibonacciAnyonSystem.dual a) a
      (fibonacciAnyonSystem.dual a) (fibonacciAnyonSystem.dual a)
      fibonacciAnyonSystem.one fibonacciAnyonSystem.one ≠ 0 :=
  vacuum_diag_ne_zero fibonacciAnyonSystem a

/-- Dual symmetry of vacuum diagonal $6j$-entries for `fibonacciAnyonSystem`. -/
theorem fibonacci_hsymm_diag (a : Bool) :
    fibonacciAnyonSystem.F a (fibonacciAnyonSystem.dual a) a a
      fibonacciAnyonSystem.one fibonacciAnyonSystem.one =
      fibonacciAnyonSystem.F (fibonacciAnyonSystem.dual a) a (fibonacciAnyonSystem.dual a)
        (fibonacciAnyonSystem.dual a) fibonacciAnyonSystem.one fibonacciAnyonSystem.one := by
  rw [show fibonacciAnyonSystem.dual a = a from fibonacciFusionRing_dual a]

private noncomputable def fibZeta10 : ℂ := Complex.exp (Real.pi * Complex.I / 5)

private lemma phiC_inv_eq_fibZeta10 : phiC⁻¹ = fibZeta10 ^ 2 - fibZeta10 ^ 3 := by
  have hz : fibZeta10 = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [fibZeta10]; congr 1; push_cast; ring
  have hp5 : fibZeta10 ^ 5 = -1 := by
    rw [fibZeta10, ← Complex.exp_nat_mul,
      show (5 : ℕ) * (Real.pi * Complex.I / 5) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hcyc : fibZeta10 ^ 4 - fibZeta10 ^ 3 + fibZeta10 ^ 2 - fibZeta10 + 1 = 0 := by
    refine (mul_eq_zero.mp (by linear_combination hp5 :
      (fibZeta10 + 1) * _ = 0)).resolve_left fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    rw [hz, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.zero_re,
      Real.cos_pi_div_five] at hre
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hinv : fibZeta10⁻¹ = -(fibZeta10 ^ 4) :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hp5)
  have hsum : fibZeta10 + fibZeta10⁻¹ = phiC := by
    rw [hz, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, phiC_def]; apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_five,
        Complex.ofReal_re]; dsimp only [Real.goldenRatio]; ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im]
      ring
  linear_combination phiC_inv_eq - hsum + hinv - hcyc

/-- Vacuum twist scalar `θ_1 = 1` for `fibonacciAnyonSystem`. -/
@[simp]
theorem fibonacci_twistScalar_one : twistScalar fibonacciAnyonSystem false = 1 := by
  simp only [twistScalar, Fintype.sum_bool]
  change (1 : ℂ) * (fibonacciF false false false false false true * fibonacciRSym false false true *
      fibonacciF false false false false true false +
      fibonacciF false false false false false false * fibonacciRSym false false false *
      fibonacciF false false false false false false) *
    (fibonacciF false false false false false false)⁻¹ = 1
  simp only [fibonacciF_def, fibonacciRSym_def, admissibleSextuple_iff, fib_adm false false false,
    mt (fib_adm_iff false false true).mp (by decide), Bool.false_and, Bool.false_eq_true,
    and_false, false_and, and_self, ↓reduceIte, mul_one, zero_mul, zero_add, inv_one]

/-- Fibonacci topological spin `θ_τ = e^{4πi/5}` (`twistScalar fibonacciAnyonSystem true`). -/
@[simp]
theorem fibonacci_twistScalar_tau :
    twistScalar fibonacciAnyonSystem true = Complex.exp (4 * Real.pi * Complex.I / 5) := by
  simp only [twistScalar, Fintype.sum_bool]
  change (1 : ℂ) * (fibonacciF true true true true false true * fibonacciRSym true true true *
      fibonacciF true true true true true false + fibonacciF true true true true false false *
      fibonacciRSym true true false * fibonacciF true true true true false false) *
    (fibonacciF true true true true false false)⁻¹ = Complex.exp (4 * Real.pi * Complex.I / 5)
  have hRf : fibonacciRSym true true false = -fibZeta10 := by
    change Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) = -fibZeta10
    rw [show -(4 : ℂ) * Real.pi * Complex.I / 5 = (Real.pi * Complex.I / 5) - Real.pi * Complex.I
        by ring, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    dsimp only [fibZeta10]; norm_num
  have hRt : fibonacciRSym true true true = fibZeta10 ^ 3 := by
    change Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5) = fibZeta10 ^ 3
    rw [fibZeta10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hExp4 : Complex.exp (4 * Real.pi * Complex.I / 5) = fibZeta10 ^ 4 := by
    rw [fibZeta10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hphi : phiC ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  simp only [fibonacciF_def, admissibleSextuple_iff, fib_adm true true false,
    fib_adm false true true, fib_adm true true true, fib_adm true false true, Bool.and_self,
    and_self, ↓reduceIte, hRf, hRt, hExp4, one_mul]
  rw [show sqrtPhiInvC * fibZeta10 ^ 3 * sqrtPhiInvC = sqrtPhiInvC ^ 2 * fibZeta10 ^ 3 by ring,
    sqrtPhiInvC_sq, show (phiC⁻¹ * fibZeta10 ^ 3 + phiC⁻¹ * -fibZeta10 * phiC⁻¹) * (phiC⁻¹)⁻¹ =
      (phiC⁻¹ * (phiC⁻¹)⁻¹) * (fibZeta10 ^ 3 - fibZeta10 * phiC⁻¹) by ring,
    mul_inv_cancel₀ (inv_ne_zero hphi), one_mul, phiC_inv_eq_fibZeta10]; ring

/-- Duality invariance of `twistScalar` on `fibonacciAnyonSystem`. -/
theorem fibonacci_twist_dual (a : Bool) :
    twistScalar fibonacciAnyonSystem (fibonacciAnyonSystem.dual a) =
      twistScalar fibonacciAnyonSystem a := by
  rw [show fibonacciAnyonSystem.dual a = a from fibonacciFusionRing_dual a]

/-- Concrete `TauCeti.RibbonCategory` instance on `AnyonCat fibonacciAnyonSystem`. -/
theorem fibonacciRibbonCategory :
    let := anyonRigidCategory fibonacciAnyonSystem
    let := anyonBalancedCategory fibonacciAnyonSystem
    TauCeti.RibbonCategory (AnyonCat fibonacciAnyonSystem) :=
  anyonRibbonCategory fibonacciAnyonSystem fibonacci_twist_dual

/-- Concrete `TauCeti.SphericalCategory` instance on `AnyonCat fibonacciAnyonSystem`. -/
theorem fibonacciSphericalCategory :
    let := anyonRigidCategory fibonacciAnyonSystem
    let := anyonPivotalCategory fibonacciAnyonSystem
    TauCeti.SphericalCategory (AnyonCat fibonacciAnyonSystem) :=
  anyonSphericalCategory fibonacciAnyonSystem fibonacci_hsymm_diag

/-- Fibonacci balanced twist on `simpleObj fibonacciAnyonSystem true` equals `e^{4πi/5}`. -/
theorem fibonacci_balanced_twist_tau :
    let := anyonBalancedCategory fibonacciAnyonSystem
    (TauCeti.BalancedCategory.twist.hom.app (simpleObj fibonacciAnyonSystem true)).mat true
        (simpleIdx fibonacciAnyonSystem true) (simpleIdx fibonacciAnyonSystem true) =
      Complex.exp (4 * Real.pi * Complex.I / 5) := by
  dsimp only; rw [balanced_twist_simpleObj_mat_apply, fibonacci_twistScalar_tau]

/-- Fibonacci quantum dimension `d_τ = φ` (`phiC`) on `simpleObj fibonacciAnyonSystem true`. -/
theorem fibonacci_quantumDim_tau :
    let := anyonRigidCategory fibonacciAnyonSystem
    let := anyonPivotalCategory fibonacciAnyonSystem
    let := fibonacciSphericalCategory
    (TauCeti.quantumDim (simpleObj fibonacciAnyonSystem true)).mat fibonacciAnyonSystem.one
        (simpleIdx fibonacciAnyonSystem fibonacciAnyonSystem.one)
        (simpleIdx fibonacciAnyonSystem fibonacciAnyonSystem.one) = phiC := by
  dsimp only; rw [anyon_quantumDim_simpleObj_mat fibonacciSphericalCategory]
  change (1 : ℂ) * (fibonacciF true true true true false false)⁻¹ = phiC
  simp only [fibonacciF_def, admissibleSextuple_iff, fib_adm true true false,
    fib_adm false true true, fib_adm true false true, and_self, ↓reduceIte, Bool.and_self,
    one_mul, inv_inv]

section Pointed

variable (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Nonvanishing vacuum diagonal $6j$-entries for `pointedTrivialAnyonSystem G`. -/
theorem pointedTrivial_hdiag (a : G) :
    (pointedTrivialAnyonSystem G).F ((pointedTrivialAnyonSystem G).dual a) a
      ((pointedTrivialAnyonSystem G).dual a) ((pointedTrivialAnyonSystem G).dual a)
      (pointedTrivialAnyonSystem G).one (pointedTrivialAnyonSystem G).one ≠ 0 :=
  vacuum_diag_ne_zero (pointedTrivialAnyonSystem G) a

/-- Dual symmetry of vacuum diagonal $6j$-entries for `pointedTrivialAnyonSystem G`. -/
theorem pointedTrivial_hsymm_diag (a : G) :
    (pointedTrivialAnyonSystem G).F a ((pointedTrivialAnyonSystem G).dual a) a a
      (pointedTrivialAnyonSystem G).one (pointedTrivialAnyonSystem G).one =
      (pointedTrivialAnyonSystem G).F ((pointedTrivialAnyonSystem G).dual a) a
        ((pointedTrivialAnyonSystem G).dual a) ((pointedTrivialAnyonSystem G).dual a)
        (pointedTrivialAnyonSystem G).one (pointedTrivialAnyonSystem G).one := by
  simp [pointedTrivialAnyonSystem_F, admissibleSextuple_iff]

/-- Trivial topological spin `θ_g = 1` for sector `g : G` of `pointedTrivialAnyonSystem G`. -/
@[simp]
theorem pointedTrivial_twistScalar (g : G) :
    twistScalar (pointedTrivialAnyonSystem G) g = 1 := by
  simp only [twistScalar, pointedTrivialAnyonSystem_pivotal, pointedTrivialAnyonSystem_rSym,
    pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_dual, pointedFusionRing_one,
    one_mul, mul_one]
  rw [Finset.sum_eq_single (g + g)]
  · have hF1 : (pointedTrivialAnyonSystem G).F g g (-g) g (g + g) 0 = 1 := by simp
    have hF2 : (pointedTrivialAnyonSystem G).F g (-g) g g 0 0 = 1 := by simp
    have hmul := (pointedTrivialAnyonSystem G).sixJ.mul_fInv (a := g) (b := g) (c := -g) (d := g)
      (e := g + g) (e' := g + g) (by simp) (by simp) (by simp) (by simp)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single 0] at hmul
    · change (pointedTrivialAnyonSystem G).F g g (-g) g (g + g) 0 *
        (pointedTrivialAnyonSystem G).fInv g g (-g) g 0 (g + g) = 1 at hmul
      rw [hF1, one_mul] at hmul; rw [hmul, hF1, hF2]; norm_num
    · intro f _ hf
      exact mul_eq_zero_of_left ((pointedTrivialAnyonSystem G).sixJ.admissible_zero _ _ _ _ _ _
        fun hs ↦ hf (by simpa [pointedTrivialAnyonSystem_toFusionRing, admissibleSextuple_iff]
          using hs : 0 = f ∧ f = 0).2) _
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    have hnot : ¬ AdmissibleSextuple (pointedFusionRing G) g g (-g) g c 0 := fun hs ↦
      hc (pointedFusionRing_admissibleTriple_iff.mp (admissibleSextuple_iff.mp hs).1).symm
    rw [pointedTrivialAnyonSystem_F, pointedTrivialSixJ_F,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete `TauCeti.RibbonCategory` instance on `AnyonCat (pointedTrivialAnyonSystem G)`. -/
theorem pointedTrivialRibbonCategory :
    let := anyonRigidCategory (pointedTrivialAnyonSystem G)
    let := anyonBalancedCategory (pointedTrivialAnyonSystem G)
    TauCeti.RibbonCategory (AnyonCat (pointedTrivialAnyonSystem G)) :=
  anyonRibbonCategory (pointedTrivialAnyonSystem G) fun g ↦ by simp

/-- Concrete `TauCeti.SphericalCategory` instance on `AnyonCat (pointedTrivialAnyonSystem G)`. -/
theorem pointedTrivialSphericalCategory :
    let := anyonRigidCategory (pointedTrivialAnyonSystem G)
    let := anyonPivotalCategory (pointedTrivialAnyonSystem G)
    TauCeti.SphericalCategory (AnyonCat (pointedTrivialAnyonSystem G)) :=
  anyonSphericalCategory (pointedTrivialAnyonSystem G) (pointedTrivial_hsymm_diag G)

/-- Trivial balanced twist `θ_g = 1` on `simpleObj (pointedTrivialAnyonSystem G) g`. -/
theorem pointedTrivial_balanced_twist (g : G) :
    let := anyonBalancedCategory (pointedTrivialAnyonSystem G)
    (TauCeti.BalancedCategory.twist.hom.app (simpleObj (pointedTrivialAnyonSystem G) g)).mat g
      (simpleIdx (pointedTrivialAnyonSystem G) g) (simpleIdx (pointedTrivialAnyonSystem G) g) = 1 :=
  by dsimp only; rw [balanced_twist_simpleObj_mat_apply, pointedTrivial_twistScalar]

/-- Unit quantum dimension `d_g = 1` on `simpleObj (pointedTrivialAnyonSystem G) g`. -/
theorem pointedTrivial_quantumDim (g : G) :
    let := anyonRigidCategory (pointedTrivialAnyonSystem G)
    let := anyonPivotalCategory (pointedTrivialAnyonSystem G)
    let := pointedTrivialSphericalCategory G
    (TauCeti.quantumDim (simpleObj (pointedTrivialAnyonSystem G) g)).mat
      (pointedTrivialAnyonSystem G).one
      (simpleIdx (pointedTrivialAnyonSystem G) (pointedTrivialAnyonSystem G).one)
      (simpleIdx (pointedTrivialAnyonSystem G) (pointedTrivialAnyonSystem G).one) = 1 := by
  dsimp only
  rw [anyon_quantumDim_simpleObj_mat (pointedTrivialSphericalCategory G)]
  simp [pointedTrivialAnyonSystem_F, pointedTrivialAnyonSystem_pivotal, admissibleSextuple_iff]

end Pointed

end Examples

end

end Papers.arxiv_2212_00831
