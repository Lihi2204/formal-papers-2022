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

public import Papers.arxiv_2212_00831.AnyonRigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Monoidal Pivotal Structure and Left/Right Categorical Traces on `AnyonCat A`

This module constructs the monoidal natural isomorphism `anyonPivotalNatIso : 𝟭 ≅ (-)**` on
`AnyonCat A`, proves monoidality (`anyonPivotalNatIso_isMonoidal`), equips `AnyonCat A` with its
`TauCeti.PivotalCategory` structure `anyonPivotalCategory`, and computes explicit matrix formulas
for `TauCeti.rightTrace`, `TauCeti.leftTrace`, `TauCeti.rightDim`, and `TauCeti.leftDim`.

## Main declarations

* `Papers.arxiv_2212_00831.anyonPivotalNatIso` and
  `Papers.arxiv_2212_00831.anyonPivotalNatIso_isMonoidal`: monoidal natural isomorphism
  `𝟭 (AnyonCat A) ≅ TauCeti.doubleRightDualFunctor (AnyonCat A)` with sectorwise pivotal signs
  `A.pivotal c`.
* `Papers.arxiv_2212_00831.anyonPivotalCategory`: `TauCeti.PivotalCategory (AnyonCat A)` instance
  on `anyonRigidCategory A`.
* `Papers.arxiv_2212_00831.anyon_rightTrace_mat_apply`,
  `Papers.arxiv_2212_00831.anyon_leftTrace_mat_apply`,
  `Papers.arxiv_2212_00831.rightDim_simpleObj_mat`, and
  `Papers.arxiv_2212_00831.leftDim_simpleObj_mat`: explicit vacuum-sector trace and dimension
  formulas in terms of `A.pivotal` and the vacuum diagonal $6j$-entries.

## Source correspondence

* `source/anyon_systems.tex` (Subsection 2.1, lines 50–59, 473–490): `anyonPivotalNatIso`,
  `anyonPivotalNatIso_isMonoidal`, and `anyonPivotalCategory`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

universe u

section PivotalStructure

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Natural isomorphism `𝟭 (AnyonCat A) ≅ doubleRightDualFunctor (AnyonCat A)` with sectorwise
pivotal sign `A.pivotal c`. -/
def anyonPivotalNatIso (A : AnyonSystem I) :
    let := anyonRightRigidCategory A
    𝟭 (AnyonCat A) ≅ TauCeti.doubleRightDualFunctor (AnyonCat A) :=
  let := anyonRightRigidCategory A
  NatIso.ofComponents (fun X ↦ anyonDoubleDualObjIso X) fun {X Y} f ↦ by
    ext c q p
    dsimp only [Functor.id_obj, Functor.id_map, TauCeti.doubleRightDualFunctor_obj,
      TauCeti.doubleRightDualFunctor_map] at q p ⊢
    suffices h : ∀ (q : (anyonDualObj (anyonDualObj Y)).Idx c) (p : X.Idx c),
        ((anyonDoubleDualObjIso Y).hom.mat c * f.mat c) q p =
          ((fᘁᘁ).mat c * (anyonDoubleDualObjIso X).hom.mat c) q p from h q p
    intro q p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : (∑ x : Y.Idx c, (anyonDoubleDualObjIso Y).hom.mat c q x * f.mat c x p) =
        A.pivotal c * f.mat c (idxCast Y (A.dual_dual c) q) p := by
      rw [Finset.sum_eq_single (idxCast Y (A.dual_dual c) q)]
      · rw [anyonDoubleDualObjIso_hom_mat_apply]
        have hq : A.dual_dual c ▸ q = idxCast Y (A.dual_dual c) q := rfl
        rw [hq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro x _ hx
        rw [anyonDoubleDualObjIso_hom_mat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx,
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : (∑ y : (anyonDualObj (anyonDualObj X)).Idx c,
        (fᘁᘁ).mat c q y * (anyonDoubleDualObjIso X).hom.mat c y p) =
        f.mat (A.dual (A.dual c)) q ((idxCast X (A.dual_dual c)).symm p) * A.pivotal c := by
      rw [Finset.sum_eq_single ((idxCast X (A.dual_dual c)).symm p)]
      · rw [anyon_rightAdjointMate_mat_apply, anyon_rightAdjointMate_mat_apply,
          anyonDoubleDualObjIso_hom_mat_apply]
        have hp : A.dual_dual c ▸ (idxCast X (A.dual_dual c)).symm p = p :=
          (idxCast X (A.dual_dual c)).apply_symm_apply p
        rw [hp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro y _ hy
        have hne : A.dual_dual c ▸ y ≠ p := fun h ↦
          hy ((idxCast X (A.dual_dual c)).eq_symm_apply.mpr h)
        rw [anyonDoubleDualObjIso_hom_mat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcast : ∀ {d : I} (hd : d = c) (q' : Y.Idx d),
        f.mat c (idxCast Y hd q') p = f.mat d q' ((idxCast X hd).symm p) := fun hd q' ↦ by
      subst hd; rfl
    change (∑ x : Y.Idx c, (anyonDoubleDualObjIso Y).hom.mat c q x * f.mat c x p) =
      ∑ y : (anyonDualObj (anyonDualObj X)).Idx c,
        (fᘁᘁ).mat c q y * (anyonDoubleDualObjIso X).hom.mat c y p
    rw [hlhs, hrhs, mul_comm, hcast (A.dual_dual c) q]

@[simp]
theorem anyonPivotalNatIso_hom_app (A : AnyonSystem I) (X : AnyonCat A) :
    (anyonPivotalNatIso A).hom.app X = (anyonDoubleDualObjIso X).hom := (rfl)

@[simp]
theorem anyonPivotalNatIso_inv_app (A : AnyonSystem I) (X : AnyonCat A) :
    (anyonPivotalNatIso A).inv.app X = (anyonDoubleDualObjIso X).inv := (rfl)

private lemma anyon_coev_tensor_prefix_mat {A : AnyonSystem I}
    (X Y : AnyonCat A) {e a' a f b b' : I}
    (hea' : A.AdmissibleTriple e a' A.one) (haf : A.AdmissibleTriple a f e)
    (hbb' : A.AdmissibleTriple b b' f) (x : X.Idx a) (y : Y.Idx b)
    (y' : (anyonDualObj Y).Idx b') (x' : (anyonDualObj X).Idx a') :
    let := anyonRightRigidCategory A
    (η_ X Xᘁ ≫ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ) ▷ Xᘁ).mat A.one
      ⟨e, a', hea', ⟨a, f, haf, x, ⟨b, b', hbb', y, y'⟩⟩, x'⟩ (simpleIdx A A.one) =
      if f = A.one then
        if hL : A.dual a' = a then
          if hR : A.dual b' = b then
            if hL ▸ x' = x ∧ hR ▸ y' = y then 1 else 0
          else 0
        else 0
      else 0 := by
  dsimp only
  let := anyonRightRigidCategory A
  rw [comp_mat, whiskerRight_eq_anyonTensorHom,
    anyon_whiskerRight_mul_apply (X := X) (Z := X ⊗ (Y ⊗ Yᘁ)) (Y := Xᘁ)
      ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ) _ hea' ⟨a, f, haf, x, ⟨b, b', hbb', y, y'⟩⟩ x']
  by_cases hf : f = A.one
  · subst hf
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hea : e = a := (A.admissibleTriple_one_right.mp haf).symm
    subst e
    have hg : (((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ).mat a)
        ⟨a, A.one, haf, x, ⟨b, b', hbb', y, y'⟩⟩ = fun x₀ ↦
        (if hR : A.dual b' = b then if hR ▸ y' = y then 1 else 0 else 0) *
          (if x₀ = x then 1 else 0) := by
      funext x₀
      rw [comp_mat, rightUnitor_inv_eq, whiskerLeft_eq_anyonTensorHom,
        anyon_whiskerLeft_mul_apply (X := X) (Y := 𝟙_ (AnyonCat A)) (Z := Y ⊗ Yᘁ)
          (η_ Y Yᘁ) _ haf x ⟨b, b', hbb', y, y'⟩ x₀]
      let u₀ : (𝟙_ (AnyonCat A)).Idx A.one := simpleIdx A A.one
      rw [Finset.sum_eq_single u₀]
      · rw [anyonRightUnitor_inv_mat_simple, anyonRightRigid_coevaluation, anyonCoeval_mat_apply]
      · intro u _ hu
        exact absurd (Subsingleton.elim (α := (simpleObj A A.one).Idx A.one) u u₀) hu
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hg]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, mul_one, anyonRightRigid_coevaluation, anyonCoeval_mat_apply]
      split_ifs <;> simp_all
    · intro x₀ _ hx₀; simp [hx₀]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]
    refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
    rw [comp_mat, whiskerLeft_eq_anyonTensorHom,
      anyon_whiskerLeft_mul_apply (X := X) (Y := 𝟙_ (AnyonCat A)) (Z := Y ⊗ Yᘁ)
        (η_ Y Yᘁ) _ haf x ⟨b, b', hbb', y, y'⟩ x₀,
      Finset.sum_eq_zero fun u _ ↦ ?_, zero_mul]
    rcases u with ⟨⟨huf⟩⟩
    exact absurd huf hf

private lemma anyon_rightDualTensorIso_hom_mat_apply {A : AnyonSystem I}
    (X Y : AnyonCat A) (d : I)
    (r : TensorIdx A (anyonDualObj Y) (anyonDualObj X) d)
    (q : TensorIdx A X Y (A.dual d)) :
    let := anyonRightRigidCategory A
    (rightDualTensorIso X Y).hom.mat d r q =
      if hL : A.dual r.right = q.left then
        if hR : A.dual r.left = q.right then
          if hL ▸ r.y = q.x ∧ hR ▸ r.x = q.y then
            A.fInv (A.dual d) r.left r.right A.one d q.left *
              A.F q.left q.right r.left q.left (A.dual d) A.one
          else 0
        else 0
      else 0 := by
  dsimp only
  let := anyonRightRigidCategory A
  have hcoev := congrArg (fun g ↦ g.mat A.one ⟨A.dual d, d, by simp, q, r⟩ (simpleIdx A A.one))
    (TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom X Y)
  have hlhs : (η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom).mat A.one
      ⟨A.dual d, d, by simp, q, r⟩ (simpleIdx A A.one) =
        (rightDualTensorIso X Y).hom.mat d r q := by
    rw [comp_mat, whiskerLeft_eq_anyonTensorHom,
      anyon_whiskerLeft_mul_apply (X := X ⊗ Y) (Y := (X ⊗ Y)ᘁ) (Z := Yᘁ ⊗ Xᘁ)
        (rightDualTensorIso X Y).hom _ (by simp) q r (simpleIdx A A.one),
      anyonRightRigid_coevaluation]
    refine (Finset.sum_eq_single (q : ((X ⊗ Y)ᘁ : AnyonCat A).Idx d) (fun p _ hp ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · have h0 : (anyonCoeval (X ⊗ Y)).mat A.one ⟨A.dual d, d, by simp, q, p⟩
          (simpleIdx A A.one) = 0 := by
        rw [anyonCoeval_mat_apply]; simp [hp]
      rw [h0, mul_zero]
    · simp
  rw [hlhs] at hcoev
  change (rightDualTensorIso X Y).hom.mat d r q =
      (η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).mat A.one ⟨A.dual d, d, by simp, q, r⟩ (simpleIdx A A.one) at hcoev
  rw [hcoev]
  have htens : (η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) : 𝟙_ (AnyonCat A) ⟶ (X ⊗ Y) ⊗ (Yᘁ ⊗ Xᘁ)) =
      ((η_ X Xᘁ ≫ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ) ▷ Xᘁ) ≫
        (α_ X Y Yᘁ).inv ▷ Xᘁ) ≫ (α_ (X ⊗ Y) Yᘁ Xᘁ).hom := by
    rw [ExactPairing.tensor_coevaluation]; monoidal
  rw [htens]
  rcases q with ⟨a, b, habd, x, y⟩
  rcases r with ⟨b', a', hba'd, y', x'⟩
  have hdb'a' : A.AdmissibleTriple (A.dual d) b' (A.dual a') :=
    A.admissibleTriple_comm.mp (A.admissibleTriple_dual_rot.mp (A.admissibleTriple_comm.mp hba'd))
  let t₀ : TensorIdx A (anyonTensorObj (anyonTensorObj X Y) (Yᘁ : AnyonCat A))
      (Xᘁ : AnyonCat A) A.one :=
    ⟨A.dual a', a', by simp, ⟨A.dual d, b', hdb'a', ⟨a, b, habd, x, y⟩, y'⟩, x'⟩
  rw [comp_mat, associator_hom_eq]
  trans (anyonAssociatorHom (X ⊗ Y) Yᘁ Xᘁ).mat A.one ⟨A.dual d, d, by simp, ⟨a, b, habd, x, y⟩,
        ⟨b', a', hba'd, y', x'⟩⟩ t₀ *
      ((η_ X Xᘁ ≫ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ) ▷ Xᘁ) ≫ (α_ X Y Yᘁ).inv ▷ Xᘁ).mat A.one t₀
        (simpleIdx A A.one)
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    rcases t with ⟨ta, tb, htadm, ⟨tl, tr, htlr, txy, ty'⟩, tx'⟩
    simp only [anyonAssociatorHom_mat_apply]
    split_ifs with h1 h2 h3 h4
    · have hta : ta = A.dual a' := by
        have ht1 := A.admissibleTriple_one_out.mp htadm
        rw [h3] at ht1; exact A.dual_eq_iff.mp ht1.symm
      cases hta; cases h1; cases h2; cases h3
      dsimp only at h4
      rcases h4 with ⟨rfl, rfl, rfl⟩
      exact absurd rfl ht
    all_goals simp
  · simp only [anyonAssociatorHom_mat_apply, ↓reduceDIte, ↓reduceIte, and_self, t₀]
    have hda' : A.AdmissibleTriple (A.dual a') a' A.one := by simp
    rw [comp_mat, associator_inv_eq, whiskerRight_eq_anyonTensorHom,
      anyon_whiskerRight_mul_apply (X := anyonTensorObj X (anyonTensorObj Y Yᘁ))
        (Z := anyonTensorObj (anyonTensorObj X Y) Yᘁ) (Y := Xᘁ)
        (anyonAssociatorInv X Y Yᘁ) _ hda' ⟨A.dual d, b', hdb'a', ⟨a, b, habd, x, y⟩, y'⟩ x']
    have hs_zero : ∀ (s : TensorIdx A X (anyonTensorObj Y Yᘁ) (A.dual a'))
        (hbad : ¬(s.left = a ∧ s.right = A.one ∧ s.y.left = b ∧ s.y.right = b')),
        (anyonAssociatorInv X Y Yᘁ).mat (A.dual a')
          ⟨A.dual d, b', hdb'a', ⟨a, b, habd, x, y⟩, y'⟩ s *
          (η_ X Xᘁ ≫ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ) ▷ Xᘁ).mat A.one
            ⟨A.dual a', a', hda', s, x'⟩ (simpleIdx A A.one) = 0 := by
      rintro ⟨sa, sf, hsaf, sx, ⟨sb, sb', hsbb', sy, sy'⟩⟩ hbad
      rw [anyon_coev_tensor_prefix_mat X Y hda' hsaf hsbb' sx sy sy' x']
      simp only [anyonAssociatorInv_mat_apply]
      by_cases hsf : sf = A.one
      · subst hsf
        by_cases ha : sa = a
        · by_cases hb : sb = b
          · by_cases hb' : sb' = b'
            · exact absurd ⟨ha, rfl, hb, hb'⟩ hbad
            · simp [hb']
          · simp [hb]
        · simp [ha]
      · simp [hsf]
    by_cases hL : A.dual a' = a
    · by_cases hR : A.dual b' = b
      · have he1 : A.AdmissibleTriple a A.one (A.dual a') := by rw [hL]; simp
        have he2 : A.AdmissibleTriple b b' A.one := by rw [← hR]; simp
        let s₀ : TensorIdx A X (anyonTensorObj Y Yᘁ) (A.dual a') :=
          ⟨a, A.one, he1, x, ⟨b, b', he2, y, y'⟩⟩
        rw [Finset.sum_eq_single s₀]
        · rw [anyon_coev_tensor_prefix_mat X Y hda' he1 he2 x y y' x']
          simp only [s₀, anyonAssociatorInv_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
          split_ifs <;> simp_all
        · intro s _ hs
          by_cases hbad : s.left = a ∧ s.right = A.one ∧ s.y.left = b ∧ s.y.right = b'
          · rcases s with ⟨sa, sf, hsaf, sx, ⟨sb, sb', hsbb', sy, sy'⟩⟩
            rcases hbad with ⟨rfl, rfl, rfl, rfl⟩
            simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte]
            split_ifs with hxy
            · rcases hxy with ⟨rfl, rfl, rfl⟩
              exact absurd rfl hs
            · simp
          · exact hs_zero s hbad
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hL, hR, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun s _ ↦ hs_zero s fun ⟨_, hsf, hb, hb'⟩ ↦ hR (by
          have hadm : A.AdmissibleTriple b b' A.one := by rw [← hb, ← hb', ← hsf]; exact s.y.adm
          rw [A.admissibleTriple_one_out.mp hadm, A.dual_dual]), mul_zero]
    · simp only [hL, ↓reduceDIte]
      rw [Finset.sum_eq_zero fun s _ ↦ hs_zero s fun ⟨ha, hsf, _, _⟩ ↦ hL (by
        have hadm : A.AdmissibleTriple a A.one (A.dual a') := by rw [← ha, ← hsf]; exact s.adm
        exact (A.admissibleTriple_one_right.mp hadm).symm), mul_zero]

private lemma anyon_sixJ_pivotal_tensor_scalar {A : AnyonSystem I}
    {a b c : I} (hadm : A.AdmissibleTriple a b c) :
    A.pivotal c * A.pivotal a * A.pivotal b *
        A.fInv (A.dual c) a b A.one c (A.dual b) *
        A.F (A.dual b) (A.dual a) a (A.dual b) (A.dual c) A.one =
      A.fInv c (A.dual b) (A.dual a) A.one (A.dual c) a *
        A.F a b (A.dual b) a c A.one := by
  have hadm1 : A.AdmissibleTriple (A.dual c) a (A.dual b) :=
    A.admissibleTriple_comm.mp (A.admissibleTriple_dual_rot.mp (A.admissibleTriple_comm.mp hadm))
  have hadm2 : A.AdmissibleTriple c (A.dual b) a := A.admissibleTriple_frobenius_right.mp hadm
  have hadm3 : A.AdmissibleTriple (A.dual b) (A.dual a) (A.dual c) :=
    A.admissibleTriple_dual.mpr (A.admissibleTriple_comm.mp hadm)
  have hp1 := A.sixJ.pentagon (A.dual c) a b (A.dual b) (A.dual b) (A.dual b) A.one a A.one
  rw [show A.sixJ.F (A.dual c) a A.one (A.dual b) (A.dual b) a = 1 by
      simp [A.sixJ.triangle_right, hadm1], mul_one] at hp1
  have hrhs1 : (∑ h : I, A.F (A.dual c) a b A.one (A.dual b) h *
      A.F (A.dual c) h (A.dual b) (A.dual b) A.one a * A.F a b (A.dual b) a h A.one) =
      A.F (A.dual c) a b A.one (A.dual b) c *
        A.F (A.dual c) c (A.dual b) (A.dual b) A.one a * A.F a b (A.dual b) a c A.one :=
    Finset.sum_eq_single c (fun h _ hne ↦ by
      rw [show A.F (A.dual c) a b A.one (A.dual b) h = 0 from
        A.sixJ.admissible_zero _ _ _ _ _ _ fun hs ↦
          hne (by simpa using (admissibleSextuple_iff.mp hs).2.2.2), zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  change A.F (A.dual b) b (A.dual b) (A.dual b) A.one A.one = _ at hp1
  rw [hrhs1] at hp1
  have hDne : A.F (A.dual c) c (A.dual b) (A.dual b) A.one a ≠ 0 := fun hD0 ↦ by
    rw [hD0, mul_zero, zero_mul] at hp1; exact vacuum_diag_ne_zero A b hp1
  have hp2 := A.sixJ.pentagon (A.dual b) (A.dual a) c (A.dual b) (A.dual b)
    (A.dual c) A.one A.one a
  have hrhs2 : (∑ h : I, A.F (A.dual b) (A.dual a) c A.one (A.dual c) h *
      A.F (A.dual b) h (A.dual b) (A.dual b) A.one A.one *
      A.F (A.dual a) c (A.dual b) A.one h a) =
      A.F (A.dual b) (A.dual a) c A.one (A.dual c) b *
        A.F (A.dual b) b (A.dual b) (A.dual b) A.one A.one *
        A.F (A.dual a) c (A.dual b) A.one b a :=
    Finset.sum_eq_single b (fun h _ hne ↦ by
      rw [show A.F (A.dual b) (A.dual a) c A.one (A.dual c) h = 0 from
        A.sixJ.admissible_zero _ _ _ _ _ _ fun hs ↦
          hne (by simpa using (admissibleSextuple_iff.mp hs).2.2.2), zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  change A.F (A.dual c) c (A.dual b) (A.dual b) A.one a *
      A.F (A.dual b) (A.dual a) a (A.dual b) (A.dual c) A.one = _ at hp2
  rw [hrhs2, hp1] at hp2
  have hf1 : A.F (A.dual b) (A.dual a) a (A.dual b) (A.dual c) A.one =
      A.F (A.dual b) (A.dual a) c A.one (A.dual c) b * A.F (A.dual c) a b A.one (A.dual b) c *
        A.F a b (A.dual b) a c A.one * A.F (A.dual a) c (A.dual b) A.one b a := by
    apply mul_left_cancel₀ hDne; linear_combination hp2
  have hinv1 : A.F (A.dual c) a b A.one (A.dual b) c *
      A.fInv (A.dual c) a b A.one c (A.dual b) = 1 := by
    have hm := A.sixJ.mul_fInv (c := b) (d := A.one) hadm1 (by simp) hadm1 (by simp)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hm
    rw [← hm, Finset.sum_eq_single c (fun h _ hne ↦ mul_eq_zero_of_right _
      (A.sixJ.fInv_admissible_zero _ _ _ _ _ _ fun hs ↦
        hne (by simpa using (admissibleSextuple_iff.mp hs).2.2.2)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hinv2 : A.F c (A.dual b) (A.dual a) A.one a (A.dual c) *
      A.fInv c (A.dual b) (A.dual a) A.one (A.dual c) a = 1 := by
    have hm := A.sixJ.mul_fInv (c := A.dual a) (d := A.one) hadm2 (by simp) hadm2 (by simp)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hm
    rw [← hm, Finset.sum_eq_single (A.dual c) (fun h _ hne ↦ mul_eq_zero_of_right _
      (A.sixJ.fInv_admissible_zero _ _ _ _ _ _ fun hs ↦
        hne (by simpa using (admissibleSextuple_iff.mp hs).2.2.2)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hpc2 := A.pivotal_compat hadm3
  simp only [A.dual_dual, A.pivotal_dual] at hpc2
  set P := A.pivotal a * A.pivotal b * A.pivotal c
  have hP2 : P * P = 1 := by
    calc P * P = (A.pivotal a * A.pivotal a) * (A.pivotal b * A.pivotal b) *
          (A.pivotal c * A.pivotal c) := by dsimp [P]; ring
      _ = 1 := by simp [A.pivotal_mul_self]
  set α₃ := A.F (A.dual c) a b A.one (A.dual b) c
  set iα₃ := A.fInv (A.dual c) a b A.one c (A.dual b)
  set β₁ := A.F (A.dual b) (A.dual a) c A.one (A.dual c) b
  set β₂ := A.F (A.dual a) c (A.dual b) A.one b a
  set β₃ := A.F c (A.dual b) (A.dual a) A.one a (A.dual c)
  set iβ₃ := A.fInv c (A.dual b) (A.dual a) A.one (A.dual c) a
  have hPβ : P = β₁ * β₂ * β₃ := by linear_combination hpc2
  calc A.pivotal c * A.pivotal a * A.pivotal b * iα₃ *
        A.F (A.dual b) (A.dual a) a (A.dual b) (A.dual c) A.one
      = P * (α₃ * iα₃) * (β₁ * β₂ * A.F a b (A.dual b) a c A.one) := by rw [hf1]; ring
    _ = P * (β₁ * β₂ * (β₃ * iβ₃) * A.F a b (A.dual b) a c A.one) := by
        rw [hinv1, hinv2, mul_one, mul_one]
    _ = (P * P) * (iβ₃ * A.F a b (A.dual b) a c A.one) := by rw [hPβ]; ring
    _ = iβ₃ * A.F a b (A.dual b) a c A.one := by rw [hP2, one_mul]

private lemma dual_cast_eq_iff {A : AnyonSystem I} (X : AnyonCat A)
    {a a' : I} (h : A.dual a = a') (x : X.Idx a) (y : X.Idx (A.dual a')) :
    (h ▸ ((idxCast X (A.dual_dual a)).symm x : (anyonDualObj X).Idx (A.dual a)) :
        (anyonDualObj X).Idx a') = y ↔
      ((A.dual_eq_iff.mp h).symm ▸ y) = x := by
  subst h
  have hgen : ∀ {d : I} (hd : d = a) (y' : X.Idx d),
      (hd.symm ▸ x : X.Idx d) = y' ↔ (hd ▸ y' : X.Idx a) = x := by
    intro d hd y'; subst hd; exact eq_comm
  exact hgen (A.dual_dual a) y

/-- The pivotal natural isomorphism `anyonPivotalNatIso A` is monoidal. -/
theorem anyonPivotalNatIso_isMonoidal (A : AnyonSystem I) :
    let := anyonRightRigidCategory A
    NatTrans.IsMonoidal (anyonPivotalNatIso A).hom := by
  dsimp only
  let := anyonRightRigidCategory A
  refine ⟨?_, ?_⟩
  · rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
      TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
    let u : anyonDualObj (𝟙_ (AnyonCat A)) ≅ 𝟙_ (AnyonCat A) :=
      rightDualIso (RightRigidCategory.rightDual (𝟙_ (AnyonCat A))).exact exactPairingUnit
    let m : anyonDualObj (𝟙_ (AnyonCat A)) ⟶ anyonDualObj (anyonDualObj (𝟙_ (AnyonCat A))) :=
      @rightAdjointMate (AnyonCat A) _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ (AnyonCat A))) u.hom
    change (anyonDoubleDualObjIso (𝟙_ (AnyonCat A))).hom = u.inv ≫ m
    ext c s p
    by_cases hc : c = A.one
    · subst hc
      suffices h : ∀ (s : (anyonDualObj (anyonDualObj (𝟙_ (AnyonCat A)))).Idx A.one)
          (p : (𝟙_ (AnyonCat A)).Idx A.one),
          (anyonDoubleDualObjIso (𝟙_ (AnyonCat A))).hom.mat A.one s p =
            (u.inv ≫ m).mat A.one s p from h s p
      intro s p
      have hsub1 (x y : (𝟙_ (AnyonCat A)).Idx A.one) : x = y :=
        Subsingleton.elim (α := (simpleObj A A.one).Idx A.one) x y
      have hsub2 (x y : (anyonDualObj (𝟙_ (AnyonCat A))).Idx A.one) : x = y :=
        Subsingleton.elim (α := (simpleObj A A.one).Idx (A.dual A.one)) x y
      rw [anyonDoubleDualObjIso_hom_mat_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (hsub1 _ p) h, A.pivotal_one, comp_mat]
      let q₀ : (anyonDualObj (𝟙_ (AnyonCat A))).Idx A.one := ULift.up (PLift.up A.dual_one)
      have hid := congrArg (fun g ↦ g.mat A.one p p) u.inv_hom_id
      rw [comp_mat, id_mat, Matrix.one_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        Matrix.mul_apply, Finset.sum_eq_single q₀
          (fun q' _ hq' ↦ absurd (hsub2 q' q₀) hq')
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hid
      have hmate : m.mat A.one s q₀ = u.hom.mat A.one p q₀ := by
        change (@rightAdjointMate (AnyonCat A) _ _ _ _ (RightRigidCategory.rightDual _)
            (RightRigidCategory.rightDual (𝟙_ (AnyonCat A))) u.hom).mat A.one s q₀ = _
        rw [anyon_rightAdjointMate_mat_apply u.hom A.one s q₀]
        have hcast : ∀ {d : I} (hd : d = A.one) (q' : (𝟙_ (AnyonCat A)).Idx d)
            (s' : (anyonDualObj (𝟙_ (AnyonCat A))).Idx d),
            u.hom.mat d q' s' = u.hom.mat A.one p q₀ := fun hd q' s' ↦ by
          subst hd; rw [hsub1 q' p, hsub2 s' q₀]
        exact hcast A.dual_one q₀ s
      rw [Matrix.mul_apply, Finset.sum_eq_single q₀
        (fun q' _ hq' ↦ absurd (hsub2 q' q₀) hq')
        (fun h ↦ absurd (Finset.mem_univ _) h), hmate, hid]
    · rcases p with ⟨⟨rfl⟩⟩; exact absurd rfl hc
  · intro X Y
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
    dsimp only [Functor.id_obj, TauCeti.doubleRightDualFunctor_obj]
    let g := (anyonDoubleDualObjIso X).hom ⊗ₘ (anyonDoubleDualObjIso Y).hom
    let gInv := (anyonDoubleDualObjIso X).inv ⊗ₘ (anyonDoubleDualObjIso Y).inv
    have hgInv : g ≫ gInv = 𝟙 (X ⊗ Y) := by
      dsimp only [g, gInv]; rw [tensorHom_comp_tensorHom]; simp
    let i : anyonDualObj (anyonDualObj Y ⊗ anyonDualObj X) ≅
        anyonDualObj (anyonDualObj X) ⊗ anyonDualObj (anyonDualObj Y) :=
      rightDualTensorIso (Yᘁ : AnyonCat A) (Xᘁ : AnyonCat A)
    have hmain : i.hom ≫ gInv ≫ (anyonDoubleDualObjIso (X ⊗ Y)).hom =
        ((rightDualTensorIso X Y).hom)ᘁ := by
      ext c p q
      rcases p with ⟨a₁, b₁, hab₁, x₁, y₁⟩; rcases q with ⟨b', a', hba'c, y', x'⟩
      rw [comp_mat, comp_mat, anyon_rightAdjointMate_mat_apply,
        anyon_rightDualTensorIso_hom_mat_apply X Y (A.dual c) ⟨b', a', hba'c, y', x'⟩
          ⟨a₁, b₁, hab₁, x₁, y₁⟩]
      let p' : (X ⊗ Y).Idx c := ⟨a₁, b₁, A.dual_dual c ▸ hab₁, x₁, y₁⟩
      have hpc : idxCast (X ⊗ Y) (A.dual_dual c) ⟨a₁, b₁, hab₁, x₁, y₁⟩ = p' := by
        have hgen : ∀ {d : I} (hd : d = c) (adm : A.AdmissibleTriple a₁ b₁ d),
            (hd ▸ (⟨a₁, b₁, adm, x₁, y₁⟩ : TensorIdx A X Y d) : TensorIdx A X Y c) =
              ⟨a₁, b₁, hd ▸ adm, x₁, y₁⟩ := fun hd adm ↦ by subst hd; rfl
        exact hgen (A.dual_dual c) hab₁
      have hpc' : A.dual_dual c ▸ (⟨a₁, b₁, hab₁, x₁, y₁⟩ : TensorIdx A X Y _) = p' := hpc
      have hStep1 : ((anyonDoubleDualObjIso (X ⊗ Y)).hom.mat c * gInv.mat c * i.hom.mat c)
          ⟨a₁, b₁, hab₁, x₁, y₁⟩ ⟨b', a', hba'c, y', x'⟩ =
          A.pivotal c * (gInv.mat c * i.hom.mat c) p' ⟨b', a', hba'c, y', x'⟩ := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        trans (anyonDoubleDualObjIso (X ⊗ Y)).hom.mat c ⟨a₁, b₁, hab₁, x₁, y₁⟩ p' *
            (gInv.mat c * i.hom.mat c) p' ⟨b', a', hba'c, y', x'⟩
        · refine Finset.sum_eq_single p' ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
          intro t _ ht
          rw [anyonDoubleDualObjIso_hom_mat_apply, hpc',
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht, zero_mul]
        · rw [anyonDoubleDualObjIso_hom_mat_apply, hpc',
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      let r₀ : (anyonDualObj (anyonDualObj X) ⊗ anyonDualObj (anyonDualObj Y)).Idx c :=
        ⟨a₁, b₁, p'.adm, (idxCast X (A.dual_dual a₁)).symm x₁,
          (idxCast Y (A.dual_dual b₁)).symm y₁⟩
      have hStep2 : (gInv.mat c * i.hom.mat c) p' ⟨b', a', hba'c, y', x'⟩ =
          (A.pivotal a₁ * A.pivotal b₁) * i.hom.mat c r₀ ⟨b', a', hba'c, y', x'⟩ := by
        rw [Matrix.mul_apply]
        trans gInv.mat c p' r₀ * i.hom.mat c r₀ ⟨b', a', hba'c, y', x'⟩
        · refine Finset.sum_eq_single r₀ (fun ⟨ra, rb, radm, rx, ry⟩ _ hr ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          simp only [gInv, tensorHom_eq_anyonTensorHom, anyonTensorHom_mat_apply,
            anyonDoubleDualObjIso_inv_mat_apply, p']
          split_ifs with h1 h2 h3 h4
          · subst h1 h2
            cases ((idxCast X (A.dual_dual ra)).eq_symm_apply.mpr h3)
            cases ((idxCast Y (A.dual_dual rb)).eq_symm_apply.mpr h4)
            exact absurd rfl hr
          all_goals simp
        · simp only [gInv, tensorHom_eq_anyonTensorHom, anyonTensorHom_mat_apply, ↓reduceDIte,
            anyonDoubleDualObjIso_inv_mat_apply, r₀, p']
          have hx₁ : A.dual_dual a₁ ▸ (idxCast X (A.dual_dual a₁)).symm x₁ = x₁ :=
            (idxCast X (A.dual_dual a₁)).apply_symm_apply x₁
          have hy₁ : A.dual_dual b₁ ▸ (idxCast Y (A.dual_dual b₁)).symm y₁ = y₁ :=
            (idxCast Y (A.dual_dual b₁)).apply_symm_apply y₁
          rw [hx₁, hy₁, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hStep1, hStep2]
      simp only [i, anyon_rightDualTensorIso_hom_mat_apply (Yᘁ : AnyonCat A)
        (Xᘁ : AnyonCat A) c r₀ ⟨b', a', hba'c, y', x'⟩, r₀]
      by_cases hL : A.dual a' = a₁
      · by_cases hR : A.dual b' = b₁
        · have hL' : A.dual b₁ = b' := A.dual_eq_iff.mpr hR.symm
          have hR' : A.dual a₁ = a' := A.dual_eq_iff.mpr hL.symm
          simp only [hL, hR, hL', hR', ↓reduceDIte]
          have hxy : (hL' ▸ ((idxCast Y (A.dual_dual b₁)).symm y₁ :
              (anyonDualObj Y).Idx (A.dual b₁)) = y' ∧
              hR' ▸ ((idxCast X (A.dual_dual a₁)).symm x₁ :
              (anyonDualObj X).Idx (A.dual a₁)) = x') ↔
              (hL ▸ x' = x₁ ∧ hR ▸ y' = y₁) := by
            rw [dual_cast_eq_iff Y hL' y₁ y', dual_cast_eq_iff X hR' x₁ x', and_comm]
          by_cases hcond : hL ▸ x' = x₁ ∧ hR ▸ y' = y₁
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd (hxy.mpr hcond) hn,
              hL'.symm, hR'.symm, A.dual_dual c]
            linear_combination anyon_sixJ_pivotal_tensor_scalar p'.adm
          · simp [hcond, show ¬ _ from fun hh ↦ hcond (hxy.mp hh)]
        · simp [hR, show A.dual b₁ ≠ b' from fun h ↦ hR (A.dual_eq_iff.mp h).symm]
      · simp [hL, show A.dual a₁ ≠ a' from fun h ↦ hL (A.dual_eq_iff.mp h).symm]
    change (anyonDoubleDualObjIso (X ⊗ Y)).hom = g ≫ i.inv ≫ ((rightDualTensorIso X Y).hom)ᘁ
    calc (anyonDoubleDualObjIso (X ⊗ Y)).hom
        = (g ≫ gInv) ≫ (anyonDoubleDualObjIso (X ⊗ Y)).hom := by rw [hgInv, Category.id_comp]
      _ = g ≫ i.inv ≫ (i.hom ≫ gInv ≫ (anyonDoubleDualObjIso (X ⊗ Y)).hom) := by
          simp only [Iso.inv_hom_id_assoc, Category.assoc]
      _ = g ≫ i.inv ≫ ((rightDualTensorIso X Y).hom)ᘁ := by rw [hmain]

/-- Monoidal pivotal category structure on `AnyonCat A` built from `anyonPivotalNatIso`. -/
@[instance_reducible]
def anyonPivotalCategory (A : AnyonSystem I) :
    @TauCeti.PivotalCategory (AnyonCat A) _ _ (anyonRigidCategory A) :=
  let := anyonRightRigidCategory A
  have : NatTrans.IsMonoidal (anyonPivotalNatIso A).hom :=
    anyonPivotalNatIso_isMonoidal A
  TauCeti.pivotalCategoryOfRightRigid (anyonPivotalNatIso A)

/-- Component of the pivotal isomorphism in `anyonPivotalCategory` is `anyonDoubleDualObjIso X`. -/
@[simp]
theorem anyonPivotalCategory_pivotalIsoApp (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    TauCeti.pivotalIsoApp X = anyonDoubleDualObjIso X := by
  dsimp only
  let := anyonRightRigidCategory A
  have : NatTrans.IsMonoidal (anyonPivotalNatIso A).hom :=
    anyonPivotalNatIso_isMonoidal A
  exact (@TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid _ _ _ (anyonRightRigidCategory A)
    (anyonPivotalNatIso A) this X).trans (Iso.ext rfl)

/-- Matrix entry of `TauCeti.rightTrace f` on the vacuum sector `(1, 1)` equals
`∑ a, A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹ * ∑ x : X.Idx a, f.mat a x x`. -/
theorem anyon_rightTrace_mat_apply {A : AnyonSystem I} {X : AnyonCat A} (f : X ⟶ X) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    (TauCeti.rightTrace f).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
      ∑ a : I, A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹ *
        ∑ x : X.Idx a, f.mat a x x := by
  dsimp only
  let := anyonRigidCategory A
  let := anyonPivotalCategory A
  have htr : TauCeti.rightTrace f =
      (anyonCoeval X ≫ (f ≫ (anyonDoubleDualObjIso X).hom) ▷ anyonDualObj X) ≫
        anyonEval (anyonDualObj X) := by
    rw [TauCeti.rightTrace_eq_pivotalIsoApp, anyonPivotalCategory_pivotalIsoApp,
      ← comp_whiskerRight_assoc, anyonRigid_rightCoevaluation, anyonRigid_rightEvaluation,
      Category.assoc]; rfl
  rw [htr, comp_mat, comp_mat, whiskerRight_eq_anyonTensorHom, Matrix.mul_apply]
  change (∑ t : TensorIdx A (anyonDualObj (anyonDualObj X)) (anyonDualObj X) A.one,
      (anyonEval (anyonDualObj X)).mat A.one (simpleIdx A A.one) t *
      ((anyonTensorHom (f ≫ (anyonDoubleDualObjIso X).hom) (𝟙 (anyonDualObj X))).mat A.one *
        (anyonCoeval X).mat A.one) t (simpleIdx A A.one)) = _
  rw [sum_tensorIdx]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (A.dual a)]
  · have hadm : A.AdmissibleTriple a (A.dual a) A.one := by simp
    simp only [hadm, ↓reduceDIte]
    rw [Finset.sum_comm]
    have hterm : ∀ y : (anyonDualObj X).Idx (A.dual a),
        (∑ x' : (anyonDualObj (anyonDualObj X)).Idx a,
          (anyonEval (anyonDualObj X)).mat A.one (simpleIdx A A.one) ⟨a, A.dual a, hadm, x', y⟩ *
          ((anyonTensorHom (f ≫ (anyonDoubleDualObjIso X).hom) (𝟙 (anyonDualObj X))).mat A.one *
            (anyonCoeval X).mat A.one) ⟨a, A.dual a, hadm, x', y⟩ (simpleIdx A A.one)) =
          A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹ *
            f.mat a (idxCast X (A.dual_dual a) y) (idxCast X (A.dual_dual a) y) := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp only [anyonEval_mat_apply, ↓reduceDIte, ↓reduceIte]
        rw [anyon_whiskerRight_mul_apply (f ≫ (anyonDoubleDualObjIso X).hom) _ hadm y y,
          Finset.sum_eq_single (idxCast X (A.dual_dual a) y)]
        · rw [show (anyonCoeval X).mat A.one
              ⟨a, A.dual a, hadm, idxCast X (A.dual_dual a) y, y⟩ (simpleIdx A A.one) = 1 by
              rw [anyonCoeval_mat_apply]; split_ifs with h1 h2
              · rfl
              · exact absurd rfl h2
              · exact absurd (A.dual_dual a) h1,
            mul_one, comp_mat, Matrix.mul_apply, Finset.sum_eq_single (idxCast X (A.dual_dual a) y)]
          · rw [anyonDoubleDualObjIso_hom_mat_apply]; split_ifs with h
            · ring
            · exact absurd rfl h
          · intro z _ hz; rw [anyonDoubleDualObjIso_hom_mat_apply]; split_ifs with h
            · exact absurd h.symm hz
            · exact zero_mul _
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          rw [show (anyonCoeval X).mat A.one ⟨a, A.dual a, hadm, z, y⟩ (simpleIdx A A.one) = 0 by
            rw [anyonCoeval_mat_apply]; split_ifs with h1 h2
            · exact absurd h2.symm hz
            all_goals rfl, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        simp only [anyonEval_mat_apply, ↓reduceDIte, hx'.symm, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1; exact (idxCast X (A.dual_dual a)).sum_comp (fun x ↦ f.mat a x x)
  · intro b _ hb
    rw [dite_eq_right_iff.mpr (fun hadm ↦ absurd (A.admissibleTriple_one_out.mp hadm) hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix entry of `TauCeti.leftTrace f` on the vacuum sector `(1, 1)` equals
`∑ a, A.pivotal a * (A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one)⁻¹ * ∑ x : X.Idx a,
f.mat a x x`. -/
theorem anyon_leftTrace_mat_apply {A : AnyonSystem I} {X : AnyonCat A} (f : X ⟶ X) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    (TauCeti.leftTrace f).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
      ∑ a : I, A.pivotal a * (A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one)⁻¹ *
        ∑ x : X.Idx a, f.mat a x x := by
  dsimp only
  let := anyonRigidCategory A
  let := anyonPivotalCategory A
  have htr : TauCeti.leftTrace f =
      (anyonCoeval (anyonDualObj X) ≫
        anyonDualObj X ◁ ((anyonDoubleDualObjIso X).inv ≫ f)) ≫ anyonEval X := by
    rw [TauCeti.leftTrace_eq_pivotalIsoApp, anyonPivotalCategory_pivotalIsoApp,
      ← whiskerLeft_comp_assoc, anyonRigid_rightCoevaluation, anyonRigid_rightEvaluation,
      Category.assoc]; rfl
  rw [htr, comp_mat, comp_mat, whiskerLeft_eq_anyonTensorHom, Matrix.mul_apply]
  change (∑ t : TensorIdx A (anyonDualObj X) X A.one,
      (anyonEval X).mat A.one (simpleIdx A A.one) t *
      ((anyonTensorHom (𝟙 (anyonDualObj X)) ((anyonDoubleDualObjIso X).inv ≫ f)).mat A.one *
        (anyonCoeval (anyonDualObj X)).mat A.one) t (simpleIdx A A.one)) = _
  rw [sum_tensorIdx]
  let e : I ≃ I := ⟨A.dual, A.dual, A.dual_dual, A.dual_dual⟩
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (A.dual b)]
  · have hadm : A.AdmissibleTriple b (A.dual b) A.one := by simp
    simp only [hadm, ↓reduceDIte, e, Equiv.coe_fn_mk, A.pivotal_dual, A.dual_dual]
    have hcast : ∀ {d : I} (hd : d = b) (he : A.dual d = A.dual b) (y : X.Idx (A.dual d)),
        (hd ▸ y : (anyonDualObj X).Idx b) = (he ▸ y : X.Idx (A.dual b)) := fun hd _ _ ↦ by
      subst hd; rfl
    have hterm : ∀ x : (anyonDualObj X).Idx b,
        (∑ y : X.Idx (A.dual b),
          (anyonEval X).mat A.one (simpleIdx A A.one) ⟨b, A.dual b, hadm, x, y⟩ *
          ((anyonTensorHom (𝟙 (anyonDualObj X)) ((anyonDoubleDualObjIso X).inv ≫ f)).mat A.one *
            (anyonCoeval (anyonDualObj X)).mat A.one)
            ⟨b, A.dual b, hadm, x, y⟩ (simpleIdx A A.one)) =
          A.pivotal b * (A.F b (A.dual b) b b A.one A.one)⁻¹ * f.mat (A.dual b) x x := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [anyonEval_mat_apply, ↓reduceDIte, ↓reduceIte]
        rw [anyon_whiskerLeft_mul_apply ((anyonDoubleDualObjIso X).inv ≫ f) _ hadm x x,
          Finset.sum_eq_single ((idxCast X (A.dual_dual (A.dual b))).symm x)]
        · have hxx := (idxCast X (A.dual_dual (A.dual b))).apply_symm_apply x
          rw [show (anyonCoeval (anyonDualObj X)).mat A.one
              ⟨b, A.dual b, hadm, x, (idxCast X (A.dual_dual (A.dual b))).symm x⟩
              (simpleIdx A A.one) = 1 by
              rw [anyonCoeval_mat_apply]; split_ifs with h1 h2
              · rfl
              · exact absurd (by rw [hcast h1 (A.dual_dual (A.dual b))]; exact hxx) h2
              · exact absurd (A.dual_dual b) h1,
            mul_one, comp_mat, Matrix.mul_apply, Finset.sum_eq_single x]
          · rw [anyonDoubleDualObjIso_inv_mat_apply]; split_ifs with h
            · rw [A.pivotal_dual]; ring
            · exact absurd hxx h
          · intro z _ hz; rw [anyonDoubleDualObjIso_inv_mat_apply]; split_ifs with h
            · exact absurd (hxx.symm.trans h).symm hz
            · exact mul_zero _
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hy'
          rw [show (anyonCoeval (anyonDualObj X)).mat A.one ⟨b, A.dual b, hadm, x, y'⟩
              (simpleIdx A A.one) = 0 by
              rw [anyonCoeval_mat_apply]; split_ifs with h1 h2
              · rw [hcast h1 (A.dual_dual (A.dual b))] at h2
                exact absurd ((idxCast X (A.dual_dual (A.dual b))).eq_symm_apply.mpr h2) hy'
              all_goals rfl, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        simp only [anyonEval_mat_apply, ↓reduceDIte, hy, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.mul_sum]
  · intro c _ hc
    rw [dite_eq_right_iff.mpr (fun hadm ↦ absurd (A.admissibleTriple_one_out.mp hadm) hc)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right categorical dimension of a simple object `simpleObj A a`. -/
@[simp]
theorem rightDim_simpleObj_mat {A : AnyonSystem I} (a : I) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    (TauCeti.rightDim (simpleObj A a)).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
      A.pivotal a * (A.F a (A.dual a) a a A.one A.one)⁻¹ := by
  dsimp only
  let := anyonRigidCategory A
  let := anyonPivotalCategory A
  rw [← TauCeti.rightTrace_id, anyon_rightTrace_mat_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba; rw [Finset.sum_eq_zero fun ⟨⟨h⟩⟩ _ ↦ absurd h hba, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left categorical dimension of a simple object `simpleObj A a`. -/
@[simp]
theorem leftDim_simpleObj_mat {A : AnyonSystem I} (a : I) :
    let := anyonRigidCategory A
    let := anyonPivotalCategory A
    (TauCeti.leftDim (simpleObj A a)).mat A.one (simpleIdx A A.one) (simpleIdx A A.one) =
      A.pivotal a * (A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one)⁻¹ := by
  dsimp only
  let := anyonRigidCategory A
  let := anyonPivotalCategory A
  rw [← TauCeti.leftTrace_id, anyon_leftTrace_mat_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba; rw [Finset.sum_eq_zero fun ⟨⟨h⟩⟩ _ ↦ absurd h hba, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end PivotalStructure

end

end Papers.arxiv_2212_00831
