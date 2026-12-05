module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v1), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.Additivity
public import Papers.arxiv_2204_10982.CommonInfoMeasures
public import Papers.arxiv_2204_10982.CommonInfoStar

/-!
# Additivity of Common-Information Bivariate Decompositions

Formalizes the additivity of the Gács–Körner deterministic common-randomness decomposition
$I_\cap^\wedge$, the Griffith–Ho common-information decomposition $I_\cap^{\mathrm{GH}}$, and
Kolchinsky's common-information decomposition $I_\cap^*$ from
`arXiv:2204.10982v1`.

## Main declarations

- **Deterministic common randomness $I_\cap^\wedge$**: `sICapWedge_tripleProd`,
  `uIYCapWedge_tripleProd`, `uIZCapWedge_tripleProd`, `cICapWedge_tripleProd`,
  `isTripleAdditive_sICapWedge`, `isTripleAdditive_uIYCapWedge`,
  `isTripleAdditive_uIZCapWedge`, `isTripleAdditive_cICapWedge`.
- **Griffith–Ho common information $I_\cap^{\mathrm{GH}}$**: `sICapGH_tripleProd`,
  `uIYCapGH_tripleProd`, `uIZCapGH_tripleProd`, `cICapGH_tripleProd`,
  `isTripleAdditive_sICapGH`, `isTripleAdditive_uIYCapGH`,
  `isTripleAdditive_uIZCapGH`, `isTripleAdditive_cICapGH`.
- **Kolchinsky common information $I_\cap^*$**: `exists_commonGH_same_marginals_of_commonStar`,
  `sICapStar_tripleProd`, `uIYCapStar_tripleProd`, `uIZCapStar_tripleProd`,
  `cICapStar_tripleProd`, `isTripleAdditive_sICapStar`, `isTripleAdditive_uIYCapStar`,
  `isTripleAdditive_uIZCapStar`, `isTripleAdditive_cICapStar`.

## Source correspondence

- `CAD-PID.tex`.

## Formalization Notes

- In the subadditivity step for $I_\cap^*$, the Markov coupling `(S', Y', Z', Q')` constructed in
  the proof preserves the `(S, Y)` and `(S, Z)` marginals and satisfies
  `I(S; Q) ≤ SI_∩^GH(S'; Y', Z')` (`exists_commonGH_same_marginals_of_commonStar`), whereas its
  auxiliary presentation as deterministic functions of `(S, Y, Z)` need not exist when `P` has
  smaller support than `P'`. We prove subadditivity of `SI_∩^*` directly via marginalization and
  conditioning of stochastic channels while also formalizing the valid marginal-preserving
  Griffith–Ho coupling.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

universe u

private lemma csSup_add_csSup_le {A B : Set ℝ} {c : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ c) : sSup A + sSup B ≤ c := by
  rw [← le_sub_iff_add_le]
  refine csSup_le hA fun a ha ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact csSup_le hB fun b hb ↦ le_sub_iff_add_le'.2 (h a ha b hb)

private lemma exists_pos_of_prob_margYZ_pos {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {y : Y} {z : Z} (h : 0 < prob (margYZ P) (y, z)) :
    ∃ s : S, 0 < prob P (s, y, z) := by
  let _ := Fintype.ofFinite S
  rw [prob_margYZ] at h
  by_contra hall
  push Not at hall
  have h0 : ∑ s : S, prob P (s, y, z) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s) (prob_nonneg P _)
  linarith

private lemma prob_margYZ_pos_of_prob_pos {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {s : S} {y : Y} {z : Z} (h : 0 < prob P (s, y, z)) :
    0 < prob (margYZ P) (y, z) :=
  prob_map_pos_of_pos (f := fun x : S × Y × Z ↦ (x.2.1, x.2.2)) h

private lemma exists_pos_of_prob_margY_pos {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {y : Y} (h : 0 < prob (margY P) y) :
    ∃ (s : S) (z : Z), 0 < prob P (s, y, z) := by
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite Z
  rw [prob_margY] at h
  by_contra hall
  push Not at hall
  have h0 : ∑ s : S, ∑ z : Z, prob P (s, y, z) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun z _ ↦
      le_antisymm (hall s z) (prob_nonneg P _)
  linarith

private lemma prob_margY_pos_of_prob_pos {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {s : S} {y : Y} {z : Z} (h : 0 < prob P (s, y, z)) :
    0 < prob (margY P) y :=
  prob_map_pos_of_pos (f := fun x : S × Y × Z ↦ x.2.1) h

private lemma pid_tripleProd_of_sI {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    {sI₁ cI₁ uIY₁ uIZ₁ : PMF (S₁ × Y₁ × Z₁) → ℝ}
    {sI₂ cI₂ uIY₂ uIZ₂ : PMF (S₂ × Y₂ × Z₂) → ℝ}
    {sI cI uIY uIZ : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂)) → ℝ}
    (h₁ : IsBivariatePID S₁ Y₁ Z₁ sI₁ cI₁ uIY₁ uIZ₁)
    (h₂ : IsBivariatePID S₂ Y₂ Z₂ sI₂ cI₂ uIY₂ uIZ₂)
    (h₁₂ : IsBivariatePID (S₁ × S₂) (Y₁ × Y₂) (Z₁ × Z₂) sI cI uIY uIZ)
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    (hsI : sI (tripleProd P₁ P₂) = sI₁ P₁ + sI₂ P₂) :
    uIY (tripleProd P₁ P₂) = uIY₁ P₁ + uIY₂ P₂ ∧
      uIZ (tripleProd P₁ P₂) = uIZ₁ P₁ + uIZ₂ P₂ ∧
      cI (tripleProd P₁ P₂) = cI₁ P₁ + cI₂ P₂ := by
  obtain ⟨h₁a, h₁b, h₁c⟩ := (isBivariatePID_def _ _ _ _ _ _ _).1 h₁ P₁
  obtain ⟨h₂a, h₂b, h₂c⟩ := (isBivariatePID_def _ _ _ _ _ _ _).1 h₂ P₂
  obtain ⟨ha, hb, hc⟩ := (isBivariatePID_def _ _ _ _ _ _ _).1 h₁₂ (tripleProd P₁ P₂)
  have mY := miSY_tripleProd P₁ P₂
  have mZ := miSZ_tripleProd P₁ P₂
  have mYZ := miSYZ_tripleProd P₁ P₂
  exact ⟨by linarith, by linarith, by linarith⟩

section CommonWedgeAdditivity

section GacsKornerVariable

private def gkStepRel {S Y Z : Type*} (P : PMF (S × Y × Z)) (y y' : Y) : Prop :=
  ∃ z : Z, 0 < prob (margYZ P) (y, z) ∧ 0 < prob (margYZ P) (y', z)

private def GKQuot {S Y Z : Type*} (P : PMF (S × Y × Z)) : Type _ :=
  Quotient (Relation.EqvGen.setoid (gkStepRel P))

private instance instFintypeGKQuot {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) :
    Fintype (GKQuot P) := by
  classical
  let _ := Fintype.ofFinite Y
  exact @Quotient.fintype Y _ (Relation.EqvGen.setoid (gkStepRel P)) (Classical.decRel _)

private def GKFin {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) : Type :=
  Fin (Fintype.card (GKQuot P))

private instance instFintypeGKFin {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) :
    Fintype (GKFin P) := by
  dsimp only [GKFin]; infer_instance

private def gkMapY {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) (y : Y) : GKFin P :=
  Fintype.equivFin (GKQuot P) (Quotient.mk (Relation.EqvGen.setoid (gkStepRel P)) y)

private def gkMapZ {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) (z : Z) : GKFin P := by
  classical
  exact if h : ∃ y : Y, 0 < prob (margYZ P) (y, z) then
    gkMapY P (Classical.choose h)
  else
    gkMapY P P.support_nonempty.some.2.1

private lemma isCommonDeterministic_gkMap {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) : IsCommonDeterministic P (gkMapY P) (gkMapZ P) := by
  classical
  intro s y z hp
  have hyz : 0 < prob (margYZ P) (y, z) := prob_margYZ_pos_of_prob_pos hp
  have hex : ∃ y' : Y, 0 < prob (margYZ P) (y', z) := ⟨y, hyz⟩
  simp only [gkMapZ, hex, ↓reduceDIte, gkMapY]
  congr 1
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨z, hyz, Classical.choose_spec hex⟩)

private lemma eq_of_eqvGen_gkStepRel {S Y Z Q : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {f : Y → Q} {f' : Z → Q} (hdet : IsCommonDeterministic P f f')
    {y y' : Y} (heqv : Relation.EqvGen (gkStepRel P) y y') : f y = f y' := by
  induction heqv with
  | rel a b hab =>
    rcases hab with ⟨z, haz, hbz⟩
    obtain ⟨s, hs⟩ := exists_pos_of_prob_margYZ_pos haz
    obtain ⟨s', hs'⟩ := exists_pos_of_prob_margYZ_pos hbz
    exact (hdet s a z hs).trans (hdet s' b z hs').symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma gkMapY_eq_iff {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) (y y' : Y) :
    gkMapY P y = gkMapY P y' ↔ Relation.EqvGen (gkStepRel P) y y' := by
  dsimp only [gkMapY, GKFin]
  exact (Fintype.equivFin (GKQuot P)).injective.eq_iff.trans
    (Quotient.eq (r := Relation.EqvGen.setoid (gkStepRel P)))

private def gkRepY {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) (q : GKFin P) : Y :=
  Quotient.out ((Fintype.equivFin (GKQuot P)).symm q)

private lemma eqvGen_gkRepY {S Y Z : Type*} [Finite Y] (P : PMF (S × Y × Z)) (y : Y) :
    Relation.EqvGen (gkStepRel P) (gkRepY P (gkMapY P y)) y :=
  Quotient.exact ((Quotient.out_eq _).trans
    (Equiv.symm_apply_apply (Fintype.equivFin (GKQuot P)) _))

private lemma prob_margY_pos_iff_of_eqvGen {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} {y y' : Y} (heqv : Relation.EqvGen (gkStepRel P) y y') :
    0 < prob (margY P) y ↔ 0 < prob (margY P) y' := by
  induction heqv with
  | rel a b hab =>
    rcases hab with ⟨z, haz, hbz⟩
    obtain ⟨s, hs⟩ := exists_pos_of_prob_margYZ_pos haz
    obtain ⟨s', hs'⟩ := exists_pos_of_prob_margYZ_pos hbz
    exact ⟨fun _ ↦ prob_margY_pos_of_prob_pos hs', fun _ ↦ prob_margY_pos_of_prob_pos hs⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma sICapWedge_eq_mutualInfo_gkMapY {S Y Z : Type*}
    [Fintype S] [Finite Y] [Finite Z] (P : PMF (S × Y × Z)) :
    sICapWedge P = mutualInfo (P.map fun x : S × Y × Z ↦ (x.1, gkMapY P x.2.1)) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sICapWedge_set P⟩ ?_
    rintro _ ⟨Q, _, f, f', hdet, rfl⟩
    let h : GKFin P → Q := fun q ↦ f (gkRepY P q)
    have hf_eq : ∀ y : Y, f y = h (gkMapY P y) := fun y ↦
      (eq_of_eqvGen_gkStepRel hdet (eqvGen_gkRepY P y)).symm
    have hmap : P.map (fun x : S × Y × Z ↦ (x.1, f x.2.1)) =
        (P.map fun x : S × Y × Z ↦ (x.1, gkMapY P x.2.1)).map (Prod.map id h) := by
      rw [PMF.map_comp]
      congr 1; funext ⟨s, y, z⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, hf_eq y]
    rw [hmap]
    exact mutualInfo_map_le _ id h
  · exact le_csSup (bddAbove_sICapWedge P)
      ⟨GKFin P, inferInstance, gkMapY P, gkMapZ P, isCommonDeterministic_gkMap P, rfl⟩

end GacsKornerVariable

section TripleProdWedge

/-- Additivity of `SI_∩^∧` under independent products. -/
theorem sICapWedge_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Finite Z₁] [Fintype S₂] [Finite Y₂] [Finite Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sICapWedge (tripleProd P₁ P₂) = sICapWedge P₁ + sICapWedge P₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sICapWedge_set (tripleProd P₁ P₂)⟩ ?_
    rintro _ ⟨Q, _, f, f', hdet, rfl⟩
    let h : GKFin P₁ × GKFin P₂ → Q := fun ⟨q₁, q₂⟩ ↦ f (gkRepY P₁ q₁, gkRepY P₂ q₂)
    have hslice₁ : ∀ {y₂ : Y₂}, 0 < prob (margY P₂) y₂ →
        ∀ {y₁ y₁' : Y₁}, Relation.EqvGen (gkStepRel P₁) y₁ y₁' →
          f (y₁, y₂) = f (y₁', y₂) := by
      intro y₂ hy₂ y₁ y₁' heqv
      obtain ⟨s₂, z₂, hp₂⟩ := exists_pos_of_prob_margY_pos hy₂
      have hdet₁ : IsCommonDeterministic P₁ (fun y ↦ f (y, y₂)) (fun z ↦ f' (z, z₂)) :=
        fun s₁ y z hp₁ ↦ hdet (s₁, s₂) (y, y₂) (z, z₂) (by rw [prob_tripleProd]; positivity)
      exact eq_of_eqvGen_gkStepRel hdet₁ heqv
    have hslice₂ : ∀ {y₁ : Y₁}, 0 < prob (margY P₁) y₁ →
        ∀ {y₂ y₂' : Y₂}, Relation.EqvGen (gkStepRel P₂) y₂ y₂' →
          f (y₁, y₂) = f (y₁, y₂') := by
      intro y₁ hy₁ y₂ y₂' heqv
      obtain ⟨s₁, z₁, hp₁⟩ := exists_pos_of_prob_margY_pos hy₁
      have hdet₂ : IsCommonDeterministic P₂ (fun y ↦ f (y₁, y)) (fun z ↦ f' (z₁, z)) :=
        fun s₂ y z hp₂ ↦ hdet (s₁, s₂) (y₁, y) (z₁, z) (by rw [prob_tripleProd]; positivity)
      exact eq_of_eqvGen_gkStepRel hdet₂ heqv
    have hmap₁ : (tripleProd P₁ P₂).map (fun x ↦ (x.1, f x.2.1)) =
        (tripleProd P₁ P₂).map
          (fun x ↦ (x.1, h (gkMapY P₁ x.2.1.1, gkMapY P₂ x.2.1.2))) := by
      refine pmf_map_eq_of_eq_on_pos (tripleProd P₁ P₂)
        fun ⟨⟨s₁, s₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ hp ↦ ?_
      rw [prob_tripleProd] at hp
      have hp₁ : 0 < prob P₁ (s₁, y₁, z₁) :=
        pos_of_mul_pos_left hp (prob_nonneg P₂ (s₂, y₂, z₂))
      have hp₂ : 0 < prob P₂ (s₂, y₂, z₂) :=
        pos_of_mul_pos_right hp (prob_nonneg P₁ (s₁, y₁, z₁))
      have hy₁ : 0 < prob (margY P₁) y₁ := prob_margY_pos_of_prob_pos hp₁
      have hy₂ : 0 < prob (margY P₂) y₂ := prob_margY_pos_of_prob_pos hp₂
      have hrep₁ : 0 < prob (margY P₁) (gkRepY P₁ (gkMapY P₁ y₁)) :=
        (prob_margY_pos_iff_of_eqvGen (eqvGen_gkRepY P₁ y₁)).2 hy₁
      have e₁ := hslice₁ hy₂ (eqvGen_gkRepY P₁ y₁)
      have e₂ := hslice₂ hrep₁ (eqvGen_gkRepY P₂ y₂)
      exact congrArg ((s₁, s₂), ·) (e₁.symm.trans e₂.symm)
    have hmap₂ : (tripleProd P₁ P₂).map
          (fun x ↦ (x.1, h (gkMapY P₁ x.2.1.1, gkMapY P₂ x.2.1.2))) =
        (pairProd (P₁.map fun x ↦ (x.1, gkMapY P₁ x.2.1))
          (P₂.map fun x ↦ (x.1, gkMapY P₂ x.2.1))).map (Prod.map id h) := by
      rw [tripleProd_def, pairProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp,
        PMF.map_comp]
      rfl
    rw [hmap₁, hmap₂, sICapWedge_eq_mutualInfo_gkMapY P₁, sICapWedge_eq_mutualInfo_gkMapY P₂,
      ← mutualInfo_pairProd]
    exact mutualInfo_map_le _ id h
  · rw [sICapWedge_eq_mutualInfo_gkMapY P₁, sICapWedge_eq_mutualInfo_gkMapY P₂]
    have hdet : IsCommonDeterministic (tripleProd P₁ P₂)
        (Prod.map (gkMapY P₁) (gkMapY P₂)) (Prod.map (gkMapZ P₁) (gkMapZ P₂)) := by
      rintro ⟨s₁, s₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ hp
      rw [prob_tripleProd] at hp
      have hp₁ : 0 < prob P₁ (s₁, y₁, z₁) :=
        pos_of_mul_pos_left hp (prob_nonneg P₂ (s₂, y₂, z₂))
      have hp₂ : 0 < prob P₂ (s₂, y₂, z₂) :=
        pos_of_mul_pos_right hp (prob_nonneg P₁ (s₁, y₁, z₁))
      exact Prod.ext (isCommonDeterministic_gkMap P₁ s₁ y₁ z₁ hp₁)
        (isCommonDeterministic_gkMap P₂ s₂ y₂ z₂ hp₂)
    have hmap : (tripleProd P₁ P₂).map
          (fun x ↦ (x.1, Prod.map (gkMapY P₁) (gkMapY P₂) x.2.1)) =
        pairProd (P₁.map fun x ↦ (x.1, gkMapY P₁ x.2.1))
          (P₂.map fun x ↦ (x.1, gkMapY P₂ x.2.1)) := by
      rw [tripleProd_def, pairProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp]
      rfl
    refine le_csSup (bddAbove_sICapWedge (tripleProd P₁ P₂))
      ⟨GKFin P₁ × GKFin P₂, inferInstance, Prod.map (gkMapY P₁) (gkMapY P₂),
        Prod.map (gkMapZ P₁) (gkMapZ P₂), hdet, ?_⟩
    rw [hmap, mutualInfo_pairProd]

/-- Additivity of `UI_∩^∧(S; Y \ Z)` under independent products. -/
theorem uIYCapWedge_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Finite Z₁] [Fintype S₂] [Fintype Y₂] [Finite Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIYCapWedge (tripleProd P₁ P₂) = uIYCapWedge P₁ + uIYCapWedge P₂ := by
  let _ := Fintype.ofFinite Z₁; let _ := Fintype.ofFinite Z₂
  exact (pid_tripleProd_of_sI (isBivariatePID_capWedge _ _ _) (isBivariatePID_capWedge _ _ _)
    (isBivariatePID_capWedge _ _ _) (sICapWedge_tripleProd P₁ P₂)).1

/-- Additivity of `UI_∩^∧(S; Z \ Y)` under independent products. -/
theorem uIZCapWedge_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Finite Y₁] [Fintype Z₁] [Fintype S₂] [Finite Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIZCapWedge (tripleProd P₁ P₂) = uIZCapWedge P₁ + uIZCapWedge P₂ := by
  let _ := Fintype.ofFinite Y₁; let _ := Fintype.ofFinite Y₂
  exact (pid_tripleProd_of_sI (isBivariatePID_capWedge _ _ _) (isBivariatePID_capWedge _ _ _)
    (isBivariatePID_capWedge _ _ _) (sICapWedge_tripleProd P₁ P₂)).2.1

/-- Additivity of `CI_∩^∧(S; Y, Z)` under independent products. -/
theorem cICapWedge_tripleProd {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
    [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cICapWedge (tripleProd P₁ P₂) = cICapWedge P₁ + cICapWedge P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capWedge _ _ _) (isBivariatePID_capWedge _ _ _)
    (isBivariatePID_capWedge _ _ _) (sICapWedge_tripleProd P₁ P₂)).2.2

end TripleProdWedge

theorem isTripleAdditive_sICapWedge :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sICapWedge) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact sICapWedge_tripleProd P₁ P₂

theorem isTripleAdditive_uIYCapWedge :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYCapWedge) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIYCapWedge_tripleProd P₁ P₂

theorem isTripleAdditive_uIZCapWedge :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZCapWedge) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIZCapWedge_tripleProd P₁ P₂

theorem isTripleAdditive_cICapWedge :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cICapWedge) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact cICapWedge_tripleProd P₁ P₂

end CommonWedgeAdditivity

section ChainRuleSlicing

variable {S₁ S₂ Q : Type*} [Fintype S₁] [Fintype S₂] [Fintype Q]

private lemma mul_negMulLog_div {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    p * Real.negMulLog (a / p) = Real.negMulLog a + a * Real.log p := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · rw [Real.negMulLog, Real.negMulLog, Real.log_div hapos.ne' hp.ne']
    field_simp [hp.ne']
    ring

/-- Conditional distribution of `(S₂, Q)` given `S₁ = s₁` under `J : PMF ((S₁ × S₂) × Q)`
whose `S₁ × S₂` marginal is `p₁.prod p₂`. -/
private def condSndGivenFst (J : PMF ((S₁ × S₂) × Q)) (p₁ : PMF S₁) (p₂ : PMF S₂)
    (hfst : J.map Prod.fst = p₁.prod p₂) (s₁ : S₁) (hs₁ : 0 < prob p₁ s₁) :
    PMF (S₂ × Q) :=
  pmfOfReal (fun x : S₂ × Q ↦ prob J ((s₁, x.1), x.2) / prob p₁ s₁)
    (fun x ↦ div_nonneg (prob_nonneg J _) hs₁.le)
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_div]
      have hsum : ∑ s₂ : S₂, ∑ q : Q, prob J ((s₁, s₂), q) = prob p₁ s₁ := by
        calc ∑ s₂ : S₂, ∑ q : Q, prob J ((s₁, s₂), q)
            = ∑ s₂ : S₂, prob (J.map Prod.fst) (s₁, s₂) :=
                Finset.sum_congr rfl fun s₂ _ ↦ (prob_map_fst J (s₁, s₂)).symm
          _ = ∑ s₂ : S₂, prob p₁ s₁ * prob p₂ s₂ := by
                simp_rw [hfst, prob_prod]
          _ = prob p₁ s₁ := by rw [← Finset.mul_sum, sum_prob_eq_one, mul_one]
      rw [hsum, div_self hs₁.ne'])

private lemma prob_condSndGivenFst (J : PMF ((S₁ × S₂) × Q)) (p₁ : PMF S₁) (p₂ : PMF S₂)
    (hfst : J.map Prod.fst = p₁.prod p₂) (s₁ : S₁) (hs₁ : 0 < prob p₁ s₁)
    (s₂ : S₂) (q : Q) :
    prob (condSndGivenFst J p₁ p₂ hfst s₁ hs₁) (s₂, q) =
      prob J ((s₁, s₂), q) / prob p₁ s₁ :=
  prob_pmfOfReal _ _ _ (s₂, q)

private lemma mutualInfo_indep_fst_eq_add_sum_cond (J : PMF ((S₁ × S₂) × Q))
    (p₁ : PMF S₁) (p₂ : PMF S₂) (hfst : J.map Prod.fst = p₁.prod p₂) :
    mutualInfo J = mutualInfo (J.map fun x ↦ (x.1.1, x.2)) +
      ∑ s₁ : S₁, if hs₁ : 0 < prob p₁ s₁ then
        prob p₁ s₁ * mutualInfo (condSndGivenFst J p₁ p₂ hfst s₁ hs₁)
      else 0 := by
  set J₁ : PMF (S₁ × Q) := J.map fun x ↦ (x.1.1, x.2)
  have hJ₁_fst : J₁.map Prod.fst = p₁ := by
    have hmap : J₁.map Prod.fst = (J.map Prod.fst).map Prod.fst := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, hfst, prod_map_fst]
  have hJ₁_snd : J₁.map Prod.snd = J.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hprob_J₁ : ∀ s₁ q, prob J₁ (s₁, q) = ∑ s₂ : S₂, prob J ((s₁, s₂), q) := by
    classical
    intro s₁ q
    dsimp only [J₁]
    rw [prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp
  have hzero_J : ∀ s₁, prob p₁ s₁ = 0 → ∀ s₂ q, prob J ((s₁, s₂), q) = 0 := by
    intro s₁ hs₁0 s₂ q
    have hfst0 : prob (J.map Prod.fst) (s₁, s₂) = 0 := by
      rw [hfst, prob_prod, hs₁0, zero_mul]
    exact prob_eq_zero_of_map_fst_eq_zero hfst0 q
  have hterm : ∀ s₁ : S₁,
      (if hs₁ : 0 < prob p₁ s₁ then
        prob p₁ s₁ * mutualInfo (condSndGivenFst J p₁ p₂ hfst s₁ hs₁)
      else 0) =
      prob p₁ s₁ * entropy p₂ +
        (∑ q : Q, Real.negMulLog (prob J₁ (s₁, q))) -
        (∑ s₂ : S₂, ∑ q : Q, Real.negMulLog (prob J ((s₁, s₂), q))) := by
    intro s₁
    by_cases hs₁ : 0 < prob p₁ s₁
    · simp only [hs₁, ↓reduceDIte]
      set C := condSndGivenFst J p₁ p₂ hfst s₁ hs₁
      have hC_fst : C.map Prod.fst = p₂ := by
        refine pmf_ext_prob fun s₂ ↦ ?_
        rw [prob_map_fst]
        simp_rw [C, prob_condSndGivenFst, ← Finset.sum_div, ← prob_map_fst J (s₁, s₂),
          hfst, prob_prod, mul_div_cancel_left₀ _ hs₁.ne']
      have hC_snd : ∀ q, prob (C.map Prod.snd) q = prob J₁ (s₁, q) / prob p₁ s₁ := by
        intro q
        rw [prob_map_snd]
        simp_rw [C, prob_condSndGivenFst, ← Finset.sum_div, hprob_J₁]
      have hent_snd : prob p₁ s₁ * entropy (C.map Prod.snd) =
          (∑ q : Q, Real.negMulLog (prob J₁ (s₁, q))) +
            prob p₁ s₁ * Real.log (prob p₁ s₁) := by
        rw [entropy_def, Finset.mul_sum]
        simp_rw [hC_snd, mul_negMulLog_div (prob_nonneg J₁ _) hs₁, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← prob_map_fst J₁ s₁, hJ₁_fst]
      have hent_C : prob p₁ s₁ * entropy C =
          (∑ s₂ : S₂, ∑ q : Q, Real.negMulLog (prob J ((s₁, s₂), q))) +
            prob p₁ s₁ * Real.log (prob p₁ s₁) := by
        rw [entropy_def, Fintype.sum_prod_type, Finset.mul_sum]
        simp_rw [Finset.mul_sum, C, prob_condSndGivenFst,
          mul_negMulLog_div (prob_nonneg J _) hs₁, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← prob_map_fst J (s₁, _), hfst, prob_prod]
        rw [← Finset.mul_sum, sum_prob_eq_one, mul_one]
      rw [mutualInfo_def, hC_fst]
      linarith [hent_snd, hent_C]
    · simp only [hs₁, ↓reduceDIte]
      push Not at hs₁
      have hs₁0 : prob p₁ s₁ = 0 := le_antisymm hs₁ (prob_nonneg p₁ s₁)
      have hJ0 : ∀ s₂ q, prob J ((s₁, s₂), q) = 0 := hzero_J s₁ hs₁0
      have hJ₁0 : ∀ q, prob J₁ (s₁, q) = 0 := fun q ↦ by
        rw [hprob_J₁]; exact Finset.sum_eq_zero fun s₂ _ ↦ hJ0 s₂ q
      simp [hs₁0, hJ0, hJ₁0]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_prob_eq_one, one_mul]
  have hent_J₁ : ∑ x : S₁, ∑ q : Q, Real.negMulLog (prob J₁ (x, q)) = entropy J₁ := by
    rw [entropy_def, Fintype.sum_prod_type]
  have hent_J : ∑ x : S₁, ∑ s₂ : S₂, ∑ q : Q, Real.negMulLog (prob J ((x, s₂), q)) =
      entropy J := by
    rw [entropy_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hent_J₁, hent_J, mutualInfo_def J, mutualInfo_def J₁, hfst, entropy_prod,
    hJ₁_fst, hJ₁_snd]
  ring

end ChainRuleSlicing

section GriffithHoAdditivity

section CMIProjectionAndSlice

variable {S₁ S₂ Q W₁ W₂ : Type*}
  [Fintype S₁] [Fintype S₂] [Fintype Q] [Fintype W₁] [Fintype W₂]

private lemma prob_sum_s₂_and_swap_of_cmi_zero
    {T : PMF ((S₁ × S₂) × Q × (W₁ × W₂))} {M₁ : PMF (S₁ × W₁)} {M₂ : PMF (S₂ × W₂)}
    (hTM : T.map (fun x ↦ (x.1, x.2.2)) = pairProd M₁ M₂)
    (hcmi : condMutualInfo T = 0) :
    (∀ s₁ q w₁ w₂,
      (∑ s₂ : S₂, prob T ((s₁, s₂), q, (w₁, w₂))) * prob (M₁.map Prod.snd) w₁ =
        prob M₁ (s₁, w₁) * prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂))) ∧
    (∀ s₁ s₂ q w₁ w₂,
      prob T ((s₁, s₂), q, (w₁, w₂)) * prob (M₂.map Prod.snd) w₂ =
        prob M₂ (s₂, w₂) * ∑ s₂' : S₂, prob T ((s₁, s₂'), q, (w₁, w₂))) := by
  have hTW : T.map (fun x ↦ x.2.2) = (M₁.map Prod.snd).prod (M₂.map Prod.snd) := by
    have hm : T.map (fun x ↦ x.2.2) = (T.map fun x ↦ (x.1, x.2.2)).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hm, hTM, pairProd_map_snd]
  have hle_TM : ∀ s₁ s₂ q w₁ w₂,
      prob T ((s₁, s₂), q, (w₁, w₂)) ≤ prob M₁ (s₁, w₁) * prob M₂ (s₂, w₂) := by
    classical
    intro s₁ s₂ q w₁ w₂
    rw [← prob_pairProd, ← hTM, prob_map]
    simpa using Finset.single_le_sum
      (f := fun x : (S₁ × S₂) × Q × (W₁ × W₂) ↦
        if ((s₁, s₂), (w₁, w₂)) = (x.1, x.2.2) then prob T x else 0)
      (fun x _ ↦ by split_ifs <;> [exact prob_nonneg T x; exact le_rfl])
      (Finset.mem_univ ((s₁, s₂), q, (w₁, w₂)))
  have hle_QW : ∀ q w₁ w₂,
      prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) ≤
        prob (M₁.map Prod.snd) w₁ * prob (M₂.map Prod.snd) w₂ := by
    intro q w₁ w₂
    have hm : (T.map fun x ↦ (x.2.1, x.2.2)).map Prod.snd = T.map (fun x ↦ x.2.2) := by
      rw [PMF.map_comp]; rfl
    have h1 := prob_le_prob_map_snd (T.map fun x ↦ (x.2.1, x.2.2)) q (w₁, w₂)
    rw [hm, hTW, prob_prod] at h1
    exact h1
  have heq0 : ∀ s₁ s₂ q w₁ w₂,
      prob T ((s₁, s₂), q, (w₁, w₂)) *
        (prob (M₁.map Prod.snd) w₁ * prob (M₂.map Prod.snd) w₂) =
      prob M₁ (s₁, w₁) * prob M₂ (s₂, w₂) *
        prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) := by
    intro s₁ s₂ q w₁ w₂
    have h := (condMutualInfo_eq_zero_iff T).1 hcmi (s₁, s₂) q (w₁, w₂)
    rw [hTW, prob_prod, hTM, prob_pairProd] at h
    exact h
  have hfact₁ : ∀ s₁ q w₁ w₂,
      (∑ s₂ : S₂, prob T ((s₁, s₂), q, (w₁, w₂))) * prob (M₁.map Prod.snd) w₁ =
        prob M₁ (s₁, w₁) * prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) := by
    intro s₁ q w₁ w₂
    by_cases hw₂ : prob (M₂.map Prod.snd) w₂ = 0
    · have hM₂0 : ∀ s₂, prob M₂ (s₂, w₂) = 0 := prob_eq_zero_of_map_snd_eq_zero hw₂
      have hT0 : ∀ s₂, prob T ((s₁, s₂), q, (w₁, w₂)) = 0 := fun s₂ ↦
        le_antisymm ((hle_TM s₁ s₂ q w₁ w₂).trans_eq (by rw [hM₂0 s₂, mul_zero]))
          (prob_nonneg T _)
      have hQW0 : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) = 0 :=
        le_antisymm ((hle_QW q w₁ w₂).trans_eq (by rw [hw₂, mul_zero])) (prob_nonneg _ _)
      simp [hT0, hQW0]
    · refine mul_right_cancel₀ hw₂ ?_
      calc (∑ s₂ : S₂, prob T ((s₁, s₂), q, (w₁, w₂))) * prob (M₁.map Prod.snd) w₁ *
              prob (M₂.map Prod.snd) w₂
          = ∑ s₂ : S₂, prob T ((s₁, s₂), q, (w₁, w₂)) *
              (prob (M₁.map Prod.snd) w₁ * prob (M₂.map Prod.snd) w₂) := by
                rw [mul_assoc, Finset.sum_mul]
        _ = ∑ s₂ : S₂, prob M₁ (s₁, w₁) * prob M₂ (s₂, w₂) *
              prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) :=
                Finset.sum_congr rfl fun s₂ _ ↦ heq0 s₁ s₂ q w₁ w₂
        _ = prob M₁ (s₁, w₁) * (∑ s₂ : S₂, prob M₂ (s₂, w₂)) *
              prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = prob M₁ (s₁, w₁) * prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) *
              prob (M₂.map Prod.snd) w₂ := by
                rw [← prob_map_snd M₂ w₂]; ring
  refine ⟨hfact₁, fun s₁ s₂ q w₁ w₂ ↦ ?_⟩
  by_cases hw₁ : prob (M₁.map Prod.snd) w₁ = 0
  · have hM₁0 : prob M₁ (s₁, w₁) = 0 := prob_eq_zero_of_map_snd_eq_zero hw₁ s₁
    have hT0 : ∀ s₂', prob T ((s₁, s₂'), q, (w₁, w₂)) = 0 := fun s₂' ↦
      le_antisymm ((hle_TM s₁ s₂' q w₁ w₂).trans_eq (by rw [hM₁0, zero_mul]))
        (prob_nonneg T _)
    simp [hT0]
  · refine mul_right_cancel₀ hw₁ ?_
    calc prob T ((s₁, s₂), q, (w₁, w₂)) * prob (M₂.map Prod.snd) w₂ *
            prob (M₁.map Prod.snd) w₁
        = prob T ((s₁, s₂), q, (w₁, w₂)) *
            (prob (M₁.map Prod.snd) w₁ * prob (M₂.map Prod.snd) w₂) := by ring
      _ = prob M₂ (s₂, w₂) * (prob M₁ (s₁, w₁) *
            prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂))) := by
              rw [heq0]; ring
      _ = prob M₂ (s₂, w₂) * (∑ s₂' : S₂, prob T ((s₁, s₂'), q, (w₁, w₂))) *
            prob (M₁.map Prod.snd) w₁ := by
              rw [← hfact₁]; ring

private lemma condMutualInfo_proj₁_eq_zero
    {T : PMF ((S₁ × S₂) × Q × (W₁ × W₂))} {M₁ : PMF (S₁ × W₁)} {M₂ : PMF (S₂ × W₂)}
    (hTM : T.map (fun x ↦ (x.1, x.2.2)) = pairProd M₁ M₂)
    (hcmi : condMutualInfo T = 0) :
    condMutualInfo (T.map fun x ↦ (x.1.1, x.2.1, x.2.2.1)) = 0 := by
  classical
  have hfact₁ := (prob_sum_s₂_and_swap_of_cmi_zero hTM hcmi).1
  set T₁ : PMF (S₁ × Q × W₁) := T.map fun x ↦ (x.1.1, x.2.1, x.2.2.1)
  have hT₁_SW : T₁.map (fun x ↦ (x.1, x.2.2)) = M₁ := by
    have hm : T₁.map (fun x ↦ (x.1, x.2.2)) =
        (T.map fun x ↦ (x.1, x.2.2)).map (Prod.map Prod.fst Prod.fst) := by
      dsimp only [T₁]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hm, hTM, pairProd_def, PMF.map_comp]
    exact prod_map_fst M₁ M₂
  have hT₁_W : T₁.map (fun x ↦ x.2.2) = M₁.map Prod.snd :=
    (PMF.map_comp (fun x : S₁ × Q × W₁ ↦ (x.1, x.2.2)) T₁ Prod.snd).symm.trans
      (congrArg (PMF.map Prod.snd) hT₁_SW)
  have hprob_T₁ : ∀ s₁ q w₁,
      prob T₁ (s₁, q, w₁) = ∑ w₂ : W₂, ∑ s₂ : S₂, prob T ((s₁, s₂), q, (w₁, w₂)) := by
    intro s₁ q w₁
    dsimp only [T₁]
    rw [prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp [Finset.sum_comm (f := fun s₂ (w₂ : W₂) ↦ prob T ((s₁, s₂), q, (w₁, w₂)))]
  have hprob_QW₁ : ∀ q w₁,
      prob (T₁.map fun x ↦ (x.2.1, x.2.2)) (q, w₁) =
        ∑ w₂ : W₂, prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, (w₁, w₂)) := by
    intro q w₁
    have hm : T₁.map (fun x ↦ (x.2.1, x.2.2)) =
        (T.map fun x ↦ (x.2.1, x.2.2)).map (Prod.map id Prod.fst) := by
      dsimp only [T₁]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hm, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.map_apply, id_eq, Prod.mk.injEq, ite_and]
    simp
  rw [condMutualInfo_eq_zero_iff]
  intro s₁ q w₁
  rw [hT₁_W, hT₁_SW, hprob_T₁, hprob_QW₁, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w₂ _ ↦ hfact₁ s₁ q w₁ w₂

private lemma condMutualInfo_slice₂_eq_zero
    {T : PMF ((S₁ × S₂) × Q × (W₁ × W₂))} {M₁ : PMF (S₁ × W₁)} {M₂ : PMF (S₂ × W₂)}
    {T₂ : PMF (S₂ × Q × W₂)} {s₁ : S₁} {p : ℝ}
    (hTM : T.map (fun x ↦ (x.1, x.2.2)) = pairProd M₁ M₂)
    (hcmi : condMutualInfo T = 0)
    (hT₂_SW : T₂.map (fun x ↦ (x.1, x.2.2)) = M₂)
    (hprob_T₂ : ∀ s₂ q w₂,
      prob T₂ (s₂, q, w₂) = (∑ w₁ : W₁, prob T ((s₁, s₂), q, (w₁, w₂))) / p) :
    condMutualInfo T₂ = 0 := by
  classical
  have hswap := (prob_sum_s₂_and_swap_of_cmi_zero hTM hcmi).2
  have hT₂_W : T₂.map (fun x ↦ x.2.2) = M₂.map Prod.snd := by
    rw [← hT₂_SW, PMF.map_comp]; rfl
  have hprob_QW₂ : ∀ q w₂,
      prob (T₂.map fun x ↦ (x.2.1, x.2.2)) (q, w₂) =
        (∑ w₁ : W₁, ∑ s₂' : S₂, prob T ((s₁, s₂'), q, (w₁, w₂))) / p := by
    intro q w₂
    have hm : prob (T₂.map fun x ↦ (x.2.1, x.2.2)) (q, w₂) =
        ∑ s₂' : S₂, prob T₂ (s₂', q, w₂) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hm]
    simp_rw [hprob_T₂, ← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset S₂))]
  rw [condMutualInfo_eq_zero_iff]
  intro s₂ q w₂
  rw [hT₂_W, hT₂_SW, hprob_T₂, hprob_QW₂]
  have heq : (∑ w₁ : W₁, prob T ((s₁, s₂), q, (w₁, w₂)) * prob (M₂.map Prod.snd) w₂) =
      ∑ w₁ : W₁, prob M₂ (s₂, w₂) * ∑ s₂' : S₂, prob T ((s₁, s₂'), q, (w₁, w₂)) :=
    Finset.sum_congr rfl fun w₁ _ ↦ hswap s₁ s₂ q w₁ w₂
  rw [← Finset.sum_mul, ← Finset.mul_sum] at heq
  calc (∑ w₁ : W₁, prob T ((s₁, s₂), q, (w₁, w₂))) / p * prob (M₂.map Prod.snd) w₂
      = (∑ w₁ : W₁, prob T ((s₁, s₂), q, (w₁, w₂))) * prob (M₂.map Prod.snd) w₂ / p := by ring
    _ = prob M₂ (s₂, w₂) *
          ((∑ w₁ : W₁, ∑ s₂' : S₂, prob T ((s₁, s₂'), q, (w₁, w₂))) / p) := by
          rw [heq]; ring

end CMIProjectionAndSlice

section TripleProdGH

variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
  [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]

private def commonGHSliceSnd {Q : Type*} [Fintype Q]
    (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂))
    (R : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) × Q))
    (hR_ext : R.map (fun x ↦ (x.1, x.2.1, x.2.2.1)) = tripleProd P₁ P₂)
    (s₁ : S₁) (hs₁ : 0 < prob (margS P₁) s₁) :
    PMF (S₂ × Y₂ × Z₂ × Q) :=
  pmfOfReal
    (fun x : S₂ × Y₂ × Z₂ × Q ↦
      (∑ y₁ : Y₁, ∑ z₁ : Z₁, prob R ((s₁, x.1), (y₁, x.2.1), (z₁, x.2.2.1), x.2.2.2)) /
        prob (margS P₁) s₁)
    (fun x ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ prob_nonneg R _) hs₁.le)
    (by
      have hsum_q : ∀ s₂ y₁ y₂ z₁ z₂,
          ∑ q : Q, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) =
            prob P₁ (s₁, y₁, z₁) * prob P₂ (s₂, y₂, z₂) := by
        classical
        intro s₂ y₁ y₂ z₁ z₂
        rw [← prob_tripleProd, ← hR_ext, prob_map, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
        simp
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.sum_div]
      have htot : ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, ∑ q : Q,
          ∑ y₁ : Y₁, ∑ z₁ : Z₁, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) =
            prob (margS P₁) s₁ := by
        calc ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, ∑ q : Q,
              ∑ y₁ : Y₁, ∑ z₁ : Z₁, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q)
            = ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, ∑ y₁ : Y₁, ∑ z₁ : Z₁,
                ∑ q : Q, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
                  refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦
                    Finset.sum_congr rfl fun z₂ _ ↦ ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂,
                prob (margS P₁) s₁ * prob P₂ (s₂, y₂, z₂) := by
                  simp_rw [hsum_q, ← Finset.sum_mul, ← prob_margS]
          _ = prob (margS P₁) s₁ *
                ∑ s₂ : S₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, prob P₂ (s₂, y₂, z₂) := by
                  simp_rw [← Finset.mul_sum]
          _ = prob (margS P₁) s₁ := by
                have hp₂ := sum_prob_eq_one P₂
                rw [Fintype.sum_prod_type] at hp₂
                simp_rw [Fintype.sum_prod_type] at hp₂
                rw [hp₂, mul_one]
      rw [htot, div_self hs₁.ne'])

private lemma isCommonGH_sliceSnd {Q : Type*} [Fintype Q]
    {P₁ : PMF (S₁ × Y₁ × Z₁)} {P₂ : PMF (S₂ × Y₂ × Z₂)}
    {R : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) × Q)}
    (hR : IsCommonGH (tripleProd P₁ P₂) R) (s₁ : S₁) (hs₁ : 0 < prob (margS P₁) s₁) :
    IsCommonGH P₂ (commonGHSliceSnd P₁ P₂ R hR.1 s₁ hs₁) := by
  classical
  set R₂ := commonGHSliceSnd P₁ P₂ R hR.1 s₁ hs₁
  have hsum_q : ∀ s₂ y₁ y₂ z₁ z₂,
      ∑ q : Q, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) =
        prob P₁ (s₁, y₁, z₁) * prob P₂ (s₂, y₂, z₂) := by
    intro s₂ y₁ y₂ z₁ z₂
    rw [← prob_tripleProd, ← hR.1, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp
  have hR₂_ext : R₂.map (fun x ↦ (x.1, x.2.1, x.2.2.1)) = P₂ := by
    refine pmf_ext_prob fun ⟨s₂, y₂, z₂⟩ ↦ ?_
    have hmap_sum : prob (R₂.map fun x ↦ (x.1, x.2.1, x.2.2.1)) (s₂, y₂, z₂) =
        ∑ q : Q, prob R₂ (s₂, y₂, z₂, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hmap_sum]
    simp_rw [R₂, commonGHSliceSnd, prob_pmfOfReal, ← Finset.sum_div]
    have hq_comm : ∑ x : Q, ∑ y₁ : Y₁, ∑ z₁ : Z₁,
        prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), x) =
          prob (margS P₁) s₁ * prob P₂ (s₂, y₂, z₂) := by
      calc ∑ x : Q, ∑ y₁ : Y₁, ∑ z₁ : Z₁, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), x)
          = ∑ y₁ : Y₁, ∑ z₁ : Z₁, ∑ x : Q, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), x) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = prob (margS P₁) s₁ * prob P₂ (s₂, y₂, z₂) := by
              simp_rw [hsum_q, ← Finset.sum_mul, ← prob_margS]
    rw [hq_comm, mul_div_cancel_left₀ _ hs₁.ne']
  refine ⟨hR₂_ext, ?_, ?_⟩
  · have hTM : (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)).map (fun x ↦ (x.1, x.2.2)) =
        pairProd (margSY P₁) (margSY P₂) := by
      rw [PMF.map_comp, ← margSY_tripleProd, ← hR.1, margSY_def, PMF.map_comp]; rfl
    have hSW : (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.1)).map (fun x ↦ (x.1, x.2.2)) =
        margSY P₂ := by
      rw [PMF.map_comp, ← hR₂_ext, margSY_def, PMF.map_comp]; rfl
    refine condMutualInfo_slice₂_eq_zero (s₁ := s₁) (p := prob (margS P₁) s₁)
      hTM hR.2.1 hSW fun s₂ q y₂ ↦ ?_
    have hlhs : prob (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.1)) (s₂, q, y₂) =
        ∑ z₂ : Z₂, prob R₂ (s₂, y₂, z₂, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    have hrhs : ∀ y₁ : Y₁,
        prob (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)) ((s₁, s₂), q, (y₁, y₂)) =
          ∑ z₁ : Z₁, ∑ z₂ : Z₂, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
      intro y₁
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hlhs]
    simp_rw [R₂, commonGHSliceSnd, prob_pmfOfReal, ← Finset.sum_div, hrhs]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · have hTM : (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)).map (fun x ↦ (x.1, x.2.2)) =
        pairProd (margSZ P₁) (margSZ P₂) := by
      rw [PMF.map_comp, ← margSZ_tripleProd, ← hR.1, margSZ_def, PMF.map_comp]; rfl
    have hSW : (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)).map (fun x ↦ (x.1, x.2.2)) =
        margSZ P₂ := by
      rw [PMF.map_comp, ← hR₂_ext, margSZ_def, PMF.map_comp]; rfl
    refine condMutualInfo_slice₂_eq_zero (s₁ := s₁) (p := prob (margS P₁) s₁)
      hTM hR.2.2 hSW fun s₂ q z₂ ↦ ?_
    have hlhs : prob (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) (s₂, q, z₂) =
        ∑ y₂ : Y₂, prob R₂ (s₂, y₂, z₂, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    have hrhs : ∀ z₁ : Z₁,
        prob (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) ((s₁, s₂), q, (z₁, z₂)) =
          ∑ y₁ : Y₁, ∑ y₂ : Y₂, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
      intro z₁
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hlhs]
    simp_rw [R₂, commonGHSliceSnd, prob_pmfOfReal, ← Finset.sum_div, hrhs]
    congr 1
    calc ∑ y₂ : Y₂, ∑ y₁ : Y₁, ∑ z₁ : Z₁, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q)
        = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ z₁ : Z₁, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) :=
            Finset.sum_comm
      _ = ∑ z₁ : Z₁, ∑ y₁ : Y₁, ∑ y₂ : Y₂, prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
            simp_rw [Finset.sum_comm (f := fun (y₂ : Y₂) (z₁ : Z₁) ↦ _)]
            exact Finset.sum_comm

/-- Additivity of `SI_∩^GH` under independent products. -/
theorem sICapGH_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sICapGH (tripleProd P₁ P₂) = sICapGH P₁ + sICapGH P₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sICapGH_set (tripleProd P₁ P₂)⟩ ?_
    rintro _ ⟨Q, _, R, hR, rfl⟩
    let hR_ext := hR.1
    let R₁ : PMF (S₁ × Y₁ × Z₁ × Q) :=
      R.map fun x ↦ (x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2)
    have hR₁ : IsCommonGH P₁ R₁ := by
      refine ⟨?_, ?_, ?_⟩
      · have hm : R₁.map (fun x ↦ (x.1, x.2.1, x.2.2.1)) =
            tripleProjFst (R.map fun x ↦ (x.1, x.2.1, x.2.2.1)) := by
          dsimp only [R₁]; rw [tripleProjFst_def, PMF.map_comp, PMF.map_comp]; rfl
        rw [hm, hR_ext, tripleProjFst_tripleProd]
      · have hm : R₁.map (fun x ↦ (x.1, x.2.2.2, x.2.1)) =
            (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)).map
              (fun x ↦ (x.1.1, x.2.1, x.2.2.1)) := by
          dsimp only [R₁]; rw [PMF.map_comp, PMF.map_comp]; rfl
        have hTM : (R.map fun x ↦ (x.1, x.2.2.2, x.2.1)).map (fun x ↦ (x.1, x.2.2)) =
            pairProd (margSY P₁) (margSY P₂) := by
          rw [PMF.map_comp, ← margSY_tripleProd, ← hR_ext, margSY_def, PMF.map_comp]; rfl
        rw [hm]
        exact condMutualInfo_proj₁_eq_zero hTM hR.2.1
      · have hm : R₁.map (fun x ↦ (x.1, x.2.2.2, x.2.2.1)) =
            (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)).map
              (fun x ↦ (x.1.1, x.2.1, x.2.2.1)) := by
          dsimp only [R₁]; rw [PMF.map_comp, PMF.map_comp]; rfl
        have hTM : (R.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)).map (fun x ↦ (x.1, x.2.2)) =
            pairProd (margSZ P₁) (margSZ P₂) := by
          rw [PMF.map_comp, ← margSZ_tripleProd, ← hR_ext, margSZ_def, PMF.map_comp]; rfl
        rw [hm]
        exact condMutualInfo_proj₁_eq_zero hTM hR.2.2
    let J : PMF ((S₁ × S₂) × Q) := R.map fun x ↦ (x.1, x.2.2.2)
    have hJ_fst : J.map Prod.fst = (margS P₁).prod (margS P₂) := by
      have hm : J.map Prod.fst = margS (R.map fun x ↦ (x.1, x.2.1, x.2.2.1)) := by
        dsimp only [J]; rw [margS_def, PMF.map_comp, PMF.map_comp]; rfl
      rw [hm, hR_ext, margS_tripleProd]
    have hJ₁ : J.map (fun x ↦ (x.1.1, x.2)) = R₁.map (fun x ↦ (x.1, x.2.2.2)) := by
      dsimp only [J, R₁]; rw [PMF.map_comp, PMF.map_comp]; rfl
    have h1 : mutualInfo (J.map fun x ↦ (x.1.1, x.2)) ≤ sICapGH P₁ :=
      le_csSup (bddAbove_sICapGH P₁) ⟨Q, inferInstance, R₁, hR₁, congrArg mutualInfo hJ₁⟩
    have h2 : ∀ s₁ : S₁, (if hs₁ : 0 < prob (margS P₁) s₁ then
        prob (margS P₁) s₁ * mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁)
      else 0) ≤ prob (margS P₁) s₁ * sICapGH P₂ := by
      intro s₁
      by_cases hs₁ : 0 < prob (margS P₁) s₁
      · simp only [hs₁, ↓reduceDIte]
        have hslice_eq : condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁ =
            (commonGHSliceSnd P₁ P₂ R hR_ext s₁ hs₁).map (fun x ↦ (x.1, x.2.2.2)) := by
          classical
          refine pmf_ext_prob fun ⟨s₂, q⟩ ↦ ?_
          have hslice_rhs :
              prob ((commonGHSliceSnd P₁ P₂ R hR_ext s₁ hs₁).map fun x ↦ (x.1, x.2.2.2))
                (s₂, q) =
              ∑ y₂ : Y₂, ∑ z₂ : Z₂,
                prob (commonGHSliceSnd P₁ P₂ R hR_ext s₁ hs₁) (s₂, y₂, z₂, q) := by
            rw [prob_map, Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
            simp
          have hJ_expand : prob J ((s₁, s₂), q) =
              ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ z₁ : Z₁, ∑ z₂ : Z₂,
                prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
            dsimp only [J]
            rw [prob_map, Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
            simp
          rw [prob_condSndGivenFst, hslice_rhs]
          simp_rw [commonGHSliceSnd, prob_pmfOfReal, ← Finset.sum_div]
          rw [hJ_expand]
          congr 1
          symm
          calc ∑ y₂ : Y₂, ∑ z₂ : Z₂, ∑ y₁ : Y₁, ∑ z₁ : Z₁,
                prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q)
              = ∑ y₂ : Y₂, ∑ y₁ : Y₁, ∑ z₂ : Z₂, ∑ z₁ : Z₁,
                  prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂, ∑ z₁ : Z₁, ∑ z₂ : Z₂,
                  prob R ((s₁, s₂), (y₁, y₂), (z₁, z₂), q) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ ↦
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        have hle₂ : mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁) ≤
            sICapGH P₂ :=
          le_csSup (bddAbove_sICapGH P₂)
            ⟨Q, inferInstance, commonGHSliceSnd P₁ P₂ R hR_ext s₁ hs₁,
              isCommonGH_sliceSnd hR s₁ hs₁, congrArg mutualInfo hslice_eq⟩
        exact mul_le_mul_of_nonneg_left hle₂ hs₁.le
      · simp only [hs₁, ↓reduceDIte]
        exact mul_nonneg (prob_nonneg _ _) (sICapGH_nonneg P₂)
    rw [show mutualInfo (R.map fun x ↦ (x.1, x.2.2.2)) = mutualInfo J from rfl,
      mutualInfo_indep_fst_eq_add_sum_cond J (margS P₁) (margS P₂) hJ_fst]
    have hsum₂ : (∑ s₁ : S₁, if hs₁ : 0 < prob (margS P₁) s₁ then
        prob (margS P₁) s₁ * mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁)
      else 0) ≤ sICapGH P₂ := by
      refine (Finset.sum_le_sum fun s₁ _ ↦ h2 s₁).trans_eq ?_
      rw [← Finset.sum_mul, sum_prob_eq_one, one_mul]
    linarith
  · refine csSup_add_csSup_le ⟨0, zero_mem_sICapGH_set P₁⟩ ⟨0, zero_mem_sICapGH_set P₂⟩ ?_
    rintro _ ⟨Q₁, _, R₁, hR₁, rfl⟩ _ ⟨Q₂, _, R₂, hR₂, rfl⟩
    let R : PMF ((S₁ × S₂) × (Y₁ × Y₂) × (Z₁ × Z₂) × (Q₁ × Q₂)) :=
      (R₁.prod R₂).map fun x ↦
        ((x.1.1, x.2.1), (x.1.2.1, x.2.2.1), (x.1.2.2.1, x.2.2.2.1),
          (x.1.2.2.2, x.2.2.2.2))
    have hR : IsCommonGH (tripleProd P₁ P₂) R := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [R]
        rw [PMF.map_comp, tripleProd_def, ← hR₁.1, ← hR₂.1, ← prod_map_prod, PMF.map_comp]
        rfl
      · have hm : R.map (fun x ↦ (x.1, x.2.2.2, x.2.1)) =
            tripleProd (R₁.map fun x ↦ (x.1, x.2.2.2, x.2.1))
              (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.1)) := by
          dsimp only [R]
          rw [tripleProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
        rw [hm, ← cmiSYZ_def, cmiSYZ_tripleProd, cmiSYZ_def, cmiSYZ_def, hR₁.2.1, hR₂.2.1,
          add_zero]
      · have hm : R.map (fun x ↦ (x.1, x.2.2.2, x.2.2.1)) =
            tripleProd (R₁.map fun x ↦ (x.1, x.2.2.2, x.2.2.1))
              (R₂.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) := by
          dsimp only [R]
          rw [tripleProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
        rw [hm, ← cmiSYZ_def, cmiSYZ_tripleProd, cmiSYZ_def, cmiSYZ_def, hR₁.2.2, hR₂.2.2,
          add_zero]
    have hmap : R.map (fun x ↦ (x.1, x.2.2.2)) =
        pairProd (R₁.map fun x ↦ (x.1, x.2.2.2)) (R₂.map fun x ↦ (x.1, x.2.2.2)) := by
      dsimp only [R]
      rw [pairProd_def, ← prod_map_prod, PMF.map_comp, PMF.map_comp]; rfl
    refine le_csSup (bddAbove_sICapGH (tripleProd P₁ P₂))
      ⟨Q₁ × Q₂, inferInstance, R, hR, ?_⟩
    rw [hmap, mutualInfo_pairProd]

/-- Additivity of `UI_∩^GH(S; Y \ Z)` under independent products. -/
theorem uIYCapGH_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIYCapGH (tripleProd P₁ P₂) = uIYCapGH P₁ + uIYCapGH P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capGH _ _ _) (isBivariatePID_capGH _ _ _)
    (isBivariatePID_capGH _ _ _) (sICapGH_tripleProd P₁ P₂)).1

/-- Additivity of `UI_∩^GH(S; Z \ Y)` under independent products. -/
theorem uIZCapGH_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIZCapGH (tripleProd P₁ P₂) = uIZCapGH P₁ + uIZCapGH P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capGH _ _ _) (isBivariatePID_capGH _ _ _)
    (isBivariatePID_capGH _ _ _) (sICapGH_tripleProd P₁ P₂)).2.1

/-- Additivity of `CI_∩^GH(S; Y, Z)` under independent products. -/
theorem cICapGH_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cICapGH (tripleProd P₁ P₂) = cICapGH P₁ + cICapGH P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capGH _ _ _) (isBivariatePID_capGH _ _ _)
    (isBivariatePID_capGH _ _ _) (sICapGH_tripleProd P₁ P₂)).2.2

end TripleProdGH

theorem isTripleAdditive_sICapGH :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sICapGH) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact sICapGH_tripleProd P₁ P₂

theorem isTripleAdditive_uIYCapGH :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYCapGH) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIYCapGH_tripleProd P₁ P₂

theorem isTripleAdditive_uIZCapGH :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZCapGH) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIZCapGH_tripleProd P₁ P₂

theorem isTripleAdditive_cICapGH :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cICapGH) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact cICapGH_tripleProd P₁ P₂

end GriffithHoAdditivity

section KolchinskyStarAdditivity

private lemma cmi_eq_zero_of_channel_prod {S Q W : Type*} [Fintype S] [Fintype Q] [Fintype W]
    {T : PMF (S × Q × W)} {mSW : PMF (S × W)} {lam : W → PMF Q}
    (hprob : ∀ s q w, prob T (s, q, w) = prob mSW (s, w) * prob (lam w) q) :
    condMutualInfo T = 0 := by
  classical
  have hSW : T.map (fun x ↦ (x.1, x.2.2)) = mSW := by
    refine pmf_ext_prob fun ⟨s, w⟩ ↦ ?_
    have hexp : prob (T.map fun x ↦ (x.1, x.2.2)) (s, w) = ∑ q : Q, prob T (s, q, w) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    rw [hexp]; simp_rw [hprob, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hW : T.map (fun x ↦ x.2.2) = mSW.map Prod.snd := by
    rw [← hSW, PMF.map_comp]; rfl
  have hQW : ∀ q w, prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, w) =
      prob (mSW.map Prod.snd) w * prob (lam w) q := fun q w ↦ by
    have hexp : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, w) = ∑ s : S, prob T (s, q, w) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    rw [hexp, prob_map_snd]; simp_rw [hprob, ← Finset.sum_mul]
  rw [condMutualInfo_eq_zero_iff]
  intro s q w
  rw [hprob, hW, hSW, hQW]; ring

/-- Any `(lamY, lamZ)` satisfying `IsCommonStar P lamY lamZ` induces a joint distribution `P'`
preserving `margSY` and `margSZ` together with a Griffith–Ho extension `R'` realizing the same
`(S, Q)` joint distribution as `commonStarJointSQ P lamY`. -/
theorem exists_commonGH_same_marginals_of_commonStar {S Y Z Q : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    {P : PMF (S × Y × Z)} {lamY : Y → PMF Q} {lamZ : Z → PMF Q}
    (hstar : IsCommonStar P lamY lamZ) :
    ∃ (P' : PMF (S × Y × Z)) (R' : PMF (S × Y × Z × Q)),
      margSY P' = margSY P ∧ margSZ P' = margSZ P ∧ IsCommonGH P' R' ∧
      R'.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) = commonStarJointSQ P lamY := by
  classical
  set J := commonStarJointSQ P lamY
  have hle_Y : ∀ s y q, prob (margSY P) (s, y) * prob (lamY y) q ≤ prob J (s, q) := by
    intro s y q
    rw [prob_commonStarJointSQ]
    exact Finset.single_le_sum (fun y' _ ↦ mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      (Finset.mem_univ y)
  have hle_Z : ∀ s z q, prob (margSZ P) (s, z) * prob (lamZ z) q ≤ prob J (s, q) := by
    intro s z q
    rw [prob_commonStarJointSQ, hstar s q]
    exact Finset.single_le_sum (fun z' _ ↦ mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      (Finset.mem_univ z)
  have hsum_z : ∀ s y q,
      ∑ z : Z, (prob (margSY P) (s, y) * prob (lamY y) q) *
        (prob (margSZ P) (s, z) * prob (lamZ z) q) / prob J (s, q) =
      prob (margSY P) (s, y) * prob (lamY y) q := by
    intro s y q
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← hstar s q,
      ← prob_commonStarJointSQ P lamY s q]
    by_cases hJ : prob J (s, q) = 0
    · have h0 := le_antisymm ((hle_Y s y q).trans_eq hJ)
        (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      rw [hJ, h0, div_zero]
    · exact mul_div_cancel_right₀ _ hJ
  have hsum_y : ∀ s z q,
      ∑ y : Y, (prob (margSY P) (s, y) * prob (lamY y) q) *
        (prob (margSZ P) (s, z) * prob (lamZ z) q) / prob J (s, q) =
      prob (margSZ P) (s, z) * prob (lamZ z) q := by
    intro s z q
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← prob_commonStarJointSQ P lamY s q]
    by_cases hJ : prob J (s, q) = 0
    · have h0 := le_antisymm ((hle_Z s z q).trans_eq hJ)
        (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      rw [hJ, h0, div_zero]
    · exact mul_div_cancel_left₀ _ hJ
  let R' : PMF (S × Y × Z × Q) :=
    pmfOfReal
      (fun x : S × Y × Z × Q ↦
        (prob (margSY P) (x.1, x.2.1) * prob (lamY x.2.1) x.2.2.2) *
          (prob (margSZ P) (x.1, x.2.2.1) * prob (lamZ x.2.2.1) x.2.2.2) /
          prob J (x.1, x.2.2.2))
      (fun x ↦ div_nonneg (mul_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
        (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))) (prob_nonneg J _))
      (by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        calc ∑ s : S, ∑ y : Y, ∑ z : Z, ∑ q : Q,
              (prob (margSY P) (s, y) * prob (lamY y) q) *
                (prob (margSZ P) (s, z) * prob (lamZ z) q) / prob J (s, q)
            = ∑ s : S, ∑ y : Y, ∑ q : Q,
                ∑ z : Z, (prob (margSY P) (s, y) * prob (lamY y) q) *
                  (prob (margSZ P) (s, z) * prob (lamZ z) q) / prob J (s, q) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : S, ∑ q : Q, ∑ y : Y, prob (margSY P) (s, y) * prob (lamY y) q := by
                simp_rw [hsum_z]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : S, ∑ q : Q, prob J (s, q) := by
                simp_rw [J, prob_commonStarJointSQ]
          _ = 1 := by rw [← Fintype.sum_prod_type]; exact sum_prob_eq_one J)
  let P' : PMF (S × Y × Z) := R'.map fun x ↦ (x.1, x.2.1, x.2.2.1)
  have hSY : margSY P' = margSY P := by
    refine pmf_ext_prob fun ⟨s, y⟩ ↦ ?_
    have hm : margSY P' = R'.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.1)) := by
      dsimp only [P']; rw [margSY_def, PMF.map_comp]; rfl
    have hexp : prob (R'.map fun x : S × Y × Z × Q ↦ (x.1, x.2.1)) (s, y) =
        ∑ z : Z, ∑ q : Q, prob R' (s, y, z, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    rw [hm, hexp, Finset.sum_comm]
    simp_rw [R', prob_pmfOfReal, hsum_z, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hSZ : margSZ P' = margSZ P := by
    refine pmf_ext_prob fun ⟨s, z⟩ ↦ ?_
    have hm : margSZ P' = R'.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.1)) := by
      dsimp only [P']; rw [margSZ_def, PMF.map_comp]; rfl
    have hexp : prob (R'.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.1)) (s, z) =
        ∑ y : Y, ∑ q : Q, prob R' (s, y, z, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    rw [hm, hexp, Finset.sum_comm]
    simp_rw [R', prob_pmfOfReal, hsum_y, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hSQ : R'.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) = J := by
    refine pmf_ext_prob fun ⟨s, q⟩ ↦ ?_
    have hexp : prob (R'.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) (s, q) =
        ∑ y : Y, ∑ z : Z, prob R' (s, y, z, q) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
    rw [hexp]
    simp_rw [R', prob_pmfOfReal, hsum_z, J, prob_commonStarJointSQ]
  have hcmiY : condMutualInfo (R'.map fun x ↦ (x.1, x.2.2.2, x.2.1)) = 0 :=
    cmi_eq_zero_of_channel_prod (mSW := margSY P) (lam := lamY) fun s q y ↦ by
      have hexp : prob (R'.map fun x ↦ (x.1, x.2.2.2, x.2.1)) (s, q, y) =
          ∑ z : Z, prob R' (s, y, z, q) := by
        rw [prob_map, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
      rw [hexp]; simp_rw [R', prob_pmfOfReal]; exact hsum_z s y q
  have hcmiZ : condMutualInfo (R'.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) = 0 :=
    cmi_eq_zero_of_channel_prod (mSW := margSZ P) (lam := lamZ) fun s q z ↦ by
      have hexp : prob (R'.map fun x ↦ (x.1, x.2.2.2, x.2.2.1)) (s, q, z) =
          ∑ y : Y, prob R' (s, y, z, q) := by
        rw [prob_map, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]; simp
      rw [hexp]; simp_rw [R', prob_pmfOfReal]; exact hsum_y s z q
  exact ⟨P', R', hSY, hSZ, ⟨rfl, hcmiY, hcmiZ⟩, hSQ⟩

private def avgChannelFst {W₁ W₂ Q : Type*} [Fintype W₂] [Fintype Q]
    (pW₂ : PMF W₂) (lam : W₁ × W₂ → PMF Q) (w₁ : W₁) : PMF Q :=
  pmfOfReal (fun q : Q ↦ ∑ w₂ : W₂, prob pW₂ w₂ * prob (lam (w₁, w₂)) q)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    (by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_prob_eq_one, mul_one]
      exact sum_prob_eq_one pW₂)

private def condChannelSnd {S₁ W₁ W₂ Q : Type*} [Finite S₁] [Fintype W₁] [Fintype Q]
    (mSW₁ : PMF (S₁ × W₁)) (pS₁ : PMF S₁) (hm : mSW₁.map Prod.fst = pS₁)
    (s₁ : S₁) (hs₁ : 0 < prob pS₁ s₁) (lam : W₁ × W₂ → PMF Q) (w₂ : W₂) : PMF Q :=
  pmfOfReal
    (fun q : Q ↦ (∑ w₁ : W₁, prob mSW₁ (s₁, w₁) * prob (lam (w₁, w₂)) q) / prob pS₁ s₁)
    (fun _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) hs₁.le)
    (by
      simp_rw [← Finset.sum_div]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_prob_eq_one, mul_one, ← prob_map_fst mSW₁ s₁, hm,
        div_self hs₁.ne'])

private lemma prob_condChannelSnd {S₁ W₁ W₂ Q : Type*} [Finite S₁] [Fintype W₁] [Fintype Q]
    (mSW₁ : PMF (S₁ × W₁)) (pS₁ : PMF S₁) (hm : mSW₁.map Prod.fst = pS₁)
    (s₁ : S₁) (hs₁ : 0 < prob pS₁ s₁) (lam : W₁ × W₂ → PMF Q) (w₂ : W₂) (q : Q) :
    prob (condChannelSnd mSW₁ pS₁ hm s₁ hs₁ lam w₂) q =
      (∑ w₁ : W₁, prob mSW₁ (s₁, w₁) * prob (lam (w₁, w₂)) q) / prob pS₁ s₁ :=
  prob_pmfOfReal _ _ _ q

section TripleProdStar

variable {S₁ Y₁ Z₁ S₂ Y₂ Z₂ : Type*}
  [Fintype S₁] [Fintype Y₁] [Fintype Z₁] [Fintype S₂] [Fintype Y₂] [Fintype Z₂]

/-- Additivity of `SI_∩^*` under independent products. -/
theorem sICapStar_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    sICapStar (tripleProd P₁ P₂) = sICapStar P₁ + sICapStar P₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sICapStar_set (tripleProd P₁ P₂)⟩ ?_
    rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
    let J := commonStarJointSQ (tripleProd P₁ P₂) lamY
    have hJ_fst : J.map Prod.fst = (margS P₁).prod (margS P₂) := by
      refine pmf_ext_prob fun ⟨s₁, s₂⟩ ↦ ?_
      rw [prob_map_fst, prob_prod]
      simp_rw [J, prob_commonStarJointSQ, margSY_tripleProd, Fintype.sum_prod_type,
        prob_pairProd]
      calc ∑ q : Q, ∑ y₁ : Y₁, ∑ y₂ : Y₂,
            prob (margSY P₁) (s₁, y₁) * prob (margSY P₂) (s₂, y₂) * prob (lamY (y₁, y₂)) q
          = ∑ y₁ : Y₁, ∑ y₂ : Y₂, prob (margSY P₁) (s₁, y₁) * prob (margSY P₂) (s₂, y₂) *
              (∑ q : Q, prob (lamY (y₁, y₂)) q) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ y₁ : Y₁, prob (margSY P₁) (s₁, y₁)) *
              (∑ y₂ : Y₂, prob (margSY P₂) (s₂, y₂)) := by
                simp_rw [sum_prob_eq_one, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = prob (margS P₁) s₁ * prob (margS P₂) s₂ := by
                rw [← prob_map_fst (margSY P₁), ← prob_map_fst (margSY P₂),
                  margSY_fst, margSY_fst]
    let lamY₁ : Y₁ → PMF Q := avgChannelFst (margY P₂) lamY
    let lamZ₁ : Z₁ → PMF Q := avgChannelFst (margZ P₂) lamZ
    have hJ₁_eq : J.map (fun x ↦ (x.1.1, x.2)) = commonStarJointSQ P₁ lamY₁ := by
      classical
      refine pmf_ext_prob fun ⟨s₁, q⟩ ↦ ?_
      have hexp : prob (J.map fun x ↦ (x.1.1, x.2)) (s₁, q) =
          ∑ s₂ : S₂, prob J ((s₁, s₂), q) := by
        rw [prob_map, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
        simp
      rw [hexp, prob_commonStarJointSQ]
      simp_rw [J, prob_commonStarJointSQ, margSY_tripleProd, Fintype.sum_prod_type,
        prob_pairProd, lamY₁, avgChannelFst, prob_pmfOfReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      calc (∑ s₂ : S₂, prob (margSY P₁) (s₁, y₁) * prob (margSY P₂) (s₂, y₂) *
              prob (lamY (y₁, y₂)) q)
          = prob (margSY P₁) (s₁, y₁) * (∑ s₂ : S₂, prob (margSY P₂) (s₂, y₂)) *
              prob (lamY (y₁, y₂)) q := by
                simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = prob (margSY P₁) (s₁, y₁) * (prob (margY P₂) y₂ * prob (lamY (y₁, y₂)) q) := by
                rw [← prob_map_snd (margSY P₂), margSY_snd, mul_assoc]
    have hstar₁ : IsCommonStar P₁ lamY₁ lamZ₁ := by
      intro s₁ q
      rw [← prob_commonStarJointSQ P₁ lamY₁ s₁ q, ← hJ₁_eq]
      have hexp : prob (J.map fun x ↦ (x.1.1, x.2)) (s₁, q) =
          ∑ s₂ : S₂, prob J ((s₁, s₂), q) := by
        classical
        rw [prob_map, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
        simp
      rw [hexp]
      simp_rw [J, prob_commonStarJointSQ, hstar (_, _) q, margSZ_tripleProd,
        Fintype.sum_prod_type, prob_pairProd, lamZ₁, avgChannelFst, prob_pmfOfReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      calc (∑ s₂ : S₂, prob (margSZ P₁) (s₁, z₁) * prob (margSZ P₂) (s₂, z₂) *
              prob (lamZ (z₁, z₂)) q)
          = prob (margSZ P₁) (s₁, z₁) * (∑ s₂ : S₂, prob (margSZ P₂) (s₂, z₂)) *
              prob (lamZ (z₁, z₂)) q := by
                simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = prob (margSZ P₁) (s₁, z₁) * (prob (margZ P₂) z₂ * prob (lamZ (z₁, z₂)) q) := by
                rw [← prob_map_snd (margSZ P₂), margSZ_snd, mul_assoc]
    have h1 : mutualInfo (J.map fun x ↦ (x.1.1, x.2)) ≤ sICapStar P₁ :=
      le_csSup (bddAbove_sICapStar P₁)
        ⟨Q, inferInstance, lamY₁, lamZ₁, hstar₁, congrArg mutualInfo hJ₁_eq⟩
    have h2 : ∀ s₁ : S₁, (if hs₁ : 0 < prob (margS P₁) s₁ then
        prob (margS P₁) s₁ * mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁)
      else 0) ≤ prob (margS P₁) s₁ * sICapStar P₂ := by
      intro s₁
      by_cases hs₁ : 0 < prob (margS P₁) s₁
      · simp only [hs₁, ↓reduceDIte]
        let lamY₂ : Y₂ → PMF Q :=
          condChannelSnd (margSY P₁) (margS P₁) (margSY_fst P₁) s₁ hs₁ lamY
        let lamZ₂ : Z₂ → PMF Q :=
          condChannelSnd (margSZ P₁) (margS P₁) (margSZ_fst P₁) s₁ hs₁ lamZ
        have hslice_eq : condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁ =
            commonStarJointSQ P₂ lamY₂ := by
          refine pmf_ext_prob fun ⟨s₂, q⟩ ↦ ?_
          rw [prob_condSndGivenFst, prob_commonStarJointSQ]
          dsimp only [J, lamY₂]
          simp_rw [prob_commonStarJointSQ, margSY_tripleProd, Fintype.sum_prod_type,
            prob_pairProd, prob_condChannelSnd]
          rw [Finset.sum_comm]
          simp_rw [mul_div_assoc']
          rw [← Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y₁ _ ↦ by ring
        have hstar₂ : IsCommonStar P₂ lamY₂ lamZ₂ := by
          intro s₂ q
          rw [← prob_commonStarJointSQ P₂ lamY₂ s₂ q, ← hslice_eq, prob_condSndGivenFst]
          dsimp only [J, lamZ₂]
          simp_rw [prob_commonStarJointSQ, hstar (s₁, s₂) q, margSZ_tripleProd,
            Fintype.sum_prod_type, prob_pairProd, prob_condChannelSnd]
          rw [Finset.sum_comm]
          simp_rw [mul_div_assoc']
          rw [← Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z₁ _ ↦ by ring
        have hle₂ : mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁) ≤
            sICapStar P₂ :=
          le_csSup (bddAbove_sICapStar P₂)
            ⟨Q, inferInstance, lamY₂, lamZ₂, hstar₂, congrArg mutualInfo hslice_eq⟩
        exact mul_le_mul_of_nonneg_left hle₂ hs₁.le
      · simp only [hs₁, ↓reduceDIte]
        exact mul_nonneg (prob_nonneg _ _) (sICapStar_nonneg P₂)
    rw [show mutualInfo (commonStarJointSQ (tripleProd P₁ P₂) lamY) = mutualInfo J from rfl,
      mutualInfo_indep_fst_eq_add_sum_cond J (margS P₁) (margS P₂) hJ_fst]
    have hsum₂ : (∑ s₁ : S₁, if hs₁ : 0 < prob (margS P₁) s₁ then
        prob (margS P₁) s₁ * mutualInfo (condSndGivenFst J (margS P₁) (margS P₂) hJ_fst s₁ hs₁)
      else 0) ≤ sICapStar P₂ := by
      refine (Finset.sum_le_sum fun s₁ _ ↦ h2 s₁).trans_eq ?_
      rw [← Finset.sum_mul, sum_prob_eq_one, one_mul]
    linarith
  · refine csSup_add_csSup_le ⟨0, zero_mem_sICapStar_set P₁⟩ ⟨0, zero_mem_sICapStar_set P₂⟩ ?_
    rintro _ ⟨Q₁, _, lamY₁, lamZ₁, hstar₁, rfl⟩ _ ⟨Q₂, _, lamY₂, lamZ₂, hstar₂, rfl⟩
    let lamY : Y₁ × Y₂ → PMF (Q₁ × Q₂) := fun ⟨y₁, y₂⟩ ↦ (lamY₁ y₁).prod (lamY₂ y₂)
    let lamZ : Z₁ × Z₂ → PMF (Q₁ × Q₂) := fun ⟨z₁, z₂⟩ ↦ (lamZ₁ z₁).prod (lamZ₂ z₂)
    have hjoint : commonStarJointSQ (tripleProd P₁ P₂) lamY =
        pairProd (commonStarJointSQ P₁ lamY₁) (commonStarJointSQ P₂ lamY₂) := by
      refine pmf_ext_prob fun ⟨⟨s₁, s₂⟩, ⟨q₁, q₂⟩⟩ ↦ ?_
      rw [prob_commonStarJointSQ, prob_pairProd, prob_commonStarJointSQ,
        prob_commonStarJointSQ, margSY_tripleProd, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      simp only [lamY, prob_pairProd, prob_prod]; ring
    have hstar : IsCommonStar (tripleProd P₁ P₂) lamY lamZ := by
      rintro ⟨s₁, s₂⟩ ⟨q₁, q₂⟩
      rw [← prob_commonStarJointSQ (tripleProd P₁ P₂) lamY (s₁, s₂) (q₁, q₂), hjoint,
        prob_pairProd, prob_commonStarJointSQ, prob_commonStarJointSQ, hstar₁ s₁ q₁,
        hstar₂ s₂ q₂, margSZ_tripleProd, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      simp only [lamZ, prob_pairProd, prob_prod]; ring
    refine le_csSup (bddAbove_sICapStar (tripleProd P₁ P₂))
      ⟨Q₁ × Q₂, inferInstance, lamY, lamZ, hstar, ?_⟩
    rw [hjoint, mutualInfo_pairProd]

/-- Additivity of `UI_∩^*(S; Y \ Z)` under independent products. -/
theorem uIYCapStar_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIYCapStar (tripleProd P₁ P₂) = uIYCapStar P₁ + uIYCapStar P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capStar _ _ _) (isBivariatePID_capStar _ _ _)
    (isBivariatePID_capStar _ _ _) (sICapStar_tripleProd P₁ P₂)).1

/-- Additivity of `UI_∩^*(S; Z \ Y)` under independent products. -/
theorem uIZCapStar_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    uIZCapStar (tripleProd P₁ P₂) = uIZCapStar P₁ + uIZCapStar P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capStar _ _ _) (isBivariatePID_capStar _ _ _)
    (isBivariatePID_capStar _ _ _) (sICapStar_tripleProd P₁ P₂)).2.1

/-- Additivity of `CI_∩^*(S; Y, Z)` under independent products. -/
theorem cICapStar_tripleProd (P₁ : PMF (S₁ × Y₁ × Z₁)) (P₂ : PMF (S₂ × Y₂ × Z₂)) :
    cICapStar (tripleProd P₁ P₂) = cICapStar P₁ + cICapStar P₂ :=
  (pid_tripleProd_of_sI (isBivariatePID_capStar _ _ _) (isBivariatePID_capStar _ _ _)
    (isBivariatePID_capStar _ _ _) (sICapStar_tripleProd P₁ P₂)).2.2

end TripleProdStar

theorem isTripleAdditive_sICapStar :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ sICapStar) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact sICapStar_tripleProd P₁ P₂

theorem isTripleAdditive_uIYCapStar :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIYCapStar) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIYCapStar_tripleProd P₁ P₂

theorem isTripleAdditive_uIZCapStar :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ uIZCapStar) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact uIZCapStar_tripleProd P₁ P₂

theorem isTripleAdditive_cICapStar :
    IsTripleAdditive.{u} (fun {S Y Z} [Fintype S] [Fintype Y] [Fintype Z] ↦ cICapStar) := by
  rw [isTripleAdditive_iff]; intro _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂
  exact cICapStar_tripleProd P₁ P₂

end KolchinskyStarAdditivity

end Papers.arxiv_2204_10982
