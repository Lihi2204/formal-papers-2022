module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Anders Mörtberg, "A Univalent
   Formalization of Constructive Affine Schemes", arXiv:2212.02902,
   https://arxiv.org/abs/2212.02902, DOI: https://doi.org/10.4230/LIPIcs.TYPES.2022.14. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.LatticeSheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Pullback Characterization of Sheaves on a Distributive Lattice

Formalization of the binary pullback reduction (`PBreduce`) in Section 4 ("Category theory") of
*A Univalent Formalization of Constructive Affine Schemes* (`arXiv:2212.02902`,
`categorytheory.tex`), proving by induction on finite cover length
that a presheaf `F : Lᵒᵖ ⥤ C` on a bounded distributive lattice `L` is an `Order.IsLatticeSheaf`
if and only if `F(⊥)` is terminal in `C` and every binary join-meet square is a pullback.

## Main declarations

- `Papers.arxiv_2212_02902.isLatticeSheaf_iff_terminal_and_isPullback`: `PBreduce`
  (`categorytheory.tex`, Lemma 3), characterizing `Order.IsLatticeSheaf F` via
  terminality of `F.obj (op ⊥)` and binary pullback squares for all `x, y : L`.

## Source correspondence

- `categorytheory.tex`, Section 4:
  - Definition 1 (`DLShfDiagCat`), Definition 2 (`SheafProp`), Definition 3 (`SheafPropBasis`)
    (via canonical `PaperLib.Order.Lattice.LatticeSheaf` carriers).
  - Lemma 3 (`PBreduce`, lines 134–169).

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2212_02902

open CategoryTheory CategoryTheory.Limits Opposite Order

section PullbackReduction

variable {L : Type u} [DistribLattice L] [BoundedOrder L]
variable {C : Type v} [Category.{w} C]

private lemma pair_fin_two {i j : Fin 2} (hlt : i < j) : i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> simp at hlt ⊢

private lemma sup_fin_two (x y : L) :
    Finset.univ.sup ![x, y] = x ⊔ y := by
  rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
  simp

omit [BoundedOrder L] in
private def mapHomOfEq (F : Lᵒᵖ ⥤ C) {x y : L} (h : x = y) :
    F.obj (op x) ⟶ F.obj (op y) :=
  F.map (homOfLE h.ge).op

omit [BoundedOrder L] in
private lemma mapHomOfEq_comp_homOfEq (F : Lᵒᵖ ⥤ C) {x y z : L} (h₁ : x = y) (h₂ : y = z) :
    mapHomOfEq F h₁ ≫ mapHomOfEq F h₂ = mapHomOfEq F (h₁.trans h₂) := by
  rw [mapHomOfEq, mapHomOfEq, ← F.map_comp, ← op_comp]
  rfl

omit [BoundedOrder L] in
private lemma mapHomOfEq_refl (F : Lᵒᵖ ⥤ C) (x : L) :
    mapHomOfEq F (rfl : x = x) = 𝟙 (F.obj (op x)) := by
  simp [mapHomOfEq]

omit [BoundedOrder L] in
private lemma mapHomOfEq_comp_map (F : Lᵒᵖ ⥤ C) {x y z : L} (h : x = y) (hle : z ≤ y) :
    mapHomOfEq F h ≫ F.map (homOfLE hle).op = F.map (homOfLE (hle.trans_eq h.symm)).op := by
  rw [mapHomOfEq, ← F.map_comp, ← op_comp]
  rfl

private def emptyCone (F : Lᵒᵖ ⥤ C) (α : Fin 0 → L) (X : C) : Cone (presheafDiag F α) where
  pt := X
  π :=
    { app := fun j ↦ match j with | .sing i => i.elim0 | .pair i _ _ => i.elim0
      naturality := fun j ↦ match j with | .sing i => i.elim0 | .pair i _ _ => i.elim0 }

private lemma nonempty_isTerminalBotOfIsLatticeSheaf (F : Lᵒᵖ ⥤ C) (hF : IsLatticeSheaf F) :
    Nonempty (IsTerminal (F.obj (op ⊥))) := by
  obtain ⟨hl⟩ := (isLatticeSheaf_iff F).mp hF 0 Fin.elim0
  have hsup : Finset.univ.sup (Fin.elim0 : Fin 0 → L) = ⊥ := by simp
  refine ⟨IsTerminal.ofUniqueHom
    (fun X ↦ hl.lift (emptyCone F Fin.elim0 X) ≫ mapHomOfEq F hsup) (fun X m ↦ ?_)⟩
  have hm : m ≫ mapHomOfEq F hsup.symm = hl.lift (emptyCone F Fin.elim0 X) := by
    apply hl.hom_ext
    rintro (i | ⟨i, _, _⟩) <;> exact i.elim0
  rw [← Category.comp_id m, ← mapHomOfEq_refl F ⊥, ← mapHomOfEq_comp_homOfEq F hsup.symm hsup,
    ← Category.assoc, hm]

private abbrev pullbackToPairCone (F : Lᵒᵖ ⥤ C) (x y : L)
    (s : PullbackCone
      (F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
      (F.map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op)) :
    Cone (presheafDiag F ![x, y]) where
  pt := s.pt
  π :=
    { app
        | .sing 0 => s.fst
        | .sing 1 => s.snd
        | .pair 0 1 _ => s.fst ≫ F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op
        | .pair 0 0 hlt => absurd hlt (lt_irrefl _)
        | .pair 1 0 hlt => absurd hlt (by decide)
        | .pair 1 1 hlt => absurd hlt (lt_irrefl _)
      naturality := by
        intro u v f
        cases f with
        | id =>
            change 𝟙 _ ≫ _ = _ ≫ (presheafDiag F ![x, y]).map (𝟙 u)
            rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
        | singPairLeft hlt =>
            rcases pair_fin_two hlt with ⟨rfl, rfl⟩
            change 𝟙 _ ≫ (s.fst ≫ _) =
              s.fst ≫ (presheafDiag F ![x, y]).map (SheafDiagHom.singPairLeft hlt)
            rw [Category.id_comp, presheafDiag_map_singPairLeft]
            rfl
        | singPairRight hlt =>
            rcases pair_fin_two hlt with ⟨rfl, rfl⟩
            change 𝟙 _ ≫ (s.fst ≫ _) =
              s.snd ≫ (presheafDiag F ![x, y]).map (SheafDiagHom.singPairRight hlt)
            rw [Category.id_comp, presheafDiag_map_singPairRight]
            exact s.condition }

private lemma isPullbackOfIsLatticeSheaf (F : Lᵒᵖ ⥤ C) (hF : IsLatticeSheaf F) (x y : L) :
    IsPullback
      (F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op)
      (F.map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op)
      (F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
      (F.map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op) := by
  let α : Fin 2 → L := ![x, y]
  obtain ⟨hl⟩ := (isLatticeSheaf_iff F).mp hF 2 α
  have hsup : Finset.univ.sup α = x ⊔ y := sup_fin_two x y
  have hcomm : F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
      F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op =
      F.map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op ≫
      F.map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    congr 1
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) ?_⟩⟩
  · exact hl.lift (pullbackToPairCone F x y s) ≫ mapHomOfEq F hsup
  · rw [Category.assoc, mapHomOfEq_comp_map]
    have hfac := hl.fac (pullbackToPairCone F x y s) (.sing 0)
    rw [sheafCone_π_sing] at hfac
    exact hfac
  · rw [Category.assoc, mapHomOfEq_comp_map]
    have hfac := hl.fac (pullbackToPairCone F x y s) (.sing 1)
    rw [sheafCone_π_sing] at hfac
    exact hfac
  · intro s m hm₁ hm₂
    have heq : m ≫ mapHomOfEq F hsup.symm = hl.lift (pullbackToPairCone F x y s) := by
      apply hl.hom_ext
      rintro (i | ⟨i, j, hlt⟩)
      · fin_cases i
        · have hfac : hl.lift (pullbackToPairCone F x y s) ≫ (sheafCone F α).π.app (.sing 0) =
              s.fst := hl.fac (pullbackToPairCone F x y s) (.sing 0)
          have h1 : (m ≫ mapHomOfEq F hsup.symm) ≫ (sheafCone F α).π.app (.sing 0) =
              m ≫ F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op := by
            rw [sheafCone_π_sing, Category.assoc, mapHomOfEq_comp_map]
            rfl
          exact h1.trans (hm₁.trans hfac.symm)
        · have hfac : hl.lift (pullbackToPairCone F x y s) ≫ (sheafCone F α).π.app (.sing 1) =
              s.snd := hl.fac (pullbackToPairCone F x y s) (.sing 1)
          have h1 : (m ≫ mapHomOfEq F hsup.symm) ≫ (sheafCone F α).π.app (.sing 1) =
              m ≫ F.map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op := by
            rw [sheafCone_π_sing, Category.assoc, mapHomOfEq_comp_map]
            rfl
          exact h1.trans (hm₂.trans hfac.symm)
      · rcases pair_fin_two hlt with ⟨rfl, rfl⟩
        have hfac : hl.lift (pullbackToPairCone F x y s) ≫ (sheafCone F α).π.app (.pair 0 1 hlt) =
            s.fst ≫ F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op :=
          hl.fac (pullbackToPairCone F x y s) (.pair 0 1 hlt)
        have h1 : (m ≫ mapHomOfEq F hsup.symm) ≫ (sheafCone F α).π.app (.pair 0 1 hlt) =
            m ≫ (F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
              F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op) := by
          rw [sheafCone_π_pair, Category.assoc, mapHomOfEq_comp_map, ← F.map_comp, ← op_comp]
          rfl
        exact h1.trans ((by rw [← Category.assoc, hm₁] :
          m ≫ (F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
            F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op) =
          s.fst ≫ F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op).trans hfac.symm)
    rw [← Category.comp_id m, ← mapHomOfEq_refl F (x ⊔ y),
      ← mapHomOfEq_comp_homOfEq F hsup.symm hsup, ← Category.assoc, heq]

private lemma isLimit_sheafCone_of_terminal_and_isPullback (F : Lᵒᵖ ⥤ C)
    (hterm : Nonempty (IsTerminal (F.obj (op ⊥))))
    (hpb : ∀ x y : L, IsPullback
      (F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op)
      (F.map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op)
      (F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
      (F.map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op)) :
    ∀ (n : ℕ) (α : Fin n → L), Nonempty (IsLimit (sheafCone F α)) := by
  intro n
  induction n with
  | zero =>
      intro α
      have hbot : Finset.univ.sup α = ⊥ := by simp
      obtain ⟨ht⟩ := hterm
      refine ⟨IsLimit.mk (fun s ↦ ht.from s.pt ≫ mapHomOfEq F hbot.symm)
        (fun s k ↦ match k with | .sing i => i.elim0 | .pair i _ _ => i.elim0)
        (fun s m _ ↦ ?_)⟩
      have hm : m ≫ mapHomOfEq F hbot = ht.from s.pt :=
        ht.hom_ext (m ≫ mapHomOfEq F hbot) (ht.from s.pt)
      rw [← Category.comp_id m, ← mapHomOfEq_refl F (Finset.univ.sup α),
        ← mapHomOfEq_comp_homOfEq F hbot hbot.symm, ← Category.assoc, hm]
  | succ n ih =>
      intro α
      let a : L := α 0
      let β : Fin n → L := fun i ↦ α i.succ
      let γ : Fin n → L := fun i ↦ a ⊓ β i
      obtain ⟨hlβ⟩ := ih β
      obtain ⟨hlγ⟩ := ih γ
      have hsup : Finset.univ.sup α = a ⊔ Finset.univ.sup β := by
        rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
        rfl
      have hsupγ : Finset.univ.sup γ = a ⊓ Finset.univ.sup β := by
        rw [Finset.sup_inf_distrib_left]
      let pb := hpb a (Finset.univ.sup β)
      let subβ (s : Cone (presheafDiag F α)) : Cone (presheafDiag F β) :=
        { pt := s.pt
          π :=
            { app
                | .sing i => s.π.app (.sing i.succ)
                | .pair i j hlt => s.π.app (.pair i.succ j.succ (Fin.succ_lt_succ_iff.mpr hlt))
              naturality := by
                intro u v f
                cases f with
                | id =>
                    change 𝟙 _ ≫ _ = _ ≫ (presheafDiag F β).map (𝟙 u)
                    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
                | singPairLeft hlt =>
                    simpa using
                      (s.w (SheafDiagHom.singPairLeft (Fin.succ_lt_succ_iff.mpr hlt))).symm
                | singPairRight hlt =>
                    simpa using
                      (s.w (SheafDiagHom.singPairRight (Fin.succ_lt_succ_iff.mpr hlt))).symm } }
      let subγ (s : Cone (presheafDiag F α)) : Cone (presheafDiag F γ) :=
        { pt := s.pt
          π :=
            { app
                | .sing i => s.π.app (.pair 0 i.succ (Fin.succ_pos i))
                | .pair i _ _ =>
                    s.π.app (.pair 0 i.succ (Fin.succ_pos i)) ≫
                      F.map (homOfLE (inf_le_left : γ i ⊓ γ _ ≤ γ i)).op
              naturality := by
                intro u v f
                cases f with
                | id =>
                    change 𝟙 _ ≫ _ = _ ≫ (presheafDiag F γ).map (𝟙 u)
                    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
                | singPairLeft hlt => simp
                | singPairRight hlt =>
                    rename_i i j
                    have hi := s.w (SheafDiagHom.singPairRight (Fin.succ_pos i))
                    have hj := s.w (SheafDiagHom.singPairRight (Fin.succ_pos j))
                    have hli := s.w (SheafDiagHom.singPairLeft (Fin.succ_lt_succ_iff.mpr hlt))
                    have hri := s.w (SheafDiagHom.singPairRight (Fin.succ_lt_succ_iff.mpr hlt))
                    rw [presheafDiag_map_singPairRight] at hi hj hri
                    rw [presheafDiag_map_singPairLeft] at hli
                    have hinf_le_i : γ i ⊓ γ j ≤ β i ⊓ β j :=
                      inf_le_inf inf_le_right inf_le_right
                    dsimp
                    rw [Category.id_comp]
                    symm
                    calc
                      s.π.app (.pair 0 j.succ (Fin.succ_pos j)) ≫
                          F.map (homOfLE (inf_le_right : γ i ⊓ γ j ≤ γ j)).op
                        = s.π.app (.sing j.succ) ≫
                            F.map (homOfLE (inf_le_right : γ j ≤ β j)).op ≫
                            F.map (homOfLE (inf_le_right : γ i ⊓ γ j ≤ γ j)).op := by
                            rw [← Category.assoc, ← hj]
                      _ = (s.π.app (.sing j.succ) ≫
                            F.map (homOfLE (inf_le_right : β i ⊓ β j ≤ β j)).op) ≫
                            F.map (homOfLE hinf_le_i).op := by
                            rw [Category.assoc, ← F.map_comp, ← F.map_comp]
                            rfl
                      _ = (s.π.app (.sing i.succ) ≫
                            F.map (homOfLE (inf_le_left : β i ⊓ β j ≤ β i)).op) ≫
                            F.map (homOfLE hinf_le_i).op := by
                            rw [hri, ← hli]
                      _ = s.π.app (.sing i.succ) ≫
                            F.map (homOfLE (inf_le_right : γ i ≤ β i)).op ≫
                            F.map (homOfLE (inf_le_left : γ i ⊓ γ j ≤ γ i)).op := by
                            rw [Category.assoc, ← F.map_comp, ← F.map_comp]
                            rfl
                      _ = s.π.app (.pair 0 i.succ (Fin.succ_pos i)) ≫
                            F.map (homOfLE (inf_le_left : γ i ⊓ γ j ≤ γ i)).op := by
                            rw [← Category.assoc, hi] } }
      let s0 (s : Cone (presheafDiag F α)) : s.pt ⟶ F.obj (op a) := s.π.app (.sing 0)
      let fβ (s : Cone (presheafDiag F α)) : s.pt ⟶ F.obj (op (Finset.univ.sup β)) :=
        hlβ.lift (subβ s)
      have hcomm : ∀ s : Cone (presheafDiag F α),
          s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op =
            fβ s ≫
              F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op := by
        intro s
        have heq1 : (s0 s ≫
            F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op) ≫
            mapHomOfEq F hsupγ.symm = hlγ.lift (subγ s) := by
          apply hlγ.hom_ext
          rintro (i | ⟨i, j, hlt⟩)
          · have hw := s.w (SheafDiagHom.singPairLeft (Fin.succ_pos i))
            rw [presheafDiag_map_singPairLeft] at hw
            rw [hlγ.fac]
            calc
              ((s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op) ≫
                  mapHomOfEq F hsupγ.symm) ≫ (sheafCone F γ).π.app (.sing i)
                = s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op ≫
                    mapHomOfEq F hsupγ.symm ≫ (sheafCone F γ).π.app (.sing i) := by
                    simp only [Category.assoc]
              _ = s0 s ≫ F.map (homOfLE (inf_le_left : γ i ≤ a)).op := by
                    rw [sheafCone_π_sing, mapHomOfEq_comp_map, ← F.map_comp, ← op_comp]
                    rfl
              _ = (subγ s).π.app (.sing i) := hw
          · have hw := s.w (SheafDiagHom.singPairLeft (Fin.succ_pos i))
            rw [presheafDiag_map_singPairLeft] at hw
            rw [hlγ.fac]
            calc
              ((s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op) ≫
                  mapHomOfEq F hsupγ.symm) ≫ (sheafCone F γ).π.app (.pair i j hlt)
                = s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op ≫
                    mapHomOfEq F hsupγ.symm ≫ (sheafCone F γ).π.app (.pair i j hlt) := by
                    simp only [Category.assoc]
              _ = (s0 s ≫ F.map (homOfLE (inf_le_left : γ i ≤ a)).op) ≫
                    F.map (homOfLE (inf_le_left : γ i ⊓ γ j ≤ γ i)).op := by
                    rw [sheafCone_π_pair, mapHomOfEq_comp_map, Category.assoc, ← F.map_comp,
                      ← F.map_comp, ← op_comp, ← op_comp]
                    rfl
              _ = (subγ s).π.app (.pair i j hlt) := by rw [hw]
        have heq2 : (fβ s ≫
            F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op) ≫
            mapHomOfEq F hsupγ.symm = hlγ.lift (subγ s) := by
          apply hlγ.hom_ext
          rintro (i | ⟨i, j, hlt⟩)
          · have hfi : fβ s ≫ (sheafCone F β).π.app (.sing i) = s.π.app (.sing i.succ) :=
              hlβ.fac (subβ s) (.sing i)
            have hw := s.w (SheafDiagHom.singPairRight (Fin.succ_pos i))
            rw [presheafDiag_map_singPairRight] at hw
            rw [hlγ.fac]
            calc
              ((fβ s ≫
                  F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op) ≫
                  mapHomOfEq F hsupγ.symm) ≫ (sheafCone F γ).π.app (.sing i)
                = fβ s ≫
                    F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op ≫
                    mapHomOfEq F hsupγ.symm ≫ (sheafCone F γ).π.app (.sing i) := by
                    simp only [Category.assoc]
              _ = fβ s ≫ F.map (homOfLE (Finset.le_sup (f := β) (Finset.mem_univ i))).op ≫
                    F.map (homOfLE (inf_le_right : γ i ≤ β i)).op := by
                    rw [sheafCone_π_sing, mapHomOfEq_comp_map, ← F.map_comp, ← F.map_comp,
                      ← op_comp, ← op_comp]
                    rfl
              _ = (fβ s ≫ (sheafCone F β).π.app (.sing i)) ≫
                    F.map (homOfLE (inf_le_right : γ i ≤ β i)).op := by
                    rw [← sheafCone_π_sing, Category.assoc]
              _ = s.π.app (.sing i.succ) ≫ F.map (homOfLE (inf_le_right : γ i ≤ β i)).op := by
                    rw [hfi]
              _ = (subγ s).π.app (.sing i) := hw
          · have hfi : fβ s ≫ (sheafCone F β).π.app (.sing i) = s.π.app (.sing i.succ) :=
              hlβ.fac (subβ s) (.sing i)
            have hw := s.w (SheafDiagHom.singPairRight (Fin.succ_pos i))
            rw [presheafDiag_map_singPairRight] at hw
            rw [hlγ.fac]
            calc
              ((fβ s ≫
                  F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op) ≫
                  mapHomOfEq F hsupγ.symm) ≫ (sheafCone F γ).π.app (.pair i j hlt)
                = fβ s ≫
                    F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op ≫
                    mapHomOfEq F hsupγ.symm ≫ (sheafCone F γ).π.app (.pair i j hlt) := by
                    simp only [Category.assoc]
              _ = (fβ s ≫ F.map (homOfLE (Finset.le_sup (f := β) (Finset.mem_univ i))).op) ≫
                    (F.map (homOfLE (inf_le_right : γ i ≤ β i)).op ≫
                    F.map (homOfLE (inf_le_left : γ i ⊓ γ j ≤ γ i)).op) := by
                    rw [sheafCone_π_pair, mapHomOfEq_comp_map, ← F.map_comp, ← F.map_comp,
                      ← op_comp, ← op_comp]
                    simp only [Category.assoc]
                    congr 2
                    rw [← F.map_comp, ← op_comp]
                    rfl
              _ = ((fβ s ≫ (sheafCone F β).π.app (.sing i)) ≫
                    F.map (homOfLE (inf_le_right : γ i ≤ β i)).op) ≫
                    F.map (homOfLE (inf_le_left : γ i ⊓ γ j ≤ γ i)).op := by
                    rw [← sheafCone_π_sing]
                    simp only [Category.assoc]
              _ = (subγ s).π.app (.pair i j hlt) := by rw [hfi, hw]
        have heq := heq1.trans heq2.symm
        calc
          s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op
            = (s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op) ≫
                (mapHomOfEq F hsupγ.symm ≫ mapHomOfEq F hsupγ) := by
                rw [mapHomOfEq_comp_homOfEq, mapHomOfEq_refl, Category.comp_id]
          _ = ((s0 s ≫ F.map (homOfLE (inf_le_left : a ⊓ Finset.univ.sup β ≤ a)).op) ≫
                mapHomOfEq F hsupγ.symm) ≫ mapHomOfEq F hsupγ := (Category.assoc _ _ _).symm
          _ = ((fβ s ≫
                F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op) ≫
                mapHomOfEq F hsupγ.symm) ≫ mapHomOfEq F hsupγ :=
                congrArg (· ≫ mapHomOfEq F hsupγ) heq
          _ = fβ s ≫
                F.map (homOfLE (inf_le_right : a ⊓ Finset.univ.sup β ≤ Finset.univ.sup β)).op := by
                rw [Category.assoc, Category.assoc, mapHomOfEq_comp_homOfEq, mapHomOfEq_refl,
                  Category.comp_id]
      have hfac_sing : ∀ (s : Cone (presheafDiag F α)) (i : Fin (n + 1)),
          (pb.lift (s0 s) (fβ s) (hcomm s) ≫
            mapHomOfEq F hsup.symm) ≫ (sheafCone F α).π.app (.sing i) = s.π.app (.sing i) := by
        intro s i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hfst := pb.lift_fst (s0 s) (fβ s) (hcomm s)
          rw [sheafCone_π_sing, Category.assoc, mapHomOfEq_comp_map]
          exact hfst
        · have hsnd := pb.lift_snd (s0 s) (fβ s) (hcomm s)
          have hfj : fβ s ≫ (sheafCone F β).π.app (.sing j) = s.π.app (.sing j.succ) :=
            hlβ.fac (subβ s) (.sing j)
          rw [sheafCone_π_sing] at hfj ⊢
          rw [Category.assoc, mapHomOfEq_comp_map]
          calc
            pb.lift (s0 s) (fβ s) (hcomm s) ≫
                F.map (homOfLE ((Finset.le_sup (f := α) (Finset.mem_univ j.succ)).trans_eq hsup)).op
              = (pb.lift (s0 s) (fβ s) (hcomm s) ≫
                  F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op) ≫
                  F.map (homOfLE (Finset.le_sup (f := β) (Finset.mem_univ j))).op := by
                  rw [Category.assoc, ← F.map_comp, ← op_comp]
                  rfl
            _ = s.π.app (.sing j.succ) := by rw [hsnd, hfj]
      refine ⟨IsLimit.mk
        (fun s ↦ pb.lift (s0 s) (fβ s) (hcomm s) ≫ mapHomOfEq F hsup.symm)
        (fun s k ↦ ?_)
        (fun s m hm ↦ ?_)⟩
      · cases k with
        | sing i => exact hfac_sing s i
        | pair i j hlt =>
            have hsw := (sheafCone F α).w (SheafDiagHom.singPairLeft hlt)
            have hw := s.w (SheafDiagHom.singPairLeft hlt)
            rw [presheafDiag_map_singPairLeft] at hsw hw
            rw [← hsw]
            calc
              (pb.lift (s0 s) (fβ s) (hcomm s) ≫ mapHomOfEq F hsup.symm) ≫
                  (sheafCone F α).π.app (.sing i) ≫
                    F.map (homOfLE (inf_le_left : α i ⊓ α j ≤ α i)).op
                = ((pb.lift (s0 s) (fβ s) (hcomm s) ≫ mapHomOfEq F hsup.symm) ≫
                    (sheafCone F α).π.app (.sing i)) ≫
                    F.map (homOfLE (inf_le_left : α i ⊓ α j ≤ α i)).op :=
                    (Category.assoc _ _ _).symm
              _ = s.π.app (.sing i) ≫ F.map (homOfLE (inf_le_left : α i ⊓ α j ≤ α i)).op := by
                    rw [hfac_sing s i]
              _ = s.π.app (.pair i j hlt) := hw
      · have hm1 : (m ≫ mapHomOfEq F hsup) ≫
            F.map (homOfLE (le_sup_left : a ≤ a ⊔ Finset.univ.sup β)).op =
            s0 s := by
          rw [Category.assoc, mapHomOfEq_comp_map]
          simpa [sheafCone_π_sing] using hm (.sing 0)
        have hm2_sub : (m ≫ mapHomOfEq F hsup) ≫
            F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op =
            fβ s := by
          apply hlβ.hom_ext
          rintro (i | ⟨i, j, hlt⟩)
          · have hmi := hm (.sing i.succ)
            rw [sheafCone_π_sing] at hmi
            rw [hlβ.fac (subβ s) (.sing i)]
            calc
              ((m ≫ mapHomOfEq F hsup) ≫
                  F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op) ≫
                  (sheafCone F β).π.app (.sing i)
                = m ≫ mapHomOfEq F hsup ≫
                    F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op ≫
                      F.map (homOfLE (Finset.le_sup (f := β) (Finset.mem_univ i))).op := by
                    rw [sheafCone_π_sing]
                    simp only [Category.assoc]
              _ = m ≫ F.map (homOfLE (Finset.le_sup (f := α) (Finset.mem_univ i.succ))).op := by
                    rw [← F.map_comp, ← op_comp, homOfLE_comp, mapHomOfEq_comp_map]
              _ = (subβ s).π.app (.sing i) := hmi
          · have hmij := hm (.pair i.succ j.succ (Fin.succ_lt_succ_iff.mpr hlt))
            rw [sheafCone_π_pair] at hmij
            rw [hlβ.fac (subβ s) (.pair i j hlt)]
            calc
              ((m ≫ mapHomOfEq F hsup) ≫
                  F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op) ≫
                  (sheafCone F β).π.app (.pair i j hlt)
                = m ≫ mapHomOfEq F hsup ≫
                    F.map (homOfLE (le_sup_right : Finset.univ.sup β ≤ a ⊔ Finset.univ.sup β)).op ≫
                      F.map (homOfLE (inf_le_left.trans
                        (Finset.le_sup (f := β) (Finset.mem_univ i)))).op := by
                    rw [sheafCone_π_pair]
                    simp only [Category.assoc]
              _ = m ≫ F.map (homOfLE (inf_le_left.trans
                    (Finset.le_sup (f := α) (Finset.mem_univ i.succ)))).op := by
                    rw [← F.map_comp, ← op_comp, homOfLE_comp, mapHomOfEq_comp_map]
              _ = (subβ s).π.app (.pair i j hlt) := hmij
        have hlift : m ≫ mapHomOfEq F hsup = pb.lift (s0 s) (fβ s) (hcomm s) :=
          pb.hom_ext (hm1.trans (pb.lift_fst _ _ _).symm) (hm2_sub.trans (pb.lift_snd _ _ _).symm)
        calc
          m = m ≫ (mapHomOfEq F hsup ≫ mapHomOfEq F hsup.symm) := by
                rw [mapHomOfEq_comp_homOfEq, mapHomOfEq_refl, Category.comp_id]
          _ = (m ≫ mapHomOfEq F hsup) ≫ mapHomOfEq F hsup.symm := (Category.assoc _ _ _).symm
          _ = pb.lift (s0 s) (fβ s) (hcomm s) ≫ mapHomOfEq F hsup.symm := by rw [hlift]

/-- `PBreduce` (`categorytheory.tex`, Lemma 3): a presheaf `F : Lᵒᵖ ⥤ C` on a bounded
distributive lattice `L` is a lattice sheaf if and only if `F(⊥)` is terminal in `C` and for all
`x, y : L` the canonical join-meet square is a pullback square. -/
theorem isLatticeSheaf_iff_terminal_and_isPullback (F : Lᵒᵖ ⥤ C) :
    IsLatticeSheaf F ↔ Nonempty (IsTerminal (F.obj (op ⊥))) ∧ ∀ x y : L,
      IsPullback
        (F.map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op)
        (F.map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op)
        (F.map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
        (F.map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op) :=
  ⟨fun hF ↦ ⟨nonempty_isTerminalBotOfIsLatticeSheaf F hF,
      fun x y ↦ isPullbackOfIsLatticeSheaf F hF x y⟩,
    fun ⟨hterm, hpb⟩ ↦
      (isLatticeSheaf_iff F).mpr (isLimit_sheafCone_of_terminal_and_isPullback F hterm hpb)⟩

end PullbackReduction

end Papers.arxiv_2212_02902
