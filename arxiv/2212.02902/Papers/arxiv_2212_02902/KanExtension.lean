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

import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2212_02902.LatticeSheaves

/-!
# Pointwise Right Kan Extension Preserves Lattice Basis Sheaves

Formalization of the covering limit lemma (`coverLemma`) and lattice comparison theorem (`lemma1`)
from Section 4 ("Category theory") of *A Univalent Formalization of Constructive Affine Schemes*
(`arXiv:2212.02902`, `categorytheory.tex`), proving that the
pointwise right Kan extension `Order.basisRan B G` of any basis sheaf `G : (↥B)ᵒᵖ ⥤ C` evaluates
on any finite basis join `⨆ i, α i` as the limit of `Order.basisPresheafDiag B G α` and is a
lattice sheaf on `L`.

## Main declarations

- `Papers.arxiv_2212_02902.isLimitBasisRanCoverCone`,
  `Papers.arxiv_2212_02902.basisRanCoverIso`: `coverLemma` (`categorytheory.tex`,
  Lemma 4), proving that `Order.basisRanCoverCone B G α` is a limiting cone over
  `Order.basisPresheafDiag B G α` and inducing the canonical isomorphism
  `(Order.basisRan B G).obj (op (⨆ i, α i)) ≅ limit (Order.basisPresheafDiag B G α)`.
- `Papers.arxiv_2212_02902.isLatticeSheaf_basisRan`: `lemma1` (`categorytheory.tex`,
  Theorem 1), proving that `Order.basisRan B G` satisfies `Order.IsLatticeSheaf` whenever
  `G` satisfies `Order.IsBasisSheaf B G`.

## Source correspondence

- `categorytheory.tex`, Section 4:
  - Lemma 4 (`coverLemma`, lines 174–212).
  - Theorem 1 (`lemma1`, lines 216–268).

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2212_02902

open CategoryTheory CategoryTheory.Limits Opposite Order

section CoverLimitAndComparison

variable {L : Type u} [DistribLattice L] [BoundedOrder L]
variable (B : Set L) [IsLatticeBasis B]
variable {C : Type v} [Category.{w} C]

/-- `coverLemma` (`categorytheory.tex`, Lemma 4): for any basis sheaf `G` and finite
tuple `α : Fin n → ↥B`, `Order.basisRanCoverCone B G α` is a limiting cone over
`Order.basisPresheafDiag B G α`. -/
noncomputable def isLimitBasisRanCoverCone (G : (↥B)ᵒᵖ ⥤ C) (hG : IsBasisSheaf B G)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] {n : ℕ} (α : Fin n → ↥B) :
    IsLimit (basisRanCoverCone B G α) := by
  let x : L := Finset.univ.sup fun i ↦ (α i : L)
  let β : ↥B → Fin n → ↥B := fun u i ↦ ⟨u.1 ⊓ (α i : L), IsLatticeBasis.inf_mem u.2 (α i).2⟩
  have hβ : ∀ (u : ↥B) (hu : u.1 ≤ x),
      (Finset.univ.sup fun i ↦ ((β u i : ↥B) : L)) = u.1 := by
    intro u hu
    calc
      (Finset.univ.sup fun i ↦ u.1 ⊓ (α i : L)) = u.1 ⊓ Finset.univ.sup fun i ↦ (α i : L) := by
        rw [← Finset.sup_inf_distrib_left]
      _ = u.1 := inf_eq_left.mpr hu
  let hl (u : ↥B) (hu : u.1 ≤ x) :
      IsLimit (basisSheafCone B G (β u) (hβ u hu)) :=
    ((isBasisSheaf_iff B G).mp hG n (β u) u (hβ u hu)).some
  let subCone (s : Cone (basisPresheafDiag B G α)) (u : ↥B) :
      Cone (basisPresheafDiag B G (β u)) :=
    { pt := s.pt
      π :=
        { app
            | .sing i =>
                s.π.app (.sing i) ≫
                  G.map (homOfLE (show β u i ≤ α i from inf_le_right)).op
            | .pair i j hlt =>
                s.π.app (.pair i j hlt) ≫
                  G.map (homOfLE (show (⟨(β u i : L) ⊓ (β u j : L),
                      IsLatticeBasis.inf_mem (β u i).2 (β u j).2⟩ : ↥B) ≤
                      ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).2 (α j).2⟩ from
                    inf_le_inf inf_le_right inf_le_right)).op
          naturality := by
            intro a b f
            cases f with
            | id =>
                change 𝟙 _ ≫ _ = _ ≫ (basisPresheafDiag B G (β u)).map (𝟙 a)
                rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
            | singPairLeft hlt =>
                rename_i i j
                have hw := s.w (SheafDiagHom.singPairLeft hlt)
                dsimp at hw ⊢
                rw [Category.id_comp, ← hw, Category.assoc, Category.assoc, ← G.map_comp,
                  ← G.map_comp]
                rfl
            | singPairRight hlt =>
                rename_i i j
                have hw := s.w (SheafDiagHom.singPairRight hlt)
                dsimp at hw ⊢
                rw [Category.id_comp, ← hw, Category.assoc, Category.assoc, ← G.map_comp,
                  ← G.map_comp]
                rfl } }
  have hl_lift_nat : ∀ (s : Cone (basisPresheafDiag B G α))
      {u v : ↥B} (hu : u.1 ≤ x) (hv : v.1 ≤ x) (hvu : v ≤ u),
      (hl u hu).lift (subCone s u) ≫ G.map (homOfLE hvu).op =
        (hl v hv).lift (subCone s v) := by
    intro s u v hu hv hvu
    apply (hl v hv).hom_ext
    rintro (i | ⟨i, j, hlt⟩)
    · have hfacU := (hl u hu).fac (subCone s u) (.sing i)
      have hfacV := (hl v hv).fac (subCone s v) (.sing i)
      rw [basisSheafCone_π_sing] at hfacU
      rw [hfacV, basisSheafCone_π_sing, Category.assoc]
      have hle : β v i ≤ β u i := inf_le_inf_right _ hvu
      have hmap : G.map (homOfLE hvu).op ≫
          G.map (homOfLE (show β v i ≤ v from inf_le_left)).op =
          G.map (homOfLE (show β u i ≤ u from inf_le_left)).op ≫ G.map (homOfLE hle).op := by
        rw [← G.map_comp, ← G.map_comp]
        rfl
      rw [hmap, ← Category.assoc, hfacU]
      dsimp [subCone]
      rw [Category.assoc, ← G.map_comp]
      rfl
    · have hfacU := (hl u hu).fac (subCone s u) (.pair i j hlt)
      have hfacV := (hl v hv).fac (subCone s v) (.pair i j hlt)
      rw [basisSheafCone_π_pair] at hfacU
      rw [hfacV, basisSheafCone_π_pair, Category.assoc]
      have hle : (⟨(β v i : L) ⊓ (β v j : L),
            IsLatticeBasis.inf_mem (β v i).2 (β v j).2⟩ : ↥B) ≤
          ⟨(β u i : L) ⊓ (β u j : L),
            IsLatticeBasis.inf_mem (β u i).2 (β u j).2⟩ :=
        inf_le_inf (inf_le_inf_right _ hvu) (inf_le_inf_right _ hvu)
      have hmap : G.map (homOfLE hvu).op ≫
          G.map (homOfLE (show (⟨(β v i : L) ⊓ (β v j : L), _⟩ : ↥B) ≤ v from
            inf_le_left.trans inf_le_left)).op =
          G.map (homOfLE (show (⟨(β u i : L) ⊓ (β u j : L), _⟩ : ↥B) ≤ u from
            inf_le_left.trans inf_le_left)).op ≫ G.map (homOfLE hle).op := by
        rw [← G.map_comp, ← G.map_comp]
        rfl
      rw [hmap, ← Category.assoc, hfacU]
      dsimp [subCone]
      rw [Category.assoc, ← G.map_comp]
      rfl
  let extCone (s : Cone (basisPresheafDiag B G α)) :
      Cone (StructuredArrow.proj (op x) (inclusionOp B) ⋙ G) :=
    { pt := s.pt
      π :=
        { app := fun f ↦
            (hl f.right.unop (basisStructuredArrow_hom_le B f)).lift (subCone s f.right.unop)
          naturality := by
            intro f g φ
            dsimp
            rw [Category.id_comp]
            exact (hl_lift_nat s (basisStructuredArrow_hom_le B f)
              (basisStructuredArrow_hom_le B g) (leOfHom φ.right.unop)).symm } }
  have hsing_lift : ∀ (s : Cone (basisPresheafDiag B G α)) (i : Fin n),
      (hl (α i) (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))).lift
        (subCone s (α i)) = s.π.app (.sing i) := by
    intro s i
    have hle : (α i : L) ≤ x := Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)
    have hsing_eq : ∀ j : Fin n,
        (hl (α i) hle).lift (subCone s (α i)) ≫
          (basisSheafCone B G (β (α i)) (hβ (α i) hle)).π.app (.sing j) =
        s.π.app (.sing i) ≫
          (basisSheafCone B G (β (α i)) (hβ (α i) hle)).π.app (.sing j) := by
      intro j
      have hfac := (hl (α i) hle).fac (subCone s (α i)) (.sing j)
      rw [hfac, basisSheafCone_π_sing]
      dsimp [subCone]
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hw := s.w (SheafDiagHom.singPairLeft hij)
        have hw' := s.w (SheafDiagHom.singPairRight hij)
        rw [basisPresheafDiag_map_singPairLeft] at hw
        rw [basisPresheafDiag_map_singPairRight] at hw'
        symm
        rw [hw, ← hw']
      · symm
        congr 2
      · have hw := s.w (SheafDiagHom.singPairRight hij)
        have hw' := s.w (SheafDiagHom.singPairLeft hij)
        rw [basisPresheafDiag_map_singPairRight] at hw
        rw [basisPresheafDiag_map_singPairLeft] at hw'
        have hcomm_le :
            (⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).2 (α j).2⟩ : ↥B) ≤
              ⟨(α j : L) ⊓ (α i : L), IsLatticeBasis.inf_mem (α j).2 (α i).2⟩ :=
          le_of_eq (Subtype.ext (inf_comm _ _))
        have h1 : G.map (homOfLE (show β (α i) j ≤ α i from inf_le_left)).op =
            G.map (homOfLE (show (⟨(α j : L) ⊓ (α i : L), _⟩ : ↥B) ≤ α i from
              inf_le_right)).op ≫ G.map (homOfLE hcomm_le).op := by
          rw [← G.map_comp]; rfl
        have h2 : G.map (homOfLE (show (⟨(α j : L) ⊓ (α i : L), _⟩ : ↥B) ≤ α j from
              inf_le_left)).op ≫ G.map (homOfLE hcomm_le).op =
            G.map (homOfLE (show β (α i) j ≤ α j from inf_le_right)).op := by
          rw [← G.map_comp]; rfl
        symm
        rw [h1, ← Category.assoc, hw, ← hw', Category.assoc, h2]
    apply (hl (α i) hle).hom_ext
    rintro (j | ⟨j, l, hlt⟩)
    · exact hsing_eq j
    · have hsw := (basisSheafCone B G (β (α i)) (hβ (α i) hle)).w (SheafDiagHom.singPairLeft hlt)
      rw [← hsw, ← Category.assoc, hsing_eq j, Category.assoc]
  let m : ∀ (s : Cone (basisPresheafDiag B G α)),
      s.pt ⟶ (basisRan B G).obj (op x) :=
    fun s ↦ basisRanLift B G (extCone s)
  refine IsLimit.mk m (fun s k ↦ ?_) (fun s f hf ↦ ?_)
  · cases k with
    | sing i =>
        rw [basisRanCoverCone_π_sing]
        change basisRanLift B G (extCone s) ≫ basisRanProj B G (α i) _ = _
        rw [basisRanLift_comp_proj]
        exact hsing_lift s i
    | pair i j hlt =>
        rw [basisRanCoverCone_π_pair]
        rw [← basisRanProj_w B G
          (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))
          (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))
          (show (⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).2 (α j).2⟩ : ↥B) ≤ α i
            from inf_le_left)]
        have hsing_i : m s ≫
            basisRanProj B G (α i)
              (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)) =
            s.π.app (.sing i) := by
          change basisRanLift B G (extCone s) ≫ basisRanProj B G (α i) _ = _
          rw [basisRanLift_comp_proj]
          exact hsing_lift s i
        rw [← Category.assoc, hsing_i]
        have hw := s.w (SheafDiagHom.singPairLeft hlt)
        rw [basisPresheafDiag_map_singPairLeft] at hw
        exact hw
  · apply basisRan_hom_ext B G
    intro u hu
    change f ≫ basisRanProj B G u hu = basisRanLift B G (extCone s) ≫ basisRanProj B G u hu
    rw [basisRanLift_comp_proj]
    dsimp [extCone]
    apply (hl u hu).hom_ext
    rintro (i | ⟨i, j, hlt⟩)
    · rw [(hl u hu).fac, basisSheafCone_π_sing]
      dsimp [subCone]
      have hmi := hf (.sing i)
      rw [basisRanCoverCone_π_sing] at hmi
      have hcomp_u : (f ≫ basisRanProj B G u hu) ≫
          G.map (homOfLE (show β u i ≤ u from inf_le_left)).op =
          f ≫ basisRanProj B G (β u i) ((inf_le_left : (β u i : L) ≤ u.1).trans hu) := by
        rw [Category.assoc, basisRanProj_w B G hu _ (show β u i ≤ u from inf_le_left)]
      have hcomp_a : f ≫ basisRanProj B G (β u i) ((inf_le_left : (β u i : L) ≤ u.1).trans hu) =
          (f ≫ basisRanProj B G (α i)
            (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i))) ≫
            G.map (homOfLE (show β u i ≤ α i from inf_le_right)).op := by
        rw [Category.assoc, basisRanProj_w B G _ _ (show β u i ≤ α i from inf_le_right)]
      rw [hcomp_u, hcomp_a, hmi]
    · rw [(hl u hu).fac, basisSheafCone_π_pair]
      dsimp [subCone]
      have hmij := hf (.pair i j hlt)
      rw [basisRanCoverCone_π_pair] at hmij
      let buij : ↥B := ⟨(β u i : L) ⊓ (β u j : L), IsLatticeBasis.inf_mem (β u i).2 (β u j).2⟩
      let aij : ↥B := ⟨(α i : L) ⊓ (α j : L), IsLatticeBasis.inf_mem (α i).2 (α j).2⟩
      have hbu_le : buij ≤ u := inf_le_left.trans inf_le_left
      have hba_le : buij ≤ aij := inf_le_inf inf_le_right inf_le_right
      have hpair_u : (f ≫ basisRanProj B G u hu) ≫ G.map (homOfLE hbu_le).op =
          (f ≫ basisRanProj B G aij
            (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))) ≫
          G.map (homOfLE hba_le).op := by
        rw [Category.assoc, basisRanProj_w B G hu ((inf_le_left.trans inf_le_left).trans hu) hbu_le,
          Category.assoc, basisRanProj_w B G
            (inf_le_left.trans (Finset.le_sup (f := fun k ↦ (α k : L)) (Finset.mem_univ i)))
            ((inf_le_left.trans inf_le_left).trans hu) hba_le]
      rw [hpair_u, hmij]

/-- Isomorphism form of `coverLemma` (`categorytheory.tex`, Lemma 4):
`(basisRan B G).obj (op (⨆ i, α i)) ≅ limit (basisPresheafDiag B G α)`. -/
noncomputable def basisRanCoverIso (G : (↥B)ᵒᵖ ⥤ C) (hG : IsBasisSheaf B G)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G]
    {n : ℕ} (α : Fin n → ↥B) [HasLimit (basisPresheafDiag B G α)] :
    (basisRan B G).obj (op (Finset.univ.sup fun i ↦ (α i : L))) ≅
      limit (basisPresheafDiag B G α) :=
  IsLimit.conePointUniqueUpToIso (isLimitBasisRanCoverCone B G hG α) (limit.isLimit _)

private lemma sup_append_eq {L' : Type u} [SemilatticeSup L'] [OrderBot L']
    {n m : ℕ} (β : Fin n → L') (γ : Fin m → L') :
    Finset.univ.sup (Fin.append β γ) = Finset.univ.sup β ⊔ Finset.univ.sup γ := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (sup_le (Finset.sup_le fun i _ ↦ ?_)
    (Finset.sup_le fun j _ ↦ ?_))
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      exact (Finset.le_sup (f := β) (Finset.mem_univ i)).trans le_sup_left
    · rw [Fin.append_right]
      exact (Finset.le_sup (f := γ) (Finset.mem_univ j)).trans le_sup_right
  · calc
      β i = Fin.append β γ (Fin.castAdd m i) := (Fin.append_left β γ i).symm
      _ ≤ Finset.univ.sup (Fin.append β γ) :=
          Finset.le_sup (f := Fin.append β γ) (Finset.mem_univ (Fin.castAdd m i))
  · calc
      γ j = Fin.append β γ (Fin.natAdd n j) := (Fin.append_right β γ j).symm
      _ ≤ Finset.univ.sup (Fin.append β γ) :=
          Finset.le_sup (f := Fin.append β γ) (Finset.mem_univ (Fin.natAdd n j))

/-- `lemma1` (`categorytheory.tex`, Theorem 1): the pointwise right Kan extension
`Order.basisRan B G` of any basis sheaf `G : (↥B)ᵒᵖ ⥤ C` is a lattice sheaf on `L`. -/
theorem isLatticeSheaf_basisRan (G : (↥B)ᵒᵖ ⥤ C) (hG : IsBasisSheaf B G)
    [Functor.HasPointwiseRightKanExtension (inclusionOp B) G] :
    IsLatticeSheaf (basisRan B G) := by
  rw [isLatticeSheaf_iff_terminal_and_isPullback]
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hbot : (Finset.univ.sup fun i : Fin 0 ↦ ((Fin.elim0 i : ↥B) : L)) = ⊥ := by simp
    have hlim := isLimitBasisRanCoverCone B G hG (Fin.elim0 : Fin 0 → ↥B)
    have hiso : (basisRan B G).obj (op ⊥) ≅ (basisRanCoverCone B G (Fin.elim0 : Fin 0 → ↥B)).pt :=
      (basisRan B G).mapIso (eqToIso (congrArg op hbot.symm))
    have hterm_pt : IsTerminal (basisRanCoverCone B G (Fin.elim0 : Fin 0 → ↥B)).pt :=
      IsTerminal.ofUniqueHom
        (fun X ↦ hlim.lift
          { pt := X
            π :=
              { app := fun k ↦ match k with | .sing i => i.elim0 | .pair i _ _ => i.elim0
                naturality := fun k ↦
                  match k with | .sing i => i.elim0 | .pair i _ _ => i.elim0 } })
        (fun X m ↦ hlim.hom_ext fun k ↦
          match k with | .sing i => i.elim0 | .pair i _ _ => i.elim0)
    exact ⟨IsTerminal.ofIso hterm_pt hiso.symm⟩
  · rcases IsLatticeBasis.exists_sup_eq (B := B) x with ⟨n, β, rfl⟩
    rcases IsLatticeBasis.exists_sup_eq (B := B) y with ⟨m, γ, rfl⟩
    let x : L := Finset.univ.sup fun i ↦ (β i : L)
    let y : L := Finset.univ.sup fun j ↦ (γ j : L)
    let δ : Fin (n + m) → ↥B := Fin.append β γ
    have hδ : (Finset.univ.sup fun k ↦ (δ k : L)) = x ⊔ y := by
      have hsub : (fun k ↦ (δ k : L)) = Fin.append (fun i ↦ (β i : L)) (fun j ↦ (γ j : L)) := by
        funext k
        exact Fin.addCases (fun i ↦ by simp [δ]) (fun j ↦ by simp [δ]) k
      rw [hsub]
      exact sup_append_eq (fun i ↦ (β i : L)) (fun j ↦ (γ j : L))
    have hlδ := isLimitBasisRanCoverCone B G hG δ
    have hlβ := isLimitBasisRanCoverCone B G hG β
    have hlγ := isLimitBasisRanCoverCone B G hG γ
    have hcomm :
        (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
          (basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op =
        (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op ≫
          (basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op := by
      rw [← (basisRan B G).map_comp, ← (basisRan B G).map_comp]
      rfl
    have hδ_cases : ∀ k : Fin (n + m),
        (∃ i : Fin n, Fin.castAdd m i = k) ∨ (∃ j : Fin m, Fin.natAdd n j = k) := by
      intro k
      by_cases hk : (k : ℕ) < n
      · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
      · have hge : n ≤ (k : ℕ) := Nat.le_of_not_lt hk
        have hlt : (k : ℕ) - n < m := by omega
        exact Or.inr ⟨⟨(k : ℕ) - n, hlt⟩, Fin.ext (by simp [Nat.add_sub_cancel' hge])⟩
    have hδ_le_x : ∀ {k : Fin (n + m)} {i : Fin n} (hik : Fin.castAdd m i = k),
        (δ k : L) ≤ x := by
      intro k i hik
      have h1 : δ k = β i := by
        subst hik
        exact Fin.append_left β γ i
      rw [h1]
      exact Finset.le_sup (f := fun i' ↦ (β i' : L)) (Finset.mem_univ i)
    have hδ_le_y : ∀ {k : Fin (n + m)} {j : Fin m} (hjk : Fin.natAdd n j = k),
        (δ k : L) ≤ y := by
      intro k j hjk
      have h1 : δ k = γ j := by
        subst hjk
        exact Fin.append_right β γ j
      rw [h1]
      exact Finset.le_sup (f := fun j' ↦ (γ j' : L)) (Finset.mem_univ j)
    let toδ : (basisRan B G).obj (op (x ⊔ y)) ⟶ (basisRanCoverCone B G δ).pt :=
      (basisRan B G).map (homOfLE hδ.le).op
    let fromδ : (basisRanCoverCone B G δ).pt ⟶ (basisRan B G).obj (op (x ⊔ y)) :=
      (basisRan B G).map (homOfLE hδ.ge).op
    have hto_from : toδ ≫ fromδ = 𝟙 _ := by
      rw [← (basisRan B G).map_comp]
      exact (basisRan B G).map_id _
    let compat (s : PullbackCone
        ((basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
        ((basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op))
        (u : ↥B) (hux : u.1 ≤ x) (huy : u.1 ≤ y) :
        s.fst ≫ basisRanProj B G u hux = s.snd ≫ basisRanProj B G u huy := by
      have huxy : u.1 ≤ x ⊓ y := le_inf hux huy
      calc
        s.fst ≫ basisRanProj B G u hux
          = s.fst ≫ ((basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op ≫
              basisRanProj B G u huxy) := by
              rw [basisRan_map_comp_proj]
        _ = (s.fst ≫ (basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op) ≫
              basisRanProj B G u huxy := (Category.assoc _ _ _).symm
        _ = (s.snd ≫ (basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op) ≫
              basisRanProj B G u huxy := by rw [s.condition]
        _ = s.snd ≫ ((basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op ≫
              basisRanProj B G u huxy) := Category.assoc _ _ _
        _ = s.snd ≫ basisRanProj B G u huy := by rw [basisRan_map_comp_proj]
    let f_sing (s : PullbackCone
        ((basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
        ((basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op))
        (k : Fin (n + m)) : s.pt ⟶ G.obj (op (δ k)) :=
      if hk : (k : ℕ) < n then
        s.fst ≫ basisRanProj B G (δ k) (hδ_le_x (i := ⟨k, hk⟩) (Fin.ext rfl))
      else
        s.snd ≫ basisRanProj B G (δ k)
          (hδ_le_y (j := ⟨(k : ℕ) - n, by omega⟩)
            (Fin.ext (by simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hk)])))
    have hf_sing_x : ∀ s (k : Fin (n + m)) (hkx : (δ k : L) ≤ x),
        f_sing s k = s.fst ≫ basisRanProj B G (δ k) hkx := by
      intro s k hkx
      dsimp [f_sing]
      split_ifs with hk
      · rfl
      · exact (compat s (δ k) hkx _).symm
    have hf_sing_y : ∀ s (k : Fin (n + m)) (hky : (δ k : L) ≤ y),
        f_sing s k = s.snd ≫ basisRanProj B G (δ k) hky := by
      intro s k hky
      dsimp [f_sing]
      split_ifs with hk
      · exact compat s (δ k) _ hky
      · rfl
    let cδ (s : PullbackCone
        ((basisRan B G).map (homOfLE (inf_le_left : x ⊓ y ≤ x)).op)
        ((basisRan B G).map (homOfLE (inf_le_right : x ⊓ y ≤ y)).op)) :
        Cone (basisPresheafDiag B G δ) :=
      { pt := s.pt
        π :=
          { app
              | .sing k => f_sing s k
              | .pair k₁ k₂ _ =>
                  f_sing s k₁ ≫ G.map (homOfLE (show (⟨(δ k₁ : L) ⊓ (δ k₂ : L),
                      IsLatticeBasis.inf_mem (δ k₁).2 (δ k₂).2⟩ : ↥B) ≤ δ k₁ from
                    inf_le_left)).op
            naturality := by
              intro a b φ
              cases φ with
              | id =>
                  change 𝟙 _ ≫ _ = _ ≫ (basisPresheafDiag B G δ).map (𝟙 a)
                  rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
              | singPairLeft hlt =>
                  simp
              | singPairRight hlt =>
                  rename_i k₁ k₂
                  dsimp
                  rw [Category.id_comp]
                  let u₁₂ : ↥B := ⟨(δ k₁ : L) ⊓ (δ k₂ : L),
                    IsLatticeBasis.inf_mem (δ k₁).2 (δ k₂).2⟩
                  have h_left_x : ∀ (hux : (δ k₁ : L) ≤ x),
                      (s.fst ≫ basisRanProj B G (δ k₁) hux) ≫
                        G.map (homOfLE (show u₁₂ ≤ δ k₁ from inf_le_left)).op =
                      s.fst ≫ basisRanProj B G u₁₂ (inf_le_left.trans hux) := by
                    intro hux
                    rw [Category.assoc, basisRanProj_w B G hux _ (show u₁₂ ≤ δ k₁ from inf_le_left)]
                  have h_left_y : ∀ (huy : (δ k₁ : L) ≤ y),
                      (s.snd ≫ basisRanProj B G (δ k₁) huy) ≫
                        G.map (homOfLE (show u₁₂ ≤ δ k₁ from inf_le_left)).op =
                      s.snd ≫ basisRanProj B G u₁₂ (inf_le_left.trans huy) := by
                    intro huy
                    rw [Category.assoc, basisRanProj_w B G huy _ (show u₁₂ ≤ δ k₁ from inf_le_left)]
                  have h_right_x : ∀ (hux : (δ k₂ : L) ≤ x),
                      (s.fst ≫ basisRanProj B G (δ k₂) hux) ≫
                        G.map (homOfLE (show u₁₂ ≤ δ k₂ from inf_le_right)).op =
                      s.fst ≫ basisRanProj B G u₁₂ (inf_le_right.trans hux) := by
                    intro hux
                    rw [Category.assoc,
                      basisRanProj_w B G hux _ (show u₁₂ ≤ δ k₂ from inf_le_right)]
                  have h_right_y : ∀ (huy : (δ k₂ : L) ≤ y),
                      (s.snd ≫ basisRanProj B G (δ k₂) huy) ≫
                        G.map (homOfLE (show u₁₂ ≤ δ k₂ from inf_le_right)).op =
                      s.snd ≫ basisRanProj B G u₁₂ (inf_le_right.trans huy) := by
                    intro huy
                    rw [Category.assoc,
                      basisRanProj_w B G huy _ (show u₁₂ ≤ δ k₂ from inf_le_right)]
                  rcases hδ_cases k₁ with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;>
                    rcases hδ_cases k₂ with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
                  · rw [hf_sing_x s k₁ (hδ_le_x hi₁), hf_sing_x s k₂ (hδ_le_x hi₂),
                      h_left_x _, h_right_x _]
                  · rw [hf_sing_x s k₁ (hδ_le_x hi₁), hf_sing_y s k₂ (hδ_le_y hj₂),
                      h_left_x _, h_right_y _]
                    exact compat s u₁₂ (inf_le_left.trans (hδ_le_x hi₁))
                      (inf_le_right.trans (hδ_le_y hj₂))
                  · rw [hf_sing_y s k₁ (hδ_le_y hj₁), hf_sing_x s k₂ (hδ_le_x hi₂),
                      h_left_y _, h_right_x _]
                    exact (compat s u₁₂ (inf_le_right.trans (hδ_le_x hi₂))
                      (inf_le_left.trans (hδ_le_y hj₁))).symm
                  · rw [hf_sing_y s k₁ (hδ_le_y hj₁), hf_sing_y s k₂ (hδ_le_y hj₂),
                      h_left_y _, h_right_y _] } }
    have hfst_sing : ∀ s (i : Fin n),
        ((hlδ.lift (cδ s) ≫ fromδ) ≫
          (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op) ≫
            (basisRanCoverCone B G β).π.app (.sing i) =
          s.fst ≫ (basisRanCoverCone B G β).π.app (.sing i) := by
      intro s i
      rw [basisRanCoverCone_π_sing]
      have hbi : δ (Fin.castAdd m i) = β i := Fin.append_left β γ i
      have hle_i : (β i : L) ≤ x := Finset.le_sup (f := fun i' ↦ (β i' : L)) (Finset.mem_univ i)
      have hfac := hlδ.fac (cδ s) (.sing (Fin.castAdd m i))
      rw [basisRanCoverCone_π_sing] at hfac
      have hs' : (cδ s).π.app (.sing (Fin.castAdd m i)) =
          s.fst ≫ basisRanProj B G (δ (Fin.castAdd m i)) (hδ_le_x (i := i) rfl) := by
        dsimp [cδ, f_sing]
        split_ifs with hk
        · rfl
        · exact absurd i.isLt hk
      have hfac_cast :
          hlδ.lift (cδ s) ≫ basisRanProj B G (β i) (hle_i.trans (le_sup_left.trans hδ.ge)) =
          s.fst ≫ basisRanProj B G (β i) hle_i := by
        have h1 : hlδ.lift (cδ s) ≫
            basisRanProj B G (δ (Fin.castAdd m i))
              (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.castAdd m i))) =
            s.fst ≫ basisRanProj B G (δ (Fin.castAdd m i)) (hδ_le_x (i := i) rfl) :=
          hfac.trans hs'
        have hw1 : basisRanProj B G (δ (Fin.castAdd m i))
            (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.castAdd m i))) ≫
            G.map (homOfLE (le_of_eq hbi.symm)).op =
            basisRanProj B G (β i) (hle_i.trans (le_sup_left.trans hδ.ge)) :=
          basisRanProj_w B G _ _ (le_of_eq hbi.symm)
        have hw2 : basisRanProj B G (δ (Fin.castAdd m i)) (hδ_le_x (i := i) rfl) ≫
            G.map (homOfLE (le_of_eq hbi.symm)).op =
            basisRanProj B G (β i) hle_i :=
          basisRanProj_w B G _ _ (le_of_eq hbi.symm)
        calc
          hlδ.lift (cδ s) ≫ basisRanProj B G (β i) (hle_i.trans (le_sup_left.trans hδ.ge))
            = (hlδ.lift (cδ s) ≫
                basisRanProj B G (δ (Fin.castAdd m i))
                  (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.castAdd m i)))) ≫
                G.map (homOfLE (le_of_eq hbi.symm)).op := by
                rw [← hw1, Category.assoc]
          _ = (s.fst ≫ basisRanProj B G (δ (Fin.castAdd m i)) (hδ_le_x (i := i) rfl)) ≫
                G.map (homOfLE (le_of_eq hbi.symm)).op := by rw [h1]
          _ = s.fst ≫ basisRanProj B G (β i) hle_i := by
                rw [Category.assoc, hw2]
      change ((hlδ.lift (cδ s) ≫ fromδ) ≫
          (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op) ≫
            basisRanProj B G (β i) hle_i = _
      calc
        ((hlδ.lift (cδ s) ≫ fromδ) ≫
            (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op) ≫
              basisRanProj B G (β i) hle_i
          = hlδ.lift (cδ s) ≫
              ((basisRan B G).map (homOfLE hδ.ge).op ≫
                ((basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
                  basisRanProj B G (β i) hle_i)) := by
              simp only [Category.assoc, fromδ]
        _ = hlδ.lift (cδ s) ≫ basisRanProj B G (β i) (hle_i.trans (le_sup_left.trans hδ.ge)) := by
              rw [basisRan_map_comp_proj, basisRan_map_comp_proj]
        _ = s.fst ≫ basisRanProj B G (β i) hle_i := hfac_cast
    have hsnd_sing : ∀ s (j : Fin m),
        ((hlδ.lift (cδ s) ≫ fromδ) ≫
          (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op) ≫
            (basisRanCoverCone B G γ).π.app (.sing j) =
          s.snd ≫ (basisRanCoverCone B G γ).π.app (.sing j) := by
      intro s j
      rw [basisRanCoverCone_π_sing]
      have hgj : δ (Fin.natAdd n j) = γ j := Fin.append_right β γ j
      have hle_j : (γ j : L) ≤ y := Finset.le_sup (f := fun j' ↦ (γ j' : L)) (Finset.mem_univ j)
      have hfac := hlδ.fac (cδ s) (.sing (Fin.natAdd n j))
      rw [basisRanCoverCone_π_sing] at hfac
      have hs' : (cδ s).π.app (.sing (Fin.natAdd n j)) =
          s.snd ≫ basisRanProj B G (δ (Fin.natAdd n j)) (hδ_le_y (j := j) rfl) := by
        dsimp [cδ, f_sing]
        split_ifs with hk
        · have : n ≤ (Fin.natAdd n j : ℕ) := by simp
          omega
        · rfl
      have hfac_cast :
          hlδ.lift (cδ s) ≫ basisRanProj B G (γ j) (hle_j.trans (le_sup_right.trans hδ.ge)) =
          s.snd ≫ basisRanProj B G (γ j) hle_j := by
        have h1 : hlδ.lift (cδ s) ≫
            basisRanProj B G (δ (Fin.natAdd n j))
              (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.natAdd n j))) =
            s.snd ≫ basisRanProj B G (δ (Fin.natAdd n j)) (hδ_le_y (j := j) rfl) :=
          hfac.trans hs'
        have hw1 : basisRanProj B G (δ (Fin.natAdd n j))
            (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.natAdd n j))) ≫
            G.map (homOfLE (le_of_eq hgj.symm)).op =
            basisRanProj B G (γ j) (hle_j.trans (le_sup_right.trans hδ.ge)) :=
          basisRanProj_w B G _ _ (le_of_eq hgj.symm)
        have hw2 : basisRanProj B G (δ (Fin.natAdd n j)) (hδ_le_y (j := j) rfl) ≫
            G.map (homOfLE (le_of_eq hgj.symm)).op =
            basisRanProj B G (γ j) hle_j :=
          basisRanProj_w B G _ _ (le_of_eq hgj.symm)
        calc
          hlδ.lift (cδ s) ≫ basisRanProj B G (γ j) (hle_j.trans (le_sup_right.trans hδ.ge))
            = (hlδ.lift (cδ s) ≫
                basisRanProj B G (δ (Fin.natAdd n j))
                  (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ (Fin.natAdd n j)))) ≫
                G.map (homOfLE (le_of_eq hgj.symm)).op := by
                rw [← hw1, Category.assoc]
          _ = (s.snd ≫ basisRanProj B G (δ (Fin.natAdd n j)) (hδ_le_y (j := j) rfl)) ≫
                G.map (homOfLE (le_of_eq hgj.symm)).op := by rw [h1]
          _ = s.snd ≫ basisRanProj B G (γ j) hle_j := by
                rw [Category.assoc, hw2]
      change ((hlδ.lift (cδ s) ≫ fromδ) ≫
          (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op) ≫
            basisRanProj B G (γ j) hle_j = _
      calc
        ((hlδ.lift (cδ s) ≫ fromδ) ≫
            (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op) ≫
              basisRanProj B G (γ j) hle_j
          = hlδ.lift (cδ s) ≫
              ((basisRan B G).map (homOfLE hδ.ge).op ≫
                ((basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op ≫
                  basisRanProj B G (γ j) hle_j)) := by
              simp only [Category.assoc, fromδ]
        _ = hlδ.lift (cδ s) ≫ basisRanProj B G (γ j) (hle_j.trans (le_sup_right.trans hδ.ge)) := by
              rw [basisRan_map_comp_proj, basisRan_map_comp_proj]
        _ = s.snd ≫ basisRanProj B G (γ j) hle_j := hfac_cast
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ hlδ.lift (cδ s) ≫ fromδ)
      (fun s ↦ ?_) (fun s ↦ ?_) ?_⟩⟩
    · simp only
      apply hlβ.hom_ext
      rintro (i | ⟨i, j, hlt⟩)
      · exact hfst_sing s i
      · have hsing := hfst_sing s i
        rw [basisRanCoverCone_π_sing] at hsing
        rw [basisRanCoverCone_π_pair]
        rw [← basisRanProj_w B G
          (Finset.le_sup (f := fun i' ↦ (β i' : L)) (Finset.mem_univ i))
          (inf_le_left.trans (Finset.le_sup (f := fun i' ↦ (β i' : L)) (Finset.mem_univ i)))
          (show (⟨(β i : L) ⊓ (β j : L), IsLatticeBasis.inf_mem (β i).2 (β j).2⟩ : ↥B) ≤ β i
            from inf_le_left)]
        change (((hlδ.lift (cδ s) ≫ fromδ) ≫
            (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op) ≫
              (basisRanProj B G (β i) _ ≫ _)) = _
        rw [← Category.assoc, hsing, Category.assoc]
    · simp only
      apply hlγ.hom_ext
      rintro (j | ⟨j₁, j₂, hlt⟩)
      · exact hsnd_sing s j
      · have hsing := hsnd_sing s j₁
        rw [basisRanCoverCone_π_sing] at hsing
        rw [basisRanCoverCone_π_pair]
        rw [← basisRanProj_w B G
          (Finset.le_sup (f := fun j' ↦ (γ j' : L)) (Finset.mem_univ j₁))
          (inf_le_left.trans (Finset.le_sup (f := fun j' ↦ (γ j' : L)) (Finset.mem_univ j₁)))
          (show (⟨(γ j₁ : L) ⊓ (γ j₂ : L), IsLatticeBasis.inf_mem (γ j₁).2 (γ j₂).2⟩ : ↥B) ≤ γ j₁
            from inf_le_left)]
        change (((hlδ.lift (cδ s) ≫ fromδ) ≫
            (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op) ≫
              (basisRanProj B G (γ j₁) _ ≫ _)) = _
        rw [← Category.assoc, hsing, Category.assoc]
    · intro s q hq1 hq2
      have hsing_q : ∀ k : Fin (n + m),
          (q ≫ toδ) ≫ (basisRanCoverCone B G δ).π.app (.sing k) =
            hlδ.lift (cδ s) ≫ (basisRanCoverCone B G δ).π.app (.sing k) := by
        intro k
        rw [hlδ.fac, basisRanCoverCone_π_sing]
        dsimp [cδ, f_sing]
        split_ifs with hk
        · have hk_le : (δ k : L) ≤ x := hδ_le_x (i := ⟨k, hk⟩) (Fin.ext rfl)
          calc
            (q ≫ toδ) ≫
                basisRanProj B G (δ k)
                  (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ k))
              = q ≫ ((basisRan B G).map (homOfLE hδ.le).op ≫
                  basisRanProj B G (δ k)
                    (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ k))) :=
                  Category.assoc _ _ _
            _ = q ≫ basisRanProj B G (δ k) (hk_le.trans le_sup_left) := by
                  rw [basisRan_map_comp_proj]
            _ = q ≫ ((basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op ≫
                  basisRanProj B G (δ k) hk_le) := by
                  rw [basisRan_map_comp_proj]
            _ = (q ≫ (basisRan B G).map (homOfLE (le_sup_left : x ≤ x ⊔ y)).op) ≫
                  basisRanProj B G (δ k) hk_le := (Category.assoc _ _ _).symm
            _ = s.fst ≫ basisRanProj B G (δ k) hk_le := by rw [hq1]
        · have hk_le : (δ k : L) ≤ y := hδ_le_y (j := ⟨(k : ℕ) - n, by omega⟩)
            (Fin.ext (by simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hk)]))
          calc
            (q ≫ toδ) ≫
                basisRanProj B G (δ k)
                  (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ k))
              = q ≫ ((basisRan B G).map (homOfLE hδ.le).op ≫
                  basisRanProj B G (δ k)
                    (Finset.le_sup (f := fun k' ↦ (δ k' : L)) (Finset.mem_univ k))) :=
                  Category.assoc _ _ _
            _ = q ≫ basisRanProj B G (δ k) (hk_le.trans le_sup_right) := by
                  rw [basisRan_map_comp_proj]
            _ = q ≫ ((basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op ≫
                  basisRanProj B G (δ k) hk_le) := by
                  rw [basisRan_map_comp_proj]
            _ = (q ≫ (basisRan B G).map (homOfLE (le_sup_right : y ≤ x ⊔ y)).op) ≫
                  basisRanProj B G (δ k) hk_le := (Category.assoc _ _ _).symm
            _ = s.snd ≫ basisRanProj B G (δ k) hk_le := by rw [hq2]
      have hqt : q ≫ toδ = hlδ.lift (cδ s) := by
        apply hlδ.hom_ext
        rintro (k | ⟨k₁, k₂, hlt⟩)
        · exact hsing_q k
        · have hsw := (basisRanCoverCone B G δ).w (SheafDiagHom.singPairLeft hlt)
          calc
            (q ≫ toδ) ≫ (basisRanCoverCone B G δ).π.app (.pair k₁ k₂ hlt)
              = (q ≫ toδ) ≫ ((basisRanCoverCone B G δ).π.app (.sing k₁) ≫
                  (basisPresheafDiag B G δ).map (SheafDiagHom.singPairLeft hlt)) := by
                  rw [hsw]
            _ = ((q ≫ toδ) ≫ (basisRanCoverCone B G δ).π.app (.sing k₁)) ≫
                  (basisPresheafDiag B G δ).map (SheafDiagHom.singPairLeft hlt) :=
                  (Category.assoc _ _ _).symm
            _ = (hlδ.lift (cδ s) ≫ (basisRanCoverCone B G δ).π.app (.sing k₁)) ≫
                  (basisPresheafDiag B G δ).map (SheafDiagHom.singPairLeft hlt) := by
                  rw [hsing_q k₁]
            _ = hlδ.lift (cδ s) ≫ ((basisRanCoverCone B G δ).π.app (.sing k₁) ≫
                  (basisPresheafDiag B G δ).map (SheafDiagHom.singPairLeft hlt)) :=
                  Category.assoc _ _ _
            _ = hlδ.lift (cδ s) ≫ (basisRanCoverCone B G δ).π.app (.pair k₁ k₂ hlt) := by
                  rw [hsw]
      calc
        q = q ≫ (toδ ≫ fromδ) := by rw [hto_from, Category.comp_id]
        _ = (q ≫ toδ) ≫ fromδ := (Category.assoc _ _ _).symm
        _ = hlδ.lift (cδ s) ≫ fromδ := by rw [hqt]

end CoverLimitAndComparison

end Papers.arxiv_2212_02902
