module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingLogicModel

import TauCeti.ModelTheory.Semantics
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Internal Quotient Group and Fundamental Domain for `tilingBaseTheory`

Extracts the internal quotient group (`Grp`, `grpAddCommGroup`), internal quotient homomorphism
(`piM`, `piM_surjective`, `piM_kerBasis`, `piM_ker_span`), and internal fundamental domain
(`memDSet`, `memD_isFundamentalDomain`) from any model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$.

## Main declarations

- `Papers.arxiv_2211_07140.grpAddCommGroup`, `Papers.arxiv_2211_07140.piM`,
  `Papers.arxiv_2211_07140.piM_surjective`, `Papers.arxiv_2211_07140.piM_kerBasis`,
  `Papers.arxiv_2211_07140.piM_ker_span`: internal quotient group and kernel characterization.
- `Papers.arxiv_2211_07140.memDSet`, `Papers.arxiv_2211_07140.memD_isFundamentalDomain`,
  `Papers.arxiv_2211_07140.castVec_mem_memDSet`: internal fundamental domain.
- `Papers.arxiv_2211_07140.realize_addGrpT`, `Papers.arxiv_2211_07140.realize_grpTerm`,
  `Papers.arxiv_2211_07140.realize_piT_val`, `Papers.arxiv_2211_07140.realize_memDF_iff`:
  term and predicate realization lemmas for quotient-group and fundamental-domain syntax.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): quotient homomorphism
    and fundamental-domain semantics inside models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language

namespace Papers.arxiv_2211_07140

/-! ### Private Realization Helpers -/

section Helpers

private lemma realize_base_mem {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {σ : (TilingLang d).Sentence} (hσ : σ ∈ tilingBaseTheory d π hD) :
    M' ⊨ σ :=
  @Theory.Model.realize_of_mem (TilingLang d) M' _ (tilingBaseTheory d π hD) hM σ hσ

private lemma realize_rel1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 1) (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 1 R ![t]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R ![t.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R (fun i ↦ (![t] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i; rfl

private lemma realize_fun0 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 0) :
    (@Term.func (TilingLang d) α 0 f Fin.elim0).realize w =
      Structure.funMap (L := TilingLang d) f Fin.elim0 := by
  change Structure.funMap (L := TilingLang d) f
      (fun i ↦ (Fin.elim0 i : (TilingLang d).Term α).realize w) = _
  congr 1; ext i; exact Fin.elim0 i

private lemma realize_fun1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 1) (t : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 1 f ![t]).realize w =
      Structure.funMap (L := TilingLang d) f ![t.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t] i).realize w) = _
  congr 1; ext i; fin_cases i; rfl

private lemma realize_fun2 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 2) (t₁ t₂ : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 2 f ![t₁, t₂]).realize w =
      Structure.funMap (L := TilingLang d) f ![t₁.realize w, t₂.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t₁, t₂] i).realize w) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_isIntF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isIntF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isInt ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isInt t

private lemma realize_isZVecF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isZVecF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isZVec ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isZVec t

private lemma realize_isGrpF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isGrpF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isGrp ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isGrp t

private lemma realize_memDF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (memDF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .memD ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .memD t

private lemma realize_zeroGrpT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') :
    (zeroGrpT (d := d)).realize w = Structure.funMap (L := TilingLang d) .zeroGrp Fin.elim0 :=
  realize_fun0 w .zeroGrp

private lemma realize_negGrpT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) :
    (negGrpT t).realize w = Structure.funMap (L := TilingLang d) .negGrp ![t.realize w] :=
  realize_fun1 w .negGrp t

private lemma realize_addGrpT_raw {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) :
    (addGrpT t₁ t₂).realize w =
      Structure.funMap (L := TilingLang d) .addGrp ![t₁.realize w, t₂.realize w] :=
  realize_fun2 w .addGrp t₁ t₂

private lemma realize_piT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) :
    (piT t).realize w = Structure.funMap (L := TilingLang d) .pi ![t.realize w] :=
  realize_fun1 w .pi t

end Helpers

/-! ### Internal Quotient Group, Homomorphism, and Fundamental Domain -/

section QuotientGroup

private def grpZero {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    Grp d M' :=
  ⟨Structure.funMap (L := TilingLang d) .zeroGrp Fin.elim0, by
    have h := realize_base_mem hM (σ := isGrpF zeroGrpT)
      (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
    change (isGrpF (d := d) zeroGrpT).Realize default default at h
    rw [realize_isGrpF, realize_zeroGrpT] at h
    exact h⟩

private def grpNeg {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a : Grp d M') : Grp d M' :=
  ⟨Structure.funMap (L := TilingLang d) .negGrp ![a.val], by
    have h := realize_base_mem hM (σ := ∀' (isGrpF (bv0 (n := 0)) ⟹ isGrpF (negGrpT bv0)))
      (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
    have ha := (Sentence.realize_alls _).mp h ![a.val]
    rw [BoundedFormula.realize_imp, realize_isGrpF, realize_isGrpF,
      realize_negGrpT, realize_bv0] at ha
    exact ha a.mem⟩

private def grpAdd {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : Grp d M') : Grp d M' :=
  ⟨Structure.funMap (L := TilingLang d) .addGrp ![a.val, b.val], by
    have h := realize_base_mem hM
      (σ := ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ isGrpF (addGrpT bv0 bv1)))
      (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
    have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isGrpF, realize_isGrpF,
      realize_isGrpF, realize_addGrpT_raw, realize_bv0, realize_bv1] at hab
    exact hab a.mem b.mem⟩

/-- Abelian group structure on `Grp d M'` for any `M' ⊨ tilingBaseTheory d π hD`. -/
@[instance_reducible]
noncomputable def grpAddCommGroup {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    AddCommGroup (Grp d M') :=
  let _ : Zero (Grp d M') := ⟨grpZero hM⟩
  let _ : Neg (Grp d M') := ⟨grpNeg hM⟩
  let _ : Add (Grp d M') := ⟨grpAdd hM⟩
  { AddGroup.ofLeftAxioms
      (fun a b c ↦ Grp.ext <| by
        have h := realize_base_mem hM
          (σ := ∀' ∀' ∀' (isGrpF (bv0 (n := 2)) ⟹ isGrpF bv1 ⟹ isGrpF bv2 ⟹
            (addGrpT (addGrpT bv0 bv1) bv2 =' addGrpT bv0 (addGrpT bv1 bv2))))
          (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
        have habc := (Sentence.realize_alls _).mp h ![a.val, b.val, c.val]
        simp only [BoundedFormula.realize_imp, realize_isGrpF, BoundedFormula.realize_bdEqual,
          realize_addGrpT_raw, realize_bv0, realize_bv1, realize_bv2] at habc
        exact habc a.mem b.mem c.mem)
      (fun a ↦ Grp.ext <| by
        have h := realize_base_mem hM
          (σ := ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT zeroGrpT bv0 =' bv0)))
          (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
        have ha := (Sentence.realize_alls _).mp h ![a.val]
        simp only [BoundedFormula.realize_imp, realize_isGrpF, BoundedFormula.realize_bdEqual,
          realize_addGrpT_raw, realize_zeroGrpT, realize_bv0] at ha
        exact ha a.mem)
      (fun a ↦ Grp.ext <| by
        have h := realize_base_mem hM
          (σ := ∀' (isGrpF (bv0 (n := 0)) ⟹ (addGrpT (negGrpT bv0) bv0 =' zeroGrpT)))
          (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
        have ha := (Sentence.realize_alls _).mp h ![a.val]
        simp only [BoundedFormula.realize_imp, realize_isGrpF, BoundedFormula.realize_bdEqual,
          realize_addGrpT_raw, realize_negGrpT, realize_zeroGrpT, realize_bv0] at ha
        exact ha a.mem) with
    add_comm := fun a b ↦ Grp.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' (isGrpF (bv0 (n := 1)) ⟹ isGrpF bv1 ⟹ (addGrpT bv0 bv1 =' addGrpT bv1 bv0)))
        (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
      have hab := (Sentence.realize_alls _).mp h ![a.val, b.val]
      simp only [BoundedFormula.realize_imp, realize_isGrpF, BoundedFormula.realize_bdEqual,
        realize_addGrpT_raw, realize_bv0, realize_bv1] at hab
      exact hab a.mem b.mem }

theorem realize_zeroGrpT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    (zeroGrpT (d := d)).realize w = (0 : Grp d M').val := by
  intro _
  rw [realize_zeroGrpT]
  rfl

theorem realize_negGrpT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) (g : Grp d M')
    (hg : t.realize w = g.val) :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    (negGrpT t).realize w = (-g).val := by
  intro _
  rw [realize_negGrpT, hg]
  rfl

theorem realize_addGrpT {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) (g₁ g₂ : Grp d M')
    (h₁ : t₁.realize w = g₁.val) (h₂ : t₂.realize w = g₂.val) :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    (addGrpT t₁ t₂).realize w = (g₁ + g₂).val := by
  intro _
  rw [realize_addGrpT_raw, h₁, h₂]
  rfl

theorem realize_isGrpF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isGrpF t).Realize v xs ↔ ∃ g : Grp d M', t.realize (Sum.elim v xs) = g.val := by
  rw [realize_isGrpF]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ g.mem⟩

private def piMFn {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (v : ZVec d M') : Grp d M' :=
  ⟨Structure.funMap (L := TilingLang d) .pi ![v.val], by
    have h := realize_base_mem hM (σ := ∀' (isZVecF (bv0 (n := 0)) ⟹ isGrpF (piT bv0)))
      (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
    have hv := (Sentence.realize_alls _).mp h ![v.val]
    rw [BoundedFormula.realize_imp, realize_isZVecF, realize_isGrpF,
      realize_piT, realize_bv0] at hv
    exact hv v.mem⟩

/-- Internal quotient homomorphism `π^M' : ZVec d M' →+ Grp d M'`. -/
noncomputable def piM {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    @AddMonoidHom (ZVec d M') (Grp d M') (zvecAddCommGroup hM).toAddZero
      (grpAddCommGroup hM).toAddZero :=
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  { toFun := piMFn hM
    map_zero' := Grp.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
          (piT (vecAddT bv0 bv1) =' addGrpT (piT bv0) (piT bv1))))
        (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
      let z0 := (0 : ZVec d M').val
      have h00 := (Sentence.realize_alls _).mp h ![z0, z0]
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isZVecF, realize_isZVecF,
        BoundedFormula.realize_bdEqual] at h00
      have hpi := h00 (0 : ZVec d M').mem (0 : ZVec d M').mem
      have hadd := realize_vecAddT hM (Sum.elim Empty.elim ![z0, z0])
        (bv0 (n := 1)) bv1 0 0 rfl rfl
      dsimp only at hadd
      rw [zero_add] at hadd
      rw [realize_piT, hadd, realize_addGrpT_raw, realize_piT, realize_piT,
        realize_bv0, realize_bv1] at hpi
      have hp0 : piMFn hM 0 + piMFn hM 0 = 0 + piMFn hM 0 := by
        rw [zero_add]
        exact Grp.ext hpi.symm
      exact congrArg Grp.val (add_right_cancel hp0)
    map_add' := fun u v ↦ Grp.ext <| by
      have h := realize_base_mem hM
        (σ := ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
          (piT (vecAddT bv0 bv1) =' addGrpT (piT bv0) (piT bv1))))
        (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
      have huv := (Sentence.realize_alls _).mp h ![u.val, v.val]
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isZVecF, realize_isZVecF,
        BoundedFormula.realize_bdEqual] at huv
      have hpi := huv u.mem v.mem
      have hadd := realize_vecAddT hM (Sum.elim Empty.elim ![u.val, v.val])
        (bv0 (n := 1)) bv1 u v rfl rfl
      rw [realize_piT, hadd, realize_addGrpT_raw, realize_piT, realize_piT,
        realize_bv0, realize_bv1] at hpi
      exact hpi }

theorem realize_piT_val {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t : (TilingLang d).Term α) (v : ZVec d M')
    (hv : t.realize w = v.val) :
    (piT t).realize w = (piM hM v).val := by
  rw [realize_piT, hv]
  rfl

theorem piM_surjective {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    Surjective (piM hM) := by
  intro g
  have h := realize_base_mem hM
    (σ := ∀' (isGrpF (bv0 (n := 0)) ⟹ ∃' (isZVecF (bv1 (n := 0)) ⊓ (piT bv1 =' bv0))))
    (grpAxioms_subset π hD (by rw [grpAxioms_def]; simp))
  have hg := (Sentence.realize_alls _).mp h ![g.val]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isGrpF, realize_isZVecF, BoundedFormula.realize_bdEqual, realize_piT,
    realize_bv0, realize_bv1] at hg
  obtain ⟨v, hv, hpi⟩ := hg g.mem
  exact ⟨⟨v, hv⟩, Grp.ext hpi⟩

theorem piM_kerBasis {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (l : Fin (kerRank π)) :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    piM hM (castVec hM (kerBasis π l)) = 0 := by
  intro _
  have hmem : (piT (vecTerm (kerBasis π l)) =' zeroGrpT) ∈ tilingBaseTheory d π hD :=
    .inr (.inl (.inl ⟨l, rfl⟩))
  have h := realize_base_mem hM hmem
  change (piT (vecTerm (kerBasis π l)) =' zeroGrpT).Realize default default at h
  rw [BoundedFormula.realize_bdEqual, realize_piT, realize_zeroGrpT, realize_vecTerm hM] at h
  exact Grp.ext h

theorem piM_ker_span {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {v : ZVec d M'} :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    piM hM v = 0 →
      ∃ c : Fin (kerRank π) → ZRing d M',
        v = ∑ l : Fin (kerRank π), zvecSmul hM (c l) (castVec hM (kerBasis π l)) := by
  intro _ _ hpi0
  let θ : (TilingLang d).BoundedFormula Empty 1 :=
    isZVecF (bv0 (n := 0)) ⟹ (piT bv0 =' zeroGrpT) ⟹
      exsLoop (kerRank π) (n := 1)
        (listConj (List.ofFn fun l : Fin (kerRank π) ↦ isIntF (bvTerm (Fin.natAdd 1 l))) ⊓
          (bvTerm (Fin.castAdd (kerRank π) 0) ='
            vecSumT fun l ↦
              vecSmulT (bvTerm (Fin.natAdd 1 l)) (vecTerm (kerBasis π l))))
  have hmem : θ.alls ∈ tilingBaseTheory d π hD :=
    .inr (.inl (.inr (.inl rfl)))
  have h := (Sentence.realize_alls θ).mp (realize_base_mem hM hmem) ![v.val]
  dsimp only [θ] at h
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_isZVecF,
    BoundedFormula.realize_bdEqual, realize_piT, realize_zeroGrpT, realize_bv0] at h
  have hvpi : Structure.funMap (L := TilingLang d) .pi ![v.val] =
      Structure.funMap (L := TilingLang d) .zeroGrp Fin.elim0 :=
    congrArg Grp.val hpi0
  have hloop := h v.mem hvpi
  rw [realize_exsLoop] at hloop
  obtain ⟨ys, hc_int, hveq⟩ := by
    simpa only [BoundedFormula.realize_inf, realize_listConj, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_isIntF, BoundedFormula.realize_bdEqual,
      realize_bvTerm, Fin.append_right, Fin.append_left] using hloop
  let c : Fin (kerRank π) → ZRing d M' := fun l ↦ ⟨ys l, hc_int l⟩
  refine ⟨c, ZVec.ext ?_⟩
  change v.val = _ at hveq
  rw [hveq]
  exact realize_vecSumT hM (Sum.elim Empty.elim (Fin.append ![v.val] ys)) _
    (fun l ↦ zvecSmul hM (c l) (castVec hM (kerBasis π l))) fun l ↦
      realize_vecSmulT hM _ _ _ (c l) (castVec hM (kerBasis π l))
        (by simp [c, Fin.append_right])
        (realize_vecTerm hM _ (kerBasis π l))

theorem realize_grpTerm {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (u : Fin d → ℤ) :
    (grpTerm (d := d) u).realize w = (piM hM (castVec hM u)).val := by
  rw [grpTerm_def, realize_piT, realize_vecTerm hM]
  rfl

/-- Internal fundamental domain `D^M' ⊆ ZVec d M'` defined by `memD`. -/
def memDSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (_hM : M' ⊨ tilingBaseTheory d π hD) :
    Set (ZVec d M') :=
  { v | Structure.RelMap (L := TilingLang d) .memD ![v.val] }

theorem realize_memDF_iff {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} {n : ℕ} (w : α → M') (xs : Fin n → M')
    (t : (TilingLang d).Term (α ⊕ Fin n)) (v : ZVec d M')
    (hv : t.realize (Sum.elim w xs) = v.val) :
    (memDF t).Realize w xs ↔ v ∈ memDSet hM := by
  rw [realize_memDF, hv]
  rfl

theorem memD_isFundamentalDomain {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    IsFundamentalDomain (memDSet hM) (piM hM).ker := by
  intro _ _
  rw [isFundamentalDomain_def, isDirectSum_iff]
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro d₁ hd₁ l₁ hl₁ d₂ hd₂ l₂ hl₂ heq
    let θ : (TilingLang d).BoundedFormula Empty 4 :=
      memDF (bv0 (n := 3)) ⟹ memDF bv1 ⟹ isZVecF bv2 ⟹ isZVecF bv3 ⟹
        (piT bv2 =' zeroGrpT) ⟹ (piT bv3 =' zeroGrpT) ⟹
        (vecAddT bv0 bv2 =' vecAddT bv1 bv3) ⟹ ((bv0 =' bv1) ⊓ (bv2 =' bv3))
    have hmem : θ.alls ∈ tilingBaseTheory d π hD :=
      .inr (.inl (.inr (.inr (.inr (.inl rfl)))))
    have h := (Sentence.realize_alls θ).mp (realize_base_mem hM hmem)
      ![d₁.val, d₂.val, l₁.val, l₂.val]
    dsimp only [θ] at h
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_memDF,
      realize_isZVecF, BoundedFormula.realize_bdEqual, realize_piT, realize_zeroGrpT,
      realize_bv0, realize_bv1, realize_bv2, realize_bv3] at h
    have hd₁z : Structure.RelMap (L := TilingLang d) .isZVec ![d₁.val] := d₁.mem
    have hd₂z : Structure.RelMap (L := TilingLang d) .isZVec ![d₂.val] := d₂.mem
    let w : Empty ⊕ Fin 4 → M' := Sum.elim Empty.elim ![d₁.val, d₂.val, l₁.val, l₂.val]
    have h12 : (vecAddT (d := d) (bv0 (n := 3)) bv2).realize w =
        (vecAddT (d := d) (bv1 (n := 2)) bv3).realize w := by
      rw [realize_vecAddT hM w _ _ ⟨d₁.val, hd₁z⟩ l₁ rfl rfl,
        realize_vecAddT hM w _ _ ⟨d₂.val, hd₂z⟩ l₂ rfl rfl]
      exact congrArg ZVec.val heq
    obtain ⟨hd, hl⟩ := h hd₁ hd₂ l₁.mem l₂.mem
      (congrArg Grp.val (AddMonoidHom.mem_ker.mp hl₁))
      (congrArg Grp.val (AddMonoidHom.mem_ker.mp hl₂)) h12
    exact ⟨ZVec.ext hd, ZVec.ext hl⟩
  · intro v _
    let θ : (TilingLang d).BoundedFormula Empty 1 :=
      isZVecF (bv0 (n := 0)) ⟹
        ∃' ∃' (memDF (bv1 (n := 1)) ⊓ isZVecF bv2 ⊓ (piT bv2 =' zeroGrpT) ⊓
          (bv0 =' vecAddT bv1 bv2))
    have hmem : θ.alls ∈ tilingBaseTheory d π hD :=
      .inr (.inl (.inr (.inr (.inr (.inr rfl)))))
    have h := (Sentence.realize_alls θ).mp (realize_base_mem hM hmem) ![v.val]
    dsimp only [θ] at h
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_isZVecF, realize_memDF, BoundedFormula.realize_bdEqual, realize_piT,
      realize_zeroGrpT, realize_bv0, realize_bv1, realize_bv2] at h
    obtain ⟨d₁, l₁, ⟨⟨⟨hd₁, hl₁z⟩, hl₁0⟩, hveq⟩⟩ := h v.mem
    let sn : Fin 3 → M' :=
      Fin.snoc (α := fun _ ↦ M') (Fin.snoc (α := fun _ ↦ M') ![v.val] d₁) l₁
    have hs0 : sn 0 = v.val := by simp [sn]
    have hs1 : sn 1 = d₁ := by simp [sn]
    have hs2 : sn 2 = l₁ := by simp [sn]
    have hd₁' : Structure.RelMap (L := TilingLang d) .memD ![d₁] :=
      hs1 ▸ (hd₁ : Structure.RelMap (L := TilingLang d) .memD ![sn 1])
    have hl₁z' : Structure.RelMap (L := TilingLang d) .isZVec ![l₁] :=
      hs2 ▸ (hl₁z : Structure.RelMap (L := TilingLang d) .isZVec ![sn 2])
    have hl₁0' : Structure.funMap (L := TilingLang d) .pi ![l₁] =
        Structure.funMap (L := TilingLang d) .zeroGrp Fin.elim0 :=
      hs2 ▸ (hl₁0 : Structure.funMap (L := TilingLang d) .pi ![sn 2] =
        Structure.funMap (L := TilingLang d) .zeroGrp Fin.elim0)
    have hd₁z : Structure.RelMap (L := TilingLang d) .isZVec ![d₁] := by
      have hm := (Sentence.realize_alls (memDF (d := d) (bv0 (n := 0)) ⟹ isZVecF bv0)).mp
        (realize_base_mem hM (σ := ∀' (memDF (bv0 (n := 0)) ⟹ isZVecF bv0))
          (.inr (.inl (.inr (.inr (.inl rfl)))))) ![d₁]
      rw [BoundedFormula.realize_imp, realize_memDF, realize_isZVecF, realize_bv0] at hm
      exact hm hd₁'
    refine ⟨⟨d₁, hd₁z⟩, hd₁', ⟨l₁, hl₁z'⟩, Grp.ext hl₁0', ZVec.ext ?_⟩
    have hveq' : v.val = (vecAddT (d := d) (bvTerm 1) (bvTerm 2)).realize
        (Sum.elim Empty.elim sn) := hs0 ▸ hveq
    rw [hveq']
    exact (realize_vecAddT hM (Sum.elim Empty.elim sn) (bvTerm 1) (bvTerm 2)
      ⟨d₁, hd₁z⟩ ⟨l₁, hl₁z'⟩ hs1 hs2).symm

theorem castVec_mem_memDSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {v : Fin d → ℤ} (hv : v ∈ D) :
    castVec hM v ∈ memDSet hM := by
  have hmem : memDF (vecTerm v) ∈ tilingBaseTheory d π hD := .inr (.inr ⟨v, hv, rfl⟩)
  have h := realize_base_mem hM hmem
  change (memDF (d := d) (vecTerm v)).Realize default default at h
  rw [realize_memDF, realize_vecTerm hM] at h
  exact h

end QuotientGroup

end Papers.arxiv_2211_07140
