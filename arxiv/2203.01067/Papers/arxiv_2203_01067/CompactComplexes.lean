module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Driss Bennis, Juan Ramón García Rozas,
   Hanane Ouberka, Luis Oyonarte, "A new approach to projectivity in the categories of
   complexes, II", arXiv:2203.01067 (v1), https://arxiv.org/abs/2203.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Presentable.Finite
public import Papers.arxiv_2203_01067.Foundations
public import Papers.arxiv_2203_01067.HomAndFlat

import PaperLib.Algebra.Semimodule.Category
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Finitely Presentable Modules and Chain Complexes

Over an associative ring with unit `R` (without commutativity assumptions), we prove in Lean with
standard axioms that categorical finite presentability (`IsFinitelyPresentable.{u}`) in
`ChainComplex (ModuleCat.{u} R) ℤ` coincides with being a bounded chain complex of finitely
presented left `R`-modules ($\mathcal{FP}_{C(R)} = \mathscr{C}^b(\mathcal{FP}_{R\text{-Mod}})$).

## Main declarations

- `Papers.arxiv_2203_01067.isFinitelyPresentable_moduleCat_iff`:
  `IsFinitelyPresentable.{u} M ↔ Module.FinitePresentation R ↑M`.
- `Papers.arxiv_2203_01067.isFinitelyPresentable_single_chainComplex`,
  `Papers.arxiv_2203_01067.isFinitelyPresentable_chainShift_diskComplex`.
- `Papers.arxiv_2203_01067.isFinitelyPresentable_chainComplex_iff`:
  `IsFinitelyPresentable.{u} X ↔ IsBounded X ∧ ∀ n : ℤ, Module.FinitePresentation R ↑(X.X n)`.
- `Papers.arxiv_2203_01067.fpComplexes`,
  `Papers.arxiv_2203_01067.fpComplexes_eq_boundedTermwiseClass`.

## Source correspondence

- `main.tex` (`arXiv:2203.01067v1`), Section 1 (Introduction, lines
  142, 154).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace Papers.arxiv_2203_01067

universe u

section CompactCharacterization

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {R : Type u} [Ring R]

/-- In `ModuleCat.{u} R`, categorical finite presentability `IsFinitelyPresentable.{u} M` is
equivalent to algebraic finite presentation `Module.FinitePresentation R M`. -/
theorem isFinitelyPresentable_moduleCat_iff (M : ModuleCat.{u} R) :
    IsFinitelyPresentable.{u} M ↔ Module.FinitePresentation R ↑M := by
  let S : SemimoduleCat.{u} R := SemimoduleCat.of R ↑M
  have heq : IsFinitelyPresentable.{u} M ↔ IsFinitelyPresentable.{u} S :=
    (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0.{u}
      (ModuleCat.equivalenceSemimoduleCat (R := R)).functor).symm
  exact heq.trans ((SemimoduleCat.isFinitelyPresented_iff_isFinitelyPresentable S).symm.trans
    (Module.isFinitelyPresented_iff_finitePresentation (R := R) (M := ↑M)))

/-- Single complexes of finitely presentable modules are finitely presentable in
`ChainComplex (ModuleCat.{u} R) ℤ`. -/
theorem isFinitelyPresentable_single_chainComplex (M : ModuleCat.{u} R)
    [IsFinitelyPresentable.{u} M] (n : ℤ) :
    IsFinitelyPresentable.{u}
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).obj M) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let S0 := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).obj M
  have hcN : IsColimit ((HomologicalComplex.eval _ _ n).mapCocone c) :=
    isColimitOfPreserves _ hc
  have hcN1 : IsColimit ((HomologicalComplex.eval _ _ (n - 1)).mapCocone c) :=
    isColimitOfPreserves _ hc
  refine Types.FilteredColimit.isColimitOf' _ _ (fun (g : S0 ⟶ c.pt) ↦ ?_)
    (fun i (g₁ g₂ : S0 ⟶ F.obj i) h₁₂ ↦ ?_)
  · let g0 : M ⟶ c.pt.X n :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n M).inv ≫ g.f n
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcN g0
    have hpd : (p ≫ (F.obj j).d n (n - 1)) ≫
        ((HomologicalComplex.eval _ _ (n - 1)).mapCocone c).ι.app j = 0 := by
      change (p ≫ (F.obj j).d n (n - 1)) ≫ (c.ι.app j).f (n - 1) = 0
      have hp' : p ≫ (c.ι.app j).f n = g0 := hp
      rw [Category.assoc, ← (c.ι.app j).comm n (n - 1), ← Category.assoc, hp']
      dsimp [g0]
      rw [Category.assoc, g.comm n (n - 1)]; simp [S0]
    obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcN1
      (p ≫ (F.obj j).d n (n - 1)) (0 : M ⟶ (F.obj j).X (n - 1)) (by simpa using hpd)
    let p' : M ⟶ (F.obj k).X n := p ≫ (F.map u).f n
    have hp'd : p' ≫ (F.obj k).d n (n - 1) = 0 := by
      dsimp [p']
      have huv' : (p ≫ (F.obj j).d n (n - 1)) ≫ (F.map u).f (n - 1) = 0 := by simpa using huv
      rw [Category.assoc, (F.map u).comm n (n - 1), ← Category.assoc, huv']
    let gj : S0 ⟶ F.obj k :=
      HomologicalComplex.mkHomFromSingle p' fun m hm ↦ by
        have hm' : m = n - 1 := by simp only [ComplexShape.down_Rel] at hm; omega
        subst hm'; exact hp'd
    refine ⟨k, gj, ?_⟩
    change g = gj ≫ c.ι.app k
    refine (HomologicalComplex.from_single_hom_ext ?_).symm
    have hcu : (F.map u).f n ≫ (c.ι.app k).f n = (c.ι.app j).f n :=
      HomologicalComplex.congr_hom (c.w u) n
    have hp' : p ≫ (c.ι.app j).f n = g0 := hp
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f]
    dsimp [p', g0] at hp' ⊢
    rw [Category.assoc, Category.assoc, hcu, hp', Iso.hom_inv_id_assoc]
  · let g10 : M ⟶ (F.obj i).X n :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n M).inv ≫ g₁.f n
    let g20 : M ⟶ (F.obj i).X n :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n M).inv ≫ g₂.f n
    have heq0 : g10 ≫ ((HomologicalComplex.eval _ _ n).mapCocone c).ι.app i =
        g20 ≫ ((HomologicalComplex.eval _ _ n).mapCocone c).ι.app i := by
      dsimp [g10, g20]
      rw [Category.assoc, Category.assoc]
      exact congrArg ((HomologicalComplex.singleObjXSelf _ n M).inv ≫ ·)
        (HomologicalComplex.congr_hom (show g₁ ≫ c.ι.app i = g₂ ≫ c.ι.app i from h₁₂) n)
    obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcN g10 g20 heq0
    let w := IsFiltered.coeq u v
    let t : k ⟶ w := IsFiltered.coeqHom u v
    have ht : u ≫ t = v ≫ t := IsFiltered.coeq_condition u v
    refine ⟨w, u ≫ t, ?_⟩
    change g₁ ≫ F.map (u ≫ t) = g₂ ≫ F.map (u ≫ t)
    refine HomologicalComplex.from_single_hom_ext ?_
    have huv' : g10 ≫ (F.map u).f n = g20 ≫ (F.map v).f n := huv
    have hg1 : g₁.f n = (HomologicalComplex.singleObjXSelf _ n M).hom ≫ g10 := by
      dsimp [g10]; rw [Iso.hom_inv_id_assoc]
    have hg2 : g₂.f n = (HomologicalComplex.singleObjXSelf _ n M).hom ≫ g20 := by
      dsimp [g20]; rw [Iso.hom_inv_id_assoc]
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hg1, hg2, F.map_comp,
      HomologicalComplex.comp_f, Category.assoc, Category.assoc, Category.assoc]
    refine congrArg ((HomologicalComplex.singleObjXSelf _ n M).hom ≫ ·) ?_
    calc
      g10 ≫ (F.map u).f n ≫ (F.map t).f n
        = (g10 ≫ (F.map u).f n) ≫ (F.map t).f n := by dsimp [g10]; simp only [Category.assoc]
      _ = (g20 ≫ (F.map v).f n) ≫ (F.map t).f n := by rw [huv']
      _ = g20 ≫ (F.map (v ≫ t)).f n := by rw [Category.assoc, F.map_comp, HomologicalComplex.comp_f]
      _ = g20 ≫ (F.map (u ≫ t)).f n := by rw [ht]
      _ = g20 ≫ (F.map u).f n ≫ (F.map t).f n := by rw [F.map_comp, HomologicalComplex.comp_f]

/-- Uniqueness of chain maps `(chainShift n).obj (diskComplex P) ⟶ N` from their degree-`n + 1`
component. -/
theorem eq_descFromChainShiftDisk {P : ModuleCat.{u} R} {N : ChainComplex (ModuleCat.{u} R) ℤ}
    {n : ℤ} (f : (chainShift n).obj (diskComplex P) ⟶ N) :
    f = descFromChainShiftDisk P N n
      ((chainShiftDiskComplexXIsoSucc P n).inv ≫ f.f (n + 1)) := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  by_cases hk1 : k = n + 1
  · subst hk1; simp
  · by_cases hk0 : k = n
    · subst hk0
      have hc := f.comm (k + 1) k
      rw [chainShift_diskComplex_d_succ_self P k] at hc
      have hc' := congrArg ((chainShiftDiskComplexXIsoSelf P k).hom ≫
        (chainShiftDiskComplexXIsoSucc P k).inv ≫ ·) (congrArg (k.negOnePow • ·) hc.symm)
      simpa [Units.smul_def, smul_smul, ← Units.val_mul, Category.assoc] using hc'
    · exact (isZero_chainShift_diskComplex_X P n k hk1 hk0).eq_of_src _ _

/-- Shifted disk complexes of finitely presentable modules are finitely presentable in
`ChainComplex (ModuleCat.{u} R) ℤ`. -/
theorem isFinitelyPresentable_chainShift_diskComplex (P : ModuleCat.{u} R)
    [IsFinitelyPresentable.{u} P] (n : ℤ) :
    IsFinitelyPresentable.{u} ((chainShift n).obj (diskComplex P)) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let isoHom :
      coyoneda.obj (op ((chainShift n).obj (diskComplex P))) ≅
        HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) (n + 1) ⋙
          coyoneda.obj (op P) :=
    NatIso.ofComponents
      (fun N ↦
        { hom := TypeCat.ofHom fun f ↦ (chainShiftDiskComplexXIsoSucc P n).inv ≫ f.f (n + 1)
          inv := TypeCat.ofHom fun α₀ ↦ descFromChainShiftDisk P N n α₀
          hom_inv_id := by ext f; exact (eq_descFromChainShiftDisk f).symm
          inv_hom_id := by ext α₀; simp })
      (fun g ↦ by ext f; simp [Category.assoc])
  exact ⟨fun _ _ _ ↦ preservesColimitsOfShape_of_natIso isoHom.symm⟩

/-! ### Truncation helpers -/

/-- Brutal subcomplex truncation `truncLE X b` keeping degrees `n ≤ b` and setting `n > b` to
`0`. -/
private def truncLE (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X n := if n ≤ b then X.X n else ModuleCat.of R PUnit
  d i j :=
    if hi : i ≤ b then
      if hj : j ≤ b then
        eqToHom (ite_eq_left hi) ≫ X.d i j ≫ eqToHom (ite_eq_left hj).symm
      else 0
    else 0
  shape i j hij := by
    by_cases hi : i ≤ b
    · by_cases hj : j ≤ b
      · simp [hi, hj, X.shape i j hij]
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j k _ _ := by
    by_cases hi : i ≤ b <;> by_cases hj : j ≤ b <;> by_cases hk : k ≤ b <;> simp [hi, hj, hk]

private lemma truncLE_X_le (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (hn : n ≤ b) :
    (truncLE X b).X n = X.X n := by
  dsimp [truncLE]; exact ite_eq_left hn

private lemma truncLE_d_le (X : ChainComplex (ModuleCat.{u} R) ℤ) {b i j : ℤ}
    (hi : i ≤ b) (hj : j ≤ b) :
    (truncLE X b).d i j =
      eqToHom (truncLE_X_le X hi) ≫ X.d i j ≫ eqToHom (truncLE_X_le X hj).symm := by
  dsimp [truncLE]; rw [dite_eq_left hi, dite_eq_left hj]

private lemma truncLE_d_of_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b i j : ℤ} (hi : ¬ i ≤ b) :
    (truncLE X b).d i j = 0 := by
  dsimp [truncLE]; exact dite_eq_right hi

/-- Canonical subcomplex inclusion `truncLE X b ⟶ X`. -/
private def fromTruncLE (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) : truncLE X b ⟶ X where
  f n := if hn : n ≤ b then eqToHom (truncLE_X_le X hn) else 0
  comm' i j hij := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    subst hij'
    by_cases hi : j + 1 ≤ b
    · have hj : j ≤ b := by omega
      rw [dite_eq_left hi, dite_eq_left hj, truncLE_d_le X hi hj]
      simp
    · rw [dite_eq_right hi, truncLE_d_of_gt X hi, zero_comp, zero_comp]

private lemma fromTruncLE_f_le (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (hn : n ≤ b) :
    (fromTruncLE X b).f n = eqToHom (truncLE_X_le X hn) := by
  dsimp [fromTruncLE]; exact dite_eq_left hn

private lemma fromTruncLE_f_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (hn : ¬ n ≤ b) :
    (fromTruncLE X b).f n = 0 := by
  dsimp [fromTruncLE]; exact dite_eq_right hn

/-- Canonical smart subcomplex truncation `smartTruncGE X b` with `X.X n` for `n > b`,
`X.cycles b` at `n = b`, and `0` for `n < b`. -/
private def smartTruncGE (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X n := if b < n then X.X n else if n = b then X.cycles b else ModuleCat.of R PUnit
  d i j :=
    if hi : b < i then
      if hj : b < j then
        eqToHom (by simp [hi]) ≫ X.d i j ≫ eqToHom (by simp [hj])
      else if hjb : j = b then
        if hrel : i = b + 1 then
          eqToHom (by simp [hrel]) ≫ X.toCycles (b + 1) b ≫ eqToHom (by simp [hjb])
        else 0
      else 0
    else 0
  shape i j hij := by
    have hij' : i ≠ j + 1 := fun h ↦ hij (by simp [ComplexShape.down_Rel]; omega)
    by_cases hi : b < i
    · by_cases hj : b < j
      · simp [hi, hj, X.shape i j hij]
      · by_cases hjb : j = b
        · have hne : i ≠ b + 1 := by omega
          simp [hi, hjb, hne]
        · simp [hi, hj, hjb]
    · simp [hi]
  d_comp_d' i j k hij hjk := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    have hjk' : j = k + 1 := by simp only [ComplexShape.down_Rel] at hjk; omega
    subst hij' hjk'
    by_cases hk : b < k
    · have hj : b < k + 1 := by omega
      have hi : b < k + 1 + 1 := by omega
      simp [hi, hj, hk]
    · by_cases hkb : k = b
      · subst hkb
        have hj : k < k + 1 := by omega
        have hi : k < k + 1 + 1 := by omega
        have hnk : ¬ k < k := lt_irrefl k
        rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hj, dite_eq_right hnk,
          dite_eq_left rfl, dite_eq_left rfl]
        have hzero : X.d (k + 1 + 1) (k + 1) ≫ X.toCycles (k + 1) k = 0 :=
          (cancel_mono (X.iCycles k)).mp (by simp)
        simp [reassoc_of% hzero]
      · by_cases hj : b < k + 1
        · omega
        · simp [hj]

private lemma smartTruncGE_X_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (hn : b < n) :
    (smartTruncGE X b).X n = X.X n := by
  dsimp [smartTruncGE]; exact ite_eq_left hn

private lemma smartTruncGE_X_eq (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    (smartTruncGE X b).X b = X.cycles b := by
  dsimp [smartTruncGE]; rw [ite_eq_right (lt_irrefl b), ite_eq_left rfl]

private lemma smartTruncGE_d_gt_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b i j : ℤ}
    (hi : b < i) (hj : b < j) :
    (smartTruncGE X b).d i j =
      eqToHom (smartTruncGE_X_gt X hi) ≫ X.d i j ≫ eqToHom (smartTruncGE_X_gt X hj).symm := by
  dsimp [smartTruncGE]; rw [dite_eq_left hi, dite_eq_left hj]

private lemma smartTruncGE_d_succ_eq (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    (smartTruncGE X b).d (b + 1) b =
      eqToHom (smartTruncGE_X_gt X (by omega : b < b + 1)) ≫ X.toCycles (b + 1) b ≫
        eqToHom (smartTruncGE_X_eq X b).symm := by
  dsimp [smartTruncGE]
  rw [dite_eq_left (by omega : b < b + 1), dite_eq_right (lt_irrefl b),
    dite_eq_left rfl, dite_eq_left rfl]

private lemma smartTruncGE_d_of_le (X : ChainComplex (ModuleCat.{u} R) ℤ) {b i j : ℤ}
    (hi : ¬ b < i) : (smartTruncGE X b).d i j = 0 := by
  dsimp [smartTruncGE]; exact dite_eq_right hi

/-- Canonical subcomplex inclusion `smartTruncGE X b ⟶ X`. -/
private def fromSmartTruncGE (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    smartTruncGE X b ⟶ X where
  f n :=
    if hn : b < n then
      eqToHom (smartTruncGE_X_gt X hn)
    else if hnb : n = b then
      eqToHom (hnb ▸ smartTruncGE_X_eq X b) ≫ X.iCycles b ≫ eqToHom (congrArg X.X hnb.symm)
    else 0
  comm' i j hij := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    subst hij'
    by_cases hj : b < j
    · have hi : b < j + 1 := by omega
      rw [dite_eq_left hi, dite_eq_left hj, smartTruncGE_d_gt_gt X hi hj]; simp
    · by_cases hjb : j = b
      · subst hjb
        have hi : j < j + 1 := by omega
        rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left rfl, smartTruncGE_d_succ_eq X j]
        simp
      · have hi : ¬ b < j + 1 := by omega
        by_cases hib : j + 1 = b
        · subst hib
          rw [dite_eq_right hi, dite_eq_left rfl, smartTruncGE_d_of_le X hi, zero_comp]
          simp
        · rw [dite_eq_right hi, dite_eq_right hib, smartTruncGE_d_of_le X hi, zero_comp, zero_comp]

private lemma fromSmartTruncGE_f_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ}
    (hn : b < n) : (fromSmartTruncGE X b).f n = eqToHom (smartTruncGE_X_gt X hn) := by
  dsimp [fromSmartTruncGE]; exact dite_eq_left hn

private lemma fromSmartTruncGE_f_eq (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    (fromSmartTruncGE X b).f b = eqToHom (smartTruncGE_X_eq X b) ≫ X.iCycles b := by
  dsimp [fromSmartTruncGE]; rw [dite_eq_right (lt_irrefl b), dite_eq_left rfl]; simp

private lemma fromSmartTruncGE_f_lt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ}
    (h1 : ¬ b < n) (h2 : n ≠ b) : (fromSmartTruncGE X b).f n = 0 := by
  dsimp [fromSmartTruncGE]; rw [dite_eq_right h1, dite_eq_right h2]

/-- Transition map `smartTruncGE X b₂ ⟶ smartTruncGE X b₁` when `b₁ ≤ b₂`. -/
private def smartTruncGEMap (X : ChainComplex (ModuleCat.{u} R) ℤ) {b₁ b₂ : ℤ} (h : b₁ ≤ b₂) :
    smartTruncGE X b₂ ⟶ smartTruncGE X b₁ where
  f n :=
    if hn2 : b₂ < n then
      have hn1 : b₁ < n := lt_of_le_of_lt h hn2
      eqToHom ((smartTruncGE_X_gt X hn2).trans (smartTruncGE_X_gt X hn1).symm)
    else if hnb2 : n = b₂ then
      if hn1 : b₁ < n then
        eqToHom (hnb2 ▸ smartTruncGE_X_eq X b₂) ≫ X.iCycles b₂ ≫
          eqToHom (by rw [← hnb2, smartTruncGE_X_gt X hn1])
      else
        have hb12 : b₁ = b₂ := by omega
        eqToHom (by subst hb12; rfl)
    else 0
  comm' i j hij := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    subst hij'
    by_cases hj2 : b₂ < j
    · have hi2 : b₂ < j + 1 := by omega
      have hj1 : b₁ < j := lt_of_le_of_lt h hj2
      have hi1 : b₁ < j + 1 := by omega
      rw [dite_eq_left hi2, dite_eq_left hj2, smartTruncGE_d_gt_gt X hi2 hj2,
        smartTruncGE_d_gt_gt X hi1 hj1]
      simp
    · by_cases hjb2 : j = b₂
      · subst hjb2
        have hi2 : j < j + 1 := by omega
        have hi1 : b₁ < j + 1 := by omega
        by_cases hj1 : b₁ < j
        · rw [dite_eq_left hi2, dite_eq_right hj2, dite_eq_left rfl, dite_eq_left hj1,
            smartTruncGE_d_succ_eq X j, smartTruncGE_d_gt_gt X hi1 hj1]
          simp
        · have hb1j : b₁ = j := by omega
          subst hb1j
          rw [dite_eq_left hi2, dite_eq_right hj2, dite_eq_left rfl, dite_eq_right hj1]
          simp
      · have hi2_cases : b₂ = j + 1 ∨ (¬ b₂ < j + 1 ∧ j + 1 ≠ b₂) := by omega
        rcases hi2_cases with rfl | ⟨hi2, hib2⟩
        · rw [dite_eq_right (lt_irrefl (j + 1)), dite_eq_left rfl,
            smartTruncGE_d_of_le X (lt_irrefl (j + 1)), zero_comp]
          by_cases hi1 : b₁ < j + 1
          · rw [dite_eq_left hi1]
            by_cases hj1 : b₁ < j
            · rw [smartTruncGE_d_gt_gt X hi1 hj1]
              simp
            · have hjb1 : j = b₁ := by omega
              subst hjb1
              rw [smartTruncGE_d_succ_eq X j]
              have hto0 : X.iCycles (j + 1) ≫ X.toCycles (j + 1) j = 0 :=
                (cancel_mono (X.iCycles j)).mp (by simp)
              simp [reassoc_of% hto0]
          · have hb1 : b₁ = j + 1 := by omega
            subst hb1
            rw [dite_eq_right (lt_irrefl (j + 1)),
              smartTruncGE_d_of_le X (lt_irrefl (j + 1)), comp_zero]
        · rw [dite_eq_right hi2, dite_eq_right hib2, smartTruncGE_d_of_le X hi2,
            zero_comp, zero_comp]

private lemma smartTruncGEMap_f_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b₁ b₂ : ℤ}
    (h : b₁ ≤ b₂) {n : ℤ} (hn : b₂ < n) :
    (smartTruncGEMap X h).f n =
      eqToHom ((smartTruncGE_X_gt X hn).trans
        (smartTruncGE_X_gt X (lt_of_le_of_lt h hn)).symm) := by
  dsimp [smartTruncGEMap]; exact dite_eq_left hn

private lemma smartTruncGEMap_f_eq_gt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b₁ b₂ : ℤ}
    (h : b₁ ≤ b₂) (h12 : b₁ < b₂) :
    (smartTruncGEMap X h).f b₂ =
      eqToHom (smartTruncGE_X_eq X b₂) ≫ X.iCycles b₂ ≫ eqToHom (smartTruncGE_X_gt X h12).symm := by
  dsimp [smartTruncGEMap]
  rw [dite_eq_right (lt_irrefl b₂), dite_eq_left rfl, dite_eq_left h12]

private lemma smartTruncGEMap_f_eq_eq (X : ChainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    (smartTruncGEMap X (le_refl b)).f b = 𝟙 ((smartTruncGE X b).X b) := by
  dsimp [smartTruncGEMap]
  rw [ite_eq_right (lt_irrefl b), dite_eq_left rfl, dite_eq_right (lt_irrefl b)]

private lemma smartTruncGEMap_f_lt (X : ChainComplex (ModuleCat.{u} R) ℤ) {b₁ b₂ : ℤ}
    (h : b₁ ≤ b₂) {n : ℤ} (h1 : ¬ b₂ < n) (h2 : n ≠ b₂) :
    (smartTruncGEMap X h).f n = 0 := by
  dsimp [smartTruncGEMap]; rw [dite_eq_right h1, dite_eq_right h2]

/-- Every bounded chain complex of finitely presented modules is finitely presentable in
`ChainComplex (ModuleCat.{u} R) ℤ`. -/
private theorem isFinitelyPresentable_of_bounded_fp
    (X : ChainComplex (ModuleCat.{u} R) ℤ)
    (hB : IsBounded X) (hFP : ∀ n : ℤ, Module.FinitePresentation R ↑(X.X n)) :
    IsFinitelyPresentable.{u} X := by
  obtain ⟨⟨bHi, hbHi⟩, ⟨bLo, hbLo⟩⟩ := hB
  suffices ∀ (m : ℕ) (Y : ChainComplex (ModuleCat.{u} R) ℤ) (lo : ℤ),
      (∀ n : ℤ, n ≤ lo → IsZero (Y.X n)) →
      (∀ n : ℤ, lo + (m : ℤ) < n → IsZero (Y.X n)) →
      (∀ n : ℤ, Module.FinitePresentation R ↑(Y.X n)) →
      IsFinitelyPresentable.{u} Y by
    exact this (bHi - bLo).toNat X bLo hbLo (fun n hn ↦ hbHi n (by omega)) hFP
  intro m
  induction m with
  | zero =>
    intro Y lo hlo hhi _
    let Z0 := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
      (ModuleCat.of R PUnit)
    have : IsFinitelyPresentable.{u} (ModuleCat.of R PUnit) :=
      (isFinitelyPresentable_moduleCat_iff _).mpr inferInstance
    have h0fp : IsFinitelyPresentable.{u} Z0 :=
      isFinitelyPresentable_single_chainComplex (ModuleCat.of R PUnit) 0
    have hYzero (n : ℤ) : IsZero (Y.X n) := by
      by_cases hn : n ≤ lo
      · exact hlo n hn
      · exact hhi n (by omega)
    have hZ0zero (n : ℤ) : IsZero (Z0.X n) := by
      by_cases hn : n = 0
      · subst hn
        exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)).of_iso
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 _)
      · exact HomologicalComplex.isZero_single_obj_X _ 0 _ n hn
    let eZY : Z0 ≅ Y := HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (hZ0zero n).iso (hYzero n))
      (fun n _ _ ↦ (hZ0zero n).eq_of_src _ _)
    exact isCardinalPresentable_of_iso eZY Cardinal.aleph0.{u}
  | succ m ih =>
    intro Y lo hlo hhi hYfp
    let b : ℤ := lo + (m : ℤ)
    let Y' : ChainComplex (ModuleCat.{u} R) ℤ := truncLE Y b
    have hY'lo : ∀ n : ℤ, n ≤ lo → IsZero (Y'.X n) := fun n hn ↦ by
      by_cases h : n ≤ b
      · rw [truncLE_X_le Y h]; exact hlo n hn
      · dsimp [Y', truncLE]; rw [ite_eq_right h]; exact ModuleCat.isZero_of_subsingleton _
    have hY'hi : ∀ n : ℤ, b < n → IsZero (Y'.X n) := fun n hn ↦ by
      have hnot : ¬ n ≤ b := by omega
      dsimp [Y', truncLE]; rw [ite_eq_right hnot]; exact ModuleCat.isZero_of_subsingleton _
    have hY'fp : ∀ n : ℤ, Module.FinitePresentation R ↑(Y'.X n) := fun n ↦ by
      by_cases h : n ≤ b
      · exact (truncLE_X_le Y h).symm ▸ hYfp n
      · have heq : Y'.X n = ModuleCat.of R PUnit := by dsimp [Y', truncLE]; exact ite_eq_right h
        exact heq ▸ inferInstanceAs (Module.FinitePresentation R PUnit)
    have hfpY' : IsFinitelyPresentable.{u} Y' := ih Y' lo hY'lo hY'hi hY'fp
    let Mtop : ModuleCat.{u} R := Y.X (b + 1)
    have : IsFinitelyPresentable.{u} Mtop :=
      (isFinitelyPresentable_moduleCat_iff Mtop).mpr (hYfp (b + 1))
    let S0 := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) b).obj Mtop
    let Dtop := (chainShift b).obj (diskComplex Mtop)
    have hfpS0 : IsFinitelyPresentable.{u} S0 := isFinitelyPresentable_single_chainComplex Mtop b
    have hfpD : IsFinitelyPresentable.{u} Dtop :=
      isFinitelyPresentable_chainShift_diskComplex Mtop b
    have : ∀ p : Discrete WalkingPair,
        IsFinitelyPresentable.{u} ((pair Dtop Y').obj p) := by
      rintro ⟨_ | _⟩ <;> assumption
    have hfpSum : IsFinitelyPresentable.{u} (Dtop ⊞ Y') :=
      isCardinalPresentable_of_isColimit' (BinaryBiproduct.bicone Dtop Y').toCocone
        (BinaryBiproduct.isColimit Dtop Y') Cardinal.aleph0.{u}
        (by rw [hasCardinalLT_aleph0_iff]; infer_instance)
    let uD : S0 ⟶ Dtop :=
      HomologicalComplex.mkHomFromSingle
        (b.negOnePow • (chainShiftDiskComplexXIsoSelf Mtop b).inv)
        (fun j hj ↦ (isZero_chainShift_diskComplex_X Mtop b j
          (by simp only [ComplexShape.down_Rel] at hj; omega)
          (by simp only [ComplexShape.down_Rel] at hj; omega)).eq_of_tgt _ _)
    let eY'b : Y'.X b ≅ Y.X b := eqToIso (truncLE_X_le Y (le_refl b))
    let uY' : S0 ⟶ Y' :=
      HomologicalComplex.mkHomFromSingle (-Y.d (b + 1) b ≫ eY'b.inv) fun j hj ↦ by
        have hj' : j = b - 1 := by simp only [ComplexShape.down_Rel] at hj; omega
        subst hj'
        have hle : b - 1 ≤ b := by omega
        rw [truncLE_d_le Y (le_refl b) hle]
        have heY : eY'b.inv ≫ eqToHom (truncLE_X_le Y (le_refl b)) = 𝟙 (Y.X b) := by
          simp [eY'b]
        rw [Preadditive.neg_comp, Category.assoc, reassoc_of% heY,
          HomologicalComplex.d_comp_d_assoc, zero_comp, neg_zero]
    let u : S0 ⟶ Dtop ⊞ Y' := biprod.lift uD uY'
    let inl : Dtop ⟶ Dtop ⊞ Y' := biprod.inl
    let inr : Y' ⟶ Dtop ⊞ Y' := biprod.inr
    let πD : Dtop ⟶ Y := descFromChainShiftDisk Mtop Y b (𝟙 Mtop)
    let πY' : Y' ⟶ Y := fromTruncLE Y b
    let π : Dtop ⊞ Y' ⟶ Y := biprod.desc πD πY'
    have huπ : u ≫ π = 0 := by
      rw [biprod.lift_desc]
      refine HomologicalComplex.from_single_hom_ext ?_
      have huDb : uD.f b ≫ πD.f b =
          (HomologicalComplex.singleObjXSelf _ b Mtop).hom ≫ Y.d (b + 1) b := by
        dsimp [uD, πD]
        rw [HomologicalComplex.mkHomFromSingle_f, descFromChainShiftDisk_f_self]
        simp [Units.smul_def, smul_smul, ← Units.val_mul]
      have huY'b : uY'.f b ≫ πY'.f b =
          -((HomologicalComplex.singleObjXSelf _ b Mtop).hom ≫ Y.d (b + 1) b) := by
        dsimp only [uY', πY']
        rw [HomologicalComplex.mkHomFromSingle_f, fromTruncLE_f_le Y (le_refl b)]
        simp [eY'b]
      change (uD ≫ πD).f b + (uY' ≫ πY').f b = 0
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, huDb, huY'b, add_neg_cancel]
    let cof : Cofork u 0 := Cofork.ofπ π (by rw [huπ, zero_comp])
    have hcofork : IsColimit cof := by
      refine HomologicalComplex.isColimitOfEval _ _ fun k ↦ ?_
      let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) k
      let hev : (parallelPair u 0 ⋙ ev) ≅ parallelPair (u.f k) 0 :=
        NatIso.ofComponents (fun j ↦ match j with | .zero => Iso.refl _ | .one => Iso.refl _)
          (fun {j₁ j₂} f ↦ by cases f <;> simp [ev])
      let cofEv : Cofork (u.f k) 0 :=
        Cofork.ofπ (π.f k) (by rw [zero_comp, ← HomologicalComplex.comp_f, huπ,
          HomologicalComplex.zero_f])
      refine (IsColimit.equivOfNatIsoOfIso hev (ev.mapCocone cof) cofEv
        (Cofork.ext (Iso.refl _) (by dsimp [Cofork.π, hev, cof, cofEv, ev]; simp))).invFun ?_
      refine Cofork.IsColimit.mk cofEv
        (fun s ↦
          if hk_top : k = b + 1 then
            eqToHom (congrArg Y.X hk_top) ≫ (chainShiftDiskComplexXIsoSucc Mtop b).inv ≫
              inl.f (b + 1) ≫ eqToHom (congrArg (Dtop ⊞ Y').X hk_top.symm) ≫ s.π
          else if hkb : k ≤ b then
            eqToHom (truncLE_X_le Y hkb).symm ≫ inr.f k ≫ s.π
          else 0)
        (fun s ↦ ?_)
        (fun s m hm ↦ ?_)
      · dsimp only [cofEv, Cofork.ofπ_pt, Cofork.π_ofπ]
        have hinl : ∀ {Z : ModuleCat.{u} R} {f₁ f₂ : (Dtop ⊞ Y').X k ⟶ Z},
            f₁ = f₂ ↔ inl.f k ≫ f₁ = inl.f k ≫ f₂ ∧ inr.f k ≫ f₁ = inr.f k ≫ f₂ := by
          intro Z f₁ f₂
          refine ⟨fun h ↦ ⟨congrArg (inl.f k ≫ ·) h, congrArg (inr.f k ≫ ·) h⟩,
            fun ⟨h1, h2⟩ ↦ ?_⟩
          have htot : (biprod.fst : Dtop ⊞ Y' ⟶ Dtop).f k ≫ inl.f k +
              (biprod.snd : Dtop ⊞ Y' ⟶ Y').f k ≫ inr.f k = 𝟙 _ := by
            rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
              ← HomologicalComplex.add_f_apply, ← HomologicalComplex.id_f]
            exact HomologicalComplex.congr_hom biprod.total k
          calc
            f₁ = 𝟙 _ ≫ f₁ := (Category.id_comp f₁).symm
            _ = (biprod.fst : Dtop ⊞ Y' ⟶ Dtop).f k ≫ (inl.f k ≫ f₁) +
                  (biprod.snd : Dtop ⊞ Y' ⟶ Y').f k ≫ (inr.f k ≫ f₁) := by
                rw [← htot, Preadditive.add_comp, Category.assoc, Category.assoc]
            _ = (biprod.fst : Dtop ⊞ Y' ⟶ Dtop).f k ≫ (inl.f k ≫ f₂) +
                  (biprod.snd : Dtop ⊞ Y' ⟶ Y').f k ≫ (inr.f k ≫ f₂) := by rw [h1, h2]
            _ = f₂ := by
                rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, htot,
                  Category.id_comp]
        rw [hinl]
        constructor
        · rw [← Category.assoc]
          have hπDk : inl.f k ≫ π.f k = πD.f k := by
            dsimp [inl]; rw [← HomologicalComplex.comp_f, biprod.inl_desc]
          rw [hπDk]
          by_cases hk_top : k = b + 1
          · subst hk_top
            simp [πD]
          · rw [dite_eq_right hk_top]
            by_cases hkb : k ≤ b
            · rw [dite_eq_left hkb]
              by_cases hkeq : k = b
              · subst hkeq
                have hcond : u.f b ≫ s.π = 0 := by rw [s.condition, zero_comp]
                have hu_def : u.f b = uD.f b ≫ inl.f b + uY'.f b ≫ inr.f b := by
                  dsimp [u, inl, inr]
                  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
                  exact HomologicalComplex.congr_hom biprod.lift_eq b
                have hrel0 : (uD.f b ≫ inl.f b) ≫ s.π +
                    (uY'.f b ≫ inr.f b) ≫ s.π = 0 := by
                  rwa [← Preadditive.add_comp, ← hu_def]
                have huD_iso : IsIso (uD.f b) := by
                  dsimp [uD]
                  rw [HomologicalComplex.mkHomFromSingle_f]
                  let eIso : S0.X b ≅ Dtop.X b :=
                    HomologicalComplex.singleObjXSelf _ b Mtop ≪≫
                      { hom := b.negOnePow • (chainShiftDiskComplexXIsoSelf Mtop b).inv
                        inv := b.negOnePow • (chainShiftDiskComplexXIsoSelf Mtop b).hom
                        hom_inv_id := by simp [Units.smul_def, smul_smul, ← Units.val_mul]
                        inv_hom_id := by simp [Units.smul_def, smul_smul, ← Units.val_mul] }
                  exact inferInstanceAs (IsIso eIso.hom)
                dsimp [πD]
                rw [descFromChainShiftDisk_f_self, Category.id_comp, ← cancel_epi (uD.f b)]
                have h1 : uD.f b ≫
                    (b.negOnePow • ((chainShiftDiskComplexXIsoSelf Mtop b).hom ≫ Y.d (b + 1) b)) =
                    (HomologicalComplex.singleObjXSelf _ b Mtop).hom ≫ Y.d (b + 1) b := by
                  dsimp [uD]
                  rw [HomologicalComplex.mkHomFromSingle_f]
                  simp [Units.smul_def, smul_smul, ← Units.val_mul]
                have h2 : ((HomologicalComplex.singleObjXSelf _ b Mtop).hom ≫ Y.d (b + 1) b) ≫
                    eqToHom (truncLE_X_le Y (le_refl b)).symm = -uY'.f b := by
                  dsimp only [uY']
                  rw [HomologicalComplex.mkHomFromSingle_f]
                  simp [eY'b]
                have hrel1 : uD.f b ≫ (inl.f b ≫ s.π) =
                    -(uY'.f b ≫ (inr.f b ≫ s.π)) := by
                  rw [eq_neg_iff_add_eq_zero, ← Category.assoc, ← Category.assoc]
                  exact hrel0
                rw [← Category.assoc, h1, ← Category.assoc, h2, Preadditive.neg_comp]
                simpa [Category.assoc] using hrel1.symm
              · exact (isZero_chainShift_diskComplex_X Mtop b k hk_top hkeq).eq_of_src _ _
            · exact (isZero_chainShift_diskComplex_X Mtop b k hk_top (by omega)).eq_of_src _ _
        · rw [← Category.assoc]
          have hπY'k : inr.f k ≫ π.f k = πY'.f k := by
            dsimp [inr]; rw [← HomologicalComplex.comp_f, biprod.inr_desc]
          rw [hπY'k]
          by_cases hk_top : k = b + 1
          · subst hk_top
            exact (hY'hi (b + 1) (by omega)).eq_of_src _ _
          · rw [dite_eq_right hk_top]
            by_cases hkb : k ≤ b
            · rw [dite_eq_left hkb]
              dsimp [πY']
              rw [fromTruncLE_f_le Y hkb]
              simp
            · exact (hY'hi k (by omega)).eq_of_src _ _
      · dsimp only [cofEv, Cofork.ofπ_pt, Cofork.ofπ_ι_app] at hm ⊢
        by_cases hk_top : k = b + 1
        · subst hk_top
          rw [dite_eq_left rfl]
          have hm1 := congrArg
            ((chainShiftDiskComplexXIsoSucc Mtop b).inv ≫ inl.f (b + 1) ≫ ·) hm
          have hπD1 :
              (chainShiftDiskComplexXIsoSucc Mtop b).inv ≫ inl.f (b + 1) ≫ π.f (b + 1) =
                𝟙 Mtop := by
            have h1 : inl.f (b + 1) ≫ π.f (b + 1) = πD.f (b + 1) := by
              dsimp [inl]; rw [← HomologicalComplex.comp_f, biprod.inl_desc]
            rw [h1]; simp [πD]
          simpa [reassoc_of% hπD1] using hm1
        · rw [dite_eq_right hk_top]
          by_cases hkb : k ≤ b
          · rw [dite_eq_left hkb]
            have hm2 := congrArg (eqToHom (truncLE_X_le Y hkb).symm ≫ inr.f k ≫ ·) hm
            have hπY'1 :
                eqToHom (truncLE_X_le Y hkb).symm ≫ inr.f k ≫ π.f k = 𝟙 (Y.X k) := by
              have h1 : inr.f k ≫ π.f k = πY'.f k := by
                dsimp [inr]; rw [← HomologicalComplex.comp_f, biprod.inr_desc]
              rw [h1]; dsimp [πY']; rw [fromTruncLE_f_le Y hkb]; simp
            simpa [reassoc_of% hπY'1] using hm2
          · exact (hhi k (by omega)).eq_of_src _ _
    have : ∀ p : WalkingParallelPair, IsFinitelyPresentable.{u} ((parallelPair u 0).obj p) := by
      rintro (_ | _) <;> assumption
    exact isCardinalPresentable_of_isColimit' cof hcofork Cardinal.aleph0.{u}
      (by rw [hasCardinalLT_aleph0_iff]; infer_instance)

/-- Helper: an `ℕ`-indexed diagram `F : ℕ ⥤ ModuleCat.{u} R` whose cocone `c` becomes an
isomorphism at stage `k₀ : ℕ` (with compatible isomorphisms for `k ≥ k₀`) has `c` as colimit. -/
private def isColimitOfEventuallyIso (F : ℕ ⥤ ModuleCat.{u} R) (c : Cocone F) (k₀ : ℕ)
    (hiso : ∀ k : ℕ, k₀ ≤ k → IsIso (c.ι.app k)) : IsColimit c := by
  have : IsIso (c.ι.app k₀) := hiso k₀ (le_refl k₀)
  refine { desc s := inv (c.ι.app k₀) ≫ s.ι.app k₀, fac s j := ?_, uniq s g hg := ?_ }
  · let m : ℕ := max j k₀
    have hjm : j ≤ m := le_max_left j k₀
    have hk0m : k₀ ≤ m := le_max_right j k₀
    have _ : IsIso (c.ι.app m) := hiso m hk0m
    have hcw : F.map (homOfLE hk0m) ≫ c.ι.app m = c.ι.app k₀ := c.w (homOfLE hk0m)
    have _ : IsIso (F.map (homOfLE hk0m)) := by
      have : IsIso (F.map (homOfLE hk0m) ≫ c.ι.app m) := hcw.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_right (F.map (homOfLE hk0m)) (c.ι.app m)
    have hinv : c.ι.app m ≫ inv (c.ι.app k₀) = inv (F.map (homOfLE hk0m)) := by
      rw [← cancel_epi (F.map (homOfLE hk0m)), ← Category.assoc, hcw, IsIso.hom_inv_id,
        IsIso.hom_inv_id]
    calc
      c.ι.app j ≫ inv (c.ι.app k₀) ≫ s.ι.app k₀
        = F.map (homOfLE hjm) ≫ (c.ι.app m ≫ inv (c.ι.app k₀)) ≫ s.ι.app k₀ := by
          rw [← c.w (homOfLE hjm)]; simp [Category.assoc]
      _ = F.map (homOfLE hjm) ≫ inv (F.map (homOfLE hk0m)) ≫
            F.map (homOfLE hk0m) ≫ s.ι.app m := by
          rw [hinv, ← s.w (homOfLE hk0m)]
      _ = s.ι.app j := by
          rw [IsIso.inv_hom_id_assoc, s.w (homOfLE hjm)]
  · rw [← cancel_epi (c.ι.app k₀), hg k₀, IsIso.hom_inv_id_assoc]

/-- Lift an `ℕ`-indexed cocone along `AsSmall.down : AsSmall.{u} ℕ ⥤ ℕ`. -/
private def asSmallNatCocone {C : Type*} [Category* C] {F : ℕ ⥤ C} (c : Cocone F) :
    Cocone ((AsSmall.down : AsSmall.{u} ℕ ⥤ ℕ) ⋙ F) where
  pt := c.pt
  ι :=
    { app j := c.ι.app (AsSmall.down.obj j)
      naturality _ _ f := (c.w (AsSmall.down.map f)).trans (Category.comp_id _).symm }

/-- Descend a cocone on `AsSmall.down ⋙ F` back to `F`. -/
private def unAsSmallNatCocone {C : Type*} [Category* C] {F : ℕ ⥤ C}
    (s : Cocone ((AsSmall.down : AsSmall.{u} ℕ ⥤ ℕ) ⋙ F)) : Cocone F where
  pt := s.pt
  ι :=
    { app k := s.ι.app (AsSmall.up.obj k)
      naturality _ _ f := (s.w (AsSmall.up.map f)).trans (Category.comp_id _).symm }

/-- `asSmallNatCocone` preserves colimit cocones. -/
private def isColimitAsSmallNatCocone {C : Type*} [Category* C] {F : ℕ ⥤ C} {c : Cocone F}
    (hc : IsColimit c) : IsColimit (asSmallNatCocone c) where
  desc s := hc.desc (unAsSmallNatCocone s)
  fac s j := hc.fac (unAsSmallNatCocone s) (AsSmall.down.obj j)
  uniq s m hm := hc.uniq (unAsSmallNatCocone s) m fun k ↦ hm (AsSmall.up.obj k)

/-- Every finitely presentable chain complex in `ChainComplex (ModuleCat.{u} R) ℤ` is bounded and
has finitely presented module terms. -/
private theorem bounded_and_fp_of_isFinitelyPresentable
    (X : ChainComplex (ModuleCat.{u} R) ℤ) [IsFinitelyPresentable.{u} X] :
    IsBounded X ∧ ∀ n : ℤ, Module.FinitePresentation R ↑(X.X n) := by
  -- 1. Bounded above: `X = colim_{k : ℕ} truncLE X k`
  have hAbove : IsBoundedAbove X := by
    let F : ℕ ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
      { obj k := truncLE X (k : ℤ)
        map {i j} hij :=
          { f n :=
              if hi : n ≤ (i : ℤ) then
                have hj : n ≤ (j : ℤ) := le_trans hi (Int.ofNat_le.mpr (leOfHom hij))
                eqToHom ((truncLE_X_le X hi).trans (truncLE_X_le X hj).symm)
              else 0
            comm' a b hab := by
              have hab' : a = b + 1 := by simp only [ComplexShape.down_Rel] at hab; omega
              subst hab'
              have hij' : (i : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr (leOfHom hij)
              by_cases ha : b + 1 ≤ (i : ℤ)
              · have hb : b ≤ (i : ℤ) := by omega
                have hja : b + 1 ≤ (j : ℤ) := by omega
                have hjb : b ≤ (j : ℤ) := by omega
                rw [dite_eq_left ha, dite_eq_left hb, truncLE_d_le X ha hb,
                  truncLE_d_le X hja hjb]
                simp
              · rw [dite_eq_right ha, truncLE_d_of_gt X ha, zero_comp, zero_comp] }
        map_id k := HomologicalComplex.hom_ext _ _ fun n ↦ by
          change (if hi : n ≤ (k : ℤ) then _ else 0) = 𝟙 _
          by_cases hn : n ≤ (k : ℤ)
          · rw [dite_eq_left hn]; simp
          · have hz : IsZero ((truncLE X (k : ℤ)).X n) := by
              dsimp [truncLE]; rw [ite_eq_right hn]; exact ModuleCat.isZero_of_subsingleton _
            exact hz.eq_of_src _ _
        map_comp {i j k} hij hjk := HomologicalComplex.hom_ext _ _ fun n ↦ by
          have hij' : (i : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr (leOfHom hij)
          by_cases hi : n ≤ (i : ℤ)
          · have hj : n ≤ (j : ℤ) := by omega
            simp [hi, hj]
          · simp [hi] }
    let c : Cocone F :=
      { pt := X
        ι :=
          { app k := fromTruncLE X (k : ℤ)
            naturality {i j} hij := HomologicalComplex.hom_ext _ _ fun n ↦ by
              have hij' : (i : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr (leOfHom hij)
              dsimp [F]
              by_cases hi : n ≤ (i : ℤ)
              · have hj : n ≤ (j : ℤ) := by omega
                rw [dite_eq_left hi, fromTruncLE_f_le X hj, fromTruncLE_f_le X hi]; simp
              · rw [dite_eq_right hi, fromTruncLE_f_gt X hi, zero_comp, Category.comp_id] } }
    have hc : IsColimit c := HomologicalComplex.isColimitOfEval _ _ fun n ↦
      isColimitOfEventuallyIso (F ⋙ HomologicalComplex.eval _ _ n)
        ((HomologicalComplex.eval _ _ n).mapCocone c) n.toNat fun k hk ↦ by
          have hnk : n ≤ (k : ℤ) := by omega
          change IsIso ((fromTruncLE X (k : ℤ)).f n)
          rw [fromTruncLE_f_le X hnk]
          infer_instance
    obtain ⟨j, p, hp⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (isColimitAsSmallNatCocone hc) (𝟙 X)
    let k : ℕ := AsSmall.down.obj j
    refine ⟨(k : ℤ) + 1, fun n hn ↦ ?_⟩
    have hnot : ¬ n ≤ (k : ℤ) := by omega
    have hp_n : p.f n ≫ (fromTruncLE X (k : ℤ)).f n = 𝟙 (X.X n) :=
      HomologicalComplex.congr_hom hp n
    rw [IsZero.iff_id_eq_zero, ← hp_n, fromTruncLE_f_gt X hnot, comp_zero]
  -- 2. Bounded below: `X = colim_{k : ℕ} smartTruncGE X (-k)`
  have hBelow : IsBoundedBelow X := by
    let F : ℕ ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
      { obj k := smartTruncGE X (-(k : ℤ))
        map {i j} hij := smartTruncGEMap X (by have := leOfHom hij; omega : -(j : ℤ) ≤ -(i : ℤ))
        map_id k := HomologicalComplex.hom_ext _ _ fun n ↦ by
          change (smartTruncGEMap X (le_refl (-(k : ℤ)))).f n = 𝟙 _
          by_cases hn2 : -(k : ℤ) < n
          · rw [smartTruncGEMap_f_gt X (le_refl _) hn2]; simp
          · by_cases hnb2 : n = -(k : ℤ)
            · subst hnb2; exact smartTruncGEMap_f_eq_eq X _
            · rw [smartTruncGEMap_f_lt X (le_refl _) hn2 hnb2]
              have hz : IsZero ((smartTruncGE X (-(k : ℤ))).X n) := by
                dsimp [smartTruncGE]; rw [ite_eq_right hn2, ite_eq_right hnb2]
                exact ModuleCat.isZero_of_subsingleton _
              exact hz.eq_of_src _ _
        map_comp {i j k} hij hjk := HomologicalComplex.hom_ext _ _ fun n ↦ by
          have hij' : i ≤ j := leOfHom hij
          have hjk' : j ≤ k := leOfHom hjk
          have h12 : -(j : ℤ) ≤ -(i : ℤ) := by omega
          have h23 : -(k : ℤ) ≤ -(j : ℤ) := by omega
          have h13 : -(k : ℤ) ≤ -(i : ℤ) := by omega
          change (smartTruncGEMap X h13).f n =
            (smartTruncGEMap X h12).f n ≫ (smartTruncGEMap X h23).f n
          by_cases hni : -(i : ℤ) < n
          · have hnj : -(j : ℤ) < n := by omega
            rw [smartTruncGEMap_f_gt X h13 hni, smartTruncGEMap_f_gt X h12 hni,
              smartTruncGEMap_f_gt X h23 hnj]
            simp
          · by_cases hnbi : n = -(i : ℤ)
            · subst hnbi
              by_cases hnj : -(j : ℤ) < -(i : ℤ)
              · have hnk : -(k : ℤ) < -(i : ℤ) := by omega
                rw [smartTruncGEMap_f_eq_gt X h13 hnk, smartTruncGEMap_f_eq_gt X h12 hnj,
                  smartTruncGEMap_f_gt X h23 hnj]
                simp
              · have hijEq : i = j := by omega
                subst hijEq
                by_cases hnk : -(k : ℤ) < -(i : ℤ)
                · rw [smartTruncGEMap_f_eq_gt X h13 hnk, smartTruncGEMap_f_eq_eq X (-(i : ℤ)),
                    Category.id_comp]
                · have hikEq : i = k := by omega
                  subst hikEq
                  rw [smartTruncGEMap_f_eq_eq X (-(i : ℤ)), Category.id_comp]
            · rw [smartTruncGEMap_f_lt X h13 hni hnbi, smartTruncGEMap_f_lt X h12 hni hnbi,
                zero_comp] }
    let c : Cocone F :=
      { pt := X
        ι :=
          { app k := fromSmartTruncGE X (-(k : ℤ))
            naturality {i j} hij := HomologicalComplex.hom_ext _ _ fun n ↦ by
              have hij' : i ≤ j := leOfHom hij
              have hle : -(j : ℤ) ≤ -(i : ℤ) := by omega
              change (smartTruncGEMap X hle).f n ≫ (fromSmartTruncGE X (-(j : ℤ))).f n =
                (fromSmartTruncGE X (-(i : ℤ))).f n ≫ 𝟙 _
              by_cases hni : -(i : ℤ) < n
              · have hnj : -(j : ℤ) < n := by omega
                rw [smartTruncGEMap_f_gt X hle hni, fromSmartTruncGE_f_gt X hnj,
                  fromSmartTruncGE_f_gt X hni]
                simp
              · by_cases hnbi : n = -(i : ℤ)
                · subst hnbi
                  by_cases hnj : -(j : ℤ) < -(i : ℤ)
                  · rw [smartTruncGEMap_f_eq_gt X hle hnj, fromSmartTruncGE_f_gt X hnj,
                      fromSmartTruncGE_f_eq X (-(i : ℤ))]
                    simp
                  · have hji : i = j := by omega
                    subst hji
                    rw [smartTruncGEMap_f_eq_eq X (-(i : ℤ)), Category.id_comp, Category.comp_id]
                · rw [smartTruncGEMap_f_lt X hle hni hnbi, fromSmartTruncGE_f_lt X hni hnbi,
                    zero_comp, Category.comp_id] } }
    have hc : IsColimit c := HomologicalComplex.isColimitOfEval _ _ fun n ↦
      isColimitOfEventuallyIso (F ⋙ HomologicalComplex.eval _ _ n)
        ((HomologicalComplex.eval _ _ n).mapCocone c) (-n + 1).toNat fun k hk ↦ by
          have hnk : -(k : ℤ) < n := by omega
          change IsIso ((fromSmartTruncGE X (-(k : ℤ))).f n)
          rw [fromSmartTruncGE_f_gt X hnk]
          infer_instance
    obtain ⟨j, p, hp⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (isColimitAsSmallNatCocone hc) (𝟙 X)
    let k : ℕ := AsSmall.down.obj j
    refine ⟨-(k : ℤ) - 1, fun n hn ↦ ?_⟩
    have hnot1 : ¬ -(k : ℤ) < n := by omega
    have hnot2 : n ≠ -(k : ℤ) := by omega
    have hp_n : p.f n ≫ (fromSmartTruncGE X (-(k : ℤ))).f n = 𝟙 (X.X n) :=
      HomologicalComplex.congr_hom hp n
    rw [IsZero.iff_id_eq_zero, ← hp_n, fromSmartTruncGE_f_lt X hnot1 hnot2, comp_zero]
  -- 3. Termwise finite presentation via `diskShiftFunctor ⋙ coyoneda.obj (op X)`
  refine ⟨⟨hAbove, hBelow⟩, fun n ↦ (isFinitelyPresentable_moduleCat_iff (X.X n)).mp ?_⟩
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let diskShiftFunctor : ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
    { obj M := (chainShift n).obj (diskComplex M)
      map f := (chainShift n).map (diskComplexMap f)
      map_id M := by
        rw [← (chainShift n).map_id]
        refine congrArg (chainShift n).map ?_
        refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
        by_cases hk1 : k = 1
        · subst hk1; simp
        · by_cases hk0 : k = 0
          · subst hk0; simp
          · exact (isZero_diskComplex_X M k hk1 hk0).eq_of_src _ _
      map_comp f g := by
        rw [← (chainShift n).map_comp]
        refine congrArg (chainShift n).map ?_
        refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
        by_cases hk1 : k = 1
        · subst hk1; simp
        · by_cases hk0 : k = 0
          · subst hk0; simp
          · exact (isZero_diskComplex_X _ k hk1 hk0).eq_of_src _ _ }
  have hPresDisk : ∀ (J : Type u) [Category.{u} J] [IsFiltered J],
      PreservesColimitsOfShape J diskShiftFunctor := fun J _ _ ↦
    ⟨fun {G} ↦ ⟨fun {c} hc ↦ ⟨HomologicalComplex.isColimitOfEval _ _ fun k ↦ by
      by_cases hk1 : k = n + 1
      · subst hk1
        let c1 :=
          (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) (n + 1)).mapCocone
            (diskShiftFunctor.mapCocone c)
        let eNat : (G ⋙ diskShiftFunctor) ⋙ HomologicalComplex.eval _ _ (n + 1) ≅ G :=
          NatIso.ofComponents (fun j ↦ chainShiftDiskComplexXIsoSucc (G.obj j) n)
            fun φ ↦ chainShift_map_diskComplexMap_f_succ (G.map φ) n
        exact IsColimit.precomposeHomEquiv eNat.symm c1
          (IsColimit.ofIsoColimit hc (Cocone.ext (chainShiftDiskComplexXIsoSucc c.pt n).symm
            fun j ↦ by
              let φ : G.obj j ⟶ c.pt := c.ι.app j
              change φ ≫ (chainShiftDiskComplexXIsoSucc c.pt n).inv =
                (chainShiftDiskComplexXIsoSucc (G.obj j) n).inv ≫
                  ((chainShift n).map (diskComplexMap φ)).f (n + 1)
              rw [← cancel_mono (chainShiftDiskComplexXIsoSucc c.pt n).hom, Category.assoc,
                Iso.inv_hom_id, Category.comp_id, Category.assoc,
                chainShift_map_diskComplexMap_f_succ φ n, Iso.inv_hom_id_assoc]))
      · by_cases hk0 : k = n
        · subst hk0
          let c0 := (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) k).mapCocone
            (diskShiftFunctor.mapCocone c)
          let eNat : (G ⋙ diskShiftFunctor) ⋙ HomologicalComplex.eval _ _ k ≅ G :=
            NatIso.ofComponents (fun j ↦ chainShiftDiskComplexXIsoSelf (G.obj j) k)
              fun φ ↦ chainShift_map_diskComplexMap_f_self (G.map φ) k
          exact IsColimit.precomposeHomEquiv eNat.symm c0
            (IsColimit.ofIsoColimit hc (Cocone.ext (chainShiftDiskComplexXIsoSelf c.pt k).symm
              fun j ↦ by
                let φ : G.obj j ⟶ c.pt := c.ι.app j
                change φ ≫ (chainShiftDiskComplexXIsoSelf c.pt k).inv =
                  (chainShiftDiskComplexXIsoSelf (G.obj j) k).inv ≫
                    ((chainShift k).map (diskComplexMap φ)).f k
                rw [← cancel_mono (chainShiftDiskComplexXIsoSelf c.pt k).hom, Category.assoc,
                  Iso.inv_hom_id, Category.comp_id, Category.assoc,
                  chainShift_map_diskComplexMap_f_self φ k, Iso.inv_hom_id_assoc]))
        · exact
            { desc _ := 0
              fac s j := (isZero_chainShift_diskComplex_X (G.obj j) n k hk1 hk0).eq_of_src _ _
              uniq s m _ := (isZero_chainShift_diskComplex_X c.pt n k hk1 hk0).eq_of_src _ _ }⟩⟩⟩
  let isoAdj : coyoneda.obj (op (X.X n)) ≅ diskShiftFunctor ⋙ coyoneda.obj (op X) :=
    NatIso.ofComponents
      (fun M ↦
        { hom := TypeCat.ofHom fun f₀ ↦ liftToChainShiftDisk X M n f₀
          inv := TypeCat.ofHom fun f ↦ f.f n ≫ (chainShiftDiskComplexXIsoSelf M n).hom
          hom_inv_id := by ext f₀; simp
          inv_hom_id := by ext f; exact (eq_liftToChainShiftDisk f).symm })
      fun {M₁ M₂} φ ↦ by
        ext f₀
        change liftToChainShiftDisk X M₂ n (f₀ ≫ φ) =
          liftToChainShiftDisk X M₁ n f₀ ≫ (chainShift n).map (diskComplexMap φ)
        rw [eq_liftToChainShiftDisk (liftToChainShiftDisk X M₁ n f₀ ≫
          (chainShift n).map (diskComplexMap φ))]
        congr 1
        rw [HomologicalComplex.comp_f, liftToChainShiftDisk_f_self, Category.assoc,
          chainShift_map_diskComplexMap_f_self φ n]
        simp
  refine ⟨fun J _ _ ↦ ?_⟩
  have : PreservesColimitsOfShape J diskShiftFunctor := hPresDisk J
  exact preservesColimitsOfShape_of_natIso isoAdj.symm

/-- A chain complex `X` in `ChainComplex (ModuleCat.{u} R) ℤ` is categorically finitely presentable
(`IsFinitelyPresentable.{u} X`) if and only if `X` is bounded and every term `X.X n` is a finitely
presented `R`-module. -/
theorem isFinitelyPresentable_chainComplex_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsFinitelyPresentable.{u} X ↔
      IsBounded X ∧ ∀ n : ℤ, Module.FinitePresentation R ↑(X.X n) :=
  ⟨fun h ↦ @bounded_and_fp_of_isFinitelyPresentable R _ X h,
    fun ⟨hB, hFP⟩ ↦ isFinitelyPresentable_of_bounded_fp X hB hFP⟩

end CompactCharacterization

section FpComplexes

variable (R : Type u) [Ring R]

/-- The object property of categorically finitely presentable chain complexes in
`ChainComplex (ModuleCat.{u} R) ℤ`. -/
def fpComplexes : ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  fun X ↦ IsFinitelyPresentable.{u} X

theorem fpComplexes_def :
    fpComplexes R = fun X : ChainComplex (ModuleCat.{u} R) ℤ ↦ IsFinitelyPresentable.{u} X := rfl

variable {R} in
@[simp, grind =]
theorem fpComplexes_iff {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    fpComplexes R X ↔ IsFinitelyPresentable.{u} X := Iff.rfl

/-- Equality of object properties
$\mathcal{FP}_{C(R)} = \mathscr{C}^b(\mathcal{FP}_{R\text{-Mod}})$. -/
theorem fpComplexes_eq_boundedTermwiseClass :
    fpComplexes R = boundedTermwiseClass (fpModules R) := by
  ext X
  exact isFinitelyPresentable_chainComplex_iff X

end FpComplexes

end Papers.arxiv_2203_01067
