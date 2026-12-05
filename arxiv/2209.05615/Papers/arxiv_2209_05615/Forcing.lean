module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05615.AlternationHierarchy

import PaperLib.ModelTheory.Saturation.ElementaryChain
import Mathlib.ModelTheory.Skolem

/-!
# Strong Forcing with Elementary Extensions

This module formalizes the infinitary formula syntax with primitive existential quantification
(`ForcingFormula`), its canonical semantic bridges to `FirstOrder.Language.BoundedFormulaInf` and
`FirstOrder.Language.BoundedFormula`, the strong forcing relation (`StrongForcing`) over elementary
extensions, cross-universe persistence and isomorphism invariance, finitary truth agreement,
decision extensions, downward witness shrinking with cardinal bounds, and the elementary
amalgamation no-choices lemma.

## Main declarations

- `Papers.arxiv_2209_05615.ForcingFormula`, `Papers.arxiv_2209_05615.ForcingFormula.Realize`,
  `Papers.arxiv_2209_05615.ForcingFormula.IsFinitary`,
  `Papers.arxiv_2209_05615.ForcingFormula.IsQF`,
  `Papers.arxiv_2209_05615.ForcingFormula.toBoundedFormulaInf`,
  `Papers.arxiv_2209_05615.ForcingFormula.ofBoundedFormula`,
  `Papers.arxiv_2209_05615.ForcingFormula.ofBoundedFormulaInf`: infinitary forcing syntax and
  bridges to `BoundedFormulaInf` and `BoundedFormula`.
- `Papers.arxiv_2209_05615.StrongForcing`,
  `Papers.arxiv_2209_05615.StrongForcing.of_elementaryEmbedding`,
  `Papers.arxiv_2209_05615.strongForcing_iff_of_equiv`,
  `Papers.arxiv_2209_05615.finitary_forcing_iff_realize`,
  `Papers.arxiv_2209_05615.Decides`, `Papers.arxiv_2209_05615.not_strongForcing_and_not`,
  `Papers.arxiv_2209_05615.exists_elementary_decides`,
  `Papers.arxiv_2209_05615.strongForcing_of_decides`,
  `Papers.arxiv_2209_05615.exists_elementary_decides_card_le`: strong forcing, cross-universe
  persistence, finitary truth agreement, decision extensions, and elementary-amalgamation
  determinism.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 2.1 (Infinitary languages): `ForcingFormula`.
- Section 3.1 (Strong forcing): `StrongForcing`,
   (`finitary_forcing_iff_realize`),
   (`StrongForcing.of_elementaryEmbedding`),
   (`exists_elementary_decides`).
- Section 3.1.1 (Elementary amalgamation determinism):
   (`strongForcing_of_decides`).

## Formalization Notes

None in this module. (See `Papers.arxiv_2209_05615.WeakForcing` for the fragment-closure
discrepancy in Section 2.1 / Section 3.1.1.)
-/

public section

universe u v uι uα w w₁ w₂ w₃

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Infinitary Forcing Syntax and Bridges to `BoundedFormulaInf` -/

section ForcingSyntax

/-- Infinitary first-order formulas with primitive negation, binary and infinitary conjunction and
disjunction, and primitive existential and universal quantification, matching the recursive syntax
used to define strong forcing over elementary extensions. -/
inductive ForcingFormula (L : Language.{u, v}) (ι : Type uι) (α : Type uα) :
    ℕ → Type (max u v uα uι)
  | falsum {m : ℕ} : ForcingFormula L ι α m
  | equal {m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin m)) : ForcingFormula L ι α m
  | rel {m l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) : ForcingFormula L ι α m
  | not {m : ℕ} (φ : ForcingFormula L ι α m) : ForcingFormula L ι α m
  | and {m : ℕ} (φ ψ : ForcingFormula L ι α m) : ForcingFormula L ι α m
  | or {m : ℕ} (φ ψ : ForcingFormula L ι α m) : ForcingFormula L ι α m
  | iSup {m : ℕ} (φs : ι → ForcingFormula L ι α m) : ForcingFormula L ι α m
  | iInf {m : ℕ} (φs : ι → ForcingFormula L ι α m) : ForcingFormula L ι α m
  | ex {m : ℕ} (φ : ForcingFormula L ι α (m + 1)) : ForcingFormula L ι α m
  | all {m : ℕ} (φ : ForcingFormula L ι α (m + 1)) : ForcingFormula L ι α m

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m : ℕ}

namespace ForcingFormula

/-- Tarski satisfaction for `ForcingFormula` in an `L`-structure `M`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] :
    ∀ {m : ℕ}, ForcingFormula L ι α m → (α → M) → (Fin m → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .not φ, v, xs => ¬ Realize φ v xs
  | _, .and φ ψ, v, xs => Realize φ v xs ∧ Realize ψ v xs
  | _, .or φ ψ, v, xs => Realize φ v xs ∨ Realize ψ v xs
  | _, .iSup φs, v, xs => ∃ i, Realize (φs i) v xs
  | _, .iInf φs, v, xs => ∀ i, Realize (φs i) v xs
  | _, .ex φ, v, xs => ∃ y : M, Realize φ v (Fin.snoc xs y)
  | _, .all φ, v, xs => ∀ y : M, Realize φ v (Fin.snoc xs y)

@[simp]
theorem realize_falsum {M : Type w} [L.Structure M] {v : α → M} {xs : Fin m → M} :
    (ForcingFormula.falsum : ForcingFormula L ι α m).Realize v xs ↔ False := Iff.rfl

@[simp]
theorem realize_equal {M : Type w} [L.Structure M] {t₁ t₂ : L.Term (α ⊕ Fin m)}
    {v : α → M} {xs : Fin m → M} :
    (ForcingFormula.equal t₁ t₂ : ForcingFormula L ι α m).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp]
theorem realize_rel {M : Type w} [L.Structure M] {l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (α ⊕ Fin m)} {v : α → M} {xs : Fin m → M} :
    (ForcingFormula.rel R ts : ForcingFormula L ι α m).Realize v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp]
theorem realize_not {M : Type w} [L.Structure M] {φ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} :
    φ.not.Realize v xs ↔ ¬ φ.Realize v xs := Iff.rfl

@[simp]
theorem realize_and {M : Type w} [L.Structure M] {φ ψ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} :
    (φ.and ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := Iff.rfl

@[simp]
theorem realize_or {M : Type w} [L.Structure M] {φ ψ : ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} :
    (φ.or ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := Iff.rfl

@[simp]
theorem realize_iSup {M : Type w} [L.Structure M] {φs : ι → ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} :
    (ForcingFormula.iSup φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs := Iff.rfl

@[simp]
theorem realize_iInf {M : Type w} [L.Structure M] {φs : ι → ForcingFormula L ι α m}
    {v : α → M} {xs : Fin m → M} :
    (ForcingFormula.iInf φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs := Iff.rfl

@[simp]
theorem realize_ex {M : Type w} [L.Structure M] {φ : ForcingFormula L ι α (m + 1)}
    {v : α → M} {xs : Fin m → M} :
    φ.ex.Realize v xs ↔ ∃ y : M, φ.Realize v (Fin.snoc xs y) := Iff.rfl

@[simp]
theorem realize_all {M : Type w} [L.Structure M] {φ : ForcingFormula L ι α (m + 1)}
    {v : α → M} {xs : Fin m → M} :
    φ.all.Realize v xs ↔ ∀ y : M, φ.Realize v (Fin.snoc xs y) := Iff.rfl

/-- Predicate asserting that a `ForcingFormula` contains no infinitary disjunctions or
conjunctions (`iSup` / `iInf`). -/
@[expose]
def IsFinitary : ∀ {m : ℕ}, ForcingFormula L ι α m → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .not φ => IsFinitary φ
  | _, .and φ ψ => IsFinitary φ ∧ IsFinitary ψ
  | _, .or φ ψ => IsFinitary φ ∧ IsFinitary ψ
  | _, .iSup _ => False
  | _, .iInf _ => False
  | _, .ex φ => IsFinitary φ
  | _, .all φ => IsFinitary φ

@[simp] theorem isFinitary_falsum : (ForcingFormula.falsum : ForcingFormula L ι α m).IsFinitary :=
  trivial

@[simp] theorem isFinitary_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    (ForcingFormula.equal t₁ t₂ : ForcingFormula L ι α m).IsFinitary := trivial

@[simp] theorem isFinitary_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (ForcingFormula.rel R ts : ForcingFormula L ι α m).IsFinitary := trivial

@[simp] theorem isFinitary_not (φ : ForcingFormula L ι α m) :
    φ.not.IsFinitary ↔ φ.IsFinitary := Iff.rfl

@[simp] theorem isFinitary_and (φ ψ : ForcingFormula L ι α m) :
    (φ.and ψ).IsFinitary ↔ φ.IsFinitary ∧ ψ.IsFinitary := Iff.rfl

@[simp] theorem isFinitary_or (φ ψ : ForcingFormula L ι α m) :
    (φ.or ψ).IsFinitary ↔ φ.IsFinitary ∧ ψ.IsFinitary := Iff.rfl

@[simp] theorem isFinitary_iSup (φs : ι → ForcingFormula L ι α m) :
    (ForcingFormula.iSup φs).IsFinitary ↔ False := Iff.rfl

@[simp] theorem isFinitary_iInf (φs : ι → ForcingFormula L ι α m) :
    (ForcingFormula.iInf φs).IsFinitary ↔ False := Iff.rfl

@[simp] theorem isFinitary_ex (φ : ForcingFormula L ι α (m + 1)) :
    φ.ex.IsFinitary ↔ φ.IsFinitary := Iff.rfl

@[simp] theorem isFinitary_all (φ : ForcingFormula L ι α (m + 1)) :
    φ.all.IsFinitary ↔ φ.IsFinitary := Iff.rfl

/-- Predicate asserting that a `ForcingFormula` is quantifier-free (contains no `ex` or `all`). -/
@[expose]
def IsQF : ∀ {m : ℕ}, ForcingFormula L ι α m → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .not φ => IsQF φ
  | _, .and φ ψ => IsQF φ ∧ IsQF ψ
  | _, .or φ ψ => IsQF φ ∧ IsQF ψ
  | _, .iSup φs => ∀ i, IsQF (φs i)
  | _, .iInf φs => ∀ i, IsQF (φs i)
  | _, .ex _ => False
  | _, .all _ => False

@[simp] theorem isQF_falsum : (ForcingFormula.falsum : ForcingFormula L ι α m).IsQF := trivial

@[simp] theorem isQF_equal (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    (ForcingFormula.equal t₁ t₂ : ForcingFormula L ι α m).IsQF := trivial

@[simp] theorem isQF_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (ForcingFormula.rel R ts : ForcingFormula L ι α m).IsQF := trivial

@[simp] theorem isQF_not (φ : ForcingFormula L ι α m) : φ.not.IsQF ↔ φ.IsQF := Iff.rfl

@[simp] theorem isQF_and (φ ψ : ForcingFormula L ι α m) :
    (φ.and ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl

@[simp] theorem isQF_or (φ ψ : ForcingFormula L ι α m) :
    (φ.or ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl

@[simp] theorem isQF_iSup (φs : ι → ForcingFormula L ι α m) :
    (ForcingFormula.iSup φs).IsQF ↔ ∀ i, (φs i).IsQF := Iff.rfl

@[simp] theorem isQF_iInf (φs : ι → ForcingFormula L ι α m) :
    (ForcingFormula.iInf φs).IsQF ↔ ∀ i, (φs i).IsQF := Iff.rfl

@[simp] theorem isQF_ex (φ : ForcingFormula L ι α (m + 1)) : φ.ex.IsQF ↔ False := Iff.rfl

@[simp] theorem isQF_all (φ : ForcingFormula L ι α (m + 1)) : φ.all.IsQF ↔ False := Iff.rfl

/-- Translation of a finitary `ForcingFormula` to a Mathlib `FirstOrder.Language.BoundedFormula`. -/
def toBoundedFormula : ∀ {m : ℕ} (φ : ForcingFormula L ι α m), φ.IsFinitary → L.BoundedFormula α m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, _ => .equal t₁ t₂
  | _, .rel R ts, _ => .rel R ts
  | _, .not φ, h => (φ.toBoundedFormula h).not
  | _, .and φ ψ, h => φ.toBoundedFormula h.1 ⊓ ψ.toBoundedFormula h.2
  | _, .or φ ψ, h => φ.toBoundedFormula h.1 ⊔ ψ.toBoundedFormula h.2
  | _, .iSup _, h => h.elim
  | _, .iInf _, h => h.elim
  | _, .ex φ, h => (φ.toBoundedFormula h).ex
  | _, .all φ, h => (φ.toBoundedFormula h).all

theorem realize_toBoundedFormula {M : Type w} [L.Structure M]
    {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary) (v : α → M) (xs : Fin m → M) :
    (φ.toBoundedFormula hφ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | not φ ih =>
    simp only [toBoundedFormula, BoundedFormula.realize_not, realize_not, ih hφ xs]
  | and φ ψ ihφ ihψ =>
    simp only [toBoundedFormula, BoundedFormula.realize_inf, realize_and, ihφ hφ.1 xs, ihψ hφ.2 xs]
  | or φ ψ ihφ ihψ =>
    simp only [toBoundedFormula, BoundedFormula.realize_sup, realize_or, ihφ hφ.1 xs, ihψ hφ.2 xs]
  | iSup _ => exact hφ.elim
  | iInf _ => exact hφ.elim
  | ex φ ih =>
    simp only [toBoundedFormula, BoundedFormula.realize_ex, realize_ex]
    exact exists_congr fun y ↦ ih hφ (Fin.snoc xs y)
  | all φ ih =>
    simp only [toBoundedFormula, BoundedFormula.realize_all, realize_all]
    exact forall_congr' fun y ↦ ih hφ (Fin.snoc xs y)

theorem IsFinitary.realize_iff_of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N)
    {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary) (v : α → M) (xs : Fin m → M) :
    φ.Realize (j ∘ v) (j ∘ xs) ↔ φ.Realize v xs := by
  rw [← realize_toBoundedFormula hφ, ← realize_toBoundedFormula hφ]
  exact j.map_boundedFormula (φ.toBoundedFormula hφ) v xs

/-- Canonical translation from `ForcingFormula` to `FirstOrder.Language.BoundedFormulaInf`. -/
@[expose]
def toBoundedFormulaInf : ∀ {m : ℕ}, ForcingFormula L ι α m → L.BoundedFormulaInf ι α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .not φ => φ.toBoundedFormulaInf.not
  | _, .and φ ψ => φ.toBoundedFormulaInf ⊓ ψ.toBoundedFormulaInf
  | _, .or φ ψ => φ.toBoundedFormulaInf ⊔ ψ.toBoundedFormulaInf
  | _, .iSup φs => .iSup fun i ↦ (φs i).toBoundedFormulaInf
  | _, .iInf φs => .iInf fun i ↦ (φs i).toBoundedFormulaInf
  | _, .ex φ => φ.toBoundedFormulaInf.ex
  | _, .all φ => φ.toBoundedFormulaInf.all

theorem realize_toBoundedFormulaInf {M : Type w} [L.Structure M]
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    φ.toBoundedFormulaInf.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | not _ ih => simp [toBoundedFormulaInf, ih xs]
  | and _ _ ih₁ ih₂ => simp [toBoundedFormulaInf, ih₁ xs, ih₂ xs]
  | or _ _ ih₁ ih₂ => simp [toBoundedFormulaInf, ih₁ xs, ih₂ xs]
  | iSup _ ih =>
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iSup, realize_iSup]
    exact exists_congr fun i ↦ ih i xs
  | iInf _ ih =>
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iInf, realize_iInf]
    exact forall_congr' fun i ↦ ih i xs
  | ex _ ih =>
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_ex, realize_ex]
    exact exists_congr fun y ↦ ih (Fin.snoc xs y)
  | all _ ih =>
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_all, realize_all]
    exact forall_congr' fun y ↦ ih (Fin.snoc xs y)

theorem isInfQF_toBoundedFormulaInf_iff (φ : ForcingFormula L ι α m) :
    IsInfQF φ.toBoundedFormulaInf ↔ φ.IsQF := by
  have haux : ∀ (s : Bool), altSigned s 0 φ.toBoundedFormulaInf ↔ φ.IsQF := by
    induction φ with
    | falsum | equal _ _ | rel _ _ => intro s; simp [toBoundedFormulaInf]
    | not _ ih => intro s; simp [toBoundedFormulaInf, ih (!s)]
    | and _ _ ih₁ ih₂ => intro s; simp [toBoundedFormulaInf, ih₁, ih₂]
    | or _ _ ih₁ ih₂ => intro s; simp [toBoundedFormulaInf, ih₁, ih₂]
    | iSup _ ih | iInf _ ih => intro s; simp [toBoundedFormulaInf, ih]
    | ex _ => intro s; simp [toBoundedFormulaInf, altSigned_ex_zero]
    | all _ => intro s; simp [toBoundedFormulaInf]
  exact (altSigned_zero_iff_isQF true _).symm.trans (haux true)

/-- Canonical translation from `FirstOrder.Language.BoundedFormulaInf` into `ForcingFormula`,
preserving existential quantifiers (`φ.ex`) and negations (`φ.not`) as primitive constructors. -/
@[expose]
def ofBoundedFormulaInf : ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → ForcingFormula L ι α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .ex φ => .ex (ofBoundedFormulaInf φ)
  | _, .not φ => .not (ofBoundedFormulaInf φ)
  | _, .imp φ ψ => .or (.not (ofBoundedFormulaInf φ)) (ofBoundedFormulaInf ψ)
  | _, .all φ => .all (ofBoundedFormulaInf φ)
  | _, .iSup φs => .iSup fun i ↦ ofBoundedFormulaInf (φs i)
  | _, .iInf φs => .iInf fun i ↦ ofBoundedFormulaInf (φs i)

/-- Canonical embedding of finitary `FirstOrder.Language.BoundedFormula` into `ForcingFormula`. -/
@[expose]
def ofBoundedFormula (φ : L.BoundedFormula α m) : ForcingFormula L ι α m :=
  ofBoundedFormulaInf (φ.toInf : L.BoundedFormulaInf ι α m)

theorem realize_ofBoundedFormulaInf {M : Type w} [L.Structure M]
    (φ : L.BoundedFormulaInf ι α m) (v : α → M) (xs : Fin m → M) :
    (ofBoundedFormulaInf φ).Realize v xs ↔ φ.Realize v xs := by
  fun_induction ofBoundedFormulaInf φ with
  | case1 | case2 | case3 => rfl
  | case4 _ φ ih =>
    simp only [realize_ex, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_all,
      BoundedFormulaInf.realize_falsum, imp_false, not_forall, not_not]
    exact exists_congr fun y ↦ ih (Fin.snoc xs y)
  | case5 _ φ _ ih =>
    simp only [realize_not, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_falsum,
      imp_false]
    exact not_congr (ih xs)
  | case6 _ φ ψ _ _ ih₁ ih₂ =>
    simp only [realize_or, realize_not, BoundedFormulaInf.realize_imp, ih₁ xs, ih₂ xs,
      imp_iff_not_or]
  | case7 _ φ ih =>
    simp only [realize_all, BoundedFormulaInf.realize_all]
    exact forall_congr' fun y ↦ ih (Fin.snoc xs y)
  | case8 _ φs ih =>
    simp only [realize_iSup, BoundedFormulaInf.realize_iSup]
    exact exists_congr fun i ↦ ih i xs
  | case9 _ φs ih =>
    simp only [realize_iInf, BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun i ↦ ih i xs

theorem realize_ofBoundedFormula {M : Type w} [L.Structure M]
    (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin m → M) :
    (ofBoundedFormula (ι := ι) φ).Realize v xs ↔ φ.Realize v xs := by
  rw [ofBoundedFormula, realize_ofBoundedFormulaInf, BoundedFormula.realize_toInf]

private def hasNoInf : ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => hasNoInf φ ∧ hasNoInf ψ
  | _, .all φ => hasNoInf φ
  | _, .iSup _ => False
  | _, .iInf _ => False

private theorem isFinitary_ofBoundedFormulaInf_iff_hasNoInf (φ : L.BoundedFormulaInf ι α m) :
    (ofBoundedFormulaInf φ).IsFinitary ↔ hasNoInf φ := by
  fun_induction ofBoundedFormulaInf φ with
  | case1 | case2 | case3 | case8 | case9 => rfl
  | case4 _ φ ih => simpa [hasNoInf] using ih
  | case5 _ φ _ ih => simpa [hasNoInf] using ih
  | case6 _ φ ψ _ _ ih₁ ih₂ => simpa [hasNoInf] using and_congr ih₁ ih₂
  | case7 _ φ ih => simpa [hasNoInf] using ih

private theorem hasNoInf_toInf (φ : L.BoundedFormula α m) :
    hasNoInf (φ.toInf : L.BoundedFormulaInf ι α m) := by
  induction φ with
  | falsum => simp [hasNoInf]
  | equal _ _ => simp [hasNoInf]
  | rel _ _ => simp [hasNoInf]
  | imp _ _ ih₁ ih₂ => simp [hasNoInf, ih₁, ih₂]
  | all _ ih => simp [hasNoInf, ih]

theorem isFinitary_ofBoundedFormula (φ : L.BoundedFormula α m) :
    (ofBoundedFormula (ι := ι) φ).IsFinitary :=
  (isFinitary_ofBoundedFormulaInf_iff_hasNoInf _).2 (hasNoInf_toInf φ)

theorem isQF_ofBoundedFormulaInf_iff (φ : L.BoundedFormulaInf ι α m) :
    (ofBoundedFormulaInf φ).IsQF ↔ IsInfQF φ := by
  have haux : ∀ (s : Bool), (ofBoundedFormulaInf φ).IsQF ↔ altSigned s 0 φ := by
    fun_induction ofBoundedFormulaInf φ with
    | case1 | case2 | case3 => intro s; simp
    | case4 _ _ _ => intro s; simp
    | case5 _ _ _ ih => intro s; simpa using ih (!s)
    | case6 _ _ _ _ _ ih₁ ih₂ => intro s; simpa using and_congr (ih₁ (!s)) (ih₂ s)
    | case7 _ _ _ => intro s; simp
    | case8 _ _ ih => intro s; exact forall_congr' fun i ↦ ih i s
    | case9 _ _ ih => intro s; exact forall_congr' fun i ↦ ih i s
  exact (haux true).trans (altSigned_zero_iff_isQF true φ)

end ForcingFormula

end ForcingSyntax

/-! ### 2. Strong Forcing Relation and Cross-Universe Persistence -/

section StrongForcingSection

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Downward Löwenheim–Skolem cardinal bound: every subset `s` of an `L`-structure `M` with
`#s ≤ κ`, `L.card ≤ κ`, and `ℵ₀ ≤ κ` lies inside an elementary substructure `S ⪯ M` of
cardinality at most `κ` (including when `M` is empty or smaller than `κ`). -/
private theorem exists_elementarySubstructure_card_le {M : Type w₁} [L.Structure M]
    (s : Set M) (κ : Cardinal.{w₂}) (h1 : ℵ₀ ≤ κ)
    (h2 : Cardinal.lift.{w₂} #s ≤ Cardinal.lift.{w₁} κ)
    (h3 : Cardinal.lift.{w₂} L.card ≤ Cardinal.lift.{max u v} κ) :
    ∃ S : L.ElementarySubstructure M, s ⊆ S ∧ Cardinal.lift.{w₂} #S ≤ Cardinal.lift.{w₁} κ := by
  rcases le_total (Cardinal.lift.{w₂} #M) (Cardinal.lift.{w₁} κ) with hle | hge
  · refine ⟨⊤, fun _ _ ↦ trivial, ?_⟩
    have heq : #(⊤ : L.ElementarySubstructure M) = #M :=
      Cardinal.mk_congr (Equiv.Set.univ M)
    rw [heq]
    exact hle
  · obtain ⟨S, hsS, hScard⟩ := exists_elementarySubstructure_card_eq L s κ h1 h2 h3 hge
    exact ⟨S, hsS, hScard.le⟩

/-- Single-sorted Downward Löwenheim–Skolem factoring an elementary embedding `j : M ↪ₑ[L] N`
(together with a small subset `s ⊆ N`) through a structure `E` in `Type (max u v w)`. -/
private theorem exists_factor_small_elementaryEmbedding {M : Type (max u v w)} {N : Type w₁}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) (s : Set N)
    (hs : Cardinal.lift.{max u v w} #s ≤
      Cardinal.lift.{w₁} (max ℵ₀ (max (Cardinal.lift.{w} L.card) #M))) :
    ∃ (E : Type (max u v w)) (_ : L.Structure E) (i : E ↪ₑ[L] N) (j₀ : M ↪ₑ[L] E),
      i.comp j₀ = j ∧ s ⊆ Set.range i := by
  let κ : Cardinal.{max u v w} := max ℵ₀ (max (Cardinal.lift.{w} L.card) #M)
  have h1 : ℵ₀ ≤ κ := le_max_left _ _
  have hL : Cardinal.lift.{max u v w} L.card ≤ Cardinal.lift.{max u v} κ := by
    have hL' : Cardinal.lift.{w} L.card ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
    simpa [Cardinal.lift_lift] using Cardinal.lift_le.{max u v}.2 hL'
  have hM : Cardinal.lift.{max u v w} #(Set.range j) ≤ Cardinal.lift.{w₁} κ := by
    have hrg : Cardinal.lift.{max u v w} #(Set.range j) ≤ Cardinal.lift.{w₁} #M :=
      Cardinal.mk_range_le_lift (f := j)
    have hM' : #M ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
    exact hrg.trans (Cardinal.lift_le.2 hM')
  have hunion : Cardinal.lift.{max u v w} #(Set.range j ∪ s : Set N) ≤ Cardinal.lift.{w₁} κ := by
    calc
      Cardinal.lift.{max u v w} #(Set.range j ∪ s : Set N)
          ≤ Cardinal.lift.{max u v w} (#(Set.range j) + #s) :=
            Cardinal.lift_le.2 (Cardinal.mk_union_le _ _)
      _ = Cardinal.lift.{max u v w} #(Set.range j) + Cardinal.lift.{max u v w} #s :=
            Cardinal.lift_add _ _
      _ ≤ Cardinal.lift.{w₁} κ + Cardinal.lift.{w₁} κ := add_le_add hM hs
      _ = Cardinal.lift.{w₁} (κ + κ) := (Cardinal.lift_add _ _).symm
      _ = Cardinal.lift.{w₁} κ := by rw [Cardinal.add_eq_self h1]
  obtain ⟨S, hsub, hScard⟩ := exists_elementarySubstructure_card_le (Set.range j ∪ s) κ h1 hunion hL
  have hScard_out : Cardinal.lift.{max u v w} #S ≤ Cardinal.lift.{w₁} #κ.out := by
    rw [Cardinal.mk_out]; exact hScard
  obtain ⟨fEmb⟩ := Cardinal.lift_mk_le'.1 hScard_out
  have hSmall : Small.{max u v w} S := small_of_injective fEmb.injective
  let e : S ≃ Shrink.{max u v w} S := equivShrink S
  let E : Type (max u v w) := Shrink.{max u v w} S
  let _ : L.Structure E := e.inducedStructure
  let eIso : S ≃[L] E := e.inducedStructureEquiv
  let i : E ↪ₑ[L] N := S.subtype.comp eIso.symm.toElementaryEmbedding
  have hi_range : ∀ x : N, x ∈ S → x ∈ Set.range i := fun x hx ↦
    ⟨eIso ⟨x, hx⟩, by simp [i]⟩
  let j₀Fun : M → E := fun x ↦ eIso ⟨j x, hsub (Or.inl ⟨x, rfl⟩)⟩
  have hij : ∀ x : M, i (j₀Fun x) = j x := fun x ↦ by simp [i, j₀Fun]
  let j₀ : M ↪ₑ[L] E :=
    { toFun := j₀Fun
      map_formula' := fun {n} φ xs ↦ by
        have h1' := i.map_formula φ (j₀Fun ∘ xs)
        have hcomp : i ∘ (j₀Fun ∘ xs) = j ∘ xs := funext fun k ↦ hij (xs k)
        rw [hcomp] at h1'
        exact h1'.symm.trans (j.map_formula φ xs) }
  refine ⟨E, inferInstance, i, j₀, ?_, fun x hx ↦ hi_range x (hsub (Or.inr hx))⟩
  ext x
  exact hij x

/-- Auxiliary strong forcing relation defined at the fixed universe `max u v w`. -/
private def strongForcingAux :
    ∀ {m : ℕ}, ForcingFormula L ι α m →
      ∀ (M : Type (max u v w)) [L.Structure M], (α → M) → (Fin m → M) → Prop
  | _, .falsum, _, _, _, _ => False
  | _, .equal t₁ t₂, _, _, v, xs =>
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, _, _, v, xs =>
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .not φ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B),
        ¬ strongForcingAux φ B (j ∘ v) (j ∘ xs)
  | _, .or φ ψ, M, _, v, xs =>
      strongForcingAux φ M v xs ∨ strongForcingAux ψ M v xs
  | _, .and φ ψ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B),
        (∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          strongForcingAux φ C (k ∘ j ∘ v) (k ∘ j ∘ xs)) ∧
        (∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          strongForcingAux ψ C (k ∘ j ∘ v) (k ∘ j ∘ xs))
  | _, .iSup φs, M, _, v, xs =>
      ∃ i, strongForcingAux (φs i) M v xs
  | _, .iInf φs, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (i : ι),
        ∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          strongForcingAux (φs i) C (k ∘ j ∘ v) (k ∘ j ∘ xs)
  | _, .ex φ, M, _, v, xs =>
      ∃ b : M, strongForcingAux φ M v (Fin.snoc xs b)
  | _, .all φ, M, _, v, xs =>
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        ∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          strongForcingAux φ C (k ∘ j ∘ v) (Fin.snoc (k ∘ j ∘ xs) (k b))

private theorem strongForcingAux_of_elementaryEmbedding_same
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N]
    (j : M ↪ₑ[L] N) {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M)
    (hM : strongForcingAux.{u, v, uι, uα, w} φ M v xs) :
    strongForcingAux.{u, v, uι, uα, w} φ N (j ∘ v) (j ∘ xs) := by
  induction φ generalizing M N with
  | falsum => exact hM
  | equal t₁ t₂ =>
    change t₁.realize (Sum.elim (j ∘ v) (j ∘ xs)) = t₂.realize (Sum.elim (j ∘ v) (j ∘ xs))
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term]
    exact congrArg j hM
  | rel R ts =>
    change Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))
    have hterm : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
        j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
      funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
    rw [hterm]
    exact (j.toEmbedding.map_rel R _).2 hM
  | not _ _ => intro B _ k; exact hM B (k.comp j)
  | or _ _ ihφ ihψ =>
    exact hM.elim (fun h ↦ Or.inl (ihφ j v xs h)) (fun h ↦ Or.inr (ihψ j v xs h))
  | and _ _ _ _ => intro B _ k; exact hM B (k.comp j)
  | iSup _ ih => obtain ⟨i, hi⟩ := hM; exact ⟨i, ih i j v xs hi⟩
  | iInf _ _ => intro B _ k i; exact hM B (k.comp j) i
  | ex _ ih =>
    obtain ⟨b, hb⟩ := hM
    exact ⟨j b, by simpa only [Fin.comp_snoc] using ih j v (Fin.snoc xs b) hb⟩
  | all _ _ => intro B _ k b; exact hM B (k.comp j) b

private theorem comp_eq_of_emb_eq {A B C : Type*} [L.Structure A] [L.Structure C]
    {f₁ f₂ : A ↪ₑ[L] C} (h : f₁ = f₂) (g : B → A) : ⇑f₁ ∘ g = ⇑f₂ ∘ g :=
  funext fun x ↦ DFunLike.congr_fun h (g x)

/-- Cross-universe persistence (forward) and downward witness shrinking (backward) for
`strongForcingAux` between `Type (max u v w)` and `Type (max u v w w₁)`. -/
private theorem strongForcingAux_up_and_down :
    ∀ {m : ℕ} (φ : ForcingFormula L ι α m),
      (∀ (M : Type (max u v w)) [L.Structure M] (N : Type (max u v w w₁)) [L.Structure N]
          (j : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M),
        strongForcingAux.{u, v, uι, uα, w} φ M v xs →
        strongForcingAux.{u, v, uι, uα, max w w₁} φ N (j ∘ v) (j ∘ xs)) ∧
      (∀ (M : Type (max u v w)) [L.Structure M] (N : Type (max u v w w₁)) [L.Structure N]
          (j : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M),
        strongForcingAux.{u, v, uι, uα, max w w₁} φ N (j ∘ v) (j ∘ xs) →
        ∃ (E : Type (max u v w)) (_ : L.Structure E) (i : E ↪ₑ[L] N) (j₀ : M ↪ₑ[L] E),
          i.comp j₀ = j ∧ strongForcingAux.{u, v, uι, uα, w} φ E (j₀ ∘ v) (j₀ ∘ xs))
  | _, .falsum =>
    ⟨fun _ _ _ _ _ _ _ h ↦ h, fun M _ N _ j _ _ h ↦ ⟨M, inferInstance, j, .refl L M, rfl, h⟩⟩
  | _, .equal t₁ t₂ =>
    ⟨fun _ _ _ _ j v xs h ↦ by
      change t₁.realize (Sum.elim (j ∘ v) (j ∘ xs)) = t₂.realize (Sum.elim (j ∘ v) (j ∘ xs))
      rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term]
      exact congrArg j h,
     fun M _ N _ j v xs h ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, ?_⟩
      change t₁.realize (Sum.elim (j ∘ v) (j ∘ xs)) = t₂.realize (Sum.elim (j ∘ v) (j ∘ xs)) at h
      rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term] at h
      exact j.injective h⟩
  | _, .rel R ts =>
    ⟨fun _ _ _ _ j v xs h ↦ by
      change Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))
      have hterm : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
          j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
        funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
      rw [hterm]
      exact (j.toEmbedding.map_rel R _).2 h,
     fun M _ N _ j v xs h ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, ?_⟩
      change Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs)) at h
      have hterm : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
          j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
        funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
      rw [hterm] at h
      exact (j.toEmbedding.map_rel R _).1 h⟩
  | _, .not φ =>
    let ih := strongForcingAux_up_and_down φ
    ⟨fun M _ N _ j v xs hM B _ k hB ↦ by
      obtain ⟨E, _, _, j₀, _, hE⟩ := ih.2 M B (k.comp j) v xs hB
      exact hM E j₀ hE,
     fun M _ N _ j v xs hN ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, fun B _ f hB ↦ ?_⟩
      obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
      have hP := ih.1 B P k₁ (f ∘ v) (f ∘ xs) hB
      rw [show (⇑k₁ ∘ ⇑f ∘ v) = ⇑k₂ ∘ ⇑j ∘ v from comp_eq_of_emb_eq hcomm v,
          show (⇑k₁ ∘ ⇑f ∘ xs) = ⇑k₂ ∘ ⇑j ∘ xs from comp_eq_of_emb_eq hcomm xs] at hP
      exact hN P k₂ hP⟩
  | _, .or φ ψ =>
    let ihφ := strongForcingAux_up_and_down φ
    let ihψ := strongForcingAux_up_and_down ψ
    ⟨fun M _ N _ j v xs hM ↦
      hM.elim (fun h ↦ Or.inl (ihφ.1 M N j v xs h)) (fun h ↦ Or.inr (ihψ.1 M N j v xs h)),
     fun M _ N _ j v xs hN ↦
      hN.elim
        (fun h ↦ let ⟨E, iE, i, j₀, hc, hE⟩ := ihφ.2 M N j v xs h
          ⟨E, iE, i, j₀, hc, Or.inl hE⟩)
        (fun h ↦ let ⟨E, iE, i, j₀, hc, hE⟩ := ihψ.2 M N j v xs h
          ⟨E, iE, i, j₀, hc, Or.inr hE⟩)⟩
  | _, .and φ ψ =>
    let ihφ := strongForcingAux_up_and_down φ
    let ihψ := strongForcingAux_up_and_down ψ
    ⟨fun M _ N _ j v xs hM B _ k ↦ by
      obtain ⟨⟨C₁, _, c₁, hC₁⟩, ⟨C₂, _, c₂, hC₂⟩⟩ := hM M (.refl L M)
      constructor
      · obtain ⟨P, _, m₁, m₂, hcomm⟩ :=
          exists_elementary_amalgamation_of_elementary_maps c₁ (k.comp j)
        have hP := ihφ.1 C₁ P m₁ (c₁ ∘ v) (c₁ ∘ xs) hC₁
        rw [show (⇑m₁ ∘ ⇑c₁ ∘ v) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ v from comp_eq_of_emb_eq hcomm v,
            show (⇑m₁ ∘ ⇑c₁ ∘ xs) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ xs from comp_eq_of_emb_eq hcomm xs] at hP
        exact ⟨P, inferInstance, m₂, hP⟩
      · obtain ⟨P, _, m₁, m₂, hcomm⟩ :=
          exists_elementary_amalgamation_of_elementary_maps c₂ (k.comp j)
        have hP := ihψ.1 C₂ P m₁ (c₂ ∘ v) (c₂ ∘ xs) hC₂
        rw [show (⇑m₁ ∘ ⇑c₂ ∘ v) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ v from comp_eq_of_emb_eq hcomm v,
            show (⇑m₁ ∘ ⇑c₂ ∘ xs) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ xs from comp_eq_of_emb_eq hcomm xs] at hP
        exact ⟨P, inferInstance, m₂, hP⟩,
     fun M _ N _ j v xs hN ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, fun B _ f ↦ ?_⟩
      obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
      obtain ⟨⟨C₁, _, m₁, hC₁⟩, ⟨C₂, _, m₂, hC₂⟩⟩ := hN P k₂
      have hv₁ : (⇑m₁ ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m₁.comp k₁) ∘ ⇑f ∘ v :=
        funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm.symm (v a))
      have hxs₁ : (⇑m₁ ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m₁.comp k₁) ∘ ⇑f ∘ xs :=
        funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm.symm (xs a))
      rw [hv₁, hxs₁] at hC₁
      obtain ⟨E₁, _, _, c₁, _, hE₁⟩ := ihφ.2 B C₁ (m₁.comp k₁) (f ∘ v) (f ∘ xs) hC₁
      have hv₂ : (⇑m₂ ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m₂.comp k₁) ∘ ⇑f ∘ v :=
        funext fun a ↦ congrArg m₂ (DFunLike.congr_fun hcomm.symm (v a))
      have hxs₂ : (⇑m₂ ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m₂.comp k₁) ∘ ⇑f ∘ xs :=
        funext fun a ↦ congrArg m₂ (DFunLike.congr_fun hcomm.symm (xs a))
      rw [hv₂, hxs₂] at hC₂
      obtain ⟨E₂, _, _, c₂, _, hE₂⟩ := ihψ.2 B C₂ (m₂.comp k₁) (f ∘ v) (f ∘ xs) hC₂
      exact ⟨⟨E₁, inferInstance, c₁, hE₁⟩, ⟨E₂, inferInstance, c₂, hE₂⟩⟩⟩
  | _, .iSup φs =>
    ⟨fun M _ N _ j v xs ⟨idx, hidx⟩ ↦
      ⟨idx, (strongForcingAux_up_and_down (φs idx)).1 M N j v xs hidx⟩,
     fun M _ N _ j v xs ⟨idx, hidx⟩ ↦
      let ⟨E, iE, i, j₀, hc, hE⟩ := (strongForcingAux_up_and_down (φs idx)).2 M N j v xs hidx
      ⟨E, iE, i, j₀, hc, ⟨idx, hE⟩⟩⟩
  | _, .iInf φs =>
    ⟨fun M _ N _ j v xs hM B _ k idx ↦ by
      obtain ⟨C, _, c, hC⟩ := hM M (.refl L M) idx
      obtain ⟨P, _, m₁, m₂, hcomm⟩ :=
        exists_elementary_amalgamation_of_elementary_maps c (k.comp j)
      have hP := (strongForcingAux_up_and_down (φs idx)).1 C P m₁ (c ∘ v) (c ∘ xs) hC
      rw [show (⇑m₁ ∘ ⇑c ∘ v) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ v from comp_eq_of_emb_eq hcomm v,
          show (⇑m₁ ∘ ⇑c ∘ xs) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ xs from comp_eq_of_emb_eq hcomm xs] at hP
      exact ⟨P, inferInstance, m₂, hP⟩,
     fun M _ N _ j v xs hN ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, fun B _ f idx ↦ ?_⟩
      obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
      obtain ⟨C, _, m, hC⟩ := hN P k₂ idx
      have hv : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m.comp k₁) ∘ ⇑f ∘ v :=
        funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (v a))
      have hxs : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m.comp k₁) ∘ ⇑f ∘ xs :=
        funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (xs a))
      rw [hv, hxs] at hC
      obtain ⟨E, _, _, c, _, hE⟩ :=
        (strongForcingAux_up_and_down (φs idx)).2 B C (m.comp k₁) (f ∘ v) (f ∘ xs) hC
      exact ⟨E, inferInstance, c, hE⟩⟩
  | _, .ex φ =>
    let ih := strongForcingAux_up_and_down φ
    ⟨fun M _ N _ j v xs ⟨b, hb⟩ ↦
      ⟨j b, by simpa only [Fin.comp_snoc] using ih.1 M N j v (Fin.snoc xs b) hb⟩,
     fun M _ N _ j v xs ⟨b, hb⟩ ↦ by
      have hs : Cardinal.lift.{max u v w} #({b} : Set N) ≤
          Cardinal.lift.{max u v w w₁} (max ℵ₀ (max (Cardinal.lift.{w} L.card) #M)) := by
        simp [Cardinal.one_le_aleph0]
      obtain ⟨M₁, _, i₁, j₁, hc₁, hsub⟩ := exists_factor_small_elementaryEmbedding j {b} hs
      obtain ⟨b₁, hb₁⟩ := hsub rfl
      have hsnoc : ⇑i₁ ∘ Fin.snoc (⇑j₁ ∘ xs) b₁ = Fin.snoc (⇑j ∘ xs) b := by
        ext r
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · simp [hb₁]
        · simp [← DFunLike.congr_fun hc₁ (xs r₀)]
      have hv₁ : ⇑i₁ ∘ ⇑j₁ ∘ v = ⇑j ∘ v := comp_eq_of_emb_eq hc₁ v
      rw [← hv₁, ← hsnoc] at hb
      obtain ⟨E, _, i₂, j₂, hc₂, hE⟩ := ih.2 M₁ N i₁ (j₁ ∘ v) (Fin.snoc (j₁ ∘ xs) b₁) hb
      refine ⟨E, inferInstance, i₂, j₂.comp j₁, ?_, j₂ b₁, ?_⟩
      · rw [← ElementaryEmbedding.comp_assoc, hc₂, hc₁]
      · rw [Fin.comp_snoc] at hE; exact hE⟩
  | _, .all φ =>
    let ih := strongForcingAux_up_and_down φ
    ⟨fun M _ N _ j v xs hM B' _ k b' ↦ by
      have hs : Cardinal.lift.{max u v w} #({b'} : Set B') ≤
          Cardinal.lift.{max u v w w₁} (max ℵ₀ (max (Cardinal.lift.{w} L.card) #M)) := by
        simp [Cardinal.one_le_aleph0]
      obtain ⟨B, _, iB, f, hcB, hsub⟩ :=
        exists_factor_small_elementaryEmbedding (k.comp j) {b'} hs
      obtain ⟨b, hb⟩ := hsub rfl
      obtain ⟨C, _, c, hC⟩ := hM B f b
      obtain ⟨P, _, m₁, m₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps c iB
      have hP := ih.1 C P m₁ (c ∘ f ∘ v) (Fin.snoc (c ∘ f ∘ xs) (c b)) hC
      have hv : (⇑m₁ ∘ ⇑c ∘ ⇑f ∘ v) = ⇑m₂ ∘ ⇑k ∘ ⇑j ∘ v := by
        funext a
        change (m₁.comp c) (f (v a)) = m₂ (k (j (v a)))
        rw [DFunLike.congr_fun hcomm (f (v a))]
        exact congrArg m₂ (DFunLike.congr_fun hcB (v a))
      have hsnoc : (⇑m₁ ∘ Fin.snoc (⇑c ∘ ⇑f ∘ xs) (c b)) =
          Fin.snoc (⇑m₂ ∘ ⇑k ∘ ⇑j ∘ xs) (m₂ b') := by
        ext r
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · simp only [Function.comp_apply, Fin.snoc_last]
          change (m₁.comp c) b = m₂ b'
          rw [DFunLike.congr_fun hcomm b, ElementaryEmbedding.comp_apply, hb]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
          change (m₁.comp c) (f (xs r₀)) = m₂ (k (j (xs r₀)))
          rw [DFunLike.congr_fun hcomm (f (xs r₀))]
          exact congrArg m₂ (DFunLike.congr_fun hcB (xs r₀))
      rw [hv, hsnoc] at hP
      exact ⟨P, inferInstance, m₂, hP⟩,
     fun M _ N _ j v xs hN ↦ by
      refine ⟨M, inferInstance, j, .refl L M, rfl, fun B _ f b ↦ ?_⟩
      obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
      obtain ⟨C', _, m, hC'⟩ := hN P k₂ (k₁ b)
      have hv : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m.comp k₁) ∘ ⇑f ∘ v :=
        funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (v a))
      have hsnoc : Fin.snoc (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ xs) (m (k₁ b)) =
          ⇑(m.comp k₁) ∘ Fin.snoc (⇑f ∘ xs) b := by
        ext r
        refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
        simp only [Fin.snoc_castSucc, Function.comp_apply, ElementaryEmbedding.comp_apply]
        exact congrArg m (DFunLike.congr_fun hcomm.symm (xs r₀))
      rw [hv, hsnoc] at hC'
      obtain ⟨C, _, _, c, _, hC⟩ :=
        ih.2 B C' (m.comp k₁) (f ∘ v) (Fin.snoc (f ∘ xs) b) hC'
      refine ⟨C, inferInstance, c, ?_⟩
      change strongForcingAux φ C (⇑c ∘ ⇑f ∘ v) (Fin.snoc (⇑c ∘ ⇑f ∘ xs) (c b))
      simpa only [Fin.comp_snoc] using hC⟩

private theorem strongForcingAux_ulift_iff (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    strongForcingAux.{u, v, uι, uα, w} φ M v xs ↔
      @strongForcingAux.{u, v, uι, uα, max w w₁} L ι α m φ
        (ULift.{w₁} M) (L.uliftStructure M) (ULift.up ∘ v) (ULift.up ∘ xs) := by
  let _ := L.uliftStructure.{u, v, max u v w, w₁} M
  let e : M ≃[L] ULift.{w₁} M := L.uliftStructureEquiv M
  constructor
  · intro hM
    exact (strongForcingAux_up_and_down.{u, v, uι, uα, w, w₁} φ).1 M (ULift.{w₁} M)
      e.toElementaryEmbedding v xs hM
  · intro hU
    obtain ⟨E, _, i, j₀, hcomm, hE⟩ :=
      (strongForcingAux_up_and_down.{u, v, uι, uα, w, w₁} φ).2 M (ULift.{w₁} M)
        e.toElementaryEmbedding v xs hU
    let k : E ↪ₑ[L] M := e.symm.toElementaryEmbedding.comp i
    have hM := strongForcingAux_of_elementaryEmbedding_same k φ (j₀ ∘ v) (j₀ ∘ xs) hE
    have hkj : ∀ x : M, k (j₀ x) = x := fun x ↦ by
      change e.symm ((i.comp j₀) x) = x
      rw [hcomm]
      exact e.symm_apply_apply x
    have hv : (⇑k ∘ ⇑j₀ ∘ v) = v := funext fun a ↦ hkj (v a)
    have hxs : (⇑k ∘ ⇑j₀ ∘ xs) = xs := funext fun a ↦ hkj (xs a)
    rwa [hv, hxs] at hM

/-- The **strong forcing relation** `M ⊩ φ(v, xs)` over elementary extensions of `M`, defined
recursively over `ForcingFormula` and invariant under universe lifting. -/
def StrongForcing (M : Type w) [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  @strongForcingAux.{u, v, uι, uα, w} L ι α m φ
    (ULift.{max u v} M) (L.uliftStructure M) (ULift.up ∘ v) (ULift.up ∘ xs)

private theorem strongForcing_eq_strongForcingAux (M : Type (max u v w)) [L.Structure M]
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ v xs ↔ strongForcingAux.{u, v, uι, uα, w} φ M v xs :=
  (strongForcingAux_ulift_iff.{u, v, uι, uα, w, max u v} M φ v xs).symm

/-- **Persistence**: strong forcing is preserved upwards along any elementary embedding
`j : M ↪ₑ[L] N` across arbitrary carrier universes `w₁, w₂`. -/
theorem StrongForcing.of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hM : StrongForcing M φ v xs) :
    StrongForcing N φ (j ∘ v) (j ∘ xs) := by
  let _ := L.uliftStructure.{u, v, w₁, max u v} M
  let _ := L.uliftStructure.{u, v, w₂, max u v} N
  let _ := L.uliftStructure.{u, v, max u v w₁, w₂} (ULift.{max u v} M)
  let _ := L.uliftStructure.{u, v, max u v w₂, w₁} (ULift.{max u v} N)
  have hM' : strongForcingAux.{u, v, uι, uα, max w₁ w₂} φ (ULift.{w₂} (ULift.{max u v} M))
      (ULift.up ∘ ULift.up ∘ v) (ULift.up ∘ ULift.up ∘ xs) :=
    (strongForcingAux_ulift_iff.{u, v, uι, uα, w₁, w₂} (ULift.{max u v} M) φ
      (ULift.up ∘ v) (ULift.up ∘ xs)).1 hM
  let eM : M ≃[L] ULift.{w₂} (ULift.{max u v} M) :=
    (L.uliftStructureEquiv (ULift.{max u v} M)).comp (L.uliftStructureEquiv M)
  let eN : N ≃[L] ULift.{w₁} (ULift.{max u v} N) :=
    (L.uliftStructureEquiv (ULift.{max u v} N)).comp (L.uliftStructureEquiv N)
  let j' : ULift.{w₂} (ULift.{max u v} M) ↪ₑ[L] ULift.{w₁} (ULift.{max u v} N) :=
    eN.toElementaryEmbedding.comp (j.comp eM.symm.toElementaryEmbedding)
  have hN' := strongForcingAux_of_elementaryEmbedding_same j' φ
    (ULift.up ∘ ULift.up ∘ v) (ULift.up ∘ ULift.up ∘ xs) hM'
  have hjv : (⇑j' ∘ ULift.up ∘ ULift.up ∘ v) = ULift.up ∘ ULift.up ∘ j ∘ v := by
    funext a; rfl
  have hjxs : (⇑j' ∘ ULift.up ∘ ULift.up ∘ xs) = ULift.up ∘ ULift.up ∘ j ∘ xs := by
    funext a; rfl
  rw [hjv, hjxs] at hN'
  exact (strongForcingAux_ulift_iff.{u, v, uι, uα, w₂, w₁} (ULift.{max u v} N) φ
    (ULift.up ∘ j ∘ v) (ULift.up ∘ j ∘ xs)).2 hN'

/-- Strong forcing is invariant under any `L`-isomorphism across arbitrary universes. -/
theorem strongForcing_iff_of_equiv {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ v xs ↔ StrongForcing N φ (e ∘ v) (e ∘ xs) := by
  refine ⟨fun h ↦ h.of_elementaryEmbedding e.toElementaryEmbedding, fun h ↦ ?_⟩
  have h' := h.of_elementaryEmbedding e.symm.toElementaryEmbedding
  have hv : (⇑e.symm.toElementaryEmbedding ∘ ⇑e ∘ v) = v :=
    funext fun a ↦ e.symm_apply_apply (v a)
  have hxs : (⇑e.symm.toElementaryEmbedding ∘ ⇑e ∘ xs) = xs :=
    funext fun a ↦ e.symm_apply_apply (xs a)
  rwa [hv, hxs] at h'

@[simp]
theorem strongForcing_falsum {M : Type w} [L.Structure M] {m : ℕ}
    (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.falsum : ForcingFormula L ι α m) v xs ↔ False := Iff.rfl

@[simp]
theorem strongForcing_equal {M : Type w} [L.Structure M] {m : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.equal t₁ t₂ : ForcingFormula L ι α m) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := by
  let _ := L.uliftStructure.{u, v, w, max u v} M
  let e : M ≃[L] ULift.{max u v} M := L.uliftStructureEquiv M
  change t₁.realize (Sum.elim (⇑e ∘ v) (⇑e ∘ xs)) = t₂.realize (Sum.elim (⇑e ∘ v) (⇑e ∘ xs)) ↔ _
  rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term, e.injective.eq_iff]

@[simp]
theorem strongForcing_rel {M : Type w} [L.Structure M] {m l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.rel R ts : ForcingFormula L ι α m) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := by
  let _ := L.uliftStructure.{u, v, w, max u v} M
  let e : M ≃[L] ULift.{max u v} M := L.uliftStructureEquiv M
  change Structure.RelMap R (fun i ↦ (ts i).realize (Sum.elim (⇑e ∘ v) (⇑e ∘ xs))) ↔ _
  have hterm : (fun i ↦ (ts i).realize (Sum.elim (⇑e ∘ v) (⇑e ∘ xs))) =
      ⇑e ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
    funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
  rw [hterm]
  exact e.map_rel R _

@[simp]
theorem strongForcing_or {M : Type w} [L.Structure M] {m : ℕ}
    (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.or φ ψ) v xs ↔ StrongForcing M φ v xs ∨ StrongForcing M ψ v xs := Iff.rfl

@[simp]
theorem strongForcing_iSup {M : Type w} [L.Structure M] {m : ℕ}
    (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.iSup φs) v xs ↔ ∃ i, StrongForcing M (φs i) v xs := Iff.rfl

@[simp]
theorem strongForcing_ex {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ.ex v xs ↔ ∃ b : M, StrongForcing M φ v (Fin.snoc xs b) := by
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    refine ⟨b, ?_⟩
    simpa only [StrongForcing, Fin.comp_snoc] using hb
  · rintro ⟨b, hb⟩
    refine ⟨ULift.up b, ?_⟩
    simpa only [StrongForcing, Fin.comp_snoc] using hb

private theorem strongForcing_iff_strongForcingAux_ulift {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ v xs ↔
      @strongForcingAux.{u, v, uι, uα, max w w₁} L ι α m φ
        (ULift.{max u v w₁} M) (L.uliftStructure M) (ULift.up ∘ v) (ULift.up ∘ xs) := by
  let _ := L.uliftStructure.{u, v, w, max u v w₁} M
  exact (strongForcing_iff_of_equiv (L.uliftStructureEquiv.{u, v, w, max u v w₁} M) φ v xs).trans
    (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} (ULift.{max u v w₁} M) φ _ _)

theorem strongForcing_not_iff_universe {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ.not v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B),
        ¬ StrongForcing B φ (j ∘ v) (j ∘ xs) := by
  let _ := L.uliftStructure.{u, v, w, max u v w₁} M
  let eM : M ≃[L] ULift.{max u v w₁} M := L.uliftStructureEquiv M
  rw [strongForcing_iff_strongForcingAux_ulift.{u, v, uι, uα, w, w₁}]
  refine ⟨fun hM B _ j hB ↦ hM B (j.comp eM.symm.toElementaryEmbedding)
      ((strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} B φ _ _).1 hB),
    fun h B _ j hB ↦ h B (j.comp eM.toElementaryEmbedding)
      ((strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} B φ _ _).2 hB)⟩

theorem strongForcing_not {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ.not v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B),
        ¬ StrongForcing B φ (j ∘ v) (j ∘ xs) :=
  strongForcing_not_iff_universe.{u, v, uι, uα, w, w} φ v xs

theorem StrongForcing.not_elim {M : Type w₁} {B : Type w₂} [L.Structure M] [L.Structure B]
    {m : ℕ} {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hM : StrongForcing M φ.not v xs) (j : M ↪ₑ[L] B) :
    ¬ StrongForcing B φ (j ∘ v) (j ∘ xs) := by
  intro hB
  let _ := L.uliftStructure.{u, v, w₂, max u v w₁} B
  let eB : B ≃[L] ULift.{max u v w₁} B := L.uliftStructureEquiv B
  have hB' : StrongForcing (ULift.{max u v w₁} B) φ (⇑eB ∘ ⇑j ∘ v) (⇑eB ∘ ⇑j ∘ xs) :=
    (strongForcing_iff_of_equiv eB φ (j ∘ v) (j ∘ xs)).1 hB
  exact (strongForcing_not_iff_universe.{u, v, uι, uα, w₁, w₂} φ v xs).1 hM
    (ULift.{max u v w₁} B) (eB.toElementaryEmbedding.comp j) hB'

theorem strongForcing_and_iff_universe {M : Type w} [L.Structure M] {m : ℕ}
    (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.and φ ψ) v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B),
        (∃ (C : Type (max u v w w₁)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C φ (k ∘ j ∘ v) (k ∘ j ∘ xs)) ∧
        (∃ (C : Type (max u v w w₁)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C ψ (k ∘ j ∘ v) (k ∘ j ∘ xs)) := by
  let _ := L.uliftStructure.{u, v, w, max u v w₁} M
  let eM : M ≃[L] ULift.{max u v w₁} M := L.uliftStructureEquiv M
  rw [strongForcing_iff_strongForcingAux_ulift.{u, v, uι, uα, w, w₁}]
  constructor
  · intro hM B _ j
    obtain ⟨⟨C₁, _, k₁, hC₁⟩, ⟨C₂, _, k₂, hC₂⟩⟩ :=
      hM B (j.comp eM.symm.toElementaryEmbedding)
    exact ⟨⟨C₁, inferInstance, k₁,
        (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C₁ φ _ _).2 hC₁⟩,
      ⟨C₂, inferInstance, k₂,
        (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C₂ ψ _ _).2 hC₂⟩⟩
  · intro h B _ j
    obtain ⟨⟨C₁, _, k₁, hC₁⟩, ⟨C₂, _, k₂, hC₂⟩⟩ := h B (j.comp eM.toElementaryEmbedding)
    exact ⟨⟨C₁, inferInstance, k₁,
        (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C₁ φ _ _).1 hC₁⟩,
      ⟨C₂, inferInstance, k₂,
        (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C₂ ψ _ _).1 hC₂⟩⟩

theorem strongForcing_and {M : Type w} [L.Structure M] {m : ℕ}
    (φ ψ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.and φ ψ) v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B),
        (∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C φ (k ∘ j ∘ v) (k ∘ j ∘ xs)) ∧
        (∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C ψ (k ∘ j ∘ v) (k ∘ j ∘ xs)) :=
  strongForcing_and_iff_universe.{u, v, uι, uα, w, w} φ ψ v xs

theorem strongForcing_iInf_iff_universe {M : Type w} [L.Structure M] {m : ℕ}
    (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.iInf φs) v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B) (i : ι),
        ∃ (C : Type (max u v w w₁)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C (φs i) (k ∘ j ∘ v) (k ∘ j ∘ xs) := by
  let _ := L.uliftStructure.{u, v, w, max u v w₁} M
  let eM : M ≃[L] ULift.{max u v w₁} M := L.uliftStructureEquiv M
  rw [strongForcing_iff_strongForcingAux_ulift.{u, v, uι, uα, w, w₁}]
  constructor
  · intro hM B _ j i
    obtain ⟨C, _, k, hC⟩ := hM B (j.comp eM.symm.toElementaryEmbedding) i
    exact ⟨C, inferInstance, k,
      (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C (φs i) _ _).2 hC⟩
  · intro h B _ j i
    obtain ⟨C, _, k, hC⟩ := h B (j.comp eM.toElementaryEmbedding) i
    exact ⟨C, inferInstance, k,
      (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C (φs i) _ _).1 hC⟩

theorem strongForcing_iInf {M : Type w} [L.Structure M] {m : ℕ}
    (φs : ι → ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (.iInf φs) v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (i : ι),
        ∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C (φs i) (k ∘ j ∘ v) (k ∘ j ∘ xs) :=
  strongForcing_iInf_iff_universe.{u, v, uι, uα, w, w} φs v xs

theorem strongForcing_all_iff_universe {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ.all v xs ↔
      ∀ (B : Type (max u v w w₁)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        ∃ (C : Type (max u v w w₁)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C φ (k ∘ j ∘ v) (Fin.snoc (k ∘ j ∘ xs) (k b)) := by
  let _ := L.uliftStructure.{u, v, w, max u v w₁} M
  let eM : M ≃[L] ULift.{max u v w₁} M := L.uliftStructureEquiv M
  rw [strongForcing_iff_strongForcingAux_ulift.{u, v, uι, uα, w, w₁}]
  constructor
  · intro hM B _ j b
    obtain ⟨C, _, k, hC⟩ := hM B (j.comp eM.symm.toElementaryEmbedding) b
    exact ⟨C, inferInstance, k,
      (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C φ _ _).2 hC⟩
  · intro h B _ j b
    obtain ⟨C, _, k, hC⟩ := h B (j.comp eM.toElementaryEmbedding) b
    exact ⟨C, inferInstance, k,
      (strongForcing_eq_strongForcingAux.{u, v, uι, uα, max w w₁} C φ _ _).1 hC⟩

theorem strongForcing_all {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α (m + 1)) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ.all v xs ↔
      ∀ (B : Type (max u v w)) [L.Structure B] (j : M ↪ₑ[L] B) (b : B),
        ∃ (C : Type (max u v w)) (_ : L.Structure C) (k : B ↪ₑ[L] C),
          StrongForcing C φ (k ∘ j ∘ v) (Fin.snoc (k ∘ j ∘ xs) (k b)) :=
  strongForcing_all_iff_universe.{u, v, uι, uα, w, w} φ v xs

private theorem finitary_forcing_iff_realize_aux {m : ℕ}
    {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary) :
    ∀ (M : Type (max u v w)) [L.Structure M] (v : α → M) (xs : Fin m → M),
      StrongForcing M φ v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => intro M _ v xs; simp
  | equal t₁ t₂ => intro M _ v xs; simp
  | rel R ts => intro M _ v xs; simp
  | not φ ih =>
    intro M _ v xs
    rw [strongForcing_not, ForcingFormula.realize_not]
    constructor
    · intro h hreal
      exact h M (.refl L M) ((ih hφ M v xs).2 hreal)
    · intro h B _ j hB
      exact h ((ForcingFormula.IsFinitary.realize_iff_of_elementaryEmbedding (φ := φ) j hφ v xs).1
        ((ih hφ B (j ∘ v) (j ∘ xs)).1 hB))
  | and φ ψ ihφ ihψ =>
    intro M _ v xs
    rw [strongForcing_and, ForcingFormula.realize_and]
    constructor
    · intro h
      obtain ⟨⟨C₁, _, k₁, hC₁⟩, ⟨C₂, _, k₂, hC₂⟩⟩ := h M (.refl L M)
      exact ⟨(hφ.1.realize_iff_of_elementaryEmbedding k₁ v xs).1 ((ihφ hφ.1 C₁ _ _).1 hC₁),
        (hφ.2.realize_iff_of_elementaryEmbedding k₂ v xs).1 ((ihψ hφ.2 C₂ _ _).1 hC₂)⟩
    · rintro ⟨h₁, h₂⟩ B _ j
      refine ⟨⟨B, inferInstance, .refl L B, ?_⟩, ⟨B, inferInstance, .refl L B, ?_⟩⟩
      · exact (ihφ hφ.1 B (j ∘ v) (j ∘ xs)).2
          ((hφ.1.realize_iff_of_elementaryEmbedding j v xs).2 h₁)
      · exact (ihψ hφ.2 B (j ∘ v) (j ∘ xs)).2
          ((hφ.2.realize_iff_of_elementaryEmbedding j v xs).2 h₂)
  | or φ ψ ihφ ihψ =>
    intro M _ v xs
    simp [ihφ hφ.1 M v xs, ihψ hφ.2 M v xs]
  | iSup _ => exact hφ.elim
  | iInf _ => exact hφ.elim
  | ex φ ih =>
    intro M _ v xs
    simp only [strongForcing_ex, ForcingFormula.realize_ex]
    exact exists_congr fun b ↦ ih hφ M v (Fin.snoc xs b)
  | all φ ih =>
    intro M _ v xs
    rw [strongForcing_all, ForcingFormula.realize_all]
    constructor
    · intro h b
      obtain ⟨C, _, k, hC⟩ := h M (.refl L M) b
      have hrealC := (ih hφ C _ _).1 hC
      have hcomp : Fin.snoc (⇑k ∘ ⇑(ElementaryEmbedding.refl L M) ∘ xs) (k b) =
          ⇑k ∘ Fin.snoc xs b := by
        ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ by simp) r
      rw [hcomp] at hrealC
      exact (ForcingFormula.IsFinitary.realize_iff_of_elementaryEmbedding (φ := φ) k hφ v
        (Fin.snoc xs b)).1 hrealC
    · intro h B _ j b
      refine ⟨B, inferInstance, .refl L B, ?_⟩
      have hallB : φ.all.Realize (j ∘ v) (j ∘ xs) :=
        ((ForcingFormula.isFinitary_all φ).2 hφ |>.realize_iff_of_elementaryEmbedding j v xs).2 h
      exact (ih hφ B (j ∘ v) (Fin.snoc (j ∘ xs) b)).2 (hallB b)

/-- **Finitary forcing is truth**: for any finitary `ForcingFormula`, strong forcing coincides with
Tarski satisfaction. -/
theorem finitary_forcing_iff_realize {M : Type w} [L.Structure M] {m : ℕ}
    {φ : ForcingFormula L ι α m} (hφ : φ.IsFinitary) (v : α → M) (xs : Fin m → M) :
    StrongForcing M φ v xs ↔ φ.Realize v xs := by
  let _ := L.uliftStructure.{u, v, w, max u v} M
  let e : M ≃[L] ULift.{max u v} M := L.uliftStructureEquiv M
  rw [strongForcing_iff_of_equiv e φ v xs, finitary_forcing_iff_realize_aux hφ]
  exact hφ.realize_iff_of_elementaryEmbedding e.toElementaryEmbedding v xs

/-- Specialization of `finitary_forcing_iff_realize` to finitary
`FirstOrder.Language.BoundedFormula` embedded via `ForcingFormula.ofBoundedFormula`. -/
theorem ofBoundedFormula_strongForcing_iff_realize {M : Type w} [L.Structure M] {m : ℕ}
    (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin m → M) :
    StrongForcing M (ForcingFormula.ofBoundedFormula (ι := ι) φ) v xs ↔ φ.Realize v xs :=
  (finitary_forcing_iff_realize (ForcingFormula.isFinitary_ofBoundedFormula φ) v xs).trans
    (ForcingFormula.realize_ofBoundedFormula φ v xs)

/-- A structure `M` *decides* `φ(v, xs)` if `M` strongly forces either `φ(v, xs)` or `¬φ(v, xs)`. -/
@[expose]
def Decides (M : Type w) [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) : Prop :=
  StrongForcing M φ v xs ∨ StrongForcing M φ.not v xs

theorem Decides.of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N) {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : Decides M φ v xs) : Decides N φ (j ∘ v) (j ∘ xs) :=
  h.elim (fun h₁ ↦ Or.inl (h₁.of_elementaryEmbedding j))
    (fun h₂ ↦ Or.inr (h₂.of_elementaryEmbedding j))

/-- No structure can simultaneously strongly force both `φ(v, xs)` and `¬φ(v, xs)`. -/
theorem not_strongForcing_and_not {M : Type w} [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ¬ (StrongForcing M φ v xs ∧ StrongForcing M φ.not v xs) := fun ⟨h₁, h₂⟩ ↦
  h₂.not_elim (.refl L M) h₁

theorem Decides.not {M : Type w} [L.Structure M] {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (h : Decides M φ v xs) : Decides M φ.not v xs := by
  rcases h with h₁ | h₂
  · right
    rw [strongForcing_not]
    intro B _ j hB
    exact hB.not_elim (.refl L B) (h₁.of_elementaryEmbedding j)
  · exact Or.inl h₂

/-- **Decision extension lemma**: every structure `M` admits an elementary extension `B` in
`Type (max u v w)` deciding any given formula `φ(v, xs)`. -/
theorem exists_elementary_decides (M : Type w) [L.Structure M] {m : ℕ}
    (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B),
      Decides B φ (j ∘ v) (j ∘ xs) := by
  by_cases h : StrongForcing M φ.not v xs
  · let _ := L.uliftStructure.{u, v, w, max u v} M
    let e : M ≃[L] ULift.{max u v} M := L.uliftStructureEquiv M
    exact ⟨ULift.{max u v} M, inferInstance, e.toElementaryEmbedding,
      Or.inr (h.of_elementaryEmbedding e.toElementaryEmbedding)⟩
  · rw [strongForcing_not] at h
    push Not at h
    obtain ⟨B, instB, j, hB⟩ := h
    exact ⟨B, instB, j, Or.inl hB⟩

/-- **No-choices lemma**: if some elementary extension `B` of `M` strongly forces `φ(v, xs)`, then
every elementary extension `C` of `M` that decides `φ(v, xs)` must strongly force `φ(v, xs)`
(across arbitrary carrier universes). -/
theorem strongForcing_of_decides {M : Type w} {B : Type w₁} {C : Type w₂}
    [L.Structure M] [L.Structure B] [L.Structure C]
    (j₁ : M ↪ₑ[L] B) (j₂ : M ↪ₑ[L] C) {m : ℕ}
    {φ : ForcingFormula L ι α m} {v : α → M} {xs : Fin m → M}
    (hB : StrongForcing B φ (j₁ ∘ v) (j₁ ∘ xs))
    (hdec : Decides C φ (j₂ ∘ v) (j₂ ∘ xs)) :
    StrongForcing C φ (j₂ ∘ v) (j₂ ∘ xs) := by
  rcases hdec with hC | hCnot
  · exact hC
  · exfalso
    obtain ⟨D, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps j₁ j₂
    have hD₁ := hB.of_elementaryEmbedding k₁
    have hD₂ := hCnot.of_elementaryEmbedding k₂
    rw [show (⇑k₁ ∘ ⇑j₁ ∘ v) = ⇑k₂ ∘ ⇑j₂ ∘ v from comp_eq_of_emb_eq hcomm v,
        show (⇑k₁ ∘ ⇑j₁ ∘ xs) = ⇑k₂ ∘ ⇑j₂ ∘ xs from comp_eq_of_emb_eq hcomm xs] at hD₁
    exact not_strongForcing_and_not φ _ _ ⟨hD₁, hD₂⟩

/-- Downward witness shrinking with cardinal bound: if an elementary extension `N` of `M` strongly
forces `φ(j ∘ v, j ∘ xs)` and `#M ≤ κ` (with `ℵ₀, L.card ≤ κ`), there is an intermediate
elementary extension `E` of `M` inside `N` of cardinality at most `κ` still strongly forcing
`φ`. -/
theorem exists_elementary_strongForcing_card_le
    (κ : Cardinal.{max u v w}) (h1 : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ κ)
    {m : ℕ} (φ : ForcingFormula L ι α m) :
    ∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N]
      (j : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M),
      #M ≤ κ → StrongForcing N φ (j ∘ v) (j ∘ xs) →
      ∃ (E : Type (max u v w)) (_ : L.Structure E) (i : E ↪ₑ[L] N) (j₀ : M ↪ₑ[L] E),
        i.comp j₀ = j ∧ #E ≤ κ ∧ StrongForcing E φ (j₀ ∘ v) (j₀ ∘ xs) := by
  induction φ with
  | falsum =>
    intro M N _ _ j _ _ hM hN
    exact ⟨M, inferInstance, j, .refl L M, rfl, hM, hN⟩
  | equal t₁ t₂ =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_equal] at hN ⊢
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term] at hN
    exact j.injective hN
  | rel R ts =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_rel] at hN ⊢
    have hterm : (fun i ↦ (ts i).realize (Sum.elim (j ∘ v) (j ∘ xs))) =
        j ∘ fun i ↦ (ts i).realize (Sum.elim v xs) :=
      funext fun i ↦ by rw [← Sum.comp_elim, HomClass.realize_term]; rfl
    rw [hterm] at hN
    exact (j.toEmbedding.map_rel R _).1 hN
  | not φ _ =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_not]
    intro B _ f hB
    change StrongForcing B φ (⇑f ∘ v) (⇑f ∘ xs) at hB
    obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
    have hP := hB.of_elementaryEmbedding k₁
    rw [show (⇑k₁ ∘ ⇑f ∘ v) = ⇑k₂ ∘ ⇑j ∘ v from comp_eq_of_emb_eq hcomm v,
        show (⇑k₁ ∘ ⇑f ∘ xs) = ⇑k₂ ∘ ⇑j ∘ xs from comp_eq_of_emb_eq hcomm xs] at hP
    exact hN.not_elim k₂ hP
  | or φ ψ ihφ ihψ =>
    intro M N _ _ j v xs hM hN
    rcases (strongForcing_or φ ψ _ _).1 hN with h₁ | h₂
    · obtain ⟨E, _, i, j₀, hc, hEcard, hE⟩ := ihφ M N j v xs hM h₁
      exact ⟨E, inferInstance, i, j₀, hc, hEcard, Or.inl hE⟩
    · obtain ⟨E, _, i, j₀, hc, hEcard, hE⟩ := ihψ M N j v xs hM h₂
      exact ⟨E, inferInstance, i, j₀, hc, hEcard, Or.inr hE⟩
  | and φ ψ _ _ =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_and]
    intro B _ f
    obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
    obtain ⟨⟨C₁, _, m₁, hC₁⟩, ⟨C₂, _, m₂, hC₂⟩⟩ := (strongForcing_and φ ψ _ _).1 hN P k₂
    have hv₁ : (⇑m₁ ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m₁.comp k₁) ∘ ⇑f ∘ v :=
      funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm.symm (v a))
    have hxs₁ : (⇑m₁ ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m₁.comp k₁) ∘ ⇑f ∘ xs :=
      funext fun a ↦ congrArg m₁ (DFunLike.congr_fun hcomm.symm (xs a))
    rw [hv₁, hxs₁] at hC₁
    have hv₂ : (⇑m₂ ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m₂.comp k₁) ∘ ⇑f ∘ v :=
      funext fun a ↦ congrArg m₂ (DFunLike.congr_fun hcomm.symm (v a))
    have hxs₂ : (⇑m₂ ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m₂.comp k₁) ∘ ⇑f ∘ xs :=
      funext fun a ↦ congrArg m₂ (DFunLike.congr_fun hcomm.symm (xs a))
    rw [hv₂, hxs₂] at hC₂
    exact ⟨⟨C₁, inferInstance, m₁.comp k₁, hC₁⟩, ⟨C₂, inferInstance, m₂.comp k₁, hC₂⟩⟩
  | iSup φs ih =>
    intro M N _ _ j v xs hM hN
    obtain ⟨idx, hidx⟩ := (strongForcing_iSup φs _ _).1 hN
    obtain ⟨E, _, i, j₀, hc, hEcard, hE⟩ := ih idx M N j v xs hM hidx
    exact ⟨E, inferInstance, i, j₀, hc, hEcard, ⟨idx, hE⟩⟩
  | iInf φs _ =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_iInf]
    intro B _ f idx
    obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
    obtain ⟨C, _, m, hC⟩ := (strongForcing_iInf φs _ _).1 hN P k₂ idx
    have hv : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m.comp k₁) ∘ ⇑f ∘ v :=
      funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (v a))
    have hxs : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ xs) = ⇑(m.comp k₁) ∘ ⇑f ∘ xs :=
      funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (xs a))
    rw [hv, hxs] at hC
    exact ⟨C, inferInstance, m.comp k₁, hC⟩
  | ex φ ih =>
    intro M N _ _ j v xs hM hN
    obtain ⟨b, hb⟩ := (strongForcing_ex φ _ _).1 hN
    have hs : #(Set.range j ∪ {b} : Set N) ≤ κ := by
      have hrg : #(Set.range j : Set N) ≤ #M := Cardinal.mk_range_le
      have h1' : #({b} : Set N) ≤ κ := by
        simpa using Cardinal.one_le_aleph0.trans h1
      calc
        #(Set.range j ∪ {b} : Set N) ≤ #(Set.range j) + #({b} : Set N) :=
          Cardinal.mk_union_le _ _
        _ ≤ κ + κ := add_le_add (hrg.trans hM) h1'
        _ = κ := Cardinal.add_eq_self h1
    have hL' : Cardinal.lift.{max u v w} L.card ≤ Cardinal.lift.{max u v} κ := by
      simpa [Cardinal.lift_lift] using Cardinal.lift_le.{max u v}.2 hL
    obtain ⟨S, hsub, hScard⟩ :=
      exists_elementarySubstructure_card_le (Set.range j ∪ {b}) κ h1 (by simpa using hs) hL'
    have hScard' : #S ≤ κ := by simpa using hScard
    let j₁Fun : M → S := fun x ↦ ⟨j x, hsub (Or.inl ⟨x, rfl⟩)⟩
    let j₁ : M ↪ₑ[L] S :=
      { toFun := j₁Fun
        map_formula' := fun {n} ψ ys ↦ by
          have h1' := S.subtype.map_formula ψ (j₁Fun ∘ ys)
          exact h1'.symm.trans (j.map_formula ψ ys) }
    let b₁ : S := ⟨b, hsub (Or.inr rfl)⟩
    have hsnoc : ⇑S.subtype ∘ Fin.snoc (⇑j₁ ∘ xs) b₁ = Fin.snoc (⇑j ∘ xs) b := by
      ext r
      refine Fin.lastCases (by simp [b₁]) (fun r₀ ↦ ?_) r
      simp only [Function.comp_apply, Fin.snoc_castSucc]; rfl
    have hv₁ : ⇑S.subtype ∘ ⇑j₁ ∘ v = ⇑j ∘ v := by funext a; rfl
    rw [← hv₁, ← hsnoc] at hb
    obtain ⟨E, _, i, j₂, hc₂, hEcard, hE⟩ :=
      ih S N S.subtype (j₁ ∘ v) (Fin.snoc (j₁ ∘ xs) b₁) hScard' hb
    refine ⟨E, inferInstance, i, j₂.comp j₁, ?_, hEcard, ?_⟩
    · ext x; exact DFunLike.congr_fun hc₂ (j₁ x)
    · rw [strongForcing_ex]
      refine ⟨j₂ b₁, ?_⟩
      rw [Fin.comp_snoc] at hE
      exact hE
  | all φ _ =>
    intro M N _ _ j v xs hM hN
    refine ⟨M, inferInstance, j, .refl L M, rfl, hM, ?_⟩
    rw [strongForcing_all]
    intro B _ f b
    obtain ⟨P, _, k₁, k₂, hcomm⟩ := exists_elementary_amalgamation_of_elementary_maps f j
    obtain ⟨C, _, m, hC⟩ := (strongForcing_all φ _ _).1 hN P k₂ (k₁ b)
    have hv : (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ v) = ⇑(m.comp k₁) ∘ ⇑f ∘ v :=
      funext fun a ↦ congrArg m (DFunLike.congr_fun hcomm.symm (v a))
    have hsnoc : Fin.snoc (⇑m ∘ ⇑k₂ ∘ ⇑j ∘ xs) (m (k₁ b)) =
        Fin.snoc (α := fun _ ↦ C) (⇑(m.comp k₁) ∘ ⇑f ∘ xs) ((m.comp k₁) b) := by
      ext r
      refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
      simp only [Fin.snoc_castSucc, Function.comp_apply, ElementaryEmbedding.comp_apply]
      exact congrArg m (DFunLike.congr_fun hcomm.symm (xs r₀))
    rw [hv, hsnoc] at hC
    exact ⟨C, inferInstance, m.comp k₁, hC⟩

/-- Cardinal-bounded decision extension lemma: if `#M ≤ κ` (with `ℵ₀, L.card ≤ κ`), there is an
elementary extension `B` of `M` of cardinality at most `κ` deciding `φ(v, xs)`. -/
theorem exists_elementary_decides_card_le
    (κ : Cardinal.{max u v w}) (h1 : ℵ₀ ≤ κ) (hL : Cardinal.lift.{w} L.card ≤ κ)
    (M : Type (max u v w)) [L.Structure M] (hM : #M ≤ κ)
    {m : ℕ} (φ : ForcingFormula L ι α m) (v : α → M) (xs : Fin m → M) :
    ∃ (B : Type (max u v w)) (_ : L.Structure B) (j : M ↪ₑ[L] B),
      #B ≤ κ ∧ Decides B φ (j ∘ v) (j ∘ xs) := by
  by_cases h : StrongForcing M φ.not v xs
  · exact ⟨M, inferInstance, .refl L M, hM, Or.inr h⟩
  · rw [strongForcing_not] at h
    push Not at h
    obtain ⟨B₁, _, j₁, hB₁⟩ := h
    obtain ⟨E, _, _, j₀, _, hEcard, hE⟩ :=
      exists_elementary_strongForcing_card_le κ h1 hL φ M B₁ j₁ v xs hM hB₁
    exact ⟨E, inferInstance, j₀, hEcard, Or.inl hE⟩

end StrongForcingSection

end Papers.arxiv_2209_05615
