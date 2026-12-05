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

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2212_00831.AnyonCategory
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Computational Fusion-Tree Basis $\mathcal{T}_m$ for $\mathrm{Hom}(a^{\otimes m}, b)$

This module defines the paired parenthesization `pairedPow A a m` and coherence isomorphism
`pairedPowIso A a m : pairedPow A a m ≅ TauCeti.tensorPow (simpleObj A a) m`, paired fusion trees
`CompTree A a b m` (`\mathcal{T}_m`) and their recursive decompositions, the bijection
`(pairedPow A a m).Idx b ≃ CompTree A a b m`, and the computational `Module.Basis` `compBasis`.

## Main declarations

* `Papers.arxiv_2212_00831.pairedPowEven`, `Papers.arxiv_2212_00831.pairedPow`,
  `Papers.arxiv_2212_00831.pairedPowIso`: paired parenthesizations and coherence isomorphisms.
* `Papers.arxiv_2212_00831.spineLen`, `Papers.arxiv_2212_00831.CompTree`,
  `Papers.arxiv_2212_00831.compTreeEvenStepEquiv`,
  `Papers.arxiv_2212_00831.compTreeOddEquivEven`, `Papers.arxiv_2212_00831.SpineChain`:
  admissible fusion trees and recursive decompositions.
* `Papers.arxiv_2212_00831.pairedPowIdxEquivCompTree`, `Papers.arxiv_2212_00831.compBasis`,
  `Papers.arxiv_2212_00831.compBasis_finrank`: bijection, basis, and dimension formula.

## Source correspondence

* `source/braid_repns.tex` (Section 3.1, lines 7–80, Figure 8, `\label[prop]{comp basis}`):
  `pairedPow`, `CompTree`, `spineChainStepEquiv`, `compTreeEvenStepEquiv`,
  `compTreeOddEquivEven`, and `compBasis`.

## Source discrepancies

* In `source/braid_repns.tex` (lines 60 and 71 in the proof of `\label[prop]{comp basis}`), for
  even `m = 2r` (`r \ge 2`) the tuple of internal spine labels is printed as
  `(\ell_1, \ell_2, \ldots, \ell_{r-1})`, whereas lines 46–47, 64–65, 74–75, and Figure 8 at
  `m = 8` (`\ket{t_1 t_2 t_3 t_4 \ell_1 \ell_2}`, line 21) have only `r - 2` spine labels
  `\ell_1, \ldots, \ell_{r-2}` with `j = 1, \ldots, r - 3` and `b \in \ell_{r-2} \times t_r`.
  `CompTree` uses `spineLen (2 * r) = r - 2` for `r \ge 2` (and `r - 1` for odd `m = 2 * r + 1`),
  preserving `m / 2 + spineLen m = m - 2` (`pair_add_spineLen`) for all `m \ge 3` (while at
  `m = 2`, `t_1 = b` is fixed by the root).
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Matrix

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

/-! ### 1. Paired tensor parenthesization and monoidal coherence isomorphism -/

section PairedPow

/-- Left-nested tensor product `(⋯((a ⊗ a) ⊗ (a ⊗ a)) ⊗ ⋯) ⊗ (a ⊗ a)` of `r` pairs of
`simpleObj A a`, with `0` pairs mapping to `simpleObj A A.one`. -/
def pairedPowEven (A : AnyonSystem I) (a : I) : ℕ → AnyonCat A
  | 0 => simpleObj A A.one
  | 1 => simpleObj A a ⊗ simpleObj A a
  | r + 2 => pairedPowEven A a (r + 1) ⊗ (simpleObj A a ⊗ simpleObj A a)

@[simp] theorem pairedPowEven_zero (A : AnyonSystem I) (a : I) :
    pairedPowEven A a 0 = simpleObj A A.one := (rfl)
@[simp] theorem pairedPowEven_one (A : AnyonSystem I) (a : I) :
    pairedPowEven A a 1 = simpleObj A a ⊗ simpleObj A a := (rfl)
@[simp] theorem pairedPowEven_add_two (A : AnyonSystem I) (a : I) (r : ℕ) :
    pairedPowEven A a (r + 2) =
      pairedPowEven A a (r + 1) ⊗ (simpleObj A a ⊗ simpleObj A a) := (rfl)

/-- Paired tensor parenthesization of `m` copies of `simpleObj A a` matching `\mathcal{T}_m`. -/
def pairedPow (A : AnyonSystem I) (a : I) : ℕ → AnyonCat A
  | 0 => simpleObj A A.one
  | 1 => simpleObj A a
  | m + 2 => if m % 2 = 0 then pairedPowEven A a (m / 2 + 1)
    else pairedPowEven A a (m / 2 + 1) ⊗ simpleObj A a

@[simp] theorem pairedPow_zero (A : AnyonSystem I) (a : I) :
    pairedPow A a 0 = simpleObj A A.one := (rfl)
@[simp] theorem pairedPow_one (A : AnyonSystem I) (a : I) :
    pairedPow A a 1 = simpleObj A a := (rfl)
@[simp] theorem pairedPow_two (A : AnyonSystem I) (a : I) :
    pairedPow A a 2 = simpleObj A a ⊗ simpleObj A a := (rfl)
@[simp] theorem pairedPow_three (A : AnyonSystem I) (a : I) :
    pairedPow A a 3 = (simpleObj A a ⊗ simpleObj A a) ⊗ simpleObj A a := (rfl)
@[simp] theorem pairedPow_four (A : AnyonSystem I) (a : I) :
    pairedPow A a 4 = (simpleObj A a ⊗ simpleObj A a) ⊗ (simpleObj A a ⊗ simpleObj A a) := (rfl)
theorem pairedPow_add_two (A : AnyonSystem I) (a : I) (m : ℕ) :
    pairedPow A a (m + 2) = if m % 2 = 0 then pairedPowEven A a (m / 2 + 1)
      else pairedPowEven A a (m / 2 + 1) ⊗ simpleObj A a := (rfl)

@[simp] theorem pairedPow_two_mul (A : AnyonSystem I) (a : I) (r : ℕ) :
    pairedPow A a (2 * r) = pairedPowEven A a r := by
  cases r with
  | zero => rfl
  | succ r =>
    change pairedPow A a (2 * r + 2) = pairedPowEven A a (r + 1)
    simp [pairedPow, show (2 * r) % 2 = 0 by omega]

theorem pairedPow_two_mul_add_one (A : AnyonSystem I) (a : I) {r : ℕ} (hr : 1 ≤ r) :
    pairedPow A a (2 * r + 1) = pairedPowEven A a r ⊗ simpleObj A a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change pairedPow A a ((2 * k + 1) + 2) = pairedPowEven A a (k + 1) ⊗ simpleObj A a
  simp [pairedPow, show (2 * k + 1) / 2 + 1 = k + 1 by omega]

/-- Coherence isomorphism `pairedPowEven A a r ≅ TauCeti.tensorPow (simpleObj A a) (2 * r)`. -/
def pairedPowEvenIso (A : AnyonSystem I) (a : I) :
    (r : ℕ) → pairedPowEven A a r ≅ TauCeti.tensorPow (simpleObj A a) (2 * r)
  | 0 => Iso.refl (simpleObj A A.one)
  | 1 => whiskerLeftIso (simpleObj A a) (ρ_ (simpleObj A a)).symm
  | r + 2 => tensorIso (pairedPowEvenIso A a (r + 1))
        (whiskerLeftIso (simpleObj A a) (ρ_ (simpleObj A a)).symm) ≪≫
      TauCeti.tensorPowAddIso (simpleObj A a) (2 * (r + 1)) 2 ≪≫
      eqToIso (congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega))

private theorem eqToHom_comp_cancel {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {h₁ h₂ : X = Y} {f g : Y ⟶ Z} (h : f = g) : eqToHom h₁ ≫ f = eqToHom h₂ ≫ g := by
  subst h; rfl

theorem pairedPowEvenIso_zero_hom (A : AnyonSystem I) (a : I) :
    (pairedPowEvenIso A a 0).hom = eqToHom (pairedPowEven_zero A a) := by
  rw [pairedPowEvenIso]; exact (eqToHom_refl _ _).symm
theorem pairedPowEvenIso_one_hom (A : AnyonSystem I) (a : I) :
    (pairedPowEvenIso A a 1).hom =
      eqToHom (pairedPowEven_one A a) ≫ simpleObj A a ◁ (ρ_ (simpleObj A a)).inv := by
  rw [pairedPowEvenIso]; symm; erw [eqToHom_refl, Category.id_comp]; rfl
theorem pairedPowEvenIso_one_inv (A : AnyonSystem I) (a : I) :
    (pairedPowEvenIso A a 1).inv =
      simpleObj A a ◁ (ρ_ (simpleObj A a)).hom ≫ eqToHom (pairedPowEven_one A a).symm := by
  rw [pairedPowEvenIso]; symm; erw [eqToHom_refl, Category.comp_id]; rfl
theorem pairedPowEvenIso_add_two_hom (A : AnyonSystem I) (a : I) (r : ℕ) :
    (pairedPowEvenIso A a (r + 2)).hom =
      eqToHom (pairedPowEven_add_two A a r) ≫
        ((pairedPowEvenIso A a (r + 1)).hom ⊗ₘ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)) ≫
        (TauCeti.tensorPowAddIso (simpleObj A a) (2 * (r + 1)) 2).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega)) := by
  symm; erw [eqToHom_refl, Category.id_comp]; rfl
theorem pairedPowEvenIso_add_two_inv (A : AnyonSystem I) (a : I) (r : ℕ) :
    (pairedPowEvenIso A a (r + 2)).inv =
      eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega)) ≫
        (TauCeti.tensorPowAddIso (simpleObj A a) (2 * (r + 1)) 2).inv ≫
        ((pairedPowEvenIso A a (r + 1)).inv ⊗ₘ (simpleObj A a ◁ (ρ_ (simpleObj A a)).hom)) ≫
        eqToHom (pairedPowEven_add_two A a r).symm := by
  apply Iso.inv_ext; rw [pairedPowEvenIso_add_two_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((pairedPowEvenIso A a (r + 1)).hom ⊗ₘ _), tensorHom_comp_tensorHom,
    Iso.hom_inv_id, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, id_tensorHom_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- Coherence isomorphism `pairedPow A a m ≅ TauCeti.tensorPow (simpleObj A a) m`. -/
def pairedPowIso (A : AnyonSystem I) (a : I) :
    (m : ℕ) → pairedPow A a m ≅ TauCeti.tensorPow (simpleObj A a) m
  | 0 => Iso.refl (simpleObj A A.one)
  | 1 => (ρ_ (simpleObj A a)).symm
  | m + 2 =>
    if h : m % 2 = 0 then eqToIso (by simp [pairedPow, h]) ≪≫ pairedPowEvenIso A a (m / 2 + 1) ≪≫
        eqToIso (congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega))
    else eqToIso (by simp [pairedPow, h]) ≪≫
        whiskerRightIso (pairedPowEvenIso A a (m / 2 + 1)) (simpleObj A a) ≪≫
        TauCeti.tensorPowSuccIso (simpleObj A a) (2 * (m / 2 + 1)) ≪≫
        eqToIso (congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega))

private theorem eqToHom_inv_ext {A : AnyonSystem I} {X X' Y : AnyonCat A} (e : X ≅ Y)
    (h : X = X') {f : X' ⟶ Y} (g : Y ⟶ X') (hhom : e.hom = eqToHom h ≫ f)
    (hfg : f ≫ g = 𝟙 X') : e.inv = g ≫ eqToHom h.symm := by
  apply Iso.inv_ext; rw [hhom]; simp only [Category.assoc]
  rw [reassoc_of% hfg, eqToHom_trans, eqToHom_refl]
private theorem eqToHom_inv_ext₂ {A : AnyonSystem I} {X X' Y Z : AnyonCat A} (e : X ≅ Z)
    (h : X = X') {f : X' ⟶ Z} (g₁ : Z ⟶ Y) (g₂ : Y ⟶ X') (hhom : e.hom = eqToHom h ≫ f)
    (hfg : f ≫ g₁ ≫ g₂ = 𝟙 X') : e.inv = g₁ ≫ g₂ ≫ eqToHom h.symm :=
  (eqToHom_inv_ext e h (g₁ ≫ g₂) hhom (by simpa [Category.assoc] using hfg)).trans
    (Category.assoc _ _ _)

theorem pairedPowIso_zero_hom (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 0).hom = eqToHom (pairedPow_zero A a) := (eqToHom_refl _ _).symm
theorem pairedPowIso_zero_inv (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 0).inv = eqToHom (pairedPow_zero A a).symm := (eqToHom_refl _ _).symm
theorem pairedPowIso_one_hom (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 1).hom = eqToHom (pairedPow_one A a) ≫ (ρ_ (simpleObj A a)).inv := by
  rw [pairedPowIso]; symm; erw [eqToHom_refl, Category.id_comp]; rfl
theorem pairedPowIso_one_inv (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 1).inv = (ρ_ (simpleObj A a)).hom ≫ eqToHom (pairedPow_one A a).symm :=
  eqToHom_inv_ext _ _ _ (pairedPowIso_one_hom A a) (by monoidal)

private theorem pairedPowEvenIso_congr (A : AnyonSystem I) (a : I) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    (pairedPowEvenIso A a r₁).hom =
      eqToHom (congrArg (pairedPowEven A a) hr) ≫ (pairedPowEvenIso A a r₂).hom ≫
        eqToHom (congrArg (fun k ↦ TauCeti.tensorPow (simpleObj A a) (2 * k)) hr.symm) := by
  subst hr; simp

theorem pairedPowIso_two_mul_hom (A : AnyonSystem I) (a : I) (r : ℕ) :
    (pairedPowIso A a (2 * r)).hom =
      eqToHom (pairedPow_two_mul A a r) ≫ (pairedPowEvenIso A a r).hom := by
  cases r with
  | zero => simp [pairedPowIso_zero_hom, pairedPowEvenIso_zero_hom]
  | succ r =>
    have hm : (2 * r) % 2 = 0 := by omega
    have hr : (2 * r) / 2 + 1 = r + 1 := by omega
    change (pairedPowIso A a (2 * r + 2)).hom = _
    rw [pairedPowIso]; simp only [hm, ↓reduceDIte, Iso.trans_hom, eqToIso.hom,
      pairedPowEvenIso_congr A a hr, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, eqToHom_trans]
theorem pairedPowIso_two_mul_inv (A : AnyonSystem I) (a : I) (r : ℕ) :
    (pairedPowIso A a (2 * r)).inv =
      (pairedPowEvenIso A a r).inv ≫ eqToHom (pairedPow_two_mul A a r).symm :=
  eqToHom_inv_ext _ _ _ (pairedPowIso_two_mul_hom A a r) (Iso.hom_inv_id _)

theorem pairedPowIso_two_hom (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 2).hom =
      eqToHom (pairedPow_two A a) ≫ simpleObj A a ◁ (ρ_ (simpleObj A a)).inv := by
  erw [pairedPowIso_two_mul_hom A a 1]; apply eqToHom_comp_cancel
  erw [pairedPowEvenIso_one_hom, eqToHom_refl, Category.id_comp]
theorem pairedPowIso_two_inv (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 2).inv =
      simpleObj A a ◁ (ρ_ (simpleObj A a)).hom ≫ eqToHom (pairedPow_two A a).symm :=
  eqToHom_inv_ext _ _ _ (pairedPowIso_two_hom A a) (by monoidal)

private theorem tensorPowSuccIso_hom_congr (A : AnyonSystem I) (a : I) {n₁ n₂ : ℕ}
    (hn : n₂ = n₁) (hn' : n₁ + 1 = n₂ + 1) :
    eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) hn) ▷ simpleObj A a ≫
      (TauCeti.tensorPowSuccIso (simpleObj A a) n₁).hom ≫
      eqToHom (congrArg (TauCeti.tensorPow (simpleObj A a)) hn') =
    (TauCeti.tensorPowSuccIso (simpleObj A a) n₂).hom := by subst hn; simp

theorem pairedPowIso_two_mul_add_one_hom (A : AnyonSystem I) (a : I) {r : ℕ} (hr : 1 ≤ r) :
    (pairedPowIso A a (2 * r + 1)).hom =
      eqToHom (pairedPow_two_mul_add_one A a hr) ≫
        (pairedPowEvenIso A a r).hom ▷ simpleObj A a ≫
        (TauCeti.tensorPowSuccIso (simpleObj A a) (2 * r)).hom := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm : ¬ (2 * k + 1) % 2 = 0 := by omega
  have hk : (2 * k + 1) / 2 + 1 = k + 1 := by omega
  change (pairedPowIso A a ((2 * k + 1) + 2)).hom = _
  rw [pairedPowIso]; simp only [hm, ↓reduceDIte, Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom,
    pairedPowEvenIso_congr A a hk, comp_whiskerRight, Category.assoc]
  rw [show congrArg (fun j ↦ TauCeti.tensorPow (simpleObj A a) (2 * j)) hk.symm =
      congrArg (TauCeti.tensorPow (simpleObj A a)) (by omega : 2 * (k + 1) =
        2 * ((2 * k + 1) / 2 + 1)) from Subsingleton.elim _ _,
    tensorPowSuccIso_hom_congr A a (by omega) (by omega), eqToHom_whiskerRight,
    ← Category.assoc, eqToHom_trans]
theorem pairedPowIso_two_mul_add_one_inv (A : AnyonSystem I) (a : I) {r : ℕ} (hr : 1 ≤ r) :
    (pairedPowIso A a (2 * r + 1)).inv =
      (TauCeti.tensorPowSuccIso (simpleObj A a) (2 * r)).inv ≫
        (pairedPowEvenIso A a r).inv ▷ simpleObj A a ≫
        eqToHom (pairedPow_two_mul_add_one A a hr).symm :=
  eqToHom_inv_ext₂ _ _ _ _ (pairedPowIso_two_mul_add_one_hom A a hr) (by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight])

theorem pairedPowIso_three_hom (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 3).hom =
      eqToHom (pairedPow_three A a) ≫
        (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).hom ≫
        simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv) := by
  erw [pairedPowIso_two_mul_add_one_hom A a (r := 1) (by decide)]; apply eqToHom_comp_cancel
  erw [pairedPowEvenIso_one_hom, eqToHom_refl, Category.id_comp]
  simp only [TauCeti.tensorPowSuccIso_succ_hom, TauCeti.tensorPowSuccIso_zero_hom]; monoidal
theorem pairedPowIso_three_inv (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 3).inv =
      simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).hom) ≫
        (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).inv ≫
        eqToHom (pairedPow_three A a).symm :=
  eqToHom_inv_ext₂ _ _ _ _ (pairedPowIso_three_hom A a) (by simp only [Category.assoc]; monoidal)

theorem pairedPowIso_four_hom (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 4).hom =
      eqToHom (pairedPow_four A a) ≫
        (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).hom ≫
        simpleObj A a ◁ (simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)) := by
  erw [pairedPowIso_two_mul_hom A a 2]; apply eqToHom_comp_cancel; rw [pairedPowEvenIso_add_two_hom]
  erw [pairedPowEvenIso_one_hom, eqToHom_refl, Category.id_comp,
    eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  simp only [TauCeti.tensorPowAddIso_succ_hom, TauCeti.tensorPowAddIso_zero, whiskerLeft_comp]
  monoidal
theorem pairedPowIso_four_inv (A : AnyonSystem I) (a : I) :
    (pairedPowIso A a 4).inv =
      simpleObj A a ◁ (simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).hom)) ≫
        (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).inv ≫
        eqToHom (pairedPow_four A a).symm :=
  eqToHom_inv_ext₂ _ _ _ _ (pairedPowIso_four_hom A a) (by simp only [Category.assoc]; monoidal)

end PairedPow

/-! ### 2. Paired fusion trees `CompTree` and recursive decomposition -/

section CompTreeSection

variable {A : AnyonSystem I}

/-- Number of internal spine labels in an `m`-strand tree: `0` (`m ≤ 2`), `m / 2 - 2` (even
`m ≥ 4`), and `m / 2 - 1` (odd `m ≥ 3`). -/
def spineLen (m : ℕ) : ℕ :=
  if m ≤ 2 then 0 else if m % 2 = 0 then m / 2 - 2 else m / 2 - 1

theorem spineLen_def (m : ℕ) :
    spineLen m = if m ≤ 2 then 0 else if m % 2 = 0 then m / 2 - 2 else m / 2 - 1 := (rfl)
@[simp] theorem spineLen_zero : spineLen 0 = 0 := (rfl)
@[simp] theorem spineLen_one : spineLen 1 = 0 := (rfl)
@[simp] theorem spineLen_two : spineLen 2 = 0 := (rfl)
@[simp] theorem spineLen_three : spineLen 3 = 0 := (rfl)
@[simp] theorem spineLen_four : spineLen 4 = 0 := (rfl)
theorem spineLen_two_mul {r : ℕ} (hr : 2 ≤ r) : spineLen (2 * r) = r - 2 := by
  simp [spineLen, show ¬ (2 * r ≤ 2) by omega, show (2 * r) % 2 = 0 by omega]
theorem spineLen_two_mul_add_one {r : ℕ} (hr : 1 ≤ r) : spineLen (2 * r + 1) = r - 1 := by
  simp [spineLen, show ¬ (2 * r + 1 ≤ 2) by omega, show (2 * r + 1) / 2 = r by omega]
theorem pair_add_spineLen {m : ℕ} (hm : 3 ≤ m) : m / 2 + spineLen m = m - 2 := by
  simp only [spineLen]; split_ifs <;> omega
theorem succ_lt_half_of_lt_spineLen {m j : ℕ} (hj : j < spineLen m) : j + 1 < m / 2 := by
  simp only [spineLen] at hj; split_ifs at hj <;> omega
theorem zero_lt_half_of_pos_spineLen {m : ℕ} (hm : 0 < spineLen m) : 0 < m / 2 := by
  simp only [spineLen] at hm; split_ifs at hm <;> omega

/-- Admissible paired fusion tree in `\mathcal{T}_m` for `\mathrm{Hom}(a^{\otimes m}, b)`. -/
structure CompTree (A : AnyonSystem I) (a b : I) (m : ℕ) : Type u where
  /-- Pair fusion outputs `t_1, \dots, t_r` (`0`-indexed). -/
  t : Fin (m / 2) → I
  /-- Internal spine labels `\ell_1, \dots, \ell_{\mathrm{spineLen}(m)}` (`0`-indexed). -/
  spine : Fin (spineLen m) → I
  /-- Each pair output `t_k` is admissible: `t_k ∈ a × a`. -/
  t_adm : ∀ k : Fin (m / 2), A.AdmissibleTriple a a (t k)
  /-- Each internal spine vertex fuses `(spine_{j}, t_{j+2}) → \ell_{j+1}`. -/
  spine_adm : ∀ j : Fin (spineLen m), A.AdmissibleTriple
    (if j.1 = 0 then t ⟨0, zero_lt_half_of_pos_spineLen (Fin.pos j)⟩ else spine ⟨j.1 - 1, by omega⟩)
    (t ⟨j.1 + 1, succ_lt_half_of_lt_spineLen j.isLt⟩) (spine j)
  /-- Root fusion vertex admissibility for `m ≥ 3`. -/
  root_adm : ∀ _hm : 3 ≤ m, A.AdmissibleTriple
    (if hs : 0 < spineLen m then spine ⟨spineLen m - 1, Nat.sub_lt hs zero_lt_one⟩
     else t ⟨0, by omega⟩) (if m % 2 = 0 then t ⟨m / 2 - 1, by omega⟩ else a) b
  /-- For `m = 2`, the single pair output `t_1` equals the root `b`. -/
  two_eq : ∀ _hm : m = 2, t ⟨0, by omega⟩ = b
  /-- For `m = 1`, the input `a` equals the root `b`. -/
  one_eq : m = 1 → a = b
  /-- For `m = 0`, the root `b` equals the vacuum `A.one`. -/
  zero_eq : m = 0 → b = A.one

@[ext] theorem CompTree.ext {a b : I} {m : ℕ} {c₁ c₂ : CompTree A a b m}
    (ht : ∀ k, c₁.t k = c₂.t k) (hspine : ∀ j, c₁.spine j = c₂.spine j) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [CompTree.mk.injEq]; exact ⟨funext ht, funext hspine⟩
private theorem CompTree.heq_of_eq {a b₁ b₂ : I} {m : ℕ} (hb : b₁ = b₂)
    {c₁ : CompTree A a b₁ m} {c₂ : CompTree A a b₂ m}
    (ht : ∀ k, c₁.t k = c₂.t k) (hsp : ∀ j, c₁.spine j = c₂.spine j) : HEq c₁ c₂ := by
  cases hb; have h := CompTree.ext ht hsp; subst h; rfl
private theorem CompTree.t_congr {a b : I} {m : ℕ} (c : CompTree A a b m)
    {i j : ℕ} {hi : i < m / 2} {hj : j < m / 2} (h : i = j) : c.t ⟨i, hi⟩ = c.t ⟨j, hj⟩ := by
  subst h; rfl
private theorem CompTree.spine_congr {a b : I} {m : ℕ} (c : CompTree A a b m)
    {i j : ℕ} {hi : i < spineLen m} {hj : j < spineLen m} (h : i = j) :
    c.spine ⟨i, hi⟩ = c.spine ⟨j, hj⟩ := by subst h; rfl

/-- `k`-th spine node label of `c`: `c.t 0` (`k = 0`, `m ≥ 2`), `c.spine (k - 1)`, or `b`. -/
def CompTree.spineVal {a b : I} {m : ℕ} (c : CompTree A a b m) (k : ℕ) : I :=
  if k = 0 then if ht : 0 < m / 2 then c.t ⟨0, ht⟩ else b
  else if hs : k - 1 < spineLen m then c.spine ⟨k - 1, hs⟩ else b

@[simp] theorem CompTree.spineVal_zero {a b : I} {m : ℕ} (c : CompTree A a b m) (hm : 2 ≤ m) :
    c.spineVal 0 = c.t ⟨0, by omega⟩ := by simp [CompTree.spineVal, show 0 < m / 2 by omega]
@[simp] theorem CompTree.spineVal_succ_of_lt {a b : I} {m : ℕ} (c : CompTree A a b m)
    {j : ℕ} (hj : j < spineLen m) : c.spineVal (j + 1) = c.spine ⟨j, hj⟩ := by
  simp [CompTree.spineVal, hj]
theorem CompTree.spineVal_of_gt {a b : I} {m : ℕ} (c : CompTree A a b m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : spineLen m < k) : c.spineVal k = b := by
  simp [CompTree.spineVal, show k ≠ 0 by omega, show ¬ (k - 1 < spineLen m) by omega]
theorem CompTree.spineVal_even_root {a b : I} {r : ℕ} (c : CompTree A a b (2 * r)) (hr : 1 ≤ r) :
    c.spineVal (r - 1) = b := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simpa using c.two_eq rfl
  · exact c.spineVal_of_gt (by omega) (by rw [spineLen_two_mul hr2]; omega)
theorem CompTree.spineVal_odd_root {a b : I} {r : ℕ} (c : CompTree A a b (2 * r + 1))
    (hr : 1 ≤ r) : c.spineVal r = b :=
  c.spineVal_of_gt hr (by rw [spineLen_two_mul_add_one hr]; omega)
theorem CompTree.spineVal_step_adm {a b : I} {m : ℕ} (c : CompTree A a b m)
    {j : ℕ} (hj : j < spineLen m) :
    A.AdmissibleTriple (c.spineVal j) (c.t ⟨j + 1, succ_lt_half_of_lt_spineLen hj⟩)
      (c.spineVal (j + 1)) := by
  have hadm := c.spine_adm ⟨j, hj⟩; rw [c.spineVal_succ_of_lt hj]
  cases j with
  | zero =>
    have hm2 : 2 ≤ m := by have := zero_lt_half_of_pos_spineLen (Nat.zero_lt_of_lt hj); omega
    simpa [c.spineVal_zero hm2] using hadm
  | succ k => simpa [c.spineVal_succ_of_lt (by omega : k < spineLen m)] using hadm
private theorem CompTree.spineVal_rootLeft {a b : I} {m : ℕ} (c : CompTree A a b m) (hm : 3 ≤ m) :
    (if hs : 0 < spineLen m then c.spine ⟨spineLen m - 1, Nat.sub_lt hs zero_lt_one⟩
     else c.t ⟨0, by omega⟩) = c.spineVal (spineLen m) := by
  by_cases hs : 0 < spineLen m
  · simp only [hs, ↓reduceDIte]; conv_rhs => rw [← Nat.sub_add_cancel hs]
    exact (c.spineVal_succ_of_lt (Nat.sub_lt hs zero_lt_one)).symm
  · have hsl : spineLen m = 0 := by omega
    simp only [hs, ↓reduceDIte]; rw [hsl, c.spineVal_zero (by omega)]
theorem CompTree.spineVal_even_root_adm {a b : I} {r : ℕ} (c : CompTree A a b (2 * r))
    (hr : 2 ≤ r) : A.AdmissibleTriple (c.spineVal (r - 2)) (c.t ⟨r - 1, by omega⟩) b := by
  have hroot := c.root_adm (by omega)
  rw [c.spineVal_rootLeft (by omega), spineLen_two_mul hr] at hroot
  simpa [show (2 * r) % 2 = 0 by omega, c.t_congr (hi := by omega) (hj := by omega)
    (show (2 * r) / 2 - 1 = r - 1 by omega)] using hroot
theorem CompTree.spineVal_even_step_adm {a b : I} {r : ℕ} (c : CompTree A a b (2 * r))
    (hr : 2 ≤ r) {j : ℕ} (hj : j < r - 1) :
    A.AdmissibleTriple (c.spineVal j) (c.t ⟨j + 1, by omega⟩) (c.spineVal (j + 1)) := by
  by_cases hjs : j < spineLen (2 * r)
  · simpa using c.spineVal_step_adm hjs
  · have hsl := spineLen_two_mul hr; obtain rfl : j = r - 2 := (by omega)
    rw [c.t_congr (show r - 2 + 1 = r - 1 by omega), show r - 2 + 1 = r - 1 by omega,
      c.spineVal_even_root (by omega)]
    exact c.spineVal_even_root_adm hr
theorem CompTree.spineVal_odd_root_adm {a b : I} {r : ℕ} (c : CompTree A a b (2 * r + 1))
    (hr : 1 ≤ r) : A.AdmissibleTriple (c.spineVal (r - 1)) a b := by
  have hroot := c.root_adm (by omega)
  rw [c.spineVal_rootLeft (by omega), spineLen_two_mul_add_one hr] at hroot
  simpa [show (2 * r + 1) % 2 ≠ 0 by omega] using hroot

/-- Sigma/subtype representation of `CompTree A a b m` used for `DecidableEq` and `Fintype`. -/
def compTreeSigmaEquiv (A : AnyonSystem I) (a b : I) (m : ℕ) :
    CompTree A a b m ≃
      { p : (Fin (m / 2) → I) × (Fin (spineLen m) → I) //
        (∀ k : Fin (m / 2), A.AdmissibleTriple a a (p.1 k)) ∧
        (∀ j : Fin (spineLen m), A.AdmissibleTriple
          (if j.1 = 0 then p.1 ⟨0, zero_lt_half_of_pos_spineLen (Fin.pos j)⟩
           else p.2 ⟨j.1 - 1, by omega⟩)
          (p.1 ⟨j.1 + 1, succ_lt_half_of_lt_spineLen j.isLt⟩) (p.2 j)) ∧
        (∀ _hm : 3 ≤ m, A.AdmissibleTriple
          (if hs : 0 < spineLen m then p.2 ⟨spineLen m - 1, Nat.sub_lt hs zero_lt_one⟩
           else p.1 ⟨0, by omega⟩)
          (if m % 2 = 0 then p.1 ⟨m / 2 - 1, by omega⟩ else a) b) ∧
        (∀ _hm : m = 2, p.1 ⟨0, by omega⟩ = b) ∧ (m = 1 → a = b) ∧ (m = 0 → b = A.one) } where
  toFun c := ⟨(c.t, c.spine), c.t_adm, c.spine_adm, c.root_adm, c.two_eq, c.one_eq, c.zero_eq⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv s := by rcases s with ⟨⟨_, _⟩, _⟩; rfl

instance instDecidableEqCompTree (A : AnyonSystem I) (a b : I) (m : ℕ) :
    DecidableEq (CompTree A a b m) := Equiv.decidableEq (compTreeSigmaEquiv A a b m)
instance instFintypeCompTree (A : AnyonSystem I) (a b : I) (m : ℕ) :
    Fintype (CompTree A a b m) := Fintype.ofEquiv _ (compTreeSigmaEquiv A a b m).symm

/-- Smart constructor for `m = 1` computational trees when `a = b`. -/
def CompTree.ofOne (A : AnyonSystem I) {a b : I} (hab : a = b) : CompTree A a b 1 where
  t := Fin.elim0; spine := Fin.elim0; t_adm k := k.elim0; spine_adm j := j.elim0
  root_adm h := absurd h (by decide); two_eq h := absurd h (by decide)
  one_eq _ := hab; zero_eq h := absurd h (by decide)

/-- Smart constructor for `m = 2` computational trees (`t₁ = b ∈ a × a`). -/
def CompTree.ofTwo (A : AnyonSystem I) {a b : I} (hab : A.AdmissibleTriple a a b) :
    CompTree A a b 2 where
  t _ := b; spine := Fin.elim0; t_adm _ := hab; spine_adm j := j.elim0
  root_adm h := absurd h (by decide); two_eq _ := rfl
  one_eq h := absurd h (by decide); zero_eq h := absurd h (by decide)
@[simp] theorem CompTree.ofTwo_t (A : AnyonSystem I) {a b : I} (hab : A.AdmissibleTriple a a b)
    (k : Fin 1) : (CompTree.ofTwo A hab).t k = b := (rfl)

/-- Smart constructor for `m = 3` computational trees (`x ∈ a × a`, `b ∈ x × a`). -/
def CompTree.ofThree (A : AnyonSystem I) {a b x : I} (h1 : A.AdmissibleTriple a a x)
    (h2 : A.AdmissibleTriple x a b) : CompTree A a b 3 where
  t _ := x; spine := Fin.elim0; t_adm _ := h1; spine_adm j := j.elim0
  root_adm _ := by simpa using h2
  two_eq h := absurd h (by decide); one_eq h := absurd h (by decide)
  zero_eq h := absurd h (by decide)
@[simp] theorem CompTree.ofThree_t (A : AnyonSystem I) {a b x : I}
    (h1 : A.AdmissibleTriple a a x) (h2 : A.AdmissibleTriple x a b) (k : Fin 1) :
    (CompTree.ofThree A h1 h2).t k = x := (rfl)

/-- Smart constructor for `m = 4` computational trees (`t₁, t₂ ∈ a × a`, `b ∈ t₁ × t₂`). -/
def CompTree.ofFour (A : AnyonSystem I) {a b t₁ t₂ : I} (h1 : A.AdmissibleTriple a a t₁)
    (h2 : A.AdmissibleTriple a a t₂) (h3 : A.AdmissibleTriple t₁ t₂ b) : CompTree A a b 4 where
  t k := if k = 0 then t₁ else t₂; spine := Fin.elim0
  t_adm k := by fin_cases k <;> simp [h1, h2]
  spine_adm j := j.elim0; root_adm _ := by simpa using h3
  two_eq h := absurd h (by decide); one_eq h := absurd h (by decide)
  zero_eq h := absurd h (by decide)
@[simp] theorem CompTree.ofFour_t_zero (A : AnyonSystem I) {a b t₁ t₂ : I}
    (h1 : A.AdmissibleTriple a a t₁) (h2 : A.AdmissibleTriple a a t₂)
    (h3 : A.AdmissibleTriple t₁ t₂ b) : (CompTree.ofFour A h1 h2 h3).t 0 = t₁ := (rfl)
@[simp] theorem CompTree.ofFour_t_one (A : AnyonSystem I) {a b t₁ t₂ : I}
    (h1 : A.AdmissibleTriple a a t₁) (h2 : A.AdmissibleTriple a a t₂)
    (h3 : A.AdmissibleTriple t₁ t₂ b) : (CompTree.ofFour A h1 h2 h3).t 1 = t₂ := (rfl)

/-- Specialization of `CompTree` at `m = 1`. -/
def compTreeOneEquiv (A : AnyonSystem I) (a b : I) :
    CompTree A a b 1 ≃ ULift.{u} (PLift (a = b)) where
  toFun c := ULift.up (PLift.up (c.one_eq rfl))
  invFun h := CompTree.ofOne A h.down.down
  left_inv c := by ext k <;> exact k.elim0
  right_inv h := by rcases h with ⟨⟨_⟩⟩; rfl
@[simp] theorem compTreeOneEquiv_symm_apply (A : AnyonSystem I) (a b : I)
    (h : ULift.{u} (PLift (a = b))) :
    (compTreeOneEquiv A a b).symm h = CompTree.ofOne A h.down.down := (rfl)

/-- Specialization of `CompTree` at `m = 2`. -/
def compTreeTwoEquiv (A : AnyonSystem I) (a b : I) :
    CompTree A a b 2 ≃ ULift.{u} (PLift (A.AdmissibleTriple a a b)) where
  toFun c := ULift.up (PLift.up (c.two_eq rfl ▸ c.t_adm 0))
  invFun h := CompTree.ofTwo A h.down.down
  left_inv c := by ext k <;> first | { fin_cases k; exact (c.two_eq rfl).symm } | exact k.elim0
  right_inv h := by rcases h with ⟨⟨_⟩⟩; rfl
@[simp] theorem compTreeTwoEquiv_symm_apply (A : AnyonSystem I) (a b : I)
    (h : ULift.{u} (PLift (A.AdmissibleTriple a a b))) :
    (compTreeTwoEquiv A a b).symm h = CompTree.ofTwo A h.down.down := (rfl)

/-- Specialization of `CompTree` at `m = 3`. -/
def compTreeThreeEquiv (A : AnyonSystem I) (a b : I) :
    CompTree A a b 3 ≃ { x : I // A.AdmissibleTriple a a x ∧ A.AdmissibleTriple x a b } where
  toFun c := ⟨c.t 0, c.t_adm 0, by simpa using c.root_adm (by decide)⟩
  invFun s := CompTree.ofThree A s.2.1 s.2.2
  left_inv c := by ext k <;> first | { fin_cases k; rfl } | exact k.elim0
  right_inv s := by rcases s with ⟨_, _⟩; rfl
@[simp] theorem compTreeThreeEquiv_apply (A : AnyonSystem I) (a b : I) (c : CompTree A a b 3) :
    (compTreeThreeEquiv A a b c).1 = c.t 0 := (rfl)
@[simp] theorem compTreeThreeEquiv_symm_apply (A : AnyonSystem I) (a b : I)
    (s : { x : I // A.AdmissibleTriple a a x ∧ A.AdmissibleTriple x a b }) :
    (compTreeThreeEquiv A a b).symm s = CompTree.ofThree A s.2.1 s.2.2 := (rfl)

/-- Specialization of `CompTree` at `m = 4`. -/
def compTreeFourEquiv (A : AnyonSystem I) (a b : I) : CompTree A a b 4 ≃
    { p : I × I // A.AdmissibleTriple a a p.1 ∧ A.AdmissibleTriple a a p.2 ∧
      A.AdmissibleTriple p.1 p.2 b } where
  toFun c := ⟨(c.t 0, c.t 1), c.t_adm 0, c.t_adm 1, by simpa using c.root_adm (by decide)⟩
  invFun s := CompTree.ofFour A s.2.1 s.2.2.1 s.2.2.2
  left_inv c := by ext k <;> fin_cases k <;> rfl
  right_inv s := by rcases s with ⟨⟨_, _⟩, _⟩; rfl
@[simp] theorem compTreeFourEquiv_apply (A : AnyonSystem I) (a b : I) (c : CompTree A a b 4) :
    (compTreeFourEquiv A a b c).1 = (c.t 0, c.t 1) := (rfl)
@[simp] theorem compTreeFourEquiv_symm_apply (A : AnyonSystem I) (a b : I)
    (s : { p : I × I // A.AdmissibleTriple a a p.1 ∧ A.AdmissibleTriple a a p.2 ∧
      A.AdmissibleTriple p.1 p.2 b }) :
    (compTreeFourEquiv A a b).symm s = CompTree.ofFour A s.2.1 s.2.2.1 s.2.2.2 := (rfl)

private theorem spineLen_two_mul_lt_imp {r j : ℕ} (hj : j < spineLen (2 * r)) :
    2 ≤ r ∧ j < r - 2 := by
  by_cases hr2 : 2 ≤ r
  · exact ⟨hr2, by rwa [spineLen_two_mul hr2] at hj⟩
  · simp [spineLen, show 2 * r ≤ 2 by omega] at hj

private def CompTree.restrictEven {a b : I} {r m : ℕ} (hr : 1 ≤ r) (hm : r ≤ m / 2)
    (hsl : spineLen m = r - 1) (c : CompTree A a b m) :
    CompTree A a (c.spineVal (r - 1)) (2 * r) where
  t k := c.t ⟨k.1, by omega⟩
  spine j := c.spine ⟨j.1, by obtain ⟨_, hj⟩ := spineLen_two_mul_lt_imp j.isLt; omega⟩
  t_adm k := c.t_adm ⟨k.1, by omega⟩
  spine_adm j := by
    obtain ⟨_, _⟩ := spineLen_two_mul_lt_imp j.isLt
    by_cases hj0 : j.1 = 0 <;> simpa [hj0] using c.spine_adm ⟨j.1, by omega⟩
  root_adm _ := by
    have hr2 : 2 ≤ r := by omega
    have hj : r - 2 < spineLen m := by omega
    have hmr : (2 * r) / 2 - 1 < m / 2 := by omega
    have hstep := c.spineVal_step_adm hj
    rw [show c.spineVal (r - 2 + 1) = c.spineVal (r - 1) from congrArg c.spineVal (by omega),
      c.t_congr (hi := succ_lt_half_of_lt_spineLen hj) (hj := hmr) (by omega)] at hstep
    simp only [show (2 * r) % 2 = 0 by omega, ↓reduceIte]
    by_cases hs : 0 < spineLen (2 * r)
    · have hsp2 := spineLen_two_mul hr2
      have hlt : r - 3 < spineLen m := (by omega)
      have hsp' : c.spine ⟨spineLen (2 * r) - 1, by
          obtain ⟨_, _⟩ := spineLen_two_mul_lt_imp (Nat.sub_lt hs zero_lt_one); omega⟩ =
          c.spineVal (r - 2) := by
        rw [c.spine_congr (hj := hlt) (by omega), ← c.spineVal_succ_of_lt hlt]
        exact congrArg c.spineVal (by omega)
      simpa [hs, hsp'] using hstep
    · have hsp2 := spineLen_two_mul hr2
      obtain rfl : r = 2 := (by omega)
      simpa [hs, c.spineVal_zero (by omega)] using hstep
  two_eq _ := by obtain rfl : r = 1 := (by omega); exact (c.spineVal_zero (by omega)).symm
  one_eq h1 := absurd h1 (by omega)
  zero_eq h0 := absurd h0 (by omega)

private def CompTree.extendEven {a b l : I} {r m : ℕ} (hr : 1 ≤ r) (hm : 3 ≤ m)
    (hm2 : r ≤ m / 2) (hsl : spineLen m = r - 1) (prev : CompTree A a l (2 * r))
    (t' : Fin (m / 2) → I)
    (ht_eq : ∀ (k : ℕ) (hk1 : k < r) (hk2 : k < m / 2), t' ⟨k, hk2⟩ = prev.t ⟨k, by omega⟩)
    (ht_adm : ∀ k : Fin (m / 2), A.AdmissibleTriple a a (t' k))
    (hroot : A.AdmissibleTriple l (if m % 2 = 0 then t' ⟨m / 2 - 1, by omega⟩ else a) b) :
    CompTree A a b m where
  t := t'; spine j := if hj : j.1 < spineLen (2 * r) then prev.spine ⟨j.1, hj⟩ else l
  t_adm := ht_adm
  spine_adm j := by
    have hjlt : j.1 < r - 1 := by rw [← hsl]; exact j.isLt
    have hr2 : 2 ≤ r := by omega
    have hsp := spineLen_two_mul hr2
    have hL : (if j.1 = 0 then t' ⟨0, zero_lt_half_of_pos_spineLen (Fin.pos j)⟩
        else if h : j.1 - 1 < spineLen (2 * r) then prev.spine ⟨j.1 - 1, h⟩ else l) =
        prev.spineVal j.1 := by
      by_cases hj0 : j.1 = 0
      · simp [hj0, ht_eq 0 (by omega), prev.spineVal_zero (by omega)]
      · have hp : j.1 - 1 < spineLen (2 * r) := (by omega)
        simp [hj0, hp, ← prev.spineVal_succ_of_lt hp, show j.1 - 1 + 1 = j.1 by omega]
    have hO : (if hj : j.1 < spineLen (2 * r) then prev.spine ⟨j.1, hj⟩ else l) =
        prev.spineVal (j.1 + 1) := by
      by_cases hj : j.1 < spineLen (2 * r)
      · simp [hj]
      · simp [hj, show j.1 + 1 = r - 1 by omega, prev.spineVal_even_root hr]
    rw [hL, ht_eq (j.1 + 1) (by omega), hO]; exact prev.spineVal_even_step_adm hr2 hjlt
  root_adm _ := by
    by_cases hs : 0 < spineLen m
    · have hr2 : 2 ≤ r := (by omega)
      simpa [hs, show ¬ (spineLen m - 1 < spineLen (2 * r)) by
        rw [hsl, spineLen_two_mul hr2]; omega] using hroot
    · obtain rfl : r = 1 := (by omega)
      simpa [hs, (ht_eq 0 (by omega) _).trans (prev.two_eq rfl)] using hroot
  two_eq h := absurd h (by omega); one_eq h := absurd h (by omega); zero_eq h := absurd h (by omega)

private theorem CompTree.extendEven_spineVal {a b l : I} {r m : ℕ} (hr : 1 ≤ r) (hm : 3 ≤ m)
    (hm2 : r ≤ m / 2) (hsl : spineLen m = r - 1) (prev : CompTree A a l (2 * r))
    (t' : Fin (m / 2) → I)
    (ht_eq : ∀ (k : ℕ) (hk1 : k < r) (hk2 : k < m / 2), t' ⟨k, hk2⟩ = prev.t ⟨k, by omega⟩)
    (ht_adm : ∀ k : Fin (m / 2), A.AdmissibleTriple a a (t' k))
    (hroot : A.AdmissibleTriple l (if m % 2 = 0 then t' ⟨m / 2 - 1, by omega⟩ else a) b) :
    (CompTree.extendEven hr hm hm2 hsl prev t' ht_eq ht_adm hroot).spineVal (r - 1) = l := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [CompTree.spineVal_zero _ (by omega)]; exact (ht_eq 0 (by omega) _).trans (prev.two_eq rfl)
  · rw [show r - 1 = (r - 2) + 1 by omega, CompTree.spineVal_succ_of_lt _ (by omega)]
    simp [CompTree.extendEven, spineLen_two_mul hr2]

private theorem extendEven_spine_cancel {a b : I} {r m : ℕ} (hr : 1 ≤ r)
    (hsl : spineLen m = r - 1) (c : CompTree A a b m) (k : Fin (spineLen m)) :
    (if hk : k.1 < spineLen (2 * r) then
       c.spine ⟨k.1, by obtain ⟨_, _⟩ := spineLen_two_mul_lt_imp hk; omega⟩
     else c.spineVal (r - 1)) = c.spine k := by
  by_cases hk : k.1 < spineLen (2 * r)
  · simp [hk]
  · have hr2 : 2 ≤ r := by by_contra h; have := k.isLt; omega
    have hsp := spineLen_two_mul hr2; have hlt := k.isLt
    simp only [hk, ↓reduceDIte]; rw [show r - 1 = k.1 + 1 by omega, c.spineVal_succ_of_lt hlt]

private def compTreeEvenStepInv {a b : I} {r : ℕ} (hr : 1 ≤ r)
    (s : Σ p : { p : I × I // A.AdmissibleTriple p.1 p.2 b ∧ A.AdmissibleTriple a a p.2 },
      CompTree A a p.1.1 (2 * r)) : CompTree A a b (2 * (r + 1)) :=
  CompTree.extendEven hr (by omega) (by omega) (spineLen_two_mul (by omega)) s.2
    (fun k ↦ if hk : k.1 < r then s.2.t ⟨k.1, by omega⟩ else s.1.1.2) (fun k hk1 _ ↦ by simp [hk1])
    (fun k ↦ by by_cases hk : k.1 < r <;> simp [hk, s.2.t_adm, s.1.2.2])
    (by simpa [show (2 * (r + 1)) % 2 = 0 by omega] using s.1.2.1)

/-- Even-step recursive decomposition of `CompTree A a b (2 * (r + 1))` (`r ≥ 1`), peeling off
the rightmost pair `t_{r+1} ∈ a × a` and the penultimate spine label fusing with `t_{r+1}` to `b`.
-/
def compTreeEvenStepEquiv (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r) :
    CompTree A a b (2 * (r + 1)) ≃
      Σ p : { p : I × I // A.AdmissibleTriple p.1 p.2 b ∧ A.AdmissibleTriple a a p.2 },
        CompTree A a p.1.1 (2 * r) where
  toFun c :=
    ⟨⟨(c.spineVal (r - 1), c.t ⟨r, by omega⟩),
      ⟨by simpa [show (r + 1) - 2 = r - 1 by omega, show (r + 1) - 1 = r by omega] using
          c.spineVal_even_root_adm (by omega : 2 ≤ r + 1), c.t_adm ⟨r, by omega⟩⟩⟩,
     c.restrictEven hr (by omega) (spineLen_two_mul (by omega))⟩
  invFun := compTreeEvenStepInv hr
  left_inv c := by
    ext k
    · change (if hk : k.1 < r then c.t ⟨k.1, _⟩ else c.t ⟨r, _⟩) = c.t k
      split_ifs <;> exact c.t_congr (by have := k.isLt; omega)
    · exact extendEven_spine_cancel hr (spineLen_two_mul (by omega)) c k
  right_inv s := by
    rcases s with ⟨⟨⟨p1, p2⟩, hadm1, hadm2⟩, prev⟩
    have hp1 : (compTreeEvenStepInv hr ⟨⟨(p1, p2), hadm1, hadm2⟩, prev⟩).spineVal (r - 1) = p1 :=
      CompTree.extendEven_spineVal hr _ _ _ prev _ _ _ _
    refine Sigma.ext_iff.mpr ⟨Subtype.ext (Prod.ext hp1 (by simp [compTreeEvenStepInv,
      CompTree.extendEven])), CompTree.heq_of_eq hp1
      (fun k ↦ by have hk : k.1 < r := by have := k.isLt; omega
                  simp [CompTree.restrictEven, compTreeEvenStepInv, CompTree.extendEven, hk])
      (fun j ↦ by simp [CompTree.restrictEven, compTreeEvenStepInv, CompTree.extendEven])⟩

@[simp] theorem compTreeEvenStepEquiv_apply_fst (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * (r + 1))) :
    (compTreeEvenStepEquiv A a b hr c).1.1 = (c.spineVal (r - 1), c.t ⟨r, by omega⟩) := (rfl)
@[simp] theorem compTreeEvenStepEquiv_symm_t (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r)
    (s : Σ p : { p : I × I // A.AdmissibleTriple p.1 p.2 b ∧ A.AdmissibleTriple a a p.2 },
      CompTree A a p.1.1 (2 * r)) (k : Fin (2 * (r + 1) / 2)) :
    ((compTreeEvenStepEquiv A a b hr).symm s).t k =
      if hk : k.1 < r then s.2.t ⟨k.1, by omega⟩ else s.1.1.2 := (rfl)

private def compTreeOddInv {a b : I} {r : ℕ} (hr : 1 ≤ r)
    (s : Σ l : { l : I // A.AdmissibleTriple l a b }, CompTree A a l (2 * r)) :
    CompTree A a b (2 * r + 1) :=
  CompTree.extendEven hr (by omega) (by omega) (spineLen_two_mul_add_one hr) s.2
    (fun k ↦ s.2.t ⟨k.1, by omega⟩) (fun _ _ _ ↦ s.2.t_congr rfl)
    (fun k ↦ s.2.t_adm ⟨k.1, by omega⟩)
    (by simpa [show (2 * r + 1) % 2 ≠ 0 by omega] using s.1.2)

/-- Odd-from-even decomposition of `CompTree A a b (2 * r + 1)` (`r ≥ 1`), peeling off the
unpaired right strand `a` fusing with the last spine label `\ell_{r-1}` (or `t_1` when `r = 1`). -/
def compTreeOddEquivEven (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r) :
    CompTree A a b (2 * r + 1) ≃
      Σ l : { l : I // A.AdmissibleTriple l a b }, CompTree A a l (2 * r) where
  toFun c :=
    ⟨⟨c.spineVal (r - 1), c.spineVal_odd_root_adm hr⟩,
     c.restrictEven hr (by omega) (spineLen_two_mul_add_one hr)⟩
  invFun := compTreeOddInv hr
  left_inv c := by
    ext k
    · exact c.t_congr rfl
    · exact extendEven_spine_cancel hr (spineLen_two_mul_add_one hr) c k
  right_inv s := by
    rcases s with ⟨⟨l, hadm⟩, evenTree⟩
    have hl : (compTreeOddInv hr ⟨⟨l, hadm⟩, evenTree⟩).spineVal (r - 1) = l :=
      CompTree.extendEven_spineVal hr _ _ _ evenTree _ _ _ _
    refine Sigma.ext_iff.mpr ⟨Subtype.ext hl, CompTree.heq_of_eq hl
      (fun k ↦ by simp [CompTree.restrictEven, compTreeOddInv, CompTree.extendEven])
      (fun j ↦ by simp [CompTree.restrictEven, compTreeOddInv, CompTree.extendEven])⟩

@[simp] theorem compTreeOddEquivEven_apply_fst (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * r + 1)) :
    (compTreeOddEquivEven A a b hr c).1.1 = c.spineVal (r - 1) := (rfl)
@[simp] theorem compTreeOddEquivEven_symm_t (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r)
    (s : Σ l : { l : I // A.AdmissibleTriple l a b }, CompTree A a l (2 * r))
    (k : Fin ((2 * r + 1) / 2)) :
    ((compTreeOddEquivEven A a b hr).symm s).t k = s.2.t ⟨k.1, by omega⟩ := (rfl)

/-- Inductive fusion-spine labeling `(\ell_1, \dots, \ell_{n-1})` fusing a seed label `s` against
subsequent fusion outputs `ts : Fin n → I` into root `b`. -/
def SpineChain (A : AnyonSystem I) (s : I) : ∀ {n : ℕ}, (Fin n → I) → I → Type u
  | 0, _, b => ULift.{u} (PLift (s = b))
  | 1, ts, b => ULift.{u} (PLift (A.AdmissibleTriple s (ts 0) b))
  | _ + 2, ts, b =>
    Σ ℓ : { ℓ : I // A.AdmissibleTriple s (ts 0) ℓ }, SpineChain A ℓ.1 (Fin.tail ts) b

/-- One-step recursive decomposition of `SpineChain` (`\label[prop]{comp basis}` proof),
peeling off the first internal spine label `\ell_1 ∈ s × ts_0`. -/
def spineChainStepEquiv (A : AnyonSystem I) (s : I) :
    ∀ {n : ℕ} (ts : Fin (n + 1) → I) (b : I),
      SpineChain A s ts b ≃
        Σ ℓ : { ℓ : I // A.AdmissibleTriple s (ts 0) ℓ }, SpineChain A ℓ.1 (Fin.tail ts) b
  | 0, _, b =>
    { toFun h := ⟨⟨b, h.down.down⟩, ULift.up (PLift.up rfl)⟩
      invFun p := ULift.up (PLift.up (p.2.down.down ▸ p.1.2))
      left_inv h := by rcases h with ⟨⟨_⟩⟩; rfl
      right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨⟨rfl⟩⟩⟩; rfl }
  | _ + 1, _, _ => Equiv.refl _

end CompTreeSection

/-! ### 3. Bijection `(pairedPow A a m).Idx b ≃ CompTree A a b m` and `compBasis` -/

section BasisConstruction

variable {A : AnyonSystem I}

private def twoTensorIdxEquiv (A : AnyonSystem I) (a b : I) :
    (simpleObj A a ⊗ simpleObj A a).Idx b ≃ ULift.{u} (PLift (A.AdmissibleTriple a a b)) where
  toFun p := by rcases p with ⟨_, _, adm, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; exact ULift.up (PLift.up adm)
  invFun h := ⟨a, a, h.down.down, simpleIdx A a, simpleIdx A a⟩
  left_inv p := by rcases p with ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; rfl
  right_inv h := by rcases h with ⟨⟨_⟩⟩; rfl

private def tensorPairIdxEquiv (A : AnyonSystem I) (X : AnyonCat A) (a b : I) :
    (X ⊗ (simpleObj A a ⊗ simpleObj A a)).Idx b ≃
      Σ p : { p : I × I // A.AdmissibleTriple p.1 p.2 b ∧ A.AdmissibleTriple a a p.2 },
        X.Idx p.1.1 where
  toFun q := ⟨⟨(q.left, q.right), q.adm, (twoTensorIdxEquiv A a q.right q.y).down.down⟩, q.x⟩
  invFun s := ⟨s.1.1.1, s.1.1.2, s.1.2.1, s.2,
    (twoTensorIdxEquiv A a s.1.1.2).symm (ULift.up (PLift.up s.1.2.2))⟩
  left_inv q := by rcases q with ⟨_, _, _, _, ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩⟩; rfl
  right_inv s := by rcases s with ⟨⟨⟨_, _⟩, _, _⟩, _⟩; rfl

/-- Explicit equivalence `(pairedPowEven A a r).Idx b ≃ CompTree A a b (2 * r)` for `r ≥ 1`. -/
def pairedPowEvenIdxEquivCompTree (A : AnyonSystem I) (a : I) :
    ∀ {r : ℕ} (b : I), 1 ≤ r → (pairedPowEven A a r).Idx b ≃ CompTree A a b (2 * r)
  | 0, _, hr => absurd hr (by decide)
  | 1, b, _ => (twoTensorIdxEquiv A a b).trans (compTreeTwoEquiv A a b).symm
  | r + 2, b, _ => (tensorPairIdxEquiv A (pairedPowEven A a (r + 1)) a b).trans
    ((Equiv.sigmaCongrRight fun p :
        { p : I × I // A.AdmissibleTriple p.1 p.2 b ∧ A.AdmissibleTriple a a p.2 } ↦
        pairedPowEvenIdxEquivCompTree A a p.1.1 (Nat.succ_pos r)).trans
      (compTreeEvenStepEquiv A a b (Nat.succ_pos r)).symm)

/-- Explicit bijection `(pairedPow A a m).Idx b ≃ CompTree A a b m` for every `m ≥ 1`. -/
def pairedPowIdxEquivCompTree (A : AnyonSystem I) (a b : I) :
    ∀ {m : ℕ}, 1 ≤ m → (pairedPow A a m).Idx b ≃ CompTree A a b m
  | 0, hm => absurd hm (by decide)
  | 1, _ =>
    { toFun p := CompTree.ofOne A p.down.down.symm
      invFun c := ULift.up (PLift.up (c.one_eq rfl).symm)
      left_inv p := by rcases p with ⟨⟨_⟩⟩; rfl
      right_inv c := by ext k <;> exact k.elim0 }
  | k + 2, _ =>
    if h : k % 2 = 0 then
      let r := k / 2 + 1; have h2r : 2 * r = k + 2 := by omega
      (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (by
        rw [show k + 2 = 2 * r from h2r.symm, pairedPow_two_mul]))).trans
        ((pairedPowEvenIdxEquivCompTree A a b (by omega)).trans
          (Equiv.cast (congrArg (CompTree A a b) h2r)))
    else
      let r := k / 2 + 1; have h2r1 : 2 * r + 1 = k + 2 := by omega
      let e0 : (pairedPow A a (k + 2)).Idx b ≃ (pairedPowEven A a r ⊗ simpleObj A a).Idx b :=
        Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (by
          rw [show k + 2 = 2 * r + 1 from h2r1.symm, pairedPow_two_mul_add_one A a (by omega)]))
      let e1 : (pairedPowEven A a r ⊗ simpleObj A a).Idx b ≃
          Σ l : { l : I // A.AdmissibleTriple l a b }, CompTree A a l (2 * r) :=
        { toFun q := ⟨⟨q.left, match q with | ⟨_, _, adm, _, ⟨⟨rfl⟩⟩⟩ => adm⟩,
            pairedPowEvenIdxEquivCompTree A a q.left (by omega) q.x⟩
          invFun s := ⟨s.1.1, a, s.1.2,
            (pairedPowEvenIdxEquivCompTree A a s.1.1 (by omega)).symm s.2, simpleIdx A a⟩
          left_inv q := by rcases q with ⟨_, _, _, _, ⟨⟨rfl⟩⟩⟩; simp
          right_inv s := by rcases s with ⟨⟨_, _⟩, _⟩; simp }
      e0.trans ((e1.trans (compTreeOddEquivEven A a b (by omega)).symm).trans
        (Equiv.cast (congrArg (CompTree A a b) h2r1)))

@[simp] theorem pairedPowIdxEquivCompTree_one_apply (A : AnyonSystem I) (a b : I) (hm : 1 ≤ 1)
    (p : (pairedPow A a 1).Idx b) : pairedPowIdxEquivCompTree A a b hm p = CompTree.ofOne A
      (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_one A a)) p).down.down.symm :=
  (rfl)
@[simp] theorem pairedPowIdxEquivCompTree_symm_one (A : AnyonSystem I) (a b : I) (hm : 1 ≤ 1)
    (T : CompTree A a b 1) : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_one A a).symm)
        (ULift.up (PLift.up (T.one_eq rfl).symm)) := (rfl)

/-- Linear isomorphism `(X ⟶ simpleObj A b) ≃ₗ[ℂ] (X.Idx b → ℂ)` identifying morphisms
into a simple object with column-vector functions on `X.Idx b`. -/
def pairedPowHomEquiv (A : AnyonSystem I) (X : AnyonCat A) (b : I) :
    (X ⟶ simpleObj A b) ≃ₗ[ℂ] (X.Idx b → ℂ) where
  toFun f i := f.mat b (simpleIdx A b) i
  invFun v := ⟨fun c ↦ Matrix.of fun _ i ↦ if h : c = b then v (h ▸ i) else 0⟩
  left_inv f := by
    ext c r i; rcases r with ⟨⟨rfl⟩⟩
    simp [show (⟨⟨rfl⟩⟩ : (simpleObj A c).Idx c) = simpleIdx A c from Subsingleton.elim _ _]
  right_inv v := by funext i; simp
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem pairedPowHomEquiv_apply (A : AnyonSystem I) (X : AnyonCat A) (b : I)
    (f : X ⟶ simpleObj A b) (i : X.Idx b) :
    pairedPowHomEquiv A X b f i = f.mat b (simpleIdx A b) i := (rfl)
@[simp] theorem pairedPowHomEquiv_symm_apply (A : AnyonSystem I) (X : AnyonCat A) (b : I)
    (v : X.Idx b → ℂ) (c : I) (r : (simpleObj A b).Idx c) (j : X.Idx c) :
    ((pairedPowHomEquiv A X b).symm v).mat c r j = if h : c = b then v (h ▸ j) else 0 := (rfl)

/-- Basis morphism `X ⟶ simpleObj A b` supported at a single multiplicity index `i : X.Idx b`. -/
def deltaVector {A : AnyonSystem I} {X : AnyonCat A} {b : I} (i : X.Idx b) : X ⟶ simpleObj A b :=
  (pairedPowHomEquiv A X b).symm (Pi.single i 1)

@[simp] theorem deltaVector_mat_apply {A : AnyonSystem I} {X : AnyonCat A} {b : I} (i : X.Idx b)
    (c : I) (r : (simpleObj A b).Idx c) (j : X.Idx c) :
    (deltaVector i).mat c r j = if h : c = b then if h ▸ j = i then 1 else 0 else 0 := by
  simp only [deltaVector, pairedPowHomEquiv_symm_apply]; split_ifs with h <;> simp [*]
theorem deltaVector_mat_self {A : AnyonSystem I} {X : AnyonCat A} {b : I} (i j : X.Idx b) :
    (deltaVector i).mat b (simpleIdx A b) j = if j = i then 1 else 0 := by simp
theorem pairedPowHomEquiv_deltaVector {A : AnyonSystem I} {X : AnyonCat A} {b : I} (i : X.Idx b) :
    pairedPowHomEquiv A X b (deltaVector i) = Pi.single i 1 :=
  (pairedPowHomEquiv A X b).apply_symm_apply _

private def tensorPowHomEquivCompTree (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m) :
    (TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) ≃ₗ[ℂ] (CompTree A a b m → ℂ) :=
  (CategoryTheory.Linear.homCongr ℂ (pairedPowIso A a m).symm (Iso.refl (simpleObj A b))).trans
    ((pairedPowHomEquiv A (pairedPow A a m) b).trans
      (LinearEquiv.funCongrLeft ℂ ℂ (pairedPowIdxEquivCompTree A a b hm).symm))

/-- Computational basis `compBasis` of `(TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b)`
indexed by paired fusion trees `CompTree A a b m` (`\mathcal{T}_m`). -/
def compBasis (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m) :
    Module.Basis (CompTree A a b m) ℂ (TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) :=
  Module.Basis.ofEquivFun (tensorPowHomEquivCompTree A a b hm)

@[simp] theorem compBasis_apply (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m)
    (T : CompTree A a b m) : compBasis A a b hm T =
      (pairedPowIso A a m).inv ≫ deltaVector ((pairedPowIdxEquivCompTree A a b hm).symm T) := by
  rw [compBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [tensorPowHomEquivCompTree, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  have hpi : (LinearEquiv.funCongrLeft ℂ ℂ (pairedPowIdxEquivCompTree A a b hm).symm).symm
      (Pi.single T 1) = Pi.single ((pairedPowIdxEquivCompTree A a b hm).symm T) 1 := by
    funext i; simp [LinearEquiv.funCongrLeft_symm, Pi.single_apply, Equiv.eq_symm_apply, eq_comm]
  rw [hpi, CategoryTheory.Linear.homCongr_symm_apply]; simp [deltaVector]

theorem pairedPowIso_hom_comp_compBasis (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m)
    (T : CompTree A a b m) : (pairedPowIso A a m).hom ≫ compBasis A a b hm T =
      deltaVector ((pairedPowIdxEquivCompTree A a b hm).symm T) := by
  rw [compBasis_apply, Iso.hom_inv_id_assoc]

@[simp] theorem compBasis_repr_apply (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m)
    (v : TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) (T : CompTree A a b m) :
    (compBasis A a b hm).repr v T = ((pairedPowIso A a m).hom ≫ v).mat b (simpleIdx A b)
      ((pairedPowIdxEquivCompTree A a b hm).symm T) := by
  rw [compBasis, Module.Basis.ofEquivFun_repr_apply]
  dsimp only [tensorPowHomEquivCompTree, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
  rw [CategoryTheory.Linear.homCongr_apply]; simp

theorem compBasis_repr_comp_apply (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m)
    (φ : TauCeti.tensorPow (simpleObj A a) m ⟶ TauCeti.tensorPow (simpleObj A a) m)
    (T₀ T : CompTree A a b m) : (compBasis A a b hm).repr (φ ≫ compBasis A a b hm T₀) T =
      ((pairedPowIso A a m).hom ≫ φ ≫ (pairedPowIso A a m).inv).mat b
        ((pairedPowIdxEquivCompTree A a b hm).symm T₀)
        ((pairedPowIdxEquivCompTree A a b hm).symm T) := by
  rw [compBasis_repr_apply]
  have hcomp : (pairedPowIso A a m).hom ≫ φ ≫ compBasis A a b hm T₀ =
      ((pairedPowIso A a m).hom ≫ φ ≫ (pairedPowIso A a m).inv) ≫
        deltaVector ((pairedPowIdxEquivCompTree A a b hm).symm T₀) := by
    rw [compBasis_apply]; simp [Category.assoc]
  rw [hcomp, comp_mat, Matrix.mul_apply,
    Finset.sum_eq_single ((pairedPowIdxEquivCompTree A a b hm).symm T₀)]
  · simp
  · intro x _ hx; simp [hx]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Dimension formula: `\dim \mathrm{Hom}(a^{\otimes m}, b) = |\mathcal{T}_m|`. -/
theorem compBasis_finrank (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℂ (TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) =
      Fintype.card (CompTree A a b m) := Module.finrank_eq_card_basis (compBasis A a b hm)

/-- Matrix-entry identity for conjugating by `eqToHom h` along `AnyonCat` object equalities. -/
theorem eqToHom_conj_mat {A : AnyonSystem I} {X Y : AnyonCat A} (h : X = Y) (f : Y ⟶ Y)
    (c : I) (q p : Y.Idx c) :
    (eqToHom h ≫ f ≫ eqToHom h.symm).mat c
        (Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx c) h.symm) q)
        (Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx c) h.symm) p) = f.mat c q p := by
  subst h; simp

/-- Canonical index in `(simpleObj A a ⊗ simpleObj A a).Idx b` for `T : CompTree A a b 2`. -/
def twoTensorIdx (A : AnyonSystem I) (a b : I) (T : CompTree A a b 2) :
    (simpleObj A a ⊗ simpleObj A a).Idx b :=
  ⟨a, a, T.two_eq rfl ▸ T.t_adm 0, simpleIdx A a, simpleIdx A a⟩
theorem twoTensorIdx_def (A : AnyonSystem I) (a b : I) (T : CompTree A a b 2) :
    twoTensorIdx A a b T = ⟨a, a, T.two_eq rfl ▸ T.t_adm 0, simpleIdx A a, simpleIdx A a⟩ := (rfl)

/-- Canonical index in `((a ⊗ a) ⊗ a).Idx b` for `T : CompTree A a b 3`. -/
def threeTensorIdx (A : AnyonSystem I) (a b : I) (T : CompTree A a b 3) :
    ((simpleObj A a ⊗ simpleObj A a) ⊗ simpleObj A a).Idx b :=
  ⟨T.t 0, a, by simpa using T.root_adm (by decide),
    ⟨a, a, T.t_adm 0, simpleIdx A a, simpleIdx A a⟩, simpleIdx A a⟩
theorem threeTensorIdx_def (A : AnyonSystem I) (a b : I) (T : CompTree A a b 3) :
    threeTensorIdx A a b T = ⟨T.t 0, a, by simpa using T.root_adm (by decide),
      ⟨a, a, T.t_adm 0, simpleIdx A a, simpleIdx A a⟩, simpleIdx A a⟩ := (rfl)

/-- Canonical index in `((a ⊗ a) ⊗ (a ⊗ a)).Idx b` for `T : CompTree A a b 4`. -/
def fourTensorIdx (A : AnyonSystem I) (a b : I) (T : CompTree A a b 4) :
    ((simpleObj A a ⊗ simpleObj A a) ⊗ (simpleObj A a ⊗ simpleObj A a)).Idx b :=
  ⟨T.t 0, T.t 1, by simpa using T.root_adm (by decide),
    ⟨a, a, T.t_adm 0, simpleIdx A a, simpleIdx A a⟩,
    ⟨a, a, T.t_adm 1, simpleIdx A a, simpleIdx A a⟩⟩
theorem fourTensorIdx_def (A : AnyonSystem I) (a b : I) (T : CompTree A a b 4) :
    fourTensorIdx A a b T = ⟨T.t 0, T.t 1, by simpa using T.root_adm (by decide),
      ⟨a, a, T.t_adm 0, simpleIdx A a, simpleIdx A a⟩,
      ⟨a, a, T.t_adm 1, simpleIdx A a, simpleIdx A a⟩⟩ := (rfl)

private theorem pairedPowEvenIdx_symm_one_aux (A : AnyonSystem I) (a b : I)
    (hr : 1 ≤ 1) (T : CompTree A a b (2 * 1)) :
    (pairedPowEvenIdxEquivCompTree A a b hr).symm T = twoTensorIdx A a b T := rfl
@[simp] theorem pairedPowEvenIdxEquivCompTree_symm_one (A : AnyonSystem I) (a b : I)
    (hr : 1 ≤ 1) (T : CompTree A a b (2 * 1)) :
    (pairedPowEvenIdxEquivCompTree A a b hr).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPowEven_one A a).symm)
        (twoTensorIdx A a b T) := pairedPowEvenIdx_symm_one_aux A a b hr T
theorem pairedPowEvenIdxEquivCompTree_symm_add_two (A : AnyonSystem I) (a b : I) (r : ℕ)
    (T : CompTree A a b (2 * (r + 2))) :
    (pairedPowEvenIdxEquivCompTree A a b (by omega)).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPowEven_add_two A a r).symm)
        (let s := compTreeEvenStepEquiv A a b (Nat.succ_pos r) T
         ⟨s.1.1.1, s.1.1.2, s.1.2.1,
           (pairedPowEvenIdxEquivCompTree A a s.1.1.1 (Nat.succ_pos r)).symm s.2,
           ⟨a, a, s.1.2.2, simpleIdx A a, simpleIdx A a⟩⟩) := by
  rw [pairedPowEvenIdxEquivCompTree]; rfl

private theorem equiv_cast_symm_defeq {α : Type u} (h : α = α) (x : α) :
    (Equiv.cast h).symm x = x := rfl
private theorem cast_nat_subst {α : ℕ → Type u} {β : Type u} {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (f : ∀ r, r = r₂ → α r) (h₁ : α r₁ = β) (h₂ : α r₂ = β) :
    Equiv.cast h₁ (f r₁ hr) = Equiv.cast h₂ (f r₂ rfl) := by subst hr; rfl

theorem pairedPowIdxEquivCompTree_symm_two_mul (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ 2 * r) (T : CompTree A a b (2 * r)) :
    (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_two_mul A a r).symm)
        ((pairedPowEvenIdxEquivCompTree A a b hr).symm T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h0 : Nat.mul 2 k % 2 = 0 := by change (2 * k) % 2 = 0; omega
  have hk : Nat.mul 2 k / 2 + 1 = k + 1 := by change (2 * k) / 2 + 1 = k + 1; omega
  rw [pairedPowIdxEquivCompTree]
  simp only [h0, ↓reduceDIte, Equiv.symm_trans_apply, ← Equiv.cast_symm]
  exact cast_nat_subst (α := fun r ↦ (pairedPowEven A a r).Idx b) hk
    (fun r' hr' ↦ (pairedPowEvenIdxEquivCompTree A a b (by omega)).symm
      (Equiv.cast (congrArg (CompTree A a b) (congrArg (2 * ·) hr'.symm)) T)) _ _

theorem pairedPowIdxEquivCompTree_symm_two_mul_add_one (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ 2 * r + 1) (T : CompTree A a b (2 * r + 1)) :
    (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_two_mul_add_one A a hr).symm)
        (let s := compTreeOddEquivEven A a b hr T
         ⟨s.1.1, a, s.1.2, (pairedPowEvenIdxEquivCompTree A a s.1.1 hr).symm s.2,
           simpleIdx A a⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h1 : ¬ ((Nat.mul 2 k + 1) % 2 = 0) := by change ¬ ((2 * k + 1) % 2 = 0); omega
  have hk : (Nat.mul 2 k + 1) / 2 + 1 = k + 1 := by change (2 * k + 1) / 2 + 1 = k + 1; omega
  rw [pairedPowIdxEquivCompTree]; simp only [h1, ↓reduceDIte, Equiv.symm_trans_apply,
    Equiv.symm_symm, ← Equiv.cast_symm]
  exact cast_nat_subst (α := fun r ↦ (pairedPowEven A a r ⊗ simpleObj A a).Idx b) hk
    (fun r' hr' ↦ let T' : CompTree A a b (2 * r' + 1) :=
        Equiv.cast (congrArg (CompTree A a b) (congrArg (fun n ↦ 2 * n + 1) hr'.symm)) T
      let s := compTreeOddEquivEven A a b (by omega) T'
      ⟨s.1.1, a, s.1.2, (pairedPowEvenIdxEquivCompTree A a s.1.1 (by omega)).symm s.2,
        simpleIdx A a⟩) _ _

@[simp] theorem pairedPowIdxEquivCompTree_symm_two (A : AnyonSystem I) (a b : I) (hm : 1 ≤ 2)
    (T : CompTree A a b 2) : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_two A a).symm)
        (twoTensorIdx A a b T) := by
  rw [pairedPowIdxEquivCompTree]
  simp only [show (0 : ℕ) % 2 = 0 by decide, ↓reduceDIte, Equiv.symm_trans_apply]
  erw [equiv_cast_symm_defeq, equiv_cast_symm_defeq]
@[simp] theorem pairedPowIdxEquivCompTree_symm_three (A : AnyonSystem I) (a b : I) (hm : 1 ≤ 3)
    (T : CompTree A a b 3) : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_three A a).symm)
        (threeTensorIdx A a b T) := by
  rw [pairedPowIdxEquivCompTree]; simp only [show ¬ ((1 : ℕ) % 2 = 0) by decide, ↓reduceDIte,
    Equiv.symm_trans_apply, Equiv.symm_symm]
  erw [equiv_cast_symm_defeq, equiv_cast_symm_defeq]
@[simp] theorem pairedPowIdxEquivCompTree_symm_four (A : AnyonSystem I) (a b : I) (hm : 1 ≤ 4)
    (T : CompTree A a b 4) : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx b) (pairedPow_four A a).symm)
        (fourTensorIdx A a b T) := by
  rw [pairedPowIdxEquivCompTree]
  simp only [show (2 : ℕ) % 2 = 0 by decide, ↓reduceDIte, Equiv.symm_trans_apply]
  erw [equiv_cast_symm_defeq, equiv_cast_symm_defeq]

private theorem compBasis_spec_eq {A : AnyonSystem I} {a b : I} {m : ℕ} (hm : 1 ≤ m)
    {X : AnyonCat A} (hX : pairedPow A a m = X) {f : X ⟶ TauCeti.tensorPow (simpleObj A a) m}
    (hf : (pairedPowIso A a m).hom = eqToHom hX ≫ f) (T : CompTree A a b m) (idx : X.Idx b)
    (hidx : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx b) hX.symm) idx) :
    f ≫ compBasis A a b hm T = deltaVector idx := by
  subst hX; have h := pairedPowIso_hom_comp_compBasis A a b hm T; simpa [hf, hidx] using h
private theorem compBasis_spec_repr {A : AnyonSystem I} {a b : I} {m : ℕ} (hm : 1 ≤ m)
    {X : AnyonCat A} (hX : pairedPow A a m = X) {f : X ⟶ TauCeti.tensorPow (simpleObj A a) m}
    (hf : (pairedPowIso A a m).hom = eqToHom hX ≫ f)
    (v : TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) (T : CompTree A a b m)
    (idx : X.Idx b) (hidx : (pairedPowIdxEquivCompTree A a b hm).symm T =
      Equiv.cast (congrArg (fun Z : AnyonCat A ↦ Z.Idx b) hX.symm) idx) :
    (compBasis A a b hm).repr v T = (f ≫ v).mat b (simpleIdx A b) idx := by
  subst hX; simp [compBasis_repr_apply, hf, hidx]

theorem compBasis_two_eq (A : AnyonSystem I) (a b : I) (T : CompTree A a b 2) :
    simpleObj A a ◁ (ρ_ (simpleObj A a)).inv ≫ compBasis A a b (by decide) T =
      deltaVector (twoTensorIdx A a b T) :=
  compBasis_spec_eq _ _ (pairedPowIso_two_hom A a) T _
    (pairedPowIdxEquivCompTree_symm_two A a b _ T)
theorem compBasis_two_repr (A : AnyonSystem I) (a b : I)
    (v : TauCeti.tensorPow (simpleObj A a) 2 ⟶ simpleObj A b) (T : CompTree A a b 2) :
    (compBasis A a b (by decide)).repr v T =
      (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv ≫ v).mat b
        (simpleIdx A b) (twoTensorIdx A a b T) :=
  compBasis_spec_repr _ _ (pairedPowIso_two_hom A a) v T _
    (pairedPowIdxEquivCompTree_symm_two A a b _ T)
theorem compBasis_three_eq (A : AnyonSystem I) (a b : I) (T : CompTree A a b 3) :
    ((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).hom ≫
      simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)) ≫
      compBasis A a b (by decide) T = deltaVector (threeTensorIdx A a b T) :=
  compBasis_spec_eq _ _ (pairedPowIso_three_hom A a) T _
    (pairedPowIdxEquivCompTree_symm_three A a b _ T)
theorem compBasis_three_repr (A : AnyonSystem I) (a b : I)
    (v : TauCeti.tensorPow (simpleObj A a) 3 ⟶ simpleObj A b) (T : CompTree A a b 3) :
    (compBasis A a b (by decide)).repr v T =
      (((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).hom ≫
        simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv)) ≫ v).mat b
        (simpleIdx A b) (threeTensorIdx A a b T) :=
  compBasis_spec_repr _ _ (pairedPowIso_three_hom A a) v T _
    (pairedPowIdxEquivCompTree_symm_three A a b _ T)
theorem compBasis_four_eq (A : AnyonSystem I) (a b : I) (T : CompTree A a b 4) :
    ((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).hom ≫
      simpleObj A a ◁ (simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv))) ≫
      compBasis A a b (by decide) T = deltaVector (fourTensorIdx A a b T) :=
  compBasis_spec_eq _ _ (pairedPowIso_four_hom A a) T _
    (pairedPowIdxEquivCompTree_symm_four A a b _ T)
theorem compBasis_four_repr (A : AnyonSystem I) (a b : I)
    (v : TauCeti.tensorPow (simpleObj A a) 4 ⟶ simpleObj A b) (T : CompTree A a b 4) :
    (compBasis A a b (by decide)).repr v T =
      (((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).hom ≫
        simpleObj A a ◁ (simpleObj A a ◁ (simpleObj A a ◁ (ρ_ (simpleObj A a)).inv))) ≫
        v).mat b (simpleIdx A b) (fourTensorIdx A a b T) :=
  compBasis_spec_repr _ _ (pairedPowIso_four_hom A a) v T _
    (pairedPowIdxEquivCompTree_symm_four A a b _ T)

end BasisConstruction

end

end Papers.arxiv_2212_00831
