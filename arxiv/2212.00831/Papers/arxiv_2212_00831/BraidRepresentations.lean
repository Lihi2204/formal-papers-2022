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
public import Papers.arxiv_2212_00831.ComputationalBasis

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Ring
import all Papers.arxiv_2212_00831.ComputationalBasis

/-!
# Braid Group Representations in the Computational Basis

Explicit matrix formulas for Artin generators `σ_k ∈ B_m` in `compBasis A a b hm` (`\mathcal{T}_m`),
formalizing Section 3.2 (`source/braid_repns.tex` L83--113) and the diagrammatic Appendix
(`source/braid_pf.tex` Figures 9--11) of `arXiv:2212.00831v1`.

## Main declarations

* `Papers.arxiv_2212_00831.tensorPowCrossingIso_hom_whiskerRight_tensorPowAddIso_hom`,
  `Papers.arxiv_2212_00831.whiskerLeft_tensorPowCrossingIso_hom_tensorPowAddIso_hom`:
  block-reduction identities for `tensorPowCrossingIso` along `TauCeti.tensorPowAddIso`.
* `Papers.arxiv_2212_00831.braidHomRep_peelOdd`,
  `Papers.arxiv_2212_00831.braidHomRep_peelEven`: inductive peeling of outer spectators.
* `Papers.arxiv_2212_00831.braidHomRep_sigma_two_mul`: odd-indexed generators `\eqref{odd sig}`.
* `Papers.arxiv_2212_00831.sig2B3Entry`, `Papers.arxiv_2212_00831.sig2B4Entry`,
  `Papers.arxiv_2212_00831.braidHomRep_sigma_one_b3`,
  `Papers.arxiv_2212_00831.braidHomRep_sigma_one_b4`: `\label[lem]{sig2 in b3 and b4}`.

General even-generator cases, Fibonacci `ρ^τ_3` checks, and
discrepancy counterexamples live in `Papers.arxiv_2212_00831.BraidRepresentationExamples`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

universe u v

/-! ### 1. Monoidal block-reduction lemmas for `tensorPowCrossingIso` -/

section TensorPowCrossing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

private theorem tensorPowCrossingIso_succ_val_hom (c : X ⊗ X ≅ X ⊗ X) {n : ℕ} (hn : 2 ≤ n)
    (j : Fin (n - 1)) :
    (tensorPowCrossingIso c (n := n + 1) ⟨j.1 + 1, by have := j.isLt; omega⟩).hom =
      X ◁ (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := n) j).hom := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  exact CategoryTheory.MonoidalCategory.tensorPowCrossingIso_succ_hom c j

@[reassoc]
theorem tensorPowCrossingIso_hom_eqToHom (c : X ⊗ X ≅ X ⊗ X) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (j₁ : Fin (n₁ - 1)) (j₂ : Fin (n₂ - 1)) (hj : j₁.1 = j₂.1) :
    (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := n₁) j₁).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow X) h) =
      eqToHom (congrArg (TauCeti.tensorPow X) h) ≫
        (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := n₂) j₂).hom := by
  subst h; obtain rfl : j₁ = j₂ := Fin.ext hj; simp

/-- Left-block crossing compatibility with `TauCeti.tensorPowAddIso`. -/
@[reassoc]
theorem tensorPowCrossingIso_hom_whiskerRight_tensorPowAddIso_hom (c : X ⊗ X ≅ X ⊗ X) :
    ∀ (m n : ℕ) (j : Fin (m - 1)),
      (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := m) j).hom ▷
          TauCeti.tensorPow X n ≫ (TauCeti.tensorPowAddIso X m n).hom =
        (TauCeti.tensorPowAddIso X m n).hom ≫
          (tensorPowCrossingIso c (n := n + m) ⟨j.1, by have := j.isLt; omega⟩).hom
  | 0, _, j => j.elim0
  | 1, _, j => j.elim0
  | k + 2, n, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [CategoryTheory.MonoidalCategory.tensorPowCrossingIso_zero_hom,
        show (⟨((0 : Fin (k + 1)) : ℕ), by omega⟩ : Fin (n + (k + 2) - 1)) =
          (0 : Fin ((n + k) + 1)) from rfl,
        CategoryTheory.MonoidalCategory.tensorPowCrossingIso_zero_hom (m := n + k),
        TauCeti.tensorPowAddIso_succ_hom, TauCeti.tensorPowAddIso_succ_hom]
      have hpent1 : (α_ X X (TauCeti.tensorPow X k)).hom ▷ TauCeti.tensorPow X n ≫
          (α_ X (X ⊗ TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom ≫
          X ◁ (α_ X (TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom =
          (α_ (X ⊗ X) (TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom ≫
            (α_ X X (TauCeti.tensorPow X k ⊗ TauCeti.tensorPow X n)).hom := by monoidal
      have hpent2 : (α_ X X (TauCeti.tensorPow X k)).inv ▷ TauCeti.tensorPow X n ≫
          (α_ (X ⊗ X) (TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom =
          (α_ X (X ⊗ TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom ≫
            X ◁ (α_ X (TauCeti.tensorPow X k) (TauCeti.tensorPow X n)).hom ≫
            (α_ X X (TauCeti.tensorPow X k ⊗ TauCeti.tensorPow X n)).inv := by monoidal
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [reassoc_of% hpent1, associator_naturality_left_assoc c.hom,
        ← associator_naturality_right, reassoc_of% hpent2,
        ← whisker_exchange_assoc c.hom (TauCeti.tensorPowAddIso X k n).hom,
        ← associator_inv_naturality_right_assoc]
    · have hk1 : 2 ≤ n + (k + 1) := by have := j'.isLt; omega
      have hidx : (⟨(j'.succ : ℕ), by simp only [Fin.val_succ]; have := j'.isLt; omega⟩ :
          Fin (n + (k + 2) - 1)) = ⟨j'.1 + 1, by have := j'.isLt; omega⟩ := Fin.ext (by simp)
      rw [CategoryTheory.MonoidalCategory.tensorPowCrossingIso_succ_hom, hidx,
        tensorPowCrossingIso_succ_val_hom c hk1 ⟨j'.1, by have := j'.isLt; omega⟩,
        TauCeti.tensorPowAddIso_succ_hom]
      have hassoc : (X ◁ (tensorPowCrossingIso c (n := k + 1) j').hom) ▷
            TauCeti.tensorPow X n ≫
          (α_ X (TauCeti.tensorPow X (k + 1)) (TauCeti.tensorPow X n)).hom =
          (α_ X (TauCeti.tensorPow X (k + 1)) (TauCeti.tensorPow X n)).hom ≫
            X ◁ ((CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := k + 1) j').hom ▷
              TauCeti.tensorPow X n) := by monoidal
      rw [reassoc_of% hassoc, ← MonoidalCategory.whiskerLeft_comp,
        tensorPowCrossingIso_hom_whiskerRight_tensorPowAddIso_hom c (k + 1) n j',
        MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Right-block crossing compatibility with `TauCeti.tensorPowAddIso`. -/
@[reassoc]
theorem whiskerLeft_tensorPowCrossingIso_hom_tensorPowAddIso_hom (c : X ⊗ X ≅ X ⊗ X) :
    ∀ (m n : ℕ) (k : Fin (n - 1)),
      TauCeti.tensorPow X m ◁
          (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := n) k).hom ≫
          (TauCeti.tensorPowAddIso X m n).hom =
        (TauCeti.tensorPowAddIso X m n).hom ≫
          (tensorPowCrossingIso c (n := n + m) ⟨m + k.1, by have := k.isLt; omega⟩).hom
  | 0, n, k => by
    rw [TauCeti.tensorPowAddIso_zero,
      show (⟨0 + k.1, by have := k.isLt; omega⟩ : Fin (n + 0 - 1)) = k from
        Fin.ext (Nat.zero_add k.1)]
    exact leftUnitor_naturality
      (CategoryTheory.MonoidalCategory.tensorPowCrossingIso c (n := n) k).hom
  | m + 1, n, k => by
    have hidx : (⟨m + 1 + k.1, by have := k.isLt; omega⟩ : Fin (n + (m + 1) - 1)) =
        ⟨(m + k.1) + 1, by have := k.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [TauCeti.tensorPowAddIso_succ_hom, hidx,
      tensorPowCrossingIso_succ_val_hom c (n := n + m) (by have := k.isLt; omega)
        ⟨m + k.1, by have := k.isLt; omega⟩]
    have hassoc : TauCeti.tensorPow X (m + 1) ◁ (tensorPowCrossingIso c (n := n) k).hom ≫
        (α_ X (TauCeti.tensorPow X m) (TauCeti.tensorPow X n)).hom =
        (α_ X (TauCeti.tensorPow X m) (TauCeti.tensorPow X n)).hom ≫
          X ◁ (TauCeti.tensorPow X m ◁ (tensorPowCrossingIso c (n := n) k).hom) := by
      monoidal
    rw [reassoc_of% hassoc, ← MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_tensorPowCrossingIso_hom_tensorPowAddIso_hom c m n k,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Right-strand inclusion compatibility along `TauCeti.tensorPowSuccIso`. -/
@[reassoc]
theorem tensorPowCrossingIso_hom_whiskerRight_tensorPowSuccIso_hom (c : X ⊗ X ≅ X ⊗ X)
    (n : ℕ) (j : Fin (n - 1)) :
    (tensorPowCrossingIso c (n := n) j).hom ▷ X ≫ (TauCeti.tensorPowSuccIso X n).hom =
      (TauCeti.tensorPowSuccIso X n).hom ≫
        (tensorPowCrossingIso c (n := n + 1) ⟨j.1, by have := j.isLt; omega⟩).hom := by
  rw [TauCeti.tensorPowSuccIso_hom]
  have hw := (whisker_exchange (tensorPowCrossingIso c (n := n) j).hom (ρ_ X).inv).symm
  rw [reassoc_of% hw, tensorPowCrossingIso_hom_whiskerRight_tensorPowAddIso_hom_assoc c n 1 j,
    tensorPowCrossingIso_hom_eqToHom c (Nat.add_comm 1 n) ⟨j.1, by have := j.isLt; omega⟩
      ⟨j.1, by have := j.isLt; omega⟩ rfl, Category.assoc, Category.assoc]

@[reassoc]
private theorem conjugated_rightUnitor_crossing (c : X ⊗ X ≅ X ⊗ X) :
    X ◁ (ρ_ X).inv ≫ (tensorPowCrossingIso c (n := 2) 0).hom ≫ X ◁ (ρ_ X).hom =
      c.hom := by
  rw [CategoryTheory.MonoidalCategory.tensorPowCrossingIso_zero_hom]
  change X ◁ (ρ_ X).inv ≫
      ((α_ X X (𝟙_ C)).inv ≫ c.hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom) ≫ X ◁ (ρ_ X).hom = c.hom
  have hr1 : X ◁ (ρ_ X).inv ≫ (α_ X X (𝟙_ C)).inv = (ρ_ (X ⊗ X)).inv := by monoidal
  have hr2 : (α_ X X (𝟙_ C)).hom ≫ X ◁ (ρ_ X).hom = (ρ_ (X ⊗ X)).hom := by monoidal
  simp only [Category.assoc]
  rw [reassoc_of% hr1, hr2, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end TensorPowCrossing

/-! ### 2. Conjugated crossings, `CompTree` projections, and peeling lemmas -/

section Peeling

variable {I : Type u} [Fintype I] [DecidableEq I]

private theorem tensorHom_comp_tensorHom_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ W : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂)
    (h : Z₁ ⊗ Z₂ ⟶ W) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) ≫ h = ((f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂)) ≫ h := by
  rw [← Category.assoc, tensorHom_comp_tensorHom]

private theorem lt_of_lt_spineLen_two_mul {r j : ℕ} (hj : j < spineLen (2 * r)) :
    2 ≤ r ∧ j < r - 2 := by
  by_cases hr2 : 2 ≤ r
  · exact ⟨hr2, by rwa [spineLen_two_mul hr2] at hj⟩
  · simp [spineLen_def, show 2 * r ≤ 2 by omega] at hj

private theorem lt_spineLen_of_lt {r m j : ℕ} (hm : 2 * r ≤ m) (hj : j < r - 1)
    (hgt : 2 * r < m ∨ j < r - 2) : j < spineLen m := by
  simp only [spineLen_def]; split_ifs <;> omega

@[simp] theorem compTreeEvenStepEquiv_apply_snd_t (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * (r + 1))) (k : Fin (2 * r / 2)) :
    (compTreeEvenStepEquiv A a b hr c).2.t k = c.t ⟨k.1, by have := k.isLt; omega⟩ := (rfl)
@[simp] theorem compTreeEvenStepEquiv_apply_snd_spine (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * (r + 1))) (j : Fin (spineLen (2 * r))) :
    (compTreeEvenStepEquiv A a b hr c).2.spine j = c.spine ⟨j.1, by
      obtain ⟨_, hj⟩ := lt_of_lt_spineLen_two_mul j.isLt
      exact lt_spineLen_of_lt (r := r + 1) (by omega) (by omega) (Or.inr (by omega))⟩ := (rfl)
@[simp] theorem compTreeOddEquivEven_apply_snd_t (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * r + 1)) (k : Fin (2 * r / 2)) :
    (compTreeOddEquivEven A a b hr c).2.t k = c.t ⟨k.1, by have := k.isLt; omega⟩ := (rfl)
@[simp] theorem compTreeOddEquivEven_apply_snd_spine (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * r + 1)) (j : Fin (spineLen (2 * r))) :
    (compTreeOddEquivEven A a b hr c).2.spine j = c.spine ⟨j.1, by
      obtain ⟨_, hj⟩ := lt_of_lt_spineLen_two_mul j.isLt
      exact lt_spineLen_of_lt (r := r) (by omega) (by omega) (Or.inl (by omega))⟩ := (rfl)

theorem compTreeEvenStepEquiv_apply_snd_spineVal (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * (r + 1))) {k : ℕ} (hk : k < r) :
    (compTreeEvenStepEquiv A a b hr c).2.spineVal k = c.spineVal k := by
  rcases k with _ | k'
  · rw [CompTree.spineVal_zero _ (by omega), CompTree.spineVal_zero _ (by omega)]; rfl
  · rcases eq_or_lt_of_le (by omega : k' + 1 ≤ r - 1) with hkr | hkr
    · rw [hkr, (compTreeEvenStepEquiv A a b hr c).2.spineVal_even_root hr]; rfl
    · rw [CompTree.spineVal_succ_of_lt _ (by rw [spineLen_two_mul (by omega)]; omega),
        CompTree.spineVal_succ_of_lt _ (by rw [spineLen_two_mul (by omega)]; omega)]; rfl
theorem compTreeOddEquivEven_apply_snd_spineVal (A : AnyonSystem I) (a b : I) {r : ℕ}
    (hr : 1 ≤ r) (c : CompTree A a b (2 * r + 1)) {k : ℕ} (hk : k < r) :
    (compTreeOddEquivEven A a b hr c).2.spineVal k = c.spineVal k := by
  rcases k with _ | k'
  · rw [CompTree.spineVal_zero _ (by omega), CompTree.spineVal_zero _ (by omega)]; rfl
  · rcases eq_or_lt_of_le (by omega : k' + 1 ≤ r - 1) with hkr | hkr
    · rw [hkr, (compTreeOddEquivEven A a b hr c).2.spineVal_even_root hr]; rfl
    · rw [CompTree.spineVal_succ_of_lt _ (by rw [spineLen_two_mul (by omega)]; omega),
        CompTree.spineVal_succ_of_lt _ (by rw [spineLen_two_mul_add_one hr]; omega)]; rfl

/-- Crossing generator `σ_j` conjugated into `pairedPowEven A a r`. -/
def pairedCrossingEven (A : AnyonSystem I) (a : I) (r : ℕ) (j : Fin (2 * r - 1)) :
    pairedPowEven A a r ⟶ pairedPowEven A a r :=
  (pairedPowEvenIso A a r).hom ≫
    (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a)) (n := 2 * r) j).hom ≫
    (pairedPowEvenIso A a r).inv
theorem pairedCrossingEven_def (A : AnyonSystem I) (a : I) (r : ℕ) (j : Fin (2 * r - 1)) :
    pairedCrossingEven A a r j =
      (pairedPowEvenIso A a r).hom ≫
        (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a)) (n := 2 * r) j).hom ≫
        (pairedPowEvenIso A a r).inv := (rfl)

/-- Crossing generator `σ_j` conjugated into `pairedPow A a m`. -/
def pairedCrossing (A : AnyonSystem I) (a : I) (m : ℕ) (j : Fin (m - 1)) :
    pairedPow A a m ⟶ pairedPow A a m :=
  (pairedPowIso A a m).hom ≫
    (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a)) (n := m) j).hom ≫
    (pairedPowIso A a m).inv
theorem pairedCrossing_def (A : AnyonSystem I) (a : I) (m : ℕ) (j : Fin (m - 1)) :
    pairedCrossing A a m j = (pairedPowIso A a m).hom ≫
      (tensorPowCrossingIso (β_ (simpleObj A a) (simpleObj A a)) (n := m) j).hom ≫
      (pairedPowIso A a m).inv := (rfl)

theorem braidHomRep_sigma_eq_pairedCrossing (A : AnyonSystem I) (a b : I) {m : ℕ}
    (hm : 1 ≤ m) (j : Fin (m - 1)) (T₀ T : CompTree A a b m) :
    (compBasis A a b hm).repr
        (braidHomRep A a b m (TauCeti.BraidGroup.sigma j) (compBasis A a b hm T₀)) T =
      (pairedCrossing A a m j).mat b
        ((pairedPowIdxEquivCompTree A a b hm).symm T₀)
        ((pairedPowIdxEquivCompTree A a b hm).symm T) := by
  rw [braidHomRep_sigma_apply, compBasis_repr_comp_apply]; rfl

theorem pairedCrossing_two_mul (A : AnyonSystem I) (a : I) (r : ℕ) (j : Fin (2 * r - 1)) :
    pairedCrossing A a (2 * r) j =
      eqToHom (pairedPow_two_mul A a r) ≫ pairedCrossingEven A a r j ≫
        eqToHom (pairedPow_two_mul A a r).symm := by
  simp only [pairedCrossing, pairedCrossingEven, pairedPowIso_two_mul_hom,
    pairedPowIso_two_mul_inv, Category.assoc]

private theorem pairedCrossing_two_mul_add_one_lt (A : AnyonSystem I) (a : I) {r : ℕ}
    (hr : 1 ≤ r) {k : ℕ} (hk : k < 2 * r - 1) :
    pairedCrossing A a (2 * r + 1) ⟨k, by omega⟩ =
      eqToHom (pairedPow_two_mul_add_one A a hr) ≫
        pairedCrossingEven A a r ⟨k, hk⟩ ▷ simpleObj A a ≫
        eqToHom (pairedPow_two_mul_add_one A a hr).symm := by
  simp only [pairedCrossing, pairedCrossingEven, pairedPowIso_two_mul_add_one_hom A a hr,
    pairedPowIso_two_mul_add_one_inv A a hr, Category.assoc]
  have h1 := (tensorPowCrossingIso_hom_whiskerRight_tensorPowSuccIso_hom
    (β_ (simpleObj A a) (simpleObj A a)) (2 * r) ⟨k, hk⟩).symm
  rw [reassoc_of% h1, Iso.hom_inv_id_assoc, ← Category.assoc (_ ▷ _), ← comp_whiskerRight,
    ← Category.assoc (_ ▷ _), ← comp_whiskerRight, Category.assoc]

private theorem pairedCrossingEven_one (A : AnyonSystem I) (a : I) :
    pairedCrossingEven A a 1 0 =
      eqToHom (pairedPowEven_one A a) ≫ (β_ (simpleObj A a) (simpleObj A a)).hom ≫
        eqToHom (pairedPowEven_one A a).symm := by
  simp only [pairedCrossingEven, pairedPowEvenIso_one_hom, pairedPowEvenIso_one_inv,
    Category.assoc, conjugated_rightUnitor_crossing_assoc]

private theorem pairedCrossingEven_add_two_lt (A : AnyonSystem I) (a : I) (r : ℕ)
    {k : ℕ} (hk : k < 2 * (r + 1) - 1) :
    pairedCrossingEven A a (r + 2) ⟨k, by omega⟩ =
      eqToHom (pairedPowEven_add_two A a r) ≫
        pairedCrossingEven A a (r + 1) ⟨k, hk⟩ ▷ (simpleObj A a ⊗ simpleObj A a) ≫
        eqToHom (pairedPowEven_add_two A a r).symm := by
  simp only [pairedCrossingEven, pairedPowEvenIso_add_two_hom, pairedPowEvenIso_add_two_inv,
    Category.assoc]
  rw [tensorPowCrossingIso_hom_eqToHom_assoc (β_ (simpleObj A a) (simpleObj A a))
      (show 2 * (r + 2) = 2 + 2 * (r + 1) by omega) ⟨k, by omega⟩ ⟨k, by omega⟩ rfl,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← tensorPowCrossingIso_hom_whiskerRight_tensorPowAddIso_hom_assoc
      (β_ (simpleObj A a) (simpleObj A a)) (2 * (r + 1)) 2 ⟨k, hk⟩,
    Iso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    whiskerLeft_id, tensorHom_id]
  simp only [comp_whiskerRight, Category.assoc]

private theorem pairedCrossingEven_add_two_last (A : AnyonSystem I) (a : I) (r : ℕ) :
    pairedCrossingEven A a (r + 2) ⟨2 * (r + 1), by omega⟩ =
      eqToHom (pairedPowEven_add_two A a r) ≫
        pairedPowEven A a (r + 1) ◁ (β_ (simpleObj A a) (simpleObj A a)).hom ≫
        eqToHom (pairedPowEven_add_two A a r).symm := by
  simp only [pairedCrossingEven, pairedPowEvenIso_add_two_hom, pairedPowEvenIso_add_two_inv,
    Category.assoc]
  have hblk := (whiskerLeft_tensorPowCrossingIso_hom_tensorPowAddIso_hom
    (β_ (simpleObj A a) (simpleObj A a)) (2 * (r + 1)) 2 (0 : Fin 1)).symm
  rw [tensorPowCrossingIso_hom_eqToHom_assoc (β_ (simpleObj A a) (simpleObj A a))
      (show 2 * (r + 2) = 2 + 2 * (r + 1) by omega) ⟨2 * (r + 1), by omega⟩
      ⟨2 * (r + 1) + ((0 : Fin 1) : ℕ), by omega⟩ rfl,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, reassoc_of% hblk, Iso.hom_inv_id_assoc,
    ← id_tensorHom (X := TauCeti.tensorPow (simpleObj A a) (2 * (r + 1))),
    tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id, Category.assoc, conjugated_rightUnitor_crossing, id_tensorHom]

theorem cast_pairedPowEvenIdx {A : AnyonSystem I} {a l₁ l₂ : I} {r : ℕ} (hr : 1 ≤ r)
    (h : l₁ = l₂) (T : CompTree A a l₁ (2 * r)) :
    h ▸ (pairedPowEvenIdxEquivCompTree A a l₁ hr).symm T =
      (pairedPowEvenIdxEquivCompTree A a l₂ hr).symm (h ▸ T) := by
  subst h; rfl

private theorem twoSimple_cast_idx {A : AnyonSystem I} {a t₁ t₂ : I} (h : t₁ = t₂)
    (h1 : A.AdmissibleTriple a a t₁) (h2 : A.AdmissibleTriple a a t₂) :
    h ▸ (⟨a, a, h1, simpleIdx A a, simpleIdx A a⟩ :
      (simpleObj A a ⊗ simpleObj A a).Idx t₁) =
      ⟨a, a, h2, simpleIdx A a, simpleIdx A a⟩ := by
  subst h; rfl

/-- Peeling a left-prefix generator along `compTreeOddEquivEven` (`2 * r + 1 → 2 * r`). -/
theorem braidHomRep_peelOdd (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r)
    {k : ℕ} (hk : k < 2 * r - 1) (T₀ T : CompTree A a b (2 * r + 1)) :
    (compBasis A a b (by omega)).repr
        (braidHomRep A a b (2 * r + 1) (TauCeti.BraidGroup.sigma ⟨k, by omega⟩)
          (compBasis A a b (by omega) T₀)) T =
      let s₀ := compTreeOddEquivEven A a b hr T₀
      let s := compTreeOddEquivEven A a b hr T
      if hℓ : s.1.1 = s₀.1.1 then
        (compBasis A a s₀.1.1 (by omega)).repr
          (braidHomRep A a s₀.1.1 (2 * r) (TauCeti.BraidGroup.sigma ⟨k, hk⟩)
            (compBasis A a s₀.1.1 (by omega) s₀.2))
          (hℓ ▸ s.2)
      else 0 := by
  set s₀ := compTreeOddEquivEven A a b hr T₀
  set s := compTreeOddEquivEven A a b hr T
  rw [braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul_add_one_lt A a hr hk,
    pairedPowIdxEquivCompTree_symm_two_mul_add_one A a b hr,
    pairedPowIdxEquivCompTree_symm_two_mul_add_one A a b hr, eqToHom_conj_mat,
    whiskerRight_eq_anyonTensorHom, anyonTensorHom_mat_apply]
  dsimp only
  by_cases hℓ : s.1.1 = s₀.1.1
  · rw [dite_eq_left_of_eq_true (eq_true hℓ), dite_eq_left_of_eq_true (eq_true hℓ),
      dite_eq_left_of_eq_true (eq_true rfl), id_mat, Matrix.one_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, braidHomRep_sigma_eq_pairedCrossing,
      pairedCrossing_two_mul, pairedPowIdxEquivCompTree_symm_two_mul A a _ hr,
      pairedPowIdxEquivCompTree_symm_two_mul A a _ hr, eqToHom_conj_mat,
      cast_pairedPowEvenIdx hr hℓ]
  · rw [dite_eq_right_of_eq_false (eq_false hℓ), dite_eq_right_of_eq_false (eq_false hℓ)]

/-- Peeling a left-prefix generator along `compTreeEvenStepEquiv` (`2 * (r + 1) → 2 * r`). -/
theorem braidHomRep_peelEven (A : AnyonSystem I) (a b : I) {r : ℕ} (hr : 1 ≤ r)
    {k : ℕ} (hk : k < 2 * r - 1) (T₀ T : CompTree A a b (2 * (r + 1))) :
    (compBasis A a b (by omega)).repr
        (braidHomRep A a b (2 * (r + 1)) (TauCeti.BraidGroup.sigma ⟨k, by omega⟩)
          (compBasis A a b (by omega) T₀)) T =
      let s₀ := compTreeEvenStepEquiv A a b hr T₀
      let s := compTreeEvenStepEquiv A a b hr T
      if hℓ : s.1.1 = s₀.1.1 then
        (compBasis A a s₀.1.1.1 (by omega)).repr
          (braidHomRep A a s₀.1.1.1 (2 * r) (TauCeti.BraidGroup.sigma ⟨k, hk⟩)
            (compBasis A a s₀.1.1.1 (by omega) s₀.2))
          ((congrArg Prod.fst hℓ) ▸ s.2)
      else 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', r = k' + 1 := ⟨r - 1, by omega⟩
  set s₀ := compTreeEvenStepEquiv A a b hr T₀
  set s := compTreeEvenStepEquiv A a b hr T
  rw [braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul,
    pairedPowIdxEquivCompTree_symm_two_mul A a b (by omega),
    pairedPowIdxEquivCompTree_symm_two_mul A a b (by omega), eqToHom_conj_mat,
    pairedCrossingEven_add_two_lt A a k' hk,
    pairedPowEvenIdxEquivCompTree_symm_add_two, pairedPowEvenIdxEquivCompTree_symm_add_two,
    eqToHom_conj_mat, whiskerRight_eq_anyonTensorHom, anyonTensorHom_mat_apply]
  dsimp only
  by_cases hℓ : s.1.1 = s₀.1.1
  · have hl : s.1.1.1 = s₀.1.1.1 := congrArg Prod.fst hℓ
    have ht : s.1.1.2 = s₀.1.1.2 := congrArg Prod.snd hℓ
    rw [dite_eq_left_of_eq_true (eq_true hℓ), dite_eq_left_of_eq_true (eq_true hl),
      dite_eq_left_of_eq_true (eq_true ht), id_mat, Matrix.one_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (twoSimple_cast_idx ht s.1.2.2 s₀.1.2.2).symm h),
      mul_one, braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul,
      pairedPowIdxEquivCompTree_symm_two_mul A a _ (by omega),
      pairedPowIdxEquivCompTree_symm_two_mul A a _ (by omega), eqToHom_conj_mat,
      cast_pairedPowEvenIdx (by omega) hl]
  · rw [dite_eq_right_of_eq_false (eq_false hℓ)]
    split_ifs with hl ht <;> [exact absurd (Prod.ext hl ht) hℓ; rfl; rfl]

end Peeling

/-! ### 3. Odd-numbered Artin generators `\eqref{odd sig}` -/

section OddGenerators

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem CompTree.heq_eq_iff {A : AnyonSystem I} {a l₁ l₂ : I} {m : ℕ}
    (h : l₁ = l₂) (T₁ : CompTree A a l₁ m) (T₂ : CompTree A a l₂ m) :
    h ▸ T₁ = T₂ ↔ HEq T₁ T₂ := by subst h; simp

private theorem braidHomRep_sigma_two_mul_even (A : AnyonSystem I) (a : I) :
    ∀ {r : ℕ} (hr : 1 ≤ r) (b : I) (j : Fin r) (T₀ T : CompTree A a b (2 * r)),
      (compBasis A a b (by omega)).repr
          (braidHomRep A a b (2 * r)
            (TauCeti.BraidGroup.sigma ⟨2 * j.1, by have := j.isLt; omega⟩)
            (compBasis A a b (by omega) T₀)) T =
        if T = T₀ then A.rSym a a (T₀.t ⟨j.1, by have := j.isLt; omega⟩) else 0
  | 0, hr, _, _, _, _ => absurd hr (by decide)
  | 1, _, b, j, T₀, T => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    rw [show (⟨2 * (0 : Fin 1).1, by decide⟩ : Fin (2 * 1 - 1)) = 0 from Fin.ext rfl,
      braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul,
      pairedPowIdxEquivCompTree_symm_two_mul A a b (by decide),
      pairedPowIdxEquivCompTree_symm_two_mul A a b (by decide), eqToHom_conj_mat,
      pairedCrossingEven_one, pairedPowEvenIdxEquivCompTree_symm_one,
      pairedPowEvenIdxEquivCompTree_symm_one, eqToHom_conj_mat, braiding_simpleObj_mat_apply]
    have hsub : T = T₀ := by
      ext k
      · fin_cases k; exact (T.two_eq rfl).trans (T₀.two_eq rfl).symm
      · have := k.isLt; simp at this
    have ht0 : T₀.t ⟨0, by decide⟩ = b := (T₀.t_congr rfl).trans (T₀.two_eq rfl)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub h)]
    exact congrArg (A.rSym a a) (ht0.symm.trans (T₀.t_congr rfl))
  | k + 2, _, b, j, T₀, T => by
    by_cases hj : j.1 < k + 1
    · rw [braidHomRep_peelEven A a b (r := k + 1) (by omega) (k := 2 * j.1) (by omega) T₀ T]
      dsimp only
      by_cases hℓ : (compTreeEvenStepEquiv A a b (by omega) T).1.1 =
          (compTreeEvenStepEquiv A a b (by omega) T₀).1.1
      · simp only [hℓ, ↓reduceDIte]
        rw [braidHomRep_sigma_two_mul_even A a (by omega) _ ⟨j.1, hj⟩]
        have heq_iff : ((congrArg Prod.fst hℓ) ▸
            (compTreeEvenStepEquiv A a b (by omega) T).2 =
            (compTreeEvenStepEquiv A a b (by omega) T₀).2) ↔ T = T₀ := by
          rw [CompTree.heq_eq_iff]
          exact ⟨fun h2 ↦ (compTreeEvenStepEquiv A a b (by omega)).injective
            (Sigma.ext (Subtype.ext hℓ) h2), fun hT ↦ by subst hT; rfl⟩
        simp [heq_iff, show (compTreeEvenStepEquiv A a b (by omega) T₀).2.t ⟨j.1, by omega⟩ =
          T₀.t ⟨j.1, by have := j.isLt; omega⟩ from rfl]
      · rw [dite_eq_right_of_eq_false (eq_false hℓ)]
        exact (ite_eq_right_iff.mpr fun hT ↦ absurd (by subst hT; rfl) hℓ).symm
    · have hj_eq : j.1 = k + 1 := by have := j.isLt; omega
      set s₀ := compTreeEvenStepEquiv A a b (by omega : 1 ≤ k + 1) T₀
      set s := compTreeEvenStepEquiv A a b (by omega : 1 ≤ k + 1) T
      rw [show (⟨2 * j.1, by have := j.isLt; omega⟩ : Fin (2 * (k + 2) - 1)) =
          ⟨2 * (k + 1), by omega⟩ from Fin.ext (by simp [hj_eq]),
        braidHomRep_sigma_eq_pairedCrossing, pairedCrossing_two_mul,
        pairedPowIdxEquivCompTree_symm_two_mul A a b (by omega),
        pairedPowIdxEquivCompTree_symm_two_mul A a b (by omega), eqToHom_conj_mat,
        pairedCrossingEven_add_two_last,
        pairedPowEvenIdxEquivCompTree_symm_add_two, pairedPowEvenIdxEquivCompTree_symm_add_two,
        eqToHom_conj_mat, whiskerLeft_eq_anyonTensorHom, anyonTensorHom_mat_apply]
      by_cases hl : s.1.1.1 = s₀.1.1.1
      · by_cases ht : s.1.1.2 = s₀.1.1.2
        · rw [dite_eq_left_of_eq_true (eq_true hl), dite_eq_left_of_eq_true (eq_true ht), id_mat,
            Matrix.one_apply, braiding_simpleObj_mat_apply]
          have hsub : (pairedPowEvenIdxEquivCompTree A a s₀.1.1.1 (by omega)).symm s₀.2 =
              hl ▸ (pairedPowEvenIdxEquivCompTree A a s.1.1.1 (by omega)).symm s.2 ↔ T = T₀ := by
            rw [eq_comm, cast_pairedPowEvenIdx (by omega) hl, (Equiv.symm _).apply_eq_iff_eq,
              CompTree.heq_eq_iff]
            exact ⟨fun h2 ↦ (compTreeEvenStepEquiv A a b (by omega)).injective
              (Sigma.ext (Subtype.ext (Prod.ext hl ht)) h2), fun hT ↦ by subst hT; rfl⟩
          rw [if_congr hsub rfl rfl]
          split_ifs with hT
          · rw [one_mul]; exact congrArg (A.rSym a a) (T₀.t_congr (by omega))
          · exact zero_mul _
        · rw [dite_eq_left_of_eq_true (eq_true hl), dite_eq_right_of_eq_false (eq_false ht)]
          exact (ite_eq_right_iff.mpr fun hT ↦ absurd (by subst hT; rfl) ht).symm
      · rw [dite_eq_right_of_eq_false (eq_false hl)]
        exact (ite_eq_right_iff.mpr fun hT ↦ absurd (by subst hT; rfl) hl).symm

/-- Diagonal formula `\eqref{odd sig}` for odd-numbered generators `σ_{2j-1}`
(`sigma ⟨2 * j.1, _⟩`) in `compBasis`. -/
theorem braidHomRep_sigma_two_mul (A : AnyonSystem I) (a b : I) {m : ℕ} (hm : 2 ≤ m)
    (j : Fin (m / 2)) (T₀ T : CompTree A a b m) :
    (compBasis A a b (by omega)).repr
        (braidHomRep A a b m (TauCeti.BraidGroup.sigma ⟨2 * j.1, by have := j.isLt; omega⟩)
          (compBasis A a b (by omega) T₀)) T =
      if T = T₀ then A.rSym a a (T₀.t j) else 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hj : j.1 < r := by have := j.isLt; omega
    simpa [T₀.t_congr (hi := by omega) (hj := j.isLt) rfl] using
      braidHomRep_sigma_two_mul_even A a (by omega) b ⟨j.1, hj⟩ T₀ T
  · have hr : 1 ≤ r := by omega
    have hj : j.1 < r := by have := j.isLt; omega
    rw [braidHomRep_peelOdd A a b hr (k := 2 * j.1) (by omega) T₀ T]; dsimp only
    by_cases hℓ : (compTreeOddEquivEven A a b hr T).1.1 =
        (compTreeOddEquivEven A a b hr T₀).1.1
    · simp only [hℓ, ↓reduceDIte]
      rw [braidHomRep_sigma_two_mul_even A a hr _ ⟨j.1, hj⟩]
      have heq_iff : (hℓ ▸ (compTreeOddEquivEven A a b hr T).2 =
          (compTreeOddEquivEven A a b hr T₀).2) ↔ T = T₀ := by
        rw [CompTree.heq_eq_iff]
        exact ⟨fun h2 ↦ (compTreeOddEquivEven A a b hr).injective
          (Sigma.ext (Subtype.ext hℓ) h2), fun hT ↦ by subst hT; rfl⟩
      simp [heq_iff, (compTreeOddEquivEven_apply_snd_t A a b hr T₀ ⟨j.1, by omega⟩).trans
        (T₀.t_congr rfl)]
    · rw [dite_eq_right_of_eq_false (eq_false hℓ)]
      exact (ite_eq_right_iff.mpr fun hT ↦ absurd (by subst hT; rfl) hℓ).symm

end OddGenerators

/-! ### 4. Conjugation kernels and `σ₂` in `B₃` and `B₄` (`\label[lem]{sig2 in b3 and b4}`) -/

section BaseEvenGenerators

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem conj_associator_whiskerLeft_mat {A : AnyonSystem I} {L Y Z : AnyonCat A}
    (φ : Y ⊗ Z ⟶ Y ⊗ Z) (b : I) (p₀ p : ((L ⊗ Y) ⊗ Z).Idx b) (M : I → ℂ)
    (hM : ∀ (c : I) (h1 : A.AdmissibleTriple p₀.x.right p₀.right c)
      (h2 : A.AdmissibleTriple p.x.right p.right c),
      φ.mat c ⟨p₀.x.right, p₀.right, h1, p₀.x.y, p₀.y⟩
        ⟨p.x.right, p.right, h2, p.x.y, p.y⟩ = M c) :
    ((α_ L Y Z).hom ≫ L ◁ φ ≫ (α_ L Y Z).inv).mat b p₀ p =
      if hL : p.x.left = p₀.x.left then
        if hL ▸ p.x.x = p₀.x.x then
          ∑ c : I, A.F p₀.x.left p₀.x.right p₀.right b p₀.left c * M c *
            A.fInv p₀.x.left p.x.right p.right b c p.left
        else 0
      else 0 := by
  rcases p₀ with ⟨e₀, z₀, he₀z₀b, ⟨ℓ₀, y₀, hℓ₀y₀e₀, xL₀, xY₀⟩, xZ₀⟩
  rcases p with ⟨e, z, hezb, ⟨ℓ, y, hℓye, xL, xY⟩, xZ⟩
  simp only [comp_mat, associator_hom_eq, associator_inv_eq, whiskerLeft_eq_anyonTensorHom]
  rw [mul_anyonAssociatorHom_apply _ _ hℓye hezb xL xY xZ]
  by_cases hL : ℓ = ℓ₀
  · subst hL
    by_cases hxL : xL = xL₀
    · subst hxL; simp only [↓reduceDIte, ↓reduceIte]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : A.AdmissibleTriple y z c ∧ A.AdmissibleTriple ℓ c b
      · rw [dite_eq_left_of_eq_true (eq_true hc),
          mul_whiskerLeft_id_apply _ φ _ hc.2 xL ⟨y, z, hc.1, xY, xZ⟩]
        by_cases hyz₀ : A.AdmissibleTriple y₀ z₀ c
        · rw [Finset.sum_eq_single ⟨y₀, z₀, hyz₀, xY₀, xZ₀⟩]
          · simp [anyonAssociatorInv_mat_apply, hM c hyz₀ hc.1]
          · intro ⟨y', z', hyz', xY', xZ'⟩ _ hq
            by_cases hy' : y' = y₀
            · subst hy'; by_cases hz' : z' = z₀
              · subst hz'; by_cases hxy : xY' = xY₀ ∧ xZ' = xZ₀
                · rcases hxy with ⟨rfl, rfl⟩; exact absurd rfl hq
                · simp [anyonAssociatorInv_mat_apply, hxy]
              · simp [anyonAssociatorInv_mat_apply, hz']
            · simp [anyonAssociatorInv_mat_apply, hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun ⟨y', z', hyz', _, _⟩ _ ↦ by
            by_cases hy' : y' = y₀
            · subst hy'; by_cases hz' : z' = z₀
              · subst hz'; exact absurd hyz' hyz₀
              · simp [anyonAssociatorInv_mat_apply, hz']
            · simp [anyonAssociatorInv_mat_apply, hy'],
            show A.F ℓ y₀ z₀ b e₀ c = 0 from A.sixJ.admissible_zero _ _ _ _ _ _ fun hs ↦
              hyz₀ (admissibleSextuple_iff.mp hs).2.2.1, zero_mul, zero_mul, zero_mul]
      · rw [dite_eq_right_of_eq_false (eq_false hc),
          show A.fInv ℓ y z b c e = 0 from A.sixJ.fInv_admissible_zero _ _ _ _ _ _ fun hs ↦
            hc ⟨(admissibleSextuple_iff.mp hs).2.2.1, (admissibleSextuple_iff.mp hs).2.2.2⟩,
          mul_zero]
    · simp only [hxL, ↓reduceDIte, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ ↦ by
        split_ifs with hc
        · rw [mul_whiskerLeft_id_apply _ φ _ hc.2 xL ⟨y, z, hc.1, xY, xZ⟩]
          exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by
            simp [anyonAssociatorInv_mat_apply, hxL]) _
        · rfl
  · simp only [hL, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by
      split_ifs with hc
      · rw [mul_whiskerLeft_id_apply _ φ _ hc.2 xL ⟨y, z, hc.1, xY, xZ⟩]
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonAssociatorInv_mat_apply, hL]) _
      · rfl

theorem conj_associator_whiskerRight_mat {A : AnyonSystem I} {X Y Z : AnyonCat A}
    (φ : X ⊗ Y ⟶ X ⊗ Y) (c : I) (q₀ q : (X ⊗ (Y ⊗ Z)).Idx c) (M : I → ℂ)
    (hM : ∀ (d : I) (h1 : A.AdmissibleTriple q₀.left q₀.y.left d)
      (h2 : A.AdmissibleTriple q.left q.y.left d),
      φ.mat d ⟨q₀.left, q₀.y.left, h1, q₀.x, q₀.y.x⟩
        ⟨q.left, q.y.left, h2, q.x, q.y.x⟩ = M d) :
    ((α_ X Y Z).inv ≫ φ ▷ Z ≫ (α_ X Y Z).hom).mat c q₀ q =
      if hZ : q.y.right = q₀.y.right then
        if hZ ▸ q.y.y = q₀.y.y then
          ∑ d : I, A.fInv q₀.left q₀.y.left q₀.y.right c q₀.right d * M d *
            A.F q.left q.y.left q₀.y.right c d q.right
        else 0
      else 0 := by
  rcases q₀ with ⟨a₀, f₀, ha₀f₀c, xX₀, ⟨b₀, c₀, hb₀c₀f₀, xY₀, xZ₀⟩⟩
  rcases q with ⟨a, f, hafc, xX, ⟨b, c', hbc'f, xY, xZ⟩⟩
  simp only [comp_mat, associator_hom_eq, associator_inv_eq, whiskerRight_eq_anyonTensorHom]
  rw [mul_anyonAssociatorInv_apply _ _ hbc'f hafc xX xY xZ]
  by_cases hZ : c' = c₀
  · subst hZ
    by_cases hxZ : xZ = xZ₀
    · subst hxZ; simp only [↓reduceDIte, ↓reduceIte]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : A.AdmissibleTriple a b d ∧ A.AdmissibleTriple d c' c
      · rw [dite_eq_left_of_eq_true (eq_true hd),
          mul_whiskerRight_id_apply _ φ _ hd.2 ⟨a, b, hd.1, xX, xY⟩ xZ]
        by_cases hab₀ : A.AdmissibleTriple a₀ b₀ d
        · rw [Finset.sum_eq_single ⟨a₀, b₀, hab₀, xX₀, xY₀⟩]
          · simp [anyonAssociatorHom_mat_apply, hM d hab₀ hd.1]
          · intro ⟨a', b', hab', xX', xY'⟩ _ hp
            by_cases ha' : a' = a₀
            · subst ha'; by_cases hb' : b' = b₀
              · subst hb'; by_cases hxy : xX' = xX₀ ∧ xY' = xY₀
                · rcases hxy with ⟨rfl, rfl⟩; exact absurd rfl hp
                · simp [anyonAssociatorHom_mat_apply, hxy]
              · simp [anyonAssociatorHom_mat_apply, hb']
            · simp [anyonAssociatorHom_mat_apply, ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun ⟨a', b', hab', _, _⟩ _ ↦ by
            by_cases ha' : a' = a₀
            · subst ha'; by_cases hb' : b' = b₀
              · subst hb'; exact absurd hab' hab₀
              · simp [anyonAssociatorHom_mat_apply, hb']
            · simp [anyonAssociatorHom_mat_apply, ha'],
            show A.fInv a₀ b₀ c' c f₀ d = 0 from A.sixJ.fInv_admissible_zero _ _ _ _ _ _ fun hs ↦
              hab₀ (admissibleSextuple_iff.mp hs).1, zero_mul, zero_mul, zero_mul]
      · rw [dite_eq_right_of_eq_false (eq_false hd),
          show A.F a b c' c d f = 0 from A.sixJ.admissible_zero _ _ _ _ _ _ fun hs ↦
            hd ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩, mul_zero]
    · simp only [hxZ, ↓reduceDIte, ↓reduceIte]
      exact Finset.sum_eq_zero fun d _ ↦ by
        split_ifs with hd
        · rw [mul_whiskerRight_id_apply _ φ _ hd.2 ⟨a, b, hd.1, xX, xY⟩ xZ]
          exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by
            simp [anyonAssociatorHom_mat_apply, hxZ]) _
        · rfl
  · simp only [hZ, ↓reduceDIte]
    exact Finset.sum_eq_zero fun d _ ↦ by
      split_ifs with hd
      · rw [mul_whiskerRight_id_apply _ φ _ hd.2 ⟨a, b, hd.1, xX, xY⟩ xZ]
        exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonAssociatorHom_mat_apply, hZ]) _
      · rfl

/-- Matrix entry `(\sigma_2^{(3)})_{\ket{x}, \ket{y}}` in `\mathrm{Hom}(a^{\otimes 3}, b)`. -/
def sig2B3Entry (A : AnyonSystem I) (a b y x : I) : ℂ :=
  ∑ c : I, A.F a a a b y c * A.rSym a a c * A.fInv a a a b c x
theorem sig2B3Entry_def (A : AnyonSystem I) (a b y x : I) :
    sig2B3Entry A a b y x = ∑ c : I, A.F a a a b y c * A.rSym a a c * A.fInv a a a b c x := (rfl)

/-- Matrix entry `(\sigma_2^{(4)})_{\ket{xx'}, \ket{yy'}}` in `\mathrm{Hom}(a^{\otimes 4}, b)`. -/
def sig2B4Entry (A : AnyonSystem I) (a b y y' x x' : I) : ℂ :=
  ∑ c : I, ∑ d : I,
    A.F a a y' b y c * A.fInv a a a c y' d * A.rSym a a d * A.F a a a c d x' *
      A.fInv a a x' b c x
theorem sig2B4Entry_def (A : AnyonSystem I) (a b y y' x x' : I) :
    sig2B4Entry A a b y y' x x' = ∑ c : I, ∑ d : I, A.F a a y' b y c *
      A.fInv a a a c y' d * A.rSym a a d * A.F a a a c d x' * A.fInv a a x' b c x := (rfl)

private theorem pairedCrossing_three_eq (A : AnyonSystem I) (a : I) :
    pairedCrossing A a 3 ⟨1, by decide⟩ =
      eqToHom (pairedPow_three A a) ≫
        ((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).hom ≫
          simpleObj A a ◁ (β_ (simpleObj A a) (simpleObj A a)).hom ≫
          (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).inv) ≫
        eqToHom (pairedPow_three A a).symm := by
  let aObj := simpleObj A a
  have hw : aObj ◁ (aObj ◁ (ρ_ aObj).inv) ≫
      aObj ◁ (CategoryTheory.MonoidalCategory.tensorPowCrossingIso (β_ aObj aObj) (n := 2) 0).hom ≫
      aObj ◁ (aObj ◁ (ρ_ aObj).hom) = aObj ◁ (β_ aObj aObj).hom := by
    simp only [← MonoidalCategory.whiskerLeft_comp, conjugated_rightUnitor_crossing]
  simp only [pairedCrossing, pairedPowIso_three_hom, pairedPowIso_three_inv, Category.assoc]
  rw [show (⟨1, by decide⟩ : Fin 2) = (0 : Fin 1).succ from rfl,
    CategoryTheory.MonoidalCategory.tensorPowCrossingIso_succ_hom, reassoc_of% hw]

private theorem pairedCrossing_four_eq (A : AnyonSystem I) (a : I) :
    pairedCrossing A a 4 ⟨1, by decide⟩ =
      eqToHom (pairedPow_four A a) ≫
        ((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).hom ≫
          simpleObj A a ◁
            ((α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).inv ≫
              (β_ (simpleObj A a) (simpleObj A a)).hom ▷ simpleObj A a ≫
              (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a)).hom) ≫
          (α_ (simpleObj A a) (simpleObj A a) (simpleObj A a ⊗ simpleObj A a)).inv) ≫
        eqToHom (pairedPow_four A a).symm := by
  let aObj := simpleObj A a
  have hmid : aObj ◁ (aObj ◁ (aObj ◁ (ρ_ aObj).inv)) ≫
      aObj ◁ ((α_ aObj aObj (TauCeti.tensorPow aObj 1)).inv ≫
        (β_ aObj aObj).hom ▷ TauCeti.tensorPow aObj 1 ≫
        (α_ aObj aObj (TauCeti.tensorPow aObj 1)).hom) ≫
      aObj ◁ (aObj ◁ (aObj ◁ (ρ_ aObj).hom)) =
      aObj ◁ ((α_ aObj aObj aObj).inv ≫ (β_ aObj aObj).hom ▷ aObj ≫ (α_ aObj aObj aObj).hom) := by
    simp only [← MonoidalCategory.whiskerLeft_comp]; refine congrArg (aObj ◁ ·) ?_
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc aObj aObj (ρ_ aObj).inv,
      whisker_exchange_assoc (β_ aObj aObj).hom (ρ_ aObj).inv,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id,
      Category.comp_id]
  simp only [pairedCrossing, pairedPowIso_four_hom, pairedPowIso_four_inv, Category.assoc,
    show (⟨1, by decide⟩ : Fin 3) = (0 : Fin 2).succ from rfl,
    tensorPowCrossingIso_succ_hom, tensorPowCrossingIso_zero_hom]
  rw [reassoc_of% hmid]

theorem pairedCrossing_three_mat_idx (A : AnyonSystem I) (a c : I)
    (p₀ p : ((simpleObj A a ⊗ simpleObj A a) ⊗ simpleObj A a).Idx c) :
    (pairedCrossing A a 3 ⟨1, by decide⟩).mat c
        (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx c) (pairedPow_three A a).symm) p₀)
        (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx c) (pairedPow_three A a).symm) p) =
      sig2B3Entry A a c p₀.left p.left := by
  rcases p₀ with ⟨y, _, hyc, ⟨_, _, hy, ⟨⟨h1⟩⟩, ⟨⟨h2⟩⟩⟩, ⟨⟨h0⟩⟩⟩
  rcases p with ⟨x, _, hxc, ⟨_, _, hx, ⟨⟨h4⟩⟩, ⟨⟨h5⟩⟩⟩, ⟨⟨h3⟩⟩⟩
  cases h1.symm; cases h2.symm; cases h0.symm; cases h4.symm; cases h5.symm; cases h3.symm
  rw [pairedCrossing_three_eq, eqToHom_conj_mat (pairedPow_three A a) _ c _ _,
    conj_associator_whiskerLeft_mat _ c _ _ (fun d ↦ A.rSym a a d)
      (fun d _ _ ↦ braiding_simpleObj_mat_apply a a d _ _)]
  simp [sig2B3Entry_def]

theorem pairedCrossing_four_mat_idx (A : AnyonSystem I) (a c : I)
    (p₀ p : ((simpleObj A a ⊗ simpleObj A a) ⊗ (simpleObj A a ⊗ simpleObj A a)).Idx c) :
    (pairedCrossing A a 4 ⟨1, by decide⟩).mat c
        (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx c) (pairedPow_four A a).symm) p₀)
        (Equiv.cast (congrArg (fun X : AnyonCat A ↦ X.Idx c) (pairedPow_four A a).symm) p) =
      sig2B4Entry A a c p₀.left p₀.right p.left p.right := by
  rcases p₀ with ⟨y, y', hyc, ⟨_, _, _, ⟨⟨h1⟩⟩, ⟨⟨h2⟩⟩⟩, ⟨_, _, _, ⟨⟨h3⟩⟩, ⟨⟨h4⟩⟩⟩⟩
  rcases p with ⟨x, x', hxc, ⟨_, _, _, ⟨⟨h5⟩⟩, ⟨⟨h6⟩⟩⟩, ⟨_, _, _, ⟨⟨h7⟩⟩, ⟨⟨h8⟩⟩⟩⟩
  cases h1.symm; cases h2.symm; cases h3.symm; cases h4.symm
  cases h5.symm; cases h6.symm; cases h7.symm; cases h8.symm
  rw [pairedCrossing_four_eq, eqToHom_conj_mat (pairedPow_four A a) _ c _ _,
    conj_associator_whiskerLeft_mat _ c _ _
      (fun d ↦ ∑ e : I, A.fInv a a a d y' e * A.rSym a a e * A.F a a a d e x')
      (fun d _ _ ↦ by
        rw [conj_associator_whiskerRight_mat _ d _ _ (fun e ↦ A.rSym a a e)
          (fun e _ _ ↦ braiding_simpleObj_mat_apply a a e _ _)]
        simp)]
  simp [sig2B4Entry_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Action of `σ₂ ∈ B₃` on `\mathrm{Hom}(a^{\otimes 3}, b)` (`\label[lem]{sig2 in b3 and b4}`). -/
theorem braidHomRep_sigma_one_b3 (A : AnyonSystem I) (a b : I) (T₀ T : CompTree A a b 3) :
    (compBasis A a b (by decide)).repr
        (braidHomRep A a b 3 (TauCeti.BraidGroup.sigma ⟨1, by decide⟩)
          (compBasis A a b (by decide) T₀)) T =
      sig2B3Entry A a b (T₀.t 0) (T.t 0) := by
  rw [braidHomRep_sigma_eq_pairedCrossing, pairedPowIdxEquivCompTree_symm_three,
    pairedPowIdxEquivCompTree_symm_three]
  exact pairedCrossing_three_mat_idx A a b (threeTensorIdx A a b T₀) (threeTensorIdx A a b T)

/-- Action of `σ₂ ∈ B₄` on `\mathrm{Hom}(a^{\otimes 4}, b)` (`\label[lem]{sig2 in b3 and b4}`). -/
theorem braidHomRep_sigma_one_b4 (A : AnyonSystem I) (a b : I) (T₀ T : CompTree A a b 4) :
    (compBasis A a b (by decide)).repr
        (braidHomRep A a b 4 (TauCeti.BraidGroup.sigma ⟨1, by decide⟩)
          (compBasis A a b (by decide) T₀)) T =
      sig2B4Entry A a b (T₀.t 0) (T₀.t 1) (T.t 0) (T.t 1) := by
  rw [braidHomRep_sigma_eq_pairedCrossing, pairedPowIdxEquivCompTree_symm_four,
    pairedPowIdxEquivCompTree_symm_four]
  exact pairedCrossing_four_mat_idx A a b (fourTensorIdx A a b T₀) (fourTensorIdx A a b T)

end BaseEvenGenerators

end

end Papers.arxiv_2212_00831
