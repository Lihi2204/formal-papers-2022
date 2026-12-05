module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2212_04462.Controlled

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Realising Controlled Diagrams in ZXW Calculus (Section 4)

This module formalizes Section 4 of `arXiv:2212.04462`:
1. Section 4.1 (Controlled matrix): ZXW diagrams and controlled diagrams for elementary row
   multiplication and row addition (each obtained by adding a single control branch to `andGate`,
   Proposition 4.1; controlled row switching is formalized in `RealisationSwap.lean`), together
   with universal controlled-matrix realisation for every `M : QMatrix m m` via
   `Mathlib.LinearAlgebra.Matrix.Transvection` and Proposition 3.3.
2. Section 4.2 (Controlled state): Wang normal form (`normalFormDiag`), controlled normal form
   (`ctrlNormalFormDiag`, Proposition 4.2), and linear combination of normal forms
   (Proposition 4.3, ).

## Main definitions

- `ZXWDiag.elemRowMul`, `ZXWDiag.elemRowAdd`: elementary row-multiplication and row-addition
  matrices on `QMatrix m m`.
- `ZXWDiag.ctrlElemMulDiag`, `ZXWDiag.ctrlElemAddDiag`: controlled ZXW diagrams for row
  multiplication and row addition (Section 4.1).
- `ZXWDiag.stateVec`, `ZXWDiag.ctrlNormalFormDiag`, `ZXWDiag.normalFormDiag`: state vector
  representation, controlled normal form (Proposition 4.2), and Wang normal form.

## Main results

- `ZXWDiag.isControlledMatrix_ctrlElemMulDiag`, `ZXWDiag.isControlledMatrix_ctrlElemAddDiag`:
  Section 4.1 Proposition (controlled row multiplication and row addition).
- `ZXWDiag.exists_controlledMatrix`: universal controlled matrix realisation for all
  `M : QMatrix m m`.
- `ZXWDiag.isControlledState_ctrlNormalFormDiag`, `ZXWDiag.interp_normalFormDiag`: Section 4.2
  Proposition (controlled normal form).
- `ZXWDiag.interp_ctrlNormalFormDiag_linear_comb`, `ZXWDiag.interp_normalFormDiag_two_sum`:
  Section 4.2 Proposition.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Elementary row multiplication matrix: multiplies row `r` by `a` and fixes all other rows. -/
def elemRowMul {m : ℕ} (r : Fin m → Bool) (a : ℂ) : QMatrix m m :=
  Matrix.of fun y x ↦ if y = x then (if y = r then a else 1) else 0

theorem elemRowMul_apply {m : ℕ} (r : Fin m → Bool) (a : ℂ) (y x : Fin m → Bool) :
    elemRowMul r a y x = if y = x then (if y = r then a else 1) else 0 := by
  rfl

/-- Elementary row addition matrix (transvection `I + a |r⟩⟨s|` for `r ≠ s`):
adds `a` times row `s` to row `r`. -/
def elemRowAdd {m : ℕ} (r s : Fin m → Bool) (_hrs : r ≠ s) (a : ℂ) : QMatrix m m :=
  Matrix.transvection r s a

theorem elemRowAdd_apply {m : ℕ} (r s : Fin m → Bool) (hrs : r ≠ s) (a : ℂ)
    (y x : Fin m → Bool) :
    elemRowAdd r s hrs a y x =
      (if y = x then (1 : ℂ) else 0) + (if y = r ∧ x = s then a else 0) := by
  rw [elemRowAdd, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  congr 1
  by_cases h : r = y ∧ s = x
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩)]

/-- `k`-wire green copy duplication `|x⟩ ↦ |x, x⟩` built from `zBox 1 2 1` and
`interleaveEquiv`. -/
def copyDupN (k : ℕ) : ZXWDiag k (k + k) :=
  (permDiag (interleaveEquiv k).symm).comp
    ((tensPiRect (fun _ : Fin k ↦ ZXWDiag.zBox 1 2 1)).cast (Nat.mul_one k) (Nat.mul_two k))

theorem interp_copyDupN (k : ℕ) (y : Fin (k + k) → Bool) (x : Fin k → Bool) :
    (copyDupN k).interp y x = if y = (splitBits k k).symm (x, x) then 1 else 0 := by
  rw [copyDupN, interp_permDiag_comp, interp_cast, qCast_apply, interp_tensPiRect]
  have hcast_in : ∀ (i : Fin k) (j : Fin 1),
      x (Fin.cast (Nat.mul_one k) ⟨i.val * 1 + j.val, by omega⟩) = x i := fun i j ↦ by
    congr 1
    exact Fin.ext (by
      simp only [Fin.val_cast, Nat.mul_one, Fin.eq_zero j, Fin.val_zero, Nat.add_zero])
  have hcast0 : ∀ i : Fin k,
      (y ∘ (interleaveEquiv k).symm)
        (Fin.cast (Nat.mul_two k) ⟨i.val * 2 + (0 : Fin 2).val, by omega⟩) =
      y (Fin.castAdd k i) := fun i ↦ by
    simp only [Function.comp_apply]
    congr 1
    have hval : (interleaveEquiv k) (Fin.castAdd k i) =
        Fin.cast (Nat.mul_two k) ⟨i.val * 2 + (0 : Fin 2).val, by omega⟩ :=
      Fin.ext (by
        rw [interleaveEquiv_castAdd]
        simp only [Fin.val_cast, Fin.val_zero, Nat.add_zero]
        omega)
    rw [← hval, Equiv.symm_apply_apply]
  have hcast1 : ∀ i : Fin k,
      (y ∘ (interleaveEquiv k).symm)
        (Fin.cast (Nat.mul_two k) ⟨i.val * 2 + (1 : Fin 2).val, by omega⟩) =
      y (Fin.natAdd k i) := fun i ↦ by
    simp only [Function.comp_apply]
    congr 1
    have hval : (interleaveEquiv k) (Fin.natAdd k i) =
        Fin.cast (Nat.mul_two k) ⟨i.val * 2 + (1 : Fin 2).val, by omega⟩ :=
      Fin.ext (by
        rw [interleaveEquiv_natAdd]
        simp only [Fin.val_cast, Fin.val_one]
        omega)
    rw [← hval, Equiv.symm_apply_apply]
  have heach : ∀ i : Fin k,
      (ZXWDiag.zBox 1 2 1).interp
        (fun j : Fin 2 ↦ (y ∘ (interleaveEquiv k).symm)
          (Fin.cast (Nat.mul_two k) ⟨i.val * 2 + j.val, by omega⟩))
        (fun j : Fin 1 ↦ x (Fin.cast (Nat.mul_one k) ⟨i.val * 1 + j.val, by omega⟩)) =
      if y (Fin.castAdd k i) = x i ∧ y (Fin.natAdd k i) = x i then 1 else 0 := by
    intro i
    rw [interp_zBox, zBoxMatrix_apply]
    simp only [Fin.forall_fin_two, Fin.forall_fin_one, hcast0, hcast1, hcast_in]
    cases y (Fin.castAdd k i) <;> cases y (Fin.natAdd k i) <;> cases x i <;> simp
  simp_rw [heach]
  have hiff : (y = (splitBits k k).symm (x, x)) ↔
      ∀ i : Fin k, y (Fin.castAdd k i) = x i ∧ y (Fin.natAdd k i) = x i := by
    constructor
    · intro h; subst h
      intro i
      exact ⟨splitBits_symm_castAdd k k x x i, splitBits_symm_natAdd k k x x i⟩
    · intro h
      apply (splitBits k k).injective
      rw [Equiv.apply_symm_apply]
      ext i
      · rw [splitBits_fst]; exact (h i).1
      · rw [splitBits_snd]; exact (h i).2
  by_cases hy : y = (splitBits k k).symm (x, x)
  · subst hy
    simp only [splitBits_symm_castAdd, splitBits_symm_natAdd, and_self, ↓reduceIte,
      Finset.prod_const_one]
  · simp only [hy, ↓reduceIte]
    have hnot : ¬∀ i : Fin k, y (Fin.castAdd k i) = x i ∧ y (Fin.natAdd k i) = x i :=
      fun h ↦ hy (hiff.mpr h)
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hneg : ¬(y (Fin.castAdd k i) = x i ∧ y (Fin.natAdd k i) = x i) := fun h ↦ hi h.1 h.2
    exact ite_eq_right hneg

/-- Layer of `X` gates flipping each qubit `i` where `r i = false`, sending basis vector `|r⟩` to
`|1...1⟩` (and involutive). -/
noncomputable def bitFlipLayer {m : ℕ} (r : Fin m → Bool) : ZXWDiag m m :=
  tensPi (fun i : Fin m ↦ if r i then ZXWDiag.id else pauliXDiag)

/-- Bitwise map matching `bitFlipLayer r`: flips coordinate `i` iff `r i = false`. -/
def flipBy {m : ℕ} (r x : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ if r i then x i else !x i

theorem flipBy_apply {m : ℕ} (r x : Fin m → Bool) (i : Fin m) :
    flipBy r x i = if r i then x i else !x i := by rfl

theorem flipBy_involutive {m : ℕ} (r x : Fin m → Bool) : flipBy r (flipBy r x) = x := by
  funext i
  simp only [flipBy]
  cases r i <;> simp

theorem flipBy_self {m : ℕ} (r : Fin m → Bool) : flipBy r r = fun _ ↦ true := by
  funext i
  simp only [flipBy]
  cases r i <;> simp

theorem flipBy_eq_ones_iff {m : ℕ} (r x : Fin m → Bool) :
    (∀ i, flipBy r x i = true) ↔ x = r := by
  constructor
  · intro h
    funext i
    have hi := h i
    simp only [flipBy] at hi
    cases hr : r i <;> cases hx : x i <;> simp_all
  · intro h; subst h; intro i; rw [flipBy_self]

theorem interp_bitFlipLayer {m : ℕ} (r : Fin m → Bool) (y x : Fin m → Bool) :
    (bitFlipLayer r).interp y x = if y = flipBy r x then 1 else 0 := by
  rw [bitFlipLayer, interp_tensPi, qTensorPi_apply]
  have heach : ∀ i : Fin m,
      (if r i = true then ZXWDiag.id else pauliXDiag).interp (fun _ ↦ y i) (fun _ ↦ x i) =
      if y i = flipBy r x i then 1 else 0 := fun i ↦ by
    simp only [flipBy]
    by_cases hr : r i = true
    · simp only [hr, ↓reduceIte, interp_id, Matrix.one_apply]
      have hiff : ((fun _ : Fin 1 ↦ y i) = fun _ : Fin 1 ↦ x i) ↔ y i = x i := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext _; exact h
      simp only [hiff]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, interp_pauliXDiag]
  simp_rw [heach]
  by_cases hy : y = flipBy r x
  · subst hy; simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i, y i ≠ flipBy r x i := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact ite_eq_right hi

/-- Conjugating a `ZXWDiag (1 + m) m` controlled diagram on its target wires by an involutive
`bitFlipLayer r` conjugates the underlying controlled matrix by `bitFlipLayer r`. -/
noncomputable def conjCtrlBitFlip {m : ℕ} (r : Fin m → Bool)
    (ctrl : ZXWDiag (1 + m) m) : ZXWDiag (1 + m) m :=
  (bitFlipLayer r).comp (ctrl.comp (ZXWDiag.id.tens (bitFlipLayer r)))

private theorem interp_conjCtrlBitFlip {m : ℕ} (r : Fin m → Bool) (ctrl : ZXWDiag (1 + m) m)
    (b : Bool) (y x : Fin m → Bool) :
    (conjCtrlBitFlip r ctrl).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      ctrl.interp (flipBy r y) ((splitBits 1 m).symm (fun _ ↦ b, flipBy r x)) := by
  rw [conjCtrlBitFlip, interp_comp, interp_comp, Matrix.mul_apply]
  have hleft : ∀ u : Fin m → Bool,
      (bitFlipLayer r).interp y u = if u = flipBy r y then 1 else 0 := fun u ↦ by
    rw [interp_bitFlipLayer]
    have hiff : (y = flipBy r u) ↔ u = flipBy r y := by
      constructor
      · intro h; rw [h, flipBy_involutive]
      · intro h; rw [h, flipBy_involutive]
    simp only [hiff]
  simp_rw [hleft]
  have ht1 : ∀ u : Fin m → Bool,
      (if u = flipBy r y then (1 : ℂ) else 0) *
        (ctrl.interp * (ZXWDiag.id.tens (bitFlipLayer r)).interp) u
          ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if u = flipBy r y then
        (ctrl.interp * (ZXWDiag.id.tens (bitFlipLayer r)).interp) (flipBy r y)
          ((splitBits 1 m).symm (fun _ ↦ b, x))
      else 0 := fun u ↦ by by_cases hu : u = flipBy r y <;> simp [hu]
  rw [Finset.sum_congr rfl fun u _ ↦ ht1 u, Finset.sum_ite_eq' Finset.univ (flipBy r y),
    ite_eq_left (Finset.mem_univ _), Matrix.mul_apply]
  let w0 : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, flipBy r x)
  have hright : ∀ w : Fin (1 + m) → Bool,
      (ZXWDiag.id.tens (bitFlipLayer r)).interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if w = w0 then 1 else 0 := by
    intro w
    rw [interp_tens, qKron_apply, interp_id, Matrix.one_apply, interp_bitFlipLayer]
    have hx0 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i)) =
        (fun _ ↦ b) := funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
    have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
      funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
    rw [hx0, hxm]
    have hwiff : (w = w0) ↔
        (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b) ∧
        (fun j : Fin m ↦ w (Fin.natAdd 1 j)) = flipBy r x := by
      constructor
      · intro h; subst h
        exact ⟨funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) (flipBy r x) i,
          funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) (flipBy r x) j⟩
      · rintro ⟨h1, h2⟩
        apply (splitBits 1 m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]; exact congrFun h1 i
        · rw [splitBits_snd]; exact congrFun h2 i
    by_cases hw : w = w0
    · rcases hwiff.mp hw with ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, mul_one]
      simp only [hw, ↓reduceIte]
    · simp only [hw, ↓reduceIte]
      by_cases h1 : (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b)
      · have h2 : (fun j : Fin m ↦ w (Fin.natAdd 1 j)) ≠ flipBy r x :=
          fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  simp_rw [hright]
  have ht2 : ∀ w : Fin (1 + m) → Bool,
      ctrl.interp (flipBy r y) w * (if w = w0 then 1 else 0) =
      if w = w0 then ctrl.interp (flipBy r y) w0 else 0 := fun w ↦ by
    by_cases hw : w = w0 <;> simp [hw]
  rw [Finset.sum_congr rfl fun w _ ↦ ht2 w, Finset.sum_ite_eq' Finset.univ w0,
    ite_eq_left (Finset.mem_univ _)]

/-! ### Section 4.1 (1): Controlled Row Multiplication -/

/-- Controlled row-multiplication diagram on the all-ones row `|1...1⟩`: adds a control wire
branch directly to `andGate (1 + m)`. -/
def ctrlElemMulOnesDiag (m : ℕ) (a : ℂ) : ZXWDiag (1 + m) m :=
  let keepTarget : ZXWDiag (1 + m) m :=
    ((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)
  let phaseAnd : ZXWDiag (1 + m) 0 := (ZXWDiag.zBox 1 0 a).comp (andGate (1 + m))
  ((keepTarget.tens phaseAnd).cast rfl (Nat.add_zero m)).comp (copyDupN (1 + m))

/-- Section 4.1, Proposition (Row multiplication): Controlled elementary row-multiplication
diagram for arbitrary row `r : Fin m → Bool` and scalar `a : ℂ`. -/
noncomputable def ctrlElemMulDiag {m : ℕ} (r : Fin m → Bool) (a : ℂ) : ZXWDiag (1 + m) m :=
  conjCtrlBitFlip r (ctrlElemMulOnesDiag m a)

/-- Section 4.1, Proposition (Row multiplication): `ctrlElemMulDiag r a` is a controlled matrix
for `elemRowMul r a`. -/
theorem isControlledMatrix_ctrlElemMulDiag {m : ℕ} (r : Fin m → Bool) (a : ℂ) :
    IsControlledMatrix (elemRowMul r a) (ctrlElemMulDiag r a) := by
  have hones : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlElemMulOnesDiag m a).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if y = x then (if b = true ∧ ∀ i, x i = true then a else 1) else 0 := by
    intro b y x
    rw [ctrlElemMulOnesDiag, interp_comp, Matrix.mul_apply]
    let bx : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, x)
    let u0 : Fin ((1 + m) + (1 + m)) → Bool := (splitBits (1 + m) (1 + m)).symm (bx, bx)
    simp_rw [interp_copyDupN]
    have ht : ∀ u : Fin ((1 + m) + (1 + m)) → Bool,
        ((((((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)).tens
          ((ZXWDiag.zBox 1 0 a).comp (andGate (1 + m)))).cast rfl (Nat.add_zero m)).interp y u) *
          (if u = u0 then 1 else 0) =
        if u = u0 then
          (((((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)).tens
            ((ZXWDiag.zBox 1 0 a).comp (andGate (1 + m)))).cast rfl (Nat.add_zero m)).interp y u0
        else 0 := fun u ↦ by by_cases hu : u = u0 <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ ht u, Finset.sum_ite_eq' Finset.univ u0,
      ite_eq_left (Finset.mem_univ _)]
    rw [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_cast, qCast_apply,
      interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply, interp_idN, Matrix.one_apply,
      interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox, zBoxMatrix_apply,
      zBoxMatrix_apply, interp_andGate, interp_andGate]
    have huL0 : ∀ i : Fin 1,
        u0 (Fin.cast rfl (Fin.castAdd (1 + m) (Fin.cast rfl (Fin.castAdd m i)))) = b := fun i ↦ by
      simp only [u0, bx, Fin.cast_refl, id_eq, splitBits_symm_castAdd]
    have huLm : (fun j : Fin m ↦
        u0 (Fin.cast rfl (Fin.castAdd (1 + m) (Fin.cast rfl (Fin.natAdd 1 j))))) = x := by
      funext j
      simp only [u0, bx, Fin.cast_refl, id_eq, splitBits_symm_castAdd, splitBits_symm_natAdd]
    have hy_eq : (fun j : Fin m ↦ y (Fin.cast (Nat.add_zero m)
        (Fin.castAdd 0 (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j))))) = y := by
      funext j; congr 1
      exact Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Nat.zero_add])
    have huR : (∀ i : Fin (1 + m), u0 (Fin.cast rfl (Fin.natAdd (1 + m) i)) = true) ↔
        b = true ∧ ∀ j : Fin m, x j = true := by
      simp only [u0, bx, Fin.cast_refl, id_eq, splitBits_symm_natAdd]
      constructor
      · intro h
        exact ⟨by simpa only [splitBits_symm_castAdd] using h (Fin.castAdd m 0),
          fun j ↦ by simpa only [splitBits_symm_natAdd] using h (Fin.natAdd 1 j)⟩
      · rintro ⟨hb, hx⟩ i
        refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
        · simp only [splitBits_symm_castAdd, hb]
        · simp only [splitBits_symm_natAdd, hx]
    simp only [huL0, huLm, hy_eq, huR, IsEmpty.forall_iff, true_and, Fin.forall_fin_one]
    cases b <;> by_cases hyx : y = x <;> by_cases hx1 : ∀ j, x j = true <;>
      simp [hyx, hx1]
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, ctrlElemMulDiag, interp_conjCtrlBitFlip, hones false, Matrix.one_apply]
    have hiff : flipBy r y = flipBy r x ↔ y = x := by
      constructor
      · intro h; rw [← flipBy_involutive r y, ← flipBy_involutive r x, h]
      · intro h; rw [h]
    simp only [hiff, Bool.false_eq_true, false_and, ↓reduceIte]
  · ext y x
    rw [interp_applyCtrl1, ctrlElemMulDiag, interp_conjCtrlBitFlip, hones true, elemRowMul_apply]
    have hiff : flipBy r y = flipBy r x ↔ y = x := by
      constructor
      · intro h; rw [← flipBy_involutive r y, ← flipBy_involutive r x, h]
      · intro h; rw [h]
    simp only [hiff, true_and, flipBy_eq_ones_iff]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]
    · simp only [hyx, ↓reduceIte]

/-! ### Section 4.1 (2): Controlled Row Addition -/

/-- Branching 1-to-1 gadget `|0⟩ ↦ |0⟩`, `|1⟩ ↦ |0⟩ + a|1⟩`, built from `W` and green boxes. -/
def branchAddGadget (a : ℂ) : ZXWDiag 1 1 :=
  (((ZXWDiag.zBox 1 0 1).tens (ZXWDiag.zBox 1 1 a)).cast rfl (Nat.zero_add 1)).comp ZXWDiag.w1to2

theorem interp_branchAddGadget (a : ℂ) (y x : Fin 1 → Bool) :
    (branchAddGadget a).interp y x =
      if x 0 = false then (if y 0 = false then 1 else 0)
      else (if y 0 = false then 1 else a) := by
  rw [branchAddGadget, interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
    interp_w1to2, w1to2Matrix_apply, IsEmpty.forall_iff, true_and, Fin.forall_fin_one]
  have hy0 : y (Fin.cast (Nat.zero_add 1) (Fin.natAdd 0 (0 : Fin 1))) = y 0 := by
    congr 1
  rw [hy0]
  cases hx : x 0 <;> cases hy : y 0 <;> simp

/-- Controlled row-addition diagram on `s = 1...1` adding `a` times `|1...1⟩` into `|r'⟩`
(where `diffMask j = true` iff `r' j = false`): adds a control wire directly to `andGate (1 + m)`,
passes its output through `branchAddGadget a`, copies it to all wires, and XORs into every wire
where `diffMask j = true`. -/
noncomputable def ctrlElemAddOnesDiag {m : ℕ} (diffMask : Fin m → Bool) (a : ℂ) :
    ZXWDiag (1 + m) m :=
  let keepTarget : ZXWDiag (1 + m) m :=
    ((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)
  let fanout : ZXWDiag (1 + m) m :=
    (ZXWDiag.zBox 1 m 1).comp ((branchAddGadget a).comp (andGate (1 + m)))
  let route : ZXWDiag (m + m) (m * 2) :=
    (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
  let xorRow : ZXWDiag (m * 2) m :=
    (tensPiRect (fun j : Fin m ↦
      if diffMask j then pinkSpider 2 1 false
      else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
      rfl (Nat.mul_one m)
  xorRow.comp (route.comp ((keepTarget.tens fanout).comp (copyDupN (1 + m))))

/-- Section 4.1, Proposition (Row addition): Controlled elementary row-addition diagram for
arbitrary `r ≠ s : Fin m → Bool` and `a : ℂ`. -/
noncomputable def ctrlElemAddDiag {m : ℕ} (r s : Fin m → Bool) (_hrs : r ≠ s) (a : ℂ) :
    ZXWDiag (1 + m) m :=
  conjCtrlBitFlip s (ctrlElemAddOnesDiag (fun j ↦ decide (r j ≠ s j)) a)

/-- Section 4.1, Proposition (Row addition): `ctrlElemAddDiag r s hrs a` is a controlled matrix
for `elemRowAdd r s hrs a`. -/
theorem isControlledMatrix_ctrlElemAddDiag {m : ℕ} (r s : Fin m → Bool) (hrs : r ≠ s) (a : ℂ) :
    IsControlledMatrix (elemRowAdd r s hrs a) (ctrlElemAddDiag r s hrs a) := by
  let diffMask : Fin m → Bool := fun j ↦ decide (r j ≠ s j)
  have hones : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlElemAddOnesDiag diffMask a).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      (if y = x then (1 : ℂ) else 0) +
      (if b = true ∧ (∀ i, x i = true) ∧ (y = fun j ↦ !(diffMask j)) then a else 0) := by
    intro b y x
    let keepTarget : ZXWDiag (1 + m) m :=
      ((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)
    let fanout : ZXWDiag (1 + m) m :=
      (ZXWDiag.zBox 1 m 1).comp ((branchAddGadget a).comp (andGate (1 + m)))
    let route : ZXWDiag (m + m) (m * 2) :=
      (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
    let xorRow : ZXWDiag (m * 2) m :=
      (tensPiRect (fun j : Fin m ↦
        if diffMask j then pinkSpider 2 1 false
        else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
        rfl (Nat.mul_one m)
    have hfan : ∀ (z : Fin m → Bool),
        fanout.interp z ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        (if ∀ i, z i = false then (1 : ℂ) else 0) +
        (if b = true ∧ (∀ i, x i = true) ∧ (∀ i, z i = true) then a else 0) := by
      intro z
      rw [show fanout = (ZXWDiag.zBox 1 m 1).comp ((branchAddGadget a).comp (andGate (1 + m)))
        from rfl, interp_comp, interp_comp, Matrix.mul_apply, sum_fin1_bool, Matrix.mul_apply,
        sum_fin1_bool, Matrix.mul_apply, sum_fin1_bool, interp_zBox, zBoxMatrix_apply,
        zBoxMatrix_apply]
      simp only [interp_branchAddGadget, interp_andGate, Fin.forall_fin_one]
      have hand_iff : (∀ i : Fin (1 + m), (splitBits 1 m).symm (fun _ ↦ b, x) i = true) ↔
          b = true ∧ ∀ j : Fin m, x j = true := by
        constructor
        · intro h
          exact ⟨by simpa only [splitBits_symm_castAdd] using h (Fin.castAdd m 0),
            fun j ↦ by simpa only [splitBits_symm_natAdd] using h (Fin.natAdd 1 j)⟩
        · rintro ⟨hb, hx⟩ i
          refine Fin.addCases (fun _ ↦ ?_) (fun j ↦ ?_) i
          · simp only [splitBits_symm_castAdd, hb]
          · simp only [splitBits_symm_natAdd, hx]
      simp only [hand_iff]
      by_cases hb : b = true <;> by_cases hx1 : ∀ j, x j = true <;>
        by_cases hz0 : ∀ i, z i = false <;> by_cases hz1 : ∀ i, z i = true <;>
        simp [hb, hx1, hz0, hz1]
    have hkeep : ∀ (z : Fin m → Bool),
        keepTarget.interp z ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if z = x then 1 else 0 := by
      intro z
      rw [show keepTarget = ((ZXWDiag.zBox 1 0 1).tens (idN m)).cast rfl (Nat.zero_add m)
        from rfl, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox,
        zBoxMatrix_apply, interp_idN, Matrix.one_apply]
      have h0 : ∀ i : Fin 1,
          (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.cast rfl (Fin.castAdd m i)) = b := fun i ↦ by
        simp only [Fin.cast_refl, id_eq, splitBits_symm_castAdd]
      have hm : (fun j : Fin m ↦
          (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.cast rfl (Fin.natAdd 1 j))) = x := by
        funext j; simp only [Fin.cast_refl, id_eq, splitBits_symm_natAdd]
      have hz : (fun j : Fin m ↦ z (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j))) = z := by
        funext j; congr 1
        exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])
      simp only [h0, hm, hz, IsEmpty.forall_iff, true_and, Fin.forall_fin_one]
      cases b <;> simp
    have hmid : ∀ (w : Fin (m + m) → Bool),
        ((keepTarget.tens fanout).comp (copyDupN (1 + m))).interp w
          ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        (if (fun j : Fin m ↦ w (Fin.castAdd m j)) = x then 1 else 0) *
          ((if ∀ i : Fin m, w (Fin.natAdd m i) = false then (1 : ℂ) else 0) +
           (if b = true ∧ (∀ i, x i = true) ∧ (∀ i : Fin m, w (Fin.natAdd m i) = true) then a
            else 0)) := by
      intro w
      rw [interp_comp, Matrix.mul_apply]
      let bx : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, x)
      let u0 : Fin ((1 + m) + (1 + m)) → Bool := (splitBits (1 + m) (1 + m)).symm (bx, bx)
      simp_rw [interp_copyDupN]
      have ht : ∀ u : Fin ((1 + m) + (1 + m)) → Bool,
          (keepTarget.tens fanout).interp w u * (if u = u0 then 1 else 0) =
          if u = u0 then (keepTarget.tens fanout).interp w u0 else 0 := fun u ↦ by
        by_cases hu : u = u0 <;> simp [hu]
      rw [Finset.sum_congr rfl fun u _ ↦ ht u, Finset.sum_ite_eq' Finset.univ u0,
        ite_eq_left (Finset.mem_univ _), interp_tens, qKron_apply]
      have huL : (fun i : Fin (1 + m) ↦ u0 (Fin.castAdd (1 + m) i)) = bx :=
        funext fun i ↦ splitBits_symm_castAdd (1 + m) (1 + m) bx bx i
      have huR : (fun i : Fin (1 + m) ↦ u0 (Fin.natAdd (1 + m) i)) = bx :=
        funext fun i ↦ splitBits_symm_natAdd (1 + m) (1 + m) bx bx i
      rw [huL, huR, hkeep, hfan]
    have hxor : ∀ (w : Fin (m + m) → Bool),
        (xorRow.comp route).interp y w =
        ∏ j : Fin m,
          if y j = (if diffMask j then w (Fin.castAdd m j) ^^ w (Fin.natAdd m j)
                    else w (Fin.castAdd m j))
          then (1 : ℂ) else 0 := by
      intro w
      rw [interp_comp, Matrix.mul_apply]
      let v0 : Fin (m * 2) → Bool := fun p ↦
        w ((interleaveEquiv m).symm (Fin.cast (Nat.mul_two m) p))
      have hrt : ∀ v : Fin (m * 2) → Bool,
          route.interp v w = if v = v0 then 1 else 0 := by
        intro v
        rw [show route = (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm from rfl,
          interp_cast, qCast_apply, interp_permDiag]
        simp only [Fin.cast_refl, id_eq]
        have hiff : ((fun i : Fin (m + m) ↦ v (Fin.cast (Nat.mul_two m).symm i)) ∘
            interleaveEquiv m = w) ↔ v = v0 := by
          constructor
          · intro h; funext p
            have := congrFun h ((interleaveEquiv m).symm (Fin.cast (Nat.mul_two m) p))
            simpa only [Function.comp_apply, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl,
              id_eq] using this
          · intro h; subst h; funext i
            simp only [Function.comp_apply, v0, Fin.cast_cast, Fin.cast_refl, id_eq,
              Equiv.symm_apply_apply]
        simp only [hiff]
      simp_rw [hrt]
      have ht : ∀ v : Fin (m * 2) → Bool,
          xorRow.interp y v * (if v = v0 then 1 else 0) =
          if v = v0 then xorRow.interp y v0 else 0 := fun v ↦ by
        by_cases hv : v = v0 <;> simp [hv]
      rw [Finset.sum_congr rfl fun v _ ↦ ht v, Finset.sum_ite_eq' Finset.univ v0,
        ite_eq_left (Finset.mem_univ _)]
      rw [show xorRow = (tensPiRect (fun j : Fin m ↦
          if diffMask j then pinkSpider 2 1 false
          else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
          rfl (Nat.mul_one m) from rfl, interp_cast, qCast_apply, interp_tensPiRect]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hv0 : v0 ⟨j.val * 2 + (0 : Fin 2).val, by omega⟩ = w (Fin.castAdd m j) := by
        simp only [v0]
        congr 1
        have hval : (interleaveEquiv m) (Fin.castAdd m j) =
            Fin.cast (Nat.mul_two m) ⟨j.val * 2 + (0 : Fin 2).val, by omega⟩ :=
          Fin.ext (by
            rw [interleaveEquiv_castAdd]
            simp only [Fin.val_cast, Fin.val_zero, Nat.add_zero]
            omega)
        rw [← hval, Equiv.symm_apply_apply]
      have hv1 : v0 ⟨j.val * 2 + (1 : Fin 2).val, by omega⟩ = w (Fin.natAdd m j) := by
        simp only [v0]
        congr 1
        have hval : (interleaveEquiv m) (Fin.natAdd m j) =
            Fin.cast (Nat.mul_two m) ⟨j.val * 2 + (1 : Fin 2).val, by omega⟩ :=
          Fin.ext (by
            rw [interleaveEquiv_natAdd]
            simp only [Fin.val_cast, Fin.val_one]
            omega)
        rw [← hval, Equiv.symm_apply_apply]
      have hyj : y (Fin.cast (Nat.mul_one m) ⟨j.val * 1 + (0 : Fin 1).val, by omega⟩) = y j := by
        congr 1
        exact Fin.ext (by simp only [Fin.val_cast, Nat.mul_one, Fin.val_zero, Nat.add_zero])
      cases hdm : diffMask j
      · simp only [Bool.false_eq_true, ↓reduceIte, interp_cast, qCast_apply, interp_tens,
          qKron_apply, interp_id, Matrix.one_apply, interp_zBox, zBoxMatrix_apply,
          IsEmpty.forall_iff, true_and, Fin.forall_fin_one, Fin.cast_refl, id_eq]
        have hv0' : v0 ⟨j.val * 2, by omega⟩ = w (Fin.castAdd m j) := by
          simpa only [Fin.val_zero, Nat.add_zero] using hv0
        have hyj' : y (Fin.cast (Nat.mul_one m) ⟨j.val * 1, by omega⟩) = y j := by
          simpa only [Fin.val_zero, Nat.add_zero] using hyj
        have h1 :
            ((fun l : Fin 1 ↦ y (Fin.cast (Nat.mul_one m)
                ⟨j.val * 1 + (Fin.castAdd 0 l).val, by omega⟩)) =
              fun l : Fin 1 ↦ v0 ⟨j.val * 2 + (Fin.castAdd 1 l).val, by omega⟩) ↔
            y j = w (Fin.castAdd m j) := by
          constructor
          · intro h
            simpa only [Fin.val_castAdd, Fin.val_zero, Nat.add_zero, hyj', hv0'] using congrFun h 0
          · intro h; funext l; rw [Fin.eq_zero l]
            simpa only [Fin.val_castAdd, Fin.val_zero, Nat.add_zero, hyj', hv0'] using h
        simp only [h1]
        cases v0 ⟨j.val * 2 + (Fin.natAdd 1 (0 : Fin 1)).val, by omega⟩ <;> simp
      · simp only [↓reduceIte, interp_pinkSpider, xorBits_one, xorBits_two, Fin.cast_refl, id_eq,
          hyj, hv0, hv1]
        cases y j <;> cases w (Fin.castAdd m j) <;> cases w (Fin.natAdd m j) <;> simp
    have hcomp_eq :
        (ctrlElemAddOnesDiag diffMask a).interp =
        (xorRow.comp route).interp * ((keepTarget.tens fanout).comp (copyDupN (1 + m))).interp := by
      simp only [ctrlElemAddOnesDiag, xorRow, route, keepTarget, fanout, interp_comp,
        Matrix.mul_assoc]
    rw [hcomp_eq, Matrix.mul_apply]
    rw [Fintype.sum_equiv (splitBits m m) _
      (fun p ↦ (xorRow.comp route).interp y ((splitBits m m).symm p) *
        ((keepTarget.tens fanout).comp (copyDupN (1 + m))).interp ((splitBits m m).symm p)
          ((splitBits 1 m).symm (fun _ ↦ b, x)))
      (fun w ↦ by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hpair : ∀ (z₁ z₂ : Fin m → Bool),
        (xorRow.comp route).interp y ((splitBits m m).symm (z₁, z₂)) *
          ((keepTarget.tens fanout).comp (copyDupN (1 + m))).interp ((splitBits m m).symm (z₁, z₂))
            ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        (if z₁ = x then
          (∏ j : Fin m, if y j = (if diffMask j then z₁ j ^^ z₂ j else z₁ j) then (1 : ℂ) else 0) *
          ((if ∀ i, z₂ i = false then (1 : ℂ) else 0) +
           (if b = true ∧ (∀ i, x i = true) ∧ (∀ i, z₂ i = true) then a else 0))
        else 0) := by
      intro z₁ z₂
      rw [hxor, hmid]
      have h1 : (fun j : Fin m ↦ (splitBits m m).symm (z₁, z₂) (Fin.castAdd m j)) = z₁ :=
        funext fun j ↦ splitBits_symm_castAdd m m z₁ z₂ j
      have h2 : ∀ j : Fin m, (splitBits m m).symm (z₁, z₂) (Fin.natAdd m j) = z₂ j :=
        fun j ↦ splitBits_symm_natAdd m m z₁ z₂ j
      have h1' : ∀ j : Fin m, (splitBits m m).symm (z₁, z₂) (Fin.castAdd m j) = z₁ j :=
        fun j ↦ splitBits_symm_castAdd m m z₁ z₂ j
      simp_rw [h1, h1', h2]
      by_cases hz1 : z₁ = x
      · simp only [hz1, ↓reduceIte, one_mul]
      · simp only [hz1, ↓reduceIte, zero_mul, mul_zero]
    have hsum1 :
        (∑ z₁ : Fin m → Bool, ∑ z₂ : Fin m → Bool,
          (xorRow.comp route).interp y ((splitBits m m).symm (z₁, z₂)) *
            ((keepTarget.tens fanout).comp (copyDupN (1 + m))).interp
              ((splitBits m m).symm (z₁, z₂)) ((splitBits 1 m).symm (fun _ ↦ b, x))) =
        ∑ z₂ : Fin m → Bool,
          (∏ j : Fin m, if y j = (if diffMask j then x j ^^ z₂ j else x j) then (1 : ℂ) else 0) *
          ((if ∀ i, z₂ i = false then (1 : ℂ) else 0) +
           (if b = true ∧ (∀ i, x i = true) ∧ (∀ i, z₂ i = true) then a else 0)) := by
      trans (∑ z₁ : Fin m → Bool, if z₁ = x then
          ∑ z₂ : Fin m → Bool,
            (∏ j : Fin m,
              if y j = (if diffMask j then z₁ j ^^ z₂ j else z₁ j) then (1 : ℂ) else 0) *
            ((if ∀ i, z₂ i = false then (1 : ℂ) else 0) +
             (if b = true ∧ (∀ i, x i = true) ∧ (∀ i, z₂ i = true) then a else 0))
        else 0)
      · refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        rw [Finset.sum_congr rfl fun z₂ _ ↦ hpair z₁ z₂]
        by_cases hz1 : z₁ = x
        · simp only [hz1, ↓reduceIte]
        · simp only [hz1, ↓reduceIte, Finset.sum_const_zero]
      · rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ _)]
    rw [hsum1]
    have hsplit_sum :
        (∑ z₂ : Fin m → Bool,
          (∏ j : Fin m, if y j = (if diffMask j then x j ^^ z₂ j else x j) then (1 : ℂ) else 0) *
          ((if ∀ i, z₂ i = false then (1 : ℂ) else 0) +
           (if b = true ∧ (∀ i, x i = true) ∧ (∀ i, z₂ i = true) then a else 0))) =
        (∑ z₂ : Fin m → Bool,
          if z₂ = fun _ ↦ false then
            (∏ j : Fin m, if y j = x j then (1 : ℂ) else 0)
          else 0) +
        (∑ z₂ : Fin m → Bool,
          if z₂ = fun _ ↦ true then
            (∏ j : Fin m, if y j = (if diffMask j then !x j else x j) then (1 : ℂ) else 0) *
            (if b = true ∧ ∀ i, x i = true then a else 0)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases hz : z₂ = fun _ ↦ false
        · subst hz
          simp only [implies_true, ↓reduceIte, Bool.xor_false, ite_self, mul_one]
        · have hnot : ¬∀ i, z₂ i = false := fun h ↦ hz (funext h)
          simp only [hz, hnot, ↓reduceIte, mul_zero]
      · by_cases hz : z₂ = fun _ ↦ true
        · subst hz
          simp only [implies_true, and_true, ↓reduceIte, Bool.xor_true]
        · have hnot : ¬∀ i, z₂ i = true := fun h ↦ hz (funext h)
          simp only [hz, hnot, and_false, ↓reduceIte, mul_zero]
    rw [hsplit_sum, Finset.sum_ite_eq' Finset.univ (fun _ ↦ false),
      ite_eq_left (Finset.mem_univ _), Finset.sum_ite_eq' Finset.univ (fun _ ↦ true),
      ite_eq_left (Finset.mem_univ _)]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Finset.prod_const_one]
      · simp only [hyx, ↓reduceIte]
        have hex : ∃ j, y j ≠ x j := by by_contra h; push Not at h; exact hyx (funext h)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    · by_cases hbx : b = true ∧ ∀ i, x i = true
      · rcases hbx with ⟨hb, hx1⟩
        simp only [hb, hx1, true_and, ↓reduceIte, implies_true]
        have hneg : ∀ j : Fin m,
            (if diffMask j = true then false else true) = !diffMask j := fun j ↦ by
          cases diffMask j <;> simp
        simp_rw [Bool.not_true, hneg]
        by_cases hyd : y = fun j ↦ !diffMask j
        · subst hyd; simp only [↓reduceIte, Finset.prod_const_one, one_mul]
        · simp only [hyd, ↓reduceIte]
          have hex : ∃ j, y j ≠ !diffMask j := by by_contra h; push Not at h; exact hyd (funext h)
          rcases hex with ⟨j, hj⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
      · have hnot : ¬(b = true ∧ (∀ i, x i = true) ∧ y = fun j ↦ !diffMask j) :=
          fun h ↦ hbx ⟨h.1, h.2.1⟩
        simp only [hbx, hnot, ↓reduceIte, mul_zero]
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, ctrlElemAddDiag, interp_conjCtrlBitFlip, hones false, Matrix.one_apply]
    have hiff : flipBy s y = flipBy s x ↔ y = x := by
      constructor
      · intro h; rw [← flipBy_involutive s y, ← flipBy_involutive s x, h]
      · intro h; rw [h]
    simp only [hiff, Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
  · ext y x
    rw [interp_applyCtrl1, ctrlElemAddDiag, interp_conjCtrlBitFlip, hones true, elemRowAdd_apply]
    have hiff : flipBy s y = flipBy s x ↔ y = x := by
      constructor
      · intro h; rw [← flipBy_involutive s y, ← flipBy_involutive s x, h]
      · intro h; rw [h]
    have hflip_r : (flipBy s y = fun j ↦ !diffMask j) ↔ y = r := by
      constructor
      · intro h; funext j
        have hj := congrFun h j
        simp only [flipBy, diffMask] at hj
        cases hsj : s j <;> cases hrj : r j <;> cases hyj : y j <;> simp_all
      · intro h; subst h; funext j
        simp only [flipBy, diffMask]
        cases hsj : s j <;> cases hyj : y j <;> simp
    simp only [hiff, true_and, flipBy_eq_ones_iff, hflip_r, and_comm]

/-! ### Universal Controlled Matrix Realisation (Section 4.1) -/

/-- Every diagonal matrix `Matrix.diagonal D : QMatrix m m` is a product of elementary
row-multiplication matrices, hence has a controlled ZXW diagram. -/
theorem exists_controlledMatrix_diagonal {m : ℕ} (D : (Fin m → Bool) → ℂ) :
    ∃ ctrl : ZXWDiag (1 + m) m, IsControlledMatrix (Matrix.diagonal D) ctrl := by
  let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
  let ctrls : Fin (Fintype.card (Fin m → Bool)) → ZXWDiag (1 + m) m :=
    fun i ↦ ctrlElemMulDiag (e i) (D (e i))
  refine ⟨ctrlMatrixProd ctrls, ?_⟩
  have hprod := isControlledMatrix_ctrlMatrixProd
    (fun i ↦ elemRowMul (e i) (D (e i))) ctrls
    (fun i ↦ isControlledMatrix_ctrlElemMulDiag (e i) (D (e i)))
  have heq : (List.ofFn (fun i ↦ elemRowMul (e i) (D (e i)))).prod = Matrix.diagonal D := by
    have hdiag_mul : ∀ (L : List (Fin (Fintype.card (Fin m → Bool)))),
        L.Nodup →
        (L.map (fun i ↦ elemRowMul (e i) (D (e i)))).prod =
        Matrix.diagonal (fun r ↦ if e.symm r ∈ L then D r else 1) := by
      intro L hnd
      induction L with
      | nil =>
        ext y x
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte, Matrix.one_apply,
          Matrix.diagonal_apply]
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2]
        ext y x
        rw [Matrix.mul_diagonal, elemRowMul_apply, Matrix.diagonal_apply]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, List.mem_cons]
          by_cases hya : y = e a
          · subst hya
            simp only [Equiv.symm_apply_apply, true_or, hnd.1, ↓reduceIte, mul_one]
          · have hne : e.symm y ≠ a := fun h ↦ hya (by rw [← h, Equiv.apply_symm_apply])
            simp only [hya, hne, false_or, ↓reduceIte, one_mul]
        · simp only [hyx, ↓reduceIte, zero_mul]
    rw [List.ofFn_eq_map, hdiag_mul (List.finRange _) (List.nodup_finRange _)]
    ext y x
    simp only [List.mem_finRange, ↓reduceIte]
  rw [heq] at hprod
  exact hprod

/-- Section 4.1 (Universal controlled matrix realisation): Every `2^m × 2^m` complex matrix
`M : QMatrix m m` admits a controlled ZXW diagram `ctrl : ZXWDiag (1 + m) m` constructed from
controlled elementary matrices via Proposition 3.3 (`ctrlMatrixProd`). -/
theorem exists_controlledMatrix {m : ℕ} (M : QMatrix m m) :
    ∃ ctrl : ZXWDiag (1 + m) m, IsControlledMatrix M ctrl := by
  have hmul : ∀ {A B : QMatrix m m},
      (∃ cA, IsControlledMatrix A cA) → (∃ cB, IsControlledMatrix B cB) →
      ∃ cAB, IsControlledMatrix (A * B) cAB := by
    rintro A B ⟨cA, hA⟩ ⟨cB, hB⟩
    refine ⟨ctrlMatrixProd ![cA, cB], ?_⟩
    have hp := isControlledMatrix_ctrlMatrixProd ![A, B] ![cA, cB] (fun i ↦ by
      fin_cases i <;> [exact hA; exact hB])
    have hprod : (List.ofFn ![A, B]).prod = A * B := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    rw [hprod] at hp
    exact hp
  have hlist : ∀ (L : List (Matrix.TransvectionStruct (Fin m → Bool) ℂ)),
      ∃ cL, IsControlledMatrix (L.map Matrix.TransvectionStruct.toMatrix).prod cL := by
    intro L
    induction L with
    | nil =>
      refine ⟨ctrlMatrixProd (Fin.elim0 : Fin 0 → ZXWDiag (1 + m) m), ?_⟩
      simpa only [List.map_nil, List.prod_nil, List.ofFn_zero] using
        isControlledMatrix_ctrlMatrixProd (Fin.elim0 : Fin 0 → QMatrix m m) Fin.elim0
          (fun i ↦ Fin.elim0 i)
    | cons t tl ih =>
      rw [List.map_cons, List.prod_cons]
      refine hmul ?_ ih
      refine ⟨ctrlElemAddDiag t.i t.j t.hij t.c, ?_⟩
      simpa only [elemRowAdd, Matrix.TransvectionStruct.toMatrix] using
        isControlledMatrix_ctrlElemAddDiag t.i t.j t.hij t.c
  rcases Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M with
    ⟨L, L', D, hM⟩
  rw [hM]
  exact hmul (hmul (hlist L) (exists_controlledMatrix_diagonal D)) (hlist L')

/-! ### Section 4.2: Wang Normal Form and Controlled State Realisation -/

/-- State vector `QMatrix m 0` with amplitude `a y` on computational basis state `|y⟩`. -/
def stateVec {m : ℕ} (a : (Fin m → Bool) → ℂ) : QMatrix m 0 :=
  Matrix.of fun y _ ↦ a y

theorem stateVec_apply {m : ℕ} (a : (Fin m → Bool) → ℂ) (y : Fin m → Bool) (x : Fin 0 → Bool) :
    stateVec a y x = a y := by
  rfl

/-- Computational basis state `|b⟩ : QMatrix m 0` for bitstring `b : Fin m → Bool`. -/
def basisStateVec {m : ℕ} (b : Fin m → Bool) : QMatrix m 0 :=
  stateVec (fun y ↦ if y = b then 1 else 0)

/-- Single branch of Wang's controlled normal form for computational basis bitstring `b`:
maps `|0⟩ ↦ |0...0⟩` and `|1⟩ ↦ |b⟩`. -/
noncomputable def normalBranchDiag {m : ℕ} (b : Fin m → Bool) : ZXWDiag 1 m :=
  (tensPi (fun j : Fin m ↦
    if b j then ZXWDiag.id else ket0.comp (ZXWDiag.zBox 1 0 1))).comp (ZXWDiag.zBox 1 m 1)

theorem isControlledState_normalBranchDiag {m : ℕ} (b : Fin m → Bool) :
    IsControlledState (basisStateVec b) (normalBranchDiag b) := by
  have hlayer : ∀ (y z : Fin m → Bool),
      (tensPi (fun j : Fin m ↦
        if b j then ZXWDiag.id else ket0.comp (ZXWDiag.zBox 1 0 1))).interp y z =
      ∏ j : Fin m, if y j = (if b j then z j else false) then (1 : ℂ) else 0 := by
    intro y z
    rw [interp_tensPi, qTensorPi_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hbj : b j = true
    · simp only [hbj, ↓reduceIte, interp_id, Matrix.one_apply]
      have hiff : ((fun _ : Fin 1 ↦ y j) = fun _ : Fin 1 ↦ z j) ↔ y j = z j := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext _; exact h
      simp only [hiff]
    · simp only [hbj, Bool.false_eq_true, ↓reduceIte, interp_comp, Matrix.mul_apply]
      have h0 : (∑ u : Fin 0 → Bool,
          ket0.interp (fun _ ↦ y j) u * (ZXWDiag.zBox 1 0 1).interp u (fun _ ↦ z j)) =
          ket0.interp (fun _ ↦ y j) ![] * (ZXWDiag.zBox 1 0 1).interp ![] (fun _ ↦ z j) := by
        rw [Fintype.sum_unique]; rfl
      rw [h0, interp_ket0, interp_zBox, zBoxMatrix_apply]
      cases z j <;> simp [IsEmpty.forall_iff]
  rw [isControlledState_iff]
  constructor
  · ext y x
    rw [interp_comp_ket0, normalBranchDiag, interp_comp, Matrix.mul_apply]
    have hzb : ∀ z : Fin m → Bool,
        (ZXWDiag.zBox 1 m 1).interp z (fun _ ↦ false) = if z = fun _ ↦ false then 1 else 0 := by
      intro z
      rw [interp_zBox, zBoxMatrix_apply]
      by_cases hz : z = fun _ ↦ false
      · subst hz; simp
      · have hnot : ¬∀ i, z i = false := fun h ↦ hz (funext h)
        simp [hz, hnot]
    simp_rw [hzb, hlayer]
    have ht : ∀ z : Fin m → Bool,
        (∏ j : Fin m, if y j = (if b j then z j else false) then (1 : ℂ) else 0) *
          (if z = fun _ ↦ false then 1 else 0) =
        if z = fun _ ↦ false then
          ∏ j : Fin m, if y j = false then (1 : ℂ) else 0
        else 0 := fun z ↦ by
      by_cases hz : z = fun _ ↦ false
      · subst hz; simp only [ite_self, ↓reduceIte, mul_one]
      · simp only [hz, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun z _ ↦ ht z, Finset.sum_ite_eq' Finset.univ (fun _ ↦ false),
      ite_eq_left (Finset.mem_univ _), interp_ket0N]
    by_cases hy : ∀ j, y j = false
    · simp only [hy, implies_true, ↓reduceIte, Finset.prod_const_one]
    · simp only [hy, ↓reduceIte]
      push Not at hy
      rcases hy with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  · ext y x
    rw [interp_comp_ket1, normalBranchDiag, interp_comp, Matrix.mul_apply]
    have hzb : ∀ z : Fin m → Bool,
        (ZXWDiag.zBox 1 m 1).interp z (fun _ ↦ true) = if z = fun _ ↦ true then 1 else 0 := by
      intro z
      rw [interp_zBox, zBoxMatrix_apply]
      by_cases hz : z = fun _ ↦ true
      · subst hz; simp
      · have hnot : ¬∀ i, z i = true := fun h ↦ hz (funext h)
        simp [hz, hnot]
    simp_rw [hzb, hlayer]
    have ht : ∀ z : Fin m → Bool,
        (∏ j : Fin m, if y j = (if b j then z j else false) then (1 : ℂ) else 0) *
          (if z = fun _ ↦ true then 1 else 0) =
        if z = fun _ ↦ true then
          ∏ j : Fin m, if y j = b j then (1 : ℂ) else 0
        else 0 := fun z ↦ by
      by_cases hz : z = fun _ ↦ true
      · subst hz
        simp only [↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases b j <;> simp
      · simp only [hz, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun z _ ↦ ht z, Finset.sum_ite_eq' Finset.univ (fun _ ↦ true),
      ite_eq_left (Finset.mem_univ _), basisStateVec, stateVec_apply]
    by_cases hyb : y = b
    · subst hyb; simp only [↓reduceIte, Finset.prod_const_one]
    · simp only [hyb, ↓reduceIte]
      have hex : ∃ j, y j ≠ b j := by by_contra h; push Not at h; exact hyb (funext h)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Section 4.2, Proposition (Controlled normal form): Controlled state diagram for an arbitrary
`2^m`-dimensional vector `a : (Fin m → Bool) → ℂ`, built via `ctrlStateSum` over all `2^m` basis
branches `normalBranchDiag`. -/
noncomputable def ctrlNormalFormDiag {m : ℕ} (a : (Fin m → Bool) → ℂ) : ZXWDiag 1 m :=
  let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
  ctrlStateSum (fun k ↦ a (e k)) (fun k ↦ normalBranchDiag (e k))

/-- Section 4.2, Proposition (Controlled normal form): `ctrlNormalFormDiag a` is a controlled state
for `stateVec a`. -/
theorem isControlledState_ctrlNormalFormDiag {m : ℕ} (a : (Fin m → Bool) → ℂ) :
    IsControlledState (stateVec a) (ctrlNormalFormDiag a) := by
  let e : Fin (Fintype.card (Fin m → Bool)) ≃ (Fin m → Bool) := (Fintype.equivFin _).symm
  have hsum := isControlledState_ctrlStateSum
    (fun k ↦ a (e k)) (fun k ↦ basisStateVec (e k)) (fun k ↦ normalBranchDiag (e k))
    (fun k ↦ isControlledState_normalBranchDiag (e k))
  have hvec : (∑ k : Fin (Fintype.card (Fin m → Bool)), a (e k) • basisStateVec (e k)) =
      stateVec a := by
    ext y x
    rw [Matrix.sum_apply, stateVec_apply]
    have ht : ∀ k : Fin (Fintype.card (Fin m → Bool)),
        (a (e k) • basisStateVec (e k)) y x = if k = e.symm y then a y else 0 := fun k ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, basisStateVec, stateVec_apply]
      by_cases hk : k = e.symm y
      · subst hk; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      · have hne : y ≠ e k := fun h ↦ hk ((Equiv.symm_apply_eq e).mpr h).symm
        simp only [hk, hne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ ht k, Finset.sum_ite_eq' Finset.univ (e.symm y),
      ite_eq_left (Finset.mem_univ _)]
  rw [hvec] at hsum
  exact hsum

/-- Wang normal form diagram (`0 → m`) for a `2^m`-dimensional state vector
`a : (Fin m → Bool) → ℂ`, obtained by plugging `|1⟩` into `ctrlNormalFormDiag a`. -/
noncomputable def normalFormDiag {m : ℕ} (a : (Fin m → Bool) → ℂ) : ZXWDiag 0 m :=
  (ctrlNormalFormDiag a).comp ket1

/-- Exact semantics of Wang's normal form diagram: `⟦normalFormDiag a⟧ = stateVec a`. -/
theorem interp_normalFormDiag {m : ℕ} (a : (Fin m → Bool) → ℂ) :
    (normalFormDiag a).interp = stateVec a :=
  (isControlledState_ctrlNormalFormDiag a).comp_ket1

/-- Two controlled states for the same vector `V` have identical semantic matrices. -/
theorem controlledState_interp_eq {m : ℕ} {V : QMatrix m 0} {d₁ d₂ : ZXWDiag 1 m}
    (h₁ : IsControlledState V d₁) (h₂ : IsControlledState V d₂) :
    d₁.interp = d₂.interp := by
  ext y x
  cases hx : x 0
  · have hx' : x = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i]; exact hx
    subst hx'
    rw [← interp_comp_ket0 d₁ y ![], ← interp_comp_ket0 d₂ y ![], h₁.comp_ket0, h₂.comp_ket0]
  · have hx' : x = fun _ ↦ true := funext fun i ↦ by rw [Fin.eq_zero i]; exact hx
    subst hx'
    rw [← interp_comp_ket1 d₁ y ![], ← interp_comp_ket1 d₂ y ![], h₁.comp_ket1, h₂.comp_ket1]

/-- Section 4.2, Proposition (, general `k`-term controlled form):
the controlled linear combination of `k` controlled normal forms equals the controlled normal form
of the linear combination of amplitude vectors. -/
theorem interp_ctrlNormalFormDiag_linear_comb {k m : ℕ} (c : Fin k → ℂ)
    (a : Fin k → (Fin m → Bool) → ℂ) :
    (ctrlStateSum c (fun i ↦ ctrlNormalFormDiag (a i))).interp =
      (ctrlNormalFormDiag (fun y ↦ ∑ i : Fin k, c i * a i y)).interp := by
  have h1 := isControlledState_ctrlStateSum c (fun i ↦ stateVec (a i))
    (fun i ↦ ctrlNormalFormDiag (a i)) (fun i ↦ isControlledState_ctrlNormalFormDiag (a i))
  have h2 := isControlledState_ctrlNormalFormDiag (fun y ↦ ∑ i : Fin k, c i * a i y)
  have hvec : (∑ i : Fin k, c i • stateVec (a i)) =
      stateVec (fun y ↦ ∑ i : Fin k, c i * a i y) := by
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, stateVec_apply]
  rw [hvec] at h1
  exact controlledState_interp_eq h1 h2

/-- Section 4.2, Proposition (, 2-term normal-form sum):
a linear combination `α • |Ψ_a⟩ + β • |Ψ_b⟩` of two normal-form states via `ctrlStateSum` equals
the normal-form diagram `normalFormDiag (fun y ↦ α * a y + β * b y)`. -/
theorem interp_normalFormDiag_two_sum {m : ℕ} (α β : ℂ) (a b : (Fin m → Bool) → ℂ) :
    ((ctrlStateSum ![α, β] ![ctrlNormalFormDiag a, ctrlNormalFormDiag b]).comp ket1).interp =
      (normalFormDiag (fun y ↦ α * a y + β * b y)).interp := by
  have h := interp_ctrlNormalFormDiag_linear_comb ![α, β] ![a, b]
  have hf : (fun i : Fin 2 ↦ ctrlNormalFormDiag (![a, b] i)) =
      ![ctrlNormalFormDiag a, ctrlNormalFormDiag b] := by
    funext i; fin_cases i <;> rfl
  have hsum : (fun y ↦ ∑ i : Fin 2, ![α, β] i * ![a, b] i y) =
      fun y ↦ α * a y + β * b y := by
    funext y; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hf, hsum] at h
  simp only [normalFormDiag, interp_comp, h]

/-- Joint non-vacuity witness for Section 4.1: explicit nontrivial non-diagonal matrix
realized as a controlled ZXW diagram. -/
theorem exists_controlledMatrix_pauliX_witness :
    ∃ ctrl : ZXWDiag (1 + 1) 1,
      IsControlledMatrix pauliXDiag.interp ctrl ∧ pauliXDiag.interp ≠ (1 : QMatrix 1 1) := by
  rcases exists_controlledMatrix pauliXDiag.interp with ⟨ctrl, hctrl⟩
  refine ⟨ctrl, hctrl, ?_⟩
  intro h
  have h01 := congrFun (congrFun h (fun _ ↦ false)) (fun _ ↦ true)
  rw [interp_pauliXDiag, Matrix.one_apply] at h01
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun heq ↦
    Bool.false_ne_true (congrFun heq 0)
  simp only [Bool.not_true, ↓reduceIte, hne] at h01
  exact one_ne_zero h01

end ZXWDiag

end Papers.arxiv_2212_04462
