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

public import Papers.arxiv_2212_04462.Realisation

import Mathlib.Tactic.FinCases

/-!
# Controlled Elementary Row-Switching Matrix in ZXW Calculus (Section 4.1)

This module completes Section 4.1, Proposition (Row switching) of `arXiv:2212.04462` by
constructing the single-`andGate` controlled elementary row-switching diagram `ctrlElemSwapDiag`
for arbitrary distinct basis states `r ≠ s : Fin m → Bool`, proving
`IsControlledMatrix (elemRowSwap r s) (ctrlElemSwapDiag r s hrs)`.

## Main definitions

- `ZXWDiag.elemRowSwap`: elementary row-switching matrix swapping rows `r` and `s`.
- `ZXWDiag.cnotFanoutDiag`, `ZXWDiag.ctrlMultiXDiag`: multi-target CNOT fanout and
  multi-controlled-`X` (`andGate`-based) building blocks.
- `ZXWDiag.ctrlElemSwapDiag`: Section 4.1 controlled row-switching diagram.

## Main results

- `ZXWDiag.isControlledMatrix_ctrlElemSwapDiag`: Section 4.1 Proposition (controlled row
  switching).
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Elementary row switching matrix: swaps rows `r` and `s` and fixes all other rows. -/
def elemRowSwap {m : ℕ} (r s : Fin m → Bool) : QMatrix m m :=
  Matrix.of fun y x ↦ if y = Equiv.swap r s x then 1 else 0

theorem elemRowSwap_apply {m : ℕ} (r s : Fin m → Bool) (y x : Fin m → Bool) :
    elemRowSwap r s y x = if y = Equiv.swap r s x then 1 else 0 := by
  rfl

private theorem exists_diff_of_ne {m : ℕ} {r s : Fin m → Bool} (hrs : r ≠ s) :
    ∃ j : Fin m, r j ≠ s j := by
  by_contra hall; push Not at hall; exact hrs (funext hall)

private noncomputable def moveFirstPerm (m : ℕ) (hm0 : 0 < m) : Equiv.Perm (Fin (m + m)) :=
  Equiv.ofBijective (fun p : Fin (m + m) ↦
    if hp : p.val = 0 then ⟨0, by omega⟩
    else if hp2 : p.val ≤ m then ⟨m + (p.val - 1), by omega⟩
    else ⟨p.val - m, by omega⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;>
          (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)))

/-- Multi-target CNOT fanout from source wire `j₀` to all wires `j ≠ j₀` with `mask j = true`:
maps `|x⟩` to `|fun j ↦ if j ≠ j₀ ∧ mask j then x j ^^ x j₀ else x j⟩`. Involutive. -/
noncomputable def cnotFanoutDiag {m : ℕ} (j₀ : Fin m) (mask : Fin m → Bool) : ZXWDiag m m :=
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  let toFront : Equiv.Perm (Fin m) := Equiv.swap j₀ ⟨0, hm0⟩
  let copy0 : ZXWDiag m (m + m) :=
    ((ZXWDiag.zBox 1 (1 + m) 1).tens (idN (m - 1))).cast (by omega) (by omega)
  let route : ZXWDiag (m + m) (m * 2) :=
    (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
  let xorLayer : ZXWDiag (m * 2) m :=
    (tensPiRect (fun k : Fin m ↦
      if k.val = 0 then (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)
      else if mask (toFront.symm k) then pinkSpider 2 1 false
      else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
      rfl (Nat.mul_one m)
  (permDiag toFront.symm).comp
    (xorLayer.comp (route.comp ((permDiag (moveFirstPerm m hm0)).comp
      (copy0.comp (permDiag toFront)))))

/-- Bitwise action of `cnotFanoutDiag j₀ mask`. -/
def fanoutBits {m : ℕ} (j₀ : Fin m) (mask x : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if j ≠ j₀ ∧ mask j = true then x j ^^ x j₀ else x j

theorem fanoutBits_involutive {m : ℕ} (j₀ : Fin m) (mask x : Fin m → Bool) :
    fanoutBits j₀ mask (fanoutBits j₀ mask x) = x := by
  funext j
  simp only [fanoutBits]
  by_cases hj : j ≠ j₀ ∧ mask j = true
  · have h0 : ¬(j₀ ≠ j₀ ∧ mask j₀ = true) := fun h ↦ h.1 rfl
    rw [ite_eq_left hj, ite_eq_right h0, ite_eq_left hj]
    cases x j <;> cases x j₀ <;> rfl
  · simp only [hj, ↓reduceIte]

theorem interp_cnotFanoutDiag {m : ℕ} (j₀ : Fin m) (mask : Fin m → Bool) (y x : Fin m → Bool) :
    (cnotFanoutDiag j₀ mask).interp y x = if y = fanoutBits j₀ mask x then 1 else 0 := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  let toFront : Equiv.Perm (Fin m) := Equiv.swap j₀ ⟨0, hm0⟩
  let copy0 : ZXWDiag m (m + m) :=
    ((ZXWDiag.zBox 1 (1 + m) 1).tens (idN (m - 1))).cast (by omega) (by omega)
  let σ : Equiv.Perm (Fin (m + m)) := moveFirstPerm m hm0
  let route : ZXWDiag (m + m) (m * 2) :=
    (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
  let xorLayer : ZXWDiag (m * 2) m :=
    (tensPiRect (fun k : Fin m ↦
      if k.val = 0 then (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)
      else if mask (toFront.symm k) then pinkSpider 2 1 false
      else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
      rfl (Nat.mul_one m)
  rw [show cnotFanoutDiag j₀ mask =
    (permDiag toFront.symm).comp (xorLayer.comp (route.comp
      ((permDiag σ).comp (copy0.comp (permDiag toFront))))) from rfl]
  rw [interp_permDiag_comp]
  let x' : Fin m → Bool := x ∘ toFront.symm
  let y' : Fin m → Bool := y ∘ toFront.symm
  let w0 : Fin (m + m) → Bool := (splitBits m m).symm (x', fun _ ↦ x' ⟨0, hm0⟩)
  have hcopy : ∀ w : Fin (m + m) → Bool,
      ((permDiag σ).comp (copy0.comp (permDiag toFront))).interp w x =
      if w = w0 then 1 else 0 := by
    intro w
    rw [interp_permDiag_comp, interp_comp_permDiag]
    rw [show copy0 = ((ZXWDiag.zBox 1 (1 + m) 1).tens (idN (m - 1))).cast (by omega) (by omega)
      from rfl, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
      interp_idN, Matrix.one_apply]
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp only [σ, moveFirstPerm, Equiv.ofBijective_apply, ↓reduceDIte]
    have hσ1 : ∀ i : Fin m, σ ⟨1 + i.val, by omega⟩ = Fin.natAdd m i := fun i ↦ by
      have hne0 : ¬(1 + i.val = 0) := by omega
      have hle : 1 + i.val ≤ m := by omega
      simp only [σ, moveFirstPerm, Equiv.ofBijective_apply, hne0, hle, ↓reduceDIte]
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hσ2 : ∀ j : Fin (m - 1), σ ⟨1 + m + j.val, by omega⟩ = ⟨1 + j.val, by omega⟩ := fun j ↦ by
      have hne0 : ¬(1 + m + j.val = 0) := by omega
      have hle : ¬(1 + m + j.val ≤ m) := by omega
      simp only [σ, moveFirstPerm, Equiv.ofBijective_apply, hne0, hle, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    have hzL : ∀ (c : Bool),
        (∀ i : Fin (1 + m),
          (w ∘ σ) (Fin.cast (by omega) (Fin.castAdd (m - 1) i)) = c) ↔
        w ⟨0, by omega⟩ = c ∧ ∀ i : Fin m, w (Fin.natAdd m i) = c := fun c ↦ by
      constructor
      · intro h
        refine ⟨?_, fun i ↦ ?_⟩
        · have := h ⟨0, by omega⟩
          simp only [Function.comp_apply] at this
          have hidx : Fin.cast (by omega) (Fin.castAdd (m - 1) (⟨0, by omega⟩ : Fin (1 + m))) =
              (⟨0, by omega⟩ : Fin (m + m)) := Fin.ext (by simp)
          rw [hidx, hσ0] at this; exact this
        · have := h ⟨1 + i.val, by omega⟩
          simp only [Function.comp_apply] at this
          have hidx : Fin.cast (by omega)
              (Fin.castAdd (m - 1) (⟨1 + i.val, by omega⟩ : Fin (1 + m))) =
              (⟨1 + i.val, by omega⟩ : Fin (m + m)) := Fin.ext (by simp)
          rw [hidx, hσ1 i] at this; exact this
      · rintro ⟨h0, hm⟩ i
        simp only [Function.comp_apply]
        by_cases hi : i.val = 0
        · have hidx : Fin.cast (by omega) (Fin.castAdd (m - 1) i) =
              (⟨0, by omega⟩ : Fin (m + m)) := Fin.ext (by simp [hi])
          rw [hidx, hσ0]; exact h0
        · have hidx : Fin.cast (by omega) (Fin.castAdd (m - 1) i) =
              (⟨1 + (i.val - 1), by omega⟩ : Fin (m + m)) := Fin.ext (by simp; omega)
          rw [hidx, hσ1 ⟨i.val - 1, by omega⟩]; exact hm ⟨i.val - 1, by omega⟩
    have hx0_eq :
        (∀ j : Fin 1, x' (Fin.cast (by omega) (Fin.castAdd (m - 1) j)) = false) ↔
        x' ⟨0, hm0⟩ = false := by
      simp only [Fin.forall_fin_one]
      have hidx : Fin.cast (by omega) (Fin.castAdd (m - 1) (0 : Fin 1)) = ⟨0, hm0⟩ :=
        Fin.ext (by simp)
      rw [hidx]
    have hx0_eq' :
        (∀ j : Fin 1, x' (Fin.cast (by omega) (Fin.castAdd (m - 1) j)) = true) ↔
        x' ⟨0, hm0⟩ = true := by
      simp only [Fin.forall_fin_one]
      have hidx : Fin.cast (by omega) (Fin.castAdd (m - 1) (0 : Fin 1)) = ⟨0, hm0⟩ :=
        Fin.ext (by simp)
      rw [hidx]
    have htail :
        ((fun j : Fin (m - 1) ↦ (w ∘ σ) (Fin.cast (by omega) (Fin.natAdd (1 + m) j))) =
          fun j : Fin (m - 1) ↦ x' (Fin.cast (by omega) (Fin.natAdd 1 j))) ↔
        ∀ j : Fin (m - 1), w ⟨1 + j.val, by omega⟩ = x' ⟨1 + j.val, by omega⟩ := by
      constructor
      · intro h j
        have := congrFun h j
        simp only [Function.comp_apply] at this
        have h1 : Fin.cast (by omega) (Fin.natAdd (1 + m) j) =
            (⟨1 + m + j.val, by omega⟩ : Fin (m + m)) := Fin.ext (by simp)
        have h2 : Fin.cast (by omega) (Fin.natAdd 1 j) = (⟨1 + j.val, by omega⟩ : Fin m) :=
          Fin.ext (by simp)
        rw [h1, hσ2 j, h2] at this; exact this
      · intro h; funext j
        simp only [Function.comp_apply]
        have h1 : Fin.cast (by omega) (Fin.natAdd (1 + m) j) =
            (⟨1 + m + j.val, by omega⟩ : Fin (m + m)) := Fin.ext (by simp)
        have h2 : Fin.cast (by omega) (Fin.natAdd 1 j) = (⟨1 + j.val, by omega⟩ : Fin m) :=
          Fin.ext (by simp)
        rw [h1, hσ2 j, h2]; exact h j
    have hw_iff : (w = w0) ↔
        w ⟨0, by omega⟩ = x' ⟨0, hm0⟩ ∧
        (∀ i : Fin m, w (Fin.natAdd m i) = x' ⟨0, hm0⟩) ∧
        (∀ j : Fin (m - 1), w ⟨1 + j.val, by omega⟩ = x' ⟨1 + j.val, by omega⟩) := by
      constructor
      · intro h; subst h
        refine ⟨?_, fun i ↦ splitBits_symm_natAdd m m x' _ i, fun j ↦ ?_⟩
        · have h0 : (⟨0, by omega⟩ : Fin (m + m)) = Fin.castAdd m ⟨0, hm0⟩ := Fin.ext rfl
          dsimp only [w0]; rw [h0, splitBits_symm_castAdd]
        · have hj : (⟨1 + j.val, by omega⟩ : Fin (m + m)) = Fin.castAdd m ⟨1 + j.val, by omega⟩ :=
            Fin.ext rfl
          dsimp only [w0]; rw [hj, splitBits_symm_castAdd]
      · rintro ⟨h0, hm, ht⟩
        apply (splitBits m m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, hm0⟩ := Fin.ext hi
            subst hi0; exact h0
          · have hj : Fin.castAdd m i = (⟨1 + (i.val - 1), by omega⟩ : Fin (m + m)) :=
              Fin.ext (by simp; omega)
            rw [hj, ht ⟨i.val - 1, by omega⟩]
            congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [splitBits_snd]; exact hm i
    have hx'f : (∀ j : Fin 1, (x ∘ toFront.symm) (Fin.cast (by omega) (Fin.castAdd (m - 1) j)) =
        false) ↔ x' ⟨0, hm0⟩ = false := hx0_eq
    have hx't : (∀ j : Fin 1, (x ∘ toFront.symm) (Fin.cast (by omega) (Fin.castAdd (m - 1) j)) =
        true) ↔ x' ⟨0, hm0⟩ = true := hx0_eq'
    have htail' :
        ((fun j : Fin (m - 1) ↦ (w ∘ σ) (Fin.cast (by omega) (Fin.natAdd (1 + m) j))) =
          fun j : Fin (m - 1) ↦ (x ∘ toFront.symm) (Fin.cast (by omega) (Fin.natAdd 1 j))) ↔
        ∀ j : Fin (m - 1), w ⟨1 + j.val, by omega⟩ = x' ⟨1 + j.val, by omega⟩ := htail
    simp only [hzL false, hzL true, hx'f, hx't, htail']
    by_cases hw : w = w0
    · rcases hw_iff.mp hw with ⟨h0, hm, ht⟩
      cases hx0 : x' ⟨0, hm0⟩
      · simp only [h0, hm, ht, hx0, implies_true, and_self, Bool.false_eq_true, and_false,
          ↓reduceIte, add_zero, mul_one]
        simp only [hw, ↓reduceIte]
      · simp only [h0, hm, ht, hx0, implies_true, and_self, Bool.true_eq_false, and_false,
          ↓reduceIte, zero_add, mul_one]
        simp only [hw, ↓reduceIte]
    · simp only [hw, ↓reduceIte]
      cases hx0 : x' ⟨0, hm0⟩
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_zero, and_true]
        by_cases h1 : w ⟨0, by omega⟩ = false ∧ ∀ i : Fin m, w (Fin.natAdd m i) = false
        · have h2 : ¬∀ j : Fin (m - 1), w ⟨1 + j.val, by omega⟩ = x' ⟨1 + j.val, by omega⟩ :=
            fun h2 ↦ hw (hw_iff.mpr ⟨by rw [hx0]; exact h1.1,
              fun i ↦ by rw [hx0]; exact h1.2 i, h2⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte, zero_add, and_true]
        by_cases h1 : w ⟨0, by omega⟩ = true ∧ ∀ i : Fin m, w (Fin.natAdd m i) = true
        · have h2 : ¬∀ j : Fin (m - 1), w ⟨1 + j.val, by omega⟩ = x' ⟨1 + j.val, by omega⟩ :=
            fun h2 ↦ hw (hw_iff.mpr ⟨by rw [hx0]; exact h1.1,
              fun i ↦ by rw [hx0]; exact h1.2 i, h2⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
  have hcomp_eq :
      (xorLayer.comp (route.comp ((permDiag σ).comp (copy0.comp (permDiag toFront))))).interp =
      (xorLayer.comp route).interp *
        ((permDiag σ).comp (copy0.comp (permDiag toFront))).interp := by
    simp only [interp_comp, Matrix.mul_assoc]
  rw [hcomp_eq, Matrix.mul_apply]
  simp_rw [hcopy]
  have ht : ∀ w : Fin (m + m) → Bool,
      (xorLayer.comp route).interp y' w * (if w = w0 then 1 else 0) =
      if w = w0 then (xorLayer.comp route).interp y' w0 else 0 := fun w ↦ by
    by_cases hw : w = w0 <;> simp [hw]
  rw [Finset.sum_congr rfl fun w _ ↦ ht w, Finset.sum_ite_eq' Finset.univ w0,
    ite_eq_left (Finset.mem_univ _)]
  rw [interp_comp, Matrix.mul_apply]
  let v0 : Fin (m * 2) → Bool := fun p ↦
    w0 ((interleaveEquiv m).symm (Fin.cast (Nat.mul_two m) p))
  have hrt : ∀ v : Fin (m * 2) → Bool, route.interp v w0 = if v = v0 then 1 else 0 := by
    intro v
    rw [show route = (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm from rfl,
      interp_cast, qCast_apply, interp_permDiag]
    simp only [Fin.cast_refl, id_eq]
    have hiff : ((fun i : Fin (m + m) ↦ v (Fin.cast (Nat.mul_two m).symm i)) ∘
        interleaveEquiv m = w0) ↔ v = v0 := by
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
  have htv : ∀ v : Fin (m * 2) → Bool,
      xorLayer.interp y' v * (if v = v0 then 1 else 0) =
      if v = v0 then xorLayer.interp y' v0 else 0 := fun v ↦ by
    by_cases hv : v = v0 <;> simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ htv v, Finset.sum_ite_eq' Finset.univ v0,
    ite_eq_left (Finset.mem_univ _)]
  rw [show xorLayer = (tensPiRect (fun k : Fin m ↦
      if k.val = 0 then (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)
      else if mask (toFront.symm k) then pinkSpider 2 1 false
      else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1))).cast
      rfl (Nat.mul_one m) from rfl, interp_cast, qCast_apply, interp_tensPiRect]
  have heach : ∀ k : Fin m,
      (if k.val = 0 then (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)
       else if mask (toFront.symm k) = true then pinkSpider 2 1 false
       else (ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)).interp
        (fun j : Fin 1 ↦ y' (Fin.cast (Nat.mul_one m) ⟨k.val * 1 + j.val, by omega⟩))
        (fun j : Fin 2 ↦ v0 (Fin.cast rfl ⟨k.val * 2 + j.val, by omega⟩)) =
      if y' k = (if k.val ≠ 0 ∧ mask (toFront.symm k) = true then x' k ^^ x' ⟨0, hm0⟩ else x' k)
      then (1 : ℂ) else 0 := by
    intro k
    have hv0 : v0 ⟨k.val * 2 + (0 : Fin 2).val, by omega⟩ = x' k := by
      simp only [v0]
      have hval : (interleaveEquiv m) (Fin.castAdd m k) =
          Fin.cast (Nat.mul_two m) ⟨k.val * 2 + (0 : Fin 2).val, by omega⟩ :=
        Fin.ext (by
          rw [interleaveEquiv_castAdd]
          simp only [Fin.val_cast, Fin.val_zero, Nat.add_zero]
          omega)
      rw [← hval, Equiv.symm_apply_apply]
      exact splitBits_symm_castAdd m m x' _ k
    have hv1 : v0 ⟨k.val * 2 + (1 : Fin 2).val, by omega⟩ = x' ⟨0, hm0⟩ := by
      simp only [v0]
      have hval : (interleaveEquiv m) (Fin.natAdd m k) =
          Fin.cast (Nat.mul_two m) ⟨k.val * 2 + (1 : Fin 2).val, by omega⟩ :=
        Fin.ext (by
          rw [interleaveEquiv_natAdd]
          simp only [Fin.val_cast, Fin.val_one]
          omega)
      rw [← hval, Equiv.symm_apply_apply]
      exact splitBits_symm_natAdd m m x' _ k
    have hyk : y' (Fin.cast (Nat.mul_one m) ⟨k.val * 1 + (0 : Fin 1).val, by omega⟩) = y' k := by
      congr 1; exact Fin.ext (by simp only [Fin.val_cast, Nat.mul_one, Fin.val_zero, Nat.add_zero])
    have hid_branch :
        ((ZXWDiag.id.tens (ZXWDiag.zBox 1 0 1)).cast rfl (Nat.add_zero 1)).interp
          (fun j : Fin 1 ↦ y' (Fin.cast (Nat.mul_one m) ⟨k.val * 1 + j.val, by omega⟩))
          (fun j : Fin 2 ↦ v0 (Fin.cast rfl ⟨k.val * 2 + j.val, by omega⟩)) =
        if y' k = x' k then (1 : ℂ) else 0 := by
      rw [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_id, Matrix.one_apply,
        interp_zBox, zBoxMatrix_apply]
      simp only [Fin.cast_refl, id_eq]
      have hv0' : v0 ⟨k.val * 2, by omega⟩ = x' k := by
        simpa only [Fin.val_zero, Nat.add_zero] using hv0
      have hyk' : y' (Fin.cast (Nat.mul_one m) ⟨k.val * 1, by omega⟩) = y' k := by
        simpa only [Fin.val_zero, Nat.add_zero] using hyk
      have h1 :
          ((fun l : Fin 1 ↦ y' (Fin.cast (Nat.mul_one m)
              ⟨k.val * 1 + (Fin.castAdd 0 l).val, by omega⟩)) =
            fun l : Fin 1 ↦ v0 ⟨k.val * 2 + (Fin.castAdd 1 l).val, by omega⟩) ↔
          y' k = x' k := by
        constructor
        · intro h
          simpa only [Fin.val_castAdd, Fin.val_zero, Nat.add_zero, hyk', hv0'] using
            congrFun h 0
        · intro h; funext l; rw [Fin.eq_zero l]
          simpa only [Fin.val_castAdd, Fin.val_zero, Nat.add_zero, hyk', hv0'] using h
      simp only [h1]
      simp only [IsEmpty.forall_iff, true_and, Fin.forall_fin_one]
      cases v0 ⟨k.val * 2 + (Fin.natAdd 1 (0 : Fin 1)).val, by omega⟩ <;> simp
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, hid_branch]
      simp only [hk0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    · rw [ite_eq_right hk0]
      by_cases hmk : mask (toFront.symm k) = true
      · simp only [hk0, ne_eq, not_false_eq_true, true_and, hmk, ↓reduceIte, interp_pinkSpider,
          xorBits_one, xorBits_two, Fin.cast_refl, id_eq, hyk, hv0, hv1]
        cases y' k <;> cases x' k <;> cases x' ⟨0, hm0⟩ <;> simp
      · simp only [hk0, ne_eq, not_false_eq_true, true_and, hmk]
        exact hid_branch
  simp_rw [heach]
  have hiff : (y = fanoutBits j₀ mask x) ↔
      ∀ k : Fin m,
        y' k = (if k.val ≠ 0 ∧ mask (toFront.symm k) = true
                then x' k ^^ x' ⟨0, hm0⟩ else x' k) := by
    have hx0' : x (toFront.symm ⟨0, hm0⟩) = x j₀ := by
      simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
    constructor
    · intro h; subst h; intro k
      simp only [y', x', Function.comp_apply, fanoutBits, hx0']
      have hne_iff : (toFront.symm k ≠ j₀) ↔ k.val ≠ 0 := by
        constructor
        · intro hne hk0
          apply hne
          have hk : k = ⟨0, hm0⟩ := Fin.ext hk0
          rw [hk]; simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
        · intro hne heq
          apply hne
          have hk : k = toFront j₀ := (Equiv.symm_apply_eq toFront).mp heq
          rw [hk]; simp only [toFront, Equiv.swap_apply_left]
      simp only [hne_iff]
    · intro h; funext j
      have hk := h (toFront j)
      simp only [y', x', Function.comp_apply, Equiv.symm_apply_apply, hx0'] at hk
      have hne_iff : ((toFront j).val ≠ 0) ↔ j ≠ j₀ := by
        constructor
        · intro hne heq; subst heq; apply hne
          simp only [toFront, Equiv.swap_apply_left]
        · intro hne h0
          apply hne
          have h1 : toFront j = ⟨0, hm0⟩ := Fin.ext h0
          have h2 : j = toFront.symm ⟨0, hm0⟩ := (Equiv.eq_symm_apply toFront).mpr h1
          rw [h2]; simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
      simpa only [hne_iff, fanoutBits] using hk
  by_cases hy : y = fanoutBits j₀ mask x
  · simp only [hy, hiff.mp hy, ↓reduceIte, Finset.prod_const_one]
  · simp only [hy, ↓reduceIte]
    have hnot := mt hiff.mpr hy
    push Not at hnot
    rcases hnot with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private noncomputable def splitAndPerm (m : ℕ) (hm0 : 0 < m) :
    Equiv.Perm (Fin ((1 + m) + (1 + m))) :=
  Equiv.ofBijective (fun p : Fin ((1 + m) + (1 + m)) ↦
    if h0 : p.val = 0 then ⟨m + 1, by omega⟩
    else if h1 : p.val < 1 + m then ⟨p.val - 1, by omega⟩
    else if h2 : p.val = 1 + m then ⟨m + 2, by omega⟩
    else if h3 : p.val = 2 + m then ⟨m, by omega⟩
    else ⟨p.val, by omega⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;>
          (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)))

private noncomputable def xorTargetPerm (m : ℕ) (hm0 : 0 < m) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p : Fin (m + 1) ↦
    if h0 : p.val = 0 then ⟨0, by omega⟩
    else if h1 : p.val = m then ⟨1, by omega⟩
    else ⟨p.val + 1, by omega⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab <;>
          (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)))

/-- Multi-controlled `X` gate on target wire `j₀` controlled by leading control wire `0` and all
other `m - 1` target wires (`andGate m` feeding `pinkSpider 2 1 false` on wire `j₀`). -/
noncomputable def ctrlMultiXDiag {m : ℕ} (j₀ : Fin m) : ZXWDiag (1 + m) m :=
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  let toFront : Equiv.Perm (Fin m) := Equiv.swap j₀ ⟨0, hm0⟩
  let moveTarget : ZXWDiag (1 + m) (1 + m) := ZXWDiag.id.tens (permDiag toFront)
  let discard2 : ZXWDiag 2 0 := (ZXWDiag.zBox 1 0 1).tens (ZXWDiag.zBox 1 0 1)
  let body : ZXWDiag ((1 + m) + (1 + m)) (m + 1) :=
    ((idN m).tens (discard2.tens (andGate m))).cast (by omega) (by omega)
  let splitAnd : ZXWDiag (1 + m) (m + 1) :=
    body.comp ((permDiag (splitAndPerm m hm0)).comp (copyDupN (1 + m)))
  let xorTarget : ZXWDiag (m + 1) m :=
    (((pinkSpider 2 1 false).tens (idN (m - 1))).cast (by omega) (by omega)).comp
      (permDiag (xorTargetPerm m hm0))
  (permDiag toFront.symm).comp (xorTarget.comp (splitAnd.comp moveTarget))

/-- Section 4.1, Proposition (Row switching): Controlled elementary row-switching diagram for
arbitrary `r ≠ s : Fin m → Bool`, built by conjugating `ctrlMultiXDiag` (which adds one control
branch to `andGate`) by Clifford `bitFlipLayer` and `cnotFanoutDiag`. -/
noncomputable def ctrlElemSwapDiag {m : ℕ} (r s : Fin m → Bool) (hrs : r ≠ s) :
    ZXWDiag (1 + m) m :=
  let j₀ : Fin m := Classical.choose (exists_diff_of_ne hrs)
  let diffMask : Fin m → Bool := fun j ↦ decide (r j ≠ s j)
  let tMask : Fin m → Bool := fun j ↦ if j = j₀ then true else !diffMask j
  let conjV : ZXWDiag m m := (bitFlipLayer tMask).comp ((cnotFanoutDiag j₀ diffMask).comp
    (bitFlipLayer s))
  let conjVInv : ZXWDiag m m := (bitFlipLayer s).comp ((cnotFanoutDiag j₀ diffMask).comp
    (bitFlipLayer tMask))
  conjVInv.comp ((ctrlMultiXDiag j₀).comp (ZXWDiag.id.tens conjV))

/-- Exact semantics of `ctrlMultiXDiag j₀`. -/
private theorem interp_ctrlMultiXDiag {m : ℕ} (j₀ : Fin m) (b : Bool) (y x : Fin m → Bool) :
    (ctrlMultiXDiag j₀).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if y = (if b = true ∧ ∀ i, i ≠ j₀ → x i = true
              then Function.update x j₀ (!x j₀) else x)
      then 1 else 0 := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  let toFront : Equiv.Perm (Fin m) := Equiv.swap j₀ ⟨0, hm0⟩
  let x' : Fin m → Bool := x ∘ toFront.symm
  let y' : Fin m → Bool := y ∘ toFront.symm
  let σ : Equiv.Perm (Fin ((1 + m) + (1 + m))) := splitAndPerm m hm0
  let σ2 : Equiv.Perm (Fin (m + 1)) := xorTargetPerm m hm0
  let discard2 : ZXWDiag 2 0 := (ZXWDiag.zBox 1 0 1).tens (ZXWDiag.zBox 1 0 1)
  let body : ZXWDiag ((1 + m) + (1 + m)) (m + 1) :=
    ((idN m).tens (discard2.tens (andGate m))).cast (by omega) (by omega)
  let splitAnd : ZXWDiag (1 + m) (m + 1) :=
    body.comp ((permDiag σ).comp (copyDupN (1 + m)))
  let xorTarget : ZXWDiag (m + 1) m :=
    (((pinkSpider 2 1 false).tens (idN (m - 1))).cast (by omega) (by omega)).comp (permDiag σ2)
  rw [show ctrlMultiXDiag j₀ = (permDiag toFront.symm).comp
    (xorTarget.comp (splitAnd.comp (ZXWDiag.id.tens (permDiag toFront)))) from rfl]
  rw [interp_permDiag_comp]
  have hmove : ∀ w : Fin (1 + m) → Bool,
      (ZXWDiag.id.tens (permDiag toFront)).interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if w = (splitBits 1 m).symm (fun _ ↦ b, x') then 1 else 0 := by
    intro w
    rw [interp_tens, qKron_apply, interp_id, Matrix.one_apply, interp_permDiag]
    have h0 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i)) =
        (fun _ ↦ b) := funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
    have hm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
      funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
    rw [h0, hm]
    have hperm_iff : ((fun j : Fin m ↦ w (Fin.natAdd 1 j)) ∘ toFront = x) ↔
        (fun j : Fin m ↦ w (Fin.natAdd 1 j)) = x' := by
      constructor
      · intro h; funext j
        have := congrFun h (toFront.symm j)
        simpa only [x', Function.comp_apply, Equiv.apply_symm_apply] using this
      · intro h; rw [h]; funext j
        simp only [Function.comp_apply, x', Equiv.symm_apply_apply]
    have hw_iff : (w = (splitBits 1 m).symm (fun _ ↦ b, x')) ↔
        (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b) ∧
        (fun j : Fin m ↦ w (Fin.natAdd 1 j)) = x' := by
      constructor
      · intro h; subst h
        exact ⟨funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x' i,
          funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x' j⟩
      · rintro ⟨h1, h2⟩
        apply (splitBits 1 m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]; exact congrFun h1 i
        · rw [splitBits_snd]; exact congrFun h2 i
    simp only [hperm_iff]
    by_cases hw : w = (splitBits 1 m).symm (fun _ ↦ b, x')
    · rcases hw_iff.mp hw with ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte, mul_one]
      simp only [hw, ↓reduceIte]
    · simp only [hw, ↓reduceIte]
      by_cases h1 : (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b)
      · have h2 : (fun j : Fin m ↦ w (Fin.natAdd 1 j)) ≠ x' := fun h2 ↦ hw (hw_iff.mpr ⟨h1, h2⟩)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hcomp_move :
      (xorTarget.comp (splitAnd.comp (ZXWDiag.id.tens (permDiag toFront)))).interp =
      (xorTarget.comp splitAnd).interp * (ZXWDiag.id.tens (permDiag toFront)).interp := by
    simp only [interp_comp, Matrix.mul_assoc]
  rw [hcomp_move, Matrix.mul_apply]
  simp_rw [hmove]
  let bx' : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, x')
  have htm : ∀ w : Fin (1 + m) → Bool,
      (xorTarget.comp splitAnd).interp y' w * (if w = bx' then 1 else 0) =
      if w = bx' then (xorTarget.comp splitAnd).interp y' bx' else 0 := fun w ↦ by
    by_cases hw : w = bx' <;> simp [hw]
  rw [Finset.sum_congr rfl fun w _ ↦ htm w, Finset.sum_ite_eq' Finset.univ bx',
    ite_eq_left (Finset.mem_univ _)]
  let gBit : Bool := decide (b = true ∧ ∀ i : Fin m, i.val ≠ 0 → x' i = true)
  let z0 : Fin (m + 1) → Bool := (splitBits m 1).symm (x', fun _ ↦ gBit)
  have hsplit : ∀ z : Fin (m + 1) → Bool, splitAnd.interp z bx' = if z = z0 then 1 else 0 := by
    intro z
    rw [show splitAnd = body.comp ((permDiag σ).comp (copyDupN (1 + m))) from rfl,
      interp_comp, Matrix.mul_apply]
    let u0 : Fin ((1 + m) + (1 + m)) → Bool :=
      ((splitBits (1 + m) (1 + m)).symm (bx', bx')) ∘ σ.symm
    have hdup : ∀ u : Fin ((1 + m) + (1 + m)) → Bool,
        ((permDiag σ).comp (copyDupN (1 + m))).interp u bx' = if u = u0 then 1 else 0 := by
      intro u
      rw [interp_permDiag_comp, interp_copyDupN]
      have hiff : (u ∘ σ = (splitBits (1 + m) (1 + m)).symm (bx', bx')) ↔ u = u0 := by
        constructor
        · intro h; funext p
          have := congrFun h (σ.symm p)
          simpa only [u0, Function.comp_apply, Equiv.apply_symm_apply] using this
        · intro h; subst h; funext p
          simp only [Function.comp_apply, u0, Equiv.symm_apply_apply]
      simp only [hiff]
    simp_rw [hdup]
    have htu : ∀ u : Fin ((1 + m) + (1 + m)) → Bool,
        body.interp z u * (if u = u0 then 1 else 0) =
        if u = u0 then body.interp z u0 else 0 := fun u ↦ by
      by_cases hu : u = u0 <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ htu u, Finset.sum_ite_eq' Finset.univ u0,
      ite_eq_left (Finset.mem_univ _)]
    rw [show body = ((idN m).tens (discard2.tens (andGate m))).cast (by omega) (by omega) from rfl,
      interp_cast, qCast_apply, interp_tens, qKron_apply, interp_idN, Matrix.one_apply,
      interp_tens, qKron_apply, interp_andGate]
    have hdis : ∀ a0 a1 : Bool,
        discard2.interp (fun _ : Fin 0 ↦ false) ![a0, a1] = 1 := fun a0 a1 ↦ by
      rw [show discard2 = (ZXWDiag.zBox 1 0 1).tens (ZXWDiag.zBox 1 0 1) from rfl,
        interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply]
      cases a0 <;> cases a1 <;> simp [IsEmpty.forall_iff, Fin.forall_fin_one]
    have hdis_any : ∀ (f0 : Fin 0 → Bool) (f2 : Fin 2 → Bool), discard2.interp f0 f2 = 1 := by
      intro f0 f2
      have hf0 : f0 = fun _ ↦ false := funext fun i ↦ Fin.elim0 i
      have hf2 : f2 = ![f2 0, f2 1] := by funext i; fin_cases i <;> rfl
      rw [hf0, hf2]; exact hdis (f2 0) (f2 1)
    rw [hdis_any, one_mul]
    have huL : (fun j : Fin m ↦ u0 (Fin.cast (by omega) (Fin.castAdd (2 + m) j))) = x' := by
      funext j
      simp only [u0, Function.comp_apply]
      have hσj : σ ⟨1 + j.val, by omega⟩ =
          Fin.cast (by omega) (Fin.castAdd (2 + m) j) := by
        have hne0 : ¬(1 + j.val = 0) := by omega
        have hlt : 1 + j.val < 1 + m := by omega
        simp only [σ, splitAndPerm, Equiv.ofBijective_apply, hne0, hlt, ↓reduceDIte]
        exact Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd]; omega)
      rw [← hσj, Equiv.symm_apply_apply]
      have hidx : (⟨1 + j.val, by omega⟩ : Fin ((1 + m) + (1 + m))) =
          Fin.castAdd (1 + m) (Fin.natAdd 1 j) :=
        Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd])
      rw [hidx, splitBits_symm_castAdd]; dsimp only [bx']; rw [splitBits_symm_natAdd]
    have huR_iff :
        (∀ i : Fin m, u0 (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 i))) = true) ↔
        (b = true ∧ ∀ j : Fin m, j.val ≠ 0 → x' j = true) := by
      have huR0 : u0 (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 ⟨0, hm0⟩))) = b := by
        simp only [u0, Function.comp_apply]
        have hσb : σ ⟨1 + m, by omega⟩ =
            Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 ⟨0, hm0⟩)) := by
          have h0 : ¬(1 + m = 0) := by omega
          have h1 : ¬(1 + m < 1 + m) := by omega
          simp only [σ, splitAndPerm, Equiv.ofBijective_apply, h0, h1, ↓reduceDIte]
          exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_zero])
        rw [← hσb, Equiv.symm_apply_apply]
        have hidx : (⟨1 + m, by omega⟩ : Fin ((1 + m) + (1 + m))) =
            Fin.natAdd (1 + m) (Fin.castAdd m 0) :=
          Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, Nat.add_zero])
        rw [hidx, splitBits_symm_natAdd]; dsimp only [bx']; rw [splitBits_symm_castAdd]
      have huRs : ∀ (i : Fin m), i.val ≠ 0 →
          u0 (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 i))) = x' i := fun i hi ↦ by
        simp only [u0, Function.comp_apply]
        have hσi : σ ⟨1 + m + 1 + i.val, by omega⟩ =
            Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 i)) := by
          have h0 : ¬(1 + m + 1 + i.val = 0) := by omega
          have h1 : ¬(1 + m + 1 + i.val < 1 + m) := by omega
          have h2 : ¬(1 + m + 1 + i.val = 1 + m) := by omega
          have h3 : ¬(1 + m + 1 + i.val = 2 + m) := by omega
          simp only [σ, splitAndPerm, Equiv.ofBijective_apply, h0, h1, h2, h3, ↓reduceDIte]
          exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
        rw [← hσi, Equiv.symm_apply_apply]
        have hidx : (⟨1 + m + 1 + i.val, by omega⟩ : Fin ((1 + m) + (1 + m))) =
            Fin.natAdd (1 + m) (Fin.natAdd 1 i) :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        rw [hidx, splitBits_symm_natAdd]; dsimp only [bx']; rw [splitBits_symm_natAdd]
      constructor
      · intro h
        exact ⟨by rw [← huR0]; exact h ⟨0, hm0⟩, fun j hj ↦ by rw [← huRs j hj]; exact h j⟩
      · rintro ⟨hb, hx'⟩ i
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hm0⟩ := Fin.ext hi
          subst hi0; rw [huR0]; exact hb
        · rw [huRs i hi]; exact hx' i hi
    have hzL : (fun j : Fin m ↦ z (Fin.cast (by omega) (Fin.castAdd (0 + 1) j))) =
        fun j : Fin m ↦ z (Fin.castAdd 1 j) := by
      funext j; congr 1
    have hzR : z (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 0 (0 : Fin 1)))) =
        z (Fin.natAdd m 0) := by
      congr 1
    rw [huL, hzL, hzR]
    have hz_iff : (z = z0) ↔
        (fun j : Fin m ↦ z (Fin.castAdd 1 j)) = x' ∧ z (Fin.natAdd m 0) = gBit := by
      constructor
      · intro h; subst h
        exact ⟨funext fun j ↦ splitBits_symm_castAdd m 1 x' _ j,
          splitBits_symm_natAdd m 1 x' _ 0⟩
      · rintro ⟨h1, h2⟩
        apply (splitBits m 1).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]; exact congrFun h1 i
        · rw [splitBits_snd, Fin.eq_zero i]; exact h2
    have hand_eq :
        (z (Fin.natAdd m 0) = decide (∀ i : Fin m,
          u0 (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 i))) = true)) ↔
        z (Fin.natAdd m 0) = gBit := by
      simp only [gBit, huR_iff]
    by_cases hz : z = z0
    · rcases hz_iff.mp hz with ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left (hand_eq.mpr h2), mul_one, ite_eq_left hz]
    · simp only [hz, ↓reduceIte]
      by_cases h1 : (fun j : Fin m ↦ z (Fin.castAdd 1 j)) = x'
      · have h2 : z (Fin.natAdd m 0) ≠ gBit := fun h2 ↦ hz (hz_iff.mpr ⟨h1, h2⟩)
        have h2' : ¬(z (Fin.natAdd m 0) = decide (∀ i : Fin m,
            u0 (Fin.cast (by omega) (Fin.natAdd m (Fin.natAdd 2 i))) = true)) := by
          rw [hand_eq]; exact h2
        simp only [h1, h2', ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  rw [interp_comp, Matrix.mul_apply]
  simp_rw [hsplit]
  have htz : ∀ z : Fin (m + 1) → Bool,
      xorTarget.interp y' z * (if z = z0 then 1 else 0) =
      if z = z0 then xorTarget.interp y' z0 else 0 := fun z ↦ by
    by_cases hz : z = z0 <;> simp [hz]
  rw [Finset.sum_congr rfl fun z _ ↦ htz z, Finset.sum_ite_eq' Finset.univ z0,
    ite_eq_left (Finset.mem_univ _)]
  rw [show xorTarget =
    (((pinkSpider 2 1 false).tens (idN (m - 1))).cast (by omega) (by omega)).comp (permDiag σ2)
    from rfl, interp_comp_permDiag, interp_cast, qCast_apply, interp_tens, qKron_apply,
    interp_pinkSpider, interp_idN, Matrix.one_apply, xorBits_one, xorBits_two]
  have hz0_0 : (z0 ∘ σ2.symm) (Fin.cast (by omega) (Fin.castAdd (m - 1) (0 : Fin 2))) =
      x' ⟨0, hm0⟩ := by
    simp only [Function.comp_apply]
    have hσ0 : σ2 ⟨0, by omega⟩ = Fin.cast (by omega) (Fin.castAdd (m - 1) (0 : Fin 2)) := by
      simp only [σ2, xorTargetPerm, Equiv.ofBijective_apply, ↓reduceDIte]
      exact Fin.ext (by simp)
    rw [← hσ0, Equiv.symm_apply_apply]
    have hidx : (⟨0, by omega⟩ : Fin (m + 1)) = Fin.castAdd 1 ⟨0, hm0⟩ := Fin.ext rfl
    dsimp only [z0]; rw [hidx, splitBits_symm_castAdd]
  have hz0_1 : (z0 ∘ σ2.symm) (Fin.cast (by omega) (Fin.castAdd (m - 1) (1 : Fin 2))) = gBit := by
    simp only [Function.comp_apply]
    have hσ1 : σ2 ⟨m, by omega⟩ = Fin.cast (by omega) (Fin.castAdd (m - 1) (1 : Fin 2)) := by
      have hne0 : ¬(m = 0) := by omega
      simp only [σ2, xorTargetPerm, Equiv.ofBijective_apply, hne0, ↓reduceDIte]
      exact Fin.ext (by simp)
    rw [← hσ1, Equiv.symm_apply_apply]
    have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.natAdd m 0 :=
      Fin.ext (by simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero])
    dsimp only [z0]; rw [hidx, splitBits_symm_natAdd]
  have hz0_rest : ∀ j : Fin (m - 1),
      (z0 ∘ σ2.symm) (Fin.cast (by omega) (Fin.natAdd 2 j)) = x' ⟨1 + j.val, by omega⟩ := fun j ↦ by
    simp only [Function.comp_apply]
    have hσj : σ2 ⟨1 + j.val, by omega⟩ = Fin.cast (by omega) (Fin.natAdd 2 j) := by
      have hne0 : ¬(1 + j.val = 0) := by omega
      have hnem : ¬(1 + j.val = m) := by omega
      simp only [σ2, xorTargetPerm, Equiv.ofBijective_apply, hne0, hnem, ↓reduceDIte]
      exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
    rw [← hσj, Equiv.symm_apply_apply]
    have hidx : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = Fin.castAdd 1 ⟨1 + j.val, by omega⟩ :=
      Fin.ext rfl
    dsimp only [z0]; rw [hidx, splitBits_symm_castAdd]
  have hy0_eq : y' (Fin.cast (by omega) (Fin.castAdd (m - 1) (0 : Fin 1))) = y' ⟨0, hm0⟩ := by
    congr 1
  rw [hz0_0, hz0_1, hy0_eq]
  have hcond_eq :
      (b = true ∧ ∀ i : Fin m, i.val ≠ 0 → x' i = true) ↔
      (b = true ∧ ∀ i : Fin m, i ≠ j₀ → x i = true) := by
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h i hi
      have hne : (toFront i).val ≠ 0 := by
        intro h0
        apply hi
        have h1 : toFront i = ⟨0, hm0⟩ := Fin.ext h0
        have h2 : i = toFront.symm ⟨0, hm0⟩ := (Equiv.eq_symm_apply toFront).mpr h1
        rw [h2]; simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
      have := h (toFront i) hne
      simpa only [x', Function.comp_apply, Equiv.symm_apply_apply] using this
    · intro h i hi
      simp only [x', Function.comp_apply]
      apply h
      intro heq
      apply hi
      have h1 : i = toFront j₀ := (Equiv.symm_apply_eq toFront).mp heq
      rw [h1]; simp only [toFront, Equiv.swap_apply_left]
  have hxor0 : ((y' ⟨0, hm0⟩ ^^ (x' ⟨0, hm0⟩ ^^ gBit)) = false) ↔
      y' ⟨0, hm0⟩ = (x' ⟨0, hm0⟩ ^^ gBit) := by
    cases y' ⟨0, hm0⟩ <;> cases x' ⟨0, hm0⟩ <;> cases gBit <;> simp
  have hrest_iff :
      ((fun j : Fin (m - 1) ↦ y' (Fin.cast (by omega) (Fin.natAdd 1 j))) =
        fun j : Fin (m - 1) ↦ (z0 ∘ σ2.symm) (Fin.cast (by omega) (Fin.natAdd 2 j))) ↔
      ∀ j : Fin m, j.val ≠ 0 → y' j = x' j := by
    constructor
    · intro h j hj
      have := congrFun h ⟨j.val - 1, by omega⟩
      rw [hz0_rest ⟨j.val - 1, by omega⟩] at this
      have h1 : Fin.cast (by omega) (Fin.natAdd 1 (⟨j.val - 1, by omega⟩ : Fin (m - 1))) = j :=
        Fin.ext (by simp; omega)
      have h2 : (⟨1 + (j.val - 1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      rw [h1, h2] at this; exact this
    · intro h; funext j
      rw [hz0_rest j]
      have h1 : Fin.cast (by omega) (Fin.natAdd 1 j) = (⟨1 + j.val, by omega⟩ : Fin m) :=
        Fin.ext (by simp)
      rw [h1]; exact h ⟨1 + j.val, by omega⟩ (by dsimp only; omega)
  have hfinal_iff :
      (y' ⟨0, hm0⟩ = (x' ⟨0, hm0⟩ ^^ gBit) ∧ ∀ j : Fin m, j.val ≠ 0 → y' j = x' j) ↔
      y = (if b = true ∧ ∀ i, i ≠ j₀ → x i = true
           then Function.update x j₀ (!x j₀) else x) := by
    have hg : gBit = decide (b = true ∧ ∀ i, i ≠ j₀ → x i = true) := by
      simp only [gBit, hcond_eq]
    rw [hg]
    by_cases hc : b = true ∧ ∀ i, i ≠ j₀ → x i = true
    · rw [decide_eq_true hc, ite_eq_left hc]
      simp only [Bool.xor_true]
      constructor
      · rintro ⟨h0, hrest⟩
        funext i
        by_cases hi : i = j₀
        · subst hi
          rw [Function.update_self]
          simpa only [y', x', Function.comp_apply, toFront, Equiv.symm_swap,
            Equiv.swap_apply_right] using h0
        · rw [Function.update_of_ne hi]
          have hne : (toFront i).val ≠ 0 := by
            intro h0'; apply hi
            have h1 : toFront i = ⟨0, hm0⟩ := Fin.ext h0'
            have h2 : i = toFront.symm ⟨0, hm0⟩ := (Equiv.eq_symm_apply toFront).mpr h1
            rw [h2]; simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
          simpa only [y', x', Function.comp_apply, Equiv.symm_apply_apply] using
            hrest (toFront i) hne
      · intro h; subst h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · simp only [y', x', Function.comp_apply, toFront, Equiv.symm_swap, Equiv.swap_apply_right,
            Function.update_self]
        · have hne : toFront.symm j ≠ j₀ := by
            intro heq; apply hj
            have h1 : j = toFront j₀ := (Equiv.symm_apply_eq toFront).mp heq
            rw [h1]; simp only [toFront, Equiv.swap_apply_left]
          simp only [y', x', Function.comp_apply, Function.update_of_ne hne]
    · rw [decide_eq_false hc, ite_eq_right hc]
      simp only [Bool.xor_false]
      constructor
      · rintro ⟨h0, hrest⟩
        funext i
        by_cases hi : i = j₀
        · subst hi
          simpa only [y', x', Function.comp_apply, toFront, Equiv.symm_swap,
            Equiv.swap_apply_right] using h0
        · have hne : (toFront i).val ≠ 0 := by
            intro h0'; apply hi
            have h1 : toFront i = ⟨0, hm0⟩ := Fin.ext h0'
            have h2 : i = toFront.symm ⟨0, hm0⟩ := (Equiv.eq_symm_apply toFront).mpr h1
            rw [h2]; simp only [toFront, Equiv.symm_swap, Equiv.swap_apply_right]
          simpa only [y', x', Function.comp_apply, Equiv.symm_apply_apply] using
            hrest (toFront i) hne
      · intro h; subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩
  simp only [hxor0, hrest_iff]
  by_cases h1 : y' ⟨0, hm0⟩ = (x' ⟨0, hm0⟩ ^^ gBit)
  · by_cases h2 : ∀ j : Fin m, j.val ≠ 0 → y' j = x' j
    · have hf := hfinal_iff.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hf, mul_one]
    · have hf : ¬(y = if b = true ∧ ∀ i, i ≠ j₀ → x i = true
          then Function.update x j₀ (!x j₀) else x) := fun hf ↦ h2 (hfinal_iff.mpr hf).2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hf, mul_zero]
  · have hf : ¬(y = if b = true ∧ ∀ i, i ≠ j₀ → x i = true
        then Function.update x j₀ (!x j₀) else x) := fun hf ↦ h1 (hfinal_iff.mpr hf).1
    rw [ite_eq_right h1, ite_eq_right hf, zero_mul]

/-- Section 4.1, Proposition (Row switching): `ctrlElemSwapDiag r s hrs` is a controlled matrix
for `elemRowSwap r s`. -/
theorem isControlledMatrix_ctrlElemSwapDiag {m : ℕ} (r s : Fin m → Bool) (hrs : r ≠ s) :
    IsControlledMatrix (elemRowSwap r s) (ctrlElemSwapDiag r s hrs) := by
  let j₀ : Fin m := Classical.choose (exists_diff_of_ne hrs)
  have hj₀ : r j₀ ≠ s j₀ := Classical.choose_spec (exists_diff_of_ne hrs)
  let diffMask : Fin m → Bool := fun j ↦ decide (r j ≠ s j)
  let tMask : Fin m → Bool := fun j ↦ if j = j₀ then true else !diffMask j
  let vFun : (Fin m → Bool) → (Fin m → Bool) :=
    fun x ↦ flipBy tMask (fanoutBits j₀ diffMask (flipBy s x))
  have hvFun_inv : ∀ x, flipBy s (fanoutBits j₀ diffMask (flipBy tMask (vFun x))) = x := fun x ↦ by
    simp only [vFun, flipBy_involutive, fanoutBits_involutive]
  have hvFun_inj : Function.Injective vFun := fun a b h ↦ by
    have := congrArg (fun z ↦ flipBy s (fanoutBits j₀ diffMask (flipBy tMask z))) h
    simpa only [hvFun_inv] using this
  let conjV : ZXWDiag m m :=
    (bitFlipLayer tMask).comp ((cnotFanoutDiag j₀ diffMask).comp (bitFlipLayer s))
  let conjVInv : ZXWDiag m m :=
    (bitFlipLayer s).comp ((cnotFanoutDiag j₀ diffMask).comp (bitFlipLayer tMask))
  have hconjV : ∀ y x : Fin m → Bool, conjV.interp y x = if y = vFun x then 1 else 0 := by
    intro y x
    rw [show conjV = (bitFlipLayer tMask).comp ((cnotFanoutDiag j₀ diffMask).comp (bitFlipLayer s))
      from rfl, interp_comp, interp_comp, Matrix.mul_apply]
    have hinner : ∀ u : Fin m → Bool,
        ((cnotFanoutDiag j₀ diffMask).interp * (bitFlipLayer s).interp) u x =
        if u = fanoutBits j₀ diffMask (flipBy s x) then 1 else 0 := by
      intro u
      rw [Matrix.mul_apply]
      simp_rw [interp_bitFlipLayer, interp_cnotFanoutDiag]
      have ht : ∀ z : Fin m → Bool,
          (if u = fanoutBits j₀ diffMask z then (1 : ℂ) else 0) *
            (if z = flipBy s x then 1 else 0) =
          if z = flipBy s x then
            (if u = fanoutBits j₀ diffMask (flipBy s x) then 1 else 0) else 0 := fun z ↦ by
        by_cases hz : z = flipBy s x <;> simp [hz]
      rw [Finset.sum_congr rfl fun z _ ↦ ht z, Finset.sum_ite_eq' Finset.univ (flipBy s x),
        ite_eq_left (Finset.mem_univ _)]
    simp_rw [hinner, interp_bitFlipLayer]
    have ht : ∀ u : Fin m → Bool,
        (if y = flipBy tMask u then (1 : ℂ) else 0) *
          (if u = fanoutBits j₀ diffMask (flipBy s x) then 1 else 0) =
        if u = fanoutBits j₀ diffMask (flipBy s x) then (if y = vFun x then 1 else 0) else 0 :=
      fun u ↦ by by_cases hu : u = fanoutBits j₀ diffMask (flipBy s x) <;> simp [hu, vFun]
    rw [Finset.sum_congr rfl fun u _ ↦ ht u,
      Finset.sum_ite_eq' Finset.univ (fanoutBits j₀ diffMask (flipBy s x)),
      ite_eq_left (Finset.mem_univ _)]
  have hconjVInv : ∀ y x : Fin m → Bool, conjVInv.interp y x = if vFun y = x then 1 else 0 := by
    intro y x
    rw [show conjVInv =
      (bitFlipLayer s).comp ((cnotFanoutDiag j₀ diffMask).comp (bitFlipLayer tMask)) from rfl,
      interp_comp, interp_comp, Matrix.mul_apply]
    have hinner : ∀ u : Fin m → Bool,
        ((cnotFanoutDiag j₀ diffMask).interp * (bitFlipLayer tMask).interp) u x =
        if u = fanoutBits j₀ diffMask (flipBy tMask x) then 1 else 0 := by
      intro u
      rw [Matrix.mul_apply]
      simp_rw [interp_bitFlipLayer, interp_cnotFanoutDiag]
      have ht : ∀ z : Fin m → Bool,
          (if u = fanoutBits j₀ diffMask z then (1 : ℂ) else 0) *
            (if z = flipBy tMask x then 1 else 0) =
          if z = flipBy tMask x then
            (if u = fanoutBits j₀ diffMask (flipBy tMask x) then 1 else 0) else 0 := fun z ↦ by
        by_cases hz : z = flipBy tMask x <;> simp [hz]
      rw [Finset.sum_congr rfl fun z _ ↦ ht z, Finset.sum_ite_eq' Finset.univ (flipBy tMask x),
        ite_eq_left (Finset.mem_univ _)]
    simp_rw [hinner, interp_bitFlipLayer]
    have ht : ∀ u : Fin m → Bool,
        (if y = flipBy s u then (1 : ℂ) else 0) *
          (if u = fanoutBits j₀ diffMask (flipBy tMask x) then 1 else 0) =
        if u = fanoutBits j₀ diffMask (flipBy tMask x) then
          (if y = flipBy s (fanoutBits j₀ diffMask (flipBy tMask x)) then 1 else 0) else 0 :=
      fun u ↦ by by_cases hu : u = fanoutBits j₀ diffMask (flipBy tMask x) <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ ht u,
      Finset.sum_ite_eq' Finset.univ (fanoutBits j₀ diffMask (flipBy tMask x)),
      ite_eq_left (Finset.mem_univ _)]
    have hiff : (y = flipBy s (fanoutBits j₀ diffMask (flipBy tMask x))) ↔ vFun y = x := by
      constructor
      · intro h; subst h
        simp only [vFun, flipBy_involutive, fanoutBits_involutive]
      · intro h; rw [← h, hvFun_inv]
    simp only [hiff]
  have heval : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlElemSwapDiag r s hrs).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if vFun y = (if b = true ∧ ∀ i, i ≠ j₀ → vFun x i = true
                   then Function.update (vFun x) j₀ (!vFun x j₀) else vFun x)
      then 1 else 0 := by
    intro b y x
    rw [show ctrlElemSwapDiag r s hrs =
      conjVInv.comp ((ctrlMultiXDiag j₀).comp (ZXWDiag.id.tens conjV)) from rfl,
      interp_comp, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [hconjVInv y u]]
    have ht1 : ∀ u : Fin m → Bool,
        (if vFun y = u then (1 : ℂ) else 0) *
          ((ctrlMultiXDiag j₀).comp (ZXWDiag.id.tens conjV)).interp u
            ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if u = vFun y then
          ((ctrlMultiXDiag j₀).comp (ZXWDiag.id.tens conjV)).interp (vFun y)
            ((splitBits 1 m).symm (fun _ ↦ b, x))
        else 0 := fun u ↦ by
      by_cases hu : u = vFun y
      · subst hu; simp only [↓reduceIte, one_mul]
      · have hu' : vFun y ≠ u := fun h ↦ hu h.symm
        simp only [hu, hu', ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ ht1 u, Finset.sum_ite_eq' Finset.univ (vFun y),
      ite_eq_left (Finset.mem_univ _), interp_comp, Matrix.mul_apply]
    let w0 : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, vFun x)
    have hright : ∀ w : Fin (1 + m) → Bool,
        (ZXWDiag.id.tens conjV).interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if w = w0 then 1 else 0 := by
      intro w
      rw [interp_tens, qKron_apply, interp_id, Matrix.one_apply, hconjV]
      have h0 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i)) =
          (fun _ ↦ b) := funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
      have hm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
      rw [h0, hm]
      have hw_iff : (w = w0) ↔
          (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b) ∧
          (fun j : Fin m ↦ w (Fin.natAdd 1 j)) = vFun x := by
        constructor
        · intro h; subst h
          exact ⟨funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) (vFun x) i,
            funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) (vFun x) j⟩
        · rintro ⟨h1, h2⟩
          apply (splitBits 1 m).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]; exact congrFun h1 i
          · rw [splitBits_snd]; exact congrFun h2 i
      by_cases hw : w = w0
      · rcases hw_iff.mp hw with ⟨h1, h2⟩
        simp only [h1, h2, ↓reduceIte, mul_one]
        simp only [hw, ↓reduceIte]
      · simp only [hw, ↓reduceIte]
        by_cases h1 : (fun i : Fin 1 ↦ w (Fin.castAdd m i)) = (fun _ ↦ b)
        · have h2 : (fun j : Fin m ↦ w (Fin.natAdd 1 j)) ≠ vFun x :=
            fun h2 ↦ hw (hw_iff.mpr ⟨h1, h2⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    simp_rw [hright]
    have ht2 : ∀ w : Fin (1 + m) → Bool,
        (ctrlMultiXDiag j₀).interp (vFun y) w * (if w = w0 then 1 else 0) =
        if w = w0 then (ctrlMultiXDiag j₀).interp (vFun y) w0 else 0 := fun w ↦ by
      by_cases hw : w = w0 <;> simp [hw]
    rw [Finset.sum_congr rfl fun w _ ↦ ht2 w, Finset.sum_ite_eq' Finset.univ w0,
      ite_eq_left (Finset.mem_univ _)]
    exact interp_ctrlMultiXDiag j₀ b (vFun y) (vFun x)
  have hvs : vFun s = fun _ ↦ true := by
    funext j
    simp only [vFun]
    rw [flipBy_self]
    simp only [flipBy_apply, fanoutBits, tMask]
    by_cases hj : j = j₀
    · subst hj; simp
    · simp only [hj, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hdm : diffMask j = true <;> simp [hdm]
  have hvr : vFun r = Function.update (fun _ ↦ true) j₀ false := by
    funext j
    simp only [vFun, flipBy_apply, fanoutBits, tMask]
    have hfr0 : (if s j₀ = true then r j₀ else !r j₀) = false := by
      cases hs0 : s j₀ <;> cases hr0 : r j₀ <;> simp_all
    by_cases hj : j = j₀
    · subst hj; simp [hfr0]
    · simp only [hj, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Function.update_of_ne hj,
        hfr0, Bool.xor_false]
      simp only [diffMask]
      by_cases hsj : s j = true <;> by_cases hrj : r j = true <;> simp_all
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false, Matrix.one_apply]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, hvFun_inj.eq_iff]
  · ext y x
    rw [interp_applyCtrl1, heval true, elemRowSwap_apply]
    simp only [true_and]
    have hact :
        (if ∀ i, i ≠ j₀ → vFun x i = true then Function.update (vFun x) j₀ (!vFun x j₀)
         else vFun x) = vFun (Equiv.swap r s x) := by
      by_cases hall : ∀ i, i ≠ j₀ → vFun x i = true
      · rw [ite_eq_left hall]
        cases hx0 : vFun x j₀
        · have hvx : vFun x = vFun r := by
            rw [hvr]; funext i
            by_cases hi : i = j₀
            · subst hi; simp [hx0]
            · simp [Function.update_of_ne hi, hall i hi]
          have hxr : x = r := hvFun_inj hvx
          subst hxr
          rw [Equiv.swap_apply_left, hvs, hvr]
          funext i
          by_cases hi : i = j₀
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        · have hvx : vFun x = vFun s := by
            rw [hvs]; funext i
            by_cases hi : i = j₀
            · subst hi; exact hx0
            · exact hall i hi
          have hxs : x = s := hvFun_inj hvx
          subst hxs
          rw [Equiv.swap_apply_right, hvr, hvs]
          funext i
          by_cases hi : i = j₀
          · subst hi; simp
          · simp [Function.update_of_ne hi]
      · rw [ite_eq_right hall]
        have hner : x ≠ r := by
          intro h; subst h; apply hall; intro i hi
          rw [hvr, Function.update_of_ne hi]
        have hnes : x ≠ s := by
          intro h; subst h; apply hall; intro i _
          rw [hvs]
        rw [Equiv.swap_apply_of_ne_of_ne hner hnes]
    simp only [hact, hvFun_inj.eq_iff]

end ZXWDiag

end Papers.arxiv_2212_04462
