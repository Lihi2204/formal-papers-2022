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

public import Papers.arxiv_2212_04462.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Controlled Diagrams in ZXW Calculus (Section 3)

This module formalizes Section 3 of `arXiv:2212.04462`:
controlled matrices (Definition 3.1), controlled states (Definition 3.2), and the three
compositional constructions for controlled products of matrices (Proposition 3.3,
), controlled sums of matrices (Proposition 3.4,
), and controlled sums of states (Proposition 3.5,
).

## Main definitions

- `ZXWDiag.applyCtrl0`, `ZXWDiag.applyCtrl1`: plugging `|0⟩` or `|1⟩` into the control wire of a
  `ZXWDiag (1 + m) m` diagram.
- `ZXWDiag.IsControlledMatrix`: Definition 3.1 (controlled matrix `M̃` for `M : QMatrix m m`).
- `ZXWDiag.IsControlledState`: Definition 3.2 (controlled state `Ṽ` for `V : QMatrix m 0`).
- `ZXWDiag.seqControlled`: sequential composition of `k` controlled matrices on shared target wires.
- `ZXWDiag.ctrlMatrixProd`: Proposition 3.3 diagram for the controlled product `∏_i M_i`.
- `ZXWDiag.ctrlMatrixSum`: Proposition 3.4 diagram for the controlled sum `∑_i c_i M_i`.
- `ZXWDiag.tensPiRect`, `ZXWDiag.gridTransposeEquiv`: rectangular tensor product and grid-transpose
  wire routing.
- `ZXWDiag.ctrlStateSum`: Proposition 3.5 diagram for the controlled sum `∑_i c_i V_i`.

## Main results

- `ZXWDiag.isControlledMatrix_ctrlMatrixProd`: Proposition 3.3.
- `ZXWDiag.isControlledMatrix_ctrlMatrixSum`: Proposition 3.4.
- `ZXWDiag.isControlledState_ctrlStateSum`: Proposition 3.5.
- `ZXWDiag.isControlledMatrix_ctrlPauliX`, `ZXWDiag.isControlledMatrix_ctrlPauliZ`,
  `ZXWDiag.isControlledState_ket1`: concrete non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Plug `|0⟩` into the leading control wire of a `(1 + m) → m` diagram. -/
noncomputable def applyCtrl0 {m : ℕ} (d : ZXWDiag (1 + m) m) : ZXWDiag m m :=
  d.comp ((ket0.tens (idN m)).cast (Nat.zero_add m) rfl)

/-- Plug `|1⟩` into the leading control wire of a `(1 + m) → m` diagram. -/
noncomputable def applyCtrl1 {m : ℕ} (d : ZXWDiag (1 + m) m) : ZXWDiag m m :=
  d.comp ((ket1.tens (idN m)).cast (Nat.zero_add m) rfl)

/-- Entrywise semantics of plugging `|b⟩` into the leading control wire of `d`. -/
private theorem interp_applyCtrlBit {m : ℕ} (b : Bool) (d : ZXWDiag (1 + m) m)
    (y x : Fin m → Bool) :
    (d.comp (((if b then ket1 else ket0).tens (idN m)).cast (Nat.zero_add m) rfl)).interp y x =
      d.interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) := by
  rw [interp_comp, Matrix.mul_apply]
  let w0 : Fin (1 + m) → Bool := (splitBits 1 m).symm (fun _ ↦ b, x)
  have hcol : ∀ w : Fin (1 + m) → Bool,
      (((if b then ket1 else ket0).tens (idN m)).cast (Nat.zero_add m) rfl).interp w x =
      if w = w0 then 1 else 0 := by
    intro w
    rw [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_idN, Matrix.one_apply]
    have hbit : (if b then ket1 else ket0).interp
        (fun i : Fin 1 ↦ w (Fin.cast rfl (Fin.castAdd m i)))
        (fun j : Fin 0 ↦ x (Fin.cast (Nat.zero_add m) (Fin.castAdd m j))) =
        if w (Fin.castAdd m 0) = b then 1 else 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, interp_ket0, Fin.cast_refl, id_eq]
      · simp only [↓reduceIte, interp_ket1, Fin.cast_refl, id_eq]
    rw [hbit]
    have hrest :
        ((fun i : Fin m ↦ w (Fin.cast rfl (Fin.natAdd 1 i))) =
          fun j : Fin m ↦ x (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j))) ↔
        (fun i : Fin m ↦ w (Fin.natAdd 1 i)) = x := by
      have hx_eq : (fun j : Fin m ↦ x (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j))) = x := by
        funext j; congr 1
        exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])
      have hw_eq : (fun i : Fin m ↦ w (Fin.cast rfl (Fin.natAdd 1 i))) =
          (fun i : Fin m ↦ w (Fin.natAdd 1 i)) := by
        funext i; congr 1
      rw [hx_eq, hw_eq]
    have heq : (w = w0) ↔ w (Fin.castAdd m 0) = b ∧ (fun i : Fin m ↦ w (Fin.natAdd 1 i)) = x := by
      constructor
      · intro h; subst h
        refine ⟨splitBits_symm_castAdd 1 m (fun _ ↦ b) x 0, funext fun i ↦ ?_⟩
        exact splitBits_symm_natAdd 1 m (fun _ ↦ b) x i
      · rintro ⟨h0, h1⟩
        apply (splitBits 1 m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst, Fin.eq_zero i]; exact h0
        · rw [splitBits_snd]; exact congrFun h1 i
    by_cases hw : w = w0
    · rcases heq.mp hw with ⟨h0, h1⟩
      simp only [h0, hrest.mpr h1, ↓reduceIte, mul_one]
      simp only [hw, ↓reduceIte]
    · simp only [hw, ↓reduceIte]
      by_cases h0 : w (Fin.castAdd m 0) = b
      · have h1 : (fun i : Fin m ↦ w (Fin.natAdd 1 i)) ≠ x := fun h1 ↦ hw (heq.mpr ⟨h0, h1⟩)
        have h1' : (fun i : Fin m ↦ w (Fin.cast rfl (Fin.natAdd 1 i))) ≠
            fun j : Fin m ↦ x (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j)) :=
          fun h ↦ h1 (hrest.mp h)
        simp only [h0, h1', ↓reduceIte, mul_zero]
      · simp only [h0, ↓reduceIte, zero_mul]
  simp_rw [hcol]
  have hterm : ∀ w : Fin (1 + m) → Bool,
      d.interp y w * (if w = w0 then 1 else 0) = if w = w0 then d.interp y w0 else 0 := fun w ↦ by
    by_cases hw : w = w0 <;> simp [hw]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ w0]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- Entrywise interpretation of `applyCtrl0 d`. -/
theorem interp_applyCtrl0 {m : ℕ} (d : ZXWDiag (1 + m) m) (y x : Fin m → Bool) :
    (applyCtrl0 d).interp y x = d.interp y ((splitBits 1 m).symm (fun _ ↦ false, x)) := by
  simpa only [applyCtrl0, Bool.false_eq_true, ↓reduceIte] using interp_applyCtrlBit false d y x

/-- Entrywise interpretation of `applyCtrl1 d`. -/
theorem interp_applyCtrl1 {m : ℕ} (d : ZXWDiag (1 + m) m) (y x : Fin m → Bool) :
    (applyCtrl1 d).interp y x = d.interp y ((splitBits 1 m).symm (fun _ ↦ true, x)) := by
  simpa only [applyCtrl1, ↓reduceIte] using interp_applyCtrlBit true d y x

/-- Section 3, Definition 3.1 (Controlled matrix): `ctrl : ZXWDiag (1 + m) m` is a controlled
matrix for `M : QMatrix m m` if plugging `|0⟩` on the control wire gives `I_m` and plugging `|1⟩`
gives `M`. -/
def IsControlledMatrix {m : ℕ} (M : QMatrix m m) (ctrl : ZXWDiag (1 + m) m) : Prop :=
  (applyCtrl0 ctrl).interp = (1 : QMatrix m m) ∧ (applyCtrl1 ctrl).interp = M

theorem isControlledMatrix_iff {m : ℕ} (M : QMatrix m m) (ctrl : ZXWDiag (1 + m) m) :
    IsControlledMatrix M ctrl ↔
      (applyCtrl0 ctrl).interp = (1 : QMatrix m m) ∧ (applyCtrl1 ctrl).interp = M :=
  Iff.rfl

theorem IsControlledMatrix.applyCtrl0 {m : ℕ} {M : QMatrix m m} {ctrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix M ctrl) : (applyCtrl0 ctrl).interp = (1 : QMatrix m m) :=
  h.1

theorem IsControlledMatrix.applyCtrl1 {m : ℕ} {M : QMatrix m m} {ctrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix M ctrl) : (applyCtrl1 ctrl).interp = M :=
  h.2

/-- Characterization of a controlled matrix on any control bit `b : Bool`. -/
theorem isControlledMatrix_entry {m : ℕ} {M : QMatrix m m} {ctrl : ZXWDiag (1 + m) m}
    (h : IsControlledMatrix M ctrl) (b : Bool) (y x : Fin m → Bool) :
    ctrl.interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      (if b then M else (1 : QMatrix m m)) y x := by
  cases b
  · rw [← interp_applyCtrl0, h.1]; rfl
  · rw [← interp_applyCtrl1, h.2]; rfl

/-- Section 3, Definition 3.2 (Controlled state): `ctrl : ZXWDiag 1 m` is a controlled state for
`V : QMatrix m 0` if plugging `|0⟩` on the control wire gives `|0⟩^{⊗m}` and plugging `|1⟩` gives
`V`. -/
def IsControlledState {m : ℕ} (V : QMatrix m 0) (ctrl : ZXWDiag 1 m) : Prop :=
  (ctrl.comp ket0).interp = (ket0N m).interp ∧ (ctrl.comp ket1).interp = V

theorem isControlledState_iff {m : ℕ} (V : QMatrix m 0) (ctrl : ZXWDiag 1 m) :
    IsControlledState V ctrl ↔
      (ctrl.comp ket0).interp = (ket0N m).interp ∧ (ctrl.comp ket1).interp = V :=
  Iff.rfl

theorem IsControlledState.comp_ket0 {m : ℕ} {V : QMatrix m 0} {ctrl : ZXWDiag 1 m}
    (h : IsControlledState V ctrl) : (ctrl.comp ket0).interp = (ket0N m).interp :=
  h.1

theorem IsControlledState.comp_ket1 {m : ℕ} {V : QMatrix m 0} {ctrl : ZXWDiag 1 m}
    (h : IsControlledState V ctrl) : (ctrl.comp ket1).interp = V :=
  h.2

/-- Entrywise interpretation of `ctrl.comp ket0` for a 1-input diagram `ctrl : ZXWDiag 1 m`. -/
theorem interp_comp_ket0 {m : ℕ} (ctrl : ZXWDiag 1 m) (y : Fin m → Bool) (x : Fin 0 → Bool) :
    (ctrl.comp ket0).interp y x = ctrl.interp y (fun _ ↦ false) := by
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket0, interp_ket0]
  simp only [↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero]

/-- Entrywise interpretation of `ctrl.comp ket1` for a 1-input diagram `ctrl : ZXWDiag 1 m`. -/
theorem interp_comp_ket1 {m : ℕ} (ctrl : ZXWDiag 1 m) (y : Fin m → Bool) (x : Fin 0 → Bool) :
    (ctrl.comp ket1).interp y x = ctrl.interp y (fun _ ↦ true) := by
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket1, interp_ket1]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add]

/-- Characterization of a controlled state on any control bit `b : Bool`. -/
theorem isControlledState_entry {m : ℕ} {V : QMatrix m 0} {ctrl : ZXWDiag 1 m}
    (h : IsControlledState V ctrl) (b : Bool) (y : Fin m → Bool) :
    ctrl.interp y (fun _ ↦ b) = if b then V y ![] else (ket0N m).interp y ![] := by
  cases b
  · rw [← interp_comp_ket0 ctrl y ![], h.1]; rfl
  · rw [← interp_comp_ket1 ctrl y ![], h.2]; rfl

/-- Sequential composition of `k` controlled `m`-qubit matrices on shared target wires,
yielding a diagram with `k` control wires followed by `m` target inputs and `m` target outputs. -/
def seqControlled {m : ℕ} : {k : ℕ} → (Fin k → ZXWDiag (1 + m) m) → ZXWDiag (k + m) m
  | 0, _ => (idN m).cast (Nat.zero_add m).symm rfl
  | k + 1, ctrls =>
      (ctrls 0).comp
        ((ZXWDiag.id.tens (seqControlled (fun i : Fin k ↦ ctrls i.succ))).cast
          (by omega) rfl)

/-- Exact semantics of `seqControlled`: fixing the `k` control wires to bitstring `b : Fin k → Bool`
evaluates to the matrix product `∏_i (if b i then M i else 1)`. -/
theorem interp_seqControlled {k m : ℕ} (M : Fin k → QMatrix m m)
    (ctrls : Fin k → ZXWDiag (1 + m) m) (hctrl : ∀ i, IsControlledMatrix (M i) (ctrls i))
    (b : Fin k → Bool) (y x : Fin m → Bool) :
    (seqControlled ctrls).interp y ((splitBits k m).symm (b, x)) =
      (List.ofFn (fun i : Fin k ↦ if b i then M i else (1 : QMatrix m m))).prod y x := by
  induction k generalizing y x with
  | zero =>
    rw [seqControlled, interp_cast, qCast_apply, interp_idN, List.ofFn_zero, List.prod_nil,
      Matrix.one_apply, Matrix.one_apply]
    have hx : (fun i : Fin m ↦ (splitBits 0 m).symm (b, x) (Fin.cast (Nat.zero_add m).symm i)) =
        x := by
      funext i
      have hcast : Fin.cast (Nat.zero_add m).symm i = Fin.natAdd 0 i :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])
      rw [hcast, splitBits_symm_natAdd]
    rw [hx]
    rfl
  | succ k ih =>
    rw [seqControlled, interp_comp, Matrix.mul_apply, List.ofFn_succ, List.prod_cons,
      Matrix.mul_apply]
    have hsplit_eq : ∀ u : Fin (1 + m) → Bool,
        ((ZXWDiag.id.tens (seqControlled (fun i : Fin k ↦ ctrls i.succ))).cast
          (by omega) rfl).interp u ((splitBits (k + 1) m).symm (b, x)) =
        if u (Fin.castAdd m 0) = b 0 then
          (seqControlled (fun i : Fin k ↦ ctrls i.succ)).interp
            (fun j : Fin m ↦ u (Fin.natAdd 1 j))
            ((splitBits k m).symm (fun i : Fin k ↦ b i.succ, x))
        else 0 := by
      intro u
      rw [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_id, Matrix.one_apply]
      have hb0 :
          (fun j : Fin 1 ↦ (splitBits (k + 1) m).symm (b, x)
            (Fin.cast (by omega) (Fin.castAdd (k + m) j))) = (fun _ ↦ b 0) := by
        funext j
        have h0 : Fin.cast (by omega) (Fin.castAdd (k + m) j) = Fin.castAdd m (0 : Fin (k + 1)) :=
          Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd, Fin.eq_zero j, Fin.val_zero])
        rw [h0, splitBits_symm_castAdd]
      have hrest :
          (fun j : Fin (k + m) ↦ (splitBits (k + 1) m).symm (b, x)
            (Fin.cast (by omega) (Fin.natAdd 1 j))) =
          (splitBits k m).symm (fun i : Fin k ↦ b i.succ, x) := by
        apply (splitBits k m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]
          have h1 : Fin.cast (by omega) (Fin.natAdd 1 (Fin.castAdd m i)) =
              Fin.castAdd m i.succ :=
            Fin.ext (by
              simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ]; omega)
          rw [h1, splitBits_symm_castAdd]
        · rw [splitBits_snd]
          have h2 : Fin.cast (by omega) (Fin.natAdd 1 (Fin.natAdd k i)) =
              Fin.natAdd (k + 1) i :=
            Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
          rw [h2, splitBits_symm_natAdd]
      have hu0 : (fun j : Fin 1 ↦ u (Fin.cast rfl (Fin.castAdd m j))) = (fun _ ↦ b 0) ↔
          u (Fin.castAdd m 0) = b 0 := by
        constructor
        · intro h; simpa [Fin.cast_refl] using congrFun h 0
        · intro h; funext j; rw [Fin.eq_zero j]; simpa [Fin.cast_refl] using h
      rw [hb0, hrest]
      by_cases h0 : u (Fin.castAdd m 0) = b 0
      · simp only [hu0.mpr h0, h0, ↓reduceIte, one_mul]; rfl
      · have h0' : (fun j : Fin 1 ↦ u (Fin.cast rfl (Fin.castAdd m j))) ≠ (fun _ ↦ b 0) :=
          fun h ↦ h0 (hu0.mp h)
        simp only [h0', h0, ↓reduceIte, zero_mul]
    simp_rw [hsplit_eq]
    rw [Fintype.sum_equiv (splitBits 1 m) _
      (fun p ↦ (ctrls 0).interp y ((splitBits 1 m).symm p) *
        (if ((splitBits 1 m).symm p) (Fin.castAdd m 0) = b 0 then
          (seqControlled (fun i : Fin k ↦ ctrls i.succ)).interp
            (fun j : Fin m ↦ ((splitBits 1 m).symm p) (Fin.natAdd 1 j))
            ((splitBits k m).symm (fun i : Fin k ↦ b i.succ, x))
        else 0))
      (fun u ↦ by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hbit : ∀ (c : Fin 1 → Bool) (z : Fin m → Bool),
        ((splitBits 1 m).symm (c, z)) (Fin.castAdd m 0) = c 0 := fun c z ↦
      splitBits_symm_castAdd 1 m c z 0
    have htail : ∀ (c : Fin 1 → Bool) (z : Fin m → Bool),
        (fun j : Fin m ↦ ((splitBits 1 m).symm (c, z)) (Fin.natAdd 1 j)) = z := fun c z ↦
      funext fun j ↦ splitBits_symm_natAdd 1 m c z j
    simp_rw [hbit, htail]
    rw [sum_fin1_bool]
    have hcb : ∀ (z : Fin m → Bool),
        (ctrls 0).interp y ((splitBits 1 m).symm (fun _ ↦ false, z)) *
          (if false = b 0 then
            (seqControlled (fun i : Fin k ↦ ctrls i.succ)).interp z
              ((splitBits k m).symm (fun i : Fin k ↦ b i.succ, x))
          else 0) +
        (ctrls 0).interp y ((splitBits 1 m).symm (fun _ ↦ true, z)) *
          (if true = b 0 then
            (seqControlled (fun i : Fin k ↦ ctrls i.succ)).interp z
              ((splitBits k m).symm (fun i : Fin k ↦ b i.succ, x))
          else 0) =
        (if b 0 then M 0 else (1 : QMatrix m m)) y z *
          (List.ofFn (fun i : Fin k ↦ if b i.succ then M i.succ else (1 : QMatrix m m))).prod
            z x := by
      intro z
      rw [ih (fun i ↦ M i.succ) (fun i ↦ ctrls i.succ) (fun i ↦ hctrl i.succ)
        (fun i ↦ b i.succ) z x]
      cases hb0 : b 0
      · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, Bool.false_eq_true]
        rw [← interp_applyCtrl0, (hctrl 0).1]
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        rw [← interp_applyCtrl1, (hctrl 0).2]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ hcb z

/-- Helper: product of `List.ofFn (fun _ ↦ 1)` is `1`. -/
private theorem prod_ofFn_one {k m : ℕ} :
    (List.ofFn (fun _ : Fin k ↦ (1 : QMatrix m m))).prod = (1 : QMatrix m m) := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.prod_nil]
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, one_mul, ih]

/-- Helper: product of `List.ofFn` with a single active entry `i₀` equals `M i₀`. -/
private theorem prod_ofFn_single {k m : ℕ} (M : Fin k → QMatrix m m) (i₀ : Fin k) :
    (List.ofFn (fun i : Fin k ↦ if decide (i = i₀) = true then M i else (1 : QMatrix m m))).prod =
      M i₀ := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ ?_ i₀
    · simp only [decide_true, ↓reduceIte]
      have hrest : (fun i : Fin k ↦
          if decide (i.succ = 0) = true then M i.succ else (1 : QMatrix m m)) =
          fun _ ↦ (1 : QMatrix m m) := by
        funext i
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [decide_eq_true_eq, hne, ↓reduceIte]
      rw [hrest, prod_ofFn_one, mul_one]
    · intro j
      have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [decide_eq_true_eq, hne, ↓reduceIte, one_mul]
      have hrest : (fun i : Fin k ↦
          if i.succ = j.succ then M i.succ else (1 : QMatrix m m)) =
          fun i : Fin k ↦ if decide (i = j) = true then M i.succ else (1 : QMatrix m m) := by
        funext i; simp only [Fin.succ_inj, decide_eq_true_eq]
      rw [hrest, ih (fun i ↦ M i.succ) j]

/-- Section 3, Proposition 3.3: Controlled product diagram
for controlled matrices `ctrls : Fin k → ZXWDiag (1 + m) m`. -/
def ctrlMatrixProd {k m : ℕ} (ctrls : Fin k → ZXWDiag (1 + m) m) : ZXWDiag (1 + m) m :=
  (seqControlled ctrls).comp ((ZXWDiag.zBox 1 k 1).tens (idN m))

/-- Section 3, Proposition 3.3:
Given controlled matrices `M̃_1, ..., M̃_k` for `M_1, ..., M_k`, `ctrlMatrixProd` is a controlled
matrix for the product `M_1 ⋯ M_k`. -/
theorem isControlledMatrix_ctrlMatrixProd {k m : ℕ} (M : Fin k → QMatrix m m)
    (ctrls : Fin k → ZXWDiag (1 + m) m) (hctrl : ∀ i, IsControlledMatrix (M i) (ctrls i)) :
    IsControlledMatrix (List.ofFn M).prod (ctrlMatrixProd ctrls) := by
  have heval : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlMatrixProd ctrls).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        (seqControlled ctrls).interp y ((splitBits k m).symm (fun _ ↦ b, x)) := by
    intro b y x
    rw [ctrlMatrixProd, interp_comp, Matrix.mul_apply]
    let w0 : Fin (k + m) → Bool := (splitBits k m).symm (fun _ ↦ b, x)
    have hstep : ∀ w : Fin (k + m) → Bool,
        ((ZXWDiag.zBox 1 k 1).tens (idN m)).interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if w = w0 then 1 else 0 := by
      intro w
      rw [interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply, interp_idN, Matrix.one_apply]
      have hx0 : ∀ j : Fin 1, (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m j) = b :=
        fun j ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x j
      have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
      simp_rw [hx0]
      rw [hxm]
      have hwiff : (w = w0) ↔
          (∀ i : Fin k, w (Fin.castAdd m i) = b) ∧ (fun j : Fin m ↦ w (Fin.natAdd k j)) = x := by
        constructor
        · intro h; subst h
          exact ⟨fun i ↦ splitBits_symm_castAdd k m (fun _ ↦ b) x i,
            funext fun j ↦ splitBits_symm_natAdd k m (fun _ ↦ b) x j⟩
        · rintro ⟨h1, h2⟩
          apply (splitBits k m).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]; exact h1 i
          · rw [splitBits_snd]; exact congrFun h2 i
      cases b
      · have hnt : ¬∀ j : Fin 1, (false : Bool) = true := fun h ↦ Bool.false_ne_true (h 0)
        simp only [implies_true, and_true, hnt, and_false, ↓reduceIte, add_zero]
        by_cases hw : w = w0
        · rcases hwiff.mp hw with ⟨h1, h2⟩
          simp only [h1, h2, implies_true, ↓reduceIte, mul_one]
          simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte]
          by_cases h1 : ∀ i : Fin k, w (Fin.castAdd m i) = false
          · have h2 : (fun j : Fin m ↦ w (Fin.natAdd k j)) ≠ x := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
      · have hnf : ¬∀ j : Fin 1, (true : Bool) = false := fun h ↦
          Bool.false_ne_true (h 0).symm
        simp only [implies_true, and_true, hnf, and_false, ↓reduceIte, zero_add]
        by_cases hw : w = w0
        · rcases hwiff.mp hw with ⟨h1, h2⟩
          simp only [h1, h2, implies_true, ↓reduceIte, mul_one]
          simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte]
          by_cases h1 : ∀ i : Fin k, w (Fin.castAdd m i) = true
          · have h2 : (fun j : Fin m ↦ w (Fin.natAdd k j)) ≠ x := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
    simp_rw [hstep]
    have hterm : ∀ w : Fin (k + m) → Bool,
        (seqControlled ctrls).interp y w * (if w = w0 then 1 else 0) =
        if w = w0 then (seqControlled ctrls).interp y w0 else 0 := fun w ↦ by
      by_cases hw : w = w0 <;> simp [hw]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ w0]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false y x, interp_seqControlled M ctrls hctrl]
    simp only [Bool.false_eq_true, ↓reduceIte, prod_ofFn_one]
  · ext y x
    rw [interp_applyCtrl1, heval true y x, interp_seqControlled M ctrls hctrl]
    simp only [↓reduceIte]

/-- Weighted `W`-spider: `((⨂_i Z_box(1, 1, c_i)) ∘ W_k) : ZXWDiag 1 k`. -/
noncomputable def weightedWSpider {k : ℕ} (c : Fin k → ℂ) : ZXWDiag 1 k :=
  (tensPi (fun i : Fin k ↦ ZXWDiag.zBox 1 1 (c i))).comp (wSpider k)

/-- Exact semantics of `weightedWSpider c`: sends `|0⟩ ↦ |0...0⟩` and
`|1⟩ ↦ ∑_i c_i |0...0 1_i 0...0⟩`. -/
theorem interp_weightedWSpider {k : ℕ} (c : Fin k → ℂ) (y : Fin k → Bool) (x : Fin 1 → Bool) :
    (weightedWSpider c).interp y x =
      if x 0 = false then (if bitWeight y = 0 then 1 else 0)
      else (∑ i : Fin k, if y = fun j ↦ decide (j = i) then c i else 0) := by
  rw [weightedWSpider, interp_comp, Matrix.mul_apply]
  have hdiag : ∀ z : Fin k → Bool,
      (tensPi (fun i : Fin k ↦ ZXWDiag.zBox 1 1 (c i))).interp y z =
      if z = y then (∏ i : Fin k, if y i = true then c i else 1) else 0 := by
    intro z
    rw [interp_tensPi, qTensorPi_apply]
    by_cases hzy : z = y
    · subst hzy
      simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [interp_zBox, zBoxMatrix_apply]
      cases z i <;> simp
    · simp only [hzy, ↓reduceIte]
      have hex : ∃ i, z i ≠ y i := by
        by_contra hall; push Not at hall; exact hzy (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [interp_zBox, zBoxMatrix_apply]
      cases hyi : y i <;> cases hzi : z i <;> simp_all
  simp_rw [hdiag]
  have hterm : ∀ z : Fin k → Bool,
      (if z = y then (∏ i : Fin k, if y i = true then c i else 1) else 0) *
        (wSpider k).interp z x =
      if z = y then (∏ i : Fin k, if y i = true then c i else 1) * (wSpider k).interp y x
      else 0 := fun z ↦ by
    by_cases hzy : z = y <;> simp [hzy]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ y]
  simp only [Finset.mem_univ, ↓reduceIte, interp_wSpider]
  cases hx : x 0
  · simp only [↓reduceIte]
    by_cases h0 : bitWeight y = 0
    · simp only [h0, ↓reduceIte, mul_one]
      have hall := (bitWeight_eq_zero_iff y).mp h0
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [hall i, Bool.false_eq_true, ↓reduceIte]
    · simp only [h0, ↓reduceIte, mul_zero]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases h1 : bitWeight y = 1
    · simp only [h1, ↓reduceIte, mul_one]
      rcases (bitWeight_eq_one_iff y).mp h1 with ⟨i₀, hy⟩
      subst hy
      have hprod : (∏ i : Fin k, if decide (i = i₀) = true then c i else 1) = c i₀ := by
        have : ∀ i : Fin k, (if decide (i = i₀) = true then c i else 1) =
            if i = i₀ then c i₀ else 1 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [decide_true, ↓reduceIte]
          · simp only [decide_eq_true_eq, hi, ↓reduceIte]
        simp_rw [this]
        rw [Finset.prod_ite_eq' Finset.univ i₀]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hprod]
      have hsum : ∀ i : Fin k,
          (if (fun j : Fin k ↦ decide (j = i₀)) = (fun j : Fin k ↦ decide (j = i)) then c i
            else 0) =
          if i = i₀ then c i₀ else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]
        · have hne : (fun j : Fin k ↦ decide (j = i₀)) ≠ (fun j : Fin k ↦ decide (j = i)) := by
            intro h
            have h1 := congrFun h i₀
            simp only [decide_true] at h1
            exact hi (decide_eq_true_iff.mp h1.symm).symm
          simp only [hne, hi, ↓reduceIte]
      simp_rw [hsum]
      rw [Finset.sum_ite_eq' Finset.univ i₀]
      simp only [Finset.mem_univ, ↓reduceIte]
    · simp only [h1, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : y ≠ fun j ↦ decide (j = i) := fun h ↦
        h1 ((bitWeight_eq_one_iff y).mpr ⟨i, h⟩)
      simp only [hne, ↓reduceIte]

/-- Section 3, Proposition 3.4: Controlled sum diagram for
controlled matrices `ctrls : Fin k → ZXWDiag (1 + m) m` with complex weights `c : Fin k → ℂ`. -/
noncomputable def ctrlMatrixSum {k m : ℕ} (c : Fin k → ℂ)
    (ctrls : Fin k → ZXWDiag (1 + m) m) : ZXWDiag (1 + m) m :=
  (seqControlled ctrls).comp ((weightedWSpider c).tens (idN m))

/-- Section 3, Proposition 3.4:
Given controlled matrices `M̃_1, ..., M̃_k` for `M_1, ..., M_k` and complex numbers `c_1, ..., c_k`,
`ctrlMatrixSum c ctrls` is a controlled matrix for `∑_i c_i M_i`. -/
theorem isControlledMatrix_ctrlMatrixSum {k m : ℕ} (c : Fin k → ℂ) (M : Fin k → QMatrix m m)
    (ctrls : Fin k → ZXWDiag (1 + m) m) (hctrl : ∀ i, IsControlledMatrix (M i) (ctrls i)) :
    IsControlledMatrix (∑ i : Fin k, c i • M i) (ctrlMatrixSum c ctrls) := by
  constructor
  · ext y x
    rw [interp_applyCtrl0, ctrlMatrixSum, interp_comp, Matrix.mul_apply]
    let w0 : Fin (k + m) → Bool := (splitBits k m).symm (fun _ ↦ false, x)
    have hstep : ∀ w : Fin (k + m) → Bool,
        ((weightedWSpider c).tens (idN m)).interp w ((splitBits 1 m).symm (fun _ ↦ false, x)) =
        if w = w0 then 1 else 0 := by
      intro w
      rw [interp_tens, qKron_apply, interp_weightedWSpider, interp_idN, Matrix.one_apply]
      have hx0 : ((splitBits 1 m).symm (fun _ ↦ false, x)) (Fin.castAdd m 0) = false :=
        splitBits_symm_castAdd 1 m (fun _ ↦ false) x 0
      have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ false, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ false) x j
      rw [hx0, hxm]
      simp only [↓reduceIte, bitWeight_eq_zero_iff]
      have hwiff : (w = w0) ↔
          (∀ i : Fin k, w (Fin.castAdd m i) = false) ∧
          (fun j : Fin m ↦ w (Fin.natAdd k j)) = x := by
        constructor
        · intro h; subst h
          exact ⟨fun i ↦ splitBits_symm_castAdd k m (fun _ ↦ false) x i,
            funext fun j ↦ splitBits_symm_natAdd k m (fun _ ↦ false) x j⟩
        · rintro ⟨h1, h2⟩
          apply (splitBits k m).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]; exact h1 i
          · rw [splitBits_snd]; exact congrFun h2 i
      by_cases hw : w = w0
      · rcases hwiff.mp hw with ⟨h1, h2⟩
        simp only [h1, h2, implies_true, ↓reduceIte, mul_one]
        simp only [hw, ↓reduceIte]
      · simp only [hw, ↓reduceIte]
        by_cases h1 : ∀ i : Fin k, w (Fin.castAdd m i) = false
        · have h2 : (fun j : Fin m ↦ w (Fin.natAdd k j)) ≠ x := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    simp_rw [hstep]
    have hterm : ∀ w : Fin (k + m) → Bool,
        (seqControlled ctrls).interp y w * (if w = w0 then 1 else 0) =
        if w = w0 then (seqControlled ctrls).interp y w0 else 0 := fun w ↦ by
      by_cases hw : w = w0 <;> simp [hw]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ w0]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [interp_seqControlled M ctrls hctrl]
    simp only [Bool.false_eq_true, ↓reduceIte, prod_ofFn_one]
  · ext y x
    rw [interp_applyCtrl1, ctrlMatrixSum, interp_comp, Matrix.mul_apply]
    rw [Fintype.sum_equiv (splitBits k m) _
      (fun p ↦ (seqControlled ctrls).interp y ((splitBits k m).symm p) *
        ((weightedWSpider c).tens (idN m)).interp ((splitBits k m).symm p)
          ((splitBits 1 m).symm (fun _ ↦ true, x)))
      (fun w ↦ by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (b : Fin k → Bool) (z : Fin m → Bool),
        ((weightedWSpider c).tens (idN m)).interp ((splitBits k m).symm (b, z))
          ((splitBits 1 m).symm (fun _ ↦ true, x)) =
        (∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0) *
          (if z = x then 1 else 0) := by
      intro b z
      rw [interp_tens, qKron_apply, interp_weightedWSpider, interp_idN, Matrix.one_apply]
      have hx0 : ((splitBits 1 m).symm (fun _ ↦ true, x)) (Fin.castAdd m 0) = true :=
        splitBits_symm_castAdd 1 m (fun _ ↦ true) x 0
      have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ true, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ true) x j
      have hwb : (fun i : Fin k ↦ (splitBits k m).symm (b, z) (Fin.castAdd m i)) = b :=
        funext fun i ↦ splitBits_symm_castAdd k m b z i
      have hwz : (fun j : Fin m ↦ (splitBits k m).symm (b, z) (Fin.natAdd k j)) = z :=
        funext fun j ↦ splitBits_symm_natAdd k m b z j
      rw [hx0, hxm, hwb, hwz]
      simp only [Bool.true_eq_false, ↓reduceIte]
    simp_rw [hstep]
    have hinner : ∀ b : Fin k → Bool,
        (∑ z : Fin m → Bool,
          (seqControlled ctrls).interp y ((splitBits k m).symm (b, z)) *
            ((∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0) *
              (if z = x then 1 else 0))) =
        (seqControlled ctrls).interp y ((splitBits k m).symm (b, x)) *
          (∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0) := by
      intro b
      have ht : ∀ z : Fin m → Bool,
          (seqControlled ctrls).interp y ((splitBits k m).symm (b, z)) *
            ((∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0) *
              (if z = x then 1 else 0)) =
          if z = x then
            (seqControlled ctrls).interp y ((splitBits k m).symm (b, x)) *
              (∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0)
          else 0 := fun z ↦ by
        by_cases hz : z = x <;> simp [hz]
      simp_rw [ht]
      rw [Finset.sum_ite_eq' Finset.univ x]
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ht : ∀ b : Fin k → Bool,
        (seqControlled ctrls).interp y ((splitBits k m).symm (b, x)) *
          (if b = fun j ↦ decide (j = i) then c i else 0) =
        if b = fun j ↦ decide (j = i) then
          (seqControlled ctrls).interp y ((splitBits k m).symm (fun j ↦ decide (j = i), x)) * c i
        else 0 := fun b ↦ by
      by_cases hb : b = fun j ↦ decide (j = i) <;> simp [hb]
    simp_rw [ht]
    rw [Finset.sum_ite_eq' Finset.univ (fun j ↦ decide (j = i))]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [interp_seqControlled M ctrls hctrl, prod_ofFn_single M i, Matrix.smul_apply, smul_eq_mul,
      mul_comm]

/-- Tensor product of `k` diagrams of identical shape `n → m`, giving `ZXWDiag (k * n) (k * m)`. -/
def tensPiRect {n m : ℕ} : {k : ℕ} → (Fin k → ZXWDiag n m) → ZXWDiag (k * n) (k * m)
  | 0, _ => (ZXWDiag.empty).cast (Nat.zero_mul n).symm (Nat.zero_mul m).symm
  | k + 1, f =>
      ((tensPiRect (fun i : Fin k ↦ f i.castSucc)).tens (f (Fin.last k))).cast
        (Nat.succ_mul k n).symm (Nat.succ_mul k m).symm

/-- Exact entrywise interpretation of `tensPiRect`. -/
theorem interp_tensPiRect {k n m : ℕ} (f : Fin k → ZXWDiag n m)
    (y : Fin (k * m) → Bool) (x : Fin (k * n) → Bool) :
    (tensPiRect f).interp y x =
      ∏ i : Fin k, (f i).interp
        (fun j : Fin m ↦ y ⟨i.val * m + j.val, by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
            _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
        (fun j : Fin n ↦ x ⟨i.val * n + j.val, by
          calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
            _ ≤ k * n := Nat.mul_le_mul_right n i.isLt⟩) := by
  induction k with
  | zero =>
    rw [tensPiRect, interp_cast, qCast_apply, interp_empty, Finset.univ_eq_empty,
      Finset.prod_empty, Matrix.one_apply]
    have h0 : (fun i : Fin 0 ↦ y (Fin.cast (Nat.zero_mul m).symm i)) =
        (fun j : Fin 0 ↦ x (Fin.cast (Nat.zero_mul n).symm j)) := funext fun i ↦ Fin.elim0 i
    simp only [h0, ↓reduceIte]
  | succ k ih =>
    rw [tensPiRect, interp_cast, qCast_apply, interp_tens, qKron_apply, Fin.prod_univ_castSucc]
    rw [ih (fun i : Fin k ↦ f i.castSucc)]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
    · congr 1

/-- Grid transpose permutation on `Fin (k * m)`: sends row-major `(i, j) ↦ i * m + j` to
column-major `j * k + i` (seen in `Fin (k * m)` via `m * k = k * m`). -/
def gridTransposeEquiv (k m : ℕ) : Equiv.Perm (Fin (k * m)) where
  toFun p :=
    if hk : k = 0 then
      False.elim (by have h : p.val < 0 * m := lt_of_lt_of_eq p.isLt (by rw [hk]); omega)
    else if hm : m = 0 then
      False.elim (by have h : p.val < k * 0 := lt_of_lt_of_eq p.isLt (by rw [hm]); omega)
    else
      ⟨(p.val % m) * k + p.val / m, by
        have hlt1 : p.val / m < k :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm k m))
        have hlt2 : p.val % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
        calc (p.val % m) * k + p.val / m < (p.val % m) * k + k := Nat.add_lt_add_left hlt1 _
          _ = (p.val % m + 1) * k := (Nat.succ_mul _ _).symm
          _ ≤ m * k := Nat.mul_le_mul_right k hlt2
          _ = k * m := Nat.mul_comm m k⟩
  invFun q :=
    if hk : k = 0 then
      False.elim (by have h : q.val < 0 * m := lt_of_lt_of_eq q.isLt (by rw [hk]); omega)
    else if hm : m = 0 then
      False.elim (by have h : q.val < k * 0 := lt_of_lt_of_eq q.isLt (by rw [hm]); omega)
    else
      ⟨(q.val % k) * m + q.val / k, by
        have hlt1 : q.val / k < m := Nat.div_lt_of_lt_mul q.isLt
        have hlt2 : q.val % k < k := Nat.mod_lt _ (Nat.pos_of_ne_zero hk)
        calc (q.val % k) * m + q.val / k < (q.val % k) * m + m := Nat.add_lt_add_left hlt1 _
          _ = (q.val % k + 1) * m := (Nat.succ_mul _ _).symm
          _ ≤ k * m := Nat.mul_le_mul_right m hlt2⟩
  left_inv p := by
    by_cases hk : k = 0
    · exfalso; have h : p.val < 0 * m := lt_of_lt_of_eq p.isLt (by rw [hk]); omega
    · by_cases hm : m = 0
      · exfalso; have h : p.val < k * 0 := lt_of_lt_of_eq p.isLt (by rw [hm]); omega
      · simp only [hk, hm, ↓reduceDIte]
        have hlt1 : p.val / m < k :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm k m))
        have hmod : ((p.val % m) * k + p.val / m) % k = p.val / m := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1]
        have hdiv : ((p.val % m) * k + p.val / m) / k = p.val % m := by
          rw [Nat.mul_comm (p.val % m) k, Nat.mul_add_div (Nat.pos_of_ne_zero hk),
            Nat.div_eq_of_lt hlt1, Nat.add_zero]
        exact Fin.ext (by
          dsimp only
          rw [hmod, hdiv, Nat.mul_comm (p.val / m) m, Nat.div_add_mod])
  right_inv q := by
    by_cases hk : k = 0
    · exfalso; have h : q.val < 0 * m := lt_of_lt_of_eq q.isLt (by rw [hk]); omega
    · by_cases hm : m = 0
      · exfalso; have h : q.val < k * 0 := lt_of_lt_of_eq q.isLt (by rw [hm]); omega
      · simp only [hk, hm, ↓reduceDIte]
        have hlt1 : q.val / k < m := Nat.div_lt_of_lt_mul q.isLt
        have hmod : ((q.val % k) * m + q.val / k) % m = q.val / k := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1]
        have hdiv : ((q.val % k) * m + q.val / k) / m = q.val % k := by
          rw [Nat.mul_comm (q.val % k) m, Nat.mul_add_div (Nat.pos_of_ne_zero hm),
            Nat.div_eq_of_lt hlt1, Nat.add_zero]
        exact Fin.ext (by
          dsimp only
          rw [hmod, hdiv, Nat.mul_comm (q.val / k) k, Nat.div_add_mod])

/-- Action of `gridTransposeEquiv` on `(i, j) ↦ i * m + j`. -/
theorem gridTransposeEquiv_apply {k m : ℕ} (i : Fin k) (j : Fin m) :
    (gridTransposeEquiv k m ⟨i.val * m + j.val, by
      calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
        _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩).val = j.val * k + i.val := by
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  simp only [gridTransposeEquiv, Equiv.coe_fn_mk, hk, hm, ↓reduceDIte]
  have hmod : (i.val * m + j.val) % m = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hdiv : (i.val * m + j.val) / m = i.val := by
    rw [Nat.mul_comm i.val m, Nat.mul_add_div (Nat.pos_of_ne_zero hm),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  rw [hmod, hdiv]

/-- Action of `(gridTransposeEquiv k m).symm` on `(j, i) ↦ j * k + i`. -/
theorem gridTransposeEquiv_symm_apply {k m : ℕ} (i : Fin k) (j : Fin m) :
    ((gridTransposeEquiv k m).symm ⟨j.val * k + i.val, by
      calc j.val * k + i.val < j.val * k + k := Nat.add_lt_add_left i.isLt _
        _ = (j.val + 1) * k := (Nat.succ_mul j.val k).symm
        _ ≤ m * k := Nat.mul_le_mul_right k j.isLt
        _ = k * m := Nat.mul_comm m k⟩).val = i.val * m + j.val := by
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  simp only [gridTransposeEquiv, Equiv.coe_fn_symm_mk, hk, hm, ↓reduceDIte]
  have hmod : (j.val * k + i.val) % k = i.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (j.val * k + i.val) / k = j.val := by
    rw [Nat.mul_comm j.val k, Nat.mul_add_div (Nat.pos_of_ne_zero hk),
      Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  rw [hmod, hdiv]

/-- Section 3, Proposition 3.5: Controlled sum diagram for
controlled states `ctrls : Fin k → ZXWDiag 1 m` with complex weights `c : Fin k → ℂ`. -/
noncomputable def ctrlStateSum {k m : ℕ} (c : Fin k → ℂ)
    (ctrls : Fin k → ZXWDiag 1 m) : ZXWDiag 1 m :=
  let merge : ZXWDiag (m * k) m :=
    (tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)
  let route : ZXWDiag (k * m) (m * k) :=
    (permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m)
  let parallel : ZXWDiag k (k * m) :=
    (tensPiRect ctrls).cast (Nat.mul_one k) rfl
  merge.comp (route.comp (parallel.comp (weightedWSpider c)))

/-- Section 3, Proposition 3.5:
Given controlled states `Ṽ_1, ..., Ṽ_k` for `V_1, ..., V_k` and complex numbers `c_1, ..., c_k`,
`ctrlStateSum c ctrls` is a controlled state for `∑_i c_i V_i`. -/
theorem isControlledState_ctrlStateSum {k m : ℕ} (c : Fin k → ℂ) (V : Fin k → QMatrix m 0)
    (ctrls : Fin k → ZXWDiag 1 m) (hctrl : ∀ i, IsControlledState (V i) (ctrls i)) :
    IsControlledState (∑ i : Fin k, c i • V i) (ctrlStateSum c ctrls) := by
  have hmerge_route : ∀ (y : Fin m → Bool) (w : Fin (k * m) → Bool),
      (((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
        ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).interp y w =
      ∏ j : Fin m, if y j = xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
            _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
        then 1 else 0 := by
    intro y w
    rw [interp_comp, Matrix.mul_apply]
    let u0 : Fin (m * k) → Bool := fun q ↦
      w ((gridTransposeEquiv k m).symm (Fin.cast (Nat.mul_comm m k) q))
    have hperm : ∀ u : Fin (m * k) → Bool,
        ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m)).interp u w =
        if u = u0 then 1 else 0 := by
      intro u
      rw [interp_cast, qCast_apply, interp_permDiag]
      have hiff : ((fun i : Fin (k * m) ↦ u (Fin.cast (Nat.mul_comm k m) i)) ∘
          gridTransposeEquiv k m = w) ↔ u = u0 := by
        constructor
        · intro h
          funext q
          have := congrFun h ((gridTransposeEquiv k m).symm (Fin.cast (Nat.mul_comm m k) q))
          simpa only [Function.comp_apply, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl,
            id_eq] using this
        · intro h; subst h
          funext p
          simp only [Function.comp_apply, u0, Fin.cast_cast, Fin.cast_refl, id_eq,
            Equiv.symm_apply_apply]
      simp only [Fin.cast_refl, id_eq]
      simp only [hiff]
    simp_rw [hperm]
    have ht : ∀ u : Fin (m * k) → Bool,
        ((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).interp y u *
          (if u = u0 then 1 else 0) =
        if u = u0 then
          ((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).interp
            y u0
        else 0 := fun u ↦ by by_cases hu : u = u0 <;> simp [hu]
    simp_rw [ht]
    rw [Finset.sum_ite_eq' Finset.univ u0]
    simp only [Finset.mem_univ, ↓reduceIte, interp_cast, qCast_apply, interp_tensPiRect]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [interp_pinkSpider, xorBits_one]
    have hyj : y (Fin.cast (Nat.mul_one m) ⟨j.val * 1 + (0 : Fin 1).val, by omega⟩) = y j := by
      congr 1; exact Fin.ext (by simp only [Fin.val_cast, Nat.mul_one, Fin.val_zero, Nat.add_zero])
    rw [hyj]
    have harg : (fun i : Fin k ↦ u0 (Fin.cast rfl ⟨j.val * k + i.val, by
        calc j.val * k + i.val < j.val * k + k := Nat.add_lt_add_left i.isLt _
          _ = (j.val + 1) * k := (Nat.succ_mul j.val k).symm
          _ ≤ m * k := Nat.mul_le_mul_right k j.isLt⟩)) =
        (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
            _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩) := by
      funext i
      simp only [u0, Fin.cast_refl, id_eq]
      congr 1
      exact Fin.ext (gridTransposeEquiv_symm_apply i j)
    rw [harg]
    cases y j <;>
      cases xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
        calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
          _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩) <;> simp
  have hcomp_mr : ∀ (b : Fin k → Bool) (y : Fin m → Bool),
      ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
        ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
        ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y b =
      ∑ w : Fin (k * m) → Bool,
        (∏ j : Fin m, if y j = xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          then 1 else 0) *
        (∏ i : Fin k, (ctrls i).interp
          (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          (fun _ ↦ b i)) := by
    intro b y
    rw [interp_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmerge_route y w, interp_cast, qCast_apply, interp_tensPiRect]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    funext l
    congr 1
    exact Fin.ext (by simp only [Fin.val_cast, Nat.mul_one, Fin.eq_zero l, Fin.val_zero,
      Nat.add_zero])
  have hbranch0 : ∀ y : Fin m → Bool,
      ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
        ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
        ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun _ ↦ false) =
      (ket0N m).interp y ![] := by
    intro y
    rw [hcomp_mr]
    have hprod : ∀ w : Fin (k * m) → Bool,
        (∏ i : Fin k, (ctrls i).interp
          (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          (fun _ ↦ false)) =
        if w = fun _ ↦ false then 1 else 0 := by
      intro w
      have hfactor : ∀ i : Fin k,
          (ctrls i).interp
            (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
              calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
            (fun _ ↦ false) =
          if ∀ j : Fin m, w ⟨i.val * m + j.val, by
              calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ = false then 1 else 0 := fun i ↦ by
        rw [isControlledState_entry (hctrl i) false, interp_ket0N]
        simp only [Bool.false_eq_true, ↓reduceIte]
      simp_rw [hfactor]
      by_cases hw : w = fun _ ↦ false
      · subst hw
        simp only [implies_true, ↓reduceIte, Finset.prod_const_one]
      · simp only [hw, ↓reduceIte]
        have hex : ∃ p : Fin (k * m), w p ≠ false := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        rcases hex with ⟨p, hp⟩
        have hm0 : m ≠ 0 := by
          intro hm; have h : p.val < k * 0 := lt_of_lt_of_eq p.isLt (by rw [hm]); omega
        let i : Fin k := ⟨p.val / m,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm k m))⟩
        let j : Fin m := ⟨p.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hnot : ¬∀ j' : Fin m, w ⟨i.val * m + j'.val, by
            calc i.val * m + j'.val < i.val * m + m := Nat.add_lt_add_left j'.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ = false := by
          intro hall
          have hj := hall j
          have hp_eq : (⟨i.val * m + j.val, by
              calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ : Fin (k * m)) = p :=
            Fin.ext (by
              change (p.val / m) * m + p.val % m = p.val
              rw [Nat.mul_comm (p.val / m) m, Nat.div_add_mod])
          rw [hp_eq] at hj
          exact hp hj
        simp only [hnot, ↓reduceIte]
    simp_rw [hprod]
    have ht : ∀ w : Fin (k * m) → Bool,
        (∏ j : Fin m, if y j = xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          then (1 : ℂ) else 0) * (if w = fun _ ↦ false then 1 else 0) =
        if w = fun _ ↦ false then
          ∏ j : Fin m, if y j = xorBits (fun _ : Fin k ↦ false) then (1 : ℂ) else 0
        else 0 := fun w ↦ by
      by_cases hw : w = fun _ ↦ false
      · subst hw; simp only [↓reduceIte, mul_one]
      · simp only [hw, ↓reduceIte, mul_zero]
    calc
      (∑ w : Fin (k * m) → Bool,
          (∏ j : Fin m, if y j = xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
              calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
            then (1 : ℂ) else 0) * (if w = fun _ ↦ false then 1 else 0))
        = ∑ w : Fin (k * m) → Bool, if w = fun _ ↦ false then
            ∏ j : Fin m, if y j = xorBits (fun _ : Fin k ↦ false) then (1 : ℂ) else 0
          else 0 := Finset.sum_congr rfl fun w _ ↦ ht w
      _ = ∏ j : Fin m, if y j = xorBits (fun _ : Fin k ↦ false) then (1 : ℂ) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin (k * m) ↦ false),
            ite_eq_left (Finset.mem_univ _)]
      _ = (ket0N m).interp y ![] := by
          rw [interp_ket0N]
          have hxor0 : xorBits (fun _ : Fin k ↦ false) = false :=
            xorBits_of_bitWeight_eq_zero ((bitWeight_eq_zero_iff _).mpr (fun _ ↦ rfl))
          rw [hxor0]
          by_cases hy : ∀ j : Fin m, y j = false
          · simp only [hy, implies_true, ↓reduceIte, Finset.prod_const_one]
          · simp only [hy, ↓reduceIte]
            push Not at hy
            rcases hy with ⟨j, hj⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            exact ite_eq_right hj
  have hbranch1 : ∀ (i₀ : Fin k) (y : Fin m → Bool),
      ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
        ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
        ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun i ↦ decide (i = i₀)) =
      V i₀ y ![] := by
    intro i₀ y
    rw [hcomp_mr]
    let wY : Fin (k * m) → Bool := fun p ↦
      if hm : m = 0 then false
      else if p.val / m = i₀.val then y ⟨p.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
      else false
    have hterm : ∀ w : Fin (k * m) → Bool,
        (∏ j : Fin m, if y j = xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          then 1 else 0) *
        (∏ i : Fin k, (ctrls i).interp
          (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
          (fun _ ↦ decide (i = i₀))) =
        if w = wY then V i₀ y ![] else 0 := by
      intro w
      by_cases hw_other : ∀ (i : Fin k), i ≠ i₀ → ∀ j : Fin m,
          w ⟨i.val * m + j.val, by
            calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ = false
      · have hprod_ctrl :
            (∏ i : Fin k, (ctrls i).interp
              (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
                calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                  _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                  _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
              (fun _ ↦ decide (i = i₀))) =
            V i₀ (fun j : Fin m ↦ w ⟨i₀.val * m + j.val, by
              calc i₀.val * m + j.val < i₀.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩) ![] := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrest : (∏ i ∈ Finset.univ.erase i₀, (ctrls i).interp
              (fun j : Fin m ↦ w ⟨i.val * m + j.val, by
                calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                  _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                  _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩)
              (fun _ ↦ decide (i = i₀))) = 1 := by
            refine Finset.prod_eq_one fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            rw [isControlledState_entry (hctrl i) (decide (i = i₀))]
            simp only [decide_eq_true_eq, hne, ↓reduceIte, interp_ket0N, hw_other i hne,
              implies_true]
          rw [hrest, mul_one, isControlledState_entry (hctrl i₀) (decide (i₀ = i₀))]
          simp only [decide_true, ↓reduceIte]
        rw [hprod_ctrl]
        have hxor_each : ∀ j : Fin m,
            xorBits (fun i : Fin k ↦ w ⟨i.val * m + j.val, by
              calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩) =
            w ⟨i₀.val * m + j.val, by
              calc i₀.val * m + j.val < i₀.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩ := by
          intro j
          cases hval : w ⟨i₀.val * m + j.val, by
              calc i₀.val * m + j.val < i₀.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩
          · apply xorBits_of_bitWeight_eq_zero
            rw [bitWeight_eq_zero_iff]
            intro i
            by_cases hi : i = i₀
            · subst hi; exact hval
            · exact hw_other i hi j
          · apply xorBits_of_bitWeight_eq_one
            rw [bitWeight_eq_one_iff]
            refine ⟨i₀, funext fun i ↦ ?_⟩
            by_cases hi : i = i₀
            · subst hi; simp only [decide_true]; exact hval
            · simp only [hi, decide_false]; exact hw_other i hi j
        simp_rw [hxor_each]
        by_cases hwy : ∀ j : Fin m, y j = w ⟨i₀.val * m + j.val, by
            calc i₀.val * m + j.val < i₀.val * m + m := Nat.add_lt_add_left j.isLt _
              _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
              _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩
        · have hw_eq : w = wY := by
            funext p
            have hm0 : m ≠ 0 := by
              intro hm; have h : p.val < k * 0 := lt_of_lt_of_eq p.isLt (by rw [hm]); omega
            let i : Fin k := ⟨p.val / m,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm k m))⟩
            let j : Fin m := ⟨p.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
            have hp_eq : p = ⟨i.val * m + j.val, by
                calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
                  _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                  _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ :=
              Fin.ext (by
                change p.val = (p.val / m) * m + p.val % m
                rw [Nat.mul_comm (p.val / m) m, Nat.div_add_mod])
            simp only [wY, hm0, ↓reduceDIte]
            by_cases hi : i = i₀
            · have hdiv : p.val / m = i₀.val := congrArg Fin.val hi
              simp only [hdiv, ↓reduceIte]
              have hmod : (i₀.val * m + j.val) % m = j.val := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
              have hpmod : (⟨p.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩ : Fin m) = j := rfl
              rw [hpmod, hp_eq, hi]
              exact (hwy j).symm
            · have hdiv : p.val / m ≠ i₀.val := fun h ↦ hi (Fin.ext h)
              simp only [hdiv, ↓reduceIte]
              rw [hp_eq]
              exact hw_other i hi j
          have hvec : (fun j : Fin m ↦ w ⟨i₀.val * m + j.val, by
              calc i₀.val * m + j.val < i₀.val * m + m := Nat.add_lt_add_left j.isLt _
                _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩) = y :=
            funext fun j ↦ (hwy j).symm
          rw [hvec]
          simp only [hw_eq, hwy, ↓reduceIte, Finset.prod_const_one, one_mul]
        · have hw_ne : w ≠ wY := by
            intro h; subst h
            apply hwy; intro j
            have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
            simp only [wY, hm0, ↓reduceDIte]
            have hdiv : (i₀.val * m + j.val) / m = i₀.val := by
              rw [Nat.mul_comm i₀.val m, Nat.mul_add_div (Nat.pos_of_ne_zero hm0),
                Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            have hmod : (i₀.val * m + j.val) % m = j.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
            simp only [hdiv, ↓reduceIte]
            congr 1; exact Fin.ext hmod.symm
          simp only [hw_ne, ↓reduceIte]
          push Not at hwy
          rcases hwy with ⟨j, hj⟩
          have hz : (∏ j' : Fin m, if y j' = w ⟨i₀.val * m + j'.val, by
              calc i₀.val * m + j'.val < i₀.val * m + m := Nat.add_lt_add_left j'.isLt _
                _ = (i₀.val + 1) * m := (Nat.succ_mul i₀.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i₀.isLt⟩ then (1 : ℂ) else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            exact ite_eq_right hj
          exact mul_eq_zero_of_left hz _
      · have hw_ne : w ≠ wY := by
          intro h; subst h
          apply hw_other
          intro i hi j
          have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
          simp only [wY, hm0, ↓reduceDIte]
          have hdiv : (i.val * m + j.val) / m = i.val := by
            rw [Nat.mul_comm i.val m, Nat.mul_add_div (Nat.pos_of_ne_zero hm0),
              Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hne : i.val ≠ i₀.val := fun h ↦ hi (Fin.ext h)
          simp only [hdiv, hne, ↓reduceIte]
        simp only [hw_ne, ↓reduceIte]
        push Not at hw_other
        rcases hw_other with ⟨i, hi, j, hj⟩
        have hz : (∏ i' : Fin k, (ctrls i').interp
            (fun j' : Fin m ↦ w ⟨i'.val * m + j'.val, by
              calc i'.val * m + j'.val < i'.val * m + m := Nat.add_lt_add_left j'.isLt _
                _ = (i'.val + 1) * m := (Nat.succ_mul i'.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i'.isLt⟩)
            (fun _ ↦ decide (i' = i₀))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [isControlledState_entry (hctrl i) (decide (i = i₀))]
          simp only [decide_eq_true_eq, hi, ↓reduceIte, interp_ket0N]
          have hnot : ¬∀ j' : Fin m, w ⟨i.val * m + j'.val, by
              calc i.val * m + j'.val < i.val * m + m := Nat.add_lt_add_left j'.isLt _
                _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
                _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩ = false := fun hall ↦ hj (hall j)
          simp only [hnot, ↓reduceIte]
        rw [hz, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ wY]
    simp only [Finset.mem_univ, ↓reduceIte]
  constructor
  · ext y x
    have hx : x = ![] := funext fun i ↦ Fin.elim0 i
    subst hx
    rw [interp_comp_ket0, ctrlStateSum]
    have hassoc :
        (((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          (((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m)).comp
            (((tensPiRect ctrls).cast (Nat.mul_one k) rfl).comp (weightedWSpider c)))).interp =
        ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
          ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp * (weightedWSpider c).interp := by
      simp only [interp_comp, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp_rw [interp_weightedWSpider]
    have ht : ∀ b : Fin k → Bool,
        ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
          ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y b *
          (if True then (if bitWeight b = 0 then (1 : ℂ) else 0) else
            ∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0) =
        if b = fun _ ↦ false then
          ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
            ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
            ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun _ ↦ false)
        else 0 := fun b ↦ by
      simp only [↓reduceIte, bitWeight_eq_zero_iff]
      by_cases hb : b = fun _ ↦ false
      · subst hb; simp only [implies_true, ↓reduceIte, mul_one]
      · have hnot : ¬∀ i : Fin k, b i = false := fun h ↦ hb (funext h)
        simp only [hb, hnot, ↓reduceIte, mul_zero]
    calc
      (∑ b : Fin k → Bool,
          ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
            ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
            ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y b *
            (if True then (if bitWeight b = 0 then (1 : ℂ) else 0) else
              ∑ i : Fin k, if b = fun j ↦ decide (j = i) then c i else 0))
        = ∑ b : Fin k → Bool, if b = fun _ ↦ false then
            ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
              ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
              ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun _ ↦ false)
          else 0 := Finset.sum_congr rfl fun b _ ↦ ht b
      _ = ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
            ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
            ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun _ ↦ false) := by
          rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin k ↦ false),
            ite_eq_left (Finset.mem_univ _)]
      _ = (ket0N m).interp y ![] := hbranch0 y
  · ext y x
    have hx : x = ![] := funext fun i ↦ Fin.elim0 i
    subst hx
    rw [interp_comp_ket1, ctrlStateSum]
    have hassoc :
        (((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          (((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m)).comp
            (((tensPiRect ctrls).cast (Nat.mul_one k) rfl).comp (weightedWSpider c)))).interp =
        ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
          ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp * (weightedWSpider c).interp := by
      simp only [interp_comp, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp_rw [interp_weightedWSpider]
    simp only [Bool.true_eq_false, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ht : ∀ b : Fin k → Bool,
        ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
          ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
          ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y b *
          (if b = fun j ↦ decide (j = i) then c i else 0) =
        if b = fun j ↦ decide (j = i) then
          ((((tensPiRect (fun _ : Fin m ↦ pinkSpider k 1 false)).cast rfl (Nat.mul_one m)).comp
            ((permDiag (gridTransposeEquiv k m)).cast rfl (Nat.mul_comm k m))).comp
            ((tensPiRect ctrls).cast (Nat.mul_one k) rfl)).interp y (fun j ↦ decide (j = i)) * c i
        else 0 := fun b ↦ by
      by_cases hb : b = fun j ↦ decide (j = i) <;> simp [hb]
    simp_rw [ht]
    rw [Finset.sum_ite_eq' Finset.univ (fun j ↦ decide (j = i)), ite_eq_left (Finset.mem_univ _),
      hbranch1 i y, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Controlled Pauli `X` diagram `(⟨+| ⊗ I) ∘ CNOT : ZXWDiag (1 + 1) 1`. -/
noncomputable def ctrlPauliXDiag : ZXWDiag (1 + 1) 1 :=
  (((ZXWDiag.zBox 1 0 1).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)).comp cnotDiag

/-- Joint non-vacuity witness for `IsControlledMatrix`: `ctrlPauliXDiag` is a controlled matrix
for `pauliXDiag.interp` (non-identity, non-zero). -/
theorem isControlledMatrix_ctrlPauliX :
    IsControlledMatrix pauliXDiag.interp ctrlPauliXDiag := by
  have heval : ∀ (b : Bool) (y x : Fin 1 → Bool),
      ctrlPauliXDiag.interp y ((splitBits 1 1).symm (fun _ ↦ b, x)) =
      if y 0 = (x 0 ^^ b) then 1 else 0 := by
    intro b y x
    rw [ctrlPauliXDiag, interp_comp, Matrix.mul_apply, sum_fin2_bool]
    simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
      interp_id, Matrix.one_apply, interp_cnotDiag, IsEmpty.forall_iff, true_and, funext_iff,
      Fin.forall_fin_one]
    have h0 : (splitBits 1 1).symm (fun _ ↦ b, x) (0 : Fin (1 + 1)) = b :=
      splitBits_symm_castAdd 1 1 (fun _ ↦ b) x 0
    have h1 : (splitBits 1 1).symm (fun _ ↦ b, x) (1 : Fin (1 + 1)) = x 0 :=
      splitBits_symm_natAdd 1 1 (fun _ ↦ b) x 0
    rw [h0, h1]
    cases b <;> cases hy : y 0 <;> cases hx : x 0 <;> simp [hy]
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false y x, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
  · ext y x
    rw [interp_applyCtrl1, heval true y x, interp_pauliXDiag]
    cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Controlled Pauli `Z` diagram `(⟨+| ⊗ I) ∘ CZ : ZXWDiag (1 + 1) 1`. -/
noncomputable def ctrlPauliZDiag : ZXWDiag (1 + 1) 1 :=
  (((ZXWDiag.zBox 1 0 1).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)).comp czDiag

/-- Joint non-vacuity witness for `IsControlledMatrix`: `ctrlPauliZDiag` is a controlled matrix
for `pauliZDiag.interp`. -/
theorem isControlledMatrix_ctrlPauliZ :
    IsControlledMatrix pauliZDiag.interp ctrlPauliZDiag := by
  have heval : ∀ (b : Bool) (y x : Fin 1 → Bool),
      ctrlPauliZDiag.interp y ((splitBits 1 1).symm (fun _ ↦ b, x)) =
      if y 0 = x 0 then (if b && x 0 then -1 else 1) else 0 := by
    intro b y x
    rw [ctrlPauliZDiag, interp_comp, Matrix.mul_apply, sum_fin2_bool]
    simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
      interp_id, Matrix.one_apply, interp_czDiag, IsEmpty.forall_iff, true_and, funext_iff,
      Fin.forall_fin_one]
    have h0 : (splitBits 1 1).symm (fun _ ↦ b, x) (0 : Fin 2) = b :=
      splitBits_symm_castAdd 1 1 (fun _ ↦ b) x 0
    have h1 : (splitBits 1 1).symm (fun _ ↦ b, x) (1 : Fin 2) = x 0 :=
      splitBits_symm_natAdd 1 1 (fun _ ↦ b) x 0
    cases b <;> cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx, h0, h1]
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false y x, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
  · ext y x
    rw [interp_applyCtrl1, heval true y x, interp_pauliZDiag]
    cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- Joint non-vacuity witness for `IsControlledState`: `ZXWDiag.id` is a controlled state for
`|1⟩` (since `I |0⟩ = |0⟩` and `I |1⟩ = |1⟩`). -/
theorem isControlledState_id_ket1 : IsControlledState ket1.interp ZXWDiag.id := by
  constructor
  · ext y x
    rw [interp_comp_ket0, interp_id, Matrix.one_apply, interp_ket0N]
    have hiff : (y = fun _ ↦ false) ↔ ∀ i : Fin 1, y i = false := by
      constructor
      · intro h i; rw [h]
      · intro h; funext i; exact h i
    simp only [hiff]
  · ext y x
    rw [interp_comp_ket1, interp_id, Matrix.one_apply, interp_ket1]
    have hiff : (y = fun _ ↦ true) ↔ y 0 = true := by
      constructor
      · intro h; rw [h]
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    simp only [hiff]

end ZXWDiag

end Papers.arxiv_2212_04462
