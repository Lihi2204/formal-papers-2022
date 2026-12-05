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

public import Papers.arxiv_2212_04462.AppendixLemmas
public import Papers.arxiv_2212_04462.Controlled

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Representing Hamiltonians in ZXW Calculus (Section 6 & Appendix A.1)

This module formalizes Section 6 and Appendix A.1 Lemma of `arXiv:2212.04462`:
1. Lemma 6.1: controlled and uncontrolled ZXW representation of any
   sum `∑_i α_i c_i⁻¹ (⨂_j D(a_{ij})) c_i` of conjugated tensor products of diagonal gates
   `D(a) = |0⟩⟨0| + a |1⟩⟨1|`.
2. Theorem 6.2: controlled-Pauli gadget representation of any Pauli
   Hamiltonian `∑_i α_i ⨂_j P_{ij}`, with legs strictly on qubits where `P_{ij} ≠ I`, Clifford
   conjugations `P_{ij} = c_{ij}† Z c_{ij}`, central pink XOR spider, and Hadamard edge to the
   control wire.
3. Example 6.3: explicit 3-qubit Hamiltonian
   `H = X₁X₂ + X₂X₃ - Z₁ - Z₂ - Z₃`.
4. Appendix A.1 Lemma: swapping two anticommuting controlled Pauli
   gadgets introduces a `CZ` (Hadamard edge) between their control wires.
5. Proposition 6.4: commutativity of controlled sums of Pauli
   Hamiltonians (even for anticommuting terms), via `czDiag ∘ w1to2 = w1to2` and `(Sym)`.

## Main definitions

- `ZXWDiag.ctrlDiag1`, `ZXWDiag.ctrlDiagTensor`, `ZXWDiag.ctrlConjDiag`,
  `ZXWDiag.sumConjDiagDiag`: Section 6 Lemma 6.1 diagrams.
- `ZXWDiag.PauliOp`, `ZXWDiag.pauliStringMatrix`: single-qubit Pauli operators `{I, X, Y, Z}` and
  `m`-qubit Pauli strings.
- `ZXWDiag.ctrlPauliGadgetDiag`, `ZXWDiag.ctrlPauliSumDiag`, `ZXWDiag.pauliHamiltonianDiag`:
  Theorem 6.2 controlled-Pauli and Pauli-Hamiltonian diagrams.
- `ZXWDiag.ex1Coeffs`, `ZXWDiag.ex1Paulis`: Example 6.3.

## Main results

- `ZXWDiag.isControlledMatrix_ctrlSumConjDiag`, `ZXWDiag.interp_sumConjDiagDiag`: Lemma 6.1.
- `ZXWDiag.isControlledMatrix_ctrlPauliGadgetDiag`, `ZXWDiag.interp_pauliHamiltonianDiag`:
  Theorem 6.2.
- `ZXWDiag.example_hamiexample1`: Example 6.3.
- `ZXWDiag.lemma_pauli_anticommute_cz`: Appendix A.1 Lemma.
- `ZXWDiag.czDiag_comp_w1to2`, `ZXWDiag.prop_pauliSum_comm`, `ZXWDiag.ctrlPauliSumDiag_perm`:
  Proposition 6.4.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-! ### Section 6, Lemma 6.1 -/

/-- Controlled 1-qubit diagonal gate `D(a) = |0⟩⟨0| + a |1⟩⟨1|`, built from `cphaseDiag a`
(equivalently `cphaseTriangleDiag a` by Appendix A.1 Lemma 10 `lemma_general_phase_gate`). -/
def ctrlDiag1 (a : ℂ) : ZXWDiag (1 + 1) 1 :=
  (((ZXWDiag.zBox 1 0 1).tens ZXWDiag.id).cast rfl (Nat.zero_add 1)).comp (cphaseDiag a)

theorem interp_ctrlDiag1 (a : ℂ) (y : Fin 1 → Bool) (x : Fin (1 + 1) → Bool) :
    (ctrlDiag1 a).interp y x =
      if y 0 = x 1 then (if x 0 && x 1 then a else 1) else 0 := by
  have hx : x = ![x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  rw [ctrlDiag1, interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply,
    interp_id, Matrix.one_apply, interp_cphaseDiag, IsEmpty.forall_iff, true_and, funext_iff,
    Fin.forall_fin_one, Fin.cast_refl, id_eq]
  rw [hx]
  cases hy : y 0 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hy]

/-- Controlled tensor product `⨂_{j : Fin m} D(a j)`: splits control wire with `zBox 1 m 1`,
interleaves with target wires, and applies `ctrlDiag1 (a j)` on each pair. -/
def ctrlDiagTensor {m : ℕ} (a : Fin m → ℂ) : ZXWDiag (1 + m) m :=
  let fanout : ZXWDiag (1 + m) (m + m) := (ZXWDiag.zBox 1 m 1).tens (idN m)
  let route : ZXWDiag (m + m) (m * 2) :=
    (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
  let layer : ZXWDiag (m * 2) m :=
    (tensPiRect (fun j : Fin m ↦ ctrlDiag1 (a j))).cast rfl (Nat.mul_one m)
  layer.comp (route.comp fanout)

theorem isControlledMatrix_ctrlDiagTensor {m : ℕ} (a : Fin m → ℂ) :
    IsControlledMatrix (qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (a j)).interp))
      (ctrlDiagTensor a) := by
  have heval : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlDiagTensor a).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      ∏ j : Fin m, if y j = x j then (if b && x j then a j else 1) else 0 := by
    intro b y x
    let fanout : ZXWDiag (1 + m) (m + m) := (ZXWDiag.zBox 1 m 1).tens (idN m)
    let route : ZXWDiag (m + m) (m * 2) :=
      (permDiag (interleaveEquiv m)).cast rfl (Nat.mul_two m).symm
    let layer : ZXWDiag (m * 2) m :=
      (tensPiRect (fun j : Fin m ↦ ctrlDiag1 (a j))).cast rfl (Nat.mul_one m)
    let w0 : Fin (m + m) → Bool := (splitBits m m).symm (fun _ ↦ b, x)
    have hfan : ∀ w : Fin (m + m) → Bool,
        fanout.interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) = if w = w0 then 1 else 0 := by
      intro w
      rw [show fanout = (ZXWDiag.zBox 1 m 1).tens (idN m) from rfl, interp_tens, qKron_apply,
        interp_zBox, zBoxMatrix_apply, interp_idN, Matrix.one_apply]
      have hx0 : ∀ i : Fin 1, (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i) = b :=
        fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
      have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
      simp_rw [hx0]
      rw [hxm]
      have hwiff : (w = w0) ↔
          (∀ j : Fin m, w (Fin.castAdd m j) = b) ∧ (fun j : Fin m ↦ w (Fin.natAdd m j)) = x := by
        constructor
        · intro h; subst h
          exact ⟨fun j ↦ splitBits_symm_castAdd m m (fun _ ↦ b) x j,
            funext fun j ↦ splitBits_symm_natAdd m m (fun _ ↦ b) x j⟩
        · rintro ⟨h1, h2⟩
          apply (splitBits m m).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]; exact h1 i
          · rw [splitBits_snd]; exact congrFun h2 i
      cases b
      · simp only [Fin.forall_fin_one, Bool.false_eq_true, and_false, ↓reduceIte, add_zero,
          and_true]
        by_cases hw : w = w0
        · rcases hwiff.mp hw with ⟨h1, h2⟩
          simp only [h1, h2, implies_true, ↓reduceIte, mul_one]
          simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte]
          by_cases h1 : ∀ j : Fin m, w (Fin.castAdd m j) = false
          · have h2 : (fun j : Fin m ↦ w (Fin.natAdd m j)) ≠ x := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
      · simp only [Fin.forall_fin_one, Bool.true_eq_false, and_false, ↓reduceIte, zero_add,
          and_true]
        by_cases hw : w = w0
        · rcases hwiff.mp hw with ⟨h1, h2⟩
          simp only [h1, h2, implies_true, ↓reduceIte, mul_one]
          simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte]
          by_cases h1 : ∀ j : Fin m, w (Fin.castAdd m j) = true
          · have h2 : (fun j : Fin m ↦ w (Fin.natAdd m j)) ≠ x := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
    have hcomp : (ctrlDiagTensor a).interp = (layer.comp route).interp * fanout.interp := by
      simp only [ctrlDiagTensor, layer, route, fanout, interp_comp, Matrix.mul_assoc]
    rw [hcomp, Matrix.mul_apply]
    simp_rw [hfan]
    have ht : ∀ w : Fin (m + m) → Bool,
        (layer.comp route).interp y w * (if w = w0 then 1 else 0) =
        if w = w0 then (layer.comp route).interp y w0 else 0 := fun w ↦ by
      by_cases hw : w = w0 <;> simp [hw]
    rw [Finset.sum_congr rfl fun w _ ↦ ht w, Finset.sum_ite_eq' Finset.univ w0,
      ite_eq_left (Finset.mem_univ _), interp_comp, Matrix.mul_apply]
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
        layer.interp y v * (if v = v0 then 1 else 0) =
        if v = v0 then layer.interp y v0 else 0 := fun v ↦ by
      by_cases hv : v = v0 <;> simp [hv]
    rw [Finset.sum_congr rfl fun v _ ↦ htv v, Finset.sum_ite_eq' Finset.univ v0,
      ite_eq_left (Finset.mem_univ _)]
    rw [show layer = (tensPiRect (fun j : Fin m ↦ ctrlDiag1 (a j))).cast rfl (Nat.mul_one m)
      from rfl, interp_cast, qCast_apply, interp_tensPiRect]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [interp_ctrlDiag1]
    simp only [Fin.cast_refl, id_eq]
    have hyj : y (Fin.cast (Nat.mul_one m) ⟨j.val * 1 + (0 : Fin 1).val, by omega⟩) = y j := by
      congr 1; exact Fin.ext (by simp only [Fin.val_cast, Nat.mul_one, Fin.val_zero, Nat.add_zero])
    have hv0 : v0 ⟨j.val * 2 + (0 : Fin 2).val, by omega⟩ = b := by
      simp only [v0]
      have hval : (interleaveEquiv m) (Fin.castAdd m j) =
          Fin.cast (Nat.mul_two m) ⟨j.val * 2 + (0 : Fin 2).val, by omega⟩ :=
        Fin.ext (by
          rw [interleaveEquiv_castAdd]; simp only [Fin.val_cast, Fin.val_zero, Nat.add_zero]; omega)
      rw [← hval, Equiv.symm_apply_apply]
      exact splitBits_symm_castAdd m m (fun _ ↦ b) x j
    have hv1 : v0 ⟨j.val * 2 + (1 : Fin 2).val, by omega⟩ = x j := by
      simp only [v0]
      have hval : (interleaveEquiv m) (Fin.natAdd m j) =
          Fin.cast (Nat.mul_two m) ⟨j.val * 2 + (1 : Fin 2).val, by omega⟩ :=
        Fin.ext (by
          rw [interleaveEquiv_natAdd]; simp only [Fin.val_cast, Fin.val_one]; omega)
      rw [← hval, Equiv.symm_apply_apply]
      exact splitBits_symm_natAdd m m (fun _ ↦ b) x j
    rw [hyj, hv0, hv1]
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false, Matrix.one_apply]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte, Finset.prod_const_one]
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ j, y j ≠ x j := by by_contra h; push Not at h; exact hyx (funext h)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  · ext y x
    rw [interp_applyCtrl1, heval true, qTensorPi_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [interp_zBox, zBoxMatrix_apply]
    cases y j <;> cases x j <;> simp

/-- Conjugating a controlled matrix `d` for `M` by `(c, cInv)` with `cInv * c = 1` yields a
controlled matrix for `cInv * M * c`. -/
private theorem isControlledMatrix_conj {m : ℕ} {M : QMatrix m m} {d : ZXWDiag (1 + m) m}
    (hd : IsControlledMatrix M d) (c cInv : ZXWDiag m m)
    (hinv : cInv.interp * c.interp = (1 : QMatrix m m)) :
    IsControlledMatrix (cInv.interp * M * c.interp)
      (cInv.comp (d.comp (ZXWDiag.id.tens c))) := by
  have hmid : ∀ (b : Bool) (w x : Fin m → Bool),
      (d.comp (ZXWDiag.id.tens c)).interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      ((if b then M else (1 : QMatrix m m)) * c.interp) w x := by
    intro b w x
    rw [interp_comp, Matrix.mul_apply, Matrix.mul_apply]
    rw [Fintype.sum_equiv (splitBits 1 m) _
      (fun p ↦ d.interp w ((splitBits 1 m).symm p) *
        (ZXWDiag.id.tens c).interp ((splitBits 1 m).symm p) ((splitBits 1 m).symm (fun _ ↦ b, x)))
      (fun u ↦ by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
    have hterm : ∀ (v : Fin 1 → Bool) (z : Fin m → Bool),
        d.interp w ((splitBits 1 m).symm (v, z)) *
          (ZXWDiag.id.tens c).interp ((splitBits 1 m).symm (v, z))
            ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if v = (fun _ ↦ b) then (if b then M else (1 : QMatrix m m)) w z * c.interp z x else 0 := by
      intro v z
      rw [interp_tens, qKron_apply, interp_id, Matrix.one_apply]
      have hv1 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (v, z) (Fin.castAdd m i)) = v :=
        funext fun i ↦ splitBits_symm_castAdd 1 m v z i
      have hz1 : (fun j : Fin m ↦ (splitBits 1 m).symm (v, z) (Fin.natAdd 1 j)) = z :=
        funext fun j ↦ splitBits_symm_natAdd 1 m v z j
      have hb1 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i)) =
          fun _ ↦ b := funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
      have hx1 : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
        funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
      rw [hv1, hz1, hb1, hx1]
      by_cases hv : v = fun _ ↦ b
      · subst hv
        simp only [↓reduceIte, one_mul, isControlledMatrix_entry hd]
      · simp only [hv, ↓reduceIte, zero_mul, mul_zero]
    trans (∑ v : Fin 1 → Bool, if v = (fun _ ↦ b) then
        ∑ z : Fin m → Bool, (if b then M else (1 : QMatrix m m)) w z * c.interp z x else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_congr rfl fun z _ ↦ hterm v z]
      by_cases hv : v = fun _ ↦ b
      · simp only [hv, ↓reduceIte]
      · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
    · rw [Finset.sum_ite_eq' Finset.univ (fun _ ↦ b), ite_eq_left (Finset.mem_univ _)]
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, interp_comp, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun w _ ↦ by rw [hmid false w x]]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← Matrix.mul_apply, hinv]
  · ext y x
    rw [interp_applyCtrl1, interp_comp, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun w _ ↦ by rw [hmid true w x]]
    simp only [↓reduceIte]
    rw [← Matrix.mul_apply, Matrix.mul_assoc]

/-- Controlled conjugated tensor product `c⁻¹ (⨂_j D(a j)) c` for a pair of diagrams `c, cInv`
satisfying `⟦cInv⟧ * ⟦c⟧ = I_m`. -/
def ctrlConjDiag {m : ℕ} (c cInv : ZXWDiag m m) (a : Fin m → ℂ) : ZXWDiag (1 + m) m :=
  cInv.comp ((ctrlDiagTensor a).comp (ZXWDiag.id.tens c))

theorem isControlledMatrix_ctrlConjDiag {m : ℕ} (c cInv : ZXWDiag m m)
    (hinv : cInv.interp * c.interp = (1 : QMatrix m m)) (a : Fin m → ℂ) :
    IsControlledMatrix
      (cInv.interp * qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (a j)).interp) * c.interp)
      (ctrlConjDiag c cInv a) :=
  isControlledMatrix_conj (isControlledMatrix_ctrlDiagTensor a) c cInv hinv

/-- Section 6, Lemma 6.1: Controlled diagram for
`∑_i α_i c_i⁻¹ (⨂_j D(a_{ij})) c_i`. -/
noncomputable def ctrlSumConjDiag {n m : ℕ} (α : Fin n → ℂ)
    (c cInv : Fin n → ZXWDiag m m) (a : Fin n → Fin m → ℂ) : ZXWDiag (1 + m) m :=
  ctrlMatrixSum α (fun i ↦ ctrlConjDiag (c i) (cInv i) (a i))

/-- Section 6, Lemma 6.1: Uncontrolled ZXW diagram for
`∑_i α_i c_i⁻¹ (⨂_j D(a_{ij})) c_i`. -/
noncomputable def sumConjDiagDiag {n m : ℕ} (α : Fin n → ℂ)
    (c cInv : Fin n → ZXWDiag m m) (a : Fin n → Fin m → ℂ) : ZXWDiag m m :=
  applyCtrl1 (ctrlSumConjDiag α c cInv a)

/-- Section 6, Lemma 6.1 (, controlled form). -/
theorem isControlledMatrix_ctrlSumConjDiag {n m : ℕ} (α : Fin n → ℂ)
    (c cInv : Fin n → ZXWDiag m m)
    (hinv : ∀ i, (cInv i).interp * (c i).interp = (1 : QMatrix m m))
    (a : Fin n → Fin m → ℂ) :
    IsControlledMatrix
      (∑ i : Fin n, α i •
        ((cInv i).interp * qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (a i j)).interp) *
          (c i).interp))
      (ctrlSumConjDiag α c cInv a) :=
  isControlledMatrix_ctrlMatrixSum α _ _ (fun i ↦ isControlledMatrix_ctrlConjDiag (c i) (cInv i)
    (hinv i) (a i))

/-- Section 6, Lemma 6.1: Any matrix of the form
`∑_i α_i c_i⁻¹ (⨂_j D(a_{ij})) c_i` is faithfully represented by `sumConjDiagDiag α c cInv a`. -/
theorem interp_sumConjDiagDiag {n m : ℕ} (α : Fin n → ℂ)
    (c cInv : Fin n → ZXWDiag m m)
    (hinv : ∀ i, (cInv i).interp * (c i).interp = (1 : QMatrix m m))
    (a : Fin n → Fin m → ℂ) :
    (sumConjDiagDiag α c cInv a).interp =
      ∑ i : Fin n, α i •
        ((cInv i).interp * qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (a i j)).interp) *
          (c i).interp) :=
  (isControlledMatrix_ctrlSumConjDiag α c cInv hinv a).applyCtrl1

/-! ### Section 6, Theorem 6.2: Pauli Hamiltonians -/

/-- Single-qubit Pauli operators `I, X, Y, Z`. -/
inductive PauliOp : Type
  | I : PauliOp
  | X : PauliOp
  | Y : PauliOp
  | Z : PauliOp
  deriving DecidableEq

/-- ZXW diagram for a single-qubit Pauli operator. -/
noncomputable def PauliOp.toDiag : PauliOp → ZXWDiag 1 1
  | .I => ZXWDiag.id
  | .X => pauliXDiag
  | .Y => pauliYDiag
  | .Z => pauliZDiag

/-- Semantic `2 × 2` matrix of a single-qubit Pauli operator. -/
noncomputable def PauliOp.toMatrix (p : PauliOp) : QMatrix 1 1 := p.toDiag.interp

/-- Matrix of `PauliOp.I` is the `2 × 2` identity matrix. -/
theorem PauliOp.toMatrix_I : PauliOp.I.toMatrix = (1 : QMatrix 1 1) := by
  rw [PauliOp.toMatrix, PauliOp.toDiag, interp_id]

/-- Matrix of `PauliOp.X` is `pauliXDiag.interp`. -/
theorem PauliOp.toMatrix_X : PauliOp.X.toMatrix = pauliXDiag.interp := by rfl

/-- Matrix of `PauliOp.Y` is `pauliYDiag.interp`. -/
theorem PauliOp.toMatrix_Y : PauliOp.Y.toMatrix = pauliYDiag.interp := by rfl

/-- Matrix of `PauliOp.Z` is `pauliZDiag.interp`. -/
theorem PauliOp.toMatrix_Z : PauliOp.Z.toMatrix = pauliZDiag.interp := by rfl

/-- Clifford conjugation `c` such that `c† Z c = P` for `P ∈ {X, Y, Z}` (and `c = I` for `I`). -/
noncomputable def PauliOp.conjDiag : PauliOp → ZXWDiag 1 1
  | .I => ZXWDiag.id
  | .X => ZXWDiag.hadamard
  | .Y => vGate
  | .Z => ZXWDiag.id

/-- Adjoint Clifford conjugation `c†` such that `c† c = I` and `c† Z c = P` for `P ≠ I`. -/
noncomputable def PauliOp.conjDagDiag : PauliOp → ZXWDiag 1 1
  | .I => ZXWDiag.id
  | .X => ZXWDiag.hadamard
  | .Y => vDagGate
  | .Z => ZXWDiag.id

theorem PauliOp.conjDag_mul_conj (p : PauliOp) :
    p.conjDagDiag.interp * p.conjDiag.interp = (1 : QMatrix 1 1) := by
  cases p
  · simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, interp_id, mul_one]
  · rw [PauliOp.conjDagDiag, PauliOp.conjDiag, ← interp_comp, lemma_H2_hadamard_involutive,
      interp_id]
  · ext y x
    rw [PauliOp.conjDagDiag, PauliOp.conjDiag, Matrix.mul_apply, sum_fin1_bool, interp_vDagGate,
      interp_vDagGate, interp_vGate, interp_vGate, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [hyx, hy, hx, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false] <;>
      · ring_nf; rw [Complex.I_sq]; ring
  · simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, interp_id, mul_one]

theorem PauliOp.conj_mul_conjDag (p : PauliOp) :
    p.conjDiag.interp * p.conjDagDiag.interp = (1 : QMatrix 1 1) := by
  cases p
  · simp only [PauliOp.conjDiag, PauliOp.conjDagDiag, interp_id, mul_one]
  · rw [PauliOp.conjDiag, PauliOp.conjDagDiag, ← interp_comp, lemma_H2_hadamard_involutive,
      interp_id]
  · ext y x
    rw [PauliOp.conjDiag, PauliOp.conjDagDiag, Matrix.mul_apply, sum_fin1_bool, interp_vGate,
      interp_vGate, interp_vDagGate, interp_vDagGate, Matrix.one_apply]
    have hyx : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; exact h
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [hyx, hy, hx, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false] <;>
      · ring_nf; rw [Complex.I_sq]; ring
  · simp only [PauliOp.conjDiag, PauliOp.conjDagDiag, interp_id, mul_one]

theorem PauliOp.conjDag_mul_diag_mul_conj (p : PauliOp) :
    p.conjDagDiag.interp * (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
      p.conjDiag.interp = p.toMatrix := by
  cases p
  · simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, PauliOp.toMatrix, PauliOp.toDiag,
      ↓reduceIte, rule_S2_zBox_id, interp_id, mul_one]
  · ext y x
    simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, PauliOp.toMatrix, PauliOp.toDiag,
      reduceCtorEq, ↓reduceIte, Matrix.mul_apply, sum_fin1_bool, interp_hadamard,
      hadamardMatrix_apply, interp_zBox, zBoxMatrix_apply, interp_pauliXDiag, Fin.forall_fin_one]
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ↓reduceIte,
      Bool.and_false, Bool.and_true, Bool.and_self, mul_one, mul_zero, add_zero, zero_add,
      neg_mul, mul_neg, neg_neg, one_mul]
    · ring
    · rw [show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) by ring, hinv]
      norm_num
    · rw [show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) by ring, hinv]
      norm_num
    · ring
  · ext y x
    simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, PauliOp.toMatrix, PauliOp.toDiag,
      reduceCtorEq, ↓reduceIte, Matrix.mul_apply, sum_fin1_bool, interp_vDagGate, interp_vGate,
      interp_zBox, zBoxMatrix_apply, interp_pauliYDiag, Fin.forall_fin_one]
    cases y 0 <;> cases x 0 <;> simp <;> ring
  · ext y x
    simp only [PauliOp.conjDagDiag, PauliOp.conjDiag, PauliOp.toMatrix, PauliOp.toDiag,
      reduceCtorEq, ↓reduceIte, interp_id, one_mul, mul_one, interp_zBox, zBoxMatrix_apply,
      interp_pauliZDiag, Fin.forall_fin_one]
    cases y 0 <;> cases x 0 <;> simp

theorem PauliOp.toMatrix_mul_self (p : PauliOp) : p.toMatrix * p.toMatrix = (1 : QMatrix 1 1) := by
  have h1 := p.conjDag_mul_diag_mul_conj
  have h2 := p.conjDag_mul_conj
  have hsq : (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
      (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp = (1 : QMatrix 1 1) := by
    rw [← interp_comp, rule_S1_zBox_fuse (le_refl 1)]
    split_ifs <;> simp only [mul_one, mul_neg, neg_neg, rule_S2_zBox_id, interp_id]
  have hcc : p.conjDiag.interp * p.conjDagDiag.interp = (1 : QMatrix 1 1) := p.conj_mul_conjDag
  rw [← h1]
  calc
    p.conjDagDiag.interp * (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
        p.conjDiag.interp *
      (p.conjDagDiag.interp * (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
        p.conjDiag.interp)
      = p.conjDagDiag.interp * (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
        (p.conjDiag.interp * p.conjDagDiag.interp) *
        (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp * p.conjDiag.interp := by
          simp only [Matrix.mul_assoc]
    _ = p.conjDagDiag.interp *
        ((ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp *
          (ZXWDiag.zBox 1 1 (if p = .I then 1 else -1)).interp) *
        p.conjDiag.interp := by rw [hcc, mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hsq, mul_one, h2]

theorem PauliOp.toMatrix_conjTranspose (p : PauliOp) : p.toMatrixᴴ = p.toMatrix := by
  ext y x
  rw [Matrix.conjTranspose_apply]
  cases p
  · simp only [PauliOp.toMatrix, PauliOp.toDiag, interp_id, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun he ↦ h he.symm
      simp [h, h']
  · simp only [PauliOp.toMatrix, PauliOp.toDiag, interp_pauliXDiag]
    cases y 0 <;> cases x 0 <;> simp
  · simp only [PauliOp.toMatrix, PauliOp.toDiag, interp_pauliYDiag]
    cases y 0 <;> cases x 0 <;> simp
  · simp only [PauliOp.toMatrix, PauliOp.toDiag, interp_pauliZDiag]
    cases y 0 <;> cases x 0 <;> simp

/-- `m`-qubit Pauli string matrix `⨂_{j : Fin m} P j`. -/
noncomputable def pauliStringMatrix {m : ℕ} (P : Fin m → PauliOp) : QMatrix m m :=
  qTensorPi (fun j ↦ (P j).toMatrix)

/-- Unfolding lemma expressing `pauliStringMatrix P` as `qTensorPi`. -/
theorem pauliStringMatrix_eq_qTensorPi {m : ℕ} (P : Fin m → PauliOp) :
    pauliStringMatrix P = qTensorPi (fun j ↦ (P j).toMatrix) := by rfl

theorem pauliStringMatrix_mul_self {m : ℕ} (P : Fin m → PauliOp) :
    pauliStringMatrix P * pauliStringMatrix P = (1 : QMatrix m m) := by
  rw [pauliStringMatrix, qTensorPi_mul]
  simp_rw [PauliOp.toMatrix_mul_self]
  exact qTensorPi_one m

theorem pauliStringMatrix_conjTranspose {m : ℕ} (P : Fin m → PauliOp) :
    (pauliStringMatrix P)ᴴ = pauliStringMatrix P := by
  ext y x
  rw [Matrix.conjTranspose_apply, pauliStringMatrix, qTensorPi_apply, qTensorPi_apply,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hct := congrFun (congrFun (P j).toMatrix_conjTranspose (fun _ ↦ y j)) (fun _ ↦ x j)
  simpa only [Matrix.conjTranspose_apply, Complex.star_def] using hct

/-- Hadamard-edge effect `⟨00| + ⟨01| + ⟨10| - ⟨11|` connecting a control wire and parity wire:
evaluates to `(-1)^{x₀ ∧ x₁}`. -/
noncomputable def hEdgeEffect : ZXWDiag 2 0 :=
  ZXWDiag.cup.comp (ZXWDiag.id.tens hBoxDiag)

theorem interp_hEdgeEffect (y : Fin 0 → Bool) (x : Fin 2 → Bool) :
    hEdgeEffect.interp y x = if x 0 && x 1 then (-1 : ℂ) else 1 := by
  rw [hEdgeEffect, interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_cup, cupMatrix_apply, interp_tens, qKron_apply, interp_id, Matrix.one_apply,
    interp_hBoxDiag, funext_iff, Fin.forall_fin_one]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]

/-- Number of active (`true`) qubits in a boolean support mask `mask : Fin m → Bool`. -/
def activeCount : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, mask => activeCount (fun i ↦ mask i.castSucc) + if mask (Fin.last _) then 1 else 0

/-- Position of the `r`-th active qubit in `mask : Fin m → Bool`. -/
def activeIdx : {m : ℕ} → (mask : Fin m → Bool) → Fin (activeCount mask) → Fin m
  | 0, _, r => Fin.elim0 r
  | m + 1, mask, r =>
      if h : r.val < activeCount (fun i ↦ mask i.castSucc) then
        (activeIdx (fun i ↦ mask i.castSucc) ⟨r.val, h⟩).castSucc
      else
        Fin.last m

/-- Wire permutation moving the last `b` wires of `((m + k) + 1) + b` so that `(m, k, 1, b)`
becomes `(m + 1) + (k + b)`. -/
private noncomputable def shiftActivePerm (m k b : ℕ) : Equiv.Perm (Fin ((m + k) + (1 + b))) :=
  Equiv.ofBijective (fun p : Fin ((m + k) + (1 + b)) ↦
    if h1 : p.val < m then ⟨p.val, by omega⟩
    else if h2 : p.val < m + k then ⟨p.val + 1, by omega⟩
    else if h3 : p.val = m + k then ⟨m, by omega⟩
    else ⟨p.val, by omega⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b' hab
      by_cases ha1 : a.val < m <;> by_cases hb1 : b'.val < m
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        exact Fin.ext (congrArg Fin.val hab)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        split_ifs at hab <;>
          (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)))

/-- Copies ONLY the active qubits (`mask j = true`) via `zBox 1 2 1`, leaving inactive qubits
(`mask j = false`) as pure identity wires with ZERO legs into the active output bundle. -/
noncomputable def extractActive : {m : ℕ} → (mask : Fin m → Bool) → ZXWDiag m (m + activeCount mask)
  | 0, _ => ZXWDiag.empty
  | m + 1, mask =>
      let prev := extractActive (fun i : Fin m ↦ mask i.castSucc)
      let k := activeCount (fun i : Fin m ↦ mask i.castSucc)
      if h : mask (Fin.last m) = true then
        let step : ZXWDiag (m + 1) ((m + k) + (1 + 1)) := prev.tens (ZXWDiag.zBox 1 2 1)
        let moved := (permDiag (shiftActivePerm m k 1)).comp step
        moved.cast rfl (by simp only [activeCount, h, ↓reduceIte, k]; omega)
      else
        let step : ZXWDiag (m + 1) ((m + k) + (1 + 0)) :=
          (prev.tens ZXWDiag.id).cast rfl (by omega)
        let moved := (permDiag (shiftActivePerm m k 0)).comp step
        moved.cast rfl (by
          simp only [activeCount, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, k]
          omega)

/-- Exact semantics of `extractActive`: outputs `(x, fun r ↦ x (activeIdx mask r))`. -/
theorem interp_extractActive {m : ℕ} (mask : Fin m → Bool)
    (y : Fin (m + activeCount mask) → Bool) (x : Fin m → Bool) :
    (extractActive mask).interp y x =
      if y = (splitBits m (activeCount mask)).symm (x, fun r ↦ x (activeIdx mask r))
      then 1 else 0 := by
  induction m with
  | zero =>
    have hy : y = x := funext fun i ↦ Fin.elim0 i
    have h0 : (splitBits 0 (activeCount mask)).symm (x, fun r ↦ x (activeIdx mask r)) = x :=
      funext fun i ↦ Fin.elim0 i
    have hy0 : y = (splitBits 0 (activeCount mask)).symm (x, fun r ↦ x (activeIdx mask r)) :=
      hy.trans h0.symm
    have h1 : (extractActive mask).interp y x =
        (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) x x := by
      rw [hy]
      exact congrFun (congrFun interp_empty x) x
    rw [h1, Matrix.one_apply_eq, ite_eq_left hy0]
  | succ m ih =>
    let mask' : Fin m → Bool := fun i ↦ mask i.castSucc
    let k : ℕ := activeCount mask'
    let x' : Fin m → Bool := fun i ↦ x i.castSucc
    by_cases hm : mask (Fin.last m) = true
    · have hcard : activeCount mask = k + 1 := by simp only [activeCount, hm, ↓reduceIte, k, mask']
      rw [extractActive]
      simp only [hm, ↓reduceDIte, interp_cast, qCast_apply, interp_permDiag_comp, interp_tens,
        qKron_apply, interp_zBox, zBoxMatrix_apply]
      rw [ih mask']
      simp only [Fin.cast_refl, id_eq]
      have hcast_inL : (fun i : Fin m ↦ x (Fin.castAdd 1 i)) = x' := rfl
      have hcast_inR : ∀ i : Fin 1, x (Fin.natAdd m i) = x (Fin.last m) := fun i ↦ by
        congr 1; exact Fin.ext (by simp only [Fin.val_natAdd, Fin.eq_zero i, Fin.val_zero,
          Nat.add_zero, Fin.val_last])
      have hact_eq : (fun r ↦ x (Fin.castAdd 1 (activeIdx mask' r))) =
          fun r ↦ x' (activeIdx mask' r) := rfl
      rw [hcast_inL, hact_eq]
      simp only [hcast_inR, Fin.forall_fin_one]
      have hσ_L : ∀ i : Fin m,
          (shiftActivePerm m k 1) (Fin.castAdd (1 + 1) (Fin.castAdd k i)) = ⟨i.val, by omega⟩ := by
        intro i
        have hlt : i.val < m := i.isLt
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_castAdd, hlt, ↓reduceDIte]
      have hσ_K : ∀ r : Fin k,
          (shiftActivePerm m k 1) (Fin.castAdd (1 + 1) (Fin.natAdd m r)) =
          ⟨m + 1 + r.val, by omega⟩ := by
        intro r
        have h1 : ¬(m + r.val < m) := by omega
        have h2 : m + r.val < m + k := by omega
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_castAdd, Fin.val_natAdd,
          h1, h2, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      have hσ_m : (shiftActivePerm m k 1) (Fin.natAdd (m + k) (0 : Fin (1 + 1))) =
          ⟨m, by omega⟩ := by
        have h1 : ¬(m + k < m) := by omega
        have h2 : ¬(m + k < m + k) := by omega
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_natAdd, Fin.val_zero,
          Nat.add_zero, h1, h2, ↓reduceDIte]
      have hσ_act : (shiftActivePerm m k 1) (Fin.natAdd (m + k) (1 : Fin (1 + 1))) =
          ⟨m + k + 1, by omega⟩ := by
        have h1 : ¬(m + k + 1 < m) := by omega
        have h2 : ¬(m + k + 1 < m + k) := by omega
        have h3 : ¬(m + k + 1 = m + k) := by omega
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_natAdd, Fin.val_one,
          h1, h2, h3, ↓reduceDIte]
      have hy_iff :
          (y = (splitBits (m + 1) (activeCount mask)).symm
            (x, fun r ↦ x (activeIdx mask r))) ↔
          ((fun i : Fin (m + k) ↦
            ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 1)
              (Fin.castAdd (1 + 1) i)) =
            (splitBits m k).symm (x', fun r ↦ x' (activeIdx mask' r))) ∧
          y ⟨m, by omega⟩ = x (Fin.last m) ∧
          y ⟨m + k + 1, by omega⟩ = x (Fin.last m) := by
        constructor
        · intro hy; subst hy
          refine ⟨?_, ?_, ?_⟩
          · apply (splitBits m k).injective
            rw [Equiv.apply_symm_apply]
            ext i
            · rw [splitBits_fst]; dsimp only [Function.comp_apply]; rw [hσ_L i]
              have hidx : Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega)
                  (⟨i.val, by omega⟩ : Fin ((m + k) + (1 + 1))) =
                  Fin.castAdd (activeCount mask) i.castSucc := Fin.ext (by simp)
              rw [hidx, splitBits_symm_castAdd]
            · rw [splitBits_snd]; dsimp only [Function.comp_apply]; rw [hσ_K i]
              have hidx : Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega)
                  (⟨m + 1 + i.val, by omega⟩ : Fin ((m + k) + (1 + 1))) =
                  Fin.natAdd (m + 1) ⟨i.val, by omega⟩ := Fin.ext (by simp)
              rw [hidx, splitBits_symm_natAdd]
              have hi_lt : i.val < activeCount (fun j ↦ mask j.castSucc) := i.isLt
              simp only [activeIdx, hi_lt, ↓reduceDIte, x']; rfl
          · have hidx : (⟨m, by omega⟩ : Fin (m + 1 + activeCount mask)) =
                Fin.castAdd (activeCount mask) (Fin.last m) := Fin.ext (by simp)
            rw [hidx, splitBits_symm_castAdd]
          · have hidx : (⟨m + k + 1, by omega⟩ : Fin (m + 1 + activeCount mask)) =
                Fin.natAdd (m + 1) ⟨k, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx, splitBits_symm_natAdd]
            have hnk : ¬(k < activeCount (fun j ↦ mask j.castSucc)) := Nat.lt_irrefl k
            simp only [activeIdx, hnk, ↓reduceDIte]
        · rintro ⟨hL, hm0, hm1⟩
          apply (splitBits (m + 1) (activeCount mask)).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · have hidx : Fin.castAdd (activeCount mask) (Fin.last m) = ⟨m, by omega⟩ :=
                Fin.ext (by simp)
              rw [hidx]; exact hm0
            · have hj := congrFun hL (Fin.castAdd k j)
              dsimp only [Function.comp_apply] at hj
              rw [splitBits_symm_castAdd, hσ_L j] at hj
              have hidx : Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega)
                  (⟨j.val, by omega⟩ : Fin ((m + k) + (1 + 1))) =
                  Fin.castAdd (activeCount mask) j.castSucc := Fin.ext (by simp)
              rw [hidx] at hj; exact hj
          · rw [splitBits_snd]
            by_cases hi : i.val < activeCount (fun j ↦ mask j.castSucc)
            · have hj := congrFun hL (Fin.natAdd m ⟨i.val, hi⟩)
              dsimp only [Function.comp_apply] at hj
              rw [splitBits_symm_natAdd, hσ_K ⟨i.val, hi⟩] at hj
              have hidx : Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega)
                  (⟨m + 1 + i.val, by omega⟩ : Fin ((m + k) + (1 + 1))) =
                  Fin.natAdd (m + 1) i := Fin.ext (by simp)
              rw [hidx] at hj
              simp only [activeIdx, hi, ↓reduceDIte]
              exact hj
            · have hik : i.val = k := by
                have : ¬(i.val < k) := hi
                omega
              have hidx : Fin.natAdd (m + 1) i = ⟨m + k + 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hidx, hm1]
              simp only [activeIdx, hi, ↓reduceDIte]
      have hpf :
          (∀ j : Fin 2,
            ((fun i ↦ y (Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega) i)) ∘
              shiftActivePerm m (activeCount fun i ↦ mask i.castSucc) 1)
              (Fin.natAdd (m + activeCount fun i ↦ mask i.castSucc) j) = false) ↔
          y ⟨m, by omega⟩ = false ∧ y ⟨m + k + 1, by omega⟩ = false := by
        dsimp only [k] at hσ_m hσ_act
        constructor
        · intro h
          exact ⟨by
            have h0 := h 0; dsimp only [Function.comp_apply] at h0; rw [hσ_m] at h0; exact h0,
            by
            have h1 := h 1; dsimp only [Function.comp_apply] at h1; rw [hσ_act] at h1; exact h1⟩
        · rintro ⟨h0, h1⟩ j
          dsimp only [Function.comp_apply]
          fin_cases j
          · change y (Fin.cast _ ((shiftActivePerm m _ 1) (Fin.natAdd _ (0 : Fin (1 + 1))))) = false
            rw [hσ_m]; exact h0
          · change y (Fin.cast _ ((shiftActivePerm m _ 1) (Fin.natAdd _ (1 : Fin (1 + 1))))) = false
            rw [hσ_act]; exact h1
      have hpt :
          (∀ j : Fin 2,
            ((fun i ↦ y (Fin.cast (show (m + k) + (1 + 1) = m + 1 + activeCount mask by omega) i)) ∘
              shiftActivePerm m (activeCount fun i ↦ mask i.castSucc) 1)
              (Fin.natAdd (m + activeCount fun i ↦ mask i.castSucc) j) = true) ↔
          y ⟨m, by omega⟩ = true ∧ y ⟨m + k + 1, by omega⟩ = true := by
        dsimp only [k] at hσ_m hσ_act
        constructor
        · intro h
          exact ⟨by
            have h0 := h 0; dsimp only [Function.comp_apply] at h0; rw [hσ_m] at h0; exact h0,
            by
            have h1 := h 1; dsimp only [Function.comp_apply] at h1; rw [hσ_act] at h1; exact h1⟩
        · rintro ⟨h0, h1⟩ j
          dsimp only [Function.comp_apply]
          fin_cases j
          · change y (Fin.cast _ ((shiftActivePerm m _ 1) (Fin.natAdd _ (0 : Fin (1 + 1))))) = true
            rw [hσ_m]; exact h0
          · change y (Fin.cast _ ((shiftActivePerm m _ 1) (Fin.natAdd _ (1 : Fin (1 + 1))))) = true
            rw [hσ_act]; exact h1
      by_cases hy : y = (splitBits (m + 1) (activeCount mask)).symm
          (x, fun r ↦ x (activeIdx mask r))
      · rcases hy_iff.mp hy with ⟨hL, hm0, hm1⟩
        cases hxm : x (Fin.last m)
        · rw [ite_eq_left hL, ite_eq_left ⟨hpf.mpr ⟨hm0.trans hxm, hm1.trans hxm⟩, rfl⟩,
            ite_eq_right (fun h ↦ Bool.noConfusion h.2), add_zero, mul_one, ite_eq_left hy]
        · rw [ite_eq_left hL, ite_eq_right (fun h ↦ Bool.noConfusion h.2),
            ite_eq_left ⟨hpt.mpr ⟨hm0.trans hxm, hm1.trans hxm⟩, rfl⟩, zero_add, mul_one,
            ite_eq_left hy]
      · by_cases hL : (fun i : Fin (m + k) ↦
            ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 1)
              (Fin.castAdd (1 + 1) i)) =
            (splitBits m k).symm (x', fun r ↦ x' (activeIdx mask' r))
        · have hne : ¬(y ⟨m, by omega⟩ = x (Fin.last m) ∧
              y ⟨m + k + 1, by omega⟩ = x (Fin.last m)) :=
            fun ⟨h0, h1⟩ ↦ hy (hy_iff.mpr ⟨hL, h0, h1⟩)
          rw [ite_eq_left hL, one_mul, ite_eq_right hy]
          cases hxm : x (Fin.last m)
          · rw [ite_eq_right (fun h ↦ hne (by simpa [hxm] using hpf.mp h.1)),
              ite_eq_right (fun h ↦ Bool.noConfusion h.2), add_zero]
          · rw [ite_eq_right (fun h ↦ Bool.noConfusion h.2),
              ite_eq_right (fun h ↦ hne (by simpa [hxm] using hpt.mp h.1)), add_zero]
        · rw [ite_eq_right hL, zero_mul, ite_eq_right hy]
    · have hcard : activeCount mask = k := by
        simp only [activeCount, Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte, k, mask',
          Nat.add_zero]
      rw [extractActive]
      simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceDIte, interp_cast,
        qCast_apply, interp_permDiag_comp, interp_tens, qKron_apply, interp_id, Matrix.one_apply]
      rw [ih mask']
      simp only [Fin.cast_refl, id_eq]
      have hcast_inL : (fun i : Fin m ↦ x (Fin.castAdd 1 i)) = x' := rfl
      have hcast_inR : (fun i : Fin 1 ↦ x (Fin.natAdd m i)) = fun _ ↦ x (Fin.last m) := by
        funext i
        congr 1; exact Fin.ext (by simp only [Fin.val_natAdd, Fin.eq_zero i, Fin.val_zero,
          Nat.add_zero, Fin.val_last])
      rw [hcast_inL, hcast_inR]
      have hact_eq : (fun r ↦ x (Fin.castAdd 1 (activeIdx mask' r))) =
          fun r ↦ x' (activeIdx mask' r) := rfl
      rw [hact_eq]
      have hσ_L : ∀ i : Fin m,
          (shiftActivePerm m k 0) (Fin.castAdd 1 (Fin.castAdd k i)) =
          ⟨i.val, by omega⟩ := by
        intro i
        have hlt : i.val < m := i.isLt
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_castAdd, hlt, ↓reduceDIte]
      have hσ_K : ∀ r : Fin k,
          (shiftActivePerm m k 0) (Fin.castAdd 1 (Fin.natAdd m r)) =
          ⟨m + 1 + r.val, by omega⟩ := by
        intro r
        have h1 : ¬(m + r.val < m) := by omega
        have h2 : m + r.val < m + k := by omega
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_castAdd, Fin.val_natAdd,
          h1, h2, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      have hσ_m : (shiftActivePerm m k 0) (Fin.natAdd (m + k) (0 : Fin 1)) =
          ⟨m, by omega⟩ := by
        have h1 : ¬(m + k < m) := by omega
        have h2 : ¬(m + k < m + k) := by omega
        simp only [shiftActivePerm, Equiv.ofBijective_apply, Fin.val_natAdd, Fin.val_zero,
          Nat.add_zero, h1, h2, ↓reduceDIte]
      have hy_iff :
          (y = (splitBits (m + 1) (activeCount mask)).symm
            (x, fun r ↦ x (activeIdx mask r))) ↔
          ((fun i : Fin (m + k) ↦
            ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 0)
              (Fin.castAdd 1 i)) =
            (splitBits m k).symm (x', fun r ↦ x' (activeIdx mask' r))) ∧
          (fun j : Fin 1 ↦ ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 0)
            (Fin.natAdd (m + k) j)) =
            fun _ ↦ x (Fin.last m) := by
        constructor
        · intro hy; subst hy
          refine ⟨?_, ?_⟩
          · apply (splitBits m k).injective
            rw [Equiv.apply_symm_apply]
            ext i
            · rw [splitBits_fst]; dsimp only [Function.comp_apply]; rw [hσ_L i]
              have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                  (⟨i.val, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                  Fin.castAdd (activeCount mask) i.castSucc := Fin.ext (by simp)
              rw [hidx, splitBits_symm_castAdd]
            · rw [splitBits_snd]; dsimp only [Function.comp_apply]; rw [hσ_K i]
              have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                  (⟨m + 1 + i.val, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                  Fin.natAdd (m + 1) ⟨i.val, by omega⟩ := Fin.ext (by simp)
              rw [hidx, splitBits_symm_natAdd]
              have hi_lt : i.val < activeCount (fun j ↦ mask j.castSucc) := i.isLt
              simp only [activeIdx, hi_lt, ↓reduceDIte, x']; rfl
          · funext j
            dsimp only [Function.comp_apply]
            rw [Fin.eq_zero j, hσ_m]
            have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                (⟨m, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                Fin.castAdd (activeCount mask) (Fin.last m) := Fin.ext (by simp)
            rw [hidx, splitBits_symm_castAdd]
        · rintro ⟨hL, hR⟩
          apply (splitBits (m + 1) (activeCount mask)).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · have hm0 := congrFun hR 0
              dsimp only [Function.comp_apply] at hm0
              rw [hσ_m] at hm0
              have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                  (⟨m, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                  Fin.castAdd (activeCount mask) (Fin.last m) := Fin.ext (by simp)
              rw [hidx] at hm0; exact hm0
            · have hj := congrFun hL (Fin.castAdd k j)
              dsimp only [Function.comp_apply] at hj
              rw [splitBits_symm_castAdd, hσ_L j] at hj
              have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                  (⟨j.val, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                  Fin.castAdd (activeCount mask) j.castSucc := Fin.ext (by simp)
              rw [hidx] at hj; exact hj
          · rw [splitBits_snd]
            have hi : i.val < activeCount (fun j ↦ mask j.castSucc) := by
              have : i.val < k := by omega
              exact this
            have hj := congrFun hL (Fin.natAdd m ⟨i.val, hi⟩)
            dsimp only [Function.comp_apply] at hj
            rw [splitBits_symm_natAdd, hσ_K ⟨i.val, hi⟩] at hj
            have hidx : Fin.cast (show (m + k) + (1 + 0) = m + 1 + activeCount mask by omega)
                (⟨m + 1 + i.val, by omega⟩ : Fin ((m + k) + (1 + 0))) =
                Fin.natAdd (m + 1) i := Fin.ext (by simp)
            rw [hidx] at hj
            simp only [activeIdx, hi, ↓reduceDIte]
            exact hj
      by_cases hy : y = (splitBits (m + 1) (activeCount mask)).symm
          (x, fun r ↦ x (activeIdx mask r))
      · rcases hy_iff.mp hy with ⟨hL, hR⟩
        rw [ite_eq_left hL, ite_eq_left hR, mul_one, ite_eq_left hy]
      · by_cases hL : (fun i : Fin (m + k) ↦
            ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 0)
              (Fin.castAdd 1 i)) =
            (splitBits m k).symm (x', fun r ↦ x' (activeIdx mask' r))
        · have hR : (fun j : Fin 1 ↦ ((fun q ↦ y (Fin.cast (by omega) q)) ∘ shiftActivePerm m k 0)
              (Fin.natAdd (m + k) j)) ≠
              fun _ ↦ x (Fin.last m) := fun hR ↦ hy (hy_iff.mpr ⟨hL, hR⟩)
          rw [ite_eq_left hL, ite_eq_right hR, mul_zero, ite_eq_right hy]
        · rw [ite_eq_right hL, zero_mul, ite_eq_right hy]

/-- Parity of active bits equals the product of signs `∏_{j : mask j} (-1)^{x j}`. -/
theorem xorBits_activeIdx_sign {m : ℕ} (mask : Fin m → Bool) (x : Fin m → Bool) :
    (if xorBits (fun r : Fin (activeCount mask) ↦ x (activeIdx mask r)) then (-1 : ℂ) else 1) =
      ∏ j : Fin m, if mask j = true ∧ x j = true then (-1 : ℂ) else 1 := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    simp only [activeCount, xorBits_zero, Bool.false_eq_true, ↓reduceIte]
  | succ m ih =>
    let mask' : Fin m → Bool := fun i ↦ mask i.castSucc
    let x' : Fin m → Bool := fun i ↦ x i.castSucc
    rw [Fin.prod_univ_castSucc, ← ih mask' x']
    rw [← prod_sign_eq_xorBits, ← prod_sign_eq_xorBits]
    by_cases hm : mask (Fin.last m) = true
    · have hcard : activeCount mask = activeCount mask' + 1 := by
        simp only [activeCount, hm, ↓reduceIte, mask']
      let e : Fin (activeCount mask' + 1) ≃ Fin (activeCount mask) := finCongr hcard.symm
      rw [← Fintype.prod_equiv e (fun r ↦ if x (activeIdx mask (e r)) then (-1 : ℂ) else 1)
        (fun s ↦ if x (activeIdx mask s) then (-1 : ℂ) else 1) (fun _ ↦ rfl),
        Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hr : (e r.castSucc).val < activeCount (fun i ↦ mask i.castSucc) := by
          simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]; exact r.isLt
        have hact : activeIdx mask (e r.castSucc) = (activeIdx mask' r).castSucc := by
          simp only [activeIdx, hr, ↓reduceDIte]; rfl
        rw [hact]
      · have hnr : ¬((e (Fin.last _)).val < activeCount (fun i ↦ mask i.castSucc)) := by
          simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last]; exact Nat.lt_irrefl _
        have hact : activeIdx mask (e (Fin.last _)) = Fin.last m := by
          simp only [activeIdx, hnr, ↓reduceDIte]
        rw [hact, hm]; simp only [true_and]
    · have hcard : activeCount mask = activeCount mask' := by
        simp only [activeCount, Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte, mask',
          Nat.add_zero]
      let e : Fin (activeCount mask') ≃ Fin (activeCount mask) := finCongr hcard.symm
      rw [← Fintype.prod_equiv e (fun r ↦ if x (activeIdx mask (e r)) then (-1 : ℂ) else 1)
        (fun s ↦ if x (activeIdx mask s) then (-1 : ℂ) else 1) (fun _ ↦ rfl)]
      simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : (e r).val < activeCount (fun i ↦ mask i.castSucc) := by
        simp only [e, finCongr_apply, Fin.val_cast]; exact r.isLt
      have hact : activeIdx mask (e r) = (activeIdx mask' r).castSucc := by
        simp only [activeIdx, hr, ↓reduceDIte]; rfl
      rw [hact]

/-- Permutation moving wire `0` past `m` wires: `(0, 1..m, m+1..m+k) ↦ (1..m, 0, m+1..m+k)`. -/
private noncomputable def moveCtrlPastTarget (m k : ℕ) : Equiv.Perm (Fin (1 + (m + k))) :=
  Equiv.ofBijective (fun p : Fin (1 + (m + k)) ↦
    if h0 : p.val = 0 then ⟨m, by omega⟩
    else if h1 : p.val ≤ m then ⟨p.val - 1, by omega⟩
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

/-- Controlled-`Z^S` gadget (`S = {j | mask j = true}`): legs ONLY on active qubits `j ∈ S`,
merged via central `pinkSpider |S| 1 false`, connected to the control wire via `hEdgeEffect`
(a single Hadamard box `hBoxDiag`). -/
noncomputable def ctrlZMaskDiag {m : ℕ} (mask : Fin m → Bool) : ZXWDiag (1 + m) m :=
  let k := activeCount mask
  let step1 : ZXWDiag (1 + m) (1 + (m + k)) := ZXWDiag.id.tens (extractActive mask)
  let step2 : ZXWDiag (1 + (m + k)) (m + (1 + k)) :=
    (permDiag (moveCtrlPastTarget m k)).cast rfl (by omega)
  let parityEffect : ZXWDiag (1 + k) 0 := hEdgeEffect.comp (ZXWDiag.id.tens (pinkSpider k 1 false))
  let step3 : ZXWDiag (m + (1 + k)) m :=
    ((idN m).tens parityEffect).cast rfl (Nat.add_zero m)
  step3.comp (step2.comp step1)

theorem isControlledMatrix_ctrlZMaskDiag {m : ℕ} (mask : Fin m → Bool) :
    IsControlledMatrix
      (qTensorPi (fun j : Fin m ↦ (ZXWDiag.zBox 1 1 (if mask j then -1 else 1)).interp))
      (ctrlZMaskDiag mask) := by
  let k := activeCount mask
  have heval : ∀ (b : Bool) (y x : Fin m → Bool),
      (ctrlZMaskDiag mask).interp y ((splitBits 1 m).symm (fun _ ↦ b, x)) =
      if y = x then
        (if b && xorBits (fun r : Fin k ↦ x (activeIdx mask r)) then (-1 : ℂ) else 1)
      else 0 := by
    intro b y x
    let step1 : ZXWDiag (1 + m) (1 + (m + k)) := ZXWDiag.id.tens (extractActive mask)
    let step2 : ZXWDiag (1 + (m + k)) (m + (1 + k)) :=
      (permDiag (moveCtrlPastTarget m k)).cast rfl (by omega)
    let parityEffect : ZXWDiag (1 + k) 0 :=
      hEdgeEffect.comp (ZXWDiag.id.tens (pinkSpider k 1 false))
    let step3 : ZXWDiag (m + (1 + k)) m :=
      ((idN m).tens parityEffect).cast rfl (Nat.add_zero m)
    let actBits : Fin k → Bool := fun r ↦ x (activeIdx mask r)
    let u0 : Fin (m + (1 + k)) → Bool :=
      (splitBits m (1 + k)).symm (x, (splitBits 1 k).symm (fun _ ↦ b, actBits))
    have h12 : ∀ u : Fin (m + (1 + k)) → Bool,
        (step2.comp step1).interp u ((splitBits 1 m).symm (fun _ ↦ b, x)) =
        if u = u0 then 1 else 0 := by
      intro u
      rw [show step2 = (permDiag (moveCtrlPastTarget m k)).cast rfl (by omega) from rfl,
        interp_comp, Matrix.mul_apply]
      let w0 : Fin (1 + (m + k)) → Bool :=
        (splitBits 1 (m + k)).symm (fun _ ↦ b, (splitBits m k).symm (x, actBits))
      have hs1 : ∀ w : Fin (1 + (m + k)) → Bool,
          step1.interp w ((splitBits 1 m).symm (fun _ ↦ b, x)) = if w = w0 then 1 else 0 := by
        intro w
        rw [show step1 = ZXWDiag.id.tens (extractActive mask) from rfl, interp_tens, qKron_apply,
          interp_id, Matrix.one_apply, interp_extractActive]
        have hx0 : (fun i : Fin 1 ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.castAdd m i)) =
            (fun _ ↦ b) := funext fun i ↦ splitBits_symm_castAdd 1 m (fun _ ↦ b) x i
        have hxm : (fun j : Fin m ↦ (splitBits 1 m).symm (fun _ ↦ b, x) (Fin.natAdd 1 j)) = x :=
          funext fun j ↦ splitBits_symm_natAdd 1 m (fun _ ↦ b) x j
        rw [hx0, hxm]
        have hwiff : (w = w0) ↔
            (fun i : Fin 1 ↦ w (Fin.castAdd (m + k) i)) = (fun _ ↦ b) ∧
            (fun j : Fin (m + k) ↦ w (Fin.natAdd 1 j)) = (splitBits m k).symm (x, actBits) := by
          constructor
          · intro h; subst h
            exact ⟨funext fun i ↦ splitBits_symm_castAdd 1 (m + k) _ _ i,
              funext fun j ↦ splitBits_symm_natAdd 1 (m + k) _ _ j⟩
          · rintro ⟨h1, h2⟩
            apply (splitBits 1 (m + k)).injective
            rw [Equiv.apply_symm_apply]
            ext i
            · rw [splitBits_fst]; exact congrFun h1 i
            · rw [splitBits_snd]; exact congrFun h2 i
        by_cases hw : w = w0
        · rcases hwiff.mp hw with ⟨h1, h2⟩
          dsimp only [k, actBits] at h1 h2
          simp only [h1, h2, splitBits_symm_natAdd, ↓reduceIte, mul_one]
          simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte]
          by_cases h1 : (fun i : Fin 1 ↦ w (Fin.castAdd (m + k) i)) = (fun _ ↦ b)
          · have h2 : (fun j : Fin (m + k) ↦ w (Fin.natAdd 1 j)) ≠
                (splitBits m k).symm (x, actBits) := fun h2 ↦ hw (hwiff.mpr ⟨h1, h2⟩)
            dsimp only [k, actBits] at h1 h2
            simp only [h1, h2, splitBits_symm_natAdd, ↓reduceIte, mul_zero]
          · dsimp only [k] at h1
            simp only [h1, ↓reduceIte, zero_mul]
      simp_rw [hs1]
      have ht : ∀ w : Fin (1 + (m + k)) → Bool,
          ((permDiag (moveCtrlPastTarget m k)).cast rfl (by omega)).interp u w *
            (if w = w0 then 1 else 0) =
          if w = w0 then
            ((permDiag (moveCtrlPastTarget m k)).cast rfl (by omega)).interp u w0
          else 0 := fun w ↦ by by_cases hw : w = w0 <;> simp [hw]
      rw [Finset.sum_congr rfl fun w _ ↦ ht w, Finset.sum_ite_eq' Finset.univ w0,
        ite_eq_left (Finset.mem_univ _), interp_cast, qCast_apply, interp_permDiag]
      simp only [Fin.cast_refl, id_eq]
      have hiff : ((fun i : Fin (1 + (m + k)) ↦ u (Fin.cast (by omega) i)) ∘
          moveCtrlPastTarget m k = w0) ↔ u = u0 := by
        have hσ0 : moveCtrlPastTarget m k (Fin.castAdd (m + k) 0) = ⟨m, by omega⟩ := by
          simp only [moveCtrlPastTarget, Equiv.ofBijective_apply, Fin.val_castAdd, Fin.val_zero,
            ↓reduceDIte]
        have hσx : ∀ j : Fin m,
            moveCtrlPastTarget m k (Fin.natAdd 1 (Fin.castAdd k j)) =
              ⟨j.val, by omega⟩ := fun j ↦ by
          have h0 : ¬(1 + j.val = 0) := by omega
          have h1 : 1 + j.val ≤ m := by omega
          simp only [moveCtrlPastTarget, Equiv.ofBijective_apply, Fin.val_natAdd, Fin.val_castAdd,
            h0, h1, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
        have hσa : ∀ r : Fin k,
            moveCtrlPastTarget m k (Fin.natAdd 1 (Fin.natAdd m r)) =
            ⟨1 + m + r.val, by omega⟩ := fun r ↦ by
          have h0 : ¬(1 + (m + r.val) = 0) := by omega
          have h1 : ¬(1 + (m + r.val) ≤ m) := by omega
          simp only [moveCtrlPastTarget, Equiv.ofBijective_apply, Fin.val_natAdd, h0, h1,
            ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
        constructor
        · intro h
          apply (splitBits m (1 + k)).injective
          rw [Equiv.apply_symm_apply]
          ext i
          · rw [splitBits_fst]
            have := congrFun h (Fin.natAdd 1 (Fin.castAdd k i))
            simp only [Function.comp_apply, hσx i, w0, splitBits_symm_natAdd,
              splitBits_symm_castAdd] at this
            have hidx : Fin.cast (by omega) (⟨i.val, by omega⟩ : Fin (1 + (m + k))) =
                Fin.castAdd (1 + k) i := Fin.ext (by simp)
            rw [hidx] at this; exact this
          · rw [splitBits_snd]
            dsimp only
            refine Fin.addCases (fun i0 ↦ ?_) (fun r ↦ ?_) i
            · rw [splitBits_symm_castAdd]
              have := congrFun h (Fin.castAdd (m + k) 0)
              simp only [Function.comp_apply, hσ0, w0, splitBits_symm_castAdd] at this
              have hidx : Fin.cast (by omega) (⟨m, by omega⟩ : Fin (1 + (m + k))) =
                  Fin.natAdd m (Fin.castAdd k i0) := Fin.ext (by simp [Fin.eq_zero i0])
              rw [hidx] at this; exact this
            · rw [splitBits_symm_natAdd]
              have := congrFun h (Fin.natAdd 1 (Fin.natAdd m r))
              simp only [Function.comp_apply, hσa r, w0, splitBits_symm_natAdd] at this
              have hidx : Fin.cast (by omega) (⟨1 + m + r.val, by omega⟩ : Fin (1 + (m + k))) =
                  Fin.natAdd m (Fin.natAdd 1 r) := Fin.ext (by simp; omega)
              rw [hidx] at this; exact this
        · intro h; subst h
          funext p
          simp only [Function.comp_apply]
          refine Fin.addCases (fun i0 ↦ ?_) (fun q ↦ ?_) p
          · rw [Fin.eq_zero i0, hσ0]
            dsimp only [u0, w0]
            rw [splitBits_symm_castAdd]
            have hidx : Fin.cast (show 1 + (m + k) = m + (1 + k) by omega)
                (⟨m, by omega⟩ : Fin (1 + (m + k))) =
                Fin.natAdd m (Fin.castAdd k (0 : Fin 1)) := Fin.ext (by simp)
            rw [hidx, splitBits_symm_natAdd, splitBits_symm_castAdd]
          · refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) q
            · rw [hσx j]
              dsimp only [u0, w0]
              rw [splitBits_symm_natAdd, splitBits_symm_castAdd]
              have hidx : Fin.cast (show 1 + (m + k) = m + (1 + k) by omega)
                  (⟨j.val, by omega⟩ : Fin (1 + (m + k))) =
                  Fin.castAdd (1 + k) j := Fin.ext (by simp)
              rw [hidx, splitBits_symm_castAdd]
            · rw [hσa r]
              dsimp only [u0, w0]
              rw [splitBits_symm_natAdd, splitBits_symm_natAdd]
              have hidx : Fin.cast (show 1 + (m + k) = m + (1 + k) by omega)
                  (⟨1 + m + r.val, by omega⟩ : Fin (1 + (m + k))) =
                  Fin.natAdd m (Fin.natAdd 1 r) := Fin.ext (by simp; omega)
              rw [hidx, splitBits_symm_natAdd, splitBits_symm_natAdd]
      simp only [hiff]
    rw [ctrlZMaskDiag, interp_comp, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [h12 u]]
    have ht : ∀ u : Fin (m + (1 + k)) → Bool,
        step3.interp y u * (if u = u0 then 1 else 0) =
        if u = u0 then step3.interp y u0 else 0 := fun u ↦ by by_cases hu : u = u0 <;> simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ ht u, Finset.sum_ite_eq' Finset.univ u0,
      ite_eq_left (Finset.mem_univ _)]
    rw [show step3 = ((idN m).tens parityEffect).cast rfl (Nat.add_zero m) from rfl,
      interp_cast, qCast_apply, interp_tens, qKron_apply, interp_idN, Matrix.one_apply]
    have huL : (fun j : Fin m ↦ u0 (Fin.cast rfl (Fin.castAdd (1 + k) j))) = x := by
      funext j; simp only [u0, Fin.cast_refl, id_eq, splitBits_symm_castAdd]
    have huR : (fun j : Fin (1 + k) ↦ u0 (Fin.cast rfl (Fin.natAdd m j))) =
        (splitBits 1 k).symm (fun _ ↦ b, actBits) := by
      funext j; simp only [u0, Fin.cast_refl, id_eq, splitBits_symm_natAdd]
    have hy_eq : (fun j : Fin m ↦ y (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 j))) = y := by
      funext j; rfl
    rw [huL, huR, hy_eq]
    have hpar : parityEffect.interp
        (fun i : Fin 0 ↦ y (Fin.cast (Nat.add_zero m) (Fin.natAdd m i)))
        ((splitBits 1 k).symm (fun _ ↦ b, actBits)) =
        if b && xorBits actBits then (-1 : ℂ) else 1 := by
      rw [show parityEffect = hEdgeEffect.comp (ZXWDiag.id.tens (pinkSpider k 1 false)) from rfl,
        interp_comp, Matrix.mul_apply, sum_fin2_bool]
      simp only [interp_hEdgeEffect, interp_tens, qKron_apply, interp_id, Matrix.one_apply,
        interp_pinkSpider, xorBits_one]
      have hb_in : (fun i : Fin 1 ↦ (splitBits 1 k).symm (fun _ ↦ b, actBits) (Fin.castAdd k i)) =
          fun _ ↦ b := funext fun i ↦ splitBits_symm_castAdd 1 k _ _ i
      have ha_in : (fun r : Fin k ↦ (splitBits 1 k).symm (fun _ ↦ b, actBits) (Fin.natAdd 1 r)) =
          actBits := funext fun r ↦ splitBits_symm_natAdd 1 k _ _ r
      simp only [hb_in, ha_in, funext_iff, Fin.forall_fin_one]
      cases b <;> cases xorBits actBits <;> simp
    rw [hpar]
    dsimp only [actBits]
    by_cases hyx : y = x <;> simp [hyx]
  rw [isControlledMatrix_iff]
  constructor
  · ext y x
    rw [interp_applyCtrl0, heval false, Matrix.one_apply]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · ext y x
    rw [interp_applyCtrl1, heval true, qTensorPi_apply]
    simp only [Bool.true_and]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [xorBits_activeIdx_sign mask y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [interp_zBox, zBoxMatrix_apply]
      cases mask j <;> cases y j <;> simp
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ j, y j ≠ x j := by by_contra h; push Not at h; exact hyx (funext h)
      rcases hex with ⟨j, hj⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      rw [interp_zBox, zBoxMatrix_apply]
      cases mask j <;> cases hyj : y j <;> cases hxj : x j <;> simp_all

/-- Section 6, Theorem 6.2: Controlled-Pauli gadget diagram for an
`m`-qubit Pauli string `P : Fin m → PauliOp`, having legs strictly on qubits where `P j ≠ I`,
conjugated by Clifford gates `c_j = (P j).conjDiag` and `c_j† = (P j).conjDagDiag`. -/
noncomputable def ctrlPauliGadgetDiag {m : ℕ} (P : Fin m → PauliOp) : ZXWDiag (1 + m) m :=
  let c : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDiag)
  let cDag : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDagDiag)
  cDag.comp ((ctrlZMaskDiag (fun j ↦ decide (P j ≠ .I))).comp (ZXWDiag.id.tens c))

theorem isControlledMatrix_ctrlPauliGadgetDiag {m : ℕ} (P : Fin m → PauliOp) :
    IsControlledMatrix (pauliStringMatrix P) (ctrlPauliGadgetDiag P) := by
  let c : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDiag)
  let cDag : ZXWDiag m m := tensPi (fun j ↦ (P j).conjDagDiag)
  have hinv : cDag.interp * c.interp = (1 : QMatrix m m) := by
    simp only [cDag, c, interp_tensPi, qTensorPi_mul, PauliOp.conjDag_mul_conj, qTensorPi_one]
  have hconj := isControlledMatrix_conj
    (isControlledMatrix_ctrlZMaskDiag (fun j : Fin m ↦ decide (P j ≠ .I))) c cDag hinv
  have hmat :
      cDag.interp *
          qTensorPi (fun j : Fin m ↦
            (ZXWDiag.zBox 1 1 (if decide (P j ≠ .I) = true then -1 else 1)).interp) *
          c.interp =
        pauliStringMatrix P := by
    simp only [cDag, c, interp_tensPi, qTensorPi_mul, pauliStringMatrix]
    congr 1
    funext j
    have hif : (if decide (P j ≠ .I) = true then (-1 : ℂ) else 1) =
        if P j = .I then 1 else -1 := by
      cases P j <;> simp
    rw [hif]
    exact (P j).conjDag_mul_diag_mul_conj
  rw [ctrlPauliGadgetDiag]
  simpa only [hmat] using hconj

/-- Section 6, Theorem 6.2: Controlled ZXW diagram for any Pauli
Hamiltonian `∑_i α_i ⨂_j P_{ij}`. -/
noncomputable def ctrlPauliSumDiag {n m : ℕ} (α : Fin n → ℂ)
    (P : Fin n → Fin m → PauliOp) : ZXWDiag (1 + m) m :=
  ctrlMatrixSum α (fun i ↦ ctrlPauliGadgetDiag (P i))

/-- Section 6, Theorem 6.2: Uncontrolled ZXW diagram for any Pauli
Hamiltonian `∑_i α_i ⨂_j P_{ij}`. -/
noncomputable def pauliHamiltonianDiag {n m : ℕ} (α : Fin n → ℂ)
    (P : Fin n → Fin m → PauliOp) : ZXWDiag m m :=
  applyCtrl1 (ctrlPauliSumDiag α P)

/-- Section 6, Theorem 6.2 (, controlled form). -/
theorem isControlledMatrix_ctrlPauliSumDiag {n m : ℕ} (α : Fin n → ℂ)
    (P : Fin n → Fin m → PauliOp) :
    IsControlledMatrix (∑ i : Fin n, α i • pauliStringMatrix (P i)) (ctrlPauliSumDiag α P) :=
  isControlledMatrix_ctrlMatrixSum α (fun i ↦ pauliStringMatrix (P i))
    (fun i ↦ ctrlPauliGadgetDiag (P i)) (fun i ↦ isControlledMatrix_ctrlPauliGadgetDiag (P i))

/-- Section 6, Theorem 6.2: Any Pauli Hamiltonian
`∑_i α_i ⨂_j P_{ij}` is faithfully expressed in ZXW calculus by `pauliHamiltonianDiag α P`. -/
theorem interp_pauliHamiltonianDiag {n m : ℕ} (α : Fin n → ℂ)
    (P : Fin n → Fin m → PauliOp) :
    (pauliHamiltonianDiag α P).interp = ∑ i : Fin n, α i • pauliStringMatrix (P i) :=
  (isControlledMatrix_ctrlPauliSumDiag α P).applyCtrl1

/-! ### Section 6, Example 6.3 -/

/-- Coefficients for Example 6.3 (`H = X₁X₂ + X₂X₃ - Z₁ - Z₂ - Z₃`). -/
def ex1Coeffs : Fin 5 → ℂ := ![1, 1, -1, -1, -1]

/-- Pauli strings for Example 6.3 (`X₁X₂, X₂X₃, Z₁, Z₂, Z₃` on 3 qubits). -/
def ex1Paulis : Fin 5 → Fin 3 → PauliOp :=
  ![![.X, .X, .I], ![.I, .X, .X], ![.Z, .I, .I], ![.I, .Z, .I], ![.I, .I, .Z]]

/-- Section 6, Example 6.3: `pauliHamiltonianDiag ex1Coeffs ex1Paulis`
evaluates to `X₁X₂ + X₂X₃ - Z₁ - Z₂ - Z₃`. -/
theorem example_hamiexample1 :
    (pauliHamiltonianDiag ex1Coeffs ex1Paulis).interp =
      pauliStringMatrix ![.X, .X, .I] + pauliStringMatrix ![.I, .X, .X] -
      pauliStringMatrix ![.Z, .I, .I] - pauliStringMatrix ![.I, .Z, .I] -
      pauliStringMatrix ![.I, .I, .Z] := by
  rw [interp_pauliHamiltonianDiag, Fin.sum_univ_five]
  simp only [ex1Coeffs, ex1Paulis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_smul, neg_smul]
  abel

/-! ### Appendix A.1 & Proposition 6.4 -/

/-- Two `m`-qubit Pauli strings anticommute if `P Q = -(Q P)`. -/
def PauliAnticommute {m : ℕ} (P Q : Fin m → PauliOp) : Prop :=
  pauliStringMatrix P * pauliStringMatrix Q = -(pauliStringMatrix Q * pauliStringMatrix P)

/-- Appendix A.1 Lemma: Swapping two anticommuting controlled
Pauli gadgets introduces a `CZ` (Hadamard edge) between their two control wires. -/
theorem lemma_pauli_anticommute_cz {m : ℕ} (P Q : Fin m → PauliOp)
    (hanti : PauliAnticommute P Q) :
    (seqControlled ![ctrlPauliGadgetDiag P, ctrlPauliGadgetDiag Q]).interp =
      ((seqControlled ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P]).comp
        ((czDiag.comp ZXWDiag.swap).tens (idN m))).interp := by
  ext y wx
  obtain ⟨⟨b, x⟩, rfl⟩ := (splitBits 2 m).symm.surjective wx
  have hL := interp_seqControlled ![pauliStringMatrix P, pauliStringMatrix Q]
    ![ctrlPauliGadgetDiag P, ctrlPauliGadgetDiag Q]
    (fun i ↦ by
      fin_cases i
      · exact isControlledMatrix_ctrlPauliGadgetDiag P
      · exact isControlledMatrix_ctrlPauliGadgetDiag Q) b y x
  rw [hL, interp_comp, Matrix.mul_apply]
  let bSwap : Fin 2 → Bool := ![b 1, b 0]
  let u0 : Fin (2 + m) → Bool := (splitBits 2 m).symm (bSwap, x)
  have hczswap : ∀ u : Fin (2 + m) → Bool,
      ((czDiag.comp ZXWDiag.swap).tens (idN m)).interp u ((splitBits 2 m).symm (b, x)) =
      if u = u0 then (if b 0 && b 1 then (-1 : ℂ) else 1) else 0 := by
    intro u
    rw [interp_tens, qKron_apply, interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_idN,
      Matrix.one_apply]
    have h2 : (fun i : Fin 2 ↦ (splitBits 2 m).symm (b, x) (Fin.castAdd m i)) = b :=
      funext fun i ↦ splitBits_symm_castAdd 2 m b x i
    have hm : (fun j : Fin m ↦ (splitBits 2 m).symm (b, x) (Fin.natAdd 2 j)) = x :=
      funext fun j ↦ splitBits_symm_natAdd 2 m b x j
    rw [h2, hm]
    simp only [interp_czDiag, interp_swap, swapMatrix_apply]
    have hswap_eq : ∀ a c : Bool,
        ((fun i : Fin 2 ↦ u (Fin.castAdd m i)) = ![a, c]) ↔
        u (Fin.castAdd m 0) = a ∧ u (Fin.castAdd m 1) = c := fun a c ↦ by
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simpa
    have hu_iff : (u = u0) ↔
        u (Fin.castAdd m 0) = b 1 ∧ u (Fin.castAdd m 1) = b 0 ∧
        (fun j : Fin m ↦ u (Fin.natAdd 2 j)) = x := by
      constructor
      · intro h; subst h
        exact ⟨splitBits_symm_castAdd 2 m bSwap x 0, splitBits_symm_castAdd 2 m bSwap x 1,
          funext fun j ↦ splitBits_symm_natAdd 2 m bSwap x j⟩
      · rintro ⟨h0, h1, hm'⟩
        apply (splitBits 2 m).injective
        rw [Equiv.apply_symm_apply]
        ext i
        · rw [splitBits_fst]; fin_cases i <;> simpa [bSwap]
        · rw [splitBits_snd]; exact congrFun hm' i
    simp only [hswap_eq]
    by_cases hu : u = u0
    · rcases hu_iff.mp hu with ⟨h0, h1, hm'⟩
      simp only [h0, h1, hm', ↓reduceIte, mul_one]
      simp only [hu, ↓reduceIte]
      cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp
    · simp only [hu, ↓reduceIte]
      by_cases hm' : (fun j : Fin m ↦ u (Fin.natAdd 2 j)) = x
      · simp only [hm', ↓reduceIte, mul_one]
        have hnot : ¬(u (Fin.castAdd m 0) = b 1 ∧ u (Fin.castAdd m 1) = b 0) :=
          fun ⟨h0, h1⟩ ↦ hu (hu_iff.mpr ⟨h0, h1, hm'⟩)
        cases hb0 : b 0 <;> cases hb1 : b 1 <;>
          cases hu0 : u (Fin.castAdd m 0) <;> cases hu1 : u (Fin.castAdd m 1) <;> simp_all
      · simp only [hm', ↓reduceIte, mul_zero]
  simp_rw [hczswap]
  have ht : ∀ u : Fin (2 + m) → Bool,
      (seqControlled ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P]).interp y u *
        (if u = u0 then (if b 0 && b 1 then (-1 : ℂ) else 1) else 0) =
      if u = u0 then
        (seqControlled ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P]).interp y u0 *
          (if b 0 && b 1 then (-1 : ℂ) else 1)
      else 0 := fun u ↦ by by_cases hu : u = u0 <;> simp [hu]
  rw [Finset.sum_congr rfl fun u _ ↦ ht u, Finset.sum_ite_eq' Finset.univ u0,
    ite_eq_left (Finset.mem_univ _)]
  have hR := interp_seqControlled ![pauliStringMatrix Q, pauliStringMatrix P]
    ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P]
    (fun i ↦ by
      fin_cases i
      · exact isControlledMatrix_ctrlPauliGadgetDiag Q
      · exact isControlledMatrix_ctrlPauliGadgetDiag P) bSwap y x
  rw [show u0 = (splitBits 2 m).symm (bSwap, x) from rfl, hR]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, bSwap]
  by_cases hb0 : b 0 = true <;> by_cases hb1 : b 1 = true
  · simp only [hb0, hb1, ↓reduceIte, Bool.and_self, mul_neg, mul_one]
    rw [hanti, Matrix.neg_apply]
  · simp [hb0, hb1]
  · simp [hb0, hb1]
  · simp [hb0, hb1]

/-- Key diagrammatic identity (`sum/lem2_pf2` in the proof of Proposition 6.4):
`CZ ∘ W = W` because `W` never produces `|11⟩`. -/
theorem czDiag_comp_w1to2 :
    (czDiag.comp ZXWDiag.w1to2).interp = ZXWDiag.w1to2.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_czDiag, interp_w1to2, w1to2Matrix_apply]
  have hiff : ∀ a b : Bool, (y = ![a, b]) ↔ y 0 = a ∧ y 1 = b := fun a b ↦ by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simpa
  simp only [hiff]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> simp

/-- Two controlled matrices for the same `m`-qubit matrix `M` have identical semantic matrices. -/
theorem controlledMatrix_interp_eq {m : ℕ} {M : QMatrix m m} {d₁ d₂ : ZXWDiag (1 + m) m}
    (h₁ : IsControlledMatrix M d₁) (h₂ : IsControlledMatrix M d₂) :
    d₁.interp = d₂.interp := by
  ext y wx
  obtain ⟨⟨b, x⟩, rfl⟩ := (splitBits 1 m).symm.surjective wx
  have hb : b = fun _ ↦ b 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hb, isControlledMatrix_entry h₁, isControlledMatrix_entry h₂]

/-- Section 6, Proposition 6.4: The diagrammatic controlled sum of two
Pauli terms commutes (`widetilde{α P + β Q} = widetilde{β Q + α P}`), whether `P` and `Q` commute
or anticommute. -/
theorem prop_pauliSum_comm {m : ℕ} (α β : ℂ) (P Q : Fin m → PauliOp) :
    (ctrlMatrixSum ![α, β] ![ctrlPauliGadgetDiag P, ctrlPauliGadgetDiag Q]).interp =
      (ctrlMatrixSum ![β, α] ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P]).interp := by
  have h1 := isControlledMatrix_ctrlMatrixSum ![α, β]
    ![pauliStringMatrix P, pauliStringMatrix Q]
    ![ctrlPauliGadgetDiag P, ctrlPauliGadgetDiag Q] (fun i ↦ by
      fin_cases i
      · exact isControlledMatrix_ctrlPauliGadgetDiag P
      · exact isControlledMatrix_ctrlPauliGadgetDiag Q)
  have h2 := isControlledMatrix_ctrlMatrixSum ![β, α]
    ![pauliStringMatrix Q, pauliStringMatrix P]
    ![ctrlPauliGadgetDiag Q, ctrlPauliGadgetDiag P] (fun i ↦ by
      fin_cases i
      · exact isControlledMatrix_ctrlPauliGadgetDiag Q
      · exact isControlledMatrix_ctrlPauliGadgetDiag P)
  have hsum : (∑ i : Fin 2, ![α, β] i • ![pauliStringMatrix P, pauliStringMatrix Q] i) =
      ∑ i : Fin 2, ![β, α] i • ![pauliStringMatrix Q, pauliStringMatrix P] i := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]
  rw [hsum] at h1
  exact controlledMatrix_interp_eq h1 h2

/-- Section 6, Proposition 6.4 (, general `n`-term permutation invariance):
reordering the `n` Pauli terms in `ctrlPauliSumDiag` by any permutation `σ : Equiv.Perm (Fin n)`
preserves the controlled Hamiltonian diagram semantics. -/
theorem ctrlPauliSumDiag_perm {n m : ℕ} (α : Fin n → ℂ) (P : Fin n → Fin m → PauliOp)
    (σ : Equiv.Perm (Fin n)) :
    (ctrlPauliSumDiag (α ∘ σ) (P ∘ σ)).interp = (ctrlPauliSumDiag α P).interp := by
  have h1 := isControlledMatrix_ctrlPauliSumDiag (α ∘ σ) (P ∘ σ)
  have h2 := isControlledMatrix_ctrlPauliSumDiag α P
  have hsum : (∑ i : Fin n, (α ∘ σ) i • pauliStringMatrix ((P ∘ σ) i)) =
      ∑ i : Fin n, α i • pauliStringMatrix (P i) :=
    Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
  rw [hsum] at h1
  exact controlledMatrix_interp_eq h1 h2

/-- Non-vacuity witness for `PauliAnticommute` and Appendix A.1 Lemma (`paulianticommuteeq`):
single-qubit `X` and `Z` anticommute (`X Z = - Z X`). -/
theorem pauliAnticommute_X_Z :
    PauliAnticommute (fun _ : Fin 1 ↦ PauliOp.X) (fun _ : Fin 1 ↦ PauliOp.Z) := by
  rw [PauliAnticommute]
  ext y x
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin1_bool, sum_fin1_bool]
  simp only [pauliStringMatrix, qTensorPi_apply, Fin.prod_univ_one, PauliOp.toMatrix,
    PauliOp.toDiag, interp_pauliXDiag, interp_pauliZDiag]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

end ZXWDiag

end Papers.arxiv_2212_04462
