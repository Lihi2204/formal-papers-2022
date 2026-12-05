module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2205_00118.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basis Gates, Edge Phase Gadget, and Mixer Layer (`arXiv:2205.00118`, §2.3)

This module constructs the basis gate set `{R_x, R_y, R_z, CNOT, H}` (`main.tex:83`) and the
three elementary circuit blocks of MaxCut QAOA in `Cslib.Quantum.Circuit n`:

* Hadamard state preparation `hadamardLayer n` preparing `|+⟩^{⊗ n}` from `|0⟩^{⊗ n}`
  (`main.tex:85`).
* Figure 1 edge phase gadget `edgePhaseCircuit hij θ` implementing
  `CNOT(i, j) · R_z(θ)_j · CNOT(i, j) = exp(-i (θ/2) σ_i^z σ_j^z)` (`fig:circuit`,
  `main.tex:89-99`).
* Single-qubit mixer layer `mixerLayer n (2 * β)` implementing `U(B, β) = exp(-i β B)`
  (`main.tex:59, 89`).
* Formalization-note discrepancy theorems (`fig1_circuit_ne_globalPhase_edgePhaseOp`,
  `rx_beta_ne_globalPhase_mixerOp`) recording the exact half-angle and sign differences between
  `main.tex:87-99` and `main.tex:143` under standard rotation-gate conventions.
-/

public section

namespace Papers.arxiv_2205_00118

open Matrix Finset Cslib.Quantum Cslib.BitString

section BasisGates

private theorem sigmaZ_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    sigmaZ j = Matrix.diagonal fun x : V → Bool ↦ (signVal (x j) : ℂ) := by
  ext y x
  rw [sigmaZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

private theorem edgeZZ_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    edgeZZ s(i, j) =
      Matrix.diagonal fun x : V → Bool ↦ ((signVal (x i) * signVal (x j) : ℝ) : ℂ) := by
  ext y x
  rw [edgeZZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

/-- Single-qubit Pauli-`X` rotation gate `R_x(θ) = exp(-i (θ/2) σ^x)` (`main.tex:83, 89`). -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  ⟨unitaryExp (sigmaX (0 : Fin 1)) (θ / 2),
    unitaryExp_mem_unitaryGroup (sigmaX_isHermitian (0 : Fin 1)) (θ / 2)⟩

/-- Single-qubit Pauli-`Z` rotation gate `R_z(θ) = exp(-i (θ/2) σ^z)` (`main.tex:83, 95`). -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨unitaryExp (sigmaZ (0 : Fin 1)) (θ / 2),
    unitaryExp_mem_unitaryGroup (sigmaZ_isHermitian (0 : Fin 1)) (θ / 2)⟩

/-- Single-qubit Pauli-`Y` rotation matrix `R_y(θ)` in the QAOA basis gate set (`main.tex:83`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦
    if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
    else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)

theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b ↦ f (fun _ ↦ b))
      (fun z ↦ by congr 1; ext i; fin_cases i; rfl)]
    rw [Fintype.sum_bool, add_comm]
  rw [hsum]
  have hy : y = (fun _ ↦ y 0) := by ext i; fin_cases i; rfl
  have hx : x = (fun _ ↦ x 0) := by ext i; fin_cases i; rfl
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h01 : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h
    have := congr_fun h 0
    simp at this
  rw [hy, hx]
  have hcos_conj : starRingEnd ℂ (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) :=
    Complex.conj_ofReal _
  have hsin_conj : starRingEnd ℂ (Real.sin (θ / 2) : ℂ) = (Real.sin (θ / 2) : ℂ) :=
    Complex.conj_ofReal _
  cases y 0 <;> cases x 0
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ryMatrix, ite_true,
      Bool.true_eq_false, ite_false, Complex.star_def, hcos_conj, hsin_conj]
    linear_combination hcs
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ryMatrix, ite_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, h01, Complex.star_def,
      hcos_conj, hsin_conj]
    ring
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ryMatrix, ite_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, h01.symm, Complex.star_def, map_neg,
      hcos_conj, hsin_conj]
    ring
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ryMatrix, ite_true,
      Bool.false_eq_true, ite_false, Complex.star_def, map_neg, hcos_conj, hsin_conj]
    linear_combination hcs

/-- Single-qubit Pauli-`Y` rotation gate `R_y(θ)` (`main.tex:83`). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

/-- The QAOA basis gate set `{R_x, R_y, R_z, CNOT, H}` from Section 2.3 (`main.tex:83`). -/
noncomputable def qaoaBasisGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩} ∪
    (Set.range fun θ : ℝ ↦ ⟨1, rxGate θ⟩) ∪
    (Set.range fun θ : ℝ ↦ ⟨1, ryGate θ⟩) ∪
    (Set.range fun θ : ℝ ↦ ⟨1, rzGate θ⟩)

theorem hadamard_mem_qaoaBasis : ⟨1, Gate.hadamard⟩ ∈ qaoaBasisGateSet := by
  simp [qaoaBasisGateSet]

theorem cnot_mem_qaoaBasis : ⟨2, Gate.cnot⟩ ∈ qaoaBasisGateSet := by
  simp [qaoaBasisGateSet]

theorem rxGate_mem_qaoaBasis (θ : ℝ) : ⟨1, rxGate θ⟩ ∈ qaoaBasisGateSet := by
  left; left; right; exact ⟨θ, rfl⟩

theorem ryGate_mem_qaoaBasis (θ : ℝ) : ⟨1, ryGate θ⟩ ∈ qaoaBasisGateSet := by
  left; right; exact ⟨θ, rfl⟩

theorem rzGate_mem_qaoaBasis (θ : ℝ) : ⟨1, rzGate θ⟩ ∈ qaoaBasisGateSet := by
  right; exact ⟨θ, rfl⟩

theorem rxGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  change unitaryExp (sigmaX (0 : Fin 1)) (θ / 2) y x = _
  rw [unitaryExp_of_sq_eq_one (sigmaX_mul_self (0 : Fin 1)) (θ / 2),
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, sigmaX_apply]
  have hyx : (y = x) ↔ (y 0 = x 0) :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  have hflip : (x = y + Pi.single (0 : Fin 1) true) ↔ (y 0 ≠ x 0) := by
    constructor
    · intro h
      have h0 : x 0 = ((y + Pi.single (0 : Fin 1) true : Fin 1 → Bool) 0) := congr_fun h 0
      rw [Pi.add_apply, Pi.single_eq_same] at h0
      cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [hy0, hx0] at h0 ⊢
    · intro h
      ext i
      fin_cases i
      change x 0 = y 0 + (Pi.single (0 : Fin 1) true : Fin 1 → Bool) 0
      rw [Pi.single_eq_same]
      cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [hy0, hx0] at h ⊢ <;> rfl
  by_cases h : y 0 = x 0
  · have h1 : y = x := hyx.mpr h
    have h2 : x ≠ y + Pi.single (0 : Fin 1) true := fun hc ↦ hflip.mp hc h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_right h2]
    simp
  · have h1 : y ≠ x := fun hc ↦ h (hyx.mp hc)
    have h2 : x = y + Pi.single (0 : Fin 1) true := hflip.mpr h
    rw [ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    simp

theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (signVal (x 0) : ℂ)) else 0 := by
  change unitaryExp (sigmaZ (0 : Fin 1)) (θ / 2) y x = _
  rw [sigmaZ_eq_diagonal (0 : Fin 1), unitaryExp_diagonal, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

/-- Single-qubit wire embedding placing a 1-qubit gate on qubit `i : Fin n`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Two-qubit wire embedding placing a 2-qubit gate on distinct qubits `(i, j)`. -/
def wire2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl⟩

@[simp]
theorem wire1_apply {n : ℕ} (i : Fin n) (k : Fin 1) : wire1 i k = i := by
  rfl

@[simp]
theorem wire2_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : wire2 hij 0 = i := by
  rfl

@[simp]
theorem wire2_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) : wire2 hij 1 = j := by
  rfl

private theorem agree_off_wire1_iff {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    (∀ k : Fin n, (¬∃ a : Fin 1, wire1 i a = k) → y k = x k) ↔
      (∀ k : Fin n, k ≠ i → y k = x k) := by
  constructor
  · intro h k hk
    exact h k (fun ⟨_, ha⟩ ↦ hk ha.symm)
  · intro h k hk
    exact h k (fun hki ↦ hk ⟨0, hki.symm⟩)

private theorem agree_off_wire2_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (y x : Fin n → Bool) :
    (∀ k : Fin n, (¬∃ a : Fin 2, wire2 hij a = k) → y k = x k) ↔
      (∀ k : Fin n, k ≠ i → k ≠ j → y k = x k) := by
  constructor
  · intro h k hki hkj
    refine h k ?_
    rintro ⟨a, ha⟩
    fin_cases a
    · exact hki ha.symm
    · exact hkj ha.symm
  · intro h k hk
    exact h k (fun hki ↦ hk ⟨0, hki.symm⟩) (fun hkj ↦ hk ⟨1, hkj.symm⟩)

/-- Placing `R_x(2β)` on qubit `j` equals `exp(-i β σ_j^x)`. -/
theorem placed_rxGate_matrix {n : ℕ} (j : Fin n) (β : ℝ) :
    ((PlacedGate.mk 1 (rxGate (2 * β)) (wire1 j)).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = unitaryExp (sigmaX j) β := by
  rw [unitaryExp_of_sq_eq_one (sigmaX_mul_self j) β]
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, sigmaX_apply]
  dsimp only
  have hhalf : 2 * β / 2 = β := by ring
  by_cases hoff0 : ∀ k : Fin n, (¬∃ a : Fin 1, wire1 j a = k) → y k = x k
  · have hoff : ∀ k : Fin n, k ≠ j → y k = x k := (agree_off_wire1_iff j y x).mp hoff0
    rw [ite_eq_left hoff0, rxGate_apply, hhalf]
    simp only [Function.comp_apply, wire1_apply]
    by_cases hj : y j = x j
    · have hyx : y = x := funext fun k ↦ if h : k = j then h ▸ hj else hoff k h
      have hne : x ≠ y + Pi.single j true := by
        intro hc
        have h0 := congr_fun hc j
        rw [Pi.add_apply, Pi.single_eq_same, ← hj] at h0
        cases hyj : y j <;> simp [hyj] at h0
      rw [ite_eq_left hj, ite_eq_left hyx, ite_eq_right hne]
      simp
    · have hne : y ≠ x := fun hc ↦ hj (congr_fun hc j)
      have hflip : x = y + Pi.single j true := by
        ext k
        by_cases hk : k = j
        · subst hk
          rw [Pi.add_apply, Pi.single_eq_same]
          cases hyj : y k <;> cases hxj : x k <;> simp [hyj, hxj] at hj ⊢ <;> rfl
        · rw [Pi.add_apply, Pi.single_eq_of_ne hk]
          simpa using (hoff k hk).symm
      rw [ite_eq_right hj, ite_eq_right hne, ite_eq_left hflip]
      simp
  · have hnot : ¬∀ k : Fin n, k ≠ j → y k = x k := fun h ↦ hoff0 ((agree_off_wire1_iff j y x).mpr h)
    have hne1 : y ≠ x := fun hc ↦ hnot fun k _ ↦ congr_fun hc k
    have hne2 : x ≠ y + Pi.single j true := by
      intro hc
      apply hnot
      intro k hk
      have h0 := congr_fun hc k
      rw [Pi.add_apply, Pi.single_eq_of_ne hk] at h0
      simpa using h0.symm
    rw [ite_eq_right hoff0, ite_eq_right hne1, ite_eq_right hne2]
    simp

/-- Placing `R_z(θ)` on qubit `j` equals `exp(-i (θ/2) σ_j^z)`. -/
theorem placed_rzGate_matrix {n : ℕ} (j : Fin n) (θ : ℝ) :
    ((PlacedGate.mk 1 (rzGate θ) (wire1 j)).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = unitaryExp (sigmaZ j) (θ / 2) := by
  rw [sigmaZ_eq_diagonal j, unitaryExp_diagonal]
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.diagonal_apply]
  dsimp only
  by_cases hoff0 : ∀ k : Fin n, (¬∃ a : Fin 1, wire1 j a = k) → y k = x k
  · have hoff : ∀ k : Fin n, k ≠ j → y k = x k := (agree_off_wire1_iff j y x).mp hoff0
    rw [ite_eq_left hoff0, rzGate_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, Function.comp_apply, wire1_apply]
    · have hj : y j ≠ x j := fun hj ↦ hyx (funext fun k ↦ if h : k = j then h ▸ hj else hoff k h)
      have hcomp : y ∘ wire1 j ≠ x ∘ wire1 j := fun hc ↦ hj (congr_fun hc 0)
      rw [ite_eq_right hcomp, ite_eq_right hyx]
  · have hnot : ¬∀ k : Fin n, k ≠ j → y k = x k := fun h ↦ hoff0 ((agree_off_wire1_iff j y x).mpr h)
    have hyx : y ≠ x := fun hc ↦ hnot fun k _ ↦ congr_fun hc k
    rw [ite_eq_right hoff0, ite_eq_right hyx]

/-- Placing `CNOT` with control `i` and target `j` flips bit `j` conditioned on bit `i`. -/
theorem placed_cnot_matrix_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (y x : Fin n → Bool) :
    ((PlacedGate.mk 2 Gate.cnot (wire2 hij)).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x j (x j ^^ x i) then 1 else 0 := by
  rw [PlacedGate.matrix_apply]
  dsimp only
  have hiff :
      ((∀ k : Fin n, k ≠ i → k ≠ j → y k = x k) ∧
        y ∘ wire2 hij = Function.update (x ∘ wire2 hij) 1
          ((x ∘ wire2 hij) 1 ^^ (x ∘ wire2 hij) 0)) ↔
      y = Function.update x j (x j ^^ x i) := by
    constructor
    · rintro ⟨hoff, hpair⟩
      ext k
      by_cases hkj : k = j
      · subst hkj
        have h1 := congr_fun hpair 1
        simpa [Function.comp_apply, wire2_zero, wire2_one] using h1
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki
          have h0 := congr_fun hpair 0
          simpa [Function.comp_apply, wire2_zero] using h0
        · exact hoff k hki hkj
    · intro h
      refine ⟨fun k _ hkj ↦ by rw [h, Function.update_of_ne hkj], ?_⟩
      ext a
      fin_cases a
      · simp [h, Function.comp_apply, wire2_zero, Function.update_of_ne hij]
      · simp [h, Function.comp_apply, wire2_zero, wire2_one]
  by_cases hoff0 : ∀ k : Fin n, (¬∃ a : Fin 2, wire2 hij a = k) → y k = x k
  · have hoff : ∀ k : Fin n, k ≠ i → k ≠ j → y k = x k := (agree_off_wire2_iff hij y x).mp hoff0
    rw [ite_eq_left hoff0, Gate.cnot_apply]
    by_cases hpair : y ∘ wire2 hij = Function.update (x ∘ wire2 hij) 1
        ((x ∘ wire2 hij) 1 ^^ (x ∘ wire2 hij) 0)
    · have h := hiff.mp ⟨hoff, hpair⟩
      rw [ite_eq_left hpair, ite_eq_left h]
    · have h : y ≠ Function.update x j (x j ^^ x i) := fun hc ↦ hpair (hiff.mpr hc).2
      rw [ite_eq_right hpair, ite_eq_right h]
  · have hnot : ¬∀ k : Fin n, k ≠ i → k ≠ j → y k = x k :=
      fun h ↦ hoff0 ((agree_off_wire2_iff hij y x).mpr h)
    have h : y ≠ Function.update x j (x j ^^ x i) := fun hc ↦ hnot (hiff.mpr hc).1
    rw [ite_eq_right hoff0, ite_eq_right h]

end BasisGates

section ElementaryCircuits

/-- Convert a pairwise-commuting `Finset.noncommProd` over a duplicate-free list to `List.prod`. -/
theorem noncommProd_toFinset_eq_list_prod {α M : Type*} [DecidableEq α] [Monoid M]
    (l : List α) (hl : l.Nodup) (f : α → M)
    (hcomm : ∀ a b, Commute (f a) (f b)) :
    l.toFinset.noncommProd f (fun a _ b _ _ ↦ hcomm a b) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hnot : a ∉ t.toFinset := by simpa using hl.1
    have hpw : Set.Pairwise (↑(insert a t.toFinset) : Set α) (fun x y ↦ Commute (f x) (f y)) :=
      fun x _ y _ _ ↦ hcomm x y
    calc
      (a :: t).toFinset.noncommProd f (fun x _ y _ _ ↦ hcomm x y)
        = (insert a t.toFinset).noncommProd f hpw := by
          simp only [List.toFinset_cons]
      _ = f a * t.toFinset.noncommProd f (fun x _ y _ _ ↦ hcomm x y) :=
          Finset.noncommProd_insert_of_notMem t.toFinset a f hpw hnot
      _ = f a * (t.map f).prod := by rw [ih hl.2]
      _ = ((a :: t).map f).prod := by rw [List.map_cons, List.prod_cons]

/-- Circuit matrix of a mapped list of pairwise-commuting gates equals the list product. -/
theorem circuit_matrix_map_commute {α : Type*} {n : ℕ} (l : List α)
    (f : α → PlacedGate n)
    (hcomm : ∀ a b, Commute ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      ((f b).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
    (Circuit.matrix (l.map f) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (l.map fun a ↦ ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).prod := by
  induction l with
  | nil => simp [Circuit.matrix_nil]
  | cons a t ih =>
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, ih, List.map_cons, List.prod_cons]
    have hcomm_prod : ∀ m : List α,
        Commute ((m.map fun b ↦ ((f b).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).prod)
          ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro m
      induction m with
      | nil => exact Commute.one_left _
      | cons b m' ihm =>
        rw [List.map_cons, List.prod_cons]
        exact (hcomm b a).mul_left ihm
    exact hcomm_prod t

/-- Circuit matrix of a `flatMap` of pairwise-commuting subcircuits equals the list product. -/
theorem circuit_matrix_flatMap_commute {α : Type*} {n : ℕ} (l : List α)
    (f : α → Circuit n)
    (hcomm : ∀ a b, Commute ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      ((f b).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
    (Circuit.matrix (l.flatMap f) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (l.map fun a ↦ ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).prod := by
  induction l with
  | nil => simp [Circuit.matrix_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, ih, List.map_cons,
      List.prod_cons]
    have hcomm_prod : ∀ m : List α,
        Commute ((m.map fun b ↦ ((f b).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).prod)
          ((f a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro m
      induction m with
      | nil => exact Commute.one_left _
      | cons b m' ihm =>
        rw [List.map_cons, List.prod_cons]
        exact (hcomm b a).mul_left ihm
    exact hcomm_prod t

/-- Number of two-qubit (CNOT) gates in a quantum circuit (`main.tex:83, 94, 147, 202`). -/
def cnotCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP fun g ↦ g.arity == 2

@[simp]
theorem cnotCount_nil {n : ℕ} : cnotCount ([] : Circuit n) = 0 := by
  rfl

@[simp]
theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  simp [cnotCount, List.countP_append]

/-- Hadamard initial-state layer `H^{⊗ n}` acting on every qubit (`main.tex:85`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 1 Gate.hadamard (wire1 i)

theorem hadamardLayer_length (n : ℕ) : (hadamardLayer n).length = n := by
  simp [hadamardLayer]

theorem cnotCount_hadamardLayer (n : ℕ) : cnotCount (hadamardLayer n) = 0 := by
  simp [cnotCount, hadamardLayer, List.countP_map]

theorem hadamardLayer_isOver (n : ℕ) : (hadamardLayer n).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [hadamardLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact hadamard_mem_qaoaBasis

private theorem hadamard_placed_eval_apply {n : ℕ} (i : Fin n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)) := by
  change (((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) *ᵥ ψ.ofLp) y = _
  rw [Matrix.mulVec, dotProduct]
  have hsupp : ∀ x : Fin n → Bool,
      x ≠ Function.update y i false → x ≠ Function.update y i true →
        ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x h0 h1
    rw [PlacedGate.matrix_apply]
    by_cases hoff0 : ∀ k : Fin n, (¬∃ a : Fin 1, wire1 i a = k) → y k = x k
    · exfalso
      have hoff := (agree_off_wire1_iff i y x).mp hoff0
      cases hxi : x i
      · apply h0
        ext k
        by_cases hk : k = i
        · subst hk; simp [hxi]
        · rw [Function.update_of_ne hk]; exact (hoff k hk).symm
      · apply h1
        ext k
        by_cases hk : k = i
        · subst hk; simp [hxi]
        · rw [Function.update_of_ne hk]; exact (hoff k hk).symm
    · simp only [hoff0, ite_false, zero_mul]
  have hne_ft : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congr_fun h i
    simp at this
  have hpair :
      (∑ x : Fin n → Bool,
        ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x) =
      ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y
          (Function.update y i false) * ψ.ofLp (Function.update y i false) +
        ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y
          (Function.update y i true) * ψ.ofLp (Function.update y i true) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      {Function.update y i false, Function.update y i true})]
    · rw [Finset.sum_pair hne_ft]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hsupp x hx.1 hx.2
  rw [hpair]
  have hmat : ∀ b : Bool,
      ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y
        (Function.update y i b) =
        (if y i && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro b
    rw [PlacedGate.matrix_apply]
    dsimp only
    have hoff : ∀ k : Fin n, (¬∃ a : Fin 1, (wire1 i) a = k) → y k = Function.update y i b k :=
      (agree_off_wire1_iff i y _).mpr fun k hk ↦ (Function.update_of_ne hk _ _).symm
    rw [ite_eq_left hoff]
    simp only [Gate.hadamard_apply, Function.comp_apply, wire1_apply, Function.update_self]
  rw [hmat false, hmat true]
  cases y i <;> simp <;> ring

private theorem hadamardPrefix_eval_zero (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (y : Fin n → Bool),
      ((Circuit.eval ((List.finRange k).map fun i ↦
          PlacedGate.mk 1 Gate.hadamard (wire1 (Fin.castLE hk i)))
        (ket (fun _ : Fin n ↦ false))).ofLp y) =
        if ∀ j : Fin n, k ≤ j.1 → y j = false then
          (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk y
    simp only [List.finRange_zero, List.map_nil, Circuit.eval_nil, ket_apply, Nat.zero_le,
      forall_true_left, pow_zero, Real.sqrt_one, inv_one, Complex.ofReal_one]
    have hiff : (y = fun _ ↦ false) ↔ ∀ j : Fin n, y j = false :=
      ⟨fun h j ↦ congr_fun h j, fun h ↦ funext h⟩
    by_cases h : ∀ j : Fin n, y j = false
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (show y ≠ fun _ ↦ false from fun hc ↦ h (hiff.mp hc))]
  | succ k ih =>
    intro hk y
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hlist :
        (List.finRange (k + 1)).map (fun i ↦
          PlacedGate.mk 1 Gate.hadamard (wire1 (Fin.castLE hk i))) =
        ((List.finRange k).map fun i ↦
          PlacedGate.mk 1 Gate.hadamard (wire1 (Fin.castLE hk' i))) ++
          [PlacedGate.mk 1 Gate.hadamard (wire1 ⟨k, hk⟩)] := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hlist, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      hadamard_placed_eval_apply]
    rw [ih hk', ih hk']
    have hcond_f :
        (∀ j : Fin n, k ≤ j.1 → Function.update y ⟨k, hk⟩ false j = false) ↔
          (∀ j : Fin n, k + 1 ≤ j.1 → y j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hk⟩ := fun hc ↦ by
          have : j.1 = k := congr_arg Fin.val hc
          omega
        simpa [Function.update_of_ne hne] using h j (by omega)
      · intro h j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hjk]
          exact h j (by
            have : j.1 ≠ k := fun hc ↦ hjk (Fin.ext hc)
            omega)
    have hcond_t : ¬(∀ j : Fin n, k ≤ j.1 → Function.update y ⟨k, hk⟩ true j = false) := by
      intro h
      have hval := h ⟨k, hk⟩ le_rfl
      rw [Function.update_self] at hval
      exact Bool.noConfusion hval
    simp only [hcond_t, ite_false, mul_zero, add_zero, hcond_f]
    by_cases h : ∀ j : Fin n, k + 1 ≤ j.1 → y j = false
    · rw [ite_eq_left h, ite_eq_left h]
      have hsqrt : Real.sqrt ((2 : ℝ) ^ (k + 1)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k) := by
        rw [pow_succ', Real.sqrt_mul (by norm_num)]
      rw [hsqrt, mul_inv, Complex.ofReal_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Applying Hadamard gates to every qubit of `|0⟩^{⊗ n}` prepares `|+⟩^{⊗ n}` (`main.tex:85`). -/
theorem hadamardLayer_eval_zero (n : ℕ) :
    (hadamardLayer n).run (fun _ ↦ false) = plusState (Fin n) := by
  ext y
  have h := hadamardPrefix_eval_zero n n le_rfl y
  have hcast :
      (List.finRange n).map (fun i ↦
        PlacedGate.mk 1 Gate.hadamard (wire1 (Fin.castLE (le_refl n) i))) = hadamardLayer n := by
    rfl
  rw [hcast] at h
  change ((hadamardLayer n).eval (ket (fun _ ↦ false))).ofLp y = (plusState (Fin n)).ofLp y
  rw [h, plusState_apply]
  have hvac : ∀ j : Fin n, n ≤ j.1 → y j = false := fun j hj ↦ absurd j.2 (not_lt.mpr hj)
  rw [ite_eq_left hvac, Fintype.card_fin]

/-- The 3-gate Figure 1 edge phase gadget `CNOT(i, j) · R_z(θ)_j · CNOT(i, j)`
(`fig:circuit`, `main.tex:91-99`). -/
noncomputable def edgePhaseCircuit {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) : Circuit n :=
  [PlacedGate.mk 2 Gate.cnot (wire2 hij),
   PlacedGate.mk 1 (rzGate θ) (wire1 j),
   PlacedGate.mk 2 Gate.cnot (wire2 hij)]

theorem edgePhaseCircuit_length {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (edgePhaseCircuit hij θ).length = 3 := by
  rfl

theorem cnotCount_edgePhaseCircuit {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    cnotCount (edgePhaseCircuit hij θ) = 2 := by
  rfl

theorem edgePhaseCircuit_isOver {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (edgePhaseCircuit hij θ).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [edgePhaseCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact cnot_mem_qaoaBasis
  · exact rzGate_mem_qaoaBasis θ
  · exact cnot_mem_qaoaBasis

/-- Exact unitary semantics of the Figure 1 gadget:
`CNOT(i, j) · R_z(θ)_j · CNOT(i, j) = exp(-i (θ/2) σ_i^z σ_j^z)` (`fig:circuit`,
`main.tex:91-99`). -/
theorem edgePhaseCircuit_matrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    ((edgePhaseCircuit hij θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      unitaryExp (edgeZZ s(i, j)) (θ / 2) := by
  rw [edgeZZ_eq_diagonal i j, unitaryExp_diagonal]
  simp only [edgePhaseCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Submonoid.coe_mul]
  rw [placed_rzGate_matrix, sigmaZ_eq_diagonal j, unitaryExp_diagonal]
  set C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ((PlacedGate.mk 2 Gate.cnot (wire2 hij)).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  set D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.diagonal fun z : Fin n → Bool ↦
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (signVal (z j) : ℂ))
  ext y x
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  let x' : Fin n → Bool := Function.update x j (x j ^^ x i)
  have hmul_diag : ∀ w : Fin n → Bool,
      (D * C) w x =
        if w = x' then
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (signVal (x' j) : ℂ))
        else 0 := by
    intro w
    rw [Matrix.diagonal_mul]
    simp only [C, placed_cnot_matrix_apply hij]
    by_cases h : w = x'
    · subst h; simp [x']
    · simp [x', h]
  simp_rw [hmul_diag]
  rw [Finset.sum_eq_single x' (fun w _ hw ↦ by simp [hw]) (by simp)]
  simp only [ite_true, C, placed_cnot_matrix_apply hij]
  have hx'_inv : Function.update x' j (x' j ^^ x' i) = x := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [x', Function.update_self, Function.update_of_ne hij]
      cases x k <;> cases x i <;> rfl
    · simp [x', Function.update_of_ne hkj]
  rw [hx'_inv, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    have hx'j : (signVal (x' j) : ℂ) = ((signVal (y i) * signVal (y j) : ℝ) : ℂ) := by
      simp only [x', Function.update_self, signVal_xor, mul_comm]
    simp only [ite_true, hx'j, one_mul]
  · simp only [h, ite_false, zero_mul]

/-- At `θ = 2γ` (as drawn in Fig. 1, `main.tex:95`), the gadget implements
`exp(-i γ σ_i^z σ_j^z)` (`main.tex:143, 202`). -/
theorem fig1_circuit_eq_exp_zz {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : ℝ) :
    ((edgePhaseCircuit hij (2 * γ)).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      unitaryExp (edgeZZ s(i, j)) γ := by
  rw [edgePhaseCircuit_matrix]
  have h : 2 * γ / 2 = γ := by ring
  rw [h]

/-- Exact circuit implementation of the single-edge MaxCut phase operator
`exp(-i γ · (1/2)(I - σ_i^z σ_j^z))` (`main.tex:87`) using `R_z(-γ)`, up to global phase
`exp(-i γ / 2)`. -/
theorem edgePhaseOp_eq_globalPhase_mul_circuit {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : ℝ) :
    phaseOp (edgeCutTerm s(i, j)) γ =
      Complex.exp (-Complex.I * (γ : ℂ) / 2) •
        ((edgePhaseCircuit hij (-γ)).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [edgePhaseCircuit_matrix, edgeZZ_eq_diagonal i j]
  have hterm : edgeCutTerm s(i, j) =
      Matrix.diagonal fun x : Fin n → Bool ↦
        ((if isCutEdge x s(i, j) = true then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [edgeCutTerm_eq_diagonal]
    congr 1
    ext x
    split_ifs <;> simp
  rw [hterm, phaseOp_diagonal, unitaryExp_diagonal]
  ext y x
  rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    simp only [ite_true, smul_eq_mul, ← Complex.exp_add]
    congr 1
    rw [isCutEdge_mk]
    cases y i <;> cases y j <;> simp [signVal] <;> ring
  · simp only [h, ite_false, smul_zero]

/-- Formalization note (`main.tex:87-99`, `fig:circuit`): under the standard half-angle
convention `R_z(θ) = exp(-i (θ/2) Z)`, the Fig. 1 angle `R_z(2γ)` implements
`exp(-i γ σ_i^z σ_j^z)` and differs from `exp(-i γ (I - σ_i^z σ_j^z)/2)` even up to global
phase (witnessed at `γ = π / 2`). -/
theorem fig1_circuit_ne_globalPhase_edgePhaseOp {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬∃ c : ℂ,
      phaseOp (edgeCutTerm s(i, j)) (Real.pi / 2) =
        c • ((edgePhaseCircuit hij (2 * (Real.pi / 2))).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rintro ⟨c, hc⟩
  rw [fig1_circuit_eq_exp_zz, edgeZZ_eq_diagonal i j] at hc
  have hterm : edgeCutTerm s(i, j) =
      Matrix.diagonal fun x : Fin n → Bool ↦
        ((if isCutEdge x s(i, j) = true then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [edgeCutTerm_eq_diagonal]; congr 1; ext x; split_ifs <;> simp
  rw [hterm, phaseOp_diagonal, unitaryExp_diagonal] at hc
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun k ↦ decide (k = i)
  have h0 := congr_fun (congr_fun hc x₀) x₀
  have h1 := congr_fun (congr_fun hc x₁) x₁
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul, x₀, x₁,
    isCutEdge_mk, decide_true, decide_eq_false hij.symm, signVal_false, signVal_true] at h0 h1
  have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, Complex.ofReal_one, harg, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I] at h0
  have htf : (true != false) = true := rfl
  simp only [htf, ite_true, Complex.ofReal_one, mul_one, Complex.ofReal_neg,
    mul_neg, harg, neg_neg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I] at h1
  have hc0 : c = Complex.I := by
    have hmul := congr_arg (· * Complex.I) h0
    simp [Complex.inv_I, mul_assoc] at hmul
    exact hmul.symm
  rw [hc0] at h1
  have hbad : (-Complex.I : ℂ) = -1 := by
    simpa [Complex.inv_I, Complex.I_mul_I] using h1
  have him := congr_arg Complex.im hbad
  simp at him

/-- The mixer circuit layer applying `R_x(θ)` to every qubit (`main.tex:89`). -/
noncomputable def mixerLayer (n : ℕ) (θ : ℝ) : Circuit n :=
  (List.finRange n).map fun j ↦ PlacedGate.mk 1 (rxGate θ) (wire1 j)

theorem mixerLayer_length (n : ℕ) (θ : ℝ) : (mixerLayer n θ).length = n := by
  simp [mixerLayer]

theorem cnotCount_mixerLayer (n : ℕ) (θ : ℝ) : cnotCount (mixerLayer n θ) = 0 := by
  simp [cnotCount, mixerLayer, List.countP_map]

theorem mixerLayer_isOver (n : ℕ) (θ : ℝ) : (mixerLayer n θ).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [mixerLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact rxGate_mem_qaoaBasis θ

/-- The mixer layer with angle `2β` implements `U(B, β) = exp(-i β ∑_j σ_j^x)` (`main.tex:59, 89`).
-/
theorem mixerLayer_matrix (n : ℕ) (β : ℝ) :
    ((mixerLayer n (2 * β)).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      mixerOp (Fin n) β := by
  rw [mixerOp_eq_noncommProd]
  have hcomm_exp : ∀ i j : Fin n,
      Commute (unitaryExp (sigmaX i) β) (unitaryExp (sigmaX j) β) := fun i j ↦
    commute_unitaryExp (commute_sigmaX i j) β β
  have hcomm_gate : ∀ i j : Fin n,
      Commute ((PlacedGate.mk 1 (rxGate (2 * β)) (wire1 i)).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((PlacedGate.mk 1 (rxGate (2 * β)) (wire1 j)).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro i j
    rw [placed_rxGate_matrix, placed_rxGate_matrix]
    exact hcomm_exp i j
  rw [mixerLayer, circuit_matrix_map_commute _ _ hcomm_gate]
  simp_rw [placed_rxGate_matrix]
  have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [← noncommProd_toFinset_eq_list_prod (List.finRange n) (List.nodup_finRange n)
    (fun j ↦ unitaryExp (sigmaX j) β) hcomm_exp]
  congr 1

/-- Formalization note (`main.tex:59, 89`): under the standard half-angle convention
`R_x(θ) = exp(-i (θ/2) X)`, applying `R_x(β)` instead of `R_x(2β)` differs from
`U(B, β) = exp(-i β B)` even up to global phase (witnessed on `n = 1` at `β = π / 2`). -/
theorem rx_beta_ne_globalPhase_mixerOp :
    ¬∃ c : ℂ,
      mixerOp (Fin 1) (Real.pi / 2) =
        c • ((mixerLayer 1 (Real.pi / 2)).matrix :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  rintro ⟨c, hc⟩
  have hfin1 : List.finRange 1 = [(0 : Fin 1)] := rfl
  have h1 : mixerLayer 1 (Real.pi / 2) =
      [PlacedGate.mk 1 (rxGate (Real.pi / 2)) (wire1 (0 : Fin 1))] := by
    simp [mixerLayer, hfin1]
  rw [h1, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mixerOp_fin1] at hc
  have hrhs :
      ((PlacedGate.mk 1 (rxGate (Real.pi / 2)) (wire1 (0 : Fin 1))).matrix :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        unitaryExp (sigmaX (0 : Fin 1)) (Real.pi / 4) := by
    have heq : Real.pi / 2 = 2 * (Real.pi / 4) := by ring
    rw [heq, placed_rxGate_matrix]
  rw [hrhs, unitaryExp_of_sq_eq_one (sigmaX_mul_self (0 : Fin 1)),
    unitaryExp_of_sq_eq_one (sigmaX_mul_self (0 : Fin 1))] at hc
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let x₁ : Fin 1 → Bool := fun _ ↦ true
  have hdiag := congr_fun (congr_fun hc x₀) x₀
  have hoff := congr_fun (congr_fun hc x₀) x₁
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have := congr_fun h 0
    simp [x₀, x₁] at this
  have hflip : x₁ = x₀ + Pi.single (0 : Fin 1) true := by
    ext i; fin_cases i; rfl
  have hnotflip : x₀ ≠ x₀ + Pi.single (0 : Fin 1) true := by
    rw [← hflip]; exact hne
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, sigmaX_apply,
    ite_true, ite_false, hnotflip, smul_eq_mul, mul_one, mul_zero,
    add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one] at hdiag
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, sigmaX_apply,
    ite_true, hflip, smul_eq_mul, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one] at hoff
  have hcos_pos : Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]
    positivity
  have hc0 : c = 0 := by
    have hmul : c * (Real.cos (Real.pi / 4) : ℂ) = 0 := hdiag.symm
    exact (mul_eq_zero.mp hmul).resolve_right (Complex.ofReal_ne_zero.mpr hcos_pos)
  rw [hc0, zero_mul] at hoff
  have him := congr_arg Complex.im hoff
  simp at him

end ElementaryCircuits

end Papers.arxiv_2205_00118
