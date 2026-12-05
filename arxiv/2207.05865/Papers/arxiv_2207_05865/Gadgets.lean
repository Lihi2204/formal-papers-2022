module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Multi-Qubit Gadgets and Forrelation Circuit Algebra

This module develops the multi-qubit diagonal, Pauli-`X`, `SWAP`, and single-qubit Hadamard
unitaries and proves the exact circuit identities used across `TrainingData.lean` and
`CircuitCompilation.lean`, including the Pauli conjugation `H^{⊗ n} Z_j H^{⊗ n} = X_j`
(`main.tex:328`), the two-qubit SWAP–Hadamard gadget (`main.tex:591`), and concatenation laws for
`forrelationUnitary`.

## Main definitions

* `rowOfFinset`: multi-hot indicator row for a subset `S : Finset (Fin n)`.
* `diagZ`, `diagCZ`, `diagCCZ`: diagonal `Z`, `CZ`, and `CCZ` phase gates on `Fin n`.
* `permUnitary`, `pauliXUnitary`, `wireSwapPerm`, `swapUnitary`, `singleHadamard`,
  `hadamardRange`: permutation, Pauli-`X`, `SWAP`, and partial Hadamard unitaries.
* `appendFuncs`: concatenation of two Boolean-function families into `Fin (k₁ + k₂)`.

## Main results

* `hadamardLayer_mul_diagZ_mul_hadamardLayer`: `H^{⊗ n} Z_j H^{⊗ n} = X_j` (`main.tex:328`).
* `hadamard_cz_gadget_eq_swap_hadamard`, `hadamard_cz_gadget_two_qubits`: the exact
  SWAP–Hadamard gadget identity (`main.tex:591`).
* `hadamardRange_eq_hadamardLayer`: product of single-qubit Hadamards equals `H^{⊗ n}`.
* `forrelationUnitary_append`, `forrelationUnitary_append_two_ones`,
  `forrelationUnitary_const_ones`: concatenation and identity-padding laws for `U_F`.
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum Finset Matrix

/-! ### Multi-hot rows and elementary unitaries -/

/-- The multi-hot row encoding a subset `S ⊆ Fin n`. -/
def rowOfFinset {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun j => decide (j ∈ S)

@[simp] theorem rowOfFinset_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    rowOfFinset S j = decide (j ∈ S) := by
  rfl

@[simp] theorem monomialSupport_rowOfFinset {n : ℕ} (S : Finset (Fin n)) :
    monomialSupport (rowOfFinset S) = S := by
  ext j
  simp [mem_monomialSupport_iff, rowOfFinset_apply]

theorem monomialBoolFun_rowOfFinset_empty {n : ℕ} (x : Fin n → Bool) :
    monomialBoolFun (rowOfFinset (∅ : Finset (Fin n))) x = 1 :=
  monomialBoolFun_of_empty (monomialSupport_rowOfFinset ∅) x

theorem monomialBoolFun_rowOfFinset_singleton {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    monomialBoolFun (rowOfFinset {j}) x = if x j then -1 else 1 := by
  rw [monomialBoolFun_of_nonempty (by rw [monomialSupport_rowOfFinset]; exact singleton_nonempty j)]
  simp only [monomialSupport_rowOfFinset, mem_singleton, forall_eq]

theorem monomialBoolFun_rowOfFinset_pair {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    monomialBoolFun (rowOfFinset {i, j}) x = if x i && x j then -1 else 1 := by
  rw [monomialBoolFun_of_nonempty
    (by rw [monomialSupport_rowOfFinset]; exact insert_nonempty i {j})]
  simp only [monomialSupport_rowOfFinset, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  cases x i <;> cases x j <;> simp

theorem monomialBoolFun_rowOfFinset_triple {n : ℕ} (a b c : Fin n) (x : Fin n → Bool) :
    monomialBoolFun (rowOfFinset {a, b, c}) x = if x a && x b && x c then -1 else 1 := by
  rw [monomialBoolFun_of_nonempty
    (by rw [monomialSupport_rowOfFinset]; exact insert_nonempty a {b, c})]
  simp only [monomialSupport_rowOfFinset, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  cases x a <;> cases x b <;> cases x c <;> simp

/-- Diagonal Pauli-`Z` unitary on qubit `j` (`f(x) = (-1)^{x_j}`). -/
noncomputable def diagZ (n : ℕ) (j : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  diagPhaseUnitary (monomialBoolFun (rowOfFinset {j})) (monomialBoolFun_isSignValued _)

/-- Diagonal controlled-`Z` unitary on qubits `i, j` (`f(x) = (-1)^{x_i x_j}`). -/
noncomputable def diagCZ (n : ℕ) (i j : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  diagPhaseUnitary (monomialBoolFun (rowOfFinset {i, j})) (monomialBoolFun_isSignValued _)

/-- Diagonal controlled-controlled-`Z` unitary on qubits `a, b, c`
(`f(x) = (-1)^{x_a x_b x_c}`). -/
noncomputable def diagCCZ (n : ℕ) (a b c : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  diagPhaseUnitary (monomialBoolFun (rowOfFinset {a, b, c})) (monomialBoolFun_isSignValued _)

theorem diagZ_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    (diagZ n j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then ((if y j then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := by
  rw [diagZ, diagPhaseUnitary_apply, monomialBoolFun_rowOfFinset_singleton]

theorem diagCZ_apply {n : ℕ} (i j : Fin n) (y x : Fin n → Bool) :
    (diagCZ n i j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then ((if y i && y j then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := by
  rw [diagCZ, diagPhaseUnitary_apply, monomialBoolFun_rowOfFinset_pair]

theorem diagCCZ_apply {n : ℕ} (a b c : Fin n) (y x : Fin n → Bool) :
    (diagCCZ n a b c : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then ((if y a && y b && y c then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := by
  rw [diagCCZ, diagPhaseUnitary_apply, monomialBoolFun_rowOfFinset_triple]

@[simp] theorem diagZ_mul_self (n : ℕ) (j : Fin n) : diagZ n j * diagZ n j = 1 :=
  diagPhaseUnitary_mul_self _ _

@[simp] theorem diagCZ_mul_self (n : ℕ) (i j : Fin n) : diagCZ n i j * diagCZ n i j = 1 :=
  diagPhaseUnitary_mul_self _ _

@[simp] theorem diagCCZ_mul_self (n : ℕ) (a b c : Fin n) :
    diagCCZ n a b c * diagCCZ n a b c = 1 :=
  diagPhaseUnitary_mul_self _ _

theorem diagZ_eq (n : ℕ) (j : Fin n) :
    diagZ n j =
      diagPhaseUnitary (monomialBoolFun (rowOfFinset {j})) (monomialBoolFun_isSignValued _) := by
  rfl

theorem diagCZ_eq (n : ℕ) (i j : Fin n) :
    diagCZ n i j =
      diagPhaseUnitary (monomialBoolFun (rowOfFinset {i, j})) (monomialBoolFun_isSignValued _) := by
  rfl

theorem diagCCZ_eq (n : ℕ) (a b c : Fin n) :
    diagCCZ n a b c =
      diagPhaseUnitary (monomialBoolFun (rowOfFinset {a, b, c}))
        (monomialBoolFun_isSignValued _) := by
  rfl

theorem diagZ_eval_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (diagZ n j) (ket x) =
      (((if x j then (-1 : ℝ) else 1 : ℝ) : ℂ) • ket x) := by
  rw [diagZ_eq, diagPhaseUnitary_eval_ket, monomialBoolFun_rowOfFinset_singleton]

theorem diagCZ_eval_ket {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (diagCZ n i j) (ket x) =
      (((if x i && x j then (-1 : ℝ) else 1 : ℝ) : ℂ) • ket x) := by
  rw [diagCZ_eq, diagPhaseUnitary_eval_ket, monomialBoolFun_rowOfFinset_pair]

theorem diagCCZ_eval_ket {n : ℕ} (a b c : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (diagCCZ n a b c) (ket x) =
      (((if x a && x b && x c then (-1 : ℝ) else 1 : ℝ) : ℂ) • ket x) := by
  rw [diagCCZ_eq, diagPhaseUnitary_eval_ket, monomialBoolFun_rowOfFinset_triple]

/-- Unitary matrix of a permutation `σ` of computational basis states `Fin n → Bool`. -/
noncomputable def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm σ

theorem permUnitary_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (y x : Fin n → Bool) :
    (permUnitary σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x = if y = σ x then 1 else 0 :=
  Gate.ofPerm_apply σ y x

theorem permUnitary_eval_ket {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
    unitaryEquiv (permUnitary σ) (ket x) = ket (σ x) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, permUnitary_apply, ket_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx; simp [hzx]
  · intro hx; exact absurd (mem_univ x) hx

/-- Pauli-`X` unitary flipping qubit `j` on `n` qubits. -/
noncomputable def pauliXUnitary (n : ℕ) (j : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  permUnitary (Function.Involutive.toPerm (fun x => Function.update x j (!x j)) fun x => by
    funext r
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr])

theorem pauliXUnitary_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    (pauliXUnitary n j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x j (!x j) then 1 else 0 :=
  permUnitary_apply _ y x

theorem pauliXUnitary_eval_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (pauliXUnitary n j) (ket x) = ket (Function.update x j (!x j)) :=
  permUnitary_eval_ket _ x

/-- Basis permutation swapping qubit wires `i` and `j`. -/
def wireSwapPerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)

theorem wireSwapPerm_apply {n : ℕ} (i j : Fin n) (x : Fin n → Bool) (r : Fin n) :
    wireSwapPerm i j x r = x (Equiv.swap i j r) := by
  rfl

theorem wireSwapPerm_involutive {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    wireSwapPerm i j (wireSwapPerm i j x) = x := by
  funext r
  rw [wireSwapPerm_apply, wireSwapPerm_apply, Equiv.swap_apply_self]

theorem wireSwapPerm_zeroBits {n : ℕ} (i j : Fin n) :
    wireSwapPerm i j (zeroBits n) = zeroBits n := by
  funext r
  rw [wireSwapPerm_apply, zeroBits_apply, zeroBits_apply]

/-- Two-qubit `SWAP` unitary exchanging wires `i` and `j` on `n` qubits. -/
noncomputable def swapUnitary (n : ℕ) (i j : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  permUnitary (wireSwapPerm i j)

theorem swapUnitary_apply {n : ℕ} (i j : Fin n) (y x : Fin n → Bool) :
    (swapUnitary n i j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = wireSwapPerm i j x then 1 else 0 :=
  permUnitary_apply _ y x

theorem swapUnitary_eval_ket {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (swapUnitary n i j) (ket x) = ket (wireSwapPerm i j x) :=
  permUnitary_eval_ket _ x

@[simp] theorem swapUnitary_mul_self (n : ℕ) (i j : Fin n) :
    swapUnitary n i j * swapUnitary n i j = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, swapUnitary_apply, Submonoid.coe_one,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (wireSwapPerm i j x)]
  · simp [wireSwapPerm_involutive]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (mem_univ _) h

@[simp] theorem star_swapUnitary (n : ℕ) (i j : Fin n) :
    star (swapUnitary n i j) = swapUnitary n i j := by
  have hstar : star (swapUnitary n i j) * swapUnitary n i j = 1 :=
    Subtype.ext (Unitary.star_mul_self_of_mem (swapUnitary n i j).2)
  calc
    star (swapUnitary n i j)
        = star (swapUnitary n i j) * (swapUnitary n i j * swapUnitary n i j) := by
          rw [swapUnitary_mul_self, mul_one]
    _ = (star (swapUnitary n i j) * swapUnitary n i j) * swapUnitary n i j := by
          rw [mul_assoc]
    _ = swapUnitary n i j := by rw [hstar, one_mul]

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n` selecting qubit `j`. -/
private def singleWireEmb {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

/-- Single-qubit Hadamard gate acting on wire `j` of an `n`-qubit register. -/
noncomputable def singleHadamard (n : ℕ) (j : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (singleWireEmb j) Gate.hadamard

theorem singleHadamard_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    (singleHadamard n j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ r ≠ j, y r = x r then
        (((if y j && x j then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [singleHadamard, place_apply]
  have hiff : (∀ r, (¬∃ a : Fin 1, singleWireEmb j a = r) → y r = x r) ↔
      ∀ r ≠ j, y r = x r := by
    refine forall_congr' fun r => ⟨fun h hr => h ?_, fun h hr => h ?_⟩
    · rintro ⟨a, rfl⟩
      exact hr rfl
    · rintro rfl
      exact hr ⟨0, rfl⟩
  rw [if_congr hiff rfl rfl]
  by_cases h : ∀ r ≠ j, y r = x r
  · rw [ite_eq_left h, ite_eq_left h, Gate.hadamard_apply]
    change (if y j && x j then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = _
    cases y j <;> cases x j <;> simp
  · rw [ite_eq_right h, ite_eq_right h]

@[simp] theorem singleHadamard_mul_self (n : ℕ) (j : Fin n) :
    singleHadamard n j * singleHadamard n j = 1 := by
  rw [singleHadamard, ← map_mul, Gate.hadamard_mul_self, map_one]

/-- Matrix entries of `singleHadamard n i * singleHadamard n j` for distinct `i ≠ j`. -/
theorem singleHadamard_mul_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (y x : Fin n → Bool) :
    ((singleHadamard n i * singleHadamard n j : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ r, r ≠ i → r ≠ j → y r = x r then
        (((if y i && x i then (-1 : ℝ) else 1) *
          (if y j && x j then (-1 : ℝ) else 1) * (2 : ℝ)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [singleHadamard_apply]
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  by_cases hrest : ∀ r, r ≠ i → r ≠ j → y r = x r
  · rw [ite_eq_left hrest]
    let z₁ : Fin n → Bool := Function.update y i (x i)
    rw [Finset.sum_eq_single z₁]
    · have h1 : ∀ r ≠ i, y r = z₁ r := fun r hr => by simp [z₁, hr]
      have h2' : ∀ r ≠ j, z₁ r = x r := fun r hr => by
        by_cases hri : r = i
        · rw [hri]; simp [z₁]
        · simp [z₁, hri, hrest r hri hr]
      have hzi : z₁ i = x i := by simp [z₁]
      have hzj : z₁ j = y j := by simp [z₁, hij.symm]
      rw [ite_eq_left h1, ite_eq_left h2', hzi, hzj, ← Complex.ofReal_mul]
      congr 1
      calc
        ((if y i && x i then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹) *
            ((if y j && x j then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹)
            = (if y i && x i then (-1 : ℝ) else 1) * (if y j && x j then (-1 : ℝ) else 1) *
                ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
        _ = (if y i && x i then (-1 : ℝ) else 1) * (if y j && x j then (-1 : ℝ) else 1) *
              (2 : ℝ)⁻¹ := by rw [h2]
    · intro z _ hne
      by_cases h1 : ∀ r ≠ i, y r = z r
      · by_cases h2' : ∀ r ≠ j, z r = x r
        · exfalso
          apply hne
          funext r
          by_cases hri : r = i
          · rw [hri]; simp [z₁, h2' i hij]
          · simp [z₁, hri, (h1 r hri).symm]
        · rw [ite_eq_right h2', mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right hrest]
    push Not at hrest
    obtain ⟨r₀, hr₀i, hr₀j, hne⟩ := hrest
    refine sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ r ≠ i, y r = z r
    · have h2' : ¬∀ r ≠ j, z r = x r := fun h2' => hne ((h1 r₀ hr₀i).trans (h2' r₀ hr₀j))
      rw [ite_eq_right h2', mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem singleHadamard_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    singleHadamard n i * singleHadamard n j = singleHadamard n j * singleHadamard n i := by
  apply Subtype.ext
  ext y x
  rw [singleHadamard_mul_apply hij, singleHadamard_mul_apply hij.symm]
  have hiff : (∀ r, r ≠ i → r ≠ j → y r = x r) ↔ ∀ r, r ≠ j → r ≠ i → y r = x r :=
    ⟨fun h r hj hi => h r hi hj, fun h r hi hj => h r hj hi⟩
  rw [if_congr hiff rfl rfl]
  by_cases h : ∀ r, r ≠ j → r ≠ i → y r = x r
  · rw [ite_eq_left h, ite_eq_left h]
    congr 1; ring
  · rw [ite_eq_right h, ite_eq_right h]

theorem swapUnitary_comm_singleHadamard {n : ℕ} {i j l : Fin n}
    (hli : l ≠ i) (hlj : l ≠ j) :
    swapUnitary n i j * singleHadamard n l = singleHadamard n l * swapUnitary n i j := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [swapUnitary_apply, singleHadamard_apply]
  rw [Finset.sum_eq_single (wireSwapPerm i j y)]
  · rw [Finset.sum_eq_single (wireSwapPerm i j x)]
    · rw [ite_eq_left (wireSwapPerm_involutive i j y).symm, one_mul, ite_eq_left rfl, mul_one]
      have hiff : (∀ r ≠ l, wireSwapPerm i j y r = x r) ↔
          ∀ r ≠ l, y r = wireSwapPerm i j x r := by
        constructor
        · intro h r hr
          have hsw : Equiv.swap i j r ≠ l := by
            intro heq
            have : r = Equiv.swap i j l := by rw [← heq, Equiv.swap_apply_self]
            rw [Equiv.swap_apply_of_ne_of_ne hli hlj] at this
            exact hr this
          have := h (Equiv.swap i j r) hsw
          rw [wireSwapPerm_apply, Equiv.swap_apply_self] at this
          rw [wireSwapPerm_apply]
          exact this
        · intro h r hr
          have hsw : Equiv.swap i j r ≠ l := by
            intro heq
            have : r = Equiv.swap i j l := by rw [← heq, Equiv.swap_apply_self]
            rw [Equiv.swap_apply_of_ne_of_ne hli hlj] at this
            exact hr this
          have := h (Equiv.swap i j r) hsw
          rw [wireSwapPerm_apply, Equiv.swap_apply_self] at this
          rw [wireSwapPerm_apply]
          exact this
      have hyl : wireSwapPerm i j y l = y l := by
        rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]
      have hxl : wireSwapPerm i j x l = x l := by
        rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]
      rw [if_congr hiff rfl rfl, hyl, hxl]
    · intro z _ hz; rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · intro z _ hz
    have hne : y ≠ wireSwapPerm i j z := fun h => hz (by
      rw [h, wireSwapPerm_involutive])
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Product of `singleHadamard` on wires `0, …, t - 1` of an `n`-qubit register. -/
noncomputable def hadamardRange (n : ℕ) : (t : ℕ) → t ≤ n → unitaryGroup (Fin n → Bool) ℂ
  | 0, _ => 1
  | t + 1, ht => singleHadamard n ⟨t, by omega⟩ * hadamardRange n t (by omega)

theorem hadamardRange_zero (n : ℕ) : hadamardRange n 0 (Nat.zero_le n) = 1 := by
  rfl

theorem hadamardRange_succ (n t : ℕ) (ht : t + 1 ≤ n) :
    hadamardRange n (t + 1) ht = singleHadamard n ⟨t, by omega⟩ * hadamardRange n t (by omega) := by
  rfl

theorem hadamardRange_apply (n : ℕ) (t : ℕ) (ht : t ≤ n) (y x : Fin n → Bool) :
    (hadamardRange n t ht : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j : Fin n, t ≤ j.1 → y j = x j then
        ((((-1 : ℝ) ^ (∑ j : Fin t, if y ⟨j.1, by omega⟩ && x ⟨j.1, by omega⟩ then 1 else 0)) *
          ((Real.sqrt 2)⁻¹) ^ t : ℝ) : ℂ)
      else 0 := by
  induction t generalizing y with
  | zero =>
    rw [hadamardRange_zero, Submonoid.coe_one, Matrix.one_apply]
    simp only [Nat.zero_le, forall_const, Finset.univ_eq_empty, Finset.sum_empty, pow_zero,
      mul_one, Complex.ofReal_one]
    exact if_congr ⟨fun h j => congrFun h j, fun h => funext h⟩ rfl rfl
  | succ t ih =>
    rw [hadamardRange_succ, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [singleHadamard_apply]
    let j₀ : Fin n := ⟨t, by omega⟩
    by_cases htail : ∀ j : Fin n, t + 1 ≤ j.1 → y j = x j
    · rw [ite_eq_left htail]
      let z₀ : Fin n → Bool := Function.update y j₀ (x j₀)
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ r ≠ j₀, y r = z₀ r := fun r hr => by simp [z₀, hr]
        have h2 : ∀ j : Fin n, t ≤ j.1 → z₀ j = x j := fun j hj => by
          by_cases hjeq : j = j₀
          · rw [hjeq]; simp [z₀]
          · have hgt : t + 1 ≤ j.1 := by
              have : j.1 ≠ t := fun h => hjeq (Fin.ext h)
              omega
            simp [z₀, hjeq, htail j hgt]
        rw [ite_eq_left h1, ih (by omega) z₀, ite_eq_left h2]
        have hz₀_eq : ∀ j : Fin t, z₀ ⟨j.1, by omega⟩ = y ⟨j.1, by omega⟩ := fun j => by
          have hne : (⟨j.1, by omega⟩ : Fin n) ≠ j₀ := by
            intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
          simp [z₀, hne]
        simp_rw [hz₀_eq]
        have hz₀_j₀ : z₀ j₀ = x j₀ := by simp [z₀]
        rw [hz₀_j₀, ← Complex.ofReal_mul]
        congr 1
        rw [Fin.sum_univ_castSucc, pow_add, pow_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        change ((if y j₀ && x j₀ then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹) * _ = _
        have hbit : (-1 : ℝ) ^ (if y j₀ && x j₀ then 1 else 0) =
            if y j₀ && x j₀ then (-1 : ℝ) else 1 := by
          cases y j₀ <;> cases x j₀ <;> norm_num
        rw [hbit]
        ring
      · intro z _ hne
        by_cases h1 : ∀ r ≠ j₀, y r = z r
        · rw [ih (by omega) z]
          by_cases h2 : ∀ j : Fin n, t ≤ j.1 → z j = x j
          · exfalso
            apply hne
            funext r
            by_cases hr : r = j₀
            · rw [hr]; simp [z₀, h2 j₀ (le_refl t)]
            · simp [z₀, hr, (h1 r hr).symm]
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right htail]
      push Not at htail
      obtain ⟨j₁, hj₁, hne⟩ := htail
      refine sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ r ≠ j₀, y r = z r
      · rw [ih (by omega) z]
        have h2 : ¬∀ j : Fin n, t ≤ j.1 → z j = x j := by
          intro h2
          have hj1_ne : j₁ ≠ j₀ := by
            intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
          exact hne ((h1 j₁ hj1_ne).trans (h2 j₁ (by omega)))
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- The product of `singleHadamard` over all `n` wires equals `hadamardLayer n`. -/
theorem hadamardRange_eq_hadamardLayer (n : ℕ) :
    hadamardRange n n le_rfl = hadamardLayer n := by
  apply Subtype.ext
  ext y x
  rw [hadamardRange_apply, coe_hadamardLayer, hadamardMatrixN_apply, bitDot_eq_sum]
  have hall : ∀ j : Fin n, n ≤ j.1 → y j = x j := fun j hj => absurd hj (not_le.mpr j.isLt)
  rw [ite_eq_left hall]

/-! ### Conjugation identities: `H^{⊗ n} Z_j H^{⊗ n} = X_j` and the SWAP–Hadamard gadget -/

/-- **Pauli conjugation on `n` qubits** (`main.tex:328`): `H^{⊗ n} Z_j H^{⊗ n} = X_j`. -/
theorem hadamardLayer_mul_diagZ_mul_hadamardLayer (n : ℕ) (j : Fin n) :
    hadamardLayer n * diagZ n j * hadamardLayer n = pauliXUnitary n j := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_hadamardLayer, Matrix.mul_apply,
    pauliXUnitary_apply]
  have hcollapse :
      ∀ z : Fin n → Bool,
        ((hadamardMatrixN n * (diagZ n j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y z) =
          hadamardMatrixN n y z * ((if z j then (-1 : ℝ) else 1 : ℝ) : ℂ) := fun z => by
    rw [Matrix.mul_apply]
    simp_rw [diagZ_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; simp [hwz]
    · intro hz; exact absurd (mem_univ _) hz
  simp_rw [hcollapse]
  have hreal :
      (∑ z : Fin n → Bool,
          ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) * (if z j then (-1 : ℝ) else 1) *
            ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
        if y = Function.update x j (!x j) then 1 else 0 := by
    have hfactor :
        (∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) * (if z j then (-1 : ℝ) else 1) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ z : Fin n → Bool,
              (-1 : ℝ) ^ bitDot y z * (if z j then (-1 : ℝ) else 1) * (-1 : ℝ) ^ bitDot z x := by
      have hinv : ((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]
      rw [← hinv, Finset.mul_sum]
      refine sum_congr rfl fun z _ => by ring
    rw [hfactor]
    have hprod_sum :
        (∑ z : Fin n → Bool,
            (-1 : ℝ) ^ bitDot y z * (if z j then (-1 : ℝ) else 1) * (-1 : ℝ) ^ bitDot z x) =
          ∏ r : Fin n, ∑ b : Bool,
            (if y r && b then (-1 : ℝ) else 1) *
              (if r = j then (if b then (-1 : ℝ) else 1) else 1) *
              (if b && x r then (-1 : ℝ) else 1) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun z _ => ?_
      have hsingle :
          (if z j then (-1 : ℝ) else 1) =
            ∏ r : Fin n, if r = j then (if z r then (-1 : ℝ) else 1) else 1 := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro r _ hr; simp [hr]
        · intro hj; exact absurd (mem_univ _) hj
      rw [neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod, hsingle,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hprod_sum]
    by_cases hyx : y = Function.update x j (!x j)
    · subst hyx
      have hterm :
          ∀ r : Fin n,
            (∑ b : Bool,
                (if Function.update x j (!x j) r && b then (-1 : ℝ) else 1) *
                  (if r = j then (if b then (-1 : ℝ) else 1) else 1) *
                  (if b && x r then (-1 : ℝ) else 1)) = 2 := fun r => by
        rw [Fintype.sum_bool]
        by_cases hrj : r = j
        · subst hrj
          simp only [Function.update_self, ↓reduceIte]
          cases x r <;> norm_num
        · simp only [Function.update_of_ne hrj, hrj, ↓reduceIte]
          cases x r <;> norm_num
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ↓reduceIte]
      exact inv_mul_cancel₀ (by positivity)
    · rw [ite_eq_right hyx]
      have hex : ∃ r : Fin n, y r ≠ Function.update x j (!x j) r := by
        by_contra hall
        push Not at hall
        exact hyx (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      have hzero :
          (∑ b : Bool,
              (if y r₀ && b then (-1 : ℝ) else 1) *
                (if r₀ = j then (if b then (-1 : ℝ) else 1) else 1) *
                (if b && x r₀ then (-1 : ℝ) else 1)) = 0 := by
        rw [Fintype.sum_bool]
        by_cases hrj : r₀ = j
        · subst hrj
          simp only [Function.update_self] at hr₀
          simp only [↓reduceIte]
          cases hy : y r₀ <;> cases hx : x r₀ <;> simp [hy, hx] at hr₀ ⊢
        · simp only [Function.update_of_ne hrj] at hr₀
          simp only [hrj, ↓reduceIte]
          cases hy : y r₀ <;> cases hx : x r₀ <;> simp [hy, hx] at hr₀ ⊢
      rw [Finset.prod_eq_zero (mem_univ r₀) hzero, mul_zero]
  calc
    ∑ z : Fin n → Bool,
        hadamardMatrixN n y z * ((if z j then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          hadamardMatrixN n z x
        = ((∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) * (if z j then (-1 : ℝ) else 1) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n) : ℝ) : ℂ) := by
          simp only [hadamardMatrixN_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    _ = ((if y = Function.update x j (!x j) then (1 : ℝ) else 0 : ℝ) : ℂ) := by rw [hreal]
    _ = if y = Function.update x j (!x j) then 1 else 0 := by split_ifs <;> simp

/-- Explicit matrix entries of `H^{⊗ n} CZ_{i, j} H^{⊗ n}` for distinct wires `i ≠ j`:
it acts as the identity off `{i, j}` and as `(y_i ≠ x_i ∧ y_j ≠ x_j ? -1/2 : 1/2)` on `{i, j}`. -/
theorem hadamardLayer_mul_diagCZ_mul_hadamardLayer_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y x : Fin n → Bool) :
    ((hadamardLayer n * diagCZ n i j * hadamardLayer n : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ r, r ≠ i → r ≠ j → y r = x r then
        ((if (y i != x i) && (y j != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_hadamardLayer, Matrix.mul_apply]
  have hcollapse :
      ∀ z : Fin n → Bool,
        ((hadamardMatrixN n * (diagCZ n i j : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y z) =
          hadamardMatrixN n y z * ((if z i && z j then (-1 : ℝ) else 1 : ℝ) : ℂ) := fun z => by
    rw [Matrix.mul_apply]
    simp_rw [diagCZ_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; simp [hwz]
    · intro hz; exact absurd (mem_univ _) hz
  simp_rw [hcollapse]
  have hreal :
      (∑ z : Fin n → Bool,
          ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
            (if z i && z j then (-1 : ℝ) else 1) *
            ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
        if ∀ r, r ≠ i → r ≠ j → y r = x r then
          if (y i != x i) && (y j != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹
        else 0 := by
    have hfactor :
        (∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
              (if z i && z j then (-1 : ℝ) else 1) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ z : Fin n → Bool,
              (-1 : ℝ) ^ bitDot y z * (if z i && z j then (-1 : ℝ) else 1) *
                (-1 : ℝ) ^ bitDot z x := by
      have hinv : ((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]
      rw [← hinv, Finset.mul_sum]
      refine sum_congr rfl fun z _ => by ring
    rw [hfactor]
    let A : Fin 2 ↪ Fin n :=
      ⟨![i, j], fun a b hab => by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hij
        · exact absurd hab.symm hij
        · rfl⟩
    let eqv := splitEquiv A
    rw [Fintype.sum_equiv eqv _ (fun p =>
      (-1 : ℝ) ^ bitDot y (eqv.symm p) *
        (if (eqv.symm p) i && (eqv.symm p) j then (-1 : ℝ) else 1) *
        (-1 : ℝ) ^ bitDot (eqv.symm p) x) (fun z => by
      simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hsplit :
        ∀ (b : Fin 2 → Bool) (r : {q : Fin n // ¬∃ t : Fin 2, A t = q} → Bool),
          (-1 : ℝ) ^ bitDot y (eqv.symm (b, r)) *
              (if (eqv.symm (b, r)) i && (eqv.symm (b, r)) j then (-1 : ℝ) else 1) *
              (-1 : ℝ) ^ bitDot (eqv.symm (b, r)) x =
            ((if y i && b 0 then (-1 : ℝ) else 1) * (if y j && b 1 then (-1 : ℝ) else 1) *
              (if b 0 && b 1 then (-1 : ℝ) else 1) *
              (if b 0 && x i then (-1 : ℝ) else 1) * (if b 1 && x j then (-1 : ℝ) else 1)) *
            ∏ q : {q : Fin n // ¬∃ t : Fin 2, A t = q},
              (if y q.1 && r q then (-1 : ℝ) else 1) * (if r q && x q.1 then (-1 : ℝ) else 1) := by
      intro b r
      have hi_eq : eqv.symm (b, r) i = b 0 := splitEquiv_symm_apply_wire A b r 0
      have hj_eq : eqv.symm (b, r) j = b 1 := splitEquiv_symm_apply_wire A b r 1
      have hrest_eq :
          ∀ q : {q : Fin n // ¬∃ t : Fin 2, A t = q}, eqv.symm (b, r) q.1 = r q := fun q =>
        splitEquiv_symm_apply_of_not A b r q.1 q.2
      have hsplit_prod :
          ∀ g : Fin n → ℝ,
            (∏ t : Fin n, g t) =
              g i * g j * ∏ q : {q : Fin n // ¬∃ t : Fin 2, A t = q}, g q.1 := by
        intro g
        rw [← Finset.mul_prod_erase univ g (mem_univ i),
          ← Finset.mul_prod_erase (univ.erase i) g (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
          ← mul_assoc]
        congr 1
        refine Finset.prod_bij (fun (t : Fin n) ht =>
            ⟨t, by
              rintro ⟨a, rfl⟩
              fin_cases a
              · exact (mem_erase.mp (mem_erase.mp ht).2).1 rfl
              · exact (mem_erase.mp ht).1 rfl⟩)
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun q _ => ⟨q.1, by
            have hqi : q.1 ≠ i := fun h => q.2 ⟨0, h.symm⟩
            have hqj : q.1 ≠ j := fun h => q.2 ⟨1, h.symm⟩
            exact mem_erase.mpr ⟨hqj, mem_erase.mpr ⟨hqi, mem_univ _⟩⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hi_eq, hj_eq, neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod,
        hsplit_prod (fun t => if y t && eqv.symm (b, r) t then (-1 : ℝ) else 1),
        hsplit_prod (fun t => if eqv.symm (b, r) t && x t then (-1 : ℝ) else 1),
        hi_eq, hj_eq]
      simp_rw [hrest_eq]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hrest_sum :
        (∑ r : {q : Fin n // ¬∃ t : Fin 2, A t = q} → Bool,
            ∏ q : {q : Fin n // ¬∃ t : Fin 2, A t = q},
              (if y q.1 && r q then (-1 : ℝ) else 1) * (if r q && x q.1 then (-1 : ℝ) else 1)) =
          if ∀ r, r ≠ i → r ≠ j → y r = x r then (2 : ℝ) ^ (n - 2) else 0 := by
      rw [← Fintype.prod_sum
        (fun (q : {q : Fin n // ¬∃ t : Fin 2, A t = q}) (b : Bool) =>
          (if y q.1 && b then (-1 : ℝ) else 1) * (if b && x q.1 then (-1 : ℝ) else 1))]
      have hcard : Fintype.card {q : Fin n // ¬∃ t : Fin 2, A t = q} = n - 2 := by
        have hbij : Fintype.card {q : Fin n // ¬∃ t : Fin 2, A t = q} =
            ((univ : Finset (Fin n)).erase i |>.erase j).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext q
          simp only [mem_filter, mem_univ, true_and, mem_erase, not_exists, Fin.forall_fin_two,
            and_true]
          exact ⟨fun ⟨h0, h1⟩ => ⟨Ne.symm h1, Ne.symm h0⟩,
            fun ⟨h1, h0⟩ => ⟨Ne.symm h0, Ne.symm h1⟩⟩
        rw [hbij, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      by_cases hrest : ∀ r, r ≠ i → r ≠ j → y r = x r
      · rw [ite_eq_left hrest]
        have hterm :
            ∀ q : {q : Fin n // ¬∃ t : Fin 2, A t = q},
              (∑ b : Bool, (if y q.1 && b then (-1 : ℝ) else 1) *
                (if b && x q.1 then (-1 : ℝ) else 1)) = 2 := fun q => by
          have hqi : q.1 ≠ i := fun h => q.2 ⟨0, h.symm⟩
          have hqj : q.1 ≠ j := fun h => q.2 ⟨1, h.symm⟩
          rw [Fintype.sum_bool, hrest q.1 hqi hqj]
          cases x q.1 <;> norm_num
        simp only [hterm, Finset.prod_const, Finset.card_univ, hcard]
      · rw [ite_eq_right hrest]
        push Not at hrest
        obtain ⟨r₀, hr₀i, hr₀j, hne⟩ := hrest
        let q₀ : {q : Fin n // ¬∃ t : Fin 2, A t = q} := ⟨r₀, by
          rintro ⟨a, ha⟩
          fin_cases a
          · exact hr₀i ha.symm
          · exact hr₀j ha.symm⟩
        have hzero :
            (∑ b : Bool, (if y q₀.1 && b then (-1 : ℝ) else 1) *
              (if b && x q₀.1 then (-1 : ℝ) else 1)) = 0 := by
          rw [Fintype.sum_bool]
          cases hy : y r₀ <;> cases hx : x r₀ <;> simp [hy, hx] at hne ⊢
        exact Finset.prod_eq_zero (mem_univ q₀) hzero
    rw [hrest_sum]
    have hn2 : 2 ≤ n := by
      have hcard : ({i, j} : Finset (Fin n)).card ≤ n := by
        simpa [Fintype.card_fin] using card_le_univ ({i, j} : Finset (Fin n))
      rw [card_pair hij] at hcard
      exact hcard
    by_cases hrest : ∀ r, r ≠ i → r ≠ j → y r = x r
    · rw [ite_eq_left hrest, ite_eq_left hrest]
      have h2sum :
          (∑ b : Fin 2 → Bool,
              (if y i && b 0 then (-1 : ℝ) else 1) * (if y j && b 1 then (-1 : ℝ) else 1) *
                (if b 0 && b 1 then (-1 : ℝ) else 1) *
                (if b 0 && x i then (-1 : ℝ) else 1) * (if b 1 && x j then (-1 : ℝ) else 1)) =
            4 * (if (y i != x i) && (y j != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹) := by
        let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun b => (b 0, b 1)
            invFun := fun p => ![p.1, p.2]
            left_inv := fun b => by funext t; fin_cases t <;> rfl
            right_inv := fun p => by ext <;> rfl }
        have heq2 :
            (∑ b : Fin 2 → Bool,
                (if y i && b 0 then (-1 : ℝ) else 1) * (if y j && b 1 then (-1 : ℝ) else 1) *
                  (if b 0 && b 1 then (-1 : ℝ) else 1) *
                  (if b 0 && x i then (-1 : ℝ) else 1) * (if b 1 && x j then (-1 : ℝ) else 1)) =
              ∑ p : Bool × Bool,
                (if y i && p.1 then (-1 : ℝ) else 1) * (if y j && p.2 then (-1 : ℝ) else 1) *
                  (if p.1 && p.2 then (-1 : ℝ) else 1) *
                  (if p.1 && x i then (-1 : ℝ) else 1) * (if p.2 && x j then (-1 : ℝ) else 1) :=
          Fintype.sum_equiv e2 _ _ (fun _ => rfl)
        rw [heq2, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Fintype.sum_bool]
        cases y i <;> cases y j <;> cases x i <;> cases x j <;> norm_num
      rw [h2sum]
      have hpow : ((2 : ℝ) ^ n)⁻¹ * (4 * (2 : ℝ) ^ (n - 2)) = 1 := by
        have h4 : (4 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ n := by
          have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          rw [this, ← pow_add, show 2 + (n - 2) = n by omega]
        rw [h4]
        exact inv_mul_cancel₀ (by positivity)
      calc
        ((2 : ℝ) ^ n)⁻¹ *
            (4 * (if (y i != x i) && (y j != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹) *
              (2 : ℝ) ^ (n - 2))
            = (((2 : ℝ) ^ n)⁻¹ * (4 * (2 : ℝ) ^ (n - 2))) *
                (if (y i != x i) && (y j != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹) := by ring
        _ = _ := by rw [hpow, one_mul]
    · rw [ite_eq_right hrest, ite_eq_right hrest, mul_zero, mul_zero]
  calc
    ∑ z : Fin n → Bool,
        hadamardMatrixN n y z * ((if z i && z j then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          hadamardMatrixN n z x
        = ((∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
              (if z i && z j then (-1 : ℝ) else 1) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n) : ℝ) : ℂ) := by
          simp only [hadamardMatrixN_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    _ = _ := by
      rw [hreal]
      by_cases h : ∀ r, r ≠ i → r ≠ j → y r = x r
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero]

/-- **The SWAP–Hadamard gadget identity** (`main.tex:591`): on any `n` qubits and distinct wires
`i ≠ j`,
`H^{⊗ n} CZ_{i, j} H^{⊗ n} CZ_{i, j} H^{⊗ n} CZ_{i, j} H^{⊗ n} = SWAP_{i, j} H_i H_j`. -/
theorem hadamard_cz_gadget_eq_swap_hadamard {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hadamardLayer n * diagCZ n i j * hadamardLayer n * diagCZ n i j *
        hadamardLayer n * diagCZ n i j * hadamardLayer n =
      swapUnitary n i j * singleHadamard n i * singleHadamard n j := by
  have hgroup :
      hadamardLayer n * diagCZ n i j * hadamardLayer n * diagCZ n i j *
          hadamardLayer n * diagCZ n i j * hadamardLayer n =
        (hadamardLayer n * diagCZ n i j * hadamardLayer n) * diagCZ n i j *
          (hadamardLayer n * diagCZ n i j * hadamardLayer n) := by
    simp [mul_assoc]
  rw [hgroup]
  apply Subtype.ext
  ext y x
  set M := hadamardLayer n * diagCZ n i j * hadamardLayer n
  have hM : ∀ u v : Fin n → Bool,
      (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) u v =
        if ∀ r, r ≠ i → r ≠ j → u r = v r then
          ((if (u i != v i) && (u j != v j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ : ℝ) : ℂ)
        else 0 :=
    fun u v => hadamardLayer_mul_diagCZ_mul_hadamardLayer_apply hij u v
  have hLHS :
      ((M * diagCZ n i j * M : unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        ∑ z : Fin n → Bool,
          (M : Matrix _ _ ℂ) y z * ((if z i && z j then (-1 : ℝ) else 1 : ℝ) : ℂ) *
            (M : Matrix _ _ ℂ) z x := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    congr 1
    rw [Matrix.mul_apply]
    simp_rw [diagCZ_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; simp [hwz]
    · intro hz; exact absurd (mem_univ _) hz
  have hRHS :
      ((swapUnitary n i j * singleHadamard n i * singleHadamard n j :
          unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        if ∀ r, r ≠ i → r ≠ j → y r = x r then
          (((if y j && x i then (-1 : ℝ) else 1) *
            (if y i && x j then (-1 : ℝ) else 1) * (2 : ℝ)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [mul_assoc, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [swapUnitary_apply]
    rw [Finset.sum_eq_single (wireSwapPerm i j y)]
    · rw [ite_eq_left (wireSwapPerm_involutive i j y).symm, one_mul, singleHadamard_mul_apply hij]
      have hiff : (∀ r, r ≠ i → r ≠ j → wireSwapPerm i j y r = x r) ↔
          ∀ r, r ≠ i → r ≠ j → y r = x r := by
        refine forall_congr' fun r => forall_congr' fun hri => forall_congr' fun hrj => ?_
        rw [wireSwapPerm_apply, Equiv.swap_apply_of_ne_of_ne hri hrj]
      rw [if_congr hiff rfl rfl]
      by_cases h : ∀ r, r ≠ i → r ≠ j → y r = x r
      · rw [ite_eq_left h, ite_eq_left h, wireSwapPerm_apply, wireSwapPerm_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rw [ite_eq_right h, ite_eq_right h]
    · intro z _ hne
      have : y ≠ wireSwapPerm i j z := fun h => hne (by rw [h, wireSwapPerm_involutive])
      rw [ite_eq_right this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [hLHS, hRHS]
  by_cases hrest : ∀ r, r ≠ i → r ≠ j → y r = x r
  · rw [ite_eq_left hrest]
    let f2 : Bool × Bool → (Fin n → Bool) :=
      fun p => Function.update (Function.update y i p.1) j p.2
    have hsum4 :
        (∑ z : Fin n → Bool,
            (M : Matrix _ _ ℂ) y z * ((if z i && z j then (-1 : ℝ) else 1 : ℝ) : ℂ) *
              (M : Matrix _ _ ℂ) z x) =
          ∑ p : Bool × Bool,
            (M : Matrix _ _ ℂ) y (f2 p) *
              ((if (f2 p) i && (f2 p) j then (-1 : ℝ) else 1 : ℝ) : ℂ) *
              (M : Matrix _ _ ℂ) (f2 p) x := by
      refine (Finset.sum_subset (subset_univ (Finset.image f2 univ)) ?_).symm.trans ?_
      · intro z _ hz
        rw [hM y z]
        by_cases hzy : ∀ r, r ≠ i → r ≠ j → y r = z r
        · exfalso
          apply hz
          rw [mem_image]
          refine ⟨(z i, z j), mem_univ _, ?_⟩
          funext r
          by_cases hrj : r = j
          · rw [hrj]; simp [f2]
          · by_cases hri : r = i
            · rw [hri]; simp [f2, hij]
            · simp [f2, hri, hrj, hzy r hri hrj]
        · rw [ite_eq_right hzy, zero_mul, zero_mul]
      · rw [Finset.sum_image]
        intro p₁ _ p₂ _ hp
        have hi1 := congrFun hp i
        have hj1 := congrFun hp j
        simp only [f2, Function.update_self, Function.update_of_ne hij] at hi1 hj1
        exact Prod.ext hi1 hj1
    rw [hsum4, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_bool]
    have hM_f2 :
        ∀ a b : Bool,
          (M : Matrix _ _ ℂ) y (f2 (a, b)) =
            ((if (y i != a) && (y j != b) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ : ℝ) : ℂ) :=
      fun a b => by
        rw [hM]
        have h1 : ∀ r, r ≠ i → r ≠ j → y r = f2 (a, b) r := fun r hri hrj => by
          simp [f2, hri, hrj]
        rw [ite_eq_left h1]
        simp [f2, hij]
    have hM_f2' :
        ∀ a b : Bool,
          (M : Matrix _ _ ℂ) (f2 (a, b)) x =
            ((if (a != x i) && (b != x j) then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ : ℝ) : ℂ) :=
      fun a b => by
        rw [hM]
        have h1 : ∀ r, r ≠ i → r ≠ j → f2 (a, b) r = x r := fun r hri hrj => by
          simp [f2, hri, hrj, hrest r hri hrj]
        rw [ite_eq_left h1]
        simp [f2, hij]
    simp only [hM_f2, hM_f2', f2, Function.update_self, Function.update_of_ne hij]
    norm_cast
    cases y i <;> cases y j <;> cases x i <;> cases x j <;> norm_num
  · rw [ite_eq_right hrest]
    push Not at hrest
    obtain ⟨r₀, hr₀i, hr₀j, hne⟩ := hrest
    refine sum_eq_zero fun z _ => ?_
    rw [hM y z, hM z x]
    by_cases h1 : ∀ r, r ≠ i → r ≠ j → y r = z r
    · have h2 : ¬∀ r, r ≠ i → r ≠ j → z r = x r :=
        fun h2 => hne ((h1 r₀ hr₀i hr₀j).trans (h2 r₀ hr₀i hr₀j))
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]

/-- Two-qubit specialization (`n = 2`) of Eq. (`main.tex:591`):
`H^{⊗ 2} CZ H^{⊗ 2} CZ H^{⊗ 2} CZ H^{⊗ 2} = SWAP H^{⊗ 2}`. -/
theorem hadamard_cz_gadget_two_qubits :
    hadamardLayer 2 * diagCZ 2 0 1 * hadamardLayer 2 * diagCZ 2 0 1 *
        hadamardLayer 2 * diagCZ 2 0 1 * hadamardLayer 2 =
      swapUnitary 2 0 1 * hadamardLayer 2 := by
  have h := hadamard_cz_gadget_eq_swap_hadamard (n := 2) (i := 0) (j := 1) (by decide)
  rw [h, mul_assoc]
  congr 1
  apply Subtype.ext
  ext y x
  rw [singleHadamard_mul_apply (by decide), coe_hadamardLayer, hadamardMatrixN_apply]
  have hall : ∀ r : Fin 2, r ≠ 0 → r ≠ 1 → y r = x r :=
    fun r h0 h1 => by fin_cases r <;> contradiction
  rw [ite_eq_left hall]
  congr 1
  have hdot : bitDot y x = (if y 0 && x 0 then 1 else 0) + (if y 1 && x 1 then 1 else 0) := by
    rw [bitDot_eq_sum, Fin.sum_univ_two]
  rw [hdot, pow_add, show ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> norm_num

/-! ### Concatenation and padding laws for `forrelationUnitary` -/

/-- Helper to combine two function families into `Fin (k₁ + k₂)`. -/
def appendFuncs {n k₁ k₂ : ℕ} (f₁ : Fin k₁ → (Fin n → Bool) → ℝ)
    (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) : Fin (k₁ + k₂) → (Fin n → Bool) → ℝ :=
  Fin.append f₁ f₂

theorem appendFuncs_left {n k₁ k₂ : ℕ} (f₁ : Fin k₁ → (Fin n → Bool) → ℝ)
    (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) (a : Fin k₁) :
    appendFuncs f₁ f₂ (Fin.castAdd k₂ a) = f₁ a :=
  Fin.append_left f₁ f₂ a

theorem appendFuncs_right {n k₁ k₂ : ℕ} (f₁ : Fin k₁ → (Fin n → Bool) → ℝ)
    (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) (b : Fin k₂) :
    appendFuncs f₁ f₂ (Fin.natAdd k₁ b) = f₂ b :=
  Fin.append_right f₁ f₂ b

theorem appendFuncs_isSignValued {n k₁ k₂ : ℕ} {f₁ : Fin k₁ → (Fin n → Bool) → ℝ}
    {f₂ : Fin k₂ → (Fin n → Bool) → ℝ} (h₁ : ∀ i, IsSignValued (f₁ i))
    (h₂ : ∀ i, IsSignValued (f₂ i)) (i : Fin (k₁ + k₂)) :
    IsSignValued (appendFuncs f₁ f₂ i) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [appendFuncs_left]; exact h₁ a
  · rw [appendFuncs_right]; exact h₂ b

/-- Congruence of `forrelationUnitary` under equal lengths `k₁ = k₂`. -/
theorem forrelationUnitary_congr_len {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f₁ : Fin k₁ → (Fin n → Bool) → ℝ) (h₁ : ∀ i, IsSignValued (f₁ i))
    (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) (h₂ : ∀ i, IsSignValued (f₂ i))
    (heq : ∀ i : Fin k₁, f₁ i = f₂ ⟨i.1, hk ▸ i.isLt⟩) :
    forrelationUnitary f₁ h₁ = forrelationUnitary f₂ h₂ := by
  subst hk
  have hf : f₁ = f₂ := funext heq
  subst hf
  rfl

/-- Appending `f₂` after `f₁` multiplies `forrelationUnitary f₁` on the left by
`U_F(f₂) * H^{⊗ n}` (canceling the shared Hadamard layer between `f₁` and `f₂`). -/
theorem forrelationUnitary_append {n k₁ : ℕ} (f₁ : Fin k₁ → (Fin n → Bool) → ℝ)
    (h₁ : ∀ i, IsSignValued (f₁ i)) :
    ∀ {k₂ : ℕ} (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) (h₂ : ∀ i, IsSignValued (f₂ i)),
      forrelationUnitary (appendFuncs f₁ f₂) (appendFuncs_isSignValued h₁ h₂) =
        forrelationUnitary f₂ h₂ * hadamardLayer n * forrelationUnitary f₁ h₁
  | 0, f₂, h₂ => by
    have heq : appendFuncs f₁ f₂ = f₁ := funext fun i => appendFuncs_left f₁ f₂ i
    have hEqU :
        forrelationUnitary (appendFuncs f₁ f₂) (appendFuncs_isSignValued h₁ h₂) =
          forrelationUnitary f₁ h₁ :=
      forrelationUnitary_congr_len rfl _ _ _ _ (fun i => congrFun heq i)
    rw [hEqU, forrelationUnitary_zero, hadamardLayer_mul_self, one_mul]
  | k₂ + 1, f₂, h₂ => by
    let g : Fin ((k₁ + k₂) + 1) → (Fin n → Bool) → ℝ :=
      fun i => appendFuncs f₁ f₂ ⟨i.1, by omega⟩
    have hg : ∀ i, IsSignValued (g i) := fun i => appendFuncs_isSignValued h₁ h₂ ⟨i.1, by omega⟩
    have hcongr :
        forrelationUnitary (appendFuncs f₁ f₂) (appendFuncs_isSignValued h₁ h₂) =
          forrelationUnitary g hg :=
      forrelationUnitary_congr_len (by omega) _ _ _ _ (fun _ => rfl)
    rw [hcongr, forrelationUnitary_succ, forrelationUnitary_succ]
    have hlast : g (Fin.last (k₁ + k₂)) = f₂ (Fin.last k₂) := by
      change appendFuncs f₁ f₂ (Fin.natAdd k₁ (Fin.last k₂)) = f₂ (Fin.last k₂)
      exact appendFuncs_right f₁ f₂ (Fin.last k₂)
    have hsub :
        forrelationUnitary (fun i : Fin (k₁ + k₂) => g i.castSucc) (fun i => hg i.castSucc) =
          forrelationUnitary (appendFuncs f₁ (fun i : Fin k₂ => f₂ i.castSucc))
            (appendFuncs_isSignValued h₁ (fun i => h₂ i.castSucc)) := by
      refine forrelationUnitary_congr_len rfl _ _ _ _ fun i => ?_
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · change appendFuncs f₁ f₂ (Fin.castAdd (k₂ + 1) a) = appendFuncs f₁ _ (Fin.castAdd k₂ a)
        rw [appendFuncs_left, appendFuncs_left]
      · change appendFuncs f₁ f₂ (Fin.natAdd k₁ b.castSucc) = appendFuncs f₁ _ (Fin.natAdd k₁ b)
        rw [appendFuncs_right, appendFuncs_right]
    have hdiag :
        diagPhaseUnitary (g (Fin.last (k₁ + k₂))) (hg (Fin.last (k₁ + k₂))) =
          diagPhaseUnitary (f₂ (Fin.last k₂)) (h₂ (Fin.last k₂)) := by
      congr 1
    rw [hsub, hdiag, forrelationUnitary_append f₁ h₁ (fun i => f₂ i.castSucc)
      (fun i => h₂ i.castSucc)]
    simp only [mul_assoc]

/-- The `forrelationUnitary` of `k` constant `+1` functions equals `H^{⊗ n}` when `k` is even and
`1` when `k` is odd. -/
theorem forrelationUnitary_const_ones (n : ℕ) :
    ∀ k : ℕ,
      forrelationUnitary (fun (_ : Fin k) (_ : Fin n → Bool) => (1 : ℝ))
          (fun _ => isSignValued_const_one) =
        if Even k then hadamardLayer n else 1
  | 0 => by simp [forrelationUnitary_zero]
  | k + 1 => by
    rw [forrelationUnitary_succ, diagPhaseUnitary_const_one, mul_one,
      forrelationUnitary_const_ones n k]
    by_cases hk : Even k
    · have hnot : ¬Even (k + 1) := by
        obtain ⟨m, rfl⟩ := hk
        rintro ⟨r, hr⟩; omega
      rw [ite_eq_left hk, ite_eq_right hnot, hadamardLayer_mul_self]
    · have hev : Even (k + 1) := by
        rw [Nat.not_even_iff_odd] at hk
        exact hk.add_odd odd_one
      rw [ite_eq_right hk, ite_eq_left hev, mul_one]

/-- Appending two constant `+1` functions leaves `forrelationUnitary` (and hence `Φ`) unchanged
(handles padding `k = 1` to `k = 3` in `main.tex:586`). -/
theorem forrelationUnitary_append_two_ones {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    forrelationUnitary (appendFuncs fs (fun (_ : Fin 2) (_ : Fin n → Bool) => (1 : ℝ)))
        (appendFuncs_isSignValued hfs (fun _ => isSignValued_const_one)) =
      forrelationUnitary fs hfs := by
  rw [forrelationUnitary_append fs hfs (fun (_ : Fin 2) (_ : Fin n → Bool) => (1 : ℝ))
    (fun _ => isSignValued_const_one), forrelationUnitary_const_ones n 2, ite_eq_left (by decide),
    hadamardLayer_mul_self, one_mul]

/-- Appending a single diagonal unitary `U_d` between two odd-length blocks multiplies
`U_F(g) * U_d * U_F(f)`. -/
theorem forrelationUnitary_append_diag_append {n k₁ k₂ : ℕ}
    (f₁ : Fin k₁ → (Fin n → Bool) → ℝ) (h₁ : ∀ i, IsSignValued (f₁ i))
    (d : (Fin n → Bool) → ℝ) (hd : IsSignValued d)
    (f₂ : Fin k₂ → (Fin n → Bool) → ℝ) (h₂ : ∀ i, IsSignValued (f₂ i)) :
    forrelationUnitary (appendFuncs (appendFuncs f₁ (fun _ : Fin 1 => d)) f₂)
        (appendFuncs_isSignValued (appendFuncs_isSignValued h₁ (fun _ => hd)) h₂) =
      forrelationUnitary f₂ h₂ * diagPhaseUnitary d hd * forrelationUnitary f₁ h₁ := by
  rw [forrelationUnitary_append (appendFuncs f₁ (fun _ : Fin 1 => d))
      (appendFuncs_isSignValued h₁ (fun _ => hd)) f₂ h₂,
    forrelationUnitary_append f₁ h₁ (fun _ : Fin 1 => d) (fun _ => hd)]
  have h1 :
      forrelationUnitary (fun _ : Fin 1 => d) (fun _ => hd) =
        hadamardLayer n * diagPhaseUnitary d hd * hadamardLayer n := by
    rw [forrelationUnitary_succ, forrelationUnitary_zero]
  rw [h1]
  calc
    forrelationUnitary f₂ h₂ * hadamardLayer n *
        (hadamardLayer n * diagPhaseUnitary d hd * hadamardLayer n * hadamardLayer n *
          forrelationUnitary f₁ h₁)
        = forrelationUnitary f₂ h₂ * (hadamardLayer n * hadamardLayer n) *
            diagPhaseUnitary d hd * (hadamardLayer n * hadamardLayer n) *
            forrelationUnitary f₁ h₁ := by simp only [mul_assoc]
    _ = forrelationUnitary f₂ h₂ * diagPhaseUnitary d hd * forrelationUnitary f₁ h₁ := by
          rw [hadamardLayer_mul_self, mul_one, mul_one]

end Papers.arxiv_2207_05865
