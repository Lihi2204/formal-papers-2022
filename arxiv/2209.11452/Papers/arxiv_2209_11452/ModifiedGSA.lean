module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhao Wang, Tianyuan Zheng, Lior Horesh,
   "From String Detection to Orthogonal Vector Problem", arXiv:2209.11452,
   https://arxiv.org/abs/2209.11452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11452.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthogonal Vector Problem under GSA, Modified GSA, and Main Theorem 1

This module formalizes Section 4.2.1 (`GSA`, `main.tex:216-321`) and Section 4.2.2 (`Modified GSA`,
`main.tex:323-375`) of Yunhao Wang, Tianyuan Zheng, and Lior Horesh, *From String Detection to
Orthogonal Vector Problem* (`arXiv:2209.11452`).

## Main results

* `cswap_matrix_apply`: exact matrix entries of the 3-qubit `c-SWAP` (Fredkin) gate (Eq. (7),
  `main.tex:218-230`).
* `swapTest_eval`, `swapTest_control_one_prob`, `swapTest_control_one_prob_orthogonal`, and
  `swapTest_control_one_prob_eq`: exact output state (Eq. (8), `main.tex:233-235`) and control-qubit
  measurement probability `(1 - |⟨ψ|φ⟩|²) / 2` (`main.tex:237`) of the SWAP test.
* `ovp2Stage2_eq` through `ovp2Stage5_eq` and `ovp2Stage5_measureProb`: exact step-by-step
  derivation of Equations (9)–(13) (`main.tex:256-288`) showing standard GSA leaves `|00⟩` and
  `|10⟩` tied at probability `1/2`.
* `unnormalized_amplification_unique`, `ufMatrix_not_unitary`, `normalized_amplification_unique`,
  `ufNormalizedMatrix_not_unitary`, `unnormalized_amplification_ketPlus_ne`, and
  `not_exists_unitary_ketPlus_to_ketOne`: impossibility of a single-qubit unitary gate mapping
  `|0⟩ ↦ |0⟩` and `|+⟩ ↦ |1⟩` (`main.tex:290-320`).
* `modifiedGSA_example_iter0` through `modifiedGSA_example_iter6` and
  `venturaMartinez_step_fixes_iter1`: the 6-iteration Modified GSA cycle (`main.tex:325-346`) and
  the Ventura–Martinez phase-flip invariance (`main.tex:348`).
* `modifiedGSA_marked_prob_eq_zero_or_two_div_pow` (**Theorem 1**, `main.tex:368-374`): for `n`
  qubits (`N = 2^n`), marked set `W ⊆ S` with `|W| = |S \ W| = N/4`, and uniform initial amplitude
  on `S`, every marked state `i ∈ W` has measurement probability `0` or `2/N` after any `T`
  iterations of Modified GSA (in particular for all `T ≥ 2`), with total marked probability
  `0` or `1/2` and period `6`.
* `modifiedGSA_theorem_nonvacuity`: unconditional non-degenerate joint-hypothesis witness for
  Theorem 1 on `n = 3` qubits (`N = 8`, `|W| = 2`, `|S| = 4`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11452

open Cslib.Quantum Matrix Finset
open scoped ComplexConjugate InnerProductSpace

/-! ### Section 4.2.1: `c-SWAP` gate (Eq. (7)) and SWAP test (Eq. (8)) -/

/-- Tensor product of three single-qubit states in `Qubits 3`. -/
noncomputable def tensor3 (a b c : Qubits 1) : Qubits 3 :=
  WithLp.toLp 2 (fun x : Fin 3 → Bool =>
    a.ofLp (fun _ => x 0) * b.ofLp (fun _ => x 1) * c.ofLp (fun _ => x 2))

/-- Coordinate evaluation of `tensor3 a b c`. -/
theorem tensor3_apply (a b c : Qubits 1) (x : Fin 3 → Bool) :
    (tensor3 a b c).ofLp x =
      a.ofLp (fun _ => x 0) * b.ofLp (fun _ => x 1) * c.ofLp (fun _ => x 2) := by
  rfl

/-- The 3-qubit SWAP test circuit `(H ⊗ I ⊗ I) ∘ c-SWAP ∘ (H ⊗ I ⊗ I)` (`main.tex:232-238`). -/
noncomputable def swapTestCircuit : Circuit 3 :=
  [placedHadamard 0, ⟨3, cswap, Function.Embedding.refl _⟩, placedHadamard 0]

private lemma inv_sqrt2_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Exact action of the placed 3-qubit `c-SWAP` gate on an arbitrary 3-qubit state. -/
theorem eval_cswap_apply (ψ : Qubits 3) (y : Fin 3 → Bool) :
    ((PlacedGate.mk 3 cswap (Function.Embedding.refl _)).eval ψ).ofLp y =
      ψ.ofLp (cswapPerm y) := by
  apply PlacedGate.eval_apply_of_involutive _ cswapPerm_involutive
  intro x
  ext z
  rw [PlacedGate.eval_ket_apply, ket_apply]
  change (place (Function.Embedding.refl (Fin 3)) cswap : Matrix _ _ ℂ) z x = _
  rw [place_apply]
  have hoff : ∀ j : Fin 3, (¬∃ i : Fin 3, Function.Embedding.refl (Fin 3) i = j) → z j = x j := by
    intro j hj
    exact absurd ⟨j, rfl⟩ hj
  simp only [eq_true hoff, ↓reduceIte, cswap_matrix_apply]
  rfl

/-- Verification of Equation (8) (`main.tex:233-235`):
applying the SWAP test circuit to `|0⟩|φ⟩|ψ⟩` produces
`(1/2)|0⟩(|φ⟩|ψ⟩ + |ψ⟩|φ⟩) + (1/2)|1⟩(|φ⟩|ψ⟩ - |ψ⟩|φ⟩)`. -/
theorem swapTest_eval (φ ψ : Qubits 1) :
    swapTestCircuit.eval (tensor3 (ket (fun _ => false)) φ ψ) =
      (1 / 2 : ℂ) •
        (tensor3 (ket (fun _ => false)) φ ψ + tensor3 (ket (fun _ => false)) ψ φ) +
      (1 / 2 : ℂ) •
        (tensor3 (ket (fun _ => true)) φ ψ - tensor3 (ket (fun _ => true)) ψ φ) := by
  ext y
  simp only [swapTestCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_placedHadamard_apply,
    eval_cswap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tensor3_apply,
    ket_apply]
  have hft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := hft.symm
  have hupd0 : cswapPerm (Function.update y 0 false) = Function.update y 0 false :=
    cswapPerm_of_false (Function.update_self 0 false y)
  have hupd1 : cswapPerm (Function.update y 0 true) = ![true, y 2, y 1] := by
    rw [cswapPerm_of_true (Function.update_self 0 true y)]
    funext i
    fin_cases i <;> simp
  rw [hupd0, hupd1]
  have h10 : Function.update (Function.update y 0 false) 0 false = Function.update y 0 false := by
    funext i; fin_cases i <;> simp
  have h11 : Function.update (Function.update y 0 false) 0 true = Function.update y 0 true := by
    funext i; fin_cases i <;> simp
  have h20 : Function.update (![true, y 2, y 1] : Fin 3 → Bool) 0 false = ![false, y 2, y 1] := by
    funext i; fin_cases i <;> simp
  have h21 : Function.update (![true, y 2, y 1] : Fin 3 → Bool) 0 true = ![true, y 2, y 1] := by
    funext i; fin_cases i <;> simp
  rw [h10, h11, h20, h21]
  cases hy0 : y 0
  · simp only [hft, htf, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul]
    rw [← inv_sqrt2_mul_self]
    ring
  · simp only [htf, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero]
    rw [← inv_sqrt2_mul_self]
    ring

/-- Exact control-qubit measurement probability of the SWAP test (`main.tex:237`):
for any two unit qubit states `φ, ψ : Qubits 1`, the probability of measuring the control qubit
as `|1⟩` equals `(1 - ‖⟪ψ, φ⟫_ℂ‖²) / 2`. -/
theorem swapTest_control_one_prob {φ ψ : Qubits 1} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    measureProb (swapTestCircuit.eval (tensor3 (ket (fun _ => false)) φ ψ))
        (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = true) =
      (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) / 2 := by
  let a0 : ℂ := φ.ofLp (fun _ => false)
  let a1 : ℂ := φ.ofLp (fun _ => true)
  let b0 : ℂ := ψ.ofLp (fun _ => false)
  let b1 : ℂ := ψ.ofLp (fun _ => true)
  have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; funext i; fin_cases i; exact hx
    · right; funext i; fin_cases i; exact hx
  have hne1 : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  have hφ_sq : ‖a0‖ ^ 2 + ‖a1‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq φ
    rw [hφ, one_pow, huniv1, Finset.sum_pair hne1] at this
    exact this.symm
  have hψ_sq : ‖b0‖ ^ 2 + ‖b1‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, huniv1, Finset.sum_pair hne1] at this
    exact this.symm
  have hinner : ⟪ψ, φ⟫_ℂ = conj b0 * a0 + conj b1 * a1 := by
    rw [PiLp.inner_apply, huniv1, Finset.sum_pair hne1]
    simp [a0, a1, b0, b1, mul_comm]
  have hfilt3 :
      (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = true) =
        {![true, false, false], ![true, false, true], ![true, true, false],
          ![true, true, true]} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx0
      cases hx1 : x 1 <;> cases hx2 : x 2
      · left; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
    · rintro (rfl | rfl | rfl | rfl) <;> rfl
  have hval : ∀ b c : Bool,
      (swapTestCircuit.eval (tensor3 (ket (fun _ => false)) φ ψ)).ofLp ![true, b, c] =
        (1 / 2 : ℂ) * (φ.ofLp (fun _ => b) * ψ.ofLp (fun _ => c) -
          ψ.ofLp (fun _ => b) * φ.ofLp (fun _ => c)) := by
    intro b c
    rw [swapTest_eval]
    simp [tensor3_apply, ket_apply, hne1.symm]
  have hlagrange :
      ‖a0 * b1 - b0 * a1‖ ^ 2 + ‖conj b0 * a0 + conj b1 * a1‖ ^ 2 =
        (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (‖b0‖ ^ 2 + ‖b1‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [measureProb, hfilt3]
  have hd1 : (![true, false, false] : Fin 3 → Bool) ∉
      ({![true, false, true], ![true, true, false], ![true, true, true]} : Finset _) := by decide
  have hd2 : (![true, false, true] : Fin 3 → Bool) ∉
      ({![true, true, false], ![true, true, true]} : Finset _) := by decide
  have hd3 : (![true, true, false] : Fin 3 → Bool) ∉
      ({![true, true, true]} : Finset _) := by decide
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton,
    hval false false, hval false true, hval true false, hval true true]
  have hzero1 : (1 / 2 : ℂ) * (a0 * b0 - b0 * a0) = 0 := by ring
  have hzero2 : (1 / 2 : ℂ) * (a1 * b1 - b1 * a1) = 0 := by ring
  have hneg : a1 * b0 - b1 * a0 = -(a0 * b1 - b0 * a1) := by ring
  change ‖(1 / 2 : ℂ) * (a0 * b0 - b0 * a0)‖ ^ 2 +
      (‖(1 / 2 : ℂ) * (a0 * b1 - b0 * a1)‖ ^ 2 +
        (‖(1 / 2 : ℂ) * (a1 * b0 - b1 * a0)‖ ^ 2 +
          ‖(1 / 2 : ℂ) * (a1 * b1 - b1 * a1)‖ ^ 2)) =
    (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) / 2
  rw [hzero1, hzero2, hneg, mul_neg, norm_neg, norm_zero, zero_pow (by norm_num), zero_add,
    add_zero, norm_mul, mul_pow, hinner]
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [hhalf, hφ_sq, hψ_sq] at *
  linarith

/-- For orthogonal unit states `⟨ψ|φ⟩ = 0`, the SWAP test measures control `|1⟩` with
probability `1/2` (`main.tex:237`). -/
theorem swapTest_control_one_prob_orthogonal {φ ψ : Qubits 1} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (horth : ⟪ψ, φ⟫_ℂ = 0) :
    measureProb (swapTestCircuit.eval (tensor3 (ket (fun _ => false)) φ ψ))
      (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = true) = 1 / 2 := by
  rw [swapTest_control_one_prob hφ hψ, horth]
  norm_num

/-- For identical unit states `ψ = φ`, the SWAP test measures control `|1⟩` with
probability `0` (`main.tex:237`). -/
theorem swapTest_control_one_prob_eq {φ : Qubits 1} (hφ : ‖φ‖ = 1) :
    measureProb (swapTestCircuit.eval (tensor3 (ket (fun _ => false)) φ φ))
      (Finset.univ.filter fun x : Fin 3 → Bool => x 0 = true) = 0 := by
  rw [swapTest_control_one_prob hφ hφ, inner_self_eq_norm_sq_to_K, hφ]
  norm_num

/-! ### Section 4.2.1: 2-qubit OVP under GSA Failure Analysis (Eqs. (9)–(13)) -/

/-- Helper constructing a 2-bit string `Fin 2 → Bool`. -/
def bit2 (b0 b1 : Bool) : Fin 2 → Bool :=
  ![b0, b1]

/-- The 2-qubit oracle flipping the phase of every state except `|00⟩` (`main.tex:265`). -/
noncomputable def ovp2Oracle : PlacedGate 2 :=
  placedPhaseOracle (fun x => x 0 || x 1)

/-- The 2-qubit reflection circuit `CZ · Z^{\otimes 2}` flipping every state except `|00⟩`
(`main.tex:275`). -/
noncomputable def ovp2CZandZ : Circuit 2 :=
  [placedPauliZ 0, placedPauliZ 1, placedCtrlZ 0 1 (by decide)]

/-- Step 1 (Eq. (9), `main.tex:262`): initial 2-qubit measuring state `(1/√2)(|00⟩ + |10⟩)`. -/
noncomputable def ovp2Stage1 : Qubits 2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (bit2 false false) + ket (bit2 true false))

/-- Step 2 (Eq. (10), `main.tex:267`): state after the 2-qubit oracle. -/
noncomputable def ovp2Stage2 : Qubits 2 :=
  ovp2Oracle.eval ovp2Stage1

/-- Step 3 (Eq. (11), `main.tex:272`): state after `H^{\otimes 2}`. -/
noncomputable def ovp2Stage3 : Qubits 2 :=
  (hadamardAll 2).eval ovp2Stage2

/-- Step 4 (Eq. (12), `main.tex:277`): state after `CZ · Z^{\otimes 2}`. -/
noncomputable def ovp2Stage4 : Qubits 2 :=
  ovp2CZandZ.eval ovp2Stage3

/-- Step 5 (Eq. (13), `main.tex:282`): final state after the second `H^{\otimes 2}`. -/
noncomputable def ovp2Stage5 : Qubits 2 :=
  (hadamardAll 2).eval ovp2Stage4

/-- Verification of Equation (10) (`main.tex:267`): `ovp2Stage2 = (1/√2)(|00⟩ - |10⟩)`. -/
theorem ovp2Stage2_eq :
    ovp2Stage2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (bit2 false false) - ket (bit2 true false)) := by
  ext y
  rw [ovp2Stage2, ovp2Oracle, eval_placedPhaseOracle_apply, ovp2Stage1]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, ket_apply]
  have hy_eq : y = bit2 (y 0) (y 1) := by funext i; fin_cases i <;> rfl
  rw [hy_eq]
  generalize y 0 = b0, y 1 = b1
  have hbit : ∀ c0 c1 d0 d1, bit2 c0 c1 = bit2 d0 d1 ↔ c0 = d0 ∧ c1 = d1 := by
    intro c0 c1 d0 d1
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  cases b0 <;> cases b1 <;> simp [bit2]

/-- Verification of Equation (11) (`main.tex:272`): `ovp2Stage3 = (1/√2)(|10⟩ + |11⟩)`. -/
theorem ovp2Stage3_eq :
    ovp2Stage3 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (bit2 true false) + ket (bit2 true true)) := by
  ext y
  rw [ovp2Stage3, ovp2Stage2_eq, eval_hadamardAll_apply]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, inv_sqrt2_mul_self]
  rw [hsq]
  have huniv2 :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {bit2 false false, bit2 false true, bit2 true false, bit2 true true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · left; funext i; fin_cases i <;> assumption
    · right; left; funext i; fin_cases i <;> assumption
    · right; right; left; funext i; fin_cases i <;> assumption
    · right; right; right; funext i; fin_cases i <;> assumption
  have hd1 : bit2 false false ∉
      ({bit2 false true, bit2 true false, bit2 true true} : Finset _) := by
    decide
  have hd2 : bit2 false true ∉ ({bit2 true false, bit2 true true} : Finset _) := by decide
  have hd3 : bit2 true false ∉ ({bit2 true true} : Finset _) := by decide
  rw [huniv2, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
    Finset.sum_singleton]
  have hy_eq : y = bit2 (y 0) (y 1) := by funext i; fin_cases i <;> rfl
  rw [hy_eq]
  generalize y 0 = b0, y 1 = b1
  have hbd : ∀ c0 c1 d0 d1,
      binDot (bit2 c0 c1) (bit2 d0 d1) =
        (if c0 && d0 then 1 else 0) + (if c1 && d1 then 1 else 0) := by
    intro c0 c1 d0 d1
    rw [binDot_eq_sum, Fin.sum_univ_two]
    rfl
  have hbit : ∀ c0 c1 d0 d1, bit2 c0 c1 = bit2 d0 d1 ↔ c0 = d0 ∧ c1 = d1 := by
    intro c0 c1 d0 d1
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, ket_apply, hbd]
  cases b0 <;> cases b1 <;> simp [hbit] <;> ring

/-- Verification of Equation (12) (`main.tex:277`): `ovp2Stage4 = (1/√2)(-|10⟩ - |11⟩)`. -/
theorem ovp2Stage4_eq :
    ovp2Stage4 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-ket (bit2 true false) - ket (bit2 true true)) := by
  ext y
  rw [ovp2Stage4, ovp2CZandZ, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
    Circuit.eval_nil, eval_placedCtrlZ_apply, eval_placedPauliZ_apply, eval_placedPauliZ_apply,
    ovp2Stage3_eq]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
    ket_apply]
  have hy_eq : y = bit2 (y 0) (y 1) := by funext i; fin_cases i <;> rfl
  rw [hy_eq]
  generalize y 0 = b0, y 1 = b1
  have hbit : ∀ c0 c1 d0 d1, bit2 c0 c1 = bit2 d0 d1 ↔ c0 = d0 ∧ c1 = d1 := by
    intro c0 c1 d0 d1
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  cases b0 <;> cases b1 <;> simp [bit2]

/-- Verification of Equation (13) (`main.tex:282`): `ovp2Stage5 = (1/√2)(-|00⟩ + |10⟩)`. -/
theorem ovp2Stage5_eq :
    ovp2Stage5 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-ket (bit2 false false) + ket (bit2 true false)) := by
  have hneg : ovp2Stage4 = -ovp2Stage3 := by
    rw [ovp2Stage4_eq, ovp2Stage3_eq]
    ext y
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [ovp2Stage5, hneg, map_neg, ovp2Stage3, eval_hadamardAll_self, ovp2Stage2_eq]
  ext y
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- The 2-qubit diffuser `H^{\otimes 2} (CZ · Z^{\otimes 2}) H^{\otimes 2}` equals `2|s⟩⟨s| - I`
exactly (with no global `-1` phase). -/
theorem ovp2Diffuser_eq_groverDiffuserOp (ψ : Qubits 2) :
    (hadamardAll 2 ++ ovp2CZandZ ++ hadamardAll 2).eval ψ = groverDiffuserOp 2 ψ := by
  have hczz : ∀ φ : Qubits 2,
      ovp2CZandZ.eval φ = -((notAll 2 ++ [placedMultiCtrlZ 2] ++ notAll 2).eval φ) := by
    intro φ
    ext y
    simp only [ovp2CZandZ, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_placedCtrlZ_apply, eval_placedPauliZ_apply, eval_notAll_apply,
      eval_placedMultiCtrlZ_apply, PiLp.neg_apply]
    rw [onesComplement_involutive]
    have hcomp : (∀ i : Fin 2, onesComplement y i = true) ↔ y 0 = false ∧ y 1 = false := by
      simp [Fin.forall_fin_two, onesComplement_apply]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hcomp, hy0, hy1]
  have h1 :
      (hadamardAll 2 ++ ovp2CZandZ ++ hadamardAll 2).eval ψ =
        -((groverDiffuserCircuit 2).eval ψ) := by
    rw [eval_groverDiffuserCircuit_stages, Circuit.eval_append, Circuit.eval_append, hczz,
      map_neg]
    simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [h1, eval_groverDiffuserCircuit, neg_neg]

/-- After one standard GSA iteration on `(1/√2)(|00⟩ + |10⟩)`, `|00⟩` and `|10⟩` still have equal
measurement probability `1/2`, so `|10⟩` is not amplified (`main.tex:288`). -/
theorem ovp2Stage5_measureProb :
    measureProb ovp2Stage5 {bit2 false false} = 1 / 2 ∧
      measureProb ovp2Stage5 {bit2 true false} = 1 / 2 ∧
      ¬ IsStrictTopMeasurement ovp2Stage5 (bit2 true false) := by
  have hne : bit2 false false ≠ bit2 true false := by
    intro h; have := congrFun h 0; simp [bit2] at this
  have hp00 : measureProb ovp2Stage5 {bit2 false false} = 1 / 2 := by
    rw [measureProb, Finset.sum_singleton, ovp2Stage5_eq]
    simp [ket_apply, hne]
  have hp10 : measureProb ovp2Stage5 {bit2 true false} = 1 / 2 := by
    rw [measureProb, Finset.sum_singleton, ovp2Stage5_eq]
    simp [ket_apply, hne.symm]
  refine ⟨hp00, hp10, ?_⟩
  rw [isStrictTopMeasurement_iff]
  intro hstrict
  have hlt := hstrict (bit2 false false) hne
  linarith

/-! ### Section 4.2.1: Non-Unitarity of Single-Qubit Amplification `U_f` (`main.tex:290-320`) -/

/-- The matrix `[[1, -1], [0, 1]]` obtained in `main.tex:317-320` from the unnormalized system
`U_f (1, 1)^T = (0, 1)^T` and `U_f (1, 0)^T = (1, 0)^T`. -/
def ufMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, -1], ![0, 1]]

/-- The matrix `[[1, -1], [0, √2]]` obtained from the normalized system `U_f |+⟩ = |1⟩` and
`U_f |0⟩ = |0⟩`. -/
noncomputable def ufNormalizedMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, -1], ![0, (Real.sqrt 2 : ℂ)]]

/-- Unique solution to the unnormalized display system in `main.tex:294-320`. -/
theorem unnormalized_amplification_unique (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M *ᵥ ![1, 1] = ![0, 1] ∧ M *ᵥ ![1, 0] = ![1, 0]) ↔ M = ufMatrix := by
  constructor
  · rintro ⟨h1, h0⟩
    have h00 : M 0 0 = 1 := by
      have := congrFun h0 0
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h10 : M 1 0 = 0 := by
      have := congrFun h0 1
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h01 : M 0 1 = -1 := by
      have := congrFun h1 0
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, h00] at this
      linear_combination this
    have h11 : M 1 1 = 1 := by
      have := congrFun h1 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, h10, zero_add] at this
      exact this
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ufMatrix, h00, h01, h10, h11]
  · rintro rfl
    constructor <;> (ext i; fin_cases i <;> simp [ufMatrix, mulVec, dotProduct, Fin.sum_univ_two])

/-- The matrix `[[1, -1], [0, 1]]` is not unitary (`main.tex:317-320`). -/
theorem ufMatrix_not_unitary : ufMatrix ∉ unitaryGroup (Fin 2) ℂ := by
  intro hu
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hu
  have h00 : (ufMatrix * ufMatrixᴴ) 0 0 = 1 := congrFun (congrFun hu 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply] at h00
  simp [ufMatrix] at h00

/-- Formalization Note witness (`main.tex:293-320`): with the normalized state
`|+⟩ = (1/√2)(1, 1)^T`, the matrix `ufMatrix = [[1, -1], [0, 1]]` produces `(1/√2)|1⟩` rather
than `|1⟩`. -/
theorem unnormalized_amplification_ketPlus_ne :
    ufMatrix *ᵥ ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] ≠ ![0, 1] := by
  intro h
  have h1 := congrFun h 1
  simp only [ufMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h1
  have hre : Real.sqrt 2 / 2 = 1 := by
    have := congrArg Complex.re h1
    simpa using this
  have hsq : Real.sqrt 2 = 2 := by linarith
  have h2 : (Real.sqrt 2) ^ 2 = 2 ^ 2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  norm_num at h2

/-- Unique solution to the normalized system `U_f |+⟩ = |1⟩` and `U_f |0⟩ = |0⟩`. -/
theorem normalized_amplification_unique (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M *ᵥ ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] = ![0, 1] ∧
      M *ᵥ ![1, 0] = ![1, 0]) ↔ M = ufNormalizedMatrix := by
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hinv_mul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hsqrt_ne]
  constructor
  · rintro ⟨h1, h0⟩
    have h00 : M 0 0 = 1 := by
      have := congrFun h0 0
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h10 : M 1 0 = 0 := by
      have := congrFun h0 1
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h01 : M 0 1 = -1 := by
      have := congrFun h1 0
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        h00, one_mul] at this
      have hmul := congrArg (· * (Real.sqrt 2 : ℂ)) this
      simp only [add_mul, mul_assoc, hinv_mul, mul_one, zero_mul] at hmul
      linear_combination hmul
    have h11 : M 1 1 = (Real.sqrt 2 : ℂ) := by
      have := congrFun h1 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        h10, zero_mul, zero_add] at this
      have hmul := congrArg (· * (Real.sqrt 2 : ℂ)) this
      simp only [mul_assoc, hinv_mul, mul_one, one_mul] at hmul
      exact hmul
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ufNormalizedMatrix, h00, h01, h10, h11]
  · rintro rfl
    constructor
    · ext i
      fin_cases i <;> simp [ufNormalizedMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i <;> simp [ufNormalizedMatrix, mulVec, dotProduct, Fin.sum_univ_two]

/-- The normalized solution `[[1, -1], [0, √2]]` is also not unitary. -/
theorem ufNormalizedMatrix_not_unitary : ufNormalizedMatrix ∉ unitaryGroup (Fin 2) ℂ := by
  intro hu
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hu
  have h00 : (ufNormalizedMatrix * ufNormalizedMatrixᴴ) 0 0 = 1 := congrFun (congrFun hu 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply] at h00
  simp [ufNormalizedMatrix] at h00

/-- General impossibility (`main.tex:290-320`): no 2×2 unitary matrix `U` can map `|0⟩ ↦ c₀|0⟩`
and `|+⟩ ↦ c₁|1⟩` (for any complex phases `c₀, c₁`), since unitary matrices preserve inner products
while `⟨0|+⟩ = 1/√2 ≠ 0 = ⟨0|1⟩`. -/
theorem not_exists_unitary_ketPlus_to_ketOne (c0 c1 : ℂ) :
    ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U ∈ unitaryGroup (Fin 2) ℂ ∧
      U *ᵥ ![1, 0] = c0 • ![1, 0] ∧
      U *ᵥ ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] = c1 • ![0, 1] := by
  rintro ⟨U, hU, h0, hplus⟩
  have hU_mul : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  let v0 : Fin 2 → ℂ := ![1, 0]
  let vp : Fin 2 → ℂ := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
  have hinner_eq : star (U *ᵥ v0) ⬝ᵥ (U *ᵥ vp) = star v0 ⬝ᵥ vp := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU_mul, vecMul_one]
  have hlhs : star (U *ᵥ v0) ⬝ᵥ (U *ᵥ vp) = 0 := by
    rw [h0, hplus]
    simp [dotProduct, Fin.sum_univ_two]
  have hrhs : star v0 ⬝ᵥ vp = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [v0, vp, dotProduct, Fin.sum_univ_two]
  rw [hlhs, hrhs] at hinner_eq
  have hre : (0 : ℝ) = Real.sqrt 2 / 2 := by
    have := congrArg Complex.re hinner_eq
    simpa using this
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-! ### Section 4.2.2: Symmetric Subspace Evolution and Main Theorem 1 (`main.tex:323-375`) -/

/-- The 3-region symmetric state on `n` qubits assigning amplitude `α` to marked states `x ∈ W`,
`β` to nonzero unmarked states `x ∈ S \ W`, and `γ` to zero-initialized states `x ∉ S`. -/
noncomputable def modifiedGSASymState {n : ℕ} (W S : Finset (Fin n → Bool)) (α β γ : ℂ) :
    Qubits n :=
  WithLp.toLp 2 (fun x => if x ∈ W then α else if x ∈ S then β else γ)

/-- Coordinate evaluation of `modifiedGSASymState`. -/
theorem modifiedGSASymState_apply {n : ℕ} (W S : Finset (Fin n → Bool)) (α β γ : ℂ)
    (x : Fin n → Bool) :
    (modifiedGSASymState W S α β γ).ofLp x =
      if x ∈ W then α else if x ∈ S then β else γ := by
  rfl

private lemma card_S_of_quarter_split {n : ℕ} {W S : Finset (Fin n → Bool)}
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n) :
    2 * S.card = 2 ^ n := by
  have hdisj : Disjoint W (S \ W) := disjoint_sdiff_self_right
  have hunion : W ∪ (S \ W) = S := Finset.union_sdiff_of_subset hWS
  have hadd : W.card + (S \ W).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private lemma init_eq_modifiedGSASymState {n : ℕ} {W S : Finset (Fin n → Bool)}
    {ψ₀ : Qubits n} {c : ℂ} (hWS : W ⊆ S) (hinit : ∀ x, ψ₀.ofLp x = if x ∈ S then c else 0) :
    ψ₀ = modifiedGSASymState W S c c 0 := by
  ext x
  rw [hinit x, modifiedGSASymState_apply]
  by_cases hxW : x ∈ W
  · simp [hxW, hWS hxW]
  · simp [hxW]

private lemma init_amp_norm_sq_of_quarter_split {n : ℕ} {W S : Finset (Fin n → Bool)}
    {ψ₀ : Qubits n} {c : ℂ}
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n)
    (hnorm : ‖ψ₀‖ = 1) (hinit : ∀ x, ψ₀.ofLp x = if x ∈ S then c else 0) :
    ‖c‖ ^ 2 = 2 / (2 ^ n : ℝ) := by
  have hS_card : 2 * S.card = 2 ^ n := card_S_of_quarter_split hWS hW hSW
  have h1 := EuclideanSpace.norm_sq_eq ψ₀
  rw [hnorm, one_pow] at h1
  have hsum : ∑ x : Fin n → Bool, ‖ψ₀.ofLp x‖ ^ 2 = (S.card : ℝ) * ‖c‖ ^ 2 := by
    calc
      ∑ x : Fin n → Bool, ‖ψ₀.ofLp x‖ ^ 2
        = ∑ x : Fin n → Bool, if x ∈ S then ‖c‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [hinit x]
            by_cases hx : x ∈ S <;> simp [hx]
      _ = ∑ _x ∈ S, ‖c‖ ^ 2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (S.card : ℝ) * ‖c‖ ^ 2 := by simp
  rw [hsum] at h1
  have hS_real : (2 : ℝ) * (S.card : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hS_card
  have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  field_simp [hpow_ne]
  nlinarith

/-- Exact transition of a symmetric 3-region state under one Modified GSA step when
`W ⊆ S` and `|W| = |S \ W| = 2^n / 4` (`main.tex:368-374`). -/
theorem modifiedGSAStep_symState {n : ℕ} {W S : Finset (Fin n → Bool)}
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n) (α β γ : ℂ) :
    modifiedGSAStep W (modifiedGSASymState W S α β γ) =
      modifiedGSASymState W S
        ((1 / 2 : ℂ) * α + (1 / 2 : ℂ) * β + γ)
        (-(1 / 2 : ℂ) * α - (1 / 2 : ℂ) * β + γ)
        (-(1 / 2 : ℂ) * α + (1 / 2 : ℂ) * β) := by
  have hS_card : 2 * S.card = 2 ^ n := card_S_of_quarter_split hWS hW hSW
  have hSc_card : 2 * Sᶜ.card = 2 ^ n := by
    have hadd : Sᶜ.card + S.card = 2 ^ n := by
      rw [Finset.card_compl_add_card]
      simp [Fintype.card_pi, Fintype.card_bool]
    omega
  have hWc_part : Wᶜ = (S \ W) ∪ Sᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxS : x ∈ S
    · simp only [hxS, true_and, not_true_eq_false, or_false]
    · simp only [hxS, false_and, not_false_eq_true, or_true, iff_true]
      intro hxW
      exact absurd (hWS hxW) hxS
  have hWc_disj : Disjoint (S \ W) Sᶜ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_compl.mp hx2) (Finset.mem_sdiff.mp hx1).1
  have hsumW : ∑ i ∈ W, (modifiedGSASymState W S α β γ).ofLp i = (W.card : ℂ) * α := by
    calc
      ∑ i ∈ W, (modifiedGSASymState W S α β γ).ofLp i = ∑ _i ∈ W, α := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [modifiedGSASymState_apply, hi]
      _ = (W.card : ℂ) * α := by simp
  have hsumSW : ∑ j ∈ S \ W, (modifiedGSASymState W S α β γ).ofLp j = ((S \ W).card : ℂ) * β := by
    calc
      ∑ j ∈ S \ W, (modifiedGSASymState W S α β γ).ofLp j = ∑ _j ∈ S \ W, β := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_sdiff.mp hj
        simp [modifiedGSASymState_apply, hj'.1, hj'.2]
      _ = ((S \ W).card : ℂ) * β := by simp
  have hsumSc : ∑ j ∈ Sᶜ, (modifiedGSASymState W S α β γ).ofLp j = (Sᶜ.card : ℂ) * γ := by
    calc
      ∑ j ∈ Sᶜ, (modifiedGSASymState W S α β γ).ofLp j = ∑ _j ∈ Sᶜ, γ := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjS : j ∉ S := Finset.mem_compl.mp hj
        have hjW : j ∉ W := fun h => hjS (hWS h)
        simp [modifiedGSASymState_apply, hjS, hjW]
      _ = (Sᶜ.card : ℂ) * γ := by simp
  have hsumWc :
      ∑ j ∈ Wᶜ, (modifiedGSASymState W S α β γ).ofLp j =
        ((S \ W).card : ℂ) * β + (Sᶜ.card : ℂ) * γ := by
    rw [hWc_part, Finset.sum_union hWc_disj, hsumSW, hsumSc]
  have hW_c : (W.card : ℂ) = (2 ^ n : ℂ) / 4 := by
    have h : (4 : ℂ) * (W.card : ℂ) = (2 ^ n : ℂ) := by exact_mod_cast hW
    linear_combination h / 4
  have hSW_c : ((S \ W).card : ℂ) = (2 ^ n : ℂ) / 4 := by
    have h : (4 : ℂ) * ((S \ W).card : ℂ) = (2 ^ n : ℂ) := by exact_mod_cast hSW
    linear_combination h / 4
  have hSc_c : (Sᶜ.card : ℂ) = (2 ^ n : ℂ) / 2 := by
    have h : (2 : ℂ) * (Sᶜ.card : ℂ) = (2 ^ n : ℂ) := by exact_mod_cast hSc_card
    linear_combination h / 2
  have hpow_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hmean :
      (2 / (2 ^ n : ℂ)) *
          ((∑ j ∈ Wᶜ, (modifiedGSASymState W S α β γ).ofLp j) -
            (∑ i ∈ W, (modifiedGSASymState W S α β γ).ofLp i)) =
        (1 / 2 : ℂ) * β + γ - (1 / 2 : ℂ) * α := by
    rw [hsumWc, hsumW, hW_c, hSW_c, hSc_c]
    field_simp [hpow_ne]
    ring
  ext x
  by_cases hxW : x ∈ W
  · rw [modifiedGSAStep_apply_mem hxW, hmean, modifiedGSASymState_apply, modifiedGSASymState_apply]
    simp only [hxW, ↓reduceIte]
    ring
  · rw [modifiedGSAStep_apply_notMem hxW, hmean, modifiedGSASymState_apply,
      modifiedGSASymState_apply]
    by_cases hxS : x ∈ S
    · simp only [hxW, hxS, ↓reduceIte]
      ring
    · simp only [hxW, hxS, ↓reduceIte]
      ring

/-- Exact period-6 closed form of Modified GSA starting from `modifiedGSASymState W S c c 0`
under the hypotheses of Theorem 1 (`main.tex:368-374`). -/
theorem modifiedGSA_symState_mod6 {n : ℕ} {W S : Finset (Fin n → Bool)}
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n) (c : ℂ) (t : ℕ) :
    modifiedGSA W (modifiedGSASymState W S c c 0) t =
      match t % 6 with
      | 0 => modifiedGSASymState W S c c 0
      | 1 => modifiedGSASymState W S c (-c) 0
      | 2 => modifiedGSASymState W S 0 0 (-c)
      | 3 => modifiedGSASymState W S (-c) (-c) 0
      | 4 => modifiedGSASymState W S (-c) c 0
      | _ => modifiedGSASymState W S 0 0 c := by
  induction t with
  | zero =>
    simp [modifiedGSA_zero]
  | succ t ih =>
    rw [modifiedGSA_succ, ih]
    have hmod : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h
    · have h1 : (t + 1) % 6 = 1 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)
    · have h1 : (t + 1) % 6 = 2 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)
    · have h1 : (t + 1) % 6 = 3 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)
    · have h1 : (t + 1) % 6 = 4 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)
    · have h1 : (t + 1) % 6 = 5 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)
    · have h1 : (t + 1) % 6 = 0 := by omega
      rw [h, h1]
      exact (modifiedGSAStep_symState hWS hW hSW _ _ _).trans (by congr 1 <;> ring)

/-- Period-6 recurrence of Modified GSA under the hypotheses of Theorem 1. -/
theorem modifiedGSA_symState_periodic6 {n : ℕ} {W S : Finset (Fin n → Bool)}
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n) (c : ℂ) (t : ℕ) :
    modifiedGSA W (modifiedGSASymState W S c c 0) (t + 6) =
      modifiedGSA W (modifiedGSASymState W S c c 0) t := by
  rw [modifiedGSA_symState_mod6 hWS hW hSW, modifiedGSA_symState_mod6 hWS hW hSW]
  simp

/-- **Main Theorem 1 (`main.tex:368-374`)**:
For `n` qubits (`N = 2^n`), let `W` be the set of marked states and `S` be the set of states with
nonzero initial amplitude such that `W ⊆ S` and `|W| = |S \ W| = N / 4`. If the initial unit state
`ψ₀` assigns the same amplitude `c` to every state in `S` (and `0` outside `S`), then for every
number of iterations `T` (in particular every `T ≥ 2`) and every marked state `i ∈ W`, the
probability of measuring `|i⟩` under Modified GSA (`modified_gsa`) is either `0` or `2 / N`. -/
theorem modifiedGSA_marked_prob_eq_zero_or_two_div_pow {n : ℕ}
    (W S : Finset (Fin n → Bool)) (ψ₀ : Qubits n) (c : ℂ)
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n)
    (hnorm : ‖ψ₀‖ = 1) (hinit : ∀ x, ψ₀.ofLp x = if x ∈ S then c else 0)
    (T : ℕ) (i : Fin n → Bool) (hi : i ∈ W) :
    measureProb (modifiedGSA W ψ₀ T) {i} = 0 ∨
      measureProb (modifiedGSA W ψ₀ T) {i} = 2 / (2 ^ n : ℝ) := by
  have hψ₀ : ψ₀ = modifiedGSASymState W S c c 0 := init_eq_modifiedGSASymState hWS hinit
  have hc_sq : ‖c‖ ^ 2 = 2 / (2 ^ n : ℝ) :=
    init_amp_norm_sq_of_quarter_split hWS hW hSW hnorm hinit
  rw [hψ₀, modifiedGSA_symState_mod6 hWS hW hSW c T, measureProb, Finset.sum_singleton]
  have hmod : T % 6 = 0 ∨ T % 6 = 1 ∨ T % 6 = 2 ∨ T % 6 = 3 ∨ T % 6 = 4 ∨ T % 6 = 5 := by
    omega
  rcases hmod with h | h | h | h | h | h
  · rw [h]; right; simp [modifiedGSASymState_apply, hi, hc_sq]
  · rw [h]; right; simp [modifiedGSASymState_apply, hi, hc_sq]
  · rw [h]; left; simp [modifiedGSASymState_apply, hi]
  · rw [h]; right; simp [modifiedGSASymState_apply, hi, hc_sq]
  · rw [h]; right; simp [modifiedGSASymState_apply, hi, hc_sq]
  · rw [h]; left; simp [modifiedGSASymState_apply, hi]

/-- Corollary of Theorem 1 (`main.tex:373`): the total probability of measuring any marked state in
`W` is either `0` or `1/2` at every iteration `T`. -/
theorem modifiedGSA_total_marked_prob_eq_zero_or_half {n : ℕ}
    (W S : Finset (Fin n → Bool)) (ψ₀ : Qubits n) (c : ℂ)
    (hWS : W ⊆ S) (hW : 4 * W.card = 2 ^ n) (hSW : 4 * (S \ W).card = 2 ^ n)
    (hnorm : ‖ψ₀‖ = 1) (hinit : ∀ x, ψ₀.ofLp x = if x ∈ S then c else 0)
    (T : ℕ) :
    measureProb (modifiedGSA W ψ₀ T) W = 0 ∨ measureProb (modifiedGSA W ψ₀ T) W = 1 / 2 := by
  have hψ₀ : ψ₀ = modifiedGSASymState W S c c 0 := init_eq_modifiedGSASymState hWS hinit
  have hc_sq : ‖c‖ ^ 2 = 2 / (2 ^ n : ℝ) :=
    init_amp_norm_sq_of_quarter_split hWS hW hSW hnorm hinit
  have hW_real : (4 : ℝ) * (W.card : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hW
  have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hprod : (W.card : ℝ) * ‖c‖ ^ 2 = 1 / 2 := by
    rw [hc_sq]
    field_simp [hpow_ne]
    linarith
  rw [hψ₀, modifiedGSA_symState_mod6 hWS hW hSW c T, measureProb]
  have hmod : T % 6 = 0 ∨ T % 6 = 1 ∨ T % 6 = 2 ∨ T % 6 = 3 ∨ T % 6 = 4 ∨ T % 6 = 5 := by
    omega
  rcases hmod with h | h | h | h | h | h
  · rw [h]; right
    calc
      ∑ x ∈ W, ‖(modifiedGSASymState W S c c 0).ofLp x‖ ^ 2 = ∑ _x ∈ W, ‖c‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx => by simp [modifiedGSASymState_apply, hx]
      _ = 1 / 2 := by simpa using hprod
  · rw [h]; right
    calc
      ∑ x ∈ W, ‖(modifiedGSASymState W S c (-c) 0).ofLp x‖ ^ 2 = ∑ _x ∈ W, ‖c‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx => by simp [modifiedGSASymState_apply, hx]
      _ = 1 / 2 := by simpa using hprod
  · rw [h]; left
    refine Finset.sum_eq_zero fun x hx => by simp [modifiedGSASymState_apply, hx]
  · rw [h]; right
    calc
      ∑ x ∈ W, ‖(modifiedGSASymState W S (-c) (-c) 0).ofLp x‖ ^ 2 = ∑ _x ∈ W, ‖c‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx => by simp [modifiedGSASymState_apply, hx]
      _ = 1 / 2 := by simpa using hprod
  · rw [h]; right
    calc
      ∑ x ∈ W, ‖(modifiedGSASymState W S (-c) c 0).ofLp x‖ ^ 2 = ∑ _x ∈ W, ‖c‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx => by simp [modifiedGSASymState_apply, hx]
      _ = 1 / 2 := by simpa using hprod
  · rw [h]; left
    refine Finset.sum_eq_zero fun x hx => by simp [modifiedGSASymState_apply, hx]

/-! ### Section 4.2.2: Concrete 2-qubit 6-Iteration Example and Ventura–Martinez Remark -/

/-- The 2-qubit marked set `{|10⟩}` in the Modified GSA example (`main.tex:324-346`). -/
def ovp2MarkedSet : Finset (Fin 2 → Bool) := {bit2 true false}

/-- The 2-qubit initial support `{|00⟩, |10⟩}` in the Modified GSA example (`main.tex:327`). -/
def ovp2SupportSet : Finset (Fin 2 → Bool) := {bit2 false false, bit2 true false}

/-- Exact 6-iteration Modified GSA cycle on `(1/√2)(|00⟩ + |10⟩)` (`main.tex:325-346`):
* `t = 0`: `(1/√2)(1, 0, 1, 0)`
* `t = 1`: `(1/√2)(-1, 0, 1, 0)`
* `t = 2`: `(1/√2)(0, -1, 0, -1)`
* `t = 3`: `(1/√2)(-1, 0, -1, 0)`
* `t = 4`: `(1/√2)(1, 0, -1, 0)`
* `t = 5`: `(1/√2)(0, 1, 0, 1)`
* `t = 6`: `(1/√2)(1, 0, 1, 0)`. -/
theorem modifiedGSA_example_cycle :
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    modifiedGSA ovp2MarkedSet ovp2Stage1 0 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet c c 0 ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 1 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet c (-c) 0 ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 2 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet 0 0 (-c) ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 3 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet (-c) (-c) 0 ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 4 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet (-c) c 0 ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 5 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet 0 0 c ∧
    modifiedGSA ovp2MarkedSet ovp2Stage1 6 = ovp2Stage1 := by
  dsimp only
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hWS : ovp2MarkedSet ⊆ ovp2SupportSet := by decide
  have hW : 4 * ovp2MarkedSet.card = 2 ^ 2 := by decide
  have hSW : 4 * (ovp2SupportSet \ ovp2MarkedSet).card = 2 ^ 2 := by decide
  have hinit : ovp2Stage1 = modifiedGSASymState ovp2MarkedSet ovp2SupportSet c c 0 := by
    ext y
    rw [ovp2Stage1, modifiedGSASymState_apply]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
    have hy_eq : y = bit2 (y 0) (y 1) := by funext i; fin_cases i <;> rfl
    rw [hy_eq]
    generalize y 0 = b0, y 1 = b1
    have hbit : ∀ c0 c1 d0 d1, bit2 c0 c1 = bit2 d0 d1 ↔ c0 = d0 ∧ c1 = d1 := by
      intro c0 c1 d0 d1
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨rfl, rfl⟩; rfl
    cases b0 <;> cases b1 <;>
      simp [ovp2MarkedSet, ovp2SupportSet, hbit, c]
  rw [hinit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 0
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 1
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 2
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 3
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 4
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 5
  · exact modifiedGSA_symState_mod6 hWS hW hSW c 6

/-- Ventura–Martinez phase-flip remark (`main.tex:348`):
after Iteration 1 (`(1/√2)(-1, 0, 1, 0)`), flipping the phase of all states in the initial
superposition `S = {|00⟩, |10⟩}` gives `(1/√2)(1, 0, -1, 0)`, and the subsequent diffuser step
returns `(1/√2)(-1, 0, 1, 0)` unchanged. -/
theorem venturaMartinez_step_fixes_iter1 :
    let ψ1 : Qubits 2 := modifiedGSA ovp2MarkedSet ovp2Stage1 1
    let ψMid : Qubits 2 := phaseOracleOp (fun x => decide (x ∈ ovp2SupportSet)) ψ1
    ψMid = -ψ1 ∧ groverDiffuserOp 2 ψMid = ψ1 := by
  dsimp only
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have h1 : modifiedGSA ovp2MarkedSet ovp2Stage1 1 =
      modifiedGSASymState ovp2MarkedSet ovp2SupportSet c (-c) 0 :=
    modifiedGSA_example_cycle.2.1
  rw [h1]
  have hmid :
      phaseOracleOp (fun x => decide (x ∈ ovp2SupportSet))
          (modifiedGSASymState ovp2MarkedSet ovp2SupportSet c (-c) 0) =
        -(modifiedGSASymState ovp2MarkedSet ovp2SupportSet c (-c) 0) := by
    ext y
    rw [phaseOracleOp_apply, PiLp.neg_apply, modifiedGSASymState_apply]
    by_cases hyW : y ∈ ovp2MarkedSet
    · have hyS : y ∈ ovp2SupportSet := by
        have hsub : ovp2MarkedSet ⊆ ovp2SupportSet := by decide
        exact hsub hyW
      simp [hyW, hyS]
    · by_cases hyS : y ∈ ovp2SupportSet
      · simp [hyW, hyS]
      · simp [hyW, hyS]
  refine ⟨hmid, ?_⟩
  rw [hmid]
  ext y
  rw [groverDiffuserOp_apply]
  have huniv2 :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {bit2 false false, bit2 false true, bit2 true false, bit2 true true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · left; funext i; fin_cases i <;> assumption
    · right; left; funext i; fin_cases i <;> assumption
    · right; right; left; funext i; fin_cases i <;> assumption
    · right; right; right; funext i; fin_cases i <;> assumption
  have hd1 : bit2 false false ∉
      ({bit2 false true, bit2 true false, bit2 true true} : Finset _) := by
    decide
  have hd2 : bit2 false true ∉ ({bit2 true false, bit2 true true} : Finset _) := by decide
  have hd3 : bit2 true false ∉ ({bit2 true true} : Finset _) := by decide
  have hsum : ∑ x : Fin 2 → Bool,
      (-(modifiedGSASymState ovp2MarkedSet ovp2SupportSet c (-c) 0)).ofLp x = 0 := by
    rw [huniv2, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_singleton]
    have hm1 : bit2 false false ∉ ovp2MarkedSet := by decide
    have hs1 : bit2 false false ∈ ovp2SupportSet := by decide
    have hm2 : bit2 false true ∉ ovp2MarkedSet := by decide
    have hs2 : bit2 false true ∉ ovp2SupportSet := by decide
    have hm3 : bit2 true false ∈ ovp2MarkedSet := by decide
    have hm4 : bit2 true true ∉ ovp2MarkedSet := by decide
    have hs4 : bit2 true true ∉ ovp2SupportSet := by decide
    simp [modifiedGSASymState_apply, hm1, hs1, hm2, hs2, hm3, hm4, hs4]
  rw [hsum, mul_zero, zero_sub, PiLp.neg_apply, neg_neg]

/-- Unconditional non-degenerate joint-hypothesis witness for Main Theorem 1 on `n = 3` qubits
(`N = 8`, `|W| = 2`, `|S| = 4`, `|S \ W| = 2`, `c = 1/2`), confirming all hypotheses of
`modifiedGSA_marked_prob_eq_zero_or_two_div_pow` are jointly satisfiable beyond the `n = 2`
single-marked-state case. -/
theorem modifiedGSA_theorem_nonvacuity :
    ∃ (W S : Finset (Fin 3 → Bool)) (ψ₀ : Qubits 3) (c : ℂ),
      W ⊆ S ∧ 4 * W.card = 2 ^ 3 ∧ 4 * (S \ W).card = 2 ^ 3 ∧
      ‖ψ₀‖ = 1 ∧ (∀ x, ψ₀.ofLp x = if x ∈ S then c else 0) ∧
      ∃ i ∈ W, measureProb (modifiedGSA W ψ₀ 2) {i} = 0 ∧
        measureProb (modifiedGSA W ψ₀ 3) {i} = 2 / (2 ^ 3 : ℝ) := by
  let W : Finset (Fin 3 → Bool) := Finset.univ.filter fun x => x 0 = true && x 1 = true
  let S : Finset (Fin 3 → Bool) := Finset.univ.filter fun x => x 0 = true
  let c : ℂ := (1 / 2 : ℂ)
  let ψ₀ : Qubits 3 := modifiedGSASymState W S c c 0
  have hWS : W ⊆ S := by
    intro x hx
    simp only [W, S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hx ⊢
    exact hx.1
  have hW : 4 * W.card = 2 ^ 3 := by decide
  have hSW : 4 * (S \ W).card = 2 ^ 3 := by decide
  have hinit : ∀ x, ψ₀.ofLp x = if x ∈ S then c else 0 := by
    intro x
    rw [modifiedGSASymState_apply]
    by_cases hxW : x ∈ W
    · simp [hxW, hWS hxW]
    · simp [hxW]
  have hnorm : ‖ψ₀‖ = 1 := by
    have hS_card : S.card = 4 := by decide
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ x : Fin 3 → Bool, ‖ψ₀.ofLp x‖ ^ 2
          = ∑ x : Fin 3 → Bool, if x ∈ S then ‖c‖ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hinit x]
              by_cases hx : x ∈ S <;> simp [hx]
        _ = (S.card : ℝ) * ‖c‖ ^ 2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
        _ = 1 := by rw [hS_card]; norm_num [c]
    nlinarith [norm_nonneg ψ₀]
  refine ⟨W, S, ψ₀, c, hWS, hW, hSW, hnorm, hinit, ![true, true, false], by decide, ?_, ?_⟩
  · rw [modifiedGSA_symState_mod6 hWS hW hSW c 2, measureProb, Finset.sum_singleton]
    have hi : (![true, true, false] : Fin 3 → Bool) ∈ W := by decide
    simp [modifiedGSASymState_apply, hi]
  · rw [modifiedGSA_symState_mod6 hWS hW hSW c 3, measureProb, Finset.sum_singleton]
    have hi : (![true, true, false] : Fin 3 → Bool) ∈ W := by decide
    simp only [modifiedGSASymState_apply, hi, ↓reduceIte, norm_neg]
    norm_num [c]

end Papers.arxiv_2209_11452
