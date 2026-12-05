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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2209_11452.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grover Background and String Detection Problem Analysis

This module formalizes Section 2 (`GSA`, `main.tex:62-71`) and Section 4.1 (`String Detection
Problem`, `main.tex:103-213`, plus Figure 5 `main.tex:454-459`) of Yunhao Wang, Tianyuan Zheng,
and Lior Horesh, *From String Detection to Orthogonal Vector Problem* (`arXiv:2209.11452`).

## Main results

* `grover_unstructured_search_success` & `grover_multi_winner_amplitudes`: direct 1:1 recalls of
  Grover's `O(√N)` single-winner and multi-winner amplitude amplification theorems from
  `CslibFrontier.Computability.QueryComplexity.Quantum.Grover`.
* `groverOneStepCircuit_run_apply` & `groverOneStepCircuit_solvesMultiStringDetection`: exact
  1-iteration Grover amplitude formula on `n` qubits for any winner set `W`, showing that one
  iteration solves `SolvesMultiStringDetection W` whenever `2 * W.card < 2 ^ n` (covering
  `k = 1, 2, 3, 4` on `4` qubits, Fig. 2).
* `naive4QubitSDP_eval`, `naive4QubitSDP_measureProb`, and
  `not_solvesStringDetection_naive4QubitSDP`: exact analysis of the naive 4-qubit `CZ` circuit
  for `0110` (`main.tex:106-125`, Fig. 1), yielding probability `1/4` on each `|i11j⟩`.
* `sdp4Stage0_eq` through `sdp4Stage6_eq`, `sdp4TwoWinnerCircuit_measureProb`, and
  `sdp4TwoWinnerCircuit_solves`: exact step-by-step verification of Equations (1)–(6)
  (`main.tex:156-212`) for winners `0110` and `1101`, giving probability `25/64` for each winner
  and `1/64` for each non-winner.
* `mcmt_ancilla_kickback`: verification of the 5-qubit `MCMT` ancilla-qubit phase kickback
  (`main.tex:127`, Fig. 5).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11452

open Cslib.Quantum Finset

/-! ### Section 2: Upstream Grover search guarantees (`main.tex:62-71`, `main.tex:127`) -/

/-- Recall of Grover's `O(√N)` unstructured search guarantee (`main.tex:68-70`) directly from
`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`. -/
theorem grover_unstructured_search_success {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        regProb (run (grover N) (uniform N) (marked z) ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN z

/-- Recall of the multi-winner Grover amplitude formula (`main.tex:127`, Bennett et al. /
Boyer et al.) directly from `CslibFrontier.Computability.QueryComplexity.Quantum.Grover`. -/
theorem grover_multi_winner_amplitudes {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (k : ℕ)
    (p : Fin N × Bool × Unit) :
    (run (grover N) (uniform N) x k).ofLp p =
      if groverControl p then
        ((if x p.1 then
            Real.sin ((2 * k + 1) * searchAngle N (Cslib.BitString.weight x)) /
              Real.sqrt (Cslib.BitString.weight x)
          else
            Real.cos ((2 * k + 1) * searchAngle N (Cslib.BitString.weight x)) /
              Real.sqrt (N - Cslib.BitString.weight x) : ℝ) : ℂ)
      else 0 :=
  Cslib.Quantum.run_grover_of_weight hN x k p

/-! ### General 1-iteration multi-winner Grover circuit on `n` qubits -/

/-- One-iteration Grover circuit on `n` qubits for winner set `W`:
`H^{\otimes n}` preparation, phase oracle `U_W`, and diffuser
`H^{\otimes n} X^{\otimes n} C^{n-1}Z X^{\otimes n} H^{\otimes n}`. -/
noncomputable def groverOneStepCircuit {n : ℕ} (W : Finset (Fin n → Bool)) : Circuit n :=
  hadamardAll n ++ [placedPhaseOracle (fun x => decide (x ∈ W))] ++ groverDiffuserCircuit n

/-- Exact amplitudes after one iteration of `groverOneStepCircuit W`:
* winners `y ∈ W` receive amplitude `-(3 - 4|W|/2^n) / √(2^n)`,
* non-winners `y ∉ W` receive amplitude `-(1 - 4|W|/2^n) / √(2^n)`. -/
theorem groverOneStepCircuit_run_apply {n : ℕ} (W : Finset (Fin n → Bool)) (y : Fin n → Bool) :
    ((groverOneStepCircuit W).run (fun _ => false)).ofLp y =
      -((if y ∈ W then (3 : ℂ) - 4 * (W.card : ℂ) / (2 ^ n : ℂ)
          else (1 : ℂ) - 4 * (W.card : ℂ) / (2 ^ n : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) := by
  have hrun :
      (groverOneStepCircuit W).run (fun _ => false) =
        -(modifiedGSAStep W (uniformState n)) := by
    rw [Circuit.run, groverOneStepCircuit, Circuit.eval_append, Circuit.eval_append,
      Circuit.eval_cons, Circuit.eval_nil, ← phaseOracleOp_eq_eval]
    change (groverDiffuserCircuit n).eval
      (phaseOracleOp (fun x => decide (x ∈ W)) ((hadamardAll n).run (fun _ => false))) = _
    rw [hadamardAll_run_zero, eval_groverDiffuserCircuit, ← modifiedGSAStep_eq_diffuser_oracle]
  rw [hrun, PiLp.neg_apply]
  congr 1
  have hcard_compl : (Wᶜ.card : ℂ) = (2 ^ n : ℂ) - (W.card : ℂ) := by
    have hadd : Wᶜ.card + W.card = 2 ^ n := by
      rw [Finset.card_compl_add_card]
      simp [Fintype.card_pi, Fintype.card_bool]
    have hcast : (Wᶜ.card : ℂ) + (W.card : ℂ) = (2 ^ n : ℂ) := by exact_mod_cast hadd
    linear_combination hcast
  have hsum_compl :
      ∑ j ∈ Wᶜ, (uniformState n).ofLp j =
        ((2 ^ n : ℂ) - (W.card : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    simp [uniformState_apply, hcard_compl]
  have hsum_mem :
      ∑ i ∈ W, (uniformState n).ofLp i =
        (W.card : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    simp [uniformState_apply]
  have hpow_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases hy : y ∈ W
  · rw [modifiedGSAStep_apply_mem hy, hsum_compl, hsum_mem, uniformState_apply,
      ite_eq_left_iff.mpr (fun h => absurd hy h)]
    field_simp [hpow_ne]
    ring
  · rw [modifiedGSAStep_apply_notMem hy, hsum_compl, hsum_mem, uniformState_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hy)]
    field_simp [hpow_ne]
    ring

/-- Exact single-outcome measurement probability after one Grover iteration for winner set `W`. -/
theorem groverOneStepCircuit_measureProb {n : ℕ} (W : Finset (Fin n → Bool)) (y : Fin n → Bool) :
    measureProb ((groverOneStepCircuit W).run (fun _ => false)) {y} =
      (if y ∈ W then (3 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) ^ 2
        else (1 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) ^ 2) / (2 ^ n : ℝ) := by
  have hsqrt_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm n 2, pow_mul,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  rw [measureProb, Finset.sum_singleton, groverOneStepCircuit_run_apply, norm_neg, norm_mul,
    mul_pow, hsqrt_sq, div_eq_mul_inv (b := (2 ^ n : ℝ))]
  congr 1
  by_cases hy : y ∈ W
  · simp only [hy, ↓reduceIte]
    have hcast :
        Complex.ofReal (3 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) =
          (3 : ℂ) - 4 * (W.card : ℂ) / (2 ^ n : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [hy, ↓reduceIte]
    have hcast :
        Complex.ofReal (1 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) =
          (1 : ℂ) - 4 * (W.card : ℂ) / (2 ^ n : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Whenever `0 < 2 * W.card < 2 ^ n`, one Grover iteration strictly amplifies every winner in `W`
above every non-winner, solving the multi-winner String Detection Problem (`main.tex:82`,
`main.tex:127-154`). -/
theorem groverOneStepCircuit_solvesMultiStringDetection {n : ℕ} (W : Finset (Fin n → Bool))
    (hcard : 2 * W.card < 2 ^ n) :
    SolvesMultiStringDetection W (groverOneStepCircuit W) := by
  rw [solvesMultiStringDetection_iff]
  intro w hw y hy
  rw [groverOneStepCircuit_measureProb, groverOneStepCircuit_measureProb]
  simp only [hw, hy, ↓reduceIte]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hlt : 2 * (W.card : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast hcard
  have hfrac : 2 * (W.card : ℝ) / (2 ^ n : ℝ) < 1 := (div_lt_one hpos).mpr hlt
  apply div_lt_div_of_pos_right _ hpos
  have hdiff :
      (3 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) ^ 2 - (1 - 4 * (W.card : ℝ) / (2 ^ n : ℝ)) ^ 2 =
        8 * (1 - 2 * (W.card : ℝ) / (2 ^ n : ℝ)) := by ring
  linarith

/-- For any `n ≥ 1` and any single winner `w : Fin n → Bool` (with `2 ≤ 2^n`, or `n ≥ 2` so
`2 * 1 < 2^n`), one Grover iteration solves the single-winner String Detection Problem
(Definition 2, `def:sdp`, `main.tex:77-80`). -/
theorem groverOneStepCircuit_solvesStringDetection {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Bool) :
    SolvesStringDetection w (groverOneStepCircuit {w}) := by
  have hcard : 2 * ({w} : Finset (Fin n → Bool)).card < 2 ^ n := by
    simp only [Finset.card_singleton, mul_one]
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hmulti :=
    (solvesMultiStringDetection_iff {w} (groverOneStepCircuit {w})).mp
      (groverOneStepCircuit_solvesMultiStringDetection {w} hcard)
  rw [solvesStringDetection_iff]
  intro y hy
  exact hmulti w (Finset.mem_singleton_self w) y (by simpa using hy)

/-! ### 4-bit helper constructor and concrete strings from Section 4.1 -/

/-- Helper constructing a 4-bit string `Fin 4 → Bool`. -/
def bit4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool :=
  ![b0, b1, b2, b3]

/-- The 4-bit winner string `0110` (`main.tex:106`, `main.tex:156`). -/
def str0110 : Fin 4 → Bool := bit4 false true true false

/-- The 4-bit winner string `1101` (`main.tex:156`). -/
def str1101 : Fin 4 → Bool := bit4 true true false true

/-- The 2-winner set `{0110, 1101}` analyzed in Section 4.1 (`main.tex:156-212`). -/
def twoWinnerSet : Finset (Fin 4 → Bool) := {str0110, str1101}

private lemma inv_sqrt2_pow4 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = (1 / 4 : ℂ) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = (1 / 2 : ℂ) ^ 2 := by rw [h2]
    _ = (1 / 4 : ℂ) := by norm_num

/-! ### Naive 4-qubit String Detection Circuit (`main.tex:106-125`, Fig. 1) -/

/-- The naive 4-qubit String Detection circuit whose oracle is simply a `CZ` gate on the middle
two qubits `q_1, q_2` (`main.tex:106-125`, Fig. 1). -/
noncomputable def naive4QubitSDPCircuit : Circuit 4 :=
  hadamardAll 4 ++ [placedCtrlZ 1 2 (by decide)] ++ groverDiffuserCircuit 4

/-- Exact output amplitudes of `naive4QubitSDPCircuit`: all 4 strings `|i11j⟩` (`y 1 = y 2 = 1`)
receive amplitude `-1/2` (equal to `1/2` up to global phase `-1`), and all other 12 strings
receive amplitude `0` (`main.tex:123`, Fig. 1). -/
theorem naive4QubitSDP_eval (y : Fin 4 → Bool) :
    (naive4QubitSDPCircuit.run (fun _ => false)).ofLp y =
      if y 1 && y 2 then -(1 / 2 : ℂ) else 0 := by
  set W : Finset (Fin 4 → Bool) := Finset.univ.filter fun x => x 1 && x 2
  have hW_card : W.card = 4 := by
    decide
  have horacle_eq :
      (placedCtrlZ (1 : Fin 4) 2 (by decide)).eval (uniformState 4) =
        (placedPhaseOracle (fun x => decide (x ∈ W))).eval (uniformState 4) := by
    ext x
    rw [eval_placedCtrlZ_apply, eval_placedPhaseOracle_apply]
    have hx : (x ∈ W) ↔ (x 1 && x 2) = true := by simp [W]
    simp [hx]
  have hrun :
      naive4QubitSDPCircuit.run (fun _ => false) =
        (groverOneStepCircuit W).run (fun _ => false) := by
    simp only [Circuit.run, naive4QubitSDPCircuit, groverOneStepCircuit, Circuit.eval_append,
      Circuit.eval_cons, Circuit.eval_nil]
    change (groverDiffuserCircuit 4).eval
        ((placedCtrlZ (1 : Fin 4) 2 (by decide)).eval ((hadamardAll 4).run (fun _ => false))) =
      (groverDiffuserCircuit 4).eval
        ((placedPhaseOracle (fun x => decide (x ∈ W))).eval ((hadamardAll 4).run (fun _ => false)))
    rw [hadamardAll_run_zero, horacle_eq]
  rw [hrun, groverOneStepCircuit_run_apply, hW_card, inv_sqrt2_pow4]
  by_cases hy : (y 1 && y 2) = true
  · have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    simp only [hy, hyW, ↓reduceIte]
    norm_num
  · have hyW : y ∉ W := fun h => hy (Finset.mem_filter.mp h).2
    simp only [hy, hyW, ↓reduceIte]
    norm_num

/-- Measurement probabilities of `naive4QubitSDPCircuit`: each of the 4 strings `|i11j⟩` is
measured with probability `1/4`, and all other 12 strings with probability `0` (`main.tex:123`). -/
theorem naive4QubitSDP_measureProb (y : Fin 4 → Bool) :
    measureProb (naive4QubitSDPCircuit.run (fun _ => false)) {y} =
      if y 1 && y 2 then (1 / 4 : ℝ) else 0 := by
  rw [measureProb, Finset.sum_singleton, naive4QubitSDP_eval]
  by_cases hy : (y 1 && y 2) = true
  · simp only [hy, ↓reduceIte, norm_neg]
    norm_num
  · simp [hy]

/-- The naive 4-qubit `CZ` circuit fails to uniquely detect `0110` (`main.tex:106-125`). -/
theorem not_solvesStringDetection_naive4QubitSDP :
    ¬ SolvesStringDetection str0110 naive4QubitSDPCircuit := by
  rw [solvesStringDetection_iff]
  intro h
  have hne : bit4 true true true true ≠ str0110 := by
    intro heq
    have := congrFun heq 0
    simp [bit4, str0110] at this
  have hlt := h (bit4 true true true true) hne
  rw [naive4QubitSDP_measureProb, naive4QubitSDP_measureProb] at hlt
  have h1 : (bit4 true true true true 1 && bit4 true true true true 2) = true := rfl
  have h2 : (str0110 1 && str0110 2) = true := rfl
  simp only [h1, h2, ↓reduceIte, lt_self_iff_false] at hlt

/-! ### 4-qubit 2-Winner Circuit Analysis: Equations (1)–(6) (`main.tex:156-212`) -/

/-- Step 1 (`main.tex:160`): uniform superposition on 4 qubits after `H^{\otimes 4}`. -/
noncomputable def sdp4Stage0 : Qubits 4 :=
  (hadamardAll 4).run (fun _ => false)

/-- Step 2 (Eq. (1), `main.tex:166`): state after querying the 2-winner phase oracle for
`{0110, 1101}`. -/
noncomputable def sdp4Stage1 : Qubits 4 :=
  (placedPhaseOracle (fun x => decide (x ∈ twoWinnerSet))).eval sdp4Stage0

/-- Step 3(a) (Eq. (2), `main.tex:174-179`): state after applying `H^{\otimes 4}` inside the
diffuser stage. -/
noncomputable def sdp4Stage2 : Qubits 4 :=
  (hadamardAll 4).eval sdp4Stage1

/-- Step 3(b) (Eq. (3), `main.tex:183-186`): state after applying `X^{\otimes 4}`. -/
noncomputable def sdp4Stage3 : Qubits 4 :=
  (notAll 4).eval sdp4Stage2

/-- Step 3(c) (Eq. (4), `main.tex:190-193`): state after applying `CCCZ`. -/
noncomputable def sdp4Stage4 : Qubits 4 :=
  (placedMultiCtrlZ 4).eval sdp4Stage3

/-- Step 3(d) (Eq. (5), `main.tex:197-201`): state after applying `X^{\otimes 4}` again. -/
noncomputable def sdp4Stage5 : Qubits 4 :=
  (notAll 4).eval sdp4Stage4

/-- Step 3(e) (Eq. (6), `main.tex:205-207`): final state after applying `H^{\otimes 4}` again. -/
noncomputable def sdp4Stage6 : Qubits 4 :=
  (hadamardAll 4).eval sdp4Stage5

/-- The full 1-iteration 4-qubit circuit for winners `0110` and `1101` (`main.tex:156-210`). -/
noncomputable def sdp4TwoWinnerCircuit : Circuit 4 :=
  groverOneStepCircuit twoWinnerSet

/-- Verification of Step 1 (`main.tex:160`): `sdp4Stage0 = (1/4) ∑_{i=0}^{15} |i⟩`. -/
theorem sdp4Stage0_eq (y : Fin 4 → Bool) :
    sdp4Stage0.ofLp y = (1 / 4 : ℂ) := by
  rw [sdp4Stage0, hadamardAll_run_zero, uniformState_apply, inv_sqrt2_pow4]

/-- Verification of Equation (1) (`main.tex:166`):
`sdp4Stage1 = (1/4) ∑_{i ≠ 6, 13} |i⟩ - (1/4)|1101⟩ - (1/4)|0110⟩`. -/
theorem sdp4Stage1_eq (y : Fin 4 → Bool) :
    sdp4Stage1.ofLp y =
      if y = str0110 ∨ y = str1101 then -(1 / 4 : ℂ) else (1 / 4 : ℂ) := by
  rw [sdp4Stage1, eval_placedPhaseOracle_apply, sdp4Stage0_eq]
  have hmem : (y ∈ twoWinnerSet) ↔ y = str0110 ∨ y = str1101 := by
    simp [twoWinnerSet]
  by_cases h : y = str0110 ∨ y = str1101
  · have hy : y ∈ twoWinnerSet := hmem.mpr h
    simp [h, hy]
  · have hy : y ∉ twoWinnerSet := fun hm => h (hmem.mp hm)
    simp [h, hy]

/-- Verification of Equation (2) (`main.tex:174-179`):
`|ψ⟩ = (3/4)|0000⟩ - (1/4)(|0111⟩ + |1001⟩ + |1110⟩) + (1/4)(|0011⟩ + |0100⟩ + |1010⟩ + |1101⟩)`. -/
theorem sdp4Stage2_eq (y : Fin 4 → Bool) :
    sdp4Stage2.ofLp y =
      if y = bit4 false false false false then (3 / 4 : ℂ)
      else if y = bit4 false true true true ∨ y = bit4 true false false true ∨
          y = bit4 true true true false then -(1 / 4 : ℂ)
      else if y = bit4 false false true true ∨ y = bit4 false true false false ∨
          y = bit4 true false true false ∨ y = bit4 true true false true then (1 / 4 : ℂ)
      else 0 := by
  have hdecom :
      sdp4Stage1 =
        uniformState 4 - ((1 / 2 : ℂ) • ket str0110 + (1 / 2 : ℂ) • ket str1101) := by
    ext x
    rw [sdp4Stage1_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, uniformState_apply, inv_sqrt2_pow4, ket_apply, ket_apply]
    have hne : str0110 ≠ str1101 := by
      intro h
      have := congrFun h 0
      simp [str0110, str1101, bit4] at this
    by_cases hx1 : x = str0110
    · subst hx1
      simp only [true_or, ↓reduceIte, hne, mul_one, mul_zero, add_zero]
      norm_num
    · by_cases hx2 : x = str1101
      · subst hx2
        simp only [or_true, ↓reduceIte, Ne.symm hne, mul_zero, mul_one, zero_add]
        norm_num
      · simp [hx1, hx2]
  have hH_unif : (hadamardAll 4).eval (uniformState 4) = ket (fun _ => false) := by
    rw [← hadamardAll_run_zero, Circuit.run, eval_hadamardAll_self]
  have hstage2 :
      sdp4Stage2.ofLp y =
        (if y = fun _ => false then (1 : ℂ) else 0) -
          (1 / 8 : ℂ) * ((-1 : ℂ) ^ binDot y str0110 + (-1 : ℂ) ^ binDot y str1101) := by
    rw [sdp4Stage2, hdecom, map_sub, map_add, map_smul, map_smul, hH_unif]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      eval_hadamardAll_apply, inv_sqrt2_pow4]
    have hk : ∀ w : Fin 4 → Bool,
        ∑ x : Fin 4 → Bool, (-1 : ℂ) ^ binDot y x * (if x = w then (1 : ℂ) else 0) =
          (-1 : ℂ) ^ binDot y w := by
      intro w
      simp [mul_ite]
    rw [hk str0110, hk str1101]
    ring
  rw [hstage2]
  have hy_eq : y = bit4 (y 0) (y 1) (y 2) (y 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hy_eq]
  generalize y 0 = b0, y 1 = b1, y 2 = b2, y 3 = b3
  have hbd : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 : Bool),
      binDot (bit4 c0 c1 c2 c3) (bit4 d0 d1 d2 d3) =
        (if c0 && d0 then 1 else 0) + (if c1 && d1 then 1 else 0) +
          (if c2 && d2 then 1 else 0) + (if c3 && d3 then 1 else 0) := by
    intro c0 c1 c2 c3 d0 d1 d2 d3
    rw [binDot_eq_sum, Fin.sum_univ_four]
    rfl
  have hbit_eq : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 : Bool),
      bit4 c0 c1 c2 c3 = bit4 d0 d1 d2 d3 ↔ c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
    intro c0 c1 c2 c3 d0 d1 d2 d3
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl
  have hzero : (fun _ : Fin 4 => false) = bit4 false false false false := by
    funext i; fin_cases i <;> rfl
  rw [hzero, str0110, str1101, hbd, hbd]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [hbit_eq, Bool.and_false, Bool.and_true, and_self, and_false, false_and, or_self,
      or_false, or_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    norm_num

/-- Verification of Equation (3) (`main.tex:183-186`):
`|ψ⟩ = (3/4)|1111⟩ - (1/4)(|1000⟩ + |0110⟩ + |0001⟩) + (1/4)(|1100⟩ + |1011⟩ + |0101⟩ + |0010⟩)`. -/
theorem sdp4Stage3_eq (y : Fin 4 → Bool) :
    sdp4Stage3.ofLp y =
      if y = bit4 true true true true then (3 / 4 : ℂ)
      else if y = bit4 true false false false ∨ y = bit4 false true true false ∨
          y = bit4 false false false true then -(1 / 4 : ℂ)
      else if y = bit4 true true false false ∨ y = bit4 true false true true ∨
          y = bit4 false true false true ∨ y = bit4 false false true false then (1 / 4 : ℂ)
      else 0 := by
  rw [sdp4Stage3, eval_notAll_apply, sdp4Stage2_eq]
  have hcomp_eq : ∀ (a b : Fin 4 → Bool),
      onesComplement a = b ↔ a = onesComplement b := by
    intro a b
    constructor
    · intro h; rw [← h, onesComplement_involutive]
    · intro h; rw [h, onesComplement_involutive]
  have hc : ∀ b0 b1 b2 b3,
      onesComplement (bit4 b0 b1 b2 b3) = bit4 (!b0) (!b1) (!b2) (!b3) := by
    intro b0 b1 b2 b3
    funext i
    rw [onesComplement_apply]
    fin_cases i <;> rfl
  simp only [hcomp_eq, hc, Bool.not_false, Bool.not_true]

/-- Verification of Equation (4) (`main.tex:190-193`):
`CCCZ` flips only the sign of `|1111⟩`, changing `3/4` to `-3/4`. -/
theorem sdp4Stage4_eq (y : Fin 4 → Bool) :
    sdp4Stage4.ofLp y =
      if y = bit4 true true true true then -(3 / 4 : ℂ)
      else if y = bit4 true false false false ∨ y = bit4 false true true false ∨
          y = bit4 false false false true then -(1 / 4 : ℂ)
      else if y = bit4 true true false false ∨ y = bit4 true false true true ∨
          y = bit4 false true false true ∨ y = bit4 false false true false then (1 / 4 : ℂ)
      else 0 := by
  rw [sdp4Stage4, eval_placedMultiCtrlZ_apply, sdp4Stage3_eq]
  have hall : (∀ i : Fin 4, y i = true) ↔ y = bit4 true true true true := by
    constructor
    · intro h; funext i; fin_cases i <;> exact h _
    · intro h i; rw [h]; fin_cases i <;> rfl
  by_cases hy : y = bit4 true true true true
  · subst hy
    have hy' : ∀ i : Fin 4, bit4 true true true true i = true := fun i => by fin_cases i <;> rfl
    simp only [eq_true hy', ↓reduceIte]
    ring
  · have hy' : ¬∀ i : Fin 4, y i = true := fun h => hy (hall.mp h)
    simp only [eq_false hy', hy, ↓reduceIte, one_mul]

/-- Verification of Equation (5) (`main.tex:197-201`):
second `X^{\otimes 4}` maps `|1111⟩` back to `|0000⟩` with amplitude `-3/4`. -/
theorem sdp4Stage5_eq (y : Fin 4 → Bool) :
    sdp4Stage5.ofLp y =
      if y = bit4 false false false false then -(3 / 4 : ℂ)
      else if y = bit4 false true true true ∨ y = bit4 true false false true ∨
          y = bit4 true true true false then -(1 / 4 : ℂ)
      else if y = bit4 false false true true ∨ y = bit4 false true false false ∨
          y = bit4 true false true false ∨ y = bit4 true true false true then (1 / 4 : ℂ)
      else 0 := by
  rw [sdp4Stage5, eval_notAll_apply, sdp4Stage4_eq]
  have hcomp_eq : ∀ (a b : Fin 4 → Bool),
      onesComplement a = b ↔ a = onesComplement b := by
    intro a b
    constructor
    · intro h; rw [← h, onesComplement_involutive]
    · intro h; rw [h, onesComplement_involutive]
  have hc : ∀ b0 b1 b2 b3,
      onesComplement (bit4 b0 b1 b2 b3) = bit4 (!b0) (!b1) (!b2) (!b3) := by
    intro b0 b1 b2 b3
    funext i
    rw [onesComplement_apply]
    fin_cases i <;> rfl
  simp only [hcomp_eq, hc, Bool.not_false, Bool.not_true]

/-- The composition of Steps 1–3(e) equals `sdp4TwoWinnerCircuit.run (fun _ => false)`. -/
theorem sdp4TwoWinnerCircuit_run_eq :
    sdp4TwoWinnerCircuit.run (fun _ => false) = sdp4Stage6 := by
  simp only [sdp4TwoWinnerCircuit, groverOneStepCircuit, Circuit.run, Circuit.eval_append,
    Circuit.eval_cons, Circuit.eval_nil, eval_groverDiffuserCircuit_stages,
    sdp4Stage6, sdp4Stage5, sdp4Stage4, sdp4Stage3, sdp4Stage2, sdp4Stage1, sdp4Stage0]

/-- Verification of Equation (6) (`main.tex:205-207`):
`|ψ⟩ = -(5/8)(|0110⟩ + |1101⟩) - (1/8) ∑_{i ≠ 6, 13} |i⟩`. -/
theorem sdp4Stage6_eq (y : Fin 4 → Bool) :
    sdp4Stage6.ofLp y =
      if y = str0110 ∨ y = str1101 then -(5 / 8 : ℂ) else -(1 / 8 : ℂ) := by
  rw [← sdp4TwoWinnerCircuit_run_eq, sdp4TwoWinnerCircuit, groverOneStepCircuit_run_apply,
    inv_sqrt2_pow4]
  have hcard : twoWinnerSet.card = 2 := by
    have hne : str0110 ≠ str1101 := by
      intro h; have := congrFun h 0; simp [str0110, str1101, bit4] at this
    simp [twoWinnerSet, hne]
  have hmem : (y ∈ twoWinnerSet) ↔ y = str0110 ∨ y = str1101 := by
    simp [twoWinnerSet]
  rw [hcard]
  by_cases h : y = str0110 ∨ y = str1101
  · have hy : y ∈ twoWinnerSet := hmem.mpr h
    simp only [h, hy, ↓reduceIte]
    norm_num
  · have hy : y ∉ twoWinnerSet := fun hm => h (hmem.mp hm)
    simp only [h, hy, ↓reduceIte]
    norm_num

/-- Exact final measurement probabilities for the 4-qubit 2-winner circuit (`main.tex:212`):
`25/64 = 0.390625` on each winner `0110` and `1101`, and `1/64` on each of the 14 non-winners. -/
theorem sdp4TwoWinnerCircuit_measureProb (y : Fin 4 → Bool) :
    measureProb (sdp4TwoWinnerCircuit.run (fun _ => false)) {y} =
      if y = str0110 ∨ y = str1101 then (25 / 64 : ℝ) else (1 / 64 : ℝ) := by
  rw [measureProb, Finset.sum_singleton, sdp4TwoWinnerCircuit_run_eq, sdp4Stage6_eq]
  by_cases h : y = str0110 ∨ y = str1101
  · simp only [h, ↓reduceIte, norm_neg]
    norm_num
  · simp only [h, ↓reduceIte, norm_neg]
    norm_num

/-- The 4-qubit 2-winner circuit solves the multi-winner String Detection Problem for
`{0110, 1101}` (`main.tex:156-212`, Fig. 2(a)). -/
theorem sdp4TwoWinnerCircuit_solves :
    SolvesMultiStringDetection twoWinnerSet sdp4TwoWinnerCircuit := by
  apply groverOneStepCircuit_solvesMultiStringDetection
  have hcard : twoWinnerSet.card = 2 := by
    have hne : str0110 ≠ str1101 := by
      intro h; have := congrFun h 0; simp [str0110, str1101, bit4] at this
    simp [twoWinnerSet, hne]
  omega

/-- Concrete non-degenerate witness that Definition 2 (`SolvesStringDetection`) is satisfied for
a single 4-bit winner `0110` (`main.tex:77-80`). -/
theorem sdp4SingleWinner_witness :
    SolvesStringDetection str0110 (groverOneStepCircuit {str0110}) :=
  groverOneStepCircuit_solvesStringDetection (by omega) str0110

/-- Concrete 4-qubit 3-winner and 4-winner cases (`main.tex:130-154`, Fig. 2(b)-(c)):
one Grover iteration strictly amplifies all winners for `k = 3` and `k = 4` winners as well. -/
theorem sdp4ThreeAndFourWinners_solves (W : Finset (Fin 4 → Bool)) (hW : W.card = 3 ∨ W.card = 4) :
    SolvesMultiStringDetection W (groverOneStepCircuit W) := by
  apply groverOneStepCircuit_solvesMultiStringDetection
  omega

/-! ### 5-qubit MCMT + Ancilla Phase Kickback (`main.tex:127`, Fig. 5 `main.tex:454-459`) -/

/-- The 5-qubit multi-controlled-`Z` (`MCMT`) gate applying `Z` to the ancilla qubit `q_4` iff
the first 4 data qubits encode a string in `W` (`main.tex:127`, Fig. 5). -/
noncomputable def mcmtOracleGate (W : Finset (Fin 4 → Bool)) : Gate 5 :=
  phaseGate (fun x => decide ((fun i : Fin 4 => x i.castSucc) ∈ W) && x 4)

/-- Placed 5-qubit `MCMT` oracle gate acting on all 5 qubits (4 data qubits + ancilla `q_4`). -/
noncomputable def placedMcmtOracle (W : Finset (Fin 4 → Bool)) : PlacedGate 5 :=
  ⟨5, mcmtOracleGate W, Function.Embedding.refl _⟩

/-- Embedding a 4-qubit state `ψ` with ancilla qubit `q_4` prepared in `|1⟩`. -/
noncomputable def withAncillaOne (ψ : Qubits 4) : Qubits 5 :=
  WithLp.toLp 2 (fun x : Fin 5 → Bool =>
    if x 4 then ψ.ofLp (fun i : Fin 4 => x i.castSucc) else 0)

/-- Phase kickback verification (`main.tex:127`, Fig. 5):
applying the 5-qubit `MCMT` gate targeting ancilla `q_4 = |1⟩` applies the exact 4-qubit phase
oracle `U_W` to the 4 data qubits while leaving `q_4` unentangled in `|1⟩`. -/
theorem mcmt_ancilla_kickback (W : Finset (Fin 4 → Bool)) (ψ : Qubits 4) :
    (placedMcmtOracle W).eval (withAncillaOne ψ) =
      withAncillaOne (phaseOracleOp (fun x => decide (x ∈ W)) ψ) := by
  ext y
  dsimp only [placedMcmtOracle, mcmtOracleGate]
  rw [eval_placedPhaseGate_apply]
  simp only [withAncillaOne, phaseOracleOp_apply]
  cases hy4 : y 4
  · simp [hy4]
  · simp [hy4]

end Papers.arxiv_2209_11452
