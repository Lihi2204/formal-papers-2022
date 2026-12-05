module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhen Xu, Shihao Zhang, Lvzhou Li,
   "Quantum algorithm for learning secret strings and its experimental demonstration",
   arXiv:2206.11221, https://arxiv.org/abs/2206.11221, DOI:
   https://doi.org/10.1016/j.physa.2022.128372. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2206_11221.Classical
public import Papers.arxiv_2206_11221.Defs
public import Papers.arxiv_2206_11221.QuantumOracle

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Learning Algorithm, Lemma 1, and Theorem 2 (Section 2.3)

This module formalizes **Lemma 1** and **Theorem 2** of
Xu, Zhang, and Li (`arXiv:2206.11221`, Section 2.3), together with the double-speedup comparison
against Theorem 1:

* Prefix-padded bit strings `prefixPad`, `prefixWithPair`, and the exact LCP and oracle
  evaluations on the 4-element superposition set `T` (Eq. at line 255 & Eq. `\eqref{fsxkqi}`).
* Subroutine `M_i` (`subroutinePhaseCircuit`, `subroutineOracleProgram`) and **Lemma 1**
  (`lemma_Mi` in the phase-oracle model and `lemma_Mi_bitFlip` in the full `xorQuery` model).
* **Theorem 2** (`theorem2_even`, `theorem2_odd_hybrid`, and unified pure-quantum `theorem2`):
  exact learning of any `n`-bit secret string `s` with certainty (measurement probability `1`)
  using `⌈n / 2⌉ = (n + 1) / 2` oracle queries, via a secret-independent `OracleProgram`.
* Classical post-processing Eq. `\eqref{odd_sn}` (`oddLastBitRecover`) and its noise-tolerance
  guarantee (Supplementary Section B, line 749).
* Double speedup over classical deterministic learners (`quantum_double_speedup`).

## Main definitions

* `Papers.arxiv_2206_11221.prefixPad`, `Papers.arxiv_2206_11221.prefixWithPair`:
  prefix-padded strings `s^(i) 0^(n - 2i + 2)` and `x^(k) = s^(i) k 0^(n - 2i)`.
* `Papers.arxiv_2206_11221.subroutinePhaseCircuit` /
  `Papers.arxiv_2206_11221.subroutineOracleProgram`: subroutine `M_i`.
* `Papers.arxiv_2206_11221.oddLastBitRecover`: classical post-processing Eq. `\eqref{odd_sn}`.
* `Papers.arxiv_2206_11221.quantumLearnProgram`: secret-independent `⌈n / 2⌉`-query quantum
  program for all `n : ℕ`.

## Main results

* `Papers.arxiv_2206_11221.lcp_prefixWithPair` /
  `Papers.arxiv_2206_11221.lcpOracleNat_prefixWithPair`: LCP and oracle values on `T`.
* `Papers.arxiv_2206_11221.lemma_Mi` / `Papers.arxiv_2206_11221.lemma_Mi_bitFlip`: Lemma 1.
* `Papers.arxiv_2206_11221.theorem2_even`, `Papers.arxiv_2206_11221.theorem2_odd_hybrid`,
  `Papers.arxiv_2206_11221.theorem2`: Theorem 2.
* `Papers.arxiv_2206_11221.quantum_double_speedup`: double speedup over Theorem 1.
-/

public section

namespace Papers.arxiv_2206_11221

open Cslib Cslib.Quantum Finset Matrix

/-! ### Prefix-padded strings and oracle evaluation on `T` (Lemma 1 setup) -/

/-- The `n`-bit string agreeing with `s` on the first `m` positions (`0, ..., m - 1`) and equal to
`0` (`false`) elsewhere. -/
def prefixPad {n : ℕ} (s : BitString n) (m : ℕ) : BitString n :=
  fun j ↦ if j.val < m then s j else false

/-- Evaluation of `prefixPad`. -/
theorem prefixPad_apply {n : ℕ} (s : BitString n) (m : ℕ) (j : Fin n) :
    prefixPad s m j = if j.val < m then s j else false := by
  rfl

/-- `prefixPad s 0` is the all-zero string `0^n`. -/
@[simp] theorem prefixPad_zero {n : ℕ} (s : BitString n) :
    prefixPad s 0 = fun _ ↦ false := by
  funext j
  simp [prefixPad_apply]

/-- `prefixPad s n` is `s` itself. -/
@[simp] theorem prefixPad_self {n : ℕ} (s : BitString n) :
    prefixPad s n = s := by
  funext j
  simp [prefixPad_apply, j.isLt]

/-- The string `x^(k) = s^(i) k 0^(n - 2i)` from the proof of Lemma 1 (line 253), where `k` fills
bits `2i - 2` and `2i - 1` (0-indexed). -/
def prefixWithPair {n : ℕ} (s : BitString n) (i : ℕ) (k : Fin 2 → Bool) : BitString n :=
  fun j ↦
    if j.val < 2 * i - 2 then s j
    else if j.val = 2 * i - 2 then k 0
    else if j.val = 2 * i - 1 then k 1
    else false

/-- The 2-bit block `s_{2i-1} s_{2i}` of `s` learned by subroutine `M_i`. -/
def secretPair {n : ℕ} (s : BitString n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) :
    Fin 2 → Bool :=
  fun b ↦ s ⟨2 * i - 2 + b.val, by omega⟩

/-- Setting `k = 00` in `prefixWithPair` recovers `prefixPad s (2i - 2)`. -/
theorem prefixWithPair_false {n : ℕ} (s : BitString n) (i : ℕ) :
    prefixWithPair s i (fun _ ↦ false) = prefixPad s (2 * i - 2) := by
  funext j
  unfold prefixWithPair prefixPad
  split_ifs <;> rfl

/-- Setting `k = secretPair s i` in `prefixWithPair` recovers `prefixPad s (2i)`. -/
theorem prefixWithPair_secretPair {n : ℕ} (s : BitString n) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : 2 * i ≤ n) :
    prefixWithPair s i (secretPair s i hi1 hi2) = prefixPad s (2 * i) := by
  funext j
  unfold prefixWithPair prefixPad secretPair
  by_cases h1 : j.val < 2 * i - 2
  · have hlt : j.val < 2 * i := by omega
    simp only [eq_true h1, eq_true hlt, ↓reduceIte]
  · by_cases h2 : j.val = 2 * i - 2
    · have hlt : j.val < 2 * i := by omega
      have hfin : (⟨2 * i - 2 + (0 : Fin 2).val, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      simp only [eq_false h1, eq_true h2, eq_true hlt, ↓reduceIte, hfin]
    · by_cases h3 : j.val = 2 * i - 1
      · have hlt : j.val < 2 * i := by omega
        have hfin : (⟨2 * i - 2 + (1 : Fin 2).val, by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        simp only [eq_false h1, eq_false h2, eq_true h3, eq_true hlt, ↓reduceIte, hfin]
      · have hge : ¬ j.val < 2 * i := by omega
        simp only [eq_false h1, eq_false h2, eq_false h3, eq_false hge, ↓reduceIte]

/-- **LCP evaluation on `T`** (Eq. at line 255 of `arXiv:2206.11221`):
- if `k 0 ≠ s_{2i-1}`, then `lcp(s, x^(k)) = 2i - 2`;
- if `k 0 = s_{2i-1}` and `k 1 ≠ s_{2i}`, then `lcp(s, x^(k)) = 2i - 1`;
- if `k = s_{2i-1} s_{2i}`, then `lcp(s, x^(k)) ≥ 2i`. -/
theorem lcp_prefixWithPair {n : ℕ} (s : BitString n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n)
    (k : Fin 2 → Bool) :
    (k 0 ≠ secretPair s i hi1 hi2 0 → lcp s (prefixWithPair s i k) = 2 * i - 2) ∧
    (k 0 = secretPair s i hi1 hi2 0 → k 1 ≠ secretPair s i hi1 hi2 1 →
      lcp s (prefixWithPair s i k) = 2 * i - 1) ∧
    (k = secretPair s i hi1 hi2 → 2 * i ≤ lcp s (prefixWithPair s i k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk0
    refine lcp_eq_of_first_diff (k := 2 * i - 2) (by omega) ?_ ?_
    · intro j hj
      simp [prefixWithPair, hj]
    · simpa [prefixWithPair, secretPair] using hk0
  · intro hk0 hk1
    refine lcp_eq_of_first_diff (k := 2 * i - 1) (by omega) ?_ ?_
    · intro j hj
      by_cases hlt : j.val < 2 * i - 2
      · simp [prefixWithPair, hlt]
      · have heq : j.val = 2 * i - 2 := by omega
        have hfin : (⟨2 * i - 2 + (0 : Fin 2).val, by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        unfold prefixWithPair
        simp only [eq_false hlt, eq_true heq, ↓reduceIte]
        simpa only [secretPair, hfin] using hk0
    · have hne1 : ¬ (2 * i - 1 < 2 * i - 2) := by omega
      have hne2 : ¬ (2 * i - 1 = 2 * i - 2) := by omega
      have hfin : (⟨2 * i - 2 + (1 : Fin 2).val, by omega⟩ : Fin n) = ⟨2 * i - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [prefixWithPair, hne1, hne2, ↓reduceIte]
      simpa only [secretPair, hfin] using hk1
  · intro hk
    rw [hk, prefixWithPair_secretPair s hi1 hi2, le_lcp_iff]
    refine ⟨hi2, fun j hj ↦ ?_⟩
    simp [prefixPad_apply, hj]

/-- **Oracle evaluation on `T`** (Eq. `\eqref{fsxkqi}`): `f_s(x^(k), 2i - 1) = 1` iff
`k = s_{2i-1} s_{2i}`. -/
theorem lcpOracleNat_prefixWithPair {n : ℕ} (s : BitString n) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : 2 * i ≤ n) (k : Fin 2 → Bool) :
    lcpOracleNat s (prefixWithPair s i k) (qSeq i) = decide (k = secretPair s i hi1 hi2) := by
  rw [qSeq_of_pos hi1]
  have hlcp := lcp_prefixWithPair s hi1 hi2 k
  by_cases hk : k = secretPair s i hi1 hi2
  · have hge := hlcp.2.2 hk
    simp only [eq_true hk, decide_true]
    rw [lcpOracleNat_eq_true_iff]
    omega
  · simp only [eq_false hk, decide_false]
    rw [lcpOracleNat_eq_false_iff]
    by_cases hk0 : k 0 = secretPair s i hi1 hi2 0
    · have hk1 : k 1 ≠ secretPair s i hi1 hi2 1 := by
        intro h1
        apply hk
        funext b
        fin_cases b
        · exact hk0
        · exact h1
      rw [hlcp.2.1 hk0 hk1]
    · rw [hlcp.1 hk0]
      omega

/-! ### Subroutine `M_i` and Lemma 1 -/

/-- Embedding the two target qubits `(2i - 2, 2i - 1)` of the `x` register into `n + t` qubits. -/
def pairWires (n t i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) : Fin 2 ↪ Fin (n + t) :=
  wire2 (w₀ := ⟨2 * i - 2, by omega⟩) (w₁ := ⟨2 * i - 1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp at this; omega)

/-- The subroutine `M_i` of Lemma 1 in the phase-oracle model (`n + t` qubits), consisting of:
(1) `H` on qubits `2i - 1` and `2i`, (2) `Q_i` on the `q` register, (3) `O_s`, and
(4) `R` on qubits `2i - 1` and `2i`. -/
noncomputable def subroutinePhaseCircuit {n t : ℕ} (s : BitString n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) : Circuit (n + t) :=
  [⟨1, Gate.hadamard, wire1 ⟨2 * i - 2, by omega⟩⟩,
   ⟨1, Gate.hadamard, wire1 ⟨2 * i - 1, by omega⟩⟩] ++
  (qUpdateCircuit t i).mapWires (natAddEmb n t) ++
  [phaseOraclePlaced s, ⟨2, diffuserR, pairWires n t i hi1 hi2⟩]

private theorem eval_two_hadamard_on_prefix {n t : ℕ} (s : BitString n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) (u : BitString t) :
    Circuit.eval
        [⟨1, Gate.hadamard, wire1 ⟨2 * i - 2, by omega⟩⟩,
         ⟨1, Gate.hadamard, wire1 ⟨2 * i - 1, by omega⟩⟩]
        (ket (Fin.append (prefixPad s (2 * i - 2)) u)) =
      (1 / 2 : ℂ) • ∑ k : Fin 2 → Bool, ket (Fin.append (prefixWithPair s i k) u) := by
  let w0 : Fin (n + t) := ⟨2 * i - 2, by omega⟩
  let w1 : Fin (n + t) := ⟨2 * i - 1, by omega⟩
  let x0 : BitString (n + t) := Fin.append (prefixPad s (2 * i - 2)) u
  have hx0_w0 : x0 w0 = false := by
    change Fin.append (prefixPad s (2 * i - 2)) u (Fin.castAdd t ⟨2 * i - 2, by omega⟩) = false
    rw [Fin.append_left]
    simp [prefixPad_apply]
  have hx0_w1 : x0 w1 = false := by
    change Fin.append (prefixPad s (2 * i - 2)) u (Fin.castAdd t ⟨2 * i - 1, by omega⟩) = false
    rw [Fin.append_left]
    have hge : ¬ (2 * i - 1 < 2 * i - 2) := by omega
    simp [prefixPad_apply, hge]
  have hw01 : w0 ≠ w1 := by
    intro h; have := congrArg Fin.val h; simp [w0, w1] at this; omega
  have hx1_w1 : Function.update x0 w0 true w1 = false := by
    rw [Function.update_of_ne hw01.symm, hx0_w1]
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  change (PlacedGate.mk 1 Gate.hadamard (wire1 w1)).eval
      ((PlacedGate.mk 1 Gate.hadamard (wire1 w0)).eval (ket x0)) = _
  rw [eval_hadamard_wire1_ket w0 x0 hx0_w0, map_smul, map_add,
    eval_hadamard_wire1_ket w1 x0 hx0_w1,
    eval_hadamard_wire1_ket w1 (Function.update x0 w0 true) hx1_w1]
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← smul_add, smul_smul, hsqrt]
  congr 1
  have huniv :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : v 0 <;> cases h1 : v 1
    · left; funext a; fin_cases a <;> simp [h0, h1]
    · right; left; funext a; fin_cases a <;> simp [h0, h1]
    · right; right; left; funext a; fin_cases a <;> simp [h0, h1]
    · right; right; right; funext a; fin_cases a <;> simp [h0, h1]
  have h00 : x0 = Fin.append (prefixWithPair s i ![false, false]) u := by
    funext j
    by_cases hjn : j.val < n
    · let j' : Fin n := ⟨j.val, hjn⟩
      have hj : j = Fin.castAdd t j' := Fin.ext rfl
      rw [hj]
      simp only [x0, Fin.append_left, prefixPad_apply, prefixWithPair]
      split_ifs <;> rfl
    · let j' : Fin t := ⟨j.val - n, by omega⟩
      have hj : j = Fin.natAdd n j' := Fin.ext (by simp [j']; omega)
      rw [hj]
      simp only [x0, Fin.append_right]
  have h01 : Function.update x0 w1 true = Fin.append (prefixWithPair s i ![false, true]) u := by
    funext j
    by_cases hjn : j.val < n
    · let j' : Fin n := ⟨j.val, hjn⟩
      have hj : j = Fin.castAdd t j' := Fin.ext rfl
      rw [hj]
      by_cases hjw1 : Fin.castAdd t j' = w1
      · have hjv : j'.val = 2 * i - 1 := congrArg Fin.val hjw1
        rw [hjw1, Function.update_self, ← hjw1, Fin.append_left]
        have hlt : ¬ j'.val < 2 * i - 2 := by omega
        have hne : j'.val ≠ 2 * i - 2 := by omega
        unfold prefixWithPair
        simp only [eq_false hlt, eq_false hne, eq_true hjv, ↓reduceIte, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · rw [Function.update_of_ne hjw1]
        have hjv : j'.val ≠ 2 * i - 1 := fun h ↦ hjw1 (Fin.ext h)
        simp only [x0, Fin.append_left, prefixPad_apply, prefixWithPair, eq_false hjv, ↓reduceIte]
        split_ifs <;> rfl
    · let j' : Fin t := ⟨j.val - n, by omega⟩
      have hj : j = Fin.natAdd n j' := Fin.ext (by simp [j']; omega)
      have hne : j ≠ w1 := by intro h; have := congrArg Fin.val h; simp [w1] at this; omega
      rw [Function.update_of_ne hne, hj]
      simp only [x0, Fin.append_right]
  have h10 : Function.update x0 w0 true = Fin.append (prefixWithPair s i ![true, false]) u := by
    funext j
    by_cases hjn : j.val < n
    · let j' : Fin n := ⟨j.val, hjn⟩
      have hj : j = Fin.castAdd t j' := Fin.ext rfl
      rw [hj]
      by_cases hjw0 : Fin.castAdd t j' = w0
      · have hjv : j'.val = 2 * i - 2 := congrArg Fin.val hjw0
        rw [hjw0, Function.update_self, ← hjw0, Fin.append_left]
        have hlt : ¬ j'.val < 2 * i - 2 := by omega
        unfold prefixWithPair
        simp only [eq_false hlt, eq_true hjv, ↓reduceIte, Matrix.cons_val_zero]
      · rw [Function.update_of_ne hjw0]
        have hjv : j'.val ≠ 2 * i - 2 := fun h ↦ hjw0 (Fin.ext h)
        simp only [x0, Fin.append_left, prefixPad_apply, prefixWithPair, eq_false hjv, ↓reduceIte]
        split_ifs <;> rfl
    · let j' : Fin t := ⟨j.val - n, by omega⟩
      have hj : j = Fin.natAdd n j' := Fin.ext (by simp [j']; omega)
      have hne : j ≠ w0 := by intro h; have := congrArg Fin.val h; simp [w0] at this; omega
      rw [Function.update_of_ne hne, hj]
      simp only [x0, Fin.append_right]
  have h11 : Function.update (Function.update x0 w0 true) w1 true =
      Fin.append (prefixWithPair s i ![true, true]) u := by
    funext j
    by_cases hjn : j.val < n
    · let j' : Fin n := ⟨j.val, hjn⟩
      have hj : j = Fin.castAdd t j' := Fin.ext rfl
      rw [hj]
      by_cases hjw1 : Fin.castAdd t j' = w1
      · have hjv : j'.val = 2 * i - 1 := congrArg Fin.val hjw1
        rw [hjw1, Function.update_self, ← hjw1, Fin.append_left]
        have hlt : ¬ j'.val < 2 * i - 2 := by omega
        have hne : j'.val ≠ 2 * i - 2 := by omega
        unfold prefixWithPair
        simp only [eq_false hlt, eq_false hne, eq_true hjv, ↓reduceIte, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · rw [Function.update_of_ne hjw1]
        have hjv1 : j'.val ≠ 2 * i - 1 := fun h ↦ hjw1 (Fin.ext h)
        by_cases hjw0 : Fin.castAdd t j' = w0
        · have hjv0 : j'.val = 2 * i - 2 := congrArg Fin.val hjw0
          rw [hjw0, Function.update_self, ← hjw0, Fin.append_left]
          have hlt : ¬ j'.val < 2 * i - 2 := by omega
          unfold prefixWithPair
          simp only [eq_false hlt, eq_true hjv0, ↓reduceIte, Matrix.cons_val_zero]
        · rw [Function.update_of_ne hjw0]
          have hjv0 : j'.val ≠ 2 * i - 2 := fun h ↦ hjw0 (Fin.ext h)
          simp only [x0, Fin.append_left, prefixPad_apply, prefixWithPair, eq_false hjv0,
            eq_false hjv1, ↓reduceIte]
    · let j' : Fin t := ⟨j.val - n, by omega⟩
      have hj : j = Fin.natAdd n j' := Fin.ext (by simp [j']; omega)
      have hne1 : j ≠ w1 := by intro h; have := congrArg Fin.val h; simp [w1] at this; omega
      have hne0 : j ≠ w0 := by intro h; have := congrArg Fin.val h; simp [w0] at this; omega
      rw [Function.update_of_ne hne1, Function.update_of_ne hne0, hj]
      simp only [x0, Fin.append_right]
  rw [huniv, h11, h10, h01, h00]
  have hd1 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := fun h ↦ by
    simpa using congrFun h 1
  have hd2 : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := fun h ↦ by
    simpa using congrFun h 0
  have hd3 : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := fun h ↦ by
    simpa using congrFun h 0
  have hd4 : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := fun h ↦ by
    simpa using congrFun h 0
  have hd5 : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := fun h ↦ by
    simpa using congrFun h 0
  have hd6 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := fun h ↦ by
    simpa using congrFun h 1
  simp [hd1, hd2, hd3, hd4, hd5, hd6, add_assoc]

private theorem eval_diffuserR_on_prefix {n t : ℕ} (s : BitString n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) (u : BitString t) (k₀ : Fin 2 → Bool) :
    (PlacedGate.mk 2 diffuserR (pairWires n t i hi1 hi2)).eval
        (∑ k : Fin 2 → Bool,
          (if k = k₀ then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) •
            ket (Fin.append (prefixWithPair s i k) u)) =
      ket (Fin.append (prefixWithPair s i k₀) u) := by
  ext z
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
  have hcomp : ∀ k : Fin 2 → Bool,
      Fin.append (prefixWithPair s i k) u ∘ pairWires n t i hi1 hi2 = k := by
    intro k
    funext b
    fin_cases b
    · change (Fin.append (prefixWithPair s i k) u) (pairWires n t i hi1 hi2 0) = k 0
      unfold pairWires
      rw [wire2_zero]
      change (Fin.append (prefixWithPair s i k) u) (Fin.castAdd t ⟨2 * i - 2, by omega⟩) = k 0
      rw [Fin.append_left]
      simp [prefixWithPair]
    · change (Fin.append (prefixWithPair s i k) u) (pairWires n t i hi1 hi2 1) = k 1
      unfold pairWires
      rw [wire2_one]
      change (Fin.append (prefixWithPair s i k) u) (Fin.castAdd t ⟨2 * i - 1, by omega⟩) = k 1
      rw [Fin.append_left]
      have hlt : ¬ (2 * i - 1 < 2 * i - 2) := by omega
      have hne : 2 * i - 1 ≠ 2 * i - 2 := by omega
      simp [prefixWithPair, hlt, hne]
  have hoff_eq : ∀ k₁ k₂ : Fin 2 → Bool,
      AgreeOff (pairWires n t i hi1 hi2)
        (Fin.append (prefixWithPair s i k₁) u)
        (Fin.append (prefixWithPair s i k₂) u) := by
    intro k₁ k₂ j hj
    by_cases hjn : j.val < n
    · let j' : Fin n := ⟨j.val, hjn⟩
      have hj_eq : j = Fin.castAdd t j' := Fin.ext rfl
      rw [hj_eq, Fin.append_left, Fin.append_left]
      have hne0 : j'.val ≠ 2 * i - 2 := fun h ↦
        hj 0 (Fin.ext (by simpa [pairWires, wire2_zero] using h.symm))
      have hne1 : j'.val ≠ 2 * i - 1 := fun h ↦
        hj 1 (Fin.ext (by simpa [pairWires, wire2_one] using h.symm))
      simp [prefixWithPair, hne0, hne1]
    · let j' : Fin t := ⟨j.val - n, by omega⟩
      have hj_eq : j = Fin.natAdd n j' := Fin.ext (by simp [j']; omega)
      rw [hj_eq, Fin.append_right, Fin.append_right]
  by_cases hagree : AgreeOff (pairWires n t i hi1 hi2) z (Fin.append (prefixWithPair s i k₀) u)
  · have hterm : ∀ k : Fin 2 → Bool,
        ((PlacedGate.mk 2 diffuserR (pairWires n t i hi1 hi2)).eval
          ((if k = k₀ then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) •
            ket (Fin.append (prefixWithPair s i k) u))).ofLp z =
        (diffuserR : Matrix _ _ ℂ) (z ∘ pairWires n t i hi1 hi2) k *
          (diffuserR : Matrix _ _ ℂ) k k₀ := by
      intro k
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, PlacedGate.eval_ket_apply,
        PlacedGate.matrix_apply]
      dsimp only
      have hagk : ∀ j : Fin (n + t),
          (¬∃ a : Fin 2, pairWires n t i hi1 hi2 a = j) →
            z j = Fin.append (prefixWithPair s i k) u j := by
        intro j hj
        have hj' : ∀ a : Fin 2, pairWires n t i hi1 hi2 a ≠ j := fun a ha ↦ hj ⟨a, ha⟩
        exact (hagree j hj').trans (hoff_eq k₀ k j hj')
      simp only [eq_true hagk, ↓reduceIte]
      simp only [hcomp k, diffuserR_apply, mul_comm]
    simp only [hterm]
    have hprod :
        ∑ k : Fin 2 → Bool,
          (diffuserR : Matrix _ _ ℂ) (z ∘ pairWires n t i hi1 hi2) k *
            (diffuserR : Matrix _ _ ℂ) k k₀ =
        ((diffuserR * diffuserR : Gate 2) : Matrix _ _ ℂ) (z ∘ pairWires n t i hi1 hi2) k₀ := by
      rw [Submonoid.coe_mul, Matrix.mul_apply]
    rw [hprod, diffuserR_mul_self, Submonoid.coe_one, Matrix.one_apply]
    have heq_iff : z ∘ pairWires n t i hi1 hi2 = k₀ ↔ z = Fin.append (prefixWithPair s i k₀) u := by
      constructor
      · intro hcomp_z
        funext j
        by_cases hj : ∃ a : Fin 2, pairWires n t i hi1 hi2 a = j
        · obtain ⟨a, rfl⟩ := hj
          exact (congrFun hcomp_z a).trans (congrFun (hcomp k₀) a).symm
        · exact hagree j (fun a ha ↦ hj ⟨a, ha⟩)
      · rintro rfl
        exact hcomp k₀
    simp [heq_iff]
  · have hzne : z ≠ Fin.append (prefixWithPair s i k₀) u := by
      rintro rfl
      exact hagree (AgreeOff.refl _ _)
    simp only [hzne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    dsimp only
    have hnot : ¬ ∀ j : Fin (n + t),
        (¬∃ a : Fin 2, pairWires n t i hi1 hi2 a = j) →
          z j = Fin.append (prefixWithPair s i k) u j := by
      intro h
      apply hagree
      intro j hj
      exact (h j (fun ⟨a, ha⟩ ↦ hj a ha)).trans (hoff_eq k k₀ j hj)
    simp only [eq_false hnot, ↓reduceIte, mul_zero]

/-- **Lemma 1** (`arXiv:2206.11221`, Eq. `\eqref{Mi:}`): for every `1 ≤ i` with
`2i ≤ n` and `2i - 1 < 2^t`, the subroutine `M_i` transforms
`|s^(i) 00 0^(n - 2i)⟩|q^(i - 1)⟩` into `|s^(i) s_{2i-1} s_{2i} 0^(n - 2i)⟩|q^(i)⟩`. -/
theorem lemma_Mi {n t : ℕ} (s : BitString n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n)
    (ht : 2 * i - 1 < 2 ^ t) :
    (subroutinePhaseCircuit s i hi1 hi2).eval
        (ket (Fin.append (prefixPad s (2 * i - 2)) (bitEncode t (qSeq (i - 1))))) =
      ket (Fin.append (prefixPad s (2 * i)) (bitEncode t (qSeq i))) := by
  unfold subroutinePhaseCircuit
  rw [Circuit.eval_append, Circuit.eval_append]
  -- Step 1: H_{2i-1} H_{2i} produces uniform superposition over k ∈ {0,1}^2
  rw [eval_two_hadamard_on_prefix s hi1 hi2 (bitEncode t (qSeq (i - 1)))]
  -- Step 2: Q_i transforms |q^(i-1)⟩ to |q^(i)⟩ (Eq. \eqref{psi1})
  rw [map_smul, map_sum]
  have hQ : ∀ k : Fin 2 → Bool,
      ((qUpdateCircuit t i).mapWires (natAddEmb n t)).eval
        (ket (Fin.append (prefixWithPair s i k) (bitEncode t (qSeq (i - 1))))) =
      ket (Fin.append (prefixWithPair s i k) (bitEncode t (qSeq i))) := by
    intro k
    rw [← tensorState_ket, eval_circuit_mapWires_natAdd, eval_qUpdateCircuit_ket, tensorState_ket]
  simp only [hQ]
  -- Step 3: Phase oracle O_s applies (-1)^{f_s(x^(k), q^(i))} (Eq. \eqref{psi2})
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  rw [map_smul, map_sum]
  have hqlt : qSeq i < 2 ^ t := by rw [qSeq_of_pos hi1]; exact ht
  have hO : ∀ k : Fin 2 → Bool,
      (phaseOraclePlaced s).eval
        (ket (Fin.append (prefixWithPair s i k) (bitEncode t (qSeq i)))) =
      (if k = secretPair s i hi1 hi2 then (-1 : ℂ) else 1) •
        ket (Fin.append (prefixWithPair s i k) (bitEncode t (qSeq i))) := by
    intro k
    rw [phaseOraclePlaced_eval_ket, bitDecode_bitEncode hqlt,
      lcpOracleNat_prefixWithPair s hi1 hi2 k]
    by_cases hk : k = secretPair s i hi1 hi2 <;> simp [hk]
  simp only [hO, Finset.smul_sum, smul_smul]
  have hcoeff : ∀ k : Fin 2 → Bool,
      (1 / 2 : ℂ) * (if k = secretPair s i hi1 hi2 then (-1 : ℂ) else 1) =
        if k = secretPair s i hi1 hi2 then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
    intro k
    by_cases hk : k = secretPair s i hi1 hi2
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte]; ring
  simp only [hcoeff]
  -- Step 4: Operator R extracts |s_{2i-1} s_{2i}⟩ (Eq. \eqref{psi3})
  rw [eval_diffuserR_on_prefix s hi1 hi2 (bitEncode t (qSeq i)) (secretPair s i hi1 hi2),
    prefixWithPair_secretPair s hi1 hi2]

/-- Secret-independent `OracleProgram` for subroutine `M_i` using a single `bitFlipOracle s`
call on `((n + t) + 1)` qubits. -/
noncomputable def subroutineOracleProgram (n t i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) :
    OracleProgram ((n + t) + 1) :=
  let pre : Circuit (n + t) :=
    [⟨1, Gate.hadamard, wire1 ⟨2 * i - 2, by omega⟩⟩,
     ⟨1, Gate.hadamard, wire1 ⟨2 * i - 1, by omega⟩⟩] ++
    (qUpdateCircuit t i).mapWires (natAddEmb n t)
  let post : Circuit (n + t) :=
    [⟨2, diffuserR, pairWires n t i hi1 hi2⟩]
  OracleProgram.ofCircuit (pre.mapWires (castAddEmb (n + t) 1)) ++
  [.query] ++
  OracleProgram.ofCircuit (post.mapWires (castAddEmb (n + t) 1))

/-- Each subroutine `M_i` makes exactly `1` oracle query. -/
@[simp] theorem queryCount_subroutineOracleProgram (n t i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n) :
    (subroutineOracleProgram n t i hi1 hi2).queryCount = 1 := by
  simp [subroutineOracleProgram]

/-- **Lemma 1 (bit-flip `xorQuery` formulation)**: running `subroutineOracleProgram` instantiated
with `bitFlipOracle s` on `|s^(i) 00 0^(n - 2i)⟩|q^(i-1)⟩|−⟩` yields
`|s^(i) s_{2i-1} s_{2i} 0^(n - 2i)⟩|q^(i)⟩|−⟩`. -/
theorem lemma_Mi_bitFlip {n t : ℕ} (s : BitString n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ n)
    (ht : 2 * i - 1 < 2 ^ t) :
    ((subroutineOracleProgram n t i hi1 hi2).instantiate s).eval
        (tensorState
          (ket (Fin.append (prefixPad s (2 * i - 2)) (bitEncode t (qSeq (i - 1)))))
          minusKet) =
      tensorState
        (ket (Fin.append (prefixPad s (2 * i)) (bitEncode t (qSeq i))))
        minusKet := by
  unfold subroutineOracleProgram
  simp only [OracleProgram.instantiate_append, OracleProgram.instantiate_ofCircuit,
    OracleProgram.instantiate_singleton_query, Circuit.eval_append, eval_circuit_mapWires_castAdd,
    Circuit.eval_cons, Circuit.eval_nil]
  rw [bitFlipOracle_phase_kickback, eval_circuit_mapWires_castAdd]
  congr 1
  have hph := lemma_Mi (t := t) s hi1 hi2 ht
  unfold subroutinePhaseCircuit at hph
  simpa only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil] using hph

/-! ### Sequencing `r` subroutines `M_1, ..., M_r` and ancilla preparation -/

/-- Secret-independent concatenation of `r` subroutines `M_1, ..., M_r` (with `2r ≤ n`). -/
noncomputable def prefixOracleProgram (n t : ℕ) : (r : ℕ) → 2 * r ≤ n →
    OracleProgram ((n + t) + 1)
  | 0, _ => []
  | r + 1, hr =>
      prefixOracleProgram n t r (by omega) ++
        subroutineOracleProgram n t (r + 1) (by omega) hr

/-- `prefixOracleProgram n t r` makes exactly `r` oracle queries. -/
@[simp] theorem queryCount_prefixOracleProgram (n t r : ℕ) (hr : 2 * r ≤ n) :
    (prefixOracleProgram n t r hr).queryCount = r := by
  induction r with
  | zero => simp [prefixOracleProgram]
  | succ r ih =>
    simp [prefixOracleProgram, ih (by omega)]

/-- Running `M_1, ..., M_r` on `|0^n⟩|0^t⟩|−⟩` identifies the first `2r` bits of `s`. -/
theorem eval_prefixOracleProgram {n t : ℕ} (s : BitString n) (r : ℕ) (hr : 2 * r ≤ n)
    (ht : ∀ i, 1 ≤ i → i ≤ r → 2 * i - 1 < 2 ^ t) :
    ((prefixOracleProgram n t r hr).instantiate s).eval
        (tensorState (ket (Fin.append (fun _ : Fin n ↦ false) (fun _ : Fin t ↦ false)))
          minusKet) =
      tensorState (ket (Fin.append (prefixPad s (2 * r)) (bitEncode t (qSeq r)))) minusKet := by
  induction r with
  | zero =>
    simp [prefixOracleProgram, Circuit.eval_nil]
  | succ r ih =>
    simp only [prefixOracleProgram, OracleProgram.instantiate_append, Circuit.eval_append]
    rw [ih (by omega) (fun i hi1 hir ↦ ht i hi1 (by omega))]
    have hstep := lemma_Mi_bitFlip (t := t) s (i := r + 1) (by omega) hr
      (ht (r + 1) (by omega) le_rfl)
    have h2r : 2 * (r + 1) - 2 = 2 * r := by omega
    have hr1 : r + 1 - 1 = r := by omega
    rw [h2r, hr1] at hstep
    exact hstep

/-- Circuit preparing `|0^{n+t}⟩|−⟩` from `|0^{n+t+1}⟩` via `X` then `H` on the ancilla wire. -/
noncomputable def prepareMinusProgram (n t : ℕ) : OracleProgram ((n + t) + 1) :=
  let prep : Circuit 1 :=
    [⟨1, Gate.not, Function.Embedding.refl _⟩,
     ⟨1, Gate.hadamard, Function.Embedding.refl _⟩]
  OracleProgram.ofCircuit (prep.mapWires (natAddEmb (n + t) 1))

/-- Preparing the ancilla uses `0` oracle queries. -/
@[simp] theorem queryCount_prepareMinusProgram (n t : ℕ) :
    (prepareMinusProgram n t).queryCount = 0 :=
  OracleProgram.queryCount_ofCircuit _

/-- Running `prepareMinusProgram n t` on `|0^{n+t+1}⟩` yields `|0^{n+t}⟩|−⟩`. -/
theorem eval_prepareMinusProgram {n t : ℕ} (s : BitString n) :
    ((prepareMinusProgram n t).instantiate s).eval (ket (fun _ : Fin ((n + t) + 1) ↦ false)) =
      tensorState (ket (Fin.append (fun _ : Fin n ↦ false) (fun _ : Fin t ↦ false))) minusKet := by
  unfold prepareMinusProgram
  rw [OracleProgram.instantiate_ofCircuit]
  have hinit : (fun _ : Fin ((n + t) + 1) ↦ false) =
      Fin.append (Fin.append (fun _ : Fin n ↦ false) (fun _ : Fin t ↦ false))
        (fun _ : Fin 1 ↦ false) := by
    funext j
    by_cases h1 : j.val < n + t
    · let i : Fin (n + t) := ⟨j.val, h1⟩
      have hj : j = Fin.castAdd 1 i := Fin.ext rfl
      rw [hj, Fin.append_left]
      by_cases h2 : i.val < n
      · have hi : i = Fin.castAdd t ⟨i.val, h2⟩ := Fin.ext rfl
        rw [hi, Fin.append_left]
      · have hi : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi, Fin.append_right]
    · have hj : j = Fin.natAdd (n + t) 0 := Fin.ext (by simp; omega)
      rw [hj, Fin.append_right]
  rw [hinit, ← tensorState_ket, eval_circuit_mapWires_natAdd, ← minusKet_eq_hadamard_not]

/-! ### Measurement of the `x` register -/

/-- The event that measuring the `(n + t + 1)`-qubit register yields `x` on the `n`-qubit
`x`-register. -/
def xRegEvent {n t : ℕ} (x : BitString n) : Finset (BitString ((n + t) + 1)) :=
  Finset.univ.filter fun z ↦ BitString.fstBits (BitString.fstBits z) = x

/-- Measuring the `x` register of `|x, u⟩ ⊗ |−⟩` returns `x` with probability `1`. -/
theorem measureProb_xRegEvent_tensor_minusKet {n t : ℕ} (x : BitString n) (u : BitString t) :
    measureProb (tensorState (ket (Fin.append x u)) minusKet) (xRegEvent x) = 1 := by
  unfold measureProb
  have hsupp : ∀ z ∈ xRegEvent x,
      ‖(tensorState (ket (Fin.append x u)) minusKet).ofLp z‖ ^ 2 =
        if BitString.fstBits z = Fin.append x u then ‖minusKet.ofLp (BitString.sndBits z)‖ ^ 2
        else 0 := by
    intro z _
    rw [tensorState_apply, ket_apply]
    by_cases h : BitString.fstBits z = Fin.append x u <;> simp [h]
  rw [Finset.sum_congr rfl hsupp]
  have hfilt :
      (xRegEvent x).filter (fun z ↦ BitString.fstBits z = Fin.append x u) =
        {Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ false),
         Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ true)} := by
    ext z
    simp only [xRegEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hfst⟩
      cases hb : BitString.sndBits z 0
      · left
        rw [← BitString.append_fstBits_sndBits z, hfst]
        congr 1; funext i; fin_cases i; exact hb
      · right
        rw [← BitString.append_fstBits_sndBits z, hfst]
        congr 1; funext i; fin_cases i; exact hb
    · rintro (rfl | rfl) <;> simp
  rw [← Finset.sum_filter, hfilt]
  have hne :
      Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ false) ≠
        Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ true) := by
    intro h
    have := congrFun h (Fin.natAdd (n + t) 0)
    simp at this
  rw [Finset.sum_pair hne]
  simp only [BitString.sndBits_append, minusKet_apply, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Measuring the `x` register of a computational basis state `|x, u, y⟩` returns `x` with
probability `1`. -/
theorem measureProb_xRegEvent_ket {n t : ℕ} (x : BitString n) (u : BitString t)
    (y : BitString 1) :
    measureProb (ket (Fin.append (Fin.append x u) y)) (xRegEvent x) = 1 := by
  rw [measureProb_ket]
  have hmem : Fin.append (Fin.append x u) y ∈ xRegEvent x := by
    simp [xRegEvent]
  simp [hmem]

/-! ### Classical post-processing for odd `n` (Eq. `\eqref{odd_sn}`) -/

/-- The single classical query post-processing of Eq. `\eqref{odd_sn}` for odd `n`: given `x`
whose first `n - 1` bits match `s`, query `oracle (x, n - 1)` and flip the last bit of `x` iff
the answer is `0` (`false`). -/
def oddLastBitRecover {n : ℕ} (hn : 0 < n) (oracle : BitString n × Fin n → Bool)
    (x : BitString n) : BitString n :=
  let last : Fin n := ⟨n - 1, by omega⟩
  if oracle (x, last) = false then Function.update x last (!(x last)) else x

/-- **Correctness & noise tolerance of Eq. `\eqref{odd_sn}`** (Theorem 2 proof & Supplementary
Section B, line 749): for ANY string `x` agreeing with `s` on the first `n - 1` bits (regardless
of `x_{n-1}`), a single classical query to `lcpOracle s` recovers `s` exactly. -/
theorem oddLastBitRecover_correct {n : ℕ} (hn : 0 < n) (s x : BitString n)
    (hpre : ∀ j : Fin n, j.val < n - 1 → x j = s j) :
    oddLastBitRecover hn (lcpOracle s) x = s := by
  unfold oddLastBitRecover
  dsimp only
  let last : Fin n := ⟨n - 1, by omega⟩
  cases hq : lcpOracle s (x, last)
  · simp only [↓reduceIte]
    have hle : lcp s x ≤ n - 1 := (lcpOracle_eq_false_iff s x last).mp hq
    have hne : x last ≠ s last := by
      intro heq
      have hall : x = s := by
        funext j
        by_cases hj : j.val < n - 1
        · exact hpre j hj
        · have : j = last := Fin.ext (by simp [last]; omega)
          rw [this, heq]
      rw [hall, lcp_self] at hle
      omega
    funext j
    by_cases hjl : j = last
    · subst hjl
      change Function.update x last (!(x last)) last = s last
      simp only [Function.update_self]
      cases hx : x last <;> cases hs : s last <;> simp_all
    · change Function.update x last (!(x last)) j = s j
      rw [Function.update_of_ne hjl]
      have hjlt : j.val < n - 1 := by
        have : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
        omega
      exact hpre j hjlt
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hagree := (lcpOracle_eq_true_iff_forall s x last).mp hq
    funext j
    exact hagree j (by simp [last]; omega)

/-! ### Pure-quantum final step for odd `n` (unified `⌈n / 2⌉`-query circuit) -/

/-- Final 1-query quantum step for odd `n`: reset ancilla `|−⟩ → |0⟩` via `H, X`, set the `q`
register from `q^((n-1)/2)` to `n - 1`, query `O_s` once (storing `f_s = ¬s_n` in the ancilla),
flip the ancilla via `X` to `|s_n⟩`, and CNOT from the ancilla into qubit `x_{n-1}`. -/
noncomputable def oddFinalQuantumStep (n t : ℕ) (hn : 0 < n) :
    OracleProgram ((n + t) + 1) :=
  let anc : Fin ((n + t) + 1) := Fin.natAdd (n + t) 0
  let xlast : Fin ((n + t) + 1) := Fin.castAdd 1 (Fin.castAdd t ⟨n - 1, by omega⟩)
  let hne : anc ≠ xlast := by
    intro h
    have := congrArg Fin.val h
    simp [anc, xlast] at this
    omega
  let resetAnc : Circuit 1 :=
    [⟨1, Gate.hadamard, Function.Embedding.refl _⟩,
     ⟨1, Gate.not, Function.Embedding.refl _⟩]
  let setQ : Circuit (n + t) :=
    (xorMaskCircuit (bitEncode t (qSeq (n / 2)) + bitEncode t (n - 1))).mapWires (natAddEmb n t)
  OracleProgram.ofCircuit (resetAnc.mapWires (natAddEmb (n + t) 1)) ++
  OracleProgram.ofCircuit (setQ.mapWires (castAddEmb (n + t) 1)) ++
  [.query] ++
  OracleProgram.ofCircuit
    [⟨1, Gate.not, wire1 anc⟩, ⟨2, Gate.cnot, wire2 hne⟩]

/-- `oddFinalQuantumStep` makes exactly `1` oracle query. -/
@[simp] theorem queryCount_oddFinalQuantumStep (n t : ℕ) (hn : 0 < n) :
    (oddFinalQuantumStep n t hn).queryCount = 1 := by
  simp [oddFinalQuantumStep]

private theorem eval_oddFinalQuantumStep {n t : ℕ} (s : BitString n)
    (hodd : n % 2 = 1) (ht : n - 1 < 2 ^ t) :
    ((oddFinalQuantumStep n t (by omega)).instantiate s).eval
        (tensorState
          (ket (Fin.append (prefixPad s (2 * (n / 2))) (bitEncode t (qSeq (n / 2)))))
          minusKet) =
      ket (Fin.append (Fin.append s (bitEncode t (n - 1)))
        (fun _ : Fin 1 ↦ s ⟨n - 1, by omega⟩)) := by
  have hn : 0 < n := by omega
  have h2r : 2 * (n / 2) = n - 1 := by omega
  unfold oddFinalQuantumStep
  simp only [OracleProgram.instantiate_append, OracleProgram.instantiate_ofCircuit,
    OracleProgram.instantiate_singleton_query, Circuit.eval_append]
  -- Step 1: reset ancilla |−⟩ → |0⟩
  rw [eval_circuit_mapWires_natAdd, eval_reset_minusKet]
  -- Step 2: update q register from q^(n/2) to n - 1
  rw [eval_circuit_mapWires_castAdd, ← tensorState_ket, eval_circuit_mapWires_natAdd,
    eval_xorMaskCircuit_ket, BitString.add_cancel_left, tensorState_ket, tensorState_ket]
  -- Step 3: single query to bitFlipOracle s, then X on ancilla and CNOT(ancilla → x_{n-1})
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [bitFlipOracle_eval_ket, bitDecode_bitEncode ht]
  have horacle : lcpOracleNat s (prefixPad s (2 * (n / 2))) (n - 1) = !(s ⟨n - 1, by omega⟩) := by
    rw [h2r]
    cases hs : s ⟨n - 1, by omega⟩
    · simp only [Bool.not_false]
      rw [lcpOracleNat_eq_true_iff, lt_lcp_iff]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      by_cases hjlt : j.val < n - 1
      · simp [prefixPad_apply, hjlt]
      · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, hs]
        simp [prefixPad_apply]
    · simp only [Bool.not_true]
      rw [lcpOracleNat_eq_false_iff]
      have hlcp : lcp s (prefixPad s (n - 1)) = n - 1 := by
        refine lcp_eq_of_first_diff (k := n - 1) (by omega) ?_ ?_
        · intro j hj
          simp [prefixPad_apply, hj]
        · simp [prefixPad_apply, hs]
      rw [hlcp]
  rw [horacle]
  simp only [Bool.false_xor]
  rw [eval_not_wire1_ket, eval_cnot_wire2_ket]
  congr 1
  set v : BitString ((n + t) + 1) :=
    Fin.append (Fin.append (prefixPad s (2 * (n / 2))) (bitEncode t (n - 1)))
      (fun _ : Fin 1 ↦ !(s ⟨n - 1, by omega⟩))
  set anc : Fin ((n + t) + 1) := Fin.natAdd (n + t) 0
  set xlast : Fin ((n + t) + 1) := Fin.castAdd 1 (Fin.castAdd t ⟨n - 1, by omega⟩)
  have hanc_ne_xlast : anc ≠ xlast := by
    intro h; have := congrArg Fin.val h; simp [anc, xlast] at this; omega
  have hanc_val : v anc = !(s ⟨n - 1, by omega⟩) := by
    simp [v, anc]
  have hxlast_val : v xlast = false := by
    dsimp only [v, xlast]
    rw [Fin.append_left, Fin.append_left, h2r, prefixPad_apply]
    simp
  funext j
  by_cases hjx : j = xlast
  · subst hjx
    rw [Function.update_self, Function.update_of_ne hanc_ne_xlast.symm, Function.update_self,
      hxlast_val, hanc_val]
    dsimp only [xlast]
    rw [Fin.append_left, Fin.append_left]
    simp
  · rw [Function.update_of_ne hjx]
    by_cases hja : j = anc
    · subst hja
      rw [Function.update_self, hanc_val]
      simp [anc]
    · rw [Function.update_of_ne hja]
      by_cases hjn : j.val < n
      · let j' : Fin n := ⟨j.val, hjn⟩
        have hj_eq : j = Fin.castAdd 1 (Fin.castAdd t j') := Fin.ext rfl
        have hjlt : j'.val < n - 1 := by
          have : j'.val ≠ n - 1 := fun h ↦ hjx (Fin.ext (by simpa [xlast, hj_eq] using h))
          omega
        dsimp only [v]
        rw [hj_eq, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
        simp [h2r, prefixPad_apply, hjlt]
      · have hjnt : j.val < n + t := by
          have : j.val ≠ n + t := fun h ↦ hja (Fin.ext (by simpa [anc] using h))
          omega
        let j' : Fin t := ⟨j.val - n, by omega⟩
        have hj_eq : j = Fin.castAdd 1 (Fin.natAdd n j') := Fin.ext (by simp [j']; omega)
        dsimp only [v]
        rw [hj_eq, Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]

/-! ### Theorem 2: Exact quantum algorithm with `⌈n / 2⌉` queries -/

/-- The unified secret-independent quantum oracle program for any `n : ℕ` (with `t = ⌈log_2 n⌉`),
making exactly `(n + 1) / 2 = ⌈n / 2⌉` queries to `bitFlipOracle s`. -/
noncomputable def quantumLearnProgram (n : ℕ) : OracleProgram ((n + Nat.clog 2 n) + 1) :=
  let t := Nat.clog 2 n
  if hn : n % 2 = 0 then
    prepareMinusProgram n t ++ prefixOracleProgram n t (n / 2) (by omega)
  else
    prepareMinusProgram n t ++ prefixOracleProgram n t (n / 2) (by omega) ++
      oddFinalQuantumStep n t (by omega)

/-- The unified quantum learning program makes exactly `⌈n / 2⌉ = (n + 1) / 2` oracle queries. -/
@[simp] theorem queryCount_quantumLearnProgram (n : ℕ) :
    (quantumLearnProgram n).queryCount = (n + 1) / 2 := by
  by_cases hn : n % 2 = 0
  · simp only [quantumLearnProgram, hn, ↓reduceDIte, OracleProgram.queryCount_append,
      queryCount_prepareMinusProgram, queryCount_prefixOracleProgram, zero_add]
    omega
  · simp only [quantumLearnProgram, hn, ↓reduceDIte, OracleProgram.queryCount_append,
      queryCount_prepareMinusProgram, queryCount_prefixOracleProgram,
      queryCount_oddFinalQuantumStep, zero_add]
    omega

/-- **Theorem 2 — even `n` case** (`arXiv:2206.11221`, Section 2.3, Fig. 2): for even `n`, the
secret-independent quantum program of `n / 2` subroutines `M_1, ..., M_{n/2}` produces
`|x = s⟩|q = q^(n/2)⟩|−⟩` with `n / 2` oracle queries, so measuring the `x` register identifies
`s` with probability `1`. -/
theorem theorem2_even {n : ℕ} (heven : n % 2 = 0) :
    let t := Nat.clog 2 n
    let P := prepareMinusProgram n t ++ prefixOracleProgram n t (n / 2) (by omega)
    P.queryCount = n / 2 ∧
    ∀ s : BitString n,
      (P.instantiate s).run (fun _ ↦ false) =
        tensorState (ket (Fin.append s (bitEncode t (qSeq (n / 2))))) minusKet ∧
      measureProb ((P.instantiate s).run (fun _ ↦ false)) (xRegEvent s) = 1 := by
  intro t P
  refine ⟨by simp [P], fun s ↦ ?_⟩
  have hrun :
      (P.instantiate s).run (fun _ ↦ false) =
        tensorState (ket (Fin.append s (bitEncode t (qSeq (n / 2))))) minusKet := by
    unfold Circuit.run P
    rw [OracleProgram.instantiate_append, Circuit.eval_append, eval_prepareMinusProgram]
    have hpow : n ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) n
    have heval := eval_prefixOracleProgram (t := t) s (n / 2) (by omega) (fun i _ hir ↦ by omega)
    have h2r : 2 * (n / 2) = n := by omega
    have hpad : prefixPad s (2 * (n / 2)) = s := by rw [h2r, prefixPad_self]
    exact heval.trans (by rw [hpad])
  exact ⟨hrun, by rw [hrun, measureProb_xRegEvent_tensor_minusKet]⟩

/-- **Theorem 2 — odd `n` hybrid case** (`arXiv:2206.11221`, lines 320–331): for odd `n`,
applying `(n - 1) / 2` subroutines `M_1, ..., M_{(n-1)/2}` with `t = ⌈log_2(n - 1)⌉` yields
`|x = s_1⋯s_{n-1} 0⟩|q^((n-1)/2)⟩|−⟩` (probability `1` on `prefixPad s (n - 1)`), and one final
classical query `oddLastBitRecover` (Eq. `\eqref{odd_sn}`) recovers `s`, using
`(n - 1) / 2 + 1 = (n + 1) / 2 = ⌈n / 2⌉` total queries. -/
theorem theorem2_odd_hybrid {n : ℕ} (hodd : n % 2 = 1) :
    let t := Nat.clog 2 (n - 1)
    let P := prepareMinusProgram n t ++ prefixOracleProgram n t ((n - 1) / 2) (by omega)
    P.queryCount + 1 = (n + 1) / 2 ∧
    ∀ s : BitString n,
      (P.instantiate s).run (fun _ ↦ false) =
        tensorState
          (ket (Fin.append (prefixPad s (n - 1)) (bitEncode t (qSeq ((n - 1) / 2)))))
          minusKet ∧
      measureProb ((P.instantiate s).run (fun _ ↦ false)) (xRegEvent (prefixPad s (n - 1))) = 1 ∧
      oddLastBitRecover (by omega) (lcpOracle s) (prefixPad s (n - 1)) = s := by
  intro t P
  refine ⟨by simp [P]; omega, fun s ↦ ?_⟩
  have hrun :
      (P.instantiate s).run (fun _ ↦ false) =
        tensorState
          (ket (Fin.append (prefixPad s (n - 1)) (bitEncode t (qSeq ((n - 1) / 2)))))
          minusKet := by
    unfold Circuit.run P
    rw [OracleProgram.instantiate_append, Circuit.eval_append, eval_prepareMinusProgram]
    have hpow : n - 1 ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) (n - 1)
    have heval := eval_prefixOracleProgram (t := t) s ((n - 1) / 2) (by omega)
      (fun i _ hir ↦ by omega)
    have h2r : 2 * ((n - 1) / 2) = n - 1 := by omega
    have hpad : prefixPad s (2 * ((n - 1) / 2)) = prefixPad s (n - 1) := by rw [h2r]
    exact heval.trans (by rw [hpad])
  refine ⟨hrun, by rw [hrun, measureProb_xRegEvent_tensor_minusKet], ?_⟩
  exact oddLastBitRecover_correct (by omega) s (prefixPad s (n - 1)) fun j hj ↦ by
    simp [prefixPad_apply, hj]

/-- **Theorem 2** (`arXiv:2206.11221`): for every `n : ℕ`, there is a
secret-independent quantum query algorithm (`quantumLearnProgram n`) making exactly
`⌈n / 2⌉ = (n + 1) / 2` queries to the coherent oracle `O_s` (`bitFlipOracle s`) that learns
every `n`-bit secret string `s` with certainty (measurement probability `1`). -/
theorem theorem2 (n : ℕ) :
    ∃ (t : ℕ) (P : OracleProgram ((n + t) + 1)),
      P.queryCount = (n + 1) / 2 ∧
      ∀ s : BitString n,
        measureProb ((P.instantiate s).run (fun _ ↦ false)) (xRegEvent s) = 1 := by
  refine ⟨Nat.clog 2 n, quantumLearnProgram n, queryCount_quantumLearnProgram n, fun s ↦ ?_⟩
  by_cases heven : n % 2 = 0
  · have hP : quantumLearnProgram n =
        prepareMinusProgram n (Nat.clog 2 n) ++
          prefixOracleProgram n (Nat.clog 2 n) (n / 2) (by omega) := by
      unfold quantumLearnProgram
      simp [heven]
    rw [hP]
    exact ((theorem2_even heven).2 s).2
  · have hodd : n % 2 = 1 := by omega
    have hP : quantumLearnProgram n =
        prepareMinusProgram n (Nat.clog 2 n) ++
          prefixOracleProgram n (Nat.clog 2 n) (n / 2) (by omega) ++
          oddFinalQuantumStep n (Nat.clog 2 n) (by omega) := by
      unfold quantumLearnProgram
      simp [heven]
    rw [hP]
    unfold Circuit.run
    rw [OracleProgram.instantiate_append, OracleProgram.instantiate_append,
      Circuit.eval_append, Circuit.eval_append, eval_prepareMinusProgram]
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    rw [eval_prefixOracleProgram s (n / 2) (by omega) (fun i _ hir ↦ by omega)]
    rw [eval_oddFinalQuantumStep s hodd (by omega)]
    exact measureProb_xRegEvent_ket s (bitEncode (Nat.clog 2 n) (n - 1))
      (fun _ : Fin 1 ↦ s ⟨n - 1, by omega⟩)

/-- **Double speedup over classical deterministic algorithms** (Theorems 1 & 2): for every `n`,
`quantumLearnProgram n` uses `(n + 1) / 2` queries while every classical deterministic learner
needs at least `n` queries (both worst-case and average-case), giving `2 * Q = n` for even `n`
and strict speedup `Q < n` for all `n ≥ 2`. -/
theorem quantum_double_speedup (n : ℕ)
    (t : DecisionTree (BitString n × Fin n) (BitString n)) (ht : LearnsSecret t) :
    (quantumLearnProgram n).queryCount ≤ t.depth ∧
    ((quantumLearnProgram n).queryCount : ℝ) ≤ avgQueries t ∧
    (n % 2 = 0 → 2 * (quantumLearnProgram n).queryCount = n) ∧
    (2 ≤ n → (quantumLearnProgram n).queryCount < t.depth) := by
  have hq := queryCount_quantumLearnProgram n
  have hw := theorem1_lower_worst ht
  have ha := theorem1_lower_avg ht
  refine ⟨by omega, ?_, by omega, by omega⟩
  have hle : ((quantumLearnProgram n).queryCount : ℝ) ≤ (n : ℝ) := by
    rw [hq]
    exact_mod_cast (show (n + 1) / 2 ≤ n by omega)
  exact hle.trans ha

/-- Concrete non-vacuity witness for Theorem 2 on non-degenerate even (`n = 2`) and odd (`n = 3`)
instances matching the paper's demonstrations. -/
theorem theorem2_nonvacuous_n2_n3 :
    (quantumLearnProgram 2).queryCount = 1 ∧
    measureProb (((quantumLearnProgram 2).instantiate ![true, false]).run (fun _ ↦ false))
      (xRegEvent ![true, false]) = 1 ∧
    (quantumLearnProgram 3).queryCount = 2 ∧
    measureProb (((quantumLearnProgram 3).instantiate ![true, false, true]).run (fun _ ↦ false))
      (xRegEvent ![true, false, true]) = 1 := by
  have h2 := theorem2_even (n := 2) (by decide)
  have hP2 : quantumLearnProgram 2 =
      prepareMinusProgram 2 (Nat.clog 2 2) ++
        prefixOracleProgram 2 (Nat.clog 2 2) (2 / 2) (by omega) := by
    unfold quantumLearnProgram; simp
  have h3 : measureProb
      (((quantumLearnProgram 3).instantiate ![true, false, true]).run (fun _ ↦ false))
      (xRegEvent ![true, false, true]) = 1 := by
    have hP3 : quantumLearnProgram 3 =
        prepareMinusProgram 3 (Nat.clog 2 3) ++
          prefixOracleProgram 3 (Nat.clog 2 3) (3 / 2) (by omega) ++
          oddFinalQuantumStep 3 (Nat.clog 2 3) (by omega) := by
      unfold quantumLearnProgram; simp
    rw [hP3]
    unfold Circuit.run
    rw [OracleProgram.instantiate_append, OracleProgram.instantiate_append,
      Circuit.eval_append, Circuit.eval_append, eval_prepareMinusProgram]
    have hpow : 3 ≤ 2 ^ Nat.clog 2 3 := Nat.le_pow_clog (by norm_num) 3
    rw [eval_prefixOracleProgram ![true, false, true] (3 / 2) (by omega) (fun i _ hir ↦ by omega)]
    rw [eval_oddFinalQuantumStep ![true, false, true] (by decide) (by omega)]
    exact measureProb_xRegEvent_ket _ _ _
  refine ⟨by simp, ?_, by simp, h3⟩
  rw [hP2]
  exact (h2.2 ![true, false]).2

end Papers.arxiv_2206_11221
