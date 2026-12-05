module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2205_05594.BarrettCircuit
public import Papers.arxiv_2205_05594.CRTReconCircuit
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
public import Papers.arxiv_2205_05594.HamanoBlocks
public import Papers.arxiv_2205_05594.NewtonRecipCircuit
import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Hamano et al. Modular Exponentiation Circuit

This module formalizes Theorem `\label{th:circpow}` (Hamano et al. modular exponentiation circuit
in depth `O(n * (α + 1) / α)` and size `O(n^(3 + 2α) / (α log n))` for every `α > 1 / log n`) of
Section 4.5 of Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing* (`arXiv:2205.05594`,
`main.tex`, lines 803–805).

## Main definitions

* `Papers.arxiv_2205_05594.hamanoCoreCircuit`: full modular exponentiation circuit `x^y mod m`
  for `3 ≤ n`, `1 ≤ k`, `n ≤ R * k`.

## Main results

* `Papers.arxiv_2205_05594.theorem_hamano_mod_pow`: Section 4.5 Theorem (`\label{th:circpow}`,
  `main.tex:803-805`), proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 5: Full Hamano Modular Exponentiation Core Circuit -/

/-- Stage 1 of `hamanoCoreCircuit`: appends master reciprocal `qMax = ⌊2^(Lmax + 1) / m⌋` to
`(x, y, m)`. -/
private def hamanoPre1 (n k : ℕ) (hn : 3 ≤ n) :
    Circuit signature (n + n + n) ((n + n + n) + (n * 2 ^ k + 2)) :=
  (Circuit.id signature (n + n + n)).append
    ((newtonRecipCircuit n (n * 2 ^ k) hn).comp (sliceCircuit (n + n + n) (n + n) n (by omega)))

/-- Stage 2 of `hamanoCoreCircuit`: computes `x0 = x % m`, `idVal = 1 % m`, and runs `R` rounds of
`hamanoRoundsCircuit`, outputting `(y, m, qMax, idVal, state_R, table_R)`. -/
private def hamanoPre2 (n k R : ℕ) :
    Circuit signature ((n + n + n) + (n * 2 ^ k + 2))
      (((n + n) + (n * 2 ^ k + 2) + n) + ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)) :=
  let Lmax := n * 2 ^ k
  have hn_le : n ≤ Lmax := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  let W1 := (n + n + n) + (Lmax + 2)
  let xW1 := sliceCircuit W1 0 n (by omega)
  let yW1 := sliceCircuit W1 n n (by omega)
  let mW1 := sliceCircuit W1 (n + n) n (by omega)
  let qW1 := sliceCircuit W1 (n + n + n) (Lmax + 2) (by omega)
  let qnW1 := (sliceCircuit (Lmax + 2) (Lmax - n) (n + 2) (by omega)).comp qW1
  let x0C := (barrettReduceCircuit n n).comp ((xW1.append mW1).append qnW1)
  let roundsC := (hamanoRoundsCircuit n k R).comp ((x0C.append mW1).append qW1)
  let idC := (idValCircuit n).comp mW1
  (((yW1.append mW1).append qW1).append idC).append roundsC

/-- Stage 3 of `hamanoCoreCircuit`: selects active factors from `table_R` according to the bits of
`y` and folds them via `modMulTreeCircuit n (Nat.clog 2 n)`. -/
private def hamanoStage3 (n k R : ℕ) (hk : 1 ≤ k) (hRk : n ≤ R * k) :
    Circuit signature
      (((n + n) + (n * 2 ^ k + 2) + n) + ((n + n + (n * 2 ^ k + 2)) + (k * n) * R)) n :=
  let Lmax := n * 2 ^ k
  have h2k : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2n_le : 2 * n ≤ Lmax := by
    calc 2 * n = n * 2 := by ring
      _ ≤ n * 2 ^ k := Nat.mul_le_mul_left n h2k
  let Wr := n + n + (Lmax + 2)
  let idOff := (n + n) + (Lmax + 2)
  let tblOff := idOff + n + Wr
  let W2 := (idOff + n) + (Wr + (k * n) * R)
  let d := Nat.clog 2 n
  let factorCirc : Fin (2 ^ d) → Circuit signature W2 n := fun j =>
    if hj : j.val < n then
      have ht : (j.val + 1) * n ≤ (k * n) * R := by
        have h1 : (j.val + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n (lt_of_lt_of_le hj hRk)
        have h2 : R * k * n = (k * n) * R := by ring
        omega
      have hadd : (j.val + 1) * n = j.val * n + n := by ring
      (muxCircuit n).comp
        ((sliceCircuit W2 j.val 1 (by omega)).append
          ((sliceCircuit W2 (tblOff + j.val * n) n (by omega)).append
            (sliceCircuit W2 idOff n (by omega))))
    else
      sliceCircuit W2 idOff n (by omega)
  let mW2 := sliceCircuit W2 n n (by omega)
  let q2nW2 := (sliceCircuit (Lmax + 2) (Lmax - 2 * n) (2 * n + 2) (by omega)).comp
    (sliceCircuit W2 (n + n) (Lmax + 2) (by omega))
  (modMulTreeCircuit n d).comp ((mW2.append q2nW2).append (concatCircuits (2 ^ d) factorCirc))

/-- Full Hamano–Okabe–Barrett modular exponentiation circuit computing `x ^ y % m` for `n`-bit
inputs `(x, y, m)` with `3 ≤ n`, `1 ≤ k`, and `n ≤ R * k`. -/
def hamanoCoreCircuit (n k R : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hRk : n ≤ R * k) :
    Circuit signature (n + n + n) n :=
  (hamanoStage3 n k R hk hRk).comp ((hamanoPre2 n k R).comp (hamanoPre1 n k hn))

/-- Exact correctness of `hamanoCoreCircuit`: computes `bsVal x ^ bsVal y % bsVal m` for all
`n`-bit inputs `(x, y, m)` with `0 < bsVal m`. -/
theorem bsVal_eval_hamanoCoreCircuit {n k R : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hRk : n ≤ R * k)
    (x y m : BitString n) (hm : 0 < bsVal m) :
    bsVal ((hamanoCoreCircuit n k R hn hk hRk).eval interpretation
      (Fin.append (Fin.append x y) m)) = bsVal x ^ bsVal y % bsVal m := by
  set Lmax := n * 2 ^ k
  have h2k : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hn_le : n ≤ Lmax := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  have h2n_le : 2 * n ≤ Lmax := by
    calc 2 * n = n * 2 := by ring
      _ ≤ n * 2 ^ k := Nat.mul_le_mul_left n h2k
  set inp0 : BitString (n + n + n) := Fin.append (Fin.append x y) m
  have hm0 : (sliceCircuit (n + n + n) (n + n) n (by omega)).eval interpretation inp0 = m := by
    funext i; rw [eval_sliceCircuit]
    exact fin_append_right_val (Fin.append x y) m i.isLt
  set qMax : BitString (Lmax + 2) := (newtonRecipCircuit n Lmax hn).eval interpretation m
  have hqMax : bsVal qMax = 2 ^ (Lmax + 1) / bsVal m := bsVal_eval_newtonRecipCircuit hn m hm
  set W1 := (n + n + n) + (Lmax + 2)
  set inp1 : BitString W1 := Fin.append inp0 qMax
  have hpre1 : (hamanoPre1 n k hn).eval interpretation inp0 = inp1 := by
    unfold hamanoPre1
    rw [Circuit.eval_append, Circuit.eval_comp, hm0]
    have hid : (Circuit.id signature (n + n + n)).eval interpretation inp0 = inp0 := by
      simp [Circuit.id, Circuit.eval_wiring]
    rw [hid]
  have hxW1 : (sliceCircuit W1 0 n (by omega)).eval interpretation inp1 = x := by
    funext i; rw [eval_sliceCircuit]; dsimp only
    simp only [Nat.zero_add]
    exact (fin_append_left_val inp0 qMax (by omega)).trans
      ((fin_append_left_val (Fin.append x y) m (by omega)).trans (fin_append_left_val x y i.isLt))
  have hyW1 : (sliceCircuit W1 n n (by omega)).eval interpretation inp1 = y := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append inp0 qMax ⟨n + i.val, by omega⟩ = y i
    rw [fin_append_left_val inp0 qMax (by omega : n + i.val < n + n + n)]
    simp only [inp0]
    rw [fin_append_left_val (Fin.append x y) m (by omega : n + i.val < n + n),
      fin_append_right_val x y i.isLt]
  have hmW1 : (sliceCircuit W1 (n + n) n (by omega)).eval interpretation inp1 = m := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append inp0 qMax ⟨n + n + i.val, by omega⟩ = m i
    rw [fin_append_left_val inp0 qMax (by omega : n + n + i.val < n + n + n)]
    simp only [inp0]
    exact fin_append_right_val (Fin.append x y) m i.isLt
  have hqW1 : (sliceCircuit W1 (n + n + n) (Lmax + 2) (by omega)).eval interpretation inp1 =
      qMax := by
    funext i; rw [eval_sliceCircuit]
    exact fin_append_right_val inp0 qMax i.isLt
  set qn : BitString (n + 2) :=
    (sliceCircuit (Lmax + 2) (Lmax - n) (n + 2) (by omega)).eval interpretation qMax
  have hqn : bsVal qn = 2 ^ (n + 1) / bsVal m := bsVal_slice_recip hn_le qMax hqMax
  set x0 : BitString n :=
    (barrettReduceCircuit n n).eval interpretation (Fin.append (Fin.append x m) qn)
  have hx0 : bsVal x0 = bsVal x % bsVal m := bsVal_eval_barrettReduceCircuit x m qn hm hqn
  obtain ⟨curR, tblR, hrounds, _, htblR⟩ := eval_hamanoRoundsCircuit R x x0 m qMax hm hx0 hqMax
  set idV : BitString n := (idValCircuit n).eval interpretation m
  have hidV : bsVal idV = 1 % bsVal m := bsVal_eval_idValCircuit (by omega) m hm
  have hidV_lt : bsVal idV < bsVal m := by rw [hidV]; exact Nat.mod_lt 1 hm
  set Wr := n + n + (Lmax + 2)
  set idOff := (n + n) + (Lmax + 2)
  set tblOff := idOff + n + Wr
  set W2 := (idOff + n) + (Wr + (k * n) * R)
  set roundsOut : BitString (Wr + (k * n) * R) :=
    Fin.append (Fin.append (Fin.append curR m) qMax) tblR
  set inp2 : BitString W2 :=
    Fin.append (Fin.append (Fin.append (Fin.append y m) qMax) idV) roundsOut
  have hpre2_eval : (hamanoPre2 n k R).eval interpretation inp1 = inp2 := by
    unfold hamanoPre2
    dsimp only
    dsimp only [Lmax, W1] at hxW1 hyW1 hmW1 hqW1
    simp only [Circuit.eval_append, Circuit.eval_comp, hxW1, hyW1, hmW1, hqW1]
    exact congrArg (Fin.append _) hrounds
  have hmW2 : (sliceCircuit W2 n n (by omega)).eval interpretation inp2 = m := by
    funext i; rw [eval_sliceCircuit]
    change inp2 ⟨n + i.val, by omega⟩ = m i
    simp only [inp2]
    rw [fin_append_left_val _ _ (by omega : n + i.val < idOff + n),
      fin_append_left_val _ _ (by omega : n + i.val < idOff),
      fin_append_left_val _ _ (by omega : n + i.val < n + n),
      fin_append_right_val _ _ i.isLt]
  have hqW2 : (sliceCircuit W2 (n + n) (Lmax + 2) (by omega)).eval interpretation inp2 = qMax := by
    funext i; rw [eval_sliceCircuit]
    change inp2 ⟨(n + n) + i.val, by omega⟩ = qMax i
    simp only [inp2]
    rw [fin_append_left_val _ _ (by omega : (n + n) + i.val < idOff + n),
      fin_append_left_val _ _ (by omega : (n + n) + i.val < idOff),
      fin_append_right_val _ _ i.isLt]
  have hidW2 : (sliceCircuit W2 idOff n (by omega)).eval interpretation inp2 = idV := by
    funext i; rw [eval_sliceCircuit]
    change inp2 ⟨idOff + i.val, by omega⟩ = idV i
    simp only [inp2]
    rw [fin_append_left_val _ _ (by omega : idOff + i.val < idOff + n),
      fin_append_right_val _ _ i.isLt]
  have hyBit : ∀ (t : ℕ) (ht : t < n),
      (sliceCircuit W2 t 1 (by omega)).eval interpretation inp2 = fun _ => y ⟨t, ht⟩ := by
    intro t ht; funext i; fin_cases i; rw [eval_sliceCircuit]
    change inp2 ⟨t + 0, by omega⟩ = y ⟨t, ht⟩
    simp only [inp2, Nat.add_zero]
    rw [fin_append_left_val _ _ (by omega : t < idOff + n),
      fin_append_left_val _ _ (by omega : t < idOff),
      fin_append_left_val _ _ (by omega : t < n + n),
      fin_append_left_val _ _ ht]
  have htblW2 : ∀ (t : ℕ) (ht : t < n),
      (sliceCircuit W2 (tblOff + t * n) n (by
        have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n (lt_of_lt_of_le ht hRk)
        have h2 : R * k * n = (k * n) * R := by ring
        have h3 : (t + 1) * n = t * n + n := by ring
        omega)).eval interpretation inp2 =
      fun i : Fin n => tblR ⟨t * n + i.val, by
        have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n (lt_of_lt_of_le ht hRk)
        have h2 : R * k * n = (k * n) * R := by ring
        have h3 : (t + 1) * n = t * n + n := by ring
        omega⟩ := by
    intro t ht; funext i; rw [eval_sliceCircuit]; dsimp only
    have h1 : (t + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n (lt_of_lt_of_le ht hRk)
    have h2 : R * k * n = (k * n) * R := by ring
    have h3 : (t + 1) * n = t * n + n := by ring
    have hpos1 : tblOff + t * n + i.val = (idOff + n) + (Wr + (t * n + i.val)) := by omega
    rw [show (⟨tblOff + t * n + i.val, by omega⟩ : Fin W2) =
      ⟨(idOff + n) + (Wr + (t * n + i.val)), by omega⟩ from Fin.ext hpos1]
    simp only [inp2]
    rw [fin_append_right_val _ roundsOut (by omega)]
    simp only [roundsOut]
    exact fin_append_right_val _ tblR (by omega)
  set d := Nat.clog 2 n
  have hn_le_2d : n ≤ 2 ^ d := Nat.le_pow_clog (by omega) n
  set fs : Fin (2 ^ d) → BitString n := fun j =>
    if hj : j.val < n then
      if y ⟨j.val, hj⟩ then
        fun i : Fin n => tblR ⟨j.val * n + i.val, by
          have h1 : (j.val + 1) * n ≤ R * k * n := Nat.mul_le_mul_right n (lt_of_lt_of_le hj hRk)
          have h2 : R * k * n = (k * n) * R := by ring
          have h3 : (j.val + 1) * n = j.val * n + n := by ring
          omega⟩
      else idV
    else idV
  have hfs_lt : ∀ j : Fin (2 ^ d), bsVal (fs j) < bsVal m := by
    intro j
    by_cases hj : j.val < n
    · simp only [fs, hj, ↓reduceDIte]
      by_cases hy : y ⟨j.val, hj⟩ = true
      · simp only [hy, ↓reduceIte]
        rw [htblR j.val (lt_of_lt_of_le hj hRk)]
        exact Nat.mod_lt _ hm
      · simp only [hy]; exact hidV_lt
    · simp only [fs, hj, ↓reduceDIte]; exact hidV_lt
  have hfs_val : ∀ j : Fin (2 ^ d),
      bsVal (fs j) =
        if hj : j.val < n then
          (bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val)) % bsVal m
        else 1 % bsVal m := by
    intro j
    by_cases hj : j.val < n
    · simp only [fs, hj, ↓reduceDIte]
      cases hy : y ⟨j.val, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, pow_zero]
        exact hidV
      · simp only [↓reduceIte, Bool.toNat_true, one_mul]
        exact htblR j.val (lt_of_lt_of_le hj hRk)
    · simp only [fs, hj, ↓reduceDIte]; exact hidV
  have hpack_fs : packWords (fun j : Fin (2 ^ d) =>
      (if hj : j.val < n then
        (muxCircuit n).comp
          ((sliceCircuit W2 j.val 1 (by omega)).append
            ((sliceCircuit W2 (tblOff + j.val * n) n (by
                have h1 : (j.val + 1) * n ≤ R * k * n :=
                  Nat.mul_le_mul_right n (lt_of_lt_of_le hj hRk)
                have h2 : R * k * n = (k * n) * R := by ring
                have h3 : (j.val + 1) * n = j.val * n + n := by ring
                omega)).append
              (sliceCircuit W2 idOff n (by omega))))
      else sliceCircuit W2 idOff n (by omega)).eval interpretation inp2) = packWords fs := by
    congr 1; funext j
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte, Circuit.eval_comp, Circuit.eval_append, hyBit j.val hj,
        htblW2 j.val hj, hidW2, eval_muxCircuit, fs]
    · simp only [hj, ↓reduceDIte, hidW2, fs]
  unfold hamanoCoreCircuit
  rw [Circuit.eval_comp, Circuit.eval_comp, hpre1, hpre2_eval]
  unfold hamanoStage3
  dsimp only
  dsimp only [Lmax, Wr, idOff, tblOff, W2, d] at hmW2 hqW2 hpack_fs ⊢
  simp only [Circuit.eval_comp, Circuit.eval_append, eval_concatCircuits, hmW2, hqW2]
  rw [hpack_fs, bsVal_eval_modMulTreeCircuit d m _ fs hm
    (bsVal_slice_recip h2n_le qMax hqMax) hfs_lt]
  have hmod_prod : (∏ j : Fin (2 ^ d), bsVal (fs j)) % bsVal m =
      (∏ j : Fin (2 ^ d),
        if hj : j.val < n then bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val) else 1) % bsVal m := by
    have hcong : ∀ S : Finset (Fin (2 ^ d)),
        (∏ j ∈ S, bsVal (fs j)) % bsVal m =
        (∏ j ∈ S,
          if hj : j.val < n then bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val) else 1) %
          bsVal m := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.mul_mod, ihs, hfs_val a]
        by_cases hj : a.val < n
        · simp only [hj, ↓reduceDIte, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mul_mod]
        · simp only [hj, ↓reduceDIte, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mul_mod]
    exact hcong Finset.univ
  rw [hmod_prod]
  have hprod_eq : (∏ j : Fin (2 ^ d),
      if hj : j.val < n then bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val) else 1) =
      bsVal x ^ bsVal y := by
    have hsplit : (∏ j : Fin (2 ^ d),
        if hj : j.val < n then bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val) else 1) =
        ∏ j : Fin n, bsVal x ^ ((y j).toNat * 2 ^ j.val) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 ^ d) => j.val < n)]
      have hhi : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ d) => ¬ j.val < n),
          if hj : j.val < n then bsVal x ^ ((y ⟨j.val, hj⟩).toNat * 2 ^ j.val) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hhi, mul_one]
      refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hn_le_2d⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun j hj => by
          have hlt : j.val < n := (Finset.mem_filter.mp hj).2
          simp [hlt])
    rw [hsplit, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (BitString.val_equivFin_eq_sum y).symm
  rw [hprod_eq]

/-- Size bound for `hamanoCoreCircuit` when `16 ≤ n`, `1 ≤ k`, `2 ^ k ≤ 2 * n`, `1 ≤ R`. -/
theorem size_hamanoCoreCircuit_le {n k R : ℕ} (hn : 16 ≤ n) (hk : 1 ≤ k) (hRk : n ≤ R * k)
    (h2k : 2 ^ k ≤ 2 * n) (hR : 1 ≤ R) :
    (hamanoCoreCircuit n k R (by omega) hk hRk).size ≤
      200000000000000 * R * n ^ 2 * 4 ^ k + 30000 * n ^ 3 := by
  unfold hamanoCoreCircuit
  rw [Circuit.size_comp, Circuit.size_comp]
  have hs1 : (hamanoPre1 n k (by omega)).size =
      (newtonRecipCircuit n (n * 2 ^ k) (by omega)).size := by
    unfold hamanoPre1
    simp only [Circuit.size_append, Circuit.size_comp, size_sliceCircuit]
    have hid : (Circuit.id signature (n + n + n)).size = 0 := Circuit.size_wiring id
    omega
  have hs2 : (hamanoPre2 n k R).size =
      (idValCircuit n).size + (barrettReduceCircuit n n).size +
        R * (hamanoBlockCircuit n k).size := by
    unfold hamanoPre2
    dsimp only
    simp only [Circuit.size_append, Circuit.size_comp, size_sliceCircuit, size_hamanoRoundsCircuit]
    omega
  set Lmax := n * 2 ^ k
  set d := Nat.clog 2 n
  have h2d_lt : 2 ^ d ≤ 2 * n := by
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by
      intro h0; have := Nat.le_pow_clog (by omega : 1 < 2) n
      change n ≤ 2 ^ d at this; rw [h0] at this; omega)
    have hpred : 2 ^ (d - 1) < n := by
      by_contra hle
      have : d ≤ d - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hle)
      omega
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
    omega
  have hs3 : (hamanoStage3 n k R hk hRk).size ≤ (modMulTreeCircuit n d).size + 10 * n ^ 2 := by
    unfold hamanoStage3
    dsimp only
    set W2 := (n + n + (n * 2 ^ k + 2) + n) + (n + n + (n * 2 ^ k + 2) + k * n * R)
    set factorCirc : Fin (2 ^ d) → Circuit signature W2 n := fun j =>
      if hj : j.val < n then
        (muxCircuit n).comp
          ((sliceCircuit W2 j.val 1 (by omega)).append
            ((sliceCircuit W2
                (n + n + (n * 2 ^ k + 2) + n + (n + n + (n * 2 ^ k + 2)) + j.val * n) n (by
                  have h1 : (j.val + 1) * n ≤ R * k * n :=
                    Nat.mul_le_mul_right n (lt_of_lt_of_le hj hRk)
                  have h2 : R * k * n = (k * n) * R := by ring
                  have h3 : (j.val + 1) * n = j.val * n + n := by ring
                  omega)).append
              (sliceCircuit W2 (n + n + (n * 2 ^ k + 2)) n (by omega))))
      else
        sliceCircuit W2 (n + n + (n * 2 ^ k + 2)) n (by omega)
    have hfac : ∀ j : Fin (2 ^ d), (factorCirc j).size ≤ 4 * n := by
      intro j
      dsimp only [factorCirc]
      by_cases hj : j.val < n
      · simp only [hj, ↓reduceDIte, Circuit.size_comp, Circuit.size_append, size_sliceCircuit,
          size_muxCircuit]
        omega
      · simp only [hj, ↓reduceDIte, size_sliceCircuit]
        exact Nat.zero_le _
    have hsum : (∑ j : Fin (2 ^ d), (factorCirc j).size) ≤ 10 * n ^ 2 := by
      calc (∑ j : Fin (2 ^ d), (factorCirc j).size)
          ≤ ∑ _j : Fin (2 ^ d), (4 * n) := Finset.sum_le_sum fun j _ => hfac j
        _ = 2 ^ d * (4 * n) := by simp
        _ ≤ (2 * n) * (4 * n) := Nat.mul_le_mul_right (4 * n) h2d_lt
        _ = 8 * n ^ 2 := by ring
        _ ≤ 10 * n ^ 2 := by omega
    simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_concatCircuits]
    dsimp only [d, W2, factorCirc] at hsum ⊢
    omega
  rw [hs1, hs2]
  have h2k_ge : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hLmax_ge : 32 ≤ Lmax := by
    calc 32 = 16 * 2 := by norm_num
      _ ≤ n * 2 ^ k := Nat.mul_le_mul hn h2k_ge
  have hLmax_le : Lmax ≤ 2 * n ^ 2 := by
    calc Lmax = n * 2 ^ k := rfl
      _ ≤ n * (2 * n) := Nat.mul_le_mul_left n h2k
      _ = 2 * n ^ 2 := by ring
  have hLmax_sq : Lmax ^ 2 = n ^ 2 * 4 ^ k := by
    change (n * 2 ^ k) ^ 2 = n ^ 2 * 4 ^ k
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hclog_L : Nat.clog 2 (Lmax + 3) ≤ 2 * n := by
    have hle : Lmax + 3 ≤ 2 ^ (2 * n) := by
      have hm4 : ∀ m : ℕ, 16 ≤ m → 4 * m ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => omega
        | succ m ihm =>
          intro hm
          by_cases h16 : m < 16
          · have : m = 15 := by omega
            subst this; norm_num
          · have hprev := ihm (by omega)
            rw [pow_succ']; omega
      have h16m : 4 * n * (4 * n) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (hm4 n hn) (hm4 n hn)
      have h2 : 2 * n ^ 2 + 3 ≤ 2 ^ (2 * n) := by
        rw [two_mul n, pow_add]; nlinarith only [hn, h16m]
      omega
    exact Nat.clog_le_of_le_pow hle
  have hnewton : (newtonRecipCircuit n Lmax (by omega)).size ≤
      7000 * n ^ 3 + 21000 * n ^ 2 * 4 ^ k := by
    have h1 := size_newtonRecipCircuit_le n Lmax (by omega)
    have hterm1 : 1100 * Nat.clog 2 (Lmax + 3) * (n + 7) ^ 2 ≤ 7000 * n ^ 3 := by
      have h1a : (n + 7) ^ 2 ≤ 3 * n ^ 2 := by nlinarith only [hn]
      have h1b : Nat.clog 2 (Lmax + 3) * (n + 7) ^ 2 ≤ (2 * n) * (3 * n ^ 2) :=
        Nat.mul_le_mul hclog_L h1a
      nlinarith only [h1b]
    have hterm2 : 5205 * (n + Lmax + 7) ^ 2 ≤ 21000 * n ^ 2 * 4 ^ k := by
      have h2n_le : 2 * n ≤ Lmax := by
        calc 2 * n = n * 2 := by ring
          _ ≤ n * 2 ^ k := Nat.mul_le_mul_left n h2k_ge
      have h2a : n + Lmax + 7 ≤ 2 * Lmax := by omega
      have h2b : (n + Lmax + 7) ^ 2 ≤ 4 * Lmax ^ 2 := by
        calc (n + Lmax + 7) ^ 2 ≤ (2 * Lmax) ^ 2 := Nat.pow_le_pow_left h2a 2
          _ = 4 * Lmax ^ 2 := by ring
      rw [hLmax_sq] at h2b
      nlinarith only [h2b]
    omega
  have hbar0 : (barrettReduceCircuit n n).size ≤ 1000 * n ^ 2 := by
    have h := size_barrettReduceCircuit_le n n; nlinarith only [hn, h]
  have hidC : (idValCircuit n).size ≤ 50 * n ^ 2 := by
    have h := size_idValCircuit_le n; nlinarith only [hn, h]
  have htree : (modMulTreeCircuit n d).size ≤ 6000 * n ^ 3 := by
    have ht := size_modMulTreeCircuit_le n d
    have hb := size_barrettReduceCircuit_le (2 * n) n
    have hm := size_exactMulCircuit_le n
    have hstep : (barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size ≤
        3000 * n ^ 2 := by
      nlinarith only [hn, hb, hm]
    calc (modMulTreeCircuit n d).size
        ≤ 2 ^ d * ((barrettReduceCircuit (2 * n) n).size + (exactMulCircuit n).size) := ht
      _ ≤ (2 * n) * (3000 * n ^ 2) := Nat.mul_le_mul h2d_lt hstep
      _ = 6000 * n ^ 3 := by ring
  have hblk := size_hamanoBlockCircuit_le (k := k) hn
  have hRblk : R * (hamanoBlockCircuit n k).size ≤ 140000000000000 * R * n ^ 2 * 4 ^ k := by
    calc R * (hamanoBlockCircuit n k).size
        ≤ R * (140000000000000 * n ^ 2 * 4 ^ k) := Nat.mul_le_mul_left R hblk
      _ = 140000000000000 * R * n ^ 2 * 4 ^ k := by ring
  have hR1 : n ^ 2 * 4 ^ k ≤ R * n ^ 2 * 4 ^ k := by
    calc n ^ 2 * 4 ^ k = 1 * (n ^ 2 * 4 ^ k) := (one_mul _).symm
      _ ≤ R * (n ^ 2 * 4 ^ k) := Nat.mul_le_mul_right _ hR
      _ = R * n ^ 2 * 4 ^ k := by ring
  have hn2_le_n3 : n ^ 2 ≤ n ^ 3 := by nlinarith only [hn]
  dsimp only [Lmax, d] at hnewton htree hs3 ⊢
  rw [show 21000 * n ^ 2 * 4 ^ k = 21000 * (n ^ 2 * 4 ^ k) by ring] at hnewton
  rw [show 140000000000000 * R * n ^ 2 * 4 ^ k = 140000000000000 * (R * n ^ 2 * 4 ^ k) by ring]
    at hRblk
  rw [show 200000000000000 * R * n ^ 2 * 4 ^ k = 200000000000000 * (R * n ^ 2 * 4 ^ k) by ring]
  omega

/-- Depth bound for `hamanoCoreCircuit` when `16 ≤ n`, `1 ≤ k`, `2 ^ k ≤ 2 * n`. -/
theorem depth_hamanoCoreCircuit_le {n k R : ℕ} (hn : 16 ≤ n) (hk : 1 ≤ k) (hRk : n ≤ R * k)
    (h2k : 2 ^ k ≤ 2 * n) :
    (hamanoCoreCircuit n k R (by omega) hk hRk).depth ≤
      200 + 250 * (Nat.clog 2 (n + 1) + 5) ^ 2 +
        R * (162 + 116 * Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4)) := by
  set Lmax := n * 2 ^ k
  set d := Nat.clog 2 n
  set c := Nat.clog 2 (n + 1)
  have hLmax_le : Lmax ≤ 2 * n ^ 2 := by
    calc Lmax = n * 2 ^ k := rfl
      _ ≤ n * (2 * n) := Nat.mul_le_mul_left n h2k
      _ = 2 * n ^ 2 := by ring
  have hd_le : d ≤ c := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hclog_4n5 : Nat.clog 2 (4 * n + 5) ≤ c + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
    change n + 1 ≤ 2 ^ c at this
    have : 2 ^ 3 = 8 := by norm_num
    omega
  have hclog_2n5 : Nat.clog 2 (2 * n + 5) ≤ c + 3 :=
    (Nat.clog_mono_right 2 (by omega)).trans hclog_4n5
  have hclog_n2 : Nat.clog 2 (n + 2) ≤ c + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ']
    have := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
    change n + 1 ≤ 2 ^ c at this
    omega
  have hclog_L3 : Nat.clog 2 (Lmax + 3) ≤ 2 * c + 2 := by
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
    have h2 : (n + 1) ^ 2 ≤ (2 ^ c) ^ 2 := Nat.pow_le_pow_left h1 2
    rw [← pow_mul, mul_comm c 2] at h2
    rw [pow_add]
    have : 2 ^ 2 = 4 := by norm_num
    nlinarith
  have hclog_big : Nat.clog 2 (2 * (n + 2 * (Lmax + 3) + 5) + 1) ≤ 2 * c + 5 := by
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by omega : 1 < 2) (n + 1)
    have h2 : (n + 1) ^ 2 ≤ (2 ^ c) ^ 2 := Nat.pow_le_pow_left h1 2
    rw [← pow_mul, mul_comm c 2] at h2
    rw [pow_add]
    have : 2 ^ 5 = 32 := by norm_num
    nlinarith
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  have hid : (Circuit.id signature (n + n + n)).depth ≤ 0 := (Circuit.depth_wiring id).le
  have hnewt : (newtonRecipCircuit n Lmax (by omega)).depth ≤ 100 + 180 * (c + 5) ^ 2 := by
    have h1 := depth_newtonRecipCircuit_le n Lmax (by omega)
    have h2 : (Nat.clog 2 (Lmax + 3) + 1) *
        (34 + 30 * Nat.clog 2 (2 * (n + 2 * (Lmax + 3) + 5) + 1)) ≤
        (2 * c + 3) * (34 + 30 * (2 * c + 5)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hc1 : 1 ≤ c + 5 := by omega
    nlinarith
  have hbar0 : (barrettReduceCircuit n n).depth ≤ 42 + 32 * (c + 3) := by
    have := depth_barrettReduceCircuit_le n n; omega
  have hidC : (idValCircuit n).depth ≤ 12 + 2 * c := depth_idValCircuit_le n
  have hrounds : (hamanoRoundsCircuit n k R).depth ≤
      R * (162 + 116 * Nat.clog 2 (26 * primeCutoff Lmax + 4)) :=
    (depth_hamanoRoundsCircuit_le n k R).trans
      (Nat.mul_le_mul_left R (depth_hamanoBlockCircuit_le n k))
  have htree : (modMulTreeCircuit n d).depth ≤ 52 * c + 46 * c * (c + 3) := by
    have ht := depth_modMulTreeCircuit_le n d
    have hb := depth_barrettReduceCircuit_le (2 * n) n
    rw [show 2 * (2 * n) + 5 = 4 * n + 5 by ring] at hb
    have hm := depth_exactMulCircuit_le n
    have h2n1 : Nat.clog 2 (2 * n + 1) ≤ c + 3 :=
      (Nat.clog_mono_right 2 (by omega)).trans hclog_4n5
    have hstep : (barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth ≤
        52 + 46 * (c + 3) := by omega
    calc (modMulTreeCircuit n d).depth
        ≤ d * ((barrettReduceCircuit (2 * n) n).depth + (exactMulCircuit n).depth) := ht
      _ ≤ c * (52 + 46 * (c + 3)) := Nat.mul_le_mul hd_le hstep
      _ = 52 * c + 46 * c * (c + 3) := by ring
  have hd1 : (hamanoPre1 n k (by omega)).depth ≤ 100 + 180 * (c + 5) ^ 2 := by
    unfold hamanoPre1
    exact (depth_append_le_max hid (depth_comp_le_add hnewt hds)).trans (by omega)
  have hd2 : (hamanoPre2 n k R).depth ≤
      42 + 32 * (c + 3) + R * (162 + 116 * Nat.clog 2 (26 * primeCutoff Lmax + 4)) := by
    unfold hamanoPre2
    dsimp only
    refine (depth_append_le_max
      (depth_append_le_max
        (depth_append_le_max (depth_append_le_max hds hds) hds)
        (depth_comp_le_add hidC hds))
      (depth_comp_le_add hrounds
        (depth_append_le_max
          (depth_append_le_max
            (depth_comp_le_add hbar0
              (depth_append_le_max (depth_append_le_max hds hds)
                (depth_comp_le_add hds hds)))
            hds)
          hds))).trans (by omega)
  have hd3 : (hamanoStage3 n k R hk hRk).depth ≤ 3 + 52 * c + 46 * c * (c + 3) := by
    unfold hamanoStage3
    dsimp only
    refine (depth_comp_le_add htree
      (depth_append_le_max
        (depth_append_le_max hds (depth_comp_le_add hds hds))
        (depth_concatCircuits_le (D := 3) (2 ^ Nat.clog 2 n) _ fun j => by
          by_cases hj : j.val < n
          · simp only [hj, ↓reduceDIte]
            exact (depth_comp_le_add (depth_muxCircuit_le n)
              (depth_append_le_max hds (depth_append_le_max hds hds))).trans (by omega)
          · simp only [hj, ↓reduceDIte, depth_sliceCircuit]; omega))).trans (by omega)
  have hquad : 52 * c + 46 * c * (c + 3) + 32 * (c + 3) ≤ 70 * (c + 5) ^ 2 := by nlinarith
  unfold hamanoCoreCircuit
  exact (depth_comp_le_add hd3 (depth_comp_le_add hd2 hd1)).trans (by omega)

/-! ### Part 6: Real-Analysis Bounds and Theorem `\label{th:circpow}` -/

/-- For every `n ≥ 2` and `α > 0`, `α * Real.logb 2 n ≤ (n : ℝ) ^ (2 * α)`. -/
private lemma mul_logb_le_rpow {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    α * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow : (n : ℝ) ^ (2 * α) = Real.exp (2 * α * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hexp : 2 * α * Real.log (n : ℝ) ≤ Real.exp (2 * α * Real.log (n : ℝ)) := by
    have := Real.add_one_le_exp (2 * α * Real.log (n : ℝ)); linarith
  have hdiv : α * Real.logb 2 (n : ℝ) ≤ 2 * α * Real.log (n : ℝ) := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ hlog2_pos]
    have hmul : α * Real.log (n : ℝ) * 1 ≤ α * Real.log (n : ℝ) * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hα.le hlogn_nn)
    linarith
  linarith

/-- Quadratic logarithm bound `(Real.logb 2 n) ^ 2 ≤ 8 * n` for `n ≥ 1`. -/
private lemma logb_sq_le_eight_mul {n : ℕ} (hn : 1 ≤ n) :
    (Real.logb 2 (n : ℝ)) ^ 2 ≤ 8 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hsum := Real.sum_le_exp_of_nonneg hlogn_nn 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Real.exp_log hn_pos] at hsum
  norm_num [Nat.factorial] at hsum
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 2 * (n : ℝ) := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_sq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
  rw [Real.logb, div_pow, div_le_iff₀ (by positivity)]
  nlinarith

/-- Clamping `β := min α 1` only strengthens the size target when `16 ≤ n`. -/
private lemma size_target_mono_min {n : ℕ} (hn : 16 ≤ n) {α : ℝ} (hα : 0 < α) :
    (n : ℝ) ^ (3 + 2 * min α 1) / (min α 1 * Real.logb 2 (n : ℝ)) ≤
      (n : ℝ) ^ (3 + 2 * α) / (α * Real.logb 2 (n : ℝ)) := by
  by_cases hle : α ≤ 1
  · simp [min_eq_left hle]
  · push Not at hle
    rw [min_eq_right hle.le, one_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlogn_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmono := Real.log_le_log (by norm_num) h16
      have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      have hlog2 := Real.log_two_gt_d9
      linarith
    have halpha_le : α ≤ (n : ℝ) ^ (2 * (α - 1)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hexp := Real.add_one_le_exp (Real.log (n : ℝ) * (2 * (α - 1)))
      have hmul : (α - 1) ≤ Real.log (n : ℝ) * (2 * (α - 1)) := by nlinarith
      linarith
    have hsplit : (n : ℝ) ^ (3 + 2 * α) =
        (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * (n : ℝ) ^ (2 * (α - 1)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [div_le_div_iff₀ hlogb_pos (mul_pos hα hlogb_pos), hsplit]
    have hnn : 0 ≤ (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * Real.logb 2 (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hn_pos.le _) hlogb_pos.le
    calc (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * (α * Real.logb 2 (n : ℝ))
        = (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * Real.logb 2 (n : ℝ) * α := by ring
      _ ≤ (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * Real.logb 2 (n : ℝ) * (n : ℝ) ^ (2 * (α - 1)) :=
          mul_le_mul_of_nonneg_left halpha_le hnn
      _ = (n : ℝ) ^ (3 + 2 * (1 : ℝ)) * (n : ℝ) ^ (2 * (α - 1)) * Real.logb 2 (n : ℝ) := by ring

/-- **Section 4.5 Theorem (`\label{th:circpow}`, Hamano et al., `main.tex:803-805`)**:
There are absolute constants `C₁, C₂ > 0` such that for every bit-length `n ≥ 2` and every
`α > 1 / log₂ n`, there exists a fan-in-2 Boolean circuit computing `x ^ y mod m` on `n`-bit
inputs `(x, y, m)` (for all `0 < m`) with depth `≤ C₁ * n * ((α + 1) / α)` and size
`≤ C₂ * n ^ (3 + 2 * α) / (α * log₂ n)`. -/
theorem theorem_hamano_mod_pow :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, 1 / Real.logb 2 n < α →
      ∃ C : Circuit signature (n + n + n) n,
        C.FanInAtMost 2 ∧
        (∀ x y m : BitString n, 0 < bsVal m →
          bsVal (C.eval interpretation (Fin.append (Fin.append x y) m)) =
            bsVal x ^ bsVal y % bsVal m) ∧
        (C.depth : ℝ) ≤ C₁ * ((n : ℝ) * ((α + 1) / α)) ∧
        (C.size : ℝ) ≤ C₂ * ((n : ℝ) ^ (3 + 2 * α) / (α * Real.logb 2 n)) := by
  refine ⟨1000000, 20000000000000000, by norm_num, by norm_num, fun n hn α hα => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num)] at hmono
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hlogb_pos) hα
  by_cases hn16 : n < 16
  · -- Small bit-lengths `2 ≤ n < 16`: direct truth-table circuit `lutCircuit (n + n + n) n`.
    let f : BitString (n + n + n) → BitString n := fun inp =>
      let x := (sliceCircuit (n + n + n) 0 n (by omega)).eval interpretation inp
      let y := (sliceCircuit (n + n + n) n n (by omega)).eval interpretation inp
      let m := (sliceCircuit (n + n + n) (n + n) n (by omega)).eval interpretation inp
      natToBits n (bsVal x ^ bsVal y % bsVal m)
    refine ⟨lutCircuit (n + n + n) n f, Circuit.fanInAtMost_two _, ?_, ?_, ?_⟩
    · intro x y m hm
      rw [eval_lutCircuit]
      dsimp only [f]
      have hx : (sliceCircuit (n + n + n) 0 n (by omega)).eval interpretation
          (Fin.append (Fin.append x y) m) = x := by
        funext i; rw [eval_sliceCircuit]; dsimp only
        simp only [Nat.zero_add]
        exact (fin_append_left_val (Fin.append x y) m (by omega)).trans
          (fin_append_left_val x y i.isLt)
      have hy : (sliceCircuit (n + n + n) n n (by omega)).eval interpretation
          (Fin.append (Fin.append x y) m) = y := by
        funext i; rw [eval_sliceCircuit]
        change Fin.append (Fin.append x y) m ⟨n + i.val, by omega⟩ = y i
        rw [fin_append_left_val (Fin.append x y) m (by omega : n + i.val < n + n),
          fin_append_right_val x y i.isLt]
      have hmS : (sliceCircuit (n + n + n) (n + n) n (by omega)).eval interpretation
          (Fin.append (Fin.append x y) m) = m := by
        funext i; rw [eval_sliceCircuit]
        exact fin_append_right_val (Fin.append x y) m i.isLt
      rw [hx, hy, hmS]
      exact bsVal_natToBits_of_lt ((Nat.mod_lt _ hm).trans (BitString.equivFin n m).isLt)
    · have hd : ((lutCircuit (n + n + n) n f).depth : ℝ) ≤ 3 * ((n + n + n : ℕ) : ℝ) + 2 := by
        exact_mod_cast depth_lutCircuit_le (n + n + n) n f
      have h1 : (1 : ℝ) ≤ (α + 1) / α := by
        rw [le_div_iff₀ hα_pos]; linarith
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hprod : (n : ℝ) ≤ (n : ℝ) * ((α + 1) / α) := by nlinarith
      push_cast at hd
      linarith
    · have hs_nat : (lutCircuit (n + n + n) n f).size ≤ 2 ^ 50 := by
        have h1 := size_lutCircuit_le (n + n + n) n f
        have h2 : n + 4 ≤ 19 := by omega
        have h3 : 2 ^ (n + n + n) ≤ 2 ^ 45 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : (n + 4) * 2 ^ (n + n + n) ≤ 19 * 2 ^ 45 := Nat.mul_le_mul h2 h3
        have h5 : 19 * 2 ^ 45 + 15 ≤ 2 ^ 50 := by norm_num
        omega
      have hs : ((lutCircuit (n + n + n) n f).size : ℝ) ≤ (2 : ℝ) ^ 50 := by
        exact_mod_cast hs_nat
      have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * α) / (α * Real.logb 2 (n : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hα_pos hlogb_pos), one_mul]
        exact mul_logb_le_rpow hn hα_pos
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc (1 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
      have htarget : (1 : ℝ) ≤ (n : ℝ) ^ (3 + 2 * α) / (α * Real.logb 2 (n : ℝ)) := by
        rw [Real.rpow_add hn_pos, mul_div_assoc]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (n : ℝ) ^ (3 : ℝ) * ((n : ℝ) ^ (2 * α) / (α * Real.logb 2 (n : ℝ))) :=
              mul_le_mul hn3 hrpow_ge1 (by norm_num) (Real.rpow_nonneg hn_pos.le _)
      have h250 : (2 : ℝ) ^ 50 ≤ 20000000000000000 := by norm_num
      nlinarith
  · -- Main regime `16 ≤ n`: clamp `β = min α 1`, choose `k = ⌈β log₂ n⌉` and `R = ⌈n / k⌉`.
    have hn16' : 16 ≤ n := by omega
    have hlogb_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn16')
      have h16eq : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      linarith
    set β := min α 1
    have hβ_gt : 1 / Real.logb 2 (n : ℝ) < β := lt_min hα (by rw [div_lt_one hlogb_pos]; linarith)
    have hβ_pos : 0 < β := lt_trans (div_pos one_pos hlogb_pos) hβ_gt
    have hβ_le1 : β ≤ 1 := min_le_right α 1
    have hβ_logb_gt1 : 1 < β * Real.logb 2 (n : ℝ) := by
      rwa [div_lt_iff₀ hlogb_pos] at hβ_gt
    set k := Nat.ceil (β * Real.logb 2 (n : ℝ))
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hle : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      have := Nat.le_ceil (β * Real.logb 2 (n : ℝ))
      linarith
    have hk_ge1 : 1 ≤ k := by omega
    have hk_lt : (k : ℝ) < β * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2k_rpow : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ β := by
      have h1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [h1]
      calc (2 : ℝ) ^ (k : ℝ)
          ≤ (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lt.le
        _ = (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ = 2 * ((2 : ℝ) ^ (Real.logb 2 (n : ℝ))) ^ β := by
            rw [Real.rpow_one, mul_comm β, Real.rpow_mul (by norm_num)]; ring
        _ = 2 * (n : ℝ) ^ β := by rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    have h2k_le : 2 ^ k ≤ 2 * n := by
      have hnb : (n : ℝ) ^ β ≤ (n : ℝ) := by
        calc (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hβ_le1
          _ = (n : ℝ) := Real.rpow_one _
      have hR_le : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast hR_le
    have h4k_rpow : ((4 ^ k : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 * β) := by
      have h4eq : ((4 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
      rw [h4eq]
      calc ((2 ^ k : ℕ) : ℝ) ^ 2
          ≤ (2 * (n : ℝ) ^ β) ^ 2 := pow_le_pow_left₀ (by positivity) h2k_rpow 2
        _ = 4 * ((n : ℝ) ^ β) ^ (2 : ℕ) := by ring
        _ = 4 * ((n : ℝ) ^ β) ^ ((2 : ℕ) : ℝ) := by rw [← Real.rpow_natCast]
        _ = 4 * (n : ℝ) ^ (2 * β) := by
            rw [Nat.cast_ofNat, ← Real.rpow_mul hn_pos.le, mul_comm β 2]
    set R := (n + k - 1) / k
    have hR_ge1 : 1 ≤ R := Nat.div_pos (by omega) (by omega)
    have hRk : n ≤ R * k := by
      have hdm := Nat.div_add_mod (n + k - 1) k
      have hmod_lt : (n + k - 1) % k < k := Nat.mod_lt _ (by omega)
      change k * R + (n + k - 1) % k = n + k - 1 at hdm
      rw [mul_comm] at hdm
      omega
    have hlogb_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
      have hlt : (n : ℝ) < (2 : ℝ) ^ (n : ℕ) := by exact_mod_cast Nat.lt_two_pow_self
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hlt.le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hR_le : (R : ℝ) ≤ 2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ)) := by
      have hRnat : R * k ≤ n + k := by
        have hdm := Nat.div_add_mod (n + k - 1) k
        change k * R + (n + k - 1) % k = n + k - 1 at hdm
        rw [mul_comm] at hdm; omega
      have hRreal : (R : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hRnat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : (R : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
        have hdiv : (n : ℝ) / (k : ℝ) + 1 = ((n : ℝ) + (k : ℝ)) / (k : ℝ) := by
          field_simp [hk_pos.ne']
        rw [hdiv, le_div_iff₀ hk_pos]; linarith
      have hk_ge_bl : β * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (β * Real.logb 2 (n : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (mul_pos hβ_pos hlogb_pos) hk_ge_bl
      have h3 : (1 : ℝ) ≤ (n : ℝ) / (β * Real.logb 2 (n : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hβ_pos hlogb_pos), one_mul]
        calc β * Real.logb 2 (n : ℝ) ≤ 1 * (n : ℝ) :=
              mul_le_mul hβ_le1 hlogb_le_n hlogb_pos.le zero_le_one
          _ = (n : ℝ) := one_mul _
      have htwo : 2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ)) =
          (n : ℝ) / (β * Real.logb 2 (n : ℝ)) + (n : ℝ) / (β * Real.logb 2 (n : ℝ)) := by ring
      linarith
    refine ⟨hamanoCoreCircuit n k R (by omega) hk_ge1 hRk, Circuit.fanInAtMost_two _,
      bsVal_eval_hamanoCoreCircuit (by omega) hk_ge1 hRk, ?_, ?_⟩
    · -- Depth bound: `≤ 10^6 * n * ((α + 1) / α)`.
      have hd_nat := depth_hamanoCoreCircuit_le hn16' hk_ge1 hRk h2k_le
      have hclog_n1 : (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) :=
        clog_add_one_le_two_logb hn
      have hclog_n1_5 : ((Nat.clog 2 (n + 1) : ℝ) + 5) ^ 2 ≤ 16 * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have h1 : (Nat.clog 2 (n + 1) : ℝ) + 5 ≤ 4 * Real.logb 2 (n : ℝ) := by linarith
        nlinarith
      have hquad_n : ((Nat.clog 2 (n + 1) : ℝ) + 5) ^ 2 ≤ 128 * (n : ℝ) :=
        hclog_n1_5.trans (by have := logb_sq_le_eight_mul (by omega : 1 ≤ n); linarith)
      have hLmax_le : n * 2 ^ k ≤ 2 * n ^ 2 := by
        calc n * 2 ^ k ≤ n * (2 * n) := Nat.mul_le_mul_left n h2k_le
          _ = 2 * n ^ 2 := by ring
      have hclog_B : (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ) ≤
          10 * Real.logb 2 (n : ℝ) := by
        have hB_le : 26 * primeCutoff (n * 2 ^ k) + 4 ≤ 2 ^ 24 * n ^ 2 := by
          rw [primeCutoff_eq]
          have : 2 ^ 24 = 16777216 := by norm_num
          have : 256 ≤ n ^ 2 := by nlinarith
          nlinarith
        have h1 : Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) ≤ 24 + 2 * Nat.clog 2 (n + 1) := by
          refine (Nat.clog_mono_right 2 hB_le).trans (Nat.clog_le_of_le_pow ?_)
          have hc : n ≤ 2 ^ Nat.clog 2 (n + 1) := by
            have := Nat.le_pow_clog (by omega : 1 < 2) (n + 1); omega
          have hc2 : n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (n + 1)) := by
            calc n ^ 2 ≤ (2 ^ Nat.clog 2 (n + 1)) ^ 2 := Nat.pow_le_pow_left hc 2
              _ = 2 ^ (2 * Nat.clog 2 (n + 1)) := by rw [← pow_mul, mul_comm]
          rw [pow_add]
          exact Nat.mul_le_mul_left _ hc2
        have h1R : (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ) ≤
            24 + 2 * (Nat.clog 2 (n + 1) : ℝ) := by exact_mod_cast h1
        linarith
      have hR_term : (R : ℝ) * (162 + 116 * (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ)) ≤
          2500 * ((n : ℝ) / β) := by
        have hfac : 162 + 116 * (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ) ≤
            1250 * Real.logb 2 (n : ℝ) := by linarith
        calc (R : ℝ) * (162 + 116 * (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ))
            ≤ (2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ))) * (1250 * Real.logb 2 (n : ℝ)) :=
              mul_le_mul hR_le hfac (by positivity) (by positivity)
          _ = 2500 * ((n : ℝ) / β) := by field_simp [hlogb_pos.ne', hβ_pos.ne']; ring
      have hd_real : ((hamanoCoreCircuit n k R (by omega) hk_ge1 hRk).depth : ℝ) ≤
          200 + 250 * ((Nat.clog 2 (n + 1) : ℝ) + 5) ^ 2 +
          (R : ℝ) * (162 + 116 * (Nat.clog 2 (26 * primeCutoff (n * 2 ^ k) + 4) : ℝ)) := by
        exact_mod_cast hd_nat
      have hβ_ratio : (β + 1) / β ≤ 2 * ((α + 1) / α) := by
        by_cases hα1 : α ≤ 1
        · have hbe : β = α := min_eq_left hα1
          rw [hbe]
          have : 0 ≤ (α + 1) / α := by positivity
          linarith
        · push Not at hα1
          have hbe : β = 1 := min_eq_right hα1.le
          rw [hbe]
          have : (1 : ℝ) ≤ (α + 1) / α := by rw [le_div_iff₀ hα_pos]; linarith
          linarith
      have hn_le_ratio : (n : ℝ) ≤ (n : ℝ) * ((β + 1) / β) := by
        have : (1 : ℝ) ≤ (β + 1) / β := by rw [le_div_iff₀ hβ_pos]; linarith
        nlinarith
      have hdiv_le_ratio : (n : ℝ) / β ≤ (n : ℝ) * ((β + 1) / β) := by
        have : 1 / β ≤ (β + 1) / β := div_le_div_of_nonneg_right (by linarith) hβ_pos.le
        calc (n : ℝ) / β = (n : ℝ) * (1 / β) := by ring
          _ ≤ (n : ℝ) * ((β + 1) / β) := mul_le_mul_of_nonneg_left this hn_pos.le
      have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16'
      have hβ_bound : ((hamanoCoreCircuit n k R (by omega) hk_ge1 hRk).depth : ℝ) ≤
          40000 * ((n : ℝ) * ((β + 1) / β)) := by linarith
      have hfinal : 40000 * ((n : ℝ) * ((β + 1) / β)) ≤ 1000000 * ((n : ℝ) * ((α + 1) / α)) := by
        have := mul_le_mul_of_nonneg_left hβ_ratio hn_pos.le
        linarith
      exact hβ_bound.trans hfinal
    · -- Size bound: `≤ 2 * 10^16 * n ^ (3 + 2 * α) / (α * log₂ n)`.
      have hs_nat := size_hamanoCoreCircuit_le hn16' hk_ge1 hRk h2k_le hR_ge1
      have hs_real : ((hamanoCoreCircuit n k R (by omega) hk_ge1 hRk).size : ℝ) ≤
          200000000000000 * (R : ℝ) * (n : ℝ) ^ 2 * ((4 ^ k : ℕ) : ℝ) + 30000 * (n : ℝ) ^ 3 := by
        exact_mod_cast hs_nat
      have htarget_eq : (n : ℝ) ^ (3 + 2 * β) = (n : ℝ) ^ 3 * (n : ℝ) ^ (2 * β) := by
        rw [Real.rpow_add hn_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hterm1 : (R : ℝ) * (n : ℝ) ^ 2 * ((4 ^ k : ℕ) : ℝ) ≤
          8 * ((n : ℝ) ^ (3 + 2 * β) / (β * Real.logb 2 (n : ℝ))) := by
        have hstep1 : (R : ℝ) * (n : ℝ) ^ 2 * ((4 ^ k : ℕ) : ℝ) ≤
            (2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ))) * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ (2 * β)) := by
          have ha : (R : ℝ) * (n : ℝ) ^ 2 ≤
              (2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ))) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hR_le (by positivity)
          exact mul_le_mul ha h4k_rpow (by positivity) (by positivity)
        calc (R : ℝ) * (n : ℝ) ^ 2 * ((4 ^ k : ℕ) : ℝ)
            ≤ (2 * (n : ℝ) / (β * Real.logb 2 (n : ℝ))) * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ (2 * β)) :=
              hstep1
          _ = 8 * ((n : ℝ) ^ 3 * (n : ℝ) ^ (2 * β) / (β * Real.logb 2 (n : ℝ))) := by ring
          _ = 8 * ((n : ℝ) ^ (3 + 2 * β) / (β * Real.logb 2 (n : ℝ))) := by rw [← htarget_eq]
      have hterm2 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 + 2 * β) / (β * Real.logb 2 (n : ℝ)) := by
        rw [htarget_eq, mul_div_assoc]
        have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * β) / (β * Real.logb 2 (n : ℝ)) := by
          rw [le_div_iff₀ (mul_pos hβ_pos hlogb_pos), one_mul]
          exact mul_logb_le_rpow hn hβ_pos
        calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ (2 * β) / (β * Real.logb 2 (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hβ_size : ((hamanoCoreCircuit n k R (by omega) hk_ge1 hRk).size : ℝ) ≤
          20000000000000000 * ((n : ℝ) ^ (3 + 2 * β) / (β * Real.logb 2 (n : ℝ))) := by
        linarith
      exact hβ_size.trans
        (mul_le_mul_of_nonneg_left (size_target_mono_min hn16' hα_pos) (by norm_num))

/-! ### Part 7: Unconditional Non-Vacuity Witness for Section 4.5 -/

/-- Non-vacuity witness confirming the hypotheses of `theorem_hamano_mod_pow` are inhabited on an
intended non-degenerate input (`n = 4`, `α = 1 > 1 / log₂ 4 = 1 / 2`) with `3 ^ 5 % 7 = 5`. -/
theorem theorem_hamano_mod_pow_nonvacuous :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ α : ℝ, 1 / Real.logb 2 n < α ∧
      ∃ x y m : BitString n, 0 < bsVal m ∧ bsVal x ^ bsVal y % bsVal m = 5 := by
  refine ⟨4, by omega, 1, ?_, natToBits 4 3, natToBits 4 5, natToBits 4 7, ?_, ?_⟩
  · have h4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [h4]; norm_num
  · rw [bsVal_natToBits_of_lt (by norm_num : 7 < 2 ^ 4)]; norm_num
  · rw [bsVal_natToBits_of_lt (by norm_num : 3 < 2 ^ 4),
      bsVal_natToBits_of_lt (by norm_num : 5 < 2 ^ 4),
      bsVal_natToBits_of_lt (by norm_num : 7 < 2 ^ 4)]
    norm_num

end Papers.arxiv_2205_05594
