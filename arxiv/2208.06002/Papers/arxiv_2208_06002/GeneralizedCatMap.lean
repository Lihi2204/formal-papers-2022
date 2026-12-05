module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Emon Hossain, Mahmudul
   Hasan, "A review of cryptosystems based on multi layer chaotic mappings", arXiv:2208.06002,
   https://arxiv.org/abs/2208.06002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06002.Defs

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Minimal Periods of the Generalized Cat Map (Theorem 2, `arXiv:2208.06002`)

Formalizes Theorem 2 (Section 6.2.1, `main.tex:240-251`) of Awnon Bhowmik, Emon Hossain,
and Mahmudul Hasan, *"A review of cryptosystems based on multi layer chaotic mappings"*
(`arXiv:2208.06002`), proving all six exact minimal-period formulas for the generalized
cat map `G_{a,b} = [[1, a], [b, 1 + a*b]]` modulo `N` unconditionally under standard Lean axioms.

## Main results

- `Papers.arxiv_2208_06002.genCatMatrixZMod_add_inv`,
  `Papers.arxiv_2208_06002.genCatMatrixZMod_sq`: trace and Cayley–Hamilton identities
  `G + G⁻¹ = (2 + ab)I` and `G² = (2 + ab)G - I`.
- `Papers.arxiv_2208_06002.theorem2_case1` (and sharper `theorem2_case1_of_one_lt_mul`):
  for `N = ab + 1` (`a, b ≥ 1`, `a ≠ 1`, `b ≠ 1`), `Γ(N) = 6`.
- `Papers.arxiv_2208_06002.theorem2_case2`: for `N = ab + 2` (`a, b ≥ 1`), `Γ(N) = 4`.
- `Papers.arxiv_2208_06002.theorem2_case3`: for `N = ab + 3` (`a, b ≥ 1`), `Γ(N) = 3`.
- `Papers.arxiv_2208_06002.theorem2_case4`:
  for `N = a²b² + 5ab + 5` (`a, b ≥ 1`), `Γ(N) = 5`.
- `Papers.arxiv_2208_06002.theorem2_case5`:
  for `N = a³b³ + 7a²b² + 14ab + 7` (`a, b ≥ 1`), `Γ(N) = 7`.
- `Papers.arxiv_2208_06002.theorem2_case6`:
  for `N = a²b² + 4ab + 2` (`a, b ≥ 1`), `Γ(N) = 8`.
- `Papers.arxiv_2208_06002.theorem2_generalized_cat_map`: combined statement of all six
  parts of Theorem 2 (`main.tex:240-251`).
-/

public section

namespace Papers.arxiv_2208_06002

/-! ### Trace and Cayley–Hamilton Identities for `G_{a,b}` -/

/-- Trace identity `G_{a,b} + G_{a,b}⁻¹ = (2 + ab) • I` in `Matrix (Fin 2) (Fin 2) (ZMod N)`. -/
theorem genCatMatrixZMod_add_inv (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N + genCatMatrixInvZMod a b N =
      ((2 + a * b : ℤ) : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Cayley–Hamilton identity `G_{a,b}² = (2 + ab) • G_{a,b} - I` modulo `N`. -/
theorem genCatMatrixZMod_sq (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N ^ 2 =
      ((2 + a * b : ℤ) : ZMod N) • genCatMatrixZMod a b N - 1 := by
  have h := congrArg (genCatMatrixZMod a b N * ·) (genCatMatrixZMod_add_inv a b N)
  rw [mul_add, ← pow_two, genCatMatrixZMod_mul_inv, mul_smul_comm, mul_one] at h
  exact eq_sub_of_add_eq h

/-- Second-order reciprocal power sum `G² + G⁻² = (a²b² + 4ab + 2) • I` modulo `N`. -/
theorem genCatMatrixZMod_sq_add_inv_sq (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N ^ 2 + genCatMatrixInvZMod a b N ^ 2 =
      ((a ^ 2 * b ^ 2 + 4 * a * b + 2 : ℤ) : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  set G := genCatMatrixZMod a b N
  set H := genCatMatrixInvZMod a b N
  have hGH : G * H = 1 := genCatMatrixZMod_mul_inv a b N
  have hHG : H * G = 1 := genCatMatrixInvZMod_mul a b N
  have hsum : G + H = ((2 + a * b : ℤ) : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) :=
    genCatMatrixZMod_add_inv a b N
  have hsq : (G + H) ^ 2 = G ^ 2 + 2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) + H ^ 2 := by
    rw [pow_two, add_mul, mul_add, mul_add, hGH, hHG, ← pow_two, ← pow_two, two_smul]
    abel
  have hsq' : (G + H) ^ 2 =
      (((2 + a * b : ℤ) : ZMod N) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [hsum, pow_two, smul_mul_smul_comm, mul_one, ← pow_two]
  have hEq : G ^ 2 + H ^ 2 =
      ((((2 + a * b : ℤ) : ZMod N) ^ 2) - 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [sub_smul, show (2 : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) by simp [two_smul]]
    have hcomb : G ^ 2 + 2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) + H ^ 2 =
        (((2 + a * b : ℤ) : ZMod N) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
      rw [← hsq, hsq']
    exact eq_sub_of_add_eq (by rw [← hcomb]; abel)
  rw [hEq]
  congr 1
  push_cast
  ring

/-- Third-order reciprocal power sum
`G³ + G⁻³ = ((2 + ab)³ - 3(2 + ab)) • I` modulo `N`. -/
theorem genCatMatrixZMod_cube_add_inv_cube (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N ^ 3 + genCatMatrixInvZMod a b N ^ 3 =
      ((((2 + a * b : ℤ) : ZMod N) ^ 3 - 3 * ((2 + a * b : ℤ) : ZMod N))) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  set G := genCatMatrixZMod a b N
  set H := genCatMatrixInvZMod a b N
  set t : ZMod N := ((2 + a * b : ℤ) : ZMod N)
  have hGH : G * H = 1 := genCatMatrixZMod_mul_inv a b N
  have hHG : H * G = 1 := genCatMatrixInvZMod_mul a b N
  have h1 : G + H = t • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) :=
    genCatMatrixZMod_add_inv a b N
  have h2 : G ^ 2 + H ^ 2 = (t ^ 2 - 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [genCatMatrixZMod_sq_add_inv_sq]
    congr 1
    simp only [t]
    push_cast
    ring
  have hmul : (G + H) * (G ^ 2 + H ^ 2) = (G ^ 3 + H ^ 3) + (G + H) := by
    have hHG2 : H * G ^ 2 = G := by rw [pow_two, ← mul_assoc, hHG, one_mul]
    have hGH2 : G * H ^ 2 = H := by rw [pow_two, ← mul_assoc, hGH, one_mul]
    rw [add_mul, mul_add, mul_add, ← pow_succ', hGH2, hHG2, ← pow_succ']
    abel
  have hmul' : (G + H) * (G ^ 2 + H ^ 2) =
      (t * (t ^ 2 - 2)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [h1, h2, smul_mul_smul_comm, mul_one]
  have h3 : G ^ 3 + H ^ 3 = (t * (t ^ 2 - 2) - t) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [sub_smul, ← h1, ← hmul', hmul, add_sub_cancel_right]
  rw [h3]
  congr 1
  ring

/-! ### Helper Lemmas for Lower-Order Non-Triviality -/

private theorem zmod_two_ne_zero {N : ℕ} (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h)
  have hle : N ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem neg_one_ne_one_mat {N : ℕ} (hN : 3 ≤ N) :
    (-1 : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  have h2 : (2 : ZMod N) = 0 := by linear_combination -h00
  exact zmod_two_ne_zero hN h2

private theorem genCatMatrixZMod_ne_one_of_not_dvd {a b N : ℕ}
    (hndvd : ¬ N ∣ a * b) :
    genCatMatrixZMod (a : ℤ) (b : ℤ) N ≠ 1 := by
  intro h
  have h11 := congrArg (fun M ↦ M 1 1) h
  simp only [genCatMatrixZMod_apply, genCatMatrix_11, Matrix.one_apply_eq] at h11
  have hab : ((a * b : ℕ) : ZMod N) = 0 := by
    have h11' : (1 : ZMod N) + ((a * b : ℕ) : ZMod N) = 1 := by
      simpa [Nat.cast_mul] using h11
    exact add_left_cancel (h11'.trans (add_zero (1 : ZMod N)).symm)
  exact hndvd ((ZMod.natCast_eq_zero_iff (a * b) N).mp hab)

/-! ### Theorem 2: All Six Exact Minimal-Period Cases (`main.tex:240-251`) -/

/-- Sharp version of Theorem 2(1): if `N = ab + 1` with `1 < ab`
(in particular whenever `a, b ≥ 1`, `a ≠ 1`, and `b ≠ 1`), then `Γ(N) = 6`. -/
theorem theorem2_case1_of_one_lt_mul {a b : ℕ} (hab : 1 < a * b) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 1) = 6 := by
  set N := a * b + 1 with hNdef
  have hN : 3 ≤ N := by omega
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  have hNzero : (a : ZMod N) * (b : ZMod N) + 1 = 0 := by
    have h : ((a * b + 1 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    push_cast at h
    exact h
  have ht : ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N) = 1 := by
    push_cast
    linear_combination hNzero
  have hG2 : G ^ 2 = G - 1 := by
    rw [genCatMatrixZMod_sq, ht, one_smul]
  have hG3 : G ^ 3 = -1 := by
    calc G ^ 3 = G * G ^ 2 := by rw [pow_succ']
      _ = G * (G - 1) := by rw [hG2]
      _ = G ^ 2 - G := by rw [mul_sub, mul_one, ← pow_two]
      _ = (G - 1) - G := by rw [hG2]
      _ = -1 := by abel
  have hG6 : G ^ 6 = 1 := by
    calc G ^ 6 = (G ^ 3) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hG3]
      _ = 1 := by norm_num
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 6 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 6).mpr hG6
  have hne3 : G ^ 3 ≠ 1 := by
    rw [hG3]
    exact neg_one_ne_one_mat hN
  have hne2 : G ^ 2 ≠ 1 := by
    intro h
    rw [hG2] at h
    have hGeq : G = 2 := by
      have h' := congrArg (· + (1 : Matrix (Fin 2) (Fin 2) (ZMod N))) h
      simpa [sub_add_cancel, one_add_one_eq_two] using h'
    have h00 := congrArg (fun M ↦ M 0 0) hGeq
    simp only [G, genCatMatrixZMod_apply, genCatMatrix_00, Int.cast_one,
      Matrix.ofNat_apply, ↓reduceIte, Nat.cast_ofNat] at h00
    have h10 : (1 : ZMod N) = 0 := by linear_combination -h00
    have hN1 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10)
    have : N ≤ 1 := Nat.le_of_dvd (by omega) hN1
    omega
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · have h1 : G = 1 := by simpa using hpow_m
    exact False.elim (hne2 (by rw [h1, one_pow]))
  · exact False.elim (hne2 hpow_m)
  · exact False.elim (hne3 hpow_m)
  · omega
  · omega
  · rfl

/-- Theorem 2(1) (`main.tex:244`): if `N = ab + 1` with `a, b ≥ 1`, `a ≠ 1`, and `b ≠ 1`,
then `Γ(N) = 6`. -/
theorem theorem2_case1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 1) = 6 :=
  theorem2_case1_of_one_lt_mul (by
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    nlinarith)

/-- Theorem 2(2) (`main.tex:245`): if `N = ab + 2` (`a, b ≥ 1`), then `Γ(N) = 4`. -/
theorem theorem2_case2 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 2) = 4 := by
  set N := a * b + 2 with hNdef
  have hN : 3 ≤ N := by
    have : 1 ≤ a * b := Nat.mul_pos ha hb
    omega
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  have hNzero : (a : ZMod N) * (b : ZMod N) + 2 = 0 := by
    have h : ((a * b + 2 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    push_cast at h
    exact h
  have ht : ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N) = 0 := by
    push_cast
    linear_combination hNzero
  have hG2 : G ^ 2 = -1 := by
    rw [genCatMatrixZMod_sq, ht, zero_smul, zero_sub]
  have hG4 : G ^ 4 = 1 := by
    calc G ^ 4 = (G ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hG2]
      _ = 1 := by norm_num
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 4 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 4).mpr hG4
  have hne2 : G ^ 2 ≠ 1 := by
    rw [hG2]
    exact neg_one_ne_one_mat hN
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · have h1 : G = 1 := by simpa using hpow_m
    exact False.elim (hne2 (by rw [h1, one_pow]))
  · exact False.elim (hne2 hpow_m)
  · omega
  · rfl

/-- Theorem 2(3) (`main.tex:246`): if `N = ab + 3` (`a, b ≥ 1`), then `Γ(N) = 3`. -/
theorem theorem2_case3 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 3) = 3 := by
  set N := a * b + 3 with hNdef
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  have hNzero : (a : ZMod N) * (b : ZMod N) + 3 = 0 := by
    have h : ((a * b + 3 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    push_cast at h
    exact h
  have ht : ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N) = -1 := by
    push_cast
    linear_combination hNzero
  have hG2 : G ^ 2 = -G - 1 := by
    rw [genCatMatrixZMod_sq, ht, neg_one_smul]
  have hG3 : G ^ 3 = 1 := by
    calc G ^ 3 = G * G ^ 2 := by rw [pow_succ']
      _ = G * (-G - 1) := by rw [hG2]
      _ = -(G ^ 2) - G := by rw [mul_sub, mul_neg, mul_one, ← pow_two]
      _ = -(-G - 1) - G := by rw [hG2]
      _ = 1 := by abel
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 3 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 3).mpr hG3
  have hne1 : G ≠ 1 := genCatMatrixZMod_ne_one_of_not_dvd (by
    intro h
    have hle : N ≤ a * b := Nat.le_of_dvd hab_pos h
    omega)
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 3 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · exact False.elim (hne1 (by simpa using hpow_m))
  · omega
  · rfl

/-- Theorem 2(4) (`main.tex:247`): if `N = a²b² + 5ab + 5` (`a, b ≥ 1`), then `Γ(N) = 5`. -/
theorem theorem2_case4 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a ^ 2 * b ^ 2 + 5 * a * b + 5) = 5 := by
  set N := a ^ 2 * b ^ 2 + 5 * a * b + 5 with hNdef
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  set H := genCatMatrixInvZMod (a : ℤ) (b : ℤ) N
  have hGH : G * H = 1 := genCatMatrixZMod_mul_inv (a : ℤ) (b : ℤ) N
  have hsum : G ^ 2 + G + 1 + H + H ^ 2 = 0 := by
    have h1 := genCatMatrixZMod_add_inv (a : ℤ) (b : ℤ) N
    have h2 := genCatMatrixZMod_sq_add_inv_sq (a : ℤ) (b : ℤ) N
    have hcomb : G ^ 2 + G + 1 + H + H ^ 2 = (G ^ 2 + H ^ 2) + (G + H) + 1 := by abel
    rw [hcomb, h2, h1]
    have hNzero :
        (a : ZMod N) ^ 2 * (b : ZMod N) ^ 2 + 5 * (a : ZMod N) * (b : ZMod N) + 5 = 0 := by
      have h : ((a ^ 2 * b ^ 2 + 5 * a * b + 5 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
      push_cast at h
      exact h
    have hcoeff : (((a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 2 : ℤ) : ZMod N) +
        ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N) + 1 = 0 := by
      push_cast
      linear_combination hNzero
    calc _ = ((((a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 2 : ℤ) : ZMod N) +
              ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N) + 1) •
              (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
            simp only [add_smul, one_smul]
      _ = 0 := by rw [hcoeff, zero_smul]
  have hpoly : G ^ 4 + G ^ 3 + G ^ 2 + G + 1 = 0 := by
    have h := congrArg (G ^ 2 * ·) hsum
    rw [mul_zero] at h
    have hG2H : G ^ 2 * H = G := by rw [pow_two, mul_assoc, hGH, mul_one]
    have hG2H2 : G ^ 2 * H ^ 2 = 1 := by
      rw [pow_two, pow_two, mul_assoc, ← mul_assoc G H H, hGH, one_mul, hGH]
    have hexp : G ^ 2 * (G ^ 2 + G + 1 + H + H ^ 2) = G ^ 4 + G ^ 3 + G ^ 2 + G + 1 := by
      calc G ^ 2 * (G ^ 2 + G + 1 + H + H ^ 2)
          = G ^ 2 * G ^ 2 + G ^ 2 * G + G ^ 2 * 1 + G ^ 2 * H + G ^ 2 * H ^ 2 := by noncomm_ring
        _ = G ^ 4 + G ^ 3 + G ^ 2 + G + 1 := by
            rw [hG2H, hG2H2]; noncomm_ring
    rw [← hexp, h]
  have hG5 : G ^ 5 = 1 := by
    have h := congrArg ((G - 1) * ·) hpoly
    rw [mul_zero] at h
    have hexp : (G - 1) * (G ^ 4 + G ^ 3 + G ^ 2 + G + 1) = G ^ 5 - 1 := by noncomm_ring
    rw [hexp] at h
    exact sub_eq_zero.mp h
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 5 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 5).mpr hG5
  have hne1 : G ≠ 1 := genCatMatrixZMod_ne_one_of_not_dvd (by
    intro h
    have hle : N ≤ a * b := Nat.le_of_dvd hab_pos h
    rw [hNdef] at hle
    nlinarith)
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 5 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · exact False.elim (hne1 (by simpa using hpow_m))
  · omega
  · omega
  · omega
  · rfl

/-- Theorem 2(5) (`main.tex:248`): if `N = a³b³ + 7a²b² + 14ab + 7` (`a, b ≥ 1`),
then `Γ(N) = 7`. -/
theorem theorem2_case5 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    genCatMinPeriod (a : ℤ) (b : ℤ)
      (a ^ 3 * b ^ 3 + 7 * a ^ 2 * b ^ 2 + 14 * a * b + 7) = 7 := by
  set N := a ^ 3 * b ^ 3 + 7 * a ^ 2 * b ^ 2 + 14 * a * b + 7 with hNdef
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  set H := genCatMatrixInvZMod (a : ℤ) (b : ℤ) N
  have hGH : G * H = 1 := genCatMatrixZMod_mul_inv (a : ℤ) (b : ℤ) N
  have hsum : G ^ 3 + G ^ 2 + G + 1 + H + H ^ 2 + H ^ 3 = 0 := by
    have h1 := genCatMatrixZMod_add_inv (a : ℤ) (b : ℤ) N
    have h2 := genCatMatrixZMod_sq_add_inv_sq (a : ℤ) (b : ℤ) N
    have h3 := genCatMatrixZMod_cube_add_inv_cube (a : ℤ) (b : ℤ) N
    have hcomb : G ^ 3 + G ^ 2 + G + 1 + H + H ^ 2 + H ^ 3 =
        (G ^ 3 + H ^ 3) + (G ^ 2 + H ^ 2) + (G + H) + 1 := by abel
    rw [hcomb, h3, h2, h1]
    set t : ZMod N := ((2 + (a : ℤ) * (b : ℤ) : ℤ) : ZMod N)
    have hNzero : (a : ZMod N) ^ 3 * (b : ZMod N) ^ 3 + 7 * (a : ZMod N) ^ 2 * (b : ZMod N) ^ 2 +
        14 * (a : ZMod N) * (b : ZMod N) + 7 = 0 := by
      have h : ((a ^ 3 * b ^ 3 + 7 * a ^ 2 * b ^ 2 + 14 * a * b + 7 : ℕ) : ZMod N) = 0 :=
        ZMod.natCast_self N
      push_cast at h
      exact h
    have hcoeff : (t ^ 3 - 3 * t) +
        (((a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 2 : ℤ) : ZMod N) + t + 1 = 0 := by
      simp only [t]
      push_cast
      linear_combination hNzero
    calc _ = ((t ^ 3 - 3 * t) +
              (((a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 2 : ℤ) : ZMod N) +
              t + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
            simp only [add_smul, one_smul]
      _ = 0 := by rw [hcoeff, zero_smul]
  have hpoly : G ^ 6 + G ^ 5 + G ^ 4 + G ^ 3 + G ^ 2 + G + 1 = 0 := by
    have h := congrArg (G ^ 3 * ·) hsum
    rw [mul_zero] at h
    have hG3H : G ^ 3 * H = G ^ 2 := by rw [pow_succ, mul_assoc, hGH, mul_one]
    have hG3H2 : G ^ 3 * H ^ 2 = G := by
      rw [pow_two, ← mul_assoc, hG3H, pow_two, mul_assoc, hGH, mul_one]
    have hG3H3 : G ^ 3 * H ^ 3 = 1 := by
      rw [show H ^ 3 = H ^ 2 * H by rw [pow_succ], ← mul_assoc, hG3H2, hGH]
    have hexp : G ^ 3 * (G ^ 3 + G ^ 2 + G + 1 + H + H ^ 2 + H ^ 3) =
        G ^ 6 + G ^ 5 + G ^ 4 + G ^ 3 + G ^ 2 + G + 1 := by
      calc G ^ 3 * (G ^ 3 + G ^ 2 + G + 1 + H + H ^ 2 + H ^ 3)
          = G ^ 3 * G ^ 3 + G ^ 3 * G ^ 2 + G ^ 3 * G + G ^ 3 * 1 +
              G ^ 3 * H + G ^ 3 * H ^ 2 + G ^ 3 * H ^ 3 := by noncomm_ring
        _ = G ^ 6 + G ^ 5 + G ^ 4 + G ^ 3 + G ^ 2 + G + 1 := by
            rw [hG3H, hG3H2, hG3H3]; noncomm_ring
    rw [← hexp, h]
  have hG7 : G ^ 7 = 1 := by
    have h := congrArg ((G - 1) * ·) hpoly
    rw [mul_zero] at h
    have hexp : (G - 1) * (G ^ 6 + G ^ 5 + G ^ 4 + G ^ 3 + G ^ 2 + G + 1) = G ^ 7 - 1 := by
      noncomm_ring
    rw [hexp] at h
    exact sub_eq_zero.mp h
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 7 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 7).mpr hG7
  have hne1 : G ≠ 1 := genCatMatrixZMod_ne_one_of_not_dvd (by
    intro h
    have hle : N ≤ a * b := Nat.le_of_dvd hab_pos h
    rw [hNdef] at hle
    have hge : 14 * (a * b) + 7 ≤ a ^ 3 * b ^ 3 + 7 * a ^ 2 * b ^ 2 + 14 * a * b + 7 := by
      rw [← mul_assoc]
      omega
    omega)
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 7 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · exact False.elim (hne1 (by simpa using hpow_m))
  · omega
  · omega
  · omega
  · omega
  · omega
  · rfl

/-- Theorem 2(6) (`main.tex:249`): if `N = a²b² + 4ab + 2` (`a, b ≥ 1`), then `Γ(N) = 8`. -/
theorem theorem2_case6 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    genCatMinPeriod (a : ℤ) (b : ℤ) (a ^ 2 * b ^ 2 + 4 * a * b + 2) = 8 := by
  set N := a ^ 2 * b ^ 2 + 4 * a * b + 2 with hNdef
  have hN : 3 ≤ N := by
    have : 1 ≤ a * b := Nat.mul_pos ha hb
    rw [hNdef]
    nlinarith
  set G := genCatMatrixZMod (a : ℤ) (b : ℤ) N
  set H := genCatMatrixInvZMod (a : ℤ) (b : ℤ) N
  have hGH : G * H = 1 := genCatMatrixZMod_mul_inv (a : ℤ) (b : ℤ) N
  have hsq : G ^ 2 + H ^ 2 = 0 := by
    rw [genCatMatrixZMod_sq_add_inv_sq]
    have hNzero :
        (a : ZMod N) ^ 2 * (b : ZMod N) ^ 2 + 4 * (a : ZMod N) * (b : ZMod N) + 2 = 0 := by
      have h : ((a ^ 2 * b ^ 2 + 4 * a * b + 2 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
      push_cast at h
      exact h
    have hcoeff : (((a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 2 : ℤ) : ZMod N) = 0 := by
      push_cast
      exact hNzero
    rw [hcoeff, zero_smul]
  have hG4 : G ^ 4 = -1 := by
    have h := congrArg (G ^ 2 * ·) hsq
    rw [mul_zero, mul_add, ← pow_add] at h
    have hG2H2 : G ^ 2 * H ^ 2 = 1 := by
      rw [pow_two, pow_two, mul_assoc, ← mul_assoc G H H, hGH, one_mul, hGH]
    rw [hG2H2] at h
    exact eq_neg_of_add_eq_zero_left h
  have hG8 : G ^ 8 = 1 := by
    calc G ^ 8 = (G ^ 4) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hG4]
      _ = 1 := by norm_num
  have hdvd : genCatMinPeriod (a : ℤ) (b : ℤ) N ∣ 8 :=
    (genCatMinPeriod_dvd_iff (a : ℤ) (b : ℤ) N 8).mpr hG8
  have hne4 : G ^ 4 ≠ 1 := by
    rw [hG4]
    exact neg_one_ne_one_mat hN
  have hpos : 0 < genCatMinPeriod (a : ℤ) (b : ℤ) N := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : genCatMinPeriod (a : ℤ) (b : ℤ) N ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  have hpow_m : G ^ genCatMinPeriod (a : ℤ) (b : ℤ) N = 1 :=
    genCatMatrixZMod_pow_minPeriod (a : ℤ) (b : ℤ) N
  set m := genCatMinPeriod (a : ℤ) (b : ℤ) N
  interval_cases m
  · have h1 : G = 1 := by simpa using hpow_m
    exact False.elim (hne4 (by rw [h1, one_pow]))
  · exact False.elim (hne4 (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hpow_m, one_pow]))
  · omega
  · exact False.elim (hne4 hpow_m)
  · omega
  · omega
  · omega
  · rfl

/-- Combined Theorem 2 (`main.tex:240-251`, Bao & Yang 2012): all six exact minimal-period
formulas for the generalized cat map `G_{a,b}` with positive integer parameters `a, b ≥ 1`. -/
theorem theorem2_generalized_cat_map {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a ≠ 1 → b ≠ 1 → genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 1) = 6) ∧
      genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 2) = 4 ∧
      genCatMinPeriod (a : ℤ) (b : ℤ) (a * b + 3) = 3 ∧
      genCatMinPeriod (a : ℤ) (b : ℤ) (a ^ 2 * b ^ 2 + 5 * a * b + 5) = 5 ∧
      genCatMinPeriod (a : ℤ) (b : ℤ)
        (a ^ 3 * b ^ 3 + 7 * a ^ 2 * b ^ 2 + 14 * a * b + 7) = 7 ∧
      genCatMinPeriod (a : ℤ) (b : ℤ) (a ^ 2 * b ^ 2 + 4 * a * b + 2) = 8) :=
  ⟨fun ha1 hb1 ↦ theorem2_case1 ha hb ha1 hb1,
    theorem2_case2 ha hb,
    theorem2_case3 ha hb,
    theorem2_case4 ha hb,
    theorem2_case5 ha hb,
    theorem2_case6 ha hb⟩

/-- Concrete non-degenerate witness for all six cases of Theorem 2 at `(a, b) = (2, 3)`. -/
theorem theorem2_witness_two_three :
    genCatMinPeriod 2 3 7 = 6 ∧
    genCatMinPeriod 2 3 8 = 4 ∧
    genCatMinPeriod 2 3 9 = 3 ∧
    genCatMinPeriod 2 3 71 = 5 ∧
    genCatMinPeriod 2 3 559 = 7 ∧
    genCatMinPeriod 2 3 62 = 8 := by
  have h := theorem2_generalized_cat_map (a := 2) (b := 3) (by omega) (by omega)
  exact ⟨h.1 (by omega) (by omega), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2208_06002
