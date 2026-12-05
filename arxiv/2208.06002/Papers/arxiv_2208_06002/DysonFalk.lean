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

public import Papers.arxiv_2208_06002.FibonacciAndCatMap

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Periodicity Bounds for Arnold's Discrete Cat Map (Theorem 1, `arXiv:2208.06002`)

Formalizes Theorem 1 (Section 5.2.1, equations `eq.1`–`eq.5`, `main.tex:173-199`, originally
due to Dyson and Falk 1992) of Awnon Bhowmik, Emon Hossain, and Mahmudul Hasan,
*"A review of cryptosystems based on multi layer chaotic mappings"* (`arXiv:2208.06002`),
proved completely unconditionally under standard Lean axioms.

## Main results

- `Papers.arxiv_2208_06002.arnoldMinPeriod_mul_of_coprime`: CRT multiplicativity
  `m_{ab} = Nat.lcm m_a m_b` for coprime `a, b`.
- `Papers.arxiv_2208_06002.arnoldMinPeriod_prime_pow_dvd`: matrix binomial lifting
  `m_{p^k} ∣ p^(k-1) * m_p` for prime `p` and `k ≥ 1`.
- `Papers.arxiv_2208_06002.arnoldMinPeriod_five_pow`: exact formula `m_{5^y} = 2 * 5^y`
  for every `y ≥ 1`.
- `Papers.arxiv_2208_06002.arnoldMinPeriod_prime_dvd_half_sub_or_add`: for every odd
  prime `p ≠ 5`, either `m_p ∣ (p - 1) / 2` or `m_p ∣ p + 1`.
- `Papers.arxiv_2208_06002.theorem1_eq1`: `m_N ≤ 3 * N` (`eq.1`, `main.tex:177`).
- `Papers.arxiv_2208_06002.theorem1_eq2`: `m_N = 3 * N ↔ ∃ y ≥ 1, N = 2 * 5 ^ y`
  (`eq.2`, `main.tex:179-183`).
- `Papers.arxiv_2208_06002.theorem1_eq3`: `m_N ≤ 2 * N` for all `N ≥ 1` outside `eq.2`
  (`eq.3`, `main.tex:184-188`).
- `Papers.arxiv_2208_06002.theorem1_eq4`:
  `m_N = 2 * N ↔ (∃ y ≥ 1, N = 5 ^ y) ∨ (∃ y, N = 6 * 5 ^ y)` (`eq.4`, `main.tex:189-193`).
- `Papers.arxiv_2208_06002.theorem1_eq5` (and rational/real forms `theorem1_eq5_rat`,
  `theorem1_eq5_real`): `7 * m_N ≤ 12 * N` (`m_N ≤ (12 / 7) * N`) for all `N ≥ 1` outside
  `eq.2` and `eq.4` (`eq.5`, `main.tex:194-198`).
- `Papers.arxiv_2208_06002.theorem1_dyson_falk`: combined statement of all five parts of
  Theorem 1.
-/

public section

namespace Papers.arxiv_2208_06002

/-! ### Chinese Remainder Multiplicativity and Divisibility -/

private def matProdMulEquiv (R S : Type*) [Ring R] [Ring S] :
    Matrix (Fin 2) (Fin 2) (R × S) ≃* Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P := Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
  left_inv M := by
    ext i j <;> rfl
  right_inv P := by
    ext i j <;> rfl
  map_mul' M₁ M₂ := by
    ext i j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Monotonicity under divisibility: if `d ∣ N`, then `m_d ∣ m_N`. -/
theorem arnoldMinPeriod_dvd_of_dvd {d N : ℕ} (hdvd : d ∣ N) :
    arnoldMinPeriod d ∣ arnoldMinPeriod N := by
  rw [arnoldMinPeriod_dvd_iff]
  let f : Matrix (Fin 2) (Fin 2) (ZMod N) →+* Matrix (Fin 2) (Fin 2) (ZMod d) :=
    (ZMod.castHom hdvd (ZMod d)).mapMatrix
  have hmap : f (arnoldCatMatrixZMod N) = arnoldCatMatrixZMod d := by
    ext i j
    simp [f, arnoldCatMatrixZMod_apply]
  calc arnoldCatMatrixZMod d ^ arnoldMinPeriod N
      = f (arnoldCatMatrixZMod N) ^ arnoldMinPeriod N := by rw [hmap]
    _ = f (arnoldCatMatrixZMod N ^ arnoldMinPeriod N) := (map_pow f _ _).symm
    _ = f 1 := by rw [arnoldCatMatrixZMod_pow_minPeriod]
    _ = 1 := map_one f

/-- CRT multiplicativity: for coprime `a, b`, `m_{ab} = Nat.lcm m_a m_b`. -/
theorem arnoldMinPeriod_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    arnoldMinPeriod (a * b) = Nat.lcm (arnoldMinPeriod a) (arnoldMinPeriod b) := by
  let e : Matrix (Fin 2) (Fin 2) (ZMod (a * b)) ≃*
      Matrix (Fin 2) (Fin 2) (ZMod a) × Matrix (Fin 2) (Fin 2) (ZMod b) :=
    ((ZMod.chineseRemainder hcop).mapMatrix.toMulEquiv).trans
      (matProdMulEquiv (ZMod a) (ZMod b))
  have hmap : e (arnoldCatMatrixZMod (a * b)) =
      (arnoldCatMatrixZMod a, arnoldCatMatrixZMod b) := by
    have hcrt : ∀ z : ℤ,
        ZMod.chineseRemainder hcop (z : ZMod (a * b)) = ((z : ZMod a), (z : ZMod b)) := by
      intro z
      rw [map_intCast]
      rfl
    ext i j
    · simp only [e, MulEquiv.trans_apply, RingEquiv.toMulEquiv_eq_coe,
        RingEquiv.coe_toMulEquiv, matProdMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.map_apply, RingEquiv.mapMatrix_apply, arnoldCatMatrixZMod_apply, hcrt]
    · simp only [e, MulEquiv.trans_apply, RingEquiv.toMulEquiv_eq_coe,
        RingEquiv.coe_toMulEquiv, matProdMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Matrix.map_apply, RingEquiv.mapMatrix_apply, arnoldCatMatrixZMod_apply, hcrt]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [arnoldMinPeriod_dvd_iff]
    apply e.injective
    rw [map_pow, map_one, hmap]
    set L := Nat.lcm (arnoldMinPeriod a) (arnoldMinPeriod b)
    have hpa : arnoldCatMatrixZMod a ^ L = 1 :=
      (arnoldMinPeriod_dvd_iff a L).mp (Nat.dvd_lcm_left _ _)
    have hpb : arnoldCatMatrixZMod b ^ L = 1 :=
      (arnoldMinPeriod_dvd_iff b L).mp (Nat.dvd_lcm_right _ _)
    exact Prod.ext hpa hpb
  · exact Nat.lcm_dvd (arnoldMinPeriod_dvd_of_dvd (dvd_mul_right a b))
      (arnoldMinPeriod_dvd_of_dvd (dvd_mul_left b a))

/-! ### Prime-Power Lifting and Exact Formula for Powers of `5` -/

private theorem one_add_pow_of_sq_zero {R : Type*} [Ring R] {X : R} (hX : X ^ 2 = 0) (m : ℕ) :
    (1 + X) ^ m = 1 + (m : R) * X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, ← pow_two, hX, mul_zero,
      add_zero]
    push_cast
    noncomm_ring

private theorem arnoldCatMatrixZMod_pow_lift {p k t : ℕ} (hk : 1 ≤ k)
    (ht : arnoldCatMatrixZMod (p ^ k) ^ t = 1) :
    arnoldCatMatrixZMod (p ^ (k + 1)) ^ (p * t) = 1 := by
  have hdiff_dvd : ∀ i j : Fin 2, ((p ^ k : ℕ) : ℤ) ∣ ((arnoldCatMatrix ^ t - 1) i j) := by
    intro i j
    have hij := congrArg (fun M ↦ M i j) ht
    rw [arnoldCatMatrixZMod_pow] at hij
    have h0 : (((arnoldCatMatrix ^ t - 1) i j : ℤ) : ZMod (p ^ k)) = 0 := by
      simp only [Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
      by_cases h : i = j
      · subst h; simpa using hij
      · simpa [h] using hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ ((arnoldCatMatrix ^ t - 1) i j) / ((p ^ k : ℕ) : ℤ)
  have hAt : arnoldCatMatrix ^ t = 1 + ((p ^ k : ℕ) : ℤ) • B := by
    ext i j
    have hB : B i j = ((arnoldCatMatrix ^ t - 1) i j) / ((p ^ k : ℕ) : ℤ) := rfl
    have hmul : ((p ^ k : ℕ) : ℤ) * B i j = (arnoldCatMatrix ^ t - 1) i j := by
      rw [hB]
      exact Int.mul_ediv_cancel' (hdiff_dvd i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul, Matrix.sub_apply]
    ring
  let f : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))) :=
    (Int.castRingHom (ZMod (p ^ (k + 1)))).mapMatrix
  let X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1))) :=
    ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) • f B
  have hAt_mod : arnoldCatMatrixZMod (p ^ (k + 1)) ^ t = 1 + X := by
    rw [arnoldCatMatrixZMod_pow, hAt]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, map_natCast, X, f]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hX2 : X ^ 2 = 0 := by
    rw [pow_two, smul_mul_smul_comm]
    have hcoeff : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
      rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    rw [hcoeff, zero_smul]
  rw [mul_comm, pow_mul, hAt_mod, one_add_pow_of_sq_zero hX2]
  have hpX : (p : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) * X = 0 := by
    have hcast : (p : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k + 1)))) * X =
        ((p : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) • f B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Matrix.natCast_apply, mul_assoc]
    rw [hcast]
    have hcoeff : (p : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
      rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_eq_zero_iff]
    rw [hcoeff, zero_smul]
  rw [hpX, add_zero]

/-- One-step lifting: `m_{p^(k+1)} ∣ p * m_{p^k}` for every `p` and `k ≥ 1`. -/
theorem arnoldMinPeriod_pow_succ_dvd {p k : ℕ} (hk : 1 ≤ k) :
    arnoldMinPeriod (p ^ (k + 1)) ∣ p * arnoldMinPeriod (p ^ k) :=
  (arnoldMinPeriod_dvd_iff _ _).mpr
    (arnoldCatMatrixZMod_pow_lift hk (arnoldCatMatrixZMod_pow_minPeriod (p ^ k)))

/-- General prime-power lifting: `m_{p^k} ∣ p^(k-1) * m_p` for every `k ≥ 1`. -/
theorem arnoldMinPeriod_prime_pow_dvd {p k : ℕ} (hk : 1 ≤ k) :
    arnoldMinPeriod (p ^ k) ∣ p ^ (k - 1) * arnoldMinPeriod p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : arnoldMinPeriod (p ^ (r + 1 + 1)) ∣ p * arnoldMinPeriod (p ^ (r + 1)) :=
      arnoldMinPeriod_pow_succ_dvd (by omega)
    have h2 : p * arnoldMinPeriod (p ^ (r + 1)) ∣ p * (p ^ r * arnoldMinPeriod p) :=
      Nat.mul_dvd_mul_left p (by simpa using ih)
    have h3 : p * (p ^ r * arnoldMinPeriod p) = p ^ (r + 1) * arnoldMinPeriod p := by
      rw [← mul_assoc, ← pow_succ']
    simpa [h3] using h1.trans h2

/-- Stronger lifting for powers of `2`: for `a ≥ 2`, `m_{2^a} ∣ 3 * 2^(a-2)`. -/
theorem arnoldMinPeriod_two_pow_dvd {a : ℕ} (ha : 2 ≤ a) :
    arnoldMinPeriod (2 ^ a) ∣ 3 * 2 ^ (a - 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ha
  clear ha
  induction r with
  | zero => simp [arnoldMinPeriod_four]
  | succ r ih =>
    have h1 : arnoldMinPeriod (2 ^ (r + 2 + 1)) ∣ 2 * arnoldMinPeriod (2 ^ (r + 2)) :=
      arnoldMinPeriod_pow_succ_dvd (by omega)
    have h2 : 2 * arnoldMinPeriod (2 ^ (r + 2)) ∣ 2 * (3 * 2 ^ r) :=
      Nat.mul_dvd_mul_left 2 (by simpa using ih)
    have h3 : 2 * (3 * 2 ^ r) = 3 * 2 ^ (r + 1) := by ring
    simpa [h3] using h1.trans h2

private theorem one_add_pow_five {R : Type*} [Ring R] (Y : R) :
    (1 + Y) ^ 5 = 1 + 5 * Y + 10 * Y ^ 2 + 10 * Y ^ 3 + 5 * Y ^ 4 + Y ^ 5 := by
  noncomm_ring

private theorem five_pow_expansion (k : ℕ) (hk : 1 ≤ k) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + ((5 ^ k : ℕ) : ℤ) • B) ^ 5 =
        1 + ((5 ^ (k + 1) : ℕ) : ℤ) • (B + (5 : ℤ) • D) := by
  let D : Matrix (Fin 2) (Fin 2) ℤ :=
    ((2 * 5 ^ (k - 1) : ℕ) : ℤ) • B ^ 2 +
    ((2 * 5 ^ (2 * k - 1) : ℕ) : ℤ) • B ^ 3 +
    ((5 ^ (3 * k - 1) : ℕ) : ℤ) • B ^ 4 +
    ((5 ^ (4 * k - 2) : ℕ) : ℤ) • B ^ 5
  refine ⟨D, ?_⟩
  set c : ℤ := ((5 ^ k : ℕ) : ℤ)
  have hcomm : ∀ n : ℕ, (c • B) ^ n = (c ^ n) • B ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  have hexp : (1 + c • B) ^ 5 =
      1 + (5 * c) • B + (10 * c ^ 2) • B ^ 2 + (10 * c ^ 3) • B ^ 3 +
        (5 * c ^ 4) • B ^ 4 + c ^ 5 • B ^ 5 := by
    rw [one_add_pow_five]
    have hmul5 : ∀ (a : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
        (5 : Matrix (Fin 2) (Fin 2) ℤ) * (a • M) = (5 * a) • M := by
      intro a M
      have h5 : (5 : Matrix (Fin 2) (Fin 2) ℤ) = (5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        norm_num
      rw [h5, smul_mul_assoc, one_mul, smul_smul]
    have hmul10 : ∀ (a : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
        (10 : Matrix (Fin 2) (Fin 2) ℤ) * (a • M) = (10 * a) • M := by
      intro a M
      have h10 : (10 : Matrix (Fin 2) (Fin 2) ℤ) = (10 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        norm_num
      rw [h10, smul_mul_assoc, one_mul, smul_smul]
    rw [hcomm 2, hcomm 3, hcomm 4, hcomm 5,
      hmul5 c B, hmul10 (c ^ 2) (B ^ 2), hmul10 (c ^ 3) (B ^ 3), hmul5 (c ^ 4) (B ^ 4)]
  rw [hexp]
  have h1 : 5 * c = ((5 ^ (k + 1) : ℕ) : ℤ) := by
    simp only [c]; push_cast; ring
  have h2 : 10 * c ^ 2 = ((5 ^ (k + 1) : ℕ) : ℤ) * 5 * ((2 * 5 ^ (k - 1) : ℕ) : ℤ) := by
    have hk' : k + 1 + 1 + (k - 1) = 2 * k + 1 := by omega
    simp only [c]
    push_cast
    calc (10 : ℤ) * ((5 : ℤ) ^ k) ^ 2
        = 2 * (5 : ℤ) ^ (2 * k + 1) := by ring
      _ = 2 * (5 : ℤ) ^ (k + 1 + 1 + (k - 1)) := by rw [hk']
      _ = (5 : ℤ) ^ (k + 1) * 5 * (2 * (5 : ℤ) ^ (k - 1)) := by
          simp only [pow_add, pow_one]; ring
  have h3 : 10 * c ^ 3 = ((5 ^ (k + 1) : ℕ) : ℤ) * 5 * ((2 * 5 ^ (2 * k - 1) : ℕ) : ℤ) := by
    have hk' : k + 1 + 1 + (2 * k - 1) = 3 * k + 1 := by omega
    simp only [c]
    push_cast
    calc (10 : ℤ) * ((5 : ℤ) ^ k) ^ 3
        = 2 * (5 : ℤ) ^ (3 * k + 1) := by ring
      _ = 2 * (5 : ℤ) ^ (k + 1 + 1 + (2 * k - 1)) := by rw [hk']
      _ = (5 : ℤ) ^ (k + 1) * 5 * (2 * (5 : ℤ) ^ (2 * k - 1)) := by
          simp only [pow_add, pow_one]; ring
  have h4 : 5 * c ^ 4 = ((5 ^ (k + 1) : ℕ) : ℤ) * 5 * ((5 ^ (3 * k - 1) : ℕ) : ℤ) := by
    have hk' : k + 1 + 1 + (3 * k - 1) = 4 * k + 1 := by omega
    simp only [c]
    push_cast
    calc (5 : ℤ) * ((5 : ℤ) ^ k) ^ 4
        = (5 : ℤ) ^ (4 * k + 1) := by ring
      _ = (5 : ℤ) ^ (k + 1 + 1 + (3 * k - 1)) := by rw [hk']
      _ = (5 : ℤ) ^ (k + 1) * 5 * (5 : ℤ) ^ (3 * k - 1) := by
          simp only [pow_add, pow_one]
  have h5 : c ^ 5 = ((5 ^ (k + 1) : ℕ) : ℤ) * 5 * ((5 ^ (4 * k - 2) : ℕ) : ℤ) := by
    have hk' : k + 1 + 1 + (4 * k - 2) = 5 * k := by omega
    simp only [c]
    push_cast
    calc ((5 : ℤ) ^ k) ^ 5
        = (5 : ℤ) ^ (5 * k) := by ring
      _ = (5 : ℤ) ^ (k + 1 + 1 + (4 * k - 2)) := by rw [hk']
      _ = (5 : ℤ) ^ (k + 1) * 5 * (5 : ℤ) ^ (4 * k - 2) := by
          simp only [pow_add, pow_one]
  ext i j
  simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5]
  ring

private theorem arnoldCatMatrix_pow_two_mul_five_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
      arnoldCatMatrix ^ (2 * 5 ^ k) = 1 + ((5 ^ k : ℕ) : ℤ) • B ∧ ¬ (5 : ℤ) ∣ B 0 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero =>
    refine ⟨Matrix.of ![![836, 1353], ![1353, 2189]], ?_, by decide⟩
    rw [show 2 * 5 ^ (0 + 1) = 10 from rfl, arnoldCatMatrix_pow (by omega)]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ r ih =>
    rcases ih with ⟨B, hB, hndvd⟩
    obtain ⟨D, hD⟩ := five_pow_expansion (r + 1) (by omega) B
    refine ⟨B + (5 : ℤ) • D, ?_, ?_⟩
    · rw [show 2 * 5 ^ (r + 1 + 1) = (2 * 5 ^ (r + 1)) * 5 by ring, pow_mul, hB, hD]
    · intro hd
      apply hndvd
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hd
      exact (Int.dvd_add_left (dvd_mul_right 5 (D 0 1))).mp hd

/-- Exact minimal period for powers of `5`: `m_{5^y} = 2 * 5^y` for every `y ≥ 1`. -/
theorem arnoldMinPeriod_five_pow {y : ℕ} (hy : 1 ≤ y) :
    arnoldMinPeriod (5 ^ y) = 2 * 5 ^ y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hy
  clear hy
  induction r with
  | zero => simpa using arnoldMinPeriod_five
  | succ r ih =>
    have hdvd_lo : 2 * 5 ^ (r + 1) ∣ arnoldMinPeriod (5 ^ (r + 1 + 1)) := by
      rw [← ih]
      exact arnoldMinPeriod_dvd_of_dvd (Nat.pow_dvd_pow 5 (by omega))
    have hdvd_hi : arnoldMinPeriod (5 ^ (r + 1 + 1)) ∣ 5 * (2 * 5 ^ (r + 1)) := by
      rw [← ih]
      exact arnoldMinPeriod_pow_succ_dvd (by omega)
    rcases hdvd_lo with ⟨q, hq⟩
    have hq_dvd : q ∣ 5 := by
      rw [hq] at hdvd_hi
      have hpos : 0 < 2 * 5 ^ (r + 1) := by positivity
      exact (Nat.mul_dvd_mul_iff_left hpos).mp (by simpa [mul_comm] using hdvd_hi)
    rcases (Nat.dvd_prime Nat.prime_five).mp hq_dvd with rfl | rfl
    · exfalso
      obtain ⟨B, hB, hndvd⟩ := arnoldCatMatrix_pow_two_mul_five_pow (k := r + 1) (by omega)
      have hpow : arnoldCatMatrixZMod (5 ^ (r + 1 + 1)) ^ (2 * 5 ^ (r + 1)) = 1 := by
        rw [← mul_one (2 * 5 ^ (r + 1)), ← hq]
        exact arnoldCatMatrixZMod_pow_minPeriod _
      rw [arnoldCatMatrixZMod_pow, hB] at hpow
      have h01 := congrArg (fun M ↦ M 0 1) hpow
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, not_false_eq_true, Matrix.smul_apply, smul_eq_mul, zero_add,
        map_mul, map_natCast] at h01
      have hdiv : ((5 ^ (r + 1 + 1) : ℕ) : ℤ) ∣ ((5 ^ (r + 1) : ℕ) : ℤ) * B 0 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using h01
      have h5 : (5 : ℤ) ∣ B 0 1 := by
        have hEq : ((5 ^ (r + 1 + 1) : ℕ) : ℤ) = ((5 ^ (r + 1) : ℕ) : ℤ) * 5 := by
          push_cast; ring
        rw [hEq] at hdiv
        exact (Int.mul_dvd_mul_iff_left (by positivity)).mp hdiv
      exact hndvd h5
    · rw [hq]; ring

/-! ### Prime Bound for Odd Primes `p ≠ 5` via `QuadFive p` -/

private structure QuadFive (p : ℕ) where
  re : ZMod p
  im : ZMod p

@[ext]
private theorem QuadFive.ext {p : ℕ} {x y : QuadFive p}
    (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private local instance instZeroQuadFive (p : ℕ) : Zero (QuadFive p) := ⟨⟨0, 0⟩⟩
private local instance instOneQuadFive (p : ℕ) : One (QuadFive p) := ⟨⟨1, 0⟩⟩
private local instance instAddQuadFive (p : ℕ) : Add (QuadFive p) :=
  ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private local instance instNegQuadFive (p : ℕ) : Neg (QuadFive p) :=
  ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private local instance instMulQuadFive (p : ℕ) : Mul (QuadFive p) :=
  ⟨fun x y ↦ ⟨x.re * y.re + 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

private theorem QuadFive.zero_re (p : ℕ) : (0 : QuadFive p).re = 0 := rfl
private theorem QuadFive.zero_im (p : ℕ) : (0 : QuadFive p).im = 0 := rfl
private theorem QuadFive.one_re (p : ℕ) : (1 : QuadFive p).re = 1 := rfl
private theorem QuadFive.one_im (p : ℕ) : (1 : QuadFive p).im = 0 := rfl
private theorem QuadFive.add_re {p : ℕ} (x y : QuadFive p) : (x + y).re = x.re + y.re := rfl
private theorem QuadFive.add_im {p : ℕ} (x y : QuadFive p) : (x + y).im = x.im + y.im := rfl
private theorem QuadFive.neg_re {p : ℕ} (x : QuadFive p) : (-x).re = -x.re := rfl
private theorem QuadFive.neg_im {p : ℕ} (x : QuadFive p) : (-x).im = -x.im := rfl
private theorem QuadFive.mul_re {p : ℕ} (x y : QuadFive p) :
    (x * y).re = x.re * y.re + 5 * x.im * y.im := rfl
private theorem QuadFive.mul_im {p : ℕ} (x y : QuadFive p) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private local instance instCommRingQuadFive (p : ℕ) : CommRing (QuadFive p) where
  add_assoc a b c := QuadFive.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := QuadFive.ext (zero_add a.re) (zero_add a.im)
  add_zero a := QuadFive.ext (add_zero a.re) (add_zero a.im)
  add_comm a b := QuadFive.ext (add_comm a.re b.re) (add_comm a.im b.im)
  neg_add_cancel a := QuadFive.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply QuadFive.ext <;> simp only [QuadFive.mul_re, QuadFive.mul_im] <;> ring
  one_mul a := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.one_re, QuadFive.one_im] <;> ring
  mul_one a := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.one_re, QuadFive.one_im] <;> ring
  left_distrib a b c := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.add_re, QuadFive.add_im] <;> ring
  right_distrib a b c := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.add_re, QuadFive.add_im] <;> ring
  zero_mul a := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.zero_re, QuadFive.zero_im] <;> ring
  mul_zero a := by
    apply QuadFive.ext <;>
      simp only [QuadFive.mul_re, QuadFive.mul_im, QuadFive.zero_re, QuadFive.zero_im] <;> ring
  mul_comm a b := by
    apply QuadFive.ext <;> simp only [QuadFive.mul_re, QuadFive.mul_im] <;> ring

private theorem QuadFive.natCast_eq (p n : ℕ) :
    (n : QuadFive p) = ⟨(n : ZMod p), 0⟩ := by
  induction n with
  | zero => simp only [Nat.cast_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    apply QuadFive.ext
    · simp only [QuadFive.add_re, QuadFive.one_re, Nat.cast_succ]
    · simp only [QuadFive.add_im, QuadFive.one_im, add_zero]

private local instance instCharPQuadFive (p : ℕ) : CharP (QuadFive p) p where
  cast_eq_zero_iff n := by
    rw [QuadFive.natCast_eq]
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg QuadFive.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro hdvd
      apply QuadFive.ext
      · exact (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      · rfl

private theorem quadFive_mk_zero_pow {p : ℕ} (u : ZMod p) (n : ℕ) :
    (⟨u, 0⟩ : QuadFive p) ^ n = ⟨u ^ n, 0⟩ := by
  induction n with
  | zero =>
    apply QuadFive.ext <;> simp [QuadFive.one_re, QuadFive.one_im]
  | succ n ih =>
    rw [pow_succ, ih]
    apply QuadFive.ext
    · simp only [QuadFive.mul_re, pow_succ]; ring
    · simp only [QuadFive.mul_im]; ring

/-- For every odd prime `p ≠ 5`, either `m_p ∣ (p - 1) / 2` or `m_p ∣ p + 1`. -/
theorem arnoldMinPeriod_prime_dvd_half_sub_or_add {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    arnoldMinPeriod p ∣ (p - 1) / 2 ∨ arnoldMinPeriod p ∣ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd
    have := hp.two_le
    omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
    have := (Nat.dvd_prime Nat.prime_five).mp hd
    rcases this with h1 | h5
    · exact hp.ne_one h1
    · exact hp5 h5
  let h : ZMod p := (2 : ZMod p)⁻¹
  have h2h : 2 * h = 1 := mul_inv_cancel₀ h2ne
  let α : QuadFive p := ⟨h, h⟩
  let β : QuadFive p := ⟨h, -h⟩
  let ω : QuadFive p := ⟨0, 1⟩
  have hαβ : α * β = -1 := by
    apply QuadFive.ext
    · simp only [α, β, QuadFive.mul_re, QuadFive.neg_re, QuadFive.one_re]
      have : h * h + 5 * h * (-h) = -(2 * h) ^ 2 := by ring
      rw [this, h2h]; ring
    · simp only [α, β, QuadFive.mul_im, QuadFive.neg_im, QuadFive.one_im]
      ring
  have hα2 : α ^ 2 = α + 1 := by
    rw [pow_two]
    apply QuadFive.ext
    · simp only [α, QuadFive.mul_re, QuadFive.add_re, QuadFive.one_re]
      linear_combination (3 * h + 1) * h2h
    · simp only [α, QuadFive.mul_im, QuadFive.add_im, QuadFive.one_im]
      linear_combination h * h2h
  have hβ2 : β ^ 2 = β + 1 := by
    rw [pow_two]
    apply QuadFive.ext
    · simp only [β, QuadFive.mul_re, QuadFive.add_re, QuadFive.one_re]
      linear_combination (3 * h + 1) * h2h
    · simp only [β, QuadFive.mul_im, QuadFive.add_im, QuadFive.one_im]
      linear_combination -h * h2h
  have hsub : α - β = ω := by
    rw [sub_eq_add_neg]
    apply QuadFive.ext
    · simp only [α, β, ω, QuadFive.add_re, QuadFive.neg_re]; ring
    · simp only [α, β, ω, QuadFive.add_im, QuadFive.neg_im]
      linear_combination h2h
  have hbinet : ∀ n : ℕ, ω * (fib n : QuadFive p) = α ^ n - β ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [fib_one_eq, Nat.cast_one, mul_one, pow_one, hsub]
    | more n ih0 ih1 =>
      have hrec : fib (n + 2) = fib (n + 1) + fib n := fib_recurrence (by omega)
      rw [hrec, Nat.cast_add, mul_add, ih0, ih1, pow_add α n 2, pow_add β n 2, hα2, hβ2]
      ring
  have hfib_of_eq : ∀ n : ℕ, (α ^ n - β ^ n = 0 → fib n ≡ 0 [MOD p]) ∧
      (α ^ n - β ^ n = ω → fib n ≡ 1 [MOD p]) := by
    intro n
    have him : (α ^ n - β ^ n).im = (fib n : ZMod p) := by
      rw [← hbinet n, QuadFive.natCast_eq]
      simp only [ω, QuadFive.mul_im]
      ring
    constructor
    · intro hz
      have : (fib n : ZMod p) = 0 := by rw [← him, hz, QuadFive.zero_im]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using this)
    · intro ho
      have : (fib n : ZMod p) = 1 := by rw [← him, ho]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using this)
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hω2 : ω ^ 2 = ⟨5, 0⟩ := by
    rw [pow_two]
    apply QuadFive.ext
    · simp only [ω, QuadFive.mul_re]; ring
    · simp only [ω, QuadFive.mul_im]; ring
  let e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2)
  have hωp : ω ^ p = ⟨0, e⟩ := by
    have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
    have hpow_eq : ω ^ p = ω ^ (2 * ((p - 1) / 2) + 1) := congrArg (ω ^ ·) hp_eq
    rw [hpow_eq, pow_succ, pow_mul, hω2, quadFive_mk_zero_pow]
    apply QuadFive.ext
    · simp only [ω, QuadFive.mul_re]; ring
    · simp only [ω, QuadFive.mul_im, e]; ring
  have hαp : α ^ p = ⟨h, h * e⟩ := by
    have hα_split : α = (⟨h, 0⟩ : QuadFive p) + ⟨h, 0⟩ * ω := by
      apply QuadFive.ext
      · simp only [α, ω, QuadFive.add_re, QuadFive.mul_re]; ring
      · simp only [α, ω, QuadFive.add_im, QuadFive.mul_im]; ring
    rw [hα_split, add_pow_char, mul_pow, quadFive_mk_zero_pow, ZMod.pow_card, hωp]
    apply QuadFive.ext
    · simp only [QuadFive.add_re, QuadFive.mul_re]; ring
    · simp only [QuadFive.add_im, QuadFive.mul_im]; ring
  have hβp : β ^ p = ⟨h, -(h * e)⟩ := by
    have hβ_split : β = (⟨h, 0⟩ : QuadFive p) + ⟨-h, 0⟩ * ω := by
      apply QuadFive.ext
      · simp only [β, ω, QuadFive.add_re, QuadFive.mul_re]; ring
      · simp only [β, ω, QuadFive.add_im, QuadFive.mul_im]; ring
    rw [hβ_split, add_pow_char, mul_pow, quadFive_mk_zero_pow, quadFive_mk_zero_pow,
      ZMod.pow_card, ZMod.pow_card, hωp]
    apply QuadFive.ext
    · simp only [QuadFive.add_re, QuadFive.mul_re]; ring
    · simp only [QuadFive.add_im, QuadFive.mul_im]; ring
  have he2 : e ^ 2 = 1 := by
    simp only [e, ← pow_mul, mul_comm ((p - 1) / 2) 2, h2m]
    exact ZMod.pow_card_sub_one_eq_one h5ne
  rcases sq_eq_one_iff.mp he2 with he1 | hem1
  · left
    have hαp' : α ^ p = α := by rw [hαp, he1, mul_one]
    have hβp' : β ^ p = β := by rw [hβp, he1, mul_one]
    have hα_inv : α * (-β) = 1 := by rw [mul_neg, hαβ, neg_neg]
    have hβ_inv : β * (-α) = 1 := by rw [mul_neg, mul_comm, hαβ, neg_neg]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hαm1 : α ^ (p - 1) = 1 := by
      calc α ^ (p - 1) = α ^ (p - 1) * (α * (-β)) := by rw [hα_inv, mul_one]
        _ = α ^ p * (-β) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = α * (-β) := by rw [hαp']
        _ = 1 := hα_inv
    have hβm1 : β ^ (p - 1) = 1 := by
      calc β ^ (p - 1) = β ^ (p - 1) * (β * (-α)) := by rw [hβ_inv, mul_one]
        _ = β ^ p * (-α) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = β * (-α) := by rw [hβp']
        _ = 1 := hβ_inv
    have hαm2 : α ^ (p - 2) = -β := by
      calc α ^ (p - 2) = α ^ (p - 2) * (α * (-β)) := by rw [hα_inv, mul_one]
        _ = α ^ (p - 1) * (-β) := by
            rw [← mul_assoc, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
        _ = -β := by rw [hαm1, one_mul]
    have hβm2 : β ^ (p - 2) = -α := by
      calc β ^ (p - 2) = β ^ (p - 2) * (β * (-α)) := by rw [hβ_inv, mul_one]
        _ = β ^ (p - 1) * (-α) := by
            rw [← mul_assoc, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
        _ = -α := by rw [hβm1, one_mul]
    rw [arnoldMinPeriod_dvd_iff, arnoldCatMatrixZMod_pow_eq_one_iff p (by omega)]
    rw [h2m, show p - 1 - 1 = p - 2 by omega]
    exact ⟨(hfib_of_eq (p - 2)).2 (by rw [hαm2, hβm2]; linear_combination hsub),
           (hfib_of_eq (p - 1)).1 (by rw [hαm1, hβm1, sub_self])⟩
  · right
    have hαp' : α ^ p = β := by rw [hαp, hem1, mul_neg_one]
    have hβp' : β ^ p = α := by rw [hβp, hem1, mul_neg_one, neg_neg]
    have hαp1 : α ^ (p + 1) = -1 := by rw [pow_succ, hαp', mul_comm, hαβ]
    have hβp1 : β ^ (p + 1) = -1 := by rw [pow_succ, hβp', hαβ]
    have hα2p2 : α ^ (2 * (p + 1)) = 1 := by
      rw [mul_comm, pow_mul, hαp1]; norm_num
    have hβ2p2 : β ^ (2 * (p + 1)) = 1 := by
      rw [mul_comm, pow_mul, hβp1]; norm_num
    have hα_inv : α * (-β) = 1 := by rw [mul_neg, hαβ, neg_neg]
    have hβ_inv : β * (-α) = 1 := by rw [mul_neg, mul_comm, hαβ, neg_neg]
    have hα2p1 : α ^ (2 * (p + 1) - 1) = -β := by
      calc α ^ (2 * (p + 1) - 1)
          = α ^ (2 * (p + 1) - 1) * (α * (-β)) := by rw [hα_inv, mul_one]
        _ = α ^ (2 * (p + 1)) * (-β) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = -β := by rw [hα2p2, one_mul]
    have hβ2p1 : β ^ (2 * (p + 1) - 1) = -α := by
      calc β ^ (2 * (p + 1) - 1)
          = β ^ (2 * (p + 1) - 1) * (β * (-α)) := by rw [hβ_inv, mul_one]
        _ = β ^ (2 * (p + 1)) * (-α) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = -α := by rw [hβ2p2, one_mul]
    rw [arnoldMinPeriod_dvd_iff, arnoldCatMatrixZMod_pow_eq_one_iff p (by omega)]
    exact ⟨(hfib_of_eq (2 * (p + 1) - 1)).2 (by rw [hα2p1, hβ2p1]; linear_combination hsub),
           (hfib_of_eq (2 * (p + 1))).1 (by rw [hα2p2, hβ2p2, sub_self])⟩

/-! ### Factor-of-2 Induction on `{2, 3, 5}`-Free Moduli -/

private theorem lcm_le_half_mul_of_even {x y : ℕ} (hx : 2 ∣ x) (hy : 2 ∣ y) :
    2 * Nat.lcm x y ≤ x * y := by
  have hg : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  rcases eq_or_ne (Nat.gcd x y) 0 with hg0 | hgnz
  · have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    simp [hx0]
  · have h2le : 2 ≤ Nat.gcd x y := Nat.le_of_dvd (Nat.pos_of_ne_zero hgnz) hg
    have hmul : Nat.gcd x y * Nat.lcm x y = x * y := Nat.gcd_mul_lcm x y
    nlinarith

private theorem lcm_le_mul (x y : ℕ) : Nat.lcm x y ≤ x * y := by
  rcases eq_or_ne (Nat.gcd x y) 0 with hg0 | hgnz
  · have hx0 : x = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    simp [hx0]
  · have h1le : 1 ≤ Nat.gcd x y := Nat.pos_of_ne_zero hgnz
    have hmul : Nat.gcd x y * Nat.lcm x y = x * y := Nat.gcd_mul_lcm x y
    nlinarith

private theorem coprime30_prime_ge_seven {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p 30) :
    7 ≤ p := by
  have h2 : p ≠ 2 := by
    intro h; subst h; exact absurd hcop (by decide)
  have h3 : p ≠ 3 := by
    intro h; subst h; exact absurd hcop (by decide)
  have h5 : p ≠ 5 := by
    intro h; subst h; exact absurd hcop (by decide)
  have hge2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hle6 : p ≤ 6 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private theorem arnoldMinPeriod_prime_pow_ge_seven_bound {p k : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 1 ≤ k) :
    7 * arnoldMinPeriod (p ^ k) ≤ 8 * p ^ k ∧
      (¬ 2 ∣ arnoldMinPeriod (p ^ k) → 7 * arnoldMinPeriod (p ^ k) ≤ 4 * p ^ k) := by
  have hdvd_lift := arnoldMinPeriod_prime_pow_dvd (p := p) (k := k) hk
  have hp_pow_eq : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · omega
    · exact hodd
  rcases arnoldMinPeriod_prime_dvd_half_sub_or_add hp (by omega) (by omega) with hsub | hadd
  · have hdvd : arnoldMinPeriod (p ^ k) ∣ p ^ (k - 1) * ((p - 1) / 2) :=
      hdvd_lift.trans (Nat.mul_dvd_mul_left _ hsub)
    have hpos : 0 < p ^ (k - 1) * ((p - 1) / 2) := Nat.mul_pos (by positivity) (by omega)
    have hle : arnoldMinPeriod (p ^ k) ≤ p ^ (k - 1) * ((p - 1) / 2) := Nat.le_of_dvd hpos hdvd
    have h2 : 2 * arnoldMinPeriod (p ^ k) ≤ p ^ k := by
      have : 2 * (p ^ (k - 1) * ((p - 1) / 2)) ≤ p ^ (k - 1) * p := by
        rw [← mul_assoc, mul_comm 2 (p ^ (k - 1)), mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      linarith
    exact ⟨by omega, fun _ ↦ by omega⟩
  · have hdvd : arnoldMinPeriod (p ^ k) ∣ p ^ (k - 1) * (p + 1) :=
      hdvd_lift.trans (Nat.mul_dvd_mul_left _ hadd)
    have hpos : 0 < p ^ (k - 1) * (p + 1) := Nat.mul_pos (by positivity) (by omega)
    have hle : arnoldMinPeriod (p ^ k) ≤ p ^ (k - 1) * (p + 1) := Nat.le_of_dvd hpos hdvd
    have h78 : 7 * arnoldMinPeriod (p ^ k) ≤ 8 * p ^ k := by
      have : 7 * (p ^ (k - 1) * (p + 1)) ≤ 8 * (p ^ (k - 1) * p) := by
        have hstep : 7 * (p + 1) ≤ 8 * p := by omega
        calc 7 * (p ^ (k - 1) * (p + 1))
            = p ^ (k - 1) * (7 * (p + 1)) := by ring
          _ ≤ p ^ (k - 1) * (8 * p) := Nat.mul_le_mul_left _ hstep
          _ = 8 * (p ^ (k - 1) * p) := by ring
      rw [hp_pow_eq] at this
      omega
    refine ⟨h78, fun hn2 ↦ ?_⟩
    have hcop2 : Nat.Coprime (arnoldMinPeriod (p ^ k)) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn2 |>.symm
    set q := (p + 1) / 2
    have hpeven : p + 1 = 2 * q := by omega
    have hq_pos : 0 < q := by omega
    have hdvd2 : arnoldMinPeriod (p ^ k) ∣ 2 * (p ^ (k - 1) * q) := by
      have : p ^ (k - 1) * (p + 1) = 2 * (p ^ (k - 1) * q) := by
        rw [hpeven]; ring
      rwa [← this]
    have hdvd_half : arnoldMinPeriod (p ^ k) ∣ p ^ (k - 1) * q :=
      hcop2.dvd_of_dvd_mul_left hdvd2
    have hpos_half : 0 < p ^ (k - 1) * q := Nat.mul_pos (by positivity) hq_pos
    have hle_half : arnoldMinPeriod (p ^ k) ≤ p ^ (k - 1) * q :=
      Nat.le_of_dvd hpos_half hdvd_half
    have h2le : 2 * arnoldMinPeriod (p ^ k) ≤ p ^ (k - 1) * (p + 1) := by
      calc 2 * arnoldMinPeriod (p ^ k)
          ≤ 2 * (p ^ (k - 1) * q) := Nat.mul_le_mul_left 2 hle_half
        _ = p ^ (k - 1) * (p + 1) := by rw [hpeven]; ring
    have h74 : 7 * (p ^ (k - 1) * (p + 1)) ≤ 8 * p ^ k := by
      have hstep : 7 * (p + 1) ≤ 8 * p := by omega
      calc 7 * (p ^ (k - 1) * (p + 1))
          = p ^ (k - 1) * (7 * (p + 1)) := by ring
        _ ≤ p ^ (k - 1) * (8 * p) := Nat.mul_le_mul_left _ hstep
        _ = 8 * (p ^ (k - 1) * p) := by ring
        _ = 8 * p ^ k := by rw [hp_pow_eq]
    omega

private theorem arnoldMinPeriod_coprime30_bound {R : ℕ} (hR : 1 < R) (hcop : Nat.Coprime R 30) :
    7 * arnoldMinPeriod R ≤ 8 * R ∧
      (¬ 2 ∣ arnoldMinPeriod R → 7 * arnoldMinPeriod R ≤ 4 * R) := by
  induction R using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    have hcop_p : Nat.Coprime p 30 := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hcop
    exact arnoldMinPeriod_prime_pow_ge_seven_bound hp (coprime30_prime_ge_seven hp hcop_p) hk
  | coprime a b ha hb hcop_ab iha ihb =>
    have hcop_a : Nat.Coprime a 30 := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hcop
    have hcop_b : Nat.Coprime b 30 := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hcop
    obtain ⟨ha8, ha4⟩ := iha ha hcop_a
    obtain ⟨hb8, hb4⟩ := ihb hb hcop_b
    rw [arnoldMinPeriod_mul_of_coprime hcop_ab]
    by_cases h2a : 2 ∣ arnoldMinPeriod a <;> by_cases h2b : 2 ∣ arnoldMinPeriod b
    · have hlcm := lcm_le_half_mul_of_even h2a h2b
      have h2lcm : 2 ∣ Nat.lcm (arnoldMinPeriod a) (arnoldMinPeriod b) :=
        h2a.trans (Nat.dvd_lcm_left _ _)
      refine ⟨?_, fun h ↦ absurd h2lcm h⟩
      nlinarith
    · have hb4' := hb4 h2b
      have hlcm := lcm_le_mul (arnoldMinPeriod a) (arnoldMinPeriod b)
      have h2lcm : 2 ∣ Nat.lcm (arnoldMinPeriod a) (arnoldMinPeriod b) :=
        h2a.trans (Nat.dvd_lcm_left _ _)
      refine ⟨?_, fun h ↦ absurd h2lcm h⟩
      nlinarith
    · have ha4' := ha4 h2a
      have hlcm := lcm_le_mul (arnoldMinPeriod a) (arnoldMinPeriod b)
      have h2lcm : 2 ∣ Nat.lcm (arnoldMinPeriod a) (arnoldMinPeriod b) :=
        h2b.trans (Nat.dvd_lcm_right _ _)
      refine ⟨?_, fun h ↦ absurd h2lcm h⟩
      nlinarith
    · have ha4' := ha4 h2a
      have hb4' := hb4 h2b
      have hlcm := lcm_le_mul (arnoldMinPeriod a) (arnoldMinPeriod b)
      refine ⟨?_, fun _ ↦ ?_⟩ <;> nlinarith

private theorem lcm_even_coprime30_le {E R : ℕ} (hE : 2 ∣ E) (hR : 1 < R)
    (hcop : Nat.Coprime R 30) :
    7 * Nat.lcm E (arnoldMinPeriod R) ≤ 4 * E * R := by
  obtain ⟨hR8, hR4⟩ := arnoldMinPeriod_coprime30_bound hR hcop
  by_cases h2R : 2 ∣ arnoldMinPeriod R
  · have hlcm := lcm_le_half_mul_of_even hE h2R
    nlinarith
  · have hR4' := hR4 h2R
    have hlcm := lcm_le_mul E (arnoldMinPeriod R)
    nlinarith

/-! ### Exact Decomposition of `N ≥ 1` into `2^a * 3^b * 5^c * R` -/

private theorem exists_prime_factor_split (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    ∃ k m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨q, rfl⟩
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hn
      have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
      obtain ⟨k, m, hm, hndvd, hEq⟩ := ih q hq_lt hq_pos
      refine ⟨k + 1, m, hm, hndvd, ?_⟩
      rw [hEq, pow_succ']
      ring
    · exact ⟨0, n, hn, hdvd, by simp⟩

private theorem exists_235_decomp {N : ℕ} (hN : 1 ≤ N) :
    ∃ a b c R : ℕ, 1 ≤ R ∧ Nat.Coprime R 30 ∧ N = 2 ^ a * 3 ^ b * 5 ^ c * R := by
  obtain ⟨a, n₁, hn₁, hnd2, hN1⟩ := exists_prime_factor_split 2 Nat.prime_two hN
  obtain ⟨b, n₂, hn₂, hnd3, hN2⟩ := exists_prime_factor_split 3 Nat.prime_three hn₁
  obtain ⟨c, R, hR, hnd5, hN3⟩ := exists_prime_factor_split 5 Nat.prime_five hn₂
  have hnd2_R : ¬ 2 ∣ R := by
    intro h
    apply hnd2
    rw [hN2, hN3]
    exact h.trans (dvd_mul_left R _) |>.trans (dvd_mul_left _ _)
  have hnd3_R : ¬ 3 ∣ R := by
    intro h
    apply hnd3
    rw [hN3]
    exact h.trans (dvd_mul_left R _)
  have hcop2 : Nat.Coprime R 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2_R |>.symm
  have hcop3 : Nat.Coprime R 3 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3_R |>.symm
  have hcop5 : Nat.Coprime R 5 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5 |>.symm
  have hcop30 : Nat.Coprime R 30 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 from rfl]
    exact (hcop2.mul_right hcop3).mul_right hcop5
  refine ⟨a, b, c, R, hR, hcop30, ?_⟩
  rw [hN1, hN2, hN3]
  ring

/-! ### Exact Values on the Three Exceptional Families -/

/-- Exact period on `N = 2 * 5^y` (`y ≥ 1`): `m_{2 * 5^y} = 3 * (2 * 5^y)` (eq. `eq.2`). -/
theorem arnoldMinPeriod_two_mul_five_pow {y : ℕ} (hy : 1 ≤ y) :
    arnoldMinPeriod (2 * 5 ^ y) = 3 * (2 * 5 ^ y) := by
  have hcop : Nat.Coprime 2 (5 ^ y) := Nat.Coprime.pow_right y (by decide)
  rw [arnoldMinPeriod_mul_of_coprime hcop, arnoldMinPeriod_two, arnoldMinPeriod_five_pow hy]
  have hcop3 : Nat.Coprime 3 (2 * 5 ^ y) :=
    (by decide : Nat.Coprime 3 2).mul_right (Nat.Coprime.pow_right y (by decide))
  rw [hcop3.lcm_eq_mul]

/-- Exact period on `N = 6 * 5^y` (`y : ℕ`): `m_{6 * 5^y} = 2 * (6 * 5^y)` (eq. `eq.4`). -/
theorem arnoldMinPeriod_six_mul_five_pow (y : ℕ) :
    arnoldMinPeriod (6 * 5 ^ y) = 2 * (6 * 5 ^ y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using arnoldMinPeriod_six
  · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy
    have hcop : Nat.Coprime 6 (5 ^ y) := Nat.Coprime.pow_right y (by decide)
    rw [arnoldMinPeriod_mul_of_coprime hcop, arnoldMinPeriod_six, arnoldMinPeriod_five_pow hy1]
    have hEq : Nat.lcm 12 (2 * 5 ^ y) = 2 * Nat.lcm 6 (5 ^ y) := by
      rw [show (12 : ℕ) = 2 * 6 from rfl, Nat.lcm_mul_left]
    rw [hEq, hcop.lcm_eq_mul]

/-! ### Master Trichotomy and Theorem 1 (Dyson & Falk 1992, `main.tex:173-199`) -/

private theorem arnoldMinPeriod_three_pow_bound {b : ℕ} (hb : 1 ≤ b) :
    arnoldMinPeriod (3 ^ b) ∣ 4 * 3 ^ (b - 1) ∧ 2 ∣ arnoldMinPeriod (3 ^ b) := by
  have hdvd : arnoldMinPeriod (3 ^ b) ∣ 3 ^ (b - 1) * arnoldMinPeriod 3 :=
    arnoldMinPeriod_prime_pow_dvd hb
  rw [arnoldMinPeriod_three, mul_comm] at hdvd
  have h2 : 2 ∣ arnoldMinPeriod (3 ^ b) := by
    have h3 : 4 ∣ arnoldMinPeriod (3 ^ b) := by
      rw [← arnoldMinPeriod_three]
      exact arnoldMinPeriod_dvd_of_dvd (dvd_pow_self 3 (by omega))
    exact (by decide : 2 ∣ 4).trans h3
  exact ⟨hdvd, h2⟩

private theorem arnoldMinPeriod_trichotomy {N : ℕ} (hN : 1 ≤ N) :
    (∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y) ∨
    ((∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y)) ∨
    7 * arnoldMinPeriod N ≤ 12 * N := by
  obtain ⟨a, b, c, R, hR, hcop30, hN_eq⟩ := exists_235_decomp hN
  set S := 2 ^ a * 3 ^ b * 5 ^ c with hSdef
  have hcop_S_R : Nat.Coprime S R := by
    have h2 : Nat.Coprime (2 ^ a) R :=
      Nat.Coprime.pow_left a (hcop30.symm.coprime_dvd_left (by decide))
    have h3 : Nat.Coprime (3 ^ b) R :=
      Nat.Coprime.pow_left b (hcop30.symm.coprime_dvd_left (by decide))
    have h5 : Nat.Coprime (5 ^ c) R :=
      Nat.Coprime.pow_left c (hcop30.symm.coprime_dvd_left (by decide))
    exact (h2.mul_left h3).mul_left h5
  have hmN : arnoldMinPeriod N = Nat.lcm (arnoldMinPeriod S) (arnoldMinPeriod R) := by
    rw [hN_eq, arnoldMinPeriod_mul_of_coprime hcop_S_R]
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (Nat.Coprime.pow_left a (Nat.Coprime.pow_right b (by decide)))
  have hcop23_5 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    ((Nat.Coprime.pow_left a (by decide)).mul_left (Nat.Coprime.pow_left b (by decide))).pow_right c
  have hmS : arnoldMinPeriod S =
      Nat.lcm (Nat.lcm (arnoldMinPeriod (2 ^ a)) (arnoldMinPeriod (3 ^ b)))
        (arnoldMinPeriod (5 ^ c)) := by
    rw [hSdef, arnoldMinPeriod_mul_of_coprime hcop23_5, arnoldMinPeriod_mul_of_coprime hcop23]
  have hR_gt_1_even : ∀ (hmS_even : 2 ∣ arnoldMinPeriod S) (hmS_le : arnoldMinPeriod S ≤ 3 * S)
      (hRgt : 1 < R), 7 * arnoldMinPeriod N ≤ 12 * N := by
    intro hmS_even hmS_le hRgt
    rw [hmN, hN_eq]
    have h1 := lcm_even_coprime30_le hmS_even hRgt hcop30
    calc 7 * Nat.lcm (arnoldMinPeriod S) (arnoldMinPeriod R)
        ≤ 4 * arnoldMinPeriod S * R := h1
      _ ≤ 4 * (3 * S) * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 4 hmS_le)
      _ = 12 * (S * R) := by ring
  have hS_small_even : ∀ (hmS_even : 2 ∣ arnoldMinPeriod S)
      (hmS_le : 7 * arnoldMinPeriod S ≤ 12 * S),
      7 * arnoldMinPeriod N ≤ 12 * N := by
    intro hmS_even hmS_le
    rcases eq_or_lt_of_le hR with rfl | hRgt
    · rw [hmN, hN_eq, arnoldMinPeriod_one, Nat.lcm_one_right, mul_one]
      exact hmS_le
    · exact hR_gt_1_even hmS_even (by omega) hRgt
  rcases eq_or_ne c 0 with rfl | hc0
  · -- Case c = 0 (S = 2^a * 3^b)
    have hmS_c0 : arnoldMinPeriod S =
        Nat.lcm (arnoldMinPeriod (2 ^ a)) (arnoldMinPeriod (3 ^ b)) := by
      rw [hmS, pow_zero, arnoldMinPeriod_one, Nat.lcm_one_right]
    have hS_c0 : S = 2 ^ a * 3 ^ b := by simp [hSdef]
    match a, b with
    | 0, 0 =>
      right; right
      have hS1 : S = 1 := by simp [hS_c0]
      rw [hN_eq, hS1, one_mul]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · simp [arnoldMinPeriod_one]
      · have h8 := (arnoldMinPeriod_coprime30_bound hRgt hcop30).1
        omega
    | 1, 0 =>
      right; right
      have hS2 : S = 2 := by simp [hS_c0]
      rw [hmN, hN_eq, hS2, arnoldMinPeriod_two]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · simp [arnoldMinPeriod_one]
      · have h8 := (arnoldMinPeriod_coprime30_bound hRgt hcop30).1
        have hlcm := lcm_le_mul 3 (arnoldMinPeriod R)
        nlinarith
    | a' + 2, 0 =>
      right; right
      have hSa : S = 2 ^ (a' + 2) := by simp [hS_c0]
      have hdvd2 := arnoldMinPeriod_two_pow_dvd (a := a' + 2) (by omega)
      have hle2 : arnoldMinPeriod (2 ^ (a' + 2)) ≤ 3 * 2 ^ a' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd2)
      have h4le : 4 * arnoldMinPeriod S ≤ 3 * S := by
        rw [hSa]
        have : 2 ^ (a' + 2) = 4 * 2 ^ a' := by ring
        omega
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · rw [hmN, hN_eq, arnoldMinPeriod_one, Nat.lcm_one_right, mul_one]; omega
      · rw [hmN, hN_eq]
        have h8 := (arnoldMinPeriod_coprime30_bound hRgt hcop30).1
        have hlcm := lcm_le_mul (arnoldMinPeriod S) (arnoldMinPeriod R)
        nlinarith
    | 0, b' + 1 =>
      right; right
      have hSb : S = 3 ^ (b' + 1) := by simp [hS_c0]
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 1) (by omega)
      have hle3 : arnoldMinPeriod (3 ^ (b' + 1)) ≤ 4 * 3 ^ b' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd3)
      have h3le : 3 * arnoldMinPeriod S ≤ 4 * S := by
        rw [hSb]
        have : 3 ^ (b' + 1) = 3 * 3 ^ b' := by ring
        omega
      exact hS_small_even (by rwa [hSb]) (by omega)
    | 1, 1 =>
      have hS6 : S = 6 := by simp [hS_c0]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · right; left; right
        exact ⟨0, by rw [hN_eq, hS6]; norm_num⟩
      · right; right
        have hm6 : arnoldMinPeriod S = 12 := by rw [hS6, arnoldMinPeriod_six]
        exact hR_gt_1_even (by rw [hm6]; decide) (by rw [hm6, hS6]; omega) hRgt
    | 1, b' + 2 =>
      right; right
      have hS23 : S = 2 * 3 ^ (b' + 2) := by simp [hS_c0]
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 2) (by omega)
      have h3dvd : 3 ∣ 4 * 3 ^ (b' + 1) := by
        rw [show 4 * 3 ^ (b' + 1) = 3 * (4 * 3 ^ b') by ring]
        exact dvd_mul_right 3 _
      have hlcm_dvd : arnoldMinPeriod S ∣ 4 * 3 ^ (b' + 1) := by
        rw [hmS_c0, pow_one, arnoldMinPeriod_two]
        exact Nat.lcm_dvd h3dvd (by simpa using hdvd3)
      have hleS : arnoldMinPeriod S ≤ 4 * 3 ^ (b' + 1) :=
        Nat.le_of_dvd (by positivity) hlcm_dvd
      have h2S_eq : 2 * S = 12 * 3 ^ (b' + 1) := by rw [hS23]; ring
      have h2S : 2 ∣ arnoldMinPeriod S := by
        rw [hmS_c0]
        exact h23.trans (Nat.dvd_lcm_right _ _)
      exact hS_small_even h2S (by omega)
    | a' + 2, b' + 1 =>
      right; right
      have hdvd2 := arnoldMinPeriod_two_pow_dvd (a := a' + 2) (by omega)
      have hle2 : arnoldMinPeriod (2 ^ (a' + 2)) ≤ 3 * 2 ^ a' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd2)
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 1) (by omega)
      have hle3 : arnoldMinPeriod (3 ^ (b' + 1)) ≤ 4 * 3 ^ b' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd3)
      have hleS : arnoldMinPeriod S ≤ S := by
        rw [hmS_c0, hS_c0]
        have hlcm := lcm_le_mul (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1)))
        have hmul : 3 * 2 ^ a' * (4 * 3 ^ b') = 2 ^ (a' + 2) * 3 ^ (b' + 1) := by ring
        calc Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1)))
            ≤ arnoldMinPeriod (2 ^ (a' + 2)) * arnoldMinPeriod (3 ^ (b' + 1)) := hlcm
          _ ≤ (3 * 2 ^ a') * (4 * 3 ^ b') := Nat.mul_le_mul hle2 hle3
          _ = 2 ^ (a' + 2) * 3 ^ (b' + 1) := hmul
      have h2S : 2 ∣ arnoldMinPeriod S := by
        rw [hmS_c0]
        exact h23.trans (Nat.dvd_lcm_right _ _)
      exact hS_small_even h2S (by omega)
  · -- Case c ≥ 1
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    have hm5 : arnoldMinPeriod (5 ^ c) = 2 * 5 ^ c := arnoldMinPeriod_five_pow hc1
    have h25 : 2 ∣ arnoldMinPeriod (5 ^ c) := by rw [hm5]; exact dvd_mul_right 2 _
    have h2S : 2 ∣ arnoldMinPeriod S := by
      rw [hmS]
      exact h25.trans (Nat.dvd_lcm_right _ _)
    match a, b with
    | 0, 0 =>
      have hS5 : S = 5 ^ c := by simp [hSdef]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · right; left; left
        exact ⟨c, hc1, by rw [hN_eq, hS5, mul_one]⟩
      · right; right
        exact hR_gt_1_even h2S (by rw [hS5, hm5]; omega) hRgt
    | 1, 0 =>
      have hS25 : S = 2 * 5 ^ c := by simp [hSdef]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · left
        exact ⟨c, hc1, by rw [hN_eq, hS25, mul_one]⟩
      · right; right
        have hm25 : arnoldMinPeriod S = 3 * S := by
          rw [hS25, arnoldMinPeriod_two_mul_five_pow hc1]
        exact hR_gt_1_even h2S (by omega) hRgt
    | a' + 2, 0 =>
      right; right
      have hSa5 : S = 2 ^ (a' + 2) * 5 ^ c := by simp [hSdef]
      have hdvd2 := arnoldMinPeriod_two_pow_dvd (a := a' + 2) (by omega)
      have hle2 : arnoldMinPeriod (2 ^ (a' + 2)) ≤ 3 * 2 ^ a' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd2)
      have hmS_eq : arnoldMinPeriod S =
          Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (2 * 5 ^ c) := by
        rw [hmS, pow_zero, arnoldMinPeriod_one, Nat.lcm_one_right, hm5]
      have h2le : 2 * arnoldMinPeriod S ≤ 3 * S := by
        rw [hmS_eq, hSa5]
        have hlcm := lcm_le_mul (arnoldMinPeriod (2 ^ (a' + 2))) (2 * 5 ^ c)
        have hmul : 2 * (3 * 2 ^ a' * (2 * 5 ^ c)) = 3 * (2 ^ (a' + 2) * 5 ^ c) := by ring
        calc 2 * Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (2 * 5 ^ c)
            ≤ 2 * (arnoldMinPeriod (2 ^ (a' + 2)) * (2 * 5 ^ c)) := Nat.mul_le_mul_left 2 hlcm
          _ ≤ 2 * ((3 * 2 ^ a') * (2 * 5 ^ c)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hle2)
          _ = 3 * (2 ^ (a' + 2) * 5 ^ c) := hmul
      exact hS_small_even h2S (by omega)
    | 0, b' + 1 =>
      right; right
      have hSb5 : S = 3 ^ (b' + 1) * 5 ^ c := by simp [hSdef]
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 1) (by omega)
      have hle3 : arnoldMinPeriod (3 ^ (b' + 1)) ≤ 4 * 3 ^ b' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd3)
      have hmS_eq : arnoldMinPeriod S =
          Nat.lcm (arnoldMinPeriod (3 ^ (b' + 1))) (arnoldMinPeriod (5 ^ c)) := by
        rw [hmS, pow_zero, arnoldMinPeriod_one, Nat.lcm_one_left]
      have h3le : 3 * arnoldMinPeriod S ≤ 4 * S := by
        rw [hmS_eq, hSb5]
        have hlcm := lcm_le_half_mul_of_even h23 h25
        rw [hm5] at hlcm
        have hmul : 3 * (4 * 3 ^ b' * (2 * 5 ^ c)) = 2 * (4 * (3 ^ (b' + 1) * 5 ^ c)) := by ring
        have hstep : 2 * (3 * Nat.lcm (arnoldMinPeriod (3 ^ (b' + 1))) (2 * 5 ^ c)) ≤
            2 * (4 * (3 ^ (b' + 1) * 5 ^ c)) := by
          calc 2 * (3 * Nat.lcm (arnoldMinPeriod (3 ^ (b' + 1))) (2 * 5 ^ c))
              = 3 * (2 * Nat.lcm (arnoldMinPeriod (3 ^ (b' + 1))) (2 * 5 ^ c)) := by ring
            _ ≤ 3 * (arnoldMinPeriod (3 ^ (b' + 1)) * (2 * 5 ^ c)) := Nat.mul_le_mul_left 3 hlcm
            _ ≤ 3 * ((4 * 3 ^ b') * (2 * 5 ^ c)) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hle3)
            _ = 2 * (4 * (3 ^ (b' + 1) * 5 ^ c)) := hmul
        rw [hm5]
        omega
      exact hS_small_even h2S (by omega)
    | 1, 1 =>
      have hS65 : S = 6 * 5 ^ c := by simp [hSdef]
      rcases eq_or_lt_of_le hR with rfl | hRgt
      · right; left; right
        exact ⟨c, by rw [hN_eq, hS65, mul_one]⟩
      · right; right
        have hm65 : arnoldMinPeriod S = 2 * S := by
          rw [hS65, arnoldMinPeriod_six_mul_five_pow c]
        exact hR_gt_1_even h2S (by omega) hRgt
    | 1, b' + 2 =>
      right; right
      have hS235 : S = (2 * 3 ^ (b' + 2)) * 5 ^ c := by simp [hSdef]
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 2) (by omega)
      have h3dvd : 3 ∣ 4 * 3 ^ (b' + 1) := by
        rw [show 4 * 3 ^ (b' + 1) = 3 * (4 * 3 ^ b') by ring]
        exact dvd_mul_right 3 _
      have hlcm23_dvd : Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2))) ∣
          4 * 3 ^ (b' + 1) := by
        rw [pow_one, arnoldMinPeriod_two]
        exact Nat.lcm_dvd h3dvd (by simpa using hdvd3)
      have hle23 : Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2))) ≤
          4 * 3 ^ (b' + 1) := Nat.le_of_dvd (by positivity) hlcm23_dvd
      have h2_23 : 2 ∣ Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2))) :=
        h23.trans (Nat.dvd_lcm_right _ _)
      have h3le : 3 * arnoldMinPeriod S ≤ 2 * S := by
        rw [hmS, hS235]
        have hlcm := lcm_le_half_mul_of_even h2_23 h25
        rw [hm5] at hlcm
        have hmul : 3 * (4 * 3 ^ (b' + 1) * (2 * 5 ^ c)) =
            2 * (2 * (2 * 3 ^ (b' + 2) * 5 ^ c)) := by ring
        have hstep : 2 * (3 * Nat.lcm
              (Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2)))) (2 * 5 ^ c)) ≤
            2 * (2 * (2 * 3 ^ (b' + 2) * 5 ^ c)) := by
          calc _ = 3 * (2 * Nat.lcm
                (Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2)))) (2 * 5 ^ c)) :=
                by ring
            _ ≤ 3 * (Nat.lcm (arnoldMinPeriod (2 ^ 1)) (arnoldMinPeriod (3 ^ (b' + 2))) *
                  (2 * 5 ^ c)) := Nat.mul_le_mul_left 3 hlcm
            _ ≤ 3 * ((4 * 3 ^ (b' + 1)) * (2 * 5 ^ c)) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hle23)
            _ = 2 * (2 * (2 * 3 ^ (b' + 2) * 5 ^ c)) := hmul
        rw [hm5]
        omega
      exact hS_small_even h2S (by omega)
    | a' + 2, b' + 1 =>
      right; right
      have hdvd2 := arnoldMinPeriod_two_pow_dvd (a := a' + 2) (by omega)
      have hle2 : arnoldMinPeriod (2 ^ (a' + 2)) ≤ 3 * 2 ^ a' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd2)
      obtain ⟨hdvd3, h23⟩ := arnoldMinPeriod_three_pow_bound (b := b' + 1) (by omega)
      have hle3 : arnoldMinPeriod (3 ^ (b' + 1)) ≤ 4 * 3 ^ b' :=
        Nat.le_of_dvd (by positivity) (by simpa using hdvd3)
      have hle23 : Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1))) ≤
          2 ^ (a' + 2) * 3 ^ (b' + 1) := by
        have hlcm := lcm_le_mul (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1)))
        have hmul : 3 * 2 ^ a' * (4 * 3 ^ b') = 2 ^ (a' + 2) * 3 ^ (b' + 1) := by ring
        calc _ ≤ arnoldMinPeriod (2 ^ (a' + 2)) * arnoldMinPeriod (3 ^ (b' + 1)) := hlcm
          _ ≤ (3 * 2 ^ a') * (4 * 3 ^ b') := Nat.mul_le_mul hle2 hle3
          _ = 2 ^ (a' + 2) * 3 ^ (b' + 1) := hmul
      have h2_23 : 2 ∣
          Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1))) :=
        h23.trans (Nat.dvd_lcm_right _ _)
      have hleS : arnoldMinPeriod S ≤ S := by
        rw [hmS, hSdef]
        have hlcm := lcm_le_half_mul_of_even h2_23 h25
        rw [hm5] at hlcm
        have hstep : 2 * Nat.lcm
              (Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1))))
              (2 * 5 ^ c) ≤ 2 * (2 ^ (a' + 2) * 3 ^ (b' + 1) * 5 ^ c) := by
          calc _ ≤ Nat.lcm (arnoldMinPeriod (2 ^ (a' + 2))) (arnoldMinPeriod (3 ^ (b' + 1))) *
                (2 * 5 ^ c) := hlcm
            _ ≤ (2 ^ (a' + 2) * 3 ^ (b' + 1)) * (2 * 5 ^ c) :=
                Nat.mul_le_mul_right _ hle23
            _ = 2 * (2 ^ (a' + 2) * 3 ^ (b' + 1) * 5 ^ c) := by ring
        rw [hm5]
        omega
      exact hS_small_even h2S (by omega)

/-- Theorem 1, eq. `eq.1` (`main.tex:175-178`): for every `N ≥ 1`, `m_N ≤ 3 * N`. -/
theorem theorem1_eq1 {N : ℕ} (hN : 1 ≤ N) : arnoldMinPeriod N ≤ 3 * N := by
  rcases arnoldMinPeriod_trichotomy hN with ⟨y, hy, rfl⟩ | (⟨y, hy, rfl⟩ | ⟨y, rfl⟩) | hle
  · rw [arnoldMinPeriod_two_mul_five_pow hy]
  · rw [arnoldMinPeriod_five_pow hy]; omega
  · rw [arnoldMinPeriod_six_mul_five_pow y]; omega
  · omega

/-- Theorem 1, eq. `eq.2` (`main.tex:179-183`): for `N ≥ 1`,
`m_N = 3 * N ↔ ∃ y ≥ 1, N = 2 * 5 ^ y`. -/
theorem theorem1_eq2 {N : ℕ} (hN : 1 ≤ N) :
    arnoldMinPeriod N = 3 * N ↔ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y := by
  constructor
  · intro heq
    rcases arnoldMinPeriod_trichotomy hN with h25 | (⟨y, hy, rfl⟩ | ⟨y, rfl⟩) | hle
    · exact h25
    · rw [arnoldMinPeriod_five_pow hy] at heq; omega
    · rw [arnoldMinPeriod_six_mul_five_pow y] at heq; omega
    · omega
  · rintro ⟨y, hy, rfl⟩
    exact arnoldMinPeriod_two_mul_five_pow hy

/-- Theorem 1, eq. `eq.3` (`main.tex:184-188`): for every `N ≥ 1` not of the form `2 * 5^y`
(`y ≥ 1`), `m_N ≤ 2 * N`. -/
theorem theorem1_eq3 {N : ℕ} (hN : 1 ≤ N) (hnot : ¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y) :
    arnoldMinPeriod N ≤ 2 * N := by
  rcases arnoldMinPeriod_trichotomy hN with h25 | (⟨y, hy, rfl⟩ | ⟨y, rfl⟩) | hle
  · exact absurd h25 hnot
  · rw [arnoldMinPeriod_five_pow hy]
  · rw [arnoldMinPeriod_six_mul_five_pow y]
  · omega

/-- Theorem 1, eq. `eq.4` (`main.tex:189-193`): for `N ≥ 1`,
`m_N = 2 * N ↔ (∃ y ≥ 1, N = 5 ^ y) ∨ (∃ y, N = 6 * 5 ^ y)`. -/
theorem theorem1_eq4 {N : ℕ} (hN : 1 ≤ N) :
    arnoldMinPeriod N = 2 * N ↔
      (∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y) := by
  constructor
  · intro heq
    rcases arnoldMinPeriod_trichotomy hN with ⟨y, hy, rfl⟩ | h2N | hle
    · rw [arnoldMinPeriod_two_mul_five_pow hy] at heq
      have : 0 < 2 * 5 ^ y := by positivity
      omega
    · exact h2N
    · omega
  · rintro (⟨y, hy, rfl⟩ | ⟨y, rfl⟩)
    · exact arnoldMinPeriod_five_pow hy
    · exact arnoldMinPeriod_six_mul_five_pow y

/-- Theorem 1, eq. `eq.5` (`main.tex:194-198`, integer form): for every `N ≥ 1` outside
equations `eq.2` and `eq.4`, `7 * m_N ≤ 12 * N`. -/
theorem theorem1_eq5 {N : ℕ} (hN : 1 ≤ N)
    (hnot2 : ¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y)
    (hnot4 : ¬ ((∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y))) :
    7 * arnoldMinPeriod N ≤ 12 * N := by
  rcases arnoldMinPeriod_trichotomy hN with h25 | h2N | hle
  · exact absurd h25 hnot2
  · exact absurd h2N hnot4
  · exact hle

/-- Theorem 1, eq. `eq.5` (`main.tex:194-198`, rational form): `m_N ≤ (12 / 7) * N`. -/
theorem theorem1_eq5_rat {N : ℕ} (hN : 1 ≤ N)
    (hnot2 : ¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y)
    (hnot4 : ¬ ((∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y))) :
    (arnoldMinPeriod N : ℚ) ≤ (12 / 7 : ℚ) * (N : ℚ) := by
  have h := theorem1_eq5 hN hnot2 hnot4
  have hq : (7 : ℚ) * (arnoldMinPeriod N : ℚ) ≤ (12 : ℚ) * (N : ℚ) := by exact_mod_cast h
  linarith

/-- Theorem 1, eq. `eq.5` (`main.tex:194-198`, real form): `m_N ≤ (12 / 7) * N`. -/
theorem theorem1_eq5_real {N : ℕ} (hN : 1 ≤ N)
    (hnot2 : ¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y)
    (hnot4 : ¬ ((∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y))) :
    (arnoldMinPeriod N : ℝ) ≤ (12 / 7 : ℝ) * (N : ℝ) := by
  have h := theorem1_eq5 hN hnot2 hnot4
  have hr : (7 : ℝ) * (arnoldMinPeriod N : ℝ) ≤ (12 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- Combined Theorem 1 (`main.tex:173-199`, Dyson & Falk 1992): all five periodicity bounds
and equality characterizations for Arnold's discrete cat map modulo `N ≥ 1`. -/
theorem theorem1_dyson_falk {N : ℕ} (hN : 1 ≤ N) :
    arnoldMinPeriod N ≤ 3 * N ∧
    (arnoldMinPeriod N = 3 * N ↔ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y) ∧
    ((¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y) → arnoldMinPeriod N ≤ 2 * N) ∧
    (arnoldMinPeriod N = 2 * N ↔
      (∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y)) ∧
    ((¬ ∃ y : ℕ, 1 ≤ y ∧ N = 2 * 5 ^ y) →
      (¬ ((∃ y : ℕ, 1 ≤ y ∧ N = 5 ^ y) ∨ (∃ y : ℕ, N = 6 * 5 ^ y))) →
      (arnoldMinPeriod N : ℝ) ≤ (12 / 7 : ℝ) * (N : ℝ)) :=
  ⟨theorem1_eq1 hN, theorem1_eq2 hN, theorem1_eq3 hN, theorem1_eq4 hN, theorem1_eq5_real hN⟩

/-- Sharpness witnesses for Theorem 1:
`m_{10} = 30 = 3 * 10`, `m_5 = 10 = 2 * 5`, `m_6 = 12 = 2 * 6`, and `m_{14} = 24 = (12/7) * 14`,
along with the `y = 0` boundary values `m_1 = 1 ≠ 2 * 1` and `m_2 = 3 ≠ 3 * 2`. -/
theorem theorem1_sharpness_witnesses :
    arnoldMinPeriod 10 = 30 ∧
    arnoldMinPeriod 5 = 10 ∧
    arnoldMinPeriod 6 = 12 ∧
    arnoldMinPeriod 14 = 24 ∧
    arnoldMinPeriod 1 = 1 ∧
    arnoldMinPeriod 2 = 3 := by
  have hm10 : arnoldMinPeriod 10 = 30 := by
    simpa using arnoldMinPeriod_two_mul_five_pow (y := 1) le_rfl
  have hm14 : arnoldMinPeriod 14 = 24 := by
    have hcop : Nat.Coprime 2 7 := by decide
    rw [show (14 : ℕ) = 2 * 7 from rfl, arnoldMinPeriod_mul_of_coprime hcop,
      arnoldMinPeriod_two, arnoldMinPeriod_seven]
    decide
  exact ⟨hm10, arnoldMinPeriod_five, arnoldMinPeriod_six, hm14,
    arnoldMinPeriod_one, arnoldMinPeriod_two⟩

end Papers.arxiv_2208_06002
