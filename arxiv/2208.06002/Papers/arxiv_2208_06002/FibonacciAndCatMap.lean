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

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2208_06002.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arnold's Cat Map Dynamics and Fibonacci Matrix Identities (`arXiv:2208.06002`)

Formalizes Section 4 (`main.tex:98-129`) and Section 5.2.2 (`main.tex:202-217`) of
Awnon Bhowmik, Emon Hossain, and Mahmudul Hasan,
*"A review of cryptosystems based on multi layer chaotic mappings"* (`arXiv:2208.06002`).

## Main results

- `Papers.arxiv_2208_06002.arnoldTorusMap_leftInverse`,
  `Papers.arxiv_2208_06002.arnoldTorusMap_rightInverse`,
  `Papers.arxiv_2208_06002.arnoldFractMap_leftInverse`,
  `Papers.arxiv_2208_06002.arnoldFractMap_rightInverse`: invertibility of Arnold's cat map
  on `(ℝ/ℤ)²` and `[0, 1)²` (Section 4, eq. `eq:arnold_inv`, `main.tex:104-114`).
- `Papers.arxiv_2208_06002.genCatMapZMod_leftInverse`,
  `Papers.arxiv_2208_06002.genCatMapZMod_rightInverse`,
  `Papers.arxiv_2208_06002.arnoldCatMapZMod_periodic`,
  `Papers.arxiv_2208_06002.genCatMapZMod_periodic`: invertibility and finite periodicity
  (Poincaré recurrence on finite `(ZMod N)²`) of the discrete standard and generalized cat maps.
- `Papers.arxiv_2208_06002.fib_zero_eq`, `Papers.arxiv_2208_06002.fib_one_eq`,
  `Papers.arxiv_2208_06002.fib_recurrence`: Definition 2 (`main.tex:205-208`).
- `Papers.arxiv_2208_06002.fibMatrix_pow`, `Papers.arxiv_2208_06002.fibMatrix_sq`,
  `Papers.arxiv_2208_06002.arnoldCatMatrix_pow`: matrix-power formulas for `F^n` and `A^n`
  in terms of Fibonacci numbers (Section 5.2.2, `main.tex:212-214`).
- `Papers.arxiv_2208_06002.arnoldCatMatrixZMod_pow_eq_one_iff`,
  `Papers.arxiv_2208_06002.arnoldMinPeriod_eq_sInf_fib`: characterization of the minimal
  period `m_N` via `F_{2n-1} ≡ 1 (mod N)` and `F_{2n} ≡ 0 (mod N)` (`main.tex:216`).
- Exact values `arnoldMinPeriod 1 = 1`, `arnoldMinPeriod 2 = 3`, `arnoldMinPeriod 3 = 4`,
  `arnoldMinPeriod 4 = 3`, `arnoldMinPeriod 5 = 10`, `arnoldMinPeriod 6 = 12`,
  `arnoldMinPeriod 7 = 8`.
-/

public section

namespace Papers.arxiv_2208_06002

/-! ### Continuous Torus and `[0, 1)²` Invertibility (Section 4) -/

/-- `arnoldTorusMapInv` is a left inverse to `arnoldTorusMap` on `(ℝ/ℤ)²`
(Section 4, eq. `eq:arnold_inv`, `main.tex:104-114`). -/
theorem arnoldTorusMap_leftInverse :
    Function.LeftInverse arnoldTorusMapInv arnoldTorusMap := by
  intro ⟨x, y⟩
  simp only [arnoldTorusMap_apply, arnoldTorusMapInv_apply, Prod.mk.injEq]
  constructor <;> abel

/-- `arnoldTorusMapInv` is a right inverse to `arnoldTorusMap` on `(ℝ/ℤ)²`
(Section 4, eq. `eq:arnold_inv`, `main.tex:104-114`). -/
theorem arnoldTorusMap_rightInverse :
    Function.RightInverse arnoldTorusMapInv arnoldTorusMap := by
  intro ⟨x, y⟩
  simp only [arnoldTorusMap_apply, arnoldTorusMapInv_apply, Prod.mk.injEq]
  constructor <;> abel

/-- `arnoldFractMap` maps `ℝ × ℝ` into `[0, 1) × [0, 1)`. -/
theorem arnoldFractMap_mem_unitSquare (p : ℝ × ℝ) :
    (arnoldFractMap p).1 ∈ Set.Ico (0 : ℝ) 1 ∧ (arnoldFractMap p).2 ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [arnoldFractMap_apply, Set.mem_Ico]
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- `arnoldFractMapInv` is a left inverse to `arnoldFractMap` on `[0, 1) × [0, 1)`
(Section 4, `main.tex:101-114`). -/
theorem arnoldFractMap_leftInverse {p : ℝ × ℝ}
    (h1 : p.1 ∈ Set.Ico (0 : ℝ) 1) (h2 : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    arnoldFractMapInv (arnoldFractMap p) = p := by
  rcases p with ⟨x, y⟩
  simp only [arnoldFractMap_apply, arnoldFractMapInv_apply, Prod.mk.injEq]
  have hf1 : Int.fract (x + y) = x + y - (⌊x + y⌋ : ℤ) := by
    linarith [Int.fract_add_floor (x + y)]
  have hf2 : Int.fract (x + 2 * y) = x + 2 * y - (⌊x + 2 * y⌋ : ℤ) := by
    linarith [Int.fract_add_floor (x + 2 * y)]
  constructor
  · have hEq : 2 * Int.fract (x + y) - Int.fract (x + 2 * y) =
        x + ((-2 * ⌊x + y⌋ + ⌊x + 2 * y⌋ : ℤ) : ℝ) := by
      rw [hf1, hf2]; push_cast; ring
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr h1]
  · have hEq : -Int.fract (x + y) + Int.fract (x + 2 * y) =
        y + ((⌊x + y⌋ - ⌊x + 2 * y⌋ : ℤ) : ℝ) := by
      rw [hf1, hf2]; push_cast; ring
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr h2]

/-- `arnoldFractMapInv` is a right inverse to `arnoldFractMap` on `[0, 1) × [0, 1)`
(Section 4, `main.tex:101-114`). -/
theorem arnoldFractMap_rightInverse {p : ℝ × ℝ}
    (h1 : p.1 ∈ Set.Ico (0 : ℝ) 1) (h2 : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    arnoldFractMap (arnoldFractMapInv p) = p := by
  rcases p with ⟨x, y⟩
  simp only [arnoldFractMap_apply, arnoldFractMapInv_apply, Prod.mk.injEq]
  have hf1 : Int.fract (2 * x - y) = 2 * x - y - (⌊2 * x - y⌋ : ℤ) := by
    linarith [Int.fract_add_floor (2 * x - y)]
  have hf2 : Int.fract (-x + y) = -x + y - (⌊-x + y⌋ : ℤ) := by
    linarith [Int.fract_add_floor (-x + y)]
  constructor
  · have hEq : Int.fract (2 * x - y) + Int.fract (-x + y) =
        x + ((-⌊2 * x - y⌋ - ⌊-x + y⌋ : ℤ) : ℝ) := by
      rw [hf1, hf2]; push_cast; ring
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr h1]
  · have hEq : Int.fract (2 * x - y) + 2 * Int.fract (-x + y) =
        y + ((-⌊2 * x - y⌋ - 2 * ⌊-x + y⌋ : ℤ) : ℝ) := by
      rw [hf1, hf2]; push_cast; ring
    rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr h2]

/-! ### Discrete Cat Map Invertibility and Periodicity (Section 4) -/

/-- `genCatMapInvZMod a b M` is a left inverse to `genCatMapZMod a b M`. -/
theorem genCatMapZMod_leftInverse (a b : ℤ) (M : ℕ) :
    Function.LeftInverse (genCatMapInvZMod a b M) (genCatMapZMod a b M) := by
  intro v
  rw [genCatMapInvZMod_eq_mulVec, genCatMapZMod_eq_mulVec, Matrix.mulVec_mulVec,
    genCatMatrixInvZMod_mul, Matrix.one_mulVec]

/-- `genCatMapInvZMod a b M` is a right inverse to `genCatMapZMod a b M`. -/
theorem genCatMapZMod_rightInverse (a b : ℤ) (M : ℕ) :
    Function.RightInverse (genCatMapInvZMod a b M) (genCatMapZMod a b M) := by
  intro v
  rw [genCatMapZMod_eq_mulVec, genCatMapInvZMod_eq_mulVec, Matrix.mulVec_mulVec,
    genCatMatrixZMod_mul_inv, Matrix.one_mulVec]

/-- `arnoldCatMapInvZMod M` is a left inverse to `arnoldCatMapZMod M`. -/
theorem arnoldCatMapZMod_leftInverse (M : ℕ) :
    Function.LeftInverse (arnoldCatMapInvZMod M) (arnoldCatMapZMod M) := by
  intro v
  rw [arnoldCatMapInvZMod_eq_mulVec, arnoldCatMapZMod_eq_mulVec, Matrix.mulVec_mulVec,
    arnoldCatMatrixInvZMod_mul, Matrix.one_mulVec]

/-- `arnoldCatMapInvZMod M` is a right inverse to `arnoldCatMapZMod M`. -/
theorem arnoldCatMapZMod_rightInverse (M : ℕ) :
    Function.RightInverse (arnoldCatMapInvZMod M) (arnoldCatMapZMod M) := by
  intro v
  rw [arnoldCatMapZMod_eq_mulVec, arnoldCatMapInvZMod_eq_mulVec, Matrix.mulVec_mulVec,
    arnoldCatMatrixZMod_mul_inv, Matrix.one_mulVec]

/-- `k` iterations of `genCatMapZMod a b M` equal multiplication by `G_{a,b}^k mod M`. -/
theorem genCatMapZMod_iterate (a b : ℤ) (M k : ℕ) (v : Fin 2 → ZMod M) :
    (genCatMapZMod a b M)^[k] v = (genCatMatrixZMod a b M ^ k).mulVec v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, genCatMapZMod_eq_mulVec, Matrix.mulVec_mulVec,
      ← pow_succ]

/-- `k` iterations of `arnoldCatMapZMod M` equal multiplication by `A^k mod M`. -/
theorem arnoldCatMapZMod_iterate (M k : ℕ) (v : Fin 2 → ZMod M) :
    (arnoldCatMapZMod M)^[k] v = (arnoldCatMatrixZMod M ^ k).mulVec v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, arnoldCatMapZMod_eq_mulVec, Matrix.mulVec_mulVec,
      ← pow_succ]

/-- Finite periodicity of the discrete generalized cat map modulo `N`
(Poincaré recurrence on `(ZMod N)²`, Section 4, `main.tex:124-129`). -/
theorem genCatMapZMod_periodic (a b : ℤ) (N : ℕ) (v : Fin 2 → ZMod N) :
    (genCatMapZMod a b N)^[genCatMinPeriod a b N] v = v := by
  rw [genCatMapZMod_iterate, genCatMatrixZMod_pow_minPeriod, Matrix.one_mulVec]

/-- Finite periodicity of Arnold's discrete cat map modulo `N`
(Definition 1, `main.tex:124-129`). -/
theorem arnoldCatMapZMod_periodic (N : ℕ) (v : Fin 2 → ZMod N) :
    (arnoldCatMapZMod N)^[arnoldMinPeriod N] v = v := by
  rw [arnoldCatMapZMod_iterate, arnoldCatMatrixZMod_pow_minPeriod, Matrix.one_mulVec]

/-! ### Definition 2 and Fibonacci Matrix Powers (Section 5.2.2) -/

/-- Definition 2 (`main.tex:205-208`): `F_0 = 0`. -/
theorem fib_zero_eq : fib 0 = 0 := Nat.fib_zero

/-- Definition 2 (`main.tex:205-208`): `F_1 = 1`. -/
theorem fib_one_eq : fib 1 = 1 := Nat.fib_one

/-- Definition 2 (`main.tex:205-208`): `F_n = F_{n-1} + F_{n-2}` for `n ≥ 2`. -/
theorem fib_recurrence {n : ℕ} (hn : 2 ≤ n) : fib n = fib (n - 1) + fib (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  change Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k
  rw [Nat.fib_add_two]
  omega

/-- Powers of the Fibonacci matrix `F = [[0, 1], [1, 1]]` for `n ≥ 1`
(Section 5.2.2, `main.tex:212`). -/
theorem fibMatrix_pow {n : ℕ} (hn : 1 ≤ n) :
    fibMatrix ^ n =
      Matrix.of ![![(fib (n - 1) : ℤ), (fib n : ℤ)], ![(fib n : ℤ), (fib (n + 1) : ℤ)]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

/-- `F^2 = A` (Section 5.2.2, `main.tex:213`). -/
theorem fibMatrix_sq : fibMatrix ^ 2 = arnoldCatMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `F^2 = A` modulo `N`. -/
theorem fibMatrixZMod_sq (N : ℕ) : fibMatrixZMod N ^ 2 = arnoldCatMatrixZMod N := by
  ext i j
  simp [fibMatrixZMod_pow, fibMatrix_sq]

/-- Powers of Arnold's cat map matrix `A^n` in terms of Fibonacci numbers for `n ≥ 1`
(Section 5.2.2, `main.tex:214`). -/
theorem arnoldCatMatrix_pow {n : ℕ} (hn : 1 ≤ n) :
    arnoldCatMatrix ^ n =
      Matrix.of ![![(fib (2 * n - 1) : ℤ), (fib (2 * n) : ℤ)],
                  ![(fib (2 * n) : ℤ), (fib (2 * n + 1) : ℤ)]] := by
  rw [← fibMatrix_sq, ← pow_mul]
  exact fibMatrix_pow (by omega)

/-- Characterization of `A^n ≡ I (mod N)` via Fibonacci congruences
(Section 5.2.2, `main.tex:216`): `A^n ≡ I (mod N) ↔ F_{2n-1} ≡ 1 (mod N) ∧ F_{2n} ≡ 0 (mod N)`. -/
theorem arnoldCatMatrixZMod_pow_eq_one_iff (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    arnoldCatMatrixZMod N ^ n = 1 ↔
      fib (2 * n - 1) ≡ 1 [MOD N] ∧ fib (2 * n) ≡ 0 [MOD N] := by
  rw [arnoldCatMatrixZMod_pow, arnoldCatMatrix_pow hn]
  have hfib_succ : fib (2 * n + 1) = fib (2 * n - 1) + fib (2 * n) := by
    have h2 : 2 ≤ 2 * n + 1 := by omega
    have hrec := fib_recurrence h2
    have he1 : 2 * n + 1 - 1 = 2 * n := by omega
    have he2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    rw [he1, he2] at hrec
    omega
  constructor
  · intro h
    have h00 : ((fib (2 * n - 1) : ℤ) : ZMod N) = 1 := by
      simpa using congrArg (fun M ↦ M 0 0) h
    have h01 : ((fib (2 * n) : ℤ) : ZMod N) = 0 := by
      simpa using congrArg (fun M ↦ M 0 1) h
    constructor
    · rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h00
    · rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h01
  · rintro ⟨h1, h0⟩
    have hz1 : (fib (2 * n - 1) : ZMod N) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    have hz0 : (fib (2 * n) : ZMod N) = 0 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
    have hz2 : (fib (2 * n + 1) : ZMod N) = 1 := by
      rw [hfib_succ, Nat.cast_add, hz1, hz0, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hz1, hz0, hz2]

/-- Minimal period `m_N` expressed via Fibonacci congruences (Section 5.2.2, `main.tex:216`). -/
theorem arnoldMinPeriod_eq_sInf_fib {N : ℕ} [NeZero N] :
    arnoldMinPeriod N =
      sInf {n : ℕ | 0 < n ∧ fib (2 * n - 1) ≡ 1 [MOD N] ∧ fib (2 * n) ≡ 0 [MOD N]} := by
  rw [arnoldMinPeriod_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨hn, hpow⟩
    exact ⟨hn, (arnoldCatMatrixZMod_pow_eq_one_iff N hn).mp hpow⟩
  · rintro ⟨hn, hfib⟩
    exact ⟨hn, (arnoldCatMatrixZMod_pow_eq_one_iff N hn).mpr hfib⟩

/-! ### Exact Minimal Periods for Small Moduli -/

private theorem arnoldMinPeriod_eq_of_fib {N k : ℕ} (hk : 0 < k)
    (hpow : fib (2 * k - 1) ≡ 1 [MOD N] ∧ fib (2 * k) ≡ 0 [MOD N])
    (hmin : ∀ d, d ∣ k → d < k → 0 < d →
      ¬ (fib (2 * d - 1) ≡ 1 [MOD N] ∧ fib (2 * d) ≡ 0 [MOD N])) :
    arnoldMinPeriod N = k := by
  have hdvd : arnoldMinPeriod N ∣ k :=
    (arnoldMinPeriod_dvd_iff N k).mpr ((arnoldCatMatrixZMod_pow_eq_one_iff N hk).mpr hpow)
  have hpos : 0 < arnoldMinPeriod N := Nat.pos_of_dvd_of_pos hdvd hk
  have hle : arnoldMinPeriod N ≤ k := Nat.le_of_dvd hk hdvd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    exact hmin (arnoldMinPeriod N) hdvd hlt hpos
      ((arnoldCatMatrixZMod_pow_eq_one_iff N hpos).mp (arnoldCatMatrixZMod_pow_minPeriod N))
  · exact heq

/-- `m_1 = 1`. -/
theorem arnoldMinPeriod_one : arnoldMinPeriod 1 = 1 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d _ hlt hpos
  omega

/-- `m_2 = 3`. -/
theorem arnoldMinPeriod_two : arnoldMinPeriod 2 = 3 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 2 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

/-- `m_3 = 4`. -/
theorem arnoldMinPeriod_three : arnoldMinPeriod 3 = 4 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 3 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

/-- `m_4 = 3`. -/
theorem arnoldMinPeriod_four : arnoldMinPeriod 4 = 3 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 2 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

/-- `m_5 = 10` (witnessing `m_5 = 2 * 5`, Theorem 1 eq. `eq.4`). -/
theorem arnoldMinPeriod_five : arnoldMinPeriod 5 = 10 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 9 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

/-- `m_6 = 12` (witnessing `m_6 = 2 * 6`, Theorem 1 eq. `eq.4` at `y = 0`). -/
theorem arnoldMinPeriod_six : arnoldMinPeriod 6 = 12 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 11 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

/-- `m_7 = 8`. -/
theorem arnoldMinPeriod_seven : arnoldMinPeriod 7 = 8 := by
  refine arnoldMinPeriod_eq_of_fib (by omega) ⟨by decide, by decide⟩ ?_
  intro d hdvd hlt hpos
  have hle : d ≤ 7 := by omega
  interval_cases d <;> first | exact absurd hdvd (by decide) | decide

end Papers.arxiv_2208_06002
