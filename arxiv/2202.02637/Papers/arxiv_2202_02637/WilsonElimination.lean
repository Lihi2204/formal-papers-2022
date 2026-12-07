module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2202_02637.WilsonOperator

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2202_02637.EliminationIdentities

/-!
# Section 2 Elimination for the Wilson Quadratic-Lattice Operator (`arXiv:2202.02637v3`)

Establishes the uniform cleared-denominator Section 2 elimination identities for the quadratic
Wilson difference and averaging operators `wilsonDeriv c` and `wilsonAvg c` (`c : K`, including
`c = 0` for the classical derivative `derivative`, `c = -1` for continuous dual Hahn / Wilson,
and `c = 1` for quadratic Hahn / Racah), and proves the unconditional second-order equation
`wilsonElim_exists_secondOrder_eq_of_threeTerm` from coupled three-term recurrences for `(P_n)` and
`(P_n^{[k]})`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section WilsonSection2Elimination

variable {K : Type*} [Field K] [CharZero K]

/-- Monic `k`-th `wilsonDeriv c`-shifted derivative sequence `P_n^{[k]}`. -/
noncomputable def monicWilsonDerivSeq (c : K) (P : ℕ → K[X]) (k n : ℕ) : K[X] :=
  C ((Nat.factorial n : K) / (Nat.factorial (n + k) : K)) * (wilsonDeriv c)^[k] (P (n + k))

omit [CharZero K] in
/-- Explicit definition of `monicWilsonDerivSeq`. -/
theorem monicWilsonDerivSeq_def (c : K) (P : ℕ → K[X]) (k n : ℕ) :
    monicWilsonDerivSeq c P k n =
      C ((Nat.factorial n : K) / (Nat.factorial (n + k) : K)) *
        (wilsonDeriv c)^[k] (P (n + k)) := by rfl

@[simp] theorem monicWilsonDerivSeq_zero (c : K) (P : ℕ → K[X]) (n : ℕ) :
    monicWilsonDerivSeq c P 0 n = P n := by
  have hfn : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [monicWilsonDerivSeq, div_self hfn]

theorem wilsonDeriv_monicWilsonDerivSeq_succ (c : K) (P : ℕ → K[X]) (k n : ℕ) :
    wilsonDeriv c (monicWilsonDerivSeq c P k (n + 1)) =
      C ((n + 1 : K)) * monicWilsonDerivSeq c P (k + 1) n := by
  rw [monicWilsonDerivSeq, wilsonDeriv_C_mul, monicWilsonDerivSeq,
    ← Function.iterate_succ_apply' (wilsonDeriv c) k,
    show n + 1 + k = n + (k + 1) by omega, ← mul_assoc, ← map_mul]
  congr 2
  have hfn : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hfn, hfn1]

private lemma monic_and_natDegree_wilsonDeriv_iterate (c : K) {p : K[X]} {m : ℕ}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = m) :
    ∀ k ≤ m, ((wilsonDeriv c)^[k] p).natDegree = m - k ∧
      ((wilsonDeriv c)^[k] p).leadingCoeff =
        (Nat.factorial m : K) / (Nat.factorial (m - k) : K)
  | 0, _ => by
      have hfm : (Nat.factorial m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simpa [hp_deg, div_self hfm] using hp_monic.leadingCoeff
  | k + 1, hk => by
      have ih := monic_and_natDegree_wilsonDeriv_iterate c hp_monic hp_deg k (by omega)
      have hdeg1 : 1 ≤ ((wilsonDeriv c)^[k] p).natDegree := by rw [ih.1]; omega
      have hd := natDegree_wilsonDeriv c hdeg1
      rw [Function.iterate_succ_apply', hd.1, hd.2, ih.1, ih.2]
      refine ⟨by omega, ?_⟩
      have hmk_eq : m - k = (m - (k + 1)) + 1 := by omega
      have hfm1 : ((m - (k + 1) : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast (by omega : m - (k + 1) + 1 ≠ 0)
      have hff : (Nat.factorial (m - (k + 1)) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      conv_lhs => rw [hmk_eq, Nat.factorial_succ]
      push_cast
      field_simp [hfm1, hff]

theorem monic_monicWilsonDerivSeq (c : K) {P : ℕ → K[X]}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m) (k n : ℕ) :
    (monicWilsonDerivSeq c P k n).Monic ∧ (monicWilsonDerivSeq c P k n).natDegree = n := by
  have h := monic_and_natDegree_wilsonDeriv_iterate c (hP (n + k)).1 (hP (n + k)).2 k (by omega)
  rw [Nat.add_sub_cancel_right] at h
  have hfn : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfnk : (Nat.factorial (n + k) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hc0 : (Nat.factorial n : K) / (Nat.factorial (n + k) : K) ≠ 0 := div_ne_zero hfn hfnk
  refine ⟨?_, ?_⟩
  · rw [monicWilsonDerivSeq, Monic, leadingCoeff_mul, leadingCoeff_C, h.2]
    field_simp [hfn, hfnk]
  · rw [monicWilsonDerivSeq, natDegree_C_mul hc0, h.1]

/-- Section 2 linear polynomial `D_n` for `wilsonDeriv c`. -/
noncomputable def wilsonElimD (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  let U := C_k (n - 1) / ((n - 1 : ℕ) : K)
  let V := C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)
  C (U - V) * X + C (((k : K) ^ 2 * c / 4 - B (n + k - 1)) * U + B_k (n - 1) * V)

omit [CharZero K] in
/-- Explicit definition of `wilsonElimD`. -/
theorem wilsonElimD_def (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    wilsonElimD c B C_rec B_k C_k k n =
      C (C_k (n - 1) / ((n - 1 : ℕ) : K) - C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)) * X +
        C (((k : K) ^ 2 * c / 4 - B (n + k - 1)) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) +
          B_k (n - 1) * (C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K))) := by rfl

/-- Averaged shifted polynomial `D_sharp_n = S_c(D_n) + C (k * c / 2 * C_k(n-1) / (n-1))`. -/
noncomputable def wilsonElimDSharp (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  wilsonAvg c (wilsonElimD c B C_rec B_k C_k k n) +
    C ((k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) * c / 2)

omit [CharZero K] in
/-- Explicit definition of `wilsonElimDSharp`. -/
theorem wilsonElimDSharp_def (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    wilsonElimDSharp c B C_rec B_k C_k k n =
      wilsonAvg c (wilsonElimD c B C_rec B_k C_k k n) +
        C ((k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) * c / 2) := by rfl

/-- Section 2 scalar `E_n` for `wilsonDeriv c`. -/
def wilsonElimE (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  (k + 1 : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) -
    C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)

omit [CharZero K] in
/-- Explicit definition of `wilsonElimE`. -/
theorem wilsonElimE_def (C_rec C_k : ℕ → K) (k n : ℕ) :
    wilsonElimE C_rec C_k k n =
      (k + 1 : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) -
        C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K) := by rfl

/-- Section 2 scalar `F_n` for `wilsonDeriv c`. -/
def wilsonElimF (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  ((n + k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) -
    (n : K) * (C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K))) / (n + 1 : K)

omit [CharZero K] in
/-- Explicit definition of `wilsonElimF`. -/
theorem wilsonElimF_def (C_rec C_k : ℕ → K) (k n : ℕ) :
    wilsonElimF C_rec C_k k n =
      ((n + k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) -
        (n : K) * (C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K))) / (n + 1 : K) := by rfl

/-- Section 2 linear polynomial `\widetilde{D}_n` for `wilsonDeriv c`. -/
noncomputable def wilsonElimDTilde (c : K) (B B_k : ℕ → K) (k n : ℕ) : K[X] :=
  C ((k : K) / ((n + 1 : K) * (n + 2 : K))) * X +
    C ((B (n + k) - (n + k + 1 : K) / (n + 1 : K) * B_k n -
      (k : K) ^ 2 * c / 4) / (n + 2 : K))

omit [CharZero K] in
/-- Explicit definition of `wilsonElimDTilde`. -/
theorem wilsonElimDTilde_def (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    wilsonElimDTilde c B B_k k n =
      C ((k : K) / ((n + 1 : K) * (n + 2 : K))) * X +
        C ((B (n + k) - (n + k + 1 : K) / (n + 1 : K) * B_k n -
          (k : K) ^ 2 * c / 4) / (n + 2 : K)) := by rfl

/-- Averaged shifted polynomial `\widetilde{D}_sharp_n = S_c(\widetilde{D}_n) - C (k/(n+2)*c/2)`. -/
noncomputable def wilsonElimDTildeSharp (c : K) (B B_k : ℕ → K) (k n : ℕ) : K[X] :=
  wilsonAvg c (wilsonElimDTilde c B B_k k n) - C ((k : K) / (n + 2 : K) * c / 2)

omit [CharZero K] in
/-- Explicit definition of `wilsonElimDTildeSharp`. -/
theorem wilsonElimDTildeSharp_def (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    wilsonElimDTildeSharp c B B_k k n =
      wilsonAvg c (wilsonElimDTilde c B B_k k n) - C ((k : K) / (n + 2 : K) * c / 2) := by rfl

/-- Section 2 scalar `\widetilde{E}_n` for `wilsonDeriv c`. -/
def wilsonElimETilde (k n : ℕ) : K :=
  (n : K) * (k : K) / ((n + 1 : K) * (n + 2 : K))

omit [CharZero K] in
/-- Explicit definition of `wilsonElimETilde`. -/
theorem wilsonElimETilde_def (k n : ℕ) :
    wilsonElimETilde (K := K) k n = (n : K) * (k : K) / ((n + 1 : K) * (n + 2 : K)) := by rfl

/-- Section 2 quadratic polynomial `f_n` for `wilsonDeriv c`. -/
noncomputable def wilsonElimPolyF (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (wilsonElimE C_rec C_k k n * wilsonElimETilde k n * c) * X -
    wilsonElimDSharp c B C_rec B_k C_k k n * wilsonElimDTildeSharp c B B_k k n +
    C (wilsonElimF C_rec C_k k n * wilsonElimF C_rec C_k k (n + 1))

omit [CharZero K] in
/-- Explicit definition of `wilsonElimPolyF`. -/
theorem wilsonElimPolyF_def (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    wilsonElimPolyF c B C_rec B_k C_k k n =
      C (wilsonElimE C_rec C_k k n * wilsonElimETilde k n * c) * X -
        wilsonElimDSharp c B C_rec B_k C_k k n * wilsonElimDTildeSharp c B B_k k n +
        C (wilsonElimF C_rec C_k k n * wilsonElimF C_rec C_k k (n + 1)) := by rfl

/-- Section 2 linear polynomial `g_n` for `wilsonDeriv c`. -/
noncomputable def wilsonElimPolyG (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (wilsonElimETilde k n) * wilsonElimDSharp c B C_rec B_k C_k k n -
    C (wilsonElimE C_rec C_k k n) * wilsonElimDTildeSharp c B B_k k n

omit [CharZero K] in
/-- Explicit definition of `wilsonElimPolyG`. -/
theorem wilsonElimPolyG_def (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    wilsonElimPolyG c B C_rec B_k C_k k n =
      C (wilsonElimETilde k n) * wilsonElimDSharp c B C_rec B_k C_k k n -
        C (wilsonElimE C_rec C_k k n) * wilsonElimDTildeSharp c B B_k k n := by rfl

omit [CharZero K] in
lemma natDegree_wilsonElimD_le (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (wilsonElimD c B C_rec B_k C_k k n).natDegree ≤ 1 := by
  rw [wilsonElimD]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (by rw [natDegree_C]; exact Nat.zero_le 1))

omit [CharZero K] in
lemma natDegree_wilsonElimDTilde_le (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    (wilsonElimDTilde c B B_k k n).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))

omit [CharZero K] in
lemma natDegree_wilsonElimDSharp_le (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (wilsonElimDSharp c B C_rec B_k C_k k n).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le ((natDegree_wilsonAvg_le _ _).trans (natDegree_wilsonElimD_le _ _ _ _ _ _ _)) (by simp))

omit [CharZero K] in
lemma natDegree_wilsonElimDTildeSharp_le (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    (wilsonElimDTildeSharp c B B_k k n).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_wilsonAvg_le _ _).trans (natDegree_wilsonElimDTilde_le _ _ _ _ _)) (by simp))

omit [CharZero K] in
lemma natDegree_wilsonElimPolyF_le (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (wilsonElimPolyF c B C_rec B_k C_k k n).natDegree ≤ 2 := by
  rw [wilsonElimPolyF]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact natDegree_mul_le.trans (by
      have h1 := natDegree_wilsonElimDSharp_le c B C_rec B_k C_k k n
      have h2 := natDegree_wilsonElimDTildeSharp_le c B B_k k n
      omega)
  · simp only [natDegree_C, zero_le]

omit [CharZero K] in
lemma natDegree_wilsonElimPolyG_le (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (wilsonElimPolyG c B C_rec B_k C_k k n).natDegree ≤ 1 := by
  rw [wilsonElimPolyG]
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimDSharp_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimDTildeSharp_le _ _ _ _ _)))

lemma wilsonElimETilde_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    wilsonElimETilde (K := K) k n ≠ 0 := by
  rw [wilsonElimETilde]
  exact div_ne_zero
    (mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) (by exact_mod_cast (by omega : k ≠ 0)))
    (mul_ne_zero (by exact_mod_cast (by omega : n + 1 ≠ 0))
      (by exact_mod_cast (by omega : n + 2 ≠ 0)))

omit [CharZero K] in
lemma wilsonDeriv_wilsonElimD (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    wilsonDeriv c (wilsonElimD c B C_rec B_k C_k k n) =
      C (C_k (n - 1) / ((n - 1 : ℕ) : K) - C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)) := by
  rw [wilsonElimD, map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]

omit [CharZero K] in
lemma wilsonDeriv_wilsonElimDTilde (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    wilsonDeriv c (wilsonElimDTilde c B B_k k n) = C ((k : K) / ((n + 1 : K) * (n + 2 : K))) := by
  rw [wilsonElimDTilde, map_add, wilsonDeriv_C_mul, wilsonDeriv_X, wilsonDeriv_C, mul_one, add_zero]

omit [CharZero K] in
lemma wilsonElimDSharp_coeff_one (c : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (wilsonElimDSharp c B C_rec B_k C_k k n).coeff 1 =
      C_k (n - 1) / ((n - 1 : ℕ) : K) - C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K) := by
  rw [wilsonElimDSharp, wilsonElimD, map_add, wilsonAvg_C_mul, wilsonAvg_X, wilsonAvg_C]
  simp [mul_add]

omit [CharZero K] in
lemma wilsonElimDTildeSharp_coeff_one (c : K) (B B_k : ℕ → K) (k n : ℕ) :
    (wilsonElimDTildeSharp c B B_k k n).coeff 1 = (k : K) / ((n + 1 : K) * (n + 2 : K)) := by
  rw [wilsonElimDTildeSharp, wilsonElimDTilde, map_add, wilsonAvg_C_mul, wilsonAvg_X, wilsonAvg_C]
  simp [mul_add]

lemma wilsonElim_one_a (c : K) {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let y := monicWilsonDerivSeq c P (k - 1)
    C (k : K) * wilsonAvg c (y n) +
        (X + C ((k : K) ^ 2 * c / 4 - B (n + k - 1))) * wilsonDeriv c (y n) =
      C ((n + k : K) / (n + 1 : K)) * wilsonDeriv c (y (n + 1)) +
        C ((n : K) / ((n + k - 1 : ℕ) : K) * C_rec (n + k - 1)) * wilsonDeriv c (y (n - 1)) := by
  intro y
  have hrec := congrArg (wilsonDeriv c)^[k] (hrec1 (n + k - 1) (by omega))
  rw [wilsonDeriv_iterate_X_mul c _ k hk,
    wilsonDeriv_add_iterate, wilsonDeriv_add_iterate,
    wilsonDeriv_C_mul_iterate, wilsonDeriv_C_mul_iterate] at hrec
  rw [show n + k - 1 + 1 = n + k by omega, show n + k - 1 - 1 = n + k - 2 by omega] at hrec
  have hfac_scale : ∀ m : ℕ,
      (wilsonDeriv c)^[k - 1] (P (m + k - 1)) =
        C ((Nat.factorial (m + k - 1) : K) / (Nat.factorial m : K)) * y m := by
    intro m
    dsimp only [y, monicWilsonDerivSeq]
    rw [show m + (k - 1) = m + k - 1 by omega, ← mul_assoc, ← map_mul]
    have hm : (Nat.factorial m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmk : (Nat.factorial (m + k - 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k - 1))
    rw [div_mul_div_cancel₀ hm, div_self hmk, map_one, one_mul]
  have hD_step : ∀ m : ℕ, 1 ≤ m →
      (wilsonDeriv c)^[k] (P (m + k - 1)) =
        C ((Nat.factorial (m + k - 1) : K) / (Nat.factorial m : K)) * wilsonDeriv c (y m) := by
    intro m _
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply',
      show m + (k - 1 + 1) - 1 = m + k - 1 by omega, hfac_scale m, wilsonDeriv_C_mul]
  have hD_n := hD_step n hn
  have hD_n1 := hD_step (n + 1) (by omega)
  rw [show n + 1 + k - 1 = n + k by omega] at hD_n1
  have hS_n : wilsonAvg c ((wilsonDeriv c)^[k - 1] (P (n + k - 1))) =
      C ((Nat.factorial (n + k - 1) : K) / (Nat.factorial n : K)) * wilsonAvg c (y n) := by
    rw [hfac_scale n, wilsonAvg_C_mul]
  have hD_nm1 : (wilsonDeriv c)^[k] (P (n + k - 2)) =
      C ((Nat.factorial (n + k - 2) : K) / (Nat.factorial (n - 1) : K)) *
        wilsonDeriv c (y (n - 1)) := by
    by_cases hn1 : n = 1
    · subst hn1
      have h0_deg : (y 0).natDegree = 0 := (monic_monicWilsonDerivSeq c hP (k - 1) 0).2
      have hDy0 : wilsonDeriv c (y 0) = 0 := by
        have hle := natDegree_wilsonDeriv_le c (y 0)
        rw [h0_deg] at hle
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)]
        have hc0 : (wilsonDeriv c (y 0)).coeff 0 = 0 := by
          have := coeff_wilsonDeriv_top c (p := y 0) (n := 0) (by omega)
          simpa using this
        rw [hc0, map_zero]
      have hPk_deg : (P (1 + k - 2)).natDegree < k := by rw [(hP _).2]; omega
      have hDk : (wilsonDeriv c)^[k] (P (1 + k - 2)) = 0 := by
        have himp : ∀ m (p : K[X]), p.natDegree < m → (wilsonDeriv c)^[m] p = 0 := by
          intro m
          induction m with
          | zero => intro p hp; omega
          | succ m ih =>
              intro p hp
              rw [Function.iterate_succ_apply]
              by_cases hp0 : p.natDegree = 0
              · rw [eq_C_of_natDegree_eq_zero hp0, wilsonDeriv_C,
                  Function.iterate_fixed (map_zero _)]
              · have hlt : (wilsonDeriv c p).natDegree < m :=
                  (natDegree_wilsonDeriv_le c p).trans_lt (by omega)
                exact ih (wilsonDeriv c p) hlt
        exact himp k (P (1 + k - 2)) hPk_deg
      rw [Nat.sub_self, hDy0, mul_zero, hDk]
    · have h := hD_step (n - 1) (by omega)
      rwa [show n - 1 + k - 1 = n + k - 2 by omega] at h
  rw [hS_n, hD_n, hD_n1, hD_nm1] at hrec
  have hfnk : (Nat.factorial (n + k - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hfnk_ne : ((n + k - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n + k - 1 ≠ 0)
  have hc_pos : (Nat.factorial (n + k - 1) : K) / (Nat.factorial n : K) ≠ 0 :=
    div_ne_zero hfnk hfn
  have hratio1 : (Nat.factorial (n + k) : K) / (Nat.factorial (n + 1) : K) =
      ((Nat.factorial (n + k - 1) : K) / (Nat.factorial n : K)) * ((n + k : K) / (n + 1 : K)) := by
    rw [show n + k = (n + k - 1) + 1 by omega, Nat.factorial_succ (n + k - 1),
      Nat.factorial_succ n]
    push_cast
    rw [show ((n + k - 1 : ℕ) : K) + 1 = (n + k : K) by
      exact_mod_cast (by omega : n + k - 1 + 1 = n + k)]
    field_simp [hfn, hfn1]
  have hratio2 : (Nat.factorial (n + k - 2) : K) / (Nat.factorial (n - 1) : K) =
      ((Nat.factorial (n + k - 1) : K) / (Nat.factorial n : K)) *
        ((n : K) / ((n + k - 1 : ℕ) : K)) := by
    have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hfac1 : (Nat.factorial (n + k - 1) : K) =
        ((n + k - 1 : ℕ) : K) * (Nat.factorial (n + k - 2) : K) := by
      rw [show n + k - 1 = (n + k - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show ((n + k - 2 + 1 : ℕ) : K) = ((n + k - 1 : ℕ) : K) by
          exact_mod_cast (by omega : n + k - 2 + 1 = n + k - 1)]
    have hfac2 : (Nat.factorial n : K) = (n : K) * (Nat.factorial (n - 1) : K) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.cast_mul,
        show ((n - 1 + 1 : ℕ) : K) = (n : K) by exact_mod_cast (by omega : n - 1 + 1 = n)]
    rw [hfac1, hfac2]; field_simp [hfnk_ne, hn0]
  have hrec' := hrec
  rw [hratio1, hratio2] at hrec'
  have hmul : C ((Nat.factorial (n + k - 1) : K) / (Nat.factorial n : K)) *
      (C (k : K) * wilsonAvg c (y n) +
        (X + C ((k : K) ^ 2 * c / 4 - B (n + k - 1))) * wilsonDeriv c (y n) -
        (C ((n + k : K) / (n + 1 : K)) * wilsonDeriv c (y (n + 1)) +
          C ((n : K) / ((n + k - 1 : ℕ) : K) * C_rec (n + k - 1)) *
            wilsonDeriv c (y (n - 1)))) = 0 := by
    simp only [map_sub, map_mul] at hrec' ⊢
    linear_combination hrec'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr hc_pos))

lemma wilsonElim_one_b (c : K) {P : ℕ → K[X]} {B_k C_k : ℕ → K}
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    C (1 / (n : K)) * X * wilsonDeriv c (y n) =
      C (1 / (n + 1 : K)) * wilsonDeriv c (y (n + 1)) +
        C (B_k (n - 1) / (n : K)) * wilsonDeriv c (y n) +
        C (C_k (n - 1) / ((n - 1 : ℕ) : K)) * wilsonDeriv c (y (n - 1)) := by
  intro y
  have hr := hrec2 (n - 1) (by omega)
  have hseq : ∀ m : ℕ, 1 ≤ m →
      monicWilsonDerivSeq c P k (m - 1) = C (1 / (m : K)) * wilsonDeriv c (y m) := by
    intro m hm
    have hs := wilsonDeriv_monicWilsonDerivSeq_succ c P (k - 1) (m - 1)
    rw [show k - 1 + 1 = k by omega, show m - 1 + 1 = m by omega] at hs
    have hm0 : (m : K) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [hs, ← mul_assoc, ← map_mul]
    have hinv : 1 / (m : K) * ((m - 1 : ℕ) + 1 : K) = 1 := by
      rw [show ((m - 1 : ℕ) : K) + 1 = (m : K) by exact_mod_cast (by omega : m - 1 + 1 = m)]
      exact div_mul_cancel₀ 1 hm0
    rw [hinv, map_one, one_mul]
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hr
  have hnm1' := hseq (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hnm1'
  have hn' := hseq n (by omega)
  have hn1' := hseq (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hn1'
  rw [hnm1', hn', hn1'] at hr
  rw [show ((n + 1 : ℕ) : K) = (n + 1 : K) by push_cast; ring] at hr
  rw [← mul_assoc (C (B_k (n - 1))), ← map_mul, ← mul_assoc (C (C_k (n - 1))), ← map_mul,
    show B_k (n - 1) * (1 / (n : K)) = B_k (n - 1) / (n : K) by ring,
    show C_k (n - 1) * (1 / ((n - 1 : ℕ) : K)) = C_k (n - 1) / ((n - 1 : ℕ) : K) by ring] at hr
  linear_combination hr

lemma wilsonElim_eq_three (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimD c B C_rec B_k C_k k n * wilsonDeriv c (y n) +
        C ((k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K))) * wilsonAvg c (y n) =
      C (wilsonElimF C_rec C_k k n) * wilsonDeriv c (y (n + 1)) := by
  intro y
  have h1a := wilsonElim_one_a c hP hrec1 hk (show 1 ≤ n by omega)
  have h1b := wilsonElim_one_b c hk hn hrec2
  dsimp only at h1a h1b
  set U := C_k (n - 1) / ((n - 1 : ℕ) : K)
  set V := C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn10 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hcF : U * ((n + k : K) / (n + 1 : K)) - (n : K) * V * (1 / (n + 1 : K)) =
      wilsonElimF C_rec C_k k n := by
    rw [wilsonElimF]; dsimp only [U, V]; field_simp [hn10]
  have hcD : C U * (X + C ((k : K) ^ 2 * c / 4 - B (n + k - 1))) -
      C ((n : K) * V) * (C (1 / (n : K)) * X - C (B_k (n - 1) / (n : K))) =
      wilsonElimD c B C_rec B_k C_k k n := by
    rw [wilsonElimD]; dsimp only [U, V]
    have h1 : (n : K) * V * (1 / (n : K)) = V := by field_simp [hn0]
    have h2 : (n : K) * V * (B_k (n - 1) / (n : K)) = B_k (n - 1) * V := by
      field_simp [hn0]
    rw [mul_sub, ← mul_assoc (C ((n : K) * V)), ← map_mul, h1, ← map_mul, h2]
    simp only [map_add, map_sub, map_mul]; ring
  have hcF' := congrArg C hcF
  simp only [map_sub, map_mul] at hcF'
  have hV_eq : (n : K) / ((n + k - 1 : ℕ) : K) * C_rec (n + k - 1) = (n : K) * V := by
    dsimp only [V]; ring
  rw [hV_eq] at h1a
  have hkU_eq : C ((k : K) * U) = C U * C (k : K) := by rw [← map_mul, mul_comm]
  have hnV_eq : C ((n : K) * V) = C (n : K) * C V := map_mul C _ _
  rw [hkU_eq]
  rw [hnV_eq] at h1a hcD
  linear_combination C U * h1a - (C (n : K) * C V) * h1b -
    hcD * wilsonDeriv c (y n) + hcF' * wilsonDeriv c (y (n + 1))

lemma wilsonElim_eq_four (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimDTilde c B B_k k n * wilsonDeriv c (y (n + 1)) -
        C ((k : K) / (n + 2 : K)) * wilsonAvg c (y (n + 1)) =
      C (wilsonElimF C_rec C_k k (n + 1)) * wilsonDeriv c (y n) := by
  intro y
  have h1a := wilsonElim_one_a c hP hrec1 hk (show 1 ≤ n + 1 by omega)
  have h1b := wilsonElim_one_b c hk (show 2 ≤ n + 1 by omega) hrec2
  dsimp only at h1a h1b
  rw [Nat.add_sub_cancel] at h1a h1b
  rw [show n + 1 + k - 1 = n + k by omega, Nat.cast_add] at h1a
  rw [show n + 1 + 1 = n + 2 by omega] at h1a h1b
  simp only [Nat.cast_add, Nat.cast_one] at h1a h1b
  rw [show (n : K) + 1 + (k : K) = (n + k + 1 : K) by ring,
    show (n : K) + 1 + 1 = (n + 2 : K) by ring] at h1a
  rw [show (n : K) + 1 + 1 = (n + 2 : K) by ring] at h1b
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn10 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hn20 : (n + 2 : K) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hnk0 : (n : K) + (k : K) ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
  have hcDT : C ((n + k + 1 : K) / (n + 2 : K)) *
        (C (1 / (n + 1 : K)) * X - C (B_k n / (n + 1 : K))) -
      C (1 / (n + 2 : K)) * (X + C ((k : K) ^ 2 * c / 4 - B (n + k))) =
      wilsonElimDTilde c B B_k k n := by
    rw [wilsonElimDTilde]
    ext j; rcases j with _ | _ | j
    · simp only [mul_sub, coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C]
      simp; field_simp [hn10, hn20]; ring
    · simp only [mul_sub, coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C]
      simp; field_simp [hn10, hn20]; ring
    · simp [coeff_eq_zero_of_natDegree_lt]
  have hcF : (n + k + 1 : K) / (n + 2 : K) * (C_k n / (n : K)) -
      1 / (n + 2 : K) * ((n + 1 : K) / ((n : K) + (k : K)) * C_rec (n + k)) =
      wilsonElimF C_rec C_k k (n + 1) := by
    rw [wilsonElimF, Nat.add_sub_cancel, show n + 1 + k - 1 = n + k by omega]
    push_cast
    rw [show (n : K) + 1 + 1 = (n + 2 : K) by ring]
    field_simp [hn0, hn20, hnk0]; ring
  have h1a' := congrArg (C (1 / (n + 2 : K)) * ·) h1a
  have h1b' := congrArg (C ((n + k + 1 : K) / (n + 2 : K)) * ·) h1b
  have hcF' := congrArg C hcF
  simp only [map_add, map_sub, map_mul, div_eq_mul_inv, map_one] at hcDT hcF' h1a' h1b' ⊢
  linear_combination h1b' - h1a' - hcDT * wilsonDeriv c (y (n + 1)) +
    hcF' * wilsonDeriv c (y n)

lemma wilsonElim_eq_three_b (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimDSharp c B C_rec B_k C_k k n * (wilsonDeriv c)^[2] (y n) +
        C (wilsonElimE C_rec C_k k n) * wilsonAvg c (wilsonDeriv c (y n)) =
      C (wilsonElimF C_rec C_k k n) * (wilsonDeriv c)^[2] (y (n + 1)) := by
  intro y
  have h3 := congrArg (wilsonDeriv c) (wilsonElim_eq_three c hP hrec1 hk hn hrec2)
  rw [map_add, wilsonDeriv_mul, wilsonDeriv_C_mul, wilsonDeriv_C_mul,
    wilsonDeriv_wilsonAvg, wilsonDeriv_wilsonElimD] at h3
  rw [show wilsonDeriv c (wilsonDeriv c (y n)) = (wilsonDeriv c)^[2] (y n) from rfl,
    show wilsonDeriv c (wilsonDeriv c (y (n + 1))) = (wilsonDeriv c)^[2] (y (n + 1)) from rfl] at h3
  set U := C_k (n - 1) / ((n - 1 : ℕ) : K)
  set V := C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)
  have hE : C (U - V) + C ((k : K) * U) = C (wilsonElimE C_rec C_k k n) := by
    rw [wilsonElimE, ← map_add]; congr 1; ring
  have hDs : wilsonAvg c (wilsonElimD c B C_rec B_k C_k k n) + C ((k : K) * U) * C (c / 2) =
      wilsonElimDSharp c B C_rec B_k C_k k n := by
    rw [wilsonElimDSharp, ← map_mul]; congr 2; ring
  linear_combination h3 - wilsonAvg c (wilsonDeriv c (y n)) * hE -
    (wilsonDeriv c)^[2] (y n) * hDs

lemma wilsonElim_eq_three_a (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimDTildeSharp c B B_k k n * (wilsonDeriv c)^[2] (y (n + 1)) -
        C (wilsonElimETilde k n) * wilsonAvg c (wilsonDeriv c (y (n + 1))) =
      C (wilsonElimF C_rec C_k k (n + 1)) * (wilsonDeriv c)^[2] (y n) := by
  intro y
  have h4 := congrArg (wilsonDeriv c) (wilsonElim_eq_four c hP hrec1 hk hn hrec2)
  rw [map_sub, wilsonDeriv_mul, wilsonDeriv_C_mul, wilsonDeriv_C_mul,
    wilsonDeriv_wilsonAvg, wilsonDeriv_wilsonElimDTilde] at h4
  rw [show wilsonDeriv c (wilsonDeriv c (y (n + 1))) = (wilsonDeriv c)^[2] (y (n + 1)) from rfl,
    show wilsonDeriv c (wilsonDeriv c (y n)) = (wilsonDeriv c)^[2] (y n) from rfl] at h4
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hn2 : (n + 2 : K) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hET : (k : K) / ((n + 1 : K) * (n + 2 : K)) - (k : K) / (n + 2 : K) =
      -(wilsonElimETilde k n) := by
    rw [wilsonElimETilde]; field_simp [hn1, hn2]; ring
  have hET' := congrArg C hET
  rw [map_sub, map_neg] at hET'
  have hDs : C ((k : K) / (n + 2 : K)) * C (c / 2) = C ((k : K) / (n + 2 : K) * c / 2) := by
    rw [← map_mul]; congr 1; ring
  have hDTs : wilsonAvg c (wilsonElimDTilde c B B_k k n) - C ((k : K) / (n + 2 : K) * c / 2) =
      wilsonElimDTildeSharp c B B_k k n := (wilsonElimDTildeSharp_def c B B_k k n).symm
  linear_combination h4 - wilsonAvg c (wilsonDeriv c (y (n + 1))) * hET' +
    (wilsonDeriv c)^[2] (y (n + 1)) * (hDs - hDTs)

lemma wilsonElim_eq_three_avg (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimDSharp c B C_rec B_k C_k k n * wilsonAvg c (wilsonDeriv c (y n)) +
        C (wilsonElimE C_rec C_k k n * c) * X * (wilsonDeriv c)^[2] (y n) +
        C ((k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K))) * y n =
      C (wilsonElimF C_rec C_k k n) * wilsonAvg c (wilsonDeriv c (y (n + 1))) := by
  intro y
  have h3 := congrArg (wilsonAvg c) (wilsonElim_eq_three c hP hrec1 hk hn hrec2)
  rw [map_add, wilsonAvg_mul, wilsonAvg_C_mul, wilsonAvg_C_mul,
    wilsonAvg_wilsonAvg, wilsonDeriv_wilsonElimD] at h3
  rw [show wilsonDeriv c (wilsonDeriv c (y n)) = (wilsonDeriv c)^[2] (y n) from rfl] at h3
  set U := C_k (n - 1) / ((n - 1 : ℕ) : K)
  set V := C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)
  have hE : C c * X * C (U - V) + C ((k : K) * U) * (C c * X) =
      C (wilsonElimE C_rec C_k k n * c) * X := by
    rw [wilsonElimE]; dsimp only [U, V]; simp only [map_add, map_sub, map_mul, map_one]; ring
  have hDs : C ((k : K) * U) * C (c / 2) = C ((k : K) * U * c / 2) := by
    rw [← map_mul]; congr 1; ring
  have hDsp : wilsonAvg c (wilsonElimD c B C_rec B_k C_k k n) + C ((k : K) * U * c / 2) =
      wilsonElimDSharp c B C_rec B_k C_k k n := (wilsonElimDSharp_def c B C_rec B_k C_k k n).symm
  linear_combination h3 - wilsonAvg c (wilsonDeriv c (y n)) * (hDs + hDsp) -
    (wilsonDeriv c)^[2] (y n) * hE

lemma wilsonElim_eq_four_avg (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimDTildeSharp c B B_k k n * wilsonAvg c (wilsonDeriv c (y (n + 1))) -
        C (wilsonElimETilde k n * c) * X * (wilsonDeriv c)^[2] (y (n + 1)) -
        C ((k : K) / (n + 2 : K)) * y (n + 1) =
      C (wilsonElimF C_rec C_k k (n + 1)) * wilsonAvg c (wilsonDeriv c (y n)) := by
  intro y
  have h4 := congrArg (wilsonAvg c) (wilsonElim_eq_four c hP hrec1 hk hn hrec2)
  rw [map_sub, wilsonAvg_mul, wilsonAvg_C_mul, wilsonAvg_C_mul,
    wilsonAvg_wilsonAvg, wilsonDeriv_wilsonElimDTilde] at h4
  rw [show wilsonDeriv c (wilsonDeriv c (y (n + 1))) = (wilsonDeriv c)^[2] (y (n + 1)) from rfl]
    at h4
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hn2 : (n + 2 : K) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hET : C c * X * C ((k : K) / ((n + 1 : K) * (n + 2 : K))) -
      C ((k : K) / (n + 2 : K)) * (C c * X) =
      -C (wilsonElimETilde k n * c) * X := by
    have h1 : (k : K) / ((n + 1 : K) * (n + 2 : K)) - (k : K) / (n + 2 : K) =
        -(wilsonElimETilde k n) := by
      rw [wilsonElimETilde]; field_simp [hn1, hn2]; ring
    have h1' := congrArg (fun z ↦ C (z * c) * X) h1
    simp only [map_sub, map_mul, map_neg] at h1' ⊢
    linear_combination h1'
  have hDs : C ((k : K) / (n + 2 : K)) * C (c / 2) = C ((k : K) / (n + 2 : K) * c / 2) := by
    rw [← map_mul]; congr 1; ring
  have hDTs : wilsonAvg c (wilsonElimDTilde c B B_k k n) - C ((k : K) / (n + 2 : K) * c / 2) =
      wilsonElimDTildeSharp c B B_k k n := (wilsonElimDTildeSharp_def c B B_k k n).symm
  linear_combination h4 + wilsonAvg c (wilsonDeriv c (y (n + 1))) * (hDs - hDTs) -
    (wilsonDeriv c)^[2] (y (n + 1)) * hET

lemma wilsonElim_eq_six (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimPolyF c B C_rec B_k C_k k n * (wilsonDeriv c)^[2] (y n) +
        wilsonElimPolyG c B C_rec B_k C_k k n * wilsonAvg c (wilsonDeriv c (y n)) +
        C ((k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1)) * y n = 0 := by
  intro y
  have h3a := wilsonElim_eq_three_a c hP hrec1 hk (show 1 ≤ n by omega) hrec2
  have h3b := wilsonElim_eq_three_b c hP hrec1 hk hn hrec2
  have h3v := wilsonElim_eq_three_avg c hP hrec1 hk hn hrec2
  dsimp only at h3a h3b h3v
  rw [wilsonElimPolyF, wilsonElimPolyG]
  have hc : C ((k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1)) =
      C (wilsonElimETilde k n * ((k : K) * (C_k (n - 1) / ((n - 1 : ℕ) : K)))) := by
    congr 1; ring
  rw [hc]
  simp only [map_mul] at h3v ⊢
  linear_combination
    -C (wilsonElimF C_rec C_k k n) * h3a +
    C (wilsonElimETilde k n) * h3v -
    wilsonElimDTildeSharp c B B_k k n * h3b

lemma wilsonElim_eq_seven (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1)) :
    let y := monicWilsonDerivSeq c P (k - 1)
    wilsonElimPolyF c B C_rec B_k C_k k n * (wilsonDeriv c)^[2] (y (n + 1)) +
        wilsonElimPolyG c B C_rec B_k C_k k n * wilsonAvg c (wilsonDeriv c (y (n + 1))) +
        C ((k : K) / (n + 2 : K) * wilsonElimE C_rec C_k k n) * y (n + 1) = 0 := by
  intro y
  have h3b := wilsonElim_eq_three_b c hP hrec1 hk hn hrec2
  have h3a := wilsonElim_eq_three_a c hP hrec1 hk (show 1 ≤ n by omega) hrec2
  have h4v := wilsonElim_eq_four_avg c hP hrec1 hk (show 1 ≤ n by omega) hrec2
  dsimp only at h3b h3a h4v
  rw [wilsonElimPolyF, wilsonElimPolyG]
  simp only [map_mul] at h4v ⊢
  linear_combination
    -C (wilsonElimF C_rec C_k k (n + 1)) * h3b -
    C (wilsonElimE C_rec C_k k n) * h4v -
    wilsonElimDSharp c B C_rec B_k C_k k n * h3a

end WilsonSection2Elimination

section WilsonCoprimenessAndProportionality

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma eval_wilsonAvg_add_mul_wilsonDeriv_sq {L : Type*} [Field L] [CharZero L] (δ : L)
    (p : L[X]) (s : L) :
    (wilsonAvg (δ ^ 2) p).eval (s ^ 2) + δ * s * (wilsonDeriv (δ ^ 2) p).eval (s ^ 2) =
      p.eval ((s + δ / 2) ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add]; linear_combination hp + hq
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonAvg_C_mul, wilsonDeriv_C_mul]
      simp only [eval_mul, eval_C, eval_pow, eval_X, wilsonAvg_X_pow, wilsonDeriv_X_pow]
      suffices hpow :
          (∑ j ∈ Finset.range (n / 2 + 1), C ((Nat.choose n (2 * j) : L)) *
              (X + C (δ ^ 2 / 4)) ^ (n - 2 * j) * (C (δ ^ 2) * X) ^ j).eval (s ^ 2) +
            δ * s * (∑ j ∈ Finset.range ((n + 1) / 2), C ((Nat.choose n (2 * j + 1) : L)) *
              (X + C (δ ^ 2 / 4)) ^ (n - 1 - 2 * j) * (C (δ ^ 2) * X) ^ j).eval (s ^ 2) =
          ((s + δ / 2) ^ 2) ^ n by
        linear_combination a * hpow
      simp only [eval_finsetSum, eval_mul, eval_pow, eval_add, eval_C, eval_X,
        Finset.mul_sum]
      have hexp : ((s + δ / 2) ^ 2) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (δ * s) ^ k * (s ^ 2 + δ ^ 2 / 4) ^ (n - k) * (Nat.choose n k : L) := by
        rw [show (s + δ / 2) ^ 2 = (δ * s) + (s ^ 2 + δ ^ 2 / 4) by
          field_simp; ring, add_pow]
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k ↦ k % 2 = 0)]
      congr 1
      · refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro a₁ _ a₂ _ h; omega
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
          rw [Finset.mem_range] at hk1
          exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hpow : (δ ^ 2 * s ^ 2) ^ j = (δ * s) ^ (2 * j) := by
            rw [← mul_pow, pow_mul]
          rw [hpow]; ring
      · refine Finset.sum_bij (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro a₁ _ a₂ _ h; omega
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
          rw [Finset.mem_range] at hk1
          exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hpow : δ * s * (δ ^ 2 * s ^ 2) ^ j = (δ * s) ^ (2 * j + 1) := by
            rw [← mul_pow, ← pow_mul, pow_add, pow_one]; ring
          rw [show n - 1 - 2 * j = n - (2 * j + 1) by omega]
          linear_combination ((Nat.choose n (2 * j + 1) : L) *
            (s ^ 2 + δ ^ 2 / 4) ^ (n - (2 * j + 1))) * hpow

omit [CharZero K] in
private lemma eval₂_eq_zero_of_dvd {L : Type*} [Field L] (φ : K →+* L) {d p : K[X]}
    (hdvd : d ∣ p) {x : L} (hx : d.eval₂ φ x = 0) : p.eval₂ φ x = 0 := by
  rcases hdvd with ⟨q, rfl⟩; rw [eval₂_mul, hx, zero_mul]

omit [CharZero K] in
private lemma exists_root_in_algClosure {p : K[X]} (hp : ¬ IsUnit p) :
    ∃ x : AlgebraicClosure K, p.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0 := by
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  · have hdeg : (p.map (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (RingHom.injective _)]
      intro h0
      have hnd : p.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hnd
      have hlc : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpc, h, map_zero])
      exact hp (by rw [hpc]; exact isUnit_C.mpr hlc.isUnit)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨x, by rwa [← eval_map]⟩

private lemma wilson_common_root_not_consecutive (c : K) {Q : ℕ → K[X]} {B_k C_k : ℕ → K}
    (hQ0 : Q 0 = 1) (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0)
    (hrec : ∀ m, 1 ≤ m → X * Q m = Q (m + 1) + C (B_k m) * Q m + C (C_k m) * Q (m - 1))
    (m : ℕ) (g1 g2 : K[X])
    (hg1 : ∀ (φ : K →+* AlgebraicClosure K) (x : AlgebraicClosure K),
      g1.eval₂ φ x = 0 → (wilsonDeriv c (Q m)).eval₂ φ x = 0 ∧ (wilsonAvg c (Q m)).eval₂ φ x = 0)
    (hg2 : ∀ (φ : K →+* AlgebraicClosure K) (x : AlgebraicClosure K),
      g2.eval₂ φ x = 0 →
        (wilsonDeriv c (Q (m + 1))).eval₂ φ x = 0 ∧ (wilsonAvg c (Q (m + 1))).eval₂ φ x = 0) :
    IsCoprime g1 g2 := by
  classical
  by_contra hnot
  let d := EuclideanDomain.gcd g1 g2
  have hd_not_unit : ¬ IsUnit d := fun ⟨u, hu⟩ ↦ hnot
    ⟨EuclideanDomain.gcdA g1 g2 * ↑u⁻¹, EuclideanDomain.gcdB g1 g2 * ↑u⁻¹, by
      have hinv : (u : K[X]) * ↑u⁻¹ = 1 := Units.mul_inv u
      rw [hu] at hinv
      have hbez := EuclideanDomain.gcd_eq_gcd_ab g1 g2
      change d = _ at hbez
      linear_combination hinv - ↑u⁻¹ * hbez⟩
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
  obtain ⟨x, hx⟩ := exists_root_in_algClosure hd_not_unit
  have h1 := hg1 φ x (eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx)
  have h2 := hg2 φ x (eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq x (by omega : 0 < 2)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (φ c) (by omega : 0 < 2)
  have heval1 : (Q m).eval₂ φ ((s + δ / 2) ^ 2) = 0 := by
    have h := eval_wilsonAvg_add_mul_wilsonDeriv_sq δ ((Q m).map φ) s
    rw [hδ, ← map_wilsonAvg, ← map_wilsonDeriv, eval_map, eval_map, hs] at h
    rw [← eval_map, ← h, h1.1, h1.2]; ring
  have heval2 : (Q (m + 1)).eval₂ φ ((s + δ / 2) ^ 2) = 0 := by
    have h := eval_wilsonAvg_add_mul_wilsonDeriv_sq δ ((Q (m + 1)).map φ) s
    rw [hδ, ← map_wilsonAvg, ← map_wilsonDeriv, eval_map, eval_map, hs] at h
    rw [← eval_map, ← h, h2.1, h2.2]; ring
  exact not_common_root_consecutive_of_threeTerm φ hQ0 hCk hrec m heval1 heval2

private lemma wilsonDeriv_monicWilsonDerivSeq_step (c : K) (P : ℕ → K[X]) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    wilsonDeriv c (monicWilsonDerivSeq c P (k - 1) m) =
      C (m : K) * monicWilsonDerivSeq c P k (m - 1) := by
  have hs := wilsonDeriv_monicWilsonDerivSeq_succ c P (k - 1) (m - 1)
  rwa [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega,
    show ((m - 1 : ℕ) : K) + 1 = (m : K) by exact_mod_cast (by omega : m - 1 + 1 = m)] at hs

private lemma wilsonDeriv_second_eq (c : K) (P : ℕ → K[X]) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (wilsonDeriv c)^[2] (monicWilsonDerivSeq c P (k - 1) m) =
      C (m : K) * wilsonDeriv c (monicWilsonDerivSeq c P k (m - 1)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    wilsonDeriv_monicWilsonDerivSeq_step c P hk hm, wilsonDeriv_C_mul]

private lemma wilsonAvg_wilsonDeriv_eq (c : K) (P : ℕ → K[X]) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    wilsonAvg c (wilsonDeriv c (monicWilsonDerivSeq c P (k - 1) m)) =
      C (m : K) * wilsonAvg c (monicWilsonDerivSeq c P k (m - 1)) := by
  rw [wilsonDeriv_monicWilsonDerivSeq_step c P hk hm, wilsonAvg_C_mul]

private lemma wilsonElimPoly_not_both_zero (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ¬ (wilsonElimPolyF c B C_rec B_k C_k k m = 0 ∧
        wilsonElimPolyG c B C_rec B_k C_k k m = 0) := by
  rintro ⟨hF0, hG0⟩
  have h6 := wilsonElim_eq_six c hP hrec1 hk hm hrec2
  dsimp only at h6
  rw [hF0, hG0, zero_mul, zero_mul, zero_add, zero_add] at h6
  have hcm : (k : K) / ((m - 1 : ℕ) : K) * wilsonElimETilde k m * C_k (m - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
      (by exact_mod_cast (by omega : m - 1 ≠ 0))) (wilsonElimETilde_ne_zero (K := K) hk (by omega)))
      (hCk (m - 1) (by omega))
  have hy0 := (mul_eq_zero.mp h6).resolve_left (C_ne_zero.mpr hcm)
  exact (monic_monicWilsonDerivSeq c hP (k - 1) m).1.ne_zero hy0

private lemma isCoprime_wilsonDeriv_wilsonAvg_of_elimF_ne_zero (c : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : wilsonElimF C_rec C_k k n ≠ 0) :
    IsCoprime (wilsonDeriv c (monicWilsonDerivSeq c P k (n - 1)))
      (wilsonAvg c (monicWilsonDerivSeq c P k (n - 1))) := by
  classical
  let Q : ℕ → K[X] := monicWilsonDerivSeq c P k
  have hQ0 : Q 0 = 1 :=
    eq_one_of_monic_natDegree_zero (monic_monicWilsonDerivSeq c hP k 0).1
      (monic_monicWilsonDerivSeq c hP k 0).2
  let g₁ := EuclideanDomain.gcd (wilsonDeriv c (Q (n - 1))) (wilsonAvg c (Q (n - 1)))
  have hcop : IsCoprime g₁ g₁ := by
    refine wilson_common_root_not_consecutive c hQ0 hCk hrec2 (n - 1) g₁ g₁
      (fun φ x hx ↦ ⟨eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx,
        eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx⟩)
      (fun φ x hx ↦ ?_)
    have hDq0 : (wilsonDeriv c (monicWilsonDerivSeq c P k (n - 1))).eval₂ φ x = 0 :=
      eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx
    have hSq0 : (wilsonAvg c (monicWilsonDerivSeq c P k (n - 1))).eval₂ φ x = 0 :=
      eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx
    have hP0 : (monicWilsonDerivSeq c P (k - 1) n).eval₂ φ x = 0 := by
      have e6 := congrArg (eval₂ φ x) (wilsonElim_eq_six c hP hrec1 hk (by omega : 2 ≤ n) hrec2)
      rw [wilsonDeriv_second_eq c P hk (by omega : 1 ≤ n),
        wilsonAvg_wilsonDeriv_eq c P hk (by omega : 1 ≤ n)] at e6
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_zero, hDq0, hSq0, mul_zero, zero_add] at e6
      have hc0 : (k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
          (by exact_mod_cast (by omega : n - 1 ≠ 0)))
          (wilsonElimETilde_ne_zero (K := K) hk (by omega)))
          (hCk (n - 1) (by omega))
      exact (mul_eq_zero.mp e6).resolve_left (by rw [← map_zero φ]; exact φ.injective.ne hc0)
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hFn1 : φ (wilsonElimF C_rec C_k k n) * φ ((n + 1 : ℕ) : K) ≠ 0 := mul_ne_zero
      (by rw [← map_zero φ]; exact φ.injective.ne hFn)
      (by rw [← map_zero φ]; exact φ.injective.ne hn1)
    rw [show n - 1 + 1 = n by omega]
    refine ⟨?_, ?_⟩
    · have e3b :=
        congrArg (eval₂ φ x) (wilsonElim_eq_three_b c hP hrec1 hk (by omega : 2 ≤ n) hrec2)
      rw [wilsonDeriv_second_eq c P hk (by omega : 1 ≤ n),
        wilsonAvg_wilsonDeriv_eq c P hk (by omega : 1 ≤ n),
        wilsonDeriv_second_eq c P hk (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel] at e3b
      simp only [eval₂_add, eval₂_mul, eval₂_C, hDq0, hSq0, mul_zero, add_zero] at e3b
      exact (mul_eq_zero.mp (by linear_combination -e3b : φ (wilsonElimF C_rec C_k k n) *
        φ ((n + 1 : ℕ) : K) *
          (wilsonDeriv c (monicWilsonDerivSeq c P k n)).eval₂ φ x = 0)).resolve_left hFn1
    · have e3v := congrArg (eval₂ φ x)
        (wilsonElim_eq_three_avg c hP hrec1 hk (by omega : 2 ≤ n) hrec2)
      rw [wilsonDeriv_second_eq c P hk (by omega : 1 ≤ n),
        wilsonAvg_wilsonDeriv_eq c P hk (by omega : 1 ≤ n),
        wilsonAvg_wilsonDeriv_eq c P hk (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel] at e3v
      simp only [eval₂_add, eval₂_mul, eval₂_C, hDq0, hSq0, hP0, mul_zero, add_zero] at e3v
      exact (mul_eq_zero.mp (by linear_combination -e3v : φ (wilsonElimF C_rec C_k k n) *
        φ ((n + 1 : ℕ) : K) *
          (wilsonAvg c (monicWilsonDerivSeq c P k n)).eval₂ φ x = 0)).resolve_left hFn1
  rcases hcop with ⟨a, b, hab⟩
  have hu : g₁ * (a + b) = 1 := by linear_combination hab
  refine ⟨EuclideanDomain.gcdA (wilsonDeriv c (Q (n - 1))) (wilsonAvg c (Q (n - 1))) * (a + b),
    EuclideanDomain.gcdB (wilsonDeriv c (Q (n - 1))) (wilsonAvg c (Q (n - 1))) * (a + b), ?_⟩
  linear_combination hu -
    (a + b) * EuclideanDomain.gcd_eq_gcd_ab (wilsonDeriv c (Q (n - 1))) (wilsonAvg c (Q (n - 1)))

private lemma wilsonElimPoly_proportional_of_elimF_ne_zero (c : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : wilsonElimF C_rec C_k k n ≠ 0) :
    wilsonElimE C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        wilsonElimPolyF c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyF c B C_rec B_k C_k k (n - 1) ∧
        wilsonElimPolyG c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyG c B C_rec B_k C_k k (n - 1) := by
  let Q : ℕ → K[X] := monicWilsonDerivSeq c P k
  have hn_ne : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1_ne : ((n - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hD_deg : (wilsonDeriv c (Q (n - 1))).natDegree = n - 2 := by
    have hd := (monic_monicWilsonDerivSeq c hP k (n - 1)).2
    rw [(natDegree_wilsonDeriv c (by rw [hd]; omega)).1, hd]; omega
  have hS_deg : (wilsonAvg c (Q (n - 1))).natDegree = n - 1 := by
    have hd := (monic_monicWilsonDerivSeq c hP k (n - 1)).2
    rw [(natDegree_wilsonAvg c (monic_monicWilsonDerivSeq c hP k (n - 1)).1.ne_zero).1, hd]
  have hcop := isCoprime_wilsonDeriv_wilsonAvg_of_elimF_ne_zero c hP hrec1 hk (by omega) hrec2 hCk
    hFn
  let cn := (k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1)
  let dn := (k : K) / (n + 1 : K) * wilsonElimE C_rec C_k k (n - 1)
  have hcn_ne : cn ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero
    (by exact_mod_cast (by omega : k ≠ 0))
    hn1_ne) (wilsonElimETilde_ne_zero (K := K) hk (by omega))) (hCk (n - 1) (by omega))
  let pA := C dn * wilsonElimPolyF c B C_rec B_k C_k k n -
    C cn * wilsonElimPolyF c B C_rec B_k C_k k (n - 1)
  let pB := C dn * wilsonElimPolyG c B C_rec B_k C_k k n -
    C cn * wilsonElimPolyG c B C_rec B_k C_k k (n - 1)
  have hAB : pA * wilsonDeriv c (Q (n - 1)) = -pB * wilsonAvg c (Q (n - 1)) := by
    have h6 := wilsonElim_eq_six c hP hrec1 hk (show 2 ≤ n by omega) hrec2
    have h7 := wilsonElim_eq_seven c hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    dsimp only at h6 h7
    rw [show n - 1 + 1 = n by omega,
      show ((n - 1 : ℕ) : K) + 2 = (n + 1 : K) by exact_mod_cast (by omega : n - 1 + 2 = n + 1)]
      at h7
    rw [wilsonDeriv_second_eq c P hk (by omega : 1 ≤ n),
      wilsonAvg_wilsonDeriv_eq c P hk (by omega : 1 ≤ n)] at h6 h7
    have hcomb : C (n : K) * (pA * wilsonDeriv c (Q (n - 1)) + pB * wilsonAvg c (Q (n - 1))) =
        0 := by
      dsimp only [pA, pB, Q]; linear_combination C dn * h6 - C cn * h7
    exact by linear_combination (mul_eq_zero.mp hcomb).resolve_left (C_ne_zero.mpr hn_ne)
  have hA_deg : pA.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimPolyF_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimPolyF_le _ _ _ _ _ _ _)))
  have hB_deg : pB.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimPolyG_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimPolyG_le _ _ _ _ _ _ _)))
  have hA0 : pA = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right ⟨-pB, by
      linear_combination hAB⟩) hne; rw [hS_deg] at hle; omega
  have hB0 : pB = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_right ⟨-pA, by
      linear_combination hAB⟩) hne; rw [hD_deg] at hle; omega
  have hdn_ne : dn ≠ 0 := fun hdn0 ↦
    wilsonElimPoly_not_both_zero c hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2 hCk
      ⟨by simpa [pA, hdn0, hcn_ne] using hA0, by simpa [pB, hdn0, hcn_ne] using hB0⟩
  have hdiv : ∀ {p q : K[X]}, C dn * p - C cn * q = 0 → p = C (cn / dn) * q := fun {p q} h ↦ by
    rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ hdn_ne, map_mul, mul_assoc,
      sub_eq_zero.mp h, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  exact ⟨fun h0 ↦ hdn_ne (by simp [dn, h0]), cn / dn, div_ne_zero hcn_ne hdn_ne, hdiv hA0, hdiv hB0⟩

private lemma wilsonElimPoly_proportional_of_elimF_eq_zero (c : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : wilsonElimF C_rec C_k k n = 0) :
    wilsonElimE C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        wilsonElimPolyF c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyF c B C_rec B_k C_k k (n - 1) ∧
        wilsonElimPolyG c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyG c B C_rec B_k C_k k (n - 1) := by
  classical
  let Q : ℕ → K[X] := monicWilsonDerivSeq c P k
  have hQ0 : Q 0 = 1 :=
    eq_one_of_monic_natDegree_zero (monic_monicWilsonDerivSeq c hP k 0).1
      (monic_monicWilsonDerivSeq c hP k 0).2
  have hn_ne : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnm1_ne : ((n - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hnp1_ne : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hEt_n := wilsonElimETilde_ne_zero (K := K) hk (show 1 ≤ n by omega)
  have hEt_nm1 := wilsonElimETilde_ne_zero (K := K) hk (show 1 ≤ n - 1 by omega)
  have hD_deg : (wilsonDeriv c (Q (n - 1))).natDegree = n - 2 := by
    have hd := (monic_monicWilsonDerivSeq c hP k (n - 1)).2
    rw [(natDegree_wilsonDeriv c (by rw [hd]; omega)).1, hd]; omega
  have hD_ne : wilsonDeriv c (Q (n - 1)) ≠ 0 := wilsonDeriv_ne_zero c
    (by rw [(monic_monicWilsonDerivSeq c hP k (n - 1)).2]; omega)
  have h3a_prev := wilsonElim_eq_three_a c hP hrec1 hk (show 1 ≤ n - 1 by omega) hrec2
  dsimp only at h3a_prev
  rw [show n - 1 + 1 = n by omega, hFn, map_zero, zero_mul,
    wilsonDeriv_second_eq c P hk (by omega : 1 ≤ n),
    wilsonAvg_wilsonDeriv_eq c P hk (by omega : 1 ≤ n)] at h3a_prev
  have hrel_prev : wilsonElimDTildeSharp c B B_k k (n - 1) * wilsonDeriv c (Q (n - 1)) =
      C (wilsonElimETilde k (n - 1)) * wilsonAvg c (Q (n - 1)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3a_prev :
      C (n : K) * (wilsonElimDTildeSharp c B B_k k (n - 1) * wilsonDeriv c (Q (n - 1)) -
        C (wilsonElimETilde k (n - 1)) * wilsonAvg c (Q (n - 1))) = 0)).resolve_left
      (C_ne_zero.mpr hn_ne))
  have hdvd_scale : ∀ {a : K} {p q : K[X]}, a ≠ 0 → C a * p = q * wilsonDeriv c (Q (n - 1)) →
      wilsonDeriv c (Q (n - 1)) ∣ p := fun {a p q} ha hpq ↦ ⟨C a⁻¹ * q, by
    rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc, hpq]; ring⟩
  have hD_dvd_S : wilsonDeriv c (Q (n - 1)) ∣ wilsonAvg c (Q (n - 1)) :=
    hdvd_scale hEt_nm1 hrel_prev.symm
  have hdvd1 : wilsonDeriv c (Q (n - 1)) ∣
      wilsonElimDTildeSharp c B B_k k n * wilsonDeriv c (Q n) -
        C (wilsonElimETilde k n) * wilsonAvg c (Q n) := by
    have h3a_n := wilsonElim_eq_three_a c hP hrec1 hk (show 1 ≤ n by omega) hrec2
    dsimp only at h3a_n
    rw [wilsonDeriv_second_eq c P hk (show 1 ≤ n + 1 by omega),
      wilsonAvg_wilsonDeriv_eq c P hk (show 1 ≤ n + 1 by omega),
      wilsonDeriv_second_eq c P hk (show 1 ≤ n by omega), Nat.add_sub_cancel] at h3a_n
    exact hdvd_scale (q := C (wilsonElimF C_rec C_k k (n + 1)) * C (n : K)) hnp1_ne
      (by linear_combination h3a_n)
  have hdvd2 : wilsonDeriv c (Q (n - 1)) ∣
      wilsonElimDSharp c B C_rec B_k C_k k (n - 1) * wilsonDeriv c (Q (n - 2)) +
        C (wilsonElimE C_rec C_k k (n - 1)) * wilsonAvg c (Q (n - 2)) := by
    have h3b_p := wilsonElim_eq_three_b c hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    dsimp only at h3b_p
    rw [show n - 1 + 1 = n by omega, wilsonDeriv_second_eq c P hk (show 1 ≤ n - 1 by omega),
      wilsonAvg_wilsonDeriv_eq c P hk (show 1 ≤ n - 1 by omega),
      wilsonDeriv_second_eq c P hk (show 1 ≤ n by omega),
      show n - 1 - 1 = n - 2 by omega] at h3b_p
    exact hdvd_scale (q := C (wilsonElimF C_rec C_k k (n - 1)) * C (n : K)) hnm1_ne
      (by linear_combination h3b_p)
  have hrec_Q : X * Q (n - 1) =
      Q n + C (B_k (n - 1)) * Q (n - 1) + C (C_k (n - 1)) * Q (n - 2) := by
    have h := hrec2 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
  have hdvd_recD : wilsonDeriv c (Q (n - 1)) ∣
      wilsonDeriv c (Q n) + C (C_k (n - 1)) * wilsonDeriv c (Q (n - 2)) := by
    have hD := congrArg (wilsonDeriv c) hrec_Q
    simp only [wilsonDeriv_mul, wilsonDeriv_X, wilsonAvg_X, one_mul, map_add,
      wilsonDeriv_C, wilsonAvg_C, zero_mul, zero_add] at hD
    rw [show wilsonDeriv c (Q n) + C (C_k (n - 1)) * wilsonDeriv c (Q (n - 2)) =
        wilsonAvg c (Q (n - 1)) + (X + C (c / 4 - B_k (n - 1))) * wilsonDeriv c (Q (n - 1)) by
      rw [map_sub]; linear_combination -hD]
    exact dvd_add hD_dvd_S (dvd_mul_left _ _)
  have hdvd_recS : wilsonDeriv c (Q (n - 1)) ∣
      wilsonAvg c (Q n) + C (C_k (n - 1)) * wilsonAvg c (Q (n - 2)) := by
    have hS := congrArg (wilsonAvg c) hrec_Q
    simp only [wilsonAvg_mul, wilsonDeriv_X, wilsonAvg_X, mul_one, map_add,
      wilsonDeriv_C, wilsonAvg_C, mul_zero, zero_mul, add_zero] at hS
    rw [show wilsonAvg c (Q n) + C (C_k (n - 1)) * wilsonAvg c (Q (n - 2)) =
        C c * X * wilsonDeriv c (Q (n - 1)) +
          (X + C (c / 4 - B_k (n - 1))) * wilsonAvg c (Q (n - 1)) by
      rw [map_sub]; linear_combination -hS]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hD_dvd_S _)
  have hdvd4 : wilsonDeriv c (Q (n - 1)) ∣
      wilsonElimDTildeSharp c B B_k k n * wilsonDeriv c (Q (n - 2)) -
        C (wilsonElimETilde k n) * wilsonAvg c (Q (n - 2)) := by
    rcases dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdvd_recD (wilsonElimDTildeSharp c B B_k k n))
        (dvd_mul_of_dvd_right hdvd_recS (C (wilsonElimETilde k n)))) hdvd1 with ⟨w, hw⟩
    exact hdvd_scale (q := w) (hCk (n - 1) (by omega)) (by rw [mul_comm w, ← hw]; ring)
  let H := C (wilsonElimETilde k n) * wilsonElimDSharp c B C_rec B_k C_k k (n - 1) +
    C (wilsonElimE C_rec C_k k (n - 1)) * wilsonElimDTildeSharp c B B_k k n
  let g2 := EuclideanDomain.gcd (wilsonDeriv c (Q (n - 2))) (wilsonAvg c (Q (n - 2)))
  have hcop_g2 : IsCoprime (wilsonDeriv c (Q (n - 1))) g2 :=
    (wilson_common_root_not_consecutive c hQ0 hCk hrec2 (n - 2) g2 (wilsonDeriv c (Q (n - 1)))
      (fun φ x hx ↦ ⟨eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx,
        eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx⟩)
      (fun φ x hx ↦ by
        rw [show n - 2 + 1 = n - 1 by omega]
        exact ⟨hx, eval₂_eq_zero_of_dvd φ hD_dvd_S hx⟩)).symm
  have hdvd_Hg2 : wilsonDeriv c (Q (n - 1)) ∣ H * g2 := by
    have hHD : wilsonDeriv c (Q (n - 1)) ∣ H * wilsonDeriv c (Q (n - 2)) := by
      rw [show H * wilsonDeriv c (Q (n - 2)) =
          C (wilsonElimETilde k n) * (wilsonElimDSharp c B C_rec B_k C_k k (n - 1) *
            wilsonDeriv c (Q (n - 2)) + C (wilsonElimE C_rec C_k k (n - 1)) *
            wilsonAvg c (Q (n - 2))) + C (wilsonElimE C_rec C_k k (n - 1)) *
            (wilsonElimDTildeSharp c B B_k k n * wilsonDeriv c (Q (n - 2)) -
              C (wilsonElimETilde k n) * wilsonAvg c (Q (n - 2))) by simp only [H]; ring]
      exact dvd_add (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hHS : wilsonDeriv c (Q (n - 1)) ∣ H * wilsonAvg c (Q (n - 2)) := by
      rw [show H * wilsonAvg c (Q (n - 2)) =
          wilsonElimDTildeSharp c B B_k k n * (wilsonElimDSharp c B C_rec B_k C_k k (n - 1) *
            wilsonDeriv c (Q (n - 2)) + C (wilsonElimE C_rec C_k k (n - 1)) *
            wilsonAvg c (Q (n - 2))) - wilsonElimDSharp c B C_rec B_k C_k k (n - 1) *
            (wilsonElimDTildeSharp c B B_k k n * wilsonDeriv c (Q (n - 2)) -
              C (wilsonElimETilde k n) * wilsonAvg c (Q (n - 2))) by simp only [H]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hbez := congrArg (H * ·)
      (EuclideanDomain.gcd_eq_gcd_ab (wilsonDeriv c (Q (n - 2))) (wilsonAvg c (Q (n - 2))))
    change H * g2 = _ at hbez; rw [hbez, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hHD _) (dvd_mul_of_dvd_left hHS _)
  have hH_deg : H.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimDSharp_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_wilsonElimDTildeSharp_le _ _ _ _ _)))
  have hH0 : H = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop_g2.dvd_of_dvd_mul_right hdvd_Hg2) hne
    rw [hD_deg] at hle; omega
  have hDn_rel : C (wilsonElimETilde k (n - 1)) * wilsonElimDSharp c B C_rec B_k C_k k n +
      C (wilsonElimE C_rec C_k k n) * wilsonElimDTildeSharp c B B_k k (n - 1) = 0 := by
    have h3b_n := wilsonElim_eq_three_b c hP hrec1 hk (show 2 ≤ n by omega) hrec2
    dsimp only at h3b_n
    rw [hFn, map_zero, zero_mul, wilsonDeriv_second_eq c P hk (show 1 ≤ n by omega),
      wilsonAvg_wilsonDeriv_eq c P hk (show 1 ≤ n by omega)] at h3b_n
    have h0 : C (n : K) * (wilsonElimDSharp c B C_rec B_k C_k k n * wilsonDeriv c (Q (n - 1)) +
        C (wilsonElimE C_rec C_k k n) * wilsonAvg c (Q (n - 1))) = 0 := by
      linear_combination h3b_n
    have h1 := (mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr hn_ne)
    have h3 : (C (wilsonElimETilde k (n - 1)) * wilsonElimDSharp c B C_rec B_k C_k k n +
        C (wilsonElimE C_rec C_k k n) * wilsonElimDTildeSharp c B B_k k (n - 1)) *
        wilsonDeriv c (Q (n - 1)) = 0 := by
      linear_combination C (wilsonElimETilde k (n - 1)) * h1 +
        C (wilsonElimE C_rec C_k k n) * hrel_prev
    exact (mul_eq_zero.mp h3).resolve_right hD_ne
  have hD_solve : ∀ {a b : K} {p q : K[X]}, a ≠ 0 → C a * p + C b * q = 0 → p = -C (b / a) * q :=
    fun {a b p q} ha hpq ↦ by
      rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc,
        show C a * p = -C b * q by linear_combination hpq, div_eq_inv_mul, map_mul]; ring
  have hD_n_eq := hD_solve hEt_nm1 hDn_rel
  have hD_nm1_eq := hD_solve hEt_n hH0
  have hEn_ne : wilsonElimE C_rec C_k k n ≠ 0 := fun h0 ↦ wilsonElimPoly_not_both_zero c hP hrec1 hk
    (show 2 ≤ n by omega) hrec2 hCk
    ⟨by rw [wilsonElimPolyF_def, hD_n_eq, h0, hFn]; simp,
     by rw [wilsonElimPolyG_def, hD_n_eq, h0]; simp⟩
  have hEnm1_ne : wilsonElimE C_rec C_k k (n - 1) ≠ 0 := fun h0 ↦ wilsonElimPoly_not_both_zero c
    hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2 hCk
    ⟨by rw [wilsonElimPolyF_def, hD_nm1_eq, h0, show n - 1 + 1 = n by omega, hFn]; simp,
     by rw [wilsonElimPolyG_def, hD_nm1_eq, h0]; simp⟩
  let ρ := (wilsonElimE C_rec C_k k n * wilsonElimETilde k n) /
    (wilsonElimE C_rec C_k k (n - 1) * wilsonElimETilde k (n - 1))
  have hρ_ne : ρ ≠ 0 := div_ne_zero (mul_ne_zero hEn_ne hEt_n) (mul_ne_zero hEnm1_ne hEt_nm1)
  refine ⟨hEnm1_ne, ρ, hρ_ne, ?_, ?_⟩
  · have hC1 : wilsonElimE C_rec C_k k n * wilsonElimETilde k n =
        ρ * (wilsonElimE C_rec C_k k (n - 1) * wilsonElimETilde k (n - 1)) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1]
    have hC2 : wilsonElimE C_rec C_k k n / wilsonElimETilde k (n - 1) =
        ρ * (wilsonElimE C_rec C_k k (n - 1) / wilsonElimETilde k n) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1, hEt_n]
    rw [wilsonElimPolyF_def, wilsonElimPolyF_def, show n - 1 + 1 = n by omega, hFn, zero_mul,
      mul_zero, map_zero, add_zero, hD_n_eq, hD_nm1_eq, hC1, hC2]
    simp only [map_mul]; ring
  · have hC1 : wilsonElimETilde k n * (wilsonElimE C_rec C_k k n / wilsonElimETilde k (n - 1)) =
        ρ * wilsonElimE C_rec C_k k (n - 1) := by simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1]
    have hC2 : wilsonElimE C_rec C_k k n =
        ρ * (wilsonElimETilde k (n - 1) *
          (wilsonElimE C_rec C_k k (n - 1) / wilsonElimETilde k n)) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1, hEt_n]
    rw [wilsonElimPolyG_def, wilsonElimPolyG_def, hD_n_eq, hD_nm1_eq]
    simp only [mul_neg, neg_mul]
    rw [← mul_assoc (C (wilsonElimETilde k n)), ← map_mul, hC1, hC2]
    simp only [map_mul]; ring

private lemma wilsonElimPoly_proportional_step (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    wilsonElimE C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        wilsonElimPolyF c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyF c B C_rec B_k C_k k (n - 1) ∧
        wilsonElimPolyG c B C_rec B_k C_k k n =
          C ρ * wilsonElimPolyG c B C_rec B_k C_k k (n - 1) := by
  classical
  by_cases hFn : wilsonElimF C_rec C_k k n ≠ 0
  · exact wilsonElimPoly_proportional_of_elimF_ne_zero c hP hrec1 hk hn hrec2 hCk hFn
  · push Not at hFn
    exact wilsonElimPoly_proportional_of_elimF_eq_zero c hP hrec1 hk hn hrec2 hCk hFn

/-- Unconditional proportionality of `(wilsonElimPolyF, wilsonElimPolyG)` at every index `n ≥ 3`
to index `3` with a nonzero scalar multiplier `ρ : K`. -/
theorem wilsonElimPoly_proportional_forall (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∀ n, 3 ≤ n → ∃ ρ : K, ρ ≠ 0 ∧
      wilsonElimPolyF c B C_rec B_k C_k k n = C ρ * wilsonElimPolyF c B C_rec B_k C_k k 3 ∧
      wilsonElimPolyG c B C_rec B_k C_k k n = C ρ * wilsonElimPolyG c B C_rec B_k C_k k 3 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | succ m hm ih =>
    rcases ih with ⟨ρ₁, hρ₁, hf₁, hg₁⟩
    obtain ⟨_, ρ₂, hρ₂, hf₂, hg₂⟩ := wilsonElimPoly_proportional_step c hP hrec1 hk
      (show 4 ≤ m + 1 by omega) hrec2 hCk
    rw [Nat.add_sub_cancel] at hf₂ hg₂
    exact ⟨ρ₂ * ρ₁, mul_ne_zero hρ₂ hρ₁, by rw [hf₂, hf₁, ← mul_assoc, ← map_mul],
      by rw [hg₂, hg₁, ← mul_assoc, ← map_mul]⟩

/-- Closed-form leading identities linking `wilsonElimPolyF.coeff 2` and `wilsonElimPolyG.coeff 1`
at index `n ≥ 2` to `C_k (n - 1)` and `wilsonElimF`. -/
theorem wilsonElimPoly_leading_identities (c : K) (B C_rec B_k C_k : ℕ → K) {k n : ℕ}
    (hn : 2 ≤ n) :
    let a2 := (wilsonElimPolyF c B C_rec B_k C_k k n).coeff 2
    let b1 := (wilsonElimPolyG c B C_rec B_k C_k k n).coeff 1
    b1 + ((n : K) - 1) * a2 =
      -((k : K) ^ 2 / ((n + 1 : K) * (n + 2 : K))) * (C_k (n - 1) / ((n - 1 : ℕ) : K)) ∧
    b1 + (2 * (n : K) - 1) * a2 = -((k : K) / (n + 2 : K)) * wilsonElimF C_rec C_k k n := by
  set U := C_k (n - 1) / ((n - 1 : ℕ) : K)
  set V := C_rec (n + k - 1) / ((n + k - 1 : ℕ) : K)
  set d1 := (k : K) / ((n + 1 : K) * (n + 2 : K))
  have ha2 : (wilsonElimPolyF c B C_rec B_k C_k k n).coeff 2 = -(U - V) * d1 := by
    rw [wilsonElimPolyF_def, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C]
    have hmul2 : ∀ p q : K[X], p.natDegree ≤ 1 → q.natDegree ≤ 1 →
        (p * q).coeff 2 = p.coeff 1 * q.coeff 1 := fun p q hp hq ↦ by
      have hp' : p = C (p.coeff 1) * X + C (p.coeff 0) := by
        have hs := as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 2)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
        simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
      have hq' : q = C (q.coeff 1) * X + C (q.coeff 0) := by
        have hs := as_sum_range_C_mul_X_pow' q (by omega : q.natDegree < 2)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
        simp only [pow_zero, pow_one, mul_one] at hs; linear_combination hs
      rw [hp', hq', show (C (p.coeff 1) * X + C (p.coeff 0)) *
            (C (q.coeff 1) * X + C (q.coeff 0)) =
          C (p.coeff 1 * q.coeff 1) * X ^ 2 +
            C (p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1) * X +
            C (p.coeff 0 * q.coeff 0) by simp only [map_add, map_mul]; ring]
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp
    rw [hmul2 _ _ (natDegree_wilsonElimDSharp_le _ _ _ _ _ _ _)
        (natDegree_wilsonElimDTildeSharp_le _ _ _ _ _),
      wilsonElimDSharp_coeff_one, wilsonElimDTildeSharp_coeff_one]
    simp only [U, V, d1, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte,
      zero_sub, add_zero]
    ring
  have hb1 : (wilsonElimPolyG c B C_rec B_k C_k k n).coeff 1 =
      wilsonElimETilde k n * (U - V) - wilsonElimE C_rec C_k k n * d1 := by
    rw [wilsonElimPolyG_def, coeff_sub, coeff_C_mul, coeff_C_mul,
      wilsonElimDSharp_coeff_one, wilsonElimDTildeSharp_coeff_one]
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hn2 : (n + 2 : K) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  dsimp only
  rw [ha2, hb1, wilsonElimETilde_def, wilsonElimE_def, wilsonElimF_def]
  change _ ∧ _
  constructor
  · dsimp only [U, V, d1]; field_simp [hn1, hn2]; ring
  · dsimp only [U, V, d1]; field_simp [hn1, hn2]; ring

/-- Unconditional nonvanishing of `wilsonElimF C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem wilsonElimF_ne_zero_of_threeTerm (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    wilsonElimF C_rec C_k k n ≠ 0 := by
  intro hFn0
  obtain ⟨ρ₁, hρ₁, hf₁, hg₁⟩ :=
    wilsonElimPoly_proportional_forall c hP hrec1 hk hrec2 hCk n hn
  obtain ⟨ρ₂, hρ₂, hf₂, hg₂⟩ :=
    wilsonElimPoly_proportional_forall c hP hrec1 hk hrec2 hCk (2 * n) (by omega)
  have hF_id :=
    (wilsonElimPoly_leading_identities c B C_rec B_k C_k (k := k) (by omega : 2 ≤ n)).2
  rw [hFn0, mul_zero] at hF_id
  have hu_id :=
    (wilsonElimPoly_leading_identities c B C_rec B_k C_k (k := k) (by omega : 2 ≤ 2 * n)).1
  rw [show wilsonElimPolyF c B C_rec B_k C_k k (2 * n) =
        C (ρ₂ / ρ₁) * wilsonElimPolyF c B C_rec B_k C_k k n by
      rw [hf₂, hf₁, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hρ₁],
    show wilsonElimPolyG c B C_rec B_k C_k k (2 * n) =
        C (ρ₂ / ρ₁) * wilsonElimPolyG c B C_rec B_k C_k k n by
      rw [hg₂, hg₁, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hρ₁],
    coeff_C_mul, coeff_C_mul, show ((2 * n : ℕ) : K) = 2 * (n : K) by push_cast; ring] at hu_id
  have hrhs_ne : -((k : K) ^ 2 / ((2 * (n : K) + 1) * (2 * (n : K) + 2))) *
      (C_k (2 * n - 1) / ((2 * n - 1 : ℕ) : K)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (by exact_mod_cast (by omega : k ≠ 0)))
      (mul_ne_zero (by exact_mod_cast (by omega : 2 * n + 1 ≠ 0))
        (by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)))))
      (div_ne_zero (hCk (2 * n - 1) (by omega)) (by exact_mod_cast (by omega : 2 * n - 1 ≠ 0)))
  exact hrhs_ne (by linear_combination -hu_id + (ρ₂ / ρ₁) * hF_id)

/-- Unconditional nonvanishing of `wilsonElimE C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem wilsonElimE_ne_zero_of_threeTerm (c : K) {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    wilsonElimE C_rec C_k k n ≠ 0 := by
  simpa [Nat.add_sub_cancel] using
    (wilsonElimPoly_proportional_step c hP hrec1 hk (show 4 ≤ n + 1 by omega) hrec2 hCk).1

/-- Unconditional coprimality of `wilsonDeriv c P_{n-1}^{[k]}` and
`wilsonAvg c P_{n-1}^{[k]}` for all `k ≥ 1` and `n ≥ 3`. -/
theorem isCoprime_wilsonDeriv_wilsonAvg_monicWilsonDerivSeq (c : K) {P : ℕ → K[X]}
    {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    IsCoprime (wilsonDeriv c (monicWilsonDerivSeq c P k (n - 1)))
      (wilsonAvg c (monicWilsonDerivSeq c P k (n - 1))) :=
  isCoprime_wilsonDeriv_wilsonAvg_of_elimF_ne_zero c hP hrec1 hk hn hrec2 hCk
    (wilsonElimF_ne_zero_of_threeTerm c hP hrec1 hk hn hrec2 hCk)

/-- If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients `C_k m ≠ 0` (`m ≥ 1`) over any field `K` of
characteristic zero, then there exist fixed polynomials `f, g : K[X]` of degrees at most `2` and
`1` respectively, not simultaneously zero, and scalars `lam : ℕ → K`, such that for every
`n ≥ 3`, `lam n ≠ 0` and
`f * D_c^2 P_n^{[k-1]} + g * S_c D_c P_n^{[k-1]} + C (lam n) * P_n^{[k-1]} = 0`. -/
theorem wilsonElim_exists_secondOrder_eq_of_threeTerm (c : K) {P : ℕ → K[X]}
    {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicWilsonDerivSeq c P k m =
        monicWilsonDerivSeq c P k (m + 1) + C (B_k m) * monicWilsonDerivSeq c P k m +
          C (C_k m) * monicWilsonDerivSeq c P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∃ (f g : K[X]) (lam : ℕ → K),
      f.natDegree ≤ 2 ∧
      g.natDegree ≤ 1 ∧
      (f ≠ 0 ∨ g ≠ 0) ∧
      ∀ n, 3 ≤ n →
        lam n ≠ 0 ∧
        f * (wilsonDeriv c)^[2] (monicWilsonDerivSeq c P (k - 1) n) +
          g * wilsonAvg c (wilsonDeriv c (monicWilsonDerivSeq c P (k - 1) n)) +
          C (lam n) * monicWilsonDerivSeq c P (k - 1) n = 0 := by
  classical
  have hprop := wilsonElimPoly_proportional_forall c hP hrec1 hk hrec2 hCk
  let f := wilsonElimPolyF c B C_rec B_k C_k k 3
  let g := wilsonElimPolyG c B C_rec B_k C_k k 3
  let ρ : ℕ → K := fun n ↦ if h : 3 ≤ n then (hprop n h).choose else 1
  let lam : ℕ → K := fun n ↦
    ((k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1)) / ρ n
  have hfg_ne : f ≠ 0 ∨ g ≠ 0 := or_iff_not_and_not.mpr (by
    simpa only [not_not] using wilsonElimPoly_not_both_zero c hP hrec1 hk
      (show 2 ≤ 3 by omega) hrec2 hCk)
  refine ⟨f, g, lam, natDegree_wilsonElimPolyF_le _ _ _ _ _ _ _,
    natDegree_wilsonElimPolyG_le _ _ _ _ _ _ _, hfg_ne, fun n hn ↦ ?_⟩
  have hspec := (hprop n hn).choose_spec
  have hρ_eq : ρ n = (hprop n hn).choose := dite_eq_left hn
  have hρ_ne : ρ n ≠ 0 := hρ_eq ▸ hspec.1
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
    (by exact_mod_cast (by omega : n - 1 ≠ 0))) (wilsonElimETilde_ne_zero (K := K) hk (by omega)))
    (hCk (n - 1) (by omega))) hρ_ne, ?_⟩
  have h6 := wilsonElim_eq_six c hP hrec1 hk (show 2 ≤ n by omega) hrec2
  have hfn : wilsonElimPolyF c B C_rec B_k C_k k n = C (ρ n) * f := hρ_eq ▸ hspec.2.1
  have hgn : wilsonElimPolyG c B C_rec B_k C_k k n = C (ρ n) * g := hρ_eq ▸ hspec.2.2
  rw [hfn, hgn] at h6
  have hClam : C (ρ n) * C (lam n) =
      C ((k : K) / ((n - 1 : ℕ) : K) * wilsonElimETilde k n * C_k (n - 1)) := by
    rw [← map_mul]; congr 1; simp only [lam]; exact mul_div_cancel₀ _ hρ_ne
  exact (mul_eq_zero.mp (by
    linear_combination h6 + hClam * monicWilsonDerivSeq c P (k - 1) n :
    C (ρ n) * (f * (wilsonDeriv c)^[2] (monicWilsonDerivSeq c P (k - 1) n) +
      g * wilsonAvg c (wilsonDeriv c (monicWilsonDerivSeq c P (k - 1) n)) +
      C (lam n) * monicWilsonDerivSeq c P (k - 1) n) = 0)).resolve_left (by simp [hρ_ne])

end WilsonCoprimenessAndProportionality

end Papers.arxiv_2202_02637
