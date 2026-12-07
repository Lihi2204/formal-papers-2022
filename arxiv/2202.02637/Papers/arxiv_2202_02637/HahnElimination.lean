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

public import Papers.arxiv_2202_02637.HahnOperator

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 Elimination for the Hahn Difference Operator (`arXiv:2202.02637v3`)

Establishes the Section 2 cleared-denominator elimination identities for `hahnDeriv q ω`
(`q ≠ 0`, `∀ m ≥ 1, qInt q m ≠ 0`) and proves the unconditional second-order Hahn difference
equation (`hahnElim_exists_secondOrder_eq_of_threeTerm`) from coupled three-term recurrences for
`(P_n)` and `(P_n^{[k]})`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section HahnSection2Elimination

variable {K : Type*} [Field K] [CharZero K]

/-- Monic `k`-th `hahnDeriv q ω`-shifted derivative sequence `P_n^{[k]}`. -/
noncomputable def monicHahnDerivSeq (q ω : K) (P : ℕ → K[X]) (k n : ℕ) : K[X] :=
  C (qFact q n / qFact q (n + k)) * (hahnDeriv q ω)^[k] (P (n + k))

omit [CharZero K] in
theorem monicHahnDerivSeq_zero {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    (P : ℕ → K[X]) (n : ℕ) :
    monicHahnDerivSeq q ω P 0 n = P n := by
  simp [monicHahnDerivSeq, div_self (qFact_ne_zero hq n)]

theorem hahnDeriv_monicHahnDerivSeq_succ (q ω : K) (P : ℕ → K[X]) (k n : ℕ) :
    hahnDeriv q ω (monicHahnDerivSeq q ω P k (n + 1)) =
      C (qInt q (n + 1)) * monicHahnDerivSeq q ω P (k + 1) n := by
  rw [monicHahnDerivSeq, monicHahnDerivSeq, hahnDeriv_C_mul, ← Function.iterate_succ_apply'
    (hahnDeriv q ω) k, show n + 1 + k = n + (k + 1) by omega, qFact_succ q n, ← mul_assoc,
    ← map_mul]
  congr 2; ring

omit [CharZero K] in
theorem monic_and_natDegree_hahnDeriv_iterate {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) {p : K[X]} {m : ℕ}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = m) :
    ∀ k ≤ m, ((hahnDeriv q ω)^[k] p).natDegree = m - k ∧
      ((hahnDeriv q ω)^[k] p).leadingCoeff = qFact q m / qFact q (m - k)
  | 0, _ => by simp [hp_deg, hp_monic.leadingCoeff, div_self (qFact_ne_zero hq m)]
  | k + 1, hk => by
      have ih := monic_and_natDegree_hahnDeriv_iterate hq ω hp_monic hp_deg k (by omega)
      rw [Function.iterate_succ_apply']
      have hdg := natDegree_hahnDeriv (q := q) (ω := ω) (by rw [ih.1]; omega)
        (by rw [ih.1]; exact hq _ (by omega))
      rw [hdg.1, hdg.2, ih.1, ih.2]
      refine ⟨by omega, ?_⟩
      have hmk : m - k = (m - (k + 1)) + 1 := by omega
      rw [hmk, qFact_succ]
      have hf := qFact_ne_zero hq (m - (k + 1))
      have hi := hq (m - (k + 1) + 1) (by omega)
      field_simp [hf, hi]

omit [CharZero K] in
theorem monic_monicHahnDerivSeq {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m) (k n : ℕ) :
    (monicHahnDerivSeq q ω P k n).Monic ∧ (monicHahnDerivSeq q ω P k n).natDegree = n := by
  have hi := monic_and_natDegree_hahnDeriv_iterate hq ω (hP (n + k)).1 (hP (n + k)).2 k (by omega)
  rw [Nat.add_sub_cancel] at hi
  have hf1 := qFact_ne_zero hq n
  have hf2 := qFact_ne_zero hq (n + k)
  have hc_ne : qFact q n / qFact q (n + k) ≠ 0 := div_ne_zero hf1 hf2
  have hdeg : (monicHahnDerivSeq q ω P k n).natDegree = n := by
    rw [monicHahnDerivSeq, natDegree_C_mul hc_ne, hi.1]
  have hlc : (monicHahnDerivSeq q ω P k n).leadingCoeff = 1 := by
    rw [monicHahnDerivSeq, leadingCoeff_mul, leadingCoeff_C, hi.2]
    field_simp [hf1, hf2]
  exact ⟨hlc, hdeg⟩

/-- Section 2 linear polynomial `D_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimD (q ω : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) * X +
    C ((qInt q k * ω - B (n + k - 1)) * C_k (n - 1) / qInt q (n - 1) +
      B_k (n - 1) * C_rec (n + k - 1) / qInt q (n + k - 1))

/-- Section 2 scalar `E_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimE (q : K) (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  qInt q (k + 1) / qInt q (n - 1) * C_k (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)

/-- Section 2 scalar `F_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimF (q : K) (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  qInt q (n + k) / (qInt q (n + 1) * qInt q (n - 1)) * C_k (n - 1) -
    qInt q n / (qInt q (n + 1) * qInt q (n + k - 1)) * C_rec (n + k - 1)

/-- Section 2 linear polynomial `\widetilde{D}_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimDTilde (q ω : K) (B B_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (qInt q k / (qInt q (n + 1) * qInt q (n + 2))) * X +
    C ((B (n + k) - qInt q k * ω) / qInt q (n + 2) -
      qInt q (n + k + 1) / (qInt q (n + 1) * qInt q (n + 2)) * B_k n)

/-- Section 2 scalar `\widetilde{E}_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimETilde (q : K) (k n : ℕ) : K :=
  q * qInt q n * qInt q k / (qInt q (n + 1) * qInt q (n + 2))

/-- Section 2 quadratic polynomial `f_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimPolyF (q ω : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  -(hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) *
      hahnShift q ω (hahnElimDTilde q ω B B_k k n)) +
    C (hahnElimF q C_rec C_k k n * hahnElimF q C_rec C_k k (n + 1))

/-- Section 2 linear polynomial `\tilde{g}_n` for `hahnDeriv q ω`. -/
noncomputable def hahnElimPolyG (q ω : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (hahnElimETilde q k n) * hahnElimD q ω B C_rec B_k C_k k n -
    C (hahnElimE q C_rec C_k k n) * hahnShift q ω (hahnElimDTilde q ω B B_k k n) -
    C (qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)) *
      (C (q - 1) * X + C ω)

omit [CharZero K] in
lemma natDegree_hahnElimD_le (q ω : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (hahnElimD q ω B C_rec B_k C_k k n).natDegree ≤ 1 := by
  rw [hahnElimD]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) ((natDegree_C _).le.trans (by omega)))

omit [CharZero K] in
lemma natDegree_hahnElimDTilde_le (q ω : K) (B B_k : ℕ → K) (k n : ℕ) :
    (hahnElimDTilde q ω B B_k k n).natDegree ≤ 1 := by
  rw [hahnElimDTilde]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) ((natDegree_C _).le.trans (by omega)))

omit [CharZero K] in
lemma natDegree_hahnElimPolyF_le {q : K} (hq0 : q ≠ 0) (ω : K) (B C_rec B_k C_k : ℕ → K)
    (k n : ℕ) : (hahnElimPolyF q ω B C_rec B_k C_k k n).natDegree ≤ 2 := by
  rw [hahnElimPolyF]
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans (by omega)))
  rw [natDegree_neg]
  refine (natDegree_mul_le).trans ?_
  rw [hahnShift_natDegree hq0, hahnShift_natDegree hq0]
  exact Nat.add_le_add (natDegree_hahnElimD_le _ _ _ _ _ _ _ _)
    (natDegree_hahnElimDTilde_le _ _ _ _ _ _)

omit [CharZero K] in
lemma natDegree_hahnElimPolyG_le {q : K} (hq0 : q ≠ 0) (ω : K) (B C_rec B_k C_k : ℕ → K)
    (k n : ℕ) : (hahnElimPolyG q ω B C_rec B_k C_k k n).natDegree ≤ 1 := by
  rw [hahnElimPolyG]
  have h1 : (C (hahnElimETilde q k n) * hahnElimD q ω B C_rec B_k C_k k n).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_hahnElimD_le _ _ _ _ _ _ _ _)
  have h2 : (C (hahnElimE q C_rec C_k k n) *
      hahnShift q ω (hahnElimDTilde q ω B B_k k n)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans
      (by rw [hahnShift_natDegree hq0]; exact natDegree_hahnElimDTilde_le _ _ _ _ _ _)
  have h3 : (C (qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)) *
      (C (q - 1) * X + C ω)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
          ((natDegree_C _).le.trans (by omega))))
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3)

omit [CharZero K] in
lemma hahnElimETilde_ne_zero {q : K} (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : hahnElimETilde q k n ≠ 0 := by
  rw [hahnElimETilde]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hq0 (hq n hn)) (hq k hk))
    (mul_ne_zero (hq (n + 1) (by omega)) (hq (n + 2) (by omega)))

omit [CharZero K] in
lemma hahnDeriv_hahnElimD (q ω : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    hahnDeriv q ω (hahnElimD q ω B C_rec B_k C_k k n) =
      C (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) := by
  rw [hahnElimD, map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero]

omit [CharZero K] in
lemma hahnDeriv_hahnElimDTilde (q ω : K) (B B_k : ℕ → K) (k n : ℕ) :
    hahnDeriv q ω (hahnElimDTilde q ω B B_k k n) =
      C (qInt q k / (qInt q (n + 1) * qInt q (n + 2))) := by
  rw [hahnElimDTilde, map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero]

omit [CharZero K] in
lemma hahnElim_one_a {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    C (qInt q k) * y n + (C (q ^ k) * X + C (qInt q k * ω - B (n + k - 1))) * hahnDeriv q ω (y n) =
      C (qInt q (n + k) / qInt q (n + 1)) * hahnDeriv q ω (y (n + 1)) +
        C (qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)) * hahnDeriv q ω (y (n - 1)) := by
  intro y
  have h1 := congrArg (hahnDeriv q ω)^[k] (hrec1 (n + k - 1) (by omega))
  rw [hahnDeriv_iterate_X_mul q ω k hk, hahnDeriv_add_iterate, hahnDeriv_add_iterate,
    hahnDeriv_C_mul_iterate, hahnDeriv_C_mul_iterate] at h1
  have hidx1 : n + k - 1 + 1 = n + 1 + (k - 1) := by omega
  have hidx2 : n + k - 1 = n + (k - 1) := by omega
  have hidx3 : n + k - 1 - 1 = (n - 1) + (k - 1) := by omega
  have hD_rel : ∀ m, 1 ≤ m → (hahnDeriv q ω)^[k - 1] (P (m + (k - 1))) =
      C (qFact q (m + (k - 1)) / qFact q m) * y m := fun m _ ↦ by
    dsimp only [y, monicHahnDerivSeq]
    rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ (qFact_ne_zero hq _),
      div_self (qFact_ne_zero hq _), map_one, one_mul]
  have hDk_rel : ∀ m, 1 ≤ m → (hahnDeriv q ω)^[k] (P (m + (k - 1))) =
      C (qFact q (m + (k - 1)) / qFact q m) * hahnDeriv q ω (y m) := fun m hm ↦ by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hiter : (hahnDeriv q ω)^[k] (P (m + (k - 1))) =
        hahnDeriv q ω ((hahnDeriv q ω)^[k - 1] (P (m + (k - 1)))) := by
      nth_rw 1 [hk_eq]
      rw [Function.iterate_succ_apply']
    rw [hiter, hD_rel m hm, hahnDeriv_C_mul]
  rw [hidx1, hidx3, hidx2, hD_rel n hn, hDk_rel n hn, hDk_rel (n + 1) (by omega)] at h1
  have h1' := congrArg (C (qFact q n / qFact q (n + (k - 1))) * ·) h1
  have hfac_n : qFact q n / qFact q (n + (k - 1)) *
      (qFact q (n + (k - 1)) / qFact q n) = 1 :=
    (div_mul_div_cancel₀ (qFact_ne_zero hq _)).trans (div_self (qFact_ne_zero hq _))
  have hfac_np1 : qFact q n / qFact q (n + (k - 1)) *
      (qFact q (n + 1 + (k - 1)) / qFact q (n + 1)) = qInt q (n + k) / qInt q (n + 1) := by
    rw [show n + 1 + (k - 1) = (n + (k - 1)) + 1 by omega, qFact_succ q (n + (k - 1)),
      qFact_succ q n, show n + (k - 1) + 1 = n + k by omega]
    have ha := qFact_ne_zero hq n; have hb := qFact_ne_zero hq (n + (k - 1))
    have hc := hq (n + 1) (by omega)
    field_simp [ha, hb, hc]
  have hfac_nm1 : ∀ (hm : 2 ≤ n), (hahnDeriv q ω)^[k] (P (n - 1 + (k - 1))) =
      C (qFact q (n - 1 + (k - 1)) / qFact q (n - 1)) * hahnDeriv q ω (y (n - 1)) :=
    fun hm ↦ hDk_rel (n - 1) (by omega)
  have hzero_nm1 : n = 1 → (hahnDeriv q ω)^[k] (P (n - 1 + (k - 1))) = 0 ∧
      hahnDeriv q ω (y (n - 1)) = 0 := fun hn1 ↦ by
    subst hn1
    have hle : ((hahnDeriv q ω)^[k - 1] (P (k - 1))).natDegree ≤ 0 := by
      have : ∀ j, ((hahnDeriv q ω)^[j] (P (k - 1))).natDegree ≤ (k - 1) - j := fun j ↦ by
        induction j with
        | zero => simp [(hP (k - 1)).2]
        | succ j ih =>
            rw [Function.iterate_succ_apply']
            exact (natDegree_hahnDeriv_le _ _ _).trans (by omega)
      simpa using this (k - 1)
    have hy0 : (y 0).natDegree = 0 := by
      have h0 : y 0 = C (qFact q 0 / qFact q (k - 1)) * (hahnDeriv q ω)^[k - 1] (P (k - 1)) := by
        simp [y, monicHahnDerivSeq]
      rw [h0]
      exact Nat.le_zero.mp ((natDegree_C_mul_le _ _).trans hle)
    have hP0 : (hahnDeriv q ω)^[k] (P (0 + (k - 1))) = 0 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [show 0 + (k - 1) = k - 1 by omega]
      nth_rw 1 [hk_eq]
      rw [Function.iterate_succ_apply', eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hle), hahnDeriv_C]
    exact ⟨hP0, by rw [eq_C_of_natDegree_eq_zero hy0, hahnDeriv_C]⟩
  have hrhs_nm1 : C (qFact q n / qFact q (n + (k - 1))) *
      (C (C_rec (n + k - 1)) * (hahnDeriv q ω)^[k] (P (n - 1 + (k - 1)))) =
      C (qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)) * hahnDeriv q ω (y (n - 1)) := by
    by_cases hn2 : 2 ≤ n
    · rw [hfac_nm1 hn2, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
      congr 1
      have hna : n = (n - 1) + 1 := by omega
      have hq_n : qFact q n = qFact q (n - 1) * qInt q n := by
        conv_lhs => rw [hna, qFact_succ, ← hna]
      have hq_nk : qFact q (n + (k - 1)) = qFact q (n - 1 + (k - 1)) * qInt q (n + k - 1) := by
        rw [show n + (k - 1) = (n - 1 + (k - 1)) + 1 by omega, qFact_succ,
          show n - 1 + (k - 1) + 1 = n + k - 1 by omega]
      rw [hq_n, hq_nk]
      have ha := qFact_ne_zero hq (n - 1)
      have hb := qFact_ne_zero hq (n - 1 + (k - 1))
      have hc := hq (n + k - 1) (by omega)
      field_simp [ha, hb, hc]
    · have hn1 : n = 1 := by omega
      rcases hzero_nm1 hn1 with ⟨hA, hB⟩
      simp [hA, hB]
  have hL : C (qFact q n / qFact q (n + (k - 1))) * (C (qInt q k) * (C (qFact q (n + (k - 1)) /
      qFact q n) * y n) + (C (q ^ k) * X + C (qInt q k * ω)) * (C (qFact q (n + (k - 1)) /
      qFact q n) * hahnDeriv q ω (y n))) =
      C (qInt q k) * y n + (C (q ^ k) * X + C (qInt q k * ω)) * hahnDeriv q ω (y n) := by
    have hmul : ∀ p : K[X], C (qFact q n / qFact q (n + (k - 1))) *
        (C (qFact q (n + (k - 1)) / qFact q n) * p) = p := fun p ↦ by
      rw [← mul_assoc, ← map_mul, hfac_n, map_one, one_mul]
    linear_combination C (qInt q k) * hmul (y n) +
      (C (q ^ k) * X + C (qInt q k * ω)) * hmul (hahnDeriv q ω (y n))
  have hR : C (qFact q n / qFact q (n + (k - 1))) * (C (qFact q (n + 1 + (k - 1)) /
      qFact q (n + 1)) * hahnDeriv q ω (y (n + 1)) + C (B (n + k - 1)) *
      (C (qFact q (n + (k - 1)) / qFact q n) * hahnDeriv q ω (y n)) +
      C (C_rec (n + k - 1)) * (hahnDeriv q ω)^[k] (P (n - 1 + (k - 1)))) =
      C (qInt q (n + k) / qInt q (n + 1)) * hahnDeriv q ω (y (n + 1)) +
        C (B (n + k - 1)) * hahnDeriv q ω (y n) +
        C (qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)) * hahnDeriv q ω (y (n - 1)) := by
    rw [mul_add, mul_add, ← mul_assoc, ← map_mul, hfac_np1, hrhs_nm1]
    have hB : C (qFact q n / qFact q (n + (k - 1))) * (C (B (n + k - 1)) *
        (C (qFact q (n + (k - 1)) / qFact q n) * hahnDeriv q ω (y n))) =
        C (B (n + k - 1)) * hahnDeriv q ω (y n) := by
      rw [mul_left_comm (C (B _)), ← mul_assoc (C (qFact q n / _)), ← map_mul, hfac_n, map_one,
        one_mul]
    rw [hB]
  rw [← hidx2] at h1' hL hR
  rw [hL, hR] at h1'
  simp only [map_sub]
  linear_combination h1'

lemma hahnElim_one_b {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B_k C_k : ℕ → K} {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    C (1 / qInt q n) * X * hahnDeriv q ω (y n) =
      C (1 / qInt q (n + 1)) * hahnDeriv q ω (y (n + 1)) +
        C (B_k (n - 1) / qInt q n) * hahnDeriv q ω (y n) +
        C (C_k (n - 1) / qInt q (n - 1)) * hahnDeriv q ω (y (n - 1)) := by
  intro y
  have hrec := hrec2 (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hrec
  have hstep : ∀ m, 1 ≤ m → C (qInt q m) * monicHahnDerivSeq q ω P k (m - 1) =
      hahnDeriv q ω (y m) := fun m hm ↦ by
    have hh := hahnDeriv_monicHahnDerivSeq_succ q ω P (k - 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] at hh
    exact hh.symm
  have hQ0 : monicHahnDerivSeq q ω P k (n - 1) = C (1 / qInt q n) * hahnDeriv q ω (y n) := by
    rw [← hstep n (by omega), ← mul_assoc, ← map_mul, one_div, inv_mul_cancel₀ (hq n (by omega)),
      map_one, one_mul]
  have hQ1 : monicHahnDerivSeq q ω P k n = C (1 / qInt q (n + 1)) * hahnDeriv q ω (y (n + 1)) := by
    have := hstep (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at this
    rw [← this, ← mul_assoc, ← map_mul, one_div, inv_mul_cancel₀ (hq (n + 1) (by omega)),
      map_one, one_mul]
  have hQ2 : monicHahnDerivSeq q ω P k (n - 2) =
      C (1 / qInt q (n - 1)) * hahnDeriv q ω (y (n - 1)) := by
    have := hstep (n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at this
    rw [← this, ← mul_assoc, ← map_mul, one_div, inv_mul_cancel₀ (hq (n - 1) (by omega)),
      map_one, one_mul]
  rw [hQ0, hQ1, hQ2] at hrec
  simp only [div_eq_mul_inv, map_mul, one_mul, ← mul_assoc] at hrec ⊢
  linear_combination hrec

lemma hahnElim_eq_three {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnElimD q ω B C_rec B_k C_k k n * hahnDeriv q ω (y n) +
        C (qInt q k / qInt q (n - 1) * C_k (n - 1)) * y n =
      C (hahnElimF q C_rec C_k k n) * hahnDeriv q ω (y (n + 1)) := by
  intro y
  have e1 := hahnElim_one_a hq ω hP hrec1 hk (show 1 ≤ n by omega)
  have e2 := hahnElim_one_b hq ω hk hn hrec2
  dsimp only [y] at e1 e2 ⊢
  have hgn := hq n (by omega)
  have hgnk1 := hq (n + k - 1) (by omega)
  have hgnm1 := hq (n - 1) (by omega)
  have hgn1 := hq (n + 1) (by omega)
  let α : K := C_k (n - 1) / qInt q (n - 1)
  let β : K := qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)
  have hsub := congrArg₂ (· - ·)
    (congrArg (fun t ↦ C α * t) e1) (congrArg (fun t ↦ C β * t) e2)
  have hc1 : α * q ^ k - β * (1 / qInt q n) =
      q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1) := by
    dsimp only [α, β]; field_simp [hgn, hgnk1, hgnm1]
  have hc0 : α * (qInt q k * ω - B (n + k - 1)) + β * (B_k (n - 1) / qInt q n) =
      (qInt q k * ω - B (n + k - 1)) * C_k (n - 1) / qInt q (n - 1) +
        B_k (n - 1) * C_rec (n + k - 1) / qInt q (n + k - 1) := by
    dsimp only [α, β]; field_simp [hgn, hgnk1, hgnm1]
  have hc_y : α * qInt q k = qInt q k / qInt q (n - 1) * C_k (n - 1) := by
    dsimp only [α]; ring
  have hc_p1 : α * (qInt q (n + k) / qInt q (n + 1)) - β * (1 / qInt q (n + 1)) =
      hahnElimF q C_rec C_k k n := by
    dsimp only [α, β]; rw [hahnElimF]; field_simp [hgnk1, hgnm1, hgn1]
  have hc_m1 : C (α * (qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)) -
      β * (C_k (n - 1) / qInt q (n - 1))) = 0 := by
    have h0 : α * (qInt q n / qInt q (n + k - 1) * C_rec (n + k - 1)) -
        β * (C_k (n - 1) / qInt q (n - 1)) = 0 := by
      dsimp only [α, β]; ring
    rw [h0, map_zero]
  rw [hahnElimD, ← hc1, ← hc0, ← hc_y, ← hc_p1]
  simp only [map_sub, map_add, map_mul] at hsub hc_m1 ⊢
  linear_combination hsub + hc_m1 * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) (n - 1))

lemma hahnElim_eq_four {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnElimDTilde q ω B B_k k n * hahnDeriv q ω (y (n + 1)) -
        C (qInt q k / qInt q (n + 2)) * y (n + 1) =
      C (hahnElimF q C_rec C_k k (n + 1)) * hahnDeriv q ω (y n) := by
  intro y
  have e1 := hahnElim_one_a hq ω hP hrec1 hk (show 1 ≤ n + 1 by omega)
  have e2 := hahnElim_one_b hq ω hk (show 2 ≤ n + 1 by omega) hrec2
  dsimp only [y] at e1 e2 ⊢
  rw [Nat.add_sub_cancel] at e2
  have hgn1 := hq (n + 1) (by omega)
  have hgn2 := hq (n + 2) (by omega)
  have hgnk := hq (n + k) (by omega)
  have hgn := hq n hn
  have h1 : qInt q (n + 1 + k) = q ^ k * qInt q (n + 1) + qInt q k := by
    linear_combination qInt_add_sub q (n + 1) k
  let α : K := qInt q (n + k + 1) / qInt q (n + 2)
  let β : K := 1 / qInt q (n + 2)
  have hsub := congrArg₂ (· - ·)
    (congrArg (fun t ↦ C α * t) e2) (congrArg (fun t ↦ C β * t) e1)
  have hnk : qInt q (n + k + 1) = q ^ k * qInt q (n + 1) + qInt q k := by
    rw [show n + k + 1 = n + 1 + k by omega]; exact h1
  have hc1 : α * (1 / qInt q (n + 1)) - β * q ^ k =
      qInt q k / (qInt q (n + 1) * qInt q (n + 2)) := by
    dsimp only [α, β]; rw [hnk]; field_simp [hgn1, hgn2]; ring
  have hc0 : -α * (B_k n / qInt q (n + 1)) - β * (qInt q k * ω - B (n + k)) =
      (B (n + k) - qInt q k * ω) / qInt q (n + 2) -
        qInt q (n + k + 1) / (qInt q (n + 1) * qInt q (n + 2)) * B_k n := by
    dsimp only [α, β]; field_simp [hgn1, hgn2]; ring
  have hc_y : β * qInt q k = qInt q k / qInt q (n + 2) := by
    dsimp only [β]; ring
  have hc_p1 : C (α * (1 / qInt q (n + 2)) - β * (qInt q (n + 1 + k) / qInt q (n + 2))) = 0 := by
    have h0 : α * (1 / qInt q (n + 2)) - β * (qInt q (n + 1 + k) / qInt q (n + 2)) = 0 := by
      dsimp only [α, β]; rw [show n + 1 + k = n + k + 1 by omega]; ring
    rw [h0, map_zero]
  have hc_n : β * (qInt q (n + 1) / qInt q (n + k) * C_rec (n + k)) -
      α * (C_k n / qInt q n) = -hahnElimF q C_rec C_k k (n + 1) := by
    dsimp only [α, β]
    rw [hahnElimF, Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega,
      show n + 1 + k - 1 = n + k by omega, show n + 1 + k = n + k + 1 by omega]
    field_simp [hgn2, hgnk, hgn]; ring
  rw [hahnElimDTilde, ← hc1, ← hc0, ← hc_y]
  rw [show n + 1 + k - 1 = n + k by omega, show n + 1 + 1 = n + 2 by omega, Nat.add_sub_cancel]
    at e1 hsub
  have hF_neg : C (hahnElimF q C_rec C_k k (n + 1)) =
      -C (β * (qInt q (n + 1) / qInt q (n + k) * C_rec (n + k)) - α * (C_k n / qInt q n)) := by
    rw [hc_n, map_neg, neg_neg]
  rw [hF_neg]
  simp only [map_sub, map_mul, map_neg] at hsub hc_p1 ⊢
  linear_combination hsub +
    hc_p1 * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) (n + 2))

lemma hahnElim_eq_three_d {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) * (hahnDeriv q ω)^[2] (y n) +
        C (hahnElimE q C_rec C_k k n) * hahnDeriv q ω (y n) =
      C (hahnElimF q C_rec C_k k n) * (hahnDeriv q ω)^[2] (y (n + 1)) := by
  intro y
  have h3 := congrArg (hahnDeriv q ω) (hahnElim_eq_three hq ω hP hrec1 hk hn hrec2)
  rw [map_add, hahnDeriv_mul, hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_hahnElimD] at h3
  rw [Function.iterate_succ_apply', Function.iterate_one,
    Function.iterate_succ_apply', Function.iterate_one]
  have hE : (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) +
      qInt q k / qInt q (n - 1) * C_k (n - 1) = hahnElimE q C_rec C_k k n := by
    rw [hahnElimE, qInt_succ]; ring
  have hEC := congrArg C hE
  rw [map_add] at hEC
  linear_combination h3 - hEC * hahnDeriv q ω (y n)

lemma hahnElim_eq_four_d {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnShift q ω (hahnElimDTilde q ω B B_k k n) * (hahnDeriv q ω)^[2] (y (n + 1)) -
        C (hahnElimETilde q k n) * hahnDeriv q ω (y (n + 1)) =
      C (hahnElimF q C_rec C_k k (n + 1)) * (hahnDeriv q ω)^[2] (y n) := by
  intro y
  have h4 := congrArg (hahnDeriv q ω) (hahnElim_eq_four hq ω hP hrec1 hk hn hrec2)
  rw [map_sub, hahnDeriv_mul, hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_hahnElimDTilde] at h4
  rw [Function.iterate_succ_apply', Function.iterate_one,
    Function.iterate_succ_apply', Function.iterate_one]
  have hEt : qInt q k / (qInt q (n + 1) * qInt q (n + 2)) - qInt q k / qInt q (n + 2) =
      -hahnElimETilde q k n := by
    rw [hahnElimETilde]
    have hgn1 := hq (n + 1) (by omega)
    have hgn2 := hq (n + 2) (by omega)
    have hs1 : qInt q (n + 1) - 1 = q * qInt q n := by
      simpa using qInt_sub_one q (n := n + 1) (by omega)
    field_simp [hgn1, hgn2]; linear_combination -qInt q k * hs1
  have hEtC := congrArg C hEt
  rw [map_sub, map_neg] at hEtC
  linear_combination h4 - hEtC * hahnDeriv q ω (y (n + 1))

lemma hahnElim_eq_six {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnElimPolyF q ω B C_rec B_k C_k k n * (hahnDeriv q ω)^[2] (y n) +
        hahnElimPolyG q ω B C_rec B_k C_k k n * hahnDeriv q ω (y n) +
        C (qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)) *
          hahnShift q ω (y n) = 0 := by
  intro y
  have e3 := hahnElim_eq_three hq ω hP hrec1 hk hn hrec2
  have e3d := hahnElim_eq_three_d hq ω hP hrec1 hk hn hrec2
  have e4d := hahnElim_eq_four_d hq ω hP hrec1 hk (by omega : 1 ≤ n) hrec2
  have hshift := mul_hahnDeriv_eq q ω (y n)
  dsimp only [y] at e3 e3d e4d hshift
  rw [hahnElimPolyF, hahnElimPolyG]
  simp only [map_mul] at e3 e3d e4d hshift ⊢
  linear_combination
    -hahnShift q ω (hahnElimDTilde q ω B B_k k n) * e3d +
    C (hahnElimETilde q k n) * e3 -
    C (hahnElimF q C_rec C_k k n) * e4d -
    C (qInt q k / qInt q (n - 1)) * C (hahnElimETilde q k n) * C (C_k (n - 1)) * hshift

lemma hahnElim_eq_seven {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1)) :
    let y := monicHahnDerivSeq q ω P (k - 1)
    hahnElimPolyF q ω B C_rec B_k C_k k n * (hahnDeriv q ω)^[2] (y (n + 1)) +
        hahnElimPolyG q ω B C_rec B_k C_k k n * hahnDeriv q ω (y (n + 1)) +
        C (qInt q k / qInt q (n + 2) * hahnElimE q C_rec C_k k n) *
          hahnShift q ω (y (n + 1)) = 0 := by
  intro y
  have e4 := hahnElim_eq_four hq ω hP hrec1 hk (by omega : 1 ≤ n) hrec2
  have e3d := hahnElim_eq_three_d hq ω hP hrec1 hk hn hrec2
  have e4d := hahnElim_eq_four_d hq ω hP hrec1 hk (by omega : 1 ≤ n) hrec2
  have hshift := mul_hahnDeriv_eq q ω (y (n + 1))
  have hshD : (C (q - 1) * X + C ω) * hahnDeriv q ω (hahnElimD q ω B C_rec B_k C_k k n) =
      hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) - hahnElimD q ω B C_rec B_k C_k k n :=
    mul_hahnDeriv_eq q ω _
  have hshDT : (C (q - 1) * X + C ω) * hahnDeriv q ω (hahnElimDTilde q ω B B_k k n) =
      hahnShift q ω (hahnElimDTilde q ω B B_k k n) - hahnElimDTilde q ω B B_k k n :=
    mul_hahnDeriv_eq q ω _
  rw [hahnDeriv_hahnElimD] at hshD
  rw [hahnDeriv_hahnElimDTilde] at hshDT
  dsimp only [y] at e4 e3d e4d hshift
  rw [hahnElimPolyF, hahnElimPolyG]
  have hET_id : hahnElimETilde q k n =
      qInt q k / qInt q (n + 2) - qInt q k / (qInt q (n + 1) * qInt q (n + 2)) := by
    rw [hahnElimETilde]
    have hgn1 := hq (n + 1) (by omega)
    have hgn2 := hq (n + 2) (by omega)
    have hs1 : qInt q (n + 1) - 1 = q * qInt q n := by
      simpa using qInt_sub_one q (n := n + 1) (by omega)
    field_simp [hgn1, hgn2]; linear_combination -qInt q k * hs1
  have hE_id : hahnElimE q C_rec C_k k n =
      qInt q k / qInt q (n - 1) * C_k (n - 1) +
        (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) := by
    rw [hahnElimE, qInt_succ]; ring
  have hc_zero := congrArg C (show hahnElimETilde q k n *
      (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) +
      hahnElimE q C_rec C_k k n * (qInt q k / (qInt q (n + 1) * qInt q (n + 2))) -
      qInt q k / qInt q (n + 2) * hahnElimE q C_rec C_k k n +
      qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1) = 0 by
    linear_combination -hahnElimETilde q k n * hE_id + hahnElimE q C_rec C_k k n * hET_id)
  simp only [map_add, map_sub, map_mul, map_zero] at e4 e3d e4d hshift hshD hshDT hc_zero ⊢
  linear_combination
    -hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) * e4d -
    C (hahnElimF q C_rec C_k k (n + 1)) * e3d -
    C (hahnElimE q C_rec C_k k n) * e4 -
    C (qInt q k / qInt q (n + 2)) * C (hahnElimE q C_rec C_k k n) * hshift +
    (C (hahnElimETilde q k n) * hahnDeriv q ω (y (n + 1))) * hshD +
    (C (hahnElimE q C_rec C_k k n) * hahnDeriv q ω (y (n + 1))) * hshDT -
    (((C q - C 1) * X + C ω) * hahnDeriv q ω (y (n + 1))) * hc_zero

end HahnSection2Elimination

section HahnCoprimenessAndProportionality

variable {K : Type*} [Field K] [CharZero K]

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

omit [CharZero K] in
private lemma not_common_root_consecutive_of_threeTerm' {L : Type*} [Field L] (φ : K →+* L)
    {Q : ℕ → K[X]} {B_k C_k : ℕ → K} (hQ0 : Q 0 = 1) (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0)
    (hrec : ∀ m, 1 ≤ m → X * Q m = Q (m + 1) + C (B_k m) * Q m + C (C_k m) * Q (m - 1)) :
    ∀ m (x : L), (Q m).eval₂ φ x = 0 → (Q (m + 1)).eval₂ φ x = 0 → False
  | 0, x, h0, _ => by simp [hQ0] at h0
  | m + 1, x, hm1, hm2 => by
      have hev := congrArg (eval₂ φ x) (hrec (m + 1) (by omega))
      simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C, Nat.add_sub_cancel] at hev
      rw [hm1, hm2, mul_zero, mul_zero, zero_add, zero_add] at hev
      have hC : φ (C_k (m + 1)) ≠ 0 := by
        rw [← map_zero φ]; exact φ.injective.ne (hCk (m + 1) (by omega))
      exact not_common_root_consecutive_of_threeTerm' φ hQ0 hCk hrec m x
        ((mul_eq_zero.mp hev.symm).resolve_left hC) hm1

private lemma hahnDeriv_monicHahnDerivSeq_step (q ω : K) (P : ℕ → K[X]) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) m) =
      C (qInt q m) * monicHahnDerivSeq q ω P k (m - 1) := by
  simpa [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] using
    hahnDeriv_monicHahnDerivSeq_succ q ω P (k - 1) (m - 1)

private lemma hahnDeriv_second_eq (q ω : K) (P : ℕ → K[X]) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) m) =
      C (qInt q m) * hahnDeriv q ω (monicHahnDerivSeq q ω P k (m - 1)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    hahnDeriv_monicHahnDerivSeq_step q ω P hk hm, hahnDeriv_C_mul]

private lemma hahnElimPoly_not_both_zero {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ¬ (hahnElimPolyF q ω B C_rec B_k C_k k m = 0 ∧
        hahnElimPolyG q ω B C_rec B_k C_k k m = 0) := by
  intro ⟨hf0, hg0⟩
  have h6 := hahnElim_eq_six hq ω hP hrec1 hk hm hrec2
  dsimp only at h6
  rw [hf0, hg0, zero_mul, zero_mul, zero_add, zero_add] at h6
  have hc0 : qInt q k / qInt q (m - 1) * hahnElimETilde q k m * C_k (m - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (hq k hk) (hq (m - 1) (by omega)))
      (hahnElimETilde_ne_zero hq0 hq hk (by omega))) (hCk (m - 1) (by omega))
  have hsh0 : hahnShift q ω (monicHahnDerivSeq q ω P (k - 1) m) = 0 :=
    (mul_eq_zero.mp h6).resolve_left (C_ne_zero.mpr hc0)
  have hy0 : monicHahnDerivSeq q ω P (k - 1) m = 0 :=
    hahnShift_injective hq0 ω (by simpa [hahnShift_zero] using hsh0)
  exact (monic_monicHahnDerivSeq hq ω hP (k - 1) m).1.ne_zero hy0

private lemma isCoprime_hahnDeriv_of_elimF_ne_zero {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : hahnElimF q C_rec C_k k n ≠ 0) :
    IsCoprime (hahnDeriv q ω (monicHahnDerivSeq q ω P k (n - 1)))
      (monicHahnDerivSeq q ω P k (n - 1)) := by
  classical
  let Q := monicHahnDerivSeq q ω P k
  let g := EuclideanDomain.gcd (hahnDeriv q ω (Q (n - 1))) (Q (n - 1))
  by_contra hnot
  have hg_not_unit : ¬ IsUnit g := fun ⟨u, hu⟩ ↦ hnot
    ⟨EuclideanDomain.gcdA (hahnDeriv q ω (Q (n - 1))) (Q (n - 1)) * ↑u⁻¹,
     EuclideanDomain.gcdB (hahnDeriv q ω (Q (n - 1))) (Q (n - 1)) * ↑u⁻¹, by
      have hinv : (u : K[X]) * ↑u⁻¹ = 1 := Units.mul_inv u
      rw [hu] at hinv
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (hahnDeriv q ω (Q (n - 1))) (Q (n - 1))
      change g = _ at hbez
      linear_combination hinv - ↑u⁻¹ * hbez⟩
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  obtain ⟨x, hx⟩ := exists_root_in_algClosure hg_not_unit
  have hDQ : (hahnDeriv q ω (Q (n - 1))).eval₂ φ x = 0 := by
    rcases EuclideanDomain.gcd_dvd_left (hahnDeriv q ω (Q (n - 1))) (Q (n - 1)) with ⟨w, hw⟩
    rw [hw, eval₂_mul, hx, zero_mul]
  have hQ : (Q (n - 1)).eval₂ φ x = 0 := by
    rcases EuclideanDomain.gcd_dvd_right (hahnDeriv q ω (Q (n - 1))) (Q (n - 1)) with ⟨w, hw⟩
    rw [hw, eval₂_mul, hx, zero_mul]
  have hDy : (hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n)).eval₂ φ x = 0 := by
    rw [hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega), eval₂_mul, hQ, mul_zero]
  have hy_val : (hahnShift q ω (monicHahnDerivSeq q ω P (k - 1) n)).eval₂ φ x =
      (monicHahnDerivSeq q ω P (k - 1) n).eval₂ φ x := by
    have hs := congrArg (eval₂ φ x) (mul_hahnDeriv_eq q ω (monicHahnDerivSeq q ω P (k - 1) n))
    simp only [eval₂_mul, eval₂_sub, hDy, mul_zero] at hs
    exact sub_eq_zero.mp hs.symm
  have hy0 : (monicHahnDerivSeq q ω P (k - 1) n).eval₂ φ x = 0 := by
    have e6 := congrArg (eval₂ φ x) (hahnElim_eq_six hq ω hP hrec1 hk hn hrec2)
    rw [hahnDeriv_second_eq q ω P hk (by omega)] at e6
    dsimp only [Q] at hDQ
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_zero, hDQ, hDy, hy_val, mul_zero,
      zero_add] at e6
    have hc0 : qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero (hq k hk) (hq (n - 1) (by omega)))
        (hahnElimETilde_ne_zero hq0 hq hk (by omega))) (hCk (n - 1) (by omega))
    exact (mul_eq_zero.mp e6).resolve_left (map_zero φ ▸ φ.injective.ne hc0)
  have hQn : (Q n).eval₂ φ x = 0 := by
    have e3 := congrArg (eval₂ φ x) (hahnElim_eq_three hq ω hP hrec1 hk hn hrec2)
    rw [hahnDeriv_monicHahnDerivSeq_step q ω P hk (show 1 ≤ n + 1 by omega),
      Nat.add_sub_cancel] at e3
    simp only [eval₂_add, eval₂_mul, eval₂_C, hDy, hy0, mul_zero, add_zero] at e3
    have hc : φ (hahnElimF q C_rec C_k k n) * φ (qInt q (n + 1)) ≠ 0 :=
      mul_ne_zero (map_zero φ ▸ φ.injective.ne hFn)
        (map_zero φ ▸ φ.injective.ne (hq (n + 1) (by omega)))
    exact (mul_eq_zero.mp (by linear_combination -e3 :
      φ (hahnElimF q C_rec C_k k n) * φ (qInt q (n + 1)) * (Q n).eval₂ φ x = 0)).resolve_left hc
  have hQ0 : Q 0 = 1 := by
    have := monic_monicHahnDerivSeq hq ω hP k 0
    exact eq_one_of_monic_natDegree_zero this.1 this.2
  exact not_common_root_consecutive_of_threeTerm' φ hQ0 hCk hrec2 (n - 1) x hQ
    (by rwa [show n - 1 + 1 = n by omega])

private lemma hahnElimPoly_proportional_of_elimF_ne_zero {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : hahnElimF q C_rec C_k k n ≠ 0) :
    hahnElimE q C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        hahnElimPolyF q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1) ∧
        hahnElimPolyG q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyG q ω B C_rec B_k C_k k (n - 1) := by
  let Q := monicHahnDerivSeq q ω P k
  have hQdeg : (Q (n - 1)).natDegree = n - 1 := (monic_monicHahnDerivSeq hq ω hP k (n - 1)).2
  have hDQdeg : (hahnDeriv q ω (Q (n - 1))).natDegree = n - 2 := by
    have h := natDegree_hahnDeriv (q := q) (ω := ω) (by rw [hQdeg]; omega)
      (by rw [hQdeg]; exact hq _ (by omega))
    rw [h.1, hQdeg]; omega
  have hcop : IsCoprime (hahnDeriv q ω (Q (n - 1))) (Q (n - 1)) :=
    isCoprime_hahnDeriv_of_elimF_ne_zero hq0 hq ω hP hrec1 hk (by omega) hrec2 hCk hFn
  let cn := qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)
  let dn := qInt q k / qInt q (n + 1) * hahnElimE q C_rec C_k k (n - 1)
  have hcn_ne : cn ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero (hq k hk) (hq (n - 1) (by omega)))
    (hahnElimETilde_ne_zero hq0 hq hk (by omega))) (hCk (n - 1) (by omega))
  let pA := C dn * hahnElimPolyF q ω B C_rec B_k C_k k n -
    C cn * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1)
  let pB := C dn * hahnElimPolyG q ω B C_rec B_k C_k k n -
    C cn * hahnElimPolyG q ω B C_rec B_k C_k k (n - 1)
  have hAB : pA * hahnDeriv q ω (Q (n - 1)) = -pB * Q (n - 1) := by
    have h6 := hahnElim_eq_six hq ω hP hrec1 hk (show 2 ≤ n by omega) hrec2
    have h7 := hahnElim_eq_seven hq ω hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    dsimp only at h6 h7
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h7
    rw [hahnDeriv_second_eq q ω P hk (by omega),
      hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega)] at h6 h7
    have hcomb : C (qInt q n) * (pA * hahnDeriv q ω (Q (n - 1)) + pB * Q (n - 1)) = 0 := by
      dsimp only [pA, pB, Q]; linear_combination C dn * h6 - C cn * h7
    have hcomb' := (mul_eq_zero.mp hcomb).resolve_left (C_ne_zero.mpr (hq n (by omega)))
    linear_combination hcomb'
  have hA_deg : pA.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_hahnElimPolyF_le hq0 _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_hahnElimPolyF_le hq0 _ _ _ _ _ _ _)))
  have hB_deg : pB.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_hahnElimPolyG_le hq0 _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_hahnElimPolyG_le hq0 _ _ _ _ _ _ _)))
  have hA0 : pA = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right ⟨-pB, by
      linear_combination hAB⟩) hne
    rw [hQdeg] at hle; omega
  have hB0 : pB = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_right ⟨-pA, by
      linear_combination hAB⟩) hne
    rw [hDQdeg] at hle; omega
  have hdn_ne : dn ≠ 0 := fun hdn0 ↦
    hahnElimPoly_not_both_zero hq0 hq ω hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2 hCk
      ⟨by simpa [pA, hdn0, hcn_ne] using hA0, by simpa [pB, hdn0, hcn_ne] using hB0⟩
  have hdiv : ∀ {p₁ p₂ : K[X]}, C dn * p₁ - C cn * p₂ = 0 → p₁ = C (cn / dn) * p₂ :=
    fun {p₁ p₂} h ↦ by
      rw [← one_mul p₁, ← map_one C, ← inv_mul_cancel₀ hdn_ne, map_mul, mul_assoc,
        sub_eq_zero.mp h, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  exact ⟨fun h0 ↦ hdn_ne (by simp [dn, h0]), cn / dn, div_ne_zero hcn_ne hdn_ne, hdiv hA0, hdiv hB0⟩

private lemma hahnElimPoly_proportional_of_elimF_eq_zero {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : hahnElimF q C_rec C_k k n = 0) :
    hahnElimE q C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        hahnElimPolyF q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1) ∧
        hahnElimPolyG q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyG q ω B C_rec B_k C_k k (n - 1) := by
  classical
  let Q := monicHahnDerivSeq q ω P k
  have hgn := hq n (by omega)
  have hgnm1 := hq (n - 1) (by omega)
  have hgn1 := hq (n + 1) (by omega)
  have hEt_n := hahnElimETilde_ne_zero hq0 hq hk (show 1 ≤ n by omega)
  have hEt_nm1 := hahnElimETilde_ne_zero hq0 hq hk (show 1 ≤ n - 1 by omega)
  have hQdeg_m1 : (Q (n - 1)).natDegree = n - 1 := (monic_monicHahnDerivSeq hq ω hP k (n - 1)).2
  have hDQ_deg : (hahnDeriv q ω (Q (n - 1))).natDegree = n - 2 := by
    have h := natDegree_hahnDeriv (q := q) (ω := ω) (by rw [hQdeg_m1]; omega)
      (by rw [hQdeg_m1]; exact hq _ (by omega))
    rw [h.1, hQdeg_m1]; omega
  have hDQ_ne : hahnDeriv q ω (Q (n - 1)) ≠ 0 :=
    hahnDeriv_ne_zero (by rw [hQdeg_m1]; omega) (by rw [hQdeg_m1]; exact hq _ (by omega))
  have h4d_prev := hahnElim_eq_four_d hq ω hP hrec1 hk (show 1 ≤ n - 1 by omega) hrec2
  dsimp only at h4d_prev
  rw [show n - 1 + 1 = n by omega, hFn, map_zero, zero_mul,
    hahnDeriv_second_eq q ω P hk (by omega),
    hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega)] at h4d_prev
  have hrel_prev : hahnShift q ω (hahnElimDTilde q ω B B_k k (n - 1)) * hahnDeriv q ω (Q (n - 1)) =
      C (hahnElimETilde q k (n - 1)) * Q (n - 1) := by
    have h0 := (mul_eq_zero.mp (by linear_combination h4d_prev :
      C (qInt q n) * (hahnShift q ω (hahnElimDTilde q ω B B_k k (n - 1)) *
        hahnDeriv q ω (Q (n - 1)) - C (hahnElimETilde q k (n - 1)) * Q (n - 1)) = 0)).resolve_left
      (C_ne_zero.mpr hgn)
    exact sub_eq_zero.mp h0
  have hdvd_scale : ∀ {a : K} {p₁ p₂ : K[X]}, a ≠ 0 →
      C a * p₁ = p₂ * hahnDeriv q ω (Q (n - 1)) → hahnDeriv q ω (Q (n - 1)) ∣ p₁ :=
    fun {a p₁ p₂} ha hpq ↦ ⟨C a⁻¹ * p₂, by
      rw [← one_mul p₁, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc, hpq]; ring⟩
  have hD_dvd_Q : hahnDeriv q ω (Q (n - 1)) ∣ Q (n - 1) := hdvd_scale hEt_nm1 hrel_prev.symm
  have hdvd1 : hahnDeriv q ω (Q (n - 1)) ∣
      hahnShift q ω (hahnElimDTilde q ω B B_k k n) * hahnDeriv q ω (Q n) -
        C (hahnElimETilde q k n) * Q n := by
    have h4d_n := hahnElim_eq_four_d hq ω hP hrec1 hk (show 1 ≤ n by omega) hrec2
    dsimp only at h4d_n
    rw [hahnDeriv_second_eq q ω P hk (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel,
      hahnDeriv_monicHahnDerivSeq_step q ω P hk (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel,
      hahnDeriv_second_eq q ω P hk (by omega)] at h4d_n
    exact hdvd_scale (p₂ := C (hahnElimF q C_rec C_k k (n + 1)) * C (qInt q n)) hgn1
      (by linear_combination h4d_n)
  have hdvd2 : hahnDeriv q ω (Q (n - 1)) ∣
      hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) * hahnDeriv q ω (Q (n - 2)) +
        C (hahnElimE q C_rec C_k k (n - 1)) * Q (n - 2) := by
    have h3d_p := hahnElim_eq_three_d hq ω hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    dsimp only at h3d_p
    rw [show n - 1 + 1 = n by omega, hahnDeriv_second_eq (m := n) q ω P hk (by omega),
      hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega),
      hahnDeriv_second_eq (m := n - 1) q ω P hk (by omega),
      show n - 1 - 1 = n - 2 by omega] at h3d_p
    exact hdvd_scale (p₂ := C (hahnElimF q C_rec C_k k (n - 1)) * C (qInt q n)) hgnm1
      (by linear_combination h3d_p)
  have hrec_Q : X * Q (n - 1) =
      Q n + C (B_k (n - 1)) * Q (n - 1) + C (C_k (n - 1)) * Q (n - 2) := by
    have h := hrec2 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
  have hdvd_recD : hahnDeriv q ω (Q (n - 1)) ∣
      hahnDeriv q ω (Q n) + C (C_k (n - 1)) * hahnDeriv q ω (Q (n - 2)) := by
    have hD := congrArg (hahnDeriv q ω) hrec_Q
    rw [hahnDeriv_X_mul, map_add, map_add, hahnDeriv_C_mul, hahnDeriv_C_mul] at hD
    have hfac : hahnDeriv q ω (Q n) + C (C_k (n - 1)) * hahnDeriv q ω (Q (n - 2)) =
        Q (n - 1) + ((C q * X + C ω) - C (B_k (n - 1))) * hahnDeriv q ω (Q (n - 1)) := by
      linear_combination -hD
    rw [hfac]
    exact dvd_add hD_dvd_Q (dvd_mul_left _ _)
  have hdvd_recQ : hahnDeriv q ω (Q (n - 1)) ∣ Q n + C (C_k (n - 1)) * Q (n - 2) := by
    have hfac : Q n + C (C_k (n - 1)) * Q (n - 2) =
        (X - C (B_k (n - 1))) * Q (n - 1) := by linear_combination -hrec_Q
    rw [hfac]
    exact dvd_mul_of_dvd_right hD_dvd_Q _
  have hdvd4 : hahnDeriv q ω (Q (n - 1)) ∣
      hahnShift q ω (hahnElimDTilde q ω B B_k k n) * hahnDeriv q ω (Q (n - 2)) -
        C (hahnElimETilde q k n) * Q (n - 2) := by
    rcases dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdvd_recD
        (hahnShift q ω (hahnElimDTilde q ω B B_k k n)))
        (dvd_mul_of_dvd_right hdvd_recQ (C (hahnElimETilde q k n)))) hdvd1 with ⟨w, hw⟩
    exact hdvd_scale (p₂ := w) (hCk (n - 1) (by omega)) (by linear_combination hw)
  let H := C (hahnElimETilde q k n) * hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) +
    C (hahnElimE q C_rec C_k k (n - 1)) * hahnShift q ω (hahnElimDTilde q ω B B_k k n)
  let g2 := EuclideanDomain.gcd (hahnDeriv q ω (Q (n - 2))) (Q (n - 2))
  have hcop_g2 : IsCoprime (hahnDeriv q ω (Q (n - 1))) g2 := by
    by_contra hnot
    let d := EuclideanDomain.gcd (hahnDeriv q ω (Q (n - 1))) g2
    have hd_not_unit : ¬ IsUnit d := fun ⟨u, hu⟩ ↦ hnot
      ⟨EuclideanDomain.gcdA (hahnDeriv q ω (Q (n - 1))) g2 * ↑u⁻¹,
       EuclideanDomain.gcdB (hahnDeriv q ω (Q (n - 1))) g2 * ↑u⁻¹, by
        have hinv : (u : K[X]) * ↑u⁻¹ = 1 := Units.mul_inv u
        rw [hu] at hinv
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (hahnDeriv q ω (Q (n - 1))) g2
        change d = _ at hbez
        linear_combination hinv - ↑u⁻¹ * hbez⟩
    let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    obtain ⟨x, hx⟩ := exists_root_in_algClosure hd_not_unit
    have h1 : (Q (n - 1)).eval₂ φ x = 0 := by
      have hdvd : d ∣ Q (n - 1) := dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hD_dvd_Q
      rcases hdvd with ⟨w, hw⟩
      rw [hw, eval₂_mul, hx, zero_mul]
    have h2 : (Q (n - 2)).eval₂ φ x = 0 := by
      have hdvd : d ∣ Q (n - 2) :=
        dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
      rcases hdvd with ⟨w, hw⟩
      rw [hw, eval₂_mul, hx, zero_mul]
    have hQ0 : Q 0 = 1 := by
      have := monic_monicHahnDerivSeq hq ω hP k 0
      exact eq_one_of_monic_natDegree_zero this.1 this.2
    exact not_common_root_consecutive_of_threeTerm' φ hQ0 hCk hrec2 (n - 2) x h2
      (by rwa [show n - 2 + 1 = n - 1 by omega])
  have hdvd_Hg2 : hahnDeriv q ω (Q (n - 1)) ∣ H * g2 := by
    have hHD : hahnDeriv q ω (Q (n - 1)) ∣ H * hahnDeriv q ω (Q (n - 2)) := by
      rw [show H * hahnDeriv q ω (Q (n - 2)) =
          C (hahnElimETilde q k n) *
            (hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) * hahnDeriv q ω (Q (n - 2)) +
              C (hahnElimE q C_rec C_k k (n - 1)) * Q (n - 2)) +
          C (hahnElimE q C_rec C_k k (n - 1)) *
            (hahnShift q ω (hahnElimDTilde q ω B B_k k n) * hahnDeriv q ω (Q (n - 2)) -
              C (hahnElimETilde q k n) * Q (n - 2)) by simp only [H]; ring]
      exact dvd_add (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hHQ : hahnDeriv q ω (Q (n - 1)) ∣ H * Q (n - 2) := by
      rw [show H * Q (n - 2) =
          hahnShift q ω (hahnElimDTilde q ω B B_k k n) *
            (hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) * hahnDeriv q ω (Q (n - 2)) +
              C (hahnElimE q C_rec C_k k (n - 1)) * Q (n - 2)) -
          hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) *
            (hahnShift q ω (hahnElimDTilde q ω B B_k k n) * hahnDeriv q ω (Q (n - 2)) -
              C (hahnElimETilde q k n) * Q (n - 2)) by simp only [H]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hbez := congrArg (H * ·)
      (EuclideanDomain.gcd_eq_gcd_ab (hahnDeriv q ω (Q (n - 2))) (Q (n - 2)))
    change H * g2 = _ at hbez
    rw [hbez, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hHD _) (dvd_mul_of_dvd_left hHQ _)
  have hH_deg : H.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans
      (by rw [hahnShift_natDegree hq0]; exact natDegree_hahnElimD_le _ _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans
      (by rw [hahnShift_natDegree hq0]; exact natDegree_hahnElimDTilde_le _ _ _ _ _ _)))
  have hH0 : H = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop_g2.dvd_of_dvd_mul_right hdvd_Hg2) hne
    rw [hDQ_deg] at hle; omega
  have hDn_rel :
      C (hahnElimETilde q k (n - 1)) * hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) +
        C (hahnElimE q C_rec C_k k n) * hahnShift q ω (hahnElimDTilde q ω B B_k k (n - 1)) = 0 := by
    have h3d_n := hahnElim_eq_three_d hq ω hP hrec1 hk (show 2 ≤ n by omega) hrec2
    dsimp only at h3d_n
    rw [hFn, map_zero, zero_mul, hahnDeriv_second_eq q ω P hk (by omega),
      hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega)] at h3d_n
    have h0 : C (qInt q n) * (hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) *
        hahnDeriv q ω (Q (n - 1)) + C (hahnElimE q C_rec C_k k n) * Q (n - 1)) = 0 := by
      linear_combination h3d_n
    have h1 := (mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr hgn)
    have h3 : (C (hahnElimETilde q k (n - 1)) *
        hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k n) +
        C (hahnElimE q C_rec C_k k n) * hahnShift q ω (hahnElimDTilde q ω B B_k k (n - 1))) *
        hahnDeriv q ω (Q (n - 1)) = 0 := by
      linear_combination C (hahnElimETilde q k (n - 1)) * h1 +
        C (hahnElimE q C_rec C_k k n) * hrel_prev
    exact (mul_eq_zero.mp h3).resolve_right hDQ_ne
  have hD_solve : ∀ {a b : K} {p₁ p₂ : K[X]},
      a ≠ 0 → C a * p₁ + C b * p₂ = 0 → p₁ = -C (b / a) * p₂ := fun {a b p₁ p₂} ha hpq ↦ by
    rw [← one_mul p₁, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc,
      show C a * p₁ = -C b * p₂ by linear_combination hpq, div_eq_inv_mul, map_mul]; ring
  have hshD_n_eq := hD_solve hEt_nm1 hDn_rel
  have hshD_nm1_eq := hD_solve hEt_n hH0
  have hD_solve_unshift : ∀ {p₁ p₂ : K[X]} {c : K}, hahnShift q ω p₁ = -C c * hahnShift q ω p₂ →
      p₁ = -C c * p₂ := fun {p₁ p₂ c} h ↦
    hahnShift_injective hq0 ω (by
      rw [h, neg_mul, neg_mul, hahnShift_neg, hahnShift_mul, hahnShift_C])
  have hD_n_eq := hD_solve_unshift hshD_n_eq
  have hD_nm1_eq := hD_solve_unshift hshD_nm1_eq
  have hEn_ne : hahnElimE q C_rec C_k k n ≠ 0 := by
    intro h0
    have hD_zero : hahnElimD q ω B C_rec B_k C_k k n = 0 := by
      simp [hD_n_eq, h0]
    have hcoeff1 := congrArg (fun p : K[X] ↦ p.coeff 1) hD_zero
    rw [hahnElimD] at hcoeff1
    simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
      coeff_zero] at hcoeff1
    have hsub : hahnElimE q C_rec C_k k n -
        (q ^ k * C_k (n - 1) / qInt q (n - 1) - C_rec (n + k - 1) / qInt q (n + k - 1)) =
        qInt q k / qInt q (n - 1) * C_k (n - 1) := by
      rw [hahnElimE, qInt_succ]; ring
    rw [h0, hcoeff1, sub_zero] at hsub
    exact mul_ne_zero (div_ne_zero (hq k hk) hgnm1) (hCk (n - 1) (by omega)) hsub.symm
  have hEnm1_ne : hahnElimE q C_rec C_k k (n - 1) ≠ 0 := by
    intro h0
    have hD_zero : hahnElimD q ω B C_rec B_k C_k k (n - 1) = 0 := by
      simp [hD_nm1_eq, h0]
    have hcoeff1 := congrArg (fun p : K[X] ↦ p.coeff 1) hD_zero
    rw [hahnElimD] at hcoeff1
    simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
      coeff_zero] at hcoeff1
    have hsub : hahnElimE q C_rec C_k k (n - 1) -
        (q ^ k * C_k (n - 1 - 1) / qInt q (n - 1 - 1) -
          C_rec (n - 1 + k - 1) / qInt q (n - 1 + k - 1)) =
        qInt q k / qInt q (n - 1 - 1) * C_k (n - 1 - 1) := by
      rw [hahnElimE, qInt_succ]; ring
    rw [h0, hcoeff1, sub_zero] at hsub
    exact mul_ne_zero (div_ne_zero (hq k hk) (hq (n - 1 - 1) (by omega)))
      (hCk (n - 1 - 1) (by omega)) hsub.symm
  let ρ := (hahnElimE q C_rec C_k k n * hahnElimETilde q k n) /
    (hahnElimE q C_rec C_k k (n - 1) * hahnElimETilde q k (n - 1))
  have hρ_ne : ρ ≠ 0 := div_ne_zero (mul_ne_zero hEn_ne hEt_n) (mul_ne_zero hEnm1_ne hEt_nm1)
  have hf_eq : hahnElimPolyF q ω B C_rec B_k C_k k n =
      C ρ * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1) := by
    have hC2 : hahnElimE q C_rec C_k k n / hahnElimETilde q k (n - 1) =
        ρ * (hahnElimE q C_rec C_k k (n - 1) / hahnElimETilde q k n) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1, hEt_n]
    rw [hahnElimPolyF, hahnElimPolyF, show n - 1 + 1 = n by omega, hFn, zero_mul, mul_zero,
      map_zero, add_zero, add_zero, hshD_n_eq, hshD_nm1_eq, hC2]
    simp only [map_mul]; ring
  let g0_n := C (hahnElimETilde q k n) * hahnElimD q ω B C_rec B_k C_k k n -
    C (hahnElimE q C_rec C_k k n) * hahnShift q ω (hahnElimDTilde q ω B B_k k n)
  let g0_nm1 := C (hahnElimETilde q k (n - 1)) *
      hahnShift q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1)) -
    C (hahnElimE q C_rec C_k k (n - 1)) * hahnElimDTilde q ω B B_k k (n - 1)
  let c_n : K := qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)
  let cp_nm1 : K := qInt q k / qInt q (n + 1) * hahnElimE q C_rec C_k k (n - 1)
  have h6_unshifted : hahnElimPolyF q ω B C_rec B_k C_k k n *
        (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) n) +
      g0_n * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
      C c_n * monicHahnDerivSeq q ω P (k - 1) n = 0 := by
    have h6 := hahnElim_eq_six hq ω hP hrec1 hk (show 2 ≤ n by omega) hrec2
    have hsh := mul_hahnDeriv_eq q ω (monicHahnDerivSeq q ω P (k - 1) n)
    rw [hahnElimPolyG] at h6
    change _ + (g0_n - C c_n * (C (q - 1) * X + C ω)) * _ + C c_n * _ = 0 at h6
    linear_combination h6 + C c_n * hsh
  have h7_unshifted : hahnElimPolyF q ω B C_rec B_k C_k k (n - 1) *
        (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) n) +
      g0_nm1 * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
      C cp_nm1 * monicHahnDerivSeq q ω P (k - 1) n = 0 := by
    have h7 := hahnElim_eq_seven hq ω hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    dsimp only at h7
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h7
    have hsh := mul_hahnDeriv_eq q ω (monicHahnDerivSeq q ω P (k - 1) n)
    have hshD := mul_hahnDeriv_eq q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1))
    have hshDT := mul_hahnDeriv_eq q ω (hahnElimDTilde q ω B B_k k (n - 1))
    rw [hahnDeriv_hahnElimD] at hshD
    rw [hahnDeriv_hahnElimDTilde, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
      at hshDT
    have hET_id : hahnElimETilde q k (n - 1) =
        qInt q k / qInt q (n + 1) - qInt q k / (qInt q n * qInt q (n + 1)) := by
      rw [hahnElimETilde, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
      have hs1 : qInt q n - 1 = q * qInt q (n - 1) := qInt_sub_one q (by omega)
      field_simp [hgn, hgn1]; linear_combination -qInt q k * hs1
    have hE_id : hahnElimE q C_rec C_k k (n - 1) =
        qInt q k / qInt q (n - 1 - 1) * C_k (n - 1 - 1) +
          (q ^ k * C_k (n - 1 - 1) / qInt q (n - 1 - 1) -
            C_rec (n - 1 + k - 1) / qInt q (n - 1 + k - 1)) := by
      rw [hahnElimE, qInt_succ]; ring
    rw [hahnElimPolyG] at h7
    have hc_z := congrArg C (show hahnElimETilde q k (n - 1) *
        (q ^ k * C_k (n - 1 - 1) / qInt q (n - 1 - 1) -
          C_rec (n - 1 + k - 1) / qInt q (n - 1 + k - 1)) +
        hahnElimE q C_rec C_k k (n - 1) * (qInt q k / (qInt q n * qInt q (n + 1))) -
        cp_nm1 + qInt q k / qInt q (n - 1 - 1) * hahnElimETilde q k (n - 1) *
          C_k (n - 1 - 1) = 0 by
      dsimp only [cp_nm1]
      linear_combination -hahnElimETilde q k (n - 1) * hE_id +
        hahnElimE q C_rec C_k k (n - 1) * hET_id)
    have hdiff_g : g0_nm1 -
        (C (hahnElimETilde q k (n - 1)) * hahnElimD q ω B C_rec B_k C_k k (n - 1) -
          C (hahnElimE q C_rec C_k k (n - 1)) *
            hahnShift q ω (hahnElimDTilde q ω B B_k k (n - 1)) -
          C (qInt q k / qInt q (n - 1 - 1) * hahnElimETilde q k (n - 1) *
            C_k (n - 1 - 1)) * (C (q - 1) * X + C ω)) -
        C cp_nm1 * (C (q - 1) * X + C ω) = 0 := by
      dsimp only [g0_nm1]
      simp only [map_add, map_sub, map_mul, map_zero] at hshD hshDT hc_z ⊢
      linear_combination
        -C (hahnElimETilde q k (n - 1)) * hshD -
        C (hahnElimE q C_rec C_k k (n - 1)) * hshDT +
        ((C q - C 1) * X + C ω) * hc_z
    linear_combination h7 + C cp_nm1 * hsh +
      hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) * hdiff_g
  have hrel_y : (g0_n - C ρ * g0_nm1) *
      hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
      C (c_n - ρ * cp_nm1) * monicHahnDerivSeq q ω P (k - 1) n = 0 := by
    have h67 : (hahnElimPolyF q ω B C_rec B_k C_k k n -
          C ρ * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1)) *
        (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) n) +
        (g0_n - C ρ * g0_nm1) * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
        C (c_n - ρ * cp_nm1) * monicHahnDerivSeq q ω P (k - 1) n = 0 := by
      simp only [map_sub, map_mul]
      linear_combination h6_unshifted - C ρ * h7_unshifted
    rwa [hf_eq, sub_self, zero_mul, zero_add] at h67
  have h4_prev := hahnElim_eq_four hq ω hP hrec1 hk (show 1 ≤ n - 1 by omega) hrec2
  dsimp only at h4_prev
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, hFn, map_zero,
    zero_mul] at h4_prev
  have hDT_deg1 : (hahnElimDTilde q ω B B_k k (n - 1)).coeff 1 =
      qInt q k / (qInt q n * qInt q (n + 1)) := by
    rw [hahnElimDTilde]
    simp [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
  have hDT_lead : hahnElimDTilde q ω B B_k k (n - 1) =
      C (qInt q k / (qInt q n * qInt q (n + 1))) * X +
        C ((hahnElimDTilde q ω B B_k k (n - 1)).coeff 0) := by
    ext j
    rcases j with _ | _ | j
    · simp [hahnElimDTilde]
    · simp [hDT_deg1]
    · have hle := natDegree_hahnElimDTilde_le q ω B B_k k (n - 1)
      have hlt : (hahnElimDTilde q ω B B_k k (n - 1)).natDegree < j + 1 + 1 :=
        hle.trans_lt (by omega)
      simp only [coeff_add, coeff_C_mul_X, coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, add_zero]
      exact coeff_eq_zero_of_natDegree_lt hlt
  set a_n : K := -(hahnElimDTilde q ω B B_k k (n - 1)).coeff 0 /
    (qInt q k / (qInt q n * qInt q (n + 1)))
  have hdk_ne : qInt q k / (qInt q n * qInt q (n + 1)) ≠ 0 :=
    div_ne_zero (hq k hk) (mul_ne_zero hgn hgn1)
  have hDT_fac : hahnElimDTilde q ω B B_k k (n - 1) =
      C (qInt q k / (qInt q n * qInt q (n + 1))) * (X - C a_n) := by
    rw [hDT_lead, mul_sub, ← map_mul, sub_eq_add_neg, ← map_neg]
    congr 2
    simp only [a_n]
    have hqk := hq k hk
    field_simp [hdk_ne, hqk, hgn, hgn1]
  have hy_fac : monicHahnDerivSeq q ω P (k - 1) n = (X - C a_n) * Q (n - 1) := by
    rw [hDT_fac, hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega)] at h4_prev
    have hcoeff : qInt q k / (qInt q n * qInt q (n + 1)) * qInt q n =
        qInt q k / qInt q (n + 1) := by field_simp [hgn, hgn1]
    have h4' : C (qInt q k / qInt q (n + 1)) * ((X - C a_n) * Q (n - 1) -
        monicHahnDerivSeq q ω P (k - 1) n) = 0 := by
      have hc := congrArg C hcoeff
      rw [map_mul] at hc
      rw [mul_sub]
      linear_combination h4_prev - hc * ((X - C a_n) * Q (n - 1))
    have h0 := (mul_eq_zero.mp h4').resolve_left (C_ne_zero.mpr (div_ne_zero (hq k hk) hgn1))
    exact (sub_eq_zero.mp h0).symm
  have hlin_0 : C (qInt q n) * (g0_n - C ρ * g0_nm1) +
      C (c_n - ρ * cp_nm1) * (X - C a_n) = 0 := by
    rw [hahnDeriv_monicHahnDerivSeq_step q ω P hk (by omega), hy_fac] at hrel_y
    have hQne : Q (n - 1) ≠ 0 := (monic_monicHahnDerivSeq hq ω hP k (n - 1)).1.ne_zero
    have hfac : (C (qInt q n) * (g0_n - C ρ * g0_nm1) +
        C (c_n - ρ * cp_nm1) * (X - C a_n)) * Q (n - 1) = 0 := by
      linear_combination hrel_y
    exact (mul_eq_zero.mp hfac).resolve_right hQne
  have hg0_coeff1 : (g0_n - C ρ * g0_nm1).coeff 1 = 0 := by
    have hD_c1 : ∀ m, (hahnElimD q ω B C_rec B_k C_k k m).coeff 1 =
        q ^ k * C_k (m - 1) / qInt q (m - 1) - C_rec (m + k - 1) / qInt q (m + k - 1) := by
      intro m
      rw [hahnElimD]; simp
    have hDT_c1 : ∀ m, (hahnElimDTilde q ω B B_k k m).coeff 1 =
        qInt q k / (qInt q (m + 1) * qInt q (m + 2)) := by
      intro m
      rw [hahnElimDTilde]; simp
    have hsh_c1 : ∀ p : K[X], p.natDegree ≤ 1 → (hahnShift q ω p).coeff 1 = q * p.coeff 1 := by
      intro p hp
      have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) := by
        ext j; rcases j with _ | _ | j
        · simp
        · simp
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j + 2)]
      conv_lhs => rw [hp_eq]
      rw [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X, hahnShift_C]
      simp [coeff_C_mul, coeff_C]; ring
    have hg_n_c1 : g0_n.coeff 1 = hahnElimETilde q k n *
        (-hahnElimE q C_rec C_k k n / hahnElimETilde q k (n - 1) *
          (qInt q k / (qInt q n * qInt q (n + 1)))) -
        hahnElimE q C_rec C_k k n * (q * (qInt q k / (qInt q (n + 1) * qInt q (n + 2)))) := by
      dsimp only [g0_n]
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, hsh_c1 _ (natDegree_hahnElimDTilde_le _ _ _ _ _ _),
        hDT_c1 n, hD_n_eq, neg_mul, coeff_neg, coeff_C_mul, hDT_c1 (n - 1),
        show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
      ring
    have hg_nm1_c1 : g0_nm1.coeff 1 = hahnElimETilde q k (n - 1) *
        (q * (-hahnElimE q C_rec C_k k (n - 1) / hahnElimETilde q k n *
          (qInt q k / (qInt q (n + 1) * qInt q (n + 2))))) -
        hahnElimE q C_rec C_k k (n - 1) * (qInt q k / (qInt q n * qInt q (n + 1))) := by
      dsimp only [g0_nm1]
      rw [coeff_sub, coeff_C_mul, coeff_C_mul,
        hsh_c1 _ (natDegree_hahnElimD_le _ _ _ _ _ _ _ _),
        hDT_c1 (n - 1), show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
        hD_nm1_eq, neg_mul, coeff_neg, coeff_C_mul, hDT_c1 n]
      ring
    rw [coeff_sub, coeff_C_mul, hg_n_c1, hg_nm1_c1]
    simp only [ρ]
    field_simp [hEnm1_ne, hEt_nm1, hEt_n, hgn, hgn1, hq (n + 2) (by omega)]
    ring
  have hc_eq : c_n - ρ * cp_nm1 = 0 := by
    have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) hlin_0
    simp only [coeff_add, coeff_C_mul, hg0_coeff1, mul_zero, zero_add, coeff_sub, coeff_X_one,
      coeff_C, one_ne_zero, ↓reduceIte, sub_zero, mul_one, coeff_zero] at h1
    exact h1
  have hg0_eq : g0_n = C ρ * g0_nm1 := by
    rw [hc_eq, map_zero, zero_mul, add_zero] at hlin_0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin_0).resolve_left (C_ne_zero.mpr hgn))
  refine ⟨hEnm1_ne, ρ, hρ_ne, hf_eq, ?_⟩
  have hgn_unsh : hahnElimPolyG q ω B C_rec B_k C_k k n =
      g0_n - C c_n * (C (q - 1) * X + C ω) := by
    rw [hahnElimPolyG]
  have hgnm1_unsh : hahnElimPolyG q ω B C_rec B_k C_k k (n - 1) =
      g0_nm1 - C cp_nm1 * (C (q - 1) * X + C ω) := by
    have hshD := mul_hahnDeriv_eq q ω (hahnElimD q ω B C_rec B_k C_k k (n - 1))
    have hshDT := mul_hahnDeriv_eq q ω (hahnElimDTilde q ω B B_k k (n - 1))
    rw [hahnDeriv_hahnElimD] at hshD
    rw [hahnDeriv_hahnElimDTilde, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
      at hshDT
    have hET_id : hahnElimETilde q k (n - 1) =
        qInt q k / qInt q (n + 1) - qInt q k / (qInt q n * qInt q (n + 1)) := by
      rw [hahnElimETilde, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
      have hs1 : qInt q n - 1 = q * qInt q (n - 1) := qInt_sub_one q (by omega)
      field_simp [hgn, hgn1]; linear_combination -qInt q k * hs1
    have hE_id : hahnElimE q C_rec C_k k (n - 1) =
        qInt q k / qInt q (n - 1 - 1) * C_k (n - 1 - 1) +
          (q ^ k * C_k (n - 1 - 1) / qInt q (n - 1 - 1) -
            C_rec (n - 1 + k - 1) / qInt q (n - 1 + k - 1)) := by
      rw [hahnElimE, qInt_succ]; ring
    have hc_zero_C := congrArg C (show hahnElimETilde q k (n - 1) *
        (q ^ k * C_k (n - 1 - 1) / qInt q (n - 1 - 1) -
          C_rec (n - 1 + k - 1) / qInt q (n - 1 + k - 1)) +
        hahnElimE q C_rec C_k k (n - 1) * (qInt q k / (qInt q n * qInt q (n + 1))) -
        cp_nm1 + qInt q k / qInt q (n - 1 - 1) * hahnElimETilde q k (n - 1) *
          C_k (n - 1 - 1) = 0 by
      dsimp only [cp_nm1]
      linear_combination -hahnElimETilde q k (n - 1) * hE_id +
        hahnElimE q C_rec C_k k (n - 1) * hET_id)
    rw [hahnElimPolyG]
    dsimp only [g0_nm1]
    simp only [map_add, map_sub, map_mul, map_zero] at hshD hshDT hc_zero_C ⊢
    linear_combination
      C (hahnElimETilde q k (n - 1)) * hshD +
      C (hahnElimE q C_rec C_k k (n - 1)) * hshDT -
      ((C q - C 1) * X + C ω) * hc_zero_C
  rw [hgn_unsh, hgnm1_unsh, hg0_eq]
  have hc_C : C c_n = C ρ * C cp_nm1 := by rw [← map_mul, sub_eq_zero.mp hc_eq]
  rw [hc_C]; ring

private lemma hahnElimPoly_proportional_step {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    hahnElimE q C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        hahnElimPolyF q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyF q ω B C_rec B_k C_k k (n - 1) ∧
        hahnElimPolyG q ω B C_rec B_k C_k k n =
          C ρ * hahnElimPolyG q ω B C_rec B_k C_k k (n - 1) := by
  classical
  by_cases hFn : hahnElimF q C_rec C_k k n ≠ 0
  · exact hahnElimPoly_proportional_of_elimF_ne_zero hq0 hq ω hP hrec1 hk hn hrec2 hCk hFn
  · push Not at hFn
    exact hahnElimPoly_proportional_of_elimF_eq_zero hq0 hq ω hP hrec1 hk hn hrec2 hCk hFn

theorem hahnElimPoly_proportional_forall {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∀ n, 3 ≤ n → ∃ ρ : K, ρ ≠ 0 ∧
      hahnElimPolyF q ω B C_rec B_k C_k k n = C ρ * hahnElimPolyF q ω B C_rec B_k C_k k 3 ∧
      hahnElimPolyG q ω B C_rec B_k C_k k n = C ρ * hahnElimPolyG q ω B C_rec B_k C_k k 3 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | succ m hm ih =>
    rcases ih with ⟨ρ₁, hρ₁, hf₁, hg₁⟩
    obtain ⟨_, ρ₂, hρ₂, hf₂, hg₂⟩ := hahnElimPoly_proportional_step hq0 hq ω hP hrec1 hk
      (show 4 ≤ m + 1 by omega) hrec2 hCk
    rw [Nat.add_sub_cancel] at hf₂ hg₂
    exact ⟨ρ₂ * ρ₁, mul_ne_zero hρ₂ hρ₁, by rw [hf₂, hf₁, ← mul_assoc, ← map_mul],
      by rw [hg₂, hg₁, ← mul_assoc, ← map_mul]⟩

theorem hahnElimPoly_leading_identities {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) (B C_rec B_k C_k : ℕ → K)
    {k n : ℕ} (hn : 2 ≤ n) :
    let a2 := (hahnElimPolyF q ω B C_rec B_k C_k k n).coeff 2
    let b1 := (hahnElimPolyG q ω B C_rec B_k C_k k n).coeff 1
    let dt1 := qInt q k / (qInt q (n + 1) * qInt q (n + 2))
    q * b1 + q * qInt q (n - 1) * a2 =
      -q ^ (n + 2) * qInt q k * dt1 * (C_k (n - 1) / qInt q (n - 1)) ∧
    q * b1 + q * qInt q (2 * n - 1) * a2 =
      -q ^ (n + 2) * qInt q k / qInt q (n + 2) * hahnElimF q C_rec C_k k n := by
  have hgn := hq n (by omega)
  have hgnm1 := hq (n - 1) (by omega)
  have hgn1 := hq (n + 1) (by omega)
  have hgn2 := hq (n + 2) (by omega)
  have hgnk1 := hq (n + k - 1) (by omega)
  set U := C_k (n - 1) / qInt q (n - 1)
  set V := C_rec (n + k - 1) / qInt q (n + k - 1)
  set dt1 := qInt q k / (qInt q (n + 1) * qInt q (n + 2))
  have ha2 : (hahnElimPolyF q ω B C_rec B_k C_k k n).coeff 2 =
      -q ^ 2 * dt1 * (q ^ k * U - V) := by
    have hmul2 : ∀ a b c d : K, ((C a * X + C b) * (C c * X + C d)).coeff 2 = a * c :=
      fun a b c d ↦ by
        rw [show (C a * X + C b) * (C c * X + C d) = C (a * c) * X ^ 2 + C (a * d + b * c) * X +
          C (b * d) by simp only [map_add, map_mul]; ring, coeff_add, coeff_add, coeff_C_mul,
          coeff_X_pow_self, coeff_C_mul, coeff_X, coeff_C]; simp
    have hsh_eq : ∀ a b : K, hahnShift q ω (C a * X + C b) = C (q * a) * X + C (ω * a + b) :=
      fun a b ↦ by
        rw [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_C, hahnShift_X]
        simp only [map_add, map_mul]; ring
    rw [hahnElimPolyF, hahnElimD, hahnElimDTilde, hsh_eq, hsh_eq, coeff_add, coeff_neg,
      hmul2, coeff_C]
    simp only [dt1, U, V, OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]; ring
  have hb1 : (hahnElimPolyG q ω B C_rec B_k C_k k n).coeff 1 =
      q * dt1 * ((qInt q n - qInt q (k + 1)) * U - q * qInt q (n - 1) * V) := by
    have hsh_eq : ∀ a b : K, hahnShift q ω (C a * X + C b) = C (q * a) * X + C (ω * a + b) :=
      fun a b ↦ by
        rw [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_C, hahnShift_X]
        simp only [map_add, map_mul]; ring
    rw [hahnElimPolyG, hahnElimD, hahnElimDTilde, hsh_eq, hahnElimETilde, hahnElimE]
    simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte,
      mul_one, add_zero]
    have hqkm1 : (q - 1) * qInt q k = q ^ k - 1 := mul_sub_one_qInt q k
    have hqn_sub : qInt q n - 1 = q * qInt q (n - 1) := qInt_sub_one q (by omega)
    dsimp only [dt1, U, V]
    field_simp [hgnm1, hgn1, hgn2, hgnk1]
    linear_combination -qInt q k * qInt q (n + k - 1) * C_k (n - 1) * qInt q n * hqkm1 -
      qInt q (n - 1) * qInt q k * C_rec (n + k - 1) * hqn_sub
  have hqnk : qInt q (n + k) = qInt q n + q ^ n * qInt q k := qInt_add q n k
  have hqknm1 : q * qInt q (n - 1) * q ^ k = qInt q (n + k) - qInt q (k + 1) := by
    have h1 : qInt q (n + k) = qInt q (k + 1) + q ^ (k + 1) * qInt q (n - 1) := by
      rw [show n + k = (k + 1) + (n - 1) by omega, qInt_add]
    rw [h1, pow_succ']; ring
  have hq2nm1 : qInt q (2 * n - 1) = qInt q (n - 1) + q ^ (n - 1) * qInt q n := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, qInt_add]
  have hqkn2 : qInt q (n + k) = qInt q k + q ^ k * qInt q n := by
    rw [add_comm n k]; exact qInt_add q k n
  dsimp only
  rw [ha2, hb1]
  constructor
  · dsimp only [dt1, U, V]
    field_simp [hgnm1, hgn1, hgn2, hgnk1]
    linear_combination -q ^ 2 * qInt q k * C_k (n - 1) * qInt q (n + k - 1) * (hqknm1 + hqnk)
  · have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
    have hqn2 : q ^ (n + 2) = q ^ 3 * q ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hq2nm1, hahnElimF, hqn2]
    rw [hqn] at hqnk
    dsimp only [dt1, U, V]
    field_simp [hgnm1, hgn1, hgn2, hgnk1]
    linear_combination qInt q k * C_k (n - 1) * qInt q (n + k - 1) *
      (-hqknm1 - hqnk + q * q ^ (n - 1) * hqkn2)

/-- Unconditional nonvanishing of `hahnElimF q C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem hahnElimF_ne_zero_of_threeTerm {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    hahnElimF q C_rec C_k k n ≠ 0 := by
  intro hFn0
  have hprop := hahnElimPoly_proportional_forall hq0 hq ω hP hrec1 hk hrec2 hCk
  obtain ⟨ρ1, hρ1, hf1, hg1⟩ := hprop n hn
  obtain ⟨ρ2, hρ2, hf2, hg2⟩ := hprop (2 * n) (by omega)
  let μ : K := ρ2 / ρ1
  have ha2_eq : (hahnElimPolyF q ω B C_rec B_k C_k k (2 * n)).coeff 2 =
      μ * (hahnElimPolyF q ω B C_rec B_k C_k k n).coeff 2 := by
    rw [hf2, hf1, coeff_C_mul, coeff_C_mul]; simp only [μ]; field_simp [hρ1]
  have hb1_eq : (hahnElimPolyG q ω B C_rec B_k C_k k (2 * n)).coeff 1 =
      μ * (hahnElimPolyG q ω B C_rec B_k C_k k n).coeff 1 := by
    rw [hg2, hg1, coeff_C_mul, coeff_C_mul]; simp only [μ]; field_simp [hρ1]
  have hlead_n := (hahnElimPoly_leading_identities hq0 hq ω B C_rec B_k C_k
    (k := k) (show 2 ≤ n by omega)).2
  have hlead_2n := (hahnElimPoly_leading_identities hq0 hq ω B C_rec B_k C_k
    (k := k) (show 2 ≤ 2 * n by omega)).1
  rw [hFn0, mul_zero] at hlead_n
  have hzero : q * (hahnElimPolyG q ω B C_rec B_k C_k k (2 * n)).coeff 1 +
      q * qInt q (2 * n - 1) * (hahnElimPolyF q ω B C_rec B_k C_k k (2 * n)).coeff 2 = 0 := by
    rw [hb1_eq, ha2_eq]
    linear_combination μ * hlead_n
  rw [hzero] at hlead_2n
  have hdt_ne : qInt q k / (qInt q (2 * n + 1) * qInt q (2 * n + 2)) ≠ 0 :=
    div_ne_zero (hq k hk) (mul_ne_zero (hq (2 * n + 1) (by omega)) (hq (2 * n + 2) (by omega)))
  have hrhs_ne : -q ^ (2 * n + 2) * qInt q k *
      (qInt q k / (qInt q (2 * n + 1) * qInt q (2 * n + 2))) *
      (C_k (2 * n - 1) / qInt q (2 * n - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (hq k hk))
      hdt_ne) (div_ne_zero (hCk (2 * n - 1) (by omega)) (hq (2 * n - 1) (by omega)))
  exact hrhs_ne hlead_2n.symm

/-- Unconditional nonvanishing of `hahnElimE q C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem hahnElimE_ne_zero_of_threeTerm {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    hahnElimE q C_rec C_k k n ≠ 0 := by
  have h := (hahnElimPoly_proportional_step hq0 hq ω hP hrec1 hk (show 4 ≤ n + 1 by omega)
    hrec2 hCk).1
  rwa [Nat.add_sub_cancel] at h

/-- If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients `C_k m ≠ 0` (`m ≥ 1`) over any field `K` of
characteristic zero with `q ≠ 0` and `qInt q m ≠ 0` (`m ≥ 1`), then there exist fixed polynomials
`f, g : K[X]` of degrees at most `2` and `1` respectively, not simultaneously zero, and scalars
`lam : ℕ → K`, such that for every `n ≥ 3`, `lam n ≠ 0` and
`f * D_{q,ω}^2 P_n^{[k-1]} + g * D_{q,ω} P_n^{[k-1]} + C (lam n) * τ_{q,ω}(P_n^{[k-1]}) = 0`. -/
theorem hahnElim_exists_secondOrder_eq_of_threeTerm {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicHahnDerivSeq q ω P k m =
        monicHahnDerivSeq q ω P k (m + 1) + C (B_k m) * monicHahnDerivSeq q ω P k m +
          C (C_k m) * monicHahnDerivSeq q ω P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∃ (f g : K[X]) (lam : ℕ → K),
      f.natDegree ≤ 2 ∧
      g.natDegree ≤ 1 ∧
      (f ≠ 0 ∨ g ≠ 0) ∧
      ∀ n, 3 ≤ n →
        lam n ≠ 0 ∧
        f * (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) n) +
          g * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
          C (lam n) * hahnShift q ω (monicHahnDerivSeq q ω P (k - 1) n) = 0 := by
  classical
  have hprop := hahnElimPoly_proportional_forall hq0 hq ω hP hrec1 hk hrec2 hCk
  let f := hahnElimPolyF q ω B C_rec B_k C_k k 3
  let g := hahnElimPolyG q ω B C_rec B_k C_k k 3
  let ρ : ℕ → K := fun n ↦ if h : 3 ≤ n then (hprop n h).choose else 1
  let lam : ℕ → K := fun n ↦
    (qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)) / ρ n
  have hfg_ne : f ≠ 0 ∨ g ≠ 0 := or_iff_not_and_not.mpr (by
    simpa only [not_not] using hahnElimPoly_not_both_zero hq0 hq ω hP hrec1 hk
      (show 2 ≤ 3 by omega) hrec2 hCk)
  refine ⟨f, g, lam, natDegree_hahnElimPolyF_le hq0 _ _ _ _ _ _ _,
    natDegree_hahnElimPolyG_le hq0 _ _ _ _ _ _ _, hfg_ne, fun n hn ↦ ?_⟩
  have hspec := (hprop n hn).choose_spec
  have hρ_eq : ρ n = (hprop n hn).choose := dite_eq_left hn
  have hρ_ne : ρ n ≠ 0 := hρ_eq ▸ hspec.1
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (hq k hk) (hq (n - 1) (by omega)))
    (hahnElimETilde_ne_zero hq0 hq hk (by omega))) (hCk (n - 1) (by omega))) hρ_ne, ?_⟩
  have h6 := hahnElim_eq_six hq ω hP hrec1 hk (show 2 ≤ n by omega) hrec2
  dsimp only at h6
  have hfn : hahnElimPolyF q ω B C_rec B_k C_k k n = C (ρ n) * f := hρ_eq ▸ hspec.2.1
  have hgn : hahnElimPolyG q ω B C_rec B_k C_k k n = C (ρ n) * g := hρ_eq ▸ hspec.2.2
  rw [hfn, hgn] at h6
  have hClam : C (ρ n) * C (lam n) =
      C (qInt q k / qInt q (n - 1) * hahnElimETilde q k n * C_k (n - 1)) := by
    rw [← map_mul]; congr 1; simp only [lam]; exact mul_div_cancel₀ _ hρ_ne
  exact (mul_eq_zero.mp (by
    linear_combination h6 + hClam * hahnShift q ω (monicHahnDerivSeq q ω P (k - 1) n) :
    C (ρ n) * (f * (hahnDeriv q ω)^[2] (monicHahnDerivSeq q ω P (k - 1) n) +
      g * hahnDeriv q ω (monicHahnDerivSeq q ω P (k - 1) n) +
      C (lam n) * hahnShift q ω (monicHahnDerivSeq q ω P (k - 1) n)) = 0)).resolve_left
    (by simp [hρ_ne])

end HahnCoprimenessAndProportionality

end Papers.arxiv_2202_02637
