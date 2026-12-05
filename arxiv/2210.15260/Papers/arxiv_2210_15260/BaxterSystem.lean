module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Baxter Polynomial Recurrence System

This module develops the general algebraic theory of Baxter's polynomial recurrence system over
arbitrary commutative rings and fields under standard Lean axioms.

We introduce `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence`, prove monicity, exact degrees,
constant terms, reflected recurrences, elimination of the partner sequence `Q`, the induced
three-term Laurent-biorthogonal recurrence for `P`, and the converse partner construction
`Papers.arxiv_2210_15260.baxterPartnerFromRecurrence` from a three-term recurrence.

## Main declarations

* Baxter system and structural theorems: `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence`,
  `monic_left`, `monic_right`, `degree_left`, `degree_right`, `natDegree_left`,
  `natDegree_right`, `eval_zero_succ_left`, `eval_zero_succ_right`, `reflect_succ_left`,
  `reflect_succ_right`, `eval_succ_left`, `eval_succ_right`.
* Partner elimination and three-term recurrence:
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.reflect_right_eq_of_ne_zero`,
  `right_eq_of_ne_zero`, `invert_toLaurent_right_eq_of_ne_zero`, `eval_inv_right_eq_of_ne_zero`,
  `three_term_recurrence_succ`, `three_term_recurrence`.
* Converse partner construction: `Papers.arxiv_2210_15260.baxterPartnerFromRecurrence`,
  `Papers.arxiv_2210_15260.satisfiesBaxterRecurrence_of_three_term_recurrence`.

## Source correspondence

* `main.tex` (`arXiv:2210.15260v1`, Subsection `\label{ssec:Baxter}`,
  under standard Lean axioms):
  * `\label{rec sys 1}`, `\label{rec sys 3}`:
    `SatisfiesBaxterRecurrence`, `satisfiesBaxterRecurrence_def`, `satisfiesBaxterRecurrence_iff`,
    `SatisfiesBaxterRecurrence.eval_succ_left`, `SatisfiesBaxterRecurrence.eval_succ_right`,
    `SatisfiesBaxterRecurrence.toLaurent_succ_left`,
    `SatisfiesBaxterRecurrence.toLaurent_succ_right`.
  * `\label{poly Q}`: `SatisfiesBaxterRecurrence.reflect_right_eq_of_ne_zero`,
    `SatisfiesBaxterRecurrence.right_eq_of_ne_zero`,
    `SatisfiesBaxterRecurrence.invert_toLaurent_right_eq_of_ne_zero`,
    `SatisfiesBaxterRecurrence.eval_inv_right_eq_of_ne_zero`.
  * `\label{rel rec Pastro 2}`: `SatisfiesBaxterRecurrence.three_term_recurrence_succ`,
    `SatisfiesBaxterRecurrence.three_term_recurrence`.
  * `\label{rec coeff alpha}`, `\label{rec coeff beta}`: `baxterPartnerFromRecurrence`,
    `satisfiesBaxterRecurrence_of_three_term_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

open Polynomial

/-! ### 1. Degree-Bounded Polynomial Reflection Bridges -/

section ReflectSemiring

variable {R : Type*} [Semiring R]

@[simp]
private theorem reflect_zero_left (p : R[X]) : p.reflect 0 = p := by
  ext k; rw [coeff_reflect]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [revAt_eq_self_of_lt hk]

private theorem coeff_reflect_of_degree_le {n : ℕ} {p : R[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    (k : ℕ) : (p.reflect n).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  rw [coeff_reflect]
  split_ifs with hk
  · rw [revAt_le hk]
  · have hnk : n < k := Nat.lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hnk]
    exact coeff_eq_zero_of_degree_lt (hp.trans_lt (Nat.cast_lt.mpr hnk))

private theorem degree_reflect_le_of_degree_le {n : ℕ} {p : R[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (p.reflect n).degree ≤ (n : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_reflect_of_degree_le hp k, ite_eq_right (not_le_of_gt (Nat.cast_lt.mp hk))]

private theorem reflect_eq_sum_of_degree_le {n : ℕ} {p : R[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    p.reflect n = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ (n - k) := by
  ext m
  rw [coeff_reflect_of_degree_le hp m, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · rw [Finset.sum_eq_single (n - m)]
    · rw [ite_eq_left (by omega)]
    · intro k hk _; rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · exact (Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]).symm

private theorem reflect_succ_X_mul_of_degree_le {n : ℕ} {p : R[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (X * p).reflect (n + 1) = p.reflect n := by
  ext k
  rw [coeff_reflect, coeff_reflect_of_degree_le hp k]
  split_ifs with hk
  · rw [revAt_le (Nat.le_succ_of_le hk), show n + 1 - k = (n - k) + 1 by omega, coeff_X_mul]
  · have hlt : n < k := Nat.lt_of_not_ge hk
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [revAt_eq_self_of_lt hgt, coeff_X_mul]
      exact coeff_eq_zero_of_degree_lt (hp.trans_lt (Nat.cast_lt.mpr (by omega)))

private theorem reflect_succ_reflect_of_degree_le {n : ℕ} {p : R[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (p.reflect n).reflect (n + 1) = X * p := by
  rw [← reflect_succ_X_mul_of_degree_le hp, reflect_reflect]

end ReflectSemiring

section ReflectLaurent

variable {R : Type*} [CommSemiring R]

private theorem toLaurent_reflect_of_degree_le {n : ℕ} {p : R[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (p.reflect n).toLaurent = LaurentPolynomial.T n * LaurentPolynomial.invert p.toLaurent := by
  have hp_sum : p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ k := by
    simp_rw [C_mul_X_pow_eq_monomial]
    refine as_sum_range' p (n + 1) ?_
    rcases eq_or_ne p 0 with rfl | _
    · simp
    · exact Nat.lt_succ_of_le (natDegree_le_of_degree_le hp)
  rw [reflect_eq_sum_of_degree_le hp, map_sum]
  conv_rhs => rw [hp_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc]
  congr 2; omega

end ReflectLaurent

section ReflectField

variable {K : Type*} [Field K]

private theorem eval_reflect_of_degree_le {n : ℕ} {p : K[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    {x : K} (hx : x ≠ 0) : (p.reflect n).eval x = x ^ n * p.eval x⁻¹ := by
  have h := p.eval₂_inv_reflect_mul_pow (RingHom.id K) (inv_ne_zero hx)
    (natDegree_le_of_degree_le hp)
  simp only [inv_inv, eval₂_id, inv_pow] at h
  rw [← inv_mul_cancel_right₀ (pow_ne_zero n hx) ((p.reflect n).eval x), h, mul_comm]

end ReflectField

/-! ### 2. Baxter's Polynomial Recurrence System -/

section BaxterCommRing

variable {R : Type*} [CommRing R]

private lemma degree_C_mul_le' (c : R) (p : R[X]) : (C c * p).degree ≤ p.degree :=
  (degree_mul_le _ _).trans (by simpa using add_le_add_left (degree_C_le (a := c)) p.degree)

/-- Two polynomial sequences `P Q : ℕ → R[X]` satisfy Baxter's recurrence with recurrence
coefficients `α β : ℕ → R` if `P 0 = 1`, `Q 0 = 1`, and for all `n : ℕ`,
`P (n + 1) = X * P n - C (α n) * (Q n).reflect n` and
`Q (n + 1) = X * Q n - C (β n) * (P n).reflect n`. -/
def SatisfiesBaxterRecurrence (P Q : ℕ → R[X]) (α β : ℕ → R) : Prop :=
  P 0 = 1 ∧ Q 0 = 1 ∧
    (∀ n, P (n + 1) = X * P n - C (α n) * (Q n).reflect n) ∧
    (∀ n, Q (n + 1) = X * Q n - C (β n) * (P n).reflect n)

/-- Unfolded definition of `SatisfiesBaxterRecurrence`. -/
theorem satisfiesBaxterRecurrence_def (P Q : ℕ → R[X]) (α β : ℕ → R) :
    SatisfiesBaxterRecurrence P Q α β =
      (P 0 = 1 ∧ Q 0 = 1 ∧
        (∀ n, P (n + 1) = X * P n - C (α n) * (Q n).reflect n) ∧
        (∀ n, Q (n + 1) = X * Q n - C (β n) * (P n).reflect n)) := rfl

/-- Characterization of `SatisfiesBaxterRecurrence` in terms of initial conditions and recurrence
steps. -/
@[simp, grind =]
theorem satisfiesBaxterRecurrence_iff {P Q : ℕ → R[X]} {α β : ℕ → R} :
    SatisfiesBaxterRecurrence P Q α β ↔
      P 0 = 1 ∧ Q 0 = 1 ∧
        (∀ n, P (n + 1) = X * P n - C (α n) * (Q n).reflect n) ∧
        (∀ n, Q (n + 1) = X * Q n - C (β n) * (P n).reflect n) := Iff.rfl

/-- Initial value `P 0 = 1` of the left sequence in a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.zero_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) : P 0 = 1 := hB.1

/-- Initial value `Q 0 = 1` of the right sequence in a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.zero_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) : Q 0 = 1 := hB.2.1

/-- Step equation `P (n + 1) = X * P n - C (α n) * (Q n).reflect n` of a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.succ_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    P (n + 1) = X * P n - C (α n) * (Q n).reflect n := hB.2.2.1 n

/-- Step equation `Q (n + 1) = X * Q n - C (β n) * (P n).reflect n` of a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.succ_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    Q (n + 1) = X * Q n - C (β n) * (P n).reflect n := hB.2.2.2 n

/-- Swapping `(P, α)` and `(Q, β)` preserves `SatisfiesBaxterRecurrence`. -/
theorem SatisfiesBaxterRecurrence.symm {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) : SatisfiesBaxterRecurrence Q P β α :=
  ⟨hB.zero_right, hB.zero_left, hB.succ_right, hB.succ_left⟩

/-- First-degree left polynomial `P 1 = X - C (α 0)` in a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.one_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) : P 1 = X - C (α 0) := by
  rw [hB.succ_left 0, hB.zero_left, hB.zero_right, mul_one, reflect_one, pow_zero, mul_one]

/-- First-degree right polynomial `Q 1 = X - C (β 0)` in a Baxter recurrence. -/
theorem SatisfiesBaxterRecurrence.one_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) : Q 1 = X - C (β 0) :=
  hB.symm.one_left

private lemma SatisfiesBaxterRecurrence.monic_and_natDegree_of_nontrivial [Nontrivial R]
    {P Q : ℕ → R[X]} {α β : ℕ → R} (hB : SatisfiesBaxterRecurrence P Q α β) :
    ∀ n, ((P n).Monic ∧ (P n).natDegree = n) ∧ ((Q n).Monic ∧ (Q n).natDegree = n)
  | 0 => by
    rw [hB.zero_left, hB.zero_right]
    exact ⟨⟨monic_one, natDegree_one⟩, ⟨monic_one, natDegree_one⟩⟩
  | n + 1 => by
    obtain ⟨⟨hPm, hPd⟩, ⟨hQm, hQd⟩⟩ := hB.monic_and_natDegree_of_nontrivial n
    have step : ∀ {A B : R[X]} (c : R), A.Monic → A.natDegree = n → B.natDegree = n →
        (X * A - C c * B.reflect n).Monic ∧ (X * A - C c * B.reflect n).natDegree = n + 1 := by
      intro A B c hAm hAd hBd
      have hXAm : (X * A).Monic := monic_X.mul hAm
      have hXAd : (X * A).natDegree = n + 1 := by
        rw [mul_comm, hAm.natDegree_mul monic_X, hAd, natDegree_X]
      have hBdeg : B.degree ≤ (n : WithBot ℕ) := degree_le_natDegree.trans (Nat.cast_le.mpr hBd.le)
      have hlt : (C c * B.reflect n).degree < (X * A).degree := by
        rw [degree_eq_natDegree (Monic.ne_zero hXAm), hXAd]
        exact ((degree_C_mul_le' c _).trans (degree_reflect_le_of_degree_le hBdeg)).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
      refine ⟨hXAm.sub_of_left hlt, natDegree_eq_of_degree_eq_some ?_⟩
      rw [degree_sub_eq_left_of_degree_lt hlt, degree_eq_natDegree (Monic.ne_zero hXAm), hXAd]
    rw [hB.succ_left n, hB.succ_right n]
    exact ⟨step (α n) hPm hPd hQd, step (β n) hQm hQd hPd⟩

/-- Every polynomial `P n` in a Baxter recurrence is monic. -/
theorem SatisfiesBaxterRecurrence.monic_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P n).Monic := by
  nontriviality R; exact (hB.monic_and_natDegree_of_nontrivial n).1.1

/-- Every polynomial `Q n` in a Baxter recurrence is monic. -/
theorem SatisfiesBaxterRecurrence.monic_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q n).Monic :=
  hB.symm.monic_left n

/-- Every polynomial `P n` in a Baxter recurrence has degree at most `n`. -/
theorem SatisfiesBaxterRecurrence.degree_le_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P n).degree ≤ (n : WithBot ℕ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (P n) 0, degree_zero]; exact bot_le
  · obtain ⟨hPm, hPd⟩ := (hB.monic_and_natDegree_of_nontrivial n).1
    rw [degree_eq_natDegree (Monic.ne_zero hPm), hPd]

/-- Every polynomial `Q n` in a Baxter recurrence has degree at most `n`. -/
theorem SatisfiesBaxterRecurrence.degree_le_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q n).degree ≤ (n : WithBot ℕ) :=
  hB.symm.degree_le_left n

/-- Over a nontrivial commutative ring, `P n` in a Baxter recurrence has exact degree `n`. -/
theorem SatisfiesBaxterRecurrence.degree_left [Nontrivial R] {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P n).degree = (n : WithBot ℕ) := by
  obtain ⟨hPm, hPd⟩ := (hB.monic_and_natDegree_of_nontrivial n).1
  rw [degree_eq_natDegree (Monic.ne_zero hPm), hPd]

/-- Over a nontrivial commutative ring, `Q n` in a Baxter recurrence has exact degree `n`. -/
theorem SatisfiesBaxterRecurrence.degree_right [Nontrivial R] {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q n).degree = (n : WithBot ℕ) :=
  hB.symm.degree_left n

/-- Over a nontrivial commutative ring, `P n` in a Baxter recurrence has `natDegree` `n`. -/
theorem SatisfiesBaxterRecurrence.natDegree_left [Nontrivial R] {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (hB.degree_left n)

/-- Over a nontrivial commutative ring, `Q n` in a Baxter recurrence has `natDegree` `n`. -/
theorem SatisfiesBaxterRecurrence.natDegree_right [Nontrivial R] {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q n).natDegree = n :=
  hB.symm.natDegree_left n

/-- The `n`-th coefficient of `P n` in a Baxter recurrence equals `1`. -/
theorem SatisfiesBaxterRecurrence.coeff_self_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P n).coeff n = 1 := by
  nontriviality R
  obtain ⟨hPm, hPd⟩ := (hB.monic_and_natDegree_of_nontrivial n).1
  have hlc : (P n).coeff (P n).natDegree = 1 := hPm; rwa [hPd] at hlc

/-- The `n`-th coefficient of `Q n` in a Baxter recurrence equals `1`. -/
theorem SatisfiesBaxterRecurrence.coeff_self_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q n).coeff n = 1 :=
  hB.symm.coeff_self_left n

/-- Evaluating `P (n + 1)` at `0` recovers `-α n`. -/
theorem SatisfiesBaxterRecurrence.eval_zero_succ_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (P (n + 1)).eval 0 = -α n := by
  rw [hB.succ_left n, eval_sub, eval_mul, eval_X, zero_mul, eval_mul, eval_C, zero_sub,
    ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, hB.coeff_self_right n, mul_one]

/-- Evaluating `Q (n + 1)` at `0` recovers `-β n`. -/
theorem SatisfiesBaxterRecurrence.eval_zero_succ_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) : (Q (n + 1)).eval 0 = -β n :=
  hB.symm.eval_zero_succ_left n

/-- Reflected recurrence for the left Baxter sequence:
`(P (n + 1)).reflect (n + 1) = (P n).reflect n - C (α n) * X * Q n`. -/
theorem SatisfiesBaxterRecurrence.reflect_succ_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    (P (n + 1)).reflect (n + 1) = (P n).reflect n - C (α n) * X * Q n := by
  rw [hB.succ_left n, reflect_sub, reflect_succ_X_mul_of_degree_le (hB.degree_le_left n),
    reflect_C_mul, reflect_succ_reflect_of_degree_le (hB.degree_le_right n), mul_assoc]

/-- Reflected recurrence for the right Baxter sequence:
`(Q (n + 1)).reflect (n + 1) = (Q n).reflect n - C (β n) * X * P n`. -/
theorem SatisfiesBaxterRecurrence.reflect_succ_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    (Q (n + 1)).reflect (n + 1) = (Q n).reflect n - C (β n) * X * P n :=
  hB.symm.reflect_succ_left n

/-- Laurent-polynomial form of the left Baxter recurrence step. -/
theorem SatisfiesBaxterRecurrence.toLaurent_succ_left {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    (P (n + 1)).toLaurent = LaurentPolynomial.T 1 * (P n).toLaurent -
      LaurentPolynomial.C (α n) * LaurentPolynomial.T n *
        LaurentPolynomial.invert (Q n).toLaurent := by
  rw [hB.succ_left n, map_sub, map_mul, toLaurent_X, toLaurent_C_mul_eq,
    toLaurent_reflect_of_degree_le (hB.degree_le_right n), mul_assoc]

/-- Laurent-polynomial form of the right Baxter recurrence step. -/
theorem SatisfiesBaxterRecurrence.toLaurent_succ_right {P Q : ℕ → R[X]} {α β : ℕ → R}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) :
    (Q (n + 1)).toLaurent = LaurentPolynomial.T 1 * (Q n).toLaurent -
      LaurentPolynomial.C (β n) * LaurentPolynomial.T n *
        LaurentPolynomial.invert (P n).toLaurent :=
  hB.symm.toLaurent_succ_left n

end BaxterCommRing

section BaxterField

variable {K : Type*} [Field K]

/-- Pointwise evaluation of the left Baxter recurrence step at any nonzero `x : K`. -/
theorem SatisfiesBaxterRecurrence.eval_succ_left {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) {x : K} (hx : x ≠ 0) :
    (P (n + 1)).eval x = x * (P n).eval x - α n * x ^ n * (Q n).eval x⁻¹ := by
  rw [hB.succ_left n, eval_sub, eval_mul, eval_X, eval_mul, eval_C,
    eval_reflect_of_degree_le (hB.degree_le_right n) hx, mul_assoc]

/-- Pointwise evaluation of the right Baxter recurrence step at any nonzero `x : K`. -/
theorem SatisfiesBaxterRecurrence.eval_succ_right {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (n : ℕ) {x : K} (hx : x ≠ 0) :
    (Q (n + 1)).eval x = x * (Q n).eval x - β n * x ^ n * (P n).eval x⁻¹ :=
  hB.symm.eval_succ_left n hx

/-! ### 3. Partner Elimination, Three-Term Recurrence, and Converse Construction -/

/-- When `α n ≠ 0`, the reflected partner `(Q n).reflect n` is uniquely determined by `P n` and
`P (n + 1)` via `C (α n)⁻¹ * (X * P n - P (n + 1))`. -/
theorem SatisfiesBaxterRecurrence.reflect_right_eq_of_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hα : α n ≠ 0) :
    (Q n).reflect n = C (α n)⁻¹ * (X * P n - P (n + 1)) := by
  have hsub : X * P n - P (n + 1) = C (α n) * (Q n).reflect n := by rw [hB.succ_left n]; ring
  rw [hsub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hα, C_1, one_mul]

/-- When `α n ≠ 0`, the partner polynomial `Q n` equals
`C (α n)⁻¹ * (X * P n - P (n + 1)).reflect n`. -/
theorem SatisfiesBaxterRecurrence.right_eq_of_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hα : α n ≠ 0) :
    Q n = C (α n)⁻¹ * (X * P n - P (n + 1)).reflect n := by
  simpa only [reflect_reflect, reflect_C_mul] using
    congrArg (reflect n) (hB.reflect_right_eq_of_ne_zero hα)

/-- Laurent-polynomial form of the partner elimination identity when `α n ≠ 0`. -/
theorem SatisfiesBaxterRecurrence.invert_toLaurent_right_eq_of_ne_zero {P Q : ℕ → K[X]}
    {α β : ℕ → K} (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hα : α n ≠ 0) :
    LaurentPolynomial.invert (Q n).toLaurent =
      LaurentPolynomial.C (α n)⁻¹ * LaurentPolynomial.T (-(n : ℤ)) *
        (LaurentPolynomial.T 1 * (P n).toLaurent - (P (n + 1)).toLaurent) := by
  have hL := congrArg toLaurent (hB.reflect_right_eq_of_ne_zero hα)
  rw [toLaurent_reflect_of_degree_le (hB.degree_le_right n), toLaurent_C_mul_eq, map_sub, map_mul,
    toLaurent_X] at hL
  calc
    LaurentPolynomial.invert (Q n).toLaurent
      = LaurentPolynomial.invert (Q n).toLaurent * LaurentPolynomial.T n *
          LaurentPolynomial.T (-(n : ℤ)) := by
        rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = LaurentPolynomial.C (α n)⁻¹ * LaurentPolynomial.T (-(n : ℤ)) *
          (LaurentPolynomial.T 1 * (P n).toLaurent - (P (n + 1)).toLaurent) := by
        rw [mul_comm _ (LaurentPolynomial.T (n : ℤ)), hL]; ring

/-- Pointwise partner elimination identity at nonzero `x : K` when `α n ≠ 0`:
`(Q n).eval x⁻¹ = (x * (P n).eval x - (P (n + 1)).eval x) / (α n * x ^ n)`. -/
theorem SatisfiesBaxterRecurrence.eval_inv_right_eq_of_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hα : α n ≠ 0) {x : K} (hx : x ≠ 0) :
    (Q n).eval x⁻¹ = (x * (P n).eval x - (P (n + 1)).eval x) / (α n * x ^ n) := by
  rw [eq_div_iff (mul_ne_zero hα (pow_ne_zero n hx))]
  linear_combination hB.eval_succ_left n hx

/-- Eliminating `Q` from Baxter's recurrence yields the three-term Laurent-biorthogonal recurrence
`P (n + 2) - C (α (n + 1) / α n) * P (n + 1) =
  X * (P (n + 1) + C (α (n + 1) * β n - α (n + 1) / α n) * P n)` whenever `α n ≠ 0`. -/
theorem SatisfiesBaxterRecurrence.three_term_recurrence_succ {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hα : α n ≠ 0) :
    P (n + 2) - C (α (n + 1) / α n) * P (n + 1) =
      X * (P (n + 1) + C (α (n + 1) * β n - α (n + 1) / α n) * P n) := by
  have h1 := hB.succ_left (n + 1)
  rw [hB.reflect_succ_right n, hB.reflect_right_eq_of_ne_zero hα] at h1
  rw [h1, div_eq_mul_inv]; simp only [map_sub, map_mul]; ring

/-- Shifted-index form of the induced three-term recurrence for `1 ≤ n` and `α (n - 1) ≠ 0`:
`P (n + 1) - C (α n / α (n - 1)) * P n =
  X * (P n + C (α n * β (n - 1) - α n / α (n - 1)) * P (n - 1))`. -/
theorem SatisfiesBaxterRecurrence.three_term_recurrence {P Q : ℕ → K[X]} {α β : ℕ → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) {n : ℕ} (hn : 1 ≤ n) (hα : α (n - 1) ≠ 0) :
    P (n + 1) - C (α n / α (n - 1)) * P n =
      X * (P n + C (α n * β (n - 1) - α n / α (n - 1)) * P (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using hB.three_term_recurrence_succ (n := m) hα

/-- Candidate Baxter partner sequence `Q n = C (α n)⁻¹ * (X * P n - P (n + 1)).reflect n`
reconstructed from a polynomial sequence `P` and coefficients `α`. -/
noncomputable def baxterPartnerFromRecurrence (P : ℕ → K[X]) (α : ℕ → K) (n : ℕ) : K[X] :=
  C (α n)⁻¹ * (X * P n - P (n + 1)).reflect n

/-- Unfolded definition of `baxterPartnerFromRecurrence`. -/
theorem baxterPartnerFromRecurrence_def (P : ℕ → K[X]) (α : ℕ → K) (n : ℕ) :
    baxterPartnerFromRecurrence P α n = C (α n)⁻¹ * (X * P n - P (n + 1)).reflect n := rfl

/-- Reflecting `baxterPartnerFromRecurrence P α n` at bound `n` recovers
`C (α n)⁻¹ * (X * P n - P (n + 1))`. -/
@[simp, grind =]
theorem reflect_baxterPartnerFromRecurrence (P : ℕ → K[X]) (α : ℕ → K) (n : ℕ) :
    (baxterPartnerFromRecurrence P α n).reflect n = C (α n)⁻¹ * (X * P n - P (n + 1)) := by
  rw [baxterPartnerFromRecurrence_def, reflect_C_mul, reflect_reflect]

/-- Initial value `baxterPartnerFromRecurrence P α 0 = 1` when `P 0 = 1`, `P 1 = X - C (α 0)`,
and `α 0 ≠ 0`. -/
theorem baxterPartnerFromRecurrence_zero {P : ℕ → K[X]} {α : ℕ → K}
    (hP0 : P 0 = 1) (hP1 : P 1 = X - C (α 0)) (hα0 : α 0 ≠ 0) :
    baxterPartnerFromRecurrence P α 0 = 1 := by
  have hsub : X * P 0 - P 1 = C (α 0) := by rw [hP0, hP1]; ring
  rw [baxterPartnerFromRecurrence_def, hsub, reflect_C, pow_zero, mul_one, ← C_mul,
    inv_mul_cancel₀ hα0, C_1]

private lemma monic_and_natDegree_of_three_term_recurrence {P : ℕ → K[X]} {μ₁ μ₂ : ℕ → K}
    (a₀ : K) (hP0 : P 0 = 1) (hP1 : P 1 = X - C a₀)
    (hRec : ∀ n,
      P (n + 2) + C (μ₁ (n + 1)) * P (n + 1) = X * (P (n + 1) + C (μ₂ (n + 1)) * P n)) :
    ∀ n, ((P n).Monic ∧ (P n).natDegree = n) ∧
      ((P (n + 1)).Monic ∧ (P (n + 1)).natDegree = n + 1)
  | 0 => by
    rw [hP0, hP1]
    exact ⟨⟨monic_one, natDegree_one⟩, ⟨monic_X_sub_C a₀, natDegree_X_sub_C a₀⟩⟩
  | n + 1 => by
    obtain ⟨⟨hPm, hPd⟩, ⟨hP1m, hP1d⟩⟩ :=
      monic_and_natDegree_of_three_term_recurrence a₀ hP0 hP1 hRec n
    refine ⟨⟨hP1m, hP1d⟩, ?_⟩
    have hP2 : P (n + 2) =
        X * P (n + 1) - (C (μ₁ (n + 1)) * P (n + 1) - X * (C (μ₂ (n + 1)) * P n)) := by
      linear_combination hRec n
    have hXP1m : (X * P (n + 1)).Monic := monic_X.mul hP1m
    have hXP1d : (X * P (n + 1)).natDegree = n + 2 := by
      rw [mul_comm, hP1m.natDegree_mul monic_X, hP1d, natDegree_X]
    have hdeg1 : (C (μ₁ (n + 1)) * P (n + 1)).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
      (degree_C_mul_le' _ _).trans (by rw [degree_eq_natDegree (Monic.ne_zero hP1m), hP1d])
    have hdeg2 : (X * (C (μ₂ (n + 1)) * P n)).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ((add_le_add degree_X_le (degree_C_mul_le' _ _)).trans ?_)
      rw [degree_eq_natDegree (Monic.ne_zero hPm), hPd]; exact_mod_cast (Nat.add_comm 1 n).le
    have hlt :
        (C (μ₁ (n + 1)) * P (n + 1) - X * (C (μ₂ (n + 1)) * P n)).degree <
          (X * P (n + 1)).degree := by
      rw [degree_eq_natDegree (Monic.ne_zero hXP1m), hXP1d]
      exact ((degree_sub_le _ _).trans (max_le hdeg1 hdeg2)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (n + 1)))
    rw [hP2]
    refine ⟨hXP1m.sub_of_left hlt, natDegree_eq_of_degree_eq_some ?_⟩
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_eq_natDegree (Monic.ne_zero hXP1m), hXP1d]

/-- Converse construction: if `P : ℕ → K[X]` satisfies `P 0 = 1`, `P 1 = X - C (α 0)`, and the
three-term recurrence `P (n + 2) + C (μ₁ (n + 1)) * P (n + 1) =
X * (P (n + 1) + C (μ₂ (n + 1)) * P n)`, and `α β : ℕ → K` satisfy `α n ≠ 0`,
`α (n + 1) = -α n * μ₁ (n + 1)`, and `β n = (μ₂ (n + 1) - μ₁ (n + 1)) / α (n + 1)`, then `P` and
`baxterPartnerFromRecurrence P α` satisfy Baxter's recurrence with coefficients `α` and `β`. -/
theorem satisfiesBaxterRecurrence_of_three_term_recurrence
    {P : ℕ → K[X]} {μ₁ μ₂ α β : ℕ → K}
    (hP0 : P 0 = 1) (hP1 : P 1 = X - C (α 0))
    (hRec : ∀ n,
      P (n + 2) + C (μ₁ (n + 1)) * P (n + 1) = X * (P (n + 1) + C (μ₂ (n + 1)) * P n))
    (hα0 : ∀ n, α n ≠ 0)
    (hαRec : ∀ n, α (n + 1) = -α n * μ₁ (n + 1))
    (hβ : ∀ n, β n = (μ₂ (n + 1) - μ₁ (n + 1)) / α (n + 1)) :
    SatisfiesBaxterRecurrence P (baxterPartnerFromRecurrence P α) α β := by
  refine ⟨hP0, baxterPartnerFromRecurrence_zero hP0 hP1 (hα0 0), fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [reflect_baxterPartnerFromRecurrence, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hα0 n),
      C_1, one_mul]
    ring
  · obtain ⟨⟨hPm, hPd⟩, ⟨hP1m, hP1d⟩⟩ :=
      monic_and_natDegree_of_three_term_recurrence (α 0) hP0 hP1 hRec n
    have hPdeg : (P n).degree ≤ (n : WithBot ℕ) := by
      rw [degree_eq_natDegree (Monic.ne_zero hPm), hPd]
    have hPc : (P n).coeff n = 1 := by
      have hlc : (P n).coeff (P n).natDegree = 1 := hPm; rwa [hPd] at hlc
    have hP1c : (P (n + 1)).coeff (n + 1) = 1 := by
      have hlc : (P (n + 1)).coeff (P (n + 1)).natDegree = 1 := hP1m; rwa [hP1d] at hlc
    have hdiff_deg : (X * P n - P (n + 1)).degree ≤ (n : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]; intro k hk; rw [coeff_sub]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.cast_lt.mp hk)) with rfl | hgt
      · rw [coeff_X_mul, hPc, hP1c, sub_self]
      · have hXPd : (X * P n).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
          (degree_mul_le _ _).trans
            ((add_le_add degree_X_le hPdeg).trans (by exact_mod_cast (Nat.add_comm 1 n).le))
        have hP1deg : (P (n + 1)).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree (Monic.ne_zero hP1m), hP1d]
        rw [coeff_eq_zero_of_degree_lt (hXPd.trans_lt (Nat.cast_lt.mpr hgt)),
          coeff_eq_zero_of_degree_lt (hP1deg.trans_lt (Nat.cast_lt.mpr hgt)), sub_self]
    have hQdeg : (baxterPartnerFromRecurrence P α n).degree ≤ (n : WithBot ℕ) :=
      (degree_C_mul_le' _ _).trans (degree_reflect_le_of_degree_le hdiff_deg)
    apply (Function.Involutive.injective (fun f : K[X] ↦ reflect_reflect (N := n + 1) (p := f)))
    dsimp only
    rw [reflect_baxterPartnerFromRecurrence, reflect_sub,
      reflect_succ_X_mul_of_degree_le hQdeg, reflect_baxterPartnerFromRecurrence, reflect_C_mul,
      reflect_succ_reflect_of_degree_le hPdeg]
    have hdiff2 : X * P (n + 1) - P (n + 2) =
        C (μ₁ (n + 1)) * P (n + 1) - C (μ₂ (n + 1)) * (X * P n) := by linear_combination -(hRec n)
    have hc1 : (α (n + 1))⁻¹ * μ₁ (n + 1) = -(α n)⁻¹ := by
      have h0 := hα0 n; have h1 := hα0 (n + 1); field_simp [h0, h1]; linear_combination hαRec n
    have hc2 : -(α (n + 1))⁻¹ * μ₂ (n + 1) = (α n)⁻¹ - β n := by
      have h0 := hα0 n; have h1 := hα0 (n + 1)
      rw [hβ n]; field_simp [h0, h1]; linear_combination -(hαRec n)
    calc
      C (α (n + 1))⁻¹ * (X * P (n + 1) - P (n + 2))
        = C ((α (n + 1))⁻¹ * μ₁ (n + 1)) * P (n + 1) +
            C (-(α (n + 1))⁻¹ * μ₂ (n + 1)) * (X * P n) := by
          rw [hdiff2]; simp only [map_mul, map_neg]; ring
      _ = C (-(α n)⁻¹) * P (n + 1) + C ((α n)⁻¹ - β n) * (X * P n) := by rw [hc1, hc2]
      _ = C (α n)⁻¹ * (X * P n - P (n + 1)) - C (β n) * (X * P n) := by
          simp only [map_neg, map_sub]; ring

end BaxterField

end Papers.arxiv_2210_15260
