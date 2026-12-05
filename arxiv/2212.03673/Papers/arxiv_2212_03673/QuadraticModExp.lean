module

/- Source paper attribution (adapted work):
Title: On some results on Practical Numbers
Authors: Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
Source: arXiv:2212.03673 (staged source dated 2022-12-07), https://arxiv.org/abs/2212.03673
Copyright: Copyright (c) 2022 Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.NumberTheory.Chebotarev.Polynomial.NonMonicDensity
import PaperLib.NumberTheory.Polynomial.ModularRoots.SchmidtStewart
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Modular Exponents and Prime-Divisor Divergence for Quadratic Polynomials (`arXiv:2212.03673`)

Modular exponent supremum $m_q(p)$, divergence of $\sum 1/p$ and $\prod (1 + 1/p)$ over primes
dividing values of a quadratic polynomial $q \in \mathbb{Z}[X]$, existence of an infinite-exponent
prime via Hensel lifting, and the Stewart obstruction number for Subsection 2.2 of Sai Teja Somu,
Ting Hon Stanford Li, and Andrzej Kukla, *On some results on Practical Numbers*
(`main.tex`, `arXiv:2212.03673`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `quadModMaxExp`, `quadModMaxExp_def`, `quadModMaxExp_eq_top_iff`, `quadModMaxExp_ne_top_iff`,
  `quadModMaxExp_eq_coe_iff`, `quadModMaxExp_eq_zero_iff`: supremum exponent $m_q(p)$ in
  $\mathbb{N}\cup\{\infty\}$ for which $q(n) \equiv 0 \pmod{p^k}$ is solvable.
- `quadModExp`, `quadModExp_def`, `coe_quadModExp_of_ne_top`, `exists_pow_dvd_quadModExp`,
  `not_exists_pow_succ_dvd_of_ne_top`, `le_quadModExp_of_pow_dvd`: natural-number value of
  $m_q(p)$ when finite.
- `not_summable_inv_prime_dvd_quad`, `tendsto_prod_one_add_inv_quad_divisible`,
  `tendsto_prod_one_add_inv_quadratic_divisible`, `exists_finset_prime_gt_prod_one_add_inv_gt`:
  divergence of $\sum_{p \in Q} 1/p$ and $\prod_{p \in Q} (1 + 1/p)$ over primes dividing some
  $q(n)$ (Lemma 2.4).
- `exists_prime_quadModMaxExp_eq_top`: existence of a prime $p$ with $m_q(p) = \infty$.
- `quadObstructionIdx`, `quadObstructionIdx_def`, `isLeast_quadObstructionIdx`,
  `quadObstructionNumber`, `quadObstructionNumber_def`, `quadObstructionNumber_eq_of_isLeast`:
  least infinite-exponent prime index $r$ and obstruction number
  $p_0^{m_q(p_0)} \cdots p_{r-1}^{m_q(p_{r-1})} p_r$ for Theorem 2.5.

## Source correspondence

- `main.tex` Subsection 2.2:
  - Subsection 2.2 preamble (`main.tex` line 95): `quadModMaxExp`, `quadModExp`,
    `exists_prime_quadModMaxExp_eq_top`.
  - Lemma 2.4 (`main.tex` lines 97–99): `not_summable_inv_prime_dvd_quad`,
    `tendsto_prod_one_add_inv_quad_divisible`, `tendsto_prod_one_add_inv_quadratic_divisible`,
    `exists_finset_prime_gt_prod_one_add_inv_gt`.
  - Theorem 2.5 obstruction number (`main.tex` lines 103–105): `quadObstructionIdx`,
    `isLeast_quadObstructionIdx`, `quadObstructionNumber`, `quadObstructionNumber_eq_of_isLeast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_03673

open Polynomial Finset Filter PaperLib.Polynomial
open scoped ArithmeticFunction.sigma NumberField

/-! ### Private Algebraic Helpers -/

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    have hih := ih hfs
    nlinarith

private lemma degree_quadratic_eq_two {a b c : ℤ} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).degree = 2 := by
  have hdeg_lin : (C b * X + C c).degree < (2 : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have hdeg_lead : (C a * X ^ 2).degree = 2 := by
    rw [degree_C_mul_X_pow 2 ha]
    norm_num
  rw [show C a * X ^ 2 + C b * X + C c = C a * X ^ 2 + (C b * X + C c) from add_assoc _ _ _,
    degree_add_eq_left_of_degree_lt (hdeg_lead ▸ hdeg_lin), hdeg_lead]

private lemma natDegree_eq_two_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q.natDegree = 2 :=
  natDegree_eq_of_degree_eq_some hq

private lemma coeff_two_ne_zero_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q.coeff 2 ≠ 0 := by
  have hnat : q.natDegree = 2 := natDegree_eq_two_of_degree_eq_two hq
  have hne : q ≠ 0 := fun h ↦ by simp [h] at hq
  rw [← hnat]
  exact leadingCoeff_ne_zero.mpr hne

private lemma eq_quadratic_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hnat : q.natDegree = 2 := natDegree_eq_two_of_degree_eq_two hq
  ext n
  rcases lt_trichotomy n 2 with hn2 | rfl | hn2
  · interval_cases n
    · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have hne0 : n ≠ 0 := by omega
    have hne1 : n ≠ 1 := by omega
    have hne2 : n ≠ 2 := by omega
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hne0, hne1, hne2,
      ↓reduceIte, add_zero]

private lemma eval_quadratic_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) (x : ℤ) :
    q.eval x = q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0 := by
  conv_lhs => rw [eq_quadratic_of_degree_eq_two hq]
  simp

private lemma derivative_quadratic_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q.derivative = C (2 * q.coeff 2) * X + C (q.coeff 1) := by
  conv_lhs => rw [eq_quadratic_of_degree_eq_two hq]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
  rw [show 2 - 1 = 1 from rfl, pow_one, ← mul_assoc, ← C_mul, mul_comm (q.coeff 2) 2]

private lemma derivative_sq_sub_four_mul_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) :
    q.derivative ^ 2 - C (4 * q.coeff 2) * q = C q.discr := by
  rw [discr_of_degree_eq_two hq]
  conv_lhs =>
    rw [derivative_quadratic_of_degree_eq_two hq]
    rhs
    rhs
    rw [eq_quadratic_of_degree_eq_two hq]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma four_mul_leading_eval_eq_of_degree_eq_two {q : ℤ[X]} (hq : q.degree = 2) (x : ℤ) :
    4 * q.coeff 2 * q.eval x = (2 * q.coeff 2 * x + q.coeff 1) ^ 2 - q.discr := by
  rw [eval_quadratic_of_degree_eq_two hq, discr_of_degree_eq_two hq]
  ring

private lemma eval_map_zmod_natCast_eq_zero_iff (q : ℤ[X]) (m n : ℕ) :
    (q.map (Int.castRingHom (ZMod m))).eval (n : ZMod m) = 0 ↔ (m : ℤ) ∣ q.eval (n : ℤ) := by
  rw [eval_map, show (n : ZMod m) = Int.castRingHom (ZMod m) (n : ℤ) from by simp,
    eval₂_at_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma finprod_primes_eq_prod_primesLE (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (f : ℕ → ℝ) :
    (∏ᶠ p ∈ {p : ℕ | p.Prime ∧ p ≤ N ∧ P p}, f p) = ∏ p ∈ N.primesLE with P p, f p := by
  refine finprod_mem_eq_prod_of_subset f ?_ ?_
  · intro p hp
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Nat.mem_primesLE] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.1.1⟩, hp.1.2.2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hp.1.2, hp.1.1, hp.2⟩

/-! ### Supremum Exponent $m_q(p)$ -/

section QuadModExp

/-- The supremum of exponents `k : ℕ` in `ℕ∞` for which `q(n) ≡ 0 [ZMOD p ^ k]` has a natural
number solution `n`. -/
noncomputable def quadModMaxExp (q : ℤ[X]) (p : ℕ) : ℕ∞ :=
  sSup {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ)}

/-- Definitional equality for `quadModMaxExp`. -/
theorem quadModMaxExp_def (q : ℤ[X]) (p : ℕ) :
    quadModMaxExp q p =
      sSup {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ)} := by
  rfl

private lemma exists_pow_dvd_of_le {q : ℤ[X]} {p k m : ℕ} (hkm : k ≤ m)
    (hm : ∃ n : ℕ, (p : ℤ) ^ m ∣ q.eval (n : ℤ)) :
    ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ) := by
  rcases hm with ⟨n, hn⟩
  exact ⟨n, dvd_trans (pow_dvd_pow (p : ℤ) hkm) hn⟩

/-- Characterization of `quadModMaxExp q p = ⊤`: `q(n) ≡ 0 [ZMOD p ^ k]` is solvable for all
`k : ℕ`. -/
theorem quadModMaxExp_eq_top_iff (q : ℤ[X]) (p : ℕ) :
    quadModMaxExp q p = ⊤ ↔ ∀ k : ℕ, ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ) := by
  rw [quadModMaxExp_def]
  constructor
  · intro htop k
    by_contra hno
    have hle : sSup {x : ℕ∞ | ∃ j : ℕ, x = (j : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ j ∣ q.eval (n : ℤ)} ≤
        (k : ℕ∞) := by
      refine sSup_le ?_
      rintro x ⟨j, rfl, hj⟩
      by_contra hlt
      have hkj : k ≤ j := by
        rw [not_le] at hlt
        exact Nat.le_of_lt (WithTop.coe_lt_coe.mp hlt)
      exact hno (exists_pow_dvd_of_le hkj hj)
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top k))
  · intro hall
    refine eq_top_iff.mpr ?_
    by_contra hlt
    rw [not_le] at hlt
    rcases WithTop.lt_top_iff_ne_top.mp hlt |> WithTop.ne_top_iff_exists.mp with ⟨m, hm⟩
    have hmem : ((m + 1 : ℕ) : ℕ∞) ∈
        {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ)} :=
      ⟨m + 1, rfl, hall (m + 1)⟩
    have hle := le_sSup hmem
    rw [← hm] at hle
    have : m + 1 ≤ m := WithTop.coe_le_coe.mp hle
    omega

/-- Characterization of `quadModMaxExp q p ≠ ⊤`: some prime power `(p : ℤ) ^ k` never divides
`q(n)`. -/
theorem quadModMaxExp_ne_top_iff (q : ℤ[X]) (p : ℕ) :
    quadModMaxExp q p ≠ ⊤ ↔ ∃ k : ℕ, ∀ n : ℕ, ¬ (p : ℤ) ^ k ∣ q.eval (n : ℤ) := by
  rw [ne_eq, quadModMaxExp_eq_top_iff]
  push Not
  rfl

/-- Characterization of `quadModMaxExp q p = (m : ℕ∞)` for `m : ℕ`. -/
theorem quadModMaxExp_eq_coe_iff (q : ℤ[X]) (p m : ℕ) :
    quadModMaxExp q p = (m : ℕ∞) ↔
      (∃ n : ℕ, (p : ℤ) ^ m ∣ q.eval (n : ℤ)) ∧ ∀ n : ℕ, ¬ (p : ℤ) ^ (m + 1) ∣ q.eval (n : ℤ) := by
  rw [quadModMaxExp_def]
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · rcases m with _ | m
      · exact ⟨0, by simp⟩
      · by_contra hno
        have hle :
            sSup {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ)} ≤
              (m : ℕ∞) := by
          refine sSup_le ?_
          rintro x ⟨k, rfl, hk⟩
          by_contra hlt
          have hmk : m + 1 ≤ k := by
            rw [not_le] at hlt
            exact Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt)
          exact hno (exists_pow_dvd_of_le hmk hk)
        rw [hm] at hle
        have : m + 1 ≤ m := WithTop.coe_le_coe.mp hle
        omega
    · intro n hn
      have hmem : ((m + 1 : ℕ) : ℕ∞) ∈
          {x : ℕ∞ | ∃ k : ℕ, x = (k : ℕ∞) ∧ ∃ n : ℕ, (p : ℤ) ^ k ∣ q.eval (n : ℤ)} :=
        ⟨m + 1, rfl, n, hn⟩
      have hle := le_sSup hmem
      rw [hm] at hle
      have : m + 1 ≤ m := WithTop.coe_le_coe.mp hle
      omega
  · rintro ⟨hm_ex, hm1_no⟩
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨m, rfl, hm_ex⟩)
    rintro x ⟨k, rfl, hk⟩
    by_contra hlt
    have hmk : m + 1 ≤ k := by
      rw [not_le] at hlt
      exact Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt)
    rcases exists_pow_dvd_of_le hmk hk with ⟨n, hn⟩
    exact hm1_no n hn

/-- Characterization of `quadModMaxExp q p = 0`: `(p : ℤ)` never divides `q(n)`. -/
theorem quadModMaxExp_eq_zero_iff (q : ℤ[X]) (p : ℕ) :
    quadModMaxExp q p = 0 ↔ ∀ n : ℕ, ¬ (p : ℤ) ∣ q.eval (n : ℤ) := by
  simpa using quadModMaxExp_eq_coe_iff q p 0

/-- Natural-number value of `quadModMaxExp q p`, defaulting to `0` when `quadModMaxExp q p = ⊤`. -/
noncomputable def quadModExp (q : ℤ[X]) (p : ℕ) : ℕ :=
  WithTop.untopD 0 (quadModMaxExp q p)

/-- Definitional equality for `quadModExp`. -/
theorem quadModExp_def (q : ℤ[X]) (p : ℕ) :
    quadModExp q p = WithTop.untopD 0 (quadModMaxExp q p) := by
  rfl

/-- When `quadModMaxExp q p ≠ ⊤`, casting `quadModExp q p` back to `ℕ∞` recovers
`quadModMaxExp q p`. -/
theorem coe_quadModExp_of_ne_top {q : ℤ[X]} {p : ℕ} (h : quadModMaxExp q p ≠ ⊤) :
    (quadModExp q p : ℕ∞) = quadModMaxExp q p := by
  rw [quadModExp_def]
  rcases hx : quadModMaxExp q p with _ | m
  · exact absurd hx h
  · rfl

/-- For every `q : ℤ[X]` and `p : ℕ`, there exists `n : ℕ` with
`(p : ℤ) ^ quadModExp q p ∣ q.eval (n : ℤ)`. -/
theorem exists_pow_dvd_quadModExp (q : ℤ[X]) (p : ℕ) :
    ∃ n : ℕ, (p : ℤ) ^ quadModExp q p ∣ q.eval (n : ℤ) := by
  by_cases htop : quadModMaxExp q p = ⊤
  · rw [quadModExp_def, htop, show (⊤ : ℕ∞) = (⊤ : WithTop ℕ) from rfl, WithTop.untopD_top,
      pow_zero]
    exact ⟨0, one_dvd _⟩
  · have hcoe : quadModMaxExp q p = (quadModExp q p : ℕ∞) :=
      (coe_quadModExp_of_ne_top htop).symm
    exact ((quadModMaxExp_eq_coe_iff q p (quadModExp q p)).mp hcoe).1

/-- When `quadModMaxExp q p ≠ ⊤`, no `n : ℕ` satisfies
`(p : ℤ) ^ (quadModExp q p + 1) ∣ q.eval (n : ℤ)`. -/
theorem not_exists_pow_succ_dvd_of_ne_top {q : ℤ[X]} {p : ℕ} (h : quadModMaxExp q p ≠ ⊤) :
    ¬ ∃ n : ℕ, (p : ℤ) ^ (quadModExp q p + 1) ∣ q.eval (n : ℤ) := by
  have hcoe : quadModMaxExp q p = (quadModExp q p : ℕ∞) :=
    (coe_quadModExp_of_ne_top h).symm
  push Not
  exact ((quadModMaxExp_eq_coe_iff q p (quadModExp q p)).mp hcoe).2

/-- When `quadModMaxExp q p ≠ ⊤`, any exponent `k` with `(p : ℤ) ^ k ∣ q.eval (n : ℤ)` satisfies
`k ≤ quadModExp q p`. -/
theorem le_quadModExp_of_pow_dvd {q : ℤ[X]} {p k : ℕ} (h : quadModMaxExp q p ≠ ⊤)
    {n : ℕ} (hdvd : (p : ℤ) ^ k ∣ q.eval (n : ℤ)) : k ≤ quadModExp q p := by
  by_contra hlt
  rw [not_le] at hlt
  exact (not_exists_pow_succ_dvd_of_ne_top h) ⟨n, dvd_trans (pow_dvd_pow (p : ℤ) hlt) hdvd⟩

end QuadModExp

/-! ### Divergence of $\sum 1/p$ and $\prod (1 + 1/p)$ over Divisible Primes -/

section PrimeDivergence

private lemma exists_nat_dvd_eval_of_discr_eq_zero {q : ℤ[X]} (hq : q.degree = 2)
    (hdisc : q.discr = 0) {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ 2 * q.coeff 2) :
    ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ) := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  have h2a_nz : ((2 * q.coeff 2 : ℤ) : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let x : ZMod p := -((q.coeff 1 : ℤ) : ZMod p) * ((2 * q.coeff 2 : ℤ) : ZMod p)⁻¹
  refine ⟨x.val, ?_⟩
  have hlin : (p : ℤ) ∣ 2 * q.coeff 2 * (x.val : ℤ) + q.coeff 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hinv : (2 * (q.coeff 2 : ZMod p)) * ((2 * q.coeff 2 : ℤ) : ZMod p)⁻¹ = 1 := by
      push_cast at h2a_nz ⊢
      exact mul_inv_cancel₀ h2a_nz
    dsimp [x]
    linear_combination -(q.coeff 1 : ZMod p) * hinv
  have hsq : (p : ℤ) ∣ 4 * q.coeff 2 * q.eval (x.val : ℤ) := by
    rw [four_mul_leading_eval_eq_of_degree_eq_two hq, hdisc, sub_zero]
    exact dvd_pow hlin two_ne_zero
  have hndvd4 : ¬ (p : ℤ) ∣ 4 * q.coeff 2 := by
    intro h4
    have h4eq : 4 * q.coeff 2 = 2 * (2 * q.coeff 2) := by ring
    rw [h4eq] at h4
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h4 with h2 | h2a
    · exact hndvd (dvd_mul_of_dvd_left h2 _)
    · exact hndvd h2a
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hsq with h4 | hq_dvd
  · exact absurd h4 hndvd4
  · exact hq_dvd

private lemma separable_map_rat_of_degree_eq_two_discr_ne_zero {q : ℤ[X]} (hq : q.degree = 2)
    (hdisc : q.discr ≠ 0) : (q.map (Int.castRingHom ℚ)).Separable := by
  set g : ℚ[X] := q.map (Int.castRingHom ℚ)
  have hid : g.derivative ^ 2 - C (4 * (q.coeff 2 : ℚ)) * g = C (q.discr : ℚ) := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ))
      (derivative_sq_sub_four_mul_of_degree_eq_two hq)
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, ← derivative_map] at h1
    simpa [g] using h1
  have hd_ne : (q.discr : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdisc
  refine ⟨-C (4 * (q.coeff 2 : ℚ) * (q.discr : ℚ)⁻¹), C (q.discr : ℚ)⁻¹ * g.derivative, ?_⟩
  calc (-C (4 * (q.coeff 2 : ℚ) * (q.discr : ℚ)⁻¹)) * g +
        (C (q.discr : ℚ)⁻¹ * g.derivative) * g.derivative
      = C (q.discr : ℚ)⁻¹ * (g.derivative ^ 2 - C (4 * (q.coeff 2 : ℚ)) * g) := by
        rw [C_mul, C_mul]
        ring
    _ = C (q.discr : ℚ)⁻¹ * C (q.discr : ℚ) := by rw [hid]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hd_ne, C_1]

/-- For every quadratic integral polynomial `q`, the series of reciprocals of primes dividing some
`q(n)` (`n : ℕ`) diverges. -/
theorem not_summable_inv_prime_dvd_quad (q : ℤ[X]) (hq : q.degree = 2) :
    ¬ Summable
      (fun p : {p : ℕ // p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)} ↦ (p.1 : ℝ)⁻¹) := by
  classical
  intro hsumm
  by_cases hdisc : q.discr = 0
  · let F : Finset ℕ := (2 * q.coeff 2).natAbs.primeFactors
    let P : ℕ → Prop := fun p ↦ p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)
    have hind : Summable (Set.indicator {p | P p} fun p : ℕ ↦ (p : ℝ)⁻¹) :=
      summable_subtype_iff_indicator.mp hsumm
    have hbound : ∀ N : ℕ,
        ∑ p ∈ N.primesLE with p ∉ F, (p : ℝ)⁻¹ ≤
          ∑' p : ℕ, Set.indicator {p | P p} (fun k : ℕ ↦ (k : ℝ)⁻¹) p := by
      intro N
      have heq :
          ∑ p ∈ N.primesLE with p ∉ F, (p : ℝ)⁻¹ =
            ∑ p ∈ N.primesLE with p ∉ F,
              Set.indicator {p | P p} (fun k : ℕ ↦ (k : ℝ)⁻¹) p := by
        refine sum_congr rfl fun p hp ↦ ?_
        have hp_mem := mem_filter.mp hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_mem.1
        have hndvd_nat : ¬ p ∣ (2 * q.coeff 2).natAbs := by
          intro hdvd
          have h2a_ne : (2 * q.coeff 2).natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (mul_ne_zero two_ne_zero (coeff_two_ne_zero_of_degree_eq_two hq))
          exact hp_mem.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, h2a_ne⟩)
        have hndvd_int : ¬ (p : ℤ) ∣ 2 * q.coeff 2 := fun hd ↦
          hndvd_nat (Int.ofNat_dvd_left.mp hd)
        have hP : p ∈ ({p | P p} : Set ℕ) :=
          ⟨hp_prime, exists_nat_dvd_eval_of_discr_eq_zero hq hdisc hp_prime hndvd_int⟩
        rw [Set.indicator_of_mem hP]
      rw [heq]
      exact hind.sum_le_tsum (N.primesLE.filter (· ∉ F)) fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have hdiv := Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop F
    obtain ⟨N, hN⟩ :=
      (tendsto_atTop.mp hdiv
        ((∑' p : ℕ, Set.indicator {p | P p} (fun k : ℕ ↦ (k : ℝ)⁻¹) p) + 1)).exists
    linarith [hbound N]
  · have hdeg_pos : 1 ≤ q.natDegree := by
      rw [natDegree_eq_two_of_degree_eq_two hq]
      norm_num
    have hsep := separable_map_rat_of_degree_eq_two_discr_ne_zero hq hdisc
    have hdens := hasDirichletDensity_modRootPrimeSet_of_separable hdeg_pos hsep
    set g : ℚ[X] := q.map (Int.castRingHom ℚ)
    have hdeg_g : g.natDegree = 2 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_eq_two_of_degree_eq_two hq]
    have hsplit : Fact ((g.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    have hcard_roots : Fintype.card (g.rootSet ℂ) = 2 := by
      rw [card_rootSet_eq_natDegree hsep hsplit.out, hdeg_g]
    have hne_roots : Nonempty (g.rootSet ℂ) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨α₀⟩ := hne_roots
    have hne_fix : Nonempty {τ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ τ α = α} :=
      ⟨⟨1, α₀, by rw [map_one, Equiv.Perm.one_apply]⟩⟩
    have hnum_pos :
        0 < Nat.card {τ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ τ α = α} :=
      Nat.card_pos
    have hden_pos : 0 < Nat.card g.Gal := Nat.card_pos
    have hδ_pos :
        0 < (Nat.card {τ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ τ α = α} : ℝ) /
          (Nat.card g.Gal : ℝ) := by
      positivity
    let f_inj : q.modRootPrimeSet →
        {p : ℕ // p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)} := fun 𝔭 ↦
      ⟨Ideal.absNorm 𝔭.1.asIdeal, by
        have hp_prime : (Ideal.absNorm 𝔭.1.asIdeal).Prime := by
          rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
          exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭.1
        refine ⟨hp_prime, ?_⟩
        obtain ⟨x, hx⟩ := mem_modRootPrimeSet_iff_eval_eq_zero.mp 𝔭.2
        have hnz : NeZero (Ideal.absNorm 𝔭.1.asIdeal) := ⟨hp_prime.ne_zero⟩
        refine ⟨x.val, ?_⟩
        rw [← eval_map_zmod_natCast_eq_zero_iff, ZMod.natCast_zmod_val]
        exact hx⟩
    have hf_inj : Function.Injective f_inj := by
      intro 𝔭₁ 𝔭₂ heq
      have hnorm : Ideal.absNorm 𝔭₁.1.asIdeal = Ideal.absNorm 𝔭₂.1.asIdeal :=
        congrArg Subtype.val heq
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hnorm
      have hpeq : Rat.HeightOneSpectrum.primesEquiv 𝔭₁.1 =
          Rat.HeightOneSpectrum.primesEquiv 𝔭₂.1 := Subtype.ext hnorm
      exact Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.injective hpeq)
    have hsumm_norm :
        Summable (fun 𝔭 : q.modRootPrimeSet ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)) := by
      have hcomp := hsumm.comp_injective hf_inj
      simpa only [Function.comp_def, Real.rpow_neg_one] using hcomp
    have hzero := NumberField.Set.hasDirichletDensity_zero_of_summable hsumm_norm
    have hδ_eq :
        (Nat.card {τ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ τ α = α} : ℝ) /
          (Nat.card g.Gal : ℝ) = 0 :=
      hdens.unique hzero
    linarith

/-- For every quadratic integral polynomial `q`, the product `∏ (1 + 1 / p)` over primes dividing
some `q(n)` (`n : ℕ`) diverges to `∞`. -/
theorem tendsto_prod_one_add_inv_quad_divisible (q : ℤ[X]) (hq : q.degree = 2) :
    Tendsto
      (fun N : ℕ ↦
        ∏ᶠ p ∈ {p : ℕ | p.Prime ∧ p ≤ N ∧ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)},
          (1 + (p : ℝ)⁻¹))
      atTop atTop := by
  classical
  let Q : ℕ → Prop := fun p ↦ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ Q p
  have hnot : ¬ Summable (Set.indicator {p | P p} fun p : ℕ ↦ (p : ℝ)⁻¹) := by
    intro h
    exact not_summable_inv_prime_dvd_quad q hq (summable_subtype_iff_indicator.mpr h)
  have hsum_div :
      Tendsto (fun N : ℕ ↦ ∑ p ∈ N.primesLE with Q p, (p : ℝ)⁻¹) atTop atTop := by
    have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) n).mp hnot
    refine (h.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    simp only [Function.comp_apply, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Set.indicator_apply, Set.mem_ofPred_eq, P]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.Prime <;> by_cases hq_ex : Q p <;> simp [hp, hq_ex]
  refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_atTop_add_const_left atTop 1 hsum_div)
  rw [finprod_primes_eq_prod_primesLE Q]
  exact one_add_sum_le_prod_one_add _ fun _ _ ↦ by positivity

/-- Explicit-coefficient integer quadratic form of Euler-product divergence over primes dividing
some `a * n ^ 2 + b * n + c` (`n : ℕ`). -/
theorem tendsto_prod_one_add_inv_quadratic_divisible {a b c : ℤ} (ha : a ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        ∏ᶠ p ∈ {p : ℕ | p.Prime ∧ p ≤ N ∧ ∃ n : ℕ, (p : ℤ) ∣ a * (n : ℤ) ^ 2 + b * (n : ℤ) + c},
          (1 + (p : ℝ)⁻¹))
      atTop atTop := by
  let q : ℤ[X] := C a * X ^ 2 + C b * X + C c
  have hq : q.degree = 2 := degree_quadratic_eq_two ha
  have heval (n : ℕ) : q.eval (n : ℤ) = a * (n : ℤ) ^ 2 + b * (n : ℤ) + c := by simp [q]
  refine (tendsto_prod_one_add_inv_quad_divisible q hq).congr fun N ↦ ?_
  have hset :
      {p : ℕ | p.Prime ∧ p ≤ N ∧ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)} =
        {p : ℕ | p.Prime ∧ p ≤ N ∧ ∃ n : ℕ, (p : ℤ) ∣ a * (n : ℤ) ^ 2 + b * (n : ℤ) + c} := by
    ext p
    simp [heval]
  rw [hset]

end PrimeDivergence

/-- Finite extraction of primes strictly exceeding any cutoff `B : ℕ`, each dividing some `q(n)`,
whose `(1 + 1 / p)` product strictly exceeds `M : ℝ`. -/
theorem exists_finset_prime_gt_prod_one_add_inv_gt (q : ℤ[X]) (hq : q.degree = 2)
    (B : ℕ) (M : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime) ∧ (∀ p ∈ T, B < p) ∧
      (∀ p ∈ T, ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)) ∧ M < ∏ p ∈ T, (1 + (p : ℝ)⁻¹) := by
  classical
  let P : ℕ → Prop := fun p ↦ ∃ n : ℕ, (p : ℤ) ∣ q.eval (n : ℤ)
  let C_B : ℝ := ∏ p ∈ B.primesLE with P p, (1 + (p : ℝ)⁻¹)
  have hCB_pos : 0 < C_B :=
    Finset.prod_pos fun p hp ↦ add_pos zero_lt_one (inv_pos.mpr (by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos))
  have hdiv := tendsto_prod_one_add_inv_quad_divisible q hq
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hdiv (M * C_B + 1))
  let N := max B N₀
  have hN_ge : M * C_B + 1 ≤ ∏ p ∈ N.primesLE with P p, (1 + (p : ℝ)⁻¹) := by
    rw [← finprod_primes_eq_prod_primesLE P]
    exact hN₀ N (le_max_right _ _)
  let T : Finset ℕ := (N.primesLE.filter P).filter (B < ·)
  have hpart :
      (∏ p ∈ N.primesLE with P p, (1 + (p : ℝ)⁻¹)) = C_B * ∏ p ∈ T, (1 + (p : ℝ)⁻¹) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (N.primesLE.filter P) (· ≤ B)
      (fun p ↦ 1 + (p : ℝ)⁻¹)
    have hle_eq : (N.primesLE.filter P).filter (· ≤ B) = B.primesLE.filter P := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      have hBN : B ≤ N := le_max_left _ _
      exact ⟨fun ⟨⟨⟨_, hp⟩, hP⟩, hpB⟩ ↦ ⟨⟨hpB, hp⟩, hP⟩,
        fun ⟨⟨hpB, hp⟩, hP⟩ ↦ ⟨⟨⟨hpB.trans hBN, hp⟩, hP⟩, hpB⟩⟩
    have hgt_eq : (N.primesLE.filter P).filter (fun p ↦ ¬ p ≤ B) = T := by
      ext p
      simp only [Finset.mem_filter, not_le, T]
    rw [hle_eq, hgt_eq] at hsplit
    exact hsplit.symm
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  · rw [hpart] at hN_ge
    nlinarith

/-! ### Hensel Lifting Preamble and Existence of Infinite-Exponent Primes -/

section HenselExistence

/-- Every quadratic integral polynomial `q` has a prime `p` with `quadModMaxExp q p = ⊤`. -/
theorem exists_prime_quadModMaxExp_eq_top (q : ℤ[X]) (hq : q.degree = 2) :
    ∃ p : ℕ, p.Prime ∧ quadModMaxExp q p = ⊤ := by
  by_cases hdisc : q.discr = 0
  · obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((2 * q.coeff 2).natAbs + 1)
    have h2a_ne : (2 * q.coeff 2).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (mul_ne_zero two_ne_zero (coeff_two_ne_zero_of_degree_eq_two hq))
    have hndvd_nat : ¬ p ∣ (2 * q.coeff 2).natAbs := by
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h2a_ne) hdvd
      omega
    have hndvd : ¬ (p : ℤ) ∣ 2 * q.coeff 2 := fun hd ↦
      hndvd_nat (Int.ofNat_dvd_left.mp hd)
    have hndvd4 : ¬ (p : ℤ) ∣ 4 * q.coeff 2 := by
      intro h4
      rw [show 4 * q.coeff 2 = 2 * (2 * q.coeff 2) by ring] at h4
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).dvd_or_dvd h4 with h2 | h2a
      · exact hndvd (dvd_mul_of_dvd_left h2 _)
      · exact hndvd h2a
    refine ⟨p, hp_prime, (quadModMaxExp_eq_top_iff q p).mpr fun k ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, by simp⟩
    · have hcop : IsCoprime (2 * q.coeff 2) ((p : ℤ) ^ k) := by
        refine IsCoprime.pow_right ?_
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr
          hndvd |>.symm
      rcases hcop with ⟨u, v, huv⟩
      let x₀ : ℤ := -q.coeff 1 * u
      have hpk_nz : NeZero (p ^ k) := ⟨pow_ne_zero k hp_prime.ne_zero⟩
      let n : ℕ := (x₀ : ZMod (p ^ k)).val
      refine ⟨n, ?_⟩
      have hn_eq : (n : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) := by simp [n]
      have hlin_zmod : ((2 * q.coeff 2 * (n : ℤ) + q.coeff 1 : ℤ) : ZMod (p ^ k)) = 0 := by
        push_cast
        rw [hn_eq]
        have huv_zmod : (u : ZMod (p ^ k)) * (2 * (q.coeff 2 : ZMod (p ^ k))) = 1 := by
          have h1 : ((u * (2 * q.coeff 2) + v * (p : ℤ) ^ k : ℤ) : ZMod (p ^ k)) = 1 := by
            rw [huv]
            simp
          push_cast at h1
          rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero] at h1
          exact h1
        dsimp [x₀]
        push_cast
        calc 2 * (q.coeff 2 : ZMod (p ^ k)) * (-(q.coeff 1 : ZMod (p ^ k)) * (u : ZMod (p ^ k))) +
              (q.coeff 1 : ZMod (p ^ k))
            = -(q.coeff 1 : ZMod (p ^ k)) *
                ((u : ZMod (p ^ k)) * (2 * (q.coeff 2 : ZMod (p ^ k)))) +
              (q.coeff 1 : ZMod (p ^ k)) := by ring
          _ = -(q.coeff 1 : ZMod (p ^ k)) * 1 + (q.coeff 1 : ZMod (p ^ k)) := by rw [huv_zmod]
          _ = 0 := by ring
      have hlin_dvd : (p : ℤ) ^ k ∣ 2 * q.coeff 2 * (n : ℤ) + q.coeff 1 := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hlin_zmod
      have hsq_dvd : (p : ℤ) ^ k ∣ 4 * q.coeff 2 * q.eval (n : ℤ) := by
        rw [four_mul_leading_eval_eq_of_degree_eq_two hq, hdisc, sub_zero]
        exact dvd_trans hlin_dvd (by rw [sq]; exact dvd_mul_right _ _)
      have hcop4 : IsCoprime ((p : ℤ) ^ k) (4 * q.coeff 2) :=
        ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr
          hndvd4).pow_left
      exact hcop4.dvd_of_dvd_mul_left hsq_dvd
  · obtain ⟨T, hT_prime, hT_gt, hT_dvd, hT_prod⟩ :=
      exists_finset_prime_gt_prod_one_add_inv_gt q hq q.discr.natAbs 1
    have hT_ne : T.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, Finset.prod_empty] at hT_prod
      linarith
    rcases hT_ne with ⟨p, hp_mem⟩
    have hp_prime : p.Prime := hT_prime p hp_mem
    have hp_gt : q.discr.natAbs < p := hT_gt p hp_mem
    have hp_ndvd_disc : ¬ (p : ℤ) ∣ q.discr := by
      intro hdvd
      have hdvd_nat : p ∣ q.discr.natAbs := Int.ofNat_dvd_left.mp hdvd
      have hpos : 0 < q.discr.natAbs := Int.natAbs_pos.mpr hdisc
      have hle := Nat.le_of_dvd hpos hdvd_nat
      omega
    obtain ⟨n₁, hn₁⟩ := hT_dvd p hp_mem
    refine ⟨p, hp_prime, (quadModMaxExp_eq_top_iff q p).mpr fun k ↦ ?_⟩
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨n₁, by simpa using hn₁⟩
      · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rcases ih with ⟨n_k, hn_k⟩
        have hderiv : ¬ (p : ℤ) ∣ q.derivative.eval (n_k : ℤ) := by
          intro hdvd_deriv
          apply hp_ndvd_disc
          have hid : q.discr = (q.derivative.eval (n_k : ℤ)) ^ 2 -
              4 * q.coeff 2 * q.eval (n_k : ℤ) := by
            have h1 := congrArg (eval (n_k : ℤ)) (derivative_sq_sub_four_mul_of_degree_eq_two hq)
            simpa using h1.symm
          rw [hid]
          have hp_eval : (p : ℤ) ∣ q.eval (n_k : ℤ) :=
            dvd_trans (dvd_pow_self (p : ℤ) hk0) hn_k
          exact dvd_sub (dvd_pow hdvd_deriv two_ne_zero) (dvd_mul_of_dvd_right hp_eval _)
        obtain ⟨x, ⟨_, hx_eval⟩, _⟩ :=
          existsUnique_lift_mod_prime_pow q hp_prime hk (n_k : ℤ) hn_k hderiv
        have hpk1_nz : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp_prime.ne_zero⟩
        refine ⟨x.val, ?_⟩
        rw [← Nat.cast_pow, ← eval_map_zmod_natCast_eq_zero_iff, ZMod.natCast_zmod_val]
        exact hx_eval

end HenselExistence

/-! ### Obstruction Index and Obstruction Number -/

section ObstructionNumber

/-- Least index `r : ℕ` (in `Nat.nth Nat.Prime`) for which
`quadModMaxExp q (Nat.nth Nat.Prime r) = ⊤`, defaulting to `0` if none exists. -/
noncomputable def quadObstructionIdx (q : ℤ[X]) : ℕ :=
  sInf {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤}

/-- Definitional equality for `quadObstructionIdx`. -/
theorem quadObstructionIdx_def (q : ℤ[X]) :
    quadObstructionIdx q = sInf {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} := by
  rfl

/-- For every quadratic polynomial `q`, `quadObstructionIdx q` is the least prime index `r` with
`quadModMaxExp q (Nat.nth Nat.Prime r) = ⊤`. -/
theorem isLeast_quadObstructionIdx {q : ℤ[X]} (hq : q.degree = 2) :
    IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} (quadObstructionIdx q) := by
  obtain ⟨p, hp_prime, hp_top⟩ := exists_prime_quadModMaxExp_eq_top q hq
  have hne : {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤}.Nonempty := by
    refine ⟨Nat.count Nat.Prime p, ?_⟩
    simpa [Nat.nth_count hp_prime] using hp_top
  rw [quadObstructionIdx_def]
  exact ⟨Nat.sInf_mem hne, fun _ hi ↦ Nat.sInf_le hi⟩

/-- The obstruction number `p_0^{m_q(p_0)} ⋯ p_{r-1}^{m_q(p_{r-1})} p_r` attached to `q`. -/
noncomputable def quadObstructionNumber (q : ℤ[X]) : ℕ :=
  (∏ i ∈ Finset.range (quadObstructionIdx q),
    (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
      Nat.nth Nat.Prime (quadObstructionIdx q)

/-- Definitional equality for `quadObstructionNumber`. -/
theorem quadObstructionNumber_def (q : ℤ[X]) :
    quadObstructionNumber q =
      (∏ i ∈ Finset.range (quadObstructionIdx q),
        (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
          Nat.nth Nat.Prime (quadObstructionIdx q) := by
  rfl

/-- Compatibility of `quadObstructionNumber` with any explicit `IsLeast` witness `r`. -/
theorem quadObstructionNumber_eq_of_isLeast {q : ℤ[X]} (hq : q.degree = 2) {r : ℕ}
    (hr : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} r) :
    quadObstructionNumber q =
      (∏ i ∈ Finset.range r,
        (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) *
          Nat.nth Nat.Prime r := by
  have hr_eq : quadObstructionIdx q = r := (isLeast_quadObstructionIdx hq).unique hr
  rw [quadObstructionNumber_def, hr_eq]

end ObstructionNumber

end Papers.arxiv_2212_03673
