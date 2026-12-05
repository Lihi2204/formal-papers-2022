module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On Power
   Values of Sum of Divisors function in Arithmetic Progressions", arXiv:2201.06939 (v1),
   https://arxiv.org/abs/2201.06939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_2201_06939.GroupThresholds
import Papers.arxiv_2201_06939.ShiftedPrimesAP
import Papers.arxiv_2201_06939.SmoothPowerProducts

/-!
# Power Values of the Sum-of-Divisors Function in Arithmetic Progressions

This module completes the formalization of Sections 1–3 of Sai Teja Somu and Vidyanshu Mishra,
*"On Power Values of Sum of Divisors function in Arithmetic Progressions"* (`arXiv:2201.06939v1`),
under standard Lean axioms.

Combining the unconditional Bombieri–Vinogradov lower bound for shifted-smooth primes in arithmetic
progressions (`Papers.arxiv_2201_06939.exists_piProgSmooth_rpow_ge`) with the smooth $k$-th power
subset-product extraction lemma
(`Papers.arxiv_2201_06939.exists_nonempty_subset_prod_eq_pow_and_card_modEq`), we construct
products of distinct primes in $[x / 2, x]$ congruent to $b \pmod a$ whose divisor sum $\sigma(n)$
is a perfect $k$-th power whenever $\gcd(a, b) = 1$, $k \ge 2$, and the multiplicative order of $b$
modulo $a$ is coprime to $k$. From this dyadic prime-product construction we deduce the infinitude
of $k$-th power values of $\sigma$ in such progressions, the $1 \pmod a$ corollary, the general
all-or-infinitely-many dichotomy for arbitrary arithmetic progressions $a n + b$, and the Section 3
counting function $N(x; a, b, k)$, open questions, proved logical implications, and concrete
evaluations at $x = 100$.

## Main declarations

- Dyadic prime-product construction:
  - `Papers.arxiv_2201_06939.exists_threshold_primeFactors_mem_Icc_and_sigma_eq_pow` and
    `Papers.arxiv_2201_06939.exists_primeFactors_mem_Icc_and_sigma_eq_pow`.
- Main infinitude theorems, corollaries, and concrete witness:
  - `Papers.arxiv_2201_06939.infinite_nat_modEq_and_exists_pow_eq_sigma`,
    `Papers.arxiv_2201_06939.infinite_nat_exists_pow_eq_sigma_mul_add`, and
    `Papers.arxiv_2201_06939.infinite_nat_modEq_one_and_exists_pow_eq_sigma`.
  - `Papers.arxiv_2201_06939.infinite_nat_modEq_five_two_cube`.
  - `Papers.arxiv_2201_06939.forall_not_or_infinite_exists_pow_eq_sigma_mul_add` and
    `Papers.arxiv_2201_06939.infinite_exists_pow_eq_sigma_mul_add_of_exists`.
- Progression power-value counting function, open questions, implications, and $x = 100$ counts:
  - `Papers.arxiv_2201_06939.sigmaPowerProgSet` and
    `Papers.arxiv_2201_06939.sigmaPowerProgCount`.
  - `Papers.arxiv_2201_06939.ProblemQ`, `Papers.arxiv_2201_06939.Question1`,
    `Papers.arxiv_2201_06939.not_question1_iff_problemQ`,
    `Papers.arxiv_2201_06939.Question2`,
    `Papers.arxiv_2201_06939.question2_iff_exists_pos_eventually`,
    `Papers.arxiv_2201_06939.Question3`, `Papers.arxiv_2201_06939.Question4`,
    `Papers.arxiv_2201_06939.question4_iff_exists_gt_one_frequently`,
    `Papers.arxiv_2201_06939.not_question3_of_question4`,
    `Papers.arxiv_2201_06939.not_conditional_question3_of_question4`,
    `Papers.arxiv_2201_06939.Question5For`,
    `Papers.arxiv_2201_06939.question5For_mul_X_add_one`, and
    `Papers.arxiv_2201_06939.not_question5For_const_two`.
  - `Papers.arxiv_2201_06939.sigmaPowerProgSet_hundred_seven_zero_two`,
    `Papers.arxiv_2201_06939.sigmaPowerProgCount_hundred_seven_zero_two`,
    `Papers.arxiv_2201_06939.sigmaPowerProgSet_hundred_seven_one_two`, and
    `Papers.arxiv_2201_06939.sigmaPowerProgCount_hundred_seven_one_two`.

## Source correspondence

`main.tex`:
- Abstract (`main.tex`, line 62): `infinite_nat_exists_pow_eq_sigma_mul_add`,
  `forall_not_or_infinite_exists_pow_eq_sigma_mul_add`.
- Problem Q (`Problem`, lines 87–89): `ProblemQ`.
- Theorem 1 (`Main`, lines 93–95 and 153–156): `infinite_nat_modEq_and_exists_pow_eq_sigma`,
  with concrete non-degenerate witness `infinite_nat_modEq_five_two_cube` at
  $(a, b, k) = (5, 2, 3)$.
- Theorem 2 (`Main2`, lines 98–100 and 164–167):
  `forall_not_or_infinite_exists_pow_eq_sigma_mul_add`.
- Lemma 4 (`NewLemma4`, lines 145–150): `exists_threshold_primeFactors_mem_Icc_and_sigma_eq_pow`,
  `exists_primeFactors_mem_Icc_and_sigma_eq_pow`.
- Corollary 1 (`Corollary`, lines 158–163): `infinite_nat_modEq_one_and_exists_pow_eq_sigma`.
- Section 3 existence-to-infinitude remark (line 172):
  `infinite_exists_pow_eq_sigma_mul_add_of_exists`.
- Questions Q1–Q5 and Section 3 implications (lines 174–238): `Question1`,
  `not_question1_iff_problemQ`, `sigmaPowerProgSet`, `sigmaPowerProgCount`, `Question2`,
  `question2_iff_exists_pos_eventually`, `Question3`, `Question4`,
  `question4_iff_exists_gt_one_frequently`, `not_question3_of_question4`,
  `not_conditional_question3_of_question4`, `Question5For`, `question5For_mul_X_add_one`,
  `not_question5For_const_two`.
- Table 1 at $x = 100$ (lines 200–203): `sigmaPowerProgSet_hundred_seven_zero_two`,
  `sigmaPowerProgCount_hundred_seven_zero_two`, `sigmaPowerProgSet_hundred_seven_one_two`,
  `sigmaPowerProgCount_hundred_seven_one_two`.

## Formalization Notes

In `arXiv:2201.06939v1` (`main.tex`):
- Line 179 defines $N(x; a, b, k)$ with the typographical transposition $n \equiv a \bmod b$
  while restricting $0 \le b \le a - 1$ (including $b = 0$ in Table 1 at $(a, b, k) = (7, 0, 2)$);
  `sigmaPowerProgSet` and `sigmaPowerProgCount` formalize the intended congruence
  $n \equiv b \pmod a$.
- Table 1 (line 202) reports $N(100; 7, 0, 2) = 2$ and ratio
  $N(100; 7, 0, 2) / N(100; 7, 1, 2) = 1$. Under the paper's convention
  $\mathbb{N} = \{1, 2, 3, \ldots\}$ (line 85), the unique positive integer $n \le 100$ with
  $n \equiv 0 \pmod 7$ and $\sigma(n)$ a square is $n = 70$ ($\sigma(70) = 144 = 12^2$), so
  $N(100; 7, 0, 2) = 1$ (`sigmaPowerProgCount_hundred_seven_zero_two`), whereas
  $N(100; 7, 1, 2) = 2$ from $n \in \{1, 22\}$ (`sigmaPowerProgCount_hundred_seven_one_two`); the
  reported value $2$ reflects counting $n = 0$ ($\sigma(0) = 0 = 0^2$).
- Line 223 writes $\limsup_{n \to \infty}$ while the argument is $x$; `Question4` takes the limit
  superior as $x \to \infty$.
- Question Q5 (lines 231–233) asks about arbitrary polynomials $p(n)$ with nonnegative integer
  coefficients without excluding constant polynomials; `Question5For` parameterizes the question by
  $(p, k)$, and `not_question5For_const_two` shows that constant polynomials such as $p(n) = 2$
  ($\sigma(2) = 3$) fail for every $k \ge 2$.
-/

public section

namespace Papers.arxiv_2201_06939

open scoped BigOperators

/-! ### Multiplicative order modulo $a$ -/

private lemma orderOf_natCast_zmod_dvd_card_units {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) :
    have : NeZero a := ⟨by omega⟩
    orderOf (b : ZMod a) ∣ Fintype.card (ZMod a)ˣ := by
  intro ha0
  let u : (ZMod a)ˣ := ZMod.unitOfCoprime b hab.symm
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have hu : (u : ZMod a) = (b : ZMod a) := ZMod.coe_unitOfCoprime b hab.symm
  rw [← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]

private lemma orderOf_natCast_zmod_le {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) :
    orderOf (b : ZMod a) ≤ a := by
  have ha0 : NeZero a := ⟨by omega⟩
  have hdvd := orderOf_natCast_zmod_dvd_card_units ha hab
  have hle_card : Fintype.card (ZMod a)ˣ ≤ a :=
    (Fintype.card_le_of_injective (Units.val : (ZMod a)ˣ → ZMod a) Units.val_injective).trans_eq
      (ZMod.card a)
  exact (Nat.le_of_dvd Fintype.card_pos hdvd).trans hle_card

private lemma orderOf_natCast_zmod_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) :
    0 < orderOf (b : ZMod a) := by
  have ha0 : NeZero a := ⟨by omega⟩
  exact Nat.pos_of_dvd_of_pos (orderOf_natCast_zmod_dvd_card_units ha hab) Fintype.card_pos

/-! ### Arithmetic helpers for products of distinct primes -/

private lemma cardFactors_le_self (n : ℕ) : ArithmeticFunction.cardFactors n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.cardFactors_apply]
    have hlist : ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → 2 ^ L.length ≤ L.prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hL p List.mem_cons_self)
          (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    have hprod : 2 ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
      hlist n.primeFactorsList fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le
    rw [Nat.prod_primeFactorsList hn] at hprod
    exact Nat.lt_two_pow_self.le.trans hprod

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma sigma_one_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.sigma 1 (∏ p ∈ s, p) = ∏ p ∈ s, (p + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hs' q hq)).mpr fun heq ↦ hps (heq ▸ hq)
    rw [Finset.prod_insert hps, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime hp, ih hs', Finset.prod_insert hps]

private lemma prime_dvd_finset_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hps] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqp | hqs
    · have hqp_eq : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      exact hqp_eq ▸ Finset.mem_insert_self p s
    · exact Finset.mem_insert_of_mem (ih hs' hqs)

private lemma infinite_of_forall_exists_gt {S : Set ℕ} (h : ∀ N : ℕ, ∃ n ∈ S, N < n) :
    S.Infinite := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup id
  obtain ⟨n, hnS, hMn⟩ := h M
  have hle : n ≤ M := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnS)
  omega

/-! ### Dyadic prime-product construction for $k$-th power values of $\sigma(n)$ -/

/-- For every modulus $a \ge 1$ and exponent $k \ge 2$, there exists a threshold $x_0 > 0$
(depending only on $a$ and $k$) such that for every $b \ge 1$ coprime to $a$ whose multiplicative
order modulo $a$ is coprime to $k$ and every $x \ge x_0$, there exists an integer $n > 1$ all of
whose prime factors lie in $[x / 2, x]$ satisfying $n \equiv b \pmod a$ and $\sigma(n) = y^k$ for
some natural number $y$. -/
theorem exists_threshold_primeFactors_mem_Icc_and_sigma_eq_pow
    {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {b : ℕ}, 1 ≤ b → a.Coprime b →
      (orderOf (b : ZMod a)).Coprime k → ∀ {x : ℝ}, x₀ ≤ x →
        ∃ n : ℕ, 1 < n ∧
          (∀ p : ℕ, p.Prime → p ∣ n → x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) ∧
          n ≡ b [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n := by
  obtain ⟨γ, hγ_pos, hpi_all⟩ := exists_piProgSmooth_rpow_ge (α := 3 / 5) (by norm_num)
  obtain ⟨x₁, hx₁_ge2, hpi⟩ := hpi_all ha
  obtain ⟨X_log, _, hX_log⟩ := Real.exists_threshold_rpow_log_le 2 (1 / 5) (by norm_num)
  let C_in : ℝ := 3 * (k : ℝ) * (a : ℝ) * ((k : ℝ) + (a : ℝ))
  let K₀ : ℝ := 5 * (k : ℝ) ^ 2 * (a : ℝ) ^ 2 * ((k : ℝ) + (a : ℝ))
  let M_hi : ℝ := max (C_in ^ (5 / 2 : ℝ)) ((K₀ * (a.totient : ℝ) / γ) ^ (5 : ℝ))
  let x₀ : ℝ := max 32 (max x₁ (max X_log M_hi))
  have hx₀_ge32 : 32 ≤ x₀ := le_max_left _ _
  refine ⟨x₀, by linarith, fun {b} hb hab hord {x} hx ↦ ?_⟩
  have hx32 : 32 ≤ x := hx₀_ge32.trans hx
  have hx₁ : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_log : X_log ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_M : M_hi ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < a.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
  let t : ℕ := orderOf (b : ZMod a)
  have ht_pos : 1 ≤ t := orderOf_natCast_zmod_pos ha hab
  have ht_le_a : t ≤ a := orderOf_natCast_zmod_le ha hab
  let P_set : Finset ℕ := smoothProgPrimes a b x (x ^ (3 / 5 : ℝ))
  let A_set : Finset ℕ := P_set.image (· + 1)
  let S_set : Finset ℕ := (Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊).filter Nat.Prime
  have hx35_ge8 : (8 : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
    have h32 : (8 : ℝ) = (32 : ℝ) ^ (3 / 5 : ℝ) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
  have h2_mem_S : 2 ∈ S_set := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, Nat.le_floor ?_⟩, Nat.prime_two⟩
    linarith
  have hS_ne : S_set.Nonempty := ⟨2, h2_mem_S⟩
  have hS_card_pos : 1 ≤ S_set.card := hS_ne.card_pos
  have hS_card_le : (S_set.card : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
    have hc : S_set.card ≤ ⌊x ^ (3 / 5 : ℝ)⌋₊ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hA_card_eq : A_set.card = piProgSmooth a b x (x ^ (3 / 5 : ℝ)) := by
    rw [Finset.card_image_of_injective P_set (add_left_injective 1),
      card_smoothProgPrimes_eq_piProgSmooth]
  have hthresh_le : smoothProductThreshold k t S_set.card ≤ A_set.card := by
    rw [smoothProductThreshold_def, hA_card_eq]
    refine Nat.ceil_le.mpr ?_
    let W_nat : ℕ := S_set.card * ArithmeticFunction.cardFactors k +
      ArithmeticFunction.cardFactors t
    have hΩk_pos : 1 ≤ ArithmeticFunction.cardFactors k :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
    have hW_ge1 : (1 : ℝ) ≤ (W_nat : ℝ) := by
      have : 1 ≤ W_nat := le_trans (Nat.mul_pos hS_card_pos hΩk_pos) (Nat.le_add_right _ _)
      exact_mod_cast this
    have hΩk_le : (ArithmeticFunction.cardFactors k : ℝ) ≤ k :=
      Nat.cast_le.mpr (cardFactors_le_self k)
    have hΩt_le : (ArithmeticFunction.cardFactors t : ℝ) ≤ a :=
      Nat.cast_le.mpr ((cardFactors_le_self t).trans ht_le_a)
    have hx35_ge1 : (1 : ℝ) ≤ x ^ (3 / 5 : ℝ) := by linarith
    have hW_le : (W_nat : ℝ) ≤ ((k : ℝ) + (a : ℝ)) * x ^ (3 / 5 : ℝ) := by
      have hcast : (W_nat : ℝ) = (S_set.card : ℝ) * (ArithmeticFunction.cardFactors k : ℝ) +
          (ArithmeticFunction.cardFactors t : ℝ) := by dsimp [W_nat]; push_cast; rfl
      rw [hcast]
      have h1 : (S_set.card : ℝ) * (ArithmeticFunction.cardFactors k : ℝ) ≤
          x ^ (3 / 5 : ℝ) * (k : ℝ) :=
        mul_le_mul hS_card_le hΩk_le (by positivity) (by positivity)
      have h2 : (ArithmeticFunction.cardFactors t : ℝ) ≤ (a : ℝ) * x ^ (3 / 5 : ℝ) :=
        hΩt_le.trans (le_mul_of_one_le_right (by positivity) hx35_ge1)
      linarith
    have ht_real_le : (t : ℝ) ≤ a := Nat.cast_le.mpr ht_le_a
    have ht_real_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
    have hk_real_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hC_in_le : C_in ≤ x ^ (2 / 5 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hx_M)
        (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rwa [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num,
        Real.rpow_one] at hr
    have harg_ge3 : (3 : ℝ) ≤ 3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ) := by
      have hkt : (2 : ℝ) ≤ (k : ℝ) * (t : ℝ) := by nlinarith
      nlinarith
    have harg_le_x : 3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ) ≤ x := by
      calc 3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ)
          ≤ 3 * (k : ℝ) * (a : ℝ) * (((k : ℝ) + (a : ℝ)) * x ^ (3 / 5 : ℝ)) := by
            have hkt : 3 * (k : ℝ) * (t : ℝ) ≤ 3 * (k : ℝ) * (a : ℝ) := by
              gcongr
            exact mul_le_mul hkt hW_le (by positivity) (by positivity)
        _ = C_in * x ^ (3 / 5 : ℝ) := by dsimp [C_in]; ring
        _ ≤ x ^ (2 / 5 : ℝ) * x ^ (3 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hC_in_le (by positivity)
        _ = x := by
            rw [← Real.rpow_add hx_pos, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one]
    have hlog_le : Real.log (3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ)) ≤ Real.log x :=
      Real.log_le_log (by linarith) harg_le_x
    have hlog_nn : 0 ≤ Real.log (3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hlhs_le : (5 : ℝ) * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * (W_nat : ℝ) *
        Real.log (3 * (k : ℝ) * (t : ℝ) * (W_nat : ℝ)) ≤
        K₀ * x ^ (3 / 5 : ℝ) * Real.log x := by
      have hcoef : (5 : ℝ) * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * (W_nat : ℝ) ≤
          K₀ * x ^ (3 / 5 : ℝ) := by
        have ht2 : (t : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by gcongr
        calc (5 : ℝ) * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * (W_nat : ℝ)
            ≤ (5 : ℝ) * (k : ℝ) ^ 2 * (a : ℝ) ^ 2 * (((k : ℝ) + (a : ℝ)) * x ^ (3 / 5 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hW_le
                (by positivity) (by positivity)
          _ = K₀ * x ^ (3 / 5 : ℝ) := by dsimp [K₀]; ring
      exact mul_le_mul hcoef hlog_le hlog_nn (by positivity)
    have hmid_le : K₀ * x ^ (3 / 5 : ℝ) * Real.log x ≤
        γ * x / ((a.totient : ℝ) * Real.log x) := by
      rw [le_div_iff₀ (mul_pos htot_pos hlogx_pos)]
      have hlog2 : (Real.log x) ^ 2 ≤ x ^ (1 / 5 : ℝ) := by
        simpa [Real.rpow_two] using hX_log x hx_log
      have hK_le : K₀ * (a.totient : ℝ) / γ ≤ x ^ (1 / 5 : ℝ) := by
        have hr := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx_M)
          (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_mul (by positivity), show (5 : ℝ) * (1 / 5) = 1 by norm_num,
          Real.rpow_one] at hr
      have hK_mul : K₀ * (a.totient : ℝ) ≤ γ * x ^ (1 / 5 : ℝ) := by
        have := (div_le_iff₀ hγ_pos).mp hK_le
        linarith
      calc K₀ * x ^ (3 / 5 : ℝ) * Real.log x * ((a.totient : ℝ) * Real.log x)
          = (K₀ * (a.totient : ℝ)) * x ^ (3 / 5 : ℝ) * (Real.log x) ^ 2 := by ring
        _ ≤ (γ * x ^ (1 / 5 : ℝ)) * x ^ (3 / 5 : ℝ) * x ^ (1 / 5 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hK_mul (by positivity)) hlog2
              (by positivity) (by positivity)
        _ = γ * (x ^ (1 / 5 : ℝ) * x ^ (3 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) := by ring
        _ = γ * x := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
              show (1 / 5 : ℝ) + 3 / 5 + 1 / 5 = 1 by norm_num, Real.rpow_one]
    exact hlhs_le.trans (hmid_le.trans (hpi hb hab hx₁))
  have hA_pos : ∀ m ∈ A_set, 1 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, _, rfl⟩
    omega
  have hA_smooth : ∀ m ∈ A_set, ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S_set := by
    intro m hm q hq hdvd
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hq_le : (q : ℝ) ≤ x ^ (3 / 5 : ℝ) :=
      prime_dvd_succ_le_of_mem_smoothProgPrimes hp hq hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, Nat.le_floor hq_le⟩, hq⟩
  obtain ⟨A', hA'_sub, hA'_ne, ⟨y, hy_pow⟩, hA'_mod⟩ :=
    exists_nonempty_subset_prod_eq_pow_and_card_modEq hk ht_pos hord.symm hS_ne hA_pos hA_smooth
      hthresh_le
  let P' : Finset ℕ := P_set.filter (fun p ↦ p + 1 ∈ A')
  have hP'_img : P'.image (· + 1) = A' := by
    ext m
    simp only [P', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpA'⟩, rfl⟩; exact hpA'
    · intro hmA'
      rcases Finset.mem_image.mp (hA'_sub hmA') with ⟨p, hpP, rfl⟩
      exact ⟨p, ⟨hpP, hmA'⟩, rfl⟩
  have hP'_card : P'.card = A'.card := by
    rw [← hP'_img, Finset.card_image_of_injective P' (add_left_injective 1)]
  have hP'_ne : P'.Nonempty := by
    rw [← Finset.card_pos, hP'_card]
    exact hA'_ne.card_pos
  have hP'_primes : ∀ p ∈ P', p.Prime := fun p hp ↦
    (mem_smoothProgPrimes.mp (Finset.mem_of_mem_filter p hp)).1
  let n : ℕ := ∏ p ∈ P', p
  have hn_gt1 : 1 < n := by
    obtain ⟨p₀, hp₀⟩ := hP'_ne
    have hp₀_le : p₀ ≤ n :=
      Finset.single_le_prod (fun p hp ↦ (hP'_primes p hp).one_le) hp₀
    exact (hP'_primes p₀ hp₀).one_lt.trans_le hp₀_le
  have hn_pf : ∀ q : ℕ, q.Prime → q ∣ n → x / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x := by
    intro q hq hdvd
    have hqP' : q ∈ P' := prime_dvd_finset_prod_primes hP'_primes hq hdvd
    have hqP := mem_smoothProgPrimes.mp (Finset.mem_of_mem_filter q hqP')
    exact ⟨hqP.2.1, hqP.2.2.1⟩
  have hn_mod : n ≡ b [MOD a] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp [n]
    rw [Nat.cast_prod]
    have hcongr : ∀ p ∈ P', (p : ZMod a) = (b : ZMod a) := fun p hp ↦
      (ZMod.natCast_eq_natCast_iff p b a).mpr
        (mem_smoothProgPrimes.mp (Finset.mem_of_mem_filter p hp)).2.2.2.1
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have hcard_pos : 1 ≤ P'.card := hP'_ne.card_pos
    have hcard_mod : 1 ≡ P'.card [MOD t] := by rw [hP'_card]; exact hA'_mod.symm
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hcard_pos).mp hcard_mod
    have hcard_eq : P'.card = t * q + 1 := by omega
    rw [hcard_eq, pow_add, pow_mul, pow_one, pow_orderOf_eq_one, one_pow, one_mul]
  have hn_sigma : y ^ k = ArithmeticFunction.sigma 1 n := by
    rw [hy_pow, ← hP'_img,
      Finset.prod_image (fun _ _ _ _ h ↦ add_left_injective 1 h),
      sigma_one_prod_primes hP'_primes]
  exact ⟨n, hn_gt1, hn_pf, hn_mod, y, hn_sigma⟩

/-- Fixed-progression form of the dyadic prime-product construction: for positive coprime integers
$a, b \ge 1$ and any $k \ge 2$ coprime to the multiplicative order of $b$ modulo $a$, there exists
$x_0 > 0$ such that for all $x \ge x_0$ there is an integer $n > 1$ all of whose prime factors lie
in $[x / 2, x]$ with $n \equiv b \pmod a$ and $\sigma(n)$ a perfect $k$-th power. -/
theorem exists_primeFactors_mem_Icc_and_sigma_eq_pow
    {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      ∃ n : ℕ, 1 < n ∧
        (∀ p : ℕ, p.Prime → p ∣ n → x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) ∧
        n ≡ b [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n := by
  obtain ⟨x₀, hx₀, hall⟩ := exists_threshold_primeFactors_mem_Icc_and_sigma_eq_pow ha hk
  exact ⟨x₀, hx₀, fun hx ↦ hall hb hab hord hx⟩

/-! ### Main infinitude theorems, corollaries, and concrete witness -/

/-- For relatively prime positive integers $a, b \ge 1$ and $k \ge 2$, if the multiplicative order
of $b$ modulo $a$ is coprime to $k$, then there exist infinitely many positive integers $n$ such
that $n \equiv b \pmod a$ and $\sigma(n)$ is a perfect $k$-th power. -/
theorem infinite_nat_modEq_and_exists_pow_eq_sigma
    {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    {n : ℕ | 1 ≤ n ∧ n ≡ b [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n}.Infinite := by
  obtain ⟨x₀, _, hlem⟩ := exists_primeFactors_mem_Icc_and_sigma_eq_pow ha hb hab hk hord
  refine infinite_of_forall_exists_gt fun N ↦ ?_
  let x : ℝ := max x₀ (2 * ((N : ℝ) + 1))
  obtain ⟨n, hn1, hpf, hmod, hy⟩ := hlem (le_max_left x₀ _)
  let p : ℕ := n.minFac
  have hp_pr : p.Prime := Nat.minFac_prime hn1.ne'
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_lo : x / 2 ≤ (p : ℝ) := (hpf p hp_pr hp_dvd).1
  have hx_lo : (N : ℝ) + 1 ≤ x / 2 := by
    have : 2 * ((N : ℝ) + 1) ≤ x := le_max_right _ _
    linarith
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
  have hNn : N < n := by
    have hlt_r : (N : ℝ) < (n : ℝ) := by
      have hpn_r : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpn
      linarith
    exact_mod_cast hlt_r
  exact ⟨n, ⟨by omega, hmod, hy⟩, hNn⟩

/-- Progression-index formulation: for $a \ge 1$, $b \ge 0$ with $\gcd(a, b) = 1$, and $k \ge 2$
coprime to the multiplicative order of $b$ modulo $a$, there exist infinitely many positive
integers $n$ such that $\sigma(a n + b)$ is a perfect $k$-th power. -/
theorem infinite_nat_exists_pow_eq_sigma_mul_add
    {a b k : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite := by
  have hb' : 1 ≤ a + b := by omega
  have hab' : a.Coprime (a + b) := by simpa using hab
  have hcast : ((a + b : ℕ) : ZMod a) = (b : ZMod a) := by simp
  have hord' : (orderOf ((a + b : ℕ) : ZMod a)).Coprime k := by rwa [hcast]
  have hinf := infinite_nat_modEq_and_exists_pow_eq_sigma ha hb' hab' hk hord'
  refine infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨m, ⟨_, hm_mod, hy⟩, hm_gt⟩ := hinf.exists_gt (a * (N + 1) + b)
  have hm_b : b ≡ m [MOD a] :=
    (ZMod.natCast_eq_natCast_iff b m a).mp (by
      have h1 := (ZMod.natCast_eq_natCast_iff m (a + b) a).mpr hm_mod
      rw [hcast] at h1
      exact h1.symm)
  have hbm : b ≤ m := by omega
  obtain ⟨n, hn_eq⟩ := (Nat.modEq_iff_dvd' hbm).mp hm_b
  have hm_eq : a * n + b = m := by omega
  have haN : a * (N + 1) < a * n := by omega
  have hNn : N + 1 ≤ n := by nlinarith
  exact ⟨n, ⟨by omega, hm_eq ▸ hy⟩, by omega⟩

/-- For every modulus $a \ge 1$ and exponent $k \ge 2$, there exist infinitely many positive
integers $n \equiv 1 \pmod a$ such that $\sigma(n)$ is a perfect $k$-th power. -/
theorem infinite_nat_modEq_one_and_exists_pow_eq_sigma
    {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    {n : ℕ | 1 ≤ n ∧ n ≡ 1 [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n}.Infinite := by
  refine infinite_nat_modEq_and_exists_pow_eq_sigma ha le_rfl (Nat.coprime_one_right a) hk ?_
  simp

private lemma orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨by decide, fun m hm_hi hm_lo ↦ ?_⟩
  interval_cases m <;> decide

/-- Concrete non-degenerate witness at $a = 5$, $b = 2$, $k = 3$: the residue $2 \bmod 5$ has
nontrivial multiplicative order $4$ coprime to $3$, and infinitely many positive integers
$n \equiv 2 \pmod 5$ have $\sigma(n)$ equal to a perfect cube. -/
theorem infinite_nat_modEq_five_two_cube :
    1 < orderOf (2 : ZMod 5) ∧ (orderOf (2 : ZMod 5)).Coprime 3 ∧
      {n : ℕ | 1 ≤ n ∧ n ≡ 2 [MOD 5] ∧ ∃ y : ℕ, y ^ 3 = ArithmeticFunction.sigma 1 n}.Infinite := by
  have hord : orderOf (2 : ZMod 5) = 4 := orderOf_two_zmod_five
  have hcop3 : (orderOf (2 : ZMod 5)).Coprime 3 := by rw [hord]; decide
  refine ⟨by omega, hcop3, ?_⟩
  exact infinite_nat_modEq_and_exists_pow_eq_sigma (by norm_num) (by norm_num) (by decide)
    (by norm_num) hcop3

/-- If an arithmetic progression $a n + b$ ($a \ge 1$, $k \ge 2$) contains at least one term with
$n \ge 1$ whose sum of divisors $\sigma(a n + b)$ is a perfect $k$-th power, then it contains
infinitely many such terms. -/
theorem infinite_exists_pow_eq_sigma_mul_add_of_exists
    {a b k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k)
    (hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)) :
    {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite := by
  obtain ⟨n₀, hn₀, y₀, hy₀⟩ := hex
  let m₀ : ℕ := a * n₀ + b
  have hm₀_pos : 1 ≤ m₀ := by dsimp [m₀]; nlinarith
  obtain ⟨x₀, _, hlem⟩ :=
    exists_primeFactors_mem_Icc_and_sigma_eq_pow ha le_rfl (Nat.coprime_one_right a) hk (by simp)
  refine infinite_of_forall_exists_gt fun N ↦ ?_
  let B : ℕ := max m₀ (N + 1)
  let x : ℝ := max x₀ (2 * ((B : ℝ) + 1))
  obtain ⟨r, hr1, hr_pf, hr_mod, y₁, hy₁⟩ := hlem (le_max_left x₀ _)
  have hx_lo : (B : ℝ) + 1 ≤ x / 2 := by
    have : 2 * ((B : ℝ) + 1) ≤ x := le_max_right _ _
    linarith
  have hm₀_cop_r : m₀.Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p : ℕ := (m₀.gcd r).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hne1
    have hp_m₀ : p ∣ m₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m₀ r)
    have hp_r : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m₀ r)
    have hp_lo : x / 2 ≤ (p : ℝ) := (hr_pf p hp_pr hp_r).1
    have hp_le_m₀ : (p : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hm₀_pos hp_m₀)
    have hm₀_le_B : (m₀ : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (le_max_left m₀ (N + 1))
    linarith
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp hr_mod.symm
  have hr_eq : r = a * q + 1 := by omega
  let n : ℕ := n₀ * r + b * q
  have han_eq : a * n + b = m₀ * r := by
    dsimp [n, m₀]
    rw [hr_eq]
    ring
  have hsigma : (y₀ * y₁) ^ k = ArithmeticFunction.sigma 1 (a * n + b) := by
    rw [han_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm₀_cop_r,
      ← hy₀, ← hy₁, mul_pow]
  have hr_gt_N : N < r := by
    let p₀ : ℕ := r.minFac
    have hp₀_pr : p₀.Prime := Nat.minFac_prime hr1.ne'
    have hp₀_r : p₀ ∣ r := Nat.minFac_dvd r
    have hp₀_lo : x / 2 ≤ (p₀ : ℝ) := (hr_pf p₀ hp₀_pr hp₀_r).1
    have hp₀_le_r : (p₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hp₀_r)
    have hN_le_B : (N : ℝ) + 1 ≤ (B : ℝ) := by
      exact_mod_cast le_max_right m₀ (N + 1)
    have hlt_r : (N : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hlt_r
  have hr_le_n : r ≤ n := by
    dsimp [n]
    exact le_trans (Nat.le_mul_of_pos_left r hn₀) (Nat.le_add_right _ _)
  exact ⟨n, ⟨by omega, y₀ * y₁, hsigma⟩, lt_of_lt_of_le hr_gt_N hr_le_n⟩

/-- All-or-infinitely-many dichotomy for arithmetic progressions: for any integers $a \ge 1$,
$b \ge 0$, and $k \ge 2$, either $\sigma(a n + b)$ is never a perfect $k$-th power for any positive
integer $n$, or $\sigma(a n + b)$ is a perfect $k$-th power for infinitely many positive integers
$n$. -/
theorem forall_not_or_infinite_exists_pow_eq_sigma_mul_add
    {a b k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → ¬ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)) ∨
      {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite := by
  by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)
  · exact Or.inr (infinite_exists_pow_eq_sigma_mul_add_of_exists ha hk hex)
  · left
    intro n hn hy
    exact hex ⟨n, hn, hy⟩

/-! ### Progression power-value counting function $N(x; a, b, k)$ -/

/-- Finite set of positive integers $1 \le n \le x$ satisfying $n \equiv b \pmod a$ such that
$\sigma(n)$ is a perfect $k$-th power. -/
noncomputable def sigmaPowerProgSet (x : ℝ) (a b k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun n ↦ n ≡ b [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n)
    (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)

/-- Definitional formula for `sigmaPowerProgSet`. -/
theorem sigmaPowerProgSet_def (x : ℝ) (a b k : ℕ) :
    sigmaPowerProgSet x a b k =
      @Finset.filter ℕ
        (fun n ↦ n ≡ b [MOD a] ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊) := by rfl

/-- Membership characterization for `sigmaPowerProgSet`: $n$ belongs to
`sigmaPowerProgSet x a b k` if and only if $1 \le n$, $n \le x$, $n \equiv b \pmod a$, and
$\sigma(n)$ is a perfect $k$-th power. -/
@[simp, grind =]
theorem mem_sigmaPowerProgSet {x : ℝ} {a b k n : ℕ} :
    n ∈ sigmaPowerProgSet x a b k ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ n ≡ b [MOD a] ∧
        ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 n := by
  rw [sigmaPowerProgSet_def,
    @Finset.mem_filter ℕ _ (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊) n, Finset.mem_Icc]
  by_cases hx : x < 1
  · constructor
    · rintro ⟨⟨hn1, hnx⟩, _⟩
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [Nat.floor_of_nonpos hx0.le] at hnx; omega
      · have hnr : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx0)
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
    · rintro ⟨hn1, hnx, _⟩
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
  · rw [Nat.le_floor_iff (by linarith)]
    tauto

/-- Monotonicity of `sigmaPowerProgSet` in the real cutoff $x$. -/
theorem sigmaPowerProgSet_mono {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (a b k : ℕ) :
    sigmaPowerProgSet x₁ a b k ⊆ sigmaPowerProgSet x₂ a b k := by
  intro n hn
  rw [mem_sigmaPowerProgSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans hx, hn.2.2⟩

/-- For $x < 1$, `sigmaPowerProgSet x a b k` is empty. -/
theorem sigmaPowerProgSet_of_lt_one {x : ℝ} (hx : x < 1) (a b k : ℕ) :
    sigmaPowerProgSet x a b k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  have h := mem_sigmaPowerProgSet.mp hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast h.1
  linarith [h.2.1]

/-- Counting function $N(x; a, b, k)$ giving the number of positive integers $n \le x$ with
$n \equiv b \pmod a$ such that $\sigma(n)$ is a perfect $k$-th power. -/
noncomputable def sigmaPowerProgCount (x : ℝ) (a b k : ℕ) : ℕ :=
  (sigmaPowerProgSet x a b k).card

/-- Definitional formula for `sigmaPowerProgCount`. -/
theorem sigmaPowerProgCount_def (x : ℝ) (a b k : ℕ) :
    sigmaPowerProgCount x a b k = (sigmaPowerProgSet x a b k).card := by rfl

/-- Cardinality of `sigmaPowerProgSet` equals `sigmaPowerProgCount`. -/
@[simp, grind =]
theorem card_sigmaPowerProgSet_eq_sigmaPowerProgCount (x : ℝ) (a b k : ℕ) :
    (sigmaPowerProgSet x a b k).card = sigmaPowerProgCount x a b k := by rfl

/-- Monotonicity of `sigmaPowerProgCount` in the real cutoff $x$. -/
theorem sigmaPowerProgCount_mono {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (a b k : ℕ) :
    sigmaPowerProgCount x₁ a b k ≤ sigmaPowerProgCount x₂ a b k :=
  Finset.card_le_card (sigmaPowerProgSet_mono hx a b k)

/-- For $x < 1$, `sigmaPowerProgCount x a b k = 0`. -/
@[simp]
theorem sigmaPowerProgCount_of_lt_one {x : ℝ} (hx : x < 1) (a b k : ℕ) :
    sigmaPowerProgCount x a b k = 0 := by
  rw [sigmaPowerProgCount_def, sigmaPowerProgSet_of_lt_one hx, Finset.card_empty]

/-! ### Exact evaluations at $x = 100$ for modulus $7$ and $k = 2$ -/

private lemma sigma_cop2 {a b u v : ℕ} (hc : a.Coprime b)
    (ha : ArithmeticFunction.sigma 1 a = u) (hb : ArithmeticFunction.sigma 1 b = v) :
    ArithmeticFunction.sigma 1 (a * b) = u * v := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, ha, hb]

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) hp
  simpa [Finset.sum_range_succ, add_assoc] using h

private lemma not_sq_sigma {n K b : ℕ} (hσ : ArithmeticFunction.sigma 1 n = K)
    (hlo : b ^ 2 < K) (hhi : K < (b + 1) ^ 2)
    (hsq : ∃ y : ℕ, y ^ 2 = ArithmeticFunction.sigma 1 n) : False := by
  rcases hsq with ⟨y, hy⟩
  rw [hσ] at hy
  rcases le_or_gt y b with hyb | hyb
  · have : y ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hyb 2
    omega
  · have : (b + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hyb 2
    omega

/-- At $x = 100$, the unique positive integer $n \le 100$ congruent to $0 \pmod 7$ for which
$\sigma(n)$ is a perfect square is $n = 70$ ($\sigma(70) = 144 = 12^2$). -/
theorem sigmaPowerProgSet_hundred_seven_zero_two :
    sigmaPowerProgSet 100 7 0 2 = {70} := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := sigma_one_prime Nat.prime_two
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := sigma_one_prime Nat.prime_three
  have h4 : ArithmeticFunction.sigma 1 4 = 7 := by simpa using sigma_one_prime_sq Nat.prime_two
  have h5 : ArithmeticFunction.sigma 1 5 = 6 := sigma_one_prime (by decide)
  have h6 : ArithmeticFunction.sigma 1 6 = 12 := sigma_cop2 (by decide) h2 h3
  have h7 : ArithmeticFunction.sigma 1 7 = 8 := sigma_one_prime (by decide)
  have h8 : ArithmeticFunction.sigma 1 8 = 15 := by
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) Nat.prime_two
  have h9 : ArithmeticFunction.sigma 1 9 = 13 := by simpa using sigma_one_prime_sq Nat.prime_three
  have h10 : ArithmeticFunction.sigma 1 10 = 18 := sigma_cop2 (by decide) h2 h5
  have h11 : ArithmeticFunction.sigma 1 11 = 12 := sigma_one_prime (by decide)
  have h12 : ArithmeticFunction.sigma 1 12 = 28 := sigma_cop2 (by decide) h4 h3
  have h13 : ArithmeticFunction.sigma 1 13 = 14 := sigma_one_prime (by decide)
  have h49 : ArithmeticFunction.sigma 1 49 = 57 := by
    simpa using sigma_one_prime_sq (by decide : Nat.Prime 7)
  ext n
  rw [mem_sigmaPowerProgSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hn1, hnx, hmod, hsq⟩
    have hn100 : n ≤ 100 := by exact_mod_cast hnx
    rcases Nat.modEq_zero_iff_dvd.mp hmod with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hm14 : m ≤ 14 := by omega
    interval_cases m
    · exact False.elim (not_sq_sigma (b := 2) h7 (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 4)
        (sigma_cop2 (by decide) h7 h2) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 5)
        (sigma_cop2 (by decide) h7 h3) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 7)
        (sigma_cop2 (by decide) h7 h4) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 6)
        (sigma_cop2 (by decide) h7 h5) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 9)
        (sigma_cop2 (by decide) h7 h6) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 7) h49 (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 10)
        (sigma_cop2 (by decide) h7 h8) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 10)
        (sigma_cop2 (by decide) h7 h9) (by norm_num) (by norm_num) hsq)
    · rfl
    · exact False.elim (not_sq_sigma (b := 9)
        (sigma_cop2 (by decide) h7 h11) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 14)
        (sigma_cop2 (by decide) h7 h12) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 10)
        (sigma_cop2 (by decide) h7 h13) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 13)
        (sigma_cop2 (a := 2) (b := 49) (by decide) h2 h49) (by norm_num) (by norm_num) hsq)
  · rintro rfl
    refine ⟨by norm_num, by norm_num, by decide, ⟨12, ?_⟩⟩
    have h70 : ArithmeticFunction.sigma 1 70 = 8 * 18 :=
      sigma_cop2 (a := 7) (b := 10) (by decide) h7 h10
    rw [h70]; norm_num

/-- Consequently, $N(100; 7, 0, 2) = 1$ over positive integers
$\mathbb{N} = \{1, 2, 3, \ldots\}$. -/
theorem sigmaPowerProgCount_hundred_seven_zero_two :
    sigmaPowerProgCount 100 7 0 2 = 1 := by
  rw [sigmaPowerProgCount_def, sigmaPowerProgSet_hundred_seven_zero_two, Finset.card_singleton]

/-- At $x = 100$, the positive integers $n \le 100$ congruent to $1 \pmod 7$ for which $\sigma(n)$
is a perfect square are $n = 1$ ($\sigma(1) = 1 = 1^2$) and $n = 22$ ($\sigma(22) = 36 = 6^2$). -/
theorem sigmaPowerProgSet_hundred_seven_one_two :
    sigmaPowerProgSet 100 7 1 2 = {1, 22} := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := sigma_one_prime Nat.prime_two
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := sigma_one_prime Nat.prime_three
  have h4 : ArithmeticFunction.sigma 1 4 = 7 := by simpa using sigma_one_prime_sq Nat.prime_two
  have h5 : ArithmeticFunction.sigma 1 5 = 6 := sigma_one_prime (by decide)
  have h6 : ArithmeticFunction.sigma 1 6 = 12 := sigma_cop2 (by decide) h2 h3
  have h8 : ArithmeticFunction.sigma 1 8 = 15 := by
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) Nat.prime_two
  have h9 : ArithmeticFunction.sigma 1 9 = 13 := by simpa using sigma_one_prime_sq Nat.prime_three
  have h11 : ArithmeticFunction.sigma 1 11 = 12 := sigma_one_prime (by decide)
  have h13 : ArithmeticFunction.sigma 1 13 = 14 := sigma_one_prime (by decide)
  have h17 : ArithmeticFunction.sigma 1 17 = 18 := sigma_one_prime (by decide)
  have h19 : ArithmeticFunction.sigma 1 19 = 20 := sigma_one_prime (by decide)
  have h23 : ArithmeticFunction.sigma 1 23 = 24 := sigma_one_prime (by decide)
  have h25 : ArithmeticFunction.sigma 1 25 = 31 := by
    simpa using sigma_one_prime_sq (by decide : Nat.Prime 5)
  have h64 : ArithmeticFunction.sigma 1 64 = 127 := by
    simpa [Finset.sum_range_succ] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 6) Nat.prime_two
  ext n
  rw [mem_sigmaPowerProgSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn1, hnx, hmod, hsq⟩
    have hn100 : n ≤ 100 := by exact_mod_cast hnx
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
    have hn_eq : n = 7 * m + 1 := by omega
    subst hn_eq
    have hm14 : m ≤ 14 := by omega
    interval_cases m
    · exact Or.inl rfl
    · exact False.elim (not_sq_sigma (b := 3) h8 (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 4)
        (sigma_cop2 (a := 3) (b := 5) (by decide) h3 h5) (by norm_num) (by norm_num) hsq)
    · exact Or.inr rfl
    · exact False.elim (not_sq_sigma (b := 5)
        (sigma_one_prime (by decide : Nat.Prime 29)) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 9)
        (sigma_cop2 (a := 4) (b := 9) (by decide) h4 h9) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 6)
        (sigma_one_prime (by decide : Nat.Prime 43)) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 9)
        (sigma_cop2 (a := 2) (b := 25) (by decide) h2 h25) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 8)
        (sigma_cop2 (a := 3) (b := 19) (by decide) h3 h19) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 11) h64 (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 8)
        (sigma_one_prime (by decide : Nat.Prime 71)) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 12)
        (sigma_cop2 (a := 6) (b := 13) (by decide) h6 h13) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 10)
        (sigma_cop2 (a := 5) (b := 17) (by decide) h5 h17) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 12)
        (sigma_cop2 (a := 4) (b := 23) (by decide) h4 h23) (by norm_num) (by norm_num) hsq)
    · exact False.elim (not_sq_sigma (b := 12)
        (sigma_cop2 (a := 9) (b := 11) (by decide) h9 h11) (by norm_num) (by norm_num) hsq)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, by decide, ⟨1, by simp⟩⟩
    · refine ⟨by norm_num, by norm_num, by decide, ⟨6, ?_⟩⟩
      have h22 : ArithmeticFunction.sigma 1 22 = 3 * 12 :=
        sigma_cop2 (a := 2) (b := 11) (by decide) h2 h11
      rw [h22]; norm_num

/-- Consequently, $N(100; 7, 1, 2) = 2$. -/
theorem sigmaPowerProgCount_hundred_seven_one_two :
    sigmaPowerProgCount 100 7 1 2 = 2 := by
  rw [sigmaPowerProgCount_def, sigmaPowerProgSet_hundred_seven_one_two,
    Finset.card_pair (by norm_num)]

/-! ### Open problems, equivalent real characterizations, and proved implications -/

/-- Open problem asking whether for all integers $a \ge 1$, $b \ge 0$, and $k \ge 2$ there exist
infinitely many positive integers $n$ such that $\sigma(a n + b)$ is a perfect $k$-th power. -/
def ProblemQ : Prop :=
  ∀ a b k : ℕ, 1 ≤ a → 2 ≤ k →
    {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite

/-- Definitional unfolding of `ProblemQ`. -/
theorem problemQ_def :
    ProblemQ = ∀ a b k : ℕ, 1 ≤ a → 2 ≤ k →
      {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite := by rfl

/-- Equivalence characterization of `ProblemQ`. -/
@[simp, grind =]
theorem problemQ_iff :
    ProblemQ ↔ ∀ a b k : ℕ, 1 ≤ a → 2 ≤ k →
      {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)}.Infinite := by rfl

/-- Open question asking whether there exist integers $a \ge 1$, $b \ge 0$, and $k \ge 2$ such that
$\sigma(a n + b)$ is not a perfect $k$-th power for any positive integer $n$. -/
def Question1 : Prop :=
  ∃ a b k : ℕ, 1 ≤ a ∧ 2 ≤ k ∧
    ∀ n : ℕ, 1 ≤ n → ¬ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b)

/-- Definitional unfolding of `Question1`. -/
theorem question1_def :
    Question1 = ∃ a b k : ℕ, 1 ≤ a ∧ 2 ≤ k ∧
      ∀ n : ℕ, 1 ≤ n → ¬ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b) := by rfl

/-- Equivalence characterization of `Question1`. -/
@[simp, grind =]
theorem question1_iff :
    Question1 ↔ ∃ a b k : ℕ, 1 ≤ a ∧ 2 ≤ k ∧
      ∀ n : ℕ, 1 ≤ n → ¬ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (a * n + b) := by rfl

/-- By the all-or-infinitely-many progression dichotomy, a negative answer to `Question1` is
equivalent to an affirmative answer to `ProblemQ`. -/
theorem not_question1_iff_problemQ : ¬ Question1 ↔ ProblemQ := by
  rw [question1_iff, problemQ_iff]
  constructor
  · intro hnot a b k ha hk
    rcases forall_not_or_infinite_exists_pow_eq_sigma_mul_add (b := b) ha hk with hnone | hinf
    · exact False.elim (hnot ⟨a, b, k, ha, hk, hnone⟩)
    · exact hinf
  · rintro hprob ⟨a, b, k, ha, hk, hnone⟩
    obtain ⟨n, hn1, hy⟩ := (hprob a b k ha hk).nonempty
    exact hnone n hn1 hy

private lemma coe_lt_ereal_liminf_atTop_iff {f : ℝ → ℝ} {r₀ : ℝ} :
    (r₀ : EReal) < Filter.liminf (fun x : ℝ ↦ (f x : EReal)) Filter.atTop ↔
      ∃ c : ℝ, r₀ < c ∧ ∀ᶠ x : ℝ in Filter.atTop, c ≤ f x := by
  constructor
  · intro h
    rw [Filter.liminf_eq, lt_sSup_iff] at h
    obtain ⟨a, ha_ev, ha_gt⟩ := h
    induction a with
    | bot => simp at ha_gt
    | coe c =>
      exact ⟨c, EReal.coe_lt_coe_iff.mp ha_gt,
        ha_ev.mono fun x hx ↦ EReal.coe_le_coe_iff.mp hx⟩
    | top =>
      obtain ⟨x, hx⟩ := ha_ev.exists
      exact absurd (top_le_iff.mp hx) (EReal.coe_ne_top _)
  · rintro ⟨c, hrc, hc_ev⟩
    rw [Filter.liminf_eq]
    exact (EReal.coe_lt_coe_iff.mpr hrc).trans_le
      (le_sSup (hc_ev.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr hx))

private lemma coe_lt_ereal_limsup_atTop_iff {f : ℝ → ℝ} {r₀ : ℝ} :
    (r₀ : EReal) < Filter.limsup (fun x : ℝ ↦ (f x : EReal)) Filter.atTop ↔
      ∃ c : ℝ, r₀ < c ∧ ∃ᶠ x : ℝ in Filter.atTop, c ≤ f x := by
  constructor
  · intro h
    have hc : ∃ c : ℝ, r₀ < c ∧
        (c : EReal) < Filter.limsup (fun x : ℝ ↦ (f x : EReal)) Filter.atTop := by
      generalize Filter.limsup (fun x : ℝ ↦ (f x : EReal)) Filter.atTop = L at h ⊢
      induction L with
      | bot => exact absurd h not_lt_bot
      | coe r =>
        have hr : r₀ < r := EReal.coe_lt_coe_iff.mp h
        exact ⟨(r₀ + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top =>
        exact ⟨r₀ + 1, by linarith, EReal.coe_lt_top _⟩
    obtain ⟨c, hrc, hcL⟩ := hc
    refine ⟨c, hrc, ?_⟩
    by_contra hfreq
    rw [Filter.not_frequently] at hfreq
    have hev : ∀ᶠ x : ℝ in Filter.atTop, (f x : EReal) ≤ (c : EReal) :=
      hfreq.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_of_not_ge hx)
    have hle : Filter.limsup (fun x : ℝ ↦ (f x : EReal)) Filter.atTop ≤ (c : EReal) := sInf_le hev
    exact not_lt_of_ge hle hcL
  · rintro ⟨c, hrc, hfreq⟩
    have hle : (c : EReal) ≤ Filter.limsup (fun x : ℝ ↦ (f x : EReal)) Filter.atTop :=
      Filter.le_limsup_of_frequently_le' (hfreq.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr hx)
    exact (EReal.coe_lt_coe_iff.mpr hrc).trans_le hle

/-- Open question asking whether for all $a \ge 1$, $0 \le b_1, b_2 < a$, and $k \ge 2$ such that
both residue classes eventually contain $k$-th power values of $\sigma$, the limit inferior of
$N(x; a, b_1, k) / N(x; a, b_2, k)$ as $x \to \infty$ (valued in $\overline{\mathbb{R}}$) is
strictly positive. -/
def Question2 : Prop :=
  ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
    (∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k) →
      (0 : EReal) < Filter.liminf
        (fun x : ℝ ↦
          (((sigmaPowerProgCount x a b₁ k : ℝ) /
            (sigmaPowerProgCount x a b₂ k : ℝ) : ℝ) : EReal))
        Filter.atTop

/-- Definitional unfolding of `Question2`. -/
theorem question2_def :
    Question2 = ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
      (∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k) →
        (0 : EReal) < Filter.liminf
          (fun x : ℝ ↦
            (((sigmaPowerProgCount x a b₁ k : ℝ) /
              (sigmaPowerProgCount x a b₂ k : ℝ) : ℝ) : EReal))
          Filter.atTop := by rfl

/-- Equivalence characterization of `Question2`. -/
@[simp, grind =]
theorem question2_iff :
    Question2 ↔ ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
      (∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k) →
        (0 : EReal) < Filter.liminf
          (fun x : ℝ ↦
            (((sigmaPowerProgCount x a b₁ k : ℝ) /
              (sigmaPowerProgCount x a b₂ k : ℝ) : ℝ) : EReal))
          Filter.atTop := by rfl

/-- Real eventual lower-bound characterization of `Question2`, free of extended-real coercions. -/
theorem question2_iff_exists_pos_eventually :
    Question2 ↔
      ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
        (∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k) →
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
            c ≤ (sigmaPowerProgCount x a b₁ k : ℝ) / (sigmaPowerProgCount x a b₂ k : ℝ) := by
  rw [question2_iff]
  refine forall_congr' fun a ↦ forall_congr' fun b₁ ↦ forall_congr' fun b₂ ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simpa using coe_lt_ereal_liminf_atTop_iff (r₀ := 0)

/-- Open question asking whether for all $a \ge 1$, $0 \le b_1, b_2 < a$, and $k \ge 2$, both
counts $N(x; a, b_1, k)$ and $N(x; a, b_2, k)$ become positive at some $x$ and the ratio
$N(y; a, b_1, k) / N(y; a, b_2, k)$ tends to $1$ as $y \to \infty$. -/
def Question3 : Prop :=
  ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
    ∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k ∧
      Filter.Tendsto
        (fun y : ℝ ↦ (sigmaPowerProgCount y a b₁ k : ℝ) / (sigmaPowerProgCount y a b₂ k : ℝ))
        Filter.atTop (nhds 1)

/-- Definitional unfolding of `Question3`. -/
theorem question3_def :
    Question3 = ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
      ∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k ∧
        Filter.Tendsto
          (fun y : ℝ ↦ (sigmaPowerProgCount y a b₁ k : ℝ) / (sigmaPowerProgCount y a b₂ k : ℝ))
          Filter.atTop (nhds 1) := by rfl

/-- Equivalence characterization of `Question3`. -/
@[simp, grind =]
theorem question3_iff :
    Question3 ↔ ∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
      ∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k ∧
        Filter.Tendsto
          (fun y : ℝ ↦ (sigmaPowerProgCount y a b₁ k : ℝ) / (sigmaPowerProgCount y a b₂ k : ℝ))
          Filter.atTop (nhds 1) := by rfl

/-- Open question asking whether $\limsup_{x \to \infty} N(x; 7, 0, 2) / N(x; 7, 1, 2) > 1$ in
$\overline{\mathbb{R}}$. -/
def Question4 : Prop :=
  (1 : EReal) < Filter.limsup
    (fun x : ℝ ↦
      (((sigmaPowerProgCount x 7 0 2 : ℝ) /
        (sigmaPowerProgCount x 7 1 2 : ℝ) : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `Question4`. -/
theorem question4_def :
    Question4 = ((1 : EReal) < Filter.limsup
      (fun x : ℝ ↦
        (((sigmaPowerProgCount x 7 0 2 : ℝ) /
          (sigmaPowerProgCount x 7 1 2 : ℝ) : ℝ) : EReal))
      Filter.atTop) := by rfl

/-- Equivalence characterization of `Question4`. -/
@[simp, grind =]
theorem question4_iff :
    Question4 ↔ (1 : EReal) < Filter.limsup
      (fun x : ℝ ↦
        (((sigmaPowerProgCount x 7 0 2 : ℝ) /
          (sigmaPowerProgCount x 7 1 2 : ℝ) : ℝ) : EReal))
      Filter.atTop := by rfl

/-- Real cofinal-bound characterization of `Question4`: the extended-real limit superior exceeds
$1$ if and only if there exists a real constant $c > 1$ exceeded by $N(x; 7, 0, 2) / N(x; 7, 1, 2)$
frequently as $x \to \infty$. -/
theorem question4_iff_exists_gt_one_frequently :
    Question4 ↔
      ∃ c : ℝ, 1 < c ∧ ∃ᶠ x : ℝ in Filter.atTop,
        c ≤ (sigmaPowerProgCount x 7 0 2 : ℝ) / (sigmaPowerProgCount x 7 1 2 : ℝ) := by
  rw [question4_iff]
  simpa using coe_lt_ereal_limsup_atTop_iff (r₀ := 1)

/-- If `Question4` holds, then even the conditional equidistribution statement (restricted to
residue pairs that both eventually occur) is false, since both $0 \bmod 7$ and $1 \bmod 7$ already
have positive square-$\sigma$ counts at $x = 100$. -/
theorem not_conditional_question3_of_question4 (h : Question4) :
    ¬ (∀ a b₁ b₂ k : ℕ, 1 ≤ a → b₁ < a → b₂ < a → 2 ≤ k →
        (∃ x : ℝ, 0 < sigmaPowerProgCount x a b₁ k ∧ 0 < sigmaPowerProgCount x a b₂ k) →
          Filter.Tendsto
            (fun y : ℝ ↦ (sigmaPowerProgCount y a b₁ k : ℝ) / (sigmaPowerProgCount y a b₂ k : ℝ))
            Filter.atTop (nhds 1)) := by
  obtain ⟨c, hc1, hfreq⟩ := question4_iff_exists_gt_one_frequently.mp h
  intro hcond
  have hex : ∃ x : ℝ, 0 < sigmaPowerProgCount x 7 0 2 ∧ 0 < sigmaPowerProgCount x 7 1 2 := by
    refine ⟨100, ?_, ?_⟩
    · rw [sigmaPowerProgCount_hundred_seven_zero_two]; norm_num
    · rw [sigmaPowerProgCount_hundred_seven_one_two]; norm_num
  have htend := hcond 7 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hex
  have hev_lt : ∀ᶠ x : ℝ in Filter.atTop,
      (sigmaPowerProgCount x 7 0 2 : ℝ) / (sigmaPowerProgCount x 7 1 2 : ℝ) < c :=
    htend.eventually (gt_mem_nhds hc1)
  exact hfreq.and_eventually hev_lt |>.exists |> fun ⟨_, hge, hlt⟩ ↦ not_lt_of_ge hge hlt

/-- An affirmative answer to `Question4` implies a negative answer to `Question3`. -/
theorem not_question3_of_question4 (h : Question4) : ¬ Question3 := by
  intro hq3
  rw [question3_iff] at hq3
  refine not_conditional_question3_of_question4 h fun a b₁ b₂ k ha hb₁ hb₂ hk _ ↦ ?_
  obtain ⟨_, _, _, htend⟩ := hq3 a b₁ b₂ k ha hb₁ hb₂ hk
  exact htend

/-- Open question predicate parameterized by a polynomial $p \in \mathbb{N}[X]$ and an exponent
$k$: infinitely many positive integers $n \ge 1$ satisfy that $\sigma(p(n))$ is a perfect $k$-th
power. -/
def Question5For (p : Polynomial ℕ) (k : ℕ) : Prop :=
  {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (p.eval n)}.Infinite

/-- Definitional unfolding of `Question5For`. -/
theorem question5For_def (p : Polynomial ℕ) (k : ℕ) :
    Question5For p k =
      {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (p.eval n)}.Infinite := by rfl

/-- Equivalence characterization of `Question5For`. -/
@[simp, grind =]
theorem question5For_iff (p : Polynomial ℕ) (k : ℕ) :
    Question5For p k ↔
      {n : ℕ | 1 ≤ n ∧ ∃ y : ℕ, y ^ k = ArithmeticFunction.sigma 1 (p.eval n)}.Infinite := by rfl

/-- Unconditional linear family for `Question5For`: for every $a \ge 1$ and $k \ge 2$, the
polynomial $p(X) = a X + 1$ satisfies `Question5For (C a * X + 1) k`. -/
theorem question5For_mul_X_add_one {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    Question5For (Polynomial.C a * Polynomial.X + 1) k := by
  rw [question5For_iff]
  have hinf :=
    infinite_nat_exists_pow_eq_sigma_mul_add ha (Nat.coprime_one_right a) hk (by simp)
  simpa using hinf

/-- Constant-polynomial counterexample to `Question5For`: for every $k \ge 2$, the constant
polynomial $p(X) = 2$ has $\sigma(p(n)) = \sigma(2) = 3$, which is never a perfect $k$-th power, so
`Question5For (C 2) k` is false. -/
theorem not_question5For_const_two {k : ℕ} (hk : 2 ≤ k) :
    ¬ Question5For (Polynomial.C 2) k := by
  intro hq
  rw [question5For_iff] at hq
  obtain ⟨n, ⟨_, y, hy⟩⟩ := hq.nonempty
  rw [Polynomial.eval_C, sigma_one_prime Nat.prime_two] at hy
  rcases le_or_gt y 1 with hy1 | hy2
  · have hle : y ^ k ≤ 1 := (Nat.pow_le_pow_left hy1 k).trans_eq (one_pow k)
    omega
  · have hge : 4 ≤ y ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        _ ≤ y ^ k := Nat.pow_le_pow_left (by omega) k
    omega

end Papers.arxiv_2201_06939

end
