module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16469.Defs
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Three-Square Criterion and Binary Automaton for $\Theta(n)$

This module formalizes Section 2 of Rob Burns, *Factorials and Legendre's three-square theorem: II*
(`arXiv:2203.16469`).

## Main declarations

- `Papers.arxiv_2203_16469.oddPartFactorial`,
  `Papers.arxiv_2203_16469.oddPartFactorial_mod_eight`,
  `Papers.arxiv_2203_16469.factorial_mod_eight_representation`:
  the odd part $Z(n) = n! / 2^{\gamma(n)}$ and the congruence
  $Z(n) \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod{8}$.
- `Papers.arxiv_2203_16469.not_isSumThreeSquares_factorial_iff`,
  `Papers.arxiv_2203_16469.mem_sbar_iff_parity`,
  `Papers.arxiv_2203_16469.mem_sbar_iff_Theta`:
  characterization of $\bar{S}$ via parities of $\gamma, \alpha_3, \alpha_5$ and
  $\Theta(n) = (0, 0, 1)$.
- `Papers.arxiv_2203_16469.ThetaState`, `Papers.arxiv_2203_16469.thetaStep`,
  `Papers.arxiv_2203_16469.thetaOutput`, `Papers.arxiv_2203_16469.thetaDFAO`,
  `Papers.arxiv_2203_16469.gammaDFA`, `Papers.arxiv_2203_16469.alpha3DFA`,
  `Papers.arxiv_2203_16469.alpha5DFA`, `Papers.arxiv_2203_16469.factDFA`,
  `Papers.arxiv_2203_16469.thetaDFAO_output_eval`,
  `Papers.arxiv_2203_16469.isAutomatic_Theta`, `Papers.arxiv_2203_16469.isAutomatic_SBar`:
  explicit 35-state LSD-2 DFAO computing $\Theta(n)$ and component DFAs accepting
  $\gamma \equiv 0$, $\alpha_3 \equiv 0$, $\alpha_5 \equiv 0 \pmod{2}$, and $\bar{S}$,
  establishing $2$-automaticity.

## Source correspondence

- `factorial-Part2.tex`:
  - : `factorial_mod_eight_representation`, `oddPartFactorial_mod_eight`.
  - Corollary following : `not_isSumThreeSquares_factorial_iff`,
    `mem_sbar_iff_parity`, `mem_sbar_iff_Theta`.
  - , , , :
    `gammaDFA`, `alpha3DFA`, `alpha5DFA`, `thetaDFAO`, `factDFA`, `isAutomatic_Theta`,
    `isAutomatic_SBar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Odd part of $n!$ modulo $8$ and three-square characterization -/

section ModEightCriterion

/-- The odd part $Z(n) = n! / 2^{\gamma(n)}$ of $n!$. -/
def oddPartFactorial (n : ℕ) : ℕ :=
  Nat.divMaxPow n.factorial 2

/-- Defining formula for `oddPartFactorial`. -/
theorem oddPartFactorial_def (n : ℕ) : oddPartFactorial n = Nat.divMaxPow n.factorial 2 := by
  rfl

/-- Factorization $n! = 2^{\gamma(n)} \cdot Z(n)$. -/
theorem two_pow_gamma_mul_oddPartFactorial (n : ℕ) :
    2 ^ gamma n * oddPartFactorial n = n.factorial := by
  rw [gamma_def, oddPartFactorial_def, mul_comm]
  exact Nat.divMaxPow_mul_pow_padicValNat 2 n.factorial

/-- The odd part $Z(n)$ is always odd. -/
theorem odd_oddPartFactorial (n : ℕ) : Odd (oddPartFactorial n) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hnotdvd : ¬ 2 ∣ oddPartFactorial n := by
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hpow : 2 ^ (gamma n + 1) ∣ n.factorial := by
      refine ⟨q, ?_⟩
      rw [← two_pow_gamma_mul_oddPartFactorial n, hq]
      ring
    have hle : gamma n + 1 ≤ multiplicity 2 n.factorial :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mp hpow
    rw [gamma_def, Nat.padicValNat_def] at hle
    omega
  rw [Nat.odd_iff]
  omega

/-- Value of `oddPartFactorial` at `0`. -/
@[simp, grind =]
theorem oddPartFactorial_zero : oddPartFactorial 0 = 1 := by
  have h := two_pow_gamma_mul_oddPartFactorial 0
  simpa using h

private lemma factorial_split_even_odd (n : ℕ) :
    n.factorial =
      2 ^ (n / 2) * (n / 2).factorial * ∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.factorial_succ, ih]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m + 1) / 2 = m := by omega
        have h2 : (m + m) / 2 = m := by omega
        have h3 : (m + m + 1 + 1) / 2 = m + 1 := by omega
        rw [h1, h2, h3, Finset.prod_range_succ]
        ring
      · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
        rw [h1, h2, h3, Nat.factorial_succ, pow_succ]
        ring

private lemma oddPartFactorial_step (n : ℕ) :
    oddPartFactorial n =
      oddPartFactorial (n / 2) * ∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1) := by
  have hpos : 0 < 2 ^ gamma n := Nat.two_pow_pos (gamma n)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [two_pow_gamma_mul_oddPartFactorial n, factorial_split_even_odd n,
    gamma_eq_div_two_add n, pow_add]
  have hhalf := two_pow_gamma_mul_oddPartFactorial (n / 2)
  calc
    2 ^ (n / 2) * (n / 2).factorial * ∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1)
      = 2 ^ (n / 2) * (2 ^ gamma (n / 2) * oddPartFactorial (n / 2)) *
          ∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1) := by rw [hhalf]
    _ = 2 ^ (n / 2) * 2 ^ gamma (n / 2) *
          (oddPartFactorial (n / 2) * ∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1)) := by ring

private lemma zmod8_two_mul_four_mul_add (m c : ℕ) :
    ((2 * (4 * m + c) + 1 : ℕ) : ZMod 8) = ((2 * c + 1 : ℕ) : ZMod 8) := by
  have h8 : ((8 : ℕ) : ZMod 8) = 0 := by decide
  have heq : 2 * (4 * m + c) + 1 = 8 * m + (2 * c + 1) := by ring
  rw [heq, Nat.cast_add, Nat.cast_mul, h8, zero_mul, zero_add]

private lemma zmod8_two_mul_four_mul (m : ℕ) :
    ((2 * (4 * m) + 1 : ℕ) : ZMod 8) = 1 := by
  simpa using zmod8_two_mul_four_mul_add m 0

private lemma prod_odd_mod_eight_four (m : ℕ) :
    (∏ j ∈ Finset.range (4 * m), ((2 * j + 1 : ℕ) : ZMod 8)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : 4 * (m + 1) = 4 * m + 4 := by ring
      rw [hsplit, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, ih, one_mul,
        zmod8_two_mul_four_mul m, zmod8_two_mul_four_mul_add m 1,
        zmod8_two_mul_four_mul_add m 2, zmod8_two_mul_four_mul_add m 3]
      decide

private lemma prod_odd_range_mod_eight (n : ℕ) :
    ((∏ j ∈ Finset.range ((n + 1) / 2), (2 * j + 1) : ℕ) : ZMod 8) =
      (3 : ZMod 8) ^ (if n % 8 = 3 ∨ n % 8 = 4 then 1 else 0) *
        (-1 : ZMod 8) ^ (if n % 8 = 5 ∨ n % 8 = 6 then 1 else 0) := by
  rw [Nat.cast_prod]
  let q := n / 8
  let r := n % 8
  have hrlt : r < 8 := Nat.mod_lt n (by decide)
  have hdiv : (n + 1) / 2 = 4 * q + (r + 1) / 2 := by omega
  rw [hdiv]
  change (∏ j ∈ Finset.range (4 * q + (r + 1) / 2), ((2 * j + 1 : ℕ) : ZMod 8)) =
    (3 : ZMod 8) ^ (if r = 3 ∨ r = 4 then 1 else 0) *
      (-1 : ZMod 8) ^ (if r = 5 ∨ r = 6 then 1 else 0)
  interval_cases r
  · rw [show (0 + 1) / 2 = 0 from rfl, add_zero, prod_odd_mod_eight_four]
    decide
  · rw [show (1 + 1) / 2 = 1 from rfl, Finset.prod_range_succ, prod_odd_mod_eight_four,
      one_mul, zmod8_two_mul_four_mul q]
    decide
  · rw [show (2 + 1) / 2 = 1 from rfl, Finset.prod_range_succ, prod_odd_mod_eight_four,
      one_mul, zmod8_two_mul_four_mul q]
    decide
  · rw [show (3 + 1) / 2 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      prod_odd_mod_eight_four, one_mul, zmod8_two_mul_four_mul q,
      zmod8_two_mul_four_mul_add q 1]
    decide
  · rw [show (4 + 1) / 2 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      prod_odd_mod_eight_four, one_mul, zmod8_two_mul_four_mul q,
      zmod8_two_mul_four_mul_add q 1]
    decide
  · rw [show (5 + 1) / 2 = 3 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, prod_odd_mod_eight_four, one_mul, zmod8_two_mul_four_mul q,
      zmod8_two_mul_four_mul_add q 1, zmod8_two_mul_four_mul_add q 2]
    decide
  · rw [show (6 + 1) / 2 = 3 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, prod_odd_mod_eight_four, one_mul, zmod8_two_mul_four_mul q,
      zmod8_two_mul_four_mul_add q 1, zmod8_two_mul_four_mul_add q 2]
    decide
  · rw [show (7 + 1) / 2 = 4 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, prod_odd_mod_eight_four, one_mul,
      zmod8_two_mul_four_mul q, zmod8_two_mul_four_mul_add q 1,
      zmod8_two_mul_four_mul_add q 2, zmod8_two_mul_four_mul_add q 3]
    decide

/-- Exact congruence for the odd part of $n!$ modulo $8$:
$Z(n) \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod{8}$. -/
theorem oddPartFactorial_mod_eight (n : ℕ) :
    (oddPartFactorial n : ZMod 8) = 3 ^ alpha3 n * (-1) ^ alpha5 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := by omega
      rw [oddPartFactorial_step, Nat.cast_mul, ih _ hlt, prod_odd_range_mod_eight,
        alpha3_eq_div_two_add (m + 1), alpha5_eq_div_two_add (m + 1), pow_add, pow_add]
      ring

/-- Representation of $n!$ as $2^{\gamma(n)} Z$ with
$Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod{8}$. -/
theorem factorial_mod_eight_representation (n : ℕ) :
    ∃ Z : ℕ, n.factorial = 2 ^ gamma n * Z ∧
      (Z : ZMod 8) = 3 ^ alpha3 n * (-1) ^ alpha5 n :=
  ⟨oddPartFactorial n, (two_pow_gamma_mul_oddPartFactorial n).symm, oddPartFactorial_mod_eight n⟩

private lemma zmod8_three_pow_mul_neg_one_pow_eq_seven (a b : ℕ) :
    ((3 : ZMod 8) ^ a * (-1 : ZMod 8) ^ b = 7) ↔ Even a ∧ Odd b := by
  have h3sq : (3 : ZMod 8) ^ 2 = 1 := by decide
  have hm1sq : (-1 : ZMod 8) ^ 2 = 1 := by decide
  have ha : (3 : ZMod 8) ^ a = (3 : ZMod 8) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, h3sq, one_pow, one_mul]
  have hb : (-1 : ZMod 8) ^ b = (-1 : ZMod 8) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, hm1sq, one_pow, one_mul]
  rw [ha, hb, Nat.even_iff, Nat.odd_iff]
  have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
  interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide

private lemma two_pow_mul_odd_isThreeSquareExceptional_iff {g Z : ℕ} (hZ : Odd Z) :
    (2 ^ g * Z).IsThreeSquareExceptional ↔ Even g ∧ Z % 8 = 7 := by
  rw [Nat.isThreeSquareExceptional_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, l, heq⟩
    have h4 : 4 ^ k = 2 ^ (2 * k) := by
      rw [pow_mul]
      norm_num
    rw [h4] at heq
    have hZne : Z ≠ 0 := by rcases hZ with ⟨t, rfl⟩; omega
    have hZnot2 : ¬ 2 ∣ Z := by rcases hZ with ⟨t, rfl⟩; omega
    have hv1 : padicValNat 2 (2 ^ g * Z) = g := by
      rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hZne g,
        ← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_not_dvd hZnot2]
      simp
    have hv2 : padicValNat 2 (2 ^ (2 * k) * (8 * l + 7)) = 2 * k := by
      rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) (by omega) (2 * k),
        ← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_not_dvd (by omega)]
      simp
    have hgk : g = 2 * k := by
      rw [← hv1, heq, hv2]
    subst hgk
    have hZeq : Z = 8 * l + 7 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * k)) heq
    exact ⟨⟨k, by omega⟩, by omega⟩
  · rintro ⟨⟨k, hk⟩, hZ7⟩
    refine ⟨k, Z / 8, ?_⟩
    have h4 : 4 ^ k = 2 ^ (k + k) := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hk, h4]
    congr 1
    omega

/-- $n!$ cannot be written as a sum of three squares if and only if $\gamma(n)$ and $\alpha_3(n)$
are even and $\alpha_5(n)$ is odd. -/
theorem not_isSumThreeSquares_factorial_iff (n : ℕ) :
    ¬ n.factorial.IsSumThreeSquares ↔ Even (gamma n) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  rw [Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional, not_not,
    ← two_pow_gamma_mul_oddPartFactorial n,
    two_pow_mul_odd_isThreeSquareExceptional_iff (odd_oddPartFactorial n)]
  have hmod : oddPartFactorial n % 8 = 7 ↔ (oddPartFactorial n : ZMod 8) = 7 := by
    rw [← ZMod.val_natCast (n := 8) (a := oddPartFactorial n)]
    refine ⟨fun h ↦ by
      have : ((oddPartFactorial n : ZMod 8).val : ZMod 8) = (7 : ZMod 8) := by
        rw [h]
        rfl
      simpa using this, fun h ↦ by
      rw [h]
      rfl⟩
  rw [hmod, oddPartFactorial_mod_eight n, zmod8_three_pow_mul_neg_one_pow_eq_seven]

/-- Membership in $\bar{S}$ holds if and only if $\gamma(n)$ and $\alpha_3(n)$ are even and
$\alpha_5(n)$ is odd. -/
theorem mem_sbar_iff_parity (n : ℕ) :
    n ∈ SBar ↔ Even (gamma n) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  rw [mem_SBar_iff]
  exact not_isSumThreeSquares_factorial_iff n

private lemma natCast_zmod2_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod2_eq_one_iff (k : ℕ) : (k : ZMod 2) = 1 ↔ Odd k := by
  rw [Nat.odd_iff]
  have h2 : k % 2 < 2 := Nat.mod_lt k (by decide)
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hcast : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add]
  rw [hcast]
  interval_cases (k % 2) <;> decide

/-- Membership in $\bar{S}$ is equivalent to $\Theta(n) = (0, 0, 1)$. -/
theorem mem_sbar_iff_Theta (n : ℕ) : n ∈ SBar ↔ Theta n = (0, 0, 1) := by
  rw [mem_sbar_iff_parity, Theta_def, Prod.mk.injEq, Prod.mk.injEq,
    natCast_zmod2_eq_zero_iff, natCast_zmod2_eq_zero_iff, natCast_zmod2_eq_one_iff]

/-- The counting function $\bar{S}(n)$ coincides with the fiber count $\bar{S}_{(0,0,1)}(n)$. -/
theorem sbarCount_eq_sbarTripleCount (n : ℕ) : sbarCount n = sbarTripleCount (0, 0, 1) n := by
  rw [sbarCount_def, sbarTripleCount_def]
  congr 1
  exact Finset.filter_congr fun r _ ↦ mem_sbar_iff_Theta r

/-- The interval count $\bar{S}(m, n)$ coincides with $\bar{S}_{(0,0,1)}(m, n)$. -/
theorem sbarIntervalCount_eq_sbarTripleIntervalCount (m n : ℕ) :
    sbarIntervalCount m n = sbarTripleIntervalCount (0, 0, 1) m n := by
  rw [sbarIntervalCount_def, sbarTripleIntervalCount_def]
  congr 1
  exact Finset.filter_congr fun r _ ↦ mem_sbar_iff_Theta r

end ModEightCriterion

/-! ### Explicit LSD-2 automata for $\Theta$, $\gamma$, $\alpha_3$, $\alpha_5$, and $\bar{S}$ -/

section Automata

/-- The 35 states of the LSD-2 deterministic finite automaton with output computing $\Theta(n)$:
the initial empty state, two 1-bit states, and $32$ states tracking the last two bits and running
parities of $(\gamma, \alpha_3, \alpha_5)$. -/
inductive ThetaState : Type
  | empty
  | one (a0 : Bool)
  | geTwo (p2 p1 g a3 a5 : Bool)
  deriving DecidableEq

/-- Canonical equivalence `ThetaState ≃ Option (Bool ⊕ (Bool × Bool × Bool × Bool × Bool))`
showing `ThetaState` is finite of cardinality `35`. -/
def thetaStateEquiv :
    ThetaState ≃ Option (Bool ⊕ (Bool × Bool × Bool × Bool × Bool)) where
  toFun
    | .empty => none
    | .one a0 => some (Sum.inl a0)
    | .geTwo p2 p1 g a3 a5 => some (Sum.inr (p2, p1, g, a3, a5))
  invFun
    | none => .empty
    | some (Sum.inl a0) => .one a0
    | some (Sum.inr (p2, p1, g, a3, a5)) => .geTwo p2 p1 g a3 a5
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with _ | (a | ⟨p2, p1, g, a3, a5⟩) <;> rfl

/-- `Fintype` instance on `ThetaState`. -/
instance instFintypeThetaState : Fintype ThetaState :=
  Fintype.ofEquiv _ thetaStateEquiv.symm

/-- `ThetaState` has exactly 35 states. -/
theorem card_thetaState : Fintype.card ThetaState = 35 := by
  rw [Fintype.card_congr thetaStateEquiv]
  decide

/-- Conversion of a Boolean parity to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Defining formula for `boolToZMod2`. -/
theorem boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := by
  rfl

/-- Transition function of the LSD-2 automaton for $\Theta$. -/
def thetaStep (s : ThetaState) (b : Fin 2) : ThetaState :=
  let bb := b.val == 1
  match s with
  | .empty => .one bb
  | .one a0 => .geTwo a0 bb bb false false
  | .geTwo p2 p1 g a3 a5 =>
      let win := p2.toNat + 2 * p1.toNat + 4 * b.val
      .geTwo p1 bb (xor g bb) (xor a3 (win == 3 || win == 4)) (xor a5 (win == 5 || win == 6))

/-- Step formula for `thetaStep` on `.empty`. -/
@[simp, grind =]
theorem thetaStep_empty (b : Fin 2) : thetaStep .empty b = .one (b.val == 1) := by
  rfl

/-- Step formula for `thetaStep` on `.one`. -/
@[simp, grind =]
theorem thetaStep_one (a0 : Bool) (b : Fin 2) :
    thetaStep (.one a0) b = .geTwo a0 (b.val == 1) (b.val == 1) false false := by
  rfl

/-- Step formula for `thetaStep` on `.geTwo`. -/
@[simp, grind =]
theorem thetaStep_geTwo (p2 p1 g a3 a5 : Bool) (b : Fin 2) :
    thetaStep (.geTwo p2 p1 g a3 a5) b =
      let bb := b.val == 1
      let win := p2.toNat + 2 * p1.toNat + 4 * b.val
      .geTwo p1 bb (xor g bb) (xor a3 (win == 3 || win == 4))
        (xor a5 (win == 5 || win == 6)) := by
  rfl

/-- Output map of the LSD-2 automaton for $\Theta$. -/
def thetaOutput : ThetaState → ZMod 2 × ZMod 2 × ZMod 2
  | .empty => (0, 0, 0)
  | .one _ => (0, 0, 0)
  | .geTwo p2 p1 g a3 a5 =>
      (boolToZMod2 g, boolToZMod2 (xor a3 (p2 && p1)), boolToZMod2 a5)

/-- Output formula on `.empty`. -/
@[simp, grind =]
theorem thetaOutput_empty : thetaOutput .empty = (0, 0, 0) := by
  rfl

/-- Output formula on `.one`. -/
@[simp, grind =]
theorem thetaOutput_one (a0 : Bool) : thetaOutput (.one a0) = (0, 0, 0) := by
  rfl

/-- Output formula on `.geTwo`. -/
@[simp, grind =]
theorem thetaOutput_geTwo (p2 p1 g a3 a5 : Bool) :
    thetaOutput (.geTwo p2 p1 g a3 a5) =
      (boolToZMod2 g, boolToZMod2 (xor a3 (p2 && p1)), boolToZMod2 a5) := by
  rfl

/-- The 35-state LSD-2 DFAO computing $\Theta(n) \in (\mathbb{Z}/2\mathbb{Z})^3$. -/
def thetaDFAO : TauCeti.DFAO (Fin 2) ThetaState (ZMod 2 × ZMod 2 × ZMod 2) where
  step := thetaStep
  start := .empty
  output := thetaOutput

/-- Defining formula for `thetaDFAO`. -/
theorem thetaDFAO_def :
    thetaDFAO = { step := thetaStep, start := .empty, output := thetaOutput } := by
  rfl

/-- Step map of `thetaDFAO`. -/
@[simp, grind =]
theorem thetaDFAO_step (s : ThetaState) (b : Fin 2) : thetaDFAO.step s b = thetaStep s b := by
  rfl

/-- Start state of `thetaDFAO`. -/
@[simp, grind =]
theorem thetaDFAO_start : thetaDFAO.start = .empty := by
  rfl

/-- Output map of `thetaDFAO`. -/
@[simp, grind =]
theorem thetaDFAO_output (s : ThetaState) : thetaDFAO.output s = thetaOutput s := by
  rfl

/-- LSD-2 DFA accepting binary representations of $n$ with $\gamma(n)$ even. -/
def gammaDFA : DFA (Fin 2) ThetaState :=
  thetaDFAO.toDFA {t | t.1 = 0}

/-- LSD-2 DFA accepting binary representations of $n$ with $\alpha_3(n)$ even. -/
def alpha3DFA : DFA (Fin 2) ThetaState :=
  thetaDFAO.toDFA {t | t.2.1 = 0}

/-- LSD-2 DFA accepting binary representations of $n$ with $\alpha_5(n)$ even. -/
def alpha5DFA : DFA (Fin 2) ThetaState :=
  thetaDFAO.toDFA {t | t.2.2 = 0}

/-- LSD-2 DFA accepting binary representations of $n \in \bar{S}$. -/
def factDFA : DFA (Fin 2) ThetaState :=
  thetaDFAO.toDFA {(0, 0, 1)}

/-- Any bit word of length at least $2$ leads `thetaDFAO` to a `.geTwo` state. -/
theorem exists_thetaDFAO_eval_geTwo {w : List (Fin 2)} (hw : 2 ≤ w.length) :
    ∃ p2 p1 g a3 a5, thetaDFAO.eval w = .geTwo p2 p1 g a3 a5 := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w b ih =>
      rw [thetaDFAO.eval_append_singleton, thetaDFAO_step]
      have hlen : w.length + 1 ≥ 2 := by simpa using hw
      by_cases hw2 : 2 ≤ w.length
      · obtain ⟨p2, p1, g, a3, a5, hs⟩ := ih hw2
        rw [hs, thetaStep_geTwo]
        exact ⟨_, _, _, _, _, rfl⟩
      · have hw1 : w.length = 1 := by omega
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw1
        subst ha
        rw [thetaDFAO.eval_singleton, thetaDFAO_start, thetaDFAO_step, thetaStep_empty,
          thetaStep_one]
        exact ⟨_, _, _, _, _, rfl⟩

private def alpha3Below (n m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ bitWindow3 n k = 3 ∨ bitWindow3 n k = 4)).card

private def alpha5Below (n m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ bitWindow3 n k = 5 ∨ bitWindow3 n k = 6)).card

private lemma ofDigits_fin2_lt (w : List (Fin 2)) :
    Nat.ofDigits 2 (w.map Fin.val) < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
      have ha : a.val < 2 := a.isLt
      omega

private lemma ofDigits_fin2_append_singleton (w : List (Fin 2)) (b : Fin 2) :
    Nat.ofDigits 2 ((w ++ [b]).map Fin.val) =
      b.val * 2 ^ w.length + Nat.ofDigits 2 (w.map Fin.val) := by
  rw [List.map_append, Nat.ofDigits_append]
  simp only [List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero,
    List.length_map]
  ring

private lemma bitWindow3_add_high_bit {n k j : ℕ} (hj : j + 2 < k) (b : ℕ) :
    bitWindow3 (b * 2 ^ k + n) j = bitWindow3 n j := by
  rw [bitWindow3_eq_div_mod_eight, bitWindow3_eq_div_mod_eight]
  have hpow : 2 ^ k = 2 ^ j * (8 * 2 ^ (k - j - 3)) := by
    have : k = j + 3 + (k - j - 3) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    ring
  rw [hpow,
    show b * (2 ^ j * (8 * 2 ^ (k - j - 3))) = 2 ^ j * (8 * (b * 2 ^ (k - j - 3))) by ring,
    Nat.mul_add_div (Nat.two_pow_pos j), Nat.mul_add_mod]

private lemma bitWindow3_boundary {n m : ℕ} (hn : n < 2 ^ (m + 2)) (b : Fin 2) :
    bitWindow3 (b.val * 2 ^ (m + 2) + n) m =
      (n / 2 ^ m) % 2 + 2 * ((n / 2 ^ (m + 1)) % 2) + 4 * b.val := by
  rw [bitWindow3_eq_div_mod_eight]
  have hpow : 2 ^ (m + 2) = 2 ^ m * 4 := by
    rw [pow_add]
    norm_num
  have hdiv : (b.val * 2 ^ (m + 2) + n) / 2 ^ m = 4 * b.val + n / 2 ^ m := by
    rw [hpow, show b.val * (2 ^ m * 4) = 2 ^ m * (4 * b.val) by ring,
      Nat.mul_add_div (Nat.two_pow_pos m)]
  have hlt4 : n / 2 ^ m < 4 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
    omega
  have hdiv1 : n / 2 ^ (m + 1) = (n / 2 ^ m) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hb : b.val < 2 := b.isLt
  have hlt2 : (n / 2 ^ m) / 2 < 2 := by omega
  rw [hdiv, hdiv1, Nat.mod_eq_of_lt (by omega : 4 * b.val + n / 2 ^ m < 8),
    Nat.mod_eq_of_lt hlt2]
  omega

private lemma eval_thetaDFAO_invariant (w : List (Fin 2)) :
    let n := Nat.ofDigits 2 (w.map Fin.val)
    match w.length with
    | 0 => thetaDFAO.eval w = .empty
    | 1 => thetaDFAO.eval w = .one (n % 2 == 1)
    | m + 2 =>
        thetaDFAO.eval w =
          .geTwo ((n / 2 ^ m) % 2 == 1) ((n / 2 ^ (m + 1)) % 2 == 1)
            (gamma n % 2 == 1) (alpha3Below n m % 2 == 1) (alpha5Below n m % 2 == 1) := by
  induction w using List.reverseRecOn with
  | nil =>
      simp [thetaDFAO.eval_nil]
  | append_singleton w b ih =>
      have hlen : (w ++ [b]).length = w.length + 1 := by simp
      have hn_lt : Nat.ofDigits 2 (w.map Fin.val) < 2 ^ w.length := ofDigits_fin2_lt w
      have hval : Nat.ofDigits 2 ((w ++ [b]).map Fin.val) =
          b.val * 2 ^ w.length + Nat.ofDigits 2 (w.map Fin.val) :=
        ofDigits_fin2_append_singleton w b
      have hstep : thetaDFAO.eval (w ++ [b]) = thetaStep (thetaDFAO.eval w) b := by
        rw [thetaDFAO.eval_append_singleton, thetaDFAO_step]
      cases hw : w.length with
      | zero =>
          have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
          subst hw0
          simp only [List.nil_append, List.length_singleton, List.map_singleton,
            Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, thetaDFAO.eval_singleton,
            thetaDFAO_start, thetaDFAO_step, thetaStep_empty]
          have hb : b.val < 2 := b.isLt
          rw [Nat.mod_eq_of_lt hb]
      | succ len =>
          cases len with
          | zero =>
              have hw1 : w.length = 1 := hw
              rw [hw1] at ih hlen hval hn_lt
              dsimp only at ih
              rw [hlen]
              dsimp only
              rw [hstep, ih, thetaStep_one, hval]
              set n0 := Nat.ofDigits 2 (w.map Fin.val)
              have hn0 : n0 < 2 := by simpa using hn_lt
              have hb : b.val < 2 := b.isLt
              have hdiv0 : (b.val * 2 ^ 1 + n0) / 2 ^ 0 % 2 = n0 % 2 := by omega
              have hdiv1 : (b.val * 2 ^ 1 + n0) / 2 ^ 1 % 2 = b.val := by omega
              have hg : gamma (b.val * 2 ^ 1 + n0) % 2 = b.val := by
                rw [gamma_eq_div_two_add]
                have hd : (b.val * 2 ^ 1 + n0) / 2 = b.val := by omega
                rw [hd]
                interval_cases hbv : b.val <;> simp
              have ha30 : alpha3Below (b.val * 2 ^ 1 + n0) 0 = 0 := by simp [alpha3Below]
              have ha50 : alpha5Below (b.val * 2 ^ 1 + n0) 0 = 0 := by simp [alpha5Below]
              rw [hdiv0, hdiv1, hg, ha30, ha50]
              rfl
          | succ m =>
              have hwm : w.length = m + 2 := hw
              rw [hwm] at ih hlen hval hn_lt
              dsimp only at ih
              rw [hlen]
              dsimp only
              rw [hstep, ih, thetaStep_geTwo, hval]
              set n0 := Nat.ofDigits 2 (w.map Fin.val)
              set n1 := b.val * 2 ^ (m + 2) + n0
              have hb : b.val < 2 := b.isLt
              have hp2 : (n1 / 2 ^ (m + 1)) % 2 = (n0 / 2 ^ (m + 1)) % 2 := by
                have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [pow_succ]
                rw [show n1 = 2 ^ (m + 1) * (2 * b.val) + n0 by
                  dsimp [n1]; rw [hpow]; ring,
                  Nat.mul_add_div (Nat.two_pow_pos (m + 1))]
                omega
              have hp1 : (n1 / 2 ^ (m + 2)) % 2 = b.val := by
                rw [show n1 = 2 ^ (m + 2) * b.val + n0 by dsimp [n1]; ring,
                  Nat.mul_add_div (Nat.two_pow_pos (m + 2)), Nat.div_eq_of_lt hn_lt, add_zero]
                omega
              have hgam : gamma n1 % 2 = (gamma n0 % 2 + b.val) % 2 := by
                have hg1 := gamma_mul_two_pow_add b.val (m + 2) n0 hn_lt
                rw [show b.val * 2 ^ (m + 2) + n0 = n1 from rfl] at hg1
                rw [hg1, gamma_mul_two_pow b.val (m + 2)]
                have hpow2 : 2 ∣ 2 ^ (m + 2) := ⟨2 ^ (m + 1), by rw [pow_succ']⟩
                have hpos : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ 2 (by decide)
                rcases hpow2 with ⟨q, hq⟩
                interval_cases hbv : b.val
                · simp
                · simp only [gamma_one, one_mul, add_zero]
                  omega
              have ha3_step : alpha3Below n1 (m + 1) =
                  alpha3Below n0 m +
                    if bitWindow3 n1 m = 3 ∨ bitWindow3 n1 m = 4 then 1 else 0 := by
                simp only [alpha3Below, Finset.card_filter, Finset.sum_range_succ]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjm : j < m := Finset.mem_range.mp hj
                rw [bitWindow3_add_high_bit (by omega) b.val]
              have ha5_step : alpha5Below n1 (m + 1) =
                  alpha5Below n0 m +
                    if bitWindow3 n1 m = 5 ∨ bitWindow3 n1 m = 6 then 1 else 0 := by
                simp only [alpha5Below, Finset.card_filter, Finset.sum_range_succ]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjm : j < m := Finset.mem_range.mp hj
                rw [bitWindow3_add_high_bit (by omega) b.val]
              have hwin : bitWindow3 n1 m =
                  ((n0 / 2 ^ m) % 2 == 1).toNat + 2 * ((n0 / 2 ^ (m + 1)) % 2 == 1).toNat +
                    4 * b.val := by
                rw [bitWindow3_boundary hn_lt b]
                have hm0 : (n0 / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
                have hm1 : (n0 / 2 ^ (m + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
                interval_cases ((n0 / 2 ^ m) % 2) <;> interval_cases ((n0 / 2 ^ (m + 1)) % 2) <;>
                  simp
              dsimp only
              congr 1
              · rw [hp2]
              · rw [hp1]
              · rw [hgam]
                have hg0 : gamma n0 % 2 < 2 := Nat.mod_lt _ (by decide)
                interval_cases (gamma n0 % 2) <;> interval_cases hbv : b.val <;> decide
              · rw [ha3_step, hwin]
                have ha : alpha3Below n0 m % 2 < 2 := Nat.mod_lt _ (by decide)
                generalize hwv : ((n0 / 2 ^ m) % 2 == 1).toNat +
                  2 * ((n0 / 2 ^ (m + 1)) % 2 == 1).toNat + 4 * b.val = wv
                by_cases h34 : wv = 3 ∨ wv = 4
                · have hbool : (wv == 3 || wv == 4) = true := by
                    rcases h34 with rfl | rfl <;> decide
                  have hmod : (alpha3Below n0 m + 1) % 2 = (alpha3Below n0 m % 2 + 1) % 2 := by
                    omega
                  simp only [h34, ↓reduceIte, hbool, hmod]
                  interval_cases (alpha3Below n0 m % 2) <;> decide
                · have hbool : (wv == 3 || wv == 4) = false := by
                    cases hb3 : (wv == 3) <;> cases hb4 : (wv == 4) <;> simp_all
                  simp only [h34, ↓reduceIte, hbool, add_zero, Bool.bne_false]
              · rw [ha5_step, hwin]
                have ha : alpha5Below n0 m % 2 < 2 := Nat.mod_lt _ (by decide)
                generalize hwv : ((n0 / 2 ^ m) % 2 == 1).toNat +
                  2 * ((n0 / 2 ^ (m + 1)) % 2 == 1).toNat + 4 * b.val = wv
                by_cases h56 : wv = 5 ∨ wv = 6
                · have hbool : (wv == 5 || wv == 6) = true := by
                    rcases h56 with rfl | rfl <;> decide
                  have hmod : (alpha5Below n0 m + 1) % 2 = (alpha5Below n0 m % 2 + 1) % 2 := by
                    omega
                  simp only [h56, ↓reduceIte, hbool, hmod]
                  interval_cases (alpha5Below n0 m % 2) <;> decide
                · have hbool : (wv == 5 || wv == 6) = false := by
                    cases hb5 : (wv == 5) <;> cases hb6 : (wv == 6) <;> simp_all
                  simp only [h56, ↓reduceIte, hbool, add_zero, Bool.bne_false]

private lemma natCast_zmod2_eq_boolToZMod2 (k : ℕ) :
    (k : ZMod 2) = boolToZMod2 (k % 2 == 1) := by
  have hk : k % 2 < 2 := Nat.mod_lt k (by decide)
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hcast : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add]
  rw [hcast]
  interval_cases (k % 2) <;> decide

/-- For any LSD-2 bit word `w` (with arbitrary trailing zeros), `thetaDFAO` outputs
$\Theta(\mathrm{ofDigits}_2(w))$. -/
theorem thetaDFAO_output_eval (w : List (Fin 2)) :
    thetaDFAO.output (thetaDFAO.eval w) = Theta (Nat.ofDigits 2 (w.map Fin.val)) := by
  have hinv := eval_thetaDFAO_invariant w
  have hn_lt := ofDigits_fin2_lt w
  set n := Nat.ofDigits 2 (w.map Fin.val)
  cases hw : w.length with
  | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
      have hn0 : n = 0 := by simp [n, hw0]
      dsimp only at hinv
      rw [hw] at hinv
      rw [thetaDFAO_output, hinv, thetaOutput_empty, hn0, Theta_zero]
  | succ len =>
      cases len with
      | zero =>
          have hw1 : w.length = 1 := hw
          dsimp only at hinv
          rw [hw1] at hinv hn_lt
          have hn2 : n < 2 := by simpa using hn_lt
          rw [thetaDFAO_output, hinv, thetaOutput_one]
          interval_cases n
          · simp
          · rw [Theta_def]
            have ha3 : alpha3 1 = 0 := by
              rw [alpha3_eq_card_range_of_lt (B := 1) (by decide)]
              simp [bitWindow3_zero]
            have ha5 : alpha5 1 = 0 := by
              rw [alpha5_eq_card_range_of_lt (B := 1) (by decide)]
              simp [bitWindow3_zero]
            simp [ha3, ha5]
      | succ m =>
          have hwm : w.length = m + 2 := hw
          dsimp only at hinv
          rw [hwm] at hinv hn_lt
          rw [thetaDFAO_output, hinv, thetaOutput_geTwo, Theta_def]
          have hdiv1_lt : n / 2 ^ (m + 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (m + 1))]
            have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
            omega
          have hdiv0_lt : n / 2 ^ m < 4 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
            have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
            omega
          have hw_m1 : bitWindow3 n (m + 1) < 2 := by
            rw [bitWindow3_eq_div_mod_eight, Nat.mod_eq_of_lt (by omega : n / 2 ^ (m + 1) < 8)]
            exact hdiv1_lt
          have hw_m_lt : bitWindow3 n m < 4 := by
            rw [bitWindow3_eq_div_mod_eight, Nat.mod_eq_of_lt (by omega : n / 2 ^ m < 8)]
            exact hdiv0_lt
          have hw_m : bitWindow3 n m = (n / 2 ^ m) % 2 + 2 * ((n / 2 ^ (m + 1)) % 2) := by
            rw [bitWindow3_eq_div_mod_eight, Nat.mod_eq_of_lt (by omega : n / 2 ^ m < 8)]
            have hdiv1 : n / 2 ^ (m + 1) = (n / 2 ^ m) / 2 := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
            have hlt2 : (n / 2 ^ m) / 2 < 2 := by omega
            rw [hdiv1, Nat.mod_eq_of_lt hlt2]
            omega
          have ha3 : alpha3 n = alpha3Below n m +
              if (n / 2 ^ m) % 2 = 1 ∧ (n / 2 ^ (m + 1)) % 2 = 1 then 1 else 0 := by
            rw [alpha3_eq_card_range_of_lt hn_lt]
            simp only [alpha3Below, Finset.card_filter, Finset.sum_range_succ]
            have hnot1 : ¬ (bitWindow3 n (m + 1) = 3 ∨ bitWindow3 n (m + 1) = 4) := by omega
            simp only [hnot1, ↓reduceIte, add_zero]
            congr 1
            have hm0 : (n / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hm1 : (n / 2 ^ (m + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hiff : (bitWindow3 n m = 3 ∨ bitWindow3 n m = 4) ↔
                (n / 2 ^ m) % 2 = 1 ∧ (n / 2 ^ (m + 1)) % 2 = 1 := by
              rw [hw_m]
              omega
            simp [hiff]
          have ha5 : alpha5 n = alpha5Below n m := by
            rw [alpha5_eq_card_range_of_lt hn_lt]
            simp only [alpha5Below, Finset.card_filter, Finset.sum_range_succ]
            have hnot0 : ¬ (bitWindow3 n m = 5 ∨ bitWindow3 n m = 6) := by omega
            have hnot1 : ¬ (bitWindow3 n (m + 1) = 5 ∨ bitWindow3 n (m + 1) = 6) := by omega
            simp only [hnot0, hnot1, ↓reduceIte, add_zero]
          have h1 : boolToZMod2 (gamma n % 2 == 1) = (gamma n : ZMod 2) :=
            (natCast_zmod2_eq_boolToZMod2 _).symm
          have h3 : boolToZMod2 (alpha5Below n m % 2 == 1) = (alpha5 n : ZMod 2) := by
            rw [ha5, natCast_zmod2_eq_boolToZMod2]
          have h2 : boolToZMod2 (xor (alpha3Below n m % 2 == 1)
              ((n / 2 ^ m % 2 == 1) && (n / 2 ^ (m + 1) % 2 == 1))) = (alpha3 n : ZMod 2) := by
            rw [ha3, natCast_zmod2_eq_boolToZMod2]
            congr 1
            have ha : alpha3Below n m % 2 < 2 := Nat.mod_lt _ (by decide)
            have hm0 : (n / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hm1 : (n / 2 ^ (m + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hmod : (alpha3Below n m + 1) % 2 = (alpha3Below n m % 2 + 1) % 2 := by omega
            interval_cases (n / 2 ^ m % 2) <;> interval_cases (n / 2 ^ (m + 1) % 2)
            · simp
            · simp
            · simp
            · simp only [and_self, ↓reduceIte, hmod]
              interval_cases (alpha3Below n m % 2) <;> decide
          rw [h1, h2, h3]

private lemma map_val_map_ofNat_digits (n : ℕ) :
    ((Nat.digits 2 n).map (Fin.ofNat 2)).map Fin.val = Nat.digits 2 n := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
  refine List.map_congr_left fun d hd ↦ ?_
  have hd2 : d < 2 := Nat.digits_lt_base (by decide) hd
  exact Nat.mod_eq_of_lt hd2

/-- On the binary digits of $n$, `thetaDFAO` evaluates to $\Theta(n)$. -/
theorem thetaDFAO_eval_digits (n : ℕ) :
    thetaDFAO.output (thetaDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = Theta n := by
  rw [thetaDFAO_output_eval, map_val_map_ofNat_digits, Nat.ofDigits_digits]

/-- `gammaDFA` accepts the binary digits of $n$ if and only if $\gamma(n)$ is even. -/
theorem mem_accepts_gammaDFA_iff (n : ℕ) :
    (Nat.digits 2 n).map (Fin.ofNat 2) ∈ gammaDFA.accepts ↔ Even (gamma n) := by
  rw [gammaDFA, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_ofPred_eq, thetaDFAO_eval_digits,
    Theta_def, natCast_zmod2_eq_zero_iff]

/-- `alpha3DFA` accepts the binary digits of $n$ if and only if $\alpha_3(n)$ is even. -/
theorem mem_accepts_alpha3DFA_iff (n : ℕ) :
    (Nat.digits 2 n).map (Fin.ofNat 2) ∈ alpha3DFA.accepts ↔ Even (alpha3 n) := by
  rw [alpha3DFA, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_ofPred_eq, thetaDFAO_eval_digits,
    Theta_def, natCast_zmod2_eq_zero_iff]

/-- `alpha5DFA` accepts the binary digits of $n$ if and only if $\alpha_5(n)$ is even. -/
theorem mem_accepts_alpha5DFA_iff (n : ℕ) :
    (Nat.digits 2 n).map (Fin.ofNat 2) ∈ alpha5DFA.accepts ↔ Even (alpha5 n) := by
  rw [alpha5DFA, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_ofPred_eq, thetaDFAO_eval_digits,
    Theta_def, natCast_zmod2_eq_zero_iff]

/-- `factDFA` accepts the binary digits of $n$ if and only if $n \in \bar{S}$. -/
theorem mem_accepts_factDFA_iff (n : ℕ) :
    (Nat.digits 2 n).map (Fin.ofNat 2) ∈ factDFA.accepts ↔ n ∈ SBar := by
  rw [factDFA, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff, thetaDFAO_eval_digits,
    mem_sbar_iff_Theta]

/-- The parity triple sequence $\Theta : \mathbb{N} \to (\mathbb{Z}/2\mathbb{Z})^3$ is
$2$-automatic. -/
theorem isAutomatic_Theta : TauCeti.IsAutomatic 2 Theta := by
  have h := thetaDFAO.isAutomatic
  have heq : (fun n ↦ thetaDFAO.output (thetaDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)))) =
      Theta := funext thetaDFAO_eval_digits
  rwa [heq] at h

/-- The indicator sequence of $\bar{S}$ is $2$-automatic. -/
theorem isAutomatic_SBar : TauCeti.IsAutomatic 2 (fun n ↦ decide (n ∈ SBar)) := by
  have h := isAutomatic_Theta.map (fun t ↦ decide (t = (0, 0, 1)))
  have heq : (fun n ↦ decide (Theta n = (0, 0, 1))) = (fun n ↦ decide (n ∈ SBar)) := by
    funext n
    exact decide_eq_decide.mpr (mem_sbar_iff_Theta n).symm
  rwa [heq] at h

end Automata

end Papers.arxiv_2203_16469
