module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Marrero and Eduardo J. Acuña T.,
   "Primal Conjecture in Matrix E_\phi^9", arXiv:2205.09212 (v1),
   https://arxiv.org/abs/2205.09212 (DOI: 10.5281/zenodo.6595095). Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2205_09212.DigitalRoot

import Mathlib.Tactic

/-!
# Conjecture Primal, Power Cycles, and Modular Problems

This module formalizes the conjectures and modular problem resolutions from Sections 11, 12.5,
and 13 of Paul Marrero and Eduardo J. Acuña T., *Primal Conjecture in Matrix $E_\phi^9$*
(`main.tex`, `arXiv:2205.09212v1`).

## Main declarations

- **Conjecture Primal (Section 11)**:
  - `Papers.arxiv_2205_09212.primalConjecture_add`,
    `Papers.arxiv_2205_09212.primalConjecture_add_not_forall`: existential lifting for every
    fixed target and non-universality for addition.
  - `Papers.arxiv_2205_09212.primalConjecture_sub`,
    `Papers.arxiv_2205_09212.primalConjecture_sub_not_forall`: existential lifting for every
    fixed target and non-universality for subtraction.
  - `Papers.arxiv_2205_09212.primalConjecture_mul_exists_target`,
    `Papers.arxiv_2205_09212.primalConjecture_mul_fixed_target_counterexample`,
    `Papers.arxiv_2205_09212.primalConjecture_mul_not_forall`: existential-target lifting,
    fixed-target counterexample, and non-universality for multiplication.
  - `Papers.arxiv_2205_09212.primalConjecture_div_exists_target`,
    `Papers.arxiv_2205_09212.primalConjecture_div_ediv_exists_target`,
    `Papers.arxiv_2205_09212.primalConjecture_div_not_forall`: existential lifting (with nonzero
    divisor) and non-universality for exact integer division.
- **Infinite cycle of powers (Section 12.5)**:
  - `Papers.arxiv_2205_09212.pow_add_six_modEq_nine_of_coprime`,
    `Papers.arxiv_2205_09212.zmod_nine_pow_add_six_of_two_le`,
    `Papers.arxiv_2205_09212.pow_add_six_modEq_nine_of_two_le`,
    `Papers.arxiv_2205_09212.primalClass_pow_add_six_of_two_le`: period-$6$ stability of powers
    modulo $9$ (and of primal classes) via Euler's theorem and nilpotency of $3 \bmod 9$.
  - `Papers.arxiv_2205_09212.pow_add_six_modEq_nine_counterexample_one`,
    `Papers.arxiv_2205_09212.pow_add_six_modEq_nine_counterexample_zero`,
    `Papers.arxiv_2205_09212.pow_add_six_modEq_nine_iff`: sharpness counterexamples at $n = 0, 1$
    and complete characterization of when $z^{n+6} \equiv z^n \pmod 9$.
- **Corollary of problems modulo 9 (Section 13)**:
  - `Papers.arxiv_2205_09212.cube_eq_nine_pow_modEq_nine`,
    `Papers.arxiv_2205_09212.sum_three_cubes_modEq_sum_three_ninth_powers`,
    `Papers.arxiv_2205_09212.sum_three_cubes_modEq_nine_iff`,
    `Papers.arxiv_2205_09212.sum_three_cubes_int_discrepancy`,
    `Papers.arxiv_2205_09212.not_exists_sum_three_ninth_powers_eq_eight`: modular equivalence
    between sums of three cubes and three ninth powers modulo $9$, the mod-$9$ solvability
    characterization ($k \not\equiv 4, 5 \pmod 9$), and the contrast over $\mathbb{Z}$.
  - `Papers.arxiv_2205_09212.exists_pos_primal_sq_add_cube_modEq_nine`,
    `Papers.arxiv_2205_09212.exists_sq_add_cube_modEq_nine`: universal representability of every
    residue modulo $9$ as $a^2 + b^3$ with primal numbers $a, b \in \{1, \dots, 9\}$.
  - `Papers.arxiv_2205_09212.fermat_pow_add_six_modEq_nine`,
    `Papers.arxiv_2205_09212.problem3_rhs_exponent_counterexample`: modular equivalence of
    $z^n + x^n \equiv k^n \pmod 9$ with exponent $n + 6$ for $n \ge 2$, and counterexample to
    leaving exponent $1$ on the right-hand side.

## Source correspondence

- Section 11, Conjecture Primal (, lines 627–640):
  `primalConjecture_add`, `primalConjecture_add_not_forall`, `primalConjecture_sub`,
  `primalConjecture_sub_not_forall`, `primalConjecture_mul_exists_target`,
  `primalConjecture_mul_fixed_target_counterexample`, `primalConjecture_mul_not_forall`,
  `primalConjecture_div_exists_target`, `primalConjecture_div_ediv_exists_target`,
  `primalConjecture_div_not_forall`.
- Section 12.5, Proposal Conjecture 2 ("infinite cycle of powers", lines 978–985):
  `pow_add_six_modEq_nine_of_coprime`, `zmod_nine_pow_add_six_of_two_le`,
  `pow_add_six_modEq_nine_of_two_le`, `primalClass_pow_add_six_of_two_le`,
  `pow_add_six_modEq_nine_counterexample_one`, `pow_add_six_modEq_nine_counterexample_zero`,
  `pow_add_six_modEq_nine_iff`.
- Section 13, Corollary of Problems (lines 987–999):
  `cube_eq_nine_pow_modEq_nine`, `sum_three_cubes_modEq_sum_three_ninth_powers`,
  `sum_three_cubes_modEq_nine_iff`, `sum_three_cubes_int_discrepancy`,
  `not_exists_sum_three_ninth_powers_eq_eight`, `exists_pos_primal_sq_add_cube_modEq_nine`,
  `exists_sq_add_cube_modEq_nine`, `fermat_pow_add_six_modEq_nine`,
  `problem3_rhs_exponent_counterexample`, `problem3_rhs_exponent_pos_counterexample`.

## Formalization notes

- In Section 11 (line 632 of `arXiv:2205.09212v1`), the existential lifting of Conjecture Primal
  holds for every preselected target $z_c \in \Phi^c$ under addition and subtraction, and for
  exact integer division when $b \cdot c \equiv a \pmod 9$. For multiplication, existential lifting
  holds when $z_c \in \Phi^c$ is chosen existentially (`primalConjecture_mul_exists_target`), but
  fails when $z_c \in \Phi^c$ is fixed arbitrarily in advance
  (`primalConjecture_mul_fixed_target_counterexample`).
- In Section 12.5 (line 982 of `arXiv:2205.09212v1`), Proposal Conjecture 2 states
  $(\phi^Z)^n \equiv (\phi^Z)^{n+6}$ without an explicit lower bound on $n$. In Table 9
  (lines 945–978), powers begin at $n = 2$, and for all $n \ge 2$ the congruence modulo $9$ holds
  unconditionally (`pow_add_six_modEq_nine_of_two_le`). At $n = 0$ and $n = 1$ it fails when
  $3 \mid z$ and $9 \nmid z$ (and at $n = 0$ whenever $3 \mid z$), as shown by
  `pow_add_six_modEq_nine_counterexample_one`, `pow_add_six_modEq_nine_counterexample_zero`, and
  `pow_add_six_modEq_nine_iff`.
- In Section 13, Problem 3 (line 997 of `arXiv:2205.09212v1`), the right-hand side of the
  period-$6$ congruence is written as $K$ instead of $K^{n+6}$. With $K^{n+6}$ on the right-hand
  side, the equivalence modulo $9$ holds for all $n \ge 2$ (`fermat_pow_add_six_modEq_nine`); with
  literal $K$ it fails modulo $9$ (`problem3_rhs_exponent_counterexample`).
-/

public section

namespace Papers.arxiv_2205_09212

/-! ### Section 11: Conjecture Primal -/

private lemma add_nine_mem_primalClass (x : ℤ) : x + 9 ∈ primalClass x := by
  rw [mem_primalClass_iff, Int.modEq_iff_dvd]
  exact ⟨1, by ring⟩

/-- Existence lifting of Conjecture Primal for addition: whenever $a + b \equiv c \pmod 9$ and
$z_c \in \Phi^c$, there exist $z_a \in \Phi^a$ and $z_b \in \Phi^b$ such that $z_a + z_b = z_c$. -/
theorem primalConjecture_add {a b c zc : ℤ} (h : a + b ≡ c [ZMOD 9]) (hzc : zc ∈ primalClass c) :
    ∃ za ∈ primalClass a, ∃ zb ∈ primalClass b, za + zb = zc := by
  refine ⟨a, self_mem_primalClass a, zc - a, ?_, by ring⟩
  rw [mem_primalClass_iff] at hzc ⊢
  have hsum : a + b ≡ zc [ZMOD 9] := h.trans hzc
  simpa using hsum.sub_right a

/-- Non-universality of Conjecture Primal for addition: for any $a, b, z_c \in \mathbb{Z}$, not
every pair $z_a \in \Phi^a, z_b \in \Phi^b$ satisfies $z_a + z_b = z_c$. -/
theorem primalConjecture_add_not_forall (a b zc : ℤ) :
    ¬ ∀ za ∈ primalClass a, ∀ zb ∈ primalClass b, za + zb = zc := by
  intro hall
  have h1 : a + b = zc := hall a (self_mem_primalClass a) b (self_mem_primalClass b)
  have h2 : a + (b + 9) = zc :=
    hall a (self_mem_primalClass a) (b + 9) (add_nine_mem_primalClass b)
  omega

/-- Existence lifting of Conjecture Primal for subtraction: whenever $a - b \equiv c \pmod 9$ and
$z_c \in \Phi^c$, there exist $z_a \in \Phi^a$ and $z_b \in \Phi^b$ such that $z_a - z_b = z_c$. -/
theorem primalConjecture_sub {a b c zc : ℤ} (h : a - b ≡ c [ZMOD 9]) (hzc : zc ∈ primalClass c) :
    ∃ za ∈ primalClass a, ∃ zb ∈ primalClass b, za - zb = zc := by
  refine ⟨a, self_mem_primalClass a, a - zc, ?_, by ring⟩
  rw [mem_primalClass_iff] at hzc ⊢
  have hdiff : a - b ≡ zc [ZMOD 9] := h.trans hzc
  simpa using hdiff.sub_left a

/-- Non-universality of Conjecture Primal for subtraction: for any $a, b, z_c \in \mathbb{Z}$,
not every pair $z_a \in \Phi^a, z_b \in \Phi^b$ satisfies $z_a - z_b = z_c$. -/
theorem primalConjecture_sub_not_forall (a b zc : ℤ) :
    ¬ ∀ za ∈ primalClass a, ∀ zb ∈ primalClass b, za - zb = zc := by
  intro hall
  have h1 : a - b = zc := hall a (self_mem_primalClass a) b (self_mem_primalClass b)
  have h2 : a - (b + 9) = zc :=
    hall a (self_mem_primalClass a) (b + 9) (add_nine_mem_primalClass b)
  omega

/-- Existential-target lifting of Conjecture Primal for multiplication: whenever
$a \cdot b \equiv c \pmod 9$, there exist $z_a \in \Phi^a$, $z_b \in \Phi^b$, and $z_c \in \Phi^c$
with $z_a \cdot z_b = z_c$. -/
theorem primalConjecture_mul_exists_target {a b c : ℤ} (h : a * b ≡ c [ZMOD 9]) :
    ∃ za ∈ primalClass a, ∃ zb ∈ primalClass b, ∃ zc ∈ primalClass c, za * zb = zc := by
  refine ⟨a, self_mem_primalClass a, b, self_mem_primalClass b, a * b, ?_, rfl⟩
  rw [mem_primalClass_iff]
  exact h.symm

/-- Fixed-target counterexample to Conjecture Primal for multiplication: $4 \cdot 5 \equiv 2
\pmod 9$ and $2 \in \Phi^2$, yet no $z_a \in \Phi^4$ and $z_b \in \Phi^5$ satisfy
$z_a \cdot z_b = 2$. -/
theorem primalConjecture_mul_fixed_target_counterexample :
    (4 : ℤ) * 5 ≡ 2 [ZMOD 9] ∧ (2 : ℤ) ∈ primalClass 2 ∧
      ¬ ∃ za ∈ primalClass 4, ∃ zb ∈ primalClass 5, za * zb = 2 := by
  refine ⟨by decide, self_mem_primalClass 2, ?_⟩
  rintro ⟨za, hza, zb, _, hmul⟩
  have hnat : za.natAbs * zb.natAbs = 2 := by
    rw [← Int.natAbs_mul, hmul]
    decide
  have hzb_ne : zb.natAbs ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnat
    omega
  have hza_le : za.natAbs ≤ 2 := by
    calc za.natAbs = za.natAbs * 1 := (mul_one _).symm
      _ ≤ za.natAbs * zb.natAbs := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hzb_ne)
      _ = 2 := hnat
  rw [mem_primalClass_iff, Int.modEq_iff_dvd] at hza
  obtain ⟨k, hk⟩ := hza
  omega

/-- Non-universality of Conjecture Primal for multiplication: for any $a, b, z_c \in \mathbb{Z}$,
not every pair $z_a \in \Phi^a, z_b \in \Phi^b$ satisfies $z_a \cdot z_b = z_c$. -/
theorem primalConjecture_mul_not_forall (a b zc : ℤ) :
    ¬ ∀ za ∈ primalClass a, ∀ zb ∈ primalClass b, za * zb = zc := by
  intro hall
  have ha0 : a ∈ primalClass a := self_mem_primalClass a
  have ha9 : a + 9 ∈ primalClass a := add_nine_mem_primalClass a
  have hb0 : b ∈ primalClass b := self_mem_primalClass b
  have hb9 : b + 9 ∈ primalClass b := add_nine_mem_primalClass b
  have h00 : a * b = zc := hall a ha0 b hb0
  have h90 : (a + 9) * b = zc := hall (a + 9) ha9 b hb0
  have h09 : a * (b + 9) = zc := hall a ha0 (b + 9) hb9
  have h99 : (a + 9) * (b + 9) = zc := hall (a + 9) ha9 (b + 9) hb9
  linarith

/-- Existence lifting of Conjecture Primal for exact integer division (in multiplicative form):
whenever $b \cdot c \equiv a \pmod 9$ and $z_c \in \Phi^c$, there exist $z_a \in \Phi^a$ and
$z_b \in \Phi^b$ with $z_b \neq 0$ and $z_b \cdot z_c = z_a$. -/
theorem primalConjecture_div_exists_target {a b c zc : ℤ}
    (h : b * c ≡ a [ZMOD 9]) (hzc : zc ∈ primalClass c) :
    ∃ za ∈ primalClass a, ∃ zb ∈ primalClass b, zb ≠ 0 ∧ zb * zc = za := by
  let zb : ℤ := if b = 0 then 9 else b
  have hzb_ne : zb ≠ 0 := by
    dsimp [zb]
    split_ifs <;> omega
  have hzb_mod : b ≡ zb [ZMOD 9] := by
    dsimp [zb]
    split_ifs with hb0
    · rw [hb0, Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    · rfl
  have hza_mem : zb * zc ∈ primalClass a := by
    rw [mem_primalClass_iff] at hzc ⊢
    exact h.symm.trans (hzb_mod.mul hzc)
  exact ⟨zb * zc, hza_mem, zb, (mem_primalClass_iff b zb).mpr hzb_mod, hzb_ne, rfl⟩

/-- Exact Euclidean-division form of Conjecture Primal for division: whenever
$b \cdot c \equiv a \pmod 9$ and $z_c \in \Phi^c$, there exist $z_a \in \Phi^a$ and
$z_b \in \Phi^b$ with $z_b \neq 0$, $z_b \mid z_a$, and $z_a / z_b = z_c$. -/
theorem primalConjecture_div_ediv_exists_target {a b c zc : ℤ}
    (h : b * c ≡ a [ZMOD 9]) (hzc : zc ∈ primalClass c) :
    ∃ za ∈ primalClass a, ∃ zb ∈ primalClass b, zb ≠ 0 ∧ zb ∣ za ∧ za / zb = zc := by
  obtain ⟨za, hza, zb, hzb, hne, hmul⟩ := primalConjecture_div_exists_target h hzc
  refine ⟨za, hza, zb, hzb, hne, ⟨zc, hmul.symm⟩, ?_⟩
  rw [← hmul]
  exact Int.mul_ediv_cancel_left zc hne

/-- Non-universality of Conjecture Primal for exact integer division: for any
$a, b, z_c \in \mathbb{Z}$, not every pair $z_a \in \Phi^a, z_b \in \Phi^b$ satisfies
$z_b \cdot z_c = z_a$. -/
theorem primalConjecture_div_not_forall (a b zc : ℤ) :
    ¬ ∀ za ∈ primalClass a, ∀ zb ∈ primalClass b, zb * zc = za := by
  intro hall
  have h1 : b * zc = a := hall a (self_mem_primalClass a) b (self_mem_primalClass b)
  have h2 : b * zc = a + 9 :=
    hall (a + 9) (add_nine_mem_primalClass a) b (self_mem_primalClass b)
  omega

/-! ### Section 12.5: Proposal Conjecture 2 — Infinite cycle of powers -/

private lemma zmod_nine_pow_six_eq_one_of_isUnit {x : ZMod 9} (hx : IsUnit x) : x ^ 6 = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have htot : Nat.totient 9 = 6 := by decide
  have hpow : u ^ Nat.totient 9 = 1 := ZMod.pow_totient u
  rw [htot] at hpow
  exact congrArg Units.val hpow

private lemma zmod_nine_sq_eq_zero_of_not_isUnit {x : ZMod 9} (hx : ¬ IsUnit x) : x ^ 2 = 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  have hx3 : ¬ Nat.Coprime x.val 3 := fun hc ↦ hx (hc.pow_right 2)
  have hdvd3 : 3 ∣ x.val :=
    (Nat.Prime.dvd_iff_not_coprime Nat.prime_three).mpr (fun h ↦ hx3 h.symm)
  obtain ⟨k, hk⟩ := hdvd3
  have hdvd9 : 9 ∣ x.val ^ 2 := ⟨k ^ 2, by rw [hk]; ring⟩
  have hcast : ((x.val ^ 2 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff (x.val ^ 2) 9).mpr hdvd9
  simpa [ZMod.natCast_zmod_val] using hcast

/-- For every integer $z$ coprime to $9$ and every $n \in \mathbb{N}$, $z^{n+6} \equiv z^n \pmod 9$
by Euler's theorem since $\varphi(9) = 6$. -/
theorem pow_add_six_modEq_nine_of_coprime {z : ℤ} (hcop : IsCoprime z 9) (n : ℕ) :
    z ^ (n + 6) ≡ z ^ n [ZMOD 9] := by
  have hx : IsUnit (z : ZMod 9) :=
    (ZMod.isUnit_intCast_iff_isCoprime z 9).mpr (isCoprime_comm.mp hcop)
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
  push_cast
  rw [pow_add, zmod_nine_pow_six_eq_one_of_isUnit hx, mul_one]

/-- In $\mathbb{Z}/9\mathbb{Z}$, every element $x$ satisfies $x^{n+6} = x^n$ for all $n \ge 2$. -/
theorem zmod_nine_pow_add_six_of_two_le (x : ZMod 9) {n : ℕ} (hn : 2 ≤ n) :
    x ^ (n + 6) = x ^ n := by
  by_cases hx : IsUnit x
  · rw [pow_add, zmod_nine_pow_six_eq_one_of_isUnit hx, mul_one]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsq : x ^ 2 = 0 := zmod_nine_sq_eq_zero_of_not_isUnit hx
    rw [show 2 + m + 6 = 2 + (m + 6) by omega]
    calc x ^ (2 + (m + 6)) = x ^ 2 * x ^ (m + 6) := pow_add x 2 (m + 6)
      _ = 0 := by rw [hsq, zero_mul]
      _ = x ^ 2 * x ^ m := by rw [hsq, zero_mul]
      _ = x ^ (2 + m) := (pow_add x 2 m).symm

/-- For every integer $z$ and every exponent $n \ge 2$, $z^{n+6} \equiv z^n \pmod 9$. -/
theorem pow_add_six_modEq_nine_of_two_le (z : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    z ^ (n + 6) ≡ z ^ n [ZMOD 9] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
  push_cast
  exact zmod_nine_pow_add_six_of_two_le (z : ZMod 9) hn

/-- For every integer $z$ and every $n \ge 2$, the primal classes of $z^{n+6}$ and $z^n$
coincide. -/
theorem primalClass_pow_add_six_of_two_le (z : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    primalClass (z ^ (n + 6)) = primalClass (z ^ n) :=
  (primalClass_eq_iff _ _).mpr (pow_add_six_modEq_nine_of_two_le z hn)

/-- Counterexample showing that $z^{n+6} \equiv z^n \pmod 9$ fails at $n = 1$ for $z = 3$. -/
theorem pow_add_six_modEq_nine_counterexample_one :
    ¬ ((3 : ℤ) ^ (1 + 6) ≡ 3 ^ 1 [ZMOD 9]) := by
  decide

/-- Counterexample showing that $z^{n+6} \equiv z^n \pmod 9$ fails at $n = 0$ for $z = 3$. -/
theorem pow_add_six_modEq_nine_counterexample_zero :
    ¬ ((3 : ℤ) ^ (0 + 6) ≡ 3 ^ 0 [ZMOD 9]) := by
  decide

private lemma isCoprime_nine_of_not_three_dvd {z : ℤ} (hndvd : ¬ ((3 : ℤ) ∣ z)) :
    IsCoprime z 9 := by
  have hz : z % 3 ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
  have h3 : IsCoprime z 3 := by
    rcases (by omega : z % 3 = 1 ∨ z % 3 = 2) with h1 | h2
    · exact ⟨1, -(z / 3), by omega⟩
    · exact ⟨2, -(2 * (z / 3) + 1), by omega⟩
  simpa [show (3 : ℤ) ^ 2 = 9 by norm_num] using h3.pow_right (n := 2)

/-- Exact characterization of the period-$6$ congruence modulo $9$: for $z \in \mathbb{Z}$ and
$n \in \mathbb{N}$, $z^{n+6} \equiv z^n \pmod 9$ holds if and only if $n \ge 2$, or $3 \nmid z$, or
$n = 1$ with $9 \mid z$. -/
theorem pow_add_six_modEq_nine_iff (z : ℤ) (n : ℕ) :
    z ^ (n + 6) ≡ z ^ n [ZMOD 9] ↔ 2 ≤ n ∨ ¬((3 : ℤ) ∣ z) ∨ (n = 1 ∧ (9 : ℤ) ∣ z) := by
  constructor
  · intro h
    by_cases hn2 : 2 ≤ n
    · exact Or.inl hn2
    · have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl
      · right
        left
        intro hdvd
        obtain ⟨k, rfl⟩ := hdvd
        rw [zero_add, pow_zero, Int.modEq_iff_dvd] at h
        have h9 : (9 : ℤ) ∣ (3 * k) ^ 6 := ⟨81 * k ^ 6, by ring⟩
        have h1 : (9 : ℤ) ∣ 1 := by simpa using dvd_add h9 h
        omega
      · by_cases hndvd : (3 : ℤ) ∣ z
        · right
          right
          refine ⟨rfl, ?_⟩
          obtain ⟨k, rfl⟩ := hndvd
          rw [pow_one, Int.modEq_iff_dvd] at h
          have h9 : (9 : ℤ) ∣ (3 * k) ^ (1 + 6) := ⟨243 * k ^ 7, by ring⟩
          simpa using dvd_add h h9
        · exact Or.inr (Or.inl hndvd)
  · rintro (hn2 | hndvd | ⟨rfl, hdvd9⟩)
    · exact pow_add_six_modEq_nine_of_two_le z hn2
    · exact pow_add_six_modEq_nine_of_coprime (isCoprime_nine_of_not_three_dvd hndvd) n
    · obtain ⟨k, rfl⟩ := hdvd9
      rw [pow_one, Int.modEq_iff_dvd]
      exact ⟨k - 9 ^ 6 * k ^ 7, by ring⟩

/-! ### Section 13: Corollary of Problems -/

/-- Every integer satisfies $x^9 \equiv x^3 \pmod 9$. -/
theorem cube_eq_nine_pow_modEq_nine (x : ℤ) : x ^ 9 ≡ x ^ 3 [ZMOD 9] :=
  pow_add_six_modEq_nine_of_two_le x (by decide)

/-- Modulo $9$, a sum of three cubes is congruent to $k$ if and only if the sum of the
corresponding ninth powers is congruent to $k$. -/
theorem sum_three_cubes_modEq_sum_three_ninth_powers (x y z k : ℤ) :
    (x ^ 3 + y ^ 3 + z ^ 3 ≡ k [ZMOD 9]) ↔ (x ^ 9 + y ^ 9 + z ^ 9 ≡ k [ZMOD 9]) := by
  have hsum : x ^ 9 + y ^ 9 + z ^ 9 ≡ x ^ 3 + y ^ 3 + z ^ 3 [ZMOD 9] :=
    ((cube_eq_nine_pow_modEq_nine x).add (cube_eq_nine_pow_modEq_nine y)).add
      (cube_eq_nine_pow_modEq_nine z)
  exact ⟨fun h ↦ hsum.trans h, fun h ↦ hsum.symm.trans h⟩

private lemma cube_zmod_nine_values :
    ∀ u : ZMod 9, u ^ 3 = 0 ∨ u ^ 3 = 1 ∨ u ^ 3 = -1 := by
  decide

private lemma sum_three_cube_zmod_nine_ne_four_five {a b c : ZMod 9}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) : a + b + c ≠ 4 ∧ a + b + c ≠ 5 := by
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    decide

private lemma modEq_nine_of_emod {x k r : ℤ} (hr : k % 9 = r) (hdvd : (9 : ℤ) ∣ x - r) :
    x ≡ k [ZMOD 9] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨k / 9 - q, by omega⟩

/-- An integer $k$ is congruent modulo $9$ to a sum of three cubes $x^3 + y^3 + z^3$ if and only if
$k \not\equiv 4 \pmod 9$ and $k \not\equiv 5 \pmod 9$. -/
theorem sum_three_cubes_modEq_nine_iff (k : ℤ) :
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 ≡ k [ZMOD 9]) ↔
      ¬(k ≡ 4 [ZMOD 9] ∨ k ≡ 5 [ZMOD 9]) := by
  constructor
  · rintro ⟨x, y, z, h⟩ (h4 | h5)
    · have hzmod : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = 4 := by
        have h' := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h.trans h4)
        push_cast at h'
        exact h'
      exact (sum_three_cube_zmod_nine_ne_four_five (cube_zmod_nine_values _)
        (cube_zmod_nine_values _) (cube_zmod_nine_values _)).1 hzmod
    · have hzmod : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = 5 := by
        have h' := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h.trans h5)
        push_cast at h'
        exact h'
      exact (sum_three_cube_zmod_nine_ne_four_five (cube_zmod_nine_values _)
        (cube_zmod_nine_values _) (cube_zmod_nine_values _)).2 hzmod
  · intro hnot
    have hne4 : k % 9 ≠ 4 := by
      intro h4
      exact hnot (Or.inl (modEq_nine_of_emod h4 ⟨0, by norm_num⟩).symm)
    have hne5 : k % 9 ≠ 5 := by
      intro h5
      exact hnot (Or.inr (modEq_nine_of_emod h5 ⟨0, by norm_num⟩).symm)
    have hrem : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨
        k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hrem with h | h | h | h | h | h | h
    · exact ⟨0, 0, 0, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
    · exact ⟨1, 0, 0, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
    · exact ⟨1, 1, 0, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
    · exact ⟨1, 1, 1, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
    · exact ⟨-1, -1, -1, modEq_nine_of_emod h ⟨-1, by norm_num⟩⟩
    · exact ⟨-1, -1, 0, modEq_nine_of_emod h ⟨-1, by norm_num⟩⟩
    · exact ⟨-1, 0, 0, modEq_nine_of_emod h ⟨-1, by norm_num⟩⟩

/-- Congruence modulo $9$ between $x^3 + y^3 + z^3$ and $x^9 + y^9 + z^9$ does not lift to exact
equality over $\mathbb{Z}$: $2^3 + 0^3 + 0^3 = 8$, whereas $2^9 + 0^9 + 0^9 \neq 8$. -/
theorem sum_three_cubes_int_discrepancy :
    (2 : ℤ) ^ 3 + 0 ^ 3 + 0 ^ 3 = 8 ∧ (2 : ℤ) ^ 9 + 0 ^ 9 + 0 ^ 9 ≠ 8 := by
  decide

private lemma ninth_pow_zmod_19_values :
    ∀ u : ZMod 19, u ^ 9 = 0 ∨ u ^ 9 = 1 ∨ u ^ 9 = -1 := by
  decide

private lemma sum_three_ninth_zmod_19_ne_eight {a b c : ZMod 19}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) : a + b + c ≠ 8 := by
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    decide

/-- Unlike $x^3 + y^3 + z^3 = 8$, the Diophantine equation $x^9 + y^9 + z^9 = 8$ has no integer
solutions, as witnessed modulo $19$. -/
theorem not_exists_sum_three_ninth_powers_eq_eight :
    ¬ ∃ x y z : ℤ, x ^ 9 + y ^ 9 + z ^ 9 = 8 := by
  rintro ⟨x, y, z, h⟩
  have hzmod : (x : ZMod 19) ^ 9 + (y : ZMod 19) ^ 9 + (z : ZMod 19) ^ 9 = 8 := by
    have h' := congrArg (Int.cast : ℤ → ZMod 19) h
    push_cast at h'
    exact h'
  exact sum_three_ninth_zmod_19_ne_eight (ninth_pow_zmod_19_values _)
    (ninth_pow_zmod_19_values _) (ninth_pow_zmod_19_values _) hzmod

/-- Every integer $k$ is congruent modulo $9$ to $a^2 + b^3$ for positive primal numbers
$a, b \in \{1, \dots, 9\}$. -/
theorem exists_pos_primal_sq_add_cube_modEq_nine (k : ℤ) :
    ∃ a b : ℤ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ a ^ 2 + b ^ 3 ≡ k [ZMOD 9] := by
  have hrem : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
      k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
  rcases hrem with h | h | h | h | h | h | h | h | h
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
  · exact ⟨2, 2, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨1, by norm_num⟩⟩
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨3, by norm_num⟩⟩
  · exact ⟨2, 1, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨0, by norm_num⟩⟩
  · exact ⟨4, 2, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨2, by norm_num⟩⟩
  · exact ⟨4, 3, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨4, by norm_num⟩⟩
  · exact ⟨4, 1, by omega, by omega, by omega, by omega, modEq_nine_of_emod h ⟨1, by norm_num⟩⟩

/-- Every integer $k$ is congruent modulo $9$ to $a^2 + b^3$ for primal numbers
$a, b \in \mathrm{primalNumbers}$. -/
theorem exists_sq_add_cube_modEq_nine (k : ℤ) :
    ∃ a ∈ primalNumbers, ∃ b ∈ primalNumbers, a ^ 2 + b ^ 3 ≡ k [ZMOD 9] := by
  obtain ⟨a, b, ha1, ha9, hb1, hb9, hmod⟩ := exists_pos_primal_sq_add_cube_modEq_nine k
  refine ⟨a, ?_, b, ?_, hmod⟩ <;> rw [mem_primalNumbers_iff] <;> omega

/-- For every exponent $n \ge 2$ and all $z, x, k \in \mathbb{Z}$, $z^n + x^n \equiv k^n \pmod 9$
if and only if $z^{n+6} + x^{n+6} \equiv k^{n+6} \pmod 9$. -/
theorem fermat_pow_add_six_modEq_nine (z x k : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    (z ^ n + x ^ n ≡ k ^ n [ZMOD 9]) ↔ (z ^ (n + 6) + x ^ (n + 6) ≡ k ^ (n + 6) [ZMOD 9]) := by
  have hz := pow_add_six_modEq_nine_of_two_le z hn
  have hx := pow_add_six_modEq_nine_of_two_le x hn
  have hk := pow_add_six_modEq_nine_of_two_le k hn
  have hsum := hz.add hx
  exact ⟨fun h ↦ (hsum.trans h).trans hk.symm, fun h ↦ (hsum.symm.trans h).trans hk⟩

/-- Counterexample showing that leaving exponent $1$ on the right-hand side fails modulo $9$:
$0^2 + 2^2 \equiv 2^2 \pmod 9$, yet $0^{2+6} + 2^{2+6} \not\equiv 2 \pmod 9$. -/
theorem problem3_rhs_exponent_counterexample :
    (0 : ℤ) ^ 2 + 2 ^ 2 ≡ 2 ^ 2 [ZMOD 9] ∧ ¬ ((0 : ℤ) ^ (2 + 6) + 2 ^ (2 + 6) ≡ 2 [ZMOD 9]) := by
  decide

/-- Positive Pythagorean counterexample showing that even when $z, x, k \in \{1, \dots, 9\}$
satisfy exact equality $z^n + x^n = k^n$ over $\mathbb{Z}$ with $n \ge 2$, the right-hand side
without exponent fails modulo $9$: $3^2 + 4^2 = 5^2$, yet
$3^{2+6} + 4^{2+6} \not\equiv 5 \pmod 9$. -/
theorem problem3_rhs_exponent_pos_counterexample :
    (3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
      (3 : ℤ) ^ 2 + 4 ^ 2 ≡ 5 ^ 2 [ZMOD 9] ∧
      ¬ ((3 : ℤ) ^ (2 + 6) + 4 ^ (2 + 6) ≡ 5 [ZMOD 9]) := by
  decide

end Papers.arxiv_2205_09212
