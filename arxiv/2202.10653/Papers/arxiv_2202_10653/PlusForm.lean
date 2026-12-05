module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poo-Sung Park, "Multiplicative functions
   commutable with binary quadratic forms $x^2 \pm xy + y^2$", arXiv:2202.10653,
   https://arxiv.org/abs/2202.10653. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicative Functions Commuting with $x^2 + x y + y^2$

This file formalizes the classification of multiplicative arithmetic functions
$f : \mathbb{N} \to \mathbb{C}$ satisfying the functional equation
$$f(x^2 + x y + y^2) = f(x)^2 + f(x) f(y) + f(y)^2$$
for all positive integers $x, y$, proving unconditionally under standard Lean axioms that the
identity arithmetic function $f(n) = n$ is the unique such multiplicative function.

## Main declarations

* `Papers.arxiv_2202_10653.map_three_eq_three_of_map_sq_add_mul_add_sq`: evaluates $f(3) = 3$
  from $x = y = 1$.
* `Papers.arxiv_2202_10653.map_sq_eq_sq_of_not_dvd_three`: proves $f(n^2) = f(n)^2$ whenever
  $3 \nmid n$ by comparing $f(3 n^2) = f(n^2 + n \cdot n + n^2)$ with multiplicativity.
* `Papers.arxiv_2202_10653.map_eq_natCast_of_le_twenty_eight`: establishes the base range
  $f(n) = n$ for all $0 \le n \le 28$.
* `Papers.arxiv_2202_10653.map_eq_natCast_of_map_sq_add_mul_add_sq`: proves $f(n) = n$ for every
  $n \in \mathbb{N}$ by strong induction using paired representations by $x^2 + x y + y^2$ on odd
  and even integers $n \ge 29$.
* `Papers.arxiv_2202_10653.eq_id_of_map_sq_add_mul_add_sq`: main uniqueness theorem showing
  $f = \mathrm{id}$.
* `Papers.arxiv_2202_10653.map_sq_add_mul_add_sq_iff_eq_id` and
  `Papers.arxiv_2202_10653.isMultiplicative_and_map_sq_add_mul_add_sq_iff`: bidirectional
  characterizations witnessing that the identity function satisfies all hypotheses.

## Source correspondence

* Section 2, Theorem 2.1 (`main.tex`, lines 72–219 of
  `arXiv:2202.10653v1`): `eq_id_of_map_sq_add_mul_add_sq` and its supporting base-case and
  inductive lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_10653

/-- If a multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ satisfies
$f(x^2 + x y + y^2) = f(x)^2 + f(x) f(y) + f(y)^2$ for all positive integers $x, y$, then
$f(3) = 3$. -/
lemma map_three_eq_three_of_map_sq_add_mul_add_sq {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2) :
    f 3 = 3 := by
  have h := hcomm 1 1 zero_lt_one zero_lt_one
  norm_num [hf.map_one] at h
  exact h

/-- If a multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ commutes with
$x^2 + x y + y^2$ on positive integers, then $f(n^2) = f(n)^2$ for every natural number $n$ not
divisible by $3$. -/
lemma map_sq_eq_sq_of_not_dvd_three {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    {n : ℕ} (hn3 : ¬ 3 ∣ n) :
    f (n ^ 2) = f n ^ 2 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hn3 (h0 ▸ dvd_zero 3)
  have hcop : Nat.Coprime 3 (n ^ 2) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3).pow_right 2
  have hmul : f (3 * n ^ 2) = 3 * f (n ^ 2) := by
    rw [hf.map_mul_of_coprime hcop, map_three_eq_three_of_map_sq_add_mul_add_sq hf hcomm]
  have hquad := hcomm n n hn0 hn0
  have heq : n ^ 2 + n * n + n ^ 2 = 3 * n ^ 2 := by ring
  rw [heq, hmul] at hquad
  linear_combination hquad / 3

/-- Evaluates $f(m) = m$ when $m = x^2 + x y + y^2$ with $x, y > 0$ and $f(x) = x$, $f(y) = y$. -/
private lemma map_quad_nat {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    {x y m : ℕ} (hx : 0 < x) (hy : 0 < y) (hm : x ^ 2 + x * y + y ^ 2 = m)
    (hfx : f x = x) (hfy : f y = y) :
    f m = m := by
  have h := hcomm x y hx hy
  rw [hm, hfx, hfy] at h
  have hcast : ((x ^ 2 + x * y + y ^ 2 : ℕ) : ℂ) = m := congrArg Nat.cast hm
  push_cast at hcast
  exact h.trans hcast

/-- Evaluates $f(m) = m$ when $m = a b$ for coprime $a, b$ with $f(a) = a$ and $f(b) = b$. -/
private lemma map_mul_nat {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    {a b m : ℕ} (hcop : a.Coprime b) (hm : a * b = m) (hfa : f a = a) (hfb : f b = b) :
    f m = m := by
  rw [← hm, hf.map_mul_of_coprime hcop, hfa, hfb, Nat.cast_mul]

/-- Two simultaneous quadratic relations $z^2 + z b_i + b_i^2 = a^2 + a b_i + b_i^2$ with distinct
parameters $b_1 \ne b_2$ force $z = a$. -/
private lemma eq_of_two_quad_eq {z a b₁ b₂ : ℂ} (hb : b₁ ≠ b₂)
    (h1 : z ^ 2 + z * b₁ + b₁ ^ 2 = a ^ 2 + a * b₁ + b₁ ^ 2)
    (h2 : z ^ 2 + z * b₂ + b₂ ^ 2 = a ^ 2 + a * b₂ + b₂ ^ 2) :
    z = a := by
  have hmul : (z - a) * (b₁ - b₂) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hb))

/-- Deduces $f(n) = n$ from two known values $f(u_i^2 + u_i n + n^2) = u_i^2 + u_i n + n^2$ at
distinct positive integers $u_1 \ne u_2$ with $f(u_i) = u_i$. -/
private lemma map_eq_of_two_quad_nat {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    {n u₁ u₂ : ℕ} (hn : 0 < n) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu : u₁ ≠ u₂)
    (hfu₁ : f u₁ = u₁) (hfu₂ : f u₂ = u₂)
    (hfN₁ : f (u₁ ^ 2 + u₁ * n + n ^ 2) = ↑(u₁ ^ 2 + u₁ * n + n ^ 2))
    (hfN₂ : f (u₂ ^ 2 + u₂ * n + n ^ 2) = ↑(u₂ ^ 2 + u₂ * n + n ^ 2)) :
    f n = n := by
  have h1 := hcomm u₁ n hu₁ hn
  have h2 := hcomm u₂ n hu₂ hn
  rw [hfN₁, hfu₁] at h1
  rw [hfN₂, hfu₂] at h2
  push_cast at h1 h2
  refine eq_of_two_quad_eq (Nat.cast_injective.ne hu) ?_ ?_
  · linear_combination -h1
  · linear_combination -h2

/-- Determines $f(2) = 2$ and $f(5) = 5$ by solving the polynomial system arising from
$f(7), f(13), f(21), f(39), f(91)$. -/
private lemma map_two_and_five_eq {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2) :
    f 2 = 2 ∧ f 5 = 5 := by
  have hf1 : f 1 = (1 : ℕ) := by simp [hf.map_one]
  have hf3 : f 3 = (3 : ℕ) := by
    simpa using map_three_eq_three_of_map_sq_add_mul_add_sq hf hcomm
  have hf4 : f 4 = f 2 ^ 2 := map_sq_eq_sq_of_not_dvd_three hf hcomm (by decide : ¬ 3 ∣ 2)
  have hf13 : f 13 = (13 : ℕ) :=
    map_quad_nat hcomm (by decide) (by decide) (by decide : 1 ^ 2 + 1 * 3 + 3 ^ 2 = 13) hf1 hf3
  have hf7 : f 7 = 1 + f 2 + f 2 ^ 2 := by
    have h := hcomm 1 2 (by decide) (by decide)
    norm_num [hf.map_one] at h
    linear_combination h
  have hf21_mul : f 21 = 3 * f 7 := by
    have h := hf.map_mul_of_coprime (by decide : Nat.Coprime 3 7)
    norm_num at h
    rw [h, hf3]
    norm_num
  have hf21_quad : f 21 = 1 + f 2 ^ 2 + f 2 ^ 4 := by
    have h := hcomm 1 4 (by decide) (by decide)
    norm_num [hf.map_one, hf4] at h
    linear_combination h
  have ha_poly : (1 + f 2 + f 2 ^ 2) * (f 2 + 1) * (f 2 - 2) = 0 := by
    linear_combination -hf21_quad + hf21_mul + 3 * hf7
  have h39 : f 2 ^ 2 + f 2 * f 5 + f 5 ^ 2 = 39 := by
    have hmul : f 39 = (39 : ℕ) :=
      map_mul_nat hf (by decide) (by decide : 3 * 13 = 39) hf3 hf13
    have hquad := hcomm 2 5 (by decide) (by decide)
    norm_num at hmul hquad
    linear_combination -hquad + hmul
  have h91 : f 5 ^ 2 + 3 * f 2 * f 5 + 9 * f 2 ^ 2 = 13 * (1 + f 2 + f 2 ^ 2) := by
    have hf6 : f 6 = 3 * f 2 := by
      have h := hf.map_mul_of_coprime (by decide : Nat.Coprime 2 3)
      norm_num [hf3] at h
      linear_combination h
    have hmul := hf.map_mul_of_coprime (by decide : Nat.Coprime 7 13)
    have hquad := hcomm 5 6 (by decide) (by decide)
    norm_num [hf13, hf6] at hmul hquad
    linear_combination -hquad + hmul + 13 * hf7
  rcases mul_eq_zero.mp ha_poly with h12 | ha2
  · rcases mul_eq_zero.mp h12 with hquad | ha1
    · have hab : 2 * f 2 * f 5 = 8 * f 2 - 31 := by
        linear_combination h91 - h39 + 5 * hquad
      have ha_lin : f 2 = 87 / 26 := by
        linear_combination
          (4 * f 2 ^ 2 * h39 - (2 * f 2 * f 5 + 8 * f 2 - 31 + 2 * f 2 ^ 2) * hab -
              (4 * f 2 ^ 2 + 12 * f 2 - 170) * hquad) / (-338)
      rw [ha_lin] at hquad
      norm_num at hquad
    · have ha_val : f 2 = -1 := by linear_combination ha1
      rw [ha_val] at h39 h91
      have hb_val : f 5 = 17 := by linear_combination (h39 - h91) / 2
      rw [hb_val] at h39
      norm_num at h39
  · have ha_val : f 2 = 2 := by linear_combination ha2
    refine ⟨ha_val, ?_⟩
    rw [ha_val] at h39 h91
    linear_combination (h91 - h39) / 4

/-- If a multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ commutes with
$x^2 + x y + y^2$ on positive integers, then $f(n) = n$ for all natural numbers $n \le 28$. -/
lemma map_eq_natCast_of_le_twenty_eight {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    {n : ℕ} (hn : n ≤ 28) :
    f n = n := by
  obtain ⟨hf2_raw, hf5_raw⟩ := map_two_and_five_eq hf hcomm
  have hf1 : f 1 = (1 : ℕ) := by simp [hf.map_one]
  have hf2 : f 2 = (2 : ℕ) := by simpa using hf2_raw
  have hf3 : f 3 = (3 : ℕ) := by
    simpa using map_three_eq_three_of_map_sq_add_mul_add_sq hf hcomm
  have hf4 : f 4 = (4 : ℕ) := by
    have h := map_sq_eq_sq_of_not_dvd_three hf hcomm (by decide : ¬ 3 ∣ 2)
    norm_num [hf2_raw] at h ⊢
    exact h
  have hf5 : f 5 = (5 : ℕ) := by simpa using hf5_raw
  have hf6 : f 6 = (6 : ℕ) := map_mul_nat hf (by decide) rfl hf2 hf3
  have hf7 : f 7 = (7 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf1 hf2
  have hf13 : f 13 = (13 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf1 hf3
  have hf16 : f 16 = (16 : ℕ) := by
    have h := map_sq_eq_sq_of_not_dvd_three hf hcomm (by decide : ¬ 3 ∣ 4)
    rw [hf4] at h
    norm_num at h ⊢
    exact h
  have hf19 : f 19 = (19 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf2 hf3
  have hf21 : f 21 = (21 : ℕ) := map_mul_nat hf (by decide) rfl hf3 hf7
  have hf25 : f 25 = (25 : ℕ) := by
    have h := map_sq_eq_sq_of_not_dvd_three hf hcomm (by decide : ¬ 3 ∣ 5)
    norm_num [hf5_raw] at h ⊢
    exact h
  have hf27 : f 27 = (27 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf3 hf3
  have hf43 : f 43 = (43 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf1 hf6
  have hf84 : f 84 = (84 : ℕ) := map_mul_nat hf (by decide) rfl hf4 hf21
  have hf129 : f 129 = (129 : ℕ) := map_mul_nat hf (by decide) rfl hf3 hf43
  have hf8 : f 8 = (8 : ℕ) :=
    map_eq_of_two_quad_nat hcomm (by decide) (by decide) (by decide) (by decide) hf2 hf5 hf84 hf129
  have hf9 : f 9 = (9 : ℕ) := by
    have hf63 : f 63 = (63 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf3 hf6
    have hmul := hf.map_mul_of_coprime (by decide : Nat.Coprime 7 9)
    rw [hf7] at hmul
    norm_num at hf63 hmul ⊢
    linear_combination (hf63 - hmul) / 7
  have hf133 : f 133 = (133 : ℕ) := map_mul_nat hf (by decide) rfl hf7 hf19
  have hf247 : f 247 = (247 : ℕ) := map_mul_nat hf (by decide) rfl hf13 hf19
  have hf11 : f 11 = (11 : ℕ) :=
    map_eq_of_two_quad_nat hcomm (by decide) (by decide) (by decide) (by decide) hf1 hf7 hf133 hf247
  have hf399 : f 399 = (399 : ℕ) := map_mul_nat hf (by decide) rfl hf21 hf19
  have hf427 : f 427 = (427 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf3 hf19
  have hf17 : f 17 = (17 : ℕ) :=
    map_eq_of_two_quad_nat hcomm (by decide) (by decide) (by decide) (by decide) hf5 hf6 hf399 hf427
  have hf79 : f 79 = (79 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf3 hf7
  have hf193 : f 193 = (193 : ℕ) := map_quad_nat hcomm (by decide) (by decide) rfl hf7 hf9
  have hf553 : f 553 = (553 : ℕ) := map_mul_nat hf (by decide) rfl hf7 hf79
  have hf579 : f 579 = (579 : ℕ) := map_mul_nat hf (by decide) rfl hf3 hf193
  have hf23 : f 23 = (23 : ℕ) :=
    map_eq_of_two_quad_nat hcomm (by decide) (by decide) (by decide) (by decide) hf1 hf2 hf553 hf579
  interval_cases n
  · simp
  · exact hf1
  · exact hf2
  · exact hf3
  · exact hf4
  · exact hf5
  · exact hf6
  · exact hf7
  · exact hf8
  · exact hf9
  · exact map_mul_nat hf (by decide) rfl hf2 hf5
  · exact hf11
  · exact map_mul_nat hf (by decide) rfl hf4 hf3
  · exact hf13
  · exact map_mul_nat hf (by decide) rfl hf2 hf7
  · exact map_mul_nat hf (by decide) rfl hf3 hf5
  · exact hf16
  · exact hf17
  · exact map_mul_nat hf (by decide) rfl hf2 hf9
  · exact hf19
  · exact map_mul_nat hf (by decide) rfl hf4 hf5
  · exact hf21
  · exact map_mul_nat hf (by decide) rfl hf2 hf11
  · exact hf23
  · exact map_mul_nat hf (by decide) rfl hf8 hf3
  · exact hf25
  · exact map_mul_nat hf (by decide) rfl hf2 hf13
  · exact hf27
  · exact map_mul_nat hf (by decide) rfl hf4 hf7

/-- Converts an equality $x^2 + x y + y^2 = u^2 + u v + v^2$ of positive integers where $f$ is
already known on $y, u, v$ into the complex quadratic relation
$f(x)^2 + f(x) y + y^2 = x^2 + x y + y^2$. -/
private lemma quad_self_eq_of_quad_nat_eq {f : ArithmeticFunction ℂ}
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hfy : f y = y) (hfu : f u = u) (hfv : f v = v)
    (heq : x ^ 2 + x * y + y ^ 2 = u ^ 2 + u * v + v ^ 2) :
    f x ^ 2 + f x * y + (y : ℂ) ^ 2 = (x : ℂ) ^ 2 + (x : ℂ) * y + (y : ℂ) ^ 2 := by
  have h1 := hcomm x y hx hy
  have h2 := hcomm u v hu hv
  rw [heq, hfy] at h1
  rw [hfu, hfv] at h2
  have hcast : ((x ^ 2 + x * y + y ^ 2 : ℕ) : ℂ) = ↑(u ^ 2 + u * v + v ^ 2) :=
    congrArg Nat.cast heq
  push_cast at hcast
  linear_combination h2 - h1 - hcast

/-- Every multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ commuting with
$x^2 + x y + y^2$ on positive integers satisfies $f(n) = n$ for all $n \in \mathbb{N}$. -/
lemma map_eq_natCast_of_map_sq_add_mul_add_sq {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2)
    (n : ℕ) :
    f n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 28
    · exact map_eq_natCast_of_le_twenty_eight hf hcomm hn
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 15 := ⟨k - 15, by omega⟩
        have hb : ((m + 8 : ℕ) : ℂ) ≠ ((m + 1 : ℕ) : ℂ) :=
          Nat.cast_injective.ne (by omega)
        refine eq_of_two_quad_eq hb ?_ ?_
        · exact quad_self_eq_of_quad_nat_eq hcomm (by omega) (by omega)
            (u := 2 * m + 22) (v := m + 18) (by omega) (by omega)
            (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) (by ring)
        · exact quad_self_eq_of_quad_nat_eq hcomm (by omega) (by omega)
            (u := 2 * m + 14) (v := m + 21) (by omega) (by omega)
            (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) (by ring)
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 14 := ⟨k - 14, by omega⟩
        have hb : ((m + 11 : ℕ) : ℂ) ≠ ((m + 4 : ℕ) : ℂ) :=
          Nat.cast_injective.ne (by omega)
        refine eq_of_two_quad_eq hb ?_ ?_
        · exact quad_self_eq_of_quad_nat_eq hcomm (by omega) (by omega)
            (u := 2 * m + 25) (v := m + 16) (by omega) (by omega)
            (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) (by ring)
        · exact quad_self_eq_of_quad_nat_eq hcomm (by omega) (by omega)
            (u := 2 * m + 17) (v := m + 19) (by omega) (by omega)
            (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) (by ring)

/-- Any multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ satisfying
$f(x^2 + x y + y^2) = f(x)^2 + f(x) f(y) + f(y)^2$ for all positive integers $x, y$ is the
identity arithmetic function. -/
theorem eq_id_of_map_sq_add_mul_add_sq {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (hcomm : ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2) :
    f = (ArithmeticFunction.id : ArithmeticFunction ℂ) := by
  ext n
  simp [map_eq_natCast_of_map_sq_add_mul_add_sq hf hcomm n]

/-- A multiplicative arithmetic function $f : \mathbb{N} \to \mathbb{C}$ commutes with the
quadratic form $x^2 + x y + y^2$ on positive integers if and only if $f$ is the identity
arithmetic function. -/
theorem map_sq_add_mul_add_sq_iff_eq_id {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) :
    (∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2) ↔
      f = (ArithmeticFunction.id : ArithmeticFunction ℂ) := by
  refine ⟨eq_id_of_map_sq_add_mul_add_sq hf, ?_⟩
  rintro rfl x y _ _
  simp

/-- An arithmetic function $f : \mathbb{N} \to \mathbb{C}$ is multiplicative and commutes with
$x^2 + x y + y^2$ on positive integers if and only if $f$ is the identity arithmetic function. -/
theorem isMultiplicative_and_map_sq_add_mul_add_sq_iff {f : ArithmeticFunction ℂ} :
    (f.IsMultiplicative ∧ ∀ x y : ℕ, 0 < x → 0 < y →
      f (x ^ 2 + x * y + y ^ 2) = f x ^ 2 + f x * f y + f y ^ 2) ↔
      f = (ArithmeticFunction.id : ArithmeticFunction ℂ) := by
  refine ⟨fun ⟨hf, hcomm⟩ ↦ eq_id_of_map_sq_add_mul_add_sq hf hcomm, ?_⟩
  rintro rfl
  refine ⟨ArithmeticFunction.isMultiplicative_id.natCast, fun x y _ _ ↦ ?_⟩
  simp

end Papers.arxiv_2202_10653
