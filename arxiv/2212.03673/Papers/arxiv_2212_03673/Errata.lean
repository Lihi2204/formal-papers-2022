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

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import Papers.arxiv_2212_03673.QuadraticModExp

import PaperLib.NumberTheory.Polynomial.ModularRoots.SchmidtStewart
import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Papers.arxiv_2212_03673.Basic

/-!
# Counterexamples for Proof-Step Discrepancies (`arXiv:2212.03673`)

Formal counterexamples on genuine mathematical carriers (satisfying every standing and local
assumption of `main.tex`, `arXiv:2212.03673`) refuting four
intermediate proof-step claims while confirming the main theorem statements remain true as
repaired in `LinearForms.lean`, `QuadraticForms.lean`, and `SquarePlusPractical.lean`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.erratum_poly_cong_modulus_counterexample` and
  `Papers.arxiv_2212_03673.erratum_poly_cong_modulus_witness_eight`: counterexamples to the CRT
  modulus `d * ∏ t ∈ T, t` in the proof of Proposition 2.1 (`main.tex` lines 56, 58) using
  `P = X ^ 2 - X` (`d = 2`, `T = {3}`, modulus `6`, `m = 2 ^ (2 * k + 1)`).
- `Papers.arxiv_2212_03673.erratum_quad_sigma_ineq_counterexample`: counterexample to the
  reversed inequality
  `σ(p_1^{a_1} ⋯ p_{i-1}^{a_{i-1}}) + 1 ≥ σ(p_1^{m_q(p_1)} ⋯ p_{i-1}^{m_q(p_{i-1})}) + 1` in the
  proof of Theorem 2.5 (`main.tex` line 110) using `q = 22050 * X ^ 2 + 2` at `n = 2` (6th prime
  `13 = Nat.nth Nat.Prime 5`, `a_1 = 1 < 2 = m_q(2)`, giving `4 < 8`).
- `Papers.arxiv_2212_03673.erratum_quad_upper_bound_counterexample` and
  `Papers.arxiv_2212_03673.erratum_quad_nonpos_eval_counterexample`: counterexamples to the
  bounding chain `n * (a + b + c) ≥ q(n) / n` and the unguarded positivity of `q(n)` for
  `1 ≤ n ≤ D` in the proof of Theorem 2.5 (`main.tex` lines 113–115), using
  `q = 6 * X ^ 2 - 5 * X + 1` (with `m_q(2) = ∞`, practical obstruction number `2`, and `n = 2`)
  and `q₀ = X ^ 2 - 1` (at `n = 1`).
- `Papers.arxiv_2212_03673.erratum_sq_plus_practical_two_counterexample`,
  `Papers.arxiv_2212_03673.erratum_sq_plus_practical_two_infinite`,
  `Papers.arxiv_2212_03673.erratum_sq_plus_practical_three_counterexample`,
  `Papers.arxiv_2212_03673.erratum_sq_plus_practical_three_infinite`,
  `Papers.arxiv_2212_03673.erratum_sq_plus_practical_six_counterexample`, and
  `Papers.arxiv_2212_03673.erratum_sq_plus_practical_six_infinite`: counterexamples to the
  `24 * n + 2` (`24 * n + 1` non-square), `24 * n + 11`, and `24 * n + 14` progressions in the
  proof of Theorem 3.3 (`main.tex` lines 187, 190, 199), all failing at `P = 2`.

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex` lines 56, 58):
    `Papers.arxiv_2212_03673.erratum_poly_cong_modulus_counterexample`,
    `Papers.arxiv_2212_03673.erratum_poly_cong_modulus_witness_eight`.
  - Subsection 2.2 (`main.tex` line 110):
    `Papers.arxiv_2212_03673.erratum_quad_sigma_ineq_counterexample`.
  - Subsection 2.2 (`main.tex` lines 113–115):
    `Papers.arxiv_2212_03673.erratum_quad_upper_bound_counterexample`,
    `Papers.arxiv_2212_03673.erratum_quad_nonpos_eval_counterexample`.
  - Section 3 (`main.tex` lines 187, 190, 199):
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_two_counterexample`,
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_two_infinite`,
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_three_counterexample`,
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_three_infinite`,
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_six_counterexample`,
    `Papers.arxiv_2212_03673.erratum_sq_plus_practical_six_infinite`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_03673

open Finset Polynomial PaperLib.Polynomial
open scoped ArithmeticFunction.sigma

/-! ### Erratum 1: CRT Modulus in Polynomial Non-Practicality Proof -/

private lemma two_pow_odd_mod_six {k : ℕ} (hk : 1 ≤ k) : 2 ^ (2 * k + 1) ≡ 2 [MOD 6] := by
  have h2 : 2 ^ (2 * k + 1) ≡ 2 [MOD 2] := by
    have hdvd1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    rw [Nat.ModEq]
    omega
  have h3 : ∀ m : ℕ, 2 ^ (2 * m + 1) ≡ 2 [MOD 3] := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
        norm_num
      rw [hpow]
      have h4 : 4 ≡ 1 [MOD 3] := by decide
      simpa using h4.mul ih
  have h3k := h3 k
  rw [Nat.ModEq] at h2 h3k ⊢
  omega

/-- Concrete witness `m = 8` for `P = X ^ 2 - X` (`d = 2`, `d * ∏ t = 6`): `8 ≡ 2 [MOD 6]` has
`P(8) = 56`, which is divisible by `4` and is practical. -/
theorem erratum_poly_cong_modulus_witness_eight :
    let P : ℤ[X] := X ^ 2 - X
    P.degree = 2 ∧ 0 < P.leadingCoeff ∧
      (∀ k : ℕ, 1 ≤ k → (2 : ℤ) ∣ P.eval (k : ℤ)) ∧
      P.eval 2 = 2 ∧ P.eval 3 = 6 ∧
      8 ≡ 2 [MOD 6] ∧ (4 : ℤ) ∣ P.eval 8 ∧ P.eval 8 = 56 ∧ (56 : ℕ).IsPractical := by
  let P : ℤ[X] := X ^ 2 - X
  have hdeg : P.degree = 2 := by
    have h1 : (X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by simp
    rw [show P = X ^ 2 + (-X) from sub_eq_add_neg _ _,
      degree_add_eq_left_of_degree_lt (by simp [degree_neg])]
    simp
  have hnat : P.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hlc : 0 < P.leadingCoeff := by
    have hlead : P.leadingCoeff = 1 := by
      rw [leadingCoeff, hnat]
      norm_num [P, coeff_X_pow, coeff_X]
    omega
  have hdvd2 : ∀ k : ℕ, 1 ≤ k → (2 : ℤ) ∣ P.eval (k : ℤ) := by
    intro k _
    have hev : P.eval (k : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      simp [P]
      ring
    rw [hev]
    rcases Int.even_or_odd (k : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * ((k : ℤ) - 1), by rw [hr]; ring⟩
    · exact ⟨(k : ℤ) * r, by rw [hr]; ring⟩
  refine ⟨hdeg, hlc, hdvd2, by norm_num [P], by norm_num [P], by decide, by norm_num [P],
    by norm_num [P], ?_⟩
  have h56 : (56 : ℕ) = 8 * 7 := by decide
  have hσ8 : σ 1 8 = 15 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [h56]
  exact PaperLib.Nat.isPractical_eight.mul_of_le_one_add_sigma (by decide) (by omega)

/-- Infinite family of counterexamples to the CRT modulus `d * ∏ t ∈ T, t` (`P = X ^ 2 - X`):
the gcd over `{1, 2, ...}` is `d = 2`, `T = {3}`, `d * ∏ t ∈ T, t = 6`, and `n = 2` matches
`v_2(P(2)) = 1` and `3 ∤ P(2)`, yet every `m = 2 ^ (2 * k + 1)` (`1 ≤ k`) satisfies
`m ≡ 2 [MOD 6]`, `4 ∣ P(m)`, and `P(m)` is practical. -/
theorem erratum_poly_cong_modulus_counterexample (k : ℕ) (hk : 1 ≤ k) :
    let P : ℤ[X] := X ^ 2 - X
    let m : ℕ := 2 ^ (2 * k + 1)
    P.degree = 2 ∧ 0 < P.leadingCoeff ∧
      (∀ n : ℕ, 1 ≤ n → (2 : ℤ) ∣ P.eval (n : ℤ)) ∧
      (∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ P.eval (n : ℤ)) → d ∣ 2) ∧
      ((2 : ℤ) ∣ P.eval 2 ∧ ¬ (4 : ℤ) ∣ P.eval 2 ∧ ¬ (3 : ℤ) ∣ P.eval 2) ∧
      m ≡ 2 [MOD 6] ∧ ¬ m ≡ 2 [MOD 12] ∧
      (4 : ℤ) ∣ P.eval (m : ℤ) ∧
      0 < P.eval (m : ℤ) ∧ (P.eval (m : ℤ)).natAbs.IsPractical := by
  let P : ℤ[X] := X ^ 2 - X
  let m : ℕ := 2 ^ (2 * k + 1)
  rcases erratum_poly_cong_modulus_witness_eight with ⟨hdeg, hlc, hdvd2, hp2, _, _, _, _, _⟩
  have hgcd : ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ P.eval (n : ℤ)) → d ∣ 2 := by
    intro d hd
    have h2 : (d : ℤ) ∣ P.eval 2 := hd 2 (by decide)
    rw [hp2] at h2
    exact Int.ofNat_dvd.mp h2
  have hm_ge8 : 8 ≤ m := by
    calc 8 = 2 ^ (2 * 1 + 1) := by decide
      _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm_mod6 : m ≡ 2 [MOD 6] := two_pow_odd_mod_six hk
  have h4m : 4 ∣ m := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hm_not12 : ¬ m ≡ 2 [MOD 12] := by
    intro hmod
    have h4_mod : m ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr h4m
    have h4_2 : m ≡ 2 [MOD 4] := hmod.of_dvd (by decide)
    have h02 : 0 ≡ 2 [MOD 4] := h4_mod.symm.trans h4_2
    revert h02
    decide
  have hev_m : P.eval (m : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
    have hm1 : 1 ≤ m := by omega
    simp only [P, eval_sub, eval_pow, eval_X]
    rw [Nat.cast_mul, Nat.cast_sub hm1]
    ring
  have hdvd4_eval : (4 : ℤ) ∣ P.eval (m : ℤ) := by
    have h4nat : 4 ∣ m * (m - 1) := dvd_mul_of_dvd_left h4m (m - 1)
    rw [hev_m]
    exact_mod_cast h4nat
  have hev_pos : 0 < P.eval (m : ℤ) := by
    rw [hev_m]
    exact_mod_cast Nat.mul_pos (by omega) (by omega : 0 < m - 1)
  have hnatAbs_eq : (P.eval (m : ℤ)).natAbs = m * (m - 1) := by
    rw [hev_m]
    exact Int.natAbs_natCast (m * (m - 1))
  have hm_prac : m.IsPractical := PaperLib.Nat.IsPractical.two_pow (2 * k + 1)
  have hσm : σ 1 m = 2 ^ (2 * k + 2) - 1 := by
    dsimp [m]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    have hgeom := geom_sum_mul_add (1 : ℕ) (2 * k + 2)
    norm_num at hgeom
    omega
  have hm_sub_le : m - 1 ≤ 1 + σ 1 m := by
    have hm_lt : m < 2 ^ (2 * k + 2) := by
      dsimp [m]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hprac_eval : (P.eval (m : ℤ)).natAbs.IsPractical := by
    rw [hnatAbs_eq]
    exact hm_prac.mul_of_le_one_add_sigma (by omega) hm_sub_le
  refine ⟨hdeg, hlc, hdvd2, hgcd, ⟨?_, ?_, ?_⟩, hm_mod6, hm_not12, hdvd4_eval, hev_pos, hprac_eval⟩
  · rw [hp2]
  · rw [hp2]; decide
  · rw [hp2]; decide

/-! ### Erratum 2: Reversed Sigma Inequality in Forward Direction of Quadratic Theorem -/

private lemma quad_22050_eval (x : ℤ) :
    (C 22050 * X ^ 2 + C 2 : ℤ[X]).eval x = 22050 * x ^ 2 + 2 := by
  simp

private lemma quad_22050_mod_zero {p : ℕ} (hp_dvd : p ∣ 22050) (hp_ndvd : ¬ p ∣ 2) :
    quadModMaxExp (C 22050 * X ^ 2 + C 2 : ℤ[X]) p = 0 := by
  refine (quadModMaxExp_eq_zero_iff _ p).mpr fun n hdvd ↦ ?_
  rw [quad_22050_eval] at hdvd
  have hp_dvd_coeff : (p : ℤ) ∣ 22050 * (n : ℤ) ^ 2 :=
    dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hp_dvd) ((n : ℤ) ^ 2)
  have hp2 : (p : ℤ) ∣ 2 := (dvd_add_right hp_dvd_coeff).mp hdvd
  exact hp_ndvd (Int.ofNat_dvd.mp hp2)

private lemma quad_22050_mod_zero_zmod {p : ℕ}
    (hno : ∀ x : ZMod p, (22050 : ZMod p) * x ^ 2 + 2 ≠ 0) :
    quadModMaxExp (C 22050 * X ^ 2 + C 2 : ℤ[X]) p = 0 := by
  refine (quadModMaxExp_eq_zero_iff _ p).mpr fun n hdvd ↦ ?_
  rw [quad_22050_eval] at hdvd
  have hz : (((22050 * (n : ℤ) ^ 2 + 2 : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hz
  exact hno (n : ZMod p) hz

private lemma quad_22050_mod_thirteen :
    quadModMaxExp (C 22050 * X ^ 2 + C 2 : ℤ[X]) 13 = ⊤ := by
  let q : ℤ[X] := C 22050 * X ^ 2 + C 2
  have h13 : Nat.Prime 13 := by decide
  have hdeg : q.degree = 2 := by
    have hlt : (C 2 : ℤ[X]).degree < (C 22050 * X ^ 2 : ℤ[X]).degree := by
      calc (C 2 : ℤ[X]).degree ≤ 0 := degree_C_le
        _ < 2 := by norm_num
        _ = (C 22050 * X ^ 2 : ℤ[X]).degree := (degree_C_mul_X_pow 2 (by decide)).symm
    rw [show q = C 22050 * X ^ 2 + C 2 from rfl, degree_add_eq_left_of_degree_lt hlt,
      degree_C_mul_X_pow 2 (by decide)]
    norm_num
  have hdisc : q.discr = -176400 := by
    rw [discr_of_degree_eq_two hdeg]
    simp [q, coeff_X_pow]
  have h13_ndvd_disc : ¬ (13 : ℤ) ∣ q.discr := by
    rw [hdisc]
    decide
  have hderiv : ∀ x : ℤ, (13 : ℤ) ∣ q.eval x → ¬ (13 : ℤ) ∣ q.derivative.eval x := by
    intro x hx hdx
    apply h13_ndvd_disc
    have hcoeff2 : q.coeff 2 = 22050 := by simp [q, coeff_X_pow]
    have hderiv_eq : q.derivative = C 44100 * X := by
      simp [q]
      ring
    have hid : q.discr = (q.derivative.eval x) ^ 2 - 4 * q.coeff 2 * q.eval x := by
      rw [hdisc, hderiv_eq, quad_22050_eval, hcoeff2]
      simp
      ring
    rw [hid]
    exact dvd_sub (dvd_pow hdx two_ne_zero) (dvd_mul_of_dvd_right hx _)
  refine (quadModMaxExp_eq_top_iff q 13).mpr fun k ↦ ?_
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨5, ?_⟩
      change (13 : ℤ) ^ 1 ∣ q.eval 5
      rw [quad_22050_eval]
      decide
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases ih with ⟨n_k, hn_k⟩
      have h13_eval : (13 : ℤ) ∣ q.eval (n_k : ℤ) :=
        dvd_trans (dvd_pow_self (13 : ℤ) hk0) hn_k
      obtain ⟨x, ⟨_, hx_eval⟩, _⟩ :=
        existsUnique_lift_mod_prime_pow q h13 hk (n_k : ℤ) hn_k (hderiv (n_k : ℤ) h13_eval)
      have h13k1 : NeZero (13 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) h13.ne_zero⟩
      refine ⟨x.val, ?_⟩
      have hx_val : ((x.val : ℕ) : ZMod (13 ^ (k + 1))) = x := ZMod.natCast_zmod_val x
      have hev : (q.map (Int.castRingHom (ZMod (13 ^ (k + 1))))).eval
          (x.val : ZMod (13 ^ (k + 1))) = 0 := by
        simpa [hx_val] using hx_eval
      rw [eval_map,
        show ((x.val : ℕ) : ZMod (13 ^ (k + 1))) =
          Int.castRingHom (ZMod (13 ^ (k + 1))) (x.val : ℤ) from by simp,
        eval₂_at_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hev
      exact_mod_cast hev

/-- Counterexample to the reversed inequality
`σ(p_1^{a_1} ⋯ p_{i-1}^{a_{i-1}}) + 1 ≥ σ(p_1^{m_q(p_1)} ⋯ p_{i-1}^{m_q(p_{i-1})}) + 1`:
`q = 22050 * X ^ 2 + 2` satisfies `m_q(2) = 2`, `m_q(3) = m_q(5) = m_q(7) = m_q(11) = 0`,
`m_q(13) = ∞` (0-indexed `Nat.nth Nat.Prime 5 = 13`, the 6th prime), obstruction number `52` (not
practical since `13 > σ(4) + 1 = 8`), and at `n = 2` we have `q(2) = 88202 > 52` with
`v_2(q(2)) = 1 < 2`, giving `σ(2) + 1 = 4 < 8 = σ(4) + 1`. -/
theorem erratum_quad_sigma_ineq_counterexample :
    let q : ℤ[X] := C 22050 * X ^ 2 + C 2
    q.degree = 2 ∧ 0 < q.leadingCoeff ∧
      quadModMaxExp q 2 = 2 ∧ quadModMaxExp q 3 = 0 ∧ quadModMaxExp q 5 = 0 ∧
      quadModMaxExp q 7 = 0 ∧ quadModMaxExp q 11 = 0 ∧ quadModMaxExp q 13 = ⊤ ∧
      quadObstructionIdx q = 5 ∧ quadObstructionNumber q = 52 ∧ ¬ (52 : ℕ).IsPractical ∧
      Nat.nth Nat.Prime 5 > 1 + σ 1 (∏ i ∈ Finset.range 5,
        (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) ∧
      q.eval 2 = 88202 ∧ 52 < 88202 ∧
      (88202 : ℕ).factorization 2 = 1 ∧
      (∏ i ∈ Finset.range 5,
        (Nat.nth Nat.Prime i) ^ ((88202 : ℕ).factorization (Nat.nth Nat.Prime i))) = 2 ∧
      (∏ i ∈ Finset.range 5,
        (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) = 4 ∧
      σ 1 2 + 1 < σ 1 4 + 1 := by
  let q : ℤ[X] := C 22050 * X ^ 2 + C 2
  have hdeg : q.degree = 2 := by
    have hlt : (C 2 : ℤ[X]).degree < (C 22050 * X ^ 2 : ℤ[X]).degree := by
      calc (C 2 : ℤ[X]).degree ≤ 0 := degree_C_le
        _ < 2 := by norm_num
        _ = (C 22050 * X ^ 2 : ℤ[X]).degree := (degree_C_mul_X_pow 2 (by decide)).symm
    rw [show q = C 22050 * X ^ 2 + C 2 from rfl, degree_add_eq_left_of_degree_lt hlt,
      degree_C_mul_X_pow 2 (by decide)]
    norm_num
  have hnat : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hlc : 0 < q.leadingCoeff := by
    have hc : q.leadingCoeff = 22050 := by
      rw [leadingCoeff, hnat]
      simp [q, coeff_X_pow]
    omega
  have hm2 : quadModMaxExp q 2 = 2 := by
    refine (quadModMaxExp_eq_coe_iff q 2 2).mpr ⟨⟨1, ?_⟩, fun n hdvd ↦ ?_⟩
    · rw [quad_22050_eval]
      decide
    · rw [quad_22050_eval] at hdvd
      have hz : (((22050 * (n : ℤ) ^ 2 + 2 : ℤ)) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (by simpa using hdvd)
      push_cast at hz
      have hno : ∀ x : ZMod 8, (22050 : ZMod 8) * x ^ 2 + 2 ≠ 0 := by decide
      exact hno (n : ZMod 8) hz
  have hm3 : quadModMaxExp q 3 = 0 := quad_22050_mod_zero (by decide) (by decide)
  have hm5 : quadModMaxExp q 5 = 0 := quad_22050_mod_zero (by decide) (by decide)
  have hm7 : quadModMaxExp q 7 = 0 := quad_22050_mod_zero (by decide) (by decide)
  have hm11 : quadModMaxExp q 11 = 0 := quad_22050_mod_zero_zmod (p := 11) (by decide)
  have hm13 : quadModMaxExp q 13 = ⊤ := quad_22050_mod_thirteen
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  have hp2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  have hp3 : Nat.nth Nat.Prime 3 = 7 := by
    have hcount : Nat.count Nat.Prime 7 = 3 := by
      rw [Nat.count_eq_card_filter_range]
      decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 7)]
  have hp4 : Nat.nth Nat.Prime 4 = 11 := by
    have hcount : Nat.count Nat.Prime 11 = 4 := by
      rw [Nat.count_eq_card_filter_range]
      decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 11)]
  have hp5 : Nat.nth Nat.Prime 5 = 13 := by
    have hcount : Nat.count Nat.Prime 13 = 5 := by
      rw [Nat.count_eq_card_filter_range]
      decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 13)]
  have hleast : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} 5 := by
    refine ⟨by simpa [hp5] using hm13, fun i hi ↦ ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    interval_cases i
    · change quadModMaxExp q (Nat.nth Nat.Prime 0) = ⊤ at hi
      rw [hp0, hm2] at hi; exact absurd hi (by decide)
    · change quadModMaxExp q (Nat.nth Nat.Prime 1) = ⊤ at hi
      rw [hp1, hm3] at hi; exact absurd hi (by decide)
    · change quadModMaxExp q (Nat.nth Nat.Prime 2) = ⊤ at hi
      rw [hp2, hm5] at hi; exact absurd hi (by decide)
    · change quadModMaxExp q (Nat.nth Nat.Prime 3) = ⊤ at hi
      rw [hp3, hm7] at hi; exact absurd hi (by decide)
    · change quadModMaxExp q (Nat.nth Nat.Prime 4) = ⊤ at hi
      rw [hp4, hm11] at hi; exact absurd hi (by decide)
  have hidx : quadObstructionIdx q = 5 := (isLeast_quadObstructionIdx hdeg).unique hleast
  have he0 : quadModExp q 2 = 2 := by rw [quadModExp_def, hm2]; rfl
  have he1 : quadModExp q 3 = 0 := by rw [quadModExp_def, hm3]; rfl
  have he2 : quadModExp q 5 = 0 := by rw [quadModExp_def, hm5]; rfl
  have he3 : quadModExp q 7 = 0 := by rw [quadModExp_def, hm7]; rfl
  have he4 : quadModExp q 11 = 0 := by rw [quadModExp_def, hm11]; rfl
  have hprod_m :
      (∏ i ∈ Finset.range 5, (Nat.nth Nat.Prime i) ^ quadModExp q (Nat.nth Nat.Prime i)) = 4 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    rw [hp0, hp1, hp2, hp3, hp4, he0, he1, he2, he3, he4]
    norm_num
  have hobs : quadObstructionNumber q = 52 := by
    rw [quadObstructionNumber_eq_of_isLeast hdeg hleast, hprod_m, hp5]
  have hnot52 : ¬ (52 : ℕ).IsPractical := by
    rw [show (52 : ℕ) = 4 * 13 by decide]
    refine not_isPractical_mul_of_primeFactors_gt (by decide) (by decide) fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 13 := Nat.dvd_of_mem_primeFactors hp
    have hp_eq : p = 13 := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hp_dvd
    have hσ4 : σ 1 4 = 7 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide,
        ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
      norm_num [Finset.sum_range_succ]
    omega
  have hfac2 : (88202 : ℕ).factorization 2 = 1 := by
    have heq : (88202 : ℕ) = 2 ^ 1 * 44101 := by decide
    have hp2' : Nat.Prime 2 := Nat.prime_two
    rw [heq, Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      hp2'.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have hfac_zero : ∀ p ∈ ({3, 5, 7, 11} : Finset ℕ), (88202 : ℕ).factorization p = 0 := by
    intro p hp
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    fin_cases hp <;> decide
  have hprod_a :
      (∏ i ∈ Finset.range 5,
        (Nat.nth Nat.Prime i) ^ ((88202 : ℕ).factorization (Nat.nth Nat.Prime i))) = 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    rw [hp0, hp1, hp2, hp3, hp4, hfac2,
      hfac_zero 3 (by decide), hfac_zero 5 (by decide), hfac_zero 7 (by decide),
      hfac_zero 11 (by decide)]
    norm_num
  have hσ2 : σ 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.prime_two.divisors]
    decide
  have hσ4 : σ 1 4 = 7 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  refine ⟨hdeg, hlc, hm2, hm3, hm5, hm7, hm11, hm13, hidx, hobs, hnot52, ?_,
    by rw [quad_22050_eval]; norm_num, by decide, hfac2, hprod_a, hprod_m, by omega⟩
  rw [hp5, hprod_m, hσ4]
  decide

/-! ### Erratum 3: Upper-Bound Chain and Positivity in Backward Direction of Quadratic Theorem -/

private lemma quadModMaxExp_two_top_of_hensel {q : ℤ[X]} (hq : q.degree = 2)
    (heval1 : (2 : ℤ) ∣ q.eval 1) (hdisc : ¬ (2 : ℤ) ∣ q.discr) :
    quadModMaxExp q 2 = ⊤ := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hderiv : ∀ x : ℤ, (2 : ℤ) ∣ q.eval x → ¬ (2 : ℤ) ∣ q.derivative.eval x := by
    intro x hx hdx
    apply hdisc
    have hnat : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hq
    have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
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
    have hderiv_eq : q.derivative = C (2 * q.coeff 2) * X + C (q.coeff 1) := by
      conv_lhs => rw [hq_eq]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
      rw [show 2 - 1 = 1 from rfl, pow_one, ← mul_assoc, ← C_mul, mul_comm (q.coeff 2) 2]
    have hid : q.discr = (q.derivative.eval x) ^ 2 - 4 * q.coeff 2 * q.eval x := by
      rw [discr_of_degree_eq_two hq]
      conv_rhs =>
        rw [hderiv_eq]
        rhs
        rhs
        rw [hq_eq]
      simp
      ring
    rw [hid]
    exact dvd_sub (dvd_pow hdx two_ne_zero) (dvd_mul_of_dvd_right hx _)
  refine (quadModMaxExp_eq_top_iff q 2).mpr fun k ↦ ?_
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨1, by simpa using heval1⟩
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases ih with ⟨n_k, hn_k⟩
      have h2_eval : (2 : ℤ) ∣ q.eval (n_k : ℤ) := dvd_trans (dvd_pow_self (2 : ℤ) hk0) hn_k
      obtain ⟨x, ⟨_, hx_eval⟩, _⟩ :=
        existsUnique_lift_mod_prime_pow q h2 hk (n_k : ℤ) hn_k (hderiv (n_k : ℤ) h2_eval)
      have h2k1 : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) h2.ne_zero⟩
      refine ⟨x.val, ?_⟩
      have hx_val : ((x.val : ℕ) : ZMod (2 ^ (k + 1))) = x := ZMod.natCast_zmod_val x
      have hev : (q.map (Int.castRingHom (ZMod (2 ^ (k + 1))))).eval
          (x.val : ZMod (2 ^ (k + 1))) = 0 := by
        simpa [hx_val] using hx_eval
      rw [eval_map,
        show ((x.val : ℕ) : ZMod (2 ^ (k + 1))) =
          Int.castRingHom (ZMod (2 ^ (k + 1))) (x.val : ℤ) from by simp,
        eval₂_at_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hev
      exact_mod_cast hev

/-- Counterexample to the inequality `n * (a + b + c) ≥ q(n) / n`: `q = 6 * X ^ 2 - 5 * X + 1`
satisfies `m_q(2) = ∞`, has practical obstruction number `2`, `a + b + c = 2 > 0`, and
`q(2) = 15 > 0`, yet `2 * (6 + (-5) + 1) = 4 < 15 / 2 = q(2) / 2`. -/
theorem erratum_quad_upper_bound_counterexample :
    let q : ℤ[X] := C 6 * X ^ 2 - C 5 * X + C 1
    q.degree = 2 ∧ 0 < q.leadingCoeff ∧
      quadModMaxExp q 2 = ⊤ ∧ (quadObstructionNumber q).IsPractical ∧
      (0 : ℤ) < 6 + (-5) + 1 ∧ 0 < q.eval 2 ∧
      (2 : ℚ) * ((6 : ℚ) + (-5) + 1) < ((q.eval 2 : ℤ) : ℚ) / 2 := by
  let q : ℤ[X] := C 6 * X ^ 2 - C 5 * X + C 1
  have hdeg : q.degree = 2 := by
    have hlin : (-(C 5 * X) + C 1 : ℤ[X]).degree < (2 : WithBot ℕ) := by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_neg]
        exact (degree_C_mul_X_le 5).trans_lt (by norm_num)
      · exact degree_C_le.trans_lt (by norm_num)
    have hlead : (C 6 * X ^ 2 : ℤ[X]).degree = 2 := by
      rw [degree_C_mul_X_pow 2 (by decide)]
      norm_num
    have hq_eq : q = C 6 * X ^ 2 + (-(C 5 * X) + C 1) := by
      simp only [q]
      ring
    rw [hq_eq, degree_add_eq_left_of_degree_lt (hlead ▸ hlin), hlead]
  have hnat : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hlc : 0 < q.leadingCoeff := by
    have hc : q.leadingCoeff = 6 := by
      rw [leadingCoeff, hnat]
      norm_num [q, coeff_X_pow, coeff_X, coeff_one]
    omega
  have hev1 : q.eval 1 = 2 := by simp [q]
  have hdisc : q.discr = 1 := by
    rw [discr_of_degree_eq_two hdeg]
    norm_num [q, coeff_X_pow, coeff_X, coeff_one]
  have hm2 : quadModMaxExp q 2 = ⊤ :=
    quadModMaxExp_two_top_of_hensel hdeg (hev1 ▸ dvd_rfl) (hdisc ▸ by decide)
  have hidx : quadObstructionIdx q = 0 := by
    have hleast : IsLeast {i : ℕ | quadModMaxExp q (Nat.nth Nat.Prime i) = ⊤} 0 :=
      ⟨by simpa [Nat.nth_prime_zero_eq_two] using hm2, fun _ _ ↦ Nat.zero_le _⟩
    exact (isLeast_quadObstructionIdx hdeg).unique hleast
  have hobs : quadObstructionNumber q = 2 := by
    rw [quadObstructionNumber_def, hidx]
    simp [Nat.nth_prime_zero_eq_two]
  have hprac2 : (quadObstructionNumber q).IsPractical := by
    rw [hobs]
    exact PaperLib.Nat.isPractical_two
  have hev2 : q.eval 2 = 15 := by simp [q]
  refine ⟨hdeg, hlc, hm2, hprac2, by decide, by rw [hev2]; decide, ?_⟩
  rw [hev2]
  norm_num

/-- Counterexample to the unguarded positivity of `q(n)` for `1 ≤ n ≤ D`: `q₀ = X ^ 2 - 1` has
`q₀(1) = 0` (`¬ 0.IsPractical`) even though `m_{q₀}(2) = ∞` and `quadObstructionNumber q₀ = 2` is
practical. -/
theorem erratum_quad_nonpos_eval_counterexample :
    let q₀ : ℤ[X] := X ^ 2 - 1
    q₀.degree = 2 ∧ 0 < q₀.leadingCoeff ∧
      quadModMaxExp q₀ 2 = ⊤ ∧ (quadObstructionNumber q₀).IsPractical ∧
      q₀.eval 1 = 0 ∧ ¬ (0 : ℕ).IsPractical := by
  let q₀ : ℤ[X] := X ^ 2 - 1
  have hdeg : q₀.degree = 2 := by
    have hlt : ((-1 : ℤ[X])).degree < (X ^ 2 : ℤ[X]).degree := by
      have hdeg1 : ((-1 : ℤ[X])).degree ≤ 0 := by
        rw [degree_neg]
        exact degree_one_le
      calc ((-1 : ℤ[X])).degree ≤ 0 := hdeg1
        _ < 2 := by norm_num
        _ = (X ^ 2 : ℤ[X]).degree := by simp
    rw [show q₀ = X ^ 2 + (-1 : ℤ[X]) from sub_eq_add_neg _ _,
      degree_add_eq_left_of_degree_lt hlt]
    simp
  have hnat : q₀.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hlc : 0 < q₀.leadingCoeff := by
    have hc : q₀.leadingCoeff = 1 := by
      rw [leadingCoeff, hnat]
      norm_num [q₀, coeff_X_pow, coeff_one]
    omega
  have hev1 : q₀.eval 1 = 0 := by simp [q₀]
  have hm2 : quadModMaxExp q₀ 2 = ⊤ :=
    (quadModMaxExp_eq_top_iff q₀ 2).mpr fun k ↦ ⟨1, by
      change (2 : ℤ) ^ k ∣ q₀.eval 1
      rw [hev1]
      exact dvd_zero _⟩
  have hidx : quadObstructionIdx q₀ = 0 := by
    have hleast : IsLeast {i : ℕ | quadModMaxExp q₀ (Nat.nth Nat.Prime i) = ⊤} 0 :=
      ⟨by simpa [Nat.nth_prime_zero_eq_two] using hm2, fun _ _ ↦ Nat.zero_le _⟩
    exact (isLeast_quadObstructionIdx hdeg).unique hleast
  have hobs : quadObstructionNumber q₀ = 2 := by
    rw [quadObstructionNumber_def, hidx]
    simp [Nat.nth_prime_zero_eq_two]
  have hprac2 : (quadObstructionNumber q₀).IsPractical := by
    rw [hobs]
    exact PaperLib.Nat.isPractical_two
  exact ⟨hdeg, hlc, hm2, hprac2, hev1, PaperLib.Nat.not_isPractical_zero⟩

/-! ### Erratum 4: Missing `P = 2` Guard in Section 3 Residue Progressions -/

/-- Counterexample to the `24 * n + 2` (`24 * n + 1` non-square) progression: `146 = 24 * 6 + 2`,
`145` is not a square, and `146 = 12 ^ 2 + 2` with `2` practical. -/
theorem erratum_sq_plus_practical_two_counterexample :
    24 * 6 + 2 = 146 ∧ ¬ IsSquare (24 * 6 + 1) ∧
      (2 : ℕ).IsPractical ∧ 24 * 6 + 2 = 12 ^ 2 + 2 := by
  refine ⟨by decide, ?_, PaperLib.Nat.isPractical_two, by decide⟩
  rintro ⟨r, hr⟩
  have h12 : 12 < r := by nlinarith
  have h13 : r < 13 := by nlinarith
  omega

/-- Infinite counterexample family to the `24 * n + 2` (`24 * n + 1` non-square) progression: for
every `t ≥ 1`, `n = 6 * t ^ 2` gives `24 * n + 1` non-square yet `24 * n + 2 = (12 * t) ^ 2 + 2`
with `2` practical. -/
theorem erratum_sq_plus_practical_two_infinite (t : ℕ) (ht : 1 ≤ t) :
    ¬ IsSquare (24 * (6 * t ^ 2) + 1) ∧
      (2 : ℕ).IsPractical ∧ 24 * (6 * t ^ 2) + 2 = (12 * t) ^ 2 + 2 := by
  refine ⟨?_, PaperLib.Nat.isPractical_two, by ring⟩
  rintro ⟨r, hr⟩
  have hlo : 12 * t < r := by nlinarith
  have hhi : r < 12 * t + 1 := by nlinarith
  omega

/-- Counterexample to the `24 * n + 11` progression: `11 = 24 * 0 + 11 = 3 ^ 2 + 2` with `2`
practical. -/
theorem erratum_sq_plus_practical_three_counterexample :
    24 * 0 + 11 = 11 ∧ (2 : ℕ).IsPractical ∧ 24 * 0 + 11 = 3 ^ 2 + 2 :=
  ⟨by decide, PaperLib.Nat.isPractical_two, by decide⟩

/-- Infinite counterexample family to the `24 * n + 11` progression: for every `t : ℕ`,
`24 * (6 * t ^ 2 + 3 * t) + 11 = (12 * t + 3) ^ 2 + 2` with `2` practical. -/
theorem erratum_sq_plus_practical_three_infinite (t : ℕ) :
    (2 : ℕ).IsPractical ∧ 24 * (6 * t ^ 2 + 3 * t) + 11 = (12 * t + 3) ^ 2 + 2 :=
  ⟨PaperLib.Nat.isPractical_two, by ring⟩

/-- Counterexample to the `24 * n + 14` progression: `38 = 24 * 1 + 14 = 6 ^ 2 + 2` with `2`
practical. -/
theorem erratum_sq_plus_practical_six_counterexample :
    24 * 1 + 14 = 38 ∧ (2 : ℕ).IsPractical ∧ 24 * 1 + 14 = 6 ^ 2 + 2 :=
  ⟨by decide, PaperLib.Nat.isPractical_two, by decide⟩

/-- Infinite counterexample family to the `24 * n + 14` progression: for every `t : ℕ`,
`24 * (6 * t ^ 2 + 6 * t + 1) + 14 = (12 * t + 6) ^ 2 + 2` with `2` practical. -/
theorem erratum_sq_plus_practical_six_infinite (t : ℕ) :
    (2 : ℕ).IsPractical ∧ 24 * (6 * t ^ 2 + 6 * t + 1) + 14 = (12 * t + 6) ^ 2 + 2 :=
  ⟨PaperLib.Nat.isPractical_two, by ring⟩

end Papers.arxiv_2212_03673
