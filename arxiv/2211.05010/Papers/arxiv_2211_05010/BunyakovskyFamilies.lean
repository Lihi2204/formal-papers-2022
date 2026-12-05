module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "On a conjecture of Franu\v si\'c and Jadrijevi\' c: Counter-examples",
   arXiv:2211.05010, https://arxiv.org/abs/2211.05010. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Zsqrtd.SignedPell
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_05010.PellNorms
import Papers.arxiv_2211_05010.SquareDifferences

/-!
# Solvability of $x^2 - 2p y^2 = -1$, Bunyakovsky Families, and Explicit Quadruples

This module formalizes the parametric family of discriminants, the conditional infinitude argument
via Bunyakovsky's conjecture, and the two explicit counterexample quadruples in
$\mathbb{Z}[\sqrt{10}]$ and $\mathbb{Z}[\sqrt{58}]$ from Section 5 and Section 5.1 of Chakraborty,
Gupta, and Hoque, *On a conjecture of Franušić and Jadrijević: Counter-examples*
(`arXiv:2211.05010`), under standard Lean axioms.

Starting from $d = 48 l + 10$ with $l = 3 l'^2 \pm 2 l'$, we obtain $d = 2 p_{\pm}(l')$ where
$p_{\pm}(X) = 72 X^2 \pm 48 X + 5 \in \mathbb{Z}[X]$ satisfies
$(12 l' \pm 4)^2 - 2 p_{\pm}(l') = 6$ and $p_{\pm}(l') \equiv 5 \pmod{8}$. We prove unconditionally
by descent on the fundamental signed Pell unit and the quadratic character of $\pm 2$ modulo $p$
that $x^2 - 2 p y^2 = -1$ is solvable in integers for every prime $p \equiv 5 \pmod{8}$. We then
prove that both $p_+(X)$ and $p_-(X)$ satisfy all three hypotheses of Bunyakovsky's conjecture
(`Polynomial.IsBunyakovsky`), deduce under `Polynomial.BunyakovskyConjecture` that infinitely many
squarefree $d \equiv 2 \pmod{4}$ admit integer solutions to both $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$, and verify the two explicit Diophantine quadruples in $\mathbb{Z}[\sqrt{10}]$
and $\mathbb{Z}[\sqrt{58}]$ together with non-representability of their shifts as differences of
two squares.

## Main declarations

- `Papers.arxiv_2211_05010.exists_pell_neg_one_of_two_mul_prime_mod_eight_eq_five`:
  for every prime $p \equiv 5 \pmod{8}$, the negative Pell equation $x^2 - 2 p y^2 = -1$ is
  solvable in $\mathbb{Z}$.
- `Papers.arxiv_2211_05010.bunyakovskyPolyPos`,
  `Papers.arxiv_2211_05010.bunyakovskyPolyNeg`,
  `Papers.arxiv_2211_05010.eval_bunyakovskyPolyPos`,
  `Papers.arxiv_2211_05010.eval_bunyakovskyPolyNeg`:
  the quadratic polynomials $p_{\pm}(X) = 72 X^2 \pm 48 X + 5 \in \mathbb{Z}[X]$ and their
  factored evaluation formulas $24 l (3 l \pm 2) + 5$.
- `Papers.arxiv_2211_05010.pell_six_of_bunyakovskyPolyPos`,
  `Papers.arxiv_2211_05010.pell_six_of_bunyakovskyPolyNeg`,
  `Papers.arxiv_2211_05010.eval_bunyakovskyPolyPos_emod_eight`,
  `Papers.arxiv_2211_05010.eval_bunyakovskyPolyNeg_emod_eight`,
  `Papers.arxiv_2211_05010.coprime_eval_bunyakovskyPolyPos_one_two`,
  `Papers.arxiv_2211_05010.coprime_eval_bunyakovskyPolyNeg_one_two`:
  parametric norm-$6$ solutions $(12 l \pm 4)^2 - 2 p_{\pm}(l) \cdot 1^2 = 6$, congruence
  $p_{\pm}(l) \equiv 5 \pmod{8}$, and coprimality $\gcd(p_{\pm}(1), p_{\pm}(2)) = 1$.
- `Papers.arxiv_2211_05010.isBunyakovsky_bunyakovskyPolyPos`,
  `Papers.arxiv_2211_05010.isBunyakovsky_bunyakovskyPolyNeg`:
  unconditional proofs that $p_+$ and $p_-$ are Bunyakovsky-admissible polynomials.
- `Papers.arxiv_2211_05010.infinite_primes_bunyakovskyPolyPos`,
  `Papers.arxiv_2211_05010.infinite_primes_bunyakovskyPolyNeg`,
  `Papers.arxiv_2211_05010.infinite_admissible_discriminants_of_bunyakovsky`:
  conditional infinitude of prime values of $p_{\pm}$ and of squarefree discriminants
  $d \equiv 2 \pmod{4}$ with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable under
  `Polynomial.BunyakovskyConjecture`.
- `Papers.arxiv_2211_05010.not_isDiffOfSquares_twenty_six_six_zsqrtd_10`,
  `Papers.arxiv_2211_05010.example1_quadruple_sq_identities`,
  `Papers.arxiv_2211_05010.isRingDiophantineTuple_example1_zsqrtd_10`,
  `Papers.arxiv_2211_05010.example1_counterexample_zsqrtd_10`:
  explicit $D(26 + 6\sqrt{10})$-quadruple in $\mathbb{Z}[\sqrt{10}]$ whose shift is not a
  difference of two squares.
- `Papers.arxiv_2211_05010.not_isDiffOfSquares_eighteen_two_zsqrtd_58`,
  `Papers.arxiv_2211_05010.example2_quadruple_sq_identities`,
  `Papers.arxiv_2211_05010.isRingDiophantineTuple_example2_zsqrtd_58`,
  `Papers.arxiv_2211_05010.example2_counterexample_zsqrtd_58`:
  explicit $D(18 + 2\sqrt{58})$-quadruple in $\mathbb{Z}[\sqrt{58}]$ whose shift is not a
  difference of two squares.

## Source correspondence

- `main.tex` Section 5 (parametric $d = 2 p_{\pm}(l')$ construction
  and `\label{bc}`):
  - Solvability of $x^2 - 2 p y^2 = -1$ for primes $p \equiv 5 \pmod{8}$:
    `exists_pell_neg_one_of_two_mul_prime_mod_eight_eq_five`
  - Parametric norm-$6$ family and Bunyakovsky admissibility:
    `bunyakovskyPolyPos`, `bunyakovskyPolyNeg`, `pell_six_of_bunyakovskyPolyPos`,
    `pell_six_of_bunyakovskyPolyNeg`, `isBunyakovsky_bunyakovskyPolyPos`,
    `isBunyakovsky_bunyakovskyPolyNeg`, `infinite_primes_bunyakovskyPolyPos`,
    `infinite_primes_bunyakovskyPolyNeg`, `infinite_admissible_discriminants_of_bunyakovsky`
- `main.tex` Section 5.1 Example 1 and Example 2:
  - Example 1 ($d = 10$, $n = 26 + 6\sqrt{10}$):
    `not_isDiffOfSquares_twenty_six_six_zsqrtd_10`, `example1_quadruple_sq_identities`,
    `isRingDiophantineTuple_example1_zsqrtd_10`, `example1_counterexample_zsqrtd_10`
  - Example 2 ($d = 58$, $n = 18 + 2\sqrt{58}$):
    `not_isDiffOfSquares_eighteen_two_zsqrtd_58`, `example2_quadruple_sq_identities`,
    `isRingDiophantineTuple_example2_zsqrtd_58`, `example2_counterexample_zsqrtd_58`

## Formalization Notes

None.
-/

namespace Finset
export PaperLib.Finset (IsRingDiophantineTuple)
end Finset

namespace Polynomial
export PaperLib.Polynomial (HasNoFixedPrimeDivisor IsBunyakovsky)
end Polynomial

public section

namespace Papers.arxiv_2211_05010

open PaperLib Polynomial

/-! ### Solvability of $x^2 - 2 p y^2 = -1$ for primes $p \equiv 5 \pmod{8}$ -/

private lemma exists_sq_and_sq_of_coprime_mul_eq_sq {a b m : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = m ^ 2) : ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  by_cases hm0 : m = 0
  · simp only [hm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hmul
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · have hb1 : b = 1 := (Nat.coprime_zero_left b).mp hcop
      exact ⟨0, 1, by simp, by simp [hb1]⟩
    · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp hcop
      exact ⟨1, 0, by simp [ha1], by simp⟩
  · let u := m.gcd a
    let v := m.gcd b
    have huv : u * v = m :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := m) hcop).mpr
        ⟨m, by simpa [sq] using hmul⟩
    have huv_sq : a * b = u ^ 2 * v ^ 2 := by rw [hmul, ← huv]; ring
    have ha_cop : a.Coprime (v ^ 2) :=
      (hcop.coprime_dvd_right (Nat.gcd_dvd_right m b)).pow_right 2
    have hb_cop : b.Coprime (u ^ 2) :=
      (hcop.symm.coprime_dvd_right (Nat.gcd_dvd_right m a)).pow_right 2
    obtain ⟨qa, hqa⟩ := ha_cop.dvd_of_dvd_mul_right ⟨b, huv_sq.symm⟩
    obtain ⟨qb, hqb⟩ := hb_cop.dvd_of_dvd_mul_left ⟨a, by rw [← huv_sq, mul_comm]⟩
    have hab_ne : a * b ≠ 0 := by rw [hmul]; positivity
    have hmul_one : (a * b) * (qa * qb) = (a * b) * 1 := by
      calc (a * b) * (qa * qb) = (a * qa) * (b * qb) := by ring
        _ = u ^ 2 * v ^ 2 := by rw [← hqa, ← hqb]
        _ = (a * b) * 1 := by rw [← huv_sq, mul_one]
    have hqaqb : qa * qb = 1 := mul_left_cancel₀ hab_ne hmul_one
    have hqa1 : qa = 1 := Nat.eq_one_of_mul_eq_one_right hqaqb
    have hqb1 : qb = 1 := Nat.eq_one_of_mul_eq_one_left hqaqb
    exact ⟨u, v, by simpa [hqa1] using hqa.symm, by simpa [hqb1] using hqb.symm⟩

/-- For every prime $p \equiv 5 \pmod{8}$, the negative Pell equation $x^2 - 2 p y^2 = -1$ has an
integer solution. -/
theorem exists_pell_neg_one_of_two_mul_prime_mod_eight_eq_five {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5) :
    ∃ x y : ℤ, x ^ 2 - 2 * (p : ℤ) * y ^ 2 = -1 := by
  let d : ℤ := 2 * (p : ℤ)
  have hp5 : 5 ≤ p := by omega
  have hp_ne_two : p ≠ 2 := by omega
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  have hd_mod4 : d % 4 = 2 := by dsimp [d]; omega
  have hnsq : ¬ IsSquare d := not_isSquare_of_mod_four_eq_two hd_mod4
  let x := Pell.fundX d
  let y := Pell.fundY d
  have hx1 : 1 ≤ x := Pell.one_le_fundX d
  have hy1 : 1 ≤ y := Pell.one_le_fundY hd2 hnsq
  have hsol : Pell.IsSignedPellSolution d x y := Pell.isSignedPellSolution_fund hd2 hnsq
  rcases Pell.isSignedPellSolution_iff.mp hsol with hpos | hneg
  · obtain ⟨x₀, hx₀_cast⟩ : ∃ x₀ : ℕ, (x₀ : ℤ) = x := ⟨x.toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨y₀, hy₀_cast⟩ : ∃ y₀ : ℕ, (y₀ : ℤ) = y := ⟨y.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hy₀_pos : 1 ≤ y₀ := by omega
    have hnat_eq : x₀ ^ 2 = 2 * p * y₀ ^ 2 + 1 := by
      exact_mod_cast (by dsimp [d] at hpos; rw [hx₀_cast, hy₀_cast]; linarith :
        (x₀ : ℤ) ^ 2 = 2 * (p : ℤ) * (y₀ : ℤ) ^ 2 + 1)
    have hx₀_ge : 3 ≤ x₀ := by nlinarith
    have hx₀_odd : x₀ % 2 = 1 := by
      by_contra hx₀_even
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, x₀ = 2 * q := ⟨x₀ / 2, by omega⟩
      have heven_lhs : ((2 * q) ^ 2) % 2 = 0 := by
        have hsq : (2 * q) ^ 2 = 2 * (2 * q ^ 2) := by ring
        omega
      have hodd_rhs : (2 * p * y₀ ^ 2 + 1) % 2 = 1 := by
        have hmul : 2 * p * y₀ ^ 2 + 1 = 2 * (p * y₀ ^ 2) + 1 := by ring
        omega
      omega
    let k : ℕ := x₀ / 2
    have hxk : x₀ = 2 * k + 1 := by dsimp [k]; omega
    have hk_pos : 1 ≤ k := by omega
    have hk_eq2 : 2 * k * (k + 1) = p * y₀ ^ 2 := by
      have h1 : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
      rw [hxk, h1] at hnat_eq
      linarith
    have h2_dvd_py : 2 ∣ p * y₀ ^ 2 := ⟨k * (k + 1), by linarith⟩
    have h2_not_dvd_p : ¬ 2 ∣ p := by omega
    have h2_dvd_y : 2 ∣ y₀ := by
      rcases Nat.prime_two.dvd_mul.mp h2_dvd_py with h2p | h2y2
      · exact False.elim (h2_not_dvd_p h2p)
      · exact Nat.prime_two.dvd_of_dvd_pow h2y2
    obtain ⟨m, rfl⟩ := h2_dvd_y
    have hkm_eq : k * (k + 1) = 2 * p * m ^ 2 := by
      have h4 : p * (2 * m) ^ 2 = 4 * p * m ^ 2 := by ring
      rw [h4] at hk_eq2
      linarith
    have hk_cop : k.Coprime (k + 1) := by simp
    have h2_cases : 2 ∣ k ∨ 2 ∣ k + 1 :=
      Nat.prime_two.dvd_mul.mp ⟨p * m ^ 2, by linarith⟩
    have hp_cases : p ∣ k ∨ p ∣ k + 1 :=
      hp.dvd_mul.mp ⟨2 * m ^ 2, by linarith⟩
    have h2p_cop : (2 : ℕ).Coprime p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr hp_ne_two.symm
    have : Fact p.Prime := ⟨hp⟩
    rcases h2_cases with h2k | h2k1 <;> rcases hp_cases with hpk | hpk1
    · exfalso
      obtain ⟨a, ha⟩ := h2p_cop.mul_dvd_of_dvd_of_dvd h2k hpk
      have hak_eq : a * (k + 1) = m ^ 2 := by
        have hmul2p : (2 * p) * (a * (k + 1)) = (2 * p) * m ^ 2 := by
          calc (2 * p) * (a * (k + 1)) = (2 * p * a) * (k + 1) := by ring
            _ = 2 * p * m ^ 2 := by rw [← ha, hkm_eq]
        exact mul_left_cancel₀ (by positivity) hmul2p
      have ha_cop : a.Coprime (k + 1) := hk_cop.coprime_dvd_left ⟨2 * p, by linarith⟩
      obtain ⟨u, v, rfl, hkv⟩ := exists_sq_and_sq_of_coprime_mul_eq_sq ha_cop hak_eq
      have hu_pos : 1 ≤ u := by
        by_contra! hu0
        have : u = 0 := by omega
        simp [this] at ha
        omega
      have hv_pos : 1 ≤ v := by nlinarith
      have hvu_pell : (v : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 1 := by
        have hv_cast : (v : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast hkv.symm
        have hu_cast : 2 * (p : ℤ) * (u : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast ha.symm
        dsimp [d]
        linarith
      have hvu_sol : Pell.IsSignedPellSolution d v u :=
        Pell.isSignedPellSolution_iff.mpr (Or.inl hvu_pell)
      have hx_le_v : x ≤ (v : ℤ) :=
        Pell.fundX_le_of_isSignedPellSolution (by omega) (by omega) hvu_sol
      have h2k_le_v : 2 * k + 1 ≤ v := by omega
      nlinarith
    · exfalso
      obtain ⟨a, ha⟩ := h2k
      obtain ⟨b, hb⟩ := hpk1
      have hab_eq : a * b = m ^ 2 := by
        have hmul2p : (2 * p) * (a * b) = (2 * p) * m ^ 2 := by
          calc (2 * p) * (a * b) = (2 * a) * (p * b) := by ring
            _ = 2 * p * m ^ 2 := by rw [← ha, ← hb, hkm_eq]
        exact mul_left_cancel₀ (by positivity) hmul2p
      have hab_cop : a.Coprime b :=
        (hk_cop.coprime_dvd_left ⟨2, by linarith⟩).coprime_dvd_right ⟨p, by linarith⟩
      obtain ⟨u, v, rfl, rfl⟩ := exists_sq_and_sq_of_coprime_mul_eq_sq hab_cop hab_eq
      have h2u_eq : (2 * u) ^ 2 + 2 = 2 * p * v ^ 2 := by
        have h1 : 2 * u ^ 2 + 1 = p * v ^ 2 := by omega
        calc (2 * u) ^ 2 + 2 = 2 * (2 * u ^ 2 + 1) := by ring
          _ = 2 * p * v ^ 2 := by rw [h1]; ring
      have hsq_neg_two : IsSquare (-2 : ZMod p) := by
        refine ⟨2 * (u : ZMod p), ?_⟩
        have hcast : (((2 * u) ^ 2 + 2 : ℕ) : ZMod p) = ((2 * p * v ^ 2 : ℕ) : ZMod p) :=
          congrArg Nat.cast h2u_eq
        push_cast at hcast
        simp only [CharP.cast_eq_zero, mul_zero, zero_mul] at hcast
        linear_combination -hcast
      rcases (ZMod.exists_sq_eq_neg_two_iff hp_ne_two).mp hsq_neg_two with hp1 | hp3 <;> omega
    · exfalso
      obtain ⟨a, ha⟩ := h2k1
      obtain ⟨b, hb⟩ := hpk
      have hba_eq : b * a = m ^ 2 := by
        have hmul2p : (2 * p) * (b * a) = (2 * p) * m ^ 2 := by
          calc (2 * p) * (b * a) = (p * b) * (2 * a) := by ring
            _ = 2 * p * m ^ 2 := by rw [← hb, ← ha, hkm_eq]
        exact mul_left_cancel₀ (by positivity) hmul2p
      have hba_cop : b.Coprime a :=
        (hk_cop.coprime_dvd_left ⟨p, by linarith⟩).coprime_dvd_right ⟨2, by linarith⟩
      obtain ⟨v, u, rfl, rfl⟩ := exists_sq_and_sq_of_coprime_mul_eq_sq hba_cop hba_eq
      have h2u_eq : (2 * u) ^ 2 = 2 * p * v ^ 2 + 2 := by
        have h1 : 2 * u ^ 2 = p * v ^ 2 + 1 := by omega
        calc (2 * u) ^ 2 = 2 * (2 * u ^ 2) := by ring
          _ = 2 * p * v ^ 2 + 2 := by rw [h1]; ring
      have hsq_two : IsSquare (2 : ZMod p) := by
        refine ⟨2 * (u : ZMod p), ?_⟩
        have hcast : (((2 * u) ^ 2 : ℕ) : ZMod p) = ((2 * p * v ^ 2 + 2 : ℕ) : ZMod p) :=
          congrArg Nat.cast h2u_eq
        push_cast at hcast
        simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_add] at hcast
        linear_combination -hcast
      rcases (ZMod.exists_sq_eq_two_iff hp_ne_two).mp hsq_two with hp1 | hp7 <;> omega
    · obtain ⟨a, ha⟩ := h2p_cop.mul_dvd_of_dvd_of_dvd h2k1 hpk1
      have hka_eq : k * a = m ^ 2 := by
        have hmul2p : (2 * p) * (k * a) = (2 * p) * m ^ 2 := by
          calc (2 * p) * (k * a) = k * (2 * p * a) := by ring
            _ = 2 * p * m ^ 2 := by rw [← ha, hkm_eq]
        exact mul_left_cancel₀ (by positivity) hmul2p
      have hka_cop : k.Coprime a := hk_cop.coprime_dvd_right ⟨2 * p, by linarith⟩
      obtain ⟨v, u, hkv, rfl⟩ := exists_sq_and_sq_of_coprime_mul_eq_sq hka_cop hka_eq
      refine ⟨v, u, ?_⟩
      have hv_cast : (v : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hkv.symm
      have hu_cast : 2 * (p : ℤ) * (u : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast ha.symm
      linarith
  · exact ⟨x, y, hneg⟩

/-! ### Parametric norm-$6$ family and Bunyakovsky admissibility -/

/-- The positive-branch quadratic polynomial $p_+(X) = 72 X^2 + 48 X + 5 \in \mathbb{Z}[X]$ whose
prime values generate discriminants $d = 2 p_+(l)$ with $(12 l + 4)^2 - d \cdot 1^2 = 6$. -/
noncomputable def bunyakovskyPolyPos : ℤ[X] := C 72 * X ^ 2 + C 48 * X + C 5

theorem bunyakovskyPolyPos_def :
    bunyakovskyPolyPos = C 72 * X ^ 2 + C 48 * X + C 5 := by rfl

/-- The negative-branch quadratic polynomial $p_-(X) = 72 X^2 - 48 X + 5 \in \mathbb{Z}[X]$ whose
prime values generate discriminants $d = 2 p_-(l)$ with $(12 l - 4)^2 - d \cdot 1^2 = 6$. -/
noncomputable def bunyakovskyPolyNeg : ℤ[X] := C 72 * X ^ 2 - C 48 * X + C 5

theorem bunyakovskyPolyNeg_def :
    bunyakovskyPolyNeg = C 72 * X ^ 2 - C 48 * X + C 5 := by rfl

/-- Evaluation of `bunyakovskyPolyPos` in factored form $24 l (3 l + 2) + 5$. -/
@[simp, grind =]
theorem eval_bunyakovskyPolyPos (l : ℤ) :
    bunyakovskyPolyPos.eval l = 24 * l * (3 * l + 2) + 5 := by
  rw [bunyakovskyPolyPos_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Evaluation of `bunyakovskyPolyNeg` in factored form $24 l (3 l - 2) + 5$. -/
@[simp, grind =]
theorem eval_bunyakovskyPolyNeg (l : ℤ) :
    bunyakovskyPolyNeg.eval l = 24 * l * (3 * l - 2) + 5 := by
  rw [bunyakovskyPolyNeg_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Substituting $l = 3 l'^2 + 2 l'$ into $48 l + 10$ yields $2 p_+(l')$. -/
theorem two_mul_eval_bunyakovskyPolyPos (l : ℤ) :
    2 * bunyakovskyPolyPos.eval l = 48 * (3 * l ^ 2 + 2 * l) + 10 := by
  rw [eval_bunyakovskyPolyPos]
  ring

/-- Substituting $l = 3 l'^2 - 2 l'$ into $48 l + 10$ yields $2 p_-(l')$. -/
theorem two_mul_eval_bunyakovskyPolyNeg (l : ℤ) :
    2 * bunyakovskyPolyNeg.eval l = 48 * (3 * l ^ 2 - 2 * l) + 10 := by
  rw [eval_bunyakovskyPolyNeg]
  ring

/-- Parametric integer solution $(x, y) = (12 l + 4, 1)$ to $x^2 - 2 p_+(l) y^2 = 6$. -/
theorem pell_six_of_bunyakovskyPolyPos (l : ℤ) :
    (12 * l + 4) ^ 2 - 2 * bunyakovskyPolyPos.eval l * 1 ^ 2 = 6 := by
  rw [eval_bunyakovskyPolyPos]
  ring

/-- Parametric integer solution $(x, y) = (12 l - 4, 1)$ to $x^2 - 2 p_-(l) y^2 = 6$. -/
theorem pell_six_of_bunyakovskyPolyNeg (l : ℤ) :
    (12 * l - 4) ^ 2 - 2 * bunyakovskyPolyNeg.eval l * 1 ^ 2 = 6 := by
  rw [eval_bunyakovskyPolyNeg]
  ring

/-- For every $l \in \mathbb{Z}$, $p_+(l) \equiv 5 \pmod{8}$. -/
theorem eval_bunyakovskyPolyPos_emod_eight (l : ℤ) :
    bunyakovskyPolyPos.eval l % 8 = 5 := by
  rw [eval_bunyakovskyPolyPos]
  have h : 24 * l * (3 * l + 2) + 5 = 8 * (3 * l * (3 * l + 2)) + 5 := by ring
  omega

/-- For every $l \in \mathbb{Z}$, $p_-(l) \equiv 5 \pmod{8}$. -/
theorem eval_bunyakovskyPolyNeg_emod_eight (l : ℤ) :
    bunyakovskyPolyNeg.eval l % 8 = 5 := by
  rw [eval_bunyakovskyPolyNeg]
  have h : 24 * l * (3 * l - 2) + 5 = 8 * (3 * l * (3 * l - 2)) + 5 := by ring
  omega

/-- The values $p_+(1) = 125$ and $p_+(2) = 389$ are coprime. -/
theorem coprime_eval_bunyakovskyPolyPos_one_two :
    Int.gcd (bunyakovskyPolyPos.eval 1) (bunyakovskyPolyPos.eval 2) = 1 := by
  rw [eval_bunyakovskyPolyPos, eval_bunyakovskyPolyPos]
  decide

/-- The values $p_-(1) = 29$ and $p_-(2) = 197$ are coprime. -/
theorem coprime_eval_bunyakovskyPolyNeg_one_two :
    Int.gcd (bunyakovskyPolyNeg.eval 1) (bunyakovskyPolyNeg.eval 2) = 1 := by
  rw [eval_bunyakovskyPolyNeg, eval_bunyakovskyPolyNeg]
  decide

/-- `bunyakovskyPolyPos` has degree $2$. -/
@[simp]
theorem natDegree_bunyakovskyPolyPos : bunyakovskyPolyPos.natDegree = 2 := by
  rw [bunyakovskyPolyPos_def]
  compute_degree!

/-- `bunyakovskyPolyNeg` has degree $2$. -/
@[simp]
theorem natDegree_bunyakovskyPolyNeg : bunyakovskyPolyNeg.natDegree = 2 := by
  rw [bunyakovskyPolyNeg_def]
  compute_degree!

/-- `bunyakovskyPolyPos` has leading coefficient $72$. -/
@[simp]
theorem leadingCoeff_bunyakovskyPolyPos : bunyakovskyPolyPos.leadingCoeff = 72 := by
  rw [Polynomial.leadingCoeff, natDegree_bunyakovskyPolyPos, bunyakovskyPolyPos_def]
  simp [Polynomial.coeff_X]

/-- `bunyakovskyPolyNeg` has leading coefficient $72$. -/
@[simp]
theorem leadingCoeff_bunyakovskyPolyNeg : bunyakovskyPolyNeg.leadingCoeff = 72 := by
  rw [Polynomial.leadingCoeff, natDegree_bunyakovskyPolyNeg, bunyakovskyPolyNeg_def]
  simp [Polynomial.coeff_X]

private lemma hasNoFixedPrimeDivisor_of_gcd_eval_one_two {f : ℤ[X]}
    (hgcd : Int.gcd (f.eval 1) (f.eval 2) = 1) : f.HasNoFixedPrimeDivisor := by
  rw [Polynomial.hasNoFixedPrimeDivisor_iff]
  intro d hd
  have hd1 : d ∣ (f.eval 1).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (hd 1 le_rfl)
  have hd2 : d ∣ (f.eval 2).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (hd 2 (by omega))
  have hdv : d ∣ Int.gcd (f.eval 1) (f.eval 2) := Nat.dvd_gcd hd1 hd2
  rw [hgcd] at hdv
  exact Nat.dvd_one.mp hdv

private lemma isUnit_C_of_dvd_eval_one_two {f : ℤ[X]} {c : ℤ}
    (hgcd : Int.gcd (f.eval 1) (f.eval 2) = 1) (hc1 : c ∣ f.eval 1) (hc2 : c ∣ f.eval 2) :
    IsUnit (C c : ℤ[X]) := by
  have hd1 : c.natAbs ∣ (f.eval 1).natAbs := Int.natAbs_dvd_natAbs.mpr hc1
  have hd2 : c.natAbs ∣ (f.eval 2).natAbs := Int.natAbs_dvd_natAbs.mpr hc2
  have hdv : c.natAbs ∣ Int.gcd (f.eval 1) (f.eval 2) := Nat.dvd_gcd hd1 hd2
  rw [hgcd] at hdv
  have hunit_c : IsUnit c := Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hdv)
  exact hunit_c.map C

private lemma irreducible_seventy_two_quad {f : ℤ[X]} {s : ℤ}
    (hf : f = C 72 * X ^ 2 + C s * X + C 5) (hs : s ^ 2 = 2304)
    (hgcd : Int.gcd (f.eval 1) (f.eval 2) = 1) : Irreducible f := by
  have hdeg : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hne : f ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  refine ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    apply isUnit_C_of_dvd_eval_one_two hgcd
    · refine ⟨b.eval 1, ?_⟩
      have hev := congrArg (Polynomial.eval 1) hab
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hev
      simpa using hev
    · refine ⟨b.eval 2, ?_⟩
      have hev := congrArg (Polynomial.eval 2) hab
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hev
      simpa using hev
  · by_cases hb : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      apply isUnit_C_of_dvd_eval_one_two hgcd
      · refine ⟨a.eval 1, ?_⟩
        have hev := congrArg (Polynomial.eval 1) hab
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hev
        simp only [eval_mul, eval_C] at hev
        linarith
      · refine ⟨a.eval 2, ?_⟩
        have hev := congrArg (Polynomial.eval 2) hab
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hev
        simp only [eval_mul, eval_C] at hev
        linarith
    · exfalso
      have ha1 : a.natDegree ≤ 1 := by omega
      have hb1 : b.natDegree ≤ 1 := by omega
      let a₁ := a.coeff 1
      let a₀ := a.coeff 0
      let b₁ := b.coeff 1
      let b₀ := b.coeff 0
      have hexp : f = C (a₁ * b₁) * X ^ 2 + C (a₁ * b₀ + a₀ * b₁) * X + C (a₀ * b₀) := by
        rw [hab, Polynomial.eq_X_add_C_of_natDegree_le_one ha1,
          Polynomial.eq_X_add_C_of_natDegree_le_one hb1]
        simp only [a₁, a₀, b₁, b₀, map_add, map_mul]
        ring
      have hc0 : a₀ * b₀ = 5 := by
        have h := congrArg (Polynomial.eval 0) (hf.symm.trans hexp)
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
        linarith
      have hev1 : 72 + s + 5 = a₁ * b₁ + (a₁ * b₀ + a₀ * b₁) + a₀ * b₀ := by
        have h := congrArg (Polynomial.eval 1) (hf.symm.trans hexp)
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
        linarith
      have hevm1 : 72 - s + 5 = a₁ * b₁ - (a₁ * b₀ + a₀ * b₁) + a₀ * b₀ := by
        have h := congrArg (Polynomial.eval (-1)) (hf.symm.trans hexp)
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
        linarith
      have hc1 : a₁ * b₀ + a₀ * b₁ = s := by linarith
      have hc2 : a₁ * b₁ = 72 := by linarith
      have hdisc : (a₁ * b₀ - a₀ * b₁) ^ 2 = 864 := by
        calc (a₁ * b₀ - a₀ * b₁) ^ 2
          _ = (a₁ * b₀ + a₀ * b₁) ^ 2 - 4 * (a₁ * b₁) * (a₀ * b₀) := by ring
          _ = s ^ 2 - 4 * 72 * 5 := by rw [hc1, hc2, hc0]
          _ = 864 := by linarith
      have habs_sq : |a₁ * b₀ - a₀ * b₁| ^ 2 = 864 := by rw [sq_abs, hdisc]
      have hlt : |a₁ * b₀ - a₀ * b₁| < 30 := by
        nlinarith [abs_nonneg (a₁ * b₀ - a₀ * b₁)]
      have hgt : 29 < |a₁ * b₀ - a₀ * b₁| := by
        nlinarith [abs_nonneg (a₁ * b₀ - a₀ * b₁)]
      omega

/-- `bunyakovskyPolyPos` has no fixed prime divisor on positive integers. -/
theorem hasNoFixedPrimeDivisor_bunyakovskyPolyPos :
    bunyakovskyPolyPos.HasNoFixedPrimeDivisor :=
  hasNoFixedPrimeDivisor_of_gcd_eval_one_two coprime_eval_bunyakovskyPolyPos_one_two

/-- `bunyakovskyPolyNeg` has no fixed prime divisor on positive integers. -/
theorem hasNoFixedPrimeDivisor_bunyakovskyPolyNeg :
    bunyakovskyPolyNeg.HasNoFixedPrimeDivisor :=
  hasNoFixedPrimeDivisor_of_gcd_eval_one_two coprime_eval_bunyakovskyPolyNeg_one_two

/-- `bunyakovskyPolyPos` is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_bunyakovskyPolyPos : Irreducible bunyakovskyPolyPos :=
  irreducible_seventy_two_quad bunyakovskyPolyPos_def (by norm_num)
    coprime_eval_bunyakovskyPolyPos_one_two

/-- `bunyakovskyPolyNeg` is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_bunyakovskyPolyNeg : Irreducible bunyakovskyPolyNeg := by
  refine irreducible_seventy_two_quad (s := -48) ?_ (by norm_num)
    coprime_eval_bunyakovskyPolyNeg_one_two
  rw [bunyakovskyPolyNeg_def, map_neg, neg_mul, sub_eq_add_neg]

/-- `bunyakovskyPolyPos` satisfies all three conditions of Bunyakovsky's conjecture. -/
theorem isBunyakovsky_bunyakovskyPolyPos : bunyakovskyPolyPos.IsBunyakovsky := by
  rw [Polynomial.isBunyakovsky_iff]
  refine ⟨?_, irreducible_bunyakovskyPolyPos, hasNoFixedPrimeDivisor_bunyakovskyPolyPos⟩
  rw [leadingCoeff_bunyakovskyPolyPos]
  norm_num

/-- `bunyakovskyPolyNeg` satisfies all three conditions of Bunyakovsky's conjecture. -/
theorem isBunyakovsky_bunyakovskyPolyNeg : bunyakovskyPolyNeg.IsBunyakovsky := by
  rw [Polynomial.isBunyakovsky_iff]
  refine ⟨?_, irreducible_bunyakovskyPolyNeg, hasNoFixedPrimeDivisor_bunyakovskyPolyNeg⟩
  rw [leadingCoeff_bunyakovskyPolyNeg]
  norm_num

/-- Assuming Bunyakovsky's conjecture, $p_+(l) = 24 l (3 l + 2) + 5$ takes infinitely many
positive prime values on $l \ge 1$. -/
theorem infinite_primes_bunyakovskyPolyPos (hB : Polynomial.BunyakovskyConjecture) :
    {l : ℕ | 1 ≤ l ∧ 0 < bunyakovskyPolyPos.eval (l : ℤ) ∧
      (bunyakovskyPolyPos.eval (l : ℤ)).toNat.Prime}.Infinite :=
  Polynomial.hasInfinitelyManyPrimeValues_iff_natPrime.mp
    (Polynomial.bunyakovskyConjecture_iff.mp hB bunyakovskyPolyPos isBunyakovsky_bunyakovskyPolyPos)

/-- Assuming Bunyakovsky's conjecture, $p_-(l) = 24 l (3 l - 2) + 5$ takes infinitely many
positive prime values on $l \ge 1$. -/
theorem infinite_primes_bunyakovskyPolyNeg (hB : Polynomial.BunyakovskyConjecture) :
    {l : ℕ | 1 ≤ l ∧ 0 < bunyakovskyPolyNeg.eval (l : ℤ) ∧
      (bunyakovskyPolyNeg.eval (l : ℤ)).toNat.Prime}.Infinite :=
  Polynomial.hasInfinitelyManyPrimeValues_iff_natPrime.mp
    (Polynomial.bunyakovskyConjecture_iff.mp hB bunyakovskyPolyNeg isBunyakovsky_bunyakovskyPolyNeg)

private lemma squarefree_two_mul_prime_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5) : Squarefree (2 * (p : ℤ)) := by
  have hsf_nat : Squarefree (2 * p) := by
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, Nat.squarefree_two, hp.squarefree⟩
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  exact_mod_cast Int.squarefree_natCast.mpr hsf_nat

/-- Whenever $p_+(l)$ equals a prime $p$, the discriminant $d = 2 p$ is positive, squarefree,
satisfies $d \equiv 2 \pmod{4}$, and admits integer solutions to both $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$. -/
theorem admissible_discriminant_of_prime_eval_bunyakovskyPolyPos {l : ℤ} {p : ℕ} (hp : p.Prime)
    (heval : bunyakovskyPolyPos.eval l = p) :
    0 < 2 * (p : ℤ) ∧ Squarefree (2 * (p : ℤ)) ∧ (2 * (p : ℤ)) % 4 = 2 ∧
      (∃ x y : ℤ, x ^ 2 - 2 * (p : ℤ) * y ^ 2 = -1) ∧
      (∃ x y : ℤ, x ^ 2 - 2 * (p : ℤ) * y ^ 2 = 6) := by
  have hp8 : p % 8 = 5 := by
    have hmod8 := eval_bunyakovskyPolyPos_emod_eight l
    rw [heval] at hmod8
    omega
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨by omega, squarefree_two_mul_prime_of_mod_eight_eq_five hp hp8, by omega,
    exists_pell_neg_one_of_two_mul_prime_mod_eight_eq_five hp hp8,
    ⟨12 * l + 4, 1, ?_⟩⟩
  rw [← heval]
  exact pell_six_of_bunyakovskyPolyPos l

/-- Whenever $p_-(l)$ equals a prime $p$, the discriminant $d = 2 p$ is positive, squarefree,
satisfies $d \equiv 2 \pmod{4}$, and admits integer solutions to both $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$. -/
theorem admissible_discriminant_of_prime_eval_bunyakovskyPolyNeg {l : ℤ} {p : ℕ} (hp : p.Prime)
    (heval : bunyakovskyPolyNeg.eval l = p) :
    0 < 2 * (p : ℤ) ∧ Squarefree (2 * (p : ℤ)) ∧ (2 * (p : ℤ)) % 4 = 2 ∧
      (∃ x y : ℤ, x ^ 2 - 2 * (p : ℤ) * y ^ 2 = -1) ∧
      (∃ x y : ℤ, x ^ 2 - 2 * (p : ℤ) * y ^ 2 = 6) := by
  have hp8 : p % 8 = 5 := by
    have hmod8 := eval_bunyakovskyPolyNeg_emod_eight l
    rw [heval] at hmod8
    omega
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨by omega, squarefree_two_mul_prime_of_mod_eight_eq_five hp hp8, by omega,
    exists_pell_neg_one_of_two_mul_prime_mod_eight_eq_five hp hp8,
    ⟨12 * l - 4, 1, ?_⟩⟩
  rw [← heval]
  exact pell_six_of_bunyakovskyPolyNeg l

/-- Assuming Bunyakovsky's conjecture, there exist infinitely many positive squarefree integers
$d \equiv 2 \pmod{4}$ for which both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in
$\mathbb{Z}$. -/
theorem infinite_admissible_discriminants_of_bunyakovsky (hB : Polynomial.BunyakovskyConjecture) :
    {d : ℤ | 0 < d ∧ Squarefree d ∧ d % 4 = 2 ∧
      (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧
      (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6)}.Infinite := by
  let S : Set ℕ := {l : ℕ | 1 ≤ l ∧ 0 < bunyakovskyPolyPos.eval (l : ℤ) ∧
    (bunyakovskyPolyPos.eval (l : ℤ)).toNat.Prime}
  let g : ℕ → ℤ := fun l ↦ 2 * bunyakovskyPolyPos.eval (l : ℤ)
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    rw [eval_bunyakovskyPolyPos, eval_bunyakovskyPolyPos] at hab
    have hdiff : ((a : ℤ) - (b : ℤ)) * (3 * ((a : ℤ) + (b : ℤ)) + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | hpos
    · omega
    · omega
  have hS_inf : S.Infinite := infinite_primes_bunyakovskyPolyPos hB
  refine (hS_inf.image hg_inj.injOn).mono ?_
  rintro _ ⟨l, ⟨_, hl_pos, hl_prime⟩, rfl⟩
  let p : ℕ := (bunyakovskyPolyPos.eval (l : ℤ)).toNat
  have hp_eq : bunyakovskyPolyPos.eval (l : ℤ) = p :=
    (Int.toNat_of_nonneg hl_pos.le).symm
  dsimp [g]
  rw [hp_eq]
  exact admissible_discriminant_of_prime_eval_bunyakovskyPolyPos hl_prime hp_eq

/-! ### Explicit counterexample quadruples in $\mathbb{Z}[\sqrt{10}]$ and $\mathbb{Z}[\sqrt{58}]$ -/

private lemma zsqrtd_ne_of_re_or_im_ne {d : ℤ} {z w : ℤ√d} (h : z.re ≠ w.re ∨ z.im ≠ w.im) :
    z ≠ w := by
  rintro rfl
  rcases h with h | h <;> exact h rfl

private lemma isSquare_of_eq_sq {R : Type*} [CommSemiring R] {x r : R} (h : x = r ^ 2) :
    IsSquare x :=
  ⟨r, by rw [h, sq]⟩

/-- In $\mathbb{Z}[\sqrt{10}]$, the shift $n = 26 + 6\sqrt{10}$ cannot be represented as a
difference of two squares, witnessed by $13^2 - 10 \cdot 3^2 = 79$. -/
theorem not_isDiffOfSquares_twenty_six_six_zsqrtd_10 :
    ¬ Ring.IsDiffOfSquares (⟨26, 6⟩ : ℤ√10) := by
  obtain ⟨hd4, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_10
  have hno2 := not_exists_pell_two_or_neg_two hd4 hd_sf h_neg_one h_six
  exact not_isDiffOfSquares_four_add_two_of_prime_odd_repr (d := 10) (m := 6) (k := 1) (p := 79)
    hd4 (by norm_num) (by norm_num) hno2

/-- All six pairwise product-plus-shift square identities for the quadruple
$\{19 + 6\sqrt{10}, -8 + 6\sqrt{10}, 35 + 18\sqrt{10}, 35 + 42\sqrt{10}\}$ in
$\mathbb{Z}[\sqrt{10}]$ with shift $n = 26 + 6\sqrt{10}$. -/
theorem example1_quadruple_sq_identities :
    (⟨19, 6⟩ : ℤ√10) * ⟨-8, 6⟩ + ⟨26, 6⟩ = ⟨12, 3⟩ ^ 2 ∧
    (⟨19, 6⟩ : ℤ√10) * ⟨35, 18⟩ + ⟨26, 6⟩ = ⟨31, 9⟩ ^ 2 ∧
    (⟨19, 6⟩ : ℤ√10) * ⟨35, 42⟩ + ⟨26, 6⟩ = ⟨39, 13⟩ ^ 2 ∧
    (⟨-8, 6⟩ : ℤ√10) * ⟨35, 18⟩ + ⟨26, 6⟩ = ⟨4, 9⟩ ^ 2 ∧
    (⟨-8, 6⟩ : ℤ√10) * ⟨35, 42⟩ + ⟨26, 6⟩ = ⟨-4, 15⟩ ^ 2 ∧
    (⟨35, 18⟩ : ℤ√10) * ⟨35, 42⟩ + ⟨26, 6⟩ = ⟨39, 27⟩ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [sq])

/-- The set $\{19 + 6\sqrt{10}, -8 + 6\sqrt{10}, 35 + 18\sqrt{10}, 35 + 42\sqrt{10}\}$ is a
Diophantine quadruple with property $D(26 + 6\sqrt{10})$ in $\mathbb{Z}[\sqrt{10}]$. -/
theorem isRingDiophantineTuple_example1_zsqrtd_10 :
    ({⟨19, 6⟩, ⟨-8, 6⟩, ⟨35, 18⟩, ⟨35, 42⟩} : Finset (ℤ√10)).IsRingDiophantineTuple
      ⟨26, 6⟩ 4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := example1_quadruple_sq_identities
  rw [Finset.isRingDiophantineTuple_quadruple_iff]
  refine ⟨zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    isSquare_of_eq_sq h12, isSquare_of_eq_sq h13, isSquare_of_eq_sq h14,
    isSquare_of_eq_sq h23, isSquare_of_eq_sq h24, isSquare_of_eq_sq h34⟩

/-- Combined counterexample witness in $\mathbb{Z}[\sqrt{10}]$ at $n = 26 + 6\sqrt{10}$:
$n \ne 0$, an explicit $D(n)$-quadruple exists, and $n$ is not a difference of two squares. -/
theorem example1_counterexample_zsqrtd_10 :
    (⟨26, 6⟩ : ℤ√10) ≠ 0 ∧
      ({⟨19, 6⟩, ⟨-8, 6⟩, ⟨35, 18⟩, ⟨35, 42⟩} : Finset (ℤ√10)).IsRingDiophantineTuple
        ⟨26, 6⟩ 4 ∧
      ¬ Ring.IsDiffOfSquares (⟨26, 6⟩ : ℤ√10) :=
  ⟨zsqrtd_ne_of_re_or_im_ne (by norm_num), isRingDiophantineTuple_example1_zsqrtd_10,
    not_isDiffOfSquares_twenty_six_six_zsqrtd_10⟩

/-- In $\mathbb{Z}[\sqrt{58}]$, the shift $n = 18 + 2\sqrt{58}$ cannot be represented as a
difference of two squares, witnessed by $9^2 - 58 \cdot 1^2 = 23$. -/
theorem not_isDiffOfSquares_eighteen_two_zsqrtd_58 :
    ¬ Ring.IsDiffOfSquares (⟨18, 2⟩ : ℤ√58) := by
  obtain ⟨hd4, hd_sf, h_neg_one, h_six⟩ := witness_d_eq_58
  have hno2 := not_exists_pell_two_or_neg_two hd4 hd_sf h_neg_one h_six
  exact not_isDiffOfSquares_four_add_two_of_prime_odd_repr (d := 58) (m := 4) (k := 0) (p := 23)
    hd4 (by norm_num) (by norm_num) hno2

/-- All six pairwise product-plus-shift square identities for the quadruple
$\{19603 + 2574\sqrt{58}, 543627 - 70094\sqrt{58}, 543616 - 70094\sqrt{58},
2154883 - 282950\sqrt{58}\}$ in $\mathbb{Z}[\sqrt{58}]$ with shift $n = 18 + 2\sqrt{58}$. -/
theorem example2_quadruple_sq_identities :
    (⟨19603, 2574⟩ : ℤ√58) * ⟨543627, -70094⟩ + ⟨18, 2⟩ = ⟨9807, 1287⟩ ^ 2 ∧
    (⟨19603, 2574⟩ : ℤ√58) * ⟨543616, -70094⟩ + ⟨18, 2⟩ = ⟨9796, 1287⟩ ^ 2 ∧
    (⟨19603, 2574⟩ : ℤ√58) * ⟨2154883, -282950⟩ + ⟨18, 2⟩ = ⟨-3, 1⟩ ^ 2 ∧
    (⟨543627, -70094⟩ : ℤ√58) * ⟨543616, -70094⟩ + ⟨18, 2⟩ = ⟨-533820, 71381⟩ ^ 2 ∧
    (⟨543627, -70094⟩ : ℤ√58) * ⟨2154883, -282950⟩ + ⟨18, 2⟩ = ⟨1077447, -141475⟩ ^ 2 ∧
    (⟨543616, -70094⟩ : ℤ√58) * ⟨2154883, -282950⟩ + ⟨18, 2⟩ = ⟨-1077436, 141475⟩ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [sq])

/-- The set $\{19603 + 2574\sqrt{58}, 543627 - 70094\sqrt{58}, 543616 - 70094\sqrt{58},
2154883 - 282950\sqrt{58}\}$ is a Diophantine quadruple with property $D(18 + 2\sqrt{58})$ in
$\mathbb{Z}[\sqrt{58}]$. -/
theorem isRingDiophantineTuple_example2_zsqrtd_58 :
    ({⟨19603, 2574⟩, ⟨543627, -70094⟩, ⟨543616, -70094⟩, ⟨2154883, -282950⟩} :
      Finset (ℤ√58)).IsRingDiophantineTuple ⟨18, 2⟩ 4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := example2_quadruple_sq_identities
  rw [Finset.isRingDiophantineTuple_quadruple_iff]
  refine ⟨zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    zsqrtd_ne_of_re_or_im_ne (by norm_num), zsqrtd_ne_of_re_or_im_ne (by norm_num),
    isSquare_of_eq_sq h12, isSquare_of_eq_sq h13, isSquare_of_eq_sq h14,
    isSquare_of_eq_sq h23, isSquare_of_eq_sq h24, isSquare_of_eq_sq h34⟩

/-- Combined counterexample witness in $\mathbb{Z}[\sqrt{58}]$ at $n = 18 + 2\sqrt{58}$:
$n \ne 0$, an explicit $D(n)$-quadruple exists, and $n$ is not a difference of two squares. -/
theorem example2_counterexample_zsqrtd_58 :
    (⟨18, 2⟩ : ℤ√58) ≠ 0 ∧
      ({⟨19603, 2574⟩, ⟨543627, -70094⟩, ⟨543616, -70094⟩, ⟨2154883, -282950⟩} :
        Finset (ℤ√58)).IsRingDiophantineTuple ⟨18, 2⟩ 4 ∧
      ¬ Ring.IsDiffOfSquares (⟨18, 2⟩ : ℤ√58) :=
  ⟨zsqrtd_ne_of_re_or_im_ne (by norm_num), isRingDiophantineTuple_example2_zsqrtd_58,
    not_isDiffOfSquares_eighteen_two_zsqrtd_58⟩

end Papers.arxiv_2211_05010
