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

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Papers.arxiv_2211_05010.PrimeRepresentation
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differences of Two Squares in $\mathbb{Z}[\sqrt{d}]$

This module formalizes the difference-of-two-squares characterizations in Section 2 and Section
5 of Chakraborty, Gupta, and Hoque (`arXiv:2211.05010`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05010.forall_four_add_two_four_isDiffOfSquares_iff`: every
  $(4m + 2, 4n) \in \mathbb{Z}[\sqrt{d}]$ is a difference of two squares if and only if
  $x^2 - d y^2 = \pm 2$ is solvable in $\mathbb{Z}$.
* `Papers.arxiv_2211_05010.not_isDiffOfSquares_four_add_two_of_prime_odd_repr`: when
  $d \equiv 2 \pmod 4$, $(2m + 1)^2 - d (2k + 1)^2 = p$ is prime, and $u^2 - d v^2 = \pm 2$ has
  no integer solution, $(4m + 2, 4k + 2)$ is not a difference of two squares in
  $\mathbb{Z}[\sqrt{d}]$.
* `forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two`:
  for squarefree $d \equiv 2 \pmod 4$, every $(4m + 2, 4n + 2) \in \mathbb{Z}[\sqrt{d}]$ is a
  difference of two squares if and only if $x^2 - d y^2 = \pm 2$ is solvable in $\mathbb{Z}$.
* `Papers.arxiv_2211_05010.forall_four_add_two_four_add_two_isDiffOfSquares_iff`: sharp
  characterization across all squarefree $d \in \mathbb{Z}$, including the $d \equiv 5 \pmod 8$
  branch with odd solutions to $x^2 - d y^2 = \pm 4$.
* `Papers.arxiv_2211_05010.counterexample_four_add_two_isDiffOfSquares_five`: counterexample at
  $d = 5$ witnessing the $d \equiv 5 \pmod 8$ branch.

## Source correspondence

* Section 2, `\label{thm2.2}` and Section 5 obstruction:
  `forall_four_add_two_four_isDiffOfSquares_iff`,
  `forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two`,
  `forall_four_add_two_four_add_two_isDiffOfSquares_iff`,
  `counterexample_four_add_two_isDiffOfSquares_five`,
  `not_isDiffOfSquares_four_add_two_of_prime_odd_repr`.

## Formalization Notes

* Section 2, `\label{thm2.2}` (second part): the paper states that every $(4m + 2) + (4n + 2)
  \sqrt{d} \in \mathbb{Z}[\sqrt{d}]$ ($d$ squarefree) is a difference of two squares if and only
  if $d \equiv 2 \pmod 4$ and $x^2 - d y^2 = \pm 2$ is solvable in integers. This omits the case
  $d \equiv 5 \pmod 8$ with $x^2 - d y^2 = \pm 4$ solvable in odd integers $x, y$: at $d = 5$ we
  have $3^2 - 5 \cdot 1^2 = 4$, and every $(4m + 2, 4n + 2) \in \mathbb{Z}[\sqrt{5}]$ is a
  difference of two squares (`counterexample_four_add_two_isDiffOfSquares_five`). Under the
  standing Section 5 condition $d \equiv 2 \pmod 4$, the equivalence with $x^2 - d y^2 = \pm 2$
  holds (`forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two`).
-/

public section

namespace Papers.arxiv_2211_05010

open PaperLib

private lemma sq_mod_four_cases (z : ℤ) :
    (z % 2 = 0 → z ^ 2 % 4 = 0) ∧ (z % 2 = 1 → z ^ 2 % 4 = 1) := by
  constructor
  · intro hz
    have hq : z = 2 * (z / 2) := by omega
    have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by linear_combination (z + 2 * (z / 2)) * hq
    rw [hsq]; omega
  · intro hz
    have hq : z = 2 * (z / 2) + 1 := by omega
    have hsq : z ^ 2 = 4 * ((z / 2) ^ 2 + z / 2) + 1 := by
      linear_combination (z + 2 * (z / 2) + 1) * hq
    rw [hsq]; omega

private lemma sq_mod_eight_of_odd {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 2 * q + 1 := ⟨z / 2, by omega⟩
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m + 1 := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
    omega

private lemma diff_of_squares_factor {d : ℤ} {n : ℤ√d} (h : Ring.IsDiffOfSquares n) :
    ∃ γ δ : ℤ√d, γ * δ = n ∧ γ.re % 2 = δ.re % 2 ∧ γ.im % 2 = δ.im % 2 := by
  obtain ⟨α, β, hαβ⟩ := (Ring.isDiffOfSquares_iff).mp h
  refine ⟨α + β, α - β, ?_, ?_, ?_⟩
  · linear_combination -hαβ
  · have hsum : (α + β).re + (α - β).re = 2 * α.re := by simp; ring
    omega
  · have hsum : (α + β).im + (α - β).im = 2 * α.im := by simp; ring
    omega

private lemma isDiffOfSquares_of_even_sum_sub {d : ℤ} {γ δ n : ℤ√d} (hmul : γ * δ = n)
    (hre : (γ.re + δ.re) % 2 = 0) (him : (γ.im + δ.im) % 2 = 0) :
    Ring.IsDiffOfSquares n := by
  let α : ℤ√d := ⟨(γ.re + δ.re) / 2, (γ.im + δ.im) / 2⟩
  let β : ℤ√d := ⟨(γ.re - δ.re) / 2, (γ.im - δ.im) / 2⟩
  have hadd : α + β = γ := by
    ext <;> simp only [α, β, Zsqrtd.re_add, Zsqrtd.im_add] <;> omega
  have hsub : α - β = δ := by
    ext <;> simp only [α, β, Zsqrtd.re_sub, Zsqrtd.im_sub] <;> omega
  rw [Ring.isDiffOfSquares_iff]
  refine ⟨α, β, ?_⟩
  calc n
    _ = γ * δ := hmul.symm
    _ = (α + β) * (α - β) := by rw [hadd, hsub]
    _ = α ^ 2 - β ^ 2 := by ring

private lemma parity_of_mul_re_four_add_two {d m : ℤ} {γ δ : ℤ√d}
    (hre : γ.re % 2 = δ.re % 2) (him : γ.im % 2 = δ.im % 2)
    (hmul : (γ * δ).re = 4 * m + 2) :
    (d % 2 = 0 → γ.re % 2 = 0 ∧ γ.im % 2 = 1) ∧
    (d % 2 = 1 → γ.re % 2 = 1 ∧ γ.im % 2 = 1) := by
  rw [Zsqrtd.re_mul] at hmul
  have hgr : γ.re % 2 = 0 ∨ γ.re % 2 = 1 := by omega
  have hgi : γ.im % 2 = 0 ∨ γ.im % 2 = 1 := by omega
  have hnot_ee : ¬ (γ.re % 2 = 0 ∧ γ.im % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have h1' : γ.re = 2 * (γ.re / 2) := by omega
    have h2' : γ.im = 2 * (γ.im / 2) := by omega
    have h3' : δ.re = 2 * (δ.re / 2) := by omega
    have h4' : δ.im = 2 * (δ.im / 2) := by omega
    have h4dvd : γ.re * δ.re + d * γ.im * δ.im =
        4 * ((γ.re / 2) * (δ.re / 2) + d * (γ.im / 2) * (δ.im / 2)) := by
      linear_combination δ.re * h1' + 2 * (γ.re / 2) * h3' + d * δ.im * h2' +
        2 * d * (γ.im / 2) * h4'
    omega
  have hnot_eo : ¬ (γ.re % 2 = 1 ∧ γ.im % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have h1' : γ.re = 2 * (γ.re / 2) + 1 := by omega
    have h2' : γ.im = 2 * (γ.im / 2) := by omega
    have h3' : δ.re = 2 * (δ.re / 2) + 1 := by omega
    have h4' : δ.im = 2 * (δ.im / 2) := by omega
    have hodd : γ.re * δ.re + d * γ.im * δ.im =
        2 * (2 * (γ.re / 2) * (δ.re / 2) + γ.re / 2 + δ.re / 2 +
          2 * d * (γ.im / 2) * (δ.im / 2)) + 1 := by
      linear_combination δ.re * h1' + (2 * (γ.re / 2) + 1) * h3' +
        d * δ.im * h2' + 2 * d * (γ.im / 2) * h4'
    omega
  constructor <;> intro hd2
  · rcases hgr with h1 | h1 <;> rcases hgi with h2 | h2
    · exact False.elim (hnot_ee ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact False.elim (hnot_eo ⟨h1, h2⟩)
    · exfalso
      have h1' : γ.re = 2 * (γ.re / 2) + 1 := by omega
      have h3' : δ.re = 2 * (δ.re / 2) + 1 := by omega
      have hd' : d = 2 * (d / 2) := by omega
      have hodd : γ.re * δ.re + d * γ.im * δ.im =
          2 * (2 * (γ.re / 2) * (δ.re / 2) + γ.re / 2 + δ.re / 2 +
            (d / 2) * γ.im * δ.im) + 1 := by
        linear_combination δ.re * h1' + (2 * (γ.re / 2) + 1) * h3' + γ.im * δ.im * hd'
      omega
  · rcases hgr with h1 | h1 <;> rcases hgi with h2 | h2
    · exact False.elim (hnot_ee ⟨h1, h2⟩)
    · exfalso
      have h1' : γ.re = 2 * (γ.re / 2) := by omega
      have h2' : γ.im = 2 * (γ.im / 2) + 1 := by omega
      have h3' : δ.re = 2 * (δ.re / 2) := by omega
      have h4' : δ.im = 2 * (δ.im / 2) + 1 := by omega
      have hd' : d = 2 * (d / 2) + 1 := by omega
      have hodd : γ.re * δ.re + d * γ.im * δ.im =
          2 * (2 * (γ.re / 2) * (δ.re / 2) + (d / 2) * γ.im * δ.im +
            2 * (γ.im / 2) * (δ.im / 2) + γ.im / 2 + δ.im / 2) + 1 := by
        linear_combination δ.re * h1' + 2 * (γ.re / 2) * h3' + γ.im * δ.im * hd' +
          δ.im * h2' + (2 * (γ.im / 2) + 1) * h4'
      omega
    · exact False.elim (hnot_eo ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩

private lemma prime_dvd_factor_unit {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a * b = p) :
    a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1 := by
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hp_int.dvd_or_dvd ⟨1, by rw [hab, mul_one]⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqb : b * q = 1 := mul_left_cancel₀ hp_ne (by
      calc (p : ℤ) * (b * q) = ((p : ℤ) * q) * b := by ring
        _ = a * b := by rw [← hq]
        _ = (p : ℤ) * 1 := by rw [hab, mul_one])
    have hb1 : b.natAbs = 1 :=
      Nat.eq_one_of_mul_eq_one_right (by rw [← Int.natAbs_mul, hqb]; decide)
    rcases Int.natAbs_eq b with hb | hb <;> omega
  · have hqa : a * q = 1 := mul_left_cancel₀ hp_ne (by
      calc (p : ℤ) * (a * q) = a * ((p : ℤ) * q) := by ring
        _ = a * b := by rw [← hq]
        _ = (p : ℤ) * 1 := by rw [hab, mul_one])
    have ha1 : a.natAbs = 1 :=
      Nat.eq_one_of_mul_eq_one_right (by rw [← Int.natAbs_mul, hqa]; decide)
    rcases Int.natAbs_eq a with ha | ha <;> omega

private lemma odd_norm_div_of_mod_eight {d x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    (d % 8 = 1 → 8 ∣ x ^ 2 - d * y ^ 2) ∧ (d % 8 = 5 → 4 ∣ x ^ 2 - d * y ^ 2) := by
  have hx8 : x ^ 2 = 8 * (x ^ 2 / 8) + 1 := by have := sq_mod_eight_of_odd hx; omega
  have hy8 : y ^ 2 = 8 * (y ^ 2 / 8) + 1 := by have := sq_mod_eight_of_odd hy; omega
  constructor <;> intro hd8
  · have hd' : d = 8 * (d / 8) + 1 := by omega
    refine ⟨x ^ 2 / 8 - (d / 8) * y ^ 2 - y ^ 2 / 8, ?_⟩
    linear_combination hx8 - hy8 - y ^ 2 * hd'
  · have hd' : d = 8 * (d / 8) + 5 := by omega
    refine ⟨2 * (x ^ 2 / 8) - 2 * (d / 8) * y ^ 2 - 10 * (y ^ 2 / 8) - 1, ?_⟩
    linear_combination hx8 - 5 * hy8 - y ^ 2 * hd'

private lemma not_norm_one_of_mul_eq_two {d : ℤ} {γ δ : ℤ√d} (hmul : γ * δ = ⟨2, 0⟩)
    (hpar_re : γ.re % 2 = δ.re % 2) (hpar_im : γ.im % 2 = δ.im % 2)
    (h1 : γ.norm = 1 ∨ γ.norm = -1) : False := by
  have hγ_form : γ.norm = γ.re ^ 2 - d * γ.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hstar : ((γ.norm : ℤ√d) : ℤ√d) * δ = ⟨2, 0⟩ * star γ := by
    rw [Zsqrtd.norm_eq_mul_conj, mul_comm γ (star γ), mul_assoc, hmul, mul_comm]
  have heven : 2 ∣ γ.re ∧ 2 ∣ γ.im := by
    rcases h1 with hpos | hneg
    · rw [hpos, Int.cast_one, one_mul] at hstar
      have hre : δ.re = 2 * γ.re := by simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re hstar
      have him : δ.im = -2 * γ.im := by simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hstar
      exact ⟨by omega, by omega⟩
    · rw [hneg, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hstar
      have hre : δ.re = -2 * γ.re := by
        have := congrArg Zsqrtd.re hstar
        simp only [Zsqrtd.re_neg, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at this
        linarith
      have him : δ.im = 2 * γ.im := by
        have := congrArg Zsqrtd.im hstar
        simp only [Zsqrtd.im_neg, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at this
        linarith
      exact ⟨by omega, by omega⟩
  rcases heven with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have h4eq : γ.re ^ 2 - d * γ.im ^ 2 = 4 * (u ^ 2 - d * v ^ 2) := by rw [hu, hv]; ring
  rw [hγ_form, h4eq] at h1
  rcases h1 with h | h <;> omega

private lemma two_mul_isDiffOfSquares_of_norm_two {d x y m b : ℤ}
    (h : x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2)
    (hxb : (x * b) % 2 = 0) (hdyb : (d * y * b) % 2 = 0) :
    Ring.IsDiffOfSquares (⟨4 * m + 2, 2 * b⟩ : ℤ√d) := by
  have hxb2 : x * b = 2 * ((x * b) / 2) := by omega
  have hdyb2 : d * y * b = 2 * ((d * y * b) / 2) := by omega
  rcases h with hpos | hneg
  · let γ : ℤ√d := ⟨x, y⟩
    let δ : ℤ√d := ⟨x, -y⟩ * ⟨2 * m + 1, b⟩
    refine isDiffOfSquares_of_even_sum_sub (γ := γ) (δ := δ) ?_ ?_ ?_
    · have hγ : γ * ⟨x, -y⟩ = ⟨2, 0⟩ := by
        ext <;> simp only [γ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith
      calc γ * δ
        _ = (γ * ⟨x, -y⟩) * ⟨2 * m + 1, b⟩ := by rw [← mul_assoc]
        _ = ⟨2, 0⟩ * ⟨2 * m + 1, b⟩ := by rw [hγ]
        _ = ⟨4 * m + 2, 2 * b⟩ := Zsqrtd.ext (by simp; ring) (by simp)
    · have hre : γ.re + δ.re = 2 * (x * (m + 1) - (d * y * b) / 2) := by
        simp only [γ, δ, Zsqrtd.re_mul]; linear_combination -hdyb2
      omega
    · have him : γ.im + δ.im = 2 * ((x * b) / 2 - y * m) := by
        simp only [γ, δ, Zsqrtd.im_mul]; linear_combination hxb2
      omega
  · let γ : ℤ√d := ⟨x, y⟩
    let δ : ℤ√d := ⟨-x, y⟩ * ⟨2 * m + 1, b⟩
    refine isDiffOfSquares_of_even_sum_sub (γ := γ) (δ := δ) ?_ ?_ ?_
    · have hγ : γ * ⟨-x, y⟩ = ⟨2, 0⟩ := by
        ext <;> simp only [γ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith
      calc γ * δ
        _ = (γ * ⟨-x, y⟩) * ⟨2 * m + 1, b⟩ := by rw [← mul_assoc]
        _ = ⟨2, 0⟩ * ⟨2 * m + 1, b⟩ := by rw [hγ]
        _ = ⟨4 * m + 2, 2 * b⟩ := Zsqrtd.ext (by simp; ring) (by simp)
    · have hre : γ.re + δ.re = 2 * (-x * m + (d * y * b) / 2) := by
        simp only [γ, δ, Zsqrtd.re_mul]; linear_combination hdyb2
      omega
    · have him : γ.im + δ.im = 2 * (-((x * b) / 2) + y * (m + 1)) := by
        simp only [γ, δ, Zsqrtd.im_mul]; linear_combination -hxb2
      omega

/-- For any integer $d \in \mathbb{Z}$, every element of the form $(4m + 2, 4n) \in
\mathbb{Z}[\sqrt{d}]$ is a difference of two squares if and only if $x^2 - d y^2 = \pm 2$ is
solvable in integers. -/
theorem forall_four_add_two_four_isDiffOfSquares_iff {d : ℤ} :
    (∀ m n : ℤ, Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n⟩ : ℤ√d)) ↔
      ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2 := by
  constructor
  · intro h
    obtain ⟨γ, δ, hmul, hpar_re, hpar_im⟩ := diff_of_squares_factor (h 0 0)
    have hnorm : γ.norm * δ.norm = 4 := by
      have hn := congrArg Zsqrtd.norm hmul
      rw [Zsqrtd.norm_mul] at hn
      simpa [Zsqrtd.norm_def] using hn
    have hγ_form : γ.norm = γ.re ^ 2 - d * γ.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hle : γ.norm.natAbs ≤ 4 :=
      Int.natAbs_le_of_dvd_ne_zero ⟨δ.norm, hnorm.symm⟩ (by decide)
    have h0 : γ.norm ≠ 0 := by rintro h0; simp [h0] at hnorm
    have h3p : γ.norm ≠ 3 := by intro h3; rw [h3] at hnorm; omega
    have h3n : γ.norm ≠ -3 := by intro h3; rw [h3] at hnorm; omega
    have hcases : γ.norm = 1 ∨ γ.norm = -1 ∨ γ.norm = 2 ∨ γ.norm = -2 ∨
        γ.norm = 4 ∨ γ.norm = -4 := by omega
    rcases hcases with h1 | h1 | h2 | h2 | h4 | h4
    · exact False.elim (not_norm_one_of_mul_eq_two hmul hpar_re hpar_im (Or.inl h1))
    · exact False.elim (not_norm_one_of_mul_eq_two hmul hpar_re hpar_im (Or.inr h1))
    · exact ⟨γ.re, γ.im, Or.inl (hγ_form.symm.trans h2)⟩
    · exact ⟨γ.re, γ.im, Or.inr (hγ_form.symm.trans h2)⟩
    · exact False.elim (not_norm_one_of_mul_eq_two (mul_comm γ δ ▸ hmul) hpar_re.symm hpar_im.symm
        (Or.inl (by rw [h4] at hnorm; omega)))
    · exact False.elim (not_norm_one_of_mul_eq_two (mul_comm γ δ ▸ hmul) hpar_re.symm hpar_im.symm
        (Or.inr (by rw [h4] at hnorm; omega)))
  · rintro ⟨x, y, hxy⟩ m n
    have heq : (⟨4 * m + 2, 4 * n⟩ : ℤ√d) = ⟨4 * m + 2, 2 * (2 * n)⟩ :=
      Zsqrtd.ext rfl (by dsimp only; ring)
    rw [heq]
    exact two_mul_isDiffOfSquares_of_norm_two hxy
      (by have h1 : x * (2 * n) = 2 * (x * n) := by ring
          omega)
      (by have h2 : d * y * (2 * n) = 2 * (d * y * n) := by ring
          omega)

private lemma norm_two_parity_of_mod_four_eq_two {d x y : ℤ} (hd4 : d % 4 = 2)
    (h : x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2) : x % 2 = 0 ∧ y % 2 = 1 := by
  have h1 : (x ^ 2 - d * y ^ 2) % 4 = 2 := by rcases h with h | h <;> omega
  have hd : d = 4 * (d / 4) + 2 := by omega
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have := (sq_mod_four_cases x).1 hx; have := (sq_mod_four_cases y).1 hy
    have h4x : x ^ 2 = 4 * (x ^ 2 / 4) := by omega
    have h4y : y ^ 2 = 4 * (y ^ 2 / 4) := by omega
    have : x ^ 2 - d * y ^ 2 = 4 * (x ^ 2 / 4 - d * (y ^ 2 / 4)) := by
      linear_combination h4x - d * h4y
    omega
  · exact ⟨hx, hy⟩
  · have := (sq_mod_four_cases x).2 hx; have := (sq_mod_four_cases y).1 hy
    have h4x : x ^ 2 = 4 * (x ^ 2 / 4) + 1 := by omega
    have h4y : y ^ 2 = 4 * (y ^ 2 / 4) := by omega
    have : x ^ 2 - d * y ^ 2 = 4 * (x ^ 2 / 4 - d * (y ^ 2 / 4)) + 1 := by
      linear_combination h4x - d * h4y
    omega
  · have := (sq_mod_four_cases x).2 hx; have := (sq_mod_four_cases y).2 hy
    have h4x : x ^ 2 = 4 * (x ^ 2 / 4) + 1 := by omega
    have h4y : y ^ 2 = 4 * (y ^ 2 / 4) + 1 := by omega
    have : x ^ 2 - d * y ^ 2 = 4 * (x ^ 2 / 4 - 2 * (y ^ 2 / 4) - (d / 4) * y ^ 2) - 1 := by
      linear_combination h4x - 2 * h4y - y ^ 2 * hd
    omega

private lemma four_add_two_four_add_two_isDiffOfSquares_of_norm_two {d x y : ℤ}
    (hd4 : d % 4 = 2) (h : x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2) (m n : ℤ) :
    Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d) := by
  have hxy_par := norm_two_parity_of_mod_four_eq_two hd4 h
  have hx2 : x = 2 * (x / 2) := by omega
  have hd2 : d = 2 * (d / 2) := by omega
  have heq : (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d) = ⟨4 * m + 2, 2 * (2 * n + 1)⟩ :=
    Zsqrtd.ext rfl (by dsimp only; ring)
  rw [heq]
  exact two_mul_isDiffOfSquares_of_norm_two h
    (by have h1 : x * (2 * n + 1) = 2 * ((x / 2) * (2 * n + 1)) := by
          linear_combination (2 * n + 1) * hx2
        omega)
    (by have h2 : d * y * (2 * n + 1) = 2 * ((d / 2) * y * (2 * n + 1)) := by
          linear_combination y * (2 * n + 1) * hd2
        omega)

private lemma even_norm_of_even_re {d : ℤ} (hd : d % 2 = 0) {z : ℤ√d} (hz : z.re % 2 = 0) :
    z.norm % 2 = 0 := by
  rw [Zsqrtd.norm_def]
  have h1 : z.re = 2 * (z.re / 2) := by omega
  have hd2 : d = 2 * (d / 2) := by omega
  have h2eq : z.re * z.re - d * z.im * z.im =
      2 * (2 * (z.re / 2) ^ 2 - (d / 2) * z.im ^ 2) := by
    linear_combination (z.re + 2 * (z.re / 2)) * h1 - z.im ^ 2 * hd2
  omega

/-- In $\mathbb{Z}[\sqrt{d}]$ with $d \equiv 2 \pmod 4$, if $p$ is a prime with
$(2m + 1)^2 - d (2k + 1)^2 = p$ and $u^2 - d v^2 = \pm 2$ has no integer solution, then
$(4m + 2, 4k + 2)$ cannot be expressed as a difference of two squares in $\mathbb{Z}[\sqrt{d}]$. -/
theorem not_isDiffOfSquares_four_add_two_of_prime_odd_repr {d m k : ℤ} {p : ℕ}
    (hd4 : d % 4 = 2) (hp : p.Prime)
    (hrepr : (2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2 = p)
    (hno2 : ¬ ∃ u v : ℤ, u ^ 2 - d * v ^ 2 = 2 ∨ u ^ 2 - d * v ^ 2 = -2) :
    ¬ Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * k + 2⟩ : ℤ√d) := by
  intro hdiff
  obtain ⟨γ, δ, hmul, hpar_re, hpar_im⟩ := diff_of_squares_factor hdiff
  have hnorm_rhs : (⟨4 * m + 2, 4 * k + 2⟩ : ℤ√d).norm = 4 * (p : ℤ) := by
    rw [Zsqrtd.norm_def]
    calc (4 * m + 2) * (4 * m + 2) - d * (4 * k + 2) * (4 * k + 2)
      _ = 4 * ((2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2) := by ring
      _ = 4 * (p : ℤ) := by rw [hrepr]
  have hnorm_mul : γ.norm * δ.norm = 4 * (p : ℤ) := by
    have hn := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul, hnorm_rhs] at hn
    exact hn
  have hre_mul : (γ * δ).re = 4 * m + 2 := by rw [hmul]
  have hpar := (parity_of_mul_re_four_add_two hpar_re hpar_im hre_mul).1 (by omega)
  have hgn : γ.norm % 2 = 0 := even_norm_of_even_re (by omega) hpar.1
  have hdn : δ.norm % 2 = 0 := even_norm_of_even_re (by omega) (by omega)
  rcases (Int.dvd_of_emod_eq_zero hgn) with ⟨a, ha⟩
  rcases (Int.dvd_of_emod_eq_zero hdn) with ⟨b, hb⟩
  rw [ha, hb] at hnorm_mul
  have hab : a * b = (p : ℤ) := by linarith
  have hγn : γ.re ^ 2 - d * γ.im ^ 2 = γ.norm := by rw [Zsqrtd.norm_def]; ring
  have hδn : δ.re ^ 2 - d * δ.im ^ 2 = δ.norm := by rw [Zsqrtd.norm_def]; ring
  rcases prime_dvd_factor_unit hp hab with rfl | rfl | rfl | rfl
  · exact hno2 ⟨γ.re, γ.im, Or.inl (by linarith)⟩
  · exact hno2 ⟨γ.re, γ.im, Or.inr (by linarith)⟩
  · exact hno2 ⟨δ.re, δ.im, Or.inl (by linarith)⟩
  · exact hno2 ⟨δ.re, δ.im, Or.inr (by linarith)⟩

/-- Under the standing hypothesis $d \equiv 2 \pmod 4$ ($d$ squarefree), every element of the
form $(4m + 2, 4n + 2) \in \mathbb{Z}[\sqrt{d}]$ is a difference of two squares if and only if
$x^2 - d y^2 = \pm 2$ is solvable in integers. -/
theorem forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two {d : ℤ}
    (hsf : Squarefree d) (hd4 : d % 4 = 2) :
    (∀ m n : ℤ, Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d)) ↔
      ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2 := by
  constructor
  · intro h
    by_contra hno2
    obtain ⟨p, hp, _, m, k, hrepr⟩ := (infinite_primes_mod_four_eq_three_odd_repr hsf hd4).nonempty
    exact not_isDiffOfSquares_four_add_two_of_prime_odd_repr hd4 hp hrepr hno2 (h m k)
  · rintro ⟨x, y, hxy⟩ m n
    exact four_add_two_four_add_two_isDiffOfSquares_of_norm_two hd4 hxy m n

private lemma isDiffOfSquares_four_add_two_of_odd_norm_four {d x y : ℤ}
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4) (m n : ℤ) :
    Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d) := by
  have hx4 := (sq_mod_four_cases x).2 hx
  have hy4 := (sq_mod_four_cases y).2 hy
  have h4x : x ^ 2 = 4 * (x ^ 2 / 4) + 1 := by omega
  have h4y : y ^ 2 = 4 * (y ^ 2 / 4) + 1 := by omega
  have hd4 : d % 4 = 1 := by
    have hdiff : (x ^ 2 - d * y ^ 2) - (1 - d) = 4 * (x ^ 2 / 4 - d * (y ^ 2 / 4)) := by
      linear_combination h4x - d * h4y
    rcases h with h4 | h4 <;> omega
  let ε : ℤ := if x ^ 2 - d * y ^ 2 = 4 then 1 else -1
  have hε_sq : x ^ 2 - d * y ^ 2 = 4 * ε := by
    rcases h with h4 | h4
    · simp [ε, h4]
    · simp [ε, h4]
  have hε_cases : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hx2 : x = 2 * (x / 2) + 1 := by omega
  have hy2 : y = 2 * (y / 2) + 1 := by omega
  have hd2 : d = 2 * (d / 2) + 1 := by omega
  have hd4' : d = 4 * (d / 4) + 1 := by omega
  have hnum1_even : (ε * x * (2 * m + 1) - ε * d * y * (2 * n + 1)) % 2 = 0 := by
    have heq : ε * x * (2 * m + 1) - ε * d * y * (2 * n + 1) =
        2 * (ε * ((x / 2) * (2 * m + 1) + m - (d / 2) * y * (2 * n + 1) -
          (y / 2) * (2 * n + 1) - n)) := by
      linear_combination ε * (2 * m + 1) * hx2 - ε * y * (2 * n + 1) * hd2 -
        ε * (2 * n + 1) * hy2
    omega
  have hnum2_even : (ε * x * (2 * n + 1) - ε * y * (2 * m + 1)) % 2 = 0 := by
    have heq : ε * x * (2 * n + 1) - ε * y * (2 * m + 1) =
        2 * (ε * ((x / 2) * (2 * n + 1) + n - (y / 2) * (2 * m + 1) - m)) := by
      linear_combination ε * (2 * n + 1) * hx2 - ε * (2 * m + 1) * hy2
    omega
  let γ₀ : ℤ√d := ⟨x, y⟩
  let δ₀ : ℤ√d :=
    ⟨(ε * x * (2 * m + 1) - ε * d * y * (2 * n + 1)) / 2,
      (ε * x * (2 * n + 1) - ε * y * (2 * m + 1)) / 2⟩
  have hγ₀_mul : γ₀ * ⟨ε * x, -ε * y⟩ = ⟨4, 0⟩ := by
    have hε2 : ε * ε = 1 := by rcases hε_cases with hε | hε <;> rw [hε] <;> norm_num
    ext
    · simp only [γ₀, Zsqrtd.re_mul]; linear_combination ε * hε_sq + 4 * hε2
    · simp only [γ₀, Zsqrtd.im_mul]; ring
  have hmul₀ : γ₀ * δ₀ = ⟨4 * m + 2, 4 * n + 2⟩ := by
    have h2 : (2 : ℤ√d) * (γ₀ * δ₀) = (2 : ℤ√d) * ⟨4 * m + 2, 4 * n + 2⟩ := by
      have h2δ : (2 : ℤ√d) * δ₀ = ⟨ε * x, -ε * y⟩ * ⟨2 * m + 1, 2 * n + 1⟩ := by
        have hre : 2 * δ₀.re = ε * x * (2 * m + 1) - ε * d * y * (2 * n + 1) := by
          dsimp only [δ₀]; omega
        have him : 2 * δ₀.im = ε * x * (2 * n + 1) - ε * y * (2 * m + 1) := by
          dsimp only [δ₀]; omega
        ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
        · linear_combination hre
        · linear_combination him
      calc (2 : ℤ√d) * (γ₀ * δ₀)
        _ = γ₀ * ((2 : ℤ√d) * δ₀) := by ring
        _ = (γ₀ * ⟨ε * x, -ε * y⟩) * ⟨2 * m + 1, 2 * n + 1⟩ := by rw [h2δ, mul_assoc]
        _ = ⟨4, 0⟩ * ⟨2 * m + 1, 2 * n + 1⟩ := by rw [hγ₀_mul]
        _ = (2 : ℤ√d) * ⟨4 * m + 2, 4 * n + 2⟩ := by ext <;> simp <;> ring
    exact Zsqrtd.eq_of_smul_eq_smul_left (by decide) h2
  have hδ₀_par : δ₀.re % 2 = δ₀.im % 2 := by
    have h1 : 2 * δ₀.re = ε * x * (2 * m + 1) - ε * d * y * (2 * n + 1) := by
      dsimp only [δ₀]; omega
    have h2 : 2 * δ₀.im = ε * x * (2 * n + 1) - ε * y * (2 * m + 1) := by
      dsimp only [δ₀]; omega
    have hdiv4 : 2 * (δ₀.re + δ₀.im) =
        4 * (ε * ((x / 2 - y / 2) * (m + n + 1) - (d / 4) * y * (2 * n + 1))) := by
      linear_combination h1 + h2 + 2 * ε * (m + n + 1) * hx2 -
        2 * ε * (m + n + 1) * hy2 - ε * y * (2 * n + 1) * hd4'
    omega
  by_cases hδ_odd : δ₀.re % 2 = 1
  · exact isDiffOfSquares_of_even_sum_sub hmul₀ (by dsimp only [γ₀]; omega)
      (by dsimp only [γ₀]; omega)
  · let δ₁ : ℤ√d := ⟨δ₀.re / 2, δ₀.im / 2⟩
    have hδ₀_eq : δ₀ = (2 : ℤ√d) * δ₁ := by
      ext <;> simp only [δ₁, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] <;>
        omega
    have hγ₀δ₁ : γ₀ * δ₁ = ⟨2 * m + 1, 2 * n + 1⟩ := by
      apply Zsqrtd.eq_of_smul_eq_smul_left (a := 2) (by decide)
      calc (2 : ℤ√d) * (γ₀ * δ₁)
        _ = γ₀ * ((2 : ℤ√d) * δ₁) := by ring
        _ = γ₀ * δ₀ := by rw [← hδ₀_eq]
        _ = ⟨4 * m + 2, 4 * n + 2⟩ := hmul₀
        _ = (2 : ℤ√d) * ⟨2 * m + 1, 2 * n + 1⟩ := by ext <;> simp <;> ring
    have hsum_δ₁ : (δ₁.re + δ₁.im) % 2 = 1 := by
      have hre : x * δ₁.re + d * y * δ₁.im = 2 * m + 1 := by
        simpa [γ₀, Zsqrtd.re_mul] using congrArg Zsqrtd.re hγ₀δ₁
      have hmod2 : (x * δ₁.re + d * y * δ₁.im) - (δ₁.re + δ₁.im) =
          2 * ((x / 2) * δ₁.re + ((d / 2) * y + y / 2) * δ₁.im) := by
        linear_combination δ₁.re * hx2 + y * δ₁.im * hd2 + δ₁.im * hy2
      omega
    let A : ℤ := x ^ 2 / 4 + (d / 4) * y ^ 2 + y ^ 2 / 4
    have hsum4 : x ^ 2 + d * y ^ 2 = 2 * (2 * A + 1) := by
      dsimp only [A]; linear_combination h4x + y ^ 2 * hd4' + h4y
    let γ₁ : ℤ√d := ⟨(x ^ 2 + d * y ^ 2) / 2, x * y⟩
    let δ₂ : ℤ√d := δ₁ * ⟨ε * x, -ε * y⟩
    have hγ₁_re : γ₁.re = 2 * A + 1 := by
      dsimp only [γ₁]; rw [hsum4]; exact Int.mul_ediv_cancel_left _ (by decide)
    have hmul₁ : γ₁ * δ₂ = ⟨4 * m + 2, 4 * n + 2⟩ := by
      apply Zsqrtd.eq_of_smul_eq_smul_left (a := 2) (by decide)
      have h2γ₁ : (2 : ℤ√d) * γ₁ = γ₀ * γ₀ := by
        ext
        · simp only [γ₀, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
          change 2 * γ₁.re + d * 0 * γ₁.im = x * x + d * y * y
          rw [hγ₁_re, ← hsum4]; ring
        · simp only [γ₁, γ₀, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; ring
      calc (2 : ℤ√d) * (γ₁ * δ₂)
        _ = ((2 : ℤ√d) * γ₁) * (δ₁ * ⟨ε * x, -ε * y⟩) := by ring
        _ = (γ₀ * ⟨ε * x, -ε * y⟩) * (γ₀ * δ₁) := by rw [h2γ₁]; ring
        _ = ⟨4, 0⟩ * ⟨2 * m + 1, 2 * n + 1⟩ := by rw [hγ₀_mul, hγ₀δ₁]
        _ = (2 : ℤ√d) * ⟨4 * m + 2, 4 * n + 2⟩ := by ext <;> simp <;> ring
    have hγ₁_re_odd : γ₁.re % 2 = 1 := by rw [hγ₁_re]; omega
    have hγ₁_im_odd : γ₁.im % 2 = 1 := by
      have hxy_eq : γ₁.im = 2 * (2 * (x / 2) * (y / 2) + x / 2 + y / 2) + 1 := by
        dsimp only [γ₁]; linear_combination y * hx2 + (2 * (x / 2) + 1) * hy2
      rw [hxy_eq]; omega
    have hδ₂_re_odd : δ₂.re % 2 = 1 := by
      have hre_eq : δ₂.re = δ₁.re * (ε * x) + d * δ₁.im * (-ε * y) := by
        dsimp only [δ₂]; rw [Zsqrtd.re_mul]
      have hdiff : δ₂.re - ε * (δ₁.re + δ₁.im) =
          2 * (ε * (δ₁.re * (x / 2) - ((d / 2) * y + y / 2 + 1) * δ₁.im)) := by
        rw [hre_eq]; linear_combination ε * δ₁.re * hx2 - ε * y * δ₁.im * hd2 - ε * δ₁.im * hy2
      rcases hε_cases with hε | hε <;> rw [hε] at hdiff <;> omega
    have hδ₂_im_odd : δ₂.im % 2 = 1 := by
      have him_eq : δ₂.im = δ₁.re * (-ε * y) + δ₁.im * (ε * x) := by
        dsimp only [δ₂]; rw [Zsqrtd.im_mul]
      have hdiff : δ₂.im - ε * (δ₁.re + δ₁.im) =
          2 * (ε * (-(y / 2 + 1) * δ₁.re + (x / 2) * δ₁.im)) := by
        rw [him_eq]; linear_combination -ε * δ₁.re * hy2 + ε * δ₁.im * hx2
      rcases hε_cases with hε | hε <;> rw [hε] at hdiff <;> omega
    exact isDiffOfSquares_of_even_sum_sub hmul₁ (by omega) (by omega)

private lemma exists_odd_norm_four_of_mod_eight_eq_five {d : ℤ} (hsf : Squarefree d)
    (hd8 : d % 8 = 5)
    (h : ∀ m n : ℤ, Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d)) :
    ∃ x y : ℤ, x % 2 = 1 ∧ y % 2 = 1 ∧ (x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4) := by
  obtain ⟨p, m, k, hp_prime, h4p⟩ := exists_prime_four_mul_eq_odd_repr_of_mod_eight_eq_five hsf hd8
  obtain ⟨γ, δ, hmul, hpar_re, hpar_im⟩ := diff_of_squares_factor (h m k)
  have hre_mul : (γ * δ).re = 4 * m + 2 := by rw [hmul]
  obtain ⟨hgr, hgi⟩ := (parity_of_mul_re_four_add_two hpar_re hpar_im hre_mul).2 (by omega)
  have hnorm_rhs : (⟨4 * m + 2, 4 * k + 2⟩ : ℤ√d).norm = 16 * (p : ℤ) := by
    rw [Zsqrtd.norm_def]
    calc (4 * m + 2) * (4 * m + 2) - d * (4 * k + 2) * (4 * k + 2)
      _ = 4 * ((2 * m + 1) ^ 2 - d * (2 * k + 1) ^ 2) := by ring
      _ = 16 * (p : ℤ) := by rw [← h4p]; ring
  have hnorm_mul : γ.norm * δ.norm = 16 * (p : ℤ) := by
    have hn := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul, hnorm_rhs] at hn
    exact hn
  have h4g : 4 ∣ γ.norm := by
    rw [Zsqrtd.norm_def]
    simpa only [sq, mul_assoc] using (odd_norm_div_of_mod_eight hgr hgi).2 hd8
  have h4d : 4 ∣ δ.norm := by
    rw [Zsqrtd.norm_def]
    simpa only [sq, mul_assoc] using (odd_norm_div_of_mod_eight (by omega : δ.re % 2 = 1)
      (by omega : δ.im % 2 = 1)).2 hd8
  rcases h4g with ⟨a, ha⟩
  rcases h4d with ⟨b, hb⟩
  rw [ha, hb] at hnorm_mul
  have hab : a * b = (p : ℤ) := by linarith
  have hγn : γ.re ^ 2 - d * γ.im ^ 2 = γ.norm := by rw [Zsqrtd.norm_def]; ring
  have hδn : δ.re ^ 2 - d * δ.im ^ 2 = δ.norm := by rw [Zsqrtd.norm_def]; ring
  rcases prime_dvd_factor_unit hp_prime hab with rfl | rfl | rfl | rfl
  · exact ⟨γ.re, γ.im, hgr, hgi, Or.inl (by linarith)⟩
  · exact ⟨γ.re, γ.im, hgr, hgi, Or.inr (by linarith)⟩
  · exact ⟨δ.re, δ.im, by omega, by omega, Or.inl (by linarith)⟩
  · exact ⟨δ.re, δ.im, by omega, by omega, Or.inr (by linarith)⟩

/-- Sharp characterization of when every element $(4m + 2, 4n + 2) \in \mathbb{Z}[\sqrt{d}]$
($d$ squarefree) is a difference of two squares: either $d \equiv 2 \pmod 4$ and $x^2 - d y^2 =
\pm 2$ is solvable in integers, or $x^2 - d y^2 = \pm 4$ is solvable in odd integers $x, y$
(which can occur when $d \equiv 5 \pmod 8$, e.g. $d = 5$). -/
theorem forall_four_add_two_four_add_two_isDiffOfSquares_iff {d : ℤ} (hsf : Squarefree d) :
    (∀ m n : ℤ, Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d)) ↔
      (d % 4 = 2 ∧ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2) ∨
      (∃ x y : ℤ, x % 2 = 1 ∧ y % 2 = 1 ∧ (x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4)) := by
  have hd_mod4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hd_mod4 with hd0 | hd1 | hd2 | hd3
  · exfalso
    have h2 : (2 : ℤ) * 2 ∣ d := ⟨d / 4, by omega⟩
    exact absurd (Int.isUnit_iff.mp (hsf 2 h2)) (by decide)
  · have hd_mod8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
    rcases hd_mod8 with hd8 | hd8
    · constructor
      · intro h
        exfalso
        have h64 : ∀ m n : ℤ, 64 ∣ (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d).norm := by
          intro m n
          obtain ⟨γ, δ, hmul, hpar_re, hpar_im⟩ := diff_of_squares_factor (h m n)
          have hre_mul : (γ * δ).re = 4 * m + 2 := by rw [hmul]
          obtain ⟨hgr, hgi⟩ := (parity_of_mul_re_four_add_two hpar_re hpar_im hre_mul).2 (by omega)
          have hgn : 8 ∣ γ.norm := by
            rw [Zsqrtd.norm_def]
            simpa only [sq, mul_assoc] using (odd_norm_div_of_mod_eight hgr hgi).1 hd8
          have hdn : 8 ∣ δ.norm := by
            rw [Zsqrtd.norm_def]
            simpa only [sq, mul_assoc] using (odd_norm_div_of_mod_eight (by omega : δ.re % 2 = 1)
              (by omega : δ.im % 2 = 1)).1 hd8
          rcases hgn with ⟨a, ha⟩
          rcases hdn with ⟨b, hb⟩
          have hnorm_eq : (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√d).norm = γ.norm * δ.norm := by
            rw [← hmul, Zsqrtd.norm_mul]
          rw [hnorm_eq, ha, hb]
          exact ⟨a * b, by ring⟩
        have h00 : 64 ∣ 4 * (1 - d) := by
          have := h64 0 0; rw [Zsqrtd.norm_def] at this; convert this using 1; ring
        have h10 : 64 ∣ 4 * (9 - d) := by
          have := h64 1 0; rw [Zsqrtd.norm_def] at this; convert this using 1; ring
        have hsub : 64 ∣ 4 * (9 - d) - 4 * (1 - d) := dvd_sub h10 h00
        omega
      · rintro (⟨h42, _⟩ | ⟨x, y, hx, hy, h4⟩)
        · omega
        · exfalso
          obtain ⟨k, hk⟩ := (odd_norm_div_of_mod_eight hx hy).1 hd8
          rcases h4 with h4 | h4 <;> omega
    · constructor
      · intro h
        exact Or.inr (exists_odd_norm_four_of_mod_eight_eq_five hsf hd8 h)
      · rintro (⟨h42, _⟩ | ⟨x, y, hx, hy, h4⟩)
        · omega
        · exact isDiffOfSquares_four_add_two_of_odd_norm_four hx hy h4
  · constructor
    · intro h
      exact Or.inl ⟨hd2,
        (forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two hsf hd2).mp h⟩
    · rintro (⟨_, hxy⟩ | ⟨x, y, hx, hy, h4⟩)
      · exact (forall_four_add_two_four_add_two_isDiffOfSquares_iff_of_mod_four_eq_two
          hsf hd2).mpr hxy
      · exfalso
        have h4x : x ^ 2 = 4 * (x ^ 2 / 4) + 1 := by have := (sq_mod_four_cases x).2 hx; omega
        have h4y : y ^ 2 = 4 * (y ^ 2 / 4) + 1 := by have := (sq_mod_four_cases y).2 hy; omega
        have hdiff : (x ^ 2 - d * y ^ 2) - (1 - d) = 4 * (x ^ 2 / 4 - d * (y ^ 2 / 4)) := by
          linear_combination h4x - d * h4y
        rcases h4 with h4 | h4 <;> omega
  · constructor
    · intro h
      exfalso
      obtain ⟨γ, δ, hmul, hpar_re, hpar_im⟩ := diff_of_squares_factor (h 0 0)
      have hre_mul : (γ * δ).re = 4 * 0 + 2 := by rw [hmul]
      obtain ⟨hgr, hgi⟩ := (parity_of_mul_re_four_add_two hpar_re hpar_im hre_mul).2 (by omega)
      have him_mul : γ.re * δ.im + γ.im * δ.re = 2 := by
        simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hmul
      let a := γ.re / 2; let b := γ.im / 2; let c := δ.re / 2; let e := δ.im / 2; let q := d / 4
      have h1 : γ.re = 2 * a + 1 := by omega
      have h2 : γ.im = 2 * b + 1 := by omega
      have h3 : δ.re = 2 * c + 1 := by omega
      have h4 : δ.im = 2 * e + 1 := by omega
      have hd4' : d = 4 * q + 3 := by omega
      have hsum4 : (γ * δ).re + (γ.re * δ.im + γ.im * δ.re) =
          4 * (a * c + a * e + b * c + 3 * b * e + q * (2 * b + 1) * (2 * e + 1) +
            a + 2 * b + c + 2 * e + 1) + 2 := by
        rw [Zsqrtd.re_mul, h1, h2, h3, h4, hd4']; ring
      omega
    · rintro (⟨h42, _⟩ | ⟨x, y, hx, hy, h4⟩)
      · omega
      · exfalso
        have h4x : x ^ 2 = 4 * (x ^ 2 / 4) + 1 := by have := (sq_mod_four_cases x).2 hx; omega
        have h4y : y ^ 2 = 4 * (y ^ 2 / 4) + 1 := by have := (sq_mod_four_cases y).2 hy; omega
        have hdiff : (x ^ 2 - d * y ^ 2) - (1 - d) = 4 * (x ^ 2 / 4 - d * (y ^ 2 / 4)) := by
          linear_combination h4x - d * h4y
        rcases h4 with h4 | h4 <;> omega

/-- Counterexample witnessing the $d \equiv 5 \pmod 8$ squarefree branch for representing
$(4m + 2, 4n + 2)$ as a difference of two squares: at $d = 5$ (which is squarefree with
$5 \not\equiv 2 \pmod 4$), every $(4m + 2, 4n + 2) \in \mathbb{Z}[\sqrt{5}]$ is a difference of
two squares via $3^2 - 5 \cdot 1^2 = 4$. -/
theorem counterexample_four_add_two_isDiffOfSquares_five :
    Squarefree (5 : ℤ) ∧
      (∀ m n : ℤ, Ring.IsDiffOfSquares (⟨4 * m + 2, 4 * n + 2⟩ : ℤ√5)) ∧
      ¬ ((5 : ℤ) % 4 = 2 ∧
        ∃ x y : ℤ, x ^ 2 - 5 * y ^ 2 = 2 ∨ x ^ 2 - 5 * y ^ 2 = -2) := by
  have hsf : Squarefree (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (Int.natAbs 5))).squarefree
  refine ⟨hsf, ?_, by omega⟩
  exact isDiffOfSquares_four_add_two_of_odd_norm_four (d := 5) (x := 3) (y := 1)
    (by decide) (by decide) (Or.inl (by norm_num))

end Papers.arxiv_2211_05010
