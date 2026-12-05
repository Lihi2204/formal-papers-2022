module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baian Liu, JiaYan Yap, "Longest and
   Shortest Factorizations in Embedding Dimension Three", arXiv:2209.12113,
   https://arxiv.org/abs/2209.12113, DOI: https://doi.org/10.2140/involve.2023.16.673. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12113.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2): `ℤ³` Lattice Uniqueness and the `0`-Matrix Bijections

This file completes Section 2 of Baian Liu and JiaYan Yap, *Longest and Shortest Factorizations
in Embedding Dimension Three* (`arXiv:2209.12113`, *Involve* 16 (2023) 673–688):

- `zeroMatrix_eq_of_zeroMatrixGen_eq` (Rosales–García-Sánchez Theorem 8): `ℤ³` lattice basis
  uniqueness for positive off-diagonal `3 × 3` matrices with `gcd(A_0, A_1, A_2) = 1`.
- `minimalGenerators_closure_zeroMatrixGen`: minimality of `{A_0, A_1, A_2}` when `A_0 < A_1 < A_2`
  and `gcd(A_0, A_1, A_2) = 1`.
- §2 Theorem 2.6 (`Thm:CoprimeBijection`): `IsCoprimeZeroMatrix`, `IsCoprimeEdimThree`, and
  `coprimeBijection`.
- §2 Definition 2.9 & Repaired Theorem 2.10 (`Thm:Bijection`): `IsZeroMatrix`,
  `IsThreeBettiEdimThree`, `bijection`, and `associatedZeroMatrix`.
- §2 prose remark following Remark 2.4 (`six_seven_ten_three_betti_not_pairwise_coprime`):
  witnesses that `|Betti(S)| = 3` does not imply pairwise coprimality of minimal generators.
-/

@[expose] public section

open AddSubmonoid

namespace Papers.arxiv_2209_12113

/-! ### `ℤ³` lattice basis uniqueness (Rosales–García-Sánchez Theorem 8) -/

section ZeroMatrixUniqueness

/-- Three-vector integer Bézout representation: if `gcd(a, b, c) = 1`, there exist
`x, y, z : ℤ` with `x * a + y * b + z * c = 1`. -/
private lemma exists_bezout_three {a b c : ℕ} (hg : (a.gcd b).gcd c = 1) :
    ∃ x y z : ℤ, x * a + y * b + z * c = 1 := by
  let d := a.gcd b
  have h1 : (d : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  have h2 : ((d.gcd c : ℕ) : ℤ) = (d : ℤ) * Nat.gcdA d c + (c : ℤ) * Nat.gcdB d c :=
    Nat.gcd_eq_gcd_ab d c
  rw [hg, Nat.cast_one, h1] at h2
  refine ⟨Nat.gcdA a b * Nat.gcdA d c, Nat.gcdB a b * Nat.gcdA d c, Nat.gcdB d c, ?_⟩
  linarith [h2]

/-- Nonnegative decomposition of any `w ∈ ℤ³` orthogonal to `(A_0, A_1, A_2)` as a combination
`l_0 v_0 + l_1 v_1 + l_2 v_2` with `l_i ≥ 0` and at least one `l_i = 0`. -/
private lemma orthogonal_decomp_rows {a01 a02 a10 a12 a20 a21 : ℕ}
    (hg : ((a01 * a02 + a01 * a12 + a02 * a21).gcd
      (a02 * a10 + a10 * a12 + a12 * a20)).gcd
      (a01 * a20 + a10 * a21 + a20 * a21) = 1)
    (w0 w1 w2 : ℤ)
    (horth : w0 * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
      w1 * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
      w2 * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0) :
    ∃ l0 l1 l2 : ℤ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l0 = 0 ∨ l1 = 0 ∨ l2 = 0) ∧
      w0 = l0 * (-(a10 : ℤ) - a20) + l1 * (a10 : ℤ) + l2 * (a20 : ℤ) ∧
      w1 = l0 * (a01 : ℤ) + l1 * (-(a01 : ℤ) - a21) + l2 * (a21 : ℤ) ∧
      w2 = l0 * (a02 : ℤ) + l1 * (a12 : ℤ) + l2 * (-(a02 : ℤ) - a12) := by
  obtain ⟨x0, x1, x2, hbez⟩ := exists_bezout_three hg
  push_cast at hbez
  set u00 : ℤ := -(a10 : ℤ) - a20
  set u01 : ℤ := (a01 : ℤ)
  set u02 : ℤ := (a02 : ℤ)
  set u10 : ℤ := (a10 : ℤ)
  set u11 : ℤ := -(a01 : ℤ) - a21
  set u12 : ℤ := (a12 : ℤ)
  have hcross0 : u01 * u12 - u02 * u11 = (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) := by
    simp only [u01, u02, u11, u12]; ring
  have hcross1 : u02 * u10 - u00 * u12 = (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) := by
    simp only [u00, u02, u10, u12]; ring
  have hcross2 : u00 * u11 - u01 * u10 = (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) := by
    simp only [u00, u01, u10, u11]; ring
  let μ : ℤ := x0 * (w1 * u12 - w2 * u11) + x1 * (w2 * u10 - w0 * u12) +
    x2 * (w0 * u11 - w1 * u10)
  let ν : ℤ := x0 * (u01 * w2 - u02 * w1) + x1 * (u02 * w0 - u00 * w2) +
    x2 * (u00 * w1 - u01 * w0)
  have hcomb0 : μ * u00 + ν * u10 = w0 := by
    have hid : μ * u00 + ν * u10 +
        (w0 * (u01 * u12 - u02 * u11) + w1 * (u02 * u10 - u00 * u12) +
          w2 * (u00 * u11 - u01 * u10)) * x0 =
        (x0 * (u01 * u12 - u02 * u11) + x1 * (u02 * u10 - u00 * u12) +
          x2 * (u00 * u11 - u01 * u10)) * w0 := by
      dsimp only [μ, ν]; ring
    rw [hcross0, hcross1, hcross2, horth, hbez] at hid
    linarith
  have hcomb1 : μ * u01 + ν * u11 = w1 := by
    have hid : μ * u01 + ν * u11 +
        (w0 * (u01 * u12 - u02 * u11) + w1 * (u02 * u10 - u00 * u12) +
          w2 * (u00 * u11 - u01 * u10)) * x1 =
        (x0 * (u01 * u12 - u02 * u11) + x1 * (u02 * u10 - u00 * u12) +
          x2 * (u00 * u11 - u01 * u10)) * w1 := by
      dsimp only [μ, ν]; ring
    rw [hcross0, hcross1, hcross2, horth, hbez] at hid
    linarith
  have hcomb2 : μ * u02 + ν * u12 = w2 := by
    have hid : μ * u02 + ν * u12 +
        (w0 * (u01 * u12 - u02 * u11) + w1 * (u02 * u10 - u00 * u12) +
          w2 * (u00 * u11 - u01 * u10)) * x2 =
        (x0 * (u01 * u12 - u02 * u11) + x1 * (u02 * u10 - u00 * u12) +
          x2 * (u00 * u11 - u01 * u10)) * w2 := by
      dsimp only [μ, ν]; ring
    rw [hcross0, hcross1, hcross2, horth, hbez] at hid
    linarith
  let m : ℤ := min (min μ ν) 0
  refine ⟨μ - m, ν - m, -m, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hm : m = μ ∨ m = ν ∨ m = 0 := by
      rcases min_choice (min μ ν) 0 with h | h
      · rcases min_choice μ ν with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    omega
  · simp only [← hcomb0, u00, u10]; ring
  · simp only [← hcomb1, u01, u11]; ring
  · simp only [← hcomb2, u02, u12]; ring

/-- Pure integer lemma: a `3 × 3` nonnegative change-of-basis matrix with row-zeros and
determinant `1` must be the identity. -/
private lemma unimodular_sign_identity {p0 p1 p2 q0 q1 q2 s0 s1 s2 : ℤ}
    (hp0_nn : 0 ≤ p0) (hp1_nn : 0 ≤ p1) (hp2_nn : 0 ≤ p2)
    (hq0_nn : 0 ≤ q0) (hq1_nn : 0 ≤ q1) (hq2_nn : 0 ≤ q2)
    (hs0_nn : 0 ≤ s0) (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2)
    (hp_z : p1 = 0 ∨ p2 = 0) (hq_z : q0 = 0 ∨ q2 = 0) (hs_z : s0 = 0 ∨ s1 = 0)
    (hp1 : p1 < p0) (hp2 : p2 < p0)
    (hq0 : q0 < q1) (hq2 : q2 < q1)
    (hs0 : s0 < s2) (hs1 : s1 < s2)
    (hsum1 : p0 + q0 + s0 = p1 + q1 + s1) (hsum2 : p1 + q1 + s1 = p2 + q2 + s2)
    (hdet01 : (p0 - p2) * (q1 - q2) - (p1 - p2) * (q0 - q2) = 1)
    (hdet12 : (q1 - q0) * (s2 - s0) - (q2 - q0) * (s1 - s0) = 1)
    (hdet20 : (s2 - s1) * (p0 - p1) - (s0 - s1) * (p2 - p1) = 1) :
    p0 = 1 ∧ p1 = 0 ∧ p2 = 0 ∧ q0 = 0 ∧ q1 = 1 ∧ q2 = 0 ∧ s0 = 0 ∧ s1 = 0 ∧ s2 = 1 := by
  have h1 : ∀ {a b c d : ℤ}, 0 ≤ b → 0 ≤ c → b < a → c < d → a * d - b * c = 1 →
      a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
    intro a b c d hb hc hba hcd hdet
    have hge : (b + 1) * (c + 1) ≤ a * d := by nlinarith
    have : b + c ≤ 0 := by nlinarith
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    rw [hb0, hc0] at hdet
    have ha1 : a = 1 := by nlinarith
    have hd1 : d = 1 := by nlinarith
    exact ⟨ha1, hb0, hc0, hd1⟩
  rcases hp_z with rfl | rfl <;> rcases hq_z with rfl | rfl <;> rcases hs_z with rfl | rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hq2_nn hs1_nn hq2 hs1 (by linarith)
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hs0_nn hp2_nn hs0 hp2 (by linarith)
    omega
  · have hmul : (q1 - q0) * s2 + q0 * s1 = 1 := by linarith
    have hq10 : 1 ≤ q1 - q0 := by omega
    have hs2_ge : 1 ≤ s2 := by omega
    have hqs_nn : 0 ≤ q0 * s1 := mul_nonneg hq0_nn hs1_nn
    have hs2_1 : s2 = 1 := by nlinarith
    have hq10_1 : q1 - q0 = 1 := by nlinarith
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hs0_nn hp2_nn hs0 hp2 (by linarith)
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hq2_nn hs1_nn hq2 hs1 (by linarith)
    omega
  · have hmul : p0 * (q1 - q2) + p1 * q2 = 1 := by linarith
    have hp0_ge : 1 ≤ p0 := by omega
    have hq12_ge : 1 ≤ q1 - q2 := by omega
    have hpq_nn : 0 ≤ p1 * q2 := mul_nonneg hp1_nn hq2_nn
    have hp0_1 : p0 = 1 := by nlinarith
    have hq12_1 : q1 - q2 = 1 := by nlinarith
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hp1_nn hq0_nn hp1 hq0 (by linarith)
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1 hp1_nn hq0_nn hp1 hq0 (by linarith)
    omega

/-- Uniqueness of `0`-matrix: if two zero-diagonal positive off-diagonal `3 × 3` matrices `A` and
`B` have the same generator triple `zeroMatrixGen A = zeroMatrixGen B` with
`gcd(A_0, A_1, A_2) = 1`, then `A = B`. -/
theorem zeroMatrix_eq_of_zeroMatrixGen_eq {A B : Matrix (Fin 3) (Fin 3) ℕ}
    (hAd : ∀ i : Fin 3, A i i = 0) (hAp : ∀ i j : Fin 3, i ≠ j → 0 < A i j)
    (hBd : ∀ i : Fin 3, B i i = 0) (hBp : ∀ i j : Fin 3, i ≠ j → 0 < B i j)
    (hg : ((zeroMatrixGen A 0).gcd (zeroMatrixGen A 1)).gcd (zeroMatrixGen A 2) = 1)
    (heq : zeroMatrixGen A = zeroMatrixGen B) :
    A = B := by
  set a01 := A 0 1; set a02 := A 0 2; set a10 := A 1 0
  set a12 := A 1 2; set a20 := A 2 0; set a21 := A 2 1
  set b01 := B 0 1; set b02 := B 0 2; set b10 := B 1 0
  set b12 := B 1 2; set b20 := B 2 0; set b21 := B 2 1
  have hA0 : zeroMatrixGen A 0 = a01 * a02 + a01 * a12 + a02 * a21 := rfl
  have hA1 : zeroMatrixGen A 1 = a02 * a10 + a10 * a12 + a12 * a20 := rfl
  have hA2 : zeroMatrixGen A 2 = a01 * a20 + a10 * a21 + a20 * a21 := rfl
  have hg' : ((a01 * a02 + a01 * a12 + a02 * a21).gcd
      (a02 * a10 + a10 * a12 + a12 * a20)).gcd
      (a01 * a20 + a10 * a21 + a20 * a21) = 1 := hg
  have heq0 : (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) =
      (b01 * b02 + b01 * b12 + b02 * b21 : ℤ) := by
    have h := congrFun heq 0; simp only [zeroMatrixGen_zero] at h; exact_mod_cast h
  have heq1 : (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) =
      (b02 * b10 + b10 * b12 + b12 * b20 : ℤ) := by
    have h := congrFun heq 1; simp only [zeroMatrixGen_one] at h; exact_mod_cast h
  have heq2 : (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) =
      (b01 * b20 + b10 * b21 + b20 * b21 : ℤ) := by
    have h := congrFun heq 2; simp only [zeroMatrixGen_two] at h; exact_mod_cast h
  have hrelB0 : (-(b10 : ℤ) - b20) * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
      (b01 : ℤ) * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
      (b02 : ℤ) * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0 := by
    rw [heq0, heq1, heq2]; ring
  have hrelB1 : (b10 : ℤ) * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
      (-(b01 : ℤ) - b21) * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
      (b12 : ℤ) * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0 := by
    rw [heq0, heq1, heq2]; ring
  have hrelB2 : (b20 : ℤ) * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
      (b21 : ℤ) * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
      (-(b02 : ℤ) - b12) * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0 := by
    rw [heq0, heq1, heq2]; ring
  obtain ⟨p0, p1, p2, hp0_nn, hp1_nn, hp2_nn, hp_zero, hp_x, hp_y, hp_z⟩ :=
    orthogonal_decomp_rows hg' _ _ _ hrelB0
  obtain ⟨q0, q1, q2, hq0_nn, hq1_nn, hq2_nn, hq_zero, hq_x, hq_y, hq_z⟩ :=
    orthogonal_decomp_rows hg' _ _ _ hrelB1
  obtain ⟨s0, s1, s2, hs0_nn, hs1_nn, hs2_nn, hs_zero, hs_x, hs_y, hs_z⟩ :=
    orthogonal_decomp_rows hg' _ _ _ hrelB2
  have ha01 : (0 : ℤ) < a01 := by exact_mod_cast hAp 0 1 (by decide)
  have ha02 : (0 : ℤ) < a02 := by exact_mod_cast hAp 0 2 (by decide)
  have ha10 : (0 : ℤ) < a10 := by exact_mod_cast hAp 1 0 (by decide)
  have ha12 : (0 : ℤ) < a12 := by exact_mod_cast hAp 1 2 (by decide)
  have ha20 : (0 : ℤ) < a20 := by exact_mod_cast hAp 2 0 (by decide)
  have ha21 : (0 : ℤ) < a21 := by exact_mod_cast hAp 2 1 (by decide)
  have hb01 : (0 : ℤ) < b01 := by exact_mod_cast hBp 0 1 (by decide)
  have hb02 : (0 : ℤ) < b02 := by exact_mod_cast hBp 0 2 (by decide)
  have hb10 : (0 : ℤ) < b10 := by exact_mod_cast hBp 1 0 (by decide)
  have hb12 : (0 : ℤ) < b12 := by exact_mod_cast hBp 1 2 (by decide)
  have hb20 : (0 : ℤ) < b20 := by exact_mod_cast hBp 2 0 (by decide)
  have hb21 : (0 : ℤ) < b21 := by exact_mod_cast hBp 2 1 (by decide)
  have hp0_pos : 0 < p0 := by
    by_contra hle; push Not at hle
    have hp0_eq : p0 = 0 := by omega
    rw [hp0_eq] at hp_x
    have h1 : 0 ≤ p1 * (a10 : ℤ) := mul_nonneg hp1_nn ha10.le
    have h2 : 0 ≤ p2 * (a20 : ℤ) := mul_nonneg hp2_nn ha20.le
    linarith [hp_x, h1, h2, hb10, hb20]
  have hp_z12 : p1 = 0 ∨ p2 = 0 := by omega
  have hp0_gt1 : p1 < p0 := by
    rcases hp_z12 with h1 | h2
    · omega
    · rw [h2] at hp_y
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (p1 - p0) * (a01 : ℤ) := mul_nonneg (by omega) ha01.le
      have h2 : 0 ≤ p1 * (a21 : ℤ) := mul_nonneg hp1_nn ha21.le
      linarith [hp_y, h1, h2, hb01]
  have hp0_gt2 : p2 < p0 := by
    rcases hp_z12 with h1 | h2
    · rw [h1] at hp_z
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (p2 - p0) * (a02 : ℤ) := mul_nonneg (by omega) ha02.le
      have h2 : 0 ≤ p2 * (a12 : ℤ) := mul_nonneg hp2_nn ha12.le
      linarith [hp_z, h1, h2, hb02]
    · omega
  have hq1_pos : 0 < q1 := by
    by_contra hle; push Not at hle
    have hq1_eq : q1 = 0 := by omega
    rw [hq1_eq] at hq_y
    have h1 : 0 ≤ q0 * (a01 : ℤ) := mul_nonneg hq0_nn ha01.le
    have h2 : 0 ≤ q2 * (a21 : ℤ) := mul_nonneg hq2_nn ha21.le
    linarith [hq_y, h1, h2, hb01, hb21]
  have hq_z02 : q0 = 0 ∨ q2 = 0 := by omega
  have hq1_gt0 : q0 < q1 := by
    rcases hq_z02 with h0 | h2
    · omega
    · rw [h2] at hq_x
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (q0 - q1) * (a10 : ℤ) := mul_nonneg (by omega) ha10.le
      have h2 : 0 ≤ q0 * (a20 : ℤ) := mul_nonneg hq0_nn ha20.le
      linarith [hq_x, h1, h2, hb10]
  have hq1_gt2 : q2 < q1 := by
    rcases hq_z02 with h0 | h2
    · rw [h0] at hq_z
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (q2 - q1) * (a12 : ℤ) := mul_nonneg (by omega) ha12.le
      have h2 : 0 ≤ q2 * (a02 : ℤ) := mul_nonneg hq2_nn ha02.le
      linarith [hq_z, h1, h2, hb12]
    · omega
  have hs2_pos : 0 < s2 := by
    by_contra hle; push Not at hle
    have hs2_eq : s2 = 0 := by omega
    rw [hs2_eq] at hs_z
    have h1 : 0 ≤ s0 * (a02 : ℤ) := mul_nonneg hs0_nn ha02.le
    have h2 : 0 ≤ s1 * (a12 : ℤ) := mul_nonneg hs1_nn ha12.le
    linarith [hs_z, h1, h2, hb02, hb12]
  have hs_z01 : s0 = 0 ∨ s1 = 0 := by omega
  have hs2_gt0 : s0 < s2 := by
    rcases hs_z01 with h0 | h1
    · omega
    · rw [h1] at hs_x
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (s0 - s2) * (a20 : ℤ) := mul_nonneg (by omega) ha20.le
      have h2 : 0 ≤ s0 * (a10 : ℤ) := mul_nonneg hs0_nn ha10.le
      linarith [hs_x, h1, h2, hb20]
  have hs2_gt1 : s1 < s2 := by
    rcases hs_z01 with h0 | h1
    · rw [h0] at hs_y
      by_contra hle; push Not at hle
      have h1 : 0 ≤ (s1 - s2) * (a21 : ℤ) := mul_nonneg (by omega) ha21.le
      have h2 : 0 ≤ s1 * (a01 : ℤ) := mul_nonneg hs1_nn ha01.le
      linarith [hs_y, h1, h2, hb21]
    · omega
  have hsum : p0 + q0 + s0 = p1 + q1 + s1 ∧ p1 + q1 + s1 = p2 + q2 + s2 := by
    set d0 := (p0 + q0 + s0) - (p2 + q2 + s2)
    set d1 := (p1 + q1 + s1) - (p2 + q2 + s2)
    have h0 : d0 * (-(a10 : ℤ) - a20) + d1 * (a10 : ℤ) = 0 := by dsimp only [d0, d1]; linarith
    have h1 : d0 * (a01 : ℤ) + d1 * (-(a01 : ℤ) - a21) = 0 := by dsimp only [d0, d1]; linarith
    have hdet : d0 * ((a01 : ℤ) * a20 + a10 * a21 + a20 * a21) = 0 := by
      have hid : d0 * ((a01 : ℤ) * a20 + a10 * a21 + a20 * a21) =
          -(a01 + a21 : ℤ) * (d0 * (-(a10 : ℤ) - a20) + d1 * (a10 : ℤ)) -
          (a10 : ℤ) * (d0 * (a01 : ℤ) + d1 * (-(a01 : ℤ) - a21)) := by ring
      rw [h0, h1] at hid; linarith
    have hA2_pos : (0 : ℤ) < (a01 : ℤ) * a20 + a10 * a21 + a20 * a21 :=
      add_pos (add_pos (mul_pos ha01 ha20) (mul_pos ha10 ha21)) (mul_pos ha20 ha21)
    have hd0 : d0 = 0 := (mul_eq_zero.mp hdet).resolve_right hA2_pos.ne'
    have hd1 : d1 = 0 := by
      rw [hd0, zero_mul, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right ha10.ne'
    omega
  have hA0_pos : (0 : ℤ) < (a01 : ℤ) * a02 + a01 * a12 + a02 * a21 :=
    add_pos (add_pos (mul_pos ha01 ha02) (mul_pos ha01 ha12)) (mul_pos ha02 ha21)
  have hdet01 : (p0 - p2) * (q1 - q2) - (p1 - p2) * (q0 - q2) = 1 := by
    have hB : (b01 : ℤ) * b12 - (b02 : ℤ) * (-(b01 : ℤ) - b21) =
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by linarith
    have hid : (b01 : ℤ) * b12 - (b02 : ℤ) * (-(b01 : ℤ) - b21) =
        ((p0 - p2) * (q1 - q2) - (p1 - p2) * (q0 - q2)) *
          ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by
      rw [hq_y, hp_y, hp_z, hq_z]; ring
    have hmul : (((p0 - p2) * (q1 - q2) - (p1 - p2) * (q0 - q2)) - 1) *
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right hA0_pos.ne'
    omega
  have hdet12 : (q1 - q0) * (s2 - s0) - (q2 - q0) * (s1 - s0) = 1 := by
    have hB : (-(b01 : ℤ) - b21) * (-(b02 : ℤ) - b12) - (b12 : ℤ) * b21 =
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by linarith
    have hid : (-(b01 : ℤ) - b21) * (-(b02 : ℤ) - b12) - (b12 : ℤ) * b21 =
        ((q1 - q0) * (s2 - s0) - (q2 - q0) * (s1 - s0)) *
          ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by
      rw [hq_y, hs_z, hq_z, hs_y]; ring
    have hmul : (((q1 - q0) * (s2 - s0) - (q2 - q0) * (s1 - s0)) - 1) *
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right hA0_pos.ne'
    omega
  have hdet20 : (s2 - s1) * (p0 - p1) - (s0 - s1) * (p2 - p1) = 1 := by
    have hB : (b21 : ℤ) * b02 - (-(b02 : ℤ) - b12) * b01 =
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by linarith
    have hid : (b21 : ℤ) * b02 - (-(b02 : ℤ) - b12) * b01 =
        ((s2 - s1) * (p0 - p1) - (s0 - s1) * (p2 - p1)) *
          ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) := by
      rw [hs_z, hs_y, hp_y, hp_z]; ring
    have hmul : (((s2 - s1) * (p0 - p1) - (s0 - s1) * (p2 - p1)) - 1) *
        ((a01 : ℤ) * a02 + a01 * a12 + a02 * a21) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right hA0_pos.ne'
    omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    unimodular_sign_identity hp0_nn hp1_nn hp2_nn hq0_nn hq1_nn hq2_nn hs0_nn hs1_nn hs2_nn
      hp_z12 hq_z02 hs_z01 hp0_gt1 hp0_gt2 hq1_gt0 hq1_gt2 hs2_gt0 hs2_gt1
      hsum.1 hsum.2 hdet01 hdet12 hdet20
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hAd, hBd]
  · change a01 = b01; omega
  · change a02 = b02; omega
  · change a10 = b10; omega
  · simp [hAd, hBd]
  · change a12 = b12; omega
  · change a20 = b20; omega
  · change a21 = b21; omega
  · simp [hAd, hBd]

/-- Given a positive off-diagonal `3 × 3` matrix `A` with `gcd(A_0, A_1, A_2) = 1` and
`A_0 < A_1 < A_2`, the triple `{A_0, A_1, A_2}` is the minimal generating set of
`S = ⟨A_0, A_1, A_2⟩` (which is therefore a numerical semigroup of embedding dimension `3`). -/
theorem minimalGenerators_closure_zeroMatrixGen {A : Matrix (Fin 3) (Fin 3) ℕ}
    (hAp : ∀ i j : Fin 3, i ≠ j → 0 < A i j)
    (hg : ((zeroMatrixGen A 0).gcd (zeroMatrixGen A 1)).gcd (zeroMatrixGen A 2) = 1)
    (hord01 : zeroMatrixGen A 0 < zeroMatrixGen A 1)
    (hord12 : zeroMatrixGen A 1 < zeroMatrixGen A 2) :
    let S := AddSubmonoid.closure
      ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.minimalGenerators =
      {zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} ∧ S.embeddingDimension = 3 := by
  intro S
  set a01 := A 0 1; set a02 := A 0 2; set a10 := A 1 0
  set a12 := A 1 2; set a20 := A 2 0; set a21 := A 2 1
  set g0 := zeroMatrixGen A 0
  set g1 := zeroMatrixGen A 1
  set g2 := zeroMatrixGen A 2
  have ha01 : (0 : ℤ) < a01 := by exact_mod_cast hAp 0 1 (by decide)
  have ha02 : (0 : ℤ) < a02 := by exact_mod_cast hAp 0 2 (by decide)
  have ha10 : (0 : ℤ) < a10 := by exact_mod_cast hAp 1 0 (by decide)
  have ha12 : (0 : ℤ) < a12 := by exact_mod_cast hAp 1 2 (by decide)
  have ha20 : (0 : ℤ) < a20 := by exact_mod_cast hAp 2 0 (by decide)
  have ha21 : (0 : ℤ) < a21 := by exact_mod_cast hAp 2 1 (by decide)
  have hg' : ((a01 * a02 + a01 * a12 + a02 * a21).gcd
      (a02 * a10 + a10 * a12 + a12 * a20)).gcd
      (a01 * a20 + a10 * a21 + a20 * a21) = 1 := hg
  have hS : S.IsNumericalSemigroup := by
    rw [isNumericalSemigroup_iff_setGcd]
    change Nat.setGcd (AddSubmonoid.closure ({g0, g1, g2} : Set ℕ) : Set ℕ) = 1
    rw [Nat.setGcd_closure]
    have hset : Nat.setGcd ({g0, g1, g2} : Set ℕ) = (g0.gcd g1).gcd g2 := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.setGcd_dvd_of_mem (by simp))
          (Nat.setGcd_dvd_of_mem (by simp))) (Nat.setGcd_dvd_of_mem (by simp))
      · refine Nat.dvd_setGcd_iff.mpr ?_
        rintro x (rfl | rfl | rfl)
        · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
        · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
    rw [hset, hg]
  have hno_gen : ∀ (x y : ℕ), x * g0 + y * g1 ≠ g2 := by
    intro x y hxy
    have horth : (x : ℤ) * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
        (y : ℤ) * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
        (-1 : ℤ) * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0 := by
      have h : (x : ℤ) * g0 + (y : ℤ) * g1 = (g2 : ℤ) := by exact_mod_cast hxy
      simp only [g0, g1, g2, zeroMatrixGen_zero, zeroMatrixGen_one, zeroMatrixGen_two,
        Nat.cast_add, Nat.cast_mul] at h
      linarith
    obtain ⟨l0, l1, l2, hl0, hl1, hl2, hzero, hx, hy, hz⟩ :=
      orthogonal_decomp_rows hg' x y (-1) horth
    have hl2_pos : 0 < l2 := by
      by_contra hle; push Not at hle
      have hl2_eq : l2 = 0 := by omega
      rw [hl2_eq] at hz
      have h1 : 0 ≤ l0 * (a02 : ℤ) := mul_nonneg hl0 ha02.le
      have h2 : 0 ≤ l1 * (a12 : ℤ) := mul_nonneg hl1 ha12.le
      linarith [hz, h1, h2]
    rcases hzero with rfl | rfl | rfl
    · have hl1_lt : l1 < l2 := by
        by_contra hle; push Not at hle
        have h4 : (l2 - l1) * (a21 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) ha21.le
        have h5 : 0 < l1 * (a01 : ℤ) := mul_pos (by omega) ha01
        linarith [hy, h4, h5]
      have h1 : (a12 : ℤ) ≤ (l2 - l1) * (a12 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l2 - l1 by omega) ha12.le
      have h2 : (a02 : ℤ) ≤ l2 * (a02 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l2 by omega) ha02.le
      linarith [hz, h1, h2, ha02, ha12]
    · have hl0_lt : l0 < l2 := by
        by_contra hle; push Not at hle
        have h4 : (l2 - l0) * (a20 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) ha20.le
        have h5 : 0 < l0 * (a10 : ℤ) := mul_pos (by omega) ha10
        linarith [hx, h4, h5]
      have h1 : (a02 : ℤ) ≤ (l2 - l0) * (a02 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l2 - l0 by omega) ha02.le
      have h2 : (a12 : ℤ) ≤ l2 * (a12 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l2 by omega) ha12.le
      linarith [hz, h1, h2, ha02, ha12]
    · omega
  have hno_div : ¬ (g0 ∣ g1) := by
    rintro ⟨k, hk⟩
    have horth : (k : ℤ) * (a01 * a02 + a01 * a12 + a02 * a21 : ℤ) +
        (-1 : ℤ) * (a02 * a10 + a10 * a12 + a12 * a20 : ℤ) +
        (0 : ℤ) * (a01 * a20 + a10 * a21 + a20 * a21 : ℤ) = 0 := by
      have h : (g1 : ℤ) = (g0 : ℤ) * k := by exact_mod_cast hk
      simp only [g0, g1, zeroMatrixGen_zero, zeroMatrixGen_one, Nat.cast_add, Nat.cast_mul] at h
      linarith
    obtain ⟨l0, l1, l2, hl0, hl1, hl2, hzero, hx, hy, hz⟩ :=
      orthogonal_decomp_rows hg' k (-1) 0 horth
    have hl1_pos : 0 < l1 := by
      by_contra hle; push Not at hle
      have hl1_eq : l1 = 0 := by omega
      rw [hl1_eq] at hy
      have h1 : 0 ≤ l0 * (a01 : ℤ) := mul_nonneg hl0 ha01.le
      have h2 : 0 ≤ l2 * (a21 : ℤ) := mul_nonneg hl2 ha21.le
      linarith [hy, h1, h2]
    rcases hzero with rfl | rfl | rfl
    · have hl2_lt : l2 < l1 := by
        by_contra hle; push Not at hle
        have h1 : 0 ≤ (l2 - l1) * (a12 : ℤ) := mul_nonneg (by omega) ha12.le
        have h2 : 0 < l2 * (a02 : ℤ) := mul_pos (by omega) ha02
        linarith [hz, h1, h2]
      have h1 : (a21 : ℤ) ≤ (l1 - l2) * (a21 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l1 - l2 by omega) ha21.le
      have h2 : (a01 : ℤ) ≤ l1 * (a01 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l1 by omega) ha01.le
      linarith [hy, h1, h2, ha01, ha21]
    · omega
    · have hl0_lt : l0 < l1 := by
        by_contra hle; push Not at hle
        have h4 : (l1 - l0) * (a10 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) ha10.le
        have h5 : 0 < l0 * (a20 : ℤ) := mul_pos (by omega) ha20
        linarith [hx, h4, h5]
      have h1 : (a01 : ℤ) ≤ (l1 - l0) * (a01 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l1 - l0 by omega) ha01.le
      have h2 : (a21 : ℤ) ≤ l1 * (a21 : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ l1 by omega) ha21.le
      linarith [hy, h1, h2, ha01, ha21]
  have hg0_pos : 0 < g0 := by
    have h1 : 0 < a01 * a02 := Nat.mul_pos (hAp 0 1 (by decide)) (hAp 0 2 (by decide))
    change 0 < a01 * a02 + a01 * a12 + a02 * a21
    omega
  have hmem_S : ∀ t ∈ S, ∃ x y z : ℕ, x * g0 + y * g1 + z * g2 = t := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by ring⟩
      · exact ⟨0, 1, 0, by ring⟩
      · exact ⟨0, 0, 1, by ring⟩
    | zero => exact ⟨0, 0, 0, by ring⟩
    | add u v _ _ hu hv =>
      obtain ⟨x1, y1, z1, rfl⟩ := hu
      obtain ⟨x2, y2, z2, rfl⟩ := hv
      exact ⟨x1 + x2, y1 + y2, z1 + z2, by ring⟩
  have hmin : S.minimalGenerators = {g0, g1, g2} := by
    apply Set.Subset.antisymm
    · exact minimalGenerators_subset_of_closure_eq rfl
    · intro g hg_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg_mem
      rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
      rcases hg_mem with rfl | rfl | rfl
      · refine ⟨subset_closure (by simp [g0]), hg0_pos, fun u hu v hv hu_pos hv_pos heq ↦ ?_⟩
        obtain ⟨x1, y1, z1, rfl⟩ := hmem_S u hu
        obtain ⟨x2, y2, z2, rfl⟩ := hmem_S v hv
        have hge1 : g0 ≤ x1 * g0 + y1 * g1 + z1 * g2 := by
          rcases Nat.eq_zero_or_pos x1 with hx1 | hx1
          · rcases Nat.eq_zero_or_pos y1 with hy1 | hy1
            · rcases Nat.eq_zero_or_pos z1 with hz1 | hz1
              · simp [hx1, hy1, hz1] at hu_pos
              · have := Nat.le_mul_of_pos_left g2 hz1; omega
            · have := Nat.le_mul_of_pos_left g1 hy1; omega
          · have := Nat.le_mul_of_pos_left g0 hx1; omega
        have hge2 : g0 ≤ x2 * g0 + y2 * g1 + z2 * g2 := by
          rcases Nat.eq_zero_or_pos x2 with hx2 | hx2
          · rcases Nat.eq_zero_or_pos y2 with hy2 | hy2
            · rcases Nat.eq_zero_or_pos z2 with hz2 | hz2
              · simp [hx2, hy2, hz2] at hv_pos
              · have := Nat.le_mul_of_pos_left g2 hz2; omega
            · have := Nat.le_mul_of_pos_left g1 hy2; omega
          · have := Nat.le_mul_of_pos_left g0 hx2; omega
        omega
      · refine ⟨subset_closure (by simp [g1]), by omega, fun u hu v hv hu_pos hv_pos heq ↦ ?_⟩
        obtain ⟨x1, y1, z1, rfl⟩ := hmem_S u hu
        obtain ⟨x2, y2, z2, rfl⟩ := hmem_S v hv
        have hge1 : g0 ≤ x1 * g0 + y1 * g1 + z1 * g2 := by
          rcases Nat.eq_zero_or_pos x1 with hx1 | hx1
          · rcases Nat.eq_zero_or_pos y1 with hy1 | hy1
            · rcases Nat.eq_zero_or_pos z1 with hz1 | hz1
              · simp [hx1, hy1, hz1] at hu_pos
              · have := Nat.le_mul_of_pos_left g2 hz1; omega
            · have := Nat.le_mul_of_pos_left g1 hy1; omega
          · have := Nat.le_mul_of_pos_left g0 hx1; omega
        have hge2 : g0 ≤ x2 * g0 + y2 * g1 + z2 * g2 := by
          rcases Nat.eq_zero_or_pos x2 with hx2 | hx2
          · rcases Nat.eq_zero_or_pos y2 with hy2 | hy2
            · rcases Nat.eq_zero_or_pos z2 with hz2 | hz2
              · simp [hx2, hy2, hz2] at hv_pos
              · have := Nat.le_mul_of_pos_left g2 hz2; omega
            · have := Nat.le_mul_of_pos_left g1 hy2; omega
          · have := Nat.le_mul_of_pos_left g0 hx2; omega
        have hz1 : z1 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g2 (Nat.pos_of_ne_zero h); omega
        have hz2 : z2 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g2 (Nat.pos_of_ne_zero h); omega
        have hy1 : y1 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g1 (Nat.pos_of_ne_zero h); omega
        have hy2 : y2 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g1 (Nat.pos_of_ne_zero h); omega
        subst hz1 hz2 hy1 hy2
        exact hno_div ⟨x1 + x2, by ring_nf at heq ⊢; omega⟩
      · refine ⟨subset_closure (by simp [g2]), by omega, fun u hu v hv hu_pos hv_pos heq ↦ ?_⟩
        obtain ⟨x1, y1, z1, rfl⟩ := hmem_S u hu
        obtain ⟨x2, y2, z2, rfl⟩ := hmem_S v hv
        have hz1 : z1 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g2 (Nat.pos_of_ne_zero h); omega
        have hz2 : z2 = 0 := by
          by_contra h; have := Nat.le_mul_of_pos_left g2 (Nat.pos_of_ne_zero h); omega
        subst hz1 hz2
        exact hno_gen (x1 + x2) (y1 + y2) (by ring_nf at heq ⊢; omega)
  have hcard : S.embeddingDimension = 3 := by
    rw [embeddingDimension_def, hmin, Set.ncard_insert_of_notMem (by simp; omega),
      Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_singleton]
  exact ⟨hS, hmin, hcard⟩

/-- Auxiliary helper: when `S.minimalGenerators = {a, b, c}` with `a < b < c`, the ordered
minimal generators `S.orderedMinGen 0, 1, 2` are precisely `a, b, c`. -/
theorem minGen_eq_of_minimalGenerators_eq_three {S : AddSubmonoid ℕ} {a b c : ℕ}
    (hmin : S.minimalGenerators = {a, b, c}) (hab : a < b) (hbc : b < c) :
    ∃ h3 : S.embeddingDimension = 3,
      S.orderedMinGen ⟨0, by omega⟩ = a ∧
      S.orderedMinGen ⟨1, by omega⟩ = b ∧
      S.orderedMinGen ⟨2, by omega⟩ = c := by
  have h3 : S.embeddingDimension = 3 := by
    rw [embeddingDimension_def, hmin, Set.ncard_insert_of_notMem (by simp; omega),
      Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_singleton]
  refine ⟨h3, ?_⟩
  have h01 : S.orderedMinGen ⟨0, by omega⟩ < S.orderedMinGen ⟨1, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : S.orderedMinGen ⟨1, by omega⟩ < S.orderedMinGen ⟨2, by omega⟩ :=
    S.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hm0 : S.orderedMinGen ⟨0, by omega⟩ ∈ ({a, b, c} : Set ℕ) :=
    hmin ▸ S.orderedMinGen_mem_minimalGenerators ⟨0, by omega⟩
  have hm1 : S.orderedMinGen ⟨1, by omega⟩ ∈ ({a, b, c} : Set ℕ) :=
    hmin ▸ S.orderedMinGen_mem_minimalGenerators ⟨1, by omega⟩
  have hm2 : S.orderedMinGen ⟨2, by omega⟩ ∈ ({a, b, c} : Set ℕ) :=
    hmin ▸ S.orderedMinGen_mem_minimalGenerators ⟨2, by omega⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hm1 hm2
  omega

end ZeroMatrixUniqueness

/-! ### Theorem 2.6 (`Thm:CoprimeBijection`), Theorem 2.10 (`Thm:Bijection`), and `⟨6, 7, 10⟩` -/

section ZeroMatrixBijections

private lemma fin3_cases_b {n : ℕ} (h3 : n = 3) (i : Fin n) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  have hi : i.1 < 3 := h3 ▸ i.2
  by_cases h0 : i.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.1 = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (show i.1 = 2 by omega)))

/-- Predicate for a pairwise-coprime `0`-matrix with zero diagonal, positive off-diagonal
entries, ascending generator triple `A_0 < A_1 < A_2`, and pairwise coprime `A_i`. -/
def IsCoprimeZeroMatrix (A : Matrix (Fin 3) (Fin 3) ℕ) : Prop :=
  (∀ i : Fin 3, A i i = 0) ∧
  (∀ i j : Fin 3, i ≠ j → 0 < A i j) ∧
  zeroMatrixGen A 0 < zeroMatrixGen A 1 ∧
  zeroMatrixGen A 1 < zeroMatrixGen A 2 ∧
  ∀ i j : Fin 3, i ≠ j → (zeroMatrixGen A i).Coprime (zeroMatrixGen A j)

/-- Predicate for a numerical semigroup of embedding dimension three with pairwise coprime
minimal generators. -/
def IsCoprimeEdimThree (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧
  ∀ i j : Fin S.embeddingDimension, i ≠ j → (S.orderedMinGen i).Coprime (S.orderedMinGen j)

/-- The assignments `S ↦ R(S)` and `A ↦ ⟨A_0, A_1, A_2⟩` form a bijection between pairwise-coprime
embedding-dimension-three numerical semigroups and pairwise-coprime `0`-matrices. -/
noncomputable def coprimeBijection :
    {S : AddSubmonoid ℕ // IsCoprimeEdimThree S} ≃
      {A : Matrix (Fin 3) (Fin 3) ℕ // IsCoprimeZeroMatrix A} where
  toFun S := ⟨bettiRelMatrix3 S.1 S.2.2.1, by
    obtain ⟨hS, h3, hcop⟩ := S.2
    have hB := card_bettiElements_eq_three_of_pairwise_coprime hS h3 hcop
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    refine ⟨fun i ↦ by simp [bettiRelMatrix3_apply], fun i j hij ↦ ?_, ?_, ?_, ?_⟩
    · simp only [bettiRelMatrix3_apply]
      exact minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB
        (fun h ↦ hij ((finCongr h3.symm).injective h))
    · rw [← hrec.1, ← hrec.2.1]
      exact S.1.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    · rw [← hrec.2.1, ← hrec.2.2]
      exact S.1.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    · intro i j hij
      rcases fin3_cases_b (rfl : (3 : ℕ) = 3) i with rfl | rfl | rfl <;>
        rcases fin3_cases_b (rfl : (3 : ℕ) = 3) j with rfl | rfl | rfl
      · exact (hij rfl).elim
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1)
        rw [← hrec.1, ← hrec.2.1]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2)
        rw [← hrec.1, ← hrec.2.2]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0)
        rw [← hrec.2.1, ← hrec.1]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · exact (hij rfl).elim
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2)
        rw [← hrec.2.1, ← hrec.2.2]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0)
        rw [← hrec.2.2, ← hrec.1]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · change (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2).Coprime
          (zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1)
        rw [← hrec.2.2, ← hrec.2.1]
        exact hcop _ _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
      · exact (hij rfl).elim⟩
  invFun A := ⟨AddSubmonoid.closure
      ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1, zeroMatrixGen A.1 2} : Set ℕ), by
    obtain ⟨_, hAp, h01, h12, hcop⟩ := A.2
    have hg : ((zeroMatrixGen A.1 0).gcd (zeroMatrixGen A.1 1)).gcd (zeroMatrixGen A.1 2) = 1 := by
      rw [(hcop 0 1 (by decide)).gcd_eq_one, Nat.gcd_one_left]
    obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_zeroMatrixGen hAp hg h01 h12
    obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin h01 h12
    refine ⟨hS, h3, fun i j hij ↦ ?_⟩
    rcases fin3_cases_b h3 i with rfl | rfl | rfl <;>
      rcases fin3_cases_b h3 j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · rw [hm0, hm1]; exact hcop 0 1 (by decide)
    · rw [hm0, hm2]; exact hcop 0 2 (by decide)
    · rw [hm1, hm0]; exact hcop 1 0 (by decide)
    · exact (hij rfl).elim
    · rw [hm1, hm2]; exact hcop 1 2 (by decide)
    · rw [hm2, hm0]; exact hcop 2 0 (by decide)
    · rw [hm2, hm1]; exact hcop 2 1 (by decide)
    · exact (hij rfl).elim⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    obtain ⟨hS, h3, hcop⟩ := S.2
    have hB := card_bettiElements_eq_three_of_pairwise_coprime hS h3 hcop
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    have hset : ({zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2} : Set ℕ) = Set.range S.1.orderedMinGen := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, ← hrec.1, ← hrec.2.1,
        ← hrec.2.2]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
      · rintro ⟨l, rfl⟩
        rcases fin3_cases_b h3 l with rfl | rfl | rfl <;> simp
    change x ∈ AddSubmonoid.closure _ ↔ x ∈ S.1
    rw [hset, S.1.closure_range_orderedMinGen]
  right_inv A := by
    apply Subtype.ext
    obtain ⟨hAd, hAp, h01, h12, hcop⟩ := A.2
    set S := AddSubmonoid.closure
      ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1, zeroMatrixGen A.1 2} : Set ℕ)
    have hg : ((zeroMatrixGen A.1 0).gcd (zeroMatrixGen A.1 1)).gcd (zeroMatrixGen A.1 2) = 1 := by
      rw [(hcop 0 1 (by decide)).gcd_eq_one, Nat.gcd_one_left]
    obtain ⟨hS, hmin, h3⟩ := minimalGenerators_closure_zeroMatrixGen hAp hg h01 h12
    obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin h01 h12
    have hcopS : ∀ i j : Fin S.embeddingDimension,
        i ≠ j → (S.orderedMinGen i).Coprime (S.orderedMinGen j) := by
      intro i j hij
      rcases fin3_cases_b h3 i with rfl | rfl | rfl <;>
        rcases fin3_cases_b h3 j with rfl | rfl | rfl
      · exact (hij rfl).elim
      · rw [hm0, hm1]; exact hcop 0 1 (by decide)
      · rw [hm0, hm2]; exact hcop 0 2 (by decide)
      · rw [hm1, hm0]; exact hcop 1 0 (by decide)
      · exact (hij rfl).elim
      · rw [hm1, hm2]; exact hcop 1 2 (by decide)
      · rw [hm2, hm0]; exact hcop 2 0 (by decide)
      · rw [hm2, hm1]; exact hcop 2 1 (by decide)
      · exact (hij rfl).elim
    have hB := card_bettiElements_eq_three_of_pairwise_coprime hS h3 hcopS
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    have hgen_eq : zeroMatrixGen (bettiRelMatrix3 S h3) = zeroMatrixGen A.1 := by
      funext i; fin_cases i
      · exact hrec.1.symm.trans hm0
      · exact hrec.2.1.symm.trans hm1
      · exact hrec.2.2.symm.trans hm2
    exact zeroMatrix_eq_of_zeroMatrixGen_eq
      (fun i ↦ by simp [bettiRelMatrix3_apply])
      (fun i j hij ↦ by
        simp only [bettiRelMatrix3_apply]
        exact minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB
          (fun h ↦ hij ((finCongr h3.symm).injective h)))
      hAd hAp (by rw [hgen_eq]; exact hg) hgen_eq

/-- Predicate for an ordered `0`-matrix with zero diagonal, positive off-diagonal entries,
ascending generator triple `A_0 < A_1 < A_2`, and generated numerical semigroup of embedding
dimension three with three Betti elements (see `README.md#formalization-notes` Item 2). -/
def IsZeroMatrix (A : Matrix (Fin 3) (Fin 3) ℕ) : Prop :=
  (∀ i : Fin 3, A i i = 0) ∧
  (∀ i j : Fin 3, i ≠ j → 0 < A i j) ∧
  zeroMatrixGen A 0 < zeroMatrixGen A 1 ∧
  zeroMatrixGen A 1 < zeroMatrixGen A 2 ∧
  let S := AddSubmonoid.closure
    ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ)
  S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧ S.factBettiElements.ncard = 3

/-- Predicate for a numerical semigroup of embedding dimension three with three Betti elements. -/
def IsThreeBettiEdimThree (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧ S.factBettiElements.ncard = 3

/-- The assignments `S ↦ R(S)` and `A ↦ ⟨A_0, A_1, A_2⟩` form a bijection between numerical
semigroups of embedding dimension `3` with `3` Betti elements and ordered `0`-matrices
(`A_0 < A_1 < A_2`). -/
noncomputable def bijection :
    {S : AddSubmonoid ℕ // IsThreeBettiEdimThree S} ≃
      {A : Matrix (Fin 3) (Fin 3) ℕ // IsZeroMatrix A} where
  toFun S := ⟨bettiRelMatrix3 S.1 S.2.2.1, by
    obtain ⟨hS, h3, hB⟩ := S.2
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    have hset : ({zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2} : Set ℕ) = Set.range S.1.orderedMinGen := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, ← hrec.1, ← hrec.2.1,
        ← hrec.2.2]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
      · rintro ⟨l, rfl⟩
        rcases fin3_cases_b h3 l with rfl | rfl | rfl <;> simp
    have hclos : AddSubmonoid.closure ({zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2} : Set ℕ) = S.1 := by
      rw [hset, S.1.closure_range_orderedMinGen]
    refine ⟨fun i ↦ by simp [bettiRelMatrix3_apply], fun i j hij ↦ ?_, ?_, ?_, ?_⟩
    · simp only [bettiRelMatrix3_apply]
      exact minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB
        (fun h ↦ hij ((finCongr h3.symm).injective h))
    · rw [← hrec.1, ← hrec.2.1]
      exact S.1.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    · rw [← hrec.2.1, ← hrec.2.2]
      exact S.1.orderedMinGen_strictMono (Fin.mk_lt_mk.mpr (by omega))
    · dsimp only; rw [hclos]; exact ⟨hS, h3, hB⟩⟩
  invFun A := ⟨AddSubmonoid.closure
      ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1, zeroMatrixGen A.1 2} : Set ℕ),
    A.2.2.2.2.2⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    obtain ⟨hS, h3, hB⟩ := S.2
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    have hset : ({zeroMatrixGen (bettiRelMatrix3 S.1 h3) 0,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 1,
        zeroMatrixGen (bettiRelMatrix3 S.1 h3) 2} : Set ℕ) = Set.range S.1.orderedMinGen := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, ← hrec.1, ← hrec.2.1,
        ← hrec.2.2]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
      · rintro ⟨l, rfl⟩
        rcases fin3_cases_b h3 l with rfl | rfl | rfl <;> simp
    change x ∈ AddSubmonoid.closure _ ↔ x ∈ S.1
    rw [hset, S.1.closure_range_orderedMinGen]
  right_inv A := by
    apply Subtype.ext
    obtain ⟨hAd, hAp, h01, h12, hS, h3, hB⟩ := A.2
    set S := AddSubmonoid.closure
      ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1, zeroMatrixGen A.1 2} : Set ℕ)
    have hg : ((zeroMatrixGen A.1 0).gcd (zeroMatrixGen A.1 1)).gcd (zeroMatrixGen A.1 2) = 1 := by
      have hset := (isNumericalSemigroup_iff_setGcd S).mp hS
      change Nat.setGcd (AddSubmonoid.closure
        ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1, zeroMatrixGen A.1 2} : Set ℕ) : Set ℕ) = 1
        at hset
      rw [Nat.setGcd_closure] at hset
      have hgcd_eq : Nat.setGcd ({zeroMatrixGen A.1 0, zeroMatrixGen A.1 1,
          zeroMatrixGen A.1 2} : Set ℕ) =
          ((zeroMatrixGen A.1 0).gcd (zeroMatrixGen A.1 1)).gcd (zeroMatrixGen A.1 2) := by
        apply Nat.dvd_antisymm
        · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.setGcd_dvd_of_mem (by simp))
            (Nat.setGcd_dvd_of_mem (by simp))) (Nat.setGcd_dvd_of_mem (by simp))
        · refine Nat.dvd_setGcd_iff.mpr ?_
          rintro x (rfl | rfl | rfl)
          · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
          · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
          · exact Nat.gcd_dvd_right _ _
      rw [← hgcd_eq, hset]
    obtain ⟨_, hmin, _⟩ := minimalGenerators_closure_zeroMatrixGen hAp hg h01 h12
    obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin h01 h12
    have hrec := recoverGeneratorsFromBetti3 hS h3 hB
    have hgen_eq : zeroMatrixGen (bettiRelMatrix3 S h3) = zeroMatrixGen A.1 := by
      funext i; fin_cases i
      · exact hrec.1.symm.trans hm0
      · exact hrec.2.1.symm.trans hm1
      · exact hrec.2.2.symm.trans hm2
    exact zeroMatrix_eq_of_zeroMatrixGen_eq
      (fun i ↦ by simp [bettiRelMatrix3_apply])
      (fun i j hij ↦ by
        simp only [bettiRelMatrix3_apply]
        exact minRelCoeff_pos_of_card_bettiElements_eq_three h3 hB
          (fun h ↦ hij ((finCongr h3.symm).injective h)))
      hAd hAp (by rw [hgen_eq]; exact hg) hgen_eq

/-- The `0`-matrix associated with a numerical semigroup `S` of embedding dimension `3` and
`3` Betti elements. -/
noncomputable def associatedZeroMatrix {S : AddSubmonoid ℕ} (hS : IsThreeBettiEdimThree S) :
    Matrix (Fin 3) (Fin 3) ℕ :=
  (bijection ⟨S, hS⟩).1

/-- Definitional equation `associatedZeroMatrix hS = (bijection ⟨S, hS⟩).1`. -/
theorem associatedZeroMatrix_def {S : AddSubmonoid ℕ} (hS : IsThreeBettiEdimThree S) :
    associatedZeroMatrix hS = (bijection ⟨S, hS⟩).1 := rfl

/-- Entry equality `associatedZeroMatrix hS i j = S.minRelCoeff i j`. -/
@[simp]
theorem associatedZeroMatrix_apply {S : AddSubmonoid ℕ} (hS : IsThreeBettiEdimThree S)
    (i j : Fin 3) :
    associatedZeroMatrix hS i j =
      S.minRelCoeff (finCongr hS.2.1.symm i) (finCongr hS.2.1.symm j) := by
  simp only [associatedZeroMatrix, bijection, Equiv.coe_fn_mk, bettiRelMatrix3_apply]

/-- Construct a `3 × 3` zero-diagonal matrix from its six off-diagonal natural entries
`(a_{01}, a_{02}, a_{10}, a_{12}, a_{20}, a_{21})`. -/
def mkZeroMatrix3 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => a₀₁
    | 0, 2 => a₀₂
    | 1, 0 => a₁₀
    | 1, 2 => a₁₂
    | 2, 0 => a₂₀
    | 2, 1 => a₂₁
    | _, _ => 0

@[simp]
theorem mkZeroMatrix3_apply_01 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 0 1 = a₀₁ := rfl

@[simp]
theorem mkZeroMatrix3_apply_02 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 0 2 = a₀₂ := rfl

@[simp]
theorem mkZeroMatrix3_apply_10 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 1 0 = a₁₀ := rfl

@[simp]
theorem mkZeroMatrix3_apply_12 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 1 2 = a₁₂ := rfl

@[simp]
theorem mkZeroMatrix3_apply_20 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 2 0 = a₂₀ := rfl

@[simp]
theorem mkZeroMatrix3_apply_21 (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ 2 1 = a₂₁ := rfl

@[simp]
theorem mkZeroMatrix3_diag (a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ : ℕ) (i : Fin 3) :
    mkZeroMatrix3 a₀₁ a₀₂ a₁₀ a₁₂ a₂₀ a₂₁ i i = 0 := by
  fin_cases i <;> rfl

/-- The converse of "pairwise coprime `→ |Betti(S)| = 3`" is false in general, witnessed by
`S = ⟨6, 7, 10⟩` (which has `|Betti(S)| = 3` and `gcd(6, 10) = 2 ≠ 1`). -/
theorem six_seven_ten_three_betti_not_pairwise_coprime :
    let S := AddSubmonoid.closure ({6, 7, 10} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.embeddingDimension = 3 ∧ S.factBettiElements.ncard = 3 ∧
      ¬ (∀ i j : Fin S.embeddingDimension, i ≠ j →
        (S.orderedMinGen i).Coprime (S.orderedMinGen j)) := by
  intro S
  let A : Matrix (Fin 3) (Fin 3) ℕ := mkZeroMatrix3 2 1 3 1 1 2
  have hA0 : zeroMatrixGen A 0 = 6 := by decide
  have hA1 : zeroMatrixGen A 1 = 7 := by decide
  have hA2 : zeroMatrixGen A 2 = 10 := by decide
  have hAp : ∀ i j : Fin 3, i ≠ j → 0 < A i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> decide
  have hg : ((zeroMatrixGen A 0).gcd (zeroMatrixGen A 1)).gcd (zeroMatrixGen A 2) = 1 := by decide
  have h01 : zeroMatrixGen A 0 < zeroMatrixGen A 1 := by omega
  have h12 : zeroMatrixGen A 1 < zeroMatrixGen A 2 := by omega
  have hS_eq : S = AddSubmonoid.closure
      ({zeroMatrixGen A 0, zeroMatrixGen A 1, zeroMatrixGen A 2} : Set ℕ) := by
    rw [hA0, hA1, hA2]
  obtain ⟨hS, hmin, h3⟩ := hS_eq ▸ minimalGenerators_closure_zeroMatrixGen hAp hg h01 h12
  rw [hA0, hA1, hA2] at hmin
  obtain ⟨_, hm0, hm1, hm2⟩ := minGen_eq_of_minimalGenerators_eq_three hmin (by omega) (by omega)
  have hB : S.factBettiElements.ncard = 3 := by
    have hle3 : S.factBettiElements.ncard ≤ 3 := by
      rw [factBettiElements_eq_of_embeddingDimension_eq_three h3]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    by_contra hne3
    have hle2 : S.factBettiElements.ncard ≤ 2 := by omega
    obtain ⟨a, b, c, m₁, m₂, hm1', hm12', hcop_m, ha2, hbc2, hcop_a, hgens⟩ :=
      (card_factBettiElements_le_two_iff hS h3).mp hle2
    rw [hmin] at hgens
    have hmem1 : a * m₁ ∈ ({6, 7, 10} : Set ℕ) := hgens.symm ▸ by simp
    have hmem2 : a * m₂ ∈ ({6, 7, 10} : Set ℕ) := hgens.symm ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
    have hmul_lt : a * m₁ < a * m₂ := Nat.mul_lt_mul_of_pos_left hm12' (by omega)
    have ha_eq : a = 2 ∧ m₁ = 3 ∧ m₂ = 5 := by
      rcases hmem1 with h1 | h1 | h1 <;> rcases hmem2 with h2 | h2 | h2 <;> (try omega)
      · have hdiv : a ∣ 7 - 6 := by
          have : a * (m₂ - m₁) = 7 - 6 := by rw [Nat.mul_sub, h2, h1]
          exact ⟨m₂ - m₁, this.symm⟩
        have := Nat.dvd_one.mp hdiv; omega
      · have hdiv : a ∣ 10 - 6 := by
          have : a * (m₂ - m₁) = 10 - 6 := by rw [Nat.mul_sub, h2, h1]
          exact ⟨m₂ - m₁, this.symm⟩
        have hle4 : a ≤ 4 := Nat.le_of_dvd (by omega) hdiv
        have ha2' : a = 2 := by interval_cases a <;> omega
        subst ha2'; omega
      · have hdiv : a ∣ 10 - 7 := by
          have : a * (m₂ - m₁) = 10 - 7 := by rw [Nat.mul_sub, h2, h1]
          exact ⟨m₂ - m₁, this.symm⟩
        have hle3 : a ≤ 3 := Nat.le_of_dvd (by omega) hdiv
        interval_cases a <;> omega
    obtain ⟨rfl, rfl, rfl⟩ := ha_eq
    have hnk7 : b * 3 + c * 5 = 7 := by
      have h7 : (7 : ℕ) ∈ ({2 * 3, 2 * 5, b * 3 + c * 5} : Set ℕ) := by rw [← hgens]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h7
      omega
    omega
  refine ⟨hS, h3, hB, fun hcop ↦ ?_⟩
  have h02 : (⟨0, by omega⟩ : Fin S.embeddingDimension) ≠ ⟨2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hc := hcop ⟨0, by omega⟩ ⟨2, by omega⟩ h02
  rw [hm0, hm2] at hc
  exact absurd hc (by decide)

end ZeroMatrixBijections

end Papers.arxiv_2209_12113
