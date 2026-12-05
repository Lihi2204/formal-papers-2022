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

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Zsqrtd.SignedPell
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Pell-Type Norm Congruences and Nonexistence of Norm $\pm 2$ Elements in $\mathbb{Z}[\sqrt{d}]$

This module formalizes Section 3 and the norm-$\pm 2$ obstruction in Section 5
(`\label{lem5.1}`, together with the five concrete discriminants in Table 1) of Chakraborty,
Gupta, and Hoque, *On a conjecture of Franušić and Jadrijević: Counter-examples*
(`arXiv:2211.05010`), under standard Lean axioms.

Let $d \equiv 2 \pmod{4}$ be a squarefree integer for which both Pell-type equations
$x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ admit integer solutions. Working directly over the
quadratic ring $\mathbb{Z}[\sqrt{d}]$ (`Zsqrtd d`), we show that solvability of $x^2 - d y^2 = -1$
automatically forces $d \ge 2$ and nonsquareness of $d$, establish the exact residue condition
$d \equiv 10 \pmod{48}$, characterize and prove infinitude of all elements in $\mathbb{Z}[\sqrt{d}]$
of norms $1$, $-1$, $6$, and $-6$ (together with the oriented residue-class refinements consumed by
the five Diophantine quadruple constructions), deduce that $\mathbb{Z}[\sqrt{d}]$ contains no
element of norm $\pm 2$, and verify all hypotheses on the five explicit values
$d \in \{10, 58, 106, 202, 298\}$.

## Main declarations

- `Papers.arxiv_2211_05010.exists_norm_eq_iff`,
  `Papers.arxiv_2211_05010.two_le_of_exists_pell_neg_one`,
  `Papers.arxiv_2211_05010.not_isSquare_of_mod_four_eq_two`:
  equivalence between norm equations in $\mathbb{Z}[\sqrt{d}]$ and integer solutions to
  $x^2 - d y^2 = k$, automatic positivity $d \ge 2$ from $x^2 - d y^2 = -1$ when
  $d \equiv 2 \pmod{4}$, and nonsquareness of integers $d \equiv 2 \pmod{4}$.
- `Papers.arxiv_2211_05010.mod_forty_eight_eq_ten`:
  congruence $d \equiv 10 \pmod{48}$ whenever $d \equiv 2 \pmod{4}$ is squarefree and
  $x^2 - d y^2 = -1$, $x^2 - d y^2 = 6$ are solvable in $\mathbb{Z}$.
- `Papers.arxiv_2211_05010.norm_eq_one_iff_exists`,
  `Papers.arxiv_2211_05010.infinite_norm_eq_one`,
  `Papers.arxiv_2211_05010.infinite_oriented_norm_eq_one`:
  characterization $(6 a_1 \pm 1, 6 b_1)$ and infinitude of norm-$1$ elements in
  $\mathbb{Z}[\sqrt{d}]$, plus infinitude of oriented $(6 a_1 + 1, 6 b_1)$ solutions.
- `Papers.arxiv_2211_05010.norm_eq_neg_one_iff_exists`,
  `Papers.arxiv_2211_05010.infinite_norm_eq_neg_one`,
  `Papers.arxiv_2211_05010.infinite_oriented_norm_eq_neg_one`:
  characterization $(6 a \pm 3, 6 b \pm 1)$ and infinitude of norm-$(-1)$ elements in
  $\mathbb{Z}[\sqrt{d}]$, plus infinitude of oriented $(6 a + 3, 6 b + 1)$ solutions.
- `Papers.arxiv_2211_05010.norm_eq_six_iff_exists`,
  `Papers.arxiv_2211_05010.infinite_norm_eq_six`,
  `Papers.arxiv_2211_05010.exists_oriented_norm_eq_six`:
  characterization $(12 M \pm 4, 6 N \pm 1)$, infinitude of norm-$6$ elements, and existence of an
  oriented $(12 M + 4, 6 N + 1)$ element of norm $6$.
- `Papers.arxiv_2211_05010.norm_eq_neg_six_iff_exists`,
  `Papers.arxiv_2211_05010.infinite_norm_eq_neg_six`,
  `Papers.arxiv_2211_05010.pell_norm_congruences_and_infinitude`:
  characterization $(12 M \pm 2, 6 N \pm 1)$ and infinitude of norm-$(-6)$ elements, together with
  the bundled five-part theorem for Section 3.
- `Papers.arxiv_2211_05010.not_exists_norm_eq_two_or_neg_two`,
  `Papers.arxiv_2211_05010.not_exists_pell_two_or_neg_two`:
  nonexistence of elements of norm $\pm 2$ in $\mathbb{Z}[\sqrt{d}]$.
- `Papers.arxiv_2211_05010.witness_d_eq_10`,
  `Papers.arxiv_2211_05010.witness_d_eq_58`,
  `Papers.arxiv_2211_05010.witness_d_eq_106`,
  `Papers.arxiv_2211_05010.witness_d_eq_202`,
  `Papers.arxiv_2211_05010.witness_d_eq_298`:
  intended-domain non-vacuity witnesses for all five discriminants in Table 1.

## Source correspondence

- `main.tex` Section 3:
  - Part (i): `norm_eq_one_iff_exists`, `infinite_norm_eq_one`, `infinite_oriented_norm_eq_one`
  - Part (ii): `norm_eq_neg_one_iff_exists`, `infinite_norm_eq_neg_one`,
    `infinite_oriented_norm_eq_neg_one`
  - Part (iii): `mod_forty_eight_eq_ten`
  - Part (iv): `norm_eq_six_iff_exists`, `infinite_norm_eq_six`, `exists_oriented_norm_eq_six`
  - Part (v): `norm_eq_neg_six_iff_exists`, `infinite_norm_eq_neg_six`
  - Bundled statement: `pell_norm_congruences_and_infinitude`
- `main.tex` Section 5 (`\label{lem5.1}` and Table 1):
  - `\label{lem5.1}`: `not_exists_norm_eq_two_or_neg_two`, `not_exists_pell_two_or_neg_two`
  - Table 1 (`d = 10, 58, 106, 202, 298`): `witness_d_eq_10`, `witness_d_eq_58`,
    `witness_d_eq_106`, `witness_d_eq_202`, `witness_d_eq_298`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05010

/-! ### Norm and Pell bridges in $\mathbb{Z}[\sqrt{d}]$ -/

/-- For every $z \in \mathbb{Z}[\sqrt{d}]$, `Zsqrtd.norm z` equals
$z_{\mathrm{re}}^2 - d z_{\mathrm{im}}^2$. -/
theorem norm_eq_sq_sub_mul_sq {d : ℤ} (z : ℤ√d) :
    z.norm = z.re ^ 2 - d * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- Existence of an element of norm $k$ in $\mathbb{Z}[\sqrt{d}]$ is equivalent to integer
solvability of $x^2 - d y^2 = k$. -/
theorem exists_norm_eq_iff {d k : ℤ} :
    (∃ z : ℤ√d, z.norm = k) ↔ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = k := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.re, z.im, ?_⟩, fun ⟨x, y, hxy⟩ ↦ ⟨⟨x, y⟩, ?_⟩⟩
  · rwa [← norm_eq_sq_sub_mul_sq]
  · simpa [norm_eq_sq_sub_mul_sq] using hxy

/-- If $d \equiv 2 \pmod{4}$ and $x^2 - d y^2 = -1$ is solvable in $\mathbb{Z}$, then $d \ge 2$. -/
theorem two_le_of_exists_pell_neg_one {d : ℤ} (hd_mod : d % 4 = 2)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) : 2 ≤ d := by
  rcases h_neg_one with ⟨x, y, hxy⟩
  have hd_pos : 0 < d := by
    by_contra! hd_le
    have hnonneg : 0 ≤ (-d) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
    nlinarith [sq_nonneg x]
  omega

/-- No integer $d \equiv 2 \pmod{4}$ is a square in $\mathbb{Z}$. -/
theorem not_isSquare_of_mod_four_eq_two {d : ℤ} (hd_mod : d % 4 = 2) : ¬ IsSquare d := by
  rintro ⟨r, rfl⟩
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hr with hr | hr
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, r = 2 * q := ⟨r / 2, by omega⟩
    have h4 : 2 * q * (2 * q) = 4 * (q * q) := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, r = 2 * q + 1 := ⟨r / 2, by omega⟩
    have h4 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
    omega

/-! ### Modular arithmetic helpers -/

private lemma sq_mod_three_eq_zero_of_dvd {x : ℤ} (hx : x % 3 = 0) : (x ^ 2) % 3 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 3 * q := ⟨x / 3, by omega⟩
  have hsq : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
  omega

private lemma sq_mod_three_eq_one_of_not_dvd {x : ℤ} (hx : x % 3 ≠ 0) :
    (x ^ 2) % 3 = 1 := by
  have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 3 * q + 1 := ⟨x / 3, by omega⟩
    have hsq : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 3 * q + 2 := ⟨x / 3, by omega⟩
    have hsq : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
    omega

private lemma sq_mod_four_of_even {x : ℤ} (hx : x % 2 = 0) : (x ^ 2) % 4 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 2 * q := ⟨x / 2, by omega⟩
  have hsq : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
  omega

private lemma sq_mod_four_of_odd {x : ℤ} (hx : x % 2 = 1) : (x ^ 2) % 4 = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 2 * q + 1 := ⟨x / 2, by omega⟩
  have hsq : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
  omega

private lemma sq_mod_eight_of_odd {x : ℤ} (hx : x % 2 = 1) : (x ^ 2) % 8 = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 2 * q + 1 := ⟨x / 2, by omega⟩
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hq with hq0 | hq1
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = 2 * m + 1 := ⟨q / 2, by omega⟩
    have hsq : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
    omega

private lemma sq_mod_twenty_four_of_six_pm_one {y : ℤ} (hy2 : y % 2 = 1) (hy3 : y % 3 ≠ 0) :
    (y ^ 2) % 24 = 1 := by
  have hm8 : (y ^ 2) % 8 = 1 := sq_mod_eight_of_odd hy2
  have hm3 : (y ^ 2) % 3 = 1 := sq_mod_three_eq_one_of_not_dvd hy3
  omega

private lemma sq_mod_twenty_four_of_six_add_three {u : ℤ} (hu2 : u % 2 = 1) (hu3 : u % 3 = 0) :
    (u ^ 2) % 24 = 9 := by
  have hm8 : (u ^ 2) % 8 = 1 := sq_mod_eight_of_odd hu2
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q := ⟨u / 3, by omega⟩
  have hm9 : ((3 * q) ^ 2) % 9 = 0 := by
    have hsq : (3 * q) ^ 2 = 9 * q ^ 2 := by ring
    omega
  omega

private lemma mod_four_parities_of_sub_eq {d x y k : ℤ} (hd_mod : d % 4 = 2)
    (hxy : x ^ 2 - d * y ^ 2 = k) :
    ((x % 2 = 0 ∧ y % 2 = 0 ∧ k % 4 = 0) ∨
      (x % 2 = 0 ∧ y % 2 = 1 ∧ k % 4 = 2) ∨
      (x % 2 = 1 ∧ y % 2 = 0 ∧ k % 4 = 1) ∨
      (x % 2 = 1 ∧ y % 2 = 1 ∧ k % 4 = 3)) := by
  have hx_cases : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy_cases : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx_cases with hx0 | hx1 <;> rcases hy_cases with hy0 | hy1
  · have hx4 := sq_mod_four_of_even hx0
    have hy4 := sq_mod_four_of_even hy0
    have hdy4 : (d * y ^ 2) % 4 = 0 := by
      rw [Int.mul_emod, hy4, mul_zero]; norm_num
    exact Or.inl ⟨hx0, hy0, by omega⟩
  · have hx4 := sq_mod_four_of_even hx0
    have hy4 := sq_mod_four_of_odd hy1
    have hdy4 : (d * y ^ 2) % 4 = 2 := by
      rw [Int.mul_emod, hd_mod, hy4]; norm_num
    exact Or.inr (Or.inl ⟨hx0, hy1, by omega⟩)
  · have hx4 := sq_mod_four_of_odd hx1
    have hy4 := sq_mod_four_of_even hy0
    have hdy4 : (d * y ^ 2) % 4 = 0 := by
      rw [Int.mul_emod, hy4, mul_zero]; norm_num
    exact Or.inr (Or.inr (Or.inl ⟨hx1, hy0, by omega⟩))
  · have hx4 := sq_mod_four_of_odd hx1
    have hy4 := sq_mod_four_of_odd hy1
    have hdy4 : (d * y ^ 2) % 4 = 2 := by
      rw [Int.mul_emod, hd_mod, hy4]; norm_num
    exact Or.inr (Or.inr (Or.inr ⟨hx1, hy1, by omega⟩))

private lemma mod_twelve_eq_ten_of_neg_one_and_six {d : ℤ} (hd_mod : d % 4 = 2)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) : d % 12 = 10 := by
  rcases h_six with ⟨x, y, hxy⟩
  have hx3 : x % 3 ≠ 0 := by
    intro hx0
    obtain ⟨qx, rfl⟩ : ∃ qx : ℤ, x = 3 * qx := ⟨x / 3, by omega⟩
    have hdiv3 : (d * y ^ 2) % 3 = 0 := by
      have h2 : (3 * qx) ^ 2 = 9 * qx ^ 2 := by ring
      omega
    by_cases hy0 : y % 3 = 0
    · obtain ⟨qy, rfl⟩ : ∃ qy : ℤ, y = 3 * qy := ⟨y / 3, by omega⟩
      have h9 : (3 * qx) ^ 2 - d * (3 * qy) ^ 2 = 9 * (qx ^ 2 - d * qy ^ 2) := by ring
      omega
    · have hy_sq : (y ^ 2) % 3 = 1 := sq_mod_three_eq_one_of_not_dvd hy0
      have hdy_eq : (d * y ^ 2) % 3 = d % 3 := by
        rw [Int.mul_emod, hy_sq, mul_one, Int.emod_emod]
      have hd3 : d % 3 = 0 := by omega
      rcases h_neg_one with ⟨u, v, huv⟩
      have hdv : (d * v ^ 2) % 3 = 0 := by
        rw [Int.mul_emod, hd3, zero_mul]; norm_num
      have hu_sq : (u ^ 2) % 3 = 2 := by omega
      by_cases hu0 : u % 3 = 0
      · have hu_z := sq_mod_three_eq_zero_of_dvd hu0
        omega
      · have hu_o := sq_mod_three_eq_one_of_not_dvd hu0
        omega
  have hx_sq : (x ^ 2) % 3 = 1 := sq_mod_three_eq_one_of_not_dvd hx3
  have hy3 : y % 3 ≠ 0 := by
    intro hy0
    have hy_z := sq_mod_three_eq_zero_of_dvd hy0
    have hdy : (d * y ^ 2) % 3 = 0 := by
      rw [Int.mul_emod, hy_z, mul_zero]; norm_num
    omega
  have hy_sq : (y ^ 2) % 3 = 1 := sq_mod_three_eq_one_of_not_dvd hy3
  have hdy_eq : (d * y ^ 2) % 3 = d % 3 := by
    rw [Int.mul_emod, hy_sq, mul_one, Int.emod_emod]
  have hd3 : d % 3 = 1 := by omega
  omega

private lemma neg_one_parities {d u v : ℤ} (hd12 : d % 12 = 10)
    (huv : u ^ 2 - d * v ^ 2 = -1) :
    u % 2 = 1 ∧ u % 3 = 0 ∧ v % 2 = 1 ∧ v % 3 ≠ 0 := by
  have hd4 : d % 4 = 2 := by omega
  have hd3 : d % 3 = 1 := by omega
  have hmod4 := mod_four_parities_of_sub_eq hd4 huv
  have hu2_hv2 : u % 2 = 1 ∧ v % 2 = 1 := by
    rcases hmod4 with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨hu1, hv1, _⟩
    · omega
    · omega
    · omega
    · exact ⟨hu1, hv1⟩
  have hv3 : v % 3 ≠ 0 := by
    intro hv0
    have hv_z := sq_mod_three_eq_zero_of_dvd hv0
    have hdv3 : (d * v ^ 2) % 3 = 0 := by
      rw [Int.mul_emod, hv_z, mul_zero]; norm_num
    by_cases hu0 : u % 3 = 0
    · have hu_z := sq_mod_three_eq_zero_of_dvd hu0
      omega
    · have hu_o := sq_mod_three_eq_one_of_not_dvd hu0
      omega
  have hu3 : u % 3 = 0 := by
    by_contra hu_ne
    have hu_o := sq_mod_three_eq_one_of_not_dvd hu_ne
    have hv_o := sq_mod_three_eq_one_of_not_dvd hv3
    have hdv3 : (d * v ^ 2) % 3 = 1 := by
      rw [Int.mul_emod, hd3, hv_o]; norm_num
    omega
  exact ⟨hu2_hv2.1, hu3, hu2_hv2.2, hv3⟩

private lemma mod_twenty_four_eq_ten_of_neg_one_and_six {d : ℤ} (hd_mod : d % 4 = 2)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) : d % 24 = 10 := by
  have hd12 : d % 12 = 10 := mod_twelve_eq_ten_of_neg_one_and_six hd_mod h_neg_one h_six
  rcases h_neg_one with ⟨u, v, huv⟩
  obtain ⟨hu2, hu3, hv2, hv3⟩ := neg_one_parities hd12 huv
  have hu24 : (u ^ 2) % 24 = 9 := sq_mod_twenty_four_of_six_add_three hu2 hu3
  have hv24 : (v ^ 2) % 24 = 1 := sq_mod_twenty_four_of_six_pm_one hv2 hv3
  have hdv24 : (d * v ^ 2) % 24 = d % 24 := by
    rw [Int.mul_emod, hv24, mul_one, Int.emod_emod]
  omega

private lemma six_parities {d x y : ℤ} (hd24 : d % 24 = 10)
    (hxy : x ^ 2 - d * y ^ 2 = 6) :
    (x % 12 = 4 ∨ x % 12 = 8) ∧ y % 2 = 1 ∧ y % 3 ≠ 0 := by
  have hd4 : d % 4 = 2 := by omega
  have hd3 : d % 3 = 1 := by omega
  have hmod4 := mod_four_parities_of_sub_eq hd4 hxy
  have hx2_hy2 : x % 2 = 0 ∧ y % 2 = 1 := by
    rcases hmod4 with ⟨_, _, hk⟩ | ⟨hx0, hy1, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
    · omega
    · exact ⟨hx0, hy1⟩
    · omega
    · omega
  have hy3 : y % 3 ≠ 0 := by
    intro hy0
    obtain ⟨qy, rfl⟩ : ∃ qy : ℤ, y = 3 * qy := ⟨y / 3, by omega⟩
    have hdy3 : (d * (3 * qy) ^ 2) % 3 = 0 := by
      have hsq : d * (3 * qy) ^ 2 = 3 * (3 * d * qy ^ 2) := by ring
      omega
    by_cases hx0 : x % 3 = 0
    · obtain ⟨qx, rfl⟩ : ∃ qx : ℤ, x = 3 * qx := ⟨x / 3, by omega⟩
      have h9 : (3 * qx) ^ 2 - d * (3 * qy) ^ 2 = 9 * (qx ^ 2 - d * qy ^ 2) := by ring
      omega
    · have hx1 := sq_mod_three_eq_one_of_not_dvd hx0
      omega
  have hx3 : x % 3 ≠ 0 := by
    intro hx0
    have hx_sq3 := sq_mod_three_eq_zero_of_dvd hx0
    have hy_sq3 := sq_mod_three_eq_one_of_not_dvd hy3
    have hdy3 : (d * y ^ 2) % 3 = 1 := by
      rw [Int.mul_emod, hd3, hy_sq3]; norm_num
    omega
  have hy24 : (y ^ 2) % 24 = 1 := sq_mod_twenty_four_of_six_pm_one hx2_hy2.2 hy3
  have hdy24 : (d * y ^ 2) % 24 = 10 := by
    rw [Int.mul_emod, hy24, mul_one, hd24]; norm_num
  have hx24 : (x ^ 2) % 24 = 16 := by omega
  have hx2 : x % 2 = 0 := hx2_hy2.1
  have hx12_cases : x % 12 = 2 ∨ x % 12 = 4 ∨ x % 12 = 8 ∨ x % 12 = 10 := by omega
  rcases hx12_cases with h2 | h4 | h8 | h10
  · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 2 := ⟨x / 12, by omega⟩
    have hsq : (12 * M + 2) ^ 2 = 24 * (6 * M ^ 2 + 2 * M) + 4 := by ring
    omega
  · exact ⟨Or.inl h4, hx2_hy2.2, hy3⟩
  · exact ⟨Or.inr h8, hx2_hy2.2, hy3⟩
  · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 10 := ⟨x / 12, by omega⟩
    have hsq : (12 * M + 10) ^ 2 = 24 * (6 * M ^ 2 + 10 * M + 4) + 4 := by ring
    omega

/-! ### Part (iii): Congruence $d \equiv 10 \pmod{48}$ -/

/-- If $d \equiv 2 \pmod{4}$ is squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, then $d \equiv 10 \pmod{48}$. -/
theorem mod_forty_eight_eq_ten {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) : d % 48 = 10 := by
  have hd_not_four : ¬ (4 : ℤ) ∣ d := by
    intro h4
    have hu : IsUnit (2 : ℤ) := hd_sf 2 (by simpa using h4)
    rcases Int.isUnit_iff.mp hu with h2 | h2 <;> omega
  have hd24 : d % 24 = 10 := mod_twenty_four_eq_ten_of_neg_one_and_six hd_mod h_neg_one h_six
  rcases h_six with ⟨x, y, hxy⟩
  obtain ⟨hx12, hy2, hy3⟩ := six_parities hd24 hxy
  have hx48 : (x ^ 2) % 48 = 16 := by
    rcases hx12 with h4 | h8
    · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 4 := ⟨x / 12, by omega⟩
      have hsq : (12 * M + 4) ^ 2 = 48 * (3 * M ^ 2 + 2 * M) + 16 := by ring
      omega
    · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 8 := ⟨x / 12, by omega⟩
      have hsq : (12 * M + 8) ^ 2 = 48 * (3 * M ^ 2 + 4 * M + 1) + 16 := by ring
      omega
  have hy24 : (y ^ 2) % 24 = 1 := sq_mod_twenty_four_of_six_pm_one hy2 hy3
  obtain ⟨qy, hqy⟩ : ∃ qy : ℤ, y ^ 2 = 24 * qy + 1 := ⟨y ^ 2 / 24, by omega⟩
  have hd_even : (2 : ℤ) ∣ d ∧ ¬ (4 : ℤ) ∣ d := ⟨⟨d / 2, by omega⟩, hd_not_four⟩
  rcases hd_even.1 with ⟨qd, hqd⟩
  have hdy : d * y ^ 2 = 48 * (qd * qy) + d := by
    calc d * y ^ 2 = d * (24 * qy + 1) := by rw [hqy]
      _ = (2 * qd) * (24 * qy + 1) := by rw [← hqd]
      _ = 48 * (qd * qy) + 2 * qd := by ring
      _ = 48 * (qd * qy) + d := by rw [← hqd]
  omega

/-! ### Norm cancellation and infinitude helpers -/

private lemma mul_left_cancel_of_norm_ne_zero {d : ℤ} {w u₁ u₂ : ℤ√d} (hw : w.norm ≠ 0)
    (heq : w * u₁ = w * u₂) : u₁ = u₂ := by
  have hstar : star w * (w * u₁) = star w * (w * u₂) := congr_arg (star w * ·) heq
  have hconj : star w * w = (w.norm : ℤ√d) := by
    rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj]
  rw [← mul_assoc, ← mul_assoc, hconj] at hstar
  have hre : ((w.norm : ℤ√d) * u₁).re = ((w.norm : ℤ√d) * u₂).re := congr_arg Zsqrtd.re hstar
  have him : ((w.norm : ℤ√d) * u₂).im = ((w.norm : ℤ√d) * u₁).im :=
    (congr_arg Zsqrtd.im hstar).symm
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul,
    mul_zero, add_zero] at hre him
  ext
  · exact mul_left_cancel₀ hw hre
  · exact (mul_left_cancel₀ hw him).symm

/-! ### Part (i): Elements of norm $1$ -/

/-- Every element $z \in \mathbb{Z}[\sqrt{d}]$ of norm $1$ (under $d \equiv 2 \pmod{4}$ squarefree
with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable) has the form $(6 a_1 \pm 1, 6 b_1)$ for
some $a_1, b_1 \in \mathbb{Z}$. -/
theorem norm_eq_one_iff_exists {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (z : ℤ√d) (hz : z.norm = 1) :
    ∃ a₁ b₁ : ℤ, (z.re = 6 * a₁ + 1 ∨ z.re = 6 * a₁ - 1) ∧ z.im = 6 * b₁ := by
  have hd48 : d % 48 = 10 := mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six
  have hd3 : d % 3 = 1 := by omega
  have hnorm : z.re ^ 2 - d * z.im ^ 2 = 1 := by simpa [norm_eq_sq_sub_mul_sq] using hz
  have hmod4 := mod_four_parities_of_sub_eq hd_mod hnorm
  have hre2_him2 : z.re % 2 = 1 ∧ z.im % 2 = 0 := by
    rcases hmod4 with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨hre1, him0, _⟩ | ⟨_, _, hk⟩
    · omega
    · omega
    · exact ⟨hre1, him0⟩
    · omega
  have hre2 : z.re % 2 = 1 := hre2_him2.1
  have him2 : z.im % 2 = 0 := hre2_him2.2
  have hre3 : z.re % 3 ≠ 0 := by
    intro hre0
    have hre_sq3 := sq_mod_three_eq_zero_of_dvd hre0
    by_cases him0 : z.im % 3 = 0
    · have him_sq3 := sq_mod_three_eq_zero_of_dvd him0
      have hdim3 : (d * z.im ^ 2) % 3 = 0 := by
        rw [Int.mul_emod, him_sq3, mul_zero]; norm_num
      omega
    · have him_sq3 := sq_mod_three_eq_one_of_not_dvd him0
      have hdim3 : (d * z.im ^ 2) % 3 = 1 := by
        rw [Int.mul_emod, hd3, him_sq3]; norm_num
      omega
  have him3 : z.im % 3 = 0 := by
    by_contra him_ne
    have hre_sq3 := sq_mod_three_eq_one_of_not_dvd hre3
    have him_sq3 := sq_mod_three_eq_one_of_not_dvd him_ne
    have hdim3 : (d * z.im ^ 2) % 3 = 1 := by
      rw [Int.mul_emod, hd3, him_sq3]; norm_num
    omega
  have hre6 : z.re % 6 = 1 ∨ z.re % 6 = 5 := by omega
  have him6 : z.im % 6 = 0 := by omega
  rcases hre6 with h1 | h5
  · exact ⟨z.re / 6, z.im / 6, Or.inl (by omega), by omega⟩
  · exact ⟨z.re / 6 + 1, z.im / 6, Or.inr (by omega), by omega⟩

/-- Infinitude of elements of norm $1$ in $\mathbb{Z}[\sqrt{d}]$ when $d \equiv 2 \pmod{4}$ is
squarefree and $x^2 - d y^2 = -1$ is solvable in $\mathbb{Z}$. -/
theorem infinite_norm_eq_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    {z : ℤ√d | z.norm = 1}.Infinite := by
  have hd2 : 2 ≤ d := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  have hsq : ¬ IsSquare d := by
    rintro ⟨r, rfl⟩
    rcases Int.isUnit_iff.mp (hd_sf r dvd_rfl) with rfl | rfl <;> omega
  let f : ℕ → ℤ√d := fun k ↦ ⟨Pell.pellX d (2 * (k + 1)), Pell.pellY d (2 * (k + 1))⟩
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro j k hjk
    have hy : Pell.pellY d (2 * (j + 1)) = Pell.pellY d (2 * (k + 1)) := congr_arg Zsqrtd.im hjk
    have hinj := (Pell.pellY_strictMono hd2 hsq).injective hy
    omega
  · intro k
    change (f k).norm = 1
    rw [norm_eq_sq_sub_mul_sq]
    dsimp [f]
    rw [Pell.pellX_sq_sub_mul_pellY_sq, pow_mul, Pell.fundSign_sq hd2 hsq, one_pow]

/-- Infinitude of oriented norm-$1$ coefficient pairs $(a_1, b_1) \in \mathbb{Z}^2$ for which
$(6 a_1 + 1, 6 b_1) \in \mathbb{Z}[\sqrt{d}]$ has norm $1$. -/
theorem infinite_oriented_norm_eq_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {p : ℤ × ℤ | (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d).norm = 1}.Infinite := by
  have hd2 : 2 ≤ d := two_le_of_exists_pell_neg_one hd_mod h_neg_one
  have hsq : ¬ IsSquare d := not_isSquare_of_mod_four_eq_two hd_mod
  let z : ℕ → ℤ√d := fun k ↦ ⟨Pell.pellX d (2 * (k + 1)), Pell.pellY d (2 * (k + 1))⟩
  have hz_norm : ∀ k : ℕ, (z k).norm = 1 := fun k ↦ by
    rw [norm_eq_sq_sub_mul_sq]
    dsimp [z]
    rw [Pell.pellX_sq_sub_mul_pellY_sq, pow_mul, Pell.fundSign_sq hd2 hsq, one_pow]
  let g : ℕ → ℤ × ℤ := fun k ↦
    if (z k).re % 6 = 1 then ((z k).re / 6, (z k).im / 6)
    else ((-((z k).re)) / 6, (-((z k).im)) / 6)
  have hg_mem : ∀ k : ℕ, (⟨6 * (g k).1 + 1, 6 * (g k).2⟩ : ℤ√d).norm = 1 := by
    intro k
    obtain ⟨a₁, b₁, ha₁, hb₁⟩ :=
      norm_eq_one_iff_exists hd_mod hd_sf h_neg_one h_six (z k) (hz_norm k)
    dsimp [g]
    split_ifs with hmod
    · have hre : 6 * ((z k).re / 6) + 1 = (z k).re := by omega
      have him : 6 * ((z k).im / 6) = (z k).im := by omega
      rw [hre, him]
      exact hz_norm k
    · rcases ha₁ with ha₁ | ha₁
      · omega
      · have hre : 6 * ((-((z k).re)) / 6) + 1 = -(z k).re := by omega
        have him : 6 * ((-((z k).im)) / 6) = -(z k).im := by omega
        rw [hre, him]
        have hneg : ({ re := -(z k).re, im := -(z k).im } : ℤ√d) = -(z k) := rfl
        rw [hneg, Zsqrtd.norm_neg]
        exact hz_norm k
  have hg_abs : ∀ k : ℕ, |(6 * (g k).2 : ℤ)| = Pell.pellY d (2 * (k + 1)) := by
    intro k
    have hy_pos : 1 ≤ Pell.pellY d (2 * (k + 1)) :=
      Pell.one_le_pellY hd2 hsq (by omega)
    obtain ⟨a₁, b₁, ha₁, hb₁⟩ :=
      norm_eq_one_iff_exists hd_mod hd_sf h_neg_one h_six (z k) (hz_norm k)
    have him_z : (z k).im = Pell.pellY d (2 * (k + 1)) := rfl
    dsimp [g]
    split_ifs with hmod
    · have him : 6 * ((z k).im / 6) = (z k).im := by omega
      rw [him, him_z, abs_of_pos (by omega)]
    · have him : 6 * ((-((z k).im)) / 6) = -(z k).im := by omega
      rw [him, him_z, abs_neg, abs_of_pos (by omega)]
  refine Set.infinite_of_injective_forall_mem (f := g) ?_ hg_mem
  intro j k hjk
  have habs : |(6 * (g j).2 : ℤ)| = |(6 * (g k).2 : ℤ)| := by rw [hjk]
  rw [hg_abs j, hg_abs k] at habs
  have hinj := (Pell.pellY_strictMono hd2 hsq).injective habs
  omega

/-! ### Part (ii): Elements of norm $-1$ -/

/-- Every element $z \in \mathbb{Z}[\sqrt{d}]$ of norm $-1$ (under $d \equiv 2 \pmod{4}$ squarefree
with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable) has the form $(6 a \pm 3, 6 b \pm 1)$ for
some $a, b \in \mathbb{Z}$. -/
theorem norm_eq_neg_one_iff_exists {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (z : ℤ√d) (hz : z.norm = -1) :
    ∃ a b : ℤ, (z.re = 6 * a + 3 ∨ z.re = 6 * a - 3) ∧
      (z.im = 6 * b + 1 ∨ z.im = 6 * b - 1) := by
  have hd48 : d % 48 = 10 := mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six
  have hd12 : d % 12 = 10 := by omega
  have hnorm : z.re ^ 2 - d * z.im ^ 2 = -1 := by simpa [norm_eq_sq_sub_mul_sq] using hz
  obtain ⟨hu2, hu3, hv2, hv3⟩ := neg_one_parities hd12 hnorm
  have hre6 : z.re % 6 = 3 := by omega
  have him6 : z.im % 6 = 1 ∨ z.im % 6 = 5 := by omega
  rcases him6 with him1 | him5
  · exact ⟨z.re / 6, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨z.re / 6, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩

/-- Infinitude of oriented norm-$(-1)$ coefficient pairs $(a, b) \in \mathbb{Z}^2$ for which
$(6 a + 3, 6 b + 1) \in \mathbb{Z}[\sqrt{d}]$ has norm $-1$. -/
theorem infinite_oriented_norm_eq_neg_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {p : ℤ × ℤ | (⟨6 * p.1 + 3, 6 * p.2 + 1⟩ : ℤ√d).norm = -1}.Infinite := by
  have hd48 : d % 48 = 10 := mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six
  rcases exists_norm_eq_iff.mpr h_neg_one with ⟨z₀, hz₀⟩
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ :=
    norm_eq_neg_one_iff_exists hd_mod hd_sf h_neg_one h_six z₀ hz₀
  have h_oriented_base : ∃ w₀ : ℤ√d, w₀.norm = -1 ∧
      ∃ a b : ℤ, w₀.re = 6 * a + 3 ∧ w₀.im = 6 * b + 1 := by
    have ha' : ∃ a' : ℤ, z₀.re = 6 * a' + 3 := by
      rcases ha₀ with ha₀ | ha₀
      · exact ⟨a₀, ha₀⟩
      · exact ⟨a₀ - 1, by omega⟩
    rcases ha' with ⟨a', ha'⟩
    rcases hb₀ with hb₀ | hb₀
    · exact ⟨z₀, hz₀, a', b₀, ha', hb₀⟩
    · refine ⟨-z₀, by simpa [Zsqrtd.norm_neg] using hz₀, -a' - 1, -b₀, ?_, ?_⟩
      · simp only [Zsqrtd.re_neg, ha']; ring
      · simp only [Zsqrtd.im_neg, hb₀]; ring
  rcases h_oriented_base with ⟨w₀, hw₀_norm, a_base, b_base, hw₀_re, hw₀_im⟩
  let S₁ := {p : ℤ × ℤ | (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d).norm = 1}
  have hS₁_inf : S₁.Infinite := infinite_oriented_norm_eq_one hd_mod hd_sf h_neg_one h_six
  let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦
    let z := w₀ * (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d)
    (z.re / 6, z.im / 6)
  have hφ_re_im : ∀ p : ℤ × ℤ,
      let z := w₀ * (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d)
      6 * (φ p).1 + 3 = z.re ∧ 6 * (φ p).2 + 1 = z.im := by
    intro p
    set z : ℤ√d := w₀ * ⟨6 * p.1 + 1, 6 * p.2⟩
    have hre_mod : z.re % 6 = 3 := by
      have hz_re : z.re = (6 * a_base + 3) * (6 * p.1 + 1) +
          d * (6 * b_base + 1) * (6 * p.2) := by
        simp only [z, Zsqrtd.re_mul, hw₀_re, hw₀_im]
      have hid : (6 * a_base + 3) * (6 * p.1 + 1) +
          d * (6 * b_base + 1) * (6 * p.2) =
          6 * (6 * a_base * p.1 + a_base + 3 * p.1 +
            d * (6 * b_base + 1) * p.2) + 3 := by ring
      omega
    have him_mod : z.im % 6 = 1 := by
      have hz_im : z.im = (6 * a_base + 3) * (6 * p.2) +
          (6 * b_base + 1) * (6 * p.1 + 1) := by
        simp only [z, Zsqrtd.im_mul, hw₀_re, hw₀_im]
      have hid : (6 * a_base + 3) * (6 * p.2) + (6 * b_base + 1) * (6 * p.1 + 1) =
          6 * ((6 * a_base + 3) * p.2 + 6 * b_base * p.1 + b_base + p.1) + 1 := by ring
      omega
    change 6 * (z.re / 6) + 3 = z.re ∧ 6 * (z.im / 6) + 1 = z.im
    exact ⟨by omega, by omega⟩
  refine Set.infinite_of_injOn_mapsTo (f := φ) (s := S₁) ?_ ?_ hS₁_inf
  · intro p₁ _ p₂ _ hp
    have h₁ := hφ_re_im p₁
    have h₂ := hφ_re_im p₂
    dsimp only at h₁ h₂
    have hz_eq : w₀ * (⟨6 * p₁.1 + 1, 6 * p₁.2⟩ : ℤ√d) =
        w₀ * (⟨6 * p₂.1 + 1, 6 * p₂.2⟩ : ℤ√d) := by
      ext
      · rw [← h₁.1, ← h₂.1, hp]
      · rw [← h₁.2, ← h₂.2, hp]
    have hu_eq := mul_left_cancel_of_norm_ne_zero (by omega : w₀.norm ≠ 0) hz_eq
    have hre_u := congr_arg Zsqrtd.re hu_eq
    have him_u := congr_arg Zsqrtd.im hu_eq
    simp only at hre_u him_u
    ext <;> omega
  · intro p hp
    have h := hφ_re_im p
    dsimp only at h
    have hz_eq : (⟨6 * (φ p).1 + 3, 6 * (φ p).2 + 1⟩ : ℤ√d) =
        w₀ * (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d) := by
      ext
      · exact h.1
      · exact h.2
    change (⟨6 * (φ p).1 + 3, 6 * (φ p).2 + 1⟩ : ℤ√d).norm = -1
    have hp_norm : (⟨6 * p.1 + 1, 6 * p.2⟩ : ℤ√d).norm = 1 := hp
    rw [hz_eq, Zsqrtd.norm_mul, hw₀_norm, hp_norm]
    ring

/-- Infinitude of elements of norm $-1$ in $\mathbb{Z}[\sqrt{d}]$ when $d \equiv 2 \pmod{4}$ is
squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in $\mathbb{Z}$. -/
theorem infinite_norm_eq_neg_one {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = -1}.Infinite := by
  have hS := infinite_oriented_norm_eq_neg_one hd_mod hd_sf h_neg_one h_six
  refine Set.infinite_of_injOn_mapsTo
      (f := fun p : ℤ × ℤ ↦ (⟨6 * p.1 + 3, 6 * p.2 + 1⟩ : ℤ√d)) ?_ (fun _ hp ↦ hp) hS
  intro p₁ _ p₂ _ h
  have hre := congr_arg Zsqrtd.re h
  have him := congr_arg Zsqrtd.im h
  simp only at hre him
  ext <;> omega

/-! ### Part (iv): Elements of norm $6$ -/

/-- Every element $z \in \mathbb{Z}[\sqrt{d}]$ of norm $6$ (under $d \equiv 2 \pmod{4}$ squarefree
with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable) has the form $(12 M \pm 4, 6 N \pm 1)$ for
some $M, N \in \mathbb{Z}$. -/
theorem norm_eq_six_iff_exists {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (z : ℤ√d) (hz : z.norm = 6) :
    ∃ M N : ℤ, (z.re = 12 * M + 4 ∨ z.re = 12 * M - 4) ∧
      (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1) := by
  have hd48 : d % 48 = 10 := mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six
  have hd24 : d % 24 = 10 := by omega
  have hnorm : z.re ^ 2 - d * z.im ^ 2 = 6 := by simpa [norm_eq_sq_sub_mul_sq] using hz
  obtain ⟨hx12, hy2, hy3⟩ := six_parities hd24 hnorm
  have hy6 : z.im % 6 = 1 ∨ z.im % 6 = 5 := by omega
  rcases hx12 with hx4 | hx8 <;> rcases hy6 with hy1 | hy5
  · exact ⟨z.re / 12, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨z.re / 12, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩
  · exact ⟨z.re / 12 + 1, z.im / 6, Or.inr (by omega), Or.inl (by omega)⟩
  · exact ⟨z.re / 12 + 1, z.im / 6 + 1, Or.inr (by omega), Or.inr (by omega)⟩

/-- Existence of an oriented norm-$6$ element $(12 M + 4, 6 N + 1) \in \mathbb{Z}[\sqrt{d}]$
when $d \equiv 2 \pmod{4}$ is squarefree and $x^2 - d y^2 = -1$, $x^2 - d y^2 = 6$ are solvable. -/
theorem exists_oriented_norm_eq_six {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    ∃ M N : ℤ, (⟨12 * M + 4, 6 * N + 1⟩ : ℤ√d).norm = 6 := by
  rcases exists_norm_eq_iff.mpr h_six with ⟨z, hz⟩
  obtain ⟨M, N, hM, hN⟩ := norm_eq_six_iff_exists hd_mod hd_sf h_neg_one h_six z hz
  have hz_eq : z.re ^ 2 - d * z.im ^ 2 = 6 := by simpa [norm_eq_sq_sub_mul_sq] using hz
  rcases hM with hM | hM <;> rcases hN with hN | hN
  · refine ⟨M, N, ?_⟩
    rw [norm_eq_sq_sub_mul_sq]
    simpa [hM, hN] using hz_eq
  · refine ⟨M, -N, ?_⟩
    rw [norm_eq_sq_sub_mul_sq]
    have him_sq : (6 * (-N) + 1) ^ 2 = z.im ^ 2 := by rw [hN]; ring
    simp only [him_sq, ← hM, hz_eq]
  · refine ⟨-M, N, ?_⟩
    rw [norm_eq_sq_sub_mul_sq]
    have hre_sq : (12 * (-M) + 4) ^ 2 = z.re ^ 2 := by rw [hM]; ring
    simp only [hre_sq, ← hN, hz_eq]
  · refine ⟨-M, -N, ?_⟩
    rw [norm_eq_sq_sub_mul_sq]
    have hre_sq : (12 * (-M) + 4) ^ 2 = z.re ^ 2 := by rw [hM]; ring
    have him_sq : (6 * (-N) + 1) ^ 2 = z.im ^ 2 := by rw [hN]; ring
    simp only [hre_sq, him_sq, hz_eq]

/-- Infinitude of elements of norm $6$ in $\mathbb{Z}[\sqrt{d}]$ when $d \equiv 2 \pmod{4}$ is
squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in $\mathbb{Z}$. -/
theorem infinite_norm_eq_six {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = 6}.Infinite := by
  rcases exists_norm_eq_iff.mpr h_six with ⟨w, hw⟩
  have hU := infinite_norm_eq_one hd_mod hd_sf h_neg_one
  refine Set.infinite_of_injOn_mapsTo (f := fun u : ℤ√d ↦ w * u) ?_ ?_ hU
  · intro u₁ _ u₂ _ heq
    exact mul_left_cancel_of_norm_ne_zero (by omega : w.norm ≠ 0) heq
  · intro u hu
    have hu_norm : u.norm = 1 := hu
    change (w * u).norm = 6
    rw [Zsqrtd.norm_mul, hw, hu_norm, mul_one]

/-! ### Part (v): Elements of norm $-6$ -/

private lemma neg_six_parities {d x y : ℤ} (hd24 : d % 24 = 10)
    (hxy : x ^ 2 - d * y ^ 2 = -6) :
    (x % 12 = 2 ∨ x % 12 = 10) ∧ y % 2 = 1 ∧ y % 3 ≠ 0 := by
  have hd4 : d % 4 = 2 := by omega
  have hd3 : d % 3 = 1 := by omega
  have hmod4 := mod_four_parities_of_sub_eq hd4 hxy
  have hx2_hy2 : x % 2 = 0 ∧ y % 2 = 1 := by
    rcases hmod4 with ⟨_, _, hk⟩ | ⟨hx0, hy1, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
    · omega
    · exact ⟨hx0, hy1⟩
    · omega
    · omega
  have hy3 : y % 3 ≠ 0 := by
    intro hy0
    obtain ⟨qy, rfl⟩ : ∃ qy : ℤ, y = 3 * qy := ⟨y / 3, by omega⟩
    have hdy3 : (d * (3 * qy) ^ 2) % 3 = 0 := by
      have hsq : d * (3 * qy) ^ 2 = 3 * (3 * d * qy ^ 2) := by ring
      omega
    by_cases hx0 : x % 3 = 0
    · obtain ⟨qx, rfl⟩ : ∃ qx : ℤ, x = 3 * qx := ⟨x / 3, by omega⟩
      have h9 : (3 * qx) ^ 2 - d * (3 * qy) ^ 2 = 9 * (qx ^ 2 - d * qy ^ 2) := by ring
      omega
    · have hx1 := sq_mod_three_eq_one_of_not_dvd hx0
      omega
  have hx3 : x % 3 ≠ 0 := by
    intro hx0
    have hx_sq3 := sq_mod_three_eq_zero_of_dvd hx0
    have hy_sq3 := sq_mod_three_eq_one_of_not_dvd hy3
    have hdy3 : (d * y ^ 2) % 3 = 1 := by
      rw [Int.mul_emod, hd3, hy_sq3]; norm_num
    omega
  have hy24 : (y ^ 2) % 24 = 1 := sq_mod_twenty_four_of_six_pm_one hx2_hy2.2 hy3
  have hdy24 : (d * y ^ 2) % 24 = 10 := by
    rw [Int.mul_emod, hy24, mul_one, hd24]; norm_num
  have hx24 : (x ^ 2) % 24 = 4 := by omega
  have hx2 : x % 2 = 0 := hx2_hy2.1
  have hx12_cases : x % 12 = 2 ∨ x % 12 = 4 ∨ x % 12 = 8 ∨ x % 12 = 10 := by omega
  rcases hx12_cases with h2 | h4 | h8 | h10
  · exact ⟨Or.inl h2, hx2_hy2.2, hy3⟩
  · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 4 := ⟨x / 12, by omega⟩
    have hsq : (12 * M + 4) ^ 2 = 24 * (6 * M ^ 2 + 4 * M) + 16 := by ring
    omega
  · obtain ⟨M, rfl⟩ : ∃ M : ℤ, x = 12 * M + 8 := ⟨x / 12, by omega⟩
    have hsq : (12 * M + 8) ^ 2 = 24 * (6 * M ^ 2 + 8 * M + 2) + 16 := by ring
    omega
  · exact ⟨Or.inr h10, hx2_hy2.2, hy3⟩

/-- Every element $z \in \mathbb{Z}[\sqrt{d}]$ of norm $-6$ (under $d \equiv 2 \pmod{4}$ squarefree
with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable) has the form $(12 M \pm 2, 6 N \pm 1)$ for
some $M, N \in \mathbb{Z}$. -/
theorem norm_eq_neg_six_iff_exists {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) (z : ℤ√d) (hz : z.norm = -6) :
    ∃ M N : ℤ, (z.re = 12 * M + 2 ∨ z.re = 12 * M - 2) ∧
      (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1) := by
  have hd48 : d % 48 = 10 := mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six
  have hd24 : d % 24 = 10 := by omega
  have hnorm : z.re ^ 2 - d * z.im ^ 2 = -6 := by simpa [norm_eq_sq_sub_mul_sq] using hz
  obtain ⟨hx12, hy2, hy3⟩ := neg_six_parities hd24 hnorm
  have hy6 : z.im % 6 = 1 ∨ z.im % 6 = 5 := by omega
  rcases hx12 with hx2 | hx10 <;> rcases hy6 with hy1 | hy5
  · exact ⟨z.re / 12, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨z.re / 12, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩
  · exact ⟨z.re / 12 + 1, z.im / 6, Or.inr (by omega), Or.inl (by omega)⟩
  · exact ⟨z.re / 12 + 1, z.im / 6 + 1, Or.inr (by omega), Or.inr (by omega)⟩

/-- Infinitude of elements of norm $-6$ in $\mathbb{Z}[\sqrt{d}]$ when $d \equiv 2 \pmod{4}$ is
squarefree and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are solvable in $\mathbb{Z}$. -/
theorem infinite_norm_eq_neg_six {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    {z : ℤ√d | z.norm = -6}.Infinite := by
  rcases exists_norm_eq_iff.mpr h_six with ⟨w₆, hw₆⟩
  rcases exists_norm_eq_iff.mpr h_neg_one with ⟨w₁, hw₁⟩
  let w : ℤ√d := w₆ * w₁
  have hw_norm : w.norm = -6 := by rw [Zsqrtd.norm_mul, hw₆, hw₁]; ring
  have hU := infinite_norm_eq_one hd_mod hd_sf h_neg_one
  refine Set.infinite_of_injOn_mapsTo (f := fun u : ℤ√d ↦ w * u) ?_ ?_ hU
  · intro u₁ _ u₂ _ heq
    exact mul_left_cancel_of_norm_ne_zero (by omega : w.norm ≠ 0) heq
  · intro u hu
    have hu_norm : u.norm = 1 := hu
    change (w * u).norm = -6
    rw [Zsqrtd.norm_mul, hw_norm, hu_norm, mul_one]

/-! ### Bundled five-part Pell-norm characterization -/

/-- For any squarefree integer $d \equiv 2 \pmod{4}$ such that $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$ are solvable in integers, the ring $\mathbb{Z}[\sqrt{d}]$ satisfies:
1. every norm-$1$ element has the form $(6 a_1 \pm 1, 6 b_1)$ and there are infinitely many;
2. every norm-$(-1)$ element has the form $(6 a \pm 3, 6 b \pm 1)$ and there are infinitely many;
3. $d \equiv 10 \pmod{48}$;
4. every norm-$6$ element has the form $(12 M \pm 4, 6 N \pm 1)$ and there are infinitely many;
5. every norm-$(-6)$ element has the form $(12 M \pm 2, 6 N \pm 1)$ and there are infinitely
   many. -/
theorem pell_norm_congruences_and_infinitude {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    ((∀ z : ℤ√d, z.norm = 1 →
        ∃ a₁ b₁ : ℤ, (z.re = 6 * a₁ + 1 ∨ z.re = 6 * a₁ - 1) ∧ z.im = 6 * b₁) ∧
      {z : ℤ√d | z.norm = 1}.Infinite) ∧
    ((∀ z : ℤ√d, z.norm = -1 →
        ∃ a b : ℤ, (z.re = 6 * a + 3 ∨ z.re = 6 * a - 3) ∧
          (z.im = 6 * b + 1 ∨ z.im = 6 * b - 1)) ∧
      {z : ℤ√d | z.norm = -1}.Infinite) ∧
    d % 48 = 10 ∧
    ((∀ z : ℤ√d, z.norm = 6 →
        ∃ M N : ℤ, (z.re = 12 * M + 4 ∨ z.re = 12 * M - 4) ∧
          (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1)) ∧
      {z : ℤ√d | z.norm = 6}.Infinite) ∧
    ((∀ z : ℤ√d, z.norm = -6 →
        ∃ M N : ℤ, (z.re = 12 * M + 2 ∨ z.re = 12 * M - 2) ∧
          (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1)) ∧
      {z : ℤ√d | z.norm = -6}.Infinite) :=
  ⟨⟨norm_eq_one_iff_exists hd_mod hd_sf h_neg_one h_six,
      infinite_norm_eq_one hd_mod hd_sf h_neg_one⟩,
    ⟨norm_eq_neg_one_iff_exists hd_mod hd_sf h_neg_one h_six,
      infinite_norm_eq_neg_one hd_mod hd_sf h_neg_one h_six⟩,
    mod_forty_eight_eq_ten hd_mod hd_sf h_neg_one h_six,
    ⟨norm_eq_six_iff_exists hd_mod hd_sf h_neg_one h_six,
      infinite_norm_eq_six hd_mod hd_sf h_neg_one h_six⟩,
    ⟨norm_eq_neg_six_iff_exists hd_mod hd_sf h_neg_one h_six,
      infinite_norm_eq_neg_six hd_mod hd_sf h_neg_one h_six⟩⟩

/-! ### Nonexistence of elements of norm $\pm 2$ -/

private lemma sq_mod_sixteen_of_even {x : ℤ} (hx : x % 2 = 0) :
    (x ^ 2) % 16 = 0 ∨ (x ^ 2) % 16 = 4 := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : ℤ, x = 2 * x₀ := ⟨x / 2, by omega⟩
  have hcases : x₀ % 2 = 0 ∨ x₀ % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x₀ = 2 * q := ⟨x₀ / 2, by omega⟩
    have hsq : (2 * (2 * q)) ^ 2 = 16 * q ^ 2 := by ring
    exact Or.inl (by omega)
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x₀ = 2 * q + 1 := ⟨x₀ / 2, by omega⟩
    have hsq : (2 * (2 * q + 1)) ^ 2 = 16 * (q ^ 2 + q) + 4 := by ring
    exact Or.inr (by omega)

/-- If $d \equiv 2 \pmod{4}$ is squarefree and $\mathbb{Z}[\sqrt{d}]$ contains elements of norm
$-1$ and norm $6$, then $\mathbb{Z}[\sqrt{d}]$ contains no element of norm $2$ or $-2$. -/
theorem not_exists_norm_eq_two_or_neg_two {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ z : ℤ√d, z.norm = -1) (h_six : ∃ z : ℤ√d, z.norm = 6) :
    ¬ ∃ z : ℤ√d, z.norm = 2 ∨ z.norm = -2 := by
  have hd48 : d % 48 = 10 :=
    mod_forty_eight_eq_ten hd_mod hd_sf (exists_norm_eq_iff.mp h_neg_one)
      (exists_norm_eq_iff.mp h_six)
  rintro ⟨z, hz⟩
  set x := z.re
  set y := z.im
  have hz_eq : x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2 := by
    simpa [norm_eq_sq_sub_mul_sq, x, y] using hz
  have hpar : x % 2 = 0 ∧ y % 2 = 1 := by
    rcases hz_eq with hp2 | hm2
    · rcases mod_four_parities_of_sub_eq hd_mod hp2 with
        ⟨_, _, hk⟩ | ⟨hx0, hy1, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega
    · rcases mod_four_parities_of_sub_eq hd_mod hm2 with
        ⟨_, _, hk⟩ | ⟨hx0, hy1, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega
  have hre16 : (x ^ 2) % 16 = 0 ∨ (x ^ 2) % 16 = 4 := sq_mod_sixteen_of_even hpar.1
  have him8 : (y ^ 2) % 8 = 1 := sq_mod_eight_of_odd hpar.2
  obtain ⟨qy, hqy⟩ : ∃ qy : ℤ, y ^ 2 = 8 * qy + 1 := ⟨y ^ 2 / 8, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ qd : ℤ, d = 16 * qd + 10 := ⟨d / 16, by omega⟩
  have hdim16 : (d * y ^ 2) % 16 = 10 := by
    have hexp : d * y ^ 2 = 16 * (8 * qd * qy + qd + 5 * qy) + 10 := by
      calc d * y ^ 2 = d * (8 * qy + 1) := by rw [hqy]
        _ = (16 * qd + 10) * (8 * qy + 1) := by rw [hqd]
        _ = 16 * (8 * qd * qy + qd + 5 * qy) + 10 := by ring
    omega
  rcases hre16 with h0 | h4 <;> rcases hz_eq with hp2 | hm2 <;> omega

/-- Coordinate formulation of `not_exists_norm_eq_two_or_neg_two`: under $d \equiv 2 \pmod{4}$
squarefree and solvability of $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$, neither $x^2 - d y^2 = 2$
nor $x^2 - d y^2 = -2$ has an integer solution. -/
theorem not_exists_pell_two_or_neg_two {d : ℤ} (hd_mod : d % 4 = 2) (hd_sf : Squarefree d)
    (h_neg_one : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (h_six : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 2 ∨ x ^ 2 - d * y ^ 2 = -2 := by
  rintro ⟨x, y, hxy | hxy⟩
  · exact not_exists_norm_eq_two_or_neg_two hd_mod hd_sf
      (exists_norm_eq_iff.mpr h_neg_one) (exists_norm_eq_iff.mpr h_six)
      ⟨⟨x, y⟩, Or.inl (by simpa [norm_eq_sq_sub_mul_sq] using hxy)⟩
  · exact not_exists_norm_eq_two_or_neg_two hd_mod hd_sf
      (exists_norm_eq_iff.mpr h_neg_one) (exists_norm_eq_iff.mpr h_six)
      ⟨⟨x, y⟩, Or.inr (by simpa [norm_eq_sq_sub_mul_sq] using hxy)⟩

/-! ### Intended-domain non-vacuity witnesses -/

private lemma squarefree_int_two_mul_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    Squarefree (2 * (p : ℤ)) := by
  have hsf_nat : Squarefree (2 * p) := by
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, Nat.squarefree_two, hp.prime.squarefree⟩
    exact (Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm
  exact_mod_cast Int.squarefree_natCast.mpr hsf_nat

/-- Intended-domain witness for $d = 10$ ($l = 0$): $10 \equiv 2 \pmod{4}$ is squarefree,
$3^2 - 10 \cdot 1^2 = -1$, and $4^2 - 10 \cdot 1^2 = 6$. -/
theorem witness_d_eq_10 :
    (10 : ℤ) % 4 = 2 ∧ Squarefree (10 : ℤ) ∧
      (∃ x y : ℤ, x ^ 2 - 10 * y ^ 2 = -1) ∧ (∃ x y : ℤ, x ^ 2 - 10 * y ^ 2 = 6) := by
  refine ⟨by norm_num, ?_, ⟨3, 1, by norm_num⟩, ⟨4, 1, by norm_num⟩⟩
  simpa using squarefree_int_two_mul_odd_prime (p := 5) (by norm_num) (by norm_num)

/-- Intended-domain witness for $d = 58$ ($l = 1$): $58 \equiv 2 \pmod{4}$ is squarefree,
$99^2 - 58 \cdot 13^2 = -1$, and $8^2 - 58 \cdot 1^2 = 6$. -/
theorem witness_d_eq_58 :
    (58 : ℤ) % 4 = 2 ∧ Squarefree (58 : ℤ) ∧
      (∃ x y : ℤ, x ^ 2 - 58 * y ^ 2 = -1) ∧ (∃ x y : ℤ, x ^ 2 - 58 * y ^ 2 = 6) := by
  refine ⟨by norm_num, ?_, ⟨99, 13, by norm_num⟩, ⟨8, 1, by norm_num⟩⟩
  simpa using squarefree_int_two_mul_odd_prime (p := 29) (by norm_num) (by norm_num)

/-- Intended-domain witness for $d = 106$ ($l = 2$): $106 \equiv 2 \pmod{4}$ is squarefree,
$4005^2 - 106 \cdot 389^2 = -1$, and $1184^2 - 106 \cdot 115^2 = 6$. -/
theorem witness_d_eq_106 :
    (106 : ℤ) % 4 = 2 ∧ Squarefree (106 : ℤ) ∧
      (∃ x y : ℤ, x ^ 2 - 106 * y ^ 2 = -1) ∧ (∃ x y : ℤ, x ^ 2 - 106 * y ^ 2 = 6) := by
  refine ⟨by norm_num, ?_, ⟨4005, 389, by norm_num⟩, ⟨1184, 115, by norm_num⟩⟩
  simpa using squarefree_int_two_mul_odd_prime (p := 53) (by norm_num) (by norm_num)

/-- Intended-domain witness for $d = 202$ ($l = 4$): $202 \equiv 2 \pmod{4}$ is squarefree,
$3141^2 - 202 \cdot 221^2 = -1$, and $668^2 - 202 \cdot 47^2 = 6$. -/
theorem witness_d_eq_202 :
    (202 : ℤ) % 4 = 2 ∧ Squarefree (202 : ℤ) ∧
      (∃ x y : ℤ, x ^ 2 - 202 * y ^ 2 = -1) ∧ (∃ x y : ℤ, x ^ 2 - 202 * y ^ 2 = 6) := by
  refine ⟨by norm_num, ?_, ⟨3141, 221, by norm_num⟩, ⟨668, 47, by norm_num⟩⟩
  simpa using squarefree_int_two_mul_odd_prime (p := 101) (by norm_num) (by norm_num)

/-- Intended-domain witness for $d = 298$ ($l = 6$): $298 \equiv 2 \pmod{4}$ is squarefree,
$409557^2 - 298 \cdot 23725^2 = -1$, and $328^2 - 298 \cdot 19^2 = 6$. -/
theorem witness_d_eq_298 :
    (298 : ℤ) % 4 = 2 ∧ Squarefree (298 : ℤ) ∧
      (∃ x y : ℤ, x ^ 2 - 298 * y ^ 2 = -1) ∧ (∃ x y : ℤ, x ^ 2 - 298 * y ^ 2 = 6) := by
  refine ⟨by norm_num, ?_, ⟨409557, 23725, by norm_num⟩, ⟨328, 19, by norm_num⟩⟩
  simpa using squarefree_int_two_mul_odd_prime (p := 149) (by norm_num) (by norm_num)

end Papers.arxiv_2211_05010
