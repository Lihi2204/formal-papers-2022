module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noble Mushtak, Daniel Lemire, "Fast Number
   Parsing Without Fallback", arXiv:2212.06644 (v1), https://arxiv.org/abs/2212.06644, DOI:
   https://doi.org/10.1002/spe.3198. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06644.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Continued-Fraction Convergents and Rescaling for Number Parsing

Lean 4 formalization of Sections 3 and 4 (continued-fraction convergents, Legendre's theorem
for unreduced integer fractions, rescaling modulo $2^{137}$, and the Euclidean convergent
denominator checker) of Noble Mushtak and Daniel Lemire, *Fast Number Parsing Without Fallback*
(`arXiv:2212.06644`, `shortfastfloat.tex`).

All declarations live in `namespace Papers.arxiv_2212_06644`, recalling reusable theorems from
`PaperLib.Algebra.ContinuedFractions.RationalConvergent` and proving the rational-division
form of Lemma 2 as well as soundness and completeness of `noFallbackConvergentCheck`.

## Main declarations

* `exists_convergent_eq_div_of_abs_sub_lt`, `exists_convs_eq_div_of_abs_sub_lt`:
  Legendre's rational-approximation theorem for arbitrary unreduced fractions `p / q` with `0 < q`.
* `cast_convs_of_rat`, `convs_of_rat_eq_convergent`: translation between rational
  continued-fraction convergents `(GenContFract.of q).convs n` and real convergents.
* `exists_convs_of_emod_ge`, `exists_convs_real_floor_of_emod_ge`,
  `exists_convs_of_emod_two_pow_ge`, `exists_convs_real_floor_of_emod_two_pow_ge`:
  general and `2 ^ 137`-specialized convergent characterizations for modular residue triggers.
* `mul_ediv_gcd_emod`, `sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge`, `sub_le_mul_ediv_gcd_emod_of_ge`,
  `mul_ediv_gcd_emod_two_pow`, `mul_ediv_gcd_emod_two_pow_rat`,
  `sub_ediv_gcd_le_mul_ediv_gcd_emod`, `two_pow_sub_le_mul_ediv_gcd_emod`:
  exact integer and rational modular rescaling identities and lower bounds under division by
  `gcd v (1 + (a * v) / 2 ^ 137)`.
* `exists_pos_lt_emod_ge_iff`, `exists_pos_lt_emod_ge_iff_convs_den`,
  `exists_pos_lt_two_pow_emod_ge_iff`, `exists_pos_lt_two_pow_emod_ge_iff_convs_den`,
  `exists_pos_lt_two_pow_emod_ge_witness`:
  equivalence between the existence of a triggering `0 < v < 2 ^ 64` and a simplified convergent
  denominator `q' < 2 ^ 64` of `t / 2 ^ 137`, together with a nontrivial gcd witness.
* `noFallbackConvergentCheck_zero`, `noFallbackConvergentCheck_eq_true_iff_convs`,
  `noFallbackConvergentCheck_eq_true_iff`, `emod_lt_of_noFallbackConvergentCheck`,
  `fallback_witness_example`:
  soundness, completeness, and joint non-vacuity witness for `noFallbackConvergentCheck`.

## Source correspondence

In `shortfastfloat.tex`:
* Section 3, `\label{theorem:legendre}` (lines 258–262):
  `exists_convs_eq_div_of_abs_sub_lt`, `exists_convergent_eq_div_of_abs_sub_lt`.
* Section 4, `\label{lemma:convergent}` (lines 285–288):
  `exists_convs_of_emod_two_pow_ge`, `exists_convs_real_floor_of_emod_two_pow_ge`
  (generalized via `exists_convs_of_emod_ge` and `exists_convs_real_floor_of_emod_ge`).
* Section 4, `\label{lemma:rescale}` (lines 328–335) and lines 347–357:
  `mul_ediv_gcd_emod_two_pow`, `mul_ediv_gcd_emod_two_pow_rat`,
  `sub_ediv_gcd_le_mul_ediv_gcd_emod`, `two_pow_sub_le_mul_ediv_gcd_emod`
  (generalized via `mul_ediv_gcd_emod`, `sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge`,
  `sub_le_mul_ediv_gcd_emod_of_ge`).
* Section 4, `\label{proposition:final}` (lines 361–367):
  `exists_pos_lt_two_pow_emod_ge_iff`, `exists_pos_lt_two_pow_emod_ge_iff_convs_den`,
  `exists_pos_lt_two_pow_emod_ge_witness` (generalized via `exists_pos_lt_emod_ge_iff` and
  `exists_pos_lt_emod_ge_iff_convs_den`).
* Sections 3–4 (lines 234–252, 369–373): `noFallbackConvergentCheck_zero`,
  `noFallbackConvergentCheck_eq_true_iff_convs`, `noFallbackConvergentCheck_eq_true_iff`,
  `emod_lt_of_noFallbackConvergentCheck`, `fallback_witness_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_06644

open GenContFract

/-! ### Section 3 & Section 4 Recalls (`RationalConvergent`) -/

/-- If `p / q` with `q > 0` satisfies `|p / q - x| < 1 / (2 * q ^ 2)`, then `(p : ℚ) / q` equals
`x.convergent n` for some `n : ℕ`. Here `p` and `q` need not be coprime. -/
theorem exists_convergent_eq_div_of_abs_sub_lt {p q : ℤ} (hq : 0 < q) {x : ℝ}
    (h : |(p : ℝ) / q - x| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ n : ℕ, x.convergent n = (p : ℚ) / q :=
  Real.exists_convergent_eq_div_of_abs_sub_lt hq h

/-- If `p / q` with `q > 0` satisfies `|p / q - x| < 1 / (2 * q ^ 2)`, then `p / q` equals
`(GenContFract.of x).convs n` for some `n : ℕ`. Here `p` and `q` need not be coprime. -/
theorem exists_convs_eq_div_of_abs_sub_lt {p q : ℤ} (hq : 0 < q) {x : ℝ}
    (h : |(p : ℝ) / q - x| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ n : ℕ, (GenContFract.of x).convs n = (p : ℝ) / q :=
  Real.exists_convs_eq_div_of_abs_sub_lt hq h

/-- The `n`-th convergent of `GenContFract.of q` over `ℚ` casts to the `n`-th convergent of
`GenContFract.of (q : ℝ)` over `ℝ`. -/
theorem cast_convs_of_rat (q : ℚ) (n : ℕ) :
    (((GenContFract.of q).convs n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).convs n :=
  GenContFract.cast_convs_of_rat q n

/-- The `n`-th convergent of `GenContFract.of q` over `ℚ` equals `(q : ℝ).convergent n`. -/
theorem convs_of_rat_eq_convergent (q : ℚ) (n : ℕ) :
    (GenContFract.of q).convs n = (q : ℝ).convergent n :=
  GenContFract.convs_of_rat_eq_convergent q n

/-- General modular convergent theorem: if `0 < v ≤ B`, `2 * v * B < M`, and
`(t * v) % M ≥ M - B`, then `(1 + (t * v) / M) / v` is a rational continued-fraction convergent
of `(t : ℚ) / M`. -/
theorem exists_convs_of_emod_ge {t v M B : ℤ}
    (hv_pos : 0 < v) (hB : v ≤ B) (hM : 2 * v * B < M)
    (hmod : (t * v) % M ≥ M - B) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℚ) / M)).convs k =
        ((1 + (t * v) / M : ℤ) : ℚ) / v :=
  GenContFract.exists_convs_of_emod_ge hv_pos hB hM hmod

/-- Real-valued floor variant of `exists_convs_of_emod_ge`: if `0 < v ≤ B`,
`2 * v * B < M`, and `(t * v) % M ≥ M - B`, then `(1 + ⌊(t * v : ℝ) / M⌋) / v` is a convergent of
`GenContFract.of ((t : ℝ) / M)`. -/
theorem exists_convs_real_floor_of_emod_ge {t v M B : ℤ}
    (hv_pos : 0 < v) (hB : v ≤ B) (hM : 2 * v * B < M)
    (hmod : (t * v) % M ≥ M - B) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℝ) / M)).convs k =
        ((1 + ⌊(t * v : ℝ) / M⌋ : ℤ) : ℝ) / v :=
  GenContFract.exists_convs_real_floor_of_emod_ge hv_pos hB hM hmod

/-- If `0 < v < 2 ^ 64` and `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`, then
`(1 + (t * v) / 2 ^ 137) / v` is a rational continued-fraction convergent of `t / 2 ^ 137`. -/
theorem exists_convs_of_emod_two_pow_ge {t v : ℤ}
    (hv_pos : 0 < v) (hv_lt : v < 2 ^ 64)
    (hmod : (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k =
        ((1 + (t * v) / 2 ^ 137 : ℤ) : ℚ) / v :=
  GenContFract.exists_convs_of_emod_two_pow_ge hv_pos hv_lt hmod

/-- Real-valued floor variant of `exists_convs_of_emod_two_pow_ge`:
if `0 < v < 2 ^ 64` and `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`, then
`(1 + ⌊(t * v : ℝ) / 2 ^ 137⌋) / v` is a convergent of `GenContFract.of ((t : ℝ) / 2 ^ 137)`. -/
theorem exists_convs_real_floor_of_emod_two_pow_ge {t v : ℤ}
    (hv_pos : 0 < v) (hv_lt : v < 2 ^ 64)
    (hmod : (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℝ) / 2 ^ 137)).convs k =
        ((1 + ⌊(t * v : ℝ) / 2 ^ 137⌋ : ℤ) : ℝ) / v :=
  GenContFract.exists_convs_real_floor_of_emod_two_pow_ge hv_pos hv_lt hmod

/-- General modular rescaling identity modulo `M > 0`: dividing `v` by
`d = gcd(v, 1 + (a * v) / M)` satisfies
`(a * (v / d)) % M = M + ((a * v) % M - M) / d`. -/
theorem mul_ediv_gcd_emod {M : ℤ} (hM : 0 < M) (a v : ℤ) :
    (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M =
      M + ((a * v) % M - M) / (Int.gcd v (1 + (a * v) / M) : ℤ) :=
  Int.mul_ediv_gcd_emod hM a v

/-- Quantitative modular rescaling lower bound modulo `M > 0`: if `(a * v) % M ≥ M - B`, then
`(a * (v / d)) % M ≥ M - B / d` where `d = gcd(v, 1 + (a * v) / M)`. -/
theorem sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge {M B : ℤ} (hM : 0 < M) {a v : ℤ}
    (hmod : (a * v) % M ≥ M - B) :
    M - B / (Int.gcd v (1 + (a * v) / M) : ℤ) ≤
      (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M :=
  Int.sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge hM hmod

/-- Threshold preservation under gcd rescaling modulo `M > 0`: if `(a * v) % M ≥ M - B` with
`0 ≤ B`, then `(a * (v / d)) % M ≥ M - B` where `d = gcd(v, 1 + (a * v) / M)`. -/
theorem sub_le_mul_ediv_gcd_emod_of_ge {M B : ℤ} (hM : 0 < M) (hB : 0 ≤ B) {a v : ℤ}
    (hmod : (a * v) % M ≥ M - B) :
    M - B ≤ (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M :=
  Int.sub_le_mul_ediv_gcd_emod_of_ge hM hB hmod

/-- Rescaling identity modulo `2 ^ 137`: dividing `v` by `d = gcd(v, 1 + (a * v) / 2 ^ 137)`
satisfies `(a * (v / d)) % 2 ^ 137 = 2 ^ 137 + ((a * v) % 2 ^ 137 - 2 ^ 137) / d`. -/
theorem mul_ediv_gcd_emod_two_pow (a v : ℤ) :
    (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 =
      2 ^ 137 + ((a * v) % 2 ^ 137 - 2 ^ 137) /
        (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ) :=
  Int.mul_ediv_gcd_emod_two_pow a v

/-- Exact rational-division form of Lemma 2: casting the integer rescaling identity to `ℚ`
replaces integer division by exact rational division since `gcd(v, 1 + (a * v) / 2 ^ 137)` divides
`(a * v) % 2 ^ 137 - 2 ^ 137`. -/
theorem mul_ediv_gcd_emod_two_pow_rat (a v : ℤ) :
    (((a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 : ℤ) : ℚ) =
      2 ^ 137 + (((a * v) % 2 ^ 137 - 2 ^ 137 : ℤ) : ℚ) /
        (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ) := by
  set n : ℤ := 1 + (a * v) / 2 ^ 137
  set d : ℤ := (Int.gcd v n : ℤ)
  set m : ℤ := (a * v) % 2 ^ 137 - 2 ^ 137
  have hd_pos : 0 < d := by
    refine Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h => ?_)
    rw [Int.gcd_eq_zero_iff] at h
    have hv0 : v = 0 := h.1
    have hn0 : n = 0 := h.2
    simp only [n, hv0, mul_zero, Int.zero_ediv, add_zero] at hn0
    omega
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
  have hdv : d ∣ v := Int.gcd_dvd_left v n
  have hdn : d ∣ n := Int.gcd_dvd_right v n
  have hm_eq : m = a * v - 2 ^ 137 * n := by
    have h0 := Int.mul_ediv_add_emod (a * v) (2 ^ 137)
    linarith [h0]
  have hdm : d ∣ m := by
    rw [hm_eq]
    exact dvd_sub (dvd_mul_of_dvd_right hdv a) (dvd_mul_of_dvd_right hdn (2 ^ 137))
  have hcast := congrArg (Int.cast : ℤ → ℚ) (mul_ediv_gcd_emod_two_pow a v)
  rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_div hdm hdQ] at hcast
  exact hcast

/-- Quantitative rescaling lower bound modulo `2 ^ 137`: if `(a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`,
then `(a * (v / d)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 / d` where
`d = gcd(v, 1 + (a * v) / 2 ^ 137)`. -/
theorem sub_ediv_gcd_le_mul_ediv_gcd_emod {a v : ℤ}
    (hmod : (a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    2 ^ 137 - 2 ^ 64 / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ) ≤
      (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 :=
  Int.sub_ediv_gcd_le_mul_ediv_gcd_emod hmod

/-- Rescaling preserves the threshold `2 ^ 137 - 2 ^ 64`: if `(a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`,
then `(a * (v / d)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` where `d = gcd(v, 1 + (a * v) / 2 ^ 137)`. -/
theorem two_pow_sub_le_mul_ediv_gcd_emod {a v : ℤ}
    (hmod : (a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    2 ^ 137 - 2 ^ 64 ≤
      (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 :=
  Int.two_pow_sub_le_mul_ediv_gcd_emod hmod

/-- General equivalence between the existence of `0 < v < B` with `(t * v) % M ≥ M - B` and a
simplified continued-fraction convergent `p' / q'` of `(t : ℚ) / M` with `0 < q' < B` and
`(t * q') % M ≥ M - B`, whenever `2 * v * B < M` holds for all `0 < v < B`. -/
theorem exists_pos_lt_emod_ge_iff (t : ℤ) {B M : ℤ} (hM : 0 < M) (hB : 0 ≤ B)
    (hBM : ∀ v : ℤ, 0 < v → v < B → 2 * v * B < M) :
    (∃ v : ℤ, 0 < v ∧ v < B ∧ (t * v) % M ≥ M - B) ↔
      ∃ p' q' : ℤ,
        (∃ k : ℕ, (GenContFract.of ((t : ℚ) / M)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < B ∧ (t * q') % M ≥ M - B :=
  GenContFract.exists_pos_lt_emod_ge_iff t hM hB hBM

/-- General convergent-denominator characterization: there exists `0 < v < B` with
`(t * v) % M ≥ M - B` if and only if some convergent of `GenContFract.of ((t : ℚ) / M)` has
reduced denominator `q' < B` satisfying `(t * q') % M ≥ M - B`, whenever `2 * v * B < M` for all
`0 < v < B`. -/
theorem exists_pos_lt_emod_ge_iff_convs_den (t : ℤ) {B M : ℤ} (hM : 0 < M) (hB : 0 ≤ B)
    (hBM : ∀ v : ℤ, 0 < v → v < B → 2 * v * B < M) :
    (∃ v : ℤ, 0 < v ∧ v < B ∧ (t * v) % M ≥ M - B) ↔
      ∃ k : ℕ,
        (((GenContFract.of ((t : ℚ) / M)).convs k).den : ℤ) < B ∧
        (t * ((GenContFract.of ((t : ℚ) / M)).convs k).den) % M ≥ M - B :=
  GenContFract.exists_pos_lt_emod_ge_iff_convs_den t hM hB hBM

/-- There exists `0 < v < 2 ^ 64` with `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` if and only if
there is a simplified continued-fraction convergent `p' / q'` of `(t : ℚ) / 2 ^ 137` with
`0 < q' < 2 ^ 64` and `(t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem exists_pos_lt_two_pow_emod_ge_iff (t : ℤ) :
    (∃ v : ℤ, 0 < v ∧ v < 2 ^ 64 ∧ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) ↔
      ∃ p' q' : ℤ,
        (∃ k : ℕ, (GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < 2 ^ 64 ∧ (t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 :=
  GenContFract.exists_pos_lt_two_pow_emod_ge_iff t

/-- Convergent-denominator characterization: there exists `0 < v < 2 ^ 64` with
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` if and only if some convergent of
`GenContFract.of ((t : ℚ) / 2 ^ 137)` has reduced denominator `q' < 2 ^ 64` satisfying
`(t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem exists_pos_lt_two_pow_emod_ge_iff_convs_den (t : ℤ) :
    (∃ v : ℤ, 0 < v ∧ v < 2 ^ 64 ∧ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) ↔
      ∃ k : ℕ,
        ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den < 2 ^ 64 ∧
        (t * ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den) % 2 ^ 137 ≥
          2 ^ 137 - 2 ^ 64 :=
  GenContFract.exists_pos_lt_two_pow_emod_ge_iff_convs_den t

/-- Non-vacuity and nontrivial gcd rescaling witness for `exists_pos_lt_two_pow_emod_ge_iff`:
at `t = (2 ^ 130 : ℤ) / 5` and `v = 5 * 2 ^ 61`, we have `0 < v < 2 ^ 64`,
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` with nontrivial common factor
`gcd(v, 1 + (t * v) / 2 ^ 137) = 2 ^ 54`, and a simplified convergent of `t / 2 ^ 137` with
denominator `< 2 ^ 64` realizing the residue bound. -/
theorem exists_pos_lt_two_pow_emod_ge_witness :
    (0 : ℤ) < 5 * 2 ^ 61 ∧ (5 * 2 ^ 61 : ℤ) < 2 ^ 64 ∧
      (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 ∧
      Int.gcd (5 * 2 ^ 61) (1 + (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) / 2 ^ 137) = 2 ^ 54 ∧
      ∃ k : ℕ,
        (((GenContFract.of ((((2 ^ 130 : ℤ) / 5 : ℤ) : ℚ) / 2 ^ 137)).convs k).den : ℤ) <
          2 ^ 64 ∧
        (((2 ^ 130 : ℤ) / 5) *
          ((GenContFract.of ((((2 ^ 130 : ℤ) / 5 : ℤ) : ℚ) / 2 ^ 137)).convs k).den) %
            2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 :=
  GenContFract.exists_pos_lt_two_pow_emod_ge_witness

/-! ### Executable Euclidean Convergent Checker Soundness & Completeness -/

/-- `noFallbackConvergentCheck` accepts `0`. -/
@[simp, grind =]
theorem noFallbackConvergentCheck_zero : noFallbackConvergentCheck 0 = true := by
  rw [noFallbackConvergentCheck_def, noFallbackConvergentLoop_succ]
  have h1 : ¬ (2 ^ 64 : ℕ) ≤ 1 := by norm_num
  have h2 : ¬ (2 ^ 137 - 2 ^ 64 : ℕ) ≤ 0 := by norm_num
  have h3 : (0 : ℕ) % 2 ^ 137 = 0 := by norm_num
  simp only [h1, h2, h3, Nat.zero_mul, ↓reduceIte]

private theorem contsAux_of_rat_map (q : ℚ) (n : ℕ) :
    ((GenContFract.of q).contsAux n).map (Rat.cast : ℚ → ℝ) =
      (GenContFract.of (q : ℝ)).contsAux n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [zeroth_contAux_eq_one_zero, Pair.map]
    | 1 => simp [first_contAux_eq_h_one, of_h_eq_floor, Pair.map]
    | n + 2 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hcoe := GenContFract.coe_of_rat_eq (K := ℝ) (v := (q : ℝ)) (q := q) rfl
      have hs : (((GenContFract.of q).s.get? n).map (Pair.map (Rat.cast : ℚ → ℝ)) :
          Option (Pair ℝ)) = (GenContFract.of (q : ℝ)).s.get? n := by
        rw [← hcoe]
        simp [Stream'.Seq.map_get?]
      cases hsq : (GenContFract.of q).s.get? n with
      | none =>
        rw [hsq, Option.map_none] at hs
        rw [contsAux, hsq, contsAux, ← hs, h1]
      | some gp =>
        rw [hsq, Option.map_some] at hs
        have hrec_q := contsAux_recurrence hsq rfl rfl
        have hrec_r := contsAux_recurrence hs.symm rfl rfl
        rw [hrec_q, hrec_r, ← h0, ← h1]
        cases (GenContFract.of q).contsAux n with
        | mk a₀ b₀ =>
          cases (GenContFract.of q).contsAux (n + 1) with
          | mk a₁ b₁ =>
            simp [Pair.map]

private theorem dens_of_rat_cast (q : ℚ) (n : ℕ) :
    (((GenContFract.of q).dens n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).dens n := by
  have h := congrArg Pair.b (contsAux_of_rat_map q (n + 1))
  simpa [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, Pair.map] using h

private theorem den_convs_of_rat (q : ℚ) (n : ℕ) :
    (((GenContFract.of q).convs n).den : ℚ) = (GenContFract.of q).dens n := by
  refine Rat.cast_injective (α := ℝ) ?_
  rw [Rat.cast_natCast, convs_of_rat_eq_convergent, Real.den_convergent, dens_of_rat_cast]

private theorem intFractPair_of_nat_div (n : ℕ) {d : ℕ} (hd : 0 < d) :
    IntFractPair.of ((n : ℚ) / d) = ⟨((n / d : ℕ) : ℤ), ((n % d : ℕ) : ℚ) / d⟩ := by
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hdivQ : (n : ℚ) / d = ((n / d : ℕ) : ℚ) + ((n % d : ℕ) : ℚ) / d := by
    have hnat : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hrat : (n : ℚ) = (d : ℚ) * ((n / d : ℕ) : ℚ) + ((n % d : ℕ) : ℚ) := by
      exact_mod_cast hnat
    field_simp [hdQ.ne']
    linarith
  have hfrac_nonneg : (0 : ℚ) ≤ ((n % d : ℕ) : ℚ) / d := by positivity
  have hfrac_lt : ((n % d : ℕ) : ℚ) / d < 1 :=
    (div_lt_one hdQ).mpr (Nat.cast_lt.mpr (Nat.mod_lt n hd))
  have hfl : ⌊(n : ℚ) / d⌋ = ((n / d : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, hdivQ]
    constructor <;> linarith
  have hfr : Int.fract ((n : ℚ) / d) = ((n % d : ℕ) : ℚ) / d := by
    rw [Int.fract, hfl, Int.cast_natCast, hdivQ, add_sub_cancel_left]
  simp [IntFractPair.of, hfl, hfr]

private theorem two_pow_64_le_fib_94 : 2 ^ 64 ≤ Nat.fib 94 := by
  decide

private theorem of_den_le_of_le (q : ℚ) {k j : ℕ} (hkj : k ≤ j) :
    (GenContFract.of q).dens k ≤ (GenContFract.of q).dens j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction m with
  | zero => simp
  | succ m ih =>
    exact (ih (Nat.le_add_right k m)).trans (GenContFract.of_den_mono (v := q) (n := k + m))

private theorem convs_eq_of_terminatedAt_of_le (q : ℚ) {k j : ℕ}
    (ht : (GenContFract.of q).TerminatedAt k) (hkj : k ≤ j) :
    (GenContFract.of q).convs j = (GenContFract.of q).convs k := by
  rw [conv_eq_num_div_den, conv_eq_num_div_den,
    nums_stable_of_terminated hkj ht, dens_stable_of_terminated hkj ht]

private theorem noFallbackConvergentLoop_spec :
    ∀ (fuel k t n d qPrev qCurr : ℕ),
      k ≤ 93 →
      94 ≤ k + fuel →
      0 < d →
      IntFractPair.stream ((t : ℚ) / 2 ^ 137) k =
        some ⟨(n / d : ℕ), ((n % d : ℕ) : ℚ) / d⟩ →
      ((GenContFract.of ((t : ℚ) / 2 ^ 137)).contsAux k).b = (qPrev : ℚ) →
      ((GenContFract.of ((t : ℚ) / 2 ^ 137)).contsAux (k + 1)).b = (qCurr : ℚ) →
      Nat.fib k ≤ qPrev →
      Nat.fib (k + 1) ≤ qCurr →
      (noFallbackConvergentLoop fuel t (2 ^ 137) n d qPrev qCurr = true ↔
        ∀ j : ℕ, k ≤ j →
          ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs j).den < 2 ^ 64 →
          ((t : ℤ) * ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs j).den) % 2 ^ 137 <
            2 ^ 137 - 2 ^ 64) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ _ _ _ _ hk hfuel
    omega
  | succ fuel ih =>
    intro k t n d qPrev qCurr hk hfuel hd hstream hprev hcurr hfib0 hfib1
    set q : ℚ := (t : ℚ) / 2 ^ 137
    have hden_k : (GenContFract.of q).dens k = qCurr := by
      rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hcurr]
    have hconv_den_k : ((GenContFract.of q).convs k).den = qCurr := by
      have h0 : (((GenContFract.of q).convs k).den : ℚ) = (qCurr : ℚ) := by
        rw [den_convs_of_rat, hden_k]
      exact_mod_cast h0
    rw [noFallbackConvergentLoop_succ]
    by_cases hq_ge : 2 ^ 64 ≤ qCurr
    · simp only [hq_ge, ↓reduceIte, true_iff]
      intro j hkj hden_lt
      have hmono : (qCurr : ℚ) ≤ (GenContFract.of q).dens j := by
        rw [← hden_k]
        exact of_den_le_of_le q hkj
      have hden_ge : qCurr ≤ ((GenContFract.of q).convs j).den := by
        have h1 : (qCurr : ℚ) ≤ (((GenContFract.of q).convs j).den : ℚ) := by
          rw [den_convs_of_rat]
          exact hmono
        exact_mod_cast h1
      omega
    · simp only [hq_ge, ↓reduceIte]
      have hq_lt : qCurr < 2 ^ 64 := Nat.lt_of_not_ge hq_ge
      have hk_lt_93 : k < 93 := by
        by_contra hnot
        have hk_eq : k = 93 := by omega
        subst hk_eq
        have := two_pow_64_le_fib_94.trans hfib1
        omega
      have hsub_cast : ((2 ^ 137 - 2 ^ 64 : ℕ) : ℤ) = 2 ^ 137 - 2 ^ 64 := by norm_num
      by_cases hmod_ge : 2 ^ 137 - 2 ^ 64 ≤ (t * qCurr) % 2 ^ 137
      · simp only [hmod_ge, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        refine ⟨k, le_rfl, ?_, ?_⟩
        · rw [hconv_den_k]
          exact hq_lt
        · rw [hconv_den_k]
          have hmodZ : ((2 ^ 137 - 2 ^ 64 : ℕ) : ℤ) ≤ ((t : ℤ) * qCurr) % 2 ^ 137 := by
            exact_mod_cast hmod_ge
          omega
      · simp only [hmod_ge, ↓reduceIte]
        have hmod_lt : ((t : ℤ) * qCurr) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64 := by
          have h0 : (t * qCurr) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64 := Nat.lt_of_not_ge hmod_ge
          have h1 : (((t * qCurr) % 2 ^ 137 : ℕ) : ℤ) < ((2 ^ 137 - 2 ^ 64 : ℕ) : ℤ) :=
            Int.ofNat_lt.mpr h0
          rw [hsub_cast] at h1
          exact_mod_cast h1
        by_cases hr0 : n % d = 0
        · simp only [hr0, ↓reduceIte, true_iff]
          have hfr0 : (⟨(n / d : ℕ), ((n % d : ℕ) : ℚ) / d⟩ : IntFractPair ℚ).fr = 0 := by
            simp [hr0]
          have hs_none : IntFractPair.stream q (k + 1) = none :=
            IntFractPair.stream_eq_none_of_fr_eq_zero hstream hfr0
          have ht : (GenContFract.of q).TerminatedAt k :=
            of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hs_none
          intro j hkj _
          have hj_eq : (GenContFract.of q).convs j = (GenContFract.of q).convs k :=
            convs_eq_of_terminatedAt_of_le q ht hkj
          rw [hj_eq, hconv_den_k]
          exact hmod_lt
        · simp only [hr0, ↓reduceIte]
          have hr_pos : 0 < n % d := Nat.pos_of_ne_zero hr0
          have hr_lt : n % d < d := Nat.mod_lt n hd
          have hdiv_ge : 1 ≤ d / (n % d) := Nat.div_pos hr_lt.le hr_pos
          have hfr_ne : (((n % d : ℕ) : ℚ) / d) ≠ 0 := by
            have h0 : (0 : ℚ) < (n % d : ℕ) := Nat.cast_pos.mpr hr_pos
            have h1 : (0 : ℚ) < d := Nat.cast_pos.mpr hd
            positivity
          have hstream_succ : IntFractPair.stream ((t : ℚ) / 2 ^ 137) (k + 1) =
              some ⟨((d / (n % d) : ℕ) : ℤ), ((d % (n % d) : ℕ) : ℚ) / ((n % d : ℕ) : ℚ)⟩ := by
            have h1 := IntFractPair.stream_succ_of_some hstream hfr_ne
            dsimp only at h1
            rw [h1, inv_div, intFractPair_of_nat_div d hr_pos]
          have hs_k : (GenContFract.of q).s.get? k =
              some ⟨1, ((d / (n % d) : ℕ) : ℤ)⟩ :=
            get?_of_eq_some_of_succ_get?_intFractPair_stream hstream_succ
          have hnext_b : ((GenContFract.of ((t : ℚ) / 2 ^ 137)).contsAux (k + 2)).b =
              (((d / (n % d)) * qCurr + qPrev : ℕ) : ℚ) := by
            change ((GenContFract.of q).contsAux (k + 2)).b = _
            rw [contsAux_recurrence hs_k rfl rfl]
            dsimp only [nextConts, nextDen]
            rw [hcurr, hprev, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
            ring
          have hfib2 : Nat.fib (k + 2) ≤ (d / (n % d)) * qCurr + qPrev := by
            rw [Nat.fib_add_two]
            have hmul : qCurr ≤ (d / (n % d)) * qCurr := Nat.le_mul_of_pos_left qCurr hdiv_ge
            omega
          have hih := ih (k + 1) t d (n % d) qCurr ((d / (n % d)) * qCurr + qPrev)
            (by omega) (by omega) hr_pos hstream_succ hcurr hnext_b hfib1 hfib2
          rw [hih]
          constructor
          · intro h j hkj hden_lt
            rcases eq_or_lt_of_le hkj with rfl | hk_lt_j
            · rw [hconv_den_k]
              exact hmod_lt
            · exact h j hk_lt_j hden_lt
          · intro h j hkj hden_lt
            exact h j (Nat.le_of_succ_le hkj) hden_lt

/-- `noFallbackConvergentCheck t = true` holds if and only if every convergent of
`GenContFract.of ((t : ℚ) / 2 ^ 137)` with denominator `< 2 ^ 64` has residue
`< 2 ^ 137 - 2 ^ 64` modulo `2 ^ 137`. -/
theorem noFallbackConvergentCheck_eq_true_iff_convs (t : ℕ) :
    noFallbackConvergentCheck t = true ↔
      ∀ k : ℕ, ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den < 2 ^ 64 →
        ((t : ℤ) * ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den) % 2 ^ 137 <
          2 ^ 137 - 2 ^ 64 := by
  rw [noFallbackConvergentCheck_def]
  have hstream0 : IntFractPair.stream ((t : ℚ) / 2 ^ 137) 0 =
      some ⟨(t / 2 ^ 137 : ℕ), ((t % 2 ^ 137 : ℕ) : ℚ) / (2 ^ 137 : ℕ)⟩ := by
    rw [IntFractPair.stream_zero]
    exact congrArg some (intFractPair_of_nat_div t (d := 2 ^ 137) (by positivity))
  have hprev0 : ((GenContFract.of ((t : ℚ) / 2 ^ 137)).contsAux 0).b = (0 : ℚ) := by
    simp [zeroth_contAux_eq_one_zero]
  have hcurr0 : ((GenContFract.of ((t : ℚ) / 2 ^ 137)).contsAux 1).b = (1 : ℚ) := by
    simp [first_contAux_eq_h_one]
  have hspec := noFallbackConvergentLoop_spec 140 0 t t (2 ^ 137) 0 1
    (by omega) (by omega) (by positivity) (by simpa using hstream0)
    hprev0 hcurr0 (by simp) (by simp)
  simpa using hspec

/-- Soundness and completeness of `noFallbackConvergentCheck`: `noFallbackConvergentCheck t = true`
if and only if no integer `0 < v < 2 ^ 64` satisfies `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem noFallbackConvergentCheck_eq_true_iff (t : ℕ) :
    noFallbackConvergentCheck t = true ↔
      ¬ ∃ v : ℤ, 0 < v ∧ v < 2 ^ 64 ∧ ((t : ℤ) * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
  rw [noFallbackConvergentCheck_eq_true_iff_convs,
    exists_pos_lt_two_pow_emod_ge_iff_convs_den (t : ℤ)]
  push Not
  rfl

/-- If `noFallbackConvergentCheck t = true`, then `(t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64` for every
integer `0 < v < 2 ^ 64`. -/
theorem emod_lt_of_noFallbackConvergentCheck {t : ℕ}
    (hcheck : noFallbackConvergentCheck t = true) {v : ℤ} (hv_pos : 0 < v) (hv_lt : v < 2 ^ 64) :
    ((t : ℤ) * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64 := by
  by_contra hnot
  have hge : ((t : ℤ) * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by omega
  exact (noFallbackConvergentCheck_eq_true_iff t).mp hcheck ⟨v, hv_pos, hv_lt, hge⟩

/-- Joint intended-domain non-vacuity witness at `t = 2 ^ 130 / 5` and `v = 5 * 2 ^ 61`:
`t` lies in `[2 ^ 127, 2 ^ 128)`, `v` lies in `[2 ^ 63, 2 ^ 64)`, the product triggers the
`2 ^ 137 - 2 ^ 64` residue threshold with nontrivial gcd `2 ^ 54`, and
`noFallbackConvergentCheck` detects the failure and returns `false`. -/
theorem fallback_witness_example :
    (2 ^ 127 : ℤ) ≤ (2 ^ 130 : ℤ) / 5 ∧ (2 ^ 130 : ℤ) / 5 < 2 ^ 128 ∧
      (2 ^ 63 : ℤ) ≤ 5 * 2 ^ 61 ∧ (5 * 2 ^ 61 : ℤ) < 2 ^ 64 ∧
      (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 ∧
      Int.gcd (5 * 2 ^ 61) (1 + (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) / 2 ^ 137) = 2 ^ 54 ∧
      noFallbackConvergentCheck ((2 ^ 130 : ℤ) / 5).natAbs = false := by
  have htv : ((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61) = 2 ^ 191 - 2 ^ 63 := by norm_num
  have hmod : (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 = 2 ^ 137 - 2 ^ 63 := by
    rw [htv]
    norm_num
  have hdiv : (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) / 2 ^ 137 = 2 ^ 54 - 1 := by
    rw [htv]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hmod]
    norm_num
  · rw [hdiv]
    norm_num
  · have hnat : ((2 ^ 130 : ℤ) / 5).natAbs = 2 ^ 130 / 5 := by norm_num
    rw [hnat, noFallbackConvergentCheck_def, noFallbackConvergentLoop_succ]
    have hstep0_q : ¬ (2 ^ 64 : ℕ) ≤ 1 := by norm_num
    have hstep0_mod : ¬ (2 ^ 137 - 2 ^ 64 : ℕ) ≤ (2 ^ 130 / 5 * 1) % 2 ^ 137 := by norm_num
    have hstep0_r : (2 ^ 130 / 5) % 2 ^ 137 ≠ 0 := by norm_num
    simp only [hstep0_q, hstep0_mod, hstep0_r, ↓reduceIte]
    rw [noFallbackConvergentLoop_succ]
    norm_num

end Papers.arxiv_2212_06644
