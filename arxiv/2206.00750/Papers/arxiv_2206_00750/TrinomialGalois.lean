module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.UnitTrinomial
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.UnitTrinomial
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Morse
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.NumberTheory.NumberField.Inertia

/-!
# Irreducibility and Galois Groups of Narayana Trinomials

Formalization of Proposition 8.3 of Rodrigo Angelo, *"A hidden signal in Hofstadter's $H$
sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.narayanaTrinomial`: the characteristic polynomial
  $g_d(X) = X^d - X^{d-1} - 1 \in \mathbb{Z}[X]$ of the $d$-th generalized Narayana sequence.
- `Papers.arxiv_2206_00750.narayanaTrinomial_isUnitTrinomial`: for $d \ge 2$, $g_d$ is a unit
  trinomial.
- `Papers.arxiv_2206_00750.aeval_narayanaTrinomial_and_mirror_eq_zero_iff`: $g_d$ and its mirror
  share a complex root $z$ if and only if $d \equiv 5 \pmod 6$ and $z^2 - z + 1 = 0$.
- `Papers.arxiv_2206_00750.irreducible_narayanaTrinomial_of_mod_six_ne_five`: for $d \ge 2$ with
  $d \not\equiv 5 \pmod 6$, $g_d$ is irreducible over $\mathbb{Z}$ (and over $\mathbb{Q}$).
- `Papers.arxiv_2206_00750.narayanaFactor`,
  `Papers.arxiv_2206_00750.exists_factor_narayanaTrinomial_of_mod_six_eq_five`: for
  $d \equiv 5 \pmod 6$, $g_d = (X^2 - X + 1) f_d$ where $f_d$ is monic of degree $d - 2$ and
  irreducible over $\mathbb{Z}$ and $\mathbb{Q}$.
- `Papers.arxiv_2206_00750.hasFullSymmetricGaloisGroup_of_dvd_narayanaTrinomial`,
  `Papers.arxiv_2206_00750.hasFullSymmetricGaloisGroup_narayanaTrinomial`,
  `Papers.arxiv_2206_00750.hasFullSymmetricGaloisGroup_narayanaFactor`: any monic
  $\mathbb{Q}$-irreducible factor $f \mid g_d$ (and hence $g_d$ when $d \not\equiv 5 \pmod 6$ and
  $f_d$ when $d \equiv 5 \pmod 6$) has full symmetric Galois group $S_{\deg f}$ via Morse theory
  over $\mathcal{O}_K$ and generation of $\mathrm{Gal}(K/\mathbb{Q})$ by inertia subgroups.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Proposition 8.3
(lines 1161–1185).

## Formalization Notes

None in this module (`2 ≤ d` is made explicit for the trinomial case $d \not\equiv 5 \pmod 6$).
-/

@[expose] public section

open Polynomial

open scoped NumberField

namespace Papers.arxiv_2206_00750

/-! ### Unit Trinomial Structure and Common Complex Roots -/

/-- The characteristic trinomial $g_d(X) = X^d - X^{d-1} - 1 \in \mathbb{Z}[X]$ of the $d$-th
generalized Narayana sequence. -/
noncomputable abbrev narayanaTrinomial (d : ℕ) : ℤ[X] :=
  X ^ d - X ^ (d - 1) - 1

/-- Definitional formula for `narayanaTrinomial`. -/
lemma narayanaTrinomial_def (d : ℕ) :
    narayanaTrinomial d = X ^ d - X ^ (d - 1) - 1 := rfl

private lemma quadratic_eq_trinomial {R : Type*} [CommRing R] :
    (X ^ 2 - X + 1 : R[X]) = trinomial 0 1 2 (1 : R) (-1) 1 := by
  simp only [trinomial_def, pow_zero, pow_one, map_neg, map_one, one_mul]
  ring

private lemma quadratic_monic {R : Type*} [CommRing R] :
    (X ^ 2 - X + 1 : R[X]).Monic := by
  rw [quadratic_eq_trinomial]
  exact trinomial_monic zero_lt_one one_lt_two

private lemma quadratic_natDegree {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 - X + 1 : R[X]).natDegree = 2 := by
  rw [quadratic_eq_trinomial]
  exact trinomial_natDegree zero_lt_one one_lt_two one_ne_zero

private lemma quadratic_mirror :
    (X ^ 2 - X + 1 : ℤ[X]).mirror = X ^ 2 - X + 1 := by
  rw [quadratic_eq_trinomial, trinomial_mirror zero_lt_one one_lt_two one_ne_zero one_ne_zero]
  norm_num

/-- `narayanaTrinomial d` equals `trinomial 0 (d - 1) d (-1) (-1) 1`. -/
theorem narayanaTrinomial_eq_trinomial (d : ℕ) :
    narayanaTrinomial d =
      trinomial 0 (d - 1) d ((-1 : Units ℤ) : ℤ) ((-1 : Units ℤ) : ℤ) ((1 : Units ℤ) : ℤ) := by
  rw [narayanaTrinomial_def, trinomial_def]
  simp only [Units.val_neg, Units.val_one, pow_zero, map_neg, map_one, mul_one, one_mul]
  ring

/-- For $d \ge 2$, `narayanaTrinomial d` is a unit trinomial. -/
theorem narayanaTrinomial_isUnitTrinomial {d : ℕ} (hd : 2 ≤ d) :
    (narayanaTrinomial d).IsUnitTrinomial :=
  ⟨0, d - 1, d, by omega, by omega, -1, -1, 1, narayanaTrinomial_eq_trinomial d⟩

/-- For $d \ge 2$, `narayanaTrinomial d` is monic. -/
theorem narayanaTrinomial_monic {d : ℕ} (hd : 2 ≤ d) :
    (narayanaTrinomial d).Monic := by
  rw [narayanaTrinomial_eq_trinomial d]
  exact trinomial_monic (by omega) (by omega)

/-- For $d \ge 2$, `narayanaTrinomial d` has degree $d$. -/
theorem narayanaTrinomial_natDegree {d : ℕ} (hd : 2 ≤ d) :
    (narayanaTrinomial d).natDegree = d := by
  rw [narayanaTrinomial_eq_trinomial d]
  exact trinomial_natDegree (by omega) (by omega) (by norm_num)

/-- For $d \ge 2$, the mirror of `narayanaTrinomial d` is $-X^d - X + 1$. -/
theorem narayanaTrinomial_mirror {d : ℕ} (hd : 2 ≤ d) :
    (narayanaTrinomial d).mirror = -X ^ d - X + 1 := by
  rw [narayanaTrinomial_eq_trinomial d,
    trinomial_mirror (by omega) (by omega) (by norm_num) (by norm_num)]
  have hsub : d - (d - 1) + 0 = 1 := by omega
  rw [hsub, trinomial_def]
  simp only [Units.val_neg, Units.val_one, pow_zero, pow_one, map_one, map_neg, mul_one]
  ring

private lemma pow_six_eq_one_of_quad {z : ℂ} (hz : z ^ 2 - z + 1 = 0) :
    z ^ 3 = -1 ∧ z ^ 6 = 1 := by
  have hz3 : z ^ 3 = -1 := by
    calc z ^ 3 = (z + 1) * (z ^ 2 - z + 1) - 1 := by ring
      _ = -1 := by rw [hz, mul_zero, zero_sub]
  have hz6 : z ^ 6 = 1 := by
    calc z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz3]
      _ = 1 := by norm_num
  exact ⟨hz3, hz6⟩

private lemma pow_eq_neg_one_iff_mod_six_of_quad {z : ℂ} (hz : z ^ 2 - z + 1 = 0) (k : ℕ) :
    z ^ k = -1 ↔ k % 6 = 3 := by
  obtain ⟨hz3, hz6⟩ := pow_six_eq_one_of_quad hz
  have hpow : z ^ k = z ^ (k % 6) := by
    calc z ^ k = z ^ (6 * (k / 6) + k % 6) := by rw [Nat.div_add_mod]
      _ = (z ^ 6) ^ (k / 6) * z ^ (k % 6) := by rw [pow_add, pow_mul]
      _ = z ^ (k % 6) := by rw [hz6, one_pow, one_mul]
  rw [hpow]
  have hr : k % 6 < 6 := Nat.mod_lt k (by norm_num)
  constructor
  · intro hk
    rcases (show k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 by
      omega) with h | h | h | h | h | h <;> rw [h] at hk
    · exfalso; norm_num at hk
    · exfalso; rw [pow_one] at hk; rw [hk] at hz; norm_num at hz
    · exfalso
      have h0 : z = 0 := by linear_combination -hz + hk
      rw [h0] at hz; norm_num at hz
    · exact h
    · exfalso
      have h4 : z ^ 4 = -z := by
        calc z ^ 4 = z ^ 3 * z := by ring
          _ = -z := by rw [hz3]; ring
      have hz1 : z = 1 := by linear_combination h4 - hk
      rw [hz1] at hz; norm_num at hz
    · exfalso
      have h5 : z ^ 5 = -z ^ 2 := by
        calc z ^ 5 = z ^ 3 * z ^ 2 := by ring
          _ = -z ^ 2 := by rw [hz3]; ring
      have hz2 : z ^ 2 = 1 := by linear_combination h5 - hk
      have h2z : z = 2 := by linear_combination -hz + hz2
      rw [h2z] at hz; norm_num at hz
  · intro h
    rw [h, hz3]

/-- For $d \ge 2$, a complex number $z$ is a common root of `narayanaTrinomial d` and its mirror
if and only if $d \equiv 5 \pmod 6$ and $z^2 - z + 1 = 0$. -/
theorem aeval_narayanaTrinomial_and_mirror_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (z : ℂ) :
    aeval z (narayanaTrinomial d) = 0 ∧ aeval z (narayanaTrinomial d).mirror = 0 ↔
      d % 6 = 5 ∧ z ^ 2 - z + 1 = 0 := by
  rw [narayanaTrinomial_def, narayanaTrinomial_mirror hd]
  simp only [map_sub, map_add, map_neg, map_pow, map_one, aeval_X]
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  have hd0 : d = (d - 2) + 2 := by omega
  constructor
  · rintro ⟨hg, hgm⟩
    have hsum : z ^ (d - 1) + z = 0 := by linear_combination -hg - hgm
    have hzd : z ^ (d - 1) = z * z ^ (d - 2) := by rw [hd1]; ring
    have hzne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by omega), zero_pow (by omega)] at hg
      norm_num at hg
    have hzd2 : z ^ (d - 2) = -1 := by
      have hmul : z * (z ^ (d - 2) + 1) = 0 := by linear_combination hsum - hzd
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hzne
      · linear_combination h
    have hzd_sq : z ^ d = -z ^ 2 := by
      conv_lhs => rw [hd0, pow_add]
      rw [hzd2]
      ring
    have hquad : z ^ 2 - z + 1 = 0 := by linear_combination hgm + hzd_sq
    have hmod : (d - 2) % 6 = 3 := (pow_eq_neg_one_iff_mod_six_of_quad hquad (d - 2)).mp hzd2
    exact ⟨by omega, hquad⟩
  · rintro ⟨hd6, hquad⟩
    have hzd2 : z ^ (d - 2) = -1 :=
      (pow_eq_neg_one_iff_mod_six_of_quad hquad (d - 2)).mpr (by omega)
    have hzd1 : z ^ (d - 1) = -z := by rw [hd1, pow_add, hzd2]; ring
    have hzd : z ^ d = 1 - z := by
      calc z ^ d = z ^ ((d - 2) + 2) := by rw [← hd0]
        _ = z ^ (d - 2) * z ^ 2 := by rw [pow_add]
        _ = -z ^ 2 := by rw [hzd2]; ring
        _ = 1 - z := by linear_combination -hquad
    constructor
    · linear_combination hzd - hzd1
    · linear_combination -hzd

/-! ### Irreducibility and Factorization -/

/-- For $d \ge 2$ with $d \not\equiv 5 \pmod 6$, `narayanaTrinomial d` is irreducible in
$\mathbb{Z}[X]$. -/
theorem irreducible_narayanaTrinomial_of_mod_six_ne_five {d : ℕ} (hd : 2 ≤ d)
    (hd6 : d % 6 ≠ 5) : Irreducible (narayanaTrinomial d) := by
  refine (narayanaTrinomial_isUnitTrinomial hd).irreducible_of_coprime' fun z h ↦ ?_
  exact hd6 ((aeval_narayanaTrinomial_and_mirror_eq_zero_iff hd z).mp h).1

/-- For $d \ge 2$ with $d \not\equiv 5 \pmod 6$, `narayanaTrinomial d` is irreducible in
$\mathbb{Q}[X]$. -/
theorem irreducible_map_narayanaTrinomial_of_mod_six_ne_five {d : ℕ} (hd : 2 ≤ d)
    (hd6 : d % 6 ≠ 5) : Irreducible ((narayanaTrinomial d).map (algebraMap ℤ ℚ)) := by
  have hirr := irreducible_narayanaTrinomial_of_mod_six_ne_five hd hd6
  have hprim : (narayanaTrinomial d).IsPrimitive := (narayanaTrinomial_monic hd).isPrimitive
  simpa only [Subsingleton.elim (algebraMap ℤ ℚ) (Int.castRingHom ℚ)] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr

private lemma sextic_dvd_pow_six_mul_sub_one {R : Type*} [CommRing R] (q : ℕ) :
    (X ^ 2 - X + 1 : R[X]) ∣ X ^ (6 * q) - 1 := by
  have h1 : (X ^ 2 - X + 1 : R[X]) ∣ X ^ 6 - 1 :=
    ⟨(X + 1) * (X ^ 3 - 1), by ring⟩
  have h2 : (X ^ 6 - 1 : R[X]) ∣ X ^ (6 * q) - 1 := by
    simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow (X ^ 6 : R[X]) 1 q
  exact h1.trans h2

/-- For $d \equiv 5 \pmod 6$, $X^2 - X + 1$ divides `narayanaTrinomial d` in $\mathbb{Z}[X]$. -/
theorem dvd_narayanaTrinomial_of_mod_six_eq_five {d : ℕ} (hd : d % 6 = 5) :
    (X ^ 2 - X + 1 : ℤ[X]) ∣ narayanaTrinomial d := by
  set q := d / 6
  have hd_eq : d = 6 * q + 5 := by omega
  have hd1_eq : d - 1 = 6 * q + 4 := by omega
  have hdecomp : narayanaTrinomial d =
      X ^ 5 * (X ^ (6 * q) - 1) - X ^ 4 * (X ^ (6 * q) - 1) +
        (X ^ 2 - X + 1) * (X ^ 3 - X - 1) := by
    rw [narayanaTrinomial_def, hd1_eq, hd_eq]
    ring
  rw [hdecomp]
  exact dvd_add
    (dvd_sub (dvd_mul_of_dvd_right (sextic_dvd_pow_six_mul_sub_one q) _)
      (dvd_mul_of_dvd_right (sextic_dvd_pow_six_mul_sub_one q) _))
    (dvd_mul_right _ _)

/-- The complementary factor $f_d(X) = (X^d - X^{d-1} - 1) / (X^2 - X + 1) \in \mathbb{Z}[X]$
for $d \equiv 5 \pmod 6$. -/
noncomputable def narayanaFactor (d : ℕ) : ℤ[X] :=
  narayanaTrinomial d /ₘ (X ^ 2 - X + 1)

/-- Definitional formula for `narayanaFactor`. -/
lemma narayanaFactor_def (d : ℕ) :
    narayanaFactor d = narayanaTrinomial d /ₘ (X ^ 2 - X + 1) := rfl

/-- For $d \equiv 5 \pmod 6$, $(X^2 - X + 1) f_d = g_d$ in $\mathbb{Z}[X]$. -/
theorem mul_narayanaFactor_eq_narayanaTrinomial {d : ℕ} (hd : d % 6 = 5) :
    (X ^ 2 - X + 1 : ℤ[X]) * narayanaFactor d = narayanaTrinomial d := by
  have hmod : narayanaTrinomial d %ₘ (X ^ 2 - X + 1) = 0 :=
    (modByMonic_eq_zero_iff_dvd quadratic_monic).mpr (dvd_narayanaTrinomial_of_mod_six_eq_five hd)
  have hdiv := modByMonic_add_div (narayanaTrinomial d) (X ^ 2 - X + 1)
  rwa [hmod, zero_add] at hdiv

/-- For $d \equiv 5 \pmod 6$, `narayanaFactor d` is monic. -/
theorem narayanaFactor_monic {d : ℕ} (hd : d % 6 = 5) :
    (narayanaFactor d).Monic := by
  have hmul : ((X ^ 2 - X + 1 : ℤ[X]) * narayanaFactor d).leadingCoeff = 1 := by
    rw [mul_narayanaFactor_eq_narayanaTrinomial hd]
    exact (narayanaTrinomial_monic (by omega)).leadingCoeff
  rw [leadingCoeff_mul, quadratic_monic.leadingCoeff, one_mul] at hmul
  exact hmul

/-- For $d \equiv 5 \pmod 6$, `narayanaFactor d` has degree $d - 2$. -/
theorem narayanaFactor_natDegree {d : ℕ} (hd : d % 6 = 5) :
    (narayanaFactor d).natDegree = d - 2 := by
  rw [narayanaFactor_def, natDegree_divByMonic _ quadratic_monic,
    narayanaTrinomial_natDegree (by omega), quadratic_natDegree]

private lemma aeval_narayanaFactor_and_mirror_ne_zero {d : ℕ} (hd : d % 6 = 5) (z : ℂ) :
    ¬(aeval z (narayanaFactor d) = 0 ∧ aeval z (narayanaFactor d).mirror = 0) := by
  rintro ⟨hzf, hzfm⟩
  have hfac := mul_narayanaFactor_eq_narayanaTrinomial hd
  have hzg : aeval z (narayanaTrinomial d) = 0 := by
    rw [← hfac, map_mul, hzf, mul_zero]
  have hzgm : aeval z (narayanaTrinomial d).mirror = 0 := by
    rw [← hfac, mirror_mul_of_domain, quadratic_mirror, map_mul, hzfm, mul_zero]
  have hquad : z ^ 2 - z + 1 = 0 :=
    ((aeval_narayanaTrinomial_and_mirror_eq_zero_iff (by omega) z).mp ⟨hzg, hzgm⟩).2
  set gC : ℂ[X] := (narayanaTrinomial d).map (algebraMap ℤ ℂ)
  set cC : ℂ[X] := (X ^ 2 - X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)
  set fC : ℂ[X] := (narayanaFactor d).map (algebraMap ℤ ℂ)
  have hsq_dvd : (X - C z) ^ 2 ∣ gC := by
    have hmul : gC = cC * fC := by
      simpa only [gC, cC, fC, Polynomial.map_mul] using
        (congrArg (Polynomial.map (algebraMap ℤ ℂ)) hfac).symm
    have hrc : cC.IsRoot z := by
      rw [IsRoot, eval_map_algebraMap]
      simpa [map_sub, map_add, map_pow, map_one] using hquad
    have hrf : fC.IsRoot z := by
      rw [IsRoot, eval_map_algebraMap]
      exact hzf
    rw [hmul, sq]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr hrc) (dvd_iff_isRoot.mpr hrf)
  have hderiv : (derivative gC).eval z = 0 := by
    obtain ⟨q, hq⟩ := hsq_dvd
    have hd_eq : derivative gC = (X - C z) * (2 * q + (X - C z) * derivative q) := by
      rw [hq, sq, mul_assoc, derivative_mul, derivative_mul, derivative_sub, derivative_X,
        derivative_C, sub_zero]
      ring
    rw [hd_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hgC_deriv : derivative gC =
      C (d : ℂ) * X ^ (d - 1) - C ((d - 1 : ℕ) : ℂ) * X ^ (d - 2) := by
    have hgC : gC = X ^ d - X ^ (d - 1) - 1 := by
      simp [gC]
    have hd2 : d - 1 - 1 = d - 2 := by omega
    rw [hgC, derivative_sub, derivative_sub, derivative_one, sub_zero,
      derivative_X_pow, derivative_X_pow, hd2]
  rw [hgC_deriv, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_X_pow, eval_X_pow] at hderiv
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  have hzne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hquad
    norm_num at hquad
  have hlin : (d : ℂ) * z = ((d - 1 : ℕ) : ℂ) := by
    have hfac0 : z ^ (d - 2) * ((d : ℂ) * z - ((d - 1 : ℕ) : ℂ)) = 0 := by
      calc z ^ (d - 2) * ((d : ℂ) * z - ((d - 1 : ℕ) : ℂ))
        _ = (d : ℂ) * z ^ ((d - 2) + 1) - ((d - 1 : ℕ) : ℂ) * z ^ (d - 2) := by ring
        _ = (d : ℂ) * z ^ (d - 1) - ((d - 1 : ℕ) : ℂ) * z ^ (d - 2) := by rw [← hd1]
        _ = 0 := hderiv
    rcases mul_eq_zero.mp hfac0 with hpow | hlin
    · exact absurd hpow (pow_ne_zero _ hzne)
    · linear_combination hlin
  set q : ℚ := ((d - 1 : ℕ) : ℚ) / (d : ℚ)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzq : z = (q : ℂ) := by
    dsimp [q]
    push_cast
    rw [eq_div_iff hd_ne, mul_comm]
    exact hlin
  have hq0 : q ^ 2 - q + 1 = 0 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [← hzq]
    exact hquad
  have hpos : (0 : ℚ) < (q - 1 / 2) ^ 2 + 3 / 4 := by
    have hsq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  linarith

private lemma isRelPrime_mirror_of_monic_of_no_common_complex_root {p : ℤ[X]}
    (hm : p.Monic) (h : ∀ z : ℂ, ¬(aeval z p = 0 ∧ aeval z p.mirror = 0)) :
    IsRelPrime p p.mirror := by
  intro q hqp hqpm
  have hqdeg : ¬0 < q.natDegree := by
    intro hpos
    rw [natDegree_pos_iff_degree_pos,
      ← degree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int] at hpos
    obtain ⟨z, hz⟩ := Complex.exists_root hpos
    rw [IsRoot, eval_map_algebraMap] at hz
    refine h z ⟨?_, ?_⟩
    · obtain ⟨g, rfl⟩ := hqp
      rw [aeval_mul, hz, zero_mul]
    · obtain ⟨g, hg⟩ := hqpm
      rw [hg, aeval_mul, hz, zero_mul]
  have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hqdeg
  obtain ⟨r, hr⟩ := hqp
  have hunit_lc : IsUnit q.leadingCoeff := by
    have hlc := hm.leadingCoeff
    rw [hr, leadingCoeff_mul] at hlc
    exact isUnit_of_mul_isUnit_left (hlc ▸ isUnit_one)
  rw [leadingCoeff, hdeg0] at hunit_lc
  rw [eq_C_of_natDegree_eq_zero hdeg0]
  exact isUnit_C.mpr hunit_lc

private lemma eq_or_eq_neg_or_mirror_of_mul_mirror_eq {p q : ℤ[X]}
    (hp : p.IsUnitTrinomial) (hpq : p * p.mirror = q * q.mirror) :
    q = p ∨ q = -p ∨ q = p.mirror ∨ q = -p.mirror := by
  have hq : q.IsUnitTrinomial := (isUnitTrinomial_iff'' hpq).mp hp
  obtain ⟨k, m, n, hkm, hmn, u, v, w, hp_eq⟩ := hp
  obtain ⟨k', m', n', hkm', hmn', x, y, z, hq_eq⟩ := hq
  have hk : k = k' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero),
      ← trinomial_natTrailingDegree hkm hmn u.ne_zero, ← hp_eq, ← natTrailingDegree_mul_mirror,
      hpq, natTrailingDegree_mul_mirror, hq_eq, trinomial_natTrailingDegree hkm' hmn' x.ne_zero]
  have hn : n = n' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero),
      ← trinomial_natDegree hkm hmn w.ne_zero, ← hp_eq, ← natDegree_mul_mirror, hpq,
      natDegree_mul_mirror, hq_eq, trinomial_natDegree hkm' hmn' z.ne_zero]
  subst hk
  subst hn
  rcases eq_or_eq_neg_of_sq_eq_sq (y : ℤ) (v : ℤ)
      ((Int.isUnit_sq y.isUnit).trans (Int.isUnit_sq v.isUnit).symm) with h1 | h1
  · rw [h1] at hq_eq
    rcases IsUnitTrinomial.irreducible_aux3 hkm hmn hkm' hmn' u v w x z hp_eq hq_eq hpq with
        h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
  · rw [h1] at hq_eq
    rw [trinomial_def] at hp_eq
    rw [← neg_inj, neg_add, neg_add, ← neg_mul, ← neg_mul, ← neg_mul,
      ← C_neg, ← C_neg, ← C_neg] at hp_eq
    rw [← neg_mul_neg, ← mirror_neg] at hpq
    rcases IsUnitTrinomial.irreducible_aux3 hkm hmn hkm' hmn' (-u) (-v) (-w) x z hp_eq hq_eq
        hpq with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (by rw [h2, mirror_neg])))

/-- For $d \equiv 5 \pmod 6$, `narayanaFactor d` is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_narayanaFactor {d : ℕ} (hd : d % 6 = 5) :
    Irreducible (narayanaFactor d) := by
  have hdeg : (narayanaFactor d).natDegree = d - 2 := narayanaFactor_natDegree hd
  have hnot_unit : ¬IsUnit (narayanaFactor d) := fun hu ↦ by
    have hz : (narayanaFactor d).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  refine irreducible_of_mirror hnot_unit (fun k hk ↦ ?_)
    (isRelPrime_mirror_of_monic_of_no_common_complex_root (narayanaFactor_monic hd)
      (aeval_narayanaFactor_and_mirror_ne_zero hd))
  let c : ℤ[X] := X ^ 2 - X + 1
  have hfac : c * narayanaFactor d = narayanaTrinomial d :=
    mul_narayanaFactor_eq_narayanaTrinomial hd
  have hprod : narayanaTrinomial d * (narayanaTrinomial d).mirror =
      (c * k) * (c * k).mirror := by
    calc narayanaTrinomial d * (narayanaTrinomial d).mirror
      _ = (c * narayanaFactor d) * (c * narayanaFactor d).mirror := by rw [hfac]
      _ = (c * c.mirror) * (narayanaFactor d * (narayanaFactor d).mirror) := by
          rw [mirror_mul_of_domain]; ring
      _ = (c * c.mirror) * (k * k.mirror) := by rw [hk]
      _ = (c * k) * (c * k).mirror := by
          rw [mirror_mul_of_domain]; ring
  have hc_ne : c ≠ 0 := quadratic_monic.ne_zero
  have hm_eq : (narayanaTrinomial d).mirror = c * (narayanaFactor d).mirror := by
    rw [← hfac, mirror_mul_of_domain, quadratic_mirror]
  rcases eq_or_eq_neg_or_mirror_of_mul_mirror_eq
      (narayanaTrinomial_isUnitTrinomial (by omega)) hprod with h | h | h | h
  · exact Or.inl (mul_left_cancel₀ hc_ne (h.trans hfac.symm))
  · exact Or.inr (Or.inl (mul_left_cancel₀ hc_ne (by rw [h, ← hfac, mul_neg])))
  · exact Or.inr (Or.inr (Or.inl (mul_left_cancel₀ hc_ne (h.trans hm_eq))))
  · exact Or.inr (Or.inr (Or.inr (mul_left_cancel₀ hc_ne (by rw [h, hm_eq, mul_neg]))))

/-- For $d \equiv 5 \pmod 6$, `narayanaFactor d` is irreducible in $\mathbb{Q}[X]$. -/
theorem irreducible_map_narayanaFactor {d : ℕ} (hd : d % 6 = 5) :
    Irreducible ((narayanaFactor d).map (algebraMap ℤ ℚ)) := by
  have hirr := irreducible_narayanaFactor hd
  have hprim : (narayanaFactor d).IsPrimitive := (narayanaFactor_monic hd).isPrimitive
  simpa only [Subsingleton.elim (algebraMap ℤ ℚ) (Int.castRingHom ℚ)] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr

/-! ### Morse Property and Full Symmetric Galois Groups -/

private lemma deriv_narayanaTrinomial_map {F : Type*} [Field F] (φ : ℤ →+* F) {d : ℕ}
    (hd : 2 ≤ d) :
    derivative ((narayanaTrinomial d).map φ) =
      X ^ (d - 2) * (C (d : F) * X - C ((d - 1 : ℕ) : F)) := by
  have hgF : (narayanaTrinomial d).map φ = X ^ d - X ^ (d - 1) - 1 := by
    simp [narayanaTrinomial_def]
  have hd2 : d - 1 - 1 = d - 2 := by omega
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  rw [hgF, derivative_sub, derivative_sub, derivative_one, sub_zero,
    derivative_X_pow, derivative_X_pow, hd2]
  rw [hd1]
  push_cast
  ring

private lemma narayanaTrinomial_rootMultiplicity_le_two {F : Type*} [Field F] (φ : ℤ →+* F)
    {d : ℕ} (hd : 2 ≤ d) (a : F) :
    ((narayanaTrinomial d).map φ).rootMultiplicity a ≤ 2 ∧
      (2 ≤ ((narayanaTrinomial d).map φ).rootMultiplicity a →
        (d : F) ≠ 0 ∧ a = ((d - 1 : ℕ) : F) / (d : F)) := by
  set gF : F[X] := (narayanaTrinomial d).map φ
  have hgF_ne : gF ≠ 0 := ((narayanaTrinomial_monic hd).map φ).ne_zero
  have h2 : 2 ≤ gF.rootMultiplicity a → (d : F) ≠ 0 ∧ a = ((d - 1 : ℕ) : F) / (d : F) := by
    intro hle
    have hdvd2 : (X - C a) ^ 2 ∣ gF := (le_rootMultiplicity_iff hgF_ne).mp hle
    have hroot : gF.eval a = 0 := by
      have hdvd1 : X - C a ∣ gF := (dvd_pow_self (X - C a) (by norm_num : 2 ≠ 0)).trans hdvd2
      exact dvd_iff_isRoot.mp hdvd1
    have hdvd_deriv : X - C a ∣ derivative gF := by
      obtain ⟨q, hq⟩ := hdvd2
      refine ⟨2 * q + (X - C a) * derivative q, ?_⟩
      rw [hq, sq, mul_assoc, derivative_mul, derivative_mul, derivative_sub, derivative_X,
        derivative_C, sub_zero]
      ring
    have hderiv_root : (derivative gF).eval a = 0 := dvd_iff_isRoot.mp hdvd_deriv
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hval : gF.eval 0 = (-1 : F) := by
        simp [gF, zero_pow (by omega : d ≠ 0), zero_pow (by omega : d - 1 ≠ 0)]
      rw [ha0, hval] at hroot
      exact neg_ne_zero.mpr one_ne_zero hroot
    rw [deriv_narayanaTrinomial_map φ hd, eval_mul, eval_X_pow, eval_sub, eval_mul, eval_C,
      eval_X, eval_C] at hderiv_root
    have hlin : (d : F) * a = ((d - 1 : ℕ) : F) := by
      rcases mul_eq_zero.mp hderiv_root with hpow | hsub
      · exact absurd hpow (pow_ne_zero _ ha_ne)
      · exact sub_eq_zero.mp hsub
    have hd_ne : (d : F) ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hlin
      have hnat : (d - 1) + 1 = d := by omega
      have hsucc : ((d - 1 : ℕ) : F) + 1 = (d : F) := by
        simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := F)) hnat
      rw [← hlin, hd0, zero_add] at hsucc
      exact one_ne_zero hsucc
    exact ⟨hd_ne, (eq_div_iff hd_ne).mpr (mul_comm a (d : F) ▸ hlin)⟩
  refine ⟨?_, h2⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hd_ne, ha_eq⟩ := h2 (by omega)
  have hdvd3 : (X - C a) ^ 3 ∣ gF := (le_rootMultiplicity_iff hgF_ne).mp hlt
  have hdvd2_deriv : (X - C a) ^ 2 ∣ derivative gF := by
    obtain ⟨q, hq⟩ := hdvd3
    refine ⟨3 * q + (X - C a) * derivative q, ?_⟩
    rw [hq, pow_succ', mul_assoc, sq, mul_assoc, derivative_mul, derivative_mul, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero]
    ring
  have hlin_poly : C (d : F) * X - C ((d - 1 : ℕ) : F) = C (d : F) * (X - C a) := by
    have hda : (d : F) * a = ((d - 1 : ℕ) : F) := by
      rw [ha_eq, mul_div_cancel₀ _ hd_ne]
    rw [mul_sub, ← C_mul, hda]
  rw [deriv_narayanaTrinomial_map φ hd, hlin_poly, sq, ← mul_assoc] at hdvd2_deriv
  have hdvd_rem : X - C a ∣ X ^ (d - 2) * C (d : F) :=
    (mul_dvd_mul_iff_right (X_sub_C_ne_zero a)).mp hdvd2_deriv
  have heval0 := dvd_iff_isRoot.mp hdvd_rem
  rw [IsRoot, eval_mul, eval_X_pow, eval_C] at heval0
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hval : gF.eval 0 = (-1 : F) := by
      simp [gF, zero_pow (by omega : d ≠ 0), zero_pow (by omega : d - 1 ≠ 0)]
    have hroot : gF.eval a = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self (X - C a) (by norm_num : 3 ≠ 0)).trans hdvd3)
    rw [ha0, hval] at hroot
    exact neg_ne_zero.mpr one_ne_zero hroot
  rcases mul_eq_zero.mp heval0 with hpow | hd0
  · exact pow_ne_zero _ ha_ne hpow
  · exact hd_ne hd0

private lemma card_roots_le_toFinset_card_add_one {F : Type*} [Field F] [DecidableEq F]
    (φ : ℤ →+* F) {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]}
    (hf_dvd : f ∣ narayanaTrinomial d) :
    (f.map φ).roots.card ≤ (f.map φ).roots.toFinset.card + 1 := by
  set fF : F[X] := f.map φ
  set gF : F[X] := (narayanaTrinomial d).map φ
  have hgF_ne : gF ≠ 0 := ((narayanaTrinomial_monic hd).map φ).ne_zero
  have hfF_dvd : fF ∣ gF := Polynomial.map_dvd φ hf_dvd
  set r₀ : F := ((d - 1 : ℕ) : F) / (d : F)
  have hcount : ∀ a : F, fF.roots.count a ≤ 1 + if a = r₀ then 1 else 0 := by
    intro a
    rw [count_roots]
    have hle : fF.rootMultiplicity a ≤ gF.rootMultiplicity a :=
      rootMultiplicity_le_rootMultiplicity_of_dvd hgF_ne hfF_dvd a
    obtain ⟨hg1, hg2⟩ := narayanaTrinomial_rootMultiplicity_le_two φ hd a
    by_cases ha : a = r₀
    · simp only [ha, ↓reduceIte]
      have : fF.rootMultiplicity r₀ ≤ 2 := by simpa [ha] using hle.trans hg1
      omega
    · simp only [ha, ↓reduceIte, add_zero]
      by_contra hgt
      have h2 : 2 ≤ gF.rootMultiplicity a := by omega
      exact ha (hg2 h2).2
  calc fF.roots.card
    _ = ∑ a ∈ fF.roots.toFinset, fF.roots.count a := (Multiset.toFinset_sum_count_eq fF.roots).symm
    _ ≤ ∑ a ∈ fF.roots.toFinset, (1 + if a = r₀ then 1 else 0) :=
        Finset.sum_le_sum fun a _ ↦ hcount a
    _ = (∑ _a ∈ fF.roots.toFinset, 1) + ∑ a ∈ fF.roots.toFinset, (if a = r₀ then 1 else 0) :=
        Finset.sum_add_distrib
    _ ≤ fF.roots.toFinset.card + 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        refine Nat.add_le_add_left ?_ _
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega

private lemma natDegree_le_ncard_rootSet_add_one (F : Type*) [Field F] [Algebra ℤ F]
    {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hf_monic : f.Monic) (hf_dvd : f ∣ narayanaTrinomial d)
    (hf_splits : (f.map (algebraMap ℤ F)).Splits) :
    f.natDegree ≤ (f.rootSet F).ncard + 1 := by
  classical
  have hcard_roots : (f.map (algebraMap ℤ F)).roots.card = f.natDegree := by
    rw [← hf_splits.natDegree_eq_card_roots, hf_monic.natDegree_map]
  have hcard_F : (f.rootSet F).ncard = (f.map (algebraMap ℤ F)).roots.toFinset.card := by
    have hset : f.rootSet F = ((f.map (algebraMap ℤ F)).roots.toFinset : Set F) := by
      simp [rootSet_def, aroots_def]
    rw [hset, Set.ncard_coe_finset]
  rw [← hcard_roots, hcard_F]
  exact card_roots_le_toFinset_card_add_one (algebraMap ℤ F) hd hf_dvd

private lemma hasFullSymmetricGaloisGroup_aux (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ))) (hf_dvd : f ∣ narayanaTrinomial d)
    [IsSplittingField ℚ K (f.map (algebraMap ℤ ℚ))] :
    (f.map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup := by
  classical
  set fq : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have hsep : fq.Separable := PerfectField.separable_of_irreducible hf_irr
  have : Fact ((fq.map (algebraMap ℚ K)).Splits) :=
    ⟨IsSplittingField.splits K fq⟩
  have hf_splits_K : (f.map (algebraMap ℤ K)).Splits := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map]
    exact IsSplittingField.splits K fq
  have hf_splits_OK : (f.map (algebraMap ℤ (𝓞 K))).Splits := by
    refine Splits.of_splits_algebraMap (A := K) ?_ fun a ha ↦ ?_
    · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
      exact hf_splits_K
    · rw [rootSet_map] at ha
      have ha_mem : a ∈ f.aroots K := by
        simpa [rootSet_def] using ha
      exact ⟨(⟨a, roots_mem_integralClosure hf_monic ha_mem⟩ : 𝓞 K), rfl⟩
  have hrootSet_eq : fq.rootSet K = f.rootSet K :=
    rootSet_map (S := ℤ) (T := ℚ) (R := K) f
  let rootEquiv : f.rootSet (𝓞 K) ≃ fq.rootSet K :=
    { toFun := fun x ↦ ⟨((x : 𝓞 K) : K), by
        rw [hrootSet_eq]
        exact rootSet_mapsTo (IsScalarTower.toAlgHom ℤ (𝓞 K) K) x.2⟩
      invFun := fun y ↦
        have hy_root : aeval (y : K) f = 0 := by
          have hy' := aeval_eq_zero_of_mem_rootSet y.2
          change aeval (y : K) (f.map (algebraMap ℤ ℚ)) = 0 at hy'
          rwa [aeval_map_algebraMap] at hy'
        have hy_mem : (y : K) ∈ f.aroots K := mem_aroots.mpr ⟨hf_monic.ne_zero, hy_root⟩
        let x : 𝓞 K := ⟨(y : K), roots_mem_integralClosure hf_monic hy_mem⟩
        ⟨x, by
          rw [hf_monic.mem_rootSet]
          apply NumberField.RingOfIntegers.coe_injective
          rw [map_zero, ← IsScalarTower.toAlgHom_apply ℤ (𝓞 K) K (aeval x f), ← aeval_algHom_apply]
          exact hy_root⟩
      left_inv := fun x ↦ by
        ext
        rfl
      right_inv := fun y ↦ by
        ext
        rfl }
  have htrans_OK : MulAction.IsPretransitive (K ≃ₐ[ℚ] K) (f.rootSet (𝓞 K)) := by
    have htrans_K : MulAction.IsPretransitive (K ≃ₐ[ℚ] K) (fq.rootSet K) :=
      (TauCeti.isPretransitive_algEquiv_rootSet_iff_gal K).mpr
        (Gal.galAction_isPretransitive fq K hf_irr)
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := htrans_K.exists_smul_eq (rootEquiv x) (rootEquiv y)
    refine ⟨σ, Subtype.ext (NumberField.RingOfIntegers.ext ?_)⟩
    have h1 := congrArg Subtype.val hσ
    change σ (algebraMap (𝓞 K) K (x : 𝓞 K)) = algebraMap (𝓞 K) K (y : 𝓞 K) at h1
    change algebraMap (𝓞 K) K (σ • (x : 𝓞 K)) = algebraMap (𝓞 K) K (y : 𝓞 K)
    rw [NumberField.algebraMap_smul_eq_apply]
    exact h1
  have hcard_OK : (f.rootSet (𝓞 K)).ncard = f.natDegree := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr rootEquiv, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hsep (IsSplittingField.splits K fq), hf_monic.natDegree_map]
  have hmorse : ∀ m : MaximalSpectrum (𝓞 K),
      (f.rootSet (𝓞 K)).ncard ≤ (f.rootSet (𝓞 K ⧸ m.asIdeal)).ncard + 1 := by
    intro m
    let _ : Field (𝓞 K ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    let π : 𝓞 K →+* 𝓞 K ⧸ m.asIdeal := Ideal.Quotient.mk m.asIdeal
    have hf_splits_F : (f.map (algebraMap ℤ (𝓞 K ⧸ m.asIdeal))).Splits := by
      have heq : f.map (algebraMap ℤ (𝓞 K ⧸ m.asIdeal)) =
          (f.map (algebraMap ℤ (𝓞 K))).map π := by
        rw [Polynomial.map_map]
        rfl
      rw [heq]
      exact hf_splits_OK.map π
    rw [hcard_OK]
    exact natDegree_le_ncard_rootSet_add_one (𝓞 K ⧸ m.asIdeal) hd hf_monic hf_dvd hf_splits_F
  have hsurj_OK : Function.Surjective (MulAction.toPermHom (K ≃ₐ[ℚ] K) (f.rootSet (𝓞 K))) :=
    hf_splits_OK.surjective_toPermHom_of_iSup_inertia_eq_top hmorse
      (NumberField.iSup_inertia_eq_top (K ≃ₐ[ℚ] K))
  refine (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom K).mpr
    ⟨hsep, fun π ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hsurj_OK (rootEquiv.symm.permCongr π)
  refine ⟨Gal.restrict fq K σ, ?_⟩
  ext x
  have hx := Equiv.Perm.ext_iff.mp hσ (rootEquiv.symm x)
  have hcoe : (((MulAction.toPermHom (K ≃ₐ[ℚ] K) (f.rootSet (𝓞 K)) σ (rootEquiv.symm x) :
      f.rootSet (𝓞 K)) : 𝓞 K) : K) = σ (x : K) := by
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply]
    change algebraMap (𝓞 K) K (σ • (rootEquiv.symm x : 𝓞 K)) = σ (x : K)
    rw [NumberField.algebraMap_smul_eq_apply]
    rfl
  have hperm : (((rootEquiv.symm.permCongr π (rootEquiv.symm x) :
      f.rootSet (𝓞 K)) : 𝓞 K) : K) = (π x : K) := by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hval := congrArg (fun z : f.rootSet (𝓞 K) ↦ ((z : 𝓞 K) : K)) hx
  rw [Gal.galActionHom_restrict, ← hcoe, hval, hperm]

/-- Unified Morse-theory criterion: for any $d \ge 2$ and any monic polynomial $f \in \mathbb{Z}[X]$
dividing $X^d - X^{d-1} - 1$ that is irreducible over $\mathbb{Q}$, the Galois group of $f$ over
$\mathbb{Q}$ is the full symmetric group. -/
theorem hasFullSymmetricGaloisGroup_of_dvd_narayanaTrinomial {d : ℕ} (hd : 2 ≤ d)
    {f : ℤ[X]} (hf_monic : f.Monic) (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hf_dvd : f ∣ narayanaTrinomial d) :
    (f.map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup := by
  have : NumberField (f.map (algebraMap ℤ ℚ)).SplittingField := {}
  have : IsGalois ℚ (f.map (algebraMap ℤ ℚ)).SplittingField :=
    IsGalois.of_separable_splitting_field (PerfectField.separable_of_irreducible hf_irr)
  exact hasFullSymmetricGaloisGroup_aux (f.map (algebraMap ℤ ℚ)).SplittingField
    hd hf_monic hf_irr hf_dvd

/-! ### Proposition 8.3 Main Theorems -/

/-- **Proposition 8.3(1) (`arXiv:2206.00750v1`)**: for $d \ge 2$ with $d \not\equiv 5 \pmod 6$,
$X^d - X^{d-1} - 1$ has full symmetric Galois group over $\mathbb{Q}$. -/
theorem hasFullSymmetricGaloisGroup_narayanaTrinomial {d : ℕ} (hd : 2 ≤ d)
    (hd6 : d % 6 ≠ 5) :
    ((narayanaTrinomial d).map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup :=
  hasFullSymmetricGaloisGroup_of_dvd_narayanaTrinomial hd (narayanaTrinomial_monic hd)
    (irreducible_map_narayanaTrinomial_of_mod_six_ne_five hd hd6) dvd_rfl

/-- Corollary of Proposition 8.3(1): for $d \ge 2$ with $d \not\equiv 5 \pmod 6$, the Galois group
of $X^d - X^{d-1} - 1$ over $\mathbb{Q}$ is isomorphic to $S_d$. -/
theorem nonempty_mulEquiv_gal_narayanaTrinomial {d : ℕ} (hd : 2 ≤ d) (hd6 : d % 6 ≠ 5) :
    Nonempty (((narayanaTrinomial d).map (algebraMap ℤ ℚ)).Gal ≃* Equiv.Perm (Fin d)) := by
  have hdeg : ((narayanaTrinomial d).map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [(narayanaTrinomial_monic hd).natDegree_map, narayanaTrinomial_natDegree hd]
  obtain ⟨e⟩ := (hasFullSymmetricGaloisGroup_narayanaTrinomial hd hd6).nonempty_mulEquiv
  exact ⟨e.trans (Equiv.permCongrHom (finCongr hdeg))⟩

/-- **Proposition 8.3(2) (`arXiv:2206.00750v1`)**, explicit factor form: for $d \equiv 5 \pmod 6$,
`narayanaFactor d` has full symmetric Galois group over $\mathbb{Q}$. -/
theorem hasFullSymmetricGaloisGroup_narayanaFactor {d : ℕ} (hd : d % 6 = 5) :
    ((narayanaFactor d).map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup :=
  hasFullSymmetricGaloisGroup_of_dvd_narayanaTrinomial (d := d) (by omega) (narayanaFactor_monic hd)
    (irreducible_map_narayanaFactor hd)
    ⟨X ^ 2 - X + 1, by rw [mul_comm, mul_narayanaFactor_eq_narayanaTrinomial hd]⟩

/-- Corollary of Proposition 8.3(2): for $d \equiv 5 \pmod 6$, the Galois group of
`narayanaFactor d` over $\mathbb{Q}$ is isomorphic to $S_{d-2}$. -/
theorem nonempty_mulEquiv_gal_narayanaFactor {d : ℕ} (hd : d % 6 = 5) :
    Nonempty (((narayanaFactor d).map (algebraMap ℤ ℚ)).Gal ≃* Equiv.Perm (Fin (d - 2))) := by
  have hdeg : ((narayanaFactor d).map (algebraMap ℤ ℚ)).natDegree = d - 2 := by
    rw [(narayanaFactor_monic hd).natDegree_map, narayanaFactor_natDegree hd]
  obtain ⟨e⟩ := (hasFullSymmetricGaloisGroup_narayanaFactor hd).nonempty_mulEquiv
  exact ⟨e.trans (Equiv.permCongrHom (finCongr hdeg))⟩

/-- **Proposition 8.3(2) (`arXiv:2206.00750v1`)**, existential factor form: for
$d \equiv 5 \pmod 6$, $X^d - X^{d-1} - 1$ factors as $(X^2 - X + 1) f$ where $f \in \mathbb{Z}[X]$
is monic of degree $d - 2$, irreducible over $\mathbb{Z}$ and $\mathbb{Q}$, and has full
symmetric Galois group over $\mathbb{Q}$. -/
theorem exists_factor_narayanaTrinomial_of_mod_six_eq_five {d : ℕ} (hd : d % 6 = 5) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d - 2 ∧
      (X ^ 2 - X + 1 : ℤ[X]) * f = narayanaTrinomial d ∧
      Irreducible f ∧ Irreducible (f.map (algebraMap ℤ ℚ)) ∧
      (f.map (algebraMap ℤ ℚ)).HasFullSymmetricGaloisGroup :=
  ⟨narayanaFactor d, narayanaFactor_monic hd, narayanaFactor_natDegree hd,
    mul_narayanaFactor_eq_narayanaTrinomial hd, irreducible_narayanaFactor hd,
    irreducible_map_narayanaFactor hd, hasFullSymmetricGaloisGroup_narayanaFactor hd⟩

end Papers.arxiv_2206_00750
