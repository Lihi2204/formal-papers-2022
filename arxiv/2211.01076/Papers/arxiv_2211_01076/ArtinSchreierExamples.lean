module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076,
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.FermatSupercongruence
public import Papers.arxiv_2211_01076.WilsonSupercongruence

import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# Artin–Schreier Primes and Second-Derivative Calculations

Formalization of Section 6 of Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic
derivatives and strange factorizations*, Journal de Théorie des Nombres de Bordeaux (2024),
`arXiv:2211.01076`. For every prime `p > 2` and nonzero `m : ZMod p`, the Artin–Schreier
polynomial `℘ = X ^ p - X - C m` over `ZMod p` is monic irreducible of degree `p`, is a Wilson
prime, and satisfies all nine pure and mixed second-derivative conditions `(i)`–`(iii-ii)` by
explicit formulas and divisibility estimates.

## Main declarations

* `artinSchreierPrime`, `artinSchreierPrime_def`: the Artin–Schreier polynomial `X ^ p - X - C m`
  over `ZMod p`.
* `monic_artinSchreierPrime`, `natDegree_artinSchreierPrime`, `irreducible_artinSchreierPrime`,
  `isWilsonPrime_artinSchreierPrime`, `wilson_supercongruence_artinSchreierPrime`: monicity,
  degree `p`, irreducibility, Wilson-prime property, and modulo `℘ ^ (p - 1)` Wilson
  supercongruence.
* `(i)` `derivative_artinSchreierPrime`, `derivative_derivative_artinSchreierPrime`: usual
  derivatives of `℘`.
* `(iii)` `teichDiffQuot_artinSchreierPrime`, `teichDiffQuotIter_two_artinSchreierPrime`,
  `eval_teichDiffQuotIter_two_artinSchreierPrime`: explicit Teichmüller difference quotients of
  `℘` over `ResField (ZMod p) ℘`.
* `(ii)` `fermatQuotient_X_artinSchreierPrime`,
  `pow_sub_two_dvd_fermatQuotient_iter_two_X_artinSchreierPrime`,
  `dvd_fermatQuotient_iter_two_X_artinSchreierPrime`: exact Fermat quotient of `X` modulo `℘` and
  `℘ ^ (p - 2)` divisibility of its second iterate.
* Mixed conditions `(i-ii)` through `(iii-ii)`:
  `pow_sub_two_dvd_derivative_fermatQuotient_X_artinSchreierPrime`,
  `dvd_derivative_fermatQuotient_X_artinSchreierPrime`,
  `fermatQuotient_derivative_artinSchreierPrime`, `derivative_teichDiffQuot_artinSchreierPrime`,
  `eval_derivative_teichDiffQuot_artinSchreierPrime`,
  `teichDiffQuot_derivative_artinSchreierPrime`,
  `dvd_fermatQuotientExt_teichDiffQuot_artinSchreierPrime`,
  `eval_fermatQuotientExt_teichDiffQuot_artinSchreierPrime`,
  `dvd_teichDiffQuot_fermatQuotient_X_artinSchreierPrime`,
  `eval_teichDiffQuot_fermatQuotient_X_artinSchreierPrime`.
* `fermatQuotient_X_artinSchreierPrime_three_one`,
  `fermatQuotient_X_artinSchreierPrime_ne_unshifted`,
  `fermatQuotient_X_artinSchreierPrime_ne_unshifted_ico_one`,
  `fermatQuotient_X_artinSchreierPrime_ne_printed`,
  `artinSchreierExamples_nonvacuity_zmod_three`: concrete `p = 3`, `m = 1` evaluation and
  non-vacuity benchmark, plus general-`p > 2` refutations of the Section 6 exponent typo.

## Source correspondence

* `main.tex` (Section 6, lines 312–335):
  * Line 314–315: `artinSchreierPrime`, `monic_artinSchreierPrime`,
    `natDegree_artinSchreierPrime`, `irreducible_artinSchreierPrime`,
    `isWilsonPrime_artinSchreierPrime`, `wilson_supercongruence_artinSchreierPrime`.
  * `(i)` (line 317): `derivative_artinSchreierPrime`,
    `derivative_derivative_artinSchreierPrime`.
  * `(iii)` (line 319): `teichDiffQuot_artinSchreierPrime`,
    `teichDiffQuotIter_two_artinSchreierPrime`, `eval_teichDiffQuotIter_two_artinSchreierPrime`.
  * `(ii)` (line 321): `fermatQuotient_X_artinSchreierPrime`,
    `pow_sub_two_dvd_fermatQuotient_iter_two_X_artinSchreierPrime`,
    `dvd_fermatQuotient_iter_two_X_artinSchreierPrime`.
  * `(i-ii)` (line 323): `pow_sub_two_dvd_derivative_fermatQuotient_X_artinSchreierPrime`,
    `dvd_derivative_fermatQuotient_X_artinSchreierPrime`.
  * `(ii-i)` (line 325): `fermatQuotient_derivative_artinSchreierPrime`.
  * `(i-iii)` (line 327): `derivative_teichDiffQuot_artinSchreierPrime`,
    `eval_derivative_teichDiffQuot_artinSchreierPrime`.
  * `(iii-i)` (line 329): `teichDiffQuot_derivative_artinSchreierPrime`.
  * `(ii-iii)` (line 331): `dvd_fermatQuotientExt_teichDiffQuot_artinSchreierPrime`,
    `eval_fermatQuotientExt_teichDiffQuot_artinSchreierPrime`.
  * `(iii-ii)` (line 333): `dvd_teichDiffQuot_fermatQuotient_X_artinSchreierPrime`,
    `eval_teichDiffQuot_fermatQuotient_X_artinSchreierPrime`.
  * Concrete `p = 3`, `m = 1` benchmark and general-`p` unshifted-sum refutations:
    `fermatQuotient_X_artinSchreierPrime_three_one`,
    `fermatQuotient_X_artinSchreierPrime_ne_unshifted`,
    `fermatQuotient_X_artinSchreierPrime_ne_unshifted_ico_one`,
    `fermatQuotient_X_artinSchreierPrime_ne_printed`,
    `artinSchreierExamples_nonvacuity_zmod_three`.

## Source notes

* `main.tex`, Section 6, line 321 (`arXiv:2211.01076`):
  The displayed formula for `Q_℘(t) = (t ^ (p ^ p) - t) / (t ^ p - t - m)` over `𝔽_p[t]`
  is written as `℘ ^ (p ^ (p - 1)) + ℘ ^ (p ^ (p - 2)) + ⋯ + ℘ ^ (p - 1) + 1`, omitting `- 1`
  from the exponents of `℘` for the terms `℘ ^ (p ^ j - 1)` with `j ≥ 2` (which would give
  degree `p ^ p` instead of `p ^ p - p`). The exact identity is
  `Q_℘(t) = ∑ j ∈ Finset.range p, ℘ ^ (p ^ j - 1)` (`fermatQuotient_X_artinSchreierPrime`),
  under which all subsequent deductions in Section 6 remain valid. For every prime `p > 2` and
  `m : ZMod p`, `fermatQuotient_X_artinSchreierPrime_ne_unshifted`,
  `fermatQuotient_X_artinSchreierPrime_ne_unshifted_ico_one`, and
  `fermatQuotient_X_artinSchreierPrime_ne_printed` prove that `Q_℘(t)` differs from
  `∑ j ∈ Finset.range p, ℘ ^ (p ^ j)`, `(∑ j ∈ Finset.Ico 1 p, ℘ ^ (p ^ j)) + 1`, and the
  printed truncation `(∑ j ∈ Finset.Ico 2 p, ℘ ^ (p ^ j)) + ℘ ^ (p - 1) + 1` (degree `p ^ p`
  vs. `p ^ p - p`). For `p = 3`, `m = 1`, `fermatQuotient_X_artinSchreierPrime_three_one` proves
  `Q_℘(t) = ℘ ^ 8 + ℘ ^ 2 + 1` (degree `24`) and
  `Q_℘(t) ≠ ℘ ^ (3 ^ 2) + ℘ ^ (3 ^ 1) + ℘ ^ (3 - 1) + 1` (degree `27`).
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Definition and Basic Properties of Artin–Schreier Primes -/

section Basic

/-- The Artin–Schreier polynomial `X ^ p - X - C m` in `(ZMod p)[X]`. -/
noncomputable def artinSchreierPrime (p : ℕ) (m : ZMod p) : (ZMod p)[X] :=
  X ^ p - X - C m

/-- Definitional unfolding of `artinSchreierPrime`. -/
theorem artinSchreierPrime_def (p : ℕ) (m : ZMod p) :
    artinSchreierPrime p m = X ^ p - X - C m := rfl

/-- For every prime `p` and `m : ZMod p`, `artinSchreierPrime p m` is monic. -/
theorem monic_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    (artinSchreierPrime p m).Monic := by
  have hdeg : (X + C m : (ZMod p)[X]).degree < (X ^ p : (ZMod p)[X]).degree := by
    rw [degree_X_pow, degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [artinSchreierPrime_def, sub_sub]
  exact (monic_X_pow p).sub_of_left hdeg

/-- For every prime `p` and `m : ZMod p`, `(artinSchreierPrime p m).natDegree = p`. -/
theorem natDegree_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    (artinSchreierPrime p m).natDegree = p := by
  rw [artinSchreierPrime_def, natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]

/-- For every prime `p` and nonzero `m : ZMod p`, `artinSchreierPrime p m` is irreducible. -/
theorem irreducible_artinSchreierPrime {p : ℕ} [Fact p.Prime] {m : ZMod p} (hm : m ≠ 0) :
    Irreducible (artinSchreierPrime p m) := by
  rw [artinSchreierPrime_def]
  refine TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p fun w hw ↦ hm ?_
  rw [← hw, ZMod.pow_card, sub_self]

/-- For every `p : ℕ` and `m : ZMod p`, the formal derivative of `artinSchreierPrime p m` equals
`-1`. -/
theorem derivative_artinSchreierPrime (p : ℕ) (m : ZMod p) :
    derivative (artinSchreierPrime p m) = -1 := by
  rw [artinSchreierPrime_def, derivative_sub, derivative_sub, derivative_X_pow, derivative_X,
    derivative_C, sub_zero, ZMod.natCast_self, C_0, zero_mul, zero_sub]

/-- For every `p : ℕ` and `m : ZMod p`, the second formal derivative of `artinSchreierPrime p m`
vanishes. -/
theorem derivative_derivative_artinSchreierPrime (p : ℕ) (m : ZMod p) :
    derivative (derivative (artinSchreierPrime p m)) = 0 := by
  rw [derivative_artinSchreierPrime, map_neg, derivative_one, neg_zero]

/-- For every prime `p > 2` and nonzero `m : ZMod p`, `artinSchreierPrime p m` is a Wilson prime
in `(ZMod p)[X]`. -/
theorem isWilsonPrime_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {m : ZMod p} (hm : m ≠ 0) :
    IsWilsonPrime (ZMod p) (artinSchreierPrime p m) := by
  have hchar : 2 < ringChar (ZMod p) := by rwa [ZMod.ringChar_zmod_n p]
  exact (isWilsonPrime_iff_derivative_derivative_eq_zero hchar
    (monic_artinSchreierPrime p m) (irreducible_artinSchreierPrime hm)).mpr
    (derivative_derivative_artinSchreierPrime p m)

/-- For every prime `p > 2` and nonzero `m : ZMod p`, `artinSchreierPrime p m ^ (p - 1)` divides
`carlitzSmallProd (ZMod p) p + 1`. -/
theorem wilson_supercongruence_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {m : ZMod p} (hm : m ≠ 0) :
    artinSchreierPrime p m ^ (p - 1) ∣ carlitzSmallProd (ZMod p) p + 1 := by
  have hchar : 2 < ringChar (ZMod p) := by rwa [ZMod.ringChar_zmod_n p]
  have h := wilson_pow_char_sub_one_dvd_of_isWilsonPrime hchar (monic_artinSchreierPrime p m)
    (irreducible_artinSchreierPrime hm) (isWilsonPrime_artinSchreierPrime hp hm)
  rwa [ZMod.ringChar_zmod_n p, natDegree_artinSchreierPrime p m] at h

end Basic

/-! ### 2. Residue Field Helpers -/

section Helpers

private lemma nontrivial_resField_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    Nontrivial (ResField (ZMod p) (artinSchreierPrime p m)) := by
  refine Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp fun hu ↦ ?_)
  have hdeg : (artinSchreierPrime p m).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_artinSchreierPrime p m] at hdeg
  exact (Fact.out : p.Prime).ne_zero hdeg

private lemma charP_resField_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    CharP (ResField (ZMod p) (artinSchreierPrime p m)) p := by
  have _ := nontrivial_resField_artinSchreierPrime p m
  exact charP_of_injective_algebraMap' (ZMod p) p

private lemma natCard_pow_natDegree_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    Nat.card (ZMod p) ^ (artinSchreierPrime p m).natDegree = p ^ p := by
  rw [Nat.card_zmod, natDegree_artinSchreierPrime p m]

private lemma teichmullerRep_pow_sub_self (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    teichmullerRep (ZMod p) (artinSchreierPrime p m) ^ p -
        teichmullerRep (ZMod p) (artinSchreierPrime p m) =
      algebraMap (ZMod p) (ResField (ZMod p) (artinSchreierPrime p m)) m := by
  have h0 := eval_map_teichmullerRep (ZMod p) (artinSchreierPrime p m)
  rw [congrArg (Polynomial.map _) (artinSchreierPrime_def p m), Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, eval_sub, eval_sub,
    eval_pow, eval_X, eval_C, sub_eq_zero] at h0
  exact h0

private lemma X_sub_C_mul_sub_one_eq_map (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    (X - C θ) * ((X - C θ) ^ (p - 1) - 1) = ℘.map (algebraMap (ZMod p) L) := by
  intro ℘ L θ
  have _ : CharP L p := charP_resField_artinSchreierPrime p m
  have _ : CharP L[X] p := Polynomial.charP
  have hmap : ℘.map (algebraMap (ZMod p) L) =
      X ^ p - X - C (algebraMap (ZMod p) L m) := by
    rw [congrArg (Polynomial.map (algebraMap (ZMod p) L)) (artinSchreierPrime_def p m),
      Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C]
  calc (X - C θ) * ((X - C θ) ^ (p - 1) - 1)
    _ = (X - C θ) ^ p - (X - C θ) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    _ = (X ^ p - C (θ ^ p)) - (X - C θ) := by rw [sub_pow_char, ← C_pow]
    _ = X ^ p - X - C (θ ^ p - θ) := by rw [C_sub]; ring
    _ = ℘.map (algebraMap (ZMod p) L) := by rw [teichmullerRep_pow_sub_self p m, hmap]

end Helpers

/-! ### 3. Pure Conditions `(ii)` and `(iii)` -/

section PureCalculations

/-- Exact first Teichmüller difference quotient of `artinSchreierPrime p m` over its residue
ring `ResField (ZMod p) (artinSchreierPrime p m)`. -/
theorem teichDiffQuot_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    teichDiffQuot θ ℘L = (X - C θ) ^ (p - 1) - 1 := by
  intro ℘ L θ ℘L
  have _ := nontrivial_resField_artinSchreierPrime p m
  have hθ : ℘L.eval θ = 0 := eval_map_teichmullerRep (ZMod p) ℘
  dsimp only [℘L]
  rw [teichDiffQuot_def, hθ, map_zero, sub_zero, ← X_sub_C_mul_sub_one_eq_map p m,
    mul_divByMonic_cancel_left _ (monic_X_sub_C θ)]

/-- Exact second iterated Teichmüller difference quotient of `artinSchreierPrime p m` over
`ResField (ZMod p) (artinSchreierPrime p m)`. -/
theorem teichDiffQuotIter_two_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    teichDiffQuotIter θ 2 ℘L = (X - C θ) ^ (p - 2) := by
  intro ℘ L θ ℘L
  have _ := nontrivial_resField_artinSchreierPrime p m
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hev : (((X - C θ) ^ (p - 1) - 1 : L[X]).eval θ) = -1 := by simp [hp1]
  rw [teichDiffQuotIter_succ, teichDiffQuotIter_one, teichDiffQuot_artinSchreierPrime p m,
    teichDiffQuot_def, hev, map_neg, map_one, sub_neg_eq_add, sub_add_cancel]
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : (X - C θ) ^ (p - 1) = (X - C θ) * (X - C θ) ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 from by omega]
  rw [hpow, mul_divByMonic_cancel_left _ (monic_X_sub_C θ)]

/-- For every prime `p > 2` and `m : ZMod p`, the second iterated Teichmüller difference quotient
of `artinSchreierPrime p m` vanishes at `teichmullerRep (ZMod p) (artinSchreierPrime p m)`. -/
theorem eval_teichDiffQuotIter_two_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    (teichDiffQuotIter θ 2 ℘L).eval θ = 0 := by
  intro ℘ L θ ℘L
  rw [teichDiffQuotIter_two_artinSchreierPrime p m, eval_pow, eval_sub, eval_X, eval_C, sub_self,
    zero_pow (by omega)]

/-- Exact closed form for `fermatQuotient (ZMod p) (artinSchreierPrime p m) X`:
`∑ j ∈ Finset.range p, (artinSchreierPrime p m) ^ (p ^ j - 1)`. -/
theorem fermatQuotient_X_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    fermatQuotient (ZMod p) (artinSchreierPrime p m) X =
      ∑ j ∈ Finset.range p, artinSchreierPrime p m ^ (p ^ j - 1) := by
  set ℘ := artinSchreierPrime p m
  have _ : CharP (ZMod p)[X] p := Polynomial.charP
  have hm_pow : ∀ j : ℕ, m ^ (p ^ j) = m := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hstep : ∀ j : ℕ,
      (X : (ZMod p)[X]) ^ (p ^ (j + 1)) - X ^ (p ^ j) = ℘ ^ (p ^ j) + C m := fun j ↦ by
    have hXp : (X : (ZMod p)[X]) ^ p - X = ℘ + C m := by
      dsimp only [℘]
      rw [artinSchreierPrime_def]
      ring
    calc (X : (ZMod p)[X]) ^ (p ^ (j + 1)) - X ^ (p ^ j)
      _ = (X ^ p) ^ (p ^ j) - X ^ (p ^ j) := by rw [pow_succ', pow_mul]
      _ = (X ^ p - X) ^ (p ^ j) := (sub_pow_char_pow _ _ _).symm
      _ = (℘ + C m) ^ (p ^ j) := by rw [hXp]
      _ = ℘ ^ (p ^ j) + C (m ^ (p ^ j)) := by rw [add_pow_char_pow, ← C_pow]
      _ = ℘ ^ (p ^ j) + C m := by rw [hm_pow j]
  have htele : (X : (ZMod p)[X]) ^ (p ^ p) - X =
      ∑ j ∈ Finset.range p, (℘ ^ (p ^ j) + C m) := by
    have hsum := Finset.sum_range_sub (fun j ↦ (X : (ZMod p)[X]) ^ (p ^ j)) p
    rw [pow_zero, pow_one] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ hstep j
  have hp_nsmul : p • (C m : (ZMod p)[X]) = 0 := by
    rw [nsmul_eq_mul, ← map_natCast C, ZMod.natCast_self, C_0, zero_mul]
  have hmul : ℘ * ∑ j ∈ Finset.range p, ℘ ^ (p ^ j - 1) = X ^ (p ^ p) - X := by
    rw [htele, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, hp_nsmul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow j p (Fact.out : p.Prime).pos)]
  rw [fermatQuotient_def, natCard_pow_natDegree_artinSchreierPrime p m, ← hmul,
    mul_divByMonic_cancel_left _ (monic_artinSchreierPrime p m)]

private lemma pow_sub_one_dvd_fermatQuotient_pow (p : ℕ) [Fact p.Prime] (m : ZMod p)
    {r : ℕ} (hr : 1 ≤ r) :
    artinSchreierPrime p m ^ (r - 1) ∣
      fermatQuotient (ZMod p) (artinSchreierPrime p m) (artinSchreierPrime p m ^ r) := by
  set ℘ := artinSchreierPrime p m
  have hpp : 1 ≤ p ^ p := Nat.one_le_pow p p (Fact.out : p.Prime).pos
  have hfac : (℘ ^ r) ^ (p ^ p) - ℘ ^ r =
      ℘ * (℘ ^ (r - 1) * ((℘ ^ r) ^ (p ^ p - 1) - 1)) := by
    have h1 : (℘ ^ r) ^ (p ^ p) = ℘ ^ r * (℘ ^ r) ^ (p ^ p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpp]
    have h2 : ℘ ^ r = ℘ * ℘ ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [h1, ← mul_sub_one, h2, mul_assoc]
  rw [fermatQuotient_def, natCard_pow_natDegree_artinSchreierPrime p m, hfac,
    mul_divByMonic_cancel_left _ (monic_artinSchreierPrime p m)]
  exact dvd_mul_right _ _

/-- For every prime `p` and `m : ZMod p`, `℘ ^ (p - 2)` divides
`fermatQuotient (ZMod p) ℘ (fermatQuotient (ZMod p) ℘ X)` where `℘ = artinSchreierPrime p m`. -/
theorem pow_sub_two_dvd_fermatQuotient_iter_two_X_artinSchreierPrime (p : ℕ) [Fact p.Prime]
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    ℘ ^ (p - 2) ∣ fermatQuotient (ZMod p) ℘ (fermatQuotient (ZMod p) ℘ X) := by
  intro ℘
  rw [fermatQuotient_X_artinSchreierPrime p m, ← fermatQuotientLinearMap_apply (ZMod p) ℘,
    map_sum]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | k
  · rw [pow_zero, Nat.sub_self, pow_zero, fermatQuotientLinearMap_apply, ← C_1, fermatQuotient_C]
    exact dvd_zero _
  · have hp_ge : p ≤ p ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.succ_pos k)
    have hr : 1 ≤ p ^ (k + 1) - 1 := Nat.le_sub_of_add_le ((Fact.out : p.Prime).two_le.trans hp_ge)
    have hle : p - 2 ≤ p ^ (k + 1) - 1 - 1 := by omega
    exact dvd_trans (pow_dvd_pow ℘ hle) (pow_sub_one_dvd_fermatQuotient_pow p m hr)

/-- For every prime `p > 2` and `m : ZMod p`, `℘` divides
`fermatQuotient (ZMod p) ℘ (fermatQuotient (ZMod p) ℘ X)` where `℘ = artinSchreierPrime p m`. -/
theorem dvd_fermatQuotient_iter_two_X_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    ℘ ∣ fermatQuotient (ZMod p) ℘ (fermatQuotient (ZMod p) ℘ X) :=
  dvd_trans (dvd_pow_self _ (by omega))
    (pow_sub_two_dvd_fermatQuotient_iter_two_X_artinSchreierPrime p m)

end PureCalculations

/-! ### 4. Mixed Second-Derivative Conditions `(i-ii)` through `(iii-ii)` -/

section MixedCalculations

/-- For every prime `p` and `m : ZMod p`, `℘ ^ (p - 2)` divides
`derivative (fermatQuotient (ZMod p) ℘ X)` where `℘ = artinSchreierPrime p m`. -/
theorem pow_sub_two_dvd_derivative_fermatQuotient_X_artinSchreierPrime (p : ℕ) [Fact p.Prime]
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    ℘ ^ (p - 2) ∣ derivative (fermatQuotient (ZMod p) ℘ X) := by
  intro ℘
  rw [fermatQuotient_X_artinSchreierPrime p m, map_sum]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | k
  · simp
  · have hp_ge : p ≤ p ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.succ_pos k)
    have hle : p - 2 ≤ p ^ (k + 1) - 1 - 1 := by omega
    rw [derivative_pow]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow ℘ hle) _) (derivative ℘)

/-- For every prime `p > 2` and `m : ZMod p`, `℘` divides `derivative (fermatQuotient (ZMod p) ℘ X)`
where `℘ = artinSchreierPrime p m`. -/
theorem dvd_derivative_fermatQuotient_X_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    ℘ ∣ derivative (fermatQuotient (ZMod p) ℘ X) :=
  dvd_trans (dvd_pow_self _ (by omega))
    (pow_sub_two_dvd_derivative_fermatQuotient_X_artinSchreierPrime p m)

/-- For every prime `p` and `m : ZMod p`,
`fermatQuotient (ZMod p) (artinSchreierPrime p m) (derivative (artinSchreierPrime p m)) = 0`. -/
theorem fermatQuotient_derivative_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    fermatQuotient (ZMod p) ℘ (derivative ℘) = 0 := by
  intro ℘
  rw [derivative_artinSchreierPrime, ← C_1, ← C_neg, fermatQuotient_C]

/-- Explicit derivative of the first Teichmüller difference quotient of `artinSchreierPrime p m`
over `ResField (ZMod p) (artinSchreierPrime p m)`. -/
theorem derivative_teichDiffQuot_artinSchreierPrime (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    derivative (teichDiffQuot θ ℘L) = C ((p - 1 : ℕ) : L) * (X - C θ) ^ (p - 2) := by
  intro ℘ L θ ℘L
  rw [teichDiffQuot_artinSchreierPrime p m, derivative_sub, derivative_one, sub_zero,
    derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, C_eq_natCast,
    Nat.sub_sub]

/-- For every prime `p > 2` and `m : ZMod p`, `derivative (teichDiffQuot θ ℘L)` vanishes at `θ`. -/
theorem eval_derivative_teichDiffQuot_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    (derivative (teichDiffQuot θ ℘L)).eval θ = 0 := by
  intro ℘ L θ ℘L
  rw [derivative_teichDiffQuot_artinSchreierPrime p m]
  dsimp only [℘, θ]
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_C, sub_self, zero_pow (by omega),
    mul_zero]

/-- For every `p : ℕ` and `m : ZMod p`, the Teichmüller difference quotient of
`(derivative (artinSchreierPrime p m)).map (algebraMap (ZMod p) L)` vanishes identically. -/
theorem teichDiffQuot_derivative_artinSchreierPrime (p : ℕ) (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    teichDiffQuot θ ((derivative ℘).map (algebraMap (ZMod p) L)) = 0 := by
  intro ℘ L θ
  rw [derivative_artinSchreierPrime, Polynomial.map_neg, Polynomial.map_one, ← C_1, ← C_neg,
    teichDiffQuot_C]

/-- For every prime `p` and nonzero `m : ZMod p`, `(X - C θ) ^ (p - 2)` divides
`fermatQuotientExt (ZMod p) L ℘ (teichDiffQuot θ ℘L)` in `L[X]`, where `℘ = artinSchreierPrime p m`,
`L = ResField (ZMod p) ℘`, `θ = teichmullerRep (ZMod p) ℘`, and
`℘L = ℘.map (algebraMap (ZMod p) L)`. -/
theorem dvd_fermatQuotientExt_teichDiffQuot_artinSchreierPrime {p : ℕ} [Fact p.Prime]
    {m : ZMod p} (hm : m ≠ 0) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let _ : Field L := resFieldField (irreducible_artinSchreierPrime hm)
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    (X - C θ) ^ (p - 2) ∣ fermatQuotientExt (ZMod p) L ℘ (teichDiffQuot θ ℘L) := by
  intro ℘ L _ θ ℘L
  set b : L[X] := teichDiffQuot θ ℘L
  have hirr : Irreducible ℘ := irreducible_artinSchreierPrime hm
  have hmon : ℘.Monic := monic_artinSchreierPrime p m
  have hcard : Nat.card L = Nat.card (ZMod p) ^ ℘.natDegree := natCard_resField_eq hirr.ne_zero
  have hb_eq : b = (X - C θ) ^ (p - 1) - 1 := teichDiffQuot_artinSchreierPrime p m
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hdeg : ((X - C θ : L[X]) ^ (p - 1)).natDegree = (1 : L[X]).natDegree :=
      congrArg natDegree (sub_eq_zero.mp (hb0 ▸ hb_eq.symm))
    rw [(monic_X_sub_C θ).natDegree_pow, natDegree_X_sub_C, natDegree_one] at hdeg
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  have h℘L_eq : ℘L = (X - C θ) * b := by
    have h := X_sub_C_mul_teichDiffQuot θ ℘L
    rw [eval_map_teichmullerRep (ZMod p) ℘, map_zero, sub_zero] at h
    exact h.symm
  have hmul := mul_fermatQuotientExt_eq hcard hmon hirr b
  change ℘L * fermatQuotientExt (ZMod p) L ℘ b =
    b ^ (Nat.card (ZMod p) ^ ℘.natDegree) - b at hmul
  rw [natCard_pow_natDegree_artinSchreierPrime p m, h℘L_eq, mul_assoc, mul_left_comm] at hmul
  have hpp : 1 ≤ p ^ p := Nat.one_le_pow p p (Fact.out : p.Prime).pos
  have hsub_eq : b ^ (p ^ p) - b = b * (b ^ (p ^ p - 1) - 1) := by
    have h1 : b ^ (p ^ p) = b * b ^ (p ^ p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpp]
    rw [h1, ← mul_sub_one]
  have hXmul : (X - C θ) * fermatQuotientExt (ZMod p) L ℘ b = b ^ (p ^ p - 1) - 1 :=
    mul_left_cancel₀ hb_ne (hmul.trans hsub_eq)
  have hneg1 : (-1 : L[X]) ^ (p ^ p - 1) = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · have _ : CharP L 2 := charP_resField_artinSchreierPrime 2 m
      have _ : CharP L[X] 2 := Polynomial.charP
      have h2 : (-1 : L[X]) = 1 := neg_eq_iff_add_eq_zero.mpr (by
        rw [one_add_one_eq_two]; exact CharP.cast_eq_zero L[X] 2)
      rw [h2, one_pow]
    · have heven : Even (p ^ p - 1) := Nat.even_iff.mpr (by
        have hmod := Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).pow (n := p))
        omega)
      exact heven.neg_one_pow
  have hdvd_u : (X - C θ) ^ (p - 1) ∣ (X - C θ) * fermatQuotientExt (ZMod p) L ℘ b := by
    rw [hXmul]
    have hd := sub_dvd_pow_sub_pow b (-1) (p ^ p - 1)
    nth_rw 1 [hb_eq] at hd
    rw [sub_neg_eq_add, sub_add_cancel, hneg1] at hd
    exact hd
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsplit : (X - C θ) ^ (p - 1) = (X - C θ) * (X - C θ) ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 from by omega]
  rwa [hsplit, mul_dvd_mul_iff_left (X_sub_C_ne_zero θ)] at hdvd_u

/-- For every prime `p > 2` and nonzero `m : ZMod p`,
`(fermatQuotientExt (ZMod p) L ℘ (teichDiffQuot θ ℘L)).eval θ = 0`. -/
theorem eval_fermatQuotientExt_teichDiffQuot_artinSchreierPrime {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {m : ZMod p} (hm : m ≠ 0) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let _ : Field L := resFieldField (irreducible_artinSchreierPrime hm)
    let θ := teichmullerRep (ZMod p) ℘
    let ℘L := ℘.map (algebraMap (ZMod p) L)
    (fermatQuotientExt (ZMod p) L ℘ (teichDiffQuot θ ℘L)).eval θ = 0 := by
  intro ℘ L _ θ ℘L
  exact eval_eq_zero_of_dvd_of_eval_eq_zero
    (dvd_trans (dvd_pow_self _ (by omega))
      (dvd_fermatQuotientExt_teichDiffQuot_artinSchreierPrime hm))
    (by dsimp only [℘, θ]; simp)

/-- For every prime `p` and `m : ZMod p`, `(X - C θ) ^ (p - 2)` divides
`teichDiffQuot θ ((fermatQuotient (ZMod p) ℘ X).map (algebraMap (ZMod p) L))` in `L[X]`, where
`℘ = artinSchreierPrime p m`, `L = ResField (ZMod p) ℘`, and `θ = teichmullerRep (ZMod p) ℘`. -/
theorem dvd_teichDiffQuot_fermatQuotient_X_artinSchreierPrime (p : ℕ) [Fact p.Prime]
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    (X - C θ) ^ (p - 2) ∣
      teichDiffQuot θ ((fermatQuotient (ZMod p) ℘ X).map (algebraMap (ZMod p) L)) := by
  intro ℘ L θ
  set ℘L := ℘.map (algebraMap (ZMod p) L)
  have h℘L_θ : ℘L.eval θ = 0 := eval_map_teichmullerRep (ZMod p) ℘
  have hdvd_℘L : X - C θ ∣ ℘L := dvd_iff_isRoot.mpr h℘L_θ
  have hmul_℘L : ℘L = (X - C θ) * teichDiffQuot θ ℘L := by
    have h := X_sub_C_mul_teichDiffQuot θ ℘L
    rw [h℘L_θ, map_zero, sub_zero] at h
    exact h.symm
  rw [fermatQuotient_X_artinSchreierPrime p m, Polynomial.map_sum,
    ← teichDiffQuotLinearMap_apply θ, map_sum]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | k
  · rw [pow_zero, Nat.sub_self, pow_zero, Polynomial.map_one, teichDiffQuotLinearMap_apply,
      ← C_1, teichDiffQuot_C]
    exact dvd_zero _
  · have hp_ge : p ≤ p ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.succ_pos k)
    set r := p ^ (k + 1) - 1
    have hr : 1 ≤ r := Nat.le_sub_of_add_le ((Fact.out : p.Prime).two_le.trans hp_ge)
    have hle : p - 2 ≤ r - 1 := by omega
    have hpow_eval : (℘L ^ r).eval θ = 0 := by
      rw [eval_pow, h℘L_θ, zero_pow (by omega)]
    have hpow_eq : ℘L ^ r = (X - C θ) * (teichDiffQuot θ ℘L * ℘L ^ (r - 1)) := by
      calc ℘L ^ r = ℘L * ℘L ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        _ = (X - C θ) * (teichDiffQuot θ ℘L * ℘L ^ (r - 1)) := by
            nth_rw 1 [hmul_℘L]
            rw [mul_assoc]
    rw [Polynomial.map_pow, teichDiffQuotLinearMap_apply, teichDiffQuot_def, hpow_eval, map_zero,
      sub_zero, hpow_eq, mul_divByMonic_cancel_left _ (monic_X_sub_C θ)]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hle) (pow_dvd_pow_of_dvd hdvd_℘L _)) _

/-- For every prime `p > 2` and `m : ZMod p`,
`(teichDiffQuot θ ((fermatQuotient (ZMod p) ℘ X).map (algebraMap (ZMod p) L))).eval θ = 0`. -/
theorem eval_teichDiffQuot_fermatQuotient_X_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    let ℘ := artinSchreierPrime p m
    let L := ResField (ZMod p) ℘
    let θ := teichmullerRep (ZMod p) ℘
    (teichDiffQuot θ ((fermatQuotient (ZMod p) ℘ X).map (algebraMap (ZMod p) L))).eval θ = 0 := by
  intro ℘ L θ
  exact eval_eq_zero_of_dvd_of_eval_eq_zero
    (dvd_trans (dvd_pow_self _ (by omega))
      (dvd_teichDiffQuot_fermatQuotient_X_artinSchreierPrime p m))
    (by dsimp only [℘, θ]; simp)

end MixedCalculations

/-! ### 5. Erratum Counterexamples and Concrete Benchmarks -/

section ErratumCounterexample

private lemma degree_sum_lt_of_forall_lt {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) {d : ℕ} (h : ∀ j ∈ s, (f j).degree < (d : WithBot ℕ)) :
    (∑ j ∈ s, f j).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

private lemma natDegree_sum_pow_pow_add_artinSchreierPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) {s : Finset ℕ} (hs : p - 1 ∈ s) (hs_le : ∀ j ∈ s, j ≤ p - 1)
    {c : (ZMod p)[X]} (hc : c.degree < ((p ^ p : ℕ) : WithBot ℕ)) :
    (∑ j ∈ s, artinSchreierPrime p m ^ (p ^ j) + c).natDegree = p ^ p := by
  set ℘ := artinSchreierPrime p m
  have hmon : ℘.Monic := monic_artinSchreierPrime p m
  have hdeg : ℘.natDegree = p := natDegree_artinSchreierPrime p m
  have hp_pow : p ^ (p - 1) * p = p ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hdeg_pow : ∀ k : ℕ, (℘ ^ k).degree = ((k * p : ℕ) : WithBot ℕ) := fun k ↦ by
    rw [degree_eq_natDegree (hmon.pow k).ne_zero, hmon.natDegree_pow, hdeg]
  have htop_deg : (℘ ^ (p ^ (p - 1))).degree = ((p ^ p : ℕ) : WithBot ℕ) := by
    rw [hdeg_pow, hp_pow]
  have hrest_deg : (∑ j ∈ s.erase (p - 1), ℘ ^ (p ^ j) + c).degree <
      (℘ ^ (p ^ (p - 1))).degree := by
    rw [htop_deg]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ hc)
    refine degree_sum_lt_of_forall_lt _ _ fun j hj ↦ ?_
    have hj_ne : j ≠ p - 1 := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ s := (Finset.mem_erase.mp hj).2
    have hj_lt : j < p - 1 := lt_of_le_of_ne (hs_le j hj_mem) hj_ne
    have hpow_lt : p ^ j < p ^ (p - 1) := Nat.pow_lt_pow_right (by omega) hj_lt
    rw [hdeg_pow]
    exact WithBot.coe_lt_coe.mpr
      (by rw [← hp_pow]; exact Nat.mul_lt_mul_of_pos_right hpow_lt (by omega))
  have hsplit : ∑ j ∈ s, ℘ ^ (p ^ j) + c =
      (∑ j ∈ s.erase (p - 1), ℘ ^ (p ^ j) + c) + ℘ ^ (p ^ (p - 1)) := by
    rw [← Finset.add_sum_erase s (fun j ↦ ℘ ^ (p ^ j)) hs]
    ring
  rw [hsplit, natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hrest_deg),
    hmon.natDegree_pow, hdeg, hp_pow]

/-- Concrete evaluation at `p = 3`, `m = 1`: `fermatQuotient (ZMod 3) ℘ X = ℘ ^ 8 + ℘ ^ 2 + 1`
(degree `24`), which differs from the unshifted-exponent sum
`℘ ^ (3 ^ 2) + ℘ ^ (3 ^ 1) + ℘ ^ (3 - 1) + 1` (degree `27`). -/
theorem fermatQuotient_X_artinSchreierPrime_three_one :
    let ℘ := artinSchreierPrime 3 (1 : ZMod 3)
    fermatQuotient (ZMod 3) ℘ X = ℘ ^ 8 + ℘ ^ 2 + 1 ∧
      fermatQuotient (ZMod 3) ℘ X ≠ ℘ ^ (3 ^ 2) + ℘ ^ (3 ^ 1) + ℘ ^ (3 - 1) + 1 := by
  intro ℘
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hexact : fermatQuotient (ZMod 3) ℘ X = ℘ ^ 8 + ℘ ^ 2 + 1 := by
    rw [fermatQuotient_X_artinSchreierPrime 3 1, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
    ring
  refine ⟨hexact, fun hfalse ↦ ?_⟩
  have hmon : ℘.Monic := monic_artinSchreierPrime 3 1
  have hdeg : ℘.natDegree = 3 := natDegree_artinSchreierPrime 3 1
  have hdeg_pow : ∀ k : ℕ, (℘ ^ k).degree = ((3 * k : ℕ) : WithBot ℕ) := fun k ↦ by
    rw [degree_eq_natDegree (hmon.pow k).ne_zero, hmon.natDegree_pow, hdeg, mul_comm]
  have hdeg_lhs : (fermatQuotient (ZMod 3) ℘ X).natDegree = 24 := by
    have hlt : (℘ ^ 2 + 1).degree < (℘ ^ 8).degree := by
      have h1 : (1 : (ZMod 3)[X]).degree < (℘ ^ 2).degree := by
        rw [degree_one, hdeg_pow 2]; exact WithBot.coe_lt_coe.mpr (by decide)
      rw [degree_add_eq_left_of_degree_lt h1, hdeg_pow 2, hdeg_pow 8]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [hexact, add_assoc, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt),
      hmon.natDegree_pow, hdeg]
  have hdeg_rhs : (℘ ^ (3 ^ 2) + ℘ ^ (3 ^ 1) + ℘ ^ (3 - 1) + 1).natDegree = 27 := by
    have hlt2 : (℘ ^ 2 + 1).degree < (℘ ^ 3).degree := by
      have h1 : (1 : (ZMod 3)[X]).degree < (℘ ^ 2).degree := by
        rw [degree_one, hdeg_pow 2]; exact WithBot.coe_lt_coe.mpr (by decide)
      rw [degree_add_eq_left_of_degree_lt h1, hdeg_pow 2, hdeg_pow 3]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have hlt9 : (℘ ^ 3 + (℘ ^ 2 + 1)).degree < (℘ ^ 9).degree := by
      rw [degree_add_eq_left_of_degree_lt hlt2, hdeg_pow 3, hdeg_pow 9]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have heq : ℘ ^ (3 ^ 2) + ℘ ^ (3 ^ 1) + ℘ ^ (3 - 1) + 1 = ℘ ^ 9 + (℘ ^ 3 + (℘ ^ 2 + 1)) := by
      norm_num; ring
    rw [heq, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt9),
      hmon.natDegree_pow, hdeg]
  have hdeg_eq := congrArg natDegree hfalse
  rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
  omega

private lemma fermatQuotient_X_artinSchreierPrime_ne_of_natDegree_eq {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (m : ZMod p) {q : (ZMod p)[X]} (hq : q.natDegree = p ^ p) :
    fermatQuotient (ZMod p) (artinSchreierPrime p m) X ≠ q := by
  intro hfalse
  set ℘ := artinSchreierPrime p m
  have hdeg_lhs : (fermatQuotient (ZMod p) ℘ X).natDegree = p ^ p - p := by
    rw [natDegree_fermatQuotient (monic_artinSchreierPrime p m)
      (by rw [natDegree_artinSchreierPrime p m]; omega) (by simp),
      Nat.card_zmod, natDegree_artinSchreierPrime p m, natDegree_X, mul_one]
  have hdeg_eq := congrArg natDegree hfalse
  rw [hdeg_lhs, hq] at hdeg_eq
  exact (Nat.sub_lt (pow_pos (by omega) p) (by omega)).ne hdeg_eq

/-- For every prime `p > 2` and `m : ZMod p`, `fermatQuotient (ZMod p) (artinSchreierPrime p m) X`
differs from the unshifted sum `∑ j ∈ Finset.range p, artinSchreierPrime p m ^ (p ^ j)` (degree
`p ^ p - p` vs. `p ^ p`). -/
theorem fermatQuotient_X_artinSchreierPrime_ne_unshifted {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (m : ZMod p) :
    fermatQuotient (ZMod p) (artinSchreierPrime p m) X ≠
      ∑ j ∈ Finset.range p, artinSchreierPrime p m ^ (p ^ j) := by
  refine fermatQuotient_X_artinSchreierPrime_ne_of_natDegree_eq hp m ?_
  rw [← add_zero (∑ j ∈ Finset.range p, artinSchreierPrime p m ^ (p ^ j))]
  exact natDegree_sum_pow_pow_add_artinSchreierPrime hp m
    (Finset.mem_range.mpr (by omega))
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
    (by simp)

/-- For every prime `p > 2` and `m : ZMod p`, `fermatQuotient (ZMod p) (artinSchreierPrime p m) X`
differs from `(∑ j ∈ Finset.Ico 1 p, artinSchreierPrime p m ^ (p ^ j)) + 1` (degree `p ^ p - p`
vs. `p ^ p`). -/
theorem fermatQuotient_X_artinSchreierPrime_ne_unshifted_ico_one {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (m : ZMod p) :
    fermatQuotient (ZMod p) (artinSchreierPrime p m) X ≠
      (∑ j ∈ Finset.Ico 1 p, artinSchreierPrime p m ^ (p ^ j)) + 1 := by
  refine fermatQuotient_X_artinSchreierPrime_ne_of_natDegree_eq hp m ?_
  exact natDegree_sum_pow_pow_add_artinSchreierPrime hp m
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
    (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (pow_pos (by omega) p))

/-- For every prime `p > 2` and `m : ZMod p`, `fermatQuotient (ZMod p) (artinSchreierPrime p m) X`
differs from the printed truncation
`(∑ j ∈ Finset.Ico 2 p, artinSchreierPrime p m ^ (p ^ j)) + artinSchreierPrime p m ^ (p - 1) + 1`
(degree `p ^ p - p` vs. `p ^ p`). -/
theorem fermatQuotient_X_artinSchreierPrime_ne_printed {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (m : ZMod p) :
    fermatQuotient (ZMod p) (artinSchreierPrime p m) X ≠
      (∑ j ∈ Finset.Ico 2 p, artinSchreierPrime p m ^ (p ^ j)) +
        artinSchreierPrime p m ^ (p - 1) + 1 := by
  refine fermatQuotient_X_artinSchreierPrime_ne_of_natDegree_eq hp m ?_
  set ℘ := artinSchreierPrime p m
  have hmon : ℘.Monic := monic_artinSchreierPrime p m
  have hdeg : ℘.natDegree = p := natDegree_artinSchreierPrime p m
  have hc : (℘ ^ (p - 1) + 1).degree < ((p ^ p : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [degree_eq_natDegree (hmon.pow (p - 1)).ne_zero, hmon.natDegree_pow, hdeg]
      refine WithBot.coe_lt_coe.mpr ?_
      calc (p - 1) * p < p ^ (p - 1) * p :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (by omega)
        _ = p ^ p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    · rw [degree_one]; exact WithBot.coe_lt_coe.mpr (pow_pos (by omega) p)
  rw [add_assoc]
  exact natDegree_sum_pow_pow_add_artinSchreierPrime hp m
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
    hc

end ErratumCounterexample

section Benchmarks

/-- Concrete non-vacuity check over `ZMod 3` at `p = 3`, `m = 1`: `℘ = artinSchreierPrime 3 1` is
monic irreducible of degree `3`, is a Wilson prime, and satisfies all pure and mixed second
arithmetic derivative vanishing conditions. -/
theorem artinSchreierExamples_nonvacuity_zmod_three :
    let ℘ := artinSchreierPrime 3 (1 : ZMod 3)
    let L := ResField (ZMod 3) ℘
    let _ : Field L :=
      resFieldField (irreducible_artinSchreierPrime (p := 3) (m := 1) (by decide))
    let θ := teichmullerRep (ZMod 3) ℘
    let ℘L := ℘.map (algebraMap (ZMod 3) L)
    ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = 3 ∧
      IsWilsonPrime (ZMod 3) ℘ ∧
      (℘ ^ 2 ∣ carlitzSmallProd (ZMod 3) 3 + 1) ∧
      derivative (derivative ℘) = 0 ∧
      (℘ ∣ fermatQuotient (ZMod 3) ℘ (fermatQuotient (ZMod 3) ℘ X)) ∧
      (teichDiffQuotIter θ 2 ℘L).eval θ = 0 ∧
      (℘ ∣ derivative (fermatQuotient (ZMod 3) ℘ X)) ∧
      fermatQuotient (ZMod 3) ℘ (derivative ℘) = 0 ∧
      (derivative (teichDiffQuot θ ℘L)).eval θ = 0 ∧
      teichDiffQuot θ ((derivative ℘).map (algebraMap (ZMod 3) L)) = 0 ∧
      (fermatQuotientExt (ZMod 3) L ℘ (teichDiffQuot θ ℘L)).eval θ = 0 ∧
      (teichDiffQuot θ
        ((fermatQuotient (ZMod 3) ℘ X).map (algebraMap (ZMod 3) L))).eval θ = 0 := by
  intro ℘ L _ θ ℘L
  have hmon : ℘.Monic := monic_artinSchreierPrime 3 1
  have hirr : Irreducible ℘ := irreducible_artinSchreierPrime (p := 3) (m := 1) (by decide)
  have hdeg : ℘.natDegree = 3 := natDegree_artinSchreierPrime 3 1
  have hwil : IsWilsonPrime (ZMod 3) ℘ := isWilsonPrime_artinSchreierPrime (by decide) (by decide)
  have hwil_dvd : ℘ ^ 2 ∣ carlitzSmallProd (ZMod 3) 3 + 1 := by
    simpa [hdeg] using (isWilsonPrime_iff (ZMod 3) ℘).mp hwil
  exact ⟨hmon, hirr, hdeg, hwil, hwil_dvd,
    derivative_derivative_artinSchreierPrime 3 1,
    dvd_fermatQuotient_iter_two_X_artinSchreierPrime (by decide) 1,
    eval_teichDiffQuotIter_two_artinSchreierPrime (by decide) 1,
    dvd_derivative_fermatQuotient_X_artinSchreierPrime (by decide) 1,
    fermatQuotient_derivative_artinSchreierPrime 3 1,
    eval_derivative_teichDiffQuot_artinSchreierPrime (by decide) 1,
    teichDiffQuot_derivative_artinSchreierPrime 3 1,
    eval_fermatQuotientExt_teichDiffQuot_artinSchreierPrime (by decide) (by decide),
    eval_teichDiffQuot_fermatQuotient_X_artinSchreierPrime (by decide) 1⟩

end Benchmarks

end Papers.arxiv_2211_01076

end
