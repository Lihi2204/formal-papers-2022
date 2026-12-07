module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2211_09278.GenStirling

/-!
# Bi-Variate Poly-Bernoulli Polynomials

This module formalizes univariate, bi-variate, $3$-variable, and $n$-variable poly-Bernoulli
polynomials over arbitrary commutative $\mathbb{Q}$-algebras $R$, following Section 2 and the
multivariate polynomial definitions in Section 4 of Claudio Pita-Ruiz,
*On bi-variate poly-Bernoulli polynomials* (`arXiv:2211.09278v2`).

## Main declarations

- `Papers.arxiv_2211_09278.polyBernoulliNum`,
  `Papers.arxiv_2211_09278.polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli`,
  `Papers.arxiv_2211_09278.polyBernoulliNum_one_left`,
  `Papers.arxiv_2211_09278.bernoulli_eq_sum_stirlingSecond`: poly-Bernoulli numbers
  $B_p^{(k)} \in \mathbb{Q}$, bridge to `Bernoulli.intPolyBernoulli` and `_root_.bernoulli`, and
  Worpitzky's formula.
- `Papers.arxiv_2211_09278.polyBernoulliUni`,
  `Papers.arxiv_2211_09278.polyBernoulliUniPoly`,
  `Papers.arxiv_2211_09278.polyBernoulliUni_eq_sum_binom_pow`,
  `Papers.arxiv_2211_09278.polyBernoulliUni_one_left`,
  `Papers.arxiv_2211_09278.aeval_bernoulli_eq_sum_stirlingSecond`: univariate poly-Bernoulli
  polynomials $B_p^{(k)}(x)$, Bayad--Hamahata explicit form, Appell expansion, addition formula,
  and Worpitzky expansion for `Polynomial.bernoulli`.
- `Papers.arxiv_2211_09278.polyBernoulliBivar`,
  `Papers.arxiv_2211_09278.polyBernoulliBivarPoly`,
  `Papers.arxiv_2211_09278.polyBernoulliBivar_eq_sum_stirlingSecond`,
  `Papers.arxiv_2211_09278.polyBernoulliBivar_eq_sum_stirlingFirst_stirlingSecond`,
  `Papers.arxiv_2211_09278.polyBernoulliBivar_eq_double_sum`,
  `Papers.arxiv_2211_09278.pderiv_zero_polyBernoulliBivarPoly`,
  `Papers.arxiv_2211_09278.pderiv_one_polyBernoulliBivarPoly`,
  `Papers.arxiv_2211_09278.polyBernoulliBivar_add`,
  `Papers.arxiv_2211_09278.sum_genStirlingSecond_mul_factorial_add`: bi-variate poly-Bernoulli
  polynomials $B_{p_1, p_2}^{(k)}(x_1, x_2)$, Stirling expansions, partial derivatives, addition
  and binomial formulas, and specializations at $k = 0, -1$.
- `Papers.arxiv_2211_09278.polyBernoulliMulti`,
  `Papers.arxiv_2211_09278.polyBernoulliMultiPoly`,
  `Papers.arxiv_2211_09278.polyBernoulliTrivar`: $n$-variable and $3$-variable poly-Bernoulli
  polynomials and their expansions in terms of poly-Bernoulli numbers.

## Source correspondence

Source file: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v2`):

- Section 1, `\eqref{A}`: `polyBernoulliUni_eq_sum_binom_pow`.
- Section 2, `\eqref{2.01}`–`\eqref{2.02}`: `polyBernoulliNum_one_left`,
  `bernoulli_eq_sum_stirlingSecond`, `polyBernoulliUni_one_left`,
  `bernoulli_eval_eq_sum_stirlingSecond`, `aeval_bernoulli_eq_sum_stirlingSecond`.
- Section 2, `\eqref{2.1}`–`\eqref{2.2}`: `polyBernoulliUni`, `polyBernoulliBivar`.
- Section 2, `\eqref{2.5}`–`\eqref{2.8}` and L266–269:
  `polyBernoulliBivar_eq_sum_stirlingSecond`,
  `polyBernoulliBivar_eq_sum_stirlingFirst_stirlingSecond`,
  `polyBernoulliBivar_eq_sum_stirlingSecond_zero`,
  `polyBernoulliBivar_eq_sum_stirlingSecond_one`,
  `polyBernoulliBivar_one_one`, `polyBernoulliBivar_one_two`.
- Section 2, `\eqref{2.9}`–`\eqref{2.13}` and L296–300: `polyBernoulliBivar_zero_zero`,
  `polyBernoulliBivar_diag`, `polyBernoulliBivar_eval_zero_zero`,
  `polyBernoulliBivar_eq_double_sum`, `pderiv_zero_polyBernoulliBivarPoly`,
  `pderiv_one_polyBernoulliBivarPoly`, `derivative_polyBernoulliBivarPolyFst`,
  `derivative_polyBernoulliBivarPolySnd`.
- Section 2, `\eqref{2.15}`–`\eqref{2.1615}`, `\eqref{2.18}`–`\eqref{2.211}`:
  `polyBernoulliBivar_add`, `polyBernoulliBivar_eq_sum_uni`, `polyBernoulliBivar_eq_sum_num`,
  `sum_genStirlingSecond_mul_factorial_add`, `polyBernoulliBivar_zero_left`,
  `polyBernoulliBivar_neg_one_left`, `polyBernoulliBivar_add_one`, `aeval_bernoulli_add_one`,
  `bernoulli_eval_add_one`, `polyBernoulliUni_add_eq_sum_bivar`,
  `polyBernoulliBivar_zero_right`, `polyBernoulliBivar_zero_left_idx`,
  `polyBernoulliBivar_zero_fst`, `polyBernoulliBivar_zero_snd`.
- Section 4, L945–966: `polyBernoulliMulti`, `polyBernoulliMultiPoly`,
  `polyBernoulliMulti_eq_sum_stirlingSecond`, `polyBernoulliMulti_eq_sum_num`,
  `polyBernoulliMulti_fin_zero`, `polyBernoulliMulti_fin_one`, `polyBernoulliMulti_fin_two`,
  `polyBernoulliMulti_fin_three`, `polyBernoulliTrivar`, `polyBernoulliTrivar_eq_sum_num`,
  `polyBernoulliTrivar_zero_third`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

/-! ### Helper Lemmas -/

section Helpers

private lemma choose_mul_sub_succ {m j : ℕ} (hjm : j ≤ m) :
    (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
  have hsub : m + 1 - j = (m - j) + 1 := by omega
  rw [← Nat.choose_symm (by omega : j ≤ m + 1), ← Nat.choose_symm hjm, hsub,
    Nat.add_one_mul_choose_eq, mul_comm]

private lemma neg_one_pow_cancel_ring {R : Type*} [CommRing R] (p m : ℕ) (hm : m ≤ p) :
    (-1 : R) ^ p * (-1 : R) ^ (p - m) = (-1 : R) ^ m := by
  have hadd : (p - m) + m = p := Nat.sub_add_cancel hm
  conv_lhs =>
    arg 1
    rw [← hadd, pow_add]
  calc
    (-1 : R) ^ (p - m) * (-1 : R) ^ m * (-1 : R) ^ (p - m)
        = ((-1 : R) ^ 2) ^ (p - m) * (-1 : R) ^ m := by
      rw [← pow_mul, mul_comm 2 (p - m), pow_mul]
      ring
    _ = (-1 : R) ^ m := by norm_num

private lemma factorial_mul_inv_algebraMap {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

private lemma sum_stirlingSecond_mul_neg_one_pow_mul_factorial_add (d r : ℕ) :
    ∑ l ∈ Finset.range (d + 1),
        (Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ) =
      (r.factorial : ℤ) * (-(r + 1 : ℤ)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ' _ (d + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul,
      zero_mul, add_zero]
    have hsplit : ∀ l ∈ Finset.range (d + 1),
        (Nat.stirlingSecond (d + 1) (l + 1) : ℤ) * (-1 : ℤ) ^ (l + 1) *
            ((l + 1 + r).factorial : ℤ) =
          ((l + 1 : ℤ) * (Nat.stirlingSecond d (l + 1) : ℤ) * (-1 : ℤ) ^ (l + 1) *
              ((l + 1 + r).factorial : ℤ)) +
            (-(l + r + 1 : ℤ) *
              ((Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ))) := by
      intro l _
      have hfac : ((l + 1 + r).factorial : ℤ) = (l + r + 1 : ℤ) * ((l + r).factorial : ℤ) := by
        rw [(by omega : l + 1 + r = (l + r) + 1), Nat.factorial_succ]
        push_cast
        ring
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_add_one, add_mul,
        add_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · ring
      · rw [hfac, pow_succ]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hshift :
        (∑ l ∈ Finset.range (d + 1),
            (l + 1 : ℤ) * (Nat.stirlingSecond d (l + 1) : ℤ) * (-1 : ℤ) ^ (l + 1) *
              ((l + 1 + r).factorial : ℤ)) =
          ∑ l ∈ Finset.range (d + 1),
            (l : ℤ) * ((Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ)) := by
      rw [Finset.sum_range_succ _ d, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self d),
        Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero, Finset.sum_range_succ' _ d]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast
      ring
    rw [hshift, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ l ∈ Finset.range (d + 1),
            ((l : ℤ) * ((Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ)) +
              -(l + r + 1 : ℤ) *
                ((Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ)))) =
          -(r + 1 : ℤ) * ∑ l ∈ Finset.range (d + 1),
            (Nat.stirlingSecond d l : ℤ) * (-1 : ℤ) ^ l * ((l + r).factorial : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hcomb, ih, pow_succ']
    ring

end Helpers

/-! ### Univariate Poly-Bernoulli Numbers and Polynomials -/

section Univariate

/-- Poly-Bernoulli numbers $B_p^{(k)} \in \mathbb{Q}$ in the sign convention
$B_p^{(k)} = \sum_{l=0}^p S(p, l)\, (-1)^l l!\, (l + 1)^{-k}$ (so $B_p^{(1)} = B_p$ with
$B_1 = -1/2$). -/
def polyBernoulliNum (k : ℤ) (p : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (p + 1),
    (Nat.stirlingSecond p l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) / ((l + 1 : ℚ) ^ k)

/-- Definitional unfolding of `polyBernoulliNum`. -/
theorem polyBernoulliNum_def (k : ℤ) (p : ℕ) :
    polyBernoulliNum k p =
      ∑ l ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) / ((l + 1 : ℚ) ^ k) := by
  rfl

/-- Bridge between `polyBernoulliNum` and `Bernoulli.intPolyBernoulli`:
$B_p^{(k)} = (-1)^p B_{p,\mathrm{Kaneko}}^{(k)}$. -/
theorem polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli (k : ℤ) (p : ℕ) :
    polyBernoulliNum k p = (-1 : ℚ) ^ p * Bernoulli.intPolyBernoulli k p := by
  rw [polyBernoulliNum_def, Bernoulli.intPolyBernoulli_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlp : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hpow := neg_one_pow_cancel_ring (R := ℚ) p l hlp
  calc
    (Nat.stirlingSecond p l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) / ((l + 1 : ℚ) ^ k)
        = (Nat.stirlingSecond p l : ℚ) * ((-1 : ℚ) ^ p * (-1 : ℚ) ^ (p - l)) *
            (l.factorial : ℚ) / ((l + 1 : ℚ) ^ k) := by rw [hpow]
    _ = (-1 : ℚ) ^ p *
          ((-1 : ℚ) ^ (p - l) * (l.factorial : ℚ) * (Nat.stirlingSecond p l : ℚ) /
            ((l + 1 : ℚ) ^ k)) := by ring

/-- Specialization of `polyBernoulliNum` at order $k = 1$ to the classical Bernoulli number
`_root_.bernoulli p`. -/
@[simp, grind =]
theorem polyBernoulliNum_one_left (p : ℕ) :
    polyBernoulliNum 1 p = _root_.bernoulli p := by
  rw [polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli, Bernoulli.intPolyBernoulli_one_left,
    _root_.bernoulli]

/-- Worpitzky's explicit Stirling formula for the classical Bernoulli numbers `_root_.bernoulli p`.
-/
theorem bernoulli_eq_sum_stirlingSecond (p : ℕ) :
    _root_.bernoulli p =
      ∑ l ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) / (l + 1 : ℚ) := by
  rw [← polyBernoulliNum_one_left, polyBernoulliNum_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [zpow_one]

/-- Evaluation of `polyBernoulliNum` at $p = 0$. -/
@[simp, grind =]
theorem polyBernoulliNum_zero_right (k : ℤ) : polyBernoulliNum k 0 = 1 := by
  simp [polyBernoulliNum_def]

/-- Evaluation of `polyBernoulliNum` at order $k = 0$: $B_p^{(0)} = (-1)^p$. -/
@[simp, grind =]
theorem polyBernoulliNum_zero_left (p : ℕ) : polyBernoulliNum 0 p = (-1 : ℚ) ^ p := by
  rw [polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli, Bernoulli.intPolyBernoulli_zero_left,
    mul_one]

/-- Evaluation of `polyBernoulliNum` at order $k = -1$: $B_p^{(-1)} = (-2)^p$. -/
@[simp, grind =]
theorem polyBernoulliNum_neg_one_left (p : ℕ) : polyBernoulliNum (-1) p = (-2 : ℚ) ^ p := by
  rw [polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli,
    Bernoulli.intPolyBernoulli_neg_one_left, ← mul_pow]
  norm_num

section UniAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Univariate poly-Bernoulli polynomial $B_p^{(k)}(x)$ over any commutative $\mathbb{Q}$-algebra
$R$, defined via the univariate generalized Stirling numbers $S_{1, x}(p, l)$. -/
def polyBernoulliUni (k : ℤ) (p : ℕ) (x : R) : R :=
  ∑ l ∈ Finset.range (p + 1),
    uniGenStirlingSecond (1 : R) x p l * (-1 : R) ^ l * (l.factorial : R) *
      algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))

/-- Definitional unfolding of `polyBernoulliUni`. -/
theorem polyBernoulliUni_def (k : ℤ) (p : ℕ) (x : R) :
    polyBernoulliUni k p x =
      ∑ l ∈ Finset.range (p + 1),
        uniGenStirlingSecond (1 : R) x p l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rfl

/-- Commutativity of `polyBernoulliUni` with $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_polyBernoulliUni {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (k : ℤ) (p : ℕ) (x : R) :
    f (polyBernoulliUni k p x) = polyBernoulliUni k p (f x) := by
  simp only [polyBernoulliUni_def, uniGenStirlingSecond_eq_sum, map_sum, map_mul, map_pow,
    map_neg, map_one, map_natCast, AlgHom.commutes]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 4
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_mul, map_add, map_natCast]

/-- Explicit Bayad--Hamahata binomial-power expansion for univariate poly-Bernoulli polynomials:
$B_p^{(k)}(x) = \sum_{l=0}^p (l+1)^{-k} \sum_{j=0}^l (-1)^j \binom{l}{j} (j + x)^p$. -/
theorem polyBernoulliUni_eq_sum_binom_pow (k : ℤ) (p : ℕ) (x : R) :
    polyBernoulliUni k p x =
      ∑ l ∈ Finset.range (p + 1),
        algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) *
          ∑ j ∈ Finset.range (l + 1),
            (-1 : R) ^ j * (l.choose j : R) * ((j : R) + x) ^ p := by
  rw [polyBernoulliUni_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [uniGenStirlingSecond_def, genStirlingSecond_eq_sum_reflect]
  calc
    (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
        ∑ j ∈ Finset.range (l + 1),
          (-1 : R) ^ (l - j) * (l.choose j : R) * (1 * (j : R) + x) ^ p *
            (1 * (j : R) + 0) ^ 0) *
        (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))
        = ((l.factorial : R) * algebraMap ℚ R (1 / (l.factorial : ℚ))) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) *
            ∑ j ∈ Finset.range (l + 1),
              (-1 : R) ^ l * (-1 : R) ^ (l - j) * (l.choose j : R) * ((j : R) + x) ^ p := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [pow_zero, mul_one, one_mul]
      ring
    _ = algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) *
          ∑ j ∈ Finset.range (l + 1),
            (-1 : R) ^ j * (l.choose j : R) * ((j : R) + x) ^ p := by
      rw [factorial_mul_inv_algebraMap, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [neg_one_pow_cancel_ring (R := R) l j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Evaluation of `polyBernoulliUni` at degree $p = 0$. -/
@[simp, grind =]
theorem polyBernoulliUni_zero_right (k : ℤ) (x : R) : polyBernoulliUni k 0 x = 1 := by
  simp [polyBernoulliUni_def]

/-- Evaluation of `polyBernoulliUni` at $x = 0$ recovers `polyBernoulliNum`. -/
@[simp, grind =]
theorem polyBernoulliUni_zero (k : ℤ) (p : ℕ) :
    polyBernoulliUni k p (0 : R) = algebraMap ℚ R (polyBernoulliNum k p) := by
  rw [polyBernoulliUni_def, polyBernoulliNum_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [uniGenStirlingSecond_one_zero]
  simp only [div_eq_mul_inv, map_mul, map_natCast, map_pow, map_neg, map_one, one_mul]

/-- Expansion of `polyBernoulliUni` in terms of `polyBernoulliNum`:
$B_p^{(k)}(x) = \sum_{j=0}^p \binom{p}{j} x^{p - j} B_j^{(k)}$. -/
theorem polyBernoulliUni_eq_sum_polyBernoulliNum (k : ℤ) (p : ℕ) (x : R) :
    polyBernoulliUni k p x =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum k j) := by
  rw [polyBernoulliUni_def]
  have hterm : ∀ l ∈ Finset.range (p + 1),
      uniGenStirlingSecond (1 : R) x p l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ∑ j ∈ Finset.range (p + 1),
          (p.choose j : R) * x ^ (p - j) *
            ((Nat.stirlingSecond j l : R) * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) := by
    intro l _
    rw [uniGenStirlingSecond_def, genStirlingSecond_eq_sum_stirlingSecond, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, add_zero]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum]
  congr 1
  have htrunc :
      ∑ l ∈ Finset.range (p + 1),
          (Nat.stirlingSecond j l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ∑ l ∈ Finset.range (j + 1),
          (Nat.stirlingSecond j l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
    have hjl : j < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hjl, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  rw [htrunc, polyBernoulliNum_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [div_eq_mul_inv, map_mul, map_natCast, map_pow, map_neg, map_one, one_mul]

/-- Addition formula for univariate poly-Bernoulli polynomials:
$B_p^{(k)}(x) = \sum_{j=0}^p \binom{p}{j} (x - y)^{p - j} B_j^{(k)}(y)$. -/
theorem polyBernoulliUni_add (k : ℤ) (p : ℕ) (x y : R) :
    polyBernoulliUni k p x =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * (x - y) ^ (p - j) * polyBernoulliUni k j y := by
  rw [polyBernoulliUni_def]
  have hterm : ∀ l ∈ Finset.range (p + 1),
      uniGenStirlingSecond (1 : R) x p l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ∑ j ∈ Finset.range (p + 1),
          (p.choose j : R) * (x - y) ^ (p - j) *
            (uniGenStirlingSecond (1 : R) y j l * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) := by
    intro l _
    rw [uniGenStirlingSecond_def, genStirlingSecond_shift x 0 y 0 0 p l, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range_one, uniGenStirlingSecond_def]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, sub_self, pow_zero]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum]
  congr 1
  rw [polyBernoulliUni_def]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
  have hjl : j < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
  rw [uniGenStirlingSecond_eq_zero_of_lt hjl, zero_mul, zero_mul, zero_mul]

/-- Unit-shift binomial identity for `polyBernoulliUni`. -/
theorem polyBernoulliUni_add_one (k : ℤ) (p : ℕ) (x : R) :
    polyBernoulliUni k p (x + 1) =
      ∑ j ∈ Finset.range (p + 1), (p.choose j : R) * polyBernoulliUni k j x := by
  have h := polyBernoulliUni_add k p (x + 1) x
  simpa [add_sub_cancel_left] using h

/-- Closed evaluation of `polyBernoulliUni` at order $k = 0$: $B_p^{(0)}(x) = (x - 1)^p$. -/
@[simp, grind =]
theorem polyBernoulliUni_zero_left (p : ℕ) (x : R) :
    polyBernoulliUni 0 p x = (x - 1) ^ p := by
  rw [polyBernoulliUni_eq_sum_polyBernoulliNum]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum 0 j) =
        (-1 : R) ^ j * x ^ (p - j) * (p.choose j : R) := fun j _ ↦ by
    rw [polyBernoulliNum_zero_left, map_pow, map_neg, map_one]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow (-1 : R) x p
  rw [add_comm (-1 : R) x, ← sub_eq_add_neg] at hbin
  exact hbin.symm

/-- Closed evaluation of `polyBernoulliUni` at order $k = -1$: $B_p^{(-1)}(x) = (x - 2)^p$. -/
@[simp, grind =]
theorem polyBernoulliUni_neg_one_left (p : ℕ) (x : R) :
    polyBernoulliUni (-1) p x = (x - 2) ^ p := by
  rw [polyBernoulliUni_eq_sum_polyBernoulliNum]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum (-1) j) =
        (-2 : R) ^ j * x ^ (p - j) * (p.choose j : R) := fun j _ ↦ by
    rw [polyBernoulliNum_neg_one_left, map_pow, map_neg, map_ofNat]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow (-2 : R) x p
  have hsub : (-2 : R) + x = x - 2 := by ring
  rw [hsub] at hbin
  exact hbin.symm

end UniAlgebra

/-- Univariate poly-Bernoulli polynomial $B_p^{(k)}(X) \in \mathbb{Q}[X]$. -/
noncomputable def polyBernoulliUniPoly (k : ℤ) (p : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (p + 1),
    Polynomial.monomial (p - j) ((p.choose j : ℚ) * polyBernoulliNum k j)

/-- Definitional unfolding of `polyBernoulliUniPoly`. -/
theorem polyBernoulliUniPoly_def (k : ℤ) (p : ℕ) :
    polyBernoulliUniPoly k p =
      ∑ j ∈ Finset.range (p + 1),
        Polynomial.monomial (p - j) ((p.choose j : ℚ) * polyBernoulliNum k j) := by
  rfl

/-- Evaluation of `polyBernoulliUniPoly` over any commutative $\mathbb{Q}$-algebra $R$ coincides
with `polyBernoulliUni`. -/
@[simp, grind =]
theorem aeval_polyBernoulliUniPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (p : ℕ) (x : R) :
    Polynomial.aeval x (polyBernoulliUniPoly k p) = polyBernoulliUni k p x := by
  rw [polyBernoulliUniPoly_def, map_sum, polyBernoulliUni_eq_sum_polyBernoulliNum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_mul, map_natCast]
  ring

/-- Evaluation of `polyBernoulliUniPoly` in $\mathbb{Q}$ coincides with `polyBernoulliUni`. -/
@[simp, grind =]
theorem eval_polyBernoulliUniPoly (k : ℤ) (p : ℕ) (x : ℚ) :
    (polyBernoulliUniPoly k p).eval x = polyBernoulliUni k p x := by
  simpa only [Polynomial.coe_aeval_eq_eval] using aeval_polyBernoulliUniPoly k p x

/-- At order $k = 1$, `polyBernoulliUniPoly` coincides with Mathlib's `Polynomial.bernoulli`. -/
@[simp, grind =]
theorem polyBernoulliUniPoly_one_left (p : ℕ) :
    polyBernoulliUniPoly 1 p = Polynomial.bernoulli p := by
  rw [polyBernoulliUniPoly_def, Polynomial.bernoulli]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyBernoulliNum_one_left, mul_comm]

/-- Specialization of `polyBernoulliUni` at order $k = 1$ to `Polynomial.bernoulli`. -/
@[simp, grind =]
theorem polyBernoulliUni_one_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : ℕ) (x : R) :
    polyBernoulliUni 1 p x = Polynomial.aeval x (Polynomial.bernoulli p) := by
  rw [← aeval_polyBernoulliUniPoly, polyBernoulliUniPoly_one_left]

/-- Appell derivative property for `polyBernoulliUniPoly` at successor degree. -/
theorem derivative_polyBernoulliUniPoly_succ (k : ℤ) (p : ℕ) :
    Polynomial.derivative (polyBernoulliUniPoly k (p + 1)) =
      ((p + 1 : ℕ) : ℚ[X]) * polyBernoulliUniPoly k p := by
  rw [polyBernoulliUniPoly_def, map_sum, Finset.sum_range_succ, polyBernoulliUniPoly_def,
    Finset.mul_sum]
  have htop :
      Polynomial.derivative
          (Polynomial.monomial (p + 1 - (p + 1))
            (((p + 1).choose (p + 1) : ℚ) * polyBernoulliNum k (p + 1))) = 0 := by
    simp
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose :
      ((p + 1).choose j : ℚ) * ((p + 1 - j : ℕ) : ℚ) =
        ((p + 1 : ℕ) : ℚ) * (p.choose j : ℚ) := by
    exact_mod_cast choose_mul_sub_succ hjp
  rw [Polynomial.derivative_monomial, (by omega : p + 1 - j - 1 = p - j),
    ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]
  congr 1
  calc
    ((p + 1).choose j : ℚ) * polyBernoulliNum k j * ((p + 1 - j : ℕ) : ℚ)
        = ((p + 1).choose j : ℚ) * ((p + 1 - j : ℕ) : ℚ) * polyBernoulliNum k j := by ring
    _ = ((p + 1 : ℕ) : ℚ) * ((p.choose j : ℚ) * polyBernoulliNum k j) := by rw [hchoose]; ring

/-- Appell derivative property for `polyBernoulliUniPoly`. -/
theorem derivative_polyBernoulliUniPoly (k : ℤ) (p : ℕ) :
    Polynomial.derivative (polyBernoulliUniPoly k p) =
      (p : ℚ[X]) * polyBernoulliUniPoly k (p - 1) := by
  cases p with
  | zero =>
    rw [polyBernoulliUniPoly_def, zero_add, Finset.sum_range_one, Nat.sub_self,
      Polynomial.monomial_zero_left, Polynomial.derivative_C, Nat.cast_zero, zero_mul]
  | succ p => simpa using derivative_polyBernoulliUniPoly_succ k p

/-- Worpitzky's double-sum Stirling formula for classical Bernoulli polynomials evaluated over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_bernoulli_eq_sum_stirlingSecond {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.bernoulli p) =
      ∑ l ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * x ^ (p - j) * (Nat.stirlingSecond j l : R) *
          (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / (l + 1 : ℚ)) := by
  rw [← polyBernoulliUni_one_left, polyBernoulliUni_eq_sum_polyBernoulliNum]
  have hrow : ∀ j ∈ Finset.range (p + 1),
      (p.choose j : R) * x ^ (p - j) * algebraMap ℚ R (polyBernoulliNum 1 j) =
        ∑ l ∈ Finset.range (p + 1),
          (p.choose j : R) * x ^ (p - j) * (Nat.stirlingSecond j l : R) *
            (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / (l + 1 : ℚ)) := by
    intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [polyBernoulliNum_one_left, bernoulli_eq_sum_stirlingSecond, map_sum, Finset.mul_sum]
    have hext :
        ∑ l ∈ Finset.range (j + 1),
            (p.choose j : R) * x ^ (p - j) *
              algebraMap ℚ R ((Nat.stirlingSecond j l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) /
                (l + 1 : ℚ)) =
          ∑ l ∈ Finset.range (p + 1),
            (p.choose j : R) * x ^ (p - j) *
              algebraMap ℚ R ((Nat.stirlingSecond j l : ℚ) * (-1 : ℚ) ^ l * (l.factorial : ℚ) /
                (l + 1 : ℚ)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_
      have hjl : j < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hjl]
      simp
    rw [hext]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [div_eq_mul_inv, map_mul, map_natCast, map_pow, map_neg, map_one]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]

/-- Worpitzky's double-sum Stirling formula for classical Bernoulli polynomials in $\mathbb{Q}$. -/
theorem bernoulli_eval_eq_sum_stirlingSecond (p : ℕ) (x : ℚ) :
    (Polynomial.bernoulli p).eval x =
      ∑ l ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p + 1),
        (p.choose j : ℚ) * x ^ (p - j) * (Nat.stirlingSecond j l : ℚ) *
          (-1 : ℚ) ^ l * (l.factorial : ℚ) / (l + 1 : ℚ) := by
  have h := aeval_bernoulli_eq_sum_stirlingSecond (R := ℚ) p x
  rw [Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv, one_mul]

/-- Classical binomial shift formula $B_p(x + 1) = \sum_{j=0}^p \binom{p}{j} B_j(x)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_bernoulli_add_one {R : Type*} [CommRing R] [Algebra ℚ R] (p : ℕ) (x : R) :
    Polynomial.aeval (x + 1) (Polynomial.bernoulli p) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : R) * Polynomial.aeval x (Polynomial.bernoulli j) := by
  simpa only [polyBernoulliUni_one_left] using polyBernoulliUni_add_one (R := R) 1 p x

/-- Classical binomial shift formula $B_p(x + 1) = \sum_{j=0}^p \binom{p}{j} B_j(x)$ in
$\mathbb{Q}$. -/
theorem bernoulli_eval_add_one (p : ℕ) (x : ℚ) :
    (Polynomial.bernoulli p).eval (x + 1) =
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℚ) * (Polynomial.bernoulli j).eval x := by
  simpa only [Polynomial.coe_aeval_eq_eval] using aeval_bernoulli_add_one p x

end Univariate

/-! ### Bi-Variate Poly-Bernoulli Polynomials -/

section Bivariate

section BivAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Bi-variate poly-Bernoulli polynomial $B_{p_1, p_2}^{(k)}(x_1, x_2)$ over any commutative
$\mathbb{Q}$-algebra $R$, defined via the bivariate generalized Stirling numbers
$S_{1, x_1}^{1, x_2, p_2}(p_1, l)$. -/
def polyBernoulliBivar (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) : R :=
  ∑ l ∈ Finset.range (p₁ + p₂ + 1),
    genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
      algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))

/-- Definitional unfolding of `polyBernoulliBivar`. -/
theorem polyBernoulliBivar_def (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rfl

/-- Commutativity of `polyBernoulliBivar` with $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_polyBernoulliBivar {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    f (polyBernoulliBivar k p₁ p₂ x₁ x₂) = polyBernoulliBivar k p₁ p₂ (f x₁) (f x₂) := by
  simp only [polyBernoulliBivar_def, genStirlingSecond_def, map_sum, map_mul, map_pow, map_neg,
    map_one, map_natCast, AlgHom.commutes]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 4
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_mul, map_add, map_natCast]

/-- Variable-and-degree swap symmetry:
$B_{p_1, p_2}^{(k)}(x_1, x_2) = B_{p_2, p_1}^{(k)}(x_2, x_1)$. -/
theorem polyBernoulliBivar_swap (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ = polyBernoulliBivar k p₂ p₁ x₂ x₁ := by
  rw [polyBernoulliBivar_def, polyBernoulliBivar_def, Nat.add_comm p₁ p₂]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [genStirlingSecond_swap]

/-- Reduction to univariate poly-Bernoulli polynomials when $p_2 = 0$:
$B_{p_1, 0}^{(k)}(x_1, x_2) = B_{p_1}^{(k)}(x_1)$. -/
@[simp, grind =]
theorem polyBernoulliBivar_zero_right (k : ℤ) (p₁ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ 0 x₁ x₂ = polyBernoulliUni k p₁ x₁ := by
  simp only [polyBernoulliBivar_def, polyBernoulliUni_def, add_zero, genStirlingSecond_zero_left]

/-- Reduction to univariate poly-Bernoulli polynomials when $p_1 = 0$:
$B_{0, p_2}^{(k)}(x_1, x_2) = B_{p_2}^{(k)}(x_2)$. -/
@[simp, grind =]
theorem polyBernoulliBivar_zero_left_idx (k : ℤ) (p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k 0 p₂ x₁ x₂ = polyBernoulliUni k p₂ x₂ := by
  rw [polyBernoulliBivar_swap, polyBernoulliBivar_zero_right]

/-- Constant normalization $B_{0, 0}^{(k)}(x_1, x_2) = 1$. -/
theorem polyBernoulliBivar_zero_zero (k : ℤ) (x₁ x₂ : R) :
    polyBernoulliBivar k 0 0 x₁ x₂ = 1 := by
  simp [polyBernoulliBivar_zero_right]

/-- Diagonal specialization $B_{p_1, p_2}^{(k)}(x, x) = B_{p_1 + p_2}^{(k)}(x)$. -/
theorem polyBernoulliBivar_diag (k : ℤ) (p₁ p₂ : ℕ) (x : R) :
    polyBernoulliBivar k p₁ p₂ x x = polyBernoulliUni k (p₁ + p₂) x := by
  simp only [polyBernoulliBivar_def, polyBernoulliUni_def, genStirlingSecond_self_params]

/-- Evaluation at the origin: $B_{p_1, p_2}^{(k)}(0, 0) = B_{p_1 + p_2}^{(k)}$. -/
@[simp, grind =]
theorem polyBernoulliBivar_eval_zero_zero (k : ℤ) (p₁ p₂ : ℕ) :
    polyBernoulliBivar k p₁ p₂ (0 : R) 0 = algebraMap ℚ R (polyBernoulliNum k (p₁ + p₂)) := by
  rw [polyBernoulliBivar_diag, polyBernoulliUni_zero]

/-- Expansion of $B_{p_1, p_2}^{(k)}(x_1, x_2)$ in terms of standard Stirling numbers of the second
kind with an arbitrary integer shift $m \in \mathbb{N}$. -/
theorem polyBernoulliBivar_eq_sum_stirlingSecond (k : ℤ) (p₁ p₂ m : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (m : R)) ^ (p₁ - j₁) * (x₂ - (m : R)) ^ (p₂ - j₂) *
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : R) * (Nat.stirlingSecond (j₁ + j₂) (l + i) : R) *
                (-1 : R) ^ l * ((l + i).factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rw [polyBernoulliBivar_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hreorder :
      genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ((l.factorial : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l) *
          ((-1 : R) ^ l * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) := by
    ring
  rw [hreorder, factorial_mul_genStirlingSecond_eq_sum_stirlingSecond x₁ x₂ p₂ p₁ l m,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Expansion of $B_{p_1, p_2}^{(k)}(x_1, x_2)$ in terms of unsigned Stirling numbers of the first
kind and Stirling numbers of the second kind, for any positive integer $n > 0$. -/
theorem polyBernoulliBivar_eq_sum_stirlingFirst_stirlingSecond
    (k : ℤ) (p₁ p₂ : ℕ) {n : ℕ} (hn : 0 < n) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - (n : R)) ^ (p₁ - j₁) * (x₂ - (n : R)) ^ (p₂ - j₂) *
            ∑ i ∈ Finset.range n,
              (-1 : R) ^ i * (Nat.stirlingFirst n (n - i) : R) *
                (Nat.stirlingSecond (j₁ + j₂ + n - i) (l + n) : R) *
                (-1 : R) ^ l * (l.factorial : R) *
                algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rw [polyBernoulliBivar_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hgrp :
      genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l *
          ((-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) := by
    ring
  rw [hgrp, genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond x₁ x₂ p₂ p₁ l hn,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The $m = 0$ Stirling expansion for $B_{p_1, p_2}^{(k)}(x_1, x_2)$. -/
theorem polyBernoulliBivar_eq_sum_stirlingSecond_zero (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  have h := polyBernoulliBivar_eq_sum_stirlingSecond k p₁ p₂ 0 x₁ x₂
  simp only [Nat.cast_zero, sub_zero, zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
  ring

/-- The $n = 1$ shifted Stirling expansion for $B_{p_1, p_2}^{(k)}(x_1, x_2)$. -/
theorem polyBernoulliBivar_eq_sum_stirlingSecond_one (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - 1) ^ (p₁ - j₁) * (x₂ - 1) ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂ + 1) (l + 1) : R) * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  have h := polyBernoulliBivar_eq_sum_stirlingFirst_stirlingSecond k p₁ p₂ Nat.one_pos x₁ x₂
  simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, tsub_zero,
    Nat.stirlingFirst_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Explicit double-sum formula for bi-variate poly-Bernoulli polynomials:
$B_{p_1, p_2}^{(k)}(x_1, x_2) =
\sum_{l=0}^{p_1 + p_2} \sum_{j=0}^l (-1)^j \binom{l}{j} (l - j + x_1)^{p_1}
(l - j + x_2)^{p_2} \frac{(-1)^l}{(l + 1)^k}$. -/
theorem polyBernoulliBivar_eq_double_sum (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        ∑ j ∈ Finset.range (l + 1),
          (-1 : R) ^ j * (l.choose j : R) *
            ((l : R) - (j : R) + x₁) ^ p₁ * ((l : R) - (j : R) + x₂) ^ p₂ *
            (-1 : R) ^ l * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rw [polyBernoulliBivar_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [genStirlingSecond_def]
  calc
    (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
        ∑ j ∈ Finset.range (l + 1),
          (-1 : R) ^ j * (l.choose j : R) *
            (1 * ((l - j : ℕ) : R) + x₁) ^ p₁ * (1 * ((l - j : ℕ) : R) + x₂) ^ p₂) *
        (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))
        = ((l.factorial : R) * algebraMap ℚ R (1 / (l.factorial : ℚ))) *
            ∑ j ∈ Finset.range (l + 1),
              (-1 : R) ^ j * (l.choose j : R) *
                (((l - j : ℕ) : R) + x₁) ^ p₁ * (((l - j : ℕ) : R) + x₂) ^ p₂ *
                (-1 : R) ^ l * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_mul]
      ring
    _ = ∑ j ∈ Finset.range (l + 1),
          (-1 : R) ^ j * (l.choose j : R) *
            ((l : R) - (j : R) + x₁) ^ p₁ * ((l : R) - (j : R) + x₂) ^ p₂ *
            (-1 : R) ^ l * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
      rw [factorial_mul_inv_algebraMap, one_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Explicit closed formula for $B_{1, 1}^{(k)}(x_1, x_2)$. -/
theorem polyBernoulliBivar_one_one (k : ℤ) (x₁ x₂ : R) :
    polyBernoulliBivar k 1 1 x₁ x₂ =
      2 * algebraMap ℚ R (1 / ((3 : ℚ) ^ k)) -
        algebraMap ℚ R (1 / ((2 : ℚ) ^ k)) * (x₁ + x₂ + 1) + x₁ * x₂ := by
  rw [polyBernoulliBivar_def]
  have hr : 1 + 1 + 1 = 3 := rfl
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : genStirlingSecond (1 : R) x₁ 1 x₂ 1 1 0 = x₁ * x₂ := by simp
  have hs1 : genStirlingSecond (1 : R) x₁ 1 x₂ 1 1 1 = (x₁ + 1) * (x₂ + 1) - x₁ * x₂ := by
    simp [genStirlingSecond_one_one_right]
  have hs2 : genStirlingSecond (1 : R) x₁ 1 x₂ 1 1 2 = 1 :=
    genStirlingSecond_one_add x₁ x₂ 1 1
  rw [hs0, hs1, hs2]
  norm_num
  ring

/-- Explicit closed formula for $B_{1, 2}^{(k)}(x_1, x_2)$. -/
theorem polyBernoulliBivar_one_two (k : ℤ) (x₁ x₂ : R) :
    polyBernoulliBivar k 1 2 x₁ x₂ =
      algebraMap ℚ R (1 / ((3 : ℚ) ^ k)) * (2 * x₁ + 4 * x₂ + 6) -
        algebraMap ℚ R (1 / ((2 : ℚ) ^ k)) * (x₁ * (2 * x₂ + 1) + (x₂ + 1) ^ 2) +
        x₁ * x₂ ^ 2 - 6 * algebraMap ℚ R (1 / ((4 : ℚ) ^ k)) := by
  rw [polyBernoulliBivar_eq_double_sum]
  have hr : 1 + 2 + 1 = 4 := rfl
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Addition formula for bi-variate poly-Bernoulli polynomials:
$B_{p_1, p_2}^{(k)}(x_1, x_2) =
\sum_{j_1=0}^{p_1} \sum_{j_2=0}^{p_2} \binom{p_1}{j_1} \binom{p_2}{j_2}
(x_1 - y_1)^{p_1 - j_1} (x_2 - y_2)^{p_2 - j_2} B_{j_1, j_2}^{(k)}(y_1, y_2)$. -/
theorem polyBernoulliBivar_add (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ y₁ y₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - y₁) ^ (p₁ - j₁) * (x₂ - y₂) ^ (p₂ - j₂) *
          polyBernoulliBivar k j₁ j₂ y₁ y₂ := by
  rw [polyBernoulliBivar_def]
  have hterm : ∀ l ∈ Finset.range (p₁ + p₂ + 1),
      genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
            (x₁ - y₁) ^ (p₁ - j₁) * (x₂ - y₂) ^ (p₂ - j₂) *
            (genStirlingSecond (1 : R) y₁ 1 y₂ j₂ j₁ l * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) := by
    intro l _
    rw [genStirlingSecond_shift x₁ x₂ y₁ y₂ p₂ p₁ l]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hj₁p : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  have hj₂p : j₂ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  rw [← Finset.mul_sum]
  congr 1
  rw [polyBernoulliBivar_def]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
  have hjl : j₁ + j₂ < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
  rw [genStirlingSecond_eq_zero_of_lt hjl, zero_mul, zero_mul, zero_mul]

/-- Expansion of $B_{p_1, p_2}^{(k)}(x_1, x_2)$ in terms of shifted univariate poly-Bernoulli
polynomials $B_{j_1 + j_2}^{(k)}(y)$. -/
theorem polyBernoulliBivar_eq_sum_uni (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ y : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x₁ - y) ^ (p₁ - j₁) * (x₂ - y) ^ (p₂ - j₂) *
          polyBernoulliUni k (j₁ + j₂) y := by
  rw [polyBernoulliBivar_add k p₁ p₂ x₁ x₂ y y]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [polyBernoulliBivar_diag]

/-- Expansion of $B_{p_1, p_2}^{(k)}(x_1, x_2)$ in terms of poly-Bernoulli numbers
$B_{j_1 + j_2}^{(k)}$. -/
theorem polyBernoulliBivar_eq_sum_num (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ x₂ =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
          algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂)) := by
  have h := polyBernoulliBivar_eq_sum_uni k p₁ p₂ x₁ x₂ 0
  simpa only [sub_zero, polyBernoulliUni_zero] using h

/-- Unit-shift binomial identity for bi-variate poly-Bernoulli polynomials:
$B_{p_1, p_2}^{(k)}(x_1 + 1, x_2 + 1) =
\sum_{j_1=0}^{p_1} \sum_{j_2=0}^{p_2} \binom{p_1}{j_1} \binom{p_2}{j_2}
B_{j_1, j_2}^{(k)}(x_1, x_2)$. -/
theorem polyBernoulliBivar_add_one (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar k p₁ p₂ (x₁ + 1) (x₂ + 1) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * polyBernoulliBivar k j₁ j₂ x₁ x₂ := by
  have h := polyBernoulliBivar_add k p₁ p₂ (x₁ + 1) (x₂ + 1) x₁ x₂
  simpa [add_sub_cancel_left] using h

/-- Formula expressing $B_{p_1 + p_2}^{(k)}(x)$ in terms of bi-variate poly-Bernoulli polynomials
$B_{j_1, j_2}^{(k)}(y_1, y_2)$. -/
theorem polyBernoulliUni_add_eq_sum_bivar (k : ℤ) (p₁ p₂ : ℕ) (x y₁ y₂ : R) :
    polyBernoulliUni k (p₁ + p₂) x =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) *
          (x - y₁) ^ (p₁ - j₁) * (x - y₂) ^ (p₂ - j₂) *
          polyBernoulliBivar k j₁ j₂ y₁ y₂ := by
  rw [← polyBernoulliBivar_diag k p₁ p₂ x, polyBernoulliBivar_add k p₁ p₂ x x y₁ y₂]

/-- Evaluation along the $x_1 = 0$ axis:
$B_{p_1, p_2}^{(k)}(0, x_2) = \sum_{j_2=0}^{p_2} \binom{p_2}{j_2} x_2^{p_2 - j_2}
B_{p_1 + j_2}^{(k)}$. -/
theorem polyBernoulliBivar_zero_fst (k : ℤ) (p₁ p₂ : ℕ) (x₂ : R) :
    polyBernoulliBivar k p₁ p₂ 0 x₂ =
      ∑ j₂ ∈ Finset.range (p₂ + 1),
        (p₂.choose j₂ : R) * x₂ ^ (p₂ - j₂) * algebraMap ℚ R (polyBernoulliNum k (p₁ + j₂)) := by
  rw [polyBernoulliBivar_eq_sum_num, Finset.sum_range_succ]
  have hzero :
      ∑ j₁ ∈ Finset.range p₁, ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (0 : R) ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂)) = 0 := by
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    have hlt : j₁ < p₁ := Finset.mem_range.mp hj₁
    rw [zero_pow (by omega : p₁ - j₁ ≠ 0)]
    ring
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j₂ _ ↦ by simp [mul_assoc]

/-- Evaluation along the $x_2 = 0$ axis:
$B_{p_1, p_2}^{(k)}(x_1, 0) = \sum_{j_1=0}^{p_1} \binom{p_1}{j_1} x_1^{p_1 - j_1}
B_{j_1 + p_2}^{(k)}$. -/
theorem polyBernoulliBivar_zero_snd (k : ℤ) (p₁ p₂ : ℕ) (x₁ : R) :
    polyBernoulliBivar k p₁ p₂ x₁ 0 =
      ∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * x₁ ^ (p₁ - j₁) * algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂)) := by
  rw [polyBernoulliBivar_swap, polyBernoulliBivar_zero_fst]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [Nat.add_comm]

/-- Shifted factorial--Stirling identity:
$\sum_{l=0}^{p_1 + p_2} S_{1, x_1}^{1, x_2, p_2}(p_1, l) (-1)^l (l + r)! =
r!\, (x_1 - r - 1)^{p_1} (x_2 - r - 1)^{p_2}$ for all $r \in \mathbb{N}$. -/
theorem sum_genStirlingSecond_mul_factorial_add (p₁ p₂ r : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * ((l + r).factorial : R) =
      (r.factorial : R) * (x₁ - (r : R) - 1) ^ p₁ * (x₂ - (r : R) - 1) ^ p₂ := by
  have hexp : ∀ l : ℕ,
      genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * ((l + r).factorial : R) =
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            ((Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R)) := by
    intro l
    rw [genStirlingSecond_eq_sum_stirlingSecond]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [Finset.sum_congr rfl fun l _ ↦ hexp l, Finset.sum_comm]
  have hinner : ∀ j₁ ∈ Finset.range (p₁ + 1),
      ∑ l ∈ Finset.range (p₁ + p₂ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            ((Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R)) =
        ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            ((r.factorial : R) * (-((r : R) + 1)) ^ (j₁ + j₂)) := by
    intro j₁ hj₁
    have hj₁p : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂p : j₂ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [← Finset.mul_sum]
    congr 1
    have htrunc :
        ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R) =
          ∑ l ∈ Finset.range (j₁ + j₂ + 1),
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * ((l + r).factorial : R) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
      have hlt : j₁ + j₂ < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    rw [htrunc]
    have hcast := congrArg (Int.castRingHom R)
      (sum_stirlingSecond_mul_neg_one_pow_mul_factorial_add (j₁ + j₂) r)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] using hcast
  rw [Finset.sum_congr rfl hinner]
  have hfact :
      (∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            ((r.factorial : R) * (-((r : R) + 1)) ^ (j₁ + j₂))) =
        (r.factorial : R) *
          (∑ j₁ ∈ Finset.range (p₁ + 1),
            (-((r : R) + 1)) ^ j₁ * x₁ ^ (p₁ - j₁) * (p₁.choose j₁ : R)) *
          (∑ j₂ ∈ Finset.range (p₂ + 1),
            (-((r : R) + 1)) ^ j₂ * x₂ ^ (p₂ - j₂) * (p₂.choose j₂ : R)) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [pow_add]; ring
  rw [hfact, ← add_pow (-((r : R) + 1)) x₁ p₁, ← add_pow (-((r : R) + 1)) x₂ p₂]
  have h1 : -((r : R) + 1) + x₁ = x₁ - (r : R) - 1 := by ring
  have h2 : -((r : R) + 1) + x₂ = x₂ - (r : R) - 1 := by ring
  rw [h1, h2]

/-- Closed evaluation at order $k = 0$: $B_{p_1, p_2}^{(0)}(x_1, x_2) = (x_1 - 1)^{p_1}
(x_2 - 1)^{p_2}$. -/
@[simp, grind =]
theorem polyBernoulliBivar_zero_left (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar 0 p₁ p₂ x₁ x₂ = (x₁ - 1) ^ p₁ * (x₂ - 1) ^ p₂ := by
  have h := sum_genStirlingSecond_mul_factorial_add p₁ p₂ 0 x₁ x₂
  simp only [add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero] at h
  rw [polyBernoulliBivar_def, ← h]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

/-- Closed evaluation at order $k = -1$: $B_{p_1, p_2}^{(-1)}(x_1, x_2) = (x_1 - 2)^{p_1}
(x_2 - 2)^{p_2}$. -/
@[simp, grind =]
theorem polyBernoulliBivar_neg_one_left (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    polyBernoulliBivar (-1) p₁ p₂ x₁ x₂ = (x₁ - 2) ^ p₁ * (x₂ - 2) ^ p₂ := by
  have h := sum_genStirlingSecond_mul_factorial_add p₁ p₂ 1 x₁ x₂
  simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h
  have h21 : x₁ - 1 - 1 = x₁ - 2 := by ring
  have h22 : x₂ - 1 - 1 = x₂ - 2 := by ring
  rw [h21, h22] at h
  rw [polyBernoulliBivar_def, ← h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfac : ((l + 1).factorial : R) = (l.factorial : R) * ((l : R) + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  simp only [zpow_neg, zpow_one, one_div, inv_inv, map_add, map_natCast, map_one]
  ring

/-- Univariate polynomial in the first variable representing $x_1 \mapsto
B_{p_1, p_2}^{(k)}(x_1, x_2)$. -/
noncomputable def polyBernoulliBivarPolyFst (k : ℤ) (p₁ p₂ : ℕ) (x₂ : R) : R[X] :=
  ∑ j₁ ∈ Finset.range (p₁ + 1),
    Polynomial.monomial (p₁ - j₁)
      ((p₁.choose j₁ : R) *
        ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₂.choose j₂ : R) * x₂ ^ (p₂ - j₂) * algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂)))

/-- Evaluating `polyBernoulliBivarPolyFst` at $x_1$ yields `polyBernoulliBivar`. -/
@[simp, grind =]
theorem eval_polyBernoulliBivarPolyFst (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    (polyBernoulliBivarPolyFst k p₁ p₂ x₂).eval x₁ = polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  rw [polyBernoulliBivarPolyFst, Polynomial.eval_finsetSum, polyBernoulliBivar_eq_sum_num]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Polynomial.eval_monomial, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Derivative in the first variable of `polyBernoulliBivarPolyFst` at successor degree. -/
theorem derivative_polyBernoulliBivarPolyFst_succ (k : ℤ) (p₁ p₂ : ℕ) (x₂ : R) :
    Polynomial.derivative (polyBernoulliBivarPolyFst k (p₁ + 1) p₂ x₂) =
      ((p₁ + 1 : ℕ) : R[X]) * polyBernoulliBivarPolyFst k p₁ p₂ x₂ := by
  rw [polyBernoulliBivarPolyFst, map_sum, Finset.sum_range_succ, Nat.sub_self,
    Polynomial.monomial_zero_left, Polynomial.derivative_C, add_zero, polyBernoulliBivarPolyFst,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hjp : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  have hchoose :
      ((p₁ + 1).choose j₁ : R) * ((p₁ + 1 - j₁ : ℕ) : R) =
        ((p₁ + 1 : ℕ) : R) * (p₁.choose j₁ : R) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) (choose_mul_sub_succ hjp)
  rw [Polynomial.derivative_monomial, (by omega : p₁ + 1 - j₁ - 1 = p₁ - j₁),
    ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]
  congr 1
  calc
    ((p₁ + 1).choose j₁ : R) *
        (∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₂.choose j₂ : R) * x₂ ^ (p₂ - j₂) * algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂))) *
        ((p₁ + 1 - j₁ : ℕ) : R)
        = (((p₁ + 1).choose j₁ : R) * ((p₁ + 1 - j₁ : ℕ) : R)) *
            ∑ j₂ ∈ Finset.range (p₂ + 1),
              (p₂.choose j₂ : R) * x₂ ^ (p₂ - j₂) *
                algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂)) := by ring
    _ = ((p₁ + 1 : ℕ) : R) * ((p₁.choose j₁ : R) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * x₂ ^ (p₂ - j₂) *
              algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂))) := by
      rw [hchoose, mul_assoc]

/-- Derivative in the first variable of `polyBernoulliBivarPolyFst`. -/
theorem derivative_polyBernoulliBivarPolyFst (k : ℤ) (p₁ p₂ : ℕ) (x₂ : R) :
    Polynomial.derivative (polyBernoulliBivarPolyFst k p₁ p₂ x₂) =
      (p₁ : R[X]) * polyBernoulliBivarPolyFst k (p₁ - 1) p₂ x₂ := by
  cases p₁ with
  | zero =>
    rw [polyBernoulliBivarPolyFst, zero_add, Finset.sum_range_one, Nat.sub_self,
      Polynomial.monomial_zero_left, Polynomial.derivative_C, Nat.cast_zero, zero_mul]
  | succ p₁ => simpa using derivative_polyBernoulliBivarPolyFst_succ k p₁ p₂ x₂

/-- Univariate polynomial in the second variable representing $x_2 \mapsto
B_{p_1, p_2}^{(k)}(x_1, x_2)$. -/
noncomputable def polyBernoulliBivarPolySnd (k : ℤ) (p₁ p₂ : ℕ) (x₁ : R) : R[X] :=
  polyBernoulliBivarPolyFst k p₂ p₁ x₁

/-- Evaluating `polyBernoulliBivarPolySnd` at $x_2$ yields `polyBernoulliBivar`. -/
@[simp, grind =]
theorem eval_polyBernoulliBivarPolySnd (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    (polyBernoulliBivarPolySnd k p₁ p₂ x₁).eval x₂ = polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  rw [polyBernoulliBivarPolySnd, eval_polyBernoulliBivarPolyFst, polyBernoulliBivar_swap]

/-- Derivative in the second variable of `polyBernoulliBivarPolySnd` at successor degree. -/
theorem derivative_polyBernoulliBivarPolySnd_succ (k : ℤ) (p₁ p₂ : ℕ) (x₁ : R) :
    Polynomial.derivative (polyBernoulliBivarPolySnd k p₁ (p₂ + 1) x₁) =
      ((p₂ + 1 : ℕ) : R[X]) * polyBernoulliBivarPolySnd k p₁ p₂ x₁ :=
  derivative_polyBernoulliBivarPolyFst_succ k p₂ p₁ x₁

/-- Derivative in the second variable of `polyBernoulliBivarPolySnd`. -/
theorem derivative_polyBernoulliBivarPolySnd (k : ℤ) (p₁ p₂ : ℕ) (x₁ : R) :
    Polynomial.derivative (polyBernoulliBivarPolySnd k p₁ p₂ x₁) =
      (p₂ : R[X]) * polyBernoulliBivarPolySnd k p₁ (p₂ - 1) x₁ :=
  derivative_polyBernoulliBivarPolyFst k p₂ p₁ x₁

end BivAlgebra

/-- Two-variable polynomial $B_{p_1, p_2}^{(k)}(X_0, X_1) \in \mathbb{Q}[X_0, X_1]$. -/
noncomputable def polyBernoulliBivarPoly (k : ℤ) (p₁ p₂ : ℕ) : MvPolynomial (Fin 2) ℚ :=
  polyBernoulliBivar k p₁ p₂ (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Definitional unfolding of `polyBernoulliBivarPoly`. -/
theorem polyBernoulliBivarPoly_def (k : ℤ) (p₁ p₂ : ℕ) :
    polyBernoulliBivarPoly k p₁ p₂ =
      polyBernoulliBivar k p₁ p₂ (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  rfl

/-- Evaluation of `polyBernoulliBivarPoly` at `![x₁, x₂]` over any commutative $\mathbb{Q}$-algebra
$R$ equals `polyBernoulliBivar k p₁ p₂ x₁ x₂`. -/
@[simp, grind =]
theorem aeval_polyBernoulliBivarPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    MvPolynomial.aeval ![x₁, x₂] (polyBernoulliBivarPoly k p₁ p₂) =
      polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  rw [polyBernoulliBivarPoly_def, map_polyBernoulliBivar]
  simp

/-- Monomial expansion of `polyBernoulliBivarPoly`. -/
theorem polyBernoulliBivarPoly_eq_sum (k : ℤ) (p₁ p₂ : ℕ) :
    polyBernoulliBivarPoly k p₁ p₂ =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        MvPolynomial.C ((p₁.choose j₁ : ℚ) * (p₂.choose j₂ : ℚ) * polyBernoulliNum k (j₁ + j₂)) *
          MvPolynomial.X 0 ^ (p₁ - j₁) * MvPolynomial.X 1 ^ (p₂ - j₂) := by
  rw [polyBernoulliBivarPoly_def, polyBernoulliBivar_eq_sum_num]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp only [← MvPolynomial.C_eq_algebraMap, ← map_natCast MvPolynomial.C, map_mul]
  ring

private lemma rename_swap_polyBernoulliBivarPoly (k : ℤ) (p₁ p₂ : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (polyBernoulliBivarPoly k p₁ p₂) =
      polyBernoulliBivarPoly k p₂ p₁ := by
  rw [polyBernoulliBivarPoly_def, polyBernoulliBivarPoly_def,
    map_polyBernoulliBivar (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))]
  simp only [MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact polyBernoulliBivar_swap k p₁ p₂ (MvPolynomial.X 1) (MvPolynomial.X 0)

/-- Partial derivative with respect to the first variable at successor degree:
$\partial_{X_0} B_{p_1 + 1, p_2}^{(k)} = (p_1 + 1) B_{p_1, p_2}^{(k)}$. -/
theorem pderiv_zero_polyBernoulliBivarPoly_succ (k : ℤ) (p₁ p₂ : ℕ) :
    MvPolynomial.pderiv 0 (polyBernoulliBivarPoly k (p₁ + 1) p₂) =
      ((p₁ + 1 : ℕ) : MvPolynomial (Fin 2) ℚ) * polyBernoulliBivarPoly k p₁ p₂ := by
  rw [polyBernoulliBivarPoly_eq_sum, polyBernoulliBivarPoly_eq_sum, map_sum, Finset.sum_range_succ,
    Finset.mul_sum]
  have htop :
      MvPolynomial.pderiv (0 : Fin 2)
          (∑ j₂ ∈ Finset.range (p₂ + 1),
            MvPolynomial.C (((p₁ + 1).choose (p₁ + 1) : ℚ) * (p₂.choose j₂ : ℚ) *
                polyBernoulliNum k (p₁ + 1 + j₂)) *
              MvPolynomial.X 0 ^ (p₁ + 1 - (p₁ + 1)) * MvPolynomial.X 1 ^ (p₂ - j₂)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp only [Nat.sub_self, pow_zero, mul_one, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hjp : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  have hchoose :
      ((p₁ + 1).choose j₁ : ℚ) * ((p₁ + 1 - j₁ : ℕ) : ℚ) =
        ((p₁ + 1 : ℕ) : ℚ) * (p₁.choose j₁ : ℚ) := by
    exact_mod_cast choose_mul_sub_succ hjp
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [mul_one, mul_zero, add_zero, (by omega : p₁ + 1 - j₁ - 1 = p₁ - j₁)]
  rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_eq_natCast]
  calc
    (MvPolynomial.C (((p₁ + 1).choose j₁ : ℚ) * (p₂.choose j₂ : ℚ) *
          polyBernoulliNum k (j₁ + j₂)) *
        (MvPolynomial.C ((p₁ + 1 - j₁ : ℕ) : ℚ) * MvPolynomial.X 0 ^ (p₁ - j₁)) *
        MvPolynomial.X 1 ^ (p₂ - j₂) : MvPolynomial (Fin 2) ℚ)
        = MvPolynomial.C (((p₁ + 1).choose j₁ : ℚ) * ((p₁ + 1 - j₁ : ℕ) : ℚ) *
              (p₂.choose j₂ : ℚ) * polyBernoulliNum k (j₁ + j₂)) *
            MvPolynomial.X 0 ^ (p₁ - j₁) * MvPolynomial.X 1 ^ (p₂ - j₂) := by
      simp only [map_mul]
      ring
    _ = MvPolynomial.C ((p₁ + 1 : ℕ) : ℚ) *
          (MvPolynomial.C ((p₁.choose j₁ : ℚ) * (p₂.choose j₂ : ℚ) *
              polyBernoulliNum k (j₁ + j₂)) *
            MvPolynomial.X 0 ^ (p₁ - j₁) * MvPolynomial.X 1 ^ (p₂ - j₂)) := by
      rw [hchoose]
      simp only [map_mul]
      ring

/-- Partial derivative with respect to the first variable:
$\partial_{X_0} B_{p_1, p_2}^{(k)} = p_1 B_{p_1 - 1, p_2}^{(k)}$. -/
theorem pderiv_zero_polyBernoulliBivarPoly (k : ℤ) (p₁ p₂ : ℕ) :
    MvPolynomial.pderiv 0 (polyBernoulliBivarPoly k p₁ p₂) =
      (p₁ : MvPolynomial (Fin 2) ℚ) * polyBernoulliBivarPoly k (p₁ - 1) p₂ := by
  cases p₁ with
  | zero =>
    rw [Nat.cast_zero, zero_mul, polyBernoulliBivarPoly_eq_sum, zero_add, Finset.sum_range_one,
      map_sum]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp only [Nat.sub_self, pow_zero, mul_one, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero]
  | succ p₁ => simpa using pderiv_zero_polyBernoulliBivarPoly_succ k p₁ p₂

/-- Partial derivative with respect to the second variable at successor degree:
$\partial_{X_1} B_{p_1, p_2 + 1}^{(k)} = (p_2 + 1) B_{p_1, p_2}^{(k)}$. -/
theorem pderiv_one_polyBernoulliBivarPoly_succ (k : ℤ) (p₁ p₂ : ℕ) :
    MvPolynomial.pderiv 1 (polyBernoulliBivarPoly k p₁ (p₂ + 1)) =
      ((p₂ + 1 : ℕ) : MvPolynomial (Fin 2) ℚ) * polyBernoulliBivarPoly k p₁ p₂ := by
  have hsw : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  rw [← rename_swap_polyBernoulliBivarPoly k (p₂ + 1) p₁]
  conv_lhs =>
    arg 1
    rw [← hsw]
  rw [MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective,
    pderiv_zero_polyBernoulliBivarPoly_succ, map_mul, map_natCast,
    rename_swap_polyBernoulliBivarPoly]

/-- Partial derivative with respect to the second variable:
$\partial_{X_1} B_{p_1, p_2}^{(k)} = p_2 B_{p_1, p_2 - 1}^{(k)}$. -/
theorem pderiv_one_polyBernoulliBivarPoly (k : ℤ) (p₁ p₂ : ℕ) :
    MvPolynomial.pderiv 1 (polyBernoulliBivarPoly k p₁ p₂) =
      (p₂ : MvPolynomial (Fin 2) ℚ) * polyBernoulliBivarPoly k p₁ (p₂ - 1) := by
  have hsw : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  rw [← rename_swap_polyBernoulliBivarPoly k p₂ p₁]
  conv_lhs =>
    arg 1
    rw [← hsw]
  rw [MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective,
    pderiv_zero_polyBernoulliBivarPoly, map_mul, map_natCast,
    rename_swap_polyBernoulliBivarPoly]

end Bivariate

/-! ### Multivariate and 3-Variable Poly-Bernoulli Polynomials -/

section Multivariate

section MultiAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-variable poly-Bernoulli polynomial
$B_{p_0, \dots, p_{n-1}}^{(k)}(x_0, \dots, x_{n-1})$ over a commutative $\mathbb{Q}$-algebra
$R$. -/
def polyBernoulliMulti (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) : R :=
  ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
    multiGenStirlingSecond x p l * (-1 : R) ^ l * (l.factorial : R) *
      algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))

/-- Definitional unfolding of `polyBernoulliMulti`. -/
theorem polyBernoulliMulti_def (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) :
    polyBernoulliMulti k p x =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
        multiGenStirlingSecond x p l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rfl

/-- Commutativity of `polyBernoulliMulti` with $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_polyBernoulliMulti {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) :
    f (polyBernoulliMulti k p x) = polyBernoulliMulti k p (fun i ↦ f (x i)) := by
  simp only [polyBernoulliMulti_def, multiGenStirlingSecond_def, map_sum, map_mul, map_pow,
    map_neg, map_one, map_natCast, map_prod, AlgHom.commutes]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 4
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_add, map_natCast]

/-- Specialization of `polyBernoulliMulti` to `n = 0`. -/
@[simp, grind =]
theorem polyBernoulliMulti_fin_zero (k : ℤ) (p : Fin 0 → ℕ) (x : Fin 0 → R) :
    polyBernoulliMulti k p x = 1 := by
  simp [polyBernoulliMulti_def]

/-- Bridge from `polyBernoulliMulti` at `n = 1` to `polyBernoulliUni`. -/
theorem polyBernoulliMulti_fin_one (k : ℤ) (p : Fin 1 → ℕ) (x : Fin 1 → R) :
    polyBernoulliMulti k p x = polyBernoulliUni k (p 0) (x 0) := by
  simp only [polyBernoulliMulti_def, polyBernoulliUni_def, Fin.sum_univ_one]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [multiGenStirlingSecond_fin_one]

/-- Bridge from `polyBernoulliMulti` at `n = 2` to `polyBernoulliBivar`. -/
theorem polyBernoulliMulti_fin_two (k : ℤ) (p : Fin 2 → ℕ) (x : Fin 2 → R) :
    polyBernoulliMulti k p x = polyBernoulliBivar k (p 0) (p 1) (x 0) (x 1) := by
  simp only [polyBernoulliMulti_def, polyBernoulliBivar_def, Fin.sum_univ_two]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [multiGenStirlingSecond_fin_two]

/-- Expansion of `polyBernoulliMulti` in terms of standard Stirling numbers of the second kind.
-/
theorem polyBernoulliMulti_eq_sum_stirlingSecond (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) :
    polyBernoulliMulti k p x =
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
        ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
          (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
            (Nat.stirlingSecond (∑ i : Fin n, q i) l : R) * (-1 : R) ^ l *
            (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rw [polyBernoulliMulti_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [multiGenStirlingSecond_eq_sum_stirlingSecond, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- Expansion of `polyBernoulliMulti` in terms of poly-Bernoulli numbers `polyBernoulliNum`. -/
theorem polyBernoulliMulti_eq_sum_num (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) :
    polyBernoulliMulti k p x =
      ∑ q ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (p i + 1)),
        (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
          algebraMap ℚ R (polyBernoulliNum k (∑ i : Fin n, q i)) := by
  rw [polyBernoulliMulti_eq_sum_stirlingSecond, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : ∑ i : Fin n, q i ≤ ∑ i : Fin n, p i :=
    Finset.sum_le_sum fun i _ ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hq) i))
  have hreord :
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
          (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
            (Nat.stirlingSecond (∑ i : Fin n, q i) l : R) * (-1 : R) ^ l *
            (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        (∏ i : Fin n, ((p i).choose (q i) : R) * x i ^ (p i - q i)) *
          ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
            (Nat.stirlingSecond (∑ i : Fin n, q i) l : R) * (-1 : R) ^ l *
              (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hreord]
  congr 1
  have htrunc :
      ∑ l ∈ Finset.range ((∑ i : Fin n, p i) + 1),
          (Nat.stirlingSecond (∑ i : Fin n, q i) l : R) * (-1 : R) ^ l *
            (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) =
        ∑ l ∈ Finset.range ((∑ i : Fin n, q i) + 1),
          (Nat.stirlingSecond (∑ i : Fin n, q i) l : R) * (-1 : R) ^ l *
            (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hlj ↦ ?_).symm
    have hlt : ∑ i : Fin n, q i < l := by simp only [Finset.mem_range, not_lt] at hlj; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  rw [htrunc, polyBernoulliNum_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [div_eq_mul_inv, map_mul, map_natCast, map_pow, map_neg, map_one, one_mul]

/-- The $3$-variable poly-Bernoulli polynomial $B_{p_1, p_2, p_3}^{(k)}(x_1, x_2, x_3)$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
def polyBernoulliTrivar (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) : R :=
  polyBernoulliMulti k ![p₁, p₂, p₃] ![x₁, x₂, x₃]

/-- Definitional unfolding of `polyBernoulliTrivar`. -/
theorem polyBernoulliTrivar_def (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ =
      polyBernoulliMulti k ![p₁, p₂, p₃] ![x₁, x₂, x₃] := by
  rfl

/-- Bridge from `polyBernoulliMulti` at `n = 3` to `polyBernoulliTrivar`. -/
theorem polyBernoulliMulti_fin_three (k : ℤ) (p : Fin 3 → ℕ) (x : Fin 3 → R) :
    polyBernoulliMulti k p x = polyBernoulliTrivar k (p 0) (p 1) (p 2) (x 0) (x 1) (x 2) := by
  have hp : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [polyBernoulliTrivar_def, ← hp, ← hx]

/-- Explicit expansion of `polyBernoulliTrivar` in terms of poly-Bernoulli numbers
`polyBernoulliNum`. -/
theorem polyBernoulliTrivar_eq_sum_num (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ =
      ∑ j₁ ∈ Finset.range (p₁ + 1),
        ∑ j₂ ∈ Finset.range (p₂ + 1),
          ∑ j₃ ∈ Finset.range (p₃ + 1),
            (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (p₃.choose j₃ : R) *
              x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) * x₃ ^ (p₃ - j₃) *
              algebraMap ℚ R (polyBernoulliNum k (j₁ + j₂ + j₃)) := by
  rw [polyBernoulliTrivar_def, polyBernoulliMulti_eq_sum_num]
  let f : ℕ × ℕ × ℕ → Fin 3 → ℕ := fun j ↦ ![j.1, j.2.1, j.2.2]
  have hbij :
      ∑ q ∈ Fintype.piFinset (fun i : Fin 3 ↦ Finset.range (![p₁, p₂, p₃] i + 1)),
          (∏ i : Fin 3, ((![p₁, p₂, p₃] i).choose (q i) : R) *
              (![x₁, x₂, x₃] i) ^ (![p₁, p₂, p₃] i - q i)) *
            algebraMap ℚ R (polyBernoulliNum k (∑ i : Fin 3, q i)) =
        ∑ j ∈ Finset.range (p₁ + 1) ×ˢ (Finset.range (p₂ + 1) ×ˢ Finset.range (p₃ + 1)),
          (∏ i : Fin 3, ((![p₁, p₂, p₃] i).choose (f j i) : R) *
              (![x₁, x₂, x₃] i) ^ (![p₁, p₂, p₃] i - f j i)) *
            algebraMap ℚ R (polyBernoulliNum k (∑ i : Fin 3, f j i)) := by
    refine (Finset.sum_nbij f ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_product, Finset.mem_range] at hj
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i <;> simp [f, hj]
    · intro j₁ _ j₂ _ heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    · intro q hq
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hq
      refine ⟨(q 0, q 1, q 2), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
        exact ⟨hq 0, hq 1, hq 2⟩
      · ext i
        fin_cases i <;> rfl
    · intro j _
      rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦ ?_
  simp only [f, Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Reduction of `polyBernoulliTrivar` to `polyBernoulliBivar` when $p_3 = 0$. -/
@[simp, grind =]
theorem polyBernoulliTrivar_zero_third (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ 0 x₁ x₂ x₃ = polyBernoulliBivar k p₁ p₂ x₁ x₂ := by
  rw [polyBernoulliTrivar_eq_sum_num, polyBernoulliBivar_eq_sum_num]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp [mul_assoc]

end MultiAlgebra

/-- Multivariate polynomial $B_{p_0, \dots, p_{n-1}}^{(k)}(X_0, \dots, X_{n-1}) \in
\mathbb{Q}[X_0, \dots, X_{n-1}]$. -/
noncomputable def polyBernoulliMultiPoly (k : ℤ) {n : ℕ} (p : Fin n → ℕ) :
    MvPolynomial (Fin n) ℚ :=
  polyBernoulliMulti k p MvPolynomial.X

/-- Definitional unfolding of `polyBernoulliMultiPoly`. -/
theorem polyBernoulliMultiPoly_def (k : ℤ) {n : ℕ} (p : Fin n → ℕ) :
    polyBernoulliMultiPoly k p = polyBernoulliMulti k p MvPolynomial.X := by
  rfl

/-- Evaluation of `polyBernoulliMultiPoly` over any commutative $\mathbb{Q}$-algebra $R$
coincides with `polyBernoulliMulti`. -/
@[simp, grind =]
theorem aeval_polyBernoulliMultiPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R) :
    MvPolynomial.aeval x (polyBernoulliMultiPoly k p) = polyBernoulliMulti k p x := by
  rw [polyBernoulliMultiPoly_def, map_polyBernoulliMulti]
  simp

end Multivariate

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational and polynomial evaluations confirming consistency of `polyBernoulliNum`,
`polyBernoulliUni`, `polyBernoulliBivar`, `polyBernoulliBivarPoly`, and `polyBernoulliTrivar`. -/
theorem exists_polyBernoulliBivar_nonvacuous_witness :
    polyBernoulliNum 1 2 = 1 / 6 ∧
      polyBernoulliNum 0 3 = -1 ∧
      polyBernoulliUni (1 : ℤ) 2 (1 / 2 : ℚ) = -1 / 12 ∧
      polyBernoulliBivar (1 : ℤ) 1 1 (2 : ℚ) 3 = 11 / 3 ∧
      polyBernoulliBivar (-1 : ℤ) 1 2 (3 : ℚ) 5 = 9 ∧
      polyBernoulliTrivar 0 1 1 1 (2 : ℚ) 3 4 = 6 ∧
      MvPolynomial.pderiv 0 (polyBernoulliBivarPoly 1 1 2) = polyBernoulliBivarPoly 1 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [polyBernoulliNum_one_left]
    norm_num
  · simp
    norm_num
  · rw [polyBernoulliUni_one_left]
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ]
  · norm_num [polyBernoulliBivar_one_one]
  · simp
    norm_num
  · rw [polyBernoulliTrivar_eq_sum_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · rw [pderiv_zero_polyBernoulliBivarPoly_succ]
    simp

end Witnesses

end Papers.arxiv_2211_09278
