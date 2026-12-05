module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim,
"Some identities and properties on degenerate Stirling numbers", arXiv:2201.07431 (v1),
https://arxiv.org/abs/2201.07431v1. Original paper copyright (c) 2022 Taekyun Kim and
Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2201_07431.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degenerate Laguerre Polynomials, Lah Numbers, and Negated-Parameter Stirling Identities

Rodrigues formulas and generating series for generalized degenerate Laguerre rational expressions,
their Lah-number expansion, Pochhammer and Lah transitions involving unsigned degenerate Stirling
numbers of the first kind, negated-parameter identities for degenerate Stirling numbers of both
kinds, and a joint intended-domain non-vacuity witness.

## Main declarations

- `Real.kimDegGenLaguerre_eq_rodrigues`, `Real.genLaguerre_eval_eq_rodrigues`,
  `Real.genLaguerre_eval_eq_iterate_deriv_sub`: Rodrigues and differential-operator iterate
  formulas for generalized degenerate Laguerre expressions $L_{n, \lambda}^{(\alpha)}(x)$ and
  classical generalized Laguerre polynomials $L_n^{(\alpha)}(x)$ on $(0, \infty)$.
- `PowerSeries.kimDegGenLaguerreSeries`,
  `PowerSeries.binomialSeries_neg_mul_subst_degExp_eq_kimDegGenLaguerreSeries`,
  `Real.hasSum_kimDegGenLaguerre_mul_pow`: formal and convergent real generating series for
  $L_{n, \lambda}^{(\alpha)}(x)$ away from the pole $1 + \lambda x = 0$.
- `Ring.kimDegGenLaguerre_sub_neg_eq_sum_lahNumber`: Lah-number expansion of
  $L_{n - p, -\lambda}^{(p - 1)}(-x)$ away from $1 + \lambda x = 0$.
- `Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg`,
  `Polynomial.ascPochhammer_eq_sum_neg_kimDegUnsignedStirlingFirst_mul`,
  `Ring.lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg`,
  `Ring.lahNumber_eq_sum_neg_kimDegUnsignedStirlingFirst_mul`: repaired rising-to-degenerate-falling
  Pochhammer expansions and degenerate Stirling matrix factorizations of the Lah numbers, paired
  with counterexamples `Ring.eval_ascPochhammer_ne_sum_kimDegUnsignedStirlingFirst_mul` and
  `Ring.lahNumber_ne_sum_kimDegUnsignedStirlingFirst_mul`.
- `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg`, `Ring.kimDegStirlingSecond_neg_eq_sum`,
  `Ring.sum_lahNumber_mul_neg_one_pow_mul_kimDegStirlingSecond`,
  `Ring.kimDegUnsignedStirlingFirst_neg_eq_sum_mul_lahNumber`: negated-parameter Lah and binomial
  convolution identities for $S_{2, -\lambda}(n, p)$ and ${n \brack p}_{-\lambda}$, paired with
  counterexample `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg_ne_sum_lahNumber`.
- `Real.exists_kimDegStirling_joint_domain_witness`: joint real domain inhabitation and
  degenerate-versus-classical separation witness across all core families.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07431v1`):

- Eq. (7) (`\label{7}`, lines 110--114, generalized Laguerre Rodrigues and operator-iterate
  formulas): `Real.genLaguerre_eval_eq_rodrigues`, `Real.genLaguerre_eval_eq_iterate_deriv_sub`.
- Eqs. (48)--(49) (`\label{47}`--`\label{48}`, lines 429--435, degenerate Laguerre Rodrigues
  formula): `Real.kimDegGenLaguerre_eq_rodrigues`.
- Eq. (51) (`\label{50}`, lines 445--447, degenerate Laguerre generating function):
  `PowerSeries.kimDegGenLaguerreSeries`, `PowerSeries.kimDegGenLaguerreSeries_def`,
  `PowerSeries.coeff_kimDegGenLaguerreSeries`,
  `PowerSeries.binomialSeries_neg_mul_subst_degExp_eq_kimDegGenLaguerreSeries`,
  `Real.hasSum_kimDegGenLaguerre_mul_pow`.
- Theorem 11 (lines 465--469): `Ring.kimDegGenLaguerre_sub_neg_eq_sum_lahNumber`.
- Eqs. (53)--(54) (`\label{52}`--`\label{53}`, lines 479--486):
  `Ring.eval_ascPochhammer_ne_sum_kimDegUnsignedStirlingFirst_mul`,
  `Ring.lahNumber_ne_sum_kimDegUnsignedStirlingFirst_mul`,
  `Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg`,
  `Polynomial.ascPochhammer_eq_sum_neg_kimDegUnsignedStirlingFirst_mul`,
  `Ring.lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg`,
  `Ring.lahNumber_eq_sum_neg_kimDegUnsignedStirlingFirst_mul`.
- Eq. (56) (`\label{55}`, lines 494--498) and Theorem 13 (lines 500--504):
  `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg_ne_sum_lahNumber`,
  `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg`.
- Eq. (58) (`\label{57}`, line 514):
  `Ring.sum_lahNumber_mul_neg_one_pow_mul_kimDegStirlingSecond`.
- Theorem 14 (lines 517--522): `Ring.kimDegStirlingSecond_neg_eq_sum`.
- Theorem 15 (lines 534--539): `Ring.kimDegUnsignedStirlingFirst_neg_eq_sum_mul_lahNumber`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07431

open scoped Topology _root_.PowerSeries

section

open Finset _root_.Polynomial

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma monic_descPochhammer_ring {R : Type*} [CommRing R] :
    ∀ k : ℕ, (descPochhammer R k).Monic
  | 0 => by rw [descPochhammer_zero]; exact monic_one
  | k + 1 => by
    rw [descPochhammer_succ_right, ← C_eq_natCast]
    exact (monic_descPochhammer_ring k).mul (monic_X_sub_C _)

private lemma natDegree_descPochhammer_ring {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ k : ℕ, (descPochhammer R k).natDegree = k
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, ← C_eq_natCast,
      (monic_descPochhammer_ring k).natDegree_mul (monic_X_sub_C _),
      natDegree_descPochhammer_ring k, natDegree_X_sub_C]

private lemma descPochhammer_comp_neg_X_ring {R : Type*} [CommRing R] :
    ∀ k : ℕ, (descPochhammer R k).comp (-X) = (-1 : R) ^ k • ascPochhammer R k
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, ascPochhammer_succ_right, mul_comp, sub_comp, X_comp,
      natCast_comp, descPochhammer_comp_neg_X_ring k, pow_succ, smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, map_neg, map_one, ← C_eq_natCast]
    ring

private lemma eval_descPochhammer_natCast {R : Type*} [CommRing R] (m k : ℕ) :
    (descPochhammer R k).eval (m : R) = (k.factorial : R) * (m.choose k : R) := by
  have h2 : ∀ j : ℕ, (descPochhammer ℤ j).smeval (m : R) = (descPochhammer R j).eval (m : R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  have h1 : (descPochhammer ℤ k).smeval (m : R) = (m.descFactorial k : R) :=
    descPochhammer_smeval_eq_descFactorial m k
  rw [← h2 k, h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma factorial_mul_choose_eq_eval_descPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (k : ℕ) :
    (k.factorial : K) * Ring.choose r k = (descPochhammer K k).eval r := by
  have h := PowerSeries.factorial_mul_coeff_binomialSeries (R := K) r k
  rwa [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at h

private lemma factorial_mul_choose_add_sub_one {K : Type*} [Field K] [CharZero K]
    (r : K) (m : ℕ) :
    (m.factorial : K) * Ring.choose (r + (m : K) - 1) m = (ascPochhammer K m).eval r := by
  have h1 : (m.factorial : K) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma neg_one_pow_mul_choose_neg {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    (-1 : K) ^ m * Ring.choose (-r) m = Ring.choose (r + (m : K) - 1) m := by
  rw [Ring.choose_neg r m, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_eq_mul,
    Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma sum_Icc_eq_sum_range_of_lt_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (n p : ℕ) (hzero : ∀ {k}, k < p → f k = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc p n, f k := by
  refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_).symm
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc, not_and_or] at hnot
    exact hzero (by omega)

private lemma sum_Icc_eq_sum_range_add {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {p n : ℕ} (hpn : p ≤ n) :
    ∑ k ∈ Finset.Icc p n, f k = ∑ j ∈ Finset.range (n - p + 1), f (p + j) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ p + j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - p, ?_, by have := (Finset.mem_Icc.mp hk).1; omega⟩) (fun _ _ ↦ rfl)
  · have := Finset.mem_range.mp hj; rw [Finset.mem_Icc]; omega
  · have := Finset.mem_Icc.mp hk; rw [Finset.mem_range]; omega

end Helpers

/-! ### Section 1: Rodrigues formulas for generalized and degenerate Laguerre expressions -/

namespace Real

private lemma contDiffAt_degenerateExp_neg_one (lam : ℝ) {x : ℝ} (hpos : 0 < 1 + lam * x)
    (n : ℕ) :
    ContDiffAt ℝ n (Real.degenerateExp lam (-1)) x := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : Real.degenerateExp 0 (-1) = fun y : ℝ ↦ Real.exp (-1 * y) :=
      funext fun y ↦ Real.degenerateExp_zero_left (-1) y
    rw [heq]
    fun_prop
  · have heq : Real.degenerateExp lam (-1) = fun y : ℝ ↦ (1 + lam * y) ^ (-1 / lam) :=
      funext fun y ↦ Real.degenerateExp_of_ne_zero hlam (-1) y
    rw [heq]
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hpos.ne'

private lemma hasDerivAt_degenerateExp_neg_one (lam : ℝ) {y : ℝ} (hy : 0 < 1 + lam * y) :
    HasDerivAt (Real.degenerateExp lam (-1))
      (-Real.degenerateExp lam (-1) y * (1 + lam * y)⁻¹) y := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : Real.degenerateExp 0 (-1) = fun z : ℝ ↦ Real.exp (-z) :=
      funext fun z ↦ by simp [Real.degenerateExp_zero_left]
    rw [heq]
    simpa using (hasDerivAt_id y).neg.exp
  · have heq : Real.degenerateExp lam (-1) = fun z : ℝ ↦ (1 + lam * z) ^ (-1 / lam) :=
      funext fun z ↦ Real.degenerateExp_of_ne_zero hlam (-1) z
    rw [heq]
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + lam * z) lam y := by
      simpa using ((hasDerivAt_id y).const_mul lam).const_add 1
    have hrpow := (Real.hasDerivAt_rpow_const (p := -1 / lam) (Or.inl hy.ne')).comp y hlin
    refine hrpow.congr_deriv ?_
    have hsplit : (1 + lam * y) ^ (-1 / lam - 1) =
        (1 + lam * y) ^ (-1 / lam) * (1 + lam * y)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_neg_one]
    dsimp only
    rw [hsplit]
    field_simp [hlam]

private lemma iteratedDeriv_degenerateExp_neg_one (lam : ℝ) :
    ∀ (k : ℕ) {y : ℝ}, 0 < 1 + lam * y →
      iteratedDeriv k (Real.degenerateExp lam (-1)) y =
        (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          Real.degenerateExp lam (-1) y * (1 + lam * y)⁻¹ ^ k
  | 0, y, _ => by simp
  | k + 1, y, hy => by
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℝ | 0 < 1 + lam * z} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : iteratedDeriv k (Real.degenerateExp lam (-1)) =ᶠ[𝓝 y]
        fun z : ℝ ↦ (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (Real.degenerateExp lam (-1) z * (1 + lam * z)⁻¹ ^ k) := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      rw [iteratedDeriv_degenerateExp_neg_one lam k hz]
      ring
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + lam * z) lam y := by
      simpa using ((hasDerivAt_id y).const_mul lam).const_add 1
    have hinv_pow : HasDerivAt (fun z : ℝ ↦ (1 + lam * z)⁻¹ ^ k)
        ((k : ℝ) * (1 + lam * y)⁻¹ ^ (k - 1) * (-lam / (1 + lam * y) ^ 2)) y :=
      (hlin.inv hy.ne').pow k
    have hprod : HasDerivAt
        (fun z : ℝ ↦ (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (Real.degenerateExp lam (-1) z * (1 + lam * z)⁻¹ ^ k))
        ((-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (-Real.degenerateExp lam (-1) y * (1 + lam * y)⁻¹ * (1 + lam * y)⁻¹ ^ k +
            Real.degenerateExp lam (-1) y *
              ((k : ℝ) * (1 + lam * y)⁻¹ ^ (k - 1) * (-lam / (1 + lam * y) ^ 2)))) y :=
      ((hasDerivAt_degenerateExp_neg_one lam hy).mul hinv_pow).const_mul
        ((-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k)
    rw [hprod.deriv, Ring.kimDegAscFactorial_succ, pow_succ (-1 : ℝ) k]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_eq_one_div, one_div_pow]
      have hne : 1 + lam * y ≠ 0 := hy.ne'
      field_simp [hne]
      ring

/-- Rodrigues derivative representation
$\frac{1}{n!} x^{-\alpha} e_\lambda(x) \frac{\mathrm{d}^n}{\mathrm{d}x^n}
\left(x^{n + \alpha} e_\lambda^{-1}(x)\right) = L_{n, \lambda}^{(\alpha)}(x)$ for the generalized
degenerate Laguerre rational expression on $x > 0$ and $1 + \lambda x > 0$. -/
theorem kimDegGenLaguerre_eq_rodrigues
    (lam α : ℝ) {x : ℝ} (hx : 0 < x) (hpos : 0 < 1 + lam * x) (n : ℕ) :
    1 / (n.factorial : ℝ) * x ^ (-α) * Real.degenerateExp lam 1 x *
      iteratedDeriv n (fun y : ℝ ↦ y ^ ((n : ℝ) + α) * Real.degenerateExp lam (-1) y) x =
      Ring.kimDegGenLaguerre lam α x n := by
  have hcomm : (fun y : ℝ ↦ y ^ ((n : ℝ) + α) * Real.degenerateExp lam (-1) y) =
      fun y : ℝ ↦ Real.degenerateExp lam (-1) y * y ^ ((n : ℝ) + α) :=
    funext fun y ↦ mul_comm _ _
  have hf : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ ((n : ℝ) + α)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hg : ContDiffAt ℝ n (Real.degenerateExp lam (-1)) x :=
    contDiffAt_degenerateExp_neg_one lam hpos n
  have hexp_cancel : Real.degenerateExp lam 1 x * Real.degenerateExp lam (-1) x = 1 := by
    rw [← Real.degenerateExp_add 1 (-1) x hpos, add_neg_cancel, Real.degenerateExp_zero_right]
  rw [hcomm, iteratedDeriv_fun_mul hg hf, Finset.mul_sum, Ring.kimDegGenLaguerre_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_degenerateExp_neg_one lam k hpos, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, ← factorial_mul_choose_eq_eval_descPochhammer]
  have hx_pow : x ^ (-α) * x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) = x ^ k := by
    rw [← Real.rpow_add hx, Nat.cast_sub hkn]
    have hexp_eq : -α + ((n : ℝ) + α - ((n : ℝ) - (k : ℝ))) = (k : ℝ) := by ring
    rw [hexp_eq, Real.rpow_natCast]
  have hfac_eq : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdiv_pow : x ^ k * (1 + lam * x)⁻¹ ^ k = (x / (1 + lam * x)) ^ k := by
    rw [div_eq_mul_inv, mul_pow]
  calc
    1 / (n.factorial : ℝ) * x ^ (-α) * Real.degenerateExp lam 1 x *
        ((n.choose k : ℝ) *
          ((-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
            Real.degenerateExp lam (-1) x * (1 + lam * x)⁻¹ ^ k) *
          (((n - k).factorial : ℝ) * Ring.choose ((n : ℝ) + α) (n - k) *
            x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ))))
        = (1 / (n.factorial : ℝ) * (n.choose k : ℝ) * ((n - k).factorial : ℝ)) *
            (Real.degenerateExp lam 1 x * Real.degenerateExp lam (-1) x) *
            ((x ^ (-α) * x ^ ((n : ℝ) + α - ((n - k : ℕ) : ℝ))) * (1 + lam * x)⁻¹ ^ k) *
            (Ring.choose ((n : ℝ) + α) (n - k) * (-1 : ℝ) ^ k *
              Ring.kimDegAscFactorial lam 1 k) := by ring
    _ = Ring.choose ((n : ℝ) + α) (n - k) * (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (1 / (k.factorial : ℝ)) * (x / (1 + lam * x)) ^ k := by
        rw [hexp_cancel, mul_one, hx_pow, hdiv_pow]
        field_simp [hn_ne, hk_ne]
        rw [← hfac_eq]
        ring

/-- Classical Rodrigues formula
$\frac{1}{n!} x^{-\alpha} e^x \frac{\mathrm{d}^n}{\mathrm{d}x^n}\left(e^{-x} x^{n + \alpha}\right)
= L_n^{(\alpha)}(x)$ for the generalized Laguerre polynomial on $x > 0$. -/
theorem genLaguerre_eval_eq_rodrigues
    (α : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    1 / (n.factorial : ℝ) * x ^ (-α) * Real.exp x *
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y) * y ^ ((n : ℝ) + α)) x =
      (Polynomial.genLaguerre ℝ α n).eval x := by
  have hrod := kimDegGenLaguerre_eq_rodrigues 0 α hx (by norm_num : (0 : ℝ) < 1 + 0 * x) n
  have hfun : (fun y : ℝ ↦ y ^ ((n : ℝ) + α) * Real.degenerateExp 0 (-1) y) =
      fun y : ℝ ↦ Real.exp (-y) * y ^ ((n : ℝ) + α) :=
    funext fun y ↦ by rw [Real.degenerateExp_zero_left, neg_one_mul, mul_comm]
  rw [hfun] at hrod
  simpa using hrod

/-- Differential-operator iterate representation
$x^{-\alpha} \frac{1}{n!} \left(\frac{\mathrm{d}}{\mathrm{d}x} - 1\right)^n x^{n + \alpha} =
L_n^{(\alpha)}(x)$ of the generalized Laguerre polynomial on $(0, \infty)$. -/
theorem genLaguerre_eval_eq_iterate_deriv_sub
    (α : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ (-α) * (1 / (n.factorial : ℝ)) *
      ((fun g : ℝ → ℝ ↦ deriv g - g)^[n] (fun y : ℝ ↦ y ^ ((n : ℝ) + α)) x) =
      (Polynomial.genLaguerre ℝ α n).eval x := by
  let f : ℝ → ℝ := fun y ↦ y ^ ((n : ℝ) + α)
  let H : ℝ → ℝ := fun y ↦ Real.exp (-y) * f y
  let D : (ℝ → ℝ) → ℝ → ℝ := fun g ↦ deriv g - g
  have hiter : ∀ k : ℕ, ∀ {y : ℝ}, 0 < y → (D^[k] f) y = Real.exp y * iteratedDeriv k H y := by
    intro k
    induction k with
    | zero =>
      intro y _
      simp only [Function.iterate_zero_apply, iteratedDeriv_zero, H, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    | succ k ih =>
      intro y hy
      have hev : D^[k] f =ᶠ[𝓝 y] fun z : ℝ ↦ Real.exp z * iteratedDeriv k H z := by
        filter_upwards [Ioi_mem_nhds hy] with z hz using ih hz
      have hH : ContDiffOn ℝ (k + 1 : ℕ) H (Set.Ioi 0) := fun z hz ↦
        ((by fun_prop : ContDiffAt ℝ (k + 1 : ℕ) (fun w : ℝ ↦ Real.exp (-w)) z).mul
          (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hz).ne')).contDiffWithinAt
      have hd : DifferentiableAt ℝ (iteratedDeriv k H) y :=
        ((hH.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr k.lt_succ_self)
          isOpen_Ioi.uniqueDiffOn).congr
            (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm).differentiableAt (Ioi_mem_nhds hy)
      have hprod : HasDerivAt (fun z : ℝ ↦ Real.exp z * iteratedDeriv k H z) _ y :=
        (Real.hasDerivAt_exp y).mul hd.hasDerivAt
      rw [Function.iterate_succ_apply']
      dsimp only [D]
      rw [Pi.sub_apply, hev.deriv_eq, ih hy, hprod.deriv, ← iteratedDeriv_succ]
      ring
  change x ^ (-α) * (1 / (n.factorial : ℝ)) * (D^[n] f x) = (Polynomial.genLaguerre ℝ α n).eval x
  rw [hiter n hx, ← genLaguerre_eval_eq_rodrigues α hx n]
  dsimp only [H, f]
  ring

end Real

end

/-! ### Section 2: Formal and analytic generating series for degenerate Laguerre expressions -/

namespace PowerSeries

open _root_.PowerSeries

section KimDegGenLaguerreSeries

variable {K : Type*} [Field K] [CharZero K]

/-- Formal ordinary generating series
$\sum_{n=0}^{\infty} L_{n, \lambda}^{(\alpha)}(x) X^n \in K\llbracket X \rrbracket$ of the
generalized degenerate Laguerre rational expressions over a characteristic-zero field $K$. -/
noncomputable def kimDegGenLaguerreSeries (lam α x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.kimDegGenLaguerre lam α x n

/-- Unfolding identity for `PowerSeries.kimDegGenLaguerreSeries`. -/
theorem kimDegGenLaguerreSeries_def (lam α x : K) :
    kimDegGenLaguerreSeries lam α x =
      PowerSeries.mk fun n ↦ Ring.kimDegGenLaguerre lam α x n := rfl

@[simp, grind =] theorem coeff_kimDegGenLaguerreSeries (lam α x : K) (n : ℕ) :
    coeff n (kimDegGenLaguerreSeries lam α x) = Ring.kimDegGenLaguerre lam α x n :=
  coeff_mk _ _

private lemma invOfUnit_one_sub_X_eq_rescale_binomialSeries :
    invOfUnit (1 - X : K⟦X⟧) 1 = rescale (-1 : K) (binomialSeries K (-1 : K)) := by
  have h1 : rescale (-1 : K) (binomialSeries K (1 : K)) = (1 - X : K⟦X⟧) := by
    have hnat : binomialSeries K (1 : K) = (1 + X : K⟦X⟧) := by
      simpa using binomialSeries_nat (A := K) (R := K) 1
    rw [hnat, map_add, map_one, rescale_neg_one_X, sub_eq_add_neg]
  have hmul : (1 - X : K⟦X⟧) * rescale (-1 : K) (binomialSeries K (-1 : K)) = 1 := by
    rw [← h1, ← map_mul, ← binomialSeries_add, add_neg_cancel, binomialSeries_zero, map_one]
  calc
    invOfUnit (1 - X : K⟦X⟧) 1
        = invOfUnit (1 - X : K⟦X⟧) 1 *
            ((1 - X : K⟦X⟧) * rescale (-1 : K) (binomialSeries K (-1 : K))) := by
          rw [hmul, mul_one]
    _ = (invOfUnit (1 - X : K⟦X⟧) 1 * (1 - X : K⟦X⟧)) *
          rescale (-1 : K) (binomialSeries K (-1 : K)) := by rw [mul_assoc]
    _ = rescale (-1 : K) (binomialSeries K (-1 : K)) := by
          rw [invOfUnit_mul (1 - X : K⟦X⟧) 1 (by simp), one_mul]

private lemma invOfUnit_one_sub_X_pow_eq_rescale_binomialSeries :
    ∀ k : ℕ, (invOfUnit (1 - X : K⟦X⟧) 1) ^ k =
      rescale (-1 : K) (binomialSeries K (-(k : K)))
  | 0 => by simp [binomialSeries_zero]
  | k + 1 => by
    rw [pow_succ, invOfUnit_one_sub_X_pow_eq_rescale_binomialSeries k,
      invOfUnit_one_sub_X_eq_rescale_binomialSeries, ← map_mul, ← binomialSeries_add]
    push_cast
    ring_nf

/-- Formal generating-series identity
$(1 - X)^{-(\alpha + 1)} e_\lambda^{-1}\left(\frac{x}{1 + \lambda x} \frac{X}{1 - X}\right) =
\sum_{n=0}^{\infty} L_{n, \lambda}^{(\alpha)}(x) X^n$ in $K\llbracket X \rrbracket$ for
$1 + \lambda x \neq 0$. -/
theorem binomialSeries_neg_mul_subst_degExp_eq_kimDegGenLaguerreSeries
    (α : K) {lam x : K} (hden : 1 + lam * x ≠ 0) :
    PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1))) *
      PowerSeries.subst
        (PowerSeries.C (x / (1 + lam * x)) *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1))
        (PowerSeries.degExp lam (-1)) =
      PowerSeries.kimDegGenLaguerreSeries lam α x := by
  set u : K := x / (1 + lam * x)
  set w : K⟦X⟧ := invOfUnit (1 - X : K⟦X⟧) 1
  set a : K⟦X⟧ := C u * (X * w)
  set B : K⟦X⟧ := rescale (-1 : K) (binomialSeries K (-(α + 1)))
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero' (by simp [a])
  have ha_pow : ∀ k : ℕ, a ^ k = X ^ k * (C (u ^ k) * w ^ k) := fun k ↦ by
    dsimp only [a]; rw [mul_pow, mul_pow, ← map_pow]; ring
  have htrunc : ∀ (n m : ℕ), m ≤ n →
      coeff m (subst a (degExp lam (-1))) =
        coeff m (∑ k ∈ Finset.range (n + 1), C (coeff k (degExp lam (-1))) * a ^ k) := by
    intro n m hmn
    rw [coeff_subst' ha, map_sum]
    simp_rw [coeff_C_mul, smul_eq_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hkn
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hkn
    have hz : coeff m (a ^ k) = 0 := by
      rw [ha_pow k, coeff_X_pow_mul', ite_eq_right (by omega)]
    exact hk (by rw [hz, mul_zero])
  ext n
  have hmul_eq :
      coeff n (B * subst a (degExp lam (-1))) =
        coeff n (B * ∑ k ∈ Finset.range (n + 1), C (coeff k (degExp lam (-1))) * a ^ k) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    exact congrArg _ (htrunc n ij.2 (by have := Finset.mem_antidiagonal.mp hij; omega))
  rw [hmul_eq, Finset.mul_sum, map_sum, coeff_kimDegGenLaguerreSeries, Ring.kimDegGenLaguerre_def]
  refine Finset.sum_congr rfl fun k hk ↦ mul_right_cancel₀ (pow_ne_zero k hden) ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hBa : B * (C (coeff k (degExp lam (-1))) * a ^ k) =
      X ^ k * (C (coeff k (degExp lam (-1)) * u ^ k) *
        rescale (-1 : K) (binomialSeries K (-(α + 1 + (k : K))))) := by
    rw [ha_pow k, invOfUnit_one_sub_X_pow_eq_rescale_binomialSeries k]
    dsimp only [B]
    have hprod_b : rescale (-1 : K) (binomialSeries K (-(α + 1))) *
        rescale (-1 : K) (binomialSeries K (-(k : K))) =
        rescale (-1 : K) (binomialSeries K (-(α + 1 + (k : K)))) := by
      rw [← map_mul, ← binomialSeries_add]; congr 2; ring
    calc
      rescale (-1 : K) (binomialSeries K (-(α + 1))) *
          (C (coeff k (degExp lam (-1))) *
            (X ^ k * (C (u ^ k) * rescale (-1 : K) (binomialSeries K (-(k : K))))))
          = X ^ k * ((C (coeff k (degExp lam (-1))) * C (u ^ k)) *
              (rescale (-1 : K) (binomialSeries K (-(α + 1))) *
                rescale (-1 : K) (binomialSeries K (-(k : K))))) := by ring
      _ = X ^ k * (C (coeff k (degExp lam (-1)) * u ^ k) *
            rescale (-1 : K) (binomialSeries K (-(α + 1 + (k : K))))) := by
            rw [← map_mul, hprod_b]
  rw [hBa, coeff_X_pow_mul', ite_eq_left hkn, coeff_C_mul, coeff_rescale, binomialSeries_coeff,
    smul_eq_mul, mul_one, neg_one_pow_mul_choose_neg, coeff_degExp, Algebra.smul_def,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, Ring.degenerateDescFactorial_neg_arg]
  have harg : α + 1 + (k : K) + ((n - k : ℕ) : K) - 1 = (n : K) + α := by
    rw [Nat.cast_sub hkn]; ring
  have hu_pow : u ^ k * (1 + lam * x) ^ k = x ^ k := by
    dsimp only [u]; rw [← mul_pow, div_mul_cancel₀ x hden]
  rw [harg, one_div, mul_assoc (_ * _ : K) ((x / (1 + lam * x)) ^ k) ((1 + lam * x) ^ k),
    show (x / (1 + lam * x)) ^ k * (1 + lam * x) ^ k = x ^ k by
      rw [← mul_pow, div_mul_cancel₀ x hden]]
  linear_combination ((k.factorial : K)⁻¹ * ((-1 : K) ^ k * Ring.kimDegAscFactorial lam 1 k) *
    Ring.choose ((n : K) + α) (n - k)) * hu_pow

end KimDegGenLaguerreSeries

end PowerSeries

section

open Finset _root_.Polynomial

namespace Real

private lemma abs_choose_add_le (α : ℝ) (k m : ℕ) :
    |Ring.choose (((k + m : ℕ) : ℝ) + α) m| ≤ Ring.choose (((k + m : ℕ) : ℝ) + |α|) m := by
  have h1 := factorial_mul_choose_add_sub_one (α + (k : ℝ) + 1) m
  have h2 := factorial_mul_choose_add_sub_one (|α| + (k : ℝ) + 1) m
  have heq1 : α + (k : ℝ) + 1 + (m : ℝ) - 1 = ((k + m : ℕ) : ℝ) + α := by push_cast; ring
  have heq2 : |α| + (k : ℝ) + 1 + (m : ℝ) - 1 = ((k + m : ℕ) : ℝ) + |α| := by push_cast; ring
  rw [heq1] at h1
  rw [heq2] at h2
  have hp_le : ∀ j : ℕ, |(ascPochhammer ℝ j).eval (α + (k : ℝ) + 1)| ≤
      (ascPochhammer ℝ j).eval (|α| + (k : ℝ) + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, abs_mul]
      have hpos_kj : (0 : ℝ) ≤ (k : ℝ) + 1 + (j : ℝ) := by positivity
      have hstep : |α + (k : ℝ) + 1 + (j : ℝ)| ≤ |α| + (k : ℝ) + 1 + (j : ℝ) := by
        calc
          |α + (k : ℝ) + 1 + (j : ℝ)| = |α + ((k : ℝ) + 1 + (j : ℝ))| := by ring_nf
          _ ≤ |α| + |(k : ℝ) + 1 + (j : ℝ)| := abs_add_le _ _
          _ = |α| + (k : ℝ) + 1 + (j : ℝ) := by rw [abs_of_nonneg hpos_kj]; ring
      exact mul_le_mul ih hstep (abs_nonneg _) (le_trans (abs_nonneg _) ih)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hmul_le : (m.factorial : ℝ) * |Ring.choose (((k + m : ℕ) : ℝ) + α) m| ≤
      (m.factorial : ℝ) * Ring.choose (((k + m : ℕ) : ℝ) + |α|) m := by
    calc
      (m.factorial : ℝ) * |Ring.choose (((k + m : ℕ) : ℝ) + α) m|
          = |(m.factorial : ℝ) * Ring.choose (((k + m : ℕ) : ℝ) + α) m| := by
            rw [abs_mul, abs_of_pos hfac_pos]
      _ = |(ascPochhammer ℝ m).eval (α + (k : ℝ) + 1)| := by rw [h1]
      _ ≤ (ascPochhammer ℝ m).eval (|α| + (k : ℝ) + 1) := hp_le m
      _ = (m.factorial : ℝ) * Ring.choose (((k + m : ℕ) : ℝ) + |α|) m := h2.symm
  exact le_of_mul_le_mul_left hmul_le hfac_pos

private lemma abs_kimDegAscFactorial_one_le (lam : ℝ) (k : ℕ) :
    |Ring.kimDegAscFactorial lam 1 k| ≤ Ring.kimDegAscFactorial |lam| 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Ring.kimDegAscFactorial_succ, Ring.kimDegAscFactorial_succ, abs_mul]
    have hstep : |1 + (k : ℝ) * lam| ≤ 1 + (k : ℝ) * |lam| := by
      calc
        |1 + (k : ℝ) * lam| ≤ |(1 : ℝ)| + |(k : ℝ) * lam| := abs_add_le _ _
        _ = 1 + (k : ℝ) * |lam| := by
          rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul ih hstep (abs_nonneg _) (le_trans (abs_nonneg _) ih)

private lemma hasSum_row_laguerre_aux (lam α u t : ℝ) (ht : |t| < 1) (k : ℕ) :
    HasSum
      (fun m : ℕ ↦
        Ring.choose (((k + m : ℕ) : ℝ) + α) m * (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (1 / (k.factorial : ℝ)) * u ^ k * t ^ (k + m))
      ((1 / (1 - t) ^ (α + 1)) *
        (degenerateDescFactorial lam (-1) k * ((t / (1 - t) * u) ^ k / (k.factorial : ℝ)))) := by
  have hnt : |-t| < 1 := by simpa only [abs_neg] using ht
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hbin := Real.hasSum_choose_mul_pow (-(α + 1 + (k : ℝ))) hnt
  have hbin' : HasSum (fun m : ℕ ↦ Ring.choose (((k + m : ℕ) : ℝ) + α) m * t ^ m)
      ((1 - t) ^ (-(α + 1 + (k : ℝ)))) := by
    rw [show (1 : ℝ) + -t = 1 - t by ring] at hbin
    refine hbin.congr_fun fun m ↦ ?_
    have hch := neg_one_pow_mul_choose_neg (α + 1 + (k : ℝ)) m
    have harg : α + 1 + (k : ℝ) + (m : ℝ) - 1 = ((k + m : ℕ) : ℝ) + α := by push_cast; ring
    rw [harg] at hch
    symm
    calc
      Ring.choose (-(α + 1 + (k : ℝ))) m * (-t) ^ m
          = ((-1 : ℝ) ^ m * Ring.choose (-(α + 1 + (k : ℝ))) m) * t ^ m := by
            rw [neg_eq_neg_one_mul t, mul_pow]; ring
      _ = Ring.choose (((k + m : ℕ) : ℝ) + α) m * t ^ m := by rw [hch]
  set c : ℝ := (-1 : ℝ) ^ k * Ring.kimDegAscFactorial lam 1 k *
    (1 / (k.factorial : ℝ)) * u ^ k * t ^ k
  have hlim : c * (1 - t) ^ (-(α + 1 + (k : ℝ))) =
      (1 / (1 - t) ^ (α + 1)) *
        (degenerateDescFactorial lam (-1) k * ((t / (1 - t) * u) ^ k / (k.factorial : ℝ))) := by
    dsimp only [c]
    have hrpow : (1 - t) ^ (-(α + 1 + (k : ℝ))) =
        (1 / (1 - t) ^ (α + 1)) * ((1 - t)⁻¹ ^ k) := by
      rw [show -(α + 1 + (k : ℝ)) = -(α + 1) + -(k : ℝ) by ring, Real.rpow_add h1t,
        Real.rpow_neg h1t.le, Real.rpow_neg h1t.le, Real.rpow_natCast, one_div, inv_pow]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hrpow, Ring.degenerateDescFactorial_neg_arg]
    simp only [inv_eq_one_div, div_pow, mul_pow, one_pow]
    field_simp [h1t.ne', hk_ne]
  rw [← hlim]
  refine (hbin'.mul_left c).congr_fun fun m ↦ ?_
  dsimp only [c]; rw [pow_add]; ring

/-- Convergent real generating-function identity
$\sum_{n=0}^{\infty} L_{n, \lambda}^{(\alpha)}(x) t^n = \frac{1}{(1 - t)^{\alpha + 1}}
e_\lambda^{-1}\left(\frac{t}{1 - t} \frac{x}{1 + \lambda x}\right)$ for $1 + \lambda x \neq 0$,
$|t| < 1$, and
$\left|\lambda \left(\frac{|t|}{1 - |t|} \frac{x}{1 + \lambda x}\right)\right| < 1$. -/
theorem hasSum_kimDegGenLaguerre_mul_pow
    {lam α x t : ℝ} (hden : 1 + lam * x ≠ 0) (ht : |t| < 1)
    (hlam : |lam * (|t| / (1 - |t|) * (x / (1 + lam * x)))| < 1) :
    HasSum (fun n : ℕ ↦ Ring.kimDegGenLaguerre lam α x n * t ^ n)
      ((1 / (1 - t) ^ (α + 1)) *
        Real.degenerateExp lam (-1) (t / (1 - t) * (x / (1 + lam * x)))) := by
  set u : ℝ := x / (1 + lam * x)
  let f : ℕ × ℕ → ℝ := fun p ↦
    Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + α) p.2 * (-1 : ℝ) ^ p.1 *
      Ring.kimDegAscFactorial lam 1 p.1 * (1 / (p.1.factorial : ℝ)) * u ^ p.1 * t ^ (p.1 + p.2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + |α|) p.2 * (-1 : ℝ) ^ p.1 *
      Ring.kimDegAscFactorial |lam| 1 p.1 * (1 / (p.1.factorial : ℝ)) *
        (-|u|) ^ p.1 * |t| ^ (p.1 + p.2)
  have ht_abs : |(|t|)| < 1 := by simpa only [abs_abs] using ht
  have hnorm_le : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hsign : (-1 : ℝ) ^ p.1 * Ring.kimDegAscFactorial |lam| 1 p.1 *
        (1 / (p.1.factorial : ℝ)) * (-|u|) ^ p.1 =
        Ring.kimDegAscFactorial |lam| 1 p.1 * (1 / (p.1.factorial : ℝ)) * |u| ^ p.1 := by
      have hp : (-1 : ℝ) ^ p.1 * (-|u|) ^ p.1 = |u| ^ p.1 := by
        rw [← mul_pow, neg_one_mul, neg_neg]
      linear_combination Ring.kimDegAscFactorial |lam| 1 p.1 * (1 / (p.1.factorial : ℝ)) * hp
    have hg_simp : g p = Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + |α|) p.2 *
        (Ring.kimDegAscFactorial |lam| 1 p.1 * (1 / (p.1.factorial : ℝ)) * |u| ^ p.1) *
        |t| ^ (p.1 + p.2) := by
      dsimp only [g]; linear_combination
        Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + |α|) p.2 * |t| ^ (p.1 + p.2) * hsign
    rw [Real.norm_eq_abs, hg_simp]
    dsimp only [f]
    have habs_f : |Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + α) p.2 * (-1 : ℝ) ^ p.1 *
        Ring.kimDegAscFactorial lam 1 p.1 * (1 / (p.1.factorial : ℝ)) * u ^ p.1 *
        t ^ (p.1 + p.2)| =
        |Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + α) p.2| *
          (|Ring.kimDegAscFactorial lam 1 p.1| * (1 / (p.1.factorial : ℝ)) * |u| ^ p.1) *
          |t| ^ (p.1 + p.2) := by
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / (p.1.factorial : ℝ) by positivity)]
      ring
    rw [habs_f]
    have hch := abs_choose_add_le α p.1 p.2
    have hasc := abs_kimDegAscFactorial_one_le lam p.1
    have hch_nonneg : 0 ≤ Ring.choose (((p.1 + p.2 : ℕ) : ℝ) + |α|) p.2 :=
      (abs_nonneg _).trans hch
    gcongr
  have hg_nonneg : 0 ≤ g := fun p ↦ le_trans (norm_nonneg (f p)) (hnorm_le p)
  have hg_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ g (k, m))
      ((1 / (1 - |t|) ^ (|α| + 1)) *
        (degenerateDescFactorial |lam| (-1) k *
          ((|t| / (1 - |t|) * (-|u|)) ^ k / (k.factorial : ℝ)))) :=
    fun k ↦ hasSum_row_laguerre_aux |lam| |α| (-|u|) |t| ht_abs k
  have hlam_maj : |(|lam| * (|t| / (1 - |t|) * (-|u|)))| < 1 := by
    simpa only [abs_mul, abs_neg, abs_abs] using hlam
  have hg_outer : HasSum
      (fun k : ℕ ↦ (1 / (1 - |t|) ^ (|α| + 1)) *
        (degenerateDescFactorial |lam| (-1) k *
          ((|t| / (1 - |t|) * (-|u|)) ^ k / (k.factorial : ℝ))))
      ((1 / (1 - |t|) ^ (|α| + 1)) *
        Real.degenerateExp |lam| (-1) (|t| / (1 - |t|) * (-|u|))) :=
    (Real.hasSum_degenerateExp hlam_maj).mul_left _
  have hg_sum : Summable g := by
    rw [summable_prod_of_nonneg hg_nonneg]
    exact ⟨fun k ↦ (hg_row k).summable, hg_outer.summable.congr fun k ↦ ((hg_row k).tsum_eq).symm⟩
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hnorm_le
  have hf_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ f (k, m))
      ((1 / (1 - t) ^ (α + 1)) *
        (degenerateDescFactorial lam (-1) k *
          ((t / (1 - t) * u) ^ k / (k.factorial : ℝ)))) :=
    fun k ↦ hasSum_row_laguerre_aux lam α u t ht k
  have hlam_actual : |lam * (t / (1 - t) * u)| < 1 := by
    have h1_abs : 0 < 1 - |t| := sub_pos.mpr ht
    have h1_le : 1 - |t| ≤ |1 - t| := by
      have htri := abs_add_le (1 - t) t
      rw [sub_add_cancel, abs_one] at htri; linarith
    have hdiv_le : |t / (1 - t)| ≤ |t| / (1 - |t|) := by
      rw [abs_div]; exact div_le_div_of_nonneg_left (abs_nonneg t) h1_abs h1_le
    calc
      |lam * (t / (1 - t) * u)| = |lam| * (|t / (1 - t)| * |u|) := by simp only [abs_mul]
      _ ≤ |lam| * ((|t| / (1 - |t|)) * |u|) := by gcongr
      _ = |lam * (|t| / (1 - |t|) * u)| := by
        simp only [abs_mul, abs_div, abs_abs, abs_of_pos h1_abs]
      _ < 1 := hlam
  have hf_outer : HasSum
      (fun k : ℕ ↦ (1 / (1 - t) ^ (α + 1)) *
        (degenerateDescFactorial lam (-1) k *
          ((t / (1 - t) * u) ^ k / (k.factorial : ℝ))))
      ((1 / (1 - t) ^ (α + 1)) * Real.degenerateExp lam (-1) (t / (1 - t) * u)) :=
    (Real.hasSum_degenerateExp hlam_actual).mul_left _
  have hf_hasSum : HasSum f
      ((1 / (1 - t) ^ (α + 1)) * Real.degenerateExp lam (-1) (t / (1 - t) * u)) := by
    have hf_s := hf_sum.hasSum
    rwa [(HasSum.prod_fiberwise hf_s hf_row).unique hf_outer] at hf_s
  have hsigma : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd)
      ((1 / (1 - t) ^ (α + 1)) * Real.degenerateExp lam (-1) (t / (1 - t) * u)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hf_hasSum
  have hdiag : ∀ n : ℕ,
      HasSum (fun kl : Finset.antidiagonal n ↦ f kl.1)
        (Ring.kimDegGenLaguerre lam α x n * t ^ n) := fun n ↦ by
    have hsum_eq : ∑ kl : Finset.antidiagonal n, f kl.1 =
        Ring.kimDegGenLaguerre lam α x n * t ^ n := by
      rw [Finset.sum_coe_sort (Finset.antidiagonal n) f,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Ring.kimDegGenLaguerre_def,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ mul_right_cancel₀ (pow_ne_zero k hden) ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [Nat.add_sub_of_le hkn]
    exact hsum_eq ▸ hasSum_fintype (fun kl : Finset.antidiagonal n ↦ f kl.1)
  exact hsigma.sigma hdiag

end Real

/-! ### Section 3: Lah-number expansion of degenerate Laguerre expressions -/

namespace Ring

/-- Expansion
$L_{n - p, -\lambda}^{(p - 1)}(-x) = \frac{p!}{n!} \sum_{k=p}^{n} \binom{k}{p} (1)_{k - p, \lambda}
L(n, k) \left(\frac{x}{1 + \lambda x}\right)^{k - p}$ over any characteristic-zero field $K$ for
$1 + \lambda x \neq 0$ and $p \le n$. -/
theorem kimDegGenLaguerre_sub_neg_eq_sum_lahNumber
    {K : Type*} [Field K] [CharZero K] {lam x : K} (hden : 1 + lam * x ≠ 0)
    {n p : ℕ} (hpn : p ≤ n) :
    Ring.kimDegGenLaguerre (-lam) ((p : K) - 1) (-x) (n - p) =
      (p.factorial : K) / (n.factorial : K) *
        ∑ k ∈ Finset.Icc p n,
          (k.choose p : K) * degenerateDescFactorial lam 1 (k - p) *
            (Nat.lahNumber n k : K) * (x / (1 + lam * x)) ^ (k - p) := by
  rw [Ring.kimDegGenLaguerre_def, sum_Icc_eq_sum_range_add _ hpn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ n - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : ((n - p : ℕ) : K) + ((p : K) - 1) = (n : K) - 1 := by
    rw [Nat.cast_sub hpn]; ring
  have hdiv : (-x) / (1 + (-lam) * (-x)) = -(x / (1 + lam * x)) :=
    (div_eq_iff (by simpa only [neg_mul_neg] using hden)).mpr
      (by rw [neg_mul_neg, neg_mul, div_mul_cancel₀ x hden])
  have hasc : Ring.kimDegAscFactorial (-lam) 1 j = degenerateDescFactorial lam 1 j := by
    rw [Ring.kimDegAscFactorial_eq_degenerateDescFactorial_neg, neg_neg]
  have hpow : (-1 : K) ^ j * (-(x / (1 + lam * x))) ^ j = (x / (1 + lam * x)) ^ j := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  rw [hsub, hdiv, hasc, Nat.add_sub_cancel_left]
  have hcoeff :
      Ring.choose ((n : K) - 1) (n - p - j) * (1 / (j.factorial : K)) =
        (p.factorial : K) / (n.factorial : K) * ((p + j).choose p : K) *
          (Nat.lahNumber n (p + j) : K) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hp0 : p = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hp0 hj0
      simp
    · rcases Nat.eq_zero_or_pos (p + j) with hpj0 | hpj_pos
      · have hp0 : p = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hp0 hj0
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
        have hm : ((m + 1 : ℕ) : K) - 1 = (m : K) := by push_cast; ring
        rw [Nat.sub_zero, Nat.sub_zero, hm, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt m.lt_succ_self, Nat.add_zero, Nat.lahNumber_succ_zero]
        simp
      · have hn1 : ((n : K) - 1) = ((n - 1 : ℕ) : K) := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
        have hsymm : (n - 1).choose (n - p - j) = (n - 1).choose (p + j - 1) := by
          rw [← Nat.choose_symm (by omega : p + j - 1 ≤ n - 1)]
          congr 1; omega
        have hlah : ((p + j).factorial : K) * (Nat.lahNumber n (p + j) : K) =
            (n.factorial : K) * ((n - 1).choose (p + j - 1) : K) := by
          exact_mod_cast Nat.factorial_mul_lahNumber hn_pos hpj_pos
        have hbin : ((p + j).choose p : K) * (p.factorial : K) * (j.factorial : K) =
            ((p + j).factorial : K) := by
          have hb := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p j)
          rw [Nat.add_sub_cancel_left] at hb
          exact_mod_cast hb
        have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hj_ne : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hpj_ne : ((p + j).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (p + j).factorial_ne_zero
        rw [hn1, Ring.choose_natCast, hsymm]
        field_simp [hn_ne, hj_ne]
        refine mul_right_cancel₀ hpj_ne ?_
        calc
          ((n - 1).choose (p + j - 1) : K) * (n.factorial : K) * ((p + j).factorial : K)
              = ((p + j).factorial : K) * ((n.factorial : K) *
                  ((n - 1).choose (p + j - 1) : K)) := by ring
          _ = ((p + j).factorial : K) *
                (((p + j).factorial : K) * (Nat.lahNumber n (p + j) : K)) := by rw [← hlah]
          _ = (((p + j).choose p : K) * (p.factorial : K) * (j.factorial : K)) *
                ((p + j).factorial : K) * (Nat.lahNumber n (p + j) : K) := by
              rw [← hbin]; ring
          _ = (j.factorial : K) * (p.factorial : K) * ((p + j).choose p : K) *
                (Nat.lahNumber n (p + j) : K) * ((p + j).factorial : K) := by ring
  calc
    Ring.choose ((n : K) - 1) (n - p - j) * (-1 : K) ^ j * degenerateDescFactorial lam 1 j *
        (1 / (j.factorial : K)) * (-(x / (1 + lam * x))) ^ j
        = (Ring.choose ((n : K) - 1) (n - p - j) * (1 / (j.factorial : K))) *
            degenerateDescFactorial lam 1 j *
            ((-1 : K) ^ j * (-(x / (1 + lam * x))) ^ j) := by ring
    _ = (p.factorial : K) / (n.factorial : K) *
          (((p + j).choose p : K) * degenerateDescFactorial lam 1 j *
            (Nat.lahNumber n (p + j) : K) * (x / (1 + lam * x)) ^ j) := by
        rw [hcoeff, hpow]; ring

end Ring

/-! ### Section 4: Pochhammer and Lah identities with unsigned degenerate Stirling numbers -/

namespace Ring

/-- Concrete counterexample on $\mathbb{R}$ ($\lambda = 1, n = 2, x = 2$) showing that
$\langle 2 \rangle_2 = 6$ differs from the unnegated degenerate falling-factorial sum
$\sum_{k=0}^{2} {2 \brack k}_1 (2)_{k, 1} = 2$. -/
theorem eval_ascPochhammer_ne_sum_kimDegUnsignedStirlingFirst_mul :
    (ascPochhammer ℝ 2).eval (2 : ℝ) ≠
      ∑ k ∈ Finset.range 3,
        Ring.kimDegUnsignedStirlingFirst (1 : ℝ) 2 k *
          degenerateDescFactorial (1 : ℝ) (2 : ℝ) k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Ring.kimDegUnsignedStirlingFirst_one_left, degenerateDescFactorial_one_left,
    ascPochhammer_succ_right, ascPochhammer_zero, descPochhammer_succ_right, descPochhammer_zero,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_natCast]
  norm_num

/-- Concrete counterexample on $\mathbb{R}$ ($\lambda = 1, n = 2, l = 1$) showing that
$L(2, 1) = 2$ differs from the unnegated degenerate Stirling sum
$\sum_{k=1}^{2} {2 \brack k}_1 S_{2, 1}(k, 1) = 0$. -/
theorem lahNumber_ne_sum_kimDegUnsignedStirlingFirst_mul :
    (Nat.lahNumber 2 1 : ℝ) ≠
      ∑ k ∈ Finset.Icc 1 2,
        Ring.kimDegUnsignedStirlingFirst (1 : ℝ) 2 k *
          Ring.kimDegStirlingSecond (1 : ℝ) k 1 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, show (2 : ℕ) = 1 + 1 from rfl, Nat.lahNumber_succ_one]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Ring.kimDegUnsignedStirlingFirst_one_left, Ring.kimDegStirlingSecond_one_left, Nat.factorial]
  norm_num

end Ring

namespace Polynomial

/-- Expansion $\langle X \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda (X)_{k, -\lambda}$ of the
rising Pochhammer polynomial in the negated-parameter degenerate falling Pochhammer basis over any
commutative ring $R$. -/
theorem ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg (R : Type*) [CommRing R]
    (lam : R) (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.kimDegUnsignedStirlingFirst lam n k) * degenerateDescPochhammer R (-lam) k := by
  rw [Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst R lam n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.kimDegAscPochhammer_eq_degenerateDescPochhammer_neg]

/-- Dual expansion $\langle X \rangle_n = \sum_{k=0}^{n} {n \brack k}_{-\lambda} (X)_{k, \lambda}$
of the rising Pochhammer polynomial in the degenerate falling Pochhammer basis over any commutative
ring $R$. -/
theorem ascPochhammer_eq_sum_neg_kimDegUnsignedStirlingFirst_mul (R : Type*) [CommRing R]
    (lam : R) (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.kimDegUnsignedStirlingFirst (-lam) n k) * degenerateDescPochhammer R lam k := by
  simpa only [neg_neg] using ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg R (-lam) n

end Polynomial

namespace Ring

/-- Degenerate Stirling factorization
$L(n, l) = \sum_{k=l}^{n} {n \brack k}_\lambda S_{2, -\lambda}(k, l)$ of the Lah numbers over any
commutative ring $R$ for $l \le n$. -/
theorem lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg
    {R : Type*} [CommRing R] (lam : R) {n l : ℕ} (hln : l ≤ n) :
    (Nat.lahNumber n l : R) =
      ∑ k ∈ Finset.Icc l n,
        Ring.kimDegUnsignedStirlingFirst lam n k * Ring.kimDegStirlingSecond (-lam) k l := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [← sum_Icc_eq_sum_range_of_lt_zero _ n l fun hkl ↦ by
      rw [Ring.kimDegStirlingSecond_eq_zero_of_lt (-lam) hkl, mul_zero]]
    have hexp :
        ∑ r ∈ Finset.range (n + 1), C (Nat.lahNumber n r : R) * descPochhammer R r =
          ∑ r ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              Ring.kimDegUnsignedStirlingFirst lam n k *
                Ring.kimDegStirlingSecond (-lam) k r) * descPochhammer R r := by
      calc
        ∑ r ∈ Finset.range (n + 1), C (Nat.lahNumber n r : R) * descPochhammer R r
            = ascPochhammer R n := by
              simpa only [smul_eq_C_mul] using
                (ascPochhammer_eq_sum_lahNumber_descPochhammer R n).symm
        _ = ∑ k ∈ Finset.range (n + 1),
              C (Ring.kimDegUnsignedStirlingFirst lam n k) *
                degenerateDescPochhammer R (-lam) k :=
              Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg R lam n
        _ = ∑ k ∈ Finset.range (n + 1),
              C (Ring.kimDegUnsignedStirlingFirst lam n k) *
                ∑ r ∈ Finset.range (n + 1),
                  C (Ring.kimDegStirlingSecond (-lam) k r) * descPochhammer R r := by
              refine Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) ?_
              rw [Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R (-lam) k]
              refine Finset.sum_subset
                (Finset.range_mono (by have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_
              have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
              simp [Ring.kimDegStirlingSecond_eq_zero_of_lt (-lam) hkr]
        _ = ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1),
                Ring.kimDegUnsignedStirlingFirst lam n k *
                  Ring.kimDegStirlingSecond (-lam) k r) * descPochhammer R r := by
              simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
              exact Finset.sum_comm
    exact Polynomial.eq_of_sum_C_mul_monic_eq monic_descPochhammer_ring
      natDegree_descPochhammer_ring (n + 1) hexp (Nat.lt_succ_of_le hln)

/-- Dual degenerate Stirling factorization
$L(n, l) = \sum_{k=l}^{n} {n \brack k}_{-\lambda} S_{2, \lambda}(k, l)$ of the Lah numbers over any
commutative ring $R$ for $l \le n$. -/
theorem lahNumber_eq_sum_neg_kimDegUnsignedStirlingFirst_mul
    {R : Type*} [CommRing R] (lam : R) {n l : ℕ} (hln : l ≤ n) :
    (Nat.lahNumber n l : R) =
      ∑ k ∈ Finset.Icc l n,
        Ring.kimDegUnsignedStirlingFirst (-lam) n k * Ring.kimDegStirlingSecond lam k l := by
  simpa only [neg_neg] using lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg (-lam) hln

/-! ### Section 5: Negated-parameter identities for degenerate Stirling numbers -/

/-- Concrete counterexample on $\mathbb{R}$ ($\lambda = 1, n = 2, p = 1$) showing that
$(-1)^2 S_{2, -1}(2, 1) = 2$ differs from
$\sum_{k=1}^{2} L(2, k) (-1)^k S_{2, 1}(2, k) = 1$. -/
theorem neg_one_pow_mul_kimDegStirlingSecond_neg_ne_sum_lahNumber :
    (-1 : ℝ) ^ (2 : ℕ) * Ring.kimDegStirlingSecond (-(1 : ℝ)) 2 1 ≠
      ∑ k ∈ Finset.Icc 1 2,
        (Nat.lahNumber 2 k : ℝ) * (-1 : ℝ) ^ k * Ring.kimDegStirlingSecond (1 : ℝ) 2 k := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hs21 : Ring.kimDegStirlingSecond (-(1 : ℝ)) 2 1 = 2 := by
    change Ring.kimDegStirlingSecond (-(1 : ℝ)) (1 + 1) (0 + 1) = 2
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_succ_zero,
      Ring.kimDegStirlingSecond_self]
    norm_num
  rw [hIcc, hs21]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Ring.kimDegStirlingSecond_one_left, Nat.lahNumber_self]
  norm_num

/-- Lah reflection identity
$(-1)^n S_{2, -\lambda}(n, p) = \sum_{k=p}^{n} L(k, p) (-1)^k S_{2, \lambda}(n, k)$ for degenerate
Stirling numbers of the second kind over any commutative ring $R$ for $p \le n$. -/
theorem neg_one_pow_mul_kimDegStirlingSecond_neg
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    (-1 : R) ^ n * Ring.kimDegStirlingSecond (-lam) n p =
      ∑ k ∈ Finset.Icc p n,
        (Nat.lahNumber k p : R) * (-1 : R) ^ k * Ring.kimDegStirlingSecond lam n k := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [← sum_Icc_eq_sum_range_of_lt_zero _ n p fun hkp ↦ by
      rw [Nat.lahNumber_eq_zero_of_lt hkp, Nat.cast_zero, zero_mul, zero_mul]]
    have hexp :
        ∑ r ∈ Finset.range (n + 1),
            C ((-1 : R) ^ n * Ring.kimDegStirlingSecond (-lam) n r) * descPochhammer R r =
          ∑ r ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              (Nat.lahNumber k r : R) * (-1 : R) ^ k * Ring.kimDegStirlingSecond lam n k) *
              descPochhammer R r := by
      calc
        ∑ r ∈ Finset.range (n + 1),
            C ((-1 : R) ^ n * Ring.kimDegStirlingSecond (-lam) n r) * descPochhammer R r
            = (-1 : R) ^ n • degenerateDescPochhammer R (-lam) n := by
              rw [Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R (-lam) n,
                Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [smul_eq_C_mul, map_mul, mul_assoc]
        _ = (degenerateDescPochhammer R lam n).comp (-X) := by
              rw [Polynomial.degenerateDescPochhammer_comp_neg_X,
                Polynomial.kimDegAscPochhammer_eq_degenerateDescPochhammer_neg]
        _ = ∑ k ∈ Finset.range (n + 1),
              C (Ring.kimDegStirlingSecond lam n k * (-1 : R) ^ k) * ascPochhammer R k := by
              rw [Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R lam n,
                Polynomial.sum_comp]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_comp, C_comp, descPochhammer_comp_neg_X_ring, smul_eq_C_mul, ← mul_assoc,
                ← map_mul]
        _ = ∑ k ∈ Finset.range (n + 1),
              C (Ring.kimDegStirlingSecond lam n k * (-1 : R) ^ k) *
                ∑ r ∈ Finset.range (n + 1), C (Nat.lahNumber k r : R) * descPochhammer R r := by
              refine Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) ?_
              rw [ascPochhammer_eq_sum_lahNumber_descPochhammer R k]
              simp_rw [smul_eq_C_mul]
              refine Finset.sum_subset
                (Finset.range_mono (by have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_
              have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
              simp [Nat.lahNumber_eq_zero_of_lt hkr]
        _ = ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1),
                (Nat.lahNumber k r : R) * (-1 : R) ^ k * Ring.kimDegStirlingSecond lam n k) *
                descPochhammer R r := by
              simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact Polynomial.eq_of_sum_C_mul_monic_eq monic_descPochhammer_ring
      natDegree_descPochhammer_ring (n + 1) hexp (Nat.lt_succ_of_le hpn)

section DegExpEGFHelpers

private lemma degExp_natCast_eq_pow {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) :
    ∀ m : ℕ, PowerSeries.degExp lam (m : A) = (PowerSeries.degExp lam 1) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_add, Nat.cast_one, PowerSeries.degExp_add, degExp_natCast_eq_pow lam m, pow_succ]

private lemma coeff_degExp_sub_one_pow {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A)
    (p n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ p) =
      (p.factorial : ℚ) • (n.factorial : ℚ)⁻¹ • Ring.kimDegStirlingSecond lam n p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    have hpow : (PowerSeries.degExp lam 1) ^ p =
        ∑ j ∈ Finset.range (p + 1),
          (p.choose j : A) • (PowerSeries.degExp lam 1 - 1) ^ j := by
      have h1 : PowerSeries.degExp lam 1 = (PowerSeries.degExp lam 1 - 1) + 1 := by ring
      conv_lhs => rw [h1]
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [one_pow, mul_one, mul_comm, ← map_natCast (PowerSeries.C (R := A)),
          ← PowerSeries.smul_eq_C_mul]
    have hlhs := congrArg (PowerSeries.coeff n) (degExp_natCast_eq_pow lam p)
    rw [hpow, map_sum, PowerSeries.coeff_degExp,
      Ring.degenerateDescFactorial_eq_sum_kimDegStirlingSecond lam (p : A) n,
      Finset.smul_sum] at hlhs
    have htrim :
        ∑ j ∈ Finset.range (n + 1),
            (n.factorial : ℚ)⁻¹ •
              (Ring.kimDegStirlingSecond lam n j * (descPochhammer A j).eval (p : A)) =
          ∑ j ∈ Finset.range (p + 1),
            (p.choose j : A) *
              ((j.factorial : ℚ) • (n.factorial : ℚ)⁻¹ • Ring.kimDegStirlingSecond lam n j) := by
      have hterm : ∀ j : ℕ,
          (n.factorial : ℚ)⁻¹ •
              (Ring.kimDegStirlingSecond lam n j * (descPochhammer A j).eval (p : A)) =
            (p.choose j : A) *
              ((j.factorial : ℚ) • (n.factorial : ℚ)⁻¹ • Ring.kimDegStirlingSecond lam n j) := by
        intro j
        rw [eval_descPochhammer_natCast, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          map_natCast]
        ring
      simp_rw [hterm]
      rcases le_total n p with hnp | hpn
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjn ↦ ?_
        have hnj : n < j := by simp only [Finset.mem_range, not_lt] at hjn; omega
        simp [Ring.kimDegStirlingSecond_eq_zero_of_lt lam hnj]
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjp ↦ ?_
        have hpj : p < j := by simp only [Finset.mem_range, not_lt] at hjp; omega
        simp [Nat.choose_eq_zero_of_lt hpj]
    rw [htrim, Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, PowerSeries.coeff_smul, one_smul] at hlhs
    have hlow :
        ∑ x ∈ Finset.range p,
            PowerSeries.coeff n ((p.choose x : A) • (PowerSeries.degExp lam 1 - 1) ^ x) =
          ∑ x ∈ Finset.range p,
            (p.choose x : A) *
              ((x.factorial : ℚ) • (n.factorial : ℚ)⁻¹ • Ring.kimDegStirlingSecond lam n x) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul, ih j (Finset.mem_range.mp hj)]
    rw [hlow] at hlhs
    exact (add_left_cancel hlhs).symm

private lemma rescale_neg_one_degExp {A : Type*} [CommRing A] [Algebra ℚ A] (lam x : A) :
    PowerSeries.rescale (-1 : A) (PowerSeries.degExp (-lam) x) =
      PowerSeries.degExp lam (-x) := by
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
    Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
    mul_comm ((-1 : A) ^ k), mul_assoc, pow_mul_degenerateDescFactorial]
  simp

private lemma kimDegStirlingSecond_neg_ratPoly (p m : ℕ) :
    Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p =
      (-1 : ℚ[X]) ^ p * ∑ j ∈ Finset.range (m + 1),
        Ring.kimDegStirlingSecond (X : ℚ[X]) (p + j) p * (-1 : ℚ[X]) ^ (p + j) *
          degenerateDescFactorial (-X : ℚ[X]) (p : ℚ[X]) (m - j) *
          ((p + m).choose (p + j) : ℚ[X]) := by
  have hps :
      PowerSeries.rescale (-1 : ℚ[X]) ((PowerSeries.degExp (-X : ℚ[X]) 1 - 1) ^ p) =
        (-1 : ℚ[X]⟦X⟧) ^ p *
          ((PowerSeries.degExp (X : ℚ[X]) 1 - 1) ^ p *
            PowerSeries.rescale (-1 : ℚ[X]) (PowerSeries.degExp (-X : ℚ[X]) (p : ℚ[X]))) := by
    rw [map_pow, map_sub, map_one, rescale_neg_one_degExp, rescale_neg_one_degExp]
    have hinv : PowerSeries.degExp (X : ℚ[X]) (-1) - 1 =
        (-1 : ℚ[X]⟦X⟧) * ((PowerSeries.degExp (X : ℚ[X]) 1 - 1) *
          PowerSeries.degExp (X : ℚ[X]) (-1)) := by
      have hm := PowerSeries.degExp_mul_neg (X : ℚ[X]) 1
      linear_combination hm
    have hpow_neg : (PowerSeries.degExp (X : ℚ[X]) (-1)) ^ p =
        PowerSeries.degExp (X : ℚ[X]) (-(p : ℚ[X])) := by
      induction p with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, ← PowerSeries.degExp_add]
        push_cast; ring_nf
    rw [hinv, mul_pow, mul_pow, hpow_neg]
  have hc := congrArg (PowerSeries.coeff (p + m)) hps
  have hc_neg1 : (-1 : ℚ[X]⟦X⟧) ^ p = PowerSeries.C ((-1 : ℚ[X]) ^ p) := by simp
  rw [hc_neg1, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    coeff_degExp_sub_one_pow (-X : ℚ[X]) p (p + m), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hdrop :
      ∑ k ∈ Finset.range (p + m + 1),
          PowerSeries.coeff k ((PowerSeries.degExp (X : ℚ[X]) 1 - 1) ^ p) *
            PowerSeries.coeff (p + m - k)
              (PowerSeries.rescale (-1 : ℚ[X]) (PowerSeries.degExp (-X : ℚ[X]) (p : ℚ[X]))) =
        ∑ j ∈ Finset.range (m + 1),
          PowerSeries.coeff (p + j) ((PowerSeries.degExp (X : ℚ[X]) 1 - 1) ^ p) *
            PowerSeries.coeff (m - j)
              (PowerSeries.rescale (-1 : ℚ[X]) (PowerSeries.degExp (-X : ℚ[X]) (p : ℚ[X]))) := by
    rw [sum_Icc_eq_sum_range_of_lt_zero _ (p + m) p fun hkp ↦ by
      rw [coeff_degExp_sub_one_pow, Ring.kimDegStirlingSecond_eq_zero_of_lt _ hkp, smul_zero,
        smul_zero, zero_mul]]
    rw [sum_Icc_eq_sum_range_add _ (Nat.le_add_right p m),
      show p + m - p + 1 = m + 1 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show p + m - (p + j) = m - j by omega]
  rw [hdrop] at hc
  have hp_ne : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hpm_ne : ((p + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p + m).factorial_ne_zero
  have hscale := congrArg (fun q : ℚ[X] ↦
    (-1 : ℚ[X]) ^ (p + m) * (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) • q) hc
  have hlhs_s :
      (-1 : ℚ[X]) ^ (p + m) *
          (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) •
            ((-1 : ℚ[X]) ^ (p + m) *
              ((p.factorial : ℚ) • ((p + m).factorial : ℚ)⁻¹ •
                Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p)) =
        Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p := by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have hq1 : ((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹ *
        ((p.factorial : ℚ) * ((p + m).factorial : ℚ)⁻¹) = 1 := by
      field_simp [hp_ne, hpm_ne]
    have h1 : (-1 : ℚ[X]) ^ (p + m) * (-1 : ℚ[X]) ^ (p + m) = 1 := by
      rw [← mul_pow]; simp
    calc
      (-1 : ℚ[X]) ^ (p + m) *
          (algebraMap ℚ ℚ[X] (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
            ((-1 : ℚ[X]) ^ (p + m) *
              (algebraMap ℚ ℚ[X] (p.factorial : ℚ) *
                (algebraMap ℚ ℚ[X] ((p + m).factorial : ℚ)⁻¹ *
                  Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p))))
          = ((-1 : ℚ[X]) ^ (p + m) * (-1 : ℚ[X]) ^ (p + m)) *
              (algebraMap ℚ ℚ[X] (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
                (algebraMap ℚ ℚ[X] (p.factorial : ℚ) *
                  algebraMap ℚ ℚ[X] ((p + m).factorial : ℚ)⁻¹)) *
              Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p := by ring
      _ = Ring.kimDegStirlingSecond (-X : ℚ[X]) (p + m) p := by
          rw [h1, ← map_mul, ← map_mul, hq1, map_one, one_mul, one_mul]
  rw [hlhs_s, ← mul_smul_comm, mul_left_comm ((-1 : ℚ[X]) ^ (p + m)),
    Finset.smul_sum, Finset.mul_sum] at hscale
  rw [hscale]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_degExp_sub_one_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hbin : (((p + m).choose (p + j) : ℚ) * ((p + j).factorial : ℚ) *
      ((m - j).factorial : ℚ)) = ((p + m).factorial : ℚ) := by
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : p + j ≤ p + m)
    rw [show p + m - (p + j) = m - j by omega] at hb
    exact_mod_cast hb
  have hpj_ne : ((p + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p + j).factorial_ne_zero
  have hmj_ne : ((m - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hq2 : (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
      ((p.factorial : ℚ) * ((p + j).factorial : ℚ)⁻¹ * ((m - j).factorial : ℚ)⁻¹) =
      ((p + m).choose (p + j) : ℚ) := by
    rw [← hbin]
    field_simp [hp_ne, hpj_ne, hmj_ne]
  have hsign : (-1 : ℚ[X]) ^ (p + m) * (-1 : ℚ[X]) ^ (m - j) = (-1 : ℚ[X]) ^ (p + j) := by
    have hm_split : p + m = (p + j) + (m - j) := by omega
    rw [hm_split, pow_add, mul_assoc, ← mul_pow]
    simp
  calc
    (-1 : ℚ[X]) ^ (p + m) *
        (algebraMap ℚ ℚ[X] (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
          (algebraMap ℚ ℚ[X] (p.factorial : ℚ) *
            (algebraMap ℚ ℚ[X] ((p + j).factorial : ℚ)⁻¹ *
              Ring.kimDegStirlingSecond (X : ℚ[X]) (p + j) p) *
            ((-1 : ℚ[X]) ^ (m - j) *
              (algebraMap ℚ ℚ[X] ((m - j).factorial : ℚ)⁻¹ *
                degenerateDescFactorial (-X : ℚ[X]) (p : ℚ[X]) (m - j)))))
        = Ring.kimDegStirlingSecond (X : ℚ[X]) (p + j) p *
            ((-1 : ℚ[X]) ^ (p + m) * (-1 : ℚ[X]) ^ (m - j)) *
            degenerateDescFactorial (-X : ℚ[X]) (p : ℚ[X]) (m - j) *
            (algebraMap ℚ ℚ[X] (((p + m).factorial : ℚ) * (p.factorial : ℚ)⁻¹) *
              (algebraMap ℚ ℚ[X] (p.factorial : ℚ) *
                algebraMap ℚ ℚ[X] ((p + j).factorial : ℚ)⁻¹ *
                algebraMap ℚ ℚ[X] ((m - j).factorial : ℚ)⁻¹)) := by ring
    _ = Ring.kimDegStirlingSecond (X : ℚ[X]) (p + j) p * (-1 : ℚ[X]) ^ (p + j) *
          degenerateDescFactorial (-X : ℚ[X]) (p : ℚ[X]) (m - j) *
          ((p + m).choose (p + j) : ℚ[X]) := by
        rw [hsign, ← map_mul, ← map_mul, ← map_mul, hq2, map_natCast]

end DegExpEGFHelpers

/-- Binomial-falling-factorial reflection identity
$S_{2, -\lambda}(n, p) = (-1)^p \sum_{k=p}^{n} S_{2, \lambda}(k, p) (-1)^k (p)_{n - k, -\lambda}
\binom{n}{k}$ for degenerate Stirling numbers of the second kind over any commutative ring $R$ for
$p \le n$. -/
theorem kimDegStirlingSecond_neg_eq_sum
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    Ring.kimDegStirlingSecond (-lam) n p =
      (-1 : R) ^ p * ∑ k ∈ Finset.Icc p n,
        Ring.kimDegStirlingSecond lam k p * (-1 : R) ^ k *
          degenerateDescFactorial (-lam) (p : R) (n - k) * (n.choose k : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpn
  rw [sum_Icc_eq_sum_range_add _ (Nat.le_add_right p m),
    show p + m - p + 1 = m + 1 by omega]
  have hint :
      Ring.kimDegStirlingSecond (-X : ℤ[X]) (p + m) p =
        (-1 : ℤ[X]) ^ p * ∑ j ∈ Finset.range (m + 1),
          Ring.kimDegStirlingSecond (X : ℤ[X]) (p + j) p * (-1 : ℤ[X]) ^ (p + j) *
            degenerateDescFactorial (-X : ℤ[X]) (p : ℤ[X]) (m - j) *
            ((p + m).choose (p + j) : ℤ[X]) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hmap := RingHom.map_kimDegStirlingSecond (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (-X : ℤ[X]) (p + m) p
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_neg, Polynomial.map_X] at hmap
    rw [hmap, kimDegStirlingSecond_neg_ratPoly p m, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_one, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap_k := RingHom.map_kimDegStirlingSecond (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (X : ℤ[X]) (p + j) p
    have hmap_d := RingHom.map_degenerateDescFactorial (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (-X : ℤ[X]) (p : ℤ[X]) (m - j)
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_neg, Polynomial.map_X,
      Polynomial.map_natCast] at hmap_k hmap_d
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_natCast, hmap_k, hmap_d]
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) lam
  have hev := congrArg ev hint
  have hlhs := RingHom.map_kimDegStirlingSecond ev (-X : ℤ[X]) (p + m) p
  have hx_ev : ev X = lam := by simp [ev]
  have hnx_ev : ev (-X) = -lam := by simp [ev]
  rw [hnx_ev] at hlhs
  rw [hlhs, map_mul, map_pow, map_neg, map_one, map_sum] at hev
  rw [hev]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmk := RingHom.map_kimDegStirlingSecond ev (X : ℤ[X]) (p + j) p
  have hmd := RingHom.map_degenerateDescFactorial ev (-X : ℤ[X]) (p : ℤ[X]) (m - j)
  have hp_ev : ev (p : ℤ[X]) = (p : R) := by simp [ev]
  rw [hx_ev] at hmk
  rw [hnx_ev, hp_ev] at hmd
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hmk, hmd,
    show p + m - (p + j) = m - j by omega]

/-- Convolution identity
$\sum_{k=p}^{n} L(k, p) (-1)^k S_{2, \lambda}(n, k) =
(-1)^p \sum_{k=p}^{n} S_{2, \lambda}(k, p) (-1)^{n - k} (p)_{n - k, -\lambda} \binom{n}{k}$ over
any commutative ring $R$ for $p \le n$. -/
theorem sum_lahNumber_mul_neg_one_pow_mul_kimDegStirlingSecond
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    ∑ k ∈ Finset.Icc p n,
      (Nat.lahNumber k p : R) * (-1 : R) ^ k * Ring.kimDegStirlingSecond lam n k =
    (-1 : R) ^ p * ∑ k ∈ Finset.Icc p n,
      Ring.kimDegStirlingSecond lam k p * (-1 : R) ^ (n - k) *
        degenerateDescFactorial (-lam) (p : R) (n - k) * (n.choose k : R) := by
  rw [← neg_one_pow_mul_kimDegStirlingSecond_neg lam hpn,
    kimDegStirlingSecond_neg_eq_sum lam hpn, ← mul_assoc, mul_comm ((-1 : R) ^ n), mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hsign : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    have hn_eq : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
    conv_lhs => rw [hn_eq, pow_add]
    rw [mul_assoc, ← mul_pow]
    simp
  linear_combination Ring.kimDegStirlingSecond lam k p *
    degenerateDescFactorial (-lam) (p : R) (n - k) * (n.choose k : R) * hsign

/-- Negated-parameter unsigned degenerate Stirling expansion
${n \brack p}_{-\lambda} = \sum_{k=p}^{n} S_{1, \lambda}(k, p) L(n, k)$ over any commutative ring
$R$ for $p \le n$. -/
theorem kimDegUnsignedStirlingFirst_neg_eq_sum_mul_lahNumber
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    Ring.kimDegUnsignedStirlingFirst (-lam) n p =
      ∑ k ∈ Finset.Icc p n,
        Ring.kimDegStirlingFirst lam k p * (Nat.lahNumber n k : R) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [← sum_Icc_eq_sum_range_of_lt_zero _ n p fun hkp ↦ by
      rw [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hkp, zero_mul]]
    have hexp :
        ∑ r ∈ Finset.range (n + 1),
            C (Ring.kimDegUnsignedStirlingFirst (-lam) n r) * degenerateDescPochhammer R lam r =
          ∑ r ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              Ring.kimDegStirlingFirst lam k r * (Nat.lahNumber n k : R)) *
              degenerateDescPochhammer R lam r := by
      calc
        ∑ r ∈ Finset.range (n + 1),
            C (Ring.kimDegUnsignedStirlingFirst (-lam) n r) * degenerateDescPochhammer R lam r
            = ascPochhammer R n :=
              (Polynomial.ascPochhammer_eq_sum_neg_kimDegUnsignedStirlingFirst_mul R lam n).symm
        _ = ∑ k ∈ Finset.range (n + 1), C (Nat.lahNumber n k : R) * descPochhammer R k := by
              simpa only [smul_eq_C_mul] using ascPochhammer_eq_sum_lahNumber_descPochhammer R n
        _ = ∑ k ∈ Finset.range (n + 1),
              C (Nat.lahNumber n k : R) *
                ∑ r ∈ Finset.range (n + 1),
                  C (Ring.kimDegStirlingFirst lam k r) * degenerateDescPochhammer R lam r := by
              refine Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) ?_
              rw [Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam k]
              refine Finset.sum_subset
                (Finset.range_mono (by have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_
              have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
              simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hkr]
        _ = ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1),
                Ring.kimDegStirlingFirst lam k r * (Nat.lahNumber n k : R)) *
                degenerateDescPochhammer R lam r := by
              simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact Polynomial.eq_of_sum_C_mul_monic_eq (monic_degenerateDescPochhammer lam)
      (natDegree_degenerateDescPochhammer lam) (n + 1) hexp (Nat.lt_succ_of_le hpn)

end Ring

/-! ### Section 6: Intended-domain joint non-vacuity witness -/

namespace Real

/-- Joint real domain inhabitation and separation witness at
$(\lambda, x, \alpha, t, n, p, r) = (1/2, 1, 1/3, 1/8, 3, 2, 2)$: simultaneously verifies all
analytic and combinatorial domain guards together with exact nonzero rational evaluations separating
the degenerate ($\lambda = 1/2$) and classical ($\lambda = 0$) specializations across
`kimDegStirlingFirst`, `kimDegStirlingSecond`, `kimDegUnsignedStirlingFirst`,
`kimDegRStirlingSecond`, `kimDegBellPoly`, and `kimDegGenLaguerre`. -/
theorem exists_kimDegStirling_joint_domain_witness :
    let lam : ℝ := 1 / 2
    let x : ℝ := 1
    let α : ℝ := 1 / 3
    let t : ℝ := 1 / 8
    let n : ℕ := 3
    let p : ℕ := 2
    let r : ℕ := 2
    lam ≠ 0 ∧ 0 < x ∧ 0 < 1 + lam * x ∧ 1 + lam * x ≠ 0 ∧ |t| < 1 ∧ |lam * t| < 1 ∧
      |lam * (t / (1 - t) * (x / (1 + lam * x)))| < 1 ∧
      |lam * (|t| / (1 - |t|) * (x / (1 + lam * x)))| < 1 ∧
      1 ≤ p ∧ p ≤ n ∧
      Ring.kimDegStirlingFirst lam n p = -3 / 2 ∧
      Ring.kimDegStirlingFirst (0 : ℝ) n p = -3 ∧
      Ring.kimDegStirlingSecond lam n p = 3 / 2 ∧
      Ring.kimDegStirlingSecond (0 : ℝ) n p = 3 ∧
      Ring.kimDegUnsignedStirlingFirst lam n p = 3 / 2 ∧
      Ring.kimDegUnsignedStirlingFirst (0 : ℝ) n p = 3 ∧
      Ring.kimDegRStirlingSecond lam r (n + r) (p + r) = 15 / 2 ∧
      Ring.kimDegRStirlingSecond (0 : ℝ) r (n + r) (p + r) = 9 ∧
      Ring.kimDegBellPoly lam x n = 5 / 2 ∧
      Ring.kimDegBellPoly (0 : ℝ) x n = 5 ∧
      Ring.kimDegGenLaguerre lam α x n = 8 / 81 ∧
      Ring.kimDegGenLaguerre (0 : ℝ) α x n = -107 / 162 := by
  dsimp only
  have hs1 : ∀ c : ℝ, Ring.kimDegStirlingFirst c 3 2 = 3 * c - 3 := fun c ↦ by
    change Ring.kimDegStirlingFirst c (2 + 1) (1 + 1) = 3 * c - 3
    rw [Ring.kimDegStirlingFirst_succ_succ, Ring.kimDegStirlingFirst_self]
    change Ring.kimDegStirlingFirst c (1 + 1) (0 + 1) +
      (((1 + 1 : ℕ) : ℝ) * c - (2 : ℕ)) * 1 = 3 * c - 3
    rw [Ring.kimDegStirlingFirst_succ_succ, Ring.kimDegStirlingFirst_succ_zero,
      Ring.kimDegStirlingFirst_self]; push_cast; ring
  have hs2 : ∀ c : ℝ, Ring.kimDegStirlingSecond c 3 2 = 3 - 3 * c := fun c ↦ by
    change Ring.kimDegStirlingSecond c (2 + 1) (1 + 1) = 3 - 3 * c
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_self]
    change Ring.kimDegStirlingSecond c (1 + 1) (0 + 1) +
      (((1 + 1 : ℕ) : ℝ) - (2 : ℕ) * c) * 1 = 3 - 3 * c
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_succ_zero,
      Ring.kimDegStirlingSecond_self]; push_cast; ring
  have hs2_1 : ∀ c : ℝ, Ring.kimDegStirlingSecond c 3 1 = (1 - 2 * c) * (1 - c) := fun c ↦ by
    change Ring.kimDegStirlingSecond c (2 + 1) (0 + 1) = (1 - 2 * c) * (1 - c)
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_succ_zero]
    change 0 + (((0 + 1 : ℕ) : ℝ) - (2 : ℕ) * c) *
      Ring.kimDegStirlingSecond c (1 + 1) (0 + 1) = (1 - 2 * c) * (1 - c)
    rw [Ring.kimDegStirlingSecond_succ_succ, Ring.kimDegStirlingSecond_succ_zero,
      Ring.kimDegStirlingSecond_self]; push_cast; ring
  have hu1 : ∀ c : ℝ, Ring.kimDegUnsignedStirlingFirst c 3 2 = 3 - 3 * c := fun c ↦ by
    rw [Ring.kimDegUnsignedStirlingFirst_eq_neg_one_pow_mul, hs1]; norm_num
  have hrs2 : ∀ c : ℝ, Ring.kimDegRStirlingSecond c 2 (3 + 2) (2 + 2) = 9 - 3 * c := fun c ↦ by
    change Ring.kimDegRStirlingSecond c 2 (2 + 1 + 2) (1 + 1 + 2) = 9 - 3 * c
    rw [Ring.kimDegRStirlingSecond_succ_add_succ_add, Ring.kimDegRStirlingSecond_self_add]
    change Ring.kimDegRStirlingSecond c 2 (1 + 1 + 2) (0 + 1 + 2) +
      (((1 + 1 + 2 : ℕ) : ℝ) - (2 : ℕ) * c) * 1 = 9 - 3 * c
    rw [Ring.kimDegRStirlingSecond_succ_add_succ_add, Ring.kimDegRStirlingSecond_self_add,
      Ring.kimDegRStirlingSecond_add_zero, degenerateDescFactorial_one]; push_cast; ring
  have hbell : ∀ c : ℝ, Ring.kimDegBellPoly c 1 3 =
      (1 - 2 * c) * (1 - c) + (3 - 3 * c) + 1 := fun c ↦ by
    rw [Ring.kimDegBellPoly_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add]
    rw [Ring.kimDegStirlingSecond_succ_zero, hs2_1 c, hs2 c, Ring.kimDegStirlingSecond_self]; ring
  have hchoose3 : ∀ r : ℝ, Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := fun r ↦ by
    have h := factorial_mul_choose_eq_eval_descPochhammer r 3
    simp only [Nat.factorial, descPochhammer_succ_right, descPochhammer_zero,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast] at h; push_cast at h; linarith
  have hchoose2 : ∀ r : ℝ, Ring.choose r 2 = r * (r - 1) / 2 := fun r ↦ by
    have h := factorial_mul_choose_eq_eval_descPochhammer r 2
    simp only [Nat.factorial, descPochhammer_succ_right, descPochhammer_zero,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_natCast] at h; push_cast at h; linarith
  have hlag : ∀ c : ℝ,
      Ring.kimDegGenLaguerre c (1 / 3) 1 3 =
        Ring.choose ((3 : ℝ) + 1 / 3) 3 -
          Ring.choose ((3 : ℝ) + 1 / 3) 2 * (1 / (1 + c * 1)) +
          Ring.choose ((3 : ℝ) + 1 / 3) 1 * (1 + c) * (1 / 2) * (1 / (1 + c * 1)) ^ 2 -
          (1 + c) * (1 + 2 * c) * (1 / 6) * (1 / (1 + c * 1)) ^ 3 := fun c ↦ by
    rw [Ring.kimDegGenLaguerre_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.reduceSub, Ring.choose_zero_right, Ring.kimDegAscFactorial_zero,
      Ring.kimDegAscFactorial_one, Nat.factorial]
    have ha3 : Ring.kimDegAscFactorial c 1 3 = (1 + c) * (1 + 2 * c) := by
      change Ring.kimDegAscFactorial c 1 (2 + 1) = (1 + c) * (1 + 2 * c)
      rw [Ring.kimDegAscFactorial_succ]
      change Ring.kimDegAscFactorial c 1 (1 + 1) * (1 + (2 : ℕ) * c) = (1 + c) * (1 + 2 * c)
      rw [Ring.kimDegAscFactorial_succ, Ring.kimDegAscFactorial_one]; push_cast; ring
    have ha2 : Ring.kimDegAscFactorial c 1 2 = 1 + c := by
      change Ring.kimDegAscFactorial c 1 (1 + 1) = 1 + c
      rw [Ring.kimDegAscFactorial_succ, Ring.kimDegAscFactorial_one]; push_cast; ring
    rw [ha3, ha2]; norm_num; ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]; norm_num
  · rw [hs1]; norm_num
  · rw [hs2]; norm_num
  · rw [hs2]; norm_num
  · rw [hu1]; norm_num
  · rw [hu1]; norm_num
  · rw [hrs2]; norm_num
  · rw [hrs2]; norm_num
  · rw [hbell]; norm_num
  · rw [hbell]; norm_num
  · rw [hlag, hchoose3, hchoose2, Ring.choose_one_right]; norm_num
  · rw [hlag, hchoose3, hchoose2, Ring.choose_one_right]; norm_num

end Real

end

end Papers.arxiv_2201_07431
