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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Combinatorics.Enumerative.Bell

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Definitions and Basis Identities for Degenerate Stirling Numbers

Core algebraic and real-analytic definitions and foundational basis transitions for Kim and Kim's
study of degenerate Stirling numbers of both kinds, unsigned degenerate Stirling numbers of the
first kind, degenerate $r$-Stirling numbers of the second kind, degenerate Bell polynomials and
numbers, generalized degenerate Laguerre rational expressions, and the real degenerate logarithm.

Note that `Ring.kimDegStirlingFirst` formalizes the transition coefficients $S_{1, \lambda}(n, k)$
between classical and degenerate falling factorials
$(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$, which are distinct from Carlitz's
monomial-basis coefficients `degenerateStirlingFirst`.

## Main declarations

- `Ring.kimDegAscFactorial`, `Polynomial.kimDegAscPochhammer`, `Ring.kimDegAscFactorial_add`:
  degenerate rising factorials $\langle x \rangle_{n, \lambda}$, Pochhammer polynomials, sign
  bridges, and Chu--Vandermonde addition.
- `Ring.kimDegStirlingFirst`, `Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst`,
  `Ring.descPochhammer_eval_eq_sum_kimDegStirlingFirst`, `Real.tendsto_kimDegStirlingFirst_zero`:
  degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$, basis expansion, and
  $\lambda \to 0$ limit.
- `Ring.kimDegStirlingSecond`, `Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond`,
  `Ring.degenerateDescFactorial_eq_sum_kimDegStirlingSecond`,
  `Real.tendsto_kimDegStirlingSecond_zero`: degenerate Stirling numbers of the second kind
  $S_{2, \lambda}(n, k)$, basis expansion, and $\lambda \to 0$ limit.
- `Polynomial.eq_of_sum_C_mul_monic_eq`, `Ring.sum_kimDegStirlingFirst_mul_kimDegStirlingSecond`,
  `Ring.sum_kimDegStirlingSecond_mul_kimDegStirlingFirst`, `Ring.kimDegStirling_inversion_iff`,
  `Ring.kimDegStirling_inversion_smul_iff`: monic-basis uniqueness, two-sided orthogonality, and
  bidirectional degenerate Stirling inversion.
- `Ring.kimDegUnsignedStirlingFirst`,
  `Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst`,
  `Ring.ascPochhammer_eval_eq_sum_kimDegUnsignedStirlingFirst`,
  `Ring.kimDegUnsignedStirlingFirst_eq_neg_one_pow_mul`: unsigned degenerate Stirling numbers of
  the first kind ${n \brack k}_\lambda$, rising-factorial basis expansion, and sign relation.
- `Ring.kimDegRStirlingSecond`: degenerate $r$-Stirling numbers of the second kind
  $S_{2, \lambda}^{(r)}(m, j)$ and shifted recurrence laws.
- `Polynomial.kimDegBell`, `Ring.kimDegBellPoly`, `Ring.kimDegBell`, `Ring.kimDegBell_zero_left`:
  degenerate Bell polynomials $\phi_{n, \lambda}(x)$ and numbers $\phi_{n, \lambda}$.
- `Ring.kimDegGenLaguerre`, `Ring.kimDegGenLaguerre_zero_left`: generalized degenerate Laguerre
  rational expressions $L_{n, \lambda}^{(\alpha)}(x)$ and bridge to `Polynomial.genLaguerre`.
- `Real.kimDegLog`, `Real.kimDegLog_degenerateExp_one`, `Real.degenerateExp_one_kimDegLog`,
  `Real.kimDegLog_inv`, `Real.tendsto_kimDegLog_one_add_zero`, `Real.hasSum_kimDegLog_one_add`,
  `Real.hasSum_kimDegLog_one_add_succ`: real degenerate logarithm $\log_\lambda u$, inverse laws,
  sign inversion, $\lambda \to 0$ limit, and convergent Taylor series.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07431v1`):

- Degenerate rising factorials $\langle x \rangle_{n, \lambda}$ (Eq. (25) (`\label{24}`),
  Eq. (27) (`\label{26}`)): `Ring.kimDegAscFactorial`, `Ring.kimDegAscFactorial_def`,
  `Ring.kimDegAscFactorial_succ`, `RingHom.map_kimDegAscFactorial`,
  `Ring.kimDegAscFactorial_eq_degenerateDescFactorial_neg`, `Ring.degenerateDescFactorial_neg_arg`,
  `Ring.kimDegAscFactorial_add`, `Polynomial.kimDegAscPochhammer`,
  `Polynomial.kimDegAscPochhammer_def`, `Polynomial.kimDegAscPochhammer_succ`,
  `Polynomial.monic_kimDegAscPochhammer`,
  `Polynomial.kimDegAscPochhammer_eq_degenerateDescPochhammer_neg`,
  `Polynomial.degenerateDescPochhammer_comp_neg_X`.
- Eq. (8) (`\label{9}`) (degenerate logarithm and Taylor series): `Real.kimDegLog`,
  `Real.kimDegLog_def`, `Real.kimDegLog_of_ne_zero`, `Real.kimDegLog_degenerateExp_one`,
  `Real.degenerateExp_one_kimDegLog`, `Real.kimDegLog_inv`, `Real.tendsto_kimDegLog_zero`,
  `Real.tendsto_kimDegLog_one_add_zero`, `Real.hasSum_kimDegLog_one_add_succ`,
  `Real.hasSum_kimDegLog_one_add`, `Real.tsum_kimDegLog_one_add_succ`,
  `Real.tsum_kimDegLog_one_add`.
- Eq. (9) (`\label{10}`), Eq. (38) (`\label{37}`) (degenerate Stirling numbers of the first kind):
  `Ring.kimDegStirlingFirst`, `Ring.kimDegStirlingFirst_def`,
  `Ring.kimDegStirlingFirst_zero_zero`, `Ring.kimDegStirlingFirst_succ_succ`,
  `Ring.kimDegStirlingFirst_succ_of_pos`, `Ring.kimDegStirlingFirst_eq_zero_of_lt`,
  `RingHom.map_kimDegStirlingFirst`, `Real.tendsto_kimDegStirlingFirst_zero`,
  `Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst`,
  `Ring.descPochhammer_eval_eq_sum_kimDegStirlingFirst`.
- Eq. (10) (`\label{11}`), Eq. (17) (`\label{18}`), Eq. (18) (`\label{19}`) (degenerate Stirling
  numbers of the second kind): `Ring.kimDegStirlingSecond`, `Ring.kimDegStirlingSecond_def`,
  `Ring.kimDegStirlingSecond_zero_zero`, `Ring.kimDegStirlingSecond_succ_succ`,
  `Ring.kimDegStirlingSecond_succ_of_pos`, `Ring.kimDegStirlingSecond_succ_succ_add_mul`,
  `Ring.kimDegStirlingSecond_eq_zero_of_lt`, `RingHom.map_kimDegStirlingSecond`,
  `Real.tendsto_kimDegStirlingSecond_zero`,
  `Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond`,
  `Ring.degenerateDescFactorial_eq_sum_kimDegStirlingSecond`.
- Lemma 12 (lines 471--476) (orthogonality and inversion): `Polynomial.eq_of_sum_C_mul_monic_eq`,
  `Ring.sum_kimDegStirlingFirst_mul_kimDegStirlingSecond`,
  `Ring.sum_kimDegStirlingSecond_mul_kimDegStirlingFirst`,
  `Ring.kimDegStirling_inversion_smul_iff`, `Ring.kimDegStirling_inversion_iff`.
- Eq. (19) (`\label{20}`) (degenerate $r$-Stirling numbers of the second kind):
  `Ring.kimDegRStirlingSecond`, `Ring.kimDegRStirlingSecond_def`,
  `Ring.kimDegRStirlingSecond_eq_zero_of_lt_left`,
  `Ring.kimDegRStirlingSecond_eq_zero_of_lt_right`, `Ring.kimDegRStirlingSecond_self_of_le`,
  `Ring.kimDegRStirlingSecond_add_zero`, `Ring.kimDegRStirlingSecond_succ_add_succ_add`,
  `Ring.kimDegRStirlingSecond_eq_zero_of_lt`, `RingHom.map_kimDegRStirlingSecond`.
- Eq. (25) (`\label{24}`), Eq. (26) (`\label{25}`) (unsigned degenerate Stirling numbers of the
  first kind): `Ring.kimDegUnsignedStirlingFirst`, `Ring.kimDegUnsignedStirlingFirst_def`,
  `Ring.kimDegUnsignedStirlingFirst_zero_zero`, `Ring.kimDegUnsignedStirlingFirst_succ_succ`,
  `Ring.kimDegUnsignedStirlingFirst_eq_zero_of_lt`, `RingHom.map_kimDegUnsignedStirlingFirst`,
  `Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst`,
  `Ring.ascPochhammer_eval_eq_sum_kimDegUnsignedStirlingFirst`,
  `Ring.kimDegUnsignedStirlingFirst_eq_neg_one_pow_mul`,
  `Ring.kimDegStirlingFirst_eq_neg_one_pow_mul`.
- Eq. (45) (`\label{44}`) (degenerate Bell polynomials and numbers): `Polynomial.kimDegBell`,
  `Polynomial.kimDegBell_def`, `Ring.kimDegBellPoly`, `Ring.kimDegBellPoly_def`,
  `Ring.kimDegBellPoly_eq_sum`, `RingHom.map_kimDegBellPoly`, `Ring.kimDegBell`,
  `Ring.kimDegBell_def`, `Ring.kimDegBell_eq_sum`, `RingHom.map_kimDegBell`,
  `Ring.kimDegBell_zero_left`.
- Eq. (49) (`\label{48}`) (generalized degenerate Laguerre rational expressions):
  `Ring.kimDegGenLaguerre`, `Ring.kimDegGenLaguerre_def`, `Ring.kimDegGenLaguerre_one`,
  `Ring.map_kimDegGenLaguerre`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07431

open Finset Polynomial
open scoped Topology

/-! ### Private triangular-recurrence and Pochhammer helpers -/

section Helpers

private lemma monic_descPochhammer_commRing {R : Type*} [CommRing R] :
    ∀ k : ℕ, (descPochhammer R k).Monic
  | 0 => by rw [descPochhammer_zero]; exact monic_one
  | k + 1 => by
    rw [descPochhammer_succ_right, ← C_eq_natCast]
    exact (monic_descPochhammer_commRing k).mul (monic_X_sub_C _)

private lemma natDegree_descPochhammer_commRing {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ k : ℕ, (descPochhammer R k).natDegree = k
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, ← C_eq_natCast,
      (monic_descPochhammer_commRing k).natDegree_mul (monic_X_sub_C _),
      natDegree_descPochhammer_commRing k, natDegree_X_sub_C]

private lemma triangular_eq_zero_of_lt {R : Type*} [CommRing R] (F c : ℕ → ℕ → R)
    (h0s : ∀ k, F 0 (k + 1) = 0)
    (hss : ∀ n k, F (n + 1) (k + 1) = F n k + c n k * F n (k + 1)) :
    ∀ {n k : ℕ}, n < k → F n k = 0
  | 0, _, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simpa [add_comm] using h0s k
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [hss, triangular_eq_zero_of_lt F c h0s hss (Nat.lt_of_succ_lt_succ h),
      triangular_eq_zero_of_lt F c h0s hss (Nat.lt_of_succ_lt h)]
    simp

private lemma triangular_self {R : Type*} [CommRing R] (F c : ℕ → ℕ → R)
    (h00 : F 0 0 = 1) (h0s : ∀ k, F 0 (k + 1) = 0)
    (hss : ∀ n k, F (n + 1) (k + 1) = F n k + c n k * F n (k + 1)) :
    ∀ n : ℕ, F n n = 1
  | 0 => h00
  | n + 1 => by
    rw [hss, triangular_self F c h00 h0s hss n,
      triangular_eq_zero_of_lt F c h0s hss n.lt_succ_self]
    simp

private lemma triangular_eq_ite_of_subdiag_zero {R : Type*} [CommRing R] (F c : ℕ → ℕ → R)
    (h00 : F 0 0 = 1) (h0s : ∀ k, F 0 (k + 1) = 0) (hs0 : ∀ n, F (n + 1) 0 = 0)
    (hss : ∀ n k, F (n + 1) (k + 1) = F n k + c n k * F n (k + 1))
    (hsub : ∀ k, c (k + 1) k = 0) :
    ∀ n k : ℕ, F n k = if n = k then 1 else 0
  | 0, 0 => by simp [h00]
  | 0, k + 1 => by simp [h0s k]
  | n + 1, 0 => by simp [hs0 n]
  | n + 1, k + 1 => by
    rw [hss, triangular_eq_ite_of_subdiag_zero F c h00 h0s hs0 hss hsub n k,
      triangular_eq_ite_of_subdiag_zero F c h00 h0s hs0 hss hsub n (k + 1)]
    by_cases hnk : n = k
    · subst hnk; simp
    · by_cases hnk1 : n = k + 1
      · subst hnk1; simp [hsub k]
      · simp [hnk, hnk1]

private lemma pochhammer_eq_sum_triangular {R : Type*} [CommRing R] (P Q : ℕ → R[X])
    (a b : ℕ → R) (F : ℕ → ℕ → R) (hP0 : P 0 = 1)
    (hPs : ∀ n, P (n + 1) = P n * (X + C (a n))) (hQ0 : Q 0 = 1)
    (hQs : ∀ k, Q (k + 1) = Q k * (X + C (b k))) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hF00 : F 0 0 = 1) (hFs0 : ∀ n, F (n + 1) 0 = 0) (hFtop : ∀ n, F n (n + 1) = 0)
    (hFss : ∀ n k, F (n + 1) (k + 1) = F n k + (a n - b (k + 1)) * F n (k + 1)) :
    ∀ n : ℕ, P n = ∑ k ∈ Finset.range (n + 1), C (F n k) * Q k
  | 0 => by simp [hP0, hQ0, hF00]
  | n + 1 => by
    have hstep : ∀ k, Q k * (X + C (a n)) = Q (k + 1) + C (a n - b k) * Q k := fun k ↦ by
      rw [hQs k, map_sub]; ring
    have hbot : (a n - b 0) * F n 0 = 0 := by
      cases n with
      | zero => simp [ha0, hb0]
      | succ m => simp [hFs0 m]
    have hshift :
        ∑ k ∈ Finset.range (n + 1), C ((a n - b k) * F n k) * Q k =
          ∑ k ∈ Finset.range (n + 1), C ((a n - b (k + 1)) * F n (k + 1)) * Q (k + 1) := by
      have htop : C ((a n - b (n + 1)) * F n (n + 1)) * Q (n + 1) = 0 := by simp [hFtop n]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      simp [hbot]
    rw [hPs n,
      pochhammer_eq_sum_triangular P Q a b F hP0 hPs hQ0 hQs ha0 hb0 hF00 hFs0 hFtop hFss n,
      Finset.sum_mul]
    have hexp :
        ∑ k ∈ Finset.range (n + 1), C (F n k) * Q k * (X + C (a n)) =
          (∑ k ∈ Finset.range (n + 1), C (F n k) * Q (k + 1)) +
            ∑ k ∈ Finset.range (n + 1), C ((a n - b k) * F n k) * Q k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, hstep k, map_mul]; ring
    rw [hexp, hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [hFs0 n, map_zero, zero_mul, add_zero, hFss n, map_add, add_mul,
      Finset.sum_add_distrib]

private lemma continuous_triangular_real (F : ℝ → ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℕ → ℝ)
    (h00 : ∀ lam, F lam 0 0 = 1) (h0s : ∀ lam k, F lam 0 (k + 1) = 0)
    (hs0 : ∀ lam n, F lam (n + 1) 0 = 0)
    (hss : ∀ lam n k, F lam (n + 1) (k + 1) = F lam n k + c lam n k * F lam n (k + 1))
    (hc : ∀ n k, Continuous (fun lam ↦ c lam n k)) :
    ∀ n k : ℕ, Continuous (fun lam ↦ F lam n k)
  | 0, 0 => by simpa only [h00] using continuous_const
  | 0, k + 1 => by simpa only [h0s] using continuous_const
  | n + 1, 0 => by simpa only [hs0] using continuous_const
  | n + 1, k + 1 => by
    have heq : (fun lam ↦ F lam (n + 1) (k + 1)) =
        fun lam ↦ F lam n k + c lam n k * F lam n (k + 1) := funext fun lam ↦ hss lam n k
    rw [heq]
    exact (continuous_triangular_real F c h00 h0s hs0 hss hc n k).add
      ((hc n k).mul (continuous_triangular_real F c h00 h0s hs0 hss hc n (k + 1)))

private lemma triangular_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (FR : ℕ → ℕ → R) (FS : ℕ → ℕ → S) (cR : ℕ → ℕ → R) (cS : ℕ → ℕ → S)
    (h00R : FR 0 0 = 1) (h00S : FS 0 0 = 1)
    (h0sR : ∀ k, FR 0 (k + 1) = 0) (h0sS : ∀ k, FS 0 (k + 1) = 0)
    (hs0R : ∀ n, FR (n + 1) 0 = 0) (hs0S : ∀ n, FS (n + 1) 0 = 0)
    (hssR : ∀ n k, FR (n + 1) (k + 1) = FR n k + cR n k * FR n (k + 1))
    (hssS : ∀ n k, FS (n + 1) (k + 1) = FS n k + cS n k * FS n (k + 1))
    (hc : ∀ n k, f (cR n k) = cS n k) :
    ∀ n k : ℕ, f (FR n k) = FS n k
  | 0, 0 => by rw [h00R, h00S, map_one]
  | 0, k + 1 => by rw [h0sR, h0sS, map_zero]
  | n + 1, 0 => by rw [hs0R, hs0S, map_zero]
  | n + 1, k + 1 => by
    rw [hssR, hssS, map_add, map_mul, hc,
      triangular_map f FR FS cR cS h00R h00S h0sR h0sS hs0R hs0S hssR hssS hc n k,
      triangular_map f FR FS cR cS h00R h00S h0sR h0sS hs0R hs0S hssR hssS hc n (k + 1)]

end Helpers

/-! ### Degenerate rising factorials and Pochhammer polynomials -/

namespace Ring

section DegAscFactorial

variable {R : Type*} [CommRing R]

/-- The degenerate rising factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $R$. -/
def kimDegAscFactorial (lam x : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (x + (k : R) * lam)

/-- Unfolding identity for `Ring.kimDegAscFactorial`. -/
theorem kimDegAscFactorial_def (lam x : R) (n : ℕ) :
    kimDegAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : R) * lam) := rfl
@[simp, grind =] theorem kimDegAscFactorial_zero (lam x : R) : kimDegAscFactorial lam x 0 = 1 := by
  simp [kimDegAscFactorial_def]
/-- Successor recurrence
$\langle x \rangle_{n + 1, \lambda} = \langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem kimDegAscFactorial_succ (lam x : R) (n : ℕ) :
    kimDegAscFactorial lam x (n + 1) = kimDegAscFactorial lam x n * (x + (n : R) * lam) := by
  simp [kimDegAscFactorial_def, Finset.prod_range_succ]
@[simp, grind =] theorem kimDegAscFactorial_one (lam x : R) : kimDegAscFactorial lam x 1 = x := by
  simp [kimDegAscFactorial_succ]
@[simp, grind =] theorem kimDegAscFactorial_zero_left (x : R) (n : ℕ) :
    kimDegAscFactorial (0 : R) x n = x ^ n := by simp [kimDegAscFactorial_def]
@[simp, grind =] theorem kimDegAscFactorial_one_left (x : R) (n : ℕ) :
    kimDegAscFactorial (1 : R) x n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [kimDegAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Sign bridge $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$ between degenerate rising and
falling factorials. -/
theorem kimDegAscFactorial_eq_degenerateDescFactorial_neg (lam x : R) (n : ℕ) :
    kimDegAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  rw [kimDegAscFactorial_def, degenerateDescFactorial_def]
  refine Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Negated-argument reflection $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$
connecting degenerate falling and rising factorials. -/
theorem degenerateDescFactorial_neg_arg (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1 : R) ^ n * kimDegAscFactorial lam x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, kimDegAscFactorial_succ, ih, pow_succ]; ring

/-- Chu--Vandermonde addition identity
$\langle x + y \rangle_{n, \lambda} = \sum_{k=0}^{n} \binom{n}{k} \langle x \rangle_{k, \lambda}
\langle y \rangle_{n - k, \lambda}$ for degenerate rising factorials over any commutative ring. -/
theorem kimDegAscFactorial_add (lam x y : R) (n : ℕ) :
    kimDegAscFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * kimDegAscFactorial lam x k * kimDegAscFactorial lam y (n - k) := by
  simp_rw [kimDegAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_add (-lam) x y n

end DegAscFactorial

end Ring

/-- Ring homomorphisms preserve `Ring.kimDegAscFactorial`. -/
theorem RingHom.map_kimDegAscFactorial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam x : R) (n : ℕ) :
    f (Ring.kimDegAscFactorial lam x n) = Ring.kimDegAscFactorial (f lam) (f x) n := by
  simp [Ring.kimDegAscFactorial_def, map_prod]

namespace Polynomial

section DegAscPochhammer

variable (R : Type*) [CommRing R]

/-- The degenerate rising Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in R[X]$ over a commutative
ring $R$. -/
noncomputable def kimDegAscPochhammer (lam : R) (n : ℕ) : R[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : R) * lam))

/-- Unfolding identity for `Polynomial.kimDegAscPochhammer`. -/
theorem kimDegAscPochhammer_def (lam : R) (n : ℕ) :
    kimDegAscPochhammer R lam n = ∏ k ∈ Finset.range n, (X + C ((k : R) * lam)) := rfl
@[simp, grind =] theorem kimDegAscPochhammer_zero_left (n : ℕ) :
    kimDegAscPochhammer R 0 n = X ^ n := by simp [kimDegAscPochhammer_def]
@[simp, grind =] theorem kimDegAscPochhammer_one_left (n : ℕ) :
    kimDegAscPochhammer R 1 n = ascPochhammer R n := by
  induction n with
  | zero => simp [kimDegAscPochhammer_def]
  | succ n ih =>
    rw [kimDegAscPochhammer_def, Finset.prod_range_succ, ← kimDegAscPochhammer_def, ih,
      ascPochhammer_succ_right, mul_one, map_natCast]

variable {R}

@[simp, grind =] theorem kimDegAscPochhammer_zero (lam : R) : kimDegAscPochhammer R lam 0 = 1 := by
  simp [kimDegAscPochhammer_def]
/-- Successor recurrence
$\langle X \rangle_{n + 1, \lambda} = \langle X \rangle_{n, \lambda} (X + n\lambda)$ in $R[X]$. -/
theorem kimDegAscPochhammer_succ (lam : R) (n : ℕ) :
    kimDegAscPochhammer R lam (n + 1) =
      kimDegAscPochhammer R lam n * (X + C ((n : R) * lam)) := by
  simp [kimDegAscPochhammer_def, Finset.prod_range_succ]
@[simp, grind =] theorem kimDegAscPochhammer_one (lam : R) : kimDegAscPochhammer R lam 1 = X := by
  simp [kimDegAscPochhammer_succ]
@[simp, grind =] theorem eval_kimDegAscPochhammer (lam x : R) (n : ℕ) :
    (kimDegAscPochhammer R lam n).eval x = Ring.kimDegAscFactorial lam x n := by
  simp [kimDegAscPochhammer_def, Ring.kimDegAscFactorial_def, Polynomial.eval_prod]
@[simp] theorem map_kimDegAscPochhammer {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n : ℕ) :
    (kimDegAscPochhammer R lam n).map f = kimDegAscPochhammer S (f lam) n := by
  simp [kimDegAscPochhammer_def, Polynomial.map_prod]
/-- Every degenerate rising Pochhammer polynomial is monic. -/
theorem monic_kimDegAscPochhammer (lam : R) (n : ℕ) : (kimDegAscPochhammer R lam n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
@[simp] theorem natDegree_kimDegAscPochhammer [Nontrivial R] (lam : R) (n : ℕ) :
    (kimDegAscPochhammer R lam n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [kimDegAscPochhammer_succ,
      (monic_kimDegAscPochhammer lam n).natDegree_mul (Polynomial.monic_X_add_C _), ih,
      Polynomial.natDegree_X_add_C]

/-- Sign bridge $\langle X \rangle_{n, \lambda} = (X)_{n, -\lambda}$ in $R[X]$. -/
theorem kimDegAscPochhammer_eq_degenerateDescPochhammer_neg (lam : R) (n : ℕ) :
    kimDegAscPochhammer R lam n = degenerateDescPochhammer R (-lam) n := by
  rw [kimDegAscPochhammer_def, degenerateDescPochhammer_def]
  refine Finset.prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]

/-- Composing `degenerateDescPochhammer R lam n` with `-X` yields
`(-1) ^ n • kimDegAscPochhammer R lam n`. -/
theorem degenerateDescPochhammer_comp_neg_X (lam : R) (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (-X) = (-1 : R) ^ n • kimDegAscPochhammer R lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, kimDegAscPochhammer_succ, mul_comp, sub_comp, X_comp,
      C_comp, ih, pow_succ, smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring

end DegAscPochhammer

end Polynomial

/-! ### Degenerate Stirling numbers of the first kind -/

namespace Ring

section KimDegStirlingFirst

variable {R : Type*} [CommRing R]

/-- The degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$ over a commutative
ring $R$, defined recursively by $S_{1, \lambda}(0, 0) = 1$, $S_{1, \lambda}(0, k + 1) = 0$,
$S_{1, \lambda}(n + 1, 0) = 0$, and $S_{1, \lambda}(n + 1, k + 1) = S_{1, \lambda}(n, k) +
((k + 1)\lambda - n) S_{1, \lambda}(n, k + 1)$ so that
$(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$. -/
def kimDegStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    kimDegStirlingFirst lam n k +
      (((k + 1 : ℕ) : R) * lam - (n : R)) * kimDegStirlingFirst lam n (k + 1)

/-- Pattern-matching characterization of `Ring.kimDegStirlingFirst`. -/
theorem kimDegStirlingFirst_def (lam : R) (n k : ℕ) :
    kimDegStirlingFirst lam n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        kimDegStirlingFirst lam n k +
          (((k + 1 : ℕ) : R) * lam - (n : R)) * kimDegStirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S_{1, \lambda}(0, 0) = 1$. -/
theorem kimDegStirlingFirst_zero_zero (lam : R) : kimDegStirlingFirst lam 0 0 = 1 := rfl
@[simp, grind =] theorem kimDegStirlingFirst_zero_succ (lam : R) (k : ℕ) :
    kimDegStirlingFirst lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem kimDegStirlingFirst_succ_zero (lam : R) (n : ℕ) :
    kimDegStirlingFirst lam (n + 1) 0 = 0 := rfl
/-- Successor triangular recurrence $S_{1, \lambda}(n + 1, k + 1) =
S_{1, \lambda}(n, k) + ((k + 1)\lambda - n) S_{1, \lambda}(n, k + 1)$. -/
theorem kimDegStirlingFirst_succ_succ (lam : R) (n k : ℕ) :
    kimDegStirlingFirst lam (n + 1) (k + 1) =
      kimDegStirlingFirst lam n k +
        (((k + 1 : ℕ) : R) * lam - (n : R)) * kimDegStirlingFirst lam n (k + 1) := rfl

/-- Positive-column triangular recurrence
$S_{1, \lambda}(n + 1, k) = S_{1, \lambda}(n, k - 1) + (k\lambda - n) S_{1, \lambda}(n, k)$ for
$k \ge 1$. -/
theorem kimDegStirlingFirst_succ_of_pos (lam : R) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    kimDegStirlingFirst lam (n + 1) k =
      kimDegStirlingFirst lam n (k - 1) +
        ((k : R) * lam - (n : R)) * kimDegStirlingFirst lam n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using kimDegStirlingFirst_succ_succ lam n k

/-- `Ring.kimDegStirlingFirst` vanishes above the main diagonal ($n < k$). -/
theorem kimDegStirlingFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    kimDegStirlingFirst lam n k = 0 :=
  triangular_eq_zero_of_lt (kimDegStirlingFirst lam)
    (fun n k ↦ ((k + 1 : ℕ) : R) * lam - (n : R))
    (kimDegStirlingFirst_zero_succ lam) (kimDegStirlingFirst_succ_succ lam) h

@[simp, grind =] theorem kimDegStirlingFirst_self (lam : R) (n : ℕ) :
    kimDegStirlingFirst lam n n = 1 :=
  triangular_self (kimDegStirlingFirst lam) (fun n k ↦ ((k + 1 : ℕ) : R) * lam - (n : R))
    (kimDegStirlingFirst_zero_zero lam) (kimDegStirlingFirst_zero_succ lam)
    (kimDegStirlingFirst_succ_succ lam) n

@[simp, grind =] theorem kimDegStirlingFirst_zero_left (n k : ℕ) :
    kimDegStirlingFirst (0 : R) n k = (Nat.signedStirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [kimDegStirlingFirst_succ_succ, ih k, ih (k + 1), Nat.signedStirlingFirst_succ_succ]
      push_cast; ring

@[simp, grind =] theorem kimDegStirlingFirst_one_left (n k : ℕ) :
    kimDegStirlingFirst (1 : R) n k = if n = k then 1 else 0 :=
  triangular_eq_ite_of_subdiag_zero (kimDegStirlingFirst (1 : R))
    (fun n k ↦ ((k + 1 : ℕ) : R) * 1 - (n : R)) (kimDegStirlingFirst_zero_zero 1)
    (kimDegStirlingFirst_zero_succ 1) (kimDegStirlingFirst_succ_zero 1)
    (kimDegStirlingFirst_succ_succ 1) (fun k ↦ by ring) n k

end KimDegStirlingFirst

end Ring

/-- Ring homomorphisms preserve `Ring.kimDegStirlingFirst`. -/
theorem RingHom.map_kimDegStirlingFirst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (Ring.kimDegStirlingFirst lam n k) = Ring.kimDegStirlingFirst (f lam) n k :=
  triangular_map f (Ring.kimDegStirlingFirst lam) (Ring.kimDegStirlingFirst (f lam))
    (fun m j ↦ ((j + 1 : ℕ) : R) * lam - (m : R)) (fun m j ↦ ((j + 1 : ℕ) : S) * f lam - (m : S))
    (Ring.kimDegStirlingFirst_zero_zero lam) (Ring.kimDegStirlingFirst_zero_zero (f lam))
    (Ring.kimDegStirlingFirst_zero_succ lam) (Ring.kimDegStirlingFirst_zero_succ (f lam))
    (Ring.kimDegStirlingFirst_succ_zero lam) (Ring.kimDegStirlingFirst_succ_zero (f lam))
    (Ring.kimDegStirlingFirst_succ_succ lam) (Ring.kimDegStirlingFirst_succ_succ (f lam))
    (fun _ _ ↦ by simp) n k

/-- Classical limit $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = S_1(n, k)$ over $\mathbb{R}$. -/
theorem Real.tendsto_kimDegStirlingFirst_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Ring.kimDegStirlingFirst lam n k) (𝓝 0)
      (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ Ring.kimDegStirlingFirst lam n k) :=
    continuous_triangular_real Ring.kimDegStirlingFirst
      (fun lam m j ↦ ((j + 1 : ℕ) : ℝ) * lam - (m : ℝ))
      Ring.kimDegStirlingFirst_zero_zero Ring.kimDegStirlingFirst_zero_succ
      Ring.kimDegStirlingFirst_succ_zero Ring.kimDegStirlingFirst_succ_succ
      (fun _ _ ↦ (continuous_const.mul continuous_id).sub continuous_const) n k
  simpa only [Ring.kimDegStirlingFirst_zero_left] using hcont.tendsto 0

/-- Expansion $(X)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (X)_{k, \lambda}$ of the falling
Pochhammer polynomial in the degenerate falling Pochhammer basis over any commutative ring $R$. -/
theorem Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst (R : Type*) [CommRing R] (lam : R)
    (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.kimDegStirlingFirst lam n k) * degenerateDescPochhammer R lam k :=
  pochhammer_eq_sum_triangular (descPochhammer R) (degenerateDescPochhammer R lam)
    (fun m ↦ -(m : R)) (fun k ↦ -(k : R) * lam) (Ring.kimDegStirlingFirst lam)
    (descPochhammer_zero R)
    (fun m ↦ by rw [descPochhammer_succ_right, map_neg, map_natCast, sub_eq_add_neg])
    (degenerateDescPochhammer_zero lam)
    (fun k ↦ by rw [degenerateDescPochhammer_succ, neg_mul, map_neg, sub_eq_add_neg])
    (by simp) (by simp) (Ring.kimDegStirlingFirst_zero_zero lam)
    (Ring.kimDegStirlingFirst_succ_zero lam)
    (fun m ↦ Ring.kimDegStirlingFirst_eq_zero_of_lt lam m.lt_succ_self)
    (fun m k ↦ by rw [Ring.kimDegStirlingFirst_succ_succ]; ring) n

/-- Pointwise expansion $(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$ over any
commutative ring $R$. -/
theorem Ring.descPochhammer_eval_eq_sum_kimDegStirlingFirst {R : Type*} [CommRing R] (lam x : R)
    (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.kimDegStirlingFirst lam n k * degenerateDescFactorial lam x k := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-! ### Degenerate Stirling numbers of the second kind -/

namespace Ring

section KimDegStirlingSecond

variable {R : Type*} [CommRing R]

/-- The degenerate Stirling numbers of the second kind $S_{2, \lambda}(n, k)$ over a commutative
ring $R$, defined recursively by $S_{2, \lambda}(0, 0) = 1$, $S_{2, \lambda}(0, k + 1) = 0$,
$S_{2, \lambda}(n + 1, 0) = 0$, and $S_{2, \lambda}(n + 1, k + 1) = S_{2, \lambda}(n, k) +
(k + 1 - n\lambda) S_{2, \lambda}(n, k + 1)$ so that
$(x)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (x)_k$. -/
def kimDegStirlingSecond (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    kimDegStirlingSecond lam n k +
      (((k + 1 : ℕ) : R) - (n : R) * lam) * kimDegStirlingSecond lam n (k + 1)

/-- Pattern-matching characterization of `Ring.kimDegStirlingSecond`. -/
theorem kimDegStirlingSecond_def (lam : R) (n k : ℕ) :
    kimDegStirlingSecond lam n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        kimDegStirlingSecond lam n k +
          (((k + 1 : ℕ) : R) - (n : R) * lam) * kimDegStirlingSecond lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S_{2, \lambda}(0, 0) = 1$. -/
theorem kimDegStirlingSecond_zero_zero (lam : R) : kimDegStirlingSecond lam 0 0 = 1 := rfl
@[simp, grind =] theorem kimDegStirlingSecond_zero_succ (lam : R) (k : ℕ) :
    kimDegStirlingSecond lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem kimDegStirlingSecond_succ_zero (lam : R) (n : ℕ) :
    kimDegStirlingSecond lam (n + 1) 0 = 0 := rfl
/-- Successor triangular recurrence $S_{2, \lambda}(n + 1, k + 1) =
S_{2, \lambda}(n, k) + (k + 1 - n\lambda) S_{2, \lambda}(n, k + 1)$. -/
theorem kimDegStirlingSecond_succ_succ (lam : R) (n k : ℕ) :
    kimDegStirlingSecond lam (n + 1) (k + 1) =
      kimDegStirlingSecond lam n k +
        (((k + 1 : ℕ) : R) - (n : R) * lam) * kimDegStirlingSecond lam n (k + 1) := rfl

/-- Positive-column triangular recurrence
$S_{2, \lambda}(n + 1, k) = S_{2, \lambda}(n, k - 1) + (k - n\lambda) S_{2, \lambda}(n, k)$ for
$k \ge 1$. -/
theorem kimDegStirlingSecond_succ_of_pos (lam : R) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    kimDegStirlingSecond lam (n + 1) k =
      kimDegStirlingSecond lam n (k - 1) +
        ((k : R) - (n : R) * lam) * kimDegStirlingSecond lam n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using kimDegStirlingSecond_succ_succ lam n k

/-- Rearranged recurrence
$S_{2, \lambda}(n + 1, k + 1) + n\lambda S_{2, \lambda}(n, k + 1) =
S_{2, \lambda}(n, k) + (k + 1) S_{2, \lambda}(n, k + 1)$. -/
theorem kimDegStirlingSecond_succ_succ_add_mul (lam : R) (n k : ℕ) :
    kimDegStirlingSecond lam (n + 1) (k + 1) + (n : R) * lam * kimDegStirlingSecond lam n (k + 1) =
      kimDegStirlingSecond lam n k + ((k + 1 : ℕ) : R) * kimDegStirlingSecond lam n (k + 1) := by
  rw [kimDegStirlingSecond_succ_succ]; ring

/-- `Ring.kimDegStirlingSecond` vanishes above the main diagonal ($n < k$). -/
theorem kimDegStirlingSecond_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    kimDegStirlingSecond lam n k = 0 :=
  triangular_eq_zero_of_lt (kimDegStirlingSecond lam)
    (fun n k ↦ ((k + 1 : ℕ) : R) - (n : R) * lam)
    (kimDegStirlingSecond_zero_succ lam) (kimDegStirlingSecond_succ_succ lam) h

@[simp, grind =] theorem kimDegStirlingSecond_self (lam : R) (n : ℕ) :
    kimDegStirlingSecond lam n n = 1 :=
  triangular_self (kimDegStirlingSecond lam) (fun n k ↦ ((k + 1 : ℕ) : R) - (n : R) * lam)
    (kimDegStirlingSecond_zero_zero lam) (kimDegStirlingSecond_zero_succ lam)
    (kimDegStirlingSecond_succ_succ lam) n

@[simp, grind =] theorem kimDegStirlingSecond_zero_left (n k : ℕ) :
    kimDegStirlingSecond (0 : R) n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [kimDegStirlingSecond_succ_succ, ih k, ih (k + 1), Nat.stirlingSecond_succ_succ]
      push_cast; ring

@[simp, grind =] theorem kimDegStirlingSecond_one_left (n k : ℕ) :
    kimDegStirlingSecond (1 : R) n k = if n = k then 1 else 0 :=
  triangular_eq_ite_of_subdiag_zero (kimDegStirlingSecond (1 : R))
    (fun n k ↦ ((k + 1 : ℕ) : R) - (n : R) * 1) (kimDegStirlingSecond_zero_zero 1)
    (kimDegStirlingSecond_zero_succ 1) (kimDegStirlingSecond_succ_zero 1)
    (kimDegStirlingSecond_succ_succ 1) (fun k ↦ by ring) n k

end KimDegStirlingSecond

end Ring

/-- Ring homomorphisms preserve `Ring.kimDegStirlingSecond`. -/
theorem RingHom.map_kimDegStirlingSecond {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (Ring.kimDegStirlingSecond lam n k) = Ring.kimDegStirlingSecond (f lam) n k :=
  triangular_map f (Ring.kimDegStirlingSecond lam) (Ring.kimDegStirlingSecond (f lam))
    (fun m j ↦ ((j + 1 : ℕ) : R) - (m : R) * lam) (fun m j ↦ ((j + 1 : ℕ) : S) - (m : S) * f lam)
    (Ring.kimDegStirlingSecond_zero_zero lam) (Ring.kimDegStirlingSecond_zero_zero (f lam))
    (Ring.kimDegStirlingSecond_zero_succ lam) (Ring.kimDegStirlingSecond_zero_succ (f lam))
    (Ring.kimDegStirlingSecond_succ_zero lam) (Ring.kimDegStirlingSecond_succ_zero (f lam))
    (Ring.kimDegStirlingSecond_succ_succ lam) (Ring.kimDegStirlingSecond_succ_succ (f lam))
    (fun _ _ ↦ by simp) n k

/-- Classical limit $\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k)$ over $\mathbb{R}$. -/
theorem Real.tendsto_kimDegStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Ring.kimDegStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ Ring.kimDegStirlingSecond lam n k) :=
    continuous_triangular_real Ring.kimDegStirlingSecond
      (fun lam m j ↦ ((j + 1 : ℕ) : ℝ) - (m : ℝ) * lam)
      Ring.kimDegStirlingSecond_zero_zero Ring.kimDegStirlingSecond_zero_succ
      Ring.kimDegStirlingSecond_succ_zero Ring.kimDegStirlingSecond_succ_succ
      (fun _ _ ↦ continuous_const.sub (continuous_const.mul continuous_id)) n k
  simpa only [Ring.kimDegStirlingSecond_zero_left] using hcont.tendsto 0

/-- Expansion $(X)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (X)_k$ of the degenerate
falling Pochhammer polynomial in the classical falling Pochhammer basis over any commutative
ring $R$. -/
theorem Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond (R : Type*) [CommRing R]
    (lam : R) (n : ℕ) :
    degenerateDescPochhammer R lam n =
      ∑ k ∈ Finset.range (n + 1), C (Ring.kimDegStirlingSecond lam n k) * descPochhammer R k :=
  pochhammer_eq_sum_triangular (degenerateDescPochhammer R lam) (descPochhammer R)
    (fun m ↦ -(m : R) * lam) (fun k ↦ -(k : R)) (Ring.kimDegStirlingSecond lam)
    (degenerateDescPochhammer_zero lam)
    (fun m ↦ by rw [degenerateDescPochhammer_succ, neg_mul, map_neg, sub_eq_add_neg])
    (descPochhammer_zero R)
    (fun k ↦ by rw [descPochhammer_succ_right, map_neg, map_natCast, sub_eq_add_neg])
    (by simp) (by simp) (Ring.kimDegStirlingSecond_zero_zero lam)
    (Ring.kimDegStirlingSecond_succ_zero lam)
    (fun m ↦ Ring.kimDegStirlingSecond_eq_zero_of_lt lam m.lt_succ_self)
    (fun m k ↦ by rw [Ring.kimDegStirlingSecond_succ_succ]; ring) n

/-- Pointwise expansion $(x)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (x)_k$ over any
commutative ring $R$. -/
theorem Ring.degenerateDescFactorial_eq_sum_kimDegStirlingSecond {R : Type*} [CommRing R]
    (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.kimDegStirlingSecond lam n k * (descPochhammer R k).eval x := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-! ### Monic-basis uniqueness, two-sided orthogonality, and degenerate Stirling inversion -/

/-- Any sequence of monic polynomials `P k` in `R[X]` with `natDegree (P k) = k` has unique linear
combination coefficients: if $\sum_{k=0}^{N-1} a_k P_k = \sum_{k=0}^{N-1} b_k P_k$, then
$a_m = b_m$ for every $m < N$. -/
theorem Polynomial.eq_of_sum_C_mul_monic_eq {R : Type*} [CommRing R] {P : ℕ → R[X]}
    (hmon : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) (N : ℕ) {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range N, C (a k) * P k = ∑ k ∈ Finset.range N, C (b k) * P k)
    {m : ℕ} (hm : m < N) : a m = b m := by
  induction N with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff N) h
    have htop : (P N).coeff N = 1 := by
      have hmN : (P N).Monic := hmon N
      rwa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg N] at hmN
    have hlow : ∀ c : ℕ → R, ∑ k ∈ Finset.range N, c k * (P k).coeff N = 0 := fun c ↦
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact Finset.mem_range.mp hk),
          mul_zero]
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul, htop, mul_one,
      hlow a, hlow b, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact ih (add_right_cancel h) hlt
    · exact hcoeff

namespace Ring

private lemma monic_basis_orthogonality {R : Type*} [CommRing R] (P Q : ℕ → R[X])
    (F₁ F₂ : ℕ → ℕ → R) (hmon : ∀ r, (P r).Monic)
    (hdeg : Nontrivial R → ∀ r, (P r).natDegree = r)
    (hP : ∀ n, P n = ∑ k ∈ Finset.range (n + 1), C (F₁ n k) * Q k)
    (hQ : ∀ k, Q k = ∑ r ∈ Finset.range (k + 1), C (F₂ k r) * P r)
    (hF₂_zero : ∀ {k r}, k < r → F₂ k r = 0) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), F₁ n k * F₂ k m = if n = m then 1 else 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · by_cases hmn : m ≤ n
    · have hexp :
          ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1), F₁ n k * F₂ k r) * P r =
            ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : R) else 0) * P r := by
        calc
          ∑ r ∈ Finset.range (n + 1),
              C (∑ k ∈ Finset.range (n + 1), F₁ n k * F₂ k r) * P r
              = ∑ k ∈ Finset.range (n + 1),
                  C (F₁ n k) * ∑ r ∈ Finset.range (n + 1), C (F₂ k r) * P r := by
            simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
            exact Finset.sum_comm
          _ = ∑ k ∈ Finset.range (n + 1), C (F₁ n k) * Q k := by
            refine Finset.sum_congr rfl fun k hk ↦ congrArg (C (F₁ n k) * ·) ?_
            rw [hQ k]
            refine (Finset.sum_subset
              (Finset.range_mono (by have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_).symm
            have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
            simp [hF₂_zero hkr]
          _ = P n := (hP n).symm
          _ = ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : R) else 0) * P r := by
            simp [apply_ite (C : R →+* R[X]), ite_mul, Finset.sum_ite_eq]
      exact Polynomial.eq_of_sum_C_mul_monic_eq hmon (hdeg hnt) (n + 1) hexp
        (Nat.lt_succ_of_le hmn)
    · have hnm : n < m := by omega
      rw [ite_eq_right hnm.ne]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [hF₂_zero (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm)]

/-- First orthogonality identity
$\sum_{k=0}^{n} S_{1, \lambda}(n, k) S_{2, \lambda}(k, m) = \delta_{n, m}$ over any commutative
ring $R$. -/
theorem sum_kimDegStirlingFirst_mul_kimDegStirlingSecond {R : Type*} [CommRing R] (lam : R)
    (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), kimDegStirlingFirst lam n k * kimDegStirlingSecond lam k m =
      if n = m then 1 else 0 :=
  monic_basis_orthogonality (descPochhammer R) (degenerateDescPochhammer R lam)
    (kimDegStirlingFirst lam) (kimDegStirlingSecond lam) monic_descPochhammer_commRing
    (fun _ ↦ natDegree_descPochhammer_commRing)
    (Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam)
    (Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R lam)
    (kimDegStirlingSecond_eq_zero_of_lt lam) n m

/-- Second orthogonality identity
$\sum_{k=0}^{n} S_{2, \lambda}(n, k) S_{1, \lambda}(k, m) = \delta_{n, m}$ over any commutative
ring $R$. -/
theorem sum_kimDegStirlingSecond_mul_kimDegStirlingFirst {R : Type*} [CommRing R] (lam : R)
    (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), kimDegStirlingSecond lam n k * kimDegStirlingFirst lam k m =
      if n = m then 1 else 0 :=
  monic_basis_orthogonality (degenerateDescPochhammer R lam) (descPochhammer R)
    (kimDegStirlingSecond lam) (kimDegStirlingFirst lam) (monic_degenerateDescPochhammer lam)
    (fun _ ↦ natDegree_degenerateDescPochhammer lam)
    (Polynomial.degenerateDescPochhammer_eq_sum_kimDegStirlingSecond R lam)
    (Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam)
    (kimDegStirlingFirst_eq_zero_of_lt lam) n m

private lemma triangular_inversion_smul_imp {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (F₁ F₂ : ℕ → ℕ → R) (hF₂_zero : ∀ {k j}, k < j → F₂ k j = 0)
    (horth : ∀ n j, ∑ k ∈ Finset.range (n + 1), F₁ n k * F₂ k j = if n = j then 1 else 0)
    {a b : ℕ → M} (ha : ∀ n, a n = ∑ k ∈ Finset.range (n + 1), F₂ n k • b k) (n : ℕ) :
    b n = ∑ k ∈ Finset.range (n + 1), F₁ n k • a k := by
  symm
  calc
    ∑ k ∈ Finset.range (n + 1), F₁ n k • a k
        = ∑ k ∈ Finset.range (n + 1),
            F₁ n k • ∑ j ∈ Finset.range (n + 1), F₂ k j • b j := by
      refine Finset.sum_congr rfl fun k hk ↦ congrArg (F₁ n k • ·) ?_
      rw [ha k]
      refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
        fun j _ hj ↦ ?_
      have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      rw [hF₂_zero hkj, zero_smul]
    _ = ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), F₁ n k * F₂ k j) • b j := by
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : R) else 0) • b j := by simp_rw [horth]
    _ = b n := by simp [ite_smul, Finset.sum_ite_eq]

/-- Bidirectional degenerate Stirling linear inversion over any $R$-module $M$:
$a_n = \sum_{k=0}^{n} S_{2, \lambda}(n, k) \cdot b_k$ for all $n \in \mathbb{N}$ if and only if
$b_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) \cdot a_k$ for all $n \in \mathbb{N}$. -/
theorem kimDegStirling_inversion_smul_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (lam : R) (a b : ℕ → M) :
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1), kimDegStirlingSecond lam n k • b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), kimDegStirlingFirst lam n k • a k) :=
  ⟨fun ha ↦ triangular_inversion_smul_imp (kimDegStirlingFirst lam) (kimDegStirlingSecond lam)
    (kimDegStirlingSecond_eq_zero_of_lt lam)
    (sum_kimDegStirlingFirst_mul_kimDegStirlingSecond lam) ha,
   fun hb ↦ triangular_inversion_smul_imp (kimDegStirlingSecond lam) (kimDegStirlingFirst lam)
    (kimDegStirlingFirst_eq_zero_of_lt lam)
    (sum_kimDegStirlingSecond_mul_kimDegStirlingFirst lam) hb⟩

/-- Bidirectional degenerate Stirling linear inversion over any commutative ring $R$:
$a_n = \sum_{k=0}^{n} S_{2, \lambda}(n, k) b_k$ for all $n \in \mathbb{N}$ if and only if
$b_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) a_k$ for all $n \in \mathbb{N}$. -/
theorem kimDegStirling_inversion_iff {R : Type*} [CommRing R] (lam : R) (a b : ℕ → R) :
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1), kimDegStirlingSecond lam n k * b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), kimDegStirlingFirst lam n k * a k) := by
  simpa only [smul_eq_mul] using kimDegStirling_inversion_smul_iff lam a b

end Ring

/-! ### Unsigned degenerate Stirling numbers of the first kind -/

namespace Ring

section KimDegUnsignedStirlingFirst

variable {R : Type*} [CommRing R]

/-- The unsigned degenerate Stirling numbers of the first kind ${n \brack k}_\lambda$ over a
commutative ring $R$, defined recursively by ${0 \brack 0}_\lambda = 1$,
${0 \brack k + 1}_\lambda = 0$, ${n + 1 \brack 0}_\lambda = 0$, and
${n + 1 \brack k + 1}_\lambda = {n \brack k}_\lambda +
(n - (k + 1)\lambda) {n \brack k + 1}_\lambda$ so that
$\langle x \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda \langle x \rangle_{k, \lambda}$. -/
def kimDegUnsignedStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    kimDegUnsignedStirlingFirst lam n k +
      ((n : R) - ((k + 1 : ℕ) : R) * lam) * kimDegUnsignedStirlingFirst lam n (k + 1)

/-- Pattern-matching characterization of `Ring.kimDegUnsignedStirlingFirst`. -/
theorem kimDegUnsignedStirlingFirst_def (lam : R) (n k : ℕ) :
    kimDegUnsignedStirlingFirst lam n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        kimDegUnsignedStirlingFirst lam n k +
          ((n : R) - ((k + 1 : ℕ) : R) * lam) * kimDegUnsignedStirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value ${0 \brack 0}_\lambda = 1$. -/
theorem kimDegUnsignedStirlingFirst_zero_zero (lam : R) :
    kimDegUnsignedStirlingFirst lam 0 0 = 1 := rfl
@[simp, grind =] theorem kimDegUnsignedStirlingFirst_zero_succ (lam : R) (k : ℕ) :
    kimDegUnsignedStirlingFirst lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem kimDegUnsignedStirlingFirst_succ_zero (lam : R) (n : ℕ) :
    kimDegUnsignedStirlingFirst lam (n + 1) 0 = 0 := rfl
/-- Successor triangular recurrence ${n + 1 \brack k + 1}_\lambda =
{n \brack k}_\lambda + (n - (k + 1)\lambda) {n \brack k + 1}_\lambda$. -/
theorem kimDegUnsignedStirlingFirst_succ_succ (lam : R) (n k : ℕ) :
    kimDegUnsignedStirlingFirst lam (n + 1) (k + 1) =
      kimDegUnsignedStirlingFirst lam n k +
        ((n : R) - ((k + 1 : ℕ) : R) * lam) * kimDegUnsignedStirlingFirst lam n (k + 1) := rfl

/-- `Ring.kimDegUnsignedStirlingFirst` vanishes above the main diagonal ($n < k$). -/
theorem kimDegUnsignedStirlingFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    kimDegUnsignedStirlingFirst lam n k = 0 :=
  triangular_eq_zero_of_lt (kimDegUnsignedStirlingFirst lam)
    (fun n k ↦ (n : R) - ((k + 1 : ℕ) : R) * lam)
    (kimDegUnsignedStirlingFirst_zero_succ lam) (kimDegUnsignedStirlingFirst_succ_succ lam) h

@[simp, grind =] theorem kimDegUnsignedStirlingFirst_self (lam : R) (n : ℕ) :
    kimDegUnsignedStirlingFirst lam n n = 1 :=
  triangular_self (kimDegUnsignedStirlingFirst lam)
    (fun n k ↦ (n : R) - ((k + 1 : ℕ) : R) * lam)
    (kimDegUnsignedStirlingFirst_zero_zero lam) (kimDegUnsignedStirlingFirst_zero_succ lam)
    (kimDegUnsignedStirlingFirst_succ_succ lam) n

@[simp, grind =] theorem kimDegUnsignedStirlingFirst_zero_left (n k : ℕ) :
    kimDegUnsignedStirlingFirst (0 : R) n k = (Nat.stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [kimDegUnsignedStirlingFirst_succ_succ, ih k, ih (k + 1), Nat.stirlingFirst_succ_succ]
      push_cast; ring

@[simp, grind =] theorem kimDegUnsignedStirlingFirst_one_left (n k : ℕ) :
    kimDegUnsignedStirlingFirst (1 : R) n k = if n = k then 1 else 0 :=
  triangular_eq_ite_of_subdiag_zero (kimDegUnsignedStirlingFirst (1 : R))
    (fun n k ↦ (n : R) - ((k + 1 : ℕ) : R) * 1) (kimDegUnsignedStirlingFirst_zero_zero 1)
    (kimDegUnsignedStirlingFirst_zero_succ 1) (kimDegUnsignedStirlingFirst_succ_zero 1)
    (kimDegUnsignedStirlingFirst_succ_succ 1) (fun k ↦ by ring) n k

/-- Sign relation ${n \brack k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$ connecting unsigned
and signed degenerate Stirling numbers of the first kind over any commutative ring $R$. -/
theorem kimDegUnsignedStirlingFirst_eq_neg_one_pow_mul (lam : R) (n k : ℕ) :
    kimDegUnsignedStirlingFirst lam n k = (-1 : R) ^ (n - k) * kimDegStirlingFirst lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [kimDegUnsignedStirlingFirst_eq_zero_of_lt lam (Nat.succ_lt_succ hlt),
          kimDegStirlingFirst_eq_zero_of_lt lam (Nat.succ_lt_succ hlt), mul_zero]
      · simp
      · rw [kimDegUnsignedStirlingFirst_succ_succ, kimDegStirlingFirst_succ_succ,
          Nat.succ_sub_succ_eq_sub, ih k, ih (k + 1)]
        have hpow : (-1 : R) ^ (n - k) = -((-1 : R) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        rw [hpow]; ring

/-- Reverse sign relation $S_{1, \lambda}(n, k) = (-1)^{n - k} {n \brack k}_\lambda$ over any
commutative ring $R$. -/
theorem kimDegStirlingFirst_eq_neg_one_pow_mul (lam : R) (n k : ℕ) :
    kimDegStirlingFirst lam n k = (-1 : R) ^ (n - k) * kimDegUnsignedStirlingFirst lam n k := by
  rw [kimDegUnsignedStirlingFirst_eq_neg_one_pow_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

end KimDegUnsignedStirlingFirst

end Ring

/-- Ring homomorphisms preserve `Ring.kimDegUnsignedStirlingFirst`. -/
theorem RingHom.map_kimDegUnsignedStirlingFirst {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (lam : R) (n k : ℕ) :
    f (Ring.kimDegUnsignedStirlingFirst lam n k) =
      Ring.kimDegUnsignedStirlingFirst (f lam) n k :=
  triangular_map f (Ring.kimDegUnsignedStirlingFirst lam)
    (Ring.kimDegUnsignedStirlingFirst (f lam))
    (fun m j ↦ (m : R) - ((j + 1 : ℕ) : R) * lam)
    (fun m j ↦ (m : S) - ((j + 1 : ℕ) : S) * f lam)
    (Ring.kimDegUnsignedStirlingFirst_zero_zero lam)
    (Ring.kimDegUnsignedStirlingFirst_zero_zero (f lam))
    (Ring.kimDegUnsignedStirlingFirst_zero_succ lam)
    (Ring.kimDegUnsignedStirlingFirst_zero_succ (f lam))
    (Ring.kimDegUnsignedStirlingFirst_succ_zero lam)
    (Ring.kimDegUnsignedStirlingFirst_succ_zero (f lam))
    (Ring.kimDegUnsignedStirlingFirst_succ_succ lam)
    (Ring.kimDegUnsignedStirlingFirst_succ_succ (f lam)) (fun _ _ ↦ by simp) n k

/-- Expansion
$\langle X \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda \langle X \rangle_{k, \lambda}$ of the
rising Pochhammer polynomial in the degenerate rising Pochhammer basis over any commutative
ring $R$. -/
theorem Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst (R : Type*) [CommRing R]
    (lam : R) (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (Ring.kimDegUnsignedStirlingFirst lam n k) * kimDegAscPochhammer R lam k :=
  pochhammer_eq_sum_triangular (ascPochhammer R) (kimDegAscPochhammer R lam)
    (fun m ↦ (m : R)) (fun k ↦ (k : R) * lam) (Ring.kimDegUnsignedStirlingFirst lam)
    (ascPochhammer_zero R)
    (fun m ↦ by rw [ascPochhammer_succ_right, map_natCast])
    (kimDegAscPochhammer_zero lam) (kimDegAscPochhammer_succ lam)
    (by simp) (by simp) (Ring.kimDegUnsignedStirlingFirst_zero_zero lam)
    (Ring.kimDegUnsignedStirlingFirst_succ_zero lam)
    (fun m ↦ Ring.kimDegUnsignedStirlingFirst_eq_zero_of_lt lam m.lt_succ_self)
    (Ring.kimDegUnsignedStirlingFirst_succ_succ lam) n

/-- Pointwise expansion
$\langle x \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda \langle x \rangle_{k, \lambda}$ over any
commutative ring $R$. -/
theorem Ring.ascPochhammer_eval_eq_sum_kimDegUnsignedStirlingFirst {R : Type*} [CommRing R]
    (lam x : R) (n : ℕ) :
    (ascPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.kimDegUnsignedStirlingFirst lam n k * Ring.kimDegAscFactorial lam x k := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst R lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-! ### Degenerate $r$-Stirling numbers of the second kind -/

namespace Ring

section KimDegRStirlingSecond

variable {R : Type*} [CommRing R]

/-- The degenerate $r$-Stirling numbers of the second kind $S_{2, \lambda}^{(r)}(m, j)$ over a
commutative ring $R$, defined recursively on $m$ so that $S_{2, \lambda}^{(r)}(m, j) = 0$ when
$m < r$ or $j < r$, $S_{2, \lambda}^{(r)}(r, r) = 1$, $S_{2, \lambda}^{(r)}(r, k + 1 + r) = 0$,
$S_{2, \lambda}^{(r)}(n + 1 + r, r) = (r - n\lambda) S_{2, \lambda}^{(r)}(n + r, r)$, and
$S_{2, \lambda}^{(r)}(n + 1 + r, k + 1 + r) = S_{2, \lambda}^{(r)}(n + r, k + r) +
(k + 1 + r - n\lambda) S_{2, \lambda}^{(r)}(n + r, k + 1 + r)$. -/
def kimDegRStirlingSecond (lam : R) (r : ℕ) : ℕ → ℕ → R
  | 0, j => if r = 0 ∧ j = 0 then 1 else 0
  | m + 1, j =>
    if m + 1 < r then 0
    else if m + 1 = r then (if j = r then 1 else 0)
    else if j < r then 0
    else if j = r then ((r : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m r
    else
      kimDegRStirlingSecond lam r m (j - 1) +
        ((j : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m j

private lemma kimDegRStirlingSecond_zero_row (lam : R) (r j : ℕ) :
    kimDegRStirlingSecond lam r 0 j = if r = 0 ∧ j = 0 then 1 else 0 := rfl

private lemma kimDegRStirlingSecond_succ_row (lam : R) (r m j : ℕ) :
    kimDegRStirlingSecond lam r (m + 1) j =
      if m + 1 < r then 0
      else if m + 1 = r then (if j = r then 1 else 0)
      else if j < r then 0
      else if j = r then ((r : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m r
      else
        kimDegRStirlingSecond lam r m (j - 1) +
          ((j : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m j := rfl

/-- Recursive unfolding characterization of `Ring.kimDegRStirlingSecond`. -/
theorem kimDegRStirlingSecond_def (lam : R) (r m j : ℕ) :
    kimDegRStirlingSecond lam r m j =
      match m with
      | 0 => if r = 0 ∧ j = 0 then 1 else 0
      | m + 1 =>
        if m + 1 < r then 0
        else if m + 1 = r then (if j = r then 1 else 0)
        else if j < r then 0
        else if j = r then ((r : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m r
        else
          kimDegRStirlingSecond lam r m (j - 1) +
            ((j : R) - ((m - r : ℕ) : R) * lam) * kimDegRStirlingSecond lam r m j := by
  cases m <;> rfl

/-- `Ring.kimDegRStirlingSecond lam r m j` vanishes when $m < r$. -/
theorem kimDegRStirlingSecond_eq_zero_of_lt_left (lam : R) {r m : ℕ} (hm : m < r) (j : ℕ) :
    kimDegRStirlingSecond lam r m j = 0 := by
  cases m with
  | zero =>
    rw [kimDegRStirlingSecond_zero_row, ite_eq_right]
    rintro ⟨rfl, -⟩; exact Nat.lt_irrefl 0 hm
  | succ m => rw [kimDegRStirlingSecond_succ_row, ite_eq_left hm]

/-- `Ring.kimDegRStirlingSecond lam r m j` vanishes when $j < r$. -/
theorem kimDegRStirlingSecond_eq_zero_of_lt_right (lam : R) {r j : ℕ} (m : ℕ) (hj : j < r) :
    kimDegRStirlingSecond lam r m j = 0 := by
  cases m with
  | zero =>
    rw [kimDegRStirlingSecond_zero_row, ite_eq_right]
    rintro ⟨rfl, -⟩; exact Nat.not_lt_zero j hj
  | succ m =>
    rw [kimDegRStirlingSecond_succ_row]
    by_cases h1 : m + 1 < r
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : m + 1 = r
      · rw [ite_eq_left h2, ite_eq_right hj.ne]
      · rw [ite_eq_right h2, ite_eq_left hj]

@[simp, grind =] theorem kimDegRStirlingSecond_self (lam : R) (r : ℕ) :
    kimDegRStirlingSecond lam r r r = 1 := by
  cases r with
  | zero => simp [kimDegRStirlingSecond_zero_row]
  | succ r => simp [kimDegRStirlingSecond_succ_row]
@[simp, grind =] theorem kimDegRStirlingSecond_zero_add (lam : R) (r k : ℕ) :
    kimDegRStirlingSecond lam r r (k + 1 + r) = 0 := by
  cases r with
  | zero => simp [kimDegRStirlingSecond_zero_row]
  | succ r =>
    rw [kimDegRStirlingSecond_succ_row, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      ite_eq_right (by omega)]

/-- Base column evaluation $S_{2, \lambda}^{(r)}(n + r, r) = (r)_{n, \lambda}$. -/
theorem kimDegRStirlingSecond_add_zero (lam : R) (r n : ℕ) :
    kimDegRStirlingSecond lam r (n + r) r = degenerateDescFactorial lam (r : R) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + r = (n + r) + 1 by omega, kimDegRStirlingSecond_succ_row,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl r),
      ite_eq_left rfl, Nat.add_sub_cancel, ih, degenerateDescFactorial_succ]; ring

/-- Shifted triangular recurrence
$S_{2, \lambda}^{(r)}(n + 1 + r, k + 1 + r) = S_{2, \lambda}^{(r)}(n + r, k + r) +
(k + 1 + r - n\lambda) S_{2, \lambda}^{(r)}(n + r, k + 1 + r)$. -/
theorem kimDegRStirlingSecond_succ_add_succ_add (lam : R) (r n k : ℕ) :
    kimDegRStirlingSecond lam r (n + 1 + r) (k + 1 + r) =
      kimDegRStirlingSecond lam r (n + r) (k + r) +
        (((k + 1 + r : ℕ) : R) - (n : R) * lam) *
          kimDegRStirlingSecond lam r (n + r) (k + 1 + r) := by
  rw [show n + 1 + r = (n + r) + 1 by omega, kimDegRStirlingSecond_succ_row,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel, show k + 1 + r - 1 = k + r by omega]

/-- `Ring.kimDegRStirlingSecond` vanishes above the main diagonal ($m < j$). -/
theorem kimDegRStirlingSecond_eq_zero_of_lt (lam : R) (r : ℕ) {m j : ℕ} (h : m < j) :
    kimDegRStirlingSecond lam r m j = 0 := by
  induction m generalizing j with
  | zero =>
    rw [kimDegRStirlingSecond_zero_row, ite_eq_right]; rintro ⟨-, rfl⟩; exact Nat.lt_irrefl 0 h
  | succ m ih =>
    rw [kimDegRStirlingSecond_succ_row]
    by_cases h1 : m + 1 < r
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : m + 1 = r
      · rw [ite_eq_left h2, ite_eq_right (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ j < r), ite_eq_right (by omega : j ≠ r),
          ih (by omega : m < j - 1), ih (Nat.lt_of_succ_lt h)]; simp

@[simp, grind =] theorem kimDegRStirlingSecond_self_add (lam : R) (r n : ℕ) :
    kimDegRStirlingSecond lam r (n + r) (n + r) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [kimDegRStirlingSecond_succ_add_succ_add, ih,
      kimDegRStirlingSecond_eq_zero_of_lt lam r (by omega : n + r < n + 1 + r)]; simp
/-- Diagonal evaluation $S_{2, \lambda}^{(r)}(m, m) = 1$ for $r \le m$. -/
theorem kimDegRStirlingSecond_self_of_le (lam : R) {r m : ℕ} (hrm : r ≤ m) :
    kimDegRStirlingSecond lam r m m = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrm
  rw [add_comm]; exact kimDegRStirlingSecond_self_add lam r n
@[simp, grind =] theorem kimDegRStirlingSecond_zero_r (lam : R) (n k : ℕ) :
    kimDegRStirlingSecond lam 0 n k = kimDegStirlingSecond lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      have h0 := kimDegRStirlingSecond_add_zero lam 0 (n + 1)
      simp only [add_zero, Nat.cast_zero] at h0
      rw [h0, degenerateDescFactorial_zero_arg_succ, kimDegStirlingSecond_succ_zero]
    | succ k =>
      have hs := kimDegRStirlingSecond_succ_add_succ_add lam 0 n k
      simp only [add_zero] at hs
      rw [hs, ih k, ih (k + 1), kimDegStirlingSecond_succ_succ]

end KimDegRStirlingSecond
end Ring

/-- Ring homomorphisms preserve `Ring.kimDegRStirlingSecond`. -/
theorem RingHom.map_kimDegRStirlingSecond {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam : R) (r m j : ℕ) :
    f (Ring.kimDegRStirlingSecond lam r m j) = Ring.kimDegRStirlingSecond (f lam) r m j := by
  induction m generalizing j with
  | zero =>
    rw [Ring.kimDegRStirlingSecond_zero_row, Ring.kimDegRStirlingSecond_zero_row]
    by_cases h : r = 0 ∧ j = 0 <;> simp [h]
  | succ m ih =>
    rw [Ring.kimDegRStirlingSecond_succ_row, Ring.kimDegRStirlingSecond_succ_row]
    by_cases h1 : m + 1 < r
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : m + 1 = r
      · by_cases hjr : j = r <;> simp [h2, hjr]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : j < r
        · simp [h3]
        · rw [ite_eq_right h3, ite_eq_right h3]
          by_cases h4 : j = r <;> simp [h4, ih]

/-! ### Degenerate Bell polynomials and numbers -/

namespace Polynomial

section KimDegBell

variable (R : Type*) [CommRing R]

/-- The $n$-th degenerate Bell polynomial
$\phi_{n, \lambda}(X) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) X^k \in R[X]$ over a commutative
ring $R$. -/
noncomputable def kimDegBell (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Ring.kimDegStirlingSecond lam n k) * X ^ k

/-- Unfolding identity for `Polynomial.kimDegBell`. -/
theorem kimDegBell_def (lam : R) (n : ℕ) :
    kimDegBell R lam n =
      ∑ k ∈ Finset.range (n + 1), C (Ring.kimDegStirlingSecond lam n k) * X ^ k := rfl

variable {R}

@[simp, grind =] theorem coeff_kimDegBell (lam : R) (n k : ℕ) :
    (kimDegBell R lam n).coeff k = Ring.kimDegStirlingSecond lam n k := by
  rw [kimDegBell_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (Ring.kimDegStirlingSecond_eq_zero_of_lt lam (by omega)).symm

@[simp] theorem map_kimDegBell {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n : ℕ) :
    (kimDegBell R lam n).map f = kimDegBell S (f lam) n := by
  ext k; simp [RingHom.map_kimDegStirlingSecond]
@[simp, grind =] theorem kimDegBell_zero (lam : R) : kimDegBell R lam 0 = 1 := by
  simp [kimDegBell_def]
@[simp, grind =] theorem kimDegBell_one (lam : R) : kimDegBell R lam 1 = X := by
  rw [kimDegBell_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

end KimDegBell
end Polynomial

namespace Ring
section KimDegBell

variable {R : Type*} [CommRing R]

/-- Pointwise evaluation $\phi_{n, \lambda}(x)$ of the $n$-th degenerate Bell polynomial at
$x \in R$. -/
noncomputable def kimDegBellPoly (lam x : R) (n : ℕ) : R :=
  (Polynomial.kimDegBell R lam n).eval x
/-- Unfolding identity for `Ring.kimDegBellPoly`. -/
theorem kimDegBellPoly_def (lam x : R) (n : ℕ) :
    kimDegBellPoly lam x n = (Polynomial.kimDegBell R lam n).eval x := rfl
/-- Sum representation $\phi_{n, \lambda}(x) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) x^k$ over any
commutative ring $R$. -/
theorem kimDegBellPoly_eq_sum (lam x : R) (n : ℕ) :
    kimDegBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1), kimDegStirlingSecond lam n k * x ^ k := by
  simp [kimDegBellPoly_def, Polynomial.kimDegBell_def, Polynomial.eval_finsetSum]
@[simp, grind =] theorem kimDegBellPoly_zero (lam x : R) : kimDegBellPoly lam x 0 = 1 := by
  simp [kimDegBellPoly_def]
@[simp, grind =] theorem kimDegBellPoly_one (lam x : R) : kimDegBellPoly lam x 1 = x := by
  simp [kimDegBellPoly_def]

/-- The $n$-th degenerate Bell number $\phi_{n, \lambda} = \phi_{n, \lambda}(1)$ over a commutative
ring $R$. -/
noncomputable def kimDegBell (lam : R) (n : ℕ) : R :=
  kimDegBellPoly lam 1 n
/-- Unfolding identity for `Ring.kimDegBell`. -/
theorem kimDegBell_def (lam : R) (n : ℕ) : kimDegBell lam n = kimDegBellPoly lam 1 n := rfl
/-- Row-sum representation $\phi_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k)$ of the $n$-th
degenerate Bell number. -/
theorem kimDegBell_eq_sum (lam : R) (n : ℕ) :
    kimDegBell lam n = ∑ k ∈ Finset.range (n + 1), kimDegStirlingSecond lam n k := by
  simp [kimDegBell_def, kimDegBellPoly_eq_sum]
@[simp, grind =] theorem kimDegBell_zero (lam : R) : kimDegBell lam 0 = 1 := by
  simp [kimDegBell_def]
@[simp, grind =] theorem kimDegBell_one (lam : R) : kimDegBell lam 1 = 1 := by
  simp [kimDegBell_def]
/-- At $\lambda = 0$, the degenerate Bell number $\phi_{n, 0}$ specializes to the classical Bell
number `Nat.bell n`. -/
@[simp] theorem kimDegBell_zero_left (n : ℕ) : kimDegBell (0 : R) n = (Nat.bell n : R) := by
  rw [kimDegBell_eq_sum, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]; simp

end KimDegBell
end Ring

/-- Ring homomorphisms preserve `Ring.kimDegBellPoly`. -/
theorem RingHom.map_kimDegBellPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam x : R) (n : ℕ) :
    f (Ring.kimDegBellPoly lam x n) = Ring.kimDegBellPoly (f lam) (f x) n := by
  simp [Ring.kimDegBellPoly_eq_sum, RingHom.map_kimDegStirlingSecond]
/-- Ring homomorphisms preserve `Ring.kimDegBell`. -/
theorem RingHom.map_kimDegBell {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    f (Ring.kimDegBell lam n) = Ring.kimDegBell (f lam) n := by
  simp [Ring.kimDegBell_def, RingHom.map_kimDegBellPoly]

/-! ### Generalized degenerate Laguerre rational expressions -/

namespace Ring

section KimDegGenLaguerre

variable {K : Type*} [Field K] [CharZero K]

/-- The generalized degenerate Laguerre rational expression
$L_{n, \lambda}^{(\alpha)}(x) = \sum_{k=0}^{n} \binom{n + \alpha}{n - k} (-1)^k
\langle 1 \rangle_{k, \lambda} \frac{1}{k!} \left(\frac{x}{1 + \lambda x}\right)^k$ over a
characteristic-zero field $K$. -/
noncomputable def kimDegGenLaguerre (lam α x : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1),
    Ring.choose ((n : K) + α) (n - k) * (-1 : K) ^ k * Ring.kimDegAscFactorial lam 1 k *
      (1 / (k.factorial : K)) * (x / (1 + lam * x)) ^ k

/-- Unfolding identity for `Ring.kimDegGenLaguerre`. -/
theorem kimDegGenLaguerre_def (lam α x : K) (n : ℕ) :
    kimDegGenLaguerre lam α x n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose ((n : K) + α) (n - k) * (-1 : K) ^ k * Ring.kimDegAscFactorial lam 1 k *
          (1 / (k.factorial : K)) * (x / (1 + lam * x)) ^ k := rfl

@[simp, grind =] theorem kimDegGenLaguerre_zero (lam α x : K) :
    kimDegGenLaguerre lam α x 0 = 1 := by simp [kimDegGenLaguerre_def]

/-- Order-$1$ evaluation $L_{1, \lambda}^{(\alpha)}(x) = \alpha + 1 - \frac{x}{1 + \lambda x}$ for
$1 + \lambda x \neq 0$. -/
theorem kimDegGenLaguerre_one {lam x : K} (α : K) (hden : 1 + lam * x ≠ 0) :
    kimDegGenLaguerre lam α x 1 = α + 1 - x / (1 + lam * x) := by
  apply mul_right_cancel₀ hden
  rw [kimDegGenLaguerre_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    kimDegAscFactorial_zero, kimDegAscFactorial_one, Nat.factorial_zero, Nat.factorial_one,
    div_one, Ring.choose_one_right, Ring.choose_zero_right, add_mul, sub_mul, mul_assoc,
    div_mul_cancel₀ x hden]
  ring

/-- At $\lambda = 0$, $L_{n, 0}^{(\alpha)}(x)$ coincides with
`(Polynomial.genLaguerre K α n).eval x`. -/
@[simp, grind =] theorem kimDegGenLaguerre_zero_left (α x : K) (n : ℕ) :
    kimDegGenLaguerre (0 : K) α x n = (Polynomial.genLaguerre K α n).eval x := by
  rw [kimDegGenLaguerre_def, Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [kimDegAscFactorial_zero_left, one_pow, zero_mul, add_zero, div_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    add_comm (n : K) α]
  ring

/-- Field homomorphisms preserve `Ring.kimDegGenLaguerre`. -/
theorem map_kimDegGenLaguerre {L : Type*} [Field L] [CharZero L] (f : K →+* L) (lam α x : K)
    (n : ℕ) :
    f (kimDegGenLaguerre lam α x n) = kimDegGenLaguerre (f lam) (f α) (f x) n := by
  rw [kimDegGenLaguerre_def, kimDegGenLaguerre_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_div₀, map_pow, map_add, map_neg, map_one, map_natCast, Ring.map_choose,
    RingHom.map_kimDegAscFactorial]

end KimDegGenLaguerre

end Ring

/-! ### Real degenerate logarithm -/

namespace Real

/-- The real degenerate logarithm $\log_\lambda u = \frac{u^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log_0 u = \log u$. -/
noncomputable def kimDegLog (lam u : ℝ) : ℝ :=
  if lam = 0 then Real.log u else (u ^ lam - 1) / lam

/-- Unfolding identity for `Real.kimDegLog`. -/
theorem kimDegLog_def (lam u : ℝ) :
    Real.kimDegLog lam u = if lam = 0 then Real.log u else (u ^ lam - 1) / lam := rfl
@[simp, grind =] theorem kimDegLog_zero_left (u : ℝ) : Real.kimDegLog 0 u = Real.log u := by
  simp [kimDegLog_def]
/-- Formula $\log_\lambda u = \frac{u^\lambda - 1}{\lambda}$ for $\lambda \neq 0$. -/
theorem kimDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    Real.kimDegLog lam u = (u ^ lam - 1) / lam := by rw [kimDegLog_def, ite_eq_right hlam]
@[simp, grind =] theorem kimDegLog_one (lam : ℝ) : Real.kimDegLog lam 1 = 0 := by
  by_cases h : lam = 0 <;> simp [kimDegLog_def, h]

/-- Left compositional inverse $\log_\lambda(e_\lambda(t)) = t$ on $\{1 + \lambda t > 0\}$. -/
theorem kimDegLog_degenerateExp_one {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    Real.kimDegLog lam (Real.degenerateExp lam 1 t) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · rw [Real.degenerateExp_of_ne_zero hlam, kimDegLog_of_ne_zero hlam,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hlam, Real.rpow_one, add_sub_cancel_left,
      mul_div_cancel_left₀ t hlam]

/-- Right compositional inverse $e_\lambda(\log_\lambda u) = u$ for $u > 0$. -/
theorem degenerateExp_one_kimDegLog {lam u : ℝ} (hu : 0 < u) :
    Real.degenerateExp lam 1 (Real.kimDegLog lam u) = u := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using Real.exp_log hu
  · rw [kimDegLog_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      mul_div_cancel₀ _ hlam, add_sub_cancel, ← Real.rpow_mul hu.le, mul_one_div_cancel hlam,
      Real.rpow_one]

/-- Reciprocal-argument identity $\log_\lambda(u^{-1}) = -\log_{-\lambda} u$ for $u > 0$. -/
theorem kimDegLog_inv {lam u : ℝ} (hu : 0 < u) :
    Real.kimDegLog lam u⁻¹ = -Real.kimDegLog (-lam) u := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hnlam : -lam ≠ 0 := neg_ne_zero.mpr hlam
    rw [kimDegLog_of_ne_zero hlam, kimDegLog_of_ne_zero hnlam, Real.inv_rpow hu.le,
      Real.rpow_neg hu.le, div_neg, neg_neg]

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda u = \log u$ for $u > 0$. -/
theorem tendsto_kimDegLog_zero {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun lam ↦ Real.kimDegLog lam u) (𝓝 0) (𝓝 (Real.log u)) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ u ^ lam) (Real.log u) 0 := by
    have heq : (fun lam : ℝ ↦ u ^ lam) = fun lam : ℝ ↦ Real.exp (lam * Real.log u) := by
      ext lam; rw [Real.rpow_def_of_pos hu, mul_comm]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log u)).exp
  have hwithin :
      Filter.Tendsto (fun lam ↦ Real.kimDegLog lam u) (𝓝[≠] 0) (𝓝 (Real.log u)) := by
    refine hderiv.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    rw [kimDegLog_of_ne_zero hne, zero_add, Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [kimDegLog_zero_left] using tendsto_pure_nhds (fun lam : ℝ ↦ Real.kimDegLog lam u) 0

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ whenever
$1 + t > 0$. -/
theorem tendsto_kimDegLog_one_add_zero {t : ℝ} (ht : 0 < 1 + t) :
    Filter.Tendsto (fun lam ↦ Real.kimDegLog lam (1 + t)) (𝓝 0) (𝓝 (Real.log (1 + t))) :=
  tendsto_kimDegLog_zero ht

/-- Shifted convergent Taylor series
$\sum_{n=0}^{\infty} \lambda^n (1)_{n + 1, 1 / \lambda} \frac{t^{n + 1}}{(n + 1)!} =
\log_\lambda(1 + t)$ for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_kimDegLog_one_add_succ {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.kimDegLog lam (1 + t)) := by
  have hexp :
      HasSum (fun k : ℕ ↦ degenerateDescFactorial 1 lam k * (t ^ k / (k.factorial : ℝ)))
        ((1 + t) ^ lam) := by
    simpa [Real.degenerateExp_of_ne_zero one_ne_zero] using
      Real.hasSum_degenerateExp (lam := 1) (x := lam) (t := t) (by simpa using ht)
  have hshift :
      HasSum
        (fun n : ℕ ↦
          degenerateDescFactorial 1 lam (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ)))
        ((1 + t) ^ lam - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  rw [kimDegLog_of_ne_zero hlam]
  refine (hshift.div_const lam).congr_fun fun n ↦ ?_
  have hscale :
      degenerateDescFactorial 1 lam (n + 1) =
        lam ^ (n + 1) * degenerateDescFactorial (1 / lam) 1 (n + 1) := by
    rw [pow_mul_degenerateDescFactorial, mul_one_div_cancel hlam, mul_one]
  rw [hscale, pow_succ lam n]
  field_simp [hlam]

/-- Convergent Taylor series
$\sum_{n=1}^{\infty} \lambda^{n - 1} (1)_{n, 1 / \lambda} \frac{t^n}{n!} = \log_\lambda(1 + t)$
(indexed over $\mathbb{N}$ with zero $0$-th term) for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_kimDegLog_one_add {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        if n = 0 then 0
        else lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n * (t ^ n / (n.factorial : ℝ)))
      (Real.kimDegLog lam (1 + t)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [Finset.sum_range_one] using hasSum_kimDegLog_one_add_succ hlam ht

/-- Shifted `tsum` formula
$\log_\lambda(1 + t) = \sum_{n=0}^{\infty} \lambda^n (1)_{n + 1, 1 / \lambda}
\frac{t^{n + 1}}{(n + 1)!}$ for $\lambda \neq 0$ and $|t| < 1$. -/
theorem tsum_kimDegLog_one_add_succ {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    Real.kimDegLog lam (1 + t) =
      ∑' n : ℕ,
        lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) *
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
  (hasSum_kimDegLog_one_add_succ hlam ht).tsum_eq.symm

/-- `tsum` formula
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \lambda^{n - 1} (1)_{n, 1 / \lambda} \frac{t^n}{n!}$
for $\lambda \neq 0$ and $|t| < 1$. -/
theorem tsum_kimDegLog_one_add {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    Real.kimDegLog lam (1 + t) =
      ∑' n : ℕ,
        if n = 0 then 0
        else lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_kimDegLog_one_add hlam ht).tsum_eq.symm

end Real

end Papers.arxiv_2201_07431
