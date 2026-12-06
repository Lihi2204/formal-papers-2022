module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "On the Irreducibility of
   the Krawtchouck Polynomials", arXiv:2212.07539, https://arxiv.org/abs/2212.07539. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07539.Defs

/-!
# Binary Krawtchouk Polynomials: Jacobi Identity, Shifted Parity, and Underlying Polynomials

This module formalizes the Jacobi polynomial identity, the even/odd parity of the shifted binary
Krawtchouk polynomials `K_n^{(t)}(x + t / 2)`, and the associated degree-`m` underlying
polynomials `K_m^{(δ, t)}(x)` (`n = 2m + δ`), proved under standard Lean axioms.

## Main declarations

* `krawtchoukEval_two_eq_jacobiEval`, `binaryKrawtchouk_eq_jacobi`: the Vandermonde-type
  symmetric binomial expansion of `K_n^{(t)}(x)` and the Jacobi specialization identity
  `K_n^{(t)}(x) = 2^n P_n^{(t - x - n, x - n)}(0)`.
* `eval_binaryKrawtchouk_neg_add_half`, `comp_binaryKrawtchouk_neg_X_add_half`,
  `coeff_binaryKrawtchouk_comp_add_half_eq_zero`: Lemma 2.0.1 establishing that
  `K_n^{(t)}(x + t / 2)` is an even polynomial when `n` is even and an odd polynomial when `n`
  is odd.
* `underlyingKrawtchouk`, `underlyingKrawtchouk_def`, `X_pow_mul_underlyingKrawtchouk_comp_sq`,
  `underlyingKrawtchouk_zero_comp_sq`, `X_mul_underlyingKrawtchouk_one_comp_sq`,
  `underlyingKrawtchouk_map`, `natDegree_underlyingKrawtchouk`, `underlyingKrawtchouk_ne_zero`,
  `leadingCoeff_underlyingKrawtchouk`, `coeff_zero_underlyingKrawtchouk_zero`: the underlying
  even/odd polynomials `K_m^{(δ, t)}(x)` and their structural properties.

## Source correspondence

Formalizes Sections 1.1, 1.2, and 2 of John Cullinan, *"On the Irreducibility of the Krawtchouck
Polynomials"* (`arXiv:2212.07539v1`, `main.tex`):
* Unnumbered Jacobi relation `K_n^{(t)}(x) = 2^n P_n^{(t - x - n, x - n)}(0)` (lines 213–215):
  `krawtchoukEval_two_eq_jacobiEval` and `binaryKrawtchouk_eq_jacobi`.
* Equations `(1.2.4)`–`(1.2.5)` (`\label{underlying}`, lines 331–334): `underlyingKrawtchouk`,
  `underlyingKrawtchouk_zero_comp_sq`, `X_mul_underlyingKrawtchouk_one_comp_sq`, and
  `X_pow_mul_underlyingKrawtchouk_comp_sq`.
* Lemma `2.0.1` (`\label{evenoddlem}`, lines 366–418): `eval_binaryKrawtchouk_neg_add_half`,
  `comp_binaryKrawtchouk_neg_X_add_half`, and `coeff_binaryKrawtchouk_comp_add_half_eq_zero`.
-/

public section

namespace Papers.arxiv_2212_07539

open Finset Polynomial

attribute [local instance] TauCeti.moduleNNRat

/-! ### Jacobi Connection and Shifted Parity -/

/-- Expression of the binary Krawtchouk sum in terms of `choose (t - x) (n - j)` and
`choose x j` over any commutative binomial ring. -/
theorem krawtchoukEval_two_eq_jacobiEval {R : Type*} [CommRing R] [BinomialRing R]
    (n : ℕ) (t x : R) :
    krawtchoukEval 2 n t x = ∑ j ∈ Finset.range (n + 1),
      (-1 : R) ^ j * Ring.choose (t - x) (n - j) * Ring.choose x j := by
  rw [krawtchoukEval_def]
  have hcv : ∀ j : ℕ, Ring.choose (t - (j : R)) (n - j) =
      ∑ ab ∈ Finset.antidiagonal (n - j),
        Ring.choose (t - x) ab.1 * Ring.choose (x - (j : R)) ab.2 := by
    intro j
    rw [show t - (j : R) = (t - x) + (x - (j : R)) by ring]
    exact Ring.add_choose_eq (n - j) (Commute.all _ _)
  have h21 : (2 - 1 : R) = 1 := by ring
  simp_rw [h21, one_pow, mul_one]
  have hsum_cv : ∀ j ∈ Finset.range (n + 1),
      (-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) * Ring.choose x j =
      ∑ ab ∈ Finset.antidiagonal (n - j),
        (-2 : R) ^ j * (Ring.choose (t - x) ab.1 * Ring.choose (x - (j : R)) ab.2) *
          Ring.choose x j := by
    intro j _
    rw [hcv j, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hsum_cv]
  rw [Finset.sum_sigma']
  have hprod : ∀ (j : ℕ) (ab : ℕ × ℕ),
      (-2 : R) ^ j * (Ring.choose (t - x) ab.1 * Ring.choose (x - (j : R)) ab.2) *
        Ring.choose x j =
      (-2 : R) ^ j * Ring.choose (t - x) ab.1 *
        ((Nat.choose (j + ab.2) j : ℕ) • Ring.choose x (j + ab.2)) := by
    intro j ab
    have hsc := Ring.choose_smul_choose x (Nat.le_add_right j ab.2)
    rw [Nat.add_sub_cancel_left] at hsc
    calc
      (-2 : R) ^ j * (Ring.choose (t - x) ab.1 * Ring.choose (x - (j : R)) ab.2) *
          Ring.choose x j
        = (-2 : R) ^ j * Ring.choose (t - x) ab.1 *
            (Ring.choose x j * Ring.choose (x - (j : R)) ab.2) := by ring
      _ = (-2 : R) ^ j * Ring.choose (t - x) ab.1 *
            ((Nat.choose (j + ab.2) j : ℕ) • Ring.choose x (j + ab.2)) := by rw [hsc]
  have hsigma : ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.antidiagonal (n - j)),
      (-2 : R) ^ p.1 * (Ring.choose (t - x) p.2.1 * Ring.choose (x - (p.1 : R)) p.2.2) *
        Ring.choose x p.1 =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.antidiagonal (n - j)),
        (-2 : R) ^ p.1 * Ring.choose (t - x) p.2.1 *
          ((Nat.choose (p.1 + p.2.2) p.1 : ℕ) • Ring.choose x (p.1 + p.2.2)) :=
    Finset.sum_congr rfl fun p _ ↦ hprod p.1 p.2
  rw [hsigma]
  let S := (Finset.range (n + 1)).sigma (fun j ↦ Finset.antidiagonal (n - j))
  let T := (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (k + 1))
  have hbij : ∑ p ∈ S, (-2 : R) ^ p.1 * Ring.choose (t - x) p.2.1 *
      ((Nat.choose (p.1 + p.2.2) p.1 : ℕ) • Ring.choose x (p.1 + p.2.2)) =
      ∑ q ∈ T, (-2 : R) ^ q.2 * Ring.choose (t - x) (n - q.1) *
        ((Nat.choose q.1 q.2 : ℕ) • Ring.choose x q.1) := by
    refine Finset.sum_nbij'
      (fun p ↦ ⟨p.1 + p.2.2, p.1⟩)
      (fun q ↦ ⟨q.2, (n - q.1, q.1 - q.2)⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, ⟨a, b⟩⟩ hp
      dsimp only [S, T] at hp ⊢
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only at hp ⊢
      omega
    · rintro ⟨k, j⟩ hq
      dsimp only [S, T] at hq ⊢
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      dsimp only at hq ⊢
      omega
    · rintro ⟨j, ⟨a, b⟩⟩ hp
      dsimp only [S] at hp ⊢
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      dsimp only at hp
      rw [show n - (j + b) = a by omega, show j + b - j = b by omega]
    · rintro ⟨k, j⟩ hq
      dsimp only [T] at hq ⊢
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
      dsimp only at hq
      rw [show j + (k - j) = k by omega]
    · rintro ⟨j, ⟨a, b⟩⟩ hp
      dsimp only [S] at hp ⊢
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      dsimp only at hp ⊢
      have ha : n - (j + b) = a := by omega
      rw [ha]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbin : ∑ j ∈ Finset.range (k + 1), (-2 : R) ^ j * ((Nat.choose k j : ℕ) : R) =
      (-1 : R) ^ k := by
    have hpow := add_pow (-2 : R) 1 k
    simp only [one_pow, mul_one] at hpow
    rw [show (-2 + 1 : R) = -1 by ring] at hpow
    exact hpow.symm
  calc
    ∑ j ∈ Finset.range (k + 1), (-2 : R) ^ j * Ring.choose (t - x) (n - k) *
        ((Nat.choose k j : ℕ) • Ring.choose x k)
      = Ring.choose (t - x) (n - k) * Ring.choose x k *
          ∑ j ∈ Finset.range (k + 1), (-2 : R) ^ j * ((Nat.choose k j : ℕ) : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [nsmul_eq_mul]
        ring
    _ = (-1 : R) ^ k * Ring.choose (t - x) (n - k) * Ring.choose x k := by
        rw [hbin]
        ring

/-- Connection between binary Krawtchouk polynomials and Jacobi polynomials:
`K_n^{(t)}(x) = 2^n P_n^{(t - x - n, x - n)}(0)`. -/
theorem binaryKrawtchouk_eq_jacobi {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (t x : R) :
    (binaryKrawtchouk n t).eval x =
      (2 : R) ^ n * jacobiEval n (t - x - (n : R)) (x - (n : R)) 0 := by
  rw [eval_binaryKrawtchouk, krawtchoukEval_two_eq_jacobiEval, jacobiEval_def, Finset.mul_sum]
  have htwo : (2 : R) * algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow2 : (2 : R) ^ n = (2 : R) ^ j * (2 : R) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  have h1 : (2 : R) ^ j * ((0 - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j = (-1 : R) ^ j := by
    calc
      (2 : R) ^ j * ((0 - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j
        = (-(2 * algebraMap ℚ R (2 : ℚ)⁻¹)) ^ j := by
          rw [← mul_pow]
          congr 1
          ring
      _ = (-1 : R) ^ j := by rw [htwo]
  have h2 : (2 : R) ^ (n - j) * ((0 + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j) = 1 := by
    calc
      (2 : R) ^ (n - j) * ((0 + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j)
        = (2 * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j) := by
          rw [← mul_pow]
          congr 1
          ring
      _ = 1 := by rw [htwo, one_pow]
  calc
    (-1 : R) ^ j * Ring.choose (t - x) (n - j) * Ring.choose x j
      = ((-1 : R) ^ j) * Ring.choose (t - x) (n - j) * Ring.choose x j * 1 := by ring
    _ = ((2 : R) ^ j * ((0 - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j) *
          Ring.choose ((n : R) + (t - x - (n : R))) (n - j) *
          Ring.choose ((n : R) + (x - (n : R))) j *
          ((2 : R) ^ (n - j) * ((0 + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j)) := by
        rw [h1, h2, add_sub_cancel, add_sub_cancel]
    _ = (2 : R) ^ n * (Ring.choose ((n : R) + (t - x - (n : R))) (n - j) *
          Ring.choose ((n : R) + (x - (n : R))) j *
          ((0 - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j *
          ((0 + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j)) := by
        rw [hpow2]
        ring

/-- Pointwise parity of the shifted binary Krawtchouk polynomial:
`K_n^{(t)}(-u + t / 2) = (-1)^n K_n^{(t)}(u + t / 2)`. -/
theorem eval_binaryKrawtchouk_neg_add_half {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t u : R) :
    (binaryKrawtchouk n t).eval (-u + t * algebraMap ℚ R (2 : ℚ)⁻¹) =
      (-1 : R) ^ n * (binaryKrawtchouk n t).eval (u + t * algebraMap ℚ R (2 : ℚ)⁻¹) := by
  let x : R := u + t * algebraMap ℚ R (2 : ℚ)⁻¹
  have htx : t - x = -u + t * algebraMap ℚ R (2 : ℚ)⁻¹ := by
    have hhalf : algebraMap ℚ R (2 : ℚ)⁻¹ + algebraMap ℚ R (2 : ℚ)⁻¹ = 1 := by
      rw [← map_add, show (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 by norm_num, map_one]
    calc
      t - (u + t * algebraMap ℚ R (2 : ℚ)⁻¹)
        = -u + t * (1 - algebraMap ℚ R (2 : ℚ)⁻¹) := by ring
      _ = -u + t * algebraMap ℚ R (2 : ℚ)⁻¹ := by rw [← hhalf, add_sub_cancel_right]
  rw [← htx, eval_binaryKrawtchouk, krawtchoukEval_two_eq_jacobiEval,
    eval_binaryKrawtchouk, krawtchoukEval_two_eq_jacobiEval, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n - (n - j) = j := Nat.sub_sub_self hjn
  have hpow : (-1 : R) ^ (n - j) = (-1 : R) ^ n * (-1 : R) ^ j := by
    calc
      (-1 : R) ^ (n - j) = (-1 : R) ^ (n - j) * ((-1 : R) ^ j * (-1 : R) ^ j) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = ((-1 : R) ^ (n - j) * (-1 : R) ^ j) * (-1 : R) ^ j := by ring
      _ = (-1 : R) ^ n * (-1 : R) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  rw [hsub1, sub_sub_cancel, hsub, hpow]
  ring

/-- Polynomial parity identity for the shifted binary Krawtchouk polynomial:
`K_n^{(t)}(-X + t / 2) = (-1)^n K_n^{(t)}(X + t / 2)`. -/
theorem comp_binaryKrawtchouk_neg_X_add_half {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) :
    ((binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))).comp (-X) =
      C ((-1 : R) ^ n) *
        ((binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))) := by
  have hpoly : ((binaryKrawtchouk n (Polynomial.X : ℚ[X])).comp
      (X + C ((Polynomial.X : ℚ[X]) * algebraMap ℚ ℚ[X] (2 : ℚ)⁻¹))).comp (-X) =
      C ((-1 : ℚ[X]) ^ n) * ((binaryKrawtchouk n (Polynomial.X : ℚ[X])).comp
        (X + C ((Polynomial.X : ℚ[X]) * algebraMap ℚ ℚ[X] (2 : ℚ)⁻¹))) := by
    refine Polynomial.funext fun u ↦ ?_
    simp only [eval_comp, eval_neg, eval_X, eval_add, eval_C, eval_mul]
    exact eval_binaryKrawtchouk_neg_add_half n Polynomial.X u
  let φ : ℚ[X] →+* R := (Polynomial.aeval t).toRingHom
  have hφX : φ Polynomial.X = t := Polynomial.aeval_X t
  have h1 : ((binaryKrawtchouk n (Polynomial.X : ℚ[X])).comp
      (X + C ((Polynomial.X : ℚ[X]) * algebraMap ℚ ℚ[X] (2 : ℚ)⁻¹))).map φ =
      (binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹)) := by
    rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C, binaryKrawtchouk_map φ, hφX,
      _root_.map_mul, RingHom.map_rat_algebraMap, hφX]
  have hmap := congrArg (Polynomial.map φ) hpoly
  rw [Polynomial.map_comp, Polynomial.map_neg, map_X, h1, Polynomial.map_mul, map_C,
    _root_.map_pow, _root_.map_neg, _root_.map_one, h1] at hmap
  exact hmap

/-- Coefficients of `K_n^{(t)}(X + t / 2)` whose index parity differs from `n` vanish. -/
theorem coeff_binaryKrawtchouk_comp_add_half_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) {k : ℕ} (hk : k % 2 ≠ n % 2) :
    ((binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))).coeff k = 0 := by
  let P : R[X] := (binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))
  have hcomp : P.comp (-X) = C ((-1 : R) ^ n) * P :=
    comp_binaryKrawtchouk_neg_X_add_half n t
  have hcoeff_neg : (P.comp (-X)).coeff k = (-1 : R) ^ k * P.coeff k := by
    have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
    rw [comp_eq_sum_left, Polynomial.sum_def, Finset.sum_subset hsub
      (fun i _ hi ↦ by rw [notMem_support_iff.mp hi, map_zero, zero_mul])]
    have hnegX : ∀ i : ℕ, (-X : R[X]) ^ i = C ((-1 : R) ^ i) * X ^ i := by
      intro i
      rw [show (-X : R[X]) = C (-1 : R) * X by rw [map_neg, map_one, neg_one_mul],
        mul_pow, ← C_pow]
    simp_rw [hnegX]
    rw [finsetSum_coeff]
    have hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
        (C (P.coeff i) * (C ((-1 : R) ^ i) * X ^ i)).coeff k =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          (if i = k then (-1 : R) ^ k * P.coeff k else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
      rcases eq_or_ne i k with rfl | hik
      · simp [mul_comm]
      · simp [hik, Ne.symm hik]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hkdeg
    · rfl
    · rw [Finset.mem_range, not_lt] at hkdeg
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hkdeg), mul_zero]
  have hcoeff := congrArg (fun q : R[X] ↦ q.coeff k) hcomp
  rw [hcoeff_neg, coeff_C_mul] at hcoeff
  have hpow_mod : ∀ m : ℕ, (-1 : R) ^ m = (-1 : R) ^ (m % 2) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow_mod k, hpow_mod n] at hcoeff
  have h2c : (2 : R) * P.coeff k = 0 := by
    have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hk2 with hk0 | hk1 <;> rcases hn2 with hn0 | hn1
    · exact absurd (hk0.trans hn0.symm) hk
    · rw [hk0, hn1, pow_zero, pow_one, one_mul, neg_one_mul] at hcoeff
      calc
        (2 : R) * P.coeff k = P.coeff k - (-P.coeff k) := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff
    · rw [hk1, hn0, pow_zero, pow_one, one_mul, neg_one_mul] at hcoeff
      calc
        (2 : R) * P.coeff k = P.coeff k - (-P.coeff k) := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff.symm
    · exact absurd (hk1.trans hn1.symm) hk
  have hhalf : algebraMap ℚ R (2 : ℚ)⁻¹ * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  calc
    P.coeff k = (algebraMap ℚ R (2 : ℚ)⁻¹ * (2 : R)) * P.coeff k := by rw [hhalf, one_mul]
    _ = algebraMap ℚ R (2 : ℚ)⁻¹ * ((2 : R) * P.coeff k) := by ring
    _ = 0 := by rw [h2c, mul_zero]

/-! ### Underlying Even and Odd Polynomials -/

/-- The underlying even (`δ = 0`) or odd (`δ = 1`) polynomial `K_m^{(δ, t)}(x)` associated
to the shifted binary Krawtchouk polynomial `K_{2m + δ}^{(t)}(x + t / 2)`. -/
noncomputable def underlyingKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (δ : Fin 2) (t : R) : R[X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (((binaryKrawtchouk (2 * m + δ.val) t).comp
      (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))).coeff (2 * j + δ.val)) * X ^ j

/-- Definitional expansion of `underlyingKrawtchouk`. -/
theorem underlyingKrawtchouk_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (δ : Fin 2) (t : R) :
    underlyingKrawtchouk m δ t = ∑ j ∈ Finset.range (m + 1),
      C (((binaryKrawtchouk (2 * m + δ.val) t).comp
        (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))).coeff (2 * j + δ.val)) * X ^ j := by
  rfl

/-- Coefficient `j` (`j ≤ m`) of `underlyingKrawtchouk m δ t`. -/
theorem coeff_underlyingKrawtchouk_of_le {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (δ : Fin 2) (t : R) {j : ℕ} (hj : j ≤ m) :
    (underlyingKrawtchouk m δ t).coeff j =
      ((binaryKrawtchouk (2 * m + δ.val) t).comp
        (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))).coeff (2 * j + δ.val) := by
  rw [underlyingKrawtchouk_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp_rw [eq_comm (a := j)]
  rw [Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim)]

/-- Constant term of the even-parity underlying polynomial `K_m^{(0, t)}(x)` equals
`K_{2m}^{(t)}(t / 2)`. -/
@[simp]
theorem coeff_zero_underlyingKrawtchouk_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (t : R) :
    (underlyingKrawtchouk m 0 t).coeff 0 =
      (binaryKrawtchouk (2 * m) t).eval (t * algebraMap ℚ R (2 : ℚ)⁻¹) := by
  rw [coeff_underlyingKrawtchouk_of_le m 0 t (Nat.zero_le m)]
  simp only [Fin.val_zero, mul_zero, add_zero, coeff_zero_eq_eval_zero, eval_comp, eval_add,
    eval_X, eval_C, zero_add]

private theorem natDegree_comp_X_add_C {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (hp : p.leadingCoeff ≠ 0) (c : R) :
    (p.comp (X + C c)).natDegree = p.natDegree := by
  have hlead : p.leadingCoeff * (X + C c).leadingCoeff ^ p.natDegree ≠ 0 := by
    simpa [leadingCoeff_X_add_C] using hp
  rw [natDegree_comp_eq_of_mul_ne_zero hlead, natDegree_X_add_C, mul_one]

private theorem coeff_comp_X_add_C_top {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (c : R) :
    (p.comp (X + C c)).coeff p.natDegree = p.leadingCoeff := by
  have hdeg : (X + C c).natDegree ≠ 0 := by
    rw [natDegree_X_add_C]
    exact one_ne_zero
  have h := coeff_comp_degree_mul_degree (p := p) (q := X + C c) hdeg
  simpa [natDegree_X_add_C, leadingCoeff_X_add_C] using h

/-- Master polynomial identity relating `underlyingKrawtchouk m δ t` evaluated at `X^2` to the
shifted binary Krawtchouk polynomial `K_{2m + δ}^{(t)}(X + t / 2)`. -/
theorem X_pow_mul_underlyingKrawtchouk_comp_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (δ : Fin 2) (t : R) :
    X ^ δ.val * (underlyingKrawtchouk m δ t).comp (X ^ 2) =
      (binaryKrawtchouk (2 * m + δ.val) t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let n : ℕ := 2 * m + δ.val
  let P : R[X] := (binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))
  have hlead_ne : (binaryKrawtchouk n t).leadingCoeff ≠ 0 :=
    (isUnit_leadingCoeff_binaryKrawtchouk n t).ne_zero
  have hP_deg : P.natDegree = n := by
    rw [natDegree_comp_X_add_C _ hlead_ne, natDegree_binaryKrawtchouk]
  rw [underlyingKrawtchouk_def, Polynomial.sum_comp, mul_sum]
  have hP_sum : P = ∑ k ∈ Finset.range (n + 1), C (P.coeff k) * X ^ k := by
    conv_lhs => rw [P.as_sum_range, hP_deg]
    simp only [← C_mul_X_pow_eq_monomial]
  change _ = P
  rw [hP_sum]
  have hinj : Set.InjOn (fun j : ℕ ↦ 2 * j + δ.val) (Finset.range (m + 1)) := by
    intro j₁ _ j₂ _ h
    dsimp at h
    omega
  refine Finset.sum_of_injOn (fun j ↦ 2 * j + δ.val) hinj ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj ⊢
    have hδ : δ.val < 2 := δ.isLt
    dsimp only [n]
    omega
  · intro k hk hnot
    rw [Finset.mem_range] at hk
    have hmod : k % 2 ≠ n % 2 := by
      intro hmod
      apply hnot
      refine ⟨k / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
      · have hδ : δ.val < 2 := δ.isLt
        dsimp only [n] at hk
        omega
      · have hδ : δ.val < 2 := δ.isLt
        dsimp only [n] at hmod ⊢
        omega
    rw [coeff_binaryKrawtchouk_comp_add_half_eq_zero n t hmod, map_zero, zero_mul]
  · intro j _
    rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, ← pow_mul, ← mul_assoc,
      mul_comm (X ^ δ.val), mul_assoc, ← pow_add, show δ.val + 2 * j = 2 * j + δ.val by omega]

/-- Even parity specialization: `K_m^{(0, t)}(X^2) = K_{2m}^{(t)}(X + t / 2)`. -/
theorem underlyingKrawtchouk_zero_comp_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (t : R) :
    (underlyingKrawtchouk m 0 t).comp (X ^ 2) =
      (binaryKrawtchouk (2 * m) t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹)) := by
  have h := X_pow_mul_underlyingKrawtchouk_comp_sq m 0 t
  rw [Fin.val_zero, pow_zero, one_mul, add_zero] at h
  exact h

/-- Odd parity specialization: `X * K_m^{(1, t)}(X^2) = K_{2m + 1}^{(t)}(X + t / 2)`. -/
theorem X_mul_underlyingKrawtchouk_one_comp_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (t : R) :
    X * (underlyingKrawtchouk m 1 t).comp (X ^ 2) =
      (binaryKrawtchouk (2 * m + 1) t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹)) := by
  have h := X_pow_mul_underlyingKrawtchouk_comp_sq m 1 t
  rw [Fin.val_one, pow_one] at h
  exact h

/-- `underlyingKrawtchouk` commutes with ring homomorphisms between commutative `ℚ`-algebras. -/
theorem underlyingKrawtchouk_map {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (m : ℕ) (δ : Fin 2) (t : R) :
    (underlyingKrawtchouk m δ t).map f = underlyingKrawtchouk m δ (f t) := by
  rw [underlyingKrawtchouk_def, underlyingKrawtchouk_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
  congr 1
  rw [map_C]
  congr 1
  rw [← coeff_map, Polynomial.map_comp, Polynomial.map_add, map_X, map_C,
    binaryKrawtchouk_map f, _root_.map_mul, RingHom.map_rat_algebraMap]

private theorem degree_underlyingKrawtchouk_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (m : ℕ) (δ : Fin 2) (t : R) :
    (underlyingKrawtchouk m δ t).degree = (m : WithBot ℕ) := by
  let n : ℕ := 2 * m + δ.val
  let P : R[X] := (binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))
  have hP_lead : P.coeff n = (-2 : R) ^ n * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ := by
    have hdeg := natDegree_binaryKrawtchouk n t
    have htop := coeff_comp_X_add_C_top (binaryKrawtchouk n t) (t * algebraMap ℚ R (2 : ℚ)⁻¹)
    rw [hdeg, leadingCoeff_binaryKrawtchouk] at htop
    exact htop
  have htop_ne : P.coeff n ≠ 0 := by
    have hunit := isUnit_leadingCoeff_binaryKrawtchouk n t
    rw [leadingCoeff_binaryKrawtchouk] at hunit
    rw [hP_lead]
    exact hunit.ne_zero
  rw [underlyingKrawtchouk_def, Finset.sum_range_succ]
  have htop_deg : (C (P.coeff n) * X ^ m).degree = (m : WithBot ℕ) :=
    degree_C_mul_X_pow m htop_ne
  have hlt : (∑ j ∈ Finset.range m, C (P.coeff (2 * j + δ.val)) * X ^ j).degree <
      (m : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j hj ↦ ?_
    exact (degree_C_mul_X_pow_le j (P.coeff (2 * j + δ.val))).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  exact degree_add_eq_right_of_degree_lt (hlt.trans_eq htop_deg.symm) |>.trans htop_deg

/-- The underlying polynomial `underlyingKrawtchouk m δ t` has degree `m` over any nontrivial
commutative `ℚ`-algebra. -/
@[simp]
theorem natDegree_underlyingKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (m : ℕ) (δ : Fin 2) (t : R) :
    (underlyingKrawtchouk m δ t).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_underlyingKrawtchouk_eq m δ t)

/-- The underlying polynomial `underlyingKrawtchouk m δ t` is nonzero over any nontrivial
commutative `ℚ`-algebra. -/
theorem underlyingKrawtchouk_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (m : ℕ) (δ : Fin 2) (t : R) :
    underlyingKrawtchouk m δ t ≠ 0 := by
  intro h0
  have hdeg := degree_underlyingKrawtchouk_eq m δ t
  rw [h0, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

/-- Leading coefficient of `underlyingKrawtchouk m δ t`. -/
theorem leadingCoeff_underlyingKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (m : ℕ) (δ : Fin 2) (t : R) :
    (underlyingKrawtchouk m δ t).leadingCoeff =
      (-2 : R) ^ (2 * m + δ.val) *
        algebraMap ℚ R ((2 * m + δ.val).factorial : ℚ)⁻¹ := by
  let n : ℕ := 2 * m + δ.val
  let P : R[X] := (binaryKrawtchouk n t).comp (X + C (t * algebraMap ℚ R (2 : ℚ)⁻¹))
  rw [leadingCoeff, natDegree_underlyingKrawtchouk, underlyingKrawtchouk_def,
    Finset.sum_range_succ, coeff_add]
  have hlow : (∑ j ∈ Finset.range m, C (P.coeff (2 * j + δ.val)) * X ^ j).coeff m = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j hj ↦ ?_
    exact (degree_C_mul_X_pow_le j (P.coeff (2 * j + δ.val))).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  change (∑ j ∈ Finset.range m, C (P.coeff (2 * j + δ.val)) * X ^ j).coeff m +
      (C (P.coeff n) * X ^ m).coeff m = _
  rw [hlow, zero_add, coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hdeg := natDegree_binaryKrawtchouk n t
  have htop := coeff_comp_X_add_C_top (binaryKrawtchouk n t) (t * algebraMap ℚ R (2 : ℚ)⁻¹)
  rw [hdeg, leadingCoeff_binaryKrawtchouk] at htop
  exact htop

end Papers.arxiv_2212_07539
