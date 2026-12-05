module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.Polynomial.Div

/-!
# Companion Matrices, Jordan Chains, and Companion-Jordan Blocks

This module formalizes the foundational matrix constructions and Jordan-chain identities of
Section 2 of Groenewald, Janse van Rensburg, Ran, Theron, and van
Straaten (`arXiv:2205.15682`):

- Row companion matrices `rowCompanion k g` associated to monic polynomials `g : R[X]`, bridged
  to `Matrix.kostantCompanion`, along with power vectors `powerVec`, formal derivative vectors
  `derivPowerVec`, and binomial Jordan-chain shift matrices `jordanChainShift`.
- Explicit Jordan-chain identities for `rowCompanion n (g ^ d)` at a root `λ₀` of `g`.
- Block upper-triangular companion-Jordan blocks `companionJordanBlock` and
  `companionJordanBlockFin`, and the polynomial-remainder reduction matrix `powerReductionMat`.

## Main declarations

- `rowCompanion`, `charpoly_rowCompanion`: row companion matrix and its characteristic polynomial.
- `powerVec`, `derivPowerVec`, `jordanChainShift`, `rowCompanion_mulVec_powerVec_of_root`,
  `rowCompanion_mulVec_jordanChainShift_of_dvd`: Jordan chains of companion matrices.
- `companionJordanBlock`, `companionJordanBlockFin`, `powerReductionMat`,
  `powerReductionMat_top_eq_one`, `powerReductionMat_mulVec_powerVec`: companion-Jordan blocks and
  polynomial-remainder reduction.

## Source correspondence

- `main.tex`, Section 2:
  - Companion matrix `C_g` (lines 133--143): `rowCompanion`, `charpoly_rowCompanion`.
  - Jordan chains of companion matrices: `powerVec`, `derivPowerVec`, `jordanChainShift`,
    `rowCompanion_mulVec_powerVec`, `rowCompanion_mulVec_derivPowerVec`,
    `factorial_smul_jordanChainShift_mulVec_powerVec`,
    `rowCompanion_mulVec_jordanChainShift_of_dvd`.
  - Companion-Jordan block and reduction matrix `W`
    (lines 248--260): `companionJordanBlock`, `companionJordanBlockFin`, `powerReductionMat`,
    `powerReductionMat_top_eq_one`, `powerReductionMat_mulVec_powerVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial

/-! ### 1. Row companion matrices and Jordan-chain shift operators -/

section CompanionAndChains

variable {R : Type*}

/-- The `k × k` row companion matrix associated to a polynomial `g : R[X]`, with `1` on the
superdiagonal (`i + 1 = j`), negated coefficients `-g.coeff j` along the bottom row (`i + 1 = k`),
and `0` elsewhere. -/
def rowCompanion [Ring R] (k : ℕ) (g : R[X]) : Matrix (Fin k) (Fin k) R :=
  Matrix.kostantCompanion fun i : Fin k ↦ g.coeff (k - 1 - i.val)

/-- Definitional expansion of `rowCompanion`. -/
theorem rowCompanion_def [Ring R] (k : ℕ) (g : R[X]) :
    rowCompanion k g = Matrix.kostantCompanion fun i : Fin k ↦ g.coeff (k - 1 - i.val) := rfl

/-- Entry formula for `rowCompanion k g`. -/
theorem rowCompanion_apply [Ring R] (k : ℕ) (g : R[X]) (i j : Fin k) :
    rowCompanion k g i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = k then -g.coeff j.val else 0 := by
  rw [rowCompanion_def, Matrix.kostantCompanion_apply]
  split_ifs with h1 h2
  · rfl
  · have hrev : k - 1 - (Fin.rev j).val = j.val := by
      rw [Fin.val_rev]
      omega
    rw [hrev]
  · rfl

@[simp, grind =]
theorem rowCompanion_apply_castSucc_succ [Ring R] {m : ℕ} (g : R[X]) (i : Fin m) :
    rowCompanion (m + 1) g i.castSucc i.succ = 1 := by
  simp [rowCompanion_apply]

@[simp, grind =]
theorem rowCompanion_apply_last [Ring R] {m : ℕ} (g : R[X]) (j : Fin (m + 1)) :
    rowCompanion (m + 1) g (Fin.last m) j = -g.coeff j.val := by
  rw [rowCompanion_apply]
  split_ifs with h1 h2
  · simp at h1
    omega
  · rfl
  · exact absurd rfl h2

theorem rowCompanion_apply_castSucc_of_ne [Ring R] {m : ℕ} (g : R[X]) {i : Fin m}
    {j : Fin (m + 1)} (hj : j ≠ i.succ) :
    rowCompanion (m + 1) g i.castSucc j = 0 := by
  rw [rowCompanion_apply]
  split_ifs with h1 h2
  · exact absurd (Fin.ext h1.symm) hj
  · simp at h2
    omega
  · rfl

/-- `rowCompanion` commutes with ring homomorphisms. -/
theorem rowCompanion_map {S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ) (g : R[X]) :
    (rowCompanion k g).map φ = rowCompanion k (g.map φ) := by
  ext i j
  rw [Matrix.map_apply, rowCompanion_apply, rowCompanion_apply]
  split_ifs with h1 h2
  · exact map_one φ
  · rw [map_neg, Polynomial.coeff_map]
  · exact map_zero φ

/-- The characteristic polynomial of `rowCompanion k g` equals `g` whenever `g` is monic of
degree `k`. -/
theorem charpoly_rowCompanion [CommRing R] {k : ℕ} {g : R[X]} (hg : g.Monic)
    (hdeg : g.natDegree = k) :
    (rowCompanion k g).charpoly = g := by
  rw [rowCompanion_def, Matrix.charpoly_kostantCompanion]
  have hsum : ∑ j : Fin k, C (g.coeff (k - 1 - (Fin.rev j).val)) * X ^ (j : ℕ) =
      ∑ j ∈ Finset.range k, C (g.coeff j) * X ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrev : k - 1 - (Fin.rev j).val = j.val := by rw [Fin.val_rev]; omega
    rw [hrev]
  rw [hsum, ← hdeg, ← hg.as_sum]

/-- The Vandermonde column vector `v_n(λ) = [1, λ, λ^2, ..., λ^(n-1)]ᵀ`. -/
def powerVec [Monoid R] (n : ℕ) (lam : R) : Fin n → R :=
  fun i ↦ lam ^ i.val

/-- Definitional expansion of `powerVec`. -/
theorem powerVec_def [Monoid R] (n : ℕ) (lam : R) :
    powerVec n lam = fun i : Fin n ↦ lam ^ i.val := rfl

@[simp, grind =]
theorem powerVec_apply [Monoid R] (n : ℕ) (lam : R) (i : Fin n) :
    powerVec n lam i = lam ^ i.val := rfl

/-- The `m`-th formal derivative vector `v_n^(m)(λ)` with `i`-th entry
`(i.descFactorial m) * λ^(i - m)`. -/
def derivPowerVec [Semiring R] (n m : ℕ) (lam : R) : Fin n → R :=
  fun i ↦ (Nat.descFactorial i.val m : R) * lam ^ (i.val - m)

/-- Definitional expansion of `derivPowerVec`. -/
theorem derivPowerVec_def [Semiring R] (n m : ℕ) (lam : R) :
    derivPowerVec n m lam = fun i : Fin n ↦ (Nat.descFactorial i.val m : R) * lam ^ (i.val - m) :=
  rfl

@[simp, grind =]
theorem derivPowerVec_apply [Semiring R] (n m : ℕ) (lam : R) (i : Fin n) :
    derivPowerVec n m lam i = (Nat.descFactorial i.val m : R) * lam ^ (i.val - m) := rfl

@[simp]
theorem derivPowerVec_zero [Semiring R] (n : ℕ) (lam : R) :
    derivPowerVec n 0 lam = powerVec n lam := by
  ext i
  simp [derivPowerVec_apply, powerVec_apply]

/-- The `n × n` Jordan-chain shift matrix `S_j` with `(r, c)` entry `Nat.choose r j` when
`r = c + j` and `0` otherwise (`S_0 = 1`). -/
def jordanChainShift [Semiring R] (n j : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r.val = c.val + j then (Nat.choose r.val j : R) else 0

/-- Definitional expansion of `jordanChainShift`. -/
theorem jordanChainShift_def [Semiring R] (n j : ℕ) :
    jordanChainShift n j =
      Matrix.of fun r c ↦ if r.val = c.val + j then (Nat.choose r.val j : R) else 0 := rfl

@[simp, grind =]
theorem jordanChainShift_apply [Semiring R] (n j : ℕ) (r c : Fin n) :
    jordanChainShift n j r c = if r.val = c.val + j then (Nat.choose r.val j : R) else 0 := rfl

@[simp]
theorem jordanChainShift_zero [Semiring R] (n : ℕ) :
    (jordanChainShift n 0 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext r c
  simp [jordanChainShift_apply, Matrix.one_apply, Fin.ext_iff]

/-- Action of `rowCompanion (m + 1) q` on `powerVec (m + 1) lam`:
`C_q *ᵥ v_{m+1}(λ) = λ • v_{m+1}(λ) - q(λ) • e_m` for monic `q` of degree `m + 1`. -/
theorem rowCompanion_mulVec_powerVec [CommRing R] {m : ℕ} {q : R[X]} (hq : q.Monic)
    (hdeg : q.natDegree = m + 1) (lam : R) :
    rowCompanion (m + 1) q *ᵥ powerVec (m + 1) lam =
      lam • powerVec (m + 1) lam - q.eval lam • Pi.single (Fin.last m) 1 := by
  ext i
  rw [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    powerVec_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Pi.single_eq_same, mul_one, Finset.sum_congr rfl fun j _ ↦ by
      rw [rowCompanion_apply_last, powerVec_apply, neg_mul]]
    have heval : q.eval lam =
        (∑ j : Fin (m + 1), q.coeff j.val * lam ^ j.val) + lam ^ (m + 1) := by
      conv_lhs => rw [hq.as_sum, hdeg]
      change (eval₂RingHom (RingHom.id R) lam) _ = _
      rw [map_add, map_sum]
      simp only [map_pow, map_mul, coe_eval₂RingHom, eval₂_X, eval₂_C, RingHom.id_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun x ↦ q.coeff x * lam ^ x) (m + 1), add_comm]
    rw [Finset.sum_neg_distrib, heval, Fin.val_last]
    ring
  | cast i =>
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), mul_zero, sub_zero,
      Finset.sum_eq_single i.succ]
    · rw [rowCompanion_apply_castSucc_succ, one_mul, powerVec_apply, Fin.val_succ,
        Fin.val_castSucc, pow_succ']
    · intro j _ hj
      rw [rowCompanion_apply_castSucc_of_ne q hj, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- When `q(λ₀) = 0` for monic `q` of degree `m + 1`, `powerVec (m + 1) λ₀` is an eigenvector of
`rowCompanion (m + 1) q` with eigenvalue `λ₀`. -/
theorem rowCompanion_mulVec_powerVec_of_root [CommRing R] {m : ℕ} {q : R[X]} (hq : q.Monic)
    (hdeg : q.natDegree = m + 1) {lam : R} (hroot : q.eval lam = 0) :
    rowCompanion (m + 1) q *ᵥ powerVec (m + 1) lam = lam • powerVec (m + 1) lam := by
  rw [rowCompanion_mulVec_powerVec hq hdeg lam, hroot, zero_smul, sub_zero]

private lemma descFactorial_succ_nat (a r : ℕ) :
    (a + 1).descFactorial (r + 1) = (r + 1) * a.descFactorial r + a.descFactorial (r + 1) := by
  by_cases hlt : a < r
  · rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt (by omega),
      Nat.descFactorial_of_lt (by omega)]
    ring
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have heq : (r + 1) + (a - r) = a + 1 := by omega
    calc
      (a + 1) * a.descFactorial r = ((r + 1) + (a - r)) * a.descFactorial r := by rw [heq]
      _ = (r + 1) * a.descFactorial r + (a - r) * a.descFactorial r := by ring

private lemma eval_iterate_derivative_monomial [CommRing R] (r j : ℕ) (lam : R) :
    (derivative^[r] (X ^ j : R[X])).eval lam =
      (Nat.descFactorial j r : R) * lam ^ (j - r) := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X]

private lemma eval_iterate_derivative_eq_sum [CommRing R] (q : R[X]) (r : ℕ) (lam : R) :
    (derivative^[r] q).eval lam =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * ((Nat.descFactorial j r : R) * lam ^ (j - r)) := by
  conv_lhs => rw [q.as_sum_range]
  rw [iterate_derivative_sum]
  change (eval₂RingHom (RingHom.id R) lam) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hC : monomial j (q.coeff j) = q.coeff j • (X : R[X]) ^ j := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
  rw [hC, iterate_derivative_smul]
  change eval lam (q.coeff j • (derivative^[r] (X ^ j : R[X]))) = _
  rw [eval_smul, smul_eq_mul, eval_iterate_derivative_monomial]

/-- Derivative identity for companion matrix action on `derivPowerVec`:
`C_q *ᵥ v_{m+1}^(r)(λ) = r • v_{m+1}^(r-1)(λ) + λ • v_{m+1}^(r)(λ) - q^(r)(λ) • e_m`. -/
theorem rowCompanion_mulVec_derivPowerVec [CommRing R] {m : ℕ} {q : R[X]} (hq : q.Monic)
    (hdeg : q.natDegree = m + 1) (r : ℕ) (lam : R) :
    rowCompanion (m + 1) q *ᵥ derivPowerVec (m + 1) r lam =
      (r : R) • derivPowerVec (m + 1) (r - 1) lam + lam • derivPowerVec (m + 1) r lam -
        (derivative^[r] q).eval lam • Pi.single (Fin.last m) 1 := by
  ext i
  rw [mulVec, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, derivPowerVec_apply, derivPowerVec_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Pi.single_eq_same, mul_one, Fin.val_last,
      Finset.sum_congr rfl fun j _ ↦ by rw [rowCompanion_apply_last, derivPowerVec_apply, neg_mul]]
    rw [Finset.sum_neg_distrib, eval_iterate_derivative_eq_sum q r lam, hdeg, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun x ↦ q.coeff x * ((Nat.descFactorial x r : R) * lam ^ (x - r))),
      show q.coeff (m + 1) = 1 by rw [← hdeg]; exact hq.coeff_natDegree, one_mul]
    cases r with
    | zero =>
      simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero,
        zero_mul, zero_add]
      ring
    | succ r =>
      have hdesc := descFactorial_succ_nat m r
      have hpow : m + 1 - (r + 1) = m - r := by omega
      rw [Nat.add_sub_cancel, hpow]
      by_cases hlt : m < r
      · rw [Nat.descFactorial_of_lt (by omega : m < r + 1), Nat.descFactorial_of_lt hlt,
          Nat.descFactorial_of_lt (by omega : m + 1 < r + 1)]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        ring
      · have hle : r ≤ m := Nat.not_lt.mp hlt
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hcast : ((r + k + 1).descFactorial (r + 1) : R) =
            ((r + 1 : ℕ) : R) * ((r + k).descFactorial r : R) +
              ((r + k).descFactorial (r + 1) : R) := by
          rw [hdesc, Nat.cast_add, Nat.cast_mul]
        rw [hcast, Nat.add_sub_cancel_left,
          show r + k - (r + 1) = k - 1 by omega]
        cases k with
        | zero =>
          rw [Nat.descFactorial_of_lt (by omega : r + 0 < r + 1)]
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
          ring
        | succ k =>
          rw [Nat.add_sub_cancel, pow_succ']
          simp only [Nat.cast_add, Nat.cast_one]
          ring
  | cast i =>
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), mul_zero, sub_zero,
      Finset.sum_eq_single i.succ]
    · rw [rowCompanion_apply_castSucc_succ, one_mul, derivPowerVec_apply, Fin.val_succ,
        Fin.val_castSucc]
      cases r with
      | zero =>
        simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero,
          zero_mul, zero_add, pow_succ']
      | succ r =>
        rw [Nat.add_sub_cancel]
        generalize i.val = a
        by_cases hlt : a < r
        · rw [Nat.descFactorial_of_lt (by omega : a + 1 < r + 1), Nat.descFactorial_of_lt hlt,
            Nat.descFactorial_of_lt (by omega : a < r + 1)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        · have hle : r ≤ a := Nat.not_lt.mp hlt
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
          have hcast : ((r + k + 1).descFactorial (r + 1) : R) =
              ((r + 1 : ℕ) : R) * ((r + k).descFactorial r : R) +
                ((r + k).descFactorial (r + 1) : R) := by
            rw [descFactorial_succ_nat, Nat.cast_add, Nat.cast_mul]
          rw [hcast, show r + k + 1 - (r + 1) = k by omega, show r + k - (r + 1) = k - 1 by omega]
          cases k with
          | zero =>
            rw [Nat.descFactorial_of_lt (by omega : r + 0 < r + 1)]
            simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
              Nat.sub_self, pow_zero, mul_one]
            ring
          | succ k =>
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_succ']
            ring
    · intro j _ hj
      rw [rowCompanion_apply_castSucc_of_ne q hj, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- `j! • (S_j *ᵥ v_n(λ)) = v_n^(j)(λ)`. -/
theorem factorial_smul_jordanChainShift_mulVec_powerVec [CommSemiring R] (n j : ℕ) (lam : R) :
    (j.factorial : R) • (jordanChainShift n j *ᵥ powerVec n lam) = derivPowerVec n j lam := by
  ext r
  rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, derivPowerVec_apply]
  by_cases hr : j ≤ r.val
  · have hc : r.val - j < n := by omega
    rw [Finset.sum_eq_single ⟨r.val - j, hc⟩]
    · simp only [jordanChainShift_apply, powerVec_apply]
      have hcond : r.val = (r.val - j) + j := by omega
      rw [ite_eq_left hcond, ← mul_assoc, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose]
    · intro c _ hne
      simp only [jordanChainShift_apply]
      have hcond : r.val ≠ c.val + j := by
        intro heq
        apply hne
        ext
        simp only
        omega
      rw [ite_eq_right hcond, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hlt : r.val < j := by omega
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul, Finset.sum_eq_zero, mul_zero]
    intro c _
    simp only [jordanChainShift_apply]
    have hcond : r.val ≠ c.val + j := by omega
    rw [ite_eq_right hcond, zero_mul]

private lemma eval_iterate_derivative_X_sub_C_pow_mul [CommRing R] (lam : R) :
    ∀ {d j : ℕ} (q : R[X]), j < d →
      (derivative^[j] ((X - C lam) ^ d * q)).eval lam = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, 0, q, _ => by
    simp [pow_succ]
  | d + 1, j + 1, q, hj => by
    rw [Function.iterate_succ_apply]
    have hderiv : derivative ((X - C lam) ^ (d + 1) * q) =
        (X - C lam) ^ d * (C ((d + 1 : ℕ) : R) * q + (X - C lam) * derivative q) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, pow_succ', Nat.add_sub_cancel]
      ring
    rw [hderiv]
    exact eval_iterate_derivative_X_sub_C_pow_mul lam _ (Nat.lt_of_succ_lt_succ hj)

private lemma eval_iterate_derivative_pow_eq_zero {F : Type*} [Field F] {g : F[X]} {lam : F}
    (hroot : g.eval lam = 0) {d j : ℕ} (hj : j < d) :
    (derivative^[j] (g ^ d)).eval lam = 0 := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rw [mul_pow]
  exact eval_iterate_derivative_X_sub_C_pow_mul lam (q ^ d) hj

/-- Jordan chain relation : for `q = g^d` with `g(λ₀) = 0` and
`1 ≤ j < d`, `C_q (S_j v_n(λ₀)) = λ₀ (S_j v_n(λ₀)) + S_{j-1} v_n(λ₀)`. -/
theorem rowCompanion_mulVec_jordanChainShift_of_dvd {F : Type*} [Field F] [CharZero F]
    {m d j : ℕ} {g : F[X]} (hg : g.Monic) (hdeg : (g ^ d).natDegree = m + 1)
    {lam : F} (hroot : g.eval lam = 0) (hj1 : 1 ≤ j) (hjd : j < d) :
    rowCompanion (m + 1) (g ^ d) *ᵥ (jordanChainShift (m + 1) j *ᵥ powerVec (m + 1) lam) =
      lam • (jordanChainShift (m + 1) j *ᵥ powerVec (m + 1) lam) +
        jordanChainShift (m + 1) (j - 1) *ᵥ powerVec (m + 1) lam := by
  have hfac : ((j.factorial : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply smul_right_injective (Fin (m + 1) → F) hfac
  dsimp only
  have hmul : (j.factorial : F) •
      (rowCompanion (m + 1) (g ^ d) *ᵥ (jordanChainShift (m + 1) j *ᵥ powerVec (m + 1) lam)) =
      rowCompanion (m + 1) (g ^ d) *ᵥ
        ((j.factorial : F) • (jordanChainShift (m + 1) j *ᵥ powerVec (m + 1) lam)) := by
    rw [mulVec_smul]
  rw [hmul, factorial_smul_jordanChainShift_mulVec_powerVec,
    rowCompanion_mulVec_derivPowerVec (hg.pow d) hdeg j lam,
    eval_iterate_derivative_pow_eq_zero hroot hjd, zero_smul, sub_zero,
    smul_add, add_comm ((j : F) • _), smul_smul, mul_smul, smul_comm (j.factorial : F) lam,
    factorial_smul_jordanChainShift_mulVec_powerVec, add_comm]
  congr 1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_smul,
    factorial_smul_jordanChainShift_mulVec_powerVec]

end CompanionAndChains

/-! ### 2. Companion-Jordan blocks and polynomial-remainder reduction matrix -/

section CompanionJordanBlock

/-- The `(d * k) × (d * k)` block upper-triangular companion-Jordan block
`I_d ⊗ C_g + N_d ⊗ I_k` indexed by `Fin d × Fin g.natDegree`. -/
def companionJordanBlock {R : Type*} [Ring R] (g : R[X]) (d : ℕ) :
    Matrix (Fin d × Fin g.natDegree) (Fin d × Fin g.natDegree) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then rowCompanion g.natDegree g p.2 q.2
    else if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0

/-- Definitional expansion of `companionJordanBlock`. -/
theorem companionJordanBlock_def {R : Type*} [Ring R] (g : R[X]) (d : ℕ) :
    companionJordanBlock g d =
      Matrix.of fun p q ↦
        if p.1 = q.1 then rowCompanion g.natDegree g p.2 q.2
        else if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0 := rfl

@[simp, grind =]
theorem companionJordanBlock_apply {R : Type*} [Ring R] (g : R[X]) (d : ℕ)
    (p q : Fin d × Fin g.natDegree) :
    companionJordanBlock g d p q =
      if p.1 = q.1 then rowCompanion g.natDegree g p.2 q.2
      else if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0 := rfl

/-- The `Fin (d * g.natDegree)`-indexed companion-Jordan block obtained by reindexing
`companionJordanBlock g d` along `finProdFinEquiv`. -/
def companionJordanBlockFin {R : Type*} [Ring R] (g : R[X]) (d : ℕ) :
    Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) R :=
  (companionJordanBlock g d).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `companionJordanBlockFin`. -/
theorem companionJordanBlockFin_def {R : Type*} [Ring R] (g : R[X]) (d : ℕ) :
    companionJordanBlockFin g d =
      (companionJordanBlock g d).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- `companionJordanBlock` commutes with ring homomorphisms when `g` is monic. -/
theorem companionJordanBlock_map {R S : Type*} [Ring R] [Ring S] [Nontrivial S] (φ : R →+* S)
    {g : R[X]} (hg : g.Monic) (d : ℕ) :
    (companionJordanBlock g d).map φ =
      (companionJordanBlock (g.map φ) d).reindex
        ((Equiv.refl (Fin d)).prodCongr (finCongr (hg.natDegree_map φ)))
        ((Equiv.refl (Fin d)).prodCongr (finCongr (hg.natDegree_map φ))) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.map_apply, companionJordanBlock_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, Prod.map_apply, Fin.ext_iff, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs with h1 h2
  · have hrc := congr_fun₂ (rowCompanion_map φ g.natDegree g) i₂ j₂
    rw [Matrix.map_apply] at hrc
    rw [hrc, rowCompanion_apply, rowCompanion_apply]
    simp [hg.natDegree_map φ]
  · exact map_one φ
  · exact map_zero φ

/-- The `(d * k) × k` reduction matrix `W` over `F` whose `(r, c)` entry is the coefficient of
`X^c` in `X^r %ₘ g`, satisfying `W = [I_k; W₁]` and `v_{dk}(λ) = W v_k(λ)` for every root `λ` of
`g`. -/
noncomputable def powerReductionMat {F : Type*} [Field F] (g : F[X]) (d : ℕ) :
    Matrix (Fin (d * g.natDegree)) (Fin g.natDegree) F :=
  Matrix.of fun r c ↦ ((X : F[X]) ^ r.val %ₘ g).coeff c.val

/-- Definitional expansion of `powerReductionMat`. -/
theorem powerReductionMat_def {F : Type*} [Field F] (g : F[X]) (d : ℕ) :
    powerReductionMat g d =
      Matrix.of fun r c ↦ ((X : F[X]) ^ r.val %ₘ g).coeff c.val := rfl

@[simp, grind =]
theorem powerReductionMat_apply {F : Type*} [Field F] (g : F[X]) (d : ℕ)
    (r : Fin (d * g.natDegree)) (c : Fin g.natDegree) :
    powerReductionMat g d r c = ((X : F[X]) ^ r.val %ₘ g).coeff c.val := rfl

/-- The top `k × k` block of `powerReductionMat g d` is the identity matrix `I_k`. -/
theorem powerReductionMat_top_eq_one {F : Type*} [Field F] {g : F[X]} (hg : g.Monic)
    {d : ℕ} (hd : 1 ≤ d) :
    (powerReductionMat g d).submatrix
      (fun i : Fin g.natDegree ↦ ⟨i.val, by nlinarith [i.isLt]⟩) id = 1 := by
  ext i c
  rw [Matrix.submatrix_apply, powerReductionMat_apply, id_eq, Matrix.one_apply]
  have hmod : (X : F[X]) ^ i.val %ₘ g = X ^ i.val := by
    apply (Polynomial.modByMonic_eq_self_iff hg).mpr
    rw [degree_X_pow, Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hg)]
    exact WithBot.coe_lt_coe.mpr i.isLt
  rw [hmod, coeff_X_pow]
  simp [Fin.ext_iff, eq_comm]

/-- For any field extension `K / F` and any root `lam : K` of `g`,
`powerVec (d * k) lam = (powerReductionMat g d).map (algebraMap F K) *ᵥ powerVec k lam`. -/
theorem powerReductionMat_mulVec_powerVec {F K : Type*} [Field F] [Field K] [Algebra F K]
    {g : F[X]} (hg : g.Monic) (d : ℕ) {lam : K} (hroot : g.eval₂ (algebraMap F K) lam = 0) :
    (powerReductionMat g d).map (algebraMap F K) *ᵥ powerVec g.natDegree lam =
      powerVec (d * g.natDegree) lam := by
  ext r
  rw [mulVec, dotProduct, powerVec_apply]
  have hdiv := Polynomial.modByMonic_add_div ((X : F[X]) ^ r.val) g
  have heval : ((X : F[X]) ^ r.val %ₘ g).eval₂ (algebraMap F K) lam = lam ^ r.val := by
    have h0 := congr_arg (Polynomial.eval₂ (algebraMap F K) lam) hdiv
    rw [eval₂_add, eval₂_mul, hroot, zero_mul, add_zero, eval₂_X_pow] at h0
    exact h0
  rw [← heval]
  by_cases hdeg0 : g.natDegree = 0
  · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hdeg0
    subst hg1
    simp [Finset.univ_eq_empty, hdeg0]
  · have hlt : ((X : F[X]) ^ r.val %ₘ g).natDegree < g.natDegree :=
      Polynomial.natDegree_modByMonic_lt ((X : F[X]) ^ r.val) hg
        (fun h1 ↦ hdeg0 (h1 ▸ Polynomial.natDegree_one))
    rw [eval₂_eq_sum_range' (algebraMap F K) hlt,
      ← Fin.sum_univ_eq_sum_range
        (fun c : ℕ ↦ algebraMap F K (((X : F[X]) ^ r.val %ₘ g).coeff c) * lam ^ c) g.natDegree]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Matrix.map_apply, powerReductionMat_apply, powerVec_apply]

end CompanionJordanBlock

end Papers.arxiv_2205_15682
