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

public import Papers.arxiv_2201_07431.Defs

/-!
# Identities for Signed and Unsigned Degenerate Stirling Numbers of the First Kind

Generating-function and Pochhammer-basis identities for Kim and Kim's degenerate Stirling numbers of
the first kind $S_{1, \lambda}(n, k)$ and unsigned degenerate Stirling numbers of the first kind
${n \brack k}_\lambda$, together with the classical $\lambda \to 0$ limit for shifted signed
Stirling numbers of the first kind.

## Main declarations

- `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst`,
  `Ring.sum_choose_mul_ringChoose_mul_kimDegStirlingFirst_eq_sum_range`,
  `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst_eq_sum_range`:
  Chu--Vandermonde and generalized-binomial convolution identities for
  `Ring.kimDegStirlingFirst`.
- `Ring.kimDegStirlingFirst_add_mul_pred_eq_sum`: two-term row identity
  $S_{1, \lambda}(n, k) + n S_{1, \lambda}(n - 1, k) =
  \sum_{l=k}^{n} \binom{l}{k} S_{1, \lambda}(n, l) (1)_{l - k, \lambda}$.
- `Ring.inv_factorial_mul_sum_kimDegAscFactorial_mul_kimDegUnsignedStirlingFirst`:
  normalized convolution identity for `Ring.kimDegUnsignedStirlingFirst` and
  `Ring.kimDegAscFactorial`.
- `Ring.inv_factorial_succ_mul_kimDegUnsignedStirlingFirst_neg`,
  `Ring.sum_inv_factorial_mul_kimDegUnsignedStirlingFirst_neg`: binomial and partial-sum identities
  relating ${m \brack p}_{-\lambda}$ to $S_{1, \lambda}(j, p)$.
- `Ring.kimDegStirlingFirst_succ_succ_eq_zpow_sum_Icc`,
  `Ring.kimDegStirlingFirst_succ_succ_eq_sum_Icc_div_lam`: reciprocal-parameter $\lambda^{-1}$
  expansion of $S_{1, \lambda}(n + 1, k + 1)$ in both $\mathbb{Z}$-indexed and shifted
  $\mathbb{N}$-indexed forms.
- `Ring.kimDegStirlingFirst_succ_succ_eq_double_sum`,
  `Nat.signedStirlingFirst_succ_succ_eq_sum_choose_mul_factorial`,
  `Real.tendsto_kimDegStirlingFirst_succ_succ_zero_eq_sum`: alternating double-sum expansion of
  $S_{1, \lambda}(n + 1, p + 1)$, its classical specialization to `Nat.signedStirlingFirst`, and
  its $\lambda \to 0$ limit over $\mathbb{R}$.

## Source correspondence

Source file: `main.tex`:

- Theorem 3 (lines 247--252):
  `Ring.inv_factorial_mul_sum_kimDegAscFactorial_mul_kimDegUnsignedStirlingFirst`.
- Theorem 4 (lines 266--271): `Ring.kimDegStirlingFirst_add_mul_pred_eq_sum`.
- Theorem 5 (lines 285--291):
  `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst`,
  `Ring.sum_choose_mul_ringChoose_mul_kimDegStirlingFirst_eq_sum_range`,
  `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst_eq_sum_range`.
- Theorem 6 (lines 312--317):
  `Ring.inv_factorial_succ_mul_kimDegUnsignedStirlingFirst_neg`.
- Theorem 7 (lines 331--336):
  `Ring.kimDegStirlingFirst_succ_succ_eq_zpow_sum_Icc`,
  `Ring.kimDegStirlingFirst_succ_succ_eq_sum_Icc_div_lam`.
- Theorem 8 and classical limit (lines 358--367):
  `Ring.kimDegStirlingFirst_succ_succ_eq_double_sum`,
  `Nat.signedStirlingFirst_succ_succ_eq_sum_choose_mul_factorial`,
  `Real.tendsto_kimDegStirlingFirst_succ_succ_zero_eq_sum`.
- Theorem 9 (lines 382--387):
  `Ring.sum_inv_factorial_mul_kimDegUnsignedStirlingFirst_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07431

open Finset _root_.Polynomial
open scoped Topology _root_.PowerSeries

/-! ### Pochhammer translation identities and Theorems 5, 4, and 3 -/

section PochhammerTranslation

private lemma degenerateDescFactorial_C_X {R : Type*} [CommRing R] (lam : R) :
    ∀ k : ℕ, degenerateDescFactorial (C lam) (X : R[X]) k = degenerateDescPochhammer R lam k
  | 0 => by simp
  | k + 1 => by
    rw [degenerateDescFactorial_succ, degenerateDescPochhammer_succ,
      degenerateDescFactorial_C_X lam k, map_mul, map_natCast]

private lemma degenerateDescPochhammer_comp_X_add_C {R : Type*} [CommRing R] (lam α : R) (l : ℕ) :
    (degenerateDescPochhammer R lam l).comp (X + C α) =
      ∑ k ∈ Finset.range (l + 1),
        C ((l.choose k : R) * degenerateDescFactorial lam α (l - k)) *
          degenerateDescPochhammer R lam k := by
  have hcomp :
      (degenerateDescPochhammer R lam l).comp (X + C α) =
        degenerateDescFactorial (C lam) (X + C α) l := by
    induction l with
    | zero => simp
    | succ m ih =>
      rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp, ih,
        degenerateDescFactorial_succ, map_mul, map_natCast]
  rw [hcomp, degenerateDescFactorial_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateDescFactorial_C_X, ← RingHom.map_degenerateDescFactorial C lam α (l - k),
    map_mul, map_natCast]
  ring

private lemma descPochhammer_comp_X_add_C_eq_sum_kimDegStirlingFirst {R : Type*} [CommRing R]
    (lam α : R) (n : ℕ) :
    (descPochhammer R n).comp (X + C α) =
      ∑ k ∈ Finset.range (n + 1),
        C (∑ l ∈ Finset.Icc k n,
            (l.choose k : R) * degenerateDescFactorial lam α (l - k) *
              Ring.kimDegStirlingFirst lam n l) *
          degenerateDescPochhammer R lam k := by
  calc
    (descPochhammer R n).comp (X + C α)
        = ∑ l ∈ Finset.range (n + 1),
            C (Ring.kimDegStirlingFirst lam n l) *
              (degenerateDescPochhammer R lam l).comp (X + C α) := by
      rw [Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam n, Polynomial.sum_comp]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comp, C_comp]
    _ = ∑ l ∈ Finset.range (n + 1),
          C (Ring.kimDegStirlingFirst lam n l) *
            ∑ k ∈ Finset.range (n + 1),
              C ((l.choose k : R) * degenerateDescFactorial lam α (l - k)) *
                degenerateDescPochhammer R lam k := by
      refine Finset.sum_congr rfl fun l hl ↦ congrArg (C (Ring.kimDegStirlingFirst lam n l) * ·) ?_
      rw [degenerateDescPochhammer_comp_X_add_C]
      refine Finset.sum_subset
        (Finset.range_mono (by have := Finset.mem_range.mp hl; omega)) fun k _ hk ↦ ?_
      have hlk : l < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [Nat.choose_eq_zero_of_lt hlk]
    _ = ∑ k ∈ Finset.range (n + 1),
          C (∑ l ∈ Finset.range (n + 1),
              (l.choose k : R) * degenerateDescFactorial lam α (l - k) *
                Ring.kimDegStirlingFirst lam n l) *
            degenerateDescPochhammer R lam k := by
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          C (∑ l ∈ Finset.Icc k n,
              (l.choose k : R) * degenerateDescFactorial lam α (l - k) *
                Ring.kimDegStirlingFirst lam n l) *
            degenerateDescPochhammer R lam k := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * degenerateDescPochhammer R lam k)
        (congrArg C ?_)
      symm
      refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) fun l hl hnot ↦ ?_
      have hlk : l < k := by
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [Finset.mem_Icc, not_and_or] at hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hlk]

private lemma smeval_descPochhammer_int {R : Type*} [CommRing R] (α : R) :
    ∀ m : ℕ, (descPochhammer ℤ m).smeval α = (descPochhammer R m).eval α
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, smeval_descPochhammer_int α m, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

private lemma choose_mul_factorial_eq_eval_descPochhammer {K : Type*} [Field K] [CharZero K]
    (α : K) (m : ℕ) :
    Ring.choose α m * (m.factorial : K) = (descPochhammer K m).eval α := by
  rw [mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_int]

private lemma descPochhammer_succ_comp_X_add_one {R : Type*} [CommRing R] :
    ∀ m : ℕ, (descPochhammer R (m + 1)).comp (X + C 1) = (X + C 1) * descPochhammer R m
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right R (m + 1), mul_comp, sub_comp, X_comp, natCast_comp,
      descPochhammer_succ_comp_X_add_one m, descPochhammer_succ_right R m]
    simp only [Nat.cast_add, Nat.cast_one, map_one]
    ring

private lemma descPochhammer_comp_X_add_one {R : Type*} [CommRing R] (n : ℕ) :
    (descPochhammer R n).comp (X + C 1) =
      descPochhammer R n + C (n : R) * descPochhammer R (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [descPochhammer_succ_comp_X_add_one, Nat.add_sub_cancel, descPochhammer_succ_right]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring

private lemma eval_neg_one_descPochhammer {R : Type*} [CommRing R] :
    ∀ m : ℕ, (descPochhammer R m).eval (-1) = (-1 : R) ^ m * (m.factorial : R)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, eval_neg_one_descPochhammer m, pow_succ, Nat.factorial_succ]
    push_cast
    ring

end PochhammerTranslation

namespace Ring

/-- Generalized binomial and Chu--Vandermonde convolution
$\sum_{l=k}^{n} \binom{l}{k} (\alpha)_{l - k, \lambda} S_{1, \lambda}(n, l) =
\sum_{l=k}^{n} \binom{n}{l} \binom{\alpha}{n - l} S_{1, \lambda}(l, k) (n - l)!$ for $k \le n$
over a characteristic-zero field $K$. -/
theorem sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst
    {K : Type*} [Field K] [CharZero K] (lam α : K) {n k : ℕ} (hkn : k ≤ n) :
    ∑ l ∈ Finset.Icc k n,
      (l.choose k : K) * degenerateDescFactorial lam α (l - k) *
        Ring.kimDegStirlingFirst lam n l =
    ∑ l ∈ Finset.Icc k n,
      (n.choose l : K) * Ring.choose α (n - l) *
        Ring.kimDegStirlingFirst lam l k * ((n - l).factorial : K) := by
  have hexp :
      ∑ j ∈ Finset.range (n + 1),
          C (∑ l ∈ Finset.Icc j n,
              (l.choose j : K) * degenerateDescFactorial lam α (l - j) *
                Ring.kimDegStirlingFirst lam n l) *
            degenerateDescPochhammer K lam j =
        ∑ j ∈ Finset.range (n + 1),
          C (∑ l ∈ Finset.Icc j n,
              (n.choose l : K) * Ring.choose α (n - l) *
                Ring.kimDegStirlingFirst lam l j * ((n - l).factorial : K)) *
            degenerateDescPochhammer K lam j := by
    rw [← descPochhammer_comp_X_add_C_eq_sum_kimDegStirlingFirst lam α n]
    have h1 := degenerateDescPochhammer_comp_X_add_C (1 : K) α n
    simp only [degenerateDescPochhammer_one_left, degenerateDescFactorial_one_left] at h1
    rw [h1]
    calc
      ∑ l ∈ Finset.range (n + 1),
          C ((n.choose l : K) * (descPochhammer K (n - l)).eval α) * descPochhammer K l
          = ∑ l ∈ Finset.range (n + 1),
              C ((n.choose l : K) * (descPochhammer K (n - l)).eval α) *
                ∑ j ∈ Finset.range (n + 1),
                  C (Ring.kimDegStirlingFirst lam l j) * degenerateDescPochhammer K lam j := by
        refine Finset.sum_congr rfl fun l hl ↦ congrArg _ ?_
        rw [Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst K lam l]
        refine Finset.sum_subset
          (Finset.range_mono (by have := Finset.mem_range.mp hl; omega)) fun j _ hj ↦ ?_
        have hlj : l < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hlj]
      _ = ∑ j ∈ Finset.range (n + 1),
            C (∑ l ∈ Finset.range (n + 1),
                (n.choose l : K) * Ring.choose α (n - l) *
                  Ring.kimDegStirlingFirst lam l j * ((n - l).factorial : K)) *
              degenerateDescPochhammer K lam j := by
        simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← choose_mul_factorial_eq_eval_descPochhammer α (n - l)]
        simp only [map_mul]
        ring
      _ = ∑ j ∈ Finset.range (n + 1),
            C (∑ l ∈ Finset.Icc j n,
                (n.choose l : K) * Ring.choose α (n - l) *
                  Ring.kimDegStirlingFirst lam l j * ((n - l).factorial : K)) *
              degenerateDescPochhammer K lam j := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * degenerateDescPochhammer K lam j)
          (congrArg C ?_)
        symm
        refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) fun l hl hnot ↦ ?_
        have hlj : l < j := by
          have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [Finset.mem_Icc, not_and_or] at hnot
          omega
        simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hlj]
  exact Polynomial.eq_of_sum_C_mul_monic_eq (monic_degenerateDescPochhammer lam)
    (natDegree_degenerateDescPochhammer lam) (n + 1) hexp (Nat.lt_succ_of_le hkn)

/-- Index-reflected form
$\sum_{l=k}^{n} \binom{n}{l} \binom{\alpha}{n - l} S_{1, \lambda}(l, k) (n - l)! =
\sum_{l=0}^{n - k} \binom{n}{l} \binom{\alpha}{l} l!\, S_{1, \lambda}(n - l, k)$ for $k \le n$
over a characteristic-zero field $K$. -/
theorem sum_choose_mul_ringChoose_mul_kimDegStirlingFirst_eq_sum_range
    {K : Type*} [Field K] [CharZero K] (lam α : K) {n k : ℕ} (hkn : k ≤ n) :
    ∑ l ∈ Finset.Icc k n,
      (n.choose l : K) * Ring.choose α (n - l) *
        Ring.kimDegStirlingFirst lam l k * ((n - l).factorial : K) =
    ∑ l ∈ Finset.range (n - k + 1),
      (n.choose l : K) * Ring.choose α l * (l.factorial : K) *
        Ring.kimDegStirlingFirst lam (n - l) k := by
  refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ ?_
  · intro l hl
    have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_left hkl n))
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 : l₁ ≤ n := (Finset.mem_Icc.mp hl₁).2
    have h2 : l₂ ≤ n := (Finset.mem_Icc.mp hl₂).2
    omega
  · intro m hm
    have hmk : m ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmn : m ≤ n := hmk.trans (Nat.sub_le n k)
    refine ⟨n - m, Finset.mem_Icc.mpr ⟨?_, Nat.sub_le n m⟩, Nat.sub_sub_self hmn⟩
    have hsum : k + m ≤ n := by
      calc
        k + m ≤ k + (n - k) := Nat.add_le_add_left hmk k
        _ = n := Nat.add_sub_of_le hkn
    omega
  · intro l hl
    have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
    rw [Nat.sub_sub_self hln, ← Nat.choose_symm hln]
    ring

/-- Combined generalized-binomial convolution
$\sum_{l=k}^{n} \binom{l}{k} (\alpha)_{l - k, \lambda} S_{1, \lambda}(n, l) =
\sum_{l=0}^{n - k} \binom{n}{l} \binom{\alpha}{l} l!\, S_{1, \lambda}(n - l, k)$ for $k \le n$
over a characteristic-zero field $K$. -/
theorem sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst_eq_sum_range
    {K : Type*} [Field K] [CharZero K] (lam α : K) {n k : ℕ} (hkn : k ≤ n) :
    ∑ l ∈ Finset.Icc k n,
      (l.choose k : K) * degenerateDescFactorial lam α (l - k) *
        Ring.kimDegStirlingFirst lam n l =
    ∑ l ∈ Finset.range (n - k + 1),
      (n.choose l : K) * Ring.choose α l * (l.factorial : K) *
        Ring.kimDegStirlingFirst lam (n - l) k :=
  (sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst lam α hkn).trans
    (sum_choose_mul_ringChoose_mul_kimDegStirlingFirst_eq_sum_range lam α hkn)

/-- Two-term row identity
$S_{1, \lambda}(n, k) + n S_{1, \lambda}(n - 1, k) =
\sum_{l=k}^{n} \binom{l}{k} S_{1, \lambda}(n, l) (1)_{l - k, \lambda}$ for $k \le n$ over any
commutative ring $R$. -/
theorem kimDegStirlingFirst_add_mul_pred_eq_sum
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hkn : k ≤ n) :
    Ring.kimDegStirlingFirst lam n k + (n : R) * Ring.kimDegStirlingFirst lam (n - 1) k =
      ∑ l ∈ Finset.Icc k n,
        (l.choose k : R) * Ring.kimDegStirlingFirst lam n l *
          degenerateDescFactorial lam 1 (l - k) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hpred :
        C (n : R) * descPochhammer R (n - 1) =
          ∑ j ∈ Finset.range (n + 1),
            C ((n : R) * Ring.kimDegStirlingFirst lam (n - 1) j) *
              degenerateDescPochhammer R lam j := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam m,
          Finset.mul_sum]
        have hsub_sum :
            ∑ j ∈ Finset.range (m + 1),
                C ((m + 1 : ℕ) : R) *
                  (C (Ring.kimDegStirlingFirst lam m j) * degenerateDescPochhammer R lam j) =
              ∑ j ∈ Finset.range (m + 1),
                C (((m + 1 : ℕ) : R) * Ring.kimDegStirlingFirst lam m j) *
                  degenerateDescPochhammer R lam j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul]
        rw [hsub_sum]
        refine Finset.sum_subset (Finset.range_mono (Nat.le_succ (m + 1))) fun j _ hj ↦ ?_
        have hmj : m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hmj]
    have hexp :
        ∑ j ∈ Finset.range (n + 1),
            C (Ring.kimDegStirlingFirst lam n j +
                (n : R) * Ring.kimDegStirlingFirst lam (n - 1) j) *
              degenerateDescPochhammer R lam j =
          ∑ j ∈ Finset.range (n + 1),
            C (∑ l ∈ Finset.Icc j n,
                (l.choose j : R) * Ring.kimDegStirlingFirst lam n l *
                  degenerateDescFactorial lam 1 (l - j)) *
              degenerateDescPochhammer R lam j := by
      have hlhs :
          (descPochhammer R n).comp (X + C 1) =
            ∑ j ∈ Finset.range (n + 1),
              C (Ring.kimDegStirlingFirst lam n j +
                  (n : R) * Ring.kimDegStirlingFirst lam (n - 1) j) *
                degenerateDescPochhammer R lam j := by
        rw [descPochhammer_comp_X_add_one, hpred,
          Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst R lam n, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, ← map_add]
      rw [← hlhs, descPochhammer_comp_X_add_C_eq_sum_kimDegStirlingFirst lam 1 n]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * degenerateDescPochhammer R lam j)
        (congrArg C (Finset.sum_congr rfl fun l _ ↦ by ring))
    exact Polynomial.eq_of_sum_C_mul_monic_eq (monic_degenerateDescPochhammer lam)
      (natDegree_degenerateDescPochhammer lam) (n + 1) hexp (Nat.lt_succ_of_le hkn)

/-- Normalized unsigned degenerate Stirling convolution
$\frac{1}{n!} \sum_{l=k}^{n} \binom{l}{k} \langle 1 \rangle_{l - k, \lambda} {n \brack l}_\lambda =
\sum_{l=k}^{n} \frac{1}{l!} {l \brack k}_\lambda$ for $k \le n$ over a characteristic-zero
field $K$. -/
theorem inv_factorial_mul_sum_kimDegAscFactorial_mul_kimDegUnsignedStirlingFirst
    {K : Type*} [Field K] [CharZero K] (lam : K) {n k : ℕ} (hkn : k ≤ n) :
    1 / (n.factorial : K) *
        ∑ l ∈ Finset.Icc k n,
          (l.choose k : K) * Ring.kimDegAscFactorial lam 1 (l - k) *
            Ring.kimDegUnsignedStirlingFirst lam n l =
      ∑ l ∈ Finset.Icc k n,
        1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k := by
  have h5 := sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst lam (-1 : K) hkn
  have hlhs :
      ∑ l ∈ Finset.Icc k n,
          (l.choose k : K) * degenerateDescFactorial lam (-1 : K) (l - k) *
            Ring.kimDegStirlingFirst lam n l =
        (-1 : K) ^ (n - k) *
          ∑ l ∈ Finset.Icc k n,
            (l.choose k : K) * Ring.kimDegAscFactorial lam 1 (l - k) *
              Ring.kimDegUnsignedStirlingFirst lam n l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hkl, hln⟩ := Finset.mem_Icc.mp hl
    have hpow : (-1 : K) ^ (l - k) * (-1 : K) ^ (n - l) = (-1 : K) ^ (n - k) := by
      rw [← pow_add, show l - k + (n - l) = n - k by omega]
    rw [degenerateDescFactorial_neg_arg, kimDegStirlingFirst_eq_neg_one_pow_mul]
    linear_combination (l.choose k : K) * Ring.kimDegAscFactorial lam 1 (l - k) *
      Ring.kimDegUnsignedStirlingFirst lam n l * hpow
  have hrhs :
      ∑ l ∈ Finset.Icc k n,
          (n.choose l : K) * Ring.choose (-1 : K) (n - l) *
            Ring.kimDegStirlingFirst lam l k * ((n - l).factorial : K) =
        (-1 : K) ^ (n - k) * (n.factorial : K) *
          ∑ l ∈ Finset.Icc k n,
            1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hkl, hln⟩ := Finset.mem_Icc.mp hl
    have hch : (n.choose l : K) * ((n - l).factorial : K) =
        (n.factorial : K) * (1 / (l.factorial : K)) := by
      have hnat : (n.choose l : K) * (l.factorial : K) * ((n - l).factorial : K) =
          (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
      have hl0 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      field_simp [hl0]
      linear_combination hnat
    have hrc : Ring.choose (-1 : K) (n - l) * ((n - l).factorial : K) =
        (-1 : K) ^ (n - l) * ((n - l).factorial : K) := by
      rw [choose_mul_factorial_eq_eval_descPochhammer, eval_neg_one_descPochhammer]
    have hpow : (-1 : K) ^ (n - l) * (-1 : K) ^ (l - k) = (-1 : K) ^ (n - k) := by
      rw [← pow_add, show n - l + (l - k) = n - k by omega]
    rw [kimDegStirlingFirst_eq_neg_one_pow_mul]
    calc
      (n.choose l : K) * Ring.choose (-1 : K) (n - l) *
          ((-1 : K) ^ (l - k) * Ring.kimDegUnsignedStirlingFirst lam l k) *
          ((n - l).factorial : K)
          = (n.choose l : K) * (Ring.choose (-1 : K) (n - l) * ((n - l).factorial : K)) *
              ((-1 : K) ^ (l - k) * Ring.kimDegUnsignedStirlingFirst lam l k) := by ring
      _ = ((n.choose l : K) * ((n - l).factorial : K)) *
            ((-1 : K) ^ (n - l) * (-1 : K) ^ (l - k)) *
            Ring.kimDegUnsignedStirlingFirst lam l k := by rw [hrc]; ring
      _ = (-1 : K) ^ (n - k) * (n.factorial : K) *
            (1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k) := by
        rw [hch, hpow]; ring
  rw [hlhs, hrhs] at h5
  have hsign : (-1 : K) ^ (n - k) * (-1 : K) ^ (n - k) = 1 := by rw [← mul_pow]; simp
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcancel := congrArg (fun x : K ↦ 1 / (n.factorial : K) * ((-1 : K) ^ (n - k) * x)) h5
  calc
    1 / (n.factorial : K) *
        ∑ l ∈ Finset.Icc k n,
          (l.choose k : K) * Ring.kimDegAscFactorial lam 1 (l - k) *
            Ring.kimDegUnsignedStirlingFirst lam n l
        = 1 / (n.factorial : K) * ((-1 : K) ^ (n - k) * ((-1 : K) ^ (n - k) *
            ∑ l ∈ Finset.Icc k n,
              (l.choose k : K) * Ring.kimDegAscFactorial lam 1 (l - k) *
                Ring.kimDegUnsignedStirlingFirst lam n l)) := by
      rw [← mul_assoc ((-1 : K) ^ (n - k)), hsign, one_mul]
    _ = 1 / (n.factorial : K) * ((-1 : K) ^ (n - k) * ((-1 : K) ^ (n - k) * (n.factorial : K) *
          ∑ l ∈ Finset.Icc k n,
            1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k)) := hcancel
    _ = ((-1 : K) ^ (n - k) * (-1 : K) ^ (n - k)) *
          (1 / (n.factorial : K) * (n.factorial : K)) *
          ∑ l ∈ Finset.Icc k n,
            1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k := by ring
    _ = ∑ l ∈ Finset.Icc k n,
          1 / (l.factorial : K) * Ring.kimDegUnsignedStirlingFirst lam l k := by
      rw [hsign, one_div_mul_cancel hn0]
      ring

end Ring

/-! ### Lah basis transition and Theorems 6 and 9 -/

section LahTransition

private lemma kimDegUnsignedStirlingFirst_neg_eq_sum_lahNumber
    {K : Type*} [Field K] (lam : K) {m p : ℕ} (hpm : p ≤ m) :
    Ring.kimDegUnsignedStirlingFirst (-lam) m p =
      ∑ j ∈ Finset.Icc p m, Ring.kimDegStirlingFirst lam j p * (Nat.lahNumber m j : K) := by
  have hexp :
      ∑ r ∈ Finset.range (m + 1),
          C (Ring.kimDegUnsignedStirlingFirst (-lam) m r) * degenerateDescPochhammer K lam r =
        ∑ r ∈ Finset.range (m + 1),
          C (∑ j ∈ Finset.Icc r m, Ring.kimDegStirlingFirst lam j r * (Nat.lahNumber m j : K)) *
            degenerateDescPochhammer K lam r := by
    have hlhs :
        ascPochhammer K m =
          ∑ r ∈ Finset.range (m + 1),
            C (Ring.kimDegUnsignedStirlingFirst (-lam) m r) * degenerateDescPochhammer K lam r := by
      rw [Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst K (-lam) m]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.kimDegAscPochhammer_eq_degenerateDescPochhammer_neg, neg_neg]
    rw [← hlhs, ascPochhammer_eq_sum_lahNumber_descPochhammer K m]
    calc
      ∑ j ∈ Finset.range (m + 1), (Nat.lahNumber m j : K) • descPochhammer K j
          = ∑ j ∈ Finset.range (m + 1),
              C (Nat.lahNumber m j : K) *
                ∑ r ∈ Finset.range (m + 1),
                  C (Ring.kimDegStirlingFirst lam j r) * degenerateDescPochhammer K lam r := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_eq_C_mul, Polynomial.descPochhammer_eq_sum_kimDegStirlingFirst K lam j]
        refine congrArg (C (Nat.lahNumber m j : K) * ·) ?_
        refine Finset.sum_subset
          (Finset.range_mono (by have := Finset.mem_range.mp hj; omega)) fun r _ hr ↦ ?_
        have hjr : j < r := by simp only [Finset.mem_range, not_lt] at hr; omega
        simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hjr]
      _ = ∑ r ∈ Finset.range (m + 1),
            C (∑ j ∈ Finset.range (m + 1),
                Ring.kimDegStirlingFirst lam j r * (Nat.lahNumber m j : K)) *
              degenerateDescPochhammer K lam r := by
        simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ r ∈ Finset.range (m + 1),
            C (∑ j ∈ Finset.Icc r m,
                Ring.kimDegStirlingFirst lam j r * (Nat.lahNumber m j : K)) *
              degenerateDescPochhammer K lam r := by
        refine Finset.sum_congr rfl fun r _ ↦ congrArg (· * degenerateDescPochhammer K lam r)
          (congrArg C ?_)
        symm
        refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) fun j hj hnot ↦ ?_
        have hjr : j < r := by
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finset.mem_Icc, not_and_or] at hnot
          omega
        simp [Ring.kimDegStirlingFirst_eq_zero_of_lt lam hjr]
  exact Polynomial.eq_of_sum_C_mul_monic_eq (monic_degenerateDescPochhammer lam)
    (natDegree_degenerateDescPochhammer lam) (m + 1) hexp (Nat.lt_succ_of_le hpm)

private lemma sum_range_choose_bot :
    ∀ (N l : ℕ), ∑ m ∈ Finset.range N, m.choose l = N.choose (l + 1)
  | 0, _ => by simp
  | N + 1, l => by
    rw [Finset.sum_range_succ, sum_range_choose_bot N l, Nat.choose_succ_succ, add_comm]

private lemma sum_Icc_choose_eq {M l : ℕ} (hlM : l ≤ M) :
    ∑ m ∈ Finset.Icc l M, m.choose l = (M + 1).choose (l + 1) := by
  have hIcc : Finset.Icc l M = Finset.Ico l (M + 1) := by ext m; simp
  have hrange : Finset.Ico 0 (M + 1) = Finset.range (M + 1) := by ext m; simp
  have hconsec := Finset.sum_Ico_consecutive (fun m ↦ m.choose l) (Nat.zero_le l)
    (Nat.le_succ_of_le hlM)
  have hlow : ∑ m ∈ Finset.Ico 0 l, m.choose l = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hm).2
  rw [hlow, zero_add, hrange, sum_range_choose_bot] at hconsec
  rwa [hIcc]

end LahTransition

namespace Ring

/-- Binomial expansion
$\frac{1}{(n + 1)!} {n + 1 \brack k}_{-\lambda} =
\sum_{l=k-1}^{n} \binom{n}{l} \frac{S_{1, \lambda}(l + 1, k)}{(l + 1)!}$ for $1 \le k$ and
$k - 1 \le n$ over a characteristic-zero field $K$. -/
theorem inv_factorial_succ_mul_kimDegUnsignedStirlingFirst_neg
    {K : Type*} [Field K] [CharZero K] (lam : K) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k - 1 ≤ n) :
    1 / ((n + 1).factorial : K) * Ring.kimDegUnsignedStirlingFirst (-lam) (n + 1) k =
      ∑ l ∈ Finset.Icc (k - 1) n,
        (n.choose l : K) * (Ring.kimDegStirlingFirst lam (l + 1) k / ((l + 1).factorial : K)) := by
  have hkn1 : k ≤ n + 1 := Nat.sub_add_cancel hk ▸ Nat.add_le_add_right hkn 1
  rw [kimDegUnsignedStirlingFirst_neg_eq_sum_lahNumber lam hkn1, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨hkl, hln⟩ := Finset.mem_Icc.mp hl
    exact Finset.mem_Icc.mpr ⟨Nat.sub_add_cancel hk ▸ Nat.add_le_add_right hkl 1,
      Nat.add_le_add_right hln 1⟩
  · intro l₁ _ l₂ _ heq
    exact Nat.succ.inj heq
  · intro j hj
    obtain ⟨hkj, hjn⟩ := Finset.mem_Icc.mp hj
    have hj1 : 1 ≤ j := hk.trans hkj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨Nat.sub_le_sub_right hkj 1, by omega⟩,
      Nat.sub_add_cancel hj1⟩
  · intro l _
    have hlah : ((l + 1).factorial : K) * (Nat.lahNumber (n + 1) (l + 1) : K) =
        ((n + 1).factorial : K) * (n.choose l : K) := by
      exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ n l
    have hl0 : ((l + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (l + 1).factorial_ne_zero
    have hn0 : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    field_simp [hl0, hn0]
    linear_combination Ring.kimDegStirlingFirst lam (l + 1) k * hlah.symm

/-- Partial-sum identity
$\sum_{k=p}^{n} \frac{1}{k!} {k \brack p}_{-\lambda} =
\sum_{k=p}^{n} \frac{1}{k!} \binom{n}{k} S_{1, \lambda}(k, p)$ for $p \le n$ over a
characteristic-zero field $K$. -/
theorem sum_inv_factorial_mul_kimDegUnsignedStirlingFirst_neg
    {K : Type*} [Field K] [CharZero K] (lam : K) {n p : ℕ} (hpn : p ≤ n) :
    ∑ k ∈ Finset.Icc p n,
      1 / (k.factorial : K) * Ring.kimDegUnsignedStirlingFirst (-lam) k p =
    ∑ k ∈ Finset.Icc p n,
      1 / (k.factorial : K) * (n.choose k : K) * Ring.kimDegStirlingFirst lam k p := by
  cases p with
  | zero =>
    have hmem : 0 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨le_rfl, hpn⟩
    rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ ?_) (fun h ↦ absurd hmem h),
      Finset.sum_eq_single 0 (fun k _ hk0 ↦ ?_) (fun h ↦ absurd hmem h)]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [kimDegStirlingFirst_succ_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [kimDegUnsignedStirlingFirst_succ_zero]
  | succ q =>
    set M := n - 1
    have hM : M + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hpn)
    have hbij_lhs :
        ∑ k ∈ Finset.Icc (q + 1) n,
            1 / (k.factorial : K) * Ring.kimDegUnsignedStirlingFirst (-lam) k (q + 1) =
          ∑ m ∈ Finset.Icc q M,
            1 / ((m + 1).factorial : K) *
              Ring.kimDegUnsignedStirlingFirst (-lam) (m + 1) (q + 1) := by
      symm
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_
        (fun _ _ ↦ rfl)
      · intro m hm
        obtain ⟨hqm, hmM⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨Nat.add_le_add_right hqm 1, hM ▸ Nat.add_le_add_right hmM 1⟩
      · intro k hk
        obtain ⟨hqk, hkn⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hexpand :
        ∑ m ∈ Finset.Icc q M,
            1 / ((m + 1).factorial : K) *
              Ring.kimDegUnsignedStirlingFirst (-lam) (m + 1) (q + 1) =
          ∑ m ∈ Finset.Icc q M, ∑ l ∈ Finset.Icc q m,
            (m.choose l : K) *
              (Ring.kimDegStirlingFirst lam (l + 1) (q + 1) / ((l + 1).factorial : K)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hqm : (q + 1) - 1 ≤ m := by simpa using (Finset.mem_Icc.mp hm).1
      simpa using inv_factorial_succ_mul_kimDegUnsignedStirlingFirst_neg lam (Nat.succ_pos q) hqm
    have hswap :
        ∑ m ∈ Finset.Icc q M, ∑ l ∈ Finset.Icc q m,
            (m.choose l : K) *
              (Ring.kimDegStirlingFirst lam (l + 1) (q + 1) / ((l + 1).factorial : K)) =
          ∑ l ∈ Finset.Icc q M,
            (∑ m ∈ Finset.Icc l M, (m.choose l : K)) *
              (Ring.kimDegStirlingFirst lam (l + 1) (q + 1) / ((l + 1).factorial : K)) := by
      have h1 :
          ∑ m ∈ Finset.Icc q M, ∑ l ∈ Finset.Icc q m,
              (m.choose l : K) *
                (Ring.kimDegStirlingFirst lam (l + 1) (q + 1) / ((l + 1).factorial : K)) =
            ∑ m ∈ Finset.Icc q M, ∑ l ∈ Finset.Icc q M,
              if l ≤ m then
                (m.choose l : K) *
                  (Ring.kimDegStirlingFirst lam (l + 1) (q + 1) / ((l + 1).factorial : K))
              else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.sum_filter]
        refine congrArg₂ Finset.sum ?_ rfl
        ext l
        simp only [Finset.mem_Icc, Finset.mem_filter]
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        omega
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hql : q ≤ l := (Finset.mem_Icc.mp hl).1
      omega
    rw [hbij_lhs, hexpand, hswap]
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_ ?_
    · intro l hl
      obtain ⟨hql, hlM⟩ := Finset.mem_Icc.mp hl
      exact Finset.mem_Icc.mpr ⟨Nat.add_le_add_right hql 1, hM ▸ Nat.add_le_add_right hlM 1⟩
    · intro k hk
      obtain ⟨hqk, hkn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
      have hsum : (∑ m ∈ Finset.Icc l M, (m.choose l : K)) = (n.choose (l + 1) : K) := by
        rw [← Nat.cast_sum, sum_Icc_choose_eq hlM, hM]
      rw [hsum]
      ring

end Ring

/-! ### Formal generating series engine and Theorems 7 and 8 -/

section FormalSeriesEngine

private noncomputable def kimStirlingFirstSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) (k : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A (1 / (n.factorial : ℚ)) * Ring.kimDegStirlingFirst lam n k

private noncomputable def kimBinomSeries {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A (1 / (n.factorial : ℚ)) * (descPochhammer A n).eval lam

private def geomAltSeries (A : Type*) [CommRing A] : A⟦X⟧ :=
  PowerSeries.mk fun j ↦ (-1 : A) ^ j

private lemma coeff_kimStirlingFirstSeries {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A)
    (k n : ℕ) :
    PowerSeries.coeff n (kimStirlingFirstSeries lam k) =
      algebraMap ℚ A (1 / (n.factorial : ℚ)) * Ring.kimDegStirlingFirst lam n k :=
  PowerSeries.coeff_mk _ _

private lemma coeff_kimBinomSeries {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) (n : ℕ) :
    PowerSeries.coeff n (kimBinomSeries lam) =
      algebraMap ℚ A (1 / (n.factorial : ℚ)) * (descPochhammer A n).eval lam :=
  PowerSeries.coeff_mk _ _

private lemma coeff_geomAltSeries {A : Type*} [CommRing A] (n : ℕ) :
    PowerSeries.coeff n (geomAltSeries A) = (-1 : A) ^ n :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_kimStirlingFirstSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) (k : ℕ) :
    PowerSeries.constantCoeff (kimStirlingFirstSeries lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kimStirlingFirstSeries]
  cases k with
  | zero => simp
  | succ k => simp [Ring.kimDegStirlingFirst_zero_succ]

private lemma kimStirlingFirstSeries_zero {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) :
    kimStirlingFirstSeries lam 0 = 1 := by
  ext n
  rw [coeff_kimStirlingFirstSeries]
  cases n with
  | zero => simp
  | succ n => simp [Ring.kimDegStirlingFirst_succ_zero]

private lemma kimDegStirlingFirst_succ_one {R : Type*} [CommRing R] (lam : R) :
    ∀ m : ℕ, Ring.kimDegStirlingFirst lam (m + 1) 1 = (descPochhammer R m).eval (lam - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Ring.kimDegStirlingFirst_succ_succ, Ring.kimDegStirlingFirst_succ_zero, zero_add,
      kimDegStirlingFirst_succ_one lam m, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

private lemma eval_descPochhammer_succ_eq_mul_eval_sub_one {R : Type*} [CommRing R] (lam : R) :
    ∀ m : ℕ, (descPochhammer R (m + 1)).eval lam = lam * (descPochhammer R m).eval (lam - 1)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right R (m + 1), Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast,
      eval_descPochhammer_succ_eq_mul_eval_sub_one lam m, descPochhammer_succ_right R m,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

private lemma one_add_C_mul_kimStirlingFirstSeries_one {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) :
    1 + PowerSeries.C lam * kimStirlingFirstSeries lam 1 = kimBinomSeries lam := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, coeff_kimStirlingFirstSeries, coeff_kimBinomSeries]
  cases n with
  | zero => simp [Ring.kimDegStirlingFirst_zero_succ]
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      kimDegStirlingFirst_succ_one, eval_descPochhammer_succ_eq_mul_eval_sub_one]
    ring

private lemma one_add_X_mul_derivative_kimStirlingFirstSeries_succ {A : Type*} [CommRing A]
    [Algebra ℚ A] (lam : A) (k : ℕ) :
    (1 + PowerSeries.X) * PowerSeries.derivative (kimStirlingFirstSeries lam (k + 1)) =
      kimStirlingFirstSeries lam k +
        PowerSeries.C (((k + 1 : ℕ) : A) * lam) * kimStirlingFirstSeries lam (k + 1) := by
  ext n
  have hinv_succ (j : ℕ) :
      algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * ((j : A) + 1) =
        algebraMap ℚ A (1 / (j.factorial : ℚ)) := by
    have hj1 : ((j : A) + 1) = algebraMap ℚ A ((j : ℚ) + 1) := by simp
    rw [hj1, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hjs : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hj0, hjs]
  cases n with
  | zero =>
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_kimStirlingFirstSeries,
      Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, one_mul, mul_one,
      Ring.kimDegStirlingFirst_zero_succ, mul_zero]
    rw [Ring.kimDegStirlingFirst_succ_succ, Ring.kimDegStirlingFirst_zero_succ]
    ring
  | succ m =>
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_kimStirlingFirstSeries]
    have hd1 :
        algebraMap ℚ A (1 / ((m + 1 + 1).factorial : ℚ)) *
            Ring.kimDegStirlingFirst lam (m + 1 + 1) (k + 1) * (↑(m + 1) + 1) =
          algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) *
            Ring.kimDegStirlingFirst lam (m + 1 + 1) (k + 1) := by
      calc
        algebraMap ℚ A (1 / ((m + 1 + 1).factorial : ℚ)) *
            Ring.kimDegStirlingFirst lam (m + 1 + 1) (k + 1) * (↑(m + 1) + 1)
            = (algebraMap ℚ A (1 / ((m + 1 + 1).factorial : ℚ)) * (↑(m + 1) + 1)) *
                Ring.kimDegStirlingFirst lam (m + 1 + 1) (k + 1) := by ring
        _ = algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) *
              Ring.kimDegStirlingFirst lam (m + 1 + 1) (k + 1) := by rw [hinv_succ (m + 1)]
    have hd2 :
        algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) *
            Ring.kimDegStirlingFirst lam (m + 1) (k + 1) * ((m : A) + 1) =
          algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) *
            (((m + 1 : ℕ) : A) * Ring.kimDegStirlingFirst lam (m + 1) (k + 1)) := by
      push_cast
      ring
    rw [hd1, hd2, Ring.kimDegStirlingFirst_succ_succ lam (m + 1) k]
    ring

private lemma eq_zero_of_one_add_X_mul_derivative_eq_C_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {H : A⟦X⟧} (c : A)
    (hd : (1 + PowerSeries.X) * PowerSeries.derivative H = PowerSeries.C c * H)
    (hc : PowerSeries.constantCoeff H = 0) : H = 0 := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n H = 0 := by
    intro n
    induction n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
    | succ m ih =>
      have hn := congrArg (PowerSeries.coeff m) hd
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
        PowerSeries.coeff_C_mul, ih, mul_zero] at hn
      have hx : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative H) = 0 := by
        cases m with
        | zero => simp
        | succ r =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih, zero_mul]
      rw [hx, add_zero] at hn
      have hmul : algebraMap ℚ A (1 / ((m : ℚ) + 1)) * ((m : A) + 1) = 1 := by
        have hm1 : ((m : A) + 1) = algebraMap ℚ A ((m : ℚ) + 1) := by simp
        rw [hm1, ← map_mul, one_div_mul_cancel (by positivity), map_one]
      calc
        PowerSeries.coeff (m + 1) H
            = PowerSeries.coeff (m + 1) H *
                (algebraMap ℚ A (1 / ((m : ℚ) + 1)) * ((m : A) + 1)) := by rw [hmul, mul_one]
        _ = algebraMap ℚ A (1 / ((m : ℚ) + 1)) *
              (PowerSeries.coeff (m + 1) H * ((m : A) + 1)) := by ring
        _ = 0 := by rw [hn, mul_zero]
  ext n
  simpa using hcoeff n

private lemma kimStirlingFirstSeries_one_pow {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) :
    ∀ k : ℕ, (kimStirlingFirstSeries lam 1) ^ k = (k.factorial : A) • kimStirlingFirstSeries lam k
  | 0 => by simp [kimStirlingFirstSeries_zero]
  | k + 1 => by
    set G : A⟦X⟧ := (kimStirlingFirstSeries lam 1) ^ (k + 1)
    set H : A⟦X⟧ := ((k + 1).factorial : A) • kimStirlingFirstSeries lam (k + 1)
    have hF1 : (1 + PowerSeries.X) * PowerSeries.derivative (kimStirlingFirstSeries lam 1) =
        1 + PowerSeries.C lam * kimStirlingFirstSeries lam 1 := by
      simpa [kimStirlingFirstSeries_zero] using
        one_add_X_mul_derivative_kimStirlingFirstSeries_succ lam 0
    have hG : (1 + PowerSeries.X) * PowerSeries.derivative G =
        ((k + 1).factorial : A) • kimStirlingFirstSeries lam k +
          PowerSeries.C (((k + 1 : ℕ) : A) * lam) * G := by
      dsimp only [G]
      calc
        (1 + PowerSeries.X) * PowerSeries.derivative ((kimStirlingFirstSeries lam 1) ^ (k + 1))
            = (1 + PowerSeries.X) *
                (((k + 1 : ℕ) : A⟦X⟧) * (kimStirlingFirstSeries lam 1) ^ k *
                  PowerSeries.derivative (kimStirlingFirstSeries lam 1)) := by
              rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
        _ = ((k + 1 : ℕ) : A⟦X⟧) * (kimStirlingFirstSeries lam 1) ^ k *
              ((1 + PowerSeries.X) * PowerSeries.derivative (kimStirlingFirstSeries lam 1)) := by
              ring
        _ = PowerSeries.C ((k + 1 : ℕ) : A) * (kimStirlingFirstSeries lam 1) ^ k *
              (1 + PowerSeries.C lam * kimStirlingFirstSeries lam 1) := by
              rw [hF1, map_natCast]
        _ = PowerSeries.C ((k + 1 : ℕ) : A) * (kimStirlingFirstSeries lam 1) ^ k +
              PowerSeries.C (((k + 1 : ℕ) : A) * lam) *
                (kimStirlingFirstSeries lam 1) ^ (k + 1) := by
              rw [mul_add, mul_one, pow_succ, map_mul]
              ring
        _ = ((k + 1).factorial : A) • kimStirlingFirstSeries lam k +
              PowerSeries.C (((k + 1 : ℕ) : A) * lam) *
                (kimStirlingFirstSeries lam 1) ^ (k + 1) := by
              rw [kimStirlingFirstSeries_one_pow lam k, PowerSeries.smul_eq_C_mul,
                PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, Nat.factorial_succ,
                Nat.cast_mul]
    have hH : (1 + PowerSeries.X) * PowerSeries.derivative H =
        ((k + 1).factorial : A) • kimStirlingFirstSeries lam k +
          PowerSeries.C (((k + 1 : ℕ) : A) * lam) * H := by
      dsimp only [H]
      rw [Derivation.map_smul, mul_smul_comm,
        one_add_X_mul_derivative_kimStirlingFirstSeries_succ, smul_add, ← mul_smul_comm]
    have hdiff : (1 + PowerSeries.X) * PowerSeries.derivative (G - H) =
        PowerSeries.C (((k + 1 : ℕ) : A) * lam) * (G - H) := by
      rw [map_sub, mul_sub, hG, hH, mul_sub]
      abel
    have hc : PowerSeries.constantCoeff (G - H) = 0 := by
      simp [G, H, constantCoeff_kimStirlingFirstSeries]
    exact sub_eq_zero.mp (eq_zero_of_one_add_X_mul_derivative_eq_C_mul _ hdiff hc)

private lemma kimStirlingFirstSeries_mul_one {A : Type*} [CommRing A] [Algebra ℚ A]
    (lam : A) (k : ℕ) :
    kimStirlingFirstSeries lam k * kimStirlingFirstSeries lam 1 =
      ((k + 1 : ℕ) : A) • kimStirlingFirstSeries lam (k + 1) := by
  have hk_eq : kimStirlingFirstSeries lam k =
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • (kimStirlingFirstSeries lam 1) ^ k := by
    rw [kimStirlingFirstSeries_one_pow, smul_smul, ← map_natCast (algebraMap ℚ A), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one, one_smul]
  have hrat : algebraMap ℚ A (1 / (k.factorial : ℚ)) * ((k + 1).factorial : A) =
      ((k + 1 : ℕ) : A) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : A), ← mul_assoc,
      ← map_natCast (algebraMap ℚ A) k.factorial, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one, one_mul]
  rw [hk_eq, smul_mul_assoc, ← pow_succ, kimStirlingFirstSeries_one_pow, smul_smul, hrat]

private lemma one_add_X_mul_derivative_kimStirlingFirstSeries_succ_eq_mul_binom
    {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) (p : ℕ) :
    (1 + PowerSeries.X) * PowerSeries.derivative (kimStirlingFirstSeries lam (p + 1)) =
      kimStirlingFirstSeries lam p * kimBinomSeries lam := by
  rw [← one_add_C_mul_kimStirlingFirstSeries_one, mul_add, mul_one,
    one_add_X_mul_derivative_kimStirlingFirstSeries_succ]
  congr 1
  calc
    PowerSeries.C (((p + 1 : ℕ) : A) * lam) * kimStirlingFirstSeries lam (p + 1)
        = PowerSeries.C lam * (((p + 1 : ℕ) : A) • kimStirlingFirstSeries lam (p + 1)) := by
          rw [PowerSeries.smul_eq_C_mul, map_mul]
          ring
    _ = PowerSeries.C lam * (kimStirlingFirstSeries lam p * kimStirlingFirstSeries lam 1) := by
          rw [← kimStirlingFirstSeries_mul_one]
    _ = kimStirlingFirstSeries lam p * (PowerSeries.C lam * kimStirlingFirstSeries lam 1) := by
          ring

private lemma geomAltSeries_mul_one_add_X {A : Type*} [CommRing A] :
    geomAltSeries A * (1 + PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [mul_add, mul_one, map_add, mul_comm (geomAltSeries A) PowerSeries.X,
      PowerSeries.coeff_zero_X_mul, add_zero, coeff_geomAltSeries, pow_zero,
      PowerSeries.coeff_one, ite_eq_left rfl]
  | succ m =>
    rw [mul_add, mul_one, map_add, mul_comm (geomAltSeries A) PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, coeff_geomAltSeries, coeff_geomAltSeries, pow_succ]
    simp

private lemma derivative_kimStirlingFirstSeries_succ_eq_geomAlt_mul_binom
    {A : Type*} [CommRing A] [Algebra ℚ A] (lam : A) (p : ℕ) :
    PowerSeries.derivative (kimStirlingFirstSeries lam (p + 1)) =
      geomAltSeries A * kimStirlingFirstSeries lam p * kimBinomSeries lam := by
  calc
    PowerSeries.derivative (kimStirlingFirstSeries lam (p + 1))
        = (geomAltSeries A * (1 + PowerSeries.X)) *
            PowerSeries.derivative (kimStirlingFirstSeries lam (p + 1)) := by
          rw [geomAltSeries_mul_one_add_X, one_mul]
    _ = geomAltSeries A *
          ((1 + PowerSeries.X) * PowerSeries.derivative (kimStirlingFirstSeries lam (p + 1))) := by
          ring
    _ = geomAltSeries A * kimStirlingFirstSeries lam p * kimBinomSeries lam := by
          rw [one_add_X_mul_derivative_kimStirlingFirstSeries_succ_eq_mul_binom, mul_assoc]

private lemma eval_sub_one_descPochhammer_eq_pow_mul_degenerateDescFactorial
    {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) :
    ∀ m : ℕ, (descPochhammer K m).eval (lam - 1) =
      lam ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast,
      eval_sub_one_descPochhammer_eq_pow_mul_degenerateDescFactorial hlam m,
      degenerateDescFactorial_succ (1 / lam) 1 (m + 1), pow_succ]
    have hstep : lam * (1 - ((m + 1 : ℕ) : K) * (1 / lam)) = lam - 1 - (m : K) := by
      rw [mul_sub, mul_one, mul_comm ((m + 1 : ℕ) : K), ← mul_assoc, mul_one_div_cancel hlam,
        one_mul]
      push_cast
      ring
    linear_combination lam ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1) * hstep.symm

private lemma kimDegStirlingFirst_succ_succ_eq_double_sum_ratPoly {n p : ℕ} (hpn : p ≤ n) :
    Ring.kimDegStirlingFirst (X : ℚ[X]) (n + 1) (p + 1) =
      ∑ k ∈ Finset.Icc p n, ∑ l ∈ Finset.Icc p k,
        (-1 : ℚ[X]) ^ (k - l) * (k.choose l : ℚ[X]) * (n.choose k : ℚ[X]) *
          ((k - l).factorial : ℚ[X]) * Ring.kimDegStirlingFirst (X : ℚ[X]) l p *
          (descPochhammer ℚ[X] (n - k)).eval (X : ℚ[X]) := by
  set Y : ℚ[X] := X
  have hc := congrArg (PowerSeries.coeff n)
    (derivative_kimStirlingFirstSeries_succ_eq_geomAlt_mul_binom Y p)
  have hlhs :
      PowerSeries.coeff n (PowerSeries.derivative (kimStirlingFirstSeries Y (p + 1))) =
        algebraMap ℚ ℚ[X] (1 / (n.factorial : ℚ)) *
          Ring.kimDegStirlingFirst Y (n + 1) (p + 1) := by
    rw [PowerSeries.coeff_derivative, coeff_kimStirlingFirstSeries]
    have hrat :
        algebraMap ℚ ℚ[X] (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ[X]) + 1) =
          algebraMap ℚ ℚ[X] (1 / (n.factorial : ℚ)) := by
      have hn1 : ((n : ℚ[X]) + 1) = (algebraMap ℚ ℚ[X]) ((n : ℚ) + 1) := by
        rw [map_add, map_natCast, map_one]
      rw [hn1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hns : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hns]
    calc
      algebraMap ℚ ℚ[X] (1 / ((n + 1).factorial : ℚ)) *
          Ring.kimDegStirlingFirst Y (n + 1) (p + 1) * ((n : ℚ[X]) + 1)
          = (algebraMap ℚ ℚ[X] (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ[X]) + 1)) *
              Ring.kimDegStirlingFirst Y (n + 1) (p + 1) := by ring
      _ = algebraMap ℚ ℚ[X] (1 / (n.factorial : ℚ)) *
            Ring.kimDegStirlingFirst Y (n + 1) (p + 1) := by rw [hrat]
  have hinner : ∀ k : ℕ, p ≤ k →
      PowerSeries.coeff k (geomAltSeries ℚ[X] * kimStirlingFirstSeries Y p) =
        ∑ l ∈ Finset.Icc p k,
          (-1 : ℚ[X]) ^ (k - l) * algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ)) *
            Ring.kimDegStirlingFirst Y l p := by
    intro k hpk
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hswap_idx :
        ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (geomAltSeries ℚ[X]) *
              PowerSeries.coeff (k - i) (kimStirlingFirstSeries Y p) =
          ∑ l ∈ Finset.Ico 0 (k + 1),
            (-1 : ℚ[X]) ^ (k - l) * algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ)) *
              Ring.kimDegStirlingFirst Y l p := by
      rw [← Finset.sum_range_reflect]
      have hrange : Finset.range (k + 1) = Finset.Ico 0 (k + 1) := by ext l; simp
      rw [hrange]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ k := by have := (Finset.mem_Ico.mp hl).2; omega
      rw [show k + 1 - 1 - l = k - l by omega, Nat.sub_sub_self hlk, coeff_geomAltSeries,
        coeff_kimStirlingFirstSeries, mul_assoc]
    rw [hswap_idx, ← Finset.sum_Ico_consecutive _ (Nat.zero_le p) (Nat.le_succ_of_le hpk)]
    have hlow : ∑ l ∈ Finset.Ico 0 p,
        (-1 : ℚ[X]) ^ (k - l) * algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ)) *
          Ring.kimDegStirlingFirst Y l p = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Ring.kimDegStirlingFirst_eq_zero_of_lt Y (Finset.mem_Ico.mp hl).2, mul_zero]
    have hIcc : Finset.Ico p (k + 1) = Finset.Icc p k := by ext l; simp
    rw [hlow, zero_add, hIcc]
  have hinner_lt : ∀ k < p,
      PowerSeries.coeff k (geomAltSeries ℚ[X] * kimStirlingFirstSeries Y p) = 0 := by
    intro k hkp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : k - i < p := by omega
    rw [coeff_kimStirlingFirstSeries, Ring.kimDegStirlingFirst_eq_zero_of_lt Y hlt, mul_zero,
      mul_zero]
  have hrhs :
      PowerSeries.coeff n (geomAltSeries ℚ[X] * kimStirlingFirstSeries Y p * kimBinomSeries Y) =
        ∑ k ∈ Finset.Icc p n, ∑ l ∈ Finset.Icc p k,
          (-1 : ℚ[X]) ^ (k - l) *
            algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ) * (1 / ((n - k).factorial : ℚ))) *
            Ring.kimDegStirlingFirst Y l p * (descPochhammer ℚ[X] (n - k)).eval Y := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrange : Finset.range (n + 1) = Finset.Ico 0 (n + 1) := by ext k; simp
    rw [hrange, ← Finset.sum_Ico_consecutive _ (Nat.zero_le p) (Nat.le_succ_of_le hpn)]
    have hlow : ∑ k ∈ Finset.Ico 0 p,
        PowerSeries.coeff k (geomAltSeries ℚ[X] * kimStirlingFirstSeries Y p) *
          PowerSeries.coeff (n - k) (kimBinomSeries Y) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hinner_lt k (Finset.mem_Ico.mp hk).2, zero_mul]
    have hIcc : Finset.Ico p (n + 1) = Finset.Icc p n := by ext k; simp
    rw [hlow, zero_add, hIcc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hinner k (Finset.mem_Icc.mp hk).1, coeff_kimBinomSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]
    ring
  rw [hlhs, hrhs] at hc
  have hmul := congrArg ((n.factorial : ℚ[X]) * ·) hc
  have hlhs_clear :
      (n.factorial : ℚ[X]) *
          (algebraMap ℚ ℚ[X] (1 / (n.factorial : ℚ)) *
            Ring.kimDegStirlingFirst Y (n + 1) (p + 1)) =
        Ring.kimDegStirlingFirst Y (n + 1) (p + 1) := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ ℚ[X]) n.factorial, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one, one_mul]
  rw [hlhs_clear, Finset.mul_sum] at hmul
  refine hmul.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
  have hfac :
      (n.factorial : ℚ[X]) *
          algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ) * (1 / ((n - k).factorial : ℚ))) =
        (k.choose l : ℚ[X]) * (n.choose k : ℚ[X]) * ((k - l).factorial : ℚ[X]) := by
    rw [← map_natCast (algebraMap ℚ ℚ[X]) n.factorial, ← map_mul]
    have hq :
        (n.factorial : ℚ) * (1 / (l.factorial : ℚ) * (1 / ((n - k).factorial : ℚ))) =
          (k.choose l : ℚ) * (n.choose k : ℚ) * ((k - l).factorial : ℚ) := by
      have hc1 : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hc2 : (k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
      have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
      field_simp [hl0, hnk0]
      rw [← hc1, ← hc2]
      ring
    rw [hq]
    simp
  calc
    (n.factorial : ℚ[X]) *
        ((-1 : ℚ[X]) ^ (k - l) *
          algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ) * (1 / ((n - k).factorial : ℚ))) *
          Ring.kimDegStirlingFirst Y l p * (descPochhammer ℚ[X] (n - k)).eval Y)
        = (-1 : ℚ[X]) ^ (k - l) *
            ((n.factorial : ℚ[X]) *
              algebraMap ℚ ℚ[X] (1 / (l.factorial : ℚ) * (1 / ((n - k).factorial : ℚ)))) *
            Ring.kimDegStirlingFirst Y l p * (descPochhammer ℚ[X] (n - k)).eval Y := by ring
    _ = (-1 : ℚ[X]) ^ (k - l) * (k.choose l : ℚ[X]) * (n.choose k : ℚ[X]) *
          ((k - l).factorial : ℚ[X]) * Ring.kimDegStirlingFirst Y l p *
          (descPochhammer ℚ[X] (n - k)).eval Y := by rw [hfac]; ring

private lemma map_eval_descPochhammer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) :
    ∀ m : ℕ, f ((descPochhammer R m).eval x) = (descPochhammer S m).eval (f x)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, map_mul, map_eval_descPochhammer f x m, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_natCast, map_sub, map_natCast]

end FormalSeriesEngine

namespace Ring

/-- Shifted $\mathbb{N}$-indexed reciprocal-parameter expansion
$S_{1, \lambda}(n + 1, k + 1) = \frac{\lambda^n}{k + 1} (n + 1)!
\sum_{m=k}^{n} \frac{(\lambda^m)^{-1}}{(n + 1 - m)!} (1)_{n + 1 - m, 1 / \lambda}
\frac{S_{1, \lambda}(m, k)}{m!}$ for $\lambda \neq 0$ and $k \le n$ over a characteristic-zero
field $K$. -/
theorem kimDegStirlingFirst_succ_succ_eq_sum_Icc_div_lam
    {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    Ring.kimDegStirlingFirst lam (n + 1) (k + 1) =
      lam ^ n / ((k + 1 : ℕ) : K) * ((n + 1).factorial : K) *
        ∑ m ∈ Finset.Icc k n,
          (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
            degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
            (Ring.kimDegStirlingFirst lam m k / (m.factorial : K)) := by
  have hc := congrArg (PowerSeries.coeff (n + 1)) (kimStirlingFirstSeries_mul_one lam k)
  rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_kimStirlingFirstSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hc
  have htop : PowerSeries.coeff (n + 1) (kimStirlingFirstSeries lam k) *
      PowerSeries.coeff (n + 1 - (n + 1)) (kimStirlingFirstSeries lam 1) = 0 := by
    simp [coeff_kimStirlingFirstSeries, Ring.kimDegStirlingFirst_zero_succ]
  have hrange : Finset.range (n + 1) = Finset.Ico 0 (n + 1) := by ext m; simp
  rw [htop, add_zero, hrange,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (Nat.le_succ_of_le hkn)] at hc
  have hlow : ∑ m ∈ Finset.Ico 0 k,
      PowerSeries.coeff m (kimStirlingFirstSeries lam k) *
        PowerSeries.coeff (n + 1 - m) (kimStirlingFirstSeries lam 1) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [coeff_kimStirlingFirstSeries,
        Ring.kimDegStirlingFirst_eq_zero_of_lt lam (Finset.mem_Ico.mp hm).2, mul_zero, zero_mul]
  have hIcc : Finset.Ico k (n + 1) = Finset.Icc k n := by ext m; simp
  rw [hlow, zero_add, hIcc] at hc
  have hsum_eq :
      ∑ m ∈ Finset.Icc k n,
          PowerSeries.coeff m (kimStirlingFirstSeries lam k) *
            PowerSeries.coeff (n + 1 - m) (kimStirlingFirstSeries lam 1) =
        lam ^ n *
          ∑ m ∈ Finset.Icc k n,
            (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
              degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
              (Ring.kimDegStirlingFirst lam m k / (m.factorial : K)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hsub : n + 1 - m = (n - m) + 1 := by omega
    have hpow : lam ^ (n - m) = lam ^ n * (lam ^ m)⁻¹ := by
      have h1 : lam ^ n = lam ^ (n - m) * lam ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
      rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hlam), mul_one]
    rw [coeff_kimStirlingFirstSeries, coeff_kimStirlingFirstSeries, eq_ratCast, eq_ratCast]
    push_cast
    rw [hsub, kimDegStirlingFirst_succ_one,
      eval_sub_one_descPochhammer_eq_pow_mul_degenerateDescFactorial hlam (n - m), hpow]
    ring
  rw [hsum_eq, eq_ratCast] at hc
  have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hn1 : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
  have hc' :
      lam ^ n *
          ∑ m ∈ Finset.Icc k n,
            (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
              degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
              (Ring.kimDegStirlingFirst lam m k / (m.factorial : K)) =
        ((k + 1 : ℕ) : K) *
          (1 / ((n + 1).factorial : K) * Ring.kimDegStirlingFirst lam (n + 1) (k + 1)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hc
  calc
    Ring.kimDegStirlingFirst lam (n + 1) (k + 1)
        = ((n + 1).factorial : K) / ((k + 1 : ℕ) : K) *
            (((k + 1 : ℕ) : K) *
              (1 / ((n + 1).factorial : K) * Ring.kimDegStirlingFirst lam (n + 1) (k + 1))) := by
          field_simp [hk1, hn1]
    _ = ((n + 1).factorial : K) / ((k + 1 : ℕ) : K) *
          (lam ^ n *
            ∑ m ∈ Finset.Icc k n,
              (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
                degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
                (Ring.kimDegStirlingFirst lam m k / (m.factorial : K))) := by
          rw [← hc']
    _ = lam ^ n / ((k + 1 : ℕ) : K) * ((n + 1).factorial : K) *
          ∑ m ∈ Finset.Icc k n,
            (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
              degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
              (Ring.kimDegStirlingFirst lam m k / (m.factorial : K)) := by
          ring

/-- Reciprocal-parameter expansion
$S_{1, \lambda}(n + 1, k + 1) = \frac{\lambda^{n - 1}}{k + 1} (n + 1)!
\sum_{l=k-1}^{n-1} \frac{\lambda^{-l}}{(n - l)!} (1)_{n - l, 1 / \lambda}
\frac{S_{1, \lambda}(l + 1, k)}{(l + 1)!}$ indexed over $l \in [k - 1, n - 1] \cap \mathbb{Z}$
for $\lambda \neq 0$ and $k \le n$ over a characteristic-zero field $K$. -/
theorem kimDegStirlingFirst_succ_succ_eq_zpow_sum_Icc
    {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    Ring.kimDegStirlingFirst lam (n + 1) (k + 1) =
      lam ^ ((n : ℤ) - 1) / ((k + 1 : ℕ) : K) * ((n + 1).factorial : K) *
        ∑ l ∈ Finset.Icc ((k : ℤ) - 1) ((n : ℤ) - 1),
          lam ^ (-l) / ((((n : ℤ) - l).toNat).factorial : K) *
            degenerateDescFactorial (1 / lam) 1 (((n : ℤ) - l).toNat) *
            (Ring.kimDegStirlingFirst lam ((l + 1).toNat) k /
              (((l + 1).toNat).factorial : K)) := by
  rw [kimDegStirlingFirst_succ_succ_eq_sum_Icc_div_lam hlam hkn]
  have hbij :
      ∑ l ∈ Finset.Icc ((k : ℤ) - 1) ((n : ℤ) - 1),
          lam ^ (-l) / ((((n : ℤ) - l).toNat).factorial : K) *
            degenerateDescFactorial (1 / lam) 1 (((n : ℤ) - l).toNat) *
            (Ring.kimDegStirlingFirst lam ((l + 1).toNat) k /
              (((l + 1).toNat).factorial : K)) =
        lam *
          ∑ m ∈ Finset.Icc k n,
            (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
              degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
              (Ring.kimDegStirlingFirst lam m k / (m.factorial : K)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hkm, hmn⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ heq
      omega
    · intro l hl
      obtain ⟨hkl, hln⟩ := Finset.mem_Icc.mp hl
      exact ⟨(l + 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      have hto1 : ((m : ℤ) - 1 + 1).toNat = m := by omega
      have hto2 : ((n : ℤ) - ((m : ℤ) - 1)).toNat = n + 1 - m := by omega
      have hzpow : lam ^ (-((m : ℤ) - 1)) = lam * (lam ^ m)⁻¹ := by
        rw [show -((m : ℤ) - 1) = 1 + -(m : ℤ) by ring, zpow_add₀ hlam, zpow_one, zpow_neg,
          zpow_natCast]
      rw [hto1, hto2, hzpow]
      ring
  have houter : lam ^ ((n : ℤ) - 1) * lam = lam ^ n := by
    calc
      lam ^ ((n : ℤ) - 1) * lam = lam ^ ((n : ℤ) - 1) * lam ^ (1 : ℤ) := by rw [zpow_one]
      _ = lam ^ n := by rw [← zpow_add₀ hlam, sub_add_cancel, zpow_natCast]
  rw [hbij]
  linear_combination (1 / ((k + 1 : ℕ) : K) * ((n + 1).factorial : K) *
    ∑ m ∈ Finset.Icc k n,
      (lam ^ m)⁻¹ / ((n + 1 - m).factorial : K) *
        degenerateDescFactorial (1 / lam) 1 (n + 1 - m) *
        (Ring.kimDegStirlingFirst lam m k / (m.factorial : K))) * houter.symm

/-- Alternating double-sum identity
$S_{1, \lambda}(n + 1, p + 1) = \sum_{k=p}^{n} \sum_{l=p}^{k}
(-1)^{k - l} \binom{k}{l} \binom{n}{k} (k - l)! S_{1, \lambda}(l, p) (\lambda)_{n - k}$ for
$p \le n$ over any commutative ring $R$. -/
theorem kimDegStirlingFirst_succ_succ_eq_double_sum
    {R : Type*} [CommRing R] (lam : R) {n p : ℕ} (hpn : p ≤ n) :
    Ring.kimDegStirlingFirst lam (n + 1) (p + 1) =
      ∑ k ∈ Finset.Icc p n, ∑ l ∈ Finset.Icc p k,
        (-1 : R) ^ (k - l) * (k.choose l : R) * (n.choose k : R) *
          ((k - l).factorial : R) * Ring.kimDegStirlingFirst lam l p *
          (descPochhammer R (n - k)).eval lam := by
  let fZQ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hfZQ_X : fZQ (X : ℤ[X]) = (X : ℚ[X]) := by simp [fZQ]
  have hZ :
      Ring.kimDegStirlingFirst (X : ℤ[X]) (n + 1) (p + 1) =
        ∑ k ∈ Finset.Icc p n, ∑ l ∈ Finset.Icc p k,
          (-1 : ℤ[X]) ^ (k - l) * (k.choose l : ℤ[X]) * (n.choose k : ℤ[X]) *
            ((k - l).factorial : ℤ[X]) * Ring.kimDegStirlingFirst (X : ℤ[X]) l p *
            (descPochhammer ℤ[X] (n - k)).eval (X : ℤ[X]) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change fZQ _ = fZQ _
    rw [RingHom.map_kimDegStirlingFirst, hfZQ_X,
      kimDegStirlingFirst_succ_succ_eq_double_sum_ratPoly hpn, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, RingHom.map_kimDegStirlingFirst,
      map_eval_descPochhammer, hfZQ_X]
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) lam
  have heval := congrArg ev hZ
  have hX : ev (X : ℤ[X]) = lam := by simp [ev]
  simpa only [RingHom.map_kimDegStirlingFirst, map_sum, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_eval_descPochhammer, hX] using heval

end Ring

/-! ### Classical signed Stirling specialization and $\lambda \to 0$ limit -/

/-- Alternating factorial-binomial sum identity
$S_1(n + 1, p + 1) = \sum_{l=p}^{n} (-1)^{n - l} \binom{n}{l} (n - l)! S_1(l, p)$ for classical
signed Stirling numbers of the first kind when $p \le n$. -/
theorem Nat.signedStirlingFirst_succ_succ_eq_sum_choose_mul_factorial
    {n p : ℕ} (hpn : p ≤ n) :
    Nat.signedStirlingFirst (n + 1) (p + 1) =
      ∑ l ∈ Finset.Icc p n,
        (-1 : ℤ) ^ (n - l) * (n.choose l : ℤ) * ((n - l).factorial : ℤ) *
          Nat.signedStirlingFirst l p := by
  have h0 := Ring.kimDegStirlingFirst_succ_succ_eq_double_sum (0 : ℤ) hpn
  have hmem : n ∈ Finset.Icc p n := Finset.mem_Icc.mpr ⟨hpn, le_rfl⟩
  rw [Ring.kimDegStirlingFirst_zero_left, Int.cast_id,
    Finset.sum_eq_single n (fun k hk hkn ↦ ?_) (fun h ↦ absurd hmem h)] at h0
  · rw [h0, Nat.sub_self, descPochhammer_zero, Polynomial.eval_one, Nat.choose_self, Nat.cast_one]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Ring.kimDegStirlingFirst_zero_left, Int.cast_id]
    ring
  · have hlt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : n - k = m + 1 := by omega
    have heval0 : (descPochhammer ℤ (m + 1)).eval 0 = 0 := by
      rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    rw [hsub, heval0]
    simp

/-- Classical limit
$\lim_{\lambda \to 0} S_{1, \lambda}(n + 1, p + 1) =
\sum_{l=p}^{n} (-1)^{n - l} \binom{n}{l} (n - l)! S_1(l, p)$ over $\mathbb{R}$ for $p \le n$. -/
theorem Real.tendsto_kimDegStirlingFirst_succ_succ_zero_eq_sum
    {n p : ℕ} (hpn : p ≤ n) :
    Filter.Tendsto (fun lam : ℝ ↦ Ring.kimDegStirlingFirst lam (n + 1) (p + 1)) (𝓝 0)
      (𝓝 (∑ l ∈ Finset.Icc p n,
        (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * ((n - l).factorial : ℝ) *
          (Nat.signedStirlingFirst l p : ℝ))) := by
  have hsum :
      (Nat.signedStirlingFirst (n + 1) (p + 1) : ℝ) =
        ∑ l ∈ Finset.Icc p n,
          (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * ((n - l).factorial : ℝ) *
            (Nat.signedStirlingFirst l p : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ))
      (Nat.signedStirlingFirst_succ_succ_eq_sum_choose_mul_factorial hpn)
    simpa [Int.cast_sum] using h
  rw [← hsum]
  exact Real.tendsto_kimDegStirlingFirst_zero (n + 1) (p + 1)

end Papers.arxiv_2201_07431
