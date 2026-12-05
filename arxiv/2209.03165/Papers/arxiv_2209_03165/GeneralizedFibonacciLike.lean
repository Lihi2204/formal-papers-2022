module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Alexis B. Gemino, Alexander J.
   Balsomo, Geneveve M. Parreño-Lachica, Dave Ryll B. Libre, Marc Raniel A. Nuñeza, "Formula for
   the $n$th $k$-Generalized Fibonacci-like Number", arXiv:2209.03165 (v1),
   https://arxiv.org/abs/2209.03165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03165.Recurrence
public import Papers.arxiv_2209_03165.RootsAndLagrange
public import PaperLib.Algebra.LinearRecurrence.BinetOperator

/-!
# Closed-Form Formulas for $k$-Generalized Fibonacci-like Sequences

Formalization of the Binet-type closed-form formulas for $k$-generalized Fibonacci-like sequences
$\mathfrak{F}_n^{(k)}$ with arbitrary initial terms, the $1$-indexed summation form (Eq. 22,
Theorem 2), the companion shift eigenvector expansions (Methods, Eqs. 1–3), specializations for
$k = 2, 3, 4$, and complex nondegenerate root existence witnesses under standard Lean axioms.

## Main declarations

* `kGenFibLikeCoeff`, `kGenFibLikeCoeff_def`, `kGenFibLikeCoeff_apply`,
  `kGenFibLikeCoeff_eq_sum_weightPoly`, `kGenFibLikeCoeff_init`
* `kGenFibLike_formula_of_injective`, `kGenFibLike_formula`, `kGenFibLike_formula_Icc`,
  `kGenFibLike_formula_complex`, `kGenFibLike_formula_real_cast_complex`
* `kGenFibLikeInit_eq_sum_eigenvec`, `kGenFibLikeWindow_eq_sum_eigenvec`,
  `kGenFibLikeTuple_eq_sum_eigenvec`
* `fibonacciLike_formula`, `fibonacciLike_formula_of_ne`, `tribonacciLike_formula`,
  `tribonacciLike_formula_of_ne`, `tetrabonacciLike_formula`, `tetrabonacciLike_formula_of_ne`
* `exists_nondegenerate_kGenFibLike_complex`, `exists_nondegenerate_fibonacciLike_complex`,
  `exists_nondegenerate_tribonacciLike_complex`, `exists_nondegenerate_tetrabonacciLike_complex`

## Source notes

* See `Papers/arxiv-2209.03165/README.md` under `## Formalization Notes` for details on source
  discrepancies.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_03165

/-! ### Binet coefficients and general closed-form formulas -/

/-- The Binet expansion coefficient associated with the `m`-th characteristic root `lam m` and
initial tuple `t : Fin k → K` for a $k$-generalized Fibonacci-like sequence. -/
@[expose] def kGenFibLikeCoeff {K : Type*} [Field K] (k : ℕ) (t : Fin k → K) (lam : Fin k → K)
    (m : Fin k) : K :=
  (∑ p : Fin k,
    (lam m ^ (k - 1 - (p : ℕ)) -
      ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) * t p) /
    ∏ j ∈ Finset.univ.erase m, (lam m - lam j)

/-- Definitional unfolding lemma for `kGenFibLikeCoeff`. -/
theorem kGenFibLikeCoeff_def {K : Type*} [Field K] (k : ℕ) (t : Fin k → K) (lam : Fin k → K)
    (m : Fin k) :
    kGenFibLikeCoeff k t lam m =
      (∑ p : Fin k,
        (lam m ^ (k - 1 - (p : ℕ)) -
          ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) * t p) /
        ∏ j ∈ Finset.univ.erase m, (lam m - lam j) :=
  rfl

/-- Evaluation formula for `kGenFibLikeCoeff`. -/
@[simp, grind =]
theorem kGenFibLikeCoeff_apply {K : Type*} [Field K] (k : ℕ) (t : Fin k → K) (lam : Fin k → K)
    (m : Fin k) :
    kGenFibLikeCoeff k t lam m =
      (∑ p : Fin k,
        (lam m ^ (k - 1 - (p : ℕ)) -
          ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) * t p) /
        ∏ j ∈ Finset.univ.erase m, (lam m - lam j) :=
  rfl

/-- Expression for `kGenFibLikeCoeff` in terms of the initial-condition weight polynomials
`fibLikeWeightPoly`. -/
theorem kGenFibLikeCoeff_eq_sum_weightPoly {K : Type*} [Field K] (k : ℕ) (t : Fin k → K)
    (lam : Fin k → K) (m : Fin k) :
    kGenFibLikeCoeff k t lam m =
      (∑ p : Fin k, (fibLikeWeightPoly K k (p : ℕ)).eval (lam m) * t p) /
        ∏ j ∈ Finset.univ.erase m, (lam m - lam j) := by
  simp only [kGenFibLikeCoeff_apply, fibLikeWeightPoly_eval]

private lemma kGenFibLike_formula_of_injective_aux {K : Type*} [Field K] {k : ℕ}
    (t : Fin k → K) {lam : Fin k → K} (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin k, (kGenFibCharPoly K k).IsRoot (lam m)) (n : ℕ) :
    kGenFibLike k t n = ∑ m : Fin k, kGenFibLikeCoeff k t lam m * lam m ^ n := by
  let u : ℕ → K := LinearRecurrence.binetSeq (kGenFibLikeCoeff k t lam) lam
  have hu : (kGenFibRecurrence K k).IsSolution u :=
    LinearRecurrence.isSolution_binetSeq fun m ↦ by
      rw [charPoly_kGenFibRecurrence]; exact hroots m
  have hinit : ∀ i : Fin k, u i = t i := fun i ↦ by
    simp only [u, LinearRecurrence.binetSeq_apply, kGenFibLikeCoeff_eq_sum_weightPoly]
    have hterm : ∀ m : Fin k,
        ((∑ p : Fin k, (fibLikeWeightPoly K k (p : ℕ)).eval (lam m) * t p) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * lam m ^ (i : ℕ) =
          ∑ p : Fin k, ((lam m ^ (i : ℕ) * (fibLikeWeightPoly K k (p : ℕ)).eval (lam m)) /
            ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * t p := fun m ↦ by
      rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have horth : ∀ p : Fin k,
        (∑ m : Fin k, ((lam m ^ (i : ℕ) * (fibLikeWeightPoly K k (p : ℕ)).eval (lam m)) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * t p) =
          if p = i then t p else 0 := fun p ↦ by
      rw [← Finset.sum_mul,
        sum_X_pow_mul_fibLikeWeightPoly_div_prod_sub hinj hroots i.isLt p.isLt]
      split_ifs with h1 h2 h2
      · exact one_mul _
      · exact absurd (Fin.ext h1.symm) h2
      · exact absurd (congrArg Fin.val h2.symm) h1
      · exact zero_mul _
    simp_rw [horth]; simp
  simpa only [u, LinearRecurrence.binetSeq_apply] using
    (eq_kGenFibLike_of_isSolution hu hinit n).symm

/-- Closed-form Binet formula for `kGenFibLike k t n` over any field `K` (`1 ≤ k`) given `k`
pairwise distinct characteristic roots `lam : Fin k → K`. -/
theorem kGenFibLike_formula_of_injective {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (t : Fin k → K) {lam : Fin k → K} (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin k, (kGenFibCharPoly K k).IsRoot (lam m)) (n : ℕ) :
    kGenFibLike k t n = ∑ m : Fin k, kGenFibLikeCoeff k t lam m * lam m ^ n := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k' => exact kGenFibLike_formula_of_injective_aux t hinj hroots n

/-- General closed-form formula for the `n`-th $k$-generalized Fibonacci-like number over a
characteristic-zero field `K` (`2 ≤ k`) whenever `kGenFibCharPoly K k` splits over `lam`. -/
theorem kGenFibLike_formula {K : Type*} [Field K] [CharZero K] (k : ℕ) (hk : 2 ≤ k)
    (t : Fin k → K) (lam : Fin k → K)
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    kGenFibLike k t n =
      ∑ m : Fin k,
        ((∑ p : Fin k,
            (lam m ^ (k - 1 - (p : ℕ)) -
              ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) * t p) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * lam m ^ n := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff lam).mp hlam
  simpa only [kGenFibLikeCoeff_apply] using
    kGenFibLike_formula_of_injective (by omega) t hinj hroots n

/-- One-indexed `Finset.Icc 1 k` closed-form formula for the `n`-th $k$-generalized Fibonacci-like
number over a characteristic-zero field `K` (`2 ≤ k`). -/
theorem kGenFibLike_formula_Icc {K : Type*} [Field K] [CharZero K] (k : ℕ) (hk : 2 ≤ k)
    (t : Fin k → K) (lam : Fin k → K)
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    kGenFibLike k t n =
      ∑ m : Fin k,
        ((∑ p ∈ (Finset.Icc 1 k).attach,
            (lam m ^ (k - p.1) -
              ∑ i ∈ Finset.Icc 1 (k - p.1), lam m ^ ((k - p.1) - i)) *
              t ⟨p.1 - 1, by have hp := Finset.mem_Icc.mp p.2; omega⟩) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * lam m ^ n := by
  rw [kGenFibLike_formula k hk t lam hlam n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  refine Finset.sum_bij
    (fun (p : Fin k) _ ↦ ⟨(p : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, p.isLt⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj (Subtype.ext_iff.mp hab)))
    (fun q _ ↦ ⟨⟨q.1 - 1, by have hq := Finset.mem_Icc.mp q.2; omega⟩, Finset.mem_univ _,
      Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp q.2).1)⟩)
    (fun p _ ↦ by
      simp only [Nat.add_sub_cancel]
      rw [show k - ((p : ℕ) + 1) = k - 1 - (p : ℕ) by omega])

/-- Complex closed-form formula for the `n`-th $k$-generalized Fibonacci-like number (`2 ≤ k`). -/
theorem kGenFibLike_formula_complex (k : ℕ) (hk : 2 ≤ k) (t : Fin k → ℂ) (lam : Fin k → ℂ)
    (hlam : kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    kGenFibLike k t n =
      ∑ m : Fin k,
        ((∑ p : Fin k,
            (lam m ^ (k - 1 - (p : ℕ)) -
              ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) * t p) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * lam m ^ n :=
  kGenFibLike_formula k hk t lam hlam n

/-- Complex closed-form representation for a real $k$-generalized Fibonacci-like sequence
(`2 ≤ k`). -/
theorem kGenFibLike_formula_real_cast_complex (k : ℕ) (hk : 2 ≤ k) (t : Fin k → ℝ)
    (lam : Fin k → ℂ)
    (hlam : kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    ((kGenFibLike k t n : ℝ) : ℂ) =
      ∑ m : Fin k,
        ((∑ p : Fin k,
            (lam m ^ (k - 1 - (p : ℕ)) -
              ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) *
              (t p : ℂ)) /
          ∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * lam m ^ n :=
  (@kGenFibLike_map ℝ ℂ _ _ Complex.ofRealHom k t n).symm.trans
    (kGenFibLike_formula_complex k hk (Complex.ofRealHom ∘ t) lam hlam n)

/-- For the standard initial tuple `kGenFibInit K k` (`1 ≤ k`), the Binet coefficient reduces to
`(∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹`. -/
theorem kGenFibLikeCoeff_init {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) (lam : Fin k → K)
    (m : Fin k) :
    kGenFibLikeCoeff k (kGenFibInit K k) lam m =
      (∏ j ∈ Finset.univ.erase m, (lam m - lam j))⁻¹ := by
  rw [kGenFibLikeCoeff_apply]
  let p₀ : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hnum :
      ∑ p : Fin k,
        (lam m ^ (k - 1 - (p : ℕ)) -
          ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) *
          kGenFibInit K k p = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    have hfirst :
        (lam m ^ (k - 1 - (p₀ : ℕ)) -
          ∑ i ∈ Finset.Icc 1 (k - 1 - (p₀ : ℕ)), lam m ^ ((k - 1 - (p₀ : ℕ)) - i)) *
          kGenFibInit K k p₀ = 1 := by
      simp [p₀, Nat.sub_add_cancel hk]
    have hrest :
        ∑ p ∈ Finset.univ.erase p₀,
          (lam m ^ (k - 1 - (p : ℕ)) -
            ∑ i ∈ Finset.Icc 1 (k - 1 - (p : ℕ)), lam m ^ ((k - 1 - (p : ℕ)) - i)) *
            kGenFibInit K k p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hlt : (p : ℕ) + 1 < k := by
          have hne : (p : ℕ) ≠ k - 1 := fun h ↦ (Finset.mem_erase.mp hp).1 (Fin.ext h)
          omega
        rw [kGenFibInit_eq_zero_of_lt hlt, mul_zero]
    rw [hfirst, hrest, add_zero]
  rw [hnum, one_div]

/-! ### Companion shift operator window and tuple expansions -/

/-- Expansion of the initial vector `t : Fin k → K` (`2 ≤ k`) as a linear combination of the
Vandermonde eigenvectors `kGenFibEigenvec lam`. -/
theorem kGenFibLikeInit_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (t : Fin k → K) {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m))) :
    t = ∑ m : Fin k, kGenFibLikeCoeff k t lam m • kGenFibEigenvec lam m := by
  ext i
  rw [← kGenFibLike_init k t i]
  simpa only [kGenFibLikeCoeff_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    kGenFibEigenvec_apply] using kGenFibLike_formula k hk t lam hlam i

/-- Spectral decomposition of the `n`-th iterate `(kGenFibShiftOp K k ^ n) t` in the Vandermonde
eigenvector basis `kGenFibEigenvec lam` (`2 ≤ k`). -/
theorem kGenFibLikeWindow_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (t : Fin k → K) {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    (kGenFibShiftOp K k ^ n) t =
      ∑ m : Fin k, (kGenFibLikeCoeff k t lam m * lam m ^ n) • kGenFibEigenvec lam m := by
  conv_lhs => rw [kGenFibLikeInit_eq_sum_eigenvec hk t hlam]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, kGenFibShiftOp_pow_eigenvec lam m n
    (((kGenFibCharPoly_eq_prod_iff lam).mp hlam).2 m), smul_smul]

/-- Vector tuple expansion for `kGenFibLike k t` (`2 ≤ k`) expressing
`fun i : Fin k ↦ kGenFibLike k t (n + i)` as a linear combination of `kGenFibEigenvec lam`. -/
theorem kGenFibLikeTuple_eq_sum_eigenvec {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (t : Fin k → K) {lam : Fin k → K}
    (hlam : kGenFibCharPoly K k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)))
    (n : ℕ) :
    (fun i : Fin k ↦ kGenFibLike k t (n + i)) =
      ∑ m : Fin k, (kGenFibLikeCoeff k t lam m * lam m ^ n) • kGenFibEigenvec lam m := by
  rw [← kGenFibShiftOp_pow_apply_eq]
  exact kGenFibLikeWindow_eq_sum_eigenvec hk t hlam n

/-! ### Low-order specializations ($k = 2, 3, 4$) -/

private lemma kGenFibLike_fin2_eq {K : Type*} [Field K] (t0 t1 : K) {lam : Fin 2 → K}
    (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin 2, (kGenFibCharPoly K 2).IsRoot (lam m)) (n : ℕ) :
    kGenFibLike 2 ![t0, t1] n =
      (((lam 0 - 1) * t0 + t1) / (lam 0 - lam 1)) * lam 0 ^ n +
        (((lam 1 - 1) * t0 + t1) / (lam 1 - lam 0)) * lam 1 ^ n := by
  rw [kGenFibLike_formula_of_injective (by decide) ![t0, t1] hinj hroots n]
  simp [kGenFibLikeCoeff_apply, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]

private lemma kGenFibLike_fin3_eq {K : Type*} [Field K] (t0 t1 t2 : K) {lam : Fin 3 → K}
    (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin 3, (kGenFibCharPoly K 3).IsRoot (lam m)) (n : ℕ) :
    kGenFibLike 3 ![t0, t1, t2] n =
      (((lam 0 ^ 2 - lam 0 - 1) * t0 + (lam 0 - 1) * t1 + t2) /
          ((lam 0 - lam 1) * (lam 0 - lam 2))) * lam 0 ^ n +
        (((lam 1 ^ 2 - lam 1 - 1) * t0 + (lam 1 - 1) * t1 + t2) /
          ((lam 1 - lam 0) * (lam 1 - lam 2))) * lam 1 ^ n +
        (((lam 2 ^ 2 - lam 2 - 1) * t0 + (lam 2 - 1) * t1 + t2) /
          ((lam 2 - lam 0) * (lam 2 - lam 1))) * lam 2 ^ n := by
  rw [kGenFibLike_formula_of_injective (by decide) ![t0, t1, t2] hinj hroots n]
  simp [kGenFibLikeCoeff_apply, Fin.sum_univ_three, show Finset.Icc 1 2 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  ring

private lemma kGenFibLike_fin4_eq {K : Type*} [Field K] (t0 t1 t2 t3 : K) {lam : Fin 4 → K}
    (hinj : Function.Injective lam)
    (hroots : ∀ m : Fin 4, (kGenFibCharPoly K 4).IsRoot (lam m)) (n : ℕ) :
    kGenFibLike 4 ![t0, t1, t2, t3] n =
      (((lam 0 ^ 3 - lam 0 ^ 2 - lam 0 - 1) * t0 + (lam 0 ^ 2 - lam 0 - 1) * t1 +
        (lam 0 - 1) * t2 + t3) / ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3))) *
          lam 0 ^ n +
      (((lam 1 ^ 3 - lam 1 ^ 2 - lam 1 - 1) * t0 + (lam 1 ^ 2 - lam 1 - 1) * t1 +
        (lam 1 - 1) * t2 + t3) / ((lam 1 - lam 0) * (lam 1 - lam 2) * (lam 1 - lam 3))) *
          lam 1 ^ n +
      (((lam 2 ^ 3 - lam 2 ^ 2 - lam 2 - 1) * t0 + (lam 2 ^ 2 - lam 2 - 1) * t1 +
        (lam 2 - 1) * t2 + t3) / ((lam 2 - lam 0) * (lam 2 - lam 1) * (lam 2 - lam 3))) *
          lam 2 ^ n +
      (((lam 3 ^ 3 - lam 3 ^ 2 - lam 3 - 1) * t0 + (lam 3 ^ 2 - lam 3 - 1) * t1 +
        (lam 3 - 1) * t2 + t3) / ((lam 3 - lam 0) * (lam 3 - lam 1) * (lam 3 - lam 2))) *
          lam 3 ^ n := by
  rw [kGenFibLike_formula_of_injective (by decide) ![t0, t1, t2, t3] hinj hroots n]
  simp [kGenFibLikeCoeff_apply, Fin.sum_univ_four,
    show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
    show (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide]
  ring

/-- Closed-form formula for the `n`-th Fibonacci-like number (`k = 2`) with initial terms `t0, t1`
from a linear factorization of `X ^ 2 - X - 1`. -/
theorem fibonacciLike_formula {K : Type*} [Field K] [CharZero K] (t0 t1 lam1 lam2 : K)
    (hlam : Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2))
    (n : ℕ) :
    kGenFibLike 2 ![t0, t1] n =
      (((lam1 - 1) * t0 + t1) / (lam1 - lam2)) * lam1 ^ n +
        (((lam2 - 1) * t0 + t1) / (lam2 - lam1)) * lam2 ^ n := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff ![lam1, lam2]).mp <| by
    rw [kGenFibCharPoly_two, Fin.prod_univ_two]; exact hlam
  exact kGenFibLike_fin2_eq t0 t1 hinj hroots n

/-- Closed-form formula for the `n`-th Fibonacci-like number (`k = 2`) from distinct roots
`lam1 ≠ lam2` of `X ^ 2 - X - 1`. -/
theorem fibonacciLike_formula_of_ne {K : Type*} [Field K] (t0 t1 lam1 lam2 : K)
    (h1 : lam1 ^ 2 - lam1 - 1 = 0) (h2 : lam2 ^ 2 - lam2 - 1 = 0) (hne : lam1 ≠ lam2)
    (n : ℕ) :
    kGenFibLike 2 ![t0, t1] n =
      (((lam1 - 1) * t0 + t1) / (lam1 - lam2)) * lam1 ^ n +
        (((lam2 - 1) * t0 + t1) / (lam2 - lam1)) * lam2 ^ n :=
  kGenFibLike_fin2_eq t0 t1 (lam := ![lam1, lam2])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun m ↦ by rw [Polynomial.IsRoot.def, kGenFibCharPoly_two]; fin_cases m <;> simp [h1, h2]) n

/-- Closed-form formula for the `n`-th Tribonacci-like number (`k = 3`) with initial terms
`t0, t1, t2` from a linear factorization of `X ^ 3 - X ^ 2 - X - 1`. -/
theorem tribonacciLike_formula {K : Type*} [Field K] [CharZero K] (t0 t1 t2 lam1 lam2 lam3 : K)
    (hlam : Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam3))
    (n : ℕ) :
    kGenFibLike 3 ![t0, t1, t2] n =
      (((lam1 ^ 2 - lam1 - 1) * t0 + (lam1 - 1) * t1 + t2) /
          ((lam1 - lam2) * (lam1 - lam3))) * lam1 ^ n +
        (((lam2 ^ 2 - lam2 - 1) * t0 + (lam2 - 1) * t1 + t2) /
          ((lam2 - lam1) * (lam2 - lam3))) * lam2 ^ n +
        (((lam3 ^ 2 - lam3 - 1) * t0 + (lam3 - 1) * t1 + t2) /
          ((lam3 - lam1) * (lam3 - lam2))) * lam3 ^ n := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff ![lam1, lam2, lam3]).mp <| by
    rw [kGenFibCharPoly_three, Fin.prod_univ_three]; exact hlam
  exact kGenFibLike_fin3_eq t0 t1 t2 hinj hroots n

/-- Closed-form formula for the `n`-th Tribonacci-like number (`k = 3`) from pairwise distinct roots
`lam1, lam2, lam3` of `X ^ 3 - X ^ 2 - X - 1`. -/
theorem tribonacciLike_formula_of_ne {K : Type*} [Field K] (t0 t1 t2 lam1 lam2 lam3 : K)
    (h1 : lam1 ^ 3 - lam1 ^ 2 - lam1 - 1 = 0)
    (h2 : lam2 ^ 3 - lam2 ^ 2 - lam2 - 1 = 0)
    (h3 : lam3 ^ 3 - lam3 ^ 2 - lam3 - 1 = 0)
    (h12 : lam1 ≠ lam2) (h13 : lam1 ≠ lam3) (h23 : lam2 ≠ lam3) (n : ℕ) :
    kGenFibLike 3 ![t0, t1, t2] n =
      (((lam1 ^ 2 - lam1 - 1) * t0 + (lam1 - 1) * t1 + t2) /
          ((lam1 - lam2) * (lam1 - lam3))) * lam1 ^ n +
        (((lam2 ^ 2 - lam2 - 1) * t0 + (lam2 - 1) * t1 + t2) /
          ((lam2 - lam1) * (lam2 - lam3))) * lam2 ^ n +
        (((lam3 ^ 2 - lam3 - 1) * t0 + (lam3 - 1) * t1 + t2) /
          ((lam3 - lam1) * (lam3 - lam2))) * lam3 ^ n :=
  kGenFibLike_fin3_eq t0 t1 t2 (lam := ![lam1, lam2, lam3])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun m ↦ by
      rw [Polynomial.IsRoot.def, kGenFibCharPoly_three]; fin_cases m <;> simp [h1, h2, h3]) n

/-- Closed-form formula for the `n`-th Tetrabonacci-like number (`k = 4`) with initial terms
`t0, t1, t2, t3` from a linear factorization of `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`. -/
theorem tetrabonacciLike_formula {K : Type*} [Field K] [CharZero K]
    (t0 t1 t2 t3 lam1 lam2 lam3 lam4 : K)
    (hlam : Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4))
    (n : ℕ) :
    kGenFibLike 4 ![t0, t1, t2, t3] n =
      (((lam1 ^ 3 - lam1 ^ 2 - lam1 - 1) * t0 + (lam1 ^ 2 - lam1 - 1) * t1 +
        (lam1 - 1) * t2 + t3) / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4))) * lam1 ^ n +
      (((lam2 ^ 3 - lam2 ^ 2 - lam2 - 1) * t0 + (lam2 ^ 2 - lam2 - 1) * t1 +
        (lam2 - 1) * t2 + t3) / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4))) * lam2 ^ n +
      (((lam3 ^ 3 - lam3 ^ 2 - lam3 - 1) * t0 + (lam3 ^ 2 - lam3 - 1) * t1 +
        (lam3 - 1) * t2 + t3) / ((lam3 - lam1) * (lam3 - lam2) * (lam3 - lam4))) * lam3 ^ n +
      (((lam4 ^ 3 - lam4 ^ 2 - lam4 - 1) * t0 + (lam4 ^ 2 - lam4 - 1) * t1 +
        (lam4 - 1) * t2 + t3) / ((lam4 - lam1) * (lam4 - lam2) * (lam4 - lam3))) * lam4 ^ n := by
  obtain ⟨hinj, hroots⟩ := (kGenFibCharPoly_eq_prod_iff ![lam1, lam2, lam3, lam4]).mp <| by
    rw [kGenFibCharPoly_four, Fin.prod_univ_four]; exact hlam
  exact kGenFibLike_fin4_eq t0 t1 t2 t3 hinj hroots n

/-- Closed-form formula for the `n`-th Tetrabonacci-like number (`k = 4`) from pairwise distinct
roots `lam1, lam2, lam3, lam4` of `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`. -/
theorem tetrabonacciLike_formula_of_ne {K : Type*} [Field K]
    (t0 t1 t2 t3 lam1 lam2 lam3 lam4 : K)
    (h1 : lam1 ^ 4 - lam1 ^ 3 - lam1 ^ 2 - lam1 - 1 = 0)
    (h2 : lam2 ^ 4 - lam2 ^ 3 - lam2 ^ 2 - lam2 - 1 = 0)
    (h3 : lam3 ^ 4 - lam3 ^ 3 - lam3 ^ 2 - lam3 - 1 = 0)
    (h4 : lam4 ^ 4 - lam4 ^ 3 - lam4 ^ 2 - lam4 - 1 = 0)
    (h12 : lam1 ≠ lam2) (h13 : lam1 ≠ lam3) (h14 : lam1 ≠ lam4)
    (h23 : lam2 ≠ lam3) (h24 : lam2 ≠ lam4) (h34 : lam3 ≠ lam4) (n : ℕ) :
    kGenFibLike 4 ![t0, t1, t2, t3] n =
      (((lam1 ^ 3 - lam1 ^ 2 - lam1 - 1) * t0 + (lam1 ^ 2 - lam1 - 1) * t1 +
        (lam1 - 1) * t2 + t3) / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4))) * lam1 ^ n +
      (((lam2 ^ 3 - lam2 ^ 2 - lam2 - 1) * t0 + (lam2 ^ 2 - lam2 - 1) * t1 +
        (lam2 - 1) * t2 + t3) / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4))) * lam2 ^ n +
      (((lam3 ^ 3 - lam3 ^ 2 - lam3 - 1) * t0 + (lam3 ^ 2 - lam3 - 1) * t1 +
        (lam3 - 1) * t2 + t3) / ((lam3 - lam1) * (lam3 - lam2) * (lam3 - lam4))) * lam3 ^ n +
      (((lam4 ^ 3 - lam4 ^ 2 - lam4 - 1) * t0 + (lam4 ^ 2 - lam4 - 1) * t1 +
        (lam4 - 1) * t2 + t3) / ((lam4 - lam1) * (lam4 - lam2) * (lam4 - lam3))) * lam4 ^ n :=
  kGenFibLike_fin4_eq t0 t1 t2 t3 (lam := ![lam1, lam2, lam3, lam4])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun m ↦ by
      rw [Polynomial.IsRoot.def, kGenFibCharPoly_four]; fin_cases m <;> simp [h1, h2, h3, h4]) n

/-! ### Unconditional complex root existence and formula instantiation -/

/-- For every `k ≥ 2` and any initial tuple `t : Fin k → ℂ`, there exists a tuple of `k` pairwise
distinct complex roots of `kGenFibCharPoly ℂ k` factoring `kGenFibCharPoly ℂ k` and yielding the
closed-form Binet representation for `kGenFibLike k t`. -/
theorem exists_nondegenerate_kGenFibLike_complex (k : ℕ) (hk : 2 ≤ k) (t : Fin k → ℂ) :
    ∃ lam : Fin k → ℂ,
      Function.Injective lam ∧
      (∀ m : Fin k, (kGenFibCharPoly ℂ k).IsRoot (lam m)) ∧
      kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) ∧
      ∀ n : ℕ, kGenFibLike k t n = ∑ m : Fin k, kGenFibLikeCoeff k t lam m * lam m ^ n := by
  obtain ⟨lam, hinj, hroots⟩ := exists_injective_roots_kGenFibCharPoly_complex k
  have hlam : kGenFibCharPoly ℂ k = ∏ m : Fin k, (Polynomial.X - Polynomial.C (lam m)) :=
    (kGenFibCharPoly_eq_prod_iff lam).mpr ⟨hinj, hroots⟩
  exact ⟨lam, hinj, hroots, hlam,
    fun n ↦ kGenFibLike_formula_of_injective (by omega) t hinj hroots n⟩

/-- Complex existence witness of two distinct roots of `X ^ 2 - X - 1` instantiating the closed-form
Fibonacci-like formula for arbitrary complex initial terms `t0, t1`. -/
theorem exists_nondegenerate_fibonacciLike_complex (t0 t1 : ℂ) :
    ∃ lam1 lam2 : ℂ,
      lam1 ≠ lam2 ∧ lam1 ^ 2 - lam1 - 1 = 0 ∧ lam2 ^ 2 - lam2 - 1 = 0 ∧
      Polynomial.X ^ 2 - Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) ∧
      ∀ n : ℕ, kGenFibLike 2 ![t0, t1] n =
        (((lam1 - 1) * t0 + t1) / (lam1 - lam2)) * lam1 ^ n +
          (((lam2 - 1) * t0 + t1) / (lam2 - lam1)) * lam2 ^ n := by
  obtain ⟨lam, hinj, hroots, hprod, _⟩ :=
    exists_nondegenerate_kGenFibLike_complex 2 (by decide) ![t0, t1]
  have hr : ∀ m : Fin 2, lam m ^ 2 - lam m - 1 = 0 := fun m ↦ by
    simpa [kGenFibCharPoly_two] using (hroots m).eq_zero
  have hfac : Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) := by
    rw [← kGenFibCharPoly_two ℂ, hprod, Fin.prod_univ_two]
  exact ⟨lam 0, lam 1, hinj.ne (by decide), hr 0, hr 1, hfac,
    fibonacciLike_formula t0 t1 (lam 0) (lam 1) hfac⟩

/-- Complex existence witness of three pairwise distinct roots of `X ^ 3 - X ^ 2 - X - 1`
instantiating the closed-form Tribonacci-like formula for arbitrary complex initial terms. -/
theorem exists_nondegenerate_tribonacciLike_complex (t0 t1 t2 : ℂ) :
    ∃ lam1 lam2 lam3 : ℂ,
      lam1 ≠ lam2 ∧ lam1 ≠ lam3 ∧ lam2 ≠ lam3 ∧
      lam1 ^ 3 - lam1 ^ 2 - lam1 - 1 = 0 ∧ lam2 ^ 3 - lam2 ^ 2 - lam2 - 1 = 0 ∧
      lam3 ^ 3 - lam3 ^ 2 - lam3 - 1 = 0 ∧
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
          (Polynomial.X - Polynomial.C lam3) ∧
      ∀ n : ℕ, kGenFibLike 3 ![t0, t1, t2] n =
        (((lam1 ^ 2 - lam1 - 1) * t0 + (lam1 - 1) * t1 + t2) /
            ((lam1 - lam2) * (lam1 - lam3))) * lam1 ^ n +
          (((lam2 ^ 2 - lam2 - 1) * t0 + (lam2 - 1) * t1 + t2) /
            ((lam2 - lam1) * (lam2 - lam3))) * lam2 ^ n +
          (((lam3 ^ 2 - lam3 - 1) * t0 + (lam3 - 1) * t1 + t2) /
            ((lam3 - lam1) * (lam3 - lam2))) * lam3 ^ n := by
  obtain ⟨lam, hinj, hroots, hprod, _⟩ :=
    exists_nondegenerate_kGenFibLike_complex 3 (by decide) ![t0, t1, t2]
  have hr : ∀ m : Fin 3, lam m ^ 3 - lam m ^ 2 - lam m - 1 = 0 := fun m ↦ by
    simpa [kGenFibCharPoly_three] using (hroots m).eq_zero
  have hfac : Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
        (Polynomial.X - Polynomial.C (lam 2)) := by
    rw [← kGenFibCharPoly_three ℂ, hprod, Fin.prod_univ_three]
  exact ⟨lam 0, lam 1, lam 2, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hr 0, hr 1, hr 2, hfac, tribonacciLike_formula t0 t1 t2 (lam 0) (lam 1) (lam 2) hfac⟩

/-- Complex existence witness of four pairwise distinct roots of `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`
instantiating the closed-form Tetrabonacci-like formula for arbitrary complex initial terms. -/
theorem exists_nondegenerate_tetrabonacciLike_complex (t0 t1 t2 t3 : ℂ) :
    ∃ lam1 lam2 lam3 lam4 : ℂ,
      lam1 ≠ lam2 ∧ lam1 ≠ lam3 ∧ lam1 ≠ lam4 ∧ lam2 ≠ lam3 ∧ lam2 ≠ lam4 ∧ lam3 ≠ lam4 ∧
      lam1 ^ 4 - lam1 ^ 3 - lam1 ^ 2 - lam1 - 1 = 0 ∧
      lam2 ^ 4 - lam2 ^ 3 - lam2 ^ 2 - lam2 - 1 = 0 ∧
      lam3 ^ 4 - lam3 ^ 3 - lam3 ^ 2 - lam3 - 1 = 0 ∧
      lam4 ^ 4 - lam4 ^ 3 - lam4 ^ 2 - lam4 - 1 = 0 ∧
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C lam2) *
          (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4) ∧
      ∀ n : ℕ, kGenFibLike 4 ![t0, t1, t2, t3] n =
        (((lam1 ^ 3 - lam1 ^ 2 - lam1 - 1) * t0 + (lam1 ^ 2 - lam1 - 1) * t1 +
          (lam1 - 1) * t2 + t3) / ((lam1 - lam2) * (lam1 - lam3) * (lam1 - lam4))) * lam1 ^ n +
        (((lam2 ^ 3 - lam2 ^ 2 - lam2 - 1) * t0 + (lam2 ^ 2 - lam2 - 1) * t1 +
          (lam2 - 1) * t2 + t3) / ((lam2 - lam1) * (lam2 - lam3) * (lam2 - lam4))) * lam2 ^ n +
        (((lam3 ^ 3 - lam3 ^ 2 - lam3 - 1) * t0 + (lam3 ^ 2 - lam3 - 1) * t1 +
          (lam3 - 1) * t2 + t3) / ((lam3 - lam1) * (lam3 - lam2) * (lam3 - lam4))) * lam3 ^ n +
        (((lam4 ^ 3 - lam4 ^ 2 - lam4 - 1) * t0 + (lam4 ^ 2 - lam4 - 1) * t1 +
          (lam4 - 1) * t2 + t3) / ((lam4 - lam1) * (lam4 - lam2) * (lam4 - lam3))) *
            lam4 ^ n := by
  obtain ⟨lam, hinj, hroots, hprod, _⟩ :=
    exists_nondegenerate_kGenFibLike_complex 4 (by decide) ![t0, t1, t2, t3]
  have hr : ∀ m : Fin 4, lam m ^ 4 - lam m ^ 3 - lam m ^ 2 - lam m - 1 = 0 := fun m ↦ by
    simpa [kGenFibCharPoly_four] using (hroots m).eq_zero
  have hfac : Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
        (Polynomial.X - Polynomial.C (lam 2)) * (Polynomial.X - Polynomial.C (lam 3)) := by
    rw [← kGenFibCharPoly_four ℂ, hprod, Fin.prod_univ_four]
  exact ⟨lam 0, lam 1, lam 2, lam 3, hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hr 0, hr 1, hr 2, hr 3, hfac,
    tetrabonacciLike_formula t0 t1 t2 t3 (lam 0) (lam 1) (lam 2) (lam 3) hfac⟩

end Papers.arxiv_2209_03165
