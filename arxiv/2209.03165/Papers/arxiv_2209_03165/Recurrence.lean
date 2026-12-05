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

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Nat.Fib.Basic
public import PaperLib.Algebra.LinearRecurrence.NBonacci
public import PaperLib.Algebra.LinearRecurrence.Companion
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Discriminant
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic

/-!
# $k$-Generalized Fibonacci Recurrence and Companion Operator

Formalization of the $k$-generalized Fibonacci recurrence, characteristic polynomial, standard
initial tuple, $k$-generalized Fibonacci and Fibonacci-like sequences, upstream integer and
natural-number bridges, and companion shift operators, companion matrices, and eigenvectors from
Gemino, Balsomo, Parreño-Lachica, Libre, and Nuñeza, *Formula for the $n$th $k$-Generalized
Fibonacci-like Number* (`arXiv:2209.03165v1`).

## Main declarations

* `kGenFibRecurrence`, `kGenFibCharPoly`: order-$k$ recurrence and characteristic polynomial via
  `LinearRecurrence.nBonacciRecurrence` and `LinearRecurrence.nBonacciCharPoly`, with bridges
  `kGenFibRecurrence_int_eq`, `kGenFibCharPoly_eq_map_int`, and cases $k = 2, 3, 4$.
* `kGenFibInit`, `kGenFibLike`, `kGenFib`: initial tuple $(0, \ldots, 0, 1)$, Fibonacci-like
  sequence $\mathfrak{F}_n^{(k)}$, and $k$-generalized Fibonacci sequence $F_n^{(k)}$ via
  `LinearRecurrence.nBonacci`, including `kGenFib_eq_kGenFibLike`, Eq. (23) (`kGenFibLike_self`),
  and bridges `kGenFibLike_int_eq_kGenSeq`, `kGenFib_nat_eq_kBonacci`,
  `kGenFib_three_eq_tribonacci`, and `kGenFib_int_eq_int_kGenFib`.
* `kGenFibShiftOp`, `kGenFibCompanionMatrix`, `kGenFibEigenvec`: companion operators $T_k$,
  matrices $M(T_k)$ for $k = 2, 3, 4$, Eq. (1) iteration (`kGenFibShiftOp_pow_init_eq`,
  `fibonacci_shiftOp_pow`), and eigenvector characterization `kGenFibShiftOp_eigenvec_iff`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_03165

open Finset Polynomial
open PaperLib

/-! ### Recurrence and characteristic polynomial -/

/-- The $k$-generalized Fibonacci linear recurrence of order $k$ over `K`. -/
@[expose]
def kGenFibRecurrence (K : Type*) [CommSemiring K] (k : ℕ) : LinearRecurrence K :=
  LinearRecurrence.nBonacciRecurrence K k

/-- Defining equation for `kGenFibRecurrence`. -/
theorem kGenFibRecurrence_def (K : Type*) [CommSemiring K] (k : ℕ) :
    kGenFibRecurrence K k = LinearRecurrence.nBonacciRecurrence K k := rfl

/-- The order of `kGenFibRecurrence K k` is `k`. -/
@[simp, grind =]
theorem kGenFibRecurrence_order (K : Type*) [CommSemiring K] (k : ℕ) :
    (kGenFibRecurrence K k).order = k := LinearRecurrence.nBonacciRecurrence_order K k

/-- Every coefficient of `kGenFibRecurrence K k` is `1`. -/
@[simp, grind =]
theorem kGenFibRecurrence_coeffs (K : Type*) [CommSemiring K] (k : ℕ) (i : Fin k) :
    (kGenFibRecurrence K k).coeffs i = 1 := LinearRecurrence.nBonacciRecurrence_coeffs K k i

/-- Over `ℤ`, `kGenFibRecurrence ℤ k` coincides with `LinearRecurrence.kGenFibRecurrence k`. -/
theorem kGenFibRecurrence_int_eq (k : ℕ) :
    kGenFibRecurrence ℤ k = LinearRecurrence.kGenFibRecurrence k := rfl

/-- A sequence `u : ℕ → K` solves `kGenFibRecurrence K k` iff
`u (n + k) = ∑ i : Fin k, u (n + i)` for all `n : ℕ`. -/
theorem isSolution_kGenFibRecurrence_iff (K : Type*) [CommSemiring K] (k : ℕ) (u : ℕ → K) :
    (kGenFibRecurrence K k).IsSolution u ↔ ∀ n, u (n + k) = ∑ i : Fin k, u (n + i) := by
  rw [kGenFibRecurrence_def, LinearRecurrence.nBonacciRecurrence_def]
  simp [LinearRecurrence.IsSolution]

/-- The characteristic polynomial of `kGenFibRecurrence K k`. -/
@[expose]
noncomputable def kGenFibCharPoly (K : Type*) [CommRing K] (k : ℕ) : Polynomial K :=
  LinearRecurrence.nBonacciCharPoly K k

/-- Defining equation for `kGenFibCharPoly`. -/
theorem kGenFibCharPoly_def (K : Type*) [CommRing K] (k : ℕ) :
    kGenFibCharPoly K k = LinearRecurrence.nBonacciCharPoly K k := rfl

/-- The characteristic polynomial of `kGenFibRecurrence K k` equals `kGenFibCharPoly K k`. -/
theorem charPoly_kGenFibRecurrence (K : Type*) [CommRing K] (k : ℕ) :
    (kGenFibRecurrence K k).charPoly = kGenFibCharPoly K k :=
  LinearRecurrence.charPoly_nBonacciRecurrence K k

/-- Explicit formula `X ^ k - ∑ i : Fin k, X ^ (i : ℕ)` for `kGenFibCharPoly K k`. -/
theorem kGenFibCharPoly_eq (K : Type*) [CommRing K] (k : ℕ) :
    kGenFibCharPoly K k = Polynomial.X ^ k - ∑ i : Fin k, Polynomial.X ^ (i : ℕ) := by
  rw [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_def, Fin.sum_univ_eq_sum_range]

/-- `kGenFibCharPoly K k` is the image of `Polynomial.kGenFibCharPoly k` under
`Int.castRingHom K`. -/
theorem kGenFibCharPoly_eq_map_int (K : Type*) [CommRing K] (k : ℕ) :
    kGenFibCharPoly K k = (Polynomial.kGenFibCharPoly k).map (Int.castRingHom K) := by
  rw [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_def, Polynomial.kGenFibCharPoly_map]

/-- The characteristic polynomial `kGenFibCharPoly K k` is monic. -/
theorem kGenFibCharPoly_monic (K : Type*) [CommRing K] (k : ℕ) : (kGenFibCharPoly K k).Monic :=
  LinearRecurrence.nBonacciCharPoly_monic K k

/-- Over a nontrivial commutative ring, `kGenFibCharPoly K k` has natural degree `k`. -/
@[simp]
theorem kGenFibCharPoly_natDegree (K : Type*) [CommRing K] [Nontrivial K] (k : ℕ) :
    (kGenFibCharPoly K k).natDegree = k := LinearRecurrence.nBonacciCharPoly_natDegree K k

/-- For `k = 2`, the characteristic polynomial is `X ^ 2 - X - 1`. -/
theorem kGenFibCharPoly_two (K : Type*) [CommRing K] :
    kGenFibCharPoly K 2 = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  simp only [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  ring

/-- For `k = 3`, the characteristic polynomial is `X ^ 3 - X ^ 2 - X - 1`. -/
theorem kGenFibCharPoly_three (K : Type*) [CommRing K] :
    kGenFibCharPoly K 3 = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
  simp only [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  ring

/-- For `k = 4`, the characteristic polynomial is `X ^ 4 - X ^ 3 - X ^ 2 - X - 1`. -/
theorem kGenFibCharPoly_four (K : Type*) [CommRing K] :
    kGenFibCharPoly K 4 =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
  simp only [kGenFibCharPoly_def, LinearRecurrence.nBonacciCharPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  ring

/-! ### Standard initial tuple and generalized Fibonacci sequences -/

/-- The standard initial tuple `(0, ..., 0, 1)` of length `k`. -/
@[expose]
def kGenFibInit (K : Type*) [Semiring K] (k : ℕ) : Fin k → K :=
  fun i : Fin k ↦ if (i : ℕ) + 1 = k then 1 else 0

/-- Defining equation for `kGenFibInit`. -/
theorem kGenFibInit_def (K : Type*) [Semiring K] (k : ℕ) :
    kGenFibInit K k = fun i : Fin k ↦ if (i : ℕ) + 1 = k then 1 else 0 := rfl

/-- Coordinate formula for `kGenFibInit K k i`. -/
@[simp, grind =]
theorem kGenFibInit_apply (K : Type*) [Semiring K] (k : ℕ) (i : Fin k) :
    kGenFibInit K k i = if (i : ℕ) + 1 = k then 1 else 0 := rfl

/-- Every coordinate of `kGenFibInit K k` before index `k - 1` vanishes. -/
theorem kGenFibInit_eq_zero_of_lt {K : Type*} [Semiring K] {k : ℕ} {i : Fin k}
    (hi : (i : ℕ) + 1 < k) : kGenFibInit K k i = 0 := by simp [Nat.ne_of_lt hi]

/-- The last coordinate of `kGenFibInit K (k + 1)` equals `1`. -/
theorem kGenFibInit_last (K : Type*) [Semiring K] (k : ℕ) :
    kGenFibInit K (k + 1) (Fin.last k) = 1 := by simp

/-- The $k$-generalized Fibonacci-like sequence with arbitrary initial tuple `t : Fin k → K`. -/
@[expose]
noncomputable def kGenFibLike {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) : ℕ → K :=
  (kGenFibRecurrence K k).mkSol t

/-- Defining equation for `kGenFibLike`. -/
theorem kGenFibLike_def {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) :
    kGenFibLike k t = (kGenFibRecurrence K k).mkSol t := rfl

/-- The sequence `kGenFibLike k t` is a solution of `kGenFibRecurrence K k`. -/
theorem isSolution_kGenFibLike {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) :
    (kGenFibRecurrence K k).IsSolution (kGenFibLike k t) := (kGenFibRecurrence K k).is_sol_mkSol t

/-- On the first `k` indices `i : Fin k`, `kGenFibLike k t` agrees with `t`. -/
@[simp, grind =]
theorem kGenFibLike_init {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) (i : Fin k) :
    kGenFibLike k t i = t i := (kGenFibRecurrence K k).mkSol_eq_init t i

/-- For `n < k`, `kGenFibLike k t n` equals `t ⟨n, hn⟩`. -/
theorem kGenFibLike_lt {K : Type*} [CommSemiring K] {k : ℕ} (t : Fin k → K) {n : ℕ}
    (hn : n < k) : kGenFibLike k t n = t ⟨n, hn⟩ := kGenFibLike_init k t ⟨n, hn⟩

/-- Forward recurrence relation for `kGenFibLike`. -/
theorem kGenFibLike_add_order {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) (n : ℕ) :
    kGenFibLike k t (n + k) = ∑ i : Fin k, kGenFibLike k t (n + i) :=
  (isSolution_kGenFibRecurrence_iff K k (kGenFibLike k t)).mp (isSolution_kGenFibLike k t) n

/-- Base-case sum identity (Eq. 23): `kGenFibLike k t k` equals `∑ i : Fin k, t i`. -/
theorem kGenFibLike_self {K : Type*} [CommSemiring K] (k : ℕ) (t : Fin k → K) :
    kGenFibLike k t k = ∑ i : Fin k, t i := by simpa using kGenFibLike_add_order k t 0

/-- Backward recurrence relation for `kGenFibLike` when `k ≤ n`. -/
theorem kGenFibLike_rec {K : Type*} [CommSemiring K] {k : ℕ} (t : Fin k → K) {n : ℕ}
    (hn : k ≤ n) : kGenFibLike k t n = ∑ j ∈ Finset.Icc 1 k, kGenFibLike k t (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [kGenFibLike_add_order, Fin.sum_univ_eq_sum_range (fun i ↦ kGenFibLike k t (m + i)) k,
    ← Finset.sum_range_reflect (fun i ↦ kGenFibLike k t (m + i)) k,
    ← Finset.Ico_add_one_right_eq_Icc 1 k, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1; omega

/-- Any solution `u` of `kGenFibRecurrence K k` agreeing with `t` on `Fin k` equals
`kGenFibLike k t`. -/
theorem eq_kGenFibLike_of_isSolution {K : Type*} [CommSemiring K] {k : ℕ} {u : ℕ → K}
    {t : Fin k → K} (hu : (kGenFibRecurrence K k).IsSolution u)
    (ht : ∀ i : Fin k, u i = t i) (n : ℕ) : u n = kGenFibLike k t n :=
  (kGenFibRecurrence K k).eq_mk_of_is_sol_of_eq_init hu ht n

/-- Ring homomorphisms commute with `kGenFibLike`. -/
theorem kGenFibLike_map {K L : Type*} [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (k : ℕ) (t : Fin k → K) (n : ℕ) : kGenFibLike k (f ∘ t) n = f (kGenFibLike k t n) := by
  symm
  refine eq_kGenFibLike_of_isSolution (u := fun m ↦ f (kGenFibLike k t m)) ?_ (fun i ↦ ?_) n
  · rw [isSolution_kGenFibRecurrence_iff]; intro m; rw [kGenFibLike_add_order, map_sum]
  · rw [kGenFibLike_init, Function.comp_apply]

/-- Over `ℤ`, for `2 ≤ k`, `kGenFibLike k t n` coincides with `Int.kGenSeq k t (n + 2 - k)`. -/
theorem kGenFibLike_int_eq_kGenSeq {k : ℕ} (hk : 2 ≤ k) (t : Fin k → ℤ) (n : ℕ) :
    kGenFibLike k t n = Int.kGenSeq k t ((n : ℤ) + 2 - (k : ℤ)) := by
  symm
  refine eq_kGenFibLike_of_isSolution
    (u := fun m : ℕ ↦ Int.kGenSeq k t ((m : ℤ) + 2 - (k : ℤ))) ?_ (fun i ↦ ?_) n
  · have hsol := Int.isSolution_kGenFibRecurrence_kGenSeq hk t (2 - (k : ℤ))
    rw [← kGenFibRecurrence_int_eq] at hsol
    refine (isSolution_kGenFibRecurrence_iff ℤ k _).mpr fun m ↦ ?_
    have hm := (LinearRecurrence.isSolution_kGenFibRecurrence_iff k _).mp hsol m
    simpa [add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using hm
  · exact Int.kGenSeq_init hk t i

/-- The $k$-generalized Fibonacci sequence with initial tuple `(0, ..., 0, 1)`. -/
@[expose]
def kGenFib (K : Type*) [CommSemiring K] (k : ℕ) : ℕ → K :=
  fun n ↦ (LinearRecurrence.nBonacci k n : K)

/-- Defining equation for `kGenFib`. -/
theorem kGenFib_def (K : Type*) [CommSemiring K] (k : ℕ) :
    kGenFib K k = fun n ↦ (LinearRecurrence.nBonacci k n : K) := rfl

/-- Evaluation formula for `kGenFib`. -/
@[simp, grind =]
theorem kGenFib_apply (K : Type*) [CommSemiring K] (k n : ℕ) :
    kGenFib K k n = (LinearRecurrence.nBonacci k n : K) := rfl

/-- The sequence `kGenFib K k` is a solution of `kGenFibRecurrence K k`. -/
theorem isSolution_kGenFib (K : Type*) [CommSemiring K] (k : ℕ) :
    (kGenFibRecurrence K k).IsSolution (kGenFib K k) := LinearRecurrence.isSolution_nBonacci K k

/-- For every `k : ℕ` (including `k = 0`), `kGenFib K k` equals
`kGenFibLike k (kGenFibInit K k)`. -/
theorem kGenFib_eq_kGenFibLike (K : Type*) [CommSemiring K] (k : ℕ) :
    kGenFib K k = kGenFibLike k (kGenFibInit K k) := by
  ext n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsol := (isSolution_kGenFibRecurrence_iff K 0 _).mp
      (isSolution_kGenFibLike 0 (kGenFibInit K 0)) n
    simpa using hsol.symm
  · refine eq_kGenFibLike_of_isSolution (isSolution_kGenFib K k) (fun i ↦ ?_) n
    rw [kGenFib_apply, kGenFibInit_apply]
    split_ifs with hi
    · have hik : (i : ℕ) = k - 1 := by omega
      rw [hik, LinearRecurrence.nBonacci_pred hk, Nat.cast_one]
    · rw [LinearRecurrence.nBonacci_lt (by omega), Nat.cast_zero]

/-- For `n + 1 < k`, the `n`-th $k$-generalized Fibonacci number vanishes. -/
theorem kGenFib_eq_zero_of_lt {K : Type*} [CommSemiring K] {k n : ℕ} (hn : n + 1 < k) :
    kGenFib K k n = 0 := by
      rw [kGenFib_apply, LinearRecurrence.nBonacci_lt (by omega), Nat.cast_zero]

/-- For `1 ≤ k`, the `(k - 1)`-st $k$-generalized Fibonacci number equals `1`. -/
theorem kGenFib_pred_eq_one {K : Type*} [CommSemiring K] {k : ℕ} (hk : 1 ≤ k) :
    kGenFib K k (k - 1) = 1 := by
      rw [kGenFib_apply, LinearRecurrence.nBonacci_pred hk, Nat.cast_one]

/-- Forward recurrence relation for `kGenFib`. -/
theorem kGenFib_add_order (K : Type*) [CommSemiring K] (k n : ℕ) :
    kGenFib K k (n + k) = ∑ i : Fin k, kGenFib K k (n + i) :=
  (isSolution_kGenFibRecurrence_iff K k (kGenFib K k)).mp (isSolution_kGenFib K k) n

/-- Backward recurrence relation for `kGenFib` when `k ≤ n`. -/
theorem kGenFib_rec {K : Type*} [CommSemiring K] {k n : ℕ} (hn : k ≤ n) :
    kGenFib K k n = ∑ j ∈ Finset.Icc 1 k, kGenFib K k (n - j) := by
  rw [kGenFib_eq_kGenFibLike, kGenFibLike_rec (kGenFibInit K k) hn]

/-- For `k = 2`, the $k$-generalized Fibonacci sequence over `ℕ` coincides with `Nat.fib`. -/
theorem kGenFib_two_eq_nat_fib (n : ℕ) : kGenFib ℕ 2 n = Nat.fib n := by
  rw [kGenFib_apply, Nat.cast_id, LinearRecurrence.nBonacci_two_eq_fib]

/-- Over `ℕ`, `kGenFib ℕ k n` coincides with `Nat.kBonacci k n`. -/
theorem kGenFib_nat_eq_kBonacci (k n : ℕ) : kGenFib ℕ k n = Nat.kBonacci k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [kGenFib_eq_kGenFibLike]; symm
    refine eq_kGenFibLike_of_isSolution (u := Nat.kBonacci k) ?_ (fun i ↦ ?_) n
    · rw [isSolution_kGenFibRecurrence_iff]; intro m
      rw [Nat.kBonacci_add_eq_sum hk m, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ Nat.kBonacci k (m + i)) k).symm
    · rw [kGenFibInit_apply]; split_ifs with hi
      · have hik : (i : ℕ) = k - 1 := by omega
        rw [hik, Nat.kBonacci_sub_one hk]
      · exact Nat.kBonacci_eq_zero_of_lt (by omega)

/-- For `k = 3`, `kGenFib ℕ 3 n` coincides with `Nat.tribonacci n`. -/
theorem kGenFib_three_eq_tribonacci (n : ℕ) : kGenFib ℕ 3 n = Nat.tribonacci n := by
  rw [kGenFib_nat_eq_kBonacci, Nat.tribonacci_def]

/-- Over `ℤ`, for `2 ≤ k`, `kGenFib ℤ k n` coincides with `Int.kGenFib k (n + 2 - k)`. -/
theorem kGenFib_int_eq_int_kGenFib {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    kGenFib ℤ k n = Int.kGenFib k ((n : ℤ) + 2 - (k : ℤ)) := by
  rw [kGenFib_eq_kGenFibLike, kGenFibLike_int_eq_kGenSeq hk, Int.kGenFib_def, kGenFibInit_def]

/-- Casting `kGenFib ℕ k n` into a commutative semiring `K` yields `kGenFib K k n`. -/
theorem kGenFib_cast (K : Type*) [CommSemiring K] (k n : ℕ) :
    (kGenFib ℕ k n : K) = kGenFib K k n := rfl

/-! ### Companion shift operator, companion matrix, and eigenvectors -/

/-- The companion shift linear endomorphism `T_k` on `Fin k → K`. -/
@[expose]
noncomputable def kGenFibShiftOp (K : Type*) [CommSemiring K] (k : ℕ) :
    (Fin k → K) →ₗ[K] (Fin k → K) := (kGenFibRecurrence K k).tupleSucc

/-- Defining equation for `kGenFibShiftOp`. -/
theorem kGenFibShiftOp_def (K : Type*) [CommSemiring K] (k : ℕ) :
    kGenFibShiftOp K k = (kGenFibRecurrence K k).tupleSucc := rfl

private lemma kGenFibShiftOp_apply (K : Type*) [CommSemiring K] (k : ℕ) (x : Fin k → K)
    (i : Fin k) :
    kGenFibShiftOp K k x i =
      if hi : (i : ℕ) + 1 < k then x ⟨(i : ℕ) + 1, hi⟩ else ∑ j : Fin k, x j := by
  split_ifs with hi
  · exact (kGenFibRecurrence K k).tupleSucc_apply_of_lt x hi
  · refine ((kGenFibRecurrence K k).tupleSucc_apply_of_not_lt x hi).trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (kGenFibRecurrence K k).coeffs j = 1 := kGenFibRecurrence_coeffs K k ⟨j.1, j.2⟩
    rw [hj, one_mul]

/-- For `k = 2`, `kGenFibShiftOp K 2` maps `![x, y]` to `![y, x + y]`. -/
theorem kGenFibShiftOp_two_apply (K : Type*) [CommSemiring K] (x y : K) :
    kGenFibShiftOp K 2 ![x, y] = ![y, x + y] := by
  ext i; rw [kGenFibShiftOp_apply]; fin_cases i <;> simp [Fin.sum_univ_two]

/-- For `k = 3`, `kGenFibShiftOp K 3` maps `![x, y, z]` to `![y, z, x + y + z]`. -/
theorem kGenFibShiftOp_three_apply (K : Type*) [CommSemiring K] (x y z : K) :
    kGenFibShiftOp K 3 ![x, y, z] = ![y, z, x + y + z] := by
  ext i; rw [kGenFibShiftOp_apply]; fin_cases i <;> simp [Fin.sum_univ_three]

/-- For `k = 4`, `kGenFibShiftOp K 4` maps `![w, x, y, z]` to `![x, y, z, w + x + y + z]`. -/
theorem kGenFibShiftOp_four_apply (K : Type*) [CommSemiring K] (w x y z : K) :
    kGenFibShiftOp K 4 ![w, x, y, z] = ![x, y, z, w + x + y + z] := by
  ext i; rw [kGenFibShiftOp_apply]; fin_cases i <;> simp [Fin.sum_univ_four]

/-- Iterating `kGenFibShiftOp K k` `n` times on `t` shifts the window of `kGenFibLike k t`. -/
theorem kGenFibShiftOp_pow_apply (K : Type*) [CommSemiring K] (k n : ℕ) (t : Fin k → K)
    (i : Fin k) : ((kGenFibShiftOp K k ^ n) t) i = kGenFibLike k t (n + i) := by
  have hinit : (fun j : Fin k ↦ kGenFibLike k t j) = t := funext (kGenFibLike_init k t)
  calc ((kGenFibShiftOp K k ^ n) t) i
      = ((kGenFibShiftOp K k ^ n) (fun j : Fin k ↦ kGenFibLike k t j)) i := by rw [hinit]
    _ = kGenFibLike k t (n + i) := (isSolution_kGenFibLike k t).tupleSucc_pow_apply n i

/-- Vector form of `kGenFibShiftOp_pow_apply`. -/
theorem kGenFibShiftOp_pow_apply_eq (K : Type*) [CommSemiring K] (k n : ℕ) (t : Fin k → K) :
    (kGenFibShiftOp K k ^ n) t = fun i : Fin k ↦ kGenFibLike k t (n + i) :=
  funext (kGenFibShiftOp_pow_apply K k n t)

/-- Iterating `kGenFibShiftOp K k` `n` times on `kGenFibInit K k` shifts `kGenFib K k`. -/
theorem kGenFibShiftOp_pow_init (K : Type*) [CommSemiring K] (k n : ℕ) (i : Fin k) :
    ((kGenFibShiftOp K k ^ n) (kGenFibInit K k)) i = kGenFib K k (n + i) := by
  rw [kGenFibShiftOp_pow_apply, ← kGenFib_eq_kGenFibLike]

/-- Vector form (Eq. 1) of `kGenFibShiftOp_pow_init`. -/
theorem kGenFibShiftOp_pow_init_eq (K : Type*) [CommSemiring K] (k n : ℕ) :
    (kGenFibShiftOp K k ^ n) (kGenFibInit K k) = fun i : Fin k ↦ kGenFib K k (n + i) :=
  funext (kGenFibShiftOp_pow_init K k n)

/-- Iterating `kGenFibShiftOp ℝ 2` `n` times on `![0, 1]` yields
`![(Nat.fib n : ℝ), (Nat.fib (n + 1) : ℝ)]`. -/
theorem fibonacci_shiftOp_pow (n : ℕ) :
    (kGenFibShiftOp ℝ 2 ^ n) ![0, 1] = ![(Nat.fib n : ℝ), (Nat.fib (n + 1) : ℝ)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, kGenFibShiftOp_two_apply, Nat.fib_add_two]; norm_num

/-- The `k × k` companion matrix of `kGenFibRecurrence K k`. -/
@[expose]
noncomputable def kGenFibCompanionMatrix (K : Type*) [CommRing K] (k : ℕ) :
    Matrix (Fin k) (Fin k) K := (kGenFibRecurrence K k).companionMatrix

/-- Defining equation for `kGenFibCompanionMatrix`. -/
theorem kGenFibCompanionMatrix_def (K : Type*) [CommRing K] (k : ℕ) :
    kGenFibCompanionMatrix K k = (kGenFibRecurrence K k).companionMatrix := rfl

/-- Converting `kGenFibCompanionMatrix K k` to a linear map recovers `kGenFibShiftOp K k`. -/
@[simp]
theorem toLin'_kGenFibCompanionMatrix (K : Type*) [CommRing K] (k : ℕ) :
    Matrix.toLin' (kGenFibCompanionMatrix K k) = kGenFibShiftOp K k :=
  (kGenFibRecurrence K k).toLin'_companionMatrix

/-- Multiplying `kGenFibCompanionMatrix K k` by `x` computes `kGenFibShiftOp K k x`. -/
@[simp, grind =]
theorem mulVec_kGenFibCompanionMatrix (K : Type*) [CommRing K] (k : ℕ) (x : Fin k → K) :
    (kGenFibCompanionMatrix K k).mulVec x = kGenFibShiftOp K k x :=
  (kGenFibRecurrence K k).mulVec_companionMatrix x

private lemma kGenFibCompanionMatrix_apply (K : Type*) [CommRing K] (k : ℕ) (i j : Fin k) :
    kGenFibCompanionMatrix K k i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1 else if (i : ℕ) + 1 = k then 1 else 0 := by
  have hj : (j : ℕ) < k := j.isLt
  by_cases hi : (i : ℕ) + 1 < k
  · refine ((kGenFibRecurrence K k).companionMatrix_apply_of_lt hi j).trans ?_
    have heq : ((⟨(i : ℕ) + 1, hi⟩ : Fin (kGenFibRecurrence K k).order) = j) ↔
        (i : ℕ) + 1 = (j : ℕ) := Fin.ext_iff
    have hne : (i : ℕ) + 1 ≠ k := by omega
    simp only [heq]
    split_ifs <;> rfl
  · refine ((kGenFibRecurrence K k).companionMatrix_apply_of_not_lt hi j).trans ?_
    split_ifs <;> first | exact kGenFibRecurrence_coeffs K k ⟨j.1, j.2⟩ | omega

/-- Explicit `2 × 2` Fibonacci companion matrix `!![0, 1; 1, 1]`. -/
theorem kGenFibCompanionMatrix_two (K : Type*) [CommRing K] :
    kGenFibCompanionMatrix K 2 = !![0, 1; 1, 1] := by
  ext i j; rw [kGenFibCompanionMatrix_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` Tribonacci companion matrix `!![0, 1, 0; 0, 0, 1; 1, 1, 1]`. -/
theorem kGenFibCompanionMatrix_three (K : Type*) [CommRing K] :
    kGenFibCompanionMatrix K 3 = !![0, 1, 0; 0, 0, 1; 1, 1, 1] := by
  ext i j; rw [kGenFibCompanionMatrix_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Tetrabonacci companion matrix. -/
theorem kGenFibCompanionMatrix_four (K : Type*) [CommRing K] :
    kGenFibCompanionMatrix K 4 = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 1, 1] := by
  ext i j; rw [kGenFibCompanionMatrix_apply]; fin_cases i <;> fin_cases j <;> simp

/-- The characteristic polynomial of `kGenFibShiftOp K k` equals `kGenFibCharPoly K k`. -/
theorem charpoly_kGenFibShiftOp (K : Type*) [CommRing K] (k : ℕ) :
    (kGenFibShiftOp K k).charpoly = kGenFibCharPoly K k :=
  ((kGenFibRecurrence K k).charpoly_tupleSucc).trans (charPoly_kGenFibRecurrence K k)

/-- The characteristic polynomial of `kGenFibCompanionMatrix K k` equals `kGenFibCharPoly K k`. -/
theorem charpoly_kGenFibCompanionMatrix (K : Type*) [CommRing K] (k : ℕ) :
    (kGenFibCompanionMatrix K k).charpoly = kGenFibCharPoly K k :=
  ((kGenFibRecurrence K k).charpoly_companionMatrix).trans (charPoly_kGenFibRecurrence K k)

/-- The Vandermonde eigenvector `(1, lam m, lam m ^ 2, ..., lam m ^ (k - 1))`. -/
@[expose]
def kGenFibEigenvec {K : Type*} [CommSemiring K] {k : ℕ} (lam : Fin k → K) (m : Fin k) :
    Fin k → K := fun i : Fin k ↦ lam m ^ (i : ℕ)

/-- Defining equation for `kGenFibEigenvec`. -/
theorem kGenFibEigenvec_def {K : Type*} [CommSemiring K] {k : ℕ} (lam : Fin k → K) (m : Fin k) :
    kGenFibEigenvec lam m = fun i : Fin k ↦ lam m ^ (i : ℕ) := rfl

/-- Coordinate formula for `kGenFibEigenvec`. -/
@[simp, grind =]
theorem kGenFibEigenvec_apply {K : Type*} [CommSemiring K] {k : ℕ} (lam : Fin k → K)
    (m i : Fin k) : kGenFibEigenvec lam m i = lam m ^ (i : ℕ) := rfl

/-- `kGenFibEigenvec lam m` is an eigenvector of `kGenFibShiftOp K k` with eigenvalue `lam m` iff
`lam m` is a root of `kGenFibCharPoly K k`. -/
theorem kGenFibShiftOp_eigenvec_iff {K : Type*} [CommRing K] {k : ℕ} (lam : Fin k → K)
    (m : Fin k) :
    kGenFibShiftOp K k (kGenFibEigenvec lam m) = lam m • kGenFibEigenvec lam m ↔
      (kGenFibCharPoly K k).IsRoot (lam m) := by
  constructor
  · intro h
    cases k with
    | zero => exact Fin.elim0 m
    | succ k' =>
      have hlast := congr_fun h ⟨k', Nat.lt_succ_self k'⟩
      rw [kGenFibShiftOp_apply, Pi.smul_apply, smul_eq_mul] at hlast
      split_ifs at hlast with hnot
      · simp at hnot
      · simp only [kGenFibEigenvec_apply, ← pow_succ'] at hlast
        rw [Polynomial.IsRoot, kGenFibCharPoly_eq, Polynomial.eval_sub, Polynomial.eval_X_pow,
          Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_X_pow]
        exact sub_eq_zero.mpr hlast.symm
  · intro hlam
    rw [Polynomial.IsRoot, kGenFibCharPoly_eq, Polynomial.eval_sub, Polynomial.eval_X_pow,
      Polynomial.eval_finsetSum] at hlam
    simp only [Polynomial.eval_X_pow] at hlam
    have hsum : ∑ j : Fin k, lam m ^ (j : ℕ) = lam m ^ k := (sub_eq_zero.mp hlam).symm
    ext i
    rw [kGenFibShiftOp_apply, Pi.smul_apply, smul_eq_mul, kGenFibEigenvec_apply, ← pow_succ']
    split_ifs with hi
    · simp
    · have hi_eq : (i : ℕ) + 1 = k := by omega
      rw [hi_eq]; simpa using hsum

/-- Whenever `lam m` is a root of `kGenFibCharPoly K k`, `kGenFibEigenvec lam m` is an
eigenvector of `kGenFibShiftOp K k` with eigenvalue `lam m`. -/
theorem kGenFibShiftOp_eigenvec {K : Type*} [CommRing K] {k : ℕ} (lam : Fin k → K) (m : Fin k)
    (hlam : (kGenFibCharPoly K k).IsRoot (lam m)) :
    kGenFibShiftOp K k (kGenFibEigenvec lam m) = lam m • kGenFibEigenvec lam m :=
  (kGenFibShiftOp_eigenvec_iff lam m).mpr hlam

/-- Iterating `kGenFibShiftOp K k` `n` times scales `kGenFibEigenvec lam m` by `lam m ^ n`. -/
theorem kGenFibShiftOp_pow_eigenvec {K : Type*} [CommRing K] {k : ℕ} (lam : Fin k → K)
    (m : Fin k) (n : ℕ) (hlam : (kGenFibCharPoly K k).IsRoot (lam m)) :
    (kGenFibShiftOp K k ^ n) (kGenFibEigenvec lam m) =
      (lam m ^ n) • kGenFibEigenvec lam m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, kGenFibShiftOp_eigenvec lam m hlam,
      smul_smul, ← pow_succ]

end Papers.arxiv_2209_03165
