module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v2),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.ForwardDifference
public import PaperLib.Algebra.LinearRecurrence.Closure
public import PaperLib.Algebra.LinearRecurrence.Decimation
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Polynomial and $C$-Finite Sequences

This module formalizes Sections 2.1 and 2.2 of Tipaluck Krityakierne and Thotsaporn Aek
Thanatipanonda, *"Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
$C$-finite, holonomic, and $C^2$-finite sequences"* (`arXiv:2201.08035v2`), in Lean with standard
axioms.

## Main declarations

* **Section 2.1 (Polynomial sequences)**: `shiftOp`, `shiftOp_sub_one_pow_apply`, `IsPolySeqOfDeg`,
  `IsPolySeq`, `vandermondeNatNodes`, `det_vandermondeNatNodes_ne_zero`,
  `existsUnique_vandermonde_poly_coeffs`, `eq_eval_of_isPolySeqOfDeg_of_eval_eq_le`,
  `isPolySeqOfDeg_iff_shiftOp_sub_one_pow_eq_zero`,
  `eq_sum_choose_shiftOp_sub_one_pow_of_isPolySeqOfDeg`, `isPolySeqOfDeg_sum_pow`,
  `polySeqNumerator`, `isPolySeqOfDeg_generatingFunction`, `isPolySeqOfDeg_of_generatingFunction`,
  `IsPolySeqOfDeg.{add,mul,cauchy,partialSum,subseq}`, `sumSqSeq`, `sumSqSeq_eq_factored`,
  `sumSqSeq_eq_choose`, `sumSqSeq_generatingFunction`.
* **Section 2.2 ($C$-finite sequences)**: `IsCFiniteOfOrder`, `IsCFiniteOfOrderLe`,
  `IsPolySeqOfDeg.isCFiniteOfOrder`, `hankelMatrix`, `existsUnique_hankel_recurrence_coeffs`,
  `eq_zero_of_isCFiniteOfOrderLe_of_lt`, `eq_of_isCFiniteOfOrderLe_of_lt_add`, `cFiniteNumerator`,
  `cFinite_generatingFunction`, `isCFiniteOfOrderLe_of_generatingFunction`,
  `IsCFiniteOfOrderLe.{add,mul,cauchy,partialSum,subseq}`,
  `existsUnique_closedForm_of_aeval_prod_eq_zero`, `aeval_prod_eq_zero_of_closedForm`,
  `isCFiniteOfOrder_of_closedForm`, `floorQuarterSq`, `fibSeq`, `floorQuarterSq_closedForm`,
  `aeval_shiftOp_floorQuarterSq_mul_fibSeq`, `aeval_shiftOp_floorQuarterSq_sq`,
  `floorQuarterSq_nonlinear_identity`.

## Source correspondence

* Section 2.1 of `arXiv:2201.08035v2` (§2.1.1–2.1.3): `IsPolySeqOfDeg`, `IsPolySeq`, `sumSqSeq*`,
  `vandermondeNatNodes`, `det_vandermondeNatNodes_ne_zero`, `existsUnique_vandermonde_poly_coeffs`,
  `eq_eval_of_isPolySeqOfDeg_of_eval_eq_le`, Proposition 1
  (`isPolySeqOfDeg_iff_shiftOp_sub_one_pow_eq_zero`), Corollary 2
  (`eq_sum_choose_shiftOp_sub_one_pow_of_isPolySeqOfDeg`, `sumSqSeq_eq_choose`), Proposition 3
  (`isPolySeqOfDeg_sum_pow`, `eq_eval_sum_pow_of_eval_eq_le`), Propositions 4 & 5
  (`polySeqNumerator`, `isPolySeqOfDeg_generatingFunction`, `sumSqSeq_generatingFunction`,
  `isPolySeqOfDeg_of_generatingFunction`), Theorem 6 (`IsPolySeqOfDeg.{add,mul,cauchy,partialSum,
  subseq}`).
* Section 2.2 of `arXiv:2201.08035v2` (§2.2.1–2.2.3): `IsCFiniteOfOrder`, `IsCFiniteOfOrderLe`,
  `IsPolySeqOfDeg.isCFiniteOfOrder`, `IsPolySeq.isCFinite`, `floorQuarterSq*`, `hankelMatrix`,
  `hankelMatrix_vecMul_of_aeval_eq_zero`, `existsUnique_hankel_recurrence_coeffs`, Propositions 7–8
  (`cFiniteNumerator`, `cFinite_generatingFunction*`, `isCFiniteOfOrderLe_of_generatingFunction*`),
  Theorem 9 (`IsCFiniteOfOrderLe.{add,mul,cauchy,partialSum,subseq}`) and worked examples
  (`fibSeq*`, `floorQuarterSq_*`, `eq_zero_of_isCFiniteOfOrderLe_of_lt`,
  `eq_of_isCFiniteOfOrderLe_of_lt_add`, `aeval_shiftOp_eq_zero_of_isCFiniteOfOrderLe_of_lt`),
  Propositions 10 & 11 (`existsUnique_closedForm_of_aeval_prod_eq_zero`,
  `exists_closedForm_of_ge_rootMultiplicity_zero`, `floorQuarterSq_closedForm`,
  `aeval_prod_eq_zero_of_closedForm`, `isCFiniteOfOrder_of_closedForm*`).
-/

public section

open Finset Matrix Polynomial
open scoped fwdDiff PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### Section 2.1: Shift operator and polynomial sequences -/

section ShiftOperator

/-- Left shift operator $N$ on sequences $\mathbb{N} \to R$, mapping $a$ to $n \mapsto a_{n+1}$. -/
def shiftOp (R : Type*) [Semiring R] : Module.End R (ℕ → R) := LinearMap.funLeft R R Nat.succ

/-- Explicit definition of `shiftOp` as `LinearMap.funLeft R R Nat.succ`. -/
theorem shiftOp_def (R : Type*) [Semiring R] : shiftOp R = LinearMap.funLeft R R Nat.succ := by rfl

/-- Evaluating `shiftOp R a` at `n` returns `a (n + 1)`. -/
@[simp, grind =]
theorem shiftOp_apply {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : shiftOp R a n = a (n + 1) := by
  rfl

/-- Iterating `shiftOp R` `m` times shifts indices by `m`. -/
@[simp, grind =]
theorem shiftOp_pow_apply {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) (n : ℕ) :
    ((shiftOp R ^ m) a) n = a (n + m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, shiftOp_apply, ih, Nat.add_right_comm,
      Nat.add_assoc]

/-- Applying `shiftOp R - 1` to a sequence computes its unit-step forward difference `Δ_[1]`. -/
@[grind =]
theorem shiftOp_sub_one_apply {R : Type*} [Ring R] (a : ℕ → R) : (shiftOp R - 1) a = Δ_[1] a := by
  rfl

/-- `(shiftOp R - 1) ^ m` agrees pointwise with the `m`-th forward difference `Δ_[1]^[m]`. -/
theorem shiftOp_sub_one_pow_apply {R : Type*} [Ring R] (m : ℕ) (a : ℕ → R) (n : ℕ) :
    (((shiftOp R - 1) ^ m) a) n = (Δ_[1]^[m] a) n := by
  induction m generalizing a n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftOp_sub_one_apply, Function.iterate_succ_apply',
      funext (ih a)]

private theorem sum_alternating_choose_eq_shiftOp_sub_one_pow {R : Type*} [CommRing R]
    (m n : ℕ) (hmn : m ≤ n) (a : ℕ → R) :
    ∑ i ∈ Finset.range (m + 1), (-1 : R) ^ i * (Nat.choose m i : R) * a (n - i) =
      (((shiftOp R - 1) ^ m) a) (n - m) := by
  rw [shiftOp_sub_one_pow_apply, fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hidx : n - m + i • 1 = n - (m - i) := by simp only [nsmul_one, Nat.cast_id]; omega
  rw [Nat.add_sub_cancel m 1, Nat.choose_symm him, hidx, zsmul_eq_mul]; push_cast; ring

end ShiftOperator

section PolynomialSequences

variable {R : Type*} [Semiring R]

/-- A sequence `a : ℕ → R` is a polynomial sequence of degree `≤ k` if `a n = P.eval (n : R)` for
some `P : R[X]` with `P.natDegree ≤ k`. -/
def IsPolySeqOfDeg (k : ℕ) (a : ℕ → R) : Prop :=
  ∃ P : R[X], P.natDegree ≤ k ∧ ∀ n : ℕ, a n = P.eval (n : R)

/-- Explicit definition of `IsPolySeqOfDeg`. -/
theorem isPolySeqOfDeg_def (k : ℕ) (a : ℕ → R) :
    IsPolySeqOfDeg k a = (∃ P : R[X], P.natDegree ≤ k ∧ ∀ n : ℕ, a n = P.eval (n : R)) := by rfl

/-- Unfolding equivalence for `IsPolySeqOfDeg`. -/
@[simp, grind =]
theorem isPolySeqOfDeg_iff (k : ℕ) (a : ℕ → R) :
    IsPolySeqOfDeg k a ↔ ∃ P : R[X], P.natDegree ≤ k ∧ ∀ n : ℕ, a n = P.eval (n : R) := by rfl

/-- A sequence `a : ℕ → R` is a polynomial sequence if `IsPolySeqOfDeg k a` holds for some `k`. -/
def IsPolySeq (a : ℕ → R) : Prop := ∃ k : ℕ, IsPolySeqOfDeg k a

/-- Explicit definition of `IsPolySeq`. -/
theorem isPolySeq_def (a : ℕ → R) : IsPolySeq a = (∃ k : ℕ, IsPolySeqOfDeg k a) := by rfl

/-- Unfolding equivalence for `IsPolySeq`. -/
@[simp, grind =]
theorem isPolySeq_iff (a : ℕ → R) : IsPolySeq a ↔ ∃ k : ℕ, IsPolySeqOfDeg k a := by rfl

/-- Monotonicity of `IsPolySeqOfDeg` in the degree bound. -/
theorem IsPolySeqOfDeg.mono {k l : ℕ} (hkl : k ≤ l) {a : ℕ → R} (ha : IsPolySeqOfDeg k a) :
    IsPolySeqOfDeg l a := by obtain ⟨P, hP, haP⟩ := ha; exact ⟨P, hP.trans hkl, haP⟩

/-- Every sequence satisfying `IsPolySeqOfDeg k` satisfies `IsPolySeq`. -/
theorem IsPolySeqOfDeg.isPolySeq {k : ℕ} {a : ℕ → R} (ha : IsPolySeqOfDeg k a) : IsPolySeq a := by
  exact ⟨k, ha⟩

/-- Over a characteristic-zero domain, a polynomial is determined by its values on `ℕ`. -/
private theorem poly_eq_of_eval_nat_eq {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    {P Q : S[X]} (h : ∀ n : ℕ, P.eval (n : S) = Q.eval (n : S)) : P = Q := by
  apply sub_eq_zero.mp
  refine (P - Q).eq_zero_of_infinite_isRoot
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := S))).mono ?_)
  rintro _ ⟨n, rfl⟩; simp [IsRoot.def, h n]

/-- Over a characteristic-zero field, the polynomial witnessing `IsPolySeqOfDeg k a` is unique. -/
theorem existsUnique_poly_of_isPolySeqOfDeg {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : ℕ → K}
    (ha : IsPolySeqOfDeg k a) : ∃! P : K[X], P.natDegree ≤ k ∧ ∀ n : ℕ, a n = P.eval (n : K) := by
  obtain ⟨P, hPk, haP⟩ := ha
  exact ⟨P, ⟨hPk, haP⟩, fun _ ⟨_, haQ⟩ ↦ poly_eq_of_eval_nat_eq fun n ↦ (haQ n).symm.trans (haP n)⟩

end PolynomialSequences

section VandermondeGuessing

/-- The `(k + 1) × (k + 1)` Vandermonde matrix at nodes `0, 1, ..., k` over `R`. -/
def vandermondeNatNodes (R : Type*) [CommRing R] (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.vandermonde fun i : Fin (k + 1) ↦ (i : R)

/-- Explicit definition of `vandermondeNatNodes`. -/
theorem vandermondeNatNodes_def (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeNatNodes R k = Matrix.vandermonde fun i : Fin (k + 1) ↦ (i : R) := by rfl

/-- Entrywise formula `(vandermondeNatNodes R k) i j = (i : R) ^ (j : ℕ)`. -/
@[simp, grind =]
theorem vandermondeNatNodes_apply {R : Type*} [CommRing R] (k : ℕ) (i j : Fin (k + 1)) :
    vandermondeNatNodes R k i j = (i : R) ^ (j : ℕ) := by rfl

/-- Over a characteristic-zero field, `vandermondeNatNodes K k` has nonzero determinant. -/
theorem det_vandermondeNatNodes_ne_zero (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (vandermondeNatNodes K k).det ≠ 0 := by
  exact Matrix.det_vandermonde_ne_zero_iff.mpr
    ((Nat.cast_injective (R := K)).comp Fin.val_injective)

/-- Over a characteristic-zero field, `(vandermondeNatNodes K k)ᵀ` has nonzero determinant. -/
theorem det_transpose_vandermondeNatNodes_ne_zero (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (vandermondeNatNodes K k)ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose]; exact det_vandermondeNatNodes_ne_zero K k

/-- Unique Vandermonde polynomial coefficient vector over a characteristic-zero field. -/
theorem existsUnique_vandermonde_poly_coeffs {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (a : ℕ → K) :
    ∃! c : Fin (k + 1) → K,
      ∀ i : Fin (k + 1), ∑ j : Fin (k + 1), c j * (i : K) ^ (j : ℕ) = a i := by
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := (vandermondeNatNodes K k)ᵀ
  have hdet : IsUnit M.det := (det_transpose_vandermondeNatNodes_ne_zero K k).isUnit
  have hsys (c : Fin (k + 1) → K) :
      (∀ i : Fin (k + 1), ∑ j : Fin (k + 1), c j * (i : K) ^ (j : ℕ) = a i) ↔
        c ᵥ* M = fun i : Fin (k + 1) ↦ a i := by
    rw [funext_iff]; exact forall_congr' fun _ ↦ by simp [M, Matrix.vecMul, dotProduct]
  simp_rw [hsys]; let b : Fin (k + 1) → K := fun i ↦ a i
  exact ⟨b ᵥ* M⁻¹,
    by dsimp only; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hdet, Matrix.vecMul_one],
    fun c hc ↦ by dsimp only at hc; rw [← Matrix.vecMul_one c, ← Matrix.mul_nonsing_inv M hdet,
      ← Matrix.vecMul_vecMul, hc]⟩

/-- Finite-horizon agreement on `0, ..., k` determines a degree-`≤ k` polynomial sequence. -/
theorem eq_eval_of_isPolySeqOfDeg_of_eval_eq_le {K : Type*} [Field K] [CharZero K]
    {k : ℕ} {a : ℕ → K} (ha : IsPolySeqOfDeg k a) {P : K[X]} (hP : P.natDegree ≤ k)
    (hinit : ∀ i ≤ k, a i = P.eval (i : K)) : ∀ n : ℕ, a n = P.eval (n : K) := by
  obtain ⟨Q, hQ, haQ⟩ := ha
  have heval_sum {R_poly : K[X]} (hdeg : R_poly.natDegree ≤ k) (i : Fin (k + 1)) :
      ∑ j : Fin (k + 1), R_poly.coeff j * (i : K) ^ (j : ℕ) = R_poly.eval (i : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ R_poly.coeff j * (i : K) ^ j) (k + 1)]
  obtain ⟨c, _, huniq⟩ := existsUnique_vandermonde_poly_coeffs k a
  have hcP := huniq (fun j ↦ P.coeff j) fun i ↦
    (heval_sum hP i).trans (hinit i (Nat.lt_succ_iff.mp i.isLt)).symm
  have hcQ := huniq (fun j ↦ Q.coeff j) fun i ↦ (heval_sum hQ i).trans (haQ i).symm
  have hPQ : Q = P := by
    ext m; by_cases hm : m < k + 1
    · exact congrFun (hcQ.trans hcP.symm) ⟨m, hm⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega))]
  exact fun n ↦ (haQ n).trans (hPQ ▸ rfl)

end VandermondeGuessing

section ForwardDifferenceCharacterization

/-- Over any commutative ring, `IsPolySeqOfDeg k a` implies `((shiftOp R - 1) ^ (k + 1)) a = 0`. -/
theorem shiftOp_sub_one_pow_eq_zero_of_isPolySeqOfDeg {R : Type*} [CommRing R]
    {k : ℕ} {a : ℕ → R} (ha : IsPolySeqOfDeg k a) : ((shiftOp R - 1) ^ (k + 1)) a = 0 := by
  obtain ⟨P, hP, haP⟩ := ha; ext n
  rw [Pi.zero_apply, shiftOp_sub_one_pow_apply, show a = P.eval ∘ Nat.castAddMonoidHom R from
    funext haP]
  have hcomp := congrFun
    (fwdDiff_iter_comp_addMonoidHom (1 : ℕ) (k + 1) P.eval (Nat.castAddMonoidHom R)) n
  simp only [Nat.coe_castAddMonoidHom, Nat.cast_one] at hcomp
  rw [Nat.coe_castAddMonoidHom, hcomp,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hP)]; rfl

/-- Finite Newton binomial expansion when `(shiftOp R - 1) ^ (k + 1)` annihilates `a`. -/
theorem eq_sum_choose_of_shiftOp_sub_one_pow_eq_zero {R : Type*} [CommRing R]
    {k : ℕ} {a : ℕ → R} (hann : ((shiftOp R - 1) ^ (k + 1)) a = 0) (n : ℕ) :
    a n = ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : R) * (((shiftOp R - 1) ^ i) a 0) := by
  have hhigh {i : ℕ} (hi : k + 1 ≤ i) : (((shiftOp R - 1) ^ i) a) 0 = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm, pow_add, mul_apply_eq_comp, hann, map_zero, Pi.zero_apply]
  have hg : a n = ∑ i ∈ Finset.range (n + 1), n.choose i • (Δ_[1]^[i] a 0) := by
    simpa using shift_eq_sum_fwdDiff_iter (1 : ℕ) a n (0 : ℕ)
  rw [hg]; simp_rw [← shiftOp_sub_one_pow_apply, nsmul_eq_mul]
  rcases le_or_gt n k with hnk | hkn
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk)) fun i _ hni ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hni; omega), Nat.cast_zero,
      zero_mul]
  · symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn.le)) fun i _ hik ↦ ?_
    rw [hhigh (by simp only [Finset.mem_range] at hik; omega), mul_zero]

private noncomputable def choosePoly (K : Type*) [Field K] (i : ℕ) : K[X] :=
  C ((i.factorial : K)⁻¹) * descPochhammer K i

private theorem choosePoly_natDegree_le (K : Type*) [Field K] (i : ℕ) :
    (choosePoly K i).natDegree ≤ i :=
  (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree K i)

private theorem choosePoly_eval_nat (K : Type*) [Field K] [CharZero K] (i n : ℕ) :
    (choosePoly K i).eval (n : K) = (Nat.choose n i : K) := by
  rw [choosePoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]

/-- Over a characteristic-zero field, `IsPolySeqOfDeg k a ↔ ((shiftOp K - 1) ^ (k + 1)) a = 0`. -/
theorem isPolySeqOfDeg_iff_shiftOp_sub_one_pow_eq_zero {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (a : ℕ → K) : IsPolySeqOfDeg k a ↔ ((shiftOp K - 1) ^ (k + 1)) a = 0 := by
  refine ⟨shiftOp_sub_one_pow_eq_zero_of_isPolySeqOfDeg, fun hann ↦ ?_⟩
  refine ⟨∑ i ∈ Finset.range (k + 1), C ((((shiftOp K - 1) ^ i) a) 0) * choosePoly K i, ?_,
    fun n ↦ ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans
      ((choosePoly_natDegree_le K i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  · rw [eq_sum_choose_of_shiftOp_sub_one_pow_eq_zero hann n, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.coe_evalRingHom, eval_mul, eval_C, choosePoly_eval_nat, mul_comm]

/-- Newton binomial expansion for any polynomial sequence of degree at most `k`. -/
theorem eq_sum_choose_shiftOp_sub_one_pow_of_isPolySeqOfDeg {R : Type*} [CommRing R]
    {k : ℕ} {a : ℕ → R} (ha : IsPolySeqOfDeg k a) (n : ℕ) :
    a n = ∑ i ∈ Finset.range (k + 1), (Nat.choose n i : R) * (((shiftOp R - 1) ^ i) a 0) :=
  eq_sum_choose_of_shiftOp_sub_one_pow_eq_zero (shiftOp_sub_one_pow_eq_zero_of_isPolySeqOfDeg ha) n

/-- Faulhaber power sums `n ↦ ∑ i ∈ range (n + 1), (i : K) ^ k` have degree at most `k + 1`. -/
theorem isPolySeqOfDeg_sum_pow {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    IsPolySeqOfDeg (k + 1) (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), (i : K) ^ k) := by
  let a : ℕ → K := fun n ↦ ∑ i ∈ Finset.range (n + 1), (i : K) ^ k
  have hdiff : IsPolySeqOfDeg k ((shiftOp K - 1) a) := by
    refine ⟨(X + 1) ^ k, ?_, fun n ↦ ?_⟩
    · have hX1 : (X + 1 : K[X]).natDegree ≤ 1 := by compute_degree
      exact natDegree_pow_le.trans ((Nat.mul_le_mul_left k hX1).trans_eq (Nat.mul_one k))
    · simp only [shiftOp_sub_one_apply, fwdDiff_apply, a, Finset.sum_range_succ (n := n + 1),
        add_sub_cancel_left, eval_pow, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]
  rw [isPolySeqOfDeg_iff_shiftOp_sub_one_pow_eq_zero] at hdiff ⊢
  rw [pow_succ, mul_apply_eq_comp, hdiff]

/-- Agreement on `0, ..., k + 1` verifies any candidate formula for `∑_{i=0}^n i ^ k`. -/
theorem eq_eval_sum_pow_of_eval_eq_le {K : Type*} [Field K] [CharZero K] {k : ℕ} {P : K[X]}
    (hP : P.natDegree ≤ k + 1)
    (hinit : ∀ m ≤ k + 1, (∑ i ∈ Finset.range (m + 1), (i : K) ^ k) = P.eval (m : K)) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), (i : K) ^ k) = P.eval (n : K) :=
  eq_eval_of_isPolySeqOfDeg_of_eval_eq_le (isPolySeqOfDeg_sum_pow k) hP hinit

end ForwardDifferenceCharacterization

section PolynomialGeneratingFunctions

variable {R : Type*} [CommRing R]

/-- Explicit numerator polynomial `∑_{n=0}^k (∑_{i=0}^n (-1)^i choose(k+1, i) a_{n-i}) X^n`. -/
noncomputable def polySeqNumerator (k : ℕ) (a : ℕ → R) : R[X] :=
  ∑ n ∈ Finset.range (k + 1), monomial n
    (∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (Nat.choose (k + 1) i : R) * a (n - i))

/-- Explicit definition of `polySeqNumerator`. -/
theorem polySeqNumerator_def (k : ℕ) (a : ℕ → R) :
    polySeqNumerator k a = ∑ n ∈ Finset.range (k + 1), monomial n
      (∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (Nat.choose (k + 1) i : R) * a (n - i)) := by rfl

/-- The natural degree of `polySeqNumerator k a` is at most `k`. -/
theorem polySeqNumerator_natDegree_le (k : ℕ) (a : ℕ → R) :
    (polySeqNumerator k a).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun _ hn ↦
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

private theorem coeff_one_sub_X_pow (m i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ m) = (-1 : R) ^ i * (Nat.choose m i : R) := by
  rw [show ((1 - PowerSeries.X : R⟦X⟧) ^ m) = (((1 - X : R[X]) ^ m : R[X]) : R⟦X⟧) by simp,
    Polynomial.coeff_coe]
  have hexp : (1 - X : R[X]) ^ m = ∑ j ∈ Finset.range (m + 1),
      C ((-1 : R) ^ j * (Nat.choose m j : R)) * X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← neg_one_mul, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [hexp, finsetSum_coeff]
  by_cases him : i ≤ m
  · rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · exact fun j _ hji ↦ by rw [coeff_C_mul, coeff_X_pow, ite_eq_right hji.symm, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_of_le him)))
  · have hgt : m < i := not_le.mp him
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : i ≠ j := ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hgt).ne'
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]

private theorem coeff_one_sub_X_pow_mul_mk (m : ℕ) (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X : R⟦X⟧) ^ m * PowerSeries.mk a) =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (Nat.choose m i : R) * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ m) *
      PowerSeries.coeff j (PowerSeries.mk a)) n]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_one_sub_X_pow, PowerSeries.coeff_mk]

private theorem coeff_one_sub_X_pow_mul_mk_of_le {m n : ℕ} (hmn : m ≤ n) (a : ℕ → R) :
    PowerSeries.coeff n ((1 - PowerSeries.X : R⟦X⟧) ^ m * PowerSeries.mk a) =
      (((shiftOp R - 1) ^ m) a) (n - m) := by
  rw [coeff_one_sub_X_pow_mul_mk, ← sum_alternating_choose_eq_shiftOp_sub_one_pow m n hmn a]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun i _ him ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at him; omega), Nat.cast_zero,
    mul_zero, zero_mul]

variable (R) in
/-- In `R⟦X⟧`, `(1 - X) ^ m` is a unit with constant coefficient `1`. -/
theorem isUnit_one_sub_X_pow (m : ℕ) : IsUnit ((1 - PowerSeries.X : R⟦X⟧) ^ m) := by
  refine IsUnit.pow m ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]
  exact isUnit_one

/-- Explicit identity `(1 - X) ^ (k + 1) * mk a = polySeqNumerator k a` for `IsPolySeqOfDeg k a`. -/
theorem polySeqNumerator_generatingFunction {k : ℕ} {a : ℕ → R} (ha : IsPolySeqOfDeg k a) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (k + 1) * PowerSeries.mk a = (polySeqNumerator k a : R⟦X⟧) := by
  have hann := shiftOp_sub_one_pow_eq_zero_of_isPolySeqOfDeg ha
  ext n; rw [Polynomial.coeff_coe]
  by_cases hnk : n ≤ k
  · rw [coeff_one_sub_X_pow_mul_mk, polySeqNumerator_def, finsetSum_coeff]; symm
    rw [Finset.sum_eq_single n]
    · simp
    · exact fun m _ hmn ↦ Finsupp.single_eq_of_ne hmn.symm
    · exact fun hn ↦ False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)))
  · have hgt : k < n := not_le.mp hnk
    rw [coeff_one_sub_X_pow_mul_mk_of_le (Nat.succ_le_of_lt hgt), hann, Pi.zero_apply,
      coeff_eq_zero_of_natDegree_lt ((polySeqNumerator_natDegree_le k a).trans_lt hgt)]

/-- Generating function of a polynomial sequence of degree at most `k`. -/
theorem isPolySeqOfDeg_generatingFunction {k : ℕ} {a : ℕ → R} (ha : IsPolySeqOfDeg k a) :
    ∃ P : R[X], P.natDegree ≤ k ∧
      (1 - PowerSeries.X : R⟦X⟧) ^ (k + 1) * PowerSeries.mk a = (P : R⟦X⟧) ∧
      PowerSeries.mk a = (P : R⟦X⟧) * ↑((isUnit_one_sub_X_pow R (k + 1)).unit⁻¹) := by
  refine ⟨polySeqNumerator k a, polySeqNumerator_natDegree_le k a,
    polySeqNumerator_generatingFunction ha, ?_⟩
  have hinv : (1 - PowerSeries.X : R⟦X⟧) ^ (k + 1) *
      ↑((isUnit_one_sub_X_pow R (k + 1)).unit⁻¹) = 1 := by
    have h := Units.mul_inv (isUnit_one_sub_X_pow R (k + 1)).unit; rwa [IsUnit.unit_spec] at h
  rw [← polySeqNumerator_generatingFunction ha, mul_right_comm, hinv, one_mul]

/-- Converse generating-function criterion for polynomial sequences over a characteristic-zero
field. -/
theorem isPolySeqOfDeg_of_generatingFunction {K : Type*} [Field K] [CharZero K]
    {k : ℕ} {a : ℕ → K} {P : K[X]} (hP : P.natDegree ≤ k)
    (hgf : (1 - PowerSeries.X : K⟦X⟧) ^ (k + 1) * PowerSeries.mk a = (P : K⟦X⟧)) :
    IsPolySeqOfDeg k a := by
  rw [isPolySeqOfDeg_iff_shiftOp_sub_one_pow_eq_zero]; ext m
  have hcoeff := congrArg (PowerSeries.coeff (m + (k + 1))) hgf
  rw [coeff_one_sub_X_pow_mul_mk_of_le (Nat.le_add_left _ _), Nat.add_sub_cancel,
    Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega))] at hcoeff
  exact hcoeff

end PolynomialGeneratingFunctions

section PolynomialClosure

/-- Closure of polynomial sequences under termwise addition: degree at most `max k l`. -/
theorem IsPolySeqOfDeg.add {R : Type*} [Semiring R] {k l : ℕ} {a b : ℕ → R}
    (ha : IsPolySeqOfDeg k a) (hb : IsPolySeqOfDeg l b) :
    IsPolySeqOfDeg (max k l) (fun n ↦ a n + b n) := by
  obtain ⟨P, hP, haP⟩ := ha; obtain ⟨Q, hQ, hbQ⟩ := hb
  exact ⟨P + Q, (natDegree_add_le P Q).trans (max_le_max hP hQ),
    fun n ↦ by simp only [eval_add, haP n, hbQ n]⟩

/-- Closure of polynomial sequences under termwise multiplication: degree at most `k + l`. -/
theorem IsPolySeqOfDeg.mul {R : Type*} [CommSemiring R] {k l : ℕ} {a b : ℕ → R}
    (ha : IsPolySeqOfDeg k a) (hb : IsPolySeqOfDeg l b) :
    IsPolySeqOfDeg (k + l) (fun n ↦ a n * b n) := by
  obtain ⟨P, hP, haP⟩ := ha; obtain ⟨Q, hQ, hbQ⟩ := hb
  exact ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ),
    fun n ↦ by simp only [eval_mul, haP n, hbQ n]⟩

/-- Closure of polynomial sequences under Cauchy convolution: degree at most `k + l + 1`. -/
theorem IsPolySeqOfDeg.cauchy {K : Type*} [Field K] [CharZero K] {k l : ℕ} {a b : ℕ → K}
    (ha : IsPolySeqOfDeg k a) (hb : IsPolySeqOfDeg l b) :
    IsPolySeqOfDeg (k + l + 1) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
  let c : ℕ → K := fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
  have hmk : PowerSeries.mk c = PowerSeries.mk a * PowerSeries.mk b := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]; simp_rw [PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j) n).symm
  have hgf : (1 - PowerSeries.X : K⟦X⟧) ^ (k + l + 1 + 1) * PowerSeries.mk c =
      ((polySeqNumerator k a * polySeqNumerator l b : K[X]) : K⟦X⟧) := by
    rw [show k + l + 1 + 1 = (k + 1) + (l + 1) by omega, pow_add, hmk, mul_mul_mul_comm,
      polySeqNumerator_generatingFunction ha, polySeqNumerator_generatingFunction hb,
      Polynomial.coe_mul]
  exact isPolySeqOfDeg_of_generatingFunction (natDegree_mul_le.trans
    ((Nat.add_le_add (polySeqNumerator_natDegree_le k a)
      (polySeqNumerator_natDegree_le l b)).trans (Nat.le_succ _))) hgf

/-- Closure of polynomial sequences under partial sums: degree at most `k + 1`. -/
theorem IsPolySeqOfDeg.partialSum {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : ℕ → K}
    (ha : IsPolySeqOfDeg k a) : IsPolySeqOfDeg (k + 1) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) :=
  by simpa only [Nat.add_zero, mul_one] using ha.cauchy ⟨1, natDegree_one.le, fun _ ↦ eval_one.symm⟩

/-- Closure of polynomial sequences under linear subsequences `n ↦ a (m * n)`. -/
theorem IsPolySeqOfDeg.subseq {R : Type*} [CommSemiring R] {k : ℕ} {a : ℕ → R}
    (ha : IsPolySeqOfDeg k a) (m : ℕ) : IsPolySeqOfDeg k (fun n ↦ a (m * n)) := by
  obtain ⟨P, hP, haP⟩ := ha
  refine ⟨P.comp (Polynomial.C (m : R) * Polynomial.X), ?_, fun n ↦ ?_⟩
  · have hlin : (Polynomial.C (m : R) * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_C_mul_le (m : R) Polynomial.X).trans natDegree_X_le
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hlin).trans_eq (Nat.mul_one k))
  · simp only [haP (m * n), eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul]

end PolynomialClosure

section WorkedSumOfSquares

private theorem coeff_X_pow_mul_mk {R : Type*} [Semiring R] (k : ℕ) (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * PowerSeries.mk u) =
      if k ≤ n then u (n - k) else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, ← Nat.sub_add_cancel hkn, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_mk, Nat.add_sub_cancel]
  · rw [ite_eq_right hkn, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.X ^ k) *
        PowerSeries.coeff j (PowerSeries.mk u)) n]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ k := by have := Finset.mem_range.mp hi; omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right hne, zero_mul]

/-- Sum-of-squares sequence $a_n = \sum_{i=1}^n i^2$. -/
def sumSqSeq (R : Type*) [Semiring R] (n : ℕ) : R := ∑ i ∈ Finset.Icc 1 n, (i : R) ^ 2

/-- Explicit definition of `sumSqSeq`. -/
theorem sumSqSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    sumSqSeq R n = ∑ i ∈ Finset.Icc 1 n, (i : R) ^ 2 := by rfl

/-- Initial value `sumSqSeq R 0 = 0`. -/
@[simp, grind =]
theorem sumSqSeq_zero (R : Type*) [Semiring R] : sumSqSeq R 0 = 0 := by simp [sumSqSeq]

/-- Step relation `sumSqSeq R (n + 1) = sumSqSeq R n + ((n + 1 : ℕ) : R) ^ 2`. -/
theorem sumSqSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    sumSqSeq R (n + 1) = sumSqSeq R n + ((n + 1 : ℕ) : R) ^ 2 := by
  rw [sumSqSeq_def, sumSqSeq_def, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]

/-- Over any commutative ring, `6 * sumSqSeq R n = n * (n + 1) * (2 * n + 1)`. -/
theorem six_mul_sumSqSeq (R : Type*) [CommRing R] (n : ℕ) :
    6 * sumSqSeq R n = (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumSqSeq_succ, mul_add, ih]; push_cast; ring

/-- Factored polynomial formula `sumSqSeq K n = n * (n + 1) * (2 * n + 1) / 6`. -/
theorem sumSqSeq_eq_factored {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    sumSqSeq K n = ((n : K) * ((n : K) + 1) * (2 * (n : K) + 1)) / 6 := by
  rw [eq_div_iff (by norm_num : (6 : K) ≠ 0), mul_comm, six_mul_sumSqSeq]

/-- Expanded cubic formula `sumSqSeq K n = n ^ 3 / 3 + n ^ 2 / 2 + n / 6`. -/
theorem sumSqSeq_eq_cubic {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    sumSqSeq K n = (n : K) ^ 3 / 3 + (n : K) ^ 2 / 2 + (n : K) / 6 := by
  rw [sumSqSeq_eq_factored]; ring

/-- `sumSqSeq K` is a polynomial sequence of degree at most `3` over a characteristic-zero field. -/
theorem isPolySeqOfDeg_sumSqSeq (K : Type*) [Field K] [CharZero K] :
    IsPolySeqOfDeg 3 (sumSqSeq K) := by
  refine ⟨C (1 / 3 : K) * X ^ 3 + C (1 / 2 : K) * X ^ 2 + C (1 / 6 : K) * X,
    by compute_degree, fun n ↦ ?_⟩
  rw [sumSqSeq_eq_cubic]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Binomial expansion `sumSqSeq K n = 2 * choose(n, 3) + 3 * choose(n, 2) + choose(n, 1)`. -/
theorem sumSqSeq_eq_choose {K : Type*} [Semiring K] (n : ℕ) :
    sumSqSeq K n = 2 * (Nat.choose n 3 : K) + 3 * (Nat.choose n 2 : K) + (Nat.choose n 1 : K) := by
  suffices hnat : sumSqSeq ℕ n = 2 * Nat.choose n 3 + 3 * Nat.choose n 2 + Nat.choose n 1 by
    have hmap : (Nat.castRingHom K) (sumSqSeq ℕ n) = sumSqSeq K n := by simp [sumSqSeq]
    rw [← hmap, hnat]; push_cast; rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumSqSeq_succ, ih, Nat.choose_succ_succ n 2, Nat.choose_succ_succ n 1,
      Nat.choose_one_right, Nat.choose_one_right]
    have h2 : 2 * Nat.choose n 2 = (n - 1) * n := by
      simpa [Nat.descFactorial_succ, Nat.descFactorial_zero] using
        (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel] at h2; linarith [h2]

/-- Generating function `(1 - X) ^ 4 * mk (sumSqSeq K) = X ^ 2 + X` over `K`. -/
theorem sumSqSeq_generatingFunction (K : Type*) [CommRing K] :
    (1 - PowerSeries.X : K⟦X⟧) ^ 4 * PowerSeries.mk (sumSqSeq K) = ((X ^ 2 + X : K[X]) : K⟦X⟧) := by
  rw [show (1 - PowerSeries.X : K⟦X⟧) ^ 4 * PowerSeries.mk (sumSqSeq K) =
    PowerSeries.mk (sumSqSeq K) - (4 : ℕ) • (PowerSeries.X ^ 1 * PowerSeries.mk (sumSqSeq K)) +
      (6 : ℕ) • (PowerSeries.X ^ 2 * PowerSeries.mk (sumSqSeq K)) -
      (4 : ℕ) • (PowerSeries.X ^ 3 * PowerSeries.mk (sumSqSeq K)) +
      PowerSeries.X ^ 4 * PowerSeries.mk (sumSqSeq K) by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring,
    Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]; ext n
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rcases n with _ | _ | _ | _ | m
  · simp
  · simp [sumSqSeq_succ]
  · simp [sumSqSeq_succ]; ring
  · simp [sumSqSeq_succ]; ring
  · rw [ite_eq_left (by omega : 1 ≤ m + 4), ite_eq_left (by omega : 2 ≤ m + 4),
      ite_eq_left (by omega : 3 ≤ m + 4), ite_eq_left (by omega : 4 ≤ m + 4),
      ite_eq_right (by omega : m + 4 ≠ 2), ite_eq_right (by omega : m + 4 ≠ 1), add_zero,
      Nat.add_sub_cancel]
    change sumSqSeq K (m + 4) - 4 * sumSqSeq K (m + 3) + 6 * sumSqSeq K (m + 2) -
      4 * sumSqSeq K (m + 1) + sumSqSeq K m = 0
    rw [show m + 4 = (m + 3) + 1 by omega, sumSqSeq_succ, show m + 3 = (m + 2) + 1 by omega,
      sumSqSeq_succ, show m + 2 = (m + 1) + 1 by omega, sumSqSeq_succ, sumSqSeq_succ]
    push_cast; ring

end WorkedSumOfSquares

/-! ### Section 2.2: $C$-finite sequences -/

section CFiniteDefinitions

section Semiring

variable {R : Type*} [CommSemiring R]

/-- A sequence `a : ℕ → R` is $C$-finite of order `r` if it solves an order-`r` recurrence. -/
def IsCFiniteOfOrder (r : ℕ) (a : ℕ → R) : Prop :=
  ∃ E : LinearRecurrence R, E.order = r ∧ E.IsSolution a

/-- Explicit definition of `IsCFiniteOfOrder`. -/
theorem isCFiniteOfOrder_def (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrder r a = (∃ E : LinearRecurrence R, E.order = r ∧ E.IsSolution a) := by rfl

/-- Unfolding equivalence for `IsCFiniteOfOrder`. -/
@[simp, grind =]
theorem isCFiniteOfOrder_iff (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrder r a ↔ ∃ E : LinearRecurrence R, E.order = r ∧ E.IsSolution a := by rfl

/-- A sequence `a : ℕ → R` is $C$-finite of order `≤ r` if it solves a recurrence of order `≤ r`. -/
def IsCFiniteOfOrderLe (r : ℕ) (a : ℕ → R) : Prop :=
  ∃ E : LinearRecurrence R, E.order ≤ r ∧ E.IsSolution a

/-- Explicit definition of `IsCFiniteOfOrderLe`. -/
theorem isCFiniteOfOrderLe_def (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrderLe r a = (∃ E : LinearRecurrence R, E.order ≤ r ∧ E.IsSolution a) := by rfl

/-- Unfolding equivalence for `IsCFiniteOfOrderLe`. -/
@[simp, grind =]
theorem isCFiniteOfOrderLe_iff (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrderLe r a ↔ ∃ E : LinearRecurrence R, E.order ≤ r ∧ E.IsSolution a := by rfl

/-- Every sequence $C$-finite of order `r` is $C$-finite of order at most `r`. -/
theorem IsCFiniteOfOrder.isCFiniteOfOrderLe {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrder r a) :
    IsCFiniteOfOrderLe r a := by obtain ⟨E, hord, hE⟩ := ha; exact ⟨E, hord.le, hE⟩

/-- Monotonicity of `IsCFiniteOfOrderLe` in the order bound. -/
theorem IsCFiniteOfOrderLe.mono {r s : ℕ} (hrs : r ≤ s) {a : ℕ → R} (ha : IsCFiniteOfOrderLe r a) :
    IsCFiniteOfOrderLe s a := by obtain ⟨E, hE, hsol⟩ := ha; exact ⟨E, hE.trans hrs, hsol⟩

/-- Shifting a recurrence of order `d ≤ r` by `r - d` steps yields an order-`r` recurrence. -/
theorem IsCFiniteOfOrderLe.to_isCFiniteOfOrder {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrderLe r a) :
    IsCFiniteOfOrder r a := by
  obtain ⟨E, hord, hsol⟩ := ha; set k := r - E.order
  refine ⟨⟨r, fun j : Fin r ↦ if hj : k ≤ j.1 then E.coeffs ⟨j.1 - k, by omega⟩ else 0⟩,
    rfl, fun n ↦ ?_⟩
  change a (n + r) =
    ∑ j : Fin r, (if hj : k ≤ j.1 then E.coeffs ⟨j.1 - k, by omega⟩ else 0) * a (n + j.1)
  rw [show n + r = (n + k) + E.order by omega, hsol (n + k)]
  let emb : Fin E.order ↪ Fin r :=
    ⟨fun i ↦ ⟨k + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
  have hemb (i : Fin E.order) : (emb i).1 = k + i.1 := rfl
  have hmap : ∑ i : Fin E.order, E.coeffs i * a (n + k + i.1) =
      ∑ j ∈ Finset.univ.map emb,
        (if hj : k ≤ j.1 then E.coeffs ⟨j.1 - k, by omega⟩ else 0) * a (n + j.1) := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hki : k ≤ (emb i).1 := hemb i ▸ Nat.le_add_right k i.1
    rw [dite_eq_left hki]
    exact congrArg₂ (· * ·) (congrArg E.coeffs (Fin.ext (by simp [hemb])))
      (congrArg a (by rw [hemb]; omega))
  rw [hmap]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  have hlt : j.1 < k := by
    by_contra hge
    refine hj_not (Finset.mem_map.mpr ⟨⟨j.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩)
    exact Fin.ext (by rw [hemb]; dsimp; omega)
  rw [dite_eq_right (not_le.mpr hlt), zero_mul]

/-- Equivalence between `LinearRecurrence.IsCFinite` and `∃ r, IsCFiniteOfOrder r a`. -/
theorem isCFinite_iff_exists_isCFiniteOfOrder (a : ℕ → R) :
    LinearRecurrence.IsCFinite a ↔ ∃ r : ℕ, IsCFiniteOfOrder r a := by
  rw [LinearRecurrence.isCFinite_iff]
  exact ⟨fun ⟨E, hE⟩ ↦ ⟨E.order, E, rfl, hE⟩, fun ⟨_, E, _, hE⟩ ↦ ⟨E, hE⟩⟩

/-- Equivalence between `LinearRecurrence.IsCFinite` and `∃ r, IsCFiniteOfOrderLe r a`. -/
theorem isCFinite_iff_exists_isCFiniteOfOrderLe (a : ℕ → R) :
    LinearRecurrence.IsCFinite a ↔ ∃ r : ℕ, IsCFiniteOfOrderLe r a := by
  rw [LinearRecurrence.isCFinite_iff]
  exact ⟨fun ⟨E, hE⟩ ↦ ⟨E.order, E, le_rfl, hE⟩, fun ⟨_, E, _, hE⟩ ↦ ⟨E, hE⟩⟩

end Semiring

/-- Over a nontrivial commutative ring, `IsCFiniteOfOrder r a` holds iff `a` is annihilated by a
monic polynomial `T : R[X]` of `natDegree = r` evaluated at `shiftOp R`. -/
theorem isCFiniteOfOrder_iff_exists_monic_natDegree_aeval_eq_zero {R : Type*} [CommRing R]
    [Nontrivial R] (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrder r a ↔
      ∃ T : R[X], T.Monic ∧ T.natDegree = r ∧ Polynomial.aeval (shiftOp R) T a = 0 := by
  exact ⟨fun ⟨E, hord, hE⟩ ↦ ⟨E.charPoly, E.charPoly_monic,
    (natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order).trans hord,
    E.isSolution_iff_aeval_charPoly_apply.mp hE⟩, fun ⟨T, hT, hdeg, hann⟩ ↦
    ⟨LinearRecurrence.ofMonic T, hdeg, (LinearRecurrence.isSolution_ofMonic_iff hT).mpr hann⟩⟩

/-- Over any commutative ring, `IsCFiniteOfOrderLe r a` holds iff `a` is annihilated by some monic
polynomial `T : R[X]` of `natDegree ≤ r` evaluated at `shiftOp R`. -/
theorem isCFiniteOfOrderLe_iff_exists_monic_natDegree_le_aeval_eq_zero {R : Type*} [CommRing R]
    (r : ℕ) (a : ℕ → R) :
    IsCFiniteOfOrderLe r a ↔
      ∃ T : R[X], T.Monic ∧ T.natDegree ≤ r ∧ Polynomial.aeval (shiftOp R) T a = 0 := by
  by_cases hR : Nontrivial R
  · exact ⟨fun ⟨E, hord, hE⟩ ↦ ⟨E.charPoly, E.charPoly_monic,
      (natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order).le.trans hord,
      E.isSolution_iff_aeval_charPoly_apply.mp hE⟩, fun ⟨T, hT, hdeg, hann⟩ ↦
      ⟨LinearRecurrence.ofMonic T, hdeg, (LinearRecurrence.isSolution_ofMonic_iff hT).mpr hann⟩⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact ⟨fun _ ↦ ⟨1, monic_one, natDegree_one.le.trans (Nat.zero_le r), Subsingleton.elim _ _⟩,
      fun _ ↦ ⟨⟨0, Fin.elim0⟩, Nat.zero_le r, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Every polynomial sequence of degree `≤ k` over `R` is $C$-finite of order `k + 1`. -/
theorem IsPolySeqOfDeg.isCFiniteOfOrder {R : Type*} [CommRing R] {k : ℕ} {a : ℕ → R}
    (ha : IsPolySeqOfDeg k a) : IsCFiniteOfOrder (k + 1) a := by
  obtain ⟨P, hP, haP⟩ := ha; rw [funext haP]
  refine IsCFiniteOfOrderLe.to_isCFiniteOfOrder
    ⟨LinearRecurrence.ofMonic ((X - 1) ^ (P.natDegree + 1)), ?_,
      LinearRecurrence.isSolution_eval_poly P⟩
  rw [LinearRecurrence.ofMonic_order]
  have hX1 : (X - 1 : R[X]).natDegree ≤ 1 := by compute_degree
  exact natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ hX1).trans ((Nat.mul_one _).le.trans (Nat.succ_le_succ hP)))

/-- Every polynomial sequence over a commutative ring is $C$-finite. -/
theorem IsPolySeq.isCFinite {R : Type*} [CommRing R] {a : ℕ → R} (ha : IsPolySeq a) :
    LinearRecurrence.IsCFinite a := by
  obtain ⟨k, hk⟩ := ha
  exact (isCFinite_iff_exists_isCFiniteOfOrder a).mpr ⟨k + 1, hk.isCFiniteOfOrder⟩

end CFiniteDefinitions

section HankelGuessingAndFiniteHorizon

/-- The `r × r` Hankel matrix `(a_{i+j})_{0 ≤ i, j < r}` used to guess order-`r` recurrences. -/
def hankelMatrix {R : Type*} (r : ℕ) (a : ℕ → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j : Fin r ↦ a ((i : ℕ) + (j : ℕ))

/-- Explicit definition of `hankelMatrix`. -/
theorem hankelMatrix_def {R : Type*} (r : ℕ) (a : ℕ → R) :
    hankelMatrix r a = Matrix.of fun i j : Fin r ↦ a ((i : ℕ) + (j : ℕ)) := by rfl

/-- Entrywise formula `(hankelMatrix r a) i j = a (i + j)`. -/
@[simp, grind =]
theorem hankelMatrix_apply {R : Type*} (r : ℕ) (a : ℕ → R) (i j : Fin r) :
    hankelMatrix r a i j = a ((i : ℕ) + (j : ℕ)) := by rfl

/-- Every Hankel matrix is symmetric. -/
@[simp]
theorem hankelMatrix_transpose {R : Type*} (r : ℕ) (a : ℕ → R) :
    (hankelMatrix r a)ᵀ = hankelMatrix r a := by ext i j; simp [Nat.add_comm]

/-- Any monic recurrence annihilating `a` solves `(c ᵥ* hankelMatrix r a) j + a (r + j) = 0`. -/
theorem hankelMatrix_vecMul_of_aeval_eq_zero {R : Type*} [CommRing R] {r : ℕ} {a : ℕ → R}
    {c : Fin r → R} (hann : Polynomial.aeval (shiftOp R)
      (X ^ r + ∑ i : Fin r, C (c i) * X ^ (i : ℕ)) a = 0) (j : Fin r) :
    (c ᵥ* hankelMatrix r a) j + a (r + (j : ℕ)) = 0 := by
  have hj := congrFun hann j.1
  simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C, LinearMap.add_apply,
    LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, Module.algebraMap_end_apply,
    mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply] at hj
  rw [Matrix.vecMul, dotProduct]; simp only [hankelMatrix_apply]
  have hsum : ∑ i : Fin r, c i * a ((i : ℕ) + (j : ℕ)) =
      ∑ i : Fin r, c i * a ((j : ℕ) + (i : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (c i * a ·) (Nat.add_comm _ _)
  rw [hsum, show a (r + (j : ℕ)) = a ((j : ℕ) + r) from congrArg a (Nat.add_comm _ _), add_comm]
  exact hj

/-- Nonzero Hankel determinant implies unique recurrence coefficients solving the Hankel system. -/
theorem existsUnique_hankel_recurrence_coeffs {K : Type*} [Field K] {r : ℕ} {a : ℕ → K}
    (hdet : (hankelMatrix r a).det ≠ 0) :
    ∃! c : Fin r → K,
      ∀ j : Fin r, (∑ i : Fin r, c i * a ((i : ℕ) + (j : ℕ))) + a (r + (j : ℕ)) = 0 := by
  set H := hankelMatrix r a; have hu : IsUnit H.det := hdet.isUnit
  have hsys (c : Fin r → K) :
      (∀ j : Fin r, (∑ i : Fin r, c i * a ((i : ℕ) + (j : ℕ))) + a (r + (j : ℕ)) = 0) ↔
        c ᵥ* H = fun j : Fin r ↦ -a (r + (j : ℕ)) := by
    rw [funext_iff]
    exact forall_congr' fun _ ↦ by
      simp only [H, Matrix.vecMul, dotProduct, hankelMatrix_apply, add_eq_zero_iff_eq_neg]
  simp_rw [hsys]; let b : Fin r → K := fun j ↦ -a (r + (j : ℕ))
  exact ⟨b ᵥ* H⁻¹,
    by dsimp only; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul H hu, Matrix.vecMul_one],
    fun c hc ↦ by dsimp only at hc; rw [← Matrix.vecMul_one c, ← Matrix.mul_nonsing_inv H hu,
      ← Matrix.vecMul_vecMul, hc]⟩

/-- Finite-horizon zero test: if `IsCFiniteOfOrderLe r d` and `∀ n < r, d n = 0`, then `d = 0`. -/
theorem eq_zero_of_isCFiniteOfOrderLe_of_lt {R : Type*} [CommSemiring R] {r : ℕ} {d : ℕ → R}
    (hd : IsCFiniteOfOrderLe r d) (hinit : ∀ n < r, d n = 0) : ∀ n : ℕ, d n = 0 := by
  obtain ⟨E, hord, hsol⟩ := hd
  exact congrFun ((E.eq_iff_eqOn_range_order d 0 hsol
    ((E.is_sol_iff_mem_solSpace 0).mpr E.solSpace.zero_mem)).mpr
    fun n hn ↦ hinit n ((Finset.mem_range.mp hn).trans_le hord))

/-- Finite-horizon equality test on `0, ..., r + s - 1` for $C$-finite sequences. -/
theorem eq_of_isCFiniteOfOrderLe_of_lt_add {R : Type*} [CommRing R] {r s : ℕ} {a b : ℕ → R}
    (ha : IsCFiniteOfOrderLe r a) (hb : IsCFiniteOfOrderLe s b)
    (hinit : ∀ n < r + s, a n = b n) : ∀ n : ℕ, a n = b n := by
  obtain ⟨_, h₁, ha₁⟩ := ha; obtain ⟨_, h₂, hb₂⟩ := hb
  exact congrFun ((LinearRecurrence.eq_iff_forall_lt_add_order ha₁ hb₂).mpr
    fun n hn ↦ hinit n (hn.trans_le (Nat.add_le_add h₁ h₂)))

/-- Finite-horizon recurrence verification on `0, ..., s - 1` for `IsCFiniteOfOrderLe s c`. -/
theorem aeval_shiftOp_eq_zero_of_isCFiniteOfOrderLe_of_lt {R : Type*} [CommRing R] {s : ℕ}
    {c : ℕ → R} (hc : IsCFiniteOfOrderLe s c) (T : R[X])
    (hinit : ∀ n < s, Polynomial.aeval (shiftOp R) T c n = 0) :
    Polynomial.aeval (shiftOp R) T c = 0 := by
  obtain ⟨E, hord, hsol⟩ := hc
  have hmem (P : R[X]) : Polynomial.aeval (shiftOp R) P c ∈ E.solSpace := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact E.solSpace.add_mem hp hq
    | monomial k r =>
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
        funext (shiftOp_pow_apply k c)]
      exact E.solSpace.smul_mem r ((E.is_sol_iff_mem_solSpace _).mp (hsol.shift k))
  exact funext (eq_zero_of_isCFiniteOfOrderLe_of_lt
    ⟨E, hord, (E.is_sol_iff_mem_solSpace _).mpr (hmem T)⟩ hinit)

end HankelGuessingAndFiniteHorizon

section CFiniteGeneratingFunctions

/-- Explicit numerator polynomial `∑_{n=0}^{r-1} (∑_{i=r-n}^r T.coeff i * a_{n+i-r}) X^n`. -/
noncomputable def cFiniteNumerator {R : Type*} [CommSemiring R] (r : ℕ) (T : R[X])
    (a : ℕ → R) : R[X] :=
  ∑ n ∈ Finset.range r, monomial n (∑ i ∈ Finset.Icc (r - n) r, T.coeff i * a (n + i - r))

/-- Explicit definition of `cFiniteNumerator`. -/
theorem cFiniteNumerator_def {R : Type*} [CommSemiring R] (r : ℕ) (T : R[X]) (a : ℕ → R) :
    cFiniteNumerator r T a = ∑ n ∈ Finset.range r,
      monomial n (∑ i ∈ Finset.Icc (r - n) r, T.coeff i * a (n + i - r)) := by rfl

/-- The degree of `cFiniteNumerator r T a` is strictly less than `r` in `WithBot ℕ`. -/
theorem degree_cFiniteNumerator_lt {R : Type*} [CommSemiring R] (r : ℕ) (T : R[X]) (a : ℕ → R) :
    (cFiniteNumerator r T a).degree < (r : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · simp [cFiniteNumerator]
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun n hn ↦
      (degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hn)))

/-- When `1 ≤ r`, `cFiniteNumerator r T a` has natural degree at most `r - 1`. -/
theorem natDegree_cFiniteNumerator_le {R : Type*} [CommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (T : R[X]) (a : ℕ → R) : (cFiniteNumerator r T a).natDegree ≤ r - 1 := by
  have hlt := degree_cFiniteNumerator_lt r T a
  by_cases h0 : cFiniteNumerator r T a = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hlt
    have : (cFiniteNumerator r T a).natDegree < r := Nat.cast_lt.mp hlt; omega

private theorem aeval_shiftOp_apply_eq_sum {R : Type*} [CommSemiring R] {r : ℕ} {T : R[X]}
    (hT : T.natDegree ≤ r) (a : ℕ → R) (m : ℕ) :
    Polynomial.aeval (shiftOp R) T a m = ∑ i ∈ Finset.range (r + 1), T.coeff i * a (m + i) := by
  conv_lhs => rw [Polynomial.as_sum_range' T (r + 1) (Nat.lt_succ_of_le hT)]
  simp only [map_sum, aeval_monomial, LinearMap.sum_apply, Finset.sum_apply,
    Module.algebraMap_end_apply, mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply]

private theorem coeff_reflect_mul_mk_of_lt {R : Type*} [CommSemiring R] {r : ℕ} (T : R[X])
    (a : ℕ → R) {n : ℕ} (hn : n < r) :
    PowerSeries.coeff n ((Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a) =
      (cFiniteNumerator r T a).coeff n := by
  have hrhs : (cFiniteNumerator r T a).coeff n =
      ∑ i ∈ Finset.Icc (r - n) r, T.coeff i * a (n + i - r) := by
    rw [cFiniteNumerator_def, finsetSum_coeff, Finset.sum_eq_single n]
    · exact coeff_monomial_same n _
    · exact fun m _ hmn ↦ Finsupp.single_eq_of_ne hmn.symm
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hn))
  rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (Polynomial.reflect r T : R⟦X⟧) *
      PowerSeries.coeff j (PowerSeries.mk a)) n]
  refine Finset.sum_bij (fun j _ ↦ r - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
  · have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (hj_le.trans hn.le), PowerSeries.coeff_mk]
    exact congrArg (T.coeff (r - j) * a ·) (by omega)

private theorem coeff_reflect_mul_mk_of_le {R : Type*} [CommSemiring R] {r : ℕ} {T : R[X]}
    (hT : T.natDegree ≤ r) (a : ℕ → R) {n : ℕ} (hrn : r ≤ n) :
    PowerSeries.coeff n ((Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a) =
      Polynomial.aeval (shiftOp R) T a (n - r) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (Polynomial.reflect r T : R⟦X⟧) *
      PowerSeries.coeff j (PowerSeries.mk a)) n,
    aeval_shiftOp_apply_eq_sum hT]
  have htrim : ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (Polynomial.reflect r T : R⟦X⟧) *
          PowerSeries.coeff (n - j) (PowerSeries.mk a) =
      ∑ j ∈ Finset.range (r + 1),
        PowerSeries.coeff j (Polynomial.reflect r T : R⟦X⟧) *
          PowerSeries.coeff (n - j) (PowerSeries.mk a) := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrn)) fun j _ hjr ↦ ?_
    have hgt : r < j := by simp only [Finset.mem_range] at hjr; omega
    have hrefl_lt := natDegree_reflect_le.trans_lt ((max_eq_left hT).trans_lt hgt)
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hrefl_lt, zero_mul]
  rw [htrim, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel r 1, Polynomial.coeff_coe, coeff_reflect, revAt_le (Nat.sub_le r i),
    Nat.sub_sub_self hir, PowerSeries.coeff_mk]
  exact congrArg (T.coeff i * a ·) (by omega)

/-- When `T : R[X]` is monic of `natDegree = r`, `(reflect r T : R⟦X⟧)` is a unit in `R⟦X⟧`. -/
theorem isUnit_coe_reflect_of_monic {R : Type*} [CommRing R] {r : ℕ} {T : R[X]}
    (hmonic : T.Monic) (hdeg : T.natDegree = r) : IsUnit (Polynomial.reflect r T : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, coeff_reflect,
    revAt_zero, ← hdeg, hmonic.coeff_natDegree]
  exact isUnit_one

/-- Explicit generating function identity `(reflect r T) * mk a = cFiniteNumerator r T a`. -/
theorem cFiniteNumerator_generatingFunction {R : Type*} [CommSemiring R] {r : ℕ} {T : R[X]}
    (hT : T.natDegree ≤ r) {a : ℕ → R} (hann : Polynomial.aeval (shiftOp R) T a = 0) :
    (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (cFiniteNumerator r T a : R⟦X⟧) := by
  ext n; by_cases hn : n < r
  · rw [coeff_reflect_mul_mk_of_lt T a hn, Polynomial.coeff_coe]
  · have hrn : r ≤ n := not_lt.mp hn
    have hlt := (degree_cFiniteNumerator_lt r T a).trans_le (Nat.cast_le.mpr hrn)
    rw [coeff_reflect_mul_mk_of_le hT a hrn, hann, Pi.zero_apply, Polynomial.coeff_coe,
      coeff_eq_zero_of_degree_lt hlt]

/-- Rational generating function of a $C$-finite sequence with monic degree-`r` annihilator `T`. -/
theorem cFinite_generatingFunction {R : Type*} [CommRing R] {r : ℕ} {T : R[X]}
    (hmonic : T.Monic) (hdeg : T.natDegree = r) {a : ℕ → R}
    (hann : Polynomial.aeval (shiftOp R) T a = 0) :
    ∃ P : R[X], P.degree < (r : WithBot ℕ) ∧
      (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (P : R⟦X⟧) ∧
      PowerSeries.mk a = (P : R⟦X⟧) * ↑((isUnit_coe_reflect_of_monic hmonic hdeg).unit⁻¹) := by
  refine ⟨cFiniteNumerator r T a, degree_cFiniteNumerator_lt r T a,
    cFiniteNumerator_generatingFunction hdeg.le hann, ?_⟩
  have hinv : (Polynomial.reflect r T : R⟦X⟧) *
      ↑((isUnit_coe_reflect_of_monic hmonic hdeg).unit⁻¹) = 1 := by
    have h := Units.mul_inv (isUnit_coe_reflect_of_monic hmonic hdeg).unit
    rwa [IsUnit.unit_spec] at h
  rw [← cFiniteNumerator_generatingFunction hdeg.le hann, mul_right_comm, hinv, one_mul]

/-- Positive-order `natDegree ≤ r - 1` corollary for `cFinite_generatingFunction`. -/
theorem cFinite_generatingFunction_natDegree {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    {T : R[X]} (hmonic : T.Monic) (hdeg : T.natDegree = r) {a : ℕ → R}
    (hann : Polynomial.aeval (shiftOp R) T a = 0) :
    ∃ P : R[X], P.natDegree ≤ r - 1 ∧
      (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (P : R⟦X⟧) ∧
      PowerSeries.mk a = (P : R⟦X⟧) * ↑((isUnit_coe_reflect_of_monic hmonic hdeg).unit⁻¹) := by
  refine ⟨cFiniteNumerator r T a, natDegree_cFiniteNumerator_le hr T a,
    cFiniteNumerator_generatingFunction hdeg.le hann, ?_⟩
  have hinv : (Polynomial.reflect r T : R⟦X⟧) *
      ↑((isUnit_coe_reflect_of_monic hmonic hdeg).unit⁻¹) = 1 := by
    have h := Units.mul_inv (isUnit_coe_reflect_of_monic hmonic hdeg).unit
    rwa [IsUnit.unit_spec] at h
  rw [← cFiniteNumerator_generatingFunction hdeg.le hann, mul_right_comm, hinv, one_mul]

/-- Converse generating-function annihilator theorem: if `T.natDegree ≤ r`, `P.degree < r`, and
`(reflect r T) * mk a = P`, then `T` evaluated at `shiftOp R` annihilates `a`. -/
theorem aeval_shiftOp_eq_zero_of_generatingFunction {R : Type*} [CommSemiring R] {r : ℕ}
    {T P : R[X]} (hT : T.natDegree ≤ r) (hP : P.degree < (r : WithBot ℕ)) {a : ℕ → R}
    (hgf : (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (P : R⟦X⟧)) :
    Polynomial.aeval (shiftOp R) T a = 0 := by
  ext m; have hcoeff := congrArg (PowerSeries.coeff (m + r)) hgf
  rw [coeff_reflect_mul_mk_of_le hT a (Nat.le_add_left r m), Nat.add_sub_cancel,
    Polynomial.coeff_coe,
    coeff_eq_zero_of_degree_lt (hP.trans_le (Nat.cast_le.mpr (Nat.le_add_left r m)))] at hcoeff
  exact hcoeff

/-- Converse generating-function theorem over a commutative ring for monic `T`. -/
theorem isCFiniteOfOrderLe_of_generatingFunction {R : Type*} [CommRing R] {r : ℕ} {T P : R[X]}
    (hmonic : T.Monic) (hT : T.natDegree ≤ r) (hP : P.degree < (r : WithBot ℕ)) {a : ℕ → R}
    (hgf : (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (P : R⟦X⟧)) :
    IsCFiniteOfOrderLe r a :=
  (isCFiniteOfOrderLe_iff_exists_monic_natDegree_le_aeval_eq_zero r a).mpr
    ⟨T, hmonic, hT, aeval_shiftOp_eq_zero_of_generatingFunction hT hP hgf⟩

/-- Converse generating-function theorem over a field without monicity (`T.coeff r ≠ 0`). -/
theorem isCFiniteOfOrderLe_of_generatingFunction_field {K : Type*} [Field K] {r : ℕ} {T P : K[X]}
    (hT : T.natDegree ≤ r) (hc : T.coeff r ≠ 0) (hP : P.degree < (r : WithBot ℕ)) {a : ℕ → K}
    (hgf : (Polynomial.reflect r T : K⟦X⟧) * PowerSeries.mk a = (P : K⟦X⟧)) :
    IsCFiniteOfOrderLe r a := by
  let T' : K[X] := Polynomial.C (T.coeff r)⁻¹ * T
  have hT'_le : T'.natDegree ≤ r := (natDegree_C_mul_le _ _).trans hT
  have hT'_coeff : T'.coeff r = 1 := by rw [coeff_C_mul, inv_mul_cancel₀ hc]
  have hmonic : T'.Monic := by
    rw [Monic, leadingCoeff, le_antisymm hT'_le (le_natDegree_of_ne_zero (hT'_coeff ▸ one_ne_zero)),
      hT'_coeff]
  have hann := aeval_shiftOp_eq_zero_of_generatingFunction hT hP hgf
  have hann' : Polynomial.aeval (shiftOp K) T' a = 0 := by
    rw [map_mul, aeval_C, mul_apply_eq_comp, hann, map_zero]
  exact (isCFiniteOfOrderLe_iff_exists_monic_natDegree_le_aeval_eq_zero r a).mpr
    ⟨T', hmonic, hT'_le, hann'⟩

/-- Positive-order `natDegree ≤ r - 1` corollary for `isCFiniteOfOrderLe_of_generatingFunction`. -/
theorem isCFiniteOfOrderLe_of_generatingFunction_natDegree {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) {T P : R[X]} (hmonic : T.Monic) (hT : T.natDegree ≤ r) (hP : P.natDegree ≤ r - 1)
    {a : ℕ → R} (hgf : (Polynomial.reflect r T : R⟦X⟧) * PowerSeries.mk a = (P : R⟦X⟧)) :
    IsCFiniteOfOrderLe r a :=
  isCFiniteOfOrderLe_of_generatingFunction hmonic hT
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))) hgf

end CFiniteGeneratingFunctions

section CFiniteClosure

variable {R : Type*} [CommRing R]

/-- Closure of $C$-finite sequences under termwise addition: order at most `r + s`. -/
theorem IsCFiniteOfOrderLe.add {r s : ℕ} {a b : ℕ → R}
    (ha : IsCFiniteOfOrderLe r a) (hb : IsCFiniteOfOrderLe s b) :
    IsCFiniteOfOrderLe (r + s) (fun n ↦ a n + b n) := by
  obtain ⟨E₁, h₁, ha₁⟩ := ha; obtain ⟨E₂, h₂, hb₂⟩ := hb
  exact ⟨LinearRecurrence.ofMonic (E₁.charPoly * E₂.charPoly),
    (LinearRecurrence.order_ofMonic_charPoly_mul_le E₁ E₂).trans (Nat.add_le_add h₁ h₂),
    LinearRecurrence.isSolution_ofMonic_mul_add ha₁ hb₂⟩

/-- Closure of $C$-finite sequences under termwise multiplication: order at most `r * s`. -/
theorem IsCFiniteOfOrderLe.mul {r s : ℕ} {a b : ℕ → R}
    (ha : IsCFiniteOfOrderLe r a) (hb : IsCFiniteOfOrderLe s b) :
    IsCFiniteOfOrderLe (r * s) (fun n ↦ a n * b n) := by
  obtain ⟨E₁, h₁, ha₁⟩ := ha; obtain ⟨E₂, h₂, hb₂⟩ := hb
  obtain ⟨E, hord, hsol⟩ := LinearRecurrence.exists_isSolution_mul ha₁ hb₂
  exact ⟨E, hord.trans (Nat.mul_le_mul h₁ h₂), hsol⟩

/-- Closure of $C$-finite sequences under Cauchy convolution: order at most `r + s`. -/
theorem IsCFiniteOfOrderLe.cauchy {r s : ℕ} {a b : ℕ → R}
    (ha : IsCFiniteOfOrderLe r a) (hb : IsCFiniteOfOrderLe s b) :
    IsCFiniteOfOrderLe (r + s) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
  obtain ⟨E₁, h₁, ha₁⟩ := ha; obtain ⟨E₂, h₂, hb₂⟩ := hb
  exact ⟨LinearRecurrence.ofMonic (E₁.charPoly * E₂.charPoly),
    (LinearRecurrence.order_ofMonic_charPoly_mul_le E₁ E₂).trans (Nat.add_le_add h₁ h₂),
    LinearRecurrence.isSolution_ofMonic_mul_cauchy ha₁ hb₂⟩

/-- Closure of $C$-finite sequences under partial sums: order at most `r + 1`. -/
theorem IsCFiniteOfOrderLe.partialSum {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrderLe r a) :
    IsCFiniteOfOrderLe (r + 1) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) := by
  obtain ⟨E, hord, haE⟩ := ha
  refine ⟨LinearRecurrence.ofMonic ((X - 1) * E.charPoly), ?_,
    LinearRecurrence.isSolution_partialSum haE⟩
  rw [LinearRecurrence.ofMonic_order]
  by_cases hR : Nontrivial R
  · have hX1 : (X - 1 : R[X]).natDegree ≤ 1 := by compute_degree
    have hEc : E.charPoly.natDegree = E.order :=
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    exact natDegree_mul_le.trans (by omega)
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    rw [Subsingleton.elim ((X - 1) * E.charPoly) 0, natDegree_zero]; exact Nat.zero_le _

/-- Closure of $C$-finite sequences under linear subsequences `n ↦ a (m * n)`: order at most `r`. -/
theorem IsCFiniteOfOrderLe.subseq {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrderLe r a) (m : ℕ) :
    IsCFiniteOfOrderLe r (fun n ↦ a (m * n)) := by
  obtain ⟨E, hord, haE⟩ := ha
  exact ⟨E.decimate m, (E.decimate_order m).trans_le hord,
    by simpa only [Nat.add_zero] using haE.decimate m 0⟩

/-- Exact-order addition closure corollary: order at most `r + s`. -/
theorem IsCFiniteOfOrder.add {r s : ℕ} {a b : ℕ → R} (ha : IsCFiniteOfOrder r a)
    (hb : IsCFiniteOfOrder s b) : IsCFiniteOfOrderLe (r + s) (fun n ↦ a n + b n) :=
  ha.isCFiniteOfOrderLe.add hb.isCFiniteOfOrderLe

/-- Exact-order termwise multiplication closure corollary: order at most `r * s`. -/
theorem IsCFiniteOfOrder.mul {r s : ℕ} {a b : ℕ → R} (ha : IsCFiniteOfOrder r a)
    (hb : IsCFiniteOfOrder s b) : IsCFiniteOfOrderLe (r * s) (fun n ↦ a n * b n) :=
  ha.isCFiniteOfOrderLe.mul hb.isCFiniteOfOrderLe

/-- Exact-order Cauchy product closure corollary: order at most `r + s`. -/
theorem IsCFiniteOfOrder.cauchy {r s : ℕ} {a b : ℕ → R} (ha : IsCFiniteOfOrder r a)
    (hb : IsCFiniteOfOrder s b) :
    IsCFiniteOfOrderLe (r + s) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) :=
  ha.isCFiniteOfOrderLe.cauchy hb.isCFiniteOfOrderLe

/-- Exact-order partial-sum closure corollary: order at most `r + 1`. -/
theorem IsCFiniteOfOrder.partialSum {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrder r a) :
    IsCFiniteOfOrderLe (r + 1) (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) :=
  ha.isCFiniteOfOrderLe.partialSum

/-- Exact-order linear-subsequence closure corollary: order at most `r`. -/
theorem IsCFiniteOfOrder.subseq {r : ℕ} {a : ℕ → R} (ha : IsCFiniteOfOrder r a) (m : ℕ) :
    IsCFiniteOfOrderLe r (fun n ↦ a (m * n)) := ha.isCFiniteOfOrderLe.subseq m

end CFiniteClosure

section ClosedFormSolutions

private theorem rootMultiplicity_prod_X_sub_C_pow {K : Type*} [Field K] {m : ℕ}
    {α : Fin m → K} (hα : Function.Injective α) (k : Fin m → ℕ) (i : Fin m) :
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (α j)) ^ k j).rootMultiplicity (α i) = k i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  set rest : K[X] := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) ^ k j
  have hmon₁ : ((Polynomial.X - Polynomial.C (α i)) ^ k i).Monic := (monic_X_sub_C (α i)).pow (k i)
  have hmon₂ : rest.Monic := monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow (k j)
  rw [rootMultiplicity_mul (mul_ne_zero hmon₁.ne_zero hmon₂.ne_zero), rootMultiplicity_X_sub_C_pow]
  have hrest0 : rest.rootMultiplicity (α i) = 0 := by
    refine rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [IsRoot.def, eval_prod] at hroot
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hroot
    rw [eval_pow, eval_sub, eval_X, eval_C] at hj0
    exact (Finset.mem_erase.mp hj).1 (hα (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hj0)).symm)
  rw [hrest0, add_zero]

/-- Exponential-polynomial closed form for $C$-finite sequences with nonzero characteristic roots:
over a characteristic-zero field `K`, if `α : Fin m → K` is injective with `∀ i, α i ≠ 0`,
`∀ i, 1 ≤ k i`, and `∏ i, (N - α i) ^ k i` annihilates `a`, then there exists a unique tuple
`P : Fin m → K[X]` with `(P i).degree < k i` (and `(P i).natDegree ≤ k i - 1`) such that
`a n = ∑ i : Fin m, (P i).eval (n : K) * (α i) ^ n` for all `n : ℕ`. -/
theorem existsUnique_closedForm_of_aeval_prod_eq_zero {K : Type*} [Field K] [CharZero K]
    {m : ℕ} {α : Fin m → K} (hα_inj : Function.Injective α) (hα_ne : ∀ i : Fin m, α i ≠ 0)
    {k : Fin m → ℕ} (hk : ∀ i : Fin m, 1 ≤ k i) {a : ℕ → K}
    (hann : Polynomial.aeval (shiftOp K)
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) ^ k i) a = 0) :
    ∃! P : Fin m → K[X],
      (∀ i : Fin m, (P i).degree < (k i : WithBot ℕ) ∧ (P i).natDegree ≤ k i - 1) ∧
      ∀ n : ℕ, a n = ∑ i : Fin m, (P i).eval (n : K) * (α i) ^ n := by
  classical
  set T : K[X] := ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) ^ k i
  have hT_monic : T.Monic := monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (α i)).pow (k i)
  let E : LinearRecurrence K := LinearRecurrence.ofMonic T
  have hchar : E.charPoly = T := LinearRecurrence.charPoly_ofMonic hT_monic
  have hsol : E.IsSolution a := (LinearRecurrence.isSolution_ofMonic_iff hT_monic).mpr hann
  have hsplit : E.charPoly.Splits := by
    rw [hchar]; exact Splits.prod fun i _ ↦ (Splits.X_sub_C (α i)).pow (k i)
  have h0 : E.charPoly.coeff 0 ≠ 0 := by
    rw [hchar, coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
    exact pow_ne_zero (k i) (neg_ne_zero.mpr (hα_ne i))
  have hroots : E.charPoly.roots.toFinset = Finset.univ.image α := by
    ext θ; simp only [Multiset.mem_toFinset, mem_roots hT_monic.ne_zero, hchar, IsRoot.def,
      Finset.mem_image, Finset.mem_univ, true_and]
    rw [eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨i, hθ⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
    · rw [eval_pow, eval_sub, eval_X, eval_C] at hi
      exact ⟨i, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)).symm⟩
    · subst hθ; have := hk i; rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)]
  obtain ⟨Q, hQdeg, hQeq⟩ := E.exists_eq_sum_eval_mul_pow hsplit h0 hsol
  let P₀ : Fin m → K[X] := fun i ↦ Q (α i)
  have hP₀_deg (i : Fin m) : (P₀ i).degree < (k i : WithBot ℕ) ∧ (P₀ i).natDegree ≤ k i - 1 := by
    have hmem : α i ∈ E.charPoly.roots := by
      rw [← Multiset.mem_toFinset, hroots]; exact Finset.mem_image_of_mem α (Finset.mem_univ i)
    have hd : (P₀ i).degree < (k i : WithBot ℕ) := by
      have h := hQdeg (α i) hmem
      rwa [hchar, rootMultiplicity_prod_X_sub_C_pow hα_inj k i] at h
    refine ⟨hd, ?_⟩
    by_cases hp0 : P₀ i = 0
    · simp [hp0]
    · rw [degree_eq_natDegree hp0] at hd
      have : (P₀ i).natDegree < k i := Nat.cast_lt.mp hd; have := hk i; omega
  have hP₀_sum (n : ℕ) : a n = ∑ i : Fin m, (P₀ i).eval (n : K) * (α i) ^ n := by
    rw [hQeq n, hroots, Finset.sum_image fun i _ j _ hij ↦ hα_inj hij]
  refine ⟨P₀, ⟨hP₀_deg, hP₀_sum⟩, fun P₁ ⟨_, hP₁_sum⟩ ↦ ?_⟩
  let q₀ : K → K[X] := fun θ ↦ if h : ∃ i : Fin m, α i = θ then P₀ h.choose else 0
  let q₁ : K → K[X] := fun θ ↦ if h : ∃ i : Fin m, α i = θ then P₁ h.choose else 0
  have hq_apply (P : Fin m → K[X]) (i : Fin m) :
      (if h : ∃ j : Fin m, α j = α i then P h.choose else 0) = P i := by
    have hex : ∃ j : Fin m, α j = α i := ⟨i, rfl⟩
    rw [dite_eq_left hex]; exact congrArg P (hα_inj hex.choose_spec)
  have hs_ne : ∀ θ ∈ Finset.univ.image α, θ ≠ 0 := by
    intro θ hθ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hθ; exact hα_ne i
  have hsum_eq (n : ℕ) : ∑ θ ∈ Finset.univ.image α, (q₁ θ).eval (n : K) * θ ^ n =
      ∑ θ ∈ Finset.univ.image α, (q₀ θ).eval (n : K) * θ ^ n := by
    rw [Finset.sum_image fun i _ j _ hij ↦ hα_inj hij,
      Finset.sum_image fun i _ j _ hij ↦ hα_inj hij]
    simp only [q₀, q₁, hq_apply, ← hP₁_sum n, hP₀_sum n]
  have hall := (TauCeti.sum_eval_mul_pow_eq_iff hs_ne).mp hsum_eq
  funext i; simpa only [q₀, q₁, hq_apply] using hall (α i) (Finset.mem_image_of_mem α (mem_univ i))

/-- General closed form allowing `0` among the characteristic roots (`n ≥ T.rootMultiplicity 0`). -/
theorem exists_closedForm_of_ge_rootMultiplicity_zero {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {m : ℕ} (α : Fin m → K) (k : Fin m → ℕ) {a : ℕ → K}
    (hann : Polynomial.aeval (shiftOp K) (∏ i : Fin m, (X - C (α i)) ^ k i) a = 0) :
    let T : K[X] := ∏ i : Fin m, (X - C (α i)) ^ k i
    ∃ P : K → K[X], (∀ θ ∈ T.roots, θ ≠ 0 → (P θ).degree < T.rootMultiplicity θ) ∧
      ∀ n : ℕ, T.rootMultiplicity 0 ≤ n →
        a n = ∑ θ ∈ T.roots.toFinset.erase 0, (P θ).eval (n : K) * θ ^ n := by
  intro T
  have hmonic : T.Monic := monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (α i)).pow (k i)
  let E := LinearRecurrence.ofMonic T
  have hchar : E.charPoly = T := LinearRecurrence.charPoly_ofMonic hmonic
  have hsplit : E.charPoly.Splits := by
    rw [hchar]; exact Splits.prod fun i _ ↦ (Splits.X_sub_C (α i)).pow (k i)
  simpa only [hchar] using
    (E.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero hsplit).mp
      ((LinearRecurrence.isSolution_ofMonic_iff hmonic).mpr hann)

/-- Converse closed-form annihilator theorem over any commutative ring `R`. -/
theorem aeval_prod_eq_zero_of_closedForm {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    (k : Fin m → ℕ) {P : Fin m → R[X]} (hP : ∀ i : Fin m, (P i).degree < (k i : WithBot ℕ))
    {a : ℕ → R} (ha : ∀ n : ℕ, a n = ∑ i : Fin m, (P i).eval (n : R) * (α i) ^ n) :
    Polynomial.aeval (shiftOp R) (∏ i : Fin m, (X - C (α i)) ^ k i) a = 0 := by
  rw [show a = ∑ i : Fin m, fun n : ℕ ↦ (P i).eval (n : R) * (α i) ^ n from
    funext fun n ↦ by rw [ha n, Finset.sum_apply], map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun j : Fin m ↦ (X - C (α j)) ^ k j) (mem_univ i)
  have hker := LinearMap.mem_ker.mp
    (Module.End.mem_genEigenspace_nat.mp ((P i).eval_mul_pow_mem_genEigenspace (α i) (hP i)))
  have hann_i : Polynomial.aeval (shiftOp R) ((X - C (α i)) ^ k i)
      (fun n : ℕ ↦ (P i).eval (n : R) * (α i) ^ n) = 0 := by
    simpa only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, shiftOp_def]
      using hker
  rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, hann_i, map_zero]

/-- Any exponential-polynomial sequence with `(P i).degree < k i` has order `∑ i, k i`. -/
theorem isCFiniteOfOrder_of_closedForm {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    (k : Fin m → ℕ) {P : Fin m → R[X]} (hP : ∀ i : Fin m, (P i).degree < (k i : WithBot ℕ))
    {a : ℕ → R} (ha : ∀ n : ℕ, a n = ∑ i : Fin m, (P i).eval (n : R) * (α i) ^ n) :
    IsCFiniteOfOrder (∑ i : Fin m, k i) a := by
  set T : R[X] := ∏ i : Fin m, (X - C (α i)) ^ k i
  have hmonic : T.Monic := monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (α i)).pow (k i)
  have hdeg : T.natDegree ≤ ∑ i : Fin m, k i :=
    (natDegree_prod_le Finset.univ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      have h1 : (X - C (α i)).natDegree ≤ 1 := by compute_degree
      exact natDegree_pow_le.trans ((Nat.mul_le_mul_left (k i) h1).trans_eq (Nat.mul_one (k i)))
  exact ((isCFiniteOfOrderLe_iff_exists_monic_natDegree_le_aeval_eq_zero _ a).mpr
    ⟨T, hmonic, hdeg, aeval_prod_eq_zero_of_closedForm α k hP ha⟩).to_isCFiniteOfOrder

/-- Positive-multiplicity `natDegree ≤ k i - 1` corollary for `isCFiniteOfOrder_of_closedForm`. -/
theorem isCFiniteOfOrder_of_closedForm_natDegree {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    {k : Fin m → ℕ} (hk : ∀ i : Fin m, 1 ≤ k i) {P : Fin m → R[X]}
    (hP : ∀ i : Fin m, (P i).natDegree ≤ k i - 1) {a : ℕ → R}
    (ha : ∀ n : ℕ, a n = ∑ i : Fin m, (P i).eval (n : R) * (α i) ^ n) :
    IsCFiniteOfOrder (∑ i : Fin m, k i) a := by
  refine isCFiniteOfOrder_of_closedForm α k (fun i ↦ ?_) ha
  have := hk i; have := hP i; exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))

end ClosedFormSolutions

section WorkedCFiniteExamples

/-- Quarter-square floor sequence $a_n = \lfloor (n / 2)^2 \rfloor = \lfloor n^2 / 4 \rfloor$. -/
def floorQuarterSq (K : Type*) [Semiring K] (n : ℕ) : K := (((n ^ 2) / 4 : ℕ) : K)

/-- Explicit definition of `floorQuarterSq`. -/
theorem floorQuarterSq_def (K : Type*) [Semiring K] (n : ℕ) :
    floorQuarterSq K n = (((n ^ 2) / 4 : ℕ) : K) := by rfl

/-- The Fibonacci sequence $b_n = F_n$ cast into a semiring `K`. -/
def fibSeq (K : Type*) [Semiring K] (n : ℕ) : K := (Nat.fib n : K)

/-- Explicit definition of `fibSeq`. -/
theorem fibSeq_def (K : Type*) [Semiring K] (n : ℕ) : fibSeq K n = (Nat.fib n : K) := by rfl

/-- Initial values of `floorQuarterSq` at `0, 1, 2, 3`. -/
@[simp]
theorem floorQuarterSq_init (K : Type*) [Semiring K] :
    floorQuarterSq K 0 = 0 ∧ floorQuarterSq K 1 = 0 ∧
      floorQuarterSq K 2 = 1 ∧ floorQuarterSq K 3 = 2 := by simp [floorQuarterSq]

/-- Even-index formula `floorQuarterSq K (2 * n) = n ^ 2`. -/
@[simp, grind =]
theorem floorQuarterSq_two_mul (K : Type*) [Semiring K] (n : ℕ) :
    floorQuarterSq K (2 * n) = (n : K) ^ 2 := by
  have h : (2 * n) ^ 2 / 4 = n ^ 2 := by
    rw [show (2 * n) ^ 2 = 4 * n ^ 2 by ring, Nat.mul_div_right _ (by omega)]
  simp [floorQuarterSq, h]

/-- Odd-index formula `floorQuarterSq K (2 * n + 1) = n ^ 2 + n`. -/
@[simp, grind =]
theorem floorQuarterSq_two_mul_add_one (K : Type*) [Semiring K] (n : ℕ) :
    floorQuarterSq K (2 * n + 1) = (n : K) ^ 2 + (n : K) := by
  have h : (2 * n + 1) ^ 2 / 4 = n ^ 2 + n := by
    rw [show (2 * n + 1) ^ 2 = 1 + 4 * (n ^ 2 + n) by ring]; omega
  simp [floorQuarterSq, h]

/-- Fibonacci recurrence `fibSeq K (n + 2) = fibSeq K (n + 1) + fibSeq K n`. -/
theorem fibSeq_add_two (K : Type*) [Semiring K] (n : ℕ) :
    fibSeq K (n + 2) = fibSeq K (n + 1) + fibSeq K n := by simp [fibSeq, Nat.fib_add_two, add_comm]

section CommRingExamples

variable (K : Type*) [CommRing K]

/-- Over any commutative ring `K`, `8 * floorQuarterSq K n = 2 * n ^ 2 - 1 + (-1) ^ n`. -/
theorem eight_mul_floorQuarterSq (n : ℕ) :
    8 * floorQuarterSq K n = 2 * (n : K) ^ 2 - 1 + (-1 : K) ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [floorQuarterSq_two_mul, pow_mul, neg_one_sq, one_pow]; push_cast; ring
  · rw [floorQuarterSq_two_mul_add_one, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    push_cast; ring

/-- Order-4 homogeneous linear recurrence for `floorQuarterSq`. -/
theorem floorQuarterSq_rec (n : ℕ) :
    floorQuarterSq K (n + 4) - 2 * floorQuarterSq K (n + 3) +
      2 * floorQuarterSq K (n + 1) - floorQuarterSq K n = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 4 = 2 * (m + 2) by omega, show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring
  · rw [show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega,
      show 2 * m + 1 + 3 = 2 * (m + 2) by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring

/-- Shift-operator annihilator `(N + 1)(N - 1) ^ 3` for `floorQuarterSq`. -/
theorem aeval_shiftOp_floorQuarterSq :
    Polynomial.aeval (shiftOp K) ((X + 1) * (X - 1) ^ 3 : K[X]) (floorQuarterSq K) = 0 := by
  rw [show ((X + 1) * (X - 1) ^ 3 : K[X]) = X ^ 4 - C 2 * X ^ 3 + C 2 * X - 1 by
    simp only [map_ofNat]; ring]; ext n
  simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, LinearMap.sub_apply,
    LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Module.algebraMap_end_apply,
    mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply, shiftOp_apply,
    one_apply_eq_self]
  exact floorQuarterSq_rec K n

/-- `floorQuarterSq K` is $C$-finite of order `4` over any commutative ring `K`. -/
theorem isCFiniteOfOrder_floorQuarterSq : IsCFiniteOfOrder 4 (floorQuarterSq K) := by
  let T : K[X] := (X + 1) * (X - 1) ^ 3
  have hdeg : T.natDegree ≤ 4 := by
    rw [show T = X ^ 4 - 2 * X ^ 3 + 2 * X - 1 by ring]; compute_degree
  exact ((isCFiniteOfOrderLe_iff_exists_monic_natDegree_le_aeval_eq_zero 4 _).mpr
    ⟨T, (monic_X_add_C 1).mul ((monic_X_sub_C 1).pow 3), hdeg,
      aeval_shiftOp_floorQuarterSq K⟩).to_isCFiniteOfOrder

/-- Generating function `(1 + X)(1 - X) ^ 3 * mk (floorQuarterSq K) = X ^ 2`. -/
theorem floorQuarterSq_generatingFunction :
    ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 : K⟦X⟧) *
      PowerSeries.mk (floorQuarterSq K) = PowerSeries.X ^ 2 := by
  rw [show ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 : K⟦X⟧) *
      PowerSeries.mk (floorQuarterSq K) =
    PowerSeries.mk (floorQuarterSq K) -
      (2 : ℕ) • (PowerSeries.X ^ 1 * PowerSeries.mk (floorQuarterSq K)) +
      (2 : ℕ) • (PowerSeries.X ^ 3 * PowerSeries.mk (floorQuarterSq K)) -
      PowerSeries.X ^ 4 * PowerSeries.mk (floorQuarterSq K) by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring]; ext n
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rcases n with _ | _ | _ | _ | m
  · simp [floorQuarterSq]
  · simp [floorQuarterSq]
  · simp [floorQuarterSq]
  · simp [floorQuarterSq]
  · rw [ite_eq_left (by omega : 1 ≤ m + 4), ite_eq_left (by omega : 3 ≤ m + 4),
      ite_eq_left (by omega : 4 ≤ m + 4), ite_eq_right (by omega : m + 4 ≠ 2), Nat.add_sub_cancel]
    exact floorQuarterSq_rec K m

/-- Shift-operator annihilator `(N ^ 2 - N - 1)` for `fibSeq`. -/
theorem aeval_shiftOp_fibSeq :
    Polynomial.aeval (shiftOp K) (X ^ 2 - X - 1 : K[X]) (fibSeq K) = 0 := by
  ext n; simp only [map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply, Pi.sub_apply,
    Pi.zero_apply, shiftOp_pow_apply, shiftOp_apply, one_apply_eq_self, fibSeq_add_two]; ring

/-- Generating function `(1 - X - X ^ 2) * mk (fibSeq K) = X`. -/
theorem fibSeq_generatingFunction :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 : K⟦X⟧) * PowerSeries.mk (fibSeq K) = PowerSeries.X := by
  rw [show (1 - PowerSeries.X - PowerSeries.X ^ 2 : K⟦X⟧) * PowerSeries.mk (fibSeq K) =
    PowerSeries.mk (fibSeq K) - PowerSeries.X ^ 1 * PowerSeries.mk (fibSeq K) -
      PowerSeries.X ^ 2 * PowerSeries.mk (fibSeq K) by ring]
  ext n; simp only [map_sub, coeff_X_pow_mul_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases n with _ | _ | m
  · simp [fibSeq]
  · simp [fibSeq]
  · rw [ite_eq_left (by omega : 1 ≤ m + 2), ite_eq_left (by omega : 2 ≤ m + 2),
      ite_eq_right (by omega : m + 2 ≠ 1), Nat.add_sub_cancel]
    change fibSeq K (m + 2) - fibSeq K (m + 1) - fibSeq K m = 0; rw [fibSeq_add_two]; ring

/-- Generating function of `floorQuarterSq + fibSeq`. -/
theorem floorQuarterSq_add_fibSeq_generatingFunction :
    ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X - PowerSeries.X ^ 2) :
        K⟦X⟧) * PowerSeries.mk (fun n ↦ floorQuarterSq K n + fibSeq K n) =
      -PowerSeries.X *
        (PowerSeries.X ^ 4 - PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X - 1) := by
  have hmk : PowerSeries.mk (fun n ↦ floorQuarterSq K n + fibSeq K n) =
      PowerSeries.mk (floorQuarterSq K) + PowerSeries.mk (fibSeq K) := by ext n; simp
  rw [hmk]
  linear_combination (1 - PowerSeries.X - PowerSeries.X ^ 2) * floorQuarterSq_generatingFunction K +
    (1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 * fibSeq_generatingFunction K

/-- Shift-operator annihilator `(N + 1)(N - 1)^3(N^2 - N - 1)` for `floorQuarterSq + fibSeq`. -/
theorem aeval_shiftOp_floorQuarterSq_add_fibSeq :
    Polynomial.aeval (shiftOp K) ((X + 1) * (X - 1) ^ 3 * (X ^ 2 - X - 1) : K[X])
      (fun n ↦ floorQuarterSq K n + fibSeq K n) = 0 := by
  let P₁ : K[X] := (X + 1) * (X - 1) ^ 3; let P₂ : K[X] := X ^ 2 - X - 1
  change Polynomial.aeval (shiftOp K) (P₁ * P₂) (floorQuarterSq K + fibSeq K) = 0
  have h1 : Polynomial.aeval (shiftOp K) (P₁ * P₂) (floorQuarterSq K) = 0 := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, aeval_shiftOp_floorQuarterSq, map_zero]
  have h2 : Polynomial.aeval (shiftOp K) (P₁ * P₂) (fibSeq K) = 0 := by
    rw [map_mul, mul_apply_eq_comp, aeval_shiftOp_fibSeq, map_zero]
  rw [map_add, h1, h2, add_zero]

/-- Generating function of the Cauchy product of `floorQuarterSq` and `fibSeq`. -/
theorem floorQuarterSq_cauchy_fibSeq_generatingFunction :
    ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X - PowerSeries.X ^ 2) :
        K⟦X⟧) *
      PowerSeries.mk (fun n ↦ ∑ i ∈ Finset.range (n + 1), floorQuarterSq K i * fibSeq K (n - i)) =
      PowerSeries.X ^ 3 := by
  have hmk : PowerSeries.mk (fun n ↦ ∑ i ∈ range (n + 1), floorQuarterSq K i * fibSeq K (n - i)) =
      PowerSeries.mk (floorQuarterSq K) * PowerSeries.mk (fibSeq K) := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]; simp_rw [PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ floorQuarterSq K i * fibSeq K j) n).symm
  rw [hmk, mul_mul_mul_comm, floorQuarterSq_generatingFunction, fibSeq_generatingFunction]; ring

/-- Shift-operator annihilator `(N + 1)(N - 1)^3(N^2 - N - 1)` for `floorQuarterSq ⋆ fibSeq`. -/
theorem aeval_shiftOp_floorQuarterSq_cauchy_fibSeq :
    Polynomial.aeval (shiftOp K) ((X + 1) * (X - 1) ^ 3 * (X ^ 2 - X - 1) : K[X])
      (fun n ↦ ∑ i ∈ Finset.range (n + 1), floorQuarterSq K i * fibSeq K (n - i)) = 0 := by
  let P₁ : K[X] := (X + 1) * (X - 1) ^ 3; let E₂ : LinearRecurrence K := ⟨2, ![1, 1]⟩
  have hE₂ : E₂.charPoly = X ^ 2 - X - 1 := by
    simp only [E₂, LinearRecurrence.charPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← C_mul_X_pow_eq_monomial, map_one]; ring
  have hm₁ : P₁.Monic := (monic_X_add_C 1).mul ((monic_X_sub_C 1).pow 3)
  have hm₂ : (X ^ 2 - X - 1 : K[X]).Monic := hE₂ ▸ E₂.charPoly_monic
  have hs₁ := (LinearRecurrence.isSolution_ofMonic_iff hm₁).mpr (aeval_shiftOp_floorQuarterSq K)
  have hs₂ := E₂.isSolution_iff_aeval_charPoly_apply.mpr (hE₂ ▸ aeval_shiftOp_fibSeq K)
  have hcauchy := LinearRecurrence.isSolution_ofMonic_mul_cauchy hs₁ hs₂
  rw [LinearRecurrence.charPoly_ofMonic hm₁, hE₂] at hcauchy
  exact (LinearRecurrence.isSolution_ofMonic_iff (hm₁.mul hm₂)).mp hcauchy

/-- Generating function `(1 + X)(1 - X)^4 * mk (partialSum a) = X ^ 2` for `floorQuarterSq`. -/
theorem floorQuarterSq_partialSum_generatingFunction :
    ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 4 : K⟦X⟧) *
      PowerSeries.mk (fun n ↦ ∑ i ∈ range (n + 1), floorQuarterSq K i) = PowerSeries.X ^ 2 := by
  have hps : (1 - PowerSeries.X : K⟦X⟧) *
      PowerSeries.mk (fun n ↦ ∑ i ∈ range (n + 1), floorQuarterSq K i) =
      PowerSeries.mk (floorQuarterSq K) := by
    rw [sub_mul, one_mul, ← pow_one PowerSeries.X]; ext n
    simp only [map_sub, coeff_X_pow_mul_mk, PowerSeries.coeff_mk]
    rcases n with _ | m <;> simp [Finset.sum_range_succ]
  rw [show ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 4 : K⟦X⟧) =
    ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3) * (1 - PowerSeries.X) by ring,
    mul_assoc, hps, floorQuarterSq_generatingFunction]

/-- Shift-operator annihilator `(N + 1)(N - 1)^4` for the partial sums of `floorQuarterSq`. -/
theorem aeval_shiftOp_floorQuarterSq_partialSum :
    Polynomial.aeval (shiftOp K) ((X + 1) * (X - 1) ^ 4 : K[X])
      (fun n ↦ ∑ i ∈ range (n + 1), floorQuarterSq K i) = 0 := by
  let P₁ : K[X] := (X + 1) * (X - 1) ^ 3
  have hm₁ : P₁.Monic := (monic_X_add_C 1).mul ((monic_X_sub_C 1).pow 3)
  have hs₁ := (LinearRecurrence.isSolution_ofMonic_iff hm₁).mpr (aeval_shiftOp_floorQuarterSq K)
  have hps := LinearRecurrence.isSolution_partialSum hs₁
  rw [LinearRecurrence.charPoly_ofMonic hm₁] at hps
  have hann := (LinearRecurrence.isSolution_ofMonic_iff ((monic_X_sub_C 1).mul hm₁)).mp hps
  rwa [map_one, ← shiftOp_def K, show (X - 1) * P₁ = (X + 1) * (X - 1) ^ 4 by dsimp [P₁]; ring]
    at hann

/-- Decimation example: `n ↦ floorQuarterSq K (2 * n)` is annihilated by `(N - 1) ^ 3`. -/
theorem aeval_shiftOp_floorQuarterSq_two_mul :
    Polynomial.aeval (shiftOp K) ((X - 1) ^ 3 : K[X]) (fun n ↦ floorQuarterSq K (2 * n)) = 0 := by
  simpa only [map_pow, map_sub, map_one, aeval_X] using
    shiftOp_sub_one_pow_eq_zero_of_isPolySeqOfDeg
      ⟨X ^ 2, by compute_degree, fun n ↦ by simp [floorQuarterSq_two_mul]⟩

/-- Order-8 recurrence for the Hadamard product `n ↦ floorQuarterSq K n * fibSeq K n`. -/
theorem aeval_shiftOp_floorQuarterSq_mul_fibSeq :
    Polynomial.aeval (shiftOp K) ((X ^ 2 + X - 1) * (X ^ 2 - X - 1) ^ 3 : K[X])
      (fun n ↦ floorQuarterSq K n * fibSeq K n) = 0 := by
  let a := floorQuarterSq K; let b := fibSeq K
  have ha (m : ℕ) : a (m + 4) = 2 * a (m + 3) - 2 * a (m + 1) + a m := by
    have h := floorQuarterSq_rec K m; dsimp [a]; linear_combination h
  have hb (m : ℕ) : b (m + 2) = b (m + 1) + b m := fibSeq_add_two K m
  let Q : K[X] := X ^ 8 - C 2 * X ^ 7 - C 4 * X ^ 6 + C 8 * X ^ 5 + C 5 * X ^ 4 -
    C 8 * X ^ 3 - C 4 * X ^ 2 + C 2 * X + 1
  rw [show ((X ^ 2 + X - 1) * (X ^ 2 - X - 1) ^ 3 : K[X]) = Q by simp only [Q, map_ofNat]; ring]
  ext n; change Polynomial.aeval (shiftOp K) Q (fun k ↦ a k * b k) n = 0
  dsimp only [Q]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, LinearMap.add_apply,
    LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply, Module.algebraMap_end_apply, mul_apply_eq_comp,
    Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply, shiftOp_apply, one_apply_eq_self]
  rw [ha (n + 4), ha (n + 3), ha (n + 2), ha (n + 1), ha n,
    hb (n + 6), hb (n + 5), hb (n + 4), hb (n + 3), hb (n + 2), hb (n + 1), hb n]; ring

/-- Order-8 recurrence `(N + 1)^3 (N - 1)^5` for `n ↦ floorQuarterSq K n ^ 2`. -/
theorem aeval_shiftOp_floorQuarterSq_sq :
    Polynomial.aeval (shiftOp K) ((X + 1) ^ 3 * (X - 1) ^ 5 : K[X])
      (fun n ↦ floorQuarterSq K n ^ 2) = 0 := by
  rw [show ((X + 1) ^ 3 * (X - 1) ^ 5 : K[X]) =
    X ^ 8 - C 2 * X ^ 7 - C 2 * X ^ 6 + C 6 * X ^ 5 - C 6 * X ^ 3 + C 2 * X ^ 2 + C 2 * X - 1 by
    simp only [map_ofNat]; ring]; ext n
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, LinearMap.add_apply,
    LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Module.algebraMap_end_apply,
    mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply, shiftOp_apply,
    one_apply_eq_self]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 8 = 2 * (m + 4) by omega, show 2 * m + 7 = 2 * (m + 3) + 1 by omega,
      show 2 * m + 6 = 2 * (m + 3) by omega, show 2 * m + 5 = 2 * (m + 2) + 1 by omega,
      show 2 * m + 3 = 2 * (m + 1) + 1 by omega, show 2 * m + 2 = 2 * (m + 1) by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring
  · rw [show 2 * m + 1 + 8 = 2 * (m + 4) + 1 by omega, show 2 * m + 1 + 7 = 2 * (m + 4) by omega,
      show 2 * m + 1 + 6 = 2 * (m + 3) + 1 by omega, show 2 * m + 1 + 5 = 2 * (m + 3) by omega,
      show 2 * m + 1 + 3 = 2 * (m + 2) by omega, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring

/-- Nonlinear identity for $a_n = \lfloor (n / 2)^2 \rfloor$. -/
theorem floorQuarterSq_nonlinear_identity (n : ℕ) :
    floorQuarterSq K (n + 1) - floorQuarterSq K n * floorQuarterSq K (n + 1) +
      floorQuarterSq K n * floorQuarterSq K (n + 2) + floorQuarterSq K (n + 1) ^ 2 -
      floorQuarterSq K (n + 1) * floorQuarterSq K (n + 2) = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    simp only [floorQuarterSq_two_mul, floorQuarterSq_two_mul_add_one]; push_cast; ring

end CommRingExamples

/-- Closed-form formula `floorQuarterSq K n = n ^ 2 / 4 - 1 / 8 + (-1) ^ n / 8`. -/
theorem floorQuarterSq_closedForm {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    floorQuarterSq K n = (n : K) ^ 2 / 4 - 1 / 8 + (-1 : K) ^ n / 8 := by
  apply mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0); rw [eight_mul_floorQuarterSq]; ring

end WorkedCFiniteExamples

end Papers.arxiv_2201_08035
