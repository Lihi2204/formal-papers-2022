module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Decimation
public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_14852.Preliminaries

/-!
# Uniform Recurrences Along Arithmetic Multiples

This module formalizes Section 2 (`\label{sec:uniform_recurrences}`) of Robert Dougherty-Bliss,
*"The Meta-C-Finite Ansatz"* (`arXiv:2206.14852v1`), constructing the explicit uniform recurrence
coefficient sequences `c_k(m)` governing the decimated subsequences `n ↦ a(n m)` of C-finite
sequences and proving Proposition 1 (`\label{uniform-rec}`), the general second-order uniform
annihilator example, and the Fibonacci counterexamples over `ℚ` and `ℂ` to the unrepaired sign in
the final coefficient formula of Proposition 1. Everything is proved under standard Lean axioms.

## Main declarations

* `uniformRecCoeff`, `uniformRecCoeff_def`, `uniformRecCoeff_zero_left`, `uniformRecCoeff_map`,
  `uniformRecCoeff_eq_decimate_coeffs`: the `k`-th uniform recurrence coefficient sequence
  `m ↦ -(E.tupleSucc ^ m).charpoly.coeff (E.order - k)` over any commutative ring and its
  compatibility with ring homomorphisms and `LinearRecurrence.decimate`.
* `uniformRecCoeff_one_eq_trace_companionMatrix_pow`, `isSolution_uniformRecCoeff_one`,
  `uniformRecCoeff_order_eq_neg_one_pow_mul_det`: trace formula and Cayley--Hamilton recurrence
  proof for `c_1(m)`, together with the determinant power formula
  `c_d(m) = (-1) ^ (d + 1) * ((-1) ^ d * E.charPoly.coeff 0) ^ m` over any commutative ring.
* `uniform_recurrence_of_isSolution_add`, `uniformRec_eq_sum_of_isSolution`,
  `isCFinite_uniformRecCoeff`, `minRecurrence_order_uniformRecCoeff_le`,
  `uniform_recurrence_of_isSolution`: uniform recurrence, C-finiteness, and binomial minimal-order
  bound `≤ d.choose k` for any positive-order linear recurrence over a field.
* `minCharPoly_zero`, `minRecurrence_order_zero`, `minRecurrence_order_pos_iff_ne_zero`,
  `uniform_recurrence_minRecurrence`, `uniform_recurrence`, `uniform_recurrence_of_ne_zero`:
  repaired Proposition 1 specialized to the minimal recurrence of any nonzero C-finite sequence
  over a field.
* `uniform_recurrence_general_second_order`, `isSolution_ofMonic_general_second_order`: the general
  second-order decimated annihilator `(X - C (r₁ ^ m)) * (X - C (r₂ ^ m)) =`
  `X ^ 2 - C (r₁ ^ m + r₂ ^ m) * X + C ((r₁ * r₂) ^ m)`.
* `minCharPoly_fib`, `minRecurrence_fib_order`, `prop1_unrepaired_false_on_fib_charZero`,
  `prop1_unrepaired_false_on_fib`, `prop1_unrepaired_false_on_fib_complex`: minimal polynomial and
  order of the Fibonacci sequence, refuting the unrepaired `c_d(k) = ω ^ k` sign in Proposition 1.

## Source correspondence

* Section 2 (`\label{sec:uniform_recurrences}`):
  * Proposition 1 (`\label{uniform-rec}`), repaired statement and constructive root-power proof
    (`\label{polyM}`): `uniformRecCoeff`, `uniform_recurrence_of_isSolution_add`,
    `uniform_recurrence_of_isSolution`, `uniform_recurrence_minRecurrence`, `uniform_recurrence`,
    `uniform_recurrence_of_ne_zero`
  * Example: General second-order: `uniform_recurrence_general_second_order`,
    `isSolution_ofMonic_general_second_order`
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Uniform recurrence coefficients over a commutative ring -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The `k`-th uniform recurrence coefficient sequence `m ↦ c_k(m)` of a linear recurrence `E`
over a commutative ring `R`, defined as the negated degree-`(E.order - k)` coefficient of the
characteristic polynomial of `E.tupleSucc ^ m`. -/
noncomputable def uniformRecCoeff (E : LinearRecurrence R) (k m : ℕ) : R :=
  -(E.tupleSucc ^ m).charpoly.coeff (E.order - k)

/-- Explicit formula for `uniformRecCoeff` in terms of `(E.tupleSucc ^ m).charpoly`. -/
theorem uniformRecCoeff_def (E : LinearRecurrence R) (k m : ℕ) :
    uniformRecCoeff E k m = -(E.tupleSucc ^ m).charpoly.coeff (E.order - k) := by
  rfl

private lemma charpoly_companionMatrix_pow (E : LinearRecurrence R) (m : ℕ) :
    (E.companionMatrix ^ m).charpoly = (E.tupleSucc ^ m).charpoly := by
  rw [← Matrix.charpoly_toLin']
  congr 1
  have hpow :
      Matrix.toLin' (E.companionMatrix ^ m) = (Matrix.toLin' E.companionMatrix) ^ m :=
    (Matrix.toLinAlgEquiv' :
      Matrix (Fin E.order) (Fin E.order) R ≃ₐ[R] _).map_pow E.companionMatrix m
  rw [hpow, toLin'_companionMatrix]

/-- At `k = 0`, `uniformRecCoeff E 0 m` equals `-1` (negating the monic leading coefficient at
degree `E.order`). -/
@[simp, grind =]
theorem uniformRecCoeff_zero_left (E : LinearRecurrence R) (m : ℕ) :
    uniformRecCoeff E 0 m = -1 := by
  nontriviality R
  rw [uniformRecCoeff_def, Nat.sub_zero]
  have hd : (E.tupleSucc ^ m).charpoly.natDegree = E.order := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hmon := (LinearMap.charpoly_monic (E.tupleSucc ^ m)).coeff_natDegree
  rw [hd] at hmon
  rw [hmon]

/-- Pushing a linear recurrence forward along a ring homomorphism `f : R →+* S` maps its uniform
recurrence coefficients via `f`. -/
@[simp, grind =]
theorem uniformRecCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (E : LinearRecurrence R)
    (k m : ℕ) :
    uniformRecCoeff (E.map f) k m = f (uniformRecCoeff E k m) := by
  rcases E with ⟨d, c⟩
  rw [map_def, uniformRecCoeff_def, uniformRecCoeff_def, ← charpoly_companionMatrix_pow,
    ← charpoly_companionMatrix_pow]
  have hmat :
      (⟨d, f ∘ c⟩ : LinearRecurrence S).companionMatrix =
        (⟨d, c⟩ : LinearRecurrence R).companionMatrix.map f := by
    ext (i : Fin d) (j : Fin d)
    rw [Matrix.map_apply]
    by_cases hi : (i : ℕ) + 1 < d
    · rw [companionMatrix_apply_of_lt (⟨d, f ∘ c⟩ : LinearRecurrence S) hi,
        companionMatrix_apply_of_lt (⟨d, c⟩ : LinearRecurrence R) hi,
        apply_ite f, map_one, map_zero]
    · rw [companionMatrix_apply_of_not_lt (⟨d, f ∘ c⟩ : LinearRecurrence S) hi,
        companionMatrix_apply_of_not_lt (⟨d, c⟩ : LinearRecurrence R) hi]
      rfl
  have hpow :
      (⟨d, f ∘ c⟩ : LinearRecurrence S).companionMatrix ^ m =
        ((⟨d, c⟩ : LinearRecurrence R).companionMatrix ^ m).map f := by
    rw [hmat]
    simpa only [RingHom.mapMatrix_apply] using
      ((RingHom.mapMatrix f).map_pow (⟨d, c⟩ : LinearRecurrence R).companionMatrix m).symm
  have hcp :
      ((⟨d, f ∘ c⟩ : LinearRecurrence S).companionMatrix ^ m).charpoly =
        (((⟨d, c⟩ : LinearRecurrence R).companionMatrix ^ m).charpoly).map f := by
    rw [hpow, Matrix.charpoly_map]
  change -((⟨d, f ∘ c⟩ : LinearRecurrence S).companionMatrix ^ m).charpoly.coeff (d - k) =
    f (-((⟨d, c⟩ : LinearRecurrence R).companionMatrix ^ m).charpoly.coeff (d - k))
  rw [hcp, coeff_map, map_neg]

/-- For `1 ≤ k ≤ E.order`, `uniformRecCoeff E k m` coincides with the `(E.order - k)`-th
coefficient of the `m`-fold decimated recurrence `E.decimate m`. -/
@[grind =]
theorem uniformRecCoeff_eq_decimate_coeffs (E : LinearRecurrence R) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ E.order) (m : ℕ) :
    uniformRecCoeff E k m =
      (E.decimate m).coeffs
        ⟨E.order - k, (E.decimate_order m).symm ▸
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hk₂)) hk₁⟩ := by
  rw [decimate_coeffs, uniformRecCoeff_def]

/-- When `0 < E.order`, the first uniform recurrence coefficient `uniformRecCoeff E 1 m` equals the
trace of `E.companionMatrix ^ m`. -/
theorem uniformRecCoeff_one_eq_trace_companionMatrix_pow {E : LinearRecurrence R}
    (hd : 0 < E.order) (m : ℕ) :
    uniformRecCoeff E 1 m = (E.companionMatrix ^ m).trace := by
  have : Nonempty (Fin E.order) := ⟨⟨0, hd⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, charpoly_companionMatrix_pow,
    uniformRecCoeff_def]

/-- Over any commutative ring `R`, the `E.order`-th uniform recurrence coefficient is given by
`uniformRecCoeff E E.order m = (-1) ^ (E.order + 1) * ((-1) ^ E.order * E.charPoly.coeff 0) ^ m`. -/
theorem uniformRecCoeff_order_eq_neg_one_pow_mul_det (E : LinearRecurrence R) (m : ℕ) :
    uniformRecCoeff E E.order m =
      (-1) ^ (E.order + 1) * ((-1) ^ E.order * E.charPoly.coeff 0) ^ m := by
  have hdet₁ : (E.companionMatrix ^ m).det = ((-1) ^ E.order * E.charPoly.coeff 0) ^ m := by
    rw [Matrix.det_pow, det_companionMatrix]
  have hdet₂ : (E.companionMatrix ^ m).det =
      (-1) ^ E.order * (E.tupleSucc ^ m).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_companionMatrix_pow]
  have hsign (x : R) : (-1) ^ (E.order + 1) * ((-1) ^ E.order * x) = -x := by
    calc
      (-1 : R) ^ (E.order + 1) * ((-1) ^ E.order * x)
        = -(((-1 : R) * (-1)) ^ E.order * x) := by rw [pow_succ, mul_pow]; ring
      _ = -x := by norm_num
  rw [uniformRecCoeff_def, Nat.sub_self, ← hsign, ← hdet₂, hdet₁]

/-- Over any commutative ring `R`, if `0 < E.order`, then the first uniform recurrence coefficient
sequence `uniformRecCoeff E 1` solves `E` itself (proved via Cayley--Hamilton on
`E.companionMatrix` and linearity of `Matrix.trace`). -/
theorem isSolution_uniformRecCoeff_one {E : LinearRecurrence R} (hd : 0 < E.order) :
    E.IsSolution (uniformRecCoeff E 1) := by
  intro m
  simp only [uniformRecCoeff_one_eq_trace_companionMatrix_pow hd]
  set M := E.companionMatrix
  have hch : aeval M E.charPoly = 0 := by
    rw [← charpoly_companionMatrix E]
    exact Matrix.aeval_self_charpoly M
  rw [charPoly, map_sub, map_sum] at hch
  simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    one_smul] at hch
  have hpow : M ^ E.order = ∑ i : Fin E.order, E.coeffs i • M ^ (i : ℕ) :=
    sub_eq_zero.mp hch
  have hmul : M ^ (m + E.order) = ∑ i : Fin E.order, E.coeffs i • M ^ (m + i) := by
    rw [pow_add, hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, ← pow_add]
  have htr := congrArg Matrix.trace hmul
  rw [Matrix.trace_sum] at htr
  simpa only [Matrix.trace_smul, smul_eq_mul] using htr

/-- **Shifted uniform recurrence identity over a commutative ring.** Every solution `u` of a linear
recurrence `E` over `R` satisfies
`u ((n + E.order) * m) =`
`∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n + E.order - k) * m)` for all `m, n`. -/
theorem uniform_recurrence_of_isSolution_add {E : LinearRecurrence R} {u : ℕ → R}
    (hu : E.IsSolution u) (m n : ℕ) :
    u ((n + E.order) * m) =
      ∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n + E.order - k) * m) := by
  have hdec := (hu.decimate m 0) n
  simp only [decimate_order, add_zero] at hdec
  rw [mul_comm (n + E.order) m, hdec]
  symm
  refine Finset.sum_bij
    (fun k hk ↦ ⟨E.order - k, (E.decimate_order m).symm ▸
      Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one
        ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2))
        (Finset.mem_Icc.mp hk).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    have h₁ := (Finset.mem_Icc.mp hk₁).2
    have h₂ := (Finset.mem_Icc.mp hk₂).2
    have hval : E.order - k₁ = E.order - k₂ := congrArg Fin.val heq
    omega
  · intro j _
    have hj : (j : ℕ) < E.order := E.decimate_order m ▸ j.isLt
    refine ⟨E.order - (j : ℕ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    dsimp only
    omega
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    rw [uniformRecCoeff_eq_decimate_coeffs E hk₁ hk₂ m]
    congr 2
    have hsub : n + E.order - k = n + (E.order - k) := by omega
    rw [hsub, mul_comm]

/-- **Uniform recurrence identity over a commutative ring.** Every solution `u` of `E` satisfies
`u (n * m) = ∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n - k) * m)` for all `m : ℕ`
and `n ≥ E.order`. -/
theorem uniformRec_eq_sum_of_isSolution {E : LinearRecurrence R} {u : ℕ → R}
    (hu : E.IsSolution u) (m : ℕ) {n : ℕ} (hn : E.order ≤ n) :
    u (n * m) =
      ∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n - k) * m) := by
  have h := uniform_recurrence_of_isSolution_add hu m (n - E.order)
  rwa [Nat.sub_add_cancel hn] at h

/-- **General second-order uniform annihilator.** Over any commutative ring `R`, if `a : ℕ → R` is
annihilated by `(X - C r₁) * (X - C r₂)`, then for every `m : ℕ`, the decimated sequence
`n ↦ a (m * n)` is annihilated by
`(X - C (r₁ ^ m)) * (X - C (r₂ ^ m)) = X ^ 2 - C (r₁ ^ m + r₂ ^ m) * X + C ((r₁ * r₂) ^ m)`. -/
theorem uniform_recurrence_general_second_order {r₁ r₂ : R} {a : ℕ → R}
    (ha : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∈
      annihilatorIdeal a) (m : ℕ) :
    (Polynomial.X - Polynomial.C (r₁ ^ m)) * (Polynomial.X - Polynomial.C (r₂ ^ m)) =
        Polynomial.X ^ 2 - Polynomial.C (r₁ ^ m + r₂ ^ m) * Polynomial.X +
          Polynomial.C ((r₁ * r₂) ^ m) ∧
      (Polynomial.X - Polynomial.C (r₁ ^ m)) * (Polynomial.X - Polynomial.C (r₂ ^ m)) ∈
        annihilatorIdeal (fun n ↦ a (m * n)) := by
  have hpoly :
      (Polynomial.X - Polynomial.C (r₁ ^ m)) * (Polynomial.X - Polynomial.C (r₂ ^ m)) =
        Polynomial.X ^ 2 - Polynomial.C (r₁ ^ m + r₂ ^ m) * Polynomial.X +
          Polynomial.C ((r₁ * r₂) ^ m) := by
    rw [map_add, mul_pow, map_mul]
    ring
  refine ⟨hpoly, ?_⟩
  have hd₁ : Polynomial.X - Polynomial.C r₁ ∣ Polynomial.X ^ m - Polynomial.C (r₁ ^ m) := by
    rw [C_pow]
    exact sub_dvd_pow_sub_pow Polynomial.X (Polynomial.C r₁) m
  have hd₂ : Polynomial.X - Polynomial.C r₂ ∣ Polynomial.X ^ m - Polynomial.C (r₂ ^ m) := by
    rw [C_pow]
    exact sub_dvd_pow_sub_pow Polynomial.X (Polynomial.C r₂) m
  obtain ⟨q, hq⟩ := mul_dvd_mul hd₁ hd₂
  have hmem :
      (Polynomial.X ^ m - Polynomial.C (r₁ ^ m)) *
        (Polynomial.X ^ m - Polynomial.C (r₂ ^ m)) ∈ annihilatorIdeal a := by
    rw [hq, mul_comm]
    exact Ideal.mul_mem_left _ q ha
  have hexp :
      (Polynomial.X ^ m - Polynomial.C (r₁ ^ m)) *
          (Polynomial.X ^ m - Polynomial.C (r₂ ^ m)) =
        Polynomial.monomial (2 * m) 1 -
          Polynomial.monomial m (r₁ ^ m + r₂ ^ m) +
          Polynomial.monomial 0 ((r₁ * r₂) ^ m) := by
    simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero, mul_one, map_add,
      mul_pow, map_mul]
    ring
  have hpoly_mon :
      Polynomial.X ^ 2 - Polynomial.C (r₁ ^ m + r₂ ^ m) * Polynomial.X +
          Polynomial.C ((r₁ * r₂) ^ m) =
        Polynomial.monomial 2 1 -
          Polynomial.monomial 1 (r₁ ^ m + r₂ ^ m) +
          Polynomial.monomial 0 ((r₁ * r₂) ^ m) := by
    simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one, pow_zero, mul_one]
  rw [hexp, mem_annihilatorIdeal_iff] at hmem
  rw [hpoly, hpoly_mon, mem_annihilatorIdeal_iff]
  ext n
  have hn := congrFun hmem (m * n)
  simp only [map_add, map_sub, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, one_smul, pow_zero, one_apply_eq_self, pow_one, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.funLeft_apply, funLeft_succ_pow_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hn ⊢
  have h₁ : m * (n + 2) = m * n + 2 * m := by ring
  have h₂ : m * n.succ = m * n + m := by
    change m * (n + 1) = m * n + m
    ring
  rw [h₁, h₂]
  exact hn

/-- Recurrence-solution form of `uniform_recurrence_general_second_order`: if `a : ℕ → R` solves
`ofMonic ((X - C r₁) * (X - C r₂))`, then `n ↦ a (m * n)` solves
`ofMonic ((X - C (r₁ ^ m)) * (X - C (r₂ ^ m)))` and satisfies
`a (m * (n + 2)) = (r₁ ^ m + r₂ ^ m) * a (m * (n + 1)) - (r₁ * r₂) ^ m * a (m * n)`. -/
theorem isSolution_ofMonic_general_second_order {r₁ r₂ : R} {a : ℕ → R}
    (ha : (ofMonic ((Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂))).IsSolution a) (m : ℕ) :
    (ofMonic ((Polynomial.X - Polynomial.C (r₁ ^ m)) *
        (Polynomial.X - Polynomial.C (r₂ ^ m)))).IsSolution (fun n ↦ a (m * n)) ∧
      ∀ n : ℕ,
        a (m * (n + 2)) =
          (r₁ ^ m + r₂ ^ m) * a (m * (n + 1)) - (r₁ * r₂) ^ m * a (m * n) := by
  have hmon₁ : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)).Monic :=
    (monic_X_sub_C r₁).mul (monic_X_sub_C r₂)
  have hmon₂ :
      ((Polynomial.X - Polynomial.C (r₁ ^ m)) * (Polynomial.X - Polynomial.C (r₂ ^ m))).Monic :=
    (monic_X_sub_C (r₁ ^ m)).mul (monic_X_sub_C (r₂ ^ m))
  have hmem₁ :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∈
        annihilatorIdeal a := by
    rwa [mem_annihilatorIdeal_iff, ← isSolution_ofMonic_iff hmon₁]
  obtain ⟨hpoly, hmem₂⟩ := uniform_recurrence_general_second_order hmem₁ m
  have hsol₂ :
      (ofMonic ((Polynomial.X - Polynomial.C (r₁ ^ m)) *
        (Polynomial.X - Polynomial.C (r₂ ^ m)))).IsSolution (fun n ↦ a (m * n)) := by
    rwa [isSolution_ofMonic_iff hmon₂, ← mem_annihilatorIdeal_iff]
  refine ⟨hsol₂, fun n ↦ ?_⟩
  have hpoly_mon :
      Polynomial.X ^ 2 - Polynomial.C (r₁ ^ m + r₂ ^ m) * Polynomial.X +
          Polynomial.C ((r₁ * r₂) ^ m) =
        Polynomial.monomial 2 1 -
          Polynomial.monomial 1 (r₁ ^ m + r₂ ^ m) +
          Polynomial.monomial 0 ((r₁ * r₂) ^ m) := by
    simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one, pow_zero, mul_one]
  rw [hpoly, hpoly_mon, mem_annihilatorIdeal_iff] at hmem₂
  have hn := congrFun hmem₂ n
  simp only [map_add, map_sub, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, one_smul, pow_zero, one_apply_eq_self, pow_one, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.funLeft_apply, funLeft_succ_pow_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hn
  rw [show n.succ = n + 1 from rfl] at hn
  exact sub_eq_zero.mp (by rw [← hn]; ring)

end CommRing

/-! ### Repaired Proposition 1 over a field -/

section Field

variable {K : Type*} [Field K]

private lemma exists_charPoly_map_eq_prod (E : LinearRecurrence K) :
    ∃ θ : Fin E.order → AlgebraicClosure K,
      E.charPoly.map (algebraMap K (AlgebraicClosure K)) =
        ∏ j : Fin E.order, (Polynomial.X - Polynomial.C (θ j)) := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  set P : L[X] := E.charPoly.map ι
  have hP_monic : P.Monic := E.charPoly_monic.map ι
  have hP_deg : P.natDegree = E.order := by
    rw [E.charPoly_monic.natDegree_map, natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = E.order := by
    rw [← hsplit.natDegree_eq_card_roots, hP_deg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
  have hl' : (l : Multiset L) = P.roots := hl
  have hlen : l.length = E.order := by
    simpa only [← hl', Multiset.coe_card] using hcard
  refine ⟨fun j ↦ l[j.1]'(by omega), ?_⟩
  have hprod_P : P = (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hp := hsplit.eq_prod_roots_of_monic hP_monic
    rw [← hl', Multiset.map_coe, Multiset.prod_coe] at hp
    exact hp
  have hlist_eq :
      List.ofFn (fun j : Fin E.order ↦ Polynomial.X - Polynomial.C (l[j.1]'(by omega))) =
        l.map (fun r ↦ Polynomial.X - Polynomial.C r) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hprod_P, ← hlist_eq, Fin.prod_ofFn]

private lemma exists_algClosure_uniformRecCoeff_eq_sum_pow (E : LinearRecurrence K) {k : ℕ}
    (hk : k ≤ E.order) :
    ∃ a w : {t : Finset (Fin E.order) //
        t ∈ (Finset.univ : Finset (Fin E.order)).powersetCard k} → AlgebraicClosure K,
      ∀ m : ℕ,
        algebraMap K (AlgebraicClosure K) (uniformRecCoeff E k m) =
          ∑ t, a t * w t ^ m := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  obtain ⟨θ, hchar⟩ := exists_charPoly_map_eq_prod E
  let S : Finset (Finset (Fin E.order)) := (Finset.univ : Finset (Fin E.order)).powersetCard k
  refine ⟨fun _ ↦ -((-1 : L) ^ k), fun t ↦ ∏ j ∈ t.1, θ j, fun m ↦ ?_⟩
  have hdec := map_charPoly_decimate_eq_prod m θ hchar
  have hcoeff := congrArg (fun Q : L[X] ↦ Q.coeff (E.order - k)) hdec
  rw [coeff_map, charPoly_decimate] at hcoeff
  have hsub :
      (∏ j : Fin E.order, (Polynomial.X - Polynomial.C (θ j ^ m))).coeff (E.order - k) =
        ∑ t ∈ S, (-1 : L) ^ k * (∏ j ∈ t, θ j) ^ m := by
    have hrew :
        (∏ j : Fin E.order, (Polynomial.X - Polynomial.C (θ j ^ m))) =
          ∏ j ∈ (Finset.univ : Finset (Fin E.order)),
            (Polynomial.X + Polynomial.C (-(θ j ^ m))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sub_eq_add_neg, map_neg]
    have hle : E.order - k ≤ #(Finset.univ : Finset (Fin E.order)) := by
      rw [Finset.card_fin]
      omega
    have hcard_sub : #(Finset.univ : Finset (Fin E.order)) - (E.order - k) = k := by
      rw [Finset.card_fin]
      omega
    rw [hrew, Finset.prod_X_add_C_coeff _ _ hle, hcard_sub]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htk : #t = k := (Finset.mem_powersetCard.mp ht).2
    rw [Finset.prod_neg, htk, Finset.prod_pow]
  rw [uniformRecCoeff_def, map_neg, hcoeff, hsub, ← Finset.sum_neg_distrib,
    ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Over a field `K`, for every `k ≤ E.order`, the `k`-th uniform recurrence coefficient sequence
`uniformRecCoeff E k` is C-finite over `K`. -/
theorem isCFinite_uniformRecCoeff (E : LinearRecurrence K) {k : ℕ} (hk : k ≤ E.order) :
    IsCFinite (uniformRecCoeff E k) := by
  obtain ⟨a, w, haw⟩ := exists_algClosure_uniformRecCoeff_eq_sum_pow E hk
  exact isCFinite_of_algClosure_eq_sum_pow a w haw

/-- Over a field `K`, for every `k ≤ E.order`, the minimal linear recurrence of
`uniformRecCoeff E k` has order at most `E.order.choose k`. -/
theorem minRecurrence_order_uniformRecCoeff_le (E : LinearRecurrence K) {k : ℕ}
    (hk : k ≤ E.order) :
    (minRecurrence (uniformRecCoeff E k)).order ≤ Nat.choose E.order k := by
  obtain ⟨a, w, haw⟩ := exists_algClosure_uniformRecCoeff_eq_sum_pow E hk
  refine (minRecurrence_order_le_of_algClosure_eq_sum_pow a w haw).trans_eq ?_
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- **Uniform recurrence theorem (arbitrary positive-order linear recurrence form).** Over a field
`K`, let `E : LinearRecurrence K` satisfy `0 < E.order`, and let `u : ℕ → K` solve `E`. Then the
explicit coefficient family `uniformRecCoeff E` satisfies:
1. `u (n * m) = ∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n - k) * m)` for all
   `m : ℕ` and `n ≥ E.order`;
2. for every `k ∈ Finset.Icc 1 E.order`, `uniformRecCoeff E k` is C-finite of minimal order at most
   `Nat.choose E.order k`;
3. `uniformRecCoeff E 1` solves `E`;
4. `uniformRecCoeff E E.order m = (-1) ^ (E.order + 1) * ((-1) ^ E.order * E.charPoly.coeff 0) ^ m`
   for all `m : ℕ`. -/
theorem uniform_recurrence_of_isSolution {E : LinearRecurrence K} (hd : 0 < E.order)
    {u : ℕ → K} (hu : E.IsSolution u) :
    (∀ m n : ℕ, E.order ≤ n →
        u (n * m) = ∑ k ∈ Finset.Icc 1 E.order, uniformRecCoeff E k m * u ((n - k) * m)) ∧
      (∀ k ∈ Finset.Icc 1 E.order,
        IsCFinite (uniformRecCoeff E k) ∧
          (minRecurrence (uniformRecCoeff E k)).order ≤ Nat.choose E.order k) ∧
      E.IsSolution (uniformRecCoeff E 1) ∧
      (∀ m : ℕ,
        uniformRecCoeff E E.order m =
          (-1) ^ (E.order + 1) * ((-1) ^ E.order * E.charPoly.coeff 0) ^ m) := by
  refine ⟨fun m n hn ↦ uniformRec_eq_sum_of_isSolution hu m hn, ?_,
    isSolution_uniformRecCoeff_one hd, uniformRecCoeff_order_eq_neg_one_pow_mul_det E⟩
  intro k hk
  have hk₂ : k ≤ E.order := (Finset.mem_Icc.mp hk).2
  exact ⟨isCFinite_uniformRecCoeff E hk₂, minRecurrence_order_uniformRecCoeff_le E hk₂⟩

/-- Over a field `K`, the minimal characteristic polynomial of the zero sequence is `1`. -/
@[simp]
theorem minCharPoly_zero : minCharPoly (0 : ℕ → K) = 1 := by
  have hcf : IsCFinite (0 : ℕ → K) := (isCFinite_iff _).mpr ⟨⟨0, Fin.elim0⟩, fun n ↦ by simp⟩
  have hmon : (minCharPoly (0 : ℕ → K)).Monic := monic_minCharPoly hcf
  have hdvd : minCharPoly (0 : ℕ → K) ∣ 1 := by
    rw [minCharPoly_dvd_iff_mem_annihilatorIdeal, annihilatorIdeal_zero]
    exact Submodule.mem_top
  have hdeg : (minCharPoly (0 : ℕ → K)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_le_of_dvd hdvd one_ne_zero).trans_eq
      natDegree_one)
  exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg

/-- Over a field `K`, the minimal linear recurrence of the zero sequence has order `0`. -/
theorem minRecurrence_order_zero : (minRecurrence (0 : ℕ → K)).order = 0 := by
  rw [minRecurrence_order, minCharPoly_zero, natDegree_one]

/-- Over a field `K`, a C-finite sequence `a : ℕ → K` has positive minimal recurrence order if and
only if `a ≠ 0`. -/
theorem minRecurrence_order_pos_iff_ne_zero {a : ℕ → K} (ha : IsCFinite a) :
    0 < (minRecurrence a).order ↔ a ≠ 0 := by
  constructor
  · rintro hpos rfl
    rw [minRecurrence_order_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hne
    by_contra hnp
    have hord0 : (minRecurrence a).order = 0 := Nat.eq_zero_of_not_pos hnp
    have hsol := isSolution_minRecurrence ha
    apply hne
    ext n
    have hn := hsol n
    conv_lhs at hn => rw [hord0, add_zero]
    rw [hn]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact False.elim (Nat.not_lt_zero i.1 (hord0 ▸ i.2))

/-- Explicit specialization of `uniform_recurrence_of_isSolution` to `E = minRecurrence a` for a
C-finite sequence `a : ℕ → K` of positive minimal order. -/
theorem uniform_recurrence_minRecurrence {a : ℕ → K} (ha : IsCFinite a)
    (hd : 0 < (minRecurrence a).order) :
    (∀ m n : ℕ, (minRecurrence a).order ≤ n →
        a (n * m) =
          ∑ k ∈ Finset.Icc 1 (minRecurrence a).order,
            uniformRecCoeff (minRecurrence a) k m * a ((n - k) * m)) ∧
      (∀ k ∈ Finset.Icc 1 (minRecurrence a).order,
        IsCFinite (uniformRecCoeff (minRecurrence a) k) ∧
          (minRecurrence (uniformRecCoeff (minRecurrence a) k)).order ≤
            Nat.choose (minRecurrence a).order k) ∧
      (minRecurrence a).IsSolution (uniformRecCoeff (minRecurrence a) 1) ∧
      (∀ m : ℕ,
        uniformRecCoeff (minRecurrence a) (minRecurrence a).order m =
          (-1) ^ ((minRecurrence a).order + 1) *
            ((-1) ^ (minRecurrence a).order * (minCharPoly a).coeff 0) ^ m) := by
  obtain ⟨hrec, hcf, hc1, hcd⟩ :=
    uniform_recurrence_of_isSolution hd (isSolution_minRecurrence ha)
  rw [charPoly_minRecurrence ha] at hcd
  exact ⟨hrec, hcf, hc1, hcd⟩

/-- **Uniform recurrence theorem for C-finite sequences.** If `a : ℕ → K` is a C-finite sequence
over a field `K` of positive minimal order `d = (minRecurrence a).order`, then there exist
coefficient sequences `c : ℕ → ℕ → K` such that:
1. `a (n * m) = ∑ k ∈ Finset.Icc 1 d, c k m * a ((n - k) * m)` for all `m : ℕ` and `n ≥ d`;
2. for each `k ∈ Finset.Icc 1 d`, `c k` is C-finite of minimal order at most `d.choose k`;
3. `c 1` satisfies `minRecurrence a`;
4. `c d m = (-1) ^ (d + 1) * ω ^ m` for all `m : ℕ`, where
   `ω = (-1) ^ d * (minCharPoly a).coeff 0`. -/
theorem uniform_recurrence {a : ℕ → K} (ha : IsCFinite a)
    (hd : 0 < (minRecurrence a).order) :
    ∃ c : ℕ → ℕ → K,
      (∀ m n : ℕ, (minRecurrence a).order ≤ n →
          a (n * m) =
            ∑ k ∈ Finset.Icc 1 (minRecurrence a).order, c k m * a ((n - k) * m)) ∧
        (∀ k ∈ Finset.Icc 1 (minRecurrence a).order,
          IsCFinite (c k) ∧
            (minRecurrence (c k)).order ≤ Nat.choose (minRecurrence a).order k) ∧
        (minRecurrence a).IsSolution (c 1) ∧
        (∀ m : ℕ,
          c (minRecurrence a).order m =
            (-1) ^ ((minRecurrence a).order + 1) *
              ((-1) ^ (minRecurrence a).order * (minCharPoly a).coeff 0) ^ m) :=
  ⟨uniformRecCoeff (minRecurrence a), uniform_recurrence_minRecurrence ha hd⟩

/-- Nonzero-sequence formulation of `uniform_recurrence`: every nonzero C-finite sequence
`a : ℕ → K` over a field `K` admits a uniform recurrence of order `d = (minRecurrence a).order`
with trailing coefficient `(-1) ^ (d + 1) * ((-1) ^ d * (minCharPoly a).coeff 0) ^ m`. -/
theorem uniform_recurrence_of_ne_zero {a : ℕ → K} (ha : IsCFinite a) (ha_ne : a ≠ 0) :
    ∃ c : ℕ → ℕ → K,
      (∀ m n : ℕ, (minRecurrence a).order ≤ n →
          a (n * m) =
            ∑ k ∈ Finset.Icc 1 (minRecurrence a).order, c k m * a ((n - k) * m)) ∧
        (∀ k ∈ Finset.Icc 1 (minRecurrence a).order,
          IsCFinite (c k) ∧
            (minRecurrence (c k)).order ≤ Nat.choose (minRecurrence a).order k) ∧
        (minRecurrence a).IsSolution (c 1) ∧
        (∀ m : ℕ,
          c (minRecurrence a).order m =
            (-1) ^ ((minRecurrence a).order + 1) *
              ((-1) ^ (minRecurrence a).order * (minCharPoly a).coeff 0) ^ m) :=
  uniform_recurrence ha ((minRecurrence_order_pos_iff_ne_zero ha).mpr ha_ne)

end Field

/-! ### Fibonacci minimal polynomial and Erratum 1 counterexamples -/

section FibonacciCounterexample

/-- Over any field `K`, the minimal characteristic polynomial of the Fibonacci sequence
`n ↦ (Nat.fib n : K)` is `X ^ 2 - X - 1`. -/
theorem minCharPoly_fib (K : Type*) [Field K] :
    minCharPoly (fun n : ℕ ↦ (Nat.fib n : K)) = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  set F : ℕ → K := fun n ↦ (Nat.fib n : K)
  set P : K[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
  have hndeg_lt :
      (Polynomial.X + 1 : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
    calc
      (Polynomial.X + 1 : K[X]).natDegree ≤
          max Polynomial.X.natDegree (1 : K[X]).natDegree := natDegree_add_le _ _
      _ < 2 := by simp
      _ = (Polynomial.X ^ 2 : K[X]).natDegree := (natDegree_X_pow 2).symm
  have hP_monic : P.Monic := hP_eq ▸ (monic_X_pow 2).sub_of_left (degree_lt_degree hndeg_lt)
  have hP_deg : P.natDegree = 2 := by
    rw [hP_eq, natDegree_sub_eq_left_of_natDegree_lt hndeg_lt, natDegree_X_pow]
  have hP_mem : P ∈ annihilatorIdeal F := by
    rw [mem_annihilatorIdeal_iff]
    ext n
    simp only [P, F, map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply,
      one_apply_eq_self, funLeft_succ_pow_apply, LinearMap.funLeft_apply,
      Pi.sub_apply, Pi.zero_apply]
    have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [show Nat.succ n = n + 1 from rfl, hfib]
    push_cast
    ring
  have hsol : (ofMonic P).IsSolution F := by
    rwa [isSolution_ofMonic_iff hP_monic, ← mem_annihilatorIdeal_iff]
  have hcf : IsCFinite F := hsol.isCFinite
  have hmon : (minCharPoly F).Monic := monic_minCharPoly hcf
  obtain ⟨Q, hQ⟩ := minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hP_mem
  have hQ_monic : Q.Monic := hmon.of_mul_monic_left (hQ ▸ hP_monic)
  have hdeg_sum : (minCharPoly F).natDegree + Q.natDegree = 2 := by
    have h := congrArg Polynomial.natDegree hQ
    rw [hP_deg, Polynomial.natDegree_mul hmon.ne_zero hQ_monic.ne_zero] at h
    exact h.symm
  have hdeg_gt_one : 1 < (minCharPoly F).natDegree := by
    by_contra hle
    push Not at hle
    have hmin_mem : minCharPoly F ∈ annihilatorIdeal F :=
      minCharPoly_dvd_iff_mem_annihilatorIdeal.mp dvd_rfl
    rw [mem_annihilatorIdeal_iff] at hmin_mem
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hone : minCharPoly F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
      rw [hone, map_one, one_apply_eq_self] at hmin_mem
      have hf1 : F 1 = 0 := congrFun hmin_mem 1
      norm_num [F] at hf1
    · have hexp : minCharPoly F = Polynomial.X + Polynomial.C ((minCharPoly F).coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · rw [zero_add, ← h1, hmon.coeff_natDegree]
          simp [h1]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [coeff_X]
      rw [hexp] at hmin_mem
      have hf0 := congrFun hmin_mem 0
      simp only [F, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, LinearMap.funLeft_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hf0
      norm_num at hf0
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  rw [hQ, hQ_one, mul_one]

/-- Over any field `K`, the minimal linear recurrence of the Fibonacci sequence
`n ↦ (Nat.fib n : K)` has order `2`. -/
theorem minRecurrence_fib_order (K : Type*) [Field K] :
    (minRecurrence (fun n : ℕ ↦ (Nat.fib n : K))).order = 2 := by
  rw [minRecurrence_order, minCharPoly_fib]
  have hndeg_lt :
      (Polynomial.X + 1 : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
    calc
      (Polynomial.X + 1 : K[X]).natDegree ≤
          max Polynomial.X.natDegree (1 : K[X]).natDegree := natDegree_add_le _ _
      _ < 2 := by simp
      _ = (Polynomial.X ^ 2 : K[X]).natDegree := (natDegree_X_pow 2).symm
  rw [show (Polynomial.X ^ 2 - Polynomial.X - 1 : K[X]) =
      Polynomial.X ^ 2 - (Polynomial.X + 1) by ring,
    natDegree_sub_eq_left_of_natDegree_lt hndeg_lt, natDegree_X_pow]

/-- Over any characteristic-zero field `K`, the Fibonacci sequence `F n = (Nat.fib n : K)` is
C-finite of minimal order `d = 2` with `minCharPoly F = X ^ 2 - X - 1` and
`ω = (-1) ^ 2 * (minCharPoly F).coeff 0 = -1`, and no coefficient sequences `c₁, c₂ : ℕ → K`
satisfy both the second-order uniform recurrence for `F` and `c₂ k = ω ^ k`. -/
theorem prop1_unrepaired_false_on_fib_charZero (K : Type*) [Field K] [CharZero K] :
    IsCFinite (fun n : ℕ ↦ (Nat.fib n : K)) ∧
      (minRecurrence (fun n : ℕ ↦ (Nat.fib n : K))).order = 2 ∧
      minCharPoly (fun n : ℕ ↦ (Nat.fib n : K)) = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      (-1 : K) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))).coeff 0 = -1 ∧
      ¬ ∃ c₁ c₂ : ℕ → K,
        (∀ m n : ℕ, 2 ≤ n →
          (Nat.fib (n * m) : K) =
            c₁ m * (Nat.fib ((n - 1) * m) : K) + c₂ m * (Nat.fib ((n - 2) * m) : K)) ∧
        (∀ k : ℕ,
          c₂ k = ((-1 : K) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))).coeff 0) ^ k) := by
  have hmin := minCharPoly_fib K
  have hord := minRecurrence_fib_order K
  have hcf : IsCFinite (fun n : ℕ ↦ (Nat.fib n : K)) := by
    refine (minCharPoly_ne_zero_iff _).mp ?_
    intro hz
    have hd : (minRecurrence (fun n : ℕ ↦ (Nat.fib n : K))).order = 0 := by
      rw [minRecurrence_order, hz, natDegree_zero]
    omega
  have hω : (-1 : K) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : K))).coeff 0 = -1 := by
    rw [hmin]
    simp
  refine ⟨hcf, hord, hmin, hω, ?_⟩
  rintro ⟨c₁, c₂, hrec, hc₂⟩
  have hc₂1 : c₂ 1 = -1 := by
    rw [hc₂ 1, hω, pow_one]
  have hn2 := hrec 1 2 (le_refl 2)
  have hn3 := hrec 1 3 (by omega)
  norm_num [hc₂1] at hn2 hn3
  have hc₁1 : c₁ 1 = 1 := hn2.symm
  rw [hc₁1] at hn3
  norm_num at hn3

/-- Counterexample over `ℚ` refuting the unnegated trailing-coefficient formula `c_2(k) = ω ^ k` on
the Fibonacci sequence `n ↦ (Nat.fib n : ℚ)`. -/
theorem prop1_unrepaired_false_on_fib :
    IsCFinite (fun n : ℕ ↦ (Nat.fib n : ℚ)) ∧
      (minRecurrence (fun n : ℕ ↦ (Nat.fib n : ℚ))).order = 2 ∧
      minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℚ)) = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      (-1 : ℚ) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℚ))).coeff 0 = -1 ∧
      ¬ ∃ c₁ c₂ : ℕ → ℚ,
        (∀ m n : ℕ, 2 ≤ n →
          (Nat.fib (n * m) : ℚ) =
            c₁ m * (Nat.fib ((n - 1) * m) : ℚ) + c₂ m * (Nat.fib ((n - 2) * m) : ℚ)) ∧
        (∀ k : ℕ,
          c₂ k = ((-1 : ℚ) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℚ))).coeff 0) ^ k) :=
  prop1_unrepaired_false_on_fib_charZero ℚ

/-- Counterexample over the algebraically closed field `ℂ` refuting the unnegated
trailing-coefficient formula `c_2(k) = ω ^ k` on the Fibonacci sequence `n ↦ (Nat.fib n : ℂ)`. -/
theorem prop1_unrepaired_false_on_fib_complex :
    IsCFinite (fun n : ℕ ↦ (Nat.fib n : ℂ)) ∧
      (minRecurrence (fun n : ℕ ↦ (Nat.fib n : ℂ))).order = 2 ∧
      minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℂ)) = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      (-1 : ℂ) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℂ))).coeff 0 = -1 ∧
      ¬ ∃ c₁ c₂ : ℕ → ℂ,
        (∀ m n : ℕ, 2 ≤ n →
          (Nat.fib (n * m) : ℂ) =
            c₁ m * (Nat.fib ((n - 1) * m) : ℂ) + c₂ m * (Nat.fib ((n - 2) * m) : ℂ)) ∧
        (∀ k : ℕ,
          c₂ k = ((-1 : ℂ) ^ 2 * (minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℂ))).coeff 0) ^ k) :=
  prop1_unrepaired_false_on_fib_charZero ℂ

end FibonacciCounterexample

end Papers.arxiv_2206_14852
