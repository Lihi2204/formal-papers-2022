module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Diophantine equations of the
   form $Y^n=f(X)$ over function fields", arXiv:2207.03080v1, https://arxiv.org/abs/2207.03080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Arithmetic-Progression Power Polynomials, Discriminants, and Factorizations

This module formalizes the polynomial algebra, discriminant reduction, and multiplicity analysis
from Section 5 of Anwesh Ray, *Diophantine equations of the form $Y^n=f(X)$ over function
fields* (`arXiv:2207.03080v1`), concerning $f(X) = \sum_{i=1}^d (X + ir)^m$.

## Main declarations

- `Papers.«arxiv-2207.03080».arithProgPoly`, `Papers.«arxiv-2207.03080».arithProgDisc`:
  the arithmetic-progression power polynomial $\sum_{i=1}^d (X + ir)^m$ and its integral
  discriminant $\Delta$.
- `Papers.«arxiv-2207.03080».coeff_arithProgPoly`,
  `Papers.«arxiv-2207.03080».coeff_arithProgPoly_top`,
  `Papers.«arxiv-2207.03080».coeff_arithProgPoly_sub_one`,
  `Papers.«arxiv-2207.03080».coeff_arithProgPoly_sub_two`: exact leading and subleading
  coefficient formulas.
- `Papers.«arxiv-2207.03080».sylvesterDeriv_row_sub_three_map_eq_zero`,
  `Papers.«arxiv-2207.03080».map_discr_eq_zero_of_coeff_top_eq_zero`,
  `Papers.«arxiv-2207.03080».arithProgPoly_separable_of_not_dvd_discr`: discriminant
  vanishing when the top two coefficients vanish under specialization, forcing $\ell \nmid d$ and
  separability modulo $\ell \ge 3$ whenever $\ell \nmid \Delta$.
- `Papers.«arxiv-2207.03080».arithProg_prime_pow_counterexample`,
  `Papers.«arxiv-2207.03080».arithProg_separable_root_count_ne_d`: explicit counterexample
  for $m = \ell^v$ ($\ell = 5, m = 5, d = 2, r = 1, q = 7$) and root-count example in the
  separable case ($d = 3, m = 2$).
- `Papers.«arxiv-2207.03080».arithProgPoly_not_eq_C_mul_sub_pow`,
  `Papers.«arxiv-2207.03080».arithProgPoly_factorization`: sharp non-$m$th-power theorem
  for $m$ not a power of $\ell \ge 5$ and the unified splitting-factorization criterion.

## Source correspondence

- Equation (5.1) (`main.tex:383`): `arithProgPoly`, `arithProgDisc`,
  `coeff_arithProgPoly_top`, `coeff_arithProgPoly_sub_one`, `coeff_arithProgPoly_sub_two`.
- Separability criterion: `sylvesterDeriv_row_sub_three_map_eq_zero`,
  `map_discr_of_natDegree_eq`, `arithProgPoly_separable_of_not_dvd_discr`.
- Multiplicity criterion and sharp hypothesis `¬ ∃ v : ℕ, m = ℓ ^ v`:
  `arithProg_prime_pow_counterexample`, `arithProgPoly_not_eq_C_mul_sub_pow`,
  `arithProgPoly_factorization`.

## Formalization notes

- For $m = \ell^v$ (with $\ell \ge 5$, $d \not\equiv 0, \pm 1 \pmod{\ell}$, $\ell \nmid r$, and
  $q > m$), the polynomial $f(X)$ can collapse to $d(X - c)^m$ with a single distinct root,
  admitting non-constant polynomial solutions (`arithProg_prime_pow_counterexample`). Adding the
  sharp hypothesis `¬ ∃ v : ℕ, m = ℓ ^ v` repairs the multiplicity step
  (`arithProgPoly_not_eq_C_mul_sub_pow`, `arithProgPoly_factorization`).
- In the proof of the separable case, the distinct-root count of $f(X)$ equals $m$ rather than
  $d$ when $f$ has degree $m$ (`arithProg_separable_root_count_ne_d`).
-/

public section

namespace Papers.arxiv_2207_03080

open Polynomial

section ArithmeticProgressionPoly

/-- The arithmetic-progression power polynomial `∑ i ∈ Finset.Icc 1 d, (X + C ((i : R) * r)) ^ m`.
-/
noncomputable def arithProgPoly (R : Type*) [CommRing R] (d m : ℕ) (r : R) : R[X] :=
  ∑ i ∈ Finset.Icc 1 d, (X + C ((i : R) * r)) ^ m

/-- Definitional formula for `arithProgPoly`. -/
theorem arithProgPoly_def (R : Type*) [CommRing R] (d m : ℕ) (r : R) :
    arithProgPoly R d m r = ∑ i ∈ Finset.Icc 1 d, (X + C ((i : R) * r)) ^ m := by
  rfl

/-- Evaluation of `arithProgPoly R d m r` at a point `x : R`. -/
@[simp]
theorem arithProgPoly_eval {R : Type*} [CommRing R] (d m : ℕ) (r x : R) :
    (arithProgPoly R d m r).eval x = ∑ i ∈ Finset.Icc 1 d, (x + (i : R) * r) ^ m := by
  rw [arithProgPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_add, eval_X, eval_C]

/-- Algebra evaluation of `arithProgPoly R d m r` at `x : A`. -/
@[simp]
theorem arithProgPoly_aeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d m : ℕ) (r : R) (x : A) :
    Polynomial.aeval x (arithProgPoly R d m r) =
      ∑ i ∈ Finset.Icc 1 d, (x + (i : A) * algebraMap R A r) ^ m := by
  rw [arithProgPoly_def, map_sum]
  simp

/-- Base change of `arithProgPoly` along a ring homomorphism. -/
@[simp]
theorem map_arithProgPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d m : ℕ) (r : R) :
    (arithProgPoly R d m r).map φ = arithProgPoly S d m (φ r) := by
  simp [arithProgPoly_def, Polynomial.map_sum, map_mul]

/-- The integral discriminant of the arithmetic-progression power polynomial over `ℤ`. -/
noncomputable def arithProgDisc (d m : ℕ) (r : ℤ) : ℤ :=
  (arithProgPoly ℤ d m r).discr

/-- Definitional formula for `arithProgDisc`. -/
theorem arithProgDisc_def (d m : ℕ) (r : ℤ) :
    arithProgDisc d m r = (arithProgPoly ℤ d m r).discr := by
  rfl

/-- Exact formula for every coefficient of `arithProgPoly`. -/
theorem coeff_arithProgPoly (R : Type*) [CommRing R] (d m k : ℕ) (r : R) :
    (arithProgPoly R d m r).coeff k =
      (m.choose k : R) * r ^ (m - k) * ((∑ i ∈ Finset.Icc 1 d, i ^ (m - k) : ℕ) : R) := by
  rw [arithProgPoly_def, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply, coeff_X_add_C_pow, mul_pow, mul_assoc]
  have hsum :
      ∑ x ∈ Finset.Icc 1 d, (x : R) ^ (m - k) * (r ^ (m - k) * (m.choose k : R)) =
        (m.choose k : R) * (r ^ (m - k) * ∑ x ∈ Finset.Icc 1 d, (x : R) ^ (m - k)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsum]
  push_cast
  rfl

/-- All coefficients of `arithProgPoly R d m r` above degree `m` vanish. -/
theorem coeff_arithProgPoly_eq_zero_of_lt {R : Type*} [CommRing R] (d : ℕ) {m k : ℕ}
    (hmk : m < k) (r : R) :
    (arithProgPoly R d m r).coeff k = 0 := by
  rw [coeff_arithProgPoly, Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul, zero_mul]

/-- The degree-`m` coefficient of `arithProgPoly R d m r` is `(d : R)`. -/
theorem coeff_arithProgPoly_top (R : Type*) [CommRing R] (d m : ℕ) (r : R) :
    (arithProgPoly R d m r).coeff m = (d : R) := by
  rw [coeff_arithProgPoly]
  simp [Nat.card_Icc]

/-- Twice the sum of integers from `1` to `d` equals `d * (d + 1)`. -/
theorem two_mul_sum_Icc (d : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 d, i = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    linarith

/-- Sum of integers from `1` to `d`. -/
theorem sum_Icc_eq_mul_div_two (d : ℕ) : ∑ i ∈ Finset.Icc 1 d, i = d * (d + 1) / 2 := by
  have h := two_mul_sum_Icc d
  omega

/-- The coefficient of `X ^ (m - 1)` in `arithProgPoly R d m r` for `1 ≤ m`. -/
theorem coeff_arithProgPoly_sub_one {R : Type*} [CommRing R] (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (r : R) :
    (arithProgPoly R d m r).coeff (m - 1) = (m : R) * r * ((d * (d + 1) / 2 : ℕ) : R) := by
  rw [coeff_arithProgPoly, show m - (m - 1) = 1 by omega, pow_one, Nat.choose_symm hm,
    Nat.choose_one_right]
  simp [sum_Icc_eq_mul_div_two d]

/-- Six times the sum of squares from `1` to `d` equals `d * (d + 1) * (2 * d + 1)`. -/
theorem six_mul_sum_Icc_sq (d : ℕ) :
    6 * ∑ i ∈ Finset.Icc 1 d, i ^ 2 = d * (d + 1) * (2 * d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    ring

/-- The coefficient of `X ^ (m - 2)` in `arithProgPoly R d m r` for `2 ≤ m`. -/
theorem coeff_arithProgPoly_sub_two {R : Type*} [CommRing R] (d : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (r : R) :
    (arithProgPoly R d m r).coeff (m - 2) =
      ((m.choose 2 : ℕ) : R) * r ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : R) := by
  rw [coeff_arithProgPoly, show m - (m - 2) = 2 by omega, Nat.choose_symm hm]

/-- Whenever `(d : R) ≠ 0`, `arithProgPoly R d m r` has degree `m`. -/
theorem natDegree_arithProgPoly {R : Type*} [CommRing R] {d m : ℕ} (hd : (d : R) ≠ 0) (r : R) :
    (arithProgPoly R d m r).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_arithProgPoly_eq_zero_of_lt d hk r
  · rw [coeff_arithProgPoly_top]
    exact hd

/-- Whenever `(d : R) ≠ 0`, the leading coefficient of `arithProgPoly R d m r` is `(d : R)`. -/
theorem leadingCoeff_arithProgPoly {R : Type*} [CommRing R] {d m : ℕ} (hd : (d : R) ≠ 0)
    (r : R) :
    (arithProgPoly R d m r).leadingCoeff = (d : R) := by
  rw [leadingCoeff, natDegree_arithProgPoly hd r, coeff_arithProgPoly_top]

end ArithmeticProgressionPoly

section DiscriminantSeparability

/-- If `2 ≤ f.natDegree` and a ring homomorphism `φ : R →+* K` kills the top two coefficients
`f.coeff f.natDegree` and `f.coeff (f.natDegree - 1)`, then row `2 * f.natDegree - 3` of
`φ.mapMatrix f.sylvesterDeriv` is identically zero. -/
theorem sylvesterDeriv_row_sub_three_map_eq_zero {R K : Type*} [CommRing R] [CommRing K]
    (f : R[X]) (hf : 2 ≤ f.natDegree) (φ : R →+* K)
    (h0 : φ (f.coeff f.natDegree) = 0) (h1 : φ (f.coeff (f.natDegree - 1)) = 0)
    (j : Fin (f.natDegree - 1 + f.natDegree)) :
    φ.mapMatrix f.sylvesterDeriv ⟨2 * f.natDegree - 3, by omega⟩ j = 0 := by
  classical
  have hne0 : f.natDegree ≠ 0 := by omega
  have hne_row : (⟨2 * f.natDegree - 3, by omega⟩ : Fin (f.natDegree - 1 + f.natDegree)) ≠
      ⟨2 * f.natDegree - 2, by omega⟩ := by
    simp only [Fin.ext_iff, ne_eq]
    omega
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterDeriv, hne0, ↓reduceDIte,
    Matrix.updateRow_ne hne_row, sylvester, Matrix.of_apply]
  refine j.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_)
  · simp only [Fin.addCases_left, Set.mem_Icc]
    split_ifs with hi
    · have hsub : 2 * f.natDegree - 3 - j₁.1 = f.natDegree - 1 ∨
          2 * f.natDegree - 3 - j₁.1 = f.natDegree := by omega
      rcases hsub with h | h
      · rw [h]; exact h1
      · rw [h]; exact h0
    · simp
  · simp only [Fin.addCases_right, Set.mem_Icc]
    split_ifs with hi
    · have hsub : 2 * f.natDegree - 3 - j₁.1 = f.natDegree - 2 ∨
          2 * f.natDegree - 3 - j₁.1 = f.natDegree - 1 := by omega
      rcases hsub with h | h
      · rw [h, coeff_derivative, show f.natDegree - 2 + 1 = f.natDegree - 1 by omega,
          map_mul, h1, zero_mul]
      · rw [h, coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega,
          map_mul, h0, zero_mul]
    · simp

/-- If `2 ≤ f.natDegree` and `φ : R →+* K` kills the top two coefficients of `f`, then
`φ f.discr = 0`. -/
theorem map_discr_eq_zero_of_coeff_top_eq_zero {R K : Type*} [CommRing R] [CommRing K]
    (f : R[X]) (hf : 2 ≤ f.natDegree) (φ : R →+* K)
    (h0 : φ (f.coeff f.natDegree) = 0) (h1 : φ (f.coeff (f.natDegree - 1)) = 0) :
    φ f.discr = 0 := by
  rw [Polynomial.discr, map_mul, RingHom.map_det]
  have hdet : (φ.mapMatrix f.sylvesterDeriv).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨2 * f.natDegree - 3, by omega⟩
      (sylvesterDeriv_row_sub_three_map_eq_zero f hf φ h0 h1)
  rw [hdet, zero_mul]

/-- Base change of the discriminant along a degree-preserving ring homomorphism. -/
theorem map_discr_of_natDegree_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R[X]) (φ : R →+* S) (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).discr = φ f.discr :=
  Polynomial.discr_map_of_natDegree_eq φ hdeg

/-- Non-vanishing of `arithProgDisc d m r` in a field `K` of characteristic `ℓ ≥ 3` forces
`(d : K) ≠ 0`, degree `m`, and separability of `arithProgPoly K d m (r : K)`. -/
theorem arithProgPoly_separable_of_not_dvd_discr {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 3 ≤ ℓ) [CharP K ℓ] {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (r : ℤ)
    (hΔ : ((arithProgDisc d m r : ℤ) : K) ≠ 0) :
    (d : K) ≠ 0 ∧ (arithProgPoly K d m (r : K)).natDegree = m ∧
      (arithProgPoly K d m (r : K)).Separable := by
  let f : ℤ[X] := arithProgPoly ℤ d m r
  let φ : ℤ →+* K := Int.castRingHom K
  have hd_int : (d : ℤ) ≠ 0 := by omega
  have hf_deg : f.natDegree = m := natDegree_arithProgPoly hd_int r
  have hf_le : 2 ≤ f.natDegree := by omega
  have hφΔ : φ f.discr ≠ 0 := by
    simpa [φ, f, arithProgDisc_def] using hΔ
  have hd0 : (d : K) ≠ 0 := by
    intro hd_zero
    have hℓ_dvd_d : ℓ ∣ d := (CharP.cast_eq_zero_iff K ℓ d).mp hd_zero
    have hℓ_prime : ℓ.Prime := Fact.out
    have hℓ_ne2 : ℓ ≠ 2 := by omega
    have h2_dvd : 2 ∣ d * (d + 1) := Nat.two_dvd_mul_add_one d
    have hℓ_dvd_half : ℓ ∣ d * (d + 1) / 2 := by
      have hmul : ℓ ∣ 2 * (d * (d + 1) / 2) := by
        rw [Nat.mul_div_cancel' h2_dvd]
        exact dvd_mul_of_dvd_left hℓ_dvd_d (d + 1)
      exact (hℓ_prime.dvd_mul.mp hmul).resolve_left fun h ↦
        hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ_prime Nat.prime_two).mp h)
    have hhalf_zero : ((d * (d + 1) / 2 : ℕ) : K) = 0 :=
      (CharP.cast_eq_zero_iff K ℓ (d * (d + 1) / 2)).mpr hℓ_dvd_half
    have h0 : φ (f.coeff f.natDegree) = 0 := by
      rw [hf_deg, coeff_arithProgPoly_top]
      simpa [φ] using hd_zero
    have h1 : φ (f.coeff (f.natDegree - 1)) = 0 := by
      rw [hf_deg, coeff_arithProgPoly_sub_one d (by omega) r]
      simp only [φ, map_mul, eq_intCast, Int.cast_natCast]
      rw [hhalf_zero, mul_zero]
    exact hφΔ (map_discr_eq_zero_of_coeff_top_eq_zero f hf_le φ h0 h1)
  have hmap_f : f.map φ = arithProgPoly K d m (r : K) := by
    simp [f, φ, map_arithProgPoly]
  have hdegK : (arithProgPoly K d m (r : K)).natDegree = m :=
    natDegree_arithProgPoly hd0 (r : K)
  have hsep : (arithProgPoly K d m (r : K)).Separable := by
    rw [← hmap_f]
    refine (Polynomial.separable_map_iff_map_discr_ne_zero f φ ?_).mpr hφΔ
    rw [leadingCoeff_arithProgPoly hd_int r]
    simpa [φ] using hd0
  exact ⟨hd0, hdegK, hsep⟩

end DiscriminantSeparability

section Counterexamples

/-- Explicit counterexample showing why the hypothesis that `m` is not a power of `ℓ` is
necessary: for `ℓ = 5`, `m = 5`, `d = 2`, `r = 1`, `q = 7`, `arithProgPoly (ZMod 5) 2 5 1`
collapses to `C 2 * (X - C 1) ^ 5` with a single root `1 : ZMod 5` and admits the non-constant
polynomial solution `X₀ = T ^ 7 - 4`, `Y₀ = 3 * T ^ 5` to `Y₀ ^ 7 = f(X₀)`. -/
theorem arithProg_prime_pow_counterexample :
    arithProgPoly (ZMod 5) 2 5 1 = C 2 * (X - C 1) ^ 5 ∧
      (∀ x : ZMod 5, (arithProgPoly (ZMod 5) 2 5 1).eval x = 0 ↔ x = 1) ∧
      (∀ [Fact (Nat.Prime 5)],
        (arithProgPoly (ZMod 5) 2 5 1).roots = Multiset.replicate 5 1 ∧
        (arithProgPoly (ZMod 5) 2 5 1).roots.toFinset = {1}) ∧
      (let X₀ : (ZMod 5)[X] := X ^ 7 - C 4
       let Y₀ : (ZMod 5)[X] := C 3 * X ^ 5
       Y₀ ^ 7 = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 1) ∧
         X₀ ∉ Set.range C ∧ Y₀ ∉ Set.range C) := by
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have h2pow : (2 : ZMod 5) ^ 5 = 2 := by decide
  have hneg : (-1 : ZMod 5) ^ 5 = -1 := by decide
  have h12 : (1 : ZMod 5) + 2 = -(2 * 1) := by decide
  have h37 : (3 : ZMod 5) ^ 7 = 2 := by decide
  have h41 : (4 : ZMod 5) + 1 = 0 := by decide
  have hf : arithProgPoly (ZMod 5) 2 5 1 = C 2 * (X - C 1) ^ 5 := by
    have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [arithProgPoly_def, show Finset.Icc 1 2 = {1, 2} by decide]
    rw [Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    have h1 : (X + C (1 : ZMod 5)) ^ 5 = X ^ 5 + C 1 := by
      rw [add_pow_char, ← C.map_pow, one_pow]
    have h2 : (X + C (2 : ZMod 5)) ^ 5 = X ^ 5 + C 2 := by
      rw [add_pow_char, ← C.map_pow, h2pow]
    have h3 : (X - C (1 : ZMod 5)) ^ 5 = X ^ 5 - C 1 := by
      rw [sub_eq_add_neg, add_pow_char, ← C_neg, ← C.map_pow, hneg, C_neg, sub_eq_add_neg]
    rw [h1, h2, h3]
    calc
      (X ^ 5 + C (1 : ZMod 5)) + (X ^ 5 + C 2) =
          C 2 * X ^ 5 + C (1 + 2 : ZMod 5) := by
        rw [C.map_add, C_1, C_ofNat]
        ring
      _ = C 2 * X ^ 5 - C (2 * 1 : ZMod 5) := by
        rw [h12, C_neg, sub_eq_add_neg]
      _ = C 2 * (X ^ 5 - C 1) := by
        rw [C.map_mul]; ring
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro x
    rw [hf, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
    constructor
    · intro h0
      have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hpow0 : (x - 1) ^ 5 = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    · rintro rfl
      simp
  · intro _
    have hroots : (arithProgPoly (ZMod 5) 2 5 1).roots = Multiset.replicate 5 1 := by
      rw [hf, roots_C_mul _ h2ne, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
    refine ⟨hroots, ?_⟩
    rw [hroots]
    ext a
    simp
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]
      simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, Polynomial.algebraMap_eq]
      rw [mul_pow, ← C.map_pow, h37, ← pow_mul]
      have hsub : X ^ 7 - C (4 : ZMod 5) - C 1 = X ^ 7 := by
        rw [sub_sub, ← C.map_add, h41, C_0, sub_zero]
      rw [hsub, ← pow_mul]
    · rintro ⟨c, hc⟩
      have hdeg := congrArg Polynomial.natDegree hc
      have hdegL : (X ^ 7 - C (4 : ZMod 5)).natDegree = 7 := by compute_degree!
      rw [hdegL, natDegree_C] at hdeg
      omega
    · rintro ⟨c, hc⟩
      have hdeg := congrArg Polynomial.natDegree hc
      have hdegL : (C (3 : ZMod 5) * X ^ 5).natDegree = 5 := by compute_degree!
      rw [hdegL, natDegree_C] at hdeg
      omega

/-- Separable example over `ZMod 5`: for `d = 3, m = 2, r = 1`, `arithProgDisc 3 2 1 = -24`
is not divisible by `5`, and `arithProgPoly (ZMod 5) 3 2 1` has `2 = m ≠ d = 3` distinct roots.
-/
theorem arithProg_separable_root_count_ne_d :
    arithProgDisc 3 2 1 = -24 ∧ ¬ (5 : ℤ) ∣ arithProgDisc 3 2 1 ∧
      arithProgPoly (ZMod 5) 3 2 1 = C 3 * (X + C 1) * (X + C 3) ∧
      (∀ [Fact (Nat.Prime 5)],
        (arithProgPoly (ZMod 5) 3 2 1).roots.toFinset = {4, 2} ∧
        (arithProgPoly (ZMod 5) 3 2 1).roots.toFinset.card = 2) := by
  have h3ne : (3 : ZMod 5) ≠ 0 := by decide
  have h4ne2 : (4 : ZMod 5) ≠ 2 := by decide
  have h1_neg4 : (1 : ZMod 5) = -4 := by decide
  have h3_neg2 : (3 : ZMod 5) = -2 := by decide
  have h12 : (2 : ZMod 5) + 4 + 6 = 3 * (1 + 3) := by decide
  have h14 : (1 : ZMod 5) + 4 + 9 = 3 * 3 := by decide
  have hpolyZ : arithProgPoly ℤ 3 2 1 = C 3 * X ^ 2 + C 12 * X + C 14 := by
    rw [arithProgPoly_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, C_1, C_ofNat]
    ring
  have hdegZ : (arithProgPoly ℤ 3 2 1).degree = 2 := by
    rw [hpolyZ]
    compute_degree!
  have hdisc : arithProgDisc 3 2 1 = -24 := by
    rw [arithProgDisc_def, discr_of_degree_eq_two hdegZ, hpolyZ]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num
  have hnotdvd : ¬ (5 : ℤ) ∣ arithProgDisc 3 2 1 := by
    rw [hdisc]
    omega
  have hpoly5 : arithProgPoly (ZMod 5) 3 2 1 = C 3 * (X + C 1) * (X + C 3) := by
    rw [arithProgPoly_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    calc
      (X + C (1 : ZMod 5)) ^ 2 + ((X + C 2) ^ 2 + (X + C 3) ^ 2)
          = C 3 * X ^ 2 + C ((2 : ZMod 5) + 4 + 6) * X + C ((1 : ZMod 5) + 4 + 9) := by
            simp only [C.map_add, C_1, C_ofNat]
            ring
      _ = C 3 * X ^ 2 + C (3 * (1 + 3) : ZMod 5) * X + C (3 * 3 : ZMod 5) := by
            rw [h12, h14]
      _ = C 3 * (X + C 1) * (X + C 3) := by
            simp only [C.map_mul, C.map_add, C_1, C_ofNat]
            ring
  refine ⟨hdisc, hnotdvd, hpoly5, ?_⟩
  intro _
  have hfac : arithProgPoly (ZMod 5) 3 2 1 = C 3 * ((X - C 4) * (X - C 2)) := by
    rw [hpoly5, mul_assoc]
    congr 1
    rw [h1_neg4, h3_neg2, C_neg, C_neg, sub_eq_add_neg, sub_eq_add_neg]
  have hroots : (arithProgPoly (ZMod 5) 3 2 1).roots.toFinset = {4, 2} := by
    rw [hfac, roots_C_mul _ h3ne, roots_mul (mul_ne_zero (X_sub_C_ne_zero 4)
      (X_sub_C_ne_zero 2)), roots_X_sub_C, roots_X_sub_C]
    ext a
    simp
  refine ⟨hroots, ?_⟩
  rw [hroots, Finset.card_pair h4ne2]

end Counterexamples

section MultiplicityAndFactorization

private lemma exists_pow_mul_not_dvd {ℓ n : ℕ} (hℓ : 1 < ℓ) (hn : n ≠ 0) :
    ∃ v m : ℕ, n = ℓ ^ v * m ∧ ¬ ℓ ∣ m := by
  by_cases hdvd : ℓ ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : k ≠ 0 := right_ne_zero_of_mul hn
    have hlt : k < ℓ * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk) hℓ
    obtain ⟨v, m, hkm, hnd⟩ := exists_pow_mul_not_dvd hℓ hk
    refine ⟨v + 1, m, ?_, hnd⟩
    rw [pow_succ', mul_assoc, hkm]
  · exact ⟨0, n, by simp, hdvd⟩
termination_by n

private lemma natCast_pow_char {K : Type*} [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (i : ℕ) : (i : K) ^ ℓ = (i : K) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_pow (Fact.out : ℓ.Prime).ne_zero]
  | succ i ih =>
    rw [Nat.cast_succ, add_pow_char, one_pow, ih]

private lemma natCast_pow_char_pow {K : Type*} [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (i v : ℕ) : (i : K) ^ (ℓ ^ v) = (i : K) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, pow_mul, ih, natCast_pow_char]

private lemma X_add_C_pow_char_pow {K : Type*} [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (a : K) (v : ℕ) : (X + C a) ^ (ℓ ^ v) = X ^ (ℓ ^ v) + C (a ^ (ℓ ^ v)) := by
  have : CharP K[X] ℓ := charP_of_injective_ringHom C_injective ℓ
  rw [add_pow_char_pow, ← C.map_pow]

private lemma X_sub_C_pow_char_pow {K : Type*} [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (a : K) (v : ℕ) : (X - C a) ^ (ℓ ^ v) = X ^ (ℓ ^ v) - C (a ^ (ℓ ^ v)) := by
  have : CharP K[X] ℓ := charP_of_injective_ringHom C_injective ℓ
  have hX : (X : K[X]) ^ (ℓ ^ v) = (X - C a) ^ (ℓ ^ v) + C (a ^ (ℓ ^ v)) := by
    calc
      (X : K[X]) ^ (ℓ ^ v) = ((X - C a) + C a) ^ (ℓ ^ v) := by rw [sub_add_cancel]
      _ = (X - C a) ^ (ℓ ^ v) + C (a ^ (ℓ ^ v)) := by rw [add_pow_char_pow, ← C.map_pow]
  exact eq_sub_of_add_eq hX.symm

private lemma arithProgPoly_char_pow {K : Type*} [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (d v m₀ : ℕ) (r : K) :
    arithProgPoly K d (ℓ ^ v * m₀) r =
      Polynomial.expand K (ℓ ^ v) (arithProgPoly K d m₀ (r ^ (ℓ ^ v))) := by
  rw [arithProgPoly_def, arithProgPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_mul, X_add_C_pow_char_pow, mul_pow, natCast_pow_char_pow, map_pow, map_add, expand_X,
    expand_C]

private lemma coeff_X_add_C_mul_expand_pow {K : Type*} [CommRing K] (b : K) {S m₁ : ℕ}
    (hS : 2 ≤ S) (hm₁ : 1 ≤ m₁) :
    ((X + C b) * Polynomial.expand K S ((X + C (b ^ S)) ^ m₁)).coeff ((m₁ - 1) * S) =
      (m₁ : K) * b * b ^ S := by
  set g : K[X] := (X + C (b ^ S)) ^ m₁
  set k : ℕ := (m₁ - 1) * S
  have hS_pos : 0 < S := by omega
  have hg_coeff : g.coeff (m₁ - 1) = (m₁ : K) * b ^ S := by
    rw [coeff_X_add_C_pow, show m₁ - (m₁ - 1) = 1 by omega, pow_one, Nat.choose_symm hm₁,
      Nat.choose_one_right, mul_comm]
  have hmul : ((X + C b) * Polynomial.expand K S g).coeff k =
      (X * Polynomial.expand K S g).coeff k + b * (Polynomial.expand K S g).coeff k := by
    rw [add_mul, coeff_add, coeff_C_mul]
  have hright : (Polynomial.expand K S g).coeff k = (m₁ : K) * b ^ S := by
    rw [coeff_expand_mul hS_pos g (m₁ - 1), hg_coeff]
  have hleft : (X * Polynomial.expand K S g).coeff k = 0 := by
    rcases eq_or_lt_of_le hm₁ with rfl | hm₁_gt
    · simp [k]
    · have hk_pos : 1 ≤ k := by
        dsimp [k]
        have h1 : 1 ≤ m₁ - 1 := by omega
        nlinarith
      rw [show k = (k - 1) + 1 by omega, coeff_X_mul, coeff_expand hS_pos]
      have hnot : ¬ S ∣ (k - 1) := by
        intro hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hmod : (k - 1) % S = 0 := by rw [hq]; simp
        have hk_ge : S ≤ k := by
          dsimp [k]
          have : 1 ≤ m₁ - 1 := by omega
          nlinarith
        have hmod2 : (k - 1) % S = S - 1 := by
          have hadd : k - 1 = (m₁ - 2) * S + (S - 1) := by
            dsimp [k]
            have : (m₁ - 1) * S = (m₁ - 2) * S + S := by
              rw [show m₁ - 1 = m₁ - 2 + 1 by omega, add_mul, one_mul]
            omega
          rw [hadd, mul_comm (m₁ - 2) S, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [hmul, hleft, hright, zero_add]
  ring

/-- For a prime `ℓ ≥ 5` and a field `K` of characteristic `ℓ`, if `2 ≤ m` is not a power of `ℓ`,
`r ≠ 0`, and `(d : K) ∉ {0, 1, -1}`, then `arithProgPoly K d m r` cannot be a scalar multiple of
an `m`-th power `(X - C c) ^ m`. -/
theorem arithProgPoly_not_eq_C_mul_sub_pow {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 5 ≤ ℓ) [CharP K ℓ] {d m : ℕ} (hm : 2 ≤ m) (hm_not_pow : ¬ ∃ v : ℕ, m = ℓ ^ v)
    {r : K} (hr : r ≠ 0) (hd0 : (d : K) ≠ 0) (hd1 : (d : K) ≠ 1) (hdneg1 : (d : K) ≠ -1)
    (c : K) :
    arithProgPoly K d m r ≠ C (d : K) * (X - C c) ^ m := by
  intro heq
  have hℓ_prime : ℓ.Prime := Fact.out
  obtain ⟨v, m₀, hm_eq, hm₀_ndvd⟩ := exists_pow_mul_not_dvd hℓ_prime.one_lt (by omega : m ≠ 0)
  have hm₀_ne0 : m₀ ≠ 0 := by
    rintro rfl
    simp at hm_eq
    omega
  have hm₀_ne1 : m₀ ≠ 1 := by
    intro hm₀1
    apply hm_not_pow
    refine ⟨v, ?_⟩
    rw [hm_eq, hm₀1, mul_one]
  have hm₀_ge2 : 2 ≤ m₀ := by omega
  set r' : K := r ^ (ℓ ^ v)
  set c' : K := c ^ (ℓ ^ v)
  have hr' : r' ≠ 0 := pow_ne_zero _ hr
  have hLHS : arithProgPoly K d m r = Polynomial.expand K (ℓ ^ v) (arithProgPoly K d m₀ r') := by
    rw [hm_eq, arithProgPoly_char_pow]
  have hRHS : C (d : K) * (X - C c) ^ m =
      Polynomial.expand K (ℓ ^ v) (C (d : K) * (X - C c') ^ m₀) := by
    symm
    rw [map_mul, expand_C, map_pow, map_sub, expand_X, expand_C, ← X_sub_C_pow_char_pow,
      ← pow_mul, ← hm_eq]
  rw [hLHS, hRHS] at heq
  have heq₀ : arithProgPoly K d m₀ r' = C (d : K) * (X - C c') ^ m₀ :=
    Polynomial.expand_injective (pow_pos hℓ_prime.pos v) heq
  set b : K := -c'
  have hXb : X - C c' = X + C b := by rw [sub_eq_add_neg, C_neg]
  rw [hXb] at heq₀
  have hm₀_K : (m₀ : K) ≠ 0 := by
    intro h0
    exact hm₀_ndvd ((CharP.cast_eq_zero_iff K ℓ m₀).mp h0)
  have h2_K : (2 : K) ≠ 0 := by
    intro h0
    have h2dvd : ℓ ∣ 2 := (CharP.cast_eq_zero_iff K ℓ 2).mp h0
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hcoeff1 := congrArg (fun p : K[X] ↦ p.coeff (m₀ - 1)) heq₀
  rw [coeff_arithProgPoly_sub_one d (by omega) r', coeff_C_mul, coeff_X_add_C_pow,
    show m₀ - (m₀ - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega),
    Nat.choose_one_right] at hcoeff1
  have hhalf : (2 : K) * ((d * (d + 1) / 2 : ℕ) : K) = (d : K) * ((d : K) + 1) := by
    have hnat : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
      Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one d)
    have hcast := congrArg (Nat.cast (R := K)) hnat
    push_cast at hcast
    exact hcast
  have hb_rel : (2 : K) * b = r' * ((d : K) + 1) := by
    have hmul2 : (2 : K) * ((m₀ : K) * r' * ((d * (d + 1) / 2 : ℕ) : K)) =
        (2 : K) * ((d : K) * (b * (m₀ : K))) := congrArg (2 * ·) hcoeff1
    have hmul2' : (m₀ : K) * (d : K) * (r' * ((d : K) + 1)) =
        (m₀ : K) * (d : K) * (2 * b) := by
      calc
        (m₀ : K) * (d : K) * (r' * ((d : K) + 1))
            = (m₀ : K) * r' * ((2 : K) * ((d * (d + 1) / 2 : ℕ) : K)) := by
              rw [hhalf]; ring
        _ = (2 : K) * ((m₀ : K) * r' * ((d * (d + 1) / 2 : ℕ) : K)) := by ring
        _ = (2 : K) * ((d : K) * (b * (m₀ : K))) := hmul2
        _ = (m₀ : K) * (d : K) * (2 * b) := by ring
    exact (mul_left_cancel₀ (mul_ne_zero hm₀_K hd0) hmul2').symm
  have hd_sub1 : (d : K) - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hd_add1 : (d : K) + 1 ≠ 0 := by
    intro h
    exact hdneg1 (eq_neg_of_add_eq_zero_left h)
  have hsq_sum_K : (6 : K) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) =
      (d : K) * ((d : K) + 1) * (2 * (d : K) + 1) := by
    have hcast := congrArg (Nat.cast (R := K)) (six_mul_sum_Icc_sq d)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast
  by_cases hdiv : ℓ ∣ m₀ - 1
  · obtain ⟨s, m₁, hm₁_eq, hm₁_ndvd⟩ :=
      exists_pow_mul_not_dvd hℓ_prime.one_lt (by omega : m₀ - 1 ≠ 0)
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_eq0 : s = 0 := by omega
      rw [hs_eq0, pow_zero, one_mul] at hm₁_eq
      exact hm₁_ndvd (hm₁_eq ▸ hdiv)
    have hm₁_pos : 1 ≤ m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with rfl | hpos
      · simp at hm₁_eq; omega
      · exact hpos
    have hm₁_K : (m₁ : K) ≠ 0 := fun h0 ↦
      hm₁_ndvd ((CharP.cast_eq_zero_iff K ℓ m₁).mp h0)
    set S : ℕ := ℓ ^ s
    have hS_ge : 5 ≤ S := by
      have hpow_le : ℓ ^ 1 ≤ ℓ ^ s := Nat.pow_le_pow_right hℓ_prime.pos hs_pos
      rw [pow_one] at hpow_le
      exact le_trans hℓ hpow_le
    have hm₀_split : m₀ = 1 + S * m₁ := by omega
    set k : ℕ := (m₁ - 1) * S
    have hk_sub : m₀ - k = S + 1 := by
      have h1 : (m₁ - 1) * S + S = S * m₁ := by
        calc
          (m₁ - 1) * S + S = ((m₁ - 1) + 1) * S := by rw [add_mul, one_mul]
          _ = m₁ * S := by congr 1; omega
          _ = S * m₁ := mul_comm m₁ S
      omega
    have hchoose_k : (m₀.choose k : K) = (m₁ : K) := by
      have hid : (X + C (1 : K)) ^ m₀ =
          (X + C 1) * Polynomial.expand K S ((X + C ((1 : K) ^ S)) ^ m₁) := by
        rw [hm₀_split, pow_add, pow_one, pow_mul]
        dsimp only [S]
        rw [X_add_C_pow_char_pow, one_pow, map_pow, map_add, expand_X, expand_C]
      have hid_coeff := congrArg (fun p : K[X] ↦ p.coeff k) hid
      rw [coeff_X_add_C_pow, one_pow, one_mul, coeff_X_add_C_mul_expand_pow 1 (by omega) hm₁_pos,
        mul_one, one_pow, mul_one] at hid_coeff
      exact hid_coeff
    have hLHS_k : (arithProgPoly K d m₀ r').coeff k =
        (m₁ : K) * r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) := by
      rw [coeff_arithProgPoly, hk_sub, hchoose_k]
      have hpowS : ((∑ i ∈ Finset.Icc 1 d, i ^ (S + 1) : ℕ) : K) =
          ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, natCast_pow_char_pow, sq]
      rw [hpowS]
    have hRHS_k : (C (d : K) * (X + C b) ^ m₀).coeff k =
        (d : K) * ((m₁ : K) * b * b ^ S) := by
      have hpoly : (X + C b) ^ m₀ =
          (X + C b) * Polynomial.expand K S ((X + C (b ^ S)) ^ m₁) := by
        rw [hm₀_split, pow_add, pow_one, pow_mul]
        dsimp only [S]
        rw [X_add_C_pow_char_pow]
        simp only [map_pow, map_add, expand_X, expand_C]
      rw [hpoly, coeff_C_mul, coeff_X_add_C_mul_expand_pow b (by omega) hm₁_pos]
    have hcoeff_k := congrArg (fun p : K[X] ↦ p.coeff k) heq₀
    rw [hLHS_k, hRHS_k] at hcoeff_k
    have hcancel_k : r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) =
        (d : K) * b * b ^ S := by
      apply mul_left_cancel₀ hm₁_K
      calc
        (m₁ : K) * (r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K))
            = (m₁ : K) * r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) := by ring
        _ = (d : K) * ((m₁ : K) * b * b ^ S) := hcoeff_k
        _ = (m₁ : K) * ((d : K) * b * b ^ S) := by ring
    have hbS_rel : (2 : K) * b ^ S = r' ^ S * ((d : K) + 1) := by
      have hpow := congrArg (· ^ S) hb_rel
      rw [mul_pow, mul_pow] at hpow
      have h2S : (2 : K) ^ S = 2 := by
        change (2 : K) ^ (ℓ ^ s) = 2
        simpa using natCast_pow_char_pow (K := K) 2 s
      have hd1S : ((d : K) + 1) ^ S = (d : K) + 1 := by
        change ((d : K) + 1) ^ (ℓ ^ s) = (d : K) + 1
        have := natCast_pow_char_pow (K := K) (d + 1) s
        simpa using this
      rw [h2S, hd1S] at hpow
      exact hpow
    have hpoly_zero :
        (2 : K) * r' ^ (S + 1) * (d : K) * ((d : K) + 1) * ((d : K) - 1) = 0 := by
      have h64 : (24 : K) * ((d : K) * b * b ^ S) =
          (24 : K) * (r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) := by
        rw [hcancel_k]
      have hL : (24 : K) * ((d : K) * b * b ^ S) =
          6 * (d : K) * (2 * b) * (2 * b ^ S) := by ring
      have hR : (24 : K) * (r' ^ (S + 1) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) =
          4 * r' ^ (S + 1) * ((6 : K) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) := by ring
      rw [hL, hR, hb_rel, hbS_rel, hsq_sum_K] at h64
      have hpowS1 : r' ^ (S + 1) = r' * r' ^ S := by rw [pow_succ']
      linear_combination -h64 + 6 * (d : K) * ((d : K) + 1) ^ 2 * hpowS1
    have hne : (2 : K) * r' ^ (S + 1) * (d : K) * ((d : K) + 1) * ((d : K) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2_K (pow_ne_zero _ hr')) hd0) hd_add1)
        hd_sub1
    exact hne hpoly_zero
  · have hm₀1_K : ((m₀ - 1 : ℕ) : K) ≠ 0 := fun h0 ↦
      hdiv ((CharP.cast_eq_zero_iff K ℓ (m₀ - 1)).mp h0)
    have hchoose2_K : ((m₀.choose 2 : ℕ) : K) ≠ 0 := by
      have hnat : 2 * m₀.choose 2 = m₀ * (m₀ - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m₀).two_dvd
      have hcast := congrArg (Nat.cast (R := K)) hnat
      push_cast at hcast
      intro h0
      rw [h0, mul_zero] at hcast
      exact mul_ne_zero hm₀_K hm₀1_K hcast.symm
    have hcoeff2 := congrArg (fun p : K[X] ↦ p.coeff (m₀ - 2)) heq₀
    rw [coeff_arithProgPoly_sub_two d hm₀_ge2 r', coeff_C_mul, coeff_X_add_C_pow,
      show m₀ - (m₀ - 2) = 2 by omega, Nat.choose_symm hm₀_ge2] at hcoeff2
    have hcancel2 : r' ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) = (d : K) * b ^ 2 := by
      apply mul_left_cancel₀ hchoose2_K
      calc
        ((m₀.choose 2 : ℕ) : K) * (r' ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K))
            = ((m₀.choose 2 : ℕ) : K) * r' ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K) := by
              ring
        _ = (d : K) * (b ^ 2 * ((m₀.choose 2 : ℕ) : K)) := hcoeff2
        _ = ((m₀.choose 2 : ℕ) : K) * ((d : K) * b ^ 2) := by ring
    have hpoly_zero :
        (2 : K) * r' ^ 2 * (d : K) * ((d : K) + 1) * ((d : K) - 1) = 0 := by
      have h64 : (24 : K) * ((d : K) * b ^ 2) =
          (24 : K) * (r' ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) := by
        rw [hcancel2]
      have hL : (24 : K) * ((d : K) * b ^ 2) = 6 * (d : K) * (2 * b) ^ 2 := by ring
      have hR : (24 : K) * (r' ^ 2 * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) =
          4 * r' ^ 2 * ((6 : K) * ((∑ i ∈ Finset.Icc 1 d, i ^ 2 : ℕ) : K)) := by ring
      rw [hL, hR, hb_rel, hsq_sum_K] at h64
      linear_combination -h64
    have hne : (2 : K) * r' ^ 2 * (d : K) * ((d : K) + 1) * ((d : K) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2_K (pow_ne_zero 2 hr')) hd0) hd_add1)
        hd_sub1
    exact hne hpoly_zero

/-- Master factorization bridge: under either non-vanishing discriminant modulo `ℓ` or
`m < q`, `d ≢ 0, ±1 (mod ℓ)`, and `m` not a power of `ℓ`, a splitting `arithProgPoly K d m r`
factors with at least two distinct roots whose multiplicities are not divisible by `q`. -/
theorem arithProgPoly_factorization {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
    [CharP K ℓ] {q : ℕ} (hq : q.Prime) {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {r : ℤ} (hr : (r : K) ≠ 0) (hsplit : (arithProgPoly K d m (r : K)).Splits)
    (hcond : ((arithProgDisc d m r : ℤ) : K) ≠ 0 ∨
      (m < q ∧ (d : K) ≠ 0 ∧ (d : K) ≠ 1 ∧ (d : K) ≠ -1 ∧ ¬ ∃ v : ℕ, m = ℓ ^ v)) :
    ∃ (t : ℕ) (a : Fin t → K) (n : Fin t → ℕ),
      Function.Injective a ∧ (∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀) ∧
        (∀ i, 0 < n i) ∧ (d : K) ≠ 0 ∧
        arithProgPoly K d m (r : K) = C (d : K) * ∏ i : Fin t, (X - C (a i)) ^ n i := by
  classical
  let f : K[X] := arithProgPoly K d m (r : K)
  rcases hcond with hΔ | ⟨hmq, hd0, hd1, hdneg1, hm_not_pow⟩
  · obtain ⟨hd0, hdeg, hsep⟩ :=
      arithProgPoly_separable_of_not_dvd_discr (by omega : 3 ≤ ℓ) hd hm r hΔ
    have hlc : f.leadingCoeff = (d : K) := leadingCoeff_arithProgPoly hd0 (r : K)
    have hfac : f = C (d : K) * (f.roots.map (X - C ·)).prod := by
      dsimp only [f]
      rw [← hlc]
      exact hsplit.eq_prod_roots
    have hnodup : f.roots.Nodup := by
      refine Polynomial.nodup_of_separable_prod (hsep.of_dvd ⟨C (d : K), ?_⟩)
      rw [mul_comm, ← hfac]
    have hcard : f.roots.card = m := by
      rw [← hsplit.natDegree_eq_card_roots, hdeg]
    let e : f.roots.toFinset ≃ Fin f.roots.toFinset.card := f.roots.toFinset.equivFin
    let t : ℕ := f.roots.toFinset.card
    have ht_eq : t = m := by
      dsimp [t]
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
    have ht2 : 2 ≤ t := by omega
    let a : Fin t → K := fun i ↦ (e.symm i : K)
    have ha_inj : Function.Injective a := Subtype.val_injective.comp e.symm.injective
    have hprod_eq : (f.roots.map (X - C ·)).prod = ∏ i : Fin t, (X - C (a i)) ^ 1 := by
      have hmult : f.roots = f.roots.toFinset.val := (Multiset.dedup_eq_self.mpr hnodup).symm
      calc
        (f.roots.map (X - C ·)).prod
            = (f.roots.toFinset.val.map (X - C ·)).prod := by
                conv_lhs => rw [hmult]
        _ = ∏ x ∈ f.roots.toFinset, (X - C x) := rfl
        _ = ∏ x : f.roots.toFinset, (X - C (x : K)) :=
              (Finset.prod_coe_sort f.roots.toFinset (fun x ↦ X - C x)).symm
        _ = ∏ i : Fin t, (X - C (a i)) ^ 1 := by
              simp only [pow_one]
              exact (Equiv.prod_comp e.symm (fun x : f.roots.toFinset ↦ X - C (x : K))).symm
    refine ⟨t, a, fun _ ↦ 1, ha_inj, ?_, fun _ ↦ one_pos, hd0, ?_⟩
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], hq.not_dvd_one,
        hq.not_dvd_one⟩
    · change f = C (d : K) * ∏ i : Fin t, (X - C (a i)) ^ 1
      rw [hfac, hprod_eq]
  · have hdeg : f.natDegree = m := natDegree_arithProgPoly hd0 (r : K)
    have hlc : f.leadingCoeff = (d : K) := leadingCoeff_arithProgPoly hd0 (r : K)
    have hfac : f = C (d : K) * (f.roots.map (X - C ·)).prod := by
      dsimp only [f]
      rw [← hlc]
      exact hsplit.eq_prod_roots
    have hcard : f.roots.card = m := by
      rw [← hsplit.natDegree_eq_card_roots, hdeg]
    let s : Finset K := f.roots.toFinset
    let t : ℕ := s.card
    let e : s ≃ Fin t := s.equivFin
    let a : Fin t → K := fun i ↦ (e.symm i : K)
    let n : Fin t → ℕ := fun i ↦ f.roots.count (a i)
    have ha_inj : Function.Injective a := Subtype.val_injective.comp e.symm.injective
    have hn_pos : ∀ i : Fin t, 0 < n i := fun i ↦ by
      have hmem : a i ∈ f.roots := Multiset.mem_toFinset.mp (e.symm i).2
      exact Multiset.count_pos.mpr hmem
    have hsum_n : ∑ i : Fin t, n i = m := by
      calc
        ∑ i : Fin t, n i = ∑ x : s, f.roots.count (x : K) :=
          Equiv.sum_comp e.symm (fun x : s ↦ f.roots.count (x : K))
        _ = ∑ x ∈ s, f.roots.count x := Finset.sum_coe_sort s (fun x ↦ f.roots.count x)
        _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
        _ = m := hcard
    have hn_not_dvd : ∀ i : Fin t, ¬ q ∣ n i := fun i ↦ by
      have hle : n i ≤ ∑ j : Fin t, n j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)
      have hlt : n i < q := (hle.trans_eq hsum_n).trans_lt hmq
      exact Nat.not_dvd_of_pos_of_lt (hn_pos i) hlt
    have hprod_eq : (f.roots.map (X - C ·)).prod = ∏ i : Fin t, (X - C (a i)) ^ n i := by
      calc
        (f.roots.map (X - C ·)).prod
            = ∏ x ∈ s, (X - C x) ^ f.roots.count x :=
                Finset.prod_multiset_map_count f.roots (X - C ·)
        _ = ∏ x : s, (X - C (x : K)) ^ f.roots.count (x : K) :=
                (Finset.prod_coe_sort s (fun x ↦ (X - C x) ^ f.roots.count x)).symm
        _ = ∏ i : Fin t, (X - C (a i)) ^ n i :=
                (Equiv.prod_comp e.symm
                  (fun x : s ↦ (X - C (x : K)) ^ f.roots.count (x : K))).symm
    have ht_ge2 : 2 ≤ t := by
      by_contra ht_lt
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with ht_val | ht_val
      · have hs_empty : s = ∅ := Finset.card_eq_zero.mp ht_val
        have h0 : f.roots = 0 := Multiset.toFinset_eq_empty.mp hs_empty
        rw [h0, Multiset.card_zero] at hcard
        omega
      · let i₀ : Fin t := ⟨0, by omega⟩
        have hsum_single : n i₀ = m := by
          have huniv : (Finset.univ : Finset (Fin t)) = {i₀} := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
            omega
          simpa [huniv] using hsum_n
        have hprod_single : ∏ i : Fin t, (X - C (a i)) ^ n i = (X - C (a i₀)) ^ m := by
          have huniv : (Finset.univ : Finset (Fin t)) = {i₀} := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
            omega
          rw [huniv, Finset.prod_singleton, hsum_single]
        rw [hprod_eq, hprod_single] at hfac
        exact arithProgPoly_not_eq_C_mul_sub_pow hℓ hm hm_not_pow hr hd0 hd1 hdneg1 (a i₀) hfac
    refine ⟨t, a, n, ha_inj, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
      hn_not_dvd _, hn_not_dvd _⟩, hn_pos, hd0, ?_⟩
    change f = C (d : K) * ∏ i : Fin t, (X - C (a i)) ^ n i
    rw [hfac, hprod_eq]

end MultiplicityAndFactorization

end Papers.arxiv_2207_03080

