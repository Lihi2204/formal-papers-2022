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

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.Module.Rat
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Binary Krawtchouk and Jacobi Polynomials: Foundational Definitions

This module formalizes the foundational definitions, degree and leading-coefficient formulas,
falling-Pochhammer coefficient expansions, and generic separability of the binary Krawtchouk
polynomials and Jacobi polynomials over commutative binomial rings and `ℚ`-algebras, proved under
standard Lean axioms.

## Main declarations

* `krawtchoukEval`, `krawtchoukEval_def`, `krawtchoukEval_zero`, `krawtchoukEval_map`:
  evaluation of the general `q`-ary Krawtchouk polynomial over any commutative binomial ring.
* `krawtchoukEval_eq_tauCeti`: agreement between `krawtchoukEval` over `ℤ` and
  `TauCeti.krawtchouk`.
* `jacobiEval`, `jacobiEval_def`, `jacobiEval_zero`, `jacobiEval_map`:
  evaluation of the Jacobi polynomial `P_n^{(α, β)}(x)` over a commutative `ℚ`-algebra.
* `binaryKrawtchouk`, `binaryKrawtchouk_def`, `binaryKrawtchouk_zero`, `eval_binaryKrawtchouk`,
  `binaryKrawtchouk_map`, `map_binaryKrawtchouk_ratCast`, `natDegree_binaryKrawtchouk`,
  `binaryKrawtchouk_ne_zero`, `leadingCoeff_binaryKrawtchouk`,
  `isUnit_leadingCoeff_binaryKrawtchouk`, `coeff_zero_binaryKrawtchouk`,
  `coeff_binaryKrawtchouk_eq_sum`, `separable_binaryKrawtchouk_self_rat`,
  `separable_binaryKrawtchouk_ratFunc`: the binary Krawtchouk polynomial `K_n^{(t)}(x)`, its
  degree, leading coefficient, constant term, monomial coefficient expansion, and separability
  over `ℚ` (at `t = n`) and `ℚ(t)`.

## Source correspondence

Formalizes Section 1.1 of John Cullinan, *"On the Irreducibility of the Krawtchouck Polynomials"*
(`arXiv:2212.07539v1`, `main.tex`):
* Equation `(1.1.1)` (`\label{initial_defn}`, lines 201–203): `krawtchoukEval` and
  `krawtchoukEval_eq_tauCeti`.
* Equation `(1.1.2)` (`\label{jac_defn}`, lines 205–207): `jacobiEval`.
* Unnumbered display `K_n^{(t)}(x) := K_n(t, 2; x)` (lines 209–211) and leading/constant
  coefficient formulas (lines 531–533, 610–613): `binaryKrawtchouk`,
  `natDegree_binaryKrawtchouk`, `leadingCoeff_binaryKrawtchouk`, `coeff_zero_binaryKrawtchouk`,
  and `separable_binaryKrawtchouk_ratFunc`.
-/

public section

namespace Papers.arxiv_2212_07539

open Finset Polynomial

attribute [local instance] TauCeti.moduleNNRat

/-! ### General Krawtchouk Evaluation -/

/-- Evaluation of the general `q`-ary Krawtchouk polynomial `K_k(n, q; x)` over a commutative
binomial ring `R`. -/
def krawtchoukEval {R : Type*} [CommRing R] [BinomialRing R] (q : R) (k : ℕ) (n x : R) : R :=
  ∑ j ∈ Finset.range (k + 1),
    (-q) ^ j * (q - 1) ^ (k - j) * Ring.choose (n - (j : R)) (k - j) * Ring.choose x j

/-- Definitional expansion of `krawtchoukEval` as a finite binomial sum. -/
theorem krawtchoukEval_def {R : Type*} [CommRing R] [BinomialRing R]
    (q : R) (k : ℕ) (n x : R) :
    krawtchoukEval q k n x = ∑ j ∈ Finset.range (k + 1),
      (-q) ^ j * (q - 1) ^ (k - j) * Ring.choose (n - (j : R)) (k - j) *
        Ring.choose x j := by
  rfl

/-- The degree-zero Krawtchouk evaluation equals `1`. -/
@[simp]
theorem krawtchoukEval_zero {R : Type*} [CommRing R] [BinomialRing R] (q n x : R) :
    krawtchoukEval q 0 n x = 1 := by
  simp [krawtchoukEval_def]

/-- `krawtchoukEval` commutes with ring homomorphisms between commutative binomial rings. -/
theorem krawtchoukEval_map {R S : Type*} [CommRing R] [BinomialRing R]
    [CommRing S] [BinomialRing S] (f : R →+* S) (q : R) (k : ℕ) (n x : R) :
    f (krawtchoukEval q k n x) = krawtchoukEval (f q) k (f n) (f x) := by
  rw [krawtchoukEval_def, krawtchoukEval_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_sub, map_one]
  rw [Ring.map_choose, Ring.map_choose, map_sub, map_natCast]

/-- For natural numbers `q`, `n`, `k`, `x` with `x ≤ n`, `krawtchoukEval (q : ℤ) k n x` agrees
with `TauCeti.krawtchouk q n k x`. -/
theorem krawtchoukEval_eq_tauCeti (q n k x : ℕ) (hx : x ≤ n) :
    krawtchoukEval (q : ℤ) k (n : ℤ) (x : ℤ) = TauCeti.krawtchouk q n k x := by
  rw [← TauCeti.coeff_krawtchouk_generating q n k x, krawtchoukEval_def]
  have hlin : (1 + (q - 1 : Polynomial ℤ) * X) = 1 + C ((q : ℤ) - 1) * X := by
    simp only [map_sub, map_natCast, map_one]
  have h1x : (1 - X : Polynomial ℤ) = (1 + C ((q : ℤ) - 1) * X) + (-(C (q : ℤ) * X)) := by
    rw [C_sub, C_1, map_natCast]
    ring
  have hgen : (1 + (q - 1 : Polynomial ℤ) * X) ^ (n - x) * (1 - X) ^ x =
      ∑ j ∈ Finset.range (x + 1),
        (1 + C ((q : ℤ) - 1) * X) ^ (n - j) *
          C ((-q : ℤ) ^ j * (Nat.choose x j : ℤ)) * X ^ j := by
    rw [hlin, h1x]
    conv_lhs => arg 2; rw [add_comm, add_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1 + C ((q : ℤ) - 1) * X) ^ (n - x) *
        (1 + C ((q : ℤ) - 1) * X) ^ (x - j) =
        (1 + C ((q : ℤ) - 1) * X) ^ (n - j) := by
      rw [← pow_add, show (n - x) + (x - j) = n - j by omega]
    calc
      (1 + C ((q : ℤ) - 1) * X) ^ (n - x) *
          ((-(C (q : ℤ) * X)) ^ j * (1 + C ((q : ℤ) - 1) * X) ^ (x - j) *
            (Nat.choose x j : Polynomial ℤ))
        = ((1 + C ((q : ℤ) - 1) * X) ^ (n - x) *
            (1 + C ((q : ℤ) - 1) * X) ^ (x - j)) *
            (-(C (q : ℤ) * X)) ^ j * (Nat.choose x j : Polynomial ℤ) := by ring
      _ = (1 + C ((q : ℤ) - 1) * X) ^ (n - j) *
            C ((-q : ℤ) ^ j * (Nat.choose x j : ℤ)) * X ^ j := by
          rw [hpow, ← C_eq_natCast, show -(C (q : ℤ) * X) = C (-q : ℤ) * X by simp,
            mul_pow, ← C_pow]
          conv_rhs => rw [C_mul]
          ring
  rw [hgen, finsetSum_coeff]
  have hsub1 : Finset.range (min x k + 1) ⊆ Finset.range (x + 1) :=
    Finset.range_subset_range.mpr (Nat.add_le_add_right (min_le_left x k) 1)
  have hsub2 : Finset.range (min x k + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_subset_range.mpr (Nat.add_le_add_right (min_le_right x k) 1)
  rw [← Finset.sum_subset hsub1 ?_, ← Finset.sum_subset hsub2 ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hj
    have hjx : j ≤ x := hj.1
    have hjk : j ≤ k := hj.2
    rw [coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h ↦ (h hjk).elim), coeff_mul_C]
    have hpow_coeff : ((1 + C ((q : ℤ) - 1) * X) ^ (n - j)).coeff (k - j) =
        ((q : ℤ) - 1) ^ (k - j) * ((n - j).choose (k - j) : ℤ) := by
      rw [add_comm 1 (C ((q : ℤ) - 1) * X), add_pow, finsetSum_coeff]
      have hterm : ∑ m ∈ Finset.range (n - j + 1),
          ((C ((q : ℤ) - 1) * X) ^ m * 1 ^ (n - j - m) *
            ((n - j).choose m : ℤ[X])).coeff (k - j) =
          ∑ m ∈ Finset.range (n - j + 1),
            (if m = k - j then ((q : ℤ) - 1) ^ (k - j) * ((n - j).choose (k - j) : ℤ)
              else 0) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [one_pow, mul_one, mul_pow, ← C_pow, ← map_natCast C ((n - j).choose m),
          mul_assoc, mul_comm (X ^ m), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
        rcases eq_or_ne m (k - j) with rfl | hm
        · simp
        · simp [hm, Ne.symm hm]
      rw [hterm, Finset.sum_ite_eq']
      split_ifs with hkj
      · rfl
      · have hlt : n - j < k - j := by rw [Finset.mem_range] at hkj; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    rw [hpow_coeff, ← Ring.choose_natCast (R := ℤ) (n - j) (k - j),
      ← Ring.choose_natCast (R := ℤ) x j, Nat.cast_sub (hjx.trans hx)]
    ring
  · intro j hjk hjmin
    rw [Finset.mem_range] at hjk
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff, not_and] at hjmin
    have hxj : x < j := by omega
    have hch : Ring.choose (x : ℤ) j = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hxj, Nat.cast_zero]
    simp [hch]
  · intro j hjx hjmin
    rw [Finset.mem_range] at hjx
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff, not_and] at hjmin
    have hkj : ¬ j ≤ k := by omega
    rw [coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]

/-! ### Jacobi Polynomial Evaluation -/

/-- Evaluation of the Jacobi polynomial `P_n^{(α, β)}(x)` over a commutative `ℚ`-algebra `R`. -/
noncomputable def jacobiEval {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (α β x : R) : R :=
  ∑ j ∈ Finset.range (n + 1),
    Ring.choose ((n : R) + α) (n - j) * Ring.choose ((n : R) + β) j *
      ((x - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j *
      ((x + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j)

/-- Definitional expansion of `jacobiEval` as a finite binomial sum. -/
theorem jacobiEval_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (α β x : R) :
    jacobiEval n α β x = ∑ j ∈ Finset.range (n + 1),
      Ring.choose ((n : R) + α) (n - j) * Ring.choose ((n : R) + β) j *
        ((x - 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ j *
        ((x + 1) * algebraMap ℚ R (2 : ℚ)⁻¹) ^ (n - j) := by
  rfl

/-- The degree-zero Jacobi evaluation equals `1`. -/
@[simp]
theorem jacobiEval_zero {R : Type*} [CommRing R] [Algebra ℚ R] (α β x : R) :
    jacobiEval 0 α β x = 1 := by
  rw [jacobiEval_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, zero_add, Nat.sub_self, Ring.choose_zero_right, pow_zero, mul_one]

/-- `jacobiEval` commutes with ring homomorphisms between commutative `ℚ`-algebras. -/
theorem jacobiEval_map {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) (α β x : R) :
    f (jacobiEval n α β x) = jacobiEval n (f α) (f β) (f x) := by
  rw [jacobiEval_def, jacobiEval_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_add, map_one]
  rw [RingHom.map_rat_algebraMap, Ring.map_choose, Ring.map_choose, map_add, map_add, map_natCast]

/-! ### Binary Krawtchouk Polynomials -/

private theorem descPochhammer_eval_eq_factorial_mul_choose {R : Type*} [CommRing R]
    [BinomialRing R] (j : ℕ) (x : R) :
    (descPochhammer R j).eval x = (j.factorial : R) * Ring.choose x j := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← eval₂_smulOneHom_eq_smeval (R := ℤ) (S := R),
    ← descPochhammer_map (RingHom.smulOneHom : ℤ →+* R) j, eval_map]

private theorem binaryKrawtchouk_lead_isUnit {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    IsUnit ((-2 : R) ^ n * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) := by
  have hq : IsUnit ((-2 : ℚ) ^ n * (Nat.factorial n : ℚ)⁻¹) := by
    refine IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero n (by norm_num)) ?_)
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  simpa only [map_mul, map_pow, map_neg, map_ofNat] using hq.map (algebraMap ℚ R)

/-- The binary Krawtchouk polynomial `K_n^{(t)}(x)` of degree `n` with parameter `t` over a
commutative `ℚ`-algebra `R`. -/
noncomputable def binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) : R[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
      algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j

/-- Definitional expansion of `binaryKrawtchouk` in the falling Pochhammer basis. -/
theorem binaryKrawtchouk_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (t : R) :
    binaryKrawtchouk n t = ∑ j ∈ Finset.range (n + 1),
      C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j := by
  rfl

/-- The degree-zero binary Krawtchouk polynomial is `1`. -/
@[simp]
theorem binaryKrawtchouk_zero {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    binaryKrawtchouk 0 t = 1 := by
  rw [binaryKrawtchouk_def, Finset.range_one, Finset.sum_singleton]
  simp only [pow_zero, Nat.cast_zero, sub_zero, Nat.sub_self, Ring.choose_zero_right, mul_one,
    Nat.factorial_zero, Nat.cast_one, inv_one, map_one, descPochhammer_zero]

/-- Evaluating `binaryKrawtchouk n t` at `x` recovers `krawtchoukEval 2 n t x`. -/
@[simp]
theorem eval_binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (t x : R) :
    (binaryKrawtchouk n t).eval x = krawtchoukEval 2 n t x := by
  rw [binaryKrawtchouk_def, krawtchoukEval_def]
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (eval x (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
    algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j)) = _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_factorial_mul_choose]
  have hfac : algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * (Nat.factorial j : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) j.factorial, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), map_one]
  calc
    (-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * ((Nat.factorial j : R) * Ring.choose x j)
      = (-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
          (algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * (Nat.factorial j : R)) *
          Ring.choose x j := by ring
    _ = (-2 : R) ^ j * (2 - 1 : R) ^ (n - j) *
          Ring.choose (t - (j : R)) (n - j) * Ring.choose x j := by
        rw [hfac, mul_one, show (2 - 1 : R) = 1 by ring, one_pow, mul_one]

/-- `binaryKrawtchouk` commutes with ring homomorphisms between commutative `ℚ`-algebras. -/
theorem binaryKrawtchouk_map {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) (t : R) :
    (binaryKrawtchouk n t).map f = binaryKrawtchouk n (f t) := by
  rw [binaryKrawtchouk_def, binaryKrawtchouk_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, descPochhammer_map]
  congr 1
  rw [map_C]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  rw [RingHom.map_rat_algebraMap, Ring.map_choose, map_sub, map_natCast]

/-- Mapping `binaryKrawtchouk n t` along `algebraMap ℚ R` specializes the parameter to `R`. -/
theorem map_binaryKrawtchouk_ratCast {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (t : ℚ) :
    (binaryKrawtchouk n t).map (algebraMap ℚ R) =
      binaryKrawtchouk n (algebraMap ℚ R t) :=
  binaryKrawtchouk_map (algebraMap ℚ R) n t

/-- Monomial `m`-th coefficient expansion of `binaryKrawtchouk n t` in terms of the falling
Pochhammer coefficients `(descPochhammer ℤ j).coeff m` for `m ≤ j ≤ n`. -/
theorem coeff_binaryKrawtchouk_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (t : R) (m : ℕ) :
    (binaryKrawtchouk n t).coeff m =
      ∑ j ∈ Finset.Ico m (n + 1),
        (-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
          algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * ((descPochhammer ℤ j).coeff m : R) := by
  rw [binaryKrawtchouk_def, finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j).coeff m =
      (-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * ((descPochhammer ℤ j).coeff m : R) := by
    intro j
    rw [coeff_C_mul, ← descPochhammer_map (Int.castRingHom R) j, coeff_map, eq_intCast]
  simp_rw [hterm]
  by_cases hmn : m ≤ n + 1
  · have hsub : Finset.Ico m (n + 1) ⊆ Finset.range (n + 1) := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
    have hjm : j < m := by
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico, not_and_or, not_le] at hnot
      omega
    have hc0 : (descPochhammer ℤ j).coeff m = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rwa [TauCeti.descPochhammer_natDegree]
    rw [hc0, Int.cast_zero, mul_zero]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j < m := by rw [Finset.mem_range] at hj; omega
    have hc0 : (descPochhammer ℤ j).coeff m = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rwa [TauCeti.descPochhammer_natDegree]
    rw [hc0, Int.cast_zero, mul_zero]

private theorem degree_binaryKrawtchouk_eq {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) (t : R) :
    (binaryKrawtchouk n t).degree = (n : WithBot ℕ) := by
  rw [binaryKrawtchouk_def, Finset.sum_range_succ]
  let u : R := (-2 : R) ^ n * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹
  have hu : IsUnit u := binaryKrawtchouk_lead_isUnit (R := R) n
  have htop_mon : (C u * descPochhammer R n).degree = (n : WithBot ℕ) := by
    refine le_antisymm ?_ ?_
    · exact (degree_mul_le _ _).trans_eq
        (by rw [degree_C hu.ne_zero, TauCeti.descPochhammer_degree (R := R) n, zero_add])
    · have hfact : descPochhammer R n = C ((hu.unit⁻¹ : Rˣ) : R) * (C u * descPochhammer R n) := by
        calc
          descPochhammer R n = C ((1 : Rˣ) : R) * descPochhammer R n := by simp
          _ = C (((hu.unit⁻¹ * hu.unit : Rˣ) : R)) * descPochhammer R n := by rw [inv_mul_cancel]
          _ = C ((hu.unit⁻¹ : Rˣ) : R) * (C u * descPochhammer R n) := by
              rw [Units.val_mul, C_mul, mul_assoc, hu.unit_spec]
      calc
        (n : WithBot ℕ) = (descPochhammer R n).degree :=
          (TauCeti.descPochhammer_degree (R := R) n).symm
        _ = (C ((hu.unit⁻¹ : Rˣ) : R) * (C u * descPochhammer R n)).degree := by rw [← hfact]
        _ ≤ (C ((hu.unit⁻¹ : Rˣ) : R)).degree + (C u * descPochhammer R n).degree :=
          degree_mul_le _ _
        _ ≤ 0 + (C u * descPochhammer R n).degree := add_le_add degree_C_le le_rfl
        _ = (C u * descPochhammer R n).degree := zero_add _
  have hlt : (∑ j ∈ Finset.range n,
      C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j).degree <
      (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    calc
      (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
          algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j).degree
        ≤ (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
            algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹)).degree + (descPochhammer R j).degree :=
          degree_mul_le _ _
      _ ≤ 0 + (j : WithBot ℕ) := by
          refine add_le_add degree_C_le ?_
          rw [TauCeti.descPochhammer_degree (R := R) j]
      _ < (n : WithBot ℕ) := by
          rw [zero_add]
          exact WithBot.coe_lt_coe.mpr hjn
  simp only [Nat.sub_self, Ring.choose_zero_right, mul_one]
  exact degree_add_eq_right_of_degree_lt (hlt.trans_eq htop_mon.symm) |>.trans htop_mon

/-- The binary Krawtchouk polynomial `binaryKrawtchouk n t` has degree `n` over any nontrivial
commutative `ℚ`-algebra. -/
@[simp]
theorem natDegree_binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) (t : R) :
    (binaryKrawtchouk n t).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_binaryKrawtchouk_eq n t)

/-- The binary Krawtchouk polynomial `binaryKrawtchouk n t` is nonzero over any nontrivial
commutative `ℚ`-algebra. -/
theorem binaryKrawtchouk_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) (t : R) :
    binaryKrawtchouk n t ≠ 0 := by
  intro h0
  have hdeg := degree_binaryKrawtchouk_eq n t
  rw [h0, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

/-- Leading coefficient of `binaryKrawtchouk n t`. -/
theorem leadingCoeff_binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (n : ℕ) (t : R) :
    (binaryKrawtchouk n t).leadingCoeff =
      (-2 : R) ^ n * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ := by
  rw [leadingCoeff, natDegree_binaryKrawtchouk, binaryKrawtchouk_def, Finset.sum_range_succ,
    coeff_add, Nat.sub_self, Ring.choose_zero_right, mul_one]
  have hlow : (∑ j ∈ Finset.range n,
      C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
        algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j).coeff n = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    calc
      (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
          algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * descPochhammer R j).degree
        ≤ (C ((-2 : R) ^ j * Ring.choose (t - (j : R)) (n - j) *
            algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹)).degree + (descPochhammer R j).degree :=
          degree_mul_le _ _
      _ ≤ 0 + (j : WithBot ℕ) := by
          refine add_le_add degree_C_le ?_
          rw [TauCeti.descPochhammer_degree (R := R) j]
      _ < (n : WithBot ℕ) := by
          rw [zero_add]
          exact WithBot.coe_lt_coe.mpr hjn
  have hdp : (descPochhammer R n).coeff n = 1 := by
    have hm := (TauCeti.monic_descPochhammer (R := R) n).leadingCoeff
    rwa [leadingCoeff, TauCeti.descPochhammer_natDegree (R := R) n] at hm
  rw [hlow, zero_add, coeff_C_mul, hdp, mul_one]

/-- The leading coefficient of `binaryKrawtchouk n t` is a unit in any commutative `ℚ`-algebra. -/
theorem isUnit_leadingCoeff_binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] (n : ℕ) (t : R) :
    IsUnit (binaryKrawtchouk n t).leadingCoeff := by
  rw [leadingCoeff_binaryKrawtchouk]
  exact binaryKrawtchouk_lead_isUnit n

/-- Constant term of `binaryKrawtchouk n t`. -/
@[simp]
theorem coeff_zero_binaryKrawtchouk {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (t : R) :
    (binaryKrawtchouk n t).coeff 0 = Ring.choose t n := by
  rw [coeff_zero_eq_eval_zero, eval_binaryKrawtchouk, krawtchoukEval_def]
  refine (Finset.sum_eq_single_of_mem (0 : ℕ) (Finset.mem_range.mpr (Nat.succ_pos n))
    fun j _ hj0 ↦ ?_).trans ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [Ring.choose_zero_succ, mul_zero]
  · simp [show (2 - 1 : R) = 1 by ring]

private theorem eval_binaryKrawtchouk_self_nat {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (hk : k ≤ n) :
    (binaryKrawtchouk n (n : R)).eval (k : R) = (-1 : R) ^ k := by
  rw [eval_binaryKrawtchouk, krawtchoukEval_def]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset_range.mpr (Nat.add_le_add_right hk 1)
  rw [← Finset.sum_subset hsub ?_]
  · have hbin : (-1 : R) ^ k = (-2 + 1 : R) ^ k := by ring
    rw [hbin, add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj : (n : R) - (j : R) = ((n - j : ℕ) : R) := by
      rw [Nat.cast_sub (hjk.trans hk)]
    rw [hnj, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one,
      Ring.choose_natCast, show (2 - 1 : R) = 1 by ring, one_pow, mul_one, one_pow, mul_one]
  · intro j _ hjk
    have hkj : k < j := by rw [Finset.mem_range] at hjk; omega
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]

/-- At the diagonal specialization `t = n`, `binaryKrawtchouk n (n : ℚ)` is separable over `ℚ`. -/
theorem separable_binaryKrawtchouk_self_rat (n : ℕ) :
    (binaryKrawtchouk n (n : ℚ)).Separable := by
  let f : ℝ[X] := (binaryKrawtchouk n (n : ℚ)).map (algebraMap ℚ ℝ)
  have hf_eq : f = binaryKrawtchouk n (n : ℝ) := by
    simpa [f] using map_binaryKrawtchouk_ratCast (R := ℝ) n (n : ℚ)
  have hf_deg : f.natDegree = n := by rw [hf_eq, natDegree_binaryKrawtchouk]
  have hf_ne : f ≠ 0 := by rw [hf_eq]; exact binaryKrawtchouk_ne_zero n (n : ℝ)
  have hroot : ∀ k ∈ Finset.range n, ∃ r ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), f.eval r = 0 := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hfk : f.eval (k : ℝ) = (-1 : ℝ) ^ k := by
      rw [hf_eq]
      exact eval_binaryKrawtchouk_self_nat n k (by omega)
    have hfk1 : f.eval ((k + 1 : ℕ) : ℝ) = (-1 : ℝ) ^ (k + 1) := by
      rw [hf_eq]
      exact eval_binaryKrawtchouk_self_nat n (k + 1) (by omega)
    have hab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h0 : (0 : ℝ) ∈ Set.Ioo (f.eval ((m + m + 1 : ℕ) : ℝ)) (f.eval ((m + m : ℕ) : ℝ)) := by
        rw [hfk, hfk1]
        simp only [← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_neg_one,
          Set.mem_Ioo]
        constructor <;> norm_num
      exact intermediate_value_Ioo' hab f.continuous.continuousOn h0
    · have h0 : (0 : ℝ) ∈ Set.Ioo (f.eval ((2 * m + 1 : ℕ) : ℝ))
          (f.eval ((2 * m + 1 + 1 : ℕ) : ℝ)) := by
        rw [hfk, hfk1]
        simp only [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, pow_one, mul_one, Set.mem_Ioo]
        constructor <;> norm_num
      exact intermediate_value_Ioo hab f.continuous.continuousOn h0
  choose r hr_mem hr_eval using hroot
  let g : ℕ → ℝ := fun k ↦ if hk : k ∈ Finset.range n then r k hk else 0
  have hinj : Set.InjOn g (Finset.range n) := by
    intro a ha b hb hab
    have ha_mem : g a ∈ Set.Ioo (a : ℝ) ((a + 1 : ℕ) : ℝ) := by
      dsimp only [g]
      split_ifs
      · exact hr_mem a ha
      · exact absurd ha ‹_›
    have hb_mem : g b ∈ Set.Ioo (b : ℝ) ((b + 1 : ℕ) : ℝ) := by
      dsimp only [g]
      split_ifs
      · exact hr_mem b hb
      · exact absurd hb ‹_›
    rw [hab] at ha_mem
    have h1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := ha_mem.1.trans hb_mem.2
    have h2 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := hb_mem.1.trans ha_mem.2
    have h1' : a < b + 1 := by exact_mod_cast h1
    have h2' : b < a + 1 := by exact_mod_cast h2
    omega
  have hsub : (Finset.range n).image g ⊆ f.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def]
    dsimp only [g]
    split_ifs
    · exact hr_eval k hk
  have hcard_le : n ≤ f.roots.toFinset.card := by
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  have hcard_eq : f.roots.card = f.natDegree := by
    have h1 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    have h2 : f.roots.card ≤ f.natDegree := card_roots' f
    omega
  have hnodup : f.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    have h1 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    omega
  have hsplit : f.Splits := splits_iff_card_roots.mpr hcard_eq
  have hf_sep : f.Separable := (nodup_roots_iff_of_splits hf_ne hsplit).mp hnodup
  exact (separable_map (algebraMap ℚ ℝ)).mp hf_sep

/-- The binary Krawtchouk polynomial `K_n^{(t)}(x)` over `ℚ(t)` is separable for every `n`. -/
theorem separable_binaryKrawtchouk_ratFunc (n : ℕ) :
    (binaryKrawtchouk n (RatFunc.X : RatFunc ℚ)).Separable := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [separable_one]
  let Q : (ℚ[X])[X] := binaryKrawtchouk n (Polynomial.X : ℚ[X])
  have hQ_deg : Q.natDegree = n := natDegree_binaryKrawtchouk n Polynomial.X
  obtain ⟨p, q, _, _, hpq⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q)
    le_rfl (natDegree_derivative_le (p := Q)) (Or.inl (hQ_deg ▸ hn))
  let ev : ℚ[X] →+* ℚ := Polynomial.evalRingHom (n : ℚ)
  have hQ_ev : Q.map ev = binaryKrawtchouk n (n : ℚ) := by
    dsimp only [Q]
    rw [binaryKrawtchouk_map ev]
    simp [ev]
  have hQ_ev_deg : (Q.map ev).natDegree = n := by
    rw [hQ_ev, natDegree_binaryKrawtchouk]
  have hdQ_ev : (derivative Q).map ev = derivative (Q.map ev) :=
    (derivative_map (p := Q) (f := ev)).symm
  have hdQ_ev_deg : (derivative (Q.map ev)).natDegree = n - 1 := by
    rw [natDegree_derivative, hQ_ev_deg]
  have hres_ev_ne : ev (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)) ≠ 0 := by
    rw [← resultant_map_map, hdQ_ev, hQ_deg]
    have hres_eq : (Q.map ev).resultant (derivative (Q.map ev)) n (n - 1) =
        (Q.map ev).resultant (derivative (Q.map ev)) := by
      rw [hQ_ev_deg, hdQ_ev_deg]
    rw [hres_eq]
    intro h0
    have hnot := (resultant_eq_zero_iff.mp h0).2
    rw [hQ_ev] at hnot
    exact hnot (separable_binaryKrawtchouk_self_rat n)
  have hres_ne : Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1) ≠ 0 :=
    fun h ↦ hres_ev_ne (by rw [h, map_zero])
  let φ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hQ_rf : Q.map φ = binaryKrawtchouk n (RatFunc.X : RatFunc ℚ) := by
    dsimp only [Q]
    rw [binaryKrawtchouk_map φ, RatFunc.algebraMap_X]
  have hres_rf_ne : φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)) ≠ 0 := by
    intro h
    exact hres_ne (RatFunc.algebraMap_injective ℚ (by simpa [φ] using h))
  rw [separable_def]
  refine ⟨C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ * (p.map φ),
    C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ * (q.map φ), ?_⟩
  have hdQ_rf : (derivative Q).map φ = derivative (Q.map φ) :=
    (derivative_map (p := Q) (f := φ)).symm
  have hpq_map : (Q.map φ) * (p.map φ) + ((derivative Q).map φ) * (q.map φ) =
      C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1))) := by
    have hpq' := congrArg (Polynomial.map φ) hpq
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C] at hpq'
    exact hpq'
  rw [← hQ_rf, ← hdQ_rf]
  calc
    C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ * (p.map φ) * (Q.map φ) +
        C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ * (q.map φ) *
          ((derivative Q).map φ)
      = C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ *
          ((Q.map φ) * (p.map φ) + ((derivative Q).map φ) * (q.map φ)) := by ring
    _ = C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1)))⁻¹ *
          C (φ (Q.resultant (derivative Q) Q.natDegree (Q.natDegree - 1))) := by rw [hpq_map]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hres_rf_ne, map_one]

end Papers.arxiv_2212_07539
