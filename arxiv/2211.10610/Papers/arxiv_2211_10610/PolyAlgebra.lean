/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Pi
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial, Power Series, and Jet Algebra for the Slow Roll Expansion

This file defines the algebraic objects underlying Section 4 of Calin Iuliu Lazaroiu,
*On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`).

## Main declarations

* `binomHalf`: generalized binomial coefficients `a_k = choose (1/2 : ℚ) k`, factorial formula,
  and square-root series identity `(binomialSeries A (1/2 : ℚ)) ^ 2 = 1 + X`.
* `jetWeight`, `IsBihomogeneous`, `hasX0ExponentLt`, `hasX0ExponentLe`, `hasVarsLe`: the
  `ℕ × ℕ` bigrading `(deg, wdeg)` on `MvPolynomial ℕ R` and variable/exponent bounds.
* `jetDeriv`, `opD`, `opDelta`: the jet derivation `T' = ∑ X_{j+1} ∂T/∂X_j`, differential
  operators `D(α) T = X_0 T' - α X_1 T`, and iterated operators `Δ_{n,k}`.
* `hjPoly`, `sqrtJetPoly`, `ratJetPoly`: the Hamilton–Jacobi polynomials `Q_n`, square-root
  jet polynomials `R_n`, and numerator polynomials `S_n = Q_n(1, R_1, ..., R_n)`.
* `fRatFn`, `gRatComp`, `gRatFn`, `vRatFn`, `weightedScale`, `weightedScaleSeq`,
  `betaRatFn`, `rPoly`: rational jet functions, weighted scaling `S_n(κ)`, slow roll rational
  functions `β_j`, and inverse jet polynomials `P_n ∈ ℝ[ε][X_0, ..., X_{n+1}]`.

## Source correspondence

* `single.tex` (`sec:deformed`, eqs. `ak`, `Qrec`, `sqrtder`,
  `vn`, `Sn`, `betadef`, `Pneps`).

## Formalization Notes

* None in these algebraic definitions (`α : ℤ` handles `D(2s-1)` at `s = 0`, integer `zpow` handles
  `u_0^{2n-1}` at `n = 0`, and `2 ≤ k` guards the factorial formula for `a_k`).
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial

/-! ### 1. Generalized binomial coefficients and `(1 + X)^(1/2)` -/

/-- The generalized binomial coefficient `a_k = choose (1/2) k` in `ℚ`. -/
noncomputable def binomHalf (k : ℕ) : ℚ := Ring.choose (1 / 2 : ℚ) k

theorem binomHalf_def (k : ℕ) : binomHalf k = Ring.choose (1 / 2 : ℚ) k := by rfl

@[simp]
theorem binomHalf_zero : binomHalf 0 = 1 := by
  simp [binomHalf]

@[simp]
theorem binomHalf_one : binomHalf 1 = 1 / 2 := by
  simp [binomHalf]

theorem binomHalf_succ (n : ℕ) :
    binomHalf (n + 1) = ((1 / 2 : ℚ) - (n : ℚ)) / (n + 1 : ℚ) * binomHalf n := by
  have h1 : Ring.choose (1 / 2 : ℚ) (n + 1) * ((n + 1 : ℕ) : ℚ) =
      Ring.choose (1 / 2 : ℚ) n * ((1 / 2 : ℚ) - (n : ℕ)) := by
    have hf : ((n.factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply mul_left_cancel₀ hf
    calc ((n.factorial : ℕ) : ℚ) *
          (Ring.choose (1 / 2 : ℚ) (n + 1) * ((n + 1 : ℕ) : ℚ))
        = (((n + 1).factorial : ℕ) : ℚ) * Ring.choose (1 / 2 : ℚ) (n + 1) := by
          conv_rhs => rw [Nat.factorial_succ]
          push_cast; ring
      _ = (descPochhammer ℤ (n + 1)).smeval (1 / 2 : ℚ) := by
          rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      _ = (descPochhammer ℤ n).smeval (1 / 2 : ℚ) * ((1 / 2 : ℚ) - ((n : ℕ) : ℚ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, npow_one,
            npow_zero, zsmul_one, Int.cast_natCast]
      _ = ((n.factorial : ℕ) : ℚ) *
            (Ring.choose (1 / 2 : ℚ) n * ((1 / 2 : ℚ) - (n : ℕ))) := by
          rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]; ring
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  calc binomHalf (n + 1)
      = Ring.choose (1 / 2 : ℚ) (n + 1) := by rw [binomHalf_def]
    _ = Ring.choose (1 / 2 : ℚ) n * ((1 / 2 : ℚ) - (n : ℕ)) / ((n + 1 : ℕ) : ℚ) :=
        eq_div_of_mul_eq hne h1
    _ = ((1 / 2 : ℚ) - (n : ℚ)) / (n + 1 : ℚ) * binomHalf n := by
        push_cast [binomHalf]; ring

@[simp]
theorem binomHalf_two : binomHalf 2 = -1 / 8 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, binomHalf_succ, binomHalf_one]
  norm_num

@[simp]
theorem binomHalf_three : binomHalf 3 = 1 / 16 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, binomHalf_succ, binomHalf_two]
  norm_num

@[simp]
theorem binomHalf_four : binomHalf 4 = -5 / 128 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, binomHalf_succ, binomHalf_three]
  norm_num

/-- Factorial formula `a_k = (-1)^(k - 1) * (2k - 3)! / (2^(2k - 2) * k! * (k - 2)!)`
for `k ≥ 2`. -/
theorem binomHalf_factorial_formula {k : ℕ} (hk : 2 ≤ k) :
    binomHalf k = (-1 : ℚ) ^ (k - 1) * ((2 * k - 3).factorial : ℚ) /
      (2 ^ (2 * k - 2) * (k.factorial : ℚ) * ((k - 2).factorial : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    norm_num [binomHalf_two]
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := by omega
    have ih' := ih hm2
    have hsucc : binomHalf (m + 3) =
        ((1 / 2 : ℚ) - (m + 2 : ℚ)) / (m + 3 : ℚ) * binomHalf (m + 2) := by
      rw [binomHalf_succ (m + 2)]; push_cast; ring
    rw [hsucc, ih']
    have hodd : 2 * (m + 3) - 3 = (2 * m + 2) + 1 := by omega
    have heven : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    have hpow1 : 2 * (m + 3) - 2 = (2 * (m + 2) - 2) + 2 := by omega
    have hsub1 : (m + 3) - 2 = (m + 2 - 2) + 1 := by omega
    have hsub2 : (m + 3) - 1 = (m + 2 - 1) + 1 := by omega
    rw [hodd, heven, hpow1, hsub1, hsub2]
    have hfac1 : ((2 * m + 2 + 1).factorial : ℚ) =
        ((2 * m + 3 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1).factorial : ℚ) := by
      rw [show 2 * m + 2 + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : (((m + 3).factorial : ℕ) : ℚ) = ((m + 3 : ℕ) : ℚ) * ((m + 2).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac3 : ((((m + 2 - 2 + 1).factorial : ℕ)) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * ((m.factorial : ℕ) : ℚ) := by
      rw [show m + 2 - 2 + 1 = m + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac4 : ((m + 2 - 2).factorial : ℚ) = (m.factorial : ℚ) := by
      rw [show m + 2 - 2 = m by omega]
    rw [hfac1, hfac2, hfac3, hfac4, pow_succ, pow_add]
    have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
    have hmf_ne : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hm2f_ne : ((m + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 2)
    have hm3_ne : (m + 3 : ℚ) ≠ 0 := by positivity
    have hpow_ne : (2 : ℚ) ^ (2 * (m + 2) - 2) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Coefficient extraction for `PowerSeries.binomialSeries A (1 / 2 : ℚ)`. -/
theorem coeff_binomialSeries_half (A : Type*) [Semiring A] [Algebra ℚ A] (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.binomialSeries A (1 / 2 : ℚ)) =
      algebraMap ℚ A (binomHalf k) := by
  rw [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one, binomHalf_def]

/-- `(1 + X) ^ (1 / 2)` squared in `A⟦X⟧` equals `1 + X`. -/
theorem binomialSeries_half_sq (A : Type*) [Ring A] [Algebra ℚ A] :
    (PowerSeries.binomialSeries A (1 / 2 : ℚ)) ^ 2 = 1 + PowerSeries.X := by
  rw [sq, ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one]

/-! ### 2. Bigrading `(deg, wdeg)` on `MvPolynomial ℕ R` and variable bounds -/

/-- The `ℕ × ℕ`-valued bigrading weight sending `X_k` to `(deg(X_k), wdeg(X_k)) = (1, k)`. -/
def jetWeight : ℕ → ℕ × ℕ := fun k ↦ (1, k)

@[simp]
theorem jetWeight_apply (k : ℕ) : jetWeight k = (1, k) := by rfl

/-- Total ordinary degree weight `k ↦ 1`. -/
def jetDegWeight : ℕ → ℕ := fun _ ↦ 1

/-- Order-weighted degree `k ↦ k`. -/
def jetOrdWeight : ℕ → ℕ := id

@[simp]
theorem jetDegWeight_apply (k : ℕ) : jetDegWeight k = 1 := by rfl

@[simp]
theorem jetOrdWeight_apply (k : ℕ) : jetOrdWeight k = k := by rfl

theorem weight_jetWeight (d : ℕ →₀ ℕ) :
    Finsupp.weight jetWeight d =
      (Finsupp.weight jetDegWeight d, Finsupp.weight jetOrdWeight d) := by
  ext <;> simp [Finsupp.weight_apply, Finsupp.sum, jetWeight, Prod.fst_sum, Prod.snd_sum]

/-- A polynomial `p ∈ R[X_0, X_1, ...]` is bihomogeneous of bidegree `(d, w)` if it is
weighted homogeneous of weight `(d, w)` under `k ↦ (1, k)`. -/
def IsBihomogeneous {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (d w : ℕ) : Prop :=
  MvPolynomial.IsWeightedHomogeneous jetWeight p (d, w)

theorem isBihomogeneous_def {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (d w : ℕ) :
    IsBihomogeneous p d w ↔ MvPolynomial.IsWeightedHomogeneous jetWeight p (d, w) := Iff.rfl

theorem isBihomogeneous_iff {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (d w : ℕ) :
    IsBihomogeneous p d w ↔
      MvPolynomial.IsWeightedHomogeneous jetDegWeight p d ∧
        MvPolynomial.IsWeightedHomogeneous jetOrdWeight p w := by
  refine ⟨fun h ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩, fun ⟨hd, hw⟩ s hs ↦ ?_⟩
  · simpa [weight_jetWeight] using congrArg Prod.fst (h hs)
  · simpa [weight_jetWeight] using congrArg Prod.snd (h hs)
  · rw [weight_jetWeight, hd hs, hw hs]

theorem isBihomogeneous_zero {R : Type*} [CommSemiring R] (d w : ℕ) :
    IsBihomogeneous (0 : MvPolynomial ℕ R) d w :=
  MvPolynomial.isWeightedHomogeneous_zero R jetWeight (d, w)

theorem isBihomogeneous_one {R : Type*} [CommSemiring R] :
    IsBihomogeneous (1 : MvPolynomial ℕ R) 0 0 :=
  MvPolynomial.isWeightedHomogeneous_one R jetWeight

theorem isBihomogeneous_C {R : Type*} [CommSemiring R] (r : R) :
    IsBihomogeneous (C r : MvPolynomial ℕ R) 0 0 :=
  MvPolynomial.isWeightedHomogeneous_C jetWeight r

theorem isBihomogeneous_X {R : Type*} [CommSemiring R] (k : ℕ) :
    IsBihomogeneous (X k : MvPolynomial ℕ R) 1 k :=
  MvPolynomial.isWeightedHomogeneous_X R jetWeight k

theorem isBihomogeneous_monomial {R : Type*} [CommSemiring R] (s : ℕ →₀ ℕ) (r : R)
    {d w : ℕ} (hs : Finsupp.weight jetWeight s = (d, w)) :
    IsBihomogeneous (monomial s r) d w :=
  MvPolynomial.isWeightedHomogeneous_monomial jetWeight s r hs

namespace IsBihomogeneous

variable {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {d₁ w₁ d₂ w₂ : ℕ}

theorem add (hp : IsBihomogeneous p d₁ w₁) (hq : IsBihomogeneous q d₁ w₁) :
    IsBihomogeneous (p + q) d₁ w₁ :=
  MvPolynomial.IsWeightedHomogeneous.add hp hq

theorem mul (hp : IsBihomogeneous p d₁ w₁) (hq : IsBihomogeneous q d₂ w₂) :
    IsBihomogeneous (p * q) (d₁ + d₂) (w₁ + w₂) :=
  MvPolynomial.IsWeightedHomogeneous.mul hp hq

theorem C_mul (hp : IsBihomogeneous p d₁ w₁) (r : R) :
    IsBihomogeneous (C r * p) d₁ w₁ :=
  MvPolynomial.IsWeightedHomogeneous.C_mul hp r

theorem pow (hp : IsBihomogeneous p d₁ w₁) (n : ℕ) :
    IsBihomogeneous (p ^ n) (n * d₁) (n * w₁) := by
  rw [isBihomogeneous_def]
  convert MvPolynomial.IsWeightedHomogeneous.pow hp n using 2

theorem sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ R) (d w : ℕ)
    (hf : ∀ i ∈ s, IsBihomogeneous (f i) d w) : IsBihomogeneous (∑ i ∈ s, f i) d w :=
  MvPolynomial.IsWeightedHomogeneous.sum s f (d, w) hf

theorem prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ R) (d w : ι → ℕ)
    (hf : ∀ i ∈ s, IsBihomogeneous (f i) (d i) (w i)) :
    IsBihomogeneous (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∑ i ∈ s, w i) := by
  rw [isBihomogeneous_def]
  convert MvPolynomial.IsWeightedHomogeneous.prod s f (fun i ↦ (d i, w i)) hf using 2 <;>
    simp [Prod.fst_sum, Prod.snd_sum]

theorem sub {S : Type*} [CommRing S] {a b : MvPolynomial ℕ S} {d w : ℕ}
    (ha : IsBihomogeneous a d w) (hb : IsBihomogeneous b d w) :
    IsBihomogeneous (a - b) d w :=
  MvPolynomial.IsWeightedHomogeneous.sub ha hb

theorem neg {S : Type*} [CommRing S] {a : MvPolynomial ℕ S} {d w : ℕ}
    (ha : IsBihomogeneous a d w) : IsBihomogeneous (-a) d w :=
  MvPolynomial.IsWeightedHomogeneous.neg ha

theorem map {S : Type*} [CommSemiring S] (φ : R →+* S) (hp : IsBihomogeneous p d₁ w₁) :
    IsBihomogeneous (MvPolynomial.map φ p) d₁ w₁ := by
  intro s hs
  rw [MvPolynomial.coeff_map] at hs
  exact hp (fun h0 ↦ hs (by simp [h0]))

end IsBihomogeneous

/-- Every constituent monomial of `p` has `X_0`-exponent strictly less than `m`. -/
def hasX0ExponentLt {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (m : ℕ) : Prop :=
  ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → d 0 < m

theorem hasX0ExponentLt_iff {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (m : ℕ) :
    hasX0ExponentLt p m ↔ ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → d 0 < m := Iff.rfl

/-- Every constituent monomial of `p` has `X_0`-exponent at most `m`. -/
def hasX0ExponentLe {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (m : ℕ) : Prop :=
  ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → d 0 ≤ m

theorem hasX0ExponentLe_iff {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (m : ℕ) :
    hasX0ExponentLe p m ↔ ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → d 0 ≤ m := Iff.rfl

/-- Every variable appearing in `p` has index at most `n` (`p ∈ R[X_0, ..., X_n]`). -/
def hasVarsLe {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (n : ℕ) : Prop :=
  ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → ∀ j : ℕ, n < j → d j = 0

theorem hasVarsLe_iff {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (n : ℕ) :
    hasVarsLe p n ↔ ∀ ⦃d : ℕ →₀ ℕ⦄, p.coeff d ≠ 0 → ∀ j : ℕ, n < j → d j = 0 := Iff.rfl

theorem hasX0ExponentLt_zero {R : Type*} [CommSemiring R] (m : ℕ) :
    hasX0ExponentLt (0 : MvPolynomial ℕ R) m := fun _ h ↦ absurd (by simp) h

theorem hasX0ExponentLe_zero {R : Type*} [CommSemiring R] (m : ℕ) :
    hasX0ExponentLe (0 : MvPolynomial ℕ R) m := fun _ h ↦ absurd (by simp) h

theorem hasVarsLe_zero {R : Type*} [CommSemiring R] (n : ℕ) :
    hasVarsLe (0 : MvPolynomial ℕ R) n := fun _ h ↦ absurd (by simp) h

theorem hasVarsLe_C {R : Type*} [CommSemiring R] (r : R) (n : ℕ) :
    hasVarsLe (C r : MvPolynomial ℕ R) n := by
  intro d hd j _
  classical
  rw [coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

theorem hasVarsLe_X {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n) :
    hasVarsLe (X k : MvPolynomial ℕ R) n := by
  intro d hd j hj
  classical
  rw [MvPolynomial.coeff_X] at hd
  split_ifs at hd with h
  · subst h
    rw [Finsupp.single_apply, ite_eq_right]
    exact fun hkj ↦ by omega
  · exact absurd rfl hd

theorem hasVarsLe.mono {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {n m : ℕ}
    (hp : hasVarsLe p n) (hnm : n ≤ m) : hasVarsLe p m :=
  fun _ hd j hj ↦ hp hd j (lt_of_le_of_lt hnm hj)

theorem hasVarsLe.add {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (hq : hasVarsLe q n) : hasVarsLe (p + q) n := by
  intro d hd j hj
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hp0 : p.coeff d = 0
  · exact hq (by rwa [hp0, zero_add] at hd) j hj
  · exact hp hp0 j hj

theorem hasVarsLe.sub {R : Type*} [CommRing R] {p q : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (hq : hasVarsLe q n) : hasVarsLe (p - q) n := by
  intro d hd j hj
  rw [MvPolynomial.coeff_sub] at hd
  by_cases hp0 : p.coeff d = 0
  · exact hq (by simpa [hp0] using hd) j hj
  · exact hp hp0 j hj

theorem hasVarsLe.mul {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (hq : hasVarsLe q n) : hasVarsLe (p * q) n := by
  classical
  intro d hd j hj
  rw [coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have ha : p.coeff a ≠ 0 := left_ne_zero_of_mul hne
  have hb : q.coeff b ≠ 0 := right_ne_zero_of_mul hne
  rw [← Finset.mem_antidiagonal.mp hab, Finsupp.add_apply, hp ha j hj, hq hb j hj, add_zero]

theorem hasVarsLe.C_mul {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (r : R) : hasVarsLe (C r * p) n :=
  (hasVarsLe_C r n).mul hp

theorem hasVarsLe.sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ R) {n : ℕ} (hf : ∀ i ∈ s, hasVarsLe (f i) n) :
    hasVarsLe (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVarsLe_zero n
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem hasVarsLe.prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ R) {n : ℕ} (hf : ∀ i ∈ s, hasVarsLe (f i) n) :
    hasVarsLe (∏ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVarsLe_C (1 : R) n
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem hasVarsLe.vars_subset_range {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) : p.vars ⊆ Finset.range (n + 1) := by
  intro j hj
  rw [Finset.mem_range]
  by_contra! hle
  obtain ⟨d, hd, hdj⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  exact absurd (hp (MvPolynomial.mem_support_iff.mp hd) j (by omega))
    (Finsupp.mem_support_iff.mp hdj)

theorem eval_eq_of_eqOn_le {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) {v w : ℕ → R} (hvw : ∀ j ≤ n, v j = w j) :
    MvPolynomial.eval v p = MvPolynomial.eval w p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := by
    by_contra! hgt
    exact absurd (hp (MvPolynomial.mem_support_iff.mp hd) j hgt) (Finsupp.mem_support_iff.mp hj)
  rw [hvw j hjle]

theorem hasX0ExponentLt.add {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLt p m) (hq : hasX0ExponentLt q m) : hasX0ExponentLt (p + q) m := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hp0 : p.coeff d = 0
  · exact hq (by rwa [hp0, zero_add] at hd)
  · exact hp hp0

theorem hasX0ExponentLe.add {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLe p m) (hq : hasX0ExponentLe q m) : hasX0ExponentLe (p + q) m := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hp0 : p.coeff d = 0
  · exact hq (by rwa [hp0, zero_add] at hd)
  · exact hp hp0

theorem hasX0ExponentLt.C_mul {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {m : ℕ}
    (hp : hasX0ExponentLt p m) (r : R) : hasX0ExponentLt (C r * p) m := by
  intro d hd
  rw [C_mul', coeff_smul] at hd
  exact hp (right_ne_zero_of_smul hd)

theorem hasX0ExponentLt.sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial ℕ R) {m : ℕ} (hf : ∀ i ∈ s, hasX0ExponentLt (f i) m) :
    hasX0ExponentLt (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasX0ExponentLt_zero m
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem hasX0ExponentLt.mul_lt {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {a b : ℕ}
    (hp : hasX0ExponentLe p a) (hq : hasX0ExponentLt q b) :
    hasX0ExponentLt (p * q) (a + b) := by
  classical
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hu := hp (left_ne_zero_of_mul hne)
  have hv := hq (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.mp huv, Finsupp.add_apply]
  omega

theorem hasX0ExponentLe.mul {R : Type*} [CommSemiring R] {p q : MvPolynomial ℕ R} {a b : ℕ}
    (hp : hasX0ExponentLe p a) (hq : hasX0ExponentLe q b) :
    hasX0ExponentLe (p * q) (a + b) := by
  classical
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hu := hp (left_ne_zero_of_mul hne)
  have hv := hq (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.mp huv, Finsupp.add_apply]
  omega

/-! ### 3. Jet derivation `(-)'`, `D(α)`, and `Δ_{n,k}` -/

/-- The jet derivation `T ↦ T' = ∑_j X_{j+1} ∂T/∂X_j` on `MvPolynomial ℕ R`. -/
noncomputable def jetDeriv (R : Type*) [CommRing R] :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun j ↦ MvPolynomial.X (j + 1)

theorem jetDeriv_def (R : Type*) [CommRing R] :
    jetDeriv R = MvPolynomial.mkDerivation R (fun j ↦ MvPolynomial.X (j + 1)) := by rfl

@[simp]
theorem jetDeriv_X (R : Type*) [CommRing R] (j : ℕ) :
    jetDeriv R (X j) = (X (j + 1) : MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation_X R _ j

theorem jetDeriv_C (R : Type*) [CommRing R] (r : R) :
    jetDeriv R (C r) = 0 :=
  MvPolynomial.derivation_C _ _

theorem jetDeriv_eq_sum_pderiv {R : Type*} [CommRing R] {n : ℕ} {p : MvPolynomial ℕ R}
    (hp : hasVarsLe p n) :
    jetDeriv R p = ∑ j ∈ Finset.range (n + 1), X (j + 1) * pderiv j p := by
  have hmem : p ∈ MvPolynomial.supported R (Finset.range (n + 1) : Set ℕ) := by
    rw [MvPolynomial.mem_supported]
    exact fun x hx ↦ by simpa using hp.vars_subset_range hx
  let D : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
    ∑ j ∈ Finset.range (n + 1), (X (j + 1) : MvPolynomial ℕ R) • pderiv j
  have hD_apply : ∀ q : MvPolynomial ℕ R,
      D q = ∑ j ∈ Finset.range (n + 1), X (j + 1) * pderiv j q := by
    intro q
    change (D : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R) q = _
    simp only [D, Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul]
  have hEq : jetDeriv R p = D p := by
    refine MvPolynomial.derivation_eqOn_supported (fun j hj ↦ ?_) hmem
    simp only [Function.comp_apply, jetDeriv_X, hD_apply, pderiv_X]
    have hjlt : j ∈ Finset.range (n + 1) := by simpa using hj
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have h0 : Pi.single (M := fun _ ↦ MvPolynomial ℕ R) k (1 : MvPolynomial ℕ R) j = 0 := by
        classical simp [Ne.symm hkj]
      simp [h0]
    · intro hnot; exact absurd hjlt hnot
  simpa [hD_apply] using hEq

theorem jetDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial ℕ R) :
    jetDeriv S (MvPolynomial.map φ p) = MvPolynomial.map φ (jetDeriv R p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha => simp [ha]

theorem IsBihomogeneous.jetDeriv {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {d w : ℕ}
    (hp : IsBihomogeneous p d w) :
    IsBihomogeneous (Papers.arxiv_2211_10610.jetDeriv R p) d (w + 1) := by
  rw [isBihomogeneous_def] at hp ⊢
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [MvPolynomial.isWeightedHomogeneous_zero]
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | monomial s r hs =>
    rw [← mul_one r, ← MvPolynomial.C_mul_monomial, ← MvPolynomial.smul_eq_C_mul,
      Derivation.map_smul, MvPolynomial.smul_eq_C_mul]
    change MvPolynomial.IsWeightedHomogeneous jetWeight
      (C r * Papers.arxiv_2211_10610.jetDeriv R (monomial s 1)) (d, w + 1)
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ r
    rw [Papers.arxiv_2211_10610.jetDeriv, MvPolynomial.mkDerivation_monomial, one_smul]
    refine MvPolynomial.IsWeightedHomogeneous.sum s.support _ _ fun i hi ↦ ?_
    dsimp only
    rw [smul_eq_mul, ← mul_one (s i : R), ← MvPolynomial.C_mul_monomial, mul_assoc]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ (s i : R)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    have hi_pos : 1 ≤ s i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hweight : Finsupp.weight jetWeight (s - Finsupp.single i 1 + Finsupp.single (i + 1) 1) +
        jetWeight i = Finsupp.weight jetWeight s + jetWeight (i + 1) := by
      calc Finsupp.weight jetWeight (s - Finsupp.single i 1 + Finsupp.single (i + 1) 1) +
            jetWeight i
          = (Finsupp.weight jetWeight (s - Finsupp.single i 1) + jetWeight i) +
              Finsupp.weight jetWeight (Finsupp.single (i + 1) 1) := by
            rw [map_add, Finsupp.weight_single, one_smul, add_right_comm]
        _ = Finsupp.weight jetWeight s + jetWeight (i + 1) := by
            rw [← one_nsmul (jetWeight i), ← Finsupp.weight_single (w := jetWeight) i 1,
              ← map_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi_pos),
              Finsupp.weight_single, one_smul]
    ext
    · have := congrArg Prod.fst hweight
      simpa [hs] using this
    · have := congrArg Prod.snd hweight
      simp only [Prod.snd_add, hs, jetWeight_apply] at this
      omega

theorem hasVarsLe.jetDeriv {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) : hasVarsLe (jetDeriv R p) (n + 1) := by
  rw [jetDeriv_eq_sum_pderiv hp]
  refine hasVarsLe.sum _ _ fun j hj ↦ ?_
  have hjle : j + 1 ≤ n + 1 := Finset.mem_range.mp hj
  refine (hasVarsLe_X hjle).mul ?_
  intro d hd k hk
  rw [coeff_pderiv] at hd
  have hne : p.coeff (d + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul hd
  have := hp hne k (lt_trans (Nat.lt_succ_self n) hk)
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  omega

/-- The weighted differential operator `D(α) T = X_0 T' - α X_1 T` on `MvPolynomial ℕ R`. -/
noncomputable def opD (R : Type*) [CommRing R] (α : ℤ) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R where
  toFun T := X 0 * jetDeriv R T - (α : R) • (X 1 * T)
  map_add' a b := by simp only [map_add, mul_add, smul_add]; ring
  map_smul' r a := by
    simp only [RingHom.id_apply, Algebra.smul_def, algebraMap_eq]
    rw [← MvPolynomial.smul_eq_C_mul, Derivation.map_smul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul]
    ring

theorem opD_apply {R : Type*} [CommRing R] (α : ℤ) (T : MvPolynomial ℕ R) :
    opD R α T = X 0 * jetDeriv R T - (α : R) • (X 1 * T) := by rfl

theorem opD_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (α : ℤ)
    (T : MvPolynomial ℕ R) :
    opD S α (MvPolynomial.map φ T) = MvPolynomial.map φ (opD R α T) := by
  simp only [opD_apply, map_sub, map_mul, map_X, jetDeriv_map, MvPolynomial.smul_eq_C_mul,
    map_intCast]

theorem IsBihomogeneous.opD {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (α : ℤ) :
    IsBihomogeneous (opD R α p) (d + 1) (w + 1) := by
  rw [opD_apply, smul_eq_C_mul]
  refine IsBihomogeneous.sub ?_ ?_
  · rw [add_comm d 1, ← zero_add (w + 1)]
    exact (isBihomogeneous_X 0).mul hp.jetDeriv
  · rw [add_comm d 1, add_comm w 1]
    exact ((isBihomogeneous_X 1).mul hp).C_mul (α : R)

theorem hasVarsLe.opD {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (α : ℤ) : hasVarsLe (opD R α p) (n + 1) := by
  rw [opD_apply, smul_eq_C_mul]
  exact ((hasVarsLe_X (Nat.zero_le (n + 1))).mul hp.jetDeriv).sub
    (((hasVarsLe_X (by omega)).mul (hp.mono (Nat.le_succ n))).C_mul (α : R))

/-- The iterated differential operator `Δ_{n,k}` on `MvPolynomial ℕ R`:
`Δ_{n,0} = id` and `Δ_{n,k+1} = D(2n + k - 1) ∘ Δ_{n,k}`. -/
noncomputable def opDelta (R : Type*) [CommRing R] (n : ℕ) :
    ℕ → MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R
  | 0 => LinearMap.id
  | k + 1 => (opD R (2 * (n : ℤ) + (k : ℤ) - 1)).comp (opDelta R n k)

@[simp]
theorem opDelta_zero (R : Type*) [CommRing R] (n : ℕ) (T : MvPolynomial ℕ R) :
    opDelta R n 0 T = T := by
  rw [opDelta]; rfl

theorem opDelta_succ (R : Type*) [CommRing R] (n k : ℕ) (T : MvPolynomial ℕ R) :
    opDelta R n (k + 1) T = opD R (2 * (n : ℤ) + (k : ℤ) - 1) (opDelta R n k T) := by
  rw [opDelta]; rfl

@[simp]
theorem opDelta_one (R : Type*) [CommRing R] (n : ℕ) (T : MvPolynomial ℕ R) :
    opDelta R n 1 T = opD R (2 * (n : ℤ) - 1) T := by
  rw [opDelta_succ, opDelta_zero]
  simp

theorem opDelta_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n k : ℕ)
    (T : MvPolynomial ℕ R) :
    opDelta S n k (MvPolynomial.map φ T) = MvPolynomial.map φ (opDelta R n k T) := by
  induction k with
  | zero => simp
  | succ k ih => simp [opDelta_succ, ih, opD_map]

theorem IsBihomogeneous.opDelta {R : Type*} [CommRing R] {p : MvPolynomial ℕ R} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (n k : ℕ) :
    IsBihomogeneous (opDelta R n k p) (d + k) (w + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [opDelta_succ, ← add_assoc, ← add_assoc]
    exact ih.opD _

theorem hasVarsLe.opDelta {R : Type*} [CommRing R] {p : MvPolynomial ℕ R}
    {m : ℕ} (hp : hasVarsLe p m) (n k : ℕ) : hasVarsLe (opDelta R n k p) (m + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [opDelta_succ, ← add_assoc]
    exact ih.opD _

/-! ### 4. Composition index finsets, `Q_n`, `R_n`, `S_n` -/

/-- The finite set of weak compositions `s : Fin m → ℕ` summing to `target`. -/
def compTuples (m target : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Iic target).filter fun s ↦ ∑ i, s i = target

@[simp]
theorem mem_compTuples_iff {m target : ℕ} {s : Fin m → ℕ} :
    s ∈ compTuples m target ↔ ∑ i, s i = target := by
  simp only [compTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro hsum i
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = target := hsum

theorem compTuples_apply_le {m target : ℕ} {s : Fin m → ℕ} (hs : s ∈ compTuples m target)
    (i : Fin m) : s i ≤ target := by
  rw [mem_compTuples_iff] at hs
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = target := hs

/-- The finite set of positive compositions `k : Fin l → ℕ` with `1 ≤ k i` and `∑ i, k i = n`. -/
def compPosTuples (l n : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter fun k ↦ ∑ i, k i = n

@[simp]
theorem mem_compPosTuples_iff {l n : ℕ} {k : Fin l → ℕ} :
    k ∈ compPosTuples l n ↔ (∀ i, 1 ≤ k i) ∧ ∑ i, k i = n := by
  simp only [compPosTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  calc k i ≤ ∑ j, k j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = n := h2

/-- The Hamilton–Jacobi polynomials `Q_n ∈ ℚ[X_0, ..., X_n]`. -/
noncomputable def hjPoly : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      C (binomHalf k.1) *
        ∑ s ∈ (compTuples (2 * k.1) (n + 1 - k.1)).attach,
          ∏ i : Fin (2 * k.1),
            have hlt : s.1 i < n + 1 := by
              have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
              have hle := compTuples_apply_le s.2 i
              omega
            opD ℚ (2 * (s.1 i : ℤ) - 1) (hjPoly (s.1 i))

@[simp]
theorem hjPoly_zero : hjPoly 0 = 1 := by rw [hjPoly]

theorem hjPoly_succ (n : ℕ) :
    hjPoly (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        C (binomHalf k) *
          ∑ s ∈ compTuples (2 * k) (n + 1 - k),
            ∏ i : Fin (2 * k), opD ℚ (2 * (s i : ℤ) - 1) (hjPoly (s i)) := by
  conv_lhs => rw [hjPoly]
  rw [← Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    C (binomHalf k) * ∑ s ∈ compTuples (2 * k) (n + 1 - k),
      ∏ i : Fin (2 * k), opD ℚ (2 * (s i : ℤ) - 1) (hjPoly (s i))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.sum_attach (compTuples (2 * k.1) (n + 1 - k.1)) fun s ↦
    ∏ i : Fin (2 * k.1), opD ℚ (2 * (s i : ℤ) - 1) (hjPoly (s i))

theorem hjPoly_one : hjPoly 1 = C (1 / 2 : ℚ) * X 1 ^ 2 := by
  rw [hjPoly_succ 0]
  have h1 : Finset.Icc 1 1 = {1} := rfl
  have hc : compTuples 2 0 = {fun _ ↦ 0} := by
    ext s
    rw [mem_compTuples_iff, Finset.mem_singleton, Fin.sum_univ_two]
    constructor
    · intro hs; funext i; fin_cases i <;> dsimp <;> omega
    · rintro rfl; simp
  rw [h1, Finset.sum_singleton, hc, Finset.sum_singleton, binomHalf_one, Fin.prod_univ_two]
  have hd : opD ℚ (-1) (hjPoly 0) = X 1 := by
    rw [hjPoly_zero, opD_apply, show (1 : MvPolynomial ℕ ℚ) = C 1 from rfl, jetDeriv_C, mul_zero,
      zero_sub, C_1, mul_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg]
  simpa [sq] using congrArg (C (1 / 2 : ℚ) * ·) (congrArg (fun p ↦ p * p) hd)

/-- The square-root jet polynomials `R_n ∈ ℚ[X_0, ..., X_n]`, with `R_0 = 1`. -/
noncomputable def sqrtJetPoly : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 =>
    ∑ l ∈ Finset.Icc 1 (n + 1),
      C (binomHalf l) *
        ∑ k ∈ compPosTuples l (n + 1),
          C (((n + 1).factorial : ℚ) / (∏ i : Fin l, ((k i).factorial : ℚ))) *
            X 0 ^ (n + 1 - l) * ∏ i : Fin l, X (k i)

@[simp]
theorem sqrtJetPoly_zero : sqrtJetPoly 0 = 1 := by rw [sqrtJetPoly]

theorem sqrtJetPoly_succ (n : ℕ) :
    sqrtJetPoly (n + 1) =
      ∑ l ∈ Finset.Icc 1 (n + 1),
        C (binomHalf l) *
          ∑ k ∈ compPosTuples l (n + 1),
            C (((n + 1).factorial : ℚ) / (∏ i : Fin l, ((k i).factorial : ℚ))) *
              X 0 ^ (n + 1 - l) * ∏ i : Fin l, X (k i) := by rw [sqrtJetPoly]

theorem sqrtJetPoly_one : sqrtJetPoly 1 = C (1 / 2 : ℚ) * X 1 := by
  rw [sqrtJetPoly_succ 0]
  have h1 : Finset.Icc 1 1 = {1} := rfl
  have hc : compPosTuples 1 1 = {fun _ ↦ 1} := by
    ext k
    rw [mem_compPosTuples_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hk⟩; funext i; fin_cases i; simpa using hk
    · rintro rfl; simp
  rw [h1, Finset.sum_singleton, hc, Finset.sum_singleton, binomHalf_one]
  simp

/-- The numerator polynomials `S_n(X_0, ..., X_n) = Q_n(1, R_1, ..., R_n)` in `ℚ[X_0, ..., X_n]`.
-/
noncomputable def ratJetPoly (n : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C sqrtJetPoly (hjPoly n)

theorem ratJetPoly_def (n : ℕ) :
    ratJetPoly n = MvPolynomial.eval₂ MvPolynomial.C sqrtJetPoly (hjPoly n) := by rfl

@[simp]
theorem ratJetPoly_zero : ratJetPoly 0 = 1 := by
  rw [ratJetPoly_def, hjPoly_zero, MvPolynomial.eval₂_one]

/-! ### 5. Rational jet functions, weighted scaling, slow-roll `β_j`, and `P_n` -/

/-- The `n`-th truncation `τ_n : ℝ^ℕ → ℝ^{n+1}` of an infinite jet sequence. -/
def truncJet (n : ℕ) (w : ℕ → ℝ) : Fin (n + 1) → ℝ := fun i ↦ w i

@[simp]
theorem truncJet_apply (n : ℕ) (w : ℕ → ℝ) (i : Fin (n + 1)) :
    truncJet n w i = w i := by rfl

/-- Zero-extension of a finite `(n+1)`-jet to `ℕ → ℝ`. -/
def liftJet {n : ℕ} (w : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun i ↦ if h : i ≤ n then w ⟨i, Nat.lt_succ_of_le h⟩ else 0

@[simp]
theorem liftJet_of_le {n : ℕ} (w : Fin (n + 1) → ℝ) {i : ℕ} (hi : i ≤ n) :
    liftJet w i = w ⟨i, Nat.lt_succ_of_le hi⟩ := by
  rw [liftJet, dite_eq_left hi]

@[simp]
theorem liftJet_of_gt {n : ℕ} (w : Fin (n + 1) → ℝ) {i : ℕ} (hi : n < i) :
    liftJet w i = 0 := by
  rw [liftJet, dite_eq_right (Nat.not_le_of_gt hi)]

@[simp]
theorem truncJet_liftJet {n : ℕ} (w : Fin (n + 1) → ℝ) :
    truncJet n (liftJet w) = w := by
  ext i
  simp [Nat.lt_succ_iff.mp i.2]

/-- The rational function `f_n(w_0, ..., w_n) = M₀^{2n} Q_n(w_0, ..., w_n) / w_0^{2n - 1}`. -/
noncomputable def fRatFn (M₀ : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  M₀ ^ (2 * n) *
    (MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) /
      w 0 ^ ((2 : ℤ) * n - 1))

theorem fRatFn_def (M₀ : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    fRatFn M₀ n w =
      M₀ ^ (2 * n) *
        (MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly n)) /
          w 0 ^ ((2 : ℤ) * n - 1)) := by rfl

@[simp]
theorem fRatFn_zero (M₀ : ℝ) (w : ℕ → ℝ) : fRatFn M₀ 0 w = w 0 := by
  rw [fRatFn_def]
  simp

/-- The `k`-th component `g_n^k(w) = R_k(w_0, ..., w_k) / w_0^k`. -/
noncomputable def gRatComp (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (sqrtJetPoly k)) / w 0 ^ k

theorem gRatComp_def (k : ℕ) (w : ℕ → ℝ) :
    gRatComp k w =
      MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (sqrtJetPoly k)) / w 0 ^ k := by rfl

@[simp]
theorem gRatComp_zero (w : ℕ → ℝ) : gRatComp 0 w = 1 := by
  simp [gRatComp]

/-- The rational map `g_n : ℝ_0^{n+1} → ℝ^{n+1}` with components `g_n^k = R_k / w_0^k`. -/
noncomputable def gRatFn (n : ℕ) (w : ℕ → ℝ) (k : Fin (n + 1)) : ℝ := gRatComp k.1 w

@[simp]
theorem gRatFn_apply (n : ℕ) (w : ℕ → ℝ) (k : Fin (n + 1)) :
    gRatFn n w k = gRatComp k.1 w := by rfl

/-- The universal rational function `v_n(X_0, ..., X_n) = S_n(X_0, ..., X_n) / X_0^{2n}`. -/
noncomputable def vRatFn (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (ratJetPoly n)) / w 0 ^ (2 * n)

theorem vRatFn_def (n : ℕ) (w : ℕ → ℝ) :
    vRatFn n w =
      MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (ratJetPoly n)) / w 0 ^ (2 * n) := by
  rfl

@[simp]
theorem vRatFn_zero (w : ℕ → ℝ) : vRatFn 0 w = 1 := by
  simp [vRatFn]

/-- The weighted scaling operator `S_n(κ)(w_0, ..., w_n) = (w_0, κ w_1, ..., κ^n w_n)` as an
`ℝ`-linear map on `Fin (n + 1) → ℝ`. -/
def weightedScale (κ : ℝ) (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun w j := κ ^ (j : ℕ) * w j
  map_add' _ _ := funext fun j ↦ by simp [mul_add]
  map_smul' r _ := funext fun j ↦ by simp [smul_eq_mul]; ring

@[simp]
theorem weightedScale_apply (κ : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    weightedScale κ n w j = κ ^ (j : ℕ) * w j := by rfl

/-- The weighted scaling operator `S(κ)(w)_j = κ^j w_j` on infinite sequences `ℕ → ℝ`. -/
def weightedScaleSeq (κ : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun w j := κ ^ j * w j
  map_add' _ _ := funext fun j ↦ by simp [mul_add]
  map_smul' r _ := funext fun j ↦ by simp [smul_eq_mul]; ring

@[simp]
theorem weightedScaleSeq_apply (κ : ℝ) (w : ℕ → ℝ) (j : ℕ) :
    weightedScaleSeq κ w j = κ ^ j * w j := by rfl

/-- The slow-roll rational functions `β_j` at rescaled Planck mass `M₀`:
`β_0(w) = M₀² w_1² / w_0²`, and `β_j(w) = M₀^{2j} w_1^{j-1} w_{j+1} / w_0^j` for `j ≥ 1`. -/
noncomputable def betaRatFn (M₀ : ℝ) (j : ℕ) (w : ℕ → ℝ) : ℝ :=
  match j with
  | 0 => M₀ ^ 2 * (w 1 ^ 2 / w 0 ^ 2)
  | k + 1 => M₀ ^ (2 * (k + 1)) * (w 1 ^ k * w (k + 2) / w 0 ^ (k + 1))

@[simp]
theorem betaRatFn_zero (M₀ : ℝ) (w : ℕ → ℝ) :
    betaRatFn M₀ 0 w = M₀ ^ 2 * (w 1 ^ 2 / w 0 ^ 2) := by rfl

@[simp]
theorem betaRatFn_succ (M₀ : ℝ) (k : ℕ) (w : ℕ → ℝ) :
    betaRatFn M₀ (k + 1) w = M₀ ^ (2 * (k + 1)) * (w 1 ^ k * w (k + 2) / w 0 ^ (k + 1)) := by rfl

theorem betaRatFn_one (M₀ : ℝ) (w : ℕ → ℝ) :
    betaRatFn M₀ 1 w = M₀ ^ 2 * (w 2 / w 0) := by
  simp [betaRatFn_succ]

/-- The inverse jet polynomial `P_n ∈ ℝ[ε][X_0, ..., X_{n+1}]`:
`P_n = (M₀² / 2) ∑_{k+l=n} (n! / (k! l!)) (X_k X_l - ε² M₀² X_{k+1} X_{l+1})`. -/
noncomputable def rPoly (M₀ : ℝ) (n : ℕ) : MvPolynomial ℕ (Polynomial ℝ) :=
  let c : Polynomial ℝ := Polynomial.C ((1 / 2 : ℝ) * M₀ ^ 2)
  let epsTerm : Polynomial ℝ := Polynomial.C (M₀ ^ 2) * Polynomial.X ^ 2
  C c * ∑ kl ∈ Finset.antidiagonal n,
    C (Polynomial.C ((n.factorial : ℝ) / ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)))) *
      (X kl.1 * X kl.2 - C epsTerm * (X (kl.1 + 1) * X (kl.2 + 1)))

theorem rPoly_def (M₀ : ℝ) (n : ℕ) :
    rPoly M₀ n =
      C (Polynomial.C ((1 / 2 : ℝ) * M₀ ^ 2)) * ∑ kl ∈ Finset.antidiagonal n,
        C (Polynomial.C ((n.factorial : ℝ) / ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)))) *
          (X kl.1 * X kl.2 - C (Polynomial.C (M₀ ^ 2) * Polynomial.X ^ 2) *
            (X (kl.1 + 1) * X (kl.2 + 1))) := by rfl

theorem hasVarsLe_rPoly (M₀ : ℝ) (n : ℕ) : hasVarsLe (rPoly M₀ n) (n + 1) := by
  refine (hasVarsLe_C _ _).mul (hasVarsLe.sum _ _ fun kl hkl ↦ ?_)
  have hsum := Finset.mem_antidiagonal.mp hkl
  refine (hasVarsLe_C _ _).mul (hasVarsLe.sub ?_ ?_)
  · exact (hasVarsLe_X (by omega)).mul (hasVarsLe_X (by omega))
  · exact (hasVarsLe_C _ _).mul ((hasVarsLe_X (by omega)).mul (hasVarsLe_X (by omega)))

end Papers.arxiv_2211_10610
