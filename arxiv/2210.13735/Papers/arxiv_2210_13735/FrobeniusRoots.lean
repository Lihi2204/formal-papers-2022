module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, Max Wenqiang Xu, "A
   polynomial with a root mod $p$ for every $p$ has a real root", arXiv:2210.13735,
   https://arxiv.org/abs/2210.13735. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.SplittingField
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.Polynomial.FactorDegrees

/-!
# Reduction of Rational Polynomials Modulo $p$ and Frobenius Fixed-Root Counts

This module develops $p$-integral modulo-$p$ reduction for polynomials in $\mathbb{Q}[X]$ and proves
the Dedekind--Frobenius fixed-root identity relating the number of roots of $f \bmod p$ to the
number of roots of $f$ in its splitting field (or in $\mathbb{C}$) fixed by the Frobenius
automorphism at $p$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.13735».IsPIntegral`, `modPRat`, `modPPoly`: $p$-integrality and modulo-$p$
  reduction of rationals and polynomials in $\mathbb{Q}[X]$, with `eventually_isPIntegral`.
* `Papers.«arxiv-2210.13735».HasRootMod`, `modRootCount`, `modRootMultCount`: solvability and
  root-counting invariants of $f \bmod p$, with multiplicative, product, and integer-evaluation
  equivalences.
* `Papers.«arxiv-2210.13735».frobFixedRootCount`: conjugation-invariant fixed-root count on
  `ConjClasses (K ≃ₐ[ℚ] K)`.
* `Papers.«arxiv-2210.13735».modRootCount_map_intCast_eq_fixedPoints_of_monic` and
  `Papers.«arxiv-2210.13735».modRootCount_eq_fixedPoints_of_isPIntegral`: Frobenius root-count
  formulas for monic integer polynomials and $p$-integral rational polynomials.
* `Papers.«arxiv-2210.13735».lemmaGaloisCounterexamplePoly` and
  `Papers.«arxiv-2210.13735».counterexample_lemma_galois_leadingCoeff_dvd`: counterexample
  $2 X^2 + X + 1 \in \mathbb{Q}[X]$ at $p = 2$ showing the necessity of $p \nmid \mathrm{lc}(f)$.

## Source correspondence

* Lemma 2.2 (`arXiv:2210.13735v2`, Section 2): formalized as
  `modRootCount_map_intCast_eq_fixedPoints_of_monic`, `modRootCount_eq_fixedPoints_of_isPIntegral`,
  and `modRootCount_eq_frobFixedRootCount_of_mem_frobeniusPrimeSet`.
* Conjugation invariance remark (`arXiv:2210.13735v2`, Section 2): formalized as
  `ncard_fixedRootSet_of_isConj`, `frobFixedRootCount`, and `ncard_complex_fixedRootSet_eq`.

## Formalization notes

* Lemma 2.2 in `arXiv:2210.13735v2` states the Frobenius root-count identity for $f \in
  \mathbb{Q}[X]$
  and any prime $p$ not dividing the discriminant, leading coefficient, or coefficient denominators
  of $f$. As a boundary witness for the leading-coefficient hypothesis, for
  $f(X) = 2 X^2 + X + 1 \in \mathbb{Z}[X]$ at $p = 2$, $\mathrm{disc}(f) = -7$ is odd and $2$ is
  unramified and splits completely in $K = \mathbb{Q}(\sqrt{-7})$, so every Frobenius automorphism
  at $2$ is the identity and fixes $2$ roots in $K$, whereas $f(X) \equiv X + 1 \pmod{2}$ has only
  $1$ root in $\mathbb{F}_2$ (`counterexample_lemma_galois_leadingCoeff_dvd`).
-/

public section

namespace Papers.arxiv_2210_13735

open Polynomial Filter
open scoped NumberField

/-! ### 1. Canonical $p$-integral reduction of $\mathbb{Q}[X]$ modulo $p$ -/

/-- A polynomial $f \in \mathbb{Q}[X]$ is $p$-integral if $p$ divides none of the reduced
denominators of its coefficients. -/
@[expose]
def IsPIntegral (f : Polynomial ℚ) (p : ℕ) : Prop :=
  ∀ n : ℕ, ¬ p ∣ (f.coeff n).den

theorem isPIntegral_def (f : Polynomial ℚ) (p : ℕ) :
    IsPIntegral f p = ∀ n : ℕ, ¬ p ∣ (f.coeff n).den := rfl

/-- Coefficientwise characterization of `IsPIntegral`. -/
@[grind =]
theorem isPIntegral_iff {f : Polynomial ℚ} {p : ℕ} :
    IsPIntegral f p ↔ ∀ n : ℕ, ¬ p ∣ (f.coeff n).den := Iff.rfl

@[simp]
theorem isPIntegral_zero (p : ℕ) [Fact p.Prime] : IsPIntegral 0 p :=
  fun _ ↦ by simpa using (Fact.out : p.Prime).not_dvd_one

@[simp]
theorem isPIntegral_one (p : ℕ) [Fact p.Prime] : IsPIntegral 1 p := fun n ↦ by
  rw [coeff_one]; split_ifs <;> simpa using (Fact.out : p.Prime).not_dvd_one

@[simp]
theorem isPIntegral_X (p : ℕ) [Fact p.Prime] : IsPIntegral X p := fun n ↦ by
  rw [coeff_X]; split_ifs <;> simpa using (Fact.out : p.Prime).not_dvd_one

/-- A constant rational polynomial `C q` is $p$-integral when `p ≠ 1` and `p ∤ q.den`. -/
theorem isPIntegral_C {q : ℚ} {p : ℕ} (hp : p ≠ 1) (hq : ¬ p ∣ q.den) :
    IsPIntegral (C q) p := fun n ↦ by
  rw [coeff_C]
  split_ifs
  · exact hq
  · simpa [Nat.dvd_one] using hp

/-- Sums of $p$-integral polynomials are $p$-integral at any prime $p$. -/
theorem isPIntegral_add {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) : IsPIntegral (f + g) p :=
  fun n hdvd ↦ hp.not_dvd_mul (hf n) (hg n) ((coeff_add f g n ▸ hdvd).trans (Rat.add_den_dvd _ _))

@[simp]
theorem isPIntegral_neg {f : Polynomial ℚ} {p : ℕ} :
    IsPIntegral (-f) p ↔ IsPIntegral f p := by simp [isPIntegral_iff]

/-- Differences of $p$-integral polynomials are $p$-integral at any prime $p$. -/
theorem isPIntegral_sub {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) : IsPIntegral (f - g) p := by
  simpa [sub_eq_add_neg] using isPIntegral_add hp hf (isPIntegral_neg.mpr hg)

private lemma not_dvd_sum_den {ι : Type*} (s : Finset ι) (F : ι → ℚ) {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ¬ p ∣ (F i).den) : ¬ p ∣ (∑ i ∈ s, F i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact fun hdvd ↦ hp.not_dvd_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) (hdvd.trans (Rat.add_den_dvd _ _))

/-- Products of $p$-integral polynomials are $p$-integral at any prime $p$. -/
theorem isPIntegral_mul {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) : IsPIntegral (f * g) p := fun n ↦ by
  rw [coeff_mul]
  exact not_dvd_sum_den _ _ hp fun ij _ hdvd ↦
    hp.not_dvd_mul (hf ij.1) (hg ij.2) (hdvd.trans (Rat.mul_den_dvd _ _))

/-- Powers of a $p$-integral polynomial are $p$-integral at any prime $p$. -/
theorem isPIntegral_pow {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (k : ℕ) : IsPIntegral (f ^ k) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => exact isPIntegral_one p
  | succ k ih => exact pow_succ f k ▸ isPIntegral_mul hp ih hf

/-- Finite products of $p$-integral polynomials are $p$-integral at any prime $p$. -/
theorem isPIntegral_prod {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℚ) {p : ℕ}
    (hp : p.Prime) (hF : ∀ i ∈ s, IsPIntegral (F i) p) : IsPIntegral (∏ i ∈ s, F i) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => exact isPIntegral_one p
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPIntegral_mul hp (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

@[simp]
theorem isPIntegral_map_intCast (g : Polynomial ℤ) (p : ℕ) [Fact p.Prime] :
    IsPIntegral (g.map (Int.castRingHom ℚ)) p :=
  fun _ ↦ by simpa using (Fact.out : p.Prime).not_dvd_one

/-- Explicit-prime form of `isPIntegral_map_intCast`. -/
theorem isPIntegral_map_intCast_of_prime {g : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    IsPIntegral (g.map (Int.castRingHom ℚ)) p :=
  fun _ ↦ by simpa using hp.not_dvd_one

/-- Every rational polynomial is $p$-integral for all sufficiently large primes $p$. -/
theorem eventually_isPIntegral (f : Polynomial ℚ) :
    ∀ᶠ p in atTop, p.Prime → IsPIntegral f p := by
  refine eventually_atTop.mpr ⟨(∑ n ∈ f.support, (f.coeff n).den) + 2, fun p hp hprime n ↦ ?_⟩
  by_cases hn : n ∈ f.support
  · have hle := Finset.single_le_sum (f := fun m ↦ (f.coeff m).den) (fun _ _ ↦ Nat.zero_le _) hn
    exact fun hdvd ↦ absurd (Nat.le_of_dvd (f.coeff n).den_pos hdvd) (by omega)
  · rw [notMem_support_iff.mp hn]; simpa using hprime.not_dvd_one

/-- Canonical modulo-$p$ reduction of a rational number $q$, mapping $a / b$ to $a \cdot b^{-1}$ in
`ZMod p`. -/
@[expose]
def modPRat (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

theorem modPRat_def (p : ℕ) (q : ℚ) : modPRat p q = (q.num : ZMod p) * (q.den : ZMod p)⁻¹ := rfl

@[simp] theorem modPRat_zero (p : ℕ) : modPRat p 0 = 0 := by simp [modPRat]
@[simp] theorem modPRat_one (p : ℕ) : modPRat p 1 = 1 := by simp [modPRat]
@[simp] theorem modPRat_intCast (p : ℕ) (z : ℤ) : modPRat p (z : ℚ) = (z : ZMod p) := by
  simp [modPRat]
@[simp] theorem modPRat_natCast (p : ℕ) (n : ℕ) : modPRat p (n : ℚ) = (n : ZMod p) := by
  simp [modPRat]
@[simp] theorem modPRat_neg (p : ℕ) (q : ℚ) : modPRat p (-q) = -modPRat p q := by simp [modPRat]

private lemma natCast_den_ne_zero {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : (q.den : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

private lemma natCast_den_mul_modPRat {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : ¬ p ∣ q.den) :
    (q.den : ZMod p) * modPRat p q = (q.num : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [modPRat_def, mul_comm, mul_assoc, inv_mul_cancel₀ (natCast_den_ne_zero hq), mul_one]

/-- Modulo-$p$ reduction of rationals is additive on $p$-integral rationals. -/
theorem modPRat_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den) :
    modPRat p (q₁ + q₂) = modPRat p q₁ + modPRat p q₂ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hq₁₂ : ¬ p ∣ (q₁ + q₂).den :=
    fun hdvd ↦ hp.not_dvd_mul hq₁ hq₂ (hdvd.trans (Rat.add_den_dvd q₁ q₂))
  have hid : ((q₁ + q₂).num : ℤ) * q₁.den * q₂.den =
      (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
    have hrat : (((q₁ + q₂).num : ℚ) / (q₁ + q₂).den) =
        (q₁.num : ℚ) / q₁.den + (q₂.num : ℚ) / q₂.den := by simp [Rat.num_div_den]
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd12 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)] at hrat
    exact_mod_cast (by linear_combination hrat :
      ((q₁ + q₂).num : ℚ) * q₁.den * q₂.den =
        (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den)
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (natCast_den_ne_zero hq₁₂) (natCast_den_ne_zero hq₁)) (natCast_den_ne_zero hq₂))
  have hid' : ((q₁ + q₂).num : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) =
      ((q₁.num : ZMod p) * (q₂.den : ZMod p) + (q₂.num : ZMod p) * (q₁.den : ZMod p)) *
        ((q₁ + q₂).den : ZMod p) := by simpa using congrArg (Int.cast : ℤ → ZMod p) hid
  calc
    ((q₁ + q₂).den : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) * modPRat p (q₁ + q₂)
        = (((q₁ + q₂).den : ZMod p) * modPRat p (q₁ + q₂)) * (q₁.den : ZMod p) *
            (q₂.den : ZMod p) := by ring
    _ = (((q₁.den : ZMod p) * modPRat p q₁) * (q₂.den : ZMod p) +
          ((q₂.den : ZMod p) * modPRat p q₂) * (q₁.den : ZMod p)) *
          ((q₁ + q₂).den : ZMod p) := by
          rw [natCast_den_mul_modPRat hp hq₁₂, hid', natCast_den_mul_modPRat hp hq₁,
            natCast_den_mul_modPRat hp hq₂]
    _ = ((q₁ + q₂).den : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) *
          (modPRat p q₁ + modPRat p q₂) := by ring

/-- Modulo-$p$ reduction of rationals preserves subtraction on $p$-integral rationals. -/
theorem modPRat_sub {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den) :
    modPRat p (q₁ - q₂) = modPRat p q₁ - modPRat p q₂ := by
  rw [sub_eq_add_neg, modPRat_add hp hq₁ (by simpa using hq₂), modPRat_neg, ← sub_eq_add_neg]

/-- Modulo-$p$ reduction of rationals is multiplicative on $p$-integral rationals. -/
theorem modPRat_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den) :
    modPRat p (q₁ * q₂) = modPRat p q₁ * modPRat p q₂ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hq₁₂ : ¬ p ∣ (q₁ * q₂).den :=
    fun hdvd ↦ hp.not_dvd_mul hq₁ hq₂ (hdvd.trans (Rat.mul_den_dvd q₁ q₂))
  have hid : ((q₁ * q₂).num : ℤ) * q₁.den * q₂.den = q₁.num * q₂.num * (q₁ * q₂).den := by
    have hrat : (((q₁ * q₂).num : ℚ) / (q₁ * q₂).den) =
        ((q₁.num : ℚ) / q₁.den) * ((q₂.num : ℚ) / q₂.den) := by simp [Rat.num_div_den]
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd12 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
    rw [div_mul_div_comm, div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)] at hrat
    exact_mod_cast (by linear_combination hrat :
      ((q₁ * q₂).num : ℚ) * q₁.den * q₂.den = q₁.num * q₂.num * (q₁ * q₂).den)
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (natCast_den_ne_zero hq₁₂) (natCast_den_ne_zero hq₁)) (natCast_den_ne_zero hq₂))
  have hid' : ((q₁ * q₂).num : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) =
      (q₁.num : ZMod p) * (q₂.num : ZMod p) * ((q₁ * q₂).den : ZMod p) := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) hid
  calc
    ((q₁ * q₂).den : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) * modPRat p (q₁ * q₂)
        = (((q₁ * q₂).den : ZMod p) * modPRat p (q₁ * q₂)) * (q₁.den : ZMod p) *
            (q₂.den : ZMod p) := by ring
    _ = ((q₁.den : ZMod p) * modPRat p q₁) * ((q₂.den : ZMod p) * modPRat p q₂) *
          ((q₁ * q₂).den : ZMod p) := by
          rw [natCast_den_mul_modPRat hp hq₁₂, hid', natCast_den_mul_modPRat hp hq₁,
            natCast_den_mul_modPRat hp hq₂]
    _ = ((q₁ * q₂).den : ZMod p) * (q₁.den : ZMod p) * (q₂.den : ZMod p) *
          (modPRat p q₁ * modPRat p q₂) := by ring

private lemma modPRat_sum {ι : Type*} (s : Finset ι) (F : ι → ℚ) {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ¬ p ∣ (F i).den) :
    modPRat p (∑ i ∈ s, F i) = ∑ i ∈ s, modPRat p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      modPRat_add hp (hF a (Finset.mem_insert_self a s))
        (not_dvd_sum_den s F hp fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- A $p$-integral rational vanishes modulo a prime $p$ if and only if $p$ divides its numerator. -/
theorem modPRat_eq_zero_iff {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : ¬ p ∣ q.den) :
    modPRat p q = 0 ↔ (p : ℤ) ∣ q.num := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [modPRat_def, mul_eq_zero, inv_eq_zero, or_iff_left (natCast_den_ne_zero hq),
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Coefficientwise modulo-$p$ reduction of a polynomial $f \in \mathbb{Q}[X]$ to
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
@[expose]
noncomputable def modPPoly (f : Polynomial ℚ) (p : ℕ) : Polynomial (ZMod p) :=
  ∑ n ∈ f.support, monomial n (modPRat p (f.coeff n))

theorem modPPoly_def (f : Polynomial ℚ) (p : ℕ) :
    modPPoly f p = ∑ n ∈ f.support, monomial n (modPRat p (f.coeff n)) := rfl

@[simp]
theorem coeff_modPPoly (f : Polynomial ℚ) (p n : ℕ) :
    (modPPoly f p).coeff n = modPRat p (f.coeff n) := by
  rw [modPPoly_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp
    · exact fun m _ hmn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hmn
    · exact fun h ↦ absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hn, modPRat_zero]
    · exact fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hm) hn

@[simp] theorem modPPoly_zero (p : ℕ) : modPPoly 0 p = 0 := by ext; simp
@[simp] theorem modPPoly_one (p : ℕ) : modPPoly 1 p = 1 := by
  ext n; rw [coeff_modPPoly, coeff_one, coeff_one]; split_ifs <;> simp
@[simp] theorem modPPoly_X (p : ℕ) : modPPoly X p = X := by
  ext n; rw [coeff_modPPoly, coeff_X, coeff_X]; split_ifs <;> simp
@[simp] theorem modPPoly_C (p : ℕ) (q : ℚ) : modPPoly (C q) p = C (modPRat p q) := by
  ext n; rw [coeff_modPPoly, coeff_C, coeff_C]; split_ifs <;> simp
@[simp] theorem modPPoly_neg (f : Polynomial ℚ) (p : ℕ) : modPPoly (-f) p = -modPPoly f p := by
  ext; simp

@[simp]
theorem modPPoly_map_intCast (g : Polynomial ℤ) (p : ℕ) :
    modPPoly (g.map (Int.castRingHom ℚ)) p = g.map (Int.castRingHom (ZMod p)) := by ext; simp

/-- `modPPoly` preserves addition on $p$-integral polynomials. -/
theorem modPPoly_add {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) :
    modPPoly (f + g) p = modPPoly f p + modPPoly g p := by
  ext n; simp [modPRat_add hp (hf n) (hg n)]

/-- `modPPoly` preserves subtraction on $p$-integral polynomials. -/
theorem modPPoly_sub {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) :
    modPPoly (f - g) p = modPPoly f p - modPPoly g p := by
  ext n; simp [modPRat_sub hp (hf n) (hg n)]

/-- `modPPoly` preserves multiplication on $p$-integral polynomials. -/
theorem modPPoly_mul {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) :
    modPPoly (f * g) p = modPPoly f p * modPPoly g p := by
  ext n
  rw [coeff_modPPoly, coeff_mul, coeff_mul,
    modPRat_sum _ _ hp fun ij _ hdvd ↦
      hp.not_dvd_mul (hf ij.1) (hg ij.2) (hdvd.trans (Rat.mul_den_dvd _ _))]
  exact Finset.sum_congr rfl fun ij _ ↦ by simp [modPRat_mul hp (hf ij.1) (hg ij.2)]

/-- `modPPoly` commutes with finite products of $p$-integral polynomials. -/
theorem modPPoly_prod {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℚ) {p : ℕ}
    (hp : p.Prime) (hF : ∀ i ∈ s, IsPIntegral (F i) p) :
    modPPoly (∏ i ∈ s, F i) p = ∏ i ∈ s, modPPoly (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      modPPoly_mul hp (hF a (Finset.mem_insert_self a s))
        (isPIntegral_prod s F hp fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Modulo-$p$ reduction never increases `natDegree`. -/
theorem natDegree_modPPoly_le (f : Polynomial ℚ) (p : ℕ) :
    (modPPoly f p).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_modPPoly, coeff_eq_zero_of_natDegree_lt hn, modPRat_zero]

/-- When $f$ is $p$-integral and $p$ does not divide the numerator of its leading coefficient,
modulo-$p$ reduction preserves `natDegree`. -/
theorem natDegree_modPPoly_eq {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    (modPPoly f p).natDegree = f.natDegree := by
  refine le_antisymm (natDegree_modPPoly_le f p) (le_natDegree_of_ne_zero ?_)
  rw [coeff_modPPoly, ← Polynomial.leadingCoeff]
  exact mt (modPRat_eq_zero_iff hp (hf f.natDegree)).mp hlc

/-- Under $p$-integrality and $p \nmid \mathrm{num}(\mathrm{lc}(f))$, `modPPoly f p ≠ 0`. -/
theorem modPPoly_ne_zero_of_not_dvd_leadingCoeff {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    modPPoly f p ≠ 0 := fun h0 ↦ by
  have hc : (modPPoly f p).coeff f.natDegree = 0 := by simp [h0]
  rw [coeff_modPPoly, ← Polynomial.leadingCoeff] at hc
  exact hlc ((modPRat_eq_zero_iff hp (hf f.natDegree)).mp hc)

private lemma not_dvd_coeff_mul_pow_den {f : Polynomial ℚ} {p : ℕ}
    (hf : IsPIntegral f p) (m : ℤ) (i : ℕ) : ¬ p ∣ (f.coeff i * (m : ℚ) ^ i).den := by
  have hm : ((m : ℚ) ^ i).den = 1 := by rw [← Int.cast_pow]; exact Rat.den_intCast (m ^ i)
  exact fun hdvd ↦ hf i (by simpa [hm] using hdvd.trans (Rat.mul_den_dvd (f.coeff i) ((m : ℚ) ^ i)))

/-- Evaluating a $p$-integral polynomial at an integer produces a $p$-integral rational. -/
theorem not_dvd_den_eval_intCast {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (m : ℤ) : ¬ p ∣ (f.eval (m : ℚ)).den := by
  rw [eval_eq_sum_range]
  exact not_dvd_sum_den _ _ hp fun i _ ↦ not_dvd_coeff_mul_pow_den hf m i

/-- Modulo-$p$ reduction commutes with integer evaluation of a $p$-integral polynomial. -/
theorem modPRat_eval_intCast {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (m : ℤ) :
    modPRat p (f.eval (m : ℚ)) = (modPPoly f p).eval (m : ZMod p) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_modPPoly_le f p)),
    modPRat_sum _ _ hp fun i _ ↦ not_dvd_coeff_mul_pow_den hf m i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : ((m : ℚ) ^ i).den = 1 := by rw [← Int.cast_pow]; exact Rat.den_intCast (m ^ i)
  rw [modPRat_mul hp (hf i) (hm ▸ hp.not_dvd_one), coeff_modPPoly,
    ← Int.cast_pow, modPRat_intCast, Int.cast_pow]

/-- A polynomial $f \in \mathbb{Q}[X]$ has a root modulo $p$ if $f$ is $p$-integral and its
modulo-$p$ reduction `modPPoly f p` has a root in `ZMod p`. -/
@[expose]
def HasRootMod (f : Polynomial ℚ) (p : ℕ) : Prop :=
  IsPIntegral f p ∧ ∃ x : ZMod p, (modPPoly f p).IsRoot x

theorem hasRootMod_def (f : Polynomial ℚ) (p : ℕ) :
    HasRootMod f p = (IsPIntegral f p ∧ ∃ x : ZMod p, (modPPoly f p).IsRoot x) := rfl

@[simp, grind =]
theorem hasRootMod_iff {f : Polynomial ℚ} {p : ℕ} :
    HasRootMod f p ↔ IsPIntegral f p ∧ ∃ x : ZMod p, (modPPoly f p).IsRoot x := Iff.rfl

/-- For $g \in \mathbb{Z}[X]$ and prime $p$, `HasRootMod` over $\mathbb{Q}$ is equivalent to
`g mod p` having a root in `ZMod p`. -/
theorem hasRootMod_map_intCast_iff {g : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    HasRootMod (g.map (Int.castRingHom ℚ)) p ↔
      ∃ x : ZMod p, (g.map (Int.castRingHom (ZMod p))).IsRoot x := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [hasRootMod_def, and_iff_right (isPIntegral_map_intCast g p), modPPoly_map_intCast]

/-- For $g \in \mathbb{Z}[X]$ and prime $p$, having a root modulo $p$ is equivalent to the
existence of $m \in \mathbb{Z}$ with $p \mid g(m)$. -/
theorem hasRootMod_map_intCast_iff_dvd {g : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    HasRootMod (g.map (Int.castRingHom ℚ)) p ↔ ∃ m : ℤ, (p : ℤ) ∣ g.eval m := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hasRootMod_map_intCast_iff hp]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x.val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx' : (g.map (Int.castRingHom (ZMod p))).eval ((x.val : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hx.eq_zero
    rwa [eval_map, eval₂_at_intCast, Int.coe_castRingHom] at hx'
  · rintro ⟨m, hm⟩
    refine ⟨(m : ZMod p), ?_⟩
    rw [IsRoot.def, eval_map, eval₂_at_intCast, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hm

/-- Multiplicativity of `HasRootMod` on $p$-integral polynomials at a prime $p$. -/
theorem hasRootMod_mul_iff {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) :
    HasRootMod (f * g) p ↔ HasRootMod f p ∨ HasRootMod g p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [hasRootMod_def, hasRootMod_def, hasRootMod_def]
  simp only [isPIntegral_mul hp hf hg, hf, hg, true_and, modPPoly_mul hp hf hg,
    IsRoot.def, eval_mul, mul_eq_zero, exists_or]

/-- Finite-product characterization of `HasRootMod` on $p$-integral polynomials at a prime $p$. -/
theorem hasRootMod_prod_iff {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℚ) {p : ℕ}
    (hp : p.Prime) (hF : ∀ i ∈ s, IsPIntegral (F i) p) :
    HasRootMod (∏ i ∈ s, F i) p ↔ ∃ i ∈ s, HasRootMod (F i) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' : HasRootMod (∏ i ∈ s, F i) p ↔ ∃ i ∈ s, HasRootMod (F i) p :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha,
      hasRootMod_mul_iff hp (hF a (Finset.mem_insert_self a s))
        (isPIntegral_prod s F hp fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      Finset.exists_mem_insert]
    exact or_congr_right ih'

/-- Integer-evaluation characterization of `HasRootMod` for a $p$-integral polynomial $f$. -/
theorem hasRootMod_iff_exists_int_eval {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) :
    HasRootMod f p ↔ ∃ m : ℤ, ¬ p ∣ (f.eval (m : ℚ)).den ∧ (p : ℤ) ∣ (f.eval (m : ℚ)).num := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hasRootMod_def, and_iff_right hf]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x.val : ℤ), not_dvd_den_eval_intCast hp hf (x.val : ℤ), by
      rw [← modPRat_eq_zero_iff hp (not_dvd_den_eval_intCast hp hf (x.val : ℤ)),
        modPRat_eval_intCast hp hf (x.val : ℤ), Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hx.eq_zero⟩,
    fun ⟨m, hden, hnum⟩ ↦ ⟨(m : ZMod p),
      by rw [IsRoot.def, ← modPRat_eval_intCast hp hf m, modPRat_eq_zero_iff hp hden]; exact hnum⟩⟩

/-- Eventual equivalence between `HasRootMod f p` and the integer-evaluation divisibility criterion
over all sufficiently large primes $p$. -/
theorem eventually_hasRootMod_iff (f : Polynomial ℚ) :
    (∀ᶠ p in atTop, p.Prime → HasRootMod f p) ↔
      (∀ᶠ p in atTop, p.Prime →
        ∃ m : ℤ, ¬ p ∣ (f.eval (m : ℚ)).den ∧ (p : ℤ) ∣ (f.eval (m : ℚ)).num) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with p hp hprime
    exact (hasRootMod_iff_exists_int_eval hprime (hp hprime).1).mp (hp hprime)
  · filter_upwards [eventually_isPIntegral f, h] with p hf hp hprime
    exact (hasRootMod_iff_exists_int_eval hprime (hf hprime)).mpr (hp hprime)

/-- Number of distinct roots of `modPPoly f p` in `ZMod p`. -/
@[expose]
noncomputable def modRootCount (f : Polynomial ℚ) (p : ℕ) : ℕ :=
  {x : ZMod p | (modPPoly f p).IsRoot x}.ncard

theorem modRootCount_def (f : Polynomial ℚ) (p : ℕ) :
    modRootCount f p = {x : ZMod p | (modPPoly f p).IsRoot x}.ncard := rfl

/-- Number of roots of `modPPoly f p` in `ZMod p` counted with multiplicity when $p$ is prime. -/
@[expose]
noncomputable def modRootMultCount (f : Polynomial ℚ) (p : ℕ) : ℕ := by
  classical
  exact if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (modPPoly f p).roots.card
  else 0

/-- At a prime $p$, `modRootMultCount f p` equals `(modPPoly f p).roots.card`. -/
theorem modRootMultCount_eq_card_roots (f : Polynomial ℚ) (p : ℕ) [Fact p.Prime] :
    modRootMultCount f p = (modPPoly f p).roots.card := by
  classical simp [modRootMultCount, (Fact.out : p.Prime)]

/-- Unconditional positivity equivalence for `modRootCount f p` on any nonzero modulus $p$. -/
theorem one_le_modRootCount_iff {f : Polynomial ℚ} {p : ℕ} [NeZero p] :
    1 ≤ modRootCount f p ↔ ∃ x : ZMod p, (modPPoly f p).IsRoot x := by
  rw [modRootCount_def, Nat.succ_le_iff, Set.ncard_pos (Set.toFinite _)]; rfl

/-- For a $p$-integral polynomial $f$ and prime $p$, `0 < modRootCount f p ↔ HasRootMod f p`. -/
theorem modRootCount_pos_iff_hasRootMod {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) : 0 < modRootCount f p ↔ HasRootMod f p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← Nat.succ_le_iff, one_le_modRootCount_iff, hasRootMod_def, and_iff_right hf]

/-- Bridge from `modRootCount` to `(modPPoly f p).roots.toFinset.card` when `modPPoly f p ≠ 0`. -/
theorem modRootCount_eq_card_roots_toFinset {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hne : modPPoly f p ≠ 0) : modRootCount f p = (modPPoly f p).roots.toFinset.card := by
  rw [modRootCount_def, ← Set.ncard_coe_finset]; congr 1; ext x; simp [mem_roots hne]

/-- Bridge from `modRootCount` to `((modPPoly f p).rootSet (ZMod p)).ncard` when nonzero. -/
theorem modRootCount_eq_ncard_rootSet {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hne : modPPoly f p ≠ 0) : modRootCount f p = ((modPPoly f p).rootSet (ZMod p)).ncard := by
  rw [modRootCount_eq_card_roots_toFinset hne, rootSet_def, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Set.ncard_coe_finset]

/-- Distinct modular root count is at most multiplicity modular root count when `modPPoly f p ≠ 0`.
-/
theorem modRootCount_le_modRootMultCount {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hne : modPPoly f p ≠ 0) : modRootCount f p ≤ modRootMultCount f p := by
  rw [modRootCount_eq_card_roots_toFinset hne, modRootMultCount_eq_card_roots]
  exact Multiset.toFinset_card_le (modPPoly f p).roots

/-- When `modPPoly f p` is separable, multiplicity and distinct root counts modulo $p$ coincide. -/
theorem modRootMultCount_eq_modRootCount_of_separable {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hsep : (modPPoly f p).Separable) : modRootMultCount f p = modRootCount f p := by
  rw [modRootCount_eq_card_roots_toFinset hsep.ne_zero, modRootMultCount_eq_card_roots,
    Multiset.toFinset_card_of_nodup (nodup_roots hsep)]

/-- Monotonicity of `modRootCount` under multiplication of $p$-integral polynomials. -/
theorem modRootCount_le_of_mul_left {f g : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hg : IsPIntegral g p) :
    modRootCount f p ≤ modRootCount (f * g) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)
  change (modPPoly (f * g) p).IsRoot x
  rw [modPPoly_mul hp hf hg, IsRoot.def, eval_mul, hx.eq_zero, zero_mul]

/-! ### 2. Denominator clearing, monic scaling, and discriminant reduction -/

private def denomProd (f : Polynomial ℚ) : ℕ := ∏ n ∈ f.support, (f.coeff n).den

private lemma denomProd_pos (f : Polynomial ℚ) : 0 < denomProd f :=
  Finset.prod_pos fun n _ ↦ (f.coeff n).den_pos

private lemma not_dvd_denomProd {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) : ¬ p ∣ denomProd f := by
  classical
  rw [denomProd]
  induction f.support using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hp.not_dvd_mul (hf a) ih

private noncomputable def clearDenom (f : Polynomial ℚ) : Polynomial ℤ :=
  ∑ n ∈ f.support, monomial n ((f.coeff n).num * ((denomProd f / (f.coeff n).den : ℕ) : ℤ))

private lemma coeff_clearDenom (f : Polynomial ℚ) (n : ℕ) :
    (clearDenom f).coeff n =
      if n ∈ f.support then (f.coeff n).num * ((denomProd f / (f.coeff n).den : ℕ) : ℤ) else 0 := by
  rw [clearDenom, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hn : n ∈ f.support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_eq_single n]
    · simp
    · exact fun m _ hmn ↦ by simp [hmn]
    · exact fun h ↦ absurd hn h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, Finset.sum_eq_zero]
    exact fun m hm ↦ by
      simp [show m ≠ n from fun h ↦ hn (h ▸ hm)]

private lemma map_rat_clearDenom (f : Polynomial ℚ) :
    (clearDenom f).map (Int.castRingHom ℚ) = C (denomProd f : ℚ) * f := by
  ext n
  rw [coeff_map, coeff_clearDenom, coeff_C_mul]
  by_cases hn : n ∈ f.support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hdvd : (f.coeff n).den ∣ denomProd f := Finset.dvd_prod_of_mem _ hn
    have hnat : ((denomProd f / (f.coeff n).den : ℕ) : ℚ) * (f.coeff n).den = denomProd f := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden0 : ((f.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff n).den_nz
    apply mul_right_cancel₀ hden0
    calc
      ((Int.castRingHom ℚ) ((f.coeff n).num * ↑(denomProd f / (f.coeff n).den))) *
          ((f.coeff n).den : ℚ)
          = ((f.coeff n).num : ℚ) * (((denomProd f / (f.coeff n).den : ℕ) : ℚ) *
              (f.coeff n).den) := by
            rw [eq_intCast, Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((f.coeff n).num : ℚ) * (denomProd f : ℚ) := by rw [hnat]
      _ = (denomProd f : ℚ) * (((f.coeff n).num : ℚ) / (f.coeff n).den) *
            (f.coeff n).den := by
            rw [mul_assoc, div_mul_cancel₀ _ hden0, mul_comm]
      _ = (denomProd f : ℚ) * f.coeff n * (f.coeff n).den := by rw [Rat.num_div_den]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, notMem_support_iff.mp hn, map_zero, mul_zero]

private lemma map_zmod_clearDenom {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) :
    (clearDenom f).map (Int.castRingHom (ZMod p)) = C (denomProd f : ZMod p) * modPPoly f p := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext n
  rw [coeff_map, coeff_clearDenom, coeff_C_mul, coeff_modPPoly]
  by_cases hn : n ∈ f.support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hdvd : (f.coeff n).den ∣ denomProd f := Finset.dvd_prod_of_mem _ hn
    have hnat : ((denomProd f / (f.coeff n).den : ℕ) : ZMod p) * ((f.coeff n).den : ZMod p) =
        (denomProd f : ZMod p) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) (Nat.div_mul_cancel hdvd)
    have hdiv := (eq_mul_inv_iff_mul_eq₀ (natCast_den_ne_zero (hf n))).mpr hnat
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, hdiv, modPRat_def]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, notMem_support_iff.mp hn, map_zero,
      modPRat_zero, mul_zero]

private lemma natDegree_clearDenom (f : Polynomial ℚ) :
    (clearDenom f).natDegree = f.natDegree := by
  have hd0 : (denomProd f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denomProd_pos f).ne'
  rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (clearDenom f),
    map_rat_clearDenom, natDegree_C_mul hd0]

private lemma not_dvd_leadingCoeff_clearDenom {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    ¬ (p : ℤ) ∣ (clearDenom f).leadingCoeff := by
  have hf0 : f ≠ 0 := fun h0 ↦ hlc (by simp [h0])
  rw [Polynomial.leadingCoeff, natDegree_clearDenom, coeff_clearDenom,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hf0)) h,
    ← Polynomial.leadingCoeff]
  have hdvd : f.leadingCoeff.den ∣ denomProd f :=
    Finset.dvd_prod_of_mem _ (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hf0))
  have hq_nat : ¬ p ∣ denomProd f / f.leadingCoeff.den :=
    fun h ↦ not_dvd_denomProd hp hf (dvd_trans h (Nat.div_dvd_of_dvd hdvd))
  have hq : ¬ (p : ℤ) ∣ ((denomProd f / f.leadingCoeff.den : ℕ) : ℤ) := by exact_mod_cast hq_nat
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact fun hm ↦ (hpZ.dvd_or_dvd hm).elim hlc hq

private lemma clearDenom_discr_mul_den (f : Polynomial ℚ) :
    (clearDenom f).discr * (f.discr.den : ℤ) =
      ((denomProd f ^ (2 * f.natDegree - 2) : ℕ) : ℤ) * f.discr.num := by
  let g := clearDenom f
  have hd0 : (denomProd f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denomProd_pos f).ne'
  have hm := discr_map_of_natDegree_eq (Int.castRingHom ℚ)
    (natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) g)
  rw [eq_intCast, map_rat_clearDenom, TauCeti.discr_C_mul _ hd0] at hm
  have hden0 : (f.discr.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.discr.den_nz
  have hrat : (g.discr : ℚ) * f.discr.den =
      ((denomProd f : ℚ) ^ (2 * f.natDegree - 2)) * f.discr.num := by
    rw [← hm, mul_assoc]; congr 1
    calc
      f.discr * (f.discr.den : ℚ) = (f.discr.num : ℚ) / f.discr.den * f.discr.den := by
        rw [Rat.num_div_den]
      _ = f.discr.num := div_mul_cancel₀ _ hden0
  exact_mod_cast hrat

/-- If $f \in \mathbb{Q}[X]$ is $p$-integral, then $p \nmid f.\mathrm{discr}.\mathrm{den}$. -/
theorem not_dvd_discr_den_of_isPIntegral {f : Polynomial ℚ} {p : ℕ} (hp : p.Prime)
    (hf : IsPIntegral f p) : ¬ p ∣ f.discr.den := by
  let M : ℕ := denomProd f ^ (2 * f.natDegree - 2)
  have hM : ¬ p ∣ M := mt hp.dvd_of_dvd_pow (not_dvd_denomProd hp hf)
  have hid := clearDenom_discr_mul_den f
  intro hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_rhs : (p : ℤ) ∣ (M : ℤ) * f.discr.num := by
    rw [← hid]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdvd) _
  have hp_num : (p : ℤ) ∣ f.discr.num :=
    (hpZ.dvd_or_dvd hdvd_rhs).resolve_left (by exact_mod_cast hM)
  exact hp.not_dvd_one (f.discr.reduced ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hp_num) hdvd)

/-- Under $p$-integrality and $p \nmid \mathrm{num}(\mathrm{lc}(f))$, `modPPoly f p` is separable
iff $p \nmid f.\mathrm{discr}.\mathrm{num}$. -/
theorem separable_modPPoly_iff_not_dvd_discr_num {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    (modPPoly f p).Separable ↔ ¬ (p : ℤ) ∣ f.discr.num := by
  have hp : p.Prime := Fact.out
  let g := clearDenom f
  have hDg : (denomProd f : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_denomProd hp hf
  have hsep_iff : (modPPoly f p).Separable ↔ (g.map (Int.castRingHom (ZMod p))).Separable := by
    rw [map_zmod_clearDenom hp hf]
    exact ⟨Separable.unit_mul (isUnit_C.mpr hDg.isUnit), fun h ↦ h.of_mul_right⟩
  have hg_lc := not_dvd_leadingCoeff_clearDenom hp hf hlc
  rw [hsep_iff, g.separable_map_zmod_iff_not_dvd_discr p hg_lc]
  let M : ℕ := denomProd f ^ (2 * f.natDegree - 2)
  have hM : ¬ (p : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast mt hp.dvd_of_dvd_pow (not_dvd_denomProd hp hf)
  have hden : ¬ (p : ℤ) ∣ (f.discr.den : ℤ) := by
    exact_mod_cast not_dvd_discr_den_of_isPIntegral hp hf
  have hid := clearDenom_discr_mul_den f
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine not_congr ?_
  calc
    (p : ℤ) ∣ g.discr ↔ (p : ℤ) ∣ g.discr * (f.discr.den : ℤ) :=
      ⟨fun h ↦ dvd_mul_of_dvd_left h _, fun h ↦ (hp_int.dvd_or_dvd h).resolve_right hden⟩
    _ ↔ (p : ℤ) ∣ (M : ℤ) * f.discr.num := by rw [hid]
    _ ↔ (p : ℤ) ∣ f.discr.num :=
      ⟨fun h ↦ (hp_int.dvd_or_dvd h).resolve_left hM, fun h ↦ dvd_mul_of_dvd_right h _⟩

/-- Equivalent characterization of `(modPPoly f p).Separable` via `(modPPoly f p).discr ≠ 0`. -/
theorem separable_modPPoly_iff_discr_ne_zero {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    (modPPoly f p).Separable ↔ (modPPoly f p).discr ≠ 0 :=
  (Polynomial.discr_ne_zero_iff
    (modPPoly_ne_zero_of_not_dvd_leadingCoeff Fact.out hf hlc)).symm

/-- Equivalent characterization of `(modPPoly f p).Separable` via `modPRat p f.discr ≠ 0`. -/
theorem separable_modPPoly_iff_modPRat_discr_ne_zero {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num) :
    (modPPoly f p).Separable ↔ modPRat p f.discr ≠ 0 := by
  rw [separable_modPPoly_iff_not_dvd_discr_num hf hlc, Ne,
    modPRat_eq_zero_iff Fact.out (not_dvd_discr_den_of_isPIntegral Fact.out hf)]

/-- Separability of `modPPoly f p` implies separability of $f$ over $\mathbb{Q}$. -/
theorem separable_of_separable_modPPoly {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable) : f.Separable := by
  have hf0 : f ≠ 0 := fun h ↦ hlc (by simp [h])
  have hdisc_num := (separable_modPPoly_iff_not_dvd_discr_num hf hlc).mp hsep
  exact (Polynomial.discr_ne_zero_iff hf0).mp fun h ↦ hdisc_num (by simp [h])

/-- Every nonzero separable polynomial in $\mathbb{Q}[X]$ satisfies $p$-integrality,
$p \nmid \mathrm{num}(\mathrm{lc}(f))$, and modulo-$p$ separability for all large primes $p$. -/
theorem eventually_good_prime_of_separable {f : Polynomial ℚ} (hf0 : f ≠ 0)
    (hsep : f.Separable) :
    ∀ᶠ p in atTop, p.Prime →
      IsPIntegral f p ∧ ¬ (p : ℤ) ∣ f.leadingCoeff.num ∧ (modPPoly f p).Separable := by
  have hlc0 : f.leadingCoeff.num ≠ 0 := Rat.num_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hdisc0 : f.discr.num ≠ 0 :=
    Rat.num_ne_zero.mpr ((Polynomial.discr_ne_zero_iff hf0).mpr hsep)
  have hev : ∀ᶠ p : ℕ in atTop, f.leadingCoeff.num.natAbs < p ∧ f.discr.num.natAbs < p :=
    eventually_atTop.mpr
      ⟨max f.leadingCoeff.num.natAbs f.discr.num.natAbs + 1, fun p hp ↦ ⟨by omega, by omega⟩⟩
  filter_upwards [eventually_isPIntegral f, hev] with p hf ⟨hlc_lt, hdisc_lt⟩ hp
  have _ : Fact p.Prime := ⟨hp⟩
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num := fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) (Int.ofNat_dvd_left.mp hdvd)) (by omega)
  have hdisc : ¬ (p : ℤ) ∣ f.discr.num := fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hdisc0) (Int.ofNat_dvd_left.mp hdvd)) (by omega)
  exact ⟨hf hp, hlc, (separable_modPPoly_iff_not_dvd_discr_num (hf hp) hlc).mpr hdisc⟩

private noncomputable def monicScale (g : Polynomial ℤ) : Polynomial ℤ :=
  if g.natDegree = 0 then 1
  else (∑ i ∈ Finset.range g.natDegree,
      monomial i (g.coeff i * g.leadingCoeff ^ (g.natDegree - 1 - i))) + X ^ g.natDegree

private lemma coeff_monicScale_of_pos {g : Polynomial ℤ} (hd : g.natDegree ≠ 0) (k : ℕ) :
    (monicScale g).coeff k =
      if k < g.natDegree then g.coeff k * g.leadingCoeff ^ (g.natDegree - 1 - k)
      else if k = g.natDegree then 1 else 0 := by
  rw [monicScale, ite_eq_right_iff.mpr fun h ↦ absurd h hd, coeff_add, finsetSum_coeff, coeff_X_pow]
  simp only [coeff_monomial]
  by_cases hlt : k < g.natDegree
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      add_zero, Finset.sum_eq_single k]
    · simp
    · exact fun m _ hmk ↦ by simp [hmk]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hlt) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, Finset.sum_eq_zero, zero_add]
    exact fun m hm ↦ by
      simp [show m ≠ k from fun h ↦ hlt (h ▸ Finset.mem_range.mp hm)]

private lemma natDegree_monicScale (g : Polynomial ℤ) : (monicScale g).natDegree = g.natDegree := by
  by_cases hd : g.natDegree = 0
  · simp [monicScale, hd]
  · refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_monicScale_of_pos hd k]
      have h1 : ¬ k < g.natDegree := by omega
      have h2 : k ≠ g.natDegree := by omega
      simp [h1, h2]
    · rw [coeff_monicScale_of_pos hd g.natDegree]; simp

private lemma monic_monicScale (g : Polynomial ℤ) : (monicScale g).Monic := by
  rw [Monic, Polynomial.leadingCoeff, natDegree_monicScale]
  by_cases hd : g.natDegree = 0
  · simp [monicScale, hd]
  · rw [coeff_monicScale_of_pos hd g.natDegree]; simp

private lemma C_leadingCoeff_mul_monicScale {g : Polynomial ℤ} (hd : g.natDegree ≠ 0) :
    C g.leadingCoeff * monicScale g = g.scaleRoots g.leadingCoeff := by
  ext k
  rw [coeff_C_mul, coeff_monicScale_of_pos hd k, coeff_scaleRoots]
  by_cases hlt : k < g.natDegree
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hexp : g.natDegree - k = (g.natDegree - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    by_cases heq : k = g.natDegree
    · subst heq
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.sub_self, pow_zero, mul_one, mul_one,
        Polynomial.leadingCoeff]
    · have hgt : g.natDegree < k := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, mul_zero,
        coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma squarefree_scaleRoots_of_ne_zero {F : Type*} [Field F] {P : Polynomial F} {a : F}
    (ha : a ≠ 0) (hsq : Squarefree P) : Squarefree (P.scaleRoots a) := fun q hq ↦ by
  have hmul : (q * q).scaleRoots a⁻¹ ∣ (P.scaleRoots a).scaleRoots a⁻¹ := hq.scaleRoots
  rw [mul_scaleRoots_of_noZeroDivisors, ← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one]
    at hmul
  have hu := hsq (q.scaleRoots a⁻¹) hmul
  rwa [Polynomial.isUnit_iff_degree_eq_zero, degree_scaleRoots,
    ← Polynomial.isUnit_iff_degree_eq_zero] at hu

/-! ### 3. Frobenius conjugation invariance and complex root-set transport -/

private lemma mem_rootSet_algEquiv {f : Polynomial ℚ} {K : Type*} [Field K] [Algebra ℚ K]
    (ρ : K ≃ₐ[ℚ] K) {x : K} : ρ x ∈ f.rootSet K ↔ x ∈ f.rootSet K := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [mem_rootSet_of_ne hf, mem_rootSet_of_ne hf]
    have haev : aeval (ρ x) f = ρ (aeval x f) := aeval_algHom_apply ρ x f
    rw [haev, map_eq_zero_iff ρ ρ.injective]

/-- Conjugate automorphisms in $\mathrm{Gal}(K/\mathbb{Q})$ fix the same number of distinct roots
of $f$ in $K$. -/
theorem ncard_fixedRootSet_of_isConj (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    {σ τ : K ≃ₐ[ℚ] K} (h : IsConj σ τ) :
    {x ∈ f.rootSet K | σ x = x}.ncard = {x ∈ f.rootSet K | τ x = x}.ncard := by
  obtain ⟨ρ, rfl⟩ := isConj_iff.mp h
  refine Set.ncard_congr (fun x _ ↦ ρ x) ?_ (fun _ _ _ _ hxy ↦ ρ.injective hxy) ?_
  · rintro x ⟨hx, hσx⟩
    refine ⟨(mem_rootSet_algEquiv ρ).mpr hx, ?_⟩
    change ρ (σ (ρ.symm (ρ x))) = ρ x
    rw [ρ.symm_apply_apply, hσx]
  · rintro y ⟨hy, hτy⟩
    refine ⟨ρ.symm y, ⟨(mem_rootSet_algEquiv ρ.symm).mpr hy, ?_⟩, ρ.apply_symm_apply y⟩
    exact ρ.injective (by rw [ρ.apply_symm_apply]; exact hτy)

/-- Number of roots of $f$ in $K$, counted with multiplicity in `f.aroots K`, fixed by $\sigma$. -/
@[expose]
noncomputable def fixedRootMultCount (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) : ℕ :=
  let _ := Classical.propDecidable
  ((f.aroots K).filter fun x ↦ σ x = x).card

theorem fixedRootMultCount_def (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    [DecidableEq K] (σ : K ≃ₐ[ℚ] K) :
    fixedRootMultCount f σ = ((f.aroots K).filter fun x ↦ σ x = x).card := by
  unfold fixedRootMultCount
  congr!

private lemma aroots_map_algEquiv (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    (ρ : K ≃ₐ[ℚ] K) : (f.aroots K).map ρ = f.aroots K := by
  classical
  ext y
  have hy : y = ρ (ρ.symm y) := (ρ.apply_symm_apply y).symm
  conv_lhs => rw [hy]
  rw [Multiset.count_map_eq_count' ρ _ ρ.injective, aroots_def, count_roots, count_roots]
  have hmap : ((f.map (algebraMap ℚ K)).map (ρ : K →+* K)) = f.map (algebraMap ℚ K) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  conv_rhs => rw [← hmap, hy]
  exact eq_rootMultiplicity_map (f := (ρ : K →+* K)) ρ.injective (ρ.symm y)

/-- Conjugate automorphisms fix the same number of roots of $f$ in $K$ with multiplicity. -/
theorem fixedRootMultCount_of_isConj (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    {σ τ : K ≃ₐ[ℚ] K} (h : IsConj σ τ) :
    fixedRootMultCount f σ = fixedRootMultCount f τ := by
  classical
  obtain ⟨ρ, rfl⟩ := isConj_iff.mp h
  dsimp only [fixedRootMultCount]
  conv_rhs => rw [← aroots_map_algEquiv f ρ]
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ ↦ ?_
  change σ x = x ↔ ρ (σ (ρ.symm (ρ x))) = ρ x
  rw [ρ.symm_apply_apply, ρ.injective.eq_iff]

/-- Conjugation-invariant count of distinct roots of $f \in \mathbb{Q}[X]$ in $K$ fixed by a
conjugacy class $C$ in $\mathrm{Gal}(K/\mathbb{Q})$. -/
@[expose]
noncomputable def frobFixedRootCount (f : Polynomial ℚ) (K : Type*) [Field K] [Algebra ℚ K]
    (C : ConjClasses (K ≃ₐ[ℚ] K)) : ℕ :=
  Quot.lift (fun σ : K ≃ₐ[ℚ] K ↦ {x ∈ f.rootSet K | σ x = x}.ncard)
    (fun _ _ h ↦ ncard_fixedRootSet_of_isConj f h) C

@[simp]
theorem frobFixedRootCount_mk (f : Polynomial ℚ) (K : Type*) [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) :
    frobFixedRootCount f K (ConjClasses.mk σ) = {x ∈ f.rootSet K | σ x = x}.ncard := rfl

private lemma mem_complex_rootSet_of_mem_rootSet {f : Polynomial ℚ} {K : Type*} [Field K]
    [Algebra ℚ K] (ι : K →+* ℂ) {x : K} (hx : x ∈ f.rootSet K) : ι x ∈ f.rootSet ℂ := by
  by_cases hf : f = 0
  · simp [hf] at hx
  · rw [mem_rootSet_of_ne hf] at hx ⊢
    have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    rw [aeval_def, ← hcomp, ← hom_eval₂, ← aeval_def, hx, map_zero]

/-- Any ring embedding $\iota : K \hookrightarrow \mathbb{C}$ of a $\mathbb{Q}$-splitting extension
$K$ of $f$ maps `f.rootSet K` bijectively onto `f.rootSet ℂ`. -/
theorem image_rootSet_eq_of_splits {f : Polynomial ℚ} {K : Type*} [Field K] [Algebra ℚ K]
    (hsplit : (f.map (algebraMap ℚ K)).Splits) (ι : K →+* ℂ) :
    ι '' (f.rootSet K) = f.rootSet ℂ := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  ext α
  refine ⟨fun ⟨x, hx, hα⟩ ↦ hα ▸ mem_complex_rootSet_of_mem_rootSet ι hx, fun hα ↦ ?_⟩
  rw [mem_rootSet_of_ne hf, aeval_def, ← eval_map, ← hcomp, ← Polynomial.map_map,
    hsplit.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map] at hα
  simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hα
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at hα
  have hlc0 : ι (f.map (algebraMap ℚ K)).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr
      (leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hf))
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp
    (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hα).resolve_left hlc0))
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, sub_eq_zero] at hx0
  refine ⟨x, ?_, hx0.symm⟩
  rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def]; exact hx

/-- Along any embedding $\iota : K \hookrightarrow \mathbb{C}$, the count of $\sigma$-fixed roots in
`f.rootSet K` equals the count of complex roots in `f.rootSet ℂ` coming from $\sigma$-fixed roots.
-/
theorem ncard_complex_fixedRootSet_eq {f : Polynomial ℚ} {K : Type*} [Field K] [Algebra ℚ K]
    (ι : K →+* ℂ) (σ : K ≃ₐ[ℚ] K) :
    {α ∈ f.rootSet ℂ | ∃ x ∈ f.rootSet K, ι x = α ∧ σ x = x}.ncard =
      {x ∈ f.rootSet K | σ x = x}.ncard := by
  have himg : {α ∈ f.rootSet ℂ | ∃ x ∈ f.rootSet K, ι x = α ∧ σ x = x} =
      ι '' {x ∈ f.rootSet K | σ x = x} := by
    ext α
    exact ⟨fun ⟨_, x, hx, hα, hσx⟩ ↦ ⟨x, ⟨hx, hσx⟩, hα⟩,
      fun ⟨x, ⟨hx, hσx⟩, hα⟩ ↦ ⟨hα ▸ mem_complex_rootSet_of_mem_rootSet ι hx, x, hx, hα, hσx⟩⟩
  rw [himg, Set.ncard_image_of_injective _ ι.injective]

/-! ### 4. Dedekind--Frobenius fixed-root theorems (Lemma 2.2) -/

/-- **Monic $\mathbb{Z}[X]$ Frobenius root-count formula.** For monic $g \in \mathbb{Z}[X]$ and a
prime $p \nmid \mathrm{disc}(g)$, in any number field $K$ where $g$ splits, any arithmetic Frobenius
$\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ at a prime $Q \mid p$ fixes as many roots of $g$ in $K$ as
$g$ has roots modulo $p$. -/
theorem modRootCount_map_intCast_eq_fixedPoints_of_monic {g : Polynomial ℤ} (hg : g.Monic)
    {p : ℕ} [Fact p.Prime] (hdisc : ¬ (p : ℤ) ∣ g.discr)
    {K : Type*} [Field K] [NumberField K]
    (hsplit : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    modRootCount (g.map (Int.castRingHom ℚ)) p =
      {x ∈ (g.map (Int.castRingHom ℚ)).rootSet K | σ x = x}.ncard := by
  classical
  have _ : Fact (((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits) := ⟨hsplit⟩
  have hsep : (g.map (Int.castRingHom (ZMod p))).Separable :=
    (hg.separable_map_zmod_iff_not_dvd_discr p).mpr hdisc
  have hlc : ¬ (p : ℤ) ∣ g.leadingCoeff := by
    rw [hg.leadingCoeff]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  have hcnt := congrArg (Multiset.count 1)
    (TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hg hsep.squarefree
      Q hσ)
  rw [Equiv.Perm.count_one_fullCycleType, ← Equiv.Perm.card_subtype_apply_eq,
    Polynomial.count_one_factorDegrees_eq_card_roots hlc hdisc] at hcnt
  rw [modRootCount_eq_card_roots_toFinset (by simpa using hsep.ne_zero), modPPoly_map_intCast,
    ← hcnt, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, by
        have hx := congrArg Subtype.val x.2
        rwa [Polynomial.Gal.galActionHom_restrict] at hx⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext <| by
        rw [Polynomial.Gal.galActionHom_restrict]; exact x.2.2⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }

/-- Artin-fibre specialization of `modRootCount_map_intCast_eq_fixedPoints_of_monic`. -/
theorem modRootCount_map_intCast_eq_frobFixedRootCount_of_monic {g : Polynomial ℤ} (hg : g.Monic)
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hsplit : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hdisc : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ g.discr)
    {C : ConjClasses (K ≃ₐ[ℚ] K)}
    (hv : v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C) :
    modRootCount (g.map (Int.castRingHom ℚ)) (Ideal.absNorm v.asIdeal) =
      frobFixedRootCount (g.map (Int.castRingHom ℚ)) K C := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  obtain ⟨⟨Q, _, _⟩, hσ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have _ : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; exact Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have _ : Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  rw [frobFixedRootCount_mk]
  exact modRootCount_map_intCast_eq_fixedPoints_of_monic hg hdisc hsplit Q
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hσ)

private theorem isUnramifiedAt_of_monic_separable_mod {h : Polynomial ℤ} (hh : h.Monic)
    {p : ℕ} [Fact p.Prime] (hsep : (h.map (Int.castRingHom (ZMod p))).Separable)
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hsplit : ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (hgen : ∀ τ : K ≃ₐ[ℚ] K, (∀ x ∈ (h.map (Int.castRingHom ℚ)).rootSet K, τ x = x) → τ = 1)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q ∧ Algebra.IsUnramifiedAt ℤ Q := by
  classical
  have hp : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp Q
  have _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 inferInstance
  let _ := Ideal.Quotient.field Q
  have _ : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : ((p : ℤ) : 𝓞 K) ∈ Q :=
      (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) _).mp (Ideal.mem_span_singleton_self _)
    exact_mod_cast hmem
  have _ : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact hpQ
  let _ := ZMod.algebra (𝓞 K ⧸ Q) p
  obtain ⟨_, e, he⟩ :=
    TauCeti.NumberField.splits_and_exists_rootSet_equiv_of_separable_map hh hsep hsplit
      (Ideal.Quotient.mk Q)
  have hinertia : Q.inertia (K ≃ₐ[ℚ] K) = ⊥ := by
    rw [eq_bot_iff]
    intro τ hτ
    rw [Subgroup.mem_bot]
    refine hgen τ fun x hx ↦ ?_
    have hint : IsIntegral ℤ x := ⟨h, hh, by
      have haev := aeval_eq_zero_of_mem_rootSet hx
      rwa [aeval_def, eval₂_map,
        RingHom.ext_int ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (algebraMap ℤ K)] at haev⟩
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x :=
      ⟨_, IsIntegralClosure.algebraMap_mk' _ _ hint⟩
    have hτx : τ x ∈ (h.map (Int.castRingHom ℚ)).rootSet K := (mem_rootSet_algEquiv τ).mpr hx
    have hτy : algebraMap (𝓞 K) K (τ • y) = τ x := by
      rw [NumberField.algebraMap_smul_eq_apply, hy]
    have hred_eq : e ⟨τ x, hτx⟩ = e ⟨x, hx⟩ := Subtype.ext <| by
      rw [he ⟨τ x, hτx⟩ (τ • y) hτy, he ⟨x, hx⟩ y hy, Ideal.Quotient.eq]
      exact Ideal.mem_inertia.mp hτ y
    exact congrArg Subtype.val (e.injective hred_eq)
  exact ⟨(Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).mpr hinertia,
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (R := ℤ) (G := K ≃ₐ[ℚ] K) Q).mpr
      hinertia⟩

private theorem exists_monic_companion_of_isPIntegral {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable) :
    ∃ (h : Polynomial ℤ) (a : ℤ),
      h.Monic ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ h.discr ∧
      modRootCount f p = modRootCount (h.map (Int.castRingHom ℚ)) p ∧
      ∀ (K : Type*) [Field K] [CharZero K] [Algebra ℚ K],
        ((f.map (algebraMap ℚ K)).Splits →
          ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits) ∧
        (∀ x : K, x ∈ f.rootSet K ↔ (a : K) * x ∈ (h.map (Int.castRingHom ℚ)).rootSet K) := by
  have hp : p.Prime := Fact.out
  have hf0 : f ≠ 0 := fun h0 ↦ hlc (by simp [h0])
  let g := clearDenom f
  have hglc : ¬ (p : ℤ) ∣ g.leadingCoeff := not_dvd_leadingCoeff_clearDenom hp hf hlc
  have hDg : (denomProd f : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_denomProd hp hf
  have hDgQ : (denomProd f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denomProd_pos f).ne'
  by_cases hd0 : f.natDegree = 0
  · refine ⟨1, 1, monic_one, by exact_mod_cast hp.not_dvd_one, ?_, ?_, fun K _ _ _ ↦ ⟨?_, ?_⟩⟩
    · have hdisc1 : (1 : Polynomial ℤ).discr = 1 := by simpa using discr_C (R := ℤ) 1
      rw [hdisc1]; exact_mod_cast hp.not_dvd_one
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp
        ((natDegree_modPPoly_eq hp hf hlc).trans hd0)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact modPPoly_ne_zero_of_not_dvd_leadingCoeff hp hf hlc (by simpa using hc.symm)
      rw [modRootCount_def, modRootCount_def, ← hc]; simp [IsRoot.def, hc0]
    · intro _; simp
    · intro x
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd0
      rw [← hc]; simp [rootSet_C]
  · have hgd : g.natDegree ≠ 0 := by rwa [natDegree_clearDenom]
    let a : ℤ := g.leadingCoeff
    let h : Polynomial ℤ := monicScale g
    have hh_monic : h.Monic := monic_monicScale g
    have ha_ndvd : ¬ (p : ℤ) ∣ a := hglc
    have ha_zmod : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha_rat : (a : ℚ) ≠ 0 := fun h0 ↦ ha_ndvd (by simp [Int.cast_eq_zero.mp h0])
    have hscale : C a * h = g.scaleRoots a := C_leadingCoeff_mul_monicScale hgd
    have hg_sep_zmod : (g.map (Int.castRingHom (ZMod p))).Separable := by
      rw [map_zmod_clearDenom hp hf]
      exact Separable.unit_mul (isUnit_C.mpr hDg.isUnit) hsep
    have hlc_zmod : (Int.castRingHom (ZMod p)) g.leadingCoeff ≠ 0 := by simpa [a] using ha_zmod
    have hh_sep_zmod : (h.map (Int.castRingHom (ZMod p))).Separable := by
      have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hscale
      rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_scaleRoots g a _ hlc_zmod,
        eq_intCast] at hm
      have hsq := squarefree_scaleRoots_of_ne_zero ha_zmod hg_sep_zmod.squarefree
      rw [← hm] at hsq
      exact (PerfectField.separable_iff_squarefree.mpr hsq).of_mul_right
    have hh_disc : ¬ (p : ℤ) ∣ h.discr :=
      (hh_monic.separable_map_zmod_iff_not_dvd_discr p).mp hh_sep_zmod
    have hmod_cnt : modRootCount f p = modRootCount (h.map (Int.castRingHom ℚ)) p := by
      rw [modRootCount_def, modRootCount_def, modPPoly_map_intCast]
      refine Set.ncard_congr (fun x _ ↦ (a : ZMod p) * x) ?_
        (fun _ _ _ _ hxy ↦ mul_left_cancel₀ ha_zmod hxy) ?_
      · intro x hx
        change (h.map (Int.castRingHom (ZMod p))).eval ((a : ZMod p) * x) = 0
        have hev := congrArg (eval ((a : ZMod p) * x))
          (congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hscale)
        rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, eval_mul, eval_C,
          map_scaleRoots g a _ hlc_zmod, eq_intCast, scaleRoots_eval_mul,
          map_zmod_clearDenom hp hf, eval_mul, eval_C, hx.eq_zero, mul_zero, mul_zero] at hev
        exact (mul_eq_zero.mp hev).resolve_left ha_zmod
      · intro y hy
        refine ⟨(a : ZMod p)⁻¹ * y, ?_, mul_inv_cancel_left₀ ha_zmod y⟩
        change (modPPoly f p).eval ((a : ZMod p)⁻¹ * y) = 0
        have hev := congrArg (eval ((a : ZMod p) * ((a : ZMod p)⁻¹ * y)))
          (congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hscale)
        rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast,
          map_scaleRoots g a _ hlc_zmod, eq_intCast, scaleRoots_eval_mul,
          mul_inv_cancel_left₀ ha_zmod, eval_mul, eval_C, hy.eq_zero, mul_zero,
          map_zmod_clearDenom hp hf, eval_mul, eval_C] at hev
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left
          (pow_ne_zero _ ha_zmod))).resolve_left hDg
    refine ⟨h, a, hh_monic, ha_ndvd, hh_disc, hmod_cnt, fun K _ _ _ ↦ ⟨?_, ?_⟩⟩
    · intro hsplit
      have hg_split : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits := by
        rw [map_rat_clearDenom, Polynomial.map_mul, Polynomial.map_C]
        exact Splits.mul (Splits.C _) hsplit
      have hsc_split := hg_split.scaleRoots (algebraMap ℚ K a)
      have ha_alg : algebraMap ℚ K (a : ℚ) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr ha_rat
      have hlcK : ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) g.leadingCoeff ≠ 0 := ha_alg
      have hm := congrArg (Polynomial.map ((algebraMap ℚ K).comp (Int.castRingHom ℚ))) hscale
      rw [Polynomial.map_mul, Polynomial.map_C, map_scaleRoots g a _ hlcK] at hm
      have hrel : C (algebraMap ℚ K a) * ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)) =
          ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).scaleRoots (algebraMap ℚ K a) := by
        simpa [Polynomial.map_map] using hm
      rw [← hrel] at hsc_split
      have hinv := Splits.mul (Splits.C (algebraMap ℚ K a)⁻¹) hsc_split
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha_alg, C_1, one_mul] at hinv
    · intro x
      rw [mem_rootSet_of_ne hf0, mem_rootSet_of_ne (hh_monic.map _).ne_zero]
      have haK : (a : K) ≠ 0 := by exact_mod_cast ha_rat
      have hDK : (denomProd f : K) ≠ 0 := by exact_mod_cast hDgQ
      have hlcQ : (Int.castRingHom ℚ) g.leadingCoeff ≠ 0 := by simpa [a] using ha_rat
      have hrelQ : C (a : ℚ) * h.map (Int.castRingHom ℚ) =
          (C (denomProd f : ℚ) * f).scaleRoots (a : ℚ) := by
        have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hscale
        rwa [Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_scaleRoots g a _ hlcQ,
          eq_intCast, map_rat_clearDenom] at hm
      have heval := congrArg (aeval ((a : ℚ) • x)) hrelQ
      rw [map_mul, aeval_C, scaleRoots_aeval_smul, Algebra.smul_def, Algebra.smul_def,
        map_pow, map_mul, aeval_C] at heval
      have halg_a : algebraMap ℚ K (a : ℚ) = (a : K) := by simp
      have halg_D : algebraMap ℚ K (denomProd f : ℚ) = (denomProd f : K) := by simp
      rw [halg_a, halg_D] at heval
      refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
      · rw [hx, mul_zero, mul_zero] at heval; exact (mul_eq_zero.mp heval).resolve_left haK
      · rw [hy, mul_zero] at heval
        exact (mul_eq_zero.mp ((mul_eq_zero.mp heval.symm).resolve_left
          (pow_ne_zero _ haK))).resolve_left hDK

/-- `f.SplittingField` is Galois over $\mathbb{Q}$ when $f$ has separable non-dropping mod-$p$
reduction. -/
theorem isGalois_splittingField_of_isPIntegral {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable) : IsGalois ℚ f.SplittingField :=
  IsGalois.of_separable_splitting_field (separable_of_separable_modPPoly hf hlc hsep)

/-- Every prime $Q$ of $\mathcal{O}_{f.\mathrm{SplittingField}}$ over $(p)$ is unramified when $f$
is $p$-integral with $p \nmid \mathrm{num}(\mathrm{lc}(f))$ and separable modulo-$p$ reduction. -/
theorem isUnramifiedAt_splittingField_of_isPIntegral {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable)
    (Q : Ideal (𝓞 f.SplittingField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q ∧ Algebra.IsUnramifiedAt ℤ Q := by
  have _ : IsGalois ℚ f.SplittingField := isGalois_splittingField_of_isPIntegral hf hlc hsep
  obtain ⟨h, a, hh_monic, ha_ndvd, hh_disc, _, hhK⟩ :=
    exists_monic_companion_of_isPIntegral hf hlc hsep
  obtain ⟨hh_split_imp, hroot_iff⟩ := hhK f.SplittingField
  refine isUnramifiedAt_of_monic_separable_mod hh_monic
    ((hh_monic.separable_map_zmod_iff_not_dvd_discr p).mpr hh_disc)
    (hh_split_imp (SplittingField.splits f)) (fun τ hτ ↦ ?_) Q
  have ha0 : (a : f.SplittingField) ≠ 0 := fun h0 ↦ ha_ndvd (by simp [Int.cast_eq_zero.mp h0])
  have heq : AlgHom.equalizer τ.toAlgHom (AlgHom.id ℚ f.SplittingField) = ⊤ := by
    rw [eq_top_iff, ← SplittingField.adjoin_rootSet f, Algebra.adjoin_le_iff]
    intro x hx
    have hax := hτ ((a : f.SplittingField) * x) ((hroot_iff x).mp hx)
    rw [map_mul, map_intCast] at hax
    exact mul_left_cancel₀ ha0 hax
  ext y
  exact (heq ▸ trivial : y ∈ AlgHom.equalizer τ.toAlgHom (AlgHom.id ℚ f.SplittingField))

/-- **Sharp $\mathbb{Q}[X]$ Frobenius root-count formula** in any number field $K$ where $f$ splits.
-/
theorem modRootCount_eq_fixedPoints_of_isPIntegral_in_field {f : Polynomial ℚ} {p : ℕ}
    [Fact p.Prime] (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable) {K : Type*} [Field K] [NumberField K]
    (hsplit : (f.map (algebraMap ℚ K)).Splits)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    modRootCount f p = {x ∈ f.rootSet K | σ x = x}.ncard := by
  obtain ⟨h, a, hh_monic, ha_ndvd, hh_disc, hmod_cnt, hhK⟩ :=
    exists_monic_companion_of_isPIntegral hf hlc hsep
  obtain ⟨hh_split_imp, hroot_iff⟩ := hhK K
  rw [hmod_cnt,
    modRootCount_map_intCast_eq_fixedPoints_of_monic hh_monic hh_disc (hh_split_imp hsplit) Q hσ]
  have ha0 : (a : K) ≠ 0 := fun h0 ↦ ha_ndvd (by simp [Int.cast_eq_zero.mp h0])
  refine Set.ncard_congr (fun y _ ↦ (a : K)⁻¹ * y) ?_
    (fun _ _ _ _ hxy ↦ mul_left_cancel₀ (inv_ne_zero ha0) hxy) ?_
  · exact fun y ⟨hy, hσy⟩ ↦ ⟨(hroot_iff ((a : K)⁻¹ * y)).mpr (by rwa [mul_inv_cancel_left₀ ha0]),
      by rw [map_mul, map_inv₀, map_intCast, hσy]⟩
  · exact fun x ⟨hx, hσx⟩ ↦ ⟨(a : K) * x, ⟨(hroot_iff x).mp hx,
      by rw [map_mul, map_intCast, hσx]⟩, inv_mul_cancel_left₀ ha0 x⟩

/-- **Repaired Frobenius root-count lemma on `f.SplittingField`.** -/
theorem modRootCount_eq_fixedPoints_of_isPIntegral {f : Polynomial ℚ} {p : ℕ} [Fact p.Prime]
    (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable)
    (Q : Ideal (𝓞 f.SplittingField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField} (hσ : IsArithFrobAt ℤ σ Q) :
    modRootCount f p = {x ∈ f.rootSet f.SplittingField | σ x = x}.ncard :=
  modRootCount_eq_fixedPoints_of_isPIntegral_in_field hf hlc hsep (SplittingField.splits f) Q hσ

/-- Complex-embedding form of `modRootCount_eq_fixedPoints_of_isPIntegral` along any
$\iota : f.\mathrm{SplittingField} \hookrightarrow \mathbb{C}$. -/
theorem modRootCount_eq_complex_fixedPoints_of_isPIntegral {f : Polynomial ℚ} {p : ℕ}
    [Fact p.Prime] (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f p).Separable)
    (Q : Ideal (𝓞 f.SplittingField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField} (hσ : IsArithFrobAt ℤ σ Q)
    (ι : f.SplittingField →+* ℂ) :
    modRootCount f p =
      {α ∈ f.rootSet ℂ | ∃ x ∈ f.rootSet f.SplittingField, ι x = α ∧ σ x = x}.ncard := by
  rw [ncard_complex_fixedRootSet_eq ι σ]
  exact modRootCount_eq_fixedPoints_of_isPIntegral hf hlc hsep Q hσ

/-- Discriminant-numerator phrasing of `modRootCount_eq_fixedPoints_of_isPIntegral`. -/
theorem modRootCount_eq_fixedPoints_of_not_dvd_discr_num {f : Polynomial ℚ} {p : ℕ}
    [Fact p.Prime] (hf : IsPIntegral f p) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff.num)
    (hdisc : ¬ (p : ℤ) ∣ f.discr.num)
    (Q : Ideal (𝓞 f.SplittingField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField} (hσ : IsArithFrobAt ℤ σ Q) :
    modRootCount f p = {x ∈ f.rootSet f.SplittingField | σ x = x}.ncard :=
  modRootCount_eq_fixedPoints_of_isPIntegral hf hlc
    ((separable_modPPoly_iff_not_dvd_discr_num hf hlc).mpr hdisc) Q hσ

/-- Chebotarev Artin-fibre form of `modRootCount_eq_fixedPoints_of_isPIntegral`. -/
theorem modRootCount_eq_frobFixedRootCount_of_mem_frobeniusPrimeSet {f : Polynomial ℚ}
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hsplit : (f.map (algebraMap ℚ K)).Splits)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hf : IsPIntegral f (Ideal.absNorm v.asIdeal))
    (hlc : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ f.leadingCoeff.num)
    (hsep : (modPPoly f (Ideal.absNorm v.asIdeal)).Separable)
    {C : ConjClasses (K ≃ₐ[ℚ] K)}
    (hv : v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C) :
    modRootCount f (Ideal.absNorm v.asIdeal) = frobFixedRootCount f K C := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  obtain ⟨⟨Q, _, _⟩, hσ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have _ : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; exact Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have _ : Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  rw [frobFixedRootCount_mk]
  exact modRootCount_eq_fixedPoints_of_isPIntegral_in_field hf hlc hsep hsplit Q
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hσ)

/-- Non-degenerate joint-hypothesis witness for `modRootCount_eq_fixedPoints_of_isPIntegral`
using $f(X) = X^2 + 1 \in \mathbb{Q}[X]$ at $p = 5$. -/
theorem witness_modRootCount_eq_fixedPoints_of_isPIntegral :
    let f : Polynomial ℚ := X ^ 2 + 1
    IsPIntegral f 5 ∧ ¬ (5 : ℤ) ∣ f.leadingCoeff.num ∧ ¬ (5 : ℤ) ∣ f.discr.num ∧
      (modPPoly f 5).Separable ∧
      ∃ (Q : Ideal (𝓞 f.SplittingField)) (_ : Q.IsPrime)
          (_ : Q.LiesOver (Ideal.span {(5 : ℤ)}))
          (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField),
        IsArithFrobAt ℤ σ Q ∧ modRootCount f 5 = 2 ∧
          {x ∈ f.rootSet f.SplittingField | σ x = x}.ncard = 2 := by
  dsimp only
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf_int : IsPIntegral (X ^ 2 + 1) 5 := (by simp : (X ^ 2 + 1 : Polynomial ℚ) =
    (X ^ 2 + 1 : Polynomial ℤ).map (Int.castRingHom ℚ)) ▸ isPIntegral_map_intCast _ 5
  have hf_lc : ¬ (5 : ℤ) ∣ (X ^ 2 + 1 : Polynomial ℚ).leadingCoeff.num := by
    rw [(by rw [Monic, Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some
      (by compute_degree! : (X ^ 2 + 1 : Polynomial ℚ).degree = 2)]; simp [coeff_one] :
      (X ^ 2 + 1 : Polynomial ℚ).Monic).leadingCoeff]; decide
  have hf_disc : ¬ (5 : ℤ) ∣ (X ^ 2 + 1 : Polynomial ℚ).discr.num := by
    rw [(by rw [Polynomial.discr_eq_discrim_of_degree_eq_two
      (by compute_degree! : (X ^ 2 + 1 : Polynomial ℚ).degree = 2)]; simp [discrim, coeff_one] :
      (X ^ 2 + 1 : Polynomial ℚ).discr = -4)]; decide
  have hmod_cnt : modRootCount (X ^ 2 + 1) 5 = 2 := by
    have hset : {x : ZMod 5 | (modPPoly (X ^ 2 + 1) 5).IsRoot x} = {2, 3} := by
      ext x; rw [Set.mem_ofPred_eq, (by rw [(by simp : (X ^ 2 + 1 : Polynomial ℚ) =
        (X ^ 2 + 1 : Polynomial ℤ).map (Int.castRingHom ℚ)), modPPoly_map_intCast]; simp :
        modPPoly (X ^ 2 + 1) 5 = X ^ 2 + 1), IsRoot.def, eval_add, eval_pow, eval_X, eval_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact (by decide +revert : ∀ y : ZMod 5, y ^ 2 + 1 = 0 ↔ y = 2 ∨ y = 3) x
    have h23 : (2 : ZMod 5) ≠ 3 := fun h ↦ by cases h
    rw [modRootCount_def, hset, Set.ncard_pair h23]
  have hf_sep : (modPPoly (X ^ 2 + 1) 5).Separable :=
    (separable_modPPoly_iff_not_dvd_discr_num hf_int hf_lc).mpr hf_disc
  have _ : IsGalois ℚ (X ^ 2 + 1 : Polynomial ℚ).SplittingField :=
    isGalois_splittingField_of_isPIntegral hf_int hf_lc hf_sep
  have _ : (Ideal.span {(5 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (Nat.prime_iff_prime_int.mp (by decide))
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (Ideal.span {(5 : ℤ)}).nonempty_primesOver
    (S := 𝓞 (X ^ 2 + 1 : Polynomial ℚ).SplittingField)
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver
    (K := (X ^ 2 + 1 : Polynomial ℚ).SplittingField) (p := 5) Q
  exact ⟨hf_int, hf_lc, hf_disc, hf_sep, Q, hQp, hQlo, σ, hσ, hmod_cnt,
    (modRootCount_eq_fixedPoints_of_isPIntegral hf_int hf_lc hf_sep Q hσ).symm.trans hmod_cnt⟩

/-! ### 5. Counterexample when $p$ divides the leading coefficient (`2 X^2 + X + 1` at `p = 2`) -/

/-- Counterexample polynomial $2 X^2 + X + 1 \in \mathbb{Q}[X]$ at $p = 2$. -/
@[expose]
noncomputable def lemmaGaloisCounterexamplePoly : Polynomial ℚ :=
  2 * X ^ 2 + X + 1

theorem lemmaGaloisCounterexamplePoly_def :
    lemmaGaloisCounterexamplePoly = 2 * X ^ 2 + X + 1 := rfl

private lemma lemmaGaloisCounterexamplePoly_eq_map :
    lemmaGaloisCounterexamplePoly = (2 * X ^ 2 + X + 1 : Polynomial ℤ).map (Int.castRingHom ℚ) := by
  simp [lemmaGaloisCounterexamplePoly]

private lemma aeval_scaled_counterexample {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    aeval (2 * x) ((X ^ 2 + X + 2 : Polynomial ℤ).map (Int.castRingHom ℚ)) =
      2 * aeval x lemmaGaloisCounterexamplePoly := by
  rw [lemmaGaloisCounterexamplePoly_def]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
    map_add, map_mul, map_pow, aeval_X, aeval_one, map_ofNat]
  ring

/-- `lemmaGaloisCounterexamplePoly` is $2$-integral, has discriminant $-7$ coprime to $2$, has $1$
root modulo $2$, has Galois splitting field $K$ unramified above $2$, and every Frobenius
$\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ above $2$ equals $1$ and fixes $2 \neq 1$ roots in $K$. -/
theorem counterexample_lemma_galois_leadingCoeff_dvd :
    let f := lemmaGaloisCounterexamplePoly
    let K := f.SplittingField
    IsPIntegral f 2 ∧ f.discr = -7 ∧ ¬ (2 : ℤ) ∣ f.discr.num ∧
      modPRat 2 f.discr ≠ 0 ∧ modRootCount f 2 = 1 ∧
      ∃ (_ : IsGalois ℚ K) (Q : Ideal (𝓞 K)) (_ : Q.IsPrime)
          (_ : Q.LiesOver (Ideal.span {(2 : ℤ)})),
        Algebra.IsUnramifiedAt ℤ Q ∧ Algebra.IsUnramifiedAt (𝓞 ℚ) Q ∧
        (∃ σ : K ≃ₐ[ℚ] K, IsArithFrobAt ℤ σ Q) ∧
        ∀ σ : K ≃ₐ[ℚ] K, IsArithFrobAt ℤ σ Q →
          σ = 1 ∧ {x ∈ f.rootSet K | σ x = x}.ncard = 2 ∧
          modRootCount f 2 ≠ {x ∈ f.rootSet K | σ x = x}.ncard := by
  dsimp only
  have hf_int : IsPIntegral lemmaGaloisCounterexamplePoly 2 := by
    rw [lemmaGaloisCounterexamplePoly_eq_map]; exact isPIntegral_map_intCast _ 2
  have hf_deg : lemmaGaloisCounterexamplePoly.degree = 2 := by
    rw [lemmaGaloisCounterexamplePoly_def]; compute_degree!
  have hf_natDeg : lemmaGaloisCounterexamplePoly.natDegree = 2 :=
    natDegree_eq_of_degree_eq_some hf_deg
  have hf_discr : lemmaGaloisCounterexamplePoly.discr = -7 := by
    have h2 : (2 : Polynomial ℚ) = C 2 := rfl
    rw [Polynomial.discr_eq_discrim_of_degree_eq_two hf_deg, lemmaGaloisCounterexamplePoly_def, h2]
    simp [discrim, coeff_X, coeff_one]; norm_num
  have hdisc_ndvd : ¬ (2 : ℤ) ∣ lemmaGaloisCounterexamplePoly.discr.num := by
    rw [hf_discr]; norm_num
  have hdisc_mod : modPRat 2 lemmaGaloisCounterexamplePoly.discr ≠ 0 := by
    rw [hf_discr]; exact mt (modPRat_eq_zero_iff Nat.prime_two (by norm_num)).mp (by norm_num)
  have hmod_poly : modPPoly lemmaGaloisCounterexamplePoly 2 = X + 1 := by
    rw [lemmaGaloisCounterexamplePoly_eq_map, modPPoly_map_intCast]
    ext n; rcases n with _ | _ | _ | n <;>
      simp [(by decide : (2 : ZMod 2) = 0), coeff_X, coeff_one]
  have hmod_cnt : modRootCount lemmaGaloisCounterexamplePoly 2 = 1 := by
    have hset : {x : ZMod 2 | (modPPoly lemmaGaloisCounterexamplePoly 2).IsRoot x} = {1} := by
      ext x
      rw [Set.mem_ofPred_eq, hmod_poly, IsRoot.def, eval_add, eval_X, eval_one,
        Set.mem_singleton_iff, add_eq_zero_iff_eq_neg]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      rw [hneg1]
    rw [modRootCount_def, hset, Set.ncard_singleton]
  have hf0 : lemmaGaloisCounterexamplePoly ≠ 0 := fun h0 ↦ absurd (h0 ▸ hf_deg) (by simp)
  have hf_sep : lemmaGaloisCounterexamplePoly.Separable :=
    (Polynomial.discr_ne_zero_iff hf0).mp (by rw [hf_discr]; norm_num)
  have hgal : IsGalois ℚ lemmaGaloisCounterexamplePoly.SplittingField :=
    IsGalois.of_separable_splitting_field hf_sep
  let g : Polynomial ℤ := X ^ 2 + X + C 2
  have hg_deg : g.degree = 2 := by dsimp [g]; compute_degree!
  have hg_natDeg : g.natDegree = 2 := natDegree_eq_of_degree_eq_some hg_deg
  have hg_monic : g.Monic := by
    rw [Monic, Polynomial.leadingCoeff, hg_natDeg]; dsimp [g]; simp [coeff_X]
  have hg_discr : g.discr = -7 := by
    rw [Polynomial.discr_eq_discrim_of_degree_eq_two hg_deg]
    dsimp [g]; simp [discrim, coeff_X]
  have hg_ndvd : ¬ (2 : ℤ) ∣ g.discr := by rw [hg_discr]; norm_num
  have hg_sep_rat : (g.map (Int.castRingHom ℚ)).Separable :=
    (hg_monic.discr_ne_zero_iff_separable_map ℚ).mp (by rw [hg_discr]; norm_num)
  set K := lemmaGaloisCounterexamplePoly.SplittingField
  have hg_split : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits := by
    have hsc := (SplittingField.splits lemmaGaloisCounterexamplePoly).scaleRoots 2
    have hfk_deg : (lemmaGaloisCounterexamplePoly.map (algebraMap ℚ K)).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hf_natDeg]
    have hrel : (lemmaGaloisCounterexamplePoly.map (algebraMap ℚ K)).scaleRoots 2 =
        C 2 * ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)) := by
      have h2 : (2 : Polynomial ℚ) = C 2 := rfl
      ext n; rw [coeff_scaleRoots, hfk_deg, coeff_C_mul]
      rcases n with _ | _ | _ | n <;>
        norm_num [g, lemmaGaloisCounterexamplePoly_def, h2, coeff_X, coeff_one]
    rw [hrel] at hsc
    have hinv := Splits.mul (Splits.C (2⁻¹ : K)) hsc
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), C_1, one_mul] at hinv
  have hroot_iff : ∀ x : K, x ∈ lemmaGaloisCounterexamplePoly.rootSet K ↔
      2 * x ∈ (g.map (Int.castRingHom ℚ)).rootSet K := fun x ↦ by
    have hg_eq : g = X ^ 2 + X + 2 := rfl
    rw [mem_rootSet_of_ne hf0, mem_rootSet_of_ne (hg_monic.map _).ne_zero, hg_eq,
      aeval_scaled_counterexample x, mul_eq_zero, or_iff_right (two_ne_zero : (2 : K) ≠ 0)]
  have hgen : ∀ τ : K ≃ₐ[ℚ] K,
      (∀ y ∈ (g.map (Int.castRingHom ℚ)).rootSet K, τ y = y) → τ = 1 := fun τ hτ ↦ by
    have heq : AlgHom.equalizer τ.toAlgHom (AlgHom.id ℚ K) = ⊤ := by
      rw [eq_top_iff, ← SplittingField.adjoin_rootSet lemmaGaloisCounterexamplePoly,
        Algebra.adjoin_le_iff]
      intro x hx
      have h2x := hτ (2 * x) ((hroot_iff x).mp hx)
      rw [map_mul, map_ofNat] at h2x
      exact mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) h2x
    ext y; exact (heq ▸ trivial : y ∈ AlgHom.equalizer τ.toAlgHom (AlgHom.id ℚ K))
  have hg_mod_cnt : modRootCount (g.map (Int.castRingHom ℚ)) 2 = 2 := by
    have hgp : g.map (Int.castRingHom (ZMod 2)) = X ^ 2 + X := by
      ext n; rcases n with _ | _ | _ | n <;>
        simp [g, coeff_X, (by decide : (2 : ZMod 2) = 0)]
    have hset : {x : ZMod 2 | (modPPoly (g.map (Int.castRingHom ℚ)) 2).IsRoot x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, modPPoly_map_intCast, hgp, IsRoot.def,
        eval_add, eval_pow, eval_X]
      fin_cases x <;> decide
    rw [modRootCount_def, hset, Set.ncard_univ, Nat.card_zmod]
  have _ : (Ideal.span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (Ideal.span {(2 : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  obtain ⟨hunram_OQ, hunram_Z⟩ := isUnramifiedAt_of_monic_separable_mod hg_monic
    ((hg_monic.separable_map_zmod_iff_not_dvd_discr 2).mpr hg_ndvd) hg_split hgen Q
  obtain ⟨σ₀, hσ₀⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := K) (p := 2) Q
  refine ⟨hf_int, hf_discr, hdisc_ndvd, hdisc_mod, hmod_cnt,
    hgal, Q, hQp, hQlo, hunram_Z, hunram_OQ, ⟨σ₀, hσ₀⟩, fun σ hσ ↦ ?_⟩
  have hfix_g_cnt : {y ∈ (g.map (Int.castRingHom ℚ)).rootSet K | σ y = y}.ncard = 2 := by
    rw [← modRootCount_map_intCast_eq_fixedPoints_of_monic hg_monic hg_ndvd hg_split Q hσ,
      hg_mod_cnt]
  have hg_card : ((g.map (Int.castRingHom ℚ)).rootSet K).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hg_sep_rat hg_split,
      natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hg_natDeg]
  have hsub_eq := Set.eq_of_subset_of_ncard_le
    (s := {y ∈ (g.map (Int.castRingHom ℚ)).rootSet K | σ y = y})
    (fun _ hy ↦ hy.1) (by rw [hfix_g_cnt, hg_card]) (Set.toFinite _)
  have hσ1 : σ = 1 := hgen σ fun y hy ↦ (hsub_eq ▸ hy).2
  have hf_card : {x ∈ lemmaGaloisCounterexamplePoly.rootSet K | σ x = x}.ncard = 2 := by
    have hset_eq : {x ∈ lemmaGaloisCounterexamplePoly.rootSet K | σ x = x} =
        lemmaGaloisCounterexamplePoly.rootSet K := by ext x; simp [hσ1]
    rw [hset_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hf_sep
        (SplittingField.splits lemmaGaloisCounterexamplePoly), hf_natDeg]
  exact ⟨hσ1, hf_card, by rw [hmod_cnt, hf_card]; decide⟩

end Papers.arxiv_2210_13735
