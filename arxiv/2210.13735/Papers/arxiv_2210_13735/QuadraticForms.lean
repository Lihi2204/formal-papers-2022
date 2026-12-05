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

public import Papers.arxiv_2210_13735.FrobeniusRoots
public import Papers.arxiv_2210_13735.RealRoots
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic

/-!
# Positive Definite Binary Quadratic Forms, Prime Covering, and Uncovered-Prime Density Bounds

This module formalizes the binary-quadratic-form results and prime-covering applications, proving
under standard Lean axioms that no finite set of positive definite integral binary quadratic
forms has nontrivial zeros modulo all sufficiently large primes (hence cannot represent all
sufficiently large primes), contrasting this with the indefinite three-form cover
$\{x^2 + y^2, x^2 + 2 y^2, x^2 - 2 y^2\}$ of all primes, establishing the exact $1 / 2$ density of
primes ruled out by the discriminant square condition for any single definite form, and proving the
quantitative $1 / 2^n$ lower density bound for primes missed by $n$ positive definite binary
quadratic forms.

## Main declarations

* `Papers.«arxiv-2210.13735».IsPosDef`, `Represents`, `HasNontrivialModZero`: positive
  definiteness, integer representation, and nontrivial modulo-$p$ solvability for
  `TauCeti.BinaryQuadraticForm ℤ`, together with `isPosDef_iff_discrim_lt_zero_and_a_pos`,
  `c_pos_of_isPosDef`, `mem_tauCeti_posDef_iff`, `hasNontrivialModZero_of_represents_prime`,
  `isSquare_discrim_mod_of_hasNontrivialModZero`, and
  `hasNontrivialModZero_iff_isSquare_discrim_mod`.
* `Papers.«arxiv-2210.13735».dehomogIntPoly` and `dehomogPoly`: dehomogenization
  $a X^2 + b X + c$ over $\mathbb{Z}$ and $\mathbb{Q}$, with
  `hasRootMod_dehomogPoly_imp_hasNontrivialModZero`,
  `hasNontrivialModZero_iff_hasRootMod_dehomogPoly` (for $p \nmid a$), boundary witness
  `dehomog_counterexample_at_dvd_a` for $2 x^2 + y^2$ at $p = 2$, and
  `not_isRoot_real_dehomogPoly_of_discrim_lt_zero`.
* `Papers.«arxiv-2210.13735».not_eventually_exists_isPosDef_hasNontrivialModZero`,
  `not_eventually_exists_discrim_lt_zero_hasNontrivialModZero`,
  `not_forall_prime_exists_isPosDef_hasNontrivialModZero`,
  `not_eventually_exists_isPosDef_represents_prime`, and
  `not_forall_prime_exists_isPosDef_represents`: impossibility of covering large primes (modulo $p$
  or by integer representation) with finitely many positive definite binary quadratic forms.
* `Papers.«arxiv-2210.13735».formXSqAddYSq`, `formXSqAddTwoYSq`, `formXSqSubTwoYSq`,
  `indefinitePrimeCoverSet`, and `forall_prime_exists_mem_indefinitePrimeCoverSet_represents`:
  every prime $p$ is represented by one of $x^2 + y^2$, $x^2 + 2 y^2$, or $x^2 - 2 y^2$.
* `Papers.«arxiv-2210.13735».prodDehomogPoly`, `card_gal_prodDehomogPoly_le_two_pow`,
  `uncoveredModZeroPrimeSet`, `uncoveredReprPrimeSet`,
  `galFixedRootDensity_dehomogPoly_of_discrim_lt_zero`,
  `hasDensity_uncoveredModZeroPrimeSet_singleton`,
  `hasDensity_not_isSquare_discrim_mod`, `hasDensity_not_isSquare_discrim_mod_of_isPosDef`,
  `hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow`,
  `isLowerDirichletDensityBound_uncoveredReprPrimeSet`,
  `eventually_lt_primeCount_ratio_uncoveredReprPrimeSet`, and indexed $n$-form specializations
  `isLowerDirichletDensityBound_uncovered_fin` and
  `eventually_lt_primeCount_ratio_uncovered_fin`: single-form half-prime discriminant density,
  multiquadratic Galois order bound $\le 2^n$, and proportion $\ge 1 / 2^n$ of uncovered primes,
  with sharpness at $n = 1$ via `sharpness_uncovered_density_formXSqAddYSq` and non-degenerate
  two-form witness `witness_two_posDef_forms`.

## Source correspondence

* Binary quadratic form definitions, necessary prime-representation conditions, and the single-form
  half-prime discriminant density claim (`arXiv:2210.13735v2`, Section 1): formalized as `IsPosDef`,
  `isPosDef_iff_discrim_lt_zero_and_a_pos`, `Represents`, `HasNontrivialModZero`,
  `hasNontrivialModZero_of_represents_prime`, `isSquare_discrim_mod_of_hasNontrivialModZero`,
  `hasNontrivialModZero_iff_isSquare_discrim_mod`,
  `galFixedRootDensity_dehomogPoly_of_discrim_lt_zero`,
  `hasDensity_uncoveredModZeroPrimeSet_singleton`, `hasDensity_not_isSquare_discrim_mod`, and
  `hasDensity_not_isSquare_discrim_mod_of_isPosDef`.
* Indefinite prime-covering example $\{x^2 + y^2, x^2 + 2 y^2, x^2 - 2 y^2\}$
  (`arXiv:2210.13735v2`, Section 1): formalized as `indefinitePrimeCoverSet` and
  `forall_prime_exists_mem_indefinitePrimeCoverSet_represents`.
* Theorem 1.2, its dehomogenization proof, and prime-covering corollary
  (`arXiv:2210.13735v2`, Sections 1 and 3): formalized as `dehomogPoly`,
  `hasNontrivialModZero_iff_hasRootMod_dehomogPoly`,
  `not_eventually_exists_isPosDef_hasNontrivialModZero`, and
  `not_forall_prime_exists_isPosDef_represents` (noting that the single-prime equivalence between a
  nontrivial solution of $a x^2 + b x y + c y^2 \equiv 0 \pmod{p}$ and a root of
  $a t^2 + b t + c \equiv 0 \pmod{p}$ holds whenever $p \nmid a$, hence for all sufficiently large
  primes $p$ when $a \neq 0$, while `dehomog_counterexample_at_dvd_a` witnesses the boundary case
  $p \mid a$).
* Multiquadratic splitting-field degree and $1 / 2^n$ uncovered-prime density remark
  (`arXiv:2210.13735v2`, Section 3): formalized as `card_gal_prodDehomogPoly_le_two_pow`,
  `finrank_splittingField_prodDehomogPoly_le_two_pow`,
  `hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow`,
  `isLowerDirichletDensityBound_uncoveredReprPrimeSet`,
  `eventually_lt_primeCount_ratio_uncoveredReprPrimeSet`,
  `isLowerDirichletDensityBound_uncovered_fin`, and
  `eventually_lt_primeCount_ratio_uncovered_fin`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_13735

open Polynomial Filter
open scoped NumberField symmDiff Topology
open IsDedekindDomain (HeightOneSpectrum)

/-! ### 1. Positive definiteness, representation, and nontrivial modular zeros -/

/-- An integral binary quadratic form $f(x, y) = a x^2 + b x y + c y^2$ is positive definite if
$f(x, y) > 0$ for all $(x, y) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$. -/
@[expose]
def IsPosDef (f : TauCeti.BinaryQuadraticForm ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y

theorem isPosDef_def (f : TauCeti.BinaryQuadraticForm ℤ) :
    IsPosDef f = ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y := rfl

/-- Pointwise characterization of `IsPosDef`. -/
@[grind =]
theorem isPosDef_iff {f : TauCeti.BinaryQuadraticForm ℤ} :
    IsPosDef f ↔ ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y := Iff.rfl

/-- A positive definite integral binary quadratic form has positive leading coefficient $a > 0$. -/
theorem a_pos_of_isPosDef {f : TauCeti.BinaryQuadraticForm ℤ} (hf : IsPosDef f) : 0 < f.a := by
  simpa using hf 1 0 (Or.inl one_ne_zero)

/-- A positive definite integral binary quadratic form has positive last coefficient $c > 0$. -/
theorem c_pos_of_isPosDef {f : TauCeti.BinaryQuadraticForm ℤ} (hf : IsPosDef f) : 0 < f.c := by
  simpa using hf 0 1 (Or.inr one_ne_zero)

/-- A positive definite integral binary quadratic form is nonnegative on all of $\mathbb{Z}^2$. -/
theorem eval_nonneg_of_isPosDef {f : TauCeti.BinaryQuadraticForm ℤ} (hf : IsPosDef f)
    (x y : ℤ) : 0 ≤ f.eval x y := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    simp [TauCeti.BinaryQuadraticForm.eval_def]
  · rw [not_and_or] at hxy
    exact (hf x y hxy).le

/-- Any binary quadratic form with negative discriminant has nonzero leading coefficient. -/
theorem a_ne_zero_of_discrim_lt_zero {f : TauCeti.BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) : f.a ≠ 0 := by
  intro ha
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, ha] at hD
  nlinarith [sq_nonneg f.b]

/-- **Discriminant criterion for positive definiteness.** An integral binary quadratic form
$f(x, y) = a x^2 + b x y + c y^2$ is positive definite if and only if $f.\mathrm{discrim} < 0$
(that is, $D = 4 a c - b^2 > 0$) and $a > 0$. -/
theorem isPosDef_iff_discrim_lt_zero_and_a_pos {f : TauCeti.BinaryQuadraticForm ℤ} :
    IsPosDef f ↔ f.discrim < 0 ∧ 0 < f.a := by
  refine ⟨fun hf ↦ ?_, fun ⟨hD, ha⟩ x y hxy ↦ ?_⟩
  · have ha : 0 < f.a := a_pos_of_isPosDef hf
    have hval : 0 < f.eval (-f.b) (2 * f.a) := hf (-f.b) (2 * f.a) (Or.inr (by omega))
    have hid : f.eval (-f.b) (2 * f.a) = -f.a * f.discrim := by
      rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
      ring
    exact ⟨by nlinarith, ha⟩
  · by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := hxy.resolve_right (by decide)
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      rw [TauCeti.BinaryQuadraticForm.eval_def]
      nlinarith
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hid : 4 * f.a * f.eval x y =
          (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 := by
        rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
        ring
      nlinarith [sq_nonneg (2 * f.a * x + f.b * y)]

/-- Compatibility between `IsPosDef` and `TauCeti.BinaryQuadraticForm.posDef D` for positive
discriminant parameter $D > 0$. -/
theorem mem_tauCeti_posDef_iff {D : ℕ} [NeZero D] {f : TauCeti.BinaryQuadraticForm ℤ} :
    f ∈ TauCeti.BinaryQuadraticForm.posDef D ↔ f.discrim = -(D : ℤ) ∧ IsPosDef f := by
  have hDpos : 0 < (D : ℤ) := Nat.cast_pos.mpr (NeZero.pos D)
  rw [TauCeti.BinaryQuadraticForm.mem_posDef, isPosDef_iff_discrim_lt_zero_and_a_pos]
  omega

/-- An integral binary quadratic form $f$ represents an integer $n$ if $f(m, k) = n$ for some
$m, k \in \mathbb{Z}$. -/
@[expose]
def Represents (f : TauCeti.BinaryQuadraticForm ℤ) (n : ℤ) : Prop :=
  ∃ m k : ℤ, f.eval m k = n

theorem represents_def (f : TauCeti.BinaryQuadraticForm ℤ) (n : ℤ) :
    Represents f n = ∃ m k : ℤ, f.eval m k = n := rfl

/-- Existential characterization of `Represents`. -/
@[grind =]
theorem represents_iff {f : TauCeti.BinaryQuadraticForm ℤ} {n : ℤ} :
    Represents f n ↔ ∃ m k : ℤ, f.eval m k = n := Iff.rfl

/-- An integral binary quadratic form $f$ has a nontrivial zero modulo $p$ if there exists
$(x, y) \in (\mathbb{Z}/p\mathbb{Z})^2 \setminus \{(0, 0)\}$ with $f(x, y) \equiv 0 \pmod{p}$. -/
@[expose]
def HasNontrivialModZero (f : TauCeti.BinaryQuadraticForm ℤ) (p : ℕ) : Prop :=
  ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ (f.map (Int.castRingHom (ZMod p))).eval x y = 0

theorem hasNontrivialModZero_def (f : TauCeti.BinaryQuadraticForm ℤ) (p : ℕ) :
    HasNontrivialModZero f p =
      ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ (f.map (Int.castRingHom (ZMod p))).eval x y = 0 := rfl

/-- Existential characterization of `HasNontrivialModZero`. -/
@[grind =]
theorem hasNontrivialModZero_iff {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ} :
    HasNontrivialModZero f p ↔
      ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ (f.map (Int.castRingHom (ZMod p))).eval x y = 0 := Iff.rfl

/-- Integer-divisibility characterization of `HasNontrivialModZero` at a prime $p$. -/
theorem hasNontrivialModZero_iff_exists_int_dvd {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ}
    (hp : p.Prime) :
    HasNontrivialModZero f p ↔
      ∃ m k : ℤ, (¬ (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ k) ∧ (p : ℤ) ∣ f.eval m k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hasNontrivialModZero_iff]
  constructor
  · rintro ⟨x, y, hxy, heval⟩
    refine ⟨(x.val : ℤ), (y.val : ℤ), ?_, ?_⟩
    · simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hxy
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast :=
        TauCeti.BinaryQuadraticForm.eval_map (Int.castRingHom (ZMod p)) f (x.val : ℤ) (y.val : ℤ)
      simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
      exact hcast.symm.trans heval
  · rintro ⟨m, k, hndvd, hdvd⟩
    refine ⟨(m : ZMod p), (k : ZMod p), ?_, ?_⟩
    · simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hndvd
    · have hcast := TauCeti.BinaryQuadraticForm.eval_map (Int.castRingHom (ZMod p)) f m k
      simp only [Int.coe_castRingHom] at hcast
      rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd

/-- **First necessary condition for representing a prime.** If an integral binary quadratic form
$f$ represents a prime $p$, then $f(x, y) \equiv 0 \pmod{p}$ has a nontrivial solution. -/
theorem hasNontrivialModZero_of_represents_prime {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ}
    (hp : p.Prime) (hrep : Represents f (p : ℤ)) : HasNontrivialModZero f p := by
  obtain ⟨m, k, hmk⟩ := hrep
  refine (hasNontrivialModZero_iff_exists_int_dvd hp).mpr ⟨m, k, ?_, ⟨1, by omega⟩⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨m₁, rfl⟩, ⟨k₁, rfl⟩⟩ := hboth
  have hsq : (p : ℤ) ^ 2 * f.eval m₁ k₁ = (p : ℤ) := by
    calc
      (p : ℤ) ^ 2 * f.eval m₁ k₁ = f.eval ((p : ℤ) * m₁) ((p : ℤ) * k₁) := by
        simp only [TauCeti.BinaryQuadraticForm.eval_def]
        ring
      _ = (p : ℤ) := hmk
  have hdvd_int : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
    rw [Nat.cast_pow]
    exact ⟨f.eval m₁ k₁, hsq.symm⟩
  have hdvd_nat : p ^ 2 ∣ p := Int.ofNat_dvd.mp hdvd_int
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd_nat
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- **Second necessary condition for representing a prime.** If $f(x, y) \equiv 0 \pmod{p}$ has a
nontrivial solution for a prime $p$, then the discriminant $f.\mathrm{discrim} = b^2 - 4 a c$ is a
square in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem isSquare_discrim_mod_of_hasNontrivialModZero {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ}
    (hp : p.Prime) (h : HasNontrivialModZero f p) :
    IsSquare (f.discrim : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy, heval⟩ := h
  set a : ZMod p := (f.a : ZMod p)
  set b : ZMod p := (f.b : ZMod p)
  set c : ZMod p := (f.c : ZMod p)
  have hdisc : (f.discrim : ZMod p) = b ^ 2 - 4 * a * c := by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim, a, b, c]
  have heq : a * x ^ 2 + b * x * y + c * y ^ 2 = 0 := by
    simpa [TauCeti.BinaryQuadraticForm.eval_def, a, b, c] using heval
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
    have ha0 : a = 0 := by
      rw [hy] at heq
      simp only [mul_zero, add_zero, zero_pow two_ne_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_right (pow_ne_zero 2 hx)
    refine ⟨b, ?_⟩
    rw [hdisc, ha0]
    ring
  · refine ⟨(2 * a * x + b * y) * y⁻¹, ?_⟩
    have hid : (b ^ 2 - 4 * a * c) * y ^ 2 =
        (2 * a * x + b * y) ^ 2 - 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by ring
    rw [heq, mul_zero, sub_zero] at hid
    have hy2 : y ^ 2 * (y⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
    rw [hdisc]
    calc
      b ^ 2 - 4 * a * c = (b ^ 2 - 4 * a * c) * (y ^ 2 * (y⁻¹) ^ 2) := by rw [hy2, mul_one]
      _ = ((b ^ 2 - 4 * a * c) * y ^ 2) * (y⁻¹) ^ 2 := by ring
      _ = (2 * a * x + b * y) ^ 2 * (y⁻¹) ^ 2 := by rw [hid]
      _ = ((2 * a * x + b * y) * y⁻¹) * ((2 * a * x + b * y) * y⁻¹) := by ring

/-- **Discriminant-square equivalence modulo an odd prime.** For an odd prime $p$ not dividing
the leading coefficient $a$ of $f$, $f(x, y) \equiv 0 \pmod{p}$ has a nontrivial solution if and
only if $f.\mathrm{discrim}$ is a square in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem hasNontrivialModZero_iff_isSquare_discrim_mod {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : ¬ (p : ℤ) ∣ f.a) :
    HasNontrivialModZero f p ↔ IsSquare (f.discrim : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨isSquare_discrim_mod_of_hasNontrivialModZero hp, fun ⟨r, hr⟩ ↦ ?_⟩
  have ha_ne : (f.a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hp_ge := hp.two_le
    omega
  refine ⟨r - (f.b : ZMod p), 2 * (f.a : ZMod p), Or.inr (mul_ne_zero h2_ne ha_ne), ?_⟩
  have hdisc : (f.discrim : ZMod p) =
      (f.b : ZMod p) ^ 2 - 4 * (f.a : ZMod p) * (f.c : ZMod p) := by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hrr : r * r = (f.b : ZMod p) ^ 2 - 4 * (f.a : ZMod p) * (f.c : ZMod p) :=
    hr.symm.trans hdisc
  have heval : (f.map (Int.castRingHom (ZMod p))).eval (r - (f.b : ZMod p))
      (2 * (f.a : ZMod p)) =
      (f.a : ZMod p) *
        (r * r - ((f.b : ZMod p) ^ 2 - 4 * (f.a : ZMod p) * (f.c : ZMod p))) := by
    simp only [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.map_a,
      TauCeti.BinaryQuadraticForm.map_b, TauCeti.BinaryQuadraticForm.map_c, Int.coe_castRingHom]
    ring
  rw [heval, hrr, sub_self, mul_zero]

/-! ### 2. Dehomogenization bridge between binary quadratic forms and unary polynomials -/

/-- Integer dehomogenization $f(X, 1) = a X^2 + b X + c \in \mathbb{Z}[X]$ of an integral binary
quadratic form $f(x, y) = a x^2 + b x y + c y^2$. -/
@[expose]
noncomputable def dehomogIntPoly (f : TauCeti.BinaryQuadraticForm ℤ) : Polynomial ℤ :=
  C f.a * X ^ 2 + C f.b * X + C f.c

theorem dehomogIntPoly_def (f : TauCeti.BinaryQuadraticForm ℤ) :
    dehomogIntPoly f = C f.a * X ^ 2 + C f.b * X + C f.c := rfl

/-- Rational dehomogenization $f(X, 1) = a X^2 + b X + c \in \mathbb{Q}[X]$ of an integral binary
quadratic form $f$. -/
@[expose]
noncomputable def dehomogPoly (f : TauCeti.BinaryQuadraticForm ℤ) : Polynomial ℚ :=
  (dehomogIntPoly f).map (Int.castRingHom ℚ)

theorem dehomogPoly_def (f : TauCeti.BinaryQuadraticForm ℤ) :
    dehomogPoly f = (dehomogIntPoly f).map (Int.castRingHom ℚ) := rfl

/-- Explicit coefficient formula for `dehomogPoly f` in $\mathbb{Q}[X]$. -/
theorem dehomogPoly_eq (f : TauCeti.BinaryQuadraticForm ℤ) :
    dehomogPoly f = C (f.a : ℚ) * X ^ 2 + C (f.b : ℚ) * X + C (f.c : ℚ) := by
  simp [dehomogPoly_def, dehomogIntPoly_def]

/-- Every integer dehomogenization has `natDegree ≤ 2`. -/
theorem natDegree_dehomogIntPoly_le (f : TauCeti.BinaryQuadraticForm ℤ) :
    (dehomogIntPoly f).natDegree ≤ 2 := by
  rw [dehomogIntPoly_def]
  compute_degree!

/-- Every rational dehomogenization has `natDegree ≤ 2`. -/
theorem natDegree_dehomogPoly_le (f : TauCeti.BinaryQuadraticForm ℤ) :
    (dehomogPoly f).natDegree ≤ 2 :=
  natDegree_map_le.trans (natDegree_dehomogIntPoly_le f)

/-- Every rational dehomogenization of an integral binary quadratic form is $p$-integral at every
prime $p$. -/
theorem isPIntegral_dehomogPoly {f : TauCeti.BinaryQuadraticForm ℤ} {p : ℕ} (hp : p.Prime) :
    IsPIntegral (dehomogPoly f) p :=
  isPIntegral_map_intCast_of_prime hp

private lemma eval_map_dehomogIntPoly {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (f : TauCeti.BinaryQuadraticForm ℤ) (t : R) :
    ((dehomogIntPoly f).map φ).eval t = (f.map φ).eval t 1 := by
  simp [dehomogIntPoly_def, TauCeti.BinaryQuadraticForm.eval_def]

private lemma eval_homog_scale {R : Type*} [CommRing R] (g : TauCeti.BinaryQuadraticForm R)
    (x y u : R) : g.eval (x * u) (y * u) = u ^ 2 * g.eval x y := by
  simp only [TauCeti.BinaryQuadraticForm.eval_def]
  ring

/-- Any modular root of `dehomogPoly f` modulo a prime $p$ yields a nontrivial solution to
$f(x, y) \equiv 0 \pmod{p}$ via $(t, 1)$. -/
theorem hasRootMod_dehomogPoly_imp_hasNontrivialModZero {f : TauCeti.BinaryQuadraticForm ℤ}
    {p : ℕ} (hp : p.Prime) (h : HasRootMod (dehomogPoly f) p) :
    HasNontrivialModZero f p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := (hasRootMod_map_intCast_iff hp).mp h
  refine ⟨t, 1, Or.inr one_ne_zero, ?_⟩
  rw [← eval_map_dehomogIntPoly]
  exact ht.eq_zero

/-- **Dehomogenization equivalence modulo $p$.** For any prime $p$ not dividing the leading
coefficient $a$ of $f$, $f(x, y) \equiv 0 \pmod{p}$ has a nontrivial solution if and only if
`dehomogPoly f` has a root modulo $p$. -/
theorem hasNontrivialModZero_iff_hasRootMod_dehomogPoly {f : TauCeti.BinaryQuadraticForm ℤ}
    {p : ℕ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ f.a) :
    HasNontrivialModZero f p ↔ HasRootMod (dehomogPoly f) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨x, y, hxy, heval⟩ ↦ ?_, hasRootMod_dehomogPoly_imp_hasNontrivialModZero hp⟩
  have ha_ne : (f.a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy : y ≠ 0 := by
    intro hy0
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy0)
    rw [hy0] at heval
    simp only [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.map_a,
      Int.coe_castRingHom, mul_zero, add_zero, zero_pow two_ne_zero] at heval
    exact mul_ne_zero ha_ne (pow_ne_zero 2 hx) heval
  refine (hasRootMod_map_intCast_iff hp).mpr ⟨x * y⁻¹, ?_⟩
  rw [IsRoot.def, eval_map_dehomogIntPoly]
  have hscale : (f.map (Int.castRingHom (ZMod p))).eval x y =
      y ^ 2 * (f.map (Int.castRingHom (ZMod p))).eval (x * y⁻¹) 1 := by
    have hx_eq : x * y⁻¹ * y = x := inv_mul_cancel_right₀ hy x
    have hy_eq : (1 : ZMod p) * y = y := one_mul y
    rw [← eval_homog_scale, hx_eq, hy_eq]
  rw [hscale] at heval
  exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero 2 hy)

/-- Boundary witness at $p \mid a$: the positive definite form $2 x^2 + y^2$ (`⟨2, 0, 1⟩`) has a
nontrivial zero $(1, 0)$ modulo $2$, whereas its dehomogenization $2 X^2 + 1$ reduces to
$1 \pmod{2}$ and has no root in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem dehomog_counterexample_at_dvd_a :
    IsPosDef ⟨2, 0, 1⟩ ∧
      HasNontrivialModZero ⟨2, 0, 1⟩ 2 ∧
      ¬ HasRootMod (dehomogPoly ⟨2, 0, 1⟩) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isPosDef_iff_discrim_lt_zero_and_a_pos]
    decide
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp only [TauCeti.BinaryQuadraticForm.eval_one_zero, TauCeti.BinaryQuadraticForm.map_a,
      eq_intCast, Int.cast_ofNat]
    decide
  · rw [dehomogPoly_def, hasRootMod_map_intCast_iff Nat.prime_two]
    rintro ⟨t, ht⟩
    rw [IsRoot.def, eval_map_dehomogIntPoly] at ht
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [TauCeti.BinaryQuadraticForm.eval_def, h2] at ht

/-- If $f.\mathrm{discrim} < 0$, then `dehomogPoly f` has no real root. -/
theorem not_isRoot_real_dehomogPoly_of_discrim_lt_zero {f : TauCeti.BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) (x : ℝ) :
    ¬ ((dehomogPoly f).map (algebraMap ℚ ℝ)).IsRoot x := by
  intro hx
  have hD_real : (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ) < 0 := by
    have hD' : f.b ^ 2 - 4 * f.a * f.c < 0 := by
      rwa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hD
    exact_mod_cast hD'
  have heval : (f.a : ℝ) * x ^ 2 + (f.b : ℝ) * x + (f.c : ℝ) = 0 := by
    rw [IsRoot.def, dehomogPoly_eq] at hx
    simpa using hx
  have hid : 4 * (f.a : ℝ) * ((f.a : ℝ) * x ^ 2 + (f.b : ℝ) * x + (f.c : ℝ)) =
      (2 * (f.a : ℝ) * x + (f.b : ℝ)) ^ 2 -
        ((f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ)) := by ring
  rw [heval, mul_zero] at hid
  linarith [sq_nonneg (2 * (f.a : ℝ) * x + (f.b : ℝ))]

/-- Every positive definite integral binary quadratic form has a real-root-free dehomogenization. -/
theorem not_isRoot_real_dehomogPoly_of_isPosDef {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : IsPosDef f) (x : ℝ) :
    ¬ ((dehomogPoly f).map (algebraMap ℚ ℝ)).IsRoot x :=
  not_isRoot_real_dehomogPoly_of_discrim_lt_zero
    (isPosDef_iff_discrim_lt_zero_and_a_pos.mp hf).1 x

/-! ### 3. Impossibility of covering large primes with positive definite forms -/

/-- Product $\prod_{f \in S} (a_f X^2 + b_f X + c_f) \in \mathbb{Q}[X]$ of the dehomogenizations
of a finite set $S$ of integral binary quadratic forms. -/
@[expose]
noncomputable def prodDehomogPoly (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) : Polynomial ℚ :=
  ∏ f ∈ S, dehomogPoly f

theorem prodDehomogPoly_def (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    prodDehomogPoly S = ∏ f ∈ S, dehomogPoly f := rfl

/-- If every form in $S$ has negative discriminant, `prodDehomogPoly S` has no real root (including
when $S = \emptyset$, where `prodDehomogPoly ∅ = 1`). -/
theorem not_isRoot_real_prodDehomogPoly_of_forall_discrim_lt_zero
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, f.discrim < 0) (x : ℝ) :
    ¬ ((prodDehomogPoly S).map (algebraMap ℚ ℝ)).IsRoot x := by
  rw [IsRoot.def, prodDehomogPoly_def, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff]
  rintro ⟨f, hfS, hfx⟩
  exact not_isRoot_real_dehomogPoly_of_discrim_lt_zero (hS f hfS) x hfx

private lemma not_dvd_a_of_sum_natAbs_lt (S : Finset (TauCeti.BinaryQuadraticForm ℤ))
    (hS : ∀ f ∈ S, f.discrim < 0) {p : ℕ}
    (hp_gt : (∑ f ∈ S, f.a.natAbs) < p) :
    ∀ f ∈ S, ¬ (p : ℤ) ∣ f.a := by
  intro f hfS hdvd
  have ha0 : f.a ≠ 0 := a_ne_zero_of_discrim_lt_zero (hS f hfS)
  have hle_sum : f.a.natAbs ≤ ∑ g ∈ S, g.a.natAbs :=
    Finset.single_le_sum (f := fun g : TauCeti.BinaryQuadraticForm ℤ ↦ g.a.natAbs)
      (fun _ _ ↦ Nat.zero_le _) hfS
  have hdvd_nat : p ∣ f.a.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hp_le : p ≤ f.a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd_nat
  omega

/-- **Definite binary quadratic forms cannot cover all large primes modulo $p$.** For any finite set
$S$ of integral binary quadratic forms of negative discriminant, it is not the case that for every
sufficiently large prime $p$, some $f \in S$ has a nontrivial zero modulo $p$. -/
theorem not_eventually_exists_discrim_lt_zero_hasNontrivialModZero
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, f.discrim < 0) :
    ¬ (∀ᶠ p in atTop, p.Prime → ∃ f ∈ S, HasNontrivialModZero f p) := by
  intro hev
  have hev_gt : ∀ᶠ p : ℕ in atTop, (∑ f ∈ S, f.a.natAbs) < p :=
    eventually_gt_atTop (∑ f ∈ S, f.a.natAbs)
  have hev_root : ∀ᶠ p in atTop, p.Prime → HasRootMod (prodDehomogPoly S) p := by
    filter_upwards [hev, hev_gt] with p hp_cov hp_gt hp
    obtain ⟨f, hfS, hmod⟩ := hp_cov hp
    have hndvd := not_dvd_a_of_sum_natAbs_lt S hS hp_gt f hfS
    have hroot_f := (hasNontrivialModZero_iff_hasRootMod_dehomogPoly hp hndvd).mp hmod
    rw [prodDehomogPoly_def]
    exact (hasRootMod_prod_iff S dehomogPoly hp fun g _ ↦ isPIntegral_dehomogPoly hp).mpr
      ⟨f, hfS, hroot_f⟩
  obtain ⟨x, hx⟩ := exists_real_root_of_eventually_hasRootMod hev_root
  exact not_isRoot_real_prodDehomogPoly_of_forall_discrim_lt_zero S hS x hx

/-- **No finite set of positive definite binary quadratic forms has nontrivial zeros modulo all
large primes.** -/
theorem not_eventually_exists_isPosDef_hasNontrivialModZero
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    ¬ (∀ᶠ p in atTop, p.Prime → ∃ f ∈ S, HasNontrivialModZero f p) :=
  not_eventually_exists_discrim_lt_zero_hasNontrivialModZero S fun f hf ↦
    (isPosDef_iff_discrim_lt_zero_and_a_pos.mp (hS f hf)).1

/-- All-primes specialization of `not_eventually_exists_isPosDef_hasNontrivialModZero`. -/
theorem not_forall_prime_exists_isPosDef_hasNontrivialModZero
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    ¬ (∀ p : ℕ, p.Prime → ∃ f ∈ S, HasNontrivialModZero f p) :=
  fun h ↦ not_eventually_exists_isPosDef_hasNontrivialModZero S hS (Eventually.of_forall h)

/-- **Prime-covering impossibility for large primes.** No finite set of positive definite integral
binary quadratic forms represents every sufficiently large prime. -/
theorem not_eventually_exists_isPosDef_represents_prime
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    ¬ (∀ᶠ p : ℕ in atTop, p.Prime → ∃ f ∈ S, Represents f (p : ℤ)) := by
  intro hev
  refine not_eventually_exists_isPosDef_hasNontrivialModZero S hS ?_
  filter_upwards [hev] with p hp_rep hp
  obtain ⟨f, hfS, hrep⟩ := hp_rep hp
  exact ⟨f, hfS, hasNontrivialModZero_of_represents_prime hp hrep⟩

/-- **Prime-covering impossibility for all primes.** No finite set of positive definite integral
binary quadratic forms together represents all prime numbers. -/
theorem not_forall_prime_exists_isPosDef_represents
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    ¬ (∀ p : ℕ, p.Prime → ∃ f ∈ S, Represents f (p : ℤ)) :=
  fun h ↦ not_eventually_exists_isPosDef_represents_prime S hS (Eventually.of_forall h)

/-! ### 4. Indefinite prime-covering benchmark $\{x^2 + y^2, x^2 + 2 y^2, x^2 - 2 y^2\}$ -/

/-- The positive definite binary quadratic form $x^2 + y^2$. -/
@[expose]
def formXSqAddYSq : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩

theorem formXSqAddYSq_def :
    formXSqAddYSq = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ) := rfl

/-- The positive definite binary quadratic form $x^2 + 2 y^2$. -/
@[expose]
def formXSqAddTwoYSq : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 2⟩

theorem formXSqAddTwoYSq_def :
    formXSqAddTwoYSq = (⟨1, 0, 2⟩ : TauCeti.BinaryQuadraticForm ℤ) := rfl

/-- The indefinite binary quadratic form $x^2 - 2 y^2$. -/
@[expose]
def formXSqSubTwoYSq : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, -2⟩

theorem formXSqSubTwoYSq_def :
    formXSqSubTwoYSq = (⟨1, 0, -2⟩ : TauCeti.BinaryQuadraticForm ℤ) := rfl

/-- The three-form set $\{x^2 + y^2, x^2 + 2 y^2, x^2 - 2 y^2\}$ covering all primes. -/
@[expose]
def indefinitePrimeCoverSet : Finset (TauCeti.BinaryQuadraticForm ℤ) :=
  {formXSqAddYSq, formXSqAddTwoYSq, formXSqSubTwoYSq}

theorem indefinitePrimeCoverSet_def :
    indefinitePrimeCoverSet = {formXSqAddYSq, formXSqAddTwoYSq, formXSqSubTwoYSq} := rfl

/-- $x^2 + y^2$ is positive definite. -/
theorem isPosDef_formXSqAddYSq : IsPosDef formXSqAddYSq := by
  rw [isPosDef_iff_discrim_lt_zero_and_a_pos]
  decide

/-- $x^2 + 2 y^2$ is positive definite. -/
theorem isPosDef_formXSqAddTwoYSq : IsPosDef formXSqAddTwoYSq := by
  rw [isPosDef_iff_discrim_lt_zero_and_a_pos]
  decide

/-- $x^2 - 2 y^2$ is not positive definite ($f(0, 1) = -2 < 0$ and $\mathrm{disc}(f) = 8 > 0$). -/
theorem not_isPosDef_formXSqSubTwoYSq : ¬ IsPosDef formXSqSubTwoYSq := by
  rw [isPosDef_iff_discrim_lt_zero_and_a_pos]
  decide

private lemma thue_pigeonhole {p A B : ℕ} [NeZero p] (hcard : p < (A + 1) * (B + 1))
    (r : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ (A : ℤ) ∧ |y| ≤ (B : ℤ) ∧
      (x : ZMod p) = r * (y : ZMod p) := by
  let box : Finset (ℕ × ℕ) := Finset.range (A + 1) ×ˢ Finset.range (B + 1)
  have hbox_card : (Finset.univ : Finset (ZMod p)).card < box.card := by
    simpa [box, ZMod.card] using hcard
  obtain ⟨uv₁, huv₁, uv₂, huv₂, hne, hmap⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hbox_card
      (f := fun uv : ℕ × ℕ ↦ (uv.1 : ZMod p) - r * (uv.2 : ZMod p))
      (fun _ _ ↦ Finset.mem_univ _)
  obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp huv₁
  obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp huv₂
  rw [Finset.mem_range] at hu₁ hv₁ hu₂ hv₂
  refine ⟨(uv₁.1 : ℤ) - (uv₂.1 : ℤ), (uv₁.2 : ℤ) - (uv₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    exact hne (Prod.ext (by omega) (by omega))
  · exact abs_le.mpr ⟨by omega, by omega⟩
  · exact abs_le.mpr ⟨by omega, by omega⟩
  · push_cast
    linear_combination hmap

private lemma prime_not_sq {p a : ℕ} (hp : p.Prime) : a * a ≠ p := by
  intro heq
  have hp2 : 2 ≤ p := hp.two_le
  rcases (Nat.dvd_prime hp).mp ⟨a, heq.symm⟩ with rfl | rfl
  · exact hp.ne_one heq.symm
  · nlinarith

private lemma two_mul_odd_not_sq {p a : ℕ} (hodd : p % 2 = 1) : a * a ≠ 2 * p := by
  intro heq
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have hk : 2 * (k * k) = p := by linarith
    omega
  · have hk : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
    omega

private lemma eq_zero_of_sq_eq_two_mul_sq :
    ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x ^ 2 = 2 * y ^ 2 → x = 0 ∧ y = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hy hsq
    by_cases hn0 : n = 0
    · have hy0 : y = 0 := Int.natAbs_eq_zero.mp (hy.trans hn0)
      subst hy0
      exact ⟨by nlinarith, rfl⟩
    · rcases Int.even_or_odd' x with ⟨x₁, rfl | rfl⟩
      · have hy_sq : y ^ 2 = 2 * x₁ ^ 2 := by linarith
        have hy_ne : y ≠ 0 := fun h ↦ hn0 (by simp [← hy, h])
        have hy_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
        have hx₁_lt_sq : x₁ ^ 2 < y ^ 2 := by linarith
        have hlt_abs : x₁.natAbs < n := by
          rw [← hy, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, ← sq_lt_sq]
          exact hx₁_lt_sq
        obtain ⟨hy0, _⟩ := ih x₁.natAbs hlt_abs y x₁ rfl hy_sq
        exact absurd hy0 hy_ne
      · have hmod : (2 * x₁ + 1) ^ 2 = 2 * (2 * x₁ ^ 2 + 2 * x₁) + 1 := by ring
        omega

/-- Every prime $p \not\equiv 3 \pmod{4}$ (including $p = 2$ and $p \equiv 1, 5 \pmod{8}$) is
represented by $x^2 + y^2$. -/
theorem represents_formXSqAddYSq_of_mod_four_ne_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 ≠ 3) :
    Represents formXSqAddYSq (p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
  refine ⟨(a : ℤ), (b : ℤ), ?_⟩
  rw [formXSqAddYSq_def, TauCeti.BinaryQuadraticForm.eval_mk]
  simp only [one_mul, zero_mul, add_zero]
  exact_mod_cast hab

/-- Every prime $p \equiv 1$ or $3 \pmod{8}$ is represented by $x^2 + 2 y^2$. -/
theorem represents_formXSqAddTwoYSq_of_mod_eight {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    Represents formXSqAddTwoYSq (p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hp8
  set A := Nat.sqrt p
  have hcard : p < (A + 1) * (A + 1) := by
    simpa [sq, A] using Nat.lt_succ_sqrt p
  obtain ⟨x, y, hxy, hx_le, hy_le, hcong⟩ := thue_pigeonhole hcard r
  have hA_lt : A * A < p := lt_of_le_of_ne (Nat.sqrt_le p) (prime_not_sq hp)
  have hA_lt_int : (A : ℤ) ^ 2 < (p : ℤ) := by
    rw [sq]
    exact_mod_cast hA_lt
  have hx_sq : x ^ 2 < (p : ℤ) := by
    obtain ⟨_, _⟩ := abs_le.mp hx_le
    nlinarith
  have hy_sq : y ^ 2 < (p : ℤ) := by
    obtain ⟨_, _⟩ := abs_le.mp hy_le
    nlinarith
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hxy with hx0 | hy0
    · have := sq_pos_of_ne_zero hx0; nlinarith [sq_nonneg y]
    · have := sq_pos_of_ne_zero hy0; nlinarith [sq_nonneg x]
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcong]
    have hr' : r ^ 2 = -2 := by rw [sq, ← hr]
    calc
      (r * (y : ZMod p)) ^ 2 + 2 * (y : ZMod p) ^ 2 =
          (r ^ 2 + 2) * (y : ZMod p) ^ 2 := by ring
      _ = 0 := by rw [hr']; ring
  obtain ⟨q, hq⟩ := hdvd
  have hlt3 : x ^ 2 + 2 * y ^ 2 < 3 * (p : ℤ) := by linarith
  have hp_pos : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq12 : q = 1 ∨ q = 2 := by
    have hq_ge : 1 ≤ q := by nlinarith
    have hq_le : q ≤ 2 := by nlinarith
    omega
  rcases hq12 with rfl | rfl
  · refine ⟨x, y, ?_⟩
    rw [formXSqAddTwoYSq_def, TauCeti.BinaryQuadraticForm.eval_mk]
    linarith
  · rcases Int.even_or_odd' x with ⟨x₁, rfl | rfl⟩
    · refine ⟨y, x₁, ?_⟩
      rw [formXSqAddTwoYSq_def, TauCeti.BinaryQuadraticForm.eval_mk]
      linarith
    · exfalso
      have hmod : (2 * x₁ + 1) ^ 2 + 2 * y ^ 2 = 2 * (2 * x₁ ^ 2 + 2 * x₁ + y ^ 2) + 1 := by ring
      omega

/-- Every prime $p \equiv 1$ or $7 \pmod{8}$ is represented by $x^2 - 2 y^2$. -/
theorem represents_formXSqSubTwoYSq_of_mod_eight {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) :
    Represents formXSqSubTwoYSq (p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr hp8
  set A := Nat.sqrt (2 * p)
  set B := Nat.sqrt (p / 2)
  have hcard : p < (A + 1) * (B + 1) := by
    have hA1 : 2 * p + 1 ≤ (A + 1) * (A + 1) := Nat.succ_le_of_lt (Nat.lt_succ_sqrt (2 * p))
    have hB1 : p / 2 + 1 ≤ (B + 1) * (B + 1) := Nat.succ_le_of_lt (Nat.lt_succ_sqrt (p / 2))
    have hB2 : p + 1 ≤ 2 * ((B + 1) * (B + 1)) := by omega
    have hmul : (2 * p + 1) * (p + 1) ≤ ((A + 1) * (A + 1)) * (2 * ((B + 1) * (B + 1))) :=
      Nat.mul_le_mul hA1 hB2
    nlinarith
  obtain ⟨x, y, hxy, hx_le, hy_le, hcong⟩ := thue_pigeonhole hcard r
  have hA_lt : A * A < 2 * p :=
    lt_of_le_of_ne (Nat.sqrt_le (2 * p)) (two_mul_odd_not_sq hodd)
  have hA_lt_int : (A : ℤ) ^ 2 < 2 * (p : ℤ) := by
    rw [sq]
    exact_mod_cast hA_lt
  have hx_sq : x ^ 2 < 2 * (p : ℤ) := by
    obtain ⟨_, _⟩ := abs_le.mp hx_le
    nlinarith
  have hB_lt : 2 * (B * B) < p := by
    have hB_le : B * B ≤ p / 2 := Nat.sqrt_le (p / 2)
    omega
  have hy_sq : 2 * y ^ 2 < (p : ℤ) := by
    obtain ⟨_, _⟩ := abs_le.mp hy_le
    have hB_lt_int : 2 * (B : ℤ) ^ 2 < (p : ℤ) := by
      rw [sq]
      exact_mod_cast hB_lt
    nlinarith
  have hdvd : (p : ℤ) ∣ x ^ 2 - 2 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcong]
    have hr' : r ^ 2 = 2 := by rw [sq, ← hr]
    calc
      (r * (y : ZMod p)) ^ 2 - 2 * (y : ZMod p) ^ 2 =
          (r ^ 2 - 2) * (y : ZMod p) ^ 2 := by ring
      _ = 0 := by rw [hr']; ring
  obtain ⟨q, hq⟩ := hdvd
  have hgt_neg : -(p : ℤ) < x ^ 2 - 2 * y ^ 2 := by nlinarith [sq_nonneg x]
  have hlt_two : x ^ 2 - 2 * y ^ 2 < 2 * (p : ℤ) := by nlinarith [sq_nonneg y]
  have hp_pos : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq01 : q = 0 ∨ q = 1 := by
    have hq_ge : 0 ≤ q := by nlinarith
    have hq_le : q ≤ 1 := by nlinarith
    omega
  rcases hq01 with rfl | rfl
  · exfalso
    rw [mul_zero, sub_eq_zero] at hq
    obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_eq_two_mul_sq y.natAbs x y rfl hq
    simp at hxy
  · refine ⟨x, y, ?_⟩
    rw [formXSqSubTwoYSq_def, TauCeti.BinaryQuadraticForm.eval_mk]
    linarith

/-- **Three quadratic forms $\{x^2 + y^2, x^2 + 2 y^2, x^2 - 2 y^2\}$ cover all primes.** Every
prime $p$ is represented by at least one form in `indefinitePrimeCoverSet`. -/
theorem forall_prime_exists_mem_indefinitePrimeCoverSet_represents :
    ∀ p : ℕ, p.Prime → ∃ f ∈ indefinitePrimeCoverSet, Represents f (p : ℤ) := by
  intro p hp
  by_cases hp4 : p % 4 ≠ 3
  · exact ⟨formXSqAddYSq, by simp [indefinitePrimeCoverSet_def],
      represents_formXSqAddYSq_of_mod_four_ne_three hp hp4⟩
  · push Not at hp4
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with h3 | h7
    · exact ⟨formXSqAddTwoYSq, by simp [indefinitePrimeCoverSet_def],
        represents_formXSqAddTwoYSq_of_mod_eight hp (Or.inr h3)⟩
    · exact ⟨formXSqSubTwoYSq, by simp [indefinitePrimeCoverSet_def],
        represents_formXSqSubTwoYSq_of_mod_eight hp (Or.inr h7)⟩

/-! ### 5. Multiquadratic Galois bound $\le 2^n$ and $1 / 2^n$ uncovered-prime density bound -/

private instance instIsGaloisSplittingFieldRatQF (f : Polynomial ℚ) :
    IsGalois ℚ f.SplittingField := ⟨⟩

private lemma card_gal_le_two_of_natDegree_le_two {K : Type*} [Field K] {q : Polynomial K}
    (hq : q.natDegree ≤ 2) : Fintype.card q.Gal ≤ 2 := by
  classical
  let _ : Fact (q.map (algebraMap K q.SplittingField)).Splits := ⟨SplittingField.splits q⟩
  have hle_perm : Fintype.card q.Gal ≤
      Fintype.card (Equiv.Perm (q.rootSet q.SplittingField)) :=
    Fintype.card_le_of_injective _ (Polynomial.Gal.galActionHom_injective q q.SplittingField)
  have hcard_roots : Fintype.card (q.rootSet q.SplittingField) ≤ 2 := by
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · calc
        Fintype.card (q.rootSet q.SplittingField)
            = Nat.card (q.rootSet q.SplittingField) := (Nat.card_eq_fintype_card).symm
        _ = (q.rootSet q.SplittingField).ncard := Nat.card_coe_set_eq _
        _ = (q.aroots q.SplittingField).toFinset.card := by
              rw [rootSet_def, Set.ncard_coe_finset]
        _ ≤ (q.aroots q.SplittingField).card := Multiset.toFinset_card_le _
        _ = (q.map (algebraMap K q.SplittingField)).roots.card := by rw [aroots_def]
        _ ≤ (q.map (algebraMap K q.SplittingField)).natDegree := Polynomial.card_roots' _
        _ ≤ q.natDegree := Polynomial.natDegree_map_le
        _ ≤ 2 := hq
  rw [Fintype.card_perm] at hle_perm
  exact hle_perm.trans ((Nat.factorial_le hcard_roots).trans (by decide))

private lemma card_gal_prod_le_two_pow {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial K) (hdeg : ∀ i ∈ s, (P i).natDegree ≤ 2) :
    Fintype.card (∏ i ∈ s, P i).Gal ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Fintype.card_unique]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hle := Fintype.card_le_of_injective _
      (Polynomial.Gal.restrictProd_injective (P a) (∏ i ∈ s, P i))
    rw [Fintype.card_prod] at hle
    exact hle.trans (Nat.mul_le_mul
      (card_gal_le_two_of_natDegree_le_two (hdeg a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)))

/-- **Multiquadratic Galois group bound.** For any finite set $S$ of integral binary quadratic
forms, the Galois group of `prodDehomogPoly S` over $\mathbb{Q}$ has order at most $2^{|S|}$. -/
theorem card_gal_prodDehomogPoly_le_two_pow (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
      (prodDehomogPoly S).SplittingField) ≤ 2 ^ S.card := by
  change Nat.card (prodDehomogPoly S).Gal ≤ 2 ^ S.card
  rw [Nat.card_eq_fintype_card, prodDehomogPoly_def]
  exact card_gal_prod_le_two_pow S dehomogPoly fun f _ ↦ natDegree_dehomogPoly_le f

/-- **Multiquadratic splitting-field degree bound.** The splitting field of `prodDehomogPoly S`
over $\mathbb{Q}$ has degree at most $2^{|S|}$. -/
theorem finrank_splittingField_prodDehomogPoly_le_two_pow
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    Module.finrank ℚ (prodDehomogPoly S).SplittingField ≤ 2 ^ S.card := by
  rw [← IsGalois.card_aut_eq_finrank ℚ (prodDehomogPoly S).SplittingField]
  exact card_gal_prodDehomogPoly_le_two_pow S

/-- Set of height-one prime ideals $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}}$ at whose rational
prime $p = \mathrm{N}(\mathfrak{p})$ none of the forms in $S$ has a nontrivial zero modulo $p$. -/
@[expose]
def uncoveredModZeroPrimeSet (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | ∀ f ∈ S, ¬ HasNontrivialModZero f (Ideal.absNorm 𝔭.asIdeal)}

theorem uncoveredModZeroPrimeSet_def (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    uncoveredModZeroPrimeSet S =
      {𝔭 | ∀ f ∈ S, ¬ HasNontrivialModZero f (Ideal.absNorm 𝔭.asIdeal)} := rfl

/-- Membership characterization for `uncoveredModZeroPrimeSet`. -/
@[grind =]
theorem mem_uncoveredModZeroPrimeSet_iff {S : Finset (TauCeti.BinaryQuadraticForm ℤ)}
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ uncoveredModZeroPrimeSet S ↔
      ∀ f ∈ S, ¬ HasNontrivialModZero f (Ideal.absNorm 𝔭.asIdeal) := Iff.rfl

/-- Set of height-one prime ideals $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}}$ whose rational
prime $p = \mathrm{N}(\mathfrak{p})$ is represented by none of the forms in $S$. -/
@[expose]
def uncoveredReprPrimeSet (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | ∀ f ∈ S, ¬ Represents f (Ideal.absNorm 𝔭.asIdeal : ℤ)}

theorem uncoveredReprPrimeSet_def (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    uncoveredReprPrimeSet S =
      {𝔭 | ∀ f ∈ S, ¬ Represents f (Ideal.absNorm 𝔭.asIdeal : ℤ)} := rfl

/-- Membership characterization for `uncoveredReprPrimeSet`. -/
@[grind =]
theorem mem_uncoveredReprPrimeSet_iff {S : Finset (TauCeti.BinaryQuadraticForm ℤ)}
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ uncoveredReprPrimeSet S ↔
      ∀ f ∈ S, ¬ Represents f (Ideal.absNorm 𝔭.asIdeal : ℤ) := Iff.rfl

/-- Any prime at which no form in $S$ has a nontrivial zero modulo $p$ is also not represented over
$\mathbb{Z}$ by any form in $S$. -/
theorem uncoveredModZeroPrimeSet_subset_uncoveredReprPrimeSet
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) :
    uncoveredModZeroPrimeSet S ⊆ uncoveredReprPrimeSet S :=
  fun 𝔭 h𝔭 f hf hrep ↦
    h𝔭 f hf (hasNontrivialModZero_of_represents_prime
      (Fact.out : (Ideal.absNorm 𝔭.asIdeal).Prime) hrep)

private lemma absNorm_asIdeal_injective_qf :
    Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal :=
  fun v₁ v₂ h ↦ HeightOneSpectrum.ext <| by
    dsimp only at h
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₁.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₂.asIdeal, h]

private lemma finite_absNorm_lt_qf (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal < N}.Finite :=
  Set.Finite.of_finite_image
    ((Finset.range N).finite_toSet.subset fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr hv))
    (fun _ _ _ _ h ↦ absNorm_asIdeal_injective_qf h)

/-- Density theorem for primes without nontrivial modular zeros for a finite set of negative
discriminant binary quadratic forms. -/
theorem hasDensity_uncoveredModZeroPrimeSet_of_forall_discrim_lt_zero
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, f.discrim < 0) :
    NumberField.Set.HasNaturalDensity (uncoveredModZeroPrimeSet S)
        (1 - galFixedRootDensity (prodDehomogPoly S)) ∧
      NumberField.Set.HasDirichletDensity (uncoveredModZeroPrimeSet S)
        (1 - galFixedRootDensity (prodDehomogPoly S)) ∧
      (1 : ℝ) / (2 : ℝ) ^ S.card ≤
        1 / (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
          (prodDehomogPoly S).SplittingField) : ℝ) ∧
      1 / (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
          (prodDehomogPoly S).SplittingField) : ℝ) ≤
        1 - galFixedRootDensity (prodDehomogPoly S) := by
  obtain ⟨hnat_compl, _, hgal_le⟩ :=
    hasDensity_compl_modRootPrimeSetRat_of_forall_real_not_isRoot
      (not_isRoot_real_prodDehomogPoly_of_forall_discrim_lt_zero S hS)
  have hsymm : (uncoveredModZeroPrimeSet S ∆
      (modRootPrimeSetRat (prodDehomogPoly S))ᶜ).Finite := by
    refine (finite_absNorm_lt_qf ((∑ f ∈ S, f.a.natAbs) + 1)).subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hge
    rw [Set.mem_ofPred_eq, not_lt] at hge
    have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := Fact.out
    have hndvd := not_dvd_a_of_sum_natAbs_lt S hS (Nat.lt_of_succ_le hge)
    have hiff : 𝔭 ∈ uncoveredModZeroPrimeSet S ↔
        𝔭 ∈ (modRootPrimeSetRat (prodDehomogPoly S))ᶜ := by
      rw [mem_uncoveredModZeroPrimeSet_iff, Set.mem_compl_iff, mem_modRootPrimeSetRat_iff,
        prodDehomogPoly_def,
        hasRootMod_prod_iff S dehomogPoly hp fun f _ ↦ isPIntegral_dehomogPoly hp]
      push Not
      exact forall₂_congr fun f hf ↦ not_congr
        (hasNontrivialModZero_iff_hasRootMod_dehomogPoly hp (hndvd f hf))
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  have hnat := hnat_compl.of_finite_symmDiff hsymm
  have hdir := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hnat
  have hpos : (0 : ℝ) < (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
      (prodDehomogPoly S).SplittingField) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcard_le : (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
      (prodDehomogPoly S).SplittingField) : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast card_gal_prodDehomogPoly_le_two_pow S
  exact ⟨hnat, hdir, one_div_le_one_div_of_le hpos hcard_le, hgal_le⟩

/-- **Exact density and $1 / 2^{|S|}$ lower bound for modular-zero uncovered primes.** For any
finite set $S$ of positive definite integral binary quadratic forms (including $S = \emptyset$),
`uncoveredModZeroPrimeSet S` has exact natural and Dirichlet density
$1 - \mathrm{galFixedRootDensity}(\mathrm{prodDehomogPoly}\,S) \ge
1 / |\mathrm{Gal}| \ge 1 / 2^{|S|}$. -/
theorem hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    NumberField.Set.HasNaturalDensity (uncoveredModZeroPrimeSet S)
        (1 - galFixedRootDensity (prodDehomogPoly S)) ∧
      NumberField.Set.HasDirichletDensity (uncoveredModZeroPrimeSet S)
        (1 - galFixedRootDensity (prodDehomogPoly S)) ∧
      (1 : ℝ) / (2 : ℝ) ^ S.card ≤
        1 / (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
          (prodDehomogPoly S).SplittingField) : ℝ) ∧
      1 / (Nat.card ((prodDehomogPoly S).SplittingField ≃ₐ[ℚ]
          (prodDehomogPoly S).SplittingField) : ℝ) ≤
        1 - galFixedRootDensity (prodDehomogPoly S) :=
  hasDensity_uncoveredModZeroPrimeSet_of_forall_discrim_lt_zero S fun f hf ↦
    (isPosDef_iff_discrim_lt_zero_and_a_pos.mp (hS f hf)).1

/-- **$1 / 2^{|S|}$ lower Dirichlet-density bound for primes not represented by $S$.** For any
finite set $S$ of positive definite integral binary quadratic forms, the set of primes represented
by none of the forms in $S$ has lower Dirichlet density at least $1 / 2^{|S|}$. -/
theorem isLowerDirichletDensityBound_uncoveredReprPrimeSet
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) :
    NumberField.Set.IsLowerDirichletDensityBound (uncoveredReprPrimeSet S)
      ((1 : ℝ) / (2 : ℝ) ^ S.card) := by
  obtain ⟨_, hdir, h1, h2⟩ := hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow S hS
  exact (hdir.isLowerDirichletDensityBound.mono (h1.trans h2)).mono_set
    (uncoveredModZeroPrimeSet_subset_uncoveredReprPrimeSet S)

/-- **Eventual prime-counting proportion $> c$ for any $c < 1 / 2^{|S|}$.** For any finite set $S$
of positive definite integral binary quadratic forms and any $c < 1 / 2^{|S|}$, the proportion of
primes up to $x$ represented by none of the forms in $S$ eventually strictly exceeds $c$. -/
theorem eventually_lt_primeCount_ratio_uncoveredReprPrimeSet
    (S : Finset (TauCeti.BinaryQuadraticForm ℤ)) (hS : ∀ f ∈ S, IsPosDef f) {c : ℝ}
    (hc : c < (1 : ℝ) / (2 : ℝ) ^ S.card) :
    ∀ᶠ x : ℝ in atTop,
      c < TauCeti.primeCount ℚ (uncoveredReprPrimeSet S) x /
        TauCeti.primeCount ℚ Set.univ x := by
  obtain ⟨hnat, _, h1, h2⟩ := hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow S hS
  have hc' : c < 1 - galFixedRootDensity (prodDehomogPoly S) := hc.trans_le (h1.trans h2)
  filter_upwards [(tendsto_order.mp (NumberField.Set.hasNaturalDensity_def.mp hnat)).1 c hc']
    with x hx
  exact hx.trans_le (div_le_div_of_nonneg_right
    (TauCeti.primeCount_mono_set (uncoveredModZeroPrimeSet_subset_uncoveredReprPrimeSet S) x)
    (TauCeti.primeCount_nonneg Set.univ x))

/-- **Indexed $n$-form lower Dirichlet-density bound.** Given any $n$ positive definite integral
binary quadratic forms $F_0, \dots, F_{n - 1}$, the set of primes represented by none of the $F_i$
has lower Dirichlet density at least $1 / 2^n$. -/
theorem isLowerDirichletDensityBound_uncovered_fin {n : ℕ}
    (F : Fin n → TauCeti.BinaryQuadraticForm ℤ) (hF : ∀ i, IsPosDef (F i)) :
    NumberField.Set.IsLowerDirichletDensityBound
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        ∀ i : Fin n, ¬ Represents (F i) (Ideal.absNorm 𝔭.asIdeal : ℤ)}
      ((1 : ℝ) / (2 : ℝ) ^ n) := by
  classical
  set S : Finset (TauCeti.BinaryQuadraticForm ℤ) := Finset.univ.image F
  have hS : ∀ f ∈ S, IsPosDef f := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hF i
  have hset : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      ∀ i : Fin n, ¬ Represents (F i) (Ideal.absNorm 𝔭.asIdeal : ℤ)} =
      uncoveredReprPrimeSet S := by
    ext 𝔭
    simp [S, mem_uncoveredReprPrimeSet_iff]
  have hcard : S.card ≤ n := Finset.card_image_le.trans (by simp)
  have hpow : (1 : ℝ) / (2 : ℝ) ^ n ≤ (1 : ℝ) / (2 : ℝ) ^ S.card :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcard)
  rw [hset]
  exact (isLowerDirichletDensityBound_uncoveredReprPrimeSet S hS).mono hpow

/-- **Indexed $n$-form eventual prime-counting ratio bound.** Given any $n$ positive definite
integral binary quadratic forms $F_0, \dots, F_{n - 1}$ and any $c < 1 / 2^n$, the proportion of
primes up to $x$ represented by none of the $F_i$ eventually strictly exceeds $c$. -/
theorem eventually_lt_primeCount_ratio_uncovered_fin {n : ℕ}
    (F : Fin n → TauCeti.BinaryQuadraticForm ℤ) (hF : ∀ i, IsPosDef (F i)) {c : ℝ}
    (hc : c < (1 : ℝ) / (2 : ℝ) ^ n) :
    ∀ᶠ x : ℝ in atTop,
      c < TauCeti.primeCount ℚ
          {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
            ∀ i : Fin n, ¬ Represents (F i) (Ideal.absNorm 𝔭.asIdeal : ℤ)} x /
        TauCeti.primeCount ℚ Set.univ x := by
  classical
  set S : Finset (TauCeti.BinaryQuadraticForm ℤ) := Finset.univ.image F
  have hS : ∀ f ∈ S, IsPosDef f := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hF i
  have hset : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      ∀ i : Fin n, ¬ Represents (F i) (Ideal.absNorm 𝔭.asIdeal : ℤ)} =
      uncoveredReprPrimeSet S := by
    ext 𝔭
    simp [S, mem_uncoveredReprPrimeSet_iff]
  have hcard : S.card ≤ n := Finset.card_image_le.trans (by simp)
  have hpow : (1 : ℝ) / (2 : ℝ) ^ n ≤ (1 : ℝ) / (2 : ℝ) ^ S.card :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcard)
  rw [hset]
  exact eventually_lt_primeCount_ratio_uncoveredReprPrimeSet S hS (hc.trans_le hpow)

private lemma isPretransitive_gal_splittingField_qf {p : Polynomial ℚ} (hirr : Irreducible p) :
    MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) := ⟨fun x y ↦ by
  have hx := minpoly.eq_of_irreducible hirr (mem_rootSet.mp x.2).2
  have hy := minpoly.eq_of_irreducible hirr (mem_rootSet.mp y.2).2
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp (hy.symm.trans hx)
  exact ⟨g, Subtype.ext hg⟩⟩

/-- **Galois group order and fixed-root density for a single definite form.** If $f$ is an
integral binary quadratic form with negative discriminant, then `dehomogPoly f` has Galois group
of order $2$ over $\mathbb{Q}$ and fixed-root density $1 / 2$. -/
theorem galFixedRootDensity_dehomogPoly_of_discrim_lt_zero {f : TauCeti.BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) :
    Nat.card ((dehomogPoly f).SplittingField ≃ₐ[ℚ] (dehomogPoly f).SplittingField) = 2 ∧
      galFixedRootDensity (dehomogPoly f) = 1 / 2 := by
  classical
  set p := dehomogPoly f
  have ha0 : (f.a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (a_ne_zero_of_discrim_lt_zero hD)
  have hdeg : p.natDegree = 2 := by
    rw [show p = dehomogPoly f from rfl, dehomogPoly_eq]; exact natDegree_quadratic ha0
  have hirr : Irreducible p :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun q hq ↦ by
      have hroot : ((dehomogPoly f).map (algebraMap ℚ ℝ)).IsRoot (algebraMap ℚ ℝ q) := by
        rw [IsRoot.def, eval_map_apply]
        change algebraMap ℚ ℝ (p.eval q) = 0
        rw [hq.eq_zero, map_zero]
      exact not_isRoot_real_dehomogPoly_of_discrim_lt_zero hD (algebraMap ℚ ℝ q) hroot
  have hcard_roots : Fintype.card (p.rootSet p.SplittingField) = 2 := by
    rw [Polynomial.card_rootSet_eq_natDegree hirr.separable (SplittingField.splits p), hdeg]
  have hinj : Function.Injective
      (MulAction.toPermHom p.Gal (p.rootSet p.SplittingField)) := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    refine Polynomial.Gal.ext p fun x hx ↦ congrArg Subtype.val (Equiv.Perm.ext_iff.mp hσ ⟨x, hx⟩)
  have hcard_gal : Nat.card (p.SplittingField ≃ₐ[ℚ] p.SplittingField) = 2 := by
    change Nat.card p.Gal = 2
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card p.Gal ≤ 2 := by
      simpa [Fintype.card_perm, hcard_roots] using Fintype.card_le_of_injective _ hinj
    have _ : MulAction.IsPretransitive p.Gal (p.rootSet p.SplittingField) :=
      isPretransitive_gal_splittingField_qf hirr
    obtain ⟨α, β, hne⟩ := Fintype.exists_pair_of_one_lt_card
      (by omega : 1 < Fintype.card (p.rootSet p.SplittingField))
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq p.Gal α β
    have hgt : 1 < Fintype.card p.Gal :=
      Fintype.one_lt_card_iff.mpr ⟨σ, 1, fun h ↦ hne (by simpa [h] using hσ)⟩
    omega
  have hfix_iff : ∀ σ : p.SplittingField ≃ₐ[ℚ] p.SplittingField,
      (∃ x ∈ p.rootSet p.SplittingField, σ x = x) ↔ σ = 1 := fun σ ↦ by
    refine ⟨fun ⟨x, hx, hσx⟩ ↦ ?_, fun h ↦ ?_⟩
    · refine Polynomial.Gal.ext p fun y hy ↦ ?_
      change σ y = y
      by_cases hyx : y = x
      · subst hyx; exact hσx
      · have hne : σ y ≠ x := fun h ↦ hyx (σ.injective (h.trans hσx.symm))
        have hσy_mem : σ y ∈ p.rootSet p.SplittingField := rootSet_mapsTo σ.toAlgHom hy
        by_contra hyne
        have h3 : ({(⟨σ y, hσy_mem⟩ : p.rootSet p.SplittingField), ⟨x, hx⟩, ⟨y, hy⟩} :
            Finset (p.rootSet p.SplittingField)).card ≤
            Fintype.card (p.rootSet p.SplittingField) := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hne, hyne]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, Ne.symm hyx]),
          Finset.card_singleton] at h3
        omega
    · subst h
      obtain ⟨α⟩ := Fintype.card_pos_iff.mp
        (by omega : 0 < Fintype.card (p.rootSet p.SplittingField))
      exact ⟨α.1, α.2, rfl⟩
  have _ : Unique {σ : p.SplittingField ≃ₐ[ℚ] p.SplittingField //
      ∃ x ∈ p.rootSet p.SplittingField, σ x = x} :=
    ⟨⟨1, (hfix_iff 1).mpr rfl⟩, fun ⟨σ, hσ⟩ ↦ Subtype.ext ((hfix_iff σ).mp hσ)⟩
  refine ⟨hcard_gal, ?_⟩
  rw [galFixedRootDensity_def, Nat.card_unique, Nat.cast_one, hcard_gal, Nat.cast_ofNat]

/-- **Exact half-prime density of primes without nontrivial modular zeros for a single definite
form.** If $f$ has negative discriminant, `uncoveredModZeroPrimeSet {f}` has exact natural and
Dirichlet density $1 / 2$. -/
theorem hasDensity_uncoveredModZeroPrimeSet_singleton {f : TauCeti.BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) :
    NumberField.Set.HasNaturalDensity (uncoveredModZeroPrimeSet {f}) (1 / 2) ∧
      NumberField.Set.HasDirichletDensity (uncoveredModZeroPrimeSet {f}) (1 / 2) := by
  obtain ⟨hnat, hdir, -, -⟩ :=
    hasDensity_uncoveredModZeroPrimeSet_of_forall_discrim_lt_zero {f} (by simpa using hD)
  have hprod : prodDehomogPoly {f} = dehomogPoly f := by
    rw [prodDehomogPoly_def, Finset.prod_singleton]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hprod, (galFixedRootDensity_dehomogPoly_of_discrim_lt_zero hD).2, hhalf] at hnat hdir
  exact ⟨hnat, hdir⟩

/-- **Half of the primes are ruled out by the discriminant-square condition.** For any integral
binary quadratic form $f$ with negative discriminant, the set of primes $p$ for which
$f.\mathrm{discrim}$ is not a square modulo $p$ has exact natural and Dirichlet density $1 / 2$. -/
theorem hasDensity_not_isSquare_discrim_mod {f : TauCeti.BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) :
    NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
          ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} (1 / 2) ∧
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
          ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} (1 / 2) := by
  obtain ⟨hnat, -⟩ := hasDensity_uncoveredModZeroPrimeSet_singleton hD
  have ha0 : f.a ≠ 0 := a_ne_zero_of_discrim_lt_zero hD
  have hsymm : ({𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} ∆
      uncoveredModZeroPrimeSet {f}).Finite := by
    refine (finite_absNorm_lt_qf (max 3 (f.a.natAbs + 1))).subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hge
    rw [Set.mem_ofPred_eq, not_lt] at hge
    have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := Fact.out
    have hp2 : Ideal.absNorm 𝔭.asIdeal ≠ 2 := by omega
    have hndvd : ¬ (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.a := fun hdvd ↦ by
      have hp_le := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) (Int.ofNat_dvd_left.mp hdvd)
      omega
    have hiff : 𝔭 ∈ {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
          ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} ↔
        𝔭 ∈ uncoveredModZeroPrimeSet {f} := by
      simp only [Set.mem_ofPred_eq, mem_uncoveredModZeroPrimeSet_iff, Finset.mem_singleton,
        forall_eq]
      exact (hasNontrivialModZero_iff_isSquare_discrim_mod hp hp2 hndvd).not.symm
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  have hnat' := hnat.of_finite_symmDiff hsymm
  exact ⟨hnat', NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hnat'⟩

/-- Positive-definite specialization of `hasDensity_not_isSquare_discrim_mod`. -/
theorem hasDensity_not_isSquare_discrim_mod_of_isPosDef {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : IsPosDef f) :
    NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
          ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} (1 / 2) ∧
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
          ¬ IsSquare (f.discrim : ZMod (Ideal.absNorm 𝔭.asIdeal))} (1 / 2) :=
  hasDensity_not_isSquare_discrim_mod (isPosDef_iff_discrim_lt_zero_and_a_pos.mp hf).1

/-- **Sharpness of the $1 / 2^n$ uncovered-prime density bound at $n = 1$.** For the singleton set
$S = \{x^2 + y^2\}$, both `uncoveredModZeroPrimeSet S` and `uncoveredReprPrimeSet S` coincide and
have exact natural and Dirichlet density $1 / 2 = 1 / 2^{|S|}$. -/
theorem sharpness_uncovered_density_formXSqAddYSq :
    uncoveredReprPrimeSet {formXSqAddYSq} = uncoveredModZeroPrimeSet {formXSqAddYSq} ∧
      NumberField.Set.HasNaturalDensity (uncoveredReprPrimeSet {formXSqAddYSq}) (1 / 2) ∧
      NumberField.Set.HasDirichletDensity (uncoveredReprPrimeSet {formXSqAddYSq}) (1 / 2) := by
  have hset : uncoveredReprPrimeSet {formXSqAddYSq} =
      uncoveredModZeroPrimeSet {formXSqAddYSq} := by
    refine Set.Subset.antisymm ?_
      (uncoveredModZeroPrimeSet_subset_uncoveredReprPrimeSet {formXSqAddYSq})
    intro 𝔭 h𝔭 f hf hmod
    rw [Finset.mem_singleton] at hf
    subst hf
    set p := Ideal.absNorm 𝔭.asIdeal
    have hp : p.Prime := Fact.out
    let _ : Fact p.Prime := ⟨hp⟩
    refine h𝔭 formXSqAddYSq (Finset.mem_singleton_self _) ?_
    refine represents_formXSqAddYSq_of_mod_four_ne_three hp fun hp4 ↦ ?_
    have hp2 : p ≠ 2 := by omega
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hp_ge := hp.two_le
      omega
    obtain ⟨r, hr⟩ := isSquare_discrim_mod_of_hasNontrivialModZero hp hmod
    have hdisc : (formXSqAddYSq.discrim : ZMod p) = -4 := by
      simp [formXSqAddYSq_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    have hneg1 : IsSquare (-1 : ZMod p) := by
      refine ⟨r * (2 : ZMod p)⁻¹, ?_⟩
      have h4 : (2 : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ htwo_ne, one_pow]
      calc
        (-1 : ZMod p)
            = -(1 : ZMod p) := rfl
        _ = -((2 : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹) ^ 2) := by rw [h4]
        _ = (-4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = (r * r) * ((2 : ZMod p)⁻¹) ^ 2 := by rw [← hdisc, hr]
        _ = (r * (2 : ZMod p)⁻¹) * (r * (2 : ZMod p)⁻¹) := by ring
    exact ZMod.exists_sq_eq_neg_one_iff.mp hneg1 hp4
  obtain ⟨hnat, hdir⟩ := hasDensity_uncoveredModZeroPrimeSet_singleton
    (isPosDef_iff_discrim_lt_zero_and_a_pos.mp isPosDef_formXSqAddYSq).1
  rw [hset]
  exact ⟨rfl, hnat, hdir⟩

/-- Non-degenerate two-form witness: $S = \{x^2 + y^2, x^2 + 2 y^2\}$ has cardinality $2$, consists
of positive definite forms, fails to cover all large primes modulo $p$, and has uncovered-prime
natural and Dirichlet density at least $1 / 2^2$. -/
theorem witness_two_posDef_forms :
    ({formXSqAddYSq, formXSqAddTwoYSq} : Finset (TauCeti.BinaryQuadraticForm ℤ)).card = 2 ∧
      (∀ f ∈ ({formXSqAddYSq, formXSqAddTwoYSq} : Finset (TauCeti.BinaryQuadraticForm ℤ)),
        IsPosDef f) ∧
      ¬ (∀ᶠ p in atTop, p.Prime →
        ∃ f ∈ ({formXSqAddYSq, formXSqAddTwoYSq} : Finset (TauCeti.BinaryQuadraticForm ℤ)),
          HasNontrivialModZero f p) ∧
      NumberField.Set.HasNaturalDensity
        (uncoveredModZeroPrimeSet {formXSqAddYSq, formXSqAddTwoYSq})
        (1 - galFixedRootDensity (prodDehomogPoly {formXSqAddYSq, formXSqAddTwoYSq})) ∧
      NumberField.Set.HasDirichletDensity
        (uncoveredModZeroPrimeSet {formXSqAddYSq, formXSqAddTwoYSq})
        (1 - galFixedRootDensity (prodDehomogPoly {formXSqAddYSq, formXSqAddTwoYSq})) ∧
      (1 : ℝ) / (2 : ℝ) ^ 2 ≤
        1 - galFixedRootDensity (prodDehomogPoly {formXSqAddYSq, formXSqAddTwoYSq}) := by
  have hne : formXSqAddYSq ≠ formXSqAddTwoYSq := fun h ↦ by
    have hc := congrArg TauCeti.BinaryQuadraticForm.c h
    simp [formXSqAddYSq_def, formXSqAddTwoYSq_def] at hc
  have hcard : ({formXSqAddYSq, formXSqAddTwoYSq} :
      Finset (TauCeti.BinaryQuadraticForm ℤ)).card = 2 := Finset.card_pair hne
  have hpos : ∀ f ∈ ({formXSqAddYSq, formXSqAddTwoYSq} :
      Finset (TauCeti.BinaryQuadraticForm ℤ)), IsPosDef f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact isPosDef_formXSqAddYSq
    · exact Finset.mem_singleton.mp hf ▸ isPosDef_formXSqAddTwoYSq
  obtain ⟨hnat, hdir, h1, h2⟩ := hasDensity_uncoveredModZeroPrimeSet_ge_one_div_two_pow
    {formXSqAddYSq, formXSqAddTwoYSq} hpos
  rw [hcard] at h1
  exact ⟨hcard, hpos,
    not_eventually_exists_isPosDef_hasNontrivialModZero {formXSqAddYSq, formXSqAddTwoYSq} hpos,
    hnat, hdir, h1.trans h2⟩

end Papers.arxiv_2210_13735
