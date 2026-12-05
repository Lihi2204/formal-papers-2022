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

public import PaperLib.NumberTheory.FunctionField.ConstantZpExtension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2207_03080.ArithmeticProgression
public import Papers.arxiv_2207_03080.ConstantTower
public import Papers.arxiv_2207_03080.FunctionField
public import Papers.arxiv_2207_03080.Valuation
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Constancy of Solutions for Sums of Powers in Arithmetic Progressions

Formalization of Section 5 of Anwesh Ray, *Diophantine equations of the form $Y^n=f(X)$ over
function fields* (`arXiv:2207.03080v1`), applying the global function field, constant
$\mathbb{Z}_p$-tower, and multivariate polynomial constancy theorems to
$f(X) = \sum_{i=1}^d (X + ir)^m$, together with sharpness counterexamples at $m = \ell^v$ and
joint non-vacuity witnesses under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.03080».theorem_5_1_of_stabilization`,
  `Papers.«arxiv-2207.03080».theorem_5_1`: constancy of integral solutions to
  $Y^{q^k} = \sum_{i=1}^d (X + ir)^m$ in a global function field.
- `Papers.«arxiv-2207.03080».theorem_5_2_part1`,
  `Papers.«arxiv-2207.03080».theorem_5_2_part2`,
  `Papers.«arxiv-2207.03080».theorem_5_2`: constancy of solutions in the ring of integers
  $\mathcal{O}_\infty^{(p)}$ of the constant $\mathbb{Z}_p$-extension for $p \neq q$ and for
  $p = q$ with $p \nmid h_F$.
- `Papers.«arxiv-2207.03080».theorem_5_3_mvPolynomial`,
  `Papers.«arxiv-2207.03080».theorem_5_3`: constancy of solutions to
  $Y^q = \sum_{i=1}^d (X + ir)^m$ in multivariate polynomial rings over a field of
  characteristic $\ell \ge 5$.
- `Papers.«arxiv-2207.03080».theorem_5_1_prime_pow_counterexample`,
  `Papers.«arxiv-2207.03080».theorem_5_2_prime_pow_counterexample`,
  `Papers.«arxiv-2207.03080».theorem_5_3_prime_pow_counterexample`: sharpness counterexamples
  at $\ell = 5, d = 2, m = 5, r = 1, q = 7$ showing that $\neg \exists v,\, m = \ell^v$ is
  required in condition (3)(b) across all three theorems.
- `Papers.«arxiv-2207.03080».section5_nonvacuity_witness`: joint non-vacuity checks on
  $(\mathbb{F}_5, \mathbb{F}_5(T))$ for both discriminant condition (3)(a) and multiplicity
  condition (3)(b).

## Source correspondence

- Theorem 5.1 (`main.tex:387–400`): `theorem_5_1_of_stabilization`,
  `theorem_5_1`, `theorem_5_1_prime_pow_counterexample`.
- Theorem 5.2 (constant $\mathbb{Z}_p$-tower arithmetic-progression theorem, `main.tex:427–443`):
  `theorem_5_2_part1`, `theorem_5_2_part2`, `theorem_5_2`,
  `theorem_5_2_prime_pow_counterexample`.
- Theorem 5.3 (polynomial-ring arithmetic-progression theorem, `main.tex:448–462`):
  `theorem_5_3_mvPolynomial`, `theorem_5_3`, `theorem_5_3_prime_pow_counterexample`.

## Formalization notes

- In condition (3)(b) of the three Section 5 theorems ($q > m$ and
  $d \not\equiv 0, \pm 1 \pmod{\ell}$), omitting the condition $m \neq \ell^v$ allows
  $f(X) = \sum_{i=1}^d (X + ir)^m$ to collapse to $d(X - c)^m$ with a single distinct root,
  yielding non-constant solutions over $\mathbb{F}_5(T)$, its constant $\mathbb{Z}_p$-towers,
  and $\mathbb{F}_5[T_1]$ (`theorem_5_1_prime_pow_counterexample`,
  `theorem_5_2_prime_pow_counterexample`, `theorem_5_3_prime_pow_counterexample`). Adding
  `¬ ∃ v : ℕ, m = ℓ ^ v` sharply repairs all three theorems.
-/

public section

namespace Papers.arxiv_2207_03080

open TauCeti

section ModCharHelpers

private lemma intCast_natCast_ne_zero_of_not_dvd {K : Type*} [Field K] {ℓ : ℕ}
    [CharP K ℓ] {r : ℕ} (hr : ¬ ℓ ∣ r) : ((r : ℤ) : K) ≠ 0 := by
  rw [Int.cast_natCast, ne_eq, CharP.cast_eq_zero_iff K ℓ r]
  exact hr

private lemma intCast_disc_ne_zero_of_not_dvd {K : Type*} [Field K] {ℓ : ℕ}
    [CharP K ℓ] {d m r : ℕ} (hΔ : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ)) :
    ((arithProgDisc d m (r : ℤ) : ℤ) : K) ≠ 0 := by
  rw [ne_eq, CharP.intCast_eq_zero_iff K ℓ]
  exact hΔ

private lemma natCast_ne_zero_one_neg_one_of_zmod {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP K ℓ] {d : ℕ} (hd0 : (d : ZMod ℓ) ≠ 0) (hd1 : (d : ZMod ℓ) ≠ 1)
    (hdneg1 : (d : ZMod ℓ) ≠ -1) : (d : K) ≠ 0 ∧ (d : K) ≠ 1 ∧ (d : K) ≠ -1 := by
  let φ : ZMod ℓ →+* K := ZMod.castHom (dvd_refl ℓ) K
  have hinj : Function.Injective φ := RingHom.injective φ
  refine ⟨fun h ↦ hd0 (hinj ?_), fun h ↦ hd1 (hinj ?_), fun h ↦ hdneg1 (hinj ?_)⟩
  · simpa [φ] using h
  · simpa [φ] using h
  · simpa [φ] using h

private lemma arithProgPoly_factorization_zmod {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 5 ≤ ℓ) [CharP K ℓ] {q : ℕ} (hq : q.Prime) {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hr : ¬ ℓ ∣ r) (hsplit : (arithProgPoly K d m (r : K)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v)) :
    ∃ (t : ℕ) (a : Fin t → K) (n : Fin t → ℕ),
      Function.Injective a ∧ (∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀) ∧
        (∀ i, 0 < n i) ∧ (d : K) ≠ 0 ∧
        arithProgPoly K d m (r : K) =
          Polynomial.C (d : K) * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i := by
  have hrK : ((r : ℤ) : K) ≠ 0 := intCast_natCast_ne_zero_of_not_dvd hr
  have hsplit' : (arithProgPoly K d m ((r : ℤ) : K)).Splits := by
    simpa only [Int.cast_natCast] using hsplit
  have hcond' : ((arithProgDisc d m (r : ℤ) : ℤ) : K) ≠ 0 ∨
      (m < q ∧ (d : K) ≠ 0 ∧ (d : K) ≠ 1 ∧ (d : K) ≠ -1 ∧ ¬ ∃ v : ℕ, m = ℓ ^ v) := by
    rcases hcond with hΔ | ⟨hmq, hd0, hd1, hdneg1, hm_not_pow⟩
    · exact Or.inl (intCast_disc_ne_zero_of_not_dvd hΔ)
    · have ⟨hd0K, hd1K, hdneg1K⟩ : (d : K) ≠ 0 ∧ (d : K) ≠ 1 ∧ (d : K) ≠ -1 :=
        natCast_ne_zero_one_neg_one_of_zmod hd0 hd1 hdneg1
      exact Or.inr ⟨hmq, hd0K, hd1K, hdneg1K, hm_not_pow⟩
  simpa only [Int.cast_natCast] using
    arithProgPoly_factorization hℓ hq hd hm hrK hsplit' hcond'

end ModCharHelpers

section FunctionFieldProgression

/-- Constancy of integral solutions to `Y ^ (q ^ kExp) = ∑ i = 1 ^ d (X + i * r) ^ m` over
a global function field of characteristic `ℓ ≥ 5` at any positive `q`-torsion stabilization
exponent `kExp`. -/
theorem theorem_5_1_of_stabilization {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) [CharP k ℓ]
    {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly k d m (r : k)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v))
    {kExp : ℕ} (hkpos : 0 < kExp)
    (hstab : classGroupTorsionCount hF (q ^ kExp) = classGroupTorsionCount hF (q ^ (kExp - 1)))
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ (arithProgPoly k d m (r : k))) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) := by
  obtain ⟨t, a, n, ha, hndiv, _, hd0, hfac⟩ :=
    arithProgPoly_factorization_zmod hℓ hq hd hm hr hsplit hcond
  rw [hfac] at heq
  exact theorem_2_3 hF hex hq hqℓ hkpos hstab hPinf hd0 ha hndiv heq

/-- Constancy of integral solutions to `Y ^ (q ^ kExp) = ∑ i = 1 ^ d (X + i * r) ^ m` over
a global function field of characteristic `ℓ ≥ 5`, where `kExp` is the minimal positive
stabilization exponent of the `q`-primary class-group torsion. -/
theorem theorem_5_1 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) [CharP k ℓ]
    {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly k d m (r : k)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v))
    {kExp : ℕ} (hmin : IsLeast {n : ℕ | 0 < n ∧
      classGroupTorsionCount hF (q ^ n) = classGroupTorsionCount hF (q ^ (n - 1))} kExp)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ (arithProgPoly k d m (r : k))) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) :=
  theorem_5_1_of_stabilization hF hex hℓ hq hqℓ hPinf hd hm hr hsplit hcond
    hmin.1.1 hmin.1.2 heq

/-- Constancy of solutions to `Y ^ (q ^ kExp) = ∑ i = 1 ^ d (X + i * r) ^ m` in the
integers of the constant `Z_p`-extension of a global function field of characteristic `ℓ ≥ 5`
when `p ≠ q` and `kExp` is sufficiently large. -/
theorem theorem_5_2_part1 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) [CharP k ℓ]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly k d m (r : k)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v)) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ kExp : ℕ, K₀ ≤ kExp →
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ (arithProgPoly k d m (r : k)) →
        IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨t, a, n, ha, hndiv, _, hd0, hfac⟩ :=
    arithProgPoly_factorization_zmod hℓ hq hd hm hr hsplit hcond
  have hmain := theorem_3_2_part1 hF hex hp hq hpq hqℓ hPinf hd0 ha hndiv
  simpa only [← hfac] using hmain

/-- Constancy of solutions to `Y ^ p = ∑ i = 1 ^ d (X + i * r) ^ m` in the integers of the
constant `Z_p`-extension of a global function field of characteristic `ℓ ≥ 5` when
`p ∤ h_F`. -/
theorem theorem_5_2_part2 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) [CharP k ℓ]
    {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (hph : ¬ p ∣ Divisor.classNumber hF)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly k d m (r : k)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < p ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v)) :
    ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
      X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
      Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
      Y₀ ^ p = Polynomial.aeval X₀ (arithProgPoly k d m (r : k)) →
      IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨t, a, n, ha, hndiv, _, hd0, hfac⟩ :=
    arithProgPoly_factorization_zmod hℓ hp hd hm hr hsplit hcond
  intro X₀ Y₀ hX₀ hY₀ heq
  rw [hfac] at heq
  exact theorem_3_2_part2 hF hex hp hpℓ hph hPinf hd0 ha hndiv hX₀ hY₀ heq

/-- Combined constancy criterion for `Y ^ (q ^ kExp) = ∑ i = 1 ^ d (X + i * r) ^ m` (`p ≠ q`)
and `Y ^ p = ∑ i = 1 ^ d (X + i * r) ^ m` (`p = q`, `p ∤ h_F`) in the integers of the
constant `Z_p`-extension of a global function field of characteristic `ℓ ≥ 5`. -/
theorem theorem_5_2 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) [CharP k ℓ]
    {p q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly k d m (r : k)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v)) :
    (p.Prime → p ≠ q → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ kExp : ℕ, K₀ ≤ kExp →
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ (arithProgPoly k d m (r : k)) →
        IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F)) ∧
    (p = q → ¬ p ∣ Divisor.classNumber hF →
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ^ p = Polynomial.aeval X₀ (arithProgPoly k d m (r : k)) →
        IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F)) := by
  refine ⟨fun hp hpq ↦
    theorem_5_2_part1 hF hex hℓ hp hq hpq hqℓ hPinf hd hm hr hsplit hcond,
    fun hpq hph ↦ ?_⟩
  subst hpq
  exact theorem_5_2_part2 hF hex hℓ hq hqℓ hph hPinf hd hm hr hsplit hcond

end FunctionFieldProgression

section MvPolynomialProgression

/-- Constancy of polynomial solutions to `Y ^ q = ∑ i = 1 ^ d (X + i * r) ^ m` in
`MvPolynomial σ K` over any field `K` of characteristic `ℓ ≥ 5`. -/
theorem theorem_5_3_mvPolynomial {K : Type*} [Field K] {σ : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 5 ≤ ℓ) [CharP K ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly K d m (r : K)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v))
    {X₀ Y₀ : MvPolynomial σ K}
    (heq : Y₀ ^ q = Polynomial.aeval X₀ (arithProgPoly K d m (r : K))) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C := by
  obtain ⟨t, a, n, ha, hndiv, _, hd0, hfac⟩ :=
    arithProgPoly_factorization_zmod hℓ hq hd hm hr hsplit hcond
  rw [hfac] at heq
  exact theorem_4_1_mvPolynomial hq hqℓ hd0 ha hndiv heq

/-- Constancy of polynomial solutions to `Y ^ q = ∑ i = 1 ^ d (X + i * r) ^ m` in
`K[T₁, ..., T_s]` over any field `K` of characteristic `ℓ ≥ 5`. -/
theorem theorem_5_3 {K : Type*} [Field K] {s : ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 5 ≤ ℓ) [CharP K ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hr : ¬ ℓ ∣ r)
    (hsplit : (arithProgPoly K d m (r : K)).Splits)
    (hcond : ¬ (ℓ : ℤ) ∣ arithProgDisc d m (r : ℤ) ∨
      (m < q ∧ (d : ZMod ℓ) ≠ 0 ∧ (d : ZMod ℓ) ≠ 1 ∧ (d : ZMod ℓ) ≠ -1 ∧
        ¬ ∃ v : ℕ, m = ℓ ^ v))
    {X₀ Y₀ : MvPolynomial (Fin s) K}
    (heq : Y₀ ^ q = Polynomial.aeval X₀ (arithProgPoly K d m (r : K))) :
    X₀ ∈ Set.range MvPolynomial.C ∧ Y₀ ∈ Set.range MvPolynomial.C :=
  theorem_5_3_mvPolynomial hℓ hq hqℓ hd hm hr hsplit hcond heq

end MvPolynomialProgression

section CounterexamplesAndNonVacuity

private lemma ratFunc_X_mem_holomorphyRing (k : Type*) [Field k] :
    (RatFunc.X : RatFunc k) ∈ holomorphyRing ({Place.infty k}ᶜ : Set (Place k (RatFunc k))) := by
  rw [mem_holomorphyRing_iff]
  intro Q hQ
  by_contra hnot
  exact hQ (Place.X_notMem_integers_iff_eq_infty.mp hnot)

private lemma ratFunc_not_mem_range_of_ord_infty_ne_zero {k : Type*} [Field k] {z : RatFunc k}
    (hz : (Place.infty k).ord z ≠ 0) : z ∉ Set.range (algebraMap k (RatFunc k)) := by
  rintro ⟨c, rfl⟩
  exact hz ((Place.infty k).ord_algebraMap c)

private lemma lift_holomorphyRing_mem_zpIntegers {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (p : ℕ) (Pinf : Place k F)
    (x : holomorphyRing ({Pinf}ᶜ : Set (Place k F))) :
    algebraMap F (_root_.FunctionField.constantZpExtension k F p) (x : F) ∈
      _root_.FunctionField.constantZpExtensionIntegers k F p Pinf := by
  rw [_root_.FunctionField.mem_constantZpExtensionIntegers_iff]
  change IsIntegral ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
    (algebraMap ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
      (_root_.FunctionField.constantZpExtension k F p) x)
  exact isIntegral_algebraMap

private lemma not_isAlgebraic_lift_of_not_mem_range {k : Type*} [Field k] [Finite k] (p : ℕ)
    {z : RatFunc k} (hz : z ∉ Set.range (algebraMap k (RatFunc k))) :
    ¬ IsAlgebraic k ((algebraMap (RatFunc k)
      (_root_.FunctionField.constantZpExtension k (RatFunc k) p) z :
        _root_.FunctionField.constantZpExtension k (RatFunc k) p) :
      AlgebraicClosure (RatFunc k)) := by
  intro halg
  have h1 : IsAlgebraic k (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) z) := by
    rwa [IsScalarTower.algebraMap_apply (RatFunc k)
      (_root_.FunctionField.constantZpExtension k (RatFunc k) p) (AlgebraicClosure (RatFunc k)),
      IntermediateField.algebraMap_apply]
  have hz_alg : IsAlgebraic k z :=
    (isAlgebraic_algebraMap_iff (RingHom.injective (algebraMap (RatFunc k)
      (AlgebraicClosure (RatFunc k))))).mp h1
  exact hz (isIntegrallyClosedIn_ratFunc.algebraMap_eq_of_integral hz_alg.isIntegral)

private lemma aeval_lift_holomorphyRing' {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (p : ℕ) (Pinf : Place k F)
    (x : holomorphyRing ({Pinf}ᶜ : Set (Place k F))) (f : Polynomial k) :
    Polynomial.aeval (algebraMap F (_root_.FunctionField.constantZpExtension k F p) (x : F)) f =
      algebraMap F (_root_.FunctionField.constantZpExtension k F p)
        ((Polynomial.aeval x f : holomorphyRing ({Pinf}ᶜ : Set (Place k F))) : F) := by
  let φ : holomorphyRing ({Pinf}ᶜ : Set (Place k F)) →ₐ[k]
      _root_.FunctionField.constantZpExtension k F p :=
    (IsScalarTower.toAlgHom k F (_root_.FunctionField.constantZpExtension k F p)).comp
      (holomorphyRing ({Pinf}ᶜ : Set (Place k F))).val
  simpa [φ] using Polynomial.aeval_algHom_apply φ x f

private lemma isLeast_torsionStabilization_one_of_not_dvd {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {q : ℕ} (hq : q.Prime)
    (hqh : ¬ q ∣ Divisor.classNumber hF) :
    IsLeast {n : ℕ | 0 < n ∧
      classGroupTorsionCount hF (q ^ n) = classGroupTorsionCount hF (q ^ (n - 1))} 1 := by
  refine ⟨⟨one_pos, ?_⟩, fun n hn ↦ hn.1⟩
  simp [(classGroupTorsionCount_eq_one_iff_not_dvd hF hq).mpr hqh]

private lemma zmod5_coeff_pow_seven (kExp : ℕ) :
    (if Even kExp then (2 : ZMod 5) else 3) ^ (7 ^ kExp) = 2 := by
  induction kExp with
  | zero => decide
  | succ kExp ih =>
    rw [pow_succ', pow_mul]
    have hstep : (if Even (kExp + 1) then (2 : ZMod 5) else 3) ^ 7 =
        if Even kExp then 2 else 3 := by
      by_cases hk : Even kExp
      · have hk1 : ¬ Even (kExp + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        decide
      · have hk1 : Even (kExp + 1) := by rw [Nat.even_add_one]; exact hk
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        decide
    rw [hstep, ih]

private lemma zmod5_prime_pow_holomorphy_sol (kExp : ℕ) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Pinf := Place.infty (ZMod 5)
    ∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))),
      Y₀ ^ (7 ^ kExp) = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) ∧
      (X₀ : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) ∧
      (Y₀ : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) := by
  intro _ Pinf
  let T : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))) :=
    ⟨RatFunc.X, ratFunc_X_mem_holomorphyRing (ZMod 5)⟩
  let c : ZMod 5 := if Even kExp then 2 else 3
  let X₀ := T ^ (7 ^ kExp) + 1
  let Y₀ := algebraMap (ZMod 5) _ c * T ^ 5
  have hf := arithProg_prime_pow_counterexample.1
  have h2_ne : (2 : ZMod 5) ≠ 0 := by decide
  have h3_ne : (3 : ZMod 5) ≠ 0 := by decide
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    split_ifs <;> assumption
  have hc_pow : c ^ (7 ^ kExp) = 2 := zmod5_coeff_pow_seven kExp
  have hX_ord : Pinf.ord (X₀ : RatFunc (ZMod 5)) = -((7 ^ kExp : ℕ) : ℤ) := by
    have hT_ord : Pinf.ord (RatFunc.X : RatFunc (ZMod 5)) = -1 := by simp [Pinf]
    have hTpow_ne : (RatFunc.X : RatFunc (ZMod 5)) ^ (7 ^ kExp) ≠ 0 :=
      pow_ne_zero _ RatFunc.X_ne_zero
    have hTpow_ord : Pinf.ord ((RatFunc.X : RatFunc (ZMod 5)) ^ (7 ^ kExp)) =
        -((7 ^ kExp : ℕ) : ℤ) := by
      rw [Pinf.ord_pow, hT_ord]; ring
    have h1_ne : (1 : RatFunc (ZMod 5)) ≠ 0 := one_ne_zero
    have h1_ord : Pinf.ord (1 : RatFunc (ZMod 5)) = 0 := by simp
    have hpos : 1 ≤ 7 ^ kExp := Nat.one_le_pow kExp 7 (by decide)
    have hlt : Pinf.ord ((RatFunc.X : RatFunc (ZMod 5)) ^ (7 ^ kExp)) <
        Pinf.ord (1 : RatFunc (ZMod 5)) := by
      rw [hTpow_ord, h1_ord]
      omega
    have hval : (X₀ : RatFunc (ZMod 5)) = (RatFunc.X : RatFunc (ZMod 5)) ^ (7 ^ kExp) + 1 := by
      simp [X₀, T]
    rw [hval, Pinf.ord_add_eq_min_of_ord_ne hTpow_ne h1_ne hlt.ne, min_eq_left hlt.le, hTpow_ord]
  have hY_ord : Pinf.ord (Y₀ : RatFunc (ZMod 5)) = -5 := by
    have hT_ord : Pinf.ord (RatFunc.X : RatFunc (ZMod 5)) = -1 := by simp [Pinf]
    have hc_alg_ne : algebraMap (ZMod 5) (RatFunc (ZMod 5)) c ≠ 0 := by
      simpa using hc_ne
    have hT5_ne : (RatFunc.X : RatFunc (ZMod 5)) ^ 5 ≠ 0 := pow_ne_zero 5 RatFunc.X_ne_zero
    have hval : (Y₀ : RatFunc (ZMod 5)) =
        algebraMap (ZMod 5) (RatFunc (ZMod 5)) c * (RatFunc.X : RatFunc (ZMod 5)) ^ 5 := by
      simp [Y₀, T]
    rw [hval, Pinf.ord_mul hc_alg_ne hT5_ne, Pinf.ord_algebraMap, zero_add, Pinf.ord_pow, hT_ord]
    ring
  refine ⟨X₀, Y₀, ?_, ratFunc_not_mem_range_of_ord_infty_ne_zero ?_,
    ratFunc_not_mem_range_of_ord_infty_ne_zero ?_⟩
  · have hf1 : arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5) =
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 1) ^ 5 := by
      simpa using hf
    rw [hf1]
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    dsimp [X₀, Y₀]
    rw [mul_pow, ← map_pow, hc_pow, add_sub_cancel_right, ← pow_mul, ← pow_mul, mul_comm 5]
  · rw [hX_ord]
    have hpos : 1 ≤ 7 ^ kExp := Nat.one_le_pow kExp 7 (by decide)
    omega
  · rw [hY_ord]
    decide

private lemma splits_arithProgPoly_2_5 :
    (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)).Splits := by
  have hf : arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5) =
      Polynomial.C 2 * (Polynomial.X - Polynomial.C 1) ^ 5 := by
    simpa using arithProg_prime_pow_counterexample.1
  rw [hf]
  exact (Polynomial.Splits.C 2).mul ((Polynomial.Splits.X_sub_C 1).pow 5)

private lemma splits_arithProgPoly_3_2 :
    (arithProgPoly (ZMod 5) 3 2 (1 : ZMod 5)).Splits := by
  have hf : arithProgPoly (ZMod 5) 3 2 (1 : ZMod 5) =
      Polynomial.C 3 * (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (-3)) := by
    have h := arithProg_separable_root_count_ne_d.2.2.1
    simpa only [Polynomial.C_neg, sub_neg_eq_add, Nat.cast_one] using h
  rw [hf]
  exact ((Polynomial.Splits.C 3).mul (Polynomial.Splits.X_sub_C (-1))).mul
    (Polynomial.Splits.X_sub_C (-3))

private lemma arithProgPoly_2_2_eq :
    arithProgPoly (ZMod 5) 2 2 (1 : ZMod 5) =
      Polynomial.C 2 * Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
  rw [arithProgPoly_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  have h5_0 : (5 : ZMod 5) = 0 := by decide
  have h6_1 : (6 : ZMod 5) = 1 := by decide
  have hneg4_1 : -(4 : ZMod 5) = 1 := by decide
  calc
    (Polynomial.X + Polynomial.C (1 : ZMod 5)) ^ 2 + (Polynomial.X + Polynomial.C 2) ^ 2
        = Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (6 : ZMod 5) * Polynomial.X +
            Polynomial.C (5 : ZMod 5) := by
          simp only [Polynomial.C_ofNat, Polynomial.C_1]
          ring
    _ = Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 5) * Polynomial.X := by
          rw [h6_1, h5_0, Polynomial.C_0, add_zero]
    _ = Polynomial.C 2 * Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
          rw [← hneg4_1, Polynomial.C_neg]
          simp only [Polynomial.C_ofNat]
          ring

/-- Sharpness counterexample for the global function field criterion: for `k = ZMod 5`,
`F = RatFunc (ZMod 5)`, `ℓ = 5, d = 2, m = 5, r = 1, q = 7`, all un-repaired multiplicity
hypotheses hold with `h_F = 1` and minimal stabilization `kExp = 1`, yet non-constant integral
solutions to `Y ^ 7 = f(X)` exist in `𝒪_F`. -/
theorem theorem_5_1_prime_pow_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ Nat.Prime 7 ∧ (7 : ℕ) ≠ 5 ∧
      IsIntegrallyClosedIn (ZMod 5) (RatFunc (ZMod 5)) ∧ Pinf.degree = 1 ∧
      2 ≤ 2 ∧ 2 ≤ 5 ∧ ¬ 5 ∣ 1 ∧
      (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)).Splits ∧
      (5 < 7 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1) ∧
      Divisor.classNumber hF = 1 ∧
      IsLeast {n : ℕ | 0 < n ∧
        classGroupTorsionCount hF (7 ^ n) = classGroupTorsionCount hF (7 ^ (n - 1))} 1 ∧
      (∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))),
        Y₀ ^ (7 ^ 1) = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) ∧
        (X₀ : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) ∧
        (Y₀ : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5)))) := by
  intro _ hF Pinf
  have hclass : Divisor.classNumber hF = 1 := Divisor.classNumber_ratFunc (ZMod 5)
  have hndvd7 : ¬ 7 ∣ Divisor.classNumber hF := by rw [hclass]; decide
  refine ⟨by decide, by decide, by decide, by decide, isIntegrallyClosedIn_ratFunc,
    Place.degree_infty (ZMod 5), by decide, by decide, by decide, splits_arithProgPoly_2_5,
    ⟨by decide, by decide, by decide, by decide⟩, hclass,
    isLeast_torsionStabilization_one_of_not_dvd hF (by decide) hndvd7,
    zmod5_prime_pow_holomorphy_sol 1⟩

/-- Sharpness counterexample for the constant `Z_p`-extension criteria: for `k = ZMod 5`,
`F = RatFunc (ZMod 5)`, `ℓ = 5, d = 2, m = 5, r = 1, q = 7`, all un-repaired multiplicity
hypotheses hold, yet non-constant solutions exist in `𝒪_∞^{(2)}` to `Y ^ (7 ^ kExp) = f(X)` for
every `kExp : ℕ`, and in `𝒪_∞^{(7)}` to `Y ^ 7 = f(X)` even though `7 ∤ h_F = 1`. -/
theorem theorem_5_2_prime_pow_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ Nat.Prime 2 ∧ Nat.Prime 7 ∧ (2 : ℕ) ≠ 7 ∧ (7 : ℕ) ≠ 5 ∧
      IsIntegrallyClosedIn (ZMod 5) (RatFunc (ZMod 5)) ∧ Pinf.degree = 1 ∧
      2 ≤ 2 ∧ 2 ≤ 5 ∧ ¬ 5 ∣ 1 ∧
      (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)).Splits ∧
      (5 < 7 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1) ∧
      ¬ 7 ∣ Divisor.classNumber hF ∧
      (∀ kExp : ℕ, ∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5)
          (RatFunc (ZMod 5)) 2,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5)
          (RatFunc (ZMod 5)) 2 Pinf ∧
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5)
          (RatFunc (ZMod 5)) 2 Pinf ∧
        Y₀ ^ (7 ^ kExp) = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) ∧
        ¬ IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        ¬ IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5)))) ∧
      (∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5)
          (RatFunc (ZMod 5)) 7,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5)
          (RatFunc (ZMod 5)) 7 Pinf ∧
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5)
          (RatFunc (ZMod 5)) 7 Pinf ∧
        Y₀ ^ 7 = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) ∧
        ¬ IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        ¬ IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5)))) := by
  intro _ hF Pinf
  have hndvd7 : ¬ 7 ∣ Divisor.classNumber hF := by
    rw [Divisor.classNumber_ratFunc]; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    isIntegrallyClosedIn_ratFunc, Place.degree_infty (ZMod 5), by decide, by decide, by decide,
    splits_arithProgPoly_2_5, ⟨by decide, by decide, by decide, by decide⟩, hndvd7,
    fun kExp ↦ ?_, ?_⟩
  · obtain ⟨Xb, Yb, heq, hXnc, hYnc⟩ := zmod5_prime_pow_holomorphy_sol kExp
    let X₀ := algebraMap (RatFunc (ZMod 5))
      (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 2)
      (Xb : RatFunc (ZMod 5))
    let Y₀ := algebraMap (RatFunc (ZMod 5))
      (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 2)
      (Yb : RatFunc (ZMod 5))
    refine ⟨X₀, Y₀, lift_holomorphyRing_mem_zpIntegers 2 Pinf Xb,
      lift_holomorphyRing_mem_zpIntegers 2 Pinf Yb, ?_,
      not_isAlgebraic_lift_of_not_mem_range 2 hXnc, not_isAlgebraic_lift_of_not_mem_range 2 hYnc⟩
    rw [aeval_lift_holomorphyRing', ← heq, ← map_pow]
    rfl
  · obtain ⟨Xb, Yb, heq, hXnc, hYnc⟩ := zmod5_prime_pow_holomorphy_sol 1
    let X₀ := algebraMap (RatFunc (ZMod 5))
      (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 7)
      (Xb : RatFunc (ZMod 5))
    let Y₀ := algebraMap (RatFunc (ZMod 5))
      (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 7)
      (Yb : RatFunc (ZMod 5))
    refine ⟨X₀, Y₀, lift_holomorphyRing_mem_zpIntegers 7 Pinf Xb,
      lift_holomorphyRing_mem_zpIntegers 7 Pinf Yb, ?_,
      not_isAlgebraic_lift_of_not_mem_range 7 hXnc, not_isAlgebraic_lift_of_not_mem_range 7 hYnc⟩
    have heq' : (Yb ^ 7 : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5))))) =
        Polynomial.aeval Xb (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) := by
      simpa only [pow_one] using heq
    rw [aeval_lift_holomorphyRing', ← heq', ← map_pow]
    rfl

/-- Sharpness counterexample for the multivariate polynomial criterion: lifting the univariate
witness at `ℓ = 5, d = 2, m = 5, r = 1, q = 7` into `MvPolynomial (Fin 1) (ZMod 5)` gives a
non-constant solution to `Y ^ 7 = f(X)` while all un-repaired multiplicity hypotheses hold. -/
theorem theorem_5_3_prime_pow_counterexample :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ Nat.Prime 7 ∧ (7 : ℕ) ≠ 5 ∧ 2 ≤ 2 ∧ 2 ≤ 5 ∧ ¬ 5 ∣ 1 ∧
      (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)).Splits ∧
      (5 < 7 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1) ∧
      (∃ X₀ Y₀ : MvPolynomial (Fin 1) (ZMod 5),
        Y₀ ^ 7 = Polynomial.aeval X₀ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5)) ∧
        X₀ ∉ Set.range MvPolynomial.C ∧ Y₀ ∉ Set.range MvPolynomial.C) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    splits_arithProgPoly_2_5, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  obtain ⟨_, _, _, hpow, _, _⟩ := arithProg_prime_pow_counterexample
  let φ : Polynomial (ZMod 5) →ₐ[ZMod 5] MvPolynomial (Fin 1) (ZMod 5) :=
    Polynomial.aeval (MvPolynomial.X 0)
  let X₁ : Polynomial (ZMod 5) := Polynomial.X ^ 7 - Polynomial.C 4
  let Y₁ : Polynomial (ZMod 5) := Polynomial.C 3 * Polynomial.X ^ 5
  refine ⟨φ X₁, φ Y₁, ?_, ?_, ?_⟩
  · have hφ := congrArg φ hpow
    rw [map_pow] at hφ
    rw [hφ]
    simpa only [Nat.cast_one] using
      (Polynomial.aeval_algHom_apply φ X₁ (arithProgPoly (ZMod 5) 2 5 (1 : ZMod 5))).symm
  · rintro ⟨c, hc⟩
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ZMod 5))) hc
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ZMod 5))) hc
    simp only [φ, X₁, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
    exact (by decide : (0 : ZMod 5) ^ 7 - 4 ≠ (1 : ZMod 5) ^ 7 - 4) (h0.symm.trans h1)
  · rintro ⟨c, hc⟩
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ZMod 5))) hc
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ZMod 5))) hc
    simp only [φ, Y₁, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
    exact (by decide : (3 : ZMod 5) * 0 ^ 5 ≠ 3 * 1 ^ 5) (h0.symm.trans h1)

/-- Joint non-vacuity witnesses showing that all repaired hypotheses of the arithmetic-progression
constancy theorems are simultaneously inhabited on `(ZMod 5, RatFunc (ZMod 5))` both under the
discriminant condition `(d = 3, m = 2, r = 1, q = 2, p = 3)` and under the non-prime-power
multiplicity condition `(d = 2, m = 2, r = 1, q = 3, p = 2)`. -/
theorem section5_nonvacuity_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    (IsIntegrallyClosedIn (ZMod 5) (RatFunc (ZMod 5)) ∧ Pinf.degree = 1 ∧
      Nat.Prime 5 ∧ 5 ≤ 5 ∧ Nat.Prime 2 ∧ (2 : ℕ) ≠ 5 ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 5 ∧
      (3 : ℕ) ≠ 2 ∧ 2 ≤ 3 ∧ 2 ≤ 2 ∧ ¬ 5 ∣ 1 ∧
      (arithProgPoly (ZMod 5) 3 2 (1 : ZMod 5)).Splits ∧
      ¬ (5 : ℤ) ∣ arithProgDisc 3 2 1 ∧
      ¬ 2 ∣ Divisor.classNumber hF ∧ ¬ 3 ∣ Divisor.classNumber hF ∧
      IsLeast {n : ℕ | 0 < n ∧
        classGroupTorsionCount hF (2 ^ n) = classGroupTorsionCount hF (2 ^ (n - 1))} 1) ∧
    (IsIntegrallyClosedIn (ZMod 5) (RatFunc (ZMod 5)) ∧ Pinf.degree = 1 ∧
      Nat.Prime 5 ∧ 5 ≤ 5 ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 5 ∧ Nat.Prime 2 ∧ (2 : ℕ) ≠ 5 ∧
      (2 : ℕ) ≠ 3 ∧ 2 ≤ 2 ∧ 2 ≤ 2 ∧ ¬ 5 ∣ 1 ∧
      (arithProgPoly (ZMod 5) 2 2 (1 : ZMod 5)).Splits ∧
      (2 < 3 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 ∧
        ¬ ∃ v : ℕ, 2 = 5 ^ v) ∧
      ¬ 3 ∣ Divisor.classNumber hF ∧ ¬ 2 ∣ Divisor.classNumber hF ∧
      IsLeast {n : ℕ | 0 < n ∧
        classGroupTorsionCount hF (3 ^ n) = classGroupTorsionCount hF (3 ^ (n - 1))} 1) := by
  intro _ hF Pinf
  have hndvd2 : ¬ 2 ∣ Divisor.classNumber hF := by rw [Divisor.classNumber_ratFunc]; decide
  have hndvd3 : ¬ 3 ∣ Divisor.classNumber hF := by rw [Divisor.classNumber_ratFunc]; decide
  have hnotpow : ¬ ∃ v : ℕ, 2 = 5 ^ v := by
    rintro ⟨v, hv⟩
    rcases v with _ | v
    · simp at hv
    · have h5 : 5 ≤ 5 ^ (v + 1) := Nat.le_self_pow (Nat.succ_ne_zero v) 5
      omega
  have hsplit22 : (arithProgPoly (ZMod 5) 2 2 (1 : ZMod 5)).Splits := by
    have hX : (Polynomial.X : Polynomial (ZMod 5)).Splits := by
      simp
    rw [arithProgPoly_2_2_eq]
    exact ((Polynomial.Splits.C 2).mul hX).mul (Polynomial.Splits.X_sub_C 2)
  refine ⟨⟨isIntegrallyClosedIn_ratFunc, Place.degree_infty (ZMod 5), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      splits_arithProgPoly_3_2, arithProg_separable_root_count_ne_d.2.1, hndvd2, hndvd3,
      isLeast_torsionStabilization_one_of_not_dvd hF (by decide) hndvd2⟩,
    ⟨isIntegrallyClosedIn_ratFunc, Place.degree_infty (ZMod 5), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      hsplit22, ⟨by decide, by decide, by decide, by decide, hnotpow⟩, hndvd3, hndvd2,
      isLeast_torsionStabilization_one_of_not_dvd hF (by decide) hndvd3⟩⟩

end CounterexamplesAndNonVacuity

end Papers.arxiv_2207_03080
