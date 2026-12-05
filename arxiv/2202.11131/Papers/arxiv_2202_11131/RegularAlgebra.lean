module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.SkewFractionField.Basic
public import PaperLib.RingTheory.OreLocalization.SkewFractionField.LaurentSeries
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import Papers.arxiv_2202_11131.Basic
public import Papers.arxiv_2202_11131.HadamardAndIdeals
public import Papers.arxiv_2202_11131.MinimalFractions
public import Papers.arxiv_2202_11131.Rationality
public import Papers.arxiv_2202_11131.Recognizable
public import Papers.arxiv_2202_11131.ReducedReps
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.NonUnitalSubring.Basic

/-!
# Regular Twisted Series and the Twisted Hadamard Algebra (Section 6.4–6.5)

This module formalizes Sections 6.4–6.5 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`) under standard Lean axioms, for a commutative field `K` and a field
automorphism `σ : K ≃+* K`:

- **Fraction degree and rational fraction map (`Section 6.4`)**: `fracDegree : SkewFractionField K
  σ → WithBot ℤ` (with `fracDegree 0 = ⊥` and `fracDegree (P⁻¹ Q) = deg Q - deg P`), basic
  degree laws, and `seriesToFrac : SkewSeries K (σ : K →+* K) → SkewFractionField K σ` agreeing
  with `seriesToLaurent` under `SkewFractionField.toLaurentSeries`.
- **Regular twisted series `H(σ)` (`L676–678`)**: `IsRegularSeries` (`IsRational f` and
  `fracDegree (seriesToFrac f) < 0`), characterization via minimal right fractions, closure under
  ring operations and scalar multiplication (`regularNonUnitalSubring`), and Case-1 errata
  counterexamples (`one_notMem_regularSeries` and `factorialSeries`).
- **Characterizations of regular twisted series (, `L679–718`)**:
  four-way equivalence `regular_tfae` connecting regularity, nonzero constant term of the minimal
  twisted polynomial, invertibility of the transition matrix `A` in every reduced representation,
  and existence of a representation with invertible `A`.
- **Twisted Hadamard algebra `H(σ)` (, `L721–730`)**: Kronecker
  product representation `kroneckerRep`, closure `IsRegularSeries.hadamard`, commutative
  `K`-algebra `TwistedHadamardAlgebra K σ` with identity `geomOne`, and concrete `GF(4)`
  non-vacuity witnesses (`gf4NoncommCoeff`, `gf4Witness`).

## Main declarations

- `Papers.arxiv_2202_11131.fracDegree`, `Papers.arxiv_2202_11131.seriesToFrac`: degree on
  `SkewFractionField K σ` and fraction realization of rational twisted series.
- `Papers.arxiv_2202_11131.IsRegularSeries`,
  `Papers.arxiv_2202_11131.regularNonUnitalSubring`: regular twisted series and their
  non-unital subring structure.
- `Papers.arxiv_2202_11131.one_notMem_regularSeries`,
  `Papers.arxiv_2202_11131.factorialSeries`: Case-1 errata counterexamples.
- `Papers.arxiv_2202_11131.regular_tfae`: four-way equivalence Lemma `(L)CharacRegular`.
- `Papers.arxiv_2202_11131.kroneckerRep`, `Papers.arxiv_2202_11131.IsRegularSeries.hadamard`,
  `Papers.arxiv_2202_11131.TwistedHadamardAlgebra`: Kronecker representation, Hadamard closure,
  and commutative `K`-algebra `H(σ)`.
- `Papers.arxiv_2202_11131.gf4NoncommCoeff`, `Papers.arxiv_2202_11131.gf4Witness`: concrete
  noncommutative `GF(4)` witness.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  - Section 6.4 (`L676–718`, ): `fracDegree`, `seriesToFrac`,
    `IsRegularSeries`, `regularNonUnitalSubring`, `regular_tfae`.
  - Section 6.5 (`L721–730`, ): `kroneckerRep`,
    `IsRegularSeries.hadamard`, `TwistedHadamardAlgebra`.

## Formalization Notes

- Section 6.4 (`L677`) states that `H(σ)` is a subring of `K[[T; σ]]`, whereas `1 ∉ H(σ)` since
  `fracDegree 1 = 0`; `H(σ)` is a non-unital subring (`regularNonUnitalSubring`,
  `one_notMem_regularSeries`).
- Lemma `(L)CharacRegular` (`L683`) omits the hypothesis `IsRational f` in item `(iii)`:
  non-rational series vacuously have no reduced representations (`factorialSeries`,
  `vacuous_forall_reduced_unit_factorialSeries`).
-/

public section

namespace Papers.arxiv_2202_11131

open scoped nonZeroDivisors Kronecker Papers.arxiv_2202_11131
open PaperLib (SkewPolynomialRing SkewFractionField exists_noncomm_skewPolynomialRing
  gf4FrobeniusEquiv)

section FractionDegreeAndMap

variable {K : Type*} [Field K] {σ : K ≃+* K}

private lemma skewPolynomialRing_natDegree_mul {p q : SkewPolynomialRing K σ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree := by
  rw [SkewPolynomialRing.natDegree_def, SkewPolynomialRing.natDegree_def,
    SkewPolynomialRing.natDegree_def]
  exact TauCeti.OreExtension.natDegree_mul σ.injective hp hq

private lemma skewPolynomialRing_natDegree_one :
    (1 : SkewPolynomialRing K σ).natDegree = 0 := by
  rw [SkewPolynomialRing.natDegree_def]
  exact TauCeti.OreExtension.natDegree_one

private lemma skewPolynomialRing_natDegree_add_le (p q : SkewPolynomialRing K σ) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree := by
  rw [SkewPolynomialRing.natDegree_def, SkewPolynomialRing.natDegree_def,
    SkewPolynomialRing.natDegree_def]
  exact TauCeti.OreExtension.natDegree_add_le p q

private lemma skewPolynomialRing_natDegree_neg (p : SkewPolynomialRing K σ) :
    (-p).natDegree = p.natDegree := by
  rw [SkewPolynomialRing.natDegree_def, SkewPolynomialRing.natDegree_def]
  exact TauCeti.OreExtension.natDegree_neg p

private lemma skewPolynomialRing_natDegree_C (a : K) :
    (SkewPolynomialRing.C a : SkewPolynomialRing K σ).natDegree = 0 := by
  rw [SkewPolynomialRing.natDegree_def, SkewPolynomialRing.C_def,
    TauCeti.OreExtension.CRingHom_eq_C]
  exact TauCeti.OreExtension.natDegree_C a

private noncomputable def fracDegreePair (p : SkewPolynomialRing K σ)
    (q : (SkewPolynomialRing K σ)⁰) : WithBot ℤ := by
  classical
  exact if p = 0 then (⊥ : WithBot ℤ) else ((p.natDegree : ℤ) - (q.1.natDegree : ℤ) : ℤ)

private lemma fracDegreePair_zero (q : (SkewPolynomialRing K σ)⁰) :
    fracDegreePair (0 : SkewPolynomialRing K σ) q = ⊥ := by
  classical
  simp [fracDegreePair]

private lemma fracDegreePair_of_ne_zero {p : SkewPolynomialRing K σ} (hp : p ≠ 0)
    (q : (SkewPolynomialRing K σ)⁰) :
    fracDegreePair p q = ((p.natDegree : ℤ) - (q.1.natDegree : ℤ) : ℤ) := by
  classical
  simp [fracDegreePair, hp]

/-- Degree of an element `x ∈ K(T; σ)` taking values in `WithBot ℤ`, with `fracDegree 0 = ⊥` and
`fracDegree (q⁻¹ p) = deg p - deg q`. -/
noncomputable def fracDegree (x : SkewFractionField K σ) : WithBot ℤ :=
  OreLocalization.liftExpand fracDegreePair
    (fun p t q ht ↦ by
      have hts : t * q.1 ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨t * q.1, ht⟩
      have ht0 : t ≠ 0 := left_ne_zero_of_mul hts
      have hq0 : q.1 ≠ 0 := nonZeroDivisors.coe_ne_zero q
      by_cases hp0 : p = 0
      · subst hp0
        rw [smul_eq_mul, mul_zero, fracDegreePair_zero, fracDegreePair_zero]
      · have htp0 : t * p ≠ 0 := mul_ne_zero ht0 hp0
        rw [smul_eq_mul, fracDegreePair_of_ne_zero hp0 q,
          fracDegreePair_of_ne_zero htp0 ⟨t * q.1, ht⟩,
          skewPolynomialRing_natDegree_mul ht0 hp0,
          skewPolynomialRing_natDegree_mul ht0 hq0]
        congr 1; omega)
    x

private lemma fracDegree_oreDiv (p : SkewPolynomialRing K σ) (q : (SkewPolynomialRing K σ)⁰) :
    fracDegree (p /ₒ q : SkewFractionField K σ) = fracDegreePair p q :=
  OreLocalization.liftExpand_of p q

@[simp]
theorem fracDegree_zero : fracDegree (0 : SkewFractionField K σ) = ⊥ := by
  have h0 : (0 : SkewFractionField K σ) = (0 : SkewPolynomialRing K σ) /ₒ 1 := by
    rw [← map_zero (SkewFractionField.ofPoly (R := K) (θ := σ)), SkewFractionField.ofPoly_def,
      OreLocalization.numeratorRingHom_apply]
  rw [h0, fracDegree_oreDiv, fracDegreePair_zero]

@[simp]
theorem fracDegree_eq_bot_iff {x : SkewFractionField K σ} : fracDegree x = ⊥ ↔ x = 0 := by
  induction x using OreLocalization.ind with | _ p q =>
  rw [fracDegree_oreDiv]
  by_cases hp : p = 0
  · subst hp
    rw [fracDegreePair_zero]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have hq_frac : (SkewFractionField.ofPoly q.1 : SkewFractionField K σ) ≠ 0 :=
      SkewFractionField.ofPoly_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero q)
    apply mul_left_cancel₀ hq_frac
    rw [SkewFractionField.ofPoly_def, GoldieQuotient.numeratorRingHom_mul_oreDiv, map_zero,
      mul_zero]
  · rw [fracDegreePair_of_ne_zero hp q]
    refine ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ ?_⟩
    have hq_frac := congrArg (SkewFractionField.ofPoly q.1 * ·) h
    rw [SkewFractionField.ofPoly_def, GoldieQuotient.numeratorRingHom_mul_oreDiv,
      mul_zero] at hq_frac
    exact False.elim (hp (GoldieQuotient.numeratorRingHom_injective
      (hq_frac.trans (map_zero _).symm)))

private lemma inv_ofPoly_mul_ofPoly_eq_oreDiv (p : SkewPolynomialRing K σ)
    {q : SkewPolynomialRing K σ} (hq : q ≠ 0) :
    (SkewFractionField.ofPoly q : SkewFractionField K σ)⁻¹ * SkewFractionField.ofPoly p =
      p /ₒ ⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩ := by
  have hq_frac : (SkewFractionField.ofPoly q : SkewFractionField K σ) ≠ 0 :=
    SkewFractionField.ofPoly_eq_zero_iff.not.mpr hq
  apply mul_left_cancel₀ hq_frac
  rw [← mul_assoc, mul_inv_cancel₀ hq_frac, one_mul, SkewFractionField.ofPoly_def]
  exact (GoldieQuotient.numeratorRingHom_mul_oreDiv p
    ⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩).symm

/-- Degree of a nonzero polynomial in `K(T; σ)`. -/
@[simp]
theorem fracDegree_ofPoly {p : SkewPolynomialRing K σ} (hp : p ≠ 0) :
    fracDegree (SkewFractionField.ofPoly p : SkewFractionField K σ) =
      ((p.natDegree : ℤ) : ℤ) := by
  have h : (SkewFractionField.ofPoly p : SkewFractionField K σ) =
      p /ₒ (1 : (SkewPolynomialRing K σ)⁰) := by
    rw [SkewFractionField.ofPoly_def, OreLocalization.numeratorRingHom_apply]
  rw [h, fracDegree_oreDiv, fracDegreePair_of_ne_zero hp, OneMemClass.coe_one,
    skewPolynomialRing_natDegree_one, Nat.cast_zero, sub_zero]

/-- `fracDegree 1 = 0`. -/
@[simp]
theorem fracDegree_one : fracDegree (1 : SkewFractionField K σ) = (0 : WithBot ℤ) := by
  have h1 : (1 : SkewFractionField K σ) = SkewFractionField.ofPoly 1 := (map_one _).symm
  rw [h1, fracDegree_ofPoly one_ne_zero, skewPolynomialRing_natDegree_one, Nat.cast_zero,
    WithBot.coe_zero]

/-- `fracDegree (ofCoeff a) = 0` for `a ≠ 0`. -/
theorem fracDegree_ofCoeff {a : K} (ha : a ≠ 0) :
    fracDegree (SkewFractionField.ofCoeff a : SkewFractionField K σ) = (0 : WithBot ℤ) := by
  have hCa : (SkewPolynomialRing.C a : SkewPolynomialRing K σ) ≠ 0 := by
    intro h0
    apply ha
    exact SkewFractionField.ofCoeff_injective
      (by rw [SkewFractionField.ofCoeff_def, RingHom.comp_apply, h0, map_zero, map_zero])
  rw [SkewFractionField.ofCoeff_def, RingHom.comp_apply, fracDegree_ofPoly hCa,
    skewPolynomialRing_natDegree_C, Nat.cast_zero, WithBot.coe_zero]

/-- Degree of a left fraction `q⁻¹ * p` with `p ≠ 0` and `q ≠ 0`. -/
theorem fracDegree_left_fraction {p q : SkewPolynomialRing K σ} (hp : p ≠ 0) (hq : q ≠ 0) :
    fracDegree ((SkewFractionField.ofPoly q : SkewFractionField K σ)⁻¹ *
        SkewFractionField.ofPoly p) =
      ((p.natDegree : ℤ) - (q.natDegree : ℤ) : ℤ) := by
  rw [inv_ofPoly_mul_ofPoly_eq_oreDiv p hq, fracDegree_oreDiv, fracDegreePair_of_ne_zero hp]

/-- Degree of a right fraction `p * q⁻¹` with `p ≠ 0` and `q ≠ 0`. -/
theorem fracDegree_right_fraction {p q : SkewPolynomialRing K σ} (hp : p ≠ 0) (hq : q ≠ 0) :
    fracDegree (SkewFractionField.ofPoly p *
        (SkewFractionField.ofPoly q : SkewFractionField K σ)⁻¹) =
      ((p.natDegree : ℤ) - (q.natDegree : ℤ) : ℤ) := by
  let x : SkewFractionField K σ :=
    SkewFractionField.ofPoly p * (SkewFractionField.ofPoly q)⁻¹
  obtain ⟨s, a, hs, ha⟩ := SkewFractionField.exists_common_left_denom (fun _ : Fin 1 ↦ x)
  have hs_frac : (SkewFractionField.ofPoly s : SkewFractionField K σ) ≠ 0 :=
    SkewFractionField.ofPoly_eq_zero_iff.not.mpr hs
  have hx_eq : x = (SkewFractionField.ofPoly s)⁻¹ * SkewFractionField.ofPoly (a 0) := by
    apply mul_left_cancel₀ hs_frac
    rw [ha 0, ← mul_assoc, mul_inv_cancel₀ hs_frac, one_mul]
  have hpoly : s * p = a 0 * q := by
    apply SkewFractionField.ofPoly_injective
    have hmul := congrArg (· * SkewFractionField.ofPoly q) (ha 0)
    have hq_frac : (SkewFractionField.ofPoly q : SkewFractionField K σ) ≠ 0 :=
      SkewFractionField.ofPoly_eq_zero_iff.not.mpr hq
    simpa [x, mul_assoc, inv_mul_cancel₀ hq_frac, map_mul] using hmul
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hsp : s * p = 0 := by rw [hpoly, h0, zero_mul]
    exact mul_ne_zero hs hp hsp
  have hdeg : s.natDegree + p.natDegree = (a 0).natDegree + q.natDegree := by
    rw [← skewPolynomialRing_natDegree_mul hs hp, hpoly,
      skewPolynomialRing_natDegree_mul ha0 hq]
  change fracDegree x = _
  rw [hx_eq, fracDegree_left_fraction ha0 hs]
  congr 1
  omega

/-- `fracDegree (-x) = fracDegree x`. -/
@[simp]
theorem fracDegree_neg (x : SkewFractionField K σ) : fracDegree (-x) = fracDegree x := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨s, a, hs, ha⟩ := SkewFractionField.exists_common_left_denom (fun _ : Fin 1 ↦ x)
    have hs_frac : (SkewFractionField.ofPoly s : SkewFractionField K σ) ≠ 0 :=
      SkewFractionField.ofPoly_eq_zero_iff.not.mpr hs
    have hx_eq : x = (SkewFractionField.ofPoly s)⁻¹ * SkewFractionField.ofPoly (a 0) := by
      apply mul_left_cancel₀ hs_frac
      rw [ha 0, ← mul_assoc, mul_inv_cancel₀ hs_frac, one_mul]
    have ha0 : a 0 ≠ 0 := fun h0 ↦ hx (by rw [hx_eq, h0, map_zero, mul_zero])
    have hneg_eq : -x = (SkewFractionField.ofPoly s)⁻¹ * SkewFractionField.ofPoly (-a 0) := by
      rw [hx_eq, map_neg, mul_neg]
    rw [hneg_eq, hx_eq, fracDegree_left_fraction (neg_ne_zero.mpr ha0) hs,
      fracDegree_left_fraction ha0 hs, skewPolynomialRing_natDegree_neg]

/-- Multiplicativity of fraction degree: `fracDegree (x * y) = fracDegree x + fracDegree y`. -/
theorem fracDegree_mul (x y : SkewFractionField K σ) :
    fracDegree (x * y) = fracDegree x + fracDegree y := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · obtain ⟨q₁, p₁, hq₁, hp₁_eq⟩ :=
        SkewFractionField.exists_common_left_denom (fun _ : Fin 1 ↦ x)
      obtain ⟨q₂, p₂, hq₂, hp₂_eq⟩ :=
        SkewFractionField.exists_common_left_denom (fun _ : Fin 1 ↦ y)
      have hq₁f : (SkewFractionField.ofPoly q₁ : SkewFractionField K σ) ≠ 0 :=
        SkewFractionField.ofPoly_eq_zero_iff.not.mpr hq₁
      have hq₂f : (SkewFractionField.ofPoly q₂ : SkewFractionField K σ) ≠ 0 :=
        SkewFractionField.ofPoly_eq_zero_iff.not.mpr hq₂
      have hx_eq : x = (SkewFractionField.ofPoly q₁)⁻¹ * SkewFractionField.ofPoly (p₁ 0) := by
        apply mul_left_cancel₀ hq₁f
        rw [hp₁_eq 0, ← mul_assoc, mul_inv_cancel₀ hq₁f, one_mul]
      have hy_eq : y = (SkewFractionField.ofPoly q₂)⁻¹ * SkewFractionField.ofPoly (p₂ 0) := by
        apply mul_left_cancel₀ hq₂f
        rw [hp₂_eq 0, ← mul_assoc, mul_inv_cancel₀ hq₂f, one_mul]
      have hp₁0 : p₁ 0 ≠ 0 := fun h0 ↦ hx (by rw [hx_eq, h0, map_zero, mul_zero])
      have hp₂0 : p₂ 0 ≠ 0 := fun h0 ↦ hy (by rw [hy_eq, h0, map_zero, mul_zero])
      obtain ⟨t, s, ht, hs⟩ := SkewFractionField.exists_common_left_denom
        (fun _ : Fin 1 ↦ SkewFractionField.ofPoly (p₁ 0) * (SkewFractionField.ofPoly q₂)⁻¹)
      have htf : (SkewFractionField.ofPoly t : SkewFractionField K σ) ≠ 0 :=
        SkewFractionField.ofPoly_eq_zero_iff.not.mpr ht
      have hcross : SkewFractionField.ofPoly (p₁ 0) * (SkewFractionField.ofPoly q₂)⁻¹ =
          (SkewFractionField.ofPoly t)⁻¹ * SkewFractionField.ofPoly (s 0) := by
        apply mul_left_cancel₀ htf
        rw [hs 0, ← mul_assoc, mul_inv_cancel₀ htf, one_mul]
      have hpoly : t * p₁ 0 = s 0 * q₂ := by
        apply SkewFractionField.ofPoly_injective
        have hmul := congrArg (· * SkewFractionField.ofPoly q₂) (hs 0)
        simpa [mul_assoc, inv_mul_cancel₀ hq₂f, map_mul] using hmul
      have hs0 : s 0 ≠ 0 := fun h0 ↦ mul_ne_zero ht hp₁0 (by rw [hpoly, h0, zero_mul])
      have hdeg_cross : t.natDegree + (p₁ 0).natDegree = (s 0).natDegree + q₂.natDegree := by
        rw [← skewPolynomialRing_natDegree_mul ht hp₁0, hpoly,
          skewPolynomialRing_natDegree_mul hs0 hq₂]
      have hxy_eq : x * y = (SkewFractionField.ofPoly (t * q₁))⁻¹ *
          SkewFractionField.ofPoly (s 0 * p₂ 0) := by
        calc
          x * y = (SkewFractionField.ofPoly q₁)⁻¹ *
              (SkewFractionField.ofPoly (p₁ 0) * (SkewFractionField.ofPoly q₂)⁻¹) *
              SkewFractionField.ofPoly (p₂ 0) := by rw [hx_eq, hy_eq]; simp only [mul_assoc]
          _ = ((SkewFractionField.ofPoly q₁)⁻¹ * (SkewFractionField.ofPoly t)⁻¹) *
                (SkewFractionField.ofPoly (s 0) * SkewFractionField.ofPoly (p₂ 0)) := by
              rw [hcross]; simp only [mul_assoc]
          _ = (SkewFractionField.ofPoly (t * q₁))⁻¹ *
                SkewFractionField.ofPoly (s 0 * p₂ 0) := by
              rw [map_mul, map_mul, mul_inv_rev]
      rw [hxy_eq, hx_eq, hy_eq, fracDegree_left_fraction (mul_ne_zero hs0 hp₂0)
          (mul_ne_zero ht hq₁), fracDegree_left_fraction hp₁0 hq₁,
        fracDegree_left_fraction hp₂0 hq₂,
        skewPolynomialRing_natDegree_mul hs0 hp₂0,
        skewPolynomialRing_natDegree_mul ht hq₁]
      change (((((s 0).natDegree + (p₂ 0).natDegree : ℕ) : ℤ) -
          ((t.natDegree + q₁.natDegree : ℕ) : ℤ)) : WithBot ℤ) =
        ((((p₁ 0).natDegree : ℤ) - (q₁.natDegree : ℤ)) +
          (((p₂ 0).natDegree : ℤ) - (q₂.natDegree : ℤ)) : ℤ)
      congr 1; omega

/-- Ultrametric inequality: `fracDegree (x + y) ≤ max (fracDegree x) (fracDegree y)`. -/
theorem fracDegree_add_le (x y : SkewFractionField K σ) :
    fracDegree (x + y) ≤ max (fracDegree x) (fracDegree y) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · obtain ⟨d, a, hd, ha⟩ := SkewFractionField.exists_common_left_denom ![x, y]
      have hdf : (SkewFractionField.ofPoly d : SkewFractionField K σ) ≠ 0 :=
        SkewFractionField.ofPoly_eq_zero_iff.not.mpr hd
      have ha0_mul : SkewFractionField.ofPoly d * x = SkewFractionField.ofPoly (a 0) := ha 0
      have ha1_mul : SkewFractionField.ofPoly d * y = SkewFractionField.ofPoly (a 1) := ha 1
      have hx_eq : x = (SkewFractionField.ofPoly d)⁻¹ * SkewFractionField.ofPoly (a 0) := by
        apply mul_left_cancel₀ hdf
        rw [ha0_mul, ← mul_assoc, mul_inv_cancel₀ hdf, one_mul]
      have hy_eq : y = (SkewFractionField.ofPoly d)⁻¹ * SkewFractionField.ofPoly (a 1) := by
        apply mul_left_cancel₀ hdf
        rw [ha1_mul, ← mul_assoc, mul_inv_cancel₀ hdf, one_mul]
      have ha0 : a 0 ≠ 0 := fun h0 ↦ hx (by rw [hx_eq, h0, map_zero, mul_zero])
      have ha1 : a 1 ≠ 0 := fun h0 ↦ hy (by rw [hy_eq, h0, map_zero, mul_zero])
      have hxy_eq : x + y =
          (SkewFractionField.ofPoly d)⁻¹ * SkewFractionField.ofPoly (a 0 + a 1) := by
        rw [hx_eq, hy_eq, map_add, mul_add]
      by_cases hsum0 : a 0 + a 1 = 0
      · rw [hxy_eq, hsum0, map_zero, mul_zero, fracDegree_zero]
        exact bot_le
      · rw [hxy_eq, hx_eq, hy_eq, fracDegree_left_fraction hsum0 hd,
          fracDegree_left_fraction ha0 hd, fracDegree_left_fraction ha1 hd]
        have hdeg := skewPolynomialRing_natDegree_add_le (a 0) (a 1)
        exact le_max_iff.mpr (by
          rcases le_max_iff.mp hdeg with h0 | h1
          · exact Or.inl (WithBot.coe_le_coe.mpr (by omega))
          · exact Or.inr (WithBot.coe_le_coe.mpr (by omega)))

/-- Canonical map sending a rational twisted series `f ∈ K[[T; σ]]` to its fraction
`P Q⁻¹ ∈ K(T; σ)` (`0` if `f` is not rational). -/
noncomputable def seriesToFrac (f : SkewSeries K (σ : K →+* K)) : SkewFractionField K σ := by
  classical
  exact if IsRational f then
    SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ (minimalRightNum f)) *
      (SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ (minimalRightDen f)))⁻¹
  else 0

/-- Unfolding formula for `seriesToFrac` on a rational series. -/
theorem seriesToFrac_of_isRational {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    seriesToFrac f =
      SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ (minimalRightNum f)) *
        (SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ (minimalRightDen f)))⁻¹ :=
  by
  classical
  dsimp only [seriesToFrac]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

/-- Under `SkewFractionField.toLaurentSeries`, `seriesToFrac f` agrees with
`seriesToLaurent K σ f` for every rational twisted series `f`. -/
@[simp]
theorem toLaurentSeries_seriesToFrac {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    (seriesToFrac f).toLaurentSeries = seriesToLaurent K σ f := by
  rw [seriesToFrac_of_isRational hf]
  obtain ⟨hQ, hPQ, _, _⟩ :=
    (isMinimalRightFraction_iff _ _ _).mp (isMinimalRightFraction_minimalRight hf)
  exact (seriesToLaurent_eq_toLaurentSeries_of_right_fraction hQ hPQ).symm

/-- Every right polynomial fraction `f * Q = P` (`Q ≠ 0`) represents a rational twisted series. -/
theorem isRational_of_right_fraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hQ : Q ≠ 0)
    (hPQ : f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P) :
    IsRational f := by
  let e := skewPolyEquivSkewPolynomialRing K σ
  obtain ⟨s', a', hs', ha'⟩ := SkewFractionField.exists_common_left_denom
    (fun _ : Fin 1 ↦ SkewFractionField.ofPoly (e P) * (SkewFractionField.ofPoly (e Q))⁻¹)
  have hQ' : e Q ≠ 0 := fun h ↦ hQ (e.map_eq_zero_iff.mp h)
  have hmul_poly : s' * e P = a' 0 * e Q := by
    apply SkewFractionField.ofPoly_injective
    have h0 := congrArg (· * SkewFractionField.ofPoly (e Q)) (ha' 0)
    have hQ_frac : (SkewFractionField.ofPoly (e Q) : SkewFractionField K σ) ≠ 0 :=
      SkewFractionField.ofPoly_eq_zero_iff.not.mpr hQ'
    rwa [mul_assoc, mul_assoc, inv_mul_cancel₀ hQ_frac, mul_one, ← map_mul, ← map_mul] at h0
  have hS₀P : e.symm s' * P = e.symm (a' 0) * Q := by
    have h := congrArg e.symm hmul_poly
    rwa [map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h
  refine isRational_iff.mpr ⟨e.symm s', e.symm (a' 0), fun h ↦ hs' (e.symm.map_eq_zero_iff.mp h),
    mul_right_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hQ) ?_⟩
  rw [mul_assoc, hPQ, ← map_mul, hS₀P, map_mul]

/-- Characterization of `seriesToFrac f` from any right fraction `f * Q = P` (`Q ≠ 0`). -/
theorem seriesToFrac_eq_of_right_fraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hQ : Q ≠ 0)
    (hPQ : f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P) :
    seriesToFrac f =
      SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ P) *
        (SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ Q))⁻¹ := by
  have hf := isRational_of_right_fraction hQ hPQ
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac hf,
    seriesToLaurent_eq_toLaurentSeries_of_right_fraction hQ hPQ]

/-- Characterization of `seriesToFrac f` from any left fraction `P * f = Q` (`P ≠ 0`). -/
theorem seriesToFrac_eq_of_left_fraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hP : P ≠ 0)
    (hPQ : polyToSeries K (σ : K →+* K) P * f = polyToSeries K (σ : K →+* K) Q) :
    seriesToFrac f =
      (SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ P))⁻¹ *
        SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ Q) := by
  have hf : IsRational f := isRational_iff.mpr ⟨P, Q, hP, hPQ⟩
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac hf,
    seriesToLaurent_eq_toLaurentSeries_of_left_fraction hP hPQ]

@[simp]
theorem seriesToFrac_zero : seriesToFrac (0 : SkewSeries K (σ : K →+* K)) = 0 := by
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac isRational_zero, map_zero, map_zero]

@[simp]
theorem seriesToFrac_one : seriesToFrac (1 : SkewSeries K (σ : K →+* K)) = 1 := by
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac isRational_one, map_one, map_one]

@[simp]
theorem seriesToFrac_C (a : K) :
    seriesToFrac (Ring.SkewFormalPowerSeries.C a : SkewSeries K (σ : K →+* K)) =
      SkewFractionField.ofCoeff a := by
  have h1 : polyToSeries K (σ : K →+* K) 1 * Ring.SkewFormalPowerSeries.C a =
      polyToSeries K (σ : K →+* K) (TauCeti.OreExtension.C a) := by
    rw [map_one, one_mul, polyToSeries_C]
  rw [seriesToFrac_eq_of_left_fraction (P := 1) (Q := TauCeti.OreExtension.C a) one_ne_zero h1,
    map_one, map_one, inv_one, one_mul, skewPolyEquivSkewPolynomialRing_C]
  rfl

theorem seriesToFrac_add {f g : SkewSeries K (σ : K →+* K)}
    (hf : IsRational f) (hg : IsRational g) :
    seriesToFrac (f + g) = seriesToFrac f + seriesToFrac g := by
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac (hf.add hg), map_add, map_add,
    toLaurentSeries_seriesToFrac hf, toLaurentSeries_seriesToFrac hg]

theorem seriesToFrac_neg {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    seriesToFrac (-f) = -seriesToFrac f := by
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac hf.neg, map_neg, map_neg, toLaurentSeries_seriesToFrac hf]

theorem seriesToFrac_sub {f g : SkewSeries K (σ : K →+* K)}
    (hf : IsRational f) (hg : IsRational g) :
    seriesToFrac (f - g) = seriesToFrac f - seriesToFrac g := by
  rw [sub_eq_add_neg, seriesToFrac_add hf hg.neg, seriesToFrac_neg hg, sub_eq_add_neg]

theorem seriesToFrac_mul {f g : SkewSeries K (σ : K →+* K)}
    (hf : IsRational f) (hg : IsRational g) :
    seriesToFrac (f * g) = seriesToFrac f * seriesToFrac g := by
  apply SkewFractionField.toLaurentSeries_injective
  rw [toLaurentSeries_seriesToFrac (hf.mul hg), map_mul, map_mul,
    toLaurentSeries_seriesToFrac hf, toLaurentSeries_seriesToFrac hg]

theorem seriesToFrac_eq_zero_iff {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    seriesToFrac f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  apply seriesToLaurent_injective
  rw [← toLaurentSeries_seriesToFrac hf, h, map_zero, map_zero]

end FractionDegreeAndMap

section RegularTwistedSeries

variable {K : Type*} [Field K] {σ : K ≃+* K}

/-- A twisted formal power series `f ∈ K[[T; σ]]` is *regular* if it is rational and has
negative fraction degree (`fracDegree (seriesToFrac f) < 0`) in `K(T; σ)`. -/
def IsRegularSeries (f : SkewSeries K (σ : K →+* K)) : Prop :=
  IsRational f ∧ fracDegree (seriesToFrac f) < (0 : WithBot ℤ)

/-- Unfolding formula for `IsRegularSeries`. -/
theorem isRegularSeries_def (f : SkewSeries K (σ : K →+* K)) :
    IsRegularSeries f = (IsRational f ∧ fracDegree (seriesToFrac f) < (0 : WithBot ℤ)) := by
  rfl

/-- Characterization of `IsRegularSeries`. -/
@[grind =]
theorem isRegularSeries_iff {f : SkewSeries K (σ : K →+* K)} :
    IsRegularSeries f ↔ IsRational f ∧ fracDegree (seriesToFrac f) < (0 : WithBot ℤ) := by
  rfl

/-- Minimal-right-fraction degree characterization of regularity. -/
theorem isRegularSeries_iff_minimalRight_deg_lt {f : SkewSeries K (σ : K →+* K)} :
    IsRegularSeries f ↔
      IsRational f ∧
        (minimalRightNum f = 0 ∨
          (minimalRightNum f).natDegree < (minimalRightDen f).natDegree) := by
  rw [isRegularSeries_iff]
  refine ⟨fun ⟨hf, hdeg⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, hdeg⟩ ↦ ⟨hf, ?_⟩⟩
  · by_cases hP : minimalRightNum f = 0
    · exact Or.inl hP
    · right
      obtain ⟨hQ, _, _, _⟩ :=
        (isMinimalRightFraction_iff _ _ _).mp (isMinimalRightFraction_minimalRight hf)
      let e := skewPolyEquivSkewPolynomialRing K σ
      have heP : e (minimalRightNum f) ≠ 0 := fun h ↦ hP (e.map_eq_zero_iff.mp h)
      have heQ : e (minimalRightDen f) ≠ 0 := fun h ↦ hQ (e.map_eq_zero_iff.mp h)
      rw [seriesToFrac_of_isRational hf, fracDegree_right_fraction heP heQ,
        natDegree_skewPolyEquivSkewPolynomialRing, natDegree_skewPolyEquivSkewPolynomialRing]
        at hdeg
      have hlt : ((minimalRightNum f).natDegree : ℤ) - ((minimalRightDen f).natDegree : ℤ) < 0 :=
        WithBot.coe_lt_coe.mp hdeg
      omega
  · rcases hdeg with hP | hlt
    · rw [seriesToFrac_of_isRational hf, hP, map_zero, map_zero, zero_mul, fracDegree_zero]
      exact WithBot.bot_lt_coe _
    · by_cases hP : minimalRightNum f = 0
      · rw [seriesToFrac_of_isRational hf, hP, map_zero, map_zero, zero_mul, fracDegree_zero]
        exact WithBot.bot_lt_coe _
      · obtain ⟨hQ, _, _, _⟩ :=
          (isMinimalRightFraction_iff _ _ _).mp (isMinimalRightFraction_minimalRight hf)
        let e := skewPolyEquivSkewPolynomialRing K σ
        have heP : e (minimalRightNum f) ≠ 0 := fun h ↦ hP (e.map_eq_zero_iff.mp h)
        have heQ : e (minimalRightDen f) ≠ 0 := fun h ↦ hQ (e.map_eq_zero_iff.mp h)
        rw [seriesToFrac_of_isRational hf, fracDegree_right_fraction heP heQ,
          natDegree_skewPolyEquivSkewPolynomialRing, natDegree_skewPolyEquivSkewPolynomialRing]
        exact WithBot.coe_lt_coe.mpr (by omega)

@[simp]
theorem isRegularSeries_zero : IsRegularSeries (0 : SkewSeries K (σ : K →+* K)) :=
  ⟨isRational_zero, by rw [seriesToFrac_zero, fracDegree_zero]; exact WithBot.bot_lt_coe _⟩

private lemma withBot_int_add_lt_zero {a b : WithBot ℤ} (ha : a < 0) (hb : b < 0) :
    a + b < 0 := by
  cases a with
  | bot => simp
  | coe a =>
    cases b with
    | bot => simp
    | coe b =>
      change ((a + b : ℤ) : WithBot ℤ) < ((0 : ℤ) : WithBot ℤ)
      exact WithBot.coe_lt_coe.mpr (add_neg (WithBot.coe_lt_coe.mp ha) (WithBot.coe_lt_coe.mp hb))

private lemma withBot_int_add_lt_zero_of_le_of_lt {a b : WithBot ℤ} (ha : a ≤ 0) (hb : b < 0) :
    a + b < 0 := by
  cases a with
  | bot => simp
  | coe a =>
    cases b with
    | bot => simp
    | coe b =>
      change ((a + b : ℤ) : WithBot ℤ) < ((0 : ℤ) : WithBot ℤ)
      have ha' : a ≤ 0 := WithBot.coe_le_coe.mp ha
      have hb' : b < 0 := WithBot.coe_lt_coe.mp hb
      exact WithBot.coe_lt_coe.mpr (by omega)

theorem IsRegularSeries.add {f g : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f)
    (hg : IsRegularSeries g) : IsRegularSeries (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [seriesToFrac_add hf.1 hg.1]
  exact (fracDegree_add_le _ _).trans_lt (max_lt hf.2 hg.2)

theorem IsRegularSeries.neg {f : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f) :
    IsRegularSeries (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  rw [seriesToFrac_neg hf.1, fracDegree_neg]
  exact hf.2

theorem IsRegularSeries.sub {f g : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f)
    (hg : IsRegularSeries g) : IsRegularSeries (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsRegularSeries.mul {f g : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f)
    (hg : IsRegularSeries g) : IsRegularSeries (f * g) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [seriesToFrac_mul hf.1 hg.1, fracDegree_mul]
  exact withBot_int_add_lt_zero hf.2 hg.2

/-- Regular twisted series are closed under left scalar multiplication `C a * f`. -/
theorem isRegularSeries_smul_left (a : K) {f : SkewSeries K (σ : K →+* K)}
    (hf : IsRegularSeries f) :
    IsRegularSeries (Ring.SkewFormalPowerSeries.C a * f) := by
  refine ⟨(isRational_C a).mul hf.1, ?_⟩
  rw [seriesToFrac_mul (isRational_C a) hf.1, seriesToFrac_C, fracDegree_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [fracDegree_ofCoeff ha]
    exact withBot_int_add_lt_zero_of_le_of_lt le_rfl hf.2

/-- Regular twisted series are closed under right scalar multiplication `f * C a`. -/
theorem isRegularSeries_smul_right {f : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f)
    (a : K) : IsRegularSeries (f * Ring.SkewFormalPowerSeries.C a) := by
  refine ⟨hf.1.mul (isRational_C a), ?_⟩
  rw [seriesToFrac_mul hf.1 (isRational_C a), seriesToFrac_C, fracDegree_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [fracDegree_ofCoeff ha, add_comm]
    exact withBot_int_add_lt_zero_of_le_of_lt le_rfl hf.2

/-- The geometric series `geomOne = ∑_{n ≥ 0} T^n = (1 - T)⁻¹` is regular. -/
theorem isRegularSeries_geomOne :
    IsRegularSeries (Ring.SkewFormalPowerSeries.geomOne : SkewSeries K (σ : K →+* K)) := by
  let Q : SkewPoly K (σ : K →+* K) := 1 - TauCeti.OreExtension.X
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : SkewPoly K (σ : K →+* K) ↦ p.coeff 0) h0
    dsimp only [Q] at hc
    rw [TauCeti.OreExtension.coeff_sub, ← TauCeti.OreExtension.C_one,
      TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_X,
      TauCeti.OreExtension.coeff_zero] at hc
    simp at hc
  have hQ_deg : Q.natDegree = 1 := by
    refine le_antisymm ?_ (TauCeti.OreExtension.le_natDegree_of_ne_zero ?_)
    · refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
      dsimp only [Q]
      rw [TauCeti.OreExtension.coeff_sub, ← TauCeti.OreExtension.C_one,
        TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_X]
      simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
    · dsimp only [Q]
      rw [TauCeti.OreExtension.coeff_sub, ← TauCeti.OreExtension.C_one,
        TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_X]
      simp
  have hPQ : (Ring.SkewFormalPowerSeries.geomOne : SkewSeries K (σ : K →+* K)) *
      polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) 1 := by
    have hpoly : polyToSeries K (σ : K →+* K) Q = 1 - Ring.SkewFormalPowerSeries.X := by
      dsimp only [Q]
      rw [map_sub, map_one, polyToSeries_X]
    rw [hpoly, Ring.SkewFormalPowerSeries.geomOne_mul_one_sub_X, map_one]
  refine ⟨isRational_of_right_fraction hQ0 hPQ, ?_⟩
  let e := skewPolyEquivSkewPolynomialRing K σ
  have heQ : e Q ≠ 0 := fun h ↦ hQ0 (e.map_eq_zero_iff.mp h)
  have he1 : e 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  rw [seriesToFrac_eq_of_right_fraction hQ0 hPQ,
    fracDegree_right_fraction he1 heQ,
    natDegree_skewPolyEquivSkewPolynomialRing,
    natDegree_skewPolyEquivSkewPolynomialRing,
    TauCeti.OreExtension.natDegree_one, hQ_deg]
  exact WithBot.coe_lt_coe.mpr (by decide)

/-- Every scalar multiple `C a * geomOne` is regular. -/
theorem isRegularSeries_C_mul_geomOne (a : K) :
    IsRegularSeries (Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne :
      SkewSeries K (σ : K →+* K)) :=
  isRegularSeries_smul_left a isRegularSeries_geomOne

end RegularTwistedSeries

section RegularSubringAndErrata

/-- The set `H(σ)` of regular twisted series forms a non-unital subring of `K[[T; σ]]`. -/
noncomputable def regularNonUnitalSubring (K : Type*) [Field K] (σ : K ≃+* K) :
    NonUnitalSubring (SkewSeries K (σ : K →+* K)) where
  carrier := {f | IsRegularSeries f}
  mul_mem' hf hg := hf.mul hg
  zero_mem' := isRegularSeries_zero
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

@[simp]
theorem mem_regularNonUnitalSubring {K : Type*} [Field K] {σ : K ≃+* K}
    {f : SkewSeries K (σ : K →+* K)} :
    f ∈ regularNonUnitalSubring K σ ↔ IsRegularSeries f :=
  Iff.rfl

/-- The multiplicative unit `1` is not regular (`fracDegree 1 = 0`), so `H(σ)` is not a unital
subring of `K[[T; σ]]`. -/
theorem one_notMem_regularSeries {K : Type*} [Field K] {σ : K ≃+* K} :
    ¬ IsRegularSeries (1 : SkewSeries K (σ : K →+* K)) := by
  rintro ⟨_, hdeg⟩
  rw [seriesToFrac_one, fracDegree_one] at hdeg
  exact lt_irrefl (0 : WithBot ℤ) hdeg

/-- `H(σ)` cannot be the carrier of a unital `Subring` of `K[[T; σ]]`. -/
theorem not_exists_subring_regularSeries {K : Type*} [Field K] {σ : K ≃+* K} :
    ¬ ∃ S : Subring (SkewSeries K (σ : K →+* K)),
      (S : Set (SkewSeries K (σ : K →+* K))) = {f | IsRegularSeries f} := by
  rintro ⟨S, hS⟩
  have h1 : (1 : SkewSeries K (σ : K →+* K)) ∈ (S : Set (SkewSeries K (σ : K →+* K))) := S.one_mem
  rw [hS] at h1
  exact one_notMem_regularSeries h1

/-- The classical divergent-recurrence counterexample `∑_{n ≥ 0} n! T^n ∈ ℚ[[T; id]]`. -/
noncomputable def factorialSeries : SkewSeries ℚ (RingHom.id ℚ) :=
  Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ (Nat.factorial n : ℚ))

theorem factorialSeries_def :
    factorialSeries = Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ (Nat.factorial n : ℚ)) := by
  rfl

@[simp]
theorem coeff_factorialSeries (n : ℕ) : factorialSeries.coeff n = (Nat.factorial n : ℚ) := by
  rw [factorialSeries_def, Ring.SkewFormalPowerSeries.coeff_ofSeq]

/-- `factorialSeries` is not rational over `ℚ`. -/
theorem not_isRational_factorialSeries : ¬ IsRational factorialSeries := by
  intro hf
  obtain ⟨p, n₀, c, hp, hrec⟩ := isRational_iff_linearRecurrence.mp hf
  let M : ℚ := ∑ i : Fin p, |c i|
  obtain ⟨N, hNM⟩ := exists_nat_gt M
  let n : ℕ := max n₀ (max (p + 1) N)
  have hn₀ : n₀ ≤ n := le_max_left _ _
  have hnp : p + 1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnN : N ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hMlt : M < (n : ℚ) := hNM.trans_le (Nat.cast_le.mpr hnN)
  have hrec_n := hrec n hn₀
  have hiter_id : ∀ (k : ℕ) (x : ℚ), ((RingHom.id ℚ)^[k]) x = x := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, RingHom.id_apply]
  simp only [coeff_factorialSeries, hiter_id] at hrec_n
  have hfact_eq : (Nat.factorial n : ℚ) =
      -(∑ i : Fin p, c i * (Nat.factorial (n - (i.1 + 1)) : ℚ)) :=
    eq_neg_of_add_eq_zero_left hrec_n
  have hle_abs : (Nat.factorial n : ℚ) ≤
      ∑ i : Fin p, |c i| * (Nat.factorial (n - (i.1 + 1)) : ℚ) := by
    calc
      (Nat.factorial n : ℚ) = |(Nat.factorial n : ℚ)| :=
        (abs_of_nonneg (Nat.cast_nonneg (Nat.factorial n))).symm
      _ = |∑ i : Fin p, c i * (Nat.factorial (n - (i.1 + 1)) : ℚ)| := by
        rw [hfact_eq, abs_neg]
      _ ≤ ∑ i : Fin p, |c i * (Nat.factorial (n - (i.1 + 1)) : ℚ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin p, |c i| * (Nat.factorial (n - (i.1 + 1)) : ℚ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (Nat.factorial (n - (i.1 + 1)) : ℚ)) (Nat.cast_nonneg _)]
  have hle_pred : (∑ i : Fin p, |c i| * (Nat.factorial (n - (i.1 + 1)) : ℚ)) ≤
      M * (Nat.factorial (n - 1) : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hpos : (0 : ℚ) < (Nat.factorial (n - 1) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsucc : (Nat.factorial n : ℚ) = (n : ℚ) * (Nat.factorial (n - 1) : ℚ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  have hmul_le : (n : ℚ) * (Nat.factorial (n - 1) : ℚ) ≤ M * (Nat.factorial (n - 1) : ℚ) := by
    rw [← hsucc]
    exact hle_abs.trans hle_pred
  have hn_le_M : (n : ℚ) ≤ M := le_of_mul_le_mul_right hmul_le hpos
  exact not_lt_of_ge hn_le_M hMlt

/-- Any non-rational series such as `factorialSeries` vacuously satisfies that every reduced
representation has an invertible transition matrix. -/
theorem vacuous_forall_reduced_unit_factorialSeries :
    ∀ (m : ℕ) (R : SigmaLinearRep (RingHom.id ℚ) m), IsReduced R factorialSeries → IsUnit R.A :=
  fun m R hR ↦ False.elim <| not_isRational_factorialSeries <|
    isRational_iff_isRecognizable.mpr (isRecognizable_iff.mpr ⟨m, R, hR.isRep⟩)

/-- `factorialSeries` is not regular. -/
theorem not_isRegularSeries_factorialSeries :
    ¬ IsRegularSeries (σ := RingEquiv.refl ℚ) factorialSeries := fun h ↦
  not_isRational_factorialSeries h.1

/-- Literal unguarded item `(iii)` of Lemma `(L)CharacRegular` does not imply `(i)`:
`factorialSeries` vacuously satisfies item `(iii)` while failing regularity. -/
theorem not_characRegular_unguarded_item_iii :
    ¬ (∀ f : SkewSeries ℚ (RingEquiv.refl ℚ : ℚ →+* ℚ),
      (∀ (m : ℕ) (R : SigmaLinearRep (RingEquiv.refl ℚ : ℚ →+* ℚ) m),
        IsReduced R f → IsUnit R.A) → IsRegularSeries (σ := RingEquiv.refl ℚ) f) :=
  fun h ↦ not_isRegularSeries_factorialSeries
    (h factorialSeries vacuous_forall_reduced_unit_factorialSeries)

end RegularSubringAndErrata

section CharacRegular

variable {K : Type*} [Field K] {σ : K ≃+* K}

private lemma left_factor_X_of_coeff_zero {P : SkewPoly K (σ : K →+* K)} (hP0 : P.coeff 0 = 0) :
    ∃ P' : SkewPoly K (σ : K →+* K), P = TauCeti.OreExtension.X * P' := by
  let P' : SkewPoly K (σ : K →+* K) :=
    ∑ i ∈ Finset.range P.natDegree, TauCeti.OreExtension.monomial i (σ.symm (P.coeff (i + 1)))
  refine ⟨P', TauCeti.OreExtension.ext fun n ↦ ?_⟩
  cases n with
  | zero => rw [hP0, TauCeti.OreExtension.coeff_X_mul_zero]; rfl
  | succ n =>
    rw [TauCeti.OreExtension.coeff_X_mul_succ]
    change P.coeff (n + 1) = (σ : K →+* K) (P'.coeff n) + 0
    rw [add_zero, TauCeti.OreExtension.finsetSum_coeff]
    by_cases hn : n < P.natDegree
    · rw [Finset.sum_eq_single n]
      · rw [TauCeti.OreExtension.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact (σ.apply_symm_apply _).symm
      · intro i _ hin
        rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hin h).elim]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
    · have h0 : P.coeff (n + 1) = 0 :=
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      symm
      refine (map_eq_zero_iff (σ : K →+* K) σ.injective).mpr ?_
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
      rw [TauCeti.OreExtension.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma isRegularSeries_iff_exists_minPoly_coeff_zero_ne_zero
    (f : SkewSeries K (σ : K →+* K)) :
    IsRegularSeries f ↔
      ∃ R : SkewPoly K (σ : K →+* K), IsMinimalTwistedPoly f R ∧ R.coeff 0 ≠ 0 := by
  refine ⟨fun hf_reg ↦ ?_, fun ⟨R, hR, hR0⟩ ↦ ?_⟩
  · have hf := hf_reg.1
    let R := minPoly f
    have hR := isMinimalTwistedPoly_minPoly hf
    obtain ⟨hQ, _, _, _⟩ :=
      (isMinimalRightFraction_iff _ _ _).mp (isMinimalRightFraction_minimalRight hf)
    obtain ⟨hLR, _⟩ := minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq hf
      (isMinimalRightFraction_minimalRight hf) hR
    have hdeg := (isRegularSeries_iff_minimalRight_deg_lt.mp hf_reg).2
    have hlt : polyDegree (minimalRightNum f) < polyDegree (minimalRightDen f) := by
      rcases hdeg with hP0 | hlt
      · rw [hP0, polyDegree_zero, polyDegree_of_ne_zero hQ]
        exact WithBot.bot_lt_coe _
      · by_cases hP0 : minimalRightNum f = 0
        · rw [hP0, polyDegree_zero, polyDegree_of_ne_zero hQ]
          exact WithBot.bot_lt_coe _
        · rw [polyDegree_of_ne_zero hP0, polyDegree_of_ne_zero hQ]
          exact_mod_cast hlt
    have hk0 : (if polyDegree (minimalRightNum f) < polyDegree (minimalRightDen f)
        then 0 else (minimalRightNum f).natDegree - (minimalRightDen f).natDegree + 1) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [hk0, pow_zero, one_mul] at hLR
    refine ⟨R, hR, ?_⟩
    dsimp only [R]
    rw [← hLR, coeff_leftReciprocal, ite_eq_left_iff.mpr (by simp), Nat.sub_zero,
      Function.iterate_zero_apply, ← TauCeti.OreExtension.leadingCoeff_def]
    exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hQ
  · obtain ⟨hRmonic, hRI⟩ := (isMinimalTwistedPoly_iff _ _).mp hR
    have hf : IsRational f := by
      rw [isRational_iff_syntacticIdeal_ne_bot, hRI]
      intro hbot
      exact hRmonic.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self R))
    obtain ⟨hQ, _, _, _⟩ :=
      (isMinimalRightFraction_iff _ _ _).mp (isMinimalRightFraction_minimalRight hf)
    obtain ⟨hLR, _⟩ := minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq hf
      (isMinimalRightFraction_minimalRight hf) hR
    have hk0 : (if polyDegree (minimalRightNum f) < polyDegree (minimalRightDen f)
        then 0 else (minimalRightNum f).natDegree - (minimalRightDen f).natDegree + 1) = 0 := by
      by_contra hk
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hk', pow_succ', mul_assoc] at hLR
      have hc0 := congrArg (fun p : SkewPoly K (σ : K →+* K) ↦ p.coeff 0) hLR
      rw [TauCeti.OreExtension.coeff_X_mul_zero] at hc0
      exact hR0 hc0.symm
    have hlt : polyDegree (minimalRightNum f) < polyDegree (minimalRightDen f) := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hk0
      omega
    refine isRegularSeries_iff_minimalRight_deg_lt.mpr ⟨hf, ?_⟩
    by_cases hP0 : minimalRightNum f = 0
    · exact Or.inl hP0
    · right
      rw [polyDegree_of_ne_zero hP0, polyDegree_of_ne_zero hQ] at hlt
      exact_mod_cast hlt

private lemma isUnit_of_isReduced_of_minimal_coeff_zero_ne_zero
    {f : SkewSeries K (σ : K →+* K)} {R : SkewPoly K (σ : K →+* K)}
    (hR : IsMinimalTwistedPoly f R) (hR0 : R.coeff 0 ≠ 0)
    {m : ℕ} {R_rep : SigmaLinearRep (σ : K →+* K) m} (hRep : IsReduced R_rep f) :
    IsUnit R_rep.A := by
  obtain ⟨_, hRI⟩ := (isMinimalTwistedPoly_iff _ _).mp hR
  have hmem : R ∈ syntacticIdeal f := hRI ▸ Ideal.mem_span_singleton_self R
  have hker : repEvalMap R_rep R = 0 := (mem_syntacticIdeal_iff_repEval_eq_zero hRep R).mp hmem
  have hR_decomp : R = TauCeti.OreExtension.monomial 0 (R.coeff 0) +
      ∑ k ∈ Finset.range R.natDegree,
        TauCeti.OreExtension.monomial (k + 1) (R.coeff (k + 1)) := by
    ext n
    rw [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.finsetSum_coeff,
      TauCeti.OreExtension.coeff_monomial]
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have h0 : (∑ k ∈ Finset.range R.natDegree,
          (TauCeti.OreExtension.monomial (k + 1) (R.coeff (k + 1)) :
            SkewPoly K (σ : K →+* K)).coeff 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      rw [h0, add_zero]
    | succ n =>
      simp only [show (0 : ℕ) ≠ n + 1 by omega, ↓reduceIte, zero_add]
      by_cases hn : n < R.natDegree
      · rw [Finset.sum_eq_single n]
        · rw [TauCeti.OreExtension.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · intro k _ hkn
          rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
      · have h0 : R.coeff (n + 1) = 0 :=
          TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hterm : ∀ k : ℕ,
      repEvalMap R_rep (TauCeti.OreExtension.monomial (k + 1) (R.coeff (k + 1))) =
        R_rep.A * (R.coeff (k + 1) • ((sigmaProd (σ : K →+* K) R_rep.A k).map (σ : K →+* K) *
          R_rep.Y.map ((σ : K →+* K)^[k + 1]))) := by
    intro k
    rw [repEvalMap_monomial, sigmaProd_succ', Matrix.mul_assoc, Matrix.mul_smul]
  have hY0 : R_rep.Y.map ((σ : K →+* K)^[0]) = R_rep.Y := by ext i j; simp
  have h0term : repEvalMap R_rep (TauCeti.OreExtension.monomial 0 (R.coeff 0)) =
      R.coeff 0 • R_rep.Y := by
    rw [repEvalMap_monomial, sigmaProd_zero, Matrix.one_mul, hY0]
  let V : Matrix (Fin m) (Fin 1) K :=
    ∑ k ∈ Finset.range R.natDegree,
      R.coeff (k + 1) • ((sigmaProd (σ : K →+* K) R_rep.A k).map (σ : K →+* K) *
        R_rep.Y.map ((σ : K →+* K)^[k + 1]))
  have hAV : R.coeff 0 • R_rep.Y + R_rep.A * V = 0 := by
    calc
      R.coeff 0 • R_rep.Y + R_rep.A * V
          = repEvalMap R_rep (TauCeti.OreExtension.monomial 0 (R.coeff 0)) +
              ∑ k ∈ Finset.range R.natDegree,
                repEvalMap R_rep (TauCeti.OreExtension.monomial (k + 1) (R.coeff (k + 1))) := by
            rw [h0term, Matrix.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
      _ = repEvalMap R_rep R := by
            conv_rhs => rw [hR_decomp]
            rw [map_add, map_sum]
      _ = 0 := hker
  let W : Matrix (Fin m) (Fin 1) K := -(R.coeff 0)⁻¹ • V
  have hYW : R_rep.Y = R_rep.A * W := by
    have hsm : R.coeff 0 • R_rep.Y = -(R_rep.A * V) := eq_neg_of_add_eq_zero_left hAV
    calc
      R_rep.Y = (R.coeff 0)⁻¹ • (R.coeff 0 • R_rep.Y) := by
        rw [smul_smul, inv_mul_cancel₀ hR0, one_smul]
      _ = (R.coeff 0)⁻¹ • (-(R_rep.A * V)) := by rw [hsm]
      _ = R_rep.A * W := by
        dsimp only [W]
        rw [neg_smul, Matrix.mul_neg, Matrix.mul_smul, smul_neg]
  let mulLeftA : Matrix (Fin m) (Fin 1) K →ₗ[K] Matrix (Fin m) (Fin 1) K :=
    { toFun := (R_rep.A * ·)
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
  have hgen_mem : ∀ n : ℕ,
      sigmaProd (σ : K →+* K) R_rep.A n * R_rep.Y.map ((σ : K →+* K)^[n]) ∈
        LinearMap.range mulLeftA := by
    intro n
    cases n with
    | zero =>
      refine ⟨W, ?_⟩
      dsimp only [mulLeftA, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sigmaProd_zero, Matrix.one_mul, hY0, hYW]
    | succ k =>
      refine ⟨(sigmaProd (σ : K →+* K) R_rep.A k).map (σ : K →+* K) *
        R_rep.Y.map ((σ : K →+* K)^[k + 1]), ?_⟩
      dsimp only [mulLeftA, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sigmaProd_succ', Matrix.mul_assoc]
  have htop : LinearMap.range mulLeftA = ⊤ := by
    rw [eq_top_iff, ← span_sigmaProd_mul_eq_top_of_isReduced hRep]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen_mem)
  have hcol : ∀ j : Fin m, ∃ w : Matrix (Fin m) (Fin 1) K,
      R_rep.A * w = Matrix.of fun i _ ↦ if i = j then 1 else 0 := fun j ↦ by
    have hmem_top : (Matrix.of fun i (_ : Fin 1) ↦ if i = j then (1 : K) else 0) ∈
        LinearMap.range mulLeftA := by
      rw [htop]; trivial
    rcases hmem_top with ⟨w, hw⟩
    exact ⟨w, hw⟩
  choose w hw using hcol
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ w j i 0
  have hAB : R_rep.A * B = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin 1) K ↦ M i 0) (hw j)
    rw [Matrix.mul_apply, Matrix.of_apply] at hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (Finset.sum_congr rfl fun k _ ↦ by simp [B]).trans hij
  have hdet : R_rep.A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det R_rep.A).mpr (isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩)

private noncomputable def matrixColEquivFunLocal (m : ℕ) :
    Matrix (Fin m) (Fin 1) K ≃ₗ[K] (Fin m → K) where
  toFun A i := A i 0
  invFun v i _ := v i
  left_inv A := by ext i j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coeff_zero_ne_zero_of_exists_isRep_isUnit
    {f : SkewSeries K (σ : K →+* K)} {m : ℕ} {R_rep : SigmaLinearRep (σ : K →+* K) m}
    (hRep : IsRep R_rep f) (hA : IsUnit R_rep.A) :
    ∃ R : SkewPoly K (σ : K →+* K), IsMinimalTwistedPoly f R ∧ R.coeff 0 ≠ 0 := by
  have hf : IsRational f :=
    isRational_iff_isRecognizable.mpr (isRecognizable_iff.mpr ⟨m, R_rep, hRep⟩)
  let R := minPoly f
  have hR := isMinimalTwistedPoly_minPoly hf
  obtain ⟨_, hRI⟩ := (isMinimalTwistedPoly_iff _ _).mp hR
  refine ⟨R, hR, ?_⟩
  have hmul_ker : ∀ (Q P : SkewPoly K (σ : K →+* K)),
      P ∈ LinearMap.ker (repEvalMap R_rep) → Q * P ∈ LinearMap.ker (repEvalMap R_rep) := by
    intro Q P hP
    rw [LinearMap.mem_ker] at hP ⊢
    rw [← TauCeti.OreExtension.sum_monomial_eq Q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← TauCeti.OreExtension.smul_eq_C_mul,
      smul_mul_assoc, LinearMap.map_smul, repEvalMap_X_pow_mul, hP]
    ext i j; simp
  let J : Ideal (SkewPoly K (σ : K →+* K)) :=
    { carrier := LinearMap.ker (repEvalMap R_rep)
      zero_mem' := (LinearMap.ker (repEvalMap R_rep)).zero_mem
      add_mem' := (LinearMap.ker (repEvalMap R_rep)).add_mem
      smul_mem' := fun Q P hP ↦ hmul_ker Q P hP }
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hker_bot : LinearMap.ker (repEvalMap R_rep) = ⊥ := by
      ext P
      exact SetLike.ext_iff.mp hbot P
    have hinj : Function.Injective (repEvalMap R_rep) := LinearMap.ker_eq_bot.mp hker_bot
    let b := TauCeti.OreExtension.monomialBasis
      (σ := (σ : K →+* K).toIntAlgHom)
      (δ := (0 : TauCeti.SigmaDerivation (σ : K →+* K).toIntAlgHom))
    have hli : LinearIndependent K
        (fun i : Fin (m + 1) ↦ repEvalMap R_rep (b i.1)) :=
      (b.linearIndependent.comp (Fin.val : Fin (m + 1) → ℕ) Fin.val_injective).map'
        (repEvalMap R_rep) (LinearMap.ker_eq_bot.mpr hinj)
    have hle := hli.fintype_card_le_finrank
    have hfin : Module.finrank K (Matrix (Fin m) (Fin 1) K) = m := by
      rw [(matrixColEquivFunLocal (K := K) m).finrank_eq, Module.finrank_fin_fun K]
    rw [Fintype.card_fin, hfin] at hle
    exact (Nat.not_succ_le_self m) hle
  obtain ⟨P, hPmonic, hJP⟩ := TauCeti.OreExtension.exists_monic_span_singleton_of_ne_bot hJ_ne
  have hP0 : P.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨P', hPP'⟩ := left_factor_X_of_coeff_zero h0
    have hPmem : P ∈ J := hJP ▸ Ideal.mem_span_singleton_self P
    have hPker : repEvalMap R_rep P = 0 := LinearMap.mem_ker.mp hPmem
    rw [hPP', ← pow_one (TauCeti.OreExtension.X : SkewPoly K (σ : K →+* K)),
      repEvalMap_X_pow_mul] at hPker
    have hmap_id : R_rep.A.map ((σ : K →+* K)^[0]) = R_rep.A := by ext i j; simp
    have hsig1 : sigmaProd (σ : K →+* K) R_rep.A 1 = R_rep.A := by
      rw [sigmaProd_succ, sigmaProd_zero, Matrix.one_mul, hmap_id]
    rw [hsig1, Function.iterate_one] at hPker
    obtain ⟨uA, huA⟩ := hA
    have hmap0 : (repEvalMap R_rep P').map (σ : K →+* K) = 0 := by
      have hmul := congrArg (uA⁻¹.1 * ·) hPker
      rw [← Matrix.mul_assoc, ← huA, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hmul
      exact hmul
    have hP'0 : repEvalMap R_rep P' = 0 := by
      ext i j
      exact σ.injective ((congrFun (congrFun hmap0 i) j).trans (map_zero (σ : K →+* K)).symm)
    have hP'mem : P' ∈ J := LinearMap.mem_ker.mpr hP'0
    rw [hJP] at hP'mem
    obtain ⟨S, hSP⟩ := Ideal.mem_span_singleton'.mp hP'mem
    have hP'ne : P' ≠ 0 := fun h ↦ hPmonic.ne_zero (by rw [hPP', h, mul_zero])
    have hSne : S ≠ 0 := fun h ↦ hP'ne (by rw [← hSP, h, zero_mul])
    have hXne : (TauCeti.OreExtension.X : SkewPoly K (σ : K →+* K)) ≠ 0 :=
      TauCeti.OreExtension.monic_X.ne_zero
    have hdeg1 : P.natDegree = 1 + P'.natDegree := by
      rw [hPP', TauCeti.OreExtension.natDegree_mul σ.injective hXne hP'ne,
        TauCeti.OreExtension.natDegree_X]
    have hdeg2 : P'.natDegree = S.natDegree + P.natDegree := by
      rw [← hSP, TauCeti.OreExtension.natDegree_mul σ.injective hSne hPmonic.ne_zero]
    omega
  have hPmem : P ∈ J := hJP ▸ Ideal.mem_span_singleton_self P
  have hle_syn : (J : Ideal (SkewPoly K (σ : K →+* K))) ≤ syntacticIdeal f :=
    fun Q hQ ↦ ker_repEvalMap_le_syntacticIdeal hRep hQ
  have hPinR : P ∈ Ideal.span ({R} : Set (SkewPoly K (σ : K →+* K))) :=
    hRI ▸ hle_syn hPmem
  obtain ⟨S, hSR⟩ := Ideal.mem_span_singleton'.mp hPinR
  have hc0 : P.coeff 0 = S.coeff 0 * R.coeff 0 := by
    rw [← hSR, TauCeti.OreExtension.coeff_mul_zero_derivation,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Function.iterate_zero_apply]
  intro hR0
  rw [hR0, mul_zero] at hc0
  exact hP0 hc0

/-- Four-way characterization of regular twisted formal power series over `(K, σ)`. -/
theorem regular_tfae (f : SkewSeries K (σ : K →+* K)) :
    List.TFAE [
      IsRegularSeries f,
      ∃ R : SkewPoly K (σ : K →+* K), IsMinimalTwistedPoly f R ∧ R.coeff 0 ≠ 0,
      IsRational f ∧ ∀ (m : ℕ) (R : SigmaLinearRep (σ : K →+* K) m), IsReduced R f → IsUnit R.A,
      ∃ (m : ℕ) (R : SigmaLinearRep (σ : K →+* K) m), IsRep R f ∧ IsUnit R.A
    ] := by
  tfae_have 1 ↔ 2 := isRegularSeries_iff_exists_minPoly_coeff_zero_ne_zero f
  tfae_have 2 → 3 := by
    rintro ⟨R, hR, hR0⟩
    obtain ⟨hRmonic, hRI⟩ := (isMinimalTwistedPoly_iff _ _).mp hR
    refine ⟨?_, fun m R_rep hRep ↦ isUnit_of_isReduced_of_minimal_coeff_zero_ne_zero hR hR0 hRep⟩
    rw [isRational_iff_syntacticIdeal_ne_bot, hRI]
    intro hbot
    exact hRmonic.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self R))
  tfae_have 3 → 4 := by
    rintro ⟨hf, hunit⟩
    obtain ⟨m, R_rep, hRep⟩ := exists_isReduced_of_isRational hf
    exact ⟨m, R_rep, hRep.isRep, hunit m R_rep hRep⟩
  tfae_have 4 → 2 := by
    rintro ⟨m, R_rep, hRep, hA⟩
    exact coeff_zero_ne_zero_of_exists_isRep_isUnit hRep hA
  tfae_finish

/-- Regularity is equivalent to rationality plus nonzero constant term of `minPoly f`. -/
theorem isRegularSeries_iff_minPoly_coeff_zero_ne_zero {f : SkewSeries K (σ : K →+* K)} :
    IsRegularSeries f ↔ IsRational f ∧ (minPoly f).coeff 0 ≠ 0 := by
  have hiff : IsRegularSeries f ↔
      ∃ R : SkewPoly K (σ : K →+* K), IsMinimalTwistedPoly f R ∧ R.coeff 0 ≠ 0 :=
    (regular_tfae f).out 1 2
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hf, h0⟩ ↦ ?_⟩
  · obtain ⟨R, hR, hR0⟩ := hiff.mp h
    rwa [← eq_minPoly_of_isMinimalTwistedPoly hR]
  · exact hiff.mpr ⟨minPoly f, isMinimalTwistedPoly_minPoly hf, h0⟩

/-- Regularity is equivalent to rationality plus invertibility of `R.A` for all reduced
representations `R` of `f`. -/
theorem isRegularSeries_iff_forall_isReduced_isUnit {f : SkewSeries K (σ : K →+* K)} :
    IsRegularSeries f ↔
      IsRational f ∧
        ∀ (m : ℕ) (R : SigmaLinearRep (σ : K →+* K) m), IsReduced R f → IsUnit R.A :=
  (regular_tfae f).out 1 3

/-- Regularity is equivalent to admitting a `σ`-linear representation with invertible transition
matrix `A`. -/
theorem isRegularSeries_iff_exists_isRep_isUnit {f : SkewSeries K (σ : K →+* K)} :
    IsRegularSeries f ↔
      ∃ (m : ℕ) (R : SigmaLinearRep (σ : K →+* K) m), IsRep R f ∧ IsUnit R.A :=
  (regular_tfae f).out 1 4

end CharacRegular

section KroneckerAndHadamardAlgebra

private def finOneProdEquiv : Fin 1 × Fin 1 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := (0, 0)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  right_inv _ := Subsingleton.elim _ _

/-- Kronecker product of two `σ`-linear representations. -/
def kroneckerRep {K : Type*} [CommRing K] {σ : K →+* K} {m n : ℕ}
    (R₁ : SigmaLinearRep σ m) (R₂ : SigmaLinearRep σ n) : SigmaLinearRep σ (m * n) where
  X := Matrix.reindex finOneProdEquiv finProdFinEquiv (R₁.X ⊗ₖ R₂.X)
  A := Matrix.reindex finProdFinEquiv finProdFinEquiv (R₁.A ⊗ₖ R₂.A)
  Y := Matrix.reindex finProdFinEquiv finOneProdEquiv (R₁.Y ⊗ₖ R₂.Y)

private lemma matrix_reindex_mul {K : Type*} [Semiring K] {α β γ α' β' γ' : Type*}
    [Fintype β] [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (M : Matrix α β K) (N : Matrix β γ K) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₂.symm
    (fun b' ↦ M (e₁.symm i) (e₂.symm b') * N (e₂.symm b') (e₃.symm j))
    (fun b ↦ M (e₁.symm i) b * N b (e₃.symm j)) (fun _ ↦ rfl)

private lemma matrix_reindex_one {K : Type*} [Semiring K] {α α' : Type*}
    [DecidableEq α] [DecidableEq α'] (e : α ≃ α') :
    Matrix.reindex e e (1 : Matrix α α K) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]

private lemma sigmaProd_kroneckerRep {K : Type*} [CommRing K] {σ : K →+* K} {m n : ℕ}
    (R₁ : SigmaLinearRep σ m) (R₂ : SigmaLinearRep σ n) (k : ℕ) :
    sigmaProd σ (kroneckerRep R₁ R₂).A k =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (sigmaProd σ R₁.A k ⊗ₖ sigmaProd σ R₂.A k) := by
  induction k with
  | zero =>
    rw [sigmaProd_zero, sigmaProd_zero, sigmaProd_zero, Matrix.one_kronecker_one,
      matrix_reindex_one]
  | succ k ih =>
    rw [sigmaProd_succ, sigmaProd_succ, sigmaProd_succ, ih]
    have hmap1 : ((kroneckerRep R₁ R₂).A).map (σ^[k]) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (R₁.A.map (σ^[k]) ⊗ₖ R₂.A.map (σ^[k])) := by
      ext i j
      simp [kroneckerRep, Matrix.reindex_apply, Matrix.kroneckerMap, iterate_map_mul]
    rw [hmap1, matrix_reindex_mul, Matrix.mul_kronecker_mul]

/-- The Kronecker representation `kroneckerRep R₁ R₂` represents `hadamard f g`. -/
theorem isRep_kroneckerRep {K : Type*} [CommRing K] {σ : K →+* K} {m n : ℕ}
    {R₁ : SigmaLinearRep σ m} {R₂ : SigmaLinearRep σ n} {f g : SkewSeries K σ}
    (hf : IsRep R₁ f) (hg : IsRep R₂ g) :
    IsRep (kroneckerRep R₁ R₂) (hadamard f g) := by
  rw [isRep_iff]
  intro k
  rw [coeff_hadamard, isRep_iff.mp hf k, isRep_iff.mp hg k, SigmaLinearRep.evalCoeff_def,
    SigmaLinearRep.evalCoeff_def, SigmaLinearRep.evalCoeff_def]
  have hX : (kroneckerRep R₁ R₂).X =
      Matrix.reindex finOneProdEquiv finProdFinEquiv (R₁.X ⊗ₖ R₂.X) := rfl
  have hY : (kroneckerRep R₁ R₂).Y.map (σ^[k]) =
      Matrix.reindex finProdFinEquiv finOneProdEquiv
        (R₁.Y.map (σ^[k]) ⊗ₖ R₂.Y.map (σ^[k])) := by
    ext i j
    simp [kroneckerRep, Matrix.reindex_apply, Matrix.kroneckerMap, iterate_map_mul]
  rw [hX, sigmaProd_kroneckerRep, hY, matrix_reindex_mul, matrix_reindex_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [Matrix.reindex_apply, finOneProdEquiv, Matrix.kroneckerMap]

/-- Invertibility of transition matrices is preserved by `kroneckerRep`. -/
theorem isUnit_kroneckerRep_A {K : Type*} [CommRing K] {σ : K →+* K} {m n : ℕ}
    {R₁ : SigmaLinearRep σ m} {R₂ : SigmaLinearRep σ n}
    (h₁ : IsUnit R₁.A) (h₂ : IsUnit R₂.A) : IsUnit (kroneckerRep R₁ R₂).A := by
  have hk : IsUnit (R₁.A ⊗ₖ R₂.A) := Matrix.IsUnit.kronecker h₁ h₂
  exact RingHom.isUnit_map (Matrix.reindexRingEquiv (R := K) finProdFinEquiv).toRingHom hk

/-- The Hadamard product of two regular twisted series is regular. -/
theorem IsRegularSeries.hadamard {K : Type*} [Field K] {σ : K ≃+* K}
    {f g : SkewSeries K (σ : K →+* K)} (hf : IsRegularSeries f) (hg : IsRegularSeries g) :
    IsRegularSeries (Papers.arxiv_2202_11131.hadamard f g) := by
  obtain ⟨m₁, R₁, hRep₁, hA₁⟩ := isRegularSeries_iff_exists_isRep_isUnit.mp hf
  obtain ⟨m₂, R₂, hRep₂, hA₂⟩ := isRegularSeries_iff_exists_isRep_isUnit.mp hg
  exact isRegularSeries_iff_exists_isRep_isUnit.mpr
    ⟨m₁ * m₂, kroneckerRep R₁ R₂, isRep_kroneckerRep hRep₁ hRep₂,
      isUnit_kroneckerRep_A hA₁ hA₂⟩

/-- The *twisted Hadamard algebra* `H(σ)`, consisting of regular twisted formal power series
equipped with pointwise addition and the Hadamard product `hadamard` as multiplication, with
multiplicative identity `(1 - T)⁻¹ = geomOne`. -/
@[ext]
structure TwistedHadamardAlgebra (K : Type*) [Field K] (σ : K ≃+* K) where
  /-- The underlying regular twisted formal power series. -/
  val : SkewSeries K (σ : K →+* K)
  /-- Regularity certificate for `val`. -/
  isRegular : IsRegularSeries val

section TwistedHadamardAlgebraInstances

variable {K : Type*} [Field K] {σ : K ≃+* K}

instance instZeroTwistedHadamardAlgebra : Zero (TwistedHadamardAlgebra K σ) :=
  ⟨⟨0, isRegularSeries_zero⟩⟩

instance instOneTwistedHadamardAlgebra : One (TwistedHadamardAlgebra K σ) :=
  ⟨⟨Ring.SkewFormalPowerSeries.geomOne, isRegularSeries_geomOne⟩⟩

instance instAddTwistedHadamardAlgebra : Add (TwistedHadamardAlgebra K σ) :=
  ⟨fun x y ↦ ⟨x.val + y.val, x.isRegular.add y.isRegular⟩⟩

instance instNegTwistedHadamardAlgebra : Neg (TwistedHadamardAlgebra K σ) :=
  ⟨fun x ↦ ⟨-x.val, x.isRegular.neg⟩⟩

instance instSubTwistedHadamardAlgebra : Sub (TwistedHadamardAlgebra K σ) :=
  ⟨fun x y ↦ ⟨x.val - y.val, x.isRegular.sub y.isRegular⟩⟩

instance instMulTwistedHadamardAlgebra : Mul (TwistedHadamardAlgebra K σ) :=
  ⟨fun x y ↦ ⟨hadamard x.val y.val, x.isRegular.hadamard y.isRegular⟩⟩

instance instSMulTwistedHadamardAlgebra : SMul K (TwistedHadamardAlgebra K σ) :=
  ⟨fun a x ↦ ⟨Ring.SkewFormalPowerSeries.C a * x.val, isRegularSeries_smul_left a x.isRegular⟩⟩

@[simp]
theorem twistedHadamardAlgebra_zero_val :
    (0 : TwistedHadamardAlgebra K σ).val = 0 := by rfl

@[simp]
theorem twistedHadamardAlgebra_one_val :
    (1 : TwistedHadamardAlgebra K σ).val = Ring.SkewFormalPowerSeries.geomOne := by rfl

@[simp]
theorem twistedHadamardAlgebra_add_val (x y : TwistedHadamardAlgebra K σ) :
    (x + y).val = x.val + y.val := by rfl

@[simp]
theorem twistedHadamardAlgebra_neg_val (x : TwistedHadamardAlgebra K σ) :
    (-x).val = -x.val := by rfl

@[simp]
theorem twistedHadamardAlgebra_sub_val (x y : TwistedHadamardAlgebra K σ) :
    (x - y).val = x.val - y.val := by rfl

@[simp]
theorem twistedHadamardAlgebra_mul_val (x y : TwistedHadamardAlgebra K σ) :
    (x * y).val = hadamard x.val y.val := by rfl

@[simp]
theorem twistedHadamardAlgebra_smul_val (a : K) (x : TwistedHadamardAlgebra K σ) :
    (a • x).val = Ring.SkewFormalPowerSeries.C a * x.val := by rfl

/-- Commutative ring structure on `TwistedHadamardAlgebra K σ` under Hadamard multiplication. -/
noncomputable instance instCommRingTwistedHadamardAlgebra :
    CommRing (TwistedHadamardAlgebra K σ) where
  add := (· + ·)
  add_assoc x y z := TwistedHadamardAlgebra.ext (add_assoc x.val y.val z.val)
  zero := 0
  zero_add x := TwistedHadamardAlgebra.ext (zero_add x.val)
  add_zero x := TwistedHadamardAlgebra.ext (add_zero x.val)
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg x y := TwistedHadamardAlgebra.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := TwistedHadamardAlgebra.ext (neg_add_cancel x.val)
  add_comm x y := TwistedHadamardAlgebra.ext (add_comm x.val y.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  left_distrib x y z := TwistedHadamardAlgebra.ext (hadamard_add_right x.val y.val z.val)
  right_distrib x y z := TwistedHadamardAlgebra.ext (hadamard_add_left x.val y.val z.val)
  zero_mul x := TwistedHadamardAlgebra.ext (hadamard_zero_left x.val)
  mul_zero x := TwistedHadamardAlgebra.ext (hadamard_zero_right x.val)
  mul_assoc x y z := TwistedHadamardAlgebra.ext (hadamard_assoc x.val y.val z.val)
  one := 1
  one_mul x := TwistedHadamardAlgebra.ext (hadamard_geomOne_left x.val)
  mul_one x := TwistedHadamardAlgebra.ext (hadamard_geomOne_right x.val)
  mul_comm x y := TwistedHadamardAlgebra.ext (hadamard_comm x.val y.val)
  npow := npowRec

/-- Commutative `K`-algebra structure on `TwistedHadamardAlgebra K σ`, sending `a ∈ K` to
`C a * geomOne = ∑_{n ≥ 0} a T^n`. -/
noncomputable instance instAlgebraTwistedHadamardAlgebra :
    Algebra K (TwistedHadamardAlgebra K σ) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun a ↦
        ⟨Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne,
          isRegularSeries_C_mul_geomOne a⟩
      map_one' := TwistedHadamardAlgebra.ext (by
        change Ring.SkewFormalPowerSeries.C (1 : K) * Ring.SkewFormalPowerSeries.geomOne =
          Ring.SkewFormalPowerSeries.geomOne
        rw [map_one, one_mul])
      map_mul' a b := TwistedHadamardAlgebra.ext (by
        change Ring.SkewFormalPowerSeries.C (a * b) * Ring.SkewFormalPowerSeries.geomOne =
          hadamard (Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne)
            (Ring.SkewFormalPowerSeries.C b * Ring.SkewFormalPowerSeries.geomOne)
        refine Ring.SkewFormalPowerSeries.coeff_injective (funext fun n ↦ ?_)
        rw [coeff_hadamard, coeff_C_mul', coeff_C_mul', coeff_C_mul',
          Ring.SkewFormalPowerSeries.coeff_geomOne, mul_one, mul_one, mul_one])
      map_zero' := TwistedHadamardAlgebra.ext (by
        change Ring.SkewFormalPowerSeries.C (0 : K) * Ring.SkewFormalPowerSeries.geomOne = 0
        rw [map_zero, zero_mul])
      map_add' a b := TwistedHadamardAlgebra.ext (by
        change Ring.SkewFormalPowerSeries.C (a + b) * Ring.SkewFormalPowerSeries.geomOne =
          Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne +
            Ring.SkewFormalPowerSeries.C b * Ring.SkewFormalPowerSeries.geomOne
        rw [map_add, add_mul]) }
  commutes' _ _ := mul_comm _ _
  smul_def' a x := TwistedHadamardAlgebra.ext (by
    change Ring.SkewFormalPowerSeries.C a * x.val =
      hadamard (Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne) x.val
    refine Ring.SkewFormalPowerSeries.coeff_injective (funext fun n ↦ ?_)
    rw [coeff_hadamard, coeff_C_mul', coeff_C_mul',
      Ring.SkewFormalPowerSeries.coeff_geomOne, mul_one])

@[simp]
theorem twistedHadamardAlgebra_algebraMap_val (a : K) :
    (algebraMap K (TwistedHadamardAlgebra K σ) a).val =
      Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.geomOne := by rfl

/-- The multiplicative identity of `H(σ)` satisfies `(1 - T) * 1_{H(σ)} = 1` in `K[[T; σ]]`. -/
theorem one_sub_X_mul_twistedHadamardAlgebra_one :
    (1 - (Ring.SkewFormalPowerSeries.X : SkewSeries K (σ : K →+* K))) *
      (1 : TwistedHadamardAlgebra K σ).val = 1 := by
  rw [twistedHadamardAlgebra_one_val]
  exact Ring.SkewFormalPowerSeries.one_sub_X_mul_geomOne

end TwistedHadamardAlgebraInstances

end KroneckerAndHadamardAlgebra

section GF4Witnesses

/-- A witness coefficient `α ∈ GF(4)` not fixed by Frobenius `a ↦ a^2`. -/
noncomputable def gf4NoncommCoeff : GaloisField 2 2 :=
  exists_noncomm_skewPolynomialRing.choose

theorem gf4FrobeniusEquiv_gf4NoncommCoeff_ne :
    gf4FrobeniusEquiv gf4NoncommCoeff ≠ gf4NoncommCoeff := by
  have h := exists_noncomm_skewPolynomialRing.choose_spec
  change (SkewPolynomialRing.X : SkewPolynomialRing (GaloisField 2 2) gf4FrobeniusEquiv) *
      SkewPolynomialRing.C gf4NoncommCoeff ≠
    SkewPolynomialRing.C gf4NoncommCoeff * SkewPolynomialRing.X at h
  intro heq
  apply h
  rw [SkewPolynomialRing.X_mul_C, heq]

theorem gf4NoncommCoeff_ne_zero : gf4NoncommCoeff ≠ 0 := by
  intro h0
  apply gf4FrobeniusEquiv_gf4NoncommCoeff_ne
  rw [h0, map_zero]

/-- Non-centrality witness in `SkewPoly (GaloisField 2 2) (gf4FrobeniusEquiv : _ →+* _)`:
`C α * T ≠ T * C α`. -/
theorem gf4_skewPoly_noncomm :
    (TauCeti.OreExtension.C gf4NoncommCoeff :
        SkewPoly (GaloisField 2 2)
          (gf4FrobeniusEquiv : GaloisField 2 2 →+* GaloisField 2 2)) *
        TauCeti.OreExtension.X ≠
      TauCeti.OreExtension.X * TauCeti.OreExtension.C gf4NoncommCoeff := by
  intro hcomm
  have h1 := congrArg (skewPolyEquivSkewPolynomialRing (GaloisField 2 2) gf4FrobeniusEquiv) hcomm
  rw [map_mul, map_mul, skewPolyEquivSkewPolynomialRing_C, skewPolyEquivSkewPolynomialRing_X]
    at h1
  exact exists_noncomm_skewPolynomialRing.choose_spec h1.symm

/-- Nonzero witness `C α * geomOne` in
`TwistedHadamardAlgebra (GaloisField 2 2) gf4FrobeniusEquiv`. -/
noncomputable def gf4Witness :
    TwistedHadamardAlgebra (GaloisField 2 2) gf4FrobeniusEquiv :=
  ⟨Ring.SkewFormalPowerSeries.C gf4NoncommCoeff * Ring.SkewFormalPowerSeries.geomOne,
    isRegularSeries_C_mul_geomOne gf4NoncommCoeff⟩

theorem gf4Witness_val :
    gf4Witness.val =
      Ring.SkewFormalPowerSeries.C gf4NoncommCoeff * Ring.SkewFormalPowerSeries.geomOne := by
  rfl

theorem gf4Witness_ne_zero : gf4Witness ≠ 0 := by
  intro h0
  have hc := congrArg (fun x : TwistedHadamardAlgebra (GaloisField 2 2) gf4FrobeniusEquiv ↦
    x.val.coeff 0) h0
  simp only [gf4Witness_val, twistedHadamardAlgebra_zero_val, coeff_C_mul',
    Ring.SkewFormalPowerSeries.coeff_geomOne, mul_one,
    Ring.SkewFormalPowerSeries.coeff_zero] at hc
  exact gf4NoncommCoeff_ne_zero hc

theorem gf4Witness_mul_one_sub_X :
    gf4Witness.val * (1 - Ring.SkewFormalPowerSeries.X) =
      Ring.SkewFormalPowerSeries.C gf4NoncommCoeff := by
  rw [gf4Witness_val, mul_assoc, Ring.SkewFormalPowerSeries.geomOne_mul_one_sub_X, mul_one]

theorem isRegularSeries_gf4Witness : IsRegularSeries gf4Witness.val :=
  gf4Witness.isRegular

theorem gf4Witness_mul_one : gf4Witness * 1 = gf4Witness :=
  mul_one gf4Witness

theorem one_notMem_regularNonUnitalSubring_gf4 :
    (1 : SkewSeries (GaloisField 2 2)
        (gf4FrobeniusEquiv : GaloisField 2 2 →+* GaloisField 2 2)) ∉
      regularNonUnitalSubring (GaloisField 2 2) gf4FrobeniusEquiv := by
  rw [mem_regularNonUnitalSubring]
  exact one_notMem_regularSeries

end GF4Witnesses

end Papers.arxiv_2202_11131
