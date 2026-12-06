module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, and Sagnik Mukherjee,
   "Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$", arXiv:2203.16709 (v1),
   https://arxiv.org/abs/2203.16709. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.NormOneSplitting
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Inert
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Valuation Homomorphism and Prime-Power Factorization on the Norm-One Ellipse

This module formalizes the unit characterization, split-prime valuation homomorphism, direct
product decomposition $G_D(\mathbb{Q}) \simeq \mathcal{O}_{\mathbb{Q}(\sqrt{-D})}^\times \times
\mathbb{Z}^{(\mathcal{P}_D)}$, prime-power factorization, and denominator recovery for the
generalized Pell equation $x^2 + D y^2 = z^2$ (`arXiv:2203.16709v1`, Section 1.3).

## Main declarations

* `Papers.arxiv_2203_16709.units_eq_one_or_neg_one_of_one_lt`,
  `Papers.arxiv_2203_16709.units_eq_of_one`, `Papers.arxiv_2203_16709.unitToUnitary`:
  unit group identification for $\mathcal{O}_{\mathbb{Q}(\sqrt{-D})}$.
* `Papers.arxiv_2203_16709.splitValHom`, `Papers.arxiv_2203_16709.unitaryMulEquiv`:
  split-prime valuation homomorphism and direct product isomorphism
  $G_D(\mathbb{Q}) \simeq \mathcal{O}_K^\times \times \mathbb{Z}^{(\mathcal{P}_D)}$.
* `Papers.arxiv_2203_16709.eq_sign_mul_prod_splitPrimeGen_of_reduced`,
  `Papers.arxiv_2203_16709.eq_unit_mul_prod_splitPrimeGen_of_one`,
  `Papers.arxiv_2203_16709.reducedDenom_mul_prod_splitPrimeGen`: prime-power factorization and
  denominator recovery.

## Source correspondence

* Section 1.2–1.3 (`arXiv:2203.16709v1`, lines 466–521): `unitaryMulEquiv`,
  `eq_sign_mul_prod_splitPrimeGen_of_reduced`, `eq_unit_mul_prod_splitPrimeGen_of_one`,
  `reducedDenom_mul_prod_splitPrimeGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16709

open Polynomial NumberField QuadraticAlgebra UniqueFactorizationMonoid
open scoped NumberField QuadraticAlgebra nonZeroDivisors

/-- For `D ≠ 0`, `-(D : ℚ)` is negative and hence not a rational square. -/
local instance instFactNotIsSquareNegNatCastRat (D : ℕ) [NeZero D] :
    Fact (¬ IsSquare (-(D : ℚ))) :=
  ⟨not_isSquare_of_neg (by simp [NeZero.pos D])⟩

/-- `-1 : ℚ` is not a rational square. -/
local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by norm_num⟩

/-- Embeds `(𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ` into
`unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitToUnitary (D : ℕ) [NeZero D] :
    (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ →*
      unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) where
  toFun u := ⟨((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0), by
    rw [← norm_eq_one_iff_mem_unitary]
    have hnorm := (Algebra.norm_quadraticAlgebra_apply
      ((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).symm
    have hZ : IsUnit (Algebra.norm ℤ (u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))) :=
      u.isUnit.map (Algebra.norm ℤ)
    have hpos : 0 < Algebra.norm ℚ
        (((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
      norm_pos_of_radicand_neg (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
        (by simp [NeZero.pos D]) (by
          rw [ne_eq, RingOfIntegers.coe_eq_algebraMap, map_eq_zero_iff _
            (FaithfulSMul.algebraMap_injective _ _)]
          exact Units.ne_zero u)
    have hpm := Int.isUnit_iff.mp hZ
    have hQ : Algebra.norm ℚ
        (((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) =
        (Algebra.norm ℤ (u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : ℚ) :=
      (Algebra.coe_norm_int _).symm
    rcases hpm with h1 | hm1
    · rw [hnorm, hQ, h1]; norm_num
    · rw [hQ, hm1] at hpos; norm_num at hpos⟩
  map_one' := Subtype.ext (by
    change ((1 : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 1; simp)
  map_mul' u v := Subtype.ext (by
    simp only [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul]; rfl)

@[simp] theorem coe_unitToUnitary (D : ℕ) [NeZero D]
    (u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) :
    ((unitToUnitary D u : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
      ((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := rfl

theorem unitToUnitary_injective (D : ℕ) [NeZero D] :
    Function.Injective (unitToUnitary D) := fun u v huv ↦ by
  apply Units.ext; apply RingOfIntegers.coe_injective
  have hc := congrArg (fun x : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ↦
    (x : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) huv
  simpa only [coe_unitToUnitary, RingOfIntegers.coe_eq_algebraMap] using hc

/-- Every element of `unitary` of denominator `1` lies in the image of `unitToUnitary D`. -/
theorem exists_unitToUnitary_of_reducedDenom_eq_one (D : ℕ) [NeZero D]
    {z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hz : reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 1) :
    ∃ u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ, unitToUnitary D u = z := by
  set a := reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  set b := reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  have hsq := reducedRe_sq_add_mul_reducedIm_sq z
  rw [hz, Nat.cast_one, one_pow] at hsq
  have hmul := intOfCoords_mul_self_conj D a b; rw [hsq, Int.cast_one] at hmul
  refine ⟨(IsUnit.of_mul_eq_one _ hmul).unit, Subtype.ext ?_⟩
  rw [coe_unitToUnitary, IsUnit.unit_spec, coe_intOfCoords,
    eq_mk_reduced (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0), hz]
  ext <;> simp [a, b]


theorem isSplitOddPrime_one_iff {p : ℕ} :
    IsSplitOddPrime 1 p ↔ p.Prime ∧ p % 4 = 1 := by
  rw [isSplitOddPrime_iff]
  constructor
  · rintro ⟨hp, hp2, hjac⟩
    have hodd : Odd p := hp.odd_of_ne_two hp2
    rw [show (-(1 : ℕ) : ℤ) = -1 from rfl, jacobiSym.at_neg_one hodd] at hjac
    have h4 := ZMod.χ₄_nat_eq_if_mod_four p
    have h20 : p % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
    simp only [hjac, h20, ↓reduceIte] at h4
    refine ⟨hp, ?_⟩
    by_cases h1 : p % 4 = 1
    · exact h1
    · simp [h1] at h4
  · rintro ⟨hp, hp4⟩
    have hp2 : p ≠ 2 := by omega
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have h20 : p % 2 ≠ 0 := by omega
    refine ⟨hp, hp2, ?_⟩
    rw [show (-(1 : ℕ) : ℤ) = -1 from rfl, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    simp [h20, hp4]

/-- Canonical prime-denominator solution predicate (`a ≤ b` enforced when `D = 1`). -/
@[expose, nolint defsWithUnderscore] def IsCanonPrimeSolution (D a b p : ℕ) : Prop :=
  IsNormalizedPellSolution D a b p ∧ (D = 1 → a ≤ b)

@[simp, grind =] theorem isCanonPrimeSolution_iff {D a b p : ℕ} :
    IsCanonPrimeSolution D a b p ↔ IsNormalizedPellSolution D a b p ∧ (D = 1 → a ≤ b) := Iff.rfl

/-- No prime `p` failing `IsSplitOddPrime D p` admits a normalized Pell solution `(a, b, p)`. -/
theorem not_isNormalizedPellSolution_of_not_isSplitOddPrime {D p : ℕ}
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2) (hp : p.Prime)
    (hns : ¬ IsSplitOddPrime D p) (a b : ℕ) :
    ¬ IsNormalizedPellSolution D a b p := by
  intro hsol
  by_cases hp2 : p = 2
  · subst hp2
    have hD1 : 1 ≤ D := by omega
    have ha : a = 1 := by nlinarith [hsol.1, hsol.2.1, hsol.2.2.2.1, hD1]
    have hb : b = 1 := by nlinarith [hsol.1, hsol.2.1, hsol.2.2.2.1, hD1]
    have heq := hsol.2.2.2.1; rw [ha, hb] at heq; omega
  · have : Fact p.Prime := ⟨hp⟩
    have hleg_ne : legendreSym p (-(D : ℤ)) ≠ 1 := fun h1 ↦
      hns ⟨hp, hp2, by rw [← jacobiSym.legendreSym.to_jacobiSym]; exact h1⟩
    by_cases hpD : (p : ℤ) ∣ -(D : ℤ)
    · have hpD_nat : p ∣ D := Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp hpD)
      have hpa2 : p ∣ a ^ 2 := by
        have hsub : p ^ 2 - D * b ^ 2 = a ^ 2 :=
          Nat.sub_eq_of_eq_add (by linarith [hsol.2.2.2.1] : p ^ 2 = a ^ 2 + D * b ^ 2)
        rw [← hsub]
        exact Nat.dvd_sub (dvd_pow_self p two_ne_zero) (dvd_mul_of_dvd_left hpD_nat _)
      have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
      have hpb : p ∣ b := by
        have hpDb2 : p ^ 2 ∣ D * b ^ 2 := by
          have hadd : p ^ 2 = D * b ^ 2 + a ^ 2 := by linarith [hsol.2.2.2.1]
          rw [← Nat.sub_eq_of_eq_add hadd]
          exact Nat.dvd_sub (dvd_refl _) (pow_dvd_pow_of_dvd hpa 2)
        by_contra hpnb
        exact hp.not_isUnit (hsf p (by
          simpa [sq] using ((hp.coprime_iff_not_dvd.mpr hpnb).pow 2 2).dvd_of_dvd_mul_right hpDb2))
      exact hp.not_dvd_one (hsol.coprime ▸ Nat.dvd_gcd hpa hpb)
    · have h0 : ((-(D : ℤ) : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hm1 : legendreSym p (-(D : ℤ)) = -1 :=
        (legendreSym.eq_neg_one_iff_not_one p h0).mpr hleg_ne
      have hzmod : (a : ZMod p) ^ 2 - ((-(D : ℤ) : ℤ) : ZMod p) * (b : ZMod p) ^ 2 = 0 := by
        have hZ : ((a : ℤ) ^ 2 - (-(D : ℤ)) * (b : ℤ) ^ 2 : ℤ) = (p : ℤ) ^ 2 := by
          have hN := congrArg (Nat.cast : ℕ → ℤ) hsol.2.2.2.1
          push_cast at hN; linarith
        have hc := congrArg (Int.cast : ℤ → ZMod p) hZ
        push_cast at hc; simpa using hc
      obtain ⟨ha0, hb0⟩ := legendreSym.eq_zero_mod_of_eq_neg_one hm1 hzmod
      exact hp.not_dvd_one (hsol.coprime ▸
        Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha0) ((ZMod.natCast_eq_zero_iff b p).mp hb0))


/-- For `1 < D`, `Squarefree D`, `D % 4 = 1 ∨ D % 4 = 2`, and elementary-2 class group, every
split odd prime `p` has a unique normalized Pell solution `(a, b, p)`. -/
theorem existsUnique_normalizedPellSolution_prime {D p : ℕ} [NeZero D] (hD : 1 < D)
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hp : IsSplitOddPrime D p) :
    ∃! ab : ℕ × ℕ, IsNormalizedPellSolution D ab.1 ab.2 p := by
  simpa [IsCanonPrimeSolution, Nat.ne_of_gt hD] using
    existsUnique_canonPrimeSolution hsf hmod hCl hp

/-- Every prime `p ≡ 1 (mod 4)` admits a unique normalized Pythagorean triple `(a, b, p)`. -/
theorem existsUnique_normalizedPythagTriple_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃! ab : ℕ × ℕ, IsNormalizedPythagTriple ab.1 ab.2 p := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = 2 := finrank_eq_two _ _
  have hsfZ : Squarefree (-(1 : ℤ)) := by simp
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = 4 * (-(1 : ℤ)) :=
    NumberField.discr_eq_four_mul_of_mod_four_ne_one (minpoly_sqrtNegNat 1) (adjoin_sqrtNegNat 1)
      hsfZ (by decide)
  have hpid : IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hK
      (by rw [hdisc]; decide)
  have hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)), x ^ 2 = 1 := fun x ↦ by
    have hcard : Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))) = 1 :=
      card_classGroup_eq_one_iff.mpr hpid
    exact classGroup_sq_eq_one_of_classNumber_le_two
      (by rw [NumberField.classNumber, hcard]; norm_num) x
  simpa [isCanonPrimeSolution_iff, isNormalizedPythagTriple_iff] using
    existsUnique_canonPrimeSolution (D := 1) squarefree_one (Or.inl rfl) hCl
      (isSplitOddPrime_one_iff.mpr ⟨hp, hp4⟩)


section GroupDecomposition

variable {D : ℕ} [NeZero D] (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
  (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)

include hsf hmod hCl in
theorem isPrime_fixed_or_splitPrimeIdeal
    {𝔮 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} (h𝔮p : 𝔮.IsPrime) (h𝔮ne : 𝔮 ≠ ⊥) :
    Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔮 = 𝔮 ∨
      ∃ p : {p : ℕ // IsSplitOddPrime D p},
        𝔮 = splitPrimeIdeal hsf hmod hCl p ∨
          𝔮 = Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
            (splitPrimeIdeal hsf hmod hCl p) := by
  classical
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  by_cases hfix : Ideal.map σ 𝔮 = 𝔮
  · exact Or.inl hfix
  · right
    have : NeZero 𝔮 := ⟨h𝔮ne⟩
    let p := Ideal.absNorm (𝔮.under ℤ)
    have hp : p.Prime := Nat.absNorm_under_prime 𝔮
    have hlo : 𝔮.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm 𝔮
    have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 2 := finrank_eq_two _ _
    have hnram : p ∉ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (-(D : ℚ)) 0) := fun hram ↦
      hfix (map_eq_self_of_mem_ramifiedPrimes hK hram 𝔮 σ)
    have hsfZ : Squarefree (-(D : ℤ)) :=
      (@Int.squarefree_natAbs (-(D : ℤ))).mp (by simpa using hsf)
    have hdisc : NumberField.discr (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 4 * (-(D : ℤ)) :=
      NumberField.discr_eq_four_mul_of_mod_four_ne_one (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
        hsfZ (by omega)
    have hndisc : ¬ (p : ℤ) ∣ 4 * (-(D : ℤ)) := fun hd ↦
      hnram ((mem_ramifiedPrimes_iff_dvd_discr hp).mpr (hdisc ▸ hd))
    have hp2 : p ≠ 2 := fun h ↦ hndisc (by rw [h]; exact ⟨2 * (-(D : ℤ)), by ring⟩)
    have hcopD : ¬ (p : ℤ) ∣ -(D : ℤ) := fun hd ↦ hndisc (dvd_mul_of_dvd_right hd 4)
    have : Fact p.Prime := ⟨hp⟩
    have hleg : legendreSym p (-(D : ℤ)) = 1 := by
      by_contra hnl
      have hcard1 : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))).ncard = 1 := by
        rcases ncard_primesOver_eq_one_or_eq_two hK p with h1 | h2
        · exact h1
        · exfalso; rw [← hK] at h2
          exact hnl ((ncard_primesOver_quadratic_iff (minpoly_sqrtNegNat D)
            (adjoin_sqrtNegNat D) hp2 hcopD).mp h2)
      have hsub : {𝔮, Ideal.map σ 𝔮} ⊆ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) := by
        intro Q hQ
        rcases hQ with rfl | rfl
        · exact ⟨h𝔮p, hlo⟩
        · exact ⟨inferInstance, Ideal.LiesOver.of_eq_map_equiv _ σ.toIntAlgEquiv rfl⟩
      have hle2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (Ne.symm hfix), hcard1] at hle2; omega
    let q : {p : ℕ // IsSplitOddPrime D p} :=
      ⟨p, hp, hp2, by rw [← jacobiSym.legendreSym.to_jacobiSym]; exact hleg⟩
    refine ⟨q, ?_⟩
    have hdvd_p : 𝔮 ∣ Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact_mod_cast Int.absNorm_under_mem 𝔮
    rw [← splitPrimeIdeal_mul_map_conj hsf hmod hCl q] at hdvd_p
    have h𝔮_prime := Ideal.prime_of_isPrime h𝔮ne h𝔮p
    have h1_prime := Ideal.prime_of_isPrime (splitPrimeIdeal_ne_bot hsf hmod hCl q)
      (splitPrimeIdeal_isPrime hsf hmod hCl q)
    have h2_prime := Ideal.map_prime_of_equiv σ h1_prime (splitPrimeIdeal_ne_bot hsf hmod hCl q)
    rcases h𝔮_prime.dvd_mul.mp hdvd_p with hd1 | hd2
    · exact Or.inl (associated_iff_eq.mp (h𝔮_prime.associated_of_dvd h1_prime hd1))
    · exact Or.inr (associated_iff_eq.mp (h𝔮_prime.associated_of_dvd h2_prime hd2))

/-- The principal ideal generated by `reducedRe z + reducedIm z * √(-D)` in `𝓞 K`. -/
@[nolint defsWithUnderscore]
noncomputable def numIdeal (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
  let α : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
    intOfCoords D (reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
  Ideal.span {α}

/-- The principal ideal generated by `reducedDenom z` in `𝓞 K`. -/
@[nolint defsWithUnderscore]
noncomputable def denIdeal (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
  Ideal.span {(reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :
    𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))}

private theorem numIdeal_ne_bot (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    numIdeal z ≠ ⊥ := by
  intro hbot
  have hn := congrArg Ideal.absNorm hbot
  rw [numIdeal, absNorm_span_intOfCoords, Ideal.absNorm_bot,
    reducedRe_sq_add_mul_reducedIm_sq z] at hn
  have hsq : ((reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℤ) ^ 2).natAbs =
      reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ^ 2 := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
  rw [hsq] at hn
  exact pow_ne_zero 2 (reducedDenom_ne_zero (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    hn.symm.symm

private theorem denIdeal_ne_bot (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    denIdeal z ≠ ⊥ := by
  rw [denIdeal, ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  exact reducedDenom_ne_zero _

private theorem numIdeal_mul_map_conj (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    numIdeal z * Ideal.map
      (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) (numIdeal z) =
      denIdeal z ^ 2 := by
  rw [numIdeal, denIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, intOfCoords_mul_self_conj,
    reducedRe_sq_add_mul_reducedIm_sq z, Ideal.span_singleton_pow]
  congr 1; norm_cast

private theorem factorization_map_conj {I 𝔮 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))}
    (hI : I ≠ ⊥) (h𝔮p : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥) :
    factorization
      (Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) I)
      (Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔮) =
      factorization I 𝔮 := by
  classical
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  have h𝔮m : 𝔮.IsMaximal := h𝔮p.isMaximal h𝔮0
  obtain ⟨Q, hcop, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI 𝔮
  set n := Multiset.count 𝔮 (normalizedFactors I)
  have hQ0 : Q ≠ ⊥ := fun h ↦ hI (by rw [hIQ, h, Ideal.mul_bot])
  have hσ𝔮0 : Ideal.map σ 𝔮 ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]; exact h𝔮0
  have hσQ0 : Ideal.map σ Q ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]; exact hQ0
  have hσ𝔮p : Prime (Ideal.map σ 𝔮) :=
    Ideal.map_prime_of_equiv σ (Ideal.prime_of_isPrime h𝔮0 h𝔮p) h𝔮0
  have hmap_eq : Ideal.map σ I = (Ideal.map σ 𝔮) ^ n * Ideal.map σ Q := by
    rw [hIQ, Ideal.map_mul, Ideal.map_pow]
  have hnot_dvd : ¬ Ideal.map σ 𝔮 ∣ Ideal.map σ Q := by
    intro hdvd
    have hsup : Ideal.map σ 𝔮 ⊔ Ideal.map σ Q = ⊤ := by
      rw [← Ideal.map_sup, hcop, Ideal.map_top]
    have hle : Ideal.map σ Q ≤ Ideal.map σ 𝔮 := Ideal.dvd_iff_le.mp hdvd
    rw [sup_of_le_left hle] at hsup
    exact (Ideal.isPrime_of_prime hσ𝔮p).ne_top hsup
  rw [hmap_eq, factorization_mul (pow_ne_zero n hσ𝔮0) hσQ0,
    factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h1 : factorization (Ideal.map σ 𝔮) (Ideal.map σ 𝔮) = 1 := by
    rw [factorization_eq_count, normalizedFactors_irreducible hσ𝔮p.irreducible,
      normalize_apply, normUnit_eq_one, Units.val_one, mul_one, Multiset.count_singleton]
    simp
  have h2 : factorization (Ideal.map σ Q) (Ideal.map σ 𝔮) = 0 := by
    rw [factorization_eq_count, Multiset.count_eq_zero]
    intro hmem
    exact hnot_dvd (dvd_of_mem_normalizedFactors hmem)
  rw [h1, h2, mul_one, add_zero, factorization_eq_count]

/-- The split-prime valuation homomorphism `G_D(ℚ) →* Multiplicative (𝒫_D →₀ ℤ)`. -/
@[nolint defsWithUnderscore]
noncomputable def splitValHom :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) →*
      Multiplicative ({p : ℕ // IsSplitOddPrime D p} →₀ ℤ) where
  toFun z := Multiplicative.ofAdd <| by
    classical
    exact ((factorization (numIdeal z)).comapDomain
        (splitPrimeIdeal hsf hmod hCl) (splitPrimeIdeal_injective hsf hmod hCl).injOn).mapRange
        Int.ofNat rfl -
      ((factorization (denIdeal z)).comapDomain
        (splitPrimeIdeal hsf hmod hCl) (splitPrimeIdeal_injective hsf hmod hCl).injOn).mapRange
        Int.ofNat rfl
  map_one' := by
    classical
    have hnum : numIdeal (1 : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) = ⊤ := by
      rw [numIdeal]; simp
    have hden : denIdeal (1 : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) = ⊤ := by
      rw [denIdeal]; simp
    rw [hnum, hden, ← Ideal.one_eq_top, factorization_one]
    simp
  map_mul' z₁ z₂ := by
    classical
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    ext p
    set c₁ := reducedDenom (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    set c₂ := reducedDenom (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    set c₁₂ := reducedDenom ((z₁ * z₂ : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    set α₁ := intOfCoords D (reducedRe (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (reducedIm (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    set α₂ := intOfCoords D (reducedRe (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (reducedIm (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    set α₁₂ := intOfCoords D
      (reducedRe ((z₁ * z₂ : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (reducedIm ((z₁ * z₂ : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    have hK_eq : (c₁₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
        (α₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
        (α₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
        (c₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) * (c₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
        (α₁₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
      have hz_mul : ∀ w : QuadraticAlgebra ℚ (-(D : ℚ)) 0,
          (⟨(reducedRe w : ℚ), (reducedIm w : ℚ)⟩ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
            (reducedDenom w : QuadraticAlgebra ℚ (-(D : ℚ)) 0) * w := by
        intro w
        have hd0 : (reducedDenom w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (reducedDenom_ne_zero w)
        conv_rhs =>
          arg 2
          rw [eq_mk_reduced w]
        ext <;> simp only [re_mul, im_mul, re_natCast, im_natCast, zero_mul, mul_zero, add_zero]
        · exact (mul_div_cancel₀ _ hd0).symm
        · exact (mul_div_cancel₀ _ hd0).symm
      have hz1 : (α₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
          (c₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) * (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
        rw [coe_intOfCoords]; exact hz_mul _
      have hz2 : (α₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
          (c₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) * (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
        rw [coe_intOfCoords]; exact hz_mul _
      have hz12 : (α₁₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
          (c₁₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
            ((z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) * (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) := by
        rw [coe_intOfCoords]; exact hz_mul _
      rw [hz1, hz2, hz12]; ring
    have hO_eq : (c₁₂ : 𝓞 _) * α₁ * α₂ = (c₁ : 𝓞 _) * (c₂ : 𝓞 _) * α₁₂ :=
      RingOfIntegers.coe_injective (by simpa using hK_eq)
    have hI_eq : denIdeal (z₁ * z₂) * numIdeal z₁ * numIdeal z₂ =
        denIdeal z₁ * denIdeal z₂ * numIdeal (z₁ * z₂) := by
      simp only [denIdeal, numIdeal, Ideal.span_singleton_mul_span_singleton]
      exact congrArg (fun x ↦ Ideal.span ({x} : Set _)) hO_eq
    have hf := congrArg (fun I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ↦
      factorization I (splitPrimeIdeal hsf hmod hCl p)) hI_eq
    rw [factorization_mul
        (mul_ne_zero (denIdeal_ne_bot _) (numIdeal_ne_bot _)) (numIdeal_ne_bot _),
      factorization_mul (denIdeal_ne_bot _) (numIdeal_ne_bot _),
      factorization_mul
        (mul_ne_zero (denIdeal_ne_bot _) (denIdeal_ne_bot _)) (numIdeal_ne_bot _),
      factorization_mul (denIdeal_ne_bot _) (denIdeal_ne_bot _)] at hf
    simp only [Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply,
      Finsupp.add_apply, Int.ofNat_eq_natCast] at hf ⊢
    omega

@[simp]
theorem splitValHom_apply
    [DecidableEq (Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)))]
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    (p : {p : ℕ // IsSplitOddPrime D p}) :
    (Multiplicative.toAdd (splitValHom hsf hmod hCl z)) p =
      (factorization (numIdeal z) (splitPrimeIdeal hsf hmod hCl p) : ℤ) -
      (factorization (denIdeal z) (splitPrimeIdeal hsf hmod hCl p) : ℤ) := by
  dsimp only [splitValHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd]
  simp only [Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply,
    Int.ofNat_eq_natCast, factorization_eq_count]
  convert rfl

@[simp]
theorem splitValHom_splitPrimeGen (p : {p : ℕ // IsSplitOddPrime D p}) :
    splitValHom hsf hmod hCl (splitPrimeGen hsf hmod hCl p) =
      Multiplicative.ofAdd (Finsupp.single p 1) := by
  classical
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  ext q
  rw [splitValHom_apply, Finsupp.single_apply]
  have hnum : numIdeal (splitPrimeGen hsf hmod hCl p) = (splitPrimeIdeal hsf hmod hCl p) ^ 2 := by
    rw [numIdeal, reducedRe_splitPrimeGen, reducedIm_splitPrimeGen]
    exact span_canonPrimeSol_eq_sq hsf hmod hCl p
  have hden : denIdeal (splitPrimeGen hsf hmod hCl p) =
      splitPrimeIdeal hsf hmod hCl p *
        Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
          (splitPrimeIdeal hsf hmod hCl p) := by
    rw [denIdeal, reducedDenom_splitPrimeGen, splitPrimeIdeal_mul_map_conj]
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  have h𝔭p := Ideal.prime_of_isPrime (splitPrimeIdeal_ne_bot hsf hmod hCl p)
    (splitPrimeIdeal_isPrime hsf hmod hCl p)
  have hσ𝔭p := Ideal.map_prime_of_equiv σ h𝔭p (splitPrimeIdeal_ne_bot hsf hmod hCl p)
  have hσ𝔭0 : Ideal.map σ (splitPrimeIdeal hsf hmod hCl p) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]
    exact splitPrimeIdeal_ne_bot hsf hmod hCl p
  rw [hnum, hden, factorization_pow,
    factorization_mul (splitPrimeIdeal_ne_bot hsf hmod hCl p) hσ𝔭0]
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  have h1 : factorization (splitPrimeIdeal hsf hmod hCl p) (splitPrimeIdeal hsf hmod hCl q) =
      if splitPrimeIdeal hsf hmod hCl p = splitPrimeIdeal hsf hmod hCl q then 1 else 0 := by
    rw [factorization_eq_count, normalizedFactors_irreducible h𝔭p.irreducible,
      normalize_apply, normUnit_eq_one, Units.val_one, mul_one, Multiset.count_singleton]
    simp only [eq_comm]
  have h2 : factorization (Ideal.map σ (splitPrimeIdeal hsf hmod hCl p))
      (splitPrimeIdeal hsf hmod hCl q) = 0 := by
    rw [factorization_eq_count, normalizedFactors_irreducible hσ𝔭p.irreducible,
      normalize_apply, normUnit_eq_one, Units.val_one, mul_one, Multiset.count_singleton]
    have hne : splitPrimeIdeal hsf hmod hCl q ≠ Ideal.map σ (splitPrimeIdeal hsf hmod hCl p) := by
      dsimp only [σ]
      exact splitPrimeIdeal_ne_map_conj_any hsf hmod hCl q p
    simp [hne]
  rw [h1, h2]
  by_cases hqp : p = q
  · subst hqp; simp
  · simp [hqp, (splitPrimeIdeal_injective hsf hmod hCl).ne hqp]

@[simp]
theorem splitValHom_unitToUnitary (u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) :
    splitValHom hsf hmod hCl (unitToUnitary D u) = 1 := by
  classical
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  ext p
  rw [splitValHom_apply, Finsupp.coe_zero, Pi.zero_apply]
  have hden1 : reducedDenom ((unitToUnitary D u : unitary _) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 1 := by
    obtain ⟨x, y, hxy⟩ := exists_intOfCoords D hsf hmod (u : 𝓞 _)
    have hcoe : ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ⟨x, y⟩ := by
      rw [coe_unitToUnitary, hxy, coe_intOfCoords]
    exact (reduced_unique Nat.one_pos (by simp) (by simpa using hcoe)).1
  have hnum : numIdeal (unitToUnitary D u) = ⊤ := by
    have h1 : numIdeal (unitToUnitary D u) = Ideal.span {(u : 𝓞 _)} := by
      have hc : ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
          ⟨(reducedRe ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℚ),
           (reducedIm ((unitToUnitary D u : unitary _) :
             QuadraticAlgebra ℚ (-(D : ℚ)) 0) : ℚ)⟩ := by
        conv_lhs =>
          rw [eq_mk_reduced ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0),
            hden1]
        simp
      have hu : (u : 𝓞 _) = intOfCoords D
          (reducedRe ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0))
          (reducedIm ((unitToUnitary D u : unitary _) : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
        RingOfIntegers.coe_injective (by
          rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
            coe_intOfCoords, ← coe_unitToUnitary]
          exact hc)
      rw [numIdeal, ← hu]
    rw [h1, Ideal.span_singleton_eq_top.mpr u.isUnit]
  have hden : denIdeal (unitToUnitary D u) = ⊤ := by rw [denIdeal, hden1]; simp
  rw [hnum, hden, ← Ideal.one_eq_top, factorization_one]
  simp

include hsf hmod in
private theorem factorization_fixed_ideal_eq_zero
    [DecidableEq (Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)))]
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    {𝔮 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} (h𝔮p : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    (hfix : Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
      𝔮 = 𝔮) :
    factorization (numIdeal z) 𝔮 = 0 ∧ factorization (denIdeal z) 𝔮 = 0 := by
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  have hm_eq : factorization (numIdeal z) 𝔮 = factorization (denIdeal z) 𝔮 := by
    have hprod := congrArg (fun I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ↦
      factorization I 𝔮) (numIdeal_mul_map_conj z)
    have hσnum0 : Ideal.map σ (numIdeal z) ≠ ⊥ := by
      rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]; exact numIdeal_ne_bot z
    rw [factorization_mul (numIdeal_ne_bot z) hσnum0,
      factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hprod
    have hconj : factorization (Ideal.map σ (numIdeal z)) 𝔮 = factorization (numIdeal z) 𝔮 := by
      conv_lhs => rw [← hfix]
      convert factorization_map_conj (numIdeal_ne_bot z) h𝔮p h𝔮0
    rw [hconj] at hprod; omega
  suffices hden0 : factorization (denIdeal z) 𝔮 = 0 by
    exact ⟨hm_eq.trans hden0, hden0⟩
  by_contra hne
  have hpos : 0 < factorization (denIdeal z) 𝔮 := Nat.pos_of_ne_zero hne
  have h𝔮_dvd_den : 𝔮 ∣ denIdeal z := by
    rw [factorization_eq_count] at hpos
    exact dvd_of_mem_normalizedFactors (Multiset.count_pos.mp hpos)
  have : NeZero 𝔮 := ⟨h𝔮0⟩
  let p := Ideal.absNorm (𝔮.under ℤ)
  have hp : p.Prime := Nat.absNorm_under_prime 𝔮
  have hlo : 𝔮.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm 𝔮
  have hp_dvd_c : p ∣ reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
    rw [denIdeal, Ideal.dvd_span_singleton] at h𝔮_dvd_den
    exact Int.natCast_dvd_natCast.mp (Int.cast_mem_ideal_iff.mp (by simpa using h𝔮_dvd_den))
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) = 2 := finrank_eq_two _ _
  have hspan_p_dvd_num : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ∣ numIdeal z := by
    by_cases hram : p ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
    · have hsq_p : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} = 𝔮 ^ 2 := by
        simpa [Ideal.map_span] using map_span_eq_sq_of_mem_ramifiedPrimes hK hram 𝔮
      have h2_dvd : 2 ≤ factorization (denIdeal z) 𝔮 := by
        obtain ⟨k, hk⟩ := hp_dvd_c
        have hden_fac : denIdeal z =
            Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} *
              Ideal.span {(k : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
          rw [denIdeal, Ideal.span_singleton_mul_span_singleton, hk]
          congr 1; norm_cast
        have hk0 : Ideal.span {(k : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
          intro hk0'; rw [hk0', mul_zero] at hk; exact reducedDenom_ne_zero _ hk
        have hp0 : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact hp.ne_zero
        rw [hden_fac, factorization_mul hp0 hk0, Finsupp.add_apply,
          hsq_p, factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have h1 : factorization 𝔮 𝔮 = 1 := by
          rw [factorization_eq_count,
            normalizedFactors_irreducible (Ideal.prime_of_isPrime h𝔮0 h𝔮p).irreducible,
            normalize_apply, normUnit_eq_one, Units.val_one, mul_one, Multiset.count_singleton]
          simp
        rw [h1]; omega
      rw [hsq_p]
      have h2_num : 2 ≤ Multiset.count 𝔮 (normalizedFactors (numIdeal z)) := by
        rw [← factorization_eq_count, hm_eq]; exact h2_dvd
      have hrep : Multiset.replicate 2 𝔮 ≤ normalizedFactors (numIdeal z) := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a = 𝔮
        · subst ha; simpa using h2_num
        · simp [ha]
      have hdvd_rep : (Multiset.replicate 2 𝔮).prod ∣ (normalizedFactors (numIdeal z)).prod :=
        Multiset.prod_dvd_prod_of_le hrep
      rwa [Multiset.prod_replicate, Ideal.prod_normalizedFactors_eq_self (numIdeal_ne_bot z)]
        at hdvd_rep
    · have hinert : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} = 𝔮 := by
        simpa [Ideal.map_span] using
          map_span_eq_of_notMem_ramifiedPrimes hK hp hram
            (quadraticConj_ne_one (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D))
            (coe_ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)) 𝔮 hfix
      rw [hinert]
      have h1_num : 1 ≤ Multiset.count 𝔮 (normalizedFactors (numIdeal z)) := by
        rw [← factorization_eq_count, hm_eq]; exact hpos
      exact dvd_of_mem_normalizedFactors (Multiset.count_pos.mp h1_num)
  rw [numIdeal, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    natCast_dvd_intOfCoords_iff D hsf hmod] at hspan_p_dvd_num
  exact hp.not_dvd_one (gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ▸
    Nat.dvd_gcd (Int.natCast_dvd.mp hspan_p_dvd_num.1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hspan_p_dvd_num.2) hp_dvd_c))

include hsf hmod hCl in
/-- Every prime factor of `reducedDenom z` is a split odd prime. -/
theorem mem_primeFactors_reducedDenom_isSplitOddPrime
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    {p : ℕ} (hp : p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors) :
    IsSplitOddPrime D p := by
  classical
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
    Nat.dvd_of_mem_primeFactors hp
  have hpMax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := by
    have : Fact p.Prime := ⟨hp_prime⟩; infer_instance
  obtain ⟨𝔮, h𝔮p, h𝔮lo⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
      (Ideal.span {(p : ℤ)}) (by
        intro x hx
        rw [RingHom.mem_ker] at hx
        have hx0 : x = 0 := FaithfulSMul.algebraMap_injective ℤ
          (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) (hx.trans (map_zero _).symm)
        rw [hx0]; exact Submodule.zero_mem _)
  have h𝔮0 : 𝔮 ≠ ⊥ := by
    intro h0; have : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [← h𝔮lo, Ideal.under_def, h0, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 _))] at this
    simp [hp_prime.ne_zero] at this
  have hdvd_den : 𝔮 ∣ denIdeal z := by
    rw [denIdeal, Ideal.dvd_span_singleton]
    obtain ⟨k, hk⟩ := hp_dvd
    have hp_mem : (p : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ∈ 𝔮 := by
      have : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
      rw [← h𝔮lo, Ideal.under_def, Ideal.mem_comap] at this
      simpa using this
    rw [hk, Nat.cast_mul]; exact 𝔮.mul_mem_right _ hp_mem
  have hpos_den : 0 < factorization (denIdeal z) 𝔮 := by
    rw [factorization_eq_count, Multiset.count_pos]
    exact (Ideal.mem_normalizedFactors_iff (denIdeal_ne_bot z)).mpr
      ⟨h𝔮p.isPrime, Ideal.dvd_iff_le.mp hdvd_den⟩
  rcases isPrime_fixed_or_splitPrimeIdeal hsf hmod hCl h𝔮p.isPrime h𝔮0 with hfix | ⟨q, hq⟩
  · exact absurd (factorization_fixed_ideal_eq_zero hsf hmod z h𝔮p.isPrime h𝔮0 hfix).2
      hpos_den.ne'
  · have hq_eq : q.1 = p := by
      have hnorm : Ideal.absNorm (Ideal.under ℤ 𝔮) = p := by
        rw [h𝔮lo, Ideal.absNorm_span_singleton]; simp
      have hq_norm : Ideal.absNorm (Ideal.under ℤ 𝔮) = q.1 := by
        rcases hq with rfl | rfl
        · have hlo' := splitPrimeIdeal_liesOver hsf hmod hCl q
          rw [← hlo'.over, Ideal.absNorm_span_singleton]; simp
        · have := splitPrimeIdeal_liesOver hsf hmod hCl q
          have hlo' : (Ideal.map (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D)
              (adjoin_sqrtNegNat D)) (splitPrimeIdeal hsf hmod hCl q)).LiesOver
              (Ideal.span {(q.1 : ℤ)}) :=
            Ideal.LiesOver.of_eq_map_equiv (Ideal.span {(q.1 : ℤ)})
              (ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D)
                (adjoin_sqrtNegNat D)).toIntAlgEquiv rfl
          rw [← hlo'.over, Ideal.absNorm_span_singleton]; simp
      exact hq_norm.symm.trans hnorm
    exact hq_eq ▸ q.2

/-- Exact valuation-denominator identity:
`|(splitValHom z).toAdd p| = (reducedDenom z).factorization p`. -/
theorem splitValHom_natAbs_eq_factorization
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) (p : {p : ℕ // IsSplitOddPrime D p}) :
    ((Multiplicative.toAdd (splitValHom hsf hmod hCl z)) p).natAbs =
      (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization p.1 := by
  classical
  set σ := ringOfIntegersQuadraticConj (minpoly_sqrtNegNat D) (adjoin_sqrtNegNat D)
  set 𝔭 := splitPrimeIdeal hsf hmod hCl p
  have h𝔭0 := splitPrimeIdeal_ne_bot hsf hmod hCl p
  have h𝔭p := splitPrimeIdeal_isPrime hsf hmod hCl p
  have hσ𝔭0 : Ideal.map σ 𝔭 ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]; exact h𝔭0
  have hσ𝔭p : (Ideal.map σ 𝔭).IsPrime := inferInstance
  set n := (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization p.1
  have hden_fac_val : factorization (denIdeal z) 𝔭 = n := by
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) p.1
    have hpm : ¬ p.1 ∣ m := fun hpm ↦ by
      have h1 : p.1 ^ (n + 1) ∣ reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
        rw [pow_succ, hm]; exact mul_dvd_mul_left _ hpm
      have hle := (p.2.1.pow_dvd_iff_le_factorization (reducedDenom_ne_zero _)).mp h1
      omega
    have hm0 : m ≠ 0 := fun hm0 ↦ reducedDenom_ne_zero _ (by rw [hm, hm0, mul_zero])
    have hden_eq : denIdeal z =
        Ideal.span {(p.1 : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ^ n *
          Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} := by
      rw [denIdeal, hm, Nat.cast_mul, Nat.cast_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton]
    have hpn0 : Ideal.span {(p.1 : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ^ n ≠ ⊥ :=
      pow_ne_zero n (by
        rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact p.2.1.ne_zero)
    have hm_ne : Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact hm0
    rw [hden_eq, factorization_mul hpn0 hm_ne, factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have hmul_p : Ideal.span {(p.1 : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} =
        splitPrimeIdeal hsf hmod hCl p * Ideal.map σ (splitPrimeIdeal hsf hmod hCl p) :=
      (splitPrimeIdeal_mul_map_conj hsf hmod hCl p).symm
    rw [hmul_p, factorization_mul h𝔭0 hσ𝔭0]
    simp only [Finsupp.add_apply]
    have h1 : factorization (splitPrimeIdeal hsf hmod hCl p)
        (splitPrimeIdeal hsf hmod hCl p) = 1 := by
      rw [factorization_eq_count,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime h𝔭0 h𝔭p).irreducible,
        normalize_apply, normUnit_eq_one, Units.val_one, mul_one, Multiset.count_singleton]
      simp
    have h2 : factorization (Ideal.map σ (splitPrimeIdeal hsf hmod hCl p))
        (splitPrimeIdeal hsf hmod hCl p) = 0 := by
      rw [factorization_eq_count, Multiset.count_eq_zero]
      intro hmem
      have h_eq := associated_iff_eq.mp ((prime_of_normalized_factor
        (splitPrimeIdeal hsf hmod hCl p) hmem).associated_of_dvd
        (Ideal.prime_of_isPrime hσ𝔭0 hσ𝔭p) (dvd_of_mem_normalizedFactors hmem))
      exact (map_conj_splitPrimeIdeal_ne hsf hmod hCl p) h_eq.symm
    have h3 : factorization
        (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))}) 𝔭 = 0 := by
      rw [factorization_eq_count, Multiset.count_eq_zero]
      intro hmem
      have hdvd := dvd_of_mem_normalizedFactors hmem
      rw [Ideal.dvd_span_singleton] at hdvd
      have hm_in : (m : ℤ) ∈ Ideal.span {(p.1 : ℤ)} := by
        have hlo := (splitPrimeIdeal_liesOver hsf hmod hCl p).over
        change Ideal.span {(p.1 : ℤ)} = 𝔭.under ℤ at hlo
        rw [hlo, Ideal.under_def, Ideal.mem_comap]
        simpa using hdvd
      rw [Ideal.mem_span_singleton] at hm_in
      exact hpm (Int.natCast_dvd_natCast.mp hm_in)
    have h1' : factorization 𝔭 (splitPrimeIdeal hsf hmod hCl p) = 1 := h1
    have h2' : factorization (Ideal.map σ 𝔭) (splitPrimeIdeal hsf hmod hCl p) = 0 := h2
    have h3' : factorization
        (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))})
        (splitPrimeIdeal hsf hmod hCl p) = 0 := h3
    rw [h1', h2', h3']; ring
  have hden_fac_conj : factorization (denIdeal z) (Ideal.map σ 𝔭) = n := by
    have hmap_den : Ideal.map σ (denIdeal z) = denIdeal z := by
      rw [denIdeal, Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hmap_den]
    exact (factorization_map_conj (denIdeal_ne_bot z) h𝔭p h𝔭0).trans hden_fac_val
  set k₁ := factorization (numIdeal z) 𝔭
  set k₂ := factorization (numIdeal z) (Ideal.map σ 𝔭)
  have hsum : k₁ + k₂ = 2 * n := by
    have hp_prod := congrArg (fun I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ↦
      factorization I (Ideal.map σ 𝔭)) (numIdeal_mul_map_conj z)
    have hσnum0 : Ideal.map σ (numIdeal z) ≠ ⊥ := by
      rw [ne_eq, Ideal.map_eq_bot_iff_of_injective σ.injective]; exact numIdeal_ne_bot z
    rw [factorization_mul (numIdeal_ne_bot z) hσnum0,
      factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp_prod
    have hfc := factorization_map_conj (numIdeal_ne_bot z) h𝔭p h𝔭0
    rw [hfc, hden_fac_conj] at hp_prod
    change k₂ + k₁ = 2 * n at hp_prod; omega
  have hmin : k₁ = 0 ∨ k₂ = 0 := by
    by_contra hpos
    push Not at hpos
    have hd1 : 𝔭 ∣ numIdeal z := dvd_of_mem_normalizedFactors
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero
        (by rw [← factorization_eq_count]; exact hpos.1)))
    have hd2 : Ideal.map σ 𝔭 ∣ numIdeal z := dvd_of_mem_normalizedFactors
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero
        (by rw [← factorization_eq_count]; exact hpos.2)))
    have h1m : 𝔭.IsMaximal := h𝔭p.isMaximal h𝔭0
    have h2m : (Ideal.map σ 𝔭).IsMaximal := hσ𝔭p.isMaximal hσ𝔭0
    have hcop := Ideal.isCoprime_of_isMaximal
      (fun h ↦ map_conj_splitPrimeIdeal_ne hsf hmod hCl p h.symm)
    have hdvd_p : Ideal.span {(p.1 : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))} ∣ numIdeal z :=
      (splitPrimeIdeal_mul_map_conj hsf hmod hCl p) ▸ hcop.mul_dvd hd1 hd2
    rw [numIdeal, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      natCast_dvd_intOfCoords_iff D hsf hmod] at hdvd_p
    have hp_c : p.1 ∣ reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
      by_contra hnc; have : n = 0 := Nat.factorization_eq_zero_of_not_dvd hnc; omega
    exact p.2.1.not_dvd_one (gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd_p.1) (Nat.dvd_gcd (Int.natCast_dvd.mp hdvd_p.2) hp_c))
  rw [splitValHom_apply, hden_fac_val]
  rcases hmin with hk1 | hk2
  · change ((k₁ : ℤ) - (n : ℤ)).natAbs = n; rw [hk1]; omega
  · change ((k₁ : ℤ) - (n : ℤ)).natAbs = n
    have hk1_eq : k₁ = 2 * n := by omega
    rw [hk1_eq]; omega

/-- Elements in the kernel of `splitValHom` come from `(𝓞 K)ˣ`. -/
theorem eq_unitToUnitary_of_splitValHom_eq_one
    {z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hz : splitValHom hsf hmod hCl z = 1) :
    ∃ u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ, unitToUnitary D u = z := by
  refine exists_unitToUnitary_of_reducedDenom_eq_one D ?_
  set c := reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  have hc0 : c ≠ 0 := reducedDenom_ne_zero _
  by_contra hc1
  have hpf : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
    have := reducedDenom_pos (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0); omega)
  obtain ⟨p, hp⟩ := hpf
  have hsplit := mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z hp
  have hnat := splitValHom_natAbs_eq_factorization hsf hmod hCl z ⟨p, hsplit⟩
  rw [hz, toAdd_one, Finsupp.coe_zero, Pi.zero_apply, Int.natAbs_zero] at hnat
  exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hc0
    (Nat.dvd_of_mem_primeFactors hp)).ne' hnat.symm

private theorem splitValHom_finsupp_prod (e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ) :
    splitValHom hsf hmod hCl (e.prod (fun p k ↦ splitPrimeGen hsf hmod hCl p ^ k)) =
      Multiplicative.ofAdd e := by
  classical
  rw [Finsupp.prod, map_prod]
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  simp only [toAdd_prod, map_zpow, toAdd_zpow, splitValHom_splitPrimeGen, toAdd_ofAdd]
  ext q
  rw [Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single q]
  · by_cases hq : q ∈ e.support
    · simp
    · simp [Finsupp.notMem_support_iff.mp hq]
  · intro b _ hbq
    simp [hbq]
  · intro hq
    simp [Finsupp.notMem_support_iff.mp hq]

/-- **Group structure theorem**: `G_D(ℚ) ≃* (𝓞 K)ˣ × Multiplicative (𝒫_D →₀ ℤ)`. -/
@[nolint defsWithUnderscore]
noncomputable def unitaryMulEquiv :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≃*
      (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ×
        Multiplicative ({p : ℕ // IsSplitOddPrime D p} →₀ ℤ) :=
  let φ : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ×
      Multiplicative ({p : ℕ // IsSplitOddPrime D p} →₀ ℤ) →*
      unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
    { toFun := fun p ↦ unitToUnitary D p.1 *
        (Multiplicative.toAdd p.2).prod (fun q k ↦ splitPrimeGen hsf hmod hCl q ^ k)
      map_one' := by simp
      map_mul' := fun ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul]
        rw [Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)]
        ac_rfl }
  (MulEquiv.ofBijective φ
    ⟨by
      rintro ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ heq
      have hv := congrArg (splitValHom hsf hmod hCl) heq
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, splitValHom_unitToUnitary,
        one_mul, splitValHom_finsupp_prod] at hv
      have he : e₁ = e₂ := Multiplicative.ofAdd.injective hv
      subst he
      exact Prod.ext (unitToUnitary_injective D (mul_right_cancel heq)) rfl,
     by
      intro z
      set e := splitValHom hsf hmod hCl z
      set f := (Multiplicative.toAdd e).prod (fun q k ↦ splitPrimeGen hsf hmod hCl q ^ k)
      have hker : splitValHom hsf hmod hCl (z * f⁻¹) = 1 := by
        rw [map_mul, map_inv, splitValHom_finsupp_prod]
        change e * (Multiplicative.ofAdd (Multiplicative.toAdd e))⁻¹ = 1
        rw [ofAdd_toAdd, mul_inv_cancel]
      obtain ⟨u, hu⟩ := eq_unitToUnitary_of_splitValHom_eq_one hsf hmod hCl hker
      refine ⟨(u, e), ?_⟩
      change unitToUnitary D u * f = z
      rw [hu, inv_mul_cancel_right]⟩).symm

@[simp]
theorem unitaryMulEquiv_snd (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    (unitaryMulEquiv hsf hmod hCl z).2 = splitValHom hsf hmod hCl z := by
  have hsymm := (unitaryMulEquiv hsf hmod hCl).symm_apply_apply z
  have h1 := congrArg (splitValHom hsf hmod hCl) hsymm
  change splitValHom hsf hmod hCl (unitToUnitary D (unitaryMulEquiv hsf hmod hCl z).1 *
    (Multiplicative.toAdd (unitaryMulEquiv hsf hmod hCl z).2).prod
      (fun q k ↦ splitPrimeGen hsf hmod hCl q ^ k)) = splitValHom hsf hmod hCl z at h1
  rw [map_mul, splitValHom_unitToUnitary, one_mul, splitValHom_finsupp_prod] at h1
  simpa using h1

/-- General prime-power factorization in `G_D(ℚ)`. -/
theorem eq_unit_mul_prod_splitPrimeGen (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    (∀ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors,
      IsSplitOddPrime D p) ∧
    ∃ (u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) (ε : ℕ → ℤ),
      (∀ p, ε p = 1 ∨ ε p = -1) ∧
      z = unitToUnitary D u *
        ∏ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.attach,
          splitPrimeGen hsf hmod hCl
            ⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2⟩ ^
            (ε p.1 *
              ((reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization p.1 : ℤ)) := by
  classical
  refine ⟨fun p hp ↦ mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z hp, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, (unitaryMulEquiv hsf hmod hCl z).1 = u := ⟨_, rfl⟩
  set e := Multiplicative.toAdd (splitValHom hsf hmod hCl z)
  let ε : ℕ → ℤ := fun p ↦
    if hp : IsSplitOddPrime D p then if 0 ≤ e ⟨p, hp⟩ then 1 else -1 else 1
  refine ⟨u, ε, fun p ↦ by dsimp [ε]; split_ifs <;> simp, ?_⟩
  have hdecomp := ((unitaryMulEquiv hsf hmod hCl).symm_apply_apply z).symm
  change z = unitToUnitary D (unitaryMulEquiv hsf hmod hCl z).1 *
    (Multiplicative.toAdd (unitaryMulEquiv hsf hmod hCl z).2).prod
      (fun q k ↦ splitPrimeGen hsf hmod hCl q ^ k) at hdecomp
  rw [hu, unitaryMulEquiv_snd] at hdecomp
  conv_lhs => rw [hdecomp]
  congr 1
  rw [Finsupp.prod]
  have hsub : e.support ⊆
      (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.attach.image
        (fun p ↦ ⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2⟩) := by
    intro q hq
    rw [Finsupp.mem_support_iff] at hq
    have hnat := splitValHom_natAbs_eq_factorization hsf hmod hCl z q
    have hpos : 1 ≤ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization q.1 :=
      Nat.one_le_iff_ne_zero.mpr (by rw [← hnat]; exact Int.natAbs_ne_zero.mpr hq)
    have hmem : q.1 ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨q.2.1, by
        simpa using (q.2.1.pow_dvd_iff_le_factorization (reducedDenom_ne_zero _)).mpr hpos,
        reducedDenom_ne_zero _⟩
    exact Finset.mem_image.mpr ⟨⟨q.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  rw [Finset.prod_subset hsub (fun q _ hnq ↦ by
    rw [Finsupp.notMem_support_iff.mp hnq, zpow_zero])]
  have himg := Finset.prod_image
    (f := fun q : {p // IsSplitOddPrime D p} ↦ splitPrimeGen hsf hmod hCl q ^ e q)
    (s := (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.attach)
    (g := fun p : {p // p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors} ↦
      (⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2⟩ :
        {p // IsSplitOddPrime D p}))
    (fun a _ b _ hab ↦ Subtype.ext (congrArg (fun x : {p // IsSplitOddPrime D p} ↦ x.1) hab))
  rw [himg]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  congr 1
  have hnat := splitValHom_natAbs_eq_factorization hsf hmod hCl z
    ⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2⟩
  dsimp only [ε]
  have hmem := mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2
  rw [← hnat]
  change e ⟨p.1, hmem⟩ = (if hp : IsSplitOddPrime D p.1 then
    if 0 ≤ e ⟨p.1, hp⟩ then (1 : ℤ) else -1 else 1) * ((e ⟨p.1, hmem⟩).natAbs : ℤ)
  by_cases hnonneg : 0 ≤ e ⟨p.1, hmem⟩
  · simp only [hmem, ↓reduceDIte, hnonneg, ↓reduceIte, one_mul, Int.natAbs_of_nonneg hnonneg]
  · simp only [hmem, ↓reduceDIte, hnonneg, ↓reduceIte, neg_one_mul,
      Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg), neg_neg]

/-- **Prime-power factorization of reduced points**: for `1 < D`, every
`z ∈ G_D(ℚ)` with denominator `c` factors as `± ∏_{p ∣ c} ζ_p^{± v_p(c)}`. -/
theorem eq_sign_mul_prod_splitPrimeGen_of_reduced (hD : 1 < D)
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    (∀ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors,
      IsSplitOddPrime D p) ∧
    ∃ (s : Bool) (ε : ℕ → ℤ), (∀ p, ε p = 1 ∨ ε p = -1) ∧
      z = (if s then 1 else -1) *
        ∏ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.attach,
          splitPrimeGen hsf hmod hCl
            ⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z p.2⟩ ^
            (ε p.1 *
              ((reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization p.1 : ℤ)) := by
  obtain ⟨hsplit, u, ε, hε, hz⟩ := eq_unit_mul_prod_splitPrimeGen hsf hmod hCl z
  refine ⟨hsplit, ?_⟩
  rcases units_eq_one_or_neg_one_of_one_lt D hD hsf hmod u with rfl | rfl
  · exact ⟨true, ε, hε, by simpa using hz⟩
  · refine ⟨false, ε, hε, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [hz]
    have hu_neg : unitToUnitary D (-1) = -1 := Subtype.ext (by
      rw [coe_unitToUnitary, Units.val_neg, Units.val_one, RingOfIntegers.coe_eq_algebraMap,
        map_neg, map_one, Unitary.coe_neg, OneMemClass.coe_one])
    rw [hu_neg]

/-- **Yekutieli prime-power factorization (`D = 1`)**: every `z ∈ G_1(ℚ)` factors as
`u * ∏_{p ∣ c} ζ_p^{± v_p(c)}` with `u ∈ {±1, ±i}` and all `p ≡ 1 (mod 4)`. -/
theorem eq_unit_mul_prod_splitPrimeGen_of_one
    (hCl1 : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)), x ^ 2 = 1)
    (z : unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
    (∀ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).primeFactors,
      p.Prime ∧ p % 4 = 1) ∧
    ∃ (u : unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) (ε : ℕ → ℤ),
      (u = 1 ∨ u = -1 ∨ (u : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = ω ∨
        (u : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = -ω) ∧
      (∀ p, ε p = 1 ∨ ε p = -1) ∧
      z = u *
        ∏ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).primeFactors.attach,
          splitPrimeGen (D := 1) squarefree_one (Or.inl rfl) hCl1
            ⟨p.1, mem_primeFactors_reducedDenom_isSplitOddPrime squarefree_one (Or.inl rfl)
              hCl1 z p.2⟩ ^
            (ε p.1 * ((reducedDenom
              (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).factorization p.1 : ℤ)) := by
  obtain ⟨hsplit, u, ε, hε, hz⟩ :=
    eq_unit_mul_prod_splitPrimeGen (D := 1) squarefree_one (Or.inl rfl) hCl1 z
  refine ⟨fun p hp ↦ isSplitOddPrime_one_iff.mp (hsplit p hp), unitToUnitary 1 u, ε, ?_, hε, hz⟩
  rcases units_eq_of_one u with rfl | rfl | hu | hu
  · exact Or.inl (map_one _)
  · exact Or.inr (Or.inl (Subtype.ext (by
      rw [coe_unitToUnitary, Units.val_neg, Units.val_one, RingOfIntegers.coe_eq_algebraMap,
        map_neg, map_one, Unitary.coe_neg, OneMemClass.coe_one])))
  · exact Or.inr (Or.inr (Or.inl (by rw [coe_unitToUnitary, hu, coe_sqrtNegNat])))
  · exact Or.inr (Or.inr (Or.inr (by
      rw [coe_unitToUnitary, hu, RingOfIntegers.coe_eq_algebraMap, map_neg,
        ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat])))

/-- **Denominator of a product of prime generators**:
`reducedDenom (u * ∏_{p ∈ S} ζ_p^{ε_p α_p}) = ∏_{p ∈ S} p^{α_p}`. -/
theorem reducedDenom_mul_prod_splitPrimeGen
    (u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, IsSplitOddPrime D p)
    (α : ℕ → ℕ) (ε : ℕ → ℤ) (hε : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) :
    reducedDenom ((unitToUnitary D u * ∏ p ∈ S.attach,
        splitPrimeGen hsf hmod hCl ⟨p.1, hS p.1 p.2⟩ ^ (ε p.1 * (α p.1 : ℤ)) :
      unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ∏ p ∈ S, p ^ α p := by
  classical
  set z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
    unitToUnitary D u * ∏ p ∈ S.attach,
      splitPrimeGen hsf hmod hCl ⟨p.1, hS p.1 p.2⟩ ^ (ε p.1 * (α p.1 : ℤ))
  have hc0 : reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0 := reducedDenom_ne_zero _
  have hp0 : ∏ p ∈ S, p ^ α p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS p hp).1.ne_zero
  apply Nat.factorization_inj hc0 hp0
  ext q
  have hprod_fac : (∏ p ∈ S, p ^ α p).factorization q = if q ∈ S then α q else 0 := by
    rw [Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hS p hp).1.ne_zero),
      Finset.sum_apply']
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · simp [Nat.Prime.factorization_self (hS q hq).1]
      · intro b hb hbq
        have hnd : ¬ q ∣ b := fun hd ↦ hbq ((Nat.dvd_prime (hS b hb).1).mp hd
          |>.resolve_left (Nat.Prime.ne_one (hS q hq).1)).symm
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
      · intro hnq; exact absurd hq hnq
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbq : b ≠ q := fun h ↦ hq (h ▸ hb)
      by_cases hqp : q.Prime
      · have hnd : ¬ q ∣ b := fun hd ↦ hbq ((Nat.dvd_prime (hS b hb).1).mp hd
          |>.resolve_left hqp.ne_one).symm
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
      · simp [Nat.factorization_eq_zero_of_not_prime b hqp]
  rw [hprod_fac]
  by_cases hq : q ∈ S
  · have hsplit := hS q hq
    simp only [hq, ↓reduceIte]
    rw [← splitValHom_natAbs_eq_factorization hsf hmod hCl z ⟨q, hsplit⟩]
    have hval : Multiplicative.toAdd (splitValHom hsf hmod hCl z) ⟨q, hsplit⟩ =
        ε q * (α q : ℤ) := by
      simp only [z, map_mul, splitValHom_unitToUnitary, one_mul, map_prod, map_zpow,
        splitValHom_splitPrimeGen, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      rw [Finset.sum_apply', Finset.sum_eq_single ⟨q, hq⟩]
      · simp
      · intro b _ hbq
        have hne : (⟨b.1, hS b.1 b.2⟩ : {p // IsSplitOddPrime D p}) ≠ ⟨q, hsplit⟩ := fun heq ↦
          hbq (Subtype.ext (congrArg (fun x : {p // IsSplitOddPrime D p} ↦ x.1) heq))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_attach S ⟨q, hq⟩) hmem
    rw [hval, Int.natAbs_mul]
    rcases hε q hq with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp
  · simp only [hq, ↓reduceIte]
    by_contra hne0
    have hpos : 1 ≤ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization q :=
      Nat.one_le_iff_ne_zero.mpr hne0
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne0)
    have hq_mem : q ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqp,
        by simpa using (hqp.pow_dvd_iff_le_factorization hc0).mpr hpos, hc0⟩
    have hsplit := mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z hq_mem
    have hnat := splitValHom_natAbs_eq_factorization hsf hmod hCl z ⟨q, hsplit⟩
    have hval : Multiplicative.toAdd (splitValHom hsf hmod hCl z) ⟨q, hsplit⟩ = 0 := by
      simp only [z, map_mul, splitValHom_unitToUnitary, one_mul, map_prod, map_zpow,
        splitValHom_splitPrimeGen, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : (⟨b.1, hS b.1 b.2⟩ : {p // IsSplitOddPrime D p}) ≠ ⟨q, hsplit⟩ := fun heq ↦
        hq (by
          have heq1 : b.1 = q := congrArg (fun x : {p // IsSplitOddPrime D p} ↦ x.1) heq
          exact heq1 ▸ b.2)
      simp [hne]
    rw [hval, Int.natAbs_zero] at hnat
    exact hne0 hnat.symm

end GroupDecomposition


end Papers.arxiv_2203_16709
