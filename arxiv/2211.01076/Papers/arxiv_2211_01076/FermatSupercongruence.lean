module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076,
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.ArithmeticDerivatives
public import Papers.arxiv_2211_01076.CarlitzFactorials

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Fermat Supercongruences and First Derivatives of the Base

Over a finite field `K` of cardinality `q = Nat.card K`, this module formalizes Section 4 of
Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic derivatives and strange
factorizations*, Journal de Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076`:
the differential and arithmetic-derivative characterizations of Wieferich primes in `K[X]`, the
classification of bases `a : K[X]` admitting infinitely many or zero Wieferich primes, and the
second-order `mod ℘ ^ 2` Fermat congruence together with the reciprocal congruence between
`derivative ℘` and `fermatQuotient K ℘ X`.

## Main declarations

* **Separability, `p`-th power derivatives, and `mod ℘ ^ 2` congruences**:
  * `not_dvd_derivative_of_irreducible`: over a finite field `K`, no irreducible
    `℘ : K[X]` divides `derivative ℘`.
  * `derivative_eq_zero_iff_exists_eq_pow_char`: `derivative a = 0` iff
    `a = b ^ ringChar K` for some `b : K[X]`.
  * `derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X`: `derivative a = C c` iff
    `a = b ^ ringChar K + C c * X` for some `b : K[X]`.
  * `bracketPoly_sq_dvd_pow_card_pow_sub_self`, `pow_card_pow_sub_self_modEq`:
    `[d] ^ 2` (and hence `℘ ^ 2` for irreducible `℘` of degree `d`) divides
    `(a ^ (q ^ d) - a) - derivative a * [d]`.
  * `mul_fermatQuotient_X_eq`, `dvd_fermatQuotient_sub_derivative_mul_fermatQuotient_X`,
    `derivative_mul_fermatQuotient_X_modEq`, `not_dvd_fermatQuotient_X`,
    `aeval_teichmullerRep_fermatQuotient_X_ne_zero`,
    `aeval_teichmullerRep_derivative_eq_neg_inv`,
    `derivative_eq_modByMonic_of_mul_fermatQuotient_X`,
    `exists_mul_fermatQuotient_X_add_one_modByMonic`:
    congruence `fermatQuotient K ℘ a ≡ derivative a * fermatQuotient K ℘ X (mod ℘)`, reciprocal
    relation `derivative ℘ * fermatQuotient K ℘ X ≡ -1 (mod ℘)`, and recovery of `derivative ℘`
    modulo `℘` from `fermatQuotient K ℘ X`.
* **Differential characterizations of Wieferich primes**:
  * `dvd_iff_aeval_teichmullerRep_eq_zero`, `isWieferich_iff_dvd_derivative`, `wieferich_tfae`:
    equivalence of `IsWieferich K ℘ a`, `℘ ∣ derivative a`, `(derivative a).aeval θ = 0`,
    `℘ ∣ fermatQuotient K ℘ a`, `(fermatQuotient K ℘ a).aeval θ = 0`, and
    `(teichDiffQuot θ a).eval θ = 0`.
* **Infinitude and absence of Wieferich primes**:
  * `infinite_monicIrreducible`: `{℘ : K[X] | ℘.Monic ∧ Irreducible ℘}.Infinite`.
  * `exists_eq_pow_char_of_infinite_wieferich`, `isWieferich_of_eq_pow_char`,
    `infinite_wieferich_of_eq_pow_char`, `infinite_wieferich_iff_exists_eq_pow_char`:
    infinitely many Wieferich primes base `a` exist iff `a = b ^ ringChar K`, in which case all
    monic irreducible polynomials are `a`-Wieferich.
  * `no_wieferich_iff`: no monic irreducible polynomial is `a`-Wieferich iff
    `a = b ^ ringChar K + C c * X` with `c ≠ 0`.
* **Concrete benchmarks over `ZMod 3`**:
  * `fermatSupercongruence_nonvacuity_zmod_three`, `wieferich_extremal_regimes_zmod_three`:
    non-vacuity and extremal-regime witnesses over `ZMod 3`.

## Source correspondence

* `main.tex` (Section 4, lines 178–224):
  * Theorem 1 (lines 184–199): `dvd_iff_aeval_teichmullerRep_eq_zero`,
    `isWieferich_iff_dvd_derivative`, `wieferich_tfae`.
  * Theorem 2 (lines 204–209): `not_dvd_derivative_of_irreducible`,
    `derivative_eq_zero_iff_exists_eq_pow_char`,
    `derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X`, `infinite_monicIrreducible`,
    `exists_eq_pow_char_of_infinite_wieferich`, `isWieferich_of_eq_pow_char`,
    `infinite_wieferich_of_eq_pow_char`, `infinite_wieferich_iff_exists_eq_pow_char`,
    `no_wieferich_iff`.
  * Subsection 4.1 Remarks (lines 212–224): `bracketPoly_sq_dvd_pow_card_pow_sub_self`,
    `pow_card_pow_sub_self_modEq`, `mul_fermatQuotient_X_eq`,
    `dvd_fermatQuotient_sub_derivative_mul_fermatQuotient_X`,
    `derivative_mul_fermatQuotient_X_modEq`, `not_dvd_fermatQuotient_X`,
    `aeval_teichmullerRep_fermatQuotient_X_ne_zero`,
    `aeval_teichmullerRep_derivative_eq_neg_inv`,
    `derivative_eq_modByMonic_of_mul_fermatQuotient_X`,
    `exists_mul_fermatQuotient_X_add_one_modByMonic`.
  * Concrete benchmarks over `ZMod 3`: `fermatSupercongruence_nonvacuity_zmod_three`,
    `wieferich_extremal_regimes_zmod_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Separability, `p`-th Power Derivatives, and `mod ℘ ^ 2` Congruences -/

section RemarksAndHelpers

/-- Over a finite field `K`, no irreducible polynomial `℘ : K[X]` divides its own formal
derivative. -/
theorem not_dvd_derivative_of_irreducible {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) : ¬ ℘ ∣ derivative ℘ := by
  rintro ⟨q, hq⟩
  have hsep : IsCoprime ℘ (derivative ℘) := PerfectField.separable_of_irreducible hirr
  rw [hq] at hsep
  exact hirr.not_isUnit (isCoprime_self.mp hsep.of_mul_right_left)

/-- Over a finite field `K`, a polynomial `a : K[X]` has vanishing formal derivative if and only
if `a = b ^ ringChar K` for some `b : K[X]`. -/
theorem derivative_eq_zero_iff_exists_eq_pow_char {K : Type*} [Field K] [Finite K] (a : K[X]) :
    derivative a = 0 ↔ ∃ b : K[X], a = b ^ ringChar K := by
  set p := ringChar K
  have _ : CharP K p := ringChar.charP K
  constructor
  · intro ha
    let _ := Fintype.ofFinite K
    have hp : p.Prime := CharP.char_is_prime K p
    have _ : ExpChar K p := ExpChar.prime hp
    have hexp : expand K p (contract p a) = a := expand_contract p ha hp.ne_zero
    rw [polynomial_expand_eq K p] at hexp
    exact ⟨(contract p a).map (frobeniusEquiv K p).symm, hexp.symm⟩
  · rintro ⟨b, rfl⟩
    exact derivative_pow_char b

/-- Over a finite field `K`, a polynomial `a : K[X]` satisfies `derivative a = C c` if and only
if `a = b ^ ringChar K + C c * X` for some `b : K[X]`. -/
theorem derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X {K : Type*} [Field K] [Finite K]
    (a : K[X]) (c : K) :
    derivative a = C c ↔ ∃ b : K[X], a = b ^ ringChar K + C c * X := by
  have hderiv : derivative (a - C c * X) = derivative a - C c := by
    rw [derivative_sub, derivative_C_mul, derivative_X, mul_one]
  rw [← sub_eq_zero, ← hderiv, derivative_eq_zero_iff_exists_eq_pow_char]
  exact exists_congr fun _ ↦ sub_eq_iff_eq_add

/-- Over a finite field `K`, for every `d : ℕ` and `a : K[X]`, `bracketPoly K d ^ 2` divides
`(a ^ (Nat.card K ^ d) - a) - derivative a * bracketPoly K d`. -/
theorem bracketPoly_sq_dvd_pow_card_pow_sub_self {K : Type*} [Field K] [Finite K] (d : ℕ)
    (a : K[X]) :
    bracketPoly K d ^ 2 ∣ (a ^ (Nat.card K ^ d) - a) - derivative a * bracketPoly K d := by
  let _ := Fintype.ofFinite K
  let mk : K[X] →ₐ[K] K[X] ⧸ Ideal.span {bracketPoly K d ^ 2} :=
    Ideal.Quotient.mkₐ K (Ideal.span {bracketPoly K d ^ 2})
  have hhom : (FiniteField.frobeniusAlgHom K K[X]) ^ d = aeval (X + bracketPoly K d) :=
    algHom_ext <| by
      rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, bracketPoly_def, aeval_X]
      ring
  have hpow : a ^ (Nat.card K ^ d) = aeval (X + bracketPoly K d) a := by
    rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply, hhom]
  have hmk_aeval : ∀ f : K[X], aeval (mk X) f = mk f :=
    fun f ↦ DFunLike.congr_fun (algHom_ext (by simp)) f
  have hsq : (mk (bracketPoly K d)) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.mk_singleton_self _
  rw [← Ideal.Quotient.eq_zero_iff_dvd]
  change mk ((a ^ (Nat.card K ^ d) - a) - derivative a * bracketPoly K d) = 0
  rw [map_sub, map_sub, map_mul, hpow, ← aeval_algHom_apply, map_add,
    aeval_add_of_sq_eq_zero a (mk X) (mk (bracketPoly K d)) hsq, hmk_aeval, hmk_aeval]
  ring

/-- Over a finite field `K`, for any irreducible `℘ : K[X]` and `a : K[X]`, `℘ ^ 2` divides
`(a ^ (Nat.card K ^ ℘.natDegree) - a) - derivative a * bracketPoly K ℘.natDegree`. -/
theorem pow_card_pow_sub_self_modEq {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) (a : K[X]) :
    ℘ ^ 2 ∣ (a ^ (Nat.card K ^ ℘.natDegree) - a) - derivative a * bracketPoly K ℘.natDegree :=
  dvd_trans (pow_dvd_pow_of_dvd ((dvd_bracketPoly_iff_natDegree_dvd hirr _).mpr dvd_rfl) 2)
    (bracketPoly_sq_dvd_pow_card_pow_sub_self ℘.natDegree a)

/-- For a monic irreducible `℘ : K[X]` over a finite field `K`,
`℘ * fermatQuotient K ℘ X = bracketPoly K ℘.natDegree`. -/
theorem mul_fermatQuotient_X_eq {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    ℘ * fermatQuotient K ℘ X = bracketPoly K ℘.natDegree := by
  rw [mul_fermatQuotient_eq hmon hirr X, bracketPoly_def]

/-- For a monic irreducible `℘ : K[X]` over a finite field `K` and any `a : K[X]`, `℘` divides
`fermatQuotient K ℘ a - derivative a * fermatQuotient K ℘ X`. -/
theorem dvd_fermatQuotient_sub_derivative_mul_fermatQuotient_X {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (a : K[X]) :
    ℘ ∣ fermatQuotient K ℘ a - derivative a * fermatQuotient K ℘ X := by
  have hmod := pow_card_pow_sub_self_modEq hirr a
  rw [← mul_fermatQuotient_eq hmon hirr a, ← mul_fermatQuotient_X_eq hmon hirr] at hmod
  have hmul : ℘ * fermatQuotient K ℘ a - derivative a * (℘ * fermatQuotient K ℘ X) =
      ℘ * (fermatQuotient K ℘ a - derivative a * fermatQuotient K ℘ X) := by ring
  rw [sq, hmul, mul_dvd_mul_iff_left hirr.ne_zero] at hmod
  exact hmod

/-- Reciprocal congruence modulo a monic irreducible `℘ : K[X]` over a finite field `K`:
`℘ ∣ derivative ℘ * fermatQuotient K ℘ X + 1`. -/
theorem derivative_mul_fermatQuotient_X_modEq {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    ℘ ∣ derivative ℘ * fermatQuotient K ℘ X + 1 := by
  have hqd : 1 < Nat.card K ^ ℘.natDegree :=
    Nat.one_lt_pow hirr.natDegree_pos.ne' Finite.one_lt_card
  have hself : ℘ ∣ fermatQuotient K ℘ ℘ + 1 := by
    rw [← mul_dvd_mul_iff_left hirr.ne_zero, mul_add, mul_one, mul_fermatQuotient_eq hmon hirr ℘,
      sub_add_cancel, ← sq]
    exact pow_dvd_pow ℘ hqd
  have hdiff := dvd_fermatQuotient_sub_derivative_mul_fermatQuotient_X hmon hirr ℘
  convert dvd_sub hself hdiff using 1
  ring

/-- For a monic irreducible `℘ : K[X]` over a finite field `K`, `℘` does not divide
`fermatQuotient K ℘ X`. -/
theorem not_dvd_fermatQuotient_X {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    ¬ ℘ ∣ fermatQuotient K ℘ X := fun hdvd ↦ by
  have h1 : ℘ ∣ 1 := by
    have hsub := dvd_sub (derivative_mul_fermatQuotient_X_modEq hmon hirr)
      (dvd_mul_of_dvd_right hdvd (derivative ℘))
    rwa [add_sub_cancel_left] at hsub
  exact hirr.not_isUnit (isUnit_of_dvd_one h1)

/-- For a monic irreducible `℘ : K[X]` over a finite field `K`, the Teichmüller evaluation of
`fermatQuotient K ℘ X` in the residue field `ResField K ℘` is nonzero. -/
theorem aeval_teichmullerRep_fermatQuotient_X_ne_zero {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    let _ : Field (ResField K ℘) := resFieldField hirr
    (fermatQuotient K ℘ X).aeval (teichmullerRep K ℘) ≠ 0 := by
  rw [aeval_teichmullerRep, ne_eq, Ideal.Quotient.eq_zero_iff_dvd]
  exact not_dvd_fermatQuotient_X hmon hirr

/-- In the residue field `ResField K ℘` of a monic irreducible `℘ : K[X]` over a finite field `K`,
the Teichmüller evaluation of `derivative ℘` equals `-((fermatQuotient K ℘ X).aeval θ)⁻¹`. -/
theorem aeval_teichmullerRep_derivative_eq_neg_inv {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    let _ : Field (ResField K ℘) := resFieldField hirr
    (derivative ℘).aeval (teichmullerRep K ℘) =
      -((fermatQuotient K ℘ X).aeval (teichmullerRep K ℘))⁻¹ := by
  let _ : Field (ResField K ℘) := resFieldField hirr
  have hprod :
      (derivative ℘).aeval (teichmullerRep K ℘) *
        (fermatQuotient K ℘ X).aeval (teichmullerRep K ℘) + 1 = 0 := by
    have h0 : (derivative ℘ * fermatQuotient K ℘ X + 1).aeval (teichmullerRep K ℘) = 0 := by
      rw [aeval_teichmullerRep, Ideal.Quotient.eq_zero_iff_dvd]
      exact derivative_mul_fermatQuotient_X_modEq hmon hirr
    simpa only [map_add, map_mul, map_one] using h0
  have hne : (fermatQuotient K ℘ X).aeval (teichmullerRep K ℘) ≠ 0 :=
    aeval_teichmullerRep_fermatQuotient_X_ne_zero hmon hirr
  apply mul_right_cancel₀ hne
  rw [neg_mul, inv_mul_cancel₀ hne]
  exact eq_neg_of_add_eq_zero_left hprod

/-- Since `derivative ℘` has degree strictly less than `℘`, any polynomial `g : K[X]` satisfying
`℘ ∣ g * fermatQuotient K ℘ X + 1` extracts `derivative ℘` via remainder modulo `℘`:
`derivative ℘ = g %ₘ ℘`. -/
theorem derivative_eq_modByMonic_of_mul_fermatQuotient_X {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) {g : K[X]}
    (hg : ℘ ∣ g * fermatQuotient K ℘ X + 1) :
    derivative ℘ = g %ₘ ℘ := by
  have hsub : ℘ ∣ (derivative ℘ - g) * fermatQuotient K ℘ X := by
    convert dvd_sub (derivative_mul_fermatQuotient_X_modEq hmon hirr) hg using 1
    ring
  have hdvd : ℘ ∣ derivative ℘ - g :=
    (hirr.prime.dvd_or_dvd hsub).resolve_right (not_dvd_fermatQuotient_X hmon hirr)
  have hmod : (derivative ℘) %ₘ ℘ = g %ₘ ℘ := by
    rw [← sub_eq_zero, ← sub_modByMonic, modByMonic_eq_zero_iff_dvd hmon]
    exact hdvd
  rw [← hmod, eq_comm, modByMonic_eq_self_iff hmon]
  exact degree_derivative_lt hirr.ne_zero

/-- Over a finite field `K`, for every monic irreducible `℘ : K[X]`, there exists `g : K[X]`
inverting `-fermatQuotient K ℘ X` modulo `℘` such that `derivative ℘ = g %ₘ ℘`. -/
theorem exists_mul_fermatQuotient_X_add_one_modByMonic {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    ∃ g : K[X], (℘ ∣ g * fermatQuotient K ℘ X + 1) ∧ derivative ℘ = g %ₘ ℘ :=
  ⟨derivative ℘, derivative_mul_fermatQuotient_X_modEq hmon hirr,
    derivative_eq_modByMonic_of_mul_fermatQuotient_X hmon hirr
      (derivative_mul_fermatQuotient_X_modEq hmon hirr)⟩

end RemarksAndHelpers

/-! ### 2. Differential Characterizations of Wieferich Primes -/

section WieferichTFAE

/-- Over a commutative ring `K`, a polynomial `℘ : K[X]` divides `b : K[X]` if and only if `b`
vanishes under `aeval` at `teichmullerRep K ℘`. -/
theorem dvd_iff_aeval_teichmullerRep_eq_zero {K : Type*} [CommRing K] (℘ b : K[X]) :
    ℘ ∣ b ↔ b.aeval (teichmullerRep K ℘) = 0 := by
  rw [aeval_teichmullerRep, Ideal.Quotient.eq_zero_iff_dvd]

/-- Over a finite field `K`, an irreducible polynomial `℘ : K[X]` is `a`-Wieferich if and only
if `℘ ∣ derivative a`. -/
theorem isWieferich_iff_dvd_derivative {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) (a : K[X]) :
    IsWieferich K ℘ a ↔ ℘ ∣ derivative a := by
  rw [isWieferich_iff]
  have hmod := pow_card_pow_sub_self_modEq hirr a
  have hiff : ℘ ^ 2 ∣ a ^ (Nat.card K ^ ℘.natDegree) - a ↔
      ℘ ^ 2 ∣ derivative a * bracketPoly K ℘.natDegree :=
    ⟨fun h ↦ by simpa only [sub_sub_cancel] using dvd_sub h hmod,
     fun h ↦ by simpa only [sub_add_cancel] using dvd_add hmod h⟩
  rw [hiff]
  obtain ⟨q, hq⟩ : ℘ ∣ bracketPoly K ℘.natDegree :=
    (dvd_bracketPoly_iff_natDegree_dvd hirr _).mpr dvd_rfl
  have hnotdvd : ¬ ℘ ∣ q := fun ⟨r, hr⟩ ↦ by
    have hsqf : Squarefree (bracketPoly K ℘.natDegree) :=
      squarefree_bracketPoly K hirr.natDegree_pos
    exact hirr.not_isUnit (hsqf ℘ ⟨r, by rw [hq, hr, mul_assoc]⟩)
  constructor
  · intro hdvd
    have hmul : derivative a * bracketPoly K ℘.natDegree = ℘ * (derivative a * q) := by
      rw [hq]; ring
    rw [sq, hmul, mul_dvd_mul_iff_left hirr.ne_zero] at hdvd
    exact (hirr.prime.dvd_or_dvd hdvd).resolve_right hnotdvd
  · intro hdvd
    rw [sq, hq]
    exact mul_dvd_mul hdvd (dvd_mul_right ℘ q)

/-- **Differential and arithmetic-derivative characterizations of Wieferich primes**: for a monic
irreducible polynomial `℘ : K[X]` over a finite field `K` and any base `a : K[X]`, being
`a`-Wieferich is equivalent to divisibility by `℘` (or vanishing at the Teichmüller representative
`teichmullerRep K ℘`) of `derivative a` and `fermatQuotient K ℘ a`, and to vanishing at
`teichmullerRep K ℘` of the Teichmüller difference quotient of `a`. -/
theorem wieferich_tfae {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) (a : K[X]) :
    [IsWieferich K ℘ a,
      ℘ ∣ derivative a,
      (derivative a).aeval (teichmullerRep K ℘) = 0,
      ℘ ∣ fermatQuotient K ℘ a,
      (fermatQuotient K ℘ a).aeval (teichmullerRep K ℘) = 0,
      (teichDiffQuot (teichmullerRep K ℘)
        (a.map (algebraMap K (ResField K ℘)))).eval (teichmullerRep K ℘) = 0].TFAE := by
  set θ := teichmullerRep K ℘
  have h0 : IsWieferich K ℘ a ↔ ℘ ∣ derivative a := isWieferich_iff_dvd_derivative hirr a
  have h2 : (derivative a).aeval θ = 0 ↔ ℘ ∣ derivative a :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ (derivative a)).symm
  have h3 : ℘ ∣ fermatQuotient K ℘ a ↔ ℘ ∣ derivative a :=
    (isWieferich_iff_dvd_fermatQuotient hmon hirr a).symm.trans h0
  have h4 : (fermatQuotient K ℘ a).aeval θ = 0 ↔ ℘ ∣ derivative a :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ (fermatQuotient K ℘ a)).symm.trans h3
  have h5 : (teichDiffQuot θ (a.map (algebraMap K (ResField K ℘)))).eval θ = 0 ↔
      ℘ ∣ derivative a := by
    rw [eval_teichDiffQuot_eq_eval_derivative, derivative_map, eval_map_algebraMap]
    exact h2
  refine List.tfae_of_forall (b := ℘ ∣ derivative a) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact Iff.rfl
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end WieferichTFAE

/-! ### 3. Infinitude and Absence of Wieferich Primes -/

section InfinitudeAndAbsence

/-- Over any finite field `K`, the set of monic irreducible polynomials in `K[X]` is infinite. -/
theorem infinite_monicIrreducible (K : Type*) [Field K] [Finite K] :
    {℘ : K[X] | ℘.Monic ∧ Irreducible ℘}.Infinite := by
  refine Set.Infinite.of_image natDegree
    ((Set.infinite_range_of_injective Nat.succ_injective).mono ?_)
  rintro _ ⟨n, rfl⟩
  have hne : (monicIrreduciblesFinset K (n + 1)).Nonempty :=
    Finset.card_pos.mp (by
      rw [card_monicIrreduciblesFinset]
      exact monicIrreducibleCount_pos K (Nat.succ_pos n))
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp hf
  exact ⟨f, ⟨hmon, hirr⟩, hdeg⟩

/-- Over a finite field `K`, if infinitely many monic irreducible polynomials `℘ : K[X]` are
`a`-Wieferich, then `a = b ^ ringChar K` for some `b : K[X]`. -/
theorem exists_eq_pow_char_of_infinite_wieferich {K : Type*} [Field K] [Finite K] {a : K[X]}
    (hinf : {℘ : K[X] | ℘.Monic ∧ Irreducible ℘ ∧ IsWieferich K ℘ a}.Infinite) :
    ∃ b : K[X], a = b ^ ringChar K := by
  rw [← derivative_eq_zero_iff_exists_eq_pow_char]
  by_contra hda
  refine hinf ((Finset.finite_toSet (Finset.range ((derivative a).natDegree + 1))).biUnion
    (fun d _ ↦ finite_monicIrreduciblesOfDegree K d) |>.subset fun ℘ h℘ ↦ ?_)
  rcases h℘ with ⟨hmon, hirr, hW⟩
  have hdvd : ℘ ∣ derivative a := (isWieferich_iff_dvd_derivative hirr a).mp hW
  exact Set.mem_biUnion
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hdvd hda)))
    (mem_monicIrreduciblesOfDegree_iff.mpr ⟨hmon, hirr, rfl⟩)

/-- Over a finite field `K`, if `a = b ^ ringChar K`, then every monic irreducible polynomial
`℘ : K[X]` is `a`-Wieferich. -/
theorem isWieferich_of_eq_pow_char {K : Type*} [Field K] [Finite K] {a b : K[X]}
    (ha : a = b ^ ringChar K) :
    ∀ ℘ : K[X], ℘.Monic → Irreducible ℘ → IsWieferich K ℘ a := by
  subst ha
  intro ℘ hmon hirr
  let _ := Fintype.ofFinite K
  have _ : CharP K (ringChar K) := ringChar.charP K
  have _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  exact (isWieferich_iff_dvd_fermatQuotient hmon hirr (b ^ ringChar K)).mpr
    (dvd_fermatQuotient_pow_char hmon hirr b)

/-- Over a finite field `K`, if `a = b ^ ringChar K`, then infinitely many monic irreducible
polynomials `℘ : K[X]` are `a`-Wieferich. -/
theorem infinite_wieferich_of_eq_pow_char {K : Type*} [Field K] [Finite K] {a b : K[X]}
    (ha : a = b ^ ringChar K) :
    {℘ : K[X] | ℘.Monic ∧ Irreducible ℘ ∧ IsWieferich K ℘ a}.Infinite := by
  refine Set.Infinite.mono ?_ (infinite_monicIrreducible K)
  rintro ℘ ⟨hmon, hirr⟩
  exact ⟨hmon, hirr, isWieferich_of_eq_pow_char ha ℘ hmon hirr⟩

/-- Over a finite field `K`, infinitely many monic irreducible polynomials are `a`-Wieferich if
and only if `a = b ^ ringChar K` for some `b : K[X]`. -/
theorem infinite_wieferich_iff_exists_eq_pow_char {K : Type*} [Field K] [Finite K] (a : K[X]) :
    {℘ : K[X] | ℘.Monic ∧ Irreducible ℘ ∧ IsWieferich K ℘ a}.Infinite ↔
      ∃ b : K[X], a = b ^ ringChar K :=
  ⟨exists_eq_pow_char_of_infinite_wieferich, fun ⟨_, hb⟩ ↦ infinite_wieferich_of_eq_pow_char hb⟩

/-- Over a finite field `K`, no monic irreducible polynomial in `K[X]` is `a`-Wieferich if and
only if `a = b ^ ringChar K + C c * X` for some `b : K[X]` and nonzero `c : K`. -/
theorem no_wieferich_iff {K : Type*} [Field K] [Finite K] (a : K[X]) :
    (∀ ℘ : K[X], ℘.Monic → Irreducible ℘ → ¬ IsWieferich K ℘ a) ↔
      ∃ b : K[X], ∃ c : K, c ≠ 0 ∧ a = b ^ ringChar K + C c * X := by
  constructor
  · intro hno
    have hda0 : derivative a ≠ 0 := fun h0 ↦
      hno X monic_X irreducible_X
        ((isWieferich_iff_dvd_derivative irreducible_X a).mpr (by rw [h0]; exact dvd_zero X))
    have hdeg0 : (derivative a).natDegree = 0 := by
      by_contra hpos
      obtain ⟨℘, hmon, hirr, hdvd⟩ := exists_monic_irreducible_factor (derivative a)
        (not_isUnit_of_natDegree_pos (derivative a) (Nat.pos_of_ne_zero hpos))
      exact hno ℘ hmon hirr ((isWieferich_iff_dvd_derivative hirr a).mpr hdvd)
    set c : K := (derivative a).coeff 0
    have hdaC : derivative a = C c := eq_C_of_natDegree_eq_zero hdeg0
    have hc : c ≠ 0 := fun hc0 ↦ hda0 (by rw [hdaC, hc0, map_zero])
    obtain ⟨b, hb⟩ := (derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X a c).mp hdaC
    exact ⟨b, c, hc, hb⟩
  · rintro ⟨b, c, hc, rfl⟩ ℘ hmon hirr hW
    have _ : CharP K (ringChar K) := ringChar.charP K
    have hdvd : ℘ ∣ derivative (b ^ ringChar K + C c * X) :=
      ((wieferich_tfae hmon hirr (b ^ ringChar K + C c * X)).out 1 2).mp hW
    rw [derivative_add, derivative_pow_char, zero_add, derivative_C_mul, derivative_X,
      mul_one] at hdvd
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr hc.isUnit))

end InfinitudeAndAbsence

/-! ### 4. Concrete Benchmarks over `ZMod 3` -/

section Benchmarks

/-- Concrete non-vacuity check over `ZMod 3` for `℘ = X ^ 2 + 1` and `a = (X ^ 2 + 1) ^ 2`:
`℘` is monic irreducible, the reciprocal congruence and derivative extraction hold, `℘` is
`a`-Wieferich with all six equivalent conditions satisfied, while `X - C 1` is not `a`-Wieferich. -/
theorem fermatSupercongruence_nonvacuity_zmod_three :
    let ℘ : (ZMod 3)[X] := X ^ 2 + 1
    let a : (ZMod 3)[X] := (X ^ 2 + 1) ^ 2
    ℘.Monic ∧ Irreducible ℘ ∧
    (℘ ∣ derivative ℘ * fermatQuotient (ZMod 3) ℘ X + 1) ∧
    ¬ (℘ ∣ fermatQuotient (ZMod 3) ℘ X) ∧
    (∃ g : (ZMod 3)[X], (℘ ∣ g * fermatQuotient (ZMod 3) ℘ X + 1) ∧ derivative ℘ = g %ₘ ℘) ∧
    IsWieferich (ZMod 3) ℘ a ∧
    (℘ ∣ derivative a) ∧
    (derivative a).aeval (teichmullerRep (ZMod 3) ℘) = 0 ∧
    (℘ ∣ fermatQuotient (ZMod 3) ℘ a) ∧
    (fermatQuotient (ZMod 3) ℘ a).aeval (teichmullerRep (ZMod 3) ℘) = 0 ∧
    (teichDiffQuot (teichmullerRep (ZMod 3) ℘)
      (a.map (algebraMap (ZMod 3) (ResField (ZMod 3) ℘)))).eval
        (teichmullerRep (ZMod 3) ℘) = 0 ∧
    ¬ IsWieferich (ZMod 3) (X - C 1) a := by
  dsimp only
  have hc1 : (X ^ 2 + 1 : (ZMod 3)[X]) = X ^ 2 + C 1 := by rw [C_1]
  have hmon : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    rw [hc1]; exact monic_X_pow_add_C 1 (by decide)
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by rw [hc1]; exact natDegree_X_pow_add_C
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)
  set ℘ : (ZMod 3)[X] := X ^ 2 + 1
  set a : (ZMod 3)[X] := ℘ ^ 2
  have hdvd : ℘ ∣ derivative a := by
    rw [derivative_sq]
    exact ⟨C 2 * derivative ℘, by ring⟩
  have htfae := wieferich_tfae hmon hirr a
  have hW : IsWieferich (ZMod 3) ℘ a := (htfae.out 1 2).mpr hdvd
  refine ⟨hmon, hirr, derivative_mul_fermatQuotient_X_modEq hmon hirr,
    not_dvd_fermatQuotient_X hmon hirr,
    exists_mul_fermatQuotient_X_add_one_modByMonic hmon hirr, hW, hdvd,
    (htfae.out 3 2).mpr hdvd, (htfae.out 4 2).mpr hdvd, (htfae.out 5 2).mpr hdvd,
    (htfae.out 6 2).mpr hdvd, ?_⟩
  rw [isWieferich_iff_dvd_derivative (irreducible_X_sub_C 1) a, dvd_iff_isRoot, IsRoot]
  dsimp only [a, ℘]
  rw [derivative_sq, derivative_add, derivative_X_pow, derivative_one, add_zero]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_C, Nat.cast_ofNat]
  decide

/-- Concrete verification over `ZMod 3` of the two extremal regimes for Wieferich primes:
`a = X` admits no Wieferich primes, whereas `a = X ^ 3` makes every monic irreducible polynomial
(and hence infinitely many of them) Wieferich. -/
theorem wieferich_extremal_regimes_zmod_three :
    (∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ¬ IsWieferich (ZMod 3) ℘ X) ∧
    (∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → IsWieferich (ZMod 3) ℘ (X ^ 3)) ∧
    {℘ : (ZMod 3)[X] | ℘.Monic ∧ Irreducible ℘ ∧ IsWieferich (ZMod 3) ℘ (X ^ 3)}.Infinite := by
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  refine ⟨(no_wieferich_iff (X : (ZMod 3)[X])).mpr ⟨0, 1, one_ne_zero, ?_⟩,
    isWieferich_of_eq_pow_char (b := X) (by rw [hchar]),
    infinite_wieferich_of_eq_pow_char (b := X) (by rw [hchar])⟩
  rw [hchar, zero_pow (by decide), C_1, one_mul, zero_add]

end Benchmarks

end Papers.arxiv_2211_01076

end
