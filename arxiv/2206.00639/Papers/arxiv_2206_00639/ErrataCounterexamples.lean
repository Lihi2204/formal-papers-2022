module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00639.EssentialFierz
public import Papers.arxiv_2206_00639.LounestoClassification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies

This module establishes concrete, genuine-carrier counterexamples (using `MinkowskiVec`,
`⋀[ℝ]^2 MinkowskiVec`, and `weylGammaRep` spinors) to the sign and cross-reference discrepancies
identified in `main.tex`, complementing the formal disproofs of Statement (c) and Subsection 4.3
in `EssentialFierz.lean` under standard Lean axioms.

## Main declarations

- `errataRegTwoForm`, `errataNullL`, `errataNullN`, `errataRegTwoForm_isRegular`,
  `errataRegTwoForm_eq_canonical`.
- `errata_ab_bis_counterexample`, `errata_craw4_counterexample`,
  `errata_minogin_S_invariant1_counterexample`, `errata_spinor_trMulHodgeStar_counterexample`.
- `errata_eleS_dual_counterexample`, `errata_eneS_dual_counterexample`,
  `errata_relative_beta_counterexamples`, `errata_minogin_b_counterexamples`.
- `errata_footnote5_plus_gamma_counterexample`.
- `errata_dualityRotate_AB_counterexample`, `errata_singular_b2_crossref_counterexample`.

## Source correspondence

- `main.tex` (amended sign and cross-reference discrepancies; see
  `README.md#formalization-notes`):
  - Eq. (2.14) (line 276), Section 3 unnumbered display (line 386), Eq. (4.4) (line 435),
    Eq. (5.9) (line 611).
  - Eq. (3.4) (line 355), Eq. (3.5) (line 358),
    Eqs. (4.13)–(4.14) (lines 524–525), Eqs. (4.17)–(4.18) (lines 532–533),
    Eqs. (5.13)–(5.14) (lines 626–627), Eqs. (5.17)–(5.18) (lines 640–641).
  - Footnote 5 (line 381), Subsection 4.2 item `(b2)` (line 551),
    Eq. (6.3) (line 702).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix
open LinearMap (BilinForm)
open exteriorPower

/-! ## 1. Canonical Regular 2-Form Witness `S₀ = e₀ ∧ e₁ + *(e₀ ∧ e₁)` -/

/-- Explicit regular 2-form witness `S₀ = e₀ ∧ e₁ + *(e₀ ∧ e₁)` with `α = 1`, `β = 1`,
`A = 0`, and `B = -2`. -/
noncomputable def errataRegTwoForm : ⋀[ℝ]^2 MinkowskiVec :=
  wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) +
    hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))

theorem errataRegTwoForm_def :
    errataRegTwoForm =
      wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) +
        hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) := by rfl

/-- Null principal vector `l = (e₀ + e₁) / √2`. -/
noncomputable def errataNullL : MinkowskiVec :=
  (1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1)

theorem errataNullL_def :
    errataNullL = (1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1) := by rfl

/-- Null principal vector `n = (e₀ - e₁) / √2`. -/
noncomputable def errataNullN : MinkowskiVec :=
  (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1)

theorem errataNullN_def :
    errataNullN = (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1) := by rfl

private lemma inv_sqrt_two_mul_self : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma inv_sqrt_two_mul_inv : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by
  simpa [one_div] using inv_sqrt_two_mul_self

private lemma errataNull_bilin :
    minkowskiBilin errataNullL errataNullL = 0 ∧
      minkowskiBilin errataNullN errataNullN = 0 ∧
      minkowskiBilin errataNullL errataNullN = -1 := by
  rw [errataNullL_def, errataNullN_def]
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, minkowskiBilin_basis]
  norm_num
  calc (√2 : ℝ)⁻¹ * (-(√2)⁻¹ - (√2)⁻¹) = -2 * ((√2 : ℝ)⁻¹ * (√2)⁻¹) := by ring
    _ = -1 := by rw [inv_sqrt_two_mul_inv]; norm_num

theorem errataRegTwoForm_eq_canonical :
    errataRegTwoForm =
      (1 : ℝ) • wedgeOne errataNullN errataNullL +
        (1 : ℝ) • hodgeStarTwo (wedgeOne errataNullN errataNullL) := by
  have hnl : wedgeOne errataNullN errataNullL =
      wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) := by
    rw [errataNullN_def, errataNullL_def]
    simp only [map_smul, map_sub, map_add, LinearMap.smul_apply, LinearMap.sub_apply,
      wedgeOne_self]
    rw [wedgeOne_swap (minkowskiBasis 0) (minkowskiBasis 1)]
    calc _ = (2 * ((1 / √2 : ℝ) * (1 / √2 : ℝ))) •
          wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) := by module
      _ = wedgeOne (minkowskiBasis 0) (minkowskiBasis 1) := by
          rw [inv_sqrt_two_mul_self]; norm_num
  rw [errataRegTwoForm_def, hnl, one_smul, one_smul]

theorem errataRegTwoForm_invariants :
    invariantA errataRegTwoForm = 0 ∧ invariantB errataRegTwoForm = -2 := by
  have ⟨hl, hn, hln⟩ := errataNull_bilin
  rw [errataRegTwoForm_eq_canonical, regular_form_invariantA hl hn hln 1 1,
    regular_form_invariantB hl hn hln 1 1]
  norm_num

theorem errataRegTwoForm_isRegular : IsRegularTwoForm errataRegTwoForm := by
  rw [isRegularTwoForm_def, errataRegTwoForm_invariants.1, errataRegTwoForm_invariants.2]
  norm_num

private lemma errataRegTwoForm_parts :
    electricPart (minkowskiBasis 0) errataRegTwoForm = minkowskiBasis 1 ∧
      magneticPart (minkowskiBasis 0) errataRegTwoForm = -minkowskiBasis 1 := by
  refine ⟨?_, ?_⟩
  · rw [electricPart_def, errataRegTwoForm_def, map_add, hodgeStarTwo_basis_zero_one, map_neg,
      interiorProd_wedgeOne, interiorProd_wedgeOne]
    simp only [minkowskiBilin_basis]
    norm_num
  · rw [magneticPart_def, errataRegTwoForm_def, map_add, hodgeStarTwo_hodgeStarTwo,
      hodgeStarTwo_basis_zero_one, map_add, map_neg, map_neg, interiorProd_wedgeOne,
      interiorProd_wedgeOne]
    simp only [minkowskiBilin_basis]
    norm_num

/-! ## 2. Counterexamples to the Positive `B = +2 α β` / `tr(S × *S) = +4 α β` Claims -/

/-- Counterexample to Eq. (2.14) (line 276): on `errataRegTwoForm` with `α = 1`,
`β = 1`, `invariantB = -2 ≠ 2 = 2 α β`. -/
theorem errata_ab_bis_counterexample :
    invariantB errataRegTwoForm = -2 * (1 : ℝ) * 1 ∧
      invariantB errataRegTwoForm ≠ 2 * (1 : ℝ) * 1 := by
  rw [errataRegTwoForm_invariants.2]; norm_num

/-- Counterexample to Eq. (4.4) (line 435): `tr(S × *S) = -4 ≠ 4 = 4 α β`. -/
theorem errata_craw4_counterexample :
    trMulHodgeStar errataRegTwoForm = -4 * (1 : ℝ) * 1 ∧
      trMulHodgeStar errataRegTwoForm ≠ 4 * (1 : ℝ) * 1 := by
  have h := errataRegTwoForm_invariants.2
  rw [invariantB_def] at h
  refine ⟨by linarith, by linarith⟩

/-- Counterexample to Eq. (5.9) (line 611): `-(b * g) = c · d` holds while the
paper's `b * g = c · d` fails on `errataRegTwoForm` relative to `minkowskiBasis 0`. -/
theorem errata_minogin_S_invariant1_counterexample :
    let u := minkowskiBasis 0
    let c := -magneticPart u errataRegTwoForm
    let d := -electricPart u errataRegTwoForm
    (-((1 : ℝ) * 1)) = minkowskiBilin c d ∧ (1 : ℝ) * 1 ≠ minkowskiBilin c d := by
  dsimp only
  rw [errataRegTwoForm_parts.1, errataRegTwoForm_parts.2, neg_neg]
  simp only [map_neg, minkowskiBilin_basis]
  norm_num

/-- Counterexample to the Section 3 unnumbered display (line 386, `tr(S × *S) = 4 Ω₁ Ω₂`) on a
Type (i) Dirac spinor `weylWitnessI`. -/
theorem errata_spinor_trMulHodgeStar_counterexample :
    trMulHodgeStar (spinTwoForm weylGammaRep weylWitnessI) =
        -4 * scalarOmega1 weylGammaRep weylWitnessI *
          pseudoscalarOmega2 weylGammaRep weylWitnessI ∧
      trMulHodgeStar (spinTwoForm weylGammaRep weylWitnessI) ≠
        4 * scalarOmega1 weylGammaRep weylWitnessI *
          pseudoscalarOmega2 weylGammaRep weylWitnessI := by
  have hw :=
    (hasLounestoClass_typeI_iff weylGammaRep weylWitnessI).mp weylWitnessI_hasLounestoClass
  have htr := trMulHodgeStar_spinTwoForm weylGammaRep weylWitnessI
  refine ⟨htr, ?_⟩
  intro hpos
  have hmul : 8 * (scalarOmega1 weylGammaRep weylWitnessI *
      pseudoscalarOmega2 weylGammaRep weylWitnessI) = 0 := by linarith
  have hprod : scalarOmega1 weylGammaRep weylWitnessI *
      pseudoscalarOmega2 weylGammaRep weylWitnessI = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hprod with hβ | hα
  · exact hw.2.2 hβ
  · exact hw.2.1 hα

/-! ## 3. Counterexamples to the Omitted `-` on `β`/`b` in Dual 3+1 & Minogin Equations -/

/-- Counterexample to literal Eq. (3.4) (line 355): on `errataRegTwoForm`
(`i(l) *S = 1 • l`), both `β l⁰ = l⃗ · h⃗` and `β l⃗ = l⁰ h⃗ - l⃗ × e⃗` fail, while their repaired
`-β` versions hold. -/
theorem errata_eleS_dual_counterexample :
    let u := minkowskiBasis 0
    let e := electricPart u errataRegTwoForm
    let h := magneticPart u errataRegTwoForm
    interiorProd errataNullL (hodgeStarTwo errataRegTwoForm) = (1 : ℝ) • errataNullL ∧
      (1 : ℝ) * observerTime u errataNullL ≠ minkowskiBilin (observerSpace u errataNullL) h ∧
      (1 : ℝ) • observerSpace u errataNullL ≠
        observerTime u errataNullL • h - observerCross u (observerSpace u errataNullL) e := by
  have ⟨hl, _, hln⟩ := errataNull_bilin
  have hlstar : interiorProd errataNullL (hodgeStarTwo errataRegTwoForm) =
      (1 : ℝ) • errataNullL := by
    rw [errataRegTwoForm_eq_canonical]
    exact regular_form_hodgeStar_interiorProd_left hl hln 1 1
  have hrep := (interiorProd_hodgeStarTwo_smul_iff_threeOne isTimelikeUnit_basis_zero
    errataRegTwoForm errataNullL 1).mp hlstar
  have ht : observerTime (minkowskiBasis 0) errataNullL = 1 / √2 := by
    rw [errataNullL_def, observerTime_basis_zero]
    simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hsp : observerSpace (minkowskiBasis 0) errataNullL = (1 / √2 : ℝ) • minkowskiBasis 1 := by
    rw [errataNullL_def, observerSpace_basis_zero]
    ext <;> simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  refine ⟨hlstar, ?_, ?_⟩
  · intro heq
    have hneg : -(observerTime (minkowskiBasis 0) errataNullL) =
        observerTime (minkowskiBasis 0) errataNullL := by linarith [hrep.1]
    linarith
  · intro heq
    have hr : (-1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL =
        (1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL := by rw [hrep.2, heq]
    have hzero : (2 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL = 0 := by
      calc (2 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL
          = (1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL -
              (-1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullL := by module
        _ = 0 := by rw [hr, sub_self]
    have hsp0 : observerSpace (minkowskiBasis 0) errataNullL = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hsp] at hsp0
    have hbad := congrArg (fun x : MinkowskiVec ↦ x.2 0) hsp0
    simp [minkowskiBasis_one] at hbad

/-- Counterexample to literal Eq. (3.5) (line 358): on `errataRegTwoForm`
(`i(n) *S = (-1) • n`), both `β n⁰ = -n⃗ · h⃗` and `β n⃗ = -n⁰ h⃗ + n⃗ × e⃗` fail, while their
repaired `-β` versions hold. -/
theorem errata_eneS_dual_counterexample :
    let u := minkowskiBasis 0
    let e := electricPart u errataRegTwoForm
    let h := magneticPart u errataRegTwoForm
    interiorProd errataNullN (hodgeStarTwo errataRegTwoForm) = (-1 : ℝ) • errataNullN ∧
      (1 : ℝ) * observerTime u errataNullN ≠ -minkowskiBilin (observerSpace u errataNullN) h ∧
      (1 : ℝ) • observerSpace u errataNullN ≠
        -(observerTime u errataNullN • h) + observerCross u (observerSpace u errataNullN) e := by
  have ⟨_, hn, hln⟩ := errataNull_bilin
  have hnstar : interiorProd errataNullN (hodgeStarTwo errataRegTwoForm) =
      (-1 : ℝ) • errataNullN := by
    rw [errataRegTwoForm_eq_canonical]
    exact regular_form_hodgeStar_interiorProd_right hn hln 1 1
  have hrep := (interiorProd_hodgeStarTwo_neg_smul_iff_threeOne isTimelikeUnit_basis_zero
    errataRegTwoForm errataNullN 1).mp hnstar
  have ht : observerTime (minkowskiBasis 0) errataNullN = 1 / √2 := by
    rw [errataNullN_def, observerTime_basis_zero]
    simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hsp : observerSpace (minkowskiBasis 0) errataNullN =
      (-(1 / √2 : ℝ)) • minkowskiBasis 1 := by
    rw [errataNullN_def, observerSpace_basis_zero]
    ext <;> simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hpos : (0 : ℝ) < 1 / √2 := by positivity
  refine ⟨hnstar, ?_, ?_⟩
  · intro heq
    have hneg : -(observerTime (minkowskiBasis 0) errataNullN) =
        observerTime (minkowskiBasis 0) errataNullN := by linarith [hrep.1]
    linarith
  · intro heq
    have hr : (-1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN =
        (1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN := by rw [hrep.2, heq]
    have hzero : (2 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN = 0 := by
      calc (2 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN
          = (1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN -
              (-1 : ℝ) • observerSpace (minkowskiBasis 0) errataNullN := by module
        _ = 0 := by rw [hr, sub_self]
    have hsp0 : observerSpace (minkowskiBasis 0) errataNullN = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hsp] at hsp0
    have hbad := congrArg (fun x : MinkowskiVec ↦ x.2 0) hsp0
    simp [minkowskiBasis_one] at hbad

private lemma two_div_sqrt_two : (1 / √2 : ℝ) * 2 = √2 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)]
  exact hsq.symm

private lemma errataBoostJ_eq :
    boostCurrentJ 1 1 1 errataNullL errataNullN =
      (√2 * Real.cosh 1) • minkowskiBasis 0 + (√2 * Real.sinh 1) • minkowskiBasis 1 := by
  have hc1 : √((1 ^ 2 + 1 ^ 2 : ℝ) / 2) = 1 := by norm_num
  rw [boostCurrentJ_eq_cosh_sinh, boostCurrentJ_def, boostCurrentK_def, hc1, one_smul, one_smul]
  simp only [neg_zero, Real.exp_zero, one_smul, errataNullL_def, errataNullN_def]
  calc Real.cosh 1 • ((1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1) +
          (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1)) +
        Real.sinh 1 • ((1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1) -
          (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1))
      = (Real.cosh 1 * ((1 / √2 : ℝ) * 2)) • minkowskiBasis 0 +
          (Real.sinh 1 * ((1 / √2 : ℝ) * 2)) • minkowskiBasis 1 := by module
    _ = (√2 * Real.cosh 1) • minkowskiBasis 0 + (√2 * Real.sinh 1) • minkowskiBasis 1 := by
        rw [two_div_sqrt_two]; module

private lemma errataBoostK_eq :
    boostCurrentK 1 1 1 errataNullL errataNullN =
      (√2 * Real.sinh 1) • minkowskiBasis 0 + (√2 * Real.cosh 1) • minkowskiBasis 1 := by
  have hc1 : √((1 ^ 2 + 1 ^ 2 : ℝ) / 2) = 1 := by norm_num
  rw [boostCurrentK_eq_sinh_cosh, boostCurrentJ_def, boostCurrentK_def, hc1, one_smul, one_smul]
  simp only [neg_zero, Real.exp_zero, one_smul, errataNullL_def, errataNullN_def]
  calc Real.sinh 1 • ((1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1) +
          (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1)) +
        Real.cosh 1 • ((1 / √2 : ℝ) • (minkowskiBasis 0 + minkowskiBasis 1) -
          (1 / √2 : ℝ) • (minkowskiBasis 0 - minkowskiBasis 1))
      = (Real.sinh 1 * ((1 / √2 : ℝ) * 2)) • minkowskiBasis 0 +
          (Real.cosh 1 * ((1 / √2 : ℝ) * 2)) • minkowskiBasis 1 := by module
    _ = (√2 * Real.sinh 1) • minkowskiBasis 0 + (√2 * Real.cosh 1) • minkowskiBasis 1 := by
        rw [two_div_sqrt_two]; module

private lemma sinh_one_pos : 0 < Real.sinh 1 := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Simultaneous counterexamples to all four positive-`β` relative Fierz equations
(Eqs. (4.13)–(4.14) and (4.17)–(4.18), lines 524–533)
on `(errataRegTwoForm, J₁, K₁)` at `ξ = 1`. -/
theorem errata_relative_beta_counterexamples :
    let u := minkowskiBasis 0
    let e := electricPart u errataRegTwoForm
    let h := magneticPart u errataRegTwoForm
    let J := boostCurrentJ 1 1 1 errataNullL errataNullN
    let K := boostCurrentK 1 1 1 errataNullL errataNullN
    SatisfiesCrawfordFierz errataRegTwoForm J K 1 1 ∧
      SatisfiesMinogin21 u errataRegTwoForm J K 1 1 ∧
      (1 : ℝ) * observerTime u J ≠ minkowskiBilin (observerSpace u K) h ∧
      (1 : ℝ) * observerTime u K ≠ minkowskiBilin (observerSpace u J) h ∧
      (1 : ℝ) • observerSpace u J ≠
        observerTime u K • h - observerCross u (observerSpace u K) e ∧
      (1 : ℝ) • observerSpace u K ≠
        observerTime u J • h - observerCross u (observerSpace u J) e := by
  have ⟨hl, hn, hln⟩ := errataNull_bilin
  have hCraw : SatisfiesCrawfordFierz errataRegTwoForm
      (boostCurrentJ 1 1 1 errataNullL errataNullN)
      (boostCurrentK 1 1 1 errataNullL errataNullN) 1 1 := by
    rw [errataRegTwoForm_eq_canonical]
    exact boostCurrent_crawford 1 1 1 hl hn hln
  have hPauli : SatisfiesPauliIdentities
      (boostCurrentJ 1 1 1 errataNullL errataNullN)
      (boostCurrentK 1 1 1 errataNullL errataNullN) 1 1 :=
    boostCurrent_pauli 1 1 1 hl hn hln
  have hMin := satisfiesCrawfordFierz_implies_minogin21 isTimelikeUnit_basis_zero hCraw hPauli
  have hRel := ((satisfiesMinogin21_iff_relative_and_invariants isTimelikeUnit_basis_zero
    errataRegTwoForm _ _ 1 1).mp hMin).2.2
  rw [satisfiesRelativeFierz16_def] at hRel
  rcases hRel with ⟨_, _, h3, h4, _, _, h7, h8⟩
  have htJ : observerTime (minkowskiBasis 0) (boostCurrentJ 1 1 1 errataNullL errataNullN) =
      √2 * Real.cosh 1 := by
    rw [errataBoostJ_eq, observerTime_basis_zero]; simp [minkowskiBasis_zero, minkowskiBasis_one]
  have htK : observerTime (minkowskiBasis 0) (boostCurrentK 1 1 1 errataNullL errataNullN) =
      √2 * Real.sinh 1 := by
    rw [errataBoostK_eq, observerTime_basis_zero]; simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hspJ : observerSpace (minkowskiBasis 0) (boostCurrentJ 1 1 1 errataNullL errataNullN) =
      (√2 * Real.sinh 1) • minkowskiBasis 1 := by
    rw [errataBoostJ_eq, observerSpace_basis_zero]
    ext <;> simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hspK : observerSpace (minkowskiBasis 0) (boostCurrentK 1 1 1 errataNullL errataNullN) =
      (√2 * Real.cosh 1) • minkowskiBasis 1 := by
    rw [errataBoostK_eq, observerSpace_basis_zero]
    ext <;> simp [minkowskiBasis_zero, minkowskiBasis_one]
  have hcosh_pos : 0 < √2 * Real.cosh 1 := mul_pos (by positivity) (Real.cosh_pos 1)
  have hsinh_pos : 0 < √2 * Real.sinh 1 := mul_pos (by positivity) sinh_one_pos
  refine ⟨hCraw, hMin, ?_, ?_, ?_, ?_⟩
  · intro heq; linarith [h3, htJ]
  · intro heq; linarith [h4, htK]
  · intro heq
    have hr : (-1 : ℝ) • observerSpace (minkowskiBasis 0)
        (boostCurrentJ 1 1 1 errataNullL errataNullN) =
        (1 : ℝ) • observerSpace (minkowskiBasis 0)
          (boostCurrentJ 1 1 1 errataNullL errataNullN) := by rw [h7, heq]
    have h2 : (2 : ℝ) • observerSpace (minkowskiBasis 0)
        (boostCurrentJ 1 1 1 errataNullL errataNullN) = 0 := by
      calc (2 : ℝ) • observerSpace (minkowskiBasis 0) _
          = (1 : ℝ) • observerSpace (minkowskiBasis 0) _ -
              (-1 : ℝ) • observerSpace (minkowskiBasis 0) _ := by module
        _ = 0 := by rw [hr, sub_self]
    have hsp0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hspJ] at hsp0
    have hbad := congrArg (fun x : MinkowskiVec ↦ x.2 0) hsp0
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, minkowskiBasis_one,
      Pi.single_eq_same, mul_one] at hbad
    exact hsinh_pos.ne' hbad
  · intro heq
    have hr : (-1 : ℝ) • observerSpace (minkowskiBasis 0)
        (boostCurrentK 1 1 1 errataNullL errataNullN) =
        (1 : ℝ) • observerSpace (minkowskiBasis 0)
          (boostCurrentK 1 1 1 errataNullL errataNullN) := by rw [h8, heq]
    have h2 : (2 : ℝ) • observerSpace (minkowskiBasis 0)
        (boostCurrentK 1 1 1 errataNullL errataNullN) = 0 := by
      calc (2 : ℝ) • observerSpace (minkowskiBasis 0) _
          = (1 : ℝ) • observerSpace (minkowskiBasis 0) _ -
              (-1 : ℝ) • observerSpace (minkowskiBasis 0) _ := by module
        _ = 0 := by rw [hr, sub_self]
    have hsp0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hspK] at hsp0
    have hbad := congrArg (fun x : MinkowskiVec ↦ x.2 0) hsp0
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, minkowskiBasis_one,
      Pi.single_eq_same, mul_one] at hbad
    exact hcosh_pos.ne' hbad

/-- Direct Euclidean `Fin 3 → ℝ` counterexample showing Minogin's literal positive-`b` equations
Eqs. (5.13)–(5.14) and (5.17)–(5.18) (lines 626–641)
all fail on the `(errataRegTwoForm, J₁, K₁)` observables. -/
theorem errata_minogin_b_counterexamples :
    let u := minkowskiBasis 0
    let c := -(magneticPart u errataRegTwoForm).2
    let d := -(electricPart u errataRegTwoForm).2
    let J := boostCurrentJ 1 1 1 errataNullL errataNullN
    let K := boostCurrentK 1 1 1 errataNullL errataNullN
    (1 : ℝ) * J.1 ≠ -(K.2 ⬝ᵥ c) ∧
      (1 : ℝ) * K.1 ≠ -(J.2 ⬝ᵥ c) ∧
      (1 : ℝ) • J.2 ≠ -(K.1 • c) + (K.2 ⨯₃ d) ∧
      (1 : ℝ) • K.2 ≠ -(J.1 • c) + (J.2 ⨯₃ d) := by
  dsimp only
  rw [errataBoostJ_eq, errataBoostK_eq, errataRegTwoForm_parts.1, errataRegTwoForm_parts.2]
  have hcosh_pos : 0 < √2 * Real.cosh 1 := mul_pos (by positivity) (Real.cosh_pos 1)
  have hsinh_pos : 0 < √2 * Real.sinh 1 := mul_pos (by positivity) sinh_one_pos
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    minkowskiBasis_zero, minkowskiBasis_one, mul_one, mul_zero, add_zero, neg_neg,
    Prod.snd_neg, Pi.neg_apply, dotProduct, Fin.sum_univ_three,
    Pi.single_apply, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp; linarith
  · simp; linarith
  · intro heq
    have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) heq
    simp [cross_apply] at h0
    linarith
  · intro heq
    have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) heq
    simp [cross_apply] at h0
    linarith

/-! ## 4. Footnote 5 `+ J_μ γ^μ` Counterexample -/

/-- Counterexample to Footnote 5 (line 381): on `weylBasisSpinor`, using
`+ ∑ μ, J_μ γ^μ` instead of `- ∑ μ, J_μ γ^μ` fails to equal `spinorOuterProd`. -/
theorem errata_footnote5_plus_gamma_counterexample :
    spinorOuterProd weylGammaRep weylBasisSpinor ≠
      (scalarOmega1 weylGammaRep weylBasisSpinor : ℂ) • (1 : DiracMatrix) +
        ∑ μ : Fin 4,
          ((minkowskiBilin (vectorCurrent weylGammaRep weylBasisSpinor)
            (minkowskiBasis μ) : ℝ) : ℂ) • weylGammaRep.gamma μ +
        (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((minkowskiBilin.exteriorPower 2 (spinTwoForm weylGammaRep weylBasisSpinor)
            (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) : ℝ) : ℂ) •
            (weylGammaRep.gamma μ * weylGammaRep.gamma ν) +
        ∑ μ : Fin 4,
          ((minkowskiBilin (axialCurrent weylGammaRep weylBasisSpinor)
            (minkowskiBasis μ) : ℝ) : ℂ) • (weylGammaRep.gamma μ * gamma5 weylGammaRep) -
        (Complex.I * (pseudoscalarOmega2 weylGammaRep weylBasisSpinor : ℂ)) •
          gamma5 weylGammaRep := by
  intro heq
  let S0 : DiracMatrix := (scalarOmega1 weylGammaRep weylBasisSpinor : ℂ) • (1 : DiracMatrix)
  let V : DiracMatrix := ∑ μ : Fin 4,
    ((minkowskiBilin (vectorCurrent weylGammaRep weylBasisSpinor)
      (minkowskiBasis μ) : ℝ) : ℂ) • weylGammaRep.gamma μ
  let B : DiracMatrix := (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4,
    ((minkowskiBilin.exteriorPower 2 (spinTwoForm weylGammaRep weylBasisSpinor)
      (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) : ℝ) : ℂ) •
      (weylGammaRep.gamma μ * weylGammaRep.gamma ν)
  let A : DiracMatrix := ∑ μ : Fin 4,
    ((minkowskiBilin (axialCurrent weylGammaRep weylBasisSpinor)
      (minkowskiBasis μ) : ℝ) : ℂ) • (weylGammaRep.gamma μ * gamma5 weylGammaRep)
  let P : DiracMatrix :=
    (Complex.I * (pseudoscalarOmega2 weylGammaRep weylBasisSpinor : ℂ)) • gamma5 weylGammaRep
  have h1 : (spinorOuterProd weylGammaRep weylBasisSpinor * weylGammaRep.gamma 0).trace =
      ((S0 + V + B + A - P) * weylGammaRep.gamma 0).trace :=
    congrArg (fun M : DiracMatrix ↦ (M * weylGammaRep.gamma 0).trace) heq
  have h2 : (spinorOuterProd weylGammaRep weylBasisSpinor * weylGammaRep.gamma 0).trace =
      ((S0 - V + B + A - P) * weylGammaRep.gamma 0).trace :=
    congrArg (fun M : DiracMatrix ↦ (M * weylGammaRep.gamma 0).trace)
      (spinorOuterProd_eq weylGammaRep weylBasisSpinor)
  have hsub := h1.symm.trans h2
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub] at hsub
  have h2V : (2 : ℂ) * (V * weylGammaRep.gamma 0).trace = 0 := by linear_combination hsub
  have hV : (V * weylGammaRep.gamma 0).trace = 0 :=
    (mul_eq_zero.mp h2V).resolve_left (by norm_num)
  have hVsum : (V * weylGammaRep.gamma 0).trace = ∑ μ : Fin 4,
      ((minkowskiBilin (vectorCurrent weylGammaRep weylBasisSpinor)
        (minkowskiBasis μ) : ℝ) : ℂ) *
        (weylGammaRep.gamma μ * weylGammaRep.gamma 0).trace := by
    dsimp only [V]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [hVsum] at hV
  simp only [trace_gamma_mul_gamma, vectorCurrent_weylBasisSpinor, map_add, LinearMap.add_apply,
    minkowskiBilin_basis, Fin.sum_univ_four] at hV
  norm_num at hV

/-! ## 5. Duality Rotation Eq. (6.3) and Singular `(b2)` Cross-Ref Counterexamples -/

/-- Counterexamples to Eq. (6.3) (line 702): at `θ = π / 4`, both
`Ã = A cos(2θ) - B sin(2θ)` (tested on `errataRegTwoForm`) and
`B̃ = A sin(2θ) + B cos(2θ)` (tested on `e₀ ∧ e₁`) fail. -/
theorem errata_dualityRotate_AB_counterexample :
    invariantA (dualityRotate (Real.pi / 4) errataRegTwoForm) ≠
        invariantA errataRegTwoForm * Real.cos (2 * (Real.pi / 4)) -
          invariantB errataRegTwoForm * Real.sin (2 * (Real.pi / 4)) ∧
      invariantB (dualityRotate (Real.pi / 4) (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) ≠
        invariantA (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) *
            Real.sin (2 * (Real.pi / 4)) +
          invariantB (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) *
            Real.cos (2 * (Real.pi / 4)) := by
  have h2pi : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hA1 : invariantA (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) = 1 := by
    rw [invariantA_eq, wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, minkowskiBilin_basis]
    norm_num
  have hB1 : invariantB (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) = 0 := by
    rw [invariantB_eq, hodgeStarTwo_basis_zero_one, map_neg, neg_neg,
      wedgeOne_apply, wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, minkowskiBilin_basis]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [invariantA_dualityRotate, errataRegTwoForm_invariants.1, errataRegTwoForm_invariants.2,
      h2pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · rw [invariantB_dualityRotate, hA1, hB1, h2pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- Counterexamples to `main.tex:551` (item `(b2)`): Eq. (4.14) (`-β k⁰ = j⃗ · h⃗`) and
Eq. (4.18) (`-β k⃗ = j⁰ h⃗ - j⃗ × e⃗`) with `(k⁰, k⃗) = 0` and `(j⁰, j⃗) ↦ (l⁰, l⃗)` yield
Eq. (3.7) (`i(l) *S = 0`) rather than Eq. (3.6) (`i(l) S = 0`),
and setting `α = 0` alone leaves `-β (k⁰, k⃗)` unvanished. On `S₁ = *(e₀ ∧ e₁)` (whose true
invariants are `eigenAlpha S₁ = 0`, `eigenBeta S₁ = 1`) and null `l = e₀ + e₁`, `i(l) S₁ = 0`
holds while Eqs. (4.14)/(4.18) fail both at `k = 0` and at `k = 2 • e₀`;
conversely on `S₂ = e₀ ∧ e₁`, Eqs. (4.14)/(4.18) at `k = 0` hold while
`i(l) S₂ ≠ 0`. -/
theorem errata_singular_b2_crossref_counterexample :
    let u := minkowskiBasis 0
    let S₁ := hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))
    let S₂ := wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)
    let l := minkowskiBasis 0 + minkowskiBasis 1
    let k := (2 : ℝ) • minkowskiBasis 0
    minkowskiBilin l l = 0 ∧
      (eigenAlpha S₁ = 0 ∧ eigenBeta S₁ = 1) ∧
      interiorProd l S₁ = 0 ∧
      ¬ (-(eigenBeta S₁) * observerTime u (0 : MinkowskiVec) =
          minkowskiBilin (observerSpace u l) (magneticPart u S₁) ∧
        -(eigenBeta S₁) • observerSpace u (0 : MinkowskiVec) =
          observerTime u l • magneticPart u S₁ -
            observerCross u (observerSpace u l) (electricPart u S₁)) ∧
      (-(eigenBeta S₂) * observerTime u (0 : MinkowskiVec) =
          minkowskiBilin (observerSpace u l) (magneticPart u S₂) ∧
        -(eigenBeta S₂) • observerSpace u (0 : MinkowskiVec) =
          observerTime u l • magneticPart u S₂ -
            observerCross u (observerSpace u l) (electricPart u S₂)) ∧
      interiorProd l S₂ ≠ 0 ∧
      ¬ (-(eigenBeta S₁) * observerTime u k =
          minkowskiBilin (observerSpace u l) (magneticPart u S₁) ∧
        -(eigenBeta S₁) • observerSpace u k =
          observerTime u l • magneticPart u S₁ -
            observerCross u (observerSpace u l) (electricPart u S₁)) := by
  dsimp only
  have hll : minkowskiBilin (minkowskiBasis 0 + minkowskiBasis 1)
      (minkowskiBasis 0 + minkowskiBasis 1) = 0 := by
    simp only [map_add, LinearMap.add_apply, minkowskiBilin_basis]
    norm_num
  have he2 : electricPart (minkowskiBasis 0) (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) =
      minkowskiBasis 1 := by
    rw [electricPart_def, interiorProd_wedgeOne]
    simp only [minkowskiBilin_basis]
    norm_num
  have hh2 : magneticPart (minkowskiBasis 0) (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1)) =
      0 := by
    rw [magneticPart_def, hodgeStarTwo_basis_zero_one, map_neg, neg_neg, interiorProd_wedgeOne]
    simp only [minkowskiBilin_basis]
    norm_num
  have he1 : electricPart (minkowskiBasis 0)
      (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = 0 := by
    rw [electricPart_hodgeStarTwo, hh2]
  have hh1 : magneticPart (minkowskiBasis 0)
      (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = -minkowskiBasis 1 := by
    rw [magneticPart_hodgeStarTwo, he2]
  have hA1 : invariantA (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = -1 := by
    rw [invariantA_eq_electric_sub_magnetic isTimelikeUnit_basis_zero, he1, hh1]
    simp only [map_zero, map_neg, LinearMap.neg_apply, neg_neg, minkowskiBilin_basis]
    norm_num
  have hB1 : invariantB (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = 0 := by
    rw [invariantB_eq_two_dot_electric_magnetic isTimelikeUnit_basis_zero, he1, hh1]
    simp only [map_zero, LinearMap.zero_apply, mul_zero]
  have hα1 : eigenAlpha (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = 0 := by
    rw [eigenAlpha_def, eigenModAlpha_def, hA1, hB1]
    norm_num
  have hβ1 : eigenBeta (hodgeStarTwo (wedgeOne (minkowskiBasis 0) (minkowskiBasis 1))) = 1 := by
    rw [eigenBeta_def, eigenModBeta_def, hA1, hB1]
    norm_num
  have ht0 : observerTime (minkowskiBasis 0) (0 : MinkowskiVec) = 0 := by
    rw [observerTime_def, map_zero, LinearMap.zero_apply, neg_zero]
  have hsp0 : observerSpace (minkowskiBasis 0) (0 : MinkowskiVec) = 0 := by
    rw [observerSpace_def, ht0, zero_smul, sub_zero]
  have htl : observerTime (minkowskiBasis 0) (minkowskiBasis 0 + minkowskiBasis 1) = 1 := by
    rw [observerTime_def, map_add, LinearMap.add_apply]
    simp only [minkowskiBilin_basis]
    norm_num
  have hspl : observerSpace (minkowskiBasis 0) (minkowskiBasis 0 + minkowskiBasis 1) =
      minkowskiBasis 1 := by
    rw [observerSpace_basis_zero]
    ext <;> simp [minkowskiBasis_zero, minkowskiBasis_one]
  have htk : observerTime (minkowskiBasis 0) ((2 : ℝ) • minkowskiBasis 0) = 2 := by
    rw [observerTime_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [minkowskiBilin_basis]
    norm_num
  refine ⟨hll, ⟨hα1, hβ1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interiorProd_eq_zero_iff_threeOne isTimelikeUnit_basis_zero, he1, hh1, hspl, htl]
    simp only [map_zero, map_neg, smul_zero, observerCross_self, neg_zero, add_zero, and_self]
  · intro ⟨h, _⟩
    rw [hβ1, ht0, hspl, hh1] at h
    simp only [map_neg, minkowskiBilin_basis] at h
    norm_num at h
  · rw [ht0, hsp0, hh2, he2, hspl, htl]
    simp only [mul_zero, map_zero, smul_zero, observerCross_self, sub_zero, and_self]
  · intro hl2
    have h0 := (interiorProd_eq_zero_iff_threeOne isTimelikeUnit_basis_zero _ _).mp hl2 |>.1
    rw [hspl, he2] at h0
    simp only [minkowskiBilin_basis] at h0
    norm_num at h0
  · intro ⟨h, _⟩
    rw [hβ1, htk, hspl, hh1] at h
    simp only [map_neg, minkowskiBilin_basis] at h
    norm_num at h

end Papers.arxiv_2206_00639
