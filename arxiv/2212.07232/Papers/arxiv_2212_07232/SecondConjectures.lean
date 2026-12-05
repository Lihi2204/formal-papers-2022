module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07232.SecondTFraction
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Open Conjectures, Equivalences, Open Problem 4.4, and Appendix A `x = 1`, `y = 1`

This module formalizes the remaining statements of Section 4 (`§4.1`) and Appendix A of Deb and
Sokal (`arXiv:2212.07232v1`) under standard Lean axioms:

* **Conjecture 4.1** (, L4302--4327): `secondTFracConjecture`.
* **Conjecture 4.1'** (L4442--4457) and equivalence `secondTFracConjecture_iff_equidist`.
* **Open Problem 4.4** (, L4543--4560): `openProblemQuadAlpha1`,
  `openProblemQuadAlpha2`, `openProblemDpermSFrac1`, `openProblemDpermSFrac2`, and the all-`1`
  evaluations `card_dperm_sFraction_eq_openProblemQuad1`,
  `card_dperm_sFraction_eq_openProblemQuad2`.
* **Conjecture 4.1''** (L4613--4637), unconditional `secondTildeHatPoly_tFraction` (L4649--4653),
  and equivalence `secondTFracConjecture_iff_tilde`.
* **Conjecture 4.5** (, L4848--4867) and implication
  `secondTFracConjecture_imp_dcycle`.
* **Appendix A (`x = +1` and `y = +1`, L12157--12186)**: `xylamXOneAlpha`, `xylamXOneDelta`,
  `xylamXOneBeta`, `xylamXOneGamma`, `xylamPoly_x_one_tFraction`, `xylamPoly_x_one_jFraction`,
  `xylamYOneAlpha`, `xylamYOneDelta`, `xylamYOneBeta`, `xylamYOneGamma`,
  `xylamPoly_y_one_tFraction`, and `xylamPoly_y_one_jFraction`.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv PowerSeries

public section

private theorem ite_two_mul_add_one {α : Type*} {a b c : α} (k : ℕ) :
    (if 2 * k + 1 = 0 then a else if Odd (2 * k + 1) then b else c) = b := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho]

private theorem ite_two_mul_add_two {α : Type*} {a b c : α} (k : ℕ) :
    (if 2 * k + 2 = 0 then a else if Odd (2 * k + 2) then b else c) = c := by
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno]

/-! ### Conjecture 4.1 and Conjecture 4.1' (Equidistribution) -/

section Conjecture41

universe u

/-- **Conjecture 4.1** (, §4.1, L4302--4327): conjectured second
T-fraction for `secondConjPoly` specialized to `v₁ = y₁`. -/
def secondTFracConjecture : Prop :=
  ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ zₑ zₒ lam : R),
    PowerSeries.mk (secondConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ wₑ wₒ zₑ zₒ lam) =
      tFraction (secondAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ lam) (secondDelta zₑ zₒ lam)

theorem secondTFracConjecture_def : secondTFracConjecture.{u} =
    ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ zₑ zₒ lam : R),
      PowerSeries.mk (secondConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ wₑ wₒ zₑ zₒ lam) =
        tFraction (secondAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ lam) (secondDelta zₑ zₒ lam) := by
  rfl

/-- **Conjecture 4.1'** (§4.1, L4442--4457): equidistribution formulation of
`secondTFracConjecture`, asserting for every `n` a bijection `ψ : DPerm n ≃ DPerm n` equating the
unprimed and primed 12-tuples of permutation statistics. -/
def secondEquidistConjecture : Prop :=
  ∀ n : ℕ, ∃ ψ : DPerm n ≃ DPerm n, ∀ σ : DPerm n,
    eareccpeak (ψ σ).1 = eareccpeak σ.1 ∧
    eareccdfall (ψ σ).1 = eareccdfall σ.1 ∧
    cval (ψ σ).1 = cval σ.1 ∧
    ereccdrise (ψ σ).1 = ereccdrise' σ.1 ∧
    nrcpeak (ψ σ).1 = nrcpeak σ.1 ∧
    nrcdfall (ψ σ).1 = nrcdfall σ.1 ∧
    nrcdrise (ψ σ).1 = nrcdrise' σ.1 ∧
    evennrfix (ψ σ).1 = evennrfix σ.1 ∧
    oddnrfix (ψ σ).1 = oddnrfix σ.1 ∧
    evenrar (ψ σ).1 = evenrar σ.1 ∧
    oddrar (ψ σ).1 = oddrar σ.1 ∧
    cycCount (ψ σ).1 = cycCount σ.1

theorem secondEquidistConjecture_def : secondEquidistConjecture =
    ∀ n : ℕ, ∃ ψ : DPerm n ≃ DPerm n, ∀ σ : DPerm n,
      eareccpeak (ψ σ).1 = eareccpeak σ.1 ∧
      eareccdfall (ψ σ).1 = eareccdfall σ.1 ∧
      cval (ψ σ).1 = cval σ.1 ∧
      ereccdrise (ψ σ).1 = ereccdrise' σ.1 ∧
      nrcpeak (ψ σ).1 = nrcpeak σ.1 ∧
      nrcdfall (ψ σ).1 = nrcdfall σ.1 ∧
      nrcdrise (ψ σ).1 = nrcdrise' σ.1 ∧
      evennrfix (ψ σ).1 = evennrfix σ.1 ∧
      oddnrfix (ψ σ).1 = oddnrfix σ.1 ∧
      evenrar (ψ σ).1 = evenrar σ.1 ∧
      oddrar (ψ σ).1 = oddrar σ.1 ∧
      cycCount (ψ σ).1 = cycCount σ.1 := by
  rfl

private noncomputable def fin12Monom (t : Fin 12 → ℕ) : MvPolynomial (Fin 12) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t) 1

private theorem fin12Monom_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) :
    fin12Monom ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] =
      MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1 * MvPolynomial.X 2 ^ a2 *
      MvPolynomial.X 3 ^ a3 * MvPolynomial.X 4 ^ a4 * MvPolynomial.X 5 ^ a5 *
      MvPolynomial.X 6 ^ a6 * MvPolynomial.X 7 ^ a7 * MvPolynomial.X 8 ^ a8 *
      MvPolynomial.X 9 ^ a9 * MvPolynomial.X 10 ^ a10 * MvPolynomial.X 11 ^ a11 := by
  rw [fin12Monom, MvPolynomial.monomial_eq, map_one, one_mul]
  let g : Fin 12 → ℕ → MvPolynomial (Fin 12) ℤ := fun i k ↦ MvPolynomial.X i ^ k
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hev : (∏ i : Fin 12, g i
      (Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] i)) =
      ∏ i : Fin 12, g i (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rfl
  rw [hev]
  dsimp only [g]
  simp only [Fin.prod_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num; ring

private noncomputable def statTup1 {n : ℕ} (σ : DPerm n) : Fin 12 → ℕ :=
  ![eareccpeak σ.1, eareccdfall σ.1, cval σ.1, ereccdrise σ.1, nrcpeak σ.1, nrcdfall σ.1,
    nrcdrise σ.1, evennrfix σ.1, oddnrfix σ.1, evenrar σ.1, oddrar σ.1, cycCount σ.1]

private noncomputable def statTup2 {n : ℕ} (σ : DPerm n) : Fin 12 → ℕ :=
  ![eareccpeak σ.1, eareccdfall σ.1, cval σ.1, ereccdrise' σ.1, nrcpeak σ.1, nrcdfall σ.1,
    nrcdrise' σ.1, evennrfix σ.1, oddnrfix σ.1, evenrar σ.1, oddrar σ.1, cycCount σ.1]

/-- Equivalence between Conjecture 4.1 (`secondTFracConjecture`) and Conjecture 4.1'
(`secondEquidistConjecture`, §4.1, L4437--4457). -/
theorem secondTFracConjecture_iff_equidist :
    secondTFracConjecture.{u} ↔ secondEquidistConjecture := by
  constructor
  · intro hconj n
    let A := MvPolynomial (Fin 12) ℤ
    let up : A →+* ULift.{u} A := ULift.ringEquiv.symm.toRingHom
    let dn : ULift.{u} A →+* A := ULift.ringEquiv.toRingHom
    have hspec := congrArg (PowerSeries.map dn)
      (hconj (up (MvPolynomial.X 0)) (up (MvPolynomial.X 1)) (up (MvPolynomial.X 2))
        (up (MvPolynomial.X 3)) (up (MvPolynomial.X 4)) (up (MvPolynomial.X 5))
        (up (MvPolynomial.X 6)) (up (MvPolynomial.X 7)) (up (MvPolynomial.X 8))
        (up (MvPolynomial.X 9)) (up (MvPolynomial.X 10)) (up (MvPolynomial.X 11)))
    rw [map_tFraction] at hspec
    have hLHS : PowerSeries.map dn
        (PowerSeries.mk (secondConjPoly (up (MvPolynomial.X 0)) (up (MvPolynomial.X 1))
          (up (MvPolynomial.X 2)) (up (MvPolynomial.X 3)) (up (MvPolynomial.X 4))
          (up (MvPolynomial.X 5)) (up (MvPolynomial.X 2)) (up (MvPolynomial.X 6))
          (up (MvPolynomial.X 7)) (up (MvPolynomial.X 8)) (up (MvPolynomial.X 9))
          (up (MvPolynomial.X 10)) (up (MvPolynomial.X 11)))) =
        PowerSeries.mk (secondConjPoly (MvPolynomial.X 0) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
          (MvPolynomial.X 2) (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8)
          (MvPolynomial.X 9) (MvPolynomial.X 10) (MvPolynomial.X 11)) := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [coeff_map, coeff_mk, coeff_mk, secondConjPoly_def, secondConjPoly_def, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [map_mul, map_pow, up, dn, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
    have hRHS : tFraction (dn ∘ secondAlpha (up (MvPolynomial.X 0)) (up (MvPolynomial.X 1))
          (up (MvPolynomial.X 2)) (up (MvPolynomial.X 3)) (up (MvPolynomial.X 4))
          (up (MvPolynomial.X 5)) (up (MvPolynomial.X 6)) (up (MvPolynomial.X 7))
          (up (MvPolynomial.X 8)) (up (MvPolynomial.X 11)))
        (dn ∘ secondDelta (up (MvPolynomial.X 9)) (up (MvPolynomial.X 10))
          (up (MvPolynomial.X 11))) =
        tFraction (secondAlpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
            (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
            (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 11))
          (secondDelta (MvPolynomial.X 9) (MvPolynomial.X 10) (MvPolynomial.X 11)) := by
      refine tFraction_congr (fun k ↦ ?_) fun k ↦ ?_
      · dsimp only [Function.comp_apply]; rw [secondAlpha_def, secondAlpha_def]
        split_ifs <;> simp [up, dn]
      · dsimp only [Function.comp_apply]; rw [secondDelta_def, secondDelta_def]
        split_ifs <;> simp [up, dn]
    rw [hLHS, hRHS, ← secondPoly_tFraction] at hspec
    have hn := congrArg (coeff n) hspec
    rw [coeff_mk, coeff_mk, secondConjPoly_def, secondPoly_def] at hn
    have hsum1 : (∑ σ : DPerm n, MvPolynomial.X 0 ^ eareccpeak σ.1 *
          MvPolynomial.X 1 ^ eareccdfall σ.1 * MvPolynomial.X 2 ^ ereccval σ.1 *
          MvPolynomial.X 3 ^ ereccdrise σ.1 * MvPolynomial.X 4 ^ nrcpeak σ.1 *
          MvPolynomial.X 5 ^ nrcdfall σ.1 * MvPolynomial.X 2 ^ nrcval σ.1 *
          MvPolynomial.X 6 ^ nrcdrise σ.1 * MvPolynomial.X 7 ^ evennrfix σ.1 *
          MvPolynomial.X 8 ^ oddnrfix σ.1 * MvPolynomial.X 9 ^ evenrar σ.1 *
          MvPolynomial.X 10 ^ oddrar σ.1 * MvPolynomial.X 11 ^ cycCount σ.1) =
        ∑ σ : DPerm n, fin12Monom (statTup1 σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [statTup1, fin12Monom_eq, ← ereccval_add_nrcval_eq_cval, pow_add]; ring
    have hsum2 : (∑ σ : DPerm n, MvPolynomial.X 0 ^ eareccpeak σ.1 *
          MvPolynomial.X 1 ^ eareccdfall σ.1 * MvPolynomial.X 2 ^ ereccval σ.1 *
          MvPolynomial.X 3 ^ ereccdrise' σ.1 * MvPolynomial.X 4 ^ nrcpeak σ.1 *
          MvPolynomial.X 5 ^ nrcdfall σ.1 * MvPolynomial.X 2 ^ nrcval σ.1 *
          MvPolynomial.X 6 ^ nrcdrise' σ.1 * MvPolynomial.X 7 ^ evennrfix σ.1 *
          MvPolynomial.X 8 ^ oddnrfix σ.1 * MvPolynomial.X 9 ^ evenrar σ.1 *
          MvPolynomial.X 10 ^ oddrar σ.1 * MvPolynomial.X 11 ^ cycCount σ.1) =
        ∑ σ : DPerm n, fin12Monom (statTup2 σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [statTup2, fin12Monom_eq, ← ereccval_add_nrcval_eq_cval, pow_add]; ring
    rw [hsum1, hsum2] at hn
    have hcard : ∀ b : Fin 12 → ℕ,
        Fintype.card {σ : DPerm n // statTup1 σ = b} =
          Fintype.card {σ : DPerm n // statTup2 σ = b} := fun b ↦ by
      have hc := congrArg (fun p : MvPolynomial (Fin 12) ℤ ↦
        p.coeff (Finsupp.equivFunOnFinite.symm b)) hn
      simp only [MvPolynomial.coeff_sum, fin12Monom, MvPolynomial.coeff_monomial,
        Finsupp.equivFunOnFinite.symm.injective.eq_iff] at hc
      have hcnt : ∀ (f : DPerm n → (Fin 12 → ℕ)),
          (∑ σ : DPerm n, if f σ = b then (1 : ℤ) else 0) =
            (Fintype.card {σ : DPerm n // f σ = b} : ℤ) := fun f ↦ by
        rw [← Finset.sum_filter (p := fun σ : DPerm n ↦ f σ = b), Finset.sum_const,
          nsmul_eq_mul, mul_one, Fintype.card_subtype]
      rw [hcnt statTup1, hcnt statTup2] at hc
      exact Int.ofNat_inj.mp hc
    classical
    let e : ∀ b : Fin 12 → ℕ, {σ : DPerm n // statTup1 σ = b} ≃ {σ : DPerm n // statTup2 σ = b} :=
      fun b ↦ Fintype.equivOfCardEq (hcard b)
    let ψ : DPerm n ≃ DPerm n :=
      (Equiv.sigmaFiberEquiv statTup2).symm.trans
        ((Equiv.sigmaCongrRight fun b ↦ (e b).symm).trans (Equiv.sigmaFiberEquiv statTup1))
    refine ⟨ψ, fun σ ↦ ?_⟩
    have htup : statTup1 (ψ σ) = statTup2 σ := ((e (statTup2 σ)).symm ⟨σ, rfl⟩).2
    exact ⟨congrFun htup 0, congrFun htup 1, congrFun htup 2, congrFun htup 3,
      congrFun htup 4, congrFun htup 5, congrFun htup 6, congrFun htup 7,
      congrFun htup 8, congrFun htup 9, congrFun htup 10, congrFun htup 11⟩
  · intro heq R _ x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ zₑ zₒ lam
    rw [← secondPoly_tFraction x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ zₑ zₒ lam]
    ext n; rw [coeff_mk, coeff_mk, secondConjPoly_def, secondPoly_def]
    obtain ⟨ψ, hψ⟩ := heq n
    rw [← ψ.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hψ σ
    have hc : y₁ ^ ereccval (ψ σ).1 * y₁ ^ nrcval (ψ σ).1 =
        y₁ ^ ereccval σ.1 * y₁ ^ nrcval σ.1 := by
      rw [← pow_add, ← pow_add, ereccval_add_nrcval_eq_cval, ereccval_add_nrcval_eq_cval, h2]
    rw [h0, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    linear_combination (x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₂ ^ ereccdrise' σ.1 *
      u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₂ ^ nrcdrise' σ.1 *
      wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
      lam ^ cycCount σ.1) * hc

end Conjecture41

/-! ### Open Problem 4.4 (, L4543--4560) -/

section OpenProblem44

/-- First quadratic S-fraction coefficient sequence for **Open Problem 4.4**
(, §4.1.2, L4549--4552):
`α_{2k-1} = [x₁ + (k - 1) u₁] [x₂ + k u₂]`, `α_{2k} = [y₁ + (k - 1) v₁] [y₂ + k v₂]`. -/
def openProblemQuadAlpha1 {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then (x₁ + (k : R) * u₁) * (x₂ + ((k + 1 : ℕ) : R) * u₂)
    else (y₁ + (k : R) * v₁) * (y₂ + ((k + 1 : ℕ) : R) * v₂)

theorem openProblemQuadAlpha1_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (m : ℕ) :
    openProblemQuadAlpha1 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (x₁ + (k : R) * u₁) * (x₂ + ((k + 1 : ℕ) : R) * u₂)
        else (y₁ + (k : R) * v₁) * (y₂ + ((k + 1 : ℕ) : R) * v₂) := by rfl

@[simp]
theorem openProblemQuadAlpha1_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (k : ℕ) :
    openProblemQuadAlpha1 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ (2 * k + 1) =
      (x₁ + (k : R) * u₁) * (x₂ + ((k + 1 : ℕ) : R) * u₂) := by
  rw [openProblemQuadAlpha1_def]; dsimp only
  rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem openProblemQuadAlpha1_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (k : ℕ) :
    openProblemQuadAlpha1 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ (2 * k + 2) =
      (y₁ + (k : R) * v₁) * (y₂ + ((k + 1 : ℕ) : R) * v₂) := by
  rw [openProblemQuadAlpha1_def]; dsimp only
  rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]

/-- Second quadratic S-fraction coefficient sequence for **Open Problem 4.4**
(, §4.1.2, L4555--4558):
`α_{2k-1} = [x₁ + (k - 1) u₁] [x₂ + (k - 1) u₂ + w]`,
`α_{2k} = [y₁ + (k - 1) v₁] [y₂ + (k - 1) v₂ + w']`. -/
def openProblemQuadAlpha2 {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then (x₁ + (k : R) * u₁) * (x₂ + (k : R) * u₂ + w)
    else (y₁ + (k : R) * v₁) * (y₂ + (k : R) * v₂ + w')

theorem openProblemQuadAlpha2_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R) (m : ℕ) :
    openProblemQuadAlpha2 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (x₁ + (k : R) * u₁) * (x₂ + (k : R) * u₂ + w)
        else (y₁ + (k : R) * v₁) * (y₂ + (k : R) * v₂ + w') := by rfl

@[simp]
theorem openProblemQuadAlpha2_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R) (k : ℕ) :
    openProblemQuadAlpha2 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' (2 * k + 1) =
      (x₁ + (k : R) * u₁) * (x₂ + (k : R) * u₂ + w) := by
  rw [openProblemQuadAlpha2_def]; dsimp only
  rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem openProblemQuadAlpha2_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R) (k : ℕ) :
    openProblemQuadAlpha2 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' (2 * k + 2) =
      (y₁ + (k : R) * v₁) * (y₂ + (k : R) * v₂ + w') := by
  rw [openProblemQuadAlpha2_def]; dsimp only
  rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]

section
universe u

/-- **Open Problem 4.4, Form (4.10)** (, §4.1.2, L4543--4552):
existence of statistics on `DPerm n` realizing `openProblemQuadAlpha1`. -/
def openProblemDpermSFrac1 : Prop :=
  ∃ s₁ s₂ t₁ t₂ a₁ a₂ b₁ b₂ : ∀ {n : ℕ}, DPerm n → ℕ,
    ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R),
      (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
        x₁ ^ s₁ σ * x₂ ^ s₂ σ * y₁ ^ t₁ σ * y₂ ^ t₂ σ *
        u₁ ^ a₁ σ * u₂ ^ a₂ σ * v₁ ^ b₁ σ * v₂ ^ b₂ σ) =
        sFraction (openProblemQuadAlpha1 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂)

theorem openProblemDpermSFrac1_def : openProblemDpermSFrac1.{u} =
    ∃ s₁ s₂ t₁ t₂ a₁ a₂ b₁ b₂ : ∀ {n : ℕ}, DPerm n → ℕ,
      ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R),
        (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
          x₁ ^ s₁ σ * x₂ ^ s₂ σ * y₁ ^ t₁ σ * y₂ ^ t₂ σ *
          u₁ ^ a₁ σ * u₂ ^ a₂ σ * v₁ ^ b₁ σ * v₂ ^ b₂ σ) =
          sFraction (openProblemQuadAlpha1 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂) := by rfl

/-- **Open Problem 4.4, Form (4.11)** (, §4.1.2, L4543--4558):
existence of statistics on `DPerm n` realizing `openProblemQuadAlpha2`. -/
def openProblemDpermSFrac2 : Prop :=
  ∃ s₁ s₂ t₁ t₂ a₁ a₂ b₁ b₂ c₁ c₂ : ∀ {n : ℕ}, DPerm n → ℕ,
    ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R),
      (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
        x₁ ^ s₁ σ * x₂ ^ s₂ σ * y₁ ^ t₁ σ * y₂ ^ t₂ σ *
        u₁ ^ a₁ σ * u₂ ^ a₂ σ * v₁ ^ b₁ σ * v₂ ^ b₂ σ * w ^ c₁ σ * w' ^ c₂ σ) =
        sFraction (openProblemQuadAlpha2 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w')

theorem openProblemDpermSFrac2_def : openProblemDpermSFrac2.{u} =
    ∃ s₁ s₂ t₁ t₂ a₁ a₂ b₁ b₂ c₁ c₂ : ∀ {n : ℕ}, DPerm n → ℕ,
      ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w' : R),
        (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
          x₁ ^ s₁ σ * x₂ ^ s₂ σ * y₁ ^ t₁ σ * y₂ ^ t₂ σ *
          u₁ ^ a₁ σ * u₂ ^ a₂ σ * v₁ ^ b₁ σ * v₂ ^ b₂ σ * w ^ c₁ σ * w' ^ c₂ σ) =
          sFraction (openProblemQuadAlpha2 x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w w') := by rfl

end

private theorem card_dperm_sFraction_int {R : Type*} [CommRing R] :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : R)) =
      sFraction (fun m ↦ if m = 0 then (0 : R) else
        (((m - 1) / 2 + 1 : ℕ) : R) * (((m - 1) / 2 + 2 : ℕ) : R)) := by
  have hz : (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : ℤ)) =
      sFraction (fun k ↦ if k = 0 then (0 : ℤ) else
        (((k - 1) / 2 + 1 : ℕ) : ℤ) * (((k - 1) / 2 + 2 : ℕ) : ℤ)) := by
    rw [← medianGenocchi_shift_sFraction]
    ext n; simp [card_dperm_eq_medianGenocchi_succ]
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  rw [map_sFraction] at hm
  have hL : PowerSeries.map (Int.castRingHom R)
      (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : ℤ)) =
      PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : R) := by
    ext n; simp
  have hR : sFraction ((Int.castRingHom R) ∘ fun k ↦ if k = 0 then (0 : ℤ) else
        (((k - 1) / 2 + 1 : ℕ) : ℤ) * (((k - 1) / 2 + 2 : ℕ) : ℤ)) =
      sFraction (fun m ↦ if m = 0 then (0 : R) else
        (((m - 1) / 2 + 1 : ℕ) : R) * (((m - 1) / 2 + 2 : ℕ) : R)) := by
    refine sFraction_congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _)]
    simp only [map_mul, map_natCast]
  rw [hL, hR] at hm
  exact hm

/-- All-`1` specialization of `openProblemQuadAlpha1` equals the S-fraction for `|DPerm n|`
(`medianGenocchi (n + 1)`). -/
theorem card_dperm_sFraction_eq_openProblemQuad1 {R : Type*} [CommRing R] :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : R)) =
      sFraction (openProblemQuadAlpha1 (1 : R) 1 1 1 1 1 1 1) := by
  rw [card_dperm_sFraction_int]
  refine sFraction_congr fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 1 = 2 * k + 1 by omega, openProblemQuadAlpha1_two_mul_add_one,
      ite_eq_right (Nat.succ_ne_zero _), show (2 * k + 1 - 1) / 2 = k by omega]
    push_cast; ring
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, openProblemQuadAlpha1_two_mul_add_two,
      ite_eq_right (Nat.succ_ne_zero _), show (2 * k + 2 - 1) / 2 = k by omega]
    push_cast; ring

/-- All-`1` specialization of `openProblemQuadAlpha2` equals the S-fraction for `|DPerm n|`
(`medianGenocchi (n + 1)`). -/
theorem card_dperm_sFraction_eq_openProblemQuad2 {R : Type*} [CommRing R] :
    (PowerSeries.mk fun n ↦ (Fintype.card (DPerm n) : R)) =
      sFraction (openProblemQuadAlpha2 (1 : R) 1 1 1 1 1 1 1 1 1) := by
  rw [card_dperm_sFraction_int]
  refine sFraction_congr fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 1 = 2 * k + 1 by omega, openProblemQuadAlpha2_two_mul_add_one,
      ite_eq_right (Nat.succ_ne_zero _), show (2 * k + 1 - 1) / 2 = k by omega]
    push_cast; ring
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, openProblemQuadAlpha2_two_mul_add_two,
      ite_eq_right (Nat.succ_ne_zero _), show (2 * k + 2 - 1) / 2 = k by omega]
    push_cast; ring

end OpenProblem44

/-! ### Conjecture 4.1'' (`secondTildePoly`) and Theorem 4.2 Reformulation (`secondTildeHatPoly`) -/

section CycleValleyMinima

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for Conjecture 4.1'' and `secondTildeHatPoly`
(, §4.1.3, L4628--4636). -/
def secondTildeAlpha {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then (x₁ + (k : R) * u₁) * (ytilde₁ + (k : R) * vtilde₁)
    else (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ)

theorem secondTildeAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ : R) (m : ℕ) :
    secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (x₁ + (k : R) * u₁) * (ytilde₁ + (k : R) * vtilde₁)
        else (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ) := by rfl

@[simp]
theorem secondTildeAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ : R) (k : ℕ) :
    secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ (2 * k + 1) =
      (x₁ + (k : R) * u₁) * (ytilde₁ + (k : R) * vtilde₁) := by
  rw [secondTildeAlpha_def]; dsimp only
  rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondTildeAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ : R) (k : ℕ) :
    secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ (2 * k + 2) =
      (x₂ + (k : R) * u₂ + wₑ) * (y₂ + (k : R) * v₂ + wₒ) := by
  rw [secondTildeAlpha_def]; dsimp only
  rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = zₑ zₒ`, `δ_m = 0` for `m ≥ 2`) for Conjecture 4.1''
and `secondTildeHatPoly`. -/
def secondTildeDelta {R : Type*} [CommRing R] (zₑ zₒ : R) (m : ℕ) : R :=
  if m = 1 then zₑ * zₒ else 0

theorem secondTildeDelta_def {R : Type*} [CommRing R] (zₑ zₒ : R) (m : ℕ) :
    secondTildeDelta zₑ zₒ m = if m = 1 then zₑ * zₒ else 0 := by rfl

@[simp] theorem secondTildeDelta_one {R : Type*} [CommRing R] (zₑ zₒ : R) :
    secondTildeDelta zₑ zₒ 1 = zₑ * zₒ := by simp [secondTildeDelta_def]

@[simp] theorem secondTildeDelta_add_two {R : Type*} [CommRing R] (zₑ zₒ : R) (k : ℕ) :
    secondTildeDelta zₑ zₒ (k + 2) = 0 := by
  rw [secondTildeDelta_def, ite_eq_right_iff.mpr (by omega)]

section
universe u

/-- **Conjecture 4.1''** (§4.1.3, L4613--4637): cycle-valley-minimum reformulation of
Conjecture 4.1 in terms of `secondTildePoly`. -/
def secondTildeConjecture : Prop :=
  ∀ {R : Type u} [CommRing R] (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ : R),
    PowerSeries.mk (secondTildePoly x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ) =
      tFraction (secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ)
        (secondTildeDelta zₑ zₒ)

theorem secondTildeConjecture_def : secondTildeConjecture.{u} =
    ∀ {R : Type u} [CommRing R] (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ : R),
      PowerSeries.mk (secondTildePoly x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ) =
        tFraction (secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ)
          (secondTildeDelta zₑ zₒ) := by
  rfl

end

/-- Variant of `secondTildePoly` replacing `(y₂, v₂)` with `(yhat₂, vhat₂)` (`ereccdrise'`,
`nrcdrise'`) as described in §4.1.3 (L4649--4653). -/
noncomputable def secondTildeHatPoly {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * ytilde₁ ^ minval σ.1 *
    yhat₂ ^ ereccdrise' σ.1 * u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 *
    vtilde₁ ^ nminval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1

theorem secondTildeHatPoly_def {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    secondTildeHatPoly x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * ytilde₁ ^ minval σ.1 *
        yhat₂ ^ ereccdrise' σ.1 * u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 *
        vtilde₁ ^ nminval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by rfl

private theorem tilde_weight_cancel {K : Type*} [Field K]
    (yt vt wₑ wₒ zₑ zₒ : K) (hyt : yt ≠ 0) (hvt : vt ≠ 0) {n : ℕ} (σ : DPerm n) :
    vt ^ ereccval σ.1 * vt ^ nrcval σ.1 *
      (wₑ * (vt / yt)) ^ evennrfix σ.1 * (wₒ * (vt / yt)) ^ oddnrfix σ.1 *
      (zₑ * (vt / yt)) ^ evenrar σ.1 * (zₒ * (vt / yt)) ^ oddrar σ.1 *
      (yt / vt) ^ cycCount σ.1 =
      yt ^ minval σ.1 * vt ^ nminval σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by
  have hvl : vt * (yt / vt) = yt := mul_div_cancel₀ yt hvt
  have hrl : (vt / yt) * (yt / vt) = 1 := by field_simp [hyt, hvt]
  have hmul : ∀ a : K, (a * (vt / yt)) * (yt / vt) = a := fun a ↦ by
    rw [mul_assoc, hrl, mul_one]
  rw [← pow_add vt, ← minval_add_nminval_eq_ereccval_add_nrcval, pow_add vt,
    cycCount_eq_minval_add_fix, pow_add, pow_add, pow_add, pow_add]
  calc
    vt ^ minval σ.1 * vt ^ nminval σ.1 *
        (wₑ * (vt / yt)) ^ evennrfix σ.1 * (wₒ * (vt / yt)) ^ oddnrfix σ.1 *
        (zₑ * (vt / yt)) ^ evenrar σ.1 * (zₒ * (vt / yt)) ^ oddrar σ.1 *
        ((yt / vt) ^ minval σ.1 * (yt / vt) ^ evennrfix σ.1 *
          (yt / vt) ^ oddnrfix σ.1 * (yt / vt) ^ evenrar σ.1 *
          (yt / vt) ^ oddrar σ.1)
      = (vt * (yt / vt)) ^ minval σ.1 * vt ^ nminval σ.1 *
          ((wₑ * (vt / yt)) * (yt / vt)) ^ evennrfix σ.1 *
          ((wₒ * (vt / yt)) * (yt / vt)) ^ oddnrfix σ.1 *
          ((zₑ * (vt / yt)) * (yt / vt)) ^ evenrar σ.1 *
          ((zₒ * (vt / yt)) * (yt / vt)) ^ oddrar σ.1 := by
            simp only [mul_pow]; ring
    _ = yt ^ minval σ.1 * vt ^ nminval σ.1 *
          wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by
            rw [hvl, hmul, hmul, hmul, hmul]

private theorem tilde_alpha_cancel {K : Type*} [Field K]
    (x₁ x₂ yt y₂ u₁ u₂ vt v₂ wₑ wₒ : K) (hyt : yt ≠ 0) (hvt : vt ≠ 0) :
    secondAlpha x₁ x₂ vt y₂ u₁ u₂ v₂ (wₑ * (vt / yt)) (wₒ * (vt / yt)) (yt / vt) =
      secondTildeAlpha x₁ x₂ yt y₂ u₁ u₂ vt v₂ wₑ wₒ := by
  ext m
  rcases m with _ | m
  · simp [secondAlpha_def, secondTildeAlpha_def]
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, secondAlpha_two_mul_add_one,
        secondTildeAlpha_two_mul_add_one]
      have h1 : (yt / vt + (k : K)) * vt = yt + (k : K) * vt := by
        rw [add_mul, div_mul_cancel₀ yt hvt]
      calc
        (yt / vt + (k : K)) * (x₁ + (k : K) * u₁) * vt =
            (x₁ + (k : K) * u₁) * ((yt / vt + (k : K)) * vt) := by ring
        _ = (x₁ + (k : K) * u₁) * (yt + (k : K) * vt) := by rw [h1]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondAlpha_two_mul_add_two,
        secondTildeAlpha_two_mul_add_two]
      have hrl : (yt / vt) * (vt / yt) = 1 := by field_simp [hyt, hvt]
      have h1 : yt / vt * (wₑ * (vt / yt)) = wₑ := by rw [← mul_assoc, mul_comm (yt / vt),
        mul_assoc, hrl, mul_one]
      have h2 : yt / vt * (wₒ * (vt / yt)) = wₒ := by rw [← mul_assoc, mul_comm (yt / vt),
        mul_assoc, hrl, mul_one]
      rw [h1, h2]

private theorem tilde_delta_cancel {K : Type*} [Field K]
    (yt vt zₑ zₒ : K) (hyt : yt ≠ 0) (hvt : vt ≠ 0) :
    secondDelta (zₑ * (vt / yt)) (zₒ * (vt / yt)) (yt / vt) = secondTildeDelta zₑ zₒ := by
  ext m
  rw [secondDelta_def, secondTildeDelta_def]
  split_ifs
  · have hrl : (yt / vt) * (vt / yt) = 1 := by field_simp [hyt, hvt]
    calc
      (yt / vt) ^ 2 * (zₑ * (vt / yt)) * (zₒ * (vt / yt))
        = zₑ * zₒ * ((yt / vt) * (vt / yt)) ^ 2 := by ring
      _ = zₑ * zₒ := by rw [hrl, one_pow, mul_one]
  · rfl

private theorem mvPoly12_ne_zero {i : Fin 12} :
    (algebraMap (MvPolynomial (Fin 12) ℤ) (FractionRing (MvPolynomial (Fin 12) ℤ))
      (MvPolynomial.X i)) ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 12) ℤ)
    (FractionRing (MvPolynomial (Fin 12) ℤ))
  rw [← map_zero (algebraMap (MvPolynomial (Fin 12) ℤ)
    (FractionRing (MvPolynomial (Fin 12) ℤ)))] at h
  exact MvPolynomial.X_ne_zero i (hinj h)

private theorem tFraction_map_secondTilde {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R)
    (φ : MvPolynomial (Fin 12) ℤ →+* R)
    (hφ : ∀ i : Fin 12, φ (MvPolynomial.X i) =
      ![x₁, x₂, y₁, y₂, u₁, u₂, v₁, v₂, wₑ, wₒ, zₑ, zₒ] i) :
    tFraction (φ ∘ secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
          (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
        (φ ∘ secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11)) =
      tFraction (secondTildeAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ) (secondTildeDelta zₑ zₒ) := by
  refine tFraction_congr (fun k ↦ ?_) fun k ↦ ?_
  · dsimp only [Function.comp_apply]; rw [secondTildeAlpha_def, secondTildeAlpha_def]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _)]
    split_ifs <;> simp [hφ, Fin.isValue]
  · dsimp only [Function.comp_apply]; rw [secondTildeDelta_def, secondTildeDelta_def]
    split_ifs
    · simp [hφ, Fin.isValue]
    · simp

/-- Unconditional cycle-valley-minimum form of **Theorem 4.2** (§4.1.3, L4649--4653):
`secondTildeHatPoly` satisfies the exact `secondTildeAlpha`/`secondTildeDelta` T-fraction over any
commutative ring `R`. -/
theorem secondTildeHatPoly_tFraction {R : Type*} [CommRing R]
    (x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ : R) :
    (PowerSeries.mk fun n ↦
      secondTildeHatPoly x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ n) =
      tFraction (secondTildeAlpha x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ)
        (secondTildeDelta zₑ zₒ) := by
  let A := MvPolynomial (Fin 12) ℤ
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  let x₁k := ι (MvPolynomial.X 0); let x₂k := ι (MvPolynomial.X 1)
  let ytk := ι (MvPolynomial.X 2); let y₂k := ι (MvPolynomial.X 3)
  let u₁k := ι (MvPolynomial.X 4); let u₂k := ι (MvPolynomial.X 5)
  let vtk := ι (MvPolynomial.X 6); let v₂k := ι (MvPolynomial.X 7)
  let wₑk := ι (MvPolynomial.X 8); let wₒk := ι (MvPolynomial.X 9)
  let zₑk := ι (MvPolynomial.X 10); let zₒk := ι (MvPolynomial.X 11)
  have hyt : ytk ≠ 0 := mvPoly12_ne_zero (i := 2)
  have hvt : vtk ≠ 0 := mvPoly12_ne_zero (i := 6)
  have hTF := secondPoly_tFraction x₁k x₂k vtk y₂k u₁k u₂k v₂k
    (wₑk * (vtk / ytk)) (wₒk * (vtk / ytk)) (zₑk * (vtk / ytk)) (zₒk * (vtk / ytk)) (ytk / vtk)
  have hpolyK : (PowerSeries.mk fun n ↦
      secondPoly x₁k x₂k vtk y₂k u₁k u₂k vtk v₂k
        (wₑk * (vtk / ytk)) (wₒk * (vtk / ytk)) (zₑk * (vtk / ytk)) (zₒk * (vtk / ytk))
        (ytk / vtk) n) =
      PowerSeries.map ι (PowerSeries.mk fun n ↦
        secondTildeHatPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
          (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9) (MvPolynomial.X 10)
          (MvPolynomial.X 11) n) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_mk, coeff_map, coeff_mk, secondPoly_def, secondTildeHatPoly_def, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [map_mul, map_pow]
    have hc := tilde_weight_cancel ytk vtk wₑk wₒk zₑk zₒk hyt hvt σ
    linear_combination (x₁k ^ eareccpeak σ.1 * x₂k ^ eareccdfall σ.1 *
      y₂k ^ ereccdrise' σ.1 * u₁k ^ nrcpeak σ.1 * u₂k ^ nrcdfall σ.1 *
      v₂k ^ nrcdrise' σ.1) * hc
  have hRHSK : tFraction (secondAlpha x₁k x₂k vtk y₂k u₁k u₂k v₂k
        (wₑk * (vtk / ytk)) (wₒk * (vtk / ytk)) (ytk / vtk))
      (secondDelta (zₑk * (vtk / ytk)) (zₒk * (vtk / ytk)) (ytk / vtk)) =
      PowerSeries.map ι (tFraction
        (secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
          (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
        (secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11))) := by
    rw [tilde_alpha_cancel _ _ _ _ _ _ _ _ _ _ hyt hvt, tilde_delta_cancel _ _ _ _ hyt hvt,
      map_tFraction]
    refine tFraction_congr (fun k ↦ ?_) fun k ↦ ?_
    · dsimp only [Function.comp_apply]; rw [secondTildeAlpha_def, secondTildeAlpha_def]
      split_ifs <;> simp [x₁k, x₂k, ytk, y₂k, u₁k, u₂k, vtk, v₂k, wₑk, wₒk]
    · dsimp only [Function.comp_apply]; rw [secondTildeDelta_def, secondTildeDelta_def]
      split_ifs <;> simp [zₑk, zₒk]
  rw [hpolyK, hRHSK] at hTF
  have hA : (PowerSeries.mk fun n ↦
      secondTildeHatPoly (MvPolynomial.X 0 : A) (MvPolynomial.X 1) (MvPolynomial.X 2)
        (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
        (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9) (MvPolynomial.X 10)
        (MvPolynomial.X 11) n) =
      tFraction (secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
          (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
        (secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11)) := by
    refine PowerSeries.ext fun n ↦ ?_
    have hinj := IsFractionRing.injective A K
    have hc := congrArg (coeff n) hTF
    rw [coeff_map, coeff_map] at hc
    exact hinj hc
  let ev : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    ![x₁, x₂, ytilde₁, yhat₂, u₁, u₂, vtilde₁, vhat₂, wₑ, wₒ, zₑ, zₒ]
  have hevX : ∀ i : Fin 12, ev (MvPolynomial.X i) =
      ![x₁, x₂, ytilde₁, yhat₂, u₁, u₂, vtilde₁, vhat₂, wₑ, wₒ, zₑ, zₒ] i :=
    MvPolynomial.eval₂Hom_X' _ _
  have hR := congrArg (PowerSeries.map ev) hA
  rw [map_tFraction] at hR
  have hL' : PowerSeries.map ev (PowerSeries.mk fun n ↦
      secondTildeHatPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
        (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
        (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9) (MvPolynomial.X 10)
        (MvPolynomial.X 11) n) =
      PowerSeries.mk fun n ↦
        secondTildeHatPoly x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ zₑ zₒ n := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_map, coeff_mk, coeff_mk, secondTildeHatPoly_def, secondTildeHatPoly_def, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [hevX, Fin.isValue, Matrix.cons_val_zero]
  have hR' : tFraction (ev ∘ secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
        (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
      (ev ∘ secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11)) =
      tFraction (secondTildeAlpha x₁ x₂ ytilde₁ yhat₂ u₁ u₂ vtilde₁ vhat₂ wₑ wₒ)
        (secondTildeDelta zₑ zₒ) :=
    tFraction_map_secondTilde _ _ _ _ _ _ _ _ _ _ _ _ ev hevX
  rw [hL', hR'] at hR
  exact hR

section
universe u

/-- Equivalence between Conjecture 4.1 (`secondTFracConjecture`) and Conjecture 4.1''
(`secondTildeConjecture`, §4.1.3, L4610--4644). -/
theorem secondTFracConjecture_iff_tilde :
    secondTFracConjecture.{u} ↔ secondTildeConjecture.{u} := by
  constructor
  · intro hconj R _ x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ
    let A := MvPolynomial (Fin 12) ℤ
    let K := FractionRing A
    let ι : A →+* K := algebraMap A K
    let up : K →+* ULift.{u} K := ULift.ringEquiv.symm.toRingHom
    let dn : ULift.{u} K →+* K := ULift.ringEquiv.toRingHom
    let x₁k := ι (MvPolynomial.X 0); let x₂k := ι (MvPolynomial.X 1)
    let ytk := ι (MvPolynomial.X 2); let y₂k := ι (MvPolynomial.X 3)
    let u₁k := ι (MvPolynomial.X 4); let u₂k := ι (MvPolynomial.X 5)
    let vtk := ι (MvPolynomial.X 6); let v₂k := ι (MvPolynomial.X 7)
    let wₑk := ι (MvPolynomial.X 8); let wₒk := ι (MvPolynomial.X 9)
    let zₑk := ι (MvPolynomial.X 10); let zₒk := ι (MvPolynomial.X 11)
    have hyt : ytk ≠ 0 := mvPoly12_ne_zero (i := 2)
    have hvt : vtk ≠ 0 := mvPoly12_ne_zero (i := 6)
    have hTF := congrArg (PowerSeries.map dn)
      (hconj (up x₁k) (up x₂k) (up vtk) (up y₂k) (up u₁k) (up u₂k) (up v₂k)
        (up (wₑk * (vtk / ytk))) (up (wₒk * (vtk / ytk)))
        (up (zₑk * (vtk / ytk))) (up (zₒk * (vtk / ytk))) (up (ytk / vtk)))
    rw [map_tFraction] at hTF
    have hLK : PowerSeries.map dn (PowerSeries.mk (secondConjPoly (up x₁k) (up x₂k) (up vtk)
          (up y₂k) (up u₁k) (up u₂k) (up vtk) (up v₂k) (up (wₑk * (vtk / ytk)))
          (up (wₒk * (vtk / ytk))) (up (zₑk * (vtk / ytk))) (up (zₒk * (vtk / ytk)))
          (up (ytk / vtk)))) =
        PowerSeries.map ι (PowerSeries.mk (secondTildePoly (MvPolynomial.X 0)
          (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)
          (MvPolynomial.X 5) (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8)
          (MvPolynomial.X 9) (MvPolynomial.X 10) (MvPolynomial.X 11))) := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_map, coeff_mk, coeff_map, coeff_mk, secondConjPoly_def, secondTildePoly_def,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [map_mul, map_pow, up, dn, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
      have hc := tilde_weight_cancel ytk vtk wₑk wₒk zₑk zₒk hyt hvt σ
      linear_combination (x₁k ^ eareccpeak σ.1 * x₂k ^ eareccdfall σ.1 *
        y₂k ^ ereccdrise σ.1 * u₁k ^ nrcpeak σ.1 * u₂k ^ nrcdfall σ.1 *
        v₂k ^ nrcdrise σ.1) * hc
    have hRK : tFraction (dn ∘ secondAlpha (up x₁k) (up x₂k) (up vtk) (up y₂k) (up u₁k)
          (up u₂k) (up v₂k) (up (wₑk * (vtk / ytk))) (up (wₒk * (vtk / ytk))) (up (ytk / vtk)))
        (dn ∘ secondDelta (up (zₑk * (vtk / ytk))) (up (zₒk * (vtk / ytk))) (up (ytk / vtk))) =
        PowerSeries.map ι (tFraction
          (secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
            (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
            (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
          (secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11))) := by
      have hαeq : (dn ∘ secondAlpha (up x₁k) (up x₂k) (up vtk) (up y₂k) (up u₁k) (up u₂k)
          (up v₂k) (up (wₑk * (vtk / ytk))) (up (wₒk * (vtk / ytk))) (up (ytk / vtk))) =
          secondAlpha x₁k x₂k vtk y₂k u₁k u₂k v₂k (wₑk * (vtk / ytk)) (wₒk * (vtk / ytk))
            (ytk / vtk) := by
        ext m; dsimp only [Function.comp_apply]; rw [secondAlpha_def, secondAlpha_def]
        split_ifs <;> simp [up, dn]
      have hδeq : (dn ∘ secondDelta (up (zₑk * (vtk / ytk))) (up (zₒk * (vtk / ytk)))
          (up (ytk / vtk))) =
          secondDelta (zₑk * (vtk / ytk)) (zₒk * (vtk / ytk)) (ytk / vtk) := by
        ext m; dsimp only [Function.comp_apply]; rw [secondDelta_def, secondDelta_def]
        split_ifs <;> simp [up, dn]
      rw [hαeq, hδeq, tilde_alpha_cancel _ _ _ _ _ _ _ _ _ _ hyt hvt,
        tilde_delta_cancel _ _ _ _ hyt hvt, map_tFraction]
      refine tFraction_congr (fun k ↦ ?_) fun k ↦ ?_
      · dsimp only [Function.comp_apply]; rw [secondTildeAlpha_def, secondTildeAlpha_def]
        split_ifs <;> simp [x₁k, x₂k, ytk, y₂k, u₁k, u₂k, vtk, v₂k, wₑk, wₒk]
      · dsimp only [Function.comp_apply]; rw [secondTildeDelta_def, secondTildeDelta_def]
        split_ifs <;> simp [zₑk, zₒk]
    rw [hLK, hRK] at hTF
    have hA : PowerSeries.mk (secondTildePoly (MvPolynomial.X 0 : A) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
          (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9)
          (MvPolynomial.X 10) (MvPolynomial.X 11)) =
        tFraction (secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
            (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6)
            (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
          (secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11)) := by
      refine PowerSeries.ext fun n ↦ ?_
      have hinj := IsFractionRing.injective A K
      have hc := congrArg (coeff n) hTF
      rw [coeff_map, coeff_map] at hc
      exact hinj hc
    let ev : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
      ![x₁, x₂, ytilde₁, y₂, u₁, u₂, vtilde₁, v₂, wₑ, wₒ, zₑ, zₒ]
    have hevX : ∀ i : Fin 12, ev (MvPolynomial.X i) =
        ![x₁, x₂, ytilde₁, y₂, u₁, u₂, vtilde₁, v₂, wₑ, wₒ, zₑ, zₒ] i :=
      MvPolynomial.eval₂Hom_X' _ _
    have hR := congrArg (PowerSeries.map ev) hA
    rw [map_tFraction] at hR
    have hL' : PowerSeries.map ev (PowerSeries.mk (secondTildePoly (MvPolynomial.X 0)
          (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)
          (MvPolynomial.X 5) (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8)
          (MvPolynomial.X 9) (MvPolynomial.X 10) (MvPolynomial.X 11))) =
        PowerSeries.mk (secondTildePoly x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ) := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_map, coeff_mk, coeff_mk, secondTildePoly_def, secondTildePoly_def, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [hevX, Fin.isValue, Matrix.cons_val_zero]
    have hR' : tFraction (ev ∘ secondTildeAlpha (MvPolynomial.X 0) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
          (MvPolynomial.X 6) (MvPolynomial.X 7) (MvPolynomial.X 8) (MvPolynomial.X 9))
        (ev ∘ secondTildeDelta (MvPolynomial.X 10) (MvPolynomial.X 11)) =
        tFraction (secondTildeAlpha x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ)
          (secondTildeDelta zₑ zₒ) :=
      tFraction_map_secondTilde _ _ _ _ _ _ _ _ _ _ _ _ ev hevX
    rw [hL', hR'] at hR
    exact hR
  · intro htilde R _ x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ zₑ zₒ lam
    have h := htilde x₁ x₂ (lam * y₁) y₂ u₁ u₂ y₁ v₂ (lam * wₑ) (lam * wₒ) (lam * zₑ) (lam * zₒ)
    have hL : PowerSeries.mk (secondConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ wₑ wₒ zₑ zₒ lam) =
        PowerSeries.mk (secondTildePoly x₁ x₂ (lam * y₁) y₂ u₁ u₂ y₁ v₂ (lam * wₑ) (lam * wₒ)
          (lam * zₑ) (lam * zₒ)) := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_mk, coeff_mk, secondConjPoly_def, secondTildePoly_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hw : y₁ ^ ereccval σ.1 * y₁ ^ nrcval σ.1 *
            wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 *
            zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 * lam ^ cycCount σ.1 =
          (lam * y₁) ^ minval σ.1 * y₁ ^ nminval σ.1 *
            (lam * wₑ) ^ evennrfix σ.1 * (lam * wₒ) ^ oddnrfix σ.1 *
            (lam * zₑ) ^ evenrar σ.1 * (lam * zₒ) ^ oddrar σ.1 := by
        rw [← pow_add y₁, ← minval_add_nminval_eq_ereccval_add_nrcval, pow_add y₁,
          cycCount_eq_minval_add_fix, pow_add, pow_add, pow_add, pow_add]
        simp only [mul_pow]; ring
      linear_combination (x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 *
        y₂ ^ ereccdrise σ.1 * u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 *
        v₂ ^ nrcdrise σ.1) * hw
    have hR : tFraction (secondTildeAlpha x₁ x₂ (lam * y₁) y₂ u₁ u₂ y₁ v₂ (lam * wₑ) (lam * wₒ))
          (secondTildeDelta (lam * zₑ) (lam * zₒ)) =
        tFraction (secondAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₂ wₑ wₒ lam) (secondDelta zₑ zₒ lam) := by
      refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
      · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k + 1 = 2 * k + 1 by omega, secondTildeAlpha_two_mul_add_one,
            secondAlpha_two_mul_add_one]; ring
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondTildeAlpha_two_mul_add_two,
            secondAlpha_two_mul_add_two]
      · rcases m with _ | m
        · simp; ring
        · simp
    rw [hL, h, hR]

end

end CycleValleyMinima

/-! ### Conjecture 4.5 (Conjectured S-fraction for D-cycles) -/

section Conjecture45

universe u

/-- **Conjecture 4.5** (, §4.1.4, L4848--4867): conjectured
S-fraction for `dcycleConjPoly` specialized to `v₁ = y₁`. -/
def dcycleSFracConjecture : Prop :=
  ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₂ : R),
    (PowerSeries.mk fun n ↦ dcycleConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ (n + 1)) =
      PowerSeries.C (x₁ * y₁) * sFraction (dcycleAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₂)

theorem dcycleSFracConjecture_def : dcycleSFracConjecture.{u} =
    ∀ {R : Type u} [CommRing R] (x₁ x₂ y₁ y₂ u₁ u₂ v₂ : R),
      (PowerSeries.mk fun n ↦ dcycleConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ (n + 1)) =
        PowerSeries.C (x₁ * y₁) * sFraction (dcycleAlpha x₁ x₂ y₁ y₂ u₁ u₂ v₂) := by rfl

/-- Extracting the `[λ^1]` linear term proves Conjecture 4.5 (`dcycleSFracConjecture`) from
Conjecture 4.1 (`secondTFracConjecture`, §4.1.4, L4824--4846). -/
theorem secondTFracConjecture_imp_dcycle :
    secondTFracConjecture.{u} → dcycleSFracConjecture.{u} := by
  intro hconj R _ x₁ x₂ y₁ y₂ u₁ u₂ v₂
  let cP : R →+* Polynomial R := Polynomial.C
  let w : ∀ {m : ℕ}, DPerm m → R := fun σ ↦
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * y₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1
  let P : ℕ → Polynomial R := fun n ↦
    secondConjPoly (cP x₁) (cP x₂) (cP y₁) (cP y₂) (cP u₁) (cP u₂) (cP y₁) (cP v₂)
      1 1 1 1 Polynomial.X n
  let α := secondAlpha (cP x₁) (cP x₂) (cP y₁) (cP y₂) (cP u₁) (cP u₂) (cP v₂) 1 1 Polynomial.X
  let δ := secondDelta (1 : Polynomial R) 1 Polynomial.X
  have hP_eq : ∀ m, P m = ∑ σ : DPerm m, cP (w σ) * Polynomial.X ^ cycCount σ.1 := fun m ↦ by
    dsimp only [P, w]; rw [secondConjPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, mul_one, map_mul, map_pow]
  have hTF : PowerSeries.mk P = tFraction α δ :=
    hconj (cP x₁) (cP x₂) (cP y₁) (cP y₂) (cP u₁) (cP u₂) (cP v₂) 1 1 1 1 Polynomial.X
  have hP0 : P 0 = 1 := by
    have h0 := congrArg (coeff 0) hTF
    rw [coeff_mk, coeff_zero_eq_constantCoeff, constantCoeff_tFraction] at h0
    exact h0
  have hPn0 : ∀ n, (P (n + 1)).coeff 0 = 0 := fun n ↦ by
    rw [hP_eq, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (ne_of_lt (cycCount_pos_succ σ.1)), mul_zero]
  have hα1 : α 1 = cP (x₁ * y₁) * Polynomial.X := by
    dsimp only [α]
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, secondAlpha_two_mul_add_one]
    simp only [Nat.cast_zero, zero_mul, add_zero, map_mul]; ring
  have hex := extract_lam_one_tFraction (c := x₁ * y₁) hTF hP0 hPn0
    (by dsimp only [δ]; rw [secondDelta_one]; simp)
    (by dsimp only [δ]; rw [secondDelta_one]; simp)
    (fun k ↦ by dsimp only [δ]; exact secondDelta_add_two 1 1 Polynomial.X k)
    (by rw [hα1]; simp) (by rw [hα1]; simp [cP])
  have hlhs : (PowerSeries.mk fun n ↦ dcycleConjPoly x₁ x₂ y₁ y₂ u₁ u₂ y₁ v₂ (n + 1)) =
      PowerSeries.mk fun n ↦ (P (n + 1)).coeff 1 := by
    ext n; rw [coeff_mk, coeff_mk, hP_eq, dcycleConjPoly_def]
    exact sum_dcycle_eq_coeff_one n w
  rw [hlhs, hex]
  congr 1
  let ev0 : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hev0 : ∀ p : Polynomial R, p.coeff 0 = ev0 p := fun p ↦ Polynomial.coeff_zero_eq_eval_zero p
  have hev0_C : ∀ r : R, ev0 (cP r) = r := fun r ↦ by simp [ev0, cP]
  have hev0_X : ev0 Polynomial.X = 0 := by simp [ev0]
  refine sFraction_congr fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : j + j + 1 + 1 = 2 * j + 2 := by omega
    have h2 : j + j + 1 = 2 * j + 1 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    dsimp only [α]
    rw [secondAlpha_two_mul_add_two, dcycleAlpha_two_mul_add_one]
    simp only [hev0, map_add, map_mul, map_natCast, map_one, hev0_C, hev0_X, zero_mul, add_zero]
  · have h1 : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by omega
    have h2 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    dsimp only [α]
    rw [secondAlpha_two_mul_add_one, dcycleAlpha_two_mul_add_two]
    simp only [hev0, map_add, map_mul, map_natCast, hev0_C, hev0_X, zero_add]
    ring

end Conjecture45

/-! ### Appendix A Specializations `x = +1` and `y = +1` (L12157--12186) -/

section AppendixAXOneYOne

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for the `x = +1` T-fraction (Appendix A,
L12165--12166): `α_{2k-1} = (λ + k - 1)(y + k - 1)`, `α_{2k} = (λ + k)(y + k - 1 + λ)`. -/
def xylamXOneAlpha {R : Type*} [CommRing R] (y lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then (lam + (k : R)) * (y + (k : R))
    else (lam + ((k + 1 : ℕ) : R)) * (y + (k : R) + lam)

theorem xylamXOneAlpha_def {R : Type*} [CommRing R] (y lam : R) (m : ℕ) :
    xylamXOneAlpha y lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (lam + (k : R)) * (y + (k : R))
        else (lam + ((k + 1 : ℕ) : R)) * (y + (k : R) + lam) := by rfl

@[simp]
theorem xylamXOneAlpha_two_mul_add_one {R : Type*} [CommRing R] (y lam : R) (k : ℕ) :
    xylamXOneAlpha y lam (2 * k + 1) = (lam + (k : R)) * (y + (k : R)) := by
  rw [xylamXOneAlpha_def]; dsimp only
  rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem xylamXOneAlpha_two_mul_add_two {R : Type*} [CommRing R] (y lam : R) (k : ℕ) :
    xylamXOneAlpha y lam (2 * k + 2) = (lam + ((k + 1 : ℕ) : R)) * (y + (k : R) + lam) := by
  rw [xylamXOneAlpha_def]; dsimp only
  rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = λ^2`, `δ_m = 0` for `m ≥ 2`) for `x = +1` (Appendix
A, L12167). -/
def xylamXOneDelta {R : Type*} [CommRing R] (lam : R) (m : ℕ) : R :=
  if m = 1 then lam ^ 2 else 0

theorem xylamXOneDelta_def {R : Type*} [CommRing R] (lam : R) (m : ℕ) :
    xylamXOneDelta lam m = if m = 1 then lam ^ 2 else 0 := by rfl

@[simp] theorem xylamXOneDelta_one {R : Type*} [CommRing R] (lam : R) :
    xylamXOneDelta lam 1 = lam ^ 2 := by simp [xylamXOneDelta_def]

@[simp] theorem xylamXOneDelta_add_two {R : Type*} [CommRing R] (lam : R) (k : ℕ) :
    xylamXOneDelta lam (k + 2) = 0 := by
  rw [xylamXOneDelta_def, ite_eq_right_iff.mpr (by omega)]

/-- J-fraction partial-numerator sequence `β_n = (λ + n - 1)(λ + n)(y + n - 1)(y + n - 1 + λ)`
for `x = +1` (Appendix A, L12171). -/
def xylamXOneBeta {R : Type*} [CommRing R] (y lam : R) (n : ℕ) : R :=
  (lam + ((n - 1 : ℕ) : R)) * (lam + (n : R)) * (y + ((n - 1 : ℕ) : R)) *
    (y + ((n - 1 : ℕ) : R) + lam)

/-- J-fraction partial-denominator sequence `γ₀ = λ(λ + y)`,
`γ_n = (λ + n)(λ + 2n - 1 + 2y)` (`n ≥ 1`) for `x = +1` (Appendix A, L12169--12170). -/
def xylamXOneGamma {R : Type*} [CommRing R] (y lam : R) : ℕ → R
  | 0 => lam * (lam + y)
  | n + 1 => (lam + ((n + 1 : ℕ) : R)) * (lam + 2 * ((n + 1 : ℕ) : R) - 1 + 2 * y)

/-- **Appendix A (`x = +1` T-fraction, L12157--12167)**: generating series of `xylamPoly 1 y lam`
via reversal conjugation `dpermRev` and Theorem 4.2. -/
theorem xylamPoly_x_one_tFraction {R : Type*} [CommRing R] (y lam : R) :
    PowerSeries.mk (xylamPoly 1 y lam) = tFraction (xylamXOneAlpha y lam) (xylamXOneDelta lam) := by
  have heq : (fun n ↦ xylamPoly (1 : R) y lam n) =
      fun n ↦ secondPoly y y 1 1 1 1 1 1 1 1 1 1 lam n := by
    ext n
    rw [xylamPoly_def, secondPoly_def, ← Equiv.sum_comp (dpermRev n)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, one_mul, mul_one]
    rw [cycCount_dpermRev, erecCount_dpermRev, earecCount_eq_add, pow_add]
  rw [funext (fun n ↦ congrFun heq n), secondPoly_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, secondAlpha_two_mul_add_one,
        xylamXOneAlpha_two_mul_add_one]
      simp only [mul_one]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondAlpha_two_mul_add_two,
        xylamXOneAlpha_two_mul_add_two]
      simp only [mul_one]; push_cast; ring
  · rcases m with _ | m
    · simp
    · simp

/-- **Appendix A (`x = +1` J-fraction, L12168--12171)**: contraction of
`xylamPoly_x_one_tFraction`. -/
theorem xylamPoly_x_one_jFraction {R : Type*} [CommRing R] (y lam : R) :
    PowerSeries.mk (xylamPoly 1 y lam) =
      jFraction (xylamXOneBeta y lam) (xylamXOneGamma y lam) := by
  rw [xylamPoly_x_one_tFraction]
  refine tFraction_even_contraction
    (fun k ↦ by rw [show 2 * (k + 1) = k * 2 + 2 by ring, xylamXOneDelta_add_two])
    (by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, xylamXOneAlpha_two_mul_add_one, xylamXOneDelta_one]
        simp only [xylamXOneGamma, Nat.cast_zero, add_zero]; ring)
    (fun n ↦ by
      rw [xylamXOneAlpha_two_mul_add_two, show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
        xylamXOneAlpha_two_mul_add_one, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
        xylamXOneDelta_add_two]
      simp only [xylamXOneGamma]; push_cast; ring)
    fun n ↦ by
      rw [xylamXOneAlpha_two_mul_add_one, xylamXOneAlpha_two_mul_add_two]
      simp only [xylamXOneBeta, Nat.add_sub_cancel]; push_cast; ring

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for the `y = +1` T-fraction (Appendix A,
L12180--12181). -/
def xylamYOneAlpha {R : Type*} [CommRing R] (x lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then (lam + (k : R)) * (x + (k : R))
    else (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) + lam)

theorem xylamYOneAlpha_def {R : Type*} [CommRing R] (x lam : R) (m : ℕ) :
    xylamYOneAlpha x lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (lam + (k : R)) * (x + (k : R))
        else (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) + lam) := by rfl

@[simp]
theorem xylamYOneAlpha_two_mul_add_one {R : Type*} [CommRing R] (x lam : R) (k : ℕ) :
    xylamYOneAlpha x lam (2 * k + 1) = (lam + (k : R)) * (x + (k : R)) := by
  rw [xylamYOneAlpha_def]; dsimp only
  rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem xylamYOneAlpha_two_mul_add_two {R : Type*} [CommRing R] (x lam : R) (k : ℕ) :
    xylamYOneAlpha x lam (2 * k + 2) = (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) + lam) := by
  rw [xylamYOneAlpha_def]; dsimp only
  rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = λ^2 x^2`, `δ_m = 0` for `m ≥ 2`) for `y = +1`
(Appendix A, L12182). -/
def xylamYOneDelta {R : Type*} [CommRing R] (x lam : R) (m : ℕ) : R :=
  if m = 1 then lam ^ 2 * x ^ 2 else 0

theorem xylamYOneDelta_def {R : Type*} [CommRing R] (x lam : R) (m : ℕ) :
    xylamYOneDelta x lam m = if m = 1 then lam ^ 2 * x ^ 2 else 0 := by rfl

@[simp] theorem xylamYOneDelta_one {R : Type*} [CommRing R] (x lam : R) :
    xylamYOneDelta x lam 1 = lam ^ 2 * x ^ 2 := by simp [xylamYOneDelta_def]

@[simp] theorem xylamYOneDelta_add_two {R : Type*} [CommRing R] (x lam : R) (k : ℕ) :
    xylamYOneDelta x lam (k + 2) = 0 := by
  rw [xylamYOneDelta_def, ite_eq_right_iff.mpr (by omega)]

/-- J-fraction partial-numerator sequence `β_n = (λ + n - 1)(λ + n)(x + n - 1)(x + n - 1 + λ)`
for `y = +1` (Appendix A, L12186). -/
def xylamYOneBeta {R : Type*} [CommRing R] (x lam : R) (n : ℕ) : R :=
  (lam + ((n - 1 : ℕ) : R)) * (lam + (n : R)) * (x + ((n - 1 : ℕ) : R)) *
    (x + ((n - 1 : ℕ) : R) + lam)

/-- J-fraction partial-denominator sequence `γ₀ = λ x (1 + λ x)`,
`γ_n = (λ + n)(λ + 2n - 1 + 2x)` (`n ≥ 1`) for `y = +1` (Appendix A, L12184--12185). -/
def xylamYOneGamma {R : Type*} [CommRing R] (x lam : R) : ℕ → R
  | 0 => lam * x * (1 + lam * x)
  | n + 1 => (lam + ((n + 1 : ℕ) : R)) * (lam + 2 * ((n + 1 : ℕ) : R) - 1 + 2 * x)

/-- **Appendix A (`y = +1` T-fraction, L12175--12182)**: generating series of `xylamPoly x 1 lam`
via Theorem 4.2. -/
theorem xylamPoly_y_one_tFraction {R : Type*} [CommRing R] (x lam : R) :
    PowerSeries.mk (xylamPoly x 1 lam) =
      tFraction (xylamYOneAlpha x lam) (xylamYOneDelta x lam) := by
  have heq : (fun n ↦ xylamPoly x (1 : R) lam n) =
      fun n ↦ secondPoly x x 1 1 1 1 1 1 1 1 x x lam n := by
    ext n
    rw [xylamPoly_eq_secondConjPoly, secondConjPoly_def, secondPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, mul_one]
  rw [funext (fun n ↦ congrFun heq n), secondPoly_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, secondAlpha_two_mul_add_one,
        xylamYOneAlpha_two_mul_add_one]
      simp only [mul_one]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondAlpha_two_mul_add_two,
        xylamYOneAlpha_two_mul_add_two]
      simp only [mul_one]; push_cast; ring
  · rcases m with _ | m
    · simp; ring
    · simp

/-- **Appendix A (`y = +1` J-fraction, L12183--12186)**: contraction of
`xylamPoly_y_one_tFraction`. -/
theorem xylamPoly_y_one_jFraction {R : Type*} [CommRing R] (x lam : R) :
    PowerSeries.mk (xylamPoly x 1 lam) =
      jFraction (xylamYOneBeta x lam) (xylamYOneGamma x lam) := by
  rw [xylamPoly_y_one_tFraction]
  refine tFraction_even_contraction
    (fun k ↦ by rw [show 2 * (k + 1) = k * 2 + 2 by ring, xylamYOneDelta_add_two])
    (by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, xylamYOneAlpha_two_mul_add_one, xylamYOneDelta_one]
        simp only [xylamYOneGamma, Nat.cast_zero, add_zero]; ring)
    (fun n ↦ by
      rw [xylamYOneAlpha_two_mul_add_two, show 2 * n + 3 = 2 * (n + 1) + 1 by omega,
        xylamYOneAlpha_two_mul_add_one, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
        xylamYOneDelta_add_two]
      simp only [xylamYOneGamma]; push_cast; ring)
    fun n ↦ by
      rw [xylamYOneAlpha_two_mul_add_one, xylamYOneAlpha_two_mul_add_two]
      simp only [xylamYOneBeta, Nat.add_sub_cancel]; push_cast; ring

end AppendixAXOneYOne

end

end Papers.arxiv_2212_07232
