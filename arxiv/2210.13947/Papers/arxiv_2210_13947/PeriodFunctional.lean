module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Papers.arxiv_2210_13947.FermatSeries

/-!
# Formal Period Linear Functional and Derivative Identities

Formalization under standard Lean axioms of the formal period linear functional
`periodFunctional k` on `MvPolynomial (Fin 4) SeriesRing`, where
`SeriesRing := MvPowerSeries CubicExponent (CyclotomicField 6 ℚ)`:

- `periodFunctional k (X i * X j) = pSeries k i j`,
- the formal Jacobian integration-by-parts identity
  `periodFunctional k (pderiv s cubicSeriesPoly * H) = periodFunctional k (pderiv s H)`, and
- the parameter-differentiation law
  `pderiv α (periodFunctional k Q) = periodFunctional k (polyTDeriv α Q + x^α * Q)`.

## Main declarations

- `Papers.«arxiv-2210.13947».SeriesRing`, `Papers.«arxiv-2210.13947».IsAdmVec`,
  `Papers.«arxiv-2210.13947».phiCoeff`, `Papers.«arxiv-2210.13947».psiSeries`,
  `Papers.«arxiv-2210.13947».periodFunctional`, `Papers.«arxiv-2210.13947».cubicSeriesPoly`,
  `Papers.«arxiv-2210.13947».polyTDeriv`.
- `Papers.«arxiv-2210.13947».periodFunctional_X_mul_X`,
  `Papers.«arxiv-2210.13947».periodFunctional_pderiv_cubicSeries_mul`,
  `Papers.«arxiv-2210.13947».pderiv_periodFunctional`.

## Source correspondence

In `main.tex` (Theorem `\ref{main}` and Section 2):

- Formal period series `\eqref{15.12.16-2022}` and `\eqref{TheLastMistake2017}`:
  `phiCoeff`, `psiSeries`, `periodFunctional`, `periodFunctional_X_mul_X`.
- Griffiths residue Jacobian integration by parts and `t`-differentiation:
  `periodFunctional_pderiv_cubicSeries_mul`, `pderiv_periodFunctional`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

/-- Formal multivariate power-series ring `ℚ(ζ₆)[[t_α : α ∈ I]]`. -/
abbrev SeriesRing : Type := MvPowerSeries CubicExponent (CyclotomicField 6 ℚ)

section PeriodFunctional

/-- General admissibility condition on a combined exponent vector `δ : Fin 4 → ℕ`. -/
def IsAdmVec (k : FermatLineIndex) (δ : Fin 4 → ℕ) : Prop :=
  (δ 0 + 1) % 3 + (δ k.mCoord + 1) % 3 = 3 ∧
  (δ k.nCoord + 1) % 3 + (δ k.lCoord + 1) % 3 = 3

/-- Definitional unfolding of `IsAdmVec`. -/
theorem isAdmVec_def (k : FermatLineIndex) (δ : Fin 4 → ℕ) :
    IsAdmVec k δ =
      ((δ 0 + 1) % 3 + (δ k.mCoord + 1) % 3 = 3 ∧
        (δ k.nCoord + 1) % 3 + (δ k.lCoord + 1) % 3 = 3) := rfl

instance (k : FermatLineIndex) (δ : Fin 4 → ℕ) : Decidable (IsAdmVec k δ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Equivalence with `IsAdmissibleExponent` on `betaMat i j + aStar a`. -/
theorem isAdmVec_betaMat_add_aStar (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent →₀ ℕ) :
    IsAdmVec k (betaMat i j + aStar a) ↔ IsAdmissibleExponent k i j a := by
  rw [isAdmVec_def, isAdmissibleExponent_iff_mod]
  rfl

/-- Exhaustive coordinate split `s ∈ {0, k.mCoord, k.nCoord, k.lCoord}` on `Fin 4`. -/
theorem fin4_coords_cases (k : FermatLineIndex) (s : Fin 4) :
    s = 0 ∨ s = k.mCoord ∨ s = k.nCoord ∨ s = k.lCoord := by
  generalize hu_eq : k.perm.symm s = u
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using (congrArg k.perm hu_eq.symm).symm)
  · exact Or.inr (Or.inl (by simpa using (congrArg k.perm hu_eq.symm).symm))
  · exact Or.inr (Or.inr (Or.inl (by simpa using (congrArg k.perm hu_eq.symm).symm)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using (congrArg k.perm hu_eq.symm).symm)))

/-- Unnormalized scalar period coefficient `φ_k(δ) ∈ ℚ(ζ₆)` at exponent `δ : Fin 4 → ℕ`. -/
noncomputable def phiCoeff (k : FermatLineIndex) (δ : Fin 4 → ℕ) : CyclotomicField 6 ℚ :=
  if IsAdmVec k δ then
    algebraMap ℚ (CyclotomicField 6 ℚ)
      (∏ s : Fin 4, fallingRatProd (((δ s + 1 : ℕ) : ℚ) / 3)) *
      k.ζ₁ ^ modThree (δ 0 + 1 : ℕ) *
      k.ζ₂ ^ modThree (δ k.nCoord + 1 : ℕ)
  else 0

/-- Definitional unfolding of `phiCoeff`. -/
theorem phiCoeff_def (k : FermatLineIndex) (δ : Fin 4 → ℕ) :
    phiCoeff k δ =
      if IsAdmVec k δ then
        algebraMap ℚ (CyclotomicField 6 ℚ)
          (∏ s : Fin 4, fallingRatProd (((δ s + 1 : ℕ) : ℚ) / 3)) *
          k.ζ₁ ^ modThree (δ 0 + 1 : ℕ) *
          k.ζ₂ ^ modThree (δ k.nCoord + 1 : ℕ)
      else 0 := rfl

private lemma isAdmVec_add_single_three (k : FermatLineIndex) (δ : Fin 4 → ℕ) (s : Fin 4) :
    IsAdmVec k (δ + (Pi.single s 3 : Fin 4 → ℕ)) ↔ IsAdmVec k δ := by
  have hmod (t : Fin 4) :
      ((δ + (Pi.single s 3 : Fin 4 → ℕ)) t + 1) % 3 = (δ t + 1) % 3 := by
    by_cases hts : t = s
    · subst hts; rw [Pi.add_apply, Pi.single_eq_same]; omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hts, add_zero]
  simp only [isAdmVec_def, hmod]

/-- When `δ s = 0`, `phiCoeff k (δ + Pi.single s 2) = 0`. -/
theorem phiCoeff_add_single_two_of_zero (k : FermatLineIndex) {δ : Fin 4 → ℕ} {s : Fin 4}
    (hs : δ s = 0) : phiCoeff k (δ + (Pi.single s 2 : Fin 4 → ℕ)) = 0 := by
  rw [phiCoeff_def, ite_eq_right]
  intro hadm
  have h0m := hadm.1; have hnl := hadm.2
  have h3 : ((δ + (Pi.single s 2 : Fin 4 → ℕ)) s + 1) % 3 = 0 := by
    rw [Pi.add_apply, Pi.single_eq_same, hs]
  rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
  · rw [h3, zero_add] at h0m; omega
  · rw [h3, add_zero] at h0m; omega
  · rw [h3, zero_add] at hnl; omega
  · rw [h3, add_zero] at hnl; omega

/-- Degree-3 Fermat shift identity on `phiCoeff`:
`3 * phiCoeff k (δ + Pi.single s 3) = (δ s + 1) * phiCoeff k δ`. -/
theorem three_mul_phiCoeff_add_single_three (k : FermatLineIndex) (δ : Fin 4 → ℕ) (s : Fin 4) :
    (3 : CyclotomicField 6 ℚ) * phiCoeff k (δ + (Pi.single s 3 : Fin 4 → ℕ)) =
      ((δ s + 1 : ℕ) : CyclotomicField 6 ℚ) * phiCoeff k δ := by
  rw [phiCoeff_def, phiCoeff_def]
  have hadm_eq := isAdmVec_add_single_three k δ s
  by_cases hadm : IsAdmVec k δ
  · rw [ite_eq_left (hadm_eq.mpr hadm), ite_eq_left hadm]
    have hmod (t : Fin 4) :
        modThree ((δ + (Pi.single s 3 : Fin 4 → ℕ)) t + 1 : ℕ) = modThree (δ t + 1 : ℕ) := by
      rw [modThree_natCast, modThree_natCast]
      by_cases hts : t = s
      · subst hts; rw [Pi.add_apply, Pi.single_eq_same]; omega
      · rw [Pi.add_apply, Pi.single_eq_of_ne hts, add_zero]
    have hprod_rat :
        (3 : ℚ) *
            ∏ t : Fin 4,
              fallingRatProd ((((δ + (Pi.single s 3 : Fin 4 → ℕ)) t + 1 : ℕ) : ℚ) / 3) =
          ((δ s + 1 : ℕ) : ℚ) *
            ∏ t : Fin 4, fallingRatProd (((δ t + 1 : ℕ) : ℚ) / 3) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
      have hrest :
          ∏ t ∈ Finset.univ.erase s,
              fallingRatProd ((((δ + (Pi.single s 3 : Fin 4 → ℕ)) t + 1 : ℕ) : ℚ) / 3) =
            ∏ t ∈ Finset.univ.erase s, fallingRatProd (((δ t + 1 : ℕ) : ℚ) / 3) := by
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase ht), add_zero]
      rw [hrest, Pi.add_apply, Pi.single_eq_same]
      have hstep : (((δ s + 3 + 1 : ℕ) : ℚ) / 3) = (((δ s + 1 : ℕ) : ℚ) / 3) + 1 := by
        push_cast; ring
      rw [hstep, fallingRatProd_add_one (by positivity)]
      ring
    have hprod_K := congrArg (algebraMap ℚ (CyclotomicField 6 ℚ)) hprod_rat
    simp only [map_mul, map_ofNat, map_natCast] at hprod_K
    rw [hmod 0, hmod k.nCoord, ← mul_assoc (3 : CyclotomicField 6 ℚ),
      ← mul_assoc (3 : CyclotomicField 6 ℚ), hprod_K,
      mul_assoc ((δ s + 1 : ℕ) : CyclotomicField 6 ℚ),
      mul_assoc ((δ s + 1 : ℕ) : CyclotomicField 6 ℚ)]
  · rw [ite_eq_right (fun h ↦ hadm (hadm_eq.mp h)), ite_eq_right hadm, mul_zero, mul_zero]

private def subSingle (δ : Fin 4 → ℕ) (s : Fin 4) : Fin 4 → ℕ :=
  fun i ↦ if i = s then δ i - 1 else δ i

private lemma three_mul_phiCoeff_add_single_two (k : FermatLineIndex) (δ : Fin 4 → ℕ)
    (s : Fin 4) :
    (3 : CyclotomicField 6 ℚ) * phiCoeff k (δ + (Pi.single s 2 : Fin 4 → ℕ)) =
      if 1 ≤ δ s then (δ s : CyclotomicField 6 ℚ) * phiCoeff k (subSingle δ s) else 0 := by
  by_cases hs : 1 ≤ δ s
  · rw [ite_eq_left hs]
    have hsplit :
        δ + (Pi.single s 2 : Fin 4 → ℕ) = subSingle δ s + (Pi.single s 3 : Fin 4 → ℕ) := by
      ext i; by_cases hi : i = s
      · subst hi; simp [subSingle]; omega
      · simp [subSingle, hi]
    have hs1 : subSingle δ s s + 1 = δ s := by simp [subSingle]; omega
    rw [hsplit, three_mul_phiCoeff_add_single_three, hs1]
  · have h0 : δ s = 0 := by omega
    rw [ite_eq_right hs, phiCoeff_add_single_two_of_zero k h0, mul_zero]

/-- Formal period power series `ψ_k(γ) ∈ ℚ(ζ₆)[[t]]` attached to any monomial exponent `γ`. -/
noncomputable def psiSeries (k : FermatLineIndex) (γ : Fin 4 → ℕ) : SeriesRing :=
  fun a ↦
    algebraMap ℚ (CyclotomicField 6 ℚ) (∏ α : CubicExponent, ((a α).factorial : ℚ))⁻¹ *
      phiCoeff k (γ + aStar a)

/-- Coefficient formula for `psiSeries`. -/
@[simp, grind =]
theorem coeff_psiSeries (k : FermatLineIndex) (γ : Fin 4 → ℕ) (a : CubicExponent →₀ ℕ) :
    MvPowerSeries.coeff a (psiSeries k γ) =
      algebraMap ℚ (CyclotomicField 6 ℚ) (∏ α : CubicExponent, ((a α).factorial : ℚ))⁻¹ *
        phiCoeff k (γ + aStar a) := rfl

/-- On quadratic monomials `betaMat i j`, `psiSeries k (betaMat i j)` equals `pSeries k i j`. -/
theorem psiSeries_betaMat (k : FermatLineIndex) (i j : Fin 4) :
    psiSeries k (betaMat i j) = pSeries k i j := by
  ext a
  rw [coeff_psiSeries, coeff_pSeries, pCoeff_def, phiCoeff_def]
  have heq := isAdmVec_betaMat_add_aStar k i j a
  by_cases hadm : IsAdmissibleExponent k i j a
  · rw [ite_eq_left (heq.mpr hadm), ite_eq_left hadm]
    simp only [map_mul, Pi.add_apply, mul_assoc]
  · rw [ite_eq_right (fun h ↦ hadm (heq.mp h)), ite_eq_right hadm, mul_zero]

private lemma aStar_add_single_one (a : CubicExponent →₀ ℕ) (α : CubicExponent) :
    aStar (a + Finsupp.single α (1 : ℕ)) = aStar a + α.1 := by
  ext s
  simp only [Pi.add_apply, aStar_apply, Finsupp.coe_add, add_mul, Finset.sum_add_distrib]
  have hsingle : (∑ β : CubicExponent, (Finsupp.single α (1 : ℕ) β) * β.1 s) = α.1 s := by
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; rw [Finsupp.single_eq_of_ne hβα, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ α)).elim
  rw [hsingle]

/-- Parameter derivative `∂_{t_α} ψ_k(γ) = ψ_k(γ + α)` in `SeriesRing`. -/
theorem pderiv_psiSeries (k : FermatLineIndex) (γ : Fin 4 → ℕ) (α : CubicExponent) :
    MvPowerSeries.pderiv α (psiSeries k γ) = psiSeries k (γ + α.1) := by
  ext a
  rw [MvPowerSeries.coeff_pderiv, coeff_psiSeries, coeff_psiSeries, aStar_add_single_one]
  have hfac_rat :
      (∏ β : CubicExponent, (((a + Finsupp.single α (1 : ℕ)) β).factorial : ℚ))⁻¹ *
          ((a α + 1 : ℕ) : ℚ) =
        (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
    have hrest :
        ∏ β ∈ Finset.univ.erase α, (((a + Finsupp.single α (1 : ℕ)) β).factorial : ℚ) =
          ∏ β ∈ Finset.univ.erase α, ((a β).factorial : ℚ) := by
      refine Finset.prod_congr rfl fun β hβ ↦ ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hβ), add_zero]
    rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul]
    have ha1 : ((a α + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfac0 : ((a α).factorial : ℚ) ≠ 0 := by positivity
    have hprod0 : (∏ β ∈ Finset.univ.erase α, ((a β).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    field_simp [ha1, hfac0, hprod0]
  have hfac := congrArg (algebraMap ℚ (CyclotomicField 6 ℚ)) hfac_rat
  simp only [map_mul, map_natCast] at hfac
  rw [Nat.cast_add, Nat.cast_one] at hfac
  have hassoc : γ + (aStar a + α.1) = γ + α.1 + aStar a := by
    ext s; simp only [Pi.add_apply]; omega
  rw [hassoc, mul_right_comm _ (phiCoeff k (γ + α.1 + aStar a)), hfac]

/-- Universal cubic family polynomial `F_t(x) = ∑ x_i³ - ∑ t_α x^α` over `SeriesRing`. -/
noncomputable def cubicSeriesPoly : MvPolynomial (Fin 4) SeriesRing :=
  cubicFamilyPoly MvPowerSeries.X

/-- Definitional unfolding of `cubicSeriesPoly`. -/
theorem cubicSeriesPoly_def :
    cubicSeriesPoly = cubicFamilyPoly (MvPowerSeries.X : CubicExponent → SeriesRing) := rfl

/-- Formal `SeriesRing`-linear period functional `Ψ_k : SeriesRing[x] →ₗ[SeriesRing] SeriesRing`
sending `x^γ` to `psiSeries k γ`. -/
noncomputable def periodFunctional (k : FermatLineIndex) :
    MvPolynomial (Fin 4) SeriesRing →ₗ[SeriesRing] SeriesRing where
  toFun P := ∑ e ∈ P.support, P.coeff e * psiSeries k e
  map_add' P Q := by
    classical
    have hP : ∑ e ∈ P.support, P.coeff e * psiSeries k e =
        ∑ e ∈ P.support ∪ Q.support, P.coeff e * psiSeries k e :=
      Finset.sum_subset Finset.subset_union_left fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    have hQ : ∑ e ∈ Q.support, Q.coeff e * psiSeries k e =
        ∑ e ∈ P.support ∪ Q.support, Q.coeff e * psiSeries k e :=
      Finset.sum_subset Finset.subset_union_right fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    have hPQ : ∑ e ∈ (P + Q).support, (P + Q).coeff e * psiSeries k e =
        ∑ e ∈ P.support ∪ Q.support, (P + Q).coeff e * psiSeries k e :=
      Finset.sum_subset MvPolynomial.support_add fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [AddMonoidAlgebra.coeff_add, add_mul]
  map_smul' c P := by
    classical
    have hsmul : ∑ e ∈ (c • P).support, (c • P).coeff e * psiSeries k e =
        ∑ e ∈ P.support, (c • P).coeff e * psiSeries k e :=
      Finset.sum_subset MvPolynomial.support_smul fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    rw [RingHom.id_apply, hsmul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Value of `periodFunctional k` on a monomial `MvPolynomial.monomial e r`. -/
@[simp]
theorem periodFunctional_monomial (k : FermatLineIndex) (e : Fin 4 →₀ ℕ) (r : SeriesRing) :
    periodFunctional k (MvPolynomial.monomial e r) = r * psiSeries k e := by
  classical
  change ∑ m ∈ (MvPolynomial.monomial e r).support,
    (MvPolynomial.monomial e r).coeff m * psiSeries k m = r * psiSeries k e
  rw [MvPolynomial.support_monomial]
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr]

/-- Value of `periodFunctional k` on `X i * X j` equals `pSeries k i j`. -/
@[simp]
theorem periodFunctional_X_mul_X (k : FermatLineIndex) (i j : Fin 4) :
    periodFunctional k (MvPolynomial.X i * MvPolynomial.X j) = pSeries k i j := by
  have hmul : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 4) SeriesRing) =
      MvPolynomial.monomial (Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 1 := by
    rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin 4) SeriesRing),
      ← pow_one (MvPolynomial.X j : MvPolynomial (Fin 4) SeriesRing),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hfun : ⇑(Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) = betaMat i j := by
    ext s; simp [betaMat_def, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [hmul, periodFunctional_monomial, one_mul, hfun, psiSeries_betaMat]

private lemma coeff_X_mul_psiSeries_single (k : FermatLineIndex) (γ : Fin 4 → ℕ)
    (α : CubicExponent) (s : Fin 4) (a : CubicExponent →₀ ℕ) :
    ((α.1 s : CyclotomicField 6 ℚ) *
      MvPowerSeries.coeff a
        (MvPowerSeries.X α * psiSeries k (subSingle (γ + α.1) s))) =
      ((a α * α.1 s : ℕ) : CyclotomicField 6 ℚ) *
        algebraMap ℚ (CyclotomicField 6 ℚ) (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ *
          phiCoeff k (subSingle (γ + aStar a) s) := by
  by_cases hαs : α.1 s = 0
  · simp [hαs]
  by_cases ha : Finsupp.single α (1 : ℕ) ≤ a
  · have ha_pos : 1 ≤ a α := by simpa using ha α
    have hαs_pos : 1 ≤ α.1 s := Nat.pos_of_ne_zero hαs
    have haStar : subSingle (γ + α.1) s + aStar (a - Finsupp.single α (1 : ℕ)) =
        subSingle (γ + aStar a) s := by
      have hstar : aStar (a - Finsupp.single α (1 : ℕ)) + α.1 = aStar a := by
        rw [← aStar_add_single_one, tsub_add_cancel_of_le ha]
      ext i
      have hsum := congrFun hstar i
      by_cases hi : i = s
      · subst hi
        simp [subSingle] at hsum ⊢
        omega
      · simp [subSingle, hi] at hsum ⊢
        omega
    have hfac_rat :
        (α.1 s : ℚ) *
            (∏ β : CubicExponent, (((a - Finsupp.single α (1 : ℕ)) β).factorial : ℚ))⁻¹ =
          ((a α * α.1 s : ℕ) : ℚ) *
            (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
      have hrest :
          ∏ β ∈ Finset.univ.erase α, (((a - Finsupp.single α (1 : ℕ)) β).factorial : ℚ) =
            ∏ β ∈ Finset.univ.erase α, ((a β).factorial : ℚ) := by
        refine Finset.prod_congr rfl fun β hβ ↦ ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hβ), tsub_zero]
      rw [hrest, Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hfac_a : (a α).factorial = a α * (a α - 1).factorial := by
        cases h : a α with
        | zero => omega
        | succ m => rw [Nat.factorial_succ, Nat.succ_sub_one]
      rw [hfac_a, Nat.cast_mul]
      have ha_ne : (a α : ℚ) ≠ 0 := by positivity
      have hsub_ne : ((a α - 1).factorial : ℚ) ≠ 0 := by positivity
      have hprod_ne : (∏ β ∈ Finset.univ.erase α, ((a β).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
      push_cast; field_simp [ha_ne, hsub_ne, hprod_ne]
    have hfac := congrArg (algebraMap ℚ (CyclotomicField 6 ℚ)) hfac_rat
    simp only [map_mul, map_natCast] at hfac
    have hX : (MvPowerSeries.X α : SeriesRing) =
        MvPowerSeries.monomial (Finsupp.single α (1 : ℕ)) 1 := rfl
    rw [hX, MvPowerSeries.coeff_monomial_mul, ite_eq_left ha, one_mul, coeff_psiSeries, haStar,
      ← mul_assoc _ (algebraMap ℚ _ _), hfac, mul_assoc]
  · have ha0 : a α = 0 := by
      by_contra hne
      apply ha; intro β
      by_cases hβα : β = α
      · subst hβα; simp; omega
      · simp [Finsupp.single_eq_of_ne hβα]
    have hX : (MvPowerSeries.X α : SeriesRing) =
        MvPowerSeries.monomial (Finsupp.single α (1 : ℕ)) 1 := rfl
    rw [hX, MvPowerSeries.coeff_monomial_mul, ite_eq_right ha, mul_zero, ha0, zero_mul,
      Nat.cast_zero, zero_mul, zero_mul]

private lemma periodFunctional_pderiv_cubicSeries_monomial (k : FermatLineIndex)
    (s : Fin 4) (e : Fin 4 →₀ ℕ) :
    periodFunctional k
        (MvPolynomial.pderiv s cubicSeriesPoly * MvPolynomial.monomial e 1) =
      periodFunctional k (MvPolynomial.pderiv s (MvPolynomial.monomial e (1 : SeriesRing))) := by
  have hp_cubic :
      MvPolynomial.pderiv s cubicSeriesPoly =
        3 * MvPolynomial.X s ^ 2 -
          ∑ α : CubicExponent, MvPolynomial.C (MvPowerSeries.X α) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1 - Finsupp.single s (1 : ℕ))
              (α.1 s : SeriesRing) := by
    rw [cubicSeriesPoly_def, cubicFamilyPoly_def, map_sub, MvPolynomial.pderiv_fermatPoly,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_monomial, one_mul,
      Finsupp.equivFunOnFinite_symm_apply_apply]
  have h1 :
      (3 * MvPolynomial.X s ^ 2 : MvPolynomial (Fin 4) SeriesRing) *
          MvPolynomial.monomial e 1 =
        MvPolynomial.monomial (e + Finsupp.single s (2 : ℕ)) 3 := by
    have hX2 : (3 * MvPolynomial.X s ^ 2 : MvPolynomial (Fin 4) SeriesRing) =
        MvPolynomial.monomial (Finsupp.single s (2 : ℕ)) 3 := by
      rw [MvPolynomial.X_pow_eq_monomial,
        (map_ofNat MvPolynomial.C 3).symm,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hX2, MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
  rw [hp_cubic, sub_mul, map_sub, h1, periodFunctional_monomial, Finset.sum_mul, map_sum]
  ext a
  have hcoe :
      ⇑(e + Finsupp.single s (2 : ℕ)) = ⇑e + (Pi.single s 2 : Fin 4 → ℕ) := by
    ext i; by_cases hi : i = s
    · subst hi; simp
    · simp [Finsupp.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
  rw [map_sub, (map_ofNat (MvPowerSeries.C : CyclotomicField 6 ℚ →+* SeriesRing) 3).symm,
    MvPowerSeries.coeff_C_mul, coeff_psiSeries, hcoe]
  have hadd_assoc : ⇑e + (Pi.single s 2 : Fin 4 → ℕ) + aStar a =
      (⇑e + aStar a) + (Pi.single s 2 : Fin 4 → ℕ) := by
    ext i; simp only [Pi.add_apply]; omega
  rw [hadd_assoc, mul_left_comm (3 : CyclotomicField 6 ℚ) (algebraMap ℚ _ _) (phiCoeff _ _),
    three_mul_phiCoeff_add_single_two]
  have hrhs_coeff :
      MvPowerSeries.coeff a
          (periodFunctional k (MvPolynomial.pderiv s (MvPolynomial.monomial e (1 : SeriesRing)))) =
        (e s : CyclotomicField 6 ℚ) *
          algebraMap ℚ (CyclotomicField 6 ℚ) (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ *
            phiCoeff k (subSingle (⇑e + aStar a) s) := by
    rw [MvPolynomial.pderiv_monomial, one_mul, periodFunctional_monomial,
      show ((e s : ℕ) : SeriesRing) = MvPowerSeries.C ((e s : ℕ) : CyclotomicField 6 ℚ) from by
        simp,
      MvPowerSeries.coeff_C_mul, coeff_psiSeries]
    by_cases hes : e s = 0
    · simp [hes]
    · have hsub_e : ⇑(e - Finsupp.single s (1 : ℕ)) + aStar a = subSingle (⇑e + aStar a) s := by
        ext i; by_cases hi : i = s
        · subst hi; simp [subSingle]; omega
        · simp [subSingle, hi]
      rw [hsub_e]; ring
  have hsum_coeff :
      MvPowerSeries.coeff a
          (∑ α : CubicExponent,
            periodFunctional k
              (MvPolynomial.C (MvPowerSeries.X α) *
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm α.1 - Finsupp.single s (1 : ℕ))
                  (α.1 s : SeriesRing) *
                MvPolynomial.monomial e 1)) =
        (aStar a s : CyclotomicField 6 ℚ) *
          algebraMap ℚ (CyclotomicField 6 ℚ) (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ *
            phiCoeff k (subSingle (⇑e + aStar a) s) := by
    rw [map_sum]
    have hterm (α : CubicExponent) :
        MvPowerSeries.coeff a
            (periodFunctional k
              (MvPolynomial.C (MvPowerSeries.X α) *
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm α.1 - Finsupp.single s (1 : ℕ))
                  (α.1 s : SeriesRing) *
                MvPolynomial.monomial e 1)) =
          ((a α * α.1 s : ℕ) : CyclotomicField 6 ℚ) *
            algebraMap ℚ (CyclotomicField 6 ℚ) (∏ β : CubicExponent, ((a β).factorial : ℚ))⁻¹ *
              phiCoeff k (subSingle (⇑e + aStar a) s) := by
      rw [mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.C_mul_monomial, periodFunctional_monomial]
      by_cases hαs : α.1 s = 0
      · simp [hαs]
      · have hexp :
            ⇑(Finsupp.equivFunOnFinite.symm α.1 - Finsupp.single s (1 : ℕ) + e) =
              subSingle (⇑e + α.1) s := by
          ext i; by_cases hi : i = s
          · subst hi; simp [subSingle]; omega
          · simp [subSingle, hi, add_comm]
        rw [hexp, mul_comm (MvPowerSeries.X α : SeriesRing) (α.1 s : SeriesRing), mul_assoc,
          show (α.1 s : SeriesRing) = MvPowerSeries.C ((α.1 s : ℕ) : CyclotomicField 6 ℚ) from by
            simp,
          MvPowerSeries.coeff_C_mul]
        exact coeff_X_mul_psiSeries_single k e α s a
    simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, ← aStar_apply a s]
  rw [hrhs_coeff, hsum_coeff]
  by_cases htot : 1 ≤ (⇑e + aStar a) s
  · rw [ite_eq_left htot]; simp only [Pi.add_apply, Nat.cast_add]; ring
  · have he0 : e s = 0 := by have := htot; simp only [Pi.add_apply] at this; omega
    have ha0 : aStar a s = 0 := by have := htot; simp only [Pi.add_apply] at this; omega
    rw [ite_eq_right htot, he0, ha0]; simp

/-- Jacobian integration-by-parts identity `Ψ_k((∂_{x_s} F_t) H) = Ψ_k(∂_{x_s} H)`. -/
theorem periodFunctional_pderiv_cubicSeries_mul (k : FermatLineIndex) (s : Fin 4)
    (H : MvPolynomial (Fin 4) SeriesRing) :
    periodFunctional k (MvPolynomial.pderiv s cubicSeriesPoly * H) =
      periodFunctional k (MvPolynomial.pderiv s H) := by
  induction H using MvPolynomial.induction_on' with
  | monomial e r =>
    have hm : MvPolynomial.monomial e r =
        MvPolynomial.C r * MvPolynomial.monomial e (1 : SeriesRing) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, mul_left_comm _ (MvPolynomial.C r), MvPolynomial.pderiv_C_mul,
      ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, map_smul,
      periodFunctional_pderiv_cubicSeries_monomial]
  | add P Q ihP ihQ =>
    rw [mul_add, map_add, map_add, map_add, ihP, ihQ]

/-- Coefficientwise parameter partial derivative `∂_{t_α}` on `MvPolynomial (Fin 4) SeriesRing`. -/
noncomputable def polyTDeriv (α : CubicExponent) :
    MvPolynomial (Fin 4) SeriesRing →ₗ[CyclotomicField 6 ℚ] MvPolynomial (Fin 4) SeriesRing where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (MvPowerSeries.pderiv α (P.coeff e))
  map_add' P Q := by
    classical
    have hP : ∑ e ∈ P.support, MvPolynomial.monomial e (MvPowerSeries.pderiv α (P.coeff e)) =
        ∑ e ∈ P.support ∪ Q.support,
          MvPolynomial.monomial e (MvPowerSeries.pderiv α (P.coeff e)) :=
      Finset.sum_subset Finset.subset_union_left fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, map_zero, MvPolynomial.monomial_zero]
    have hQ : ∑ e ∈ Q.support, MvPolynomial.monomial e (MvPowerSeries.pderiv α (Q.coeff e)) =
        ∑ e ∈ P.support ∪ Q.support,
          MvPolynomial.monomial e (MvPowerSeries.pderiv α (Q.coeff e)) :=
      Finset.sum_subset Finset.subset_union_right fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, map_zero, MvPolynomial.monomial_zero]
    have hPQ :
        ∑ e ∈ (P + Q).support,
            MvPolynomial.monomial e (MvPowerSeries.pderiv α ((P + Q).coeff e)) =
          ∑ e ∈ P.support ∪ Q.support,
            MvPolynomial.monomial e (MvPowerSeries.pderiv α ((P + Q).coeff e)) :=
      Finset.sum_subset MvPolynomial.support_add fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, map_zero, MvPolynomial.monomial_zero]
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c P := by
    classical
    have hsmul :
        ∑ e ∈ (c • P).support,
            MvPolynomial.monomial e (MvPowerSeries.pderiv α ((c • P).coeff e)) =
          ∑ e ∈ P.support,
            MvPolynomial.monomial e (MvPowerSeries.pderiv α ((c • P).coeff e)) :=
      Finset.sum_subset MvPolynomial.support_smul fun e _ he ↦ by
        rw [MvPolynomial.notMem_support_iff.mp he, map_zero, MvPolynomial.monomial_zero]
    rw [RingHom.id_apply, hsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.coeff_smul, Derivation.map_smul, MvPolynomial.smul_monomial]

/-- Coefficient formula for `polyTDeriv α`. -/
@[simp]
theorem coeff_polyTDeriv (α : CubicExponent) (P : MvPolynomial (Fin 4) SeriesRing)
    (e : Fin 4 →₀ ℕ) :
    (polyTDeriv α P).coeff e = MvPowerSeries.pderiv α (P.coeff e) := by
  classical
  change (∑ m ∈ P.support, MvPolynomial.monomial m (MvPowerSeries.pderiv α (P.coeff m))).coeff e =
    MvPowerSeries.pderiv α (P.coeff e)
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro m _ hm; simp [hm]
    · intro hne; exact (hne he).elim
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.notMem_support_iff.mp he]
    · intro m hm; simp [show m ≠ e from fun h ↦ he (h ▸ hm)]

/-- `polyTDeriv α` on a monomial. -/
@[simp]
theorem polyTDeriv_monomial (α : CubicExponent) (e : Fin 4 →₀ ℕ) (r : SeriesRing) :
    polyTDeriv α (MvPolynomial.monomial e r) =
      MvPolynomial.monomial e (MvPowerSeries.pderiv α r) := by
  classical
  ext m; rw [coeff_polyTDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- `polyTDeriv α` on a constant polynomial. -/
@[simp]
theorem polyTDeriv_C (α : CubicExponent) (r : SeriesRing) :
    polyTDeriv α (MvPolynomial.C r) = MvPolynomial.C (MvPowerSeries.pderiv α r) := by
  rw [MvPolynomial.C_apply, polyTDeriv_monomial, MvPolynomial.C_apply]

/-- `polyTDeriv α` vanishes on coordinate variables `X s`. -/
@[simp]
theorem polyTDeriv_X (α : CubicExponent) (s : Fin 4) :
    polyTDeriv α (MvPolynomial.X s : MvPolynomial (Fin 4) SeriesRing) = 0 := by
  rw [← pow_one (MvPolynomial.X s : MvPolynomial (Fin 4) SeriesRing),
    MvPolynomial.X_pow_eq_monomial, polyTDeriv_monomial, MvPowerSeries.pderiv_one,
    MvPolynomial.monomial_zero]

/-- Leibniz rule for `polyTDeriv α`. -/
theorem polyTDeriv_mul (α : CubicExponent) (P Q : MvPolynomial (Fin 4) SeriesRing) :
    polyTDeriv α (P * Q) = polyTDeriv α P * Q + P * polyTDeriv α Q := by
  classical
  ext e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_polyTDeriv,
    MvPolynomial.coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  have hswap :
      (∑ x ∈ Finset.antidiagonal e, Q.coeff x.2 * MvPowerSeries.pderiv α (P.coeff x.1)) =
        ∑ x ∈ Finset.antidiagonal e, MvPowerSeries.pderiv α (P.coeff x.1) * Q.coeff x.2 :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hswap]

/-- Parameter derivative of `cubicSeriesPoly` equals `-x^α`. -/
theorem polyTDeriv_cubicSeriesPoly (α : CubicExponent) :
    polyTDeriv α cubicSeriesPoly =
      -MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing) := by
  rw [cubicSeriesPoly_def, cubicFamilyPoly_def, map_sub]
  have hferm :
      polyTDeriv α (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) = 0 := by
    rw [MvPolynomial.fermatPoly_def, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial, polyTDeriv_monomial, MvPowerSeries.pderiv_one,
      MvPolynomial.monomial_zero]
  rw [hferm, zero_sub, map_sum]
  congr 1
  rw [Finset.sum_eq_single α]
  · rw [MvPolynomial.C_mul_monomial, mul_one, polyTDeriv_monomial, MvPowerSeries.pderiv_X_self]
  · intro β _ hβα
    rw [MvPolynomial.C_mul_monomial, mul_one, polyTDeriv_monomial,
      MvPowerSeries.pderiv_X_of_ne hβα, MvPolynomial.monomial_zero]
  · intro hmem; exact (hmem (Finset.mem_univ α)).elim

/-- Exact `t_α`-differentiation rule for `periodFunctional k`:
`∂_{t_α} (Ψ_k(Q)) = Ψ_k(∂_{t_α} Q + x^α Q)`. -/
theorem pderiv_periodFunctional (k : FermatLineIndex) (α : CubicExponent)
    (Q : MvPolynomial (Fin 4) SeriesRing) :
    MvPowerSeries.pderiv α (periodFunctional k Q) =
      periodFunctional k (polyTDeriv α Q +
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1 * Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [periodFunctional_monomial, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_psiSeries,
      map_add, polyTDeriv_monomial, periodFunctional_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, periodFunctional_monomial,
      add_comm (Finsupp.equivFunOnFinite.symm α.1) e,
      show ⇑(e + Finsupp.equivFunOnFinite.symm α.1) = ⇑e + α.1 by ext s; simp]
    ring
  | add P Q ihP ihQ =>
    rw [map_add, map_add, ihP, ihQ, mul_add]
    simp only [map_add]
    ring

end PeriodFunctional

end Papers.arxiv_2210_13947
