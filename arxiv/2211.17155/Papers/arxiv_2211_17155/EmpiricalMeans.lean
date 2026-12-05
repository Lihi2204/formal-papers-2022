module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.EmpiricalChaining
public import Papers.arxiv_2211_17155.Considerations

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Concentration for Empirical Fréchet Means

Formalizes Theorems 1 and 2, extensions to
$\beta \in (0, 2)$, and Equations (4.3)–(4.4) for $\alpha$-power Fréchet means in
$\mathrm{CAT}(0)$ spaces
from Ho Yun and Byeong U. Park (`arXiv:2211.17155`), under standard Lean axioms.

## Source correspondence & errata

Corresponds to `Med-Mean-arXiv.tex`, Section 3, Section 4.2, and
Appendix A.1. In `Med-Mean-arXiv.tex:1304-1317`, Koltchinskii's peeling step omits $\beta \in (0,
1]$ for the polynomial Chebyshev constant $C_\Delta$, and at $\zeta = 1, n \in \{1, 2\}$, $\log n /
\sqrt{n} < 1 / \sqrt{n}$. `thm_fin_conv` and `thm_inf_conv` prove exact constants for
$\beta \in (0, 1]$ (`curvatureRate 1 n = max 1 (Real.log n) / √n`, matching `Real.log n / √n` for
$n \ge 3$ in `thm_inf_conv_log`), while `thm_fin_conv_general` and `thm_inf_conv_general` cover
$\beta \in (0, 2)$.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Negated Function Class Complexity, Countable Reduction, and Tail Bounds -/

section NegatedEmpiricalProcess

/-- Negating every function in $\mathcal{G}$ leaves `empiricalRademacherComplexity` unchanged. -/
theorem empiricalRademacherComplexity_neg_image {α κ : Type*} [Fintype κ]
    (𝒢 : Set (α → ℝ)) (X : κ → α) :
    empiricalRademacherComplexity (Neg.neg '' 𝒢) X = empiricalRademacherComplexity 𝒢 X :=
  empiricalRademacherComplexity_neg 𝒢 X

private lemma centeredDiff_sub_eq {M : Type*} [MeasurableSpace M] {P : Measure M}
    {η : M → M → ℝ} {xStar : M} (hxStar : IsGeneralFrechetMean P η xStar) (x y : M) :
    centeredDiff P η xStar x y = (η x y - η xStar y) - ∫ z, (η x z - η xStar z) ∂P := by
  have h := (isGeneralFrechetMean_iff.mp hxStar).1
  simp only [centeredDiff_apply, centeredFunctional_apply, integral_sub (h x) (h xStar)]; ring

private lemma integral_neg_centeredDiff {M : Type*} [MeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {η : M → M → ℝ} {xStar : M}
    (hxStar : IsGeneralFrechetMean P η xStar) (x : M) :
    ∫ y, (-centeredDiff P η xStar x) y ∂P = 0 := by
  have h := (isGeneralFrechetMean_iff.mp hxStar).1
  simp_rw [Pi.neg_apply, integral_neg, integral_centeredDiff_eq_zero (h x) (h xStar), neg_zero]

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β : ℝ}

private lemma bddAbove_neg_frechet (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hη_meas : ∀ x : M, Measurable (η x))
    (δ : ℝ) {n : ℕ} (X : Fin n → M) :
    BddAbove ((fun f ↦ empiricalExpectation X f - ∫ y, f y ∂P) ''
      (Neg.neg '' frechetFunctionClass P η xStar δ)) :=
  bddAbove_empiricalSupExcess_of_envelope P (κ := Fin n)
    (ℱ := Neg.neg '' frechetFunctionClass P η xStar δ)
    (fun _ ⟨_, hf, he⟩ ↦ by
      rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨z, _, rfl⟩
      exact he ▸ (measurable_centeredDiff P η xStar z (hη_meas z) (hη_meas xStar)).neg)
    ((memLp_frechetEnvelope P hP2 K β δ).integrable one_le_two)
    (fun _ ⟨_, hf, he⟩ y ↦ by simpa only [← he, Pi.neg_apply, abs_neg] using
      abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar hf y) X

/-- On a separable pseudometric space, `empiricalSupExcess` over
`Neg.neg '' frechetFunctionClass P η xStar δ` equals `empiricalSupExcess` over the image of a
countable subset $D \subseteq \mathcal{M}_\eta(\delta)$ containing $x^*$. -/
theorem exists_countable_neg_frechetSublevel_eq_empiricalSupExcess
    [TopologicalSpace.SeparableSpace M] {δ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hη_meas : ∀ x : M, Measurable (η x))
    (hδ : 0 ≤ δ) :
    ∃ D : Set M, D.Countable ∧ xStar ∈ D ∧ D ⊆ frechetSublevel P η xStar δ ∧
      ∀ (n : ℕ) (X : Fin n → M),
        empiricalSupExcess P (Neg.neg '' frechetFunctionClass P η xStar δ) X =
          empiricalSupExcess P (Neg.neg '' (centeredDiff P η xStar '' D)) X := by
  obtain ⟨D, hD_c, hxD, hD_sub, happrox⟩ :=
    exists_countable_frechetSublevel_approx hA1 hA2 hxStar hδ
  refine ⟨D, hD_c, hxD, hD_sub, fun n X ↦ ?_⟩
  have himg_sub : Neg.neg '' (centeredDiff P η xStar '' D) ⊆
      Neg.neg '' frechetFunctionClass P η xStar δ := by
    rw [frechetFunctionClass_def]; exact Set.image_mono (Set.image_mono hD_sub)
  have hbdd := bddAbove_neg_frechet hP2 hA1 hA2 hxStar hη_meas δ X
  refine le_antisymm ?_ (empiricalSupExcess_mono
    ⟨0, ⟨0, ⟨xStar, hxD, centeredDiff_self P η xStar⟩, neg_zero⟩⟩ himg_sub hbdd)
  rw [empiricalSupExcess_def]; refine csSup_le (Set.Nonempty.image _
    ⟨0, ⟨0, zero_mem_frechetFunctionClass P η xStar hδ, neg_zero⟩⟩) ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x₀, hx₀, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x₁, hx₁, hpt⟩ := happrox n X x₀ hx₀ ε hε
  have hle_D : empiricalExpectation X (-centeredDiff P η xStar x₁) ≤
      empiricalSupExcess P (Neg.neg '' (centeredDiff P η xStar '' D)) X := by
    simpa only [integral_neg_centeredDiff hxStar, sub_zero] using
      le_empiricalSupExcess (hbdd.mono (Set.image_mono himg_sub))
        ⟨centeredDiff P η xStar x₁, Set.mem_image_of_mem _ hx₁, rfl⟩
  have hdiff : empiricalExpectation X (-centeredDiff P η xStar x₀) -
      empiricalExpectation X (-centeredDiff P η xStar x₁) ≤ ε := by
    rw [← empiricalExpectation_sub, empiricalExpectation_def, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hε.le]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((-centeredDiff P η xStar x₀) (X i) - (-centeredDiff P η xStar x₁) (X i))
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              |centeredDiff P η xStar x₁ (X i) - centeredDiff P η xStar x₀ (X i)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              simp only [Pi.neg_apply, neg_sub_neg]; exact le_abs_self _)
              (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr hn_pos.le)
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  dsimp only
  rw [integral_neg_centeredDiff hxStar, sub_zero]
  linarith

private lemma empiricalSupExcess_neg_integral_le_of_rad_bound {δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hδ : 0 ≤ δ) (n : ℕ) [NeZero n] {𝒢 : Set (M → ℝ)} (h𝒢_c : 𝒢.Countable)
    (h𝒢_m : ∀ f ∈ 𝒢, Measurable f) (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) {c : ℝ}
    (hc_nn : 0 ≤ c) (hrad : ∀ X : Fin n → M,
      empiricalRademacherComplexity 𝒢 X ≤ c * empiricalL2Dist X (frechetEnvelope P K β δ) 0) :
    ∫ X : Fin n → M, empiricalSupExcess P (Neg.neg '' 𝒢) X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * c * envelopeScale K (frechetStdDev P xStar) β δ := by
  have hH := (memLp_frechetEnvelope P hP2 K β δ).integrable one_le_two
  have h𝒢'_m : ∀ g ∈ Neg.neg '' 𝒢, Measurable g := fun _ ⟨f, hf, h⟩ ↦ h ▸ (h𝒢_m f hf).neg
  have henv : ∀ g ∈ Neg.neg '' 𝒢, ∀ y, |g y| ≤ frechetEnvelope P K β δ y :=
    fun _ ⟨_, hf, he⟩ y ↦ by simpa only [← he, Pi.neg_apply, abs_neg] using
      abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (h𝒢_sub hf) y
  have hsym := integral_empiricalSupExcess_le_two_mul_of_envelope (κ := Fin n) P
    (h𝒢_c.image _) h𝒢'_m hH henv
  rw [populationRademacherComplexity_def] at hsym
  have hmono := integral_mono (integrable_empiricalRademacherComplexity_of_envelope (κ := Fin n) P
    (h𝒢_c.image _) h𝒢'_m hH henv)
    ((integrable_empiricalL2Dist_frechetEnvelope hP2 K β δ n).const_mul c)
    (fun X ↦ by rw [empiricalRademacherComplexity_neg_image]; exact hrad X)
  rw [integral_const_mul] at hmono
  linarith [hmono.trans (mul_le_mul_of_nonneg_left
    (integral_empiricalL2Dist_frechetEnvelope_le hP2 xStar hδ n) hc_nn)]

/-- Expectation bound for `empiricalSupExcess` over a countable negated localized sublevel class
under weak VC-type empirical entropy. -/
theorem empiricalSupExcess_neg_integral_le_of_weakVC {A D δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB1 : HasWeakVCEntropy P η xStar K β A D) (hδ : 0 < δ) (n : ℕ) [NeZero n]
    {𝒢 : Set (M → ℝ)} (h𝒢_count : 𝒢.Countable) (h𝒢_meas : ∀ f ∈ 𝒢, Measurable f)
    (h0 : (0 : M → ℝ) ∈ 𝒢) (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    ∫ X : Fin n → M, empiricalSupExcess P (Neg.neg '' 𝒢) X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      48 * √(A * D / n) * envelopeScale K (frechetStdDev P xStar) β δ :=
  (empiricalSupExcess_neg_integral_le_of_rad_bound hP2 hA1 hA2 hxStar hδ.le n h𝒢_count h𝒢_meas
    h𝒢_sub (by positivity) fun X ↦ empiricalRademacherComplexity_le_of_weakVC hP2 hA1 hA2 hxStar
      hB1 hδ n X h𝒢_count h0 h𝒢_sub).trans_eq (by ring)

/-- Expectation bound for `empiricalSupExcess` over a countable negated localized sublevel class
under curvature entropy. -/
theorem empiricalSupExcess_neg_integral_le_of_curvature {A ζ δ : ℝ}
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hδ : 0 < δ) (n : ℕ) [NeZero n]
    {𝒢 : Set (M → ℝ)} (h𝒢_count : 𝒢.Countable) (h𝒢_meas : ∀ f ∈ 𝒢, Measurable f)
    (h0 : (0 : M → ℝ) ∈ 𝒢) (h𝒢_sub : 𝒢 ⊆ frechetFunctionClass P η xStar δ) :
    ∫ X : Fin n → M, empiricalSupExcess P (Neg.neg '' 𝒢) X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * rademacherConstInf A ζ * curvatureRate ζ n *
        envelopeScale K (frechetStdDev P xStar) β δ := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  exact (empiricalSupExcess_neg_integral_le_of_rad_bound hP2 hA1 hA2 hxStar hδ.le n h𝒢_count
    h𝒢_meas h𝒢_sub (mul_nonneg (rademacherConstInf_pos hB2'.1 hB2'.2.1).le
      (curvatureRate_pos hB2'.2.1 n).le) fun X ↦ empiricalRademacherComplexity_le_of_curvature hP2
      hA1 hA2 hxStar hB2 hδ n X h𝒢_count h0 h𝒢_sub).trans_eq (by ring)

private lemma neg_frechet_rep [TopologicalSpace.SeparableSpace M]
    (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
    (hη_meas : ∀ x : M, Measurable (η x)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ 𝒢 : Set (M → ℝ), 𝒢.Countable ∧ (0 : M → ℝ) ∈ 𝒢 ∧ (∀ f ∈ 𝒢, Measurable f) ∧
      𝒢 ⊆ frechetFunctionClass P η xStar δ ∧ (∀ g ∈ Neg.neg '' 𝒢, Measurable g) ∧
      (∀ g ∈ Neg.neg '' 𝒢, ∀ y, |g y| ≤ frechetEnvelope P K β δ y) ∧ ∀ (n : ℕ) (X : Fin n → M),
        empiricalSupExcess P (Neg.neg '' frechetFunctionClass P η xStar δ) X =
          empiricalSupExcess P (Neg.neg '' 𝒢) X := by
  obtain ⟨D, hD_c, hxD, hD_sub, heq⟩ :=
    exists_countable_neg_frechetSublevel_eq_empiricalSupExcess hP2 hA1 hA2 hxStar hη_meas hδ
  have hsub : centeredDiff P η xStar '' D ⊆ frechetFunctionClass P η xStar δ := by
    rw [frechetFunctionClass_def]; exact Set.image_mono hD_sub
  have hm : ∀ f ∈ centeredDiff P η xStar '' D, Measurable f := fun _ ⟨x, _, hx⟩ ↦
    hx ▸ measurable_centeredDiff P η xStar x (hη_meas x) (hη_meas xStar)
  exact ⟨centeredDiff P η xStar '' D, hD_c.image _, ⟨xStar, hxD, centeredDiff_self P η xStar⟩,
    hm, hsub, fun _ ⟨_, hf, he⟩ ↦ he ▸ (hm _ hf).neg, fun _ ⟨_, hf, he⟩ y ↦ by
      simpa only [← he, Pi.neg_apply, abs_neg] using
        abs_apply_le_frechetEnvelope hP2 hA1 hA2 hxStar (hsub hf) y, heq⟩

end NegatedEmpiricalProcess

/-! ### Dyadic Peeling Machinery -/

section DyadicPeeling

private lemma exists_dyadic_shell {τ δ : ℝ} (hτ : 0 < τ) (hδ : τ ≤ δ) :
    ∃ j : ℕ, (2 : ℝ) ^ j * τ ≤ δ ∧ δ < (2 : ℝ) ^ (j + 1) * τ := by
  classical
  have hex : ∃ k : ℕ, δ / τ < (2 : ℝ) ^ (k + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (δ / τ)
    exact ⟨m, hm.trans_le (by exact_mod_cast (Nat.lt_pow_self one_lt_two).le.trans' m.le_succ)⟩
  refine ⟨Nat.find hex, (le_div_iff₀ hτ).mp ?_, (div_lt_iff₀ hτ).mp (Nat.find_spec hex)⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hj0 | hjpos
  · rw [hj0, pow_zero]; exact (one_le_div hτ).mpr hδ
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    have hmin := Nat.find_min hex (hm ▸ Nat.lt_succ_self m); push Not at hmin
    rwa [hm, Nat.succ_eq_add_one]

private lemma sqrt_mul_rpow_tau_mul {K β R : ℝ} (hK : 0 < K) (hβ0 : 0 < β) (hβ2 : β < 2)
    (hR : 0 ≤ R) :
    √(K * (K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))) ^ β) = K ^ (1 / (2 - β)) * R ^ (β / (2 - β)) ∧
      √(K * (K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))) ^ β) * R =
        K ^ (1 / (2 - β)) * R ^ (2 / (2 - β)) := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  have hsqrt : √(K * (K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))) ^ β) =
      K ^ (1 / (2 - β)) * R ^ (β / (2 - β)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hR _), ← Real.rpow_mul hK.le,
      ← Real.rpow_mul hR, show 1 / (2 - β) * β = β / (2 - β) by ring,
      show 2 / (2 - β) * β = 2 * (β / (2 - β)) by ring, ← mul_assoc,
      ← Real.rpow_one_add' hK.le (by positivity), Real.sqrt_mul (Real.rpow_nonneg hK.le _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hK.le, ← Real.rpow_mul hR,
      show (1 + β / (2 - β)) * (1 / 2 : ℝ) = 1 / (2 - β) by field_simp; ring,
      show 2 * (β / (2 - β)) * (1 / 2 : ℝ) = β / (2 - β) by ring]
  refine ⟨hsqrt, ?_⟩; rw [hsqrt, mul_assoc]
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [Real.zero_rpow (by positivity : 2 / (2 - β) ≠ 0)]
  · rw [← Real.rpow_add_one hRpos.ne', show β / (2 - β) + 1 = 2 / (2 - β) by field_simp; ring]

private lemma envelopeScale_dyadic_eq {K σ β τ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (hτ : 0 < τ)
    (j : ℕ) :
    envelopeScale K σ β ((2 : ℝ) ^ (j + 1) * τ) =
      4 * √(K * τ ^ β) * σ * √(((2 : ℝ) ^ (j + 1)) ^ β) := by
  rw [envelopeScale_def, Real.mul_rpow (by positivity) hτ.le,
    show K * σ ^ 2 * (((2 : ℝ) ^ (j + 1)) ^ β * τ ^ β) =
      (K * τ ^ β) * σ ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ β by ring,
    Real.sqrt_mul (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hτ.le _)) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg hK.le (Real.rpow_nonneg hτ.le _)), Real.sqrt_sq hσ]; ring

private lemma rad_shell_bound {K β σ τ c : ℝ} (hK : 0 < K) (hβ2 : β < 2) (hσ : 0 ≤ σ)
    (hτ : 0 < τ) (hc : 0 ≤ c) (j : ℕ) :
    c * envelopeScale K σ β ((2 : ℝ) ^ (j + 1) * τ) ≤
      8 * c * σ * (√(K * τ ^ β) * (2 : ℝ) ^ j) := by
  have hsq1 : √(((2 : ℝ) ^ (j + 1)) ^ β) ≤ (2 : ℝ) ^ (j + 1) :=
    (Real.sqrt_le_sqrt ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      hβ2.le).trans_eq (Real.rpow_two _))).trans_eq (Real.sqrt_sq (by positivity))
  rw [envelopeScale_dyadic_eq hK hσ hτ j]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 (by positivity)) hc).trans_eq
    (by rw [pow_succ']; ring)

private lemma one_le_inv_sqrt {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) : 1 ≤ (√Δ)⁻¹ :=
  (one_le_inv₀ (Real.sqrt_pos.mpr hΔ.1)).mpr
    ((Real.sqrt_lt' zero_lt_one).mpr (by linarith [hΔ.2] : Δ < 1 ^ 2)).le

private lemma one_le_peeling_rfac {β : ℝ} (hβ2 : β < 2) :
    1 ≤ (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ)) := by
  have h1r : 0 < 1 - (2 : ℝ) ^ (-(2 - β)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  rw [Real.rpow_neg h1r.le]
  exact (one_le_inv₀ (Real.rpow_pos_of_pos h1r _)).mpr
    ((Real.rpow_le_rpow h1r.le (sub_le_self 1 (by positivity)) (by norm_num)).trans_eq
      (Real.one_rpow _))

private abbrev PeelingEvent {M : Type*} [MeasurableSpace M] (P : Measure M) (η l : M → M → ℝ)
    (xStar : M) (K β : ℝ) (n : ℕ) (Δ R : ℝ) : Prop :=
  ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
    ∀ X ∈ E,
      (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))) ∧
      (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
        ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * R ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * R ^ (β / (2 - β)))

private lemma peeling_split_fin {M : Type*} [MeasurableSpace M] {P : Measure M}
    {η l : M → M → ℝ} {xStar : M} {K β : ℝ} {n : ℕ} {Δ C₀ S₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hS₀ : 0 ≤ S₀) (h : PeelingEvent P η l xStar K β n Δ (C₀ * S₀)) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (C₀ * S₀) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (C₀ * S₀) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * C₀ ^ (β / (2 - β)) * S₀ ^ (β / (2 - β))) := by
  rcases h with ⟨E, hEm, hEp, hEb⟩
  exact ⟨E, hEm, hEp, fun X hX ↦ ⟨(hEb X hX).1, fun x hx ↦ ⟨((hEb X hX).2 x hx).1,
    ((hEb X hX).2 x hx).2.trans_eq (by rw [Real.mul_rpow hC₀ hS₀]; ring)⟩⟩⟩

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {P : Measure M} [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
  (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
  (hA2 : HasVarianceInequality P η l xStar K β) (hxStar : IsGeneralFrechetMean P η xStar)
include hP2 hA1 hA2 hxStar

private lemma peeling_of_shell_bounds (hη_meas : ∀ x : M, Measurable (η x))
    (n : ℕ) [NeZero n] {Δ R : ℝ} (hΔ : 0 ≤ Δ) (hR : 0 ≤ R)
    (hshells : 0 < frechetStdDev P xStar → 0 < R ∧
      ∃ p : ℕ → ℝ, (∀ j, 0 ≤ p j) ∧ Summable p ∧ ∑' j, p j ≤ Δ ∧
        ∀ j : ℕ, ∃ E_j : Set (Fin n → M), MeasurableSet E_j ∧
          1 - p j ≤ (Measure.pi fun _ : Fin n ↦ P).real E_j ∧
          ∀ X ∈ E_j, empiricalSupExcess P (Neg.neg '' frechetFunctionClass P η xStar
            ((2 : ℝ) ^ (j + 1) * (K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))))) X <
            (2 : ℝ) ^ j * (K ^ (1 / (2 - β)) * R ^ (2 / (2 - β)))) :
    PeelingEvent P η l xStar K β n Δ R := by
  have hA2' := hasVarianceInequality_iff.mp hA2
  have hxStar' := isGeneralFrechetMean_iff.mp hxStar
  have hA1' := hasQuadrupleInequality_iff.mp hA1
  let τ := K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))
  have hτ_nn : 0 ≤ τ := mul_nonneg (Real.rpow_nonneg hA2'.1.le _) (Real.rpow_nonneg hR _)
  have hex_nn : ∀ x : M, 0 ≤ ∫ y, (η x y - η xStar y) ∂P := fun x ↦ by
    rw [integral_sub (hxStar'.1 x) (hxStar'.1 xStar)]
    have hm := hxStar'.2 x; simp only [frechetObjective_apply] at hm; linarith
  obtain ⟨hsqrt_eq, _⟩ := sqrt_mul_rpow_tau_mul hA2'.1 hA2'.2.1 hA2'.2.2.1 hR
  let μ_n : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ P
  rcases eq_or_lt_of_le (frechetStdDev_nonneg P xStar) with hσ0 | hσ_pos
  · have hs : MeasurableSet {y : M | dist xStar y = 0} :=
      (continuous_const.dist continuous_id).measurable (measurableSet_singleton 0)
    let E : Set (Fin n → M) := {X | ∀ i : Fin n, dist xStar (X i) = 0}
    have hE_m : MeasurableSet E := by
      rw [show E = ⋂ i : Fin n, Function.eval i ⁻¹' {y : M | dist xStar y = 0} by ext; simp [E]]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hs
    have hae0 : ∀ᵐ y ∂P, dist xStar y = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hP2.integrable_dist_sq xStar)).mp (by
          rw [← frechetVariance_def, ← frechetStdDev_sq, ← hσ0, sq, mul_zero])).mono
        fun _ hy ↦ sq_eq_zero_iff.mp hy
    have hc0 : μ_n Eᶜ = 0 := by
      rw [show Eᶜ = ⋃ i : Fin n, Function.eval i ⁻¹' {y : M | dist xStar y = 0}ᶜ by ext; simp [E]]
      refine measure_iUnion_null fun i ↦ ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage
        hs.compl.nullMeasurableSet]
      exact ae_iff.mp hae0
    have hc := measureReal_compl hE_m (μ := μ_n)
    rw [probReal_univ, measureReal_def, hc0, ENNReal.toReal_zero] at hc
    refine ⟨E, hE_m, by linarith, fun X hX ↦ ?_⟩
    have hq0 : ∀ x y : M, dist xStar y = 0 → η x y - η xStar y = η x xStar - η xStar xStar :=
      fun x y hy ↦ by
        have hq := abs_quadruple_le hA1 x xStar y xStar
        rw [dist_comm y xStar, hy, mul_zero] at hq; linarith [abs_nonpos_iff.mp hq]
    have hobj_eq : ∀ x : M, empiricalFrechetObjective X η x - empiricalFrechetObjective X η xStar =
        ∫ y, (η x y - η xStar y) ∂P := fun x ↦ by
      have hint : ∫ y, (η x y - η xStar y) ∂P = η x xStar - η xStar xStar := by
        rw [integral_congr_ae (hae0.mono fun y hy ↦ hq0 x y hy), integral_const, probReal_univ,
          one_smul]
      rw [empiricalFrechetObjective_apply, empiricalFrechetObjective_apply,
        ← empiricalExpectation_sub, empiricalExpectation_def, show (fun i : Fin n ↦
          η x (X i) - η xStar (X i)) = fun _ ↦ ∫ y, (η x y - η xStar y) ∂P from funext fun i ↦
            (hq0 x (X i) (hX i)).trans hint.symm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); field_simp
    refine ⟨fun x ↦ by linarith [hobj_eq x, hex_nn x], fun x hx_le ↦ ?_⟩
    have hex0 : ∫ y, (η x y - η xStar y) ∂P = 0 := by linarith [hobj_eq x, hex_nn x]
    have hl_sq := hA2'.2.2.2 x; rw [hex0, Real.zero_rpow hA2'.2.1.ne', mul_zero] at hl_sq
    exact ⟨hex0.le.trans hτ_nn, (sq_eq_zero_iff.mp (le_antisymm hl_sq (sq_nonneg _))).le.trans
      (mul_nonneg (Real.rpow_nonneg hA2'.1.le _) (Real.rpow_nonneg hR _))⟩
  · obtain ⟨hR_pos, p, hp_nn, hp_sum, hp_le, hsh⟩ := hshells hσ_pos
    have hτ_pos : 0 < τ := mul_pos (Real.rpow_pos_of_pos hA2'.1 _) (Real.rpow_pos_of_pos hR_pos _)
    choose E_sh hE_m hE_p hE_b using hsh; let E : Set (Fin n → M) := ⋂ j : ℕ, E_sh j
    have hE_meas : MeasurableSet E := MeasurableSet.iInter hE_m
    have hE_compl : μ_n Eᶜ ≤ ENNReal.ofReal Δ := by
      rw [show Eᶜ = ⋃ j : ℕ, (E_sh j)ᶜ by simp [E]]
      refine (measure_iUnion_le _).trans ((tsum_le_tsum fun j ↦ ?_).trans (by
        rw [← ENNReal.ofReal_tsum_of_nonneg hp_nn hp_sum]; exact ENNReal.ofReal_le_ofReal hp_le))
      have hc := measureReal_compl (hE_m j) (μ := μ_n); rw [probReal_univ] at hc
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ_n (E_sh j)ᶜ)]
      exact ENNReal.ofReal_le_ofReal (by rw [← measureReal_def]; linarith [hE_p j])
    have hc := measureReal_compl hE_meas (μ := μ_n); rw [probReal_univ] at hc
    have hrc : μ_n.real Eᶜ ≤ Δ := by
      rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_compl).trans_eq
        (ENNReal.toReal_ofReal ((tsum_nonneg hp_nn).trans hp_le))
    refine ⟨E, hE_meas, by linarith, fun X hX ↦ ?_⟩
    have hshell_lt : ∀ (j : ℕ) (x : M), ∫ y, (η x y - η xStar y) ∂P ≤ (2 : ℝ) ^ (j + 1) * τ →
        (empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x) +
          ∫ y, (η x y - η xStar y) ∂P < (2 : ℝ) ^ j * τ := fun j x hx_sub ↦ by
      have hneg : empiricalExpectation X (-centeredDiff P η xStar x) =
          -empiricalExpectation X (centeredDiff P η xStar x) := empiricalExpectation_neg X _
      have hid : empiricalExpectation X (-centeredDiff P η xStar x) -
            ∫ y, (-centeredDiff P η xStar x) y ∂P =
          (empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x) +
            ∫ y, (η x y - η xStar y) ∂P := by
        rw [integral_neg_centeredDiff hxStar, sub_zero, hneg,
          show centeredDiff P η xStar x = fun y ↦ (η x y - η xStar y) -
            ∫ z, (η x z - η xStar z) ∂P from funext (centeredDiff_sub_eq hxStar x),
          empiricalExpectation_sub, empiricalExpectation_const, empiricalExpectation_sub,
          empiricalFrechetObjective_apply, empiricalFrechetObjective_apply]; ring
      rw [← hid]; exact (le_empiricalSupExcess (bddAbove_neg_frechet hP2 hA1 hA2 hxStar hη_meas _ X)
        ⟨centeredDiff P η xStar x, by rw [mem_frechetFunctionClass]; exact ⟨x,
          mem_frechetSublevel.mpr hx_sub, rfl⟩, rfl⟩).trans_lt (hE_b j X (Set.mem_iInter.mp hX j))
    have hge : ∀ x : M, τ ≤ ∫ y, (η x y - η xStar y) ∂P →
        empiricalFrechetObjective X η xStar < empiricalFrechetObjective X η x := fun x hδx ↦ by
      obtain ⟨_, _, hj_lt⟩ := exists_dyadic_shell hτ_pos hδx; linarith [hshell_lt _ x hj_lt.le]
    refine ⟨fun x ↦ ?_, fun x hx_le ↦ ?_⟩
    · by_cases hδx : τ ≤ ∫ y, (η x y - η xStar y) ∂P
      · exact (sub_neg.mpr (hge x hδx)).le.trans hτ_pos.le
      · push Not at hδx
        linarith [hshell_lt 0 x (hδx.le.trans (by norm_num; linarith : τ ≤ (2 : ℝ) ^ (0 + 1) * τ)),
          hex_nn x]
    · have hδx_le : ∫ y, (η x y - η xStar y) ∂P ≤ τ := by by_contra! hgt; linarith [hge x hgt.le]
      refine ⟨hδx_le, ?_⟩; rw [← hsqrt_eq, ← Real.sqrt_sq (hA1'.1 x xStar)]
      exact Real.sqrt_le_sqrt ((hA2'.2.2.2 x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hex_nn x) hδx_le hA2'.2.1.le) hA2'.1.le))

section
variable [hsep : TopologicalSpace.SeparableSpace M] (hη_meas : ∀ x : M, Measurable (η x))
  (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : 0 < Δ)
  (c_rad R : ℝ) (hc_nn : 0 ≤ c_rad) (hR : 0 ≤ R)
  (hE_rad : ∀ δ : ℝ, 0 < δ → ∀ 𝒢 : Set (M → ℝ), 𝒢.Countable → (∀ f ∈ 𝒢, Measurable f) →
    (0 : M → ℝ) ∈ 𝒢 → 𝒢 ⊆ frechetFunctionClass P η xStar δ →
    ∫ X : Fin n → M, empiricalSupExcess P (Neg.neg '' 𝒢) X ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      c_rad * envelopeScale K (frechetStdDev P xStar) β δ)
include hsep hη_meas hΔ hc_nn hR hE_rad

private lemma peeling_le_one_of_rad_bound (hβ : β ≤ 1)
    (hcond : 0 < frechetStdDev P xStar →
      8 * (c_rad + √(2 / ((n : ℝ) * Δ))) * frechetStdDev P xStar < R) :
    PeelingEvent P η l xStar K β n Δ R := by
  have hA2' := hasVarianceInequality_iff.mp hA2
  obtain ⟨_, hsqrt_tau⟩ := sqrt_mul_rpow_tau_mul hA2'.1 hA2'.2.1 hA2'.2.2.1 hR
  refine peeling_of_shell_bounds hP2 hA1 hA2 hxStar hη_meas n hΔ.le hR fun hσ ↦ ?_
  have hR_pos : 0 < R := (mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hc_nn
    (Real.sqrt_pos.mpr (div_pos zero_lt_two
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hΔ))))) hσ).trans (hcond hσ)
  let τ := K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))
  have hτ_pos : 0 < τ := mul_pos (Real.rpow_pos_of_pos hA2'.1 _) (Real.rpow_pos_of_pos hR_pos _)
  let p : ℕ → ℝ := fun j ↦ Δ / (2 : ℝ) ^ (j + 1)
  have hp_eq : p = fun j : ℕ ↦ (Δ / 2) * (2 : ℝ)⁻¹ ^ j := by
    ext j; simp only [p, pow_succ', inv_pow]; ring
  refine ⟨hR_pos, p, fun j ↦ by positivity,
    by rw [hp_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _,
    by rw [hp_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; linarith,
    fun j ↦ ?_⟩
  obtain ⟨𝒢, h𝒢_c, h0, h𝒢_m, h𝒢_sub, hm, henv, heq⟩ := neg_frechet_rep hP2 hA1 hA2 hxStar
    hη_meas (δ := (2 : ℝ) ^ (j + 1) * τ) (by positivity)
  have hprob := measureReal_empiricalSupExcess_le_add_ge_of_envelope (κ := Fin n) P (h𝒢_c.image _)
    hm (memLp_frechetEnvelope P hP2 K β _) henv (envelopeScale_nonneg K (frechetStdDev P xStar) β _)
    (integral_frechetEnvelope_sq_le P hP2 xStar (by positivity)) (by positivity : 0 < p j)
  rw [Fintype.card_fin] at hprob
  have hE_int := hE_rad _ (by positivity) 𝒢 h𝒢_c h𝒢_m h0 h𝒢_sub
  refine ⟨_, measurableSet_le (measurable_empiricalSupExcess P (h𝒢_c.image _) hm) measurable_const,
    hprob, fun X hX ↦ ?_⟩
  have hX' : empiricalSupExcess P (Neg.neg '' frechetFunctionClass P η xStar
      ((2 : ℝ) ^ (j + 1) * τ)) X ≤ (c_rad + √(2 / ((n : ℝ) * p j))) *
        envelopeScale K (frechetStdDev P xStar) β ((2 : ℝ) ^ (j + 1) * τ) := by
    rw [heq n X]; exact hX.trans (by linarith)
  have hM1 := rad_shell_bound hA2'.1 hA2'.2.2.1 hσ.le hτ_pos hc_nn j
  have hsq2 : √((2 : ℝ) ^ (j + 1)) * √(((2 : ℝ) ^ (j + 1)) ^ β) ≤ (2 : ℝ) ^ (j + 1) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ one_le_two) hβ).trans_eq (Real.rpow_one _))) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have hsqp : √(2 / ((n : ℝ) * p j)) = √(2 / ((n : ℝ) * Δ)) * √((2 : ℝ) ^ (j + 1)) := by
    dsimp only [p]
    rw [show 2 / ((n : ℝ) * (Δ / (2 : ℝ) ^ (j + 1))) = (2 / ((n : ℝ) * Δ)) * (2 : ℝ) ^ (j + 1)
      by field_simp, Real.sqrt_mul (by positivity)]
  have hM2 : √(2 / ((n : ℝ) * p j)) * envelopeScale K (frechetStdDev P xStar) β
      ((2 : ℝ) ^ (j + 1) * τ) ≤
      8 * √(2 / ((n : ℝ) * Δ)) * frechetStdDev P xStar * (√(K * τ ^ β) * (2 : ℝ) ^ j) := by
    rw [hsqp, envelopeScale_dyadic_eq hA2'.1 hσ.le hτ_pos j]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq2
      (by positivity : 0 ≤ 4 * √(K * τ ^ β) * frechetStdDev P xStar))
      (Real.sqrt_nonneg _)).trans_eq (by rw [pow_succ']; ring))
  have hlt := (mul_lt_mul_of_pos_right (hcond hσ) (mul_pos (Real.sqrt_pos.mpr
    (mul_pos hA2'.1 (Real.rpow_pos_of_pos hτ_pos _))) (by positivity : (0 : ℝ) < 2 ^ j))).trans_eq
    (by rw [show R * (√(K * τ ^ β) * (2 : ℝ) ^ j) = (2 : ℝ) ^ j * (√(K * τ ^ β) * R) by ring,
      hsqrt_tau])
  rw [add_mul] at hX'; linarith

private lemma peeling_general_of_rad_bound
    (hc1 : 0 < frechetStdDev P xStar → 16 * c_rad * frechetStdDev P xStar ≤ R)
    (hc2 : 0 < frechetStdDev P xStar → 32 * frechetStdDev P xStar / √((n : ℝ) * Δ) *
      (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ)) ≤ R) :
    PeelingEvent P η l xStar K β n Δ R := by
  have hA2' := hasVarianceInequality_iff.mp hA2; have h2β : 0 < 2 - β := sub_pos.mpr hA2'.2.2.1
  obtain ⟨_, hsqrt_tau⟩ := sqrt_mul_rpow_tau_mul hA2'.1 hA2'.2.1 hA2'.2.2.1 hR
  refine peeling_of_shell_bounds hP2 hA1 hA2 hxStar hη_meas n hΔ.le hR fun hσ ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r : ℝ := (2 : ℝ) ^ (-(2 - β))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos (div_pos (mul_pos (by norm_num) hσ)
    (Real.sqrt_pos.mpr (mul_pos hn_pos hΔ))) (Real.rpow_pos_of_pos h1r _)) (hc2 hσ)
  let τ := K ^ (1 / (2 - β)) * R ^ (2 / (2 - β))
  have hτ_pos : 0 < τ := mul_pos (Real.rpow_pos_of_pos hA2'.1 _) (Real.rpow_pos_of_pos hR_pos _)
  let ε : ℕ → ℝ := fun j ↦ (1 / 2) * ((2 : ℝ) ^ j * τ)
  let p : ℕ → ℝ := fun j ↦
    2 * envelopeScale K (frechetStdDev P xStar) β ((2 : ℝ) ^ (j + 1) * τ) ^ 2 / ((n : ℝ) * ε j ^ 2)
  have hKτ_div : K * τ ^ β / τ ^ 2 = (R ^ 2)⁻¹ := by
    have hτp : τ ^ (2 - β) = K * R ^ 2 := by
      dsimp only [τ]
      rw [Real.mul_rpow (Real.rpow_nonneg hA2'.1.le _) (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hA2'.1.le, ← Real.rpow_mul hR_pos.le, one_div_mul_cancel h2β.ne',
        show 2 / (2 - β) * (2 - β) = 2 by field_simp, Real.rpow_one, Real.rpow_two]
    rw [← Real.rpow_two τ, mul_div_assoc, ← Real.rpow_sub hτ_pos, show β - 2 = -(2 - β) by ring,
      Real.rpow_neg hτ_pos.le, hτp, mul_inv, ← mul_assoc, mul_inv_cancel₀ hA2'.1.ne', one_mul]
  have hc2_sq : 1024 * frechetStdDev P xStar ^ 2 ≤ (n : ℝ) * Δ * (1 - r) * R ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (hc2 hσ) 2
    have hrf : ((1 - r) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - r)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1r.le]; norm_num; rw [Real.rpow_neg_one]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), hrf] at hsq
    calc 1024 * frechetStdDev P xStar ^ 2
        = (n : ℝ) * Δ * (1 - r) *
            (32 ^ 2 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * Δ) * (1 - r)⁻¹) := by
          field_simp [hn0, hΔ.ne', h1r.ne']; ring
      _ ≤ (n : ℝ) * Δ * (1 - r) * R ^ 2 := by gcongr
  have hdom : ∀ j : ℕ, p j ≤ Δ * (1 - r) * r ^ j := fun j ↦ by
    have h2d : ((2 : ℝ) ^ (j + 1)) ^ β / (2 : ℝ) ^ (2 * j) ≤ 4 * r ^ j := by
      rw [pow_succ', Real.mul_rpow zero_le_two (by positivity),
        show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by rw [pow_mul]; norm_num,
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) β,
        Real.rpow_mul zero_le_two, Real.rpow_natCast, mul_div_assoc, ← div_pow,
        show (2 : ℝ) ^ β / 4 = r by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub zero_lt_two]
          congr 1; ring]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
        hA2'.2.2.1.le).trans_eq (by norm_num)) (pow_nonneg hr_nn j)
    have hp_eq : p j = (128 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * R ^ 2)) *
        (((2 : ℝ) ^ (j + 1)) ^ β / (2 : ℝ) ^ (2 * j)) := by
      dsimp only [p, ε]
      rw [envelopeScale_sq hA2'.1.le (by positivity), Real.mul_rpow (by positivity) hτ_pos.le,
        mul_pow, mul_pow, ← pow_mul]
      calc _ = (128 * frechetStdDev P xStar ^ 2 / (n : ℝ)) * (K * τ ^ β / τ ^ 2) *
              (((2 : ℝ) ^ (j + 1)) ^ β / (2 : ℝ) ^ (2 * j)) := by ring
        _ = _ := by rw [hKτ_div]; ring
    have h512 : 512 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * R ^ 2) ≤ Δ * (1 - r) :=
      (div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hR_pos))).mpr
        (by nlinarith [sq_nonneg (frechetStdDev P xStar)])
    calc p j = (128 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * R ^ 2)) *
            (((2 : ℝ) ^ (j + 1)) ^ β / (2 : ℝ) ^ (2 * j)) := hp_eq
      _ ≤ (128 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * R ^ 2)) * (4 * r ^ j) := by gcongr
      _ = (512 * frechetStdDev P xStar ^ 2 / ((n : ℝ) * R ^ 2)) * r ^ j := by ring
      _ ≤ Δ * (1 - r) * r ^ j := by gcongr
  have hdom_sum : Summable (fun j : ℕ ↦ Δ * (1 - r) * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hp_sum : Summable p := Summable.of_nonneg_of_le (fun j ↦ by positivity) hdom hdom_sum
  have hp_le : ∑' j : ℕ, p j ≤ Δ := (hp_sum.tsum_le_tsum hdom hdom_sum).trans_eq (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, mul_assoc,
      mul_inv_cancel₀ h1r.ne', mul_one])
  refine ⟨hR_pos, p, fun j ↦ by positivity, hp_sum, hp_le, fun j ↦ ?_⟩
  obtain ⟨𝒢, h𝒢_c, h0, h𝒢_m, h𝒢_sub, hm, henv, heq⟩ := neg_frechet_rep hP2 hA1 hA2 hxStar
    hη_meas (δ := (2 : ℝ) ^ (j + 1) * τ) (by positivity)
  let μ_n : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ P
  have htail := measureReal_empiricalSupExcess_ge_add_le_of_envelope (κ := Fin n) P
    (h𝒢_c.image _) hm (memLp_frechetEnvelope P hP2 K β _) henv
    (integral_frechetEnvelope_sq_le P hP2 xStar (by positivity))
    (by dsimp only [ε]; positivity : 0 < ε j)
  rw [Fintype.card_fin] at htail; have hE_int := hE_rad _ (by positivity) 𝒢 h𝒢_c h𝒢_m h0 h𝒢_sub
  let E_j : Set (Fin n → M) := {X | empiricalSupExcess P (Neg.neg '' 𝒢) X <
    c_rad * envelopeScale K (frechetStdDev P xStar) β ((2 : ℝ) ^ (j + 1) * τ) + ε j}
  have hE_m : MeasurableSet E_j :=
    measurableSet_lt (measurable_empiricalSupExcess P (h𝒢_c.image _) hm) measurable_const
  have hc := measureReal_compl hE_m (μ := μ_n); rw [probReal_univ] at hc
  have hsub : E_jᶜ ⊆ {X | ∫ Y, empiricalSupExcess P (Neg.neg '' 𝒢) Y ∂μ_n + ε j ≤
      empiricalSupExcess P (Neg.neg '' 𝒢) X} := fun X hX ↦ by
    simp only [E_j, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hX ⊢; linarith
  refine ⟨E_j, hE_m, by linarith [(measureReal_mono (μ := μ_n) hsub).trans htail], fun X hX ↦ ?_⟩
  have hX' : empiricalSupExcess P (Neg.neg '' frechetFunctionClass P η xStar
      ((2 : ℝ) ^ (j + 1) * τ)) X <
      c_rad * envelopeScale K (frechetStdDev P xStar) β ((2 : ℝ) ^ (j + 1) * τ) + ε j := by
    rw [heq]; exact hX
  have h1 := (rad_shell_bound hA2'.1 hA2'.2.2.1 hσ.le hτ_pos hc_nn j).trans
    ((mul_le_mul_of_nonneg_right (by linarith [hc1 hσ] :
      8 * c_rad * frechetStdDev P xStar ≤ (1 / 2) * R) (by positivity)).trans_eq (by
      rw [show (1 / 2 : ℝ) * R * (√(K * τ ^ β) * (2 : ℝ) ^ j) =
        (1 / 2) * ((2 : ℝ) ^ j * (√(K * τ ^ β) * R)) by ring, hsqrt_tau]))
  dsimp only [ε] at hX'; linarith

end

end DyadicPeeling

/-! ### Finite-Dimensional Polynomial Concentration under `(B1)` -/

section FiniteDimConcentration

variable {M : Type*} [PseudoMetricSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
  {η l : M → M → ℝ} {xStar : M} {K β A D : ℝ}

/-- Sharper `16`-factor high-probability uniform dyadic peeling event for finite-dimensional
empirical Fréchet means under weak VC-type empirical entropy with $\beta \in (0, 1]$. -/
theorem thm_fin_conv_event_half (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hβ : β ≤ 1) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB1 : HasWeakVCEntropy P η xStar K β A D) (hη_meas : ∀ x : M, Measurable (η x))
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (16 * (24 * √(A * D) + √(2 / Δ)) *
          (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (16 * (24 * √(A * D) + √(2 / Δ)) *
            (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (16 * (24 * √(A * D) + √(2 / Δ))) ^ (β / (2 - β)) *
            (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))) := by
  obtain ⟨hA_pos, hD_pos, _⟩ := hasWeakVCEntropy_iff.mp hB1
  let C₀ := 16 * (24 * √(A * D) + √(2 / Δ)); let S₀ := frechetStdDev P xStar / √(n : ℝ)
  have hC₀ : 0 ≤ C₀ := by have := hΔ.1; positivity
  have hS₀ : 0 ≤ S₀ := div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)
  refine peeling_split_fin hC₀ hS₀
    (peeling_le_one_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
      (48 * √(A * D / (n : ℝ))) (C₀ * S₀) (by positivity) (mul_nonneg hC₀ hS₀)
      (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_weakVC hP2 hA1 hA2 hxStar hB1 hδ n)
      hβ fun hσ ↦ ?_)
  have hS₀_pos : 0 < S₀ := div_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
  rw [Real.sqrt_div (mul_nonneg hA_pos.le hD_pos.le),
    show 2 / ((n : ℝ) * Δ) = (2 / Δ) / n by ring, Real.sqrt_div (div_pos zero_lt_two hΔ.1).le]
  nlinarith [hS₀_pos, Real.sqrt_nonneg (A * D), Real.sqrt_pos.mpr (div_pos zero_lt_two hΔ.1),
    show 8 * (48 * (√(A * D) / √(n : ℝ)) + √(2 / Δ) / √(n : ℝ)) * frechetStdDev P xStar =
      (384 * √(A * D) + 8 * √(2 / Δ)) * S₀ by dsimp only [S₀]; ring,
    show C₀ * S₀ = (384 * √(A * D) + 16 * √(2 / Δ)) * S₀ by dsimp only [C₀]; ring]

/-- High-probability uniform dyadic peeling event for finite-dimensional empirical Fréchet means
under weak VC-type empirical entropy with variance exponent $\beta \in (0, 1]$. -/
theorem thm_fin_conv_event (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hβ : β ≤ 1)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ)) *
          (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ)) *
            (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ))) ^ (β / (2 - β)) *
            (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))) := by
  obtain ⟨hA_pos, hD_pos, _⟩ := hasWeakVCEntropy_iff.mp hB1
  let C₀ := 32 * (24 * √(A * D) + √(2 / Δ)); let S₀ := frechetStdDev P xStar / √(n : ℝ)
  have hC₀ : 0 ≤ C₀ := by have := hΔ.1; positivity
  have hS₀ : 0 ≤ S₀ := div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)
  refine peeling_split_fin hC₀ hS₀
    (peeling_le_one_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
      (48 * √(A * D / (n : ℝ))) (C₀ * S₀) (by positivity) (mul_nonneg hC₀ hS₀)
      (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_weakVC hP2 hA1 hA2 hxStar hB1 hδ n)
      hβ fun hσ ↦ ?_)
  have hS₀_pos : 0 < S₀ := div_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
  rw [Real.sqrt_div (mul_nonneg hA_pos.le hD_pos.le),
    show 2 / ((n : ℝ) * Δ) = (2 / Δ) / n by ring, Real.sqrt_div (div_pos zero_lt_two hΔ.1).le]
  nlinarith [hS₀_pos, Real.sqrt_nonneg (A * D), Real.sqrt_pos.mpr (div_pos zero_lt_two hΔ.1),
    show 8 * (48 * (√(A * D) / √(n : ℝ)) + √(2 / Δ) / √(n : ℝ)) * frechetStdDev P xStar =
      (384 * √(A * D) + 8 * √(2 / Δ)) * S₀ by dsimp only [S₀]; ring,
    show C₀ * S₀ = (768 * √(A * D) + 32 * √(2 / Δ)) * S₀ by dsimp only [C₀]; ring]

/-- Polynomial concentration for empirical Fréchet means under weak VC-type empirical entropy
with variance exponent $\beta \in (0, 1]$. -/
theorem thm_fin_conv (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hβ : β ≤ 1)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
      K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ))) ^ (β / (2 - β)) *
        (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))} := by
  obtain ⟨E, _, hEp, hEb⟩ := thm_fin_conv_event hP2 hA1 hA2 hβ hxStar hB1 hη_meas n hΔ
  exact hEp.trans (measureReal_mono fun X hX ↦
    ((hEb X hX).2 (x_n X) ((isEmpiricalFrechetMean_iff.mp (hx_n X)) xStar)).2)

/-- High-probability uniform dyadic peeling event for finite-dimensional empirical Fréchet means
under weak VC-type empirical entropy for all variance exponents $\beta \in (0, 2)$. -/
theorem thm_fin_conv_general_event (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ) *
          (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) *
          (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ) *
            (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) *
            (frechetStdDev P xStar / √(n : ℝ))) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ) *
            (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ)))) ^ (β / (2 - β)) *
            (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))) := by
  obtain ⟨hA_pos, hD_pos, _⟩ := hasWeakVCEntropy_iff.mp hB1
  let r_fac : ℝ := (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))
  have hrfac : 1 ≤ r_fac := one_le_peeling_rfac (hasVarianceInequality_iff.mp hA2).2.2.1
  let C₀ := 32 * (24 * √(A * D) + √(2 / Δ) * r_fac); let S₀ := frechetStdDev P xStar / √(n : ℝ)
  have hC₀ : 0 ≤ C₀ := by have := hΔ.1; have := zero_le_one.trans hrfac; positivity
  have hS₀ : 0 ≤ S₀ := div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)
  refine peeling_split_fin hC₀ hS₀
    (peeling_general_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
      (48 * √(A * D / (n : ℝ))) (C₀ * S₀) (by positivity) (mul_nonneg hC₀ hS₀)
      (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_weakVC hP2 hA1 hA2 hxStar hB1 hδ n)
      (fun _ ↦ ?_) (fun _ ↦ ?_))
  · rw [Real.sqrt_div (mul_nonneg hA_pos.le hD_pos.le)]
    have h1 : 24 * √(A * D) ≤ 24 * √(A * D) + √(2 / Δ) * r_fac :=
      le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hrfac))
    calc _ = 32 * (24 * √(A * D)) * S₀ := by dsimp only [S₀]; ring
      _ ≤ C₀ * S₀ := by dsimp only [C₀]; gcongr
  · have hsqrt1 : 1 / √Δ ≤ √(2 / Δ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right one_le_two hΔ.1.le)
    have h1 : 1 / √Δ * r_fac ≤ 24 * √(A * D) + √(2 / Δ) * r_fac :=
      (mul_le_mul_of_nonneg_right hsqrt1 (zero_le_one.trans hrfac)).trans
        (le_add_of_nonneg_left (by positivity))
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    calc _ = 32 * (1 / √Δ * r_fac) * S₀ := by dsimp only [S₀]; ring
      _ ≤ C₀ * S₀ := by dsimp only [C₀]; gcongr

/-- Polynomial concentration for empirical Fréchet means under weak VC-type empirical entropy
for all variance exponents $\beta \in (0, 2)$. -/
theorem thm_fin_conv_general (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB1 : HasWeakVCEntropy P η xStar K β A D)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
      K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ) *
        (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ)))) ^ (β / (2 - β)) *
        (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))} := by
  obtain ⟨E, _, hEp, hEb⟩ := thm_fin_conv_general_event hP2 hA1 hA2 hxStar hB1 hη_meas n hΔ
  exact hEp.trans (measureReal_mono fun X hX ↦
    ((hEb X hX).2 (x_n X) ((isEmpiricalFrechetMean_iff.mp (hx_n X)) xStar)).2)

end FiniteDimConcentration

/-! ### Infinite-Dimensional Polynomial Concentration under `(B2)` -/

section InfiniteDimConcentration

variable {M : Type*} [PseudoMetricSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
  {η l : M → M → ℝ} {xStar : M} {K β A : ℝ}

/-- Sharper `infConvConst A ζ / √2` high-probability uniform dyadic peeling event for
infinite-dimensional empirical Fréchet means under curvature entropy with $\beta \in (0, 1]$. -/
theorem thm_inf_conv_event_div_sqrt_two {ζ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hβ : β ≤ 1) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hη_meas : ∀ x : M, Measurable (η x))
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (infConvConst A ζ / √2 * curvatureRate ζ n *
          (frechetStdDev P xStar / √Δ)) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ / √2 *
            curvatureRate ζ n * (frechetStdDev P xStar / √Δ)) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ / √2 * curvatureRate ζ n *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))) := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  let r_inf := rademacherConstInf A ζ; let rate := curvatureRate ζ n
  let S₀ := frechetStdDev P xStar / √Δ
  have hr_pos := rademacherConstInf_pos hB2'.1 hB2'.2.1
  have hrate_pos := curvatureRate_pos hB2'.2.1 n
  refine peeling_le_one_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
    (2 * r_inf * rate) (infConvConst A ζ / √2 * rate * S₀)
    (mul_nonneg (mul_nonneg zero_le_two hr_pos.le) hrate_pos.le)
    (mul_nonneg (mul_nonneg (div_nonneg (infConvConst_pos hB2'.1 hB2'.2.1).le
      (Real.sqrt_nonneg _)) hrate_pos.le)
      (div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)))
    (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_curvature hP2 hA1 hA2 hxStar hB2 hδ n)
    hβ fun hσ ↦ ?_
  have hrate_ge := one_div_sqrt_le_curvatureRate hB2'.2.1 n
  have h2_lt : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hσ_le : frechetStdDev P xStar ≤ S₀ := by
    dsimp only [S₀]; rw [div_eq_mul_inv]; exact le_mul_of_one_le_right hσ.le (one_le_inv_sqrt hΔ)
  have hsq : √(2 / ((n : ℝ) * Δ)) = √2 * (√(n : ℝ))⁻¹ * (√Δ)⁻¹ := by
    rw [show 2 / ((n : ℝ) * Δ) = 2 * (n : ℝ)⁻¹ * Δ⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_inv, Real.sqrt_inv]
  have hle : 8 * (2 * r_inf * rate + √(2 / ((n : ℝ) * Δ))) * frechetStdDev P xStar ≤
      (16 * r_inf + 8 * √2) * (rate * S₀) := by
    rw [hsq, show (16 * r_inf + 8 * √2) * (rate * S₀) =
      16 * r_inf * rate * S₀ + 8 * √2 * rate * (frechetStdDev P xStar * (√Δ)⁻¹) by
        dsimp only [S₀]; rw [div_eq_mul_inv]; ring]
    calc _ = 16 * r_inf * rate * frechetStdDev P xStar +
            8 * √2 * (√(n : ℝ))⁻¹ * (frechetStdDev P xStar * (√Δ)⁻¹) := by ring
      _ ≤ _ := by gcongr
  have hlt_const : 16 * r_inf + 8 * √2 < infConvConst A ζ / √2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), infConvConst_def]
    dsimp only [r_inf]
    have hmul16 : 16 * rademacherConstInf A ζ * √2 < 32 * rademacherConstInf A ζ := by
      nlinarith [hr_pos, h2_lt]
    have hsq2 : 8 * √2 * √2 = 16 := by rw [mul_assoc, Real.mul_self_sqrt zero_le_two]; norm_num
    linarith
  exact hle.trans_lt ((mul_lt_mul_of_pos_right hlt_const
    (mul_pos hrate_pos (div_pos hσ (Real.sqrt_pos.mpr hΔ.1)))).trans_eq
    (by dsimp only [rate, S₀]; ring))

/-- High-probability uniform dyadic peeling event for infinite-dimensional empirical Fréchet means
under curvature entropy with variance exponent $\beta \in (0, 1]$. -/
theorem thm_inf_conv_event {ζ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hβ : β ≤ 1) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hη_meas : ∀ x : M, Measurable (η x))
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
          (frechetStdDev P xStar / √Δ)) ^ (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
            (frechetStdDev P xStar / √Δ)) ^ (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))) := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  let r_inf := rademacherConstInf A ζ; let rate := curvatureRate ζ n
  let S₀ := frechetStdDev P xStar / √Δ
  have hr_pos := rademacherConstInf_pos hB2'.1 hB2'.2.1
  have hrate_pos := curvatureRate_pos hB2'.2.1 n
  refine peeling_le_one_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
    (2 * r_inf * rate) (infConvConst A ζ * rate * S₀)
    (mul_nonneg (mul_nonneg zero_le_two hr_pos.le) hrate_pos.le)
    (mul_nonneg (mul_nonneg (infConvConst_pos hB2'.1 hB2'.2.1).le hrate_pos.le)
      (div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)))
    (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_curvature hP2 hA1 hA2 hxStar hB2 hδ n)
    hβ fun hσ ↦ ?_
  have hrate_ge := one_div_sqrt_le_curvatureRate hB2'.2.1 n
  have h2_lt : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hσ_le : frechetStdDev P xStar ≤ S₀ := by
    dsimp only [S₀]; rw [div_eq_mul_inv]; exact le_mul_of_one_le_right hσ.le (one_le_inv_sqrt hΔ)
  have hsq : √(2 / ((n : ℝ) * Δ)) = √2 * (√(n : ℝ))⁻¹ * (√Δ)⁻¹ := by
    rw [show 2 / ((n : ℝ) * Δ) = 2 * (n : ℝ)⁻¹ * Δ⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_inv, Real.sqrt_inv]
  have hle : 8 * (2 * r_inf * rate + √(2 / ((n : ℝ) * Δ))) * frechetStdDev P xStar ≤
      (16 * r_inf + 8 * √2) * (rate * S₀) := by
    rw [hsq, show (16 * r_inf + 8 * √2) * (rate * S₀) =
      16 * r_inf * rate * S₀ + 8 * √2 * rate * (frechetStdDev P xStar * (√Δ)⁻¹) by
        dsimp only [S₀]; rw [div_eq_mul_inv]; ring]
    calc _ = 16 * r_inf * rate * frechetStdDev P xStar +
            8 * √2 * (√(n : ℝ))⁻¹ * (frechetStdDev P xStar * (√Δ)⁻¹) := by ring
      _ ≤ _ := by gcongr
  exact hle.trans_lt ((mul_lt_mul_of_pos_right (show 16 * r_inf + 8 * √2 < infConvConst A ζ by
    rw [infConvConst_def]; dsimp only [r_inf]; linarith)
    (mul_pos hrate_pos (div_pos hσ (Real.sqrt_pos.mpr hΔ.1)))).trans_eq
    (by dsimp only [rate, S₀]; ring))

/-- Polynomial concentration for empirical Fréchet means under curvature entropy with variance
exponent $\beta \in (0, 1]$. -/
theorem thm_inf_conv {ζ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hβ : β ≤ 1) (hxStar : IsGeneralFrechetMean P η xStar)
    (hB2 : HasCurvatureEntropy P η xStar K β A ζ) (hη_meas : ∀ x : M, Measurable (η x))
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
      K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
        (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))} := by
  obtain ⟨E, _, hEp, hEb⟩ := thm_inf_conv_event hP2 hA1 hA2 hβ hxStar hB2 hη_meas n hΔ
  exact hEp.trans (measureReal_mono fun X hX ↦
    ((hEb X hX).2 (x_n X) ((isEmpiricalFrechetMean_iff.mp (hx_n X)) xStar)).2)

/-- Specialization of `thm_inf_conv` at $\zeta = 1$ and $n \ge 3$ exposing the explicit
$\log n / \sqrt{n}$ rate factor. -/
theorem thm_inf_conv_log (hP2 : HasFiniteDistanceMoment 2 P) (hA1 : HasQuadrupleInequality η l)
    (hA2 : HasVarianceInequality P η l xStar K β) (hβ : β ≤ 1)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A 1)
    (hη_meas : ∀ x : M, Measurable (η x)) {n : ℕ} (hn3 : 3 ≤ n)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
      K ^ (1 / (2 - β)) * (infConvConst A 1 * (Real.log n / √(n : ℝ)) *
        (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))} := by
  have : NeZero n := ⟨by omega⟩
  have hlog1 : 1 ≤ Real.log n := by
    have hlt : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlt
  have hrate : curvatureRate 1 n = Real.log n / √(n : ℝ) := by
    rw [curvatureRate_one, max_eq_right hlog1]
  simpa only [hrate] using thm_inf_conv hP2 hA1 hA2 hβ hxStar hB2 hη_meas n hΔ x_n hx_n

/-- High-probability uniform dyadic peeling event for infinite-dimensional empirical Fréchet means
under curvature entropy for all variance exponents $\beta \in (0, 2)$. -/
theorem thm_inf_conv_general_event {ζ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A ζ)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → M), MeasurableSet E ∧ 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ X ∈ E, (∀ x : M, empiricalFrechetObjective X η xStar - empiricalFrechetObjective X η x ≤
        K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
          (frechetStdDev P xStar / √Δ) * (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) ^
            (2 / (2 - β))) ∧
        (∀ x : M, empiricalFrechetObjective X η x ≤ empiricalFrechetObjective X η xStar →
          ∫ y, (η x y - η xStar y) ∂P ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
            (frechetStdDev P xStar / √Δ) * (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) ^
              (2 / (2 - β)) ∧
          l x xStar ≤ K ^ (1 / (2 - β)) * (infConvConst A ζ * curvatureRate ζ n *
            (frechetStdDev P xStar / √Δ) * (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) ^
              (β / (2 - β))) := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  let r_fac : ℝ := (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))
  have hrfac : 1 ≤ r_fac := one_le_peeling_rfac (hasVarianceInequality_iff.mp hA2).2.2.1
  let r_inf := rademacherConstInf A ζ; let rate := curvatureRate ζ n
  let R := infConvConst A ζ * rate * (frechetStdDev P xStar / √Δ) * r_fac
  have hr_pos := rademacherConstInf_pos hB2'.1 hB2'.2.1
  have hinf_pos := infConvConst_pos hB2'.1 hB2'.2.1
  have hrate_pos := curvatureRate_pos hB2'.2.1 n
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (mul_nonneg hinf_pos.le hrate_pos.le)
    (div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _))) (zero_le_one.trans hrfac)
  refine peeling_general_of_rad_bound hP2 hA1 hA2 hxStar hη_meas n hΔ.1
    (2 * r_inf * rate) R (mul_nonneg (mul_nonneg zero_le_two hr_pos.le) hrate_pos.le) hR
    (fun _ hδ _ ↦ empiricalSupExcess_neg_integral_le_of_curvature hP2 hA1 hA2 hxStar hB2 hδ n)
    (fun hσ ↦ ?_) (fun hσ ↦ ?_)
  · have hσ_le : frechetStdDev P xStar ≤ frechetStdDev P xStar / √Δ := by
      rw [div_eq_mul_inv]; exact le_mul_of_one_le_right hσ.le (one_le_inv_sqrt hΔ)
    have hinf : 32 * r_inf ≤ infConvConst A ζ := by
      rw [infConvConst_def]; dsimp only [r_inf]; linarith
    have h1 : 16 * (2 * r_inf * rate) * frechetStdDev P xStar ≤
        infConvConst A ζ * rate * (frechetStdDev P xStar / √Δ) := by
      calc _ = (32 * r_inf) * rate * frechetStdDev P xStar := by ring
        _ ≤ _ := by gcongr
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hinf_pos.le hrate_pos.le)
      (div_nonneg hσ.le (Real.sqrt_nonneg _))) hrfac)
  · have hinf_ge : 32 ≤ infConvConst A ζ := by rw [infConvConst_def]; linarith
    have hrate_ge := one_div_sqrt_le_curvatureRate hB2'.2.1 n
    have hS : 0 ≤ frechetStdDev P xStar / √Δ := div_nonneg hσ.le (Real.sqrt_nonneg _)
    have hrf : 0 ≤ r_fac := zero_le_one.trans hrfac
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    calc _ = 32 * (√(n : ℝ))⁻¹ * (frechetStdDev P xStar / √Δ) * r_fac := by ring
      _ ≤ R := by dsimp only [R]; gcongr

/-- Polynomial concentration for empirical Fréchet means under curvature entropy for all variance
exponents $\beta \in (0, 2)$. -/
theorem thm_inf_conv_general {ζ : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    (hA1 : HasQuadrupleInequality η l) (hA2 : HasVarianceInequality P η l xStar K β)
    (hxStar : IsGeneralFrechetMean P η xStar) (hB2 : HasCurvatureEntropy P η xStar K β A ζ)
    (hη_meas : ∀ x : M, Measurable (η x)) (n : ℕ) [NeZero n]
    {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M |
      l (x_n X) xStar ≤ K ^ (1 / (2 - β)) *
        (infConvConst A ζ * curvatureRate ζ n * (frechetStdDev P xStar / √Δ) *
          (1 - (2 : ℝ) ^ (-(2 - β))) ^ (-(1 / 2 : ℝ))) ^ (β / (2 - β))} := by
  obtain ⟨E, _, hEp, hEb⟩ := thm_inf_conv_general_event hP2 hA1 hA2 hxStar hB2 hη_meas n hΔ
  exact hEp.trans (measureReal_mono fun X hX ↦
    ((hEb X hX).2 (x_n X) ((isEmpiricalFrechetMean_iff.mp (hx_n X)) xStar)).2)

end InfiniteDimConcentration

/-! ### $\alpha$-Independent Rates for $\alpha$-Power Fréchet Means in $\mathrm{CAT}(0)$ Spaces -/

section PowerTransformMeans

private lemma hasFiniteDistanceMoment_of_le_two {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hP2 : HasFiniteDistanceMoment 2 P) :
    HasFiniteDistanceMoment α P := by
  obtain ⟨x₀, hx₀⟩ := hasFiniteDistanceMoment_two_iff.mp hP2
  refine hasFiniteDistanceMoment_iff.mpr ⟨x₀, ((integrable_const (1 : ℝ)).add hx₀).mono'
    ((continuous_const.dist continuous_id).measurable.pow_const α).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  rcases le_or_gt (dist x₀ y) 1 with hy | hy
  · exact ((Real.rpow_le_rpow dist_nonneg hy hα0.le).trans_eq (Real.one_rpow _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact ((Real.rpow_le_rpow_of_exponent_le hy.le hα2).trans_eq (Real.rpow_two _)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma dist_le_of_powerGrowth_le {M : Type*} [PseudoMetricSpace M] {α K R : ℝ}
    (hα : α ∈ Set.Ioc (1 : ℝ) 2) (hK : 0 < K) (hR : 0 ≤ R) {x xStar : M}
    (hle : powerGrowth α x xStar ≤
      K ^ (1 / (2 - (2 - 2 / α))) * R ^ ((2 - 2 / α) / (2 - (2 - 2 / α)))) :
    dist x xStar ≤ 2 * (K ^ (α / 2) / α) ^ (1 / (α - 1)) * R := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα.1; have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h2sub : 2 - (2 - 2 / α) = 2 / α := by ring
  rw [powerGrowth_apply, show 1 / (2 - (2 - 2 / α)) = α / 2 by rw [h2sub]; field_simp,
    show (2 - 2 / α) / (2 - (2 - 2 / α)) = α - 1 by rw [h2sub]; field_simp] at hle
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-α + 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow : dist x xStar ^ (α - 1) ≤ (2 : ℝ) ^ (α - 1) * (K ^ (α / 2) / α) * R ^ (α - 1) := by
    have hdiv := div_le_div_of_nonneg_right hle (mul_pos hα0 h2pos).le
    rw [show α * (2 : ℝ) ^ (-α + 1) * dist x xStar ^ (α - 1) / (α * (2 : ℝ) ^ (-α + 1)) =
      dist x xStar ^ (α - 1) by field_simp [hα0.ne', h2pos.ne'], div_eq_mul_inv, mul_inv,
      show ((2 : ℝ) ^ (-α + 1))⁻¹ = (2 : ℝ) ^ (α - 1) by rw [← Real.rpow_neg zero_le_two]; ring_nf]
      at hdiv
    exact hdiv.trans_eq (by ring)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hpow (one_div_nonneg.mpr hα1.le)
  rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα1.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity))
      (Real.rpow_nonneg hR _), Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by positivity),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hR, mul_one_div_cancel hα1.ne',
    Real.rpow_one, Real.rpow_one] at hrpow

variable {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
  [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {P : Measure M} [IsProbabilityMeasure P] {α A : ℝ}

omit [TopologicalSpace.SeparableSpace M] in
private lemma cat0_power_setup (hα : α ∈ Set.Ioc (1 : ℝ) 2) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB : 0 < powerGeodesicInfGap P α xStar) :
    HasQuadrupleInequality (fun u v : M ↦ dist u v ^ α) (powerGrowth α) ∧
      HasVarianceInequality P (fun u v ↦ dist u v ^ α) (powerGrowth α) xStar
        (powerVarConst α (powerGeodesicInfGap P α xStar)) (2 - 2 / α) ∧
      2 - 2 / α ≤ 1 ∧ (∀ x : M, Measurable fun y ↦ dist x y ^ α) :=
  have hα0 : 0 < α := lt_trans zero_lt_one hα.1
  ⟨hasQuadrupleInequality_dist_rpow hα, hasVarianceInequality_power_of_gap hα
    (hasFiniteDistanceMoment_of_le_two hα0 hα.2 hP2) hxStar hB,
    by linarith [(one_le_div hα0).mpr hα.2],
    fun _ ↦ (continuous_const.dist continuous_id).measurable.pow_const α⟩

/-- Polynomial concentration with $\alpha$-independent $n$ and $\Delta$ rates for $\alpha$-power
Fréchet means ($\eta = d^\alpha$, $\alpha \in (1, 2]$) in a separable $\mathrm{CAT}(0)$ metric
space under weak VC-type empirical entropy. -/
theorem concent_mean_power_fin {D : ℝ} (hα : α ∈ Set.Ioc (1 : ℝ) 2)
    (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB : 0 < powerGeodesicInfGap P α xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α (powerGeodesicInfGap P α xStar)) (2 - 2 / α) A D)
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X (fun u v ↦ dist u v ^ α) (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | dist (x_n X) xStar ≤
      64 * (powerVarConst α (powerGeodesicInfGap P α xStar) ^ (α / 2) / α) ^ (1 / (α - 1)) *
        (24 * √(A * D) + √(2 / Δ)) * (frechetStdDev P xStar / √(n : ℝ))} := by
  obtain ⟨hA1, hA2, hβ, hm⟩ := cat0_power_setup hα hP2 hxStar hB
  refine (thm_fin_conv hP2 hA1 hA2 hβ hxStar hB1 hm n hΔ x_n hx_n).trans
    (measureReal_mono fun X hX ↦ ?_)
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  let C₀ := 32 * (24 * √(A * D) + √(2 / Δ)); let S₀ := frechetStdDev P xStar / √(n : ℝ)
  have hC₀ : 0 ≤ C₀ := by have := hB1'.1; have := hB1'.2.1; have := hΔ.1; positivity
  have hS₀ : 0 ≤ S₀ := div_nonneg (frechetStdDev_nonneg P xStar) (Real.sqrt_nonneg _)
  simp only [Set.mem_ofPred_eq] at hX ⊢; rw [mul_assoc, ← Real.mul_rpow hC₀ hS₀] at hX
  exact (dist_le_of_powerGrowth_le hα (hasVarianceInequality_iff.mp hA2).1
    (mul_nonneg hC₀ hS₀) hX).trans_eq (by dsimp only [C₀, S₀]; ring)

/-- Polynomial concentration with $\alpha$-independent $n$ and $\Delta$ rates for $\alpha$-power
Fréchet means ($\eta = d^\alpha$, $\alpha \in (1, 2]$) in a separable $\mathrm{CAT}(0)$ metric
space under curvature entropy. -/
theorem concent_mean_power_inf {ζ : ℝ} (hα : α ∈ Set.Ioc (1 : ℝ) 2)
    (hP2 : HasFiniteDistanceMoment 2 P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB : 0 < powerGeodesicInfGap P α xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ α) xStar
      (powerVarConst α (powerGeodesicInfGap P α xStar)) (2 - 2 / α) A ζ)
    (n : ℕ) [NeZero n] {Δ : ℝ} (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
    (hx_n : ∀ X : Fin n → M, IsEmpiricalFrechetMean X (fun u v ↦ dist u v ^ α) (x_n X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | dist (x_n X) xStar ≤
      2 * (powerVarConst α (powerGeodesicInfGap P α xStar) ^ (α / 2) / α) ^ (1 / (α - 1)) *
        infConvConst A ζ * curvatureRate ζ n * (frechetStdDev P xStar / √Δ)} := by
  obtain ⟨hA1, hA2, hβ, hm⟩ := cat0_power_setup hα hP2 hxStar hB
  refine (thm_inf_conv hP2 hA1 hA2 hβ hxStar hB2 hm n hΔ x_n hx_n).trans
    (measureReal_mono fun X hX ↦ ?_)
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  let R := infConvConst A ζ * curvatureRate ζ n * (frechetStdDev P xStar / √Δ)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (infConvConst_pos hB2'.1 hB2'.2.1).le
    (curvatureRate_pos hB2'.2.1 n).le) (div_nonneg (frechetStdDev_nonneg P xStar)
    (Real.sqrt_nonneg _))
  simp only [Set.mem_ofPred_eq] at hX ⊢
  exact (dist_le_of_powerGrowth_le hα (hasVarianceInequality_iff.mp hA2).1 hR hX).trans_eq
    (by dsimp only [R]; ring)

end PowerTransformMeans

end Papers.arxiv_2211_17155
