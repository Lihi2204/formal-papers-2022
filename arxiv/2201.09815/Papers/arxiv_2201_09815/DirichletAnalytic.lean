module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Analytic Mutual Information in
   Bayesian Neural Networks", arXiv:2201.09815 (v1), https://arxiv.org/abs/2201.09815. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09815.DirichletMoments

/-!
# Analytic Mutual Information and Aleatoric Uncertainty under Dirichlet Encoding

This module formalizes Section 3 (`Theorem 3.1` , Equation (9)
, `Corollary 3.2`) of Jae Oh Woo,
*Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v3`), together with a
concrete non-vacuous `C = 2` (`Beta(1, 1)`) Bayesian channel witness.

## Main definitions

* `Papers.arxiv_2201_09815.dirichletMutualInfoExact` and
  `dirichletMutualInfoSimplified`: exact Theorem 3.1 formula and its simplified digamma form.
* `Papers.arxiv_2201_09815.dirichletAleatoricExact` and
  `Papers.arxiv_2201_09815.dirichletAleatoricSimplified`: exact Corollary 3.2 analytic aleatoric
  uncertainty formula and its simplified digamma form.
* `Papers.arxiv_2201_09815.projTwoSimplex`: measurable projection onto the standard 1-simplex.

## Main results

* `Papers.arxiv_2201_09815.thm_main1_hybrid` and
  `Papers.arxiv_2201_09815.thm_main1_and_cor_channel`: Theorem 3.1 in both
  the hybrid entropy decomposition and the Bayesian channel `baldEpistemicUncertainty` /
  `InformationTheory.mutualInfoRV` formulations, together with `thm_main1_simplified`.
* `Papers.arxiv_2201_09815.cor_aleatoric_decomposition` and
  `Papers.arxiv_2201_09815.cor_aleatoric_simplified`: Equation (9) and
  Corollary 3.2.
* `Papers.arxiv_2201_09815.nonvacuous_dirichlet_channel_witness`: concrete `C = 2` (`Beta(1, 1)`)
  Bayesian channel witness satisfying all standing hypotheses jointly with
  `BALD = log 2 - 1 / 2` and `Aleatoric = 1 / 2`.

## Source correspondence

* Section 3 (`Theorem 3.1` , Equation (9) ,
  `Corollary 3.2`, Figure 2  / ) of
  `main.tex` (`arXiv:2201.09815v3`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Convexity Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09815

section AnalyticFormulas

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Theorem 3.1 (, exact formula)**:
Closed-form analytic mutual information `I_Dirichlet(ω, Y(x, ω))` under `Φ(x, ω) ~ Dirichlet(a)`. -/
def dirichletMutualInfoExact (a : ι → ℝ) : ℝ :=
  ((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) -
    (∑ i : ι, (a i - 1) * Real.digamma (a i)) -
    (∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k)) +
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) +
    ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
      (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))

omit [Nonempty ι] in
/-- Definitional unfolding of `dirichletMutualInfoExact`. -/
theorem dirichletMutualInfoExact_def (a : ι → ℝ) :
    dirichletMutualInfoExact a =
      ((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) -
        (∑ i : ι, (a i - 1) * Real.digamma (a i)) -
        (∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k)) +
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) +
        ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1)) := by
  unfold dirichletMutualInfoExact; rfl

omit [Nonempty ι] in
/-- **Theorem 3.1 (, hybrid decomposition proof)**:
Combining Equations (10), (12), and (14) in `h(Φ) + H(Y) - H(Φ, Y)` cancels `log B(a)` and
produces `dirichletMutualInfoExact a`. -/
theorem thm_main1_hybrid (a : ι → ℝ) :
    dirichletDiffEntropy a + dirichletOutputEntropy a - dirichletJanossyJointEntropy a =
      dirichletMutualInfoExact a := by
  rw [dirichletDiffEntropy_def, dirichletOutputEntropy_def, dirichletJanossyJointEntropy_def,
    dirichletMutualInfoExact_def]
  ring

/-- **Corollary 3.2 (exact formula)**:
Closed-form analytic aleatoric uncertainty `𝔼_ω[H(Y(x, ω) | ω)]` under `Φ(x, ω) ~ Dirichlet(a)`. -/
def dirichletAleatoricExact (a : ι → ℝ) : ℝ :=
  -((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) +
    (∑ i : ι, (a i - 1) * Real.digamma (a i)) -
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) -
    ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
      (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))

omit [Nonempty ι] in
/-- Definitional unfolding of `dirichletAleatoricExact`. -/
theorem dirichletAleatoricExact_def (a : ι → ℝ) :
    dirichletAleatoricExact a =
      -((∑ k, a k) - Fintype.card ι) * Real.digamma (∑ k, a k) +
        (∑ i : ι, (a i - 1) * Real.digamma (a i)) -
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) -
        ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1)) := by
  unfold dirichletAleatoricExact; rfl

omit [Nonempty ι] in
/-- **Equation (9) & Corollary 3.2**:
`H_Dirichlet(Y) = I_Dirichlet(ω, Y) + Aleatoric_Dirichlet`. -/
theorem cor_aleatoric_decomposition (a : ι → ℝ) :
    dirichletOutputEntropy a = dirichletMutualInfoExact a + dirichletAleatoricExact a := by
  rw [dirichletOutputEntropy_def, dirichletMutualInfoExact_def, dirichletAleatoricExact_def]
  ring

omit [Nonempty ι] [DecidableEq ι] in
/-- Simplified closed-form analytic mutual information after canceling `B(a(i,++)) / B(a)` and
applying the digamma recurrence `Ψ(z + 1) = Ψ(z) + 1 / z`:
`-Ψ(∑ k, a k + 1) + ∑ i, (a i / ∑ k, a k) Ψ(a i + 1) - ∑ i, (a i / ∑ k, a k) log (a i / ∑ k, a k)`.
-/
def dirichletMutualInfoSimplified (a : ι → ℝ) : ℝ :=
  -Real.digamma ((∑ k, a k) + 1) +
    (∑ i : ι, (a i / ∑ k, a k) * Real.digamma (a i + 1)) -
    ∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k)

omit [Nonempty ι] [DecidableEq ι] in
/-- Definitional unfolding of `dirichletMutualInfoSimplified`. -/
theorem dirichletMutualInfoSimplified_def (a : ι → ℝ) :
    dirichletMutualInfoSimplified a =
      -Real.digamma ((∑ k, a k) + 1) +
        (∑ i : ι, (a i / ∑ k, a k) * Real.digamma (a i + 1)) -
        ∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k) := by
  unfold dirichletMutualInfoSimplified; rfl

omit [Nonempty ι] [DecidableEq ι] in
/-- Simplified closed-form analytic aleatoric uncertainty:
`Ψ(∑ k, a k + 1) - ∑ i, (a i / ∑ k, a k) Ψ(a i + 1)`. -/
def dirichletAleatoricSimplified (a : ι → ℝ) : ℝ :=
  Real.digamma ((∑ k, a k) + 1) -
    ∑ i : ι, (a i / ∑ k, a k) * Real.digamma (a i + 1)

omit [Nonempty ι] [DecidableEq ι] in
/-- Definitional unfolding of `dirichletAleatoricSimplified`. -/
theorem dirichletAleatoricSimplified_def (a : ι → ℝ) :
    dirichletAleatoricSimplified a =
      Real.digamma ((∑ k, a k) + 1) -
        ∑ i : ι, (a i / ∑ k, a k) * Real.digamma (a i + 1) := by
  unfold dirichletAleatoricSimplified; rfl

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
private lemma digamma_add_one_of_pos {x : ℝ} (hx : 0 < x) :
    Real.digamma (x + 1) = Real.digamma x + 1 / x :=
  Real.digamma_apply_add_one fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- **Simplified Theorem 3.1**: for all positive concentration parameters `a`,
`dirichletMutualInfoExact a = dirichletMutualInfoSimplified a`. -/
theorem thm_main1_simplified {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletMutualInfoExact a = dirichletMutualInfoSimplified a := by
  set A : ℝ := ∑ k, a k
  have hA_pos : 0 < A := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hsum_norm : ∑ i : ι, a i / A = 1 := by
    rw [← Finset.sum_div, div_self hA_ne]
  have hdig_A : Real.digamma (A + 1) = Real.digamma A + 1 / A :=
    digamma_add_one_of_pos hA_pos
  have hdig_i : ∀ i : ι, Real.digamma (a i + 1) = Real.digamma (a i) + 1 / a i :=
    fun i ↦ digamma_add_one_of_pos (ha i)
  have hinner : ∀ i : ι,
      (∑ j ∈ Finset.univ.erase i,
        ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma (A + 1))) +
      (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a i + 1) - Real.digamma (A + 1)) =
      (a i / A) * ((∑ j : ι, (a j - 1) * Real.digamma (a j)) + Real.digamma (a i) + 1 -
        (A - Fintype.card ι + 1) * Real.digamma (A + 1)) := by
    intro i
    have hbeta : mvBeta (Function.update a i (a i + 1)) / mvBeta a = a i / A :=
      mvBeta_update_add_one_div ha i
    have hcoeff_j : ∀ j : ι,
        ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma (A + 1)) =
        (a i / A) * ((a j - 1) * (Real.digamma (a j) - Real.digamma (A + 1))) := fun j ↦ by
      calc ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a j) - Real.digamma (A + 1))
          = (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
              ((a j - 1) * (Real.digamma (a j) - Real.digamma (A + 1))) := by ring
        _ = (a i / A) * ((a j - 1) * (Real.digamma (a j) - Real.digamma (A + 1))) := by
              rw [hbeta]
    have hcoeff_i :
        (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma (A + 1)) =
        (a i / A) * (a i * (Real.digamma (a i + 1) - Real.digamma (A + 1))) := by
      calc (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a i + 1) - Real.digamma (A + 1))
          = (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
              (a i * (Real.digamma (a i + 1) - Real.digamma (A + 1))) := by ring
        _ = (a i / A) * (a i * (Real.digamma (a i + 1) - Real.digamma (A + 1))) := by
              rw [hbeta]
    simp_rw [hcoeff_j]
    rw [hcoeff_i, ← Finset.mul_sum, ← mul_add]
    congr 1
    have hsplit_dig :
        (∑ j : ι, (a j - 1) * Real.digamma (a j)) =
          (a i - 1) * Real.digamma (a i) +
            ∑ j ∈ Finset.univ.erase i, (a j - 1) * Real.digamma (a j) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsplit_one :
        (∑ j : ι, (a j - 1)) = (a i - 1) + ∑ j ∈ Finset.univ.erase i, (a j - 1) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsum_am1 : ∑ j : ι, (a j - 1) = A - Fintype.card ι := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hdig_i i]
    have hai_cancel : a i * (1 / a i) = 1 := by field_simp [(ha i).ne']
    have hai_expand : a i * (Real.digamma (a i) + 1 / a i) =
        (a i - 1) * Real.digamma (a i) + Real.digamma (a i) + 1 := by
      linear_combination hai_cancel
    rw [hai_expand, hsplit_dig]
    linear_combination (hsplit_one.symm.trans hsum_am1) * (-(Real.digamma (A + 1)))
  rw [dirichletMutualInfoExact_def, dirichletMutualInfoSimplified_def, add_assoc]
  have hdouble :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma (A + 1))) +
      (∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a i + 1) - Real.digamma (A + 1))) =
      ∑ i : ι, (a i / A) * ((∑ j : ι, (a j - 1) * Real.digamma (a j)) + Real.digamma (a i) + 1 -
        (A - Fintype.card ι + 1) * Real.digamma (A + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hinner i
  dsimp only [A] at hdouble
  rw [hdouble]
  have houter :
      (∑ i : ι, (a i / A) * ((∑ j : ι, (a j - 1) * Real.digamma (a j)) + Real.digamma (a i) + 1 -
        (A - Fintype.card ι + 1) * Real.digamma (A + 1))) =
      (∑ j : ι, (a j - 1) * Real.digamma (a j)) +
        (∑ i : ι, (a i / A) * Real.digamma (a i)) + 1 -
        (A - Fintype.card ι + 1) * Real.digamma (A + 1) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, mul_one, hsum_norm, one_mul]
  have hdig_shift :
      (∑ i : ι, (a i / A) * Real.digamma (a i + 1)) =
        (∑ i : ι, (a i / A) * Real.digamma (a i)) + (Fintype.card ι : ℝ) / A := by
    simp_rw [hdig_i, mul_add, Finset.sum_add_distrib]
    congr 1
    have hterm_c : ∀ i : ι, (a i / A) * (1 / a i) = 1 / A := fun i ↦ by
      field_simp [(ha i).ne', hA_ne]
    simp_rw [hterm_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [houter, hdig_shift, hdig_A]
  have hA_cancel : (A - (Fintype.card ι : ℝ)) * (1 / A) = 1 - (Fintype.card ι : ℝ) / A := by
    field_simp [hA_ne]
  calc
    ((A - Fintype.card ι) * Real.digamma A - (∑ i, (a i - 1) * Real.digamma (a i)) -
        ∑ i, (a i / A) * Real.log (a i / A)) +
      ((∑ j, (a j - 1) * Real.digamma (a j)) + (∑ i, (a i / A) * Real.digamma (a i)) + 1 -
        (A - Fintype.card ι + 1) * (Real.digamma A + 1 / A))
      = -(Real.digamma A + 1 / A) +
          ((∑ i, (a i / A) * Real.digamma (a i)) + Fintype.card ι / A) -
          ∑ i, (a i / A) * Real.log (a i / A) +
          (1 - (Fintype.card ι : ℝ) / A - (A - (Fintype.card ι : ℝ)) * (1 / A)) := by ring
    _ = -(Real.digamma A + 1 / A) +
          ((∑ i, (a i / A) * Real.digamma (a i)) + Fintype.card ι / A) -
          ∑ i, (a i / A) * Real.log (a i / A) := by
        rw [hA_cancel]
        ring

/-- **Simplified Corollary 3.2**: for all positive concentration parameters `a`,
`dirichletAleatoricExact a = dirichletAleatoricSimplified a`. -/
theorem cor_aleatoric_simplified {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletAleatoricExact a = dirichletAleatoricSimplified a := by
  have h1 := cor_aleatoric_decomposition a
  have h2 := thm_main1_simplified ha
  rw [dirichletOutputEntropy_def] at h1
  rw [dirichletMutualInfoSimplified_def] at h2
  rw [dirichletAleatoricSimplified_def]
  linarith

/-- **Main Channel Theorem (Theorem 3.1 & Corollary 3.2 on a Bayesian Neural Network)**:
For any Bayesian neural network `(W, Φ, Y)` on a probability space `(Ω', P)` whose encoded simplex
message `Φ(W)` follows `Dirichlet(a)` (`a_i > 0`), both the epistemic uncertainty
`BALD[x] = I(W; Y) = I(Φ(W); Y)` and the aleatoric uncertainty `𝔼_ω[H(Y | ω)]` equal the analytic
formulas of Theorem 3.1 and Corollary 3.2. -/
theorem thm_main1_and_cor_channel {Ω' Ω : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {W : Ω' → Ω} {Φ : Ω → StdSimplex ℝ≥0 ι} {Y : Ω' → ι} {P : Measure Ω'}
    [IsProbabilityMeasure P] (hchan : IsBayesianChannel W Φ Y P)
    (hW : Measurable W) (hΦ : Measurable Φ) (hY : Measurable Y)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hdir : IsDirichletEncoded Φ (P.map W) a) :
    baldEpistemicUncertainty W Y P = dirichletMutualInfoExact a ∧
      (InformationTheory.mutualInfoRV (Φ ∘ W) Y P).toReal = dirichletMutualInfoExact a ∧
      aleatoricUncertainty Φ (P.map W) = dirichletAleatoricExact a := by
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hident :
      dirichletDiffEntropy a + dirichletOutputEntropy a - dirichletJanossyJointEntropy a =
        dirichletMutualInfoExact a := thm_main1_hybrid a
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hchart_diff := neg_integral_dirichletChartPDFReal_mul_log ha i₀
  have hchart_joint := janossyJointEntropy_dirichletChartPDFReal_eq ha i₀
  have hchart_aleat := janossyJointEntropy_eq_diffEntropy_add_aleatoric
    (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀)
    (fun x hx ↦ TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx)
    (integrable_dirichletChartPDFReal_mul_log ha i₀)
    (fun i ↦ by
      have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
        TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
      have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
          TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
        ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
          rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
          exact ENNReal.ofReal_lt_top
      have hm : StronglyMeasurable fun p : EuclideanSpace ℝ ι ↦ p i * Real.log (p i) := by
        have hcoord : ∀ k : ι, Measurable fun p : EuclideanSpace ℝ ι ↦ p k :=
          fun k ↦ (EuclideanSpace.proj k).continuous.measurable
        fun_prop
      have hint_dir : Integrable (fun p : EuclideanSpace ℝ ι ↦ p i * Real.log (p i))
          (TauCeti.Probability.dirichletMeasure a) :=
        integrable_eval_mul_log_eval_dirichletMeasure ha i i
      rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
        integrable_map_measure hm.aestronglyMeasurable
          TauCeti.Probability.measurable_dirichletChart.aemeasurable] at hint_dir
      have hwd := (integrable_withDensity_iff
        (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt).mp hint_dir
      refine hwd.congr (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
      simp [Function.comp_apply, TauCeti.Probability.dirichletChartPDF_eq_ofReal,
        ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x)]
      ring)
    (fun i ↦ by
      have hmeas_j : AEStronglyMeasurable
          (fun x : {i // i ≠ i₀} → ℝ ↦
            janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i *
              Real.log (janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i))
          volume := by
        have hm1 : Measurable fun x : {i // i ≠ i₀} → ℝ ↦
            TauCeti.Probability.dirichletChart i₀ x i := by
          have hm := TauCeti.Probability.measurable_dirichletChart (i₀ := i₀)
          fun_prop
        have hm2 : Measurable (TauCeti.Probability.dirichletChartPDFReal a i₀) := by
          have heq : TauCeti.Probability.dirichletChartPDFReal a i₀ =
              fun x ↦ (TauCeti.Probability.dirichletChartPDF a i₀ x).toReal :=
            funext fun x ↦ by
              rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
                ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x)]
          rw [heq]
          exact ENNReal.measurable_toReal.comp
            (TauCeti.Probability.measurable_dirichletChartPDF a i₀)
        simp_rw [janossyDensity_def]
        fun_prop
      have hdom : Integrable
          (fun x : {i // i ≠ i₀} → ℝ ↦
            |TauCeti.Probability.dirichletChartPDFReal a i₀ x *
              Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x)| +
            |TauCeti.Probability.dirichletChartPDFReal a i₀ x *
              (TauCeti.Probability.dirichletChart i₀ x i *
                Real.log (TauCeti.Probability.dirichletChart i₀ x i))|)
          volume := by
        refine (integrable_dirichletChartPDFReal_mul_log ha i₀).norm.add ?_
        have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
          TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
        have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
            TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
          ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
            rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
            exact ENNReal.ofReal_lt_top
        have hm : StronglyMeasurable fun p : EuclideanSpace ℝ ι ↦ p i * Real.log (p i) := by
          have hcoord : ∀ k : ι, Measurable fun p : EuclideanSpace ℝ ι ↦ p k :=
            fun k ↦ (EuclideanSpace.proj k).continuous.measurable
          fun_prop
        have hint_dir : Integrable (fun p : EuclideanSpace ℝ ι ↦ p i * Real.log (p i))
            (TauCeti.Probability.dirichletMeasure a) :=
          integrable_eval_mul_log_eval_dirichletMeasure ha i i
        rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
          integrable_map_measure hm.aestronglyMeasurable
            TauCeti.Probability.measurable_dirichletChart.aemeasurable] at hint_dir
        have hwd := (integrable_withDensity_iff
          (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt).mp hint_dir
        refine (hwd.congr (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)).norm
        simp [Function.comp_apply, TauCeti.Probability.dirichletChartPDF_eq_ofReal,
          ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x)]
        ring
      refine hdom.mono' hmeas_j (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
      · by_cases hfx : TauCeti.Probability.dirichletChartPDFReal a i₀ x = 0
        · simp [janossyDensity_def, hfx]
        · have hpi_pos : 0 < TauCeti.Probability.dirichletChart i₀ x i :=
            TauCeti.Probability.dirichletChart_pos hx i
          have hpi_le1 : TauCeti.Probability.dirichletChart i₀ x i ≤ 1 := by
            have hs := TauCeti.Probability.sum_dirichletChart i₀ x
            have hle : TauCeti.Probability.dirichletChart i₀ x i ≤
                ∑ k, TauCeti.Probability.dirichletChart i₀ x k :=
              Finset.single_le_sum (fun k _ ↦ (TauCeti.Probability.dirichletChart_pos hx k).le)
                (Finset.mem_univ i)
            linarith
          have hfx_pos : 0 < TauCeti.Probability.dirichletChartPDFReal a i₀ x :=
            lt_of_le_of_ne (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x) (Ne.symm hfx)
          rw [Real.norm_eq_abs, janossyDensity_def, Real.log_mul hpi_pos.ne' hfx_pos.ne']
          have hsplit :
              TauCeti.Probability.dirichletChart i₀ x i *
                TauCeti.Probability.dirichletChartPDFReal a i₀ x *
                (Real.log (TauCeti.Probability.dirichletChart i₀ x i) +
                  Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) =
              TauCeti.Probability.dirichletChart i₀ x i *
                (TauCeti.Probability.dirichletChartPDFReal a i₀ x *
                  Real.log (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) +
              TauCeti.Probability.dirichletChartPDFReal a i₀ x *
                (TauCeti.Probability.dirichletChart i₀ x i *
                  Real.log (TauCeti.Probability.dirichletChart i₀ x i)) := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_pos hpi_pos]
          exact mul_le_of_le_one_left (abs_nonneg _) hpi_le1
      · simp [janossyDensity_def, TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx])
  have haleat_eq : aleatoricUncertainty Φ (P.map W) = dirichletAleatoricExact a := by
    have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
    have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
        TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
      ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
        rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top
    have hm_ent : StronglyMeasurable fun p : EuclideanSpace ℝ ι ↦
        -∑ i : ι, p i * Real.log (p i) := by
      have hcoord : ∀ k : ι, Measurable fun p : EuclideanSpace ℝ ι ↦ p k :=
        fun k ↦ (EuclideanSpace.proj k).continuous.measurable
      fun_prop
    rw [aleatoricUncertainty_dirichlet_integral hΦ hdir,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
      integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hm_ent.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt]
    have hcongr_vol :
        (∫ x : {i // i ≠ i₀} → ℝ,
          (TauCeti.Probability.dirichletChartPDF a i₀ x).toReal •
            (-∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
              Real.log (TauCeti.Probability.dirichletChart i₀ x i))) =
        ∫ x : {i // i ≠ i₀} → ℝ,
          TauCeti.Probability.dirichletChartPDFReal a i₀ x *
            (-∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
              Real.log (TauCeti.Probability.dirichletChart i₀ x i)) := by
      refine integral_congr_ae (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
      simp [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
        ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x),
        smul_eq_mul]
    rw [hcongr_vol]
    have hdecomp := cor_aleatoric_decomposition a
    linarith
  have hbald_eq : baldEpistemicUncertainty W Y P = dirichletMutualInfoExact a := by
    rw [bald_eq_outputEntropy_sub_aleatoric hchan hW hΦ hY,
      outputShannonEntropy_dirichlet hΦ ha hdir, haleat_eq]
    have hdecomp := cor_aleatoric_decomposition a
    linarith
  refine ⟨hbald_eq, ?_, haleat_eq⟩
  rw [← mutualInfoRV_param_eq_encoder hchan hW hΦ hY, ← baldEpistemicUncertainty_def, hbald_eq]

end AnalyticFormulas

section NonVacuousWitness

/-- Measurable projection from `EuclideanSpace ℝ (Fin 2)` to `StdSimplex ℝ≥0 (Fin 2)`,
preserving every point on the standard simplex and sending off-simplex points to `(1, 0)`. -/
def projTwoSimplex (p : EuclideanSpace ℝ (Fin 2)) : StdSimplex ℝ≥0 (Fin 2) := by
  classical
  exact if hp : (∀ i : Fin 2, 0 ≤ p i) ∧ ∑ i : Fin 2, p i = 1 then
    { weights := Finsupp.onFinset Finset.univ (fun i : Fin 2 ↦ (⟨p i, hp.1 i⟩ : ℝ≥0))
        (fun _ _ ↦ Finset.mem_univ _)
      nonneg := fun _ ↦ NNReal.coe_nonneg _
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        ext
        push_cast
        exact hp.2 }
  else
    { weights := Finsupp.onFinset Finset.univ (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ≥0) else 0)
        (fun _ _ ↦ Finset.mem_univ _)
      nonneg := fun _ ↦ NNReal.coe_nonneg _
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp }

private lemma measurable_projTwoSimplex : Measurable projTwoSimplex := by
  classical
  rw [Convexity.StdSimplex.measurable_iff_toFun_comp_weights]
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hset_eq :
      {p : EuclideanSpace ℝ (Fin 2) | (∀ j : Fin 2, 0 ≤ p j) ∧ ∑ j, p j = 1} =
      (⋂ j : Fin 2, {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p j}) ∩
        {p : EuclideanSpace ℝ (Fin 2) | ∑ j, p j = 1} := by
    ext p
    simp
  have hset :
      MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | (∀ j : Fin 2, 0 ≤ p j) ∧ ∑ j, p j = 1} := by
    rw [hset_eq]
    refine (MeasurableSet.iInter fun j : Fin 2 ↦ ?_).inter ?_
    · exact isClosed_Ici.preimage (EuclideanSpace.proj j).continuous |>.measurableSet
    · have hmeas_sum : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, p j :=
        Finset.measurable_sum Finset.univ fun j _ ↦ (EuclideanSpace.proj j).continuous.measurable
      exact hmeas_sum (measurableSet_singleton 1)
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ (projTwoSimplex p).weights i) =
      fun p ↦ if p ∈ {q : EuclideanSpace ℝ (Fin 2) | (∀ j : Fin 2, 0 ≤ q j) ∧ ∑ j, q j = 1} then
        (⟨max 0 (p i), le_max_left 0 (p i)⟩ : ℝ≥0)
      else if i = 0 then 1 else 0 := by
    ext p
    by_cases hp : (∀ j : Fin 2, 0 ≤ p j) ∧ ∑ j : Fin 2, p j = 1
    · have hmem :
          p ∈ {q : EuclideanSpace ℝ (Fin 2) | (∀ j : Fin 2, 0 ≤ q j) ∧ ∑ j, q j = 1} := hp
      rw [ite_eq_left hmem]
      unfold projTwoSimplex
      rw [dite_eq_left hp]
      change p i = max 0 (p i)
      exact (max_eq_right (hp.1 i)).symm
    · have hnmem :
          p ∉ {q : EuclideanSpace ℝ (Fin 2) | (∀ j : Fin 2, 0 ≤ q j) ∧ ∑ j, q j = 1} := hp
      rw [ite_eq_right hnmem]
      unfold projTwoSimplex
      rw [dite_eq_right hp]
      rfl
  rw [heq]
  refine Measurable.ite hset ?_ measurable_const
  exact Measurable.subtype_mk (measurable_const.max (EuclideanSpace.proj i).continuous.measurable)

private lemma simplexToEuclidean_projTwoSimplex_ae :
    (simplexToEuclidean ∘ projTwoSimplex) =ᵐ[TauCeti.Probability.dirichletMeasure ![1, 1]] id := by
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := ![1, 1]),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := ![1, 1])] with p hppos hpsum
  have hp : (∀ i : Fin 2, 0 ≤ p i) ∧ ∑ i : Fin 2, p i = 1 :=
    ⟨fun i ↦ (hppos i).le, hpsum⟩
  ext i
  simp only [Function.comp_apply, simplexToEuclidean_apply, id_eq]
  unfold projTwoSimplex
  rw [dite_eq_left hp]
  rfl

/-- **Concrete `C = 2` (`Beta(1, 1)`) non-vacuous instantiation**:
On `Ω' := EuclideanSpace ℝ (Fin 2) × Fin 2` equipped with the categorical channel measure of
`Dirichlet(1, 1)`, all standing assumptions (`IsProbabilityMeasure`, `IsBayesianChannel`,
`IsDirichletEncoded`) hold jointly with strictly positive epistemic and aleatoric uncertainties
`BALD = log 2 - 1 / 2` and `Aleatoric = 1 / 2`. -/
theorem nonvacuous_dirichlet_channel_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := TauCeti.Probability.dirichletMeasure a
    let P : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2) :=
      categoricalChannelMeasure P₀ projTwoSimplex
    let W : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2) := Prod.fst
    let Φ : EuclideanSpace ℝ (Fin 2) → StdSimplex ℝ≥0 (Fin 2) := projTwoSimplex
    let Y : EuclideanSpace ℝ (Fin 2) × Fin 2 → Fin 2 := Prod.snd
    ∃ (_ : IsProbabilityMeasure P),
      IsBayesianChannel W Φ Y P ∧
      Measurable W ∧
      Measurable Φ ∧
      Measurable Y ∧
      IsDirichletEncoded Φ (P.map W) a ∧
      baldEpistemicUncertainty W Y P = Real.log 2 - 1 / 2 ∧
      aleatoricUncertainty Φ (P.map W) = 1 / 2 := by
  intro a P₀ P W Φ Y
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> simp [a]
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_categoricalChannelMeasure P₀ measurable_projTwoSimplex
  have hW_meas : Measurable W := measurable_fst
  have hΦ_meas : Measurable Φ := measurable_projTwoSimplex
  have hY_meas : Measurable Y := measurable_snd
  have hfst : P.map W = P₀ := fst_categoricalChannelMeasure P₀ measurable_projTwoSimplex
  have hdir : IsDirichletEncoded Φ (P.map W) a := by
    rw [isDirichletEncoded_def, hfst]
    exact (Measure.map_congr simplexToEuclidean_projTwoSimplex_ae).trans Measure.map_id
  have hchan : IsBayesianChannel W Φ Y P := by
    rw [isBayesianChannel_def, hfst]
    exact Measure.map_id
  have hmain := thm_main1_and_cor_channel hchan hW_meas hΦ_meas hY_meas ha hdir
  have hbald_val : dirichletMutualInfoExact a = Real.log 2 - 1 / 2 := by
    rw [thm_main1_simplified ha, dirichletMutualInfoSimplified_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    rw [show (3 : ℝ) = 2 + 1 by norm_num, digamma_add_one_of_pos two_pos, one_div, Real.log_inv]
    ring
  have haleat_val : dirichletAleatoricExact a = 1 / 2 := by
    rw [cor_aleatoric_simplified ha, dirichletAleatoricSimplified_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    rw [show (3 : ℝ) = 2 + 1 by norm_num, digamma_add_one_of_pos two_pos]
    ring
  refine ⟨hP_prob, hchan, hW_meas, hΦ_meas, hY_meas, hdir, ?_, ?_⟩
  · rw [hmain.1, hbald_val]
  · rw [hmain.2.2, haleat_val]

end NonVacuousWitness

end Papers.arxiv_2201_09815
