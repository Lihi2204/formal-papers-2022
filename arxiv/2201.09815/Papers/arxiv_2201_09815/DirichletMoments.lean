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

public import PaperLib.Probability.Distributions.DirichletEntropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_09815.Channel
public import Papers.arxiv_2201_09815.JanossyEntropy

import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Dirichlet Encoding Moments and Hybrid Joint Entropy

This module formalizes the intermediate Dirichlet entropy, expectation, cross-logarithmic moment,
and hybrid Janossy joint entropy identities in Section 4 (, Equations (10)–(14)
and Lemma 4.1 ) of Jae Oh Woo,
*Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v1`).

## Main definitions

* `Papers.arxiv_2201_09815.simplexToEuclidean`: canonical embedding of `StdSimplex ℝ≥0 ι` into
  `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2201_09815.IsDirichletEncoded`: predicate asserting that the encoded simplex
  message `Φ` pushed forward into `EuclideanSpace ℝ ι` has law `dirichletMeasure a`.
* `Papers.arxiv_2201_09815.dirichletOutputEntropy`: closed-form marginal output entropy
  `H(Y)` under Dirichlet encoding (Equation (12), ).
* `Papers.arxiv_2201_09815.dirichletCrossLogMoment`: closed-form expectation `𝔼[P_i log P_j]`
  from Lemma 4.1.
* `Papers.arxiv_2201_09815.dirichletJanossyJointEntropy`: closed-form hybrid joint entropy
  `H_Dirichlet(Φ, Y)` (Equation (14), ).

## Main results

* `Papers.arxiv_2201_09815.meanSimplex_weights_dirichlet` and
  `Papers.arxiv_2201_09815.outputShannonEntropy_dirichlet`: Equations (11)–(12).
* `Papers.arxiv_2201_09815.lemma_dirichlet2` and
  `Papers.arxiv_2201_09815.lemma_dirichlet2_simplified`: Lemma 4.1.
* `Papers.arxiv_2201_09815.janossyJointEntropy_dirichletChartPDFReal_eq`: evaluation of the
  Janossy hybrid joint entropy on the Dirichlet simplex chart density (Equations (13)–(14)).

## Source correspondence

* Section 4, Equations (10)–(14), and Lemma 4.1 of `main.tex` (`arXiv:2201.09815v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Convexity Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09815

section DirichletEncoding

variable {ι : Type*} [Fintype ι]

/-- Canonical embedding of a simplex probability vector `p : StdSimplex ℝ≥0 ι` into
`EuclideanSpace ℝ ι`. -/
def simplexToEuclidean (p : StdSimplex ℝ≥0 ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)

omit [Fintype ι] in
/-- Coordinate evaluation of `simplexToEuclidean`. -/
@[simp]
theorem simplexToEuclidean_apply (p : StdSimplex ℝ≥0 ι) (i : ι) :
    simplexToEuclidean p i = (p.weights i : ℝ) := by
  simp [simplexToEuclidean]

omit [Fintype ι] in
/-- `simplexToEuclidean` is measurable. -/
@[fun_prop]
theorem measurable_simplexToEuclidean [Finite ι] : Measurable (simplexToEuclidean (ι := ι)) := by
  let _ := Fintype.ofFinite ι
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  exact measurable_subtype_coe.comp
    ((measurable_pi_apply i).comp Convexity.StdSimplex.measurable_toFun_comp_weights)

/-- Predicate asserting that the simplex-valued encoder `Φ : Ω → StdSimplex ℝ≥0 ι` has Dirichlet
distribution `TauCeti.Probability.dirichletMeasure a` on `EuclideanSpace ℝ ι`. -/
def IsDirichletEncoded {Ω : Type*} [MeasurableSpace Ω]
    (Φ : Ω → StdSimplex ℝ≥0 ι) (P : Measure Ω) (a : ι → ℝ) : Prop :=
  P.map (simplexToEuclidean ∘ Φ) = TauCeti.Probability.dirichletMeasure a

/-- Definitional unfolding of `IsDirichletEncoded`. -/
theorem isDirichletEncoded_def {Ω : Type*} [MeasurableSpace Ω]
    (Φ : Ω → StdSimplex ℝ≥0 ι) (P : Measure Ω) (a : ι → ℝ) :
    IsDirichletEncoded Φ P a ↔
      P.map (simplexToEuclidean ∘ Φ) = TauCeti.Probability.dirichletMeasure a := by
  unfold IsDirichletEncoded; rfl

/-- Under `IsDirichletEncoded Φ P a` with positive parameters `a`, the expected simplex vector
has coordinates `𝔼_P[P_i] = a i / ∑ k, a k` (Equation (11), ). -/
theorem meanSimplex_weights_dirichlet {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → StdSimplex ℝ≥0 ι} {P : Measure Ω} [IsProbabilityMeasure P] (hΦ : Measurable Φ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hdir : IsDirichletEncoded Φ P a) (i : ι) :
    ((meanSimplex P Φ hΦ).weights i : ℝ) = a i / ∑ k, a k := by
  have _ : Nonempty ι := ⟨i⟩
  rw [meanSimplex_weights_apply]
  have hcoord : (fun ω : Ω ↦ ((Φ ω).weights i : ℝ)) =
      fun ω : Ω ↦ ((simplexToEuclidean ∘ Φ) ω) i := by
    ext ω
    simp
  have hm_eucl : Measurable fun x : EuclideanSpace ℝ ι ↦ x i :=
    (EuclideanSpace.proj i).continuous.measurable
  rw [hcoord,
    ← integral_map (f := fun x : EuclideanSpace ℝ ι ↦ x i)
      (measurable_simplexToEuclidean.comp hΦ).aemeasurable hm_eucl.aestronglyMeasurable,
    hdir, TauCeti.Probability.integral_eval_dirichletMeasure ha i]

/-- Closed-form marginal output Shannon entropy under Dirichlet encoding
(Equation (12), ):
`H_Dirichlet(Y) = -∑ i, (a i / ∑ k, a k) log (a i / ∑ k, a k)`. -/
def dirichletOutputEntropy (a : ι → ℝ) : ℝ :=
  -∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k)

/-- Definitional unfolding of `dirichletOutputEntropy`. -/
theorem dirichletOutputEntropy_def (a : ι → ℝ) :
    dirichletOutputEntropy a =
      -∑ i : ι, (a i / ∑ k, a k) * Real.log (a i / ∑ k, a k) := by
  unfold dirichletOutputEntropy; rfl

/-- Under `IsDirichletEncoded Φ P a`, `outputShannonEntropy Φ P hΦ = dirichletOutputEntropy a`. -/
theorem outputShannonEntropy_dirichlet {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → StdSimplex ℝ≥0 ι} {P : Measure Ω} [IsProbabilityMeasure P] (hΦ : Measurable Φ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hdir : IsDirichletEncoded Φ P a) :
    outputShannonEntropy Φ P hΦ = dirichletOutputEntropy a := by
  rw [outputShannonEntropy_def, dirichletOutputEntropy_def]
  simp_rw [← meanSimplex_weights_apply P Φ hΦ, meanSimplex_weights_dirichlet hΦ ha hdir]

/-- Under `IsDirichletEncoded Φ P a`, `aleatoricUncertainty Φ P` equals the expected categorical
entropy under `TauCeti.Probability.dirichletMeasure a`. -/
theorem aleatoricUncertainty_dirichlet_integral {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → StdSimplex ℝ≥0 ι} {P : Measure Ω} (hΦ : Measurable Φ)
    {a : ι → ℝ} (hdir : IsDirichletEncoded Φ P a) :
    aleatoricUncertainty Φ P =
      ∫ x : EuclideanSpace ℝ ι, (-∑ i : ι, x i * Real.log (x i))
        ∂TauCeti.Probability.dirichletMeasure a := by
  have heq : (fun ω : Ω ↦ simplexCategoricalEntropy (Φ ω)) =
      fun ω : Ω ↦ -∑ i : ι, ((simplexToEuclidean ∘ Φ) ω) i *
        Real.log (((simplexToEuclidean ∘ Φ) ω) i) := by
    ext ω
    simp [simplexCategoricalEntropy_def]
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ -∑ i : ι, x i * Real.log (x i) := by
    have hcoord : ∀ i : ι, Measurable fun x : EuclideanSpace ℝ ι ↦ x i :=
      fun i ↦ (EuclideanSpace.proj i).continuous.measurable
    fun_prop
  rw [aleatoricUncertainty_def, heq,
    ← integral_map (f := fun x : EuclideanSpace ℝ ι ↦ -∑ i : ι, x i * Real.log (x i))
      (measurable_simplexToEuclidean.comp hΦ).aemeasurable hm.aestronglyMeasurable,
    hdir]

end DirichletEncoding

section DirichletCrossMoments

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
private lemma integrable_finset_sum_eucl {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι → ℝ) (μ : Measure (EuclideanSpace ℝ ι))
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun p ↦ ∑ i ∈ s, f i p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
private lemma integral_finset_sum_eucl {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι → ℝ) (μ : Measure (EuclideanSpace ℝ ι))
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ p, ∑ i ∈ s, f i p ∂μ) = ∑ i ∈ s, ∫ p, f i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_eucl s f μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Lemma 4.1**: closed-form cross-logarithmic moment
`𝔼[P_i log P_j]` for `(P_1, ..., P_C) ~ Dirichlet(α_1, ..., α_C)`. -/
def dirichletCrossLogMoment (a : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then
    (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
      (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
  else
    (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
      (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))

omit [Nonempty ι] in
/-- Definitional unfolding of `dirichletCrossLogMoment`. -/
theorem dirichletCrossLogMoment_def (a : ι → ℝ) (i j : ι) :
    dirichletCrossLogMoment a i j =
      if i = j then
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
      else
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)) := by
  unfold dirichletCrossLogMoment; rfl

/-- **Lemma 4.1**:
For `X ~ Dirichlet(a)` on `EuclideanSpace ℝ ι`, `𝔼[X_i log X_j] = dirichletCrossLogMoment a i j`. -/
theorem lemma_dirichlet2 {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * Real.log (x j) ∂TauCeti.Probability.dirichletMeasure a =
      dirichletCrossLogMoment a i j := by
  rw [integral_eval_mul_log_eval_dirichletMeasure ha i j, dirichletCrossLogMoment_def]

/-- Simplified form of Lemma 4.1 after canceling `B(a(i,++)) / B(a)`
to `a i / ∑ k, a k`. -/
theorem lemma_dirichlet2_simplified {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i j : ι) :
    dirichletCrossLogMoment a i j =
      if i = j then
        (a i / ∑ k, a k) * (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
      else
        (a i / ∑ k, a k) * (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)) := by
  rw [dirichletCrossLogMoment_def, mvBeta_update_add_one_div ha i]

/-- **Hybrid joint entropy under Dirichlet encoding (Equation (14), )**:
exact closed-form expression for `H_Dirichlet(Φ(x, ω), Y(x, ω))`. -/
def dirichletJanossyJointEntropy (a : ι → ℝ) : ℝ :=
  Real.log (mvBeta a) -
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) -
    ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
      (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))

omit [Nonempty ι] in
/-- Definitional unfolding of `dirichletJanossyJointEntropy`. -/
theorem dirichletJanossyJointEntropy_def (a : ι → ℝ) :
    dirichletJanossyJointEntropy a =
      Real.log (mvBeta a) -
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1))) -
        ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1)) := by
  unfold dirichletJanossyJointEntropy; rfl

/-- **Equations (13)–(14)**:
Evaluating `janossyJointEntropy` on the Dirichlet simplex chart density `dirichletChartPDFReal a i₀`
yields `dirichletJanossyJointEntropy a`. -/
theorem janossyJointEntropy_dirichletChartPDFReal_eq {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    janossyJointEntropy i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) =
      dirichletJanossyJointEntropy a := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hB : 0 < mvBeta a := mvBeta_pos ha
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      TauCeti.Probability.dirichletChartPDF a i₀ x < ∞ :=
    ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ by
      rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [janossyJointEntropy_def]
  have hterm : ∀ i : ι,
      (∫ x : {i // i ≠ i₀} → ℝ,
        janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i *
          Real.log (janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i)) =
      (-Real.log (mvBeta a)) *
          (∫ p : EuclideanSpace ℝ ι, p i ∂TauCeti.Probability.dirichletMeasure a) +
        (∑ j ∈ Finset.univ.erase i, (a j - 1) * dirichletCrossLogMoment a i j) +
        a i * dirichletCrossLogMoment a i i := by
    intro i
    let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
      p i * (-Real.log (mvBeta a) +
        (∑ j ∈ Finset.univ.erase i, (a j - 1) * Real.log (p j)) +
        a i * Real.log (p i))
    have hg_meas : StronglyMeasurable g := by
      have hcoord : ∀ k : ι, Measurable fun p : EuclideanSpace ℝ ι ↦ p k :=
        fun k ↦ (EuclideanSpace.proj k).continuous.measurable
      dsimp [g]
      fun_prop
    have hcongr :
        (fun x : {i // i ≠ i₀} → ℝ ↦
          janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i *
            Real.log (janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i)) =
        fun x ↦ TauCeti.Probability.dirichletChartPDFReal a i₀ x *
          g (TauCeti.Probability.dirichletChart i₀ x) := by
      ext x
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
      · have hpi_pos : 0 < TauCeti.Probability.dirichletChart i₀ x i :=
          TauCeti.Probability.dirichletChart_pos hx i
        have hf_eq : TauCeti.Probability.dirichletChartPDFReal a i₀ x =
            (mvBeta a)⁻¹ * ∏ k, TauCeti.Probability.dirichletChart i₀ x k ^ (a k - 1) := by
          rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx, mvBeta_def, inv_div]
          have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
            (fun k ↦ TauCeti.Probability.dirichletChart i₀ x k ^ (a k - 1)) i₀
          rw [hsplit]
          simp only [TauCeti.Probability.dirichletChart_apply_self,
            TauCeti.Probability.dirichletChart_apply_coe]
          ring
        have hprod_ne : (∏ k, TauCeti.Probability.dirichletChart i₀ x k ^ (a k - 1)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦
            (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx k) _).ne'
        have hf_pos : 0 < TauCeti.Probability.dirichletChartPDFReal a i₀ x := by
          rw [hf_eq]
          exact mul_pos (inv_pos.mpr hB) (Finset.prod_pos fun k _ ↦
            Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx k) _)
        rw [janossyDensity_def, Real.log_mul hpi_pos.ne' hf_pos.ne', hf_eq,
          Real.log_mul (inv_ne_zero hB.ne') hprod_ne, Real.log_inv,
          Real.log_prod fun k _ ↦
            (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx k) _).ne']
        simp_rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx _)]
        dsimp only [g]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      · simp [janossyDensity_def, TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx]
    have hchart_int :
        (∫ x : {i // i ≠ i₀} → ℝ,
          janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i *
            Real.log (janossyDensity i₀ (TauCeti.Probability.dirichletChartPDFReal a i₀) x i)) =
        ∫ p : EuclideanSpace ℝ ι, g p ∂TauCeti.Probability.dirichletMeasure a := by
      rw [hcongr, TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
        integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
          hg_meas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_dirichletChartPDF a i₀) hlt]
      refine integral_congr_ae (ae_of_all (volume : Measure ({i // i ≠ i₀} → ℝ)) fun x ↦ ?_)
      simp [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
        ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x),
        smul_eq_mul]
    rw [hchart_int]
    have hg_expand : g = fun p : EuclideanSpace ℝ ι ↦
        ((-Real.log (mvBeta a)) * p i +
          ∑ j ∈ Finset.univ.erase i, (a j - 1) * (p i * Real.log (p j))) +
        a i * (p i * Real.log (p i)) := by
      ext p
      dsimp only [g]
      rw [mul_add, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) (by ring)
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hi_coord : Integrable (fun p : EuclideanSpace ℝ ι ↦ p i)
        (TauCeti.Probability.dirichletMeasure a) := by
      have hm : Measurable fun p : EuclideanSpace ℝ ι ↦ p i :=
        (EuclideanSpace.proj i).continuous.measurable
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with p hppos hpsum
      rw [Real.norm_eq_abs, abs_of_pos (hppos i)]
      have hle : p i ≤ ∑ k, p k :=
        Finset.single_le_sum (fun k _ ↦ (hppos k).le) (Finset.mem_univ i)
      linarith
    have hi_sum : Integrable
        (fun p : EuclideanSpace ℝ ι ↦
          ∑ j ∈ Finset.univ.erase i, (a j - 1) * (p i * Real.log (p j)))
        (TauCeti.Probability.dirichletMeasure a) :=
      integrable_finset_sum_eucl (Finset.univ.erase i)
        (fun j p ↦ (a j - 1) * (p i * Real.log (p j)))
        (TauCeti.Probability.dirichletMeasure a) fun j _ ↦
        (integrable_eval_mul_log_eval_dirichletMeasure ha i j).const_mul (a j - 1)
    have hsum_eval :
        (∫ p : EuclideanSpace ℝ ι,
          ∑ j ∈ Finset.univ.erase i, (a j - 1) * (p i * Real.log (p j))
          ∂TauCeti.Probability.dirichletMeasure a) =
        ∑ j ∈ Finset.univ.erase i, (a j - 1) * dirichletCrossLogMoment a i j := by
      rw [integral_finset_sum_eucl (Finset.univ.erase i)
        (fun j p ↦ (a j - 1) * (p i * Real.log (p j)))
        (TauCeti.Probability.dirichletMeasure a) fun j _ ↦
        (integrable_eval_mul_log_eval_dirichletMeasure ha i j).const_mul (a j - 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, lemma_dirichlet2 ha i j]
    simp only [hg_expand]
    rw [integral_add
        (f := fun p : EuclideanSpace ℝ ι ↦
          (-Real.log (mvBeta a)) * p i +
            ∑ j ∈ Finset.univ.erase i, (a j - 1) * (p i * Real.log (p j)))
        (g := fun p : EuclideanSpace ℝ ι ↦ a i * (p i * Real.log (p i)))
        ((hi_coord.const_mul _).add hi_sum)
        ((integrable_eval_mul_log_eval_dirichletMeasure ha i i).const_mul (a i)),
      integral_add
        (f := fun p : EuclideanSpace ℝ ι ↦ (-Real.log (mvBeta a)) * p i)
        (g := fun p : EuclideanSpace ℝ ι ↦
          ∑ j ∈ Finset.univ.erase i, (a j - 1) * (p i * Real.log (p j)))
        (hi_coord.const_mul _) hi_sum,
      integral_const_mul, integral_const_mul, hsum_eval, lemma_dirichlet2 ha i i]
  simp_rw [hterm]
  have hsum_means :
      (∑ i : ι, (-Real.log (mvBeta a)) *
        ∫ p : EuclideanSpace ℝ ι, p i ∂TauCeti.Probability.dirichletMeasure a) =
      -Real.log (mvBeta a) := by
    simp_rw [TauCeti.Probability.integral_eval_dirichletMeasure ha, ← Finset.mul_sum,
      ← Finset.sum_div, div_self (Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty).ne',
      mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_means, dirichletJanossyJointEntropy_def]
  simp_rw [dirichletCrossLogMoment_def]
  have hdiag_sum :
      (∑ i : ι, a i * (if True then
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
      else
        (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a i) - Real.digamma ((∑ k, a k) + 1)))) =
      ∑ i : ι, (a i * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
        (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_true]
    ring
  have hoff_sum :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (a j - 1) * (if i = j then
          (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a i + 1) - Real.digamma ((∑ k, a k) + 1))
        else
          (mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
            (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)))) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((a j - 1) * mvBeta (Function.update a i (a i + 1)) / mvBeta a) *
          (Real.digamma (a j) - Real.digamma ((∑ k, a k) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [hdiag_sum, hoff_sum]
  ring

end DirichletCrossMoments

end Papers.arxiv_2201_09815
