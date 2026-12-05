module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2208_12930.IncompleteDataPredictive
public import Papers.arxiv_2208_12930.RegressionPriors

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Variable-Wise FCS Gibbs Conditional Equivalence, Slice Bounds, and Invariance

Formalizes the variable-wise Fully Conditional Specification (FCS) update kernel for missing
entries in column $j$, proves that it coincides exactly with the Gibbs full conditional
distribution of the joint modeling (JM) Normal--Inverse-Wishart posterior predictive distribution,
derives uniform slice normalizing bounds on compact subsets, and establishes kernel invariance of
the JM posterior predictive measure in Cai, van Buuren, and Vink (`arXiv:2208.12930v1`,
Sections 2–3), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.12930».OtherMissingCoord`,
  `Papers.«arxiv-2208.12930».colSplitMeasurableEquiv`,
  `Papers.«arxiv-2208.12930».measurePreserving_colSplitMeasurableEquiv`,
  `Papers.«arxiv-2208.12930».assembleOtherNegCoords`: measure-preserving coordinate split of the
  missing entries `yMis` into column-`j` entries `yCol` and off-column entries `yOther`.
* `Papers.«arxiv-2208.12930».marginalDataLikConst`: marginal likelihood factor $p(Y_{-j})$ under
  the induced marginal Normal--Inverse-Wishart prior, identified with `1` for `q = 0` and with
  `niwMarginalLikelihoodReal` for `q = q' + 1`, with positivity, finiteness, continuity, and
  uniform bounds on compact sets.
* `Papers.«arxiv-2208.12930».regObsLikelihood`, `Papers.«arxiv-2208.12930».regMisLikelihood`,
  `Papers.«arxiv-2208.12930».fcsRegressionParamPosteriorKernel`,
  `Papers.«arxiv-2208.12930».fcsRegressionImputeKernel`,
  `Papers.«arxiv-2208.12930».fcsColumnRawKernel`,
  `Papers.«arxiv-2208.12930».fcsColumnStepKernel`: two-stage FCS single-variable update kernel
  drawing $\theta_j \mid (Y_j^{\mathrm{obs}}, Y_{-j})$ and imputing $Y_j^{\mathrm{mis}} \mid
  (Y_{-j}, \theta_j)$, with uniform prior-predictive bound `regObsLikelihood_integral_uniform_le`.
* `Papers.«arxiv-2208.12930».fcsColumnRawKernel_eq_gibbsConditional`: exact identity between the
  two-stage FCS update kernel and the normalized Gibbs conditional density of `jmMissingDensity`.
* `Papers.«arxiv-2208.12930».gibbsConditionalSliceBound`: uniform upper bound on the Gibbs
  conditional slice normalizing integral over any compact set `K`.
* `Papers.«arxiv-2208.12930».invariant_fcsColumnStepKernel`: invariance of `jmMissingPredictive`
  under the column-`j` FCS transition kernel `fcsColumnStepKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section ColumnSplit

/-- Missing-entry coordinates `(i, c)` lying in columns other than `j`. -/
abbrev OtherMissingCoord {n p : ℕ} (obsMask : Fin n → Fin p → Bool) (j : Fin p) :=
  {c : Fin n × Fin p // obsMask c.1 c.2 = false ∧ c.2 ≠ j}

/-- Equivalence splitting `MissingCoord obsMask` into column-`j` missing row indices
`ColMissingIndex obsMask j` and off-column missing entries `OtherMissingCoord obsMask j`. -/
def colSplitEquiv {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool) :
    ColMissingIndex obsMask j ⊕ OtherMissingCoord obsMask j ≃ MissingCoord obsMask where
  toFun := Sum.elim (fun ⟨i, hi⟩ ↦ ⟨(i, j), hi⟩) (fun ⟨c, hc⟩ ↦ ⟨c, hc.1⟩)
  invFun c :=
    if h : c.1.2 = j then Sum.inl ⟨c.1.1, h ▸ c.2⟩ else Sum.inr ⟨c.1, c.2, h⟩
  left_inv x := by rcases x with ⟨i, hi⟩ | ⟨⟨i, r⟩, _, hr⟩ <;> simp [*]
  right_inv c := by
    rcases c with ⟨⟨i, r⟩, hr⟩
    by_cases h : r = j
    · subst h; simp
    · simp [h]

@[simp]
theorem colSplitEquiv_inl {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (i : ColMissingIndex obsMask j) :
    colSplitEquiv j obsMask (Sum.inl i) = ⟨(i.1, j), i.2⟩ := by unfold colSplitEquiv; rfl

@[simp]
theorem colSplitEquiv_inr {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (c : OtherMissingCoord obsMask j) :
    colSplitEquiv j obsMask (Sum.inr c) = ⟨c.1, c.2.1⟩ := by unfold colSplitEquiv; rfl

@[simp]
theorem colSplitEquiv_symm_of_eq {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    {c : MissingCoord obsMask} (h : c.1.2 = j) :
    (colSplitEquiv j obsMask).symm c = Sum.inl ⟨c.1.1, h ▸ c.2⟩ := by
  unfold colSplitEquiv; exact dite_eq_left h

@[simp]
theorem colSplitEquiv_symm_of_ne {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    {c : MissingCoord obsMask} (h : c.1.2 ≠ j) :
    (colSplitEquiv j obsMask).symm c = Sum.inr ⟨c.1, c.2, h⟩ := by
  unfold colSplitEquiv; exact dite_eq_right h

/-- Measurable equivalence splitting missing values `yMis : MissingCoord obsMask → ℝ` into the
column-`j` missing vector `yCol : ColMissingIndex obsMask j → ℝ` and all off-column missing
values `yOther : OtherMissingCoord obsMask j → ℝ`. -/
def colSplitMeasurableEquiv {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool) :
    (MissingCoord obsMask → ℝ) ≃ᵐ
      (ColMissingIndex obsMask j → ℝ) × (OtherMissingCoord obsMask j → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (colSplitEquiv j obsMask)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : ColMissingIndex obsMask j ⊕ OtherMissingCoord obsMask j ↦ ℝ))

theorem colSplitMeasurableEquiv_def {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool) :
    colSplitMeasurableEquiv j obsMask =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (colSplitEquiv j obsMask)).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : ColMissingIndex obsMask j ⊕ OtherMissingCoord obsMask j ↦ ℝ)) := by
  unfold colSplitMeasurableEquiv; rfl

@[simp]
theorem colSplitMeasurableEquiv_fst_apply {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (yMis : MissingCoord obsMask → ℝ) (i : ColMissingIndex obsMask j) :
    (colSplitMeasurableEquiv j obsMask yMis).1 i = yMis ⟨(i.1, j), i.2⟩ := by
  rw [colSplitMeasurableEquiv_def]
  change yMis (colSplitEquiv j obsMask (Sum.inl i)) = _; rw [colSplitEquiv_inl]

@[simp]
theorem colSplitMeasurableEquiv_snd_apply {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (yMis : MissingCoord obsMask → ℝ) (c : OtherMissingCoord obsMask j) :
    (colSplitMeasurableEquiv j obsMask yMis).2 c = yMis ⟨c.1, c.2.1⟩ := by
  rw [colSplitMeasurableEquiv_def]
  change yMis (colSplitEquiv j obsMask (Sum.inr c)) = _; rw [colSplitEquiv_inr]

@[simp]
theorem colSplitMeasurableEquiv_symm_of_eq {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (yCol : ColMissingIndex obsMask j → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ)
    {c : MissingCoord obsMask} (h : c.1.2 = j) :
    (colSplitMeasurableEquiv j obsMask).symm (yCol, yOther) c = yCol ⟨c.1.1, h ▸ c.2⟩ := by
  have hc : colSplitEquiv j obsMask (Sum.inl ⟨c.1.1, h ▸ c.2⟩) = c := by
    rcases c with ⟨⟨i, r⟩, hr⟩; dsimp only at h; subst h; rfl
  rw [colSplitMeasurableEquiv_def, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.symm_symm]
  nth_rw 1 [← hc]; rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl

@[simp]
theorem colSplitMeasurableEquiv_symm_of_ne {n p : ℕ} (j : Fin p) (obsMask : Fin n → Fin p → Bool)
    (yCol : ColMissingIndex obsMask j → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ)
    {c : MissingCoord obsMask} (h : c.1.2 ≠ j) :
    (colSplitMeasurableEquiv j obsMask).symm (yCol, yOther) c = yOther ⟨c.1, c.2, h⟩ := by
  have hc : colSplitEquiv j obsMask (Sum.inr ⟨c.1, c.2, h⟩) = c := rfl
  rw [colSplitMeasurableEquiv_def, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.symm_symm]
  nth_rw 1 [← hc]; rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl

theorem continuous_colSplitMeasurableEquiv {n p : ℕ} (j : Fin p)
    (obsMask : Fin n → Fin p → Bool) : Continuous (colSplitMeasurableEquiv j obsMask) := by
  change Continuous fun yMis ↦
    ((colSplitMeasurableEquiv j obsMask yMis).1, (colSplitMeasurableEquiv j obsMask yMis).2)
  exact (continuous_pi fun i ↦ by
    simp_rw [colSplitMeasurableEquiv_fst_apply]; exact continuous_apply _).prodMk
    (continuous_pi fun c ↦ by
      simp_rw [colSplitMeasurableEquiv_snd_apply]; exact continuous_apply _)

theorem continuous_colSplitMeasurableEquiv_symm {n p : ℕ} (j : Fin p)
    (obsMask : Fin n → Fin p → Bool) : Continuous (colSplitMeasurableEquiv j obsMask).symm := by
  refine continuous_pi fun c ↦ ?_
  by_cases h : c.1.2 = j
  · simp_rw [colSplitMeasurableEquiv_symm_of_eq j obsMask _ _ h]
    exact (continuous_apply _).comp continuous_fst
  · simp_rw [colSplitMeasurableEquiv_symm_of_ne j obsMask _ _ h]
    exact (continuous_apply _).comp continuous_snd

theorem measurePreserving_colSplitMeasurableEquiv {n p : ℕ} (j : Fin p)
    (obsMask : Fin n → Fin p → Bool) :
    MeasurePreserving (colSplitMeasurableEquiv j obsMask) volume (volume.prod volume) := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : MissingCoord obsMask ↦ ℝ)
    (colSplitEquiv j obsMask)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : ColMissingIndex obsMask j ⊕ OtherMissingCoord obsMask j ↦ ℝ))
      volume (volume.prod volume) := by
    simpa [volume_pi] using measurePreserving_sumPiEquivProdPi
      (fun _ : ColMissingIndex obsMask j ⊕ OtherMissingCoord obsMask j ↦ (volume : Measure ℝ))
  rw [colSplitMeasurableEquiv_def]; exact h2.comp h1

/-- Assembles the `q`-dimensional predictor vector $Y_{-j, i} \in \mathbb{R}^q$ for row `i`
from observed data `yObs` and off-column missing entries `yOther`. -/
def assembleOtherNegCoords {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun k : Fin q ↦
    if h : obsMask i (j.succAbove k) = true then yObs i (j.succAbove k)
    else yOther ⟨(i, j.succAbove k), Bool.eq_false_iff.mpr h, Fin.succAbove_ne j k⟩

theorem assembleOtherNegCoords_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (i : Fin n) :
    assembleOtherNegCoords j obsMask yObs yOther i =
      WithLp.toLp 2 fun k : Fin q ↦
        if h : obsMask i (j.succAbove k) = true then yObs i (j.succAbove k)
        else yOther ⟨(i, j.succAbove k), Bool.eq_false_iff.mpr h, Fin.succAbove_ne j k⟩ := by
  unfold assembleOtherNegCoords; rfl

@[simp]
theorem assembleOtherNegCoords_apply {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (i : Fin n) (k : Fin q) :
    assembleOtherNegCoords j obsMask yObs yOther i k =
      if h : obsMask i (j.succAbove k) = true then yObs i (j.succAbove k)
      else yOther ⟨(i, j.succAbove k), Bool.eq_false_iff.mpr h, Fin.succAbove_ne j k⟩ := by
  rw [assembleOtherNegCoords_def]

theorem coordsNegJ_completeDataMatrix_eq {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yMis : MissingCoord obsMask → ℝ) (i : Fin n) :
    coordsNegJ j (completeDataMatrix obsMask yObs yMis i) =
      assembleOtherNegCoords j obsMask yObs (colSplitMeasurableEquiv j obsMask yMis).2 i := by
  ext k
  rw [coordsNegJ_apply, completeDataMatrix_def]; dsimp only
  rw [completeDataRow_def, assembleOtherNegCoords_apply]; dsimp only [WithLp.ofLp_toLp]
  split_ifs with h
  · rfl
  · rw [colSplitMeasurableEquiv_snd_apply]

theorem coordJ_completeDataMatrix_of_obs {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yMis : MissingCoord obsMask → ℝ) (i : ColObservedIndex obsMask j) :
    coordJ j (completeDataMatrix obsMask yObs yMis i.1) = yObs i.1 j := by
  rw [coordJ_apply, completeDataMatrix_def]; dsimp only; rw [completeDataRow_def]; simp [i.2]

theorem coordJ_completeDataMatrix_of_mis {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yMis : MissingCoord obsMask → ℝ) (i : ColMissingIndex obsMask j) :
    coordJ j (completeDataMatrix obsMask yObs yMis i.1) =
      (colSplitMeasurableEquiv j obsMask yMis).1 i := by
  rw [coordJ_apply, completeDataMatrix_def]; dsimp only; rw [completeDataRow_def]
  have hfalse : obsMask i.1 j ≠ true := by simp [i.2]
  simp only [dite_eq_right hfalse]; exact (colSplitMeasurableEquiv_fst_apply j obsMask yMis i).symm

theorem continuous_assembleOtherNegCoords {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Continuous (assembleOtherNegCoords j obsMask yObs) := by
  rw [show assembleOtherNegCoords j obsMask yObs = fun yOther i ↦
      WithLp.toLp 2 fun k : Fin q ↦
        if h : obsMask i (j.succAbove k) = true then yObs i (j.succAbove k)
        else yOther ⟨(i, j.succAbove k), Bool.eq_false_iff.mpr h, Fin.succAbove_ne j k⟩ from
    funext fun yOther ↦ funext fun i ↦ assembleOtherNegCoords_def j obsMask yObs yOther i]
  refine continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  by_cases h : obsMask i (j.succAbove k) = true
  · simp only [dite_eq_left h]; exact continuous_const
  · simp only [dite_eq_right h]
    exact continuous_apply (⟨(i, j.succAbove k), Bool.eq_false_iff.mpr h,
      Fin.succAbove_ne j k⟩ : OtherMissingCoord obsMask j)

@[fun_prop]
theorem measurable_assembleOtherNegCoords {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Measurable (assembleOtherNegCoords j obsMask yObs) :=
  (continuous_assembleOtherNegCoords j obsMask yObs).measurable

end ColumnSplit

section MarginalDataLikelihoodConstant

/-- Marginal data likelihood factor $p(Y_{-j}) = \int \prod_{i=1}^n \mathcal{N}(Y_{-j, i} \mid
\mu_{-j}, \Sigma_{-j})\,\pi(\mathrm{d}\theta_{-j})$ depending only on `yObs` and off-column
missing values `yOther`. -/
def marginalDataLikConst {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ_neg : MarginalParam q,
    ∏ i : Fin n, multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)
      (assembleOtherNegCoords j obsMask yObs yOther i)
    ∂(marginalNIWPriorMeasure j μ₀ τ m Λ)

theorem marginalDataLikConst_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yOther : OtherMissingCoord obsMask j → ℝ) :
    marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther =
      ∫⁻ θ_neg : MarginalParam q,
        ∏ i : Fin n, multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)
          (assembleOtherNegCoords j obsMask yObs yOther i)
        ∂(marginalNIWPriorMeasure j μ₀ τ m Λ) := by unfold marginalDataLikConst; rfl

private lemma ae_posDef_marginalNIWPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∀ᵐ θ_neg ∂marginalNIWPriorMeasure j μ₀ τ m Λ,
      (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef := by
  rw [ae_iff, marginalNIWPriorMeasure_eq j μ₀ hτ hm hΛ]
  have hpre : {θ_neg : MarginalParam q | ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef} =
      Prod.snd ⁻¹' {S : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) |
        (S : Matrix (Fin q) (Fin q) ℝ).PosDef}ᶜ := rfl
  rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_posDefMatrix q).compl,
    map_snd_normalInverseWishartMeasure (coordsNegJ j μ₀) hτ (m - 1) (blockSubmatrix j Λ),
    inverseWishartMeasure_compl_posDef]

theorem marginalDataLikConst_eq_one {n : ℕ} (j : Fin 1) (obsMask : Fin n → Fin 1 → Bool)
    (yObs : Fin n → Fin 1 → ℝ) (μ₀ : EuclideanSpace ℝ (Fin 1)) {τ m : ℝ} (hτ : 0 < τ)
    (hm : (0 : ℝ) < m) {Λ : Matrix (Fin 1) (Fin 1) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther = 1 := by
  have : IsProbabilityMeasure (marginalNIWPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ (by simpa using hm) hΛ
  rw [marginalDataLikConst_def]
  have hone : ∀ θ_neg : MarginalParam 0,
      (∏ i : Fin n, multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin 0) (Fin 0) ℝ)
        (assembleOtherNegCoords j obsMask yObs yOther i)) = 1 := fun θ_neg ↦ by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    have hsub : assembleOtherNegCoords j obsMask yObs yOther i - θ_neg.1 = 0 :=
      Subsingleton.elim _ _
    simp [hsub, Matrix.det_isEmpty]
  simp_rw [hone]; rw [lintegral_one, measure_univ]

theorem marginalDataLikConst_eq_niwMarginal {n q' : ℕ} (j : Fin (q' + 2))
    (obsMask : Fin n → Fin (q' + 2) → Bool) (yObs : Fin n → Fin (q' + 2) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q' + 2))) {τ m : ℝ} (hτ : 0 < τ)
    (hm : ((q' + 1 : ℕ) : ℝ) < m) {Λ : Matrix (Fin (q' + 2)) (Fin (q' + 2)) ℝ}
    (hΛ : Λ.PosDef) (yOther : OtherMissingCoord obsMask j → ℝ) :
    marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther =
      ENNReal.ofReal (niwMarginalLikelihoodReal (q := q') (coordsNegJ j μ₀) τ (m - 1)
        (blockSubmatrix j Λ) (assembleOtherNegCoords j obsMask yObs yOther)) := by
  have hm1 : (q' : ℝ) < m - 1 := by push_cast at hm ⊢; linarith
  rw [marginalDataLikConst_def]
  have hae : (fun θ_neg : MarginalParam (q' + 1) ↦ ∏ i : Fin n, multivariateGaussianPDF θ_neg.1
        (θ_neg.2 : Matrix (Fin (q' + 1)) (Fin (q' + 1)) ℝ)
        (assembleOtherNegCoords j obsMask yObs yOther i)) =ᵐ[
        marginalNIWPriorMeasure j μ₀ τ m Λ]
      fun θ_neg ↦ completeDataLikelihood (assembleOtherNegCoords j obsMask yObs yOther) θ_neg := by
    filter_upwards [ae_posDef_marginalNIWPriorMeasure j μ₀ hτ hm hΛ] with θ_neg hS
    exact (completeDataLikelihood_of_posDef _ hS).symm
  rw [lintegral_congr_ae hae, marginalNIWPriorMeasure_eq j μ₀ hτ hm hΛ]
  exact lintegral_completeDataLikelihood_niw (coordsNegJ j μ₀) hτ hm1
    (posDef_blockSubmatrix j hΛ) (assembleOtherNegCoords j obsMask yObs yOther)

theorem marginalDataLikConst_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    0 < marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther := by
  cases q with
  | zero =>
    rw [marginalDataLikConst_eq_one j obsMask yObs μ₀ hτ (by simpa using hm) hΛ]; exact one_pos
  | succ q' =>
    have hm_q1 : ((q' + 1 : ℕ) : ℝ) - 1 < m - 1 := by push_cast at hm ⊢; linarith
    rw [marginalDataLikConst_eq_niwMarginal j obsMask yObs μ₀ hτ hm hΛ]
    exact ENNReal.ofReal_pos.mpr
      (niwMarginalLikelihoodReal_pos (coordsNegJ j μ₀) hτ hm_q1 (posDef_blockSubmatrix j hΛ) _)

theorem marginalDataLikConst_lt_top {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther < ⊤ := by
  cases q with
  | zero =>
    rw [marginalDataLikConst_eq_one j obsMask yObs μ₀ hτ (by simpa using hm) hΛ]
    exact ENNReal.one_lt_top
  | succ q' =>
    rw [marginalDataLikConst_eq_niwMarginal j obsMask yObs μ₀ hτ hm hΛ]; exact ENNReal.ofReal_lt_top

theorem continuous_marginalDataLikConst_toReal {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    Continuous fun yOther : OtherMissingCoord obsMask j → ℝ ↦
      (marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther).toReal := by
  cases q with
  | zero =>
    have heq : (fun yOther : OtherMissingCoord obsMask j → ℝ ↦
        (marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther).toReal) = fun _ ↦ 1 := by
      funext yOther
      rw [marginalDataLikConst_eq_one j obsMask yObs μ₀ hτ (by simpa using hm) hΛ,
        ENNReal.toReal_one]
    rw [heq]; exact continuous_const
  | succ q' =>
    have hm_q1 : ((q' + 1 : ℕ) : ℝ) - 1 < m - 1 := by push_cast at hm ⊢; linarith
    have hΛ_neg : (blockSubmatrix j Λ).PosDef := posDef_blockSubmatrix j hΛ
    have heq : (fun yOther : OtherMissingCoord obsMask j → ℝ ↦
          (marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther).toReal) =
        fun yOther ↦ niwMarginalLikelihoodReal (q := q') (coordsNegJ j μ₀) τ (m - 1)
          (blockSubmatrix j Λ) (assembleOtherNegCoords j obsMask yObs yOther) := by
      funext yOther
      rw [marginalDataLikConst_eq_niwMarginal j obsMask yObs μ₀ hτ hm hΛ]
      exact ENNReal.toReal_ofReal
        (niwMarginalLikelihoodReal_pos (coordsNegJ j μ₀) hτ hm_q1 hΛ_neg _).le
    rw [heq]
    let obsMask' : Fin n → Fin (q' + 1) → Bool := fun _ _ ↦ false
    let φ : (OtherMissingCoord obsMask j → ℝ) → (MissingCoord obsMask' → ℝ) :=
      fun yOther c ↦ assembleOtherNegCoords j obsMask yObs yOther c.1.1 c.1.2
    have hφ : Continuous φ := continuous_pi fun c ↦
      (continuous_apply c.1.2).comp ((PiLp.continuous_ofLp 2 _).comp
        ((continuous_apply c.1.1).comp (continuous_assembleOtherNegCoords j obsMask yObs)))
    have hcomp : (fun yOther ↦ niwMarginalLikelihoodReal (q := q') (coordsNegJ j μ₀) τ (m - 1)
          (blockSubmatrix j Λ) (assembleOtherNegCoords j obsMask yObs yOther)) =
        fun yOther ↦ niwMarginalLikelihoodReal (q := q') (coordsNegJ j μ₀) τ (m - 1)
          (blockSubmatrix j Λ) (completeDataMatrix obsMask' 0 (φ yOther)) := by
      funext yOther; congr 1; ext i k
      rw [completeDataMatrix_def]; dsimp only; rw [completeDataRow_def]; rfl
    rw [hcomp]
    exact (continuous_niwMarginalLikelihoodReal_completeDataMatrix obsMask' 0
      (coordsNegJ j μ₀) hτ hΛ_neg).comp hφ

theorem marginalDataLikConst_le_on_compact {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {K : Set (OtherMissingCoord obsMask j → ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ yOther ∈ K,
      marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther ≤ ENNReal.ofReal M := by
  by_cases hne : K.Nonempty
  · obtain ⟨y₀, _, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_marginalDataLikConst_toReal j obsMask yObs μ₀ hτ hm hΛ).continuousOn
    have hpos : 0 < (marginalDataLikConst j obsMask yObs μ₀ τ m Λ y₀).toReal :=
      ENNReal.toReal_pos (marginalDataLikConst_pos j obsMask yObs μ₀ hτ hm hΛ y₀).ne'
        (marginalDataLikConst_lt_top j obsMask yObs μ₀ hτ hm hΛ y₀).ne
    refine ⟨(marginalDataLikConst j obsMask yObs μ₀ τ m Λ y₀).toReal, hpos, fun y hy ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (marginalDataLikConst_lt_top j obsMask yObs μ₀ hτ hm hΛ y).ne]
    exact ENNReal.ofReal_le_ofReal (hmax hy)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩

end MarginalDataLikelihoodConstant

section TwoStageFCSKernel

private lemma measurable_scalarGaussianPDFReal_comp {X : Type*} [MeasurableSpace X]
    {m v x : X → ℝ} (hm : Measurable m) (hv : Measurable v) (hx : Measurable x) :
    Measurable fun p ↦ scalarGaussianPDFReal (m p) (v p) (x p) := by
  simp_rw [scalarGaussianPDFReal_def]
  refine Measurable.ite (measurableSet_Ioi.preimage hv) ?_ measurable_const
  exact ((measurable_const.mul hv).pow_const (-(1 / 2 : ℝ))).mul
    (Real.measurable_exp.comp (((hx.sub hm).pow_const 2).neg.div (measurable_const.mul hv)))

/-- Observed column-`j` regression likelihood $\prod_{i : \mathrm{obs}_j}
\mathcal{N}(y_{i, j} \mid \alpha_j + \langle \beta_j, y_{-j, i} \rangle, \sigma_j)$, guarded
to vanish when $\sigma_j \le 0$. -/
def regObsLikelihood {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ)
    (θ_j : RegressionParam q) : ℝ≥0∞ := by
  classical
  exact if 0 < θ_j.2.2 then
    ∏ i : ColObservedIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
      (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫) θ_j.2.2 (yObs i.1 j))
  else 0

theorem regObsLikelihood_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (θ_j : RegressionParam q) :
    regObsLikelihood j obsMask yObs yOther θ_j = by
      classical
      exact if 0 < θ_j.2.2 then
        ∏ i : ColObservedIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
          (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
          θ_j.2.2 (yObs i.1 j))
      else 0 := by unfold regObsLikelihood; rfl

@[simp]
theorem regObsLikelihood_of_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) {θ_j : RegressionParam q}
    (hσ : 0 < θ_j.2.2) :
    regObsLikelihood j obsMask yObs yOther θ_j =
      ∏ i : ColObservedIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
        (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
        θ_j.2.2 (yObs i.1 j)) := by
  classical
  rw [regObsLikelihood_def, ite_eq_left hσ]

@[simp]
theorem regObsLikelihood_of_nonpos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) {θ_j : RegressionParam q}
    (hσ : θ_j.2.2 ≤ 0) : regObsLikelihood j obsMask yObs yOther θ_j = 0 := by
  classical
  rw [regObsLikelihood_def, ite_eq_right (not_lt.mpr hσ)]

theorem measurable_uncurry_regObsLikelihood {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Measurable fun p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q ↦
      regObsLikelihood j obsMask yObs p.1 p.2 := by
  classical
  simp_rw [regObsLikelihood_def]
  have hσ_m : Measurable fun p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q ↦
      p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine Measurable.ite (measurableSet_Ioi.preimage hσ_m) ?_ measurable_const
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hmean : Measurable fun p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q ↦
      p.2.1 + ⟪p.2.2.1, assembleOtherNegCoords j obsMask yObs p.1 i.1⟫ :=
    (measurable_fst.comp measurable_snd).add (continuous_inner.measurable.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_pi_apply i.1).comp
          ((measurable_assembleOtherNegCoords j obsMask yObs).comp measurable_fst))))
  exact (measurable_scalarGaussianPDFReal_comp hmean hσ_m measurable_const).ennreal_ofReal

@[fun_prop]
theorem measurable_regObsLikelihood {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    Measurable (regObsLikelihood j obsMask yObs yOther) :=
  (measurable_uncurry_regObsLikelihood j obsMask yObs).comp
    ((measurable_const (a := yOther)).prodMk measurable_id)

/-- Missing column-`j` regression likelihood $\prod_{i : \mathrm{mis}_j}
\mathcal{N}(y_{i, j}^{\mathrm{mis}} \mid \alpha_j + \langle \beta_j, y_{-j, i} \rangle,
\sigma_j)$, guarded to vanish when $\sigma_j \le 0$. -/
def regMisLikelihood {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ)
    (yCol : ColMissingIndex obsMask j → ℝ) (θ_j : RegressionParam q) : ℝ≥0∞ := by
  classical
  exact if 0 < θ_j.2.2 then
    ∏ i : ColMissingIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
      (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫) θ_j.2.2 (yCol i))
  else 0

theorem regMisLikelihood_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (yCol : ColMissingIndex obsMask j → ℝ)
    (θ_j : RegressionParam q) :
    regMisLikelihood j obsMask yObs yOther yCol θ_j = by
      classical
      exact if 0 < θ_j.2.2 then
        ∏ i : ColMissingIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
          (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
          θ_j.2.2 (yCol i))
      else 0 := by unfold regMisLikelihood; rfl

@[simp]
theorem regMisLikelihood_of_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (yCol : ColMissingIndex obsMask j → ℝ)
    {θ_j : RegressionParam q} (hσ : 0 < θ_j.2.2) :
    regMisLikelihood j obsMask yObs yOther yCol θ_j =
      ∏ i : ColMissingIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
        (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
        θ_j.2.2 (yCol i)) := by
  classical
  rw [regMisLikelihood_def, ite_eq_left hσ]

@[simp]
theorem regMisLikelihood_of_nonpos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (yCol : ColMissingIndex obsMask j → ℝ)
    {θ_j : RegressionParam q} (hσ : θ_j.2.2 ≤ 0) :
    regMisLikelihood j obsMask yObs yOther yCol θ_j = 0 := by
  classical
  rw [regMisLikelihood_def, ite_eq_right (not_lt.mpr hσ)]

theorem measurable_uncurry_regMisLikelihood {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Measurable fun p : ((OtherMissingCoord obsMask j → ℝ) × (ColMissingIndex obsMask j → ℝ)) ×
        RegressionParam q ↦ regMisLikelihood j obsMask yObs p.1.1 p.1.2 p.2 := by
  classical
  simp_rw [regMisLikelihood_def]
  have hσ_m : Measurable fun p : ((OtherMissingCoord obsMask j → ℝ) ×
        (ColMissingIndex obsMask j → ℝ)) × RegressionParam q ↦ p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine Measurable.ite (measurableSet_Ioi.preimage hσ_m) ?_ measurable_const
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hmean : Measurable fun p : ((OtherMissingCoord obsMask j → ℝ) ×
        (ColMissingIndex obsMask j → ℝ)) × RegressionParam q ↦
      p.2.1 + ⟪p.2.2.1, assembleOtherNegCoords j obsMask yObs p.1.1 i.1⟫ :=
    (measurable_fst.comp measurable_snd).add (continuous_inner.measurable.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_pi_apply i.1).comp ((measurable_assembleOtherNegCoords j obsMask yObs).comp
          (measurable_fst.comp measurable_fst)))))
  have hx : Measurable fun p : ((OtherMissingCoord obsMask j → ℝ) ×
        (ColMissingIndex obsMask j → ℝ)) × RegressionParam q ↦ p.1.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  exact (measurable_scalarGaussianPDFReal_comp hmean hσ_m hx).ennreal_ofReal

theorem measurable_regMisLikelihood {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) (yCol : ColMissingIndex obsMask j → ℝ) :
    Measurable (regMisLikelihood j obsMask yObs yOther yCol) :=
  (measurable_uncurry_regMisLikelihood j obsMask yObs).comp
    ((measurable_const (a := (yOther, yCol))).prodMk measurable_id)

private lemma ae_pos_sigma_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∀ᵐ θ_j ∂conditionalRegressionPriorMeasure j μ₀ τ m Λ, 0 < θ_j.2.2 := by
  have hmeas : Measurable (fun θ_j : RegressionParam q ↦ θ_j.2.2) :=
    measurable_snd.comp measurable_snd
  rw [ae_iff]
  have hpre : {θ_j : RegressionParam q | ¬ 0 < θ_j.2.2} =
      (fun θ_j : RegressionParam q ↦ θ_j.2.2) ⁻¹' (Set.Ioi (0 : ℝ))ᶜ := rfl
  rw [hpre, ← Measure.map_apply hmeas measurableSet_Ioi.compl,
    map_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ]
  exact ae_iff.mp (ae_pos_inverseGammaMeasure (m / 2) (schurScalar j Λ / 2))

theorem regObsLikelihood_integral_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    0 < ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
      ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ) := by
  have : IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  refine (lintegral_pos_iff_support (measurable_regObsLikelihood j obsMask yObs yOther)).mpr ?_
  have hsub : {θ_j : RegressionParam q | 0 < θ_j.2.2} ⊆
      Function.support (regObsLikelihood j obsMask yObs yOther) := by
    intro θ_j hσ; simp only [Function.mem_support, ne_eq]
    rw [regObsLikelihood_of_pos j obsMask yObs yOther hσ]
    have hprod_pos : 0 < ∏ i : ColObservedIndex obsMask j, scalarGaussianPDFReal
        (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
        θ_j.2.2 (yObs i.1 j) := Finset.prod_pos fun i _ ↦ by
      rw [scalarGaussianPDFReal_of_pos hσ]
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hσ) _)
        (Real.exp_pos _)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ scalarGaussianPDFReal_nonneg _ _ _]
    exact (ENNReal.ofReal_pos.mpr hprod_pos).ne'
  have hsupp_compl : conditionalRegressionPriorMeasure j μ₀ τ m Λ
      (Function.support (regObsLikelihood j obsMask yObs yOther))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub)
      (ae_iff.mp (ae_pos_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ))
  by_contra hle
  have hzero : conditionalRegressionPriorMeasure j μ₀ τ m Λ
      (Function.support (regObsLikelihood j obsMask yObs yOther)) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have huniv : (1 : ℝ≥0∞) = 0 := by
    rw [← measure_univ (μ := conditionalRegressionPriorMeasure j μ₀ τ m Λ),
      ← Set.union_compl_self (Function.support (regObsLikelihood j obsMask yObs yOther))]
    exact measure_union_null hzero hsupp_compl
  exact one_ne_zero huniv

theorem regObsLikelihood_integral_uniform_le {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∃ C_obs : ℝ, 0 < C_obs ∧ ∀ yOther : OtherMissingCoord obsMask j → ℝ,
      ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
        ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ) ≤ ENNReal.ofReal C_obs := by
  let k_obs : ℕ := Fintype.card (ColObservedIndex obsMask j)
  let a : ℝ := m / 2; let a' : ℝ := m / 2 + (k_obs : ℝ) / 2; let r : ℝ := schurScalar j Λ / 2
  have ha : 0 < a := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; dsimp [a]; linarith
  have ha' : 0 < a' := by dsimp [a']; positivity
  have hr : 0 < r :=
    half_pos ((posDef_iff_blockSubmatrix_and_schurScalar_pos j ⟨Λ, hΛ.isHermitian⟩).mp hΛ).2
  let C_obs : ℝ := (2 * Real.pi) ^ (-(k_obs : ℝ) / 2) *
    (Real.Gamma a' / Real.Gamma a) * r ^ (-(k_obs : ℝ) / 2)
  have hC_pos : 0 < C_obs := by
    have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos ha'
    dsimp [C_obs]; positivity
  refine ⟨C_obs, hC_pos, fun yOther ↦ ?_⟩
  let g : ℝ → ℝ≥0∞ := fun σ ↦
    if 0 < σ then ENNReal.ofReal ((2 * Real.pi * σ) ^ (-(k_obs : ℝ) / 2)) else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi
    ((measurable_const.mul measurable_id).pow_const _).ennreal_ofReal measurable_const
  have hpt : ∀ θ_j : RegressionParam q,
      regObsLikelihood j obsMask yObs yOther θ_j ≤ g θ_j.2.2 := fun θ_j ↦ by
    by_cases hσ : 0 < θ_j.2.2
    · rw [regObsLikelihood_of_pos j obsMask yObs yOther hσ]; simp only [g, ite_eq_left hσ]
      have hfactor : ∀ i : ColObservedIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
            (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
            θ_j.2.2 (yObs i.1 j)) ≤
          ENNReal.ofReal ((2 * Real.pi * θ_j.2.2) ^ (-(1 / 2 : ℝ))) := fun i ↦ by
        refine ENNReal.ofReal_le_ofReal ?_; rw [scalarGaussianPDFReal_of_pos hσ]
        refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) ?_
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      calc (∏ i : ColObservedIndex obsMask j, ENNReal.ofReal (scalarGaussianPDFReal
              (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
              θ_j.2.2 (yObs i.1 j)))
          ≤ ∏ _i : ColObservedIndex obsMask j,
              ENNReal.ofReal ((2 * Real.pi * θ_j.2.2) ^ (-(1 / 2 : ℝ))) :=
            Finset.prod_le_prod fun i _ ↦ hfactor i
        _ = ENNReal.ofReal (((2 * Real.pi * θ_j.2.2) ^ (-(1 / 2 : ℝ))) ^ k_obs) := by
            rw [Finset.prod_const, Finset.card_univ,
              ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _) k_obs]
        _ = ENNReal.ofReal ((2 * Real.pi * θ_j.2.2) ^ (-(k_obs : ℝ) / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 2; ring
    · rw [regObsLikelihood_of_nonpos j obsMask yObs yOther (not_lt.mp hσ)]; exact bot_le
  have hid : ∀ σ : ℝ, inverseGammaPDF a r σ * g σ = ENNReal.ofReal C_obs * inverseGammaPDF a' r σ :=
    fun σ ↦ by
      by_cases hσ : 0 < σ
      · simp only [g, ite_eq_left hσ]
        rw [inverseGammaPDF_eq_ofReal, inverseGammaPDF_eq_ofReal,
          ← ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg a r σ), ← ENNReal.ofReal_mul hC_pos.le]
        congr 1
        rw [inverseGammaPDFReal_of_pos ha hr hσ, inverseGammaPDFReal_of_pos ha' hr hσ,
          Real.mul_rpow (by positivity) hσ.le]
        have hσ_pow : σ ^ (-a - 1) * σ ^ (-(k_obs : ℝ) / 2) = σ ^ (-a' - 1) := by
          rw [← Real.rpow_add hσ]; congr 1; dsimp [a, a']; ring
        have hr_pow : r ^ (-(k_obs : ℝ) / 2) * r ^ a' = r ^ a := by
          rw [← Real.rpow_add hr]; congr 1; dsimp [a, a']; ring
        have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
        have hGa' : Real.Gamma a' ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
        dsimp [C_obs]; rw [← hσ_pow, ← hr_pow]
        have hG : r ^ a' / Real.Gamma a =
            (Real.Gamma a' / Real.Gamma a) * (r ^ a' / Real.Gamma a') := by field_simp
        calc (r ^ (-(k_obs : ℝ) / 2) * r ^ a') / Real.Gamma a * σ ^ (-a - 1) * Real.exp (-r / σ) *
              ((2 * Real.pi) ^ (-(k_obs : ℝ) / 2) * σ ^ (-(k_obs : ℝ) / 2))
            = (2 * Real.pi) ^ (-(k_obs : ℝ) / 2) * (r ^ (-(k_obs : ℝ) / 2) *
                (r ^ a' / Real.Gamma a)) * (σ ^ (-a - 1) * σ ^ (-(k_obs : ℝ) / 2)) *
                Real.exp (-r / σ) := by ring
          _ = (2 * Real.pi) ^ (-(k_obs : ℝ) / 2) * (Real.Gamma a' / Real.Gamma a) *
                r ^ (-(k_obs : ℝ) / 2) * (r ^ a' / Real.Gamma a' *
                  (σ ^ (-a - 1) * σ ^ (-(k_obs : ℝ) / 2)) * Real.exp (-r / σ)) := by rw [hG]; ring
      · simp [inverseGammaPDF_of_nonpos (not_lt.mp hσ)]
  have hint_one : (∫⁻ σ, inverseGammaPDF a' r σ ∂volume) = 1 := by
    have : IsProbabilityMeasure (inverseGammaMeasure a' r) :=
      isProbabilityMeasure_inverseGammaMeasure ha' hr
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← inverseGammaMeasure_eq_withDensity, measure_univ]
  calc (∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
          ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ))
      ≤ ∫⁻ θ_j, g θ_j.2.2 ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ) := lintegral_mono hpt
    _ = ∫⁻ σ, g σ ∂((conditionalRegressionPriorMeasure j μ₀ τ m Λ).map (fun θ ↦ θ.2.2)) :=
        (lintegral_map hg_meas (measurable_snd.comp measurable_snd)).symm
    _ = ∫⁻ σ, inverseGammaPDF a r σ * g σ ∂volume := by
        rw [map_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ,
          inverseGammaMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul₀
          (measurable_inverseGammaPDF a r).aemeasurable hg_meas.aemeasurable]; rfl
    _ = ∫⁻ σ, ENNReal.ofReal C_obs * inverseGammaPDF a' r σ ∂volume := lintegral_congr hid
    _ = ENNReal.ofReal C_obs := by
        rw [lintegral_const_mul _ (measurable_inverseGammaPDF a' r), hint_one, mul_one]

private lemma isFiniteMeasure_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    IsFiniteMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) := by
  classical
  by_cases hp : 0 < τ ∧ (q : ℝ) < m ∧ Λ.PosDef
  · have := isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hp.1 hp.2.1 hp.2.2
    infer_instance
  · rw [conditionalRegressionPriorMeasure_def, ite_eq_right hp]; infer_instance

/-- Conditional regression parameter posterior kernel
`yOther ↦ p(θ_j | Y_j^obs, Y_{-j} = (yObs_{-j}, yOther))`. -/
def fcsRegressionParamPosteriorKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel (OtherMissingCoord obsMask j → ℝ) (RegressionParam q) where
  toFun yOther := bayesPosterior (conditionalRegressionPriorMeasure j μ₀ τ m Λ)
    (regObsLikelihood j obsMask yObs yOther)
  measurable' := by
    let π := conditionalRegressionPriorMeasure j μ₀ τ m Λ
    have : IsFiniteMeasure π := isFiniteMeasure_conditionalRegressionPriorMeasure j μ₀ τ m Λ
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have huniv : Measurable fun yOther : OtherMissingCoord obsMask j → ℝ ↦
        (π.withDensity (regObsLikelihood j obsMask yObs yOther)) Set.univ := by
      have heq : (fun yOther : OtherMissingCoord obsMask j → ℝ ↦
            (π.withDensity (regObsLikelihood j obsMask yObs yOther)) Set.univ) =
          fun yOther ↦ ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j ∂π := by
        funext yOther; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rw [heq]; exact (measurable_uncurry_regObsLikelihood j obsMask yObs).lintegral_prod_right'
    have hset : Measurable fun yOther : OtherMissingCoord obsMask j → ℝ ↦
        (π.withDensity (regObsLikelihood j obsMask yObs yOther)) s := by
      have heq : (fun yOther : OtherMissingCoord obsMask j → ℝ ↦
            (π.withDensity (regObsLikelihood j obsMask yObs yOther)) s) =
          fun yOther ↦ ∫⁻ θ_j, (Set.univ ×ˢ s).indicator
            (fun p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q ↦
              regObsLikelihood j obsMask yObs p.1 p.2) (yOther, θ_j) ∂π := by
        funext yOther; rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        refine lintegral_congr fun θ_j ↦ ?_; by_cases hmem : θ_j ∈ s <;> simp [hmem]
      rw [heq]
      exact ((measurable_uncurry_regObsLikelihood j obsMask yObs).indicator
        (MeasurableSet.univ.prod hs)).lintegral_prod_right'
    simp_rw [bayesPosterior_apply]; exact huniv.inv.mul hset

@[simp]
theorem fcsRegressionParamPosteriorKernel_apply {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yOther : OtherMissingCoord obsMask j → ℝ) :
    fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ yOther =
      bayesPosterior (conditionalRegressionPriorMeasure j μ₀ τ m Λ)
        (regObsLikelihood j obsMask yObs yOther) := by
  unfold fcsRegressionParamPosteriorKernel; rfl

private instance instIsFiniteKernelFcsRegressionParamPosterior {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    IsFiniteKernel (fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ) :=
  ⟨1, ENNReal.one_lt_top, fun yOther ↦ by
    rw [fcsRegressionParamPosteriorKernel_apply, bayesPosterior_apply]
    exact ENNReal.inv_mul_le_one _⟩

theorem isMarkovKernel_fcsRegressionParamPosteriorKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsMarkovKernel (fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ) where
  isProbabilityMeasure yOther := by
    rw [fcsRegressionParamPosteriorKernel_apply]
    refine isProbabilityMeasure_bayesPosterior _ _ ?_ ?_
    · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact regObsLikelihood_integral_pos j obsMask yObs μ₀ hτ hm hΛ yOther
    · obtain ⟨_, _, hle⟩ := regObsLikelihood_integral_uniform_le j obsMask yObs μ₀ hτ hm hΛ
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (lt_of_le_of_lt (hle yOther) ENNReal.ofReal_lt_top).ne

private lemma measurable_measure_pi_fin (d : ℕ) : ∀ {X α : Type*}
    [MeasurableSpace X] [MeasurableSpace α] (μ : Fin d → X → Measure α),
    (∀ i, Measurable (μ i)) → (∀ i x, IsProbabilityMeasure (μ i x)) →
    Measurable fun x : X ↦ Measure.pi fun i : Fin d ↦ μ i x := by
  induction d with
  | zero =>
    intro X α _ _ μ _ _
    have hconst : (fun x : X ↦ Measure.pi fun i : Fin 0 ↦ μ i x) =
        fun _ ↦ Measure.pi fun _ : Fin 0 ↦ (0 : Measure α) := by
      funext x; congr 1; funext i; exact Fin.elim0 i
    exact hconst ▸ measurable_const
  | succ d ih =>
    intro X α _ _ μ hμ hprob
    have : ∀ i x, IsProbabilityMeasure (μ i x) := hprob
    let κ₀ : Kernel X α := ⟨μ 0, hμ 0⟩
    have : IsMarkovKernel κ₀ := ⟨hprob 0⟩
    have hIH := ih (fun i ↦ μ i.succ) (fun i ↦ hμ i.succ) (fun i ↦ hprob i.succ)
    let κ₁ : Kernel X (Fin d → α) := ⟨fun x ↦ Measure.pi fun i : Fin d ↦ μ i.succ x, hIH⟩
    have : IsMarkovKernel κ₁ :=
      ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i : Fin d ↦ μ i.succ x))⟩
    have hprod : Measurable fun x ↦ (μ 0 x).prod (Measure.pi fun i : Fin d ↦ μ i.succ x) := by
      have heq : (fun x ↦ (μ 0 x).prod (Measure.pi fun i : Fin d ↦ μ i.succ x)) =
          ⇑(κ₀ ×ₖ κ₁) := funext fun x ↦ (Kernel.prod_apply κ₀ κ₁ x).symm
      rw [heq]; exact Kernel.measurable (κ₀ ×ₖ κ₁)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ α) 0
    have heq_pi : (fun x ↦ Measure.pi fun i : Fin (d + 1) ↦ μ i x) =
        fun x ↦ ((μ 0 x).prod (Measure.pi fun i : Fin d ↦ μ i.succ x)).map e.symm := funext fun x ↦
      ((measurePreserving_piFinSuccAbove (fun i ↦ μ i x) 0).symm.map_eq).symm
    rw [heq_pi]; exact (Measure.measurable_map _ e.symm.measurable).comp hprod

private lemma measurable_measure_pi {ι X α : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace α] (μ : ι → X → Measure α) (hμ : ∀ i, Measurable (μ i))
    (hprob : ∀ i x, IsProbabilityMeasure (μ i x)) :
    Measurable fun x : X ↦ Measure.pi fun i : ι ↦ μ i x := by
  have : ∀ i x, IsProbabilityMeasure (μ i x) := hprob
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin := measurable_measure_pi_fin (Fintype.card ι)
    (fun k ↦ μ (e k)) (fun k ↦ hμ (e k)) (fun k ↦ hprob (e k))
  let e_pi := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e
  have heq : (fun x : X ↦ Measure.pi fun i : ι ↦ μ i x) =
      fun x ↦ (Measure.pi fun k : Fin (Fintype.card ι) ↦ μ (e k) x).map e_pi :=
    funext fun x ↦ (Measure.pi_map_piCongrLeft e (fun i ↦ μ i x)).symm
  rw [heq]; exact (Measure.measurable_map _ e_pi.measurable).comp hfin

/-- Conditional column-`j` imputation kernel drawing independent scalar normal imputations
$y_{i, j}^{\mathrm{mis}} \sim \mathcal{N}(\alpha_j + \langle \beta_j, y_{-j, i} \rangle,
\sigma_j)$ across all missing row indices `i : ColMissingIndex obsMask j`. -/
def fcsRegressionImputeKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Kernel ((OtherMissingCoord obsMask j → ℝ) × RegressionParam q)
      (ColMissingIndex obsMask j → ℝ) where
  toFun p := Measure.pi fun i : ColMissingIndex obsMask j ↦
    scalarGaussian (p.2.1 + ⟪p.2.2.1, assembleOtherNegCoords j obsMask yObs p.1 i.1⟫) p.2.2.2
  measurable' := by
    refine measurable_measure_pi _ (fun i ↦ ?_) (fun i p ↦ inferInstance)
    have hmean : Measurable fun p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q ↦
        p.2.1 + ⟪p.2.2.1, assembleOtherNegCoords j obsMask yObs p.1 i.1⟫ :=
      (measurable_fst.comp measurable_snd).add (continuous_inner.measurable.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_pi_apply i.1).comp
            ((measurable_assembleOtherNegCoords j obsMask yObs).comp measurable_fst))))
    exact measurable_scalarGaussian.comp
      (hmean.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))

@[simp]
theorem fcsRegressionImputeKernel_apply {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (p : (OtherMissingCoord obsMask j → ℝ) × RegressionParam q) :
    fcsRegressionImputeKernel j obsMask yObs p =
      Measure.pi fun i : ColMissingIndex obsMask j ↦
        scalarGaussian (p.2.1 + ⟪p.2.2.1, assembleOtherNegCoords j obsMask yObs p.1 i.1⟫)
          p.2.2.2 := by unfold fcsRegressionImputeKernel; rfl

instance instIsMarkovKernelFcsRegressionImputeKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    IsMarkovKernel (fcsRegressionImputeKernel j obsMask yObs) where
  isProbabilityMeasure p := by rw [fcsRegressionImputeKernel_apply]; infer_instance

theorem fcsRegressionImputeKernel_eval_eq_normalLinearRegression {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) {θ_j : RegressionParam q}
    (hσ : 0 < θ_j.2.2) (i : ColMissingIndex obsMask j) :
    (fcsRegressionImputeKernel j obsMask yObs (yOther, θ_j)).map (fun yCol ↦ yCol i) =
      normalLinearRegressionKernel ⟨θ_j.1, θ_j.2.1, ⟨θ_j.2.2, hσ⟩⟩
        (assembleOtherNegCoords j obsMask yObs yOther i.1) := by
  rw [fcsRegressionImputeKernel_apply]
  have heval := (measurePreserving_eval (fun k : ColMissingIndex obsMask j ↦
    scalarGaussian (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther k.1⟫)
      θ_j.2.2) i).map_eq
  rw [heval, scalarGaussian_eq_gaussianReal _ hσ, normalLinearRegressionKernel_apply]

theorem fcsRegressionImputeKernel_eq_withDensity {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) {θ_j : RegressionParam q}
    (hσ : 0 < θ_j.2.2) :
    fcsRegressionImputeKernel j obsMask yObs (yOther, θ_j) =
      volume.withDensity (fun yCol ↦ regMisLikelihood j obsMask yObs yOther yCol θ_j) := by
  rw [fcsRegressionImputeKernel_apply]
  let f : ColMissingIndex obsMask j → ℝ → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal
    (scalarGaussianPDFReal (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫)
      θ_j.2.2 x)
  have hcomp : (fun i : ColMissingIndex obsMask j ↦ scalarGaussian
        (θ_j.1 + ⟪θ_j.2.1, assembleOtherNegCoords j obsMask yObs yOther i.1⟫) θ_j.2.2) =
      fun i ↦ (volume : Measure ℝ).withDensity (f i) :=
    funext fun i ↦ scalarGaussian_eq_withDensity _ hσ
  have hf_meas : ∀ i, Measurable (f i) :=
    fun i ↦ (measurable_scalarGaussianPDFReal _ _).ennreal_ofReal
  have hsf : ∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := fun i ↦ by
    rw [← congr_fun hcomp i]; infer_instance
  rw [hcomp, TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ)) hf_meas, ← volume_pi]
  congr 1; funext yCol; exact (regMisLikelihood_of_pos j obsMask yObs yOther yCol hσ).symm

/-- Column-`j` raw FCS kernel mapping off-column missing data `yOther` to a new draw of
column-`j` missing values `yCol` via the two-stage composition `fcsSingleVariableStepKernel`. -/
def fcsColumnRawKernel {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel (OtherMissingCoord obsMask j → ℝ) (ColMissingIndex obsMask j → ℝ) :=
  fcsSingleVariableStepKernel
    (fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ)
    (fcsRegressionImputeKernel j obsMask yObs)

theorem fcsColumnRawKernel_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ =
      fcsSingleVariableStepKernel
        (fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ)
        (fcsRegressionImputeKernel j obsMask yObs) := by unfold fcsColumnRawKernel; rfl

theorem fcsColumnRawKernel_apply {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ)
    {A : Set (ColMissingIndex obsMask j → ℝ)} (hA : MeasurableSet A) :
    fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ yOther A =
      ∫⁻ θ_j, fcsRegressionImputeKernel j obsMask yObs (yOther, θ_j) A
        ∂(fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ τ m Λ yOther) := by
  rw [fcsColumnRawKernel_def]; exact fcsSingleVariableStepKernel_apply _ _ yOther hA

theorem isMarkovKernel_fcsColumnRawKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsMarkovKernel (fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ) := by
  have := isMarkovKernel_fcsRegressionParamPosteriorKernel j obsMask yObs μ₀ hτ hm hΛ
  rw [fcsColumnRawKernel_def]; infer_instance

/-- Full-state Markov kernel on missing-data vectors `MissingCoord obsMask → ℝ` performing one
variable-wise FCS update on column `j` while holding all off-column missing entries `yOther`
fixed. -/
def fcsColumnStepKernel {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel (MissingCoord obsMask → ℝ) (MissingCoord obsMask → ℝ) :=
  Kernel.deterministic
      (fun p : (ColMissingIndex obsMask j → ℝ) × (OtherMissingCoord obsMask j → ℝ) ↦
        (colSplitMeasurableEquiv j obsMask).symm p)
      (colSplitMeasurableEquiv j obsMask).symm.measurable ∘ₖ
    ((fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ ×ₖ Kernel.id) ∘ₖ
      Kernel.deterministic
        (fun yMis : MissingCoord obsMask → ℝ ↦ (colSplitMeasurableEquiv j obsMask yMis).2)
        (measurable_snd.comp (colSplitMeasurableEquiv j obsMask).measurable))

theorem fcsColumnStepKernel_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ =
      Kernel.deterministic
          (fun p : (ColMissingIndex obsMask j → ℝ) × (OtherMissingCoord obsMask j → ℝ) ↦
            (colSplitMeasurableEquiv j obsMask).symm p)
          (colSplitMeasurableEquiv j obsMask).symm.measurable ∘ₖ
        ((fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ ×ₖ Kernel.id) ∘ₖ
          Kernel.deterministic
            (fun yMis : MissingCoord obsMask → ℝ ↦ (colSplitMeasurableEquiv j obsMask yMis).2)
            (measurable_snd.comp (colSplitMeasurableEquiv j obsMask).measurable)) := by
  unfold fcsColumnStepKernel; rfl

theorem fcsColumnStepKernel_apply {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (yMis : MissingCoord obsMask → ℝ) {s : Set (MissingCoord obsMask → ℝ)}
    (hs : MeasurableSet s) :
    fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ yMis s =
      fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ (colSplitMeasurableEquiv j obsMask yMis).2
        {yCol | (colSplitMeasurableEquiv j obsMask).symm
          (yCol, (colSplitMeasurableEquiv j obsMask yMis).2) ∈ s} := by
  have : IsSFiniteKernel (fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ) := by
    rw [fcsColumnRawKernel_def, fcsSingleVariableStepKernel_def]; infer_instance
  let yOther := (colSplitMeasurableEquiv j obsMask yMis).2
  let eSym := (colSplitMeasurableEquiv j obsMask).symm
  have hs_pre : MeasurableSet (eSym ⁻¹' s) := hs.preimage eSym.measurable
  rw [fcsColumnStepKernel_def, Kernel.comp_apply, Kernel.comp_apply,
    Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _),
    Kernel.prod_apply, Kernel.id_apply, Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  have hdet : (fun p : (ColMissingIndex obsMask j → ℝ) × (OtherMissingCoord obsMask j → ℝ) ↦
        Kernel.deterministic eSym eSym.measurable p s) = (eSym ⁻¹' s).indicator 1 := by
    funext p; rw [Kernel.deterministic_apply' eSym.measurable p hs]
    by_cases hp : eSym p ∈ s <;> simp [hp]
  rw [hdet, lintegral_indicator_one hs_pre, Measure.prod_apply hs_pre]
  change ∫⁻ yCol, Measure.dirac yOther (Prod.mk yCol ⁻¹' (eSym ⁻¹' s))
    ∂(fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ yOther) = _
  have hdir : ∀ yCol : ColMissingIndex obsMask j → ℝ,
      Measure.dirac yOther (Prod.mk yCol ⁻¹' (eSym ⁻¹' s)) =
        {z : ColMissingIndex obsMask j → ℝ | eSym (z, yOther) ∈ s}.indicator 1 yCol :=
    fun yCol ↦ by
      rw [Measure.dirac_apply' _ (measurable_prodMk_left hs_pre)]
      by_cases hy : eSym (yCol, yOther) ∈ s <;> simp [hy]
  simp_rw [hdir]; exact lintegral_indicator_one ((eSym.measurable.comp measurable_prodMk_right) hs)

theorem isMarkovKernel_fcsColumnStepKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsMarkovKernel (fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ) := by
  have := isMarkovKernel_fcsColumnRawKernel j obsMask yObs μ₀ hτ hm hΛ
  rw [fcsColumnStepKernel_def]; infer_instance

end TwoStageFCSKernel

section GibbsConditionalEquivalence

private def colRowSplitEquiv {n p : ℕ} (obsMask : Fin n → Fin p → Bool) (j : Fin p) :
    ColObservedIndex obsMask j ⊕ ColMissingIndex obsMask j ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i :=
    if h : obsMask i j = true then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
  left_inv x := by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
  right_inv i := by by_cases h : obsMask i j = true <;> simp [h]

private lemma measurable_multivariateGaussianPDF_param {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    Measurable fun θ_neg : MarginalParam q ↦
      multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ) x := by
  have hS : Measurable fun θ_neg : MarginalParam q ↦ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ) :=
    continuous_subtype_val.measurable.comp measurable_snd
  have hinv : Measurable fun θ_neg : MarginalParam q ↦ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (continuous_id.matrix_det.measurable.comp hS).inv.smul
      (continuous_id.matrix_adjugate.measurable.comp hS)
  have hdiff : Measurable fun θ_neg : MarginalParam q ↦ x - θ_neg.1 :=
    measurable_const.sub measurable_fst
  have hlin : Measurable fun θ_neg : MarginalParam q ↦
      (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)⁻¹.toEuclideanLin (x - θ_neg.1) := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun r ↦ ?_)
    change Measurable fun θ_neg : MarginalParam q ↦
      ∑ k : Fin q, (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)⁻¹ r k * (x - θ_neg.1).ofLp k
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hinv)).mul
        ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hdiff))
  have hquad : Measurable fun θ_neg : MarginalParam q ↦
      ⟪x - θ_neg.1, (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)⁻¹.toEuclideanLin (x - θ_neg.1)⟫ :=
    continuous_inner.measurable.comp (hdiff.prodMk hlin)
  have heq : (fun θ_neg : MarginalParam q ↦
        multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ) x) =
      fun θ_neg ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin q) : ℝ) / 2) *
        (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - θ_neg.1,
          (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)⁻¹.toEuclideanLin (x - θ_neg.1)⟫ / 2)) := by
    funext θ_neg; simp [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  rw [heq]
  exact ((measurable_const.mul ((continuous_id.matrix_det.measurable.comp hS).pow_const _)).mul
    (Real.measurable_exp.comp (hquad.neg.div_const 2))).ennreal_ofReal

private lemma measurable_regObs_mul_regMis {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    Measurable fun p : (ColMissingIndex obsMask j → ℝ) × RegressionParam q ↦
      regObsLikelihood j obsMask yObs yOther p.2 *
        regMisLikelihood j obsMask yObs yOther p.1 p.2 :=
  ((measurable_regObsLikelihood j obsMask yObs yOther).comp measurable_snd).mul
    ((measurable_uncurry_regMisLikelihood j obsMask yObs).comp
      (((measurable_const (a := yOther)).prodMk measurable_fst).prodMk measurable_snd))

theorem lintegral_completeDataLikelihood_niw_colSplit {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yCol : ColMissingIndex obsMask j → ℝ) (yOther : OtherMissingCoord obsMask j → ℝ) :
    ∫⁻ θ, completeDataLikelihood (completeDataMatrix obsMask yObs
        ((colSplitMeasurableEquiv j obsMask).symm (yCol, yOther))) θ
      ∂(normalInverseWishartMeasure μ₀ τ m Λ) =
      (∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j *
          regMisLikelihood j obsMask yObs yOther yCol θ_j
        ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ)) *
        marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther := by
  let yMis := (colSplitMeasurableEquiv j obsMask).symm (yCol, yOther)
  let Y := completeDataMatrix obsMask yObs yMis
  let μ_reg := conditionalRegressionPriorMeasure j μ₀ τ m Λ
  let μ_marg := marginalNIWPriorMeasure j μ₀ τ m Λ
  have hy_eq : colSplitMeasurableEquiv j obsMask yMis = (yCol, yOther) :=
    MeasurableEquiv.apply_symm_apply _ _
  have hy_fst : (colSplitMeasurableEquiv j obsMask yMis).1 = yCol := congr_arg Prod.fst hy_eq
  have hy_snd : (colSplitMeasurableEquiv j obsMask yMis).2 = yOther := congr_arg Prod.snd hy_eq
  have : IsProbabilityMeasure μ_reg :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have : IsProbabilityMeasure μ_marg := isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
  have hmap_eq : (∫⁻ θ, completeDataLikelihood Y θ ∂(normalInverseWishartMeasure μ₀ τ m Λ)) =
      ∫⁻ p : RegressionParam q × MarginalParam q,
        completeDataLikelihood Y (blockReparamInv j p) ∂(μ_reg.prod μ_marg) := by
    rw [← map_blockReparamInv_prior_eq_niw j μ₀ hτ hm hΛ]
    exact lintegral_map (measurable_completeDataLikelihood Y) (measurable_blockReparamInv j)
  let f : RegressionParam q → ℝ≥0∞ := fun θ_j ↦
    regObsLikelihood j obsMask yObs yOther θ_j * regMisLikelihood j obsMask yObs yOther yCol θ_j
  let g : MarginalParam q → ℝ≥0∞ := fun θ_neg ↦
    ∏ i : Fin n, multivariateGaussianPDF θ_neg.1 (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ)
      (assembleOtherNegCoords j obsMask yObs yOther i)
  have hf_meas : Measurable f := (measurable_regObsLikelihood j obsMask yObs yOther).mul
    (measurable_regMisLikelihood j obsMask yObs yOther yCol)
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_multivariateGaussianPDF_param (assembleOtherNegCoords j obsMask yObs yOther i)
  have hae_prod : ∀ᵐ p : RegressionParam q × MarginalParam q ∂(μ_reg.prod μ_marg),
      0 < p.1.2.2 ∧ (p.2.2 : Matrix (Fin q) (Fin q) ℝ).PosDef := by
    let A : Set (RegressionParam q) := {θ_j | 0 < θ_j.2.2}
    let B : Set (MarginalParam q) := {θ_neg | (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef}
    have hA_null : μ_reg Aᶜ = 0 :=
      ae_iff.mp (ae_pos_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ)
    have hB_null : μ_marg Bᶜ = 0 := ae_iff.mp (ae_posDef_marginalNIWPriorMeasure j μ₀ hτ hm hΛ)
    rw [ae_iff]
    refine measure_mono_null (t := (Aᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ))
      (fun ⟨θ_j, θ_neg⟩ hp ↦ ?_)
      (measure_union_null (by rw [Measure.prod_prod, hA_null, zero_mul])
        (by rw [Measure.prod_prod, hB_null, mul_zero]))
    by_cases h1 : 0 < θ_j.2.2
    · right; exact ⟨Set.mem_univ _, fun h2 ↦ hp ⟨h1, h2⟩⟩
    · left; exact ⟨h1, Set.mem_univ _⟩
  have hae_eq : (fun p : RegressionParam q × MarginalParam q ↦
        completeDataLikelihood Y (blockReparamInv j p)) =ᵐ[μ_reg.prod μ_marg]
      fun p ↦ f p.1 * g p.2 := by
    filter_upwards [hae_prod] with ⟨θ_j, θ_neg⟩ ⟨hσ, hS_neg⟩
    have hS : ((blockReparamInv j (θ_j, θ_neg)).2 :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef :=
      posDef_blockReparamInv j (θ_j, θ_neg) hσ hS_neg
    have hrt := blockReparam_blockReparamInv j (θ_j, θ_neg) hS_neg
    have htJ : thetaJ j (blockReparamInv j (θ_j, θ_neg)) = θ_j := by
      simpa [blockReparam_def] using congr_arg Prod.fst hrt
    have htNeg : thetaNegJ j (blockReparamInv j (θ_j, θ_neg)) = θ_neg := by
      simpa [blockReparam_def] using congr_arg Prod.snd hrt
    rw [completeDataLikelihood_block_factorization j Y hS, htJ, htNeg]
    have hprod_split :
        (∏ i : Fin n, ENNReal.ofReal (scalarGaussianPDFReal
          (θ_j.1 + ⟪θ_j.2.1, coordsNegJ j (Y i)⟫) θ_j.2.2 (coordJ j (Y i)))) = f θ_j := by
      rw [← Equiv.prod_comp (colRowSplitEquiv obsMask j), Fintype.prod_sum_type]
      dsimp only [f]
      rw [regObsLikelihood_of_pos j obsMask yObs yOther hσ,
        regMisLikelihood_of_pos j obsMask yObs yOther yCol hσ]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [colRowSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
        rw [coordsNegJ_completeDataMatrix_eq, hy_snd, coordJ_completeDataMatrix_of_obs]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [colRowSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
        rw [coordsNegJ_completeDataMatrix_eq, hy_snd, coordJ_completeDataMatrix_of_mis, hy_fst]
    have hprod_neg : (∏ i : Fin n, multivariateGaussianPDF θ_neg.1
          (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ) (coordsNegJ j (Y i))) = g θ_neg :=
      Finset.prod_congr rfl fun i _ ↦ by rw [coordsNegJ_completeDataMatrix_eq, hy_snd]
    rw [hprod_split, hprod_neg]
  rw [hmap_eq, lintegral_congr_ae hae_eq,
    MeasureTheory.lintegral_prod_mul hf_meas.aemeasurable hg_meas.aemeasurable,
    marginalDataLikConst_def]

private lemma fcsColumnRawKernel_density_formula {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ)
    {A : Set (ColMissingIndex obsMask j → ℝ)} (hA : MeasurableSet A) :
    fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ yOther A =
      (∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
          ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ))⁻¹ *
        ∫⁻ yCol in A, (∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j *
            regMisLikelihood j obsMask yObs yOther yCol θ_j
          ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ)) ∂volume := by
  let π := conditionalRegressionPriorMeasure j μ₀ τ m Λ
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have hker_meas : Measurable fun θ_j : RegressionParam q ↦
      fcsRegressionImputeKernel j obsMask yObs (yOther, θ_j) A :=
    (Kernel.measurable_coe (fcsRegressionImputeKernel j obsMask yObs) hA).comp
      measurable_prodMk_left
  have hobs_meas := measurable_regObsLikelihood j obsMask yObs yOther
  rw [fcsColumnRawKernel_apply j obsMask yObs μ₀ τ m Λ yOther hA,
    fcsRegressionParamPosteriorKernel_apply, bayesPosterior_def,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_smul_measure,
    smul_eq_mul, lintegral_withDensity_eq_lintegral_mul₀ hobs_meas.aemeasurable
      hker_meas.aemeasurable]
  congr 1; simp only [Pi.mul_apply]
  have hae : (fun θ_j : RegressionParam q ↦ regObsLikelihood j obsMask yObs yOther θ_j *
        fcsRegressionImputeKernel j obsMask yObs (yOther, θ_j) A) =ᵐ[π]
      fun θ_j ↦ ∫⁻ yCol, A.indicator (fun yCol ↦ regObsLikelihood j obsMask yObs yOther θ_j *
        regMisLikelihood j obsMask yObs yOther yCol θ_j) yCol ∂volume := by
    filter_upwards [ae_pos_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ] with θ_j hσ
    have hmis_meas : Measurable fun yCol : ColMissingIndex obsMask j → ℝ ↦
        A.indicator (fun yCol ↦ regMisLikelihood j obsMask yObs yOther yCol θ_j) yCol :=
      ((measurable_uncurry_regMisLikelihood j obsMask yObs).comp
        (((measurable_const (a := yOther)).prodMk measurable_id).prodMk
          measurable_const)).indicator hA
    rw [fcsRegressionImputeKernel_eq_withDensity j obsMask yObs yOther hσ,
      withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_const_mul _ hmis_meas]
    refine lintegral_congr fun yCol ↦ ?_; by_cases hy : yCol ∈ A <;> simp [hy]
  rw [lintegral_congr_ae hae]
  have hunc : Measurable (Function.uncurry fun (θ_j : RegressionParam q)
      (yCol : ColMissingIndex obsMask j → ℝ) ↦
        A.indicator (fun yCol ↦ regObsLikelihood j obsMask yObs yOther θ_j *
          regMisLikelihood j obsMask yObs yOther yCol θ_j) yCol) := by
    have heq : (Function.uncurry fun (θ_j : RegressionParam q)
          (yCol : ColMissingIndex obsMask j → ℝ) ↦
          A.indicator (fun yCol ↦ regObsLikelihood j obsMask yObs yOther θ_j *
            regMisLikelihood j obsMask yObs yOther yCol θ_j) yCol) =
        (Set.univ ×ˢ A).indicator (fun p : RegressionParam q × (ColMissingIndex obsMask j → ℝ) ↦
          regObsLikelihood j obsMask yObs yOther p.1 *
            regMisLikelihood j obsMask yObs yOther p.2 p.1) := by
      funext ⟨θ_j, yCol⟩; by_cases hy : yCol ∈ A <;> simp [hy]
    rw [heq]
    exact ((measurable_regObs_mul_regMis j obsMask yObs yOther).comp measurable_swap).indicator
      (MeasurableSet.univ.prod hA)
  rw [lintegral_lintegral_swap hunc.aemeasurable, ← lintegral_indicator hA]; dsimp only [π]
  refine lintegral_congr fun yCol ↦ ?_; by_cases hy : yCol ∈ A <;> simp [hy]

private lemma slice_const_factorization {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
        ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume) =
      ((incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
        marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther) *
        ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
          ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ) := by
  let π := conditionalRegressionPriorMeasure j μ₀ τ m Λ
  let Z_obs := ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j ∂π
  let g : (ColMissingIndex obsMask j → ℝ) → ℝ≥0∞ := fun yCol ↦
    ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j *
      regMisLikelihood j obsMask yObs yOther yCol θ_j ∂π
  have hobs_pos : 0 < Z_obs := regObsLikelihood_integral_pos j obsMask yObs μ₀ hτ hm hΛ yOther
  have hobs_lt_top : Z_obs < ⊤ := by
    obtain ⟨_, _, hle⟩ := regObsLikelihood_integral_uniform_le j obsMask yObs μ₀ hτ hm hΛ
    exact lt_of_le_of_lt (hle yOther) ENNReal.ofReal_lt_top
  have : IsMarkovKernel (fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsColumnRawKernel j obsMask yObs μ₀ hτ hm hΛ
  have huniv : 1 = Z_obs⁻¹ * ∫⁻ yCol, g yCol ∂volume := by
    have h1 := fcsColumnRawKernel_density_formula j obsMask yObs μ₀ hτ hm hΛ yOther
      MeasurableSet.univ
    rwa [measure_univ, setLIntegral_univ] at h1
  have hg_int : (∫⁻ yCol, g yCol ∂volume) = Z_obs := by
    have hmul := congr_arg (Z_obs * ·) huniv
    rw [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel hobs_pos.ne' hobs_lt_top.ne, one_mul] at hmul
    exact hmul.symm
  have hslice_pt : ∀ z : ColMissingIndex obsMask j → ℝ,
      jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) =
        ((incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
          marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther) * g z := fun z ↦ by
    rw [jmMissingDensity_apply,
      lintegral_completeDataLikelihood_niw_colSplit j obsMask yObs μ₀ hτ hm hΛ z yOther]; ring
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have hg_meas : Measurable g :=
    (measurable_regObs_mul_regMis j obsMask yObs yOther).lintegral_prod_right'
  simp_rw [hslice_pt]; rw [lintegral_const_mul _ hg_meas, hg_int]

theorem fcsColumnRawKernel_slice_const_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    0 < ∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
      ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume := by
  rw [slice_const_factorization j obsMask yObs μ₀ hτ hm hΛ yOther]
  refine ENNReal.mul_pos (ENNReal.mul_pos ?_ ?_).ne' ?_
  · exact ENNReal.inv_ne_zero.mpr (incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ).ne
  · exact (marginalDataLikConst_pos j obsMask yObs μ₀ hτ hm hΛ yOther).ne'
  · exact (regObsLikelihood_integral_pos j obsMask yObs μ₀ hτ hm hΛ yOther).ne'

theorem fcsColumnRawKernel_slice_const_lt_top {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
        ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume) < ⊤ := by
  rw [slice_const_factorization j obsMask yObs μ₀ hτ hm hΛ yOther]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) ?_
  · exact ENNReal.inv_lt_top.mpr (incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ)
  · exact marginalDataLikConst_lt_top j obsMask yObs μ₀ hτ hm hΛ yOther
  · obtain ⟨_, _, hle⟩ := regObsLikelihood_integral_uniform_le j obsMask yObs μ₀ hτ hm hΛ
    exact lt_of_le_of_lt (hle yOther) ENNReal.ofReal_lt_top

theorem fcsColumnRawKernel_eq_gibbsConditional {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yOther : OtherMissingCoord obsMask j → ℝ) :
    fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ yOther =
      volume.withDensity (fun yCol ↦
        (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
            ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume)⁻¹ *
          jmMissingDensity obsMask yObs μ₀ τ m Λ
            ((colSplitMeasurableEquiv j obsMask).symm (yCol, yOther))) := by
  let π := conditionalRegressionPriorMeasure j μ₀ τ m Λ
  let Z_obs := ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j ∂π
  let c := (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
    marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther
  let g : (ColMissingIndex obsMask j → ℝ) → ℝ≥0∞ := fun yCol ↦
    ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j *
      regMisLikelihood j obsMask yObs yOther yCol θ_j ∂π
  have hc_pos : 0 < c := ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr (incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ).ne)
    (marginalDataLikConst_pos j obsMask yObs μ₀ hτ hm hΛ yOther).ne'
  have hc_lt_top : c < ⊤ := ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ))
    (marginalDataLikConst_lt_top j obsMask yObs μ₀ hτ hm hΛ yOther)
  have hslice_eq : (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
      ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume) = c * Z_obs :=
    slice_const_factorization j obsMask yObs μ₀ hτ hm hΛ yOther
  have hpt : ∀ yCol : ColMissingIndex obsMask j → ℝ,
      (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume)⁻¹ *
        jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (yCol, yOther)) = Z_obs⁻¹ * g yCol :=
    fun yCol ↦ by
      have hjm : jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (yCol, yOther)) = c * g yCol := by
        rw [jmMissingDensity_apply,
          lintegral_completeDataLikelihood_niw_colSplit j obsMask yObs μ₀ hτ hm hΛ yCol yOther]
        dsimp only [c, g]; ring
      rw [hslice_eq, hjm, ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_lt_top.ne)]
      calc (c⁻¹ * Z_obs⁻¹) * (c * g yCol) = (c * c⁻¹) * (Z_obs⁻¹ * g yCol) := by ring
        _ = Z_obs⁻¹ * g yCol := by rw [ENNReal.mul_inv_cancel hc_pos.ne' hc_lt_top.ne, one_mul]
  ext A hA
  rw [fcsColumnRawKernel_density_formula j obsMask yObs μ₀ hτ hm hΛ yOther hA,
    withDensity_apply _ hA]
  simp_rw [hpt]; rw [← lintegral_indicator hA, ← lintegral_indicator hA]
  have hind : ∀ yCol,
      A.indicator (fun yCol ↦ Z_obs⁻¹ * g yCol) yCol = Z_obs⁻¹ * A.indicator g yCol :=
    fun yCol ↦ by by_cases hy : yCol ∈ A <;> simp [hy]
  simp_rw [hind]
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have hg_meas : Measurable g :=
    (measurable_regObs_mul_regMis j obsMask yObs yOther).lintegral_prod_right'
  exact (lintegral_const_mul _ (hg_meas.indicator hA)).symm

theorem gibbsConditionalSliceBound {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {K : Set (OtherMissingCoord obsMask j → ℝ)} (hK : IsCompact K) :
    ∃ D_max : ℝ, 0 < D_max ∧ ∀ yOther ∈ K,
      ∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
        ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume ≤
        ENNReal.ofReal D_max := by
  obtain ⟨C_obs, hC_pos, hC_le⟩ := regObsLikelihood_integral_uniform_le j obsMask yObs μ₀ hτ hm hΛ
  obtain ⟨M_K, hM_pos, hM_le⟩ := marginalDataLikConst_le_on_compact j obsMask yObs μ₀ hτ hm hΛ hK
  have hZ_pos := incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ
  have hZ_top := incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ
  have hZr_pos := ENNReal.toReal_pos hZ_pos.ne' hZ_top.ne
  let Z_inv_r := ((incompleteDataPartition obsMask yObs μ₀ τ m Λ).toReal)⁻¹
  have hZinv_pos : 0 < Z_inv_r := inv_pos.mpr hZr_pos
  have hZeq : incompleteDataPartition obsMask yObs μ₀ τ m Λ =
      ENNReal.ofReal (incompleteDataPartition obsMask yObs μ₀ τ m Λ).toReal :=
    (ENNReal.ofReal_toReal hZ_top.ne).symm
  have hZinv_eq : (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ = ENNReal.ofReal Z_inv_r := by
    rw [hZeq, ENNReal.ofReal_inv_of_pos hZr_pos]
  refine ⟨Z_inv_r * M_K * C_obs, by positivity, fun yOther hy ↦ ?_⟩
  rw [slice_const_factorization j obsMask yObs μ₀ hτ hm hΛ yOther, hZinv_eq]
  calc (ENNReal.ofReal Z_inv_r * marginalDataLikConst j obsMask yObs μ₀ τ m Λ yOther) *
        ∫⁻ θ_j, regObsLikelihood j obsMask yObs yOther θ_j
          ∂(conditionalRegressionPriorMeasure j μ₀ τ m Λ)
      ≤ (ENNReal.ofReal Z_inv_r * ENNReal.ofReal M_K) * ENNReal.ofReal C_obs :=
        mul_le_mul' (mul_le_mul_right (hM_le yOther hy) _) (hC_le yOther)
    _ = ENNReal.ofReal (Z_inv_r * M_K * C_obs) := by
        rw [← ENNReal.ofReal_mul hZinv_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hZinv_pos.le hM_pos.le)]

/-- **Exact invariance of the joint modeling posterior predictive distribution under every
variable-wise FCS update**: `fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ` leaves
`jmMissingPredictive obsMask yObs μ₀ τ m Λ` invariant. -/
theorem invariant_fcsColumnStepKernel {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ).Invariant
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  let e := colSplitMeasurableEquiv j obsMask
  have he := measurePreserving_colSplitMeasurableEquiv j obsMask
  let f := jmMissingDensity obsMask yObs μ₀ τ m Λ
  have hf_meas := measurable_jmMissingDensity obsMask yObs μ₀ τ m Λ
  let κ := fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ
  let κ_raw := fcsColumnRawKernel j obsMask yObs μ₀ τ m Λ
  change κ ∘ₘ jmMissingPredictive obsMask yObs μ₀ τ m Λ =
    jmMissingPredictive obsMask yObs μ₀ τ m Λ
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    jmMissingPredictive_eq_withDensity obsMask yObs μ₀ hτ hm hΛ,
    lintegral_withDensity_eq_lintegral_mul₀ hf_meas.aemeasurable
      (Kernel.measurable_coe κ hs).aemeasurable]
  simp only [Pi.mul_apply]
  have he_symm_eq : (∫⁻ yMis : MissingCoord obsMask → ℝ, f yMis * κ yMis s ∂volume) =
      ∫⁻ p : (ColMissingIndex obsMask j → ℝ) × (OtherMissingCoord obsMask j → ℝ),
        f (e.symm p) * κ (e.symm p) s ∂(volume.prod volume) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding _).symm
  have hp_meas : Measurable fun p : (ColMissingIndex obsMask j → ℝ) ×
      (OtherMissingCoord obsMask j → ℝ) ↦ f (e.symm p) * κ (e.symm p) s :=
    (hf_meas.comp e.symm.measurable).mul ((Kernel.measurable_coe κ hs).comp e.symm.measurable)
  have hker_eq : ∀ y₁ : ColMissingIndex obsMask j → ℝ, ∀ y₂ : OtherMissingCoord obsMask j → ℝ,
      κ (e.symm (y₁, y₂)) s = κ_raw y₂ {z | e.symm (z, y₂) ∈ s} := fun y₁ y₂ ↦ by
    dsimp only [κ, κ_raw]
    rw [fcsColumnStepKernel_apply j obsMask yObs μ₀ τ m Λ (e.symm (y₁, y₂)) hs]
    have h2 : (e (e.symm (y₁, y₂))).2 = y₂ := by rw [MeasurableEquiv.apply_symm_apply]
    rw [h2]
  rw [he_symm_eq, lintegral_prod_symm _ hp_meas.aemeasurable]
  have hinner_pull : ∀ y₂ : OtherMissingCoord obsMask j → ℝ,
      (∫⁻ y₁ : ColMissingIndex obsMask j → ℝ, f (e.symm (y₁, y₂)) * κ (e.symm (y₁, y₂)) s
        ∂volume) =
      (∫⁻ y₁ : ColMissingIndex obsMask j → ℝ, f (e.symm (y₁, y₂)) ∂volume) *
        κ_raw y₂ {z | e.symm (z, y₂) ∈ s} := fun y₂ ↦ by
    simp_rw [hker_eq _ y₂]
    exact lintegral_mul_const _ (hf_meas.comp (e.symm.measurable.comp measurable_prodMk_right))
  simp_rw [hinner_pull]
  have hcollapse : ∀ y₂ : OtherMissingCoord obsMask j → ℝ,
      (∫⁻ y₁ : ColMissingIndex obsMask j → ℝ, f (e.symm (y₁, y₂)) ∂volume) *
          κ_raw y₂ {z | e.symm (z, y₂) ∈ s} =
        ∫⁻ z : ColMissingIndex obsMask j → ℝ, s.indicator f (e.symm (z, y₂)) ∂volume := by
    intro y₂
    let Z := ∫⁻ z : ColMissingIndex obsMask j → ℝ, f (e.symm (z, y₂)) ∂volume
    have hZ_pos : 0 < Z := fcsColumnRawKernel_slice_const_pos j obsMask yObs μ₀ hτ hm hΛ y₂
    have hZ_top : Z < ⊤ := fcsColumnRawKernel_slice_const_lt_top j obsMask yObs μ₀ hτ hm hΛ y₂
    have hA_meas : MeasurableSet {z : ColMissingIndex obsMask j → ℝ | e.symm (z, y₂) ∈ s} :=
      (e.symm.measurable.comp measurable_prodMk_right) hs
    have hraw : κ_raw y₂ {z | e.symm (z, y₂) ∈ s} =
        Z⁻¹ * ∫⁻ z in {z | e.symm (z, y₂) ∈ s}, f (e.symm (z, y₂)) ∂volume := by
      dsimp only [κ_raw]
      have hZ_def : Z = ∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (z, y₂)) ∂volume := rfl
      have hf_def : ∀ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (z, y₂)) = f (e.symm (z, y₂)) := fun _ ↦ rfl
      rw [fcsColumnRawKernel_eq_gibbsConditional j obsMask yObs μ₀ hτ hm hΛ y₂,
        withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas, ← lintegral_indicator hA_meas]
      simp_rw [← hZ_def, hf_def]
      have hmeas_f : Measurable fun z : ColMissingIndex obsMask j → ℝ ↦ f (e.symm (z, y₂)) :=
        hf_meas.comp (e.symm.measurable.comp measurable_prodMk_right)
      have hind : ∀ z, {z | e.symm (z, y₂) ∈ s}.indicator (fun z ↦ Z⁻¹ * f (e.symm (z, y₂))) z =
          Z⁻¹ * {z | e.symm (z, y₂) ∈ s}.indicator (fun z ↦ f (e.symm (z, y₂))) z :=
        fun z ↦ by by_cases hz : e.symm (z, y₂) ∈ s <;> simp [hz]
      simp_rw [hind]; exact lintegral_const_mul _ (hmeas_f.indicator hA_meas)
    change Z * κ_raw y₂ {z | e.symm (z, y₂) ∈ s} = _
    rw [hraw, ← mul_assoc, ENNReal.mul_inv_cancel hZ_pos.ne' hZ_top.ne, one_mul,
      ← lintegral_indicator hA_meas]
    refine lintegral_congr fun z ↦ ?_; by_cases hz : e.symm (z, y₂) ∈ s <;> simp [hz]
  simp_rw [hcollapse]
  have hind_meas : Measurable fun p : (ColMissingIndex obsMask j → ℝ) ×
      (OtherMissingCoord obsMask j → ℝ) ↦ s.indicator f (e.symm p) :=
    (hf_meas.indicator hs).comp e.symm.measurable
  rw [← lintegral_prod_symm _ hind_meas.aemeasurable,
    he.symm.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_indicator hs,
    ← withDensity_apply _ hs]

end GibbsConditionalEquivalence

end Papers.arxiv_2208_12930
