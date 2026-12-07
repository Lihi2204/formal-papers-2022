module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v2),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05411.Defs

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Connection Between $\{\text{PF}\}^2$ES and MOPI, Gaussian Box Probabilities, and 2D Partition

Formalizes the link between $\{\text{PF}\}^2$ES and Multi-Objective Probability of Improvement
(MOPI) (Section 3.1 Remark 1, Section 4.1 L479, Appendix A Eq. 15), closed-form independent
Gaussian box/tail probabilities (Section 4 Eq. 8–9), the 2D hypervolume partition for MOO and CMOO
(Section 4 Eq. 7, Fig. 1b–c), the 1D batch specialization (Appendix C.1 Fig. 7), and the
Appendix E.2 Eq. (22) out-of-sample tail sign discrepancy.

## Main declarations

- `pf2esExact_eq_genericMooAcq`, `mopi_eq_genericMooAcq`, `pf2esExact_dirac_mopi`
- `isMaxOn_pf2es_iff_isMaxOn_prob`, `remark1_moo_same_maximizers`,
  `feasibleNonDom_prob_eq_mopi_mul_pof`, `remark1_cmoo_same_maximizers`,
  `batch_mopi_same_maximizers`
- `gaussianReal_Iic_pos`, `indepGaussian_Iic_pos`, `mopi_indepGaussian_lt_one`,
  `remark1_moo_indepGaussian`, `remark1_cmoo_indepGaussian`
- `gaussianReal_Iic_real_eq_standardNormalCDF`, `gaussianReal_Ioc_real_eq_cdf_sub`,
  `gaussianReal_Icc_real_eq_cdf_sub`, `gaussianReal_Ici_real_eq_standardNormalCDF`,
  `gaussianReal_Ici_real_eq_standardNormalCDF_sub`, `pof_indepGaussian_eq_prod_cdf`,
  `pof_indepGaussian_eq_prod_one_sub_cdf`, `indepGaussian_axisBoxSet_real`,
  `indepGaussian_axisBoxClosedSet_real`, `measure_real_iUnion_disjoint_boxes`
- `hypervolumePartition2D`, `pairwise_disjoint_hypervolumePartition2D`,
  `iUnion_hypervolumePartition2D_eq`, `indepGaussian_hypervolumePartition2D_real`,
  `indepGaussian_cmoo_hypervolumePartition2D_real`,
  `indepGaussian_cmoo_hypervolumePartition2D_real_eq_cdf`
- `batchDomRegion_unconstrainedNonDomRegion_singleton_fin_one`,
  `errata_outOfSample_tail_sign_flip`

## Source correspondence & errata

From `sample_paper.tex` (`arXiv:2204.05411v2`):
- Section 3.1 Remark 1, Section 4 Eq. (7)–(9) & Fig. 1b–c, Section 4.1 (L479), Appendix A
  Eq. (15), Appendix C.1 Fig. 7 (`Demonstration_of_Batch.png`), Appendix E.2 Eq. (22) (L1086).
- **Erratum (Appendix E.2 Eq. 22, L1086)**: writes
  $1 - \Phi((m - \eta)/\sigma) \geq C_{\mathrm{Fea}}$, which evaluates to
  $\mathbb{P}(g \leq \eta)$ rather than $\mathbb{P}(g \geq \eta) =
  1 - \Phi((\eta - m)/\sigma) = \Phi((m - \eta)/\sigma)$ (`errata_outOfSample_tail_sign_flip`).
-/

public section

namespace Papers.arxiv_2204_05411

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

/-! ### Appendix A Eq. (15): Generic MOO Acquisition Function Representation -/

/-- Exact $\{\text{PF}\}^2$ES is an instance of `genericMooAcq` with outer expectation over
Pareto frontiers, inner integral of the non-dominated region indicator, and `pf2esIntegrand`
(Appendix A, Eq. 15). -/
theorem pf2esExact_eq_genericMooAcq {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    (μ : Measure ΩF) (ν : Measure H) (A : ΩF → Set H) (hA : ∀ F, MeasurableSet (A F)) :
    pf2esExact μ ν A =
      genericMooAcq μ ν pf2esIntegrand
        (fun h F ↦ (A F).indicator (fun _ ↦ (1 : ℝ)) h) := by
  rw [pf2esExact_def, genericMooAcq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun F ↦ ?_)
  dsimp only
  rw [show (fun _ : H ↦ (1 : ℝ)) = (1 : H → ℝ) from rfl,
    MeasureTheory.integral_indicator_one (hA F)]

/-- MOPI for a single reference frontier is an instance of `genericMooAcq` with a Dirac measure
on frontiers and outer link `id` (Appendix A, Eq. 15 & L659). -/
theorem mopi_eq_genericMooAcq {M : ℕ} {ΩF : Type*}
    [MeasurableSpace ΩF] [MeasurableSingletonClass ΩF]
    (μf : Measure (Fin M → ℝ)) (frontier : ΩF → Set (Fin M → ℝ)) (F₀ : ΩF)
    (hF : MeasurableSet (unconstrainedNonDomRegion (frontier F₀))) :
    mopi μf (frontier F₀) =
      genericMooAcq (Measure.dirac F₀) μf id
        (fun h F' ↦
          (unconstrainedNonDomRegion (frontier F')).indicator (fun _ ↦ (1 : ℝ)) h) := by
  rw [genericMooAcq_def, MeasureTheory.integral_dirac, id_eq]
  rw [show (fun _ : Fin M → ℝ ↦ (1 : ℝ)) = (1 : (Fin M → ℝ) → ℝ) from rfl,
    MeasureTheory.integral_indicator_one hF, mopi_def]

/-- Exact $\{\text{PF}\}^2$ES under a Dirac frontier distribution reduces to
`pf2esIntegrand (mopi μf (frontier F₀))`. -/
theorem pf2esExact_dirac_mopi {M : ℕ} {ΩF : Type*}
    [MeasurableSpace ΩF] [MeasurableSingletonClass ΩF]
    (μf : Measure (Fin M → ℝ)) (frontier : ΩF → Set (Fin M → ℝ)) (F₀ : ΩF) :
    pf2esExact (Measure.dirac F₀) μf (fun F' ↦ unconstrainedNonDomRegion (frontier F')) =
      pf2esIntegrand (mopi μf (frontier F₀)) := by
  rw [pf2esExact_def, MeasureTheory.integral_dirac, mopi_def]

/-! ### Section 3.1 Remark 1 & Section 4.1: Maximizer Equivalence with MOPI -/

/-- Applying the strictly increasing transformation `pf2esIntegrand` on `[0, 1)` preserves the set
of global maximizers over `X`. -/
theorem isMaxOn_pf2es_iff_isMaxOn_prob {D : Type*} {X : Set D} {Z : D → ℝ} {xStar : D}
    (hxStar : xStar ∈ X) (hZ : ∀ x ∈ X, 0 ≤ Z x ∧ Z x < 1) :
    IsMaxOn (fun x ↦ pf2esIntegrand (Z x)) X xStar ↔ IsMaxOn Z X xStar := by
  have hxStarIco : Z xStar ∈ Set.Ico 0 1 := hZ xStar hxStar
  constructor <;> intro hMax x hx
  · have hxIco : Z x ∈ Set.Ico 0 1 := hZ x hx
    exact (strictMonoOn_pf2esIntegrand.le_iff_le hxIco hxStarIco).mp (hMax hx)
  · have hxIco : Z x ∈ Set.Ico 0 1 := hZ x hx
    exact (strictMonoOn_pf2esIntegrand.le_iff_le hxIco hxStarIco).mpr (hMax hx)

/-- **Remark 1.1 (Unconstrained MOO)**: With a single reference frontier (`|F̃| = 1`),
$\{\text{PF}\}^2$ES and MOPI share the exact same maximizers on `X` whenever the MOPI values stay
strictly below `1`. -/
theorem remark1_moo_same_maximizers {D : Type*} {M : ℕ} {X : Set D}
    (μf : D → Measure (Fin M → ℝ)) (F : Set (Fin M → ℝ)) {xStar : D}
    (hxStar : xStar ∈ X) (hlt : ∀ x ∈ X, mopi (μf x) F < 1) :
    IsMaxOn (fun x ↦ pf2esEmpirical (fun _ : Fin 1 ↦ mopi (μf x) F)) X xStar ↔
      IsMaxOn (fun x ↦ mopi (μf x) F) X xStar := by
  simp only [pf2esEmpirical_one]
  exact isMaxOn_pf2es_iff_isMaxOn_prob hxStar
    (fun x hx ↦ ⟨mopi_nonneg (μf x) F, hlt x hx⟩)

/-- Under statistical independence of objectives `μf` and constraints `μg`, the probability of
the feasible non-dominated region factors as `mopi μf F * pof μg` (Section 3.1 & Appendix A). -/
theorem feasibleNonDom_prob_eq_mopi_mul_pof {M C : ℕ}
    (μf : Measure (Fin M → ℝ)) (μg : Measure (Fin C → ℝ))
    [SFinite μg] (F : Set (Fin M → ℝ)) :
    (μf.prod μg).real (feasibleNonDomRegion (C := C) F) = mopi μf F * pof μg := by
  rw [feasibleNonDomRegion_def, MeasureTheory.measureReal_prod_prod, mopi_def, pof_def]

/-- **Remark 1.2 (Constrained MOO)**: Under independent objective and constraint posteriors and a
single reference frontier (`|F̃| = 1`), $\{\text{PF}\}^2$ES and `MOPI * PoF` share the exact same
maximizers on `X` whenever `mopi * pof < 1`. -/
theorem remark1_cmoo_same_maximizers {D : Type*} {M C : ℕ} {X : Set D}
    (μf : D → Measure (Fin M → ℝ)) (μg : D → Measure (Fin C → ℝ))
    [∀ x, SFinite (μg x)]
    (F : Set (Fin M → ℝ)) {xStar : D}
    (hxStar : xStar ∈ X) (hlt : ∀ x ∈ X, mopi (μf x) F * pof (μg x) < 1) :
    IsMaxOn
        (fun x ↦ pf2esEmpirical (fun _ : Fin 1 ↦
          ((μf x).prod (μg x)).real (feasibleNonDomRegion (C := C) F)))
        X xStar ↔
      IsMaxOn (fun x ↦ mopi (μf x) F * pof (μg x)) X xStar := by
  simp only [pf2esEmpirical_one, feasibleNonDom_prob_eq_mopi_mul_pof]
  exact isMaxOn_pf2es_iff_isMaxOn_prob hxStar
    (fun x hx ↦ ⟨mul_nonneg (mopi_nonneg (μf x) F) (pof_nonneg (μg x)), hlt x hx⟩)

/-- **Batch Remark 1 (Section 4.1, L479)**: For `|F̃| = 1`, `q-{PF}²ES` has the exact same
maximizers as batch `q`-MOPI whenever the batch improvement probability is strictly below `1`. -/
theorem batch_mopi_same_maximizers {D H : Type*} [MeasurableSpace H] {q : ℕ} {X : Set D}
    (νq : D → Measure (Fin q → H)) (A : Set H) {xStar : D}
    (hxStar : xStar ∈ X) (hlt : ∀ x ∈ X, (νq x).real (batchNonDomRegion q A) < 1) :
    IsMaxOn
        (fun x ↦ pf2esEmpirical (fun _ : Fin 1 ↦ (νq x).real (batchNonDomRegion q A)))
        X xStar ↔
      IsMaxOn (fun x ↦ (νq x).real (batchNonDomRegion q A)) X xStar := by
  simp only [pf2esEmpirical_one]
  exact isMaxOn_pf2es_iff_isMaxOn_prob hxStar
    (fun x hx ↦ ⟨measureReal_nonneg, hlt x hx⟩)

/-! ### Nondegenerate Gaussian Strict `< 1` Guard for MOPI -/

/-- A nondegenerate 1D Gaussian assigns strictly positive measure to every downward ray
`(-∞, a]`. -/
theorem gaussianReal_Iic_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal m v (Set.Iic a) := by
  rw [gaussianReal_apply m hv (Set.Iic a),
    MeasureTheory.setLIntegral_pos_iff (measurable_gaussianPDF m v),
    support_gaussianPDF hv, Set.univ_inter]
  simp [Real.volume_Iic]

/-- A nondegenerate independent Gaussian product measure on `ℝ^M` assigns strictly positive
measure to every downward orthant `Set.Iic f`. -/
theorem indepGaussian_Iic_pos {M : ℕ} (m : Fin M → ℝ) {v : Fin M → ℝ≥0}
    (hv : ∀ k, v k ≠ 0) (f : Fin M → ℝ) :
    0 < indepGaussianMeasure m v (Set.Iic f) := by
  have hIic : Set.Iic f = Set.univ.pi (fun k ↦ Set.Iic (f k)) := by
    ext y
    simp [Pi.le_def]
  rw [indepGaussianMeasure_def, hIic, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun k _ ↦ (gaussianReal_Iic_pos (m k) (hv k) (f k)).ne'

/-- On any nondegenerate independent Gaussian surrogate and any nonempty reference frontier `F`,
`mopi` is automatically strictly less than `1`. -/
theorem mopi_indepGaussian_lt_one {M : ℕ} (m : Fin M → ℝ) {v : Fin M → ℝ≥0}
    (hv : ∀ k, v k ≠ 0) {F : Set (Fin M → ℝ)} (hF : F.Nonempty) :
    mopi (indepGaussianMeasure m v) F < 1 := by
  rcases hF with ⟨f, hf⟩
  have hsub : unconstrainedNonDomRegion F ⊆ (Set.Iic f)ᶜ := by
    intro y hy hle
    exact (mem_unconstrainedNonDomRegion_iff.mp hy) f hf hle
  have hmono :
      mopi (indepGaussianMeasure m v) F ≤
        (indepGaussianMeasure m v).real (Set.Iic f)ᶜ := by
    rw [mopi_def]
    exact MeasureTheory.measureReal_mono hsub
  have hcompl :
      (indepGaussianMeasure m v).real (Set.Iic f)ᶜ =
        1 - (indepGaussianMeasure m v).real (Set.Iic f) := by
    rw [MeasureTheory.measureReal_compl measurableSet_Iic, probReal_univ]
  have hpos : 0 < (indepGaussianMeasure m v).real (Set.Iic f) := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt (indepGaussian_Iic_pos m hv f)) (measure_ne_top _ _)
  linarith

/-- Remark 1.1 holds unconditionally on nondegenerate independent Gaussian surrogates for any
nonempty reference frontier `F`. -/
theorem remark1_moo_indepGaussian {D : Type*} {M : ℕ} {X : Set D}
    (m : D → Fin M → ℝ) (v : D → Fin M → ℝ≥0) (hv : ∀ x ∈ X, ∀ k, v x k ≠ 0)
    {F : Set (Fin M → ℝ)} (hF : F.Nonempty) {xStar : D} (hxStar : xStar ∈ X) :
    IsMaxOn
        (fun x ↦ pf2esEmpirical (fun _ : Fin 1 ↦ mopi (indepGaussianMeasure (m x) (v x)) F))
        X xStar ↔
      IsMaxOn (fun x ↦ mopi (indepGaussianMeasure (m x) (v x)) F) X xStar :=
  remark1_moo_same_maximizers (fun x ↦ indepGaussianMeasure (m x) (v x)) F hxStar
    (fun x hx ↦ mopi_indepGaussian_lt_one (m x) (hv x hx) hF)

/-- Remark 1.2 holds unconditionally when objectives have nondegenerate independent Gaussian
surrogates and constraints have probability-measure posteriors. -/
theorem remark1_cmoo_indepGaussian {D : Type*} {M C : ℕ} {X : Set D}
    (mf : D → Fin M → ℝ) (vf : D → Fin M → ℝ≥0) (hvf : ∀ x ∈ X, ∀ k, vf x k ≠ 0)
    (μg : D → Measure (Fin C → ℝ)) [∀ x, IsProbabilityMeasure (μg x)]
    {F : Set (Fin M → ℝ)} (hF : F.Nonempty) {xStar : D} (hxStar : xStar ∈ X) :
    IsMaxOn
        (fun x ↦ pf2esEmpirical (fun _ : Fin 1 ↦
          ((indepGaussianMeasure (mf x) (vf x)).prod (μg x)).real
            (feasibleNonDomRegion (C := C) F)))
        X xStar ↔
      IsMaxOn (fun x ↦ mopi (indepGaussianMeasure (mf x) (vf x)) F * pof (μg x)) X xStar := by
  refine remark1_cmoo_same_maximizers (fun x ↦ indepGaussianMeasure (mf x) (vf x)) μg F
    hxStar (fun x hx ↦ ?_)
  have hmopi : mopi (indepGaussianMeasure (mf x) (vf x)) F < 1 :=
    mopi_indepGaussian_lt_one (mf x) (hvf x hx) hF
  have hpof : pof (μg x) ≤ 1 := by
    rw [pof_def]
    exact MeasureTheory.measureReal_le_one
  have hmopi_nn : 0 ≤ mopi (indepGaussianMeasure (mf x) (vf x)) F := mopi_nonneg _ _
  calc
    mopi (indepGaussianMeasure (mf x) (vf x)) F * pof (μg x)
      ≤ mopi (indepGaussianMeasure (mf x) (vf x)) F * 1 :=
        mul_le_mul_of_nonneg_left hpof hmopi_nn
    _ < 1 := by simpa using hmopi

/-! ### Section 4 Eq. (8)–(9): Closed-Form Gaussian Box and Tail Probabilities -/

private lemma gaussianReal_std_map_affine (m : ℝ) (σ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ m + σ * z) =
      gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  have hcomp :
      (fun z : ℝ ↦ m + σ * z) = (fun y : ℝ ↦ m + y) ∘ (fun z : ℝ ↦ σ * z) := rfl
  have hm1 : Measurable (fun y : ℝ ↦ m + y) := measurable_const_add m
  have hm2 : Measurable (fun z : ℝ ↦ σ * z) := measurable_const_mul σ
  rw [hcomp, ← Measure.map_map hm1 hm2, gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]

/-- Standardized CDF identity for `gaussianReal m (NNReal.mk (σ^2) _)` when `0 < σ`. -/
theorem gaussianReal_Iic_real_eq_standardNormalCDF (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic x) =
      standardNormalCDF ((x - m) / σ) := by
  have hpre : (fun z : ℝ ↦ m + σ * z) ⁻¹' Set.Iic x = Set.Iic ((x - m) / σ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  have hm : AEMeasurable (fun z : ℝ ↦ m + σ * z) (gaussianReal 0 1) :=
    ((measurable_const_add m).comp (measurable_const_mul σ)).aemeasurable
  rw [← gaussianReal_std_map_affine m σ, MeasureTheory.measureReal_def,
    Measure.map_apply_of_aemeasurable hm measurableSet_Iic, hpre,
    ← MeasureTheory.measureReal_def, standardNormalCDF_def, ProbabilityTheory.cdf_eq_real]

/-- Closed-form 1D Gaussian probability of a half-open interval `(l, u]` for `0 < σ` and
`l ≤ u`. -/
theorem gaussianReal_Ioc_real_eq_cdf_sub (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {l u : ℝ} (hle : l ≤ u) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioc l u) =
      standardNormalCDF ((u - m) / σ) - standardNormalCDF ((l - m) / σ) := by
  have hunion : Set.Iic l ∪ Set.Ioc l u = Set.Iic u := Set.Iic_union_Ioc_eq_Iic hle
  have hdisj : Disjoint (Set.Iic l) (Set.Ioc l u) := Set.Iic_disjoint_Ioc le_rfl
  have hadd :
      (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic u) =
        (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic l) +
          (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioc l u) := by
    rw [← hunion, MeasureTheory.measureReal_union hdisj measurableSet_Ioc
      (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [gaussianReal_Iic_real_eq_standardNormalCDF m hσ u,
    gaussianReal_Iic_real_eq_standardNormalCDF m hσ l] at hadd
  linarith

private lemma var_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
  intro h
  have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
  exact hσ.ne' (sq_eq_zero_iff.mp h0)

/-- Closed-form 1D Gaussian probability of a closed interval `[l, u]` for `0 < σ` and
`l ≤ u`. -/
theorem gaussianReal_Icc_real_eq_cdf_sub (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {l u : ℝ} (hle : l ≤ u) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Icc l u) =
      standardNormalCDF ((u - m) / σ) - standardNormalCDF ((l - m) / σ) := by
  have hnull : NullSingletonClass (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    nullSingletonClass_gaussianReal (var_sq_ne_zero hσ)
  have hunion : {l} ∪ Set.Ioc l u = Set.Icc l u := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨by rintro (rfl | ⟨hlt, hxu⟩); exacts [⟨le_rfl, hle⟩, ⟨hlt.le, hxu⟩],
      fun ⟨hlx, hxu⟩ ↦ (eq_or_lt_of_le hlx).imp Eq.symm (fun hlt ↦ ⟨hlt, hxu⟩)⟩
  have hdisj : Disjoint ({l} : Set ℝ) (Set.Ioc l u) := by
    rw [Set.disjoint_singleton_left]; simp
  have heq :
      (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Icc l u) =
        (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioc l u) := by
    rw [← hunion, MeasureTheory.measureReal_union hdisj measurableSet_Ioc
      (measure_ne_top _ _) (measure_ne_top _ _), MeasureTheory.measureReal_def,
      measure_singleton l, ENNReal.toReal_zero, zero_add]
  rw [heq, gaussianReal_Ioc_real_eq_cdf_sub m hσ hle]

/-- Upper-tail probability `ℙ(X ≥ η) = Φ((m - η) / σ)` for `X ~ 𝒩(m, σ²)` with `0 < σ`
(via `NullSingletonClass` and `TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf`). -/
theorem gaussianReal_Ici_real_eq_standardNormalCDF_sub (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ici η) =
      standardNormalCDF ((m - η) / σ) := by
  have hv := var_sq_ne_zero hσ
  have hnull : NullSingletonClass (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    nullSingletonClass_gaussianReal hv
  have hunion : {η} ∪ Set.Ioi η = Set.Ici η := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_Ici]
    exact ⟨by rintro (rfl | hlt); exacts [le_rfl, hlt.le],
      fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id⟩
  have hdisj : Disjoint ({η} : Set ℝ) (Set.Ioi η) := by
    rw [Set.disjoint_singleton_left]; simp
  have heq :
      (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ici η) =
        (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi η) := by
    rw [← hunion, MeasureTheory.measureReal_union hdisj measurableSet_Ioi
      (measure_ne_top _ _) (measure_ne_top _ _), MeasureTheory.measureReal_def,
      measure_singleton η, ENNReal.toReal_zero, zero_add]
  rw [heq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv η]
  have hsqrt : √((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) = σ := by
    change √(σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  rw [hsqrt, standardNormalCDF_def]

/-- Upper-tail probability `ℙ(X ≥ η) = 1 - Φ((η - m) / σ)` for `X ~ 𝒩(m, σ²)` with `0 < σ`. -/
theorem gaussianReal_Ici_real_eq_standardNormalCDF (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ici η) =
      1 - standardNormalCDF ((η - m) / σ) := by
  rw [gaussianReal_Ici_real_eq_standardNormalCDF_sub m hσ η, standardNormalCDF_def,
    standardNormalCDF_def]
  have hneg : (m - η) / σ = -((η - m) / σ) := by ring
  rw [hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Closed-form Probability of Feasibility (`pof`) on an independent nondegenerate Gaussian
constraint posterior, in terms of `Φ(m_c / σ_c)`. -/
theorem pof_indepGaussian_eq_prod_cdf {C : ℕ} (mg σg : Fin C → ℝ) (hσg : ∀ c, 0 < σg c) :
    pof (indepGaussianMeasure mg (fun c ↦ NNReal.mk ((σg c) ^ 2) (sq_nonneg (σg c)))) =
      ∏ c : Fin C, standardNormalCDF (mg c / σg c) := by
  have hset :
      {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c} =
        Set.univ.pi (fun _ : Fin C ↦ Set.Ici (0 : ℝ)) := by
    ext g; simp [Pi.le_def]
  rw [pof_def, hset, indepGaussianMeasure_def, MeasureTheory.measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun c _ ↦ ?_)
  rw [← MeasureTheory.measureReal_def,
    gaussianReal_Ici_real_eq_standardNormalCDF_sub (mg c) (hσg c) 0, sub_zero]

/-- Closed-form Probability of Feasibility (`pof`) on an independent nondegenerate Gaussian
constraint posterior, in the Eq. (9) form `∏_c (1 - Φ(-m_c / σ_c))`. -/
theorem pof_indepGaussian_eq_prod_one_sub_cdf {C : ℕ} (mg σg : Fin C → ℝ)
    (hσg : ∀ c, 0 < σg c) :
    pof (indepGaussianMeasure mg (fun c ↦ NNReal.mk ((σg c) ^ 2) (sq_nonneg (σg c)))) =
      ∏ c : Fin C, (1 - standardNormalCDF (-mg c / σg c)) := by
  rw [pof_indepGaussian_eq_prod_cdf mg σg hσg]
  refine Finset.prod_congr rfl (fun c _ ↦ ?_)
  rw [standardNormalCDF_def, standardNormalCDF_def, neg_div,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]

/-- **Eq. (9)**: Closed-form independent Gaussian probability of a half-open axis-aligned box
`axisBoxSet b`. -/
theorem indepGaussian_axisBoxSet_real {K : ℕ} (m σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k)
    (b : AxisBox K) (hb : ∀ k, b.lower k ≤ b.upper k) :
    (indepGaussianMeasure m (fun k ↦ NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)))).real
        (axisBoxSet b) =
      ∏ k : Fin K,
        (standardNormalCDF ((b.upper k - m k) / σ k) -
          standardNormalCDF ((b.lower k - m k) / σ k)) := by
  rw [indepGaussianMeasure_def, axisBoxSet_def, MeasureTheory.measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  rw [← MeasureTheory.measureReal_def]
  exact gaussianReal_Ioc_real_eq_cdf_sub (m k) (hσ k) (hb k)

/-- **Eq. (9)** (closed-box version): Closed-form independent Gaussian probability of a closed
axis-aligned box `axisBoxClosedSet b`. -/
theorem indepGaussian_axisBoxClosedSet_real {K : ℕ} (m σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k)
    (b : AxisBox K) (hb : ∀ k, b.lower k ≤ b.upper k) :
    (indepGaussianMeasure m (fun k ↦ NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)))).real
        (axisBoxClosedSet b) =
      ∏ k : Fin K,
        (standardNormalCDF ((b.upper k - m k) / σ k) -
          standardNormalCDF ((b.lower k - m k) / σ k)) := by
  rw [indepGaussianMeasure_def, axisBoxClosedSet_def, MeasureTheory.measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  rw [← MeasureTheory.measureReal_def]
  exact gaussianReal_Icc_real_eq_cdf_sub (m k) (hσ k) (hb k)

/-- **Eq. (8)**: Finite additivity of `.real` over pairwise disjoint axis-aligned boxes. -/
theorem measure_real_iUnion_disjoint_boxes {Np K : ℕ} (ν : Measure (Fin K → ℝ))
    [IsFiniteMeasure ν] (boxes : Fin Np → AxisBox K)
    (hd : Pairwise (Function.onFun Disjoint (fun i ↦ axisBoxSet (boxes i)))) :
    ν.real (⋃ i, axisBoxSet (boxes i)) = ∑ i : Fin Np, ν.real (axisBoxSet (boxes i)) :=
  MeasureTheory.measureReal_iUnion_fintype hd (fun i ↦ measurableSet_axisBoxSet (boxes i))

/-! ### Section 4 Eq. (7) & Fig. 1b–c: Explicit 2D Hypervolume Box Partition -/

/-- Explicit 2D hypervolume partition into `n + 1` half-open rectangles for `n` ordered Pareto
points `p : Fin n → (Fin 2 → ℝ)` inside bounding box `(a 0, b 0] × (a 1, b 1]` (Fig. 1b, Eq. 7):
- `i = 0` (`n > 0`): `(a 0, p 0 0] × (p 0 1, b 1]`
- `0 < i < n`: `(p (i-1) 0, p i 0] × (p i 1, b 1]`
- `i = n` (`n > 0`): `(p (n-1) 0, b 0] × (a 1, b 1]`
- `n = 0, i = 0`: `(a 0, b 0] × (a 1, b 1]`. -/
def hypervolumePartition2D {n : ℕ} (a b : Fin 2 → ℝ) (p : Fin n → (Fin 2 → ℝ))
    (i : Fin (n + 1)) : AxisBox 2 where
  lower := ![if h0 : i.1 = 0 then a 0 else p ⟨i.1 - 1, by omega⟩ 0,
    if hn : i.1 = n then a 1 else p ⟨i.1, by omega⟩ 1]
  upper := ![if hn : i.1 = n then b 0 else p ⟨i.1, by omega⟩ 0, b 1]

theorem hypervolumePartition2D_def {n : ℕ} (a b : Fin 2 → ℝ) (p : Fin n → (Fin 2 → ℝ))
    (i : Fin (n + 1)) :
    hypervolumePartition2D a b p i =
      ⟨![if h0 : i.1 = 0 then a 0 else p ⟨i.1 - 1, by omega⟩ 0,
          if hn : i.1 = n then a 1 else p ⟨i.1, by omega⟩ 1],
       ![if hn : i.1 = n then b 0 else p ⟨i.1, by omega⟩ 0, b 1]⟩ := by rfl

@[simp]
theorem hypervolumePartition2D_lower_zero {n : ℕ} (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ)) (i : Fin (n + 1)) :
    (hypervolumePartition2D a b p i).lower 0 =
      if h0 : i.1 = 0 then a 0 else p ⟨i.1 - 1, by omega⟩ 0 := by
  rw [hypervolumePartition2D_def]; simp

@[simp]
theorem hypervolumePartition2D_lower_one {n : ℕ} (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ)) (i : Fin (n + 1)) :
    (hypervolumePartition2D a b p i).lower 1 =
      if hn : i.1 = n then a 1 else p ⟨i.1, by omega⟩ 1 := by
  rw [hypervolumePartition2D_def]; simp

@[simp]
theorem hypervolumePartition2D_upper_zero {n : ℕ} (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ)) (i : Fin (n + 1)) :
    (hypervolumePartition2D a b p i).upper 0 =
      if hn : i.1 = n then b 0 else p ⟨i.1, by omega⟩ 0 := by
  rw [hypervolumePartition2D_def]; simp

@[simp]
theorem hypervolumePartition2D_upper_one {n : ℕ} (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ)) (i : Fin (n + 1)) :
    (hypervolumePartition2D a b p i).upper 1 = b 1 := by
  rw [hypervolumePartition2D_def]; simp

private lemma pareto2D_mono_zero {n : ℕ} {p : Fin n → (Fin 2 → ℝ)}
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    {i j : Fin n} (hij : i ≤ j) : p i 0 ≤ p j 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hp i j hlt).1

private lemma pareto2D_anti_one {n : ℕ} {p : Fin n → (Fin 2 → ℝ)}
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    {i j : Fin n} (hij : i ≤ j) : p j 1 ≤ p i 1 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hp i j hlt).2

/-- The `n + 1` rectangles of `hypervolumePartition2D` are pairwise disjoint. -/
theorem pairwise_disjoint_hypervolumePartition2D {n : ℕ} (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1) :
    Pairwise (Function.onFun Disjoint (fun i ↦ axisBoxSet (hypervolumePartition2D a b p i))) := by
  have hlt : ∀ {i j : Fin (n + 1)}, i < j →
      Disjoint (axisBoxSet (hypervolumePartition2D a b p i))
        (axisBoxSet (hypervolumePartition2D a b p j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have h0i := (mem_axisBoxSet_iff.mp hyi) 0
    have h0j := (mem_axisBoxSet_iff.mp hyj) 0
    have hin : i.1 ≠ n := by omega
    have hj0 : j.1 ≠ 0 := by omega
    rw [hypervolumePartition2D_upper_zero, dite_eq_right hin] at h0i
    rw [hypervolumePartition2D_lower_zero, dite_eq_right hj0] at h0j
    have hle : p ⟨i.1, by omega⟩ 0 ≤ p ⟨j.1 - 1, by omega⟩ 0 :=
      pareto2D_mono_zero hp (Fin.mk_le_mk.mpr (by omega))
    linarith
  intro i j hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hlt hij
  · exact (hlt hji).symm

/-- For `n > 0` ordered 2D Pareto points strictly inside `(a 0, b 0) × (a 1, b 1)`, the union
of the `n + 1` rectangles of `hypervolumePartition2D` equals the non-dominated region intersected
with the bounding box `(a 0, b 0] × (a 1, b 1]`. -/
theorem iUnion_hypervolumePartition2D_eq {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (ha0 : a 0 < p ⟨0, hn⟩ 0)
    (hb0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < b 0)
    (ha1 : a 1 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) :
    (⋃ i : Fin (n + 1), axisBoxSet (hypervolumePartition2D a b p i)) =
      (Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))) ∩
        unconstrainedNonDomRegion (Set.range p) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioc,
    Fin.forall_fin_two, mem_axisBoxSet_iff, mem_unconstrainedNonDomRegion_iff,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨i, ⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩
    have hu0' : y 0 ≤ b 0 := by
      by_cases hin : i.1 = n
      · rw [hypervolumePartition2D_upper_zero, dite_eq_left hin] at hu0
        exact hu0
      · rw [hypervolumePartition2D_upper_zero, dite_eq_right hin] at hu0
        have hin' : i.1 < n := by omega
        have hle := pareto2D_mono_zero hp
          (Fin.mk_le_mk.mpr (by omega) :
            (⟨i.1, hin'⟩ : Fin n) ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        exact le_trans hu0 (le_trans hle (le_of_lt hb0))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hi0 : i.1 = 0
      · rw [hypervolumePartition2D_lower_zero, dite_eq_left hi0] at hl0
        exact ⟨hl0, hu0'⟩
      · rw [hypervolumePartition2D_lower_zero, dite_eq_right hi0] at hl0
        have ha0' : a 0 ≤ p ⟨i.1 - 1, by omega⟩ 0 :=
          le_trans (le_of_lt ha0) (pareto2D_mono_zero hp (Fin.mk_le_mk.mpr (by omega)))
        exact ⟨lt_of_le_of_lt ha0' hl0, hu0'⟩
    · rw [hypervolumePartition2D_upper_one] at hu1
      by_cases hin : i.1 = n
      · rw [hypervolumePartition2D_lower_one, dite_eq_left hin] at hl1
        exact ⟨hl1, hu1⟩
      · rw [hypervolumePartition2D_lower_one, dite_eq_right hin] at hl1
        have ha1' : a 1 ≤ p ⟨i.1, by omega⟩ 1 :=
          le_trans (le_of_lt ha1) (pareto2D_anti_one hp (Fin.mk_le_mk.mpr (by omega)))
        exact ⟨lt_of_le_of_lt ha1' hl1, hu1⟩
    · intro k hle
      have h0 : y 0 ≤ p k 0 := hle 0
      have h1 : y 1 ≤ p k 1 := hle 1
      by_cases hin : i.1 = n
      · have hi0 : i.1 ≠ 0 := by omega
        rw [hypervolumePartition2D_lower_zero, dite_eq_right hi0] at hl0
        have hpk : p k 0 ≤ p ⟨i.1 - 1, by omega⟩ 0 :=
          pareto2D_mono_zero hp (Fin.mk_le_mk.mpr (by omega))
        linarith
      · by_cases hki : k.1 < i.1
        · have hi0 : i.1 ≠ 0 := by omega
          rw [hypervolumePartition2D_lower_zero, dite_eq_right hi0] at hl0
          have hpk : p k 0 ≤ p ⟨i.1 - 1, by omega⟩ 0 :=
            pareto2D_mono_zero hp (Fin.mk_le_mk.mpr (by omega))
          linarith
        · rw [hypervolumePartition2D_lower_one, dite_eq_right hin] at hl1
          have hpk : p k 1 ≤ p ⟨i.1, by omega⟩ 1 :=
            pareto2D_anti_one hp (Fin.mk_le_mk.mpr (by omega))
          linarith
  · rintro ⟨⟨⟨ha0y, hyb0⟩, ⟨ha1y, hyb1⟩⟩, hnd⟩
    by_cases htop : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < y 0
    · have hn0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 ≠ 0 := hn.ne'
      have hnn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = n := rfl
      refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
      · rw [hypervolumePartition2D_lower_zero, dite_eq_right hn0,
          hypervolumePartition2D_upper_zero, dite_eq_left hnn]
        exact ⟨htop, hyb0⟩
      · rw [hypervolumePartition2D_lower_one, dite_eq_left hnn,
          hypervolumePartition2D_upper_one]
        exact ⟨ha1y, hyb1⟩
    · have hle_last : y 0 ≤ p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 := not_lt.mp htop
      let S : Finset (Fin n) := Finset.univ.filter (fun k ↦ y 0 ≤ p k 0)
      have hSne : S.Nonempty := ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_last⟩⟩
      let k0 : Fin n := S.min' hSne
      have hk0_lt : k0.1 < n := k0.isLt
      have hk0_mem : y 0 ≤ p k0 0 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hk0_ne : (⟨k0.1, Nat.lt_succ_of_lt hk0_lt⟩ : Fin (n + 1)).1 ≠ n := hk0_lt.ne
      refine ⟨⟨k0.1, Nat.lt_succ_of_lt hk0_lt⟩, ?_, ?_⟩
      · rw [hypervolumePartition2D_upper_zero, dite_eq_right hk0_ne]
        refine ⟨?_, hk0_mem⟩
        by_cases hk0z : (⟨k0.1, Nat.lt_succ_of_lt hk0_lt⟩ : Fin (n + 1)).1 = 0
        · rw [hypervolumePartition2D_lower_zero, dite_eq_left hk0z]
          exact ha0y
        · rw [hypervolumePartition2D_lower_zero, dite_eq_right hk0z]
          by_contra hnot
          have hk0z' : k0.1 ≠ 0 := hk0z
          have hkprev : (⟨k0.1 - 1, by omega⟩ : Fin n) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
          have hkmin : k0 ≤ ⟨k0.1 - 1, by omega⟩ := S.min'_le _ hkprev
          have hkval : k0.1 ≤ k0.1 - 1 := Fin.mk_le_mk.mp hkmin
          omega
      · rw [hypervolumePartition2D_lower_one, dite_eq_right hk0_ne,
          hypervolumePartition2D_upper_one]
        refine ⟨?_, hyb1⟩
        by_contra hnot
        exact hnd k0 (Fin.forall_fin_two.mpr ⟨hk0_mem, not_lt.mp hnot⟩)

/-- Every rectangle in `hypervolumePartition2D` has strictly ordered bounds `lower k < upper k`
when the Pareto points lie strictly inside `(a 0, b 0) × (a 1, b 1)`. -/
theorem hypervolumePartition2D_lower_lt_upper {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (ha0 : a 0 < p ⟨0, hn⟩ 0)
    (hb0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < b 0)
    (ha1 : a 1 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1)
    (hb1 : p ⟨0, hn⟩ 1 < b 1) (i : Fin (n + 1)) (k : Fin 2) :
    (hypervolumePartition2D a b p i).lower k < (hypervolumePartition2D a b p i).upper k := by
  fin_cases k
  · change (hypervolumePartition2D a b p i).lower 0 < (hypervolumePartition2D a b p i).upper 0
    by_cases hi0 : i.1 = 0
    · have hin : i.1 ≠ n := by omega
      rw [hypervolumePartition2D_lower_zero, dite_eq_left hi0,
        hypervolumePartition2D_upper_zero, dite_eq_right hin]
      simpa [hi0] using ha0
    · by_cases hin : i.1 = n
      · rw [hypervolumePartition2D_lower_zero, dite_eq_right hi0,
          hypervolumePartition2D_upper_zero, dite_eq_left hin]
        simpa [hin] using hb0
      · rw [hypervolumePartition2D_lower_zero, dite_eq_right hi0,
          hypervolumePartition2D_upper_zero, dite_eq_right hin]
        exact (hp ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).1
  · change (hypervolumePartition2D a b p i).lower 1 < (hypervolumePartition2D a b p i).upper 1
    rw [hypervolumePartition2D_upper_one]
    by_cases hin : i.1 = n
    · rw [hypervolumePartition2D_lower_one, dite_eq_left hin]
      have h0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 ≤ p ⟨0, hn⟩ 1 :=
        pareto2D_anti_one hp (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith
    · rw [hypervolumePartition2D_lower_one, dite_eq_right hin]
      have h0 : p ⟨i.1, by omega⟩ 1 ≤ p ⟨0, hn⟩ 1 :=
        pareto2D_anti_one hp (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith

/-- **Section 4 Eq. (7)–(9) Combined**: On a bounding box `(a 0, b 0] × (a 1, b 1]` containing `n`
strictly ordered 2D Pareto points, the independent Gaussian non-dominated box probability equals
the sum over `n + 1` explicit CDF products. -/
theorem indepGaussian_hypervolumePartition2D_real {n : ℕ} (hn : 0 < n) (a b : Fin 2 → ℝ)
    (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (ha0 : a 0 < p ⟨0, hn⟩ 0)
    (hb0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < b 0)
    (ha1 : a 1 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1)
    (hb1 : p ⟨0, hn⟩ 1 < b 1) (m σ : Fin 2 → ℝ) (hσ : ∀ k, 0 < σ k) :
    (indepGaussianMeasure m (fun k ↦ NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)))).real
        ((Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))) ∩
          unconstrainedNonDomRegion (Set.range p)) =
      ∑ i : Fin (n + 1),
        ∏ k : Fin 2,
          (standardNormalCDF (((hypervolumePartition2D a b p i).upper k - m k) / σ k) -
            standardNormalCDF (((hypervolumePartition2D a b p i).lower k - m k) / σ k)) := by
  rw [← iUnion_hypervolumePartition2D_eq hn a b p hp ha0 hb0 ha1,
    measure_real_iUnion_disjoint_boxes _ _ (pairwise_disjoint_hypervolumePartition2D a b p hp)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  exact indepGaussian_axisBoxSet_real m σ hσ (hypervolumePartition2D a b p i)
    (fun k ↦ le_of_lt (hypervolumePartition2D_lower_lt_upper hn a b p hp ha0 hb0 ha1 hb1 i k))

/-- **Section 4 Eq. (9) & Fig. 1c (CMOO Box-Partition Factorization)**: Under independent Gaussian
objective and constraint surrogates, the joint probability of the 2D bounded non-dominated region
crossed with the feasible orthant `{g | ∀ c, 0 ≤ g c}` factors into the `n + 1` 2D CDF box
products times `∏ c, (1 - Φ(-mg c / σg c))`. -/
theorem indepGaussian_cmoo_hypervolumePartition2D_real {n C : ℕ} (hn : 0 < n)
    (a b : Fin 2 → ℝ) (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (ha0 : a 0 < p ⟨0, hn⟩ 0)
    (hb0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < b 0)
    (ha1 : a 1 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1)
    (hb1 : p ⟨0, hn⟩ 1 < b 1)
    (mf σf : Fin 2 → ℝ) (hσf : ∀ k, 0 < σf k)
    (mg σg : Fin C → ℝ) (hσg : ∀ c, 0 < σg c) :
    ((indepGaussianMeasure mf (fun k ↦ NNReal.mk ((σf k) ^ 2) (sq_nonneg (σf k)))).prod
        (indepGaussianMeasure mg
          (fun c ↦ NNReal.mk ((σg c) ^ 2) (sq_nonneg (σg c))))).real
        (((Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))) ∩
            unconstrainedNonDomRegion (Set.range p)) ×ˢ
          {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c}) =
      (∑ i : Fin (n + 1),
        ∏ k : Fin 2,
          (standardNormalCDF (((hypervolumePartition2D a b p i).upper k - mf k) / σf k) -
            standardNormalCDF (((hypervolumePartition2D a b p i).lower k - mf k) / σf k))) *
        ∏ c : Fin C, (1 - standardNormalCDF (-mg c / σg c)) := by
  rw [MeasureTheory.measureReal_prod_prod,
    indepGaussian_hypervolumePartition2D_real hn a b p hp ha0 hb0 ha1 hb1 mf σf hσf,
    ← pof_def, pof_indepGaussian_eq_prod_one_sub_cdf mg σg hσg]

/-- Simplified CDF form of `indepGaussian_cmoo_hypervolumePartition2D_real` using
`1 - Φ(-mg c / σg c) = Φ(mg c / σg c)`. -/
theorem indepGaussian_cmoo_hypervolumePartition2D_real_eq_cdf {n C : ℕ} (hn : 0 < n)
    (a b : Fin 2 → ℝ) (p : Fin n → (Fin 2 → ℝ))
    (hp : ∀ i j : Fin n, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (ha0 : a 0 < p ⟨0, hn⟩ 0)
    (hb0 : p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 < b 0)
    (ha1 : a 1 < p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1)
    (hb1 : p ⟨0, hn⟩ 1 < b 1)
    (mf σf : Fin 2 → ℝ) (hσf : ∀ k, 0 < σf k)
    (mg σg : Fin C → ℝ) (hσg : ∀ c, 0 < σg c) :
    ((indepGaussianMeasure mf (fun k ↦ NNReal.mk ((σf k) ^ 2) (sq_nonneg (σf k)))).prod
        (indepGaussianMeasure mg
          (fun c ↦ NNReal.mk ((σg c) ^ 2) (sq_nonneg (σg c))))).real
        (((Set.univ.pi (fun k ↦ Set.Ioc (a k) (b k))) ∩
            unconstrainedNonDomRegion (Set.range p)) ×ˢ
          {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c}) =
      (∑ i : Fin (n + 1),
        ∏ k : Fin 2,
          (standardNormalCDF (((hypervolumePartition2D a b p i).upper k - mf k) / σf k) -
            standardNormalCDF (((hypervolumePartition2D a b p i).lower k - mf k) / σf k))) *
        ∏ c : Fin C, standardNormalCDF (mg c / σg c) := by
  rw [MeasureTheory.measureReal_prod_prod,
    indepGaussian_hypervolumePartition2D_real hn a b p hp ha0 hb0 ha1 hb1 mf σf hσf,
    ← pof_def, pof_indepGaussian_eq_prod_cdf mg σg hσg]

/-! ### Appendix C.1 Fig. 7: 1D Batch Specialization (`M = 1, C = 0`) -/

/-- **Fig. 7 (`Demonstration_of_Batch.png`, L775–781)**: For `M = 1`, `C = 0`, and a singleton
frontier `{fStar}`, the complementary batch region `batchDomRegion q` reduces to requiring that
no batch element exceeds `fStar 0`. -/
theorem batchDomRegion_unconstrainedNonDomRegion_singleton_fin_one (q : ℕ)
    (fStar : Fin 1 → ℝ) :
    batchDomRegion q (unconstrainedNonDomRegion ({fStar} : Set (Fin 1 → ℝ))) =
      {h : Fin q → Fin 1 → ℝ | ∀ l : Fin q, h l 0 ≤ fStar 0} := by
  ext h
  simp only [mem_batchDomRegion_iff, compl_unconstrainedNonDomRegion,
    mem_unconstrainedDomRegion_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' (fun _ ↦ Fin.forall_fin_one)

/-! ### Appendix E.2 Eq. (22): Out-of-Sample Tail Probability Sign Discrepancy -/

/-- **Erratum witness for Appendix E.2 Eq. (22) (L1086)**: For a strongly feasible Gaussian
constraint `g ~ 𝒩(5, 1)` (`m = 5`, `σ = 1`, `η = 0`, `C_Fea = 0.95`), Chebyshev's inequality gives
`ℙ(g ≥ 0) = Φ(5) ≥ 24 / 25 ≥ 0.95`, whereas the paper's L1086 expression
`1 - Φ((m - η) / σ) = Φ(-5) ≤ 1 / 25 < 0.95`. -/
theorem errata_outOfSample_tail_sign_flip :
    (0.95 : ℝ) ≤ (gaussianReal 5 1).real (Set.Ici 0) ∧
      1 - standardNormalCDF ((5 - 0) / 1) ≤ (1 : ℝ) / 25 ∧
      1 - standardNormalCDF ((5 - 0) / 1) < (0.95 : ℝ) := by
  have hcheb : (gaussianReal 0 1) {x : ℝ | (5 : ℝ) ≤ |x - (gaussianReal 0 1)[id]|} ≤
      ENNReal.ofReal (variance id (gaussianReal 0 1) / (5 : ℝ) ^ 2) :=
    meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2) (by norm_num)
  have hmean : (gaussianReal 0 1)[id] = 0 := integral_id_gaussianReal
  have hvar : variance id (gaussianReal 0 1) = 1 := by
    rw [variance_id_gaussianReal]; norm_num
  rw [hmean, hvar] at hcheb
  have hsub : Set.Iic (-5 : ℝ) ⊆ {x : ℝ | (5 : ℝ) ≤ |x - 0|} := by
    intro x hx
    rw [Set.mem_Iic] at hx
    rw [Set.mem_ofPred_eq, sub_zero]
    exact le_trans (by linarith) (neg_le_abs x)
  have hcdf_le : standardNormalCDF (-5) ≤ (1 : ℝ) / 25 := by
    rw [standardNormalCDF_def, ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def]
    have hm : (gaussianReal 0 1) (Set.Iic (-5 : ℝ)) ≤ ENNReal.ofReal ((1 : ℝ) / 5 ^ 2) :=
      (measure_mono hsub).trans hcheb
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by norm_num)] at hreal
    linarith
  have hone_sub : 1 - standardNormalCDF ((5 - 0) / 1) = standardNormalCDF (-5) := by
    have hneg : (5 - 0 : ℝ) / 1 = -(-5 : ℝ) := by norm_num
    rw [hneg, standardNormalCDF_def, standardNormalCDF_def,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hv1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = (1 : ℝ≥0) := by ext; norm_num
  have htail : (gaussianReal 5 1).real (Set.Ici 0) = 1 - standardNormalCDF (-5) := by
    have h := gaussianReal_Ici_real_eq_standardNormalCDF 5 (by norm_num : (0 : ℝ) < 1) 0
    rw [hv1] at h
    norm_num at h
    exact h
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2204_05411

end
