module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.Discriminator

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Density

/-!
# Unsupervised and Supervised Neural Discriminator Formulations of MIND

Formalization under standard Lean axioms of Sections 4.1–4.2 of
Tonello & Letizia, *MIND: Maximum Mutual Information Based Neural Decoder* (`arXiv:2205.07061v2`):
unsupervised decoding (`4.1`), one-hot vector equivalence (`4.2a`), and supervised optimality,
uniqueness & marginal specialization (`4.2b`).

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2205_07061
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

private lemma integrable_mul_of_withDensity {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {f g : β → ℝ} (hf : Measurable f) (hnn : ∀ y, 0 ≤ f y)
    (hg : Integrable g (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    Integrable (fun y ↦ f y * g y) μ := by simpa only [smul_eq_mul] using
  (TauCeti.Probability.integrable_withDensity_ofReal_iff hf.aemeasurable (ae_of_all _ hnn)).mp hg

/-! ### Section 4.1: Unsupervised Architecture and Decoding Rules -/
section UnsupervisedArchitecture
/-- Iterated-expectation representation of the unsupervised MIND value functional. -/
theorem mindValueFunction_eq_iterated_expectation {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (volTx : ℝ) (P_U : Measure α) (P_Y : Measure β) (P_XY : Measure (α × β))
    [SigmaFinite P_U] [SigmaFinite P_Y] (D : α × β → ℝ)
    (hint1 : Integrable (fun z : α × β ↦ volTx * Real.log (D z)) (P_U.prod P_Y)) :
    mindValueFunction volTx P_U P_Y P_XY D = (∫ x : α, (∫ y : β, volTx * Real.log (D (x, y))
      ∂P_Y) ∂P_U) + ∫ z : α × β, Real.log (1 - D z) ∂P_XY := by
  rw [mindValueFunction_def, integral_prod _ hint1]
/-- Unsupervised MIND decoding metric $-\log_2((1 - D(x, y)) / D(x, y))$. -/
noncomputable def unsupervisedDecoderMetric {α β : Type*} (D : α × β → ℝ) (x : α) (y : β) : ℝ :=
  -Real.logb 2 ((1 - D (x, y)) / D (x, y))
/-- Definitional unfolding of `unsupervisedDecoderMetric`. -/
theorem unsupervisedDecoderMetric_def {α β : Type*} (D : α × β → ℝ) :
    unsupervisedDecoderMetric D = fun x y ↦ -Real.logb 2 ((1 - D (x, y)) / D (x, y)) := rfl
/-- Pointwise evaluation of `unsupervisedDecoderMetric`. -/
@[simp, grind =] theorem unsupervisedDecoderMetric_apply {α β : Type*} (D : α × β → ℝ)
    (x : α) (y : β) :
    unsupervisedDecoderMetric D x y = -Real.logb 2 ((1 - D (x, y)) / D (x, y)) := rfl
/-- At `D*`, `unsupervisedDecoderMetric D* x y` equals `posteriorInfo pXgivenY x y`. -/
theorem unsupervisedDecoderMetric_optimal_eq {α β : Type*} {pXgivenY : α → β → ℝ} {pY : β → ℝ}
    {pXY : α × β → ℝ} {x : α} {y : β} (hy : 0 < pY y) (hxy : 0 ≤ pXY (x, y))
    (hbayes : pXgivenY x y = pXY (x, y) / pY y) :
    unsupervisedDecoderMetric (optimalUnsupervisedDiscriminator pY pXY) x y =
      posteriorInfo pXgivenY x y := by rw [unsupervisedDecoderMetric_apply, posteriorInfo_apply,
  hbayes, posteriorInfo_eq_optimalUnsupervisedDiscriminator hy hxy]
/-- Minimizing `unsupervisedDecoderMetric` at `D*` over `c` is equivalent to log-MAP decoding. -/
theorem isMinUnsupervisedMetric_iff_isLogMAPDecoder {α β : Type*} {M : ℕ}
    (pXgivenY : α → β → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ) (c : Fin M → α) (g : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y) (hpXY : ∀ (y : β) (m : Fin M), 0 < pXY (c m, y))
    (hbayes : ∀ (y : β) (m : Fin M), pXgivenY (c m) y = pXY (c m, y) / pY y) :
    (∀ (y : β) (m : Fin M), unsupervisedDecoderMetric (optimalUnsupervisedDiscriminator pY pXY)
      (c (g y)) y ≤ unsupervisedDecoderMetric (optimalUnsupervisedDiscriminator pY pXY)
        (c m) y) ↔ IsLogMAPDecoder pXgivenY c g := by
  have hpos : ∀ y m, 0 < pXgivenY (c m) y :=
    fun y m ↦ (hbayes y m).symm ▸ div_pos (hpXY y m) (hpY y)
  refine Iff.trans ?_ (isLogMAPDecoder_iff_isMinPosteriorInfoDecoder pXgivenY c g hpos).symm
  rw [isMinPosteriorInfoDecoder_iff]; refine forall₂_congr fun y m ↦ ?_
  rw [unsupervisedDecoderMetric_optimal_eq (hpY y) (hpXY y (g y)).le (hbayes y (g y)),
    unsupervisedDecoderMetric_optimal_eq (hpY y) (hpXY y m).le (hbayes y m)]
/-- Unsupervised MIND density-ratio metric `(1 - D (x, y)) / D (x, y)`. -/
noncomputable def unsupervisedRatioMetric {α β : Type*} (D : α × β → ℝ) (x : α) (y : β) : ℝ :=
  (1 - D (x, y)) / D (x, y)
/-- Definitional unfolding of `unsupervisedRatioMetric`. -/
theorem unsupervisedRatioMetric_def {α β : Type*} (D : α × β → ℝ) :
    unsupervisedRatioMetric D = fun x y ↦ (1 - D (x, y)) / D (x, y) := rfl
/-- Pointwise evaluation of `unsupervisedRatioMetric`. -/
@[simp, grind =] theorem unsupervisedRatioMetric_apply {α β : Type*} (D : α × β → ℝ)
    (x : α) (y : β) : unsupervisedRatioMetric D x y = (1 - D (x, y)) / D (x, y) := rfl
/-- At `D*`, `unsupervisedRatioMetric D* x y` equals `pXgivenY x y`. -/
theorem unsupervisedRatioMetric_optimal_eq {α β : Type*} {pXgivenY : α → β → ℝ} {pY : β → ℝ}
    {pXY : α × β → ℝ} {x : α} {y : β} (hy : 0 < pY y) (hxy : 0 ≤ pXY (x, y))
    (hbayes : pXgivenY x y = pXY (x, y) / pY y) :
    unsupervisedRatioMetric (optimalUnsupervisedDiscriminator pY pXY) x y = pXgivenY x y := by
  rw [unsupervisedRatioMetric_apply, hbayes,
    ← densityRatio_eq_of_optimalUnsupervisedDiscriminator hy hxy]
/-- Maximizing `unsupervisedRatioMetric` at `D*` over `c` is equivalent to log-MAP decoding. -/
theorem isMinUnsupervisedRatioMetric_iff_isLogMAPDecoder {α β : Type*} {M : ℕ}
    (pXgivenY : α → β → ℝ) (pY : β → ℝ) (pXY : α × β → ℝ) (c : Fin M → α) (g : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y) (hpXY : ∀ (y : β) (m : Fin M), 0 ≤ pXY (c m, y))
    (hbayes : ∀ (y : β) (m : Fin M), pXgivenY (c m) y = pXY (c m, y) / pY y) :
    (∀ (y : β) (m : Fin M), unsupervisedRatioMetric (optimalUnsupervisedDiscriminator pY pXY)
      (c m) y ≤ unsupervisedRatioMetric (optimalUnsupervisedDiscriminator pY pXY)
        (c (g y)) y) ↔ IsLogMAPDecoder pXgivenY c g := by
  rw [isLogMAPDecoder_iff]; refine forall₂_congr fun y m ↦ ?_
  rw [unsupervisedRatioMetric_optimal_eq (hpY y) (hpXY y m) (hbayes y m),
    unsupervisedRatioMetric_optimal_eq (hpY y) (hpXY y (g y)) (hbayes y (g y))]
end UnsupervisedArchitecture

/-! ### Section 4.2a: Supervised Multi-Output Objective and One-Hot Vector Equivalence -/
section SupervisedObjective
/-- Per-codeword objective component $\mathcal{J}_i(D)$. -/
noncomputable def supervisedComponentValue {β : Type*} [MeasurableSpace β] (pXi : ℝ)
    (P_Y P_YgivenXi : Measure β) (d : β → ℝ) : ℝ :=
  (∫ y : β, Real.log (d y) ∂P_Y) + pXi * ∫ y : β, Real.log (1 - d y) ∂P_YgivenXi
/-- Definitional unfolding of `supervisedComponentValue`. -/
theorem supervisedComponentValue_def {β : Type*} [MeasurableSpace β] (pXi : ℝ)
    (P_Y P_YgivenXi : Measure β) (d : β → ℝ) : supervisedComponentValue pXi P_Y P_YgivenXi d =
      (∫ y, Real.log (d y) ∂P_Y) + pXi * ∫ y, Real.log (1 - d y) ∂P_YgivenXi := rfl
/-- Pointwise evaluation of `supervisedComponentValue`. -/
@[simp, grind =] theorem supervisedComponentValue_apply {β : Type*} [MeasurableSpace β]
    (pXi : ℝ) (P_Y P_YgivenXi : Measure β) (d : β → ℝ) : supervisedComponentValue pXi P_Y
      P_YgivenXi d = (∫ y, Real.log (d y) ∂P_Y) + pXi * ∫ y, Real.log (1 - d y) ∂P_YgivenXi := rfl
/-- Decomposed supervised MIND objective $\sum_{i=1}^M \mathcal{J}_i(D)$ over `Fin M`. -/
noncomputable def supervisedSumValue {M : ℕ} {β : Type*} [MeasurableSpace β] (pX : PMF (Fin M))
    (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) : ℝ :=
  ∑ i : Fin M, supervisedComponentValue (pX i).toReal P_Y (P_YgivenX i) (D i)
/-- Definitional unfolding of `supervisedSumValue`. -/
theorem supervisedSumValue_def {M : ℕ} {β : Type*} [MeasurableSpace β] (pX : PMF (Fin M))
    (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) :
    supervisedSumValue pX P_Y P_YgivenX D =
      ∑ i : Fin M, supervisedComponentValue (pX i).toReal P_Y (P_YgivenX i) (D i) := rfl
/-- Multi-output `M`-dimensional discriminator vector $\overline{\mathbf{D}}(y)$. -/
def supervisedVector {M : ℕ} {β : Type*} (D : Fin M → β → ℝ) (y : β) : Fin M → ℝ := fun i ↦ D i y
/-- Definitional unfolding of `supervisedVector`. -/
theorem supervisedVector_def {M : ℕ} {β : Type*} (D : Fin M → β → ℝ) :
    supervisedVector D = fun y i ↦ D i y := rfl
/-- Component evaluation of `supervisedVector`. -/
@[simp, grind =] theorem supervisedVector_apply {M : ℕ} {β : Type*} (D : Fin M → β → ℝ)
    (y : β) (i : Fin M) : supervisedVector D y i = D i y := rfl
/-- All-ones vector $\overline{\mathbf{1}}_M = [1, \dots, 1] \in \mathbb{R}^M$. -/
def allOnesVec (M : ℕ) : Fin M → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `allOnesVec`. -/
theorem allOnesVec_def (M : ℕ) : allOnesVec M = fun _ : Fin M ↦ 1 := rfl
/-- Component evaluation of `allOnesVec`. -/
@[simp, grind =] theorem allOnesVec_apply (M : ℕ) (i : Fin M) : allOnesVec M i = 1 := rfl
/-- One-hot positional code vector $\overline{\mathbf{1}}_M(\mathbf{x}_i) \in \mathbb{R}^M$. -/
def oneHotVec (M : ℕ) (i : Fin M) : Fin M → ℝ := Pi.single i 1
/-- Definitional unfolding of `oneHotVec`. -/
theorem oneHotVec_def (M : ℕ) (i : Fin M) : oneHotVec M i = Pi.single i (1 : ℝ) := rfl
/-- Component evaluation of `oneHotVec`. -/
@[simp, grind =] theorem oneHotVec_apply (M : ℕ) (i j : Fin M) :
    oneHotVec M i j = if j = i then 1 else 0 := Pi.single_apply i (1 : ℝ) j
/-- Dot product with `allOnesVec M` sums all coordinates. -/
@[simp] theorem dotProduct_allOnesVec {M : ℕ} (v : Fin M → ℝ) :
    dotProduct v (allOnesVec M) = ∑ i : Fin M, v i := by simp [dotProduct, allOnesVec]
/-- Dot product with `oneHotVec M i` extracts coordinate `i`. -/
@[simp] theorem dotProduct_oneHotVec {M : ℕ} (v : Fin M → ℝ) (i : Fin M) :
    dotProduct v (oneHotVec M i) = v i := by simp [dotProduct, oneHotVec, Pi.single_apply]
/-- Vector inner-product sum form of the supervised MIND value function. -/
noncomputable def supervisedVectorSumValue {M : ℕ} {β : Type*} [MeasurableSpace β]
    (pX : PMF (Fin M)) (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) : ℝ :=
  (∫ y : β, dotProduct (fun i ↦ Real.log (supervisedVector D y i)) (allOnesVec M) ∂P_Y) +
    ∑ i : Fin M, (pX i).toReal * ∫ y : β,
      dotProduct (fun j ↦ Real.log (1 - supervisedVector D y j)) (oneHotVec M i) ∂(P_YgivenX i)
/-- Definitional unfolding of `supervisedVectorSumValue`. -/
theorem supervisedVectorSumValue_def {M : ℕ} {β : Type*} [MeasurableSpace β] (pX : PMF (Fin M))
    (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) :
    supervisedVectorSumValue pX P_Y P_YgivenX D = (∫ y, dotProduct (fun i ↦ Real.log
        (supervisedVector D y i)) (allOnesVec M) ∂P_Y) + ∑ i, (pX i).toReal * ∫ y, dotProduct
      (fun j ↦ Real.log (1 - supervisedVector D y j)) (oneHotVec M i) ∂(P_YgivenX i) := rfl
/-- Supervised double-expectation vector form of the MIND value function. -/
noncomputable def supervisedVectorValue {M : ℕ} {β : Type*} [MeasurableSpace β] (pX : PMF (Fin M))
    (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) : ℝ :=
  (∫ y : β, dotProduct (fun i ↦ Real.log (supervisedVector D y i)) (allOnesVec M) ∂P_Y) +
    ∫ i : Fin M, (∫ y : β, dotProduct (fun j ↦ Real.log (1 - supervisedVector D y j))
      (oneHotVec M i) ∂(P_YgivenX i)) ∂pX.toMeasure
/-- Definitional unfolding of `supervisedVectorValue`. -/
theorem supervisedVectorValue_def {M : ℕ} {β : Type*} [MeasurableSpace β] (pX : PMF (Fin M))
    (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) :
    supervisedVectorValue pX P_Y P_YgivenX D = (∫ y, dotProduct (fun i ↦ Real.log
        (supervisedVector D y i)) (allOnesVec M) ∂P_Y) + ∫ i, (∫ y, dotProduct (fun j ↦
      Real.log (1 - supervisedVector D y j)) (oneHotVec M i) ∂(P_YgivenX i)) ∂pX.toMeasure := rfl
/-- Equality between `supervisedSumValue` and `supervisedVectorSumValue`. -/
theorem supervisedSumValue_eq_supervisedVectorSumValue {M : ℕ} {β : Type*} [MeasurableSpace β]
    (pX : PMF (Fin M)) (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ)
    (hint : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (D i y)) P_Y) :
    supervisedSumValue pX P_Y P_YgivenX D = supervisedVectorSumValue pX P_Y P_YgivenX D := by
  rw [supervisedSumValue_def, supervisedVectorSumValue_def]; simp only [dotProduct_allOnesVec,
    supervisedComponentValue_apply, supervisedVector_apply, dotProduct_oneHotVec]
  rw [Finset.sum_add_distrib, ← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
/-- Equality between `supervisedVectorSumValue` and `supervisedVectorValue`. -/
theorem supervisedVectorSumValue_eq_supervisedVectorValue {M : ℕ} {β : Type*} [MeasurableSpace β]
    (pX : PMF (Fin M)) (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ) :
    supervisedVectorSumValue pX P_Y P_YgivenX D = supervisedVectorValue pX P_Y P_YgivenX D := by
  rw [supervisedVectorSumValue_def, supervisedVectorValue_def, PMF.integral_eq_sum]; rfl
/-- Equivalence between `supervisedSumValue` and `supervisedVectorValue`. -/
theorem supervisedSumValue_eq_supervisedVectorValue {M : ℕ} {β : Type*} [MeasurableSpace β]
    (pX : PMF (Fin M)) (P_Y : Measure β) (P_YgivenX : Fin M → Measure β) (D : Fin M → β → ℝ)
    (hint : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (D i y)) P_Y) :
    supervisedSumValue pX P_Y P_YgivenX D = supervisedVectorValue pX P_Y P_YgivenX D :=
  (supervisedSumValue_eq_supervisedVectorSumValue pX P_Y P_YgivenX D hint).trans
    (supervisedVectorSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX D)
private lemma uniformFintype_toMeasure_eq_withDensity (M : ℕ) [NeZero M] :
    (PMF.uniformFintype (Fin M)).toMeasure =
      Measure.count.withDensity (fun _ : Fin M ↦ ENNReal.ofReal ((M : ℝ)⁻¹)) := by
  ext s hs; rw [PMF.toMeasure_apply_eq_tsum, tsum_fintype, withDensity_apply' _ s,
    ← lintegral_indicator hs, lintegral_count, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;>
    simp [hi, PMF.uniformFintype_apply, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos M))]
private lemma measurable_fin_prod {M : ℕ} {β : Type*} [MeasurableSpace β] {E : Type*}
    [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] (f : Fin M → β → E)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun z : Fin M × β ↦ f z.1 z.2) := by
  rw [show (fun z : Fin M × β ↦ f z.1 z.2) = fun z ↦ ∑ i : Fin M, if z.1 = i then f i z.2 else 0
    by ext z; simp]; exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_fst measurable_const) ((hf i).comp measurable_snd)
    measurable_const
private lemma integrable_prod_fin_of_coord {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_U : Measure (Fin M)) (P_Y : Measure β) [IsFiniteMeasure P_U] [SigmaFinite P_Y]
    (F : Fin M × β → ℝ) (hcoord : ∀ i : Fin M, Integrable (fun y : β ↦ F (i, y)) P_Y) :
    Integrable F (P_U.prod P_Y) := by
  choose g hg_m hg_ae using fun i ↦ (hcoord i).aestronglyMeasurable
  choose N hN_sub _ hN_zero using fun i ↦ exists_measurable_superset_of_null (ae_iff.mp (hg_ae i))
  have hnull : (P_U.prod P_Y) (⋃ i : Fin M, ({i} : Set (Fin M)) ×ˢ N i) = 0 :=
    measure_iUnion_null_iff.mpr fun i ↦ by rw [Measure.prod_prod, hN_zero i, mul_zero]
  refine (integrable_prod_iff ((measurable_fin_prod g fun i ↦ (hg_m i).measurable
    ).aestronglyMeasurable.congr (ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hnull)))).mpr
    ⟨ae_of_all _ hcoord, Integrable.of_finite⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]; by_contra! hnot
  exact hz (not_not.mp fun h ↦ (hnot z.1 rfl) (hN_sub z.1 h)).symm
/-- Identification of `mindValueFunction` on a discrete `M`-codeword input alphabet
(`[NeZero M]`) with `supervisedVectorValue`. -/
theorem mindValueFunction_discrete_eq_supervisedVectorValue {M : ℕ} [NeZero M] {β : Type*}
    [MeasurableSpace β] {μ_Y : Measure β} [SigmaFinite μ_Y] (pX : PMF (Fin M)) {pY : β → ℝ}
    {pYgivenX : Fin M → β → ℝ} (hpY_meas : Measurable pY) (hpY_nn : ∀ y, 0 ≤ pY y)
    (hpYX_meas : ∀ i : Fin M, Measurable (pYgivenX i)) (hpYX_nn : ∀ i y, 0 ≤ pYgivenX i y)
    (D : Fin M → β → ℝ) (hint1 : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (D i y))
      (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y))))
    (hint2 : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (1 - D i y))
      (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) :
    let P_U : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
    let P_Y : Measure β := μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y))
    let P_YgivenX : Fin M → Measure β :=
      fun i ↦ μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))
    let P_XY : Measure (Fin M × β) := (Measure.count.prod μ_Y).withDensity
      (fun z : Fin M × β ↦ ENNReal.ofReal ((pX z.1).toReal * pYgivenX z.1 z.2))
    mindValueFunction (M : ℝ) P_U P_Y P_XY (fun z : Fin M × β ↦ D z.1 z.2) =
      supervisedVectorValue pX P_Y P_YgivenX D := by
  intro P_U P_Y P_YgivenX P_XY; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have _ : SigmaFinite P_Y := SigmaFinite.withDensity _
  have hpX_meas : Measurable (fun x : Fin M ↦ (pX x).toReal) := Measurable.of_discrete
  have hpXY_meas : Measurable (fun z : Fin M × β ↦ (pX z.1).toReal * pYgivenX z.1 z.2) :=
    (hpX_meas.comp measurable_fst).mul (measurable_fin_prod pYgivenX hpYX_meas)
  have hpXY_nn : ∀ z : Fin M × β, 0 ≤ (pX z.1).toReal * pYgivenX z.1 z.2 :=
    fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hpYX_nn z.1 z.2)
  have hint_prod1 := integrable_prod_fin_of_coord P_U P_Y
    (fun z : Fin M × β ↦ (M : ℝ) * Real.log (D z.1 z.2)) fun i ↦ (hint1 i).const_mul (M : ℝ)
  have hPXY_eq : P_XY = (Measure.count.prod μ_Y).withDensity
      (fun z : Fin M × β ↦ ENNReal.ofReal ((pX z.1).toReal * pYgivenX z.1 z.2)) := rfl
  have hint_prod2 : Integrable (fun z : Fin M × β ↦ Real.log (1 - D z.1 z.2)) P_XY := by
    rw [hPXY_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hpXY_meas.aemeasurable
      (ae_of_all _ hpXY_nn)]; refine integrable_prod_fin_of_coord Measure.count μ_Y _ fun i ↦ ?_
    simpa only [smul_eq_mul, mul_assoc] using (integrable_mul_of_withDensity (hpYX_meas i)
      (hpYX_nn i) (hint2 i)).const_mul (pX i).toReal
  rw [mindValueFunction_eq_integral (M : ℝ) measurable_const (fun _ ↦ inv_nonneg.mpr hM_pos.le)
      (uniformFintype_toMeasure_eq_withDensity M) hpY_meas hpY_nn rfl hpXY_meas hpXY_nn hPXY_eq
      (fun z ↦ D z.1 z.2) hint_prod1 hint_prod2, MeasureTheory.integral_count,
    ← supervisedSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX D hint1, supervisedSumValue_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : (fun y : β ↦ (M : ℝ) * (M : ℝ)⁻¹ * pY y * Real.log (D i y) + (pX i).toReal *
      pYgivenX i y * Real.log (1 - D i y)) = fun y : β ↦ pY y * Real.log (D i y) +
        (pX i).toReal * (pYgivenX i y * Real.log (1 - D i y)) := by
    ext y; rw [mul_inv_cancel₀ hM_pos.ne', one_mul, mul_assoc]
  rw [supervisedComponentValue_apply, hcongr, integral_add
      (integrable_mul_of_withDensity hpY_meas hpY_nn (hint1 i)) ((integrable_mul_of_withDensity
        (hpYX_meas i) (hpYX_nn i) (hint2 i)).const_mul (pX i).toReal), integral_const_mul,
    TauCeti.Probability.integral_withDensity_ofReal hpY_meas.aemeasurable (ae_of_all _ hpY_nn),
    TauCeti.Probability.integral_withDensity_ofReal (hpYX_meas i).aemeasurable
      (ae_of_all _ (hpYX_nn i))]; simp only [smul_eq_mul]
end SupervisedObjective

/-! ### Section 4.2b: Optimal Supervised Discriminator, Optimality, and Marginal Specialization -/
section SupervisedOptimality
variable {M : ℕ} {β : Type*}
/-- Optimal supervised MIND discriminator $p_Y(y) / (p_Y(y) + P_X(i) p_{Y|X}(i, y))$. -/
noncomputable def optimalSupervisedDiscriminator (pY : β → ℝ) (pX : Fin M → ℝ)
    (pYgivenX : Fin M → β → ℝ) (i : Fin M) (y : β) : ℝ := pY y / (pY y + pX i * pYgivenX i y)
/-- Definitional unfolding of `optimalSupervisedDiscriminator`. -/
theorem optimalSupervisedDiscriminator_def (pY : β → ℝ) (pX : Fin M → ℝ)
    (pYgivenX : Fin M → β → ℝ) : optimalSupervisedDiscriminator pY pX pYgivenX =
      fun i y ↦ pY y / (pY y + pX i * pYgivenX i y) := rfl
/-- Pointwise evaluation of `optimalSupervisedDiscriminator`. -/
@[simp, grind =] theorem optimalSupervisedDiscriminator_apply (pY : β → ℝ) (pX : Fin M → ℝ)
    (pYgivenX : Fin M → β → ℝ) (i : Fin M) (y : β) :
    optimalSupervisedDiscriminator pY pX pYgivenX i y = pY y / (pY y + pX i * pYgivenX i y) := rfl
/-- Membership of `optimalSupervisedDiscriminator` in `[0, 1]` under `0 ≤ pY y` and
`0 ≤ pX i * pYgivenX i y`. -/
theorem optimalSupervisedDiscriminator_mem_Icc {pY : β → ℝ} {pX : Fin M → ℝ}
    {pYgivenX : Fin M → β → ℝ} {i : Fin M} {y : β} (hy : 0 ≤ pY y)
    (hjoint : 0 ≤ pX i * pYgivenX i y) :
    optimalSupervisedDiscriminator pY pX pYgivenX i y ∈ Set.Icc (0 : ℝ) 1 :=
  optimalDiscriminatorRatio_mem_Icc hy hjoint
/-- Membership of `optimalSupervisedDiscriminator` in `(0, 1)` under `0 < pY y` and
`0 < pX i * pYgivenX i y`. -/
theorem optimalSupervisedDiscriminator_mem_Ioo {pY : β → ℝ} {pX : Fin M → ℝ}
    {pYgivenX : Fin M → β → ℝ} {i : Fin M} {y : β} (hy : 0 < pY y)
    (hjoint : 0 < pX i * pYgivenX i y) :
    optimalSupervisedDiscriminator pY pX pYgivenX i y ∈ Set.Ioo (0 : ℝ) 1 :=
  optimalDiscriminatorRatio_mem_Ioo hy hjoint
/-- Bayes posterior form $D^*(\mathbf{x}_i, y) = (1 + P_{X|Y}(\mathbf{x}_i \mid y))^{-1}$. -/
theorem optimalSupervisedDiscriminator_eq_inv_one_add_posterior {pY : β → ℝ} {pX : Fin M → ℝ}
    {pYgivenX pXgivenY : Fin M → β → ℝ} {i : Fin M} {y : β} (hy : pY y ≠ 0)
    (hbayes : pXgivenY i y * pY y = pX i * pYgivenX i y) :
    optimalSupervisedDiscriminator pY pX pYgivenX i y = (1 + pXgivenY i y)⁻¹ := by
  rw [optimalSupervisedDiscriminator_apply, ← hbayes,
    show pY y + pXgivenY i y * pY y = (1 + pXgivenY i y) * pY y by ring, div_mul_cancel_right₀ hy]
/-- Recovery of $P_{X|Y}(\mathbf{x}_i \mid y) = (1 - D^*_i(y)) / D^*_i(y)$. -/
theorem posterior_eq_of_optimalSupervisedDiscriminator {pY : β → ℝ} {pX : Fin M → ℝ}
    {pYgivenX pXgivenY : Fin M → β → ℝ} {i : Fin M} {y : β} (hy : 0 < pY y)
    (hjoint : 0 ≤ pX i * pYgivenX i y) (hbayes : pXgivenY i y * pY y = pX i * pYgivenX i y) :
    pXgivenY i y = (1 - optimalSupervisedDiscriminator pY pX pYgivenX i y) /
      optimalSupervisedDiscriminator pY pX pYgivenX i y := by
  have hden := add_pos_of_pos_of_nonneg hy hjoint; rw [optimalSupervisedDiscriminator_apply,
    eq_div_of_mul_eq hy.ne' hbayes]; field_simp [hy.ne', hden.ne']; ring
private lemma norm_mul_log_div_add_le_sup {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u * Real.log (u / (u + v))‖ ≤ v := by
  rcases hu.eq_or_lt with rfl | hu_pos; · simpa using hv
  rcases hv.eq_or_lt with rfl | hv_pos; · simp [div_self hu_pos.ne']
  have hmem : u / (u + v) ∈ Set.Ioo (0 : ℝ) 1 := optimalDiscriminatorRatio_mem_Ioo hu_pos hv_pos
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu_pos.le
    (Real.log_neg hmem.1 hmem.2).le), ← mul_neg, show -Real.log (u / (u + v)) =
      Real.log ((u + v) / u) by rw [Real.log_div hu_pos.ne' (add_pos hu_pos hv_pos).ne',
        Real.log_div (add_pos hu_pos hv_pos).ne' hu_pos.ne', neg_sub]]
  calc u * Real.log ((u + v) / u) ≤ u * ((u + v) / u - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (add_pos hu_pos hv_pos) hu_pos)) hu_pos.le
    _ = v := by field_simp [hu_pos.ne']; ring
private lemma supervisedComponent_integrand_le {Ty : Set β} {pY : β → ℝ} (pX : Fin M → ℝ)
    (pYgivenX : Fin M → β → ℝ) (i : Fin M) (hpXi : 0 ≤ pX i) (hpY_on : ∀ y ∈ Ty, 0 < pY y)
    (hpY_off : ∀ y ∉ Ty, pY y = 0) (hpYX_nn : ∀ y, 0 ≤ pYgivenX i y)
    (hpYX_off : ∀ y ∉ Ty, pYgivenX i y = 0) {d : β → ℝ}
    (hd_Ioo : ∀ y ∈ Ty, d y ∈ Set.Ioo (0 : ℝ) 1) (y : β) :
    pY y * Real.log (d y) + pX i * (pYgivenX i y * Real.log (1 - d y)) ≤
      pY y * Real.log (optimalSupervisedDiscriminator pY pX pYgivenX i y) + pX i *
        (pYgivenX i y * Real.log (1 - optimalSupervisedDiscriminator pY pX pYgivenX i y)) := by
  by_cases hy : y ∈ Ty
  · rw [← mul_assoc (pX i), ← mul_assoc (pX i)]
    exact mindPointwiseObj_le_optimal (hpY_on y hy).le (mul_nonneg hpXi (hpYX_nn y)) (hd_Ioo y hy)
  · simp [hpY_off y hy, hpYX_off y hy]
section MeasureOpt
variable [MeasurableSpace β]
private lemma supervisedComponent_integral_eq {μ_Y P_Y P_Ygi : Measure β} {pY : β → ℝ}
    (pXi : ℝ) (pYgi : β → ℝ) (hpY_m : Measurable pY) (hpY_nn : ∀ y, 0 ≤ pY y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y))) (hpYX_m : Measurable pYgi)
    (hpYX_nn : ∀ y, 0 ≤ pYgi y) (hPYX : P_Ygi = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgi y)))
    (f : β → ℝ) (hf1 : Integrable (fun y ↦ Real.log (f y)) P_Y)
    (hf2 : Integrable (fun y ↦ Real.log (1 - f y)) P_Ygi) :
    Integrable (fun y : β ↦ pY y * Real.log (f y) + pXi * (pYgi y * Real.log (1 - f y))) μ_Y ∧
    supervisedComponentValue pXi P_Y P_Ygi f =
      ∫ y : β, pY y * Real.log (f y) + pXi * (pYgi y * Real.log (1 - f y)) ∂μ_Y := by
  have h1 := integrable_mul_of_withDensity hpY_m hpY_nn (hPY ▸ hf1)
  have h2 := (integrable_mul_of_withDensity hpYX_m hpYX_nn (hPYX ▸ hf2)).const_mul pXi
  refine ⟨h1.add h2, ?_⟩; rw [supervisedComponentValue_apply, hPY,
    TauCeti.Probability.integral_withDensity_ofReal hpY_m.aemeasurable (ae_of_all _ hpY_nn), hPYX,
    TauCeti.Probability.integral_withDensity_ofReal hpYX_m.aemeasurable (ae_of_all _ hpYX_nn),
    ← integral_const_mul pXi]; simp only [smul_eq_mul]; exact (integral_add h1 h2).symm
section ComponentOpt
variable {μ_Y : Measure β} {Ty : Set β} {P_Y P_YgivenXi : Measure β} [IsFiniteMeasure P_Y]
  [IsFiniteMeasure P_YgivenXi] {pY : β → ℝ} (pX : Fin M → ℝ) (pYgivenX : Fin M → β → ℝ)
  (i : Fin M) (hpXi : 0 ≤ pX i) (hpY_meas : Measurable pY) (hpY_on : ∀ y ∈ Ty, 0 < pY y)
  (hpY_off : ∀ y ∉ Ty, pY y = 0) (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
  (hpYgivenXi_meas : Measurable (pYgivenX i)) (hpYgivenXi_nn : ∀ y : β, 0 ≤ pYgivenX i y)
  (hpYgivenXi_off : ∀ y ∉ Ty, pYgivenX i y = 0)
  (hPYgivenXi : P_YgivenXi = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))
include μ_Y Ty P_Y P_YgivenXi pY pX pYgivenX i hpXi hpY_meas hpY_on hpY_off hPY
  hpYgivenXi_meas hpYgivenXi_nn hpYgivenXi_off hPYgivenXi
/-- Integrability of the two logarithmic terms of `optimalSupervisedDiscriminator` for component
`i` under nonnegative `0 ≤ pX i` and `0 ≤ pYgivenX i y`. -/
theorem integrable_optimalSupervisedDiscriminator_log :
    Integrable (fun y : β ↦ Real.log (optimalSupervisedDiscriminator pY pX pYgivenX i y)) P_Y ∧
    Integrable (fun y : β ↦ Real.log (1 - optimalSupervisedDiscriminator pY pX pYgivenX i y))
      P_YgivenXi := by
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y ↦ by
    by_cases h : y ∈ Ty <;> [exact (hpY_on y h).le; rw [hpY_off y h]]
  have hpY_int :=
    TauCeti.Probability.integrable_of_eq_withDensity hPY hpY_meas.aemeasurable (ae_of_all _ hpY_nn)
  have hpYX_int := TauCeti.Probability.integrable_of_eq_withDensity hPYgivenXi
    hpYgivenXi_meas.aemeasurable (ae_of_all _ hpYgivenXi_nn)
  let dStar := optimalSupervisedDiscriminator pY pX pYgivenX i
  have hdStar_meas := hpY_meas.div (hpY_meas.add (hpYgivenXi_meas.const_mul (pX i)))
  refine ⟨?_, ?_⟩
  · rw [hPY, TauCeti.Probability.integrable_withDensity_ofReal_iff hpY_meas.aemeasurable
      (ae_of_all _ hpY_nn)]; simp only [smul_eq_mul]
    refine (hpYX_int.const_mul (pX i)).mono' (hpY_meas.mul
      (Real.measurable_log.comp hdStar_meas)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ty
    · exact norm_mul_log_div_add_le_sup (hpY_on y hy).le (mul_nonneg hpXi (hpYgivenXi_nn y))
    · simp only [hpY_off y hy, zero_mul, norm_zero]; exact mul_nonneg hpXi (hpYgivenXi_nn y)
  · rcases hpXi.eq_or_lt with hpXi0 | hpXi_pos
    · have hzero : (fun y : β ↦ Real.log (1 - dStar y)) = 0 := by
        ext y; dsimp [dStar, optimalSupervisedDiscriminator]; rw [← hpXi0, zero_mul, add_zero]
        by_cases hy0 : pY y = 0 <;> simp [hy0]
      rw [hzero]; exact integrable_zero _ _ P_YgivenXi
    · rw [hPYgivenXi, TauCeti.Probability.integrable_withDensity_ofReal_iff
        hpYgivenXi_meas.aemeasurable (ae_of_all _ hpYgivenXi_nn)]; simp only [smul_eq_mul]
      refine (hpY_int.const_mul (pX i)⁻¹).mono' (hpYgivenXi_meas.mul (Real.measurable_log.comp
        (measurable_const.sub hdStar_meas))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Ty
      · have hu := hpY_on y hy; have hv := mul_nonneg hpXi_pos.le (hpYgivenXi_nn y)
        have h1sub : 1 - dStar y = (pX i * pYgivenX i y) / (pX i * pYgivenX i y + pY y) := by
          dsimp [dStar, optimalSupervisedDiscriminator]
          field_simp [(add_pos_of_pos_of_nonneg hu hv).ne']; ring
        rw [show pYgivenX i y * Real.log (1 - dStar y) = (pX i)⁻¹ * ((pX i * pYgivenX i y) *
            Real.log (1 - dStar y)) by field_simp [hpXi_pos.ne'], norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpXi_pos.le)]
        exact mul_le_mul_of_nonneg_left (h1sub ▸ norm_mul_log_div_add_le_sup hv hu.le)
          (inv_nonneg.mpr hpXi_pos.le)
      · simp only [hpYgivenXi_off y hy, zero_mul, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hpXi_pos.le) (hpY_nn y)
section
variable {d : β → ℝ} (hd_Ioo : ∀ y ∈ Ty, d y ∈ Set.Ioo (0 : ℝ) 1)
  (hint1 : Integrable (fun y : β ↦ Real.log (d y)) P_Y)
  (hint2 : Integrable (fun y : β ↦ Real.log (1 - d y)) P_YgivenXi)
include d hd_Ioo hint1 hint2
/-- Global optimality of `optimalSupervisedDiscriminator` for $\mathcal{J}_i(d)$. -/
theorem supervisedComponentValue_le_optimal :
    supervisedComponentValue (pX i) P_Y P_YgivenXi d ≤ supervisedComponentValue (pX i) P_Y
      P_YgivenXi (optimalSupervisedDiscriminator pY pX pYgivenX i) := by
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y ↦ by
    by_cases h : y ∈ Ty <;> [exact (hpY_on y h).le; rw [hpY_off y h]]
  obtain ⟨o1, o2⟩ := integrable_optimalSupervisedDiscriminator_log pX pYgivenX i hpXi hpY_meas
    hpY_on hpY_off hPY hpYgivenXi_meas hpYgivenXi_nn hpYgivenXi_off hPYgivenXi
  obtain ⟨hd, ed⟩ := supervisedComponent_integral_eq (pX i) (pYgivenX i) hpY_meas hpY_nn hPY
    hpYgivenXi_meas hpYgivenXi_nn hPYgivenXi d hint1 hint2
  obtain ⟨ho, eo⟩ := supervisedComponent_integral_eq (pX i) (pYgivenX i) hpY_meas hpY_nn hPY
    hpYgivenXi_meas hpYgivenXi_nn hPYgivenXi _ o1 o2
  rw [ed, eo]; exact integral_mono hd ho (supervisedComponent_integrand_le pX pYgivenX i hpXi
    hpY_on hpY_off hpYgivenXi_nn hpYgivenXi_off hd_Ioo)
/-- Almost-everywhere uniqueness of `optimalSupervisedDiscriminator` on `Ty` for
$\mathcal{J}_i(d)$. -/
theorem supervisedComponentValue_eq_optimal_iff :
    supervisedComponentValue (pX i) P_Y P_YgivenXi d = supervisedComponentValue (pX i) P_Y
        P_YgivenXi (optimalSupervisedDiscriminator pY pX pYgivenX i) ↔
      ∀ᵐ y ∂(μ_Y.restrict Ty), d y = optimalSupervisedDiscriminator pY pX pYgivenX i y := by
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y ↦ by
    by_cases h : y ∈ Ty <;> [exact (hpY_on y h).le; rw [hpY_off y h]]
  have hTy_m : MeasurableSet Ty := by
    rw [show Ty = pY ⁻¹' Set.Ioi (0 : ℝ) by
      ext y; by_cases hy : y ∈ Ty <;> simp [hy, hpY_on, hpY_off]]
    exact hpY_meas measurableSet_Ioi
  obtain ⟨o1, o2⟩ := integrable_optimalSupervisedDiscriminator_log pX pYgivenX i hpXi hpY_meas
    hpY_on hpY_off hPY hpYgivenXi_meas hpYgivenXi_nn hpYgivenXi_off hPYgivenXi
  obtain ⟨hd, ed⟩ := supervisedComponent_integral_eq (pX i) (pYgivenX i) hpY_meas hpY_nn hPY
    hpYgivenXi_meas hpYgivenXi_nn hPYgivenXi d hint1 hint2
  obtain ⟨ho, eo⟩ := supervisedComponent_integral_eq (pX i) (pYgivenX i) hpY_meas hpY_nn hPY
    hpYgivenXi_meas hpYgivenXi_nn hPYgivenXi _ o1 o2
  rw [ed, eo, eq_comm, ← sub_eq_zero, ← integral_sub ho hd, integral_eq_zero_iff_of_nonneg
    (fun y ↦ sub_nonneg.mpr (supervisedComponent_integrand_le pX pYgivenX i hpXi hpY_on hpY_off
      hpYgivenXi_nn hpYgivenXi_off hd_Ioo y)) (ho.sub hd), ae_restrict_iff' hTy_m]
  refine Filter.eventually_congr (ae_of_all _ fun y ↦ ?_); simp only [Pi.zero_apply]
  conv_lhs => rw [sub_eq_zero, eq_comm]
  by_cases hy : y ∈ Ty
  · simp only [hy, true_implies, ← mul_assoc (pX i)]
    exact mindPointwiseObj_eq_optimal_iff (hpY_on y hy).le (mul_nonneg hpXi (hpYgivenXi_nn y))
      (add_pos_of_pos_of_nonneg (hpY_on y hy) (mul_nonneg hpXi (hpYgivenXi_nn y))) (hd_Ioo y hy)
  · simp [hy, hpY_off y hy, hpYgivenXi_off y hy]
end
end ComponentOpt
section VectorOpt
variable {μ_Y : Measure β} {Ty : Set β} (pX : PMF (Fin M)) {P_Y : Measure β}
  {P_YgivenX : Fin M → Measure β} [IsFiniteMeasure P_Y] [∀ i, IsFiniteMeasure (P_YgivenX i)]
  {pY : β → ℝ} (pYgivenX : Fin M → β → ℝ) (hpY_meas : Measurable pY)
  (hpY_on : ∀ y ∈ Ty, 0 < pY y) (hpY_off : ∀ y ∉ Ty, pY y = 0)
  (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
  (hpYgivenX_meas : ∀ i : Fin M, Measurable (pYgivenX i))
  (hpYgivenX_nn : ∀ (i : Fin M) (y : β), 0 ≤ pYgivenX i y)
  (hpYgivenX_off : ∀ (i : Fin M) (y : β), y ∉ Ty → pYgivenX i y = 0)
  (hPYgivenX : ∀ i, P_YgivenX i = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))
  {D : Fin M → β → ℝ} (hD_Ioo : ∀ (i : Fin M) (y : β), y ∈ Ty → D i y ∈ Set.Ioo (0 : ℝ) 1)
  (hint1 : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (D i y)) P_Y)
  (hint2 : ∀ i : Fin M, Integrable (fun y : β ↦ Real.log (1 - D i y)) (P_YgivenX i))
include μ_Y Ty pX P_Y P_YgivenX pY pYgivenX hpY_meas hpY_on hpY_off hPY hpYgivenX_meas
  hpYgivenX_nn hpYgivenX_off hPYgivenX D hD_Ioo hint1 hint2
/-- Global optimality of `optimalSupervisedDiscriminator` for `supervisedVectorValue`. -/
theorem supervisedVectorValue_le_optimal :
    supervisedVectorValue pX P_Y P_YgivenX D ≤ supervisedVectorValue pX P_Y P_YgivenX
      (optimalSupervisedDiscriminator pY (fun i ↦ (pX i).toReal) pYgivenX) := by
  have hopt : ∀ i, Integrable (fun y ↦ Real.log (optimalSupervisedDiscriminator pY
      (fun j ↦ (pX j).toReal) pYgivenX i y)) P_Y := fun i ↦
    (integrable_optimalSupervisedDiscriminator_log (fun j ↦ (pX j).toReal) pYgivenX i
      ENNReal.toReal_nonneg hpY_meas hpY_on hpY_off hPY (hpYgivenX_meas i) (hpYgivenX_nn i)
      (hpYgivenX_off i) (hPYgivenX i)).1
  rw [← supervisedSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX D hint1, ←
    supervisedSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX _ hopt, supervisedSumValue_def,
    supervisedSumValue_def]
  exact Finset.sum_le_sum fun i _ ↦ supervisedComponentValue_le_optimal (fun j ↦ (pX j).toReal)
    pYgivenX i ENNReal.toReal_nonneg hpY_meas hpY_on hpY_off hPY (hpYgivenX_meas i)
    (hpYgivenX_nn i) (hpYgivenX_off i) (hPYgivenX i) (hD_Ioo i) (hint1 i) (hint2 i)
/-- Almost-everywhere uniqueness of `optimalSupervisedDiscriminator` on `Ty`. -/
theorem supervisedVectorValue_eq_optimal_iff :
    supervisedVectorValue pX P_Y P_YgivenX D = supervisedVectorValue pX P_Y P_YgivenX
        (optimalSupervisedDiscriminator pY (fun i ↦ (pX i).toReal) pYgivenX) ↔
      ∀ i : Fin M, ∀ᵐ y ∂(μ_Y.restrict Ty),
        D i y = optimalSupervisedDiscriminator pY (fun i ↦ (pX i).toReal) pYgivenX i y := by
  have hopt : ∀ i, Integrable (fun y ↦ Real.log (optimalSupervisedDiscriminator pY
      (fun j ↦ (pX j).toReal) pYgivenX i y)) P_Y := fun i ↦
    (integrable_optimalSupervisedDiscriminator_log (fun j ↦ (pX j).toReal) pYgivenX i
      ENNReal.toReal_nonneg hpY_meas hpY_on hpY_off hPY (hpYgivenX_meas i) (hpYgivenX_nn i)
      (hpYgivenX_off i) (hPYgivenX i)).1
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      supervisedComponentValue (pX i).toReal P_Y (P_YgivenX i) (D i) ≤
        supervisedComponentValue (pX i).toReal P_Y (P_YgivenX i)
          (optimalSupervisedDiscriminator pY (fun j ↦ (pX j).toReal) pYgivenX i) := fun i _ ↦
    supervisedComponentValue_le_optimal (fun j ↦ (pX j).toReal) pYgivenX i ENNReal.toReal_nonneg
      hpY_meas hpY_on hpY_off hPY (hpYgivenX_meas i) (hpYgivenX_nn i) (hpYgivenX_off i)
      (hPYgivenX i) (hD_Ioo i) (hint1 i) (hint2 i)
  rw [← supervisedSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX D hint1, ←
    supervisedSumValue_eq_supervisedVectorValue pX P_Y P_YgivenX _ hopt, supervisedSumValue_def,
    supervisedSumValue_def, Finset.sum_eq_sum_iff_of_le hle]
  refine forall_congr' fun i ↦ ?_; simp only [Finset.mem_univ, true_implies]
  exact supervisedComponentValue_eq_optimal_iff (fun j ↦ (pX j).toReal) pYgivenX i
    ENNReal.toReal_nonneg hpY_meas hpY_on hpY_off hPY (hpYgivenX_meas i) (hpYgivenX_nn i)
    (hpYgivenX_off i) (hPYgivenX i) (hD_Ioo i) (hint1 i) (hint2 i)
end VectorOpt
end MeasureOpt
/-! ### Marginal Density Specialization -/
/-- Canonical output marginal density $\sum_i P_X(i) p_{Y|X}(i, y)$. -/
noncomputable def supervisedMarginalDensity (pX : PMF (Fin M)) (pYgivenX : Fin M → β → ℝ)
    (y : β) : ℝ := ∑ i : Fin M, (pX i).toReal * pYgivenX i y
/-- Definitional unfolding of `supervisedMarginalDensity`. -/
theorem supervisedMarginalDensity_def (pX : PMF (Fin M)) (pYgivenX : Fin M → β → ℝ) :
    supervisedMarginalDensity pX pYgivenX = fun y ↦ ∑ i : Fin M, (pX i).toReal * pYgivenX i y :=
  rfl
/-- Pointwise evaluation of `supervisedMarginalDensity`. -/
@[simp, grind =] theorem supervisedMarginalDensity_apply (pX : PMF (Fin M))
    (pYgivenX : Fin M → β → ℝ) (y : β) :
    supervisedMarginalDensity pX pYgivenX y = ∑ i : Fin M, (pX i).toReal * pYgivenX i y := rfl
/-- Measurability of `supervisedMarginalDensity pX pYgivenX`. -/
theorem measurable_supervisedMarginalDensity [MeasurableSpace β] (pX : PMF (Fin M))
    {pYgivenX : Fin M → β → ℝ} (hpYX : ∀ i : Fin M, Measurable (pYgivenX i)) :
    Measurable (supervisedMarginalDensity pX pYgivenX) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ (hpYX i).const_mul (pX i).toReal
/-- Nonnegativity of `supervisedMarginalDensity pX pYgivenX`. -/
theorem supervisedMarginalDensity_nonneg (pX : PMF (Fin M)) {pYgivenX : Fin M → β → ℝ}
    (hpYX : ∀ (i : Fin M) (y : β), 0 ≤ pYgivenX i y) (y : β) :
    0 ≤ supervisedMarginalDensity pX pYgivenX y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hpYX i y)
/-- Canonical output marginal measure with density `supervisedMarginalDensity pX pYgivenX`. -/
noncomputable def supervisedMarginalMeasure [MeasurableSpace β] (μ_Y : Measure β)
    (pX : PMF (Fin M)) (pYgivenX : Fin M → β → ℝ) : Measure β :=
  μ_Y.withDensity (fun y ↦ ENNReal.ofReal (supervisedMarginalDensity pX pYgivenX y))
/-- Definitional unfolding of `supervisedMarginalMeasure`. -/
theorem supervisedMarginalMeasure_def [MeasurableSpace β] (μ_Y : Measure β) (pX : PMF (Fin M))
    (pYgivenX : Fin M → β → ℝ) : supervisedMarginalMeasure μ_Y pX pYgivenX =
      μ_Y.withDensity (fun y ↦ ENNReal.ofReal (supervisedMarginalDensity pX pYgivenX y)) := rfl
/-- `supervisedMarginalMeasure μ_Y pX pYgivenX` is a probability measure whenever each conditional
density `pYgivenX i` defines a probability measure against `μ_Y`. -/
theorem isProbabilityMeasure_supervisedMarginalMeasure [MeasurableSpace β] {μ_Y : Measure β}
    (pX : PMF (Fin M)) {pYgivenX : Fin M → β → ℝ} (hpYX_meas : ∀ i : Fin M, Measurable (pYgivenX i))
    (hpYX_nn : ∀ i y, 0 ≤ pYgivenX i y) (hprob : ∀ i,
      IsProbabilityMeasure (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) :
    IsProbabilityMeasure (supervisedMarginalMeasure μ_Y pX pYgivenX) where
  measure_univ := by
    rw [supervisedMarginalMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have heq : (fun y : β ↦ ENNReal.ofReal (supervisedMarginalDensity pX pYgivenX y)) =
        fun y : β ↦ ∑ i : Fin M, pX i * ENNReal.ofReal (pYgivenX i y) := by
      ext y; rw [supervisedMarginalDensity_apply, ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hpYX_nn i y))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top pX i)]
    have hunit : ∀ i : Fin M, (∫⁻ y : β, ENNReal.ofReal (pYgivenX i y) ∂μ_Y) = 1 := fun i ↦ by
      have h := (hprob i).measure_univ; rwa [withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h
    rw [heq, lintegral_finsetSum Finset.univ fun i _ ↦
      (hpYX_meas i).ennreal_ofReal.const_mul (pX i)]
    simp_rw [lintegral_const_mul _ (hpYX_meas _).ennreal_ofReal, hunit, mul_one]
    simpa only [tsum_fintype] using pX.tsum_coe
section MarginalOpt
variable [MeasurableSpace β]
private lemma supervisedComponent_marginal_facts {μ_Y : Measure β} (pX : PMF (Fin M))
    (pYgivenX : Fin M → β → ℝ) (i : Fin M) (hpYX_meas : ∀ j : Fin M, Measurable (pYgivenX j))
    (hpYX_nn : ∀ j y, 0 ≤ pYgivenX j y)
    (hprob : ∀ j, IsProbabilityMeasure (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX j y))))
    (d : β → ℝ) (hd_Ioo : ∀ y, 0 < supervisedMarginalDensity pX pYgivenX y → d y ∈ Set.Ioo 0 1)
    (hint1 : Integrable (fun y ↦ Real.log (d y)) (supervisedMarginalMeasure μ_Y pX pYgivenX))
    (hint2 : Integrable (fun y ↦ Real.log (1 - d y))
      (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) :
    let P_Y := supervisedMarginalMeasure μ_Y pX pYgivenX
    let P_Yi := μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))
    let pY := supervisedMarginalDensity pX pYgivenX
    let dStar := optimalSupervisedDiscriminator pY (fun j ↦ (pX j).toReal) pYgivenX i
    Integrable (fun y ↦ Real.log (dStar y)) P_Y ∧
    supervisedComponentValue (pX i).toReal P_Y P_Yi d ≤
      supervisedComponentValue (pX i).toReal P_Y P_Yi dStar ∧
    (supervisedComponentValue (pX i).toReal P_Y P_Yi d =
        supervisedComponentValue (pX i).toReal P_Y P_Yi dStar ↔
      ∀ᵐ y ∂(μ_Y.restrict {y : β | 0 < pY y}), d y = dStar y) := by
  intro P_Y P_Yi pY dStar
  let _ := isProbabilityMeasure_supervisedMarginalMeasure pX hpYX_meas hpYX_nn hprob
  let _ := hprob i
  have hpY_meas : Measurable pY := measurable_supervisedMarginalDensity pX hpYX_meas
  have hpY_nn : ∀ y, 0 ≤ pY y := supervisedMarginalDensity_nonneg pX hpYX_nn
  have hPY_eq : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y)) :=
    supervisedMarginalMeasure_def μ_Y pX pYgivenX
  rcases (ENNReal.toReal_nonneg : 0 ≤ (pX i).toReal).eq_or_lt with hpXi0 | hpXi_pos
  · have hdStar_on : ∀ y, 0 < pY y → dStar y = 1 := fun y hy ↦ by
      dsimp [dStar, optimalSupervisedDiscriminator]
      rw [← hpXi0, zero_mul, add_zero, div_self hy.ne']
    have hopt0 : (fun y ↦ pY y * Real.log (dStar y)) = 0 := by ext y; by_cases hy : 0 < pY y <;>
      [simp [hdStar_on y hy]; simp [le_antisymm (not_lt.mp hy) (hpY_nn y)]]
    have hval : ∀ f : β → ℝ, supervisedComponentValue (pX i).toReal P_Y P_Yi f =
        ∫ y, pY y * Real.log (f y) ∂μ_Y := fun f ↦ by
      rw [supervisedComponentValue_apply, ← hpXi0, zero_mul, add_zero, hPY_eq,
        TauCeti.Probability.integral_withDensity_ofReal hpY_meas.aemeasurable
          (ae_of_all _ hpY_nn)]; simp only [smul_eq_mul]
    have hval_opt : supervisedComponentValue (pX i).toReal P_Y P_Yi dStar = 0 := by
      rw [hval, hopt0]; exact integral_zero _ _
    have hnn : 0 ≤ fun y : β ↦ -(pY y * Real.log (d y)) := fun y ↦ by
      by_cases hy : 0 < pY y
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hy.le
          (Real.log_neg (hd_Ioo y hy).1 (hd_Ioo y hy).2).le)
      · simp [le_antisymm (not_lt.mp hy) (hpY_nn y)]
    refine ⟨?_, by rw [hval_opt, hval, ← neg_nonneg, ← integral_neg]; exact integral_nonneg hnn, ?_⟩
    · rw [hPY_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hpY_meas.aemeasurable
        (ae_of_all _ hpY_nn)]; simp only [smul_eq_mul, hopt0]; exact integrable_zero _ _ μ_Y
    · have hint1' := integrable_mul_of_withDensity hpY_meas hpY_nn
        (supervisedMarginalMeasure_def μ_Y pX pYgivenX ▸ hint1)
      rw [hval_opt, hval, ← neg_eq_zero, ← integral_neg, integral_eq_zero_iff_of_nonneg hnn
        hint1'.neg, show {y : β | 0 < pY y} = pY ⁻¹' Set.Ioi 0 from rfl,
        ae_restrict_iff' (hpY_meas measurableSet_Ioi)]
      refine Filter.eventually_congr (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.zero_apply, Set.mem_preimage, Set.mem_Ioi, neg_eq_zero, mul_eq_zero]
      by_cases hy : 0 < pY y
      · simp only [hy, hy.ne', false_or, true_implies, hdStar_on y hy]
        exact ⟨fun h ↦ by rcases Real.log_eq_zero.mp h with h0 | h1 | hm <;>
          linarith [(hd_Ioo y hy).1, (hd_Ioo y hy).2], fun h ↦ by rw [h, Real.log_one]⟩
      · simp [le_antisymm (not_lt.mp hy) (hpY_nn y)]
  · have hoff : ∀ y ∉ {y : β | 0 < pY y}, pYgivenX i y = 0 := fun y hy ↦ (mul_eq_zero.mp
      (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun j ↦ mul_nonneg ENNReal.toReal_nonneg
        (hpYX_nn j y)).mp (le_antisymm (not_lt.mp hy) (hpY_nn y))) i)).resolve_left hpXi_pos.ne'
    have hpY_off : ∀ y ∉ {y : β | 0 < pY y}, pY y = 0 :=
      fun y hy ↦ le_antisymm (not_lt.mp hy) (hpY_nn y)
    exact ⟨(integrable_optimalSupervisedDiscriminator_log (fun j ↦ (pX j).toReal) pYgivenX i
        hpXi_pos.le hpY_meas (fun _ hy ↦ hy) hpY_off hPY_eq (hpYX_meas i) (hpYX_nn i) hoff rfl).1,
      supervisedComponentValue_le_optimal (fun j ↦ (pX j).toReal) pYgivenX i hpXi_pos.le hpY_meas
        (fun _ hy ↦ hy) hpY_off hPY_eq (hpYX_meas i) (hpYX_nn i) hoff rfl hd_Ioo hint1 hint2,
      supervisedComponentValue_eq_optimal_iff (fun j ↦ (pX j).toReal) pYgivenX i hpXi_pos.le
        hpY_meas (fun _ hy ↦ hy) hpY_off hPY_eq (hpYX_meas i) (hpYX_nn i) hoff rfl hd_Ioo hint1
        hint2⟩
section MarginalVecOpt
variable {μ_Y : Measure β} (pX : PMF (Fin M)) (pYgivenX : Fin M → β → ℝ)
  (hpYX_meas : ∀ i : Fin M, Measurable (pYgivenX i)) (hpYX_nn : ∀ i y, 0 ≤ pYgivenX i y)
  (hprob : ∀ i, IsProbabilityMeasure (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))))
  {D : Fin M → β → ℝ}
  (hD_Ioo : ∀ i y, 0 < supervisedMarginalDensity pX pYgivenX y → D i y ∈ Set.Ioo (0 : ℝ) 1)
  (hint1 : ∀ i, Integrable (fun y ↦ Real.log (D i y)) (supervisedMarginalMeasure μ_Y pX pYgivenX))
  (hint2 : ∀ i, Integrable (fun y ↦ Real.log (1 - D i y))
    (μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))))
include μ_Y pX pYgivenX hpYX_meas hpYX_nn hprob D hD_Ioo hint1 hint2
/-- Global optimality of `optimalSupervisedDiscriminator` under `supervisedMarginalMeasure`. -/
theorem supervisedVectorValue_le_optimal_of_marginal :
    supervisedVectorValue pX (supervisedMarginalMeasure μ_Y pX pYgivenX)
        (fun i ↦ μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))) D ≤
      supervisedVectorValue pX (supervisedMarginalMeasure μ_Y pX pYgivenX)
        (fun i ↦ μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))
        (optimalSupervisedDiscriminator (supervisedMarginalDensity pX pYgivenX)
          (fun i ↦ (pX i).toReal) pYgivenX) := by
  have hf := fun i ↦ supervisedComponent_marginal_facts pX pYgivenX i hpYX_meas hpYX_nn hprob
    (D i) (hD_Ioo i) (hint1 i) (hint2 i)
  rw [← supervisedSumValue_eq_supervisedVectorValue pX _ _ D hint1, ←
    supervisedSumValue_eq_supervisedVectorValue pX _ _ _ (fun i ↦ (hf i).1), supervisedSumValue_def,
    supervisedSumValue_def]; exact Finset.sum_le_sum fun i _ ↦ (hf i).2.1
/-- Almost-everywhere uniqueness of `optimalSupervisedDiscriminator` under
`supervisedMarginalMeasure`. -/
theorem supervisedVectorValue_eq_optimal_iff_of_marginal :
    supervisedVectorValue pX (supervisedMarginalMeasure μ_Y pX pYgivenX)
        (fun i ↦ μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))) D =
      supervisedVectorValue pX (supervisedMarginalMeasure μ_Y pX pYgivenX)
        (fun i ↦ μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))
        (optimalSupervisedDiscriminator (supervisedMarginalDensity pX pYgivenX)
          (fun i ↦ (pX i).toReal) pYgivenX) ↔
      ∀ i : Fin M, ∀ᵐ y ∂(μ_Y.restrict {y : β | 0 < supervisedMarginalDensity pX pYgivenX y}),
        D i y = optimalSupervisedDiscriminator (supervisedMarginalDensity pX pYgivenX)
          (fun i ↦ (pX i).toReal) pYgivenX i y := by
  have hf := fun i ↦ supervisedComponent_marginal_facts pX pYgivenX i hpYX_meas hpYX_nn hprob
    (D i) (hD_Ioo i) (hint1 i) (hint2 i)
  rw [← supervisedSumValue_eq_supervisedVectorValue pX _ _ D hint1, ←
    supervisedSumValue_eq_supervisedVectorValue pX _ _ _ (fun i ↦ (hf i).1), supervisedSumValue_def,
    supervisedSumValue_def, Finset.sum_eq_sum_iff_of_le (fun i _ ↦ (hf i).2.1)]
  refine forall_congr' fun i ↦ ?_; simp only [Finset.mem_univ, true_implies]; exact (hf i).2.2
end MarginalVecOpt
end MarginalOpt
end SupervisedOptimality
end Papers.arxiv_2205_07061
