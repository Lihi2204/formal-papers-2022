module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.TiltedMaximization
public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2210_16802.Model

/-!
# Variational Exponential Tilting and Gibbs Optimality

This module formalizes KL-divergence ambiguity sets, the quadratic smoothing loss and admissible
estimator classes, Orlicz exponential integrability on KL balls, and unbounded Gibbs variational
optimality and multiplier existence/uniqueness for Shenglun Yi and Mattia Zorzi, *Robust
fixed-lag smoothing under model perturbations* (`arXiv:2210.16802v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_16802.klBall`, `Papers.arxiv_2210_16802.smoothingLoss`,
  `Papers.arxiv_2210_16802.marginalObjective`, `Papers.arxiv_2210_16802.jointObjective`,
  `Papers.arxiv_2210_16802.jointAmbiguitySet`,
  `Papers.arxiv_2210_16802.marginalAmbiguitySet`,
  `Papers.arxiv_2210_16802.admissibleEstimators`,
  `Papers.arxiv_2210_16802.marginalAdmissibleEstimators`: KL ambiguity balls, quadratic
  smoothing loss, objectives, and admissible estimator classes.
* `Papers.arxiv_2210_16802.exists_integrable_exp_div_of_forall_klBall_integrable`: Orlicz
  exponential integrability deduced from finiteness of expectations across a positive-radius
  KL ball.
* `Papers.arxiv_2210_16802.klDiv_tilted_right_ne_top`,
  `Papers.arxiv_2210_16802.toReal_klDiv_tilted_eq`,
  `Papers.arxiv_2210_16802.klDiv_tilted_self_ne_top`,
  `Papers.arxiv_2210_16802.toReal_klDiv_tilted_self_eq`,
  `Papers.arxiv_2210_16802.klDiv_tilted_add_eq`,
  `Papers.arxiv_2210_16802.tilted_maximizes_of_klDiv_eq`,
  `Papers.arxiv_2210_16802.eq_tilted_of_maximizes`: Gibbs relative-entropy identities,
  optimality, and uniqueness of the exponentially tilted maximizer.
* `Papers.arxiv_2210_16802.integrable_exp_div_of_gt`,
  `Papers.arxiv_2210_16802.integrable_self_tilted_of_gt`,
  `Papers.arxiv_2210_16802.tiltedKl`, `Papers.arxiv_2210_16802.tiltedKl_pos`,
  `Papers.arxiv_2210_16802.tiltedKl_lt_of_lt`,
  `Papers.arxiv_2210_16802.continuousOn_tiltedKl`,
  `Papers.arxiv_2210_16802.tendsto_tiltedKl_atTop`,
  `Papers.arxiv_2210_16802.existsUnique_tiltedKl_eq`: temperature monotonicity,
  derivative-free strict antitonicity, continuity, vanishing at infinity, and
  existence/uniqueness of the multiplier `lam > 0`.

## Source correspondence

* `\label{tildeE}` (`Final-FI-D-21-01970.tex:236-245`, `445`): `klBall`, `jointAmbiguitySet`,
  `marginalAmbiguitySet`.
* Objective and estimator classes (`Final-FI-D-21-01970.tex:259-268`, `446-450`):
  `smoothingLoss`, `jointObjective`, `marginalObjective`, `admissibleEstimators`,
  `marginalAdmissibleEstimators`.
* Variational exponential tilting supporting `\label{lemma1}` and `\label{phi_0}`
  (`Final-FI-D-21-01970.tex:271-285`): `exists_integrable_exp_div_of_forall_klBall_integrable`,
  `tilted_maximizes_of_klDiv_eq`, `eq_tilted_of_maximizes`, `existsUnique_tiltedKl_eq`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_16802

/-! ### 1. KL Ambiguity Balls, Smoothing Loss, and Admissible Estimators -/

/-- KL-divergence ambiguity ball `{μ | IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c}`
centered at a reference measure `μ₀`. -/
public abbrev klBall {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (c : ℝ) :
    Set (Measure α) :=
  InformationTheory.klBall μ₀ c

/-- Defining equation for `klBall`. -/
theorem klBall_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (c : ℝ) :
    klBall μ₀ c = {μ : Measure α | IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c} :=
  InformationTheory.klBall_def μ₀ c

/-- Membership characterization for `klBall`. -/
theorem mem_klBall_iff {α : Type*} [MeasurableSpace α] {μ μ₀ : Measure α} {c : ℝ} :
    μ ∈ klBall μ₀ c ↔ IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c :=
  InformationTheory.mem_klBall_iff

/-- Any probability measure lies in its own KL ball of nonnegative radius. -/
theorem self_mem_klBall {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {c : ℝ} (hc : 0 ≤ c) : μ₀ ∈ klBall μ₀ c :=
  InformationTheory.self_mem_klBall μ₀ hc

/-- Quadratic smoothing loss `2⁻¹ * ‖H̃ (ξ_{t+1} - g(y_t))‖²` evaluated on `z_t = (ξ_{t+1}, y_t)`.
-/
noncomputable def smoothingLoss {L n m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n))
    (z : EuclideanSpace ℝ (JointIdx L n m)) : ℝ :=
  2⁻¹ * ‖(augH L n).toEuclideanLin
    ((EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2)‖ ^ 2

/-- Defining equation for `smoothingLoss`. -/
theorem smoothingLoss_def {L n m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n))
    (z : EuclideanSpace ℝ (JointIdx L n m)) :
    smoothingLoss g z =
      2⁻¹ * ‖(augH L n).toEuclideanLin
        ((EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2)‖ ^ 2 := by rfl

/-- The quadratic smoothing loss is everywhere nonnegative. -/
theorem smoothingLoss_nonneg {L n m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n))
    (z : EuclideanSpace ℝ (JointIdx L n m)) : 0 ≤ smoothingLoss g z := by
  rw [smoothingLoss_def]
  positivity

/-- The quadratic smoothing loss of a measurable estimator is measurable. -/
theorem measurable_smoothingLoss {L n m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} (hg : Measurable g) :
    Measurable (smoothingLoss g) := by
  have hdef : smoothingLoss g = fun z ↦
      2⁻¹ * ‖(augH L n).toEuclideanLin
        ((EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2)‖ ^ 2 :=
    funext (smoothingLoss_def g)
  rw [hdef]
  have h1 : Measurable (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦
      (EuclideanSpace.sumEquivProd z).1) :=
    measurable_fst.comp EuclideanSpace.sumEquivProd.continuous.measurable
  have h2 : Measurable (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦
      g (EuclideanSpace.sumEquivProd z).2) :=
    hg.comp (measurable_snd.comp EuclideanSpace.sumEquivProd.continuous.measurable)
  have hH : Measurable (augH L n).toEuclideanLin :=
    (augH L n).toEuclideanLin.continuous_of_finiteDimensional.measurable
  exact ((hH.comp (h1.sub h2)).norm.pow_const 2).const_mul 2⁻¹

/-- Marginal smoothing objective `J_t(ν, g) = ∫ z, smoothingLoss g z ∂ν`. -/
noncomputable def marginalObjective {L n m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (JointIdx L n m)))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) : ℝ :=
  ∫ z, smoothingLoss g z ∂ν

/-- Defining equation for `marginalObjective`. -/
theorem marginalObjective_def {L n m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (JointIdx L n m)))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) :
    marginalObjective ν g = ∫ z, smoothingLoss g z ∂ν := by rfl

/-- Joint smoothing objective `J_t(μ, g) = ∫ p, smoothingLoss g p.2 ∂μ`. -/
noncomputable def jointObjective {L n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m)))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) : ℝ :=
  ∫ p, smoothingLoss g p.2 ∂μ

/-- Defining equation for `jointObjective`. -/
theorem jointObjective_def {L n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m)))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) :
    jointObjective μ g = ∫ p, smoothingLoss g p.2 ∂μ := by rfl

/-- For any measurable estimator, the joint objective equals the marginal objective evaluated at
the `z_t`-marginal `μ.snd`. -/
theorem jointObjective_eq_marginalObjective_snd {L n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m)))
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} (hg : Measurable g) :
    jointObjective μ g = marginalObjective μ.snd g := by
  rw [jointObjective_def, marginalObjective_def, Measure.snd]
  exact (integral_map measurable_snd.aemeasurable
    (measurable_smoothingLoss hg).aestronglyMeasurable).symm

/-- Joint KL ambiguity set of probability measures on `(ξ_t, z_t)` within KL radius `c`
of the nominal joint measure `μPrior ⊗ₘ nominalTransitionKernel M L`. -/
noncomputable def jointAmbiguitySet {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    Set (Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m))) :=
  klBall (μPrior ⊗ₘ nominalTransitionKernel M L) c

/-- Defining equation for `jointAmbiguitySet`. -/
theorem jointAmbiguitySet_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    jointAmbiguitySet M L μPrior c = klBall (μPrior ⊗ₘ nominalTransitionKernel M L) c := by rfl

/-- Membership characterization for `jointAmbiguitySet`. -/
@[simp]
theorem mem_jointAmbiguitySet_iff {n m : ℕ} {M : StateSpaceModel n m} {L : ℕ}
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} {c : ℝ}
    {μ : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m))} :
    μ ∈ jointAmbiguitySet M L μPrior c ↔
      IsProbabilityMeasure μ ∧
        klDiv μ (μPrior ⊗ₘ nominalTransitionKernel M L) ≤ ENNReal.ofReal c :=
  InformationTheory.mem_klBall_iff

/-- Marginal KL ambiguity set of probability measures on `z_t` within KL radius `c`
of `(μPrior ⊗ₘ nominalTransitionKernel M L).snd`. -/
noncomputable def marginalAmbiguitySet {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    Set (Measure (EuclideanSpace ℝ (JointIdx L n m))) :=
  klBall ((μPrior ⊗ₘ nominalTransitionKernel M L).snd) c

/-- Defining equation for `marginalAmbiguitySet`. -/
theorem marginalAmbiguitySet_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    marginalAmbiguitySet M L μPrior c =
      klBall ((μPrior ⊗ₘ nominalTransitionKernel M L).snd) c := by rfl

/-- Membership characterization for `marginalAmbiguitySet`. -/
@[simp]
theorem mem_marginalAmbiguitySet_iff {n m : ℕ} {M : StateSpaceModel n m} {L : ℕ}
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} {c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (JointIdx L n m))} :
    ν ∈ marginalAmbiguitySet M L μPrior c ↔
      IsProbabilityMeasure ν ∧
        klDiv ν ((μPrior ⊗ₘ nominalTransitionKernel M L).snd) ≤ ENNReal.ofReal c :=
  InformationTheory.mem_klBall_iff

/-- Joint admissible estimator class: measurable estimators with integrable quadratic smoothing
loss under every joint probability measure in `jointAmbiguitySet M L μPrior c`. -/
def admissibleEstimators {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) :=
  {g | Measurable g ∧
    ∀ μ ∈ jointAmbiguitySet M L μPrior c, Integrable (fun p ↦ smoothingLoss g p.2) μ}

/-- Defining equation for `admissibleEstimators`. -/
theorem admissibleEstimators_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    admissibleEstimators M L μPrior c =
      {g | Measurable g ∧
        ∀ μ ∈ jointAmbiguitySet M L μPrior c, Integrable (fun p ↦ smoothingLoss g p.2) μ} := by
  rfl

/-- Membership characterization for `admissibleEstimators`. -/
@[simp]
theorem mem_admissibleEstimators_iff {n m : ℕ} {M : StateSpaceModel n m} {L : ℕ}
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} :
    g ∈ admissibleEstimators M L μPrior c ↔
      Measurable g ∧
        ∀ μ ∈ jointAmbiguitySet M L μPrior c, Integrable (fun p ↦ smoothingLoss g p.2) μ := by
  rfl

/-- Marginal admissible estimator class: measurable estimators with integrable quadratic
smoothing loss under every marginal probability measure in `marginalAmbiguitySet M L μPrior c`. -/
def marginalAdmissibleEstimators {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)) :=
  {g | Measurable g ∧ ∀ ν ∈ marginalAmbiguitySet M L μPrior c, Integrable (smoothingLoss g) ν}

/-- Defining equation for `marginalAdmissibleEstimators`. -/
theorem marginalAdmissibleEstimators_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ) :
    marginalAdmissibleEstimators M L μPrior c =
      {g | Measurable g ∧
        ∀ ν ∈ marginalAmbiguitySet M L μPrior c, Integrable (smoothingLoss g) ν} := by rfl

/-- Membership characterization for `marginalAdmissibleEstimators`. -/
@[simp]
theorem mem_marginalAdmissibleEstimators_iff {n m : ℕ} {M : StateSpaceModel n m} {L : ℕ}
    {μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} :
    g ∈ marginalAdmissibleEstimators M L μPrior c ↔
      Measurable g ∧
        ∀ ν ∈ marginalAmbiguitySet M L μPrior c, Integrable (smoothingLoss g) ν := by rfl

/-! ### 2. Unbounded Exponential-Tilting and Gibbs Variational Theory -/

/-- **Orlicz exponential integrability**: if a measurable nonnegative function `f` is integrable
with respect to every probability measure in a positive-radius KL ball around `μ₀`, then
`exp (f / lam)` is `μ₀`-integrable for some `lam > 0`. -/
theorem exists_integrable_exp_div_of_forall_klBall_integrable
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : 0 < c) (hball : ∀ μ ∈ klBall μ₀ c, Integrable f μ) :
    ∃ lam > 0, Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ :=
  InformationTheory.exists_integrable_exp_div_of_forall_klBall_integrable
    hf_meas hf_nonneg hc hball

/-- Relative entropy of a probability measure `μ` with respect to an exponentially tilted measure
`μ₀.tilted (f / lam)` is finite whenever `klDiv μ μ₀ ≠ ⊤` and `f` is `μ`-integrable. -/
theorem klDiv_tilted_right_ne_top {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀) :
    klDiv μ (μ₀.tilted (fun x ↦ f x / lam)) ≠ ⊤ :=
  InformationTheory.klDiv_tilted_right_ne_top h_kl hfμ h_exp

/-- Gibbs KL identity for an arbitrary probability measure `μ` against `μ₀.tilted (f / lam)`. -/
theorem toReal_klDiv_tilted_eq {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀) :
    (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal =
      (klDiv μ μ₀).toReal - lam⁻¹ * (∫ x, f x ∂μ) +
        Real.log (∫ x, Real.exp (f x / lam) ∂μ₀) :=
  InformationTheory.toReal_klDiv_tilted_eq h_kl hfμ h_exp

/-- Relative entropy of `μ₀.tilted (f / lam)` with respect to `μ₀` is finite whenever `f` is
integrable under the tilted measure. -/
theorem klDiv_tilted_self_ne_top {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f : α → ℝ} {lam : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀ ≠ ⊤ :=
  InformationTheory.klDiv_tilted_self_ne_top h_exp hf_tilt

/-- Exact KL divergence of the exponentially tilted measure `μ₀.tilted (f / lam)` from `μ₀`. -/
theorem toReal_klDiv_tilted_self_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f : α → ℝ} {lam : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal =
      lam⁻¹ * (∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam))) -
        Real.log (∫ x, Real.exp (f x / lam) ∂μ₀) :=
  InformationTheory.toReal_klDiv_tilted_self_eq h_exp hf_tilt

/-- Variational Pythagorean identity linking `klDiv μ μ₀`, `klDiv μ_λ μ₀`, `klDiv μ μ_λ`,
and the expectation gap `∫ f dμ_λ - ∫ f dμ`. -/
theorem klDiv_tilted_add_eq {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    lam⁻¹ * (∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) - ∫ x, f x ∂μ) =
      (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal +
        ((klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal - (klDiv μ μ₀).toReal) :=
  InformationTheory.klDiv_tilted_add_eq h_kl hfμ h_exp hf_tilt

/-- Gibbs variational optimality: if `μ_λ = μ₀.tilted (f / lam)` (`lam > 0`) lies on the boundary
`(klDiv μ_λ μ₀).toReal = c`, then `μ_λ ∈ klBall μ₀ c` and `μ_λ` maximizes `∫ f dμ` over all
`μ ∈ klBall μ₀ c` with `Integrable f μ`. -/
theorem tilted_maximizes_of_klDiv_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam c : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam)))
    (h_kl_eq : (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal = c) :
    μ₀.tilted (fun x ↦ f x / lam) ∈ klBall μ₀ c ∧
      ∀ μ ∈ klBall μ₀ c, Integrable f μ →
        ∫ x, f x ∂μ ≤ ∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) :=
  InformationTheory.tilted_maximizes_of_klDiv_eq hlam h_exp hf_tilt h_kl_eq

/-- Uniqueness of the Gibbs variational maximizer: if `(klDiv μ_λ μ₀).toReal = c`, then any
`μ ∈ klBall μ₀ c` with `Integrable f μ` achieves `∫ f dμ = ∫ f dμ_λ` if and only if `μ = μ_λ`. -/
theorem eq_tilted_of_maximizes {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam c : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam)))
    (h_kl_eq : (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal = c)
    (hμ : μ ∈ klBall μ₀ c) (hfμ : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) ↔
      μ = μ₀.tilted (fun x ↦ f x / lam) :=
  InformationTheory.eq_tilted_of_maximizes h_exp hf_tilt h_kl_eq hμ hfμ

/-- Monotonicity of exponential integrability in the temperature parameter: if `f ≥ 0` is
measurable and `exp (f / lam₀)` is `μ₀`-integrable for `lam₀ > 0`, then `exp (f / lam)` is
`μ₀`-integrable for every `lam ≥ lam₀`. -/
theorem integrable_exp_div_of_gt {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hgt : lam₀ ≤ lam)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ :=
  InformationTheory.integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ hgt h_exp₀

/-- Integrability of a nonnegative function `f` under its exponentially tilted measure
`μ₀.tilted (f / lam)` whenever `exp (f / lam₀)` is `μ₀`-integrable for some `0 < lam₀ < lam`. -/
theorem integrable_self_tilted_of_gt {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hgt : lam₀ < lam)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Integrable f (μ₀.tilted (fun x ↦ f x / lam)) :=
  InformationTheory.integrable_self_tilted_of_gt hf_meas hf_nonneg hlam₀ hgt h_exp₀

/-- Real-valued relative entropy `D(μ₀.tilted (f / lam) ‖ μ₀)` as a function of the temperature
parameter `lam`. -/
public noncomputable abbrev tiltedKl {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (f : α → ℝ)
    (lam : ℝ) : ℝ :=
  InformationTheory.tiltedKl μ₀ f lam

/-- Defining equation for `tiltedKl`. -/
theorem tiltedKl_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (f : α → ℝ) (lam : ℝ) :
    tiltedKl μ₀ f lam = (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal :=
  InformationTheory.tiltedKl_def μ₀ f lam

/-- When `f` is not `μ₀`-a.e. constant, `tiltedKl μ₀ f lam` is strictly positive whenever
well-defined. -/
theorem tiltedKl_pos {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a) {lam : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    0 < tiltedKl μ₀ f lam :=
  InformationTheory.tiltedKl_pos hnc hlam h_exp hf_tilt

/-- Derivative-free strict antitonicity of `tiltedKl`: for `0 < lam₁ < lam₂` with `f` not
`μ₀`-a.e. constant, `tiltedKl μ₀ f lam₂ < tiltedKl μ₀ f lam₁`. -/
theorem tiltedKl_lt_of_lt {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (h_exp₁ : Integrable (fun x ↦ Real.exp (f x / lam₁)) μ₀)
    (hf_tilt₁ : Integrable f (μ₀.tilted (fun x ↦ f x / lam₁)))
    (h_exp₂ : Integrable (fun x ↦ Real.exp (f x / lam₂)) μ₀)
    (hf_tilt₂ : Integrable f (μ₀.tilted (fun x ↦ f x / lam₂))) :
    tiltedKl μ₀ f lam₂ < tiltedKl μ₀ f lam₁ :=
  InformationTheory.tiltedKl_lt_of_lt hnc hlam₁ hlt h_exp₁ hf_tilt₁ h_exp₂ hf_tilt₂

/-- Continuity of `tiltedKl μ₀ f` on `Set.Ioi lam₀` whenever `exp (f / lam₀)` is `μ₀`-integrable.
-/
theorem continuousOn_tiltedKl {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    ContinuousOn (tiltedKl μ₀ f) (Set.Ioi lam₀) :=
  InformationTheory.continuousOn_tiltedKl hf_meas hf_nonneg hlam₀ h_exp₀

/-- `tiltedKl μ₀ f lam → 0` as `lam → ∞` whenever `exp (f / lam₀)` is `μ₀`-integrable. -/
theorem tendsto_tiltedKl_atTop {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Tendsto (tiltedKl μ₀ f) atTop (𝓝 0) :=
  InformationTheory.tendsto_tiltedKl_atTop hf_meas hf_nonneg hlam₀ h_exp₀

/-- Existence and global uniqueness of the Lagrange multiplier `lam > 0` solving
`klDiv (μ₀.tilted (f / lam)) μ₀ = ENNReal.ofReal c` for every `c ∈ (0, tiltedKl μ₀ f (2 * lam₀))`.
-/
theorem existsUnique_tiltedKl_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 (tiltedKl μ₀ f (2 * lam₀))) :
    ∃! lam : ℝ, 0 < lam ∧
      Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ ∧
      Integrable f (μ₀.tilted (fun x ↦ f x / lam)) ∧
      klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀ = ENNReal.ofReal c :=
  InformationTheory.existsUnique_tiltedKl_eq hf_meas hf_nonneg hnc hlam₀ h_exp₀ hc

end Papers.arxiv_2210_16802
