module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Optimal Transport Distributional Regression Model, Estimators, and Regularity Conditions

Core definitions for the 1-dimensional optimal transport distribution-on-distribution regression
model on a closed real interval $[a, b]$, including:
- The regressor Wasserstein space $\mathcal{W}_2([a, b])$ (`RegressorSpace`) and response space
  $\mathcal{W}_2(\mathbb{R})$ (`ResponseSpace`).
- The linear average regressor measure $Q(A) = \int \mu(A)\,\mathrm{d}P_M(\mu)$
  (`avgRegressorMeasure`).
- The parameter set $\mathcal{T}$ of monotone transport maps $T : [a, b] \to [a, b]$ with finite
  nonnegative derivative $0 \le T'(x) < \infty$ within $[a, b]$ $Q$-almost everywhere
  (`optimalTransportMapSet`).
- Pushforward actions on $\mathcal{W}_2([a, b])$ (`pushforwardRegressor`,
  `pushforwardWasserstein`) and the Fréchet least-squares objective
  $M_N(T) = \frac{1}{2N}\sum_{i=1}^N d_{\mathcal{W}_2}(T\#\mu_i, \nu_i)^2$
  (`frechetLeastSquaresObj`).
- The domain, error-map, and regression-map regularity conditions (`AssumptionDomains`,
  `AssumptionNoise`, `AssumptionMaps`, `OTRegressionLaw`) and minimax risks (`otMinimaxRiskL2`,
  `otMinimaxRiskL2Sq`).

## Main declarations

- `avgRegressorMeasure`, `isProbabilityMeasure_avgRegressorMeasure`: average regressor law $Q$.
- `optimalTransportMapSet`, `mem_optimalTransportMapSet_iff`: parameter class $\mathcal{T}$.
- `pushforwardRegressor`, `pushforwardWasserstein`, `frechetLeastSquaresObj`,
  `IsFrechetLSEstimator`: Wasserstein pushforwards and Fréchet least-squares criterion.
- `AssumptionDomains`, `AssumptionNoise`, `AssumptionMaps`, `OTRegressionLaw`:
  regularity assumptions on the domain, i.i.d. noise maps, and true regression map.
- `otMinimaxRiskL2`, `otMinimaxRiskL2Sq`: $L^2(Q)$ and squared-$L^2(Q)$ minimax risks.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`):
- Section 1: `avgRegressorMeasure`,
  `optimalTransportMapSet`, `pushforwardWasserstein`, `frechetLeastSquaresObj`,
  `IsFrechetLSEstimator`.
- Section 2: `AssumptionDomains`,
  `AssumptionNoise`, `AssumptionMaps`.
- Section 3: `otMinimaxRiskL2`, `otMinimaxRiskL2Sq`.

## Formalization notes

See `Papers/arxiv_2206_01447/README.md` (`## Formalization Notes`) for statement notes on the
risk exponent and model-supremum formulation in Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

/-! ### 1. Regressor and Response Wasserstein Spaces and Average Measure $Q$ -/

section ModelDefs

variable {a b : ℝ}

/-- The closed interval $\Omega = [a, b] \subseteq \mathbb{R}$ serving as the regressor domain. -/
abbrev DomainInterval (a b : ℝ) : Type := Set.Icc a b

/-- The $2$-Wasserstein space $\mathcal{W}_2([a, b])$ of regressor probability distributions. -/
abbrev RegressorSpace (a b : ℝ) : Type := TauCeti.WassersteinSpace 2 (DomainInterval a b)

/-- The $2$-Wasserstein space $\mathcal{W}_2(\mathbb{R})$ of response probability distributions. -/
abbrev ResponseSpace : Type := TauCeti.WassersteinSpace 2 ℝ

/-- The linear average measure $Q(A) = \int_{\mathcal{W}_2([a,b])} \mu(A)\,\mathrm{d}P_M(\mu)$
induced by a regressor distribution $P_M$ on $\mathcal{W}_2([a, b])$. -/
@[expose]
def avgRegressorMeasure (P_M : Measure (RegressorSpace a b)) : Measure (DomainInterval a b) :=
  Measure.ofMeasurable
    (fun A _ ↦ ∫⁻ μ : RegressorSpace a b,
      ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) A ∂P_M)
    (by simp)
    (fun f hf hdisj ↦ by
      simp_rw [measure_iUnion hdisj hf]
      refine lintegral_tsum fun i ↦ ?_
      have hm : Measurable fun μ : RegressorSpace a b ↦
          ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) (f i) :=
        (Measure.measurable_coe (hf i)).comp
          (measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)
      exact hm.aemeasurable)

/-- Evaluation of `avgRegressorMeasure P_M` on any measurable set `A`. -/
@[simp, grind =]
theorem avgRegressorMeasure_apply (P_M : Measure (RegressorSpace a b))
    {A : Set (DomainInterval a b)} (hA : MeasurableSet A) :
    avgRegressorMeasure P_M A =
      ∫⁻ μ : RegressorSpace a b,
        ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) A ∂P_M :=
  Measure.ofMeasurable_apply A hA

/-- If $P_M$ is a probability measure on $\mathcal{W}_2([a, b])$, then the average measure $Q$ is
a probability measure on $[a, b]$. -/
scoped instance isProbabilityMeasure_avgRegressorMeasure (P_M : Measure (RegressorSpace a b))
    [IsProbabilityMeasure P_M] : IsProbabilityMeasure (avgRegressorMeasure P_M) :=
  ⟨by
    have huniv : MeasurableSet (Set.univ : Set (DomainInterval a b)) := MeasurableSet.univ
    rw [avgRegressorMeasure_apply P_M huniv]
    simp⟩

/-- Real-valued extension of a function $T : [a, b] \to [a, b]$ by clamping its argument to
$[a, b]$ when $a \le b$, and defaulting to $0$ when $b < a$. -/
@[expose] def extendIntervalMap (T : DomainInterval a b → DomainInterval a b) (x : ℝ) : ℝ :=
  if hab : a ≤ b then
    (T ⟨max a (min b x), ⟨le_max_left a _, max_le hab (min_le_left b x)⟩⟩ : ℝ)
  else 0

/-- Definitional expansion of `extendIntervalMap`. -/
theorem extendIntervalMap_def (T : DomainInterval a b → DomainInterval a b) (x : ℝ) :
    extendIntervalMap T x =
      if hab : a ≤ b then
        (T ⟨max a (min b x), ⟨le_max_left a _, max_le hab (min_le_left b x)⟩⟩ : ℝ)
      else 0 :=
  rfl

/-- On $[a, b]$, `extendIntervalMap T` agrees pointwise with `T`. -/
@[simp, grind =]
theorem extendIntervalMap_coe (T : DomainInterval a b → DomainInterval a b)
    (x : DomainInterval a b) :
    extendIntervalMap T (x : ℝ) = (T x : ℝ) := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  simp only [extendIntervalMap, hab, ↓reduceDIte]
  congr 1
  ext
  simp [min_eq_right x.2.2, max_eq_right x.2.1]

/-- The parameter set $\mathcal{T}$ of optimal transport maps $T : [a, b] \to [a, b]$, consisting
of non-decreasing maps whose real-valued extension is differentiable within $[a, b]$ with
nonnegative derivative within $[a, b]$ $Q$-almost everywhere. -/
@[expose] def optimalTransportMapSet (a b : ℝ) (Q : Measure (DomainInterval a b)) :
    Set (DomainInterval a b → DomainInterval a b) :=
  {T | Monotone T ∧ ∀ᵐ (x : DomainInterval a b) ∂Q,
    DifferentiableWithinAt ℝ (extendIntervalMap T) (Set.Icc a b) (x : ℝ) ∧
      0 ≤ derivWithin (extendIntervalMap T) (Set.Icc a b) (x : ℝ)}

/-- Membership characterization for `optimalTransportMapSet` using differentiability and
nonnegativity of the derivative within $[a, b]$ $Q$-almost everywhere. -/
@[grind =]
theorem mem_optimalTransportMapSet_iff {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} :
    T ∈ optimalTransportMapSet a b Q ↔
      Monotone T ∧ ∀ᵐ (x : DomainInterval a b) ∂Q,
        DifferentiableWithinAt ℝ (extendIntervalMap T) (Set.Icc a b) (x : ℝ) ∧
          0 ≤ derivWithin (extendIntervalMap T) (Set.Icc a b) (x : ℝ) :=
  Iff.rfl

example : (id : DomainInterval 0 1 → DomainInterval 0 1) ∈
    optimalTransportMapSet 0 1 (Measure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∧
    (id : DomainInterval 0 1 → DomainInterval 0 1) ∈
      optimalTransportMapSet 0 1 (Measure.dirac ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
  have hid : ∀ Q : Measure (DomainInterval 0 1),
      (id : DomainInterval 0 1 → DomainInterval 0 1) ∈ optimalTransportMapSet 0 1 Q := fun Q ↦ by
    refine ⟨monotone_id, Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hderiv : HasDerivWithinAt
        (extendIntervalMap (id : DomainInterval 0 1 → DomainInterval 0 1))
        1 (Set.Icc (0 : ℝ) 1) (x : ℝ) := by
      refine (hasDerivWithinAt_id (x : ℝ) (Set.Icc (0 : ℝ) 1)).congr ?_ ?_
      · intro y hy
        simp [extendIntervalMap, zero_le_one, min_eq_right hy.2, max_eq_right hy.1]
      · simp [extendIntervalMap_coe]
    refine ⟨hderiv.differentiableWithinAt, ?_⟩
    rw [hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one _ x.2)]
    exact zero_le_one
  exact ⟨hid _, hid _⟩

/-- Every map in `optimalTransportMapSet` is measurable. -/
theorem measurable_of_mem_optimalTransportMapSet {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q) :
    Measurable T :=
  hT.1.measurable

/-- Every monotone map on $[a, b]$ has a measurable real-valued extension. -/
theorem measurable_extendIntervalMap_of_monotone
    {T : DomainInterval a b → DomainInterval a b} (hT : Monotone T) :
    Measurable (extendIntervalMap T) := by
  by_cases hab : a ≤ b
  · have hclamp : Measurable fun x : ℝ ↦
        (⟨max a (min b x), ⟨le_max_left a _, max_le hab (min_le_left b x)⟩⟩ : DomainInterval a b) :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _ |>.measurable
    have hfun : extendIntervalMap T = fun x ↦ (T ⟨max a (min b x),
        ⟨le_max_left a _, max_le hab (min_le_left b x)⟩⟩ : ℝ) := by
      ext x; simp [extendIntervalMap, hab]
    rw [hfun]
    exact continuous_subtype_val.measurable.comp (hT.measurable.comp hclamp)
  · have hfun : extendIntervalMap T = fun _ ↦ (0 : ℝ) := by
      ext x; simp [extendIntervalMap, hab]
    rw [hfun]
    exact measurable_const

/-! ### 2. Pushforward on $\mathcal{W}_2$ and Fréchet Least-Squares Functional -/

/-- Any bounded measurable map $f : [a, b] \to \mathbb{R}$ sends a probability measure on $[a, b]$
to a measure in $\mathcal{W}_2(\mathbb{R})$. -/
@[expose] def pushforwardBoundedToResponse (f : DomainInterval a b → ℝ) (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x y : DomainInterval a b, |f x - f y| ≤ C)
    (μ : RegressorSpace a b) : ResponseSpace :=
  TauCeti.WassersteinSpace.mk
    (((μ : ProbabilityMeasure (DomainInterval a b)) :
        Measure (DomainInterval a b)).map f |>.toProbabilityMeasure)
    (by
      rcases isEmpty_or_nonempty (DomainInterval a b) with hemp | ⟨⟨x₀⟩⟩
      · exact False.elim ((TauCeti.WassersteinSpace.isEmpty_of_isEmpty (p := 2)
          (X := DomainInterval a b)).false μ)
      · have haes : AEStronglyMeasurable (fun y : ℝ ↦ edist (f x₀) y)
            (((μ : ProbabilityMeasure (DomainInterval a b)) :
              Measure (DomainInterval a b)).map f) :=
          (continuous_const.edist continuous_id).aestronglyMeasurable
        refine (TauCeti.hasFiniteMoment_iff_memLp_edist haes).mpr ?_
        have h1 : eLpNorm (fun y : ℝ ↦ edist (f x₀) y) 2
            (((μ : ProbabilityMeasure (DomainInterval a b)) :
              Measure (DomainInterval a b)).map f) =
            eLpNorm (fun x : DomainInterval a b ↦ edist (f x₀) (f x)) 2
              ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          eLpNorm_map_measure (continuous_const.edist continuous_id).aestronglyMeasurable
            hf.aemeasurable
        have haes1 : AEStronglyMeasurable (fun x : DomainInterval a b ↦ edist (f x₀) (f x))
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          (continuous_const.edist continuous_id).aestronglyMeasurable.comp_measurable hf
        have haes_real : AEStronglyMeasurable (fun x : DomainInterval a b ↦ dist (f x₀) (f x))
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          (continuous_const.dist continuous_id).aestronglyMeasurable.comp_measurable hf
        have hnorm_eq : eLpNorm (fun x : DomainInterval a b ↦ edist (f x₀) (f x)) 2
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) =
            eLpNorm (fun x : DomainInterval a b ↦ dist (f x₀) (f x)) 2
              ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          eLpNorm_congr_eNorm_ae haes1 haes_real (Filter.Eventually.of_forall fun x ↦ by
            simp [edist_dist, Real.eNorm_eq_ofReal_abs])
        have h2 : eLpNorm (fun x : DomainInterval a b ↦ dist (f x₀) (f x)) 2
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) ≤
            ENNReal.ofReal (max C 0) :=
          (eLpNorm_le_of_ae_bound haes_real (C := max C 0)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg dist_nonneg, Real.dist_eq]
              exact (hbdd x₀ x).trans (le_max_left C 0))).trans (by simp)
        exact ((h1.trans hnorm_eq).trans_le h2).trans_lt ENNReal.ofReal_lt_top)

/-- Pushforward $T \# \mu \in \mathcal{W}_2([a, b])$ of a regressor distribution
$\mu \in \mathcal{W}_2([a, b])$ along a map $T : [a, b] \to [a, b]$ in
`optimalTransportMapSet`. -/
@[expose] def pushforwardRegressor {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (μ : RegressorSpace a b) : RegressorSpace a b :=
  TauCeti.WassersteinSpace.mk
    (((μ : ProbabilityMeasure (DomainInterval a b)) :
        Measure (DomainInterval a b)).map T |>.toProbabilityMeasure)
    (by
      rcases isEmpty_or_nonempty (DomainInterval a b) with _ | hne
      · exact False.elim ((TauCeti.WassersteinSpace.isEmpty_of_isEmpty (p := 2)
          (X := DomainInterval a b)).false μ)
      · obtain ⟨x₀⟩ := hne
        have hT_meas : Measurable T := measurable_of_mem_optimalTransportMapSet hT
        have haes : AEStronglyMeasurable (fun y : DomainInterval a b ↦ edist (T x₀) y)
            (((μ : ProbabilityMeasure (DomainInterval a b)) :
              Measure (DomainInterval a b)).map T) :=
          (continuous_const.edist continuous_id).aestronglyMeasurable
        refine (TauCeti.hasFiniteMoment_iff_memLp_edist haes).mpr ?_
        have h1 : eLpNorm (fun y : DomainInterval a b ↦ edist (T x₀) y) 2
            (((μ : ProbabilityMeasure (DomainInterval a b)) :
              Measure (DomainInterval a b)).map T) =
            eLpNorm (fun x : DomainInterval a b ↦ edist (T x₀) (T x)) 2
              ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          eLpNorm_map_measure (continuous_const.edist continuous_id).aestronglyMeasurable
            hT_meas.aemeasurable
        have haes1 : AEStronglyMeasurable
            (fun x : DomainInterval a b ↦ edist (T x₀) (T x))
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          (continuous_const.edist continuous_id).aestronglyMeasurable.comp_measurable hT_meas
        have haes_real : AEStronglyMeasurable
            (fun x : DomainInterval a b ↦ dist (T x₀) (T x))
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          (continuous_const.dist continuous_id).aestronglyMeasurable.comp_measurable hT_meas
        have hnorm_eq : eLpNorm (fun x : DomainInterval a b ↦ edist (T x₀) (T x)) 2
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) =
            eLpNorm (fun x : DomainInterval a b ↦ dist (T x₀) (T x)) 2
              ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) :=
          eLpNorm_congr_eNorm_ae haes1 haes_real (Filter.Eventually.of_forall fun x ↦ by
            simp [edist_dist, Real.eNorm_eq_ofReal_abs])
        have h2 : eLpNorm (fun x : DomainInterval a b ↦ dist (T x₀) (T x)) 2
            ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)) ≤
            ENNReal.ofReal (max (b - a) 0) :=
          (eLpNorm_le_of_ae_bound haes_real (C := max (b - a) 0)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq, abs_le]
              have hx1 : a ≤ (T x₀ : ℝ) := (T x₀).2.1
              have hx2 : (T x₀ : ℝ) ≤ b := (T x₀).2.2
              have hy1 : a ≤ (T x : ℝ) := (T x).2.1
              have hy2 : (T x : ℝ) ≤ b := (T x).2.2
              have hle : b - a ≤ max (b - a) 0 := le_max_left _ _
              exact ⟨by linarith, by linarith⟩)).trans (by simp)
        exact ((h1.trans hnorm_eq).trans_le h2).trans_lt ENNReal.ofReal_lt_top)

/-- Pushforward $T \# \mu \in \mathcal{W}_2(\mathbb{R})$ of a regressor distribution
$\mu \in \mathcal{W}_2([a, b])$ along a map $T : [a, b] \to [a, b]$ in
`optimalTransportMapSet`. -/
@[expose] def pushforwardWasserstein {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (μ : RegressorSpace a b) : ResponseSpace :=
  pushforwardBoundedToResponse (fun x ↦ (T x : ℝ))
    (continuous_subtype_val.measurable.comp (measurable_of_mem_optimalTransportMapSet hT))
    (C := b - a)
    (fun x y ↦ by
      have hx1 : a ≤ (T x : ℝ) := (T x).2.1
      have hx2 : (T x : ℝ) ≤ b := (T x).2.2
      have hy1 : a ≤ (T y : ℝ) := (T y).2.1
      have hy2 : (T y : ℝ) ≤ b := (T y).2.2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩)
    μ

/-- Pushforward of $\mu \in \mathcal{W}_2([a, b])$ by a monotone error map
$T_\epsilon : [a, b] \to \mathbb{R}$. -/
@[expose] def pushforwardMonotoneError {T_eps : DomainInterval a b → ℝ} (hmono : Monotone T_eps)
    (μ : RegressorSpace a b) : ResponseSpace :=
  pushforwardBoundedToResponse T_eps hmono.measurable
    (C := if hab : a ≤ b then T_eps ⟨b, right_mem_Icc.mpr hab⟩ -
      T_eps ⟨a, left_mem_Icc.mpr hab⟩ else 0)
    (fun x y ↦ by
      have hab : a ≤ b := x.2.1.trans x.2.2
      simp only [hab, ↓reduceDIte, abs_le]
      have hxa : T_eps ⟨a, left_mem_Icc.mpr hab⟩ ≤ T_eps x := hmono x.2.1
      have hxb : T_eps x ≤ T_eps ⟨b, right_mem_Icc.mpr hab⟩ := hmono x.2.2
      have hya : T_eps ⟨a, left_mem_Icc.mpr hab⟩ ≤ T_eps y := hmono y.2.1
      have hyb : T_eps y ≤ T_eps ⟨b, right_mem_Icc.mpr hab⟩ := hmono y.2.2
      exact ⟨by linarith, by linarith⟩)
    μ

/-- The underlying measure of `pushforwardRegressor hT μ` is the pushforward of $\mu$ by `T`. -/
@[simp, grind =]
theorem coe_pushforwardRegressor {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (μ : RegressorSpace a b) :
    ((pushforwardRegressor hT μ : ProbabilityMeasure (DomainInterval a b)) :
        Measure (DomainInterval a b)) =
      ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)).map T := by
  simp [pushforwardRegressor]

/-- The pushforward map $\mu \mapsto T \# \mu$ is measurable on $\mathcal{W}_2([a, b])$ for any
$T \in \mathcal{T}$. -/
theorem measurable_pushforwardRegressor {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q) :
    Measurable (pushforwardRegressor hT : RegressorSpace a b → RegressorSpace a b) := by
  refine TauCeti.WassersteinSpace.measurable_mk ?_ _
  refine ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun C hC ↦ ?_
  have hT_meas : Measurable T := measurable_of_mem_optimalTransportMapSet hT
  simp_rw [Measure.coe_toProbabilityMeasure, Measure.map_apply hT_meas hC]
  exact (Measure.measurable_coe (hT_meas hC)).comp
    (measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)

/-- The underlying measure of `pushforwardWasserstein hT μ` is the pushforward of $\mu$ by
$x \mapsto (T x : \mathbb{R})$. -/
@[simp, grind =]
theorem coe_pushforwardWasserstein {Q : Measure (DomainInterval a b)}
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q)
    (μ : RegressorSpace a b) :
    ((pushforwardWasserstein hT μ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)).map
        fun x ↦ (T x : ℝ) := by
  simp [pushforwardWasserstein, pushforwardBoundedToResponse]

/-- The underlying measure of `pushforwardMonotoneError hmono μ` is the pushforward of $\mu$
by `T_eps`. -/
@[simp, grind =]
theorem coe_pushforwardMonotoneError {T_eps : DomainInterval a b → ℝ} (hmono : Monotone T_eps)
    (μ : RegressorSpace a b) :
    ((pushforwardMonotoneError hmono μ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b)).map T_eps := by
  simp [pushforwardMonotoneError, pushforwardBoundedToResponse]

/-- The empirical Fréchet least-squares objective
$M_N(T) = \frac{1}{2N} \sum_{i=1}^N d_{\mathcal{W}_2}(T \# \mu_i, \nu_i)^2$. -/
@[expose] def frechetLeastSquaresObj {N : ℕ} {Q : Measure (DomainInterval a b)}
    (μ : Fin N → RegressorSpace a b) (ν : Fin N → ResponseSpace)
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, dist (pushforwardWasserstein hT (μ i)) (ν i) ^ 2

/-- Definitional expansion of `frechetLeastSquaresObj`. -/
theorem frechetLeastSquaresObj_def {N : ℕ} {Q : Measure (DomainInterval a b)}
    (μ : Fin N → RegressorSpace a b) (ν : Fin N → ResponseSpace)
    {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q) :
    frechetLeastSquaresObj μ ν hT =
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, dist (pushforwardWasserstein hT (μ i)) (ν i) ^ 2 :=
  rfl

/-- Predicate asserting that $\hat{T}_N \in \mathcal{T}$ minimizes the Fréchet least-squares
objective $M_N(T)$ over all $T \in \mathcal{T}$. -/
@[expose] def IsFrechetLSEstimator {N : ℕ} {Q : Measure (DomainInterval a b)}
    (μ : Fin N → RegressorSpace a b) (ν : Fin N → ResponseSpace)
    (T_hat : DomainInterval a b → DomainInterval a b) : Prop :=
  ∃ h_hat : T_hat ∈ optimalTransportMapSet a b Q,
    ∀ {T : DomainInterval a b → DomainInterval a b} (hT : T ∈ optimalTransportMapSet a b Q),
      frechetLeastSquaresObj μ ν h_hat ≤ frechetLeastSquaresObj μ ν hT

/-! ### 3. Regularity Conditions (Section 2) and Minimax Risks -/

/-- **Domain regularity condition**: $\Omega = [a, b]$ is a nonempty closed
interval ($a \le b$), and the sample pairs $\{(\mu_i, \nu_i)\}_{i=1}^N$ are i.i.d. draws from a
probability measure $P$ on $\mathcal{W}_2([a, b]) \times \mathcal{W}_2(\mathbb{R})$. -/
structure AssumptionDomains (a b : ℝ) (N : ℕ) where
  /-- Left-to-right ordering ensuring $[a, b]$ is nonempty. -/
  hab : a ≤ b
  /-- Joint law $P$ of a single regressor-response pair $(\mu, \nu)$. -/
  pairLaw : Measure (RegressorSpace a b × ResponseSpace)
  /-- $P$ is a probability measure. -/
  isProb_pairLaw : IsProbabilityMeasure pairLaw
  /-- Joint law of the $N$ sample pairs $\{(\mu_i, \nu_i)\}_{i=1}^N$. -/
  sampleLaw : Measure (Fin N → RegressorSpace a b × ResponseSpace)
  /-- The sample pairs are i.i.d. draws from `pairLaw`. -/
  sampleLaw_eq : sampleLaw = Measure.pi fun _ : Fin N ↦ pairLaw

/-- **Noise regularity condition**: the error maps
$T_{\epsilon_1}, \dots, T_{\epsilon_N} : [a, b] \to \mathbb{R}$ are i.i.d. non-decreasing random
maps under a probability space $(\Omega_0, \mathbb{P}_0)$ satisfying
$\mathbb{E}[T_{\epsilon_i}(x)] = x$ for Lebesgue-almost every $x \in [a, b]$. -/
structure AssumptionNoise (a b : ℝ) (N : ℕ) (Ω₀ : Type) [MeasurableSpace Ω₀] where
  /-- Probability measure $\mathbb{P}_0$ governing the random error maps. -/
  prob : Measure Ω₀
  /-- $\mathbb{P}_0$ is a probability measure. -/
  isProb : IsProbabilityMeasure prob
  /-- Random error maps $T_{\epsilon_i}(\omega) : [a, b] \to \mathbb{R}$. -/
  errMap : Fin N → Ω₀ → DomainInterval a b → ℝ
  /-- Each realization $T_{\epsilon_i}(\omega)$ is non-decreasing (`Monotone`). -/
  mono : ∀ i ω, Monotone (errMap i ω)
  /-- Joint measurability of $(\omega, x) \mapsto T_{\epsilon_i}(\omega)(x)$ for every $i$. -/
  measurable_uncurry : ∀ i, Measurable (Function.uncurry (errMap i))
  /-- Mutual independence of the random error maps $T_{\epsilon_i}$ across $i \in \mathrm{Fin}\,N$
  with respect to the canonical product measurable space on $[a, b] \to \mathbb{R}$. -/
  indep : ProbabilityTheory.iIndepFun (fun i ω ↦ errMap i ω) prob
  /-- Identically distributed random error maps $T_{\epsilon_i}$ across $i \in \mathrm{Fin}\,N$. -/
  identDistrib : ∀ i j,
    Measure.map (fun ω ↦ errMap i ω) prob = Measure.map (fun ω ↦ errMap j ω) prob
  /-- Unbiasedness $\mathbb{E}[T_{\epsilon_i}(x)] = x$ for almost every $x \in [a, b]$. -/
  unbiased : ∀ i, ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
    ∀ hx : x ∈ Set.Icc a b, (∫ ω, errMap i ω ⟨x, hx⟩ ∂prob) = x

/-- Pointwise measurability in $\omega$ of `errMap i ω x` for every $i$ and $x \in [a, b]$. -/
theorem AssumptionNoise.measurable_eval {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (h : AssumptionNoise a b N Ω₀) (i : Fin N) (x : DomainInterval a b) :
    Measurable (fun ω ↦ h.errMap i ω x) :=
  (h.measurable_uncurry i).comp (measurable_id.prodMk measurable_const)

/-- Measurability of the random error map $\omega \mapsto T_{\epsilon_i}(\omega)$ into the
product measurable space on $[a, b] \to \mathbb{R}$. -/
theorem AssumptionNoise.measurable_errMap {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (h : AssumptionNoise a b N Ω₀) (i : Fin N) :
    Measurable (fun ω ↦ h.errMap i ω) :=
  measurable_pi_iff.mpr fun x ↦ h.measurable_eval i x

/-- Pointwise independence of $T_{\epsilon_i}(x)$ across $i \in \mathrm{Fin}\,N$ at any fixed
$x \in [a, b]$. -/
theorem AssumptionNoise.indep_eval {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (h : AssumptionNoise a b N Ω₀) (x : DomainInterval a b) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ h.errMap i ω x) h.prob :=
  h.indep.comp (fun _ f ↦ f x) fun _ ↦ measurable_pi_apply x

/-- Pointwise identical marginal distribution of $T_{\epsilon_i}(x)$ across
$i \in \mathrm{Fin}\,N$ at any fixed $x \in [a, b]$. -/
theorem AssumptionNoise.identDistrib_eval {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (h : AssumptionNoise a b N Ω₀) (i j : Fin N) (x : DomainInterval a b) :
    Measure.map (fun ω ↦ h.errMap i ω x) h.prob =
      Measure.map (fun ω ↦ h.errMap j ω x) h.prob := by
  have hcomp : ∀ k, (fun ω ↦ h.errMap k ω x) =
      (fun f : DomainInterval a b → ℝ ↦ f x) ∘ (fun ω ↦ h.errMap k ω) := fun _ ↦ rfl
  rw [hcomp i, hcomp j,
    ← Measure.map_map (measurable_pi_apply x) (h.measurable_errMap i),
    ← Measure.map_map (measurable_pi_apply x) (h.measurable_errMap j),
    h.identDistrib i j]

/-- Joint measurability of $(\omega, \mu) \mapsto T_{\epsilon_i}(\omega) \# \mu$ from
$\Omega_0 \times \mathcal{W}_2([a, b])$ to $\mathcal{W}_2(\mathbb{R})$. -/
theorem AssumptionNoise.measurable_pushforwardMonotoneError {N : ℕ} {Ω₀ : Type}
    [MeasurableSpace Ω₀] (h : AssumptionNoise a b N Ω₀) (i : Fin N) :
    Measurable fun p : Ω₀ × RegressorSpace a b ↦
      pushforwardMonotoneError (h.mono i p.1) p.2 := by
  refine TauCeti.WassersteinSpace.measurable_mk ?_ _
  refine ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun C hC ↦ ?_
  let κ : Kernel (Ω₀ × RegressorSpace a b) (DomainInterval a b) :=
    { toFun := fun p ↦
        ((p.2 : ProbabilityMeasure (DomainInterval a b)) : Measure (DomainInterval a b))
      measurable' := measurable_subtype_coe.comp
        (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp measurable_snd) }
  have : IsMarkovKernel κ := ⟨fun p ↦
    inferInstanceAs (IsProbabilityMeasure ((p.2 : ProbabilityMeasure (DomainInterval a b)) :
      Measure (DomainInterval a b)))⟩
  have heq : (fun p : Ω₀ × RegressorSpace a b ↦
      ((((p.2 : ProbabilityMeasure (DomainInterval a b)) :
        Measure (DomainInterval a b)).map (h.errMap i p.1) |>.toProbabilityMeasure :
        ProbabilityMeasure ℝ) : Measure ℝ) C) =
      fun p : Ω₀ × RegressorSpace a b ↦
        ∫⁻ x : DomainInterval a b, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h.errMap i p.1 x) ∂(κ p) := by
    funext p
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply (h.mono i p.1).measurable hC,
      ← lintegral_indicator_one ((h.mono i p.1).measurable hC)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : h.errMap i p.1 x ∈ C <;> simp [hx]
  rw [heq]
  have hf : Measurable fun q : (Ω₀ × RegressorSpace a b) × DomainInterval a b ↦
      C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h.errMap i q.1.1 q.2) :=
    (measurable_const.indicator hC).comp
      ((h.measurable_uncurry i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hf.lintegral_kernel_prod_right'

/-- **Regression-map regularity condition**: $T_0 \in \mathcal{T}$ is a
deterministic element of the optimal transport map class $\mathcal{T}$ associated with $Q$. -/
@[expose] def AssumptionMaps (a b : ℝ) (Q : Measure (DomainInterval a b))
    (T₀ : DomainInterval a b → DomainInterval a b) : Prop :=
  T₀ ∈ optimalTransportMapSet a b Q

/-- An optimal transport regression probability law family on $[a, b]$ with sample size $N$:
consists of a regressor distribution $P_M$ on $\mathcal{W}_2([a, b])$, an error-map process
satisfying `AssumptionNoise`, domain regularity `AssumptionDomains` for each $T_0 \in \mathcal{T}$,
and the Model (1) coupling $\nu_i = T_{\epsilon_i}\#(T_0\#\mu_i)$ linking `sampleLaw` to
`regressorLaw` and `noise`. -/
structure OTRegressionLaw (a b : ℝ) (N : ℕ) where
  /-- Nonemptiness of the closed interval $[a, b]$. -/
  hab : a ≤ b
  /-- Marginal law $P_M$ of the regressor distribution $\mu$. -/
  regressorLaw : Measure (RegressorSpace a b)
  /-- $P_M$ is a probability measure. -/
  isProb_regressorLaw : IsProbabilityMeasure regressorLaw
  /-- Underlying probability space for the noise maps. -/
  Ω₀ : Type
  /-- Measurable space structure on `Ω₀`. -/
  instMeas_Ω₀ : MeasurableSpace Ω₀
  /-- Error-map process satisfying `AssumptionNoise`. -/
  noise : @AssumptionNoise a b N Ω₀ instMeas_Ω₀
  /-- Domain regularity structure for each true regression map $T_0 \in \mathcal{T}$. -/
  domains :
    optimalTransportMapSet a b (avgRegressorMeasure regressorLaw) → AssumptionDomains a b N
  /-- Model (1) coupling linking `(domains T₀).sampleLaw` to `regressorLaw` and `noise`. -/
  sampleLaw_eq : ∀ T₀, (domains T₀).sampleLaw =
    @Measure.map ((Fin N → RegressorSpace a b) × Ω₀)
      (Fin N → RegressorSpace a b × ResponseSpace)
      (@Prod.instMeasurableSpace _ _ _ instMeas_Ω₀) inferInstance
      (fun p i ↦ (p.1 i, pushforwardMonotoneError (noise.mono i p.2)
        (pushforwardRegressor T₀.2 (p.1 i))))
      ((Measure.pi fun _ : Fin N ↦ regressorLaw).prod noise.prob)

/-- The induced $N$-sample law $P_{T_0}^{\otimes N}$ on
$(\mathcal{W}_2([a, b]) \times \mathcal{W}_2(\mathbb{R}))^N$ for $T_0 \in \mathcal{T}$. -/
@[expose] def OTRegressionLaw.sampleLaw {N : ℕ} (M : OTRegressionLaw a b N)
    (T₀ : optimalTransportMapSet a b (avgRegressorMeasure M.regressorLaw)) :
    Measure (Fin N → RegressorSpace a b × ResponseSpace) :=
  (M.domains T₀).sampleLaw

/-- Each `M.sampleLaw T₀` is a probability measure. -/
theorem OTRegressionLaw.isProb_sampleLaw {N : ℕ} (M : OTRegressionLaw a b N)
    (T₀ : optimalTransportMapSet a b (avgRegressorMeasure M.regressorLaw)) :
    IsProbabilityMeasure (M.sampleLaw T₀) := by
  let _ := (M.domains T₀).isProb_pairLaw
  rw [OTRegressionLaw.sampleLaw, (M.domains T₀).sampleLaw_eq]
  infer_instance

/-- Real-valued $L^2(Q)$ distance between two maps $T_1, T_2 : [a, b] \to [a, b]$. -/
@[expose] def l2IntervalDist (Q : Measure (DomainInterval a b))
    (T₁ T₂ : DomainInterval a b → DomainInterval a b) : ℝ :=
  ProbabilityTheory.l2Norm Q (fun x ↦ (T₁ x : ℝ) - (T₂ x : ℝ))

/-- Definitional expansion of `l2IntervalDist`. -/
theorem l2IntervalDist_def (Q : Measure (DomainInterval a b))
    (T₁ T₂ : DomainInterval a b → DomainInterval a b) :
    l2IntervalDist Q T₁ T₂ = √(∫ x, ((T₁ x : ℝ) - (T₂ x : ℝ)) ^ 2 ∂Q) :=
  rfl

/-- Nonnegativity of `l2IntervalDist`. -/
theorem l2IntervalDist_nonneg (Q : Measure (DomainInterval a b))
    (T₁ T₂ : DomainInterval a b → DomainInterval a b) :
    0 ≤ l2IntervalDist Q T₁ T₂ :=
  ProbabilityTheory.l2Norm_nonneg Q _

/-- The $L^2(Q)$ minimax risk for a given optimal transport regression law family:
$\inf_{\hat{T}_N} \sup_{T_0 \in \mathcal{T}} \mathbb{E}_{T_0}[\|\hat{T}_N - T_0\|_{L^2(Q)}]$,
taken over all measurable estimators $\hat{T}_N$ valued in $\mathcal{T}$. -/
@[expose] def otMinimaxRiskL2 {a b : ℝ} {N : ℕ} (M : OTRegressionLaw a b N) : ℝ :=
  let Q := avgRegressorMeasure M.regressorLaw
  let 𝒯 := optimalTransportMapSet a b Q
  sInf {R : ℝ | ∃ (est : (Fin N → RegressorSpace a b × ResponseSpace) →
      DomainInterval a b → DomainInterval a b),
    (∀ sample, est sample ∈ 𝒯) ∧
    (∀ x, Measurable fun sample ↦ est sample x) ∧
    (∀ T₀, Measurable fun sample ↦ l2IntervalDist Q (est sample) T₀) ∧
    R = sSup {E : ℝ | ∃ (T₀ : 𝒯),
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ∂(M.sampleLaw T₀)}}

/-- The squared-$L^2(Q)$ minimax risk for a given optimal transport regression law family:
$\inf_{\hat{T}_N} \sup_{T_0 \in \mathcal{T}} \mathbb{E}_{T_0}[\|\hat{T}_N - T_0\|_{L^2(Q)}^2]$. -/
@[expose] def otMinimaxRiskL2Sq {a b : ℝ} {N : ℕ} (M : OTRegressionLaw a b N) : ℝ :=
  let Q := avgRegressorMeasure M.regressorLaw
  let 𝒯 := optimalTransportMapSet a b Q
  sInf {R : ℝ | ∃ (est : (Fin N → RegressorSpace a b × ResponseSpace) →
      DomainInterval a b → DomainInterval a b),
    (∀ sample, est sample ∈ 𝒯) ∧
    (∀ x, Measurable fun sample ↦ est sample x) ∧
    (∀ T₀, Measurable fun sample ↦ l2IntervalDist Q (est sample) T₀) ∧
    R = sSup {E : ℝ | ∃ (T₀ : 𝒯),
      E = ∫ sample, l2IntervalDist Q (est sample) T₀.1 ^ 2 ∂(M.sampleLaw T₀)}}

end ModelDefs

end Papers.arxiv_2206_01447
