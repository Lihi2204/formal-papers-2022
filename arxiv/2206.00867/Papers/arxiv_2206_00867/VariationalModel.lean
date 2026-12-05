module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v1), https://arxiv.org/abs/2206.00867
Copyright © 2022 Ting Wang, Jaroslaw Knap. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "as-is" without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
Adaptation notice: These Lean 4 modules are an AI-generated mathematical formalization
  adapted and modified from the source preprint.
Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensors.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Probability.Moments.Covariance

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Probability.Moments.SampleMean

/-!
# Stochastic Variational Formulation and the Stochastic Deep-Ritz Method

Formalization of the stochastic variational problem, per-layer activated deep neural network (DNN)
surrogate spaces, probabilistic Deep-Ritz reformulation with soft boundary penalty, relative $L^2$
error metric, and minibatch stochastic gradient descent (SGD) theory from `arXiv:2206.00867v1`.

## Main declarations

- `stochasticVarFunctional`, `paramStochasticVarFunctional`, `scalarStochasticFunctional`,
  `scalarParamStochasticFunctional`, `scalarJetParamFunctional`, `HasUncorrelatedCoords`,
  `hasUncorrelatedCoords_of_iIndepFun`, `stochasticVarFunctional_eq_paramStochasticVarFunctional`,
  `scalarStochasticFunctional_eq_scalarParamStochasticFunctional`, `IsStochasticVarMinimizer`.
- `LayerActivatedChain`, `LayerActivatedChain.HasActivationsFrom`,
  `LayerActivatedChain.HasActivations`, `ofANNChain`, `ofANN`, `scalarLayerAct`,
  `realize_ofANN_mem_dnnRealizationSpace`, `dnnRealizationSpace`, `dnnRealizationSpaceLE`,
  `jointDnnRealizationSpace`, `contDiff_of_mem_jointDnnRealizationSpace`,
  `jointDnnRealizationSpace_ne_univ`, `exists_nonconst_mem_jointDnnRealizationSpace_tanh`.
- `uniformDomainMeasure`, `uniformBoundaryMeasure`, `probabilisticRitzLoss`,
  `probabilisticRitzLoss_uniformDomainMeasure_eq`,
  `isMinOn_probabilisticRitzLoss_uniformDomainMeasure_iff`, `penalizedDeepRitzLoss`,
  `inhomogPenalizedDeepRitzLoss`, `stochasticRelL2Error`, `stochasticRelL2Error_eq_zero_iff`.
- `minibatchGradAvg`, `sgdStep`, `sgdTrajectory`, `integral_minibatchGradAvg_eq`,
  `integral_norm_minibatchGradAvg_sub_sq_eq`, `integral_norm_sgdStep_sub_sq`, `sampleDeepRitzLoss`,
  `gradient_integral_sampleDeepRitzLoss_eq`, `exists_sampleDeepRitzLoss_gradient_commute_finTwo`.

## Source correspondence

From `arXiv:2206.00867v1` (`stochastic_deep_Ritz_final.tex`):
- `\label{sec:model}`, `\label{eqn:stochastic-var-form}`: Section 2.
- `\label{sec:stochastic-deep-Ritz}`, `\label{alg:stochastic-deep-Ritz}`: Section 3.
- Section 4 relative $L^2$ mean error: `stochasticRelL2Error`.

## Source notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter NumericalAnalysis
open scoped ENNReal NNReal Topology RealInnerProductSpace Cardinal

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### General and Parameterized Stochastic Variational Functionals -/

section VectorVariational
variable {d N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (D : Set Euc[d]) (P : Measure Ω) (μZ : Measure Euc[K])
  (I : Euc[d] → Euc[N] → (Euc[d] →L[ℝ] Euc[N]) → ℝ → ℝ)
  (κ : Euc[d] → Ω → ℝ) (u : Euc[d] → Ω → Euc[N])
  (κZ : Euc[d] → Euc[K] → ℝ) (uZ : Euc[d] → Euc[K] → Euc[N])

/-- Vector-valued stochastic variational functional on spatial domain `D` and `(Ω, P)`. -/
noncomputable def stochasticVarFunctional : ℝ :=
  ∫ ω, (∫ x in D, I x (u x ω) (fderiv ℝ (fun y ↦ u y ω) x) (κ x ω)) ∂P
lemma stochasticVarFunctional_def : stochasticVarFunctional D P I κ u =
    ∫ ω, (∫ x in D, I x (u x ω) (fderiv ℝ (fun y ↦ u y ω) x) (κ x ω)) ∂P := rfl
@[simp, grind =] lemma stochasticVarFunctional_zero :
    stochasticVarFunctional D P (fun _ _ _ _ ↦ 0) κ u = 0 := by simp [stochasticVarFunctional_def]
/-- Finite-dimensional noise-parameterized vector-valued stochastic variational functional. -/
noncomputable def paramStochasticVarFunctional : ℝ :=
  ∫ z, (∫ x in D, I x (uZ x z) (fderiv ℝ (fun y ↦ uZ y z) x) (κZ x z)) ∂μZ
lemma paramStochasticVarFunctional_def : paramStochasticVarFunctional D μZ I κZ uZ =
    ∫ z, (∫ x in D, I x (uZ x z) (fderiv ℝ (fun y ↦ uZ y z) x) (κZ x z)) ∂μZ := rfl
/-- `paramStochasticVarFunctional` coincides with `stochasticVarFunctional` on `ℝ^K`. -/
theorem paramStochasticVarFunctional_eq_stochasticVarFunctional :
    paramStochasticVarFunctional D μZ I κZ uZ = stochasticVarFunctional D μZ I κZ uZ := rfl
/-- Variational optimality predicate: `uStar ∈ U` minimizes `stochasticVarFunctional` over `U`. -/
def IsStochasticVarMinimizer (U : Set (Euc[d] → Ω → Euc[N])) (uStar : Euc[d] → Ω → Euc[N]) : Prop :=
  uStar ∈ U ∧ IsMinOn (stochasticVarFunctional D P I κ) U uStar
lemma isStochasticVarMinimizer_def (U : Set (Euc[d] → Ω → Euc[N])) (uStar : Euc[d] → Ω → Euc[N]) :
    IsStochasticVarMinimizer D P I κ U uStar ↔
      uStar ∈ U ∧ IsMinOn (stochasticVarFunctional D P I κ) U uStar := Iff.rfl
@[simp, grind =] lemma isStochasticVarMinimizer_iff
    (U : Set (Euc[d] → Ω → Euc[N])) (uStar : Euc[d] → Ω → Euc[N]) :
    IsStochasticVarMinimizer D P I κ U uStar ↔ uStar ∈ U ∧ ∀ v ∈ U,
      stochasticVarFunctional D P I κ uStar ≤ stochasticVarFunctional D P I κ v := by
  rw [isStochasticVarMinimizer_def, isMinOn_iff]
end VectorVariational

section ScalarVariational
variable {d K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (D : Set Euc[d]) (P : Measure Ω) (μZ : Measure Euc[K])
  (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ) (κ u : Euc[d] → Ω → ℝ)
  (κZ uZ : Euc[d] → Euc[K] → ℝ) (gradUZ : Euc[d] → Euc[K] → Euc[d])

/-- Scalar-valued stochastic variational functional using `gradient (fun y ↦ u y ω) x`. -/
noncomputable def scalarStochasticFunctional : ℝ :=
  ∫ ω, (∫ x in D, I x (u x ω) (gradient (fun y ↦ u y ω) x) (κ x ω)) ∂P
lemma scalarStochasticFunctional_def : scalarStochasticFunctional D P I κ u =
    ∫ ω, (∫ x in D, I x (u x ω) (gradient (fun y ↦ u y ω) x) (κ x ω)) ∂P := rfl
@[simp, grind =] lemma scalarStochasticFunctional_zero :
    scalarStochasticFunctional D P (fun _ _ _ _ ↦ 0) κ u = 0 := by
  simp [scalarStochasticFunctional_def]
/-- Finite-dimensional noise-parameterized scalar stochastic variational functional. -/
noncomputable def scalarParamStochasticFunctional : ℝ :=
  ∫ z, (∫ x in D, I x (uZ x z) (gradient (fun y ↦ uZ y z) x) (κZ x z)) ∂μZ
lemma scalarParamStochasticFunctional_def : scalarParamStochasticFunctional D μZ I κZ uZ =
    ∫ z, (∫ x in D, I x (uZ x z) (gradient (fun y ↦ uZ y z) x) (κZ x z)) ∂μZ := rfl
/-- Jet-based scalar parameterized variational functional accepting explicit spatial value and
gradient fields `(uZ, gradUZ)` for compatibility with weak Sobolev gradients. -/
noncomputable def scalarJetParamFunctional : ℝ :=
  ∫ z, (∫ x in D, I x (uZ x z) (gradUZ x z) (κZ x z)) ∂μZ
lemma scalarJetParamFunctional_def : scalarJetParamFunctional D μZ I κZ uZ gradUZ =
    ∫ z, (∫ x in D, I x (uZ x z) (gradUZ x z) (κZ x z)) ∂μZ := rfl
/-- `scalarParamStochasticFunctional` equals `scalarJetParamFunctional` with classical gradient. -/
theorem scalarParamStochasticFunctional_eq_scalarJetParamFunctional :
    scalarParamStochasticFunctional D μZ I κZ uZ =
      scalarJetParamFunctional D μZ I κZ uZ (fun x z ↦ gradient (fun y ↦ uZ y z) x) := rfl
@[simp, grind =] lemma scalarJetParamFunctional_gradient :
    scalarJetParamFunctional D μZ I κZ uZ (fun x z ↦ gradient (fun y ↦ uZ y z) x) =
      scalarParamStochasticFunctional D μZ I κZ uZ := rfl
/-- Almost-everywhere congruence for `scalarJetParamFunctional`. -/
theorem scalarJetParamFunctional_congr_ae {u₁ u₂ : Euc[d] → Euc[K] → ℝ}
    {g₁ g₂ : Euc[d] → Euc[K] → Euc[d]}
    (hu : ∀ᵐ z ∂μZ, (fun x ↦ u₁ x z) =ᵐ[volume.restrict D] (fun x ↦ u₂ x z))
    (hg : ∀ᵐ z ∂μZ, (fun x ↦ g₁ x z) =ᵐ[volume.restrict D] (fun x ↦ g₂ x z)) :
    scalarJetParamFunctional D μZ I κZ u₁ g₁ = scalarJetParamFunctional D μZ I κZ u₂ g₂ := by
  rw [scalarJetParamFunctional_def, scalarJetParamFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hg] with z huz hgz
  refine integral_congr_ae ?_
  filter_upwards [huz, hgz] with x hux hgx using by rw [hux, hgx]
end ScalarVariational

section NoiseParameterization
variable {d N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate asserting that the coordinates of `Z : Ω → ℝ^K` have pairwise zero covariance. -/
def HasUncorrelatedCoords (Z : Ω → Euc[K]) (P : Measure Ω) : Prop :=
  ∀ i j : Fin K, i ≠ j → covariance (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P = 0
lemma hasUncorrelatedCoords_def (Z : Ω → Euc[K]) (P : Measure Ω) : HasUncorrelatedCoords Z P ↔
    ∀ i j : Fin K, i ≠ j → covariance (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P = 0 := Iff.rfl
@[simp, grind =] lemma hasUncorrelatedCoords_iff (Z : Ω → Euc[K]) (P : Measure Ω) :
    HasUncorrelatedCoords Z P ↔
      ∀ i j : Fin K, i ≠ j → covariance (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P = 0 := Iff.rfl
/-- Pairwise independent square-integrable coordinates satisfy `HasUncorrelatedCoords`. -/
theorem hasUncorrelatedCoords_of_pairwise_indepFun {Z : Ω → Euc[K]} {P : Measure Ω}
    (hIndep : Pairwise fun i j : Fin K ↦ IndepFun (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P)
    (hMem : ∀ i : Fin K, MemLp (fun ω ↦ Z ω i) 2 P) : HasUncorrelatedCoords Z P :=
  fun i j hij ↦ (hIndep hij).covariance_eq_zero (hMem i) (hMem j)
/-- Mutually independent square-integrable coordinates satisfy `HasUncorrelatedCoords`. -/
theorem hasUncorrelatedCoords_of_iIndepFun {Z : Ω → Euc[K]} {P : Measure Ω}
    (hIndep : iIndepFun (fun i ω ↦ Z ω i) P) (hMem : ∀ i : Fin K, MemLp (fun ω ↦ Z ω i) 2 P) :
    HasUncorrelatedCoords Z P :=
  hasUncorrelatedCoords_of_pairwise_indepFun (fun _ _ hij ↦ hIndep.indepFun hij) hMem
/-- Pushforward reduction of `stochasticVarFunctional` to `paramStochasticVarFunctional`. -/
theorem stochasticVarFunctional_eq_paramStochasticVarFunctional (D : Set Euc[d]) (P : Measure Ω)
    (I : Euc[d] → Euc[N] → (Euc[d] →L[ℝ] Euc[N]) → ℝ → ℝ)
    {κ : Euc[d] → Ω → ℝ} {u : Euc[d] → Ω → Euc[N]} {Z : Ω → Euc[K]}
    {κZ : Euc[d] → Euc[K] → ℝ} {uZ : Euc[d] → Euc[K] → Euc[N]} (hZ : AEMeasurable Z P)
    (hMeas : AEStronglyMeasurable
      (fun z ↦ ∫ x in D, I x (uZ x z) (fderiv ℝ (fun y ↦ uZ y z) x) (κZ x z)) (P.map Z))
    (hκ : ∀ x ω, κ x ω = κZ x (Z ω)) (hu : ∀ x ω, u x ω = uZ x (Z ω)) :
    stochasticVarFunctional D P I κ u = paramStochasticVarFunctional D (P.map Z) I κZ uZ := by
  rw [stochasticVarFunctional_def, paramStochasticVarFunctional_def, integral_map hZ hMeas]
  congr 1; ext ω
  have hfun : (fun y ↦ u y ω) = (fun y ↦ uZ y (Z ω)) := funext fun y ↦ hu y ω
  simp_rw [hfun, hu _ ω, hκ _ ω]
/-- Pushforward reduction of `scalarStochasticFunctional` to `scalarParamStochasticFunctional`. -/
theorem scalarStochasticFunctional_eq_scalarParamStochasticFunctional
    (D : Set Euc[d]) (P : Measure Ω) (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ)
    {κ u : Euc[d] → Ω → ℝ} {Z : Ω → Euc[K]} {κZ uZ : Euc[d] → Euc[K] → ℝ} (hZ : AEMeasurable Z P)
    (hMeas : AEStronglyMeasurable
      (fun z ↦ ∫ x in D, I x (uZ x z) (gradient (fun y ↦ uZ y z) x) (κZ x z)) (P.map Z))
    (hκ : ∀ x ω, κ x ω = κZ x (Z ω)) (hu : ∀ x ω, u x ω = uZ x (Z ω)) :
    scalarStochasticFunctional D P I κ u = scalarParamStochasticFunctional D (P.map Z) I κZ uZ := by
  rw [scalarStochasticFunctional_def, scalarParamStochasticFunctional_def, integral_map hZ hMeas]
  congr 1; ext ω
  have hfun : (fun y ↦ u y ω) = (fun y ↦ uZ y (Z ω)) := funext fun y ↦ hu y ω
  simp_rw [hfun, hu _ ω, hκ _ ω]
end NoiseParameterization

/-! ### Per-Layer Activated Fully-Connected Deep Neural Networks -/

section LayerActivatedDNN

/-- Nonempty chain of fully-connected layers `{(T_1, σ_1), ..., (T_L, σ_L)}` pairing each affine
map `T_l : ℝ^{N_{l-1}} → ℝ^{N_l}` with its own activation `σ_l : ℝ^{N_l} → ℝ^{N_l}`. -/
inductive LayerActivatedChain : ℕ → ℕ → Type
  /-- Single layer `(T_1, σ_1)` mapping `Fin m → ℝ` to `Fin n → ℝ`. -/
  | single {m n : ℕ} (layer : NeuralNetwork.AffineLayer m n)
      (act : (Fin n → ℝ) → (Fin n → ℝ)) : LayerActivatedChain m n
  /-- Prepending `(T_1, σ_1)` on `(Fin m → ℝ) → (Fin k → ℝ)` before `tail`. -/
  | cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
      (act : (Fin k → ℝ) → (Fin k → ℝ)) (tail : LayerActivatedChain k n) : LayerActivatedChain m n

namespace LayerActivatedChain
variable {m k n d K : ℕ} (L : NeuralNetwork.AffineLayer m n) (head : NeuralNetwork.AffineLayer m k)
  (σ : (Fin n → ℝ) → (Fin n → ℝ)) (σk : (Fin k → ℝ) → (Fin k → ℝ)) (tail : LayerActivatedChain k n)

/-- Depth `L ≥ 1` of a `LayerActivatedChain`. -/
def depth : {m n : ℕ} → LayerActivatedChain m n → ℕ
  | _, _, single _ _ => 1 | _, _, cons _ _ tail => tail.depth + 1
@[simp, grind =] lemma depth_single : (single L σ).depth = 1 := rfl
@[simp, grind =] lemma depth_cons : (cons head σk tail).depth = tail.depth + 1 := rfl
/-- Every `LayerActivatedChain` has depth at least `1`. -/
theorem one_le_depth (c : LayerActivatedChain m n) : 1 ≤ c.depth := by cases c <;> simp

/-- Maximum post-affine layer width $W = \max_{l=1,\dots,L} N_l$ of a `LayerActivatedChain`. -/
def maxWidth : {m n : ℕ} → LayerActivatedChain m n → ℕ
  | _, n, single _ _ => n | _, _, @cons _ k _ _ _ tail => max k tail.maxWidth
@[simp, grind =] lemma maxWidth_single : (single L σ).maxWidth = n := rfl
@[simp, grind =] lemma maxWidth_cons : (cons head σk tail).maxWidth = max k tail.maxWidth := rfl
/-- The output dimension `n = N_L` is bounded by `c.maxWidth`. -/
theorem outDim_le_maxWidth (c : LayerActivatedChain m n) : n ≤ c.maxWidth := by
  induction c with
  | single _ _ => exact le_rfl
  | cons _ _ _ ih => exact ih.trans (Nat.le_max_right _ _)
/-- A depth-1 `LayerActivatedChain m n` has `maxWidth = n`. -/
theorem maxWidth_eq_outDim_of_depth_eq_one {c : LayerActivatedChain m n} (h : c.depth = 1) :
    c.maxWidth = n := by
  cases c with
  | single _ _ => rfl
  | cons _ _ t => have := t.one_le_depth; simp only [depth_cons] at h; omega

/-- Layer dimension tuple `[N_0, N_1, ..., N_L]` of a `LayerActivatedChain`. -/
def dims : {m n : ℕ} → LayerActivatedChain m n → List ℕ
  | m, n, single _ _ => [m, n] | m, _, cons _ _ tail => m :: tail.dims
@[simp, grind =] lemma dims_single : (single L σ).dims = [m, n] := rfl
@[simp, grind =] lemma dims_cons : (cons head σk tail).dims = m :: tail.dims := rfl
@[simp, grind =] lemma length_dims (c : LayerActivatedChain m n) : c.dims.length = c.depth + 1 := by
  induction c <;> simp [*]
private lemma dims_eq_cons_tail (c : LayerActivatedChain m n) : c.dims = m :: c.dims.tail := by
  cases c <;> rfl
/-- `c.maxWidth` equals the maximum over the post-affine dimension list `c.dims.tail`. -/
theorem maxWidth_eq_foldr_tail_dims (c : LayerActivatedChain m n) :
    c.maxWidth = c.dims.tail.foldr max 0 := by
  induction c with
  | single _ _ => simp
  | cons _ _ t ih =>
    rw [maxWidth_cons, dims_cons, List.tail_cons, t.dims_eq_cons_tail, List.foldr_cons, ih]

/-- Total scalar affine-parameter count $\sum_{l=1}^L N_l (N_{l-1} + 1)$ of `c`. -/
def paramCount : {m n : ℕ} → LayerActivatedChain m n → ℕ
  | _, _, single L _ => L.paramCount | _, _, cons head _ tail => head.paramCount + tail.paramCount
@[simp, grind =] lemma paramCount_single : (single L σ).paramCount = n * (m + 1) := rfl
@[simp, grind =] lemma paramCount_cons :
    (cons head σk tail).paramCount = k * (m + 1) + tail.paramCount := rfl

/-- Realization $R(\Phi)(x) = (\sigma_L \circ T_L \circ \dots \circ \sigma_1 \circ T_1)(x)$. -/
def realize : {m n : ℕ} → LayerActivatedChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L σ, x => σ (L.eval x)
  | _, _, cons head σ tail, x => tail.realize (σ (head.eval x))
@[simp, grind =] lemma realize_single (x : Fin m → ℝ) : (single L σ).realize x = σ (L.eval x) := rfl
@[simp, grind =] lemma realize_cons (x : Fin m → ℝ) :
    (cons head σk tail).realize x = tail.realize (σk (head.eval x)) := rfl

/-- Realization of `c : LayerActivatedChain m n` between Euclidean spaces. -/
def realizeEuclid (c : LayerActivatedChain m n) (x : Euc[m]) : Euc[n] :=
  WithLp.toLp 2 (c.realize x.ofLp)
lemma realizeEuclid_def (c : LayerActivatedChain m n) (x : Euc[m]) :
    c.realizeEuclid x = WithLp.toLp 2 (c.realize x.ofLp) := rfl
@[simp, grind =] lemma ofLp_realizeEuclid (c : LayerActivatedChain m n) (x : Euc[m]) :
    (c.realizeEuclid x).ofLp = c.realize x.ofLp := rfl
@[simp, grind =] lemma realizeEuclid_apply (c : LayerActivatedChain m n) (x : Euc[m]) (i : Fin n) :
    c.realizeEuclid x i = c.realize x.ofLp i := rfl

/-- Joint spatial-stochastic scalar surrogate realization via `Fin.append x.ofLp z.ofLp`. -/
def realizeJointScalar (c : LayerActivatedChain (d + K) 1) (x : Euc[d]) (z : Euc[K]) : ℝ :=
  c.realize (Fin.append x.ofLp z.ofLp) 0
lemma realizeJointScalar_def (c : LayerActivatedChain (d + K) 1) (x : Euc[d]) (z : Euc[K]) :
    c.realizeJointScalar x z = c.realize (Fin.append x.ofLp z.ofLp) 0 := rfl
@[simp, grind =] lemma realizeJointScalar_apply (c : LayerActivatedChain (d + K) 1)
    (x : Euc[d]) (z : Euc[K]) :
    c.realizeJointScalar x z = c.realize (Fin.append x.ofLp z.ofLp) 0 := rfl

/-- Predicate asserting that every layer activation `σ_l` in `c` is `ContDiff ℝ r`. -/
def HasContDiffActivations (r : WithTop ℕ∞) : {m n : ℕ} → LayerActivatedChain m n → Prop
  | _, _, single _ σ => ContDiff ℝ r σ
  | _, _, cons _ σ tail => ContDiff ℝ r σ ∧ tail.HasContDiffActivations r
@[simp, grind =] lemma hasContDiffActivations_single (r : WithTop ℕ∞) :
    (single L σ).HasContDiffActivations r ↔ ContDiff ℝ r σ := Iff.rfl
@[simp, grind =] lemma hasContDiffActivations_cons (r : WithTop ℕ∞) :
    (cons head σk tail).HasContDiffActivations r ↔
      ContDiff ℝ r σk ∧ tail.HasContDiffActivations r := Iff.rfl
/-- If every layer activation in `c` is `ContDiff ℝ r`, then `c.realize` is `ContDiff ℝ r`. -/
theorem contDiff_realize {c : LayerActivatedChain m n} {r : WithTop ℕ∞}
    (hc : c.HasContDiffActivations r) : ContDiff ℝ r c.realize := by
  induction c with
  | single L σ => exact hc.comp L.contDiff_eval
  | cons head σ tail ih => exact (ih hc.2).comp (hc.1.comp head.contDiff_eval)
/-- If every layer activation in `c` is `ContDiff ℝ r`, then `c.realizeEuclid` is `ContDiff ℝ r`. -/
theorem contDiff_realizeEuclid {c : LayerActivatedChain m n} {r : WithTop ℕ∞}
    (hc : c.HasContDiffActivations r) : ContDiff ℝ r c.realizeEuclid :=
  (PiLp.contDiff_toLp (p := 2)).comp ((c.contDiff_realize hc).comp (PiLp.contDiff_ofLp (p := 2)))
private lemma contDiff_fin_append_euclid {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : Euc[d] × Euc[K] ↦ Fin.append p.1.ofLp p.2.ofLp) := by
  refine contDiff_pi.mpr (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ : Fin K ↦ ℝ) j).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)
/-- Smoothness of the uncurried joint surrogate `p ↦ c.realizeJointScalar p.1 p.2`. -/
theorem contDiff_realizeJointScalar {c : LayerActivatedChain (d + K) 1} {r : WithTop ℕ∞}
    (hc : c.HasContDiffActivations r) :
    ContDiff ℝ r (fun p : Euc[d] × Euc[K] ↦ c.realizeJointScalar p.1 p.2) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((c.contDiff_realize hc).comp contDiff_fin_append_euclid)
/-- Spatial smoothness of `x ↦ c.realizeJointScalar x z` for fixed `z`. -/
theorem contDiff_realizeJointScalar_left {c : LayerActivatedChain (d + K) 1} {r : WithTop ℕ∞}
    (hc : c.HasContDiffActivations r) (z : Euc[K]) :
    ContDiff ℝ r (fun x : Euc[d] ↦ c.realizeJointScalar x z) :=
  (c.contDiff_realizeJointScalar hc).comp (contDiff_id.prodMk contDiff_const)

/-- Predicate asserting that the `l`-th layer of `c` (0-indexed from `idx`) uses the fixed
activation `σ l k`, where `k` is that layer's post-affine dimension. -/
def HasActivationsFrom (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (idx : ℕ) :
    {m n : ℕ} → LayerActivatedChain m n → Prop
  | _, n, single _ act => act = σ idx n
  | _, _, @cons _ k _ _ act tail => act = σ idx k ∧ tail.HasActivationsFrom σ (idx + 1)

@[simp, grind =] lemma hasActivationsFrom_single
    (σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (idx : ℕ)
    (act : (Fin n → ℝ) → (Fin n → ℝ)) :
    (single L act).HasActivationsFrom σFam idx ↔ act = σFam idx n := Iff.rfl

@[grind =] lemma hasActivationsFrom_cons
    (σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (idx : ℕ) :
    (cons head σk tail).HasActivationsFrom σFam idx ↔
      σk = σFam idx k ∧ tail.HasActivationsFrom σFam (idx + 1) := Iff.rfl

/-- Predicate asserting that every layer `l` (0-indexed) of `c` uses fixed activation `σ l _`. -/
def HasActivations (σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n : ℕ}
    (c : LayerActivatedChain m n) : Prop :=
  c.HasActivationsFrom σFam 0

lemma hasActivations_def (σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n : ℕ}
    (c : LayerActivatedChain m n) :
    c.HasActivations σFam ↔ c.HasActivationsFrom σFam 0 := Iff.rfl

/-- If every `σ l k` is `ContDiff ℝ r` and `c.HasActivationsFrom σ idx`, then
`c.HasContDiffActivations r`. -/
theorem hasContDiffActivations_of_hasActivationsFrom
    {σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} {r : WithTop ℕ∞}
    (hσ : ∀ l k, ContDiff ℝ r (σFam l k)) :
    ∀ {m n : ℕ} {c : LayerActivatedChain m n} (idx : ℕ),
      c.HasActivationsFrom σFam idx → c.HasContDiffActivations r
  | _, n, single _ _, idx, h => by
      rw [hasActivationsFrom_single] at h; rw [hasContDiffActivations_single, h]; exact hσ idx n
  | _, _, cons _ _ _, idx, h => by
      rw [hasActivationsFrom_cons] at h; rw [hasContDiffActivations_cons, h.1]
      exact ⟨hσ idx _, hasContDiffActivations_of_hasActivationsFrom hσ (idx + 1) h.2⟩

/-- If every `σ l k` is `ContDiff ℝ r` and `c.HasActivations σ`, then
`c.HasContDiffActivations r`. -/
theorem hasContDiffActivations_of_hasActivations
    {σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} {r : WithTop ℕ∞}
    (hσ : ∀ l k, ContDiff ℝ r (σFam l k)) {c : LayerActivatedChain m n}
    (hc : c.HasActivations σFam) : c.HasContDiffActivations r :=
  hasContDiffActivations_of_hasActivationsFrom hσ 0 hc

private lemma continuous_realize_of_hasActivationsFrom
    {σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} (hσ : ∀ l k, Continuous (σFam l k)) :
    ∀ {m n : ℕ} {c : LayerActivatedChain m n} (idx : ℕ),
      c.HasActivationsFrom σFam idx → Continuous c.realize
  | _, n, single L _, idx, h => by
      rw [hasActivationsFrom_single] at h; rw [h]
      change Continuous (fun x ↦ σFam idx n (L.eval x))
      exact (hσ idx n).comp L.continuous_eval
  | _, _, cons head act tail, idx, h => by
      rw [hasActivationsFrom_cons] at h
      have htail := continuous_realize_of_hasActivationsFrom hσ (idx + 1) h.2
      change Continuous (fun x ↦ tail.realize (act (head.eval x)))
      rw [h.1]
      exact htail.comp ((hσ idx _).comp head.continuous_eval)

/-- If every `σ l k` is continuous and `c.HasActivations σ`, then `c.realize` is continuous. -/
theorem continuous_realize_of_hasActivations
    {σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} (hσ : ∀ l k, Continuous (σFam l k))
    {c : LayerActivatedChain m n} (hc : c.HasActivations σFam) : Continuous c.realize :=
  continuous_realize_of_hasActivationsFrom hσ 0 hc

/-- If every `σ l k` is continuous and `c.HasActivations σ`, then the uncurried joint surrogate
`p ↦ c.realizeJointScalar p.1 p.2` is continuous. -/
theorem continuous_realizeJointScalar_of_hasActivations
    {σFam : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} (hσ : ∀ l k, Continuous (σFam l k))
    {c : LayerActivatedChain (d + K) 1} (hc : c.HasActivations σFam) :
    Continuous (fun p : Euc[d] × Euc[K] ↦ c.realizeJointScalar p.1 p.2) :=
  (continuous_apply 0).comp ((c.continuous_realize_of_hasActivations hσ hc).comp
    ((contDiff_fin_append_euclid (r := ⊤)).continuous))

end LayerActivatedChain

/-- Embed `NeuralNetwork.ANNChain` with scalar activation `a` into `LayerActivatedChain`, using
`NeuralNetwork.multidimAct a` on hidden layers and `id` on the output layer. -/
def ofANNChain {m n : ℕ} : NeuralNetwork.ANNChain m n → (ℝ → ℝ) → LayerActivatedChain m n
  | .single L, _ => .single L id
  | .cons head tail, a => .cons head (NeuralNetwork.multidimAct a) (ofANNChain tail a)
@[simp, grind =] lemma ofANNChain_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ → ℝ) :
    ofANNChain (.single L) a = .single L id := rfl
@[simp, grind =] lemma ofANNChain_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (a : ℝ → ℝ) :
    ofANNChain (.cons head tail) a =
      .cons head (NeuralNetwork.multidimAct a) (ofANNChain tail a) := rfl
/-- Embed `NeuralNetwork.ANN` with scalar activation `a` into `LayerActivatedChain`. -/
def ofANN (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) : LayerActivatedChain Φ.inDim Φ.outDim :=
  ofANNChain Φ.chain a
lemma ofANN_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) : ofANN Φ a = ofANNChain Φ.chain a := rfl

section ANNBridge
variable {m n d K : ℕ} (c : NeuralNetwork.ANNChain m n) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)

/-- Fixed layerwise activation family of a depth-`L` feedforward network with scalar hidden
activation `a` and linear (`id`) output layer. -/
def scalarLayerAct (L : ℕ) (a : ℝ → ℝ) : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ) :=
  fun l _ ↦ if l + 1 < L then NeuralNetwork.multidimAct a else id

lemma scalarLayerAct_def (L : ℕ) (a : ℝ → ℝ) :
    scalarLayerAct L a = fun l _ ↦ if l + 1 < L then NeuralNetwork.multidimAct a else id := rfl

@[simp, grind =] lemma scalarLayerAct_apply (L : ℕ) (a : ℝ → ℝ) (l k : ℕ) :
    scalarLayerAct L a l k = if l + 1 < L then NeuralNetwork.multidimAct a else id := rfl

@[simp, grind =] theorem depth_ofANNChain : (ofANNChain c a).depth = c.length := by
  induction c <;> simp [*]
@[simp, grind =] theorem depth_ofANN : (ofANN Φ a).depth = Φ.length := depth_ofANNChain Φ.chain a
@[simp, grind =] theorem dims_ofANNChain : (ofANNChain c a).dims = c.dims := by
  induction c <;> simp [*]
@[simp, grind =] theorem dims_ofANN : (ofANN Φ a).dims = Φ.dims := dims_ofANNChain Φ.chain a
@[simp, grind =] theorem paramCount_ofANNChain : (ofANNChain c a).paramCount = c.paramCount := by
  induction c <;> simp [*]
@[simp, grind =] theorem paramCount_ofANN : (ofANN Φ a).paramCount = Φ.paramCount :=
  paramCount_ofANNChain Φ.chain a
@[simp, grind =] theorem realize_ofANNChain : (ofANNChain c a).realize = c.realize a := by
  ext x i; induction c <;> simp [*]
@[simp, grind =] theorem realize_ofANN : (ofANN Φ a).realize = Φ.realize a :=
  realize_ofANNChain Φ.chain a
/-- Euclidean scalar realization agreement between `ofANN Φ a` and `Φ.realizeEuclidScalar`. -/
theorem realize_ofANN_eq_realizeEuclidScalar (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : Euc[d]) :
    (ofANN Φ a).realize (NeuralNetwork.castVec hin x.ofLp) ((0 : Fin 1).cast hout.symm) =
      Φ.realizeEuclidScalar a hin hout x := by simp

private lemma hasActivationsFrom_ofANNChain_aux :
    ∀ {m n : ℕ} (c' : NeuralNetwork.ANNChain m n) (a' : ℝ → ℝ) (idx : ℕ),
      (ofANNChain c' a').HasActivationsFrom (scalarLayerAct (idx + c'.length) a') idx
  | _, _, .single _, a', idx => by
      simp [ofANNChain_single, LayerActivatedChain.hasActivationsFrom_single]
  | _, _, .cons head tail, a', idx => by
      rw [ofANNChain_cons, LayerActivatedChain.hasActivationsFrom_cons]
      have hlt : idx + 1 < idx + (NeuralNetwork.ANNChain.cons head tail).length := by
        have := tail.length_pos; rw [NeuralNetwork.ANNChain.length_cons]; omega
      have hEq : idx + (NeuralNetwork.ANNChain.cons head tail).length = (idx + 1) + tail.length :=
        by rw [NeuralNetwork.ANNChain.length_cons]; omega
      refine ⟨?_, hEq ▸ hasActivationsFrom_ofANNChain_aux tail a' (idx + 1)⟩
      rw [scalarLayerAct_apply]
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)).symm

/-- An `ANNChain` embedded via `ofANNChain` has fixed activations
`scalarLayerAct (idx + c.length) a` starting at layer index `idx`. -/
theorem hasActivationsFrom_ofANNChain (idx : ℕ) :
    (ofANNChain c a).HasActivationsFrom (scalarLayerAct (idx + c.length) a) idx :=
  hasActivationsFrom_ofANNChain_aux c a idx

/-- An `ANNChain` embedded via `ofANNChain` has fixed activations `scalarLayerAct c.length a`. -/
theorem hasActivations_ofANNChain :
    (ofANNChain c a).HasActivations (scalarLayerAct c.length a) := by
  simpa [LayerActivatedChain.HasActivations] using hasActivationsFrom_ofANNChain c a 0

/-- An `ANN` embedded via `ofANN` has fixed activations `scalarLayerAct Φ.length a`. -/
theorem hasActivations_ofANN :
    (ofANN Φ a).HasActivations (scalarLayerAct Φ.length a) :=
  hasActivations_ofANNChain Φ.chain a

/-- If `a : ℝ → ℝ` is `ContDiff ℝ r`, then `ofANNChain c a` has `ContDiff ℝ r` activations. -/
theorem hasContDiffActivations_ofANNChain {r : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ r a) :
    (ofANNChain c a).HasContDiffActivations r := by
  induction c with
  | single _ => exact contDiff_id
  | cons _ _ ih => exact ⟨NeuralNetwork.contDiff_multidimAct ha, ih⟩
/-- If `a : ℝ → ℝ` is `ContDiff ℝ r`, then `ofANN Φ a` has `ContDiff ℝ r` activations. -/
theorem hasContDiffActivations_ofANN {r : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ r a) :
    (ofANN Φ a).HasContDiffActivations r := hasContDiffActivations_ofANNChain Φ.chain ha
/-- Every `Real.tanh`-activated `ofANN Φ Real.tanh` has smooth (`ContDiff ℝ r`) activations. -/
theorem hasContDiffActivations_ofANN_tanh {r : WithTop ℕ∞} :
    (ofANN Φ Real.tanh).HasContDiffActivations r :=
  hasContDiffActivations_ofANN Φ NeuralNetwork.contDiff_tanh
/-- Every `Real.tanh`-activated `(ofANN Φ Real.tanh).realize` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_realize_ofANN_tanh : ContDiff ℝ ⊤ (ofANN Φ Real.tanh).realize :=
  (ofANN Φ Real.tanh).contDiff_realize (hasContDiffActivations_ofANN_tanh Φ)
/-- Joint `(x, z)` scalar realization of `ofANNChain c' Real.tanh` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_realizeJointScalar_ofANNChain_tanh (c' : NeuralNetwork.ANNChain (d + K) 1) :
    ContDiff ℝ ⊤ (fun p : Euc[d] × Euc[K] ↦ (ofANNChain c' Real.tanh).realizeJointScalar p.1 p.2) :=
  (ofANNChain c' Real.tanh).contDiff_realizeJointScalar
    (hasContDiffActivations_ofANNChain c' NeuralNetwork.contDiff_tanh)
end ANNBridge

/-- Exact-width DNN realization hypothesis space $\mathcal{U}_{L,W}(\sigma)$ of depth `L`,
width `W`, and fixed layerwise activation family `σ`. -/
def dnnRealizationSpace (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (m n L W : ℕ) :
    Set ((Fin m → ℝ) → (Fin n → ℝ)) :=
  {f | ∃ c : LayerActivatedChain m n,
    c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ f = c.realize}
lemma dnnRealizationSpace_def (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (m n L W : ℕ) :
    dnnRealizationSpace σ m n L W =
      {f | ∃ c : LayerActivatedChain m n,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ f = c.realize} := rfl
lemma mem_dnnRealizationSpace_iff {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    {m n L W : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} :
    f ∈ dnnRealizationSpace σ m n L W ↔
      ∃ c : LayerActivatedChain m n,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ f = c.realize := Iff.rfl

/-- Every `NeuralNetwork.ANN` realization lies in `dnnRealizationSpace` with fixed activation
family `scalarLayerAct Φ.length a`. -/
theorem realize_ofANN_mem_dnnRealizationSpace (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) :
    Φ.realize a ∈ dnnRealizationSpace (scalarLayerAct Φ.length a) Φ.inDim Φ.outDim
      Φ.length (ofANN Φ a).maxWidth :=
  ⟨ofANN Φ a, hasActivations_ofANN Φ a, depth_ofANN Φ a, rfl, (realize_ofANN Φ a).symm⟩

/-- Cumulative-width DNN realization space of depth `L`, `maxWidth ≤ W`, and fixed layerwise
activation family `σ`. -/
def dnnRealizationSpaceLE (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (m n L W : ℕ) :
    Set ((Fin m → ℝ) → (Fin n → ℝ)) :=
  {f | ∃ c : LayerActivatedChain m n,
    c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth ≤ W ∧ f = c.realize}
lemma dnnRealizationSpaceLE_def (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (m n L W : ℕ) :
    dnnRealizationSpaceLE σ m n L W =
      {f | ∃ c : LayerActivatedChain m n,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth ≤ W ∧ f = c.realize} := rfl
lemma mem_dnnRealizationSpaceLE_iff {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    {m n L W : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} :
    f ∈ dnnRealizationSpaceLE σ m n L W ↔
      ∃ c : LayerActivatedChain m n,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth ≤ W ∧ f = c.realize := Iff.rfl

/-- Joint spatial-stochastic scalar DNN realization space $\mathcal{U}_{L,W}(\sigma)$ on
`ℝ^d → ℝ^K → ℝ` with fixed layerwise activation family `σ`. -/
def jointDnnRealizationSpace (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (d K L W : ℕ) :
    Set (Euc[d] → Euc[K] → ℝ) :=
  {u | ∃ c : LayerActivatedChain (d + K) 1,
    c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ u = c.realizeJointScalar}
lemma jointDnnRealizationSpace_def (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (d K L W : ℕ) :
    jointDnnRealizationSpace σ d K L W =
      {u | ∃ c : LayerActivatedChain (d + K) 1,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ u = c.realizeJointScalar} := rfl
lemma mem_jointDnnRealizationSpace_iff {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    {d K L W : ℕ} {u : Euc[d] → Euc[K] → ℝ} :
    u ∈ jointDnnRealizationSpace σ d K L W ↔
      ∃ c : LayerActivatedChain (d + K) 1,
        c.HasActivations σ ∧ c.depth = L ∧ c.maxWidth = W ∧ u = c.realizeJointScalar := Iff.rfl

/-- `dnnRealizationSpace σ m n L W` is contained in `dnnRealizationSpaceLE σ m n L W`. -/
theorem dnnRealizationSpace_subset_dnnRealizationSpaceLE
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (m n L W : ℕ) :
    dnnRealizationSpace σ m n L W ⊆ dnnRealizationSpaceLE σ m n L W :=
  fun _ ⟨c, hact, hL, hW, hf⟩ ↦ ⟨c, hact, hL, hW.le, hf⟩

/-- Monotonicity of `dnnRealizationSpaceLE σ` in the width bound `W`. -/
theorem dnnRealizationSpaceLE_mono_width
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) :
    dnnRealizationSpaceLE σ m n L W₁ ⊆ dnnRealizationSpaceLE σ m n L W₂ :=
  fun _ ⟨c, hact, hL, hcW, hf⟩ ↦ ⟨c, hact, hL, hcW.trans hW, hf⟩

private noncomputable def constChainAux (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ))
    (n : ℕ) (b₀ : Fin n → ℝ) : ℕ → ℕ → (m : ℕ) → LayerActivatedChain m n
  | idx, 0, _ => .single ⟨0, b₀⟩ (σ idx n)
  | idx, k + 1, _ => .cons ⟨0, 0⟩ (σ idx n) (constChainAux σ n b₀ (idx + 1) k n)
private lemma depth_constChainAux (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ))
    (n : ℕ) (b₀ : Fin n → ℝ) : ∀ idx k m, (constChainAux σ n b₀ idx k m).depth = k + 1
  | _, 0, _ => rfl | idx, k + 1, _ => by simp [constChainAux, depth_constChainAux σ n b₀ (idx +
    1) k n]
private lemma maxWidth_constChainAux (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ))
    (n : ℕ) (b₀ : Fin n → ℝ) : ∀ idx k m, (constChainAux σ n b₀ idx k m).maxWidth = n
  | _, 0, _ => rfl | idx, k + 1, _ => by simp [constChainAux, maxWidth_constChainAux σ n b₀ (idx +
    1) k n]
private lemma hasActivationsFrom_constChainAux (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ))
    (n : ℕ) (b₀ : Fin n → ℝ) :
    ∀ idx k m, (constChainAux σ n b₀ idx k m).HasActivationsFrom σ idx
  | _, 0, _ => rfl | idx, k + 1, _ => ⟨rfl, hasActivationsFrom_constChainAux σ n b₀ (idx + 1) k n⟩
private lemma realize_constChainAux (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ))
    (n : ℕ) (b₀ : Fin n → ℝ) :
    ∀ idx k m (x : Fin m → ℝ), (constChainAux σ n b₀ idx k m).realize x = σ (idx + k) n b₀
  | idx, 0, _, _ => by simp [constChainAux, NeuralNetwork.AffineLayer.eval_def]
  | idx, k + 1, _, _ => by
      rw [constChainAux, LayerActivatedChain.realize_cons, realize_constChainAux,
        show idx + 1 + k = idx + (k + 1) by omega]

/-- Constant functions `fun _ ↦ σ (L - 1) n b₀` belong to `dnnRealizationSpaceLE σ m n L W`
whenever `1 ≤ L` and `n ≤ W`. -/
theorem const_mem_dnnRealizationSpaceLE
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 1 ≤ L) (hW : n ≤ W)
    (b₀ : Fin n → ℝ) : (fun _ ↦ σ (L - 1) n b₀) ∈ dnnRealizationSpaceLE σ m n L W :=
  ⟨constChainAux σ n b₀ 0 (L - 1) m, hasActivationsFrom_constChainAux σ n b₀ 0 (L - 1) m,
    by rw [depth_constChainAux]; omega, by rw [maxWidth_constChainAux]; exact hW,
    by ext x i; rw [realize_constChainAux, Nat.zero_add]⟩

/-- Constant functions belong to `dnnRealizationSpaceLE σ m n L W` when `1 ≤ L`, `n ≤ W`, and
the output activation `σ (L - 1) n` is `id`. -/
theorem const_mem_dnnRealizationSpaceLE_of_out_id
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 1 ≤ L) (hW : n ≤ W)
    (hid : σ (L - 1) n = id) (y₀ : Fin n → ℝ) :
    (fun _ ↦ y₀) ∈ dnnRealizationSpaceLE σ m n L W := by
  simpa [hid] using const_mem_dnnRealizationSpaceLE σ hL hW y₀

/-- Sharp nonemptiness characterization of `dnnRealizationSpaceLE σ` for `1 ≤ L`. -/
theorem dnnRealizationSpaceLE_nonempty_iff
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 1 ≤ L) :
    (dnnRealizationSpaceLE σ m n L W).Nonempty ↔ n ≤ W :=
  ⟨fun ⟨_, c, _, _, hcW, _⟩ ↦ c.outDim_le_maxWidth.trans hcW,
   fun hW ↦ ⟨fun _ ↦ σ (L - 1) n 0, const_mem_dnnRealizationSpaceLE σ hL hW 0⟩⟩

/-- Constant functions `fun _ ↦ σ (L - 1) n b₀` belong to `dnnRealizationSpace σ m n L W`
whenever `2 ≤ L` and `n ≤ W`. -/
theorem const_mem_dnnRealizationSpace_of_two_le
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 2 ≤ L) (hW : n ≤ W)
    (b₀ : Fin n → ℝ) : (fun _ ↦ σ (L - 1) n b₀) ∈ dnnRealizationSpace σ m n L W :=
  ⟨.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer m W) (σ 0 W) (constChainAux σ n b₀ 1 (L - 2) W),
    by
      rw [LayerActivatedChain.hasActivations_def, LayerActivatedChain.hasActivationsFrom_cons]
      exact ⟨rfl, hasActivationsFrom_constChainAux σ n b₀ 1 (L - 2) W⟩,
    by simp only [LayerActivatedChain.depth_cons, depth_constChainAux]; omega,
    by simp [maxWidth_constChainAux, Nat.max_eq_left hW], by
      ext x i; simp only [LayerActivatedChain.realize_cons, realize_constChainAux]
      rw [show 1 + (L - 2) = L - 1 by omega]⟩

/-- Constant functions belong to `dnnRealizationSpace σ m n L W` when `2 ≤ L`, `n ≤ W`, and
the output activation `σ (L - 1) n` is `id`. -/
theorem const_mem_dnnRealizationSpace_of_two_le_of_out_id
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 2 ≤ L) (hW : n ≤ W)
    (hid : σ (L - 1) n = id) (y₀ : Fin n → ℝ) :
    (fun _ ↦ y₀) ∈ dnnRealizationSpace σ m n L W := by
  simpa [hid] using const_mem_dnnRealizationSpace_of_two_le σ hL hW y₀

/-- Sharp nonemptiness characterization of `dnnRealizationSpace σ m n 1 W` at depth `1`. -/
theorem dnnRealizationSpace_one_nonempty_iff
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n W : ℕ} :
    (dnnRealizationSpace σ m n 1 W).Nonempty ↔ W = n :=
  ⟨fun ⟨_, c, _, hL, hW, _⟩ ↦ hW.symm.trans (c.maxWidth_eq_outDim_of_depth_eq_one hL),
   fun hW ↦ by subst hW; exact ⟨_, LayerActivatedChain.single ⟨0, 0⟩ (σ 0 W), rfl, rfl, rfl, rfl⟩⟩

/-- Sharp nonemptiness characterization of `dnnRealizationSpace σ m n L W` for `2 ≤ L`. -/
theorem dnnRealizationSpace_nonempty_iff_of_two_le
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 2 ≤ L) :
    (dnnRealizationSpace σ m n L W).Nonempty ↔ n ≤ W :=
  ⟨fun ⟨_, c, _, _, hW, _⟩ ↦ hW ▸ c.outDim_le_maxWidth,
   fun hW ↦ ⟨fun _ ↦ σ (L - 1) n 0, const_mem_dnnRealizationSpace_of_two_le σ hL hW 0⟩⟩

/-- Nonemptiness of `dnnRealizationSpace σ m n L W` for `2 < L` and `n ≤ W`. -/
theorem dnnRealizationSpace_nonempty_of_two_lt
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hL : 2 < L) (hW : n ≤ W) :
    (dnnRealizationSpace σ m n L W).Nonempty :=
  (dnnRealizationSpace_nonempty_iff_of_two_le σ (by omega)).mpr hW

/-- Constant scalar fields `fun _ _ ↦ σ (L - 1) 1 b₀ 0` belong to
`jointDnnRealizationSpace σ d K L W` for `2 ≤ L` and `1 ≤ W`. -/
theorem const_mem_jointDnnRealizationSpace_of_two_le
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {d K L W : ℕ} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (b₀ : Fin 1 → ℝ) : (fun _ _ ↦ σ (L - 1) 1 b₀ 0) ∈ jointDnnRealizationSpace σ d K L W :=
  ⟨.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer (d + K) W) (σ 0 W)
      (constChainAux σ 1 b₀ 1 (L - 2) W),
    by
      rw [LayerActivatedChain.hasActivations_def, LayerActivatedChain.hasActivationsFrom_cons]
      exact ⟨rfl, hasActivationsFrom_constChainAux σ 1 b₀ 1 (L - 2) W⟩,
    by simp only [LayerActivatedChain.depth_cons, depth_constChainAux]; omega,
    by simp [maxWidth_constChainAux, Nat.max_eq_left hW], by
      ext x z; simp only [LayerActivatedChain.realizeJointScalar_apply,
        LayerActivatedChain.realize_cons, realize_constChainAux]
      rw [show 1 + (L - 2) = L - 1 by omega]⟩

/-- Constant scalar fields belong to `jointDnnRealizationSpace σ d K L W` when `2 ≤ L`, `1 ≤ W`,
and `σ (L - 1) 1 = id`. -/
theorem const_mem_jointDnnRealizationSpace_of_two_le_of_out_id
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {d K L W : ℕ} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hid : σ (L - 1) 1 = id) (c₀ : ℝ) :
    (fun _ _ ↦ c₀) ∈ jointDnnRealizationSpace σ d K L W := by
  simpa [hid] using const_mem_jointDnnRealizationSpace_of_two_le σ hL hW (fun _ ↦ c₀)

/-- Nonemptiness of `jointDnnRealizationSpace σ d K L W` for `2 ≤ L` and `1 ≤ W`. -/
theorem jointDnnRealizationSpace_nonempty_of_two_le
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {d K L W : ℕ} (hL : 2 ≤ L) (hW : 1 ≤ W) :
    (jointDnnRealizationSpace σ d K L W).Nonempty :=
  ⟨fun _ _ ↦ σ (L - 1) 1 0 0, const_mem_jointDnnRealizationSpace_of_two_le σ hL hW 0⟩

/-- Every realization in `dnnRealizationSpace σ m n L W` is `ContDiff ℝ r` when every `σ l k`
is `ContDiff ℝ r`. -/
theorem contDiff_of_mem_dnnRealizationSpace
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} {r : WithTop ℕ∞}
    (hσ : ∀ l k, ContDiff ℝ r (σ l k)) {m n L W : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : f ∈ dnnRealizationSpace σ m n L W) :
    ContDiff ℝ r f := by
  rcases hf with ⟨c, hact, _, _, rfl⟩
  exact c.contDiff_realize (c.hasContDiffActivations_of_hasActivations hσ hact)

/-- Every realization in `dnnRealizationSpaceLE σ m n L W` is `ContDiff ℝ r` when every `σ l k`
is `ContDiff ℝ r`. -/
theorem contDiff_of_mem_dnnRealizationSpaceLE
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} {r : WithTop ℕ∞}
    (hσ : ∀ l k, ContDiff ℝ r (σ l k)) {m n L W : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : f ∈ dnnRealizationSpaceLE σ m n L W) :
    ContDiff ℝ r f := by
  rcases hf with ⟨c, hact, _, _, rfl⟩
  exact c.contDiff_realize (c.hasContDiffActivations_of_hasActivations hσ hact)

/-- Every joint realization in `jointDnnRealizationSpace σ d K L W` is uncurried `ContDiff ℝ r`
when every `σ l k` is `ContDiff ℝ r`. -/
theorem contDiff_of_mem_jointDnnRealizationSpace
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)} {r : WithTop ℕ∞}
    (hσ : ∀ l k, ContDiff ℝ r (σ l k)) {d K L W : ℕ} {u : Euc[d] → Euc[K] → ℝ}
    (hu : u ∈ jointDnnRealizationSpace σ d K L W) :
    ContDiff ℝ r (fun p : Euc[d] × Euc[K] ↦ u p.1 p.2) := by
  rcases hu with ⟨c, hact, _, _, rfl⟩
  exact c.contDiff_realizeJointScalar (c.hasContDiffActivations_of_hasActivations hσ hact)

/-- Every realization in `dnnRealizationSpace σ m n L W` is continuous when every `σ l k` is
continuous. -/
theorem continuous_of_mem_dnnRealizationSpace
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    (hσ : ∀ l k, Continuous (σ l k)) {m n L W : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : f ∈ dnnRealizationSpace σ m n L W) :
    Continuous f := by
  rcases hf with ⟨c, hact, _, _, rfl⟩
  exact c.continuous_realize_of_hasActivations hσ hact

/-- Every realization in `dnnRealizationSpaceLE σ m n L W` is continuous when every `σ l k` is
continuous. -/
theorem continuous_of_mem_dnnRealizationSpaceLE
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    (hσ : ∀ l k, Continuous (σ l k)) {m n L W : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : f ∈ dnnRealizationSpaceLE σ m n L W) :
    Continuous f := by
  rcases hf with ⟨c, hact, _, _, rfl⟩
  exact c.continuous_realize_of_hasActivations hσ hact

/-- Every joint realization in `jointDnnRealizationSpace σ d K L W` is jointly continuous when
every `σ l k` is continuous. -/
theorem continuous_of_mem_jointDnnRealizationSpace
    {σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)}
    (hσ : ∀ l k, Continuous (σ l k)) {d K L W : ℕ} {u : Euc[d] → Euc[K] → ℝ}
    (hu : u ∈ jointDnnRealizationSpace σ d K L W) :
    Continuous (fun p : Euc[d] × Euc[K] ↦ u p.1 p.2) := by
  rcases hu with ⟨c, hact, _, _, rfl⟩
  exact c.continuous_realizeJointScalar_of_hasActivations hσ hact

private lemma not_continuous_zero_indicator :
    ¬ Continuous (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else 0) := by
  intro hg
  have hpre : (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else 0) ⁻¹' Set.Ioo (1 / 2 : ℝ) 2 = {0} := by
    ext t; by_cases ht : t = 0 <;> simp [ht]; norm_num
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hpre ▸ isOpen_Ioo.preimage hg) 0 rfl
  have hmem : ε / 2 ∈ ({0} : Set ℝ) :=
    hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  linarith [Set.mem_singleton_iff.mp hmem]

/-- Non-collapse for continuous activations: `dnnRealizationSpaceLE σ m n L W ≠ Set.univ`. -/
theorem dnnRealizationSpaceLE_ne_univ_of_continuous
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (hσ : ∀ l k, Continuous (σ l k))
    {m n L W : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    dnnRealizationSpaceLE σ m n L W ≠ Set.univ := by
  intro hUniv
  let f : (Fin m → ℝ) → (Fin n → ℝ) := fun x _ ↦ if x ⟨0, hm⟩ = 0 then 1 else 0
  have hfCont : Continuous f := continuous_of_mem_dnnRealizationSpaceLE hσ (hUniv ▸ Set.mem_univ f)
  apply not_continuous_zero_indicator
  have hline : Continuous (fun t : ℝ ↦ f (fun _ ↦ t) ⟨0, hn⟩) :=
    (continuous_apply ⟨0, hn⟩).comp (hfCont.comp (continuous_pi fun _ ↦ continuous_id))
  simpa [f] using hline

/-- Non-collapse for continuous activations: `dnnRealizationSpace σ m n L W ≠ Set.univ`. -/
theorem dnnRealizationSpace_ne_univ_of_continuous
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (hσ : ∀ l k, Continuous (σ l k))
    {m n L W : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    dnnRealizationSpace σ m n L W ≠ Set.univ := fun hUniv ↦
  dnnRealizationSpaceLE_ne_univ_of_continuous σ hσ hm hn
    (Set.eq_univ_of_univ_subset
      (hUniv ▸ dnnRealizationSpace_subset_dnnRealizationSpaceLE σ m n L W))

/-- Non-collapse for continuous activations: `jointDnnRealizationSpace σ d K L W ≠ Set.univ`. -/
theorem jointDnnRealizationSpace_ne_univ_of_continuous
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) (hσ : ∀ l k, Continuous (σ l k))
    {d K L W : ℕ} (hd : 1 ≤ d) :
    jointDnnRealizationSpace σ d K L W ≠ Set.univ := by
  intro hUniv
  let u : Euc[d] → Euc[K] → ℝ := fun x _ ↦ if x ⟨0, hd⟩ = 0 then 1 else 0
  have huCont : Continuous (fun p : Euc[d] × Euc[K] ↦ u p.1 p.2) :=
    continuous_of_mem_jointDnnRealizationSpace hσ (hUniv ▸ Set.mem_univ u)
  apply not_continuous_zero_indicator
  have hline : Continuous (fun t : ℝ ↦ u (WithLp.toLp 2 (fun _ : Fin d ↦ t)) (0 : Euc[K])) :=
    huCont.comp (Continuous.prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
      (continuous_const (y := (0 : Euc[K]))))
  simpa [u] using hline

private def affineLayerEncode {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    ℕ × ℕ × (ℕ → ℕ → ℝ) × (ℕ → ℝ) :=
  (m, n, fun i j ↦ if hi : i < n then if hj : j < m then L.weight ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0,
    fun i ↦ if hi : i < n then L.bias ⟨i, hi⟩ else 0)
private lemma affineLayerEncode_eq {m n₁ n₂ : ℕ}
    {L₁ : NeuralNetwork.AffineLayer m n₁} {L₂ : NeuralNetwork.AffineLayer m n₂}
    (h : affineLayerEncode L₁ = affineLayerEncode L₂) : ∃ hn : n₁ = n₂, L₁ = hn ▸ L₂ := by
  simp only [affineLayerEncode, Prod.mk.injEq, true_and] at h
  rcases h with ⟨rfl, hw, hb⟩
  exact ⟨rfl, by
    ext i j
    · simpa [i.isLt, j.isLt] using congrFun (congrFun hw i.1) j.1
    · simpa [i.isLt] using congrFun hb i.1⟩
private def annChainEncode :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → List (ℕ × ℕ × (ℕ → ℕ → ℝ) × (ℕ → ℝ))
  | _, _, .single L => [affineLayerEncode L]
  | _, _, .cons head tail => affineLayerEncode head :: annChainEncode tail
private lemma annChainEncode_ne_nil :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n), annChainEncode c ≠ []
  | _, _, .single _ => by simp [annChainEncode] | _, _, .cons _ _ => by simp [annChainEncode]
private lemma annChainEncode_injective :
    ∀ {m n : ℕ} {c₁ c₂ : NeuralNetwork.ANNChain m n},
      annChainEncode c₁ = annChainEncode c₂ → c₁ = c₂
  | _, _, .single _, .single _, h => by
      simp only [annChainEncode, List.cons.injEq, and_true] at h
      obtain ⟨_, hL⟩ := affineLayerEncode_eq h; exact congrArg NeuralNetwork.ANNChain.single hL
  | _, _, .single _, .cons _ tail, h => by
      simp only [annChainEncode, List.cons.injEq] at h
      exact False.elim (annChainEncode_ne_nil tail h.2.symm)
  | _, _, .cons _ tail, .single _, h => by
      simp only [annChainEncode, List.cons.injEq] at h
      exact False.elim (annChainEncode_ne_nil tail h.2)
  | _, _, .cons _ tail₁, .cons _ tail₂, h => by
      simp only [annChainEncode, List.cons.injEq] at h
      obtain ⟨rfl, hhead⟩ := affineLayerEncode_eq h.1
      obtain rfl := annChainEncode_injective h.2; simpa using hhead
private def toANNChain : {m n : ℕ} → LayerActivatedChain m n → NeuralNetwork.ANNChain m n
  | _, _, .single L _ => .single L | _, _, .cons head _ tail => .cons head (toANNChain tail)
private def ofANNChainAct (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) :
    ℕ → {m n : ℕ} → NeuralNetwork.ANNChain m n → LayerActivatedChain m n
  | idx, _, n, .single L => .single L (σ idx n)
  | idx, _, _, .cons (k := k) head tail => .cons head (σ idx k) (ofANNChainAct σ (idx + 1) tail)
private lemma ofANNChainAct_toANNChain (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) :
    ∀ {m n idx : ℕ} {c : LayerActivatedChain m n},
      c.HasActivationsFrom σ idx → ofANNChainAct σ idx (toANNChain c) = c
  | _, _, idx, .single _ _, h => by
      rw [LayerActivatedChain.hasActivationsFrom_single] at h; simp [toANNChain, ofANNChainAct, h]
  | _, _, idx, .cons _ _ _, h => by
      rw [LayerActivatedChain.hasActivationsFrom_cons] at h
      simp [toANNChain, ofANNChainAct, h.1, ofANNChainAct_toANNChain σ h.2]
private lemma mk_annChain_le_continuum (m n : ℕ) : #(NeuralNetwork.ANNChain m n) ≤ 𝔠 := by
  refine (Cardinal.mk_le_of_injective (f := @annChainEncode m n)
    fun _ _ h ↦ annChainEncode_injective h).trans_eq ?_
  rw [Cardinal.mk_list_eq_mk]
  simp [Cardinal.mk_prod, Cardinal.mk_real]
private lemma continuum_lt_mk_real_arrow : 𝔠 < #(ℝ → ℝ) := by
  rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.lift_id]
  exact (Cardinal.cantor 𝔠).trans_le
    (Cardinal.power_le_power_right (by simpa using (Cardinal.nat_lt_continuum 2).le))

/-- Unconditional non-collapse for arbitrary activation family `σ`:
`dnnRealizationSpaceLE σ m n L W ≠ Set.univ`. -/
theorem dnnRealizationSpaceLE_ne_univ
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    dnnRealizationSpaceLE σ m n L W ≠ Set.univ := by
  intro hUniv
  have hsurj : Function.Surjective
      (fun a : NeuralNetwork.ANNChain m n ↦
        fun t : ℝ ↦ (ofANNChainAct σ 0 a).realize (fun _ ↦ t) ⟨0, hn⟩) := fun φ ↦ by
    let f : (Fin m → ℝ) → (Fin n → ℝ) := fun x _ ↦ φ (x ⟨0, hm⟩)
    obtain ⟨c, hact, _, _, hf⟩ := hUniv ▸ Set.mem_univ f
    refine ⟨toANNChain c, funext fun t ↦ ?_⟩
    dsimp only
    rw [ofANNChainAct_toANNChain σ hact, ← hf]
  exact (continuum_lt_mk_real_arrow.trans_le (Cardinal.mk_le_of_surjective hsurj)).not_ge
    (mk_annChain_le_continuum m n)

/-- Unconditional non-collapse for arbitrary activation family `σ`:
`dnnRealizationSpace σ m n L W ≠ Set.univ`. -/
theorem dnnRealizationSpace_ne_univ
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {m n L W : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    dnnRealizationSpace σ m n L W ≠ Set.univ := fun hUniv ↦
  dnnRealizationSpaceLE_ne_univ σ hm hn
    (Set.eq_univ_of_univ_subset
      (hUniv ▸ dnnRealizationSpace_subset_dnnRealizationSpaceLE σ m n L W))

/-- Unconditional non-collapse for arbitrary activation family `σ`:
`jointDnnRealizationSpace σ d K L W ≠ Set.univ`. -/
theorem jointDnnRealizationSpace_ne_univ
    (σ : ℕ → ∀ k : ℕ, (Fin k → ℝ) → (Fin k → ℝ)) {d K L W : ℕ} (hd : 1 ≤ d) :
    jointDnnRealizationSpace σ d K L W ≠ Set.univ := by
  intro hUniv
  have hsurj : Function.Surjective
      (fun a : NeuralNetwork.ANNChain (d + K) 1 ↦ fun t : ℝ ↦
        (ofANNChainAct σ 0 a).realizeJointScalar (WithLp.toLp 2 (fun _ : Fin d ↦ t)) 0) :=
    fun φ ↦ by
      let u : Euc[d] → Euc[K] → ℝ := fun x _ ↦ φ (x ⟨0, hd⟩)
      obtain ⟨c, hact, _, _, hu⟩ := hUniv ▸ Set.mem_univ u
      refine ⟨toANNChain c, funext fun t ↦ ?_⟩
      dsimp only
      rw [ofANNChainAct_toANNChain σ hact, ← hu]
  exact (continuum_lt_mk_real_arrow.trans_le (Cardinal.mk_le_of_surjective hsurj)).not_ge
    (mk_annChain_le_continuum (d + K) 1)

/-- Concrete depth-3 `Real.tanh` witness in `jointDnnRealizationSpace` exhibiting a non-constant
smooth (`ContDiff ℝ ⊤`) joint spatial-stochastic surrogate. -/
theorem exists_nonconst_mem_jointDnnRealizationSpace_tanh :
    ∃ u ∈ jointDnnRealizationSpace (scalarLayerAct 3 Real.tanh) 1 1 3 2,
      ContDiff ℝ ⊤ (fun p : Euc[1] × Euc[1] ↦ u p.1 p.2) ∧
        ∃ x₁ x₂ : Euc[1], ∃ z : Euc[1], u x₁ z ≠ u x₂ z := by
  let L0 : NeuralNetwork.AffineLayer (1 + 1) (1 + 1) := ⟨1, 0⟩
  let L2 : NeuralNetwork.AffineLayer (1 + 1) 1 :=
    ⟨Matrix.of (fun (_ : Fin 1) (j : Fin (1 + 1)) ↦ if j = 0 then 1 else 0), 0⟩
  let cChain : NeuralNetwork.ANNChain (1 + 1) 1 := .cons L0 (.cons L0 (.single L2))
  let c : LayerActivatedChain (1 + 1) 1 := ofANNChain cChain Real.tanh
  have huEq : ∀ x z : Euc[1], c.realizeJointScalar x z = Real.tanh (Real.tanh (x 0)) :=
    fun x z ↦ by
      simp only [c, cChain, L0, L2, LayerActivatedChain.realizeJointScalar_apply,
        realize_ofANNChain, NeuralNetwork.ANNChain.realize_cons,
        NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def,
        Matrix.one_mulVec, add_zero, NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.isValue, ite_mul, one_mul, zero_mul]
      rw [Fintype.sum_eq_single (0 : Fin (1 + 1)) (fun j hj ↦ by simp [hj])]
      rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left]
      simp
  refine ⟨c.realizeJointScalar,
    ⟨c, by simpa [c, cChain] using hasActivations_ofANNChain cChain Real.tanh, rfl, rfl, rfl⟩,
    contDiff_realizeJointScalar_ofANNChain_tanh cChain, 0, WithLp.toLp 2 (fun _ ↦ 1), 0, ?_⟩
  rw [huEq, huEq]
  have hsinh : ∀ {y : ℝ}, 0 < y → 0 < Real.sinh y := fun {y} hy ↦ by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have ht0 : Real.tanh 0 = 0 := by rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div]
  have ht1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (hsinh zero_lt_one) (Real.cosh_pos 1)
  have ht2 : 0 < Real.tanh (Real.tanh 1) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (hsinh ht1) (Real.cosh_pos _)
  simp only [WithLp.ofLp_zero, Pi.zero_apply, ht0]
  exact ht2.ne

end LayerActivatedDNN

/-! ### Probabilistic Reformulation, Soft Boundary Penalty, and Relative $L^2$ Error -/

section ProbabilisticDeepRitz
variable {d K : ℕ}

/-- Normalized uniform domain measure `(volume D)⁻¹ • volume.restrict D`. -/
noncomputable def uniformDomainMeasure (D : Set Euc[d]) : Measure Euc[d] :=
  (volume D)⁻¹ • volume.restrict D
lemma uniformDomainMeasure_def (D : Set Euc[d]) :
    uniformDomainMeasure D = (volume D)⁻¹ • volume.restrict D := rfl
/-- `uniformDomainMeasure D` is a probability measure when `0 < volume D` and `volume D ≠ ⊤`. -/
theorem isProbabilityMeasure_uniformDomainMeasure {D : Set Euc[d]}
    (hpos : 0 < volume D) (hfin : volume D ≠ ⊤) : IsProbabilityMeasure (uniformDomainMeasure D) :=
  ⟨by rw [uniformDomainMeasure_def, _root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hfin]⟩
/-- Normalized uniform boundary surface measure on `frontier D` via `μHE[d - 1]`. -/
noncomputable def uniformBoundaryMeasure (D : Set Euc[d]) : Measure Euc[d] :=
  (μHE[d - 1] (frontier D))⁻¹ • (μHE[d - 1]).restrict (frontier D)
lemma uniformBoundaryMeasure_def (D : Set Euc[d]) : uniformBoundaryMeasure D =
    (μHE[d - 1] (frontier D))⁻¹ • (μHE[d - 1]).restrict (frontier D) := rfl
/-- `uniformBoundaryMeasure D` is a probability measure under positive finite `(d - 1)`-Hausdorff
surface measure when `1 ≤ d`. -/
theorem isProbabilityMeasure_uniformBoundaryMeasure {D : Set Euc[d]} (hd : 1 ≤ d)
    (hpos : 0 < μHE[d - 1] (frontier D)) (hfin : μHE[d - 1] (frontier D) ≠ ⊤) :
    IsProbabilityMeasure (uniformBoundaryMeasure D) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨?_⟩
  rw [Nat.add_sub_cancel] at hpos hfin
  rw [uniformBoundaryMeasure_def, Nat.add_sub_cancel, _root_.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]

section LossesAndError
variable (μX μS : Measure Euc[d]) (μZ : Measure Euc[K]) (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ)
  (κ g : Euc[d] → Euc[K] → ℝ) (β : ℝ) (u uTrue uApprox : Euc[d] → Euc[K] → ℝ)

/-- Fully probabilistic Deep-Ritz bulk loss against `μX.prod μZ`. -/
noncomputable def probabilisticRitzLoss : ℝ :=
  ∫ p, I p.1 (u p.1 p.2) (gradient (fun y ↦ u y p.2) p.1) (κ p.1 p.2) ∂(μX.prod μZ)
lemma probabilisticRitzLoss_def : probabilisticRitzLoss μX μZ I κ u =
    ∫ p, I p.1 (u p.1 p.2) (gradient (fun y ↦ u y p.2) p.1) (κ p.1 p.2) ∂(μX.prod μZ) := rfl
@[simp, grind =] lemma probabilisticRitzLoss_zero :
    probabilisticRitzLoss μX μZ (fun _ _ _ _ ↦ 0) κ u = 0 := by simp [probabilisticRitzLoss_def]
/-- Soft-constraint homogeneous Dirichlet boundary-penalized Deep-Ritz loss. -/
noncomputable def penalizedDeepRitzLoss : ℝ :=
  probabilisticRitzLoss μX μZ I κ u + β * ∫ p, (u p.1 p.2) ^ 2 ∂(μS.prod μZ)
lemma penalizedDeepRitzLoss_def : penalizedDeepRitzLoss μX μS μZ I κ β u =
    probabilisticRitzLoss μX μZ I κ u + β * ∫ p, (u p.1 p.2) ^ 2 ∂(μS.prod μZ) := rfl
/-- Soft-constraint inhomogeneous Dirichlet boundary-penalized Deep-Ritz loss. -/
noncomputable def inhomogPenalizedDeepRitzLoss : ℝ :=
  probabilisticRitzLoss μX μZ I κ u + β * ∫ p, (u p.1 p.2 - g p.1 p.2) ^ 2 ∂(μS.prod μZ)
lemma inhomogPenalizedDeepRitzLoss_def : inhomogPenalizedDeepRitzLoss μX μS μZ I κ g β u =
    probabilisticRitzLoss μX μZ I κ u + β * ∫ p, (u p.1 p.2 - g p.1 p.2) ^ 2 ∂(μS.prod μZ) := rfl
@[simp, grind =] theorem inhomogPenalizedDeepRitzLoss_zero :
    inhomogPenalizedDeepRitzLoss μX μS μZ I κ 0 β u = penalizedDeepRitzLoss μX μS μZ I κ β u := by
  simp [inhomogPenalizedDeepRitzLoss_def, penalizedDeepRitzLoss_def]
@[simp, grind =] theorem penalizedDeepRitzLoss_zero_penalty :
    penalizedDeepRitzLoss μX μS μZ I κ 0 u = probabilisticRitzLoss μX μZ I κ u := by
  simp [penalizedDeepRitzLoss_def]
@[simp, grind =] theorem inhomogPenalizedDeepRitzLoss_zero_penalty :
    inhomogPenalizedDeepRitzLoss μX μS μZ I κ g 0 u = probabilisticRitzLoss μX μZ I κ u := by
  simp [inhomogPenalizedDeepRitzLoss_def]
/-- Monotonicity of `inhomogPenalizedDeepRitzLoss` in the penalty coefficient `β`. -/
theorem inhomogPenalizedDeepRitzLoss_mono_penalty {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    inhomogPenalizedDeepRitzLoss μX μS μZ I κ g β₁ u ≤
      inhomogPenalizedDeepRitzLoss μX μS μZ I κ g β₂ u := by
  rw [inhomogPenalizedDeepRitzLoss_def, inhomogPenalizedDeepRitzLoss_def]
  have : 0 ≤ ∫ p, (u p.1 p.2 - g p.1 p.2) ^ 2 ∂(μS.prod μZ) := integral_nonneg fun _ ↦ sq_nonneg _
  gcongr
/-- Monotonicity of `penalizedDeepRitzLoss` in the penalty coefficient `β`. -/
theorem penalizedDeepRitzLoss_mono_penalty {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    penalizedDeepRitzLoss μX μS μZ I κ β₁ u ≤ penalizedDeepRitzLoss μX μS μZ I κ β₂ u := by
  rw [← inhomogPenalizedDeepRitzLoss_zero, ← inhomogPenalizedDeepRitzLoss_zero]
  exact inhomogPenalizedDeepRitzLoss_mono_penalty μX μS μZ I κ 0 u hβ
/-- Nonnegativity of the inhomogeneous boundary penalty when `0 ≤ β`. -/
theorem probabilisticRitzLoss_le_inhomogPenalizedDeepRitzLoss {β₀ : ℝ} (hβ : 0 ≤ β₀) :
    probabilisticRitzLoss μX μZ I κ u ≤ inhomogPenalizedDeepRitzLoss μX μS μZ I κ g β₀ u := by
  simpa using inhomogPenalizedDeepRitzLoss_mono_penalty μX μS μZ I κ g u hβ
/-- Nonnegativity of the homogeneous boundary penalty when `0 ≤ β`. -/
theorem probabilisticRitzLoss_le_penalizedDeepRitzLoss {β₀ : ℝ} (hβ : 0 ≤ β₀) :
    probabilisticRitzLoss μX μZ I κ u ≤ penalizedDeepRitzLoss μX μS μZ I κ β₀ u := by
  simpa using penalizedDeepRitzLoss_mono_penalty μX μS μZ I κ u hβ

/-- Relative $L^2$ mean error $\mathbb{E}[\|u_\theta - u\|^2] / \mathbb{E}[\|u\|^2]$ on
`μX.prod μZ` (intended for positive reference $L^2$ energy `0 < ∫ p, (uTrue p.1 p.2)^2`). -/
noncomputable def stochasticRelL2Error : ℝ :=
  (∫ p, (uApprox p.1 p.2 - uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ)) /
    (∫ p, (uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ))
lemma stochasticRelL2Error_def : stochasticRelL2Error μX μZ uTrue uApprox =
    (∫ p, (uApprox p.1 p.2 - uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ)) /
      (∫ p, (uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ)) := rfl
/-- `stochasticRelL2Error` is always nonnegative. -/
theorem stochasticRelL2Error_nonneg : 0 ≤ stochasticRelL2Error μX μZ uTrue uApprox :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
/-- When `uTrue` has positive $L^2$ energy, its relative error against itself is `0`. -/
theorem stochasticRelL2Error_self
    (hRef : 0 < ∫ p, (uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ)) :
    stochasticRelL2Error μX μZ uTrue uTrue = 0 := by
  rw [stochasticRelL2Error_def]
  refine (div_eq_iff hRef.ne').mpr ?_
  simp
/-- Scale invariance of `stochasticRelL2Error` under nonzero simultaneous scalar multiplication. -/
theorem stochasticRelL2Error_const_mul {c : ℝ} (hc : c ≠ 0) :
    stochasticRelL2Error μX μZ (fun x z ↦ c * uTrue x z) (fun x z ↦ c * uApprox x z) =
      stochasticRelL2Error μX μZ uTrue uApprox := by
  rw [stochasticRelL2Error_def, stochasticRelL2Error_def]
  have hnum : (fun p : Euc[d] × Euc[K] ↦ (c * uApprox p.1 p.2 - c * uTrue p.1 p.2) ^ 2) =
      fun p ↦ c ^ 2 * (uApprox p.1 p.2 - uTrue p.1 p.2) ^ 2 := by ext p; ring
  have hden : (fun p : Euc[d] × Euc[K] ↦ (c * uTrue p.1 p.2) ^ 2) =
      fun p ↦ c ^ 2 * (uTrue p.1 p.2) ^ 2 := by ext p; ring
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
end LossesAndError

section SFiniteNoise
variable (D : Set Euc[d]) (μX : Measure Euc[d]) (μZ : Measure Euc[K]) [SFinite μZ]
  (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ) (κ g u : Euc[d] → Euc[K] → ℝ)

/-- Volume-scaling identity relating `probabilisticRitzLoss (uniformDomainMeasure D)` to
`scalarParamStochasticFunctional D` for positive finite-measure `D`. -/
theorem probabilisticRitzLoss_uniformDomainMeasure_eq
    (hpos : 0 < volume D) (hfin : volume D ≠ ⊤)
    (hInt : Integrable (fun p : Euc[d] × Euc[K] ↦
      I p.1 (u p.1 p.2) (gradient (fun y ↦ u y p.2) p.1) (κ p.1 p.2))
      ((volume.restrict D).prod μZ)) :
    probabilisticRitzLoss (uniformDomainMeasure D) μZ I κ u =
      (volume.real D)⁻¹ * scalarParamStochasticFunctional D μZ I κ u := by
  have hmul : (volume D)⁻¹.toReal * volume.real D = 1 := by
    rw [measureReal_def, ← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hpos.ne' hfin,
      ENNReal.toReal_one]
  have hinv : (volume D)⁻¹.toReal = (volume.real D)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [probabilisticRitzLoss_def, uniformDomainMeasure_def, Measure.prod_smul_left,
    integral_smul_measure, smul_eq_mul, hinv, integral_prod_symm _ hInt,
    scalarParamStochasticFunctional_def]
/-- Equality of `probabilisticRitzLoss` and `scalarParamStochasticFunctional` on unit-volume `D`. -/
theorem probabilisticRitzLoss_uniformDomainMeasure_of_volume_one {D : Set Euc[d]}
    (hvol : volume D = 1)
    (hInt : Integrable (fun p : Euc[d] × Euc[K] ↦
      I p.1 (u p.1 p.2) (gradient (fun y ↦ u y p.2) p.1) (κ p.1 p.2))
      ((volume.restrict D).prod μZ)) :
    probabilisticRitzLoss (uniformDomainMeasure D) μZ I κ u =
      scalarParamStochasticFunctional D μZ I κ u := by
  rw [probabilisticRitzLoss_uniformDomainMeasure_eq D μZ I κ u
      (hvol.symm ▸ zero_lt_one) (hvol.symm ▸ ENNReal.one_ne_top) hInt,
    measureReal_def, hvol, ENNReal.toReal_one, inv_one, one_mul]
/-- Minimizer equivalence between `probabilisticRitzLoss (uniformDomainMeasure D)` and
`scalarParamStochasticFunctional D` for every `0 < volume D < ⊤`. -/
theorem isMinOn_probabilisticRitzLoss_uniformDomainMeasure_iff {D : Set Euc[d]}
    (hpos : 0 < volume D) (hfin : volume D ≠ ⊤) (U : Set (Euc[d] → Euc[K] → ℝ))
    (uStar : Euc[d] → Euc[K] → ℝ)
    (hIntStar : Integrable (fun p : Euc[d] × Euc[K] ↦
      I p.1 (uStar p.1 p.2) (gradient (fun y ↦ uStar y p.2) p.1) (κ p.1 p.2))
      ((volume.restrict D).prod μZ))
    (hIntU : ∀ v ∈ U, Integrable (fun p : Euc[d] × Euc[K] ↦
      I p.1 (v p.1 p.2) (gradient (fun y ↦ v y p.2) p.1) (κ p.1 p.2))
      ((volume.restrict D).prod μZ)) :
    IsMinOn (probabilisticRitzLoss (uniformDomainMeasure D) μZ I κ) U uStar ↔
      IsMinOn (scalarParamStochasticFunctional D μZ I κ) U uStar := by
  have hvinv : 0 < (volume.real D)⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin)
  simp only [isMinOn_iff,
    probabilisticRitzLoss_uniformDomainMeasure_eq D μZ I κ uStar hpos hfin hIntStar]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hvEq := probabilisticRitzLoss_uniformDomainMeasure_eq D μZ I κ v hpos hfin (hIntU v hv)
    exact (mul_le_mul_iff_right₀ hvinv).mp (hvEq ▸ h v hv)
  · rw [probabilisticRitzLoss_uniformDomainMeasure_eq D μZ I κ v hpos hfin (hIntU v hv)]
    exact (mul_le_mul_iff_right₀ hvinv).mpr (h v hv)
/-- Reduction of `inhomogPenalizedDeepRitzLoss` when `u = g` on `frontier D`. -/
theorem inhomogPenalizedDeepRitzLoss_uniformBoundaryMeasure_of_eq_on_frontier (β : ℝ)
    {u : Euc[d] → Euc[K] → ℝ} (hbdry : ∀ s ∈ frontier D, ∀ z, u s z = g s z) :
    inhomogPenalizedDeepRitzLoss μX (uniformBoundaryMeasure D) μZ I κ g β u =
      probabilisticRitzLoss μX μZ I κ u := by
  rw [inhomogPenalizedDeepRitzLoss_def]
  have hnull : ((uniformBoundaryMeasure D).prod μZ) ((frontier D)ᶜ ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, uniformBoundaryMeasure_def, _root_.smul_apply,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl,
      compl_inter_self, measure_empty, smul_zero, zero_mul]
  have hae : (fun p : Euc[d] × Euc[K] ↦ (u p.1 p.2 - g p.1 p.2) ^ 2) =ᵐ[
      (uniformBoundaryMeasure D).prod μZ] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hnull
    exact ⟨fun hs ↦ hp (by simp [hbdry p.1 hs p.2]), trivial⟩
  rw [integral_congr_ae hae]; simp
/-- Reduction of `penalizedDeepRitzLoss` when `u = 0` on `frontier D`. -/
theorem penalizedDeepRitzLoss_uniformBoundaryMeasure_of_zero_on_frontier (β : ℝ)
    {u : Euc[d] → Euc[K] → ℝ} (hbdry : ∀ s ∈ frontier D, ∀ z, u s z = 0) :
    penalizedDeepRitzLoss μX (uniformBoundaryMeasure D) μZ I κ β u =
      probabilisticRitzLoss μX μZ I κ u := by
  rw [← inhomogPenalizedDeepRitzLoss_zero]
  exact inhomogPenalizedDeepRitzLoss_uniformBoundaryMeasure_of_eq_on_frontier
    D μX μZ I κ 0 β hbdry
end SFiniteNoise

/-- When `uTrue` has positive $L^2$ energy, the zero approximation incurs relative error `1`. -/
theorem stochasticRelL2Error_zero_right {μX : Measure Euc[d]} {μZ : Measure Euc[K]}
    {uTrue : Euc[d] → Euc[K] → ℝ} (hRef : 0 < ∫ p, (uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ)) :
    stochasticRelL2Error μX μZ uTrue 0 = 1 := by
  rw [stochasticRelL2Error_def]; simp only [Pi.zero_apply, zero_sub, even_two.neg_pow]
  exact div_self hRef.ne'
/-- Under positive reference energy and integrable squared error, `stochasticRelL2Error` vanishes
if and only if `uApprox` agrees `(μX.prod μZ)`-almost everywhere with `uTrue`. -/
theorem stochasticRelL2Error_eq_zero_iff {μX : Measure Euc[d]} {μZ : Measure Euc[K]}
    {uTrue uApprox : Euc[d] → Euc[K] → ℝ}
    (hRef : 0 < ∫ p, (uTrue p.1 p.2) ^ 2 ∂(μX.prod μZ))
    (hInt : Integrable (fun p : Euc[d] × Euc[K] ↦ (uApprox p.1 p.2 - uTrue p.1 p.2) ^ 2)
      (μX.prod μZ)) :
    stochasticRelL2Error μX μZ uTrue uApprox = 0 ↔
      (fun p : Euc[d] × Euc[K] ↦ uApprox p.1 p.2) =ᵐ[μX.prod μZ] (fun p ↦ uTrue p.1 p.2) := by
  rw [stochasticRelL2Error_def, div_eq_zero_iff, or_iff_left hRef.ne',
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hInt]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with p hp using sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  · filter_upwards [h] with p hp using by simp [hp]
end ProbabilisticDeepRitz

/-! ### Minibatch SGD and Pathwise Sample Gradient Unbiasedness -/

section MinibatchSGD

section MinibatchAvg
variable {Θ Sample : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
/-- Empirical minibatch gradient average (totalized to `0` at `M = 0`). -/
noncomputable def minibatchGradAvg (M : ℕ) (g : Θ → Sample → Θ) (θ : Θ) (batch : Fin M → Sample) :
    Θ := (M : ℝ)⁻¹ • ∑ m : Fin M, g θ (batch m)
lemma minibatchGradAvg_def (M : ℕ) (g : Θ → Sample → Θ) (θ : Θ) (batch : Fin M → Sample) :
    minibatchGradAvg M g θ batch = (M : ℝ)⁻¹ • ∑ m : Fin M, g θ (batch m) := rfl
@[simp, grind =] lemma minibatchGradAvg_zero (g : Θ → Sample → Θ) (θ : Θ) (batch : Fin 0 → Sample) :
    minibatchGradAvg 0 g θ batch = 0 := by simp [minibatchGradAvg_def]
@[simp, grind =] lemma minibatchGradAvg_one (g : Θ → Sample → Θ) (θ : Θ) (batch : Fin 1 → Sample) :
    minibatchGradAvg 1 g θ batch = g θ (batch 0) := by simp [minibatchGradAvg_def]
/-- For `1 ≤ M`, `minibatchGradAvg` of a constant estimator equals that constant vector. -/
theorem minibatchGradAvg_const {M : ℕ} (hM : 1 ≤ M) (v θ : Θ) (batch : Fin M → Sample) :
    minibatchGradAvg M (fun _ _ ↦ v) θ batch = v := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [minibatchGradAvg_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hMne, one_smul]
end MinibatchAvg

section SGDIteration
variable {Θ Sample : Type*} [AddCommGroup Θ] [Module ℝ Θ]
/-- Single parameter update step $\theta - \eta \bar{g}$ of stochastic gradient descent. -/
def sgdStep (η : ℝ) (θ gBar : Θ) : Θ := θ - η • gBar
lemma sgdStep_def (η : ℝ) (θ gBar : Θ) : sgdStep η θ gBar = θ - η • gBar := rfl
@[simp, grind =] lemma sgdStep_zero_lr (θ gBar : Θ) : sgdStep 0 θ gBar = θ := by simp [sgdStep_def]
@[simp, grind =] lemma sgdStep_zero_grad (η : ℝ) (θ : Θ) : sgdStep η θ 0 = θ := by
  simp [sgdStep_def]
/-- Minibatch SGD trajectory iterating `sgdStep` along `η : ℕ → ℝ` and `batches`. -/
noncomputable def sgdTrajectory (M : ℕ) (g : Θ → Sample → Θ) (η : ℕ → ℝ)
    (batches : ℕ → Fin M → Sample) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | n + 1 =>
      let θn := sgdTrajectory M g η batches θ₀ n
      sgdStep (η n) θn (minibatchGradAvg M g θn (batches n))
@[simp, grind =] lemma sgdTrajectory_zero (M : ℕ) (g : Θ → Sample → Θ) (η : ℕ → ℝ)
    (batches : ℕ → Fin M → Sample) (θ₀ : Θ) : sgdTrajectory M g η batches θ₀ 0 = θ₀ := rfl
@[simp, grind =] lemma sgdTrajectory_succ (M : ℕ) (g : Θ → Sample → Θ) (η : ℕ → ℝ)
    (batches : ℕ → Fin M → Sample) (θ₀ : Θ) (n : ℕ) :
    sgdTrajectory M g η batches θ₀ (n + 1) = sgdStep (η n) (sgdTrajectory M g η batches θ₀ n)
      (minibatchGradAvg M g (sgdTrajectory M g η batches θ₀ n) (batches n)) := rfl
end SGDIteration

section HilbertSGD
variable {Θ Sample Ω : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [MeasurableSpace Ω] (P : Measure Ω)

/-- **Unbiasedness of the minibatch gradient estimator** for `1 ≤ M`. -/
theorem integral_minibatchGradAvg_eq {M : ℕ} (hM : 1 ≤ M)
    {g : Θ → Sample → Θ} {θ gradJ : Θ} {batchRV : Fin M → Ω → Sample}
    (hInt : ∀ m : Fin M, Integrable (fun ω ↦ g θ (batchRV m ω)) P)
    (hMean : ∀ m : Fin M, ∫ ω, g θ (batchRV m ω) ∂P = gradJ) :
    ∫ ω, minibatchGradAvg M g θ (fun m ↦ batchRV m ω) ∂P = gradJ := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [minibatchGradAvg_def]
  rw [integral_smul, integral_finsetSum _ fun m _ ↦ hInt m]
  simp_rw [hMean, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hMne, one_smul]

variable [CompleteSpace Θ]

/-- **$1/M$ Variance reduction for minibatch gradient estimation** under pairwise independence. -/
theorem integral_norm_minibatchGradAvg_sub_sq_eq [MeasurableSpace Θ] [BorelSpace Θ]
    [IsProbabilityMeasure P] {M : ℕ} (hM : 1 ≤ M) {g : Θ → Sample → Θ} {θ gradJ : Θ} {σSq : ℝ}
    {batchRV : Fin M → Ω → Sample}
    (hIndep : Pairwise fun m₁ m₂ : Fin M ↦
      IndepFun (fun ω ↦ g θ (batchRV m₁ ω)) (fun ω ↦ g θ (batchRV m₂ ω)) P)
    (hMem : ∀ m : Fin M, MemLp (fun ω ↦ g θ (batchRV m ω)) 2 P)
    (hMean : ∀ m : Fin M, ∫ ω, g θ (batchRV m ω) ∂P = gradJ)
    (hVar : ∀ m : Fin M, ∫ ω, ‖g θ (batchRV m ω) - gradJ‖ ^ 2 ∂P = σSq) :
    ∫ ω, ‖minibatchGradAvg M g θ (fun m ↦ batchRV m ω) - gradJ‖ ^ 2 ∂P = σSq / (M : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hEq : ∀ ω, minibatchGradAvg M g θ (fun m ↦ batchRV m ω) =
      TauCeti.finiteMean ℝ (fun m : Fin M ↦ g θ (batchRV m ω)) := fun ω ↦ by
    rw [minibatchGradAvg_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  simp_rw [hEq]
  simpa [Fintype.card_fin] using
    TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq hMem hMean hIndep hVar
/-- **$1/M$ Variance reduction** when `batchRV` satisfies `iIndepFun` and `g θ` is measurable. -/
theorem integral_norm_minibatchGradAvg_sub_sq_eq_of_iIndepFun
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Sample] [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {g : Θ → Sample → Θ} {θ gradJ : Θ} {σSq : ℝ}
    {batchRV : Fin M → Ω → Sample} (hIndep : iIndepFun batchRV P) (hg : Measurable (g θ))
    (hMem : ∀ m : Fin M, MemLp (fun ω ↦ g θ (batchRV m ω)) 2 P)
    (hMean : ∀ m : Fin M, ∫ ω, g θ (batchRV m ω) ∂P = gradJ)
    (hVar : ∀ m : Fin M, ∫ ω, ‖g θ (batchRV m ω) - gradJ‖ ^ 2 ∂P = σSq) :
    ∫ ω, ‖minibatchGradAvg M g θ (fun m ↦ batchRV m ω) - gradJ‖ ^ 2 ∂P = σSq / (M : ℝ) :=
  integral_norm_minibatchGradAvg_sub_sq_eq P hM
    (fun _ _ hij ↦ (hIndep.indepFun hij).comp hg hg) hMem hMean hVar
/-- **One-step expected squared-distance identity for SGD** in a real Hilbert space. -/
theorem integral_norm_sgdStep_sub_sq [IsProbabilityMeasure P]
    (η : ℝ) (θ θStar gradJ : Θ) {gBar : Ω → Θ}
    (hgBar : MemLp gBar 2 P) (hMean : ∫ ω, gBar ω ∂P = gradJ) :
    ∫ ω, ‖sgdStep η θ (gBar ω) - θStar‖ ^ 2 ∂P =
      ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, gradJ⟫ + η ^ 2 * ∫ ω, ‖gBar ω‖ ^ 2 ∂P := by
  have hInt : Integrable gBar P := hgBar.integrable one_le_two
  have hSqInt : Integrable (fun ω ↦ ‖gBar ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hgBar.aestronglyMeasurable).mp hgBar
  have hInnerInt : Integrable (fun ω ↦ ⟪θ - θStar, gBar ω⟫) P :=
    (innerSL ℝ (θ - θStar)).integrable_comp hInt
  have hInnerEq : ∫ ω, ⟪θ - θStar, gBar ω⟫ ∂P = ⟪θ - θStar, gradJ⟫ := by
    have h := (innerSL ℝ (θ - θStar)).integral_comp_comm hInt
    change ∫ ω, ⟪θ - θStar, gBar ω⟫ ∂P = ⟪θ - θStar, ∫ ω, gBar ω ∂P⟫ at h; rwa [hMean] at h
  have hexp : ∀ ω, ‖sgdStep η θ (gBar ω) - θStar‖ ^ 2 =
      (‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, gBar ω⟫) + η ^ 2 * ‖gBar ω‖ ^ 2 := fun ω ↦ by
    have hsub : sgdStep η θ (gBar ω) - θStar = (θ - θStar) - η • gBar ω := by
      rw [sgdStep_def, sub_right_comm]
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hSub2 : Integrable (fun ω ↦ 2 * η * ⟪θ - θStar, gBar ω⟫) P := hInnerInt.const_mul _
  have hTerm1 : Integrable (fun ω ↦ ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, gBar ω⟫) P :=
    (integrable_const _).sub hSub2
  have hTerm2 : Integrable (fun ω ↦ η ^ 2 * ‖gBar ω‖ ^ 2) P := hSqInt.const_mul _
  simp_rw [hexp]
  rw [integral_add hTerm1 hTerm2, integral_sub (integrable_const _) hSub2, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul, hInnerEq]
end HilbertSGD

section SampleGradient
variable {Θ : Type*} {P d K : ℕ} (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ) (κ : Euc[d] → Euc[K] → ℝ)
  (β : ℝ) (uParam : Θ → Euc[d] → Euc[K] → ℝ) (θ : Θ)

/-- Single-sample Deep-Ritz loss for sample triple `w = (x, s, z)`. -/
noncomputable def sampleDeepRitzLoss (w : Euc[d] × Euc[d] × Euc[K]) : ℝ :=
  I w.1 (uParam θ w.1 w.2.2) (gradient (fun y ↦ uParam θ y w.2.2) w.1) (κ w.1 w.2.2) +
    β * (uParam θ w.2.1 w.2.2) ^ 2
lemma sampleDeepRitzLoss_def (w : Euc[d] × Euc[d] × Euc[K]) :
    sampleDeepRitzLoss I κ β uParam θ w =
      I w.1 (uParam θ w.1 w.2.2) (gradient (fun y ↦ uParam θ y w.2.2) w.1) (κ w.1 w.2.2) +
        β * (uParam θ w.2.1 w.2.2) ^ 2 := rfl
@[simp, grind =] lemma sampleDeepRitzLoss_mk (x s : Euc[d]) (z : Euc[K]) :
    sampleDeepRitzLoss I κ β uParam θ (x, s, z) =
      I x (uParam θ x z) (gradient (fun y ↦ uParam θ y z) x) (κ x z) +
        β * (uParam θ s z) ^ 2 := rfl
/-- Expectation of `sampleDeepRitzLoss` over `μX.prod (μS.prod μZ)` equals
`penalizedDeepRitzLoss`. -/
theorem integral_sampleDeepRitzLoss_eq_penalizedDeepRitzLoss
    (μX μS : Measure Euc[d]) [IsProbabilityMeasure μX] [IsProbabilityMeasure μS]
    (μZ : Measure Euc[K]) [SFinite μZ]
    (hBulk : Integrable (fun p : Euc[d] × Euc[K] ↦
      I p.1 (uParam θ p.1 p.2) (gradient (fun y ↦ uParam θ y p.2) p.1) (κ p.1 p.2)) (μX.prod μZ))
    (hBdry : Integrable (fun p : Euc[d] × Euc[K] ↦ (uParam θ p.1 p.2) ^ 2) (μS.prod μZ)) :
    ∫ w, sampleDeepRitzLoss I κ β uParam θ w ∂(μX.prod (μS.prod μZ)) =
      penalizedDeepRitzLoss μX μS μZ I κ β (uParam θ) := by
  let gBulk : Euc[d] × Euc[K] → ℝ :=
    fun p ↦ I p.1 (uParam θ p.1 p.2) (gradient (fun y ↦ uParam θ y p.2) p.1) (κ p.1 p.2)
  let projXZ : Euc[d] × Euc[d] × Euc[K] → Euc[d] × Euc[K] := fun w ↦ (w.1, w.2.2)
  have hmpFst : MeasurePreserving Prod.fst (μX.prod μS) μX := ⟨measurable_fst, by simp⟩
  have hmpXZ : MeasurePreserving projXZ (μX.prod (μS.prod μZ)) (μX.prod μZ) :=
    (hmpFst.prod (MeasurePreserving.id μZ)).comp
      ((measurePreserving_prodAssoc μX μS μZ).symm MeasurableEquiv.prodAssoc)
  have hInt1 : Integrable (fun w ↦ gBulk (projXZ w)) (μX.prod (μS.prod μZ)) :=
    hmpXZ.integrable_comp_of_integrable hBulk
  have hInt2 : Integrable (fun w : Euc[d] × Euc[d] × Euc[K] ↦ β * (uParam θ w.2.1 w.2.2) ^ 2)
      (μX.prod (μS.prod μZ)) := (hBdry.const_mul β).comp_snd μX
  have hBulkEq : ∫ w, gBulk (projXZ w) ∂(μX.prod (μS.prod μZ)) = ∫ p, gBulk p ∂(μX.prod μZ) := by
    have hm : AEStronglyMeasurable gBulk ((μX.prod (μS.prod μZ)).map projXZ) := by
      rw [hmpXZ.map_eq]; exact hBulk.aestronglyMeasurable
    rw [← integral_map hmpXZ.measurable.aemeasurable hm, hmpXZ.map_eq]
  change ∫ w, (gBulk (projXZ w) + β * (uParam θ w.2.1 w.2.2) ^ 2) ∂(μX.prod (μS.prod μZ)) = _
  rw [integral_add hInt1 hInt2, hBulkEq,
    integral_fun_snd (fun p : Euc[d] × Euc[K] ↦ β * (uParam θ p.1 p.2) ^ 2),
    probReal_univ, one_smul, integral_const_mul, penalizedDeepRitzLoss_def,
    probabilisticRitzLoss_def]
end SampleGradient

/-- **Pathwise sample gradient unbiasedness**: under local Lipschitz domination on parameter space
`ℝ^P`, the parameter gradient of the expected Deep-Ritz sample loss equals the expectation of the
pathwise sample parameter gradient. -/
theorem gradient_integral_sampleDeepRitzLoss_eq {P d K : ℕ}
    (ν : Measure (Euc[d] × Euc[d] × Euc[K])) (I : Euc[d] → ℝ → Euc[d] → ℝ → ℝ)
    (κ : Euc[d] → Euc[K] → ℝ) (β : ℝ) (uParam : Euc[P] → Euc[d] → Euc[K] → ℝ) (θ : Euc[P])
    {s : Set Euc[P]} {bound : Euc[d] × Euc[d] × Euc[K] → ℝ} (hs : s ∈ 𝓝 θ)
    (hMeas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (sampleDeepRitzLoss I κ β uParam θ') ν)
    (hInt : Integrable (sampleDeepRitzLoss I κ β uParam θ) ν)
    (hGradMeas : AEStronglyMeasurable
      (fun w ↦ gradient (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) θ) ν)
    (hLip : ∀ᵐ w ∂ν, LipschitzOnWith (Real.nnabs (bound w))
      (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) s)
    (hBoundInt : Integrable bound ν)
    (hDiff : ∀ᵐ w ∂ν, DifferentiableAt ℝ (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) θ) :
    gradient (fun θ' ↦ ∫ w, sampleDeepRitzLoss I κ β uParam θ' w ∂ν) θ =
      ∫ w, gradient (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) θ ∂ν := by
  let toD := InnerProductSpace.toDual ℝ Euc[P]
  let F' := fun w ↦ toD (gradient (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) θ)
  have hF'Meas : AEStronglyMeasurable F' ν := toD.continuous.comp_aestronglyMeasurable hGradMeas
  have hHasFDeriv : ∀ᵐ w ∂ν,
      HasFDerivAt (fun θ' ↦ sampleDeepRitzLoss I κ β uParam θ' w) (F' w) θ := by
    filter_upwards [hDiff] with w hw using hw.hasGradientAt.hasFDerivAt
  obtain ⟨hF'Int, hIntDeriv⟩ :=
    hasFDerivAt_integral_of_dominated_loc_of_lip hs hMeas hInt hF'Meas hLip hBoundInt hHasFDeriv
  rw [gradient, hIntDeriv.fderiv]
  have hcomm :=
    (toD.symm.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm hF'Int
  exact hcomm.symm.trans (integral_congr_ae (Eventually.of_forall fun w ↦ toD.symm_apply_apply _))

/-- Non-degenerate two-realization stochastic instantiation on `EuclideanSpace ℝ (Fin 2)` verifying
all hypotheses of `gradient_integral_sampleDeepRitzLoss_eq` with a quadratic elliptic Lagrangian,
positive boundary penalty `β = 1`, non-constant random coefficient, and nonzero gradient. -/
theorem exists_sampleDeepRitzLoss_gradient_commute_finTwo :
    ∃ (ν : Measure (Euc[1] × Euc[1] × Euc[1])) (I : Euc[1] → ℝ → Euc[1] → ℝ → ℝ)
      (κ : Euc[1] → Euc[1] → ℝ) (uParam : Euc[2] → Euc[1] → Euc[1] → ℝ) (θ : Euc[2]),
      IsProbabilityMeasure ν ∧
      gradient (fun θ' ↦ ∫ w, sampleDeepRitzLoss I κ 1 uParam θ' w ∂ν) θ =
        ∫ w, gradient (fun θ' ↦ sampleDeepRitzLoss I κ 1 uParam θ' w) θ ∂ν ∧
      gradient (fun θ' ↦ ∫ w, sampleDeepRitzLoss I κ 1 uParam θ' w ∂ν) θ ≠ 0 := by
  let pt0 : Euc[1] := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let pt1 : Euc[1] := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let w₀ := (pt1, pt1, pt0); let w₁ := (pt1, pt1, pt1)
  let ν := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac w₀ + Measure.dirac w₁)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.smul_apply, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  let I : Euc[1] → ℝ → Euc[1] → ℝ → ℝ := fun _ _ g kv ↦ (1 / 2 : ℝ) * kv * ‖g‖ ^ 2
  let κ : Euc[1] → Euc[1] → ℝ := fun _ z ↦ 1 + (z 0) ^ 2
  let uParam : Euc[2] → Euc[1] → Euc[1] → ℝ := fun θ x z ↦ θ 0 * x 0 + θ 1 * z 0
  let θ₀ : Euc[2] := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hgrad_x : ∀ θ x z, ‖gradient (fun y : Euc[1] ↦ uParam θ y z) x‖ ^ 2 = (θ 0) ^ 2 := by
    intro θ x z
    let pX : Euc[1] →L[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
    let Lx : Euc[1] →L[ℝ] ℝ := (θ 0) • pX
    have hfd : HasFDerivAt (fun y : Euc[1] ↦ uParam θ y z) Lx x := by
      simpa [uParam, Lx, pX] using (Lx.hasFDerivAt (x := x)).add_const (θ 1 * z 0)
    have hdual : Lx = InnerProductSpace.toDual ℝ Euc[1] (WithLp.toLp 2 (fun _ ↦ θ 0)) := by
      ext v; simp [Lx, pX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [gradient, hfd.fderiv, hdual, LinearIsometryEquiv.symm_apply_apply,
      EuclideanSpace.real_norm_sq_eq]; simp
  have hsample : ∀ θ w, sampleDeepRitzLoss I κ 1 uParam θ w =
      (1 / 2 : ℝ) * (1 + (w.2.2 0) ^ 2) * (θ 0) ^ 2 + (θ 0 * w.2.1 0 + θ 1 * w.2.2 0) ^ 2 :=
    fun θ w ↦ by simp [sampleDeepRitzLoss_def, I, κ, uParam, hgrad_x]
  have hc0 : ContDiff ℝ ⊤ (fun θ' : Euc[2] ↦ θ' 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (PiLp.contDiff_ofLp (p := 2))
  have hc1 : ContDiff ℝ ⊤ (fun θ' : Euc[2] ↦ θ' 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (PiLp.contDiff_ofLp (p := 2))
  have hcd : ∀ w, ContDiff ℝ ⊤ (fun θ' ↦ sampleDeepRitzLoss I κ 1 uParam θ' w) := fun w ↦ by
    simp_rw [hsample]
    exact (contDiff_const.mul (hc0.pow 2)).add
      (((hc0.mul contDiff_const).add (hc1.mul contDiff_const)).pow 2)
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hLipPt : ∀ w, ∃ C : ℝ≥0, LipschitzOnWith C
      (fun θ' ↦ sampleDeepRitzLoss I κ 1 uParam θ' w) (Metric.closedBall θ₀ 1) := fun w ↦ by
    have hcont : ContinuousOn
        (fun θ' ↦ ‖fderiv ℝ (fun τ ↦ sampleDeepRitzLoss I κ 1 uParam τ w) θ'‖₊)
        (Metric.closedBall θ₀ 1) := ((hcd w).continuous_fderiv htop).nnNorm.continuousOn
    obtain ⟨_, _, hmax⟩ :=
      (isCompact_closedBall θ₀ 1).exists_isMaxOn (Metric.nonempty_closedBall.mpr zero_le_one) hcont
    exact ⟨_, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun θ' _ ↦ (hcd w).differentiable htop θ') (fun _ hθ' ↦ hmax hθ') (convex_closedBall θ₀ 1)⟩
  obtain ⟨C₀, hL₀⟩ := hLipPt w₀; obtain ⟨C₁, hL₁⟩ := hLipPt w₁
  let C : ℝ≥0 := max C₀ C₁
  have hae_two : ∀ {Q : _ → Prop}, Q w₀ → Q w₁ → ∀ᵐ w ∂ν, Q w := fun hQ₀ hQ₁ ↦ by
    rw [ae_iff]
    refine measure_mono_null (t := ({w₀, w₁} : Set _)ᶜ) (fun w hw h ↦ ?_) (by simp [ν])
    rcases h with rfl | rfl <;> exact hw ‹_›
  have hmeas_ν : ∀ {E : Type} [NormedAddCommGroup E] (f : _ → E),
      AEStronglyMeasurable f ν := fun _ ↦
    (aestronglyMeasurable_dirac.add_measure aestronglyMeasurable_dirac).smul_measure _
  have hint_ν : ∀ f : _ → ℝ, Integrable f ν := fun _ ↦
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure (by simp)
  have hcomm : gradient (fun θ' ↦ ∫ w, sampleDeepRitzLoss I κ 1 uParam θ' w ∂ν) θ₀ =
      ∫ w, gradient (fun θ' ↦ sampleDeepRitzLoss I κ 1 uParam θ' w) θ₀ ∂ν :=
    gradient_integral_sampleDeepRitzLoss_eq ν I κ 1 uParam θ₀
      (s := Metric.closedBall θ₀ 1) (bound := fun _ ↦ (C : ℝ))
      (Metric.closedBall_mem_nhds θ₀ zero_lt_one)
      (Eventually.of_forall fun _ ↦ hmeas_ν _) (hint_ν _) (hmeas_ν _)
      (hae_two
        (by simpa [Real.nnabs_of_nonneg C.coe_nonneg] using hL₀.weaken (le_max_left C₀ C₁))
        (by simpa [Real.nnabs_of_nonneg C.coe_nonneg] using hL₁.weaken (le_max_right C₀ C₁)))
      (integrable_const _)
      (hae_two ((hcd w₀).differentiable htop θ₀) ((hcd w₁).differentiable htop θ₀))
  refine ⟨ν, I, κ, uParam, θ₀, hprob, hcomm, fun hzero ↦ ?_⟩
  let gObj : Euc[2] → ℝ := fun θ' ↦ (1 / 2 : ℝ) * ((5 / 2 : ℝ) * (θ' 0) ^ 2 + (θ' 0 + θ' 1) ^ 2)
  have hint_eq : (fun θ' ↦ ∫ w, sampleDeepRitzLoss I κ 1 uParam θ' w ∂ν) = gObj := by
    ext θ'
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, hsample, hsample]
    simp [gObj, w₀, w₁, pt0, pt1, smul_eq_mul]; ring
  rw [hint_eq] at hzero
  have hgDiff : DifferentiableAt ℝ gObj θ₀ :=
    (contDiff_const.mul ((contDiff_const.mul (hc0.pow 2)).add ((hc0.add hc1).pow 2))).differentiable
      htop θ₀
  have hfd0 : HasFDerivAt gObj (0 : Euc[2] →L[ℝ] ℝ) ((1 : ℝ) • θ₀) := by
    rw [one_smul]; have h1 := hgDiff.hasGradientAt; rw [hzero] at h1; simpa using h1.hasFDerivAt
  have hd0 : HasDerivAt (fun t : ℝ ↦ gObj (t • θ₀)) (0 : ℝ) (1 : ℝ) := by
    simpa [Function.comp_def] using
      hfd0.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const θ₀)
  have hray : (fun t : ℝ ↦ gObj (t • θ₀)) = fun t ↦ (13 / 4 : ℝ) * t ^ 2 := by
    ext t; simp [gObj, θ₀]; ring
  rw [hray] at hd0
  have hd1 : HasDerivAt (fun t : ℝ ↦ (13 / 4 : ℝ) * t ^ 2) (13 / 2 : ℝ) (1 : ℝ) := by
    simpa only [sq] using (((hasDerivAt_id' (1 : ℝ)).fun_mul (hasDerivAt_id' 1)).const_mul (13 / 4))
      |>.congr_deriv (by norm_num)
  have heq := hd1.unique hd0; norm_num at heq

end MinibatchSGD

end Papers.arxiv_2206_00867
