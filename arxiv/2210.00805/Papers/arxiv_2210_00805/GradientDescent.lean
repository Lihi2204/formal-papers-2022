module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Gradient Descent Dynamics and Assumptions A–B

Formalization of the training objective, perturbed gradient descent step, full training sequence,
canonical product probability spaces, and Assumptions A and B from Section 2 (`setup.tex`) of
Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`).

## Main declarations

- Empirical risk & square loss (`setup.tex:82–90`): `empiricalRisk`, `empiricalRisk_def`,
  `empiricalRisk_zero`, `squareLoss`, `squareLoss_def`, `squareLoss_nonneg`, `deriv_squareLoss`.
- Line segments & gradient descent step (`\label{def:GD}`, `setup.tex:93–128`): `LineSegment`,
  `LineSegment.eval`, `LineSegment.set`, `LineSegment.lipschitzWith_eval`,
  `LineSegment.coordAffineMap`, `LineSegment.coordLeftInv`, `preact`, `preact_one`, `preact_succ`,
  `preact_length`, `continuous_preact`, `actMask`, `backpropDeltaSample`,
  `backpropDeltaSample_length`, `backpropDeltaSample_step`, `exactBiasUpdate`,
  `exactBiasUpdate_def`, `exactWeightUpdate`, `exactWeightUpdate_def`, `gdUpdateLayer`,
  `gdUpdateLayer_def`, `gdUpdateStep`, `dims_gdUpdateStep`, `inDim_gdUpdateStep`,
  `outDim_gdUpdateStep`, `length_gdUpdateStep`, `dimAt_gdUpdateStep`, `hasPosDims_gdUpdateStep`,
  `layerAt_gdUpdateStep`, `gdUpdateStep_layerAt_bias_decomp`,
  `gdUpdateStep_layerAt_bias_decomp_of_one_le`.
- Full iteration sequence (`\label{def:finaldef}`, `setup.tex:153–159`): `gdTrainSeq`,
  `gdTrainSeq_zero`, `gdTrainSeq_one`, `gdTrainSeq_succ_of_one_le`, `dims_gdTrainSeq`,
  `inDim_gdTrainSeq`, `outDim_gdTrainSeq`, `length_gdTrainSeq`, `dimAt_gdTrainSeq`,
  `hasPosDims_gdTrainSeq`.
- Product probability spaces: `StepNoiseIdx`, `StepSampleSpace`, `stepBiasNoise`,
  `stepBiasNoise_def`, `stepWeightNoise`, `stepWeightNoise_def`, `stepMeasure`,
  `isProbabilityMeasure_stepMeasure`, `iIndepFun_stepMeasure`, `hasLaw_stepMeasure`,
  `FullSampleSpace`, `fullMeasure`, `isProbabilityMeasure_fullMeasure`, `iIndepFun_fullMeasure`.
- Assumptions A & B (`\label{assum:a}`, `setup.tex:163–172`): `dagger`,
  `dagger_abs`, `AssumptionA`, `AssumptionB`.

## Source correspondence

From `setup.tex`:

- Lines 82–90: `empiricalRisk`, `squareLoss`, `deriv_squareLoss`.
- `\label{def:GD}` (lines 93–128): `LineSegment`, `preact`, `actMask`, `backpropDeltaSample`,
  `exactBiasUpdate`, `exactWeightUpdate`, `gdUpdateLayer`, `gdUpdateStep`,
  `gdUpdateStep_layerAt_bias_decomp`.
- `\label{def:finaldef}` (lines 153–159): `gdTrainSeq`, `gdTrainSeq_one`,
  `gdTrainSeq_succ_of_one_le`.
- `\label{assum:a}` (lines 163–168): `dagger`, `dagger_abs`, `AssumptionA`.
- `\label{assum:b}` (lines 170–172): `AssumptionB`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Empirical Risk and Square Loss -/

section RiskAndLoss

/-- Empirical risk `(1 / M) ∑_{i=1}^M ℓ(y_i, ŷ_i)` on `M` scalar targets and predictions
(`setup.tex:84–88`). -/
noncomputable def empiricalRisk {M : ℕ} (ell : ℝ → ℝ → ℝ) (y yHat : Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ell (y i) (yHat i)

lemma empiricalRisk_def {M : ℕ} (ell : ℝ → ℝ → ℝ) (y yHat : Fin M → ℝ) :
    empiricalRisk ell y yHat = (M : ℝ)⁻¹ * ∑ i : Fin M, ell (y i) (yHat i) := by
  unfold empiricalRisk; rfl

@[simp]
lemma empiricalRisk_zero (ell : ℝ → ℝ → ℝ) (y yHat : Fin 0 → ℝ) :
    empiricalRisk ell y yHat = 0 := by
  simp [empiricalRisk_def]

/-- Scalar square loss `ℓ(y, y') = (y - y')^2` (`setup.tex:82`). -/
def squareLoss (y y' : ℝ) : ℝ := (y - y') ^ 2

lemma squareLoss_def (y y' : ℝ) : squareLoss y y' = (y - y') ^ 2 := by
  unfold squareLoss; rfl

lemma squareLoss_nonneg (y y' : ℝ) : 0 ≤ squareLoss y y' := by
  rw [squareLoss_def]; exact sq_nonneg (y - y')

/-- Derivative of `y' ↦ (y - y')^2` is `-2 * (y - y')`. -/
theorem deriv_squareLoss (y y' : ℝ) : deriv (squareLoss y) y' = -2 * (y - y') := by
  have heq : squareLoss y = fun t ↦ (y - t) ^ 2 := funext (squareLoss_def y)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ y - t) (-1) y' := by
    simpa using (hasDerivAt_id y').const_sub y
  have h2 : HasDerivAt (fun t : ℝ ↦ (y - t) ^ 2)
      (((2 : ℕ) : ℝ) * (y - y') ^ (2 - 1) * (-1)) y' := h1.pow 2
  rw [h2.deriv]
  norm_num

end RiskAndLoss

/-! ### 2. Line Segments, Preactivations, and Perturbed Gradient Descent Step -/

section GradientDescentStep

/-- Unit-speed line segment `{base + t • dir | t ∈ [0, len]}` of positive length `len` in
`EuclideanSpace ℝ (Fin d)` (`\label{def:GD}`, `setup.tex:94`, `theory.tex:41`). -/
@[ext]
structure LineSegment (d : ℕ) where
  /-- Starting endpoint of the segment. -/
  base : EuclideanSpace ℝ (Fin d)
  /-- Unit direction vector of the segment. -/
  dir : EuclideanSpace ℝ (Fin d)
  /-- Positive Euclidean length of the segment. -/
  len : ℝ
  /-- Unit-norm condition `‖dir‖ = 1`. -/
  dir_norm : ‖dir‖ = 1
  /-- Strict positivity `0 < len`. -/
  len_pos : 0 < len

namespace LineSegment

/-- Affine arc-length parametrization `t ↦ base + t • dir` of a line segment. -/
def eval {d : ℕ} (γ : LineSegment d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  γ.base + t • γ.dir

lemma eval_def {d : ℕ} (γ : LineSegment d) (t : ℝ) : γ.eval t = γ.base + t • γ.dir := by
  unfold eval; rfl

@[simp]
lemma eval_zero {d : ℕ} (γ : LineSegment d) : γ.eval 0 = γ.base := by
  simp [eval_def]

/-- Image set `{base + t • dir | t ∈ [0, len]}` of a line segment. -/
def set {d : ℕ} (γ : LineSegment d) : Set (EuclideanSpace ℝ (Fin d)) :=
  γ.eval '' Set.Icc 0 γ.len

lemma mem_set_iff {d : ℕ} (γ : LineSegment d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ γ.set ↔ ∃ t ∈ Set.Icc 0 γ.len, γ.eval t = x := by
  unfold set; exact Iff.rfl

/-- Arc-length parametrization `γ.eval` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_eval {d : ℕ} (γ : LineSegment d) : LipschitzWith 1 γ.eval := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, eval_def]
  have hsub : γ.base + s • γ.dir - (γ.base + t • γ.dir) = (s - t) • γ.dir := by
    rw [sub_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, γ.dir_norm, mul_one]

/-- Coordinate-space affine map `t ↦ (γ.eval t).ofLp` into `Fin d → ℝ`. -/
def coordAffineMap {d : ℕ} (γ : LineSegment d) : ℝ →ᵃ[ℝ] (Fin d → ℝ) where
  toFun t := (γ.eval t).ofLp
  linear :=
    { toFun := fun t ↦ (t • γ.dir).ofLp
      map_add' := fun s t ↦ by ext i; simp [add_smul]
      map_smul' := fun c t ↦ by ext i; simp [mul_smul] }
  map_vadd' v t := by
    ext i
    simp [eval_def, add_smul, add_left_comm]

@[simp]
lemma coordAffineMap_apply {d : ℕ} (γ : LineSegment d) (t : ℝ) :
    γ.coordAffineMap t = (γ.eval t).ofLp := by
  unfold coordAffineMap; rfl

/-- Coordinate-space affine left inverse `x ↦ ∑ i, γ.dir.ofLp i * (x i - γ.base.ofLp i)`
satisfying `γ.coordLeftInv (γ.coordAffineMap t) = t`. -/
def coordLeftInv {d : ℕ} (γ : LineSegment d) : (Fin d → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := ∑ i : Fin d, γ.dir.ofLp i * (x i - γ.base.ofLp i)
  linear :=
    { toFun := fun x ↦ ∑ i : Fin d, γ.dir.ofLp i * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_vadd' v x := by
    simp only [vadd_eq_add, Pi.add_apply]
    change (∑ i : Fin d, γ.dir.ofLp i * (x i + v i - γ.base.ofLp i)) =
      (∑ i : Fin d, γ.dir.ofLp i * x i) + ∑ i : Fin d, γ.dir.ofLp i * (v i - γ.base.ofLp i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- `γ.coordLeftInv` is a global left inverse of `γ.coordAffineMap`. -/
theorem coordLeftInv_coordAffineMap {d : ℕ} (γ : LineSegment d) (t : ℝ) :
    γ.coordLeftInv (γ.coordAffineMap t) = t := by
  have hnorm : ∑ i : Fin d, γ.dir.ofLp i ^ 2 = 1 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) γ.dir_norm
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  simp only [coordLeftInv, coordAffineMap_apply, eval_def, AffineMap.coe_mk, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  calc ∑ i : Fin d, γ.dir.ofLp i * (t * γ.dir.ofLp i)
      = t * ∑ i : Fin d, γ.dir.ofLp i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = t := by rw [hnorm, mul_one]

end LineSegment

/-- Preactivation vector `R(Φ_j)(x) ∈ ℝ^{N_j}` at layer `j` (`1 ≤ j ≤ Φ.length`) under ReLU
activation (`\label{def:GD}`, `setup.tex:103, 127`). -/
def preact (Φ : ANN) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length)
    (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt j) → ℝ :=
  (Φ.prefix j).realizeAt relu (ANN.inDim_prefix Φ j) (ANN.outDim_prefix Φ hj1 hj2) x

/-- First-layer preactivation equals `x ↦ A_1 x + b_1`. -/
theorem preact_one (Φ : ANN) (x : Fin Φ.inDim → ℝ) :
    preact Φ 1 le_rfl Φ.one_le_length x = (Φ.layerAt 0).eval x :=
  ANN.prefix_one_realize Φ relu x

/-- Layer-to-layer recursion `R(Φ_{j+1})(x) = A_{j+1} ϱ(R(Φ_j)(x)) + b_{j+1}` for
`1 ≤ j < Φ.length`. -/
theorem preact_succ (Φ : ANN) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    preact Φ (j + 1) (by omega) hj2 x =
      (Φ.layerAt j).eval (multidimAct relu (preact Φ j hj1 hj2.le x)) :=
  ANN.prefix_succ_realize Φ relu hj1 hj2 x

/-- Full-depth preactivation equals the network realization `Φ.realize relu x`. -/
theorem preact_length (Φ : ANN) (x : Fin Φ.inDim → ℝ) :
    preact Φ Φ.length Φ.one_le_length le_rfl x = castVec Φ.dimAt_length (Φ.realize relu x) := by
  ext i
  simp only [preact, ANN.realizeAt_def, castVec_apply]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [ANN.prefix_length]
  intro _ _
  rfl

/-- Preactivation `preact Φ j hj1 hj2` is continuous in `x`. -/
theorem continuous_preact (Φ : ANN) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length) :
    Continuous (preact Φ j hj1 hj2) :=
  ANN.continuous_realizeAt (Φ.prefix j) continuous_relu
    (ANN.inDim_prefix Φ j) (ANN.outDim_prefix Φ hj1 hj2)

/-- Binary ReLU activity indicator `I_j(x) ∈ {0, 1}^{N_j}` with `(I_j(x))_k = 1` iff
`R(Φ_j)(x)_k ≥ 0` (`\label{def:GD}`, `setup.tex:103`). -/
noncomputable def actMask (Φ : ANN) (j : ℕ) (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt j) → ℝ :=
  if h : 1 ≤ j ∧ j ≤ Φ.length then
    fun k ↦ if 0 ≤ preact Φ j h.1 h.2 x k then 1 else 0
  else 0

lemma actMask_of_mem {Φ : ANN} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length)
    (x : Fin Φ.inDim → ℝ) (k : Fin (Φ.dimAt j)) :
    actMask Φ j x k = if 0 ≤ preact Φ j hj1 hj2 x k then 1 else 0 := by
  simp [actMask, hj1, hj2]

private noncomputable def backpropDeltaDown (Φ : ANN) (ell : ℝ → ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (y : ℝ) : (m : ℕ) → Fin (Φ.dimAt (Φ.length - m)) → ℝ
  | 0, _ =>
      if h : 0 < Φ.outDim then deriv (ell y) (Φ.realize relu x ⟨0, h⟩) else 0
  | m + 1, k =>
    if hm : m + 1 < Φ.length then
      let j := Φ.length - (m + 1)
      let δNext := backpropDeltaDown Φ ell x y m
      actMask Φ j x k *
        ∑ r : Fin (Φ.dimAt (Φ.length - m)),
          (Φ.layerAt j).weight (r.cast (by congr 1; omega)) k * δNext r
    else 0

/-- Per-sample backpropagation sensitivity `u_{j,i}^b ∈ ℝ^{N_j}` at layer `j`
(`1 ≤ j ≤ Φ.length`) for sample `(x, y)` (`\label{eq:defuellbis}`, `setup.tex:101–103`). -/
noncomputable def backpropDeltaSample (Φ : ANN) (ell : ℝ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (y : ℝ) (j : ℕ) : Fin (Φ.dimAt j) → ℝ :=
  if h : 1 ≤ j ∧ j ≤ Φ.length then
    castVec (show Φ.dimAt j = Φ.dimAt (Φ.length - (Φ.length - j)) by congr 1; omega)
      (backpropDeltaDown Φ ell x y (Φ.length - j))
  else 0

/-- Terminal backpropagation sensitivity at layer `j = Φ.length` equals `∂₂ ℓ(y, R(Φ)(x)_0)`
when `0 < Φ.outDim`. -/
theorem backpropDeltaSample_length (Φ : ANN) (ell : ℝ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (y : ℝ) (h0 : 0 < Φ.outDim) (k : Fin (Φ.dimAt Φ.length)) :
    backpropDeltaSample Φ ell x y Φ.length k =
      deriv (ell y) (Φ.realize relu x ⟨0, h0⟩) := by
  have h1 := Φ.one_le_length
  simp only [backpropDeltaSample, h1, le_rfl, and_self, ↓reduceDIte, castVec_apply]
  generalize_proofs hp
  revert hp
  rw [Nat.sub_self]
  intro _
  simp [backpropDeltaDown, h0]

private lemma backpropDeltaDown_succ (Φ : ANN) (ell : ℝ → ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (y : ℝ) {m : ℕ} (hm : m + 1 < Φ.length)
    (k : Fin (Φ.dimAt (Φ.length - (m + 1)))) :
    backpropDeltaDown Φ ell x y (m + 1) k =
      actMask Φ (Φ.length - (m + 1)) x k *
        ∑ r : Fin (Φ.dimAt (Φ.length - m)),
          (Φ.layerAt (Φ.length - (m + 1))).weight (r.cast (by congr 1; omega)) k *
            backpropDeltaDown Φ ell x y m r := by
  simp [backpropDeltaDown, hm]

/-- Backward recursion for `backpropDeltaSample` from layer `j + 1` to layer `j`
(`1 ≤ j < Φ.length`). -/
theorem backpropDeltaSample_step (Φ : ANN) (ell : ℝ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (y : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < Φ.length) (k : Fin (Φ.dimAt j)) :
    backpropDeltaSample Φ ell x y j k =
      actMask Φ j x k *
        ∑ r : Fin (Φ.dimAt (j + 1)),
          (Φ.layerAt j).weight r k * backpropDeltaSample Φ ell x y (j + 1) r := by
  have haux : ∀ (m j' : ℕ) (hm : m + 1 < Φ.length) (hj' : j' = Φ.length - (m + 1))
      (k : Fin (Φ.dimAt j')),
      backpropDeltaDown Φ ell x y (m + 1) (k.cast (congrArg Φ.dimAt hj')) =
        actMask Φ j' x k *
          ∑ r : Fin (Φ.dimAt (j' + 1)),
            (Φ.layerAt j').weight r k *
              backpropDeltaDown Φ ell x y m
                (r.cast (congrArg Φ.dimAt (by omega : j' + 1 = Φ.length - m))) := by
    intro m j' hm hj' k
    subst hj'
    rw [backpropDeltaDown_succ Φ ell x y hm]
    congr 1
    refine (Fintype.sum_equiv
      (finCongr (congrArg Φ.dimAt (by omega : Φ.length - (m + 1) + 1 = Φ.length - m)))
      _ _ fun r ↦ ?_).symm
    simp [finCongr_apply]
  have hsub : Φ.length - j = (Φ.length - (j + 1)) + 1 := by omega
  have hm_lt : Φ.length - (j + 1) + 1 < Φ.length := by omega
  simp only [backpropDeltaSample, hj1, hj2.le, show 1 ≤ j + 1 by omega,
    show j + 1 ≤ Φ.length by omega, and_self, ↓reduceDIte, castVec_apply]
  generalize_proofs hp1 hp2
  revert hp1
  rw [hsub]
  intro hp1
  exact haux (Φ.length - (j + 1)) j hm_lt (by omega) k

/-- Exact gradient descent update `u_j^b = (1 / M) ∑_{i=1}^M u_{j,i}^b` of the biases in layer
`j` (`\label{eq:defuellb}`, `setup.tex:100`). -/
noncomputable def exactBiasUpdate (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (j : ℕ) : Fin (Φ.dimAt j) → ℝ :=
  fun k ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, backpropDeltaSample Φ ell (X i) (Y i) j k

lemma exactBiasUpdate_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (j : ℕ) :
    exactBiasUpdate Φ ell X Y j =
      fun k ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, backpropDeltaSample Φ ell (X i) (Y i) j k := by
  unfold exactBiasUpdate; rfl

private def prevPostAct (Φ : ANN) (j : ℕ) (x : Fin Φ.inDim → ℝ) : Fin (Φ.dimAt (j - 1)) → ℝ :=
  if h1 : j = 1 then
    castVec (by subst h1; exact Φ.dimAt_zero) x
  else if h2 : 2 ≤ j ∧ j ≤ Φ.length then
    multidimAct relu (preact Φ (j - 1) (by omega) (by omega) x)
  else 0

/-- Exact gradient descent update `U_j^w = (1 / M) ∑_{i=1}^M u_{j,i}^b ϱ(R(Φ_{j-1})(x_i))^T`
of the weight matrix in layer `j` (`\label{def:GD}`, `setup.tex:105`). -/
noncomputable def exactWeightUpdate (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (j : ℕ) :
    Matrix (Fin (Φ.dimAt j)) (Fin (Φ.dimAt (j - 1))) ℝ :=
  Matrix.of fun k m ↦
    (M : ℝ)⁻¹ * ∑ i : Fin M,
      backpropDeltaSample Φ ell (X i) (Y i) j k * prevPostAct Φ j (X i) m

lemma exactWeightUpdate_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (j : ℕ) :
    exactWeightUpdate Φ ell X Y j =
      Matrix.of fun k m ↦
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          backpropDeltaSample Φ ell (X i) (Y i) j k *
            (if h1 : j = 1 then
              castVec (by subst h1; exact Φ.dimAt_zero) (X i)
            else if h2 : 2 ≤ j ∧ j ≤ Φ.length then
              multidimAct relu (preact Φ (j - 1) (by omega) (by omega) (X i))
            else 0) m := by
  unfold exactWeightUpdate prevPostAct; rfl

/-- First-layer exact weight update uses the raw input `X i` (`\label{def:GD}`, `setup.tex:105`). -/
theorem exactWeightUpdate_one (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ)
    (k : Fin (Φ.dimAt 1)) (m : Fin (Φ.dimAt 0)) :
    exactWeightUpdate Φ ell X Y 1 k m =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        backpropDeltaSample Φ ell (X i) (Y i) 1 k * X i (m.cast Φ.dimAt_zero) := by
  simp [exactWeightUpdate, prevPostAct]

/-- Higher-layer (`2 ≤ j ≤ Φ.length`) exact weight update uses `relu` of `preact Φ (j - 1)`. -/
theorem exactWeightUpdate_of_two_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ Φ.length)
    (k : Fin (Φ.dimAt j)) (m : Fin (Φ.dimAt (j - 1))) :
    exactWeightUpdate Φ ell X Y j k m =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        backpropDeltaSample Φ ell (X i) (Y i) j k *
          relu (preact Φ (j - 1) (by omega) (by omega) (X i) m) := by
  have hne : j ≠ 1 := by omega
  simp [exactWeightUpdate, prevPostAct, hne, hj1, hj2]

private def mapChainLayers :
    {m n : ℕ} → (c : ANNChain m n) →
    ((l : ℕ) → l < c.length → AffineLayer (c.dimAt l) (c.dimAt (l + 1))) →
    ANNChain m n
  | _, _, ANNChain.single _, f => ANNChain.single (f 0 (by simp))
  | _, _, ANNChain.cons _ tail, f =>
    ANNChain.cons (f 0 (by simp))
      (mapChainLayers tail fun l hl ↦
        f (l + 1) (by rw [ANNChain.length_cons]; exact Nat.add_lt_add_right hl 1))

private lemma dims_mapChainLayers :
    ∀ {m n : ℕ} (c : ANNChain m n)
      (f : (l : ℕ) → l < c.length → AffineLayer (c.dimAt l) (c.dimAt (l + 1))),
      (mapChainLayers c f).dims = c.dims
  | _, _, ANNChain.single _, _ => rfl
  | _, _, ANNChain.cons _ tail, f => by
    simp only [mapChainLayers, ANNChain.dims]
    congr 1
    exact dims_mapChainLayers tail _

private lemma layerAt_mapChainLayers :
    ∀ {m n : ℕ} (c : ANNChain m n)
      (f : (l : ℕ) → l < c.length → AffineLayer (c.dimAt l) (c.dimAt (l + 1)))
      (l : ℕ) (hl : l < c.length),
      (mapChainLayers c f).layerAt l =
        (f l hl).cast
          (by rw [ANNChain.dimAt_eq_getD, ANNChain.dimAt_eq_getD, dims_mapChainLayers])
          (by rw [ANNChain.dimAt_eq_getD, ANNChain.dimAt_eq_getD, dims_mapChainLayers])
  | _, _, ANNChain.single _, f, 0, _ => rfl
  | _, _, ANNChain.single _, _, l + 1, hl => by simp at hl
  | _, _, ANNChain.cons _ _, f, 0, _ => rfl
  | _, _, ANNChain.cons _ tail, f, l + 1, hl => by
    simp only [ANNChain.length_cons] at hl
    exact layerAt_mapChainLayers tail _ l (by omega)

/-- Updated `l`-th affine layer `(Â_{l+1}, b̂_{l+1})` of a perturbed gradient descent step
(`\label{def:GD}`, `setup.tex:109–121`). -/
noncomputable def gdUpdateLayer (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    (l : ℕ) (hl : l < Φ.length) : AffineLayer (Φ.dimAt l) (Φ.dimAt (l + 1)) where
  weight := Matrix.of fun k m ↦
    (Φ.layerAt l).weight k m -
      lam * (1 + eps ⟨l, hl⟩ * θw ⟨l, hl⟩ k) * exactWeightUpdate Φ ell X Y (l + 1) k m
  bias := fun k ↦
    (Φ.layerAt l).bias k -
      lam * (1 + eps ⟨l, hl⟩ * θb ⟨l, hl⟩ k) * exactBiasUpdate Φ ell X Y (l + 1) k

lemma gdUpdateLayer_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    (l : ℕ) (hl : l < Φ.length) :
    gdUpdateLayer Φ ell X Y lam eps θb θw l hl =
      { weight := Matrix.of fun k m ↦
          (Φ.layerAt l).weight k m -
            lam * (1 + eps ⟨l, hl⟩ * θw ⟨l, hl⟩ k) * exactWeightUpdate Φ ell X Y (l + 1) k m
        bias := fun k ↦
          (Φ.layerAt l).bias k -
            lam * (1 + eps ⟨l, hl⟩ * θb ⟨l, hl⟩ k) * exactBiasUpdate Φ ell X Y (l + 1) k } := by
  unfold gdUpdateLayer; rfl

/-- One perturbed gradient descent update `Φ̂^ε` of `Φ` (`\label{def:GD}`, `setup.tex:123–126`). -/
noncomputable def gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) : ANN :=
  ⟨Φ.inDim, Φ.outDim, mapChainLayers Φ.chain (gdUpdateLayer Φ ell X Y lam eps θb θw)⟩

/-- `gdUpdateStep` preserves the layer dimension list `Φ.dims`. -/
@[simp]
theorem dims_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).dims = Φ.dims :=
  dims_mapChainLayers Φ.chain _

/-- `gdUpdateStep` preserves the input dimension `Φ.inDim`. -/
@[simp]
theorem inDim_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).inDim = Φ.inDim :=
  ANN.inDim_eq_of_dims_eq (dims_gdUpdateStep Φ ell X Y lam eps θb θw)

/-- `gdUpdateStep` preserves the output dimension `Φ.outDim`. -/
@[simp]
theorem outDim_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).outDim = Φ.outDim :=
  ANN.outDim_eq_of_dims_eq (dims_gdUpdateStep Φ ell X Y lam eps θb θw)

/-- `gdUpdateStep` preserves the network depth `Φ.length`. -/
@[simp]
theorem length_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).length = Φ.length :=
  ANN.length_eq_of_dims_eq (dims_gdUpdateStep Φ ell X Y lam eps θb θw)

/-- `gdUpdateStep` preserves every layer dimension `Φ.dimAt k`. -/
@[simp]
theorem dimAt_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (k : ℕ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).dimAt k = Φ.dimAt k :=
  ANN.dimAt_eq_of_dims_eq (dims_gdUpdateStep Φ ell X Y lam eps θb θw) k

/-- `gdUpdateStep` preserves strict positivity of layer dimensions `Φ.HasPosDims`. -/
@[simp]
theorem hasPosDims_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).HasPosDims ↔ Φ.HasPosDims := by
  rw [ANN.hasPosDims_def, dims_gdUpdateStep, ← ANN.hasPosDims_def]

/-- Layer `l < Φ.length` of `gdUpdateStep` equals `gdUpdateLayer` up to dimension transport. -/
theorem layerAt_gdUpdateStep (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    (l : ℕ) (hl : l < Φ.length) :
    (gdUpdateStep Φ ell X Y lam eps θb θw).layerAt l =
      (gdUpdateLayer Φ ell X Y lam eps θb θw l hl).cast
        (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw l).symm
        (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (l + 1)).symm :=
  layerAt_mapChainLayers Φ.chain (gdUpdateLayer Φ ell X Y lam eps θb θw) l hl

/-- Perturbed bias decomposition `b̂_{l+1,k} = b_{l+1,k} - λ u_{l+1,k} - λ ε_l θ^b_{l,k} u_{l+1,k}`
at layer `l : Fin Φ.length` (`\label{eq:pertbiasweight}`, `setup.tex:120`, `appendix.tex:203`). -/
theorem gdUpdateStep_layerAt_bias_decomp (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    (l : Fin Φ.length) (k : Fin (Φ.dimAt (l + 1))) :
    ((gdUpdateStep Φ ell X Y lam eps θb θw).layerAt l).bias
        (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (l + 1)).symm) =
      (Φ.layerAt l).bias k -
        lam * exactBiasUpdate Φ ell X Y (l + 1) k -
        lam * eps l * θb l k * exactBiasUpdate Φ ell X Y (l + 1) k := by
  rw [layerAt_gdUpdateStep Φ ell X Y lam eps θb θw l l.2, AffineLayer.bias_cast]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, gdUpdateLayer]
  ring

/-- 1-indexed (`1 ≤ j ≤ Φ.length`) variant of `gdUpdateStep_layerAt_bias_decomp`. -/
theorem gdUpdateStep_layerAt_bias_decomp_of_one_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ Φ.length) (k : Fin (Φ.dimAt (j - 1 + 1))) :
    ((gdUpdateStep Φ ell X Y lam eps θb θw).layerAt (j - 1)).bias
        (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (j - 1 + 1)).symm) =
      (Φ.layerAt (j - 1)).bias k -
        lam * exactBiasUpdate Φ ell X Y (j - 1 + 1) k -
        lam * eps ⟨j - 1, by omega⟩ * θb ⟨j - 1, by omega⟩ k *
          exactBiasUpdate Φ ell X Y (j - 1 + 1) k :=
  gdUpdateStep_layerAt_bias_decomp Φ ell X Y lam eps θb θw ⟨j - 1, by omega⟩ k

end GradientDescentStep

/-! ### 3. Full Perturbed Gradient Descent Training Sequence -/

section TrainingSequence

private noncomputable def gdUpdateStepSameArch (Φ Ψ : ANN)
    (hin : Ψ.inDim = Φ.inDim) (hlen : Ψ.length = Φ.length)
    (hdim : ∀ k, Ψ.dimAt k = Φ.dimAt k)
    (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) : ANN :=
  gdUpdateStep Ψ ell (fun i ↦ castVec hin (X i)) Y lam
    (fun l ↦ eps ⟨l.1, hlen ▸ l.2⟩)
    (fun l k ↦ θb ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))
    (fun l k ↦ θw ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))

private noncomputable def gdTrainSeqAux (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    ℕ → {Ψ : ANN // Ψ.dims = Φ.dims}
  | 0 => ⟨Φ, rfl⟩
  | 1 => ⟨Φ, rfl⟩
  | n + 2 =>
    let prev := gdTrainSeqAux Φ ell X Y lamSeq eps θb θw (n + 1)
    let next := gdUpdateStepSameArch Φ prev.1
      (ANN.inDim_eq_of_dims_eq prev.2)
      (ANN.length_eq_of_dims_eq prev.2)
      (ANN.dimAt_eq_of_dims_eq prev.2)
      ell X Y (lamSeq (n + 1)) eps (θb (n + 1)) (θw (n + 1))
    ⟨next, (dims_gdUpdateStep _ _ _ _ _ _ _ _).trans prev.2⟩

/-- Full 1-indexed perturbed gradient descent training sequence `(Φ̂^{ε, n})_{n ≥ 1}` with
initialization `Φ̂^{ε, 1} = Φ` and step update `Φ̂^{ε, n+1}` using `lamSeq n` for `n ≥ 1`
(`\label{def:finaldef}`, `setup.tex:143–149`). -/
noncomputable def gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) : ANN :=
  (gdTrainSeqAux Φ ell X Y lamSeq eps θb θw n).1

@[simp]
lemma gdTrainSeq_zero (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    gdTrainSeq Φ ell X Y lamSeq eps θb θw 0 = Φ := by
  simp [gdTrainSeq, gdTrainSeqAux]

@[simp]
lemma gdTrainSeq_one (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    gdTrainSeq Φ ell X Y lamSeq eps θb θw 1 = Φ := by
  simp [gdTrainSeq, gdTrainSeqAux]

/-- Every iterate of `gdTrainSeq` preserves `Φ.dims`. -/
@[simp]
theorem dims_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).dims = Φ.dims :=
  (gdTrainSeqAux Φ ell X Y lamSeq eps θb θw n).2

/-- Every iterate of `gdTrainSeq` preserves `Φ.inDim`. -/
@[simp]
theorem inDim_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).inDim = Φ.inDim :=
  ANN.inDim_eq_of_dims_eq (dims_gdTrainSeq Φ ell X Y lamSeq eps θb θw n)

/-- Every iterate of `gdTrainSeq` preserves `Φ.outDim`. -/
@[simp]
theorem outDim_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).outDim = Φ.outDim :=
  ANN.outDim_eq_of_dims_eq (dims_gdTrainSeq Φ ell X Y lamSeq eps θb θw n)

/-- Every iterate of `gdTrainSeq` preserves `Φ.length`. -/
@[simp]
theorem length_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).length = Φ.length :=
  ANN.length_eq_of_dims_eq (dims_gdTrainSeq Φ ell X Y lamSeq eps θb θw n)

/-- Every iterate of `gdTrainSeq` preserves `Φ.dimAt k`. -/
@[simp]
theorem dimAt_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n k : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).dimAt k = Φ.dimAt k :=
  ANN.dimAt_eq_of_dims_eq (dims_gdTrainSeq Φ ell X Y lamSeq eps θb θw n) k

/-- Every iterate of `gdTrainSeq` preserves `Φ.HasPosDims`. -/
@[simp]
theorem hasPosDims_gdTrainSeq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) (n : ℕ) :
    (gdTrainSeq Φ ell X Y lamSeq eps θb θw n).HasPosDims ↔ Φ.HasPosDims := by
  rw [ANN.hasPosDims_def, dims_gdTrainSeq, ← ANN.hasPosDims_def]

/-- For every `n ≥ 1`, `gdTrainSeq ... (n + 1)` is the single-step perturbed gradient descent
update of `gdTrainSeq ... n` with step size `lamSeq n` (`\label{def:finaldef}`,
`setup.tex:147`). -/
theorem gdTrainSeq_succ_of_one_le (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb θw : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    gdTrainSeq Φ ell X Y lamSeq eps θb θw (n + 1) =
      let prev := gdTrainSeq Φ ell X Y lamSeq eps θb θw n
      gdUpdateStep prev ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps θb θw n) (X i))
        Y (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps θb θw n) ▸ l.2⟩)
        (fun l k ↦ θb n ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps θb θw n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps θb θw n (l.1 + 1))))
        (fun l k ↦ θw n ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps θb θw n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps θb θw n (l.1 + 1)))) := by
  rcases n with _ | m
  · omega
  · simp [gdTrainSeq, gdTrainSeqAux, gdUpdateStepSameArch]

end TrainingSequence

/-! ### 4. Canonical Product Probability Spaces and Independence -/

section ProbabilitySpaces

/-- Index type for independent scalar noise variables `(Θ_j^b)_{k}, (Θ_j^w)_{k}` in a single
gradient descent step (`\label{def:GD}`, `setup.tex:107`). -/
abbrev StepNoiseIdx (Φ : ANN) : Type :=
  Σ l : Fin Φ.length, Bool × Fin (Φ.dimAt (l + 1))

/-- Sample space of scalar perturbations for a single gradient descent step. -/
abbrev StepSampleSpace (Φ : ANN) : Type :=
  StepNoiseIdx Φ → ℝ

/-- Bias perturbation diagonal `Θ^b` extracted from a single-step sample `ω`. -/
def stepBiasNoise {Φ : ANN} (ω : StepSampleSpace Φ)
    (l : Fin Φ.length) (k : Fin (Φ.dimAt (l + 1))) : ℝ :=
  ω ⟨l, (false, k)⟩

lemma stepBiasNoise_def {Φ : ANN} (ω : StepSampleSpace Φ)
    (l : Fin Φ.length) (k : Fin (Φ.dimAt (l + 1))) :
    stepBiasNoise ω l k = ω ⟨l, (false, k)⟩ := by
  unfold stepBiasNoise; rfl

/-- Weight perturbation diagonal `Θ^w` extracted from a single-step sample `ω`. -/
def stepWeightNoise {Φ : ANN} (ω : StepSampleSpace Φ)
    (l : Fin Φ.length) (k : Fin (Φ.dimAt (l + 1))) : ℝ :=
  ω ⟨l, (true, k)⟩

lemma stepWeightNoise_def {Φ : ANN} (ω : StepSampleSpace Φ)
    (l : Fin Φ.length) (k : Fin (Φ.dimAt (l + 1))) :
    stepWeightNoise ω l k = ω ⟨l, (true, k)⟩ := by
  unfold stepWeightNoise; rfl

/-- Canonical product uniform probability measure on `[-1/2, 1/2]` for a single gradient
descent step (`\label{def:GD}`, `setup.tex:107`). -/
noncomputable def stepMeasure (Φ : ANN) : Measure (StepSampleSpace Φ) :=
  Measure.pi fun _ ↦ uniformMeasure (-1 / 2) (1 / 2)

/-- `stepMeasure Φ` is a probability measure. -/
scoped instance isProbabilityMeasure_stepMeasure (Φ : ANN) :
    IsProbabilityMeasure (stepMeasure Φ) := by
  have : IsProbabilityMeasure (uniformMeasure (-1 / 2) (1 / 2)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  dsimp [stepMeasure]
  infer_instance

/-- All scalar perturbation coordinates in `stepMeasure Φ` are jointly independent. -/
theorem iIndepFun_stepMeasure (Φ : ANN) :
    iIndepFun (fun idx (ω : StepSampleSpace Φ) ↦ ω idx) (stepMeasure Φ) := by
  have : IsProbabilityMeasure (uniformMeasure (-1 / 2) (1 / 2)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate of `stepMeasure Φ` has law `uniformMeasure (-1/2) (1/2)`. -/
theorem hasLaw_stepMeasure (Φ : ANN) (idx : StepNoiseIdx Φ) :
    HasLaw (fun ω : StepSampleSpace Φ ↦ ω idx)
      (uniformMeasure (-1 / 2) (1 / 2)) (stepMeasure Φ) where
  aemeasurable := (measurable_pi_apply idx).aemeasurable
  map_eq := by
    have hprob : IsProbabilityMeasure (uniformMeasure (-1 / 2) (1 / 2)) :=
      isProbabilityMeasure_uniformMeasure (by norm_num)
    change (stepMeasure Φ).map (Function.eval idx) = uniformMeasure (-1 / 2) (1 / 2)
    rw [stepMeasure, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]

/-- Sample space of infinite sequences of single-step perturbations across training iterations. -/
abbrev FullSampleSpace (Φ : ANN) : Type :=
  ℕ → StepSampleSpace Φ

/-- Canonical infinite product probability measure across all training steps
(`\label{def:finaldef}`, `setup.tex:155`). -/
noncomputable def fullMeasure (Φ : ANN) : Measure (FullSampleSpace Φ) :=
  Measure.infinitePi fun _ ↦ stepMeasure Φ

/-- `fullMeasure Φ` is a probability measure. -/
scoped instance isProbabilityMeasure_fullMeasure (Φ : ANN) :
    IsProbabilityMeasure (fullMeasure Φ) := by
  dsimp [fullMeasure]
  infer_instance

/-- Stepwise perturbation vectors `(ω n)_{n ∈ ℕ}` are jointly independent under `fullMeasure Φ`. -/
theorem iIndepFun_fullMeasure (Φ : ANN) :
    iIndepFun (fun n (ω : FullSampleSpace Φ) ↦ ω n) (fullMeasure Φ) :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

end ProbabilitySpaces

/-! ### 5. Assumptions A and B -/

section Assumptions

/-- Scalar pseudoinverse `x† = x⁻¹` for `x > 0` and `0` otherwise (`\label{assum:a}`,
`setup.tex:164`). -/
noncomputable def dagger (x : ℝ) : ℝ :=
  if 0 < x then x⁻¹ else 0

lemma dagger_def (x : ℝ) : dagger x = if 0 < x then x⁻¹ else 0 := by
  unfold dagger; rfl

@[simp]
lemma dagger_zero : dagger 0 = 0 := by simp [dagger_def]

lemma dagger_of_pos {x : ℝ} (hx : 0 < x) : dagger x = x⁻¹ := by simp [dagger_def, hx]

lemma dagger_nonneg (x : ℝ) : 0 ≤ dagger x := by
  rw [dagger_def]
  split_ifs with hx
  · exact inv_nonneg.mpr hx.le
  · exact le_rfl

/-- For every real `x`, `dagger |x| = |x|⁻¹` (using Mathlib's `0⁻¹ = 0`). -/
@[simp]
theorem dagger_abs (x : ℝ) : dagger |x| = |x|⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact dagger_of_pos (abs_pos.mpr hx)

/-- Assumption A on the perturbed gradient descent step (`\label{assum:a}`, `setup.tex:163–168`):
(1) `∑_{j=1}^{L-1} ∑_{k=1}^{N_j} |(u_j^b)_k|† ≤ N^ν c₀` with `N = Φ.dims.sum`, and
(2) whenever `(u_j^b)_k = 0`, the updated preactivation `(η̂_j(x))_k ≤ 0` for all `x ∈ Dom`. -/
def AssumptionA (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν c₀ : ℝ) (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) : Prop :=
  (∑ j : Fin (Φ.length - 1), ∑ k : Fin (Φ.dimAt (j + 1)),
      dagger |exactBiasUpdate Φ ell X Y (j + 1) k| ≤ (Φ.dims.sum : ℝ) ^ ν * c₀) ∧
    ∀ (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))),
      exactBiasUpdate Φ ell X Y (j + 1) k = 0 →
        ∀ x ∈ Dom,
          preact (gdUpdateStep Φ ell X Y lam eps θb θw) (j + 1)
            (by omega) (by rw [length_gdUpdateStep]; omega)
            (castVec (inDim_gdUpdateStep Φ ell X Y lam eps θb θw) x.ofLp)
            (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (j + 1)).symm) ≤ 0

/-- Assumption B on the perturbed gradient descent step (`\label{assum:b}`, `setup.tex:170–172`):
every hidden updated preactivation `x ↦ (η̂_j(x))_k` is `1`-Lipschitz on `Dom`. -/
def AssumptionB (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) : Prop :=
  ∀ (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))),
    LipschitzOnWith 1
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        preact (gdUpdateStep Φ ell X Y lam eps θb θw) (j + 1)
          (by omega) (by rw [length_gdUpdateStep]; omega)
          (castVec (inDim_gdUpdateStep Φ ell X Y lam eps θb θw) x.ofLp)
          (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (j + 1)).symm))
      Dom

lemma assumptionB_iff {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ} :
    AssumptionB Φ ell X Y lam eps Dom θb θw ↔
      ∀ (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))),
        LipschitzOnWith 1
          (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
            preact (gdUpdateStep Φ ell X Y lam eps θb θw) (j + 1)
              (by omega) (by rw [length_gdUpdateStep]; omega)
              (castVec (inDim_gdUpdateStep Φ ell X Y lam eps θb θw) x.ofLp)
              (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (j + 1)).symm))
          Dom :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2210_00805
