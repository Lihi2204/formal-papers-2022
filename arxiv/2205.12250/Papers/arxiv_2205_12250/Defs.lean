module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Core Definitions for Antisymmetrized Neural Networks

This module defines the basic mathematical objects and APIs used in the formalization of
Abrahamsen and Lin's analysis of explicitly antisymmetrized two-layer neural networks in Lean
with standard axioms.

## Main declarations

* Particle configuration spaces and norms: `Config`, `configInner`, `configNormSq`, `configNorm`,
  `configSupNorm`.
* Permutation actions and antisymmetrization: `permAct`, `IsAntisymmetric`, `antisym`.
* Envelope measures, weighted $L^2$ inner products, and two-layer neural networks: `prodMeasure`,
  `gaussEnv`, `rhoInner`, `rhoNormSq`, `singleNeuron`, `twoLayerNN`.
* Xavier/He initialization measures: `xavierHeSingleWMeasure`, `xavierHeWMeasure`,
  `xavierHeAMeasure`.
* Frequency-domain decompositions and activation classes: `highPass`, `lowPass`, `freqTail`,
  `tailDecay`, `HasFourierInversion`, `HasFourierInversionDeg`, `HasPolyOriginBound`,
  `HasUpperTailDecay`, `HasLowerTildeTailDecay`, `IsSmoothActivation`, `IsRoughActivation`,
  `IsGeneralizedRoughActivation`, `IsStrictGeneralizedRoughActivation`.
* Typical weights, separation, and overlap kernels: `IsTypicalSingleWeight`, `weightSep`,
  `IsTypicalSep`, `concreteDelta`, `IsTypicalWeightMat`, `singleFourier`, `multiFourier`,
  `overlapMatrix`, `overlapKernel`, `overlapLine`, `projMeasure`, `tailSup`.

## Source correspondence

* Particle configurations, antisymmetrization, product and Gaussian envelopes, weighted $L^2$
  inner product, and two-layer neural networks correspond to the problem setting of the source
  preprint (`arXiv:2205.12250v1`).
* High-pass/low-pass decompositions, frequency tail decay, smooth, rough, and generalized rough
  activations, and Xavier/He initialization correspond to the main results and generalized
  roughness sections of the source preprint.
* Typical weights, pair separation thresholds, un-normalized Fourier transforms, overlap matrices
  and kernels, projected distributions, and tail suprema correspond to the generic-weight and
  overlap-kernel sections of the source preprint.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Topology NNReal

/-! ### Particle Configuration Spaces and Norms -/

/-- Configuration space of `n` particles in `d`-dimensional Euclidean space. -/
abbrev Config (n d : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin d)

/-- Euclidean inner product on `n`-particle configurations `Fin n → EuclideanSpace ℝ (Fin d)`. -/
def configInner {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ⟪v i, w i⟫_ℝ

/-- Squared Euclidean norm on `n`-particle configurations. -/
def configNormSq {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ‖w i‖ ^ 2

/-- Euclidean norm on `n`-particle configurations. -/
def configNorm {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (configNormSq w)

/-- Entrywise supremum norm `‖w‖_∞` on `n`-particle configurations, guarded for `n = 0` or
`d = 0`. -/
def configSupNorm {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < n ∧ 0 < d then
    Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
      (fun p : Fin n × Fin d ↦ |(w p.1).ofLp p.2|)
  else 0

theorem configInner_def {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner v w = ∑ i : Fin n, ⟪v i, w i⟫_ℝ := rfl

theorem configNormSq_def {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq w = ∑ i : Fin n, ‖w i‖ ^ 2 := rfl

theorem configNorm_def {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNorm w = Real.sqrt (configNormSq w) := rfl

theorem configSupNorm_def {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configSupNorm w =
      if h : 0 < n ∧ 0 < d then
        Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
          (fun p : Fin n × Fin d ↦ |(w p.1).ofLp p.2|)
      else 0 := rfl

theorem configInner_comm {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner v w = configInner w v := by
  simp only [configInner_def, real_inner_comm]

@[simp]
theorem configInner_zero_left {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner 0 w = 0 := by
  simp [configInner]

@[simp]
theorem configInner_zero_right {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner v 0 = 0 := by
  simp [configInner]

theorem configInner_add_left {n d : ℕ} (u v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner (u + v) w = configInner u w + configInner v w := by
  simp [configInner, inner_add_left, Finset.sum_add_distrib]

theorem configInner_add_right {n d : ℕ} (u v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner u (v + w) = configInner u v + configInner u w := by
  simp [configInner, inner_add_right, Finset.sum_add_distrib]

theorem configInner_sub_left {n d : ℕ} (u v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner (u - v) w = configInner u w - configInner v w := by
  simp [configInner, inner_sub_left, Finset.sum_sub_distrib]

theorem configInner_sub_right {n d : ℕ} (u v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner u (v - w) = configInner u v - configInner u w := by
  simp [configInner, inner_sub_right, Finset.sum_sub_distrib]

@[simp]
theorem configInner_neg_left {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner (-v) w = -configInner v w := by
  simp [configInner]

@[simp]
theorem configInner_neg_right {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner v (-w) = -configInner v w := by
  simp [configInner]

theorem configInner_smul_left {n d : ℕ} (c : ℝ) (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner (c • v) w = c * configInner v w := by
  simp [configInner, real_inner_smul_left, Finset.mul_sum]

theorem configInner_smul_right {n d : ℕ} (c : ℝ) (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner v (c • w) = c * configInner v w := by
  simp [configInner, real_inner_smul_right, Finset.mul_sum]

theorem configInner_perm {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner (fun i ↦ v (π i)) (fun i ↦ w (π i)) = configInner v w := by
  simpa [configInner] using Equiv.sum_comp π (fun i ↦ ⟪v i, w i⟫_ℝ)

theorem configNormSq_nonneg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configNormSq w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem configNorm_nonneg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configNorm w :=
  Real.sqrt_nonneg _

theorem configInner_self_eq_configNormSq {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configInner w w = configNormSq w := by
  simp [configInner, configNormSq]

theorem configInner_self_nonneg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configInner w w := by
  rw [configInner_self_eq_configNormSq]
  exact configNormSq_nonneg w

@[simp]
theorem configNormSq_zero {n d : ℕ} :
    configNormSq (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [configNormSq]

@[simp]
theorem configNorm_zero {n d : ℕ} :
    configNorm (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [configNorm]

@[simp]
theorem configNorm_sq {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (configNorm w) ^ 2 = configNormSq w :=
  Real.sq_sqrt (configNormSq_nonneg w)

theorem configNormSq_neg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq (-w) = configNormSq w := by
  simp [configNormSq]

theorem configNorm_neg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNorm (-w) = configNorm w := by
  simp [configNorm, configNormSq_neg]

theorem configNormSq_smul {n d : ℕ} (c : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq (c • w) = c ^ 2 * configNormSq w := by
  simp [configNormSq, norm_smul, mul_pow, Finset.mul_sum]

theorem configNorm_smul {n d : ℕ} (c : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNorm (c • w) = |c| * configNorm w := by
  rw [configNorm, configNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← configNorm_def]

theorem configNormSq_add {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq (v + w) = configNormSq v + 2 * configInner v w + configNormSq w := by
  rw [← configInner_self_eq_configNormSq, configInner_add_left, configInner_add_right,
    configInner_add_right, configInner_comm w v, configInner_self_eq_configNormSq,
    configInner_self_eq_configNormSq]
  ring

theorem configNormSq_sub {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq (v - w) = configNormSq v - 2 * configInner v w + configNormSq w := by
  rw [sub_eq_add_neg, configNormSq_add, configInner_neg_right, configNormSq_neg]
  ring

theorem configNormSq_perm {n d : ℕ} (π : Equiv.Perm (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq (fun i ↦ w (π i)) = configNormSq w := by
  simpa [configNormSq] using Equiv.sum_comp π (fun i ↦ ‖w i‖ ^ 2)

theorem configNorm_perm {n d : ℕ} (π : Equiv.Perm (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNorm (fun i ↦ w (π i)) = configNorm w := by
  simp [configNorm, configNormSq_perm]

theorem abs_configInner_le {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    |configInner v w| ≤ configNorm v * configNorm w := by
  calc
    |configInner v w|
      ≤ ∑ i : Fin n, |⟪v i, w i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖v i‖ * ‖w i‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (v i) (w i)
    _ ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖w i‖)
    _ = configNorm v * configNorm w := rfl

theorem configInner_sq_le {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (configInner v w) ^ 2 ≤ configNormSq v * configNormSq w := by
  have h := abs_configInner_le v w
  have hsq : |configInner v w| ^ 2 ≤ (configNorm v * configNorm w) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, configNorm_sq, configNorm_sq] at hsq
  exact hsq

theorem configNorm_add_le {n d : ℕ} (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNorm (v + w) ≤ configNorm v + configNorm w := by
  rw [← Real.sqrt_sq (configNorm_nonneg (v + w)),
    ← Real.sqrt_sq (add_nonneg (configNorm_nonneg v) (configNorm_nonneg w))]
  refine Real.sqrt_le_sqrt ?_
  rw [configNorm_sq, configNormSq_add, add_sq, configNorm_sq, configNorm_sq]
  have hcs := le_trans (le_abs_self (configInner v w)) (abs_configInner_le v w)
  linarith

theorem configSupNorm_nonneg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ configSupNorm w := by
  rw [configSupNorm_def]
  split_ifs with h
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, h.1⟩, ⟨0, h.2⟩)) (abs_nonneg _)
  · exact le_rfl

@[simp]
theorem configSupNorm_zero {n d : ℕ} :
    configSupNorm (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [configSupNorm_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun p _ ↦ by simp
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, h.1⟩, ⟨0, h.2⟩)) (by simp)
  · rfl

theorem abs_coord_le_configSupNorm {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin d) :
    |(w i).ofLp j| ≤ configSupNorm w := by
  have h : 0 < n ∧ 0 < d := ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩
  rw [configSupNorm_def]
  split_ifs
  exact Finset.le_sup' (fun p : Fin n × Fin d ↦ |(w p.1).ofLp p.2|) (Finset.mem_univ (i, j))

theorem configSupNorm_smul {n d : ℕ} (c : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configSupNorm (c • w) = |c| * configSupNorm w := by
  rw [configSupNorm_def, configSupNorm_def]
  split_ifs with h
  · set s : Finset (Fin n × Fin d) := Finset.univ
    have hs : s.Nonempty := ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hs _ fun p _ ↦ ?_
      change |c * (w p.1).ofLp p.2| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun q : Fin n × Fin d ↦ |(w q.1).ofLp q.2|) (Finset.mem_univ p))
        (abs_nonneg c)
    · obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' hs
        (fun p : Fin n × Fin d ↦ |(w p.1).ofLp p.2|)
      rw [hq, ← abs_mul]
      exact Finset.le_sup' (fun p : Fin n × Fin d ↦ |((c • w) p.1).ofLp p.2|)
        (Finset.mem_univ q)
  · simp

theorem configNormSq_le_mul_configSupNorm_sq {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    configNormSq w ≤ (n * d : ℝ) * (configSupNorm w) ^ 2 := by
  rw [configNormSq_def]
  calc
    ∑ i : Fin n, ‖w i‖ ^ 2
      = ∑ i : Fin n, ∑ j : Fin d, ((w i).ofLp j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin d, (configSupNorm w) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_configSupNorm w i j) 2
    _ = (n * d : ℝ) * (configSupNorm w) ^ 2 := by
          simp [mul_assoc]

/-! ### Permutation Action and Antisymmetrization -/

/-- Left permutation action on functions of `n` particle arguments: `(π f)(x) = f(x_{π(1)}, …)`. -/
def permAct {n : ℕ} {α β : Type*} (π : Equiv.Perm (Fin n))
    (f : (Fin n → α) → β) (x : Fin n → α) : β :=
  f (fun i ↦ x (π i))

/-- Antisymmetry predicate on complex-valued `n`-particle functions. -/
def IsAntisymmetric {n : ℕ} {α : Type*} (f : (Fin n → α) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → α),
    permAct π f x = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x

/-- Explicit antisymmetrization operator `𝒜 f = (n!)^(-1/2) ∑_π sign(π) π(f)`. -/
noncomputable def antisym {n : ℕ} {α : Type*} (f : (Fin n → α) → ℂ) (x : Fin n → α) : ℂ :=
  ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
    ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x

theorem permAct_def {n : ℕ} {α β : Type*} (π : Equiv.Perm (Fin n))
    (f : (Fin n → α) → β) (x : Fin n → α) :
    permAct π f x = f (fun i ↦ x (π i)) := rfl

theorem isAntisymmetric_def {n : ℕ} {α : Type*} (f : (Fin n → α) → ℂ) :
    IsAntisymmetric f ↔
      ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → α),
        permAct π f x = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x := Iff.rfl

theorem antisym_def {n : ℕ} {α : Type*} (f : (Fin n → α) → ℂ) (x : Fin n → α) :
    antisym f x =
      ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
        ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x := rfl

@[simp]
theorem permAct_one {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) (x : Fin n → α) :
    permAct (1 : Equiv.Perm (Fin n)) f x = f x := rfl

theorem permAct_mul {n : ℕ} {α β : Type*} (π σ : Equiv.Perm (Fin n))
    (f : (Fin n → α) → β) (x : Fin n → α) :
    permAct π (permAct σ f) x = permAct (π * σ) f x := rfl

@[simp]
theorem permAct_add {n : ℕ} {α β : Type*} [Add β] (π : Equiv.Perm (Fin n))
    (f g : (Fin n → α) → β) (x : Fin n → α) :
    permAct π (f + g) x = permAct π f x + permAct π g x := rfl

@[simp]
theorem permAct_smul {n : ℕ} {α β γ : Type*} [SMul γ β] (π : Equiv.Perm (Fin n))
    (c : γ) (f : (Fin n → α) → β) (x : Fin n → α) :
    permAct π (c • f) x = c • permAct π f x := rfl

@[simp]
theorem permAct_const {n : ℕ} {α β : Type*} (π : Equiv.Perm (Fin n)) (c : β) (x : Fin n → α) :
    permAct π (fun _ ↦ c) x = c := rfl

@[simp]
theorem antisym_zero {n : ℕ} {α : Type*} :
    antisym (0 : (Fin n → α) → ℂ) = 0 := by
  ext x
  simp [antisym, permAct]

theorem antisym_add {n : ℕ} {α : Type*} (f g : (Fin n → α) → ℂ) :
    antisym (f + g) = antisym f + antisym g := by
  ext x
  simp only [antisym_def, Pi.add_apply, permAct_add, mul_add, Finset.sum_add_distrib]

theorem antisym_add_apply {n : ℕ} {α : Type*} (f g : (Fin n → α) → ℂ) (x : Fin n → α) :
    antisym (fun y ↦ f y + g y) x = antisym f x + antisym g x :=
  congrFun (antisym_add f g) x

theorem antisym_sub {n : ℕ} {α : Type*} (f g : (Fin n → α) → ℂ) :
    antisym (f - g) = antisym f - antisym g := by
  ext x
  simp only [antisym_def, Pi.sub_apply, permAct_def, mul_sub, Finset.sum_sub_distrib]

theorem antisym_smul {n : ℕ} {α : Type*} (c : ℂ) (f : (Fin n → α) → ℂ) :
    antisym (c • f) = c • antisym f := by
  ext x
  simp only [antisym_def, Pi.smul_apply, smul_eq_mul, permAct_smul]
  simp_rw [mul_left_comm _ c _, ← Finset.mul_sum]
  ring

theorem antisym_const_mul {n : ℕ} {α : Type*} (c : ℂ) (f : (Fin n → α) → ℂ) (x : Fin n → α) :
    antisym (fun y ↦ c * f y) x = c * antisym f x :=
  congrFun (antisym_smul c f) x

theorem antisym_sum {n : ℕ} {α ι : Type*} (s : Finset ι) (f : ι → (Fin n → α) → ℂ)
    (x : Fin n → α) :
    antisym (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, antisym (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [antisym_def]
  | insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      rw [antisym_add_apply, ih]

@[simp]
theorem permAct_antisym {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n))
    (f : (Fin n → α) → ℂ) (x : Fin n → α) :
    permAct π (antisym f) x = ((Equiv.Perm.sign π : ℤ) : ℂ) * antisym f x := by
  rw [permAct_def, antisym_def, antisym_def]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permAct (π * σ) f x) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * permAct τ f x := by
    rw [Finset.mul_sum]
    have hcomp :
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) * permAct (π * σ) f x)) =
          ∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign π : ℤ) : ℂ) * (((Equiv.Perm.sign τ : ℤ) : ℂ) * permAct τ f x) :=
      Equiv.sum_comp (Equiv.mulLeft π)
        (fun τ ↦ ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * permAct τ f x))
    rw [← hcomp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsign : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign (π * σ) : ℤ) =
        (Equiv.Perm.sign σ : ℤ) := by
      have hmul : Equiv.Perm.sign (π * σ) = Equiv.Perm.sign π * Equiv.Perm.sign σ :=
        Equiv.Perm.sign.map_mul π σ
      rw [hmul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * permAct (π * σ) f x
        = (((((Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign (π * σ) : ℤ)) : ℤ) : ℂ) *
            permAct (π * σ) f x) := by rw [hsign]
      _ = ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) * permAct (π * σ) f x) := by
            push_cast; ring
  calc
    ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permAct σ f (fun i ↦ x (π i))
      = ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * permAct (π * σ) f x := rfl
    _ = ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * (((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * permAct τ f x) := by
          rw [hsum]
    _ = ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
            ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℂ) * permAct τ f x) := by
          ring

theorem isAntisymmetric_antisym {n : ℕ} {α : Type*} (f : (Fin n → α) → ℂ) :
    IsAntisymmetric (antisym f) :=
  fun π x ↦ permAct_antisym π f x

theorem antisym_eq_zero_of_swap_eq {n : ℕ} {α : Type*} {f : (Fin n → α) → ℂ}
    {i j : Fin n} (hij : i ≠ j) (hswap : ∀ x, permAct (Equiv.swap i j) f x = f x) :
    antisym f = 0 := by
  ext x
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hτ : (Equiv.Perm.sign τ : ℤ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hij]
  let S : ℂ := ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x
  have hS : S = -S := by
    calc
      S = ∑ π : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) * permAct (π * τ) f x :=
          (Equiv.sum_comp (Equiv.mulRight τ)
            (fun π ↦ ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x)).symm
      _ = ∑ π : Equiv.Perm (Fin n), -(((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          have hp : permAct (π * τ) f x = permAct π f x := by
            rw [← permAct_mul, permAct_def]
            exact hswap _
          have hs : ((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) = -((Equiv.Perm.sign π : ℤ) : ℂ) := by
            rw [Equiv.Perm.sign.map_mul]
            push_cast [hτ]
            ring
          rw [hp, hs, neg_mul]
      _ = -S := by simp only [S, Finset.sum_neg_distrib]
  have hS0 : S = 0 := by
    have h2 : (2 : ℂ) * S = 0 := by
      calc
        (2 : ℂ) * S = S + S := two_mul S
        _ = 0 := eq_neg_iff_add_eq_zero.mp hS
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  simp [antisym_def, S, hS0]

theorem antisym_const {n : ℕ} {α : Type*} (hn : 2 ≤ n) (c : ℂ) :
    antisym (fun _ : Fin n → α ↦ c) = 0 :=
  antisym_eq_zero_of_swap_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (fun _ ↦ rfl)

/-! ### Envelope Measures, Weighted `L²` Inner Product, and Neural Networks -/

/-- Product measure `ρ_n = ρ^{⊗ n}` on `n`-particle configurations. -/
noncomputable def prodMeasure {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ ρ

/-- Standard Gaussian envelope `𝒩(0, I_d)` on `ℝ^d`. -/
noncomputable def gaussEnv (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))

theorem prodMeasure_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    prodMeasure (n := n) ρ = Measure.pi fun _ : Fin n ↦ ρ := rfl

theorem gaussEnv_def (d : ℕ) :
    gaussEnv d = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := rfl

scoped instance instIsProbabilityMeasure_prodMeasure {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (prodMeasure (n := n) ρ) := by
  rw [prodMeasure_def]
  infer_instance

scoped instance instIsProbabilityMeasure_gaussEnv (d : ℕ) : IsProbabilityMeasure (gaussEnv d) := by
  rw [gaussEnv_def]
  infer_instance

/-- Measurable equivalence permuting `n` particle coordinates in `Config n d`. -/
def permMeasurableEquiv (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) π).symm

@[simp]
theorem permMeasurableEquiv_apply (n d : ℕ) (π : Equiv.Perm (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    permMeasurableEquiv n d π x i = x (π i) := rfl

theorem measurePreserving_permMeasurableEquiv {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ] (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (permMeasurableEquiv n d π) (prodMeasure ρ) (prodMeasure ρ) :=
  (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ ρ) π).symm

theorem measurePreserving_permAct_prodMeasure {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ] (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ x (π i))
      (prodMeasure ρ) (prodMeasure ρ) :=
  measurePreserving_permMeasurableEquiv ρ π

/-- Weighted inner product `⟨f | g⟩_ρ = ∫ conj(f(x)) g(x) dρ_n(x)`. -/
def rhoInner {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : ℂ :=
  ∫ x, starRingEnd ℂ (f x) * g x ∂(prodMeasure ρ)

/-- Weighted squared `L²(ρ_n)` norm `‖f‖_ρ^2 = ∫ ‖f(x)‖^2 dρ_n(x)`. -/
def rhoNormSq {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂(prodMeasure ρ)

theorem rhoInner_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoInner ρ f g = ∫ x, starRingEnd ℂ (f x) * g x ∂(prodMeasure ρ) := rfl

theorem rhoNormSq_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoNormSq ρ f = ∫ x, ‖f x‖ ^ 2 ∂(prodMeasure ρ) := rfl

theorem rhoInner_self_eq_ofReal_rhoNormSq {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoInner ρ f f = ((rhoNormSq ρ f : ℝ) : ℂ) := by
  rw [rhoInner_def, rhoNormSq_def, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp [Complex.conj_mul']

theorem rhoNormSq_nonneg {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    0 ≤ rhoNormSq ρ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem rhoInner_conj_symm {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    starRingEnd ℂ (rhoInner ρ f g) = rhoInner ρ g f := by
  rw [rhoInner_def, rhoInner_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

theorem rhoInner_smul_left {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℂ) (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoInner ρ (fun x ↦ c * f x) g = starRingEnd ℂ c * rhoInner ρ f g := by
  simp only [rhoInner_def, map_mul, mul_assoc, integral_const_mul]

theorem rhoInner_smul_right {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℂ) (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoInner ρ f (fun x ↦ c * g x) = c * rhoInner ρ f g := by
  simp only [rhoInner_def]
  simp_rw [mul_left_comm (starRingEnd ℂ (f _)) c (g _), integral_const_mul]

theorem rhoInner_add_left {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {f₁ f₂ g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ}
    (hf₁ : Integrable (fun x ↦ starRingEnd ℂ (f₁ x) * g x) (prodMeasure ρ))
    (hf₂ : Integrable (fun x ↦ starRingEnd ℂ (f₂ x) * g x) (prodMeasure ρ)) :
    rhoInner ρ (fun x ↦ f₁ x + f₂ x) g = rhoInner ρ f₁ g + rhoInner ρ f₂ g := by
  simp only [rhoInner_def, map_add, add_mul]
  exact integral_add hf₁ hf₂

theorem rhoInner_add_right {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {f g₁ g₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ}
    (hg₁ : Integrable (fun x ↦ starRingEnd ℂ (f x) * g₁ x) (prodMeasure ρ))
    (hg₂ : Integrable (fun x ↦ starRingEnd ℂ (f x) * g₂ x) (prodMeasure ρ)) :
    rhoInner ρ f (fun x ↦ g₁ x + g₂ x) = rhoInner ρ f g₁ + rhoInner ρ f g₂ := by
  simp only [rhoInner_def, mul_add]
  exact integral_add hg₁ hg₂

theorem rhoInner_add_left_of_memLp {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {f₁ f₂ g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ}
    (hf₁ : MemLp f₁ 2 (prodMeasure ρ)) (hf₂ : MemLp f₂ 2 (prodMeasure ρ))
    (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoInner ρ (fun x ↦ f₁ x + f₂ x) g = rhoInner ρ f₁ g + rhoInner ρ f₂ g :=
  rhoInner_add_left ρ
    ((show MemLp (fun x ↦ starRingEnd ℂ (f₁ x)) 2 (prodMeasure ρ) from hf₁.star).integrable_mul hg)
    ((show MemLp (fun x ↦ starRingEnd ℂ (f₂ x)) 2 (prodMeasure ρ) from hf₂.star).integrable_mul hg)

theorem rhoInner_add_right_of_memLp {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {f g₁ g₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ}
    (hf : MemLp f 2 (prodMeasure ρ)) (hg₁ : MemLp g₁ 2 (prodMeasure ρ))
    (hg₂ : MemLp g₂ 2 (prodMeasure ρ)) :
    rhoInner ρ f (fun x ↦ g₁ x + g₂ x) = rhoInner ρ f g₁ + rhoInner ρ f g₂ :=
  rhoInner_add_right ρ
    ((show MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 (prodMeasure ρ) from hf.star).integrable_mul hg₁)
    ((show MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 (prodMeasure ρ) from hf.star).integrable_mul hg₂)

theorem rhoInner_permAct {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (π : Equiv.Perm (Fin n)) (f g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoInner ρ (permAct π f) (permAct π g) = rhoInner ρ f g := by
  rw [rhoInner_def, rhoInner_def]
  exact (measurePreserving_permMeasurableEquiv ρ π).integral_comp'
    (fun x ↦ starRingEnd ℂ (f x) * g x)

theorem rhoNormSq_permAct {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (π : Equiv.Perm (Fin n)) (f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) :
    rhoNormSq ρ (permAct π f) = rhoNormSq ρ f := by
  rw [rhoNormSq_def, rhoNormSq_def]
  exact (measurePreserving_permMeasurableEquiv ρ π).integral_comp' (fun x ↦ ‖f x‖ ^ 2)

theorem rhoNormSq_antisym_le_factorial_mul {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    {f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ} (hf : MemLp f 2 (prodMeasure ρ)) :
    rhoNormSq ρ (antisym f) ≤ (Nat.factorial n : ℝ) * rhoNormSq ρ f := by
  have hperm_memLp : ∀ π : Equiv.Perm (Fin n), MemLp (permAct π f) 2 (prodMeasure ρ) := fun π ↦
    hf.comp_measurePreserving (measurePreserving_permAct_prodMeasure ρ π)
  have hperm_int : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun x ↦ ‖permAct π f x‖ ^ 2) (prodMeasure ρ) := fun π ↦
    (memLp_two_iff_integrable_sq_norm (hperm_memLp π).aestronglyMeasurable).mp (hperm_memLp π)
  have has_memLp : MemLp (antisym f) 2 (prodMeasure ρ) := by
    have hsum : MemLp (fun x ↦ ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x) 2 (prodMeasure ρ) :=
      memLp_finsetSum Finset.univ fun π _ ↦ (hperm_memLp π).const_mul _
    have heq : antisym f =
        fun x ↦ ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
          ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x := rfl
    rw [heq]
    exact hsum.const_mul (((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ))
  have has_int : Integrable (fun x ↦ ‖antisym f x‖ ^ 2) (prodMeasure ρ) :=
    (memLp_two_iff_integrable_sq_norm has_memLp.aestronglyMeasurable).mp has_memLp
  have hpt : ∀ x, ‖antisym f x‖ ^ 2 ≤ ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ ^ 2 := by
    intro x
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcs :
        (∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖) ^ 2 ≤
          (Nat.factorial n : ℝ) * ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ ^ 2 := by
      simpa [hcard] using
        _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
          (f := fun π ↦ ‖permAct π f x‖)
    have hnorm :
        ‖∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x‖ ≤
          ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ := by
      calc
        ‖∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x‖
          ≤ ∑ π : Equiv.Perm (Fin n),
              ‖((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x‖ := norm_sum_le _ _
        _ = ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            rw [norm_mul, Complex.norm_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hfact_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      ‖antisym f x‖ ^ 2
        = ‖((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ)‖ ^ 2 *
            ‖∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x‖ ^ 2 := by
            rw [antisym_def, norm_mul, mul_pow]
      _ = (Nat.factorial n : ℝ)⁻¹ *
            ‖∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x‖ ^ 2 := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
              inv_pow, Real.sq_sqrt hfact_pos.le]
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * (∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖) ^ 2 := by
            gcongr
      _ ≤ (Nat.factorial n : ℝ)⁻¹ *
            ((Nat.factorial n : ℝ) * ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ ^ 2) := by
            gcongr
      _ = ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hfact_pos.ne', one_mul]
  calc
    rhoNormSq ρ (antisym f)
      ≤ ∫ x, ∑ π : Equiv.Perm (Fin n), ‖permAct π f x‖ ^ 2 ∂(prodMeasure ρ) :=
        integral_mono has_int (integrable_finsetSum _ fun π _ ↦ hperm_int π) hpt
    _ = ∑ π : Equiv.Perm (Fin n), rhoNormSq ρ (permAct π f) :=
        integral_finsetSum _ fun π _ ↦ hperm_int π
    _ = ∑ _π : Equiv.Perm (Fin n), rhoNormSq ρ f := by
        refine Finset.sum_congr rfl fun π _ ↦ rhoNormSq_permAct ρ π f
    _ = (Nat.factorial n : ℝ) * rhoNormSq ρ f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Single neuron `x ↦ τ(w · x + b)` on `n`-particle configurations. -/
def singleNeuron {n d : ℕ} (τ : ℝ → ℂ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (b : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℂ :=
  τ (configInner w x + b)

/-- Two-layer neural network `x ↦ ∑_{k=1}^m a_k τ(w^{(k)} · x + b_k)`. -/
def twoLayerNN {m n d : ℕ} (τ : ℝ → ℂ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k : Fin m, (a k : ℂ) * singleNeuron τ (W k) (b k) x

theorem singleNeuron_def {n d : ℕ} (τ : ℝ → ℂ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (b : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    singleNeuron τ w b x = τ (configInner w x + b) := rfl

@[simp]
theorem singleNeuron_apply {n d : ℕ} (τ : ℝ → ℂ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (b : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    singleNeuron τ w b x = τ (configInner w x + b) := rfl

theorem twoLayerNN_def {m n d : ℕ} (τ : ℝ → ℂ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    twoLayerNN τ W a b x = ∑ k : Fin m, (a k : ℂ) * singleNeuron τ (W k) (b k) x := rfl

@[simp]
theorem twoLayerNN_apply {m n d : ℕ} (τ : ℝ → ℂ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    twoLayerNN τ W a b x = ∑ k : Fin m, (a k : ℂ) * singleNeuron τ (W k) (b k) x := rfl

@[simp]
theorem twoLayerNN_zero_a {m n d : ℕ} (τ : ℝ → ℂ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    twoLayerNN τ W 0 b = 0 := by
  ext x
  simp [twoLayerNN]

theorem antisym_twoLayerNN {m n d : ℕ} (τ : ℝ → ℂ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    antisym (twoLayerNN τ W a b) x =
      ∑ k : Fin m, (a k : ℂ) * antisym (singleNeuron τ (W k) (b k)) x := by
  have h : twoLayerNN τ W a b =
      fun y ↦ ∑ k : Fin m, (a k : ℂ) * singleNeuron τ (W k) (b k) y := rfl
  rw [h]
  simpa only [antisym_const_mul] using
    antisym_sum (Finset.univ : Finset (Fin m))
      (fun k y ↦ (a k : ℂ) * singleNeuron τ (W k) (b k) y) x

/-! ### Xavier and He Initialization Measures -/

/-- Distribution of a single neuron weight `w ∈ ℝ^{nd}` with i.i.d. `𝒩(0, c̃/(nd))` entries. -/
noncomputable def xavierHeSingleWMeasure (n d : ℕ) (ctilde : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦
    (Measure.pi fun _ : Fin d ↦
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ctilde / (n * d : ℝ)))).map
      (WithLp.toLp 2)

/-- Distribution of the first-layer weight matrix `W ∈ ℝ^{m × nd}` under Xavier/He
initialization. -/
noncomputable def xavierHeWMeasure (m n d : ℕ) (ctilde : ℝ) :
    Measure (Fin m → Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin m ↦ xavierHeSingleWMeasure n d ctilde

/-- Distribution of the output-layer coefficients `a ∈ ℝ^m` with i.i.d. `𝒩(0, c̃/m)` entries. -/
noncomputable def xavierHeAMeasure (m : ℕ) (ctilde : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ctilde / (m : ℝ)))

theorem xavierHeSingleWMeasure_def (n d : ℕ) (ctilde : ℝ) :
    xavierHeSingleWMeasure n d ctilde =
      Measure.pi fun _ : Fin n ↦
        (Measure.pi fun _ : Fin d ↦
          ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ctilde / (n * d : ℝ)))).map
          (WithLp.toLp 2) := rfl

theorem xavierHeWMeasure_def (m n d : ℕ) (ctilde : ℝ) :
    xavierHeWMeasure m n d ctilde =
      Measure.pi fun _ : Fin m ↦ xavierHeSingleWMeasure n d ctilde := rfl

theorem xavierHeAMeasure_def (m : ℕ) (ctilde : ℝ) :
    xavierHeAMeasure m ctilde =
      Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ctilde / (m : ℝ))) := rfl

scoped instance instIsProbabilityMeasure_xavierHeSingleWMeasure (n d : ℕ) (ctilde : ℝ) :
    IsProbabilityMeasure (xavierHeSingleWMeasure n d ctilde) := by
  rw [xavierHeSingleWMeasure_def]
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin d ↦
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ctilde / (n * d : ℝ)))).map
        (WithLp.toLp 2)) := by infer_instance
  infer_instance

scoped instance instIsProbabilityMeasure_xavierHeWMeasure (m n d : ℕ) (ctilde : ℝ) :
    IsProbabilityMeasure (xavierHeWMeasure m n d ctilde) := by
  rw [xavierHeWMeasure_def]
  infer_instance

scoped instance instIsProbabilityMeasure_xavierHeAMeasure (m : ℕ) (ctilde : ℝ) :
    IsProbabilityMeasure (xavierHeAMeasure m ctilde) := by
  rw [xavierHeAMeasure_def]
  infer_instance

theorem xavierHeSingleWMeasure_eq_of_nonneg {n d : ℕ} {ctilde : ℝ} (hc : 0 ≤ ctilde) :
    xavierHeSingleWMeasure n d ctilde =
      Measure.pi fun _ : Fin n ↦
        (Measure.pi fun _ : Fin d ↦
          ProbabilityTheory.gaussianReal 0 ⟨ctilde / (n * d : ℝ), by positivity⟩).map
          (WithLp.toLp 2) := by
  have hnn : Real.toNNReal (ctilde / (n * d : ℝ)) = ⟨ctilde / (n * d : ℝ), by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [xavierHeSingleWMeasure_def, hnn]

theorem xavierHeAMeasure_eq_of_nonneg {m : ℕ} {ctilde : ℝ} (hc : 0 ≤ ctilde) :
    xavierHeAMeasure m ctilde =
      Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.gaussianReal 0 ⟨ctilde / (m : ℝ), by positivity⟩ := by
  have hnn : Real.toNNReal (ctilde / (m : ℝ)) = ⟨ctilde / (m : ℝ), by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [xavierHeAMeasure_def, hnn]

/-! ### Frequency Decomposition and Activation Function Classes -/

/-- High-pass part `τ^{HP(t)}(y) = (2π)^(-1/2) ∫_{|θ| > t} τ̂(θ) e^{iθy} dθ`. -/
noncomputable def highPass (τhat : ℝ → ℂ) (t y : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ θ in {θ : ℝ | t < |θ|}, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))

/-- Low-pass remainder `τ^{LP(t)}(y) = τ(y) - τ^{HP(t)}(y)`. -/
noncomputable def lowPass (τ τhat : ℝ → ℂ) (t y : ℝ) : ℂ :=
  τ y - highPass τhat t y

/-- Squared `L²` frequency tail `T_{τ̂}(t) = ∫_{|θ| ≥ t} ‖τ̂(θ)‖^2 dθ`. -/
noncomputable def freqTail (τhat : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ θ in {θ : ℝ | t ≤ |θ|}, ‖τhat θ‖ ^ 2

/-- Tail decay exponent `K = limsup_{t → ∞} (-log T_{τ̂}(t)) / log t` in `EReal`
(`def:smoothrough`, `main_jml.tex:439`), returning `⊤` when `freqTail τhat t = 0`. -/
noncomputable def tailDecay (τhat : ℝ → ℂ) : EReal :=
  Filter.limsup (fun t : ℝ ↦
    if freqTail τhat t = 0 then (⊤ : EReal)
    else ((-Real.log (freqTail τhat t) / Real.log t : ℝ) : EReal)) Filter.atTop

/-- Fourier inversion property for an activation function `τ` and frequency profile `τhat`:
`τ^{LP(ε)}(y) = p(y) + C_ε + O_{ε → 0}(ε g(y))` where `g` is polynomially bounded. -/
def HasFourierInversion (τ τhat : ℝ → ℂ) : Prop :=
  Measurable τ ∧ Measurable τhat ∧
    (∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|}) ∧
    ∃ (p : Polynomial ℂ) (C : ℝ → ℂ) (g : ℝ → ℝ) (P : Polynomial ℝ) (M ε₀ : ℝ),
      0 < ε₀ ∧ 0 < M ∧ (∀ y, 0 ≤ g y ∧ g y ≤ P.eval |y|) ∧
      ∀ ε, 0 < ε → ε < ε₀ → ∀ y,
        ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ ≤ M * ε * g y

/-- Bounded-degree Fourier inversion property `HasFourierInversion` with `p.natDegree ≤ deg`,
used when antisymmetrization annihilates `p` for `deg + 2 ≤ n`. -/
def HasFourierInversionDeg (τ τhat : ℝ → ℂ) (deg : ℕ) : Prop :=
  Measurable τ ∧ Measurable τhat ∧
    (∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|}) ∧
    ∃ (p : Polynomial ℂ) (C : ℝ → ℂ) (g : ℝ → ℝ) (P : Polynomial ℝ) (M ε₀ : ℝ),
      p.natDegree ≤ deg ∧ 0 < ε₀ ∧ 0 < M ∧ (∀ y, 0 ≤ g y ∧ g y ≤ P.eval |y|) ∧
      ∀ ε, 0 < ε → ε < ε₀ → ∀ y,
        ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ ≤ M * ε * g y

/-- Polynomial bound `‖τ̂(θ)‖ ≤ C₀ |θ|^{-r}` near the origin `0 < |θ| ≤ 1`. -/
def HasPolyOriginBound (τhat : ℝ → ℂ) : Prop :=
  ∃ (r : ℕ) (C₀ : ℝ), 0 < C₀ ∧
    ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 → ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ))

/-- Upper polynomial tail decay `T_{τ̂}(t) ≤ C t^{-K}` for sufficiently large `t`. -/
def HasUpperTailDecay (τhat : ℝ → ℂ) (K : ℝ) : Prop :=
  (∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) ∧
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, freqTail τhat t ≤ C * t ^ (-K)

/-- Lower tail decay up to logarithmic factors `c t^{-K} (log t)^{-p} ≤ T_{τ̂}(t)`. -/
def HasLowerTildeTailDecay (τhat : ℝ → ℂ) (K : ℝ) : Prop :=
  ∃ c > 0, ∃ (p : ℕ), ∃ t₀ > 1,
    ∀ t ≥ t₀, c * t ^ (-K) * (Real.log t) ^ (-(p : ℤ)) ≤ freqTail τhat t

/-- Smooth activation class: super-polynomial frequency tail decay `T_{τ̂}(t) = O(t^{-K})` for
every `K : ℝ`. -/
def IsSmoothActivation (τhat : ℝ → ℂ) : Prop :=
  ∀ K : ℝ, HasUpperTailDecay τhat K

/-- Rough activation class with asymptotic amplitude decay `Θ(|θ|^{-k})` (`k > 1`) and nonzero
directional phase constants `zPos, zNeg`. -/
def IsRoughActivation (τhat : ℝ → ℂ) (k : ℝ) : Prop :=
  1 < k ∧ ∃ (zPos zNeg : ℂ), zPos ≠ 0 ∧ zNeg ≠ 0 ∧
    ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < t₀ ∧
      (∀ θ ≥ t₀, ∃ r : ℝ, c * θ ^ (-k) ≤ r ∧ r ≤ C * θ ^ (-k) ∧ τhat θ = (r : ℂ) * zPos) ∧
      (∀ θ ≤ -t₀, ∃ r : ℝ, c * (-θ) ^ (-k) ≤ r ∧ r ≤ C * (-θ) ^ (-k) ∧
        τhat θ = (r : ℂ) * zNeg)

/-- Generalized rough activation class with finite tail decay `K > 0`, vanishing pointwise-to-tail
ratio, and positive real Gaussian-shift correlation on `σ ∈ [1/2, 2]`. -/
def IsGeneralizedRoughActivation (τhat : ℝ → ℂ) (K : ℝ) : Prop :=
  0 < K ∧ HasUpperTailDecay τhat K ∧ HasLowerTildeTailDecay τhat K ∧
    Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|) (Filter.cocompact ℝ) (𝓝 0) ∧
    ∃ γ > 0, ∃ θ₀ ≥ (1 : ℝ),
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ θ : ℝ, θ₀ ≤ |θ| → τhat θ ≠ 0 →
        γ ≤ ((∫ z : ℝ, τhat (if 0 ≤ θ then θ + |z| else θ - |z|)
          ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re

/-- Literal-threshold generalized rough activation predicate (`def:generalrough`,
`main_jml.tex:1425-1435`), requiring condition (2) for all `θ ∈ ℝ \ [-1, 1]` (`1 < |θ|`). -/
def IsStrictGeneralizedRoughActivation (τhat : ℝ → ℂ) (K : ℝ) : Prop :=
  0 < K ∧ HasUpperTailDecay τhat K ∧ HasLowerTildeTailDecay τhat K ∧
    Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
      (Filter.cocompact ℝ) (𝓝 0) ∧
    ∃ γ > 0,
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ θ : ℝ, θ ∈ (Set.Icc (-1 : ℝ) 1)ᶜ → τhat θ ≠ 0 →
        γ ≤ ((∫ z : ℝ, τhat (if 0 ≤ θ then θ + |z| else θ - |z|)
          ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re

theorem highPass_def (τhat : ℝ → ℂ) (t y : ℝ) :
    highPass τhat t y =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ in {θ : ℝ | t < |θ|},
          τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) := rfl

theorem lowPass_def (τ τhat : ℝ → ℂ) (t y : ℝ) :
    lowPass τ τhat t y = τ y - highPass τhat t y := rfl

theorem freqTail_def (τhat : ℝ → ℂ) (t : ℝ) :
    freqTail τhat t = ∫ θ in {θ : ℝ | t ≤ |θ|}, ‖τhat θ‖ ^ 2 := rfl

theorem tailDecay_def (τhat : ℝ → ℂ) :
    tailDecay τhat =
      Filter.limsup (fun t : ℝ ↦
        if freqTail τhat t = 0 then (⊤ : EReal)
        else ((-Real.log (freqTail τhat t) / Real.log t : ℝ) : EReal)) Filter.atTop := rfl

theorem hasFourierInversion_def (τ τhat : ℝ → ℂ) :
    HasFourierInversion τ τhat ↔
      Measurable τ ∧ Measurable τhat ∧
        (∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|}) ∧
        ∃ (p : Polynomial ℂ) (C : ℝ → ℂ) (g : ℝ → ℝ) (P : Polynomial ℝ) (M ε₀ : ℝ),
          0 < ε₀ ∧ 0 < M ∧ (∀ y, 0 ≤ g y ∧ g y ≤ P.eval |y|) ∧
          ∀ ε, 0 < ε → ε < ε₀ → ∀ y,
            ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ ≤ M * ε * g y := Iff.rfl

theorem hasFourierInversionDeg_def (τ τhat : ℝ → ℂ) (deg : ℕ) :
    HasFourierInversionDeg τ τhat deg ↔
      Measurable τ ∧ Measurable τhat ∧
        (∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|}) ∧
        ∃ (p : Polynomial ℂ) (C : ℝ → ℂ) (g : ℝ → ℝ) (P : Polynomial ℝ) (M ε₀ : ℝ),
          p.natDegree ≤ deg ∧ 0 < ε₀ ∧ 0 < M ∧ (∀ y, 0 ≤ g y ∧ g y ≤ P.eval |y|) ∧
          ∀ ε, 0 < ε → ε < ε₀ → ∀ y,
            ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ ≤ M * ε * g y := Iff.rfl

theorem hasFourierInversion_iff_exists_deg (τ τhat : ℝ → ℂ) :
    HasFourierInversion τ τhat ↔ ∃ deg : ℕ, HasFourierInversionDeg τ τhat deg := by
  constructor
  · rintro ⟨hτ, hτhat, hint, p, C, g, P, M, ε₀, hε₀, hM, hg, hbound⟩
    exact ⟨p.natDegree, hτ, hτhat, hint, p, C, g, P, M, ε₀, le_rfl, hε₀, hM, hg, hbound⟩
  · rintro ⟨deg, hτ, hτhat, hint, p, C, g, P, M, ε₀, _, hε₀, hM, hg, hbound⟩
    exact ⟨hτ, hτhat, hint, p, C, g, P, M, ε₀, hε₀, hM, hg, hbound⟩

theorem hasFourierInversionDeg_mono {τ τhat : ℝ → ℂ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasFourierInversionDeg τ τhat d₁) : HasFourierInversionDeg τ τhat d₂ := by
  rcases h with ⟨hτ, hτhat, hint, p, C, g, P, M, ε₀, hdeg, hε₀, hM, hg, hbound⟩
  exact ⟨hτ, hτhat, hint, p, C, g, P, M, ε₀, le_trans hdeg hd, hε₀, hM, hg, hbound⟩

theorem hasPolyOriginBound_def (τhat : ℝ → ℂ) :
    HasPolyOriginBound τhat ↔
      ∃ (r : ℕ) (C₀ : ℝ), 0 < C₀ ∧
        ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 → ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ)) := Iff.rfl

theorem hasUpperTailDecay_def (τhat : ℝ → ℂ) (K : ℝ) :
    HasUpperTailDecay τhat K ↔
      (∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) ∧
        ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, freqTail τhat t ≤ C * t ^ (-K) := Iff.rfl

theorem hasLowerTildeTailDecay_def (τhat : ℝ → ℂ) (K : ℝ) :
    HasLowerTildeTailDecay τhat K ↔
      ∃ c > 0, ∃ (p : ℕ), ∃ t₀ > 1,
        ∀ t ≥ t₀, c * t ^ (-K) * (Real.log t) ^ (-(p : ℤ)) ≤ freqTail τhat t := Iff.rfl

theorem isSmoothActivation_def (τhat : ℝ → ℂ) :
    IsSmoothActivation τhat ↔ ∀ K : ℝ, HasUpperTailDecay τhat K := Iff.rfl

theorem isRoughActivation_def (τhat : ℝ → ℂ) (k : ℝ) :
    IsRoughActivation τhat k ↔
      1 < k ∧ ∃ (zPos zNeg : ℂ), zPos ≠ 0 ∧ zNeg ≠ 0 ∧
        ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < t₀ ∧
          (∀ θ ≥ t₀, ∃ r : ℝ, c * θ ^ (-k) ≤ r ∧ r ≤ C * θ ^ (-k) ∧ τhat θ = (r : ℂ) * zPos) ∧
          (∀ θ ≤ -t₀, ∃ r : ℝ, c * (-θ) ^ (-k) ≤ r ∧ r ≤ C * (-θ) ^ (-k) ∧
            τhat θ = (r : ℂ) * zNeg) := Iff.rfl

theorem isGeneralizedRoughActivation_def (τhat : ℝ → ℂ) (K : ℝ) :
    IsGeneralizedRoughActivation τhat K ↔
      0 < K ∧ HasUpperTailDecay τhat K ∧ HasLowerTildeTailDecay τhat K ∧
        Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
          (Filter.cocompact ℝ) (𝓝 0) ∧
        ∃ γ > 0, ∃ θ₀ ≥ (1 : ℝ),
          ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ θ : ℝ, θ₀ ≤ |θ| → τhat θ ≠ 0 →
            γ ≤ ((∫ z : ℝ, τhat (if 0 ≤ θ then θ + |z| else θ - |z|)
              ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re :=
  Iff.rfl

theorem isStrictGeneralizedRoughActivation_def (τhat : ℝ → ℂ) (K : ℝ) :
    IsStrictGeneralizedRoughActivation τhat K ↔
      0 < K ∧ HasUpperTailDecay τhat K ∧ HasLowerTildeTailDecay τhat K ∧
        Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
          (Filter.cocompact ℝ) (𝓝 0) ∧
        ∃ γ > 0,
          ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ θ : ℝ, θ ∈ (Set.Icc (-1 : ℝ) 1)ᶜ → τhat θ ≠ 0 →
            γ ≤ ((∫ z : ℝ, τhat (if 0 ≤ θ then θ + |z| else θ - |z|)
              ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re :=
  Iff.rfl

/-- Literal-threshold generalized rough activations satisfy `IsGeneralizedRoughActivation`. -/
theorem IsStrictGeneralizedRoughActivation.isGeneralizedRoughActivation {τhat : ℝ → ℂ} {K : ℝ}
    (h : IsStrictGeneralizedRoughActivation τhat K) : IsGeneralizedRoughActivation τhat K := by
  rcases h with ⟨hK, hup, hlow, htend, γ, hγ, hcorr⟩
  refine ⟨hK, hup, hlow, htend, γ, hγ, 2, by norm_num, fun σ hσ θ hθ hne ↦ ?_⟩
  refine hcorr σ hσ θ (fun hmem ↦ ?_) hne
  have h1 : |θ| ≤ 1 := abs_le.mpr hmem
  linarith

@[simp]
theorem lowPass_add_highPass (τ τhat : ℝ → ℂ) (t y : ℝ) :
    lowPass τ τhat t y + highPass τhat t y = τ y := by
  simp [lowPass]

@[simp]
theorem highPass_add_lowPass (τ τhat : ℝ → ℂ) (t y : ℝ) :
    highPass τhat t y + lowPass τ τhat t y = τ y := by
  simp [lowPass]

theorem freqTail_nonneg (τhat : ℝ → ℂ) (t : ℝ) : 0 ≤ freqTail τhat t :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem freqTail_anti_of_integrableOn {τhat : ℝ → ℂ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hint : IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t₁ ≤ |θ|}) :
    freqTail τhat t₂ ≤ freqTail τhat t₁ := by
  refine setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) ?_
  exact Filter.Eventually.of_forall fun θ hθ ↦ le_trans ht hθ

theorem hasUpperTailDecay_mono {τhat : ℝ → ℂ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    (h : HasUpperTailDecay τhat K₂) : HasUpperTailDecay τhat K₁ := by
  rcases h with ⟨hint, C, hC, t₀, ht₀, hbound⟩
  refine ⟨hint, C, hC, max t₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht
  have ht₀' : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  refine le_trans (hbound t ht₀') ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hK)) hC.le

/-! ### Typical Weights, Separation, and Overlap Kernels -/

/-- Single-neuron typicality: `c̃/2 ≤ ‖w‖^2 ≤ 2c̃` and `‖w‖_∞ ≤ C √(log(nd)/(nd))`. -/
def IsTypicalSingleWeight {n d : ℕ} (C ctilde : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ctilde / 2 ≤ configNormSq w ∧ configNormSq w ≤ 2 * ctilde ∧
    configSupNorm w ≤ C * Real.sqrt (Real.log (n * d : ℝ) / (n * d : ℝ))

/-- Minimum signed pairwise weight separation `δ_w = (1/2) min_{i < j} ‖w_i ± w_j‖`, guarded
to `0` when `n < 2`. -/
noncomputable def weightSep {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 2 ≤ n then
    (1 / 2 : ℝ) *
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        (fun p ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖)
  else 0

/-- Typical separation condition `δ(n) ≤ δ_w`. -/
def IsTypicalSep {n d : ℕ} (δ : ℕ → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  δ n ≤ weightSep w

/-- Concrete separation schedule `δ(n) = n^{-(1/2 + 2/d)} / √(log n)` for `n ≥ 2`. -/
noncomputable def concreteDelta (d n : ℕ) : ℝ :=
  if 2 ≤ n then (n : ℝ) ^ (-(1 / 2 + 2 / (d : ℝ))) / Real.sqrt (Real.log (n : ℝ)) else 0

/-- Typicality of the first-layer weight matrix: every neuron weight is typical and at least half
have typical separation. -/
def IsTypicalWeightMat {m n d : ℕ} (C ctilde : ℝ) (δ : ℕ → ℝ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin m, IsTypicalSingleWeight C ctilde (W k)) ∧
    ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep δ (W k)

/-- Un-normalized Fourier transform `ℱ_d(ρ)(v) = ∫ e^{-i v · x} dρ(x)` on `ℝ^d`. -/
noncomputable def singleFourier {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪v, x⟫_ℝ : ℂ)) ∂ρ

/-- Un-normalized `nd`-dimensional Fourier transform `ℱ_{nd}(ρ_n)(v) = ∫ e^{-i v · x} dρ_n(x)`. -/
noncomputable def multiFourier {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
    Complex.exp (-Complex.I * (configInner v x : ℂ)) ∂(prodMeasure ρ)

/-- Overlap matrix `B^{(v, w)}_{ij} = ℱ(ρ)(v_i - w_j)`. -/
noncomputable def overlapMatrix {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ singleFourier ρ (v i - w j)

/-- Overlap kernel `D_ρ(v, w) = det B^{(v, w)}`. -/
noncomputable def overlapKernel {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) : ℂ :=
  (overlapMatrix ρ v w).det

/-- Line restriction of the overlap kernel `D_ρ^{(w)}(θ, θ') = D_ρ(θ w, θ' w)`. -/
noncomputable def overlapLine {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (θ θ' : ℝ) : ℂ :=
  overlapKernel ρ (θ • w) (θ' • w)

/-- Projected 1D distribution `ρ_w` of `w · X` for `X ~ ρ_n`. -/
noncomputable def projMeasure {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (prodMeasure ρ).map (fun x ↦ configInner w x)

/-- Fourier tail supremum `ε_ρ(θ) = sup { ‖ℱ(ρ)(y)‖ : ‖y‖ ≥ θ }`. -/
noncomputable def tailSup {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (θ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin d), θ ≤ ‖y‖ ∧ r = ‖singleFourier ρ y‖}

theorem isTypicalSingleWeight_def {n d : ℕ} (C ctilde : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTypicalSingleWeight C ctilde w ↔
      ctilde / 2 ≤ configNormSq w ∧ configNormSq w ≤ 2 * ctilde ∧
        configSupNorm w ≤ C * Real.sqrt (Real.log (n * d : ℝ) / (n * d : ℝ)) := Iff.rfl

theorem weightSep_def {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightSep w =
      if h : 2 ≤ n then
        (1 / 2 : ℝ) *
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).inf'
            ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
            (fun p ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖)
      else 0 := rfl

theorem isTypicalSep_def {n d : ℕ} (δ : ℕ → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTypicalSep δ w ↔ δ n ≤ weightSep w := Iff.rfl

theorem concreteDelta_def (d n : ℕ) :
    concreteDelta d n =
      if 2 ≤ n then (n : ℝ) ^ (-(1 / 2 + 2 / (d : ℝ))) / Real.sqrt (Real.log (n : ℝ)) else 0 :=
  rfl

theorem isTypicalWeightMat_def {m n d : ℕ} (C ctilde : ℝ) (δ : ℕ → ℝ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTypicalWeightMat C ctilde δ W ↔
      (∀ k : Fin m, IsTypicalSingleWeight C ctilde (W k)) ∧
        ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep δ (W k) := Iff.rfl

theorem singleFourier_def {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    singleFourier ρ v =
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪v, x⟫_ℝ : ℂ)) ∂ρ := rfl

theorem multiFourier_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiFourier ρ v =
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (configInner v x : ℂ)) ∂(prodMeasure ρ) := rfl

theorem overlapMatrix_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    overlapMatrix ρ v w = Matrix.of fun i j ↦ singleFourier ρ (v i - w j) := rfl

theorem overlapKernel_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    overlapKernel ρ v w = (overlapMatrix ρ v w).det := rfl

theorem overlapLine_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (θ θ' : ℝ) :
    overlapLine ρ w θ θ' = overlapKernel ρ (θ • w) (θ' • w) := rfl

theorem projMeasure_def {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    projMeasure ρ w = (prodMeasure ρ).map (fun x ↦ configInner w x) := rfl

theorem tailSup_def {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (θ : ℝ) :
    tailSup ρ θ =
      sSup {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin d), θ ≤ ‖y‖ ∧ r = ‖singleFourier ρ y‖} := rfl

theorem weightSep_nonneg {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightSep w := by
  rw [weightSep_def]
  split_ifs with h
  · refine mul_nonneg (by norm_num) ?_
    exact Finset.le_inf' _ _ fun p _ ↦ le_min (norm_nonneg _) (norm_nonneg _)
  · exact le_rfl

private theorem two_mul_weightSep_le_min_of_lt {n d : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) {i j : Fin n} (hij : i < j) :
    2 * weightSep w ≤ min ‖w i - w j‖ ‖w i + w j‖ := by
  have hn : 2 ≤ n := by omega
  rw [weightSep_def]
  split_ifs
  have hhalf : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [← mul_assoc, hhalf, one_mul]
  exact Finset.inf'_le (fun p : Fin n × Fin n ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖)
    (show (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

theorem two_mul_weightSep_le_norm_sub {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    {i j : Fin n} (hij : i ≠ j) :
    2 * weightSep w ≤ ‖w i - w j‖ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact le_trans (two_mul_weightSep_le_min_of_lt w hlt) (min_le_left _ _)
  · rw [norm_sub_rev]
    exact le_trans (two_mul_weightSep_le_min_of_lt w hgt) (min_le_left _ _)

theorem two_mul_weightSep_le_norm_add {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    {i j : Fin n} (hij : i ≠ j) :
    2 * weightSep w ≤ ‖w i + w j‖ := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact le_trans (two_mul_weightSep_le_min_of_lt w hlt) (min_le_right _ _)
  · rw [add_comm]
    exact le_trans (two_mul_weightSep_le_min_of_lt w hgt) (min_le_right _ _)

theorem weightSep_le_norm_sub {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    {i j : Fin n} (hij : i ≠ j) :
    weightSep w ≤ ‖w i - w j‖ :=
  by linarith [weightSep_nonneg w, two_mul_weightSep_le_norm_sub w hij]

theorem weightSep_le_norm_add {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    {i j : Fin n} (hij : i ≠ j) :
    weightSep w ≤ ‖w i + w j‖ :=
  by linarith [weightSep_nonneg w, two_mul_weightSep_le_norm_add w hij]

theorem concreteDelta_nonneg (d n : ℕ) : 0 ≤ concreteDelta d n := by
  rw [concreteDelta_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem concreteDelta_pos {d n : ℕ} (hn : 2 ≤ n) : 0 < concreteDelta d n := by
  rw [concreteDelta_def]
  split_ifs
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  positivity

theorem isTypicalWeightMat_iff_card_filter {m n d : ℕ} (C ctilde : ℝ) (δ : ℕ → ℝ)
    (W : Fin m → Fin n → EuclideanSpace ℝ (Fin d)) [DecidablePred (fun k ↦ IsTypicalSep δ (W k))] :
    IsTypicalWeightMat C ctilde δ W ↔
      (∀ k : Fin m, IsTypicalSingleWeight C ctilde (W k)) ∧
        m ≤ 2 * (Finset.univ.filter (fun k : Fin m ↦ IsTypicalSep δ (W k))).card := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs_card, hs_mem⟩
    have hsub : s ⊆ Finset.univ.filter (fun k : Fin m ↦ IsTypicalSep δ (W k)) :=
      fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hs_mem k hk⟩
    exact le_trans hs_card (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  · intro hcard
    exact ⟨Finset.univ.filter (fun k : Fin m ↦ IsTypicalSep δ (W k)), hcard,
      fun k hk ↦ (Finset.mem_filter.mp hk).2⟩

@[simp]
theorem singleFourier_zero {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] :
    singleFourier ρ 0 = 1 := by
  simp [singleFourier, Measure.real]

@[simp]
theorem multiFourier_zero (n : ℕ) {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] :
    multiFourier (n := n) ρ 0 = 1 := by
  simp [multiFourier, Measure.real]

theorem norm_singleFourier_le_one {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v : EuclideanSpace ℝ (Fin d)) :
    ‖singleFourier ρ v‖ ≤ 1 := by
  rw [singleFourier_def]
  calc
    ‖∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪v, x⟫_ℝ : ℂ)) ∂ρ‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖Complex.exp (-Complex.I * (⟪v, x⟫_ℝ : ℂ))‖ ∂ρ :=
        norm_integral_le_integral_norm _
    _ = ∫ _x : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂ρ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have h : -Complex.I * (⟪v, x⟫_ℝ : ℂ) = (-⟪v, x⟫_ℝ : ℝ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp [Measure.real]

theorem norm_multiFourier_le_one {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖multiFourier ρ v‖ ≤ 1 := by
  rw [multiFourier_def]
  calc
    ‖∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (configInner v x : ℂ)) ∂(prodMeasure ρ)‖
      ≤ ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
          ‖Complex.exp (-Complex.I * (configInner v x : ℂ))‖ ∂(prodMeasure ρ) :=
        norm_integral_le_integral_norm _
    _ = ∫ _x : Fin n → EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(prodMeasure ρ) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have h : -Complex.I * (configInner v x : ℂ) = (-configInner v x : ℝ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp [Measure.real]

theorem singleFourier_neg {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    singleFourier ρ (-v) = starRingEnd ℂ (singleFourier ρ v) := by
  rw [singleFourier_def, singleFourier_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  congr 1
  simp [inner_neg_left]

theorem multiFourier_eq_prod_singleFourier {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiFourier ρ v = ∏ i : Fin n, singleFourier ρ (v i) := by
  rw [multiFourier_def, prodMeasure_def]
  have hexp :
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (configInner v x : ℂ))) =
        fun x ↦ ∏ i : Fin n, Complex.exp (-Complex.I * (⟪v i, x i⟫_ℝ : ℂ)) := by
    ext x
    simp only [configInner_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hexp]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))
    (μ := fun _ : Fin n ↦ ρ) (fun i y ↦ Complex.exp (-Complex.I * (⟪v i, y⟫_ℝ : ℂ)))

theorem singleFourier_gaussEnv {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    singleFourier (gaussEnv d) v = Complex.exp (-((‖v‖ : ℂ) ^ 2) / 2) := by
  have hchar :
      singleFourier (gaussEnv d) v =
        charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (-v) := by
    rw [singleFourier_def, gaussEnv_def, charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_neg_right, real_inner_comm]
    push_cast
    ring_nf
  rw [hchar, charFun_stdGaussian, norm_neg]

theorem multiFourier_gaussEnv {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiFourier (gaussEnv d) v = Complex.exp (-((configNormSq v : ℝ) : ℂ) / 2) := by
  rw [multiFourier_eq_prod_singleFourier]
  simp_rw [singleFourier_gaussEnv, ← Complex.exp_sum]
  congr 1
  simp only [configNormSq_def, ← Finset.sum_div, ← Finset.sum_neg_distrib, Complex.ofReal_sum,
    Complex.ofReal_pow]

@[simp]
theorem overlapMatrix_apply {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    overlapMatrix ρ v w i j = singleFourier ρ (v i - w j) := rfl

theorem overlapMatrix_conjTranspose {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (overlapMatrix ρ v w)ᴴ = overlapMatrix ρ w v := by
  ext i j
  rw [Matrix.conjTranspose_apply, overlapMatrix_apply, overlapMatrix_apply, Complex.star_def,
    ← singleFourier_neg, neg_sub]

theorem overlapKernel_conj_symm {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (overlapKernel ρ v w) = overlapKernel ρ w v := by
  rw [overlapKernel_def, overlapKernel_def, ← Complex.star_def, ← Matrix.det_conjTranspose,
    overlapMatrix_conjTranspose]

theorem overlapLine_conj_symm {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (θ θ' : ℝ) :
    starRingEnd ℂ (overlapLine ρ w θ θ') = overlapLine ρ w θ' θ :=
  overlapKernel_conj_symm ρ (θ • w) (θ' • w)

/-- Continuity of `x ↦ configInner w x`. -/
theorem continuous_configInner_right {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ configInner w x) := by
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ configInner w x) =
      ∑ i : Fin n, fun x ↦ ⟪w i, x i⟫_ℝ := by
    ext x
    simp [configInner_def]
  rw [heq]
  exact Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂)
    continuous_const fun i _ ↦ continuous_const.inner (continuous_apply i)

/-- Measurability of `x ↦ configInner w x`. -/
theorem measurable_configInner_right {n d : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ configInner w x) :=
  (continuous_configInner_right w).measurable

scoped instance instIsProbabilityMeasure_projMeasure {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (projMeasure ρ w) := by
  rw [projMeasure_def]
  infer_instance

theorem integral_exp_projMeasure {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    ∫ y : ℝ, Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) ∂(projMeasure ρ w) =
      multiFourier ρ (θ • w) := by
  rw [projMeasure_def, integral_map (measurable_configInner_right w).aemeasurable
      (by fun_prop)]
  simp only [multiFourier_def, configInner_smul_left, Complex.ofReal_mul, mul_assoc]

theorem tailSup_nonneg {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) (θ : ℝ) :
    0 ≤ tailSup ρ θ := by
  rw [tailSup_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨y, _, rfl⟩
  exact norm_nonneg _

theorem tailSup_le_one {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (θ : ℝ) :
    tailSup ρ θ ≤ 1 := by
  rw [tailSup_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨y, _, rfl⟩
  exact norm_singleFourier_le_one ρ y

theorem norm_singleFourier_le_tailSup {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {θ : ℝ} {y : EuclideanSpace ℝ (Fin d)} (hy : θ ≤ ‖y‖) :
    ‖singleFourier ρ y‖ ≤ tailSup ρ θ := by
  rw [tailSup_def]
  refine le_csSup ?_ ⟨y, hy, rfl⟩
  exact ⟨1, fun r ⟨z, _, hr⟩ ↦ hr ▸ norm_singleFourier_le_one ρ z⟩

theorem tailSup_anti {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    tailSup ρ θ₂ ≤ tailSup ρ θ₁ := by
  rw [tailSup_def, tailSup_def]
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun r ⟨y, _, hr⟩ ↦ hr ▸ norm_nonneg _)
  rintro r ⟨y, hy, rfl⟩
  exact le_csSup ⟨1, fun s ⟨z, _, hs⟩ ↦ hs ▸ norm_singleFourier_le_one ρ z⟩
    ⟨y, le_trans hθ hy, rfl⟩

end Papers.arxiv_2205_12250

end
