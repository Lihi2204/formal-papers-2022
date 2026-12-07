module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Amani, Simone Bombari,
   Marco Mondelli, Rattana Pukdee, Stefano Rini, "Sharp asymptotics on the compression of
   two-layer neural networks", arXiv:2205.08199 (v4), https://arxiv.org/abs/2205.08199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions and Structural Setup for Two-Layer Neural Network Compression

Defines the two-layer ReLU target and compressed networks, Gaussian population $L^2$ loss, ReLU
Gaussian correlation kernel matrices, cross-correlation vector, sub-Gaussian unit-norm weight and
bounded target-coefficient assumptions, optimal scaling coefficients, limit loss, limit objective,
and unit equiangular tight frame (ETF) conditions for `arXiv:2205.08199v4`.

## Main declarations

* `twoLayerNet`, `twoLayerNet_eq_shallowNetwork_eval`, `twoLayerNet_eq_reluRidgeNet`,
  `continuous_twoLayerNet`, `memLp_two_twoLayerNet_stdGaussian`.
* `populationLoss`, `populationLoss_nonneg`, `kernelMatrix`, `kernelMatrix_transpose`,
  `posSemidef_kernelMatrix`, `crossCorrelationVec`, `crossCorrelationVec_apply_eq_sum`.
* `IsSubgaussianUnitWeights`, `IsSubgaussianUnitWeights.sigmaW_pos`, `IsBoundedTargetCoeffs`,
  `IsBoundedTargetCoeffs.abs_mua_le`, `IsBoundedTargetCoeffs.A_pos`,
  `IsBoundedTargetCoeffs.indepFun_pair`, `IsBoundedTargetCoeffs.iIndepFun_pair`.
* `optimalScaling`, `optimalScaling_eq_smul_mulVec`, `limitLoss`, `optimalLimitScaling`,
  `limitObjective`, `limitObjective_nonneg`, `IsUnitETF`, `etfRegularSimplex_bridge`.

## Source correspondence

From `arxiv_version1.tex` (`arXiv:2205.08199v4`):

* `eq:out original` and `eq:pruned dnn`: `twoLayerNet` (bridged to `ShallowNetwork.eval` and
  `Real.reluRidgeNet`).
* `eq:arg inf`: `populationLoss`.
* `eq:define g` and `eq:vec`: `kernelMatrix` and `crossCorrelationVec`.
* Assumptions `(A-x)`, `(A-w)`, `(A-a)`, `(A-b)`: `ProbabilityTheory.stdGaussian` (`(A-x)`),
  `IsSubgaussianUnitWeights` (`(A-w)`), `IsBoundedTargetCoeffs` (`(A-a)`), and compact amplitude
  bounds `|b m| ≤ B` (`(A-b)`).
* `eq:optimal b when g fixed`, `eq:limit loss`, `eq:optimal b when g fixed2`, `eqn:simpleobj`:
  `optimalScaling`, `limitLoss`, `optimalLimitScaling`, `limitObjective`.
* `sec: ETF`: `IsUnitETF` and `etfRegularSimplex_bridge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08199

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Two-Layer Networks and Population Loss -/

section Networks

/-- Two-layer ReLU neural network `f(x) = N⁻¹ ∑ n, a n * Real.relu ⟪w n, x⟫_ℝ` (`eq:out original`,
`eq:pruned dnn`). -/
def twoLayerNet {d N : ℕ} (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ

theorem twoLayerNet_def {d N : ℕ} (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    twoLayerNet a w = fun x ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ := by rfl

@[simp] theorem twoLayerNet_apply {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet a w x = (N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ := by rfl

/-- Identification of `twoLayerNet` with `ShallowNetwork.eval Real.relu`. -/
theorem twoLayerNet_eq_shallowNetwork_eval {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet a w x = ShallowNetwork.eval Real.relu ⟨(N : ℝ)⁻¹ • a, w, 0⟩ x := by
  simp only [twoLayerNet_apply, ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, Finset.mul_sum, mul_assoc]

/-- Identification of `twoLayerNet` with `Real.reluRidgeNet`. -/
theorem twoLayerNet_eq_reluRidgeNet {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet a w x = Real.reluRidgeNet ((N : ℝ)⁻¹ • a) w 0 0 x := by
  simp only [twoLayerNet_apply, Real.reluRidgeNet_def, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, add_zero, zero_add, Finset.mul_sum, mul_assoc]

@[fun_prop] theorem continuous_twoLayerNet {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) : Continuous (twoLayerNet a w) := by
  rw [show twoLayerNet a w = Real.reluRidgeNet ((N : ℝ)⁻¹ • a) w 0 0 from
    funext (twoLayerNet_eq_reluRidgeNet a w)]
  exact Real.continuous_reluRidgeNet _ _ _ _

private lemma memLp_two_relu_inner_stdGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ Real.relu ⟪u, x⟫_ℝ) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hlin : MemLp (fun x ↦ ⟪u, x⟫_ℝ) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [innerSL_apply_apply] using
      IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ u) 2 (by norm_num)
  exact hlin.mono (Real.continuous_relu.comp (continuous_const.inner continuous_id)
    ).aestronglyMeasurable <| Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.relu_nonneg _), Real.norm_eq_abs]; exact Real.relu_le_abs _

/-- Every `twoLayerNet` is square-integrable under the standard Gaussian input `(A-x)`. -/
theorem memLp_two_twoLayerNet_stdGaussian {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    MemLp (twoLayerNet a w) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [twoLayerNet_def]
  exact (memLp_finsetSum Finset.univ fun n _ ↦
    (memLp_two_relu_inner_stdGaussian (w n)).const_mul (a n)).const_mul (N : ℝ)⁻¹

/-- Expected $L^2$ population loss `L(V, W)` under standard Gaussian inputs (`eq:arg inf`). -/
def populationLoss {d N M : ℕ} (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin M → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), (twoLayerNet a w x - twoLayerNet b v x) ^ 2
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem populationLoss_def {d N M : ℕ} (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin M → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w b v =
      ∫ x : EuclideanSpace ℝ (Fin d), (twoLayerNet a w x - twoLayerNet b v x) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rfl

theorem populationLoss_nonneg {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) : 0 ≤ populationLoss a w b v :=
  integral_nonneg fun _ ↦ sq_nonneg _

end Networks

/-! ### ReLU Gaussian Kernel Matrices and Cross-Correlation Vector -/

section KernelAndCorrelation

/-- ReLU Gaussian correlation matrix `G_{UV}` with `(i, j)` entry
`E[relu ⟪u i, X⟫ * relu ⟪v j, X⟫]` (`eq:define g`, `eq:vec`). -/
def kernelMatrix {d M N : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ x : EuclideanSpace ℝ (Fin d),
    Real.relu ⟪u i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem kernelMatrix_def {d M N : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    kernelMatrix u v = Matrix.of fun i j ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      Real.relu ⟪u i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rfl

@[simp] theorem kernelMatrix_apply {d M N : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin M) (j : Fin N) :
    kernelMatrix u v i j = ∫ x : EuclideanSpace ℝ (Fin d),
      Real.relu ⟪u i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rfl

theorem kernelMatrix_transpose {d M N : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : (kernelMatrix u v)ᵀ = kernelMatrix v u := by
  ext i j; simp only [Matrix.transpose_apply, kernelMatrix_apply, mul_comm]

/-- Self-correlation Gram matrices `kernelMatrix u u` are positive semidefinite. -/
theorem posSemidef_kernelMatrix {d M : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin d)) :
    (kernelMatrix u u).PosSemidef := by
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ Real.relu ⟪u i, x⟫_ℝ
  have hX_cont : Continuous X := by fun_prop
  have hX_sq : Integrable (fun x ↦ ‖X x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [show (fun x ↦ ‖X x‖ ^ 2) = fun x ↦ ∑ i : Fin M, (Real.relu ⟪u i, x⟫_ℝ) ^ 2 from
      funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact integrable_finsetSum _ fun i _ ↦ (memLp_two_relu_inner_stdGaussian (u i)).integrable_sq
  have hX_mem : MemLp X 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (memLp_two_iff_integrable_sq_norm hX_cont.aestronglyMeasurable).mpr hX_sq
  rw [show kernelMatrix u u = secondMomentMatrix (stdGaussian (EuclideanSpace ℝ (Fin d))) X by
    ext i j; simp [X]]
  exact posSemidef_secondMomentMatrix hX_mem

/-- Cross-correlation vector `s = N⁻¹ G_{VW} a` (`eq:vec loss`). -/
def crossCorrelationVec {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  (N : ℝ)⁻¹ • (kernelMatrix v w *ᵥ a)

theorem crossCorrelationVec_def {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    crossCorrelationVec a v w = (N : ℝ)⁻¹ • (kernelMatrix v w *ᵥ a) := by rfl

@[simp] theorem crossCorrelationVec_apply {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    crossCorrelationVec a v w i = (N : ℝ)⁻¹ * (kernelMatrix v w *ᵥ a) i := by rfl

/-- Coordinatewise sum expansion `[s]_i = N⁻¹ ∑ n, g(v i, w n) * a n`. -/
theorem crossCorrelationVec_apply_eq_sum {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    crossCorrelationVec a v w i = (N : ℝ)⁻¹ * ∑ n : Fin N, kernelMatrix v w i n * a n := by
  simp [crossCorrelationVec_apply, Matrix.mulVec, dotProduct]

end KernelAndCorrelation

/-! ### Target-Network Distributional Assumptions `(A-w)` and `(A-a)` -/

section Assumptions

/-- Assumption `(A-w)`: target weights `{w n}` are i.i.d. zero-mean unit-norm sub-Gaussian
random vectors with `‖w n‖_{ψ₂} ≤ σW / √d` (including explicit `MemOrliczPsi 2` regularity). -/
def IsSubgaussianUnitWeights {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (P : Measure Ω) (σW : ℝ) (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σW ∧ ProbabilityTheory.iIndepFun w P ∧ (∀ n, Measurable (w n)) ∧
    (∀ i j, P.map (w i) = P.map (w j)) ∧ (∀ n, ∫ ω, w n ω ∂P = 0) ∧
    (∀ n ω, ‖w n ω‖ = 1) ∧ ∀ n (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ∧
      psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt d

theorem isSubgaussianUnitWeights_def {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (P : Measure Ω) (σW : ℝ) (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSubgaussianUnitWeights P σW w =
      (0 ≤ σW ∧ ProbabilityTheory.iIndepFun w P ∧ (∀ n, Measurable (w n)) ∧
        (∀ i j, P.map (w i) = P.map (w j)) ∧ (∀ n, ∫ ω, w n ω ∂P = 0) ∧
        (∀ n ω, ‖w n ω‖ = 1) ∧ ∀ n (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
          MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ∧
          psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt d) := by rfl

@[simp] theorem isSubgaussianUnitWeights_iff {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (P : Measure Ω) (σW : ℝ) (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSubgaussianUnitWeights P σW w ↔
      0 ≤ σW ∧ ProbabilityTheory.iIndepFun w P ∧ (∀ n, Measurable (w n)) ∧
        (∀ i j, P.map (w i) = P.map (w j)) ∧ (∀ n, ∫ ω, w n ω ∂P = 0) ∧
        (∀ n ω, ‖w n ω‖ = 1) ∧ ∀ n (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
          MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ∧
          psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt d := by
  rw [isSubgaussianUnitWeights_def]

section SubgaussianProj

variable {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
  {P : Measure Ω} {σW : ℝ} {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)}

theorem IsSubgaussianUnitWeights.sigmaW_nonneg (h : IsSubgaussianUnitWeights P σW w) :
    0 ≤ σW := ((isSubgaussianUnitWeights_iff P σW w).mp h).1
theorem IsSubgaussianUnitWeights.iIndepFun (h : IsSubgaussianUnitWeights P σW w) :
    ProbabilityTheory.iIndepFun w P := ((isSubgaussianUnitWeights_iff P σW w).mp h).2.1
theorem IsSubgaussianUnitWeights.measurable (h : IsSubgaussianUnitWeights P σW w) (n : Fin N) :
    Measurable (w n) := ((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.1 n
theorem IsSubgaussianUnitWeights.map_eq (h : IsSubgaussianUnitWeights P σW w) (i j : Fin N) :
    P.map (w i) = P.map (w j) := ((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.2.1 i j
theorem IsSubgaussianUnitWeights.integral_eq_zero (h : IsSubgaussianUnitWeights P σW w)
    (n : Fin N) : ∫ ω, w n ω ∂P = 0 := ((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.2.2.1 n
theorem IsSubgaussianUnitWeights.norm_eq_one (h : IsSubgaussianUnitWeights P σW w)
    (n : Fin N) (ω : Ω) : ‖w n ω‖ = 1 :=
  ((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.2.2.2.1 n ω
theorem IsSubgaussianUnitWeights.memOrliczPsi_inner (h : IsSubgaussianUnitWeights P σW w)
    (n : Fin N) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P :=
  (((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.2.2.2.2 n u hu).1
theorem IsSubgaussianUnitWeights.psiOrliczNorm_inner_le (h : IsSubgaussianUnitWeights P σW w)
    (n : Fin N) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt d :=
  (((isSubgaussianUnitWeights_iff P σW w).mp h).2.2.2.2.2.2 n u hu).2

theorem IsSubgaussianUnitWeights.sigmaW_pos [IsProbabilityMeasure P]
    (h : IsSubgaussianUnitWeights P σW w) (hd : 0 < d) (hN : 0 < N) : 0 < σW := by
  let n₀ : Fin N := ⟨0, hN⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have he_norm (i : Fin d) : ‖e i‖ = 1 := by simp [e]
  have hpos_div : 0 < σW / Real.sqrt d := by
    by_contra hnp
    have hae_zero (i : Fin d) : (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ) =ᵐ[P] 0 := by
      have hnorm0 : psiOrliczNorm 2 (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ) P = 0 :=
        le_antisymm ((h.psiOrliczNorm_inner_le n₀ (he_norm i)).trans (le_of_not_gt hnp))
          (psiOrliczNorm_nonneg _ _ _)
      have he0 : eOrliczPsiNorm 2 (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ) P = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hnorm0).resolve_right
          (h.memOrliczPsi_inner n₀ (he_norm i))
      exact (eOrliczPsiNorm_eq_zero_iff two_pos
        (((continuous_const.inner continuous_id).measurable.comp
          (h.measurable n₀)).aestronglyMeasurable)).mp he0
    obtain ⟨ω, hω⟩ := (ae_all_iff.mpr hae_zero).exists
    have hsum : ∑ i : Fin d, (⟪e i, w n₀ ω⟫_ℝ) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) (h.norm_eq_one n₀ ω)
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [e, EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using h1
    linarith [show ∑ i : Fin d, (⟪e i, w n₀ ω⟫_ℝ) ^ 2 = 0 from
      Finset.sum_eq_zero fun i _ ↦ by simp [hω i]]
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))).mp hpos_div

end SubgaussianProj

/-- Assumption `(A-a)`: target scaling coefficients `{a n}` are i.i.d. bounded random variables
(`|a n| ≤ A`), independent of the target weights `{w n}`, with nonzero mean `μa ≠ 0`. -/
def IsBoundedTargetCoeffs {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
    (P : Measure Ω) (A μa : ℝ) (w : Fin N → Ω → E) (a : Fin N → Ω → ℝ) : Prop :=
  0 ≤ A ∧ μa ≠ 0 ∧ ProbabilityTheory.iIndepFun a P ∧
    IndepFun (fun ω n ↦ w n ω) (fun ω n ↦ a n ω) P ∧ (∀ n, Measurable (a n)) ∧
    (∀ i j, P.map (a i) = P.map (a j)) ∧ (∀ n ω, |a n ω| ≤ A) ∧ ∀ n, ∫ ω, a n ω ∂P = μa

theorem isBoundedTargetCoeffs_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
    (P : Measure Ω) (A μa : ℝ) (w : Fin N → Ω → E) (a : Fin N → Ω → ℝ) :
    IsBoundedTargetCoeffs P A μa w a =
      (0 ≤ A ∧ μa ≠ 0 ∧ ProbabilityTheory.iIndepFun a P ∧
        IndepFun (fun ω n ↦ w n ω) (fun ω n ↦ a n ω) P ∧ (∀ n, Measurable (a n)) ∧
        (∀ i j, P.map (a i) = P.map (a j)) ∧ (∀ n ω, |a n ω| ≤ A) ∧
        ∀ n, ∫ ω, a n ω ∂P = μa) := by rfl

@[simp] theorem isBoundedTargetCoeffs_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ℕ} (P : Measure Ω) (A μa : ℝ) (w : Fin N → Ω → E) (a : Fin N → Ω → ℝ) :
    IsBoundedTargetCoeffs P A μa w a ↔
      0 ≤ A ∧ μa ≠ 0 ∧ ProbabilityTheory.iIndepFun a P ∧
        IndepFun (fun ω n ↦ w n ω) (fun ω n ↦ a n ω) P ∧ (∀ n, Measurable (a n)) ∧
        (∀ i j, P.map (a i) = P.map (a j)) ∧ (∀ n ω, |a n ω| ≤ A) ∧
        ∀ n, ∫ ω, a n ω ∂P = μa := by rw [isBoundedTargetCoeffs_def]

section BoundedTargetProj

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
  {P : Measure Ω} {A μa : ℝ} {w : Fin N → Ω → E} {a : Fin N → Ω → ℝ}

theorem IsBoundedTargetCoeffs.A_nonneg (h : IsBoundedTargetCoeffs P A μa w a) : 0 ≤ A :=
  ((isBoundedTargetCoeffs_iff P A μa w a).mp h).1
theorem IsBoundedTargetCoeffs.mua_ne_zero (h : IsBoundedTargetCoeffs P A μa w a) : μa ≠ 0 :=
  ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.1
theorem IsBoundedTargetCoeffs.iIndepFun (h : IsBoundedTargetCoeffs P A μa w a) :
    ProbabilityTheory.iIndepFun a P := ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.1
theorem IsBoundedTargetCoeffs.indepFun_weights (h : IsBoundedTargetCoeffs P A μa w a) :
    IndepFun (fun ω n ↦ w n ω) (fun ω n ↦ a n ω) P :=
  ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.2.1
theorem IsBoundedTargetCoeffs.measurable (h : IsBoundedTargetCoeffs P A μa w a) (n : Fin N) :
    Measurable (a n) := ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.2.2.1 n
theorem IsBoundedTargetCoeffs.map_eq (h : IsBoundedTargetCoeffs P A μa w a) (i j : Fin N) :
    P.map (a i) = P.map (a j) := ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.2.2.2.1 i j
theorem IsBoundedTargetCoeffs.abs_le (h : IsBoundedTargetCoeffs P A μa w a)
    (n : Fin N) (ω : Ω) : |a n ω| ≤ A :=
  ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.2.2.2.2.1 n ω
theorem IsBoundedTargetCoeffs.integral_eq (h : IsBoundedTargetCoeffs P A μa w a) (n : Fin N) :
    ∫ ω, a n ω ∂P = μa := ((isBoundedTargetCoeffs_iff P A μa w a).mp h).2.2.2.2.2.2.2 n

theorem IsBoundedTargetCoeffs.abs_mua_le [IsProbabilityMeasure P]
    (h : IsBoundedTargetCoeffs P A μa w a) (hN : 0 < N) : |μa| ≤ A := by
  let n₀ : Fin N := ⟨0, hN⟩
  have hint : Integrable (a n₀) P :=
    Integrable.of_bound (h.measurable n₀).aestronglyMeasurable A
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using h.abs_le n₀ ω)
  calc |μa| = ‖∫ ω, a n₀ ω ∂P‖ := by rw [h.integral_eq n₀, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖a n₀ ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _, A ∂P := integral_mono hint.norm (integrable_const A) fun ω ↦ by
        simpa [Real.norm_eq_abs] using h.abs_le n₀ ω
    _ = A := by simp

theorem IsBoundedTargetCoeffs.A_pos [IsProbabilityMeasure P]
    (h : IsBoundedTargetCoeffs P A μa w a) (hN : 0 < N) : 0 < A :=
  lt_of_lt_of_le (abs_pos.mpr h.mua_ne_zero) (h.abs_mua_le hN)

theorem IsBoundedTargetCoeffs.indepFun_pair (h : IsBoundedTargetCoeffs P A μa w a)
    (n : Fin N) : IndepFun (w n) (a n) P :=
  h.indepFun_weights.comp (measurable_pi_apply n) (measurable_pi_apply n)

theorem IsBoundedTargetCoeffs.iIndepFun_pair (h : IsBoundedTargetCoeffs P A μa w a)
    (hw_indep : ProbabilityTheory.iIndepFun w P) (hw_meas : ∀ n, Measurable (w n)) :
    ProbabilityTheory.iIndepFun (fun n ω ↦ (w n ω, a n ω)) P := by
  have hP : IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure
  let e : (Fin N → E × ℝ) ≃ᵐ (Fin N → E) × (Fin N → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow E ℝ (Fin N)
  have hmeas_wa : Measurable (fun ω ↦ (fun n ↦ w n ω, fun n ↦ a n ω)) :=
    (measurable_pi_iff.mpr hw_meas).prodMk (measurable_pi_iff.mpr h.measurable)
  have hmap_prod : P.map (fun ω ↦ (fun n ↦ w n ω, fun n ↦ a n ω)) =
      (Measure.pi fun n ↦ P.map (w n)).prod (Measure.pi fun n ↦ P.map (a n)) := by
    rw [← hw_indep.map_fun_eq_pi_map fun n ↦ (hw_meas n).aemeasurable,
      ← h.iIndepFun.map_fun_eq_pi_map fun n ↦ (h.measurable n).aemeasurable]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hw_meas).aemeasurable
      (measurable_pi_iff.mpr h.measurable).aemeasurable).mp h.indepFun_weights
  have hmp := (measurePreserving_arrowProdEquivProdArrow E ℝ (Fin N)
    (fun n ↦ P.map (w n)) (fun n ↦ P.map (a n))).symm
  refine (iIndepFun_iff_map_fun_eq_pi_map fun n ↦
    ((hw_meas n).prodMk (h.measurable n)).aemeasurable).mpr ?_
  rw [show (fun ω n ↦ (w n ω, a n ω)) =
      e.symm ∘ (fun ω ↦ (fun n ↦ w n ω, fun n ↦ a n ω)) from rfl,
    ← Measure.map_map e.symm.measurable hmeas_wa, hmap_prod, hmp.map_eq]
  exact congrArg Measure.pi (funext fun n ↦
    ((indepFun_iff_map_prod_eq_prod_map_map (hw_meas n).aemeasurable
      (h.measurable n).aemeasurable).mp (h.indepFun_pair n)).symm)

end BoundedTargetProj

end Assumptions

/-! ### Optimal Scalings, Limit Loss, Limit Objective, and Unit ETFs -/

section LimitAndETF

/-- Optimal compressed output weights `b^*(G_{VV}) = M G_{VV}^+ s`
(`eq:optimal b when g fixed`). -/
def optimalScaling {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  (M : ℝ) • ((kernelMatrix v v).covariancePseudoInverse *ᵥ crossCorrelationVec a v w)

theorem optimalScaling_def {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    optimalScaling a v w =
      (M : ℝ) • ((kernelMatrix v v).covariancePseudoInverse *ᵥ crossCorrelationVec a v w) := by
  rfl

@[simp] theorem optimalScaling_apply {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    optimalScaling a v w i =
      (M : ℝ) * ((kernelMatrix v v).covariancePseudoInverse *ᵥ crossCorrelationVec a v w) i := by
  rfl

/-- Equivalent matrix-product form `b^*(G_{VV}) = (M / N) G_{VV}^+ G_{VW} a`. -/
theorem optimalScaling_eq_smul_mulVec {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    optimalScaling a v w =
      ((M : ℝ) / (N : ℝ)) •
        ((kernelMatrix v v).covariancePseudoInverse *ᵥ (kernelMatrix v w *ᵥ a)) := by
  simp only [optimalScaling_def, crossCorrelationVec_def, Matrix.mulVec_smul, smul_smul,
    div_eq_mul_inv]

/-- Asymptotic limit loss `L̃(V, W)` (`eq:limit loss`). -/
def limitLoss {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
    2 / (M : ℝ) * (μa / (2 * Real.pi)) * (b ⬝ᵥ 1) +
    (M : ℝ)⁻¹ ^ 2 * (b ⬝ᵥ kernelMatrix v v *ᵥ b)

theorem limitLoss_def {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    limitLoss μa a w b v =
      (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
        2 / (M : ℝ) * (μa / (2 * Real.pi)) * (b ⬝ᵥ 1) +
        (M : ℝ)⁻¹ ^ 2 * (b ⬝ᵥ kernelMatrix v v *ᵥ b) := by rfl

/-- Optimal scaling coefficients `b̃^*(G_{VV}) = (M μa / (2π)) G_{VV}^+ 1` for the limit loss
(`eq:optimal b when g fixed2`). -/
def optimalLimitScaling {d M : ℕ} (μa : ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  ((M : ℝ) * μa / (2 * Real.pi)) • ((kernelMatrix v v).covariancePseudoInverse *ᵥ 1)

theorem optimalLimitScaling_def {d M : ℕ} (μa : ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    optimalLimitScaling μa v =
      ((M : ℝ) * μa / (2 * Real.pi)) • ((kernelMatrix v v).covariancePseudoInverse *ᵥ 1) := by rfl

@[simp] theorem optimalLimitScaling_apply {d M : ℕ} (μa : ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    optimalLimitScaling μa v i =
      ((M : ℝ) * μa / (2 * Real.pi)) * ((kernelMatrix v v).covariancePseudoInverse *ᵥ 1) i := by
  rfl

/-- Target-independent limit objective `R̃(V) = 1ᵀ G_{VV}^+ 1` (`eqn:simpleobj`). -/
def limitObjective {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 : Fin M → ℝ) ⬝ᵥ (kernelMatrix v v).covariancePseudoInverse *ᵥ 1

theorem limitObjective_def {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    limitObjective v =
      (1 : Fin M → ℝ) ⬝ᵥ (kernelMatrix v v).covariancePseudoInverse *ᵥ 1 := by rfl

theorem limitObjective_nonneg {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ limitObjective v := by
  simpa [limitObjective_def] using
    (Matrix.posSemidef_covariancePseudoInverse (kernelMatrix v v)).dotProduct_mulVec_nonneg 1

/-- Unit regular simplex equiangular tight frame condition (`sec: ETF`): `‖v i‖ = 1` for all
`i` and `⟪v i, v j⟫_ℝ = -(M - 1)⁻¹` for all `i ≠ j`. -/
def IsUnitETF {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -((M : ℝ) - 1)⁻¹

theorem isUnitETF_def {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsUnitETF v =
      ((∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -((M : ℝ) - 1)⁻¹) := by rfl

@[simp] theorem isUnitETF_iff {d M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsUnitETF v ↔ (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -((M : ℝ) - 1)⁻¹ := by
  rw [isUnitETF_def]

theorem IsUnitETF.unit_norm {d M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : IsUnitETF v) (i : Fin M) : ‖v i‖ = 1 := ((isUnitETF_iff v).mp hv).1 i

theorem IsUnitETF.inner_of_ne {d M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : IsUnitETF v) {i j : Fin M} (hij : i ≠ j) :
    ⟪v i, v j⟫_ℝ = -((M : ℝ) - 1)⁻¹ := ((isUnitETF_iff v).mp hv).2 i j hij

/-- Bridge between `IsUnitETF` (for `M = d + 1`) and `Matrix.IsRegularSimplexETF` on the column
matrix `Φ := Matrix.of fun i m ↦ (v m).ofLp i`. -/
theorem etfRegularSimplex_bridge {d M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : IsUnitETF v) (hM : M = d + 1) :
    Matrix.IsRegularSimplexETF (Matrix.of fun i m ↦ (v m).ofLp i)
      ((M : ℝ) / (d : ℝ)) 1 ((d : ℝ)⁻¹) := by
  have hd : 0 < d := by
    by_contra hd0; have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hnorm := hv.unit_norm ⟨0, by omega⟩; subst hd_eq
    rw [Subsingleton.elim (v _) 0, norm_zero] at hnorm; exact absurd hnorm zero_ne_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM_real : (M : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hM
  let A : ℝ := (M : ℝ) / (d : ℝ)
  let a : ℝ := (d : ℝ)⁻¹
  let Φ : Matrix (Fin d) (Fin M) ℝ := Matrix.of fun i m ↦ (v m).ofLp i
  have hcol (m : Fin M) : Matrix.frameCol Φ m = v m := by ext i; rfl
  have hinner_ne {j k : Fin M} (hjk : j ≠ k) : ⟪v j, v k⟫_ℝ = -a := by
    rw [hv.inner_of_ne hjk, hM_real, add_sub_cancel_right]
  let G : Matrix (Fin M) (Fin M) ℝ := Φᵀ * Φ
  have hG_entry (j k : Fin M) : G j k = (if j = k then A else 0) - a := by
    change (Φᴴ * Φ) j k = _
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, hcol j, hcol k]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv.unit_norm j, one_pow]
      dsimp [A, a]; field_simp [hd_pos.ne']; linarith [hM_real]
    · simp only [hjk, ↓reduceIte, zero_sub, hinner_ne hjk]
  have hG_sq : G * G = A • G := by
    ext j k; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hG_entry]
    have hsum : (∑ l : Fin M, ((if j = l then A else 0) - a) * ((if l = k then A else 0) - a)) =
        (if j = k then A ^ 2 else 0) - 2 * A * a + (M : ℝ) * a ^ 2 := by
      have hterm (l : Fin M) : ((if j = l then A else 0) - a) * ((if l = k then A else 0) - a) =
          (if j = l ∧ l = k then A ^ 2 else 0) - A * a * (if j = l then 1 else 0) -
            A * a * (if l = k then 1 else 0) + a ^ 2 := by
        rcases eq_or_ne j l with h1 | h1 <;> rcases eq_or_ne l k with h2 | h2
        · subst h1 h2; simp only [↓reduceIte, and_self]; ring
        · subst h1; simp only [h2, ↓reduceIte, and_false]; ring
        · subst h2; simp only [h1, ↓reduceIte, false_and]; ring
        · simp only [h1, h2, ↓reduceIte, and_false]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (∑ l : Fin M, if j = l ∧ l = k then A ^ 2 else 0) =
          if j = k then A ^ 2 else 0 := by
        by_cases hjk : j = k
        · subst hjk
          rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (by simp)]; simp
        · simp [show ∀ l : Fin M, ¬(j = l ∧ l = k) from fun _ ⟨h1, h2⟩ ↦ hjk (h1.trans h2), hjk]
      simp [h1, Finset.sum_ite_eq, Finset.sum_ite_eq']; ring
    rw [hsum]
    have hconst : -2 * A * a + (M : ℝ) * a ^ 2 = -(A * a) := by
      dsimp [A, a]; field_simp [hd_pos.ne']; rw [hM_real]; ring
    by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte] <;> linarith
  have hG_tr : G.trace = (M : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, hG_entry, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    dsimp [A, a]; field_simp [hd_pos.ne']; rw [hM_real]; ring
  let T : Matrix (Fin d) (Fin d) ℝ := Φ * Φᵀ
  have hT_tr : T.trace = (M : ℝ) := by rw [← hG_tr]; exact Matrix.trace_mul_comm Φ Φᵀ
  have hT_sq_tr : (T * T).trace = A * (M : ℝ) := by
    rw [show T * T = (Φ * G) * Φᵀ by simp only [T, G, Matrix.mul_assoc],
      Matrix.trace_mul_comm (Φ * G) Φᵀ, ← Matrix.mul_assoc, show Φᵀ * Φ = G from rfl, hG_sq,
      Matrix.trace_smul, hG_tr, smul_eq_mul]
  let D : Matrix (Fin d) (Fin d) ℝ := T - A • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hD_tr : (Dᵀ * D).trace = 0 := by
    have hmul : Dᵀ * D = T * T - (2 * A) • T + A ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [show Dᵀ = D by simp [D, T, Matrix.transpose_mul]]; dsimp [D]; ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hT_sq_tr,
      hT_tr, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    dsimp [A]; field_simp [hd_pos.ne']; ring
  have hT_eq : T = A • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hexp : (Dᵀ * D).trace = ∑ i : Fin d, ∑ j : Fin d, D i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [hD_tr] at hexp
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (D i j)).mp hexp.symm
    exact sub_eq_zero.mp <| Matrix.ext fun i j ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (D i k)).mp
        (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  refine Matrix.isRegularSimplexETF_iff.mpr
    ⟨Matrix.isSimplexETF_iff.mpr ⟨Matrix.isETF_iff.mpr ⟨⟨div_pos (by linarith) hd_pos, ?_⟩,
      ⟨zero_lt_one, by positivity, ?_, ?_⟩⟩, ?_⟩, ?_⟩
  · simpa [T, Φ, A] using hT_eq
  · intro m; rw [hcol m, hv.unit_norm m, one_pow]
  · intro j k hjk
    rw [hcol j, hcol k, hinner_ne hjk, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · simp [hM]
  · intro j k hjk; rw [hcol j, hcol k, hinner_ne hjk]; rfl

end LimitAndETF

end Papers.arxiv_2205_08199

end
