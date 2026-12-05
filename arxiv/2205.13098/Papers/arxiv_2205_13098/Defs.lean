module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Peng Chen, Mert Pilanci, Wuchen
   Li, "Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex
   Optimization", arXiv:2205.13098 (v1), https://arxiv.org/abs/2205.13098. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteRelaxation
public import PaperLib.Optimization.Conic.SymmetricSDP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Convex Neural Wasserstein Descent (`arXiv:2205.13098v1`)

Core definitions, squared-ReLU two-layer networks, primal–dual optimization problems, hyperplane
arrangements, homogenized trust-region SDP blocks, relaxed dual/bidual SDPs, and algorithm state
transitions for Y. Wang, P. Chen, M. Pilanci, and W. Li, *Optimal Neural Network Approximation of
Wasserstein Gradient Direction via Convex Optimization* (`arXiv:2205.13098v1`).

## Main declarations

- Matrix Frobenius inner product and norm: `⟪A, B⟫_ℝ` and `‖A‖` from
  `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.Norms.Frobenius`).
- Squared-ReLU activation and derivatives: `squaredRelu`, `squaredReluDeriv`,
  `squaredReluSecondDerivLeft` (`ψ''(0) = 0`), `squaredReluSecondDerivRight` (`ψ''(0) = 2`).
- Two-layer squared-ReLU neural network: `twoLayerNet`, `twoLayerGrad`, `twoLayerLaplacian`,
  `cubicReg`.
- Optimization formulations: `scaledRegParam`, `wgdRegObj`, `wgdRepObj`, `IsRescaledFeasible`,
  `primalSlack`, `primalSlackObj`, `IsPrimalSlackFeasible`, `dualObj`, `dualConstraintTerm`,
  `IsDualFeasible`.
- Hyperplane arrangements and SDP blocks: `signDiag`, `strictSignDiag`, `arrangementFinset`,
  `strictArrangementFinset`, `dualQuadMat`, `biasQuadMat`, `homogDualQuadMat`, `homogBiasQuadMat`,
  `normBoundBlock`, `signBoundBlock`, `cornerMat`.
- Trust-region SDP, relaxed dual SDP, relaxed bidual SDP, and regularization thresholds:
  `IsTrustRegionSDPFeasible`, `trustRegionSDPObj`, `IsTrustRegionDualFeasible`,
  `trustRegionDualObj`, `IsRelaxedDualFeasible`, `adjointDualQuad`, `IsRelaxedBidualFeasible`,
  `relaxedBidualObj`, `HasRelaxedDualSlater`, `IsRegLowerFeasible`, `regLowerThreshold`,
  `IsRegFixedFeasible`, `regUpperThreshold`, `cnwdStep`.

## Source correspondence

- , , ,
  (`arxiv.tex:416-454`)
- , ,  (`arxiv.tex:460-493`)
- , ,  (`arxiv.tex:508-548`)
-  (`arxiv.tex:678-696`),  (`arxiv.tex:898-932`)
- ,  (`arxiv.tex:1049-1063`)

## Formalization notes

See `Papers/arxiv_2205_13098/README.md` (`## Formalization Notes`). In particular,
`arxiv.tex:504` chooses `ψ''(0) = 0` while `arxiv.tex:509` uses `1(Xw ≥ 0)`; both
`squaredReluSecondDerivLeft` (`ψ''(0) = 0`) and `squaredReluSecondDerivRight` (`ψ''(0) = 2`)
as well as both `arrangementFinset` (`≥ 0`) and `strictArrangementFinset` (`> 0`) are defined
here so both the original paper statements and their sharp repairs can be formulated cleanly.
-/

public section

namespace Papers.arxiv_2205_13098

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Squared-ReLU Activation and Two-Layer Neural Networks -/

section SquaredRelu

/-- Squared ReLU activation `ψ(z) = (max 0 z)^2`. -/
def squaredRelu (z : ℝ) : ℝ :=
  (max 0 z) ^ 2

lemma squaredRelu_def (z : ℝ) : squaredRelu z = (max 0 z) ^ 2 :=
  by rfl

@[simp, grind =]
lemma squaredRelu_of_nonpos {z : ℝ} (hz : z ≤ 0) : squaredRelu z = 0 := by
  simp [squaredRelu_def, max_eq_left hz]

@[simp, grind =]
lemma squaredRelu_of_nonneg {z : ℝ} (hz : 0 ≤ z) : squaredRelu z = z ^ 2 := by
  simp [squaredRelu_def, max_eq_right hz]

lemma squaredRelu_nonneg (z : ℝ) : 0 ≤ squaredRelu z :=
  sq_nonneg _

/-- Derivative `ψ'(z) = 2 * max 0 z` of `squaredRelu`. -/
def squaredReluDeriv (z : ℝ) : ℝ :=
  2 * max 0 z

lemma squaredReluDeriv_def (z : ℝ) : squaredReluDeriv z = 2 * max 0 z :=
  by rfl

@[simp, grind =]
lemma squaredReluDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) : squaredReluDeriv z = 0 := by
  simp [squaredReluDeriv_def, max_eq_left hz]

@[simp, grind =]
lemma squaredReluDeriv_of_nonneg {z : ℝ} (hz : 0 ≤ z) : squaredReluDeriv z = 2 * z := by
  simp [squaredReluDeriv_def, max_eq_right hz]

lemma squaredReluDeriv_nonneg (z : ℝ) : 0 ≤ squaredReluDeriv z :=
  mul_nonneg (by norm_num) (le_max_left 0 z)

lemma squaredReluDeriv_smul_of_pos {s : ℝ} (hs : 0 < s) (z : ℝ) :
    squaredReluDeriv (s * z) = s * squaredReluDeriv z := by
  simp only [squaredReluDeriv_def]
  have hmax : max 0 (s * z) = s * max 0 z := by
    rw [mul_max_of_nonneg (0 : ℝ) z hs.le, mul_zero]
  rw [hmax]
  ring

/-- Left-derivative second derivative convention `ψ''(z) = 2` for `z > 0` and `0` for `z ≤ 0`
(paper convention at `arxiv.tex:504`). -/
noncomputable def squaredReluSecondDerivLeft (z : ℝ) : ℝ :=
  if 0 < z then 2 else 0

lemma squaredReluSecondDerivLeft_def (z : ℝ) :
    squaredReluSecondDerivLeft z = if 0 < z then 2 else 0 :=
  by rfl

@[simp, grind =]
lemma squaredReluSecondDerivLeft_of_pos {z : ℝ} (hz : 0 < z) :
    squaredReluSecondDerivLeft z = 2 :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

@[simp, grind =]
lemma squaredReluSecondDerivLeft_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    squaredReluSecondDerivLeft z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hz h).elim

lemma squaredReluSecondDerivLeft_smul_of_pos {s : ℝ} (hs : 0 < s) (z : ℝ) :
    squaredReluSecondDerivLeft (s * z) = squaredReluSecondDerivLeft z := by
  simp only [squaredReluSecondDerivLeft_def, mul_pos_iff_of_pos_left hs]

/-- Right-derivative second derivative convention `ψ''(z) = 2` for `z ≥ 0` and `0` for `z < 0`. -/
noncomputable def squaredReluSecondDerivRight (z : ℝ) : ℝ :=
  if 0 ≤ z then 2 else 0

lemma squaredReluSecondDerivRight_def (z : ℝ) :
    squaredReluSecondDerivRight z = if 0 ≤ z then 2 else 0 :=
  by rfl

@[simp, grind =]
lemma squaredReluSecondDerivRight_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    squaredReluSecondDerivRight z = 2 :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

@[simp, grind =]
lemma squaredReluSecondDerivRight_of_neg {z : ℝ} (hz : z < 0) :
    squaredReluSecondDerivRight z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz h).elim

lemma squaredReluSecondDerivRight_smul_of_pos {s : ℝ} (hs : 0 < s) (z : ℝ) :
    squaredReluSecondDerivRight (s * z) = squaredReluSecondDerivRight z := by
  simp only [squaredReluSecondDerivRight_def, mul_nonneg_iff_of_pos_left hs]

/-- Two-layer squared-ReLU neural network `Φ_{W, α}(x) = ∑ i, α i * ψ(⟪w_i, x⟫)`. -/
noncomputable def twoLayerNet {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, α i * squaredRelu (inner ℝ (W i) x)

lemma twoLayerNet_def {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet W α x = ∑ i : Fin m, α i * squaredRelu (inner ℝ (W i) x) :=
  by rfl

/-- Exact gradient formula `∇ Φ_{W, α}(x) = ∑ i, (α i * ψ'(⟪w_i, x⟫)) • w_i`. -/
noncomputable def twoLayerGrad {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin m, (α i * squaredReluDeriv (inner ℝ (W i) x)) • W i

lemma twoLayerGrad_def {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerGrad W α x = ∑ i : Fin m, (α i * squaredReluDeriv (inner ℝ (W i) x)) • W i :=
  by rfl

/-- Laplacian formula `∑ i, α i * ‖w_i‖^2 * ψ''(⟪w_i, x⟫)` parameterized by `ψ''`. -/
noncomputable def twoLayerLaplacian {d m : ℕ} (ψ'' : ℝ → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, α i * ‖W i‖ ^ 2 * ψ'' (inner ℝ (W i) x)

lemma twoLayerLaplacian_def {d m : ℕ} (ψ'' : ℝ → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerLaplacian ψ'' W α x = ∑ i : Fin m, α i * ‖W i‖ ^ 2 * ψ'' (inner ℝ (W i) x) :=
  by rfl

/-- Cubic regularization term `R(W, α) = ∑ i, (‖w_i‖^3 + |α_i|^3)` (`arxiv.tex:453`). -/
noncomputable def cubicReg {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (‖W i‖ ^ 3 + |α i| ^ 3)

lemma cubicReg_def {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    cubicReg W α = ∑ i : Fin m, (‖W i‖ ^ 3 + |α i| ^ 3) :=
  by rfl

end SquaredRelu

/-! ### Primal and Dual Optimization Formulations -/

section PrimalAndDual

/-- Rescaled regularization constant `β̃ = 3 * 2^(-5/3) * N * β` (`arxiv.tex:469`). -/
noncomputable def scaledRegParam (N : ℕ) (β : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (N : ℝ) * β

lemma scaledRegParam_def (N : ℕ) (β : ℝ) :
    scaledRegParam N β = 3 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (N : ℝ) * β :=
  by rfl

lemma scaledRegParam_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ scaledRegParam N β := by
  rw [scaledRegParam_def]
  positivity

lemma scaledRegParam_pos {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    0 < scaledRegParam N β := by
  rw [scaledRegParam_def]
  positivity

/-- Objective of the original regularized variational problem `(equ:wgd_reg)` (`arxiv.tex:432`). -/
noncomputable def wgdRegObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ n : Fin N, ‖twoLayerGrad W α (x n)‖ ^ 2 +
    (1 / (N : ℝ)) * ∑ n : Fin N, inner ℝ (twoLayerGrad W α (x n)) (y n) +
    (1 / (N : ℝ)) * ∑ n : Fin N, twoLayerLaplacian ψ'' W α (x n) +
    (β / 2) * cubicReg W α

lemma wgdRegObj_def {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    wgdRegObj ψ'' x y β W α =
      (1 / (2 * (N : ℝ))) * ∑ n : Fin N, ‖twoLayerGrad W α (x n)‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ n : Fin N, inner ℝ (twoLayerGrad W α (x n)) (y n) +
        (1 / (N : ℝ)) * ∑ n : Fin N, twoLayerLaplacian ψ'' W α (x n) +
        (β / 2) * cubicReg W α :=
  by rfl

/-- Objective of the rescaled unit-ball primal problem `(equ:wgd_reg_rep)` (`arxiv.tex:462`). -/
noncomputable def wgdRepObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (βTilde : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin N, ‖twoLayerGrad W α (x n)‖ ^ 2 +
    ∑ n : Fin N, twoLayerLaplacian ψ'' W α (x n) +
    ∑ n : Fin N, inner ℝ (twoLayerGrad W α (x n)) (y n) +
    βTilde * ∑ i : Fin m, |α i|

lemma wgdRepObj_def {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (βTilde : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    wgdRepObj ψ'' x y βTilde W α =
      (1 / 2 : ℝ) * ∑ n : Fin N, ‖twoLayerGrad W α (x n)‖ ^ 2 +
        ∑ n : Fin N, twoLayerLaplacian ψ'' W α (x n) +
        ∑ n : Fin N, inner ℝ (twoLayerGrad W α (x n)) (y n) +
        βTilde * ∑ i : Fin m, |α i| :=
  by rfl

/-- Unit-ball weight constraint `∀ i, ‖W i‖ ≤ 1` in `(equ:wgd_reg_rep)`. -/
def IsRescaledFeasible {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin m, ‖W i‖ ≤ 1

lemma isRescaledFeasible_def {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsRescaledFeasible W = ∀ i : Fin m, ‖W i‖ ≤ 1 :=
  by rfl

@[simp, grind =]
lemma isRescaledFeasible_iff {d m : ℕ} {W : Fin m → EuclideanSpace ℝ (Fin d)} :
    IsRescaledFeasible W ↔ ∀ i : Fin m, ‖W i‖ ≤ 1 :=
  by rfl

/-- Matrix `X ∈ ℝ^{N × d}` whose `n`-th row is sample `x n` (`arxiv.tex:505`). -/
def sampleMatrix {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun n j ↦ (x n).ofLp j

lemma sampleMatrix_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleMatrix x = Matrix.of fun n j ↦ (x n).ofLp j :=
  by rfl

@[simp, grind =]
lemma sampleMatrix_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) (j : Fin d) :
    sampleMatrix x n j = (x n).ofLp j :=
  by rfl

/-- Slack matrix `Z ∈ ℝ^{N × d}` whose `n`-th row is `twoLayerGrad W α (x n)` (`arxiv.tex:472`). -/
noncomputable def primalSlack {d N m : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun n j ↦ (twoLayerGrad W α (x n)).ofLp j

lemma primalSlack_def {d N m : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    primalSlack x W α = Matrix.of fun n j ↦ (twoLayerGrad W α (x n)).ofLp j :=
  by rfl

@[simp, grind =]
lemma primalSlack_apply {d N m : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (n : Fin N) (j : Fin d) :
    primalSlack x W α n j = (twoLayerGrad W α (x n)).ofLp j :=
  by rfl

/-- Objective of the slack primal problem `(cvx_nn:p)` (`arxiv.tex:478`). -/
noncomputable def primalSlackObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Z : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z‖ ^ 2 +
    ∑ n : Fin N, ∑ i : Fin m,
      α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) +
    ⟪Y, Z⟫_ℝ +
    βTilde * ∑ i : Fin m, |α i|

lemma primalSlackObj_def {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Z : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    primalSlackObj ψ'' X Y βTilde Z W α =
      (1 / 2 : ℝ) * ‖Z‖ ^ 2 +
        ∑ n : Fin N, ∑ i : Fin m,
          α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) +
        ⟪Y, Z⟫_ℝ +
        βTilde * ∑ i : Fin m, |α i| :=
  by rfl

/-- Feasibility for `(cvx_nn:p)` (`arxiv.tex:479`). -/
def IsPrimalSlackFeasible {d N m : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Z : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) : Prop :=
  (∀ (n : Fin N) (j : Fin d),
    Z n j = ∑ i : Fin m, α i * (W i).ofLp j *
      squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) ∧
    ∀ i : Fin m, ‖W i‖ ≤ 1

lemma isPrimalSlackFeasible_def {d N m : ℕ} (X Z : Matrix (Fin N) (Fin d) ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    IsPrimalSlackFeasible X Z W α =
      ((∀ (n : Fin N) (j : Fin d),
        Z n j = ∑ i : Fin m, α i * (W i).ofLp j *
          squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) ∧
        ∀ i : Fin m, ‖W i‖ ≤ 1) :=
  by rfl

@[simp, grind =]
lemma isPrimalSlackFeasible_iff {d N m : ℕ} {X Z : Matrix (Fin N) (Fin d) ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} :
    IsPrimalSlackFeasible X Z W α ↔
      (∀ (n : Fin N) (j : Fin d),
        Z n j = ∑ i : Fin m, α i * (W i).ofLp j *
          squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) ∧
        ∀ i : Fin m, ‖W i‖ ≤ 1 :=
  by rfl

/-- Dual objective `-(1/2) ‖Λ + Y‖_F^2` of `(cvx_nn:d)` and `(cvx_nn:d_relax)` (`arxiv.tex:488`). -/
noncomputable def dualObj {d N : ℕ} (Y Lam : Matrix (Fin N) (Fin d) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ‖Lam + Y‖ ^ 2

lemma dualObj_def {d N : ℕ} (Y Lam : Matrix (Fin N) (Fin d) ℝ) :
    dualObj Y Lam = -(1 / 2 : ℝ) * ‖Lam + Y‖ ^ 2 :=
  by rfl

lemma dualObj_nonpos {d N : ℕ} (Y Lam : Matrix (Fin N) (Fin d) ℝ) :
    dualObj Y Lam ≤ 0 := by
  rw [dualObj_def, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg _))

/-- Expression `∑ n, (‖w‖^2 ψ''(x_n^T w) - λ_n^T w ψ'(x_n^T w))` inside the dual constraint
(`arxiv.tex:488`). -/
noncomputable def dualConstraintTerm {d N : ℕ} (ψ'' : ℝ → ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N,
    (‖w‖ ^ 2 * ψ'' (∑ j : Fin d, X n j * w.ofLp j) -
      (∑ j : Fin d, Lam n j * w.ofLp j) *
        squaredReluDeriv (∑ j : Fin d, X n j * w.ofLp j))

lemma dualConstraintTerm_def {d N : ℕ} (ψ'' : ℝ → ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    dualConstraintTerm ψ'' X Lam w =
      ∑ n : Fin N,
        (‖w‖ ^ 2 * ψ'' (∑ j : Fin d, X n j * w.ofLp j) -
          (∑ j : Fin d, Lam n j * w.ofLp j) *
            squaredReluDeriv (∑ j : Fin d, X n j * w.ofLp j)) :=
  by rfl

/-- Feasibility for the dual problem `(cvx_nn:d)` (`arxiv.tex:488`). -/
def IsDualFeasible {d N : ℕ} (ψ'' : ℝ → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Lam : Matrix (Fin N) (Fin d) ℝ) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 → |dualConstraintTerm ψ'' X Lam w| ≤ βTilde

lemma isDualFeasible_def {d N : ℕ} (ψ'' : ℝ → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Lam : Matrix (Fin N) (Fin d) ℝ) :
    IsDualFeasible ψ'' X βTilde Lam =
      ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 → |dualConstraintTerm ψ'' X Lam w| ≤ βTilde :=
  by rfl

@[simp, grind =]
lemma isDualFeasible_iff {d N : ℕ} {ψ'' : ℝ → ℝ}
    {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ} :
    IsDualFeasible ψ'' X βTilde Lam ↔
      ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 → |dualConstraintTerm ψ'' X Lam w| ≤ βTilde :=
  by rfl

end PrimalAndDual

/-! ### Hyperplane Arrangements and SDP Building Blocks -/

section ArrangementsAndSDP

/-- Diagonal arrangement matrix `diag(1(Xw ≥ 0))` for `w : Fin d → ℝ` (`arxiv.tex:509`). -/
noncomputable def signDiag {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun n ↦ if 0 ≤ (X *ᵥ w) n then 1 else 0

lemma signDiag_def {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) :
    signDiag X w = Matrix.diagonal fun n ↦ if 0 ≤ (X *ᵥ w) n then 1 else 0 :=
  by rfl

@[simp, grind =]
lemma signDiag_apply_eq {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) (n : Fin N) :
    signDiag X w n n = if 0 ≤ (X *ᵥ w) n then 1 else 0 := by
  simp [signDiag_def]

@[simp, grind =]
lemma signDiag_apply_ne {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) {n k : Fin N} (h : n ≠ k) :
    signDiag X w n k = 0 := by
  simp [signDiag_def, Matrix.diagonal_apply_ne _ h]

/-- Strict-sign diagonal arrangement matrix `diag(1(Xw > 0))` for `w : Fin d → ℝ`. -/
noncomputable def strictSignDiag {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun n ↦ if 0 < (X *ᵥ w) n then 1 else 0

lemma strictSignDiag_def {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) :
    strictSignDiag X w = Matrix.diagonal fun n ↦ if 0 < (X *ᵥ w) n then 1 else 0 :=
  by rfl

@[simp, grind =]
lemma strictSignDiag_apply_eq {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) (n : Fin N) :
    strictSignDiag X w n n = if 0 < (X *ᵥ w) n then 1 else 0 := by
  simp [strictSignDiag_def]

@[simp, grind =]
lemma strictSignDiag_apply_ne {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) {n k : Fin N} (h : n ≠ k) :
    strictSignDiag X w n k = 0 := by
  simp [strictSignDiag_def, Matrix.diagonal_apply_ne _ h]

/-- Predicate characterizing valid 0/1 diagonal arrangement matrices realized by `signDiag`. -/
def IsSignDiag {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ w : Fin d → ℝ, w ≠ 0 ∧ D = signDiag X w

lemma isSignDiag_def {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    IsSignDiag X D = ∃ w : Fin d → ℝ, w ≠ 0 ∧ D = signDiag X w :=
  by rfl

@[simp, grind =]
lemma isSignDiag_iff {d N : ℕ}
    {X : Matrix (Fin N) (Fin d) ℝ} {D : Matrix (Fin N) (Fin N) ℝ} :
    IsSignDiag X D ↔ ∃ w : Fin d → ℝ, w ≠ 0 ∧ D = signDiag X w :=
  by rfl

/-- Finite set of all hyperplane arrangement matrices `S = {diag(1(Xw ≥ 0)) | w ≠ 0}`
(`arxiv.tex:509`). -/
noncomputable def arrangementFinset {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) : Finset (Matrix (Fin N) (Fin N) ℝ) := by
  classical
  exact ((Finset.univ : Finset (Fin N → Bool)).image
    (fun s ↦ Matrix.diagonal fun n ↦ if s n then (1 : ℝ) else 0)).filter
    fun D ↦ IsSignDiag X D

lemma mem_arrangementFinset_iff {d N : ℕ}
    {X : Matrix (Fin N) (Fin d) ℝ} {D : Matrix (Fin N) (Fin N) ℝ} :
    D ∈ arrangementFinset X ↔ IsSignDiag X D := by
  classical
  rw [arrangementFinset, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨w, _, rfl⟩
  refine ⟨fun n ↦ decide (0 ≤ (X *ᵥ w) n), Finset.mem_univ _, ?_⟩
  ext n k
  by_cases hnk : n = k
  · subst hnk; simp
  · simp [signDiag_apply_ne _ _ hnk, Matrix.diagonal_apply_ne _ hnk]

/-- Predicate characterizing valid 0/1 diagonal matrices realized by `strictSignDiag`. -/
def IsStrictSignDiag {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ w : Fin d → ℝ, D = strictSignDiag X w

lemma isStrictSignDiag_def {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictSignDiag X D = ∃ w : Fin d → ℝ, D = strictSignDiag X w :=
  by rfl

@[simp, grind =]
lemma isStrictSignDiag_iff {d N : ℕ}
    {X : Matrix (Fin N) (Fin d) ℝ} {D : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictSignDiag X D ↔ ∃ w : Fin d → ℝ, D = strictSignDiag X w :=
  by rfl

/-- Finite set of all strict hyperplane arrangement matrices `S_> = {diag(1(Xw > 0)) | w ∈ ℝ^d}`. -/
noncomputable def strictArrangementFinset {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) : Finset (Matrix (Fin N) (Fin N) ℝ) := by
  classical
  exact ((Finset.univ : Finset (Fin N → Bool)).image
    (fun s ↦ Matrix.diagonal fun n ↦ if s n then (1 : ℝ) else 0)).filter
    fun D ↦ IsStrictSignDiag X D

lemma mem_strictArrangementFinset_iff {d N : ℕ}
    {X : Matrix (Fin N) (Fin d) ℝ} {D : Matrix (Fin N) (Fin N) ℝ} :
    D ∈ strictArrangementFinset X ↔ IsStrictSignDiag X D := by
  classical
  rw [strictArrangementFinset, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨w, rfl⟩
  refine ⟨fun n ↦ decide (0 < (X *ᵥ w) n), Finset.mem_univ _, ?_⟩
  ext n k
  by_cases hnk : n = k
  · subst hnk; simp
  · simp [strictSignDiag_apply_ne _ _ hnk, Matrix.diagonal_apply_ne _ hnk]

/-- Dual quadratic matrix `A_j(Λ) = -Λᵀ D X - Xᵀ D Λ` (`arxiv.tex:530`). -/
def dualQuadMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(Lamᵀ * D * X) - Xᵀ * D * Lam

lemma dualQuadMat_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) :
    dualQuadMat D X Lam = -(Lamᵀ * D * X) - Xᵀ * D * Lam :=
  by rfl

lemma isSymm_dualQuadMat {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.IsSymm) (X Lam : Matrix (Fin N) (Fin d) ℝ) :
    (dualQuadMat D X Lam).IsSymm := by
  rw [dualQuadMat_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, hD.eq]
  simp only [Matrix.mul_assoc]
  abel

/-- Bias quadratic matrix `B_j = (2 * tr(D)) • I_d` (`arxiv.tex:530`). -/
def biasQuadMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * D.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma biasQuadMat_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    biasQuadMat (d := d) D = (2 * D.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by rfl

lemma isSymm_biasQuadMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    (biasQuadMat (d := d) D).IsSymm := by
  rw [biasQuadMat_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- Homogenized `(d+1) × (d+1)` block matrix `[[A, 0], [0, 0]]`. -/
def liftBlock {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks M 0 0 0

lemma liftBlock_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    liftBlock M = Matrix.fromBlocks M 0 0 0 :=
  by rfl

@[simp, grind =]
lemma liftBlock_inl_inl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    liftBlock M (Sum.inl i) (Sum.inl j) = M i j :=
  by rfl

@[simp, grind =]
lemma liftBlock_inl_inr {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (u : Unit) :
    liftBlock M (Sum.inl i) (Sum.inr u) = 0 :=
  by rfl

@[simp, grind =]
lemma liftBlock_inr_inl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Unit) (j : Fin d) :
    liftBlock M (Sum.inr u) (Sum.inl j) = 0 :=
  by rfl

@[simp, grind =]
lemma liftBlock_inr_inr {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Unit) :
    liftBlock M (Sum.inr u) (Sum.inr v) = 0 :=
  by rfl

/-- Homogenized dual quadratic matrix `A_tilde(Λ)` (`arxiv.tex:530`). -/
def homogDualQuadMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  liftBlock (dualQuadMat D X Lam)

lemma homogDualQuadMat_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) :
    homogDualQuadMat D X Lam = liftBlock (dualQuadMat D X Lam) :=
  by rfl

/-- Homogenized bias quadratic matrix `B_tilde` (`arxiv.tex:530`). -/
def homogBiasQuadMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  liftBlock (biasQuadMat (d := d) D)

lemma homogBiasQuadMat_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    homogBiasQuadMat (d := d) D = liftBlock (biasQuadMat (d := d) D) :=
  by rfl

/-- Unit-ball constraint matrix `H_0 = [[I_d, 0], [0, -1]]` (`arxiv.tex:530`). -/
def normBoundBlock (d : ℕ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (-1)

lemma normBoundBlock_def (d : ℕ) :
    normBoundBlock d = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (-1) :=
  by rfl

lemma isSymm_normBoundBlock (d : ℕ) :
    (normBoundBlock d).IsSymm := by
  ext (i | i) (j | j) <;> simp [normBoundBlock_def, Matrix.one_apply, eq_comm]

/-- Cone constraint matrix `H_n^{(j)} = [[0, (1 - 2 D_{nn}) x_n], [(1 - 2 D_{nn}) x_n^T, 0]]`
(`arxiv.tex:530`). -/
def signBoundBlock {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (n : Fin N) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  let v : Fin d → ℝ := (1 - 2 * D n n) • (X n)
  Matrix.fromBlocks 0 (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v) 0

lemma signBoundBlock_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (n : Fin N) :
    signBoundBlock D X n =
      Matrix.fromBlocks 0 (Matrix.replicateCol Unit ((1 - 2 * D n n) • X n))
        (Matrix.replicateRow Unit ((1 - 2 * D n n) • X n)) 0 :=
  by rfl

lemma isSymm_signBoundBlock {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (n : Fin N) :
    (signBoundBlock D X n).IsSymm := by
  ext (i | i) (j | j) <;> simp [signBoundBlock_def]

/-- Indexed family `H_0, H_1, ..., H_N` on `Option (Fin N)` where `none ↦ H_0` and
`some n ↦ H_{n+1}`. -/
def trustRegionConstraintBlock {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ) :
    Option (Fin N) → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ
  | none => normBoundBlock d
  | some n => signBoundBlock D X n

lemma trustRegionConstraintBlock_none {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ) :
    trustRegionConstraintBlock D X none = normBoundBlock d :=
  by rfl

lemma trustRegionConstraintBlock_some {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (n : Fin N) :
    trustRegionConstraintBlock D X (some n) = signBoundBlock D X n :=
  by rfl

lemma isSymm_trustRegionConstraintBlock {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (k : Option (Fin N)) :
    (trustRegionConstraintBlock D X k).IsSymm := by
  cases k with
  | none => exact isSymm_normBoundBlock d
  | some n => exact isSymm_signBoundBlock D X n

/-- Bottom-right rank-1 corner matrix `e_{d+1} e_{d+1}^T` (`arxiv.tex:531`). -/
def cornerMat (d : ℕ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 0 0 1

lemma cornerMat_def (d : ℕ) :
    cornerMat d = Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 :=
  by rfl

@[simp, grind =]
lemma cornerMat_inl_inl (d : ℕ) (i j : Fin d) : cornerMat d (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
lemma cornerMat_inl_inr (d : ℕ) (i : Fin d) (u : Unit) :
    cornerMat d (Sum.inl i) (Sum.inr u) = 0 := by rfl

@[simp, grind =]
lemma cornerMat_inr_inl (d : ℕ) (u : Unit) (j : Fin d) :
    cornerMat d (Sum.inr u) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
lemma cornerMat_inr_inr (d : ℕ) (u v : Unit) : cornerMat d (Sum.inr u) (Sum.inr v) = 1 := by rfl

lemma posSemidef_cornerMat (d : ℕ) : (cornerMat d).PosSemidef := by
  have heq : cornerMat d =
      Matrix.vecMulVec (Sum.elim (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Unit ↦ (1 : ℝ)))
        (star (Sum.elim (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Unit ↦ (1 : ℝ)))) := by
    ext (i | i) (j | j) <;> simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Adjoint `A_j^*(S) = -2 D X S_{1:d,1:d}` of `Λ ↦ homogDualQuadMat D X Λ` (`arxiv.tex:1176`). -/
def adjointDualQuad {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (S : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    Matrix (Fin N) (Fin d) ℝ :=
  -(2 : ℝ) • (D * X * (S.toBlocks₁₁))

lemma adjointDualQuad_def {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (S : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    adjointDualQuad D X S = -(2 : ℝ) • (D * X * S.toBlocks₁₁) :=
  by rfl

end ArrangementsAndSDP

/-! ### Trust-Region SDP, Relaxed Dual, Relaxed Bidual, Thresholds, and Algorithm -/

section Programs

/-- Feasibility for trust-region SDP `(sdp:dual)` (`arxiv.tex:1050`). -/
def IsTrustRegionSDPFeasible {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : Prop :=
  Z.PosSemidef ∧ Z (Sum.inr ()) (Sum.inr ()) = 1 ∧
    ∀ k : Option (Fin N), Matrix.symmTraceInner (trustRegionConstraintBlock D X k) Z ≤ 0

lemma isTrustRegionSDPFeasible_def {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    IsTrustRegionSDPFeasible D X Z =
      (Z.PosSemidef ∧ Z (Sum.inr ()) (Sum.inr ()) = 1 ∧
        ∀ k : Option (Fin N),
          Matrix.symmTraceInner (trustRegionConstraintBlock D X k) Z ≤ 0) :=
  by rfl

@[simp, grind =]
lemma isTrustRegionSDPFeasible_iff {d N : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} {X : Matrix (Fin N) (Fin d) ℝ}
    {Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} :
    IsTrustRegionSDPFeasible D X Z ↔
      Z.PosSemidef ∧ Z (Sum.inr ()) (Sum.inr ()) = 1 ∧
        ∀ k : Option (Fin N),
          Matrix.symmTraceInner (trustRegionConstraintBlock D X k) Z ≤ 0 :=
  by rfl

/-- Objective `tr((A_tilde(Λ) + B_tilde) Z)` of `(sdp:dual)` (`arxiv.tex:1051`). -/
def trustRegionSDPObj {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : ℝ :=
  Matrix.symmTraceInner (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D) Z

lemma trustRegionSDPObj_def {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    trustRegionSDPObj D X Lam Z =
      Matrix.symmTraceInner (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D) Z :=
  by rfl

/-- Feasibility for trust-region SDP dual `(sdp:bidual)` (`arxiv.tex:1060`). -/
def IsTrustRegionDualFeasible {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (r : Option (Fin N) → ℝ) (γ : ℝ) : Prop :=
  (∀ k : Option (Fin N), 0 ≤ r k) ∧
    (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
      (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
      γ • cornerMat d).PosSemidef

lemma isTrustRegionDualFeasible_def {d N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℝ) (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (r : Option (Fin N) → ℝ) (γ : ℝ) :
    IsTrustRegionDualFeasible D X Lam r γ =
      ((∀ k : Option (Fin N), 0 ≤ r k) ∧
        (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
          γ • cornerMat d).PosSemidef) :=
  by rfl

@[simp, grind =]
lemma isTrustRegionDualFeasible_iff {d N : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} {X Lam : Matrix (Fin N) (Fin d) ℝ}
    {r : Option (Fin N) → ℝ} {γ : ℝ} :
    IsTrustRegionDualFeasible D X Lam r γ ↔
      (∀ k : Option (Fin N), 0 ≤ r k) ∧
        (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
          γ • cornerMat d).PosSemidef :=
  by rfl

/-- Dual objective `-γ` of `(sdp:bidual)` (`arxiv.tex:1060`). -/
def trustRegionDualObj (γ : ℝ) : ℝ := -γ

lemma trustRegionDualObj_def (γ : ℝ) : trustRegionDualObj γ = -γ :=
  by rfl

/-- Feasibility for the relaxed dual SDP `(cvx_nn:d_relax)` parameterized by an arrangement set
`S` (`arxiv.tex:524-527`). -/
def IsRelaxedDualFeasible {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Lam : Matrix (Fin N) (Fin d) ℝ)
    (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ) : Prop :=
  ∀ D ∈ S,
    (∀ k, 0 ≤ rNeg D k) ∧
    (∀ k, 0 ≤ rPos D k) ∧
    (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
      (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
      βTilde • cornerMat d).PosSemidef ∧
    (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
      (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
      βTilde • cornerMat d).PosSemidef

lemma isRelaxedDualFeasible_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (Lam : Matrix (Fin N) (Fin d) ℝ)
    (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ) :
    IsRelaxedDualFeasible S X βTilde Lam rNeg rPos =
      ∀ D ∈ S,
        (∀ k, 0 ≤ rNeg D k) ∧
        (∀ k, 0 ≤ rPos D k) ∧
        (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
          βTilde • cornerMat d).PosSemidef ∧
        (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
          βTilde • cornerMat d).PosSemidef :=
  by rfl

@[simp, grind =]
lemma isRelaxedDualFeasible_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {Lam : Matrix (Fin N) (Fin d) ℝ}
    {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ} :
    IsRelaxedDualFeasible S X βTilde Lam rNeg rPos ↔
      ∀ D ∈ S,
        (∀ k, 0 ≤ rNeg D k) ∧
        (∀ k, 0 ≤ rPos D k) ∧
        (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
          βTilde • cornerMat d).PosSemidef ∧
        (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
          (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
          βTilde • cornerMat d).PosSemidef :=
  by rfl

/-- Strict Slater feasibility for the relaxed dual SDP `(cvx_nn:d_relax)` (`arxiv.tex:549`). -/
def HasRelaxedDualSlater {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) : Prop :=
  ∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
    (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
    ∀ D ∈ S,
      (∀ k, 0 < rNeg D k) ∧
      (∀ k, 0 < rPos D k) ∧
      (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
        βTilde • cornerMat d).PosDef ∧
      (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
        (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
        βTilde • cornerMat d).PosDef

lemma hasRelaxedDualSlater_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) :
    HasRelaxedDualSlater S X βTilde =
      (∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
        (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        ∀ D ∈ S,
          (∀ k, 0 < rNeg D k) ∧
          (∀ k, 0 < rPos D k) ∧
          (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
            (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
            βTilde • cornerMat d).PosDef ∧
          (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
            (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
            βTilde • cornerMat d).PosDef) :=
  by rfl

@[simp, grind =]
lemma hasRelaxedDualSlater_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} :
    HasRelaxedDualSlater S X βTilde ↔
      ∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
        (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        ∀ D ∈ S,
          (∀ k, 0 < rNeg D k) ∧
          (∀ k, 0 < rPos D k) ∧
          (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
            (∑ k : Option (Fin N), rNeg D k • trustRegionConstraintBlock D X k) +
            βTilde • cornerMat d).PosDef ∧
          (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
            (∑ k : Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) +
            βTilde • cornerMat d).PosDef :=
  by rfl

/-- Feasibility for the relaxed bi-dual SDP `(cvx_nn:bidual)` (`arxiv.tex:544-547`). -/
def IsRelaxedBidualFeasible {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (Z : Matrix (Fin N) (Fin d) ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : Prop :=
  Z = (∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D)) ∧
    ∀ D ∈ S,
      (sPos D).PosSemidef ∧ (sNeg D).PosSemidef ∧
        (∀ k : Option (Fin N),
          Matrix.symmTraceInner (sNeg D) (trustRegionConstraintBlock D X k) ≤ 0) ∧
        (∀ k : Option (Fin N),
          Matrix.symmTraceInner (sPos D) (trustRegionConstraintBlock D X k) ≤ 0)

lemma isRelaxedBidualFeasible_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X Z : Matrix (Fin N) (Fin d) ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    IsRelaxedBidualFeasible S X Z sPos sNeg =
      (Z = (∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D)) ∧
        ∀ D ∈ S,
          (sPos D).PosSemidef ∧ (sNeg D).PosSemidef ∧
            (∀ k : Option (Fin N),
              Matrix.symmTraceInner (sNeg D) (trustRegionConstraintBlock D X k) ≤ 0) ∧
            (∀ k : Option (Fin N),
              Matrix.symmTraceInner (sPos D) (trustRegionConstraintBlock D X k) ≤ 0)) :=
  by rfl

@[simp, grind =]
lemma isRelaxedBidualFeasible_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X Z : Matrix (Fin N) (Fin d) ℝ}
    {sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} :
    IsRelaxedBidualFeasible S X Z sPos sNeg ↔
      Z = (∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D)) ∧
        ∀ D ∈ S,
          (sPos D).PosSemidef ∧ (sNeg D).PosSemidef ∧
            (∀ k : Option (Fin N),
              Matrix.symmTraceInner (sNeg D) (trustRegionConstraintBlock D X k) ≤ 0) ∧
            (∀ k : Option (Fin N),
              Matrix.symmTraceInner (sPos D) (trustRegionConstraintBlock D X k) ≤ 0) :=
  by rfl

/-- Objective of the relaxed bi-dual SDP `(cvx_nn:bidual)` (`arxiv.tex:543`). -/
noncomputable def relaxedBidualObj {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (Y Z : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z + Y‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2 +
    (∑ D ∈ S, Matrix.symmTraceInner (homogBiasQuadMat (d := d) D) (sPos D - sNeg D)) +
    βTilde * ∑ D ∈ S, Matrix.symmTraceInner (sPos D + sNeg D) (cornerMat d)

lemma relaxedBidualObj_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (Y Z : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :
    relaxedBidualObj S Y Z βTilde sPos sNeg =
      (1 / 2 : ℝ) * ‖Z + Y‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2 +
        (∑ D ∈ S, Matrix.symmTraceInner (homogBiasQuadMat (d := d) D) (sPos D - sNeg D)) +
        βTilde * ∑ D ∈ S, Matrix.symmTraceInner (sPos D + sNeg D) (cornerMat d) :=
  by rfl

/-- Feasibility of `βTilde` for the lower threshold SDP defining `β̃₁` (`arxiv.tex:901-908`). -/
def IsRegLowerFeasible {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) : Prop :=
  ∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
    (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
    IsRelaxedDualFeasible S X βTilde Lam rNeg rPos

lemma isRegLowerFeasible_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) :
    IsRegLowerFeasible S X βTilde =
      (∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
        (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        IsRelaxedDualFeasible S X βTilde Lam rNeg rPos) :=
  by rfl

@[simp, grind =]
lemma isRegLowerFeasible_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} :
    IsRegLowerFeasible S X βTilde ↔
      ∃ (Lam : Matrix (Fin N) (Fin d) ℝ)
        (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        IsRelaxedDualFeasible S X βTilde Lam rNeg rPos :=
  by rfl

/-- Lower regularization threshold `β̃₁ = sInf {β̃ | IsRegLowerFeasible S X β̃}`
(`arxiv.tex:910`). -/
noncomputable def regLowerThreshold {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X : Matrix (Fin N) (Fin d) ℝ) : ℝ :=
  sInf {βTilde : ℝ | IsRegLowerFeasible S X βTilde}

lemma regLowerThreshold_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X : Matrix (Fin N) (Fin d) ℝ) :
    regLowerThreshold S X = sInf {βTilde : ℝ | IsRegLowerFeasible S X βTilde} :=
  by rfl

/-- Feasibility of `βTilde` for a fixed matrix `M` in the upper threshold SDP (`arxiv.tex:920-928`:
paper uses `M = Y`, repaired threshold uses `M = -Y`). -/
def IsRegFixedFeasible {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X M : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) : Prop :=
  ∃ (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
    IsRelaxedDualFeasible S X βTilde M rNeg rPos

lemma isRegFixedFeasible_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ))
    (X M : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) :
    IsRegFixedFeasible S X M βTilde =
      (∃ (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        IsRelaxedDualFeasible S X βTilde M rNeg rPos) :=
  by rfl

@[simp, grind =]
lemma isRegFixedFeasible_iff {d N : ℕ}
    {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X M : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} :
    IsRegFixedFeasible S X M βTilde ↔
      ∃ (rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ),
        IsRelaxedDualFeasible S X βTilde M rNeg rPos :=
  by rfl

/-- Repaired upper threshold `β̃₂^* = sInf {β̃ | IsRegFixedFeasible S X (-Y) β̃}`
(`arxiv.tex:920-932`). -/
noncomputable def regUpperThreshold {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X Y : Matrix (Fin N) (Fin d) ℝ) : ℝ :=
  sInf {βTilde : ℝ | IsRegFixedFeasible S X (-Y) βTilde}

lemma regUpperThreshold_def {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X Y : Matrix (Fin N) (Fin d) ℝ) :
    regUpperThreshold S X Y = sInf {βTilde : ℝ | IsRegFixedFeasible S X (-Y) βTilde} :=
  by rfl

/-- One iteration step of Algorithm 1 (Convex neural Wasserstein descent, `alg:cnwd`,
`arxiv.tex:678-696`). When feasible (`some Lam`), moves particles by `X + α • (Lam + Y)` and
decays `βTilde` by `γ₁`; when infeasible (`none`), leaves particles fixed and inflates `βTilde` by
`γ₂⁻¹`. -/
noncomputable def cnwdStep {d N : ℕ} (X Y : Matrix (Fin N) (Fin d) ℝ)
    (βTilde α γ₁ γ₂ : ℝ) (sol : Option (Matrix (Fin N) (Fin d) ℝ)) :
    Matrix (Fin N) (Fin d) ℝ × ℝ :=
  match sol with
  | some Lam => (X + α • (Lam + Y), γ₁ * βTilde)
  | none => (X, γ₂⁻¹ * βTilde)

lemma cnwdStep_some {d N : ℕ} (X Y Lam : Matrix (Fin N) (Fin d) ℝ) (βTilde α γ₁ γ₂ : ℝ) :
    cnwdStep X Y βTilde α γ₁ γ₂ (some Lam) = (X + α • (Lam + Y), γ₁ * βTilde) :=
  by rfl

lemma cnwdStep_none {d N : ℕ} (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde α γ₁ γ₂ : ℝ) :
    cnwdStep X Y βTilde α γ₁ γ₂ none = (X, γ₂⁻¹ * βTilde) :=
  by rfl

end Programs

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-degenerate `2 × 2` witness confirming joint satisfiability of `twoLayerNet`,
`IsPrimalSlackFeasible`, `IsDualFeasible`, `IsRelaxedDualFeasible`, `HasRelaxedDualSlater`, and
`IsRelaxedBidualFeasible`. -/
theorem exists_nondegenerate_feasible_witness :
    ∃ (X Y Lam Z : Matrix (Fin 2) (Fin 2) ℝ)
      (W : Fin 1 → EuclideanSpace ℝ (Fin 2)) (α : Fin 1 → ℝ)
      (rNeg rPos : Matrix (Fin 2) (Fin 2) ℝ → Option (Fin 2) → ℝ)
      (sPos sNeg : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ),
      IsPrimalSlackFeasible X Z W α ∧
      IsDualFeasible squaredReluSecondDerivRight X 10 Lam ∧
      IsRelaxedDualFeasible (arrangementFinset X) X 10 Lam rNeg rPos ∧
      HasRelaxedDualSlater (arrangementFinset X) X 10 ∧
      IsRelaxedBidualFeasible (arrangementFinset X) X 0 sPos sNeg ∧
      0 < ‖Y‖ ^ 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Lam : Matrix (Fin 2) (Fin 2) ℝ := 0
  let rNeg : Matrix (Fin 2) (Fin 2) ℝ → Option (Fin 2) → ℝ :=
    fun _ k ↦ match k with | none => 5 | some _ => 0
  let rPos : Matrix (Fin 2) (Fin 2) ℝ → Option (Fin 2) → ℝ :=
    fun _ k ↦ match k with | none => 5 | some _ => 0
  let sPos : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := fun _ ↦ 0
  let sNeg : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := fun _ ↦ 0
  have hnorm : ‖W 0‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    norm_num [W]
  have hdual : IsDualFeasible squaredReluSecondDerivRight X 10 Lam := by
    intro w hw
    have hwsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    simp only [dualConstraintTerm_def, Lam, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero]
    have hsum : ∑ n : Fin 2, ‖w‖ ^ 2 *
        squaredReluSecondDerivRight (∑ j : Fin 2, X n j * w.ofLp j) ≤ 4 := by
      calc
        ∑ n : Fin 2, ‖w‖ ^ 2 *
            squaredReluSecondDerivRight (∑ j : Fin 2, X n j * w.ofLp j)
          ≤ ∑ _n : Fin 2, (1 : ℝ) * 2 := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul hwsq ?_ ?_ (by positivity)
            · simp only [squaredReluSecondDerivRight_def]; split_ifs <;> norm_num
            · simp only [squaredReluSecondDerivRight_def]; split_ifs <;> norm_num
        _ = 4 := by norm_num
    have hnonneg : 0 ≤ ∑ n : Fin 2, ‖w‖ ^ 2 *
        squaredReluSecondDerivRight (∑ j : Fin 2, X n j * w.ofLp j) := by
      refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) ?_
      simp only [squaredReluSecondDerivRight_def]; split_ifs <;> norm_num
    rw [abs_of_nonneg hnonneg]
    linarith
  have hdiag_le : ∀ D ∈ arrangementFinset X, D.trace ≤ 2 := by
    intro D hD
    rw [mem_arrangementFinset_iff] at hD
    rcases hD with ⟨w, _, rfl⟩
    rw [Matrix.trace]
    calc
      ∑ n : Fin 2, Matrix.diag (signDiag X w) n
        ≤ ∑ _n : Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          simp only [Matrix.diag_apply, signDiag_apply_eq]; split_ifs <;> norm_num
      _ = 2 := by norm_num
  have hdiag_nn : ∀ D ∈ arrangementFinset X, 0 ≤ D.trace := by
    intro D hD
    rw [mem_arrangementFinset_iff] at hD
    rcases hD with ⟨w, _, rfl⟩
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    simp only [Matrix.diag_apply, signDiag_apply_eq]; split_ifs <;> norm_num
  have hrel : IsRelaxedDualFeasible (arrangementFinset X) X 10 Lam rNeg rPos := by
    intro D hD
    have htr_le := hdiag_le D hD
    have htr_nn := hdiag_nn D hD
    have hzero : homogDualQuadMat D X Lam = 0 := by
      ext (i | i) (j | j) <;> simp [homogDualQuadMat_def, dualQuadMat_def, Lam]
    refine ⟨fun k ↦ by cases k <;> simp [rNeg], fun k ↦ by cases k <;> simp [rPos], ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext (i | i) (j | j) <;>
          simp [hzero, Fintype.sum_option, rNeg, homogBiasQuadMat_def,
            liftBlock_def, biasQuadMat_def, trustRegionConstraintBlock, normBoundBlock_def,
            signBoundBlock_def, cornerMat_def, Matrix.one_apply, eq_comm]
      · rw [hzero]
        have hsum :
            (∑ k : Option (Fin 2), rNeg D k • trustRegionConstraintBlock D X k) =
              (5 : ℝ) • normBoundBlock 2 := by
          simp [Fintype.sum_option, rNeg, trustRegionConstraintBlock_none]
        rw [zero_add, hsum]
        have hq : star v ⬝ᵥ ((homogBiasQuadMat (d := 2) D + (5 : ℝ) • normBoundBlock 2 +
            (10 : ℝ) • cornerMat 2) *ᵥ v) =
            (2 * D.trace + 5) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) +
              5 * v (Sum.inr ()) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, homogBiasQuadMat_def,
            liftBlock_inl_inl, liftBlock_inl_inr, liftBlock_inr_inl, liftBlock_inr_inr,
            biasQuadMat_def, Matrix.one_apply, normBoundBlock_def, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            cornerMat_inl_inl, cornerMat_inl_inr, cornerMat_inr_inl, cornerMat_inr_inr]
          norm_num; ring
        rw [hq]; positivity
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext (i | i) (j | j) <;>
          simp [hzero, Fintype.sum_option, rPos, homogBiasQuadMat_def,
            liftBlock_def, biasQuadMat_def, trustRegionConstraintBlock, normBoundBlock_def,
            signBoundBlock_def, cornerMat_def, Matrix.one_apply, eq_comm]
      · rw [hzero]
        have hsum :
            (∑ k : Option (Fin 2), rPos D k • trustRegionConstraintBlock D X k) =
              (5 : ℝ) • normBoundBlock 2 := by
          simp [Fintype.sum_option, rPos, trustRegionConstraintBlock_none]
        rw [neg_zero, zero_sub, hsum]
        have hq : star v ⬝ᵥ ((-homogBiasQuadMat (d := 2) D + (5 : ℝ) • normBoundBlock 2 +
            (10 : ℝ) • cornerMat 2) *ᵥ v) =
            (5 - 2 * D.trace) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) +
              5 * v (Sum.inr ()) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
            Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
            homogBiasQuadMat_def, liftBlock_inl_inl, liftBlock_inl_inr, liftBlock_inr_inl,
            liftBlock_inr_inr, biasQuadMat_def, Matrix.one_apply, normBoundBlock_def,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, cornerMat_inl_inl, cornerMat_inl_inr, cornerMat_inr_inl,
            cornerMat_inr_inr]
          norm_num
          ring
        rw [hq]; have h5 : 0 ≤ 5 - 2 * D.trace := by linarith
        positivity
  have hsl : HasRelaxedDualSlater (arrangementFinset X) X 10 := by
    let rStrict : Matrix (Fin 2) (Fin 2) ℝ → Option (Fin 2) → ℝ :=
      fun _ k ↦ match k with | none => 5 | some _ => 1 / 100
    refine ⟨Lam, rStrict, rStrict, fun D hD ↦ ?_⟩
    have htr_le := hdiag_le D hD; have htr_nn := hdiag_nn D hD
    have hzero : homogDualQuadMat D X Lam = 0 := by
      ext (i | i) (j | j) <;> simp [homogDualQuadMat_def, dualQuadMat_def, Lam]
    have hbd : ∀ n : Fin 2, |1 - 2 * D n n| ≤ 1 := by
      intro n; rw [mem_arrangementFinset_iff] at hD; rcases hD with ⟨w, _, rfl⟩
      simp only [signDiag_apply_eq]; split_ifs <;> norm_num
    have hpd_helper : ∀ (a : ℝ), 1 ≤ a → ∀ (c₀ c₁ : ℝ), |c₀| ≤ 1 → |c₁| ≤ 1 →
        (Matrix.of fun i j : Fin 2 ⊕ Unit ↦
          match i, j with
          | Sum.inl 0, Sum.inl 0 => a
          | Sum.inl 1, Sum.inl 1 => a
          | Sum.inr (), Sum.inr () => 5
          | Sum.inl 0, Sum.inr () => c₀ / 100
          | Sum.inr (), Sum.inl 0 => c₀ / 100
          | Sum.inl 1, Sum.inr () => c₁ / 100
          | Sum.inr (), Sum.inl 1 => c₁ / 100
          | _, _ => 0).PosDef := by
      intro a ha c₀ c₁ hc₀ hc₁
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
      · ext (i | i) (j | j)
        · fin_cases i <;> fin_cases j <;> simp
        · fin_cases i <;> simp
        · fin_cases j <;> simp
        · simp
      · have hq : star v ⬝ᵥ ((Matrix.of fun i j : Fin 2 ⊕ Unit ↦
            match i, j with
            | Sum.inl 0, Sum.inl 0 => a
            | Sum.inl 1, Sum.inl 1 => a
            | Sum.inr (), Sum.inr () => 5
            | Sum.inl 0, Sum.inr () => c₀ / 100
            | Sum.inr (), Sum.inl 0 => c₀ / 100
            | Sum.inl 1, Sum.inr () => c₁ / 100
            | Sum.inr (), Sum.inl 1 => c₁ / 100
            | _, _ => 0) *ᵥ v) =
            (a - 1 / 100) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) +
              (v (Sum.inl 0) / 10 + c₀ / 10 * v (Sum.inr ())) ^ 2 +
              (v (Sum.inl 1) / 10 + c₁ / 10 * v (Sum.inr ())) ^ 2 +
              (5 - (c₀ ^ 2 + c₁ ^ 2) / 100) * v (Sum.inr ()) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
            Matrix.of_apply]
          ring
        rw [hq]
        have ha' : 0 < a - 1 / 100 := by linarith
        have h5' : 0 < 5 - (c₀ ^ 2 + c₁ ^ 2) / 100 := by
          have hc₀sq : c₀ ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hc₀).1, (abs_le.mp hc₀).2]
          have hc₁sq : c₁ ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hc₁).1, (abs_le.mp hc₁).2]
          linarith
        have hnz : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr ()) ≠ 0 := by
          by_contra! h0; apply hv; ext (i | i)
          · fin_cases i <;> simp [h0]
          · simp [h0]
        rcases hnz with h0 | h1 | h2
        · have hpos0 : 0 < (a - 1 / 100) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) :=
            mul_pos ha' (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
          linarith [sq_nonneg (v (Sum.inl 0) / 10 + c₀ / 10 * v (Sum.inr ())),
            sq_nonneg (v (Sum.inl 1) / 10 + c₁ / 10 * v (Sum.inr ())),
            mul_nonneg h5'.le (sq_nonneg (v (Sum.inr ())))]
        · have hpos1 : 0 < (a - 1 / 100) * (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2) :=
            mul_pos ha' (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
          linarith [sq_nonneg (v (Sum.inl 0) / 10 + c₀ / 10 * v (Sum.inr ())),
            sq_nonneg (v (Sum.inl 1) / 10 + c₁ / 10 * v (Sum.inr ())),
            mul_nonneg h5'.le (sq_nonneg (v (Sum.inr ())))]
        · have hpos2 : 0 < (5 - (c₀ ^ 2 + c₁ ^ 2) / 100) * v (Sum.inr ()) ^ 2 :=
            mul_pos h5' (sq_pos_of_ne_zero h2)
          linarith [mul_nonneg ha'.le (add_nonneg (sq_nonneg (v (Sum.inl 0)))
            (sq_nonneg (v (Sum.inl 1)))),
            sq_nonneg (v (Sum.inl 0) / 10 + c₀ / 10 * v (Sum.inr ())),
            sq_nonneg (v (Sum.inl 1) / 10 + c₁ / 10 * v (Sum.inr ()))]
    have hrk : ∀ k : Option (Fin 2), 0 < rStrict D k := fun k ↦ by cases k <;> norm_num [rStrict]
    refine ⟨hrk, hrk, ?_, ?_⟩
    · have hmat :
          homogDualQuadMat D X Lam + homogBiasQuadMat (d := 2) D +
            (∑ k : Option (Fin 2), rStrict D k • trustRegionConstraintBlock D X k) +
            (10 : ℝ) • cornerMat 2 =
            Matrix.of fun i j : Fin 2 ⊕ Unit ↦
              match i, j with
              | Sum.inl 0, Sum.inl 0 => 2 * D.trace + 5
              | Sum.inl 1, Sum.inl 1 => 2 * D.trace + 5
              | Sum.inr (), Sum.inr () => 5
              | Sum.inl 0, Sum.inr () => (1 - 2 * D 0 0) / 100
              | Sum.inr (), Sum.inl 0 => (1 - 2 * D 0 0) / 100
              | Sum.inl 1, Sum.inr () => (1 - 2 * D 1 1) / 100
              | Sum.inr (), Sum.inl 1 => (1 - 2 * D 1 1) / 100
              | _, _ => 0 := by
        rw [hzero, Fintype.sum_option, Fin.sum_univ_two]
        ext (i | i) (j | j)
        · fin_cases i <;> fin_cases j <;>
            simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
              trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
        · fin_cases i <;> simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def,
            cornerMat_def, X] <;> ring
        · fin_cases j <;> simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def,
            cornerMat_def, X] <;> ring
        · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
          ring
      rw [hmat]
      exact hpd_helper (2 * D.trace + 5) (by linarith) (1 - 2 * D 0 0) (1 - 2 * D 1 1)
        (hbd 0) (hbd 1)
    · have hmat :
          -(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := 2) D +
            (∑ k : Option (Fin 2), rStrict D k • trustRegionConstraintBlock D X k) +
            (10 : ℝ) • cornerMat 2 =
            Matrix.of fun i j : Fin 2 ⊕ Unit ↦
              match i, j with
              | Sum.inl 0, Sum.inl 0 => 5 - 2 * D.trace
              | Sum.inl 1, Sum.inl 1 => 5 - 2 * D.trace
              | Sum.inr (), Sum.inr () => 5
              | Sum.inl 0, Sum.inr () => (1 - 2 * D 0 0) / 100
              | Sum.inr (), Sum.inl 0 => (1 - 2 * D 0 0) / 100
              | Sum.inl 1, Sum.inr () => (1 - 2 * D 1 1) / 100
              | Sum.inr (), Sum.inl 1 => (1 - 2 * D 1 1) / 100
              | _, _ => 0 := by
        rw [hzero, Fintype.sum_option, Fin.sum_univ_two]
        ext (i | i) (j | j)
        · fin_cases i
          · fin_cases j
            · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
                trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
              ring
            · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
                trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
          · fin_cases j
            · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
                trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
            · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
                trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
              ring
        · fin_cases i <;> simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def,
            cornerMat_def, X] <;> ring
        · fin_cases j <;> simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def,
            cornerMat_def, X] <;> ring
        · simp [rStrict, homogBiasQuadMat_def, liftBlock_def, biasQuadMat_def,
            trustRegionConstraintBlock, normBoundBlock_def, signBoundBlock_def, cornerMat_def]
          ring
      rw [hmat]
      exact hpd_helper (5 - 2 * D.trace) (by linarith) (1 - 2 * D 0 0) (1 - 2 * D 1 1)
        (hbd 0) (hbd 1)
  have hadj : (∑ D ∈ arrangementFinset X, adjointDualQuad D X (sNeg D - sPos D)) = 0 := by
    refine Finset.sum_eq_zero fun D _ ↦ ?_; ext n j
    simp [sPos, sNeg, adjointDualQuad_def, Matrix.toBlocks₁₁, Matrix.mul_apply]
  refine ⟨X, Y, Lam, Z, W, α, rNeg, rPos, sPos, sNeg, ⟨fun n j ↦ by simp [Z, α], fun _ ↦ hnorm⟩,
    hdual, hrel, hsl, ⟨hadj.symm, fun D _ ↦ ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
      fun _ ↦ by simp [sNeg], fun _ ↦ by simp [sPos]⟩⟩, ?_⟩
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Y, Matrix.one_apply]

end NonVacuity

end Papers.arxiv_2205_13098

