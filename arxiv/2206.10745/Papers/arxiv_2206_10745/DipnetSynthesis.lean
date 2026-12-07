module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, "Derivative-Informed Neural Operator: An Efficient Framework
for High-Dimensional Parametric Derivative Learning", arXiv:2206.10745 (v4),
https://arxiv.org/abs/2206.10745. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2206_10745.PdeModel
public import Papers.arxiv_2206_10745.ReducedBasis

/-!
# Softplus DIPNet Synthesis and Joint Reaction-Diffusion Non-Vacuity

This module connects the reduced-basis derivative-informed neural operator (DINO) theory of
`ReducedBasis.lean` with the smooth multi-layer `Real.softplus` `NeuralNetwork.ANNChain`
realizations and coupled three-parameter lognormal cubic reaction-diffusion PDE of `PdeModel.lean`
for Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, and Omar Ghattas, *Derivative-Informed
Neural Operator: An Efficient Framework for High-Dimensional Parametric Derivative Learning*
(`arXiv:2206.10745v4`).

## Main declarations

* **Smooth softplus DIPNet operators**: `dipnetEval`, `dipnetEval_def`, `dipnetEval_apply`,
  `contDiff_dipnetEval`, `memBochnerH1_dipnetEval_of_isGaussian`,
  `dipnetEval_jacobian_orthogonality`, `isMinOn_dipnetEval_jacobian_iff`,
  `fderiv_dipnetEval_jacobian_eq`, `gradient_dipnetEval_jacobian_eq`,
  `isMinOn_dipnetEval_dipnetFullH1TrainingLoss_iff`,
  `isMinOn_dipnetEval_reducedSpaceTrainingLoss_iff`.
* **Concrete non-degenerate reaction-diffusion + softplus DIPNet benchmark**:
  `rdiffInputBasis`, `rdiffOutputBasis`, `rdiffInputBasis_orth`, `rdiffOutputBasis_orth`,
  `rdiffDipnetArch`, `rdiffPrior`, `rdiffNoisePrecision`, `posDef_rdiffNoisePrecision`,
  `bochnerH1Seminorm_rdiffState_pos`, `rdiff_dipnet_joint_synthesis`.

## Source correspondence

Source: `jcp_dino_rev2.tex` (`arXiv:2206.10745v4`).

* Section 2.3 (`\label{ridge_function}`, `\label{prop:jacobian_ridge_orthogonality}`,
  `\label{theorem:dim_independent_dino}`), Section 3.1.1 (Reaction-Diffusion Problem), Section 3.2
  (`\label{eq:opt_formulations}`), Section 3.4.1 (`\label{gn_accuracy}`, `\label{rgn_accuracy}`),
  and Appendix B (`\label{derivative_schematic}`, `\label{rb_dino_schematic}`):
  `dipnetEval`, `memBochnerH1_dipnetEval_of_isGaussian`,
  `isMinOn_dipnetEval_dipnetFullH1TrainingLoss_iff`,
  `isMinOn_dipnetEval_reducedSpaceTrainingLoss_iff`, `rdiff_dipnet_joint_synthesis`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10745

open Matrix MeasureTheory ProbabilityTheory
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Smooth Multi-Layer `Real.softplus` DIPNet Realizations -/

section DipnetOperators

variable {d_M d_Q r_M r_Q : ℕ}

/-- Evaluation of a derivative-informed projected neural network (DIPNet)
$f_w^{\bar{r}}(m) = \Phi \phi_{\bar{r}}(\Psi^T m, w) + b$ whose reduced-space core is realized by a
multi-layer `Real.softplus` neural network `c₀ : NeuralNetwork.ANNChain r_M r_Q` with trainable
weights `w : EuclideanSpace ℝ (Fin c₀.paramCount)`. -/
def dipnetEval (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
  reducedBasisOp Φ Ψ (softplusChainEval c₀ w) b

/-- Definitional unfolding of `dipnetEval`. -/
theorem dipnetEval_def (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    dipnetEval Φ Ψ b c₀ w = reducedBasisOp Φ Ψ (softplusChainEval c₀ w) b := by rfl

/-- Pointwise evaluation of `dipnetEval`. -/
@[simp, grind =]
theorem dipnetEval_apply (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) (m : EuclideanSpace ℝ (Fin d_M)) :
    dipnetEval Φ Ψ b c₀ w m =
      WithLp.toLp 2 (Φ.mulVec (softplusChainEval c₀ w (reducedInput Ψ m)).ofLp) + b := by
  rw [dipnetEval_def, reducedBasisOp_def]

/-- Every softplus DIPNet `dipnetEval Φ Ψ b c₀ w` is $C^\infty$ on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem contDiff_dipnetEval (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    ContDiff ℝ ⊤ (dipnetEval Φ Ψ b c₀ w) :=
  contDiff_reducedBasisOp Φ Ψ b (contDiff_softplusChainEval c₀ w)

/-- Every softplus DIPNet `dipnetEval Φ Ψ b c₀ w` belongs to `MemBochnerH1 ν` for any Gaussian
measure `ν` on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem memBochnerH1_dipnetEval_of_isGaussian (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    [IsGaussian ν] (Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ) (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    MemBochnerH1 ν (dipnetEval Φ Ψ b c₀ w) :=
  MemBochnerH1.reducedBasisOp_of_isGaussian_contDiff_bounded_jacobian ν Φ Ψ b
    ((contDiff_softplusChainEval c₀ w).of_le le_top)
    (exists_frobenius_paramJacobian_softplusChainEval_le c₀ w)

/-- Right and left Jacobian orthogonality for an equal-rank (`r_Q = r_M = r`) softplus DIPNet
under `Φᵀ * Φ = 1` and `Ψᵀ * Ψ = 1`. -/
theorem dipnetEval_jacobian_orthogonality {r : ℕ} {ι₁ ι₂ : Type*}
    {Φ : Matrix (Fin d_Q) (Fin r) ℝ} {Ψ : Matrix (Fin d_M) (Fin r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (b : EuclideanSpace ℝ (Fin d_Q))
    (c₀ : NeuralNetwork.ANNChain r r) (w : EuclideanSpace ℝ (Fin c₀.paramCount))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    (∀ X : Matrix (Fin d_M) ι₁ ℝ,
        Ψᵀ * X = 0 → paramJacobian (dipnetEval Φ Ψ b c₀ w) m * X = 0) ∧
      (∀ Y : Matrix (Fin d_Q) ι₂ ℝ,
        Yᵀ * Φ = 0 → Yᵀ * paramJacobian (dipnetEval Φ Ψ b c₀ w) m = 0) :=
  reducedBasisOp_jacobian_orthogonality hΦ hΨ (softplusChainEval c₀ w) b m

/-- Pointwise Jacobian training equivalence (`IsMinOn`) for softplus DIPNets under `Φᵀ * Φ = 1` and
`Ψᵀ * Ψ = 1`. -/
theorem isMinOn_dipnetEval_jacobian_iff {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (m : EuclideanSpace ℝ (Fin d_M)) (S : Set (EuclideanSpace ℝ (Fin c₀.paramCount)))
    (w₀ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    IsMinOn (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (softplusChainEval c₀ w) (reducedInput Ψ m)‖ ^ 2) S w₀ ↔
      IsMinOn (fun w ↦ ‖paramJacobian q m -
        paramJacobian (dipnetEval Φ Ψ b c₀ w) m‖ ^ 2) S w₀ :=
  isMinOn_reducedBasis_jacobian_iff hΦ hΨ q (softplusChainEval c₀) (fun _ ↦ b) m S w₀

/-- Weight-space Fréchet derivative equality between full and reduced Jacobian training objectives
for softplus DIPNets. -/
theorem fderiv_dipnetEval_jacobian_eq {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    fderiv ℝ (fun w ↦ ‖paramJacobian q m - paramJacobian (dipnetEval Φ Ψ b c₀ w) m‖ ^ 2) w₀ =
      fderiv ℝ (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (softplusChainEval c₀ w) (reducedInput Ψ m)‖ ^ 2) w₀ :=
  fderiv_reducedBasis_jacobian_eq hΦ hΨ q (softplusChainEval c₀) (fun _ ↦ b) m w₀

/-- Weight-space Euclidean gradient equality between full and reduced Jacobian training objectives
for softplus DIPNets. -/
theorem gradient_dipnetEval_jacobian_eq {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (b : EuclideanSpace ℝ (Fin d_Q)) (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (m : EuclideanSpace ℝ (Fin d_M)) (w₀ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    gradient (fun w ↦ ‖paramJacobian q m - paramJacobian (dipnetEval Φ Ψ b c₀ w) m‖ ^ 2) w₀ =
      gradient (fun w ↦ ‖Φᵀ * paramJacobian q m * Ψ -
        paramJacobian (softplusChainEval c₀ w) (reducedInput Ψ m)‖ ^ 2) w₀ :=
  gradient_reducedBasis_jacobian_eq hΦ hΨ q (softplusChainEval c₀) (fun _ ↦ b) m w₀

/-- Expected DIPNet full-$H^1_\nu$ training loss equivalence over any Gaussian parameter measure
`ν`, discharging surrogate `MemBochnerH1` membership automatically for all weights `w`. -/
theorem isMinOn_dipnetEval_dipnetFullH1TrainingLoss_iff
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (b : EuclideanSpace ℝ (Fin d_Q))
    (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q)
    {S : Set (EuclideanSpace ℝ (Fin c₀.paramCount))}
    {w₀ : EuclideanSpace ℝ (Fin c₀.paramCount)} (hw₀ : w₀ ∈ S) :
    IsMinOn (fun w ↦ dipnetFullH1TrainingLoss ν Φ Ψ q (dipnetEval Φ Ψ b c₀ w)) S w₀ ↔
      IsMinOn (fun w ↦ fullH1TrainingLoss ν q (dipnetEval Φ Ψ b c₀ w)) S w₀ :=
  isMinOn_dipnetFullH1TrainingLoss_iff hΦ hΨ (softplusChainEval c₀) (fun _ ↦ b) hq hw₀
    (fun w _ ↦ memBochnerH1_dipnetEval_of_isGaussian ν Φ Ψ b c₀ w)

/-- Expected reduced-space $H^1_\nu$ training loss equivalence over any Gaussian parameter measure
`ν`, discharging surrogate `MemBochnerH1` membership automatically for all weights `w`. -/
theorem isMinOn_dipnetEval_reducedSpaceTrainingLoss_iff
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν]
    {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ} {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hΨ : Ψᵀ * Ψ = 1) (b : EuclideanSpace ℝ (Fin d_Q))
    (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} (hq : MemBochnerH1 ν q)
    {S : Set (EuclideanSpace ℝ (Fin c₀.paramCount))}
    {w₀ : EuclideanSpace ℝ (Fin c₀.paramCount)} (hw₀ : w₀ ∈ S) :
    IsMinOn (fun w ↦ reducedSpaceTrainingLoss ν Φ Ψ b q (softplusChainEval c₀ w)) S w₀ ↔
      IsMinOn (fun w ↦ fullH1TrainingLoss ν q (dipnetEval Φ Ψ b c₀ w)) S w₀ :=
  isMinOn_reducedSpaceTrainingLoss_iff hΦ hΨ b (softplusChainEval c₀) hq hw₀
    (fun w _ ↦ memBochnerH1_dipnetEval_of_isGaussian ν Φ Ψ b c₀ w)

end DipnetOperators

/-! ### 2. Concrete Reaction-Diffusion + Multi-Layer Softplus DIPNet Synthesis -/

section ConcreteSynthesis

/-- Non-axis-aligned orthonormal reduced input basis $\Psi \in \mathbb{R}^{3 \times 2}$ with columns
$(3/5, 4/5, 0)^T$ and $(0, 0, 1)^T$. -/
def rdiffInputBasis : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 1, 0 => 4 / 5
    | 2, 0 => 0
    | 0, 1 => 0
    | 1, 1 => 0
    | 2, 1 => 1

/-- Non-axis-aligned orthonormal reduced output basis $\Phi \in \mathbb{R}^{2 \times 2}$ with
columns $(3/5, 4/5)^T$ and $(-4/5, 3/5)^T$. -/
def rdiffOutputBasis : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 1, 0 => 4 / 5
    | 0, 1 => -4 / 5
    | 1, 1 => 3 / 5

/-- Column orthonormality `rdiffInputBasisᵀ * rdiffInputBasis = 1`. -/
theorem rdiffInputBasis_orth : rdiffInputBasisᵀ * rdiffInputBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rdiffInputBasis, Matrix.mul_apply, Function.swap, Fin.sum_univ_three]; norm_num

/-- Column orthonormality `rdiffOutputBasisᵀ * rdiffOutputBasis = 1`. -/
theorem rdiffOutputBasis_orth : rdiffOutputBasisᵀ * rdiffOutputBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rdiffOutputBasis, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;> norm_num

/-- Two-layer (`hiddenLength = 1`, width `4`) reduced-space architecture template
`NeuralNetwork.ANNChain 2 2` with `22` trainable parameters. -/
def rdiffDipnetArch : NeuralNetwork.ANNChain 2 2 :=
  NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 4)
    (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 4 2))

/-- Centered standard Gaussian parameter prior `stdGaussian (EuclideanSpace ℝ (Fin 3))` for the
three-parameter lognormal reaction-diffusion system. -/
def rdiffPrior : Measure (EuclideanSpace ℝ (Fin 3)) :=
  stdGaussian (EuclideanSpace ℝ (Fin 3))

theorem rdiffPrior_def : rdiffPrior = stdGaussian (EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Positive definite observation-noise precision matrix `diag(2, 3)` on `Fin 2`. -/
def rdiffNoisePrecision : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 3]

/-- Positive definiteness of `rdiffNoisePrecision`. -/
theorem posDef_rdiffNoisePrecision : rdiffNoisePrecision.PosDef := by
  rw [rdiffNoisePrecision, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Strict positivity of the Bochner $H^1_\nu$ seminorm of `rdiffState` under `rdiffPrior`. -/
theorem bochnerH1Seminorm_rdiffState_pos : 0 < bochnerH1Seminorm rdiffPrior rdiffState := by
  rw [rdiffPrior_def]
  set ν := stdGaussian (EuclideanSpace ℝ (Fin 3))
  have hq : MemBochnerH1 ν rdiffState := memBochnerH1_rdiffState_of_isGaussian ν
  have hpos_pt : ∀ m : EuclideanSpace ℝ (Fin 3), 0 < ‖paramJacobian rdiffState m‖ ^ 2 := fun m ↦
    sq_pos_of_pos (norm_pos_iff.mpr (paramJacobian_rdiffState_ne_zero m))
  have hint_pos : 0 < ∫ m, ‖paramJacobian rdiffState m‖ ^ 2 ∂ν := by
    by_contra hle
    push Not at hle
    have heq0 : ∫ m, ‖paramJacobian rdiffState m‖ ^ 2 ∂ν = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hq.integrable_paramJacobian_norm_sq).mp heq0
    have hprob : IsProbabilityMeasure ν := inferInstance
    have hne : ∀ᵐ m ∂ν, ‖paramJacobian rdiffState m‖ ^ 2 ≠ 0 :=
      Filter.Eventually.of_forall fun m ↦ (hpos_pt m).ne'
    have hfalse : ∀ᵐ _ : EuclideanSpace ℝ (Fin 3) ∂ν, False := by
      filter_upwards [hae, hne] with m h1 h2; exact h2 h1
    exact absurd (ae_iff.mp hfalse) (by simp [measure_univ])
  rw [bochnerH1Seminorm_def]
  exact Real.sqrt_pos.mpr hint_pos

/-- Joint intended-domain synthesis theorem on the coupled three-parameter lognormal cubic
reaction-diffusion PDE (`d_M = 3, d_U = 2, d_Q = 2`) under `rdiffPrior = stdGaussian
(EuclideanSpace ℝ (Fin 3))` and the multi-layer `Real.softplus` DIPNet (`r_M = 2, r_Q = 2`),
witnessing simultaneous non-vacuity of the implicit PDE Jacobian formula, Bochner $H^1_\nu$
regularity, rank-`1` (positive-tail) and rank-`2` (exact reduced-SVD) truncated SVD decompositions,
independent and shared submatrix SVD expectations, reduced-basis Jacobian orthogonality,
dimension-independent expected and pointwise training equivalences, positive-trace active/output
subspace matrices, and inverse-problem data-misfit gradients. -/
theorem rdiff_dipnet_joint_synthesis (b : EuclideanSpace ℝ (Fin 2))
    (d : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure rdiffPrior ∧
    MemBochnerH1 rdiffPrior rdiffState ∧
    (∀ w : EuclideanSpace ℝ (Fin rdiffDipnetArch.paramCount),
      MemBochnerH1 rdiffPrior
        (dipnetEval rdiffOutputBasis rdiffInputBasis b rdiffDipnetArch w)) ∧
    (∀ m : EuclideanSpace ℝ (Fin 3),
      (∀ u, rdiffResidual (u, m) = 0 ↔ u = rdiffState m) ∧
      IsUnit (paramJacobian (fun u ↦ rdiffResidual (u, m)) (rdiffState m)) ∧
      paramJacobian rdiffState m =
        -((paramJacobian (fun u ↦ rdiffResidual (u, m)) (rdiffState m))⁻¹ *
          paramJacobian (fun m' ↦ rdiffResidual (rdiffState m, m')) m) ∧
      0 < (paramJacobian rdiffState m).singularValue 1 ∧
      (∃ (U_1 : Matrix (Fin 2) (Fin 1) ℝ) (S_1 : Matrix (Fin 1) (Fin 1) ℝ)
          (V_1 : Matrix (Fin 3) (Fin 1) ℝ),
        IsTruncatedSVD (paramJacobian rdiffState m) U_1 S_1 V_1 ∧
        0 < (∑ i ∈ Finset.Ico 1 (min 2 3), (paramJacobian rdiffState m).singularValue i ^ 2)) ∧
      (∃ (U_2 : Matrix (Fin 2) (Fin 2) ℝ) (S_2 : Matrix (Fin 2) (Fin 2) ℝ)
          (V_2 : Matrix (Fin 3) (Fin 2) ℝ),
        IsTruncatedSVD (paramJacobian rdiffState m) U_2 S_2 V_2 ∧
        LinearMap.ker (Matrix.mulVecLin (paramJacobian rdiffState m)) =
          LinearMap.range (Matrix.mulVecLin (1 - V_2 * V_2ᵀ)) ∧
        ∀ w, ∫ S, ‖subsampledSigma U_2 S_2 V_2 S S -
              (subsampleCols U_2 S)ᵀ *
                paramJacobian (dipnetEval rdiffOutputBasis rdiffInputBasis b rdiffDipnetArch w) m *
                (subsampleCols V_2 S)‖ ^ 2 ∂(uniformSubsetMeasure 2 1) =
          ((1 : ℝ) / (2 : ℝ)) *
            ‖(S_2 - U_2ᵀ *
              paramJacobian (dipnetEval rdiffOutputBasis rdiffInputBasis b rdiffDipnetArch w) m *
              V_2).diagPart‖ ^ 2) ∧
      gradient (dataMisfit rdiffNoisePrecision rdiffState d) m =
        misfitGradient rdiffNoisePrecision rdiffState d m) ∧
    (∀ w₀ : EuclideanSpace ℝ (Fin rdiffDipnetArch.paramCount),
      (IsMinOn (fun w ↦ reducedSpaceTrainingLoss rdiffPrior rdiffOutputBasis rdiffInputBasis b
          rdiffState (softplusChainEval rdiffDipnetArch w)) Set.univ w₀ ↔
        IsMinOn (fun w ↦ fullH1TrainingLoss rdiffPrior rdiffState
          (dipnetEval rdiffOutputBasis rdiffInputBasis b rdiffDipnetArch w)) Set.univ w₀)) ∧
    0 < (activeSubspaceMatrix rdiffPrior rdiffState).trace ∧
    (activeSubspaceMatrix rdiffPrior rdiffState).trace =
      (outputSubspaceMatrix rdiffPrior rdiffState).trace := by
  rw [rdiffPrior_def]
  set ν := stdGaussian (EuclideanSpace ℝ (Fin 3))
  have hq : MemBochnerH1 ν rdiffState := memBochnerH1_rdiffState_of_isGaussian ν
  have htr_in := trace_activeSubspaceMatrix_eq_bochnerH1Seminorm_sq hq
  have htr_out := trace_outputSubspaceMatrix_eq_bochnerH1Seminorm_sq hq
  have hpos_semi : 0 < bochnerH1Seminorm ν rdiffState := by
    simpa only [rdiffPrior_def] using bochnerH1Seminorm_rdiffState_pos
  refine ⟨inferInstance, hq,
    fun w ↦ memBochnerH1_dipnetEval_of_isGaussian ν rdiffOutputBasis rdiffInputBasis b
      rdiffDipnetArch w,
    fun m ↦ ?_,
    fun w₀ ↦ isMinOn_dipnetEval_reducedSpaceTrainingLoss_iff ν rdiffOutputBasis_orth
      rdiffInputBasis_orth b rdiffDipnetArch hq (Set.mem_univ w₀),
    htr_in ▸ sq_pos_of_pos hpos_semi, htr_in.trans htr_out.symm⟩
  obtain ⟨U_1, S_1, V_1, hSVD1⟩ :=
    exists_isTruncatedSVD (paramJacobian rdiffState m) (by decide : 1 ≤ min 2 3)
  have htail1 : 0 < ∑ i ∈ Finset.Ico 1 (min 2 3),
      (paramJacobian rdiffState m).singularValue i ^ 2 := by
    have hIco : Finset.Ico 1 (min 2 3) = {1} := by decide
    rw [hIco, Finset.sum_singleton]
    exact sq_pos_of_pos (singularValue_one_paramJacobian_rdiffState_pos m)
  obtain ⟨U_2, S_2, V_2, hSVD2⟩ :=
    exists_isTruncatedSVD (paramJacobian rdiffState m) (by decide : 2 ≤ min 2 3)
  have htail2 : ∀ i ∈ Finset.Ico 2 (min 2 3), (paramJacobian rdiffState m).singularValue i = 0 := by
    intro i hi; have := Finset.mem_Ico.mp hi; omega
  have hpos2 : ∀ i : Fin 2, 0 < (paramJacobian rdiffState m).singularValue i := fun i ↦ by
    fin_cases i
    · exact singularValue_zero_paramJacobian_rdiffState_pos m
    · exact singularValue_one_paramJacobian_rdiffState_pos m
  refine ⟨fun u ↦ rdiffResidual_eq_zero_iff u m, isUnit_paramJacobian_rdiffResidual_u m,
    paramJacobian_rdiffState_eq m, singularValue_one_paramJacobian_rdiffState_pos m,
    ⟨U_1, S_1, V_1, hSVD1, htail1⟩,
    ⟨U_2, S_2, V_2, hSVD2, hSVD2.ker_mulVecLin_eq_range_compl_right htail2 hpos2, fun w ↦ ?_⟩,
    gradient_dataMisfit (Matrix.isHermitian_iff_isSymm.mp posDef_rdiffNoisePrecision.isHermitian) d
      (contDiff_rdiffState.differentiable WithTop.top_ne_zero m)⟩
  have hsub := integral_subsampledSigma_paramJacobian_shared
    (dipnetEval rdiffOutputBasis rdiffInputBasis b rdiffDipnetArch w) hSVD2
    (by decide : 1 < 2) (by decide : 1 ≤ 2)
  norm_num at hsub ⊢
  exact hsub

end ConcreteSynthesis

end Papers.arxiv_2206_10745
