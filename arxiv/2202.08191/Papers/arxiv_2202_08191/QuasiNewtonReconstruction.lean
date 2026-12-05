module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2202_08191.BasisSelection
public import Papers.arxiv_2202_08191.FrechetAndAsymptotics
public import Papers.arxiv_2202_08191.InverseRegularization
public import Papers.arxiv_2202_08191.JacobianMatrix
public import Papers.arxiv_2202_08191.SchrodingerIVP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quasi-Newton Potential Reconstruction, Local Contraction, and Inverse Stability

Formalizes the finite-dimensional quasi-Newton iteration, SVD-regularized Appendix update,
local contraction and linear convergence (both inside the finite basis subspace and for general
out-of-subspace $L^2([0, 1])$ potentials), finite-dimensional inverse sampling stability, observable
potential-recovery error decomposition, concrete non-degenerate in-subspace and out-of-subspace
convergence witnesses, and Appendix mean-potential shift reduction from Rob Rahm's inverse
Sturm--Liouville sampling paper (`arXiv:2202.08191v1`, 2022-02-16).

## Main declarations

* **Finite-basis synthesis and sampling**:
  `Papers.arxiv_2202_08191.basisComb`, `Papers.arxiv_2202_08191.norm_basisComb_eq`,
  `Papers.arxiv_2202_08191.orthoProj_eq_basisComb`,
  `Papers.arxiv_2202_08191.sampleY2`.
* **Quasi-Newton step, sequence, and Appendix equivalence**:
  `Papers.arxiv_2202_08191.quasiNewtonStep`,
  `Papers.arxiv_2202_08191.quasiNewtonSeq`,
  `Papers.arxiv_2202_08191.appendixQuasiNewtonStep`,
  `Papers.arxiv_2202_08191.pinv_neg_eq`,
  `Papers.arxiv_2202_08191.appendixQuasiNewtonStep_eq_quasiNewtonStep`,
  `Papers.arxiv_2202_08191.quasiNewtonStep_fixedPoint_iff`.
* **Free-Fréchet Taylor remainder, local contraction, and inverse stability**:
  `Papers.arxiv_2202_08191.norm_schrodingerY2_sub_freeFrechet_le`,
  `Papers.arxiv_2202_08191.localContractionRadius`,
  `Papers.arxiv_2202_08191.frechet_zero_basisComb_eq_mulVec`,
  `Papers.arxiv_2202_08191.quasiNewtonStep_lipschitz`,
  `Papers.arxiv_2202_08191.inverse_sampling_stability`,
  `Papers.arxiv_2202_08191.norm_sampleY2_sub_le`,
  `Papers.arxiv_2202_08191.recovered_potential_sub_target_le`,
  `Papers.arxiv_2202_08191.exists_quasiNewton_linear_convergence`,
  `Papers.arxiv_2202_08191.generalTargetRadius`,
  `Papers.arxiv_2202_08191.exists_quasiNewton_general_convergence`,
  `Papers.arxiv_2202_08191.concrete_quasiNewton_reconstruction_pi_sq_fin_two`,
  `Papers.arxiv_2202_08191.concrete_out_of_subspace_reconstruction_pi_sq_fin_two`.
* **Appendix mean-potential shift reduction**:
  `Papers.arxiv_2202_08191.qbarEst`,
  `Papers.arxiv_2202_08191.abs_qbarEst_sub_integral_le_of_asymptotic`,
  `Papers.arxiv_2202_08191.schrodingerY2_shift_reconstruction`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
* Section 3.1 (`lines 399–414, 493–523`): finite-basis expansion `basisComb`, sample map
  `sampleY2`, quasi-Newton update `quasiNewtonStep`, and sequence `quasiNewtonSeq`.
* Section 3.2 (`lines 622–640`): free-Fréchet remainder `norm_schrodingerY2_sub_freeFrechet_le`,
  forward sample perturbation `norm_sampleY2_sub_le`, local contraction
  `quasiNewtonStep_lipschitz`, linear convergence `exists_quasiNewton_linear_convergence` and
  `exists_quasiNewton_general_convergence`, inverse sampling stability
  `inverse_sampling_stability`, and observable projection-plus-sampling recovery bound
  `recovered_potential_sub_target_le`.
* Section 4 (`lines 962–1002`): Appendix MATLAB `inverse_full` update `appendixQuasiNewtonStep`,
  exact sign equivalence `appendixQuasiNewtonStep_eq_quasiNewtonStep`, mean-potential estimator
  `qbarEst`, and constant-shift reconstruction `schrodingerY2_shift_reconstruction`.

## Formalization Notes

* `lines 516–521` vs `lines 982–1000`: Section 3.1 writes `0 = y₂(1, λ, q_k) + J d` with `x_j`
  replaced by `1` on the left and `s_λ(1 - t)` in the Jacobian entry, whereas the Appendix code
  computes `appendixJacobian = -freeJacobian` (`appendixJacobian_eq_neg_freeJacobian`) and updates
  `c_{k+1} = c_k + (-J)⁺ (y₂(X, λ, q_k) - y₂(X, λ, q))`. Theorem
  `appendixQuasiNewtonStep_eq_quasiNewtonStep` proves that the Appendix sign convention cancels
  identically to give the exact quasi-Newton step `c_k + J⁺ (y₂(X, λ, q) - y₂(X, λ, q_k))`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2202_08191

/-! ### 1. Finite-Basis Synthesis and Sampled `y₂` Evaluation -/

section BasisAndSampling

/-- Finite linear combination `∑ l : Fin n, c l • φ l` in `L2Unit ℝ`. -/
noncomputable def basisComb {n : ℕ} (φ : Fin n → L2Unit ℝ) (c : Fin n → ℝ) : L2Unit ℝ :=
  ∑ l : Fin n, c l • φ l

/-- Definitional formula for `basisComb`. -/
theorem basisComb_def {n : ℕ} (φ : Fin n → L2Unit ℝ) (c : Fin n → ℝ) :
    basisComb φ c = ∑ l : Fin n, c l • φ l := rfl

@[simp, grind =]
theorem basisComb_zero {n : ℕ} (φ : Fin n → L2Unit ℝ) :
    basisComb φ 0 = 0 := by
  simp [basisComb_def]

theorem basisComb_add {n : ℕ} (φ : Fin n → L2Unit ℝ) (c₁ c₂ : Fin n → ℝ) :
    basisComb φ (c₁ + c₂) = basisComb φ c₁ + basisComb φ c₂ := by
  simp [basisComb_def, add_smul, Finset.sum_add_distrib]

theorem basisComb_sub {n : ℕ} (φ : Fin n → L2Unit ℝ) (c₁ c₂ : Fin n → ℝ) :
    basisComb φ (c₁ - c₂) = basisComb φ c₁ - basisComb φ c₂ := by
  simp [basisComb_def, sub_smul, Finset.sum_sub_distrib]

theorem basisComb_smul {n : ℕ} (φ : Fin n → L2Unit ℝ) (a : ℝ) (c : Fin n → ℝ) :
    basisComb φ (a • c) = a • basisComb φ c := by
  simp [basisComb_def, mul_smul, Finset.smul_sum]

/-- Parseval isometry for `basisComb` on an orthonormal `Fin n` family:
`‖basisComb φ c‖ = ‖c‖₂`. -/
theorem norm_basisComb_eq {n : ℕ} {φ : Fin n → L2Unit ℝ} (hφ : Orthonormal ℝ φ) (c : Fin n → ℝ) :
    ‖basisComb φ c‖ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, basisComb_def, hφ.inner_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change c l * c l = ‖c l‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Finite orthonormal projection `orthoProj Finset.univ φ q` is realized by `basisComb` with
inner-product coefficients `fun l ↦ ⟪q, φ l⟫_ℝ`. -/
theorem orthoProj_eq_basisComb {n : ℕ} (φ : Fin n → L2Unit ℝ) (q : L2Unit ℝ) :
    orthoProj Finset.univ φ q = basisComb φ (fun l ↦ ⟪q, φ l⟫_ℝ) := rfl

/-- Sampled vector `j ↦ schrodingerY2 q lam (X j)` at sample points `X : Fin n → ℝ`. -/
noncomputable def sampleY2 {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (q : L2Unit ℝ) : Fin n → ℝ :=
  fun j ↦ schrodingerY2 q lam (X j)

/-- Definitional formula for `sampleY2`. -/
theorem sampleY2_def {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (q : L2Unit ℝ) :
    sampleY2 lam X q = fun j ↦ schrodingerY2 q lam (X j) := rfl

@[simp, grind =]
theorem sampleY2_apply {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (q : L2Unit ℝ) (j : Fin n) :
    sampleY2 lam X q j = schrodingerY2 q lam (X j) := rfl

end BasisAndSampling

/-! ### 2. Quasi-Newton Iteration and Appendix Sign Equivalence -/

section QuasiNewtonIteration

/-- One step of the quasi-Newton potential-reconstruction iteration:
`c_{k+1} = c_k + J⁺ *ᵥ (yTarget - sampleY2 lam X (basisComb φ c_k))`. -/
noncomputable def quasiNewtonStep {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) : Fin n → ℝ :=
  c + J.pinv *ᵥ (yTarget - sampleY2 lam X (basisComb φ c))

/-- Definitional formula for `quasiNewtonStep`. -/
theorem quasiNewtonStep_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) :
    quasiNewtonStep J lam X φ yTarget c =
      c + J.pinv *ᵥ (yTarget - sampleY2 lam X (basisComb φ c)) := rfl

/-- Quasi-Newton iterate sequence initialized at `c₀ = 0`. -/
noncomputable def quasiNewtonSeq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => quasiNewtonStep J lam X φ yTarget (quasiNewtonSeq J lam X φ yTarget k)

@[simp, grind =]
theorem quasiNewtonSeq_zero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget : Fin n → ℝ) :
    quasiNewtonSeq J lam X φ yTarget 0 = 0 := rfl

@[simp, grind =]
theorem quasiNewtonSeq_succ {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget : Fin n → ℝ) (k : ℕ) :
    quasiNewtonSeq J lam X φ yTarget (k + 1) =
      quasiNewtonStep J lam X φ yTarget (quasiNewtonSeq J lam X φ yTarget k) := rfl

/-- MATLAB Appendix `inverse_full` quasi-Newton step:
`c + svdThresholdPinv D cutoff *ᵥ (sampleY2 lam X (basisComb φ c) - yTarget)`. -/
noncomputable def appendixQuasiNewtonStep {n : ℕ} (D : Matrix.FullSVD n n) (cutoff lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) : Fin n → ℝ :=
  c + svdThresholdPinv D cutoff *ᵥ (sampleY2 lam X (basisComb φ c) - yTarget)

/-- Definitional formula for `appendixQuasiNewtonStep`. -/
theorem appendixQuasiNewtonStep_def {n : ℕ} (D : Matrix.FullSVD n n) (cutoff lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) :
    appendixQuasiNewtonStep D cutoff lam X φ yTarget c =
      c + svdThresholdPinv D cutoff *ᵥ (sampleY2 lam X (basisComb φ c) - yTarget) := rfl

/-- Oddness of the Moore–Penrose pseudoinverse: `(-A).pinv = -A.pinv`. -/
theorem pinv_neg_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (-A).pinv = -A.pinv := by
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
  have h := Matrix.isMoorePenroseInverse_iff.mp (Matrix.isMoorePenroseInverse_pinv A)
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h.1]
  · simp [h.2.1]
  · simpa using h.2.2.1
  · simpa using h.2.2.2

/-- **Sign-cancellation equivalence for `appendixQuasiNewtonStep`**: when `D` is a full SVD of
`appendixJacobian = -J` and every singular value is at least `cutoff`, the Appendix update
`appendixQuasiNewtonStep` coincides identically with `quasiNewtonStep`. -/
theorem appendixQuasiNewtonStep_eq_quasiNewtonStep {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix.FullSVD n n} {cutoff : ℝ} (hD : D.IsFullSVD (-J))
    (hle : ∀ k : Fin (min n n), cutoff ≤ D.s k) (lam : ℝ) (X : Fin n → ℝ)
    (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) :
    appendixQuasiNewtonStep D cutoff lam X φ yTarget c =
      quasiNewtonStep J lam X φ yTarget c := by
  rw [appendixQuasiNewtonStep_def, quasiNewtonStep_def, svdThresholdPinv_eq_pinv hD cutoff,
    svdThreshold_eq_self_of_le hD hle, pinv_neg_eq, Matrix.neg_mulVec,
    ← Matrix.mulVec_neg, neg_sub]

/-- When `J` is invertible, fixed points of `quasiNewtonStep` are precisely exact solutions of the
nonlinear sampling system `sampleY2 lam X (basisComb φ c) = yTarget`. -/
theorem quasiNewtonStep_fixedPoint_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J)
    (lam : ℝ) (X : Fin n → ℝ) (φ : Fin n → L2Unit ℝ) (yTarget c : Fin n → ℝ) :
    quasiNewtonStep J lam X φ yTarget c = c ↔ sampleY2 lam X (basisComb φ c) = yTarget := by
  rw [quasiNewtonStep_def, Matrix.IsUnit.pinv_eq_inv hJ, add_eq_left]
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  constructor
  · intro h
    have hmul := congrArg (J *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (sub_eq_zero.mp hmul).symm
  · intro h
    rw [h, sub_self, Matrix.mulVec_zero]

end QuasiNewtonIteration

/-! ### 3. Free-Fréchet Remainder, Local Contraction, and Inverse Sampling Stability -/

section ContractionAndStability

private lemma ae_uIoc_of_ae_unitIntervalMeasure_qn {P : ℝ → Prop}
    (h : ∀ᵐ t ∂unitIntervalMeasure, P t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 x → P t := by
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc] at h
  exact h.mono fun t ht hmem ↦ by
    rw [uIoc_of_le hx.1] at hmem
    exact ht ⟨hmem.1.le, hmem.2.trans hx.2⟩

/-- **Uniform free-Fréchet linearization remainder** on the unit ball `‖p‖ ≤ 1, ‖q‖ ≤ 1`:
`|y₂(x, λ, q) - y₂(x, λ, p) - T_0'(q - p)| ≤ 10 exp(10 + 4 |λ|) max ‖p‖ ‖q‖ ‖q - p‖`
for every `x ∈ [0, 1]`. -/
theorem norm_schrodingerY2_sub_freeFrechet_le {p q : L2Unit ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM 0 lam x (q - p)| ≤
      10 * Real.exp (10 + 4 * |lam|) * max ‖p‖ ‖q‖ * ‖q - p‖ := by
  let M : ℝ := max ‖p‖ ‖q‖
  have hp_le_M : ‖p‖ ≤ M := le_max_left _ _
  have hq_le_M : ‖q‖ ≤ M := le_max_right _ _
  have hqp_le_2M : ‖q - p‖ ≤ 2 * M :=
    calc ‖q - p‖ ≤ ‖q‖ + ‖p‖ := norm_sub_le q p
      _ ≤ M + M := add_le_add hq_le_M hp_le_M
      _ = 2 * M := by ring
  have hrem_p : |schrodingerY2 q lam x - schrodingerY2 p lam x -
        schrodingerFrechetCLM p lam x (q - p)| ≤
      4 * Real.exp (10 + 4 * |lam|) * M * ‖q - p‖ := by
    let K : ℝ → ℝ := fun t ↦ schrodingerY1 p lam t * schrodingerY2 p lam x -
      schrodingerY1 p lam x * schrodingerY2 p lam t
    have hK_cont : ContinuousOn K (Set.Icc 0 1) :=
      ((continuousOn_schrodingerSol p lam 1 0).mul continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_schrodingerSol p lam 0 1))
    have hK_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |K t| ≤ 2 * Real.exp (4 + 2 * |lam|) := fun t ht ↦ by
      have hy1t := norm_schrodingerY1_le p lam ht
      have hy1x := norm_schrodingerY1_le p lam hx
      have hy2t := norm_schrodingerY2_le p lam ht
      have hy2x := norm_schrodingerY2_le p lam hx
      have hexpA : Real.exp (1 + ‖p‖ + ‖lam‖) ≤ Real.exp (2 + |lam|) :=
        Real.exp_le_exp.mpr (by rw [Real.norm_eq_abs]; linarith)
      have h1 : |schrodingerY1 p lam t| ≤ Real.exp (2 + |lam|) := by
        simpa only [Real.norm_eq_abs] using hy1t.trans hexpA
      have h2 : |schrodingerY1 p lam x| ≤ Real.exp (2 + |lam|) := by
        simpa only [Real.norm_eq_abs] using hy1x.trans hexpA
      have h3 : |schrodingerY2 p lam t| ≤ Real.exp (2 + |lam|) := by
        simpa only [Real.norm_eq_abs] using hy2t.trans hexpA
      have h4 : |schrodingerY2 p lam x| ≤ Real.exp (2 + |lam|) := by
        simpa only [Real.norm_eq_abs] using hy2x.trans hexpA
      calc |K t| ≤ |schrodingerY1 p lam t * schrodingerY2 p lam x| +
            |schrodingerY1 p lam x * schrodingerY2 p lam t| := abs_sub _ _
        _ = |schrodingerY1 p lam t| * |schrodingerY2 p lam x| +
            |schrodingerY1 p lam x| * |schrodingerY2 p lam t| := by rw [abs_mul, abs_mul]
        _ ≤ Real.exp (2 + |lam|) * Real.exp (2 + |lam|) +
            Real.exp (2 + |lam|) * Real.exp (2 + |lam|) := by gcongr
        _ = 2 * Real.exp (4 + 2 * |lam|) := by
            rw [← two_mul, ← Real.exp_add]; congr 2; ring
    have hy2_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |schrodingerY2 q lam t - schrodingerY2 p lam t| ≤
          Real.exp (4 + 2 * |lam|) * ‖q - p‖ := fun t ht ↦ by
      have hbd := norm_schrodingerY2_sub_joint_le q p lam lam ht
      rw [sub_self, norm_zero, add_zero, Real.norm_eq_abs] at hbd
      have hexp : Real.exp (2 + ‖q‖ + ‖lam‖ + ‖p‖ + ‖lam‖) ≤ Real.exp (4 + 2 * |lam|) :=
        Real.exp_le_exp.mpr (by rw [Real.norm_eq_abs]; linarith)
      exact hbd.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
    have hsub := schrodingerY2_sub_eq_integral q p lam hx
    have hlin_eq : schrodingerFrechetCLM p lam x (q - p) =
        ∫ t in (0 : ℝ)..x, K t * schrodingerY2 p lam t * (q t - p t) := by
      rw [schrodingerFrechetCLM_apply p lam hx (q - p)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure_qn (MeasureTheory.Lp.coeFn_sub q p) hx]
        with t ht hmem
      rw [ht hmem, Pi.sub_apply]; dsimp only [K]; ring
    have hqp_int : IntegrableOn (fun t ↦ q t - p t) (Set.Icc 0 1) :=
      (integrableOn_l2Unit q).sub (integrableOn_l2Unit p)
    have hint_cont_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
        IntervalIntegrable (fun t ↦ f t * (q t - p t)) volume 0 x := by
      obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        (IntegrableOn.mono_set ?_ (Set.Icc_subset_Icc_right hx.2))
      refine (hqp_int.norm.const_mul (max Bf 0)).mono'
        ((hf.aestronglyMeasurable measurableSet_Icc).mul hqp_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hBf t ht).trans (le_max_left _ _)) (norm_nonneg _)
    have hint_q : IntervalIntegrable
        (fun t ↦ K t * schrodingerY2 q lam t * (q t - p t)) volume 0 x :=
      hint_cont_mul (f := fun t ↦ K t * schrodingerY2 q lam t)
        (hK_cont.mul (continuousOn_schrodingerSol q lam 0 1))
    have hint_p : IntervalIntegrable
        (fun t ↦ K t * schrodingerY2 p lam t * (q t - p t)) volume 0 x :=
      hint_cont_mul (f := fun t ↦ K t * schrodingerY2 p lam t)
        (hK_cont.mul (continuousOn_schrodingerSol p lam 0 1))
    have hdiff_eq :
        schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM p lam x (q - p) =
          ∫ t in (0 : ℝ)..x,
            (K t * (schrodingerY2 q lam t - schrodingerY2 p lam t)) * (q t - p t) := by
      have hsub' : schrodingerY2 q lam x - schrodingerY2 p lam x =
          ∫ t in (0 : ℝ)..x, K t * schrodingerY2 q lam t * (q t - p t) := hsub
      rw [hsub', hlin_eq, ← intervalIntegral.integral_sub hint_q hint_p]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [K]; ring
    rw [hdiff_eq, ← Real.norm_eq_abs]
    let C₀ : ℝ := 2 * Real.exp (8 + 4 * |lam|) * ‖q - p‖
    have hint_diff : IntervalIntegrable
        (fun t ↦ (K t * (schrodingerY2 q lam t - schrodingerY2 p lam t)) * (q t - p t))
        volume 0 x :=
      hint_cont_mul (f := fun t ↦ K t * (schrodingerY2 q lam t - schrodingerY2 p lam t))
        (hK_cont.mul ((continuousOn_schrodingerSol q lam 0 1).sub
          (continuousOn_schrodingerSol p lam 0 1)))
    have hint_bnd : IntervalIntegrable (fun t ↦ C₀ * ‖q t - p t‖) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        (IntegrableOn.mono_set (hqp_int.norm.const_mul C₀) (Set.Icc_subset_Icc_right hx.2))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
        ‖(K t * (schrodingerY2 q lam t - schrodingerY2 p lam t)) * (q t - p t)‖ ≤
          C₀ * ‖q t - p t‖ := fun t ht ↦ by
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
      rw [norm_mul, norm_mul, Real.norm_eq_abs (K t),
        Real.norm_eq_abs (schrodingerY2 q lam t - _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |K t| * |schrodingerY2 q lam t - schrodingerY2 p lam t|
        _ ≤ (2 * Real.exp (4 + 2 * |lam|)) * (Real.exp (4 + 2 * |lam|) * ‖q - p‖) :=
            mul_le_mul (hK_bd t ht01) (hy2_diff t ht01) (abs_nonneg _) (by positivity)
        _ = C₀ := by
            dsimp only [C₀]
            rw [show 2 * Real.exp (4 + 2 * |lam|) * (Real.exp (4 + 2 * |lam|) * ‖q - p‖) =
              2 * (Real.exp (4 + 2 * |lam|) * Real.exp (4 + 2 * |lam|)) * ‖q - p‖ by ring,
              ← Real.exp_add]
            congr 3; ring
    have hl1 : ∫ t in (0 : ℝ)..x, ‖q t - p t‖ ≤ ‖q - p‖ := by
      have hsub_ae : (fun t ↦ ‖q t - p t‖) =ᵐ[unitIntervalMeasure] fun t ↦ ‖(q - p) t‖ :=
        (MeasureTheory.Lp.coeFn_sub q p).symm.mono fun t ht ↦ by
          dsimp only; rw [← ht, Pi.sub_apply]
      rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_unitIntervalMeasure_qn hsub_ae hx)]
      exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (intervalIntegrable_of_l2Unit (q - p)).norm).trans (l2Unit_l1_norm_le (q - p))
    calc ‖∫ t in (0 : ℝ)..x,
          (K t * (schrodingerY2 q lam t - schrodingerY2 p lam t)) * (q t - p t)‖
      _ ≤ ∫ t in (0 : ℝ)..x,
            ‖(K t * (schrodingerY2 q lam t - schrodingerY2 p lam t)) * (q t - p t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in (0 : ℝ)..x, C₀ * ‖q t - p t‖ :=
          intervalIntegral.integral_mono_on hx.1 hint_diff.norm hint_bnd hpt
      _ = C₀ * ∫ t in (0 : ℝ)..x, ‖q t - p t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C₀ * ‖q - p‖ := mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 2 * Real.exp (8 + 4 * |lam|) * ‖q - p‖ * ‖q - p‖ := rfl
      _ ≤ 2 * Real.exp (10 + 4 * |lam|) * (2 * M) * ‖q - p‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
            hqp_le_2M (norm_nonneg _) (by positivity)
      _ = 4 * Real.exp (10 + 4 * |lam|) * M * ‖q - p‖ := by ring
  have hfre_diff : |schrodingerFrechetCLM p lam x (q - p) -
        schrodingerFrechetCLM 0 lam x (q - p)| ≤
      6 * Real.exp (10 + 4 * |lam|) * M * ‖q - p‖ := by
    let v := q - p
    have hint_ker (z : L2Unit ℝ) :
        IntervalIntegrable (fun t ↦ frechetKernelFactor z lam t x * v t) volume 0 x := by
      have hk_cont : ContinuousOn (fun t ↦ frechetKernelFactor z lam t x) (Set.Icc 0 1) :=
        (continuousOn_schrodingerSol z lam 0 1).mul
          (((continuousOn_schrodingerSol z lam 1 0).mul continuousOn_const).sub
            (continuousOn_const.mul (continuousOn_schrodingerSol z lam 0 1)))
      obtain ⟨Bk, hBk⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        (IntegrableOn.mono_set ?_ (Set.Icc_subset_Icc_right hx.2))
      refine ((integrableOn_l2Unit v).norm.const_mul (max Bk 0)).mono'
        ((hk_cont.aestronglyMeasurable measurableSet_Icc).mul
          (integrableOn_l2Unit v).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hBk t ht).trans (le_max_left _ _)) (norm_nonneg _)
    have hdiff_int : schrodingerFrechetCLM p lam x v - schrodingerFrechetCLM 0 lam x v =
        ∫ t in (0 : ℝ)..x,
          (frechetKernelFactor p lam t x - frechetKernelFactor 0 lam t x) * v t := by
      rw [schrodingerFrechetCLM_apply p lam hx v, schrodingerFrechetCLM_apply 0 lam hx v]
      simp_rw [← frechetKernelFactor_apply]
      rw [← intervalIntegral.integral_sub (hint_ker p) (hint_ker 0)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hdiff_int, ← Real.norm_eq_abs]
    let C₁ : ℝ := 6 * Real.exp (10 + 4 * |lam|) * M
    have hint_sub : IntervalIntegrable
        (fun t ↦ (frechetKernelFactor p lam t x - frechetKernelFactor 0 lam t x) * v t)
        volume 0 x := by
      simpa only [sub_mul] using (hint_ker p).sub (hint_ker 0)
    have hint_bnd : IntervalIntegrable (fun t ↦ C₁ * ‖v t‖) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
        (IntegrableOn.mono_set ((integrableOn_l2Unit v).norm.const_mul C₁)
          (Set.Icc_subset_Icc_right hx.2))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
        ‖(frechetKernelFactor p lam t x - frechetKernelFactor 0 lam t x) * v t‖ ≤
          C₁ * ‖v t‖ := fun t ht ↦ by
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
      have hkf := abs_frechetKernelFactor_sub_le (p := p) (p₀ := 0) (lam := lam) (lam₀ := lam)
        (by simpa using hp) (by simp) ht01 hx
      rw [sub_zero, norm_zero, mul_zero, add_zero, sub_self, norm_zero, add_zero,
        Real.norm_eq_abs lam] at hkf
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact hkf.trans (mul_le_mul_of_nonneg_left hp_le_M (by positivity))
    calc ‖∫ t in (0 : ℝ)..x,
          (frechetKernelFactor p lam t x - frechetKernelFactor 0 lam t x) * v t‖
      _ ≤ ∫ t in (0 : ℝ)..x,
            ‖(frechetKernelFactor p lam t x - frechetKernelFactor 0 lam t x) * v t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in (0 : ℝ)..x, C₁ * ‖v t‖ :=
          intervalIntegral.integral_mono_on hx.1 hint_sub.norm hint_bnd hpt
      _ = C₁ * ∫ t in (0 : ℝ)..x, ‖v t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C₁ * ∫ t in (0 : ℝ)..1, ‖v t‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (intervalIntegrable_of_l2Unit v).norm) (by positivity)
      _ ≤ C₁ * ‖v‖ := mul_le_mul_of_nonneg_left (l2Unit_l1_norm_le v) (by positivity)
  have hsplit : schrodingerY2 q lam x - schrodingerY2 p lam x -
        schrodingerFrechetCLM 0 lam x (q - p) =
      (schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM p lam x (q - p)) +
      (schrodingerFrechetCLM p lam x (q - p) - schrodingerFrechetCLM 0 lam x (q - p)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Explicit positive contraction radius `r(n, λ, ‖J⁻¹‖) ≤ 1` within which `quasiNewtonStep` is
`(1/2)`-contractive in the Euclidean norm. -/
noncomputable def localContractionRadius (n : ℕ) (lam JinvNorm : ℝ) : ℝ :=
  min 1 (1 / (2 * (Real.sqrt n * JinvNorm * (10 * Real.exp (10 + 4 * |lam|)) + 1)))

/-- `localContractionRadius` is strictly positive whenever `0 ≤ JinvNorm`. -/
theorem localContractionRadius_pos (n : ℕ) (lam : ℝ) {JinvNorm : ℝ} (hJ : 0 ≤ JinvNorm) :
    0 < localContractionRadius n lam JinvNorm := by
  unfold localContractionRadius
  exact lt_min one_pos (div_pos one_pos (by positivity))

/-- `localContractionRadius` never exceeds `1`. -/
theorem localContractionRadius_le_one (n : ℕ) (lam JinvNorm : ℝ) :
    localContractionRadius n lam JinvNorm ≤ 1 :=
  min_le_left _ _

private lemma continuousOnToL2Unit_eq_toL2Icc01 {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    continuousOnToL2Unit hf = (toL2Icc01 f hf : L2Unit ℝ) := by
  have h1 : (⇑(continuousOnToL2Unit hf) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f :=
    continuousOnToL2Unit_ae_eq hf
  have h2 : (⇑(toL2Icc01 f hf : L2Unit ℝ) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f :=
    coeFn_toL2Icc01 hf
  exact MeasureTheory.Lp.ext (h1.trans h2.symm)

/-- Free-potential Fréchet directional derivative on `basisComb` equals `freeJacobian *ᵥ v`. -/
theorem frechet_zero_basisComb_eq_mulVec {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) (v : Fin n → ℝ) :
    (fun j ↦ schrodingerFrechetCLM 0 lam (X j)
      (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) v)) =
      freeJacobian lam X φ *ᵥ v := by
  ext j
  rw [← frechetJacobian_zero_eq_freeJacobian hlam hX φ, basisComb_def, map_sum,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, frechetJacobian_apply,
    schrodingerFrechetCLM_apply 0 lam (hX j) (continuousOnToL2Unit (hφ l))]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure_qn
    (continuousOnToL2Unit_ae_eq (hφ l)) (hX j)] with t ht hmem
  rw [ht hmem, frechetKernelFactor_apply]

private lemma norm_euclidean_le_sqrt_mul_sup {n : ℕ} {w : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, |w j| ≤ B) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ≤ Real.sqrt n * B := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ j : Fin n, ‖((EuclideanSpace.equiv (Fin n) ℝ).symm w).ofLp j‖ ^ 2
    _ = ∑ j : Fin n, |w j| ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          change ‖w j‖ ^ 2 = |w j| ^ 2
          rw [Real.norm_eq_abs]
    _ ≤ ∑ _j : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
    _ = (n : ℝ) * B ^ 2 := by simp

private lemma norm_sampleY2_sub_freeJacobian_mulVec_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    {c₁ c₂ : Fin n → ℝ}
    (hc₁ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖)
    (hc₂ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        (sampleY2 lam X (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁) -
          sampleY2 lam X (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂) -
          freeJacobian lam X φ *ᵥ (c₁ - c₂))‖ *
      ‖(freeJacobian lam X φ)⁻¹‖ ≤
      (1 / 2) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ := by
  let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
  let J := freeJacobian lam X φ
  let r := localContractionRadius n lam ‖J⁻¹‖
  let K₀ : ℝ := 10 * Real.exp (10 + 4 * |lam|)
  have hr_le_one : r ≤ 1 := localContractionRadius_le_one n lam ‖J⁻¹‖
  have hr_nn : 0 ≤ r := (localContractionRadius_pos n lam (norm_nonneg J⁻¹)).le
  have hp1 : ‖basisComb ψ c₂‖ ≤ 1 := hc₂.trans hr_le_one
  have hq1 : ‖basisComb ψ c₁‖ ≤ 1 := hc₁.trans hr_le_one
  have hmax_r : max ‖basisComb ψ c₂‖ ‖basisComb ψ c₁‖ ≤ r := max_le hc₂ hc₁
  have hdiff_norm : ‖basisComb ψ c₁ - basisComb ψ c₂‖ =
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ := by
    rw [← basisComb_sub, norm_basisComb_eq hψ]
  have hcoord : ∀ j : Fin n,
      |(sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂) - J *ᵥ (c₁ - c₂)) j| ≤
        K₀ * r * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ := fun j ↦ by
    have hfre := congrFun (frechet_zero_basisComb_eq_mulVec hlam hX hφ (c₁ - c₂)) j
    change |(sampleY2 lam X (basisComb ψ c₁) j - sampleY2 lam X (basisComb ψ c₂) j) -
      (J *ᵥ (c₁ - c₂)) j| ≤ _
    rw [← hfre]
    change |sampleY2 lam X (basisComb ψ c₁) j - sampleY2 lam X (basisComb ψ c₂) j -
      schrodingerFrechetCLM 0 lam (X j) (basisComb ψ (c₁ - c₂))| ≤ _
    rw [basisComb_sub, sampleY2_apply, sampleY2_apply]
    exact (norm_schrodingerY2_sub_freeFrechet_le hp1 hq1 lam (hX j)).trans <| by
      rw [hdiff_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax_r (by positivity)) (norm_nonneg _)
  have heuc := norm_euclidean_le_sqrt_mul_sup (by positivity) hcoord
  have hr_bound : Real.sqrt n * (K₀ * r) * ‖J⁻¹‖ ≤ 1 / 2 := by
    let D₀ : ℝ := Real.sqrt n * ‖J⁻¹‖ * K₀ + 1
    have hD₀_pos : 0 < D₀ := by positivity
    have hdenom_pos : 0 < 2 * D₀ := by positivity
    have hr_div : r ≤ 1 / (2 * D₀) := min_le_right _ _
    calc Real.sqrt n * (K₀ * r) * ‖J⁻¹‖
      _ = (Real.sqrt n * ‖J⁻¹‖ * K₀) * r := by ring
      _ ≤ (Real.sqrt n * ‖J⁻¹‖ * K₀) * (1 / (2 * D₀)) :=
          mul_le_mul_of_nonneg_left hr_div (by positivity)
      _ ≤ D₀ / (2 * D₀) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by dsimp only [D₀]; linarith) hdenom_pos.le
      _ = 1 / 2 := by
          rw [mul_comm (2 : ℝ) D₀, ← div_div, div_self hD₀_pos.ne']
  calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
          (sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂) -
            J *ᵥ (c₁ - c₂))‖ * ‖J⁻¹‖
    _ ≤ (Real.sqrt n * (K₀ * r * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖)) * ‖J⁻¹‖ :=
        mul_le_mul_of_nonneg_right heuc (norm_nonneg _)
    _ = (Real.sqrt n * (K₀ * r) * ‖J⁻¹‖) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ := by
        ring
    _ ≤ (1 / 2) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ :=
        mul_le_mul_of_nonneg_right hr_bound (norm_nonneg _)

/-- **Local `(1/2)`-contraction of `quasiNewtonStep`**: when the free Jacobian
`J = freeJacobian lam X φ` is invertible and `ψ = continuousOnToL2Unit ∘ hφ` is orthonormal,
`quasiNewtonStep J lam X ψ yTarget` is `(1/2)`-Lipschitz in the Euclidean norm on the ball
`‖basisComb ψ c‖ ≤ localContractionRadius n lam ‖J⁻¹‖`. -/
theorem quasiNewtonStep_lipschitz {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    (hJ : IsUnit (freeJacobian lam X φ)) (yTarget : Fin n → ℝ)
    {c₁ c₂ : Fin n → ℝ}
    (hc₁ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖)
    (hc₂ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        (quasiNewtonStep (freeJacobian lam X φ) lam X
            (fun l ↦ continuousOnToL2Unit (hφ l)) yTarget c₁ -
          quasiNewtonStep (freeJacobian lam X φ) lam X
            (fun l ↦ continuousOnToL2Unit (hφ l)) yTarget c₂)‖ ≤
      (1 / 2) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ := by
  let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
  let J := freeJacobian lam X φ
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  let R := sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂) - J *ᵥ (c₁ - c₂)
  have hstep_diff :
      quasiNewtonStep J lam X ψ yTarget c₁ - quasiNewtonStep J lam X ψ yTarget c₂ =
        -(J⁻¹ *ᵥ R) := by
    rw [quasiNewtonStep_def, quasiNewtonStep_def, Matrix.IsUnit.pinv_eq_inv hJ]
    have hc_id : c₁ - c₂ = J⁻¹ *ᵥ (J *ᵥ (c₁ - c₂)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec]
    have h1 : (c₁ + J⁻¹ *ᵥ (yTarget - sampleY2 lam X (basisComb ψ c₁))) -
        (c₂ + J⁻¹ *ᵥ (yTarget - sampleY2 lam X (basisComb ψ c₂))) =
        (c₁ - c₂) + (J⁻¹ *ᵥ (yTarget - sampleY2 lam X (basisComb ψ c₁)) -
          J⁻¹ *ᵥ (yTarget - sampleY2 lam X (basisComb ψ c₂))) := by abel
    have h2 : (yTarget - sampleY2 lam X (basisComb ψ c₁)) -
        (yTarget - sampleY2 lam X (basisComb ψ c₂)) =
        -(sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂)) := by abel
    rw [h1, ← Matrix.mulVec_sub, h2, hc_id, ← Matrix.mulVec_add]
    have h3 : J *ᵥ (c₁ - c₂) +
        -(sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂)) = -R := by
      dsimp only [R]; abel
    rw [h3, Matrix.mulVec_neg]
  rw [hstep_diff, map_neg, norm_neg]
  calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (J⁻¹ *ᵥ R)‖
    _ ≤ ‖J⁻¹‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm R‖ := norm_euclidean_mulVec_inv_le J R
    _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm R‖ * ‖J⁻¹‖ := mul_comm _ _
    _ ≤ (1 / 2) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (c₁ - c₂)‖ :=
        norm_sampleY2_sub_freeJacobian_mulVec_le hlam hX hφ hψ hc₁ hc₂

/-- **Finite-dimensional inverse sampling stability**: inside the local contraction ball
`‖basisComb ψ c‖ ≤ localContractionRadius n lam ‖J⁻¹‖`, the $L^2$ potential difference is bounded by
`2 * ‖J⁻¹‖` times the Euclidean norm of the sampled `y₂` discrepancy. -/
theorem inverse_sampling_stability {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    (hJ : IsUnit (freeJacobian lam X φ))
    {c₁ c₂ : Fin n → ℝ}
    (hc₁ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖)
    (hc₂ : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖) :
    ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁ -
        basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂‖ ≤
      2 * ‖(freeJacobian lam X φ)⁻¹‖ *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
          (sampleY2 lam X (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₁) -
            sampleY2 lam X (basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) c₂))‖ := by
  let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
  let J := freeJacobian lam X φ
  let Δy := sampleY2 lam X (basisComb ψ c₁) - sampleY2 lam X (basisComb ψ c₂)
  let R := Δy - J *ᵥ (c₁ - c₂)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hcoerc := norm_euclidean_le_opNorm_inv_mulVec hJ (c₁ - c₂)
  have hsplit : J *ᵥ (c₁ - c₂) = Δy - R := by dsimp only [R]; abel
  have htri : ‖e (J *ᵥ (c₁ - c₂))‖ ≤ ‖e Δy‖ + ‖e R‖ := by
    rw [hsplit, map_sub]
    exact norm_sub_le (e Δy) (e R)
  have hrem := norm_sampleY2_sub_freeJacobian_mulVec_le hlam hX hφ hψ hc₁ hc₂
  have hchain : ‖e (c₁ - c₂)‖ ≤ ‖J⁻¹‖ * ‖e Δy‖ + (1 / 2) * ‖e (c₁ - c₂)‖ :=
    calc ‖e (c₁ - c₂)‖ ≤ ‖J⁻¹‖ * ‖e (J *ᵥ (c₁ - c₂))‖ := hcoerc
      _ ≤ ‖J⁻¹‖ * (‖e Δy‖ + ‖e R‖) := mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = ‖J⁻¹‖ * ‖e Δy‖ + ‖e R‖ * ‖J⁻¹‖ := by ring
      _ ≤ ‖J⁻¹‖ * ‖e Δy‖ + (1 / 2) * ‖e (c₁ - c₂)‖ := add_le_add le_rfl hrem
  change ‖basisComb ψ c₁ - basisComb ψ c₂‖ ≤ 2 * ‖J⁻¹‖ * ‖e Δy‖
  rw [← basisComb_sub, norm_basisComb_eq hψ]
  linarith

/-- **Forward Euclidean sample perturbation bound**: for any two potentials `q₁, q₂ : L2Unit ℝ`
and sample points `X j ∈ [0, 1]`, the Euclidean distance between `sampleY2 lam X q₁` and
`sampleY2 lam X q₂` is bounded by `√n exp(2 + ‖q₁‖ + ‖q₂‖ + 2 |λ|) ‖q₁ - q₂‖`. -/
theorem norm_sampleY2_sub_le {n : ℕ} (q₁ q₂ : L2Unit ℝ) (lam : ℝ)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (sampleY2 lam X q₁ - sampleY2 lam X q₂)‖ ≤
      Real.sqrt n * Real.exp (2 + ‖q₁‖ + ‖q₂‖ + 2 * |lam|) * ‖q₁ - q₂‖ := by
  rw [mul_assoc]
  refine norm_euclidean_le_sqrt_mul_sup (by positivity) fun j ↦ ?_
  change |schrodingerY2 q₁ lam (X j) - schrodingerY2 q₂ lam (X j)| ≤ _
  have hbd := norm_schrodingerY2_sub_joint_le q₁ q₂ lam lam (hX j)
  rw [sub_self, norm_zero, add_zero] at hbd
  simp only [Real.norm_eq_abs] at hbd
  exact hbd.trans_eq (by congr 2; ring)

/-- **Observable potential-recovery error decomposition**: combining forward ODE perturbation
(`norm_sampleY2_sub_le`) with finite-dimensional Jacobian stability (`inverse_sampling_stability`),
for any target potential `q : L2Unit ℝ` whose finite-basis projection
`qProj = orthoProj Finset.univ ψ q` lies in the local contraction ball alongside a candidate
`q̂ = basisComb ψ cRec`, both `‖q̂ - qProj‖` and `‖q̂ - q‖` are bounded in terms of the
**observable** sampling residual `sampleY2 lam X q̂ - sampleY2 lam X q` and `‖q - qProj‖`. -/
theorem recovered_potential_sub_target_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    (hJ : IsUnit (freeJacobian lam X φ))
    (q : L2Unit ℝ) {cRec : Fin n → ℝ}
    (hcRec : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) cRec‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖)
    (hqProj : ‖orthoProj Finset.univ (fun l ↦ continuousOnToL2Unit (hφ l)) q‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖) :
    let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
    let qProj : L2Unit ℝ := orthoProj Finset.univ ψ q
    let C : ℝ :=
      2 * ‖(freeJacobian lam X φ)⁻¹‖ * Real.sqrt n * Real.exp (3 + ‖q‖ + 2 * |lam|)
    ‖basisComb ψ cRec - qProj‖ ≤
        2 * ‖(freeJacobian lam X φ)⁻¹‖ *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
            (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
          C * ‖q - qProj‖ ∧
      ‖basisComb ψ cRec - q‖ ≤
        2 * ‖(freeJacobian lam X φ)⁻¹‖ *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
            (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
          (1 + C) * ‖q - qProj‖ := by
  intro ψ qProj C
  let J := freeJacobian lam X φ
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let cProj : Fin n → ℝ := fun l ↦ ⟪q, ψ l⟫_ℝ
  have hproj_eq : qProj = basisComb ψ cProj := orthoProj_eq_basisComb ψ q
  have hcProj : ‖basisComb ψ cProj‖ ≤ localContractionRadius n lam ‖J⁻¹‖ := by
    rwa [← hproj_eq]
  have hqProj_le_one : ‖qProj‖ ≤ 1 :=
    hqProj.trans (localContractionRadius_le_one n lam ‖J⁻¹‖)
  have hstab : ‖basisComb ψ cRec - qProj‖ ≤
      2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X qProj)‖ := by
    rw [hproj_eq]
    exact inverse_sampling_stability hlam hX hφ hψ hJ hcRec hcProj
  have hfwd : ‖e (sampleY2 lam X q - sampleY2 lam X qProj)‖ ≤
      Real.sqrt n * Real.exp (3 + ‖q‖ + 2 * |lam|) * ‖q - qProj‖ :=
    (norm_sampleY2_sub_le q qProj lam hX).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
        (norm_nonneg _)
  have hsample_split :
      sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X qProj =
        (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q) +
          (sampleY2 lam X q - sampleY2 lam X qProj) := by abel
  have hsample_tri :
      ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X qProj)‖ ≤
        ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
          ‖e (sampleY2 lam X q - sampleY2 lam X qProj)‖ := by
    rw [hsample_split, map_add]
    exact norm_add_le _ _
  have hproj_err :
      ‖basisComb ψ cRec - qProj‖ ≤
        2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
          C * ‖q - qProj‖ :=
    calc ‖basisComb ψ cRec - qProj‖
      _ ≤ 2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X qProj)‖ := hstab
      _ ≤ 2 * ‖J⁻¹‖ *
            (‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
              ‖e (sampleY2 lam X q - sampleY2 lam X qProj)‖) :=
          mul_le_mul_of_nonneg_left hsample_tri (by positivity)
      _ = 2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
            2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X q - sampleY2 lam X qProj)‖ := by ring
      _ ≤ 2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
            2 * ‖J⁻¹‖ * (Real.sqrt n * Real.exp (3 + ‖q‖ + 2 * |lam|) * ‖q - qProj‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hfwd (by positivity))
      _ = 2 * ‖J⁻¹‖ * ‖e (sampleY2 lam X (basisComb ψ cRec) - sampleY2 lam X q)‖ +
            C * ‖q - qProj‖ := by dsimp only [C]; ring
  refine ⟨hproj_err, ?_⟩
  have htri : ‖basisComb ψ cRec - q‖ ≤ ‖basisComb ψ cRec - qProj‖ + ‖q - qProj‖ := by
    calc ‖basisComb ψ cRec - q‖
      _ = ‖(basisComb ψ cRec - qProj) - (q - qProj)‖ := by congr 1; abel
      _ ≤ ‖basisComb ψ cRec - qProj‖ + ‖q - qProj‖ := norm_sub_le _ _
  linarith

/-- **Linear convergence of the quasi-Newton reconstruction sequence**: for any target potential
`q* = basisComb ψ cStar` in the contraction ball `‖q*‖ ≤ r / 2`, the sequence
`c_k = quasiNewtonSeq J lam X ψ (sampleY2 lam X q*) k` initialized at `c₀ = 0` remains in the ball
`‖basisComb ψ (c_k)‖ ≤ r` for all `k`, contracts geometrically
`‖c_k - cStar‖₂ ≤ (1 / 2) ^ k * ‖cStar‖₂`, and converges both in coefficient space (`c_k → cStar`)
and in `L2Unit ℝ` (`basisComb ψ (c_k) → q*`). -/
theorem exists_quasiNewton_linear_convergence {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    (hJ : IsUnit (freeJacobian lam X φ))
    {cStar : Fin n → ℝ}
    (hcStar : ‖basisComb (fun l ↦ continuousOnToL2Unit (hφ l)) cStar‖ ≤
      localContractionRadius n lam ‖(freeJacobian lam X φ)⁻¹‖ / 2) :
    let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
    let J := freeJacobian lam X φ
    let yTarget := sampleY2 lam X (basisComb ψ cStar)
    let seq := quasiNewtonSeq J lam X ψ yTarget
    (∀ k : ℕ, ‖basisComb ψ (seq k)‖ ≤ localContractionRadius n lam ‖J⁻¹‖ ∧
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (seq k - cStar)‖ ≤
        (1 / 2 : ℝ) ^ k * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm cStar‖) ∧
      Tendsto seq atTop (𝓝 cStar) ∧
      Tendsto (fun k ↦ basisComb ψ (seq k)) atTop (𝓝 (basisComb ψ cStar)) := by
  intro ψ J yTarget seq
  let r := localContractionRadius n lam ‖J⁻¹‖
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hr_nn : 0 ≤ r := (localContractionRadius_pos n lam (norm_nonneg J⁻¹)).le
  have hcStar_norm : ‖e cStar‖ ≤ r / 2 := by
    rwa [← norm_basisComb_eq hψ]
  have hcStar_ball : ‖basisComb ψ cStar‖ ≤ r := hcStar.trans (by linarith)
  have hfix : quasiNewtonStep J lam X ψ yTarget cStar = cStar :=
    (quasiNewtonStep_fixedPoint_iff hJ lam X ψ yTarget cStar).mpr rfl
  have hind : ∀ k : ℕ, ‖basisComb ψ (seq k)‖ ≤ r ∧
      ‖e (seq k - cStar)‖ ≤ (1 / 2 : ℝ) ^ k * ‖e cStar‖ := by
    intro k
    induction k with
    | zero =>
      have hseq0 : seq 0 = 0 := rfl
      refine ⟨?_, ?_⟩
      · rw [hseq0, basisComb_zero, norm_zero]
        exact hr_nn
      · rw [hseq0, zero_sub, map_neg, norm_neg, pow_zero, one_mul]
    | succ k ih =>
      have hstep_err : ‖e (seq (k + 1) - cStar)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖e cStar‖ := by
        have hseq_eq : seq (k + 1) - cStar =
            quasiNewtonStep J lam X ψ yTarget (seq k) -
              quasiNewtonStep J lam X ψ yTarget cStar := by
          rw [hfix]; rfl
        rw [hseq_eq]
        calc ‖e (quasiNewtonStep J lam X ψ yTarget (seq k) -
                quasiNewtonStep J lam X ψ yTarget cStar)‖
          _ ≤ (1 / 2) * ‖e (seq k - cStar)‖ :=
              quasiNewtonStep_lipschitz hlam hX hφ hψ hJ yTarget ih.1 hcStar_ball
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖e cStar‖) :=
              mul_le_mul_of_nonneg_left ih.2 (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖e cStar‖ := by rw [pow_succ']; ring
      have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have hball : ‖basisComb ψ (seq (k + 1))‖ ≤ r := by
        rw [norm_basisComb_eq hψ]
        have hdecomp : e (seq (k + 1)) = e (seq (k + 1) - cStar) + e cStar := by
          rw [← map_add, sub_add_cancel]
        calc ‖e (seq (k + 1))‖ ≤ ‖e (seq (k + 1) - cStar)‖ + ‖e cStar‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖e cStar‖ + ‖e cStar‖ := add_le_add hstep_err le_rfl
          _ ≤ 1 * ‖e cStar‖ + ‖e cStar‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) le_rfl
          _ = 2 * ‖e cStar‖ := by ring
          _ ≤ r := by linarith
      exact ⟨hball, hstep_err⟩
  have htend_norm : Tendsto (fun k ↦ ‖e (seq k - cStar)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hind k).2) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖e cStar‖
  have htend_L2 : Tendsto (fun k ↦ basisComb ψ (seq k)) atTop (𝓝 (basisComb ψ cStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq_norm : (fun k ↦ ‖basisComb ψ (seq k) - basisComb ψ cStar‖) =
        fun k ↦ ‖e (seq k - cStar)‖ := by
      ext k
      rw [← basisComb_sub, norm_basisComb_eq hψ]
    rwa [heq_norm]
  have htend_seq : Tendsto seq atTop (𝓝 cStar) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [htend_norm.eventually (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq]
    have hcoord_le : |seq k i - cStar i| ≤ ‖e (seq k - cStar)‖ := by
      have hsq : |seq k i - cStar i| ^ 2 ≤ ‖e (seq k - cStar)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
        have hterm : |seq k i - cStar i| ^ 2 = ‖(e (seq k - cStar)).ofLp i‖ ^ 2 := by
          change |seq k i - cStar i| ^ 2 = ‖seq k i - cStar i‖ ^ 2
          rw [Real.norm_eq_abs]
        rw [hterm]
        exact Finset.single_le_sum (f := fun j ↦ ‖(e (seq k - cStar)).ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact hcoord_le.trans_lt hk
  exact ⟨hind, htend_seq, htend_L2⟩

/-- **Concrete intended-domain reconstruction witness** on `n = 2`, `λ = π²`, `X = ![1/2, 1]`, and
the orthonormal even cosine basis `evenCosineMode`: constructs a nonzero potential
`q* = basisComb ψ cStar ≠ 0` on which:
1. `freeJacobian (π²) ![1/2, 1] φ` is invertible (`IsUnit J`),
2. SVD thresholding of `appendixJacobian = -J` at `10⁻⁶` preserves all singular values and makes
   `appendixQuasiNewtonStep` identical to `quasiNewtonStep`, and
3. the quasi-Newton sequence from `c₀ = 0` converges geometrically to `cStar` and `q*`. -/
theorem concrete_quasiNewton_reconstruction_pi_sq_fin_two :
    let lam := Real.pi ^ 2
    let X : Fin 2 → ℝ := ![1 / 2, 1]
    let φ : Fin 2 → ℝ → ℝ := fun l ↦ evenCosineMode l.val
    let hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1) :=
      fun l ↦ (continuous_evenCosineMode l.val).continuousOn
    let ψ : Fin 2 → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
    let J := freeJacobian lam X φ
    let r := localContractionRadius 2 lam ‖J⁻¹‖
    let cStar : Fin 2 → ℝ := ![r / 4, r / 4]
    let yTarget := sampleY2 lam X (basisComb ψ cStar)
    let Dneg := Matrix.canonicalFullSVD (-J)
    cStar ≠ 0 ∧
      basisComb ψ cStar ≠ 0 ∧
      IsUnit J ∧
      (∀ c : Fin 2 → ℝ,
        appendixQuasiNewtonStep Dneg (1 / 10 ^ 6) lam X ψ yTarget c =
          quasiNewtonStep J lam X ψ yTarget c) ∧
      Tendsto (quasiNewtonSeq J lam X ψ yTarget) atTop (𝓝 cStar) ∧
      Tendsto (fun k ↦ basisComb ψ (quasiNewtonSeq J lam X ψ yTarget k)) atTop
        (𝓝 (basisComb ψ cStar)) := by
  intro lam X φ hφ ψ J r cStar yTarget Dneg
  have hlam : 0 < lam := sq_pos_of_pos Real.pi_pos
  have hX : ∀ j : Fin 2, X j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [X]; norm_num
  have hψ_ortho : Orthonormal ℝ ψ := by
    have heq : ψ = fun l : Fin 2 ↦ (evenCosineModeLp l.val : L2Unit ℝ) := by
      ext l : 1
      exact continuousOnToL2Unit_eq_toL2Icc01 (hφ l)
    rw [heq]
    exact orthonormal_evenCosineModeLp.comp (fun l : Fin 2 ↦ l.val)
      (fun a b hab ↦ Fin.ext hab)
  have hJ : IsUnit J := isUnit_freeJacobian_pi_sq_evenCosineMode.1
  have hr_pos : 0 < r := localContractionRadius_pos 2 lam (norm_nonneg J⁻¹)
  have hcStar_ne : cStar ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [cStar, Matrix.cons_val_zero, Pi.zero_apply] at h00
    linarith
  have hqStar_ne : basisComb ψ cStar ≠ 0 := by
    intro hq0
    have hnorm0 : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm cStar‖ = 0 := by
      rw [← norm_basisComb_eq hψ_ortho, hq0, norm_zero]
    rw [norm_eq_zero] at hnorm0
    exact hcStar_ne ((EuclideanSpace.equiv (Fin 2) ℝ).symm.injective
      (by simpa using hnorm0))
  have hcStar_norm : ‖basisComb ψ cStar‖ ≤ r / 2 := by
    rw [norm_basisComb_eq hψ_ortho]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖cStar 0‖ ^ 2 + ‖cStar 1‖ ^ 2 ≤ (r / 2) ^ 2
    simp only [cStar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hDneg : Dneg.IsFullSVD (-J) := Matrix.isFullSVD_canonicalFullSVD (-J)
  have hnegU_orth : (-Dneg.U) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    calc (-Dneg.U) * (-Dneg.U)ᵀ = Dneg.U * Dneg.Uᵀ := by simp
      _ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hDneg.1
  let Dpos : Matrix.FullSVD 2 2 := ⟨-Dneg.U, Dneg.s, Dneg.V⟩
  have hDpos : Dpos.IsFullSVD J := by
    refine ⟨hnegU_orth, hDneg.2.1, hDneg.2.2.1, hDneg.2.2.2.1, ?_⟩
    rw [Matrix.FullSVD.eval_def]
    change J = (-Dneg.U) * Dneg.sigmaMatrix * Dneg.Vᵀ
    have hev := hDneg.2.2.2.2
    rw [Matrix.FullSVD.eval_def] at hev
    calc J = -(-J) := (neg_neg J).symm
      _ = -(Dneg.U * Dneg.sigmaMatrix * Dneg.Vᵀ) := by rw [hev]
      _ = (-Dneg.U) * Dneg.sigmaMatrix * Dneg.Vᵀ := by simp
  have hsvd_le : ∀ k : Fin (min 2 2), (1 / 10 ^ 6 : ℝ) ≤ Dneg.s k :=
    (exists_svdThreshold_pi_sq_fin_two Dpos hDpos).1
  have happ_eq : ∀ c : Fin 2 → ℝ,
      appendixQuasiNewtonStep Dneg (1 / 10 ^ 6) lam X ψ yTarget c =
        quasiNewtonStep J lam X ψ yTarget c :=
    fun c ↦ appendixQuasiNewtonStep_eq_quasiNewtonStep hDneg hsvd_le lam X ψ yTarget c
  have hconv := exists_quasiNewton_linear_convergence hlam hX hφ hψ_ortho hJ hcStar_norm
  exact ⟨hcStar_ne, hqStar_ne, hJ, happ_eq, hconv.2.1, hconv.2.2⟩

/-- Explicit target radius `r_gen(n, λ, ‖J⁻¹‖) ≤ localContractionRadius n lam JinvNorm` within which
`quasiNewtonStep J lam X ψ (sampleY2 lam X q)` maps the contraction ball into itself for general
(possibly out-of-subspace) potentials `q : L2Unit ℝ`. -/
noncomputable def generalTargetRadius (n : ℕ) (lam JinvNorm : ℝ) : ℝ :=
  min (localContractionRadius n lam JinvNorm)
    (localContractionRadius n lam JinvNorm /
      (2 * (JinvNorm * Real.sqrt n * Real.exp (3 + 2 * |lam|) + 1)))

/-- `generalTargetRadius` is strictly positive whenever `0 ≤ JinvNorm`. -/
theorem generalTargetRadius_pos (n : ℕ) (lam : ℝ) {JinvNorm : ℝ} (hJ : 0 ≤ JinvNorm) :
    0 < generalTargetRadius n lam JinvNorm := by
  unfold generalTargetRadius
  have hr := localContractionRadius_pos n lam hJ
  exact lt_min hr (div_pos hr (by positivity))

/-- `generalTargetRadius` is bounded above by `localContractionRadius`. -/
theorem generalTargetRadius_le_localContractionRadius (n : ℕ) (lam JinvNorm : ℝ) :
    generalTargetRadius n lam JinvNorm ≤ localContractionRadius n lam JinvNorm :=
  min_le_left _ _

/-- **Local linear convergence and projection-error bound for general out-of-subspace targets**:
for any potential `q : L2Unit ℝ` (not required to lie in `span ψ`) satisfying
`‖q‖ ≤ generalTargetRadius n lam ‖(freeJacobian lam X φ)⁻¹‖`, the quasi-Newton sequence
`seq = quasiNewtonSeq J lam X ψ (sampleY2 lam X q)` initialized at `c₀ = 0` remains in the
contraction ball and converges geometrically to a fixed point `cRec : Fin n → ℝ` satisfying exact
sample matching `sampleY2 lam X (basisComb ψ cRec) = sampleY2 lam X q` together with the
projection-recovery bounds `‖basisComb ψ cRec - qProj‖ ≤ C * ‖q - qProj‖` and
`‖basisComb ψ cRec - q‖ ≤ (1 + C) * ‖q - qProj‖`. -/
theorem exists_quasiNewton_general_convergence {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hψ : Orthonormal ℝ (fun l ↦ continuousOnToL2Unit (hφ l)))
    (hJ : IsUnit (freeJacobian lam X φ))
    {q : L2Unit ℝ}
    (hq : ‖q‖ ≤ generalTargetRadius n lam ‖(freeJacobian lam X φ)⁻¹‖) :
    let ψ : Fin n → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
    let J := freeJacobian lam X φ
    let qProj := orthoProj Finset.univ ψ q
    let seq := quasiNewtonSeq J lam X ψ (sampleY2 lam X q)
    let C : ℝ := 2 * ‖J⁻¹‖ * Real.sqrt n * Real.exp (3 + ‖q‖ + 2 * |lam|)
    ∃ cRec : Fin n → ℝ,
      ‖basisComb ψ cRec‖ ≤ localContractionRadius n lam ‖J⁻¹‖ ∧
      sampleY2 lam X (basisComb ψ cRec) = sampleY2 lam X q ∧
      (∀ k : ℕ, ‖basisComb ψ (seq k)‖ ≤ localContractionRadius n lam ‖J⁻¹‖ ∧
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (seq k - cRec)‖ ≤
          (1 / 2 : ℝ) ^ k * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm cRec‖) ∧
      Tendsto seq atTop (𝓝 cRec) ∧
      Tendsto (fun k ↦ basisComb ψ (seq k)) atTop (𝓝 (basisComb ψ cRec)) ∧
      ‖basisComb ψ cRec - qProj‖ ≤ C * ‖q - qProj‖ ∧
      ‖basisComb ψ cRec - q‖ ≤ (1 + C) * ‖q - qProj‖ := by
  intro ψ J qProj seq C
  let r := localContractionRadius n lam ‖J⁻¹‖
  let yTarget := sampleY2 lam X q
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let eInv := EuclideanSpace.equiv (Fin n) ℝ
  have hr_pos : 0 < r := localContractionRadius_pos n lam (norm_nonneg J⁻¹)
  have hr_nn : 0 ≤ r := hr_pos.le
  have hr_le_one : r ≤ 1 := localContractionRadius_le_one n lam ‖J⁻¹‖
  have hq_le_r : ‖q‖ ≤ r :=
    hq.trans (generalTargetRadius_le_localContractionRadius n lam ‖J⁻¹‖)
  have hq_le_one : ‖q‖ ≤ 1 := hq_le_r.trans hr_le_one
  have hqProj_le_r : ‖qProj‖ ≤ r := (norm_orthoProj_le Finset.univ hψ q).trans hq_le_r
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ e (quasiNewtonStep J lam X ψ yTarget (eInv u))
  have hg0_le : ‖g 0‖ ≤ r / 2 := by
    have hg0_eq : g 0 = e (J⁻¹ *ᵥ (sampleY2 lam X q - sampleY2 lam X 0)) := by
      dsimp only [g, yTarget]
      rw [map_zero, quasiNewtonStep_def, zero_add, Matrix.IsUnit.pinv_eq_inv hJ, basisComb_zero]
    have hsample0 :
        ‖e (sampleY2 lam X q - sampleY2 lam X 0)‖ ≤
          Real.sqrt n * Real.exp (3 + 2 * |lam|) * ‖q‖ := by
      have h0 := norm_sampleY2_sub_le q 0 lam hX
      rw [norm_zero, add_zero, sub_zero] at h0
      exact h0.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
        (norm_nonneg _)
    let D₁ : ℝ := ‖J⁻¹‖ * Real.sqrt n * Real.exp (3 + 2 * |lam|) + 1
    have hD₁_pos : 0 < D₁ := by positivity
    have hq_div : ‖q‖ ≤ r / (2 * D₁) := hq.trans (min_le_right _ _)
    rw [hg0_eq]
    calc ‖e (J⁻¹ *ᵥ (sampleY2 lam X q - sampleY2 lam X 0))‖
      _ ≤ ‖J⁻¹‖ * ‖e (sampleY2 lam X q - sampleY2 lam X 0)‖ :=
          norm_euclidean_mulVec_inv_le J _
      _ ≤ ‖J⁻¹‖ * (Real.sqrt n * Real.exp (3 + 2 * |lam|) * ‖q‖) :=
          mul_le_mul_of_nonneg_left hsample0 (norm_nonneg _)
      _ = (‖J⁻¹‖ * Real.sqrt n * Real.exp (3 + 2 * |lam|)) * ‖q‖ := by ring
      _ ≤ (‖J⁻¹‖ * Real.sqrt n * Real.exp (3 + 2 * |lam|)) * (r / (2 * D₁)) :=
          mul_le_mul_of_nonneg_left hq_div (by positivity)
      _ ≤ D₁ * (r / (2 * D₁)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [D₁]; linarith) (by positivity)
      _ = r / 2 := by
          field_simp [hD₁_pos.ne']
  let s : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r
  have hnorm_eInv (u : EuclideanSpace ℝ (Fin n)) : ‖basisComb ψ (eInv u)‖ = ‖u‖ := by
    rw [norm_basisComb_eq hψ, ContinuousLinearEquiv.symm_apply_apply]
  have hzero_ball : ‖basisComb ψ 0‖ ≤ r := by
    rw [basisComb_zero, norm_zero]
    exact hr_nn
  have hsf : Set.MapsTo g s s := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hu_ball : ‖basisComb ψ (eInv u)‖ ≤ r := by rwa [hnorm_eInv]
    have hstep_lip : ‖g u - g 0‖ ≤ (1 / 2) * ‖u‖ := by
      have hlip0 := quasiNewtonStep_lipschitz hlam hX hφ hψ hJ yTarget hu_ball hzero_ball
      have hg_diff : g u - g 0 =
          e (quasiNewtonStep J lam X ψ yTarget (eInv u) -
            quasiNewtonStep J lam X ψ yTarget 0) := by
        dsimp only [g]
        rw [map_zero, ← map_sub]
      rw [hg_diff]
      refine hlip0.trans_eq ?_
      rw [sub_zero, ContinuousLinearEquiv.symm_apply_apply]
    calc ‖g u‖ = ‖(g u - g 0) + g 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖g u - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖u‖ + r / 2 := add_le_add hstep_lip hg0_le
      _ ≤ (1 / 2) * r + r / 2 := by linarith
      _ = r := by ring
  have hlip_s : LipschitzWith (2⁻¹ : ℝ≥0) (hsf.restrict g s s) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hu_mem : u.1 ∈ s := u.2
    rw [Metric.mem_closedBall, dist_zero_right] at hu_mem
    have hu_ball : ‖basisComb ψ (eInv u.1)‖ ≤ r := by rwa [hnorm_eInv]
    have hv_mem : v.1 ∈ s := v.2
    rw [Metric.mem_closedBall, dist_zero_right] at hv_mem
    have hv_ball : ‖basisComb ψ (eInv v.1)‖ ≤ r := by rwa [hnorm_eInv]
    change dist (g u.1) (g v.1) ≤ (2⁻¹ : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have hg_diff : g u.1 - g v.1 =
        e (quasiNewtonStep J lam X ψ yTarget (eInv u.1) -
          quasiNewtonStep J lam X ψ yTarget (eInv v.1)) := by
      dsimp only [g]
      rw [← map_sub]
    rw [hg_diff]
    refine (quasiNewtonStep_lipschitz hlam hX hφ hψ hJ yTarget hu_ball hv_ball).trans_eq ?_
    rw [← map_sub eInv, ContinuousLinearEquiv.symm_apply_apply]
    ring
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) (hsf.restrict g s s) := ⟨by norm_num, hlip_s⟩
  obtain ⟨uRec, huRec_s, huRec_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
      (Metric.mem_closedBall_self hr_nn) (edist_ne_top _ _)
  let cRec : Fin n → ℝ := eInv uRec
  have he_cRec : e cRec = uRec := ContinuousLinearEquiv.symm_apply_apply eInv uRec
  have hcRec_ball : ‖basisComb ψ cRec‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_zero_right] at huRec_s
    rwa [hnorm_eInv]
  have hfix : quasiNewtonStep J lam X ψ yTarget cRec = cRec := by
    apply e.injective
    have hg_fix : g uRec = uRec := huRec_fix
    simpa only [g, cRec, he_cRec] using hg_fix
  have hinterp : sampleY2 lam X (basisComb ψ cRec) = sampleY2 lam X q :=
    (quasiNewtonStep_fixedPoint_iff hJ lam X ψ yTarget cRec).mp hfix
  have hind : ∀ k : ℕ, ‖basisComb ψ (seq k)‖ ≤ r ∧
      ‖e (seq k - cRec)‖ ≤ (1 / 2 : ℝ) ^ k * ‖e cRec‖ := by
    intro k
    induction k with
    | zero =>
      have hseq0 : seq 0 = 0 := rfl
      refine ⟨?_, ?_⟩
      · rw [hseq0, basisComb_zero, norm_zero]
        exact hr_nn
      · rw [hseq0, zero_sub, map_neg, norm_neg, pow_zero, one_mul]
    | succ k ih =>
      have hball : ‖basisComb ψ (seq (k + 1))‖ ≤ r := by
        have huk_s : e (seq k) ∈ s := by
          rw [Metric.mem_closedBall, dist_zero_right, ← norm_basisComb_eq hψ]
          exact ih.1
        have hgk_s : g (e (seq k)) ∈ s := hsf huk_s
        rw [Metric.mem_closedBall, dist_zero_right] at hgk_s
        have hgk_eq : g (e (seq k)) = e (seq (k + 1)) := by
          dsimp only [g, seq]
          rw [quasiNewtonSeq_succ, ContinuousLinearEquiv.apply_symm_apply]
        rw [norm_basisComb_eq hψ, ← hgk_eq]
        exact hgk_s
      have hstep_err : ‖e (seq (k + 1) - cRec)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖e cRec‖ := by
        have hseq_eq : seq (k + 1) - cRec =
            quasiNewtonStep J lam X ψ yTarget (seq k) -
              quasiNewtonStep J lam X ψ yTarget cRec := by
          rw [hfix]; rfl
        rw [hseq_eq]
        calc ‖e (quasiNewtonStep J lam X ψ yTarget (seq k) -
                quasiNewtonStep J lam X ψ yTarget cRec)‖
          _ ≤ (1 / 2) * ‖e (seq k - cRec)‖ :=
              quasiNewtonStep_lipschitz hlam hX hφ hψ hJ yTarget ih.1 hcRec_ball
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖e cRec‖) :=
              mul_le_mul_of_nonneg_left ih.2 (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖e cRec‖ := by rw [pow_succ']; ring
      exact ⟨hball, hstep_err⟩
  have htend_norm : Tendsto (fun k ↦ ‖e (seq k - cRec)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hind k).2) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖e cRec‖
  have htend_L2 : Tendsto (fun k ↦ basisComb ψ (seq k)) atTop (𝓝 (basisComb ψ cRec)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq_norm : (fun k ↦ ‖basisComb ψ (seq k) - basisComb ψ cRec‖) =
        fun k ↦ ‖e (seq k - cRec)‖ := by
      ext k
      rw [← basisComb_sub, norm_basisComb_eq hψ]
    rwa [heq_norm]
  have htend_seq : Tendsto seq atTop (𝓝 cRec) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [htend_norm.eventually (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq]
    have hcoord_le : |seq k i - cRec i| ≤ ‖e (seq k - cRec)‖ := by
      have hsq : |seq k i - cRec i| ^ 2 ≤ ‖e (seq k - cRec)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
        have hterm : |seq k i - cRec i| ^ 2 = ‖(e (seq k - cRec)).ofLp i‖ ^ 2 := by
          change |seq k i - cRec i| ^ 2 = ‖seq k i - cRec i‖ ^ 2
          rw [Real.norm_eq_abs]
        rw [hterm]
        exact Finset.single_le_sum (f := fun j ↦ ‖(e (seq k - cRec)).ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact hcoord_le.trans_lt hk
  have hrec := recovered_potential_sub_target_le hlam hX hφ hψ hJ q hcRec_ball hqProj_le_r
  dsimp only at hrec
  rw [hinterp, sub_self, map_zero, norm_zero, mul_zero, zero_add, zero_add] at hrec
  exact ⟨cRec, hcRec_ball, hinterp, hind, htend_seq, htend_L2, hrec.1, hrec.2⟩

/-- **Concrete out-of-subspace potential-recovery witness** on `n = 2`, `λ = π²`, `X = ![1/2, 1]`,
and `evenCosineMode`: constructs a concrete potential `q = α φ₀ + α φ₂` lying strictly outside the
2-dimensional approximation subspace `span {φ₀, φ₁}` (`q ∉ span (range ψ)`, `qProj ≠ 0`, and
`0 < ‖q - qProj‖`) for which `quasiNewtonSeq` initialized at `0` converges linearly to a fixed point
`cRec` matching the observable samples `sampleY2 lam X q` and satisfying the subspace-projection
recovery bounds `‖basisComb ψ cRec - qProj‖ ≤ C * ‖q - qProj‖` and
`‖basisComb ψ cRec - q‖ ≤ (1 + C) * ‖q - qProj‖`. -/
theorem concrete_out_of_subspace_reconstruction_pi_sq_fin_two :
    let lam := Real.pi ^ 2
    let X : Fin 2 → ℝ := ![1 / 2, 1]
    let φ : Fin 2 → ℝ → ℝ := fun l ↦ evenCosineMode l.val
    let hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1) :=
      fun l ↦ (continuous_evenCosineMode l.val).continuousOn
    let ψAll : ℕ → L2Unit ℝ :=
      fun m ↦ continuousOnToL2Unit (continuous_evenCosineMode m).continuousOn
    let ψ : Fin 2 → L2Unit ℝ := fun l ↦ continuousOnToL2Unit (hφ l)
    let J := freeJacobian lam X φ
    let α := generalTargetRadius 2 lam ‖J⁻¹‖ / 2
    let q : L2Unit ℝ := α • ψAll 0 + α • ψAll 2
    let qProj : L2Unit ℝ := orthoProj Finset.univ ψ q
    let C : ℝ := 2 * ‖J⁻¹‖ * Real.sqrt 2 * Real.exp (3 + ‖q‖ + 2 * |lam|)
    q ∉ Submodule.span ℝ (Set.range ψ) ∧
      qProj ≠ 0 ∧
      0 < ‖q - qProj‖ ∧
      ∃ cRec : Fin 2 → ℝ,
        sampleY2 lam X (basisComb ψ cRec) = sampleY2 lam X q ∧
        Tendsto (quasiNewtonSeq J lam X ψ (sampleY2 lam X q)) atTop (𝓝 cRec) ∧
        Tendsto (fun k ↦ basisComb ψ (quasiNewtonSeq J lam X ψ (sampleY2 lam X q) k)) atTop
          (𝓝 (basisComb ψ cRec)) ∧
        ‖basisComb ψ cRec - qProj‖ ≤ C * ‖q - qProj‖ ∧
        ‖basisComb ψ cRec - q‖ ≤ (1 + C) * ‖q - qProj‖ := by
  intro lam X φ hφ ψAll ψ J α q qProj C
  have hlam : 0 < lam := sq_pos_of_pos Real.pi_pos
  have hX : ∀ j : Fin 2, X j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [X]; norm_num
  have hψAll_ortho : Orthonormal ℝ ψAll := by
    have heqAll : ψAll = fun m : ℕ ↦ (evenCosineModeLp m : L2Unit ℝ) := by
      ext m : 1
      exact continuousOnToL2Unit_eq_toL2Icc01 (continuous_evenCosineMode m).continuousOn
    rw [heqAll]
    exact orthonormal_evenCosineModeLp
  have hψ_eq : ψ = fun l : Fin 2 ↦ ψAll l.val := rfl
  have hψ_ortho : Orthonormal ℝ ψ :=
    hψAll_ortho.comp (fun l : Fin 2 ↦ l.val) (fun a b hab ↦ Fin.ext hab)
  have hψAll_inner (m n : ℕ) : ⟪ψAll m, ψAll n⟫_ℝ = if m = n then 1 else 0 :=
    orthonormal_iff_ite.mp hψAll_ortho m n
  have hJ : IsUnit J := isUnit_freeJacobian_pi_sq_evenCosineMode.1
  have hα_pos : 0 < α := half_pos (generalTargetRadius_pos 2 lam (norm_nonneg J⁻¹))
  have he0_norm : ‖ψAll 0‖ = 1 := hψAll_ortho.1 0
  have he2_norm : ‖ψAll 2‖ = 1 := hψAll_ortho.1 2
  have hqProj_eq : qProj = α • ψAll 0 := by
    dsimp only [qProj, q]
    rw [orthoProj_apply, Fin.sum_univ_two, hψ_eq]
    simp only [Fin.val_zero, Fin.val_one, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      hψAll_inner]
    simp
  have hqProj_ne : qProj ≠ 0 := by
    intro h0
    have hnorm : ‖qProj‖ = 0 := by rw [h0, norm_zero]
    rw [hqProj_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, he0_norm, mul_one] at hnorm
    linarith
  have hq_sub_eq : q - qProj = α • ψAll 2 := by
    rw [hqProj_eq]
    dsimp only [q]
    abel
  have htrunc_pos : 0 < ‖q - qProj‖ := by
    rw [hq_sub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, he2_norm, mul_one]
    exact hα_pos
  have hq_not_mem : q ∉ Submodule.span ℝ (Set.range ψ) := by
    intro hmem
    have horth : ∀ w ∈ Submodule.span ℝ (Set.range ψ), ⟪w, ψAll 2⟫_ℝ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨l, rfl⟩
        rw [hψ_eq]
        fin_cases l <;> simp [hψAll_inner]
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx =>
        rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
    have hq_in2 : ⟪q, ψAll 2⟫_ℝ = α := by
      dsimp only [q]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        hψAll_inner, hψAll_inner]
      simp
    linarith [horth q hmem, hq_in2, hα_pos]
  have hq_norm : ‖q‖ ≤ generalTargetRadius 2 lam ‖J⁻¹‖ := by
    dsimp only [q]
    calc ‖α • ψAll 0 + α • ψAll 2‖
      _ ≤ ‖α • ψAll 0‖ + ‖α • ψAll 2‖ := norm_add_le _ _
      _ = α * 1 + α * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, he0_norm, he2_norm]
      _ = generalTargetRadius 2 lam ‖J⁻¹‖ := by dsimp only [α]; ring
  obtain ⟨cRec, -, hinterp, -, htend_seq, htend_L2, hrec1, hrec2⟩ :=
    exists_quasiNewton_general_convergence hlam hX hφ hψ_ortho hJ hq_norm
  exact ⟨hq_not_mem, hqProj_ne, htrunc_pos, cRec, hinterp, htend_seq, htend_L2, hrec1, hrec2⟩

end ContractionAndStability

/-! ### 4. Appendix Mean-Potential Shift Reduction -/

section MeanPotentialShift

/-- Appendix `qbar_est` mean-potential estimator `λ_mode - (mode * π)²`. -/
noncomputable def qbarEst (mode : ℕ) (lam : ℝ) : ℝ :=
  lam - (mode * Real.pi) ^ 2

/-- Definitional formula for `qbarEst`. -/
theorem qbarEst_def (mode : ℕ) (lam : ℝ) :
    qbarEst mode lam = lam - (mode * Real.pi) ^ 2 := rfl

/-- Asymptotic accuracy of `qbarEst`: whenever `lam = (mode * π)² + ∫₀¹ q + α`, the mean-potential
error equals `|α|` (combining directly with `exists_dirichletEigenvalueSeq_asymptotic` and
`tenth_eigenvalue_precision_lt`). -/
theorem abs_qbarEst_sub_integral_le_of_asymptotic {mode : ℕ} {lam : ℝ} {q : L2Unit ℝ} {α : ℝ}
    (hlam : lam = (mode * Real.pi) ^ 2 + (∫ t in (0 : ℝ)..1, q t) + α) :
    |qbarEst mode lam - ∫ t in (0 : ℝ)..1, q t| = |α| := by
  rw [qbarEst_def, hlam]
  congr 1; ring

/-- **Appendix constant-shift potential reconstruction**: when basis element `0` is the unit
constant mode `constL2Unit 1`, adding `cbar` to coefficient `0` shifts `basisComb φ c'` by
`constL2Unit cbar` and leaves `sampleY2` invariant under shifting `lam` to `lam - cbar`. -/
theorem schrodingerY2_shift_reconstruction {n : ℕ} (hn : 0 < n) {φ : Fin n → L2Unit ℝ}
    (hφ0 : φ ⟨0, hn⟩ = constL2Unit 1) (c' : Fin n → ℝ) (cbar lam : ℝ)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) :
    basisComb φ (Function.update c' ⟨0, hn⟩ (c' ⟨0, hn⟩ + cbar)) =
        basisComb φ c' + constL2Unit cbar ∧
      sampleY2 lam X (basisComb φ (Function.update c' ⟨0, hn⟩ (c' ⟨0, hn⟩ + cbar))) =
        sampleY2 (lam - cbar) X (basisComb φ c') := by
  let i0 : Fin n := ⟨0, hn⟩
  have hconst_smul : cbar • constL2Unit (1 : ℝ) = constL2Unit cbar := by
    apply MeasureTheory.Lp.ext_iff.mpr
    filter_upwards [MeasureTheory.Lp.coeFn_smul cbar (constL2Unit (1 : ℝ)),
      constL2Unit_ae_eq (1 : ℝ), constL2Unit_ae_eq cbar] with t h1 h2 h3
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one, h3]
  have hcomb : basisComb φ (Function.update c' i0 (c' i0 + cbar)) =
      basisComb φ c' + constL2Unit cbar := by
    have hupd : Function.update c' i0 (c' i0 + cbar) = c' + Pi.single i0 cbar := by
      ext j
      by_cases hj : j = i0
      · subst hj; simp
      · simp [hj]
    rw [hupd, basisComb_add]
    congr 1
    rw [basisComb_def, Finset.sum_eq_single i0]
    · rw [Pi.single_eq_same, hφ0, hconst_smul]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  refine ⟨hcomb, ?_⟩
  ext j
  rw [sampleY2_apply, sampleY2_apply, hcomb]
  exact schrodingerY2_add_constL2Unit (basisComb φ c') cbar lam (hX j)

end MeanPotentialShift

end Papers.arxiv_2202_08191

end
