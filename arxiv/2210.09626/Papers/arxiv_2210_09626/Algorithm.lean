module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Agafonov, Brahim Erraji, Martin
   Takáč, "FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching
   with Compressed Gradient Differences", arXiv:2210.09626 (v1),
   https://arxiv.org/abs/2210.09626. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2210_09626.Preliminaries
public import Papers.arxiv_2210_09626.MatrixOperators

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# FLECS-CGD Algorithm, Filtered Stochastic Process, and Conditional Bounds

Formalization of Algorithm 1 (`FLECS-CGD`) from Section 3 and the one-step conditional expectation
bounds from Appendix C.2 and Appendix C.3 of Agafonov, Erraji, and Takáč (arXiv:2210.09626v1).
Total expectation bounds and the non-degenerate product-measure inhabitation witness live in
`Papers.arxiv_2210_09626.AlgorithmMoments`.

## Main declarations

* **Algorithm 1 rules and deterministic steps** (Section 3; Appendix C.1): `FlecsHessianRule`,
  `FlecsDirectionRule`,
  `flecsWorkerGradEst`, `flecsWorkerHessEst`, `flecsWorkerMemoryUpdate`, `flecsServerAvgMat`,
  `flecsHessianUpdate`, `flecsPreconditioner`, `flecsSearchDirection`, `flecsIterateUpdate`,
  `flecsSearchDirection_eq_neg_mulVec`, `flecsIterateUpdate_eq_sub_precond`,
  `isHermitian_flecsPreconditioner`, `FlecsDirectionBounds`, `FlecsDirectionBounds.pos_le`,
  `FlecsDirectionBounds.loewner_bounds`, `flecsWorkerMemoryUpdate_sub_eq_convex_comb`.
* **Filtered stochastic process** (Section 3): `flecsProcM`, `flecsProcYtilde`,
  `flecsProcGtilde`, `flecsProcGtildeAvg`, `flecsProcGAvg`, `flecsProcPrecond`,
  `IsFlecsCgdProcess`, `isFlecsCgdProcess_def`, `isFlecsCgdProcess_iff`.
* **Conditional expectation bounds** (Appendix C.2, Eqs. (13)–(15) / Lemma 10, lines 545–595;
  Appendix C.3):
  `IsFlecsCgdProcess.condExp_gtildeAvg_eq`,
  `IsFlecsCgdProcess.condExp_norm_gtildeAvg_sub_gAvg_sq_le`,
  `IsFlecsCgdProcess.condExp_norm_gtildeAvg_sq_le`,
  `IsFlecsCgdProcess.condExp_inner_grad_precond_gtildeAvg_eq`,
  `IsFlecsCgdProcess.condExp_h_next_eq`,
  `IsFlecsCgdProcess.condExp_norm_h_next_sub_sq_le_nonconvex`,
  `IsFlecsCgdProcess.condExp_norm_h_next_sub_sq_le_convex`,
  `IsFlecsCgdProcess.condExp_gAvg_eq`, `IsFlecsCgdProcess.condExp_inner_grad_precond_gAvg_eq`,
  `IsFlecsCgdProcess.condExp_norm_gAvg_sub_grad_sq_le`,
  `IsFlecsCgdProcess.condExp_norm_gAvg_sq_le`, `IsFlecsCgdProcess.condExp_norm_g_sub_vec_sq_le`.

## Formalization Notes

* In `main.tex` line 429 (Algorithm 4, Truncated Inverse Hessian Approximation), the displayed
  search direction omits the leading minus sign present in Lemma 8 (line 507), Algorithm 5
  (line 449), and the convergence proofs (lines 672, 830); `flecsSearchDirection` includes the
  descent sign `-` consistently across both rules.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2210_09626

/-! ### Private Matrix, Hilbert-Space, and Conditional-Expectation Helpers -/

private lemma smul_one_le_smul_one_of_le {n : Type*} [DecidableEq n] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma inner_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  have h1 := LinearMap.adjoint_inner_right A.toEuclideanLin u v
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq] at h1
  exact h1

private lemma aestronglyMeasurable_toEuclideanLin_apply {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {d : ℕ} {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hA : StronglyMeasurable[ℱ] A)
    (hv : AEStronglyMeasurable[ℱ] v P) :
    AEStronglyMeasurable[ℱ] (fun ω ↦ (A ω).toEuclideanLin (v ω)) P := by
  have hcomp : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun k ↦ ∑ j : Fin d, A ω k j * (v ω).ofLp j) := by
    ext ω k; simp [Matrix.mulVec, dotProduct]
  have hcont : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k ↦ ∑ j : Fin d, p.1 k j * p.2.ofLp j) := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
    fun_prop
  simpa [hcomp] using hcont.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hv)

private lemma integrable_inner_two_real {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

/-! ### 1. Algorithm 1 Rules and Deterministic Step Operations -/

section DeterministicSteps

variable {d m : ℕ}

/-- Hessian approximation update rule in Algorithm 1: Truncated L-SR1 or Direct rank-`m`. -/
inductive FlecsHessianRule where
  | truncatedLSR1 (ω_lsr1 : ℝ)
  | direct (β : ℕ → ℝ)

/-- Search-direction preconditioning rule in Algorithm 1: Truncated Inverse Hessian or FedSONIA. -/
inductive FlecsDirectionRule where
  | truncInvHessian
  | fedSonia (ρ : ℕ → ℝ)

/-- Worker reconstructed gradient estimate $\widetilde{g}_k^i = c_k^i + h_k^i$. -/
@[expose] def flecsWorkerGradEst (c h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := c + h

/-- Definitional unfolding of `flecsWorkerGradEst`. -/
theorem flecsWorkerGradEst_def (c h : EuclideanSpace ℝ (Fin d)) :
    flecsWorkerGradEst c h = c + h := rfl

/-- Evaluation of `flecsWorkerGradEst`. -/
@[simp, grind =]
theorem flecsWorkerGradEst_apply (c h : EuclideanSpace ℝ (Fin d)) :
    flecsWorkerGradEst c h = c + h := rfl

/-- Worker reconstructed sketched curvature matrix $\widetilde{Y}_k^i = C_k^i + B_k^i S_k$. -/
@[expose] def flecsWorkerHessEst (C : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  C + B * S

/-- Definitional unfolding of `flecsWorkerHessEst`. -/
theorem flecsWorkerHessEst_def (C : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) :
    flecsWorkerHessEst C B S = C + B * S := rfl

/-- Evaluation of `flecsWorkerHessEst`. -/
@[simp, grind =]
theorem flecsWorkerHessEst_apply (C : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) :
    flecsWorkerHessEst C B S = C + B * S := rfl

/-- Worker gradient-shift memory update $h_{k+1}^i = h_k^i + \gamma_k c_k^i$. -/
@[expose] def flecsWorkerMemoryUpdate (γ : ℝ) (h c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  h + γ • c

/-- Definitional unfolding of `flecsWorkerMemoryUpdate`. -/
theorem flecsWorkerMemoryUpdate_def (γ : ℝ) (h c : EuclideanSpace ℝ (Fin d)) :
    flecsWorkerMemoryUpdate γ h c = h + γ • c := rfl

/-- Evaluation of `flecsWorkerMemoryUpdate`. -/
@[simp, grind =]
theorem flecsWorkerMemoryUpdate_apply (γ : ℝ) (h c : EuclideanSpace ℝ (Fin d)) :
    flecsWorkerMemoryUpdate γ h c = h + γ • c := rfl

/-- Server empirical matrix average $\frac{1}{n} \sum_{i=1}^n M^i$. -/
@[expose] def flecsServerAvgMat {n r c : ℕ} (M : Fin n → Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin r) (Fin c) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, M i

/-- Definitional unfolding of `flecsServerAvgMat`. -/
theorem flecsServerAvgMat_def {n r c : ℕ} (M : Fin n → Matrix (Fin r) (Fin c) ℝ) :
    flecsServerAvgMat M = (n : ℝ)⁻¹ • ∑ i : Fin n, M i := rfl

/-- Evaluation of `flecsServerAvgMat`. -/
@[simp, grind =]
theorem flecsServerAvgMat_apply {n r c : ℕ} (M : Fin n → Matrix (Fin r) (Fin c) ℝ) :
    flecsServerAvgMat M = (n : ℝ)⁻¹ • ∑ i : Fin n, M i := rfl

/-- Server per-worker Hessian approximation update $B_{k+1}^i$ under `FlecsHessianRule`. -/
@[expose] def flecsHessianUpdate (rule : FlecsHessianRule) (k : ℕ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match rule with
  | .truncatedLSR1 ω_lsr1 => truncatedLSR1Update ω_lsr1 Y_tilde M B S
  | .direct β => directHessianUpdate (β k) Y_tilde M B

/-- Definitional unfolding of `flecsHessianUpdate`. -/
theorem flecsHessianUpdate_def (rule : FlecsHessianRule) (k : ℕ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) :
    flecsHessianUpdate rule k Y_tilde M B S = match rule with
      | .truncatedLSR1 ω_lsr1 => truncatedLSR1Update ω_lsr1 Y_tilde M B S
      | .direct β => directHessianUpdate (β k) Y_tilde M B := rfl

/-- Evaluation of `flecsHessianUpdate`. -/
@[simp, grind =]
theorem flecsHessianUpdate_apply (rule : FlecsHessianRule) (k : ℕ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m) ℝ) :
    flecsHessianUpdate rule k Y_tilde M B S = match rule with
      | .truncatedLSR1 ω_lsr1 => truncatedLSR1Update ω_lsr1 Y_tilde M B S
      | .direct β => directHessianUpdate (β k) Y_tilde M B := rfl

/-- `flecsHessianUpdate` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_flecsHessianUpdate (rule : FlecsHessianRule) (k : ℕ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) (S : Matrix (Fin d) (Fin m) ℝ) :
    (flecsHessianUpdate rule k Y_tilde M B S).IsHermitian := by
  cases rule with
  | truncatedLSR1 ω_lsr1 => exact isHermitian_truncatedLSR1Update ω_lsr1 Y_tilde M hB S
  | direct β => exact isHermitian_directHessianUpdate (β k) Y_tilde M hB

/-- Server preconditioning matrix $\mathcal{A}_k$ under `FlecsDirectionRule`. -/
@[expose] def flecsPreconditioner (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match dirRule with
  | .truncInvHessian => algApproxTruncOperator ω Ω B_next
  | .fedSonia ρ => fedSoniaOperator ω Ω (ρ k) Y_tilde M

/-- Definitional unfolding of `flecsPreconditioner`. -/
theorem flecsPreconditioner_def (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    flecsPreconditioner ω Ω dirRule k B_next Y_tilde M = match dirRule with
      | .truncInvHessian => algApproxTruncOperator ω Ω B_next
      | .fedSonia ρ => fedSoniaOperator ω Ω (ρ k) Y_tilde M := rfl

/-- Evaluation of `flecsPreconditioner`. -/
@[simp, grind =]
theorem flecsPreconditioner_apply (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    flecsPreconditioner ω Ω dirRule k B_next Y_tilde M = match dirRule with
      | .truncInvHessian => algApproxTruncOperator ω Ω B_next
      | .fedSonia ρ => fedSoniaOperator ω Ω (ρ k) Y_tilde M := rfl

/-- `flecsPreconditioner` is Hermitian for every `dirRule` and input matrices. -/
theorem isHermitian_flecsPreconditioner (ω Ω : ℝ) (dirRule : FlecsDirectionRule)
    (k : ℕ) (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (flecsPreconditioner ω Ω dirRule k B_next Y_tilde M).IsHermitian := by
  cases dirRule with
  | truncInvHessian => exact isHermitian_algApproxTruncOperator ω Ω B_next
  | fedSonia ρ => exact isHermitian_fedSoniaOperator ω Ω (ρ k) Y_tilde M

/-- Server search direction $p_k$ under `FlecsDirectionRule`. -/
@[expose] def flecsSearchDirection (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g_tilde : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  match dirRule with
  | .truncInvHessian => algApproxTruncDirection ω Ω B_next g_tilde
  | .fedSonia ρ => fedSoniaDirection ω Ω (ρ k) Y_tilde M g_tilde

/-- Definitional unfolding of `flecsSearchDirection`. -/
theorem flecsSearchDirection_def (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g_tilde : EuclideanSpace ℝ (Fin d)) :
    flecsSearchDirection ω Ω dirRule k B_next Y_tilde M g_tilde = match dirRule with
      | .truncInvHessian => algApproxTruncDirection ω Ω B_next g_tilde
      | .fedSonia ρ => fedSoniaDirection ω Ω (ρ k) Y_tilde M g_tilde := rfl

/-- Evaluation of `flecsSearchDirection`. -/
@[simp, grind =]
theorem flecsSearchDirection_apply (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g_tilde : EuclideanSpace ℝ (Fin d)) :
    flecsSearchDirection ω Ω dirRule k B_next Y_tilde M g_tilde = match dirRule with
      | .truncInvHessian => algApproxTruncDirection ω Ω B_next g_tilde
      | .fedSonia ρ => fedSoniaDirection ω Ω (ρ k) Y_tilde M g_tilde := rfl

/-- Server iterate update $w_{k+1} = w_k + \alpha_k p_k$. -/
@[expose] def flecsIterateUpdate (α : ℝ) (w p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w + α • p

/-- Definitional unfolding of `flecsIterateUpdate`. -/
theorem flecsIterateUpdate_def (α : ℝ) (w p : EuclideanSpace ℝ (Fin d)) :
    flecsIterateUpdate α w p = w + α • p := rfl

/-- Evaluation of `flecsIterateUpdate`. -/
@[simp, grind =]
theorem flecsIterateUpdate_apply (α : ℝ) (w p : EuclideanSpace ℝ (Fin d)) :
    flecsIterateUpdate α w p = w + α • p := rfl

/-- Search direction identity $p_k = -\mathcal{A}_k \widetilde{g}_k$ for both rules. -/
theorem flecsSearchDirection_eq_neg_mulVec (ω Ω : ℝ) (dirRule : FlecsDirectionRule)
    (k : ℕ) (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (g_tilde : EuclideanSpace ℝ (Fin d)) :
    flecsSearchDirection ω Ω dirRule k B_next Y_tilde M g_tilde =
      -(flecsPreconditioner ω Ω dirRule k B_next Y_tilde M).toEuclideanLin g_tilde := by
  cases dirRule with
  | truncInvHessian => exact algApproxTruncDirection_eq ω Ω B_next g_tilde
  | fedSonia ρ => exact fedSoniaDirection_eq ω Ω (ρ k) Y_tilde M g_tilde

/-- Preconditioned iterate update identity
$w_{k+1} = w_k - \alpha_k \mathcal{A}_k \widetilde{g}_k$. -/
theorem flecsIterateUpdate_eq_sub_precond (α ω Ω : ℝ) (dirRule : FlecsDirectionRule)
    (k : ℕ) (w : EuclideanSpace ℝ (Fin d)) (B_next : Matrix (Fin d) (Fin d) ℝ)
    (Y_tilde : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (g_tilde : EuclideanSpace ℝ (Fin d)) :
    flecsIterateUpdate α w (flecsSearchDirection ω Ω dirRule k B_next Y_tilde M g_tilde) =
      w - α • (flecsPreconditioner ω Ω dirRule k B_next Y_tilde M).toEuclideanLin g_tilde := by
  rw [flecsIterateUpdate_def, flecsSearchDirection_eq_neg_mulVec, smul_neg, sub_eq_add_neg]

/-- Parameter admissibility and uniform Loewner eigenvalue bounds `μ₁, μ₂` for
`flecsPreconditioner ω Ω dirRule`. -/
@[expose] def FlecsDirectionBounds (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (μ₁ μ₂ : ℝ) : Prop :=
  match dirRule with
  | .truncInvHessian => 0 < ω ∧ ω ≤ Ω ∧ μ₁ = Ω⁻¹ ∧ μ₂ = ω⁻¹
  | .fedSonia ρ =>
      ∃ ρ_min ρ_max : ℝ,
        0 < ω ∧ ω ≤ Ω ∧ 0 < ρ_min ∧ (∀ k : ℕ, ρ_min ≤ ρ k ∧ ρ k ≤ ρ_max) ∧
          μ₁ = min Ω⁻¹ ρ_min ∧ μ₂ = max ω⁻¹ ρ_max

/-- Definitional unfolding of `FlecsDirectionBounds`. -/
theorem flecsDirectionBounds_def (ω Ω : ℝ) (dirRule : FlecsDirectionRule) (μ₁ μ₂ : ℝ) :
    FlecsDirectionBounds ω Ω dirRule μ₁ μ₂ = (match dirRule with
      | .truncInvHessian => 0 < ω ∧ ω ≤ Ω ∧ μ₁ = Ω⁻¹ ∧ μ₂ = ω⁻¹
      | .fedSonia ρ =>
          ∃ ρ_min ρ_max : ℝ,
            0 < ω ∧ ω ≤ Ω ∧ 0 < ρ_min ∧ (∀ k : ℕ, ρ_min ≤ ρ k ∧ ρ k ≤ ρ_max) ∧
              μ₁ = min Ω⁻¹ ρ_min ∧ μ₂ = max ω⁻¹ ρ_max) := rfl

/-- Characterization of `FlecsDirectionBounds`. -/
@[grind =]
theorem flecsDirectionBounds_iff {ω Ω : ℝ} {dirRule : FlecsDirectionRule} {μ₁ μ₂ : ℝ} :
    FlecsDirectionBounds ω Ω dirRule μ₁ μ₂ ↔ (match dirRule with
      | .truncInvHessian => 0 < ω ∧ ω ≤ Ω ∧ μ₁ = Ω⁻¹ ∧ μ₂ = ω⁻¹
      | .fedSonia ρ =>
          ∃ ρ_min ρ_max : ℝ,
            0 < ω ∧ ω ≤ Ω ∧ 0 < ρ_min ∧ (∀ k : ℕ, ρ_min ≤ ρ k ∧ ρ k ≤ ρ_max) ∧
              μ₁ = min Ω⁻¹ ρ_min ∧ μ₂ = max ω⁻¹ ρ_max) := Iff.rfl

/-- Positivity and ordering `0 < μ₁ ∧ μ₁ ≤ μ₂` implied by `FlecsDirectionBounds`. -/
theorem FlecsDirectionBounds.pos_le {ω Ω : ℝ} {dirRule : FlecsDirectionRule} {μ₁ μ₂ : ℝ}
    (hbnd : FlecsDirectionBounds ω Ω dirRule μ₁ μ₂) : 0 < μ₁ ∧ μ₁ ≤ μ₂ := by
  cases dirRule with
  | truncInvHessian =>
    rcases hbnd with ⟨hω, hωΩ, rfl, rfl⟩
    exact ⟨inv_pos.mpr (lt_of_lt_of_le hω hωΩ), inv_anti₀ hω hωΩ⟩
  | fedSonia ρ =>
    rcases hbnd with ⟨ρ_min, ρ_max, hω, hωΩ, hρ_min, _, rfl, rfl⟩
    exact ⟨lt_min (inv_pos.mpr (lt_of_lt_of_le hω hωΩ)) hρ_min,
      (min_le_left _ _).trans ((inv_anti₀ hω hωΩ).trans (le_max_left _ _))⟩

/-- Uniform Loewner sandwich `μ₁ • 1 ≤ flecsPreconditioner ω Ω dirRule k ... ≤ μ₂ • 1` implied
by `FlecsDirectionBounds`. -/
theorem FlecsDirectionBounds.loewner_bounds {ω Ω : ℝ} {dirRule : FlecsDirectionRule} {μ₁ μ₂ : ℝ}
    (hbnd : FlecsDirectionBounds ω Ω dirRule μ₁ μ₂) (k : ℕ)
    (B_next : Matrix (Fin d) (Fin d) ℝ) (Y_tilde : Matrix (Fin d) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        flecsPreconditioner ω Ω dirRule k B_next Y_tilde M ∧
      flecsPreconditioner ω Ω dirRule k B_next Y_tilde M ≤
        μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  cases dirRule with
  | truncInvHessian =>
    rcases hbnd with ⟨hω, hωΩ, rfl, rfl⟩
    exact algApproxTruncOperator_loewner_bounds hω hωΩ B_next
  | fedSonia ρ =>
    rcases hbnd with ⟨ρ_min, ρ_max, hω, hωΩ, _, hρ, rfl, rfl⟩
    obtain ⟨hlo, hhi⟩ := fedSoniaOperator_loewner_bounds hω hωΩ (ρ k) Y_tilde M
    exact ⟨(smul_one_le_smul_one_of_le (min_le_min_left Ω⁻¹ (hρ k).1)).trans hlo,
      hhi.trans (smul_one_le_smul_one_of_le (max_le_max_left ω⁻¹ (hρ k).2))⟩

/-- Algebraic decomposition of the worker memory error $h_{k+1}^i - h_*^i$ around the convex
combination $(1 - \gamma_k)(h_k^i - h_*^i) + \gamma_k (g_k^i - h_*^i)$ plus the compression
perturbation $\gamma_k (c_k^i - (g_k^i - h_k^i))$. -/
theorem flecsWorkerMemoryUpdate_sub_eq_convex_comb (γ : ℝ)
    (h c g h_star : EuclideanSpace ℝ (Fin d)) :
    flecsWorkerMemoryUpdate γ h c - h_star =
      (1 - γ) • (h - h_star) + γ • (g - h_star) + γ • (c - (g - h)) := by
  rw [flecsWorkerMemoryUpdate_def, sub_smul, one_smul, smul_sub, smul_sub, smul_sub, smul_sub]
  abel

end DeterministicSteps

/-! ### 2. Filtered Stochastic FLECS-CGD Process (`IsFlecsCgdProcess`) -/

section ProcessDefinition

variable {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {n d m : ℕ}

/-- Trajectory-derived inner-product curvature matrix
$M_k^i(\omega) = S_k(\omega)^T Y_k^i(\omega)$. -/
@[expose] def flecsProcM (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (i : Fin n) (ω : Ω_prob) : Matrix (Fin m) (Fin m) ℝ :=
  (S k ω)ᵀ * Y k i ω

/-- Definitional unfolding of `flecsProcM`. -/
theorem flecsProcM_def (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcM S Y k i ω = (S k ω)ᵀ * Y k i ω := rfl

/-- Evaluation of `flecsProcM`. -/
@[simp, grind =]
theorem flecsProcM_apply (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcM S Y k i ω = (S k ω)ᵀ * Y k i ω := rfl

/-- Trajectory-derived worker Hessian-sketch estimate
$\widetilde{Y}_k^i(\omega) = C_k^i(\omega) + B_k^i(\omega) S_k(\omega)$. -/
@[expose] def flecsProcYtilde (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (i : Fin n) (ω : Ω_prob) : Matrix (Fin d) (Fin m) ℝ :=
  flecsWorkerHessEst (C k i ω) (B k i ω) (S k ω)

/-- Definitional unfolding of `flecsProcYtilde`. -/
theorem flecsProcYtilde_def (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcYtilde C B S k i ω = flecsWorkerHessEst (C k i ω) (B k i ω) (S k ω) := rfl

/-- Evaluation of `flecsProcYtilde`. -/
@[simp, grind =]
theorem flecsProcYtilde_apply (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcYtilde C B S k i ω = C k i ω + B k i ω * S k ω := rfl

/-- Trajectory-derived worker gradient estimate
$\widetilde{g}_k^i(\omega) = c_k^i(\omega) + h_k^i(\omega)$. -/
@[expose] def flecsProcGtilde (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin n) (ω : Ω_prob) : EuclideanSpace ℝ (Fin d) :=
  flecsWorkerGradEst (c k i ω) (h k i ω)

/-- Definitional unfolding of `flecsProcGtilde`. -/
theorem flecsProcGtilde_def (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcGtilde c h k i ω = flecsWorkerGradEst (c k i ω) (h k i ω) := rfl

/-- Evaluation of `flecsProcGtilde`. -/
@[simp, grind =]
theorem flecsProcGtilde_apply (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    flecsProcGtilde c h k i ω = c k i ω + h k i ω := rfl

/-- Trajectory-derived server gradient average
$\widetilde{g}_k(\omega) = \frac{1}{n} \sum_{i=1}^n (c_k^i(\omega) + h_k^i(\omega))$. -/
@[expose] def flecsProcGtildeAvg (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) : EuclideanSpace ℝ (Fin d) :=
  fedAvgGrad (fun i _ ↦ flecsWorkerGradEst (c k i ω) (h k i ω)) 0

/-- Definitional unfolding of `flecsProcGtildeAvg`. -/
theorem flecsProcGtildeAvg_def (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) :
    flecsProcGtildeAvg c h k ω =
      fedAvgGrad (fun i _ ↦ flecsWorkerGradEst (c k i ω) (h k i ω)) 0 := rfl

/-- Evaluation of `flecsProcGtildeAvg`. -/
@[simp, grind =]
theorem flecsProcGtildeAvg_apply (c h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) :
    flecsProcGtildeAvg c h k ω = (n : ℝ)⁻¹ • ∑ i : Fin n, (c k i ω + h k i ω) := rfl

/-- Trajectory-derived empirical stochastic gradient average
$g_k(\omega) = \frac{1}{n} \sum_{i=1}^n g_k^i(\omega)$. -/
@[expose] def flecsProcGAvg (g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) : EuclideanSpace ℝ (Fin d) :=
  fedAvgGrad (fun i _ ↦ g k i ω) 0

/-- Definitional unfolding of `flecsProcGAvg`. -/
theorem flecsProcGAvg_def (g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) :
    flecsProcGAvg g k ω = fedAvgGrad (fun i _ ↦ g k i ω) 0 := rfl

/-- Evaluation of `flecsProcGAvg`. -/
@[simp, grind =]
theorem flecsProcGAvg_apply (g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) :
    flecsProcGAvg g k ω = (n : ℝ)⁻¹ • ∑ i : Fin n, g k i ω := rfl

/-- Difference identity
$\widetilde{g}_k(\omega) - g_k(\omega) = \frac{1}{n} \sum_{i=1}^n (c_k^i(\omega) -
(g_k^i(\omega) - h_k^i(\omega)))$. -/
theorem flecsProcGtildeAvg_sub_gAvg (c h g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω_prob) :
    flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (c k i ω - (g k i ω - h k i ω)) := by
  simp only [flecsProcGtildeAvg_apply, flecsProcGAvg_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  abel

/-- Trajectory-derived server preconditioning matrix $\mathcal{A}_k(\omega)$ at iteration `k`. -/
@[expose] def flecsProcPrecond (ω_trunc Ω_trunc : ℝ) (dirRule : FlecsDirectionRule)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (k : ℕ) (ω : Ω_prob) : Matrix (Fin d) (Fin d) ℝ :=
  flecsPreconditioner ω_trunc Ω_trunc dirRule k
    (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))

/-- Definitional unfolding of `flecsProcPrecond`. -/
theorem flecsProcPrecond_def (ω_trunc Ω_trunc : ℝ) (dirRule : FlecsDirectionRule)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (ω : Ω_prob) :
    flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω =
      flecsPreconditioner ω_trunc Ω_trunc dirRule k
        (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω)) := rfl

/-- Evaluation of `flecsProcPrecond`. -/
theorem flecsProcPrecond_apply (ω_trunc Ω_trunc : ℝ) (dirRule : FlecsDirectionRule)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (ω : Ω_prob) :
    flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω =
      flecsPreconditioner ω_trunc Ω_trunc dirRule k
        (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω)) := rfl

/-- `flecsProcPrecond` is Hermitian at every iteration `k` and sample `ω`. -/
theorem isHermitian_flecsProcPrecond (ω_trunc Ω_trunc : ℝ) (dirRule : FlecsDirectionRule)
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ) (k : ℕ) (ω : Ω_prob) :
    (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).IsHermitian :=
  isHermitian_flecsPreconditioner ω_trunc Ω_trunc dirRule k _ _ _

/-- Filtered stochastic process realizing Algorithm 1 (`FLECS-CGD`) with nested σ-algebras
$\mathcal{F}_k \subseteq \mathcal{H}_k \subseteq \mathcal{G}_k \subseteq \mathcal{F}_{k+1}$. -/
@[expose] def IsFlecsCgdProcess (P : Measure Ω_prob) (ℱ ℋ 𝒢 : Filtration ℕ mΩ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (α γ : ℕ → ℝ) (ω_comp ω_trunc Ω_trunc : ℝ)
    (hessRule : FlecsHessianRule) (dirRule : FlecsDirectionRule)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : ℕ, ℱ k ≤ ℋ k ∧ ℋ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1)) ∧
    (∀ k : ℕ, StronglyMeasurable[ℱ k] (w k) ∧ MemLp (w k) 2 P) ∧
    (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (h k i) ∧ MemLp (h k i) 2 P) ∧
    (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (B k i)) ∧
    (∀ k : ℕ, StronglyMeasurable[ℱ k] (S k)) ∧
    (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℋ k] (Y k i) ∧ StronglyMeasurable[ℋ k] (C k i)) ∧
    (∀ k : ℕ, StronglyMeasurable[ℋ k] (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k)) ∧
    (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[𝒢 k] (g k i) ∧ MemLp (g k i) 2 P) ∧
    (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ (k + 1)] (c k i) ∧ MemLp (c k i) 2 P) ∧
    (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
      h (k + 1) i ω = flecsWorkerMemoryUpdate (γ k) (h k i ω) (c k i ω)) ∧
    (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
      B (k + 1) i ω = flecsHessianUpdate hessRule k (flecsProcYtilde C B S k i ω)
        (flecsProcM S Y k i ω) (B k i ω) (S k ω)) ∧
    (∀ k : ℕ, ∀ ω : Ω_prob,
      w (k + 1) ω = flecsIterateUpdate (α k) (w k ω)
        (flecsSearchDirection ω_trunc Ω_trunc dirRule k
          (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
          (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
          (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
          (flecsProcGtildeAvg c h k ω))) ∧
    (∀ k : ℕ, ∀ i : Fin n, P[g k i | ℋ k] =ᵐ[P] fun ω ↦ gradF i (w k ω)) ∧
    (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
      P[fun ω ↦ ⟪g k i ω - gradF i (w k ω), g k j ω - gradF j (w k ω)⟫_ℝ | ℋ k] =ᵐ[P] 0) ∧
    0 ≤ ω_comp ∧
    (∀ k : ℕ, ∀ i : Fin n, P[c k i | 𝒢 k] =ᵐ[P] fun ω ↦ g k i ω - h k i ω) ∧
    (∀ k : ℕ, ∀ i : Fin n,
      P[fun ω ↦ ‖c k i ω - (g k i ω - h k i ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
        fun ω ↦ ω_comp * ‖g k i ω - h k i ω‖ ^ 2) ∧
    (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
      P[fun ω ↦ ⟪c k i ω - (g k i ω - h k i ω), c k j ω - (g k j ω - h k j ω)⟫_ℝ | 𝒢 k]
        =ᵐ[P] 0)

/-- Definitional unfolding of `IsFlecsCgdProcess`. -/
theorem isFlecsCgdProcess_def (P : Measure Ω_prob) (ℱ ℋ 𝒢 : Filtration ℕ mΩ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ)
    (α γ : ℕ → ℝ) (ω_comp ω_trunc Ω_trunc : ℝ)
    (hessRule : FlecsHessianRule) (dirRule : FlecsDirectionRule)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsFlecsCgdProcess P ℱ ℋ 𝒢 w h B S g Y c C α γ ω_comp ω_trunc Ω_trunc hessRule dirRule gradF =
      ((∀ k : ℕ, ℱ k ≤ ℋ k ∧ ℋ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ k] (w k) ∧ MemLp (w k) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (h k i) ∧ MemLp (h k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (B k i)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ k] (S k)) ∧
        (∀ k : ℕ, ∀ i : Fin n,
          StronglyMeasurable[ℋ k] (Y k i) ∧ StronglyMeasurable[ℋ k] (C k i)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℋ k] (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k)) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[𝒢 k] (g k i) ∧ MemLp (g k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ (k + 1)] (c k i) ∧ MemLp (c k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
          h (k + 1) i ω = flecsWorkerMemoryUpdate (γ k) (h k i ω) (c k i ω)) ∧
        (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
          B (k + 1) i ω = flecsHessianUpdate hessRule k (flecsProcYtilde C B S k i ω)
            (flecsProcM S Y k i ω) (B k i ω) (S k ω)) ∧
        (∀ k : ℕ, ∀ ω : Ω_prob,
          w (k + 1) ω = flecsIterateUpdate (α k) (w k ω)
            (flecsSearchDirection ω_trunc Ω_trunc dirRule k
              (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
              (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
              (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
              (flecsProcGtildeAvg c h k ω))) ∧
        (∀ k : ℕ, ∀ i : Fin n, P[g k i | ℋ k] =ᵐ[P] fun ω ↦ gradF i (w k ω)) ∧
        (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
          P[fun ω ↦ ⟪g k i ω - gradF i (w k ω), g k j ω - gradF j (w k ω)⟫_ℝ | ℋ k] =ᵐ[P] 0) ∧
        0 ≤ ω_comp ∧
        (∀ k : ℕ, ∀ i : Fin n, P[c k i | 𝒢 k] =ᵐ[P] fun ω ↦ g k i ω - h k i ω) ∧
        (∀ k : ℕ, ∀ i : Fin n,
          P[fun ω ↦ ‖c k i ω - (g k i ω - h k i ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
            fun ω ↦ ω_comp * ‖g k i ω - h k i ω‖ ^ 2) ∧
        (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
          P[fun ω ↦ ⟪c k i ω - (g k i ω - h k i ω), c k j ω - (g k j ω - h k j ω)⟫_ℝ | 𝒢 k]
            =ᵐ[P] 0)) := rfl

/-- Characterization of `IsFlecsCgdProcess`. -/
@[grind =]
theorem isFlecsCgdProcess_iff {P : Measure Ω_prob} {ℱ ℋ 𝒢 : Filtration ℕ mΩ}
    {w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d)}
    {h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
    {g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
    {Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
    {c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
    {C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
    {α γ : ℕ → ℝ} {ω_comp ω_trunc Ω_trunc : ℝ}
    {hessRule : FlecsHessianRule} {dirRule : FlecsDirectionRule}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsFlecsCgdProcess P ℱ ℋ 𝒢 w h B S g Y c C α γ ω_comp ω_trunc Ω_trunc hessRule dirRule gradF ↔
      (∀ k : ℕ, ℱ k ≤ ℋ k ∧ ℋ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ k] (w k) ∧ MemLp (w k) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (h k i) ∧ MemLp (h k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ k] (B k i)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℱ k] (S k)) ∧
        (∀ k : ℕ, ∀ i : Fin n,
          StronglyMeasurable[ℋ k] (Y k i) ∧ StronglyMeasurable[ℋ k] (C k i)) ∧
        (∀ k : ℕ, StronglyMeasurable[ℋ k] (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k)) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[𝒢 k] (g k i) ∧ MemLp (g k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, StronglyMeasurable[ℱ (k + 1)] (c k i) ∧ MemLp (c k i) 2 P) ∧
        (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
          h (k + 1) i ω = flecsWorkerMemoryUpdate (γ k) (h k i ω) (c k i ω)) ∧
        (∀ k : ℕ, ∀ i : Fin n, ∀ ω : Ω_prob,
          B (k + 1) i ω = flecsHessianUpdate hessRule k (flecsProcYtilde C B S k i ω)
            (flecsProcM S Y k i ω) (B k i ω) (S k ω)) ∧
        (∀ k : ℕ, ∀ ω : Ω_prob,
          w (k + 1) ω = flecsIterateUpdate (α k) (w k ω)
            (flecsSearchDirection ω_trunc Ω_trunc dirRule k
              (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
              (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
              (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
              (flecsProcGtildeAvg c h k ω))) ∧
        (∀ k : ℕ, ∀ i : Fin n, P[g k i | ℋ k] =ᵐ[P] fun ω ↦ gradF i (w k ω)) ∧
        (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
          P[fun ω ↦ ⟪g k i ω - gradF i (w k ω), g k j ω - gradF j (w k ω)⟫_ℝ | ℋ k] =ᵐ[P] 0) ∧
        0 ≤ ω_comp ∧
        (∀ k : ℕ, ∀ i : Fin n, P[c k i | 𝒢 k] =ᵐ[P] fun ω ↦ g k i ω - h k i ω) ∧
        (∀ k : ℕ, ∀ i : Fin n,
          P[fun ω ↦ ‖c k i ω - (g k i ω - h k i ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
            fun ω ↦ ω_comp * ‖g k i ω - h k i ω‖ ^ 2) ∧
        (∀ k : ℕ, ∀ i j : Fin n, i ≠ j →
          P[fun ω ↦ ⟪c k i ω - (g k i ω - h k i ω), c k j ω - (g k j ω - h k j ω)⟫_ℝ | 𝒢 k]
            =ᵐ[P] 0) := Iff.rfl

end ProcessDefinition

/-! ### 3. Process Projections and One-Step Conditional Expectation Bounds -/

namespace IsFlecsCgdProcess

section ConditionalBounds

variable {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {n d m : ℕ}
  {P : Measure Ω_prob} {ℱ ℋ 𝒢 : Filtration ℕ mΩ}
  {w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {α γ : ℕ → ℝ} {ω_comp ω_trunc Ω_trunc : ℝ}
  {hessRule : FlecsHessianRule} {dirRule : FlecsDirectionRule}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

local notation "FlecsProc" =>
  IsFlecsCgdProcess P ℱ ℋ 𝒢 w h B S g Y c C α γ ω_comp ω_trunc Ω_trunc hessRule dirRule gradF

/-- Sub-σ-algebra inclusion $\mathcal{F}_k \le \mathcal{H}_k$. -/
theorem le_ℋ (hp : FlecsProc) (k : ℕ) : ℱ k ≤ ℋ k := (hp.1 k).1

/-- Sub-σ-algebra inclusion $\mathcal{H}_k \le \mathcal{G}_k$. -/
theorem ℋ_le_𝒢 (hp : FlecsProc) (k : ℕ) : ℋ k ≤ 𝒢 k := (hp.1 k).2.1

/-- Sub-σ-algebra inclusion $\mathcal{G}_k \le \mathcal{F}_{k+1}$. -/
theorem 𝒢_le_next (hp : FlecsProc) (k : ℕ) : 𝒢 k ≤ ℱ (k + 1) := (hp.1 k).2.2

/-- Strong measurability of $w_k$ with respect to $\mathcal{F}_k$. -/
theorem stronglyMeasurable_w (hp : FlecsProc) (k : ℕ) : StronglyMeasurable[ℱ k] (w k) :=
  (hp.2.1 k).1

/-- $L^2(P)$ membership of $w_k$. -/
theorem memLp_w (hp : FlecsProc) (k : ℕ) : MemLp (w k) 2 P := (hp.2.1 k).2

/-- Strong measurability of $h_k^i$ with respect to $\mathcal{F}_k$. -/
theorem stronglyMeasurable_h (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ k] (h k i) := (hp.2.2.1 k i).1

/-- $L^2(P)$ membership of $h_k^i$. -/
theorem memLp_h (hp : FlecsProc) (k : ℕ) (i : Fin n) : MemLp (h k i) 2 P := (hp.2.2.1 k i).2

/-- Strong measurability of $B_k^i$ with respect to $\mathcal{F}_k$. -/
theorem stronglyMeasurable_B (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ k] (B k i) := hp.2.2.2.1 k i

/-- Strong measurability of $S_k$ with respect to $\mathcal{F}_k$. -/
theorem stronglyMeasurable_S (hp : FlecsProc) (k : ℕ) : StronglyMeasurable[ℱ k] (S k) :=
  hp.2.2.2.2.1 k

/-- Strong measurability of $Y_k^i$ with respect to $\mathcal{H}_k$. -/
theorem stronglyMeasurable_Y (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℋ k] (Y k i) := (hp.2.2.2.2.2.1 k i).1

/-- Strong measurability of $C_k^i$ with respect to $\mathcal{H}_k$. -/
theorem stronglyMeasurable_C (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℋ k] (C k i) := (hp.2.2.2.2.2.1 k i).2

/-- Strong measurability of $\mathcal{A}_k$ with respect to $\mathcal{H}_k$. -/
theorem stronglyMeasurable_precond (hp : FlecsProc) (k : ℕ) :
    StronglyMeasurable[ℋ k] (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k) :=
  hp.2.2.2.2.2.2.1 k

/-- Strong measurability of $g_k^i$ with respect to $\mathcal{G}_k$. -/
theorem stronglyMeasurable_g (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[𝒢 k] (g k i) := (hp.2.2.2.2.2.2.2.1 k i).1

/-- $L^2(P)$ membership of $g_k^i$. -/
theorem memLp_g (hp : FlecsProc) (k : ℕ) (i : Fin n) : MemLp (g k i) 2 P :=
  (hp.2.2.2.2.2.2.2.1 k i).2

/-- Strong measurability of $c_k^i$ with respect to $\mathcal{F}_{k+1}$. -/
theorem stronglyMeasurable_c (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ (k + 1)] (c k i) := (hp.2.2.2.2.2.2.2.2.1 k i).1

/-- $L^2(P)$ membership of $c_k^i$. -/
theorem memLp_c (hp : FlecsProc) (k : ℕ) (i : Fin n) : MemLp (c k i) 2 P :=
  (hp.2.2.2.2.2.2.2.2.1 k i).2

/-- Pointwise worker memory update $h_{k+1}^i(\omega) = h_k^i(\omega) + \gamma_k c_k^i(\omega)$. -/
theorem h_succ (hp : FlecsProc) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    h (k + 1) i ω = flecsWorkerMemoryUpdate (γ k) (h k i ω) (c k i ω) :=
  hp.2.2.2.2.2.2.2.2.2.1 k i ω

/-- Pointwise Hessian approximation update for $B_{k+1}^i(\omega)$. -/
theorem B_succ (hp : FlecsProc) (k : ℕ) (i : Fin n) (ω : Ω_prob) :
    B (k + 1) i ω = flecsHessianUpdate hessRule k (flecsProcYtilde C B S k i ω)
      (flecsProcM S Y k i ω) (B k i ω) (S k ω) :=
  hp.2.2.2.2.2.2.2.2.2.2.1 k i ω

/-- Pointwise iterate update for $w_{k+1}(\omega)$. -/
theorem w_succ (hp : FlecsProc) (k : ℕ) (ω : Ω_prob) :
    w (k + 1) ω = flecsIterateUpdate (α k) (w k ω)
      (flecsSearchDirection ω_trunc Ω_trunc dirRule k
        (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
        (flecsProcGtildeAvg c h k ω)) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1 k ω

/-- Preconditioned iterate update identity
$w_{k+1}(\omega) = w_k(\omega) - \alpha_k \mathcal{A}_k(\omega) \widetilde{g}_k(\omega)$. -/
theorem w_succ_eq_sub_precond (hp : FlecsProc) (k : ℕ) (ω : Ω_prob) :
    w (k + 1) ω = w k ω -
      α k • (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω) := by
  rw [hp.w_succ k ω, flecsIterateUpdate_eq_sub_precond, flecsProcPrecond_def]

/-- Conditional unbiasedness of $g_k^i$ given $\mathcal{H}_k$. -/
theorem condExp_g_eq (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    P[g k i | ℋ k] =ᵐ[P] fun ω ↦ gradF i (w k ω) :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1 k i

/-- Conditional pairwise orthogonality of stochastic gradient errors given $\mathcal{H}_k$. -/
theorem condExp_g_inner_ortho (hp : FlecsProc) (k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P[fun ω ↦ ⟪g k i ω - gradF i (w k ω), g k j ω - gradF j (w k ω)⟫_ℝ | ℋ k] =ᵐ[P] 0 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i j hij

/-- Nonnegativity of $\omega_{\mathrm{comp}}$. -/
theorem omega_comp_nonneg (hp : FlecsProc) : 0 ≤ ω_comp :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Conditional unbiasedness of $c_k^i$ given $\mathcal{G}_k$. -/
theorem condExp_c_eq (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    P[c k i | 𝒢 k] =ᵐ[P] fun ω ↦ g k i ω - h k i ω :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i

/-- Conditional relative variance bound for $c_k^i$ given $\mathcal{G}_k$. -/
theorem condExp_norm_c_sub_sq_le (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    P[fun ω ↦ ‖c k i ω - (g k i ω - h k i ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
      fun ω ↦ ω_comp * ‖g k i ω - h k i ω‖ ^ 2 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i

/-- Conditional pairwise orthogonality of gradient compression errors given $\mathcal{G}_k$. -/
theorem condExp_c_inner_ortho (hp : FlecsProc) (k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P[fun ω ↦ ⟪c k i ω - (g k i ω - h k i ω), c k j ω - (g k j ω - h k j ω)⟫_ℝ | 𝒢 k]
      =ᵐ[P] 0 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k i j hij

/-- Almost-everywhere $\mathcal{H}_k$-measurability of $\omega \mapsto \nabla f_i(w_k(\omega))$. -/
theorem aestronglyMeasurable_gradF_w (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    AEStronglyMeasurable[ℋ k] (fun ω ↦ gradF i (w k ω)) P :=
  ⟨P[g k i | ℋ k], stronglyMeasurable_condExp, (hp.condExp_g_eq k i).symm⟩

/-- $L^2(P)$ membership of $\omega \mapsto \nabla f_i(w_k(\omega))$. -/
theorem memLp_gradF_w (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ gradF i (w k ω)) 2 P :=
  ((hp.memLp_g k i).condExp one_le_two).ae_eq (hp.condExp_g_eq k i)

/-- Almost-everywhere $\mathcal{H}_k$-measurability of $\omega \mapsto \nabla F(w_k(\omega))$. -/
theorem aestronglyMeasurable_fedAvgGrad_w (hp : FlecsProc) (k : ℕ) :
    AEStronglyMeasurable[ℋ k] (fun ω ↦ fedAvgGrad gradF (w k ω)) P := by
  have hsum : ∀ s : Finset (Fin n),
      AEStronglyMeasurable[ℋ k] (fun ω ↦ ∑ i ∈ s, gradF i (w k ω)) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hp.aestronglyMeasurable_gradF_w k i).add ih
  have heq : (fun ω ↦ fedAvgGrad gradF (w k ω)) =
      (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, gradF i (w k ω) := by
    ext ω; simp [fedAvgGrad_apply]
  rw [heq]
  exact (hsum Finset.univ).const_smul (n : ℝ)⁻¹

/-- $L^2(P)$ membership of $\omega \mapsto \nabla F(w_k(\omega))$. -/
theorem memLp_fedAvgGrad_w (hp : FlecsProc) (k : ℕ) :
    MemLp (fun ω ↦ fedAvgGrad gradF (w k ω)) 2 P := by
  have heq : (fun ω ↦ fedAvgGrad gradF (w k ω)) =
      (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, gradF i (w k ω) := by ext ω; simp [fedAvgGrad_apply]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hp.memLp_gradF_w k i).const_smul (n : ℝ)⁻¹

/-- Almost-everywhere $\mathcal{G}_k$-measurability of $g_k$. -/
theorem aestronglyMeasurable_gAvg (hp : FlecsProc) (k : ℕ) :
    AEStronglyMeasurable[𝒢 k] (flecsProcGAvg g k) P := by
  have hsum : ∀ s : Finset (Fin n),
      AEStronglyMeasurable[𝒢 k] (fun ω ↦ ∑ i ∈ s, g k i ω) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hp.stronglyMeasurable_g k i).aestronglyMeasurable.add ih
  have heq : flecsProcGAvg g k = (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, g k i ω := by
    ext ω; simp [flecsProcGAvg_apply]
  rw [heq]
  exact (hsum Finset.univ).const_smul (n : ℝ)⁻¹

/-- $L^2(P)$ membership of $\widetilde{g}_k$. -/
theorem memLp_gtildeAvg (hp : FlecsProc) (k : ℕ) : MemLp (flecsProcGtildeAvg c h k) 2 P := by
  have heq : flecsProcGtildeAvg c h k = (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, (c k i ω + h k i ω) := by
    ext ω; simp [flecsProcGtildeAvg_apply]
  rw [heq]
  exact (memLp_finsetSum Finset.univ
    fun i _ ↦ (hp.memLp_c k i).add (hp.memLp_h k i)).const_smul (n : ℝ)⁻¹

/-- $L^2(P)$ membership of $g_k$. -/
theorem memLp_gAvg (hp : FlecsProc) (k : ℕ) : MemLp (flecsProcGAvg g k) 2 P := by
  have heq : flecsProcGAvg g k = (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, g k i ω := by
    ext ω; simp [flecsProcGAvg_apply]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hp.memLp_g k i).const_smul (n : ℝ)⁻¹

private lemma condExp_avg_eq [IsFiniteMeasure P] {ℱ' : MeasurableSpace Ω_prob}
    (X Y_vec : Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (hX_mem : ∀ i, MemLp (X i) 2 P) (hXY : ∀ i, P[X i | ℱ'] =ᵐ[P] Y_vec i) :
    P[(n : ℝ)⁻¹ • ∑ i : Fin n, X i | ℱ'] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Y_vec i ω := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, P[X i | ℱ'] ω = Y_vec i ω := ae_all_iff.mpr hXY
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) (n : ℝ)⁻¹ (∑ i : Fin n, X i) ℱ'
  have hsum := condExp_finsetSum (s := Finset.univ) (f := X)
    (fun i _ ↦ (hX_mem i).integrable one_le_two) ℱ'
  filter_upwards [hsmul, hsum, hall] with ω hs hsu ha
  rw [hs, Pi.smul_apply, hsu, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ ha i]

/-- Conditional unbiasedness $\mathbb{E}[\widetilde{g}_k \mid \mathcal{G}_k] = g_k$. -/
theorem condExp_gtildeAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) :
    P[flecsProcGtildeAvg c h k | 𝒢 k] =ᵐ[P] flecsProcGAvg g k := by
  have h_eq : flecsProcGtildeAvg c h k = (n : ℝ)⁻¹ • ∑ i : Fin n, (c k i + h k i) := by
    ext ω; simp [flecsProcGtildeAvg_apply]
  rw [h_eq]
  refine (condExp_avg_eq (fun i ↦ c k i + h k i) (fun i ↦ g k i)
    (fun i ↦ (hp.memLp_c k i).add (hp.memLp_h k i)) fun i ↦ ?_).trans
    (ae_of_all _ fun ω ↦ by simp [flecsProcGAvg_apply])
  have hadd := condExp_add ((hp.memLp_c k i).integrable one_le_two)
    ((hp.memLp_h k i).integrable one_le_two) (𝒢 k)
  have hh_cond : P[h k i | 𝒢 k] = h k i := condExp_of_stronglyMeasurable (𝒢.le k)
    ((hp.stronglyMeasurable_h k i).mono ((hp.le_ℋ k).trans (hp.ℋ_le_𝒢 k)))
    ((hp.memLp_h k i).integrable one_le_two)
  filter_upwards [hadd, hp.condExp_c_eq k i] with ω ha hc
  rw [ha, Pi.add_apply, hc, hh_cond, sub_add_cancel]

/-- Conditional variance bound
$\mathbb{E}[\|\widetilde{g}_k - g_k\|^2 \mid \mathcal{G}_k] \le
\frac{\omega_{\mathrm{comp}}}{n^2} \sum_{i=1}^n \|g_k^i - h_k^i\|^2$. -/
theorem condExp_norm_gtildeAvg_sub_gAvg_sq_le (hp : FlecsProc) (k : ℕ) :
    P[fun ω ↦ ‖flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
      fun ω ↦ (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2 := by
  have hdiff : (fun ω ↦ ‖flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω‖ ^ 2) =
      fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (c k i ω - (g k i ω - h k i ω))‖ ^ 2 := by
    ext ω; rw [flecsProcGtildeAvg_sub_gAvg]
  have hortho := condExp_norm_avg_sub_sq_of_pairwise_ortho P (𝒢 k) (c k)
    (fun i ω ↦ g k i ω - h k i ω)
    (fun i ↦ (hp.memLp_c k i).sub ((hp.memLp_g k i).sub (hp.memLp_h k i)))
    (fun i j hij ↦ hp.condExp_c_inner_ortho k hij)
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n,
      P[fun ω' ↦ ‖c k i ω' - (g k i ω' - h k i ω')‖ ^ 2 | 𝒢 k] ω ≤
        ω_comp * ‖g k i ω - h k i ω‖ ^ 2 :=
    ae_all_iff.mpr (fun i ↦ hp.condExp_norm_c_sub_sq_le k i)
  rw [hdiff]
  filter_upwards [hortho, hall] with ω ho ha
  rw [ho]
  calc
    ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, P[fun ω' ↦ ‖c k i ω' - (g k i ω' - h k i ω')‖ ^ 2 | 𝒢 k] ω
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω_comp * ‖g k i ω - h k i ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ha i) (inv_nonneg.2 (sq_nonneg _))
    _ = (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2 := by
        rw [← Finset.mul_sum, div_eq_mul_inv]; ring

private lemma condExp_norm_sq_le_of_mean_var [IsProbabilityMeasure P]
    {ℱ' : MeasurableSpace Ω_prob} (hℱ'_le : ℱ' ≤ mΩ)
    {X Y_vec : Ω_prob → EuclideanSpace ℝ (Fin d)} {B_var : Ω_prob → ℝ}
    (hX_mem : MemLp X 2 P) (hXY : P[X | ℱ'] =ᵐ[P] Y_vec)
    (hvar : P[fun ω' ↦ ‖X ω' - Y_vec ω'‖ ^ 2 | ℱ'] ≤ᵐ[P] B_var) :
    P[fun ω ↦ ‖X ω‖ ^ 2 | ℱ'] ≤ᵐ[P] fun ω ↦ ‖Y_vec ω‖ ^ 2 + B_var ω := by
  have hdecomp := condExp_norm_sub_sq_eq hℱ'_le P hX_mem (memLp_const 0) aestronglyMeasurable_const
  have hcongr : P[fun ω' ↦ ‖X ω' - P[X | ℱ'] ω'‖ ^ 2 | ℱ'] =ᵐ[P]
      P[fun ω' ↦ ‖X ω' - Y_vec ω'‖ ^ 2 | ℱ'] :=
    condExp_congr_ae (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])
  filter_upwards [hdecomp, hcongr, hXY, hvar] with ω hd hc hm hv
  simp only [sub_zero] at hd
  rw [hd, hc, hm]
  linarith

/-- Conditional second-moment bound for $\widetilde{g}_k$ given $\mathcal{G}_k$:
$\mathbb{E}[\|\widetilde{g}_k\|^2 \mid \mathcal{G}_k] \le
\|g_k\|^2 + \frac{\omega_{\mathrm{comp}}}{n^2} \sum_{i=1}^n \|g_k^i - h_k^i\|^2$. -/
theorem condExp_norm_gtildeAvg_sq_le [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) :
    P[fun ω ↦ ‖flecsProcGtildeAvg c h k ω‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
      fun ω ↦ ‖flecsProcGAvg g k ω‖ ^ 2 +
        (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2 :=
  condExp_norm_sq_le_of_mean_var (𝒢.le k) (hp.memLp_gtildeAvg k)
    (hp.condExp_gtildeAvg_eq k) (hp.condExp_norm_gtildeAvg_sub_gAvg_sq_le k)

private lemma condExp_inner_grad_precond_pullOut
    {ℱ' : MeasurableSpace Ω_prob} (P : @Measure Ω_prob mΩ) [IsProbabilityMeasure P]
    (hℱ'_le : ℱ' ≤ mΩ)
    {A : Ω_prob → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ ω, (A ω).IsHermitian)
    (hA_meas : StronglyMeasurable[ℱ'] A) (μ₂ : ℝ)
    (hA_bound : ∀ ω v, ‖(A ω).toEuclideanLin v‖ ≤ μ₂ * ‖v‖)
    {gradW X Y_vec : Ω_prob → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : AEStronglyMeasurable[ℱ'] gradW P) (hgrad_mem : MemLp gradW 2 P)
    (hX_mem : MemLp X 2 P) (hXY : P[X | ℱ'] =ᵐ[P] Y_vec) :
    P[fun ω ↦ ⟪gradW ω, (A ω).toEuclideanLin (X ω)⟫_ℝ | ℱ'] =ᵐ[P]
      fun ω ↦ ⟪gradW ω, (A ω).toEuclideanLin (Y_vec ω)⟫_ℝ := by
  let U : Ω_prob → EuclideanSpace ℝ (Fin d) := fun ω ↦ (A ω).toEuclideanLin (gradW ω)
  have hsymm : ∀ (ω : Ω_prob) (v : EuclideanSpace ℝ (Fin d)),
      ⟪gradW ω, (A ω).toEuclideanLin v⟫_ℝ = ⟪U ω, v⟫_ℝ :=
    fun ω v ↦ inner_toEuclideanLin_symm (hA_herm ω) (gradW ω) v
  have hU_meas : AEStronglyMeasurable[ℱ'] U P :=
    aestronglyMeasurable_toEuclideanLin_apply (ℱ := ℱ') hA_meas hgrad_meas
  have hU_mem : MemLp U 2 P :=
    (hgrad_mem.norm.const_mul μ₂).mono' (hU_meas.mono hℱ'_le)
      (ae_of_all _ fun ω ↦ hA_bound ω (gradW ω))
  have hint_in : Integrable (fun ω ↦ (innerSL ℝ) (U ω) (X ω)) P :=
    (@integrable_inner_two_real _ _ mΩ _ _ P U X hU_mem hX_mem).congr
      (ae_of_all _ fun ω ↦ (innerSL_apply_apply ℝ (U ω) (X ω)).symm)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := ℱ') (mΩ := mΩ) (μ := P)
    (innerSL ℝ) hU_meas hint_in (hX_mem.integrable one_le_two)
  have heq_in : (fun ω ↦ ⟪gradW ω, (A ω).toEuclideanLin (X ω)⟫_ℝ) =
      fun ω ↦ (innerSL ℝ) (U ω) (X ω) := by
    ext ω; rw [hsymm ω (X ω), innerSL_apply_apply ℝ]
  rw [heq_in]
  filter_upwards [hpull, hXY] with ω hp1 hm
  rw [hp1, hm, innerSL_apply_apply ℝ, ← hsymm ω (Y_vec ω)]

/-- Conditional inner-product pull-out given $\mathcal{G}_k$:
$\mathbb{E}[\langle \nabla F(w_k), \mathcal{A}_k \widetilde{g}_k \rangle \mid \mathcal{G}_k] =
\langle \nabla F(w_k), \mathcal{A}_k g_k \rangle$. -/
theorem condExp_inner_grad_precond_gtildeAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc)
    {μ₁ μ₂ : ℝ} (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂) (k : ℕ) :
    P[fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω)⟫_ℝ | 𝒢 k] =ᵐ[P]
    fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGAvg g k ω)⟫_ℝ := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  refine condExp_inner_grad_precond_pullOut P (𝒢.le k)
    (isHermitian_flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k)
    ((hp.stronglyMeasurable_precond k).mono (hp.ℋ_le_𝒢 k)) μ₂ (fun ω v ↦ ?_)
    ((hp.aestronglyMeasurable_fedAvgGrad_w k).mono (hp.ℋ_le_𝒢 k))
    (hp.memLp_fedAvgGrad_w k) (hp.memLp_gtildeAvg k) (hp.condExp_gtildeAvg_eq k)
  obtain ⟨hlo, hhi⟩ := hbnd.loewner_bounds k
    (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
  exact norm_toEuclideanLin_le_of_le_smul_one hμ₁_pos.le hμ₁₂ hlo hhi v

/-- Conditional expectation of the next gradient-shift memory state $h_{k+1}^i$ given
$\mathcal{G}_k$: $\mathbb{E}[h_{k+1}^i \mid \mathcal{G}_k] = (1 - \gamma_k) h_k^i + \gamma_k g_k^i$.
-/
theorem condExp_h_next_eq [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    P[h (k + 1) i | 𝒢 k] =ᵐ[P] fun ω ↦ (1 - γ k) • h k i ω + γ k • g k i ω := by
  have heq : h (k + 1) i = h k i + γ k • c k i := by ext ω : 1; exact hp.h_succ k i ω
  have hh_cond : P[h k i | 𝒢 k] = h k i := condExp_of_stronglyMeasurable (𝒢.le k)
    ((hp.stronglyMeasurable_h k i).mono ((hp.le_ℋ k).trans (hp.ℋ_le_𝒢 k)))
    ((hp.memLp_h k i).integrable one_le_two)
  have hadd := condExp_add ((hp.memLp_h k i).integrable one_le_two)
    (((hp.memLp_c k i).const_smul (γ k)).integrable one_le_two) (𝒢 k)
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) (γ k) (c k i) (𝒢 k)
  rw [heq]
  filter_upwards [hadd, hsmul, hp.condExp_c_eq k i] with ω ha hs hc
  rw [ha, Pi.add_apply, hh_cond, hs, Pi.smul_apply, hc, sub_smul, one_smul, smul_sub]
  abel

/-- One-step conditional memory error bound (general / nonconvex step-size form):
$\mathbb{E}[\|h_{k+1}^i - h_*^i\|^2 \mid \mathcal{G}_k] \le
(1 - \gamma_k)\|h_k^i - h_*^i\|^2 + \gamma_k \|g_k^i - h_*^i\|^2 +
(\gamma_k^2 \omega_{\mathrm{comp}} - \gamma_k(1 - \gamma_k)) \|g_k^i - h_k^i\|^2$. -/
theorem condExp_norm_h_next_sub_sq_le_nonconvex [IsProbabilityMeasure P] (hp : FlecsProc)
    (k : ℕ) (i : Fin n) (h_star : Fin n → EuclideanSpace ℝ (Fin d)) :
    P[fun ω ↦ ‖h (k + 1) i ω - h_star i‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
      fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2 +
        ((γ k) ^ 2 * ω_comp - γ k * (1 - γ k)) * ‖g k i ω - h k i ω‖ ^ 2 := by
  let X : Ω_prob → EuclideanSpace ℝ (Fin d) := fun ω ↦ h (k + 1) i ω - h_star i
  have hdecomp := condExp_norm_sub_sq_eq (𝒢.le k) P
    ((hp.memLp_h (k + 1) i).sub (memLp_const (h_star i)))
    (memLp_const 0) aestronglyMeasurable_const
  have hmean_sub : P[X | 𝒢 k] =ᵐ[P]
      fun ω ↦ (1 - γ k) • (h k i ω - h_star i) + γ k • (g k i ω - h_star i) := by
    have hsub := condExp_sub ((hp.memLp_h (k + 1) i).integrable one_le_two)
      (integrable_const (h_star i)) (𝒢 k)
    have hconst : P[fun _ : Ω_prob ↦ h_star i | 𝒢 k] = fun _ ↦ h_star i :=
      condExp_const (𝒢.le k) (h_star i)
    filter_upwards [hsub, hp.condExp_h_next_eq k i] with ω hs hm
    change P[h (k + 1) i - fun _ ↦ h_star i | 𝒢 k] ω = _
    rw [hs, Pi.sub_apply, hm, hconst]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hdiff_id : (fun ω' ↦ X ω' - P[X | 𝒢 k] ω') =ᵐ[P]
      (γ k) • (fun ω' ↦ c k i ω' - (g k i ω' - h k i ω')) := by
    filter_upwards [hmean_sub] with ω' hm'
    simp only [X, Pi.smul_apply, hm']
    rw [hp.h_succ k i ω', flecsWorkerMemoryUpdate_sub_eq_convex_comb (γ k) _ _ (g k i ω')]
    abel
  have hvar_congr : P[fun ω' ↦ ‖X ω' - P[X | 𝒢 k] ω'‖ ^ 2 | 𝒢 k] =ᵐ[P]
      P[(γ k) ^ 2 • (fun ω' ↦ ‖c k i ω' - (g k i ω' - h k i ω')‖ ^ 2) | 𝒢 k] := by
    refine condExp_congr_ae ?_
    filter_upwards [hdiff_id] with ω' hd'
    rw [hd', Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) ((γ k) ^ 2)
    (fun ω' ↦ ‖c k i ω' - (g k i ω' - h k i ω')‖ ^ 2) (𝒢 k)
  filter_upwards [hdecomp, hvar_congr, hsmul, hmean_sub, hp.condExp_norm_c_sub_sq_le k i]
    with ω hd hv hs hm hc
  change P[fun ω' ↦ ‖X ω' - 0‖ ^ 2 | 𝒢 k] ω =
    P[fun ω' ↦ ‖X ω' - P[X | 𝒢 k] ω'‖ ^ 2 | 𝒢 k] ω + ‖P[X | 𝒢 k] ω - 0‖ ^ 2 at hd
  simp only [sub_zero] at hd
  have hcomb : ‖(1 - γ k) • (h k i ω - h_star i) + γ k • (g k i ω - h_star i)‖ ^ 2 =
      (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2 -
        γ k * (1 - γ k) * ‖g k i ω - h k i ω‖ ^ 2 := by
    rw [add_comm, norm_convex_comb_sq (γ k) (g k i ω - h_star i) (h k i ω - h_star i),
      sub_sub_sub_cancel_right]
    ring
  rw [hd, hv, hs, Pi.smul_apply, smul_eq_mul, hm, hcomb]
  have hmul_le : (γ k) ^ 2 * P[fun ω' ↦ ‖c k i ω' - (g k i ω' - h k i ω')‖ ^ 2 | 𝒢 k] ω ≤
      (γ k) ^ 2 * (ω_comp * ‖g k i ω - h k i ω‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  linarith

/-- One-step conditional memory error bound under `0 ≤ γ k` and `γ k * (ω_comp + 1) ≤ 1`:
$\mathbb{E}[\|h_{k+1}^i - h_*^i\|^2 \mid \mathcal{G}_k] \le
(1 - \gamma_k)\|h_k^i - h_*^i\|^2 + \gamma_k \|g_k^i - h_*^i\|^2$. -/
theorem condExp_norm_h_next_sub_sq_le_convex [IsProbabilityMeasure P] (hp : FlecsProc)
    (k : ℕ) (i : Fin n) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (hγ0 : 0 ≤ γ k) (hγ1 : γ k * (ω_comp + 1) ≤ 1) :
    P[fun ω ↦ ‖h (k + 1) i ω - h_star i‖ ^ 2 | 𝒢 k] ≤ᵐ[P]
      fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2 := by
  have hcoeff : (γ k) ^ 2 * ω_comp - γ k * (1 - γ k) ≤ 0 := by
    have hfac : (γ k) ^ 2 * ω_comp - γ k * (1 - γ k) = γ k * (γ k * (ω_comp + 1) - 1) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hγ0 (sub_nonpos.mpr hγ1)
  filter_upwards [hp.condExp_norm_h_next_sub_sq_le_nonconvex k i h_star] with ω hω
  have hdrop : ((γ k) ^ 2 * ω_comp - γ k * (1 - γ k)) * ‖g k i ω - h k i ω‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
  linarith

/-- Conditional unbiasedness $\mathbb{E}[g_k \mid \mathcal{H}_k] = \nabla F(w_k)$. -/
theorem condExp_gAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) :
    P[flecsProcGAvg g k | ℋ k] =ᵐ[P] fun ω ↦ fedAvgGrad gradF (w k ω) := by
  have h_eq : flecsProcGAvg g k = (n : ℝ)⁻¹ • ∑ i : Fin n, g k i := by
    ext ω; simp [flecsProcGAvg_apply]
  rw [h_eq]
  exact (condExp_avg_eq (g k) (fun i ω ↦ gradF i (w k ω)) (hp.memLp_g k)
    (hp.condExp_g_eq k)).trans (ae_of_all _ fun ω ↦ by simp [fedAvgGrad_apply])

/-- Conditional inner-product pull-out given $\mathcal{H}_k$:
$\mathbb{E}[\langle \nabla F(w_k), \mathcal{A}_k g_k \rangle \mid \mathcal{H}_k] =
\langle \nabla F(w_k), \mathcal{A}_k \nabla F(w_k) \rangle$. -/
theorem condExp_inner_grad_precond_gAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc)
    {μ₁ μ₂ : ℝ} (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂) (k : ℕ) :
    P[fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGAvg g k ω)⟫_ℝ | ℋ k] =ᵐ[P]
    fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (fedAvgGrad gradF (w k ω))⟫_ℝ := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  refine condExp_inner_grad_precond_pullOut P (ℋ.le k)
    (isHermitian_flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k)
    (hp.stronglyMeasurable_precond k) μ₂ (fun ω v ↦ ?_)
    (hp.aestronglyMeasurable_fedAvgGrad_w k)
    (hp.memLp_fedAvgGrad_w k) (hp.memLp_gAvg k) (hp.condExp_gAvg_eq k)
  obtain ⟨hlo, hhi⟩ := hbnd.loewner_bounds k
    (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
    (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
  exact norm_toEuclideanLin_le_of_le_smul_one hμ₁_pos.le hμ₁₂ hlo hhi v

/-- Conditional variance bound for $g_k$ given $\mathcal{H}_k$:
$\mathbb{E}[\|g_k - \nabla F(w_k)\|^2 \mid \mathcal{H}_k] \le \frac{\sigma^2}{n}$. -/
theorem condExp_norm_gAvg_sub_grad_sq_le (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    P[fun ω ↦ ‖flecsProcGAvg g k ω - fedAvgGrad gradF (w k ω)‖ ^ 2 | ℋ k] ≤ᵐ[P]
      fun _ ↦ avgVarBound σ / (n : ℝ) := by
  have hdiff : (fun ω ↦ ‖flecsProcGAvg g k ω - fedAvgGrad gradF (w k ω)‖ ^ 2) =
      fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g k i ω - gradF i (w k ω))‖ ^ 2 := by
    ext ω; simp [flecsProcGAvg_apply, fedAvgGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  have hortho := condExp_norm_avg_sub_sq_of_pairwise_ortho P (ℋ k) (g k)
    (fun i ω ↦ gradF i (w k ω)) (fun i ↦ (hp.memLp_g k i).sub (hp.memLp_gradF_w k i))
    (fun i j hij ↦ hp.condExp_g_inner_ortho k hij)
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n,
      P[fun ω' ↦ ‖g k i ω' - gradF i (w k ω')‖ ^ 2 | ℋ k] ω ≤ (σ i) ^ 2 :=
    ae_all_iff.mpr (hvar k)
  rw [hdiff]
  filter_upwards [hortho, hall] with ω ho ha
  rw [ho]
  calc
    ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, P[fun ω' ↦ ‖g k i ω' - gradF i (w k ω')‖ ^ 2 | ℋ k] ω
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ha i) (inv_nonneg.2 (sq_nonneg _))
    _ = avgVarBound σ / (n : ℝ) := by rw [avgVarBound_def, div_eq_mul_inv]; ring

/-- Conditional second-moment bound for $g_k$ given $\mathcal{H}_k$:
$\mathbb{E}[\|g_k\|^2 \mid \mathcal{H}_k] \le \|\nabla F(w_k)\|^2 + \frac{\sigma^2}{n}$. -/
theorem condExp_norm_gAvg_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    P[fun ω ↦ ‖flecsProcGAvg g k ω‖ ^ 2 | ℋ k] ≤ᵐ[P]
      fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2 + avgVarBound σ / (n : ℝ) :=
  condExp_norm_sq_le_of_mean_var (ℋ.le k) (hp.memLp_gAvg k)
    (hp.condExp_gAvg_eq k) (hp.condExp_norm_gAvg_sub_grad_sq_le hvar k)

/-- Conditional second-moment bound for $g_k^i - v$ around any $\mathcal{H}_k$-measurable $L^2$
vector $v$: $\mathbb{E}[\|g_k^i - v\|^2 \mid \mathcal{H}_k] \le \|\nabla f_i(w_k) - v\|^2 +
\sigma_i^2$. -/
theorem condExp_norm_g_sub_vec_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ)
    (k : ℕ) (i : Fin n) {v : Ω_prob → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEStronglyMeasurable[ℋ k] v P) (hv_mem : MemLp v 2 P) :
    P[fun ω ↦ ‖g k i ω - v ω‖ ^ 2 | ℋ k] ≤ᵐ[P]
      fun ω ↦ ‖gradF i (w k ω) - v ω‖ ^ 2 + (σ i) ^ 2 := by
  have hdecomp := condExp_norm_sub_sq_eq (ℋ.le k) P (hp.memLp_g k i) hv_mem hv_meas
  have hmean := hp.condExp_g_eq k i
  have hcongr : P[fun ω' ↦ ‖g k i ω' - P[g k i | ℋ k] ω'‖ ^ 2 | ℋ k] =ᵐ[P]
      P[fun ω' ↦ ‖g k i ω' - gradF i (w k ω')‖ ^ 2 | ℋ k] :=
    condExp_congr_ae (hmean.mono fun ω hω ↦ by dsimp only; rw [hω])
  filter_upwards [hdecomp, hcongr, hmean, hvar k i] with ω hd hc hm hbv
  rw [hd, hc, hm]
  linarith

end ConditionalBounds

end IsFlecsCgdProcess

end Papers.arxiv_2210_09626

end
