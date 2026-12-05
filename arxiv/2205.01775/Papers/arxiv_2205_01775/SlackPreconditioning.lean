module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Slack Formulation and Low-Frequency-Updates Preconditioning for Regularized IPMs

Formalization of Sections 5 and 5.1 (`\label{sec:slac_prec}` and `\label{sec:preconditioning}`)
of Cipolla and Gondzio (`arXiv:2205.01775v1`) under standard Lean axioms: variable-replication
slack Newton systems, Schur-complement variable separation, diagonal eigenvalue clustering limits,
regularization damping factors, and spectral clustering of $S(\Theta)^{-1} S(\widehat{\Theta})$.

## Main declarations

- **Slack KKT map & Newton block systems**: `slackBarrierKKTMap`, `slackNewtonMatrix`,
  `newtonTopLeftBlock`, `newtonTopRightBlock`, `newtonBottomRightBlock`,
  `symmPermutedNewtonMatrix`, `separationSchurMatrix`, `stdNewtonMatrix`,
  `isSymm_symmPermutedNewtonMatrix`, `isSymm_separationSchurMatrix`, `isUnit_newtonTopLeftBlock`,
  `symmPermutedNewton_schur_eq`, `symmPermutedNewton_block_solve_iff`.
- **Eigenvalue clustering limit**: `schurDiagScalar`, `schurDiagScalar_strictMono`,
  `schurDiagScalar_mem_Ioo`, `tendsto_schurDiagScalar_zero`, `tendsto_schurDiagScalar_atTop`.
- **Damping factors**: `dampingDiffA`, `dampingDiffC`, `dampingDiffA_diag_eq`,
  `l2OpNorm_separationSchurMatrix_sub_eq`, `l2OpNorm_stdNewtonMatrix_sub_eq`,
  `abs_dampingDiffA_lt_dampingDiffC`, `l2OpNorm_separationSchurMatrix_sub_lt`,
  `abs_dampingDiffA_anti_rho`, `abs_dampingDiffA_anti_delta`.
- **Preconditioned Schur spectrum**: `precondCongruenceMatrix`,
  `posDef_precondCongruenceMatrix`, `isUnit_separationSchurMatrix`, `precondSchurMatrix`,
  `precondSchurMatrix_mulVec_inr_zero`, `finrank_eigenspace_one_precondSchurMatrix_ge`,
  `precondSchurMatrix_eigenvalue_eq_one_add_rayleigh`,
  `precondSchurMatrix_eigenvalue_mem_Icc_sharp`,
  `precondSchurMatrix_eigenvalue_mem_Icc_of_nonneg`,
  `exists_counterexample_theorem2_open_endpoints`,
  `exists_counterexample_theorem2_neg_eigenvalue`.

## Source correspondence

- `\eqref{eq:KKT_map_slack}`: `slackBarrierKKTMap`.
- `\eqref{eq:Newton_System_decoupled}`: `slackNewtonMatrix`,
  `slackLinearizedKKT_iff_slackNewtonMatrix`.
- `\eqref{eq:Newton_System_decoupled_permuted}`: `newtonTopLeftBlock`, `newtonTopRightBlock`,
  `newtonBottomRightBlock`, `symmPermutedNewtonMatrix`,
  `slackNewtonMatrix_mulVec_iff_symmPermutedNewtonMatrix`, `isSymm_symmPermutedNewtonMatrix`.
- `\eqref{eq:Newton_Solution_sys1}`–`\eqref{eq:Scur_Separation}`: `separationSchurMatrix`,
  `isSymm_separationSchurMatrix`, `isUnit_newtonTopLeftBlock`, `symmPermutedNewton_schur_eq`,
  `symmPermutedNewton_block_solve_iff`.
- `\eqref{eq:stadard_newton}`: `stdNewtonMatrix`.
- `\eqref{eq:cluster_limit}` & Remark `\ref{rem:1}`: `schurDiagScalar`,
  `schurDiagScalar_strictMono`, `schurDiagScalar_mem_Ioo`, `tendsto_schurDiagScalar_zero`,
  `tendsto_schurDiagScalar_atTop`.
- Lemma `\ref{lem:dumping_factors}` (`\eqref{eq:approx_ineq}`–`\eqref{eq:diagonal_variation}`) &
  Remark `\ref{rem:2}`: `dampingDiffA`, `dampingDiffC`, `dampingDiffA_diag_eq`,
  `l2OpNorm_separationSchurMatrix_sub_eq`, `l2OpNorm_stdNewtonMatrix_sub_eq`,
  `abs_dampingDiffA_lt_dampingDiffC`, `l2OpNorm_separationSchurMatrix_sub_lt`,
  `abs_dampingDiffA_anti_rho`, `abs_dampingDiffA_anti_delta`.
- Theorem `\ref{lem:clustering_eig}` (`\eqref{eq:cluster_interval}`–`\eqref{eq:eqig_expr}`):
  `precondCongruenceMatrix`, `posDef_precondCongruenceMatrix`, `isUnit_separationSchurMatrix`,
  `precondSchurMatrix`, `precondSchurMatrix_mulVec_inr_zero`,
  `finrank_eigenspace_one_precondSchurMatrix_ge`,
  `precondSchurMatrix_eigenvalue_eq_one_add_rayleigh`,
  `precondSchurMatrix_eigenvalue_mem_Icc_sharp`,
  `precondSchurMatrix_eigenvalue_mem_Icc_of_nonneg`,
  `exists_counterexample_theorem2_open_endpoints`,
  `exists_counterexample_theorem2_neg_eigenvalue`.

## Formalization notes

In Theorem `\ref{lem:clustering_eig}` (`\eqref{eq:cluster_interval}`), the spectral enclosure for
eigenvalues $\eta \neq 1$ of $S(\Theta)^{-1} S(\widehat{\Theta})$ is written as the open interval
$(1 + \min_i \lambda_i(D_A) / \max_i \lambda_i(H_{A,\Theta,\delta,\rho}),
  1 + \max_i \lambda_i(D_A) / \min_i \lambda_i(H_{A,\Theta,\delta,\rho}))$.
Two refinements are required for general validity:
1. When $d_1 = 1$, the extremal eigenvalues coincide so the open interval is empty while the
   closed endpoints are attained (`exists_counterexample_theorem2_open_endpoints`).
2. When $\min_i \lambda_i(D_A) < 0$, dividing a negative numerator by
   $\max_i \lambda_i(H_{A,\Theta,\delta,\rho})$ yields a larger number than dividing by
   $\min_i \lambda_i(H_{A,\Theta,\delta,\rho})$, so eigenvalues can lie strictly below
   $1 + \min_i \lambda_i(D_A) / \max_i \lambda_i(H_{A,\Theta,\delta,\rho})$
   (`exists_counterexample_theorem2_neg_eigenvalue`).
The sharp closed enclosure `precondSchurMatrix_eigenvalue_mem_Icc_sharp` and the nonnegative-shift
closed enclosure `precondSchurMatrix_eigenvalue_mem_Icc_of_nonneg` hold unconditionally.
-/

public section

namespace Papers.arxiv_2205_01775

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

private lemma sumElim_eq_iff {α β γ : Type*} {a c : α → γ} {b d : β → γ} :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun j ↦ congr_fun h (Sum.inr j)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma fromBlocks_mulVec_sumElim {n₁ n₂ m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix n₁ m₁ ℝ) (B : Matrix n₁ m₂ ℝ) (C : Matrix n₂ m₁ ℝ) (D : Matrix n₂ m₂ ℝ)
    (x : m₁ → ℝ) (y : m₂ → ℝ) :
    fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma sumElim_add {α β γ : Type*} [Add γ] (a₁ b₁ : α → γ) (a₂ b₂ : β → γ) :
    Sum.elim a₁ a₂ + Sum.elim b₁ b₂ = Sum.elim (a₁ + b₁) (a₂ + b₂) := by
  ext (i | j) <;> rfl

private lemma smul_sumElim {α β γ : Type*} [SMul ℝ γ] (c : ℝ) (a : α → γ) (b : β → γ) :
    c • Sum.elim a b = Sum.elim (c • a) (c • b) := by
  ext (i | j) <;> rfl

/-! ### 1. Slack Formulation KKT Map and Newton Block Matrices -/

section SlackNewtonMatrices

/-- Scalar diagonal entry `(δ + (t + ρ)⁻¹)⁻¹` appearing in the variable-separation Schur
complement `separationSchurMatrix`. -/
noncomputable def schurDiagScalar (ρ δ t : ℝ) : ℝ := (δ + (t + ρ)⁻¹)⁻¹

/-- Definitional unfolding of `schurDiagScalar`. -/
theorem schurDiagScalar_def (ρ δ t : ℝ) :
    schurDiagScalar ρ δ t = (δ + (t + ρ)⁻¹)⁻¹ := by rfl

/-- Evaluation of `schurDiagScalar` at `t = 0`. -/
@[simp, grind =]
theorem schurDiagScalar_zero (ρ δ : ℝ) :
    schurDiagScalar ρ δ 0 = (δ + ρ⁻¹)⁻¹ := by simp [schurDiagScalar_def]

/-- Nonlinear KKT barrier map for the variable-replicated slack QP formulation. -/
def slackBarrierKKTMap {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) :
    ((Fin d₁ ⊕ Fin d₁) ⊕ (Fin m₁ ⊕ Fin d₁)) ⊕ Fin d₁ → ℝ :=
  Sum.elim (Sum.elim (Sum.elim ((H + ρ • 1) *ᵥ x + (g - ρ • xₖ) - (Aᵀ *ᵥ y₁ + y₂))
    (ρ • z - ρ • zₖ + y₂ - s)) (Sum.elim (A *ᵥ x + δ • (y₁ - y₁ₖ) - b) (x - z + δ • (y₂ - y₂ₖ))))
    (fun i ↦ s i * z i - σ * μ)

/-- Definitional unfolding of `slackBarrierKKTMap`. -/
theorem slackBarrierKKTMap_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s =
      Sum.elim (Sum.elim (Sum.elim ((H + ρ • 1) *ᵥ x + (g - ρ • xₖ) - (Aᵀ *ᵥ y₁ + y₂))
        (ρ • z - ρ • zₖ + y₂ - s))
        (Sum.elim (A *ᵥ x + δ • (y₁ - y₁ₖ) - b) (x - z + δ • (y₂ - y₂ₖ))))
        (fun i ↦ s i * z i - σ * μ) := by rfl

@[simp, grind =]
theorem slackBarrierKKTMap_apply_x {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) (i : Fin d₁) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s (Sum.inl (Sum.inl (Sum.inl i))) =
      ((H + ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)) *ᵥ x + (g - ρ • xₖ) - (Aᵀ *ᵥ y₁ + y₂)) i := by
  rfl

@[simp, grind =]
theorem slackBarrierKKTMap_apply_z {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) (i : Fin d₁) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s (Sum.inl (Sum.inl (Sum.inr i))) =
      (ρ • z - ρ • zₖ + y₂ - s) i := by rfl

@[simp, grind =]
theorem slackBarrierKKTMap_apply_y₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) (j : Fin m₁) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s (Sum.inl (Sum.inr (Sum.inl j))) =
      (A *ᵥ x + δ • (y₁ - y₁ₖ) - b) j := by rfl

@[simp, grind =]
theorem slackBarrierKKTMap_apply_y₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) (i : Fin d₁) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s (Sum.inl (Sum.inr (Sum.inr i))) =
      (x - z + δ • (y₂ - y₂ₖ)) i := by rfl

@[simp, grind =]
theorem slackBarrierKKTMap_apply_comp {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) (i : Fin d₁) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s (Sum.inr i) =
      s i * z i - σ * μ := by rfl

/-- Characterization of roots of `slackBarrierKKTMap` as the five regularized perturbed KKT
equations. -/
theorem slackBarrierKKTMap_eq_zero_iff {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) (ρ δ μ σ : ℝ) (xₖ zₖ : Fin d₁ → ℝ)
    (y₁ₖ : Fin m₁ → ℝ) (y₂ₖ x z : Fin d₁ → ℝ) (y₁ : Fin m₁ → ℝ) (y₂ s : Fin d₁ → ℝ) :
    slackBarrierKKTMap H g A b ρ δ μ σ xₖ zₖ y₁ₖ y₂ₖ x z y₁ y₂ s = 0 ↔
      (H + ρ • 1) *ᵥ x + (g - ρ • xₖ) - (Aᵀ *ᵥ y₁ + y₂) = 0 ∧
      ρ • z - ρ • zₖ + y₂ - s = 0 ∧
      A *ᵥ x + δ • (y₁ - y₁ₖ) - b = 0 ∧
      x - z + δ • (y₂ - y₂ₖ) = 0 ∧
      ∀ i, s i * z i = σ * μ := by
  rw [slackBarrierKKTMap_def]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.sub_apply,
    sub_eq_zero]
  tauto

/-- Decoupled $4 \times 4$ block Newton matrix for the slack KKT system after eliminating the
complementarity step $\Delta \mathbf{s}$, where `θ i` represents $\Theta_{ii}^{-1}$. -/
def slackNewtonMatrix {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix ((Fin d₁ ⊕ Fin d₁) ⊕ (Fin m₁ ⊕ Fin d₁))
      ((Fin d₁ ⊕ Fin d₁) ⊕ (Fin m₁ ⊕ Fin d₁)) ℝ :=
  fromBlocks (fromBlocks (H + ρ • 1) 0 0 (diagonal θ + ρ • 1))
    (fromBlocks (-Aᵀ) (-1) 0 1) (fromBlocks A 0 1 (-1)) (fromBlocks (δ • 1) 0 0 (δ • 1))

/-- Definitional unfolding of `slackNewtonMatrix`. -/
theorem slackNewtonMatrix_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    slackNewtonMatrix H A ρ δ θ =
      fromBlocks (fromBlocks (H + ρ • 1) 0 0 (diagonal θ + ρ • 1))
        (fromBlocks (-Aᵀ) (-1) 0 1) (fromBlocks A 0 1 (-1)) (fromBlocks (δ • 1) 0 0 (δ • 1)) := by
  rfl

@[simp, grind =]
theorem slackNewtonMatrix_apply₁₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁ ⊕ Fin d₁) :
    slackNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inl j) =
      fromBlocks (H + ρ • 1) 0 0 (diagonal θ + ρ • 1) i j := by rfl

@[simp, grind =]
theorem slackNewtonMatrix_apply₁₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i : Fin d₁ ⊕ Fin d₁) (j : Fin m₁ ⊕ Fin d₁) :
    slackNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inr j) = fromBlocks (-Aᵀ) (-1) 0 1 i j := by rfl

@[simp, grind =]
theorem slackNewtonMatrix_apply₂₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i : Fin m₁ ⊕ Fin d₁) (j : Fin d₁ ⊕ Fin d₁) :
    slackNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inl j) = fromBlocks A 0 1 (-1) i j := by rfl

@[simp, grind =]
theorem slackNewtonMatrix_apply₂₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin m₁ ⊕ Fin d₁) :
    slackNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inr j) =
      fromBlocks (δ • 1) 0 0 (δ • 1) i j := by rfl

/-- Top-left $2 \times 2$ block $N_{11}(\Theta)$ of the reordered symmetric Newton matrix
$\mathcal{N}(\Theta)$. -/
def newtonTopLeftBlock {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₁) (Fin d₁ ⊕ Fin d₁) ℝ :=
  fromBlocks (diagonal θ + ρ • 1) (-1) (-1) (-(δ • 1))

/-- Definitional unfolding of `newtonTopLeftBlock`. -/
theorem newtonTopLeftBlock_def {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    newtonTopLeftBlock ρ δ θ = fromBlocks (diagonal θ + ρ • 1) (-1) (-1) (-(δ • 1)) := by rfl

@[simp, grind =]
theorem newtonTopLeftBlock_apply₁₁ {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    newtonTopLeftBlock ρ δ θ (Sum.inl i) (Sum.inl j) =
      diagonal θ i j + if i = j then ρ else 0 := by
  simp [newtonTopLeftBlock_def, Matrix.one_apply]

@[simp, grind =]
theorem newtonTopLeftBlock_apply₁₂ {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    newtonTopLeftBlock ρ δ θ (Sum.inl i) (Sum.inr j) =
      (-1 : Matrix (Fin d₁) (Fin d₁) ℝ) i j := by rfl

@[simp, grind =]
theorem newtonTopLeftBlock_apply₂₁ {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    newtonTopLeftBlock ρ δ θ (Sum.inr i) (Sum.inl j) =
      (-1 : Matrix (Fin d₁) (Fin d₁) ℝ) i j := by rfl

@[simp, grind =]
theorem newtonTopLeftBlock_apply₂₂ {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    newtonTopLeftBlock ρ δ θ (Sum.inr i) (Sum.inr j) = if i = j then -δ else 0 := by
  simp [newtonTopLeftBlock_def, Matrix.one_apply]; split_ifs <;> ring

/-- Top-right $2 \times 2$ coupling block $N_{12}$ of $\mathcal{N}(\Theta)$. -/
def newtonTopRightBlock (d₁ m₁ : ℕ) : Matrix (Fin d₁ ⊕ Fin d₁) (Fin d₁ ⊕ Fin m₁) ℝ :=
  fromBlocks 0 0 1 0

/-- Definitional unfolding of `newtonTopRightBlock`. -/
theorem newtonTopRightBlock_def (d₁ m₁ : ℕ) :
    newtonTopRightBlock d₁ m₁ = fromBlocks 0 0 1 0 := by rfl

@[simp, grind =]
theorem newtonTopRightBlock_apply₁₁ (d₁ m₁ : ℕ) (i j : Fin d₁) :
    newtonTopRightBlock d₁ m₁ (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem newtonTopRightBlock_apply₁₂ (d₁ m₁ : ℕ) (i : Fin d₁) (j : Fin m₁) :
    newtonTopRightBlock d₁ m₁ (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem newtonTopRightBlock_apply₂₁ (d₁ m₁ : ℕ) (i j : Fin d₁) :
    newtonTopRightBlock d₁ m₁ (Sum.inr i) (Sum.inl j) =
      (1 : Matrix (Fin d₁) (Fin d₁) ℝ) i j := by rfl

@[simp, grind =]
theorem newtonTopRightBlock_apply₂₂ (d₁ m₁ : ℕ) (i : Fin d₁) (j : Fin m₁) :
    newtonTopRightBlock d₁ m₁ (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Bottom-right $2 \times 2$ block $N_{22}$ of $\mathcal{N}(\Theta)$. -/
def newtonBottomRightBlock {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) :
    Matrix (Fin d₁ ⊕ Fin m₁) (Fin d₁ ⊕ Fin m₁) ℝ :=
  fromBlocks (H + ρ • 1) Aᵀ A (-(δ • 1))

/-- Definitional unfolding of `newtonBottomRightBlock`. -/
theorem newtonBottomRightBlock_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) :
    newtonBottomRightBlock H A ρ δ = fromBlocks (H + ρ • 1) Aᵀ A (-(δ • 1)) := by rfl

@[simp, grind =]
theorem newtonBottomRightBlock_apply₁₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (i j : Fin d₁) :
    newtonBottomRightBlock H A ρ δ (Sum.inl i) (Sum.inl j) =
      H i j + if i = j then ρ else 0 := by
  simp [newtonBottomRightBlock_def, Matrix.one_apply]

@[simp, grind =]
theorem newtonBottomRightBlock_apply₁₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (i : Fin d₁) (j : Fin m₁) :
    newtonBottomRightBlock H A ρ δ (Sum.inl i) (Sum.inr j) = A j i := by rfl

@[simp, grind =]
theorem newtonBottomRightBlock_apply₂₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (i : Fin m₁) (j : Fin d₁) :
    newtonBottomRightBlock H A ρ δ (Sum.inr i) (Sum.inl j) = A i j := by rfl

@[simp, grind =]
theorem newtonBottomRightBlock_apply₂₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (i j : Fin m₁) :
    newtonBottomRightBlock H A ρ δ (Sum.inr i) (Sum.inr j) = if i = j then -δ else 0 := by
  simp [newtonBottomRightBlock_def, Matrix.one_apply]; split_ifs <;> ring

/-- Reordered symmetric Newton matrix $\mathcal{N}(\Theta)$ partitioned into $2 \times 2$ blocks
`fromBlocks (newtonTopLeftBlock ρ δ θ) (newtonTopRightBlock d₁ m₁)
  (newtonTopRightBlock d₁ m₁)ᵀ (newtonBottomRightBlock H A ρ δ)`. -/
def symmPermutedNewtonMatrix {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix ((Fin d₁ ⊕ Fin d₁) ⊕ (Fin d₁ ⊕ Fin m₁))
      ((Fin d₁ ⊕ Fin d₁) ⊕ (Fin d₁ ⊕ Fin m₁)) ℝ :=
  fromBlocks (newtonTopLeftBlock ρ δ θ) (newtonTopRightBlock d₁ m₁)
    (newtonTopRightBlock d₁ m₁)ᵀ (newtonBottomRightBlock H A ρ δ)

/-- Definitional unfolding of `symmPermutedNewtonMatrix`. -/
theorem symmPermutedNewtonMatrix_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    symmPermutedNewtonMatrix H A ρ δ θ =
      fromBlocks (newtonTopLeftBlock ρ δ θ) (newtonTopRightBlock d₁ m₁)
        (newtonTopRightBlock d₁ m₁)ᵀ (newtonBottomRightBlock H A ρ δ) := by rfl

@[simp, grind =]
theorem symmPermutedNewtonMatrix_apply₁₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁ ⊕ Fin d₁) :
    symmPermutedNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inl j) =
      newtonTopLeftBlock ρ δ θ i j := by rfl

@[simp, grind =]
theorem symmPermutedNewtonMatrix_apply₁₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i : Fin d₁ ⊕ Fin d₁) (j : Fin d₁ ⊕ Fin m₁) :
    symmPermutedNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inr j) =
      newtonTopRightBlock d₁ m₁ i j := by rfl

@[simp, grind =]
theorem symmPermutedNewtonMatrix_apply₂₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i : Fin d₁ ⊕ Fin m₁) (j : Fin d₁ ⊕ Fin d₁) :
    symmPermutedNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inl j) =
      (newtonTopRightBlock d₁ m₁)ᵀ i j := by rfl

@[simp, grind =]
theorem symmPermutedNewtonMatrix_apply₂₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁ ⊕ Fin m₁) :
    symmPermutedNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inr j) =
      newtonBottomRightBlock H A ρ δ i j := by rfl

/-- Variable-separation Schur complement matrix $S(\Theta)$. -/
noncomputable def separationSchurMatrix {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin m₁) (Fin d₁ ⊕ Fin m₁) ℝ :=
  fromBlocks (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)) Aᵀ A (-(δ • 1))

/-- Definitional unfolding of `separationSchurMatrix`. -/
theorem separationSchurMatrix_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    separationSchurMatrix H A ρ δ θ =
      fromBlocks (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)) Aᵀ A (-(δ • 1)) := by rfl

@[simp, grind =]
theorem separationSchurMatrix_apply₁₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    separationSchurMatrix H A ρ δ θ (Sum.inl i) (Sum.inl j) =
      H i j + if i = j then ρ + schurDiagScalar ρ δ (θ i) else 0 := by
  simp only [separationSchurMatrix_def, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, diagonal_apply, schurDiagScalar_def]
  split_ifs <;> ring

@[simp, grind =]
theorem separationSchurMatrix_apply₁₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i : Fin d₁) (j : Fin m₁) :
    separationSchurMatrix H A ρ δ θ (Sum.inl i) (Sum.inr j) = A j i := by rfl

@[simp, grind =]
theorem separationSchurMatrix_apply₂₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i : Fin m₁) (j : Fin d₁) :
    separationSchurMatrix H A ρ δ θ (Sum.inr i) (Sum.inl j) = A i j := by rfl

@[simp, grind =]
theorem separationSchurMatrix_apply₂₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin m₁) :
    separationSchurMatrix H A ρ δ θ (Sum.inr i) (Sum.inr j) = if i = j then -δ else 0 := by
  simp [separationSchurMatrix_def, Matrix.one_apply]; split_ifs <;> ring

/-- Standard symmetrized primal-dual regularized Newton matrix $\mathcal{N}_C(\Theta)$ without
variable replication. -/
def stdNewtonMatrix {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin m₁) (Fin d₁ ⊕ Fin m₁) ℝ :=
  fromBlocks (H + ρ • 1 + diagonal θ) Aᵀ A (-(δ • 1))

/-- Definitional unfolding of `stdNewtonMatrix`. -/
theorem stdNewtonMatrix_def {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    stdNewtonMatrix H A ρ δ θ = fromBlocks (H + ρ • 1 + diagonal θ) Aᵀ A (-(δ • 1)) := by rfl

@[simp, grind =]
theorem stdNewtonMatrix_apply₁₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    stdNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inl j) =
      H i j + if i = j then ρ + θ i else 0 := by
  simp only [stdNewtonMatrix_def, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, diagonal_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem stdNewtonMatrix_apply₁₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i : Fin d₁) (j : Fin m₁) :
    stdNewtonMatrix H A ρ δ θ (Sum.inl i) (Sum.inr j) = A j i := by rfl

@[simp, grind =]
theorem stdNewtonMatrix_apply₂₁ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i : Fin m₁) (j : Fin d₁) :
    stdNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inl j) = A i j := by rfl

@[simp, grind =]
theorem stdNewtonMatrix_apply₂₂ {d₁ m₁ : ℕ} (H : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin m₁) :
    stdNewtonMatrix H A ρ δ θ (Sum.inr i) (Sum.inr j) = if i = j then -δ else 0 := by
  simp [stdNewtonMatrix_def, Matrix.one_apply]; split_ifs <;> ring

/-- Eliminating $\Delta \mathbf{s}$ from the linearized slack KKT system yields the $4 \times 4$
decoupled Newton system `slackNewtonMatrix`. -/
theorem slackLinearizedKKT_iff_slackNewtonMatrix {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) {z s : Fin d₁ → ℝ} (hz : ∀ i, z i ≠ 0)
    (dx dz : Fin d₁ → ℝ) (dy₁ : Fin m₁ → ℝ) (dy₂ ds : Fin d₁ → ℝ)
    (ξd₁ ξd₂ : Fin d₁ → ℝ) (ξp₁ : Fin m₁ → ℝ) (ξp₂ ξμσ : Fin d₁ → ℝ) :
    ((H + ρ • 1) *ᵥ dx - Aᵀ *ᵥ dy₁ - dy₂ = ξd₁ ∧
      ρ • dz + dy₂ - ds = ξd₂ ∧
      A *ᵥ dx + δ • dy₁ = ξp₁ ∧
      dx - dz + δ • dy₂ = ξp₂ ∧
      ∀ i, s i * dz i + z i * ds i = ξμσ i) ↔
    (slackNewtonMatrix H A ρ δ (fun i ↦ s i / z i) *ᵥ
        Sum.elim (Sum.elim dx dz) (Sum.elim dy₁ dy₂) =
      Sum.elim (Sum.elim ξd₁ (ξd₂ + fun i ↦ (z i)⁻¹ * ξμσ i)) (Sum.elim ξp₁ ξp₂) ∧
      ∀ i, ds i = (z i)⁻¹ * ξμσ i - (s i / z i) * dz i) := by
  have hcomp : (∀ i, s i * dz i + z i * ds i = ξμσ i) ↔
      (∀ i, ds i = (z i)⁻¹ * ξμσ i - (s i / z i) * dz i) := by
    refine forall_congr' fun i ↦ ?_
    have hzi := hz i
    constructor
    · intro h
      have h' : z i * ds i = ξμσ i - s i * dz i := by linarith
      calc ds i = (z i)⁻¹ * (z i * ds i) := by field_simp
        _ = (z i)⁻¹ * (ξμσ i - s i * dz i) := by rw [h']
        _ = (z i)⁻¹ * ξμσ i - (s i / z i) * dz i := by field_simp
    · intro h; rw [h]; field_simp; ring
  simp only [slackNewtonMatrix_def, fromBlocks_mulVec_sumElim, sumElim_add, sumElim_eq_iff,
    neg_mulVec, smul_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add]
  have hrow2 :
      (ρ • dz + dy₂ - ds = ξd₂ ∧ ∀ i, s i * dz i + z i * ds i = ξμσ i) ↔
      ((diagonal (fun i ↦ s i / z i) + ρ • 1) *ᵥ dz + dy₂ =
        ξd₂ + (fun i ↦ (z i)⁻¹ * ξμσ i) ∧
        ∀ i, ds i = (z i)⁻¹ * ξμσ i - (s i / z i) * dz i) := by
    rw [hcomp]
    refine and_congr_left fun hds ↦ ?_
    simp only [funext_iff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_mulVec, mulVec_diagonal, smul_mulVec, one_mulVec]
    refine forall_congr' fun i ↦ ?_
    rw [hds i]; constructor <;> intro h <;> linarith
  have h1 : (H + ρ • 1) *ᵥ dx - Aᵀ *ᵥ dy₁ - dy₂ = ξd₁ ↔
      (H + ρ • 1) *ᵥ dx + (-(Aᵀ *ᵥ dy₁) + -dy₂) = ξd₁ := by
    simp only [sub_eq_add_neg, add_assoc]
  have h4 : dx - dz + δ • dy₂ = ξp₂ ↔ dx + -dz + δ • dy₂ = ξp₂ := by
    simp only [sub_eq_add_neg]
  rw [h1, h4]
  tauto

/-- Equivalence between the $4 \times 4$ decoupled Newton system `slackNewtonMatrix` and the
reordered symmetric $2 \times 2$ block Newton system `symmPermutedNewtonMatrix`. -/
theorem slackNewtonMatrix_mulVec_iff_symmPermutedNewtonMatrix {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (dx dz : Fin d₁ → ℝ) (dy₁ : Fin m₁ → ℝ) (dy₂ : Fin d₁ → ℝ)
    (ξd₁ ξd₂ : Fin d₁ → ℝ) (ξp₁ : Fin m₁ → ℝ) (ξp₂ : Fin d₁ → ℝ) :
    slackNewtonMatrix H A ρ δ θ *ᵥ Sum.elim (Sum.elim dx dz) (Sum.elim dy₁ dy₂) =
      Sum.elim (Sum.elim ξd₁ ξd₂) (Sum.elim ξp₁ ξp₂) ↔
    symmPermutedNewtonMatrix H A ρ δ θ *ᵥ
        Sum.elim (Sum.elim dz (-dy₂)) (Sum.elim dx (-dy₁)) =
      Sum.elim (Sum.elim ξd₂ ξp₂) (Sum.elim ξd₁ ξp₁) := by
  simp only [slackNewtonMatrix_def, symmPermutedNewtonMatrix_def, newtonTopLeftBlock_def,
    newtonTopRightBlock_def, newtonBottomRightBlock_def, fromBlocks_transpose, transpose_zero,
    transpose_one, fromBlocks_mulVec_sumElim, sumElim_add, sumElim_eq_iff, neg_mulVec,
    mulVec_neg, smul_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add, neg_zero, neg_neg]
  have hr1 : (H + ρ • 1) *ᵥ dx + (-(Aᵀ *ᵥ dy₁) + -dy₂) =
      -dy₂ + ((H + ρ • 1) *ᵥ dx + -(Aᵀ *ᵥ dy₁)) := by abel
  have hr4 : dx + -dz + δ • dy₂ = -dz + δ • dy₂ + dx := by abel
  rw [hr1, hr4]
  tauto

/-- Symmetry of the top-left $2 \times 2$ block $N_{11}(\Theta)$. -/
theorem isSymm_newtonTopLeftBlock {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    (newtonTopLeftBlock ρ δ θ).IsSymm := by
  ext (i | i) (j | j) <;>
    simp [newtonTopLeftBlock_def, diagonal_apply, Matrix.one_apply] <;>
    split_ifs <;> simp_all

/-- Symmetry of the reordered Newton matrix $\mathcal{N}(\Theta)$ when $H$ is symmetric. -/
theorem isSymm_symmPermutedNewtonMatrix {d₁ m₁ : ℕ} {H : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hH : H.IsSymm) (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    (symmPermutedNewtonMatrix H A ρ δ θ).IsSymm := by
  rw [Matrix.IsSymm, symmPermutedNewtonMatrix_def, fromBlocks_transpose, transpose_transpose]
  congr 1
  · exact isSymm_newtonTopLeftBlock ρ δ θ
  · rw [newtonBottomRightBlock_def, fromBlocks_transpose, transpose_add, hH.eq,
      transpose_smul, transpose_one, transpose_transpose, transpose_neg, transpose_smul,
      transpose_one]

/-- Symmetry of the variable-separation Schur complement $S(\Theta)$ when $H$ is symmetric. -/
theorem isSymm_separationSchurMatrix {d₁ m₁ : ℕ} {H : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hH : H.IsSymm) (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    (separationSchurMatrix H A ρ δ θ).IsSymm := by
  have htop : (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)).IsSymm :=
    (hH.add (isSymm_one.smul ρ)).add (isSymm_diagonal _)
  have heq : separationSchurMatrix H A ρ δ θ =
      stabilizedSaddleMatrix
        (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)) A (δ • 1) := by
    rw [separationSchurMatrix_def, stabilizedSaddleMatrix_def]
  rw [heq]
  exact isSymm_stabilizedSaddleMatrix htop (isSymm_one.smul δ) A

private noncomputable def newtonTopLeftInv {d₁ : ℕ} (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₁) (Fin d₁ ⊕ Fin d₁) ℝ :=
  let Δ : Fin d₁ → ℝ := fun i ↦ δ * (θ i + ρ) + 1
  fromBlocks
    (diagonal fun i ↦ δ / Δ i) (diagonal fun i ↦ -1 / Δ i)
    (diagonal fun i ↦ -1 / Δ i) (diagonal fun i ↦ -(θ i + ρ) / Δ i)

private lemma newtonTopLeftBlock_mul_inv {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    newtonTopLeftBlock ρ δ θ * newtonTopLeftInv ρ δ θ = 1 := by
  have h11 : diagonal θ + ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) =
      diagonal (fun i ↦ θ i + ρ) := by
    ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have h12 : (-1 : Matrix (Fin d₁) (Fin d₁) ℝ) = diagonal (fun _ ↦ (-1 : ℝ)) := by
    ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  have h22 : -(δ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)) = diagonal (fun _ ↦ -δ) := by
    ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  rw [newtonTopLeftBlock_def, newtonTopLeftInv, h11, h12, h22, fromBlocks_multiply,
    ← fromBlocks_one]
  simp only [diagonal_mul_diagonal]
  have hdiag : ∀ i : Fin d₁,
      (θ i + ρ) * (δ / (δ * (θ i + ρ) + 1)) + -1 * (-1 / (δ * (θ i + ρ) + 1)) = 1 ∧
      (θ i + ρ) * (-1 / (δ * (θ i + ρ) + 1)) + -1 * (-(θ i + ρ) / (δ * (θ i + ρ) + 1)) = 0 ∧
      -1 * (δ / (δ * (θ i + ρ) + 1)) + -δ * (-1 / (δ * (θ i + ρ) + 1)) = 0 ∧
      -1 * (-1 / (δ * (θ i + ρ) + 1)) + -δ * (-(θ i + ρ) / (δ * (θ i + ρ) + 1)) = 1 := by
    intro i; have := hθ i; have hΔ : 0 < δ * (θ i + ρ) + 1 := by positivity
    refine ⟨by field_simp, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  congr 1 <;> ext i j <;>
    simp only [Matrix.add_apply, diagonal_apply, Matrix.one_apply, Matrix.zero_apply]
  · split_ifs <;> [exact (hdiag i).1; ring]
  · split_ifs <;> [exact (hdiag i).2.1; ring]
  · split_ifs <;> [exact (hdiag i).2.2.1; ring]
  · split_ifs <;> [exact (hdiag i).2.2.2; ring]

private lemma newtonTopLeftInv_mul_block {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    newtonTopLeftInv ρ δ θ * newtonTopLeftBlock ρ δ θ = 1 := by
  have hsymm1 : (newtonTopLeftBlock ρ δ θ).IsSymm := isSymm_newtonTopLeftBlock ρ δ θ
  have hsymm2 : (newtonTopLeftInv ρ δ θ).IsSymm := by
    ext (i | i) (j | j) <;>
      simp only [newtonTopLeftInv, Matrix.transpose_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply] <;>
      split_ifs <;> simp_all
  have h := congr_arg Matrix.transpose (newtonTopLeftBlock_mul_inv hρ hδ hθ)
  rwa [transpose_mul, hsymm1.eq, hsymm2.eq, transpose_one] at h

/-- Invertibility of the top-left block $N_{11}(\Theta)$ for positive $\rho, \delta, \theta_i$. -/
theorem isUnit_newtonTopLeftBlock {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    IsUnit (newtonTopLeftBlock ρ δ θ) :=
  ⟨⟨newtonTopLeftBlock ρ δ θ, newtonTopLeftInv ρ δ θ,
    newtonTopLeftBlock_mul_inv hρ hδ hθ, newtonTopLeftInv_mul_block hρ hδ hθ⟩, rfl⟩

/-- Exact Schur complement identity
$N_{22} - N_{21} N_{11}(\Theta)^{-1} N_{12} = S(\Theta)$. -/
theorem symmPermutedNewton_schur_eq {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    newtonBottomRightBlock H A ρ δ -
      (newtonTopRightBlock d₁ m₁)ᵀ * (newtonTopLeftBlock ρ δ θ)⁻¹ * newtonTopRightBlock d₁ m₁ =
      separationSchurMatrix H A ρ δ θ := by
  have hinv : (newtonTopLeftBlock ρ δ θ)⁻¹ = newtonTopLeftInv ρ δ θ :=
    Matrix.inv_eq_right_inv (newtonTopLeftBlock_mul_inv hρ hδ hθ)
  rw [hinv, newtonBottomRightBlock_def, newtonTopRightBlock_def, newtonTopLeftInv,
    separationSchurMatrix_def]
  simp only [fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  ext (i | i) (j | j)
  · simp only [Matrix.sub_apply, Matrix.add_apply, fromBlocks_apply₁₁, diagonal_apply]
    split_ifs with hij
    · have hi := hθ i
      have h1 : 0 < θ i + ρ := by positivity
      have h2 : 0 < δ * (θ i + ρ) + 1 := by positivity
      have h3 : 0 < δ + (θ i + ρ)⁻¹ := by positivity
      field_simp; ring
    · ring
  · simp
  · simp
  · simp

/-- Two-step Schur complement block reduction equivalence for solving
$\mathcal{N}(\Theta) x = b$. -/
theorem symmPermutedNewton_block_solve_iff {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i)
    (x₁ : Fin d₁ ⊕ Fin d₁ → ℝ) (x₂ : Fin d₁ ⊕ Fin m₁ → ℝ)
    (b₁ : Fin d₁ ⊕ Fin d₁ → ℝ) (b₂ : Fin d₁ ⊕ Fin m₁ → ℝ) :
    symmPermutedNewtonMatrix H A ρ δ θ *ᵥ Sum.elim x₁ x₂ = Sum.elim b₁ b₂ ↔
      (separationSchurMatrix H A ρ δ θ *ᵥ x₂ =
        b₂ - (newtonTopRightBlock d₁ m₁)ᵀ *ᵥ ((newtonTopLeftBlock ρ δ θ)⁻¹ *ᵥ b₁) ∧
      newtonTopLeftBlock ρ δ θ *ᵥ x₁ = b₁ - newtonTopRightBlock d₁ m₁ *ᵥ x₂) := by
  set N₁₁ := newtonTopLeftBlock ρ δ θ
  set N₁₂ := newtonTopRightBlock d₁ m₁
  set N₂₂ := newtonBottomRightBlock H A ρ δ
  have hdet : IsUnit N₁₁.det :=
    (Matrix.isUnit_iff_isUnit_det N₁₁).mp (isUnit_newtonTopLeftBlock hρ hδ hθ)
  have hschur : N₂₂ - N₁₂ᵀ * N₁₁⁻¹ * N₁₂ = separationSchurMatrix H A ρ δ θ :=
    symmPermutedNewton_schur_eq H A hρ hδ hθ
  rw [symmPermutedNewtonMatrix_def, fromBlocks_mulVec_sumElim, sumElim_eq_iff]
  change (N₁₁ *ᵥ x₁ + N₁₂ *ᵥ x₂ = b₁ ∧ N₁₂ᵀ *ᵥ x₁ + N₂₂ *ᵥ x₂ = b₂) ↔
    (separationSchurMatrix H A ρ δ θ *ᵥ x₂ = b₂ - N₁₂ᵀ *ᵥ (N₁₁⁻¹ *ᵥ b₁) ∧
      N₁₁ *ᵥ x₁ = b₁ - N₁₂ *ᵥ x₂)
  have hstep1 : N₁₁ *ᵥ x₁ + N₁₂ *ᵥ x₂ = b₁ ↔ N₁₁ *ᵥ x₁ = b₁ - N₁₂ *ᵥ x₂ :=
    (eq_sub_iff_add_eq).symm
  have hstep1' : N₁₁ *ᵥ x₁ = b₁ - N₁₂ *ᵥ x₂ ↔ x₁ = N₁₁⁻¹ *ᵥ (b₁ - N₁₂ *ᵥ x₂) :=
    ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec],
     fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  rw [hstep1, and_comm]
  refine and_congr_left fun hx₁ ↦ ?_
  have hx₁' : x₁ = N₁₁⁻¹ *ᵥ (b₁ - N₁₂ *ᵥ x₂) := hstep1'.mp hx₁
  rw [hx₁', mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← hschur, sub_mulVec,
    mulVec_mulVec]
  constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith

end SlackNewtonMatrices

/-! ### 2. Eigenvalue Clustering Limit -/

section ClusteringLimit

/-- Rational form `schurDiagScalar ρ δ t = (t + ρ) / (δ * (t + ρ) + 1)` for `t + ρ ≠ 0`. -/
theorem schurDiagScalar_eq_div {ρ δ t : ℝ} (htρ : t + ρ ≠ 0) :
    schurDiagScalar ρ δ t = (t + ρ) / (δ * (t + ρ) + 1) := by
  rw [schurDiagScalar_def]
  field_simp

/-- Strict positivity of `schurDiagScalar ρ δ t` when `0 < ρ`, `0 < δ`, and `0 ≤ t`. -/
theorem schurDiagScalar_pos {ρ δ t : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 < schurDiagScalar ρ δ t := by
  rw [schurDiagScalar_def]
  positivity

/-- Strict monotonicity of `t ↦ (δ + (t + ρ)⁻¹)⁻¹` on `(0, +∞)` for `0 < ρ` and `0 < δ`. -/
theorem schurDiagScalar_strictMono {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    StrictMonoOn (schurDiagScalar ρ δ) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a + ρ := add_pos ha hρ
  have hb' : 0 < b + ρ := add_pos hb hρ
  have hinv1 : (b + ρ)⁻¹ < (a + ρ)⁻¹ := inv_strictAnti₀ ha' (by linarith)
  have hpos : 0 < δ + (b + ρ)⁻¹ := add_pos hδ (inv_pos.mpr hb')
  simpa only [schurDiagScalar_def] using inv_strictAnti₀ hpos (by linarith)

/-- For `t > 0`, `schurDiagScalar ρ δ t` lies strictly inside `(ρ / (δ * ρ + 1), 1 / δ)`. -/
theorem schurDiagScalar_mem_Ioo {ρ δ t : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ht : 0 < t) :
    ρ / (δ * ρ + 1) < schurDiagScalar ρ δ t ∧ schurDiagScalar ρ δ t < 1 / δ := by
  have htρ : 0 < t + ρ := add_pos ht hρ
  have hinv_lt : (t + ρ)⁻¹ < ρ⁻¹ := inv_strictAnti₀ hρ (lt_add_of_pos_left ρ ht)
  have hpos1 : 0 < δ + (t + ρ)⁻¹ := add_pos hδ (inv_pos.mpr htρ)
  have hlo : (δ + ρ⁻¹)⁻¹ < (δ + (t + ρ)⁻¹)⁻¹ := inv_strictAnti₀ hpos1 (by linarith)
  have hhi : (δ + (t + ρ)⁻¹)⁻¹ < δ⁻¹ :=
    inv_strictAnti₀ hδ (lt_add_of_pos_right δ (inv_pos.mpr htρ))
  have hlo_eq : (δ + ρ⁻¹)⁻¹ = ρ / (δ * ρ + 1) := by field_simp
  rw [hlo_eq] at hlo
  rw [schurDiagScalar_def, one_div]
  exact ⟨hlo, hhi⟩

/-- Right-hand limit of `schurDiagScalar ρ δ t` as `t → 0⁺` is `ρ / (δ * ρ + 1)`. -/
theorem tendsto_schurDiagScalar_zero {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    Tendsto (schurDiagScalar ρ δ) (𝓝[>] 0) (𝓝 (ρ / (δ * ρ + 1))) := by
  have hcont : ContinuousAt (schurDiagScalar ρ δ) 0 := by
    unfold schurDiagScalar
    have h1 : (0 : ℝ) + ρ ≠ 0 := by linarith
    have h2 : δ + ((0 : ℝ) + ρ)⁻¹ ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h0 : schurDiagScalar ρ δ 0 = ρ / (δ * ρ + 1) := by
    rw [schurDiagScalar_zero]
    field_simp
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 h0)

/-- Limit of `schurDiagScalar ρ δ t` as `t → +∞` is `1 / δ`. -/
theorem tendsto_schurDiagScalar_atTop {ρ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (schurDiagScalar ρ δ) atTop (𝓝 (1 / δ)) := by
  have h1 : Tendsto (fun t : ℝ ↦ t + ρ) atTop atTop :=
    tendsto_atTop_add_const_right atTop ρ tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ (t + ρ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun t : ℝ ↦ δ + (t + ρ)⁻¹) atTop (𝓝 (δ + 0)) :=
    tendsto_const_nhds.add h2
  rw [add_zero] at h3
  rw [one_div]
  change Tendsto (fun t : ℝ ↦ (δ + (t + ρ)⁻¹)⁻¹) atTop (𝓝 δ⁻¹)
  exact h3.inv₀ hδ.ne'

end ClusteringLimit

/-! ### 3. Damping Factors and Operator Norm Contraction -/

section DampingFactors

/-- Diagonal difference matrix $D_A = (\delta I + (\widehat{\Theta}^{-1} + \rho I)^{-1})^{-1} -
(\delta I + (\Theta^{-1} + \rho I)^{-1})^{-1}$. -/
noncomputable def dampingDiffA {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θHat i) - schurDiagScalar ρ δ (θ i))

/-- Definitional unfolding of `dampingDiffA`. -/
theorem dampingDiffA_def {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    dampingDiffA ρ δ θHat θ =
      Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θHat i) - schurDiagScalar ρ δ (θ i)) := by rfl

@[simp, grind =]
theorem dampingDiffA_apply {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    dampingDiffA ρ δ θHat θ i j =
      if i = j then schurDiagScalar ρ δ (θHat i) - schurDiagScalar ρ δ (θ i) else 0 :=
  diagonal_apply _ i j

/-- Symmetry of the diagonal difference matrix $D_A$. -/
theorem isSymm_dampingDiffA {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    (dampingDiffA ρ δ θHat θ).IsSymm := isSymm_diagonal _

/-- Diagonal difference matrix $D_C = \widehat{\Theta}^{-1} - \Theta^{-1}$ of the standard
regularized Newton system. -/
def dampingDiffC {d₁ : ℕ} (θHat θ : Fin d₁ → ℝ) : Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.diagonal (fun i ↦ θHat i - θ i)

/-- Definitional unfolding of `dampingDiffC`. -/
theorem dampingDiffC_def {d₁ : ℕ} (θHat θ : Fin d₁ → ℝ) :
    dampingDiffC θHat θ = Matrix.diagonal (fun i ↦ θHat i - θ i) := by rfl

@[simp, grind =]
theorem dampingDiffC_apply {d₁ : ℕ} (θHat θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    dampingDiffC θHat θ i j = if i = j then θHat i - θ i else 0 := diagonal_apply _ i j

/-- Symmetry of the diagonal difference matrix $D_C$. -/
theorem isSymm_dampingDiffC {d₁ : ℕ} (θHat θ : Fin d₁ → ℝ) :
    (dampingDiffC θHat θ).IsSymm := isSymm_diagonal _

/-- Exact diagonal entry formula for $D_A$ in terms of $\widehat{\theta}_i - \theta_i$ and the
regularization parameters $(\rho, \delta)$. -/
theorem dampingDiffA_diag_eq {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ θHat : Fin d₁ → ℝ} {i : Fin d₁} (hθ : 0 ≤ θ i) (hθHat : 0 ≤ θHat i) :
    dampingDiffA ρ δ θHat θ i i =
      (θHat i - θ i) /
        (1 + δ ^ 2 * (θ i + ρ) * (θHat i + ρ) + δ * (θ i + ρ) + δ * (θHat i + ρ)) := by
  simp only [dampingDiffA_apply, ↓reduceIte, schurDiagScalar_def]
  have h1 : 0 < θ i + ρ := add_pos_of_nonneg_of_pos hθ hρ
  have h2 : 0 < θHat i + ρ := add_pos_of_nonneg_of_pos hθHat hρ
  have h3 : 0 < δ + (θ i + ρ)⁻¹ := add_pos hδ (inv_pos.mpr h1)
  have h4 : 0 < δ + (θHat i + ρ)⁻¹ := add_pos hδ (inv_pos.mpr h2)
  have h5 : 0 < 1 + δ ^ 2 * (θ i + ρ) * (θHat i + ρ) + δ * (θ i + ρ) + δ * (θHat i + ρ) := by
    positivity
  field_simp
  ring

private lemma l2OpNorm_diagonal_sumElim_zero {d₁ m₁ : ℕ} (v : Fin d₁ → ℝ) :
    ‖diagonal (Sum.elim v (0 : Fin m₁ → ℝ))‖ = ‖diagonal v‖ := by
  rw [l2_opNorm_diagonal, l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k ↦ ?_
    rcases k with i | j
    · exact norm_le_pi_norm v i
    · simp [norm_nonneg v]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Sum.elim v (0 : Fin m₁ → ℝ)))).mpr fun i ↦ ?_
    simpa using norm_le_pi_norm (Sum.elim v (0 : Fin m₁ → ℝ)) (Sum.inl i)

/-- The $\ell^2$ operator norm of $S(\widehat{\Theta}) - S(\Theta)$ equals $\|D_A\|_2$. -/
theorem l2OpNorm_separationSchurMatrix_sub_eq {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    ‖separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ‖ =
      ‖dampingDiffA ρ δ θHat θ‖ := by
  have hsub : separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ =
      diagonal (Sum.elim (fun i ↦ schurDiagScalar ρ δ (θHat i) - schurDiagScalar ρ δ (θ i))
        (0 : Fin m₁ → ℝ)) := by
    ext (i | i) (j | j)
    · simp [separationSchurMatrix_def, diagonal_apply, schurDiagScalar_def]
      split_ifs <;> ring
    all_goals simp [separationSchurMatrix_def, diagonal_apply]
  rw [hsub, dampingDiffA_def, l2OpNorm_diagonal_sumElim_zero]

/-- The $\ell^2$ operator norm of $\mathcal{N}_C(\widehat{\Theta}) - \mathcal{N}_C(\Theta)$
equals $\|D_C\|_2$. -/
theorem l2OpNorm_stdNewtonMatrix_sub_eq {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    ‖stdNewtonMatrix H A ρ δ θHat - stdNewtonMatrix H A ρ δ θ‖ =
      ‖dampingDiffC θHat θ‖ := by
  have hsub : stdNewtonMatrix H A ρ δ θHat - stdNewtonMatrix H A ρ δ θ =
      diagonal (Sum.elim (fun i ↦ θHat i - θ i) (0 : Fin m₁ → ℝ)) := by
    ext (i | i) (j | j)
    · simp [stdNewtonMatrix_def, diagonal_apply]
      split_ifs <;> ring
    all_goals simp [stdNewtonMatrix_def, diagonal_apply]
  rw [hsub, dampingDiffC_def, l2OpNorm_diagonal_sumElim_zero]

/-- Entrywise bound relating $|(D_A)_{ii}|$ to $\|S(\widehat{\Theta}) - S(\Theta)\|_2$. -/
theorem abs_dampingDiffA_diag_le_l2OpNorm_sub {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) (i : Fin d₁) :
    |(dampingDiffA ρ δ θHat θ) i i| ≤
      ‖separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ‖ := by
  rw [l2OpNorm_separationSchurMatrix_sub_eq]
  simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm (dampingDiffA ρ δ θHat θ) i i

private lemma damping_denom_gt_one {ρ δ x y : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 < 1 + δ ^ 2 * (x + ρ) * (y + ρ) + δ * (x + ρ) + δ * (y + ρ) := by
  have h1 : 0 < x + ρ := add_pos_of_nonneg_of_pos hx hρ
  have h2 : 0 < y + ρ := add_pos_of_nonneg_of_pos hy hρ
  have h3 : 0 < δ ^ 2 * (x + ρ) * (y + ρ) + δ * (x + ρ) + δ * (y + ρ) := by positivity
  linarith

/-- Non-strict entrywise damping inequality $|(D_A)_{ii}| \leq |(D_C)_{ii}|$. -/
theorem abs_dampingDiffA_le_dampingDiffC {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ θHat : Fin d₁ → ℝ} {i : Fin d₁} (hθ : 0 ≤ θ i) (hθHat : 0 ≤ θHat i) :
    |(dampingDiffA ρ δ θHat θ) i i| ≤ |(dampingDiffC θHat θ) i i| := by
  rw [dampingDiffA_diag_eq hρ hδ hθ hθHat]
  simp only [dampingDiffC_apply, ↓reduceIte]
  have hden := damping_denom_gt_one hρ hδ hθ hθHat
  rw [abs_div, abs_of_pos (zero_lt_one.trans hden)]
  exact div_le_self (abs_nonneg _) hden.le

/-- Strict entrywise damping inequality $|(D_A)_{ii}| < |(D_C)_{ii}|$ whenever
$\widehat{\theta}_i \neq \theta_i$. -/
theorem abs_dampingDiffA_lt_dampingDiffC {d₁ : ℕ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ θHat : Fin d₁ → ℝ} {i : Fin d₁} (hθ : 0 ≤ θ i) (hθHat : 0 ≤ θHat i)
    (hne : θHat i ≠ θ i) :
    |(dampingDiffA ρ δ θHat θ) i i| < |(dampingDiffC θHat θ) i i| := by
  rw [dampingDiffA_diag_eq hρ hδ hθ hθHat]
  simp only [dampingDiffC_apply, ↓reduceIte]
  have hden := damping_denom_gt_one hρ hδ hθ hθHat
  rw [abs_div, abs_of_pos (zero_lt_one.trans hden)]
  exact div_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne)) hden

/-- Non-strict operator-norm damping comparison
$\|S(\widehat{\Theta}) - S(\Theta)\|_2 = \|D_A\|_2 \leq \|D_C\|_2 =
\|\mathcal{N}_C(\widehat{\Theta}) - \mathcal{N}_C(\Theta)\|_2$. -/
theorem l2OpNorm_separationSchurMatrix_sub_le {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ θHat : Fin d₁ → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) :
    ‖separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ‖ =
      ‖dampingDiffA ρ δ θHat θ‖ ∧
    ‖dampingDiffA ρ δ θHat θ‖ ≤ ‖dampingDiffC θHat θ‖ ∧
    ‖dampingDiffC θHat θ‖ =
      ‖stdNewtonMatrix H A ρ δ θHat - stdNewtonMatrix H A ρ δ θ‖ := by
  refine ⟨l2OpNorm_separationSchurMatrix_sub_eq H A ρ δ θHat θ, ?_,
    (l2OpNorm_stdNewtonMatrix_sub_eq H A ρ δ θHat θ).symm⟩
  rw [dampingDiffA_def, dampingDiffC_def, l2_opNorm_diagonal, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hi := abs_dampingDiffA_le_dampingDiffC hρ hδ (hθ i) (hθHat i)
  simp only [dampingDiffA_apply, dampingDiffC_apply, ↓reduceIte] at hi
  exact hi.trans (by simpa using norm_le_pi_norm (fun j ↦ θHat j - θ j) i)

/-- Strict operator-norm damping comparison: when $\widehat{\Theta} \neq \Theta$,
$\|S(\widehat{\Theta}) - S(\Theta)\|_2 = \|D_A\|_2 < \|D_C\|_2 =
\|\mathcal{N}_C(\widehat{\Theta}) - \mathcal{N}_C(\Theta)\|_2$. -/
theorem l2OpNorm_separationSchurMatrix_sub_lt {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ θHat : Fin d₁ → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (hne : θHat ≠ θ) :
    ‖separationSchurMatrix H A ρ δ θHat - separationSchurMatrix H A ρ δ θ‖ =
      ‖dampingDiffA ρ δ θHat θ‖ ∧
    ‖dampingDiffA ρ δ θHat θ‖ < ‖dampingDiffC θHat θ‖ ∧
    ‖dampingDiffC θHat θ‖ =
      ‖stdNewtonMatrix H A ρ δ θHat - stdNewtonMatrix H A ρ δ θ‖ := by
  refine ⟨l2OpNorm_separationSchurMatrix_sub_eq H A ρ δ θHat θ, ?_,
    (l2OpNorm_stdNewtonMatrix_sub_eq H A ρ δ θHat θ).symm⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d₁, θHat i₀ ≠ θ i₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have : Nonempty (Fin d₁) := ⟨i₀⟩
  let vA : Fin d₁ → ℝ := fun i ↦ (dampingDiffA ρ δ θHat θ) i i
  let vC : Fin d₁ → ℝ := fun i ↦ (dampingDiffC θHat θ) i i
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖vA i‖₊)
  have hnormA : ‖dampingDiffA ρ δ θHat θ‖ = |vA iMax| := by
    rw [dampingDiffA_def, l2_opNorm_diagonal]
    have hcongr : (fun i ↦ schurDiagScalar ρ δ (θHat i) - schurDiagScalar ρ δ (θ i)) = vA := by
      ext i; simp [vA]
    rw [hcongr]
    refine le_antisymm ?_ (by simpa using norm_le_pi_norm vA iMax)
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
    have hle : (‖vA i‖₊ : ℝ) ≤ (‖vA iMax‖₊ : ℝ) :=
      NNReal.coe_le_coe.mpr (hiMax ▸ Finset.le_sup' (fun j ↦ ‖vA j‖₊) (Finset.mem_univ i))
    simpa [Real.norm_eq_abs] using hle
  have hnormC : ‖dampingDiffC θHat θ‖ = ‖vC‖ := by
    rw [dampingDiffC_def, l2_opNorm_diagonal]
    congr 1; ext i; simp [vC]
  rw [hnormA, hnormC]
  by_cases hzero : vA iMax = 0
  · rw [hzero, abs_zero]
    have hpos : 0 < |vC i₀| := by
      simpa [vC, dampingDiffC_apply] using abs_pos.mpr (sub_ne_zero.mpr hi₀)
    exact hpos.trans_le (by simpa using norm_le_pi_norm vC i₀)
  · have hneMax : θHat iMax ≠ θ iMax := by
      intro heq; apply hzero; simp [vA, heq]
    have hlt := abs_dampingDiffA_lt_dampingDiffC hρ hδ (hθ iMax) (hθHat iMax) hneMax
    have hleC : |(dampingDiffC θHat θ) iMax iMax| ≤ ‖vC‖ := by
      simpa [vC, dampingDiffC_apply] using norm_le_pi_norm vC iMax
    exact hlt.trans_le hleC

/-- Monotonicity of $|(D_A)_{ii}|$ in $\rho$: increasing the primal regularization parameter
$\rho$ decreases $|(D_A)_{ii}|$. -/
theorem abs_dampingDiffA_anti_rho {d₁ : ℕ} {ρ₁ ρ₂ δ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hδ : 0 < δ)
    {θ θHat : Fin d₁ → ℝ} {i : Fin d₁} (hθ : 0 ≤ θ i) (hθHat : 0 ≤ θHat i) :
    |(dampingDiffA ρ₂ δ θHat θ) i i| ≤ |(dampingDiffA ρ₁ δ θHat θ) i i| := by
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ
  rw [dampingDiffA_diag_eq hρ₁ hδ hθ hθHat, dampingDiffA_diag_eq hρ₂ hδ hθ hθHat]
  have hden1 := damping_denom_gt_one hρ₁ hδ hθ hθHat
  have hden2 := damping_denom_gt_one hρ₂ hδ hθ hθHat
  rw [abs_div, abs_div, abs_of_pos (zero_lt_one.trans hden1),
    abs_of_pos (zero_lt_one.trans hden2)]
  have hprod : (θ i + ρ₁) * (θHat i + ρ₁) ≤ (θ i + ρ₂) * (θHat i + ρ₂) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hmul : δ ^ 2 * (θ i + ρ₁) * (θHat i + ρ₁) ≤ δ ^ 2 * (θ i + ρ₂) * (θHat i + ρ₂) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod (sq_nonneg δ)
  have hlin1 : δ * (θ i + ρ₁) ≤ δ * (θ i + ρ₂) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hlin2 : δ * (θHat i + ρ₁) ≤ δ * (θHat i + ρ₂) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans hden1) (by linarith)

/-- Monotonicity of $|(D_A)_{ii}|$ in $\delta$: increasing the dual regularization parameter
$\delta$ decreases $|(D_A)_{ii}|$. -/
theorem abs_dampingDiffA_anti_delta {d₁ : ℕ} {ρ δ₁ δ₂ : ℝ}
    (hρ : 0 < ρ) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    {θ θHat : Fin d₁ → ℝ} {i : Fin d₁} (hθ : 0 ≤ θ i) (hθHat : 0 ≤ θHat i) :
    |(dampingDiffA ρ δ₂ θHat θ) i i| ≤ |(dampingDiffA ρ δ₁ θHat θ) i i| := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ
  rw [dampingDiffA_diag_eq hρ hδ₁ hθ hθHat, dampingDiffA_diag_eq hρ hδ₂ hθ hθHat]
  have hden1 := damping_denom_gt_one hρ hδ₁ hθ hθHat
  have hden2 := damping_denom_gt_one hρ hδ₂ hθ hθHat
  rw [abs_div, abs_div, abs_of_pos (zero_lt_one.trans hden1),
    abs_of_pos (zero_lt_one.trans hden2)]
  have ha : 0 ≤ θ i + ρ := by positivity
  have hb : 0 ≤ θHat i + ρ := by positivity
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
  have hmul : δ₁ ^ 2 * (θ i + ρ) * (θHat i + ρ) ≤ δ₂ ^ 2 * (θ i + ρ) * (θHat i + ρ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq (mul_nonneg ha hb)
  have hlin1 : δ₁ * (θ i + ρ) ≤ δ₂ * (θ i + ρ) := mul_le_mul_of_nonneg_right hδ ha
  have hlin2 : δ₁ * (θHat i + ρ) ≤ δ₂ * (θHat i + ρ) := mul_le_mul_of_nonneg_right hδ hb
  exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans hden1) (by linarith)

end DampingFactors

/-! ### 4. Eigenvalue Clustering of the Preconditioned Schur Complement -/

section PreconditionedSchurSpectrum

/-- Congruence / Schur-complement matrix
$H_{A,\Theta,\delta,\rho} := H + \rho I + \frac{1}{\delta} A^T A +
(\delta I + (\Theta^{-1} + \rho I)^{-1})^{-1}$. -/
noncomputable def precondCongruenceMatrix {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin d₁) ℝ :=
  H + ρ • 1 + (1 / δ) • (Aᵀ * A) + Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θ i))

/-- Definitional unfolding of `precondCongruenceMatrix`. -/
theorem precondCongruenceMatrix_def {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    precondCongruenceMatrix H A ρ δ θ =
      H + ρ • 1 + (1 / δ) • (Aᵀ * A) + Matrix.diagonal (fun i ↦ schurDiagScalar ρ δ (θ i)) := by
  rfl

@[simp, grind =]
theorem precondCongruenceMatrix_apply {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    precondCongruenceMatrix H A ρ δ θ i j =
      H i j + (1 / δ) * (Aᵀ * A) i j +
        if i = j then ρ + schurDiagScalar ρ δ (θ i) else 0 := by
  simp only [precondCongruenceMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, diagonal_apply]
  split_ifs <;> ring

/-- Symmetry of $H_{A,\Theta,\delta,\rho}$ when $H$ is symmetric. -/
theorem isSymm_precondCongruenceMatrix {d₁ m₁ : ℕ} {H : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hH : H.IsSymm) (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    (precondCongruenceMatrix H A ρ δ θ).IsSymm := by
  rw [precondCongruenceMatrix_def]
  have hAA : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  exact ((hH.add (isSymm_one.smul ρ)).add (hAA.smul (1 / δ))).add (isSymm_diagonal _)

/-- Positive definiteness of $H_{A,\Theta,\delta,\rho}$ when $H \succeq 0$, $\rho > 0$,
$\delta > 0$, and $\theta_i > 0$. -/
theorem posDef_precondCongruenceMatrix {d₁ m₁ : ℕ} {H : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    (precondCongruenceMatrix H A ρ δ θ).PosDef := by
  rw [precondCongruenceMatrix_def]
  have h1 : (ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)).PosDef := PosDef.one.smul hρ
  have h2 : ((1 / δ) • (Aᵀ * A)).PosSemidef := by
    have hAA : (Aᵀ * A).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self A
    exact hAA.smul (by positivity)
  have h3 : (diagonal (fun i ↦ schurDiagScalar ρ δ (θ i))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ (schurDiagScalar_pos hρ hδ (hθ i).le).le
  exact ((PosDef.posSemidef_add hH h1).add_posSemidef h2).add_posSemidef h3

/-- Invertibility of the variable-separation Schur complement $S(\Theta)$ when $H \succeq 0$,
$\rho > 0$, $\delta > 0$, and $\theta_i > 0$. -/
theorem isUnit_separationSchurMatrix {d₁ m₁ : ℕ} {H : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) :
    IsUnit (separationSchurMatrix H A ρ δ θ) := by
  have htop : (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)).PosDef := by
    have h1 : (ρ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)).PosDef := PosDef.one.smul hρ
    have h2 : (diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ (schurDiagScalar_pos hρ hδ (hθ i).le).le
    exact (PosDef.posSemidef_add hH h1).add_posSemidef h2
  have hbot : (δ • (1 : Matrix (Fin m₁) (Fin m₁) ℝ)).PosDef := PosDef.one.smul hδ
  have heq : separationSchurMatrix H A ρ δ θ =
      stabilizedSaddleMatrix
        (H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)) A (δ • 1) := by
    rw [separationSchurMatrix_def, stabilizedSaddleMatrix_def]
  rw [heq]
  exact isUnit_stabilizedSaddleMatrix_of_posDef htop hbot.posSemidef
    fun q _ hSq ↦ hbot.mulVec_injective (by simpa using hSq)

/-- Preconditioned Schur complement matrix $S(\Theta)^{-1} S(\widehat{\Theta})$. -/
noncomputable def precondSchurMatrix {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ θHat : Fin d₁ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin m₁) (Fin d₁ ⊕ Fin m₁) ℝ :=
  (separationSchurMatrix H A ρ δ θ)⁻¹ * separationSchurMatrix H A ρ δ θHat

/-- Definitional unfolding of `precondSchurMatrix`. -/
theorem precondSchurMatrix_def {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ θHat : Fin d₁ → ℝ) :
    precondSchurMatrix H A ρ δ θ θHat =
      (separationSchurMatrix H A ρ δ θ)⁻¹ * separationSchurMatrix H A ρ δ θHat := by rfl

@[simp, grind =]
theorem precondSchurMatrix_apply {d₁ m₁ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θ θHat : Fin d₁ → ℝ) (i j : Fin d₁ ⊕ Fin m₁) :
    precondSchurMatrix H A ρ δ θ θHat i j =
      ((separationSchurMatrix H A ρ δ θ)⁻¹ * separationSchurMatrix H A ρ δ θHat) i j := by rfl

/-- Every vector of the form `[0, u₂]` is an eigenvector of $S(\Theta)^{-1} S(\widehat{\Theta})$
with eigenvalue $\eta = 1$. -/
theorem precondSchurMatrix_mulVec_inr_zero {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i)
    (θHat : Fin d₁ → ℝ) (u₂ : Fin m₁ → ℝ) :
    precondSchurMatrix H A ρ δ θ θHat *ᵥ Sum.elim (0 : Fin d₁ → ℝ) u₂ =
      (1 : ℝ) • Sum.elim (0 : Fin d₁ → ℝ) u₂ := by
  have hunit := isUnit_separationSchurMatrix hH A hρ hδ hθ
  have hdet : IsUnit (separationSchurMatrix H A ρ δ θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have heq : separationSchurMatrix H A ρ δ θHat *ᵥ Sum.elim (0 : Fin d₁ → ℝ) u₂ =
      separationSchurMatrix H A ρ δ θ *ᵥ Sum.elim (0 : Fin d₁ → ℝ) u₂ := by
    rw [separationSchurMatrix_def, separationSchurMatrix_def,
      fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim]
    simp only [mulVec_zero]
  rw [precondSchurMatrix_def, ← mulVec_mulVec, heq, mulVec_mulVec, nonsing_inv_mul _ hdet,
    one_mulVec, one_smul]

/-- The geometric multiplicity of the eigenvalue $\eta = 1$ of $S(\Theta)^{-1} S(\widehat{\Theta})$
is at least $m_1$. -/
theorem finrank_eigenspace_one_precondSchurMatrix_ge {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i)
    (θHat : Fin d₁ → ℝ) :
    m₁ ≤ Module.finrank ℝ
      (Module.End.eigenspace (precondSchurMatrix H A ρ δ θ θHat).mulVecLin 1) := by
  let ι : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin d₁ ⊕ Fin m₁ → ℝ) :=
    { toFun := Sum.elim 0
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  have hinj : Function.Injective ι := fun u v huv ↦ funext fun j ↦ congr_fun huv (Sum.inr j)
  have hle : LinearMap.range ι ≤
      Module.End.eigenspace (precondSchurMatrix H A ρ δ θ θHat).mulVecLin 1 := by
    rintro _ ⟨u₂, rfl⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact precondSchurMatrix_mulVec_inr_zero hH A hρ hδ hθ θHat u₂
  calc m₁ = Fintype.card (Fin m₁) := (Fintype.card_fin m₁).symm
    _ = Module.finrank ℝ (Fin m₁ → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
    _ = Module.finrank ℝ (LinearMap.range ι) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℝ
        (Module.End.eigenspace (precondSchurMatrix H A ρ δ θ θHat).mulVecLin 1) :=
      Submodule.finrank_mono hle

/-- Rayleigh quotient representation for any eigenvalue $\eta \neq 1$ of
$S(\Theta)^{-1} S(\widehat{\Theta})$:
$\eta = 1 + \frac{\mathbf{u}_1^T D_A \mathbf{u}_1}{\mathbf{u}_1^T H_{A,\Theta,\delta,\rho}
\mathbf{u}_1}$ with $\mathbf{u}_1 \neq 0$ and $A \mathbf{u}_1 = \delta \mathbf{u}_2$. -/
theorem precondSchurMatrix_eigenvalue_eq_one_add_rayleigh {d₁ m₁ : ℕ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i)
    (θHat : Fin d₁ → ℝ) {u₁ : Fin d₁ → ℝ} {u₂ : Fin m₁ → ℝ}
    (hu : Sum.elim u₁ u₂ ≠ 0) {η : ℝ}
    (heig : precondSchurMatrix H A ρ δ θ θHat *ᵥ Sum.elim u₁ u₂ = η • Sum.elim u₁ u₂)
    (hη : η ≠ 1) :
    u₁ ≠ 0 ∧ A *ᵥ u₁ = δ • u₂ ∧
      η = 1 + (u₁ ⬝ᵥ (dampingDiffA ρ δ θHat θ *ᵥ u₁)) /
        (u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁)) := by
  have hunit := isUnit_separationSchurMatrix hH A hρ hδ hθ
  have hdet : IsUnit (separationSchurMatrix H A ρ δ θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hgen : separationSchurMatrix H A ρ δ θHat *ᵥ Sum.elim u₁ u₂ =
      η • (separationSchurMatrix H A ρ δ θ *ᵥ Sum.elim u₁ u₂) := by
    have hmul := congr_arg (separationSchurMatrix H A ρ δ θ *ᵥ ·) heig
    rwa [precondSchurMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul, mulVec_smul] at hmul
  rw [separationSchurMatrix_def, separationSchurMatrix_def,
    fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim, smul_sumElim, sumElim_eq_iff] at hgen
  rcases hgen with ⟨hrow1, hrow2⟩
  have hAu₁ : A *ᵥ u₁ = δ • u₂ := by
    have h1sub : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
    have hzero : (1 - η) • (A *ᵥ u₁ - δ • u₂) = 0 := by
      ext j
      have hj := congr_fun hrow2 j
      simp only [Pi.add_apply, Pi.smul_apply, neg_mulVec, smul_mulVec, one_mulVec,
        Pi.neg_apply, smul_eq_mul] at hj
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linarith
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left h1sub)
  have hu₁ : u₁ ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hAu₁
    have hu₂ : u₂ = 0 := (smul_eq_zero.mp hAu₁.symm).resolve_left hδ.ne'
    exact hu (by ext (i | j) <;> simp [h0, hu₂])
  have hu₂_eq : u₂ = (1 / δ) • (A *ᵥ u₁) := by
    rw [hAu₁, smul_smul, one_div_mul_cancel hδ.ne', one_smul]
  have hATu₂ : Aᵀ *ᵥ u₂ = ((1 / δ) • (Aᵀ * A)) *ᵥ u₁ := by
    rw [hu₂_eq, mulVec_smul, smul_mulVec, mulVec_mulVec]
  have hsplit : (H + ρ • 1 + diagonal (fun i ↦ (δ + (θHat i + ρ)⁻¹)⁻¹)) *ᵥ u₁ + Aᵀ *ᵥ u₂ =
      precondCongruenceMatrix H A ρ δ θ *ᵥ u₁ + dampingDiffA ρ δ θHat θ *ᵥ u₁ := by
    rw [hATu₂, precondCongruenceMatrix_def, dampingDiffA_def]
    ext i; simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, schurDiagScalar_def]; ring
  have hrhs : η • ((H + ρ • 1 + diagonal (fun i ↦ (δ + (θ i + ρ)⁻¹)⁻¹)) *ᵥ u₁ + Aᵀ *ᵥ u₂) =
      η • (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁) := by
    rw [hATu₂, precondCongruenceMatrix_def]
    congr 1; ext i; simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, schurDiagScalar_def]; ring
  rw [hsplit, hrhs] at hrow1
  have hDAu₁ : dampingDiffA ρ δ θHat θ *ᵥ u₁ =
      (η - 1) • (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁) := by
    ext i; have hi := congr_fun hrow1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hdot : u₁ ⬝ᵥ (dampingDiffA ρ δ θHat θ *ᵥ u₁) =
      (η - 1) * (u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁)) := by
    rw [hDAu₁, dotProduct_smul, smul_eq_mul]
  have hHA_pos : 0 < u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁) := by
    simpa only [star_trivial] using
      (posDef_precondCongruenceMatrix hH A hρ hδ hθ).dotProduct_mulVec_pos hu₁
  have hη_eq : η = 1 + (u₁ ⬝ᵥ (dampingDiffA ρ δ θHat θ *ᵥ u₁)) /
      (u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁)) := by
    rw [hdot, mul_div_cancel_right₀ _ hHA_pos.ne']; ring
  exact ⟨hu₁, hAu₁, hη_eq⟩

private lemma rayleigh_quotient_mem_Icc_sharp
    {a b c d x y : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x / y ∈ Set.Icc (min (a / c) (a / d)) (max (b / c) (b / d)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hc hy.1
  have hd_pos : 0 < d := lt_of_lt_of_le hc hcd
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right hx.1 hy_pos.le)
    rcases le_total 0 a with ha | ha
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left ha hy_pos hy.2)
    · refine (min_le_left _ _).trans ?_
      have hneg : (-a) / y ≤ (-a) / c :=
        div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hc hy.1
      rw [neg_div, neg_div] at hneg; linarith
  · refine (div_le_div_of_nonneg_right hx.2 hy_pos.le).trans ?_
    rcases le_total 0 b with hb | hb
    · exact (div_le_div_of_nonneg_left hb hc hy.1).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hneg : (-b) / d ≤ (-b) / y :=
        div_le_div_of_nonneg_left (neg_nonneg.mpr hb) hy_pos hy.2
      rw [neg_div, neg_div] at hneg; linarith

/-- Sharp closed spectral enclosure for all eigenvalues $\eta \neq 1$ of
$S(\Theta)^{-1} S(\widehat{\Theta})$:
$\eta \in [1 + \min(\lambda_{\min}(D_A)/\lambda_{\min}(H_A),
  \lambda_{\min}(D_A)/\lambda_{\max}(H_A)),
  1 + \max(\lambda_{\max}(D_A)/\lambda_{\min}(H_A),
  \lambda_{\max}(D_A)/\lambda_{\max}(H_A))]$. -/
theorem precondSchurMatrix_eigenvalue_mem_Icc_sharp {d₁ m₁ : ℕ} [Nonempty (Fin d₁)]
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) (θHat : Fin d₁ → ℝ)
    {u₁ : Fin d₁ → ℝ} {u₂ : Fin m₁ → ℝ} (hu : Sum.elim u₁ u₂ ≠ 0) {η : ℝ}
    (heig : precondSchurMatrix H A ρ δ θ θHat *ᵥ Sum.elim u₁ u₂ = η • Sum.elim u₁ u₂)
    (hη : η ≠ 1) :
    let hDA := isSymm_dampingDiffA ρ δ θHat θ
    let hHA := isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
    η ∈ Set.Icc
      (1 + min (hDA.minEigenvalue / hHA.minEigenvalue) (hDA.minEigenvalue / hHA.maxEigenvalue))
      (1 + max (hDA.maxEigenvalue / hHA.minEigenvalue)
        (hDA.maxEigenvalue / hHA.maxEigenvalue)) := by
  intro hDA hHA
  obtain ⟨hu₁, _, hη_eq⟩ :=
    precondSchurMatrix_eigenvalue_eq_one_add_rayleigh hH A hρ hδ hθ θHat hu heig hη
  have hHA_min_pos := (posDef_precondCongruenceMatrix hH A hρ hδ hθ).isSymm_minEigenvalue_pos
  have hnrm : 0 < u₁ ⬝ᵥ u₁ := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := u₁)).mpr hu₁
  let num : ℝ := (u₁ ⬝ᵥ (dampingDiffA ρ δ θHat θ *ᵥ u₁)) / (u₁ ⬝ᵥ u₁)
  let den : ℝ := (u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁)) / (u₁ ⬝ᵥ u₁)
  have hnum_mem : num ∈ Set.Icc hDA.minEigenvalue hDA.maxEigenvalue := by
    rw [Set.mem_Icc, le_div_iff₀ hnrm, div_le_iff₀ hnrm]
    exact ⟨hDA.minEigenvalue_mul_dotProduct_le u₁, hDA.dotProduct_mulVec_le_maxEigenvalue_mul u₁⟩
  have hden_mem : den ∈ Set.Icc hHA.minEigenvalue hHA.maxEigenvalue := by
    rw [Set.mem_Icc, le_div_iff₀ hnrm, div_le_iff₀ hnrm]
    exact ⟨hHA.minEigenvalue_mul_dotProduct_le u₁, hHA.dotProduct_mulVec_le_maxEigenvalue_mul u₁⟩
  have hdiv : (u₁ ⬝ᵥ (dampingDiffA ρ δ θHat θ *ᵥ u₁)) /
      (u₁ ⬝ᵥ (precondCongruenceMatrix H A ρ δ θ *ᵥ u₁)) = num / den := by
    simp only [num, den]; field_simp
  have hmem :=
    rayleigh_quotient_mem_Icc_sharp hHA_min_pos hHA.minEigenvalue_le_maxEigenvalue hnum_mem hden_mem
  rw [hη_eq, hdiv]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Closed spectral enclosure when $\lambda_{\min}(D_A) \geq 0$ on the interval
$[1 + \lambda_{\min}(D_A)/\lambda_{\max}(H_A),
  1 + \lambda_{\max}(D_A)/\lambda_{\min}(H_A)]$. -/
theorem precondSchurMatrix_eigenvalue_mem_Icc_of_nonneg {d₁ m₁ : ℕ} [Nonempty (Fin d₁)]
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) (θHat : Fin d₁ → ℝ)
    (hDA_nonneg : 0 ≤ (isSymm_dampingDiffA ρ δ θHat θ).minEigenvalue)
    {u₁ : Fin d₁ → ℝ} {u₂ : Fin m₁ → ℝ} (hu : Sum.elim u₁ u₂ ≠ 0) {η : ℝ}
    (heig : precondSchurMatrix H A ρ δ θ θHat *ᵥ Sum.elim u₁ u₂ = η • Sum.elim u₁ u₂)
    (hη : η ≠ 1) :
    let hDA := isSymm_dampingDiffA ρ δ θHat θ
    let hHA := isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
    η ∈ Set.Icc
      (1 + hDA.minEigenvalue / hHA.maxEigenvalue)
      (1 + hDA.maxEigenvalue / hHA.minEigenvalue) := by
  intro hDA hHA
  have hsharp := precondSchurMatrix_eigenvalue_mem_Icc_sharp hH A hρ hδ hθ θHat hu heig hη
  have hHA_min_pos := (posDef_precondCongruenceMatrix hH A hρ hδ hθ).isSymm_minEigenvalue_pos
  have hHA_le := hHA.minEigenvalue_le_maxEigenvalue
  have hDA_max_nonneg : 0 ≤ hDA.maxEigenvalue := hDA_nonneg.trans hDA.minEigenvalue_le_maxEigenvalue
  have hmin_eq : min (hDA.minEigenvalue / hHA.minEigenvalue)
      (hDA.minEigenvalue / hHA.maxEigenvalue) = hDA.minEigenvalue / hHA.maxEigenvalue :=
    min_eq_right (div_le_div_of_nonneg_left hDA_nonneg hHA_min_pos hHA_le)
  have hmax_eq : max (hDA.maxEigenvalue / hHA.minEigenvalue)
      (hDA.maxEigenvalue / hHA.maxEigenvalue) = hDA.maxEigenvalue / hHA.minEigenvalue :=
    max_eq_left (div_le_div_of_nonneg_left hDA_max_nonneg hHA_min_pos hHA_le)
  simpa only [hmin_eq, hmax_eq] using hsharp

/-- Closed spectral enclosure when $\theta_i \leq \widehat{\theta}_i$ for all $i$. -/
theorem precondSchurMatrix_eigenvalue_mem_Icc_of_le {d₁ m₁ : ℕ} [Nonempty (Fin d₁)]
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hH : H.PosSemidef) (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {θ θHat : Fin d₁ → ℝ} (hθ : ∀ i, 0 < θ i) (hθ_le : ∀ i, θ i ≤ θHat i)
    {u₁ : Fin d₁ → ℝ} {u₂ : Fin m₁ → ℝ} (hu : Sum.elim u₁ u₂ ≠ 0) {η : ℝ}
    (heig : precondSchurMatrix H A ρ δ θ θHat *ᵥ Sum.elim u₁ u₂ = η • Sum.elim u₁ u₂)
    (hη : η ≠ 1) :
    let hDA := isSymm_dampingDiffA ρ δ θHat θ
    let hHA := isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
    η ∈ Set.Icc
      (1 + hDA.minEigenvalue / hHA.maxEigenvalue)
      (1 + hDA.maxEigenvalue / hHA.minEigenvalue) := by
  have hDA_nonneg : 0 ≤ (isSymm_dampingDiffA ρ δ θHat θ).minEigenvalue := by
    refine (isSymm_dampingDiffA ρ δ θHat θ).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [zero_mul]
    have hpsd : (dampingDiffA ρ δ θHat θ).PosSemidef := PosSemidef.diagonal fun i ↦
      sub_nonneg.mpr ((schurDiagScalar_strictMono hρ hδ).monotoneOn
        (hθ i) (lt_of_lt_of_le (hθ i) (hθ_le i)) (hθ_le i))
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg c
  exact precondSchurMatrix_eigenvalue_mem_Icc_of_nonneg hH A hρ hδ hθ θHat hDA_nonneg hu heig hη

private lemma isSymm_minEigenvalue_congr {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h1 : M₁.IsSymm) (h2 : M₂.IsSymm) (heq : M₁ = M₂) :
    h1.minEigenvalue = h2.minEigenvalue := by subst heq; rfl

private lemma isSymm_maxEigenvalue_congr {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h1 : M₁.IsSymm) (h2 : M₂.IsSymm) (heq : M₁ = M₂) :
    h1.maxEigenvalue = h2.maxEigenvalue := by subst heq; rfl

private lemma diagonal_fin_one_eigenvalues (a : ℝ) :
    let M : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ ↦ a)
    let hM : M.IsSymm := isSymm_diagonal _
    hM.minEigenvalue = a ∧ hM.maxEigenvalue = a := by
  intro M hM
  have hquad : ∀ c : Fin 1 → ℝ, c ⬝ᵥ (M *ᵥ c) = a * (c ⬝ᵥ c) := fun c ↦ by
    simp [M, dotProduct, mulVec]; ring
  have hmin_ge : a ≤ hM.minEigenvalue :=
    hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ (hquad c).ge
  have hmax_le : hM.maxEigenvalue ≤ a :=
    hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ (hquad c).le
  have hle := hM.minEigenvalue_le_maxEigenvalue
  exact ⟨le_antisymm (hle.trans hmax_le) hmin_ge, le_antisymm hmax_le (hmin_ge.trans hle)⟩

private lemma diagonal_fin_two_eigenvalues {a b : ℝ} (hab : a ≤ b) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a, b]
    let hM : M.IsSymm := isSymm_diagonal _
    hM.minEigenvalue = a ∧ hM.maxEigenvalue = b := by
  intro M hM
  have hquad : ∀ c : Fin 2 → ℝ, c ⬝ᵥ (M *ᵥ c) = a * c 0 ^ 2 + b * c 1 ^ 2 := fun c ↦ by
    simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hmin : hM.minEigenvalue = a := by
    refine le_antisymm ?_ (hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
    · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
      have heig : M *ᵥ ![1, 0] = a • ![1, 0] := by
        ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]
      exact (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 1)]
  have hmax : hM.maxEigenvalue = b := by
    refine le_antisymm (hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
    · rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 0)]
    · have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 1
      have heig : M *ᵥ ![0, 1] = b • ![0, 1] := by
        ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]
      exact (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  exact ⟨hmin, hmax⟩

/-- Counterexample for $d_1 = 1, m_1 = 1$ showing that the open interval
$(1 + \lambda_{\min}(D_A)/\lambda_{\max}(H_A), 1 + \lambda_{\max}(D_A)/\lambda_{\min}(H_A))$
is empty while the eigenvalue $\eta = 21/20 \neq 1$ attains the closed endpoints. -/
theorem exists_counterexample_theorem2_open_endpoints :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (ρ δ : ℝ) (θ θHat : Fin 1 → ℝ) (u : Fin 1 ⊕ Fin 1 → ℝ) (η : ℝ)
      (hH : H.PosSemidef), 0 < ρ ∧ 0 < δ ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < θHat i) ∧
      u ≠ 0 ∧ precondSchurMatrix H A ρ δ θ θHat *ᵥ u = η • u ∧ η ≠ 1 ∧
      let hDA := isSymm_dampingDiffA ρ δ θHat θ
      let hHA := isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
      Set.Ioo
        (1 + hDA.minEigenvalue / hHA.maxEigenvalue)
        (1 + hDA.maxEigenvalue / hHA.minEigenvalue) = ∅ ∧
      η ∉ Set.Ioo
        (1 + hDA.minEigenvalue / hHA.maxEigenvalue)
        (1 + hDA.maxEigenvalue / hHA.minEigenvalue) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let θ : Fin 1 → ℝ := fun _ ↦ 1
  let θHat : Fin 1 → ℝ := fun _ ↦ 3
  let u : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  have hH : H.PosSemidef := PosSemidef.zero
  have hθ : ∀ i, 0 < θ i := fun _ ↦ zero_lt_one
  have hθHat : ∀ i, 0 < θHat i := fun _ ↦ by norm_num
  refine ⟨H, A, 1, 1, θ, θHat, u, 21 / 20, hH, zero_lt_one, zero_lt_one, hθ, hθHat,
    ?_, ?_, by norm_num, ?_⟩
  · intro h0; have h := congr_fun h0 (Sum.inl 0); simp [u] at h
  · have hunit := isUnit_separationSchurMatrix hH A zero_lt_one zero_lt_one hθ
    have hdet : IsUnit (separationSchurMatrix H A 1 1 θ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hgen : separationSchurMatrix H A 1 1 θHat *ᵥ u =
        ((21 : ℝ) / 20) • (separationSchurMatrix H A 1 1 θ *ᵥ u) := by
      rw [separationSchurMatrix_def, separationSchurMatrix_def,
        fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim, smul_sumElim, sumElim_eq_iff]
      constructor
      · ext i; fin_cases i
        simp [H, A, θ, θHat, mulVec, dotProduct, Matrix.one_apply]; norm_num
      · ext i; fin_cases i
        simp [A, mulVec, dotProduct, Matrix.one_apply]
    rw [precondSchurMatrix_def, ← mulVec_mulVec, hgen, mulVec_smul, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec]
  · intro hDA hHA
    have hDA_eq : dampingDiffA 1 1 θHat θ = diagonal (fun _ ↦ (2 : ℝ) / 15) := by
      ext i j; fin_cases i; fin_cases j
      simp [dampingDiffA, θ, θHat, schurDiagScalar]; norm_num
    have hHA_eq : precondCongruenceMatrix H A 1 1 θ = diagonal (fun _ ↦ (8 : ℝ) / 3) := by
      ext i j; fin_cases i; fin_cases j
      simp [precondCongruenceMatrix, H, A, θ, schurDiagScalar]; norm_num
    have hDA_eig := diagonal_fin_one_eigenvalues ((2 : ℝ) / 15)
    have hHA_eig := diagonal_fin_one_eigenvalues ((8 : ℝ) / 3)
    rw [isSymm_minEigenvalue_congr hDA (isSymm_diagonal _) hDA_eq,
      isSymm_maxEigenvalue_congr hDA (isSymm_diagonal _) hDA_eq,
      isSymm_minEigenvalue_congr hHA (isSymm_diagonal _) hHA_eq,
      isSymm_maxEigenvalue_congr hHA (isSymm_diagonal _) hHA_eq,
      hDA_eig.1, hDA_eig.2, hHA_eig.1, hHA_eig.2, Set.Ioo_self]
    exact ⟨rfl, Set.notMem_empty _⟩

/-- Counterexample for $d_1 = 2, m_1 = 1$ showing that when $\lambda_{\min}(D_A) < 0$, the
eigenvalue $\eta = 25/27 \neq 1$ lies strictly below
$1 + \lambda_{\min}(D_A) / \lambda_{\max}(H_{A,\Theta,\delta,\rho}) = 53/55$. -/
theorem exists_counterexample_theorem2_neg_eigenvalue :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (ρ δ : ℝ) (θ θHat : Fin 2 → ℝ) (u : Fin 2 ⊕ Fin 1 → ℝ) (η : ℝ)
      (hH : H.PosSemidef), 0 < ρ ∧ 0 < δ ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < θHat i) ∧
      u ≠ 0 ∧ precondSchurMatrix H A ρ δ θ θHat *ᵥ u = η • u ∧ η ≠ 1 ∧
      let hDA := isSymm_dampingDiffA ρ δ θHat θ
      let hHA := isSymm_precondCongruenceMatrix hH.isHermitian.isSymm A ρ δ θ
      hDA.minEigenvalue < 0 ∧
      η < 1 + hDA.minEigenvalue / hHA.maxEigenvalue := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let θ : Fin 2 → ℝ := ![3, 1]
  let θHat : Fin 2 → ℝ := ![1, 3]
  let u : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0] ![0]
  have hH : H.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hθ : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθHat : ∀ i, 0 < θHat i := fun i ↦ by fin_cases i <;> norm_num [θHat]
  refine ⟨H, A, 1, 1, θ, θHat, u, 25 / 27, hH, zero_lt_one, zero_lt_one, hθ, hθHat,
    ?_, ?_, by norm_num, ?_⟩
  · intro h0; have h := congr_fun h0 (Sum.inl 0); simp [u] at h
  · have hunit := isUnit_separationSchurMatrix hH A zero_lt_one zero_lt_one hθ
    have hdet : IsUnit (separationSchurMatrix H A 1 1 θ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hgen : separationSchurMatrix H A 1 1 θHat *ᵥ u =
        ((25 : ℝ) / 27) • (separationSchurMatrix H A 1 1 θ *ᵥ u) := by
      rw [separationSchurMatrix_def, separationSchurMatrix_def,
        fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim, smul_sumElim, sumElim_eq_iff]
      constructor
      · ext i; fin_cases i
        · simp [H, A, θ, θHat, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        · simp [H, A, θ, θHat, mulVec, dotProduct, Fin.sum_univ_two]
      · ext j; fin_cases j
        simp [A, mulVec, dotProduct]
    rw [precondSchurMatrix_def, ← mulVec_mulVec, hgen, mulVec_smul, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec]
  · intro hDA hHA
    have hDA_eq : dampingDiffA 1 1 θHat θ = diagonal ![-2 / 15, 2 / 15] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [dampingDiffA, θ, θHat, schurDiagScalar] <;> norm_num
    have hHA_eq : precondCongruenceMatrix H A 1 1 θ = diagonal ![9 / 5, 11 / 3] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [precondCongruenceMatrix, H, A, θ, Matrix.mul_apply, schurDiagScalar] <;>
        norm_num
    have hDA_min := (diagonal_fin_two_eigenvalues (by norm_num : (-2 : ℝ) / 15 ≤ 2 / 15)).1
    have hHA_max := (diagonal_fin_two_eigenvalues (by norm_num : (9 : ℝ) / 5 ≤ 11 / 3)).2
    rw [isSymm_minEigenvalue_congr hDA (isSymm_diagonal _) hDA_eq,
      isSymm_maxEigenvalue_congr hHA (isSymm_diagonal _) hHA_eq, hDA_min, hHA_max]
    norm_num

end PreconditionedSchurSpectrum

end Papers.arxiv_2205_01775

end
