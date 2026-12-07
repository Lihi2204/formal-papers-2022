module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2209_10575.Model

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Derivatives and Hessian Factorization of the Marginalized LME Log-Likelihood

Smoothness, exact first-order gradients, second-order partial derivative blocks, Fréchet
derivatives, and block-factored Hessian representations for the diagonal-covariance marginalized
negative log-likelihood $\mathcal{L}(\beta, \gamma)$ of a linear mixed-effects model
(Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v2`, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2209_10575.lmePosDefDomain`,
  `Papers.arxiv_2209_10575.nonnegCone_subset_lmePosDefDomain`,
  `Papers.arxiv_2209_10575.isOpen_lmePosDefDomain`,
  `Papers.arxiv_2209_10575.convex_lmePosDefDomain`: open convex positive-definite locus
  $\{(\beta, \gamma) \mid \forall i,\, \Omega_i(\gamma) \succ 0\}$.
- `Papers.arxiv_2209_10575.gradBetaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.gradGammaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.gradLmeDiagNegLogLik`: partial and joint gradients of
  $\mathcal{L}(\beta, \gamma)$.
- `Papers.arxiv_2209_10575.hessBetaBetaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.hessBetaGammaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.hessGammaBetaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.hessGammaGammaLmeNegLogLik`,
  `Papers.arxiv_2209_10575.hessLmeDiagNegLogLik`: second partial derivative matrices and full
  $(p + q) \times (p + q)$ block Hessian matrix.
- `Papers.arxiv_2209_10575.contDiffOn_lmeDiagNegLogLik`,
  `Papers.arxiv_2209_10575.hasFDerivAt_lmeDiagNegLogLik`,
  `Papers.arxiv_2209_10575.hasGradientAt_lmeDiagNegLogLik`,
  `Papers.arxiv_2209_10575.contDiffOn_gradLmeDiagNegLogLik`,
  `Papers.arxiv_2209_10575.hasFDerivAt_gradLmeDiagNegLogLik`: smoothness and first/second
  derivative theorems on `lmePosDefDomain`.
- `Papers.arxiv_2209_10575.lmeHessScale`,
  `Papers.arxiv_2209_10575.hessLmeDiagNegLogLik_eq_sum_factored`,
  `Papers.arxiv_2209_10575.hessLmeDiagNegLogLik_eq_sum_gram`: factored block-Hessian identity.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set Topology
open scoped ComplexOrder Gradient

section ModelDeclarations

variable {r : WithTop ℕ∞} {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-! ### Open Positive-Definite Domain -/

/-- Open positive-definite domain $\{(\beta, \gamma) \in \mathbb{R}^p \times \mathbb{R}^q \mid
\forall i,\, \Omega_i(\mathrm{Diag}(\gamma)) \succ 0\}$. -/
def lmePosDefDomain : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  {w | ∀ i, (omegaDiag (Z i) (Λ i) w.2).PosDef}

/-- Definitional unfolding of `lmePosDefDomain`. -/
theorem lmePosDefDomain_def :
    lmePosDefDomain (p := p) n Z Λ =
      {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) |
        ∀ i, (omegaDiag (Z i) (Λ i) w.2).PosDef} := by rfl

/-- Membership characterization for `lmePosDefDomain`. -/
@[simp, grind =]
theorem mem_lmePosDefDomain_iff (w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    w ∈ lmePosDefDomain n Z Λ ↔ ∀ i, (omegaDiag (Z i) (Λ i) w.2).PosDef := by rfl

/-- Any point in `lmePosDefDomain n Z Λ` forces every baseline covariance `Λ i` to be symmetric. -/
theorem isSymm_lambda_of_mem_lmePosDefDomain
    {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hw : w ∈ lmePosDefDomain n Z Λ) (i : Fin m) : (Λ i).IsSymm := by
  have hsymm : (omegaDiag (Z i) (Λ i) w.2).IsSymm := (hw i).isHermitian.isSymm
  rw [Matrix.IsSymm, omegaDiag_def, omegaMat_transpose, Matrix.diagonal_transpose,
    omegaMat_def] at hsymm
  exact add_left_cancel hsymm

/-- `nonnegCone p q` is contained in `lmePosDefDomain n Z Λ` when every `Λ i` is `PosDef`. -/
theorem nonnegCone_subset_lmePosDefDomain (hΛ : ∀ i, (Λ i).PosDef) :
    nonnegCone p q ⊆ lmePosDefDomain n Z Λ :=
  fun w hw i ↦ posDef_omegaDiag (Z i) (Λ i) w.2 (hΛ i) hw

/-- Openness of `lmePosDefDomain n Z Λ`. -/
theorem isOpen_lmePosDefDomain : IsOpen (lmePosDefDomain (p := p) n Z Λ) := by
  rw [lmePosDefDomain_def, isOpen_iff_mem_nhds]
  intro w₀ hw₀
  have hΛ : ∀ i, (Λ i).IsSymm := isSymm_lambda_of_mem_lmePosDefDomain n Z Λ hw₀
  refine Filter.eventually_all.mpr fun i ↦ ?_
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      omegaDiag (Z i) (Λ i) w.2 :=
    continuous_omegaDiag.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
  have hquad_open := TauCeti.isOpen_setOfPred_re_dotProduct_pos (𝕜 := ℝ) (ι := Fin (n i))
  have hmem₀ : omegaDiag (Z i) (Λ i) w₀.2 ∈ {M : Matrix (Fin (n i)) (Fin (n i)) ℝ |
      ∀ x : Fin (n i) → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
    fun x hx ↦ by simpa only [RCLike.re_to_real] using (hw₀ i).dotProduct_mulVec_pos hx
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hquad_open.mem_nhds hmem₀)] with w hw
  have hHerm : (omegaDiag (Z i) (Λ i) w.2).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, omegaDiag_def]
    exact omegaMat_isSymm (Z i) (Λ i) (Matrix.diagonal w.2) (hΛ i) (Matrix.isSymm_diagonal _)
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ by
    simpa only [RCLike.re_to_real] using hw x hx

private lemma diagonal_ofLp_add {q : ℕ} (x y : EuclideanSpace ℝ (Fin q)) :
    Matrix.diagonal (x + y).ofLp = Matrix.diagonal x.ofLp + Matrix.diagonal y.ofLp := by
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma diagonal_ofLp_smul {q : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    Matrix.diagonal (c • x).ofLp = c • Matrix.diagonal x.ofLp := by
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma mul_smul_mul_transpose {k q : ℕ} (Z₀ : Matrix (Fin k) (Fin q) ℝ)
    (c : ℝ) (D : Matrix (Fin q) (Fin q) ℝ) : Z₀ * (c • D) * Z₀ᵀ = c • (Z₀ * D * Z₀ᵀ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Convexity of `lmePosDefDomain n Z Λ`. -/
theorem convex_lmePosDefDomain : Convex ℝ (lmePosDefDomain (p := p) n Z Λ) := by
  intro x hx y hy a b ha hb hab i
  have haff : omegaDiag (Z i) (Λ i) (a • x + b • y).2 =
      a • omegaDiag (Z i) (Λ i) x.2 + b • omegaDiag (Z i) (Λ i) y.2 := by
    rw [omegaDiag_def, omegaMat_def, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      diagonal_ofLp_add, diagonal_ofLp_smul, diagonal_ofLp_smul, Matrix.mul_add, Matrix.add_mul,
      mul_smul_mul_transpose, mul_smul_mul_transpose]
    nth_rw 1 [← one_smul ℝ (Λ i), ← hab, add_smul]
    simp only [omegaDiag_def, omegaMat_def, smul_add]; abel
  rw [haff]
  exact TauCeti.convex_setOfPred_posDef (𝕜 := ℝ) (hx i) (hy i) ha hb hab

/-! ### First and Second Partial Derivative Operators and Matrices -/

/-- Partial gradient $\nabla_\beta \mathcal{L}(\beta, \gamma) =
\sum_{i=1}^m X_i^T \Omega_i(\gamma)^{-1} (X_i \beta - Y_i)$. -/
noncomputable def gradBetaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (∑ i : Fin m,
    (X i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp)))

/-- Definitional unfolding of `gradBetaLmeNegLogLik`. -/
theorem gradBetaLmeNegLogLik_def (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    gradBetaLmeNegLogLik n X Z Y Λ β γ =
      WithLp.toLp 2 (∑ i : Fin m,
        (X i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) := by rfl

/-- Coordinatewise evaluation of `gradBetaLmeNegLogLik`. -/
@[simp, grind =]
theorem gradBetaLmeNegLogLik_apply (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q))
    (j : Fin p) :
    gradBetaLmeNegLogLik n X Z Y Λ β γ j = ∑ i : Fin m,
      ((X i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) j := by
  simp [gradBetaLmeNegLogLik_def]

/-- Partial gradient $\nabla_\gamma \mathcal{L}(\beta, \gamma) =
\frac{1}{2} \sum_{i=1}^m (\mathrm{diag}(Z_i^T \Omega_i(\gamma)^{-1} Z_i) -
(Z_i^T \Omega_i(\gamma)^{-1}(X_i \beta - Y_i))^{\circ 2})$. -/
noncomputable def gradGammaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • ∑ i : Fin m,
    (Matrix.diag ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) -
      ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) ^ 2))

/-- Definitional unfolding of `gradGammaLmeNegLogLik`. -/
theorem gradGammaLmeNegLogLik_def (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    gradGammaLmeNegLogLik n X Z Y Λ β γ =
      WithLp.toLp 2 ((1 / 2 : ℝ) • ∑ i : Fin m,
        (Matrix.diag ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) -
          ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) ^ 2)) := by rfl

/-- Coordinatewise evaluation of `gradGammaLmeNegLogLik`. -/
@[simp, grind =]
theorem gradGammaLmeNegLogLik_apply (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q))
    (j : Fin q) :
    gradGammaLmeNegLogLik n X Z Y Λ β γ j = (1 / 2 : ℝ) * ∑ i : Fin m,
      (((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) j j -
        (((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) j) ^ 2) := by
  simp [gradGammaLmeNegLogLik_def]

/-- Joint gradient pair $\nabla \mathcal{L}(\beta, \gamma) =
(\nabla_\beta \mathcal{L}(\beta, \gamma), \nabla_\gamma \mathcal{L}(\beta, \gamma))$. -/
noncomputable def gradLmeDiagNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
  (gradBetaLmeNegLogLik n X Z Y Λ β γ, gradGammaLmeNegLogLik n X Z Y Λ β γ)

/-- Definitional unfolding of `gradLmeDiagNegLogLik`. -/
theorem gradLmeDiagNegLogLik_def (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    gradLmeDiagNegLogLik n X Z Y Λ β γ =
      (gradBetaLmeNegLogLik n X Z Y Λ β γ, gradGammaLmeNegLogLik n X Z Y Λ β γ) := by rfl

/-- First component of `gradLmeDiagNegLogLik`. -/
@[simp, grind =]
theorem gradLmeDiagNegLogLik_fst (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    (gradLmeDiagNegLogLik n X Z Y Λ β γ).1 = gradBetaLmeNegLogLik n X Z Y Λ β γ := by rfl

/-- Second component of `gradLmeDiagNegLogLik`. -/
@[simp, grind =]
theorem gradLmeDiagNegLogLik_snd (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    (gradLmeDiagNegLogLik n X Z Y Λ β γ).2 = gradGammaLmeNegLogLik n X Z Y Λ β γ := by rfl

/-- Pure $\beta\beta$ second partial derivative matrix
$\nabla_{\beta\beta} \mathcal{L}(\beta, \gamma) = \sum_{i=1}^m X_i^T \Omega_i(\gamma)^{-1} X_i$. -/
noncomputable def hessBetaBetaLmeNegLogLik (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin m, (X i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * X i

/-- Definitional unfolding of `hessBetaBetaLmeNegLogLik`. -/
theorem hessBetaBetaLmeNegLogLik_def (γ : EuclideanSpace ℝ (Fin q)) :
    hessBetaBetaLmeNegLogLik n X Z Λ γ =
      ∑ i : Fin m, (X i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * X i := by rfl

/-- Entrywise evaluation of `hessBetaBetaLmeNegLogLik`. -/
@[simp, grind =]
theorem hessBetaBetaLmeNegLogLik_apply (γ : EuclideanSpace ℝ (Fin q)) (j k : Fin p) :
    hessBetaBetaLmeNegLogLik n X Z Λ γ j k =
      ∑ i : Fin m, ((X i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * X i) j k := by
  simp [hessBetaBetaLmeNegLogLik_def, Matrix.sum_apply]

/-- Mixed $\beta\gamma$ second partial derivative matrix
$\nabla_{\beta\gamma} \mathcal{L}(\beta, \gamma) =
-\sum_{i=1}^m \mathrm{Diag}(Z_i^T \Omega_i(\gamma)^{-1}(X_i \beta - Y_i))
Z_i^T \Omega_i(\gamma)^{-1} X_i \in \mathbb{R}^{q \times p}$. -/
noncomputable def hessBetaGammaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin p) ℝ :=
  -∑ i : Fin m,
    Matrix.diagonal ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) *
      (Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * X i

/-- Definitional unfolding of `hessBetaGammaLmeNegLogLik`. -/
theorem hessBetaGammaLmeNegLogLik_def
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    hessBetaGammaLmeNegLogLik n X Z Y Λ β γ = -∑ i : Fin m,
      Matrix.diagonal ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) *
        (Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * X i := by rfl

/-- Mixed $\gamma\beta$ second partial derivative matrix
$\nabla_{\gamma\beta} \mathcal{L}(\beta, \gamma) =
(\nabla_{\beta\gamma} \mathcal{L}(\beta, \gamma))^T \in \mathbb{R}^{p \times q}$. -/
noncomputable def hessGammaBetaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : Matrix (Fin p) (Fin q) ℝ :=
  (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)ᵀ

/-- Definitional unfolding of `hessGammaBetaLmeNegLogLik`. -/
theorem hessGammaBetaLmeNegLogLik_def
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    hessGammaBetaLmeNegLogLik n X Z Y Λ β γ = (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)ᵀ := by rfl

/-- Transpose of `hessBetaGammaLmeNegLogLik` is `hessGammaBetaLmeNegLogLik`. -/
@[simp, grind =]
theorem transpose_hessBetaGammaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)ᵀ = hessGammaBetaLmeNegLogLik n X Z Y Λ β γ := by rfl

/-- Transpose of `hessGammaBetaLmeNegLogLik` is `hessBetaGammaLmeNegLogLik`. -/
@[simp, grind =]
theorem transpose_hessGammaBetaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ = hessBetaGammaLmeNegLogLik n X Z Y Λ β γ := by
  rw [hessGammaBetaLmeNegLogLik_def, Matrix.transpose_transpose]

/-- Pure $\gamma\gamma$ second partial derivative matrix
$\nabla_{\gamma\gamma} \mathcal{L}(\beta, \gamma) = \sum_{i=1}^m \left(
(Z_i^T \Omega_i^{-1}(X_i \beta - Y_i)(X_i \beta - Y_i)^T \Omega_i^{-1} Z_i) \circ
(Z_i^T \Omega_i^{-1} Z_i) - \frac{1}{2} (Z_i^T \Omega_i^{-1} Z_i)^{\circ 2}\right)$. -/
noncomputable def hessGammaGammaLmeNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin q) ℝ :=
  ∑ i : Fin m,
    (Matrix.hadamard
      ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ *
        Matrix.vecMulVec (X i *ᵥ β.ofLp - (Y i).ofLp) (X i *ᵥ β.ofLp - (Y i).ofLp) *
        (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
      ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) -
    (1 / 2 : ℝ) • Matrix.hadamard
      ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
      ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i))

/-- Definitional unfolding of `hessGammaGammaLmeNegLogLik`. -/
theorem hessGammaGammaLmeNegLogLik_def
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    hessGammaGammaLmeNegLogLik n X Z Y Λ β γ = ∑ i : Fin m,
      (Matrix.hadamard
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ *
          Matrix.vecMulVec (X i *ᵥ β.ofLp - (Y i).ofLp) (X i *ᵥ β.ofLp - (Y i).ofLp) *
          (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) -
      (1 / 2 : ℝ) • Matrix.hadamard
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)) := by rfl

/-- Full $(p + q) \times (p + q)$ block Hessian matrix $\nabla^2 \mathcal{L}(\beta, \gamma)$
indexed by `Fin p ⊕ Fin q`. -/
noncomputable def hessLmeDiagNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (hessBetaBetaLmeNegLogLik n X Z Λ γ) (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)
    (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ) (hessGammaGammaLmeNegLogLik n X Z Y Λ β γ)

/-- Definitional unfolding of `hessLmeDiagNegLogLik`. -/
theorem hessLmeDiagNegLogLik_def (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    hessLmeDiagNegLogLik n X Z Y Λ β γ =
      Matrix.fromBlocks (hessBetaBetaLmeNegLogLik n X Z Λ γ)
        (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ) (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)
        (hessGammaGammaLmeNegLogLik n X Z Y Λ β γ) := by rfl

end ModelDeclarations

/-- Groupwise block scaling matrix $S_i = \mathrm{Diag}(I_p,
\mathrm{Diag}(Z_i^T \Omega_i(\gamma)^{-1}(X_i \beta - Y_i)))$ in the factored Hessian. -/
noncomputable def lmeHessScale {k p q : ℕ} (X : Matrix (Fin k) (Fin p) ℝ)
    (Z : Matrix (Fin k) (Fin q) ℝ) (Y : EuclideanSpace ℝ (Fin k)) (Λ : Matrix (Fin k) (Fin k) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
    (Matrix.diagonal (Zᵀ *ᵥ ((omegaDiag Z Λ γ)⁻¹ *ᵥ (X *ᵥ β.ofLp - Y.ofLp))))

/-- Definitional unfolding of `lmeHessScale`. -/
theorem lmeHessScale_def {k p q : ℕ} (X : Matrix (Fin k) (Fin p) ℝ)
    (Z : Matrix (Fin k) (Fin q) ℝ) (Y : EuclideanSpace ℝ (Fin k)) (Λ : Matrix (Fin k) (Fin k) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    lmeHessScale X Z Y Λ β γ = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
      (Matrix.diagonal (Zᵀ *ᵥ ((omegaDiag Z Λ γ)⁻¹ *ᵥ (X *ᵥ β.ofLp - Y.ofLp)))) := by rfl

/-- Symmetry of `lmeHessScale`. -/
@[simp, grind =]
theorem lmeHessScale_transpose {k p q : ℕ} (X : Matrix (Fin k) (Fin p) ℝ)
    (Z : Matrix (Fin k) (Fin q) ℝ) (Y : EuclideanSpace ℝ (Fin k)) (Λ : Matrix (Fin k) (Fin k) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    (lmeHessScale X Z Y Λ β γ)ᵀ = lmeHessScale X Z Y Λ β γ := by
  simp [lmeHessScale_def, Matrix.fromBlocks_transpose]

/-! ### Algebraic Identities and Factored Hessian Representation -/

private lemma isSymm_omegaDiag_inv {k q : ℕ} (Z : Matrix (Fin k) (Fin q) ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (γ : EuclideanSpace ℝ (Fin q)) (hΛ : Λ.IsSymm) :
    (omegaDiag Z Λ γ)⁻¹.IsSymm := by
  have hsymm : (omegaDiag Z Λ γ)ᵀ = omegaDiag Z Λ γ := by
    rw [omegaDiag_def]
    exact omegaMat_isSymm Z Λ (Matrix.diagonal γ) hΛ (Matrix.isSymm_diagonal _)
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm]

/-- Entrywise Hadamard product of `vecMulVec y z` with `A` equals `diagonal y * A * diagonal z`. -/
theorem hadamard_vecMulVec_eq_diagonal_mul_diagonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (y : m → ℝ) (z : n → ℝ) (A : Matrix m n ℝ) :
    Matrix.hadamard (Matrix.vecMulVec y z) A = Matrix.diagonal y * A * Matrix.diagonal z := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]; ring

private lemma mul_vecMulVec_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (u v : m → ℝ) (B : Matrix m n ℝ) :
    A * Matrix.vecMulVec u v * B = Matrix.vecMulVec (A *ᵥ u) (v ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct]
  calc ∑ b, (∑ a, A i a * (u a * v b)) * B b j
      = ∑ b, ∑ a, (A i a * u a) * (v b * B b j) := Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (∑ a, A i a * u a) * ∑ b, v b * B b j := by simp only [Finset.mul_sum, Finset.sum_mul]

section FactoredHessian

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Diagonal-scaling form of `hessGammaGammaLmeNegLogLik` when every `Λ i` is symmetric. -/
theorem hessGammaGammaLmeNegLogLik_eq_diagonal_mul
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) (hΛ : ∀ i, (Λ i).IsSymm) :
    hessGammaGammaLmeNegLogLik n X Z Y Λ β γ = ∑ i : Fin m,
      (Matrix.diagonal
          ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) *
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i) *
        Matrix.diagonal
          ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) γ)⁻¹ *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))) -
      (1 / 2 : ℝ) • Matrix.hadamard
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)) := by
  rw [hessGammaGammaLmeNegLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  set Ωinv := (omegaDiag (Z i) (Λ i) γ)⁻¹
  set r := X i *ᵥ β.ofLp - (Y i).ofLp
  have hΩsymm : Ωinvᵀ = Ωinv := isSymm_omegaDiag_inv (Z i) (Λ i) γ (hΛ i)
  have houter : (Z i)ᵀ * Ωinv * Matrix.vecMulVec r r * Ωinv * Z i =
      Matrix.vecMulVec ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) := by
    calc (Z i)ᵀ * Ωinv * Matrix.vecMulVec r r * Ωinv * Z i
        = ((Z i)ᵀ * Ωinv) * Matrix.vecMulVec r r * (Ωinv * Z i) := by simp only [Matrix.mul_assoc]
      _ = Matrix.vecMulVec (((Z i)ᵀ * Ωinv) *ᵥ r) (r ᵥ* (Ωinv * Z i)) := mul_vecMulVec_mul _ _ _ _
      _ = Matrix.vecMulVec ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) := by
          have hv : r ᵥ* (Ωinv * Z i) = (Z i)ᵀ *ᵥ (Ωinv *ᵥ r) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hΩsymm, Matrix.mulVec_mulVec]
          rw [← Matrix.mulVec_mulVec, hv]
  rw [houter, hadamard_vecMulVec_eq_diagonal_mul_diagonal]

/-- Factored block representation of $\nabla^2 \mathcal{L}(\beta, \gamma)$ when each `Λ i` is
symmetric. -/
theorem hessLmeDiagNegLogLik_eq_sum_factored
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) (hΛ : ∀ i, (Λ i).IsSymm) :
    hessLmeDiagNegLogLik n X Z Y Λ β γ = ∑ i : Fin m,
      ((lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)ᵀ * Matrix.fromRows (X i)ᵀ (-(Z i)ᵀ) *
        (omegaDiag (Z i) (Λ i) γ)⁻¹ * Matrix.fromCols (X i) (-Z i) *
        lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ -
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        ((1 / 2 : ℝ) • Matrix.hadamard
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i))) := by
  have hsum_blocks : ∀ (A : Fin m → Matrix (Fin p) (Fin p) ℝ)
      (B : Fin m → Matrix (Fin p) (Fin q) ℝ) (C : Fin m → Matrix (Fin q) (Fin p) ℝ)
      (D : Fin m → Matrix (Fin q) (Fin q) ℝ),
      Matrix.fromBlocks (∑ i, A i) (∑ i, B i) (∑ i, C i) (∑ i, D i) =
        ∑ i, Matrix.fromBlocks (A i) (B i) (C i) (D i) := fun A B C D ↦ by
    ext (_ | _) (_ | _) <;> simp [Matrix.sum_apply]
  have hfb_sub : ∀ (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin q) ℝ)
      (C₁ : Matrix (Fin q) (Fin p) ℝ) (D₁ D₂ : Matrix (Fin q) (Fin q) ℝ),
      Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks 0 0 0 D₂ =
        Matrix.fromBlocks A₁ B₁ C₁ (D₁ - D₂) := fun _ _ _ _ _ ↦ by ext (_ | _) (_ | _) <;> simp
  rw [hessLmeDiagNegLogLik_def, hessBetaBetaLmeNegLogLik_def, hessGammaBetaLmeNegLogLik_def,
    hessBetaGammaLmeNegLogLik_def, hessGammaGammaLmeNegLogLik_eq_diagonal_mul n X Z Y Λ β γ hΛ,
    Matrix.transpose_neg, Matrix.transpose_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, hsum_blocks]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Ωinv := (omegaDiag (Z i) (Λ i) γ)⁻¹
  set v := (Z i)ᵀ *ᵥ (Ωinv *ᵥ (X i *ᵥ β.ofLp - (Y i).ofLp))
  have hΩsymm : Ωinvᵀ = Ωinv := isSymm_omegaDiag_inv (Z i) (Λ i) γ (hΛ i)
  rw [lmeHessScale_transpose, lmeHessScale_def]
  have hleft : Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (Matrix.diagonal v) *
      Matrix.fromRows (X i)ᵀ (-(Z i)ᵀ) * Ωinv =
      Matrix.fromRows ((X i)ᵀ * Ωinv) (-(Matrix.diagonal v * (Z i)ᵀ * Ωinv)) := by
    simp only [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, neg_zero,
      add_zero, zero_add, Matrix.mul_neg, Matrix.fromRows_mul, Matrix.neg_mul]
  have hright : Matrix.fromCols (X i) (-Z i) *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (Matrix.diagonal v) =
      Matrix.fromCols (X i) (-(Z i * Matrix.diagonal v)) := by
    simp only [Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul]
  rw [Matrix.mul_assoc _ (Matrix.fromCols (X i) (-Z i)) _, hleft, hright,
    Matrix.fromRows_mul_fromCols, hfb_sub]
  congr 1
  · simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      hΩsymm, Matrix.mul_neg, Matrix.mul_assoc]
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Factored block representation of `hessLmeDiagNegLogLik` at any point of `lmePosDefDomain`. -/
theorem hessLmeDiagNegLogLik_eq_sum_factored_of_mem
    {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)} (hw : w ∈ lmePosDefDomain n Z Λ) :
    hessLmeDiagNegLogLik n X Z Y Λ w.1 w.2 = ∑ i : Fin m,
      ((lmeHessScale (X i) (Z i) (Y i) (Λ i) w.1 w.2)ᵀ * Matrix.fromRows (X i)ᵀ (-(Z i)ᵀ) *
        (omegaDiag (Z i) (Λ i) w.2)⁻¹ * Matrix.fromCols (X i) (-Z i) *
        lmeHessScale (X i) (Z i) (Y i) (Λ i) w.1 w.2 -
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        ((1 / 2 : ℝ) • Matrix.hadamard
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w.2)⁻¹ * Z i)
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w.2)⁻¹ * Z i))) :=
  hessLmeDiagNegLogLik_eq_sum_factored n X Z Y Λ w.1 w.2
    (isSymm_lambda_of_mem_lmePosDefDomain n Z Λ hw)

/-- Congruent Gram-minus-Hadamard form of `hessLmeDiagNegLogLik`. -/
theorem hessLmeDiagNegLogLik_eq_sum_gram
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) (hΛ : ∀ i, (Λ i).IsSymm) :
    hessLmeDiagNegLogLik n X Z Y Λ β γ = ∑ i : Fin m,
      ((Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)ᵀ *
        (omegaDiag (Z i) (Λ i) γ)⁻¹ *
        (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ) -
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        ((1 / 2 : ℝ) • Matrix.hadamard
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i))) := by
  rw [hessLmeDiagNegLogLik_eq_sum_factored n X Z Y Λ β γ hΛ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Matrix.transpose_mul, Matrix.transpose_fromCols, Matrix.transpose_neg]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `hessLmeDiagNegLogLik` whenever every `Λ i` is symmetric. -/
theorem isSymm_hessLmeDiagNegLogLik
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) (hΛ : ∀ i, (Λ i).IsSymm) :
    (hessLmeDiagNegLogLik n X Z Y Λ β γ).IsSymm := by
  rw [Matrix.IsSymm, hessLmeDiagNegLogLik_eq_sum_gram n X Z Y Λ β γ hΛ, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hΩsymm : ((omegaDiag (Z i) (Λ i) γ)⁻¹)ᵀ = (omegaDiag (Z i) (Λ i) γ)⁻¹ :=
    isSymm_omegaDiag_inv (Z i) (Λ i) γ (hΛ i)
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hΩsymm,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
    Matrix.transpose_hadamard, Matrix.mul_assoc]

end FactoredHessian

/-! ### Private Operator-Inverse and Determinant Calculus Helpers -/

section CalculusHelpers

private lemma isInvertible_toEuclideanCLM_of_isUnit_det {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A.det) : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) ?_ ?_
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv A hA, map_one]
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A = 1
    rw [← map_mul, Matrix.nonsing_inv_mul A hA, map_one]

private lemma inverse_toEuclideanCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).inverse = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine ContinuousLinearMap.inverse_eq ?_ ?_
    · change Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = 1
      rw [← map_mul, Matrix.mul_nonsing_inv A hA, map_one]
    · change Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A = 1
      rw [← map_mul, Matrix.nonsing_inv_mul A hA, map_one]
  · have hnot : ¬IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := fun hu ↦ hA <|
      (Matrix.isUnit_iff_isUnit_det A).mp <| by
        simpa using hu.map (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, Ring.inverse_non_unit _ hnot,
      Matrix.nonsing_inv_apply_not_isUnit A hA, map_zero]

private noncomputable def omegaDiagLinCLM {k q : ℕ} (Z : Matrix (Fin k) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun γ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Z * Matrix.diagonal γ.ofLp * Zᵀ)
      map_add' := fun _ _ ↦ by
        simp only [diagonal_ofLp_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun _ _ ↦ by
        rw [diagonal_ofLp_smul, mul_smul_mul_transpose, map_smul, RingHom.id_apply] }

private lemma toEuclideanCLM_omegaDiag {k q : ℕ} (Z : Matrix (Fin k) (Fin q) ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ) =
      omegaDiagLinCLM Z γ + Matrix.toEuclideanCLM (𝕜 := ℝ) Λ := by
  rw [omegaDiag_def, omegaMat_def, map_add]; rfl

private noncomputable def clmEntryEval {k : ℕ} (a b : Fin k) :
    (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace.single b (1 : ℝ)))

private lemma clmEntryEval_toEuclideanCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k) :
    clmEntryEval a b (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = M a b := by
  simp [clmEntryEval, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

private lemma contDiffAt_omegaDiag_inv_apply {r : WithTop ℕ∞} {k q : ℕ}
    (Z : Matrix (Fin k) (Fin q) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {γ₀ : EuclideanSpace ℝ (Fin q)} (hdet : IsUnit (omegaDiag Z Λ γ₀).det) (a b : Fin k) :
    ContDiffAt ℝ r (fun γ ↦ (omegaDiag Z Λ γ)⁻¹ a b) γ₀ := by
  have hT : ContDiffAt ℝ r (fun γ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ)) γ₀ := by
    simp only [toEuclideanCLM_omegaDiag]
    exact (omegaDiagLinCLM Z).contDiff.contDiffAt.add contDiffAt_const
  have heq : (fun γ ↦ (omegaDiag Z Λ γ)⁻¹ a b) =
      clmEntryEval a b ∘ fun γ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ)).inverse := by
    ext γ; simp [Function.comp_apply, inverse_toEuclideanCLM, clmEntryEval_toEuclideanCLM]
  rw [heq]
  exact (clmEntryEval a b).contDiff.contDiffAt.comp γ₀
    (hT.clm_inverse (isInvertible_toEuclideanCLM_of_isUnit_det hdet))

private lemma hasFDerivAt_omegaDiag_inv_apply {k p q : ℕ}
    (Z : Matrix (Fin k) (Fin q) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {w₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hdet : IsUnit (omegaDiag Z Λ w₀.2).det) (a b : Fin k) :
    ∃ L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (omegaDiag Z Λ w.2)⁻¹ a b) L w₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        L h = -((omegaDiag Z Λ w₀.2)⁻¹ * (Z * Matrix.diagonal h.2.ofLp * Zᵀ) *
          (omegaDiag Z Λ w₀.2)⁻¹) a b := by
  have hT : HasFDerivAt (fun γ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ))
      (omegaDiagLinCLM Z) w₀.2 := by
    simp only [toEuclideanCLM_omegaDiag]; exact (omegaDiagLinCLM Z).hasFDerivAt.add_const _
  have hInv := hT.clm_inverse_of_completeSpace (isInvertible_toEuclideanCLM_of_isUnit_det hdet)
  have heq : (fun γ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ)⁻¹) =
      fun γ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ)).inverse :=
    funext fun _ ↦ (inverse_toEuclideanCLM _).symm
  rw [← heq] at hInv
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  have hcomp := (clmEntryEval a b).hasFDerivAt.comp w₀ (hInv.comp w₀ sndL.hasFDerivAt)
  simp only [Function.comp_def, clmEntryEval_toEuclideanCLM] at hcomp
  refine ⟨_, hcomp, fun h ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, sndL, ContinuousLinearMap.coe_snd', neg_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    ContinuousLinearMap.compL_apply, inverse_toEuclideanCLM, map_neg]
  congr 1
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ w₀.2)⁻¹).comp
      ((omegaDiagLinCLM Z h.2).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ w₀.2)⁻¹)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((omegaDiag Z Λ w₀.2)⁻¹ *
        (Z * Matrix.diagonal h.2.ofLp * Zᵀ) * (omegaDiag Z Λ w₀.2)⁻¹) := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ w₀.2)⁻¹ *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Z * Matrix.diagonal h.2.ofLp * Zᵀ) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ w₀.2)⁻¹) = _
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)), ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ))]
    congr 1; simp only [Matrix.mul_assoc]
  rw [hmul, clmEntryEval_toEuclideanCLM]

private lemma contDiffAt_log_det_omegaDiag {r : WithTop ℕ∞} {k q : ℕ}
    (Z : Matrix (Fin k) (Fin q) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {γ₀ : EuclideanSpace ℝ (Fin q)} (hdet : (omegaDiag Z Λ γ₀).det ≠ 0) :
    ContDiffAt ℝ r (fun γ ↦ Real.log (omegaDiag Z Λ γ).det) γ₀ := by
  have hT : ContDiff ℝ r (fun γ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaDiag Z Λ γ)) := by
    simp only [toEuclideanCLM_omegaDiag]; exact (omegaDiagLinCLM Z).contDiff.add contDiff_const
  have hdet_eq : ∀ A : Matrix (Fin k) (Fin k) ℝ, A.det =
      LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
        EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) := fun A ↦ by
    let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin b b A]
  have hdet_smooth : ContDiff ℝ r (fun γ ↦ (omegaDiag Z Λ γ).det) := by
    simp only [hdet_eq]; exact ContinuousLinearMap.contDiff_det.comp hT
  exact hdet_smooth.contDiffAt.log hdet

open scoped Matrix.Norms.Operator in
private lemma hasFDerivAt_log_det_omegaDiag {k q : ℕ}
    (Z : Matrix (Fin k) (Fin q) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {γ₀ : EuclideanSpace ℝ (Fin q)} (hdet : (omegaDiag Z Λ γ₀).det ≠ 0) :
    HasFDerivAt (fun γ ↦ Real.log (omegaDiag Z Λ γ).det)
      (innerSL ℝ (WithLp.toLp 2 (Matrix.diag (Zᵀ * (omegaDiag Z Λ γ₀)⁻¹ * Z)))) γ₀ := by
  let Mlin : EuclideanSpace ℝ (Fin q) →L[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun γ ↦ Z * Matrix.diagonal γ.ofLp * Zᵀ
        map_add' := fun _ _ ↦ by simp only [diagonal_ofLp_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by
          rw [diagonal_ofLp_smul, mul_smul_mul_transpose, RingHom.id_apply] }
  have hΩ_deriv : HasFDerivAt (omegaDiag Z Λ) Mlin γ₀ :=
    Mlin.hasFDerivAt.add_const Λ
  refine (((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hdet)).comp γ₀ hΩ_deriv).log
      hdet).congr_fderiv ?_
  ext h
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  change ((omegaDiag Z Λ γ₀).det)⁻¹ * ((omegaDiag Z Λ γ₀).det *
    Matrix.trace ((omegaDiag Z Λ γ₀)⁻¹ * (Z * Matrix.diagonal h.ofLp * Zᵀ))) = _
  rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  calc Matrix.trace ((omegaDiag Z Λ γ₀)⁻¹ * (Z * Matrix.diagonal h.ofLp * Zᵀ))
      = Matrix.trace (((omegaDiag Z Λ γ₀)⁻¹ * Z * Matrix.diagonal h.ofLp) * Zᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Zᵀ * (omegaDiag Z Λ γ₀)⁻¹ * Z) * Matrix.diagonal h.ofLp) := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ∑ j : Fin q, h.ofLp j * (Zᵀ * (omegaDiag Z Λ γ₀)⁻¹ * Z) j j := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma contDiff_mulVec_fst {r : WithTop ℕ∞} {k p q : ℕ}
    (X : Matrix (Fin k) (Fin p) ℝ) (b : Fin k) :
    ContDiff ℝ r (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      (X *ᵥ w.1.ofLp) b) := by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun c _ ↦ contDiff_const.mul
    (((EuclideanSpace.proj c).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))).contDiff)

private lemma hasFDerivAt_resCoord {k p q : ℕ}
    (X : Matrix (Fin k) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin k))
    (w₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) (b : Fin k) :
    ∃ L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (X *ᵥ w.1.ofLp - Y.ofLp) b) L w₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q), L h = (X *ᵥ h.1.ofLp) b := by
  let L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ :=
    ∑ c : Fin p, X b c • ((EuclideanSpace.proj c).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))))
  have heq : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      (X *ᵥ w.1.ofLp - Y.ofLp) b) = fun w ↦ L w - Y.ofLp b := by
    ext w; simp [L, Matrix.mulVec, dotProduct]
  exact ⟨L, heq ▸ L.hasFDerivAt.sub_const _, fun _ ↦ by simp [L, Matrix.mulVec, dotProduct]⟩

private lemma hasFDerivAt_transpose_mulVec_omegaDiag_inv_res {k p q s : ℕ}
    (M : Matrix (Fin k) (Fin s) ℝ) (X : Matrix (Fin k) (Fin p) ℝ) (Z : Matrix (Fin k) (Fin q) ℝ)
    (Y : EuclideanSpace ℝ (Fin k)) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {w₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hdet : IsUnit (omegaDiag Z Λ w₀.2).det) (j : Fin s) :
    ∃ L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (Mᵀ *ᵥ ((omegaDiag Z Λ w.2)⁻¹ *ᵥ (X *ᵥ w.1.ofLp - Y.ofLp))) j) L w₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        L h = ((Mᵀ * (omegaDiag Z Λ w₀.2)⁻¹ * X) *ᵥ h.1.ofLp) j -
          ((Mᵀ * (omegaDiag Z Λ w₀.2)⁻¹ * Z *
            Matrix.diagonal (Zᵀ *ᵥ ((omegaDiag Z Λ w₀.2)⁻¹ *ᵥ (X *ᵥ w₀.1.ofLp - Y.ofLp)))) *ᵥ
            h.2.ofLp) j := by
  choose L_inv hL_inv hL_inv_eval using hasFDerivAt_omegaDiag_inv_apply (p := p) Z Λ hdet
  choose L_res hL_res hL_res_eval using hasFDerivAt_resCoord X Y w₀
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
      ((hL_inv a b).fun_mul (hL_res b)).const_mul (Mᵀ j a)
  have hfun_eq : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      (Mᵀ *ᵥ ((omegaDiag Z Λ w.2)⁻¹ *ᵥ (X *ᵥ w.1.ofLp - Y.ofLp))) j) =
      fun w ↦ ∑ a : Fin k, ∑ b : Fin k,
        Mᵀ j a * ((omegaDiag Z Λ w.2)⁻¹ a b * (X *ᵥ w.1.ofLp - Y.ofLp) b) := by
    ext w; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← hfun_eq] at hsum
  refine ⟨_, hsum, fun h ↦ ?_⟩
  set Ωinv := (omegaDiag Z Λ w₀.2)⁻¹
  set r := X *ᵥ w₀.1.ofLp - Y.ofLp
  simp only [sum_apply, smul_apply, add_apply, hL_res_eval, hL_inv_eval, smul_eq_mul]
  have hsplit : (∑ a : Fin k, ∑ b : Fin k,
      Mᵀ j a * (Ωinv a b * (X *ᵥ h.1.ofLp) b +
        r b * -((Ωinv * (Z * Matrix.diagonal h.2.ofLp * Zᵀ) * Ωinv) a b))) =
      (∑ a : Fin k, ∑ b : Fin k, Mᵀ j a * (Ωinv a b * (X *ᵥ h.1.ofLp) b)) -
      (∑ a : Fin k, ∑ b : Fin k,
        Mᵀ j a * ((Ωinv * (Z * Matrix.diagonal h.2.ofLp * Zᵀ) * Ωinv) a b * r b)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; congr 1
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  · have hcomm_diag : Matrix.diagonal (Zᵀ *ᵥ (Ωinv *ᵥ r)) *ᵥ h.2.ofLp =
        Matrix.diagonal h.2.ofLp *ᵥ (Zᵀ *ᵥ (Ωinv *ᵥ r)) := by
      ext c; simp [Matrix.mulVec_diagonal, mul_comm]
    have hrhs : ((Mᵀ * Ωinv * Z * Matrix.diagonal (Zᵀ *ᵥ (Ωinv *ᵥ r))) *ᵥ h.2.ofLp) j =
        (Mᵀ *ᵥ ((Ωinv * (Z * Matrix.diagonal h.2.ofLp * Zᵀ) * Ωinv) *ᵥ r)) j := by
      rw [← Matrix.mulVec_mulVec, hcomm_diag]; simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hrhs]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma quad_diag_entry_eq_sum {k q : ℕ} (Z : Matrix (Fin k) (Fin q) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (j : Fin q) :
    (Zᵀ * M * Z) j j = ∑ a : Fin k, ∑ b : Fin k, (Zᵀ j a * Z b j) * M a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end CalculusHelpers

/-! ### Smoothness, Gradient, and Hessian Fréchet Derivative Theorems -/

section SmoothnessAndDerivatives

variable {r : WithTop ℕ∞} {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Smoothness (`ContDiffOn ℝ r` for every `r : WithTop ℕ∞`, including `⊤` and `2`) of
`w ↦ lmeDiagNegLogLik n X Z Y Λ w.1 w.2` on `lmePosDefDomain n Z Λ`. -/
theorem contDiffOn_lmeDiagNegLogLik :
    ContDiffOn ℝ r (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      lmeDiagNegLogLik n X Z Y Λ w.1 w.2) (lmePosDefDomain n Z Λ) := by
  intro w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hfun : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      lmeDiagNegLogLik n X Z Y Λ w.1 w.2) = fun w ↦ ∑ i : Fin m, (1 / 2 : ℝ) *
        ((∑ a : Fin (n i), ∑ b : Fin (n i), ((Y i).ofLp - X i *ᵥ w.1.ofLp) a *
          ((omegaDiag (Z i) (Λ i) w.2)⁻¹ a b * ((Y i).ofLp - X i *ᵥ w.1.ofLp) b)) +
          Real.log (omegaDiag (Z i) (Λ i) w.2).det) := by
    ext w
    simp only [lmeDiagNegLogLik_def, lmeNegLogLik_def, omegaDiag_def, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
  rw [hfun]
  refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
  have hdet_ne := (hw₀ i).det_pos.ne'
  have hres : ∀ b : Fin (n i), ContDiffAt ℝ r
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        ((Y i).ofLp - X i *ᵥ w.1.ofLp) b) w₀ :=
    fun b ↦ contDiffAt_const.sub (contDiff_mulVec_fst (X i) b).contDiffAt
  refine (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hres a).mul <|
    ((contDiffAt_omegaDiag_inv_apply (r := r) (Z i) (Λ i) (isUnit_iff_ne_zero.mpr hdet_ne)
      a b).comp w₀ contDiff_snd.contDiffAt).mul (hres b)).add
    ((contDiffAt_log_det_omegaDiag (r := r) (Z i) (Λ i) hdet_ne).comp w₀ contDiff_snd.contDiffAt)

/-- Exact Fréchet derivative of `w ↦ lmeDiagNegLogLik n X Z Y Λ w.1 w.2` at any point of
`lmePosDefDomain n Z Λ`, paired with `(gradBetaLmeNegLogLik, gradGammaLmeNegLogLik)`. -/
theorem hasFDerivAt_lmeDiagNegLogLik
    {w₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hw₀ : w₀ ∈ lmePosDefDomain n Z Λ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        lmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      ((innerSL ℝ (gradBetaLmeNegLogLik n X Z Y Λ w₀.1 w₀.2)).coprod
        (innerSL ℝ (gradGammaLmeNegLogLik n X Z Y Λ w₀.1 w₀.2))) w₀ := by
  have hΛ : ∀ i, (Λ i).IsSymm := isSymm_lambda_of_mem_lmePosDefDomain n Z Λ hw₀
  have hfun : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      lmeDiagNegLogLik n X Z Y Λ w.1 w.2) = fun w ↦ ∑ i : Fin m, (1 / 2 : ℝ) *
        ((∑ a : Fin (n i), ∑ b : Fin (n i), (X i *ᵥ w.1.ofLp - (Y i).ofLp) a *
          ((omegaDiag (Z i) (Λ i) w.2)⁻¹ a b * (X i *ᵥ w.1.ofLp - (Y i).ofLp) b)) +
          Real.log (omegaDiag (Z i) (Λ i) w.2).det) := by
    ext w; simp only [lmeDiagNegLogLik_def, lmeNegLogLik_def, omegaDiag_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
    have hneg : (Y i).ofLp - X i *ᵥ w.1.ofLp = -(X i *ᵥ w.1.ofLp - (Y i).ofLp) := by abel
    rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ (1 / 2 : ℝ) *
        ((∑ a : Fin (n i), ∑ b : Fin (n i), (X i *ᵥ w.1.ofLp - (Y i).ofLp) a *
          ((omegaDiag (Z i) (Λ i) w.2)⁻¹ a b * (X i *ᵥ w.1.ofLp - (Y i).ofLp) b)) +
          Real.log (omegaDiag (Z i) (Λ i) w.2).det))
      ((innerSL ℝ (WithLp.toLp 2
          ((X i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w₀.2)⁻¹ *ᵥ (X i *ᵥ w₀.1.ofLp - (Y i).ofLp))))).coprod
        (innerSL ℝ (WithLp.toLp 2 ((1 / 2 : ℝ) •
          (Matrix.diag ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * Z i) -
            ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w₀.2)⁻¹ *ᵥ
              (X i *ᵥ w₀.1.ofLp - (Y i).ofLp))) ^ 2))))) w₀ := fun i ↦ by
    have hdet_ne : (omegaDiag (Z i) (Λ i) w₀.2).det ≠ 0 := (hw₀ i).det_pos.ne'
    choose L_inv hL_inv hL_inv_eval using
      hasFDerivAt_omegaDiag_inv_apply (p := p) (Z i) (Λ i) (isUnit_iff_ne_zero.mpr hdet_ne)
    choose L_res hL_res hL_res_eval using hasFDerivAt_resCoord (X i) (Y i) w₀
    have hquad := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
        (hL_res a).fun_mul ((hL_inv a b).fun_mul (hL_res b))
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
    have hlog := (hasFDerivAt_log_det_omegaDiag (Z i) (Λ i) hdet_ne).comp w₀ sndL.hasFDerivAt
    refine ((hquad.add hlog).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨hβ, hγ⟩ ↦ ?_)
    set Ωinv := (omegaDiag (Z i) (Λ i) w₀.2)⁻¹
    set r := X i *ᵥ w₀.1.ofLp - (Y i).ofLp
    have hΩsymm : Ωinvᵀ = Ωinv := isSymm_omegaDiag_inv (Z i) (Λ i) w₀.2 (hΛ i)
    simp only [smul_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply, sndL,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply, hL_res_eval, hL_inv_eval,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have h1 : ∑ a, ∑ b, r a * (Ωinv a b * (X i *ᵥ hβ.ofLp) b) =
        ∑ j, hβ.ofLp j * ((X i)ᵀ *ᵥ (Ωinv *ᵥ r)) j := by
      calc ∑ a, ∑ b, r a * (Ωinv a b * (X i *ᵥ hβ.ofLp) b)
          = dotProduct r (Ωinv *ᵥ (X i *ᵥ hβ.ofLp)) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = dotProduct ((X i)ᵀ *ᵥ (Ωinv *ᵥ r)) hβ.ofLp := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩsymm,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = _ := by rw [dotProduct_comm]; rfl
    have h2 : ∑ a, ∑ b, (Ωinv a b * r b) * (X i *ᵥ hβ.ofLp) a =
        ∑ j, hβ.ofLp j * ((X i)ᵀ *ᵥ (Ωinv *ᵥ r)) j := by
      calc ∑ a, ∑ b, (Ωinv a b * r b) * (X i *ᵥ hβ.ofLp) a
          = dotProduct (Ωinv *ᵥ r) (X i *ᵥ hβ.ofLp) := by
            simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
        _ = dotProduct ((X i)ᵀ *ᵥ (Ωinv *ᵥ r)) hβ.ofLp := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = _ := by rw [dotProduct_comm]; rfl
    have h3 : ∑ a, ∑ b, r a * (r b * -((Ωinv * (Z i * Matrix.diagonal hγ.ofLp * (Z i)ᵀ) * Ωinv)
        a b)) = -∑ j, hγ.ofLp j * (((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) j) ^ 2 := by
      have hdot_γ : dotProduct r ((Ωinv * (Z i * Matrix.diagonal hγ.ofLp * (Z i)ᵀ) * Ωinv) *ᵥ r) =
          ∑ j, hγ.ofLp j * (((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) j) ^ 2 := by
        calc dotProduct r ((Ωinv * (Z i * Matrix.diagonal hγ.ofLp * (Z i)ᵀ) * Ωinv) *ᵥ r)
            = dotProduct (Ωinv *ᵥ r) ((Z i * Matrix.diagonal hγ.ofLp * (Z i)ᵀ) *ᵥ (Ωinv *ᵥ r)) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩsymm]
          _ = dotProduct ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r))
                (Matrix.diagonal hγ.ofLp *ᵥ ((Z i)ᵀ *ᵥ (Ωinv *ᵥ r))) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = _ := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hdot_γ]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad_eval : ∑ a, ∑ b,
        (r a * (Ωinv a b * (X i *ᵥ hβ.ofLp) b +
          r b * -((Ωinv * (Z i * Matrix.diagonal hγ.ofLp * (Z i)ᵀ) * Ωinv) a b)) +
        (Ωinv a b * r b) * (X i *ᵥ hβ.ofLp) a) =
        2 * ∑ j, hβ.ofLp j * ((X i)ᵀ *ᵥ (Ωinv *ᵥ r)) j -
        ∑ j, hγ.ofLp j * (((Z i)ᵀ *ᵥ (Ωinv *ᵥ r)) j) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [h1, h2, h3]; ring
    rw [hquad_eval]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Matrix.diag_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    have hhalf (f : Fin q → ℝ) :
        ∑ x : Fin q, hγ.ofLp x * ((1 / 2 : ℝ) * f x) = (1 / 2 : ℝ) * ∑ x, hγ.ofLp x * f x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hhalf, hhalf]; ring
  rw [hfun]
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨hβ, hγ⟩ ↦ ?_)
  simp only [sum_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, gradBetaLmeNegLogLik_apply, gradGammaLmeNegLogLik_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Matrix.diag_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]

/-- Joint gradient theorem (`HasGradientAt`) on the $\ell^2$ product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))`. -/
theorem hasGradientAt_lmeDiagNegLogLik
    {w₀ : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hw₀ : WithLp.ofLp w₀ ∈ lmePosDefDomain n Z Λ) :
    HasGradientAt
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp w).1 (WithLp.ofLp w).2)
      (WithLp.toLp 2
        (gradBetaLmeNegLogLik n X Z Y Λ (WithLp.ofLp w₀).1 (WithLp.ofLp w₀).2,
         gradGammaLmeNegLogLik n X Z Y Λ (WithLp.ofLp w₀).1 (WithLp.ofLp w₀).2)) w₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  refine ((hasFDerivAt_lmeDiagNegLogLik n X Z Y Λ hw₀).comp w₀
    e.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
  ext h
  simp [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, innerSL_apply_apply]

/-- Partial gradient theorem (`HasGradientAt`) with respect to `β`. -/
theorem hasGradientAt_lmeDiagNegLogLik_beta
    {β : EuclideanSpace ℝ (Fin p)} {γ : EuclideanSpace ℝ (Fin q)}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) :
    HasGradientAt (fun b ↦ lmeDiagNegLogLik n X Z Y Λ b γ)
      (gradBetaLmeNegLogLik n X Z Y Λ β γ) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_lmeDiagNegLogLik n X Z Y Λ hw).comp β
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).hasFDerivAt.prodMk
      (hasFDerivAt_const γ β))).congr_fderiv ?_
  ext h; simp [InnerProductSpace.toDual_apply_apply]

/-- Partial gradient theorem (`HasGradientAt`) with respect to `γ`. -/
theorem hasGradientAt_lmeDiagNegLogLik_gamma
    {β : EuclideanSpace ℝ (Fin p)} {γ : EuclideanSpace ℝ (Fin q)}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) :
    HasGradientAt (fun g ↦ lmeDiagNegLogLik n X Z Y Λ β g)
      (gradGammaLmeNegLogLik n X Z Y Λ β γ) γ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_lmeDiagNegLogLik n X Z Y Λ hw).comp γ
    ((hasFDerivAt_const β γ).prodMk
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q))).hasFDerivAt)).congr_fderiv ?_
  ext h; simp [InnerProductSpace.toDual_apply_apply]

/-- Smoothness (`ContDiffOn ℝ r` for every `r : WithTop ℕ∞`) of `gradLmeDiagNegLogLik` on
`lmePosDefDomain n Z Λ`. -/
theorem contDiffOn_gradLmeDiagNegLogLik :
    ContDiffOn ℝ r (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2) (lmePosDefDomain n Z Λ) := by
  intro w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hres : ∀ (i : Fin m) (b : Fin (n i)), ContDiffAt ℝ r
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (X i *ᵥ w.1.ofLp - (Y i).ofLp) b) w₀ :=
    fun i b ↦ (contDiff_mulVec_fst (X i) b).contDiffAt.sub contDiffAt_const
  have hinv : ∀ (i : Fin m) (a b : Fin (n i)), ContDiffAt ℝ r
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (omegaDiag (Z i) (Λ i) w.2)⁻¹ a b) w₀ :=
    fun i a b ↦ (contDiffAt_omegaDiag_inv_apply (r := r) (Z i) (Λ i)
      (isUnit_iff_ne_zero.mpr (hw₀ i).det_pos.ne') a b).comp w₀ contDiff_snd.contDiffAt
  rw [show (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2) = fun w ↦ (gradBetaLmeNegLogLik n X Z Y Λ w.1 w.2,
        gradGammaLmeNegLogLik n X Z Y Λ w.1 w.2) by ext w <;> simp]
  refine ContDiffAt.prodMk (contDiffAt_piLp' 2 fun j ↦ ?_) (contDiffAt_piLp' 2 fun j ↦ ?_)
  · have heq : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        gradBetaLmeNegLogLik n X Z Y Λ w.1 w.2 j) = fun w ↦ ∑ i : Fin m, ∑ a : Fin (n i),
          (X i)ᵀ j a * ∑ b : Fin (n i), (omegaDiag (Z i) (Λ i) w.2)⁻¹ a b *
            (X i *ᵥ w.1.ofLp - (Y i).ofLp) b := by
      ext w; simp [gradBetaLmeNegLogLik_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul
      (ContDiffAt.sum fun b _ ↦ (hinv i a b).mul (hres i b))
  · have heq : (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        gradGammaLmeNegLogLik n X Z Y Λ w.1 w.2 j) = fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin m,
          ((∑ a : Fin (n i), ∑ b : Fin (n i),
            ((Z i)ᵀ j a * Z i b j) * (omegaDiag (Z i) (Λ i) w.2)⁻¹ a b) -
          (∑ a : Fin (n i), (Z i)ᵀ j a * ∑ b : Fin (n i), (omegaDiag (Z i) (Λ i) w.2)⁻¹ a b *
            (X i *ᵥ w.1.ofLp - (Y i).ofLp) b) ^ 2) := by
      ext w; simp only [gradGammaLmeNegLogLik_apply, quad_diag_entry_eq_sum, Matrix.mulVec,
        dotProduct]
    rw [heq]
    refine contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ContDiffAt.sub
      (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ contDiffAt_const.mul (hinv i a b))
      ((ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul
        (ContDiffAt.sum fun b _ ↦ (hinv i a b).mul (hres i b))).pow 2))

/-- Exact Fréchet derivative of `w ↦ gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2` at any point of
`lmePosDefDomain n Z Λ`, represented by `hessLmeDiagNegLogLik`. -/
theorem hasFDerivAt_gradLmeDiagNegLogLik
    {w₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)}
    (hw₀ : w₀ ∈ lmePosDefDomain n Z Λ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      (EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap)) w₀ := by
  have hΛ : ∀ i, (Λ i).IsSymm := isSymm_lambda_of_mem_lmePosDefDomain n Z Λ hw₀
  have hdet_unit : ∀ i, IsUnit (omegaDiag (Z i) (Λ i) w₀.2).det :=
    fun i ↦ isUnit_iff_ne_zero.mpr (hw₀ i).det_pos.ne'
  have hβ_coord : ∀ j : Fin p, ∃ L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        gradBetaLmeNegLogLik n X Z Y Λ w.1 w.2 j) L w₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        L h = (hessBetaBetaLmeNegLogLik n X Z Λ w₀.2 *ᵥ h.1.ofLp +
          hessGammaBetaLmeNegLogLik n X Z Y Λ w₀.1 w₀.2 *ᵥ h.2.ofLp) j := fun j ↦ by
    choose L_i hL_i hL_i_eval using fun i ↦
      hasFDerivAt_transpose_mulVec_omegaDiag_inv_res (X i) (X i) (Z i) (Y i) (Λ i) (hdet_unit i) j
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hL_i i
    simp only [← gradBetaLmeNegLogLik_apply n X Z Y Λ _ _ j] at hsum
    refine ⟨_, hsum, fun h ↦ ?_⟩
    simp only [sum_apply, hL_i_eval, Pi.add_apply, hessBetaBetaLmeNegLogLik_def,
      hessGammaBetaLmeNegLogLik_def, hessBetaGammaLmeNegLogLik_def, Matrix.sum_mulVec,
      Finset.sum_apply, Matrix.transpose_neg, Matrix.transpose_sum, Matrix.neg_mulVec,
      Pi.neg_apply, sub_eq_add_neg]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hΩsymm := isSymm_omegaDiag_inv (Z i) (Λ i) w₀.2 (hΛ i)
    congr 1; congr 2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hΩsymm.eq, Matrix.mul_assoc]
  choose Lβ hLβ hLβ_eval using hβ_coord
  have hγ_coord : ∀ j : Fin q, ∃ L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        gradGammaLmeNegLogLik n X Z Y Λ w.1 w.2 j) L w₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        L h = (hessBetaGammaLmeNegLogLik n X Z Y Λ w₀.1 w₀.2 *ᵥ h.1.ofLp +
          hessGammaGammaLmeNegLogLik n X Z Y Λ w₀.1 w₀.2 *ᵥ h.2.ofLp) j := fun j ↦ by
    choose L_v hL_v hL_v_eval using fun i ↦
      hasFDerivAt_transpose_mulVec_omegaDiag_inv_res (Z i) (X i) (Z i) (Y i) (Λ i) (hdet_unit i) j
    have hW_i : ∀ i : Fin m, ∃ LW : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ,
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w.2)⁻¹ * Z i) j j) LW w₀ ∧
        ∀ h : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
          LW h = -((Matrix.hadamard ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * Z i)
            ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * Z i)) *ᵥ h.2.ofLp) j := fun i ↦ by
      choose L_inv hL_inv hL_inv_eval using
        hasFDerivAt_omegaDiag_inv_apply (p := p) (Z i) (Λ i) (hdet_unit i)
      have hsumW := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
          (hL_inv a b).const_mul ((Z i)ᵀ j a * Z i b j)
      simp only [← quad_diag_entry_eq_sum (Z i) _ j] at hsumW
      refine ⟨_, hsumW, fun h ↦ ?_⟩
      set Ωinv := (omegaDiag (Z i) (Λ i) w₀.2)⁻¹
      set W := (Z i)ᵀ * Ωinv * Z i
      have hWsymm : Wᵀ = W := by
        have hΩ : Ωinvᵀ = Ωinv := isSymm_omegaDiag_inv (Z i) (Λ i) w₀.2 (hΛ i)
        simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ, Matrix.mul_assoc]
      simp only [sum_apply, smul_apply, hL_inv_eval, smul_eq_mul, mul_neg]
      simp_rw [Finset.sum_neg_distrib]; congr 1; rw [← quad_diag_entry_eq_sum (Z i)]
      have hentry : ((Z i)ᵀ * (Ωinv * (Z i * Matrix.diagonal h.2.ofLp * (Z i)ᵀ) * Ωinv) * Z i) j j =
          ∑ c : Fin q, W j c * h.2.ofLp c * W c j := by
        calc ((Z i)ᵀ * (Ωinv * (Z i * Matrix.diagonal h.2.ofLp * (Z i)ᵀ) * Ωinv) * Z i) j j
            = ((W * Matrix.diagonal h.2.ofLp) * W) j j := by simp only [W, Matrix.mul_assoc]
          _ = ∑ c : Fin q, (W * Matrix.diagonal h.2.ofLp) j c * W c j := by rw [Matrix.mul_apply]
          _ = ∑ c : Fin q, W j c * h.2.ofLp c * W c j := by simp only [Matrix.mul_diagonal]
      rw [hentry]; simp only [Matrix.hadamard_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hWcj : W c j = W j c := congrFun (congrFun hWsymm j) c
      rw [hWcj]; ring
    choose L_W hL_W hL_W_eval using hW_i
    have hsq : ∀ i : Fin m, HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
          (((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w.2)⁻¹ *ᵥ (X i *ᵥ w.1.ofLp - (Y i).ofLp))) j) ^ 2)
        (((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w₀.2)⁻¹ *ᵥ (X i *ᵥ w₀.1.ofLp - (Y i).ofLp))) j •
          L_v i + ((Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w₀.2)⁻¹ *ᵥ
            (X i *ᵥ w₀.1.ofLp - (Y i).ofLp))) j • L_v i) w₀ :=
      fun i ↦ by simpa only [sq] using (hL_v i).fun_mul (hL_v i)
    have hcomb := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hL_W i).fun_sub (hsq i)).const_mul (1 / 2 : ℝ)
    simp only [← gradGammaLmeNegLogLik_apply n X Z Y Λ _ _ j] at hcomb
    refine ⟨_, hcomb, fun h ↦ ?_⟩
    simp only [smul_apply, sum_apply, sub_apply, add_apply, hL_W_eval, hL_v_eval, smul_eq_mul,
      hessBetaGammaLmeNegLogLik_def,
      hessGammaGammaLmeNegLogLik_eq_diagonal_mul n X Z Y Λ w₀.1 w₀.2 hΛ,
      Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.sum_mulVec, Finset.sum_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set v := (Z i)ᵀ *ᵥ ((omegaDiag (Z i) (Λ i) w₀.2)⁻¹ *ᵥ (X i *ᵥ w₀.1.ofLp - (Y i).ofLp))
    have hd1 : ((Matrix.diagonal v * (Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * X i) *ᵥ
        h.1.ofLp) j = v j * (((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * X i) *ᵥ h.1.ofLp) j := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have hd2 : ((Matrix.diagonal v * ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * Z i) *
        Matrix.diagonal v) *ᵥ h.2.ofLp) j =
        v j * (((Z i)ᵀ * (omegaDiag (Z i) (Λ i) w₀.2)⁻¹ * Z i * Matrix.diagonal v) *ᵥ
          h.2.ofLp) j := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rw [hd1, hd2]; ring
  choose Lγ hLγ hLγ_eval using hγ_coord
  let e_p := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm
  let e_q := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)).symm
  have hprod : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      ((e_p.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lβ)).prod
        (e_q.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lγ))) w₀ := by
    rw [show (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      gradLmeDiagNegLogLik n X Z Y Λ w.1 w.2) = fun w ↦ (gradBetaLmeNegLogLik n X Z Y Λ w.1 w.2,
        gradGammaLmeNegLogLik n X Z Y Λ w.1 w.2) by ext w <;> simp]
    exact (e_p.toContinuousLinearMap.hasFDerivAt.comp w₀ (hasFDerivAt_pi.mpr hLβ)).prodMk
      (e_q.toContinuousLinearMap.hasFDerivAt.comp w₀ (hasFDerivAt_pi.mpr hLγ))
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun ⟨hβ, hγ⟩ ↦
    Prod.ext (PiLp.ext fun j ↦ ?_) (PiLp.ext fun j ↦ ?_))
  · change Lβ j (hβ, hγ) = (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hessLmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2)
        (EuclideanSpace.sumEquivProd.symm (hβ, hγ))).ofLp (Sum.inl j)
    rw [hLβ_eval]; simp [hessLmeDiagNegLogLik_def, Matrix.fromBlocks_mulVec]; rfl
  · change Lγ j (hβ, hγ) = (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hessLmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2)
        (EuclideanSpace.sumEquivProd.symm (hβ, hγ))).ofLp (Sum.inr j)
    rw [hLγ_eval]; simp [hessLmeDiagNegLogLik_def, Matrix.fromBlocks_mulVec]; rfl

end SmoothnessAndDerivatives

end Papers.arxiv_2209_10575
