module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "A globally
   convergent method to accelerate large-scale optimization using on-the-fly model
   hyperreduction: application to shape optimization", arXiv:2206.09942,
   https://arxiv.org/abs/2206.09942, DOI: https://doi.org/10.1016/j.jcp.2023.112082. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09942.ErrorEstimates
public import PaperLib.Optimization.TrustRegion.InexactGradient
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Globally Convergent Hyperreduced Trust-Region Method (Section 4)

This module formalizes Section 4 of Wen and Zahr (`arXiv:2206.09942`), combining the
residual-based error estimates of Section 3.3 (`ErrorEstimates.lean`) with the general
Hilbert-space inexact-gradient trust-region convergence theory
(`PaperLib.Optimization.TrustRegion.InexactGradient`), under standard Lean axioms.

## Main Definitions and Results

1. **EQP/TR quadratic model (`eqn:tr:mk`)**: `eqpQuadraticModel` (`eqpQuadraticModel_def`),
   its smoothness `eqpQuadraticModel_contDiff`, exact gradient matching at the trust-region
   center `gradient_eqpQuadraticModel_self`, and constant Hessian
   `gradHessian_eqpQuadraticModel`.
2. **Error indicator and tolerance splitting (`eqn:tr:varphi`, `eqn:tr:strong_cond`)**:
   `eqpGradIndicator` (`eqpGradIndicator_def`) and `asymptotic_grad_err_of_strong_cond`.
3. **Full-rank reduced-basis dimension bound (`eqn:tr:construct_basis`)**:
   `rank_le_ambient_dim` showing any injective basis $\Phi_k : \mathbb{R}^{n_k} \to
   \mathbb{R}^{N_u}$ satisfies $n_k \le N_u$ independently of $p_k, q_k$.
4. **Uniform EQP regularity across iterations**: `UniformEQPAssumptions`.
5. **Theorem 2 (`eqn:tr:inf_mk`)**: `eqp_tr_global_convergence` proving guarded global
   first-order stationarity ($\forall \varepsilon > 0$, infinitely many iterates satisfy
   $\|\nabla m_k(\mu_k)\|_2 < \varepsilon$ and $\|\nabla f(\mu_k)\|_2 < \varepsilon$, tail
   coboundedness, and $\liminf_{k \to \infty} \|\nabla m_k(\mu_k)\|_2 =
   \liminf_{k \to \infty} \|\nabla f(\mu_k)\|_2 = 0$) for Algorithm 2 (`alg:tr_hyp`) under
   Assumptions (AT1)–(AT3) and Assumptions 2–3, independent of $p_k$ and $q_k$.
6. **Non-degenerate intended-domain witness**: `eqp_tr_global_convergence_witness` verifying
   that all hypotheses of Theorem 2 hold jointly on a concrete 2-element, 2D state/parameter
   nonlinear-optimization instance with non-constant primal/adjoint states and strictly inexact
   hyperreduced gradients.
-/

public section

namespace Papers.arxiv_2206_09942

open scoped InnerProductSpace Topology

/-! ## 1. EQP/TR Quadratic Trust-Region Model (`eqn:tr:mk`) -/

section EQPQuadraticModel

/-- Quadratic trust-region model `m_k(μ)` around center `μk` built from the hyperreduced
quantity of interest `fTilde`, its gradient, and its Hessian (`eqn:tr:mk`). -/
noncomputable def eqpQuadraticModel {Nμ : ℕ}
    (fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (μk μ : EuclideanSpace ℝ (Fin Nμ)) : ℝ :=
  Optimization.quadraticModel (fTilde μk) (gradient fTilde μk)
    (Optimization.gradHessian fTilde μk) μk μ

/-- Definitional unfolding of `eqpQuadraticModel`. -/
theorem eqpQuadraticModel_def {Nμ : ℕ}
    (fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (μk μ : EuclideanSpace ℝ (Fin Nμ)) :
    eqpQuadraticModel fTilde μk μ =
      Optimization.quadraticModel (fTilde μk) (gradient fTilde μk)
        (Optimization.gradHessian fTilde μk) μk μ := by
  rfl

/-- Evaluation of `eqpQuadraticModel` at its trust-region center equals `fTilde μk`. -/
@[simp]
theorem eqpQuadraticModel_self {Nμ : ℕ}
    (fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (μk : EuclideanSpace ℝ (Fin Nμ)) :
    eqpQuadraticModel fTilde μk μk = fTilde μk := by
  rw [eqpQuadraticModel_def, Optimization.quadraticModel_self]

/-- The gradient of `eqpQuadraticModel fTilde μk` at the trust-region center `μk` matches
`gradient fTilde μk` exactly. -/
theorem gradient_eqpQuadraticModel_self {Nμ : ℕ}
    (fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (μk : EuclideanSpace ℝ (Fin Nμ)) :
    gradient (eqpQuadraticModel fTilde μk) μk = gradient fTilde μk := by
  have hfun : eqpQuadraticModel fTilde μk =
      Optimization.quadraticModel (fTilde μk) (gradient fTilde μk)
        (Optimization.gradHessian fTilde μk) μk :=
    funext (eqpQuadraticModel_def fTilde μk)
  rw [hfun, Optimization.gradient_quadraticModel_eq_adjoint]
  simp

/-- Any quadratic model `eqpQuadraticModel fTilde μk` is `C²` (`ContDiff ℝ 2`) on the whole
parameter space. -/
theorem eqpQuadraticModel_contDiff {Nμ : ℕ}
    (fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (μk : EuclideanSpace ℝ (Fin Nμ)) :
    ContDiff ℝ 2 (eqpQuadraticModel fTilde μk) := by
  have hfun : eqpQuadraticModel fTilde μk =
      fun μ ↦ fTilde μk + ⟪gradient fTilde μk, μ - μk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪μ - μk, Optimization.gradHessian fTilde μk (μ - μk)⟫_ℝ := by
    ext μ
    rw [eqpQuadraticModel_def, Optimization.quadraticModel_def]
  rw [hfun]
  have hsub : ContDiff ℝ 2 (fun μ : EuclideanSpace ℝ (Fin Nμ) ↦ μ - μk) :=
    contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ 2 (fun μ : EuclideanSpace ℝ (Fin Nμ) ↦ ⟪gradient fTilde μk, μ - μk⟫_ℝ) :=
    contDiff_const.inner ℝ hsub
  have hquad : ContDiff ℝ 2 (fun μ : EuclideanSpace ℝ (Fin Nμ) ↦
      ⟪μ - μk, Optimization.gradHessian fTilde μk (μ - μk)⟫_ℝ) :=
    hsub.inner ℝ ((Optimization.gradHessian fTilde μk).contDiff.comp hsub)
  exact (contDiff_const.add hlin).add (contDiff_const.mul hquad)

/-- Whenever `fTilde` is `C²` at `μk`, the Hessian of `eqpQuadraticModel fTilde μk` at every
point `μ` equals `Optimization.gradHessian fTilde μk`. -/
theorem gradHessian_eqpQuadraticModel {Nμ : ℕ}
    {fTilde : EuclideanSpace ℝ (Fin Nμ) → ℝ} {μk : EuclideanSpace ℝ (Fin Nμ)}
    (hf : ContDiffAt ℝ 2 fTilde μk) (μ : EuclideanSpace ℝ (Fin Nμ)) :
    Optimization.gradHessian (eqpQuadraticModel fTilde μk) μ =
      Optimization.gradHessian fTilde μk := by
  have hfun : eqpQuadraticModel fTilde μk =
      Optimization.quadraticModel (fTilde μk) (gradient fTilde μk)
        (Optimization.gradHessian fTilde μk) μk :=
    funext (eqpQuadraticModel_def fTilde μk)
  rw [hfun]
  exact Optimization.gradHessian_quadraticModel _ _
    (Optimization.isSymmetric_gradHessian hf le_rfl) μk μ

end EQPQuadraticModel

/-! ## 2. Error Indicator, Tolerance Splitting, and Basis Dimension Bound -/

/-- Computable gradient error indicator
$\varphi_k = \kappa_1 \delta_{\mathrm{rp},k} + \kappa_2 \delta_{\mathrm{ra},k} +
  \kappa_3 \delta_{\mathrm{ga},k}$ (`trammo.tex:180`). -/
def eqpGradIndicator (κ₁ κ₂ κ₃ δ_rp δ_ra δ_ga : ℝ) : ℝ :=
  κ₁ * δ_rp + κ₂ * δ_ra + κ₃ * δ_ga

/-- Definitional unfolding of `eqpGradIndicator`. -/
theorem eqpGradIndicator_def (κ₁ κ₂ κ₃ δ_rp δ_ra δ_ga : ℝ) :
    eqpGradIndicator κ₁ κ₂ κ₃ δ_rp δ_ra δ_ga = κ₁ * δ_rp + κ₂ * δ_ra + κ₃ * δ_ga := by
  rfl

/-- Split tolerance condition (`eqn:tr:strong_cond`) implies the indicator bound (`eqn:tr:varphi`)
for `eqpGradIndicator`. -/
theorem eqpGradIndicator_le_of_strong_cond {κ₁ κ₂ κ₃ δ_rp δ_ra δ_ga gNorm Δ κHat : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃)
    (hrp : δ_rp ≤ (κHat / (3 * κ₁)) * min gNorm Δ)
    (hra : δ_ra ≤ (κHat / (3 * κ₂)) * min gNorm Δ)
    (hga : δ_ga ≤ (κHat / (3 * κ₃)) * min gNorm Δ)
    (hκ₁_ne : κ₁ ≠ 0) (hκ₂_ne : κ₂ ≠ 0) (hκ₃_ne : κ₃ ≠ 0) :
    eqpGradIndicator κ₁ κ₂ κ₃ δ_rp δ_ra δ_ga ≤ κHat * min gNorm Δ := by
  rw [eqpGradIndicator_def]
  have h1 : κ₁ * δ_rp ≤ (κHat / 3) * min gNorm Δ := by
    calc κ₁ * δ_rp ≤ κ₁ * ((κHat / (3 * κ₁)) * min gNorm Δ) :=
          mul_le_mul_of_nonneg_left hrp hκ₁
      _ = (κHat / 3) * min gNorm Δ := by field_simp [hκ₁_ne]
  have h2 : κ₂ * δ_ra ≤ (κHat / 3) * min gNorm Δ := by
    calc κ₂ * δ_ra ≤ κ₂ * ((κHat / (3 * κ₂)) * min gNorm Δ) :=
          mul_le_mul_of_nonneg_left hra hκ₂
      _ = (κHat / 3) * min gNorm Δ := by field_simp [hκ₂_ne]
  have h3 : κ₃ * δ_ga ≤ (κHat / 3) * min gNorm Δ := by
    calc κ₃ * δ_ga ≤ κ₃ * ((κHat / (3 * κ₃)) * min gNorm Δ) :=
          mul_le_mul_of_nonneg_left hga hκ₃
      _ = (κHat / 3) * min gNorm Δ := by field_simp [hκ₃_ne]
  linarith

/-- Tolerance-splitting implication (`eqn:tr:strong_cond` → `eqn:tr:asym_err`):
if the Euclidean gradient error is bounded by
$c_3' \delta_{\mathrm{rp}} + c_4' \delta_{\mathrm{ra}} + \sqrt{N_\mu}\,\delta_{\mathrm{ga}}$
and the three tolerances satisfy the split conditions (`eqn:tr:strong_cond`), then the
asymptotic inexact-gradient condition `(AT4)` holds with explicit constant
$\xi = \hat\kappa (c_3' / (3 \kappa_1) + c_4' / (3 \kappa_2) + \sqrt{N_\mu} / (3 \kappa_3))$. -/
theorem asymptotic_grad_err_of_strong_cond {Nμ : ℕ}
    {gTrue gModel : EuclideanSpace ℝ (Fin Nμ)}
    {c₃' c₄' κ₁ κ₂ κ₃ κHat δ_rp δ_ra δ_ga Δ : ℝ}
    (hc₃' : 0 < c₃') (hc₄' : 0 < c₄')
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hbound : ‖gTrue - gModel‖ ≤ c₃' * δ_rp + c₄' * δ_ra + Real.sqrt Nμ * δ_ga)
    (hrp : δ_rp ≤ (κHat / (3 * κ₁)) * min ‖gModel‖ Δ)
    (hra : δ_ra ≤ (κHat / (3 * κ₂)) * min ‖gModel‖ Δ)
    (hga : δ_ga ≤ (κHat / (3 * κ₃)) * min ‖gModel‖ Δ) :
    ‖gModel - gTrue‖ ≤
      (κHat * (c₃' / (3 * κ₁) + c₄' / (3 * κ₂) + Real.sqrt Nμ / (3 * κ₃))) *
        min ‖gModel‖ Δ := by
  rw [norm_sub_rev]
  have h1 : c₃' * δ_rp ≤ (κHat * (c₃' / (3 * κ₁))) * min ‖gModel‖ Δ := by
    calc
      c₃' * δ_rp ≤ c₃' * ((κHat / (3 * κ₁)) * min ‖gModel‖ Δ) :=
        mul_le_mul_of_nonneg_left hrp hc₃'.le
      _ = (κHat * (c₃' / (3 * κ₁))) * min ‖gModel‖ Δ := by field_simp [hκ₁.ne']
  have h2 : c₄' * δ_ra ≤ (κHat * (c₄' / (3 * κ₂))) * min ‖gModel‖ Δ := by
    calc
      c₄' * δ_ra ≤ c₄' * ((κHat / (3 * κ₂)) * min ‖gModel‖ Δ) :=
        mul_le_mul_of_nonneg_left hra hc₄'.le
      _ = (κHat * (c₄' / (3 * κ₂))) * min ‖gModel‖ Δ := by field_simp [hκ₂.ne']
  have h3 : Real.sqrt Nμ * δ_ga ≤ (κHat * (Real.sqrt Nμ / (3 * κ₃))) * min ‖gModel‖ Δ := by
    calc
      Real.sqrt Nμ * δ_ga ≤ Real.sqrt Nμ * ((κHat / (3 * κ₃)) * min ‖gModel‖ Δ) :=
        mul_le_mul_of_nonneg_left hga (Real.sqrt_nonneg _)
      _ = (κHat * (Real.sqrt Nμ / (3 * κ₃))) * min ‖gModel‖ Δ := by field_simp [hκ₃.ne']
  have hsum :
      (κHat * (c₃' / (3 * κ₁))) * min ‖gModel‖ Δ +
        (κHat * (c₄' / (3 * κ₂))) * min ‖gModel‖ Δ +
        (κHat * (Real.sqrt Nμ / (3 * κ₃))) * min ‖gModel‖ Δ =
      (κHat * (c₃' / (3 * κ₁) + c₄' / (3 * κ₂) + Real.sqrt Nμ / (3 * κ₃))) *
        min ‖gModel‖ Δ := by ring
  linarith

/-- Any injective (full-column-rank) reduced basis
$\Phi : \mathbb{R}^n \to \mathbb{R}^{N_u}$ satisfies $n \le N_u$, ensuring that the
$\ell_2$-to-$\ell_\infty$ dimension factor $\sqrt{n_k} \le \sqrt{N_u}$ is uniformly bounded
across all trust-region iterations independently of $p_k$ and $q_k$. -/
theorem rank_le_ambient_dim {Nu n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu))
    (hinj : Function.Injective Φ) :
    n ≤ Nu := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := Φ.toLinearMap) hinj
  simpa [finrank_euclideanSpace_fin] using h

/-! ## 3. Uniform EQP Regularity Across Trust-Region Iterations -/

/-- Uniform Assumption 3 (`assum:eqp`) across the sequence of reduced bases `Φ k` in
Algorithm 2 (`alg:tr_hyp`): each iteration `k` satisfies `EQPAssumptions` on `(Y k, D, Rcal)`
with a single `k`-independent tuple of regularity, inverse-Jacobian, and adjoint-domain
bounds `(L_ru, L_ju, L_rμ, L_jμ, M_rμ, M_D, B_Z)`. -/
structure UniformEQPAssumptions {Ne Nμ : ℕ} (n : ℕ → ℕ)
    (rTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (n k)))
    (jTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (Y Z : ∀ k, Set (EuclideanSpace ℝ (Fin (n k))))
    (D : Set (EuclideanSpace ℝ (Fin Nμ)))
    (Rcal : Set (Fin Ne → ℝ)) : Prop where
  /-- Pointwise Assumption 3 at every iteration `k`. -/
  heqp : ∀ k, EQPAssumptions (rTilde k) (jTilde k) (Y k) D Rcal
  /-- Uniform bound on the adjoint subsets `Z k`. -/
  hZ_unif : ∃ B_Z ≥ 0, ∀ k, ∀ z ∈ Z k, ‖z‖ ≤ B_Z
  /-- Uniform state-Jacobian Lipschitz constant across `k`. -/
  hru_unif : ∃ L_ru ≥ 0, ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k,
    ‖partDeriv₁ (rTilde k ρ) y₁ μ - partDeriv₁ (rTilde k ρ) y₂ μ‖ ≤ L_ru * ‖y₁ - y₂‖
  /-- Uniform state-gradient Lipschitz constant across `k`. -/
  hju_unif : ∃ L_ju ≥ 0, ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k,
    ‖partGrad₁ (jTilde k ρ) y₁ μ - partGrad₁ (jTilde k ρ) y₂ μ‖ ≤ L_ju * ‖y₁ - y₂‖
  /-- Uniform parameter-Jacobian Lipschitz constant across `k`. -/
  hrμ_unif : ∃ L_rμ ≥ 0, ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k,
    ‖partDeriv₂ (rTilde k ρ) y₁ μ - partDeriv₂ (rTilde k ρ) y₂ μ‖ ≤ L_rμ * ‖y₁ - y₂‖
  /-- Uniform parameter-gradient Lipschitz constant across `k`. -/
  hjμ_unif : ∃ L_jμ ≥ 0, ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k,
    ‖partGrad₂ (jTilde k ρ) y₁ μ - partGrad₂ (jTilde k ρ) y₂ μ‖ ≤ L_jμ * ‖y₁ - y₂‖
  /-- Uniform bound on the parameter Jacobian `∂_μ rTilde` across `k`. -/
  hrμ_bdd_unif : ∃ M_rμ ≥ 0, ∀ k, ∀ ρ ∈ Rcal, ∀ y ∈ Y k, ∀ μ ∈ D,
    ‖partDeriv₂ (rTilde k ρ) y μ‖ ≤ M_rμ
  /-- Uniform inverse bound on the mean-value Jacobian across `k`. -/
  hD_inv_unif : ∃ M_D > 0, ∀ k, ∀ ρ ∈ Rcal, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k, ∀ μ ∈ D,
    ∃ e : EuclideanSpace ℝ (Fin (n k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n k)),
      e.toContinuousLinearMap = meanValueJacobian (rTilde k ρ) y₁ y₂ μ ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ M_D

private theorem uniform_eqp_gradReconstruct_errbnd {Ne Nμ : ℕ} {n : ℕ → ℕ}
    {rTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (n k))}
    {jTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Y Z : ∀ k, Set (EuclideanSpace ℝ (Fin (n k)))}
    {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {Rcal : Set (Fin Ne → ℝ)}
    {yTildeStar lamTildeStar : ∀ k, (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin (n k))}
    (hunif : UniformEQPAssumptions n rTilde jTilde Y Z D Rcal)
    (hyTilde_sol : ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde k ρ (yTildeStar k ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde k ρ) (jTilde k ρ) (lamTildeStar k ρ μ) (yTildeStar k ρ μ) μ = 0) :
    ∃ τ' ω' : ℝ, 0 < τ' ∧ 0 < ω' ∧
      ∀ k, ∀ ρ ∈ Rcal, ∀ μ ∈ D, ∀ y ∈ Y k, ∀ z ∈ Z k,
        ‖gradReconstruct (rTilde k ρ) (jTilde k ρ) (lamTildeStar k ρ μ) (yTildeStar k ρ μ) μ -
          gradReconstruct (rTilde k ρ) (jTilde k ρ) z y μ‖ ≤
          τ' * ‖rTilde k ρ (y, μ)‖ +
          ω' * ‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ := by
  obtain ⟨B_Z, hBZ0, hBZ⟩ := hunif.hZ_unif
  obtain ⟨L_ru, hLru0, hLru⟩ := hunif.hru_unif
  obtain ⟨L_ju, hLju0, hLju⟩ := hunif.hju_unif
  obtain ⟨L_rμ, hLrμ0, hLrμ⟩ := hunif.hrμ_unif
  obtain ⟨L_jμ, hLjμ0, hLjμ⟩ := hunif.hjμ_unif
  obtain ⟨M_rμ, hMrμ0, hMrμ⟩ := hunif.hrμ_bdd_unif
  obtain ⟨M_D, hMD0, hDinv⟩ := hunif.hD_inv_unif
  let τ : ℝ := M_D * (L_ru * B_Z + L_ju) * M_D + 1
  let τ' : ℝ := (L_jμ + L_rμ * B_Z) * M_D + M_rμ * τ + 1
  let ω' : ℝ := M_rμ * M_D + 1
  have hτ'0 : 0 < τ' := by
    have h1 : 0 ≤ (L_jμ + L_rμ * B_Z) * M_D := by positivity
    have h2 : 0 ≤ M_rμ * τ := by
      have hτ0 : 0 ≤ τ := by dsimp only [τ]; positivity
      exact mul_nonneg hMrμ0 hτ0
    linarith
  have hω'0 : 0 < ω' := by
    have : 0 ≤ M_rμ * M_D := by positivity
    linarith
  refine ⟨τ', ω', hτ'0, hω'0, fun k ρ hρ μ hμ y hy z hz ↦ ?_⟩
  have hreg := hunif.heqp k
  have hyStar_mem : yTildeStar k ρ μ ∈ Y k :=
    hreg.hsol_mem ρ hρ μ hμ (yTildeStar k ρ μ) (hyTilde_sol k ρ hρ μ hμ)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (yTildeStar k ρ μ - y) ∈ Y k := by
    intro t ht
    have hEq : y + t • (yTildeStar k ρ μ - y) = (1 - t) • y + t • yTildeStar k ρ μ := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hEq]
    exact hreg.hU_conv hy hyStar_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hmvt : rTilde k ρ (yTildeStar k ρ μ, μ) - rTilde k ρ (y, μ) =
      meanValueJacobian (rTilde k ρ) (yTildeStar k ρ μ) y μ (yTildeStar k ρ μ - y) := by
    refine sub_eq_meanValueJacobian_apply
      (fun t ht ↦ hreg.hr_diff ρ hρ _ (hseg t ht) μ hμ) ?_
    have hγ : Continuous (fun t : ℝ ↦ y + t • (yTildeStar k ρ μ - y)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hreg.hr_jac_cont ρ hρ μ hμ).comp hγ.continuousOn fun t ht ↦ hseg t ht
  obtain ⟨eD, heD_eq, heD_norm⟩ := hDinv k ρ hρ (yTildeStar k ρ μ) hyStar_mem y hy μ hμ
  have hprim : ‖yTildeStar k ρ μ - y‖ ≤ M_D * ‖rTilde k ρ (y, μ)‖ := by
    have hdiff_eq : -rTilde k ρ (y, μ) = eD (yTildeStar k ρ μ - y) := by
      rw [← zero_sub, ← hyTilde_sol k ρ hρ μ hμ, hmvt, ← heD_eq]; rfl
    have hinv_eq : yTildeStar k ρ μ - y = eD.symm (-rTilde k ρ (y, μ)) := by
      rw [hdiff_eq, ContinuousLinearEquiv.symm_apply_apply]
    calc
      ‖yTildeStar k ρ μ - y‖ = ‖eD.symm.toContinuousLinearMap (-rTilde k ρ (y, μ))‖ := by
        rw [hinv_eq]; rfl
      _ ≤ ‖eD.symm.toContinuousLinearMap‖ * ‖-rTilde k ρ (y, μ)‖ :=
        eD.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ M_D * ‖rTilde k ρ (y, μ)‖ := by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_right heD_norm (norm_nonneg _)
  obtain ⟨eJ, heJ_eq, heJ_norm⟩ :=
    hDinv k ρ hρ (yTildeStar k ρ μ) hyStar_mem (yTildeStar k ρ μ) hyStar_mem μ hμ
  rw [meanValueJacobian_self] at heJ_eq
  have hadj_id : (partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (z - lamTildeStar k ρ μ) =
      adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ +
        ((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
          (partDeriv₁ (rTilde k ρ) y μ).adjoint) z +
        (partGrad₁ (jTilde k ρ) y μ - partGrad₁ (jTilde k ρ) (yTildeStar k ρ μ) μ) := by
    have hsol0 : (partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ) =
        partGrad₁ (jTilde k ρ) (yTildeStar k ρ μ) μ := by
      have h := hlamTilde_sol k ρ hρ μ hμ
      rw [adjointResidual_def] at h
      exact sub_eq_zero.mp h
    rw [map_sub, hsol0, adjointResidual_def, sub_apply]
    abel
  have hinv_adj : z - lamTildeStar k ρ μ =
      eJ.symm.toContinuousLinearMap.adjoint
        ((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (z - lamTildeStar k ρ μ)) := by
    have hcomp : eJ.symm.toContinuousLinearMap.adjoint.comp
        (partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n k))) := by
      rw [← ContinuousLinearMap.adjoint_comp, ← heJ_eq]
      have h1 : eJ.toContinuousLinearMap.comp eJ.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n k))) := by ext v; simp
      rw [h1, ContinuousLinearMap.adjoint_id]
    have h2 := congrArg
      (fun L : EuclideanSpace ℝ (Fin (n k)) →L[ℝ] EuclideanSpace ℝ (Fin (n k)) ↦
        L (z - lamTildeStar k ρ μ)) hcomp
    simpa [ContinuousLinearMap.comp_apply] using h2.symm
  have hadj_rhs :
      ‖(partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (z - lamTildeStar k ρ μ)‖ ≤
      ‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ +
        (L_ru * B_Z + L_ju) * ‖yTildeStar k ρ μ - y‖ := by
    rw [hadj_id]
    have htri1 := norm_add_le
      (adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ +
        ((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
          (partDeriv₁ (rTilde k ρ) y μ).adjoint) z)
      (partGrad₁ (jTilde k ρ) y μ - partGrad₁ (jTilde k ρ) (yTildeStar k ρ μ) μ)
    have htri2 := norm_add_le (adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ)
      (((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
        (partDeriv₁ (rTilde k ρ) y μ).adjoint) z)
    have ht1 : ‖((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
        (partDeriv₁ (rTilde k ρ) y μ).adjoint) z‖ ≤ L_ru * B_Z * ‖yTildeStar k ρ μ - y‖ := by
      calc
        ‖((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
            (partDeriv₁ (rTilde k ρ) y μ).adjoint) z‖
            ≤ ‖(partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
                (partDeriv₁ (rTilde k ρ) y μ).adjoint‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ - partDeriv₁ (rTilde k ρ) y μ‖ * ‖z‖ := by
              rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (L_ru * ‖yTildeStar k ρ μ - y‖) * B_Z :=
              mul_le_mul (hLru k ρ hρ μ hμ (yTildeStar k ρ μ) hyStar_mem y hy) (hBZ k z hz)
                (norm_nonneg _) (by positivity)
        _ = L_ru * B_Z * ‖yTildeStar k ρ μ - y‖ := by ring
    have ht2 : ‖partGrad₁ (jTilde k ρ) y μ - partGrad₁ (jTilde k ρ) (yTildeStar k ρ μ) μ‖ ≤
        L_ju * ‖yTildeStar k ρ μ - y‖ := by
      rw [norm_sub_rev]
      exact hLju k ρ hρ μ hμ (yTildeStar k ρ μ) hyStar_mem y hy
    linarith
  have hadj : ‖lamTildeStar k ρ μ - z‖ ≤
      τ * ‖rTilde k ρ (y, μ)‖ + M_D * ‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ := by
    have h1 : ‖lamTildeStar k ρ μ - z‖ ≤
        M_D * (‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ +
          (L_ru * B_Z + L_ju) * ‖yTildeStar k ρ μ - y‖) := by
      rw [norm_sub_rev, hinv_adj]
      calc
        ‖eJ.symm.toContinuousLinearMap.adjoint
            ((partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (z - lamTildeStar k ρ μ))‖
            ≤ ‖eJ.symm.toContinuousLinearMap.adjoint‖ *
                ‖(partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (z - lamTildeStar k ρ μ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖eJ.symm.toContinuousLinearMap‖ *
              ‖(partDeriv₁ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint
                (z - lamTildeStar k ρ μ)‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ M_D * (‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ +
              (L_ru * B_Z + L_ju) * ‖yTildeStar k ρ μ - y‖) :=
              mul_le_mul heJ_norm hadj_rhs (norm_nonneg _) hMD0.le
    have h2 : M_D * ((L_ru * B_Z + L_ju) * ‖yTildeStar k ρ μ - y‖) ≤
        (M_D * (L_ru * B_Z + L_ju) * M_D) * ‖rTilde k ρ (y, μ)‖ := by
      calc
        M_D * ((L_ru * B_Z + L_ju) * ‖yTildeStar k ρ μ - y‖)
            = (M_D * (L_ru * B_Z + L_ju)) * ‖yTildeStar k ρ μ - y‖ := by ring
        _ ≤ (M_D * (L_ru * B_Z + L_ju)) * (M_D * ‖rTilde k ρ (y, μ)‖) :=
            mul_le_mul_of_nonneg_left hprim (by positivity)
        _ = (M_D * (L_ru * B_Z + L_ju) * M_D) * ‖rTilde k ρ (y, μ)‖ := by ring
    have hr_nn : 0 ≤ ‖rTilde k ρ (y, μ)‖ := norm_nonneg _
    dsimp only [τ]
    nlinarith
  have hgrad_split :
      gradReconstruct (rTilde k ρ) (jTilde k ρ) (lamTildeStar k ρ μ) (yTildeStar k ρ μ) μ -
        gradReconstruct (rTilde k ρ) (jTilde k ρ) z y μ =
      (partGrad₂ (jTilde k ρ) (yTildeStar k ρ μ) μ - partGrad₂ (jTilde k ρ) y μ) -
        (partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ - z) -
        ((partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
          (partDeriv₂ (rTilde k ρ) y μ).adjoint) z := by
    rw [gradReconstruct_def, gradReconstruct_def, map_sub, sub_apply]
    abel
  rw [hgrad_split]
  have htri1 := norm_sub_le
    ((partGrad₂ (jTilde k ρ) (yTildeStar k ρ μ) μ - partGrad₂ (jTilde k ρ) y μ) -
      (partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ - z))
    (((partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
      (partDeriv₂ (rTilde k ρ) y μ).adjoint) z)
  have htri2 := norm_sub_le
    (partGrad₂ (jTilde k ρ) (yTildeStar k ρ μ) μ - partGrad₂ (jTilde k ρ) y μ)
    ((partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ - z))
  have ht1 : ‖partGrad₂ (jTilde k ρ) (yTildeStar k ρ μ) μ - partGrad₂ (jTilde k ρ) y μ‖ ≤
      L_jμ * ‖yTildeStar k ρ μ - y‖ :=
    hLjμ k ρ hρ μ hμ (yTildeStar k ρ μ) hyStar_mem y hy
  have ht2 : ‖(partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ - z)‖ ≤
      M_rμ * ‖lamTildeStar k ρ μ - z‖ := by
    calc
      ‖(partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint (lamTildeStar k ρ μ - z)‖
          ≤ ‖(partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint‖ *
              ‖lamTildeStar k ρ μ - z‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ‖ * ‖lamTildeStar k ρ μ - z‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ M_rμ * ‖lamTildeStar k ρ μ - z‖ :=
            mul_le_mul_of_nonneg_right (hMrμ k ρ hρ (yTildeStar k ρ μ) hyStar_mem μ hμ)
              (norm_nonneg _)
  have ht3 : ‖((partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
      (partDeriv₂ (rTilde k ρ) y μ).adjoint) z‖ ≤ L_rμ * B_Z * ‖yTildeStar k ρ μ - y‖ := by
    calc
      ‖((partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
          (partDeriv₂ (rTilde k ρ) y μ).adjoint) z‖
          ≤ ‖(partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ).adjoint -
              (partDeriv₂ (rTilde k ρ) y μ).adjoint‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖partDeriv₂ (rTilde k ρ) (yTildeStar k ρ μ) μ - partDeriv₂ (rTilde k ρ) y μ‖ * ‖z‖ := by
            rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (L_rμ * ‖yTildeStar k ρ μ - y‖) * B_Z :=
            mul_le_mul (hLrμ k ρ hρ μ hμ (yTildeStar k ρ μ) hyStar_mem y hy) (hBZ k z hz)
              (norm_nonneg _) (by positivity)
      _ = L_rμ * B_Z * ‖yTildeStar k ρ μ - y‖ := by ring
  have hu_term : (L_jμ + L_rμ * B_Z) * ‖yTildeStar k ρ μ - y‖ ≤
      (L_jμ + L_rμ * B_Z) * M_D * ‖rTilde k ρ (y, μ)‖ := by
    calc
      (L_jμ + L_rμ * B_Z) * ‖yTildeStar k ρ μ - y‖
          ≤ (L_jμ + L_rμ * B_Z) * (M_D * ‖rTilde k ρ (y, μ)‖) :=
            mul_le_mul_of_nonneg_left hprim (by positivity)
      _ = (L_jμ + L_rμ * B_Z) * M_D * ‖rTilde k ρ (y, μ)‖ := by ring
  have hlam_term : M_rμ * ‖lamTildeStar k ρ μ - z‖ ≤
      M_rμ * (τ * ‖rTilde k ρ (y, μ)‖ +
        M_D * ‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖) :=
    mul_le_mul_of_nonneg_left hadj hMrμ0
  have hr_nn : 0 ≤ ‖rTilde k ρ (y, μ)‖ := norm_nonneg _
  have ha_nn : 0 ≤ ‖adjointResidual (rTilde k ρ) (jTilde k ρ) z y μ‖ := norm_nonneg _
  dsimp only [τ', ω']
  nlinarith

/-! ## 4. Theorem 2 (`eqn:tr:inf_mk`): Global Convergence of EQP/TR (Algorithm 2) -/

/-- **Theorem 2 (`trammo.tex:253-278`, `eqn:tr:inf_mk`)**:
Under Assumptions `(AT1)`–`(AT3)` and Assumptions 2–3 (with uniform EQP regularity across
iterations and $\mathcal{R}$ containing all EQP constraint sets), the iterates $\{\mu_k\}$ and
quadratic hyperreduced models $\{m_k\}$ generated by Algorithm 2 (`alg:tr_hyp`) satisfy
$$\liminf_{k \to \infty} \|\nabla m_k(\mu_k)\|_2
  = \liminf_{k \to \infty} \|\nabla f(\mu_k)\|_2 = 0,$$
independent of the reduced-basis snapshot counts $p_k, q_k$ (since full column rank of
$\Phi_k$ implies $n_k \le N_u$ uniformly). -/
theorem eqp_tr_global_convergence {Ne Nu Nμ : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {n : ℕ → ℕ}
    {Φ : ∀ k, EuclideanSpace ℝ (Fin (n k)) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {rTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (n k))}
    {jTilde : ∀ k, (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin (n k)) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {yHatStar lamHatStar : ∀ k, EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (n k))}
    {yTildeStar lamTildeStar : ∀ k, (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin (n k))}
    {U : Set (EuclideanSpace ℝ (Fin Nu))}
    {Y Z : ∀ k, Set (EuclideanSpace ℝ (Fin (n k)))}
    {D : Set (EuclideanSpace ℝ (Fin Nμ))}
    {Rcal : Set (Fin Ne → ℝ)}
    {μ μHat : ℕ → EuclideanSpace ℝ (Fin Nμ)}
    {Δ : ℕ → ℝ}
    {ρ : ℕ → (Fin Ne → ℝ)}
    {Ξ : ℕ → Set (EuclideanSpace ℝ (Fin Nμ))}
    {δ_rp δ_ra δ_ga : ℕ → ℝ}
    {params : Optimization.InexactTRParams}
    {κf κm κ₁ κ₂ κ₃ κHat : ℝ}
    -- Objective & model definitions (eqn:tr:mk)
    {f : EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {fTilde : ℕ → EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {m : ℕ → EuclideanSpace ℝ (Fin Nμ) → ℝ}
    (hf_eq : f = reducedQoI j uStar)
    (hfTilde_eq : ∀ k, fTilde k = reducedQoI (jTilde k (ρ k)) (yTildeStar k (ρ k)))
    (hm_eq : ∀ k, m k = eqpQuadraticModel (fTilde k) (μ k))
    -- Assumptions (AT1)-(AT3)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_bdd : ∃ fMin : ℝ, ∀ x : EuclideanSpace ℝ (Fin Nμ), fMin ≤ f x)
    (hκf : 0 < κf) (hκm : 1 < κm)
    (hf_hess : ∀ x : EuclideanSpace ℝ (Fin Nμ), ‖Optimization.gradHessian f x‖ ≤ κf)
    (hm_hess : ∀ k (x : EuclideanSpace ℝ (Fin Nμ)), ‖Optimization.gradHessian (m k) x‖ ≤ κm - 1)
    -- Assumptions 2 and uniform 3
    (hHDM : HDMAssumptions r j U D)
    (hEQP : UniformEQPAssumptions n rTilde jTilde Y Z D Rcal)
    (hD_open : IsOpen D)
    (hΦ_inj : ∀ k, Function.Injective (Φ k))
    (hunit_r : ∀ k, rTilde k unitWeights = romResidual r (Φ k))
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_diff : ∀ x ∈ D, DifferentiableAt ℝ uStar x)
    (huStar_sol : ∀ x ∈ D, r (uStar x, x) = 0)
    (hlamStar_sol : ∀ x ∈ D, adjointResidual r j (lamStar x) (uStar x) x = 0)
    (hyHat_sol : ∀ k, ∀ x ∈ D, romResidual r (Φ k) (yHatStar k x, x) = 0)
    (hlamHat_sol : ∀ k, ∀ x ∈ D,
      adjointResidual (romResidual r (Φ k)) (romQoI j (Φ k)) (lamHatStar k x) (yHatStar k x) x = 0)
    (hyTilde_diff : ∀ k, ∀ ρ' ∈ Rcal, ∀ x ∈ D, DifferentiableAt ℝ (yTildeStar k ρ') x)
    (hyTilde_sol : ∀ k, ∀ ρ' ∈ Rcal, ∀ x ∈ D, rTilde k ρ' (yTildeStar k ρ' x, x) = 0)
    (hlamTilde_sol : ∀ k, ∀ ρ' ∈ Rcal, ∀ x ∈ D,
      adjointResidual (rTilde k ρ') (jTilde k ρ') (lamTildeStar k ρ' x) (yTildeStar k ρ' x) x = 0)
    (hlamHat_mem : ∀ k, ∀ x ∈ D, lamHatStar k x ∈ Z k)
    -- Algorithm 2 iterate membership, basis inclusion (eqn:tr:construct_basis), EQP constraints
    -- (eqn:tr:conv_constr_set), and split tolerance conditions (eqn:tr:strong_cond)
    (hμ_mem_D : ∀ k, μ k ∈ D)
    (hμ_mem_Ξ : ∀ k, μ k ∈ Ξ k)
    (hρ_mem_R : ∀ k, ρ k ∈ Rcal)
    (hu_in_ran : ∀ k, uStar (μ k) ∈ Set.range (Φ k))
    (hlam_in_ran : ∀ k, lamStar (μ k) ∈ Set.range (Φ k))
    (hρ_rp : ∀ k, ρ k ∈ eqpPrimalResSet (romResidual r (Φ k)) (rTilde k) (yHatStar k) (Ξ k)
      (δ_rp k))
    (hρ_ra : ∀ k, ρ k ∈ eqpAdjointResSet
      (adjointResidual (romResidual r (Φ k)) (romQoI j (Φ k)))
      (fun ρ' ↦ adjointResidual (rTilde k ρ') (jTilde k ρ'))
      (lamHatStar k) (yHatStar k) (Ξ k) (δ_ra k))
    (hρ_ga : ∀ k, ρ k ∈ eqpGradSet
      (gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k)))
      (fun ρ' ↦ gradReconstruct (rTilde k ρ') (jTilde k ρ'))
      (lamHatStar k) (yHatStar k) (Ξ k) (δ_ga k))
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hκHat : 0 < κHat)
    (hδ_rp : ∀ k, δ_rp k ≤ (κHat / (3 * κ₁)) * min ‖gradient (m k) (μ k)‖ (Δ k))
    (hδ_ra : ∀ k, δ_ra k ≤ (κHat / (3 * κ₂)) * min ‖gradient (m k) (μ k)‖ (Δ k))
    (hδ_ga : ∀ k, δ_ga k ≤ (κHat / (3 * κ₃)) * min ‖gradient (m k) (μ k)‖ (Δ k))
    -- Trust-region step / acceptance / radius update sequence (Algorithm 1/2)
    (hseq : Optimization.IsInexactTRSequence f m μ μHat Δ params κm) :
    (∀ ε > 0, (∃ᶠ k in Filter.atTop, ‖gradient (m k) (μ k)‖ < ε) ∧
      (∃ᶠ k in Filter.atTop, ‖gradient f (μ k)‖ < ε)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient (m k) (μ k)‖) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (μ k)‖) ∧
    Filter.liminf (fun k ↦ ‖gradient (m k) (μ k)‖) Filter.atTop = 0 ∧
    Filter.liminf (fun k ↦ ‖gradient f (μ k)‖) Filter.atTop = 0 := by
  obtain ⟨c₃₀, c₄₀, hc₃₀, hc₄₀, heqp_err⟩ :=
    uniform_eqp_gradReconstruct_errbnd hEQP hyTilde_sol hlamTilde_sol
  let c₃' : ℝ := c₃₀ * max (Real.sqrt Nu) 1
  let c₄' : ℝ := c₄₀ * max (Real.sqrt Nu) 1
  have hc₃' : 0 < c₃' := mul_pos hc₃₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hc₄' : 0 < c₄' := mul_pos hc₄₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let ξ : ℝ := κHat * (c₃' / (3 * κ₁) + c₄' / (3 * κ₂) + Real.sqrt Nμ / (3 * κ₃))
  have hξ : 0 < ξ := by
    have h1 : 0 < c₃' / (3 * κ₁) := div_pos hc₃' (by positivity)
    have h2 : 0 < c₄' / (3 * κ₂) := div_pos hc₄' (by positivity)
    have h3 : 0 ≤ Real.sqrt Nμ / (3 * κ₃) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
    exact mul_pos hκHat (by linarith)
  have hm_c2 : ∀ k, ContDiff ℝ 2 (m k) := fun k ↦ by
    rw [hm_eq k]
    exact eqpQuadraticModel_contDiff (fTilde k) (μ k)
  have hgrad_err : ∀ k, ‖gradient (m k) (μ k) - gradient f (μ k)‖ ≤
      ξ * min ‖gradient (m k) (μ k)‖ (Δ k) := by
    intro k
    have hμD : μ k ∈ D := hμ_mem_D k
    have hρR : ρ k ∈ Rcal := hρ_mem_R k
    have hreg := hEQP.heqp k
    have hyHat_mem : yHatStar k (μ k) ∈ Y k :=
      hreg.hsol_mem unitWeights hunit_mem (μ k) hμD (yHatStar k (μ k))
        (by rw [hunit_r k]; exact hyHat_sol k (μ k) hμD)
    have hyTilde_mem : yTildeStar k (ρ k) (μ k) ∈ Y k :=
      hreg.hsol_mem (ρ k) hρR (μ k) hμD (yTildeStar k (ρ k) (μ k))
        (hyTilde_sol k (ρ k) hρR (μ k) hμD)
    have hrom_uniq : ∀ y : EuclideanSpace ℝ (Fin (n k)),
        romResidual r (Φ k) (y, μ k) = 0 → y = yHatStar k (μ k) := by
      intro y hy
      obtain ⟨y', _, huniq⟩ := hreg.hsol_unique unitWeights hunit_mem (μ k) hμD
      rw [huniq y (by rw [hunit_r k]; exact hy),
        huniq (yHatStar k (μ k)) (by rw [hunit_r k]; exact hyHat_sol k (μ k) hμD)]
    obtain ⟨hΦy, _⟩ := rom_primal_exact_of_mem_range (huStar_sol (μ k) hμD) (hu_in_ran k) hrom_uniq
    have hjac_inv : ∃ e : EuclideanSpace ℝ (Fin (n k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n k)),
        e.toContinuousLinearMap = partDeriv₁ (romResidual r (Φ k)) (yHatStar k (μ k)) (μ k) := by
      obtain ⟨_, _, hDinv⟩ := hreg.hD_inv
      obtain ⟨e, he, _⟩ :=
        hDinv unitWeights hunit_mem (yHatStar k (μ k)) hyHat_mem (yHatStar k (μ k)) hyHat_mem
          (μ k) hμD
      rw [meanValueJacobian_self, hunit_r k] at he
      exact ⟨e, he⟩
    have huStar_mem : uStar (μ k) ∈ U :=
      hHDM.hsol_mem () trivial (μ k) hμD (uStar (μ k)) (huStar_sol (μ k) hμD)
    obtain ⟨hΦlam, _⟩ := rom_adjoint_exact_of_mem_range hΦy
      (hHDM.hr_diff () trivial (uStar (μ k)) huStar_mem (μ k) hμD)
      (hHDM.hj_diff () trivial (uStar (μ k)) huStar_mem (μ k) hμD)
      (hlamStar_sol (μ k) hμD) (hlamHat_sol k (μ k) hμD) (hlam_in_ran k) hjac_inv
    have hgrad_f : gradient f (μ k) =
        gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
          (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) := by
      rw [hf_eq,
        gradient_reducedQoI_eq_gradReconstruct
          (hHDM.hr_diff () trivial (uStar (μ k)) huStar_mem (μ k) hμD)
          (hHDM.hj_diff () trivial (uStar (μ k)) huStar_mem (μ k) hμD)
          (huStar_diff (μ k) hμD)
          (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦ huStar_sol μ' hμ')
          (hlamStar_sol (μ k) hμD),
        gradReconstruct_rom_eq (Φ k)
          (hΦy.symm ▸ hHDM.hr_diff () trivial (uStar (μ k)) huStar_mem (μ k) hμD),
        hΦlam, hΦy]
    have hgrad_m : gradient (m k) (μ k) =
        gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
          (lamTildeStar k (ρ k) (μ k)) (yTildeStar k (ρ k) (μ k)) (μ k) := by
      rw [hm_eq k, gradient_eqpQuadraticModel_self, hfTilde_eq k]
      exact gradient_reducedQoI_eq_gradReconstruct
        (hreg.hr_diff (ρ k) hρR (yTildeStar k (ρ k) (μ k)) hyTilde_mem (μ k) hμD)
        (hreg.hj_diff (ρ k) hρR (yTildeStar k (ρ k) (μ k)) hyTilde_mem (μ k) hμD)
        (hyTilde_diff k (ρ k) hρR (μ k) hμD)
        (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦
          hyTilde_sol k (ρ k) hρR μ' hμ')
        (hlamTilde_sol k (ρ k) hρR (μ k) hμD)
    have hnk_le : Real.sqrt (n k) ≤ max (Real.sqrt Nu) 1 := by
      have hle : (n k : ℝ) ≤ (Nu : ℝ) := Nat.cast_le.mpr (rank_le_ambient_dim (Φ k) (hΦ_inj k))
      exact (Real.sqrt_le_sqrt hle).trans (le_max_left _ _)
    have hrp_inf : linftyNorm (rTilde k (ρ k) (yHatStar k (μ k), μ k)) ≤ δ_rp k := by
      have h := (mem_eqpPrimalResSet_iff.mp (hρ_rp k)) (μ k) (hμ_mem_Ξ k)
      rw [hyHat_sol k (μ k) hμD, zero_sub, linftyNorm_neg] at h
      exact h
    have hra_inf : linftyNorm (adjointResidual (rTilde k (ρ k)) (jTilde k (ρ k))
        (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)) ≤ δ_ra k := by
      have h := (mem_eqpAdjointResSet_iff.mp (hρ_ra k)) (μ k) (hμ_mem_Ξ k)
      rw [hlamHat_sol k (μ k) hμD, zero_sub, linftyNorm_neg] at h
      exact h
    have hga_inf : linftyNorm (gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
        (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
        gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
          (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)) ≤ δ_ga k :=
      (mem_eqpGradSet_iff.mp (hρ_ga k)) (μ k) (hμ_mem_Ξ k)
    have hrp_l2 : ‖rTilde k (ρ k) (yHatStar k (μ k), μ k)‖ ≤
        max (Real.sqrt Nu) 1 * δ_rp k :=
      (norm_le_sqrt_mul_linftyNorm _).trans
        ((mul_le_mul_of_nonneg_right hnk_le (linftyNorm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hrp_inf (le_trans zero_le_one (le_max_right _ _))))
    have hra_l2 : ‖adjointResidual (rTilde k (ρ k)) (jTilde k (ρ k))
        (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)‖ ≤
        max (Real.sqrt Nu) 1 * δ_ra k :=
      (norm_le_sqrt_mul_linftyNorm _).trans
        ((mul_le_mul_of_nonneg_right hnk_le (linftyNorm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hra_inf (le_trans zero_le_one (le_max_right _ _))))
    have hga_l2 : ‖gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
        (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
        gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
          (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)‖ ≤ Real.sqrt Nμ * δ_ga k :=
      (norm_le_sqrt_mul_linftyNorm _).trans
        (mul_le_mul_of_nonneg_left hga_inf (Real.sqrt_nonneg _))
    have hgrad_bnd : ‖gradient f (μ k) - gradient (m k) (μ k)‖ ≤
        c₃' * δ_rp k + c₄' * δ_ra k + Real.sqrt Nμ * δ_ga k := by
      rw [hgrad_f, hgrad_m]
      have hsplit : gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
          (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
          gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
            (lamTildeStar k (ρ k) (μ k)) (yTildeStar k (ρ k) (μ k)) (μ k) =
          (gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
            (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
            gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
              (lamTildeStar k (ρ k) (μ k)) (yTildeStar k (ρ k) (μ k)) (μ k)) +
          (gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
            (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
            gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
              (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)) := by
        abel
      have htri := (hsplit ▸ norm_add_le _ _ :
        ‖gradReconstruct (romResidual r (Φ k)) (romQoI j (Φ k))
            (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k) -
          gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
            (lamTildeStar k (ρ k) (μ k)) (yTildeStar k (ρ k) (μ k)) (μ k)‖ ≤ _)
      have heqp_k := heqp_err k (ρ k) hρR (μ k) hμD (yHatStar k (μ k)) hyHat_mem
        (lamHatStar k (μ k)) (hlamHat_mem k (μ k) hμD)
      rw [norm_sub_rev (gradReconstruct (rTilde k (ρ k)) (jTilde k (ρ k))
        (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k))] at htri
      have hmul3 : c₃₀ * ‖rTilde k (ρ k) (yHatStar k (μ k), μ k)‖ ≤ c₃' * δ_rp k := by
        dsimp only [c₃']
        calc
          c₃₀ * ‖rTilde k (ρ k) (yHatStar k (μ k), μ k)‖ ≤
              c₃₀ * (max (Real.sqrt Nu) 1 * δ_rp k) :=
            mul_le_mul_of_nonneg_left hrp_l2 hc₃₀.le
          _ = c₃₀ * max (Real.sqrt Nu) 1 * δ_rp k := by ring
      have hmul4 : c₄₀ * ‖adjointResidual (rTilde k (ρ k)) (jTilde k (ρ k))
          (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)‖ ≤ c₄' * δ_ra k := by
        dsimp only [c₄']
        calc
          c₄₀ * ‖adjointResidual (rTilde k (ρ k)) (jTilde k (ρ k))
              (lamHatStar k (μ k)) (yHatStar k (μ k)) (μ k)‖ ≤
              c₄₀ * (max (Real.sqrt Nu) 1 * δ_ra k) :=
            mul_le_mul_of_nonneg_left hra_l2 hc₄₀.le
          _ = c₄₀ * max (Real.sqrt Nu) 1 * δ_ra k := by ring
      linarith
    exact asymptotic_grad_err_of_strong_cond hc₃' hc₄' hκ₁ hκ₂ hκ₃ hgrad_bnd
      (hδ_rp k) (hδ_ra k) (hδ_ga k)
  exact Optimization.liminf_norm_grad_eq_zero_of_inexactTR
    hf_c2 hf_bdd hm_c2 hκf hκm hf_hess hm_hess hξ hgrad_err hseq

/-! ## 5. Joint Non-Degenerate Intended-Domain Witness for Theorem 2 -/

/-- Non-degenerate 2-element, 2D state/parameter intended-domain witness verifying that all
hypotheses of `eqp_tr_global_convergence` (Theorem 2) are jointly satisfiable with non-constant
primal/adjoint states `uStar μ = lamStar μ = μ`, strictly inexact hyperreduced gradients
`∇ m_k(μ_k) = (9/8) • μ_k ≠ μ_k = ∇ f(μ_k)` for every `k`, and nontrivial iterates
`μ k = (1/2)^k • (3/5, 4/5)` converging to `0`. -/
theorem eqp_tr_global_convergence_witness :
    let rElem : ∀ _ : Fin 2,
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ p ↦ (1 / 2 : ℝ) • (p.1 - p.2.2)
    let jElem : ∀ _ : Fin 2,
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ p ↦ (1 / 4 : ℝ) * ‖p.1‖ ^ 2
    let P : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ _
    let Φ : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ _
    let r := hdmResidual rElem P P
    let j := hdmQoI jElem P
    let rTilde : ℕ → (Fin 2 → ℝ) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ eqpResidual rElem P P (Φ k)
    let jTilde : ℕ → (Fin 2 → ℝ) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k ↦ eqpQoI jElem P (Φ k)
    let uStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let f := reducedQoI j uStar
    let ρ : ℕ → (Fin 2 → ℝ) := fun _ _ ↦ 9 / 8
    let fTilde : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ reducedQoI (jTilde k (ρ k)) uStar
    let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let μ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • μ₀
    let m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ eqpQuadraticModel (fTilde k) (μ k)
    (∀ x, r (uStar x, x) = 0) ∧
    (∀ k x, rTilde k (ρ k) (uStar x, x) = 0) ∧
    (∀ k, gradient (m k) (μ k) ≠ gradient f (μ k)) ∧
    (∃ (U D : Set (EuclideanSpace ℝ (Fin 2))) (Rcal : Set (Fin 2 → ℝ))
      (μHat : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ : ℕ → ℝ) (params : Optimization.InexactTRParams),
      HDMAssumptions r j U D ∧
      UniformEQPAssumptions (fun _ ↦ 2) rTilde jTilde (fun _ ↦ U) (fun _ ↦ U) D Rcal ∧
      Optimization.IsInexactTRSequence f m μ μHat Δ params 3) ∧
    (∀ ε > 0, (∃ᶠ k in Filter.atTop, ‖gradient (m k) (μ k)‖ < ε) ∧
      (∃ᶠ k in Filter.atTop, ‖gradient f (μ k)‖ < ε)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient (m k) (μ k)‖) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (μ k)‖) ∧
    Filter.liminf (fun k ↦ ‖gradient (m k) (μ k)‖) Filter.atTop = 0 ∧
    Filter.liminf (fun k ↦ ‖gradient f (μ k)‖) Filter.atTop = 0 := by
  intro rElem jElem P Φ r j rTilde jTilde uStar f ρ fTilde μ₀ μ m
  have hμ₀_norm : ‖μ₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [μ₀, Fin.sum_univ_two]
    norm_num
  have hμ_norm : ∀ k, ‖μ k‖ = (1 / 2 : ℝ) ^ k := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hμ₀_norm, mul_one]
  have hμ_le_one : ∀ k, ‖μ k‖ ≤ 1 := fun k ↦ by
    rw [hμ_norm]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hμ_ne : ∀ k, μ k ≠ 0 := fun k h0 ↦ by
    have h1 : ‖μ k‖ = 0 := by rw [h0, norm_zero]
    rw [hμ_norm] at h1
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hr_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), r p = p.1 - p.2 := by
    intro ⟨u, x⟩
    simp only [r, hdmResidual_apply, P, rElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    rw [← add_smul]
    norm_num
  have hj_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      j p = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := by
    intro ⟨u, x⟩
    simp only [j, hdmQoI_apply, P, jElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    ring
  have hrTilde_eq : ∀ (k : ℕ) (ρ' : Fin 2 → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      rTilde k ρ' p = ((ρ' 0 + ρ' 1) / 2) • (p.1 - p.2) := by
    intro k ρ' ⟨y, x⟩
    simp only [rTilde, eqpResidual_apply, P, Φ, rElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply, Fin.sum_univ_two, smul_smul]
    rw [← add_smul]
    congr 1; ring
  have hjTilde_eq : ∀ (k : ℕ) (ρ' : Fin 2 → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      jTilde k ρ' p = ((ρ' 0 + ρ' 1) / 2) * ((1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by
    intro k ρ' ⟨y, x⟩
    simp only [jTilde, eqpQoI_apply, P, Φ, jElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    ring
  have hf_eq_fn : f = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    ext x; simp [f, uStar, hj_eq]
  have hfTilde_eq_fn : ∀ k, fTilde k = fun x ↦ (9 / 8 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    intro k; ext x
    simp only [fTilde, reducedQoI_apply, uStar, hjTilde_eq, ρ]
    norm_num
  have hgrad_f : ∀ x, gradient f x = x := fun x ↦ by
    rw [hf_eq_fn]
    exact (Optimization.gradHessian_half_norm_sq x).1
  have hhess_f : ∀ x, Optimization.gradHessian f x = ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [hf_eq_fn]
    exact (Optimization.gradHessian_half_norm_sq x).2
  have hgrad_fTilde : ∀ k x, gradient (fTilde k) x = (9 / 8 : ℝ) • x := by
    intro k x
    rw [hfTilde_eq_fn k]
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
      have hfd : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
        ((contDiff_const.mul (contDiff_id.norm_sq ℝ) :
          ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)).differentiable
            (by decide)) x
      have hg := hfd.hasGradientAt
      rwa [(Optimization.gradHessian_half_norm_sq x).1] at hg
    have h2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (9 / 8 : ℝ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2)) ((9 / 8 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_iff_hasFDerivAt.mp h1).const_mul (9 / 8 : ℝ)
    exact h2.gradient
  have hhess_fTilde : ∀ k x,
      Optimization.gradHessian (fTilde k) x = (9 / 8 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    intro k x
    have hfn : gradient (fTilde k) = fun y ↦ (9 / 8 : ℝ) • y := funext (hgrad_fTilde k)
    rw [Optimization.gradHessian_def, hfn]
    exact ((hasFDerivAt_id x).const_smul (9 / 8 : ℝ)).fderiv
  have hgrad_m : ∀ k, gradient (m k) (μ k) = (9 / 8 : ℝ) • μ k := fun k ↦ by
    rw [show m k = eqpQuadraticModel (fTilde k) (μ k) from rfl,
      gradient_eqpQuadraticModel_self, hgrad_fTilde k]
  have hstrict_inexact : ∀ k, gradient (m k) (μ k) ≠ gradient f (μ k) := by
    intro k heq
    rw [hgrad_m, hgrad_f] at heq
    have h1 : (9 / 8 : ℝ) • μ k - (1 : ℝ) • μ k = 0 := by
      rw [one_smul, heq, sub_self]
    rw [← sub_smul] at h1
    norm_num at h1
    exact hμ_ne k h1
  -- Build all Theorem 2 inputs and invoke `eqp_tr_global_convergence`
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let Rcal : Set (Fin 2 → ℝ) := {ρ' | (1 / 2 : ℝ) ≤ ρ' 0 + ρ' 1 ∧ ρ' 0 + ρ' 1 ≤ 4}
  let params : Optimization.InexactTRParams :=
    { γ₁ := 1 / 4, γ₂ := 1 / 2, η₁ := 1 / 4, η₂ := 3 / 4, Δmax := 4, κfcd := 1 / 4
      hγ₁ := by norm_num, hγ₁₂ := by norm_num, hγ₂ := by norm_num
      hη₁ := by norm_num, hη₁₂ := by norm_num, hη₂ := by norm_num
      hΔmax := by norm_num, hκfcd := by norm_num }
  let μHat : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) • μ k
  let Δ : ℕ → ℝ := fun _ ↦ 2
  have hfderiv_rTilde : ∀ k (ρ' : Fin 2 → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (rTilde k ρ')
        (((ρ' 0 + ρ' 1) / 2) • (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) -
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)))) p := by
    intro k ρ' p
    have hfn : rTilde k ρ' = fun q ↦ ((ρ' 0 + ρ' 1) / 2) • (q.1 - q.2) :=
      funext (hrTilde_eq k ρ')
    rw [hfn]
    exact (hasFDerivAt_fst.sub hasFDerivAt_snd).const_smul ((ρ' 0 + ρ' 1) / 2)
  have hfderiv_jTilde : ∀ k (ρ' : Fin 2 → ℝ)
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (jTilde k ρ')
        (((ρ' 0 + ρ' 1) / 2) •
          ((innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))))) p := by
    intro k ρ' p
    have hfn : jTilde k ρ' = fun q ↦ ((ρ' 0 + ρ' 1) / 2) * ((1 / 2 : ℝ) * ‖q.1‖ ^ 2) :=
      funext (hjTilde_eq k ρ')
    rw [hfn]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ p.1) p.1 := by
      have hfd : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) p.1 :=
        ((contDiff_const.mul (contDiff_id.norm_sq ℝ) :
          ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)).differentiable
            (by decide)) p.1
      have hg := hfd.hasGradientAt
      rw [(Optimization.gradHessian_half_norm_sq p.1).1, hasGradientAt_iff_hasFDerivAt] at hg
      exact hg
    exact (h1.comp p hasFDerivAt_fst).const_mul ((ρ' 0 + ρ' 1) / 2)
  have hpd1_rTilde : ∀ k (ρ' : Fin 2 → ℝ) (y x : EuclideanSpace ℝ (Fin 2)),
      partDeriv₁ (rTilde k ρ') y x = ((ρ' 0 + ρ' 1) / 2) • ContinuousLinearMap.id ℝ _ := by
    intro k ρ' y x
    rw [partDeriv₁_def, (hfderiv_rTilde k ρ' (y, x)).fderiv]
    ext v; simp
  have hpd2_rTilde : ∀ k (ρ' : Fin 2 → ℝ) (y x : EuclideanSpace ℝ (Fin 2)),
      partDeriv₂ (rTilde k ρ') y x = -(((ρ' 0 + ρ' 1) / 2) • ContinuousLinearMap.id ℝ _) := by
    intro k ρ' y x
    rw [partDeriv₂_def, (hfderiv_rTilde k ρ' (y, x)).fderiv]
    ext w; simp
  have hpg1_jTilde : ∀ k (ρ' : Fin 2 → ℝ) (y x : EuclideanSpace ℝ (Fin 2)),
      partGrad₁ (jTilde k ρ') y x = ((ρ' 0 + ρ' 1) / 2) • y := by
    intro k ρ' y x
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_partGrad₁_eq (hfderiv_jTilde k ρ' (y, x)).differentiableAt v,
      partDeriv₁_apply, (hfderiv_jTilde k ρ' (y, x)).fderiv]
    simp [real_inner_smul_left]
  have hpg2_jTilde : ∀ k (ρ' : Fin 2 → ℝ) (y x : EuclideanSpace ℝ (Fin 2)),
      partGrad₂ (jTilde k ρ') y x = 0 := by
    intro k ρ' y x
    have hfn : (fun x' ↦ jTilde k ρ' (y, x')) = fun _ ↦
        ((ρ' 0 + ρ' 1) / 2) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      ext x'; exact hjTilde_eq k ρ' (y, x')
    rw [partGrad₂_def, hfn]
    exact (hasGradientAt_const _ _).gradient
  have hunit_mem : unitWeights ∈ Rcal := by
    simp [Rcal, unitWeights_apply]; norm_num
  have hρ_mem : ∀ k, ρ k ∈ Rcal := fun k ↦ by
    simp [Rcal, ρ]; norm_num
  have hEQP_k : ∀ k, EQPAssumptions (rTilde k) (jTilde k) U D Rcal := by
    intro k
    refine ⟨Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball, Metric.isBounded_ball,
      fun ρ' _ y _ x _ ↦ (hfderiv_rTilde k ρ' (y, x)).differentiableAt,
      fun ρ' _ x _ ↦ ?_,
      fun ρ' _ y _ x _ ↦ (hfderiv_jTilde k ρ' (y, x)).differentiableAt,
      ⟨4, by norm_num, fun ρ' hρ' x _ y₁ hy₁ y₂ hy₂ ↦ ?_⟩,
      ⟨0, le_rfl, fun ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpd1_rTilde k, hpd1_rTilde k, sub_self, norm_zero]; simp⟩,
      ⟨2, by norm_num, fun ρ' hρ' x _ y₁ _ y₂ _ ↦ ?_⟩,
      ⟨0, le_rfl, fun ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpd2_rTilde k, hpd2_rTilde k, sub_self, norm_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpg2_jTilde k, hpg2_jTilde k, sub_self, norm_zero]; simp⟩,
      ⟨2, by norm_num, fun ρ' hρ' y _ x _ ↦ ?_⟩,
      ⟨4, by norm_num, fun ρ' hρ' y₁ _ y₂ _ x _ ↦ ?_⟩,
      fun ρ' hρ' x _ ↦ ?_,
      fun ρ' hρ' x hx y hy ↦ ?_⟩
    · have hfn : (fun y ↦ partDeriv₁ (rTilde k ρ') y x) =
          fun _ ↦ ((ρ' 0 + ρ' 1) / 2) • ContinuousLinearMap.id ℝ _ :=
        funext fun y ↦ hpd1_rTilde k ρ' y x
      rw [hfn]; exact continuousOn_const
    · rw [hjTilde_eq k, hjTilde_eq k]
      have hfactor : ((ρ' 0 + ρ' 1) / 2) * ((1 / 2 : ℝ) * ‖y₁‖ ^ 2) -
          ((ρ' 0 + ρ' 1) / 2) * ((1 / 2 : ℝ) * ‖y₂‖ ^ 2) =
          ((ρ' 0 + ρ' 1) / 4) * ((‖y₁‖ + ‖y₂‖) * (‖y₁‖ - ‖y₂‖)) := by ring
      rw [hfactor, abs_mul, abs_mul]
      have h1 : |(ρ' 0 + ρ' 1) / 4| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hρ'.1])]; linarith [hρ'.2]
      have hy1_lt : ‖y₁‖ < 2 := by simpa [U] using hy₁
      have hy2_lt : ‖y₂‖ < 2 := by simpa [U] using hy₂
      have h2 : |‖y₁‖ + ‖y₂‖| ≤ 4 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have h3 : |‖y₁‖ - ‖y₂‖| ≤ ‖y₁ - y₂‖ := abs_norm_sub_norm_le y₁ y₂
      calc
        |(ρ' 0 + ρ' 1) / 4| * (|‖y₁‖ + ‖y₂‖| * |‖y₁‖ - ‖y₂‖|)
            ≤ 1 * (4 * ‖y₁ - y₂‖) :=
              mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (by norm_num))
                (by positivity) zero_le_one
        _ = 4 * ‖y₁ - y₂‖ := by ring
    · rw [hpg1_jTilde k, hpg1_jTilde k, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hρ'.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hρ'.2]) (norm_nonneg _)
    · rw [hpd2_rTilde k, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hρ'.1]), ContinuousLinearMap.norm_id]
      linarith [hρ'.2]
    · have hcpos : 0 < (ρ' 0 + ρ' 1) / 2 := by linarith [hρ'.1]
      have hne : (ρ' 0 + ρ' 1) / 2 ≠ 0 := ne_of_gt hcpos
      let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) _ hne
          continuous_toFun := continuous_const.smul continuous_id
          continuous_invFun := continuous_const.smul continuous_id }
      refine ⟨e, ?_, ?_⟩
      · rw [meanValueJacobian_def]
        have hfn : (fun t : ℝ ↦ partDeriv₁ (rTilde k ρ') (y₂ + t • (y₁ - y₂)) x) =
            fun _ ↦ ((ρ' 0 + ρ' 1) / 2) • ContinuousLinearMap.id ℝ _ :=
          funext fun t ↦ hpd1_rTilde k ρ' _ x
        rw [hfn, intervalIntegral.integral_const, sub_zero, one_smul]
        ext v i
        rfl
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
        have hinv : e.symm.toContinuousLinearMap v = ((ρ' 0 + ρ' 1) / 2)⁻¹ • v := rfl
        rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
        have hle : ((ρ' 0 + ρ' 1) / 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ hcpos (by norm_num)]; linarith [hρ'.1]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg v)
    · refine ⟨x, by dsimp only; rw [hrTilde_eq k]; dsimp only; rw [sub_self, smul_zero],
        fun y hy ↦ ?_⟩
      dsimp only at hy
      rw [hrTilde_eq k] at hy
      dsimp only at hy
      have hne : (ρ' 0 + ρ' 1) / 2 ≠ 0 := by linarith [hρ'.1]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hy).resolve_left hne)
    · rw [hrTilde_eq k] at hy
      dsimp only at hy
      have hne : (ρ' 0 + ρ' 1) / 2 ≠ 0 := by linarith [hρ'.1]
      rw [sub_eq_zero.mp ((smul_eq_zero.mp hy).resolve_left hne)]
      exact hx
  have hr_unit : r = rTilde 0 unitWeights := by
    ext ⟨u, x⟩ i; rw [hr_eq, hrTilde_eq 0]; simp [unitWeights_apply]
  have hj_unit : j = jTilde 0 unitWeights := by
    ext ⟨u, x⟩; rw [hj_eq, hjTilde_eq 0]; simp [unitWeights_apply]
  have hHDM : HDMAssumptions r j U D := by
    rw [hdmAssumptions_def, hr_unit, hj_unit]
    have h0 := hEQP_k 0
    exact ⟨h0.hU_open, h0.hU_conv, h0.hU_bdd, h0.hD_bdd,
      fun _ _ ↦ h0.hr_diff unitWeights hunit_mem,
      fun _ _ ↦ h0.hr_jac_cont unitWeights hunit_mem,
      fun _ _ ↦ h0.hj_diff unitWeights hunit_mem,
      let ⟨L, hL0, hL⟩ := h0.hj_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := h0.hru_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := h0.hju_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := h0.hrμ_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := h0.hjμ_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨M, hM0, hM⟩ := h0.hrμ_bdd; ⟨M, hM0, fun _ _ ↦ hM unitWeights hunit_mem⟩,
      let ⟨M, hM0, hM⟩ := h0.hD_inv; ⟨M, hM0, fun _ _ ↦ hM unitWeights hunit_mem⟩,
      fun _ _ ↦ h0.hsol_unique unitWeights hunit_mem,
      fun _ _ ↦ h0.hsol_mem unitWeights hunit_mem⟩
  have hUnifEQP : UniformEQPAssumptions (fun _ ↦ 2) rTilde jTilde (fun _ ↦ U) (fun _ ↦ U) D Rcal :=
    { heqp := hEQP_k
      hZ_unif := ⟨2, by norm_num, fun _ z hz ↦ le_of_lt (by simpa [U] using hz)⟩
      hru_unif := ⟨0, le_rfl, fun k ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpd1_rTilde k, hpd1_rTilde k, sub_self, norm_zero]; simp⟩
      hju_unif := ⟨2, by norm_num, fun k ρ' hρ' x _ y₁ _ y₂ _ ↦ by
        rw [hpg1_jTilde k, hpg1_jTilde k, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hρ'.1])]
        exact mul_le_mul_of_nonneg_right (by linarith [hρ'.2]) (norm_nonneg _)⟩
      hrμ_unif := ⟨0, le_rfl, fun k ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpd2_rTilde k, hpd2_rTilde k, sub_self, norm_zero]; simp⟩
      hjμ_unif := ⟨0, le_rfl, fun k ρ' _ x _ y₁ _ y₂ _ ↦ by
        rw [hpg2_jTilde k, hpg2_jTilde k, sub_self, norm_zero]; simp⟩
      hrμ_bdd_unif := ⟨2, by norm_num, fun k ρ' hρ' y _ x _ ↦ by
        rw [hpd2_rTilde k, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hρ'.1]), ContinuousLinearMap.norm_id]
        linarith [hρ'.2]⟩
      hD_inv_unif := ⟨4, by norm_num, fun k ρ' hρ' y₁ _ y₂ _ x _ ↦ by
        have hcpos : 0 < (ρ' 0 + ρ' 1) / 2 := by linarith [hρ'.1]
        have hne : (ρ' 0 + ρ' 1) / 2 ≠ 0 := ne_of_gt hcpos
        let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) _ hne
            continuous_toFun := continuous_const.smul continuous_id
            continuous_invFun := continuous_const.smul continuous_id }
        refine ⟨e, ?_, ?_⟩
        · rw [meanValueJacobian_def]
          have hfn : (fun t : ℝ ↦ partDeriv₁ (rTilde k ρ') (y₂ + t • (y₁ - y₂)) x) =
              fun _ ↦ ((ρ' 0 + ρ' 1) / 2) • ContinuousLinearMap.id ℝ _ :=
            funext fun t ↦ hpd1_rTilde k ρ' _ x
          rw [hfn, intervalIntegral.integral_const, sub_zero, one_smul]
          ext v i
          rfl
        · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
          have hinv : e.symm.toContinuousLinearMap v = ((ρ' 0 + ρ' 1) / 2)⁻¹ • v := rfl
          rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
          have hle : ((ρ' 0 + ρ' 1) / 2)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ hcpos (by norm_num)]; linarith [hρ'.1]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg v)⟩ }
  have hratio : ∀ k, Optimization.trRatio f (m k) (μ k) (μHat k) = 8 / 9 := by
    intro k
    have hstep : μHat k - μ k = (-(1 / 2 : ℝ)) • μ k := by
      ext i; simp [μHat]; ring
    have hared : f (μ k) - f (μHat k) = (3 / 8 : ℝ) * ‖μ k‖ ^ 2 := by
      rw [hf_eq_fn]
      simp only [μHat, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hpred : m k (μ k) - m k (μHat k) = (27 / 64 : ℝ) * ‖μ k‖ ^ 2 := by
      rw [show m k (μ k) = fTilde k (μ k) from eqpQuadraticModel_self (fTilde k) (μ k),
        show m k (μHat k) = Optimization.quadraticModel (fTilde k (μ k))
          (gradient (fTilde k) (μ k)) (Optimization.gradHessian (fTilde k) (μ k)) (μ k) (μHat k)
          from rfl,
        Optimization.quadraticModel_def, hstep, hgrad_fTilde k, hhess_fTilde k]
      simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, conj_trivial]
      ring
    rw [Optimization.trRatio_def, hared, hpred]
    have hne : ‖μ k‖ ≠ 0 := norm_ne_zero_iff.mpr (hμ_ne k)
    field_simp [hne]
    norm_num
  have hseq : Optimization.IsInexactTRSequence f m μ μHat Δ params 3 := by
    refine ⟨by norm_num [Δ], by norm_num [Δ, params], fun k ↦ ?_, fun k ↦ ?_,
      fun k _ ↦ ?_, fun k hlt ↦ ?_, fun k hlt ↦ ?_, fun k _ hlt ↦ ?_, fun k _ ↦ ?_⟩
    · have hstep : μHat k - μ k = (-(1 / 2 : ℝ)) • μ k := by
        ext i; simp [μHat]; ring
      rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0)]
      have := hμ_le_one k
      dsimp only [Δ]; linarith
    · have hpred : m k (μ k) - m k (μHat k) = (27 / 64 : ℝ) * ‖μ k‖ ^ 2 := by
        have hstep : μHat k - μ k = (-(1 / 2 : ℝ)) • μ k := by
          ext i; simp [μHat]; ring
        rw [show m k (μ k) = fTilde k (μ k) from eqpQuadraticModel_self (fTilde k) (μ k),
          show m k (μHat k) = Optimization.quadraticModel (fTilde k (μ k))
            (gradient (fTilde k) (μ k)) (Optimization.gradHessian (fTilde k) (μ k)) (μ k) (μHat k)
            from rfl,
          Optimization.quadraticModel_def, hstep, hgrad_fTilde k, hhess_fTilde k]
        simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, conj_trivial]
        ring
      rw [hpred, hgrad_m, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8)]
      have hmin : min ((9 / 8 : ℝ) * ‖μ k‖ / 3) (Δ k) = (3 / 8 : ℝ) * ‖μ k‖ := by
        have hle : (9 / 8 : ℝ) * ‖μ k‖ / 3 ≤ Δ k := by
          have := hμ_le_one k; dsimp only [Δ]; linarith
        rw [min_eq_left hle]; ring
      rw [hmin]
      dsimp only [params]
      have hsq : 0 ≤ ‖μ k‖ ^ 2 := sq_nonneg _
      nlinarith
    · simp only [μ, μHat, pow_succ, mul_comm ((1 / 2 : ℝ) ^ k), mul_smul]
    · exfalso; rw [hratio] at hlt; dsimp only [params] at hlt; norm_num at hlt
    · exfalso; rw [hratio] at hlt; dsimp only [params] at hlt; norm_num at hlt
    · exfalso; rw [hratio] at hlt; dsimp only [params] at hlt; norm_num at hlt
    · dsimp only [Δ, params]; norm_num
  have hconv := eqp_tr_global_convergence
    (r := r) (j := j) (uStar := uStar) (lamStar := uStar)
    (n := fun _ ↦ 2) (Φ := Φ) (rTilde := rTilde) (jTilde := jTilde)
    (yHatStar := fun _ ↦ uStar) (lamHatStar := fun _ ↦ uStar)
    (yTildeStar := fun _ _ ↦ uStar) (lamTildeStar := fun _ _ ↦ uStar)
    (U := U) (Y := fun _ ↦ U) (Z := fun _ ↦ U) (D := D) (Rcal := Rcal)
    (μ := μ) (μHat := μHat) (Δ := Δ) (ρ := ρ) (Ξ := fun k ↦ {μ k})
    (δ_rp := fun _ ↦ 0) (δ_ra := fun _ ↦ 0) (δ_ga := fun k ↦ (1 / 8 : ℝ) * ‖μ k‖)
    (params := params) (κf := 1) (κm := 3) (κ₁ := 1) (κ₂ := 1) (κ₃ := 1) (κHat := 1)
    (f := f) (fTilde := fTilde) (m := m)
    (hf_eq := rfl) (hfTilde_eq := fun _ ↦ rfl) (hm_eq := fun _ ↦ rfl)
    (hf_c2 := by
      rw [hf_eq_fn]
      exact contDiff_const.mul (contDiff_id.norm_sq ℝ))
    (hf_bdd := ⟨0, fun x ↦ by rw [hf_eq_fn]; positivity⟩)
    (hκf := zero_lt_one) (hκm := by norm_num)
    (hf_hess := fun x ↦ by rw [hhess_f, ContinuousLinearMap.norm_id])
    (hm_hess := fun k x ↦ by
      have hfT_c2 : ContDiffAt ℝ 2 (fTilde k) (μ k) := by
        rw [hfTilde_eq_fn k]
        exact (contDiff_const.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ))).contDiffAt
      rw [show m k = eqpQuadraticModel (fTilde k) (μ k) from rfl,
        gradHessian_eqpQuadraticModel hfT_c2 x, hhess_fTilde k,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8),
        ContinuousLinearMap.norm_id]
      norm_num)
    (hHDM := hHDM) (hEQP := hUnifEQP) (hD_open := Metric.isOpen_ball)
    (hΦ_inj := fun _ ↦ Function.injective_id)
    (hunit_r := fun k ↦ by
      ext ⟨y, x⟩ i
      rw [hrTilde_eq k, romResidual_apply, hr_eq]
      simp [Φ, unitWeights_apply, ContinuousLinearMap.adjoint_id])
    (hunit_mem := hunit_mem)
    (huStar_diff := fun _ _ ↦ differentiableAt_id)
    (huStar_sol := fun x _ ↦ by rw [hr_eq]; simp [uStar])
    (hlamStar_sol := fun x _ ↦ by
      rw [hr_unit, hj_unit, adjointResidual_def, hpd1_rTilde 0, hpg1_jTilde 0]
      simp [uStar, unitWeights_apply, ContinuousLinearMap.adjoint_id])
    (hyHat_sol := fun k x _ ↦ by rw [romResidual_apply, hr_eq]; simp [Φ, uStar])
    (hlamHat_sol := fun k x _ ↦ by
      have hrom_r : romResidual r (Φ k) = rTilde k unitWeights := by
        ext ⟨y, x'⟩ i; rw [romResidual_apply, hr_eq, hrTilde_eq k]
        simp [Φ, unitWeights_apply, ContinuousLinearMap.adjoint_id]
      have hrom_j : romQoI j (Φ k) = jTilde k unitWeights := by
        ext ⟨y, x'⟩; rw [romQoI_apply, hj_eq, hjTilde_eq k]; simp [Φ, unitWeights_apply]
      rw [hrom_r, hrom_j, adjointResidual_def, hpd1_rTilde k, hpg1_jTilde k]
      simp [uStar, unitWeights_apply, ContinuousLinearMap.adjoint_id])
    (hyTilde_diff := fun _ _ _ _ _ ↦ differentiableAt_id)
    (hyTilde_sol := fun k ρ' _ x _ ↦ by rw [hrTilde_eq k]; simp [uStar])
    (hlamTilde_sol := fun k ρ' _ x _ ↦ by
      rw [adjointResidual_def, hpd1_rTilde k, hpg1_jTilde k]
      simp [uStar, ContinuousLinearMap.adjoint_id])
    (hlamHat_mem := fun _ x hx ↦ hx)
    (hμ_mem_D := fun k ↦ by
      change dist (μ k) 0 < 2
      rw [dist_zero_right]
      linarith [hμ_le_one k])
    (hμ_mem_Ξ := fun _ ↦ Set.mem_singleton _)
    (hρ_mem_R := hρ_mem)
    (hu_in_ran := fun _ ↦ ⟨μ _, rfl⟩)
    (hlam_in_ran := fun _ ↦ ⟨μ _, rfl⟩)
    (hρ_rp := fun k ↦ mem_eqpPrimalResSet_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, romResidual_apply, hr_eq, hrTilde_eq k]
      simp [Φ, uStar])
    (hρ_ra := fun k ↦ mem_eqpAdjointResSet_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      have hrom_r : romResidual r (Φ k) = rTilde k unitWeights := by
        ext ⟨y, x'⟩ i; rw [romResidual_apply, hr_eq, hrTilde_eq k]
        simp [Φ, unitWeights_apply, ContinuousLinearMap.adjoint_id]
      have hrom_j : romQoI j (Φ k) = jTilde k unitWeights := by
        ext ⟨y, x'⟩; rw [romQoI_apply, hj_eq, hjTilde_eq k]; simp [Φ, unitWeights_apply]
      rw [hrom_r, hrom_j, adjointResidual_def, adjointResidual_def, hpd1_rTilde k, hpd1_rTilde k,
        hpg1_jTilde k, hpg1_jTilde k]
      simp [uStar, ContinuousLinearMap.adjoint_id])
    (hρ_ga := fun k ↦ mem_eqpGradSet_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      have hrom_r : romResidual r (Φ k) = rTilde k unitWeights := by
        ext ⟨y, x'⟩ i; rw [romResidual_apply, hr_eq, hrTilde_eq k]
        simp [Φ, unitWeights_apply, ContinuousLinearMap.adjoint_id]
      have hrom_j : romQoI j (Φ k) = jTilde k unitWeights := by
        ext ⟨y, x'⟩; rw [romQoI_apply, hj_eq, hjTilde_eq k]; simp [Φ, unitWeights_apply]
      have hvec :
          -(partDeriv₂ (rTilde k unitWeights) (uStar (μ k)) (μ k)).adjoint (uStar (μ k)) -
            -(partDeriv₂ (rTilde k (ρ k)) (uStar (μ k)) (μ k)).adjoint (uStar (μ k)) =
          (-(1 / 8 : ℝ)) • μ k := by
        rw [hpd2_rTilde k, hpd2_rTilde k]
        ext i
        simp [uStar, unitWeights_apply, ρ, ContinuousLinearMap.adjoint_id]
        ring
      rw [hrom_r, hrom_j, gradReconstruct_def, gradReconstruct_def, hpg2_jTilde k, hpg2_jTilde k,
        zero_sub, zero_sub, hvec, linftyNorm_smul, abs_of_neg (by norm_num : (-(1 / 8 : ℝ)) < 0)]
      have hle := linftyNorm_le_norm (μ k)
      linarith)
    (hκ₁ := zero_lt_one) (hκ₂ := zero_lt_one) (hκ₃ := zero_lt_one) (hκHat := zero_lt_one)
    (hδ_rp := fun k ↦ mul_nonneg (by norm_num) (le_min (norm_nonneg _) (by norm_num [Δ])))
    (hδ_ra := fun k ↦ mul_nonneg (by norm_num) (le_min (norm_nonneg _) (by norm_num [Δ])))
    (hδ_ga := fun k ↦ by
      have hgm : ‖gradient (m k) (μ k)‖ = (9 / 8 : ℝ) * ‖μ k‖ := by
        rw [hgrad_m k, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8)]
      rw [hgm]
      have hmin : min ((9 / 8 : ℝ) * ‖μ k‖) (Δ k) = (9 / 8 : ℝ) * ‖μ k‖ := by
        rw [min_eq_left]; have := hμ_le_one k; dsimp only [Δ]; linarith
      rw [hmin]
      have hnn : 0 ≤ ‖μ k‖ := norm_nonneg _
      linarith)
    (hseq := hseq)
  exact ⟨fun x ↦ by rw [hr_eq]; simp [uStar],
    fun k x ↦ by rw [hrTilde_eq k]; simp [uStar],
    hstrict_inexact,
    ⟨U, D, Rcal, μHat, Δ, params, hHDM, hUnifEQP, hseq⟩,
    hconv.1, hconv.2⟩

end Papers.arxiv_2206_09942
