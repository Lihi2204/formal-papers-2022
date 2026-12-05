module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2206_06895.QuadraticEnergy
public import Papers.arxiv_2206_06895.ReceptiveProfiles

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Degenerate Horizontal Sobolev Spaces, Carleman Poincaré, and V1 Weak Solutions

This module formalizes horizontal Dirichlet energies, formal adjoints, weak solutions, weighted
horizontal Sobolev spaces $W^{1,2}_{0,\Lambda}(Q)$, Carleman directional Poincaré inequalities,
Radon--Riesz weak-to-strong convergence, and parabolic steepest-descent convergence for the totally
degenerate V1 cortical operator under standard Lean axioms from Sections 4.1, 4.2, and 4.4 of Sarti,
Galeotti, and Citti, *The cortical V1 transform as a heterogeneous Poisson problem*
(`arXiv:2206.06895v2`).

## Main declarations

* `Papers.arxiv_2206_06895.rawHorizDirichletEnergy`,
  `Papers.arxiv_2206_06895.horizDirichletEnergy`, `Papers.arxiv_2206_06895.IsFormalAdjointOn`,
  `Papers.arxiv_2206_06895.isFormalAdjointOn_dirDeriv1_neg`,
  `Papers.arxiv_2206_06895.IsSecondOrderWeakSolution`,
  `Papers.arxiv_2206_06895.isSecondOrderWeakSolution_of_planarLaplacian_eqOn`.
* `Papers.arxiv_2206_06895.horizJetLinearMap`, `Papers.arxiv_2206_06895.WeightedHorizSobolev0`,
  `Papers.arxiv_2206_06895.ofTestFunctionHorizSobolev0`,
  `Papers.arxiv_2206_06895.denseRange_ofTestFunctionHorizSobolev0`.
* `Papers.arxiv_2206_06895.norm_lp2_le_varDirDeriv1_of_escape`,
  `Papers.arxiv_2206_06895.norm_lp2_le_dirDeriv1_of_subset_ball`,
  `Papers.arxiv_2206_06895.norm_lp2_le_varDirDeriv1_of_cos_ge`,
  `Papers.arxiv_2206_06895.norm_lp2_le_rawHorizDirichletEnergy_of_elliptic`.
* `Papers.arxiv_2206_06895.horizValueL`, `Papers.arxiv_2206_06895.horizForcingDual`,
  `Papers.arxiv_2206_06895.horizEnergyFunctional`,
  `Papers.arxiv_2206_06895.fderiv_horizEnergyFunctional_ofTestFunction`,
  `Papers.arxiv_2206_06895.rawHorizDirichletEnergy_fderiv_ne_bilinear_ball`,
  `Papers.arxiv_2206_06895.weak_convergence_radon_riesz_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.degenerateV1_parabolic_convergence_of_cos_ge`,
  `Papers.arxiv_2206_06895.v1SampleOrientation`,
  `Papers.arxiv_2206_06895.degenerateV1_ball_intended_domain_witness`.

## Source correspondence

* Section 4.2 (`\label{defF}`, lines 456--493):
  `Papers.arxiv_2206_06895.rawHorizDirichletEnergy`,
  `Papers.arxiv_2206_06895.horizDirichletEnergy`, `Papers.arxiv_2206_06895.IsFormalAdjointOn`,
  `Papers.arxiv_2206_06895.isFormalAdjointOn_dirDeriv1_neg`,
  `Papers.arxiv_2206_06895.IsSecondOrderWeakSolution`,
  `Papers.arxiv_2206_06895.isSecondOrderWeakSolution_of_planarLaplacian_eqOn`,
  `Papers.arxiv_2206_06895.WeightedHorizSobolev0`.
* Section 4.4 (`\label{ex1}`, lines 561--586):
  `Papers.arxiv_2206_06895.norm_lp2_le_varDirDeriv1_of_escape`,
  `Papers.arxiv_2206_06895.horizValueL`, `Papers.arxiv_2206_06895.horizEnergyFunctional`,
  `Papers.arxiv_2206_06895.fderiv_horizEnergyFunctional_ofTestFunction`,
  `Papers.arxiv_2206_06895.weak_convergence_radon_riesz_hilbertQuadFunctional`,
  `Papers.arxiv_2206_06895.degenerateV1_parabolic_convergence_of_cos_ge`,
  `Papers.arxiv_2206_06895.degenerateV1_ball_intended_domain_witness`.

## Formalization Notes

* **Missing factor $\frac{1}{2}$ between `\label{defF}`, `\label{J}` and `\label{dj}`
  (`arXiv:2206.06895v2`, Section 4.2 lines 466--491 and Section 4.4 line 566)**:
  `\label{defF}` and `\label{J}` omit $\frac{1}{2}$, whereas `\label{dj}` states
  $dF(u)(h) = \int_Q \sum_{i=1}^2 a_i^2 X_{\theta,i} u X_{\theta,i} h$ and lines 580--582 deduce
  $\|u_n\|^2 \to \int_Q f u$ from $dJ(u_n)(u_n) \to 0$. Without $\frac{1}{2}$, the Fréchet
  derivative of $u \mapsto \|u\|^2$ equals twice the bilinear pairing
  (`Papers.arxiv_2206_06895.rawHorizDirichletEnergy_fderiv_ne_bilinear_ball`). Defining
  `horizDirichletEnergy := (1 / 2) * rawHorizDirichletEnergy` and `horizEnergyFunctional` via
  `hilbertQuadFunctional` recovers `\label{dj}` and lines 579--584.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06895

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "μQ" => fun Q : Opens (EuclideanSpace ℝ (Fin 2)) ↦
  volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))

/-! ### 1. Horizontal Dirichlet Energy, Formal Adjoint, and Weak Solutions -/

/-- Unnormalized weighted horizontal Dirichlet integral on $Q$. -/
def rawHorizDirichletEnergy (Q : Set E2) (a₁ a₂ θ u : E2 → ℝ) : ℝ :=
  ∫ x in Q, (a₁ x ^ 2 * varDirDeriv1 θ u x ^ 2 + a₂ x ^ 2 * varDirDeriv2 θ u x ^ 2)
/-- Definitional expansion of `rawHorizDirichletEnergy`. -/
theorem rawHorizDirichletEnergy_def (Q : Set E2) (a₁ a₂ θ u : E2 → ℝ) :
    rawHorizDirichletEnergy Q a₁ a₂ θ u =
      ∫ x in Q, (a₁ x ^ 2 * varDirDeriv1 θ u x ^ 2 + a₂ x ^ 2 * varDirDeriv2 θ u x ^ 2) := rfl
/-- Normalized weighted horizontal Dirichlet energy $\frac{1}{2} F(u)$. -/
def horizDirichletEnergy (Q : Set E2) (a₁ a₂ θ u : E2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * rawHorizDirichletEnergy Q a₁ a₂ θ u
/-- Definitional expansion of `horizDirichletEnergy`. -/
theorem horizDirichletEnergy_def (Q : Set E2) (a₁ a₂ θ u : E2 → ℝ) :
    horizDirichletEnergy Q a₁ a₂ θ u = (1 / 2 : ℝ) * rawHorizDirichletEnergy Q a₁ a₂ θ u := rfl
/-- Formal adjoint relation $\int_Q (X u) \varphi = \int_Q u (X^* \varphi)$ on `Q`. -/
def IsFormalAdjointOn (Q : Opens E2) (X X_star : (E2 → ℝ) → E2 → ℝ) : Prop :=
  ∀ u : E2 → ℝ, ContDiff ℝ 1 u → ∀ φ : 𝓓(Q, ℝ),
    ∫ x in (Q : Set E2), X u x * φ x = ∫ x in (Q : Set E2), u x * X_star φ x
/-- Definitional expansion of `IsFormalAdjointOn`. -/
theorem isFormalAdjointOn_def (Q : Opens E2) (X X_star : (E2 → ℝ) → E2 → ℝ) :
    IsFormalAdjointOn Q X X_star = ∀ u : E2 → ℝ, ContDiff ℝ 1 u → ∀ φ : 𝓓(Q, ℝ),
      ∫ x in (Q : Set E2), X u x * φ x = ∫ x in (Q : Set E2), u x * X_star φ x := rfl
@[simp, grind =] theorem isFormalAdjointOn_iff (Q : Opens E2) (X X_star : (E2 → ℝ) → E2 → ℝ) :
    IsFormalAdjointOn Q X X_star ↔ ∀ u : E2 → ℝ, ContDiff ℝ 1 u → ∀ φ : 𝓓(Q, ℝ),
      ∫ x in (Q : Set E2), X u x * φ x = ∫ x in (Q : Set E2), u x * X_star φ x := Iff.rfl
private lemma setIntegral_open_eq_integral_of_zero_off {Q : Opens E2} {g : E2 → ℝ}
    (hg : ∀ x ∉ (Q : Set E2), g x = 0) : ∫ x in (Q : Set E2), g x = ∫ x, g x := by
  rw [← integral_indicator Q.isOpen.measurableSet]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ (Q : Set E2) <;> simp [hx, hg])
private lemma integrable_of_cont_supp {f : E2 → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable f volume := hf.integrable_of_hasCompactSupport hs
private lemma hasCompactSupport_sq_of {f : E2 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx ↦ by
    by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
private lemma cont_fderiv_apply {u : E2 → ℝ} (hu : ContDiff ℝ 1 u) (w : E2) :
    Continuous (fun x ↦ fderiv ℝ u x w) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := w))
private lemma integrableOn_sq_dirDeriv {Q : Opens E2} (φ : 𝓓(Q, ℝ)) (w : E2) :
    IntegrableOn (fun x ↦ (dirDeriv w φ x) ^ 2) (Q : Set E2) volume :=
  (integrable_of_cont_supp ((cont_fderiv_apply (φ.contDiff.of_le (by simp)) w).pow 2)
    (hasCompactSupport_sq_of (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) w))).integrableOn
private lemma integral_dirDeriv_eq_zero_of_hasCompactSupport (w : E2) {G : E2 → ℝ}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) : ∫ x, dirDeriv w G x = 0 := by
  have h2 : Integrable (fun x : E2 ↦ (1 : ℝ) * fderiv ℝ G x w) volume := by
    simpa only [one_mul] using integrable_of_cont_supp (cont_fderiv_apply hG w)
      (hGc.fderiv_apply (𝕜 := ℝ) w)
  have h3 : Integrable (fun x : E2 ↦ (1 : ℝ) * G x) volume := by
    simpa only [one_mul] using integrable_of_cont_supp hG.continuous hGc
  simpa [dirDeriv_def] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (by simp : Integrable (fun x : E2 ↦ fderiv ℝ (fun _ : E2 ↦ (1 : ℝ)) x w * G x) volume)
    h2 h3 (fun _ _ ↦ differentiableAt_const 1) (fun x _ ↦ (hG.differentiable one_ne_zero) x)
/-- Integration by parts on `Q` along any constant planar vector `w`. -/
theorem isFormalAdjointOn_dirDeriv_neg (Q : Opens E2) (w : E2) :
    IsFormalAdjointOn Q (dirDeriv w) (fun h x ↦ -dirDeriv w h x) := by
  intro u hu φ; have hφ1 : ContDiff ℝ 1 (φ : E2 → ℝ) := φ.contDiff.of_le (by simp)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (integrable_of_cont_supp ((cont_fderiv_apply hφ1 w).mul hu.continuous)
      ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) w).mul_right))
    (integrable_of_cont_supp (φ.continuous.mul (cont_fderiv_apply hu w))
      φ.hasCompactSupport.mul_right)
    (integrable_of_cont_supp (φ.continuous.mul hu.continuous) φ.hasCompactSupport.mul_right)
    (fun x _ ↦ (hφ1.differentiable one_ne_zero) x) (fun x _ ↦ (hu.differentiable one_ne_zero) x)
  rw [setIntegral_open_eq_integral_of_zero_off fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero],
    setIntegral_open_eq_integral_of_zero_off fun x hx ↦ by
      simp [dirDeriv_def, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (φ.tsupport_subset h))],
    show (∫ x, dirDeriv w u x * φ x) = ∫ x, (φ : E2 → ℝ) x * fderiv ℝ u x w from
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [dirDeriv_def, mul_comm]),
    show (∫ x, u x * -dirDeriv w φ x) = -∫ x, fderiv ℝ (φ : E2 → ℝ) x w * u x by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp [dirDeriv_def, mul_comm]), hibp]
/-- Formal adjoint `-dirDeriv1 θ₀` of `dirDeriv1 θ₀` on `Q` for constant orientation `θ₀`. -/
theorem isFormalAdjointOn_dirDeriv1_neg (Q : Opens E2) (θ₀ : ℝ) :
    IsFormalAdjointOn Q (dirDeriv1 θ₀) (fun h x ↦ -dirDeriv1 θ₀ h x) :=
  isFormalAdjointOn_dirDeriv_neg Q (horizVec1 θ₀)
/-- Formal adjoint `-dirDeriv2 θ₀` of `dirDeriv2 θ₀` on `Q` for constant orientation `θ₀`. -/
theorem isFormalAdjointOn_dirDeriv2_neg (Q : Opens E2) (θ₀ : ℝ) :
    IsFormalAdjointOn Q (dirDeriv2 θ₀) (fun h x ↦ -dirDeriv2 θ₀ h x) :=
  isFormalAdjointOn_dirDeriv_neg Q (horizVec2 θ₀)
/-- Weak solution predicate for $L_\Lambda u = f$ on `Q` against all `φ ∈ 𝓓(Q, ℝ)`. -/
def IsSecondOrderWeakSolution (Q : Opens E2) (a₁ a₂ θ f u : E2 → ℝ) : Prop :=
  ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2),
    (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ φ x +
      a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ φ x) = -∫ x in (Q : Set E2), f x * φ x
/-- Definitional expansion of `IsSecondOrderWeakSolution`. -/
theorem isSecondOrderWeakSolution_def (Q : Opens E2) (a₁ a₂ θ f u : E2 → ℝ) :
    IsSecondOrderWeakSolution Q a₁ a₂ θ f u = ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2),
      (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ φ x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ φ x) = -∫ x in (Q : Set E2), f x * φ x := rfl
@[simp, grind =] theorem isSecondOrderWeakSolution_iff (Q : Opens E2) (a₁ a₂ θ f u : E2 → ℝ) :
    IsSecondOrderWeakSolution Q a₁ a₂ θ f u ↔ ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2),
      (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ φ x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ φ x) =
        -∫ x in (Q : Set E2), f x * φ x := Iff.rfl
private lemma integrableOn_mul_test {Q : Opens E2} {g : E2 → ℝ} (hg : Continuous g) (φ : 𝓓(Q, ℝ))
    (w : E2) : IntegrableOn (fun x ↦ g x * dirDeriv w φ x) (Q : Set E2) volume :=
  (integrable_of_cont_supp (hg.mul (cont_fderiv_apply (φ.contDiff.of_le (by simp)) w))
    ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) w).mul_left)).integrableOn
/-- Classical integration-by-parts consistency: any $C^2$ solution of `planarLaplacian u = f` on `Q`
satisfies `IsSecondOrderWeakSolution Q 1 1 0 f u`. -/
theorem isSecondOrderWeakSolution_of_planarLaplacian_eqOn {Q : Opens E2} {f u : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hsol : Set.EqOn (planarLaplacian u) f (Q : Set E2)) :
    IsSecondOrderWeakSolution Q 1 1 0 f u := by
  intro φ
  have hu1 : ContDiff ℝ 1 (partialX1 u) :=
    (ContinuousLinearMap.apply ℝ ℝ (horizVec1 0)).contDiff.comp (hu.fderiv_right (by norm_num))
  have hu2 : ContDiff ℝ 1 (partialX2 u) :=
    (ContinuousLinearMap.apply ℝ ℝ (horizVec2 0)).contDiff.comp (hu.fderiv_right (by norm_num))
  have hint11 : IntegrableOn (fun x ↦ partialX1 (partialX1 u) x * φ x) (Q : Set E2) volume :=
    (integrable_of_cont_supp ((cont_fderiv_apply hu1 (horizVec1 0)).mul φ.continuous)
      φ.hasCompactSupport.mul_left).integrableOn
  have hint22 : IntegrableOn (fun x ↦ partialX2 (partialX2 u) x * φ x) (Q : Set E2) volume :=
    (integrable_of_cont_supp ((cont_fderiv_apply hu2 (horizVec2 0)).mul φ.continuous)
      φ.hasCompactSupport.mul_left).integrableOn
  have hibp1 := isFormalAdjointOn_dirDeriv1_neg Q 0 (partialX1 u) hu1 φ
  have hibp2 := isFormalAdjointOn_dirDeriv2_neg Q 0 (partialX2 u) hu2 φ
  simp only [← partialX1_def, ← partialX2_def, mul_neg, integral_neg] at hibp1 hibp2
  have h1 : IntegrableOn (fun x ↦ partialX1 u x * partialX1 φ x) (Q : Set E2) volume :=
    integrableOn_mul_test hu1.continuous φ (horizVec1 0)
  have h2 : IntegrableOn (fun x ↦ partialX2 u x * partialX2 φ x) (Q : Set E2) volume :=
    integrableOn_mul_test hu2.continuous φ (horizVec2 0)
  have hlhs : ∫ x in (Q : Set E2), ((1 : E2 → ℝ) x ^ 2 * varDirDeriv1 0 u x * varDirDeriv1 0 φ x +
      (1 : E2 → ℝ) x ^ 2 * varDirDeriv2 0 u x * varDirDeriv2 0 φ x) =
      (∫ x in (Q : Set E2), partialX1 u x * partialX1 φ x) +
        ∫ x in (Q : Set E2), partialX2 u x * partialX2 φ x := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [partialX1_def, partialX2_def])
  have hrhs : ∫ x in (Q : Set E2), f x * φ x =
      (∫ x in (Q : Set E2), partialX1 (partialX1 u) x * φ x) +
        ∫ x in (Q : Set E2), partialX2 (partialX2 u) x * φ x := by
    rw [← integral_add hint11 hint22]
    exact setIntegral_congr_fun Q.isOpen.measurableSet fun x hx ↦ by
      rw [← hsol hx, planarLaplacian_def, add_mul]
  linarith

/-! ### 2. Weighted Horizontal Sobolev Hilbert Space $W^{1,2}_{0,\Lambda}(Q)$ -/

/-- Every smooth compactly supported test function `φ ∈ 𝓓(Q, ℝ)` belongs to $L^2(Q)$. -/
theorem memLp_testFunction_two (Q : Opens E2) (φ : 𝓓(Q, ℝ)) : MemLp (φ : E2 → ℝ) 2 (μQ Q) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
/-- Linear map sending each test function `φ ∈ 𝓓(Q, ℝ)` to its equivalence class in $L^2(Q)$. -/
def testFunctionLp2LinearMap (Q : Opens E2) : 𝓓(Q, ℝ) →ₗ[ℝ] Lp ℝ 2 (μQ Q) where
  toFun φ := (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)
  map_add' _ _ := by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ ↦ rfl)
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ ↦ rfl)
/-- Squared $L^2(Q)$ norm of a test function equals $\int_Q \varphi(x)^2\,dx$. -/
theorem norm_testFunctionToLp2_sq (Q : Opens E2) (φ : 𝓓(Q, ℝ)) :
    ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ^ 2 = ∫ x in (Q : Set E2), (φ x) ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((memLp_testFunction_two Q φ).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]
/-- $L^2(Q)$ inner product of `f ∈ Lp ℝ 2 (μQ Q)` against an embedded test function `φ`. -/
theorem inner_lp2_testFunctionToLp2 (Q : Opens E2) (f : Lp ℝ 2 (μQ Q)) (φ : 𝓓(Q, ℝ)) :
    ⟪f, (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)⟫_ℝ = ∫ x in (Q : Set E2), f x * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((memLp_testFunction_two Q φ).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
/-- Pointwise weighted horizontal gradient jet $(a_1 X_{\theta, 1} u, a_2 X_{\theta, 2} u)$. -/
def horizJetFun (a₁ a₂ θ u : E2 → ℝ) (x : E2) : E2 :=
  WithLp.toLp 2 ![a₁ x * varDirDeriv1 θ u x, a₂ x * varDirDeriv2 θ u x]
/-- Definitional expansion of `horizJetFun`. -/
theorem horizJetFun_def (a₁ a₂ θ u : E2 → ℝ) (x : E2) : horizJetFun a₁ a₂ θ u x =
    WithLp.toLp 2 ![a₁ x * varDirDeriv1 θ u x, a₂ x * varDirDeriv2 θ u x] := rfl
@[simp, grind =] theorem horizJetFun_apply_zero (a₁ a₂ θ u : E2 → ℝ) (x : E2) :
    horizJetFun a₁ a₂ θ u x 0 = a₁ x * varDirDeriv1 θ u x := rfl
@[simp, grind =] theorem horizJetFun_apply_one (a₁ a₂ θ u : E2 → ℝ) (x : E2) :
    horizJetFun a₁ a₂ θ u x 1 = a₂ x * varDirDeriv2 θ u x := rfl
/-- Euclidean inner product of two pointwise horizontal gradient jets. -/
theorem inner_horizJetFun (a₁ a₂ θ u v : E2 → ℝ) (x : E2) :
    ⟪horizJetFun a₁ a₂ θ u x, horizJetFun a₁ a₂ θ v x⟫_ℝ =
      a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ v x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ v x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [horizJetFun_apply_zero, horizJetFun_apply_one, RCLike.inner_apply, conj_trivial]; ring
/-- Squared Euclidean norm of `horizJetFun`. -/
theorem norm_horizJetFun_sq (a₁ a₂ θ u : E2 → ℝ) (x : E2) : ‖horizJetFun a₁ a₂ θ u x‖ ^ 2 =
    a₁ x ^ 2 * varDirDeriv1 θ u x ^ 2 + a₂ x ^ 2 * varDirDeriv2 θ u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_horizJetFun]; ring

section HorizSobolev0
variable (Q : Opens E2) {a₁ a₂ θ : E2 → ℝ}
  (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
include ha₁ ha₂ hθ in
/-- Every test function `φ ∈ 𝓓(Q, ℝ)` has square-integrable weighted horizontal jet on `Q`. -/
theorem memLp_horizJetFun_testFunction (φ : 𝓓(Q, ℝ)) : MemLp (horizJetFun a₁ a₂ θ φ) 2 (μQ Q) := by
  have hcos := memLp_top_of_bound (Real.continuous_cos.comp_aestronglyMeasurable hθ) 1
    (ae_of_all _ fun x ↦ Real.abs_cos_le_one (θ x))
  have hsin := memLp_top_of_bound (Real.continuous_sin.comp_aestronglyMeasurable hθ) 1
    (ae_of_all _ fun x ↦ Real.abs_sin_le_one (θ x))
  have hφ1 : ContDiff ℝ 1 (φ : E2 → ℝ) := φ.contDiff.of_le (by simp)
  have hp1 : MemLp (partialX1 φ) 2 (μQ Q) := (cont_fderiv_apply hφ1 (horizVec1 0))
    |>.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (horizVec1 0))
  have hp2 : MemLp (partialX2 φ) 2 (μQ Q) := (cont_fderiv_apply hφ1 (horizVec2 0))
    |>.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (horizVec2 0))
  have hd1 : MemLp (varDirDeriv1 θ φ) 2 (μQ Q) := by
    rw [show varDirDeriv1 θ φ = fun x ↦ Real.cos (θ x) * partialX1 φ x +
      Real.sin (θ x) * partialX2 φ x from funext fun x ↦ dirDeriv1_eq_cos_sin (θ x) φ x]
    exact (hcos.mul hp1 (hpqr := ⟨by simp⟩)).add (hsin.mul hp2 (hpqr := ⟨by simp⟩))
  have hd2 : MemLp (varDirDeriv2 θ φ) 2 (μQ Q) := by
    rw [show varDirDeriv2 θ φ = fun x ↦ (-Real.sin (θ x)) * partialX1 φ x +
      Real.cos (θ x) * partialX2 φ x from funext fun x ↦ dirDeriv2_eq_neg_sin_cos (θ x) φ x]
    exact (hsin.neg.mul hp1 (hpqr := ⟨by simp⟩)).add (hcos.mul hp2 (hpqr := ⟨by simp⟩))
  let L₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (horizVec1 0)
  let L₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (horizVec2 0)
  rw [show horizJetFun a₁ a₂ θ φ = fun x ↦ L₁ (a₁ x * varDirDeriv1 θ φ x) +
    L₂ (a₂ x * varDirDeriv2 θ φ x) by ext x i; fin_cases i <;> simp [L₁, L₂, horizJetFun_def]]
  exact (L₁.comp_memLp' (ha₁.mul hd1 (hpqr := ⟨by simp⟩))).add
    (L₂.comp_memLp' (ha₂.mul hd2 (hpqr := ⟨by simp⟩)))
/-- Linear map assigning to each `φ ∈ 𝓓(Q, ℝ)` its weighted horizontal gradient jet in $L^2(Q)$. -/
def horizJetLinearMap : 𝓓(Q, ℝ) →ₗ[ℝ] Lp E2 2 (μQ Q) where
  toFun φ := (memLp_horizJetFun_testFunction Q ha₁ ha₂ hθ φ).toLp (horizJetFun a₁ a₂ θ φ)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_); ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, horizJetFun_apply_zero,
      horizJetFun_apply_one, Pi.add_apply, PiLp.add_apply, varDirDeriv1_apply, varDirDeriv2_apply,
      dirDeriv_def, FunLike.coe_add, fderiv_add ((φ.contDiff.differentiable (by simp)) x)
        ((ψ.contDiff.differentiable (by simp)) x), add_apply, mul_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_); ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, horizJetFun_apply_zero,
        horizJetFun_apply_one, Pi.smul_apply, PiLp.smul_apply, varDirDeriv1_apply,
        varDirDeriv2_apply, dirDeriv_def, FunLike.coe_smul,
        fderiv_const_smul ((φ.contDiff.differentiable (by simp)) x), smul_apply, smul_eq_mul] <;>
      ring
/-- Pointwise a.e. evaluation of `horizJetLinearMap` on `Q`. -/
theorem horizJetLinearMap_apply_ae (φ : 𝓓(Q, ℝ)) :
    horizJetLinearMap Q ha₁ ha₂ hθ φ =ᵐ[μQ Q] horizJetFun a₁ a₂ θ φ :=
  (memLp_horizJetFun_testFunction Q ha₁ ha₂ hθ φ).coeFn_toLp
/-- $L^2(Q; \mathbb{R}^2)$ inner product of two horizontal test-function jets. -/
theorem inner_horizJetLinearMap (φ ψ : 𝓓(Q, ℝ)) :
    ⟪horizJetLinearMap Q ha₁ ha₂ hθ φ, horizJetLinearMap Q ha₁ ha₂ hθ ψ⟫_ℝ =
      ∫ x in (Q : Set E2), (a₁ x ^ 2 * varDirDeriv1 θ φ x * varDirDeriv1 θ ψ x +
        a₂ x ^ 2 * varDirDeriv2 θ φ x * varDirDeriv2 θ ψ x) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [horizJetLinearMap_apply_ae Q ha₁ ha₂ hθ φ,
    horizJetLinearMap_apply_ae Q ha₁ ha₂ hθ ψ] with x hφ hψ
  change ⟪horizJetLinearMap Q ha₁ ha₂ hθ φ x, horizJetLinearMap Q ha₁ ha₂ hθ ψ x⟫_ℝ = _
  rw [hφ, hψ, inner_horizJetFun]
/-- Squared $L^2$ norm of `horizJetLinearMap` equals `rawHorizDirichletEnergy`. -/
theorem norm_horizJetLinearMap_sq (φ : 𝓓(Q, ℝ)) :
    ‖horizJetLinearMap Q ha₁ ha₂ hθ φ‖ ^ 2 = rawHorizDirichletEnergy (Q : Set E2) a₁ a₂ θ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_horizJetLinearMap, rawHorizDirichletEnergy_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
include ha₁ ha₂ hθ in
/-- Weighted horizontal zero-boundary Sobolev Hilbert space $W^{1,2}_{0,\Lambda}(Q)$. -/
abbrev WeightedHorizSobolev0 : Type :=
  ↥((LinearMap.range (horizJetLinearMap Q ha₁ ha₂ hθ)).topologicalClosure)
/-- Canonical linear embedding of `𝓓(Q, ℝ)` into `WeightedHorizSobolev0 Q ha₁ ha₂ hθ`. -/
def ofTestFunctionHorizSobolev0 : 𝓓(Q, ℝ) →ₗ[ℝ] WeightedHorizSobolev0 Q ha₁ ha₂ hθ where
  toFun φ := ⟨horizJetLinearMap Q ha₁ ha₂ hθ φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩
  map_add' φ ψ := Subtype.ext (map_add (horizJetLinearMap Q ha₁ ha₂ hθ) φ ψ)
  map_smul' c φ := Subtype.ext (map_smul (horizJetLinearMap Q ha₁ ha₂ hθ) c φ)
@[simp] theorem coe_ofTestFunctionHorizSobolev0 (φ : 𝓓(Q, ℝ)) :
    (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ : Lp E2 2 (μQ Q)) =
      horizJetLinearMap Q ha₁ ha₂ hθ φ := rfl
/-- Inner product of two embedded test functions in `WeightedHorizSobolev0`. -/
theorem inner_ofTestFunctionHorizSobolev0 (φ ψ : 𝓓(Q, ℝ)) :
    ⟪ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ, ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ ψ⟫_ℝ =
      ∫ x in (Q : Set E2), (a₁ x ^ 2 * varDirDeriv1 θ φ x * varDirDeriv1 θ ψ x +
        a₂ x ^ 2 * varDirDeriv2 θ φ x * varDirDeriv2 θ ψ x) :=
  inner_horizJetLinearMap Q ha₁ ha₂ hθ φ ψ
/-- Squared Hilbert norm of an embedded test function in `WeightedHorizSobolev0`. -/
theorem norm_ofTestFunctionHorizSobolev0_sq (φ : 𝓓(Q, ℝ)) :
    ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ‖ ^ 2 =
      rawHorizDirichletEnergy (Q : Set E2) a₁ a₂ θ φ := norm_horizJetLinearMap_sq Q ha₁ ha₂ hθ φ
end HorizSobolev0

/-- Generic density theorem for `φ ↦ ⟨T φ, _⟩` into `(LinearMap.range T).topologicalClosure`. -/
theorem denseRange_subtype_topologicalClosure {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : Opens E2) (T : 𝓓(Q, ℝ) →ₗ[ℝ] H) : DenseRange (fun φ : 𝓓(Q, ℝ) ↦
      (⟨T φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩ :
        ↥(LinearMap.range T).topologicalClosure)) := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp u.2 ε hε
  exact ⟨⟨T φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩, ⟨φ, rfl⟩, hy⟩
/-- `ofTestFunctionHorizSobolev0` has dense range in `WeightedHorizSobolev0`. -/
theorem denseRange_ofTestFunctionHorizSobolev0 (Q : Opens E2) {a₁ a₂ θ : E2 → ℝ}
    (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q)) :
    DenseRange (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ) :=
  denseRange_subtype_topologicalClosure Q (horizJetLinearMap Q ha₁ ha₂ hθ)

/-! ### 3. Carleman-Multiplier Directional Poincaré Inequality -/

private lemma dirDeriv_mul_apply (v : E2) {A c : E2 → ℝ} {x : E2}
    (hA : DifferentiableAt ℝ A x) (hc : DifferentiableAt ℝ c x) :
    dirDeriv v (fun y ↦ A y * c y) x = dirDeriv v A x * c x + A x * dirDeriv v c x := by
  change fderiv ℝ (A * c) x v = _; rw [(hA.hasFDerivAt.mul hc.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv_def]; ring

/-- **Carleman-multiplier directional Poincaré inequality** under an escape function $\psi$. -/
theorem norm_lp2_le_varDirDeriv1_of_escape {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {θ ψ : E2 → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hψ : ContDiff ℝ 1 ψ) {κ : ℝ} (hκ : 0 < κ)
    (hesc : ∀ x ∈ Metric.closedBall (0 : E2) R, κ ≤ varDirDeriv1 θ ψ x) :
    ∃ C_P > 0, ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      C_P ^ 2 * ∫ x in (Q : Set E2), (varDirDeriv1 θ φ x) ^ 2 := by
  have _hRne : (Metric.closedBall (0 : E2) R).Nonempty := Metric.nonempty_closedBall.mpr hR.le
  let c₁ : E2 → ℝ := fun y ↦ Real.cos (θ y); let c₂ : E2 → ℝ := fun y ↦ Real.sin (θ y)
  have hc₁ : ContDiff ℝ 1 c₁ := Real.contDiff_cos.comp hθ
  have hc₂ : ContDiff ℝ 1 c₂ := Real.contDiff_sin.comp hθ
  let divVec : E2 → ℝ := fun x ↦ partialX1 c₁ x + partialX2 c₂ x
  have hdiv_cont : Continuous divVec :=
    (cont_fderiv_apply hc₁ (horizVec1 0)).add (cont_fderiv_apply hc₂ (horizVec2 0))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hdiv_cont.continuousOn
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn hψ.continuous.continuousOn
  let M : ℝ := max M₀ 0; let Bψ : ℝ := max B₀ 0; let lam : ℝ := (M + 2) / κ
  have hlam_pos : 0 < lam := div_pos (by positivity) hκ
  let Φ : E2 → ℝ := fun x ↦ Real.exp (lam * ψ x)
  have hΦ_cd : ContDiff ℝ 1 Φ := (contDiff_const.mul hψ).exp
  refine ⟨Real.exp (lam * Bψ), Real.exp_pos _, fun φ ↦ ?_⟩
  let A : E2 → ℝ := fun x ↦ Φ x * (φ x) ^ 2
  have hφ1 : ContDiff ℝ 1 (φ : E2 → ℝ) := φ.contDiff.of_le (by simp)
  have hA_cd : ContDiff ℝ 1 A := hΦ_cd.mul (hφ1.pow 2)
  have hAc : HasCompactSupport A := (hasCompactSupport_sq_of φ.hasCompactSupport).mul_left
  let G₁ : E2 → ℝ := fun x ↦ A x * c₁ x; let G₂ : E2 → ℝ := fun x ↦ A x * c₂ x
  have hG₁_0 : ∫ x, partialX1 G₁ x = 0 := integral_dirDeriv_eq_zero_of_hasCompactSupport
    (horizVec1 0) (hA_cd.mul hc₁) hAc.mul_right
  have hG₂_0 : ∫ x, partialX2 G₂ x = 0 := integral_dirDeriv_eq_zero_of_hasCompactSupport
    (horizVec2 0) (hA_cd.mul hc₂) hAc.mul_right
  have hpt_le (x : E2) :
      Φ x * (φ x) ^ 2 - Φ x * (varDirDeriv1 θ φ x) ^ 2 ≤ partialX1 G₁ x + partialX2 G₂ x := by
    have hdΦx := (((hψ.differentiable one_ne_zero) x).hasFDerivAt.const_mul lam).exp
    have hdφsq : HasFDerivAt (fun y : E2 ↦ (φ y) ^ 2) ((2 * φ x) • fderiv ℝ (φ : E2 → ℝ) x) x := by
      simpa using (((hφ1.differentiable one_ne_zero) x).hasFDerivAt.pow 2)
    have hdAx : HasFDerivAt A _ x := hdΦx.mul hdφsq
    have hA_d1 : varDirDeriv1 θ A x =
        lam * Φ x * varDirDeriv1 θ ψ x * (φ x) ^ 2 + 2 * Φ x * φ x * varDirDeriv1 θ φ x := by
      rw [varDirDeriv1_apply, dirDeriv_def, hdAx.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, Φ, varDirDeriv1_apply, dirDeriv_def]; ring
    have hdiv_pt : partialX1 G₁ x + partialX2 G₂ x = Φ x * (lam * varDirDeriv1 θ ψ x + divVec x) *
        (φ x) ^ 2 + 2 * Φ x * φ x * varDirDeriv1 θ φ x := by
      rw [partialX1_apply, partialX2_apply,
        dirDeriv_mul_apply (horizVec1 0) hdAx.differentiableAt (hc₁.differentiable one_ne_zero x),
        dirDeriv_mul_apply (horizVec2 0) hdAx.differentiableAt (hc₂.differentiable one_ne_zero x)]
      simp only [← partialX1_apply, ← partialX2_apply]
      rw [show partialX1 A x * c₁ x + A x * partialX1 c₁ x +
          (partialX2 A x * c₂ x + A x * partialX2 c₂ x) =
          (c₁ x * partialX1 A x + c₂ x * partialX2 A x) + A x * divVec x by dsimp [divVec]; ring,
        ← dirDeriv1_eq_cos_sin (θ x) A x, ← varDirDeriv1_def, hA_d1]; ring
    rw [hdiv_pt]; have hΦ_pos : 0 < Φ x := Real.exp_pos _
    by_cases hxQ : x ∈ (Q : Set E2)
    · have hxK : x ∈ Metric.closedBall (0 : E2) R := ball_subset_closedBall (hQ hxQ)
      have hdiv_ge := neg_le_of_abs_le ((Real.norm_eq_abs _ ▸ hM₀ x hxK).trans (le_max_left M₀ 0))
      have hmul : M + 2 ≤ lam * varDirDeriv1 θ ψ x := (div_mul_cancel₀ (M + 2) hκ.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (hesc x hxK) hlam_pos.le)
      have h1 : 2 * Φ x ≤ Φ x * (lam * varDirDeriv1 θ ψ x + divVec x) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (φ x)),
        mul_nonneg hΦ_pos.le (sq_nonneg (φ x + varDirDeriv1 θ φ x))]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxQ (φ.tsupport_subset h))]
      nlinarith [sq_nonneg (varDirDeriv1 θ φ x)]
  have hint_G₁ : Integrable (partialX1 G₁) volume := integrable_of_cont_supp
    (cont_fderiv_apply (hA_cd.mul hc₁) (horizVec1 0))
    (hAc.mul_right.fderiv_apply (𝕜 := ℝ) (horizVec1 0))
  have hint_G₂ : Integrable (partialX2 G₂) volume := integrable_of_cont_supp
    (cont_fderiv_apply (hA_cd.mul hc₂) (horizVec2 0))
    (hAc.mul_right.fderiv_apply (𝕜 := ℝ) (horizVec2 0))
  have hd1_cont : Continuous (varDirDeriv1 θ φ) := by
    rw [show varDirDeriv1 θ φ = fun x ↦ c₁ x * partialX1 φ x + c₂ x * partialX2 φ x from
      funext fun x ↦ dirDeriv1_eq_cos_sin (θ x) φ x]
    exact (hc₁.continuous.mul (cont_fderiv_apply hφ1 (horizVec1 0))).add
      (hc₂.continuous.mul (cont_fderiv_apply hφ1 (horizVec2 0)))
  have hd1_supp : HasCompactSupport (varDirDeriv1 θ φ) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [varDirDeriv1_apply, dirDeriv_def, fderiv_of_notMem_tsupport ℝ hnot])
  have hint_Φφ : Integrable (fun x ↦ Φ x * (φ x) ^ 2) volume :=
    integrable_of_cont_supp (hΦ_cd.continuous.mul (φ.continuous.pow 2)) hAc
  have hint_Φdφ : Integrable (fun x ↦ Φ x * (varDirDeriv1 θ φ x) ^ 2) volume :=
    integrable_of_cont_supp (hΦ_cd.continuous.mul (hd1_cont.pow 2))
      ((hasCompactSupport_sq_of hd1_supp).mul_left)
  have hint_ineq := integral_mono (hint_Φφ.sub hint_Φdφ) (hint_G₁.add hint_G₂) hpt_le
  have hint_lhs : ∫ x, (Φ x * (φ x) ^ 2 - Φ x * (varDirDeriv1 θ φ x) ^ 2) =
      (∫ x, Φ x * (φ x) ^ 2) - ∫ x, Φ x * (varDirDeriv1 θ φ x) ^ 2 := integral_sub hint_Φφ hint_Φdφ
  have hint_rhs : ∫ x, (partialX1 G₁ x + partialX2 G₂ x) =
      (∫ x, partialX1 G₁ x) + ∫ x, partialX2 G₂ x := integral_add hint_G₁ hint_G₂
  have hset_Φφ : ∫ x in (Q : Set E2), Φ x * (φ x) ^ 2 = ∫ x, Φ x * (φ x) ^ 2 :=
    setIntegral_open_eq_integral_of_zero_off fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h))]
  have hset_Φdφ : ∫ x in (Q : Set E2), Φ x * (varDirDeriv1 θ φ x) ^ 2 =
      ∫ x, Φ x * (varDirDeriv1 θ φ x) ^ 2 :=
    setIntegral_open_eq_integral_of_zero_off fun x hx ↦ by
      simp [varDirDeriv1_apply, dirDeriv_def,
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (φ.tsupport_subset h))]
  have hΦ_bounds (x : E2) (hx : x ∈ (Q : Set E2)) :
      Real.exp (-(lam * Bψ)) ≤ Φ x ∧ Φ x ≤ Real.exp (lam * Bψ) := by
    have habs :=
      (Real.norm_eq_abs _ ▸ hB₀ x (ball_subset_closedBall (hQ hx))).trans (le_max_left B₀ 0)
    exact ⟨Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le habs]),
      Real.exp_le_exp.mpr (by nlinarith [le_of_abs_le habs])⟩
  have hlow : Real.exp (-(lam * Bψ)) * ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      ∫ x in (Q : Set E2), Φ x * (φ x) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (((integrable_of_cont_supp (φ.continuous.pow 2)
      (hasCompactSupport_sq_of φ.hasCompactSupport)).integrableOn).const_mul _)
      hint_Φφ.integrableOn Q.isOpen.measurableSet
      fun x hx ↦ mul_le_mul_of_nonneg_right (hΦ_bounds x hx).1 (sq_nonneg _)
  have hhigh : ∫ x in (Q : Set E2), Φ x * (varDirDeriv1 θ φ x) ^ 2 ≤
      Real.exp (lam * Bψ) * ∫ x in (Q : Set E2), (varDirDeriv1 θ φ x) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_Φdφ.integrableOn (((integrable_of_cont_supp (hd1_cont.pow 2)
      (hasCompactSupport_sq_of hd1_supp)).integrableOn).const_mul _) Q.isOpen.measurableSet
      fun x hx ↦ mul_le_mul_of_nonneg_right (hΦ_bounds x hx).2 (sq_nonneg _)
  have hmid : Real.exp (-(lam * Bψ)) * ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      Real.exp (lam * Bψ) * ∫ x in (Q : Set E2), (varDirDeriv1 θ φ x) ^ 2 := by
    change ∫ x, (Φ x * (φ x) ^ 2 - Φ x * (varDirDeriv1 θ φ x) ^ 2) ≤
      ∫ x, (partialX1 G₁ x + partialX2 G₂ x) at hint_ineq; linarith
  rw [show ∫ x in (Q : Set E2), (φ x) ^ 2 =
    Real.exp (lam * Bψ) * (Real.exp (-(lam * Bψ)) * ∫ x in (Q : Set E2), (φ x) ^ 2) by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul], sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
/-- **Constant-angle directional Poincaré corollary** on $Q \subseteq B(0, R)$ ($R > 0$). -/
theorem norm_lp2_le_dirDeriv1_of_subset_ball {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) (θ₀ : ℝ) :
    ∃ C_P > 0, ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      C_P ^ 2 * ∫ x in (Q : Set E2), (dirDeriv1 θ₀ φ x) ^ 2 := by
  let L : E2 →L[ℝ] ℝ := innerSL ℝ (horizVec1 θ₀)
  refine norm_lp2_le_varDirDeriv1_of_escape hR hQ (θ := fun _ ↦ θ₀) (ψ := L)
    contDiff_const L.contDiff one_pos fun x _ ↦ ?_
  rw [varDirDeriv1_apply, dirDeriv_def, L.fderiv]; simp [L]
/-- **Variable-orientation cosine-drift Poincaré** when $\cos(\theta(x)) \ge \kappa > 0$. -/
theorem norm_lp2_le_varDirDeriv1_of_cos_ge {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {θ : E2 → ℝ} (hθ : ContDiff ℝ 1 θ) {κ : ℝ} (hκ : 0 < κ)
    (hcos : ∀ x ∈ Metric.closedBall (0 : E2) R, κ ≤ Real.cos (θ x)) :
    ∃ C_P > 0, ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      C_P ^ 2 * ∫ x in (Q : Set E2), (varDirDeriv1 θ φ x) ^ 2 := by
  let L : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine norm_lp2_le_varDirDeriv1_of_escape hR hQ hθ (ψ := L) L.contDiff hκ fun x hx ↦ ?_
  rw [varDirDeriv1_apply, dirDeriv_def, L.fderiv]; simpa [L] using hcos x hx
/-- **Uniformly elliptic Poincaré corollary** when $c_0 \le a_1^2, a_2^2$ a.e. ($c_0 > 0$). -/
theorem norm_lp2_le_rawHorizDirichletEnergy_of_elliptic {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {a₁ a₂ θ : E2 → ℝ}
    (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hell : ∀ᵐ x ∂μQ Q, c₀ ≤ a₁ x ^ 2 ∧ c₀ ≤ a₂ x ^ 2) :
    ∃ C_P > 0, ∀ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      C_P ^ 2 * rawHorizDirichletEnergy (Q : Set E2) a₁ a₂ θ φ := by
  obtain ⟨C₁, hC₁, hP₁⟩ := norm_lp2_le_dirDeriv1_of_subset_ball hR hQ 0
  refine ⟨C₁ / √c₀, div_pos hC₁ (Real.sqrt_pos.mpr hc₀), fun φ ↦ ?_⟩
  have hrot (x : E2) : (partialX1 φ x) ^ 2 ≤ varDirDeriv1 θ φ x ^ 2 + varDirDeriv2 θ φ x ^ 2 := by
    have hsum : varDirDeriv1 θ φ x ^ 2 + varDirDeriv2 θ φ x ^ 2 =
        (partialX1 φ x) ^ 2 + (partialX2 φ x) ^ 2 := by
      rw [varDirDeriv1_def, varDirDeriv2_def, dirDeriv1_eq_cos_sin, dirDeriv2_eq_neg_sin_cos]
      linear_combination ((partialX1 φ x) ^ 2 + (partialX2 φ x) ^ 2) * Real.cos_sq_add_sin_sq (θ x)
    linarith [sq_nonneg (partialX2 φ x)]
  have hint_raw : Integrable (fun x ↦ a₁ x ^ 2 * varDirDeriv1 θ φ x ^ 2 +
      a₂ x ^ 2 * varDirDeriv2 θ φ x ^ 2) (μQ Q) :=
    ((Lp.memLp (horizJetLinearMap Q ha₁ ha₂ hθ φ)).norm.integrable_sq).congr
      ((horizJetLinearMap_apply_ae Q ha₁ ha₂ hθ φ).mono fun x hx ↦ by
        dsimp only; rw [hx, norm_horizJetFun_sq])
  have hmono : c₀ * ∫ x in (Q : Set E2), (partialX1 φ x) ^ 2 ≤
      rawHorizDirichletEnergy (Q : Set E2) a₁ a₂ θ φ := by
    rw [← integral_const_mul, rawHorizDirichletEnergy_def]
    refine integral_mono_ae ((integrableOn_sq_dirDeriv φ (horizVec1 0)).const_mul c₀) hint_raw
      (hell.mono fun x hx ↦ ?_)
    nlinarith [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg (varDirDeriv1 θ φ x)),
      mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (varDirDeriv2 θ φ x)), hrot x]
  rw [div_pow, Real.sq_sqrt hc₀.le, div_eq_mul_inv, mul_assoc]
  refine (hP₁ φ).trans ?_; rw [← partialX1_def, show ∫ x in (Q : Set E2), (partialX1 φ x) ^ 2 =
    c₀⁻¹ * (c₀ * ∫ x in (Q : Set E2), (partialX1 φ x) ^ 2) by
    rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hc₀.le))
    (sq_nonneg _)

/-! ### 4. Continuous $L^2(Q)$ Value Map, Energy Functional, Errata, and Radon--Riesz -/

private theorem denseRange_range_to_topologicalClosure {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (R : Submodule ℝ H) : DenseRange (fun s : ↥R ↦
      (⟨s.1, Submodule.le_topologicalClosure R s.2⟩ : ↥R.topologicalClosure)) := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hyR, hy⟩ := Metric.mem_closure_iff.mp u.2 ε hε
  exact ⟨⟨y, Submodule.le_topologicalClosure R hyR⟩, ⟨⟨y, hyR⟩, rfl⟩, hy⟩

section ExtendToLp2
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : Opens E2) (T : 𝓓(Q, ℝ) →ₗ[ℝ] H)
  {C_P : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
    C_P * ‖(⟨T φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩ :
      ↥(LinearMap.range T).topologicalClosure)‖)
include hP in
/-- Continuous linear extension of `φ ↦ φ ∈ L^2(Q)` to `(LinearMap.range T).topologicalClosure`. -/
def extendTestFunctionToLp2 : ↥(LinearMap.range T).topologicalClosure →L[ℝ] Lp ℝ 2 (μQ Q) :=
  let valₗ := testFunctionLp2LinearMap Q; let C := max C_P 0
  have hbound : ∀ φ : 𝓓(Q, ℝ), ‖valₗ φ‖ ≤ C * ‖T.rangeRestrict φ‖ := fun φ ↦
    (hP φ).trans (mul_le_mul_of_nonneg_right (le_max_left C_P 0) (norm_nonneg _))
  have hker : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker valₗ := fun φ hφ ↦ by
    have hb := hbound φ; rw [LinearMap.mem_ker.mp hφ, norm_zero, mul_zero] at hb
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hb)
  let f₀_lin := T.rangeRestrict.liftOfSurjective T.surjective_rangeRestrict ⟨valₗ, hker⟩
  have hf₀_norm : ∀ s : ↥(LinearMap.range T), ‖f₀_lin s‖ ≤ C * ‖s‖ := fun s ↦ by
    obtain ⟨φ, rfl⟩ := T.surjective_rangeRestrict s
    exact (LinearMap.equivOfSurjective_apply T.surjective_rangeRestrict hker) ▸ hbound φ
  let e_iso : ↥(LinearMap.range T) →ₗᵢ[ℝ] ↥(LinearMap.range T).topologicalClosure :=
    { toFun := fun s ↦ ⟨s.1, Submodule.le_topologicalClosure _ s.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  (f₀_lin.mkContinuous C hf₀_norm).extend e_iso.toContinuousLinearMap
@[simp] theorem extendTestFunctionToLp2_ofTestFunction (φ : 𝓓(Q, ℝ)) :
    extendTestFunctionToLp2 Q T hP ⟨T φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩ =
      (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ) := by
  let e_iso : ↥(LinearMap.range T) →ₗᵢ[ℝ] ↥(LinearMap.range T).topologicalClosure :=
    { toFun := fun s ↦ ⟨s.1, Submodule.le_topologicalClosure _ s.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  change ContinuousLinearMap.extend _ e_iso.toContinuousLinearMap
    (e_iso.toContinuousLinearMap (T.rangeRestrict φ)) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_range_to_topologicalClosure _)
    e_iso.isometry.isUniformInducing, LinearMap.mkContinuous_apply]
  exact LinearMap.equivOfSurjective_apply T.surjective_rangeRestrict _
/-- Uniqueness of `extendTestFunctionToLp2` among continuous linear extensions. -/
theorem extendTestFunctionToLp2_unique
    (L : ↥(LinearMap.range T).topologicalClosure →L[ℝ] Lp ℝ 2 (μQ Q))
    (hL : ∀ φ : 𝓓(Q, ℝ), L ⟨T φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩ =
      (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)) : L = extendTestFunctionToLp2 Q T hP := by
  refine ContinuousLinearMap.coeFn_injective ((denseRange_subtype_topologicalClosure Q T).equalizer
    L.continuous (extendTestFunctionToLp2 Q T hP).continuous (funext fun φ ↦ ?_))
  rw [Function.comp_apply, Function.comp_apply, hL φ, extendTestFunctionToLp2_ofTestFunction]
/-- Norm bound `‖extendTestFunctionToLp2 Q T hP u‖ ≤ C_P * ‖u‖` on the full Sobolev closure. -/
theorem norm_extendTestFunctionToLp2_le (u : ↥(LinearMap.range T).topologicalClosure) :
    ‖extendTestFunctionToLp2 Q T hP u‖ ≤ C_P * ‖u‖ :=
  (denseRange_subtype_topologicalClosure Q T).induction_on u
    (isClosed_le (extendTestFunctionToLp2 Q T hP).continuous.norm
      (continuous_const.mul continuous_norm)) fun φ ↦ by
    simpa only [extendTestFunctionToLp2_ofTestFunction] using hP φ
end ExtendToLp2

section HorizEnergy
variable (Q : Opens E2) {a₁ a₂ θ : E2 → ℝ}
  (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
  {C_P : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
    C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ‖)
/-- Continuous linear $L^2(Q)$ value map on `WeightedHorizSobolev0`. -/
def horizValueL : WeightedHorizSobolev0 Q ha₁ ha₂ hθ →L[ℝ] Lp ℝ 2 (μQ Q) :=
  extendTestFunctionToLp2 Q (horizJetLinearMap Q ha₁ ha₂ hθ) hP
@[simp] theorem horizValueL_ofTestFunction (φ : 𝓓(Q, ℝ)) :
    horizValueL Q ha₁ ha₂ hθ hP (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
      (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ) :=
  extendTestFunctionToLp2_ofTestFunction Q (horizJetLinearMap Q ha₁ ha₂ hθ) hP φ
/-- Uniqueness of `horizValueL` among continuous linear maps extending test-function evaluation. -/
theorem horizValueL_unique (L : WeightedHorizSobolev0 Q ha₁ ha₂ hθ →L[ℝ] Lp ℝ 2 (μQ Q))
    (hL : ∀ φ : 𝓓(Q, ℝ), L (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
      (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)) : L = horizValueL Q ha₁ ha₂ hθ hP :=
  extendTestFunctionToLp2_unique Q (horizJetLinearMap Q ha₁ ha₂ hθ) hP L hL
/-- Continuous Poincaré bound `‖horizValueL ... u‖ ≤ C_P * ‖u‖` for all `u ∈ W^{1,2}_{0,Λ}(Q)`. -/
theorem norm_horizValueL_le (u : WeightedHorizSobolev0 Q ha₁ ha₂ hθ) :
    ‖horizValueL Q ha₁ ha₂ hθ hP u‖ ≤ C_P * ‖u‖ :=
  norm_extendTestFunctionToLp2_le Q (horizJetLinearMap Q ha₁ ha₂ hθ) hP u
/-- Continuous linear forcing functional $u \mapsto \langle f, \mathrm{horizValueL}(u) \rangle$. -/
def horizForcingDual (f : Lp ℝ 2 (μQ Q)) : StrongDual ℝ (WeightedHorizSobolev0 Q ha₁ ha₂ hθ) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μQ Q)) f).comp (horizValueL Q ha₁ ha₂ hθ hP)
/-- Definitional expansion of `horizForcingDual`. -/
theorem horizForcingDual_def (f : Lp ℝ 2 (μQ Q)) : horizForcingDual Q ha₁ ha₂ hθ hP f =
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μQ Q)) f).comp (horizValueL Q ha₁ ha₂ hθ hP) := rfl
@[simp] theorem horizForcingDual_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (φ : 𝓓(Q, ℝ)) :
    horizForcingDual Q ha₁ ha₂ hθ hP f (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
      ∫ x in (Q : Set E2), f x * φ x := by
  simp only [horizForcingDual_def, ContinuousLinearMap.comp_apply, horizValueL_ofTestFunction,
    InnerProductSpace.toDual_apply_apply, inner_lp2_testFunctionToLp2]
/-- Variational energy functional $J(u) = \frac{1}{2}\|u\|^2 - \langle f, u \rangle_{L^2(Q)}$. -/
def horizEnergyFunctional (f : Lp ℝ 2 (μQ Q)) : WeightedHorizSobolev0 Q ha₁ ha₂ hθ → ℝ :=
  hilbertQuadFunctional (horizForcingDual Q ha₁ ha₂ hθ hP f)
/-- Definitional expansion of `horizEnergyFunctional`. -/
theorem horizEnergyFunctional_def (f : Lp ℝ 2 (μQ Q)) : horizEnergyFunctional Q ha₁ ha₂ hθ hP f =
    hilbertQuadFunctional (horizForcingDual Q ha₁ ha₂ hθ hP f) := rfl
/-- Evaluation of `horizEnergyFunctional` on an embedded test function `φ ∈ 𝓓(Q, ℝ)`. -/
theorem horizEnergyFunctional_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (φ : 𝓓(Q, ℝ)) :
    horizEnergyFunctional Q ha₁ ha₂ hθ hP f (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
      horizDirichletEnergy (Q : Set E2) a₁ a₂ θ φ - ∫ x in (Q : Set E2), f x * φ x := by
  rw [horizEnergyFunctional_def, hilbertQuadFunctional_def, norm_ofTestFunctionHorizSobolev0_sq,
    horizDirichletEnergy_def, horizForcingDual_ofTestFunction]
/-- Exact Fréchet derivative of `horizEnergyFunctional` on embedded test functions. -/
theorem fderiv_horizEnergyFunctional_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (u h : 𝓓(Q, ℝ)) :
    fderiv ℝ (horizEnergyFunctional Q ha₁ ha₂ hθ hP f)
        (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ u)
        (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ h) =
      (∫ x in (Q : Set E2), (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ h x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ h x)) - ∫ x in (Q : Set E2), f x * h x := by
  rw [horizEnergyFunctional_def, fderiv_hilbertQuadFunctional, sub_apply,
    InnerProductSpace.toDual_apply_apply, inner_ofTestFunctionHorizSobolev0,
    horizForcingDual_ofTestFunction]
/-- Critical points of `horizEnergyFunctional` solve the weak equation against all `φ ∈ 𝓓(Q, ℝ)`. -/
theorem fderiv_horizEnergyFunctional_eq_zero_iff (f : Lp ℝ 2 (μQ Q))
    (u : WeightedHorizSobolev0 Q ha₁ ha₂ hθ) :
    fderiv ℝ (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) u = 0 ↔
      ∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ⟫_ℝ =
        ∫ x in (Q : Set E2), f x * φ x := by
  rw [horizEnergyFunctional_def, fderiv_hilbertQuadFunctional, sub_eq_zero]
  refine ⟨fun heq φ ↦ ?_, fun hφ ↦ ContinuousLinearMap.coeFn_injective ?_⟩
  · simpa only [InnerProductSpace.toDual_apply_apply, horizForcingDual_ofTestFunction] using
      congrArg (fun L : StrongDual ℝ _ ↦ L (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ)) heq
  · refine (denseRange_ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ).equalizer
      (InnerProductSpace.toDual ℝ _ u).continuous
      (horizForcingDual Q ha₁ ha₂ hθ hP f).continuous (funext fun φ ↦ ?_)
    simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
      horizForcingDual_ofTestFunction] using hφ φ
end HorizEnergy

/-- Existence of a nonzero test function on `Metric.ball 0 1` with positive $L^2$ integral. -/
theorem exists_testFunction_ball_integral_sq_pos :
    let Q : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ φ : 𝓓(Q, ℝ), (φ : E2 → ℝ) ≠ 0 ∧ 0 < ∫ x in (Q : Set E2), (φ x) ^ 2 := by
  intro Q; let b : ContDiffBump (0 : E2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(Q, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    b.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))⟩
  have hφ0 : φ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hint_φsq := (integrable_of_cont_supp (φ.continuous.pow 2)
    (hasCompactSupport_sq_of φ.hasCompactSupport)).integrableOn (s := Q)
  have heq : ∫ _ in Metric.ball (0 : E2) (1 / 4), (1 : ℝ) =
      ∫ x in Metric.ball (0 : E2) (1 / 4), (φ x) ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      have hx1 : φ x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx); rw [hx1, one_pow]
  have hmono := heq.trans_le (setIntegral_mono_set hint_φsq (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (ball_subset_ball (by norm_num) : Metric.ball (0 : E2) (1 / 4) ⊆ Q)))
  have hvol_pos : 0 < ∫ _ in Metric.ball (0 : E2) (1 / 4), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      measure_ball_lt_top.ne
  exact ⟨φ, fun h0 ↦ by have hv : φ 0 = 0 := congrFun h0 0; linarith, hvol_pos.trans_le hmono⟩

/-- **Normalization counterexample on the unit disc.** -/
theorem rawHorizDirichletEnergy_fderiv_ne_bilinear_ball :
    let Q : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ha₁ : MemLp (1 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 1
    let ha₂ : MemLp (1 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 1
    let hθ : AEStronglyMeasurable (0 : E2 → ℝ) (μQ Q) := aestronglyMeasurable_const
    let F : WeightedHorizSobolev0 Q ha₁ ha₂ hθ → ℝ := fun u ↦ ‖u‖ ^ 2
    (∀ ψ : 𝓓(Q, ℝ), F (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ ψ) =
        rawHorizDirichletEnergy (Metric.ball 0 1) 1 1 0 ψ) ∧
      ∃ φ : 𝓓(Q, ℝ), (φ : E2 → ℝ) ≠ 0 ∧
        fderiv ℝ F (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ)
          (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
          2 * ∫ x in Metric.ball (0 : E2) 1, (varDirDeriv1 0 φ x ^ 2 + varDirDeriv2 0 φ x ^ 2) ∧
        fderiv ℝ F (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ)
          (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) ≠
          ∫ x in Metric.ball (0 : E2) 1, (varDirDeriv1 0 φ x ^ 2 + varDirDeriv2 0 φ x ^ 2) := by
  intro Q ha₁ ha₂ hθ F; refine ⟨fun ψ ↦ norm_ofTestFunctionHorizSobolev0_sq Q ha₁ ha₂ hθ ψ, ?_⟩
  obtain ⟨φ, hφ_ne, hint_pos⟩ := exists_testFunction_ball_integral_sq_pos
  set u := ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ
  have hfderiv : fderiv ℝ F u u = 2 * ‖u‖ ^ 2 := by
    change fderiv ℝ (fun v : WeightedHorizSobolev0 Q ha₁ ha₂ hθ ↦ ‖v‖ ^ 2) u u = _
    rw [(hasStrictFDerivAt_norm_sq u).hasFDerivAt.fderiv]; simp
  have hnorm_eq : ‖u‖ ^ 2 =
      ∫ x in Metric.ball (0 : E2) 1, (varDirDeriv1 0 φ x ^ 2 + varDirDeriv2 0 φ x ^ 2) := by
    rw [norm_ofTestFunctionHorizSobolev0_sq, rawHorizDirichletEnergy_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨C_P, hC_P, hP⟩ := norm_lp2_le_dirDeriv1_of_subset_ball (Q := Q) one_pos subset_rfl 0
  have hd1_le : ∫ x in (Q : Set E2), (dirDeriv1 0 φ x) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hnorm_eq]
    refine setIntegral_mono_on (integrableOn_sq_dirDeriv φ (horizVec1 0))
      ((integrableOn_sq_dirDeriv φ (horizVec1 0)).add (integrableOn_sq_dirDeriv φ (horizVec2 0)))
      Q.isOpen.measurableSet fun x _ ↦ ?_
    simp only [varDirDeriv1_def, varDirDeriv2_def, Pi.zero_apply]
    linarith [sq_nonneg (dirDeriv2 0 φ x)]
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have hle := (hP φ).trans (mul_le_mul_of_nonneg_left hd1_le (sq_nonneg C_P)); nlinarith
  refine ⟨φ, hφ_ne, hfderiv.trans (congrArg (2 * ·) hnorm_eq), ?_⟩
  rw [hfderiv, ← hnorm_eq]; linarith

/-- **Weak-convergence and Radon--Riesz mechanism for `hilbertQuadFunctional`.** -/
theorem weak_convergence_radon_riesz_hilbertQuadFunctional
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ι : S →L[ℝ] Lp ℝ 2 μ) (f : Lp ℝ 2 μ) {u : ℕ → S} {u_lim : S}
    (hdf : Tendsto (fun n ↦ ‖fderiv ℝ
      (hilbertQuadFunctional ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) f).comp ι)) (u n)‖)
      atTop (𝓝 0))
    (hweak : ∀ w : S, Tendsto (fun n ↦ ⟪u n, w⟫_ℝ) atTop (𝓝 ⟪u_lim, w⟫_ℝ)) :
    (∀ g : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪ι (u n), g⟫_ℝ) atTop (𝓝 ⟪ι u_lim, g⟫_ℝ)) ∧
      Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 ⟪f, ι u_lim⟫_ℝ) ∧
      ‖u_lim‖ ^ 2 = ⟪f, ι u_lim⟫_ℝ ∧ Tendsto u atTop (𝓝 u_lim) := by
  let ℓ : StrongDual ℝ S := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) f).comp ι
  let J : S → ℝ := hilbertQuadFunctional ℓ
  have hweak_L2 (g : Lp ℝ 2 μ) : Tendsto (fun n ↦ ⟪ι (u n), g⟫_ℝ) atTop (𝓝 ⟪ι u_lim, g⟫_ℝ) := by
    let wg := (InnerProductSpace.toDual ℝ S).symm ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) g).comp ι)
    have hwg (v : S) : ⟪v, wg⟫_ℝ = ⟪ι v, g⟫_ℝ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; simp [real_inner_comm]
    simpa only [hwg] using hweak wg
  obtain ⟨M, -, hM_range⟩ := (Metric.isBounded_range_of_tendsto _ hdf).exists_pos_norm_le
  let u_star : S := (InnerProductSpace.toDual ℝ S).symm ℓ
  have hnorm_u_le (n : ℕ) : ‖u n‖ ≤ M + ‖u_star‖ := by
    have hMn := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_range _ ⟨n, rfl⟩)
    have heq : ‖u n - u_star‖ = ‖fderiv ℝ J (u n)‖ := by
      rw [← rieszGrad_hilbertQuadFunctional, norm_rieszGrad]
    linarith [sub_add_cancel (u n) u_star ▸ norm_add_le (u n - u_star) u_star]
  have hdf_self : Tendsto (fun n ↦ fderiv ℝ J (u n) (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hnorm_u_le n) (norm_nonneg _)))
      (by simpa only [zero_mul] using hdf.mul_const (M + ‖u_star‖))
  have hf_lim : Tendsto (fun n ↦ ⟪f, ι (u n)⟫_ℝ) atTop (𝓝 ⟪f, ι u_lim⟫_ℝ) := by
    simpa only [real_inner_comm f] using hweak_L2 f
  have hnorm_sq_lim : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 ⟪f, ι u_lim⟫_ℝ) := by
    rw [show (fun n ↦ ‖u n‖ ^ 2) = fun n ↦ fderiv ℝ J (u n) (u n) + ⟪f, ι (u n)⟫_ℝ by
      ext n; simp [J, ℓ, fderiv_hilbertQuadFunctional]]
    simpa only [zero_add] using hdf_self.add hf_lim
  have hdf_ulim : Tendsto (fun n ↦ fderiv ℝ J (u n) u_lim) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ ContinuousLinearMap.le_opNorm _ _)
      (by simpa only [zero_mul] using hdf.mul_const ‖u_lim‖)
  have hdf_ulim' : Tendsto (fun n ↦ fderiv ℝ J (u n) u_lim) atTop
      (𝓝 (‖u_lim‖ ^ 2 - ⟪f, ι u_lim⟫_ℝ)) := by
    rw [show (fun n ↦ fderiv ℝ J (u n) u_lim) = fun n ↦ ⟪u n, u_lim⟫_ℝ - ⟪f, ι u_lim⟫_ℝ by
      ext n; simp [J, ℓ, fderiv_hilbertQuadFunctional], ← real_inner_self_eq_norm_sq]
    exact (hweak u_lim).sub tendsto_const_nhds
  have hulim_eq : ‖u_lim‖ ^ 2 = ⟪f, ι u_lim⟫_ℝ :=
    sub_eq_zero.mp (tendsto_nhds_unique hdf_ulim' hdf_ulim)
  have hsub_sq : Tendsto (fun n ↦ ‖u n - u_lim‖ ^ 2) atTop (𝓝 0) := by
    rw [show (fun n ↦ ‖u n - u_lim‖ ^ 2) =
      fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, u_lim⟫_ℝ + ‖u_lim‖ ^ 2 from
      funext fun n ↦ norm_sub_sq_real (u n) u_lim]
    have h2 : Tendsto (fun n ↦ 2 * ⟪u n, u_lim⟫_ℝ) atTop (𝓝 (2 * ‖u_lim‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using (hweak u_lim).const_mul 2
    have h3 := ((hulim_eq ▸ hnorm_sq_lim).sub h2).add (tendsto_const_nhds (x := ‖u_lim‖ ^ 2))
    rwa [show ‖u_lim‖ ^ 2 - 2 * ‖u_lim‖ ^ 2 + ‖u_lim‖ ^ 2 = 0 by ring] at h3
  refine ⟨hweak_L2, hnorm_sq_lim, hulim_eq, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsub_sq

/-! ### 5. Totally Degenerate V1 Parabolic Convergence and Non-Constant $C^1$ Witness -/

/-- **Variational steepest-descent synthesis for `horizEnergyFunctional` under Poincaré.** -/
theorem horizEnergyFunctional_parabolic_convergence {Q : Opens E2} {a₁ a₂ θ : E2 → ℝ}
    (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
    {C_P : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ‖) (f : Lp ℝ 2 (μQ Q)) :
    ConvexOn ℝ Set.univ (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) ∧
      Differentiable ℝ (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) ∧
      TauCeti.IsPalaisSmale (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) ∧
      BddBelow (Set.range (horizEnergyFunctional Q ha₁ ha₂ hθ hP f)) ∧
      ∃ (hlip : LipschitzWith 1 (fderiv ℝ (horizEnergyFunctional Q ha₁ ha₂ hθ hP f))),
        ∃! u : WeightedHorizSobolev0 Q ha₁ ha₂ hθ,
          IsMinOn (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) Set.univ u ∧
          (∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ⟫_ℝ =
            ∫ x in (Q : Set E2), f x * φ x) ∧
          ∀ u₀ : WeightedHorizSobolev0 Q ha₁ ha₂ hθ,
            Tendsto (fun t ↦
              steepestDescentFlow (horizEnergyFunctional Q ha₁ ha₂ hθ hP f) hlip t u₀)
              atTop (𝓝 u) := by
  let ℓ := horizForcingDual Q ha₁ ha₂ hθ hP f
  let u_star := (InnerProductSpace.toDual ℝ (WeightedHorizSobolev0 Q ha₁ ha₂ hθ)).symm ℓ
  refine ⟨convexOn_hilbertQuadFunctional ℓ, differentiable_hilbertQuadFunctional ℓ,
    isPalaisSmale_hilbertQuadFunctional ℓ, bddBelow_hilbertQuadFunctional ℓ,
    lipschitzWith_fderiv_hilbertQuadFunctional ℓ, u_star, ?_, ?_⟩
  · refine ⟨(isMinOn_hilbertQuadFunctional_iff ℓ).mpr rfl, ?_,
      tendsto_steepestDescentFlow_hilbertQuadFunctional ℓ⟩
    have hcrit := (isMinOn_iff_fderiv_eq_zero_of_convexOn (convexOn_hilbertQuadFunctional ℓ)
      (differentiable_hilbertQuadFunctional ℓ)).mp ((isMinOn_hilbertQuadFunctional_iff ℓ).mpr rfl)
    exact (fderiv_horizEnergyFunctional_eq_zero_iff Q ha₁ ha₂ hθ hP f u_star).mp hcrit
  · rintro v ⟨hv_min, -, -⟩; exact (isMinOn_hilbertQuadFunctional_iff ℓ).mp hv_min
/-- **Totally degenerate V1 parabolic convergence under cosine drift.** -/
theorem degenerateV1_parabolic_convergence_of_cos_ge {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {θ : E2 → ℝ} (hθ : ContDiff ℝ 1 θ) {κ : ℝ} (hκ : 0 < κ)
    (hcos : ∀ x ∈ Metric.closedBall (0 : E2) R, κ ≤ Real.cos (θ x)) (f : Lp ℝ 2 (μQ Q)) :
    let ha₁ : MemLp (1 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 1
    let ha₂ : MemLp (0 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 0
    let hθm : AEStronglyMeasurable θ (μQ Q) := hθ.continuous.aestronglyMeasurable
    ∃ (C_P : ℝ) (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
        C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθm φ‖),
      0 < C_P ∧ ConvexOn ℝ Set.univ (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) ∧
      Differentiable ℝ (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) ∧
      TauCeti.IsPalaisSmale (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) ∧
      BddBelow (Set.range (horizEnergyFunctional Q ha₁ ha₂ hθm hP f)) ∧
      ∃ (hlip : LipschitzWith 1 (fderiv ℝ (horizEnergyFunctional Q ha₁ ha₂ hθm hP f))),
        ∃! u : WeightedHorizSobolev0 Q ha₁ ha₂ hθm,
          IsMinOn (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) Set.univ u ∧
          (∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθm φ⟫_ℝ =
            ∫ x in (Q : Set E2), f x * φ x) ∧
          ∀ u₀ : WeightedHorizSobolev0 Q ha₁ ha₂ hθm,
            Tendsto (fun t ↦
              steepestDescentFlow (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) hlip t u₀)
              atTop (𝓝 u) := by
  intro ha₁ ha₂ hθm
  obtain ⟨C_P, hC_P, hP_int⟩ := norm_lp2_le_varDirDeriv1_of_cos_ge hR hQ hθ hκ hcos
  have hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθm φ‖ := fun φ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_P.le (norm_nonneg _)), mul_pow,
      norm_testFunctionToLp2_sq, norm_ofTestFunctionHorizSobolev0_sq, rawHorizDirichletEnergy_def]
    refine (hP_int φ).trans (le_of_eq ?_); congr 1
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  exact ⟨C_P, hP, hC_P, horizEnergyFunctional_parabolic_convergence ha₁ ha₂ hθm hP f⟩
/-- Concrete spatially varying smooth orientation $\theta(x) = \frac{\pi}{6} \sin(x_1 + x_2)$. -/
def v1SampleOrientation (x : E2) : ℝ := (Real.pi / 6) * Real.sin (x 0 + x 1)
/-- Definitional expansion of `v1SampleOrientation`. -/
theorem v1SampleOrientation_def (x : E2) :
    v1SampleOrientation x = (Real.pi / 6) * Real.sin (x 0 + x 1) := rfl
/-- `v1SampleOrientation` is $C^\infty$ smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_v1SampleOrientation : ContDiff ℝ ∞ v1SampleOrientation :=
  contDiff_const.mul (Real.contDiff_sin.comp
    ((EuclideanSpace.proj 0 + EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff))
/-- Uniform horizontal cosine lower bound $\cos(\theta(x)) \ge \frac{\sqrt{3}}{2}$. -/
theorem sqrt_three_div_two_le_cos_v1SampleOrientation (x : E2) :
    √3 / 2 ≤ Real.cos (v1SampleOrientation x) := by
  have habs : |v1SampleOrientation x| ≤ Real.pi / 6 := by
    rw [v1SampleOrientation_def, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hcos_anti := Real.antitoneOn_cos ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  rwa [Real.cos_abs, Real.cos_pi_div_six] at hcos_anti
/-- **Joint intended-domain witness for the totally degenerate V1 operator on the unit disc.** -/
theorem degenerateV1_ball_intended_domain_witness :
    let Q : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ha₁ : MemLp (1 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 1
    let ha₂ : MemLp (0 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 0
    let hθm := contDiff_v1SampleOrientation.continuous.aestronglyMeasurable (μ := μQ Q)
    (∀ x : E2, Module.finrank ℝ (horizontalSubspace 1 0 v1SampleOrientation x) = 1) ∧
      (∃ x y : E2, x ∈ (Q : Set E2) ∧ y ∈ (Q : Set E2) ∧
        v1SampleOrientation x ≠ v1SampleOrientation y) ∧
      ∃ (f : Lp ℝ 2 (μQ Q)) (C_P : ℝ)
        (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
          C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθm φ‖)
        (hlip : LipschitzWith 1 (fderiv ℝ (horizEnergyFunctional Q ha₁ ha₂ hθm hP f)))
        (u : WeightedHorizSobolev0 Q ha₁ ha₂ hθm),
        u ≠ 0 ∧ IsMinOn (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) Set.univ u ∧
        (∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθm φ⟫_ℝ =
          ∫ x in (Q : Set E2), f x * φ x) ∧
        Tendsto (fun t ↦ steepestDescentFlow (horizEnergyFunctional Q ha₁ ha₂ hθm hP f) hlip t
          (0 : WeightedHorizSobolev0 Q ha₁ ha₂ hθm)) atTop (𝓝 u) := by
  intro Q ha₁ ha₂ hθm
  have hrank (x : E2) : Module.finrank ℝ (horizontalSubspace 1 0 v1SampleOrientation x) = 1 :=
    (finrank_horizontalSubspace_eq_one_iff 1 0 v1SampleOrientation x).mpr
      (Or.inl ⟨one_ne_zero, rfl⟩)
  have hnonconst : ∃ x y : E2, x ∈ (Q : Set E2) ∧ y ∈ (Q : Set E2) ∧
      v1SampleOrientation x ≠ v1SampleOrientation y := by
    refine ⟨0, (1 / 2 : ℝ) • horizVec1 0, mem_ball_self one_pos, ?_, ?_⟩
    · change (1 / 2 : ℝ) • horizVec1 0 ∈ Metric.ball 0 1
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_horizVec1]; norm_num
    · rw [v1SampleOrientation_def, v1SampleOrientation_def]
      simp only [PiLp.zero_apply, add_zero, Real.sin_zero, mul_zero, PiLp.smul_apply,
        horizVec1_apply_zero, Real.cos_zero, smul_eq_mul, mul_one, horizVec1_apply_one, ne_eq]
      exact (mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi]))).ne
  obtain ⟨φ₀, -, hint_pos⟩ := exists_testFunction_ball_integral_sq_pos
  let f : Lp ℝ 2 (μQ Q) := (memLp_testFunction_two Q φ₀).toLp (φ₀ : E2 → ℝ)
  obtain ⟨C_P, hP, -, -, -, -, -, hlip, u, ⟨hu_min, hu_pde, hu_flow⟩, -⟩ :=
    degenerateV1_parabolic_convergence_of_cos_ge (Q := Q) one_pos subset_rfl
      (contDiff_v1SampleOrientation.of_le (by simp)) (by positivity)
      (fun x _ ↦ sqrt_three_div_two_le_cos_v1SampleOrientation x) f
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hpde0 := hu_pde φ₀
    rw [hu0, inner_zero_left, ← inner_lp2_testFunctionToLp2 Q f φ₀,
      real_inner_self_eq_norm_sq, norm_testFunctionToLp2_sq] at hpde0; linarith
  exact ⟨hrank, hnonconst, f, C_P, hP, hlip, u, hu_ne, hu_min, hu_pde, hu_flow 0⟩

end Papers.arxiv_2206_06895
end
