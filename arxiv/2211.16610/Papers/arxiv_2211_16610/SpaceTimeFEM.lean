module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Finite Element Method with DLDC (`arXiv:2211.16610v1`)

Formalization of Section 3.1.2 (*Space Time Finite Element Method with DLDC*) and Appendix 1
(*Space-Time Finite Element Formulation for a 1D Elastic Bar*) from Sourav Saha, Chanwook Park,
Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, *Deep Learning Discrete Calculus (DLDC):
A Family of Discrete Numerical Methods by Universal Approximation for STEM Education to Frontier
Research*, `arXiv:2211.16610v1` (`DLDC_paper_new.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The spring-mass-damper
temporal finite element formulation and parameter identifiability (Section 3.1.2 and Appendix 2)
are formalized in `Papers.arxiv_2211_16610.SpringMassDamper`.

## Main declarations

* **1D Elastic Bar PDE, Space-Time Weak Form, and Appendix 1 Integration by Parts**:
  `Papers.arxiv_2211_16610.elasticBarResidual`,
  `Papers.arxiv_2211_16610.elasticBarWeakIntegral`,
  `Papers.arxiv_2211_16610.elasticBarPaperEqApp3`,
  `Papers.arxiv_2211_16610.elasticBarProductRuleIntegral`,
  `Papers.arxiv_2211_16610.elemStiffnessBar`, `Papers.arxiv_2211_16610.elemMassBar`,
  `Papers.arxiv_2211_16610.barSpaceBoundary`, `Papers.arxiv_2211_16610.barTimeBoundary`,
  `Papers.arxiv_2211_16610.elasticBarWeakIBP`,
  `Papers.arxiv_2211_16610.elasticBar_product_rule_integral_eq`,
  `Papers.arxiv_2211_16610.elasticBar_weak_ibp_eq`,
  `Papers.arxiv_2211_16610.erratum_eqApp3_counterexample`.
* **Linear Quadrilateral ($Q_1$) Space-Time Assembly, $\mathbf{A} = \mathbf{C}$, and SPD
  Invertibility**:
  `Papers.arxiv_2211_16610.temporalHatLeft`, `Papers.arxiv_2211_16610.temporalHatRight`,
  `Papers.arxiv_2211_16610.integral_temporalHat_mul`,
  `Papers.arxiv_2211_16610.integral_deriv_temporalHat_mul`,
  `Papers.arxiv_2211_16610.stfemBlockA`, `Papers.arxiv_2211_16610.stfemBlockB`,
  `Papers.arxiv_2211_16610.stfemBlockC`,
  `Papers.arxiv_2211_16610.stfemBlockA_eq_stfemBlockC`,
  `Papers.arxiv_2211_16610.stfem_tensor_element_integral`,
  `Papers.arxiv_2211_16610.stfemBlocks_eq_tensor_assembly`,
  `Papers.arxiv_2211_16610.stfemBlocks_tensor_assembly_linear_witness`,
  `Papers.arxiv_2211_16610.posDef_stfemBlockC`,
  `Papers.arxiv_2211_16610.isUnit_stfemBlockC`,
  `Papers.arxiv_2211_16610.posDef_and_isUnit_stfemBlockC_p1`.
* **Global $(N \times T)$ Block-Tridiagonal Sparsity and Second-Order ARNN Equivalence**:
  `Papers.arxiv_2211_16610.stfemSlidingWindow`,
  `Papers.arxiv_2211_16610.stfemGlobalMatrix`,
  `Papers.arxiv_2211_16610.stfemGlobalMatrix_mulVec_eq`,
  `Papers.arxiv_2211_16610.stfemGlobalMatrix_row_nnz_le`,
  `Papers.arxiv_2211_16610.arnnOrderP`, `Papers.arxiv_2211_16610.stfemARNNStep`,
  `Papers.arxiv_2211_16610.stfemARNNStep_eq_arnnOrderP`,
  `Papers.arxiv_2211_16610.stfemARNNNoisy`,
  `Papers.arxiv_2211_16610.stfemARNNNoisy_zero_noise`,
  `Papers.arxiv_2211_16610.stfemARNNNoisy_sub_eq_noise`,
  `Papers.arxiv_2211_16610.stfem_step_eq_arnn_iff`,
  `Papers.arxiv_2211_16610.stfemSlidingWindow_eq_iff_arnn`,
  `Papers.arxiv_2211_16610.stfemGlobalMatrix_mulVec_eq_iff_arnn`,
  `Papers.arxiv_2211_16610.stfemRollout`,
  `Papers.arxiv_2211_16610.stfemRollout_eq_iff_blockTridiag`.

## Source correspondence

* `DLDC_paper_new.tex` (`arXiv:2211.16610v1`):
  *  (lines 395–399): `elasticBarResidual`.
  * Line 401 and  (lines 401–424): `stfemSlidingWindow`,
    `stfemGlobalMatrix`, `stfemGlobalMatrix_mulVec_eq`, `stfemGlobalMatrix_row_nnz_le`,
    `stfemBlockA`, `stfemBlockB`, `stfemBlockC`, `stfemBlockA_eq_stfemBlockC`.
  *  (lines 428–432): `arnnOrderP`, `stfemARNNStep_eq_arnnOrderP`.
  *  (lines 436–453): `stfemARNNStep`, `stfem_step_eq_arnn_iff`.
  *  (lines 457–474): `stfemARNNNoisy`, `stfemARNNNoisy_zero_noise`,
    `stfemARNNNoisy_sub_eq_noise`.
  * Appendix 1 – (lines 685–748): `elasticBarWeakIntegral`,
    `elasticBarPaperEqApp3`, `elasticBarProductRuleIntegral`, `elemStiffnessBar`, `elemMassBar`,
    `barSpaceBoundary`, `barTimeBoundary`, `elasticBarWeakIBP`, `elasticBar_weak_ibp_eq`.

## Formalization notes

* **Statement discrepancy in Appendix 1,  (`DLDC_paper_new.tex`, lines 701–710,
  `arXiv:2211.16610v1`)**: The printed integrand replaces the spatial and temporal product-rule
  terms $\partial_x (\tilde{v}\,\partial_x u)$ and $\partial_t (\tilde{v}\,\partial_t u)$ with
  $\partial_x \tilde{v} \cdot \partial_x^2 u$ and $\partial_t \tilde{v} \cdot \partial_t^2 u$.
  `erratum_eqApp3_counterexample` constructs a smooth solution $u(x,t) = x^3 + 3xt^2$ and
  boundary-vanishing test function $v(x,t) = x(1-x)t(1-t)$ on $[0,1] \times [0,1]$ with
  $E = A = \rho = 1$ satisfying  (`elasticBarResidual = 0`),
  (`elasticBarWeakIntegral = 0`), and  (`elasticBarWeakIBP = 0`), while
  `elasticBarPaperEqApp3 1 1 1 0 1 1 v u = -1 / 6 ≠ 0`. The repaired product-rule identity
  `elasticBar_product_rule_integral_eq` proves  directly from .
-/

public section

namespace Papers.arxiv_2211_16610

open Matrix MeasureTheory Set
open scoped BigOperators ContDiff

/-! ### 1. 1D Elastic Bar PDE, Space-Time Weak Form, and Appendix 1 Erratum -/

section ElasticBarWeakForm

/-- Space-time strong-form residual for the forced 1D elastic bar:
`E * A * ∂²u/∂x² - ρ * A * ∂²u/∂t² + f(x, t)`. -/
noncomputable def elasticBarResidual (E A ρ : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  E * A * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
    ρ * A * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t + f x t
theorem elasticBarResidual_def (E A ρ : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    elasticBarResidual E A ρ f u x t =
      E * A * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
        ρ * A * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t + f x t := by rfl
@[simp, grind =] theorem elasticBarResidual_apply (E A ρ : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    elasticBarResidual E A ρ f u x t =
      E * A * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
        ρ * A * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t + f x t := by rfl

/-- Virtual-work space-time weak integral for the homogeneous 1D elastic bar:
`∫ t in 0..T, ∫ x in L..R, v(x, t) * (E A ∂²u/∂x² - ρ A ∂²u/∂t²)`. -/
noncomputable def elasticBarWeakIntegral (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in L..R, v x t * elasticBarResidual E A ρ (fun _ _ ↦ 0) u x t
theorem elasticBarWeakIntegral_def (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarWeakIntegral E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        v x t * elasticBarResidual E A ρ (fun _ _ ↦ 0) u x t := by rfl
@[simp, grind =] theorem elasticBarWeakIntegral_apply (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarWeakIntegral E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        v x t * elasticBarResidual E A ρ (fun _ _ ↦ 0) u x t := by rfl

/-- Space-time integral writing `∂_x v * ∂²_x u` and `∂_t v * ∂²_t u` in place of the
product-rule total derivatives `∂_x (v * ∂_x u)` and `∂_t (v * ∂_t u)`. -/
noncomputable def elasticBarPaperEqApp3 (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in L..R,
    (E * A * deriv (fun y ↦ v y t) x * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
      E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
      ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t +
      ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t)
theorem elasticBarPaperEqApp3_def (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarPaperEqApp3 E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        (E * A * deriv (fun y ↦ v y t) x * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
          E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t +
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t) := by rfl
@[simp, grind =] theorem elasticBarPaperEqApp3_apply (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarPaperEqApp3 E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        (E * A * deriv (fun y ↦ v y t) x * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
          E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t +
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t) := by rfl

/-- Product-rule intermediate space-time integral integrating
`E A (∂_x (v ∂_x u) - ∂_x v ∂_x u) - ρ A (∂_t (v ∂_t u) - ∂_t v ∂_t u)` over `[L, R] × [0, T]`. -/
noncomputable def elasticBarProductRuleIntegral (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in L..R,
    (E * A * deriv (fun y ↦ v y t * deriv (fun s ↦ u s t) y) x -
      E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
      ρ * A * deriv (fun τ ↦ v x τ * deriv (fun s ↦ u x s) τ) t +
      ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t)
theorem elasticBarProductRuleIntegral_def (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarProductRuleIntegral E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        (E * A * deriv (fun y ↦ v y t * deriv (fun s ↦ u s t) y) x -
          E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
          ρ * A * deriv (fun τ ↦ v x τ * deriv (fun s ↦ u x s) τ) t +
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t) := by rfl
@[simp, grind =]
theorem elasticBarProductRuleIntegral_apply (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarProductRuleIntegral E A ρ L R T v u =
      ∫ t in (0 : ℝ)..T, ∫ x in L..R,
        (E * A * deriv (fun y ↦ v y t * deriv (fun s ↦ u s t) y) x -
          E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
          ρ * A * deriv (fun τ ↦ v x τ * deriv (fun s ↦ u x s) τ) t +
          ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t) := by rfl

/-- Space-time stiffness bilinear form on `[x₀, x₁] × [t₀, t₁]`. -/
noncomputable def elemStiffnessBar (E A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∫ x in x₀..x₁, E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x
theorem elemStiffnessBar_def (E A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) :
    elemStiffnessBar E A x₀ x₁ t₀ t₁ v u =
      ∫ t in t₀..t₁, ∫ x in x₀..x₁,
        E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x := by rfl
@[simp, grind =] theorem elemStiffnessBar_apply (E A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) :
    elemStiffnessBar E A x₀ x₁ t₀ t₁ v u =
      ∫ t in t₀..t₁, ∫ x in x₀..x₁,
        E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x := by rfl

/-- Space-time mass bilinear form on `[x₀, x₁] × [t₀, t₁]`. -/
noncomputable def elemMassBar (ρ A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∫ x in x₀..x₁, ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t
theorem elemMassBar_def (ρ A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) :
    elemMassBar ρ A x₀ x₁ t₀ t₁ v u =
      ∫ t in t₀..t₁, ∫ x in x₀..x₁,
        ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t := by rfl
@[simp, grind =] theorem elemMassBar_apply (ρ A x₀ x₁ t₀ t₁ : ℝ) (v u : ℝ → ℝ → ℝ) :
    elemMassBar ρ A x₀ x₁ t₀ t₁ v u =
      ∫ t in t₀..t₁, ∫ x in x₀..x₁,
        ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t := by rfl

/-- Spatial boundary virtual-work integral at position `x` over `[0, T]`. -/
noncomputable def barSpaceBoundary (E A T : ℝ) (v u : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, E * A * v x t * deriv (fun y ↦ u y t) x
theorem barSpaceBoundary_def (E A T : ℝ) (v u : ℝ → ℝ → ℝ) (x : ℝ) :
    barSpaceBoundary E A T v u x =
      ∫ t in (0 : ℝ)..T, E * A * v x t * deriv (fun y ↦ u y t) x := by rfl
@[simp, grind =] theorem barSpaceBoundary_apply (E A T : ℝ) (v u : ℝ → ℝ → ℝ) (x : ℝ) :
    barSpaceBoundary E A T v u x =
      ∫ t in (0 : ℝ)..T, E * A * v x t * deriv (fun y ↦ u y t) x := by rfl

/-- Temporal boundary virtual-work integral at time `t` over `[L, R]`. -/
noncomputable def barTimeBoundary (ρ A L R : ℝ) (v u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in L..R, ρ * A * v x t * deriv (fun τ ↦ u x τ) t
theorem barTimeBoundary_def (ρ A L R : ℝ) (v u : ℝ → ℝ → ℝ) (t : ℝ) :
    barTimeBoundary ρ A L R v u t =
      ∫ x in L..R, ρ * A * v x t * deriv (fun τ ↦ u x τ) t := by rfl
@[simp, grind =] theorem barTimeBoundary_apply (ρ A L R : ℝ) (v u : ℝ → ℝ → ℝ) (t : ℝ) :
    barTimeBoundary ρ A L R v u t =
      ∫ x in L..R, ρ * A * v x t * deriv (fun τ ↦ u x τ) t := by rfl

/-- Integrated-by-parts space-time weak form:
`[∫_0^T EA v ∂_x u dt]_{x=L}^{x=R} - K - [∫_L^R ρA v ∂_t u dx]_{t=0}^{t=T} + M`. -/
noncomputable def elasticBarWeakIBP (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) : ℝ :=
  (barSpaceBoundary E A T v u R - barSpaceBoundary E A T v u L) -
    elemStiffnessBar E A L R 0 T v u -
    (barTimeBoundary ρ A L R v u T - barTimeBoundary ρ A L R v u 0) +
    elemMassBar ρ A L R 0 T v u
theorem elasticBarWeakIBP_def (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarWeakIBP E A ρ L R T v u =
      (barSpaceBoundary E A T v u R - barSpaceBoundary E A T v u L) -
        elemStiffnessBar E A L R 0 T v u -
        (barTimeBoundary ρ A L R v u T - barTimeBoundary ρ A L R v u 0) +
        elemMassBar ρ A L R 0 T v u := by rfl
@[simp, grind =] theorem elasticBarWeakIBP_apply (E A ρ L R T : ℝ) (v u : ℝ → ℝ → ℝ) :
    elasticBarWeakIBP E A ρ L R T v u =
      (barSpaceBoundary E A T v u R - barSpaceBoundary E A T v u L) -
        elemStiffnessBar E A L R 0 T v u -
        (barTimeBoundary ρ A L R v u T - barTimeBoundary ρ A L R v u 0) +
        elemMassBar ρ A L R 0 T v u := by rfl

private lemma contDiff_partial_left {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) f.uncurry) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f y p.2) p.1) := by
  have hf_swap : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun x y ↦ f y x).uncurry := by
    change ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (f.uncurry ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    exact hf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hfd_on : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y p.1) p.2) (univ ×ˢ univ) := by
    refine ContDiffOn.fderiv_right (f := fun x y ↦ f y x) isOpen_univ ?_
    simpa [Nat.cast_add, Nat.cast_one] using hf_swap.contDiffOn
  have hfd : ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y p.1) p.2) :=
    contDiffOn_univ.mp (by simpa using hfd_on)
  have hfd' : ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1) :=
    hfd.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  exact hfd'.clm_apply contDiff_const

private lemma contDiff_partial_right {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) f.uncurry) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) := by
  have hfd_on : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (f p.1) p.2) (univ ×ˢ univ) := by
    refine ContDiffOn.fderiv_right isOpen_univ ?_
    simpa [Nat.cast_add, Nat.cast_one] using hf.contDiffOn
  have hfd : ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (f p.1) p.2) :=
    contDiffOn_univ.mp (by simpa using hfd_on)
  exact hfd.clm_apply contDiff_const

/-- Pointwise product-rule equality turning `v ∂²_x u` and `v ∂²_t u` into the repaired
integrand of `elasticBarProductRuleIntegral` for smooth `u` and `v`. -/
theorem elasticBar_product_rule_pointwise (E A ρ : ℝ) {v u : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 v.uncurry) (hu : ContDiff ℝ 2 u.uncurry) (x t : ℝ) :
    v x t * elasticBarResidual E A ρ (fun _ _ ↦ 0) u x t =
      E * A * deriv (fun y ↦ v y t * deriv (fun s ↦ u s t) y) x -
        E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
        ρ * A * deriv (fun τ ↦ v x τ * deriv (fun s ↦ u x s) τ) t +
        ρ * A * deriv (fun τ ↦ v x τ) t * deriv (fun τ ↦ u x τ) t := by
  have hv_x : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hv_t : DifferentiableAt ℝ (v x) t :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
  have hux : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ u s t) y) :=
    (contDiff_partial_left (m := 1) hu).comp (contDiff_id.prodMk contDiff_const)
  have hut : ContDiff ℝ 1 (fun τ ↦ deriv (u x) τ) :=
    (contDiff_partial_right (m := 1) hu).comp (contDiff_const.prodMk contDiff_id)
  have hux_d : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u s t) y) x :=
    hux.differentiable one_ne_zero x
  have hut_d : DifferentiableAt ℝ (fun τ ↦ deriv (u x) τ) t :=
    hut.differentiable one_ne_zero t
  have hpx : deriv (fun y ↦ v y t * deriv (fun s ↦ u s t) y) x =
      deriv (fun y ↦ v y t) x * deriv (fun s ↦ u s t) x +
        v x t * deriv (fun y ↦ deriv (fun s ↦ u s t) y) x :=
    deriv_mul hv_x hux_d
  have hpt : deriv (fun τ ↦ v x τ * deriv (u x) τ) t =
      deriv (v x) t * deriv (u x) t + v x t * deriv (fun τ ↦ deriv (u x) τ) t :=
    deriv_mul hv_t hut_d
  rw [elasticBarResidual_apply, hpx, hpt]
  ring

/-- Product-rule space-time integral identity: `elasticBarWeakIntegral` equals
`elasticBarProductRuleIntegral` for `C^1` test functions `v` and `C^2` displacements `u`. -/
theorem elasticBar_product_rule_integral_eq (E A ρ L R T : ℝ) {v u : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 v.uncurry) (hu : ContDiff ℝ 2 u.uncurry) :
    elasticBarWeakIntegral E A ρ L R T v u =
      elasticBarProductRuleIntegral E A ρ L R T v u := by
  rw [elasticBarWeakIntegral_def, elasticBarProductRuleIntegral_def]
  congr 1; ext t; congr 1; ext x
  exact elasticBar_product_rule_pointwise E A ρ hv hu x t

private lemma integrableOn_prod_of_continuous {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    IntegrableOn f.uncurry (uIoc a b ×ˢ uIoc c d) := by
  have hcompact : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- **Exact Space-Time Integration by Parts**: for any `C^1` virtual displacement `v` and `C^2`
displacement `u`, the virtual-work double integral `elasticBarWeakIntegral` equals the
integrated-by-parts boundary and element-bilinear decomposition `elasticBarWeakIBP`. -/
theorem elasticBar_weak_ibp_eq (E A ρ L R T : ℝ) {v u : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 v.uncurry) (hu : ContDiff ℝ 2 u.uncurry) :
    elasticBarWeakIntegral E A ρ L R T v u = elasticBarWeakIBP E A ρ L R T v u := by
  have hux : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) :=
    contDiff_partial_left (m := 1) hu
  have hut : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) :=
    contDiff_partial_right (m := 1) hu
  have hvx : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ v y p.2) p.1) :=
    contDiff_partial_left (m := 0) hv
  have hvt : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) :=
    contDiff_partial_right (m := 0) hv
  have huxx : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun y ↦ u y p.2) s) p.1) :=
    contDiff_partial_left (f := fun x t ↦ deriv (fun y ↦ u y t) x) (m := 0) hux
  have hutt : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (u p.1) s) p.2) :=
    contDiff_partial_right (f := fun x t ↦ deriv (u x) t) (m := 0) hut
  let bx : ℝ → ℝ → ℝ := fun x t ↦ E * A * v x t * deriv (fun y ↦ u y t) x
  let kx : ℝ → ℝ → ℝ := fun x t ↦ E * A * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x
  let bt : ℝ → ℝ → ℝ := fun x t ↦ ρ * A * v x t * deriv (u x) t
  let mt : ℝ → ℝ → ℝ := fun x t ↦ ρ * A * deriv (v x) t * deriv (u x) t
  let ax : ℝ → ℝ → ℝ := fun x t ↦ E * A * v x t * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x
  let at_ : ℝ → ℝ → ℝ := fun x t ↦ ρ * A * v x t * deriv (fun s ↦ deriv (u x) s) t
  have hbx_cont : Continuous (Function.uncurry bx) :=
    (continuous_const.mul hv.continuous).mul hux.continuous
  have hbt_cont : Continuous (Function.uncurry bt) :=
    (continuous_const.mul hv.continuous).mul hut.continuous
  have hkx_cont : Continuous (Function.uncurry kx) :=
    (continuous_const.mul hvx.continuous).mul hux.continuous
  have hmt_cont : Continuous (Function.uncurry mt) :=
    (continuous_const.mul hvt.continuous).mul hut.continuous
  have hax_cont : Continuous (Function.uncurry ax) :=
    (continuous_const.mul hv.continuous).mul huxx.continuous
  have hat_cont : Continuous (Function.uncurry at_) :=
    (continuous_const.mul hv.continuous).mul hutt.continuous
  have hsplit : elasticBarWeakIntegral E A ρ L R T v u =
      (∫ t in (0 : ℝ)..T, ∫ x in L..R, ax x t) -
        (∫ t in (0 : ℝ)..T, ∫ x in L..R, at_ x t) := by
    rw [elasticBarWeakIntegral_def]
    have hpt : ∀ t x, v x t * elasticBarResidual E A ρ (fun _ _ ↦ 0) u x t = ax x t - at_ x t := by
      intro t x; simp only [elasticBarResidual_apply, ax, at_]; ring
    simp_rw [hpt]
    have hsub_x : ∀ t, ∫ x in L..R, (ax x t - at_ x t) =
        (∫ x in L..R, ax x t) - ∫ x in L..R, at_ x t := fun t ↦
      intervalIntegral.integral_sub
        ((hax_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable L R)
        ((hat_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable L R)
    simp_rw [hsub_x]
    exact intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun t x ↦ ax x t) (hax_cont.comp continuous_swap) L R).intervalIntegrable 0 T)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun t x ↦ at_ x t) (hat_cont.comp continuous_swap) L R).intervalIntegrable 0 T)
  have hibp_x : ∀ t, ∫ x in L..R, ax x t =
      (bx R t - bx L t) - ∫ x in L..R, kx x t := fun t ↦ by
    have hv_d : ∀ x ∈ uIcc L R, HasDerivAt (fun y ↦ E * A * v y t)
        (E * A * deriv (fun y ↦ v y t) x) x := fun x _ ↦
      ((hv.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero x).hasDerivAt.const_mul (E * A)
    have hu_d : ∀ x ∈ uIcc L R, HasDerivAt (fun y ↦ deriv (fun s ↦ u s t) y)
        (deriv (fun s ↦ deriv (fun y ↦ u y t) s) x) x := fun x _ ↦
      ((hux.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
    have hv_int :
        IntervalIntegrable (fun x ↦ E * A * deriv (fun y ↦ v y t) x) volume L R :=
      (continuous_const.mul
        (hvx.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable L R
    have hu_int :
        IntervalIntegrable (fun x ↦ deriv (fun s ↦ deriv (fun y ↦ u y t) s) x) volume L R :=
      (huxx.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable L R
    simpa [ax, bx, kx, mul_assoc] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_d hu_d hv_int hu_int
  have hibp_t : ∀ x, ∫ t in (0 : ℝ)..T, at_ x t =
      (bt x T - bt x 0) - ∫ t in (0 : ℝ)..T, mt x t := fun x ↦ by
    have hv_d : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun τ ↦ ρ * A * v x τ)
        (ρ * A * deriv (v x) t) t := fun t _ ↦
      ((hv.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero t).hasDerivAt.const_mul (ρ * A)
    have hu_d : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun τ ↦ deriv (u x) τ)
        (deriv (fun s ↦ deriv (u x) s) t) t := fun t _ ↦
      ((hut.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t).hasDerivAt
    have hv_int : IntervalIntegrable (fun t ↦ ρ * A * deriv (v x) t) volume 0 T :=
      (continuous_const.mul
        (hvt.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T
    have hu_int :
        IntervalIntegrable (fun t ↦ deriv (fun s ↦ deriv (u x) s) t) volume 0 T :=
      (hutt.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
    simpa [at_, bt, mt, mul_assoc] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_d hu_d hv_int hu_int
  have hterm1 : (∫ t in (0 : ℝ)..T, ∫ x in L..R, ax x t) =
      (barSpaceBoundary E A T v u R - barSpaceBoundary E A T v u L) -
        elemStiffnessBar E A L R 0 T v u := by
    simp_rw [hibp_x]
    have hbxR_int : IntervalIntegrable (fun t ↦ bx R t) volume 0 T :=
      (hbx_cont.comp (continuous_const.prodMk continuous_id :
        Continuous fun t ↦ (R, t))).intervalIntegrable 0 T
    have hbxL_int : IntervalIntegrable (fun t ↦ bx L t) volume 0 T :=
      (hbx_cont.comp (continuous_const.prodMk continuous_id :
        Continuous fun t ↦ (L, t))).intervalIntegrable 0 T
    have hkx_int : IntervalIntegrable (fun t ↦ ∫ x in L..R, kx x t) volume 0 T :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun t x ↦ kx x t) (hkx_cont.comp continuous_swap) L R).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub (hbxR_int.sub hbxL_int) hkx_int,
      intervalIntegral.integral_sub hbxR_int hbxL_int]
    rfl
  have hterm2 : (∫ t in (0 : ℝ)..T, ∫ x in L..R, at_ x t) =
      (barTimeBoundary ρ A L R v u T - barTimeBoundary ρ A L R v u 0) -
        elemMassBar ρ A L R 0 T v u := by
    have hswap_at : (∫ t in (0 : ℝ)..T, ∫ x in L..R, at_ x t) =
        ∫ x in L..R, ∫ t in (0 : ℝ)..T, at_ x t :=
      (MeasureTheory.intervalIntegral_intervalIntegral_swap
        (integrableOn_prod_of_continuous hat_cont)).symm
    have hswap_mt : (∫ t in (0 : ℝ)..T, ∫ x in L..R, mt x t) =
        ∫ x in L..R, ∫ t in (0 : ℝ)..T, mt x t :=
      (MeasureTheory.intervalIntegral_intervalIntegral_swap
        (integrableOn_prod_of_continuous hmt_cont)).symm
    rw [hswap_at]
    simp_rw [hibp_t]
    have hbtT_int : IntervalIntegrable (fun x ↦ bt x T) volume L R :=
      (hbt_cont.comp (continuous_id.prodMk continuous_const :
        Continuous fun x ↦ (x, T))).intervalIntegrable L R
    have hbt0_int : IntervalIntegrable (fun x ↦ bt x 0) volume L R :=
      (hbt_cont.comp (continuous_id.prodMk continuous_const :
        Continuous fun x ↦ (x, (0 : ℝ)))).intervalIntegrable L R
    have hmt_int : IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, mt x t) volume L R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x t ↦ mt x t) hmt_cont 0 T).intervalIntegrable L R
    rw [intervalIntegral.integral_sub (hbtT_int.sub hbt0_int) hmt_int,
      intervalIntegral.integral_sub hbtT_int hbt0_int, ← hswap_mt]
    rfl
  rw [hsplit, hterm1, hterm2, elasticBarWeakIBP_def]
  ring

private lemma hasDerivAt_poly_x3_3xt2 (t x : ℝ) :
    HasDerivAt (fun y ↦ y ^ 3 + 3 * y * t ^ 2) (3 * x ^ 2 + 3 * t ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun y : ℝ ↦ 3 * y * t ^ 2) (3 * t ^ 2) x :=
    (((hasDerivAt_id x).const_mul 3).mul_const (t ^ 2)).congr_deriv (by ring)
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_poly_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ x ^ 3 + 3 * x * τ ^ 2) (6 * x * t) t := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ x ^ 3) 0 t := hasDerivAt_const t _
  have h2 : HasDerivAt (fun τ : ℝ ↦ 3 * x * τ ^ 2) (3 * x * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (3 * x))
  exact (h1.add h2).congr_deriv (by ring) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_test_x (t x : ℝ) :
    HasDerivAt (fun y ↦ y * (1 - y) * t * (1 - t)) ((1 - 2 * x) * t * (1 - t)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 * (1 - x) + x * (0 - 1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
  exact (h1.mul_const (t * (1 - t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by ring) |>.congr_deriv (by ring)

private lemma hasDerivAt_test_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ x * (1 - x) * τ * (1 - τ)) (x * (1 - x) * (1 - 2 * t)) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ * (1 - τ)) (1 * (1 - t) + t * (0 - 1)) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
  exact (h1.const_mul (x * (1 - x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)

private lemma integral_poly3_unit (c0 c1 c2 c3 : ℝ) :
    (∫ x in (0 : ℝ)..1, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ c0 * y + (c1 / 2) * y ^ 2 + (c2 / 3) * y ^ 3 + (c3 / 4) * y ^ 4)
        (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) x := fun x _ ↦ by
    have hd1 := (hasDerivAt_id x).const_mul c0
    have hd2 := (hasDerivAt_pow 2 x).const_mul (c1 / 2)
    have hd3 := (hasDerivAt_pow 3 x).const_mul (c2 / 3)
    have hd4 := (hasDerivAt_pow 4 x).const_mul (c3 / 4)
    exact (((hd1.add hd2).add hd3).add hd4).congr_deriv (by ring)
  have hcont : Continuous (fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  ring

/-- **Counterexample to `elasticBarPaperEqApp3`**: for `E = A = ρ = 1`, `L = 0`, `R = 1`, `T = 1`,
the harmonic polynomial wave solution `u x t = x ^ 3 + 3 * x * t ^ 2` satisfies the strong wave
equation (`elasticBarResidual = 0`), `elasticBarWeakIntegral = 0`, and `elasticBarWeakIBP = 0`
for the smooth boundary-vanishing test displacement `v x t = x * (1 - x) * t * (1 - t)`, whereas
`elasticBarPaperEqApp3 1 1 1 0 1 1 v u` evaluates to `-1 / 6 ≠ 0`. -/
theorem erratum_eqApp3_counterexample :
    let u : ℝ → ℝ → ℝ := fun x t ↦ x ^ 3 + 3 * x * t ^ 2
    let v : ℝ → ℝ → ℝ := fun x t ↦ x * (1 - x) * t * (1 - t)
    (∀ x t, elasticBarResidual 1 1 1 (fun _ _ ↦ 0) u x t = 0) ∧
      (∀ t, v 0 t = 0 ∧ v 1 t = 0) ∧
      (∀ x, v x 0 = 0 ∧ v x 1 = 0) ∧
      elasticBarWeakIntegral 1 1 1 0 1 1 v u = 0 ∧
      elasticBarWeakIBP 1 1 1 0 1 1 v u = 0 ∧
      elasticBarPaperEqApp3 1 1 1 0 1 1 v u = -1 / 6 ∧
      elasticBarPaperEqApp3 1 1 1 0 1 1 v u ≠ 0 := by
  intro u v
  have hux : ∀ t x, deriv (fun y ↦ u y t) x = 3 * x ^ 2 + 3 * t ^ 2 := fun t x ↦
    (hasDerivAt_poly_x3_3xt2 t x).deriv
  have huxx : ∀ t x, deriv (fun s ↦ deriv (fun y ↦ u y t) s) x = 6 * x := fun t x ↦ by
    have hfun : (fun s ↦ deriv (fun y ↦ u y t) s) = fun s ↦ 3 * s ^ 2 + 3 * t ^ 2 :=
      funext (hux t)
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 + 3 * t ^ 2) (3 * (↑2 * x ^ (2 - 1)) + 0) x :=
      ((hasDerivAt_pow 2 x).const_mul 3).add (hasDerivAt_const x (3 * t ^ 2))
    rw [hd.deriv]; norm_num; ring
  have hut : ∀ x t, deriv (u x) t = 6 * x * t := fun x t ↦ (hasDerivAt_poly_t x t).deriv
  have hutt : ∀ x t, deriv (fun s ↦ deriv (u x) s) t = 6 * x := fun x t ↦ by
    have hfun : (fun s ↦ deriv (u x) s) = fun s ↦ 6 * x * s := funext (hut x)
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 6 * x * s) (6 * x * 1) t :=
      (hasDerivAt_id t).const_mul (6 * x)
    rw [hd.deriv]; ring
  have hvx : ∀ t x, deriv (fun y ↦ v y t) x = (1 - 2 * x) * t * (1 - t) := fun t x ↦
    (hasDerivAt_test_x t x).deriv
  have hvt : ∀ x t, deriv (v x) t = x * (1 - x) * (1 - 2 * t) := fun x t ↦
    (hasDerivAt_test_t x t).deriv
  have hres : ∀ x t, elasticBarResidual 1 1 1 (fun _ _ ↦ 0) u x t = 0 := fun x t ↦ by
    simp only [elasticBarResidual_apply, huxx t x, hutt x t]; ring
  have hvx_bd : ∀ t, v 0 t = 0 ∧ v 1 t = 0 := fun t ↦ by simp [v]
  have hvt_bd : ∀ x, v x 0 = 0 ∧ v x 1 = 0 := fun x ↦ by simp [v]
  have hweak : elasticBarWeakIntegral 1 1 1 0 1 1 v u = 0 := by
    rw [elasticBarWeakIntegral_def]
    have hint : ∀ t, ∫ x in (0 : ℝ)..1,
        v x t * elasticBarResidual 1 1 1 (fun _ _ ↦ 0) u x t = 0 := fun t ↦ by
      simp_rw [hres _ t, mul_zero]; exact intervalIntegral.integral_zero
    simp_rw [hint]; exact intervalIntegral.integral_zero
  have hv_cd : ContDiff ℝ 1 v.uncurry := by
    have h : v.uncurry = fun p : ℝ × ℝ ↦ p.1 * (1 - p.1) * p.2 * (1 - p.2) := rfl
    rw [h]
    exact ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul contDiff_snd).mul
      (contDiff_const.sub contDiff_snd)
  have hu_cd : ContDiff ℝ 2 u.uncurry := by
    have h : u.uncurry = fun p : ℝ × ℝ ↦ p.1 ^ 3 + 3 * p.1 * p.2 ^ 2 := rfl
    rw [h]
    exact (contDiff_fst.pow 3).add ((contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2))
  have hibp : elasticBarWeakIBP 1 1 1 0 1 1 v u = 0 := by
    rw [← elasticBar_weak_ibp_eq 1 1 1 0 1 1 hv_cd hu_cd, hweak]
  have happ3 : elasticBarPaperEqApp3 1 1 1 0 1 1 v u = -1 / 6 := by
    rw [elasticBarPaperEqApp3_def]
    have hint_x : ∀ t : ℝ,
        (∫ x in (0 : ℝ)..1,
          (1 * 1 * deriv (fun y ↦ v y t) x * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
            1 * 1 * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
            1 * 1 * deriv (fun τ ↦ v x τ) t * deriv (fun s ↦ deriv (u x) s) t +
            1 * 1 * deriv (fun τ ↦ v x τ) t * deriv (u x) t)) =
          -(1 / 2) * t ^ 2 + t - 1 / 2 := fun t ↦ by
      have hpoly :
          (fun x ↦
            1 * 1 * deriv (fun y ↦ v y t) x * deriv (fun s ↦ deriv (fun y ↦ u y t) s) x -
              1 * 1 * deriv (fun y ↦ v y t) x * deriv (fun y ↦ u y t) x -
              1 * 1 * deriv (fun τ ↦ v x τ) t * deriv (fun s ↦ deriv (u x) s) t +
              1 * 1 * deriv (fun τ ↦ v x τ) t * deriv (u x) t) =
            fun x ↦
              (3 * t ^ 4 - 3 * t ^ 3) +
                (-6 * t ^ 4 + 6 * t ^ 3 - 6 * t ^ 2 + 6 * t) * x +
                (3 * t ^ 2 + 3 * t - 6) * x ^ 2 +
                (6 * t ^ 2 - 12 * t + 6) * x ^ 3 := by
        ext x; rw [hvx t x, huxx t x, hux t x, hvt x t, hutt x t, hut x t]; ring
      rw [hpoly, integral_poly3_unit]
      ring
    simp_rw [hint_x]
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ -(1 / 6) * τ ^ 3 + (1 / 2) * τ ^ 2 - (1 / 2) * τ)
          (-(1 / 2) * t ^ 2 + t - 1 / 2) t := fun t _ ↦ by
      have hd3 := (hasDerivAt_pow 3 t).const_mul (-(1 / 6 : ℝ))
      have hd2 := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      have hd1 := (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      exact ((hd3.add hd2).sub hd1).congr_deriv (by ring)
    have hcont_t : Continuous (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + t - 1 / 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t (hcont_t.intervalIntegrable 0 1)]
    norm_num
  refine ⟨hres, hvx_bd, hvt_bd, hweak, hibp, happ3, ?_⟩
  rw [happ3]; norm_num

end ElasticBarWeakForm

/-! ### 2. `Q_1` Space-Time Assembly, `A = C`, and SPD Invertibility -/

section SpaceTimeQ1Assembly

/-- Left linear temporal hat function `(t₁ - t) / (t₁ - t₀)` on `[t₀, t₁]`. -/
noncomputable def temporalHatLeft (t₀ t₁ t : ℝ) : ℝ := (t₁ - t) / (t₁ - t₀)
theorem temporalHatLeft_def (t₀ t₁ t : ℝ) :
    temporalHatLeft t₀ t₁ t = (t₁ - t) / (t₁ - t₀) := by rfl
@[simp, grind =] theorem temporalHatLeft_apply (t₀ t₁ t : ℝ) :
    temporalHatLeft t₀ t₁ t = (t₁ - t) / (t₁ - t₀) := by rfl

/-- Right linear temporal hat function `(t - t₀) / (t₁ - t₀)` on `[t₀, t₁]`. -/
noncomputable def temporalHatRight (t₀ t₁ t : ℝ) : ℝ := (t - t₀) / (t₁ - t₀)
theorem temporalHatRight_def (t₀ t₁ t : ℝ) :
    temporalHatRight t₀ t₁ t = (t - t₀) / (t₁ - t₀) := by rfl
@[simp, grind =] theorem temporalHatRight_apply (t₀ t₁ t : ℝ) :
    temporalHatRight t₀ t₁ t = (t - t₀) / (t₁ - t₀) := by rfl

/-- Derivative of `temporalHatLeft t₀ t₁` at `t` equals `-(t₁ - t₀)⁻¹`. -/
theorem deriv_temporalHatLeft (t₀ t₁ t : ℝ) :
    deriv (temporalHatLeft t₀ t₁) t = -(t₁ - t₀)⁻¹ := by
  have h : temporalHatLeft t₀ t₁ = fun τ ↦ (t₁ - τ) / (t₁ - t₀) :=
    funext (temporalHatLeft_apply t₀ t₁)
  rw [h]
  exact (((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).div_const
    (t₁ - t₀)).congr_deriv (by ring) |>.deriv

/-- Derivative of `temporalHatRight t₀ t₁` at `t` equals `(t₁ - t₀)⁻¹`. -/
theorem deriv_temporalHatRight (t₀ t₁ t : ℝ) :
    deriv (temporalHatRight t₀ t₁) t = (t₁ - t₀)⁻¹ := by
  have h : temporalHatRight t₀ t₁ = fun τ ↦ (τ - t₀) / (t₁ - t₀) :=
    funext (temporalHatRight_apply t₀ t₁)
  rw [h]
  exact (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).div_const
    (t₁ - t₀)).congr_deriv (by ring) |>.deriv

private lemma contDiff_temporalHatLeft (t₀ t₁ : ℝ) :
    ContDiff ℝ 1 (temporalHatLeft t₀ t₁) := by
  have h : temporalHatLeft t₀ t₁ = fun τ ↦ (t₁ - τ) / (t₁ - t₀) :=
    funext (temporalHatLeft_apply t₀ t₁)
  rw [h]
  exact (contDiff_const.sub contDiff_id).div_const (t₁ - t₀)

private lemma contDiff_temporalHatRight (t₀ t₁ : ℝ) :
    ContDiff ℝ 1 (temporalHatRight t₀ t₁) := by
  have h : temporalHatRight t₀ t₁ = fun τ ↦ (τ - t₀) / (t₁ - t₀) :=
    funext (temporalHatRight_apply t₀ t₁)
  rw [h]
  exact (contDiff_id.sub contDiff_const).div_const (t₁ - t₀)

private lemma integral_temporalHat_poly (t₀ t₁ c₂ c₁ c₀ : ℝ) (ht : t₀ ≠ t₁) :
    (∫ t in t₀..t₁,
      c₂ * ((t - t₀) / (t₁ - t₀)) ^ 2 + c₁ * ((t - t₀) / (t₁ - t₀)) + c₀) =
      (t₁ - t₀) * (c₂ / 3 + c₁ / 2 + c₀) := by
  have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  let u : ℝ → ℝ := fun t ↦ (t - t₀) / (t₁ - t₀)
  let F : ℝ → ℝ := fun t ↦ (t₁ - t₀) * (c₂ / 3 * u t ^ 3 + c₁ / 2 * u t ^ 2 + c₀ * u t)
  have hu : ∀ t, HasDerivAt u (t₁ - t₀)⁻¹ t := fun t ↦
    (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).div_const (t₁ - t₀)).congr_deriv (by ring)
  have hderiv : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt F (c₂ * u t ^ 2 + c₁ * u t + c₀) t := fun t _ ↦ by
    have hd3 := ((hu t).pow 3).const_mul (c₂ / 3)
    have hd2 := ((hu t).pow 2).const_mul (c₁ / 2)
    have hd1 := (hu t).const_mul c₀
    have hsum := ((hd3.add hd2).add hd1).const_mul (t₁ - t₀)
    refine hsum.congr_deriv ?_
    simp only [Nat.cast_ofNat]; field_simp [hdt]; ring
  have hcont : Continuous (fun t ↦ c₂ * u t ^ 2 + c₁ * u t + c₀) := by
    have hucont : Continuous u := (continuous_id.sub continuous_const).div_const _
    exact ((continuous_const.mul (hucont.pow 2)).add (continuous_const.mul hucont)).add
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t₁)]
  simp only [F, u, sub_self, zero_div, div_self hdt]; ring

/-- Exact `L²` inner products of the 1D temporal hat basis functions on `[t₀, t₀ + Δt]`:
`∫ φ_L φ_L = Δt / 3`, `∫ φ_L φ_R = Δt / 6`, `∫ φ_R φ_R = Δt / 3`. -/
theorem integral_temporalHat_mul {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) :
    (∫ t in t₀..(t₀ + Δt), temporalHatLeft t₀ (t₀ + Δt) t * temporalHatLeft t₀ (t₀ + Δt) t) =
        Δt / 3 ∧
      (∫ t in t₀..(t₀ + Δt),
        temporalHatLeft t₀ (t₀ + Δt) t * temporalHatRight t₀ (t₀ + Δt) t) = Δt / 6 ∧
      (∫ t in t₀..(t₀ + Δt),
        temporalHatRight t₀ (t₀ + Δt) t * temporalHatRight t₀ (t₀ + Δt) t) = Δt / 3 := by
  have hne : t₀ ≠ t₀ + Δt := fun h ↦ hΔt (by linarith)
  have hsub : (t₀ + Δt) - t₀ = Δt := by ring
  have hL : ∀ t, temporalHatLeft t₀ (t₀ + Δt) t =
      1 - (t - t₀) / ((t₀ + Δt) - t₀) := fun t ↦ by
    rw [temporalHatLeft_apply]; field_simp [hsub, hΔt]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hf : (fun t ↦ temporalHatLeft t₀ (t₀ + Δt) t * temporalHatLeft t₀ (t₀ + Δt) t) =
        fun t ↦ 1 * ((t - t₀) / ((t₀ + Δt) - t₀)) ^ 2 +
          (-2) * ((t - t₀) / ((t₀ + Δt) - t₀)) + 1 := by ext t; rw [hL t]; ring
    rw [hf, integral_temporalHat_poly _ _ _ _ _ hne, hsub]; ring
  · have hf : (fun t ↦ temporalHatLeft t₀ (t₀ + Δt) t * temporalHatRight t₀ (t₀ + Δt) t) =
        fun t ↦ (-1) * ((t - t₀) / ((t₀ + Δt) - t₀)) ^ 2 +
          1 * ((t - t₀) / ((t₀ + Δt) - t₀)) + 0 := by
      ext t; rw [hL t, temporalHatRight_apply]; ring
    rw [hf, integral_temporalHat_poly _ _ _ _ _ hne, hsub]; ring
  · have hf : (fun t ↦ temporalHatRight t₀ (t₀ + Δt) t * temporalHatRight t₀ (t₀ + Δt) t) =
        fun t ↦ 1 * ((t - t₀) / ((t₀ + Δt) - t₀)) ^ 2 +
          0 * ((t - t₀) / ((t₀ + Δt) - t₀)) + 0 := by
      ext t; rw [temporalHatRight_apply]; ring
    rw [hf, integral_temporalHat_poly _ _ _ _ _ hne, hsub]; ring

/-- Exact `H¹` derivative inner products of the 1D temporal hat basis functions on `[t₀, t₀ + Δt]`:
`∫ φ_L' φ_L' = 1 / Δt`, `∫ φ_L' φ_R' = -1 / Δt`, `∫ φ_R' φ_R' = 1 / Δt`. -/
theorem integral_deriv_temporalHat_mul {t₀ Δt : ℝ} (hΔt : Δt ≠ 0) :
    (∫ t in t₀..(t₀ + Δt),
        deriv (temporalHatLeft t₀ (t₀ + Δt)) t * deriv (temporalHatLeft t₀ (t₀ + Δt)) t) =
        1 / Δt ∧
      (∫ t in t₀..(t₀ + Δt),
        deriv (temporalHatLeft t₀ (t₀ + Δt)) t * deriv (temporalHatRight t₀ (t₀ + Δt)) t) =
        -1 / Δt ∧
      (∫ t in t₀..(t₀ + Δt),
        deriv (temporalHatRight t₀ (t₀ + Δt)) t * deriv (temporalHatRight t₀ (t₀ + Δt)) t) =
        1 / Δt := by
  have hsub : (t₀ + Δt) - t₀ = Δt := by ring
  simp_rw [deriv_temporalHatLeft, deriv_temporalHatRight, intervalIntegral.integral_const,
    smul_eq_mul, hsub]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hΔt]

/-- Sub-diagonal space-time block matrix `A = (Δt / 6) K_x + (1 / Δt) M_x` coupling `u^{t-1}`
into the time-`t` weak equations. -/
noncomputable def stfemBlockA {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (Δt / 6) • Kx + (1 / Δt) • Mx
theorem stfemBlockA_def {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    stfemBlockA Δt Kx Mx = (Δt / 6) • Kx + (1 / Δt) • Mx := by rfl
@[simp, grind =] theorem stfemBlockA_apply {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : stfemBlockA Δt Kx Mx i j = (Δt / 6) * Kx i j + (1 / Δt) * Mx i j := by rfl

/-- Diagonal space-time block matrix `B = (2 * Δt / 3) K_x - (2 / Δt) M_x` acting on `u^t`
in the time-`t` weak equations. -/
noncomputable def stfemBlockB {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2 * Δt / 3) • Kx - (2 / Δt) • Mx
theorem stfemBlockB_def {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    stfemBlockB Δt Kx Mx = (2 * Δt / 3) • Kx - (2 / Δt) • Mx := by rfl
@[simp, grind =] theorem stfemBlockB_apply {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    stfemBlockB Δt Kx Mx i j = (2 * Δt / 3) * Kx i j - (2 / Δt) * Mx i j := by rfl

/-- Super-diagonal space-time block matrix `C = (Δt / 6) K_x + (1 / Δt) M_x` coupling `u^{t+1}`
into the time-`t` weak equations. -/
noncomputable def stfemBlockC {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (Δt / 6) • Kx + (1 / Δt) • Mx
theorem stfemBlockC_def {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    stfemBlockC Δt Kx Mx = (Δt / 6) • Kx + (1 / Δt) • Mx := by rfl
@[simp, grind =] theorem stfemBlockC_apply {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : stfemBlockC Δt Kx Mx i j = (Δt / 6) * Kx i j + (1 / Δt) * Mx i j := by rfl

/-- Symmetry of the undamped elastic bar space-time blocks: `stfemBlockA = stfemBlockC`. -/
theorem stfemBlockA_eq_stfemBlockC {N : ℕ} (Δt : ℝ) (Kx Mx : Matrix (Fin N) (Fin N) ℝ) :
    stfemBlockA Δt Kx Mx = stfemBlockC Δt Kx Mx := by rfl

/-- Tensor-product space-time Galerkin assembly of `elemStiffnessBar - elemMassBar` on
`Q_1` tensor-product shape functions `φ₁(x) ψ₁(t)` and `φ₂(x) ψ₂(t)` over `[L, R] × [t₀, t₁]`
matches the exact temporal hat inner products combined with spatial stiffness and mass
integrals. -/
theorem stfem_tensor_element_integral {E A ρ L R t₀ t₁ : ℝ}
    {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂) :
    elemStiffnessBar E A L R t₀ t₁ (fun x t ↦ φ₁ x * ψ₁ t) (fun x t ↦ φ₂ x * ψ₂ t) -
        elemMassBar ρ A L R t₀ t₁ (fun x t ↦ φ₁ x * ψ₁ t) (fun x t ↦ φ₂ x * ψ₂ t) =
      (∫ t in t₀..t₁, ψ₁ t * ψ₂ t) * (∫ x in L..R, E * A * deriv φ₁ x * deriv φ₂ x) -
        (∫ t in t₀..t₁, deriv ψ₁ t * deriv ψ₂ t) * (∫ x in L..R, ρ * A * φ₁ x * φ₂ x) := by
  have hdx1 : ∀ t x, deriv (fun y ↦ φ₁ y * ψ₁ t) x = deriv φ₁ x * ψ₁ t := fun t x ↦
    deriv_mul_const (hφ₁.differentiable one_ne_zero x) (ψ₁ t)
  have hdx2 : ∀ t x, deriv (fun y ↦ φ₂ y * ψ₂ t) x = deriv φ₂ x * ψ₂ t := fun t x ↦
    deriv_mul_const (hφ₂.differentiable one_ne_zero x) (ψ₂ t)
  have hdt1 : ∀ x t, deriv (fun τ ↦ φ₁ x * ψ₁ τ) t = φ₁ x * deriv ψ₁ t := fun x t ↦
    deriv_const_mul (φ₁ x) (hψ₁.differentiable one_ne_zero t)
  have hdt2 : ∀ x t, deriv (fun τ ↦ φ₂ x * ψ₂ τ) t = φ₂ x * deriv ψ₂ t := fun x t ↦
    deriv_const_mul (φ₂ x) (hψ₂.differentiable one_ne_zero t)
  have hk : elemStiffnessBar E A L R t₀ t₁ (fun x t ↦ φ₁ x * ψ₁ t) (fun x t ↦ φ₂ x * ψ₂ t) =
      (∫ t in t₀..t₁, ψ₁ t * ψ₂ t) * (∫ x in L..R, E * A * deriv φ₁ x * deriv φ₂ x) := by
    rw [elemStiffnessBar_def]
    have hpt : ∀ t, (∫ x in L..R, E * A * deriv (fun y ↦ φ₁ y * ψ₁ t) x *
        deriv (fun y ↦ φ₂ y * ψ₂ t) x) =
        (ψ₁ t * ψ₂ t) * (∫ x in L..R, E * A * deriv φ₁ x * deriv φ₂ x) := fun t ↦ by
      have heq : (fun x ↦ E * A * deriv (fun y ↦ φ₁ y * ψ₁ t) x *
          deriv (fun y ↦ φ₂ y * ψ₂ t) x) =
          fun x ↦ (ψ₁ t * ψ₂ t) * (E * A * deriv φ₁ x * deriv φ₂ x) := by
        ext x; rw [hdx1 t x, hdx2 t x]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    simp_rw [hpt, intervalIntegral.integral_mul_const]
  have hm : elemMassBar ρ A L R t₀ t₁ (fun x t ↦ φ₁ x * ψ₁ t) (fun x t ↦ φ₂ x * ψ₂ t) =
      (∫ t in t₀..t₁, deriv ψ₁ t * deriv ψ₂ t) * (∫ x in L..R, ρ * A * φ₁ x * φ₂ x) := by
    rw [elemMassBar_def]
    have hpt : ∀ t, (∫ x in L..R, ρ * A * deriv (fun τ ↦ φ₁ x * ψ₁ τ) t *
        deriv (fun τ ↦ φ₂ x * ψ₂ τ) t) =
        (deriv ψ₁ t * deriv ψ₂ t) * (∫ x in L..R, ρ * A * φ₁ x * φ₂ x) := fun t ↦ by
      have heq : (fun x ↦ ρ * A * deriv (fun τ ↦ φ₁ x * ψ₁ τ) t *
          deriv (fun τ ↦ φ₂ x * ψ₂ τ) t) =
          fun x ↦ (deriv ψ₁ t * deriv ψ₂ t) * (ρ * A * φ₁ x * φ₂ x) := by
        ext x; rw [hdt1 x t, hdt2 x t]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    simp_rw [hpt, intervalIntegral.integral_mul_const]
  rw [hk, hm]

/-- Exact verification that `stfemBlockA`, `stfemBlockB`, `stfemBlockC` arise from assembling
the two-slab space-time element integrals `elemStiffnessBar - elemMassBar` over `[t - Δt, t]`
and `[t, t + Δt]` using `temporalHatLeft` / `temporalHatRight` and spatial basis `φ`. -/
theorem stfemBlocks_eq_tensor_assembly {N : ℕ} {E A ρ L R t Δt : ℝ} (hΔt : Δt ≠ 0)
    (φ : Fin N → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) :
    let Kx : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ ∫ x in L..R, E * A * deriv (φ i) x * deriv (φ j) x
    let Mx : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ ∫ x in L..R, ρ * A * φ i x * φ j x
    (∀ i j, stfemBlockA Δt Kx Mx i j =
      elemStiffnessBar E A L R (t - Δt) t
        (fun x τ ↦ φ i x * temporalHatRight (t - Δt) t τ)
        (fun x τ ↦ φ j x * temporalHatLeft (t - Δt) t τ) -
      elemMassBar ρ A L R (t - Δt) t
        (fun x τ ↦ φ i x * temporalHatRight (t - Δt) t τ)
        (fun x τ ↦ φ j x * temporalHatLeft (t - Δt) t τ)) ∧
    (∀ i j, stfemBlockB Δt Kx Mx i j =
      (elemStiffnessBar E A L R (t - Δt) t
        (fun x τ ↦ φ i x * temporalHatRight (t - Δt) t τ)
        (fun x τ ↦ φ j x * temporalHatRight (t - Δt) t τ) -
      elemMassBar ρ A L R (t - Δt) t
        (fun x τ ↦ φ i x * temporalHatRight (t - Δt) t τ)
        (fun x τ ↦ φ j x * temporalHatRight (t - Δt) t τ)) +
      (elemStiffnessBar E A L R t (t + Δt)
        (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
        (fun x τ ↦ φ j x * temporalHatLeft t (t + Δt) τ) -
      elemMassBar ρ A L R t (t + Δt)
        (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
        (fun x τ ↦ φ j x * temporalHatLeft t (t + Δt) τ))) ∧
    (∀ i j, stfemBlockC Δt Kx Mx i j =
      elemStiffnessBar E A L R t (t + Δt)
        (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
        (fun x τ ↦ φ j x * temporalHatRight t (t + Δt) τ) -
      elemMassBar ρ A L R t (t + Δt)
        (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
        (fun x τ ↦ φ j x * temporalHatRight t (t + Δt) τ)) := by
  intro Kx Mx
  obtain ⟨hLL1, hLR1, hRR1⟩ := integral_temporalHat_mul (t₀ := t - Δt) hΔt
  obtain ⟨hLL2, hLR2, _⟩ := integral_temporalHat_mul (t₀ := t) hΔt
  obtain ⟨hdLL1, hdLR1, hdRR1⟩ := integral_deriv_temporalHat_mul (t₀ := t - Δt) hΔt
  obtain ⟨hdLL2, hdLR2, _⟩ := integral_deriv_temporalHat_mul (t₀ := t) hΔt
  have hsub : (t - Δt) + Δt = t := by ring
  rw [hsub] at hLL1 hLR1 hRR1 hdLL1 hdLR1 hdRR1
  have hRL1 : (∫ τ in (t - Δt)..t,
      temporalHatRight (t - Δt) t τ * temporalHatLeft (t - Δt) t τ) = Δt / 6 := by
    simpa [mul_comm] using hLR1
  have hdRL1 : (∫ τ in (t - Δt)..t,
      deriv (temporalHatRight (t - Δt) t) τ * deriv (temporalHatLeft (t - Δt) t) τ) =
      -1 / Δt := by
    simpa [mul_comm] using hdLR1
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [stfem_tensor_element_integral (hφ i) (hφ j)
      (contDiff_temporalHatRight (t - Δt) t) (contDiff_temporalHatLeft (t - Δt) t),
      hRL1, hdRL1, stfemBlockA_apply]
    dsimp [Kx, Mx]
    ring
  · rw [stfem_tensor_element_integral (hφ i) (hφ j)
      (contDiff_temporalHatRight (t - Δt) t) (contDiff_temporalHatRight (t - Δt) t),
      stfem_tensor_element_integral (hφ i) (hφ j)
      (contDiff_temporalHatLeft t (t + Δt)) (contDiff_temporalHatLeft t (t + Δt)),
      hRR1, hdRR1, hLL2, hdLL2, stfemBlockB_apply]
    dsimp [Kx, Mx]
    ring
  · rw [stfem_tensor_element_integral (hφ i) (hφ j)
      (contDiff_temporalHatLeft t (t + Δt)) (contDiff_temporalHatRight t (t + Δt)),
      hLR2, hdLR2, stfemBlockC_apply]
    dsimp [Kx, Mx]
    ring

/-- Concrete non-vacuity witness for `stfemBlocks_eq_tensor_assembly` on the 2-node linear
spatial hat basis `φ₀(x) = 1 - x`, `φ₁(x) = x` over `[0, 1]`. -/
theorem stfemBlocks_tensor_assembly_linear_witness {E A ρ t Δt : ℝ} (hΔt : Δt ≠ 0) :
    let φ : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 - x, fun x ↦ x]
    (∀ i, ContDiff ℝ 1 (φ i)) ∧
      (∀ i j, stfemBlockC Δt
        (Matrix.of fun a b ↦ ∫ x in (0 : ℝ)..1, E * A * deriv (φ a) x * deriv (φ b) x)
        (Matrix.of fun a b ↦ ∫ x in (0 : ℝ)..1, ρ * A * φ a x * φ b x) i j =
        elemStiffnessBar E A 0 1 t (t + Δt)
          (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
          (fun x τ ↦ φ j x * temporalHatRight t (t + Δt) τ) -
        elemMassBar ρ A 0 1 t (t + Δt)
          (fun x τ ↦ φ i x * temporalHatLeft t (t + Δt) τ)
          (fun x τ ↦ φ j x * temporalHatRight t (t + Δt) τ)) := by
  intro φ
  have hφ : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ by
    fin_cases i
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_id
  exact ⟨hφ, (stfemBlocks_eq_tensor_assembly hΔt φ hφ).2.2⟩

/-- Positive definiteness of `stfemBlockC Δt Kx Mx` whenever `0 < Δt`, `Kx` is positive
semidefinite, and `Mx` is positive definite. -/
theorem posDef_stfemBlockC {N : ℕ} {Δt : ℝ} (hΔt : 0 < Δt) {Kx Mx : Matrix (Fin N) (Fin N) ℝ}
    (hKx : Kx.PosSemidef) (hMx : Mx.PosDef) : (stfemBlockC Δt Kx Mx).PosDef := by
  rw [stfemBlockC_def, add_comm]
  exact Matrix.PosDef.add_posSemidef (hMx.smul (by positivity)) (hKx.smul (by positivity))

/-- Invertibility (`IsUnit`) of `stfemBlockC Δt Kx Mx` whenever `0 < Δt`, `Kx` is positive
semidefinite, and `Mx` is positive definite. -/
theorem isUnit_stfemBlockC {N : ℕ} {Δt : ℝ} (hΔt : 0 < Δt) {Kx Mx : Matrix (Fin N) (Fin N) ℝ}
    (hKx : Kx.PosSemidef) (hMx : Mx.PosDef) : IsUnit (stfemBlockC Δt Kx Mx) :=
  (posDef_stfemBlockC hΔt hKx hMx).isUnit

/-- Concrete SPD and invertibility instantiation on the 1D `P_1` stiffness and mass matrices
`Kx = (E * A) • Matrix.p1Stiffness1D N h` and `Mx = (ρ * A) • Matrix.p1Mass1D N h` from
`PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic`. -/
theorem posDef_and_isUnit_stfemBlockC_p1 (N : ℕ) {E A ρ h Δt : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) (hh : 0 < h) (hΔt : 0 < Δt) :
    let Kx := (E * A) • Matrix.p1Stiffness1D N h
    let Mx := (ρ * A) • Matrix.p1Mass1D N h
    (stfemBlockC Δt Kx Mx).PosDef ∧ IsUnit (stfemBlockC Δt Kx Mx) := by
  intro Kx Mx
  have hKx : Kx.PosDef := (Matrix.posDef_p1Stiffness1D N hh).smul (mul_pos hE hA)
  have hMx : Mx.PosDef := (Matrix.posDef_p1Mass1D N hh).smul (mul_pos hρ hA)
  exact ⟨posDef_stfemBlockC hΔt hKx.posSemidef hMx, isUnit_stfemBlockC hΔt hKx.posSemidef hMx⟩

end SpaceTimeQ1Assembly

/-! ### 3. Global `(N × T)` Block-Tridiagonal System & Second-Order ARNN Equivalence -/

section BlockTridiagonalARNN

/-- Three-row block-tridiagonal sliding window mapping five consecutive nodal displacement vectors
`u(0), ..., u(4)` to three residual blocks `A u(r) + B u(r+1) + C u(r+2)`. -/
def stfemSlidingWindow {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin 5 → Fin N → ℝ) : Fin 3 → Fin N → ℝ
  | ⟨0, _⟩ => A *ᵥ u 0 + B *ᵥ u 1 + C *ᵥ u 2
  | ⟨1, _⟩ => A *ᵥ u 1 + B *ᵥ u 2 + C *ᵥ u 3
  | ⟨2, _⟩ => A *ᵥ u 2 + B *ᵥ u 3 + C *ᵥ u 4
theorem stfemSlidingWindow_def {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin 5 → Fin N → ℝ) :
    stfemSlidingWindow A B C u = fun
      | ⟨0, _⟩ => A *ᵥ u 0 + B *ᵥ u 1 + C *ᵥ u 2
      | ⟨1, _⟩ => A *ᵥ u 1 + B *ᵥ u 2 + C *ᵥ u 3
      | ⟨2, _⟩ => A *ᵥ u 2 + B *ᵥ u 3 + C *ᵥ u 4 := by rfl
@[simp, grind =] theorem stfemSlidingWindow_zero {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin 5 → Fin N → ℝ) :
    stfemSlidingWindow A B C u 0 = A *ᵥ u 0 + B *ᵥ u 1 + C *ᵥ u 2 := by rfl
@[simp, grind =] theorem stfemSlidingWindow_one {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin 5 → Fin N → ℝ) :
    stfemSlidingWindow A B C u 1 = A *ᵥ u 1 + B *ᵥ u 2 + C *ᵥ u 3 := by rfl
@[simp, grind =] theorem stfemSlidingWindow_two {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin 5 → Fin N → ℝ) :
    stfemSlidingWindow A B C u 2 = A *ᵥ u 2 + B *ᵥ u 3 + C *ᵥ u 4 := by rfl

/-- Global interior block-tridiagonal space-time matrix of size `(T * N) × ((T + 2) * N)`
matching `Eq STFEM 2`: for each interior time index `t : Fin T`, row block `t` places `A` in
column block `t`, `B` in column block `t + 1`, `C` in column block `t + 2`, and `0` elsewhere. -/
def stfemGlobalMatrix (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin T × Fin N) (Fin (T + 2) × Fin N) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if s.val = t.val then A i j
    else if s.val = t.val + 1 then B i j
    else if s.val = t.val + 2 then C i j
    else 0
theorem stfemGlobalMatrix_def (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ) :
    stfemGlobalMatrix T N A B C = Matrix.of fun (t, i) (s, j) ↦
      if s.val = t.val then A i j
      else if s.val = t.val + 1 then B i j
      else if s.val = t.val + 2 then C i j
      else 0 := by rfl
@[simp, grind =] theorem stfemGlobalMatrix_apply (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ)
    (t : Fin T) (i : Fin N) (s : Fin (T + 2)) (j : Fin N) :
    stfemGlobalMatrix T N A B C (t, i) (s, j) =
      if s.val = t.val then A i j
      else if s.val = t.val + 1 then B i j
      else if s.val = t.val + 2 then C i j
      else 0 := by rfl

/-- Entrywise block-tridiagonal action of `stfemGlobalMatrix T N A B C` on a time-slice vector
`u : Fin (T + 2) → Fin N → ℝ`. -/
theorem stfemGlobalMatrix_mulVec_apply (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin (T + 2) → Fin N → ℝ) (t : Fin T) (i : Fin N) :
    (stfemGlobalMatrix T N A B C *ᵥ Function.uncurry u) (t, i) =
      (A *ᵥ u ⟨t.val, by omega⟩ +
        B *ᵥ u ⟨t.val + 1, by omega⟩ +
        C *ᵥ u ⟨t.val + 2, by omega⟩) i := by
  let s₀ : Fin (T + 2) := ⟨t.val, by omega⟩
  let s₁ : Fin (T + 2) := ⟨t.val + 1, by omega⟩
  let s₂ : Fin (T + 2) := ⟨t.val + 2, by omega⟩
  have h01 : s₀ ≠ s₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [s₀, s₁] at this; omega
  have h02 : s₀ ≠ s₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [s₀, s₂] at this; omega
  have h12 : s₁ ≠ s₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [s₁, s₂] at this; omega
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
  simp_rw [Matrix.row_apply]
  have hsub :
      (∑ s : Fin (T + 2), ∑ j : Fin N,
        stfemGlobalMatrix T N A B C (t, i) (s, j) * Function.uncurry u (s, j)) =
      ∑ s ∈ ({s₀, s₁, s₂} : Finset (Fin (T + 2))), ∑ j : Fin N,
        stfemGlobalMatrix T N A B C (t, i) (s, j) * Function.uncurry u (s, j) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hs0 : s.val ≠ t.val := fun h ↦ hs (by simp [s₀, Fin.ext_iff, h])
    have hs1 : s.val ≠ t.val + 1 := fun h ↦ hs (by simp [s₁, Fin.ext_iff, h])
    have hs2 : s.val ≠ t.val + 2 := fun h ↦ hs (by simp [s₂, Fin.ext_iff, h])
    simp [stfemGlobalMatrix_apply, hs0, hs1, hs2]
  rw [hsub, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hf0 : ∀ j : Fin N,
      stfemGlobalMatrix T N A B C (t, i) (s₀, j) * Function.uncurry u (s₀, j) =
        A i j * u s₀ j := fun j ↦ by
    simp [stfemGlobalMatrix_apply, s₀]
  have hf1 : ∀ j : Fin N,
      stfemGlobalMatrix T N A B C (t, i) (s₁, j) * Function.uncurry u (s₁, j) =
        B i j * u s₁ j := fun j ↦ by
    simp [stfemGlobalMatrix_apply, s₁]
  have hf2 : ∀ j : Fin N,
      stfemGlobalMatrix T N A B C (t, i) (s₂, j) * Function.uncurry u (s₂, j) =
        C i j * u s₂ j := fun j ↦ by
    simp [stfemGlobalMatrix_apply, s₂]
  simp_rw [hf0, hf1, hf2]
  simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, s₀, s₁, s₂,
    add_assoc]

/-- Global interior block-tridiagonal matrix-vector product `Eq STFEM 2`:
`stfemGlobalMatrix T N A B C` maps `u : Fin (T + 2) → Fin N → ℝ` to
`t ↦ A *ᵥ u t + B *ᵥ u (t + 1) + C *ᵥ u (t + 2)`. -/
theorem stfemGlobalMatrix_mulVec_eq (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin (T + 2) → Fin N → ℝ) :
    stfemGlobalMatrix T N A B C *ᵥ Function.uncurry u =
      Function.uncurry fun t : Fin T ↦
        A *ᵥ u ⟨t.val, by omega⟩ +
          B *ᵥ u ⟨t.val + 1, by omega⟩ +
          C *ᵥ u ⟨t.val + 2, by omega⟩ := by
  ext ⟨t, i⟩
  exact stfemGlobalMatrix_mulVec_apply T N A B C u t i

/-- **TeX line 401 global block-tridiagonal row sparsity**: for every row `(t, i)` of the
`(N * T)`-row global system `stfemGlobalMatrix T N A B C`, at most `3 * N` columns are nonzero. -/
theorem stfemGlobalMatrix_row_nnz_le (T N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℝ)
    (t : Fin T) (i : Fin N) :
    (Finset.univ.filter (fun col ↦ stfemGlobalMatrix T N A B C (t, i) col ≠ 0)).card ≤
      3 * N := by
  let s₀ : Fin (T + 2) := ⟨t.val, by omega⟩
  let s₁ : Fin (T + 2) := ⟨t.val + 1, by omega⟩
  let s₂ : Fin (T + 2) := ⟨t.val + 2, by omega⟩
  let supportCols : Finset (Fin (T + 2) × Fin N) :=
    ({s₀, s₁, s₂} : Finset (Fin (T + 2))) ×ˢ (Finset.univ : Finset (Fin N))
  have hsub :
      Finset.univ.filter (fun col ↦ stfemGlobalMatrix T N A B C (t, i) col ≠ 0) ⊆
        supportCols := by
    intro ⟨s, j⟩ hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨_, hnz⟩
    rw [stfemGlobalMatrix_apply] at hnz
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ j⟩
    by_cases h0 : s.val = t.val
    · have hs0 : s = s₀ := Fin.ext h0
      rw [hs0]; exact Finset.mem_insert_self s₀ _
    · by_cases h1 : s.val = t.val + 1
      · have hs1 : s = s₁ := Fin.ext h1
        rw [hs1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self s₁ _)
      · by_cases h2 : s.val = t.val + 2
        · have hs2 : s = s₂ := Fin.ext h2
          rw [hs2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))
        · exfalso; simp [h0, h1, h2] at hnz
  calc (Finset.univ.filter (fun col ↦ stfemGlobalMatrix T N A B C (t, i) col ≠ 0)).card
      ≤ supportCols.card := Finset.card_le_card hsub
    _ = ({s₀, s₁, s₂} : Finset (Fin (T + 2))).card * (Finset.univ : Finset (Fin N)).card :=
        Finset.card_product _ _
    _ ≤ 3 * N := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right N Finset.card_le_three

/-- General order-`p` autoregressive neural network prediction
`X^t = ARNN(X^{t-1}, ..., X^{t-p}) + ε^t`. -/
def arnnOrderP {α : Type*} [Add α] (p : ℕ) (arnn : (Fin p → α) → α)
    (history : Fin p → α) (err : α) : α :=
  arnn history + err
theorem arnnOrderP_def {α : Type*} [Add α] (p : ℕ) (arnn : (Fin p → α) → α)
    (history : Fin p → α) (err : α) :
    arnnOrderP p arnn history err = arnn history + err := by rfl
@[simp, grind =] theorem arnnOrderP_apply {α : Type*} [Add α] (p : ℕ) (arnn : (Fin p → α) → α)
    (history : Fin p → α) (err : α) :
    arnnOrderP p arnn history err = arnn history + err := by rfl

/-- Noiseless second-order STFEM autoregressive neural network step
`u^{t+1} = C⁻¹ (f^t - A u^{t-1} - B u^t)`. -/
noncomputable def stfemARNNStep {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f_t uCurr uPrev : Fin N → ℝ) : Fin N → ℝ :=
  C⁻¹ *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr)
theorem stfemARNNStep_def {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f_t uCurr uPrev : Fin N → ℝ) :
    stfemARNNStep A B C f_t uCurr uPrev = C⁻¹ *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr) := by rfl
@[simp, grind =] theorem stfemARNNStep_apply {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f_t uCurr uPrev : Fin N → ℝ) (i : Fin N) :
    stfemARNNStep A B C f_t uCurr uPrev i = (C⁻¹ *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr)) i := by rfl

/-- `stfemARNNStep` is an order-2 instance of `arnnOrderP` (`Eq STFEM 3`–`Eq STFEM 4`) with
two-step state history `![uCurr, uPrev]` and zero prediction error. -/
theorem stfemARNNStep_eq_arnnOrderP {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f_t uCurr uPrev : Fin N → ℝ) :
    stfemARNNStep A B C f_t uCurr uPrev =
      arnnOrderP 2 (fun h ↦ stfemARNNStep A B C f_t (h 0) (h 1)) ![uCurr, uPrev] 0 := by
  simp [arnnOrderP_apply]

/-- Parameter-dependent noisy second-order STFEM ARNN prediction
`ARNN(E, A_area, ρ : f^t, u^t, u^{t-1}) + ε^{t+1}` where `A, B, C` are built from
`(E, A_area, ρ)` via `stfemBlockA`, `stfemBlockB`, `stfemBlockC`. -/
noncomputable def stfemARNNNoisy {N : ℕ} (Δt E A_area ρ : ℝ)
    (Kx0 Mx0 : Matrix (Fin N) (Fin N) ℝ) (f_t uCurr uPrev eps : Fin N → ℝ) : Fin N → ℝ :=
  let Kx := (E * A_area) • Kx0
  let Mx := (ρ * A_area) • Mx0
  stfemARNNStep (stfemBlockA Δt Kx Mx) (stfemBlockB Δt Kx Mx) (stfemBlockC Δt Kx Mx)
    f_t uCurr uPrev + eps
theorem stfemARNNNoisy_def {N : ℕ} (Δt E A_area ρ : ℝ)
    (Kx0 Mx0 : Matrix (Fin N) (Fin N) ℝ) (f_t uCurr uPrev eps : Fin N → ℝ) :
    stfemARNNNoisy Δt E A_area ρ Kx0 Mx0 f_t uCurr uPrev eps =
      stfemARNNStep (stfemBlockA Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockB Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockC Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        f_t uCurr uPrev + eps := by rfl
@[simp, grind =] theorem stfemARNNNoisy_apply {N : ℕ} (Δt E A_area ρ : ℝ)
    (Kx0 Mx0 : Matrix (Fin N) (Fin N) ℝ) (f_t uCurr uPrev eps : Fin N → ℝ) (i : Fin N) :
    stfemARNNNoisy Δt E A_area ρ Kx0 Mx0 f_t uCurr uPrev eps i =
      stfemARNNStep (stfemBlockA Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockB Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockC Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        f_t uCurr uPrev i + eps i := by rfl

/-- Under zero prediction error `eps = 0`, `stfemARNNNoisy` coincides with `stfemARNNStep`. -/
theorem stfemARNNNoisy_zero_noise {N : ℕ} (Δt E A_area ρ : ℝ)
    (Kx0 Mx0 : Matrix (Fin N) (Fin N) ℝ) (f_t uCurr uPrev : Fin N → ℝ) :
    stfemARNNNoisy Δt E A_area ρ Kx0 Mx0 f_t uCurr uPrev 0 =
      stfemARNNStep (stfemBlockA Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockB Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
        (stfemBlockC Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0)) f_t uCurr uPrev := by
  rw [stfemARNNNoisy_def, add_zero]

/-- Subtracting the noiseless STFEM ARNN prediction from `stfemARNNNoisy` isolates the
prediction error `eps` (`Eq STFEM 5`). -/
theorem stfemARNNNoisy_sub_eq_noise {N : ℕ} (Δt E A_area ρ : ℝ)
    (Kx0 Mx0 : Matrix (Fin N) (Fin N) ℝ) (f_t uCurr uPrev eps : Fin N → ℝ) :
    stfemARNNNoisy Δt E A_area ρ Kx0 Mx0 f_t uCurr uPrev eps -
        stfemARNNStep (stfemBlockA Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
          (stfemBlockB Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0))
          (stfemBlockC Δt ((E * A_area) • Kx0) ((ρ * A_area) • Mx0)) f_t uCurr uPrev =
      eps := by
  rw [stfemARNNNoisy_def, add_sub_cancel_left]

/-- **Exact step equivalence between a block-tridiagonal space-time row and the second-order
STFEM ARNN step** when `C` is invertible (`IsUnit C`). -/
theorem stfem_step_eq_arnn_iff {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℝ} (hC : IsUnit C)
    (f_t uPrev uCurr uNext : Fin N → ℝ) :
    A *ᵥ uPrev + B *ᵥ uCurr + C *ᵥ uNext = f_t ↔
      uNext = stfemARNNStep A B C f_t uCurr uPrev := by
  have hCdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC
  rw [stfemARNNStep_def]
  constructor
  · intro heq
    have hmul : C *ᵥ uNext = f_t - A *ᵥ uPrev - B *ᵥ uCurr := by
      ext i; have hi := congr_fun heq i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    calc uNext = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ uNext := (Matrix.one_mulVec uNext).symm
      _ = (C⁻¹ * C) *ᵥ uNext := by rw [Matrix.nonsing_inv_mul C hCdet]
      _ = C⁻¹ *ᵥ (C *ᵥ uNext) := (Matrix.mulVec_mulVec uNext C⁻¹ C).symm
      _ = C⁻¹ *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr) := by rw [hmul]
  · intro heq
    have hCmul : C *ᵥ uNext = f_t - A *ᵥ uPrev - B *ᵥ uCurr := by
      calc C *ᵥ uNext = C *ᵥ (C⁻¹ *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr)) := by rw [heq]
        _ = (C * C⁻¹) *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr) := Matrix.mulVec_mulVec _ C C⁻¹
        _ = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ (f_t - A *ᵥ uPrev - B *ᵥ uCurr) := by
            rw [Matrix.mul_nonsing_inv C hCdet]
        _ = f_t - A *ᵥ uPrev - B *ᵥ uCurr := Matrix.one_mulVec _
    ext i; have hi := congr_fun hCmul i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- Equivalence between the 3-row block-tridiagonal sliding window and sequential ARNN updates. -/
theorem stfemSlidingWindow_eq_iff_arnn {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℝ} (hC : IsUnit C)
    (u : Fin 5 → Fin N → ℝ) (f : Fin 3 → Fin N → ℝ) :
    stfemSlidingWindow A B C u = f ↔
      u 2 = stfemARNNStep A B C (f 0) (u 1) (u 0) ∧
        u 3 = stfemARNNStep A B C (f 1) (u 2) (u 1) ∧
        u 4 = stfemARNNStep A B C (f 2) (u 3) (u 2) := by
  constructor
  · intro h
    refine ⟨(stfem_step_eq_arnn_iff hC (f 0) (u 0) (u 1) (u 2)).mp (congr_fun h 0),
      (stfem_step_eq_arnn_iff hC (f 1) (u 1) (u 2) (u 3)).mp (congr_fun h 1),
      (stfem_step_eq_arnn_iff hC (f 2) (u 2) (u 3) (u 4)).mp (congr_fun h 2)⟩
  · rintro ⟨h0, h1, h2⟩
    ext k i; fin_cases k
    · exact congr_fun ((stfem_step_eq_arnn_iff hC (f 0) (u 0) (u 1) (u 2)).mpr h0) i
    · exact congr_fun ((stfem_step_eq_arnn_iff hC (f 1) (u 1) (u 2) (u 3)).mpr h1) i
    · exact congr_fun ((stfem_step_eq_arnn_iff hC (f 2) (u 2) (u 3) (u 4)).mpr h2) i

/-- Equivalence between the global `(T * N)` block-tridiagonal system `stfemGlobalMatrix` and
step-by-step second-order ARNN updates when `IsUnit C`. -/
theorem stfemGlobalMatrix_mulVec_eq_iff_arnn {T N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℝ}
    (hC : IsUnit C) (u : Fin (T + 2) → Fin N → ℝ) (f : Fin T → Fin N → ℝ) :
    stfemGlobalMatrix T N A B C *ᵥ Function.uncurry u = Function.uncurry f ↔
      ∀ t : Fin T,
        u ⟨t.val + 2, by omega⟩ =
          stfemARNNStep A B C (f t)
            (u ⟨t.val + 1, by omega⟩)
            (u ⟨t.val, by omega⟩) := by
  rw [stfemGlobalMatrix_mulVec_eq]
  constructor
  · intro h t
    have ht : A *ᵥ u ⟨t.val, by omega⟩ +
        B *ᵥ u ⟨t.val + 1, by omega⟩ +
        C *ᵥ u ⟨t.val + 2, by omega⟩ = f t := by
      ext i
      exact congr_fun h (t, i)
    exact (stfem_step_eq_arnn_iff hC (f t)
      (u ⟨t.val, by omega⟩)
      (u ⟨t.val + 1, by omega⟩)
      (u ⟨t.val + 2, by omega⟩)).mp ht
  · intro h
    ext ⟨t, i⟩
    exact congr_fun ((stfem_step_eq_arnn_iff hC (f t)
      (u ⟨t.val, by omega⟩)
      (u ⟨t.val + 1, by omega⟩)
      (u ⟨t.val + 2, by omega⟩)).mpr (h t)) i

/-- Sequential multi-step ARNN rollout starting from initial pair `(u₀, u₁)` with forcing `f`. -/
noncomputable def stfemRollout {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f : ℕ → Fin N → ℝ) (u₀ u₁ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => u₀
  | 1 => u₁
  | k + 2 => stfemARNNStep A B C (f (k + 1)) (stfemRollout A B C f u₀ u₁ (k + 1))
      (stfemRollout A B C f u₀ u₁ k)
theorem stfemRollout_def {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f : ℕ → Fin N → ℝ) (u₀ u₁ : Fin N → ℝ) :
    stfemRollout A B C f u₀ u₁ 0 = u₀ ∧
      stfemRollout A B C f u₀ u₁ 1 = u₁ ∧
      ∀ k : ℕ, stfemRollout A B C f u₀ u₁ (k + 2) =
        stfemARNNStep A B C (f (k + 1)) (stfemRollout A B C f u₀ u₁ (k + 1))
          (stfemRollout A B C f u₀ u₁ k) := ⟨by rfl, by rfl, fun _ ↦ by rfl⟩
@[simp, grind =] theorem stfemRollout_zero {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f : ℕ → Fin N → ℝ) (u₀ u₁ : Fin N → ℝ) : stfemRollout A B C f u₀ u₁ 0 = u₀ := by rfl
@[simp, grind =] theorem stfemRollout_one {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f : ℕ → Fin N → ℝ) (u₀ u₁ : Fin N → ℝ) : stfemRollout A B C f u₀ u₁ 1 = u₁ := by rfl
@[simp, grind =] theorem stfemRollout_succ_succ {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℝ)
    (f : ℕ → Fin N → ℝ) (u₀ u₁ : Fin N → ℝ) (k : ℕ) :
    stfemRollout A B C f u₀ u₁ (k + 2) =
      stfemARNNStep A B C (f (k + 1)) (stfemRollout A B C f u₀ u₁ (k + 1))
        (stfemRollout A B C f u₀ u₁ k) := by rfl

/-- Multi-step rollout equivalence: any trajectory matching `(u₀, u₁)` and solving the global
block-tridiagonal space-time equations at all steps `k < T` agrees with `stfemRollout` up to
`T + 1` (and conversely when `IsUnit C`). -/
theorem stfemRollout_eq_iff_blockTridiag {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℝ} (hC : IsUnit C)
    (f : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (T : ℕ) :
    (∀ k < T, A *ᵥ u k + B *ᵥ u (k + 1) + C *ᵥ u (k + 2) = f (k + 1)) ↔
      ∀ k ≤ T + 1, u k = stfemRollout A B C f (u 0) (u 1) k := by
  constructor
  · intro h k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 | 1 => rfl
      | m + 2 =>
        have hstep := (stfem_step_eq_arnn_iff hC (f (m + 1)) (u m) (u (m + 1)) (u (m + 2))).mp
          (h m (by omega))
        rw [stfemRollout_succ_succ, ← ih (m + 1) (by omega) (by omega),
          ← ih m (by omega) (by omega)]
        exact hstep
  · intro h k hk
    have h2 := h (k + 2) (by omega); have h1 := h (k + 1) (by omega); have h0 := h k (by omega)
    rw [stfemRollout_succ_succ, ← h1, ← h0] at h2
    exact (stfem_step_eq_arnn_iff hC (f (k + 1)) (u k) (u (k + 1)) (u (k + 2))).mpr h2

end BlockTridiagonalARNN

end Papers.arxiv_2211_16610
