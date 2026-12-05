module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Edinburgh, Ari Ercole, Stephen J.
   Eglen, "Bayesian model selection for multilevel models using integrated likelihoods",
   arXiv:2207.02144 (v1), https://arxiv.org/abs/2207.02144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2207_02144.LinearModel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Simple Multilevel Linear Model Integrated Likelihood

Formalizes the multilevel model setup of Section 2.1 (`eq:mm0`, `eq:mm1`) and the closed-form
integrated likelihood derivation of Section 2.4 (`eq:mm1_sol`) of Edinburgh, Ercole, and Eglen
(`arXiv:2207.02144v1`). Group-level covariates and fixed effects are absorbed into an augmented
individual-level regression vector, and the random intercepts and regression coefficients are
marginalized analytically in two Gaussian integration stages.

## Main declarations

* `Papers.arxiv_2207_02144.groupCount`: group sample size $n_j = |\{i \in \Omega : g(i) = j\}|$.
* `Papers.arxiv_2207_02144.twoLevelMean`, `Papers.arxiv_2207_02144.absorbedVec`,
  `Papers.arxiv_2207_02144.absorbedCov`, `Papers.arxiv_2207_02144.twoLevelMean_eq_simpleMMMean`,
  `Papers.arxiv_2207_02144.posDef_absorbedCov`: absorption reduction from `eq:mm0` to `eq:mm1`.
* `Papers.arxiv_2207_02144.simpleMMLikelihood`,
  `Papers.arxiv_2207_02144.simpleMMGroupPrior`,
  `Papers.arxiv_2207_02144.simpleMMIntegratedLikelihood`: simple multilevel likelihood and
  marginalized likelihood definitions.
* `Papers.arxiv_2207_02144.simpleMM_group_quad_complete`,
  `Papers.arxiv_2207_02144.simpleMM_group_integral`: Stage 1 group-level square completion and
  1D Gaussian marginalization of $\eta_j$.
* `Papers.arxiv_2207_02144.simpleMMPostPrecision`,
  `Papers.arxiv_2207_02144.simpleMMPostCov`,
  `Papers.arxiv_2207_02144.simpleMMPostMean`,
  `Papers.arxiv_2207_02144.posDef_simpleMMPostPrecision`,
  `Papers.arxiv_2207_02144.simpleMM_beta_quad_complete`: Stage 2 posterior precision positive
  definiteness and quadratic-form completion in $\beta$.
* `Papers.arxiv_2207_02144.simpleMMClosedFormIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.simpleMMClosedFormLogIntegratedLikelihood`,
  `Papers.arxiv_2207_02144.simpleMMIntegratedLikelihood_eq_closedForm`,
  `Papers.arxiv_2207_02144.log_simpleMMIntegratedLikelihood_eq_closedForm`: closed-form
  integrated and log integrated likelihood theorems (`eq:mm1_sol`).

## Source correspondence

* `main.tex` (`arXiv:2207.02144v1`): Section 2.1 (,
  , lines 64–80) and Section 2.4 (, lines 128–183).

## Formalization Notes

None for Sections 2.1 (multilevel setup) and 2.4.
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_02144

section GroupPartition

/-- **Group Size** $n_j = |\{i \in \Omega : g(i) = j\}|$ for group assignment `g : Ω → γ`. -/
def groupCount {Ω γ : Type*} [Fintype Ω] [DecidableEq γ] (g : Ω → γ) (j : γ) : ℕ :=
  (Finset.univ.filter (fun i ↦ g i = j)).card

/-- Definitional equation for `groupCount`. -/
theorem groupCount_def {Ω γ : Type*} [Fintype Ω] [DecidableEq γ] (g : Ω → γ) (j : γ) :
    groupCount g j = (Finset.univ.filter (fun i ↦ g i = j)).card := by rfl

/-- Total observation count decomposes as the sum of group sizes
$\sum_{j \in \gamma} n_j = |\Omega|$. -/
theorem sum_groupCount_eq_card {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (g : Ω → γ) :
    ∑ j : γ, groupCount g j = Fintype.card Ω := by
  simpa [groupCount] using
    (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      (fun i _ ↦ Finset.mem_univ (g i))).symm

end GroupPartition

section AbsorptionReduction

/-- **Two-Level Linear Predictor** (`eq:mm0`, lines 66–67):
$\langle \beta, x_i\rangle + (\langle \alpha, z_{g(i)}\rangle + \eta_{g(i)})$. -/
noncomputable def twoLevelMean {Ω γ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (x : Ω → EuclideanSpace ℝ κ₁) (z : γ → EuclideanSpace ℝ κ₂) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ₁) (α : EuclideanSpace ℝ κ₂) (η : γ → ℝ) (i : Ω) : ℝ :=
  ⟪β, x i⟫ + (⟪α, z (g i)⟫ + η (g i))

/-- Definitional equation for `twoLevelMean`. -/
theorem twoLevelMean_def {Ω γ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (x : Ω → EuclideanSpace ℝ κ₁) (z : γ → EuclideanSpace ℝ κ₂) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ₁) (α : EuclideanSpace ℝ κ₂) (η : γ → ℝ) (i : Ω) :
    twoLevelMean x z g β α η i = ⟪β, x i⟫ + (⟪α, z (g i)⟫ + η (g i)) := by rfl

/-- **Absorbed Vector** $(u^T, v^T)^T \in \mathbb{R}^{\kappa_1 \oplus \kappa_2}$ concatenating
individual-level and group-level vectors (Section 2.1, line 71). -/
def absorbedVec {κ₁ κ₂ : Type*}
    (u : EuclideanSpace ℝ κ₁) (v : EuclideanSpace ℝ κ₂) : EuclideanSpace ℝ (κ₁ ⊕ κ₂) :=
  WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

/-- Definitional equation for `absorbedVec`. -/
theorem absorbedVec_def {κ₁ κ₂ : Type*}
    (u : EuclideanSpace ℝ κ₁) (v : EuclideanSpace ℝ κ₂) :
    absorbedVec u v = WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) := by rfl

/-- **Block-Diagonal Absorbed Prior Covariance** $\mathrm{diag}(\Sigma_\beta, \Sigma_\alpha)$
on $\kappa_1 \oplus \kappa_2$ (Section 2.1, line 71). -/
def absorbedCov {κ₁ κ₂ : Type*} (cov_β : Matrix κ₁ κ₁ ℝ) (cov_α : Matrix κ₂ κ₂ ℝ) :
    Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ :=
  Matrix.fromBlocks cov_β 0 0 cov_α

/-- Definitional equation for `absorbedCov`. -/
theorem absorbedCov_def {κ₁ κ₂ : Type*} (cov_β : Matrix κ₁ κ₁ ℝ) (cov_α : Matrix κ₂ κ₂ ℝ) :
    absorbedCov cov_β cov_α = Matrix.fromBlocks cov_β 0 0 cov_α := by rfl

/-- Inner product of absorbed vectors splits as
$\langle (\beta, \alpha), (x, z)\rangle = \langle \beta, x\rangle + \langle \alpha, z\rangle$. -/
theorem inner_absorbedVec {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (β : EuclideanSpace ℝ κ₁) (α : EuclideanSpace ℝ κ₂)
    (x : EuclideanSpace ℝ κ₁) (z : EuclideanSpace ℝ κ₂) :
    ⟪absorbedVec β α, absorbedVec x z⟫ = ⟪β, x⟫ + ⟪α, z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, absorbedVec,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **Absorption Equivalence (`eq:mm0` to `eq:mm1`, line 71)**:
$\langle \beta, x_i\rangle + (\langle \alpha, z_{g(i)}\rangle + \eta_{g(i)}) =
\langle (\beta, \alpha), (x_i, z_{g(i)})\rangle + \eta_{g(i)}$. -/
theorem twoLevelMean_eq_simpleMMMean {Ω γ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (x : Ω → EuclideanSpace ℝ κ₁) (z : γ → EuclideanSpace ℝ κ₂) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ₁) (α : EuclideanSpace ℝ κ₂) (η : γ → ℝ) (i : Ω) :
    twoLevelMean x z g β α η i =
      ⟪absorbedVec β α, absorbedVec (x i) (z (g i))⟫ + η (g i) := by
  rw [twoLevelMean, inner_absorbedVec]; ring

private lemma sum_sumType_finset {κ₁ κ₂ : Type*} (s : Finset (κ₁ ⊕ κ₂)) (f : κ₁ ⊕ κ₂ → ℝ) :
    ∑ a ∈ s, f a =
      (∑ i ∈ s.preimage Sum.inl Sum.inl_injective.injOn, f (.inl i)) +
      (∑ j ∈ s.preimage Sum.inr Sum.inr_injective.injOn, f (.inr j)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a : κ₁ ⊕ κ₂ ↦ ∃ i, a = .inl i)]
  congr 1
  · refine (Finset.sum_bij (fun i _ ↦ Sum.inl i) ?_ ?_ ?_ ?_).symm
    · intro i hi; simp [Finset.mem_preimage.mp hi]
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro a ha; rcases Finset.mem_filter.mp ha with ⟨has, i, rfl⟩
      exact ⟨i, Finset.mem_preimage.mpr has, rfl⟩
    · intro _ _; rfl
  · refine (Finset.sum_bij (fun j _ ↦ Sum.inr j) ?_ ?_ ?_ ?_).symm
    · intro j hj; simp [Finset.mem_preimage.mp hj]
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro a ha; rcases Finset.mem_filter.mp ha with ⟨has, hnot⟩
      cases a with
      | inl i => exact absurd ⟨i, rfl⟩ hnot
      | inr j => exact ⟨j, Finset.mem_preimage.mpr has, rfl⟩
    · intro _ _; rfl

private lemma finsupp_fromBlocks_zero_quad {κ₁ κ₂ : Type*}
    (A : Matrix κ₁ κ₁ ℝ) (D : Matrix κ₂ κ₂ ℝ) (w : κ₁ ⊕ κ₂ →₀ ℝ) :
    (w.sum fun a x ↦ w.sum fun b y ↦ star x * (Matrix.fromBlocks A 0 0 D) a b * y) =
      ((w.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i x ↦
        (w.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun j y ↦ star x * A i j * y) +
      ((w.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun i x ↦
        (w.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j y ↦ star x * D i j * y) := by
  have hsupp₁ : (w.comapDomain Sum.inl Sum.inl_injective.injOn).support =
      w.support.preimage Sum.inl Sum.inl_injective.injOn := by ext i; simp
  have hsupp₂ : (w.comapDomain Sum.inr Sum.inr_injective.injOn).support =
      w.support.preimage Sum.inr Sum.inr_injective.injOn := by ext j; simp
  simp only [Finsupp.sum, hsupp₁, hsupp₂, Finsupp.comapDomain_apply]
  rw [sum_sumType_finset w.support]; simp_rw [sum_sumType_finset w.support]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]

/-- **Positive Definiteness of Block-Diagonal Absorbed Covariance** (Section 2.1, line 71):
if $\Sigma_\beta$ and $\Sigma_\alpha$ are symmetric positive definite, then so is
$\mathrm{diag}(\Sigma_\beta, \Sigma_\alpha)$. -/
theorem posDef_absorbedCov {κ₁ κ₂ : Type*}
    {cov_β : Matrix κ₁ κ₁ ℝ} {cov_α : Matrix κ₂ κ₂ ℝ}
    (hβ : cov_β.PosDef) (hα : cov_α.PosDef) :
    (absorbedCov cov_β cov_α).PosDef := by
  refine ⟨hβ.1.fromBlocks (by simp) hα.1, fun w hw ↦ ?_⟩
  set w₁ := w.comapDomain Sum.inl Sum.inl_injective.injOn
  set w₂ := w.comapDomain Sum.inr Sum.inr_injective.injOn
  rw [absorbedCov, finsupp_fromBlocks_zero_quad]
  have h1 := hβ.posSemidef.2 w₁
  have h2 := hα.posSemidef.2 w₂
  by_cases hw₁ : w₁ = 0
  · have hw₂ : w₂ ≠ 0 := by
      intro h0; apply hw; ext a
      cases a with
      | inl i => exact DFunLike.congr_fun hw₁ i
      | inr j => exact DFunLike.congr_fun h0 j
    linarith [hα.2 hw₂]
  · linarith [hβ.2 hw₁]

end AbsorptionReduction

section SimpleMultilevelDefs

/-- **Simple Multilevel Observation Likelihood** (`eq:mm1`, lines 73 & 135):
$$p(\mathcal{D} \mid \mathcal{M}, \beta, \eta, \sigma^2_y) =
  \prod_{i \in \Omega} \frac{1}{\sqrt{2\pi\sigma^2_y}}
  \exp\left(-\frac{(y_i - \langle \beta, x_i\rangle - \eta_{g(i)})^2}{2\sigma^2_y}\right).$$ -/
noncomputable def simpleMMLikelihood {Ω γ κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) (η : γ → ℝ) (σ2_y : ℝ) : ℝ :=
  ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2_y))⁻¹ *
    Real.exp (-(y i - ⟪β, x i⟫ - η (g i)) ^ 2 / (2 * σ2_y))

/-- Definitional equation for `simpleMMLikelihood`. -/
theorem simpleMMLikelihood_def {Ω γ κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) (η : γ → ℝ) (σ2_y : ℝ) :
    simpleMMLikelihood x y g β η σ2_y =
      ∏ i : Ω, (Real.sqrt (2 * Real.pi * σ2_y))⁻¹ *
        Real.exp (-(y i - ⟪β, x i⟫ - η (g i)) ^ 2 / (2 * σ2_y)) := by rfl

/-- Product-factorized form of `simpleMMLikelihood` for `0 < σ2_y` (Section 2.4, line 137). -/
theorem simpleMMLikelihood_eq_rpow_mul_exp {Ω γ κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) (η : γ → ℝ) {σ2_y : ℝ} (hσy : 0 < σ2_y) :
    simpleMMLikelihood x y g β η σ2_y =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫ - η (g i)) ^ 2) / (2 * σ2_y))) := by
  rw [simpleMMLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum]
  have h1 : ((Real.sqrt (2 * Real.pi * σ2_y))⁻¹) ^ Fintype.card Ω =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have h2 : (∑ i : Ω, -(y i - ⟪β, x i⟫ - η (g i)) ^ 2 / (2 * σ2_y)) =
      -((∑ i : Ω, (y i - ⟪β, x i⟫ - η (g i)) ^ 2) / (2 * σ2_y)) := by
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [h1, h2]

/-- **Random-Intercept Group Prior Density** (`eq:mm1`, lines 73 & 134):
$$p(\eta \mid \mathcal{M}, \sigma^2_\eta) =
  \prod_{j \in \gamma} \frac{1}{\sqrt{2\pi\sigma^2_\eta}}
  \exp\left(-\frac{\eta_j^2}{2\sigma^2_\eta}\right).$$ -/
noncomputable def simpleMMGroupPrior {γ : Type*} [Fintype γ]
    (η : γ → ℝ) (σ2_η : ℝ) : ℝ :=
  ∏ j : γ, (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
    Real.exp (-η j ^ 2 / (2 * σ2_η))

/-- Definitional equation for `simpleMMGroupPrior`. -/
theorem simpleMMGroupPrior_def {γ : Type*} [Fintype γ]
    (η : γ → ℝ) (σ2_η : ℝ) :
    simpleMMGroupPrior η σ2_η =
      ∏ j : γ, (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
        Real.exp (-η j ^ 2 / (2 * σ2_η)) := by rfl

/-- **Integrated Likelihood for the Simple Multilevel Linear Model** (Section 2.1 line 79 and
Section 2.4 lines 133–135): integrating $p(\mathcal{D} \mid \mathcal{M}, \beta, \eta, \sigma^2_y)$
over the group random intercepts $\eta \sim \mathcal{N}(0, \sigma^2_\eta I)$ and regression
coefficients $\beta \sim \mathcal{N}(\mu, \Sigma)$. -/
noncomputable def simpleMMIntegratedLikelihood {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) : ℝ :=
  ∫ β : EuclideanSpace ℝ κ,
    (∫ η : γ → ℝ, simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η) *
      multivariateGaussianPDFReal μ cov β

/-- Definitional equation for `simpleMMIntegratedLikelihood`. -/
theorem simpleMMIntegratedLikelihood_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) :
    simpleMMIntegratedLikelihood x y g μ cov σ2_y σ2_η =
      ∫ β : EuclideanSpace ℝ κ,
        (∫ η : γ → ℝ, simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η) *
          multivariateGaussianPDFReal μ cov β := by rfl

/-- **Posterior Precision Matrix** $\hat{\Sigma}^{-1}(\sigma^2_y, \sigma^2_\eta)$ for the simple
multilevel linear model (Section 2.4, line 167):
$$\hat{\Sigma}^{-1} = \Sigma^{-1} + \frac{1}{\sigma^2_y}\sum_{i \in \Omega} x_i x_i^T -
  \frac{1}{\sigma^2_y} \sum_{j \in \gamma} \frac{\sigma^2_\eta}{\sigma^2_y + n_j \sigma^2_\eta}
    \left(\sum_{i : g(i)=j} x_i\right)\left(\sum_{i : g(i)=j} x_i\right)^T.$$ -/
noncomputable def simpleMMPostPrecision {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) : Matrix κ κ ℝ :=
  cov⁻¹ +
    σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp -
    σ2_y⁻¹ • ∑ j : γ,
      (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) •
        Matrix.vecMulVec
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i).ofLp
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i).ofLp

/-- Definitional equation for `simpleMMPostPrecision`. -/
theorem simpleMMPostPrecision_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) :
    simpleMMPostPrecision x g cov σ2_y σ2_η =
      cov⁻¹ +
        σ2_y⁻¹ • ∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp -
        σ2_y⁻¹ • ∑ j : γ,
          (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) •
            Matrix.vecMulVec
              (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i).ofLp
              (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i).ofLp := by rfl

/-- **Posterior Covariance Matrix** $\hat{\Sigma}(\sigma^2_y, \sigma^2_\eta) =
(\hat{\Sigma}^{-1})^{-1}$ for the simple multilevel linear model. -/
noncomputable def simpleMMPostCov {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) : Matrix κ κ ℝ :=
  (simpleMMPostPrecision x g cov σ2_y σ2_η)⁻¹

/-- Definitional equation for `simpleMMPostCov`. -/
theorem simpleMMPostCov_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) :
    simpleMMPostCov x g cov σ2_y σ2_η =
      (simpleMMPostPrecision x g cov σ2_y σ2_η)⁻¹ := by rfl

/-- **Posterior Mean Vector** $\hat{\mu}(\sigma^2_y, \sigma^2_\eta)$ for the simple multilevel
linear model (Section 2.4, line 168):
$$\hat{\mu} = \hat{\Sigma}\left(\Sigma^{-1}\mu + \frac{1}{\sigma^2_y}\sum_{i \in \Omega} y_i x_i -
  \frac{1}{\sigma^2_y} \sum_{j \in \gamma} \frac{\sigma^2_\eta}{\sigma^2_y + n_j \sigma^2_\eta}
    \left(\sum_{i : g(i)=j} y_i\right)\left(\sum_{i : g(i)=j} x_i\right)\right).$$ -/
noncomputable def simpleMMPostMean {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) : EuclideanSpace ℝ κ :=
  (simpleMMPostCov x g cov σ2_y σ2_η).toEuclideanLin
    (cov⁻¹.toEuclideanLin μ +
      σ2_y⁻¹ • ∑ i : Ω, y i • x i -
      σ2_y⁻¹ • ∑ j : γ,
        (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) •
          ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) •
            ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i))

/-- Definitional equation for `simpleMMPostMean`. -/
theorem simpleMMPostMean_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ)
    (σ2_y σ2_η : ℝ) :
    simpleMMPostMean x y g μ cov σ2_y σ2_η =
      (simpleMMPostCov x g cov σ2_y σ2_η).toEuclideanLin
        (cov⁻¹.toEuclideanLin μ +
          σ2_y⁻¹ • ∑ i : Ω, y i • x i -
          σ2_y⁻¹ • ∑ j : γ,
            (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) •
              ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) •
                ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i)) := by rfl

/-- **Closed-Form Integrated Likelihood** for the simple multilevel linear model
(Section 2.4, lines 174–175). -/
noncomputable def simpleMMClosedFormIntegratedLikelihood {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) : ℝ :=
  let S_hat := simpleMMPostCov x g cov σ2_y σ2_η;
  let S_hat_inv := simpleMMPostPrecision x g cov σ2_y σ2_η;
  let μ_hat := simpleMMPostMean x y g μ cov σ2_y σ2_η;
  (S_hat.det ^ ((1 : ℝ) / 2) /
      ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2))) *
    (∏ j : γ, Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η))) *
    Real.exp (-(1 / 2 : ℝ) *
      (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
        σ2_y⁻¹ * (∑ j : γ,
          (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
            (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) ^ 2) -
        ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫))

/-- Definitional equation for `simpleMMClosedFormIntegratedLikelihood`. -/
theorem simpleMMClosedFormIntegratedLikelihood_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) :
    simpleMMClosedFormIntegratedLikelihood x y g μ cov σ2_y σ2_η =
      ((simpleMMPostCov x g cov σ2_y σ2_η).det ^ ((1 : ℝ) / 2) /
          ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) * cov.det ^ ((1 : ℝ) / 2))) *
        (∏ j : γ, Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η))) *
        Real.exp (-(1 / 2 : ℝ) *
          (⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
            σ2_y⁻¹ * (∑ j : γ,
              (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
                (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) ^ 2) -
            ⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
              (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin
                (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫)) := by rfl

/-- **Closed-Form Log Integrated Likelihood** for the simple multilevel linear model
(`eq:mm1_sol`, lines 180–181):
$$-\frac{1}{2}\left(\log|\hat{\Sigma}^{-1}| + \log|\Sigma| + n\log(2\pi\sigma^2_y) +
  \sum_{j \in \gamma} \log\left(\frac{\sigma^2_y + n_j \sigma^2_\eta}{\sigma^2_y}\right) +
  \mu^T \Sigma^{-1}\mu + \frac{1}{\sigma^2_y}\sum_{i \in \Omega} y_i^2 -
  \frac{1}{\sigma^2_y}\sum_{j \in \gamma}\frac{\sigma^2_\eta}{\sigma^2_y + n_j \sigma^2_\eta}
    \left(\sum_{i : g(i)=j} y_i\right)^2 -
  \hat{\mu}^T \hat{\Sigma}^{-1}\hat{\mu}\right).$$ -/
noncomputable def simpleMMClosedFormLogIntegratedLikelihood {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) : ℝ :=
  let S_hat_inv := simpleMMPostPrecision x g cov σ2_y σ2_η;
  let μ_hat := simpleMMPostMean x y g μ cov σ2_y σ2_η;
  -(1 / 2 : ℝ) *
    (Real.log S_hat_inv.det + Real.log cov.det +
      (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2_y) +
      (∑ j : γ, Real.log ((σ2_y + (groupCount g j : ℝ) * σ2_η) / σ2_y)) +
      ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
      σ2_y⁻¹ * (∑ j : γ,
        (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) ^ 2) -
      ⟪μ_hat, S_hat_inv.toEuclideanLin μ_hat⟫)

/-- Definitional equation for `simpleMMClosedFormLogIntegratedLikelihood`. -/
theorem simpleMMClosedFormLogIntegratedLikelihood_def {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) :
    simpleMMClosedFormLogIntegratedLikelihood x y g μ cov σ2_y σ2_η =
      -(1 / 2 : ℝ) *
        (Real.log (simpleMMPostPrecision x g cov σ2_y σ2_η).det + Real.log cov.det +
          (Fintype.card Ω : ℝ) * Real.log (2 * Real.pi * σ2_y) +
          (∑ j : γ, Real.log ((σ2_y + (groupCount g j : ℝ) * σ2_η) / σ2_y)) +
          ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * (∑ i : Ω, y i ^ 2) -
          σ2_y⁻¹ * (∑ j : γ,
            (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
              (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) ^ 2) -
          ⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
            (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin
              (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫) := by rfl

end SimpleMultilevelDefs

section StageOneGroupIntegration

/-- **Stage 1 Completing the Square in $\eta_j$** (Section 2.4, lines 145–148):
completes the quadratic form in the group random intercept $\eta_j$ for group $j \in \gamma$. -/
theorem simpleMM_group_quad_complete {Ω γ κ : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) (j : γ) (η_j : ℝ)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    η_j ^ 2 / σ2_η +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫ - η_j) ^ 2 =
      ((σ2_y + (groupCount g j : ℝ) * σ2_η) / (σ2_y * σ2_η)) *
          (η_j - (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
            ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)) ^ 2 +
        σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2 -
        σ2_y⁻¹ * (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)) ^ 2 := by
  have hden : σ2_y + (groupCount g j : ℝ) * σ2_η ≠ 0 := by positivity
  have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫ - η_j) ^ 2) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2) -
        2 * (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)) * η_j +
        (groupCount g j : ℝ) * η_j ^ 2 := by
    have hpt : ∀ i : Ω, (y i - ⟪β, x i⟫ - η_j) ^ 2 =
        (y i - ⟪β, x i⟫) ^ 2 - 2 * (y i - ⟪β, x i⟫) * η_j + η_j ^ 2 := fun i ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]; field_simp [hσy.ne', hση.ne', hden]; ring

/-- **Stage 1 Group Random-Intercept Integral** (Section 2.4, lines 152–155):
exact 1D Gaussian marginalization of $\eta_j \in \mathbb{R}$ for group $j \in \gamma$. -/
theorem simpleMM_group_integral {Ω γ κ : Type*}
    [Fintype Ω] [DecidableEq γ] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) (j : γ)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
        ∫ η_j : ℝ, Real.exp (-η_j ^ 2 / (2 * σ2_η) -
          (2 * σ2_y)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - η_j) ^ 2) =
      Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
        Real.exp (-(2 * σ2_y)⁻¹ *
          ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2) -
            (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
              (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)) ^ 2)) := by
  set n_j : ℝ := (groupCount g j : ℝ)
  set S_j : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)
  set Q_j : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫) ^ 2
  set b : ℝ := (σ2_y + n_j * σ2_η) / (2 * σ2_y * σ2_η)
  set c : ℝ := (σ2_η / (σ2_y + n_j * σ2_η)) * S_j
  set K : ℝ := -(2 * σ2_y)⁻¹ * (Q_j - (σ2_η / (σ2_y + n_j * σ2_η)) * S_j ^ 2)
  have hden_pos : 0 < σ2_y + n_j * σ2_η := by positivity
  have hpoint : ∀ η_j : ℝ,
      Real.exp (-η_j ^ 2 / (2 * σ2_η) -
        (2 * σ2_y)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - η_j) ^ 2) =
        Real.exp K * Real.exp (-b * (η_j - c) ^ 2) := by
    intro η_j; rw [← Real.exp_add]; congr 1
    have hq := simpleMM_group_quad_complete x y g β j η_j hσy hση
    have hexp_eq : -η_j ^ 2 / (2 * σ2_η) -
        (2 * σ2_y)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
          (y i - ⟪β, x i⟫ - η_j) ^ 2 =
        -(1 / 2 : ℝ) * (η_j ^ 2 / σ2_η +
          σ2_y⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j),
            (y i - ⟪β, x i⟫ - η_j) ^ 2) := by ring
    rw [hexp_eq, hq]; simp only [K, b, c, n_j, S_j, Q_j]; ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) c,
    integral_gaussian b]
  have hpref : (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ * Real.sqrt (Real.pi / b) =
      Real.sqrt (σ2_y / (σ2_y + n_j * σ2_η)) := by
    have hdiv : Real.pi / b = (2 * Real.pi * σ2_η) * (σ2_y / (σ2_y + n_j * σ2_η)) := by
      simp only [b]; field_simp [hσy.ne', hση.ne', hden_pos.ne']
    have hsq : Real.sqrt ((2 * Real.pi * σ2_η) * (σ2_y / (σ2_y + n_j * σ2_η))) =
        Real.sqrt (2 * Real.pi * σ2_η) * Real.sqrt (σ2_y / (σ2_y + n_j * σ2_η)) :=
      Real.sqrt_mul (by positivity) _
    rw [hdiv, hsq, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  calc (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ * (Real.exp K * Real.sqrt (Real.pi / b))
      = ((Real.sqrt (2 * Real.pi * σ2_η))⁻¹ * Real.sqrt (Real.pi / b)) * Real.exp K := by ring
    _ = Real.sqrt (σ2_y / (σ2_y + n_j * σ2_η)) * Real.exp K := by rw [hpref]

end StageOneGroupIntegration

section StageTwoPosteriorAndClosedForm

private abbrev grpIdx {Ω γ : Type*} [Fintype Ω] [DecidableEq γ] (g : Ω → γ) (j : γ) : Finset Ω :=
  Finset.univ.filter (fun i ↦ g i = j)

private noncomputable abbrev grpWt {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    (g : Ω → γ) (σ2_y σ2_η : ℝ) (j : γ) : ℝ :=
  σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)

private lemma finsupp_quad_sum {ι κ : Type*} (s : Finset ι)
    (M : ι → Matrix κ κ ℝ) (w : κ →₀ ℝ) :
    (w.sum fun p r ↦ w.sum fun q u ↦ star r * (∑ i ∈ s, M i) p q * u) =
      ∑ i ∈ s, (w.sum fun p r ↦ w.sum fun q u ↦ star r * M i p q * u) := by
  simp only [Finsupp.sum, star_trivial, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma finsupp_quad_vecMulVec {κ : Type*} (v : κ → ℝ) (w : κ →₀ ℝ) :
    (w.sum fun p r ↦ w.sum fun q u ↦ star r * Matrix.vecMulVec v v p q * u) =
      (∑ k ∈ w.support, w k * v k) ^ 2 := by
  simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply]
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- **Positive Definiteness of Simple Multilevel Posterior Precision** (Section 2.4, line 167):
by within-group Cauchy-Schwarz $(\sum_{i : g(i)=j} a_i)^2 \le n_j \sum_{i : g(i)=j} a_i^2$ and
$0 \le \frac{n_j \sigma^2_\eta}{\sigma^2_y + n_j \sigma^2_\eta} \le 1$, the data precision
contribution is positive semidefinite, so $\hat{\Sigma}^{-1}$ is symmetric positive definite. -/
theorem posDef_simpleMMPostPrecision {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    (simpleMMPostPrecision x g cov σ2_y σ2_η).PosDef := by
  set sx : γ → EuclideanSpace ℝ κ := fun j ↦ ∑ i ∈ grpIdx g j, x i
  set D : Matrix κ κ ℝ := (∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp) -
    ∑ j : γ, grpWt g σ2_y σ2_η j • Matrix.vecMulVec (sx j).ofLp (sx j).ofLp
  rw [show simpleMMPostPrecision x g cov σ2_y σ2_η = cov⁻¹ + σ2_y⁻¹ • D by
    simp only [simpleMMPostPrecision, D, grpWt, grpIdx, sx, smul_sub, add_sub_assoc]]
  refine posDef_add_posSemidef hcov.inv (Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr hσy.le))
  refine ⟨?_, fun u ↦ ?_⟩
  · ext p q
    simp only [D, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, star_trivial]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · set a : Ω → ℝ := fun i ↦ ∑ k ∈ u.support, u k * (x i).ofLp k
    have hD_quad : (u.sum fun p r ↦ u.sum fun q s ↦ star r * D p q * s) =
        (∑ i : Ω, a i ^ 2) - ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, a i) ^ 2 := by
      have hsub : (u.sum fun p r ↦ u.sum fun q s ↦ star r * D p q * s) =
          (u.sum fun p r ↦ u.sum fun q s ↦ star r *
            (∑ i : Ω, Matrix.vecMulVec (x i).ofLp (x i).ofLp) p q * s) -
          (u.sum fun p r ↦ u.sum fun q s ↦ star r *
            (∑ j : γ, grpWt g σ2_y σ2_η j •
              Matrix.vecMulVec (sx j).ofLp (sx j).ofLp) p q * s) := by
        simp only [Finsupp.sum, star_trivial, D, Matrix.sub_apply, mul_sub, sub_mul,
          Finset.sum_sub_distrib]
      rw [hsub, finsupp_quad_sum, finsupp_quad_sum]; simp_rw [finsupp_quad_vecMulVec]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsmul : (u.sum fun p r ↦ u.sum fun q s ↦ star r *
          (grpWt g σ2_y σ2_η j • Matrix.vecMulVec (sx j).ofLp (sx j).ofLp) p q * s) =
          grpWt g σ2_y σ2_η j * (u.sum fun p r ↦ u.sum fun q s ↦ star r *
            Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q * s) := by
        simp only [Finsupp.sum, star_trivial, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsmul, finsupp_quad_vecMulVec]; congr 2
      have hofLp : ∀ k : κ, (sx j).ofLp k = ∑ i ∈ grpIdx g j, (x i).ofLp k := fun k ↦ by
        simp [sx, WithLp.ofLp_sum]
      simp_rw [hofLp, Finset.mul_sum]; exact Finset.sum_comm
    rw [hD_quad]
    have hfib : (∑ i : Ω, a i ^ 2) = ∑ j : γ, ∑ i ∈ grpIdx g j, a i ^ 2 := by
      simpa [grpIdx] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := g) (fun _ _ ↦ Finset.mem_univ _) (f := fun i ↦ a i ^ 2)).symm
    rw [hfib, ← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun j _ ↦ ?_
    have hcs : (∑ i ∈ grpIdx g j, a i) ^ 2 ≤
        (groupCount g j : ℝ) * ∑ i ∈ grpIdx g j, a i ^ 2 := by
      simpa [groupCount] using (sq_sum_le_card_mul_sum_sq (s := grpIdx g j) (f := a))
    have hden_pos : 0 < σ2_y + (groupCount g j : ℝ) * σ2_η := by positivity
    have hw_nonneg : 0 ≤ grpWt g σ2_y σ2_η j := by positivity
    have hw_le : grpWt g σ2_y σ2_η j * (groupCount g j : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hden_pos]; linarith
    refine sub_nonneg.mpr ?_
    calc grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, a i) ^ 2
        ≤ grpWt g σ2_y σ2_η j * ((groupCount g j : ℝ) * ∑ i ∈ grpIdx g j, a i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hw_nonneg
      _ = (grpWt g σ2_y σ2_η j * (groupCount g j : ℝ)) * ∑ i ∈ grpIdx g j, a i ^ 2 := by ring
      _ ≤ 1 * ∑ i ∈ grpIdx g j, a i ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ i ∈ grpIdx g j, a i ^ 2 := one_mul _

/-- **Positive Definiteness of Simple Multilevel Posterior Covariance** $\hat{\Sigma}$. -/
theorem posDef_simpleMMPostCov {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (g : Ω → γ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    (simpleMMPostCov x g cov σ2_y σ2_η).PosDef :=
  (posDef_simpleMMPostPrecision x g hcov hσy hση).inv

private theorem simpleMM_beta_quad_expand {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    (β : EuclideanSpace ℝ κ) (σ2_y σ2_η : ℝ) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ + σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
        σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2 =
      ⟪β, (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin β⟫ -
        2 * ⟪cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
          σ2_y⁻¹ • ∑ j : γ, grpWt g σ2_y σ2_η j •
            ((∑ i ∈ grpIdx g j, y i) • ∑ i ∈ grpIdx g j, x i), β⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * ∑ i : Ω, y i ^ 2 -
        σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, y i) ^ 2 := by
  have hlin := linear_quad_form_expand x y μ hcov β σ2_y
  set sx : γ → EuclideanSpace ℝ κ := fun j ↦ ∑ i ∈ grpIdx g j, x i
  set sy : γ → ℝ := fun j ↦ ∑ i ∈ grpIdx g j, y i
  have hgroup_sq : ∀ j : γ,
      (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2 =
        ⟪β, sx j⟫ ^ 2 - 2 * ⟪sy j • sx j, β⟫ + sy j ^ 2 := by
    intro j
    have hdiff : (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) = sy j - ⟪β, sx j⟫ := by
      rw [Finset.sum_sub_distrib, inner_sum]
    rw [hdiff, inner_smul_left, RCLike.conj_to_real, real_inner_comm (sx j) β]; ring
  have hprec : ⟪β, (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin β⟫ =
      ⟪β, (linearPostPrecision x cov σ2_y).toEuclideanLin β⟫ -
        σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * ⟪β, sx j⟫ ^ 2 := by
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
    have hmat : ∀ p q : κ, simpleMMPostPrecision x g cov σ2_y σ2_η p q =
        linearPostPrecision x cov σ2_y p q -
          σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q :=
      fun p q ↦ by
        rw [linearPostPrecision_def]
        simp [simpleMMPostPrecision, Matrix.sum_apply, sx]
    simp_rw [hmat]
    have hterm : ∀ p q : κ,
        β.ofLp p * (linearPostPrecision x cov σ2_y p q -
          σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j *
            Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q) * β.ofLp q =
        β.ofLp p * linearPostPrecision x cov σ2_y p q * β.ofLp q -
          ∑ j : γ, σ2_y⁻¹ * (grpWt g σ2_y σ2_η j * (β.ofLp p *
            Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q * β.ofLp q)) := by
      intro p q; rw [Finset.mul_sum, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 2
    have hcomm : ∑ p : κ, ∑ q : κ, ∑ j : γ, grpWt g σ2_y σ2_η j *
          (β.ofLp p * Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q * β.ofLp q) =
        ∑ j : γ, ∑ p : κ, ∑ q : κ, grpWt g σ2_y σ2_η j *
          (β.ofLp p * Matrix.vecMulVec (sx j).ofLp (sx j).ofLp p q * β.ofLp q) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hcomm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]; rw [← inner_toEuclideanLin_eq_sum, inner_vecMulVec_toEuclideanLin]
  have hinner_sub : ⟪cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
        σ2_y⁻¹ • ∑ j : γ, grpWt g σ2_y σ2_η j • (sy j • sx j), β⟫ =
      ⟪cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i, β⟫ -
        σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * ⟪sy j • sx j, β⟫ := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real]
  have hsum_w : ∑ j : γ, grpWt g σ2_y σ2_η j * (⟪β, sx j⟫ ^ 2 - 2 * ⟪sy j • sx j, β⟫ + sy j ^ 2) =
      (∑ j : γ, grpWt g σ2_y σ2_η j * ⟪β, sx j⟫ ^ 2) -
        2 * (∑ j : γ, grpWt g σ2_y σ2_η j * ⟪sy j • sx j, β⟫) +
        ∑ j : γ, grpWt g σ2_y σ2_η j * sy j ^ 2 := by
    have hpt : ∀ j : γ, grpWt g σ2_y σ2_η j * (⟪β, sx j⟫ ^ 2 - 2 * ⟪sy j • sx j, β⟫ + sy j ^ 2) =
        grpWt g σ2_y σ2_η j * ⟪β, sx j⟫ ^ 2 - 2 * (grpWt g σ2_y σ2_η j * ⟪sy j • sx j, β⟫) +
          grpWt g σ2_y σ2_η j * sy j ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hgroup_sq]; rw [hsum_w]; linarith [hlin, hprec, hinner_sub]

/-- **Stage 2 Completing the Square in $\beta$** (Section 2.4, lines 160–162):
completes the quadratic form in $\beta$ after marginalizing the group random intercepts $\eta_j$.
-/
theorem simpleMM_beta_quad_complete {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    (β : EuclideanSpace ℝ κ) {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    ⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ + σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
        σ2_y⁻¹ * ∑ j : γ, (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (y i - ⟪β, x i⟫)) ^ 2 =
      ⟪β - simpleMMPostMean x y g μ cov σ2_y σ2_η,
        (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin
          (β - simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ +
        ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * ∑ i : Ω, y i ^ 2 -
        σ2_y⁻¹ * ∑ j : γ, (σ2_η / (σ2_y + (groupCount g j : ℝ) * σ2_η)) *
          (∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), y i) ^ 2 -
        ⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
          (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin
            (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ := by
  have hP := posDef_simpleMMPostPrecision x g hcov hσy hση
  have hPμ : (simpleMMPostPrecision x g cov σ2_y σ2_η).toEuclideanLin
      (simpleMMPostMean x y g μ cov σ2_y σ2_η) = _ := toEuclideanLin_inv_right hP _
  have hcomp := ProbabilityTheory.gaussian_completion_of_square_sub
    (A := simpleMMPostPrecision x g cov σ2_y σ2_η) hP.isHermitian (x := β)
    (b := _) (μ := simpleMMPostMean x y g μ cov σ2_y σ2_η) hPμ
  linarith [simpleMM_beta_quad_expand x y g μ hcov β σ2_y σ2_η, hcomp]

/-- `simpleMMIntegratedLikelihood` equals `ProbabilityTheory.continuousBayesEvidence` with
prior density `multivariateGaussianPDFReal μ cov` and integrated group likelihood. -/
theorem simpleMMIntegratedLikelihood_eq_continuousBayesEvidence {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) (σ2_y σ2_η : ℝ) :
    simpleMMIntegratedLikelihood x y g μ cov σ2_y σ2_η =
      continuousBayesEvidence (multivariateGaussianPDFReal μ cov)
        (fun β ↦ ∫ η : γ → ℝ,
          simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η) := by
  rw [simpleMMIntegratedLikelihood_def, continuousBayesEvidence_def]

private lemma simpleMM_inner_eta_integral {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (β : EuclideanSpace ℝ κ) {σ2_y : ℝ} (hσy : 0 < σ2_y) (σ2_η : ℝ) :
    (∫ η : γ → ℝ, simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η) =
      (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
        ∏ j : γ, (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
          ∫ η_j : ℝ, Real.exp (-η_j ^ 2 / (2 * σ2_η) -
            (2 * σ2_y)⁻¹ * ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η_j) ^ 2) := by
  have hinteg : ∀ η : γ → ℝ,
      simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η =
        (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
          ∏ j : γ, (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
            Real.exp (-η j ^ 2 / (2 * σ2_η) -
              (2 * σ2_y)⁻¹ * ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η j) ^ 2) := by
    intro η
    rw [simpleMMLikelihood_eq_rpow_mul_exp x y g β η hσy, simpleMMGroupPrior_def]
    have hfib : (∑ i : Ω, (y i - ⟪β, x i⟫ - η (g i)) ^ 2) =
        ∑ j : γ, ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η j) ^ 2 := by
      have h0 : (∑ j : γ, ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η (g i)) ^ 2) =
          ∑ i : Ω, (y i - ⟪β, x i⟫ - η (g i)) ^ 2 := by
        simpa [grpIdx] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ) (g := g) (fun _ _ ↦ Finset.mem_univ _)
          (f := fun i ↦ (y i - ⟪β, x i⟫ - η (g i)) ^ 2))
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hexp : Real.exp (-((∑ i : Ω, (y i - ⟪β, x i⟫ - η (g i)) ^ 2) / (2 * σ2_y))) =
        ∏ j : γ, Real.exp (-(2 * σ2_y)⁻¹ * ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η j) ^ 2) := by
      rw [hfib, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ by
        congr 1; ring
    rw [hexp, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  simp_rw [hinteg]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun j (η_j : ℝ) ↦ (Real.sqrt (2 * Real.pi * σ2_η))⁻¹ *
        Real.exp (-η_j ^ 2 / (2 * σ2_η) -
          (2 * σ2_y)⁻¹ * ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫ - η_j) ^ 2))]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **Closed-Form Integrated Likelihood for the Simple Multilevel Linear Model**
(Section 2.4, lines 174–175): integrating out $\eta \in \mathbb{R}^{|\gamma|}$ and
$\beta \in \mathbb{R}^d$ yields `simpleMMClosedFormIntegratedLikelihood`. -/
theorem simpleMMIntegratedLikelihood_eq_closedForm {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    simpleMMIntegratedLikelihood x y g μ cov σ2_y σ2_η =
      simpleMMClosedFormIntegratedLikelihood x y g μ cov σ2_y σ2_η := by
  have hP := posDef_simpleMMPostPrecision x g hcov hσy hση
  set P := simpleMMPostPrecision x g cov σ2_y σ2_η
  set b : EuclideanSpace ℝ κ := cov⁻¹.toEuclideanLin μ + σ2_y⁻¹ • ∑ i : Ω, y i • x i -
    σ2_y⁻¹ • ∑ j : γ, grpWt g σ2_y σ2_η j • ((∑ i ∈ grpIdx g j, y i) • ∑ i ∈ grpIdx g j, x i)
  set G : ℝ := ∏ j : γ, Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η))
  set C0 : ℝ := ⟪μ, cov⁻¹.toEuclideanLin μ⟫ + σ2_y⁻¹ * ∑ i : Ω, y i ^ 2 -
    σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, y i) ^ 2
  have hdet_cov : (simpleMMPostCov x g cov σ2_y σ2_η).det ^ ((1 : ℝ) / 2) =
      P.det ^ (-(1 : ℝ) / 2) := by
    rw [show simpleMMPostCov x g cov σ2_y σ2_η = P⁻¹ from rfl, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', Real.inv_rpow hP.det_pos.le, ← Real.rpow_neg hP.det_pos.le]
    congr 1; ring
  have hquad_b : ⟪b, P⁻¹.toEuclideanLin b⟫ = ⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
      P.toEuclideanLin (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ := by
    change ⟪b, P⁻¹.toEuclideanLin b⟫ =
      ⟪P⁻¹.toEuclideanLin b, P.toEuclideanLin (P⁻¹.toEuclideanLin b)⟫
    rw [toEuclideanLin_inv_right hP b, real_inner_comm]
  have hσ_rpow : (2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) =
      ((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  have hinteg : ∀ β : EuclideanSpace ℝ κ,
      (∫ η : γ → ℝ, simpleMMLikelihood x y g β η σ2_y * simpleMMGroupPrior η σ2_η) *
        multivariateGaussianPDFReal μ cov β =
        ((2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
          G * Real.exp (-(1 / 2 : ℝ) * C0)) *
          Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
    intro β
    rw [simpleMM_inner_eta_integral x y g β hσy σ2_η]
    simp_rw [simpleMM_group_integral x y g β _ hσy hση]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, multivariateGaussianPDFReal_def]
    have hfib : ∑ j : γ, ∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫) ^ 2 =
        ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := g) (fun _ _ ↦ Finset.mem_univ _) (f := fun i ↦ (y i - ⟪β, x i⟫) ^ 2))
    have hsum_j : (∑ j : γ, -(2 * σ2_y)⁻¹ *
        ((∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫) ^ 2) -
          grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2)) =
        -(1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
          σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hfib]; ring
    rw [hsum_j]
    have hq := simpleMM_beta_quad_expand x y g μ hcov β σ2_y σ2_η
    have hexp : Real.exp (-(1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
          σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j * (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2)) *
        Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2) =
        Real.exp (-(1 / 2 : ℝ) * C0) * Real.exp (-⟪β, P.toEuclideanLin β⟫ / 2 + ⟪b, β⟫) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hq]
    calc ((2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
            (G * Real.exp (-(1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
              σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j *
                (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2)))) *
          ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2))
        = ((2 * Real.pi * σ2_y) ^ (-(Fintype.card Ω : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) * G) *
          (Real.exp (-(1 / 2 : ℝ) * (σ2_y⁻¹ * ∑ i : Ω, (y i - ⟪β, x i⟫) ^ 2 -
              σ2_y⁻¹ * ∑ j : γ, grpWt g σ2_y σ2_η j *
                (∑ i ∈ grpIdx g j, (y i - ⟪β, x i⟫)) ^ 2)) *
            Real.exp (-⟪β - μ, cov⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [simpleMMIntegratedLikelihood_def]; simp_rw [hinteg]
  rw [integral_const_mul, integral_exp_neg_quad_add_inner hP b]
  simp only [simpleMMClosedFormIntegratedLikelihood]
  rw [hdet_cov, hquad_b, hσ_rpow, div_eq_mul_inv (P.det ^ (-(1 : ℝ) / 2)), mul_inv]
  have h1 : Real.exp (-(1 / 2 : ℝ) * C0) *
      Real.exp (⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
        P.toEuclideanLin (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ / 2) =
      Real.exp (-(1 / 2 : ℝ) * (C0 - ⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
        P.toEuclideanLin (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hπκ : (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
      (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show -(Fintype.card κ : ℝ) / 2 + (Fintype.card κ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hcov_rpow : cov.det ^ (-(1 : ℝ) / 2) = (cov.det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hcov.det_pos.le]; congr 1; ring
  calc (((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
          (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) * G *
          Real.exp (-(1 / 2 : ℝ) * C0)) *
        ((2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) *
          Real.exp (⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
            P.toEuclideanLin (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ / 2))
      = ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
          (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2)) *
        (P.det ^ (-(1 : ℝ) / 2) *
          (((2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2))⁻¹ *
            (cov.det ^ ((1 : ℝ) / 2))⁻¹)) * G *
        (Real.exp (-(1 / 2 : ℝ) * C0) *
          Real.exp (⟪simpleMMPostMean x y g μ cov σ2_y σ2_η,
            P.toEuclideanLin (simpleMMPostMean x y g μ cov σ2_y σ2_η)⟫ / 2)) := by
        rw [hcov_rpow]; ring
    _ = _ := by rw [hπκ, h1]; ring

/-- **Closed-Form Log Integrated Likelihood (`eq:mm1_sol`, lines 180–181)**:
taking `Real.log` of `simpleMMIntegratedLikelihood` yields
`simpleMMClosedFormLogIntegratedLikelihood`. -/
theorem log_simpleMMIntegratedLikelihood_eq_closedForm {Ω γ κ : Type*}
    [Fintype Ω] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (g : Ω → γ)
    (μ : EuclideanSpace ℝ κ) {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    {σ2_y σ2_η : ℝ} (hσy : 0 < σ2_y) (hση : 0 < σ2_η) :
    Real.log (simpleMMIntegratedLikelihood x y g μ cov σ2_y σ2_η) =
      simpleMMClosedFormLogIntegratedLikelihood x y g μ cov σ2_y σ2_η := by
  have hP := posDef_simpleMMPostPrecision x g hcov hσy hση
  have hC := posDef_simpleMMPostCov x g hcov hσy hση
  rw [simpleMMIntegratedLikelihood_eq_closedForm x y g μ hcov hσy hση]
  simp only [simpleMMClosedFormIntegratedLikelihood, simpleMMClosedFormLogIntegratedLikelihood]
  have hnum_pos : 0 < (simpleMMPostCov x g cov σ2_y σ2_η).det ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hC.det_pos _
  have hden_pos : 0 < (2 * Real.pi * σ2_y) ^ ((Fintype.card Ω : ℝ) / 2) *
      cov.det ^ ((1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcov.det_pos _)
  have hterm_pos : ∀ j : γ, 0 < Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η)) :=
    fun j ↦ Real.sqrt_pos.mpr (by positivity)
  have hprod_pos : 0 < ∏ j : γ, Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η)) :=
    Finset.prod_pos fun j _ ↦ hterm_pos j
  rw [Real.log_mul (mul_pos (div_pos hnum_pos hden_pos) hprod_pos).ne' (Real.exp_ne_zero _),
    Real.log_mul (div_pos hnum_pos hden_pos).ne' hprod_pos.ne',
    Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hcov.det_pos _).ne',
    Real.log_prod (fun j _ ↦ (hterm_pos j).ne'), Real.log_exp,
    Real.log_rpow hC.det_pos, Real.log_rpow (by positivity), Real.log_rpow hcov.det_pos]
  have hdet_inv : Real.log (simpleMMPostCov x g cov σ2_y σ2_η).det =
      -Real.log (simpleMMPostPrecision x g cov σ2_y σ2_η).det := by
    rw [show simpleMMPostCov x g cov σ2_y σ2_η = (simpleMMPostPrecision x g cov σ2_y σ2_η)⁻¹
      from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have hlog_group : (∑ j : γ, Real.log (Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η)))) =
      -(1 / 2 : ℝ) * ∑ j : γ, Real.log ((σ2_y + (groupCount g j : ℝ) * σ2_η) / σ2_y) := by
    have hpt : ∀ j : γ,
        Real.log (Real.sqrt (σ2_y / (σ2_y + (groupCount g j : ℝ) * σ2_η))) =
          -(1 / 2 : ℝ) * Real.log ((σ2_y + (groupCount g j : ℝ) * σ2_η) / σ2_y) := by
      intro j; have hden : 0 < σ2_y + (groupCount g j : ℝ) * σ2_η := by positivity
      rw [Real.log_sqrt (by positivity), Real.log_div hσy.ne' hden.ne',
        Real.log_div hden.ne' hσy.ne']; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hdet_inv, hlog_group]; ring

end StageTwoPosteriorAndClosedForm

end Papers.arxiv_2207_02144
