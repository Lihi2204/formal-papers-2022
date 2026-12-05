module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence
   Rates", arXiv:2206.10314, https://arxiv.org/abs/2206.10314, DOI:
   https://doi.org/10.1016/j.cma.2022.115582. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Definitions for Goal-Oriented Adaptive Finite Element MLMC

This module defines the shared mathematical objects, standing assumptions, variational functionals,
quasi-norms, multilevel hierarchy constants, and discrete adaptive error indicators from
Beck, Liu, von Schwerin, and Tempone, *Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo
with Convergence Rates* (`arXiv:2206.10314`).

## Main declarations

- Section 2: `WellPosednessAssumption` (Assumption 1), `mlmcOptSampleReal`, `mlmcOptSampleCount`,
  `mlmcContinuousWork`, `mlmcCeilingWork`, `mlmcWorkUpperBound`, `MLMCComplexityAssumption`
  (Assumption 2), `mlmcLevelCount`, `mlmcVarLevel0WorkBound`, `mlmcVarLevel0CostFactor`.
- Section 3.1: `meshWorkModel`, `meshBiasModel`, `errorDensityQuasiNorm`,
  `errorDensitySpatialL1QuasiNorm`, `errorDensityProbL1QuasiNorm`, `errorDensityL1Norm`,
  `optStochAdaptiveMesh`, `optStochUniformMesh`, `optDetAdaptiveMesh`, `optDetUniformMesh`,
  `stochScalingFactor`, `coeffOfVariation`.
- Section 3.2: `tolSeq`, `scaledMeshFamily`, `hierarchyK1`, `hierarchyK2`, `hierarchyV`,
  `hierarchyW`, `hierarchyConstK3`, `hierarchyConstK4`, `hierarchyConstK5`, `hierarchyConstK`,
  `amlmcRealLevel`, `amlmcIntLevel`, `amlmcGeometricSum`, `amlmcContinuousWorkReal`,
  `amlmcContinuousWorkInt`.
- Section 3.3 & Appendix A: `cellErrorIndicator`, `signedErrorEstimate`, `absErrorEstimate`,
  `regularizedErrorDensity`, `meshStoppingCond`, `cellRefinementCond`, `stochAcceptanceCond`.
-/

public section

namespace Papers.arxiv_2206_10314

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Section 2.1.1: Problem Setting and Assumption 1 (Well-Posedness) -/

/-- Assumption 1 (Well-posedness, `theory_MLMC_adaptive.tex`, lines 36--46) for the elliptic BVP
with stochastic diffusivity field $a : \mathcal{D} \times \Omega \to \mathbb{R}$ and forcing
$f : \mathcal{D} \times \Omega \to \mathbb{R}$ on a domain $\mathcal{D} \subset \mathbb{R}^d$:
1. $a_{\min}(\omega) = \inf_{x \in \mathcal{D}} a(x, \omega) > 0$ a.s. and
   $1 / a_{\min} \in L^q_{\mathbb{P}}(\Omega)$ for every $q \in (0, \infty)$;
2. $a(\cdot, \omega) \in C^1(\overline{\mathcal{D}})$ a.s. with $C^1$-norm bound in
   $L^q_{\mathbb{P}}(\Omega)$ for every $q \in (0, \infty)$;
3. $f \in L^{q^*}_{\mathbb{P}}(\Omega; L^2(\mathcal{D}))$ for some $q^* > 2$. -/
structure WellPosednessAssumption {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (a f : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop where
  /-- Pathwise positivity of the diffusivity infimum $a_{\min}(\omega) > 0$ a.s. -/
  aMin_pos : ∀ᵐ ω ∂μ, 0 < sInf ((fun x ↦ a x ω) '' D)
  /-- All finite moments of $1 / a_{\min}$ exist: $1 / a_{\min} \in L^q_{\mathbb{P}}(\Omega)$ for
  all $q \in (0, \infty)$. -/
  inv_aMin_memLp : ∀ q : ℝ≥0, 0 < q →
    MemLp (fun ω ↦ (sInf ((fun x ↦ a x ω) '' D))⁻¹) q μ
  /-- Pathwise $C^1(\overline{\mathcal{D}})$ regularity of $a(\cdot, \omega)$ a.s. -/
  a_contDiffOn : ∀ᵐ ω ∂μ, ContDiffOn ℝ 1 (fun x ↦ a x ω) (closure D)
  /-- All finite moments of the $C^1(\overline{\mathcal{D}})$ norm of $a$ exist. -/
  a_c1_memLp : ∃ M : Ω → ℝ,
    (∀ᵐ ω ∂μ, ∀ x ∈ closure D,
      |a x ω| + ‖fderivWithin ℝ (fun y ↦ a y ω) (closure D) x‖ ≤ M ω) ∧
    (∀ q : ℝ≥0, 0 < q → MemLp M q μ)
  /-- Spatial $L^2(\mathcal{D})$ integrability of $f$ with finite $q^*$-th moment for some
  $q^* > 2$. -/
  f_memLp : ∃ qStar : ℝ≥0, (2 : ℝ≥0) < qStar ∧
    (∀ᵐ ω ∂μ, MemLp (fun x ↦ f x ω) 2 (volume.restrict D)) ∧
    MemLp (fun ω ↦ (eLpNorm (fun x ↦ f x ω) 2 (volume.restrict D)).toReal) qStar μ

/-- Non-vacuity witness for Assumption 1 (`WellPosednessAssumption`) on the constant diffusivity
$a \equiv e^2$ and constant forcing $f \equiv 1000$ of Example 0 (`numex_MLMC_adaptive.tex`,
Section 4.2.1) on the bounded domain $[-1, 1] \times [-1, 0] \subset \mathbb{R}^2$. -/
theorem wellPosednessAssumption_example0_nonvacuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let D : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 0}
    WellPosednessAssumption μ D (fun _ _ ↦ Real.exp 2) (fun _ _ ↦ 1000) := by
  intro D
  have hD_nonempty : D.Nonempty := by
    refine ⟨WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 0], ?_⟩
    simp [D]
  have hD_bdd : Bornology.IsBounded D := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨hx.1.1, hx.1.2⟩
    have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨hx.2.1, le_trans hx.2.2 zero_le_one⟩
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hx0 : (x.ofLp 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
      have hx1 : (x.ofLp 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
      linarith
    nlinarith [norm_nonneg x]
  have hD_vol : volume D < ⊤ := hD_bdd.measure_lt_top
  have hImg : ∀ ω : Ω, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp 2) '' D = {Real.exp 2} :=
    fun _ ↦ hD_nonempty.image_const _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards with ω
    rw [hImg ω, csInf_singleton]
    exact Real.exp_pos 2
  · intro q _
    have hfun : (fun ω : Ω ↦ (sInf ((fun _ ↦ Real.exp 2) '' D))⁻¹) =
        fun _ ↦ (Real.exp 2)⁻¹ := by
      ext ω; rw [hImg ω, csInf_singleton]
    rw [hfun]
    exact memLp_const _
  · filter_upwards with _
    exact contDiffOn_const
  · refine ⟨fun _ ↦ Real.exp 2, ?_, fun q _ ↦ memLp_const _⟩
    filter_upwards with _ x _
    have hc : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp 2) = Function.const _ (Real.exp 2) :=
      rfl
    simp [hc, fderivWithin_const, abs_of_pos (Real.exp_pos 2)]
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · filter_upwards with _
      have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_vol]⟩
      exact memLp_const (1000 : ℝ)
    · exact memLp_const _

/-! ### Section 2.1.3: MLMC Constraints, Optimal Sample Allocation, and Assumption 2 -/

/-- The MLMC bias constraint $|\mathbb{E}[Q] - \mathbb{E}[Q_L]| \le (1 - \theta)\,\mathrm{TOL}$
(`theory_MLMC_adaptive.tex`, Eq. (8)). -/
def mlmcBiasConstraint (biasVal θ tol : ℝ) : Prop :=
  |biasVal| ≤ (1 - θ) * tol

@[simp]
lemma mlmcBiasConstraint_iff (biasVal θ tol : ℝ) :
    mlmcBiasConstraint biasVal θ tol ↔ |biasVal| ≤ (1 - θ) * tol := by rfl

/-- The MLMC statistical variance constraint
$\sum_{\ell=0}^L V_\ell / M_\ell \le (\theta\,\mathrm{TOL} / C_\xi)^2$
(`theory_MLMC_adaptive.tex`, Eq. (9)). -/
def mlmcStatConstraint (L : ℕ) (M V : ℕ → ℝ) (θ Cξ tol : ℝ) : Prop :=
  mlmcTotalVariance (L + 1) M V ≤ (θ * tol / Cξ) ^ 2

@[simp]
lemma mlmcStatConstraint_iff (L : ℕ) (M V : ℕ → ℝ) (θ Cξ tol : ℝ) :
    mlmcStatConstraint L M V θ Cξ tol ↔
      mlmcTotalVariance (L + 1) M V ≤ (θ * tol / Cξ) ^ 2 := by rfl

/-- Optimal continuous number of samples per level $M_\ell$
(`theory_MLMC_adaptive.tex`, Eq. (10)), defined via `ProbabilityTheory.mlmcOptimalSampleReal`
with effective MSE budget $\varepsilon = 2(\theta\,\mathrm{TOL}/C_\xi)^2$ so that
$2 / \varepsilon = (C_\xi / (\theta\,\mathrm{TOL}))^2$. -/
noncomputable def mlmcOptSampleReal (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  mlmcOptimalSampleReal (L + 1) (2 * (θ * tol / Cξ) ^ 2) V W ℓ

lemma mlmcOptSampleReal_def (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptSampleReal L θ Cξ tol V W ℓ =
      mlmcOptimalSampleReal (L + 1) (2 * (θ * tol / Cξ) ^ 2) V W ℓ := by rfl

@[simp]
lemma mlmcOptSampleReal_apply (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptSampleReal L θ Cξ tol V W ℓ =
      (Cξ / (θ * tol)) ^ 2 * Real.sqrt (V ℓ / W ℓ) *
        ∑ k ∈ range (L + 1), Real.sqrt (V k * W k) := by
  rw [mlmcOptSampleReal_def, mlmcOptimalSampleReal_apply]
  congr 2
  rw [div_pow, div_pow]
  field_simp

/-- Discrete integer sample counts $\lceil M_\ell \rceil_+$ obtained from `mlmcOptSampleReal`. -/
noncomputable def mlmcOptSampleCount (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  mlmcOptimalSampleCount (L + 1) (2 * (θ * tol / Cξ) ^ 2) V W ℓ

@[simp]
lemma mlmcOptSampleCount_apply (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptSampleCount L θ Cξ tol V W ℓ = ⌈mlmcOptSampleReal L θ Cξ tol V W ℓ⌉₊ := by rfl

/-- Continuous MLMC total computational work $\sum_{\ell=0}^L M_\ell W_\ell$ at the optimal
continuous sample counts `mlmcOptSampleReal` (`theory_MLMC_adaptive.tex`, Eq. (7) with Eq. (10)). -/
noncomputable def mlmcContinuousWork (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) : ℝ :=
  mlmcTotalCost (L + 1) (mlmcOptSampleReal L θ Cξ tol V W) W

@[simp]
lemma mlmcContinuousWork_apply (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) :
    mlmcContinuousWork L θ Cξ tol V W =
      mlmcTotalCost (L + 1) (mlmcOptSampleReal L θ Cξ tol V W) W := by rfl

/-- Discrete MLMC total computational work $\sum_{\ell=0}^L \lceil M_\ell \rceil_+ W_\ell$
at the integer ceiling sample counts `mlmcOptSampleCount`. -/
noncomputable def mlmcCeilingWork (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) : ℝ :=
  mlmcTotalCost (L + 1) (fun ℓ ↦ (mlmcOptSampleCount L θ Cξ tol V W ℓ : ℝ)) W

@[simp]
lemma mlmcCeilingWork_apply (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) :
    mlmcCeilingWork L θ Cξ tol V W =
      mlmcTotalCost (L + 1) (fun ℓ ↦ (mlmcOptSampleCount L θ Cξ tol V W ℓ : ℝ)) W := by rfl

/-- The two-term MLMC work upper bound (`theory_MLMC_adaptive.tex`, Eq. (11)):
$(C_\xi / (\theta\,\mathrm{TOL}))^2 (\sum_{\ell=0}^L \sqrt{W_\ell V_\ell})^2 +
\sum_{\ell=0}^L W_\ell$. -/
noncomputable def mlmcWorkUpperBound (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) : ℝ :=
  (Cξ / (θ * tol)) ^ 2 * (∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ)) ^ 2 +
    ∑ ℓ ∈ range (L + 1), W ℓ

@[simp]
lemma mlmcWorkUpperBound_apply (L : ℕ) (θ Cξ tol : ℝ) (V W : ℕ → ℝ) :
    mlmcWorkUpperBound L θ Cξ tol V W =
      (Cξ / (θ * tol)) ^ 2 * (∑ ℓ ∈ range (L + 1), Real.sqrt (W ℓ * V ℓ)) ^ 2 +
        ∑ ℓ ∈ range (L + 1), W ℓ := by rfl

/-- Assumption 2 (`theory_MLMC_adaptive.tex`, lines 221--226, Eq. (12)): geometric convergence
rates for level variance $V_\ell$, bias $B_\ell$, and per-sample work $W_\ell$ with base
$\kappa > 1$ and $q_w \ge \min(q_s, \gamma)/2 > 0$. -/
structure MLMCComplexityAssumption (κ q_s q_w γ c_V c_B c_W : ℝ)
    (V B W : ℕ → ℝ) : Prop where
  /-- Geometric base $\kappa > 1$. -/
  hκ : 1 < κ
  /-- Positive strong convergence rate $q_s > 0$. -/
  hqs : 0 < q_s
  /-- Positive weak convergence rate $q_w > 0$. -/
  hqw : 0 < q_w
  /-- Positive work growth rate $\gamma > 0$. -/
  hγ : 0 < γ
  /-- Giles rate balance $q_w \ge \min(q_s, \gamma) / 2$ (Eq. (12)). -/
  hgiles : min q_s γ / 2 ≤ q_w
  /-- Positive envelope constant for variance. -/
  hcV : 0 < c_V
  /-- Positive envelope constant for bias. -/
  hcB : 0 < c_B
  /-- Positive envelope constant for work. -/
  hcW : 0 < c_W
  /-- Level variance bound $0 \le V_\ell \le c_V \kappa^{-q_s \ell}$. -/
  hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c_V * κ ^ (-q_s * (ℓ : ℝ))
  /-- Level bias bound $|B_\ell| \le c_B \kappa^{-q_w \ell}$. -/
  hB : ∀ ℓ, |B ℓ| ≤ c_B * κ ^ (-q_w * (ℓ : ℝ))
  /-- Level work bound $0 \le W_\ell \le c_W \kappa^{\gamma \ell}$. -/
  hW : ∀ ℓ, 0 ≤ W ℓ ∧ W ℓ ≤ c_W * κ ^ (γ * (ℓ : ℝ))

/-- Minimum integer level $L(\mathrm{TOL})$ ensuring
$c_B \kappa^{-q_w L} \le (1 - \theta)\,\mathrm{TOL}$. -/
noncomputable def mlmcLevelCount (κ q_w c_B θ tol : ℝ) : ℕ :=
  ⌈Real.logb κ (c_B / ((1 - θ) * tol)) / q_w⌉₊

@[simp]
lemma mlmcLevelCount_apply (κ q_w c_B θ tol : ℝ) :
    mlmcLevelCount κ q_w c_B θ tol = ⌈Real.logb κ (c_B / ((1 - θ) * tol)) / q_w⌉₊ := by rfl

/-- The admissible base-level work growth rate in Theorem 1 (`theory_MLMC_adaptive.tex`, Eq. (14)):
$(\log \mathrm{TOL}^{-1})^\varepsilon$ if $q_s > \gamma$,
$(\log \mathrm{TOL}^{-1})^2$ if $q_s = \gamma$, and
$\mathrm{TOL}^{-(\gamma - q_s) / q_w}$ if $q_s < \gamma$. -/
noncomputable def mlmcVarLevel0WorkBound (q_s q_w γ ε tol : ℝ) : ℝ :=
  if γ < q_s then (Real.log tol⁻¹) ^ ε
  else if q_s = γ then (Real.log tol⁻¹) ^ 2
  else tol ^ (-((γ - q_s) / q_w))

@[simp]
lemma mlmcVarLevel0WorkBound_apply (q_s q_w γ ε tol : ℝ) :
    mlmcVarLevel0WorkBound q_s q_w γ ε tol =
      if γ < q_s then (Real.log tol⁻¹) ^ ε
      else if q_s = γ then (Real.log tol⁻¹) ^ 2
      else tol ^ (-((γ - q_s) / q_w)) := by rfl

/-- The asymptotic MLMC complexity factor in Theorem 1 (`theory_MLMC_adaptive.tex`, Eq. (15)):
$\mathrm{TOL}^{-2} (\log \mathrm{TOL}^{-1})^\varepsilon$ if $q_s > \gamma$,
$\mathrm{TOL}^{-2} (\log \mathrm{TOL}^{-1})^2$ if $q_s = \gamma$, and
$\mathrm{TOL}^{-2(1 + (\gamma - q_s) / (2 q_w))}$ if $q_s < \gamma$. -/
noncomputable def mlmcVarLevel0CostFactor (q_s q_w γ ε tol : ℝ) : ℝ :=
  if γ < q_s then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ ε
  else if q_s = γ then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2
  else tol ^ (-(2 * (1 + (γ - q_s) / (2 * q_w))))

@[simp]
lemma mlmcVarLevel0CostFactor_apply (q_s q_w γ ε tol : ℝ) :
    mlmcVarLevel0CostFactor q_s q_w γ ε tol =
      if γ < q_s then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ ε
      else if q_s = γ then tol ^ (-(2 : ℝ)) * (Real.log tol⁻¹) ^ 2
      else tol ^ (-(2 * (1 + (γ - q_s) / (2 * q_w)))) := by rfl

/-! ### Section 3.1: Mesh Work/Bias Models, Quasi-Norms, and Optimal Mesh Functions -/

/-- Expected number of elements (work model) $\int_{\mathcal{D}} \mathbb{E}[h^{-d}]$
(`adaptiveMLMC.tex`, Eq. (16)). -/
noncomputable def meshWorkModel {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d : ℝ) (h : D → Ω → ℝ) : ℝ :=
  ∫ x, (∫ ω, (h x ω) ^ (-d) ∂μ) ∂ν

@[simp]
lemma meshWorkModel_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d : ℝ) (h : D → Ω → ℝ) :
    meshWorkModel ν μ d h = ∫ x, (∫ ω, (h x ω) ^ (-d) ∂μ) ∂ν := by rfl

/-- Leading-order bias model $\int_{\mathcal{D}} \mathbb{E}[\rho h^p]$
(`adaptiveMLMC.tex`, Eq. (17)). -/
noncomputable def meshBiasModel {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (p : ℝ) (ρ h : D → Ω → ℝ) : ℝ :=
  ∫ x, (∫ ω, ρ x ω * (h x ω) ^ p ∂μ) ∂ν

@[simp]
lemma meshBiasModel_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (p : ℝ) (ρ h : D → Ω → ℝ) :
    meshBiasModel ν μ p ρ h = ∫ x, (∫ ω, ρ x ω * (h x ω) ^ p ∂μ) ∂ν := by rfl

/-- The joint $L_{\mathbb{P}}^{d / (p + d)}(\mathcal{D} \times \Omega)$ quasi-norm
$\|\rho\|_{L_{\mathbb{P}}^{d/(p+d)}(\mathcal{D}\times\Omega)} =
(\int_{\mathcal{D}} \mathbb{E}[|\rho|^{d/(p+d)}])^{(p+d)/d}$. -/
noncomputable def errorDensityQuasiNorm {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) : ℝ :=
  (∫ x, (∫ ω, |ρ x ω| ^ (d / (p + d)) ∂μ) ∂ν) ^ ((p + d) / d)

@[simp]
lemma errorDensityQuasiNorm_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) :
    errorDensityQuasiNorm ν μ d p ρ =
      (∫ x, (∫ ω, |ρ x ω| ^ (d / (p + d)) ∂μ) ∂ν) ^ ((p + d) / d) := by rfl

/-- The mixed quasi-norm $\|\|\rho\|_{L^1(\mathcal{D})}\|_{L_{\mathbb{P}}^{d/(p+d)}(\Omega)} =
(\mathbb{E}[(\int_{\mathcal{D}} |\rho|)^{d/(p+d)}])^{(p+d)/d}$. -/
noncomputable def errorDensitySpatialL1QuasiNorm {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) : ℝ :=
  (∫ ω, (∫ x, |ρ x ω| ∂ν) ^ (d / (p + d)) ∂μ) ^ ((p + d) / d)

@[simp]
lemma errorDensitySpatialL1QuasiNorm_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) :
    errorDensitySpatialL1QuasiNorm ν μ d p ρ =
      (∫ ω, (∫ x, |ρ x ω| ∂ν) ^ (d / (p + d)) ∂μ) ^ ((p + d) / d) := by rfl

/-- The mixed quasi-norm $\|\|\rho\|_{L_{\mathbb{P}}^1(\Omega)}\|_{L^{d/(p+d)}(\mathcal{D})} =
(\int_{\mathcal{D}} (\mathbb{E}[|\rho|])^{d/(p+d)})^{(p+d)/d}$. -/
noncomputable def errorDensityProbL1QuasiNorm {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) : ℝ :=
  (∫ x, (∫ ω, |ρ x ω| ∂μ) ^ (d / (p + d)) ∂ν) ^ ((p + d) / d)

@[simp]
lemma errorDensityProbL1QuasiNorm_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) :
    errorDensityProbL1QuasiNorm ν μ d p ρ =
      (∫ x, (∫ ω, |ρ x ω| ∂μ) ^ (d / (p + d)) ∂ν) ^ ((p + d) / d) := by rfl

/-- The joint $L_{\mathbb{P}}^1(\mathcal{D} \times \Omega)$ norm
$\|\rho\|_{L_{\mathbb{P}}^1(\mathcal{D}\times\Omega)} = \int_{\mathcal{D}} \mathbb{E}[|\rho|]$. -/
noncomputable def errorDensityL1Norm {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (ρ : D → Ω → ℝ) : ℝ :=
  ∫ x, (∫ ω, |ρ x ω| ∂μ) ∂ν

@[simp]
lemma errorDensityL1Norm_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (ρ : D → Ω → ℝ) :
    errorDensityL1Norm ν μ ρ = ∫ x, (∫ ω, |ρ x ω| ∂μ) ∂ν := by rfl

/-- Optimal stochastic adaptive mesh size function $h^*(x; \omega)$
(`adaptiveMLMC.tex`, Eq. (18)). -/
noncomputable def optStochAdaptiveMesh {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (x : D) (ω : Ω) : ℝ :=
  (tolBias ^ (1 / p) / (∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) ^ (1 / p)) *
    (ρ x ω) ^ (-(1 / (p + d)))

@[simp]
lemma optStochAdaptiveMesh_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (x : D) (ω : Ω) :
    optStochAdaptiveMesh ν μ d p tolBias ρ x ω =
      (tolBias ^ (1 / p) / (∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) ^ (1 / p)) *
        (ρ x ω) ^ (-(1 / (p + d))) := by rfl

/-- Optimal stochastic uniform mesh size function $h_{\mathrm{uni}}^*(\omega)$
(`adaptiveMLMC.tex`, Eq. (21)). -/
noncomputable def optStochUniformMesh {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (ω : Ω) : ℝ :=
  tolBias ^ (1 / p) *
    ((∫ x, ρ x ω ∂ν) ^ (-(1 / (p + d))) /
      (∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ (1 / p))

@[simp]
lemma optStochUniformMesh_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (ω : Ω) :
    optStochUniformMesh ν μ d p tolBias ρ ω =
      tolBias ^ (1 / p) *
        ((∫ x, ρ x ω ∂ν) ^ (-(1 / (p + d))) /
          (∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ (1 / p)) := by rfl

/-- Optimal deterministic adaptive mesh size function $h_{\mathrm{det}}^*(x)$
(`adaptiveMLMC.tex`, Eq. (24)). -/
noncomputable def optDetAdaptiveMesh {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (x : D) : ℝ :=
  (tolBias ^ (1 / p) / (∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) ^ (1 / p)) *
    (∫ ω, ρ x ω ∂μ) ^ (-(1 / (p + d)))

@[simp]
lemma optDetAdaptiveMesh_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p tolBias : ℝ) (ρ : D → Ω → ℝ) (x : D) :
    optDetAdaptiveMesh ν μ d p tolBias ρ x =
      (tolBias ^ (1 / p) / (∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) ^ (1 / p)) *
        (∫ ω, ρ x ω ∂μ) ^ (-(1 / (p + d))) := by rfl

/-- Optimal deterministic uniform mesh size $h_{\mathrm{uni,det}}^*$
(`adaptiveMLMC.tex`, Eq. (25)). -/
noncomputable def optDetUniformMesh {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (p tolBias : ℝ) (ρ : D → Ω → ℝ) : ℝ :=
  (tolBias / (∫ x, (∫ ω, ρ x ω ∂μ) ∂ν)) ^ (1 / p)

@[simp]
lemma optDetUniformMesh_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (p tolBias : ℝ) (ρ : D → Ω → ℝ) :
    optDetUniformMesh ν μ p tolBias ρ =
      (tolBias / (∫ x, (∫ ω, ρ x ω ∂μ) ∂ν)) ^ (1 / p) := by rfl

/-- Stochastic error-distribution scaling factor (`adaptiveMLMC.tex`, Eq. (28)):
$(\int_{\mathcal{D}} \rho(x; \omega)^{d/(p+d)}\,dx) /
(\int_{\mathcal{D}} \mathbb{E}[\rho^{d/(p+d)}])$. -/
noncomputable def stochScalingFactor {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) (ω : Ω) : ℝ :=
  (∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν) / (∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν)

@[simp]
lemma stochScalingFactor_apply {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (ν : Measure D) (μ : Measure Ω) (d p : ℝ) (ρ : D → Ω → ℝ) (ω : Ω) :
    stochScalingFactor ν μ d p ρ ω =
      (∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν) / (∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν) := by rfl

/-- Coefficient of variation $c_{\mathrm{V}}(Y) = \sqrt{\mathrm{Var}(Y)} / \mathbb{E}[Y]$
(`adaptiveMLMC.tex`, lines 351--356). -/
noncomputable def coeffOfVariation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) : ℝ :=
  Real.sqrt (variance Y μ) / ∫ ω, Y ω ∂μ

@[simp]
lemma coeffOfVariation_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    coeffOfVariation μ Y = Real.sqrt (variance Y μ) / ∫ ω, Y ω ∂μ := by rfl

/-! ### Section 3.2: Multilevel Hierarchies and Corollary 1 Constants -/

/-- Decreasing geometric bias-tolerance sequence $\mathrm{TOL}_\ell = C^\ell \mathrm{TOL}_0$
(`adaptiveMLMC.tex`, Eq. (29)). -/
noncomputable def tolSeq (C tol₀ : ℝ) (ℓ : ℕ) : ℝ :=
  C ^ ℓ * tol₀

@[simp]
lemma tolSeq_apply (C tol₀ : ℝ) (ℓ : ℕ) : tolSeq C tol₀ ℓ = C ^ ℓ * tol₀ := by rfl

/-- Tolerance-scaled mesh size family $h_\ell(x; \omega) = \mathrm{TOL}_\ell^{1/p} f(x; \omega)$
(`adaptiveMLMC.tex`, Eq. (30)). -/
noncomputable def scaledMeshFamily {D Ω : Type*} (C tol₀ p : ℝ) (f : D → Ω → ℝ)
    (ℓ : ℕ) (x : D) (ω : Ω) : ℝ :=
  (tolSeq C tol₀ ℓ) ^ (1 / p) * f x ω

@[simp]
lemma scaledMeshFamily_apply {D Ω : Type*} (C tol₀ p : ℝ) (f : D → Ω → ℝ)
    (ℓ : ℕ) (x : D) (ω : Ω) :
    scaledMeshFamily C tol₀ p f ℓ x ω = (tolSeq C tol₀ ℓ) ^ (1 / p) * f x ω := by rfl

/-- Samplewise bias profile $K_1(\omega) = \int_{\mathcal{D}} \rho(x; \omega) f(x; \omega)^p\,dx$
(`adaptiveMLMC.tex`, line 305). -/
noncomputable def hierarchyK1 {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    (p : ℝ) (ρ f : D → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, ρ x ω * (f x ω) ^ p ∂ν

@[simp]
lemma hierarchyK1_apply {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    (p : ℝ) (ρ f : D → Ω → ℝ) (ω : Ω) :
    hierarchyK1 ν p ρ f ω = ∫ x, ρ x ω * (f x ω) ^ p ∂ν := by rfl

/-- Samplewise work profile $K_2(\omega) = \int_{\mathcal{D}} f(x; \omega)^{-d}\,dx$
(`adaptiveMLMC.tex`, line 311). -/
noncomputable def hierarchyK2 {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    (d : ℝ) (f : D → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, (f x ω) ^ (-d) ∂ν

@[simp]
lemma hierarchyK2_apply {D Ω : Type*} [MeasurableSpace D] (ν : Measure D)
    (d : ℝ) (f : D → Ω → ℝ) (ω : Ω) :
    hierarchyK2 ν d f ω = ∫ x, (f x ω) ^ (-d) ∂ν := by rfl

/-- Modeled level variances $V_\ell$ in Corollary 1 (`adaptiveMLMC.tex`, Eq. (31), and
`App_proof_corollary.tex`, line 12): $V_0$ at $\ell = 0$ and
$\mathrm{TOL}_\ell^2 (C^{-1} - 1)^2 v_1$ for $\ell \ge 1$. -/
noncomputable def hierarchyV (C tol₀ V₀ v₁ : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then V₀ else (tolSeq C tol₀ ℓ) ^ 2 * (C⁻¹ - 1) ^ 2 * v₁

@[simp]
lemma hierarchyV_zero (C tol₀ V₀ v₁ : ℝ) : hierarchyV C tol₀ V₀ v₁ 0 = V₀ := by
  simp [hierarchyV]

@[simp]
lemma hierarchyV_succ (C tol₀ V₀ v₁ : ℝ) (ℓ : ℕ) :
    hierarchyV C tol₀ V₀ v₁ (ℓ + 1) = (tolSeq C tol₀ (ℓ + 1)) ^ 2 * (C⁻¹ - 1) ^ 2 * v₁ := by
  simp [hierarchyV]

/-- Modeled level work $W_\ell$ in Corollary 1 (`adaptiveMLMC.tex`, Eq. (32), and
`App_proof_corollary.tex`, line 12): $e_2 \mathrm{TOL}_0^{-d/p}$ at $\ell = 0$ and
$\mathrm{TOL}_\ell^{-d/p} (1 + C^{d/p}) e_2$ for $\ell \ge 1$. -/
noncomputable def hierarchyW (C tol₀ d p e₂ : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then e₂ * tol₀ ^ (-(d / p))
  else (tolSeq C tol₀ ℓ) ^ (-(d / p)) * (1 + C ^ (d / p)) * e₂

@[simp]
lemma hierarchyW_zero (C tol₀ d p e₂ : ℝ) :
    hierarchyW C tol₀ d p e₂ 0 = e₂ * tol₀ ^ (-(d / p)) := by
  simp [hierarchyW]

@[simp]
lemma hierarchyW_succ (C tol₀ d p e₂ : ℝ) (ℓ : ℕ) :
    hierarchyW C tol₀ d p e₂ (ℓ + 1) =
      (tolSeq C tol₀ (ℓ + 1)) ^ (-(d / p)) * (1 + C ^ (d / p)) * e₂ := by
  simp [hierarchyW]

/-- Problem-dependent factor $K_3 = \mathbb{E}[K_2]\,\mathrm{Var}(K_1)$ in Corollary 1
(`adaptiveMLMC.tex`, line 394). -/
noncomputable def hierarchyConstK3 (e₂ v₁ : ℝ) : ℝ :=
  e₂ * v₁

@[simp]
lemma hierarchyConstK3_apply (e₂ v₁ : ℝ) : hierarchyConstK3 e₂ v₁ = e₂ * v₁ := by rfl

/-- Regime-dependent factor $K_4(C, \mathrm{TOL}_0, \theta)$ in Corollary 1
(`adaptiveMLMC.tex`, lines 408--421). -/
noncomputable def hierarchyConstK4 (d p C tol₀ θ V₀ v₁ : ℝ) : ℝ :=
  if d < 2 * p then
    tol₀ ^ (-(d / p)) *
      (Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p))) +
        tol₀ * (C ^ (1 - d / (2 * p)) / (1 - C ^ (1 - d / (2 * p))))) ^ 2
  else if d = 2 * p then
    (Real.log C) ^ (-(2 : ℝ))
  else
    (1 - θ) ^ (2 - d / p) * (1 - C ^ (d / (2 * p) - 1)) ^ (-(2 : ℝ))

@[simp]
lemma hierarchyConstK4_apply (d p C tol₀ θ V₀ v₁ : ℝ) :
    hierarchyConstK4 d p C tol₀ θ V₀ v₁ =
      if d < 2 * p then
        tol₀ ^ (-(d / p)) *
          (Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p))) +
            tol₀ * (C ^ (1 - d / (2 * p)) / (1 - C ^ (1 - d / (2 * p))))) ^ 2
      else if d = 2 * p then
        (Real.log C) ^ (-(2 : ℝ))
      else
        (1 - θ) ^ (2 - d / p) * (1 - C ^ (d / (2 * p) - 1)) ^ (-(2 : ℝ)) := by rfl

/-- Parameter factor $K_5(C, \theta, C_\xi) = (C_\xi / \theta)^2 (C^{-1} - 1)^2 (1 + C^{d/p})$
in Corollary 1 (`adaptiveMLMC.tex`, lines 426--428). -/
noncomputable def hierarchyConstK5 (d p C θ Cξ : ℝ) : ℝ :=
  (Cξ / θ) ^ 2 * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p))

@[simp]
lemma hierarchyConstK5_apply (d p C θ Cξ : ℝ) :
    hierarchyConstK5 d p C θ Cξ = (Cξ / θ) ^ 2 * (C⁻¹ - 1) ^ 2 * (1 + C ^ (d / p)) := by rfl

/-- Full asymptotic constant $K = K_3 K_4 K_5$ of Corollary 1 (`adaptiveMLMC.tex`, line 390). -/
noncomputable def hierarchyConstK (d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ) : ℝ :=
  hierarchyConstK3 e₂ v₁ * hierarchyConstK4 d p C tol₀ θ V₀ v₁ * hierarchyConstK5 d p C θ Cξ

@[simp]
lemma hierarchyConstK_apply (d p C tol₀ θ Cξ V₀ v₁ e₂ : ℝ) :
    hierarchyConstK d p C tol₀ θ Cξ V₀ v₁ e₂ =
      hierarchyConstK3 e₂ v₁ * hierarchyConstK4 d p C tol₀ θ V₀ v₁ *
        hierarchyConstK5 d p C θ Cξ := by rfl

/-- Real-valued optimal deepest level $L^* = \log_C((1 - \theta)\,\mathrm{TOL} / \mathrm{TOL}_0)$
(`App_proof_corollary.tex`, line 53). -/
noncomputable def amlmcRealLevel (C tol₀ θ tol : ℝ) : ℝ :=
  Real.logb C ((1 - θ) * tol / tol₀)

@[simp]
lemma amlmcRealLevel_apply (C tol₀ θ tol : ℝ) :
    amlmcRealLevel C tol₀ θ tol = Real.logb C ((1 - θ) * tol / tol₀) := by rfl

/-- Integer deepest level $L = \lceil L^* \rceil_+$ (`App_proof_corollary.tex`, line 52). -/
noncomputable def amlmcIntLevel (C tol₀ θ tol : ℝ) : ℕ :=
  ⌈amlmcRealLevel C tol₀ θ tol⌉₊

@[simp]
lemma amlmcIntLevel_apply (C tol₀ θ tol : ℝ) :
    amlmcIntLevel C tol₀ θ tol = ⌈amlmcRealLevel C tol₀ θ tol⌉₊ := by rfl

/-- The geometric sum expression $S(L)$ extended to real $L \in \mathbb{R}$
(`App_proof_corollary.tex`, lines 38--46): $L$ if $d = 2p$, and
$C^{1 - d/(2p)} (1 - C^{(1 - d/(2p)) L}) / (1 - C^{1 - d/(2p)})$ otherwise. -/
noncomputable def amlmcGeometricSum (d p C L : ℝ) : ℝ :=
  if d = 2 * p then L
  else C ^ (1 - d / (2 * p)) * ((1 - C ^ ((1 - d / (2 * p)) * L)) / (1 - C ^ (1 - d / (2 * p))))

@[simp]
lemma amlmcGeometricSum_apply (d p C L : ℝ) :
    amlmcGeometricSum d p C L =
      if d = 2 * p then L
      else C ^ (1 - d / (2 * p)) *
        ((1 - C ^ ((1 - d / (2 * p)) * L)) / (1 - C ^ (1 - d / (2 * p)))) := by rfl

/-- The factor $T(L)$ in Eq. (C.1) (`App_proof_corollary.tex`, lines 24--30) evaluated at
arbitrary real $L \in \mathbb{R}$. -/
noncomputable def amlmcFactorT (d p C tol₀ V₀ v₁ L : ℝ) : ℝ :=
  tol₀ ^ (-(d / p)) *
    (Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p))) +
      tol₀ * amlmcGeometricSum d p C L) ^ 2

@[simp]
lemma amlmcFactorT_apply (d p C tol₀ V₀ v₁ L : ℝ) :
    amlmcFactorT d p C tol₀ V₀ v₁ L =
      tol₀ ^ (-(d / p)) *
        (Real.sqrt (V₀ / v₁) / ((C⁻¹ - 1) * Real.sqrt (1 + C ^ (d / p))) +
          tol₀ * amlmcGeometricSum d p C L) ^ 2 := by rfl

/-- Continuous-level MLMC computational work evaluated at real $L = L^*(\mathrm{TOL})$
(Corollary 1, `adaptiveMLMC.tex`, lines 376--378, and `App_proof_corollary.tex`, Eq. (C.1)). -/
noncomputable def amlmcContinuousWorkReal (d p C tol₀ θ Cξ V₀ v₁ e₂ tol : ℝ) : ℝ :=
  (hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ / tol ^ 2) *
    amlmcFactorT d p C tol₀ V₀ v₁ (amlmcRealLevel C tol₀ θ tol)

@[simp]
lemma amlmcContinuousWorkReal_apply (d p C tol₀ θ Cξ V₀ v₁ e₂ tol : ℝ) :
    amlmcContinuousWorkReal d p C tol₀ θ Cξ V₀ v₁ e₂ tol =
      (hierarchyConstK3 e₂ v₁ * hierarchyConstK5 d p C θ Cξ / tol ^ 2) *
        amlmcFactorT d p C tol₀ V₀ v₁ (amlmcRealLevel C tol₀ θ tol) := by rfl

/-- Integer-level continuous-sample MLMC computational work `mlmcContinuousWork` at
$L = \lceil L^*(\mathrm{TOL}) \rceil_+$ (Remark 2, `adaptiveMLMC.tex`, lines 437--450). -/
noncomputable def amlmcContinuousWorkInt (d p C tol₀ θ Cξ V₀ v₁ e₂ tol : ℝ) : ℝ :=
  mlmcContinuousWork (amlmcIntLevel C tol₀ θ tol) θ Cξ tol
    (hierarchyV C tol₀ V₀ v₁) (hierarchyW C tol₀ d p e₂)

@[simp]
lemma amlmcContinuousWorkInt_apply (d p C tol₀ θ Cξ V₀ v₁ e₂ tol : ℝ) :
    amlmcContinuousWorkInt d p C tol₀ θ Cξ V₀ v₁ e₂ tol =
      mlmcContinuousWork (amlmcIntLevel C tol₀ θ tol) θ Cξ tol
        (hierarchyV C tol₀ V₀ v₁) (hierarchyW C tol₀ d p e₂) := by rfl

/-! ### Section 3.3 & Appendix A: Discrete Error Indicators and Stochastic Acceptance -/

/-- Elementwise error indicator $r(K) = \bar{\rho}_K h_K^{2 + d}$
(`algos_MLMC_adaptive.tex`, Eq. (A.1)). -/
noncomputable def cellErrorIndicator (d : ℝ) (ρBar h : ℝ) : ℝ :=
  ρBar * h ^ (2 + d)

@[simp]
lemma cellErrorIndicator_apply (d ρBar h : ℝ) :
    cellErrorIndicator d ρBar h = ρBar * h ^ (2 + d) := by rfl

/-- Signed global error estimate $e_{\mathrm{est}} = \sum_K r(K)$
(`algos_MLMC_adaptive.tex`, Eq. (A.2)). -/
noncomputable def signedErrorEstimate {ι : Type*} (s : Finset ι) (r : ι → ℝ) : ℝ :=
  ∑ K ∈ s, r K

@[simp]
lemma signedErrorEstimate_apply {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    signedErrorEstimate s r = ∑ K ∈ s, r K := by rfl

/-- Unsigned absolute error estimate $e_{\mathrm{est, abs}} = \sum_K |r(K)|$
(`algos_MLMC_adaptive.tex`, Eq. (A.3)). -/
noncomputable def absErrorEstimate {ι : Type*} (s : Finset ι) (r : ι → ℝ) : ℝ :=
  ∑ K ∈ s, |r K|

@[simp]
lemma absErrorEstimate_apply {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    absErrorEstimate s r = ∑ K ∈ s, |r K| := by rfl

/-- Lower-bounded approximate error density
$\bar{\rho} = \mathrm{sgn}(\tilde{\rho}) \max\{|\tilde{\rho}|, \delta\}$
(`implementation.tex`, Eq. (36)). -/
noncomputable def regularizedErrorDensity (ρTilde δ : ℝ) : ℝ :=
  (SignType.sign ρTilde : ℝ) * max |ρTilde| δ

@[simp]
lemma regularizedErrorDensity_apply (ρTilde δ : ℝ) :
    regularizedErrorDensity ρTilde δ = (SignType.sign ρTilde : ℝ) * max |ρTilde| δ := by rfl

/-- Stopping condition for Algorithm 2 (`algos_MLMC_adaptive.tex`, Eq. (A.4)):
every cell indicator is strictly below $C_S \mathrm{TOL}_\ell / \mathcal{N}_\ell$. -/
def meshStoppingCond {ι : Type*} (s : Finset ι) (r : ι → ℝ) (C_S tolL Ncal : ℝ) : Prop :=
  ∀ K ∈ s, r K < C_S * (tolL / Ncal)

@[simp]
lemma meshStoppingCond_iff {ι : Type*} (s : Finset ι) (r : ι → ℝ) (C_S tolL Ncal : ℝ) :
    meshStoppingCond s r C_S tolL Ncal ↔ ∀ K ∈ s, r K < C_S * (tolL / Ncal) := by rfl

/-- Cell refinement criterion for Algorithm 2 (`algos_MLMC_adaptive.tex`, Eq. (A.5)):
$r(K) \ge C_R \mathrm{TOL}_\ell / \mathcal{N}_\ell$. -/
def cellRefinementCond (rK C_R tolL Ncal : ℝ) : Prop :=
  C_R * (tolL / Ncal) ≤ rK

@[simp]
lemma cellRefinementCond_iff (rK C_R tolL Ncal : ℝ) :
    cellRefinementCond rK C_R tolL Ncal ↔ C_R * (tolL / Ncal) ≤ rK := by rfl

/-- Stochastic mesh acceptance condition (`adaptiveMLMC.tex`, Eq. (33)):
$|\int_{\mathcal{D}} \tilde{\rho}_k h_k^p\,dx| \le
(\mathrm{TOL}_{\mathrm{bias}} / R) |\int_{\mathcal{D}} \tilde{\rho}_k^{d/(p+d)}\,dx|$. -/
def stochAcceptanceCond {D : Type*} [MeasurableSpace D] (ν : Measure D)
    (d p tolBias R : ℝ) (ρTilde h : D → ℝ) : Prop :=
  |∫ x, ρTilde x * (h x) ^ p ∂ν| ≤
    (tolBias / R) * |∫ x, (ρTilde x) ^ (d / (p + d)) ∂ν|

@[simp]
lemma stochAcceptanceCond_iff {D : Type*} [MeasurableSpace D] (ν : Measure D)
    (d p tolBias R : ℝ) (ρTilde h : D → ℝ) :
    stochAcceptanceCond ν d p tolBias R ρTilde h ↔
      |∫ x, ρTilde x * (h x) ^ p ∂ν| ≤
        (tolBias / R) * |∫ x, (ρTilde x) ^ (d / (p + d)) ∂ν| := Iff.rfl

end Papers.arxiv_2206_10314

end
