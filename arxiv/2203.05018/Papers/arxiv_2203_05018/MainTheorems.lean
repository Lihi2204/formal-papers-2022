module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chentong Li, Changsheng Zhou, Junmin Liu,
   Yao Rong, "Application of neural-network hybrid models in estimating the infection functions
   of nonlinear epidemic models", arXiv:2203.05018 (v1), https://arxiv.org/abs/2203.05018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2203_05018.NeuralNet

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactness.Compact

/-!
# Vanishing Gradient and Infection-Function Estimability Theorems

This module formalizes the two main theorems of Section 3 of Li, Zhou, Liu, and Rong
(`arXiv:2203.05018v1`):

1. **Theorem 1 (`\label{th:gradient}`, Vanishing gradient / local flatness near the disease-free
   equilibrium)**: in the subcritical parameter region $A = \{\theta : R_0(f_\theta) < 1\}$, for
   initial states $x_0$ sufficiently close to $x_{\mathrm{DFE}} = (S^*, 0)$, the standard trajectory
   loss $L_\theta = \|x_I(x_0, f_\theta, \cdot) - D\|_{L^2}$ has arbitrarily small oscillation on
   a ball $B(\theta_0, a) \subseteq A$, its Fréchet derivative at $x_0 = x_{\mathrm{DFE}}$ vanishes
   identically, and adding the bifurcation penalty $\alpha \max(1 - R_0(f_\theta), 0)$
   ($\alpha > 0$) restores strict positivity on $A$ while leaving the supercritical regime
   $R_0(f_\theta) \ge 1$ unchanged.
2. **Theorem 2 (`\label{th:existence}`, Existence / identifiability and loss consistency)**: when
   $R_0(f^*) > 1$, uniform approximation $\|f_\theta - f^*\|_{C([0, T])} < \eta$ implies
   $L_\theta < \varepsilon$ via Grönwall stability and continuity of $R_0$; conversely, under
   Condition (C3) and density of $\{t \in (0, T) : x_I(t) \neq 0\}$, identical infected
   trajectories imply $f_1 = f_2$ on $[0, T]$, and on any compact parameter set $\Theta$ (such as
   bounded weight balls), sufficiently small loss $L_\theta < \delta$ guarantees
   $\sup_{t \in [0, T]} |f_\theta(t) - f^*(t)| < \varepsilon$.

## Main declarations

- `vanishing_gradient_oscillation`: local $\varepsilon$-flatness of `standardLoss` on a ball
  `Metric.ball θ₀ a ⊆ {θ | R₀ (fNet θ) < 1}` for `x₀` near `xDFE` (`\label{th:gradient}`).
- `fderiv_standardLoss_at_dfe`, `vanishing_gradient_norm_near_dfe`: exact vanishing of the
  Fréchet derivative at `xDFE` and smallness near `xDFE` under continuous differentiability.
- `bifurcationLoss_overcomes_vanishing`: strict positivity of the bifurcation penalty on
  `{θ | R₀ (fNet θ) < 1}` and exact agreement with `standardLoss` when `1 ≤ R₀ (fNet θ)`.
- `targetLoss_lt_of_uniform_close`: forward direction of Theorem 2 (`\label{th:existence}`).
- `control_eq_of_infected_traj_eq`: trajectory identifiability of $f$ from $x_I$ via Condition (C3).
- `uniform_close_of_targetLoss_lt`: converse consistency on compact parameter sets
  (`\label{th:existence}`).

## Source correspondence

From `main.tex` (`arXiv:2203.05018v1`, Section 3):

- Theorem 1 (`\label{th:gradient}`, lines 121–141): `vanishing_gradient_oscillation`,
  `fderiv_standardLoss_at_dfe`, `vanishing_gradient_norm_near_dfe`.
- Bifurcation-regularized loss `\eqref{eq:m}` (lines 148–151):
  `bifurcationLoss_overcomes_vanishing`.
- Theorem 2 (`\label{th:existence}`, lines 160–211): `targetLoss_lt_of_uniform_close`,
  `control_eq_of_infected_traj_eq`, `uniform_close_of_targetLoss_lt`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_05018

/-! ### Theorem 1: Vanishing Gradient and Local Flatness Near the Disease-Free Equilibrium -/

section Theorem1

variable {m₁ m₂ k : ℕ} {rest : List ℕ}

/-- **Theorem 1 (`\label{th:gradient}`, uniform local flatness on subcritical parameter balls)**:
suppose `sys` satisfies Conditions (C1)–(C6), $0 < T$, $D$ is continuous on $[0, T]$, and
$\theta_0$ lies in the subcritical set $A = \{\theta : R_0(f_\theta) < 1\}$ where
$\theta \mapsto R_0(f_\theta)$ is continuous. Then for every $\varepsilon > 0$, there exist a radius
$a > 0$ with $B(\theta_0, a) \subseteq A$ and an initial-state radius $\delta > 0$ such that
whenever $\|x_0 - x_{\mathrm{DFE}}\| < \delta$ and $\theta_1, \theta_2 \in B(\theta_0, a)$,
the standard loss satisfies $|L_{\theta_1}(x_0) - L_{\theta_2}(x_0)| < \varepsilon$. -/
theorem vanishing_gradient_oscillation {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 < T)
    {D : ℝ → EuclideanSpace ℝ (Fin m₂)} (hD : ContinuousOn D (Icc 0 T))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hout : netOutDim 1 k rest = 1)
    (hR₀_cont : Continuous (fun θ : NetParam 1 k rest ↦
      cond.hC6.R₀ (θ.evalScalar σ hout)))
    {θ₀ : NetParam 1 k rest}
    (hθ₀ : cond.hC6.R₀ (θ₀.evalScalar σ hout) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, Metric.ball θ₀ a ⊆ {θ | cond.hC6.R₀ (θ.evalScalar σ hout) < 1} ∧
      ∃ δ > 0, ∀ x₀ : HybridState m₁ m₂, ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ < δ →
        ∀ θ₁ ∈ Metric.ball θ₀ a, ∀ θ₂ ∈ Metric.ball θ₀ a,
          |standardLoss cond hT.le x₀ D (θ₁.evalScalar σ hout) -
            standardLoss cond hT.le x₀ D (θ₂.evalScalar σ hout)| < ε := by
  have hopen : IsOpen {θ : NetParam 1 k rest |
      cond.hC6.R₀ (θ.evalScalar σ hout) < 1} :=
    isOpen_lt hR₀_cont continuous_const
  obtain ⟨a, ha_pos, ha_sub⟩ := Metric.isOpen_iff.mp hopen θ₀ hθ₀
  let C : ℝ := Real.exp (cond.L₁ * T) * Real.sqrt T + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := (ε / 2) / C
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hC_pos
  refine ⟨a, ha_pos, ha_sub, δ, hδ_pos, fun x₀ hx₀ θ₁ _ θ₂ _ ↦ ?_⟩
  have hbound_loss : ∀ θ : NetParam 1 k rest,
      |standardLoss cond hT.le x₀ D (θ.evalScalar σ hout) - l2Norm T D| < ε / 2 := by
    intro θ
    set f := θ.evalScalar σ hout
    have hf : Continuous f := continuous_evalScalar_input hσ hout θ
    have hs := hybridSol_isHybridSol cond hT.le x₀ hf
    have hdfe_sol := hybridSol_isHybridSol cond hT.le (HybridEpidemicSystem.dfe cond.SStar) hf
    have hgr_all : ∀ t ∈ Icc 0 T,
        ‖(hybridSol cond hT.le x₀ f t).2‖ ≤ ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ *
          Real.exp (cond.L₁ * T) := by
      intro t ht
      have hgr := ODE.norm_sol_sub_le_of_perturbed
        (v₁ := fun r z ↦ sys.g z (f r)) (v₂ := fun r z ↦ sys.g z (f r))
        (s := fun _ ↦ univ) (L := cond.L₁) (δ := 0)
        hs.1 hs.2.2.2 (fun _ _ ↦ mem_univ _) hdfe_sol.1 hdfe_sol.2.2.2 (fun _ _ ↦ mem_univ _)
        (fun r _ u _ w _ ↦ cond.hC1.2 (f r) u w)
        (fun _ _ ↦ by simp) t ht
      rw [hs.2.1, hdfe_sol.2.1, gronwallBound_ε0, sub_zero,
        hybridSol_eq_dfe cond hT.le hf ht] at hgr
      have hcomp : ‖(hybridSol cond hT.le x₀ f t).2‖ ≤
          ‖hybridSol cond hT.le x₀ f t - HybridEpidemicSystem.dfe cond.SStar‖ := by
        have h2 : (hybridSol cond hT.le x₀ f t).2 =
            (hybridSol cond hT.le x₀ f t - HybridEpidemicSystem.dfe cond.SStar).2 := by
          simp [HybridEpidemicSystem.dfe_def]
        rw [h2]
        exact norm_snd_le _
      calc
        ‖(hybridSol cond hT.le x₀ f t).2‖ ≤
            ‖hybridSol cond hT.le x₀ f t - HybridEpidemicSystem.dfe cond.SStar‖ := hcomp
        _ ≤ ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * t) := hgr
        _ ≤ ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * T) := by
            gcongr
            · exact cond.hC1.1.le
            · exact ht.2
    have hl2_xI : l2Norm T (fun t ↦ (hybridSol cond hT.le x₀ f t).2) ≤
        ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * T) * Real.sqrt T := by
      have h1 := l2Norm_le_sqrt_mul_of_norm_le hT.le (by positivity)
        (continuous_snd.comp_continuousOn hs.1) hgr_all
      dsimp only [Function.comp_def] at h1
      linarith [mul_comm (Real.sqrt T)
        (‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * T))]
    have hrev : |standardLoss cond hT.le x₀ D f - l2Norm T D| ≤
        l2Norm T (fun t ↦ (hybridSol cond hT.le x₀ f t).2) := by
      have habs := abs_l2Norm_sub_l2Norm_le hT.le
        (continuous_snd.comp_continuousOn hs.1)
        (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin m₂)))) hD
      dsimp only [Function.comp_def] at habs
      have hnegD : l2Norm T ((fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin m₂))) - D) = l2Norm T D := by
        simp only [l2Norm_def, Pi.sub_apply, zero_sub, norm_neg]
      have hsub0 : ((fun t ↦ (hybridSol cond hT.le x₀ f t).2) -
          (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin m₂)))) =
          fun t ↦ (hybridSol cond hT.le x₀ f t).2 := by
        ext t; simp
      rw [hnegD, hsub0] at habs
      exact habs
    have hlt : ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * T) * Real.sqrt T <
        ε / 2 := by
      calc
        ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ * Real.exp (cond.L₁ * T) * Real.sqrt T
          < δ * (Real.exp (cond.L₁ * T) * Real.sqrt T) := by
            have hpos_fac : 0 < Real.exp (cond.L₁ * T) * Real.sqrt T := by positivity
            have hmul := mul_lt_mul_of_pos_right hx₀ hpos_fac
            linarith [mul_assoc ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖
              (Real.exp (cond.L₁ * T)) (Real.sqrt T)]
        _ < δ * C := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC_pos.ne'
    exact (hrev.trans hl2_xI).trans_lt hlt
  have h1 := hbound_loss θ₁
  have h2 := hbound_loss θ₂
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- **Exact vanishing of the Fréchet derivative at the disease-free equilibrium**: when started at
$x_0 = x_{\mathrm{DFE}} = (S^*, 0)$, the loss $\theta \mapsto L_\theta(x_{\mathrm{DFE}})$ is
identically equal to $\|D\|_{L^2([0, T])}$, so its Fréchet derivative vanishes everywhere. -/
theorem fderiv_standardLoss_at_dfe {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (D : ℝ → EuclideanSpace ℝ (Fin m₂))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hout : netOutDim 1 k rest = 1)
    (θ₀ : NetParam 1 k rest) :
    fderiv ℝ (fun θ : NetParam 1 k rest ↦
      standardLoss cond hT (HybridEpidemicSystem.dfe cond.SStar) D (θ.evalScalar σ hout))
      θ₀ = 0 := by
  have hconst : (fun θ : NetParam 1 k rest ↦
      standardLoss cond hT (HybridEpidemicSystem.dfe cond.SStar) D (θ.evalScalar σ hout)) =
      fun _ ↦ l2Norm T D := by
    ext θ
    have hf := continuous_evalScalar_input hσ hout θ
    have hint : l2SqIntegral T (fun t ↦
        (hybridSol cond hT (HybridEpidemicSystem.dfe cond.SStar)
          (θ.evalScalar σ hout) t).2 - D t) =
        l2SqIntegral T D := by
      refine integral_congr fun t ht ↦ ?_
      dsimp only
      rw [uIcc_of_le hT] at ht
      rw [infected_hybridSol_dfe cond hT hf ht, zero_sub, norm_neg]
    simp only [standardLoss_def, l2Norm_eq_sqrt_l2SqIntegral, hint]
  rw [hconst, fderiv_const_apply]

/-- **Smallness of the parameter gradient near the disease-free equilibrium
(`\label{th:gradient}`)**: whenever the parameter Fréchet derivative
$(x_0, \theta) \mapsto \nabla_\theta L_\theta(x_0)$ is continuous at
$(x_{\mathrm{DFE}}, \theta_0)$, for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\|x_0 - x_{\mathrm{DFE}}\| < \delta \implies \|\nabla_\theta L_{\theta_0}(x_0)\| < \varepsilon$. -/
theorem vanishing_gradient_norm_near_dfe {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (D : ℝ → EuclideanSpace ℝ (Fin m₂))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hout : netOutDim 1 k rest = 1)
    (θ₀ : NetParam 1 k rest)
    (hgrad_cont : ContinuousAt (fun p : HybridState m₁ m₂ × NetParam 1 k rest ↦
      fderiv ℝ (fun θ : NetParam 1 k rest ↦
        standardLoss cond hT p.1 D (θ.evalScalar σ hout)) p.2)
      (HybridEpidemicSystem.dfe cond.SStar, θ₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₀ : HybridState m₁ m₂, ‖x₀ - HybridEpidemicSystem.dfe cond.SStar‖ < δ →
      ‖fderiv ℝ (fun θ : NetParam 1 k rest ↦
        standardLoss cond hT x₀ D (θ.evalScalar σ hout)) θ₀‖ < ε := by
  let G : HybridState m₁ m₂ × NetParam 1 k rest → (NetParam 1 k rest →L[ℝ] ℝ) := fun p ↦
    fderiv ℝ (fun θ : NetParam 1 k rest ↦
      standardLoss cond hT p.1 D (θ.evalScalar σ hout)) p.2
  have hcont_x : ContinuousAt (fun x₀ : HybridState m₁ m₂ ↦ G (x₀, θ₀))
      (HybridEpidemicSystem.dfe cond.SStar) :=
    ContinuousAt.comp (g := G) (f := fun x₀ : HybridState m₁ m₂ ↦ (x₀, θ₀))
      hgrad_cont (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_x ε hε
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have h1 := hball hx₀
  dsimp only [G] at h1
  rw [fderiv_standardLoss_at_dfe cond hT D hσ hout θ₀, dist_zero_right] at h1
  exact h1

/-- **Role of the bifurcation penalty (`\eqref{eq:m}`)**: for $\alpha > 0$, on the subcritical
region $R_0(f_\theta) < 1$ the bifurcation-regularized loss strictly exceeds `standardLoss` by
$\alpha (1 - R_0(f_\theta)) > 0$, whereas in the supercritical regime $R_0(f_\theta) \ge 1$ it
reduces identically to `standardLoss`. -/
theorem bifurcationLoss_overcomes_vanishing {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (D : ℝ → EuclideanSpace ℝ (Fin m₂))
    {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    (cond.hC6.R₀ f < 1 →
      standardLoss cond hT x₀ D f < bifurcationLoss cond hT x₀ D cond.hC6.R₀ α f) ∧
    (1 ≤ cond.hC6.R₀ f →
      bifurcationLoss cond hT x₀ D cond.hC6.R₀ α f = standardLoss cond hT x₀ D f) := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · simp only [bifurcationLoss_def, lt_add_iff_pos_right]
    exact bifurcationPenalty_pos_of_lt_one hα hlt
  · simp only [bifurcationLoss_def, bifurcationPenalty_eq_zero_of_one_le hge, add_zero]

end Theorem1

/-! ### Theorem 2: Existence, Trajectory Identifiability, and Loss Consistency -/

section Theorem2

variable {m₁ m₂ : ℕ}

/-- **Theorem 2 (`\label{th:existence}`, forward consistency)**: if $R_0(f^*) > 1$ and $R_0$ is
locally above $1$ in a uniform neighborhood of $f^*$ on $[0, T]$, then for every $\varepsilon > 0$
there exists $\eta > 0$ such that any continuous $f$ with
$\sup_{t \in [0, T]} |f(t) - f^*(t)| < \eta$ satisfies
`targetLoss cond hT.le x₀ fStar cond.hC6.R₀ α f < ε`. -/
theorem targetLoss_lt_of_uniform_close {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 < T)
    (x₀ : HybridState m₁ m₂) {fStar : ℝ → ℝ} (hfStar : Continuous fStar)
    (hR₀_above : ∃ η₁ > 0, ∀ f : ℝ → ℝ, Continuous f →
      (∀ t ∈ Icc 0 T, |f t - fStar t| < η₁) → 1 ≤ cond.hC6.R₀ f)
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ f : ℝ → ℝ, Continuous f →
      (∀ t ∈ Icc 0 T, |f t - fStar t| < η) →
        targetLoss cond hT.le x₀ fStar cond.hC6.R₀ α f < ε := by
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hR₀_above
  let K : ℝ := Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) := by
      have hexp : 1 ≤ Real.exp (cond.L₁ * T) := Real.one_le_exp (by positivity [cond.hC1.1])
      have hdiv : 0 ≤ cond.L₂ / cond.L₁ := div_nonneg cond.hC2.1.le cond.hC1.1.le
      have hsub : 0 ≤ Real.exp (cond.L₁ * T) - 1 := sub_nonneg.mpr hexp
      positivity
    linarith
  let η : ℝ := min η₁ (ε / K)
  have hη_pos : 0 < η := lt_min hη₁_pos (div_pos hε hK_pos)
  refine ⟨η, hη_pos, fun f hf hclose ↦ ?_⟩
  have hclose₁ : ∀ t ∈ Icc 0 T, |f t - fStar t| < η₁ := fun t ht ↦
    (hclose t ht).trans_le (min_le_left _ _)
  have hpen : bifurcationPenalty cond.hC6.R₀ α f = 0 :=
    bifurcationPenalty_eq_zero_of_one_le (hη₁ f hf hclose₁)
  have hgr_bound : ∀ t ∈ Icc 0 T,
      ‖(hybridSol cond hT.le x₀ f t).2 - (hybridSol cond hT.le x₀ fStar t).2‖ ≤
        (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * η := by
    intro t ht
    have hgr := norm_hybridSol_sub_le cond hT.le x₀ hf hfStar (δ := η)
      (fun r hr ↦ (hclose r (Ioo_subset_Icc_self hr)).le) t ht
    rw [gronwallBound_of_K_ne_0 cond.hC1.1.ne'] at hgr
    simp only [zero_mul, zero_add] at hgr
    have hcomp : ‖(hybridSol cond hT.le x₀ f t).2 - (hybridSol cond hT.le x₀ fStar t).2‖ ≤
        ‖hybridSol cond hT.le x₀ f t - hybridSol cond hT.le x₀ fStar t‖ :=
      norm_snd_le (hybridSol cond hT.le x₀ f t - hybridSol cond hT.le x₀ fStar t)
    have hexp_mono : Real.exp (cond.L₁ * t) - 1 ≤ Real.exp (cond.L₁ * T) - 1 := by
      gcongr
      · exact cond.hC1.1.le
      · exact ht.2
    have hnonneg_div : 0 ≤ cond.L₂ * η / cond.L₁ :=
      div_nonneg (mul_nonneg cond.hC2.1.le hη_pos.le) cond.hC1.1.le
    calc
      ‖(hybridSol cond hT.le x₀ f t).2 - (hybridSol cond hT.le x₀ fStar t).2‖
        ≤ ‖hybridSol cond hT.le x₀ f t - hybridSol cond hT.le x₀ fStar t‖ := hcomp
      _ ≤ cond.L₂ * η / cond.L₁ * (Real.exp (cond.L₁ * t) - 1) := hgr
      _ ≤ cond.L₂ * η / cond.L₁ * (Real.exp (cond.L₁ * T) - 1) :=
          mul_le_mul_of_nonneg_left hexp_mono hnonneg_div
      _ = (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * η := by ring
  have hs_f := hybridSol_isHybridSol cond hT.le x₀ hf
  have hs_star := hybridSol_isHybridSol cond hT.le x₀ hfStar
  have hnonneg_C : 0 ≤ (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * η := by
    have hexp : 1 ≤ Real.exp (cond.L₁ * T) := Real.one_le_exp (by positivity [cond.hC1.1])
    have hdiv : 0 ≤ cond.L₂ / cond.L₁ := div_nonneg cond.hC2.1.le cond.hC1.1.le
    have hsub : 0 ≤ Real.exp (cond.L₁ * T) - 1 := sub_nonneg.mpr hexp
    positivity
  have hl2 : standardLoss cond hT.le x₀ (fun t ↦ (hybridSol cond hT.le x₀ fStar t).2) f ≤
      Real.sqrt T * ((cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * η) :=
    l2Norm_le_sqrt_mul_of_norm_le hT.le hnonneg_C
      ((continuous_snd.comp_continuousOn hs_f.1).sub (continuous_snd.comp_continuousOn hs_star.1))
      hgr_bound
  simp only [targetLoss_def, bifurcationLoss_def, hpen, add_zero]
  calc
    standardLoss cond hT.le x₀ (fun t ↦ (hybridSol cond hT.le x₀ fStar t).2) f
      ≤ η * (Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1)) := by
        linarith [show Real.sqrt T * ((cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * η) =
          η * (Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1)) by ring]
    _ < η * K := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
    _ ≤ (ε / K) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-- **Trajectory identifiability via Condition (C3)** (`\label{th:existence}`, converse core):
if $g_I$ depends only on $(x_I, y)$ (`InfectedDecoupled sys`), Condition (C3) holds, $f_1, f_2$
are continuous, their infected trajectories agree on $[0, T]$, and
$\{t \in (0, T) : x_I(t) \neq 0\}$ is dense in $[0, T]$, then $f_1(t) = f_2(t)$ for all
$t \in [0, T]$. -/
theorem control_eq_of_infected_traj_eq {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) (hdec : InfectedDecoupled sys)
    {T : ℝ} (hT : 0 < T) (x₀ : HybridState m₁ m₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (htraj : ∀ t ∈ Icc 0 T,
      (hybridSol cond hT.le x₀ f₁ t).2 = (hybridSol cond hT.le x₀ f₂ t).2)
    (hdense : Icc 0 T ⊆ closure {t ∈ Ioo 0 T | (hybridSol cond hT.le x₀ f₁ t).2 ≠ 0}) :
    EqOn f₁ f₂ (Icc 0 T) := by
  have hs₁ := hybridSol_isHybridSol cond hT.le x₀ hf₁
  have hs₂ := hybridSol_isHybridSol cond hT.le x₀ hf₂
  have hinj := (infectedInjectiveInControl_iff_injective sys).mp cond.hC3
  have hagree_open : ∀ t ∈ Ioo 0 T, (hybridSol cond hT.le x₀ f₁ t).2 ≠ 0 → f₁ t = f₂ t := by
    intro t ht hne
    have hev : (fun r ↦ (hybridSol cond hT.le x₀ f₁ r).2) =ᶠ[𝓝 t]
        (fun r ↦ (hybridSol cond hT.le x₀ f₂ r).2) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact htraj r hr
    have hd₁ : HasDerivAt (fun r ↦ (hybridSol cond hT.le x₀ f₁ r).2)
        (sys.gI (hybridSol cond hT.le x₀ f₁ t) (f₁ t)) t :=
      (hs₁.2.2.2 t ht).snd
    have hd₂ : HasDerivAt (fun r ↦ (hybridSol cond hT.le x₀ f₂ r).2)
        (sys.gI (hybridSol cond hT.le x₀ f₂ t) (f₂ t)) t :=
      (hs₂.2.2.2 t ht).snd
    have hg_eq : sys.gI (hybridSol cond hT.le x₀ f₁ t) (f₁ t) =
        sys.gI (hybridSol cond hT.le x₀ f₂ t) (f₂ t) :=
      hd₁.unique (hd₂.congr_of_eventuallyEq hev)
    have hstate_eq : hybridSol cond hT.le x₀ f₂ t =
        ((hybridSol cond hT.le x₀ f₂ t).1, (hybridSol cond hT.le x₀ f₁ t).2) := by
      ext <;> simp [htraj t (Ioo_subset_Icc_self ht)]
    rw [hstate_eq, hdec (hybridSol cond hT.le x₀ f₂ t).1 (hybridSol cond hT.le x₀ f₁ t).1] at hg_eq
    exact hinj (hybridSol cond hT.le x₀ f₁ t) hne hg_eq
  have hclosed : IsClosed {t : ℝ | f₁ t = f₂ t} := isClosed_eq hf₁ hf₂
  have hsub : {t ∈ Ioo 0 T | (hybridSol cond hT.le x₀ f₁ t).2 ≠ 0} ⊆ {t : ℝ | f₁ t = f₂ t} :=
    fun t ht ↦ hagree_open t ht.1 ht.2
  intro t ht
  exact hclosed.closure_subset_iff.mpr hsub (hdense ht)

/-- Positivity of `l2Norm` for continuous non-identically-zero trajectories on `[0, T]` (`0 < T`).
-/
theorem l2Norm_pos_of_ne_zero {T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin m₂)}
    (hu : ContinuousOn u (Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hne : u t₀ ≠ 0) :
    0 < l2Norm T u := by
  rw [l2Norm_def, Real.sqrt_pos, intervalIntegral.integral_of_le hT.le]
  have hcont_sq : ContinuousOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) := hu.norm.pow 2
  have hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ ‖u t‖ ^ 2 := fun _ _ ↦ sq_nonneg _
  have hpos_t₀ : 0 < ‖u t₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnonneg t (Ioc_subset_Icc_self ht))
    (hcont_sq.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr <| by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_sq.continuousWithinAt ht₀)
      (‖u t₀‖ ^ 2 / 2) (half_pos hpos_t₀)
    have hsub_supp : (Ioc 0 T ∩ Metric.ball t₀ δ) ⊆ Function.support (fun t ↦ ‖u t‖ ^ 2) := by
      intro t ⟨htIoc, htball⟩
      have hd := hball (Ioc_subset_Icc_self htIoc) htball
      rw [Real.dist_eq, abs_lt] at hd
      simp only [Function.mem_support, ne_eq]
      have : 0 < ‖u t‖ ^ 2 := by linarith
      exact this.ne'
    have hnonempty : (Ioo 0 T ∩ Metric.ball t₀ δ).Nonempty := by
      rcases lt_or_eq_of_le ht₀.1 with h0 | rfl
      · refine ⟨max (t₀ / 2) (t₀ - δ / 2), ?_, ?_⟩
        · constructor
          · exact lt_max_of_lt_left (half_pos h0)
          · exact max_lt (by linarith [ht₀.2]) (by linarith [ht₀.2])
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_left (t₀ / 2) (t₀ - δ / 2), le_max_right (t₀ / 2) (t₀ - δ / 2)]
          · exact sub_lt_iff_lt_add.mpr (max_lt (by linarith) (by linarith))
      · refine ⟨min (T / 2) (δ / 2), ?_, ?_⟩
        · exact ⟨lt_min (half_pos hT) (half_pos hδ),
            (min_le_left _ _).trans_lt (half_lt_self hT)⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos
            (lt_min (half_pos hT) (half_pos hδ))]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hopen_inter : IsOpen (Ioo 0 T ∩ Metric.ball t₀ δ) := isOpen_Ioo.inter Metric.isOpen_ball
    calc
      (0 : ℝ≥0∞) < volume (Ioo 0 T ∩ Metric.ball t₀ δ) :=
        hopen_inter.measure_pos volume hnonempty
      _ ≤ volume (Ioc 0 T ∩ Metric.ball t₀ δ) :=
        measure_mono (inter_subset_inter_left _ Ioo_subset_Ioc_self)
      _ = (volume.restrict (Ioc 0 T)) (Ioc 0 T ∩ Metric.ball t₀ δ) := by
        rw [Measure.restrict_apply' measurableSet_Ioc]
        congr 1
        ext x
        simp only [mem_inter_iff]
        tauto
      _ ≤ (volume.restrict (Ioc 0 T)) (Function.support fun t ↦ ‖u t‖ ^ 2) :=
        measure_mono hsub_supp

/-- **Theorem 2 (`\label{th:existence}`, converse uniform approximation on compact parameter
sets)**: suppose $g_I$ depends only on $(x_I, y)$, Condition (C3) holds, $0 < T$, $0 \le \alpha$,
$f^*$ is continuous with $\{t \in (0, T) : x_I(x_0, f^*, t) \neq 0\}$ dense in $[0, T]$, and
$\Theta_{\mathrm{set}}$ is a compact set of neural network parameters (such as a bounded weight
ball `Metric.closedBall 0 B`). Then for every $\varepsilon > 0$ there exists $\delta > 0$ such
that every $\theta \in \Theta_{\mathrm{set}}$ with
`targetLoss cond hT.le x₀ fStar cond.hC6.R₀ α (θ.evalScalar σ hout) < δ` satisfies
`∀ t ∈ Icc 0 T, |θ.evalScalar σ hout t - fStar t| < ε`. -/
theorem uniform_close_of_targetLoss_lt {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) (hdec : InfectedDecoupled sys)
    {T : ℝ} (hT : 0 < T) (x₀ : HybridState m₁ m₂)
    {fStar : ℝ → ℝ} (hfStar : Continuous fStar)
    (hdense : Icc 0 T ⊆ closure {t ∈ Ioo 0 T | (hybridSol cond hT.le x₀ fStar t).2 ≠ 0})
    {k : ℕ} {rest : List ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hout : netOutDim 1 k rest = 1)
    {ΘSet : Set (NetParam 1 k rest)} (hΘ_compact : IsCompact ΘSet)
    {α : ℝ} (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ ∈ ΘSet,
      targetLoss cond hT.le x₀ fStar cond.hC6.R₀ α (θ.evalScalar σ hout) < δ →
        ∀ t ∈ Icc 0 T, |θ.evalScalar σ hout t - fStar t| < ε := by
  let lossFn : NetParam 1 k rest → ℝ := fun θ ↦
    standardLoss cond hT.le x₀ (fun t ↦ (hybridSol cond hT.le x₀ fStar t).2)
      (θ.evalScalar σ hout)
  have hloss_cont : Continuous lossFn := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro r hr
    let G : ℝ := Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) + 1
    have hG_pos : 0 < G := by
      have h1 : 0 ≤ Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) := by
        have hexp : 1 ≤ Real.exp (cond.L₁ * T) := Real.one_le_exp (by positivity [cond.hC1.1])
        have hdiv : 0 ≤ cond.L₂ / cond.L₁ := div_nonneg cond.hC2.1.le cond.hC1.1.le
        have hsub : 0 ≤ Real.exp (cond.L₁ * T) - 1 := sub_nonneg.mpr hexp
        positivity
      linarith
    have hunif : UniformContinuousOn
        (fun q : NetParam 1 k rest × ℝ ↦ q.1.evalScalar σ hout q.2)
        (Metric.closedBall θ₀ 1 ×ˢ Icc 0 T) :=
      ((isCompact_closedBall θ₀ 1).prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_evalScalar_joint hσ hout).continuousOn
    obtain ⟨d, hd_pos, hd⟩ := Metric.uniformContinuousOn_iff.mp hunif (r / G) (div_pos hr hG_pos)
    refine ⟨min 1 d, lt_min zero_lt_one hd_pos, fun θ hθ ↦ ?_⟩
    have hθ_ball : θ ∈ Metric.closedBall θ₀ 1 :=
      Metric.mem_closedBall.mpr ((lt_min_iff.mp hθ).1.le)
    have hfn_close : ∀ t ∈ Icc 0 T,
        |θ.evalScalar σ hout t - θ₀.evalScalar σ hout t| ≤ r / G := by
      intro t ht
      have hdist : dist (θ, t) (θ₀, t) < d := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (lt_min_iff.mp hθ).2
      have hval :=
        hd (θ, t) ⟨hθ_ball, ht⟩ (θ₀, t) ⟨Metric.mem_closedBall_self zero_le_one, ht⟩ hdist
      rw [Real.dist_eq] at hval
      exact hval.le
    have hgr_t : ∀ t ∈ Icc 0 T,
        ‖(hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t).2 -
          (hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t).2‖ ≤
          (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * (r / G) := by
      intro t ht
      have hgr := norm_hybridSol_sub_le cond hT.le x₀
        (continuous_evalScalar_input hσ hout θ) (continuous_evalScalar_input hσ hout θ₀)
        (δ := r / G) (fun s hs ↦ hfn_close s (Ioo_subset_Icc_self hs)) t ht
      rw [gronwallBound_of_K_ne_0 cond.hC1.1.ne'] at hgr
      simp only [zero_mul, zero_add] at hgr
      have hcomp : ‖(hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t).2 -
          (hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t).2‖ ≤
          ‖hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t -
            hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t‖ :=
        norm_snd_le (hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t -
          hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t)
      have hexp_mono : Real.exp (cond.L₁ * t) - 1 ≤ Real.exp (cond.L₁ * T) - 1 := by
        gcongr
        · exact cond.hC1.1.le
        · exact ht.2
      have hnonneg_div : 0 ≤ cond.L₂ * (r / G) / cond.L₁ :=
        div_nonneg (mul_nonneg cond.hC2.1.le (div_nonneg hr.le hG_pos.le)) cond.hC1.1.le
      calc
        ‖(hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t).2 -
            (hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t).2‖
          ≤ cond.L₂ * (r / G) / cond.L₁ * (Real.exp (cond.L₁ * t) - 1) := hcomp.trans hgr
        _ ≤ cond.L₂ * (r / G) / cond.L₁ * (Real.exp (cond.L₁ * T) - 1) :=
            mul_le_mul_of_nonneg_left hexp_mono hnonneg_div
        _ = (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * (r / G) := by ring
    have hs_θ := hybridSol_isHybridSol cond hT.le x₀ (continuous_evalScalar_input hσ hout θ)
    have hs_θ₀ := hybridSol_isHybridSol cond hT.le x₀ (continuous_evalScalar_input hσ hout θ₀)
    have hs_star := hybridSol_isHybridSol cond hT.le x₀ hfStar
    have hnonneg_C : 0 ≤ (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * (r / G) := by
      have hexp : 1 ≤ Real.exp (cond.L₁ * T) := Real.one_le_exp (by positivity [cond.hC1.1])
      have hdiv : 0 ≤ cond.L₂ / cond.L₁ := div_nonneg cond.hC2.1.le cond.hC1.1.le
      have hsub : 0 ≤ Real.exp (cond.L₁ * T) - 1 := sub_nonneg.mpr hexp
      positivity
    have hl2_diff : l2Norm T (fun t ↦
        (hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t).2 -
          (hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t).2) ≤
        Real.sqrt T * ((cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * (r / G)) :=
      l2Norm_le_sqrt_mul_of_norm_le hT.le hnonneg_C
        ((continuous_snd.comp_continuousOn hs_θ.1).sub (continuous_snd.comp_continuousOn hs_θ₀.1))
        hgr_t
    rw [Real.dist_eq]
    have hrev := abs_l2Norm_sub_l2Norm_le hT.le
      (continuous_snd.comp_continuousOn hs_θ.1)
      (continuous_snd.comp_continuousOn hs_θ₀.1)
      (continuous_snd.comp_continuousOn hs_star.1)
    calc
      |lossFn θ - lossFn θ₀| ≤ l2Norm T (fun t ↦
          (hybridSol cond hT.le x₀ (θ.evalScalar σ hout) t).2 -
            (hybridSol cond hT.le x₀ (θ₀.evalScalar σ hout) t).2) := hrev
      _ ≤ (r / G) * (Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1)) := by
          linarith [show Real.sqrt T *
              ((cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1) * (r / G)) =
            (r / G) * (Real.sqrt T * (cond.L₂ / cond.L₁) * (Real.exp (cond.L₁ * T) - 1)) by ring]
      _ < (r / G) * G := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hr hG_pos)
      _ = r := div_mul_cancel₀ r hG_pos.ne'
  let badSet : Set (NetParam 1 k rest) :=
    {θ ∈ ΘSet | ∃ t ∈ Icc 0 T, ε ≤ |θ.evalScalar σ hout t - fStar t|}
  have hbad_eq : badSet = Prod.fst '' {p ∈ ΘSet ×ˢ Icc (0 : ℝ) T |
      ε ≤ |p.1.evalScalar σ hout p.2 - fStar p.2|} := by
    ext θ
    simp [badSet, and_assoc]
  have hcont_diff : Continuous (fun p : NetParam 1 k rest × ℝ ↦
      |p.1.evalScalar σ hout p.2 - fStar p.2|) :=
    ((continuous_evalScalar_joint hσ hout).sub (hfStar.comp continuous_snd)).abs
  have hbad_compact : IsCompact badSet := by
    rw [hbad_eq]
    exact ((hΘ_compact.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const hcont_diff)).image continuous_fst
  by_cases hbad_empty : badSet = ∅
  · refine ⟨1, zero_lt_one, fun θ hθ _ t ht ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hmem : θ ∈ badSet := ⟨hθ, t, ht, hge⟩
    rw [hbad_empty] at hmem
    exact hmem
  · obtain ⟨θMin, hθMin_mem, hθMin_isMin⟩ := hbad_compact.exists_isMinOn
      (Set.nonempty_iff_ne_empty.mpr hbad_empty) hloss_cont.continuousOn
    have hloss_pos : 0 < lossFn θMin := by
      have hne_fn : ¬ EqOn (θMin.evalScalar σ hout) fStar (Icc 0 T) := by
        intro heq
        obtain ⟨_, t₀, ht₀, hge⟩ := hθMin_mem
        rw [heq ht₀, sub_self, abs_zero] at hge
        linarith
      have hne_traj : ¬ ∀ t ∈ Icc 0 T,
          (hybridSol cond hT.le x₀ (θMin.evalScalar σ hout) t).2 =
            (hybridSol cond hT.le x₀ fStar t).2 := by
        intro htraj
        exact hne_fn (control_eq_of_infected_traj_eq cond hdec hT x₀ hfStar
          (continuous_evalScalar_input hσ hout θMin) (fun t ht ↦ (htraj t ht).symm) hdense).symm
      push Not at hne_traj
      obtain ⟨t₁, ht₁, hne_t₁⟩ := hne_traj
      have hs_min :=
        hybridSol_isHybridSol cond hT.le x₀ (continuous_evalScalar_input hσ hout θMin)
      have hs_star := hybridSol_isHybridSol cond hT.le x₀ hfStar
      exact l2Norm_pos_of_ne_zero hT
        ((continuous_snd.comp_continuousOn hs_min.1).sub
          (continuous_snd.comp_continuousOn hs_star.1))
        ht₁ (sub_ne_zero.mpr hne_t₁)
    refine ⟨lossFn θMin, hloss_pos, fun θ hθ hlt t ht ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hmem : θ ∈ badSet := ⟨hθ, t, ht, hge⟩
    have hmin_le : lossFn θMin ≤ lossFn θ := hθMin_isMin hmem
    have hpen_nonneg : 0 ≤ bifurcationPenalty cond.hC6.R₀ α (θ.evalScalar σ hout) := by
      simp only [bifurcationPenalty_def]
      exact mul_nonneg hα (le_max_right _ _)
    have hle_target : lossFn θ ≤
        targetLoss cond hT.le x₀ fStar cond.hC6.R₀ α (θ.evalScalar σ hout) := by
      simp only [targetLoss_def, bifurcationLoss_def, lossFn]
      linarith
    linarith

end Theorem2

end Papers.arxiv_2203_05018
