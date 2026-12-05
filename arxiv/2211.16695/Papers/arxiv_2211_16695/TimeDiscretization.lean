module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.MomentCalculus
public import Papers.arxiv_2211_16695.Errata

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Semi-Discrete Time Discretization (`arXiv:2211.16695v1`, Section 5.1)

Formalization of Section 5.1 (eqs. 5.1–5.3) of Zhang, Song, Shi, and Tang, *A fully asymptotic
preserving decomposed multi-group method for the frequency-dependent radiative transfer equations*
(`arXiv:2211.16695v1`), on canonical `Space3` / `Sphere3` carriers:

- **Section 5.1** (eqs. 5.1–5.3): Semi-discrete decomposed multi-group scheme
  (`SolvesSemiDiscreteDecomposed`), macroscopic zeroth/first-moment system
  (`SolvesSemiDiscreteMacro`), implicit `Q`-update equation (`SolvesSemiDiscreteQUpdate`),
  derivation of the macroscopic moment system (`semiDiscreteDecomposed_implies_macro`),
  simplified divergence/gradient moment form (`semiDiscreteMacro_simplified_moments`),
  and simultaneous non-vacuity (`semiDiscrete_nonvacuity`).

The asymptotic-preserving diffusion limits of Sections 5.2–5.3 are formalized in
`Papers.arxiv_2211_16695.TimeDiscretizationLimits`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### 1. Section 5.1 — Semi-discrete scheme and moment system (eqs. 5.1–5.3) -/

/-- Semi-discrete decomposed multi-group scheme (eqs. 5.1a–b) at spatial point `x`. -/
def SolvesSemiDiscreteDecomposed {G : ℕ} (C P_0 C_v L_a L_s Δt : ℝ)
    (σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ) (B_next : Fin G → Space3 → ℝ)
    (I_prev I_next : Fin G → Space3 → Sphere3 → ℝ) (T_prev T_next : Space3 → ℝ)
    (x : Space3) : Prop :=
  (∀ (g : Fin G) (Ω : Sphere3),
    (1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt +
      ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
        angQ (I_prev g y) Ω) x⟫_ℝ =
    L_a * (σ_a2 g x * B_next g x - σ_a1 g x * angRho (I_next g x)) -
      (L_a + L_s) * σ_t g x * ⟪Ω.1, angR (I_next g x)⟫_ℝ -
      (L_a * σ_a g x + L_s * σ_s g x) * angQ (I_prev g x) Ω) ∧
  (C_v / (C * P_0)) * (T_next x - T_prev x) / Δt =
    ∑ g : Fin G, 4 * Real.pi * L_a *
      (σ_a1 g x * angRho (I_next g x) - σ_a2 g x * B_next g x)

/-- Unfolding lemma for `SolvesSemiDiscreteDecomposed`. -/
@[simp] theorem solvesSemiDiscreteDecomposed_iff {G : ℕ} {C P_0 C_v L_a L_s Δt : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ} {B_next : Fin G → Space3 → ℝ}
    {I_prev I_next : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ} {x : Space3} :
    SolvesSemiDiscreteDecomposed C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_a σ_s σ_t B_next
      I_prev I_next T_prev T_next x ↔
      (∀ (g : Fin G) (Ω : Sphere3),
        (1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
            angQ (I_prev g y) Ω) x⟫_ℝ =
        L_a * (σ_a2 g x * B_next g x - σ_a1 g x * angRho (I_next g x)) -
          (L_a + L_s) * σ_t g x * ⟪Ω.1, angR (I_next g x)⟫_ℝ -
          (L_a * σ_a g x + L_s * σ_s g x) * angQ (I_prev g x) Ω) ∧
      (C_v / (C * P_0)) * (T_next x - T_prev x) / Δt =
        ∑ g : Fin G, 4 * Real.pi * L_a *
          (σ_a1 g x * angRho (I_next g x) - σ_a2 g x * B_next g x) :=
  Iff.rfl

/-- Semi-discrete macroscopic zeroth/first-moment system (eqs. 5.2a–c) at `x`. -/
def SolvesSemiDiscreteMacro {G : ℕ} (C P_0 C_v L_a L_s Δt : ℝ)
    (σ_a1 σ_a2 σ_t : Fin G → Space3 → ℝ) (B_next : Fin G → Space3 → ℝ)
    (ρ_prev ρ_next : Fin G → Space3 → ℝ) (R_prev R_next : Fin G → Space3 → Space3)
    (Q_prev : Fin G → Space3 → Sphere3 → ℝ) (T_prev T_next : Space3 → ℝ)
    (x : Space3) : Prop :=
  (∀ g : Fin G,
    (1 / C) * (ρ_next g x - ρ_prev g x) / Δt +
      angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R_next g y⟫_ℝ) x⟫_ℝ) =
    L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x)) ∧
  (∀ g : Fin G,
    (1 / (3 * C * Δt)) • (R_next g x - R_prev g x) +
      angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ρ_next g y + Q_prev g y Ω) x⟫_ℝ • Ω.1) =
    -((L_a + L_s) * σ_t g x / 3) • R_next g x) ∧
  (C_v / (C * P_0)) * (T_next x - T_prev x) / Δt =
    ∑ g : Fin G, 4 * Real.pi * L_a * (σ_a1 g x * ρ_next g x - σ_a2 g x * B_next g x)

/-- Unfolding lemma for `SolvesSemiDiscreteMacro`. -/
@[simp] theorem solvesSemiDiscreteMacro_iff {G : ℕ} {C P_0 C_v L_a L_s Δt : ℝ}
    {σ_a1 σ_a2 σ_t : Fin G → Space3 → ℝ} {B_next : Fin G → Space3 → ℝ}
    {ρ_prev ρ_next : Fin G → Space3 → ℝ} {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ} {x : Space3} :
    SolvesSemiDiscreteMacro C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_t B_next
      ρ_prev ρ_next R_prev R_next Q_prev T_prev T_next x ↔
      (∀ g : Fin G,
        (1 / C) * (ρ_next g x - ρ_prev g x) / Δt +
          angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R_next g y⟫_ℝ) x⟫_ℝ) =
        L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x)) ∧
      (∀ g : Fin G,
        (1 / (3 * C * Δt)) • (R_next g x - R_prev g x) +
          angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ρ_next g y + Q_prev g y Ω) x⟫_ℝ • Ω.1) =
        -((L_a + L_s) * σ_t g x / 3) • R_next g x) ∧
      (C_v / (C * P_0)) * (T_next x - T_prev x) / Δt =
        ∑ g : Fin G, 4 * Real.pi * L_a * (σ_a1 g x * ρ_next g x - σ_a2 g x * B_next g x) :=
  Iff.rfl

/-- Implicit semi-discrete `Q`-update linear transport equation (eq. 5.3) at `x`. -/
def SolvesSemiDiscreteQUpdate {G : ℕ} (C L_a L_s Δt : ℝ)
    (σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ) (B_next : Fin G → Space3 → ℝ)
    (ρ_prev ρ_next : Fin G → Space3 → ℝ) (R_prev R_next : Fin G → Space3 → Space3)
    (Q_prev Q_next : Fin G → Space3 → Sphere3 → ℝ) (x : Space3) : Prop :=
  ∀ (g : Fin G) (Ω : Sphere3),
    (1 / C) * (ρ_next g x - ρ_prev g x) / Δt +
      (1 / C) * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ / Δt +
      (1 / C) * (Q_next g x Ω - Q_prev g x Ω) / Δt +
      ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ =
    L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) -
      (L_a + L_s) * σ_t g x * ⟪Ω.1, R_next g x⟫_ℝ -
      (L_a * σ_a g x + L_s * σ_s g x) * Q_next g x Ω

/-- Unfolding lemma for `SolvesSemiDiscreteQUpdate`. -/
@[simp] theorem solvesSemiDiscreteQUpdate_iff {G : ℕ} {C L_a L_s Δt : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ} {B_next : Fin G → Space3 → ℝ}
    {ρ_prev ρ_next : Fin G → Space3 → ℝ} {R_prev R_next : Fin G → Space3 → Space3}
    {Q_prev Q_next : Fin G → Space3 → Sphere3 → ℝ} {x : Space3} :
    SolvesSemiDiscreteQUpdate C L_a L_s Δt σ_a1 σ_a2 σ_a σ_s σ_t B_next
      ρ_prev ρ_next R_prev R_next Q_prev Q_next x ↔
      ∀ (g : Fin G) (Ω : Sphere3),
        (1 / C) * (ρ_next g x - ρ_prev g x) / Δt +
          (1 / C) * ⟪Ω.1, R_next g x - R_prev g x⟫_ℝ / Δt +
          (1 / C) * (Q_next g x Ω - Q_prev g x Ω) / Δt +
          ⟪Ω.1, gradient (fun y ↦ ρ_next g y + ⟪Ω.1, R_next g y⟫_ℝ + Q_next g y Ω) x⟫_ℝ =
        L_a * (σ_a2 g x * B_next g x - σ_a1 g x * ρ_next g x) -
          (L_a + L_s) * σ_t g x * ⟪Ω.1, R_next g x⟫_ℝ -
          (L_a * σ_a g x + L_s * σ_s g x) * Q_next g x Ω :=
  Iff.rfl

private lemma gradient_fun_add {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x :=
  TauCeti.gradient_add hf hg

private lemma gradient_fun_sub {f g : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x :=
  TauCeti.gradient_sub hf hg

private lemma gradient_const_val (c : ℝ) (x : Space3) :
    gradient (fun _ : Space3 ↦ c) x = 0 := by
  rw [gradient, fderiv_const_apply, map_zero]

private lemma angAvgVec_add {u v : Sphere3 → Space3} (hu : Integrable u (sphereMeasure 3))
    (hv : Integrable v (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ u Ω + v Ω) = angAvgVec u + angAvgVec v := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_add hu hv, smul_add]

private lemma angAvgVec_sub {u v : Sphere3 → Space3} (hu : Integrable u (sphereMeasure 3))
    (hv : Integrable v (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ u Ω - v Ω) = angAvgVec u - angAvgVec v := by
  rw [angAvgVec_def, angAvgVec_def, angAvgVec_def, integral_sub hu hv, smul_sub]

private lemma angAvgVec_const_smul (c : ℝ) (u : Sphere3 → Space3) :
    angAvgVec (fun Ω ↦ c • u Ω) = c • angAvgVec u := by
  rw [angAvgVec_def, angAvgVec_def, integral_smul, smul_comm]

private lemma integrable_smul_sphere {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    Integrable (fun Ω : Sphere3 ↦ f Ω • Ω.1) (sphereMeasure 3) :=
  hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])

private lemma angAvgVec_smul_eq_third_angR {f : Sphere3 → ℝ}
    (hf : Integrable f (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ f Ω • Ω.1) = (1 / 3 : ℝ) • angR f := by
  ext i
  rw [angAvgVec_ofLp (integrable_smul_sphere hf) i, PiLp.smul_apply, smul_eq_mul, angR_ofLp hf i,
    show (fun Ω : Sphere3 ↦ (f Ω • Ω.1).ofLp i) = fun Ω ↦ Ω.1.ofLp i * f Ω from
      funext fun Ω ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_comm]]
  ring

private lemma angAvgVec_directional_grad_inner_eq_zero {R : Space3 → Space3} {x : Space3}
    (hR : DifferentiableAt ℝ R x) :
    angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ • Ω.1) = 0 := by
  refine angAvgVec_smul_sphere_eq_zero (integrable_directional_grad_inner hR) fun i ↦ ?_
  rw [show (fun Ω : Sphere3 ↦ Ω.1.ofLp i * ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ) =
      fun Ω ↦ Ω.1.ofLp i * ⟪Ω.1, (fderiv ℝ R x).adjoint Ω.1⟫_ℝ from
      funext fun Ω ↦ by rw [gradient_inner_adjoint hR Ω]]
  exact angAvg_eq_zero_of_odd fun Ω ↦ by
    simp only [PiLp.neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg, neg_mul]

private lemma integrable_angQ {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    Integrable (angQ f) (sphereMeasure 3) := by
  rw [show angQ f = fun Ω ↦ f Ω - angRho f - ⟪Ω.1, angR f⟫_ℝ from funext (angQ_eq f)]
  exact (hf.sub (integrable_const _)).sub (integrable_sphere_inner _)

private lemma grad_angQ_eq {F : Space3 → Sphere3 → ℝ} {x : Space3}
    (hF : SphereSpaceReg F x) (Ω : Sphere3) :
    ⟪Ω.1, gradient (fun y ↦ angQ (F y) Ω) x⟫_ℝ =
      ⟪Ω.1, gradient (fun y ↦ F y Ω) x⟫_ℝ - ⟪Ω.1, gradient (fun y ↦ angRho (F y)) x⟫_ℝ -
        ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (F y)⟫_ℝ) x⟫_ℝ := by
  have hρ : DifferentiableAt ℝ (fun y ↦ angRho (F y)) x := by
    simp_rw [angRho_def]; exact (hasFDerivAt_angAvg hF).differentiableAt
  have hR : DifferentiableAt ℝ (fun y ↦ angR (F y)) x := differentiableAt_angR_of_spaceReg hF
  rw [sphereSpaceReg_iff] at hF
  obtain ⟨r, hr, _, hdiff, _⟩ := hF
  have hd1 : DifferentiableAt ℝ (fun y ↦ F y Ω) x := hdiff x (Metric.mem_ball_self hr) Ω
  have hd2 : DifferentiableAt ℝ (fun y ↦ ⟪Ω.1, angR (F y)⟫_ℝ) x :=
    (innerSL ℝ Ω.1).differentiableAt.comp x hR
  rw [show (fun y ↦ angQ (F y) Ω) = fun y ↦ F y Ω - angRho (F y) - ⟪Ω.1, angR (F y)⟫_ℝ from
      funext fun y ↦ angQ_eq (F y) Ω,
    gradient_fun_sub (hd1.fun_sub hρ) hd2, gradient_fun_sub hd1 hρ, inner_sub_right,
    inner_sub_right]

private lemma integrable_grad_angQ_of_reg {F : Space3 → Sphere3 → ℝ} {x : Space3}
    (hF : SphereSpaceReg F x) :
    Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ angQ (F y) Ω) x⟫_ℝ)
      (sphereMeasure 3) := by
  rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ angQ (F y) Ω) x⟫_ℝ) = fun Ω ↦
      ⟪Ω.1, gradient (fun y ↦ F y Ω) x⟫_ℝ - ⟪Ω.1, gradient (fun y ↦ angRho (F y)) x⟫_ℝ -
        ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (F y)⟫_ℝ) x⟫_ℝ from funext (grad_angQ_eq hF)]
  exact ((integrable_inner_gradient_of_reg hF).sub (integrable_sphere_inner _)).sub
    (integrable_directional_grad_inner (differentiableAt_angR_of_spaceReg hF))

private lemma angAvg_grad_angQ_eq_zero {F : Space3 → Sphere3 → ℝ} {x : Space3}
    (hF : SphereSpaceReg F x) :
    angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ angQ (F y) Ω) x⟫_ℝ) = 0 := by
  have hR : DifferentiableAt ℝ (fun y ↦ angR (F y)) x := differentiableAt_angR_of_spaceReg hF
  have hi12 : Integrable (fun Ω : Sphere3 ↦
      ⟪Ω.1, gradient (fun y ↦ F y Ω) x⟫_ℝ - ⟪Ω.1, gradient (fun y ↦ angRho (F y)) x⟫_ℝ)
      (sphereMeasure 3) := (integrable_inner_gradient_of_reg hF).sub (integrable_sphere_inner _)
  rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ angQ (F y) Ω) x⟫_ℝ) = fun Ω ↦
      ⟪Ω.1, gradient (fun y ↦ F y Ω) x⟫_ℝ - ⟪Ω.1, gradient (fun y ↦ angRho (F y)) x⟫_ℝ -
        ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (F y)⟫_ℝ) x⟫_ℝ from funext (grad_angQ_eq hF),
    angAvg_sub hi12 (integrable_directional_grad_inner hR),
    angAvg_sub (integrable_inner_gradient_of_reg hF) (integrable_sphere_inner _),
    angAvg_inner_gradient_ang_decomp hF, angAvg_inner, angAvg_directional_grad_inner_eq_div hR]
  ring

private lemma differentiableAt_angQ_of_reg {F : Space3 → Sphere3 → ℝ} {x : Space3}
    (hF : SphereSpaceReg F x) (Ω : Sphere3) :
    DifferentiableAt ℝ (fun y ↦ angQ (F y) Ω) x := by
  have hρ : DifferentiableAt ℝ (fun y ↦ angRho (F y)) x := by
    simp_rw [angRho_def]; exact (hasFDerivAt_angAvg hF).differentiableAt
  have hR : DifferentiableAt ℝ (fun y ↦ angR (F y)) x := differentiableAt_angR_of_spaceReg hF
  rw [sphereSpaceReg_iff] at hF; obtain ⟨r, hr, _, hdiff, _⟩ := hF
  rw [show (fun y ↦ angQ (F y) Ω) = fun y ↦ F y Ω - angRho (F y) - ⟪Ω.1, angR (F y)⟫_ℝ from
    funext fun y ↦ angQ_eq (F y) Ω]
  exact ((hdiff x (Metric.mem_ball_self hr) Ω).fun_sub hρ).fun_sub
    ((innerSL ℝ Ω.1).differentiableAt.comp x hR)

/-- **Section 5.1 (eqs. 5.1 → 5.2)**: taking zeroth and first angular moments of the semi-discrete
decomposed scheme (5.1) yields the coupled semi-discrete macroscopic system (5.2). -/
theorem semiDiscreteDecomposed_implies_macro {G : ℕ} {C P_0 C_v L_a L_s Δt : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ} {B_next : Fin G → Space3 → ℝ}
    {I_prev I_next : Fin G → Space3 → Sphere3 → ℝ} {T_prev T_next : Space3 → ℝ} {x : Space3}
    (hsol : SolvesSemiDiscreteDecomposed C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_a σ_s σ_t B_next
      I_prev I_next T_prev T_next x)
    (hreg_next : ∀ g, SphereSpaceReg (I_next g) x)
    (hreg_prev : ∀ g, SphereSpaceReg (I_prev g) x) :
    SolvesSemiDiscreteMacro C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_t B_next
      (fun g y ↦ angRho (I_prev g y)) (fun g y ↦ angRho (I_next g y))
      (fun g y ↦ angR (I_prev g y)) (fun g y ↦ angR (I_next g y))
      (fun g y ↦ angQ (I_prev g y)) T_prev T_next x := by
  rw [solvesSemiDiscreteDecomposed_iff] at hsol
  rw [solvesSemiDiscreteMacro_iff]
  have hρ_n : ∀ g, DifferentiableAt ℝ (fun y ↦ angRho (I_next g y)) x := fun g ↦ by
    simp_rw [angRho_def]; exact (hasFDerivAt_angAvg (hreg_next g)).differentiableAt
  have hR_n : ∀ g, DifferentiableAt ℝ (fun y ↦ angR (I_next g y)) x := fun g ↦
    differentiableAt_angR_of_spaceReg (hreg_next g)
  have hint_n : ∀ g, Integrable (I_next g x) (sphereMeasure 3) := fun g ↦ by
    have h := hreg_next g; rw [sphereSpaceReg_iff] at h; obtain ⟨r, hr, hc, _, _⟩ := h
    exact integrable_of_continuous_sphere3 (hc x (Metric.mem_ball_self hr))
  have hint_p : ∀ g, Integrable (I_prev g x) (sphereMeasure 3) := fun g ↦ by
    have h := hreg_prev g; rw [sphereSpaceReg_iff] at h; obtain ⟨r, hr, hc, _, _⟩ := h
    exact integrable_of_continuous_sphere3 (hc x (Metric.mem_ball_self hr))
  have hgrad3 : ∀ g Ω, ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
        angQ (I_prev g y) Ω) x⟫_ℝ =
      ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y)) x⟫_ℝ +
        ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (I_next g y)⟫_ℝ) x⟫_ℝ +
        ⟪Ω.1, gradient (fun y ↦ angQ (I_prev g y) Ω) x⟫_ℝ := fun g Ω ↦ by
    have hdR : DifferentiableAt ℝ (fun y ↦ ⟪Ω.1, angR (I_next g y)⟫_ℝ) x :=
      (innerSL ℝ Ω.1).differentiableAt.comp x (hR_n g)
    rw [gradient_fun_add ((hρ_n g).fun_add hdR) (differentiableAt_angQ_of_reg (hreg_prev g) Ω),
      gradient_fun_add (hρ_n g) hdR, inner_add_right, inner_add_right]
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, hsol.2⟩
  · have havg := congrArg angAvg (funext (hsol.1 g))
    have hint_dt : Integrable (fun Ω : Sphere3 ↦
        (1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt) (sphereMeasure 3) :=
      (((hint_n g).sub (hint_p g)).const_mul (1 / C)).div_const Δt
    have hi_g12 : Integrable (fun Ω : Sphere3 ↦
        ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y)) x⟫_ℝ +
          ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (I_next g y)⟫_ℝ) x⟫_ℝ) (sphereMeasure 3) :=
      (integrable_sphere_inner _).add (integrable_directional_grad_inner (hR_n g))
    have hint_grad : Integrable (fun Ω : Sphere3 ↦
        ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
          angQ (I_prev g y) Ω) x⟫_ℝ) (sphereMeasure 3) := by
      simp_rw [hgrad3 g]; exact hi_g12.add (integrable_grad_angQ_of_reg (hreg_prev g))
    have hi_r1 : Integrable (fun Ω : Sphere3 ↦
        L_a * (σ_a2 g x * B_next g x - σ_a1 g x * angRho (I_next g x)) -
          (L_a + L_s) * σ_t g x * ⟪Ω.1, angR (I_next g x)⟫_ℝ) (sphereMeasure 3) :=
      (integrable_const _).sub ((integrable_sphere_inner _).const_mul _)
    rw [angAvg_add hint_dt hint_grad,
      show (fun Ω ↦ (1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt) =
        fun Ω ↦ ((1 / C) / Δt) * (I_next g x Ω - I_prev g x Ω) from funext fun _ ↦ by ring,
      angAvg_const_mul, angAvg_sub (hint_n g) (hint_p g), ← angRho_def, ← angRho_def] at havg
    simp_rw [hgrad3 g] at havg
    rw [angAvg_add hi_g12 (integrable_grad_angQ_of_reg (hreg_prev g)),
      angAvg_add (integrable_sphere_inner _) (integrable_directional_grad_inner (hR_n g)),
      angAvg_inner, angAvg_grad_angQ_eq_zero (hreg_prev g), zero_add, add_zero,
      angAvg_sub hi_r1 ((integrable_angQ (hint_p g)).const_mul _),
      angAvg_sub (integrable_const _) ((integrable_sphere_inner _).const_mul _),
      angAvg_const, angAvg_const_mul, angAvg_inner, angAvg_const_mul,
      angAvg_angQ_eq_zero (hint_p g)] at havg
    rw [show 1 / C * (angRho (I_next g x) - angRho (I_prev g x)) / Δt =
      1 / C / Δt * (angRho (I_next g x) - angRho (I_prev g x)) from by ring]
    linarith
  · have hvec := congrArg angAvgVec (funext fun Ω ↦ congrArg (· • Ω.1) (hsol.1 g Ω))
    have hgrad2 : ∀ Ω, ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
          angQ (I_prev g y) Ω) x⟫_ℝ =
        ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + angQ (I_prev g y) Ω) x⟫_ℝ +
          ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, angR (I_next g y)⟫_ℝ) x⟫_ℝ := fun Ω ↦ by
      rw [hgrad3 g Ω, gradient_fun_add (hρ_n g) (differentiableAt_angQ_of_reg (hreg_prev g) Ω),
        inner_add_right]; ring
    have hint_g1 : Integrable (fun Ω : Sphere3 ↦
        ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + angQ (I_prev g y) Ω) x⟫_ℝ)
        (sphereMeasure 3) := by
      rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) +
            angQ (I_prev g y) Ω) x⟫_ℝ) = fun Ω ↦
          ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y)) x⟫_ℝ +
            ⟪Ω.1, gradient (fun y ↦ angQ (I_prev g y) Ω) x⟫_ℝ from funext fun Ω ↦ by
        rw [gradient_fun_add (hρ_n g) (differentiableAt_angQ_of_reg (hreg_prev g) Ω),
          inner_add_right]]
      exact (integrable_sphere_inner _).add (integrable_grad_angQ_of_reg (hreg_prev g))
    have hint_sub : Integrable (fun Ω : Sphere3 ↦ I_next g x Ω - I_prev g x Ω) (sphereMeasure 3) :=
      (hint_n g).sub (hint_p g)
    have hint_dt : Integrable (fun Ω : Sphere3 ↦
        ((1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt) • Ω.1) (sphereMeasure 3) :=
      integrable_smul_sphere ((hint_sub.const_mul (1 / C)).div_const Δt)
    have hint_g : Integrable (fun Ω : Sphere3 ↦
        ⟪Ω.1, gradient (fun y ↦ angRho (I_next g y) + ⟪Ω.1, angR (I_next g y)⟫_ℝ +
          angQ (I_prev g y) Ω) x⟫_ℝ • Ω.1) (sphereMeasure 3) := by
      refine integrable_smul_sphere ?_; simp_rw [hgrad2]
      exact hint_g1.add (integrable_directional_grad_inner (hR_n g))
    have hr01 : Integrable (fun Ω : Sphere3 ↦
        (L_a * (σ_a2 g x * B_next g x - σ_a1 g x * angRho (I_next g x))) • Ω.1 -
          ((L_a + L_s) * σ_t g x * ⟪Ω.1, angR (I_next g x)⟫_ℝ) • Ω.1) (sphereMeasure 3) :=
      (integrable_smul_sphere (integrable_const _)).sub
        (integrable_smul_sphere ((integrable_sphere_inner _).const_mul _))
    simp_rw [add_smul, sub_smul] at hvec
    rw [angAvgVec_add hint_dt hint_g,
      show (fun Ω : Sphere3 ↦ ((1 / C) * (I_next g x Ω - I_prev g x Ω) / Δt) • Ω.1) =
        fun Ω ↦ ((1 / C) / Δt) • ((I_next g x Ω - I_prev g x Ω) • Ω.1) from
        funext fun _ ↦ by rw [smul_smul]; congr 1; ring,
      angAvgVec_const_smul, angAvgVec_smul_eq_third_angR hint_sub,
      angR_sub (hint_n g) (hint_p g), smul_smul,
      show ((1 / C) / Δt) * (1 / 3 : ℝ) = 1 / (3 * C * Δt) from by ring] at hvec
    simp_rw [hgrad2, add_smul] at hvec
    rw [angAvgVec_add (integrable_smul_sphere hint_g1)
          (integrable_smul_sphere (integrable_directional_grad_inner (hR_n g))),
      angAvgVec_directional_grad_inner_eq_zero (hR_n g), add_zero,
      angAvgVec_sub hr01 (integrable_smul_sphere ((integrable_angQ (hint_p g)).const_mul _)),
      angAvgVec_sub (integrable_smul_sphere (integrable_const _))
        (integrable_smul_sphere ((integrable_sphere_inner _).const_mul _)),
      angAvgVec_const_smul_sphere,
      show (fun Ω : Sphere3 ↦ ((L_a + L_s) * σ_t g x * ⟪Ω.1, angR (I_next g x)⟫_ℝ) • Ω.1) =
        fun Ω ↦ ((L_a + L_s) * σ_t g x) • (⟪Ω.1, angR (I_next g x)⟫_ℝ • Ω.1) from
        funext fun _ ↦ by rw [smul_smul],
      angAvgVec_const_smul, angAvgVec_inner_smul_self,
      show (fun Ω : Sphere3 ↦ ((L_a * σ_a g x + L_s * σ_s g x) * angQ (I_prev g x) Ω) • Ω.1) =
        fun Ω ↦ (L_a * σ_a g x + L_s * σ_s g x) • (angQ (I_prev g x) Ω • Ω.1) from
        funext fun _ ↦ by rw [smul_smul],
      angAvgVec_const_smul, angAvgVec_angQ_smul_sphere (hint_p g), smul_zero, sub_zero,
      zero_sub, smul_smul, ← neg_smul,
      show (L_a + L_s) * σ_t g x * (1 / 3 : ℝ) = (L_a + L_s) * σ_t g x / 3 from by ring] at hvec
    exact hvec

/-- Simplified spatial-moment form of eqs. (5.2a–b):
`⟨Ω · ∇(Ω · R)⟩ = (1/3) ∇ · R` and `⟨(Ω · ∇(ρ + Q)) Ω⟩ = (1/3) ∇ρ + ∇ · K_Q`
whenever `Q` has zero angular average near `x` and satisfies `SphereSpaceReg`. -/
theorem semiDiscreteMacro_simplified_moments {G : ℕ}
    {ρ_next : Fin G → Space3 → ℝ} {R_next : Fin G → Space3 → Space3}
    {Q_prev : Fin G → Space3 → Sphere3 → ℝ} {x : Space3}
    (hρ : ∀ g, DifferentiableAt ℝ (ρ_next g) x)
    (hR : ∀ g, DifferentiableAt ℝ (R_next g) x)
    (hQ_reg : ∀ g, SphereSpaceReg (Q_prev g) x)
    (hQ_avg : ∀ g, ∀ᶠ y in 𝓝 x, angAvg (Q_prev g y) = 0) :
    (∀ g : Fin G,
      angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R_next g y⟫_ℝ) x⟫_ℝ) =
        (1 / 3 : ℝ) * pointwiseDiv (R_next g) x) ∧
    (∀ g : Fin G,
      angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ρ_next g y + Q_prev g y Ω) x⟫_ℝ • Ω.1) =
        (1 / 3 : ℝ) • gradient (ρ_next g) x + divSecondMoment (Q_prev g) x) := by
  refine ⟨fun g ↦ angAvg_directional_grad_inner_eq_div (hR g), fun g ↦ ?_⟩
  have hQ_reg' := hQ_reg g; rw [sphereSpaceReg_iff] at hQ_reg'
  obtain ⟨r, hr, _, hQ_diff, _⟩ := hQ_reg'
  rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ ρ_next g y + Q_prev g y Ω) x⟫_ℝ • Ω.1) =
      fun Ω ↦ ⟪Ω.1, gradient (ρ_next g) x⟫_ℝ • Ω.1 +
        ⟪Ω.1, gradient (fun y ↦ Q_prev g y Ω) x⟫_ℝ • Ω.1 from funext fun Ω ↦ by
      rw [gradient_fun_add (hρ g) (hQ_diff x (Metric.mem_ball_self hr) Ω), inner_add_right,
        add_smul],
    angAvgVec_add (integrable_smul_sphere (integrable_sphere_inner _))
      (integrable_smul_sphere (integrable_inner_gradient_of_reg (hQ_reg g))),
    angAvgVec_inner_smul_self, angAvgVec_inner_gradient_ang_decomp (hQ_reg g)]
  have hgrad0 : gradient (fun y ↦ angRho (Q_prev g y)) x = 0 := by
    have hev : (fun y ↦ angRho (Q_prev g y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (hQ_avg g).mono fun y hy ↦ by dsimp only; rw [angRho_def, hy]
    rw [hev.gradient_eq]; exact gradient_const_val 0 x
  have hdivQ : divSecondMoment (fun y ↦ angQ (Q_prev g y)) x = divSecondMoment (Q_prev g) x := by
    ext i; rw [divSecondMoment_ofLp, divSecondMoment_ofLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (fun y ↦ angSecondMoment (angQ (Q_prev g y)) i j) =ᶠ[𝓝 x]
        fun y ↦ angSecondMoment (Q_prev g y) i j := by
      filter_upwards [angSecondMoment_angQ_eventuallyEq (hQ_reg g) i j, hQ_avg g] with y hy1 hy2
      rw [hy1, angRho_def, hy2, mul_zero, sub_zero, angSecondMoment_def]
    rw [hev.fderiv_eq]
  rw [hgrad0, smul_zero, zero_add, hdivQ]

/-- Non-vacuity witness for Section 5.1 (`G = 2`, strictly positive parameters,
`T_next x ≠ T_prev x`) simultaneously satisfying `SolvesSemiDiscreteDecomposed`,
`SolvesSemiDiscreteMacro`, and `SolvesSemiDiscreteQUpdate`. -/
theorem semiDiscrete_nonvacuity :
    ∃ (C P_0 C_v L_a L_s Δt : ℝ)
      (σ_a1 σ_a2 σ_a σ_s σ_t B_next : Fin 2 → Space3 → ℝ)
      (I_prev I_next : Fin 2 → Space3 → Sphere3 → ℝ) (T_prev T_next : Space3 → ℝ) (x : Space3),
      0 < C ∧ 0 < P_0 ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧ 0 < Δt ∧
      T_next x ≠ T_prev x ∧
      SolvesSemiDiscreteDecomposed C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_a σ_s σ_t B_next
        I_prev I_next T_prev T_next x ∧
      SolvesSemiDiscreteMacro C P_0 C_v L_a L_s Δt σ_a1 σ_a2 σ_t B_next
        (fun g y ↦ angRho (I_prev g y)) (fun g y ↦ angRho (I_next g y))
        (fun g y ↦ angR (I_prev g y)) (fun g y ↦ angR (I_next g y))
        (fun g y ↦ angQ (I_prev g y)) T_prev T_next x ∧
      SolvesSemiDiscreteQUpdate C L_a L_s Δt σ_a1 σ_a2 σ_a σ_s σ_t B_next
        (fun g y ↦ angRho (I_prev g y)) (fun g y ↦ angRho (I_next g y))
        (fun g y ↦ angR (I_prev g y)) (fun g y ↦ angR (I_next g y))
        (fun g y ↦ angQ (I_prev g y)) (fun g y ↦ angQ (I_next g y)) x := by
  let I_prev : Fin 2 → Space3 → Sphere3 → ℝ := fun _ _ _ ↦ 3
  let I_next : Fin 2 → Space3 → Sphere3 → ℝ := fun _ _ _ ↦ 2
  let T_prev : Space3 → ℝ := fun _ ↦ 1
  let T_next : Space3 → ℝ := fun _ ↦ 1 + 8 * Real.pi
  have hreg_const : ∀ (c : ℝ), SphereSpaceReg (fun (_ : Space3) (_ : Sphere3) ↦ c) 0 := fun c ↦ by
    rw [sphereSpaceReg_iff]
    refine ⟨1, one_pos, fun _ _ ↦ continuous_const, fun _ _ _ ↦ differentiableAt_const c, ?_⟩
    rw [show (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun _ : Space3 ↦ c) p.1) = fun _ ↦ 0 from
      funext fun _ ↦ fderiv_const_apply c]
    exact continuousOn_const
  have hrho_p : ∀ g y, angRho (I_prev g y) = 3 := fun _ _ ↦ by
    rw [angRho_def]; exact angAvg_const 3
  have hrho_n : ∀ g y, angRho (I_next g y) = 2 := fun _ _ ↦ by
    rw [angRho_def]; exact angAvg_const 2
  have hR_p : ∀ g y, angR (I_prev g y) = 0 := fun _ _ ↦ angR_const 3
  have hR_n : ∀ g y, angR (I_next g y) = 0 := fun _ _ ↦ angR_const 2
  have hQ_p : ∀ g y Ω, angQ (I_prev g y) Ω = 0 := fun g y Ω ↦ by
    rw [angQ_eq, hrho_p g y, hR_p g y]; simp [I_prev]
  have hQ_n : ∀ g y Ω, angQ (I_next g y) Ω = 0 := fun g y Ω ↦ by
    rw [angQ_eq, hrho_n g y, hR_n g y]; simp [I_next]
  have hsol_dec : SolvesSemiDiscreteDecomposed 1 1 1 1 1 1
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      I_prev I_next T_prev T_next 0 := by
    rw [solvesSemiDiscreteDecomposed_iff]; refine ⟨fun g Ω ↦ ?_, ?_⟩
    · simp_rw [hrho_n, hR_n, hQ_p, inner_zero_right, add_zero, gradient_const_val,
        inner_zero_right]
      simp [I_prev, I_next]; norm_num
    · simp_rw [hrho_n]
      simp only [T_prev, T_next, Fin.sum_univ_two]; ring
  refine ⟨1, 1, 1, 1, 1, 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    I_prev, I_next, T_prev, T_next, 0,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
    by simp [T_prev, T_next, Real.pi_ne_zero],
    hsol_dec,
    semiDiscreteDecomposed_implies_macro hsol_dec (fun _ ↦ hreg_const 2) (fun _ ↦ hreg_const 3),
    ?_⟩
  rw [solvesSemiDiscreteQUpdate_iff]; intro g Ω
  simp_rw [hrho_p, hrho_n, hR_p, hR_n, hQ_p, hQ_n, inner_zero_right, add_zero,
    gradient_const_val, inner_zero_right]
  norm_num

end Papers.arxiv_2211_16695

end
