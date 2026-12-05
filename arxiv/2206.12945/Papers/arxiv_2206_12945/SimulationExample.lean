/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "A novel criterion for
   global incremental stability of dynamical systems", arXiv:2206.12945 (v1),
   https://arxiv.org/abs/2206.12945, DOI: https://doi.org/10.1016/j.cnsns.2022.106700. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12945.MainTheorem

/-!
# Global Well-Posedness, Planar Simulation Example, and Perturbation Sharpness

This module establishes global forward existence and uniqueness for perturbed nonlinear ordinary
differential equations $\dot{x} = f(x, t) + \delta(t)$ on $[t_0, \infty)$ over real Banach spaces,
and formalizes the planar nonlinear benchmark system on `EuclideanSpace ℝ (Fin 2)` together with
its exact Jacobian matrix, Euclidean logarithmic norm formula, global incremental stability under
unbounded $o(t^3)$ perturbations, and explicit convergence to $(0, 4)^T$ under a borderline
$O(t^3)$ perturbation.

## Main declarations

- **Global forward existence and uniqueness on `[t₀, ∞)`**:
  `Papers.arxiv_2206_12945.isPerturbedODESol_shift_iff`,
  `Papers.arxiv_2206_12945.norm_sub_le_max_mul_of_norm_spatialJacobian_le`,
  `Papers.arxiv_2206_12945.eqOn_of_isPerturbedODESol`,
  `Papers.arxiv_2206_12945.exists_isPerturbedODESol`,
  `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol`.
- **Planar nonlinear system, spatial Jacobian, and Euclidean logarithmic norm**:
  `Papers.arxiv_2206_12945.planarExampleField`,
  `Papers.arxiv_2206_12945.planarExampleField_def`,
  `Papers.arxiv_2206_12945.planarExampleField_ofLp_zero`,
  `Papers.arxiv_2206_12945.planarExampleField_ofLp_one`,
  `Papers.arxiv_2206_12945.planarExampleField_zero`,
  `Papers.arxiv_2206_12945.contDiff_planarExampleField`,
  `Papers.arxiv_2206_12945.contDiff_one_planarExampleField`,
  `Papers.arxiv_2206_12945.continuousOn_planarExampleField`,
  `Papers.arxiv_2206_12945.spatialJacobian_planarExampleField_ofLp_zero`,
  `Papers.arxiv_2206_12945.spatialJacobian_planarExampleField_ofLp_one`,
  `Papers.arxiv_2206_12945.lpJacobianMatrix_planarExampleField_zero_zero`,
  `Papers.arxiv_2206_12945.lpJacobianMatrix_planarExampleField_zero_one`,
  `Papers.arxiv_2206_12945.lpJacobianMatrix_planarExampleField_one_zero`,
  `Papers.arxiv_2206_12945.lpJacobianMatrix_planarExampleField_one_one`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_def`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_eq_add_sq`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_nonneg`,
  `Papers.arxiv_2206_12945.logNorm_spatialJacobian_planarExampleField`,
  `Papers.arxiv_2206_12945.lpLogNorm_two_planarExampleField`,
  `Papers.arxiv_2206_12945.weightedLogNorm_one_planarExampleField`,
  `Papers.arxiv_2206_12945.norm_spatialJacobian_planarExampleField_le`,
  `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol_planarExampleField`,
  `Papers.arxiv_2206_12945.exists_isPerturbedODESol_planarExampleField`.
- **Cubic damping regime ($b = 5$, $\phi(t) = -6 - t^3$, $\alpha(t) = 1 / 2 + t^3$)**:
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_five_lt`,
  `Papers.arxiv_2206_12945.sqrt_planarExampleDiscriminant_five_lt`,
  `Papers.arxiv_2206_12945.logNorm_planarExampleField_cubic_le`,
  `Papers.arxiv_2206_12945.norm_sub_le_exp_planarExampleField_cubic`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_planarExampleField_cubic`,
  `Papers.arxiv_2206_12945.tendsto_ratio_planarExampleField_cubic_of_isLittleO`,
  `Papers.arxiv_2206_12945.tendsto_zero_planarExampleField_cubic_of_isLittleO`.
- **Unbounded $o(t^3)$ perturbation witness**:
  `Papers.arxiv_2206_12945.fig1Perturbation`,
  `Papers.arxiv_2206_12945.fig1Perturbation_def`,
  `Papers.arxiv_2206_12945.fig1Perturbation_ofLp_zero`,
  `Papers.arxiv_2206_12945.fig1Perturbation_ofLp_one`,
  `Papers.arxiv_2206_12945.continuous_fig1Perturbation`,
  `Papers.arxiv_2206_12945.tendsto_norm_fig1Perturbation_atTop`,
  `Papers.arxiv_2206_12945.isLittleO_fig1Perturbation`,
  `Papers.arxiv_2206_12945.existsUnique_fig1_solution_and_tendsto_zero`,
  `Papers.arxiv_2206_12945.existsUnique_fig1_initial_neg_two_five`,
  `Papers.arxiv_2206_12945.exists_fig1_distinct_solutions_tendsto_zero`.
- **Borderline $O(t^3)$ perturbation and sharpness**:
  `Papers.arxiv_2206_12945.fig2Perturbation`,
  `Papers.arxiv_2206_12945.fig2Perturbation_def`,
  `Papers.arxiv_2206_12945.fig2Perturbation_ofLp_zero`,
  `Papers.arxiv_2206_12945.fig2Perturbation_ofLp_one`,
  `Papers.arxiv_2206_12945.continuous_fig2Perturbation`,
  `Papers.arxiv_2206_12945.tendsto_ratio_fig2Perturbation`,
  `Papers.arxiv_2206_12945.not_tendsto_ratio_fig2Perturbation_zero`,
  `Papers.arxiv_2206_12945.isPerturbedODESol_fig2_coord_zero`,
  `Papers.arxiv_2206_12945.tendsto_fig2_coord_zero`,
  `Papers.arxiv_2206_12945.isPerturbedODESol_fig2_shifted_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_shifted_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_solution`,
  `Papers.arxiv_2206_12945.not_tendsto_fig2_solution_zero`,
  `Papers.arxiv_2206_12945.existsUnique_fig2_solution`,
  `Papers.arxiv_2206_12945.existsUnique_fig2_initial_neg_two_five`.

## Source correspondence

Corresponds to Robert Vrabel, *A novel criterion for global incremental stability of dynamical
systems* (`arXiv:2206.12945v1`, `ms.tex`), Section 2.1 (global
forward existence and uniqueness standing assumption) and Section 4:

- Section 2.1 global forward well-posedness on $[t_0, \infty)$:
  `Papers.arxiv_2206_12945.eqOn_of_isPerturbedODESol`,
  `Papers.arxiv_2206_12945.exists_isPerturbedODESol`,
  `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol`.
- Example 1 and Equation (8):
  `Papers.arxiv_2206_12945.planarExampleField`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_eq_add_sq`,
  `Papers.arxiv_2206_12945.planarExampleDiscriminant_nonneg`,
  `Papers.arxiv_2206_12945.logNorm_spatialJacobian_planarExampleField`,
  `Papers.arxiv_2206_12945.lpLogNorm_two_planarExampleField`,
  `Papers.arxiv_2206_12945.weightedLogNorm_one_planarExampleField`,
  `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol_planarExampleField`.
- Cubic damping regime ($b = 5$, $\phi(t) = -6 - t^3$, $\alpha(t) = 1 / 2 + t^3$, $t_0 = 0$):
  `Papers.arxiv_2206_12945.logNorm_planarExampleField_cubic_le`,
  `Papers.arxiv_2206_12945.norm_sub_le_exp_planarExampleField_cubic`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_planarExampleField_cubic`,
  `Papers.arxiv_2206_12945.tendsto_ratio_planarExampleField_cubic_of_isLittleO`,
  `Papers.arxiv_2206_12945.tendsto_zero_planarExampleField_cubic_of_isLittleO`.
- Figure 1:
  `Papers.arxiv_2206_12945.fig1Perturbation`,
  `Papers.arxiv_2206_12945.tendsto_norm_fig1Perturbation_atTop`,
  `Papers.arxiv_2206_12945.isLittleO_fig1Perturbation`,
  `Papers.arxiv_2206_12945.existsUnique_fig1_solution_and_tendsto_zero`,
  `Papers.arxiv_2206_12945.existsUnique_fig1_initial_neg_two_five`,
  `Papers.arxiv_2206_12945.exists_fig1_distinct_solutions_tendsto_zero`.
- Figure 2:
  `Papers.arxiv_2206_12945.fig2Perturbation`,
  `Papers.arxiv_2206_12945.tendsto_ratio_fig2Perturbation`,
  `Papers.arxiv_2206_12945.not_tendsto_ratio_fig2Perturbation_zero`,
  `Papers.arxiv_2206_12945.isPerturbedODESol_fig2_coord_zero`,
  `Papers.arxiv_2206_12945.tendsto_fig2_coord_zero`,
  `Papers.arxiv_2206_12945.isPerturbedODESol_fig2_shifted_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_shifted_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_coord_one`,
  `Papers.arxiv_2206_12945.tendsto_fig2_solution`,
  `Papers.arxiv_2206_12945.not_tendsto_fig2_solution_zero`,
  `Papers.arxiv_2206_12945.existsUnique_fig2_solution`,
  `Papers.arxiv_2206_12945.existsUnique_fig2_initial_neg_two_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12945

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Global Forward Existence and Uniqueness on `[t₀, ∞)` -/

section GlobalWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-translation invariance of `IsPerturbedODESol`: `x` solves `x'(t) = f(x(t), t) + δ(t)` on
`Set.Ici t₀` if and only if `s ↦ x (s + t₀)` solves the shifted equation on `Set.Ici 0`. -/
theorem isPerturbedODESol_shift_iff (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsPerturbedODESol f δ t₀ x ↔
      IsPerturbedODESol (fun u s ↦ f u (s + t₀)) (fun s ↦ δ (s + t₀)) 0
        (fun s ↦ x (s + t₀)) := by
  rw [isPerturbedODESol_iff, isPerturbedODESol_iff]
  refine ⟨fun hx s hs ↦ ?_, fun hy t ht ↦ ?_⟩
  · have hs_mem : s + t₀ ∈ Set.Ici t₀ := by
      change t₀ ≤ s + t₀
      linarith [show (0 : ℝ) ≤ s from hs]
    have hshift : HasDerivWithinAt (fun r : ℝ ↦ r + t₀) 1 (Set.Ici 0) s :=
      ((hasDerivAt_id s).add_const t₀).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun r : ℝ ↦ r + t₀) (Set.Ici 0) (Set.Ici t₀) :=
      fun r hr ↦ by change t₀ ≤ r + t₀; linarith [show (0 : ℝ) ≤ r from hr]
    exact ((hx (s + t₀) hs_mem).scomp s hshift hmaps).congr_deriv (one_smul ℝ _)
  · have ht_sub : t - t₀ ∈ Set.Ici 0 := sub_nonneg.mpr ht
    have hshift : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Set.Ici t₀) t :=
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun r : ℝ ↦ r - t₀) (Set.Ici t₀) (Set.Ici 0) :=
      fun r hr ↦ sub_nonneg.mpr hr
    have hcomp := ((hy (t - t₀) ht_sub).scomp t hshift hmaps).congr_deriv (one_smul ℝ _)
    simpa only [Function.comp_def, sub_add_cancel] using hcomp

variable [CompleteSpace E]

/-- On a real Banach space `E`, if `x ↦ f x t` is `C¹` and `‖spatialJacobian f x t‖ ≤ L t` for all
`x : E`, then `‖f u t - f v t‖ ≤ max (L t) 0 * ‖u - v‖` for all `u v : E`. -/
theorem norm_sub_le_max_mul_of_norm_spatialJacobian_le {f : E → ℝ → E} {t c : ℝ}
    (hf : ContDiff ℝ 1 (fun x ↦ f x t)) (hJ : ∀ x : E, ‖spatialJacobian f x t‖ ≤ c) (u v : E) :
    ‖f u t - f v t‖ ≤ max c 0 * ‖u - v‖ := by
  rw [sub_eq_integral_spatialJacobian hf u v]
  have hint_norm :
      ‖∫ ξ in (0 : ℝ)..1, spatialJacobian f (v + ξ • (u - v)) t‖ ≤ max c 0 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := max c 0) (f := fun ξ : ℝ ↦ spatialJacobian f (v + ξ • (u - v)) t)
      fun ξ _ ↦ (hJ (v + ξ • (u - v))).trans (le_max_left c 0)
    simpa using h
  exact ((∫ ξ in (0 : ℝ)..1, spatialJacobian f (v + ξ • (u - v)) t).le_opNorm (u - v)).trans
    (mul_le_mul_of_nonneg_right hint_norm (norm_nonneg _))

private lemma shifted_lipschitz_aux {f : E → ℝ → E} {δ : ℝ → E} {L : ℝ → ℝ} {t₀ : ℝ}
    (hf_x : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun z ↦ f z t))
    (hL : ContinuousOn L (Set.Ici t₀))
    (hJ : ∀ z : E, ∀ t ∈ Set.Ici t₀, ‖spatialJacobian f z t‖ ≤ L t) :
    Set.MapsTo (fun s : ℝ ↦ s + t₀) (Set.Ici 0) (Set.Ici t₀) ∧
      ContinuousOn (fun s ↦ max (L (s + t₀)) 0) (Set.Ici 0) ∧
      ∀ s ∈ Set.Ici 0, ∀ u v : E,
        ‖(f u (s + t₀) + δ (s + t₀)) - (f v (s + t₀) + δ (s + t₀))‖ ≤
          max (L (s + t₀)) 0 * ‖u - v‖ := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s + t₀) (Set.Ici 0) (Set.Ici t₀) :=
    fun s hs ↦ by change t₀ ≤ s + t₀; linarith [show (0 : ℝ) ≤ s from hs]
  refine ⟨hmaps, (hL.comp (continuous_id.add continuous_const).continuousOn hmaps).sup
    continuousOn_const, fun s hs u v ↦ ?_⟩
  rw [show (f u (s + t₀) + δ (s + t₀)) - (f v (s + t₀) + δ (s + t₀)) =
    f u (s + t₀) - f v (s + t₀) by abel]
  exact norm_sub_le_max_mul_of_norm_spatialJacobian_le (hf_x (s + t₀) (hmaps hs))
    (fun w ↦ hJ w (s + t₀) (hmaps hs)) u v

/-- **Global forward uniqueness for perturbed nonlinear ODEs on `[t₀, ∞)`**: on a real Banach
space `E`, if `x ↦ f x t` is `C¹` and `‖spatialJacobian f x t‖ ≤ L t` on `Set.Ici t₀` for a
continuous bound `L`, then any two solutions agreeing at `t₀` coincide on `Set.Ici t₀`. -/
theorem eqOn_of_isPerturbedODESol {f : E → ℝ → E} {δ : ℝ → E} {L : ℝ → ℝ} {t₀ : ℝ}
    {x y : ℝ → E} (hf_x : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun z ↦ f z t))
    (hL : ContinuousOn L (Set.Ici t₀))
    (hJ : ∀ z : E, ∀ t ∈ Set.Ici t₀, ‖spatialJacobian f z t‖ ≤ L t)
    (hx : IsPerturbedODESol f δ t₀ x) (hy : IsPerturbedODESol f δ t₀ y)
    (hxy : y t₀ = x t₀) : Set.EqOn y x (Set.Ici t₀) := by
  obtain ⟨_, hL₀, hF_lip⟩ := shifted_lipschitz_aux (δ := δ) hf_x hL hJ
  have hx₀ : ODE.IsGlobalODESolutionIci (fun s u ↦ f u (s + t₀) + δ (s + t₀)) (x t₀)
      (fun s ↦ x (s + t₀)) := by
    simpa [zero_add] using (isPerturbedODESol_iff_isGlobalODESolutionIci _ _ _).mp
      ((isPerturbedODESol_shift_iff f δ t₀ x).mp hx)
  have hy₀ : ODE.IsGlobalODESolutionIci (fun s u ↦ f u (s + t₀) + δ (s + t₀)) (x t₀)
      (fun s ↦ y (s + t₀)) := by
    simpa [zero_add, hxy] using (isPerturbedODESol_iff_isGlobalODESolutionIci _ _ _).mp
      ((isPerturbedODESol_shift_iff f δ t₀ y).mp hy)
  intro t ht
  simpa [sub_add_cancel] using ODE.eqOn_of_isGlobalODESolutionIci hL₀ hF_lip hy₀ hx₀
    (sub_nonneg.mpr ht)

/-- **Global forward existence for perturbed nonlinear ODEs on `[t₀, ∞)`**: on a real Banach space
`E`, if `x ↦ f x t` is `C¹` on `Set.Ici t₀`, `t ↦ f x t`, `δ`, and `L` are continuous on
`Set.Ici t₀`, and `‖spatialJacobian f x t‖ ≤ L t` for all `x : E` and `t ∈ Set.Ici t₀`, then every
initial state `x₀ : E` admits a global solution `x` on `Set.Ici t₀` satisfying `x t₀ = x₀`. -/
theorem exists_isPerturbedODESol {f : E → ℝ → E} {δ : ℝ → E} {L : ℝ → ℝ} {t₀ : ℝ}
    (hf_x : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun x ↦ f x t))
    (hf_t : ∀ x : E, ContinuousOn (fun t ↦ f x t) (Set.Ici t₀))
    (hδ : ContinuousOn δ (Set.Ici t₀)) (hL : ContinuousOn L (Set.Ici t₀))
    (hJ : ∀ x : E, ∀ t ∈ Set.Ici t₀, ‖spatialJacobian f x t‖ ≤ L t) (x₀ : E) :
    ∃ x : ℝ → E, IsPerturbedODESol f δ t₀ x ∧ x t₀ = x₀ := by
  obtain ⟨hmaps, hL₀_cont, hF_lip⟩ := shifted_lipschitz_aux (δ := δ) hf_x hL hJ
  have hshift_cont : ContinuousOn (fun s : ℝ ↦ s + t₀) (Set.Ici 0) :=
    (continuous_id.add continuous_const).continuousOn
  have hF_cont : ∀ u : E, ContinuousOn (fun s ↦ f u (s + t₀) + δ (s + t₀)) (Set.Ici 0) :=
    fun u ↦ ((hf_t u).comp hshift_cont hmaps).add (hδ.comp hshift_cont hmaps)
  obtain ⟨z, hz⟩ := ODE.exists_isGlobalODESolutionIci hL₀_cont hF_cont hF_lip x₀
  refine ⟨fun t ↦ z (t - t₀), ?_, by simpa using hz.apply_zero⟩
  rw [isPerturbedODESol_shift_iff, show (fun s ↦ z (s + t₀ - t₀)) = z by ext s; simp,
    isPerturbedODESol_iff_isGlobalODESolutionIci]
  simpa [hz.apply_zero] using hz

/-- **Global forward existence and uniqueness for perturbed nonlinear ODEs on `[t₀, ∞)`**: under
the hypotheses of `exists_isPerturbedODESol`, for every initial state `x₀ : E` there exists a
solution `x` on `Set.Ici t₀` with `x t₀ = x₀`, and any solution `y` with `y t₀ = x₀` coincides with
`x` on `Set.Ici t₀`. -/
theorem existsUnique_isPerturbedODESol {f : E → ℝ → E} {δ : ℝ → E} {L : ℝ → ℝ} {t₀ : ℝ}
    (hf_x : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun x ↦ f x t))
    (hf_t : ∀ x : E, ContinuousOn (fun t ↦ f x t) (Set.Ici t₀))
    (hδ : ContinuousOn δ (Set.Ici t₀)) (hL : ContinuousOn L (Set.Ici t₀))
    (hJ : ∀ x : E, ∀ t ∈ Set.Ici t₀, ‖spatialJacobian f x t‖ ≤ L t) (x₀ : E) :
    ∃ x : ℝ → E, IsPerturbedODESol f δ t₀ x ∧ x t₀ = x₀ ∧
      ∀ y : ℝ → E, IsPerturbedODESol f δ t₀ y → y t₀ = x₀ → Set.EqOn y x (Set.Ici t₀) := by
  obtain ⟨x, hx, hx₀⟩ := exists_isPerturbedODESol hf_x hf_t hδ hL hJ x₀
  exact ⟨x, hx, hx₀, fun y hy hy₀ ↦ eqOn_of_isPerturbedODESol hf_x hL hJ hx hy (hy₀.trans hx₀.symm)⟩

end GlobalWellPosedness

/-! ### 2. Planar Nonlinear System, Spatial Jacobian, and Exact Euclidean Logarithmic Norm -/

/-- The nominal planar nonlinear vector field on `EuclideanSpace ℝ (Fin 2)` given in coordinates by
`f(x, t) = (φ(t) x₀ + sin x₀, b x₀ + (2 + φ(t)) x₁ + sin x₁)ᵀ`. -/
noncomputable def planarExampleField (b : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![φ t * x.ofLp 0 + Real.sin (x.ofLp 0),
      b * x.ofLp 0 + (2 + φ t) * x.ofLp 1 + Real.sin (x.ofLp 1)]

/-- Definitional unfolding of `Papers.arxiv_2206_12945.planarExampleField`. -/
theorem planarExampleField_def (b : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarExampleField b φ x t = WithLp.toLp 2 ![φ t * x.ofLp 0 + Real.sin (x.ofLp 0),
      b * x.ofLp 0 + (2 + φ t) * x.ofLp 1 + Real.sin (x.ofLp 1)] := by rfl

@[simp, grind =]
theorem planarExampleField_ofLp_zero (b : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (planarExampleField b φ x t).ofLp 0 = φ t * x.ofLp 0 + Real.sin (x.ofLp 0) := by rfl

@[simp, grind =]
theorem planarExampleField_ofLp_one (b : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (planarExampleField b φ x t).ofLp 1 =
      b * x.ofLp 0 + (2 + φ t) * x.ofLp 1 + Real.sin (x.ofLp 1) := by rfl

/-- The origin `0` is an equilibrium of the unperturbed nominal vector field `planarExampleField`.
-/
@[simp, grind =]
theorem planarExampleField_zero (b : ℝ) (φ : ℝ → ℝ) (t : ℝ) : planarExampleField b φ 0 t = 0 := by
  ext i; fin_cases i <;> simp

private noncomputable def toEuclideanFin2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap

private noncomputable def euclidProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

@[simp]
private lemma euclidProj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    euclidProj i x = x.ofLp i := rfl

/-- For every parameter `b : ℝ`, scalar profile `φ : ℝ → ℝ`, and time `t : ℝ`, the map
`x ↦ planarExampleField b φ x t` is smooth (`C^∞`). -/
theorem contDiff_planarExampleField (b : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ planarExampleField b φ x t) := by
  refine toEuclideanFin2.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ t * euclidProj 0 x + Real.sin (euclidProj 0 x))
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ b * euclidProj 0 x + (2 + φ t) * euclidProj 1 x + Real.sin (euclidProj 1 x))
    fun_prop

/-- Spatial `C¹` regularity of `x ↦ planarExampleField b φ x t`. -/
theorem contDiff_one_planarExampleField (b : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ 1 (fun x ↦ planarExampleField b φ x t) :=
  (contDiff_planarExampleField b φ t).of_le (by norm_cast)

/-- Time continuity of `t ↦ planarExampleField b φ x t` on `Set.Ici t₀` whenever `φ` is continuous
on `Set.Ici t₀`. -/
theorem continuousOn_planarExampleField (b : ℝ) {φ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContinuousOn φ (Set.Ici t₀)) (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun t ↦ planarExampleField b φ x t) (Set.Ici t₀) := by
  refine toEuclideanFin2.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (hφ.mul continuousOn_const).add continuousOn_const
  · exact (continuousOn_const.add ((continuousOn_const.add hφ).mul continuousOn_const)).add
      continuousOn_const

/-- First coordinate of `spatialJacobian (planarExampleField b φ) x t v`. -/
@[grind =]
theorem spatialJacobian_planarExampleField_ofLp_zero (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (spatialJacobian (planarExampleField b φ) x t v).ofLp 0 =
      (φ t + Real.cos (x.ofLp 0)) * v.ofLp 0 := by
  have hf_diff := (contDiff_one_planarExampleField b φ t).differentiable one_ne_zero x
  have hcomp := ((euclidProj 0).hasFDerivAt.comp x hf_diff.hasFDerivAt).fderiv
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (planarExampleField b φ y t).ofLp 0)
      ((φ t) • euclidProj 0 + Real.cos (x.ofLp 0) • euclidProj 0) x :=
    ((euclidProj 0).hasFDerivAt.const_mul (φ t)).add (euclidProj 0).hasFDerivAt.sin
  change euclidProj 0 (spatialJacobian (planarExampleField b φ) x t v) = _
  rw [spatialJacobian_apply, ← ContinuousLinearMap.comp_apply, ← hcomp]
  change fderiv ℝ (fun y ↦ (planarExampleField b φ y t).ofLp 0) x v = _
  rw [hcoord.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, euclidProj_apply]
  ring

/-- Second coordinate of `spatialJacobian (planarExampleField b φ) x t v`. -/
@[grind =]
theorem spatialJacobian_planarExampleField_ofLp_one (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (spatialJacobian (planarExampleField b φ) x t v).ofLp 1 =
      b * v.ofLp 0 + (2 + φ t + Real.cos (x.ofLp 1)) * v.ofLp 1 := by
  have hf_diff := (contDiff_one_planarExampleField b φ t).differentiable one_ne_zero x
  have hcomp := ((euclidProj 1).hasFDerivAt.comp x hf_diff.hasFDerivAt).fderiv
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (planarExampleField b φ y t).ofLp 1)
      ((b • euclidProj 0 + (2 + φ t) • euclidProj 1) + Real.cos (x.ofLp 1) • euclidProj 1) x :=
    (((euclidProj 0).hasFDerivAt.const_mul b).add
      ((euclidProj 1).hasFDerivAt.const_mul (2 + φ t))).add (euclidProj 1).hasFDerivAt.sin
  change euclidProj 1 (spatialJacobian (planarExampleField b φ) x t v) = _
  rw [spatialJacobian_apply, ← ContinuousLinearMap.comp_apply, ← hcomp]
  change fderiv ℝ (fun y ↦ (planarExampleField b φ y t).ofLp 1) x v = _
  rw [hcoord.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, euclidProj_apply]
  ring

/-- `(0, 0)`-entry of `lpJacobianMatrix 2 (planarExampleField b φ) x t`. -/
@[grind =]
theorem lpJacobianMatrix_planarExampleField_zero_zero (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lpJacobianMatrix 2 (planarExampleField b φ) x t 0 0 = φ t + Real.cos (x.ofLp 0) := by
  rw [lpJacobianMatrix_apply, spatialJacobian_planarExampleField_ofLp_zero]; simp

/-- `(0, 1)`-entry of `lpJacobianMatrix 2 (planarExampleField b φ) x t`. -/
@[grind =]
theorem lpJacobianMatrix_planarExampleField_zero_one (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lpJacobianMatrix 2 (planarExampleField b φ) x t 0 1 = 0 := by
  rw [lpJacobianMatrix_apply, spatialJacobian_planarExampleField_ofLp_zero]; simp

/-- `(1, 0)`-entry of `lpJacobianMatrix 2 (planarExampleField b φ) x t`. -/
@[grind =]
theorem lpJacobianMatrix_planarExampleField_one_zero (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lpJacobianMatrix 2 (planarExampleField b φ) x t 1 0 = b := by
  rw [lpJacobianMatrix_apply, spatialJacobian_planarExampleField_ofLp_one]; simp

/-- `(1, 1)`-entry of `lpJacobianMatrix 2 (planarExampleField b φ) x t`. -/
@[grind =]
theorem lpJacobianMatrix_planarExampleField_one_one (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lpJacobianMatrix 2 (planarExampleField b φ) x t 1 1 = 2 + φ t + Real.cos (x.ofLp 1) := by
  rw [lpJacobianMatrix_apply, spatialJacobian_planarExampleField_ofLp_one]; simp

/-- The discriminant `ϑ(b, x) = b² + (cos x₀ - cos x₁)² - 4 cos x₀ + 4 cos x₁ + 4` appearing in
the Euclidean logarithmic norm of the spatial Jacobian of `planarExampleField`. -/
noncomputable def planarExampleDiscriminant (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b ^ 2 + (Real.cos (x.ofLp 0) - Real.cos (x.ofLp 1)) ^ 2 -
    4 * Real.cos (x.ofLp 0) + 4 * Real.cos (x.ofLp 1) + 4

/-- Definitional unfolding of `Papers.arxiv_2206_12945.planarExampleDiscriminant`. -/
theorem planarExampleDiscriminant_def (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarExampleDiscriminant b x = b ^ 2 + (Real.cos (x.ofLp 0) - Real.cos (x.ofLp 1)) ^ 2 -
      4 * Real.cos (x.ofLp 0) + 4 * Real.cos (x.ofLp 1) + 4 := by rfl

/-- Completed-square representation
`planarExampleDiscriminant b x = b ^ 2 + (cos x₀ - cos x₁ - 2) ^ 2`. -/
theorem planarExampleDiscriminant_eq_add_sq (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarExampleDiscriminant b x =
      b ^ 2 + (Real.cos (x.ofLp 0) - Real.cos (x.ofLp 1) - 2) ^ 2 := by
  rw [planarExampleDiscriminant_def]; ring

/-- Nonnegativity of `planarExampleDiscriminant b x` for all `b : ℝ` and
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem planarExampleDiscriminant_nonneg (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarExampleDiscriminant b x := by
  rw [planarExampleDiscriminant_eq_add_sq]; positivity

private lemma norm_sq_euclidean_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_spatialJacobian_planarExampleField (b : ℝ) (φ : ℝ → ℝ)
    (x u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪u, spatialJacobian (planarExampleField b φ) x t u⟫_ℝ =
      (φ t + Real.cos (x.ofLp 0)) * u.ofLp 0 ^ 2 +
        b * u.ofLp 0 * u.ofLp 1 +
        (2 + φ t + Real.cos (x.ofLp 1)) * u.ofLp 1 ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, spatialJacobian_planarExampleField_ofLp_zero,
    spatialJacobian_planarExampleField_ofLp_one]
  ring

private lemma planar_quadratic_upper_and_attainment (a b d : ℝ) :
    let lam := (a + d + Real.sqrt ((a - d) ^ 2 + b ^ 2)) / 2
    (∀ u₀ u₁ : ℝ, a * u₀ ^ 2 + b * u₀ * u₁ + d * u₁ ^ 2 ≤ lam * (u₀ ^ 2 + u₁ ^ 2)) ∧
      ∃ v₀ v₁ : ℝ, 0 < v₀ ^ 2 + v₁ ^ 2 ∧
        a * v₀ ^ 2 + b * v₀ * v₁ + d * v₁ ^ 2 = lam * (v₀ ^ 2 + v₁ ^ 2) := by
  set r := Real.sqrt ((a - d) ^ 2 + b ^ 2)
  set lam := (a + d + r) / 2
  have hr_sq : r ^ 2 = (a - d) ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |a - d| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  obtain ⟨hneg_r, hpos_r⟩ := abs_le.mp habs_le
  have hlam_a : 0 ≤ lam - a := by dsimp [lam]; linarith
  have hlam_d : 0 ≤ lam - d := by dsimp [lam]; linarith
  have hprod : 4 * (lam - a) * (lam - d) = b ^ 2 := by
    have h1 : 4 * (lam - a) * (lam - d) = r ^ 2 - (a - d) ^ 2 := by dsimp [lam]; ring
    linarith [hr_sq]
  refine ⟨fun u₀ u₁ ↦ ?_, ?_⟩
  · rcases hlam_a.eq_or_lt with ha_eq | ha_pos
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [hprod])
      rw [hb0, show lam = a by linarith]; nlinarith [sq_nonneg u₁, hlam_d]
    · have hsq : 4 * (lam - a) * ((lam - a) * u₀ ^ 2 - b * u₀ * u₁ + (lam - d) * u₁ ^ 2) =
          (2 * (lam - a) * u₀ - b * u₁) ^ 2 := by linear_combination u₁ ^ 2 * hprod
      nlinarith [sq_nonneg (2 * (lam - a) * u₀ - b * u₁)]
  · by_cases hb : b = 0
    · have hr_abs : r = |a - d| := by dsimp [r]; simp [hb, Real.sqrt_sq_eq_abs]
      rcases le_or_gt d a with hda | had
      · refine ⟨1, 0, by positivity, ?_⟩
        have hlam_eq : lam = a := by
          dsimp [lam]; rw [hr_abs, abs_of_nonneg (sub_nonneg.mpr hda)]; ring
        rw [hlam_eq]; ring
      · refine ⟨0, 1, by positivity, ?_⟩
        rw [show lam = d by dsimp [lam]; rw [hr_abs, abs_of_neg (sub_neg.mpr had)]; ring]; ring
    · refine ⟨b / 2, lam - a, ?_, by linear_combination -((lam - a) / 4) * hprod⟩
      linarith [sq_pos_of_ne_zero (div_ne_zero hb two_ne_zero), sq_nonneg (lam - a)]

/-- **Exact Euclidean logarithmic norm of the spatial Jacobian of `planarExampleField`**:
`(spatialJacobian (planarExampleField b φ) x t).logNorm =`
`φ t + (1 / 2) * (cos x₀ + cos x₁ + √ϑ) + 1`. -/
theorem logNorm_spatialJacobian_planarExampleField (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (spatialJacobian (planarExampleField b φ) x t).logNorm =
      φ t + (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1) +
        Real.sqrt (planarExampleDiscriminant b x)) + 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, PiLp.single 2 0 1, fun h ↦
      zero_ne_one (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h)⟩
  set J := spatialJacobian (planarExampleField b φ) x t
  set a := φ t + Real.cos (x.ofLp 0)
  set d := 2 + φ t + Real.cos (x.ofLp 1)
  set lam := (a + d + Real.sqrt ((a - d) ^ 2 + b ^ 2)) / 2
  have hdisc : (a - d) ^ 2 + b ^ 2 = planarExampleDiscriminant b x := by
    rw [planarExampleDiscriminant_eq_add_sq]; dsimp [a, d]; ring
  have hlam_rhs : lam = φ t + (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1) +
      Real.sqrt (planarExampleDiscriminant b x)) + 1 := by
    dsimp [lam]; rw [hdisc]; dsimp [a, d]; ring
  rw [← hlam_rhs]
  obtain ⟨hupper, v₀, v₁, hv_pos, hv_eq⟩ := planar_quadratic_upper_and_attainment a b d
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    have he₀ : (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
    refine csSup_le ⟨_, _, he₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
      have h := norm_sq_euclidean_fin_two u; rw [hu_norm, one_pow] at h; exact h.symm
    dsimp only [J]; rw [inner_spatialJacobian_planarExampleField]
    have hq := hupper (u.ofLp 0) (u.ofLp 1); dsimp [a, d] at hq ⊢; rw [hu_sq, mul_one] at hq
    exact hq
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v₀, v₁]
    have hv_norm_sq : ‖v‖ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by simpa [v] using norm_sq_euclidean_fin_two v
    have hv_inner : ⟪v, J v⟫_ℝ = lam * ‖v‖ ^ 2 := by
      rw [hv_norm_sq]
      simpa [J, v, a, d] using (inner_spatialJacobian_planarExampleField b φ x v t).trans hv_eq
    have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq J v
    rw [hv_inner, hv_norm_sq] at hle
    exact le_of_mul_le_mul_right hle hv_pos

/-- Matrix `ℓ²`-logarithmic norm of `lpJacobianMatrix 2 (planarExampleField b φ) x t`. -/
theorem lpLogNorm_two_planarExampleField (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Matrix.lpLogNorm 2 (lpJacobianMatrix 2 (planarExampleField b φ) x t) =
      φ t + (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1) +
        Real.sqrt (planarExampleDiscriminant b x)) + 1 := by
  rw [lpLogNorm_lpJacobianMatrix, logNorm_spatialJacobian_planarExampleField]

/-- Identity-weighted logarithmic norm `weightedLogNorm 1` of the coordinate Jacobian matrix of
`planarExampleField`. -/
theorem weightedLogNorm_one_planarExampleField (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    weightedLogNorm 1 (lpJacobianMatrix 2 (planarExampleField b φ) x t) =
      φ t + (1 / 2 : ℝ) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1) +
        Real.sqrt (planarExampleDiscriminant b x)) + 1 := by
  rw [weightedLogNorm_one_eq_lpLogNorm_two, lpLogNorm_two_planarExampleField]

/-- State-uniform operator-norm bound on `spatialJacobian (planarExampleField b φ) x t`:
`‖spatialJacobian (planarExampleField b φ) x t‖ ≤ 2 * |φ t| + |b| + 4`. -/
theorem norm_spatialJacobian_planarExampleField_le (b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖spatialJacobian (planarExampleField b φ) x t‖ ≤ 2 * |φ t| + |b| + 4 := by
  set J := spatialJacobian (planarExampleField b φ) x t
  refine ContinuousLinearMap.opNorm_le_bound J (by positivity) fun v ↦ ?_
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v.ofLp 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hc0 : |φ t + Real.cos (x.ofLp 0)| ≤ |φ t| + 1 :=
    (abs_add_le _ _).trans (add_le_add_right (Real.abs_cos_le_one _) _)
  have hc1 : |2 + φ t + Real.cos (x.ofLp 1)| ≤ 3 + |φ t| := by
    have h2 := abs_add_le (2 : ℝ) (φ t)
    rw [show |(2 : ℝ)| = 2 by norm_num] at h2
    linarith [abs_add_le (2 + φ t) (Real.cos (x.ofLp 1)), Real.abs_cos_le_one (x.ofLp 1)]
  have hJ0 : |(J v).ofLp 0| ≤ (|φ t| + 1) * ‖v‖ := by
    rw [spatialJacobian_planarExampleField_ofLp_zero, abs_mul]
    exact mul_le_mul hc0 hv0 (abs_nonneg _) (by positivity)
  have hJ1 : |(J v).ofLp 1| ≤ (|b| + 3 + |φ t|) * ‖v‖ := by
    rw [spatialJacobian_planarExampleField_ofLp_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_left hv0 (abs_nonneg b),
      mul_le_mul hc1 hv1 (abs_nonneg _) (by positivity)]
  have hsq : ‖J v‖ ^ 2 ≤ ((2 * |φ t| + |b| + 4) * ‖v‖) ^ 2 := by
    rw [norm_sq_euclidean_fin_two]
    have hsum : |(J v).ofLp 0| + |(J v).ofLp 1| ≤ (2 * |φ t| + |b| + 4) * ‖v‖ := by linarith
    calc (J v).ofLp 0 ^ 2 + (J v).ofLp 1 ^ 2
      _ = |(J v).ofLp 0| ^ 2 + |(J v).ofLp 1| ^ 2 := by simp [sq_abs]
      _ ≤ (|(J v).ofLp 0| + |(J v).ofLp 1|) ^ 2 := by
          nlinarith [abs_nonneg ((J v).ofLp 0), abs_nonneg ((J v).ofLp 1)]
      _ ≤ ((2 * |φ t| + |b| + 4) * ‖v‖) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Global forward existence and uniqueness for the planar nonlinear system**: for any parameter
`b : ℝ`, initial time `t₀ : ℝ`, continuous scalar coefficient `φ` on `Set.Ici t₀`, continuous
perturbation `δ` on `Set.Ici t₀`, and initial state `x₀ : EuclideanSpace ℝ (Fin 2)`, there exists a
unique global solution on `Set.Ici t₀` starting at `x₀`. -/
theorem existsUnique_isPerturbedODESol_planarExampleField (b : ℝ) {φ : ℝ → ℝ}
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hφ : ContinuousOn φ (Set.Ici t₀)) (hδ : ContinuousOn δ (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField b φ) δ t₀ x ∧ x t₀ = x₀ ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
          IsPerturbedODESol (planarExampleField b φ) δ t₀ y → y t₀ = x₀ →
            Set.EqOn y x (Set.Ici t₀) :=
  existsUnique_isPerturbedODESol (fun t _ ↦ contDiff_one_planarExampleField b φ t)
    (continuousOn_planarExampleField b hφ) hδ
    (((continuousOn_const.mul hφ.abs).add continuousOn_const).add continuousOn_const)
    (fun x t _ ↦ norm_spatialJacobian_planarExampleField_le b φ x t) x₀

/-- Global forward existence for `planarExampleField` on `Set.Ici t₀`. -/
theorem exists_isPerturbedODESol_planarExampleField (b : ℝ) {φ : ℝ → ℝ}
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hφ : ContinuousOn φ (Set.Ici t₀)) (hδ : ContinuousOn δ (Set.Ici t₀))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField b φ) δ t₀ x ∧ x t₀ = x₀ := by
  obtain ⟨x, hx, hx₀, _⟩ := existsUnique_isPerturbedODESol_planarExampleField b hφ hδ x₀
  exact ⟨x, hx, hx₀⟩

/-! ### 3. Cubic Damping Regime ($b = 5$, $\phi(t) = -6 - t^3$, $\alpha(t) = 1 / 2 + t^3$) -/

/-- At `b = 5`, `planarExampleDiscriminant 5 x ≤ 41 < 49` for every `x : EuclideanSpace ℝ (Fin 2)`.
-/
theorem planarExampleDiscriminant_five_lt (x : EuclideanSpace ℝ (Fin 2)) :
    planarExampleDiscriminant 5 x < 49 := by
  rw [planarExampleDiscriminant_eq_add_sq]
  have hc0 := Real.cos_le_one (x.ofLp 0)
  have hc0' := Real.neg_one_le_cos (x.ofLp 0)
  have hc1 := Real.cos_le_one (x.ofLp 1)
  have hc1' := Real.neg_one_le_cos (x.ofLp 1)
  have hsq : (Real.cos (x.ofLp 0) - Real.cos (x.ofLp 1) - 2) ^ 2 ≤ 16 := by nlinarith
  linarith

/-- At `b = 5`, `Real.sqrt (planarExampleDiscriminant 5 x) < 7` for all
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem sqrt_planarExampleDiscriminant_five_lt (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (planarExampleDiscriminant 5 x) < 7 := by
  rw [show (7 : ℝ) = Real.sqrt (7 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (planarExampleDiscriminant_nonneg 5 x)
    ((planarExampleDiscriminant_five_lt x).trans_eq (by norm_num))

/-- **Logarithmic-norm dissipation bound in the cubic parameter regime**: for `b = 5` and
`φ(s) = -6 - s ^ 3`,
`(spatialJacobian (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) x t).logNorm ≤ -(1 / 2 + t ^ 3)` for
all `x : EuclideanSpace ℝ (Fin 2)` and `t : ℝ`. -/
theorem logNorm_planarExampleField_cubic_le (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (spatialJacobian (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) x t).logNorm ≤
      -(1 / 2 + t ^ 3) := by
  rw [logNorm_spatialJacobian_planarExampleField]
  have hc0 := Real.cos_le_one (x.ofLp 0)
  have hc1 := Real.cos_le_one (x.ofLp 1)
  have hsqrt := (sqrt_planarExampleDiscriminant_five_lt x).le
  linarith

/-- **Uniform exponential contraction of trajectory differences in the cubic regime**: for every
perturbation `δ : ℝ → EuclideanSpace ℝ (Fin 2)`, any two solutions `x`, `xStar` on `[0, ∞)` satisfy
`‖x t - xStar t‖ ≤ Real.exp (-(1 / 2) * t) * ‖x 0 - xStar 0‖` for all `t ∈ Set.Ici 0`. -/
theorem norm_sub_le_exp_planarExampleField_cubic {δ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x xStar : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) δ 0 x)
    (hxStar : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) δ 0 xStar)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ‖x t - xStar t‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) * ‖x 0 - xStar 0‖ := by
  simpa [sub_zero] using norm_sub_le_exp_of_logNorm_le
    (α := fun s ↦ (1 / 2 : ℝ) + s ^ 3) (α₀ := (1 / 2 : ℝ))
    (fun s _ ↦ contDiff_one_planarExampleField 5 (fun r ↦ -6 - r ^ 3) s) (by fun_prop)
    (fun y s _ ↦ logNorm_planarExampleField_cubic_le y s)
    (fun s hs ↦ by linarith [pow_nonneg (show (0 : ℝ) ≤ s from hs) 3]) hx hxStar ht

/-- **Global incremental stability in the cubic parameter regime**: for every perturbation
`δ : ℝ → EuclideanSpace ℝ (Fin 2)`, the planar system with `b = 5` and `φ(s) = -6 - s ^ 3` is
globally incrementally stable from `t₀ = 0`. -/
theorem isGloballyIncrementallyStable_planarExampleField_cubic
    (δ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsGloballyIncrementallyStable (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) δ 0 :=
  isGloballyIncrementallyStable_of_logNorm_le
    (α := fun s ↦ (1 / 2 : ℝ) + s ^ 3) (α₀ := (1 / 2 : ℝ))
    (fun s _ ↦ contDiff_one_planarExampleField 5 (fun r ↦ -6 - r ^ 3) s) (by fun_prop)
    (by norm_num) (fun y s _ ↦ logNorm_planarExampleField_cubic_le y s)
    (fun s hs ↦ by linarith [pow_nonneg (show (0 : ℝ) ≤ s from hs) 3])

/-- If `δ =o[atTop] fun t ↦ t ^ 3`, then the inhomogeneous-to-damping ratio
`‖planarExampleField 5 (fun s ↦ -6 - s ^ 3) 0 t + δ t‖ / (1 / 2 + t ^ 3)` converges to `0` as
`t → ∞`. -/
theorem tendsto_ratio_planarExampleField_cubic_of_isLittleO
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} (hδ : δ =o[atTop] fun t : ℝ ↦ t ^ 3) :
    Tendsto
      (fun t ↦ ‖planarExampleField 5 (fun s ↦ -6 - s ^ 3) 0 t + δ t‖ / ((1 / 2 : ℝ) + t ^ 3))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hδ.norm_left.tendsto_div_nhds_zero
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (norm_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [planarExampleField_zero, zero_add]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)

/-- **Robust convergence of all solutions to the origin under $o(t^3)$ perturbations**: if
`δ =o[atTop] fun t ↦ t ^ 3`, then every global solution `x` on `[0, ∞)` of the cubic planar system
converges to `0` as `t → ∞`. -/
theorem tendsto_zero_planarExampleField_cubic_of_isLittleO
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hδ : δ =o[atTop] fun t : ℝ ↦ t ^ 3)
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) δ 0 x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_logNorm_le
    (α := fun s ↦ (1 / 2 : ℝ) + s ^ 3) (α₀ := (1 / 2 : ℝ))
    (fun s _ ↦ contDiff_one_planarExampleField 5 (fun r ↦ -6 - r ^ 3) s) (by fun_prop)
    (by norm_num) (fun y s _ ↦ logNorm_planarExampleField_cubic_le y s)
    (fun s hs ↦ by linarith [pow_nonneg (show (0 : ℝ) ≤ s from hs) 3])
    (tendsto_ratio_planarExampleField_cubic_of_isLittleO hδ) hx

/-! ### 4. Unbounded $o(t^3)$ Perturbation Witness -/

/-- The unbounded admissible perturbation `δ(t) = (5 sin² t, t)ᵀ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fig1Perturbation (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 * Real.sin t ^ 2, t]

/-- Definitional unfolding of `Papers.arxiv_2206_12945.fig1Perturbation`. -/
theorem fig1Perturbation_def (t : ℝ) :
    fig1Perturbation t = WithLp.toLp 2 ![5 * Real.sin t ^ 2, t] := by rfl

@[simp, grind =] theorem fig1Perturbation_ofLp_zero (t : ℝ) :
    (fig1Perturbation t).ofLp 0 = 5 * Real.sin t ^ 2 := by rfl

@[simp, grind =] theorem fig1Perturbation_ofLp_one (t : ℝ) :
    (fig1Perturbation t).ofLp 1 = t := by rfl

/-- Continuity of `fig1Perturbation` on `ℝ`. -/
theorem continuous_fig1Perturbation : Continuous fig1Perturbation := by
  refine toEuclideanFin2.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- The perturbation `fig1Perturbation` is unbounded: `‖fig1Perturbation t‖ → ∞` as `t → ∞`. -/
theorem tendsto_norm_fig1Perturbation_atTop :
    Tendsto (fun t ↦ ‖fig1Perturbation t‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  calc t = |(fig1Perturbation t).ofLp 1| := by simp [abs_of_nonneg ht]
    _ ≤ ‖fig1Perturbation t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fig1Perturbation t) 1

/-- `fig1Perturbation` has sub-cubic growth `fig1Perturbation =o[atTop] fun t ↦ t ^ 3`. -/
theorem isLittleO_fig1Perturbation :
    fig1Perturbation =o[atTop] fun t : ℝ ↦ t ^ 3 := by
  rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto']
  · have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h6 : Tendsto (fun t : ℝ ↦ 6 * (t ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul 6
    refine squeeze_zero' ?_ ?_ h6
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_nonneg (norm_nonneg _) (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsq : ‖fig1Perturbation t‖ ^ 2 ≤ (6 * t) ^ 2 := by
        rw [norm_sq_euclidean_fin_two, fig1Perturbation_ofLp_zero, fig1Perturbation_ofLp_one]
        have hsin : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
        have hsin0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
        nlinarith
      have hnorm : ‖fig1Perturbation t‖ ≤ 6 * t := le_of_sq_le_sq hsq (by positivity)
      have ht3_pos : 0 < t ^ 3 := by positivity
      calc ‖fig1Perturbation t‖ / t ^ 3
        _ ≤ (6 * t) / t ^ 3 := div_le_div_of_nonneg_right hnorm ht3_pos.le
        _ = 6 * (t ^ 2)⁻¹ := by field_simp [show t ≠ 0 by positivity]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht hzero
    exfalso
    have : 0 < t ^ 3 := by positivity
    linarith

/-- **Global well-posedness, GIS, and convergence to `0` under `fig1Perturbation`**: for every
initial state `x₀ : EuclideanSpace ℝ (Fin 2)`, the cubic planar system driven by the unbounded
perturbation `fig1Perturbation` is globally incrementally stable on `[0, ∞)` and admits a unique
global solution starting at `x₀`, which converges to `0` as `t → ∞`. -/
theorem existsUnique_fig1_solution_and_tendsto_zero (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsGloballyIncrementallyStable
      (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 ∧
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 x ∧
      x 0 = x₀ ∧ Tendsto x atTop (𝓝 0) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 y →
        y 0 = x₀ → Set.EqOn y x (Set.Ici 0) := by
  refine ⟨isGloballyIncrementallyStable_planarExampleField_cubic fig1Perturbation, ?_⟩
  obtain ⟨x, hx, hx₀, huniq⟩ :=
    existsUnique_isPerturbedODESol_planarExampleField 5 (φ := fun s ↦ -6 - s ^ 3) (t₀ := 0)
      ((continuous_const.sub (continuous_pow 3)).continuousOn)
      continuous_fig1Perturbation.continuousOn x₀
  exact ⟨x, hx, hx₀, tendsto_zero_planarExampleField_cubic_of_isLittleO
    isLittleO_fig1Perturbation hx, huniq⟩

/-- Concrete trajectory witness for initial state `(-2, 5)ᵀ` under `fig1Perturbation`. -/
theorem existsUnique_fig1_initial_neg_two_five :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 x ∧
      x 0 = WithLp.toLp 2 ![-2, 5] ∧ Tendsto x atTop (𝓝 0) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 y →
        y 0 = WithLp.toLp 2 ![-2, 5] → Set.EqOn y x (Set.Ici 0) :=
  (existsUnique_fig1_solution_and_tendsto_zero (WithLp.toLp 2 ![-2, 5])).2

/-- **Non-degenerate distinct-trajectory witness**: the global solutions starting at `(-2, 5)ᵀ` and
`(0, 0)ᵀ` under the unbounded perturbation `fig1Perturbation` are distinct on `[0, ∞)`, contract
exponentially toward one another, and both converge to `0` as `t → ∞`. -/
theorem exists_fig1_distinct_solutions_tendsto_zero :
    ∃ x y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 x ∧
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig1Perturbation 0 y ∧
      x 0 = WithLp.toLp 2 ![-2, 5] ∧ y 0 = WithLp.toLp 2 ![0, 0] ∧
      ¬ Set.EqOn x y (Set.Ici 0) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨_, x, hx, hx₀, hx_lim, _⟩ :=
    existsUnique_fig1_solution_and_tendsto_zero (WithLp.toLp 2 ![-2, 5])
  obtain ⟨_, y, hy, hy₀, hy_lim, _⟩ :=
    existsUnique_fig1_solution_and_tendsto_zero (WithLp.toLp 2 ![0, 0])
  refine ⟨x, y, hx, hy, hx₀, hy₀, fun heq ↦ ?_, hx_lim, hy_lim⟩
  have h0 : x 0 = y 0 := heq (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  rw [hx₀, hy₀] at h0
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0
  norm_num at hcoord

/-! ### 5. Borderline $O(t^3)$ Perturbation and Explicit Convergence to $(0, 4)^T$ -/

/-- The borderline perturbation `δ(t) = (5 sin² t, 4 t³)ᵀ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fig2Perturbation (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 * Real.sin t ^ 2, 4 * t ^ 3]

/-- Definitional unfolding of `Papers.arxiv_2206_12945.fig2Perturbation`. -/
theorem fig2Perturbation_def (t : ℝ) :
    fig2Perturbation t = WithLp.toLp 2 ![5 * Real.sin t ^ 2, 4 * t ^ 3] := by rfl

@[simp, grind =] theorem fig2Perturbation_ofLp_zero (t : ℝ) :
    (fig2Perturbation t).ofLp 0 = 5 * Real.sin t ^ 2 := by rfl

@[simp, grind =] theorem fig2Perturbation_ofLp_one (t : ℝ) :
    (fig2Perturbation t).ofLp 1 = 4 * t ^ 3 := by rfl

/-- Continuity of `fig2Perturbation` on `ℝ`. -/
theorem continuous_fig2Perturbation : Continuous fig2Perturbation := by
  refine toEuclideanFin2.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private lemma tendsto_const_add_cube_inv_zero (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (c + t ^ 3)⁻¹) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ 3) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 3 ≠ 0)
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hpow)

/-- Under the borderline perturbation `fig2Perturbation`, the ratio
`‖planarExampleField 5 (fun s ↦ -6 - s ^ 3) 0 t + fig2Perturbation t‖ / (1 / 2 + t ^ 3)` converges
to `4` (rather than `0`) as `t → ∞`. -/
theorem tendsto_ratio_fig2Perturbation :
    Tendsto (fun t ↦
      ‖planarExampleField 5 (fun s ↦ -6 - s ^ 3) 0 t + fig2Perturbation t‖ /
        ((1 / 2 : ℝ) + t ^ 3)) atTop (𝓝 4) := by
  have hinv_zero := tendsto_const_add_cube_inv_zero (1 / 2 : ℝ)
  have hlow_lim : Tendsto (fun t : ℝ ↦ 4 - 2 * ((1 / 2 : ℝ) + t ^ 3)⁻¹) atTop (𝓝 4) := by
    simpa using tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hhigh_lim : Tendsto (fun t : ℝ ↦ 4 + 3 * ((1 / 2 : ℝ) + t ^ 3)⁻¹) atTop (𝓝 4) := by
    simpa using tendsto_const_nhds.add (hinv_zero.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [planarExampleField_zero, zero_add]
    have hden_pos : 0 < (1 / 2 : ℝ) + t ^ 3 := by positivity
    have hlow_norm : 4 * t ^ 3 ≤ ‖fig2Perturbation t‖ := by
      calc 4 * t ^ 3 = |(fig2Perturbation t).ofLp 1| := by
            rw [fig2Perturbation_ofLp_one, abs_of_nonneg (by positivity)]
        _ ≤ ‖fig2Perturbation t‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fig2Perturbation t) 1
    rw [show 4 - 2 * ((1 / 2 : ℝ) + t ^ 3)⁻¹ = (4 * t ^ 3) / ((1 / 2 : ℝ) + t ^ 3) by
      field_simp [hden_pos.ne']; ring]
    exact div_le_div_of_nonneg_right hlow_norm hden_pos.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [planarExampleField_zero, zero_add]
    have hden_pos : 0 < (1 / 2 : ℝ) + t ^ 3 := by positivity
    have hsq : ‖fig2Perturbation t‖ ^ 2 ≤ (4 * t ^ 3 + 5) ^ 2 := by
      rw [norm_sq_euclidean_fin_two, fig2Perturbation_ofLp_zero, fig2Perturbation_ofLp_one]
      nlinarith [Real.sin_sq_le_one t, sq_nonneg (Real.sin t), (by positivity : 0 ≤ t ^ 3)]
    rw [show 4 + 3 * ((1 / 2 : ℝ) + t ^ 3)⁻¹ = (4 * t ^ 3 + 5) / ((1 / 2 : ℝ) + t ^ 3) by
      field_simp [hden_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (le_of_sq_le_sq hsq (by positivity)) hden_pos.le

/-- The asymptotic ratio condition fails for `fig2Perturbation`: the ratio does not tend to `0`. -/
theorem not_tendsto_ratio_fig2Perturbation_zero :
    ¬ Tendsto (fun t ↦
      ‖planarExampleField 5 (fun s ↦ -6 - s ^ 3) 0 t + fig2Perturbation t‖ /
        ((1 / 2 : ℝ) + t ^ 3)) atTop (𝓝 0) := fun h0 ↦ by
  have h04 : (0 : ℝ) = 4 := tendsto_nhds_unique h0 tendsto_ratio_fig2Perturbation
  norm_num at h04

/-- First-coordinate scalar ODE satisfied along any global solution `x` of the cubic planar system
driven by `fig2Perturbation`. -/
theorem isPerturbedODESol_fig2_coord_zero {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    IsPerturbedODESol (fun u t ↦ (-6 - t ^ 3) * u + Real.sin u) (fun t ↦ 5 * Real.sin t ^ 2) 0
      (fun t ↦ (x t).ofLp 0) := by
  rw [isPerturbedODESol_iff]
  intro t ht
  exact ((euclidProj 0).hasFDerivAt.comp_hasDerivWithinAt t
    (hx.hasDerivWithinAt ht)).congr_deriv (by simp)

/-- Along any global solution `x` of the cubic planar system driven by `fig2Perturbation`, the
first coordinate `(x t).ofLp 0` converges to `0` as `t → ∞`. -/
theorem tendsto_fig2_coord_zero {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    Tendsto (fun t ↦ (x t).ofLp 0) atTop (𝓝 0) := by
  refine real_tendsto_zero_of_deriv_le (α := fun t ↦ 5 + t ^ 3) (α₀ := 5)
    (fun t _ ↦ by fun_prop) (by fun_prop) (by norm_num) (fun u t _ ↦ ?_)
    (fun t ht ↦ by linarith [pow_nonneg (show (0 : ℝ) ≤ t from ht) 3]) ?_
    (isPerturbedODESol_fig2_coord_zero hx)
  · have hd : HasDerivAt (fun z ↦ (-6 - t ^ 3) * z + Real.sin z)
        ((-6 - t ^ 3) * 1 + Real.cos u) u :=
      ((hasDerivAt_id u).const_mul (-6 - t ^ 3)).add (Real.hasDerivAt_sin u)
    rw [hd.deriv]; linarith [Real.cos_le_one u]
  · have h5 : Tendsto (fun t : ℝ ↦ 5 * (5 + t ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_add_cube_inv_zero 5).const_mul 5
    refine squeeze_zero' ?_ ?_ h5
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact div_nonneg (abs_nonneg _) (by linarith [pow_nonneg ht 3])
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hden : 0 < 5 + t ^ 3 := by linarith [pow_nonneg ht 3]
      have hnum : |(-6 - t ^ 3) * 0 + Real.sin 0 + 5 * Real.sin t ^ 2| ≤ 5 := by
        rw [mul_zero, Real.sin_zero, add_zero, zero_add, abs_of_nonneg (by positivity)]
        nlinarith [Real.sin_sq_le_one t]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hnum hden.le

/-- Shifted second-coordinate scalar ODE
`x̃₂'(t) = -(4 + t³) x̃₂(t) + sin(x̃₂(t) + 4) + (5 x₁(t) - 16)` satisfied by `t ↦ (x t).ofLp 1 - 4`
along any global solution `x` under `fig2Perturbation`. -/
theorem isPerturbedODESol_fig2_shifted_coord_one {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    IsPerturbedODESol (fun u t ↦ -(4 + t ^ 3) * u + Real.sin (u + 4))
      (fun t ↦ 5 * (x t).ofLp 0 - 16) 0 (fun t ↦ (x t).ofLp 1 - 4) := by
  rw [isPerturbedODESol_iff]
  intro t ht
  have h1 : HasDerivWithinAt (fun s ↦ (x s).ofLp 1)
      (5 * (x t).ofLp 0 + (2 + (-6 - t ^ 3)) * (x t).ofLp 1 + Real.sin ((x t).ofLp 1) + 4 * t ^ 3)
      (Set.Ici 0) t :=
    ((euclidProj 1).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt ht)).congr_deriv (by simp)
  refine (h1.sub_const 4).congr_deriv ?_
  rw [sub_add_cancel]; ring

/-- Along any global solution `x` under `fig2Perturbation`, the shifted second coordinate
`(x t).ofLp 1 - 4` converges to `0` as `t → ∞`. -/
theorem tendsto_fig2_shifted_coord_one {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    Tendsto (fun t ↦ (x t).ofLp 1 - 4) atTop (𝓝 0) := by
  refine real_tendsto_zero_of_deriv_le (α := fun t ↦ 3 + t ^ 3) (α₀ := 3)
    (fun t _ ↦ by fun_prop) (by fun_prop) (by norm_num) (fun u t _ ↦ ?_)
    (fun t ht ↦ by linarith [pow_nonneg (show (0 : ℝ) ≤ t from ht) 3]) ?_
    (isPerturbedODESol_fig2_shifted_coord_one hx)
  · have hd : HasDerivAt (fun z ↦ -(4 + t ^ 3) * z + Real.sin (z + 4))
        (-(4 + t ^ 3) * 1 + Real.cos (u + 4) * 1) u :=
      ((hasDerivAt_id' u).const_mul (-(4 + t ^ 3))).add (((hasDerivAt_id' u).add_const 4).sin)
    rw [hd.deriv]; linarith [Real.cos_le_one (u + 4)]
  · have hinner : Tendsto
        (fun t ↦ (-(4 + t ^ 3) * 0 + Real.sin (0 + 4)) + (5 * (x t).ofLp 0 - 16))
        atTop (𝓝 (Real.sin 4 + (5 * 0 - 16))) := by
      simpa only [mul_zero, neg_zero, zero_add] using
        (tendsto_const_nhds (x := Real.sin 4)).add
          (((tendsto_fig2_coord_zero hx).const_mul 5).sub_const 16)
    rw [show Real.sin 4 + (5 * 0 - 16) = Real.sin 4 - 16 by ring] at hinner
    simpa [div_eq_mul_inv] using hinner.abs.mul (tendsto_const_add_cube_inv_zero 3)

/-- Along any global solution `x` under `fig2Perturbation`, the second coordinate `(x t).ofLp 1`
converges to `4` as `t → ∞`. -/
theorem tendsto_fig2_coord_one {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    Tendsto (fun t ↦ (x t).ofLp 1) atTop (𝓝 4) := by
  simpa using (tendsto_fig2_shifted_coord_one hx).add_const 4

/-- **Explicit convergence of all solutions to `(0, 4)ᵀ` under the borderline perturbation**: every
global solution `x` on `[0, ∞)` of the cubic planar system driven by `fig2Perturbation` satisfies
`Tendsto x atTop (𝓝 (WithLp.toLp 2 ![0, 4]))`. -/
theorem tendsto_fig2_solution {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    Tendsto x atTop (𝓝 (WithLp.toLp 2 ![0, 4])) := by
  have hpi : Tendsto (fun t ↦ (x t).ofLp) atTop (𝓝 ![0, 4]) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using tendsto_fig2_coord_zero hx
    · simpa using tendsto_fig2_coord_one hx
  exact (toEuclideanFin2.continuous.tendsto ![0, 4]).comp hpi

/-- No global solution of the cubic planar system driven by `fig2Perturbation` converges to `0`. -/
theorem not_tendsto_fig2_solution_zero {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro h0
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 4] :=
    tendsto_nhds_unique h0 (tendsto_fig2_solution hx)
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) heq
  norm_num at hcoord

/-- **Global well-posedness, GIS, and non-zero attraction under `fig2Perturbation`**: for every
initial state `x₀ : EuclideanSpace ℝ (Fin 2)`, the cubic planar system driven by `fig2Perturbation`
remains globally incrementally stable on `[0, ∞)` and admits a unique global solution starting at
`x₀`, which converges to `(0, 4)ᵀ` rather than `0`, confirming sharpness of the asymptotic ratio
condition. -/
theorem existsUnique_fig2_solution (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsGloballyIncrementallyStable
      (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 ∧
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x ∧
      x 0 = x₀ ∧ Tendsto x atTop (𝓝 (WithLp.toLp 2 ![0, 4])) ∧ ¬ Tendsto x atTop (𝓝 0) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 y →
        y 0 = x₀ → Set.EqOn y x (Set.Ici 0) := by
  refine ⟨isGloballyIncrementallyStable_planarExampleField_cubic fig2Perturbation, ?_⟩
  obtain ⟨x, hx, hx₀, huniq⟩ :=
    existsUnique_isPerturbedODESol_planarExampleField 5 (φ := fun s ↦ -6 - s ^ 3) (t₀ := 0)
      ((continuous_const.sub (continuous_pow 3)).continuousOn)
      continuous_fig2Perturbation.continuousOn x₀
  exact ⟨x, hx, hx₀, tendsto_fig2_solution hx, not_tendsto_fig2_solution_zero hx, huniq⟩

/-- Concrete trajectory witness for initial state `(-2, 5)ᵀ` under the borderline perturbation
`fig2Perturbation`, converging to `(0, 4)ᵀ`. -/
theorem existsUnique_fig2_initial_neg_two_five :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 x ∧
      x 0 = WithLp.toLp 2 ![-2, 5] ∧ Tendsto x atTop (𝓝 (WithLp.toLp 2 ![0, 4])) ∧
      ¬ Tendsto x atTop (𝓝 0) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsPerturbedODESol (planarExampleField 5 (fun s ↦ -6 - s ^ 3)) fig2Perturbation 0 y →
        y 0 = WithLp.toLp 2 ![-2, 5] → Set.EqOn y x (Set.Ici 0) :=
  (existsUnique_fig2_solution (WithLp.toLp 2 ![-2, 5])).2

end Papers.arxiv_2206_12945
