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

public import Papers.arxiv_2206_09942.AssumptionsAndLemmas
public import Papers.arxiv_2206_09942.EQPConstraints

/-!
# Residual-Based Output and Gradient Error Estimates (Section 3.3 & Appendix B)

This module formalizes Section 3.3 and Appendix B of Wen and Zahr (`arXiv:2206.09942`),
under standard Lean axioms:

1. **Theorem 1 (`the:qoi_grad_errbnd`)**:
   - `qoi_error_bound_of_residuals` (`eqn:eqp:qoi_errbnd`): residual-based bound on
     $|f(\mu) - \tilde f_\Phi(\mu; \rho)|$.
   - `grad_error_bound_of_residuals` (`eqn:eqp:qoi_grad_errbnd`): residual-based bound on
     $\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2$.
2. **Exact ROM recovery when primal/adjoint states lie in $\mathrm{Ran}(\Phi)$**:
   `rom_primal_exact_of_mem_range` and `rom_adjoint_exact_of_mem_range`.
3. **Corollaries 1.1–1.3 (`cor:qoi_errbnd`, `cor:qoi_grad_errbnd`, `cor:both_errbnd`)**:
   - `cor_qoi_errbnd`: $|f(\mu) - \tilde f_\Phi(\mu; \rho)| \le c_2 \delta_{\mathrm{rp}} +
     \delta_{\mathrm{q}}$.
   - `cor_qoi_grad_errbnd_linfty`: exact $\ell_\infty$ bound
     $\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_\infty \le
     c_3' \delta_{\mathrm{rp}} + c_4' \delta_{\mathrm{ra}} + \delta_{\mathrm{ga}}$.
   - `cor_qoi_grad_errbnd_l2`: sharp repaired Euclidean $\ell_2$ bound
     $\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2 \le
     c_3' \delta_{\mathrm{rp}} + c_4' \delta_{\mathrm{ra}} + \sqrt{N_\mu}\,\delta_{\mathrm{ga}}$.
   - `cor_both_errbnd_l2` and `cor_both_errbnd_linfty`: combined QoI and gradient bounds.
4. **Sharpness / Erratum Counterexample for Corollary 1.2 in Euclidean $\ell_2$ norm**:
   `cor_qoi_grad_errbnd_l2_unit_coeff_false` exhibits a genuine 2-element, 2-parameter EQP
   instance satisfying all hypotheses of Corollary 1.2 (including LP optimality of $\rho$)
   where $\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2 = \sqrt{2}/2 > 1/2 =
   c_3' \cdot 0 + c_4' \cdot 0 + \delta_{\mathrm{ga}}$ for all $c_3', c_4' > 0$.
-/

public section

namespace Papers.arxiv_2206_09942

open scoped InnerProductSpace Topology

/-! ## 1. Theorem 1 (`the:qoi_grad_errbnd`) -/

/-- Theorem 1 (QoI bound, `eqn:eqp:qoi_errbnd`): under Assumptions A.1 and A.2, there exist
constants $c_1, c_2 > 0$ independent of $\mu \in \mathcal{D}$ and $\rho \in \mathcal{R}$
bounding $|f(\mu) - \tilde f_\Phi(\mu; \rho)|$ by the HDM primal residual at
$\Phi \hat y_\Phi^\star(\mu)$, the EQP primal residual at $\hat y_\Phi^\star(\mu)$, and
the direct QoI quadrature error. -/
theorem qoi_error_bound_of_residuals {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {D : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hyHat_mem : ∀ μ ∈ D, yHatStar μ ∈ Y)
    (hΦyHat_mem : ∀ μ ∈ D, Φ (yHatStar μ) ∈ U) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ μ ∈ D, ∀ ρ ∈ Rcal,
        |reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ| ≤
          c₁ * ‖r (Φ (yHatStar μ), μ)‖ +
          c₂ * ‖rTilde ρ (yHatStar μ, μ)‖ +
          |romQoI j Φ (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)| := by
  have huStar_mem : ∀ μ ∈ D, uStar μ ∈ U := fun μ hμ ↦
    hHDM.hsol_mem () trivial μ hμ (uStar μ) (huStar_sol μ hμ)
  have hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y := fun ρ hρ μ hμ ↦
    hEQP.hsol_mem ρ hρ μ hμ (yTildeStar ρ μ) (hyTilde_sol ρ hρ μ hμ)
  obtain ⟨c₁, _, _, hc₁, _, _, hhdm⟩ :=
    hdm_diff_qoi_grad hHDM (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin Nu))))
      huStar_mem huStar_sol hlamStar_sol
  obtain ⟨c₂, _, _, hc₂, _, _, heqp⟩ :=
    eqp_diff_qoi_grad hEQP (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))
      hyTilde_mem hyTilde_sol hlamTilde_sol
  refine ⟨c₁, c₂, hc₁, hc₂, fun μ hμ ρ hρ ↦ ?_⟩
  have h1 : |j (uStar μ, μ) - j (Φ (yHatStar μ), μ)| ≤ c₁ * ‖r (Φ (yHatStar μ), μ)‖ :=
    (hhdm μ hμ (Φ (yHatStar μ)) (hΦyHat_mem μ hμ) 0 rfl).1
  have h2 : |jTilde ρ (yTildeStar ρ μ, μ) - jTilde ρ (yHatStar μ, μ)| ≤
      c₂ * ‖rTilde ρ (yHatStar μ, μ)‖ :=
    (heqp ρ hρ μ hμ (yHatStar μ) (hyHat_mem μ hμ) 0 rfl).1
  have htri : |j (uStar μ, μ) - jTilde ρ (yTildeStar ρ μ, μ)| ≤
      |j (uStar μ, μ) - j (Φ (yHatStar μ), μ)| +
      |jTilde ρ (yHatStar μ, μ) - jTilde ρ (yTildeStar ρ μ, μ)| +
      |j (Φ (yHatStar μ), μ) - jTilde ρ (yHatStar μ, μ)| := by
    have hsplit : j (uStar μ, μ) - jTilde ρ (yTildeStar ρ μ, μ) =
        (j (uStar μ, μ) - j (Φ (yHatStar μ), μ)) +
        (jTilde ρ (yHatStar μ, μ) - jTilde ρ (yTildeStar ρ μ, μ)) +
        (j (Φ (yHatStar μ), μ) - jTilde ρ (yHatStar μ, μ)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (jTilde ρ (yHatStar μ, μ))] at htri
  simp only [reducedQoI_apply, romQoI_apply]
  linarith

/-- Theorem 1 (gradient bound, `eqn:eqp:qoi_grad_errbnd`): under Assumptions A.1 and A.2,
there exist constants $c_1', c_2', c_3', c_4' > 0$ independent of $\mu \in \mathcal{D}$ and
$\rho \in \mathcal{R}$ bounding the Euclidean gradient error
$\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2$ by the HDM and EQP primal/adjoint
residuals and the direct gradient-reconstruction quadrature error. -/
theorem grad_error_bound_of_residuals {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U Λ : Set (EuclideanSpace ℝ (Fin Nu))} {Y Z : Set (EuclideanSpace ℝ (Fin n))}
    {D : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (hZ_bdd : Bornology.IsBounded Z)
    (hD_open : IsOpen D)
    (huStar_diff : ∀ μ ∈ D, DifferentiableAt ℝ uStar μ)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyTilde_diff : ∀ ρ ∈ Rcal, ∀ μ ∈ D, DifferentiableAt ℝ (yTildeStar ρ) μ)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hyHat_mem : ∀ μ ∈ D, yHatStar μ ∈ Y)
    (hlamHat_mem : ∀ μ ∈ D, lamHatStar μ ∈ Z)
    (hΦyHat_mem : ∀ μ ∈ D, Φ (yHatStar μ) ∈ U)
    (hΦlamHat_mem : ∀ μ ∈ D, Φ (lamHatStar μ) ∈ Λ) :
    ∃ c₁' c₂' c₃' c₄' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧ 0 < c₃' ∧ 0 < c₄' ∧
      ∀ μ ∈ D, ∀ ρ ∈ Rcal,
        ‖gradient (reducedQoI j uStar) μ -
            gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ‖ ≤
          c₁' * ‖r (Φ (yHatStar μ), μ)‖ +
          c₂' * ‖adjointResidual r j (Φ (lamHatStar μ)) (Φ (yHatStar μ)) μ‖ +
          c₃' * ‖rTilde ρ (yHatStar μ, μ)‖ +
          c₄' * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ +
          ‖gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
            gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ := by
  have huStar_mem : ∀ μ ∈ D, uStar μ ∈ U := fun μ hμ ↦
    hHDM.hsol_mem () trivial μ hμ (uStar μ) (huStar_sol μ hμ)
  have hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y := fun ρ hρ μ hμ ↦
    hEQP.hsol_mem ρ hρ μ hμ (yTildeStar ρ μ) (hyTilde_sol ρ hρ μ hμ)
  obtain ⟨_, c₁', c₂', _, hc₁', hc₂', hhdm⟩ :=
    hdm_diff_qoi_grad hHDM hΛ_bdd huStar_mem huStar_sol hlamStar_sol
  obtain ⟨_, c₃', c₄', _, hc₃', hc₄', heqp⟩ :=
    eqp_diff_qoi_grad hEQP hZ_bdd hyTilde_mem hyTilde_sol hlamTilde_sol
  refine ⟨c₁', c₂', c₃', c₄', hc₁', hc₂', hc₃', hc₄', fun μ hμ ρ hρ ↦ ?_⟩
  have hgrad_hdm : gradient (reducedQoI j uStar) μ =
      gradReconstruct r j (lamStar μ) (uStar μ) μ :=
    gradient_reducedQoI_eq_gradReconstruct
      (hHDM.hr_diff () trivial (uStar μ) (huStar_mem μ hμ) μ hμ)
      (hHDM.hj_diff () trivial (uStar μ) (huStar_mem μ hμ) μ hμ)
      (huStar_diff μ hμ)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμ) fun μ' hμ' ↦ huStar_sol μ' hμ')
      (hlamStar_sol μ hμ)
  have hgrad_eqp : gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ =
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ :=
    gradient_reducedQoI_eq_gradReconstruct
      (hEQP.hr_diff ρ hρ (yTildeStar ρ μ) (hyTilde_mem ρ hρ μ hμ) μ hμ)
      (hEQP.hj_diff ρ hρ (yTildeStar ρ μ) (hyTilde_mem ρ hρ μ hμ) μ hμ)
      (hyTilde_diff ρ hρ μ hμ)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμ) fun μ' hμ' ↦ hyTilde_sol ρ hρ μ' hμ')
      (hlamTilde_sol ρ hρ μ hμ)
  have hrom_eq : gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ =
      gradReconstruct r j (Φ (lamHatStar μ)) (Φ (yHatStar μ)) μ :=
    gradReconstruct_rom_eq Φ (hHDM.hr_diff () trivial (Φ (yHatStar μ)) (hΦyHat_mem μ hμ) μ hμ)
  have h1 : ‖gradReconstruct r j (lamStar μ) (uStar μ) μ -
      gradReconstruct r j (Φ (lamHatStar μ)) (Φ (yHatStar μ)) μ‖ ≤
      c₁' * ‖r (Φ (yHatStar μ), μ)‖ +
      c₂' * ‖adjointResidual r j (Φ (lamHatStar μ)) (Φ (yHatStar μ)) μ‖ :=
    (hhdm μ hμ (Φ (yHatStar μ)) (hΦyHat_mem μ hμ) (Φ (lamHatStar μ)) (hΦlamHat_mem μ hμ)).2
  have h2 : ‖gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      c₃' * ‖rTilde ρ (yHatStar μ, μ)‖ +
      c₄' * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ :=
    (heqp ρ hρ μ hμ (yHatStar μ) (hyHat_mem μ hμ) (lamHatStar μ) (hlamHat_mem μ hμ)).2
  rw [hgrad_hdm, hgrad_eqp]
  have hsplit : gradReconstruct r j (lamStar μ) (uStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ =
      (gradReconstruct r j (lamStar μ) (uStar μ) μ -
        gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ) +
      (gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ) +
      (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) := by
    abel
  have htri : ‖gradReconstruct r j (lamStar μ) (uStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ‖ ≤
      ‖gradReconstruct r j (lamStar μ) (uStar μ) μ -
        gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ‖ +
      ‖gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ‖ +
      ‖gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← hrom_eq] at h1
  rw [norm_sub_rev (gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ)]
    at htri
  linarith

/-! ## 2. Exact ROM Recovery When Primal and Adjoint States Lie in `Ran Φ` -/

/-- If `uStar μ ∈ Set.range Φ` solves `r (uStar μ, μ) = 0` and the ROM primal equation
`romResidual r Φ (y, μ) = 0` has a unique solution `yHatStar μ`, then `Φ (yHatStar μ) = uStar μ`
and `r (Φ (yHatStar μ), μ) = 0`. -/
theorem rom_primal_exact_of_mem_range {Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {uStar : EuclideanSpace ℝ (Fin Nu)} {yHatStar : EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin Nμ)}
    (huStar_sol : r (uStar, μ) = 0)
    (hmem : uStar ∈ Set.range Φ)
    (hrom_unique : ∀ y : EuclideanSpace ℝ (Fin n), romResidual r Φ (y, μ) = 0 → y = yHatStar) :
    Φ yHatStar = uStar ∧ r (Φ yHatStar, μ) = 0 := by
  obtain ⟨y₀, hy₀⟩ := hmem
  have hrom0 : romResidual r Φ (y₀, μ) = 0 := by
    rw [romResidual_apply, hy₀, huStar_sol, map_zero]
  have hy_eq : y₀ = yHatStar := hrom_unique y₀ hrom0
  rw [← hy_eq]
  exact ⟨hy₀, by rw [hy₀, huStar_sol]⟩

/-- If `Φ yHatStar = uStar`, `lamStar ∈ Set.range Φ` solves the HDM adjoint equation,
`lamHatStar` solves the ROM adjoint equation, and the ROM state Jacobian at `(yHatStar, μ)` is
invertible, then `Φ lamHatStar = lamStar` and the HDM adjoint residual at
`(Φ lamHatStar, Φ yHatStar, μ)` vanishes. -/
theorem rom_adjoint_exact_of_mem_range {Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hΦy : Φ yHatStar = uStar)
    (hr_diff : DifferentiableAt ℝ r (uStar, μ))
    (hj_diff : DifferentiableAt ℝ j (uStar, μ))
    (hlamStar_sol : adjointResidual r j lamStar uStar μ = 0)
    (hlamHat_sol : adjointResidual (romResidual r Φ) (romQoI j Φ) lamHatStar yHatStar μ = 0)
    (hmem : lamStar ∈ Set.range Φ)
    (hjac_inv : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      e.toContinuousLinearMap = partDeriv₁ (romResidual r Φ) yHatStar μ) :
    Φ lamHatStar = lamStar ∧ adjointResidual r j (Φ lamHatStar) (Φ yHatStar) μ = 0 := by
  obtain ⟨z₀, hz₀⟩ := hmem
  have hrom_adj0 : adjointResidual (romResidual r Φ) (romQoI j Φ) z₀ yHatStar μ = 0 := by
    rw [adjointResidual_rom_eq_proj Φ (hΦy ▸ hr_diff) (hΦy ▸ hj_diff), hz₀, hΦy, hlamStar_sol,
      map_zero]
  obtain ⟨e, he⟩ := hjac_inv
  have hdiff0 : (partDeriv₁ (romResidual r Φ) yHatStar μ).adjoint (z₀ - lamHatStar) = 0 := by
    rw [adjointResidual_def] at hrom_adj0 hlamHat_sol
    rw [map_sub, sub_eq_zero.mp hrom_adj0, sub_eq_zero.mp hlamHat_sol, sub_self]
  have hz_eq : z₀ = lamHatStar := by
    have hcomp : e.symm.toContinuousLinearMap.adjoint.comp
        (partDeriv₁ (romResidual r Φ) yHatStar μ).adjoint =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← ContinuousLinearMap.adjoint_comp, ← he]
      have h1 : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        ext v; simp
      rw [h1, ContinuousLinearMap.adjoint_id]
    have hsub0 : z₀ - lamHatStar = 0 := by
      have h2 := congrArg
        (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L (z₀ - lamHatStar))
        hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rw [← h2, hdiff0, map_zero]
    exact sub_eq_zero.mp hsub0
  rw [← hz_eq]
  exact ⟨hz₀, by rw [hz₀, hΦy, hlamStar_sol]⟩

/-! ## 3. Corollaries 1.1–1.3 (`cor:qoi_errbnd`, `cor:qoi_grad_errbnd`, `cor:both_errbnd`) -/

/-- Corollary 1.1 (`cor:qoi_errbnd`, `eqn:eqp:qoi_errbnd2`): when `uStar μ ∈ Set.range Φ` and
`ρ` satisfies the EQP primal-residual and QoI constraints on a training set `Ξ` containing `μ`,
the QoI error is bounded by `c₂ * δ_rp + δ_q` with `c₂ > 0` independent of `μ`. Because exact
primal recovery makes the HDM-to-ROM QoI error vanish at `μ`, this holds directly from
Assumption A.2 (`hEQP`) without needing global `Φ (yHatStar ·) ∈ U` inclusion. -/
theorem cor_qoi_errbnd {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {D Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hunit_r : rTilde unitWeights = romResidual r Φ)
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hyHat_sol : ∀ μ ∈ D, romResidual r Φ (yHatStar μ, μ) = 0)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {δ_rp δ_q : ℝ} {ρ : Fin Ne → ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)},
        μ ∈ D → μ ∈ Ξ → ρ ∈ Rcal →
        uStar μ ∈ Set.range Φ →
        ρ ∈ eqpPrimalResSet (romResidual r Φ) rTilde yHatStar Ξ δ_rp →
        ρ ∈ eqpQoISet (romQoI j Φ) jTilde yHatStar Ξ δ_q →
        |reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ| ≤
          c₂ * δ_rp + δ_q := by
  have hyHat_mem : ∀ μ ∈ D, yHatStar μ ∈ Y := fun μ hμ ↦
    hEQP.hsol_mem unitWeights hunit_mem μ hμ (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμ)
  have hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y := fun ρ hρ μ hμ ↦
    hEQP.hsol_mem ρ hρ μ hμ (yTildeStar ρ μ) (hyTilde_sol ρ hρ μ hμ)
  obtain ⟨c₂₀, _, _, hc₂₀, _, _, heqp⟩ :=
    eqp_diff_qoi_grad hEQP (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))
      hyTilde_mem hyTilde_sol hlamTilde_sol
  let c₂ : ℝ := c₂₀ * max (Real.sqrt n) 1
  have hc₂ : 0 < c₂ := mul_pos hc₂₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₂, hc₂, fun {δ_rp δ_q ρ μ} hμD hμΞ hρR hu_ran hρ_rp hρ_q ↦ ?_⟩
  have hrom_uniq : ∀ y : EuclideanSpace ℝ (Fin n), romResidual r Φ (y, μ) = 0 → y = yHatStar μ := by
    intro y hy
    obtain ⟨y', _, huniq⟩ := hEQP.hsol_unique unitWeights hunit_mem μ hμD
    rw [huniq y (by rw [hunit_r]; exact hy),
      huniq (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμD)]
  have hΦy : Φ (yHatStar μ) = uStar μ :=
    (rom_primal_exact_of_mem_range (huStar_sol μ hμD) hu_ran hrom_uniq).1
  have hrp_inf : linftyNorm (rTilde ρ (yHatStar μ, μ)) ≤ δ_rp := by
    rw [mem_eqpPrimalResSet_iff] at hρ_rp
    have h := hρ_rp μ hμΞ
    rw [hyHat_sol μ hμD, zero_sub, linftyNorm_neg] at h
    exact h
  have hrp_l2 : ‖rTilde ρ (yHatStar μ, μ)‖ ≤ max (Real.sqrt n) 1 * δ_rp := by
    calc
      ‖rTilde ρ (yHatStar μ, μ)‖ ≤ Real.sqrt n * linftyNorm (rTilde ρ (yHatStar μ, μ)) :=
        norm_le_sqrt_mul_linftyNorm _
      _ ≤ max (Real.sqrt n) 1 * linftyNorm (rTilde ρ (yHatStar μ, μ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (linftyNorm_nonneg _)
      _ ≤ max (Real.sqrt n) 1 * δ_rp :=
        mul_le_mul_of_nonneg_left hrp_inf (le_trans zero_le_one (le_max_right _ _))
  have hq : |romQoI j Φ (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)| ≤ δ_q :=
    (mem_eqpQoISet_iff.mp hρ_q) μ hμΞ
  have h2 : |jTilde ρ (yTildeStar ρ μ, μ) - jTilde ρ (yHatStar μ, μ)| ≤
      c₂₀ * ‖rTilde ρ (yHatStar μ, μ)‖ :=
    (heqp ρ hρR μ hμD (yHatStar μ) (hyHat_mem μ hμD) 0 rfl).1
  have hsplit : reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ =
      (romQoI j Φ (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)) +
      (jTilde ρ (yHatStar μ, μ) - jTilde ρ (yTildeStar ρ μ, μ)) := by
    simp only [reducedQoI_apply, romQoI_apply, hΦy]
    ring
  have htri : |reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ| ≤
      |romQoI j Φ (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)| +
      |jTilde ρ (yTildeStar ρ μ, μ) - jTilde ρ (yHatStar μ, μ)| := by
    rw [hsplit, abs_sub_comm (jTilde ρ (yTildeStar ρ μ, μ))]
    exact abs_add_le _ _
  have hmul : c₂₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₂ * δ_rp := by
    dsimp only [c₂]
    calc
      c₂₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₂₀ * (max (Real.sqrt n) 1 * δ_rp) :=
        mul_le_mul_of_nonneg_left hrp_l2 (le_of_lt hc₂₀)
      _ = c₂₀ * max (Real.sqrt n) 1 * δ_rp := by ring
  linarith

/-- Corollary 1.2 (repaired sharp Euclidean $\ell_2$ form, `cor:qoi_grad_errbnd`):
when `uStar μ, lamStar μ ∈ Set.range Φ` and `ρ` satisfies the EQP primal-residual,
adjoint-residual, and gradient-reconstruction constraints on `Ξ ∋ μ`, there exist constants
$c_3', c_4' > 0$ independent of $\mu$ such that
$\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2 \le
  c_3' \delta_{\mathrm{rp}} + c_4' \delta_{\mathrm{ra}} + \sqrt{N_\mu}\,\delta_{\mathrm{ga}}$.
(The sharp $\sqrt{N_\mu}$ factor converts the $\ell_\infty$ constraint
$\mathcal{C}^{\mathrm{ga}}$ to the Euclidean $\ell_2$ norm; see
`cor_qoi_grad_errbnd_l2_unit_coeff_false` for the counterexample to coefficient $1$ when
$N_\mu \ge 2$.) -/
theorem cor_qoi_grad_errbnd_l2 {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y Z : Set (EuclideanSpace ℝ (Fin n))}
    {D Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hD_open : IsOpen D)
    (hunit_r : rTilde unitWeights = romResidual r Φ)
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_diff : ∀ μ ∈ D, DifferentiableAt ℝ uStar μ)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyHat_sol : ∀ μ ∈ D, romResidual r Φ (yHatStar μ, μ) = 0)
    (hlamHat_sol : ∀ μ ∈ D,
      adjointResidual (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ = 0)
    (hyTilde_diff : ∀ ρ ∈ Rcal, ∀ μ ∈ D, DifferentiableAt ℝ (yTildeStar ρ) μ)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hlamHat_mem : ∀ μ ∈ D, lamHatStar μ ∈ Z) :
    ∃ c₃' c₄' : ℝ, 0 < c₃' ∧ 0 < c₄' ∧
      ∀ {δ_rp δ_ra δ_ga : ℝ} {ρ : Fin Ne → ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)},
        μ ∈ D → μ ∈ Ξ → ρ ∈ Rcal →
        uStar μ ∈ Set.range Φ →
        lamStar μ ∈ Set.range Φ →
        ρ ∈ eqpPrimalResSet (romResidual r Φ) rTilde yHatStar Ξ δ_rp →
        ρ ∈ eqpAdjointResSet
          (adjointResidual (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ adjointResidual (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ra →
        ρ ∈ eqpGradSet
          (gradReconstruct (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ gradReconstruct (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ga →
        ‖gradient (reducedQoI j uStar) μ -
            gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ‖ ≤
          c₃' * δ_rp + c₄' * δ_ra + Real.sqrt Nμ * δ_ga := by
  have hyHat_mem : ∀ μ ∈ D, yHatStar μ ∈ Y := fun μ hμ ↦
    hEQP.hsol_mem unitWeights hunit_mem μ hμ (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμ)
  have hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y := fun ρ hρ μ hμ ↦
    hEQP.hsol_mem ρ hρ μ hμ (yTildeStar ρ μ) (hyTilde_sol ρ hρ μ hμ)
  obtain ⟨_, c₃₀, c₄₀, _, hc₃₀, hc₄₀, heqp⟩ :=
    eqp_diff_qoi_grad hEQP hZ_bdd hyTilde_mem hyTilde_sol hlamTilde_sol
  let c₃' : ℝ := c₃₀ * max (Real.sqrt n) 1
  let c₄' : ℝ := c₄₀ * max (Real.sqrt n) 1
  have hc₃' : 0 < c₃' := mul_pos hc₃₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hc₄' : 0 < c₄' := mul_pos hc₄₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₃', c₄', hc₃', hc₄', fun {δ_rp δ_ra δ_ga ρ μ} hμD hμΞ hρR hu_ran hlam_ran hρ_rp
      hρ_ra hρ_ga ↦ ?_⟩
  have hrom_uniq : ∀ y : EuclideanSpace ℝ (Fin n), romResidual r Φ (y, μ) = 0 → y = yHatStar μ := by
    intro y hy
    obtain ⟨y', _, huniq⟩ := hEQP.hsol_unique unitWeights hunit_mem μ hμD
    rw [huniq y (by rw [hunit_r]; exact hy),
      huniq (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμD)]
  obtain ⟨hΦy, _⟩ := rom_primal_exact_of_mem_range (huStar_sol μ hμD) hu_ran hrom_uniq
  have hjac_inv : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      e.toContinuousLinearMap = partDeriv₁ (romResidual r Φ) (yHatStar μ) μ := by
    obtain ⟨_, _, hDinv⟩ := hEQP.hD_inv
    obtain ⟨e, he, _⟩ :=
      hDinv unitWeights hunit_mem (yHatStar μ) (hyHat_mem μ hμD) (yHatStar μ) (hyHat_mem μ hμD)
        μ hμD
    rw [meanValueJacobian_self, hunit_r] at he
    exact ⟨e, he⟩
  have huStar_mem : uStar μ ∈ U := hHDM.hsol_mem () trivial μ hμD (uStar μ) (huStar_sol μ hμD)
  obtain ⟨hΦlam, _⟩ := rom_adjoint_exact_of_mem_range hΦy
    (hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD)
    (hHDM.hj_diff () trivial (uStar μ) huStar_mem μ hμD)
    (hlamStar_sol μ hμD) (hlamHat_sol μ hμD) hlam_ran hjac_inv
  have hgrad_hdm : gradient (reducedQoI j uStar) μ =
      gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ := by
    rw [gradient_reducedQoI_eq_gradReconstruct
      (hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD)
      (hHDM.hj_diff () trivial (uStar μ) huStar_mem μ hμD)
      (huStar_diff μ hμD)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦ huStar_sol μ' hμ')
      (hlamStar_sol μ hμD),
      gradReconstruct_rom_eq Φ (hΦy.symm ▸ hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD),
      hΦlam, hΦy]
  have hgrad_eqp : gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ =
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ :=
    gradient_reducedQoI_eq_gradReconstruct
      (hEQP.hr_diff ρ hρR (yTildeStar ρ μ) (hyTilde_mem ρ hρR μ hμD) μ hμD)
      (hEQP.hj_diff ρ hρR (yTildeStar ρ μ) (hyTilde_mem ρ hρR μ hμD) μ hμD)
      (hyTilde_diff ρ hρR μ hμD)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦ hyTilde_sol ρ hρR μ' hμ')
      (hlamTilde_sol ρ hρR μ hμD)
  rw [hgrad_hdm, hgrad_eqp]
  have hsplit : gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ =
      (gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ) +
      (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) := by
    abel
  have htri := (hsplit ▸ norm_add_le _ _ :
    ‖gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ‖ ≤ _)
  have h2 : ‖gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ‖ ≤
      c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ +
      c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ := by
    rw [norm_sub_rev]
    exact (heqp ρ hρR μ hμD (yHatStar μ) (hyHat_mem μ hμD) (lamHatStar μ) (hlamHat_mem μ hμD)).2
  have hrp_inf : linftyNorm (rTilde ρ (yHatStar μ, μ)) ≤ δ_rp := by
    rw [mem_eqpPrimalResSet_iff] at hρ_rp
    have h := hρ_rp μ hμΞ
    rw [hyHat_sol μ hμD, zero_sub, linftyNorm_neg] at h
    exact h
  have hra_inf : linftyNorm (adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) ≤
      δ_ra := by
    rw [mem_eqpAdjointResSet_iff] at hρ_ra
    have h := hρ_ra μ hμΞ
    rw [hlamHat_sol μ hμD, zero_sub, linftyNorm_neg] at h
    exact h
  have hga_inf : linftyNorm (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ)
      (yHatStar μ) μ - gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) ≤
      δ_ga :=
    (mem_eqpGradSet_iff.mp hρ_ga) μ hμΞ
  have hrp_l2 : ‖rTilde ρ (yHatStar μ, μ)‖ ≤ max (Real.sqrt n) 1 * δ_rp :=
    (norm_le_sqrt_mul_linftyNorm _).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (linftyNorm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hrp_inf (le_trans zero_le_one (le_max_right _ _))))
  have hra_l2 : ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      max (Real.sqrt n) 1 * δ_ra :=
    (norm_le_sqrt_mul_linftyNorm _).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (linftyNorm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hra_inf (le_trans zero_le_one (le_max_right _ _))))
  have hga_l2 : ‖gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      Real.sqrt Nμ * δ_ga :=
    (norm_le_sqrt_mul_linftyNorm _).trans (mul_le_mul_of_nonneg_left hga_inf (Real.sqrt_nonneg _))
  have hmul3 : c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₃' * δ_rp := by
    dsimp only [c₃']
    calc
      c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₃₀ * (max (Real.sqrt n) 1 * δ_rp) :=
        mul_le_mul_of_nonneg_left hrp_l2 (le_of_lt hc₃₀)
      _ = c₃₀ * max (Real.sqrt n) 1 * δ_rp := by ring
  have hmul4 : c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      c₄' * δ_ra := by
    dsimp only [c₄']
    calc
      c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
          c₄₀ * (max (Real.sqrt n) 1 * δ_ra) :=
        mul_le_mul_of_nonneg_left hra_l2 (le_of_lt hc₄₀)
      _ = c₄₀ * max (Real.sqrt n) 1 * δ_ra := by ring
  linarith

/-- Corollary 1.2 (exact $\ell_\infty$ form, `cor:qoi_grad_errbnd`): when the gradient error
is measured in the $\ell_\infty$ norm `linftyNorm`, the literal bound with unit coefficient
on $\delta_{\mathrm{ga}}$ holds without dimension factor. -/
theorem cor_qoi_grad_errbnd_linfty {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y Z : Set (EuclideanSpace ℝ (Fin n))}
    {D Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hD_open : IsOpen D)
    (hunit_r : rTilde unitWeights = romResidual r Φ)
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_diff : ∀ μ ∈ D, DifferentiableAt ℝ uStar μ)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyHat_sol : ∀ μ ∈ D, romResidual r Φ (yHatStar μ, μ) = 0)
    (hlamHat_sol : ∀ μ ∈ D,
      adjointResidual (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ = 0)
    (hyTilde_diff : ∀ ρ ∈ Rcal, ∀ μ ∈ D, DifferentiableAt ℝ (yTildeStar ρ) μ)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hlamHat_mem : ∀ μ ∈ D, lamHatStar μ ∈ Z) :
    ∃ c₃' c₄' : ℝ, 0 < c₃' ∧ 0 < c₄' ∧
      ∀ {δ_rp δ_ra δ_ga : ℝ} {ρ : Fin Ne → ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)},
        μ ∈ D → μ ∈ Ξ → ρ ∈ Rcal →
        uStar μ ∈ Set.range Φ →
        lamStar μ ∈ Set.range Φ →
        ρ ∈ eqpPrimalResSet (romResidual r Φ) rTilde yHatStar Ξ δ_rp →
        ρ ∈ eqpAdjointResSet
          (adjointResidual (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ adjointResidual (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ra →
        ρ ∈ eqpGradSet
          (gradReconstruct (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ gradReconstruct (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ga →
        linftyNorm (gradient (reducedQoI j uStar) μ -
            gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ) ≤
          c₃' * δ_rp + c₄' * δ_ra + δ_ga := by
  have hyHat_mem : ∀ μ ∈ D, yHatStar μ ∈ Y := fun μ hμ ↦
    hEQP.hsol_mem unitWeights hunit_mem μ hμ (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμ)
  have hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ D, yTildeStar ρ μ ∈ Y := fun ρ hρ μ hμ ↦
    hEQP.hsol_mem ρ hρ μ hμ (yTildeStar ρ μ) (hyTilde_sol ρ hρ μ hμ)
  obtain ⟨_, c₃₀, c₄₀, _, hc₃₀, hc₄₀, heqp⟩ :=
    eqp_diff_qoi_grad hEQP hZ_bdd hyTilde_mem hyTilde_sol hlamTilde_sol
  let c₃' : ℝ := c₃₀ * max (Real.sqrt n) 1
  let c₄' : ℝ := c₄₀ * max (Real.sqrt n) 1
  have hc₃' : 0 < c₃' := mul_pos hc₃₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hc₄' : 0 < c₄' := mul_pos hc₄₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₃', c₄', hc₃', hc₄', fun {δ_rp δ_ra δ_ga ρ μ} hμD hμΞ hρR hu_ran hlam_ran hρ_rp
      hρ_ra hρ_ga ↦ ?_⟩
  have hrom_uniq : ∀ y : EuclideanSpace ℝ (Fin n), romResidual r Φ (y, μ) = 0 → y = yHatStar μ := by
    intro y hy
    obtain ⟨y', _, huniq⟩ := hEQP.hsol_unique unitWeights hunit_mem μ hμD
    rw [huniq y (by rw [hunit_r]; exact hy),
      huniq (yHatStar μ) (by rw [hunit_r]; exact hyHat_sol μ hμD)]
  obtain ⟨hΦy, _⟩ := rom_primal_exact_of_mem_range (huStar_sol μ hμD) hu_ran hrom_uniq
  have hjac_inv : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      e.toContinuousLinearMap = partDeriv₁ (romResidual r Φ) (yHatStar μ) μ := by
    obtain ⟨_, _, hDinv⟩ := hEQP.hD_inv
    obtain ⟨e, he, _⟩ :=
      hDinv unitWeights hunit_mem (yHatStar μ) (hyHat_mem μ hμD) (yHatStar μ) (hyHat_mem μ hμD)
        μ hμD
    rw [meanValueJacobian_self, hunit_r] at he
    exact ⟨e, he⟩
  have huStar_mem : uStar μ ∈ U := hHDM.hsol_mem () trivial μ hμD (uStar μ) (huStar_sol μ hμD)
  obtain ⟨hΦlam, _⟩ := rom_adjoint_exact_of_mem_range hΦy
    (hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD)
    (hHDM.hj_diff () trivial (uStar μ) huStar_mem μ hμD)
    (hlamStar_sol μ hμD) (hlamHat_sol μ hμD) hlam_ran hjac_inv
  have hgrad_hdm : gradient (reducedQoI j uStar) μ =
      gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ := by
    rw [gradient_reducedQoI_eq_gradReconstruct
      (hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD)
      (hHDM.hj_diff () trivial (uStar μ) huStar_mem μ hμD)
      (huStar_diff μ hμD)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦ huStar_sol μ' hμ')
      (hlamStar_sol μ hμD),
      gradReconstruct_rom_eq Φ (hΦy.symm ▸ hHDM.hr_diff () trivial (uStar μ) huStar_mem μ hμD),
      hΦlam, hΦy]
  have hgrad_eqp : gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ =
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ :=
    gradient_reducedQoI_eq_gradReconstruct
      (hEQP.hr_diff ρ hρR (yTildeStar ρ μ) (hyTilde_mem ρ hρR μ hμD) μ hμD)
      (hEQP.hj_diff ρ hρR (yTildeStar ρ μ) (hyTilde_mem ρ hρR μ hμD) μ hμD)
      (hyTilde_diff ρ hρR μ hμD)
      (Filter.eventually_of_mem (hD_open.mem_nhds hμD) fun μ' hμ' ↦ hyTilde_sol ρ hρR μ' hμ')
      (hlamTilde_sol ρ hρR μ hμD)
  rw [hgrad_hdm, hgrad_eqp]
  have hsplit : gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ =
      (gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ) +
      (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
        gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) := by
    abel
  have htri := (hsplit ▸ linftyNorm_triangle _ _ :
    linftyNorm (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ) ≤ _)
  have h1 : linftyNorm (gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ -
      gradReconstruct (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ) ≤
      c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ +
      c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ := by
    rw [linftyNorm_sub_comm]
    exact (linftyNorm_le_norm _).trans
      (heqp ρ hρR μ hμD (yHatStar μ) (hyHat_mem μ hμD) (lamHatStar μ) (hlamHat_mem μ hμD)).2
  have hrp_inf : linftyNorm (rTilde ρ (yHatStar μ, μ)) ≤ δ_rp := by
    rw [mem_eqpPrimalResSet_iff] at hρ_rp
    have h := hρ_rp μ hμΞ
    rw [hyHat_sol μ hμD, zero_sub, linftyNorm_neg] at h
    exact h
  have hra_inf : linftyNorm (adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) ≤
      δ_ra := by
    rw [mem_eqpAdjointResSet_iff] at hρ_ra
    have h := hρ_ra μ hμΞ
    rw [hlamHat_sol μ hμD, zero_sub, linftyNorm_neg] at h
    exact h
  have hga_inf : linftyNorm (gradReconstruct (romResidual r Φ) (romQoI j Φ) (lamHatStar μ)
      (yHatStar μ) μ - gradReconstruct (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ) ≤
      δ_ga :=
    (mem_eqpGradSet_iff.mp hρ_ga) μ hμΞ
  have hrp_l2 : ‖rTilde ρ (yHatStar μ, μ)‖ ≤ max (Real.sqrt n) 1 * δ_rp :=
    (norm_le_sqrt_mul_linftyNorm _).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (linftyNorm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hrp_inf (le_trans zero_le_one (le_max_right _ _))))
  have hra_l2 : ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      max (Real.sqrt n) 1 * δ_ra :=
    (norm_le_sqrt_mul_linftyNorm _).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (linftyNorm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hra_inf (le_trans zero_le_one (le_max_right _ _))))
  have hmul3 : c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₃' * δ_rp := by
    dsimp only [c₃']
    calc
      c₃₀ * ‖rTilde ρ (yHatStar μ, μ)‖ ≤ c₃₀ * (max (Real.sqrt n) 1 * δ_rp) :=
        mul_le_mul_of_nonneg_left hrp_l2 (le_of_lt hc₃₀)
      _ = c₃₀ * max (Real.sqrt n) 1 * δ_rp := by ring
  have hmul4 : c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
      c₄' * δ_ra := by
    dsimp only [c₄']
    calc
      c₄₀ * ‖adjointResidual (rTilde ρ) (jTilde ρ) (lamHatStar μ) (yHatStar μ) μ‖ ≤
          c₄₀ * (max (Real.sqrt n) 1 * δ_ra) :=
        mul_le_mul_of_nonneg_left hra_l2 (le_of_lt hc₄₀)
      _ = c₄₀ * max (Real.sqrt n) 1 * δ_ra := by ring
  linarith

/-- Corollary 1.3 (`cor:both_errbnd`, Euclidean $\ell_2$ form): when `ρ` satisfies all four
EQP accuracy constraints (`rp`, `ra`, `ga`, `q`), both the QoI error bound and the repaired
Euclidean $\ell_2$ gradient error bound hold simultaneously. -/
theorem cor_both_errbnd_l2 {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y Z : Set (EuclideanSpace ℝ (Fin n))}
    {D Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hD_open : IsOpen D)
    (hunit_r : rTilde unitWeights = romResidual r Φ)
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_diff : ∀ μ ∈ D, DifferentiableAt ℝ uStar μ)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyHat_sol : ∀ μ ∈ D, romResidual r Φ (yHatStar μ, μ) = 0)
    (hlamHat_sol : ∀ μ ∈ D,
      adjointResidual (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ = 0)
    (hyTilde_diff : ∀ ρ ∈ Rcal, ∀ μ ∈ D, DifferentiableAt ℝ (yTildeStar ρ) μ)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hlamHat_mem : ∀ μ ∈ D, lamHatStar μ ∈ Z) :
    ∃ c₂ c₃' c₄' : ℝ, 0 < c₂ ∧ 0 < c₃' ∧ 0 < c₄' ∧
      ∀ {δ_rp δ_ra δ_ga δ_q : ℝ} {ρ : Fin Ne → ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)},
        μ ∈ D → μ ∈ Ξ → ρ ∈ Rcal →
        uStar μ ∈ Set.range Φ →
        lamStar μ ∈ Set.range Φ →
        ρ ∈ eqpPrimalResSet (romResidual r Φ) rTilde yHatStar Ξ δ_rp →
        ρ ∈ eqpAdjointResSet
          (adjointResidual (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ adjointResidual (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ra →
        ρ ∈ eqpGradSet
          (gradReconstruct (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ gradReconstruct (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ga →
        ρ ∈ eqpQoISet (romQoI j Φ) jTilde yHatStar Ξ δ_q →
        |reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ| ≤ c₂ * δ_rp + δ_q ∧
        ‖gradient (reducedQoI j uStar) μ -
            gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ‖ ≤
          c₃' * δ_rp + c₄' * δ_ra + Real.sqrt Nμ * δ_ga := by
  obtain ⟨c₂, hc₂, hqoi⟩ :=
    cor_qoi_errbnd hEQP hunit_r hunit_mem huStar_sol hyHat_sol hyTilde_sol hlamTilde_sol
  obtain ⟨c₃', c₄', hc₃', hc₄', hgrad⟩ :=
    cor_qoi_grad_errbnd_l2 hHDM hEQP hZ_bdd hD_open hunit_r hunit_mem huStar_diff
      huStar_sol hlamStar_sol hyHat_sol hlamHat_sol hyTilde_diff hyTilde_sol hlamTilde_sol
      hlamHat_mem
  exact ⟨c₂, c₃', c₄', hc₂, hc₃', hc₄', fun hμD hμΞ hρR hu hlam hrp hra hga hq ↦
    ⟨hqoi hμD hμΞ hρR hu hrp hq, hgrad hμD hμΞ hρR hu hlam hrp hra hga⟩⟩

/-- Corollary 1.3 (`cor:both_errbnd`, $\ell_\infty$ form): both the QoI error bound and the
exact $\ell_\infty$ gradient error bound hold simultaneously. -/
theorem cor_both_errbnd_linfty {Ne Nu Nμ n : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {j : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {U : Set (EuclideanSpace ℝ (Fin Nu))} {Y Z : Set (EuclideanSpace ℝ (Fin n))}
    {D Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {Rcal : Set (Fin Ne → ℝ)}
    {uStar lamStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nu)}
    {yHatStar lamHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {yTildeStar lamTildeStar : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    (hHDM : HDMAssumptions r j U D)
    (hEQP : EQPAssumptions rTilde jTilde Y D Rcal)
    (hZ_bdd : Bornology.IsBounded Z)
    (hD_open : IsOpen D)
    (hunit_r : rTilde unitWeights = romResidual r Φ)
    (hunit_mem : unitWeights ∈ Rcal)
    (huStar_diff : ∀ μ ∈ D, DifferentiableAt ℝ uStar μ)
    (huStar_sol : ∀ μ ∈ D, r (uStar μ, μ) = 0)
    (hlamStar_sol : ∀ μ ∈ D, adjointResidual r j (lamStar μ) (uStar μ) μ = 0)
    (hyHat_sol : ∀ μ ∈ D, romResidual r Φ (yHatStar μ, μ) = 0)
    (hlamHat_sol : ∀ μ ∈ D,
      adjointResidual (romResidual r Φ) (romQoI j Φ) (lamHatStar μ) (yHatStar μ) μ = 0)
    (hyTilde_diff : ∀ ρ ∈ Rcal, ∀ μ ∈ D, DifferentiableAt ℝ (yTildeStar ρ) μ)
    (hyTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D, rTilde ρ (yTildeStar ρ μ, μ) = 0)
    (hlamTilde_sol : ∀ ρ ∈ Rcal, ∀ μ ∈ D,
      adjointResidual (rTilde ρ) (jTilde ρ) (lamTildeStar ρ μ) (yTildeStar ρ μ) μ = 0)
    (hlamHat_mem : ∀ μ ∈ D, lamHatStar μ ∈ Z) :
    ∃ c₂ c₃' c₄' : ℝ, 0 < c₂ ∧ 0 < c₃' ∧ 0 < c₄' ∧
      ∀ {δ_rp δ_ra δ_ga δ_q : ℝ} {ρ : Fin Ne → ℝ} {μ : EuclideanSpace ℝ (Fin Nμ)},
        μ ∈ D → μ ∈ Ξ → ρ ∈ Rcal →
        uStar μ ∈ Set.range Φ →
        lamStar μ ∈ Set.range Φ →
        ρ ∈ eqpPrimalResSet (romResidual r Φ) rTilde yHatStar Ξ δ_rp →
        ρ ∈ eqpAdjointResSet
          (adjointResidual (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ adjointResidual (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ra →
        ρ ∈ eqpGradSet
          (gradReconstruct (romResidual r Φ) (romQoI j Φ))
          (fun ρ' ↦ gradReconstruct (rTilde ρ') (jTilde ρ')) lamHatStar yHatStar Ξ δ_ga →
        ρ ∈ eqpQoISet (romQoI j Φ) jTilde yHatStar Ξ δ_q →
        |reducedQoI j uStar μ - reducedQoI (jTilde ρ) (yTildeStar ρ) μ| ≤ c₂ * δ_rp + δ_q ∧
        linftyNorm (gradient (reducedQoI j uStar) μ -
            gradient (reducedQoI (jTilde ρ) (yTildeStar ρ)) μ) ≤
          c₃' * δ_rp + c₄' * δ_ra + δ_ga := by
  obtain ⟨c₂, hc₂, hqoi⟩ :=
    cor_qoi_errbnd hEQP hunit_r hunit_mem huStar_sol hyHat_sol hyTilde_sol hlamTilde_sol
  obtain ⟨c₃', c₄', hc₃', hc₄', hgrad⟩ :=
    cor_qoi_grad_errbnd_linfty hHDM hEQP hZ_bdd hD_open hunit_r hunit_mem huStar_diff huStar_sol
      hlamStar_sol hyHat_sol hlamHat_sol hyTilde_diff hyTilde_sol hlamTilde_sol hlamHat_mem
  exact ⟨c₂, c₃', c₄', hc₂, hc₃', hc₄', fun hμD hμΞ hρR hu hlam hrp hra hga hq ↦
    ⟨hqoi hμD hμΞ hρR hu hrp hq, hgrad hμD hμΞ hρR hu hlam hrp hra hga⟩⟩

/-! ## 4. Counterexample to Unit Coefficient on `δ_ga` in Euclidean $\ell_2$ Norm (`Nμ = 2`) -/

/-- Counterexample demonstrating that under the Euclidean $\ell_2$ norm on $\mathbb{R}^{N_\mu}$
with $N_\mu = 2$, the literal bound
$\|\nabla f(\mu) - \nabla \tilde f_\Phi(\mu; \rho)\|_2 \le
  c_3' \delta_{\mathrm{rp}} + c_4' \delta_{\mathrm{ra}} + \delta_{\mathrm{ga}}$
in Corollary 1.2 (`hyperreduction.tex:487-488`) fails even when all of Assumptions A.1–A.2,
exact basis inclusion, and EQP LP optimality hold: the sharp Euclidean coefficient on
$\delta_{\mathrm{ga}}$ is $\sqrt{N_\mu} = \sqrt{2} > 1$. -/
theorem cor_qoi_grad_errbnd_l2_unit_coeff_false :
    let rElem : ∀ _ : Fin 2,
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ p ↦ (1 / 2 : ℝ) • p.1
    let jElem : ∀ _ : Fin 2,
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ p ↦ (1 / 2 : ℝ) * (p.2 0 + p.2 1)
    let P : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ _
    let Φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.id ℝ _
    let r := hdmResidual rElem P P
    let j := hdmQoI jElem P
    let rTilde := eqpResidual rElem P P Φ
    let jTilde := eqpQoI jElem P Φ
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let Rcal : Set (Fin 2 → ℝ) := {ρ | (1 / 2 : ℝ) ≤ ρ 0 + ρ 1 ∧ ρ 0 + ρ 1 ≤ 4}
    let uStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ρ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let C := eqpPrimalResSet (romResidual r Φ) rTilde uStar {(0 : EuclideanSpace ℝ (Fin 2))} 0 ∩
      eqpAdjointResSet (adjointResidual (romResidual r Φ) (romQoI j Φ))
        (fun ρ ↦ adjointResidual (rTilde ρ) (jTilde ρ)) uStar uStar {(0 : EuclideanSpace ℝ (Fin 2))}
        0 ∩
      eqpGradSet (gradReconstruct (romResidual r Φ) (romQoI j Φ))
        (fun ρ ↦ gradReconstruct (rTilde ρ) (jTilde ρ)) uStar uStar {(0 : EuclideanSpace ℝ (Fin 2))}
        (1 / 2)
    HDMAssumptions r j U D ∧
    EQPAssumptions rTilde jTilde U D Rcal ∧
    unitWeights ∈ Rcal ∧
    C ⊆ Rcal ∧
    ρ₀ ∈ eqpNonnegSet ∩ C ∧
    ρ₀ ∈ Rcal ∧
    (∀ ρ ∈ eqpNonnegSet ∩ C, ∑ e : Fin 2, ρ₀ e ≤ ∑ e : Fin 2, ρ e) ∧
    ∀ c₃' c₄' : ℝ,
      ¬ (‖gradient (reducedQoI j uStar) 0 - gradient (reducedQoI (jTilde ρ₀) uStar) 0‖ ≤
        c₃' * 0 + c₄' * 0 + (1 / 2 : ℝ)) := by
  intro rElem jElem P Φ r j rTilde jTilde U D Rcal uStar ρ₀ C
  have hr_eq : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2), r p = p.1 := by
    intro ⟨u, μ⟩
    simp only [r, hdmResidual_apply, P, rElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    rw [← add_smul]
    norm_num
  have hj_eq : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2), j p = p.2 0 + p.2 1 := by
    intro ⟨u, μ⟩
    simp only [j, hdmQoI_apply, P, jElem, Fin.sum_univ_two]
    ring
  have hrTilde_eq : ∀ (ρ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)),
      rTilde ρ p = ((ρ 0 + ρ 1) / 2) • p.1 := by
    intro ρ ⟨y, μ⟩
    simp only [rTilde, eqpResidual_apply, P, Φ, rElem, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply, Fin.sum_univ_two, smul_smul]
    rw [← add_smul]
    congr 1
    ring
  have hjTilde_eq : ∀ (ρ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)),
      jTilde ρ p = ((ρ 0 + ρ 1) / 2) * (p.2 0 + p.2 1) := by
    intro ρ ⟨y, μ⟩
    simp only [jTilde, eqpQoI_apply, P, Φ, jElem, Fin.sum_univ_two]
    ring
  let gVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hinner_gVec : ∀ μ : EuclideanSpace ℝ (Fin 2), ⟪gVec, μ⟫_ℝ = μ 0 + μ 1 := by
    intro μ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [gVec, dotProduct, Fin.sum_univ_two]
  have hfderiv_rTilde : ∀ (ρ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (rTilde ρ)
        (((ρ 0 + ρ 1) / 2) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2))) p := by
    intro ρ p
    have hfun : rTilde ρ = fun q ↦ ((ρ 0 + ρ 1) / 2) • q.1 := funext (hrTilde_eq ρ)
    rw [hfun]
    exact hasFDerivAt_fst.const_smul ((ρ 0 + ρ 1) / 2)
  have hfderiv_jTilde : ∀ (ρ : Fin 2 → ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (jTilde ρ)
        (((ρ 0 + ρ 1) / 2) •
          ((innerSL ℝ gVec).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 2))))) p := by
    intro ρ p
    have hfun : jTilde ρ = fun q ↦ ((ρ 0 + ρ 1) / 2) * ⟪gVec, q.2⟫_ℝ := by
      ext q
      rw [hjTilde_eq, hinner_gVec]
    rw [hfun]
    exact (((innerSL ℝ gVec).hasFDerivAt.comp p hasFDerivAt_snd).const_mul ((ρ 0 + ρ 1) / 2))
  have hpd1_rTilde : ∀ (ρ : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (μ : EuclideanSpace ℝ (Fin 2)),
      partDeriv₁ (rTilde ρ) y μ = ((ρ 0 + ρ 1) / 2) • ContinuousLinearMap.id ℝ _ := by
    intro ρ y μ
    rw [partDeriv₁_def, (hfderiv_rTilde ρ (y, μ)).fderiv]
    ext v; simp
  have hpd2_rTilde : ∀ (ρ : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (μ : EuclideanSpace ℝ (Fin 2)),
      partDeriv₂ (rTilde ρ) y μ = 0 := by
    intro ρ y μ
    rw [partDeriv₂_def, (hfderiv_rTilde ρ (y, μ)).fderiv]
    ext w; simp
  have hpg1_jTilde : ∀ (ρ : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (μ : EuclideanSpace ℝ (Fin 2)),
      partGrad₁ (jTilde ρ) y μ = 0 := by
    intro ρ y μ
    have hfun : (fun y' ↦ jTilde ρ (y', μ)) = fun _ ↦ ((ρ 0 + ρ 1) / 2) * (μ 0 + μ 1) := by
      ext y'; exact hjTilde_eq ρ (y', μ)
    rw [partGrad₁_def, hfun]
    exact (hasGradientAt_const _ _).gradient
  have hpg2_jTilde : ∀ (ρ : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (μ : EuclideanSpace ℝ (Fin 2)),
      partGrad₂ (jTilde ρ) y μ = ((ρ 0 + ρ 1) / 2) • gVec := by
    intro ρ y μ
    have hfun : (fun μ' ↦ jTilde ρ (y, μ')) = fun μ' ↦ ⟪((ρ 0 + ρ 1) / 2) • gVec, μ'⟫_ℝ := by
      ext μ'
      rw [hjTilde_eq, real_inner_smul_left, hinner_gVec]
    rw [partGrad₂_def, hfun]
    have hg : HasGradientAt (fun μ' ↦ ⟪((ρ 0 + ρ 1) / 2) • gVec, μ'⟫_ℝ)
        (((ρ 0 + ρ 1) / 2) • gVec) μ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ (((ρ 0 + ρ 1) / 2) • gVec)).hasFDerivAt
    exact hg.gradient
  have hEQP : EQPAssumptions rTilde jTilde U D Rcal := by
    refine ⟨Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball, Metric.isBounded_ball,
      fun ρ _ y _ μ _ ↦ (hfderiv_rTilde ρ (y, μ)).differentiableAt,
      fun ρ _ μ _ ↦ ?_,
      fun ρ _ y _ μ _ ↦ (hfderiv_jTilde ρ (y, μ)).differentiableAt,
      ⟨0, le_rfl, fun ρ _ μ _ y₁ _ y₂ _ ↦ by rw [hjTilde_eq, hjTilde_eq, sub_self, abs_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ _ μ _ y₁ _ y₂ _ ↦ by
        rw [hpd1_rTilde, hpd1_rTilde, sub_self, norm_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ _ μ _ y₁ _ y₂ _ ↦ by
        rw [hpg1_jTilde, hpg1_jTilde, sub_self, norm_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ _ μ _ y₁ _ y₂ _ ↦ by
        rw [hpd2_rTilde, hpd2_rTilde, sub_self, norm_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ _ μ _ y₁ _ y₂ _ ↦ by
        rw [hpg2_jTilde, hpg2_jTilde, sub_self, norm_zero]; simp⟩,
      ⟨0, le_rfl, fun ρ _ y _ μ _ ↦ by rw [hpd2_rTilde, norm_zero]⟩,
      ⟨4, by norm_num, fun ρ hρ y₁ _ y₂ _ μ _ ↦ ?_⟩,
      fun ρ hρ μ _ ↦ ?_,
      fun ρ hρ μ _ y hy ↦ ?_⟩
    · have hconst : (fun y ↦ partDeriv₁ (rTilde ρ) y μ) =
          fun _ ↦ ((ρ 0 + ρ 1) / 2) • ContinuousLinearMap.id ℝ _ :=
        funext fun y ↦ hpd1_rTilde ρ y μ
      rw [hconst]
      exact continuousOn_const
    · have hcpos : 0 < (ρ 0 + ρ 1) / 2 := by linarith [hρ.1]
      have hne : (ρ 0 + ρ 1) / 2 ≠ 0 := ne_of_gt hcpos
      let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) _ hne
          continuous_toFun := continuous_const.smul continuous_id
          continuous_invFun := continuous_const.smul continuous_id }
      refine ⟨e, ?_, ?_⟩
      · rw [meanValueJacobian_def]
        have hconst : (fun t : ℝ ↦ partDeriv₁ (rTilde ρ) (y₂ + t • (y₁ - y₂)) μ) =
            fun _ ↦ ((ρ 0 + ρ 1) / 2) • ContinuousLinearMap.id ℝ _ :=
          funext fun t ↦ hpd1_rTilde ρ _ μ
        rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
        ext v i
        rfl
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
        have hinv : e.symm.toContinuousLinearMap v = ((ρ 0 + ρ 1) / 2)⁻¹ • v := rfl
        rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
        have hle : ((ρ 0 + ρ 1) / 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ hcpos (by norm_num)]
          linarith [hρ.1]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg v)
    · refine ⟨0, by dsimp only; rw [hrTilde_eq, smul_zero], fun y hy ↦ ?_⟩
      dsimp only at hy
      rw [hrTilde_eq] at hy
      dsimp only at hy
      have hne : (ρ 0 + ρ 1) / 2 ≠ 0 := by linarith [hρ.1]
      exact (smul_eq_zero.mp hy).resolve_left hne
    · rw [hrTilde_eq] at hy
      dsimp only at hy
      have hne : (ρ 0 + ρ 1) / 2 ≠ 0 := by linarith [hρ.1]
      rw [(smul_eq_zero.mp hy).resolve_left hne]
      simp [U]
  have hunit_mem : unitWeights ∈ Rcal := by
    simp [Rcal, unitWeights_apply]
    norm_num
  have hr_unit : r = rTilde unitWeights := by
    ext p i
    rw [hr_eq, hrTilde_eq]
    simp [unitWeights_apply]
  have hj_unit : j = jTilde unitWeights := by
    ext p
    rw [hj_eq, hjTilde_eq]
    simp [unitWeights_apply]
  have hHDM : HDMAssumptions r j U D := by
    rw [hdmAssumptions_def, hr_unit, hj_unit]
    exact ⟨hEQP.hU_open, hEQP.hU_conv, hEQP.hU_bdd, hEQP.hD_bdd,
      fun _ _ ↦ hEQP.hr_diff unitWeights hunit_mem,
      fun _ _ ↦ hEQP.hr_jac_cont unitWeights hunit_mem,
      fun _ _ ↦ hEQP.hj_diff unitWeights hunit_mem,
      let ⟨L, hL0, hL⟩ := hEQP.hj_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := hEQP.hru_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := hEQP.hju_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := hEQP.hrμ_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨L, hL0, hL⟩ := hEQP.hjμ_lip; ⟨L, hL0, fun _ _ ↦ hL unitWeights hunit_mem⟩,
      let ⟨M, hM0, hM⟩ := hEQP.hrμ_bdd; ⟨M, hM0, fun _ _ ↦ hM unitWeights hunit_mem⟩,
      let ⟨M, hM0, hM⟩ := hEQP.hD_inv; ⟨M, hM0, fun _ _ ↦ hM unitWeights hunit_mem⟩,
      fun _ _ ↦ hEQP.hsol_unique unitWeights hunit_mem,
      fun _ _ ↦ hEQP.hsol_mem unitWeights hunit_mem⟩
  have hrom_r : romResidual r Φ = rTilde unitWeights := by
    ext p i
    rw [romResidual_apply, hr_unit]
    simp [Φ, ContinuousLinearMap.adjoint_id]
  have hrom_j : romQoI j Φ = jTilde unitWeights := by
    ext p
    rw [romQoI_apply, hj_unit]
    simp [Φ]
  have hgradRec_eq : ∀ (ρ : Fin 2 → ℝ),
      gradReconstruct (rTilde ρ) (jTilde ρ) 0 0 0 = ((ρ 0 + ρ 1) / 2) • gVec := by
    intro ρ
    rw [gradReconstruct_def, hpg2_jTilde, hpd2_rTilde]
    simp
  have hadjRes_eq : ∀ (ρ : Fin 2 → ℝ),
      adjointResidual (rTilde ρ) (jTilde ρ) 0 0 0 = 0 := by
    intro ρ
    rw [adjointResidual_def, hpg1_jTilde]
    simp
  have hρ₀_mem_C : ρ₀ ∈ C := by
    refine ⟨⟨mem_eqpPrimalResSet_iff.mpr ?_, mem_eqpAdjointResSet_iff.mpr ?_⟩,
      mem_eqpGradSet_iff.mpr ?_⟩
    · intro μ hμ
      rw [Set.mem_singleton_iff.mp hμ, hrom_r]
      simp [uStar, hrTilde_eq]
    · intro μ hμ
      rw [Set.mem_singleton_iff.mp hμ, hrom_r, hrom_j]
      simp [uStar, hadjRes_eq]
    · intro μ hμ
      rw [Set.mem_singleton_iff.mp hμ, hrom_r, hrom_j]
      simp only [uStar, hgradRec_eq, unitWeights_apply]
      rw [← sub_smul, linftyNorm_smul]
      have hg_inf : linftyNorm gVec = 1 := by
        refine le_antisymm ?_ ?_
        · rw [linftyNorm_le_iff zero_le_one]
          intro i; simp [gVec]
        · simpa [gVec] using abs_apply_le_linftyNorm gVec 0
      rw [hg_inf]
      norm_num [ρ₀]
  have hρ₀_R : ρ₀ ∈ Rcal := by
    simp [Rcal, ρ₀]
    norm_num
  have hρ₀_opt : ∀ ρ ∈ eqpNonnegSet ∩ C, ∑ e : Fin 2, ρ₀ e ≤ ∑ e : Fin 2, ρ e := by
    intro ρ hρ
    have hga := (mem_eqpGradSet_iff.mp hρ.2.2) 0 rfl
    rw [hrom_r, hrom_j] at hga
    simp only [uStar, hgradRec_eq, unitWeights_apply] at hga
    rw [← sub_smul] at hga
    have h0 := abs_apply_le_linftyNorm (((1 + 1) / 2 - (ρ 0 + ρ 1) / 2) • gVec) 0
    have hle : |(1 + 1) / 2 - (ρ 0 + ρ 1) / 2| ≤ 1 / 2 := by
      have hcoord : (((1 + 1) / 2 - (ρ 0 + ρ 1) / 2) • gVec) 0 =
          (1 + 1) / 2 - (ρ 0 + ρ 1) / 2 := by
        simp [gVec]
      rw [hcoord] at h0
      exact h0.trans hga
    have hlow : (1 : ℝ) ≤ ρ 0 + ρ 1 := by
      have := (abs_le.mp hle).2
      linarith
    simp [Fin.sum_univ_two, ρ₀]
    linarith
  have hgrad_diff :
      ‖gradient (reducedQoI j uStar) 0 - gradient (reducedQoI (jTilde ρ₀) uStar) 0‖ =
      Real.sqrt 2 / 2 := by
    have h1 : gradient (reducedQoI j uStar) 0 = gVec := by
      have hfun : reducedQoI j uStar = fun μ' ↦ ⟪gVec, μ'⟫_ℝ := by
        ext μ'; rw [reducedQoI_apply, hj_eq, hinner_gVec]
      rw [hfun]
      have hg : HasGradientAt (fun μ' ↦ ⟪gVec, μ'⟫_ℝ) gVec 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (innerSL ℝ gVec).hasFDerivAt
      exact hg.gradient
    have h2 : gradient (reducedQoI (jTilde ρ₀) uStar) 0 = (1 / 2 : ℝ) • gVec := by
      have hfun : reducedQoI (jTilde ρ₀) uStar = fun μ' ↦ ⟪(1 / 2 : ℝ) • gVec, μ'⟫_ℝ := by
        ext μ'; rw [reducedQoI_apply, hjTilde_eq, real_inner_smul_left, hinner_gVec]
        norm_num [ρ₀]
      rw [hfun]
      have hg : HasGradientAt (fun μ' ↦ ⟪(1 / 2 : ℝ) • gVec, μ'⟫_ℝ) ((1 / 2 : ℝ) • gVec) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (innerSL ℝ ((1 / 2 : ℝ) • gVec)).hasFDerivAt
      exact hg.gradient
    rw [h1, h2]
    have hsub : gVec - (1 / 2 : ℝ) • gVec = (1 / 2 : ℝ) • gVec := by
      ext i; simp; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnorm_g : ‖gVec‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [gVec]
    rw [hnorm_g]
    ring
  have hC_sub : C ⊆ Rcal := by
    intro ρ hρ
    have hga := (mem_eqpGradSet_iff.mp hρ.2) 0 rfl
    rw [hrom_r, hrom_j] at hga
    simp only [uStar, hgradRec_eq, unitWeights_apply] at hga
    rw [← sub_smul] at hga
    have h0 := abs_apply_le_linftyNorm (((1 + 1) / 2 - (ρ 0 + ρ 1) / 2) • gVec) 0
    have hle : |(1 + 1) / 2 - (ρ 0 + ρ 1) / 2| ≤ 1 / 2 := by
      have hcoord : (((1 + 1) / 2 - (ρ 0 + ρ 1) / 2) • gVec) 0 =
          (1 + 1) / 2 - (ρ 0 + ρ 1) / 2 := by
        simp [gVec]
      rw [hcoord] at h0
      exact h0.trans hga
    have habs := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩
  refine ⟨hHDM, hEQP, hunit_mem, hC_sub,
    ⟨mem_eqpNonnegSet_iff.mpr fun _ ↦ by norm_num [ρ₀], hρ₀_mem_C⟩, hρ₀_R, hρ₀_opt, ?_⟩
  intro c₃' c₄' hle
  rw [hgrad_diff, mul_zero, mul_zero, zero_add, zero_add] at hle
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  linarith

end Papers.arxiv_2206_09942
