module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v2), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.SVECirculation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# SVE Momentum Map Separation and Thermal Potential Vorticity (TPV) Dynamics

Formalizes Section 2.5 (`Thermal potential vorticity dynamics with SVE on a free surface`,
`\eqref{Q-def-SVE}`--`\eqref{psi-def}`, lines 878–970) of Holm–Hu–Street (`arXiv:2202.04446v2`).

## Main declarations

* `Papers.arxiv_2202_04446.sveGamma`, `Papers.arxiv_2202_04446.sveN_froude_eq_sveGamma`:
  SVE wave-current coupling parameter $\Gamma = \frac{\sigma^2}{4 Fr^2}$ (`\eqref{Q-def-SVE}`).
* `Papers.arxiv_2202_04446.sve_momentumMap_split`: separation of the fluid and wave parts of
  the SVE momentum `1`-form (`\eqref{momap-SVE}`).
* `Papers.arxiv_2202_04446.sveWaveTpv`, `Papers.arxiv_2202_04446.sveTotalTpv`,
  `Papers.arxiv_2202_04446.areaFormCoeff_extDeriv_sveMomentum_eq`: SVE TPV decomposition
  $Q = Q_F + Q_W$ (`\eqref{PV-def-SVE}`).
* `Papers.arxiv_2202_04446.sveWaveTpv_advection`,
  `Papers.arxiv_2202_04446.sve_tpv_twoForm_split`,
  `Papers.arxiv_2202_04446.SatisfiesSveTpvSystem`,
  `Papers.arxiv_2202_04446.satisfiesSveTpvSystem_of_sveVariations`: full SVE TPV system
  `\eqref{Q-PV-SVE-split}` and `\eqref{Q-PV-SVE-eqn}`.
* `Papers.arxiv_2202_04446.rho_pos_along_lagrangianFlow`,
  `Papers.arxiv_2202_04446.jacobian2D_ne_zero_iff_linearIndependent_gradient`,
  `Papers.arxiv_2202_04446.sve_jacobian_amplitude_rho_const_along_flow`,
  `Papers.arxiv_2202_04446.sve_nonAligned_gradients_preserved_along_flow`: Remark 2.4
  (`L871–873`) and `\eqref{psi-def}` preservation of positive $\rho$ and non-aligned
  gradients / $d|a|^2 \wedge d\rho$ along Lagrangian flow lines.

## Source correspondence

* Section 2.5 (`\eqref{Q-def-SVE}`--`\eqref{psi-def}`, lines 878–970) of
  `main.tex` (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: SVE Coupling Parameter, Momentum Separation, and TPV Decomposition -/

/-- SVE wave-current coupling parameter $\Gamma = \frac{\sigma^2}{4 Fr^2}$
(`\eqref{Q-def-SVE}`, `\eqref{Q-PV-SVE-eqn}`). -/
def sveGamma (P : ComParams) : ℝ := P.sigma ^ 2 / (4 * P.froude ^ 2)

lemma sveGamma_def (P : ComParams) : sveGamma P = P.sigma ^ 2 / (4 * P.froude ^ 2) := (rfl)

@[simp, grind =] lemma sveGamma_apply (P : ComParams) :
    sveGamma P = P.sigma ^ 2 / (4 * P.froude ^ 2) := (rfl)

/-- Specialization of $\mathcal{N}$ at $\varepsilon = Fr$: $\mathcal{N} = \Gamma |a|^2$
(`\eqref{Q-def-SVE}`). -/
theorem sveN_froude_eq_sveGamma (P : ComParams) (aSq : ℝ → PlanarVec → ℝ)
    (t : ℝ) (r : PlanarVec) :
    sveN P aSq P.froude t r = sveGamma P * aSq t r := by
  simp

/-- SVE wave potential vorticity $Q_W = \Gamma J(\sqrt{\rho \rho_{\mathrm{ref}}}, |a|^2)$
(`\eqref{PV-def-SVE}`, `\eqref{Q-PV-SVE-eqn}`). -/
def sveWaveTpv (P : ComParams) (ρ aSq : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  sveGamma P * jacobian2D (fun y ↦ Real.sqrt (ρ y * P.rhoRef)) aSq r

lemma sveWaveTpv_def (P : ComParams) (ρ aSq : PlanarVec → ℝ) :
    sveWaveTpv P ρ aSq =
      fun r ↦ sveGamma P * jacobian2D (fun y ↦ Real.sqrt (ρ y * P.rhoRef)) aSq r := (rfl)

@[simp, grind =] lemma sveWaveTpv_apply (P : ComParams) (ρ aSq : PlanarVec → ℝ)
    (r : PlanarVec) :
    sveWaveTpv P ρ aSq r = sveGamma P * jacobian2D (fun y ↦ Real.sqrt (ρ y * P.rhoRef)) aSq r :=
  (rfl)

/-- Antisymmetry rewrite $Q_W = -\Gamma J(|a|^2, \sqrt{\rho\rho_{\mathrm{ref}}})$
(`\eqref{PV-def-SVE}`). -/
theorem sveWaveTpv_eq_neg_swap (P : ComParams) (ρ aSq : PlanarVec → ℝ) (r : PlanarVec) :
    sveWaveTpv P ρ aSq r = -sveGamma P * jacobian2D aSq (fun y ↦ Real.sqrt (ρ y * P.rhoRef)) r := by
  rw [sveWaveTpv_apply, jacobian2D_swap]; ring

/-- Total SVE thermal potential vorticity $Q = Q_F + Q_W$ (`\eqref{PV-def-SVE}`). -/
def sveTotalTpv (P : ComParams) (ρ ψ aSq : PlanarVec → ℝ) (r : PlanarVec) : ℝ :=
  fluidTpv ρ ψ r + sveWaveTpv P ρ aSq r

lemma sveTotalTpv_def (P : ComParams) (ρ ψ aSq : PlanarVec → ℝ) :
    sveTotalTpv P ρ ψ aSq = fun r ↦ fluidTpv ρ ψ r + sveWaveTpv P ρ aSq r := (rfl)

@[simp, grind =] lemma sveTotalTpv_apply (P : ComParams) (ρ ψ aSq : PlanarVec → ℝ)
    (r : PlanarVec) :
    sveTotalTpv P ρ ψ aSq r = fluidTpv ρ ψ r + sveWaveTpv P ρ aSq r := (rfl)

/-- Separation of the fluid and wave parts of the SVE momentum `1`-form (`\eqref{momap-SVE}`):
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(\rho \hat{\mathbf{v}}\cdot d\mathbf{r}) =
-dp + \frac{\rho}{2} d(|\hat{\mathbf{v}}|^2)$ and
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(|a|^2 d\sqrt{\rho\rho_{\mathrm{ref}}}) = 0$. -/
theorem sve_momentumMap_split {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I)
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ ρ s y • sharpOneForm (v s) y) t r =
        -spatialDiff (p t) r + (ρ t r / 2) • spatialDiff (fun y ↦ ‖v t y‖ ^ 2) r ∧
      eulerianFormDeriv v (fun s y ↦
        aSq s y • spatialDiff (fun z ↦ Real.sqrt (ρ s z * P.rhoRef)) y) t r = 0 := by
  have htI : t ∈ I := interior_subset ht
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv, hvar⟩
  have ha := (satisfiesAdvectionLaws_iff.mp hadv) t htI r
  have hv_cur := hvar t htI r
  have hρ_pos := hv_cur.1
  have hsh_t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t :=
    differentiableAt_sharpOneForm_time hv_cur.2.2.2.2.2.2.1
  have hsh_r : DifferentiableAt ℝ (sharpOneForm (v t)) r :=
    differentiableAt_sharpOneForm ha.1
  have hfluid : eulerianFormDeriv v (fun s y ↦ ρ s y • sharpOneForm (v s) y) t r =
      -spatialDiff (p t) r + (ρ t r / 2) • spatialDiff (fun y ↦ ‖v t y‖ ^ 2) r := by
    rw [eulerianFormDeriv_smul ha.2.2.2.2.1 ha.2.2.1 hsh_t hsh_r, ha.2.2.2.2.2.2.2.2, zero_smul,
      zero_add, sve_current_eulerPoincare hsve ht hρ_reg]
    have hv_r : DifferentiableAt ℝ (v t) r := ha.1
    have hnorm_d : DifferentiableAt ℝ (fun y ↦ ‖v t y‖ ^ 2) r := by
      have hinner : (fun y ↦ ‖v t y‖ ^ 2) = fun y ↦ ⟪v t y, v t y⟫_ℝ := by
        ext y; rw [real_inner_self_eq_norm_sq]
      rw [hinner]; exact hv_r.inner ℝ hv_r
    rw [spatialDiff_const_mul (1 / 2 : ℝ) hnorm_d]
    ext ξ
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hρ_pos]
  have hwave : eulerianFormDeriv v (fun s y ↦
      aSq s y • spatialDiff (fun z ↦ Real.sqrt (ρ s z * P.rhoRef)) y) t r = 0 := by
    let g : ℝ → PlanarVec → ℝ := fun s z ↦ Real.sqrt (ρ s z * P.rhoRef)
    have hg_cd : ContDiffAt ℝ 2 (Function.uncurry g) (t, r) :=
      (hρ_reg.mul contDiffAt_const).sqrt (ne_of_gt (mul_pos hρ_pos P.hrhoRef))
    have hamp := sve_amplitude_advection (r := r) hsve ht
    rw [eulerianFormDeriv_smul_spatialDiff hv_cur.2.2.2.2.2.2.2.1
        (hv_cur.2.2.1.differentiableAt (by norm_num)) hg_cd ha.1,
      hamp, zero_smul, zero_add]
    have hmg : materialDeriv v g t = 0 := funext fun y ↦
      materialDeriv_sqrt_mul_const_eq_zero (hvar t htI y).1 P.hrhoRef
        ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.1
        ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.1
        ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.2.2.2.2
    rw [hmg]; ext ξ; simp [spatialDiff_apply]
  exact ⟨hfluid, hwave⟩

/-- Exact TPV decomposition (`\eqref{PV-def-SVE}`):
$d(\rho(\nabla^\perp\psi\cdot d\mathbf{r} + \Gamma|a|^2 d\sqrt{\rho_{\mathrm{ref}}/\rho})) =
(Q_F + Q_W)\,d^2r$. -/
theorem areaFormCoeff_extDeriv_sveMomentum_eq (P : ComParams) {ρ ψ aSq : PlanarVec → ℝ}
    {r : PlanarVec} (hρ_pos : 0 < ρ r) (hρ : ContDiffAt ℝ 2 ρ r)
    (hψ : ContDiffAt ℝ 3 ψ r) (haSq : DifferentiableAt ℝ aSq r) :
    areaFormCoeff (extDeriv (fun y ↦
      ρ y • sharpOneForm (perpGrad2D ψ) y +
        (sveGamma P * ρ y * aSq y) • spatialDiff (fun z ↦ Real.sqrt (P.rhoRef / ρ z)) y)) r =
      fluidTpv ρ ψ r + sveWaveTpv P ρ aSq r := by
  have hmom_ev : ∀ᶠ y in 𝓝 r,
      (ρ y • sharpOneForm (perpGrad2D ψ) y +
        (sveGamma P * ρ y * aSq y) • spatialDiff (fun z ↦ Real.sqrt (P.rhoRef / ρ z)) y) =
      sharpOneForm (fun z ↦ ρ z • perpGrad2D ψ z) y +
        (-(sveGamma P * aSq y)) • spatialDiff (fun z ↦ Real.sqrt (ρ z * P.rhoRef)) y := by
    filter_upwards [(hρ.continuousAt).eventually (isOpen_Ioi.mem_nhds hρ_pos),
      (hρ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)]
      with y hy_pos hy_diff
    ext ξ
    have hdiv_d : HasFDerivAt (fun z ↦ P.rhoRef / ρ z)
        (-(P.rhoRef / ρ y ^ 2) • fderiv ℝ ρ y) y := by
      have h1 : HasFDerivAt (fun z ↦ (ρ z)⁻¹) (-(ρ y ^ 2)⁻¹ • fderiv ℝ ρ y) y :=
        (hasDerivAt_inv (ne_of_gt hy_pos)).comp_hasFDerivAt y hy_diff.hasFDerivAt
      have h2 := h1.const_mul P.rhoRef
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [div_eq_mul_inv]) |>.congr_fderiv ?_
      ext w; simp [smul_eq_mul]; ring
    have hsqrt_div_at : HasFDerivAt (fun z ↦ Real.sqrt (P.rhoRef / ρ z))
        ((1 / (2 * Real.sqrt (P.rhoRef / ρ y))) • (-(P.rhoRef / ρ y ^ 2) • fderiv ℝ ρ y)) y :=
      (Real.hasDerivAt_sqrt (ne_of_gt (div_pos P.hrhoRef hy_pos))).comp_hasFDerivAt y hdiv_d
    have hsqrt_mul_at : HasFDerivAt (fun z ↦ Real.sqrt (ρ z * P.rhoRef))
        ((1 / (2 * Real.sqrt (ρ y * P.rhoRef))) • (P.rhoRef • fderiv ℝ ρ y)) y := by
      refine (Real.hasDerivAt_sqrt (ne_of_gt (mul_pos hy_pos P.hrhoRef))).comp_hasFDerivAt y
        ((hy_diff.hasFDerivAt.mul_const P.rhoRef).congr_fderiv ?_)
      ext w; simp [smul_eq_mul]
    have hsqrt_div : fderiv ℝ (fun z ↦ Real.sqrt (P.rhoRef / ρ z)) y (ξ 0) =
        (1 / (2 * Real.sqrt (P.rhoRef / ρ y))) * (-(P.rhoRef / ρ y ^ 2)) *
          fderiv ℝ ρ y (ξ 0) := by
      rw [hsqrt_div_at.fderiv]; simp [smul_eq_mul]; ring
    have hsqrt_mul : fderiv ℝ (fun z ↦ Real.sqrt (ρ z * P.rhoRef)) y (ξ 0) =
        (1 / (2 * Real.sqrt (ρ y * P.rhoRef))) * P.rhoRef * fderiv ℝ ρ y (ξ 0) := by
      rw [hsqrt_mul_at.fderiv]; simp [smul_eq_mul]; ring
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, sharpOneForm_apply, real_inner_smul_left, spatialDiff_apply,
      hsqrt_div, hsqrt_mul]
    have hsq := sqrt_div_eq_sqrt_mul_div hy_pos P.hrhoRef
    have hsq2_ne : Real.sqrt (ρ y * P.rhoRef) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hy_pos P.hrhoRef))
    rw [hsq]; field_simp [ne_of_gt hy_pos, hsq2_ne]
  have hψ2 : ContDiffAt ℝ 2 ψ r := hψ.of_le (by norm_num)
  have hperp_diff : DifferentiableAt ℝ (perpGrad2D ψ) r := differentiableAt_perpGrad2D hψ2
  have hρ_diff := hρ.differentiableAt (by norm_num)
  have hsh_diff : DifferentiableAt ℝ (sharpOneForm (fun z ↦ ρ z • perpGrad2D ψ z)) r :=
    differentiableAt_sharpOneForm (hρ_diff.smul hperp_diff)
  have hsq_cont : ContDiffAt ℝ 2 (fun z ↦ Real.sqrt (ρ z * P.rhoRef)) r :=
    (hρ.mul contDiffAt_const).sqrt (ne_of_gt (mul_pos hρ_pos P.hrhoRef))
  have hw_diff : DifferentiableAt ℝ
      (fun y ↦ (-(sveGamma P * aSq y)) • spatialDiff (fun z ↦ Real.sqrt (ρ z * P.rhoRef)) y)
      r := (haSq.const_mul _).neg.smul (differentiableAt_spatialDiff hsq_cont)
  rw [areaFormCoeff_extDeriv_congr_nhds hmom_ev, areaFormCoeff_extDeriv_add hsh_diff hw_diff,
    areaFormCoeff_extDeriv_sharpOneForm (hρ_diff.fun_smul hperp_diff),
    ← divRhoGrad_eq_scalarCurl2D_smul_perpGrad2D hρ_diff hψ2, fluidTpv_apply,
    areaFormCoeff_extDeriv_smul_spatialDiff ((haSq.const_mul _).fun_neg) hsq_cont,
    jacobian2D_neg_left, jacobian2D_const_mul_left _ haSq, jacobian2D_swap, sveWaveTpv_apply]
  ring

/-! ### Section 2: SVE Thermal Potential Vorticity PDE System (`\eqref{Q-PV-SVE-eqn}`) -/

/-- Full SVE thermal potential vorticity (TPV) system (`\eqref{Q-PV-SVE-eqn}`). -/
def SatisfiesSveTpvSystem (P : ComParams) (ψ ρ aSq θ qF qW : ℝ → PlanarVec → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ r : PlanarVec,
    0 < ρ t r ∧ qF t r = fluidTpv (ρ t) (ψ t) r ∧ qW t r = sveWaveTpv P (ρ t) (aSq t) r ∧
    partialTime qF t r + jacobian2D (ψ t) (qF t) r =
      jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r ∧
    partialTime qW t r + jacobian2D (ψ t) (qW t) r = 0 ∧
    partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 ∧
    partialTime aSq t r + jacobian2D (ψ t) (aSq t) r = 0 ∧
    partialTime θ t r + jacobian2D (ψ t) (θ t) r = Real.sqrt (ρ t r * P.rhoRef) / ρ t r

theorem satisfiesSveTpvSystem_iff {P : ComParams} {ψ ρ aSq θ qF qW : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} :
    SatisfiesSveTpvSystem P ψ ρ aSq θ qF qW I ↔
      ∀ t ∈ I, ∀ r : PlanarVec,
        0 < ρ t r ∧ qF t r = fluidTpv (ρ t) (ψ t) r ∧ qW t r = sveWaveTpv P (ρ t) (aSq t) r ∧
        partialTime qF t r + jacobian2D (ψ t) (qF t) r =
          jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r ∧
        partialTime qW t r + jacobian2D (ψ t) (qW t) r = 0 ∧
        partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 ∧
        partialTime aSq t r + jacobian2D (ψ t) (aSq t) r = 0 ∧
        partialTime θ t r + jacobian2D (ψ t) (θ t) r = Real.sqrt (ρ t r * P.rhoRef) / ρ t r :=
  Iff.rfl

/-- Wave potential vorticity advection (`\eqref{Q-PV-SVE-split}`, `\eqref{Q-PV-SVE-eqn}`):
$\partial_t Q_W + J(\psi, Q_W) = 0$. -/
theorem sveWaveTpv_advection {P : ComParams} {ψ aSq θ D ρ p : ℝ → PlanarVec → ℝ}
    {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P (fun s ↦ perpGrad2D (ψ s)) aSq θ D ρ p ε I)
    (ht : t ∈ interior I)
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r))
    (haSq_reg : ContDiffAt ℝ 2 (Function.uncurry aSq) (t, r)) :
    partialTime (fun s y ↦ sveWaveTpv P (ρ s) (aSq s) y) t r +
      jacobian2D (ψ t) (fun y ↦ sveWaveTpv P (ρ t) (aSq t) y) r = 0 := by
  have htI : t ∈ I := interior_subset ht
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv, hvar⟩
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t htI r with ⟨hv_r, _, _, _, _, _, hdiv, _, _⟩
  let g : ℝ → PlanarVec → ℝ := fun s y ↦ Real.sqrt (ρ s y * P.rhoRef)
  have hg_cd : ContDiffAt ℝ 2 (Function.uncurry g) (t, r) :=
    (hρ_reg.mul contDiffAt_const).sqrt (ne_of_gt (mul_pos (hvar t htI r).1 P.hrhoRef))
  have hJ := materialDeriv_jacobian2D_eq (v := fun s ↦ perpGrad2D (ψ s)) hg_cd haSq_reg hv_r
  have hmg : materialDeriv (fun s ↦ perpGrad2D (ψ s)) g t = fun _ ↦ 0 := funext fun y ↦
    materialDeriv_sqrt_mul_const_eq_zero (hvar t htI y).1 P.hrhoRef
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.1
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.1
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.2.2.2.2
  have hma : materialDeriv (fun s ↦ perpGrad2D (ψ s)) aSq t = fun _ ↦ 0 := funext fun _ ↦
    sve_amplitude_advection hsve ht
  rw [hdiv, zero_mul, add_zero, hmg, hma, jacobian2D_const_left, jacobian2D_const_right,
    add_zero] at hJ
  have hd_s : ∀ {u : ℝ → PlanarVec → ℝ}, ContDiffAt ℝ 2 (Function.uncurry u) (t, r) → ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ partialSpace i (u s) r) t := fun {u} hu i ↦ by
    let ev : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ PlanarVec ℝ (fun _ ↦ planarBasis i)
    have heq : (fun s ↦ partialSpace i (u s) r) = ev ∘ fun s ↦ spatialDiff (u s) r := by
      funext s; simp [ev, partialSpace_apply, spatialDiff_apply, planarBasis_def]
    rw [heq]; exact ev.differentiableAt.comp t (deriv_fderiv_comm_of_contDiffAt hu).1
  have hd_y : ∀ {u : PlanarVec → ℝ}, ContDiffAt ℝ 2 u r → ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ partialSpace i u y) r := fun {u} hu i ↦ by
    let ev := ContinuousLinearMap.apply ℝ ℝ (planarBasis i)
    have heq : (fun y ↦ partialSpace i u y) = ev ∘ fderiv ℝ u := by
      funext y; simp [partialSpace_apply, planarBasis_def, ev]
    rw [heq]
    exact ev.differentiableAt.comp r
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hjt : DifferentiableAt ℝ (fun s ↦ jacobian2D (g s) (aSq s) r) t := by
    have hfun : (fun s ↦ jacobian2D (g s) (aSq s) r) = fun s ↦
        partialSpace 0 (g s) r * partialSpace 1 (aSq s) r -
          partialSpace 1 (g s) r * partialSpace 0 (aSq s) r := by
      ext s; exact jacobian2D_eq_partials (g s) (aSq s) r
    rw [hfun]
    exact ((hd_s hg_cd 0).mul (hd_s haSq_reg 1)).sub ((hd_s hg_cd 1).mul (hd_s haSq_reg 0))
  have hjr : DifferentiableAt ℝ (fun y ↦ jacobian2D (g t) (aSq t) y) r := by
    have hfun : (fun y ↦ jacobian2D (g t) (aSq t) y) = fun y ↦
        partialSpace 0 (g t) y * partialSpace 1 (aSq t) y -
          partialSpace 1 (g t) y * partialSpace 0 (aSq t) y := by
      ext y; exact jacobian2D_eq_partials (g t) (aSq t) y
    rw [hfun]
    exact ((hd_y (contDiffAt_slice hg_cd) 0).mul (hd_y (contDiffAt_slice haSq_reg) 1)).sub
      ((hd_y (contDiffAt_slice hg_cd) 1).mul (hd_y (contDiffAt_slice haSq_reg) 0))
  have hm_const : materialDeriv (fun s ↦ perpGrad2D (ψ s))
      (fun s y ↦ sveGamma P * jacobian2D (g s) (aSq s) y) t r = 0 := by
    rw [materialDeriv_const_mul (sveGamma P) hjt hjr, hJ, mul_zero]
  have heq_w : (fun s y ↦ sveWaveTpv P (ρ s) (aSq s) y) =
      fun s y ↦ sveGamma P * jacobian2D (g s) (aSq s) y := rfl
  rw [← materialDeriv_perpGrad2D_eq, heq_w]
  exact hm_const

/-- Equivalence of the variational SVE system (`SatisfiesSveVariations`) with
`SatisfiesSveTpvSystem` (`\eqref{Q-PV-SVE-eqn}`) when $\hat{\mathbf{v}} = \nabla^\perp \psi$. -/
theorem satisfiesSveTpvSystem_of_sveVariations {P : ComParams}
    {ψ ρ aSq θ D p qF qW : ℝ → PlanarVec → ℝ} {ε : ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hsve : SatisfiesSveVariations P (fun s ↦ perpGrad2D (ψ s)) aSq θ D ρ p ε I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (haSq_reg : ContDiffOn ℝ 2 (Function.uncurry aSq) (I ×ˢ univ))
    (hp_reg : ∀ t ∈ I, ContDiff ℝ 2 (p t))
    (hqF : ∀ t ∈ I, ∀ r, qF t r = fluidTpv (ρ t) (ψ t) r)
    (hqW : ∀ t ∈ I, ∀ r, qW t r = sveWaveTpv P (ρ t) (aSq t) r) :
    SatisfiesSveTpvSystem P ψ ρ aSq θ qF qW I := by
  intro t ht r
  have ht_int : t ∈ interior I := hI.interior_eq.symm ▸ ht
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have htr : (t, r) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ r⟩
  have hρ_at := hρ_reg.contDiffAt (hU.mem_nhds htr)
  have haSq_at := haSq_reg.contDiffAt (hU.mem_nhds htr)
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv_laws, hvar⟩
  have hadv := satisfiesAdvectionLaws_iff.mp hadv_laws
  have hρ_pos := (hvar t ht r).1
  have hamp := sve_amplitude_advection (r := r) hsve ht_int
  have hqw_adv' := sveWaveTpv_advection hsve ht_int hρ_at haSq_at
  have hqw_adv : partialTime qW t r + jacobian2D (ψ t) (qW t) r = 0 := by
    have htq : (fun s ↦ sveWaveTpv P (ρ s) (aSq s) r) =ᶠ[𝓝 t] fun s ↦ qW s r :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hqW s hs r).symm
    have hptq : partialTime (fun s y ↦ sveWaveTpv P (ρ s) (aSq s) y) t r = partialTime qW t r := by
      simp only [partialTime_apply]; exact htq.deriv_eq
    have hqWt : (fun y ↦ sveWaveTpv P (ρ t) (aSq t) y) = qW t :=
      funext fun y ↦ (hqW t ht y).symm
    rwa [hptq, hqWt] at hqw_adv'
  have hρ_adv : partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 := by
    rw [← materialDeriv_perpGrad2D_eq]; exact (hadv t ht r).2.2.2.2.2.2.2.2
  have ha_adv : partialTime aSq t r + jacobian2D (ψ t) (aSq t) r = 0 := by
    rw [← materialDeriv_perpGrad2D_eq]; exact hamp
  have hθ_eq : partialTime θ t r + jacobian2D (ψ t) (θ t) r =
      Real.sqrt (ρ t r * P.rhoRef) / ρ t r := by
    rw [← materialDeriv_perpGrad2D_eq, (hvar t ht r).2.2.2.2.2.2.2.2.2.2.1,
      sqrt_div_eq_sqrt_mul_div hρ_pos P.hrhoRef]
  have hqF_eq : partialTime qF t r + jacobian2D (ψ t) (qF t) r =
      jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
    let v : ℝ → PlanarVec → PlanarVec := fun s ↦ perpGrad2D (ψ s)
    let η : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
      fun s y ↦ ρ s y • sharpOneForm (v s) y
    have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ) := by
      let Lrot : (PlanarVec →L[ℝ] ℝ) →L[ℝ] PlanarVec :=
        EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.comp
          (InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap
      have hfun : Function.uncurry v = fun q ↦ Lrot (fderiv ℝ (ψ q.1) q.2) := by
        ext q i; simp [v, Function.uncurry, Lrot, perpGrad2D_def, gradient]
      rw [hfun]
      exact Lrot.contDiff.contDiffOn.comp (contDiffOn_spatial_fderiv hI hψ_reg) (mapsTo_univ _ _)
    let shL : PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        (innerSL ℝ)
    have hsh_cd : ContDiffOn ℝ 2
        (Function.uncurry (fun s y ↦ sharpOneForm (v s) y)) (I ×ˢ univ) := by
      have heq : Function.uncurry (fun s y ↦ sharpOneForm (v s) y) =
          fun q ↦ shL (Function.uncurry v q) := by
        ext q ξ; simp [shL, Function.uncurry, sharpOneForm_apply]
      rw [heq]
      exact (shL.contDiff (n := 2)).comp_contDiffOn hv_cd
    have hη_cd : ContDiffOn ℝ 2 (Function.uncurry η) (I ×ˢ univ) := hρ_reg.smul hsh_cd
    have hLHS := areaFormCoeff_extDeriv_eulerianFormDeriv
      (hψ_reg.contDiffAt (hU.mem_nhds htr))
      (hη_cd.contDiffAt (hU.mem_nhds htr))
    have harea_eq : ∀ s ∈ I, ∀ y : PlanarVec, areaFormCoeff (extDeriv (η s)) y = qF s y :=
      fun s hs y ↦ by
        have hsy : (s, y) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨hs, mem_univ y⟩
        have hψs : ContDiffAt ℝ 2 (ψ s) y :=
          (contDiffAt_slice (hψ_reg.contDiffAt (hU.mem_nhds hsy))).of_le (by norm_num)
        have heq_f : η s = sharpOneForm (fun z ↦ ρ s z • v s z) := by
          ext z ξ; simp [η, sharpOneForm_apply, real_inner_smul_left]
        rw [heq_f, areaFormCoeff_extDeriv_sharpOneForm ((hadv s hs y).2.2.1.fun_smul
            (hadv s hs y).1),
          ← divRhoGrad_eq_scalarCurl2D_smul_perpGrad2D (hadv s hs y).2.2.1 hψs,
          ← fluidTpv_apply, hqF s hs y]
    have hRHS_eq : partialTime (fun s y ↦ areaFormCoeff (extDeriv (η s)) y) t r +
          jacobian2D (ψ t) (areaFormCoeff (extDeriv (η t))) r =
        partialTime qF t r + jacobian2D (ψ t) (qF t) r := by
      simp only [partialTime_apply]
      have hdt : (fun s ↦ areaFormCoeff (extDeriv (η s)) r) =ᶠ[𝓝 t] fun s ↦ qF s r :=
        Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ harea_eq s hs r
      rw [hdt.deriv_eq,
        show areaFormCoeff (extDeriv (η t)) = qF t from funext (harea_eq t ht)]
    have hcur_eq : eulerianFormDeriv v η t =ᶠ[𝓝 r] fun y ↦
        -(spatialDiff (p t) y) +
          ρ t y • spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) y := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hty : (t, y) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ y⟩
      have hcur := sve_current_eulerPoincare (r := y) hsve ht_int
        (hρ_reg.contDiffAt (hU.mem_nhds hty))
      have hkin : (fun z ↦ (1 / 2 : ℝ) * ‖v t z‖ ^ 2) =
          fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2 := by
        ext z; simp [v, perpGrad2D_def]
      rw [show η = fun s z ↦ ρ s z • sharpOneForm (v s) z from rfl,
        eulerianFormDeriv_smul (hadv t ht y).2.2.2.2.1 (hadv t ht y).2.2.1
          (differentiableAt_sharpOneForm_time (hvar t ht y).2.2.2.2.2.2.1)
          (differentiableAt_sharpOneForm (hadv t ht y).1),
        (hadv t ht y).2.2.2.2.2.2.2.2, zero_smul, zero_add, hcur, hkin]
      ext ξ
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt (hvar t ht y).1]
    let k : PlanarVec → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2
    have hk_cd : ContDiffAt ℝ 2 k r := by
      have hgrad : ContDiffAt ℝ 2 (gradient (ψ t)) r :=
        contDiffAt_gradient (m := 2) (contDiffAt_slice (hψ_reg.contDiffAt (hU.mem_nhds htr)))
      have hinner : k = fun z ↦ (1 / 2 : ℝ) * ⟪gradient (ψ t) z, gradient (ψ t) z⟫_ℝ := by
        ext z; simp only [k, real_inner_self_eq_norm_sq]
      rw [hinner]; exact contDiffAt_const.mul (hgrad.inner ℝ hgrad)
    have hp_cd : ContDiffAt ℝ 2 (p t) r := (hp_reg t ht).contDiffAt
    have hRHS : areaFormCoeff (extDeriv (eulerianFormDeriv v η t)) r = jacobian2D (ρ t) k r := by
      rw [areaFormCoeff_extDeriv_congr_nhds hcur_eq,
        areaFormCoeff_extDeriv_add (differentiableAt_spatialDiff hp_cd).fun_neg
          ((hadv t ht r).2.2.1.fun_smul (differentiableAt_spatialDiff hk_cd)),
        show areaFormCoeff (extDeriv (fun y ↦ -spatialDiff (p t) y)) r = 0 from by
          have hneg : (fun y ↦ -spatialDiff (p t) y) = spatialDiff (fun z ↦ -p t z) := by
            funext y; rw [spatialDiff_neg]
          rw [hneg, areaFormCoeff_extDeriv_spatialDiff_eq_zero hp_cd.neg],
        zero_add, areaFormCoeff_extDeriv_smul_spatialDiff (hadv t ht r).2.2.1 hk_cd]
    rw [← hRHS_eq, ← hLHS, hRHS]
  exact ⟨hρ_pos, hqF t ht r, hqW t ht r, hqF_eq, hqw_adv, hρ_adv, ha_adv, hθ_eq⟩

/-- Two-form split (`\eqref{Q-PV-SVE-split}`):
$(\partial_t + J(\psi, \cdot)) Q_F = \frac{1}{2} (d\rho \wedge d|\hat{\mathbf{v}}|^2)(e_0, e_1)
= \frac{1}{2} J(\rho, |\nabla\psi|^2)$ and $(\partial_t + J(\psi, \cdot)) Q_W = 0$. -/
theorem sve_tpv_twoForm_split {P : ComParams}
    {ψ ρ aSq θ D p qF qW : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hsve : SatisfiesSveVariations P (fun s ↦ perpGrad2D (ψ s)) aSq θ D ρ p ε I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (haSq_reg : ContDiffOn ℝ 2 (Function.uncurry aSq) (I ×ˢ univ))
    (hp_reg : ∀ s ∈ I, ContDiff ℝ 2 (p s))
    (hqF : ∀ s ∈ I, ∀ y, qF s y = fluidTpv (ρ s) (ψ s) y)
    (hqW : ∀ s ∈ I, ∀ y, qW s y = sveWaveTpv P (ρ s) (aSq s) y) :
    partialTime qF t r + jacobian2D (ψ t) (qF t) r =
        (1 / 2 : ℝ) * areaFormCoeff (fun y ↦ wedge (spatialDiff (ρ t) y)
          (spatialDiff (fun z ↦ ‖perpGrad2D (ψ t) z‖ ^ 2) y)) r ∧
      partialTime qW t r + jacobian2D (ψ t) (qW t) r = 0 := by
  have hsys := satisfiesSveTpvSystem_of_sveVariations hI hsve hψ_reg hρ_reg haSq_reg hp_reg hqF hqW
    t ht r
  have hnorm : (fun z ↦ ‖perpGrad2D (ψ t) z‖ ^ 2) = fun z ↦ ‖gradient (ψ t) z‖ ^ 2 := by
    ext z; simp [perpGrad2D_def]
  have hψt_cd : ContDiffAt ℝ 2 (ψ t) r :=
    (contDiffOn_slice ht hψ_reg).contDiffAt.of_le (by norm_num)
  have hgrad_d : DifferentiableAt ℝ (gradient (ψ t)) r := differentiableAt_gradient hψt_cd
  have hk_d : DifferentiableAt ℝ (fun z ↦ ‖gradient (ψ t) z‖ ^ 2) r := by
    have hinner : (fun z ↦ ‖gradient (ψ t) z‖ ^ 2) =
        fun z ↦ ⟪gradient (ψ t) z, gradient (ψ t) z⟫_ℝ := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [hinner]; exact hgrad_d.inner ℝ hgrad_d
  refine ⟨?_, hsys.2.2.2.2.1⟩
  rw [hsys.2.2.2.1, hnorm, areaFormCoeff_wedge_spatialDiff, ← jacobian2D_const_mul_right _ hk_d]

/-- Initial strict positivity of buoyancy $\rho(0, \cdot)$ is preserved along Lagrangian flow lines
(`L579`, `L964`), keeping the weighted elliptic operator $\nabla \cdot (\rho \nabla)$ coercive. -/
theorem rho_pos_along_lagrangianFlow {v φ : ℝ → PlanarVec → PlanarVec} {D ρ : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec} (ht : 0 ≤ t) (huIcc : Icc 0 t ⊆ I)
    (hadv : SatisfiesAdvectionLaws v D ρ I) (hflow : IsLagrangianFlow φ v I)
    (hρ_joint : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry ρ) (s, φ s r₀))
    (hρ₀ : 0 < ρ 0 (φ 0 r₀)) :
    0 < ρ t (φ t r₀) := by
  have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt (fun u ↦ ρ u (φ u r₀)) 0 s := fun s hs ↦ by
    have hds := (hρ_joint s hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk ((isLagrangianFlow_iff.mp hflow) s (huIcc hs) r₀).1)
    have hsp : fderiv ℝ (Function.uncurry ρ) (s, φ s r₀) (1, v s (φ s r₀)) =
        materialDeriv v ρ s (φ s r₀) := by
      have hdt : partialTime ρ s (φ s r₀) = fderiv ℝ (Function.uncurry ρ) (s, φ s r₀) (1, 0) :=
        partialTime_of_diffAt (G := Function.uncurry ρ) (hρ_joint s hs)
      have hdx : ⟪v s (φ s r₀), gradient (ρ s) (φ s r₀)⟫_ℝ =
          fderiv ℝ (Function.uncurry ρ) (s, φ s r₀) (0, v s (φ s r₀)) := by
        have hsd := spatialDiff_of_diffAt (G := Function.uncurry ρ) (hρ_joint s hs) (v s (φ s r₀))
        change spatialDiff (ρ s) (φ s r₀) (fun _ ↦ v s (φ s r₀)) = _ at hsd
        rw [real_inner_comm, inner_gradient_left, ← spatialDiff_apply_const, hsd]
      have hsum : ((1 : ℝ), v s (φ s r₀)) = ((1 : ℝ), (0 : PlanarVec)) +
          ((0 : ℝ), v s (φ s r₀)) := by ext <;> simp
      rw [hsum, map_add, materialDeriv_apply, hdt, hdx]
    change HasDerivAt (Function.uncurry ρ ∘ fun u ↦ (u, φ u r₀))
      (fderiv ℝ (Function.uncurry ρ) (s, φ s r₀) (1, v s (φ s r₀))) s at hds
    rwa [hsp, ((satisfiesAdvectionLaws_iff.mp hadv) s (huIcc hs) (φ s r₀)).2.2.2.2.2.2.2.2]
      at hds
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  rwa [hconst]

/-- A planar Jacobian $J(f, g)(r)$ is nonzero if and only if the gradients $\nabla f(r)$ and
$\nabla g(r)$ are linearly independent over $\mathbb{R}$ (not aligned). -/
theorem jacobian2D_ne_zero_iff_linearIndependent_gradient (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f g r ≠ 0 ↔ LinearIndependent ℝ ![gradient f r, gradient g r] := by
  have hjac : jacobian2D f g r =
      gradient f r 0 * gradient g r 1 - gradient f r 1 * gradient g r 0 := by
    rw [jacobian2D_eq_partials, gradient_coord, gradient_coord, gradient_coord, gradient_coord]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hne c hc i
    have h0 : c 0 * gradient f r 0 + c 1 * gradient g r 0 = 0 := by
      have hi := congrArg (fun v : PlanarVec ↦ v 0) hc
      simpa [Fin.sum_univ_two, mul_comm, PiLp.zero_apply] using hi
    have h1 : c 0 * gradient f r 1 + c 1 * gradient g r 1 = 0 := by
      have hi := congrArg (fun v : PlanarVec ↦ v 1) hc
      simpa [Fin.sum_univ_two, mul_comm, PiLp.zero_apply] using hi
    have hc0 : c 0 * jacobian2D f g r = 0 := by
      rw [hjac]; linear_combination gradient g r 1 * h0 - gradient g r 0 * h1
    have hc1 : c 1 * jacobian2D f g r = 0 := by
      rw [hjac]; linear_combination gradient f r 0 * h1 - gradient f r 1 * h0
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hne
    · exact (mul_eq_zero.mp hc1).resolve_right hne
  · intro hlin hj
    rw [hjac] at hj
    by_cases hf : gradient f r 0 = 0 ∧ gradient f r 1 = 0
    · let c : Fin 2 → ℝ := ![1, 0]
      have hsum : ∑ i, c i • ![gradient f r, gradient g r] i = 0 := by
        apply planarVec_ext <;> simp [c, Fin.sum_univ_two, hf.1, hf.2, PiLp.zero_apply]
      have h10 : (1 : ℝ) = 0 := hlin c hsum 0
      exact one_ne_zero h10
    · let c : Fin 2 → ℝ := ![-gradient g r 0, gradient f r 0]
      by_cases hc0 : gradient f r 0 = 0 ∧ gradient g r 0 = 0
      · let d : Fin 2 → ℝ := ![-gradient g r 1, gradient f r 1]
        have hsum : ∑ i, d i • ![gradient f r, gradient g r] i = 0 := by
          apply planarVec_ext
          · simp [d, Fin.sum_univ_two, hc0.1, hc0.2, PiLp.zero_apply]
          · simp only [d, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
            ring
        have h1 : gradient f r 1 = 0 := by simpa [d] using hlin d hsum 1
        exact hf ⟨hc0.1, h1⟩
      · have hsum : ∑ i, c i • ![gradient f r, gradient g r] i = 0 := by
          apply planarVec_ext
          · simp only [c, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
            ring
          · simp only [c, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
            linarith
        have h1 : gradient f r 0 = 0 := by simpa [c] using hlin c hsum 1
        have h2 : gradient g r 0 = 0 := by
          have := hlin c hsum 0
          simp only [c, Matrix.cons_val_zero, neg_eq_zero] at this
          exact this
        exact hc0 ⟨h1, h2⟩

/-- Remark 2.4: the Jacobian $J(|a|^2, \rho)$ is conserved pointwise along
Lagrangian flow lines $\phi_t(r_0)$. -/
theorem sve_jacobian_amplitude_rho_const_along_flow {P : ComParams}
    {v φ : ℝ → PlanarVec → PlanarVec} {aSq θ D ρ p : ℝ → PlanarVec → ℝ}
    {ε t : ℝ} {r₀ : PlanarVec} {I : Set ℝ} (hI : IsOpen I) (ht : 0 ≤ t) (huIcc : Icc 0 t ⊆ I)
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (hflow : IsLagrangianFlow φ v I)
    (haSq_reg : ContDiffOn ℝ 3 (Function.uncurry aSq) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 3 (Function.uncurry ρ) (I ×ˢ univ)) :
    jacobian2D (aSq t) (ρ t) (φ t r₀) = jacobian2D (aSq 0) (ρ 0) (φ 0 r₀) := by
  let J : ℝ → PlanarVec → ℝ := fun s y ↦ jacobian2D (aSq s) (ρ s) y
  let Φ : ℝ × PlanarVec → ℝ := Function.uncurry J
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have hdiff : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ Φ (s, φ s r₀) := fun s hs ↦ by
    have hsp : (s, φ s r₀) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨huIcc hs, mem_univ _⟩
    have hp_eq : Φ =ᶠ[𝓝 (s, φ s r₀)] fun q : ℝ × PlanarVec ↦
        fderiv ℝ (aSq q.1) q.2 (planarBasis 0) * fderiv ℝ (ρ q.1) q.2 (planarBasis 1) -
          fderiv ℝ (aSq q.1) q.2 (planarBasis 1) * fderiv ℝ (ρ q.1) q.2 (planarBasis 0) :=
      Filter.Eventually.of_forall fun q ↦ by
        simp [Φ, J, Function.uncurry, jacobian2D_eq_partials, planarBasis_def]
    have hfd_a : ContDiffAt ℝ 1 (fun q : ℝ × PlanarVec ↦ fderiv ℝ (aSq q.1) q.2) (s, φ s r₀) :=
      ((contDiffOn_spatial_fderiv hI (m := 2) (haSq_reg.of_le (by norm_num))).of_le
        one_le_two).contDiffAt (hU.mem_nhds hsp)
    have hfd_r : ContDiffAt ℝ 1 (fun q : ℝ × PlanarVec ↦ fderiv ℝ (ρ q.1) q.2) (s, φ s r₀) :=
      ((contDiffOn_spatial_fderiv hI (m := 2) (hρ_reg.of_le (by norm_num))).of_le
        one_le_two).contDiffAt (hU.mem_nhds hsp)
    have hda (i : Fin 2) : DifferentiableAt ℝ (fun q : ℝ × PlanarVec ↦
        fderiv ℝ (aSq q.1) q.2 (planarBasis i)) (s, φ s r₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).contDiff.contDiffAt.comp _
        hfd_a).differentiableAt one_ne_zero
    have hdr (i : Fin 2) : DifferentiableAt ℝ (fun q : ℝ × PlanarVec ↦
        fderiv ℝ (ρ q.1) q.2 (planarBasis i)) (s, φ s r₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).contDiff.contDiffAt.comp _
        hfd_r).differentiableAt one_ne_zero
    exact (((hda 0).fun_mul (hdr 1)).sub ((hda 1).fun_mul (hdr 0))).congr_of_eventuallyEq hp_eq
  have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt (fun u ↦ J u (φ u r₀)) 0 s := fun s hs ↦ by
    have hsI : s ∈ I := huIcc hs
    have hs_int : s ∈ interior I := hI.interior_eq.symm ▸ hsI
    have hds := (hdiff s hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk ((isLagrangianFlow_iff.mp hflow) s hsI r₀).1)
    have hsp : fderiv ℝ Φ (s, φ s r₀) (1, v s (φ s r₀)) = materialDeriv v J s (φ s r₀) := by
      have hdt : partialTime J s (φ s r₀) = fderiv ℝ Φ (s, φ s r₀) (1, 0) :=
        partialTime_of_diffAt (G := Φ) (hdiff s hs)
      have hdx : ⟪v s (φ s r₀), gradient (J s) (φ s r₀)⟫_ℝ =
          fderiv ℝ Φ (s, φ s r₀) (0, v s (φ s r₀)) := by
        have hsd := spatialDiff_of_diffAt (G := Φ) (hdiff s hs) (v s (φ s r₀))
        change spatialDiff (J s) (φ s r₀) (fun _ ↦ v s (φ s r₀)) = _ at hsd
        rw [real_inner_comm, inner_gradient_left, ← spatialDiff_apply_const, hsd]
      have hsum : ((1 : ℝ), v s (φ s r₀)) = ((1 : ℝ), (0 : PlanarVec)) +
          ((0 : ℝ), v s (φ s r₀)) := by ext <;> simp
      rw [hsum, map_add, materialDeriv_apply, hdt, hdx]
    have hsp_pt : (s, φ s r₀) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨hsI, mem_univ _⟩
    have hadv_J : materialDeriv v J s (φ s r₀) = 0 := sve_jacobian_amplitude_rho_advection hsve
      hs_int ((haSq_reg.contDiffAt (hU.mem_nhds hsp_pt)).of_le (by norm_num))
      ((hρ_reg.contDiffAt (hU.mem_nhds hsp_pt)).of_le (by norm_num))
    change HasDerivAt (Φ ∘ fun u ↦ (u, φ u r₀))
      (fderiv ℝ Φ (s, φ s r₀) (1, v s (φ s r₀))) s at hds
    rwa [hsp, hadv_J] at hds
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  exact hconst

/-- Remark 2.4: if the gradients $\nabla |a|^2$ and $\nabla \rho$ are not
aligned initially along $\phi_0(r_0)$, then they remain linearly independent and the area 2-form
$d|a|^2 \wedge d\rho$ remains non-degenerate along $\phi_t(r_0)$. -/
theorem sve_nonAligned_gradients_preserved_along_flow {P : ComParams}
    {v φ : ℝ → PlanarVec → PlanarVec} {aSq θ D ρ p : ℝ → PlanarVec → ℝ}
    {ε t : ℝ} {r₀ : PlanarVec} {I : Set ℝ} (hI : IsOpen I) (ht : 0 ≤ t) (huIcc : Icc 0 t ⊆ I)
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (hflow : IsLagrangianFlow φ v I)
    (haSq_reg : ContDiffOn ℝ 3 (Function.uncurry aSq) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 3 (Function.uncurry ρ) (I ×ˢ univ))
    (hnonAligned : LinearIndependent ℝ ![gradient (aSq 0) (φ 0 r₀), gradient (ρ 0) (φ 0 r₀)]) :
    LinearIndependent ℝ ![gradient (aSq t) (φ t r₀), gradient (ρ t) (φ t r₀)] ∧
      areaFormCoeff (fun y ↦ wedge (spatialDiff (aSq t) y) (spatialDiff (ρ t) y)) (φ t r₀) ≠
        0 := by
  have hJ0 : jacobian2D (aSq 0) (ρ 0) (φ 0 r₀) ≠ 0 :=
    (jacobian2D_ne_zero_iff_linearIndependent_gradient (aSq 0) (ρ 0) (φ 0 r₀)).mpr hnonAligned
  have hJt : jacobian2D (aSq t) (ρ t) (φ t r₀) ≠ 0 := by
    rw [sve_jacobian_amplitude_rho_const_along_flow hI ht huIcc hsve hflow haSq_reg hρ_reg]
    exact hJ0
  refine ⟨(jacobian2D_ne_zero_iff_linearIndependent_gradient (aSq t) (ρ t) (φ t r₀)).mp hJt, ?_⟩
  rw [areaFormCoeff_wedge_spatialDiff]
  exact hJt

end Papers.arxiv_2202_04446
