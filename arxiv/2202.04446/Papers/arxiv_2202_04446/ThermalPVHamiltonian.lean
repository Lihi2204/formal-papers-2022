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

public import Papers.arxiv_2202_04446.EulerianFormCalculus

import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.Gradient

/-!
# Thermal Potential Vorticity (TPV) Dynamics and Momentum Separation

Formalizes the non-Hamiltonian portion of Section 2.3
(`\eqref{momap-wcifs}`--`\eqref{PV-sys-Bdyn}`, lines 537–611) of Holm–Hu–Street
(`arXiv:2202.04446v2`): the sign discrepancy between `\eqref{var-derivs}`
(`SatisfiesComVariations`) and `\eqref{PV-sys-Bdyn}`, separation of the fluid and wave momentum
`1`-forms (`\eqref{eq:momap-dyn wcifs}`), TPV `2`-form decomposition (`\eqref{Q-PV-def}`),
`2`-form dynamics (`\eqref{QFW-dyn}`), decoupling under constant buoyancy (line 577), the full
TPV PDE system (`\eqref{PV-sys-Bdyn}`), and an explicit smooth non-vacuity witness. The
Hamiltonian block-diagonal Poisson formulation and Casimir functions (Theorems 3–4, lines
613–678) are formalized in `Papers.arxiv_2202_04446.HamiltonianCasimir`.

## Main declarations

* `Papers.arxiv_2202_04446.comVariations_not_implies_tpvSystem_counterexample`: smooth
  spatially homogeneous counterexample proving that the `-` sign printed in `\eqref{var-derivs}`
  cannot yield `\eqref{PV-sys-Bdyn}`.
* `Papers.arxiv_2202_04446.waveMomentum_convectedDeriv`,
  `Papers.arxiv_2202_04446.fluidMomentum_convectedDeriv`: separated wave and fluid momentum
  `1`-form equations `\eqref{eq:momap-dyn wcifs}`.
* `Papers.arxiv_2202_04446.scalarCurl2D_smul_perpGrad2D_eq_divRhoGrad`,
  `Papers.arxiv_2202_04446.areaFormCoeff_extDeriv_momentum_product`,
  `Papers.arxiv_2202_04446.areaFormCoeff_extDeriv_totalMomentum_eq_totalTpv`: TPV `2`-form
  identities `\eqref{Q-PV-def}`.
* `Papers.arxiv_2202_04446.tpv_twoForm_split`,
  `Papers.arxiv_2202_04446.tpv_const_buoyancy_decoupled`,
  `Papers.arxiv_2202_04446.satisfiesTpvSystem_of_comEulerLagrange`: `\eqref{QFW-dyn}`,
  constant-buoyancy decoupling, and `\eqref{PV-sys-Bdyn}`.
* `Papers.arxiv_2202_04446.nonVacuity_comEulerLagrange_and_tpvSystem`: joint smooth $C^\infty$
  non-vacuity witness for `SatisfiesComEulerLagrange`, `SatisfiesTpvSystem`, and
  `IsLagrangianFlow`.

## Source correspondence

* Section 2.3 (`\eqref{momap-wcifs}`--`\eqref{PV-sys-Bdyn}`, lines 537–611) of
  `main.tex` (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: Variational Sign Discrepancy and Momentum-Map Separation -/

/-- Smooth spatially homogeneous counterexample proving that the literal sign `- D ζ ρ_ref / Fr²`
in `SatisfiesComVariations` (`\eqref{var-derivs}`) yields `+ ρ_ref ζ / Fr²` rather than
`- ρ_ref ζ / Fr²` in `SatisfiesTpvSystem` (`\eqref{PV-sys-Bdyn}`). -/
theorem comVariations_not_implies_tpvSystem_counterexample :
    let P : ComParams := ⟨1, 1, 1, one_ne_zero, one_ne_zero, zero_lt_one⟩
    let v : ℝ → PlanarVec → PlanarVec := fun _ _ ↦ 0
    let D : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
    let ρ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
    let ψ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    let ζ : ℝ → PlanarVec → ℝ := fun t _ ↦ Real.exp t
    let wHat : ℝ → PlanarVec → ℝ := fun t _ ↦ Real.exp t
    let p : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    let qF : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    let qW : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    SatisfiesComVariations P v ζ wHat D ρ p Set.univ ∧
      ¬SatisfiesTpvSystem P ψ ρ ζ wHat qF qW Set.univ := by
  intro P v D ρ ψ ζ wHat p qF qW
  refine ⟨?_, ?_⟩
  · rw [satisfiesComVariations_iff, satisfiesAdvectionLaws_iff]
    refine ⟨fun t _ r ↦ ?_, fun t _ r ↦ ?_⟩
    · have hdiv0 : pointwiseDiv (v t) r = 0 := pointwiseDiv_const 0 r
      have hdiv1 : pointwiseDiv (fun y ↦ D t y • v t y) r = 0 := by
        rw [show (fun y ↦ D t y • v t y) = fun _ ↦ 0 from funext fun y ↦ smul_zero (D t y)]
        exact pointwiseDiv_const 0 r
      refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
        differentiableAt_const _, differentiableAt_const _, rfl, hdiv0, ?_, ?_⟩
      · rw [partialTime_apply, deriv_const, hdiv1, add_zero]
      · simp [materialDeriv_apply, partialTime_apply, v, ρ]
    · have hexp : DifferentiableAt ℝ Real.exp t := Real.differentiableAt_exp
      have hsharp : (fun s y ↦ sharpOneForm (v s) y +
          (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) = 0 := by
        ext s y ξ
        simp [v, ζ, sharpOneForm_apply, spatialDiff_apply]
      have hdiv0 : pointwiseDiv (fun _ : PlanarVec ↦ (0 : PlanarVec)) r = 0 :=
        pointwiseDiv_const 0 r
      refine ⟨one_ne_zero, contDiffAt_const, contDiffAt_const, contDiffAt_const,
        differentiableAt_const _, differentiableAt_const _, hexp, hexp, ?_, ?_, ?_⟩
      · simp [materialDeriv_apply, partialTime_apply, v, ζ, wHat, Real.deriv_exp]
      · simp only [D, ρ, wHat, ζ, P, v, one_pow, one_mul, mul_one, smul_zero, div_one]
        rw [hdiv0, add_zero, partialTime_apply, Real.deriv_exp, sub_self]
      · rw [hsharp]
        have heul : eulerianFormDeriv v 0 t r = 0 := by
          ext ξ
          simp [eulerianFormDeriv_apply, partialTimeForm_def, lieDerivForm_zero]
        have hrhs : (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
            modifiedPressure P p ζ t y) = fun _ ↦
            specificKineticEnergy P v wHat t 0 - modifiedPressure P p ζ t 0 := by
          funext y
          simp [ρ, specificKineticEnergy_apply, modifiedPressure_apply, v, wHat, p, ζ]
        have hdρ : spatialDiff (ρ t) r = 0 := by
          ext ξ
          simp [ρ, spatialDiff_apply]
        rw [heul, hrhs, hdρ]
        ext ξ
        simp [spatialDiff_apply]
  · intro htpv
    rw [satisfiesTpvSystem_iff] at htpv
    have h8 := (htpv 0 (Set.mem_univ _) 0).2.2.2.2.2.2.2
    simp only [P, wHat, ζ, ψ, one_pow, one_mul, div_one] at h8
    have hj : jacobian2D (fun _ : PlanarVec ↦ (0 : ℝ)) (fun _ ↦ Real.exp 0) 0 = 0 := by
      rw [jacobian2D_const_left]
    rw [hj, add_zero, partialTime_apply, Real.deriv_exp, Real.exp_zero] at h8
    linarith

private lemma waveMomentum_material_deriv_aux {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {wHat D ρ : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hadv : SatisfiesAdvectionLaws v D ρ I)
    (hdt : ∀ t ∈ I, ∀ r : PlanarVec,
      ρ t r ≠ 0 ∧ ContDiffAt ℝ 2 (v t) r ∧ ContDiffAt ℝ 2 (wHat t) r ∧
        DifferentiableAt ℝ (fun s ↦ ρ s r) t ∧ DifferentiableAt ℝ (fun s ↦ wHat s r) t)
    {t : ℝ} (ht : t ∈ interior I) {r : PlanarVec} :
    partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
      pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r =
      materialDeriv v (fun s y ↦ P.sigma ^ 2 * (ρ s y * wHat s y)) t r := by
  have htI : t ∈ I := interior_subset ht
  rw [satisfiesAdvectionLaws_iff] at hadv
  have ha := hadv t htI r
  have hs := hdt t htI r
  have hD_ev : ∀ᶠ s in 𝓝 t, D s r = 1 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hsI
    exact (hadv s hsI r).2.2.2.2.2.1
  have hptD : partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r =
      partialTime (fun s y ↦ P.sigma ^ 2 * (ρ s y * wHat s y)) t r := by
    simp only [partialTime_apply]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hD_ev] with s hDs
    rw [hDs]
    ring
  have hdiv : pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r =
      ⟪v t r, gradient (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r⟫_ℝ := by
    have hsm : (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) =
        fun y ↦ (P.sigma ^ 2 * (ρ t y * wHat t y)) • v t y := by
      funext y
      rw [(hadv t htI y).2.2.2.2.2.1]
      ring_nf
    rw [hsm]
    have hgr_diff : DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r :=
      ((ha.2.2.1.fun_mul (hs.2.2.1.differentiableAt (by norm_num))).const_mul _)
    have hd_sm := hgr_diff.hasFDerivAt.smul (ha.1.hasFDerivAt)
    have hfderiv : fderiv ℝ (fun y ↦ (P.sigma ^ 2 * (ρ t y * wHat t y)) • v t y) r =
        (P.sigma ^ 2 * (ρ t r * wHat t r)) • fderiv ℝ (v t) r +
        (fderiv ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r).smulRight (v t r) := hd_sm.fderiv
    have hv0 := ha.2.2.2.2.2.2.1
    rw [pointwiseDiv_euclideanFinTwo_eq] at hv0
    rw [pointwiseDiv_euclideanFinTwo_eq, hfderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [inner_planarVec_eq, gradient_coord _ r 0, gradient_coord _ r 1,
      partialSpace_apply, partialSpace_apply]
    have heq0 : P.sigma ^ 2 * (ρ t r * wHat t r) *
        (fderiv ℝ (v t) r (EuclideanSpace.single 0 1) 0) +
        (fderiv ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r) (EuclideanSpace.single 0 1) *
        v t r 0 +
        (P.sigma ^ 2 * (ρ t r * wHat t r) *
        (fderiv ℝ (v t) r (EuclideanSpace.single 1 1) 1) +
        (fderiv ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r) (EuclideanSpace.single 1 1) *
        v t r 1) =
        v t r 0 * fderiv ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r
          (EuclideanSpace.single 0 1) +
        v t r 1 * fderiv ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r
          (EuclideanSpace.single 1 1) +
        (P.sigma ^ 2 * (ρ t r * wHat t r)) *
          ((fderiv ℝ (v t) r) (EuclideanSpace.single 0 1) 0 +
           (fderiv ℝ (v t) r) (EuclideanSpace.single 1 1) 1) := by ring
    rw [heq0, hv0, mul_zero, add_zero]
  rw [hptD, hdiv, materialDeriv_apply]

/-- Wave momentum `1`-form convected derivative (`\eqref{eq:momap-dyn wcifs}`, second line) from
`SatisfiesComEulerLagrange` (using the variational `+ D ζ ρ_ref / Fr² = 0` sign). -/
theorem waveMomentum_convectedDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    {t : ℝ} (ht : t ∈ interior I) {r : PlanarVec}
    (hζ_joint : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ (P.sigma ^ 2 * (ρ s y * wHat s y)) • spatialDiff (ζ s) y) t r =
      -(P.rhoRef / P.froude ^ 2 * ζ t r) • spatialDiff (ζ t) r +
        (P.sigma ^ 2 * (ρ t r * wHat t r)) • spatialDiff (wHat t) r := by
  have htI : t ∈ I := interior_subset ht
  have hadv := (satisfiesComEulerLagrange_iff.mp hEL).1
  have hadv' := satisfiesAdvectionLaws_iff.mp hadv
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t htI r
  have ha := hadv' t htI r
  have hmat_aux := waveMomentum_material_deriv_aux (P := P) hadv (fun s hsI y ↦
    let h := (satisfiesComEulerLagrange_iff.mp hEL).2 s hsI y
    ⟨h.1, h.2.1, h.2.2.2.1, (hadv' s hsI y).2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩) ht (r := r)
  have hmat_w : materialDeriv v (fun s y ↦ P.sigma ^ 2 * (ρ s y * wHat s y)) t r =
      -(P.rhoRef / P.froude ^ 2 * ζ t r) := by
    have h1 := hs.2.2.2.2.2.2.2.2.2.1
    rw [hmat_aux, ha.2.2.2.2.2.1, one_mul] at h1
    have hmul : ζ t r * P.rhoRef / P.froude ^ 2 = P.rhoRef / P.froude ^ 2 * ζ t r := by ring
    linarith
  have hft : DifferentiableAt ℝ (fun s ↦ P.sigma ^ 2 * (ρ s r * wHat s r)) t :=
    (ha.2.2.2.2.1.fun_mul hs.2.2.2.2.2.2.2.1).const_mul _
  have hfx : DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) r :=
    (ha.2.2.1.fun_mul (hs.2.2.2.1.differentiableAt (by norm_num))).const_mul _
  have hωt := differentiableAt_spatialDiff_time hζ_joint
  have hωx := differentiableAt_spatialDiff hs.2.2.1
  rw [eulerianFormDeriv_smul_eq hft hωt hfx hωx, hmat_w,
    eulerianFormDeriv_spatialDiff hζ_joint hs.2.2.1 ha.1]
  have hmatζ : materialDeriv v ζ t = wHat t := by
    funext y
    exact ((satisfiesComEulerLagrange_iff.mp hEL).2 t htI y).2.2.2.2.2.2.2.2.1
  rw [hmatζ]

/-- Fluid momentum `1`-form convected derivative (`\eqref{eq:momap-dyn wcifs}`, first line) from
`SatisfiesComEulerLagrange`. -/
theorem fluidMomentum_convectedDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    {t : ℝ} (ht : t ∈ interior I) {r : PlanarVec}
    (hζ_joint : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ ρ s y • sharpOneForm (v s) y) t r =
      -spatialDiff (p t) r +
        (ρ t r / 2) • spatialDiff (fun y ↦ ‖v t y‖ ^ 2) r := by
  have htI : t ∈ I := interior_subset ht
  have hadv := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1
  have ha := hadv t htI r
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t htI r
  have hρ_ne : ρ t r ≠ 0 := hs.1
  have hv_x : DifferentiableAt ℝ (v t) r := ha.1
  have hw_x : DifferentiableAt ℝ (wHat t) r := hs.2.2.2.1.differentiableAt (by norm_num)
  have hζ_x : DifferentiableAt ℝ (ζ t) r := hs.2.2.1.differentiableAt (by norm_num)
  have hsh_t := differentiableAt_sharpOneForm_time hs.2.2.2.2.2.1
  have hsh_x := differentiableAt_sharpOneForm hv_x
  have hwa_t : DifferentiableAt ℝ (fun s ↦ (P.sigma ^ 2 * wHat s r) • spatialDiff (ζ s) r) t :=
    (hs.2.2.2.2.2.2.2.1.const_mul _).smul (differentiableAt_spatialDiff_time hζ_joint)
  have hwa_x : DifferentiableAt ℝ (fun y ↦ (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y) r :=
    (hw_x.const_mul _).smul (differentiableAt_spatialDiff hs.2.2.1)
  have htot_smul := eulerianFormDeriv_smul_eq (v := v) (f := ρ)
    (ω := fun s y ↦ sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y)
    ha.2.2.2.2.1 (hsh_t.add hwa_t) ha.2.2.1 (hsh_x.add hwa_x)
  rw [ha.2.2.2.2.2.2.2.2, zero_smul, zero_add, hs.2.2.2.2.2.2.2.2.2.2] at htot_smul
  have hlin_lhs : eulerianFormDeriv v (fun s y ↦
      ρ s y • (sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y)) t r =
      eulerianFormDeriv v (fun s y ↦ ρ s y • sharpOneForm (v s) y) t r +
      eulerianFormDeriv v (fun s y ↦ (P.sigma ^ 2 * (ρ s y * wHat s y)) • spatialDiff (ζ s) y)
        t r := by
    have heq : (fun s y ↦ ρ s y • (sharpOneForm (v s) y +
        (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y)) =
        fun s y ↦ ρ s y • sharpOneForm (v s) y +
          (P.sigma ^ 2 * (ρ s y * wHat s y)) • spatialDiff (ζ s) y := by
      ext s y ξ
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      ring
    rw [heq]
    refine eulerianFormDeriv_add ?_ ?_ ?_ ?_
    · exact ha.2.2.2.2.1.smul hsh_t
    · exact ((ha.2.2.2.2.1.fun_mul hs.2.2.2.2.2.2.2.1).const_mul _).smul
        (differentiableAt_spatialDiff_time hζ_joint)
    · exact ha.2.2.1.smul hsh_x
    · exact ((ha.2.2.1.fun_mul hw_x).const_mul _).smul (differentiableAt_spatialDiff hs.2.2.1)
  have hwave := waveMomentum_convectedDeriv hEL ht hζ_joint
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖v t y‖ ^ 2) r := hv_x.norm_sq (𝕜 := ℝ)
  have hke_diff : DifferentiableAt ℝ (specificKineticEnergy P v wHat t) r := by
    have heq : specificKineticEnergy P v wHat t = fun y ↦
        (1 / 2 : ℝ) * (‖v t y‖ ^ 2 + P.sigma ^ 2 * wHat t y ^ 2) := by
      funext y; rw [specificKineticEnergy_apply]
    rw [heq]
    exact (hnorm_diff.fun_add ((hw_x.fun_pow 2).const_mul _)).const_mul _
  have hmp_diff : DifferentiableAt ℝ (modifiedPressure P p ζ t) r := by
    have heq : modifiedPressure P p ζ t = fun y ↦
        p t y + (P.rhoRef / (2 * P.froude ^ 2)) * ζ t y ^ 2 := by
      funext y; rw [modifiedPressure_apply]; ring
    rw [heq]
    exact hs.2.2.2.2.1.fun_add ((hζ_x.fun_pow 2).const_mul _)
  have hrhs_simpl : ρ t r • ((1 / ρ t r) • spatialDiff (fun y ↦
      ρ t y * specificKineticEnergy P v wHat t y - modifiedPressure P p ζ t y) r -
      (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r) =
      ρ t r • spatialDiff (specificKineticEnergy P v wHat t) r -
        spatialDiff (modifiedPressure P p ζ t) r := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hρ_ne, one_smul, smul_smul,
      mul_div_cancel₀ _ hρ_ne,
      spatialDiff_sub (ha.2.2.1.fun_mul hke_diff) hmp_diff,
      spatialDiff_mul ha.2.2.1 hke_diff]
    abel
  have hke_expand : spatialDiff (specificKineticEnergy P v wHat t) r =
      (1 / 2 : ℝ) • spatialDiff (fun y ↦ ‖v t y‖ ^ 2) r +
      (P.sigma ^ 2 * wHat t r) • spatialDiff (wHat t) r := by
    have heq : specificKineticEnergy P v wHat t = fun y ↦
        (1 / 2 : ℝ) * (‖v t y‖ ^ 2 + P.sigma ^ 2 * wHat t y ^ 2) := by
      funext y; rw [specificKineticEnergy_apply]
    rw [heq,
      spatialDiff_const_mul (1 / 2 : ℝ) (hnorm_diff.fun_add ((hw_x.fun_pow 2).const_mul _)),
      spatialDiff_add hnorm_diff ((hw_x.fun_pow 2).const_mul _),
      spatialDiff_const_mul (P.sigma ^ 2) (hw_x.fun_pow 2), spatialDiff_sq hw_x,
      smul_add, smul_smul, smul_smul]
    congr 1
    congr 1
    ring
  have hmp_expand : spatialDiff (modifiedPressure P p ζ t) r =
      spatialDiff (p t) r + (P.rhoRef / P.froude ^ 2 * ζ t r) • spatialDiff (ζ t) r := by
    have heq : modifiedPressure P p ζ t = fun y ↦
        p t y + (P.rhoRef / (2 * P.froude ^ 2)) * ζ t y ^ 2 := by
      funext y; rw [modifiedPressure_apply]; ring
    rw [heq, spatialDiff_add hs.2.2.2.2.1 ((hζ_x.fun_pow 2).const_mul _),
      spatialDiff_const_mul (P.rhoRef / (2 * P.froude ^ 2)) (hζ_x.fun_pow 2),
      spatialDiff_sq hζ_x, smul_smul]
    congr 1
    congr 1
    ring
  rw [hlin_lhs, hwave, hrhs_simpl, hke_expand, hmp_expand, smul_add, smul_smul, smul_smul]
    at htot_smul
  have hgoal := eq_sub_of_add_eq htot_smul
  rw [hgoal]
  ext ξ
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-! ### Section 2: TPV `2`-Form Decomposition, `2`-Form Dynamics, and Full PDE System -/

/-- Curl–divergence identity `\eqref{Q-PV-def}`:
$\mathrm{curl}_{2\mathrm{D}}(\rho \nabla^\perp \psi) = \nabla \cdot (\rho \nabla \psi)$. -/
theorem scalarCurl2D_smul_perpGrad2D_eq_divRhoGrad {ρ ψ : PlanarVec → ℝ} {r : PlanarVec}
    (hρ : DifferentiableAt ℝ ρ r) (hψ : ContDiffAt ℝ 2 ψ r) :
    scalarCurl2D (fun y ↦ ρ y • perpGrad2D ψ y) r = divRhoGrad ρ ψ r :=
  (divRhoGrad_eq_scalarCurl2D_smul_perpGrad2D hρ hψ).symm

/-- Product rule expansion of the total momentum `2`-form (`\eqref{Q-PV-def}`, middle line):
$d(\rho(\hat{\mathbf{v}}\cdot d\mathbf{r} + \sigma^2 \widehat{w}\,d\zeta)) = d\rho \wedge$
$(\hat{\mathbf{v}}\cdot d\mathbf{r} + \sigma^2 \widehat{w}\,d\zeta) +
\rho(\mathrm{curl}_{2\mathrm{D}} \hat{\mathbf{v}} + \sigma^2 J(\widehat{w}, \zeta))\,d^2 r$.
-/
theorem areaFormCoeff_extDeriv_momentum_product (P : ComParams) {v : PlanarVec → PlanarVec}
    {ρ wHat ζ : PlanarVec → ℝ} {r : PlanarVec} (hρ : DifferentiableAt ℝ ρ r)
    (hv : DifferentiableAt ℝ v r) (hw : DifferentiableAt ℝ wHat r)
    (hζ : ContDiffAt ℝ 2 ζ r) :
    areaFormCoeff (extDeriv (fun y ↦
      ρ y • (sharpOneForm v y + (P.sigma ^ 2 * wHat y) • spatialDiff ζ y))) r =
      areaFormCoeff (fun y ↦ wedge (spatialDiff ρ y)
        (sharpOneForm v y + (P.sigma ^ 2 * wHat y) • spatialDiff ζ y)) r +
        ρ r * (scalarCurl2D v r + P.sigma ^ 2 * jacobian2D wHat ζ r) := by
  let ω : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ sharpOneForm v y + (P.sigma ^ 2 * wHat y) • spatialDiff ζ y
  have hsh : DifferentiableAt ℝ (sharpOneForm v) r := differentiableAt_sharpOneForm hv
  have hwa : DifferentiableAt ℝ (fun y ↦ (P.sigma ^ 2 * wHat y) • spatialDiff ζ y) r :=
    (hw.const_mul _).smul (differentiableAt_spatialDiff hζ)
  have hω : DifferentiableAt ℝ ω r := hsh.add hwa
  have hfun : (fun y ↦ ρ y • (sharpOneForm v y + (P.sigma ^ 2 * wHat y) • spatialDiff ζ y)) =
      ρ • ω := rfl
  rw [areaFormCoeff_apply, hfun, extDeriv_function_smul hρ hω, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, alternatizeUncurryFin_apply_pair]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  have hwedge : fderiv ℝ ρ r (planarBasis 0) * ω r (fun _ ↦ planarBasis 1) -
      fderiv ℝ ρ r (planarBasis 1) * ω r (fun _ ↦ planarBasis 0) =
      areaFormCoeff (fun y ↦ wedge (spatialDiff ρ y) (ω y)) r := by
    have hfin (e : PlanarVec) : (![e] : Fin 1 → PlanarVec) = fun _ ↦ e :=
      funext fun i ↦ by fin_cases i; rfl
    rw [areaFormCoeff_apply, wedge_apply_one_one, spatialDiff_apply, spatialDiff_apply,
      hfin (planarBasis 0), hfin (planarBasis 1)]
  have hext : (extDeriv ω r) ![planarBasis 0, planarBasis 1] =
      scalarCurl2D v r + P.sigma ^ 2 * jacobian2D wHat ζ r := by
    rw [← areaFormCoeff_apply, show ω = fun y ↦ sharpOneForm v y +
        (fun y ↦ P.sigma ^ 2 * wHat y) y • spatialDiff ζ y from rfl,
      areaFormCoeff_extDeriv_add hsh hwa, areaFormCoeff_extDeriv_sharpOneForm hv,
      areaFormCoeff_extDeriv_smul_spatialDiff (hw.const_mul _) hζ,
      jacobian2D_const_mul_left _ hw]
  rw [hwedge, hext]
  dsimp only [ω]
  ring

/-- TPV `2`-form decomposition (`\eqref{Q-PV-def}`): for $\hat{\mathbf{v}} = \nabla^\perp \psi$
and $\widetilde{w} = \rho \widehat{w}$, the exterior derivative of the total momentum `1`-form
equals $Q_F + Q_W = \mathrm{totalTpv}$. -/
theorem areaFormCoeff_extDeriv_totalMomentum_eq_totalTpv (P : ComParams)
    {ρ ψ wHat ζ : PlanarVec → ℝ} {r : PlanarVec}
    (hρ : DifferentiableAt ℝ ρ r) (hψ : ContDiffAt ℝ 2 ψ r)
    (hw : DifferentiableAt ℝ wHat r) (hζ : ContDiffAt ℝ 2 ζ r) :
    areaFormCoeff (extDeriv (fun y ↦ ρ y • sharpOneForm (perpGrad2D ψ) y +
      (P.sigma ^ 2 * ρ y * wHat y) • spatialDiff ζ y)) r =
      totalTpv P ρ ψ (fun y ↦ ρ y * wHat y) ζ r := by
  have hperp_diff := differentiableAt_perpGrad2D hψ
  have hα₁ : DifferentiableAt ℝ (fun y ↦ ρ y • sharpOneForm (perpGrad2D ψ) y) r :=
    hρ.fun_smul (differentiableAt_sharpOneForm hperp_diff)
  have hα₂ : DifferentiableAt ℝ (fun y ↦ (P.sigma ^ 2 * ρ y * wHat y) • spatialDiff ζ y) r :=
    ((hρ.const_mul _).fun_mul hw).smul (differentiableAt_spatialDiff hζ)
  rw [areaFormCoeff_extDeriv_add hα₁ hα₂,
    areaFormCoeff_extDeriv_smul_sharpOneForm_perpGrad2D hρ hψ]
  have heq : (fun y ↦ (P.sigma ^ 2 * ρ y * wHat y) • spatialDiff ζ y) =
      fun y ↦ (P.sigma ^ 2 * (ρ y * wHat y)) • spatialDiff ζ y := by
    funext y; congr 1; ring
  rw [heq, areaFormCoeff_extDeriv_smul_spatialDiff ((hρ.fun_mul hw).const_mul _) hζ,
    ← waveTpv_apply, totalTpv_apply]

/-- Two-form TPV split (`\eqref{QFW-dyn}`): from `SatisfiesComEulerLagrange`, taking the exterior
derivative of `\eqref{eq:momap-dyn wcifs}` gives the wedge and Jacobian dynamics for $Q_F$ and
$Q_W$. -/
theorem tpv_twoForm_split {P : ComParams}
    {ψ ρ ζ wHat wTilde D p qF qW : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r : PlanarVec}
    (hI : IsOpen I) (ht : t ∈ I)
    (hEL : SatisfiesComEulerLagrange P (fun s ↦ perpGrad2D (ψ s)) ζ wHat D ρ p I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 3 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wHat) (I ×ˢ univ))
    (hp_reg : ∀ s ∈ I, ContDiff ℝ 2 (p s))
    (hwTilde : ∀ s ∈ I, ∀ y, wTilde s y = ρ s y * wHat s y)
    (hqF : ∀ s ∈ I, ∀ y, qF s y = fluidTpv (ρ s) (ψ s) y)
    (hqW : ∀ s ∈ I, ∀ y, qW s y = waveTpv P (wTilde s) (ζ s) y) :
    (partialTime qF t r + jacobian2D (ψ t) (qF t) r =
      (1 / 2 : ℝ) * areaFormCoeff (fun y ↦ wedge (spatialDiff (ρ t) y)
        (spatialDiff (fun z ↦ ‖perpGrad2D (ψ t) z‖ ^ 2) y)) r ∧
      partialTime qF t r + jacobian2D (ψ t) (qF t) r =
        jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r) ∧
    (partialTime qW t r + jacobian2D (ψ t) (qW t) r =
      (P.sigma ^ 2 / 2) * areaFormCoeff (fun y ↦ wedge (spatialDiff (ρ t) y)
        (spatialDiff (fun z ↦ wHat t z ^ 2) y)) r ∧
      partialTime qW t r + jacobian2D (ψ t) (qW t) r =
        jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r) := by
  have ht_int : t ∈ interior I := hI.interior_eq.symm ▸ ht
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have htr : (t, r) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ r⟩
  have hadv := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2
  have hψ_at := hψ_reg.contDiffAt (hU.mem_nhds htr)
  have hρ_at := hρ_reg.contDiffAt (hU.mem_nhds htr)
  have hζ_at := hζ_reg.contDiffAt (hU.mem_nhds htr)
  have hw_at := hw_reg.contDiffAt (hU.mem_nhds htr)
  have hnorm_eq : (fun z ↦ ‖perpGrad2D (ψ t) z‖ ^ 2) = fun z ↦ ‖gradient (ψ t) z‖ ^ 2 := by
    ext z; simp [perpGrad2D_def]
  have hk_cd : ContDiffAt ℝ 2 (fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) r := by
    have hg : ContDiffAt ℝ 2 (gradient (ψ t)) r := contDiffAt_gradient (contDiffAt_slice hψ_at)
    have hinner : (fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪gradient (ψ t) z, gradient (ψ t) z⟫_ℝ := by
      ext z; simp
    rw [hinner]; exact contDiffAt_const.mul (hg.inner ℝ hg)
  have hqF_main : partialTime qF t r + jacobian2D (ψ t) (qF t) r =
      jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
    let ηF : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
      fun s y ↦ ρ s y • sharpOneForm (perpGrad2D (ψ s)) y
    have hηF_at : ContDiffAt ℝ 2 (Function.uncurry ηF) (t, r) :=
      hρ_at.smul (contDiffAt_uncurry_sharpOneForm (contDiffAt_uncurry_perpGrad2D hψ_at))
    have hLHS := areaFormCoeff_extDeriv_eulerianFormDeriv hψ_at hηF_at
    have harea : ∀ s ∈ I, ∀ y, areaFormCoeff (extDeriv (ηF s)) y = qF s y := fun s hsI y ↦ by
      rw [areaFormCoeff_extDeriv_smul_sharpOneForm_perpGrad2D (hadv s hsI y).2.2.1
        ((contDiffAt_slice (hψ_reg.contDiffAt (hU.mem_nhds ⟨hsI, mem_univ y⟩))).of_le
          (by norm_num)),
        hqF s hsI y]
    have hRHS_eq : partialTime (fun s y ↦ areaFormCoeff (extDeriv (ηF s)) y) t r +
          jacobian2D (ψ t) (areaFormCoeff (extDeriv (ηF t))) r =
        partialTime qF t r + jacobian2D (ψ t) (qF t) r := by
      simp only [partialTime_apply]
      have hdt : (fun s ↦ areaFormCoeff (extDeriv (ηF s)) r) =ᶠ[𝓝 t] fun s ↦ qF s r :=
        Filter.eventually_of_mem (hI.mem_nhds ht) fun s hsI ↦ harea s hsI r
      rw [hdt.deriv_eq, show areaFormCoeff (extDeriv (ηF t)) = qF t from funext (harea t ht)]
    have hfl_ev : eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) ηF t =ᶠ[𝓝 r] fun y ↦
        -spatialDiff (p t) y +
          ρ t y • spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) y := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hty : (t, y) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ y⟩
      have hζ_y : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, y) :=
        (hζ_reg.contDiffAt (hU.mem_nhds hty)).of_le (by norm_num)
      have hfl := fluidMomentum_convectedDeriv hEL ht_int hζ_y
      change eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) ηF t y = _
      rw [hfl, hnorm_eq, show (fun z ↦ ‖gradient (ψ t) z‖ ^ 2) =
          fun z ↦ 2 * ((1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) from by funext z; ring]
      have hgd : DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) z‖ ^ 2) y :=
        (differentiableAt_gradient ((contDiffAt_slice (hψ_reg.contDiffAt
          (hU.mem_nhds hty))).of_le (by norm_num))).norm_sq (𝕜 := ℝ) |>.const_mul (1 / 2 : ℝ)
      rw [spatialDiff_const_mul 2 hgd, smul_smul]; congr 1; congr 1; ring
    have hp_cd : ContDiffAt ℝ 2 (p t) r := (hp_reg t ht).contDiffAt
    have hRHS : areaFormCoeff (extDeriv (eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) ηF t)) r =
        jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
      rw [areaFormCoeff_extDeriv_congr_nhds hfl_ev,
        areaFormCoeff_extDeriv_add (differentiableAt_spatialDiff hp_cd).fun_neg
          ((hadv t ht r).2.2.1.fun_smul (differentiableAt_spatialDiff hk_cd)),
        show areaFormCoeff (extDeriv (fun y ↦ -spatialDiff (p t) y)) r = 0 from by
          have hneg : (fun y ↦ -spatialDiff (p t) y) = spatialDiff (fun z ↦ -p t z) := by
            funext y; rw [spatialDiff_neg]
          rw [hneg, areaFormCoeff_extDeriv_spatialDiff_eq_zero hp_cd.neg],
        zero_add, areaFormCoeff_extDeriv_smul_spatialDiff (hadv t ht r).2.2.1 hk_cd]
    rw [← hRHS_eq, ← hLHS, hRHS]
  have hqW_main : partialTime qW t r + jacobian2D (ψ t) (qW t) r =
      jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r := by
    let ηW : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
      fun s y ↦ (P.sigma ^ 2 * (ρ s y * wHat s y)) • spatialDiff (ζ s) y
    have hηW_at : ContDiffAt ℝ 2 (Function.uncurry ηW) (t, r) :=
      (contDiffAt_const.mul (hρ_at.mul hw_at)).smul (contDiffAt_uncurry_spatialDiff hζ_at)
    have hLHS := areaFormCoeff_extDeriv_eulerianFormDeriv hψ_at hηW_at
    have harea : ∀ s ∈ I, ∀ y, areaFormCoeff (extDeriv (ηW s)) y = qW s y := fun s hsI y ↦ by
      have hsy : (s, y) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨hsI, mem_univ y⟩
      have hζy : ContDiffAt ℝ 2 (ζ s) y :=
        (contDiffAt_slice (hζ_reg.contDiffAt (hU.mem_nhds hsy))).of_le (by norm_num)
      have hwd : DifferentiableAt ℝ (wHat s) y :=
        (hs s hsI y).2.2.2.1.differentiableAt (by norm_num)
      rw [areaFormCoeff_extDeriv_smul_spatialDiff
        (((hadv s hsI y).2.2.1.fun_mul hwd).const_mul _) hζy]
      have heq : (fun z ↦ P.sigma ^ 2 * (ρ s z * wHat s z)) =
          fun z ↦ P.sigma ^ 2 * wTilde s z := by
        funext z; rw [hwTilde s hsI z]
      rw [heq, ← waveTpv_apply, hqW s hsI y]
    have hRHS_eq : partialTime (fun s y ↦ areaFormCoeff (extDeriv (ηW s)) y) t r +
          jacobian2D (ψ t) (areaFormCoeff (extDeriv (ηW t))) r =
        partialTime qW t r + jacobian2D (ψ t) (qW t) r := by
      simp only [partialTime_apply]
      have hdt : (fun s ↦ areaFormCoeff (extDeriv (ηW s)) r) =ᶠ[𝓝 t] fun s ↦ qW s r :=
        Filter.eventually_of_mem (hI.mem_nhds ht) fun s hsI ↦ harea s hsI r
      rw [hdt.deriv_eq, show areaFormCoeff (extDeriv (ηW t)) = qW t from funext (harea t ht)]
    have hwv_ev : eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) ηW t =ᶠ[𝓝 r] fun y ↦
        -(P.rhoRef / P.froude ^ 2 * ζ t y) • spatialDiff (ζ t) y +
          (P.sigma ^ 2 * (ρ t y * wHat t y)) • spatialDiff (wHat t) y := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hty : (t, y) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ y⟩
      exact waveMomentum_convectedDeriv hEL ht_int
        ((hζ_reg.contDiffAt (hU.mem_nhds hty)).of_le (by norm_num))
    have hζt : ContDiffAt ℝ 2 (ζ t) r := (contDiffAt_slice hζ_at).of_le (by norm_num)
    have hwt : ContDiffAt ℝ 2 (wHat t) r := contDiffAt_slice hw_at
    have hRHS : areaFormCoeff (extDeriv (eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) ηW t)) r =
        P.sigma ^ 2 * wHat t r * jacobian2D (ρ t) (wHat t) r := by
      have ha1 : DifferentiableAt ℝ (fun y ↦ -(P.rhoRef / P.froude ^ 2 * ζ t y) •
          spatialDiff (ζ t) y) r :=
        ((hζt.differentiableAt (by norm_num)).const_mul _).neg.smul
          (differentiableAt_spatialDiff hζt)
      have ha2 : DifferentiableAt ℝ (fun y ↦ (P.sigma ^ 2 * (ρ t y * wHat t y)) •
          spatialDiff (wHat t) y) r :=
        (((hadv t ht r).2.2.1.fun_mul (hwt.differentiableAt (by norm_num))).const_mul _).smul
          (differentiableAt_spatialDiff hwt)
      have hwt_d : DifferentiableAt ℝ (wHat t) r := hwt.differentiableAt (by norm_num)
      rw [areaFormCoeff_extDeriv_congr_nhds hwv_ev, areaFormCoeff_extDeriv_add ha1 ha2,
        show areaFormCoeff (extDeriv (fun y ↦ -(P.rhoRef / P.froude ^ 2 * ζ t y) •
          spatialDiff (ζ t) y)) r =
          jacobian2D (fun y ↦ -(P.rhoRef / P.froude ^ 2 * ζ t y)) (ζ t) r from
          areaFormCoeff_extDeriv_smul_spatialDiff
            ((hζt.differentiableAt (by norm_num)).const_mul _).neg hζt,
        jacobian2D_neg_left,
        jacobian2D_const_mul_left _ (hζt.differentiableAt (by norm_num)),
        jacobian2D_self, mul_zero, neg_zero, zero_add,
        areaFormCoeff_extDeriv_smul_spatialDiff
          (((hadv t ht r).2.2.1.fun_mul hwt_d).const_mul _) hwt,
        jacobian2D_const_mul_left _ ((hadv t ht r).2.2.1.fun_mul hwt_d),
        jacobian2D_mul_left (hadv t ht r).2.2.1 hwt_d,
        jacobian2D_self, mul_zero, zero_add]
      ring
    have hρ_ev : ∀ᶠ y in 𝓝 r, ρ t y ≠ 0 :=
      (hadv t ht r).2.2.1.continuousAt.eventually_ne (hs t ht r).1
    have hw_nhds : (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) =ᶠ[𝓝 r]
        fun y ↦ (P.sigma ^ 2 / 2) * wHat t y ^ 2 := by
      filter_upwards [hρ_ev] with y hy
      rw [hwTilde t ht y]
      field_simp [hy]
    have hwsq_d : DifferentiableAt ℝ (fun y ↦ wHat t y ^ 2) r :=
      (hwt.differentiableAt (by norm_num)).pow 2
    have hjac_eq : jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r =
        P.sigma ^ 2 * wHat t r * jacobian2D (ρ t) (wHat t) r := by
      rw [jacobian2D_congr_nhds Filter.EventuallyEq.rfl hw_nhds,
        jacobian2D_const_mul_right (P.sigma ^ 2 / 2) hwsq_d,
        jacobian2D_comp_real_right (φ := fun x : ℝ ↦ x ^ 2) (by fun_prop)
          (hwt.differentiableAt (by norm_num))]
      have hder : deriv (fun x : ℝ ↦ x ^ 2) (wHat t r) = 2 * wHat t r := by simp
      rw [hder]; ring
    rw [← hRHS_eq, ← hLHS, hRHS, hjac_eq]
  have hgrad_d : DifferentiableAt ℝ (gradient (ψ t)) r :=
    differentiableAt_gradient ((contDiffAt_slice hψ_at).of_le (by norm_num))
  have hgn_d : DifferentiableAt ℝ (fun z ↦ ‖gradient (ψ t) z‖ ^ 2) r := by
    have hinner : (fun z ↦ ‖gradient (ψ t) z‖ ^ 2) =
        fun z ↦ ⟪gradient (ψ t) z, gradient (ψ t) z⟫_ℝ := by
      ext z; simp
    rw [hinner]; exact hgrad_d.inner ℝ hgrad_d
  have hwsq_d : DifferentiableAt ℝ (fun z ↦ wHat t z ^ 2) r :=
    ((contDiffAt_slice hw_at).differentiableAt (by norm_num)).pow 2
  have hqF_wedge : (1 / 2 : ℝ) * areaFormCoeff (fun y ↦ wedge (spatialDiff (ρ t) y)
      (spatialDiff (fun z ↦ ‖perpGrad2D (ψ t) z‖ ^ 2) y)) r =
      jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
    rw [hnorm_eq, areaFormCoeff_wedge_spatialDiff, ← jacobian2D_const_mul_right (1 / 2 : ℝ) hgn_d]
  have hρ_ev : ∀ᶠ y in 𝓝 r, ρ t y ≠ 0 :=
    (hadv t ht r).2.2.1.continuousAt.eventually_ne (hs t ht r).1
  have hw_nhds : (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) =ᶠ[𝓝 r]
      fun y ↦ (P.sigma ^ 2 / 2) * wHat t y ^ 2 := by
    filter_upwards [hρ_ev] with y hy
    rw [hwTilde t ht y]; field_simp [hy]
  have hqW_wedge : (P.sigma ^ 2 / 2) * areaFormCoeff (fun y ↦ wedge (spatialDiff (ρ t) y)
      (spatialDiff (fun z ↦ wHat t z ^ 2) y)) r =
      jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r := by
    rw [areaFormCoeff_wedge_spatialDiff, ← jacobian2D_const_mul_right (P.sigma ^ 2 / 2) hwsq_d,
      ← jacobian2D_congr_nhds Filter.EventuallyEq.rfl hw_nhds]
  refine ⟨⟨hqF_main.trans hqF_wedge.symm, hqF_main⟩, ⟨hqW_main.trans hqW_wedge.symm, hqW_main⟩⟩

/-- Constant-buoyancy decoupling (line 577): when $\rho(t, \cdot)$ is spatially constant,
$d\rho = 0$ so $Q_F$ and $Q_W$ are separately advected: $(\partial_t + J(\psi, \cdot))Q_F = 0$
and $(\partial_t + J(\psi, \cdot))Q_W = 0$. -/
theorem tpv_const_buoyancy_decoupled {P : ComParams}
    {ψ ρ ζ wHat wTilde D p qF qW : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r : PlanarVec} {c : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hEL : SatisfiesComEulerLagrange P (fun s ↦ perpGrad2D (ψ s)) ζ wHat D ρ p I)
    (hρ_const : ∀ y, ρ t y = c)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 3 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wHat) (I ×ˢ univ))
    (hp_reg : ∀ s ∈ I, ContDiff ℝ 2 (p s))
    (hwTilde : ∀ s ∈ I, ∀ y, wTilde s y = ρ s y * wHat s y)
    (hqF : ∀ s ∈ I, ∀ y, qF s y = fluidTpv (ρ s) (ψ s) y)
    (hqW : ∀ s ∈ I, ∀ y, qW s y = waveTpv P (wTilde s) (ζ s) y) :
    partialTime qF t r + jacobian2D (ψ t) (qF t) r = 0 ∧
      partialTime qW t r + jacobian2D (ψ t) (qW t) r = 0 := by
  have hsplit := tpv_twoForm_split (r := r) hI ht hEL hψ_reg hρ_reg hζ_reg hw_reg hp_reg hwTilde
    hqF hqW
  have hρ_eq : ρ t = fun _ ↦ c := funext hρ_const
  refine ⟨?_, ?_⟩
  · rw [hsplit.1.2, hρ_eq, jacobian2D_const_left]
  · rw [hsplit.2.2, hρ_eq, jacobian2D_const_left]

/-- Equivalence with the coordinate TPV PDE system (`\eqref{PV-sys-Bdyn}`): any regular solution
of `SatisfiesComEulerLagrange` with stream-function velocity $\hat{\mathbf{v}} =
\nabla^\perp \psi$ and $\widetilde{w} = \rho \widehat{w}$ satisfies `SatisfiesTpvSystem`. -/
theorem satisfiesTpvSystem_of_comEulerLagrange {P : ComParams}
    {ψ ρ ζ wHat wTilde D p qF qW : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hEL : SatisfiesComEulerLagrange P (fun s ↦ perpGrad2D (ψ s)) ζ wHat D ρ p I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 3 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wHat) (I ×ˢ univ))
    (hp_reg : ∀ s ∈ I, ContDiff ℝ 2 (p s))
    (hwTilde : ∀ s ∈ I, ∀ y, wTilde s y = ρ s y * wHat s y)
    (hqF : ∀ s ∈ I, ∀ y, qF s y = fluidTpv (ρ s) (ψ s) y)
    (hqW : ∀ s ∈ I, ∀ y, qW s y = waveTpv P (wTilde s) (ζ s) y) :
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I := by
  rw [satisfiesTpvSystem_iff]
  intro t ht r
  have ht_int : t ∈ interior I := hI.interior_eq.symm ▸ ht
  have hadv := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2
  have hsplit := tpv_twoForm_split (r := r) hI ht hEL hψ_reg hρ_reg hζ_reg hw_reg hp_reg
    hwTilde hqF hqW
  have hρ_adv : partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 := by
    rw [← materialDeriv_perpGrad2D_eq]; exact (hadv t ht r).2.2.2.2.2.2.2.2
  have hζ_adv : partialTime ζ t r + jacobian2D (ψ t) (ζ t) r = wTilde t r / ρ t r := by
    rw [← materialDeriv_perpGrad2D_eq, (hs t ht r).2.2.2.2.2.2.2.2.1, hwTilde t ht r,
      mul_div_cancel_left₀ _ (hs t ht r).1]
  have hw_eq : partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r +
      jacobian2D (ψ t) (fun y ↦ P.sigma ^ 2 * wTilde t y) r =
      -(P.rhoRef * ζ t r / P.froude ^ 2) := by
    have hmat_aux := waveMomentum_material_deriv_aux (P := P)
      (satisfiesComEulerLagrange_iff.mp hEL).1 (fun s hsI y ↦
        let h := hs s hsI y
        ⟨h.1, h.2.1, h.2.2.2.1, (hadv s hsI y).2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩) ht_int (r := r)
    have h1 := (hs t ht r).2.2.2.2.2.2.2.2.2.1
    rw [hmat_aux, (hadv t ht r).2.2.2.2.2.1, one_mul] at h1
    have hwt_ev : (fun s ↦ P.sigma ^ 2 * (ρ s r * wHat s r)) =ᶠ[𝓝 t]
        fun s ↦ P.sigma ^ 2 * wTilde s r :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hsI ↦ by dsimp only; rw [hwTilde s hsI r]
    have hwt_y : (fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y)) = fun y ↦ P.sigma ^ 2 * wTilde t y :=
      funext fun y ↦ by rw [hwTilde t ht y]
    have hpt_eq : partialTime (fun s y ↦ P.sigma ^ 2 * (ρ s y * wHat s y)) t r =
        partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r := by
      simp only [partialTime_apply]; exact hwt_ev.deriv_eq
    have hmul : ζ t r * P.rhoRef / P.froude ^ 2 = P.rhoRef * ζ t r / P.froude ^ 2 := by ring
    rw [materialDeriv_perpGrad2D_eq, hpt_eq, hwt_y, hmul] at h1
    linarith
  exact ⟨(hs t ht r).1, hqF t ht r, hqW t ht r, hsplit.1.2, hsplit.2.2, hρ_adv, hζ_adv, hw_eq⟩

private lemma pointwiseDiv_smul {φ : PlanarVec → ℝ} {u : PlanarVec → PlanarVec} {r : PlanarVec}
    (hφ : DifferentiableAt ℝ φ r) (hu : DifferentiableAt ℝ u r) :
    pointwiseDiv (fun y ↦ φ y • u y) r = ⟪gradient φ r, u r⟫_ℝ + φ r * pointwiseDiv u r := by
  have hf := (hφ.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  rw [pointwiseDiv_euclideanFinTwo_eq, pointwiseDiv_euclideanFinTwo_eq,
    show (fun y ↦ φ y • u y) = φ • u from rfl, hf]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_planarVec_eq, gradient_coord, partialSpace_def,
    planarBasis_def]
  ring

/-- Joint non-vacuity witness for `SatisfiesComEulerLagrange`, `SatisfiesTpvSystem`, and
`IsLagrangianFlow`: an explicit smooth $C^\infty$ shear current $\hat{\mathbf{v}} = e_0 =
\nabla^\perp\psi$, non-constant buoyancy $\rho$, spatially varying oscillator wave $(\zeta,
\widehat{w}, \widetilde{w})$, and nontrivial fluid and wave TPVs ($Q_F(0, 0) \ne 0$, $Q_W(0, 0)
\ne 0$). -/
theorem nonVacuity_comEulerLagrange_and_tpvSystem (P : ComParams) :
    ∃ (v φ : ℝ → PlanarVec → PlanarVec)
      (ψ ζ wHat wTilde D ρ p qF qW : ℝ → PlanarVec → ℝ),
      SatisfiesComEulerLagrange P v ζ wHat D ρ p univ ∧
      SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ ∧
      IsLagrangianFlow φ v univ ∧
      (∀ t : ℝ, ∀ r : PlanarVec, v t r = perpGrad2D (ψ t) r) ∧
      (∃ r₀ : PlanarVec, qF 0 r₀ ≠ 0 ∧ qW 0 r₀ ≠ 0) := by
  let ψ : ℝ → PlanarVec → ℝ := fun _ r ↦ -(r 1)
  let ρ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r 1)
  let Ω : ℝ → ℝ := fun r₁ ↦
    Real.sqrt (P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
      (1 + 0.2 * Real.sin (2 * Real.pi * r₁))))
  let θ : ℝ → PlanarVec → ℝ := fun t r ↦ Ω (r 1) * t + 2 * Real.pi * (r 0 - t)
  let ζ : ℝ → PlanarVec → ℝ := fun t r ↦ Real.sin (θ t r)
  let wHat : ℝ → PlanarVec → ℝ := fun t r ↦ Ω (r 1) * Real.cos (θ t r)
  let wTilde : ℝ → PlanarVec → ℝ := fun t r ↦ ρ t r * wHat t r
  let D : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
  let p : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
  let v : ℝ → PlanarVec → PlanarVec := fun _ _ ↦ planarBasis 0
  let φ : ℝ → PlanarVec → PlanarVec := fun t r ↦ r + t • planarBasis 0
  let qF : ℝ → PlanarVec → ℝ := fun t r ↦ fluidTpv (ρ t) (ψ t) r
  let qW : ℝ → PlanarVec → ℝ := fun t r ↦ waveTpv P (wTilde t) (ζ t) r
  have hρ1_pos : ∀ r₁ : ℝ, 0 < 1 + 0.2 * Real.sin (2 * Real.pi * r₁) := fun r₁ ↦ by
    have hs := Real.abs_sin_le_one (2 * Real.pi * r₁)
    rw [abs_le] at hs; linarith
  have hρ_pos : ∀ t r, 0 < ρ t r := fun _ r ↦ hρ1_pos (r 1)
  have hden_pos : ∀ r₁ : ℝ,
      0 < P.sigma ^ 2 * P.froude ^ 2 * (1 + 0.2 * Real.sin (2 * Real.pi * r₁)) := fun r₁ ↦
    mul_pos (mul_pos (sq_pos_of_ne_zero P.hsigma) (sq_pos_of_ne_zero P.hfroude)) (hρ1_pos r₁)
  have hrad_pos : ∀ r₁ : ℝ,
      0 < P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * r₁))) := fun r₁ ↦
    div_pos P.hrhoRef (hden_pos r₁)
  have hΩ_sq : ∀ r₁ : ℝ,
      Ω r₁ ^ 2 = P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * r₁))) := fun r₁ ↦
    Real.sq_sqrt (le_of_lt (hrad_pos r₁))
  let p₀ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hψ_cd : ContDiff ℝ ⊤ (Function.uncurry ψ) := (p₁.contDiff.comp contDiff_snd).neg
  have hρ_cd : ContDiff ℝ ⊤ (Function.uncurry ρ) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (p₁.contDiff.comp contDiff_snd))))
  have hΩ_cd : ContDiff ℝ ⊤ Ω := by
    have h1 : ContDiff ℝ ⊤ (fun r₁ : ℝ ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r₁)) :=
      contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)))
    have h2 : ContDiff ℝ ⊤ (fun r₁ : ℝ ↦
        P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * (1 + 0.2 * Real.sin (2 * Real.pi * r₁)))) :=
      contDiff_const.div (contDiff_const.mul h1) (fun r₁ ↦ ne_of_gt (hden_pos r₁))
    exact h2.sqrt (fun r₁ ↦ ne_of_gt (hrad_pos r₁))
  have hθ_cd : ContDiff ℝ ⊤ (Function.uncurry θ) :=
    ((hΩ_cd.comp (p₁.contDiff.comp contDiff_snd)).mul contDiff_fst).add
      (contDiff_const.mul ((p₀.contDiff.comp contDiff_snd).sub contDiff_fst))
  have hζ_cd : ContDiff ℝ ⊤ (Function.uncurry ζ) := Real.contDiff_sin.comp hθ_cd
  have hw_cd : ContDiff ℝ ⊤ (Function.uncurry wHat) :=
    (hΩ_cd.comp (p₁.contDiff.comp contDiff_snd)).mul (Real.contDiff_cos.comp hθ_cd)
  have hΩ_diff : ∀ r₁ : ℝ, DifferentiableAt ℝ Ω r₁ := fun r₁ ↦
    hΩ_cd.contDiffAt.differentiableAt (by simp)
  have hψ_partial : ∀ t r, partialSpace 0 (ψ t) r = 0 ∧ partialSpace 1 (ψ t) r = -1 :=
    fun t r ↦ by
      have hfd : fderiv ℝ (ψ t) r = -p₁ := (p₁.hasFDerivAt.neg).fderiv
      simp [partialSpace_apply, hfd, p₁]
  have hv_eq_perp : ∀ t r, v t r = perpGrad2D (ψ t) r := fun t r ↦ by
    apply planarVec_ext
    · rw [perpGrad2D_apply_zero, gradient_coord, (hψ_partial t r).2]; simp [v]
    · rw [perpGrad2D_apply_one, gradient_coord, (hψ_partial t r).1]; simp [v, planarBasis_def]
  have hρ_p0 : ∀ t r, partialSpace 0 (ρ t) r = 0 := fun t r ↦ by
    let fρ : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
    have hfρ : DifferentiableAt ℝ fρ (r 1) :=
      ((Real.differentiableAt_sin.comp _
        ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).const_add _
    have hcomp := hfρ.hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
    have hρeq : ρ t = fρ ∘ p₁ := rfl
    rw [partialSpace_def, hρeq, hcomp.fderiv, _root_.smul_apply]
    simp [p₁, planarBasis_def]
  have hρ_adv : ∀ t r, materialDeriv v ρ t r = 0 := fun t r ↦ by
    rw [materialDeriv_apply, partialTime_apply, deriv_const, inner_planarVec_eq,
      gradient_coord, gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, hρ_p0 t r]
    ring
  have hθ_t : ∀ t r, HasDerivAt (fun s ↦ θ s r) (Ω (r 1) - 2 * Real.pi) t := fun t r ↦ by
    have h1 := (hasDerivAt_id t).const_mul (Ω (r 1))
    have h2 := ((hasDerivAt_id t).const_sub (r 0)).const_mul (2 * Real.pi)
    exact (h1.add h2).congr_deriv (by ring)
  have hθ_x : ∀ t r,
      HasFDerivAt (θ t) ((deriv Ω (r 1) * t) • p₁ + (2 * Real.pi) • p₀) r := fun t r ↦ by
    have h1 : HasFDerivAt (fun y : PlanarVec ↦ Ω (y 1) * t)
        ((deriv Ω (r 1) * t) • p₁) r := by
      have hc := ((hΩ_diff (r 1)).hasDerivAt.mul_const t).comp_hasFDerivAt r p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have h2 : HasFDerivAt (fun y : PlanarVec ↦ 2 * Real.pi * (y 0 - t))
        ((2 * Real.pi) • p₀) r :=
      ((p₀.hasFDerivAt.sub_const t).const_mul (2 * Real.pi)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h1.add h2
  have hζ_t : ∀ t r,
      HasDerivAt (fun s ↦ ζ s r) (Real.cos (θ t r) * (Ω (r 1) - 2 * Real.pi)) t := fun t r ↦ by
    have hsin := (Real.hasDerivAt_sin (θ t r)).comp t (hθ_t t r)
    exact hsin.congr_deriv (by ring)
  have hζ_x : ∀ t r, HasFDerivAt (ζ t)
      (Real.cos (θ t r) • ((deriv Ω (r 1) * t) • p₁ + (2 * Real.pi) • p₀)) r := fun t r ↦
    (Real.hasDerivAt_sin (θ t r)).comp_hasFDerivAt r (hθ_x t r)
  have hζ_p0 : ∀ t r, partialSpace 0 (ζ t) r = Real.cos (θ t r) * (2 * Real.pi) := fun t r ↦ by
    rw [partialSpace_def, (hζ_x t r).fderiv]; simp [p₀, p₁, planarBasis_def]
  have hζ_md : ∀ t r, materialDeriv v ζ t r = wHat t r := fun t r ↦ by
    rw [materialDeriv_apply, partialTime_apply, (hζ_t t r).deriv, inner_planarVec_eq,
      gradient_coord, gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, hζ_p0 t r, wHat]
    ring
  have hw_t : ∀ t r,
      HasDerivAt (fun s ↦ wHat s r) (-Ω (r 1) * Real.sin (θ t r) * (Ω (r 1) - 2 * Real.pi)) t :=
    fun t r ↦ (((Real.hasDerivAt_cos (θ t r)).comp t (hθ_t t r)).const_mul
      (Ω (r 1))).congr_deriv (by ring)
  have hw_x : ∀ t r, DifferentiableAt ℝ (wHat t) r := fun t r ↦
    ((contDiffAt_slice (t := t) (r := r) hw_cd.contDiffAt).of_le (m := 2) le_top).differentiableAt
      (by norm_num)
  have hw_p0 : ∀ t r, partialSpace 0 (wHat t) r = -Ω (r 1) * Real.sin (θ t r) * (2 * Real.pi) :=
    fun t r ↦ by
      have h1 : HasFDerivAt (fun y : PlanarVec ↦ Ω (y 1)) (deriv Ω (r 1) • p₁) r := by
        have hc := (hΩ_diff (r 1)).hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
        simpa [Function.comp_def, p₁] using hc
      have h2 : HasFDerivAt (fun y : PlanarVec ↦ Real.cos (θ t y))
          (-Real.sin (θ t r) • ((deriv Ω (r 1) * t) • p₁ + (2 * Real.pi) • p₀)) r :=
        (Real.hasDerivAt_cos (θ t r)).comp_hasFDerivAt r (hθ_x t r)
      rw [partialSpace_def, (h1.fun_mul h2).fderiv]
      simp [p₀, p₁, planarBasis_def]; ring
  have hw_md : ∀ t r, materialDeriv v wHat t r = -(Ω (r 1) ^ 2) * ζ t r := fun t r ↦ by
    rw [materialDeriv_apply, partialTime_apply, (hw_t t r).deriv, inner_planarVec_eq,
      gradient_coord, gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, hw_p0 t r, ζ]
    ring
  have hadv : SatisfiesAdvectionLaws v D ρ univ :=
    satisfiesAdvectionLaws_iff.mpr fun t _ r ↦ by
      have hρ_d :=
        (contDiffAt_slice (t := t) (r := r) hρ_cd.contDiffAt).differentiableAt (by simp)
      refine ⟨differentiableAt_const _, differentiableAt_const _, hρ_d,
        differentiableAt_const _, differentiableAt_const _, rfl, pointwiseDiv_const _ _, ?_,
        hρ_adv t r⟩
      simp [D, v]
  have hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p univ :=
    satisfiesComEulerLagrange_iff.mpr ⟨hadv, fun t _ r ↦ by
      have hρ_slice := (contDiffAt_slice (t := t) (r := r) hρ_cd.contDiffAt).of_le (m := 2) le_top
      have hζ_slice := (contDiffAt_slice (t := t) (r := r) hζ_cd.contDiffAt).of_le (m := 2) le_top
      have hw_slice := (contDiffAt_slice (t := t) (r := r) hw_cd.contDiffAt).of_le (m := 2) le_top
      have hρ_d := hρ_slice.differentiableAt (by norm_num)
      have hζ_d := hζ_slice.differentiableAt (by norm_num)
      have hw_d := hw_slice.differentiableAt (by norm_num)
      have hdζ : partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
          pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r +
          D t r * (ζ t r * P.rhoRef / P.froude ^ 2) = 0 := by
        have hpt : partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r =
            P.sigma ^ 2 * ρ t r * partialTime wHat t r := by
          have heq : (fun s ↦ P.sigma ^ 2 * D s r * ρ s r * wHat s r) =
              fun s ↦ (P.sigma ^ 2 * ρ t r) * wHat s r := by
            funext s; simp only [D, ρ, mul_one]
          rw [partialTime_apply, heq, deriv_const_mul _ (hw_t t r).differentiableAt,
            ← partialTime_apply]
        have hdiv : pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r =
            P.sigma ^ 2 * ρ t r * partialSpace 0 (wHat t) r := by
          have hfd_d : DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * D t y * ρ t y * wHat t y) r :=
            (((differentiableAt_const (P.sigma ^ 2)).fun_mul
              (differentiableAt_const (1 : ℝ))).fun_mul hρ_d).fun_mul hw_d
          rw [pointwiseDiv_smul hfd_d (differentiableAt_const _), pointwiseDiv_const, mul_zero,
            add_zero, inner_planarVec_eq, gradient_coord, gradient_coord]
          simp only [planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, mul_one,
            mul_zero, add_zero]
          have heq : (fun y ↦ P.sigma ^ 2 * D t y * ρ t y * wHat t y) =
              fun y ↦ P.sigma ^ 2 * (ρ t y * wHat t y) := by
            funext y; simp only [D, mul_one]; ring
          rw [heq, partialSpace_const_mul _ (hρ_d.fun_mul hw_d), partialSpace_mul hρ_d hw_d,
            hρ_p0 t r, mul_zero, add_zero]
          ring
        have hcomb : partialTime wHat t r + partialSpace 0 (wHat t) r =
            -(Ω (r 1) ^ 2) * ζ t r := by
          have h := hw_md t r
          rw [materialDeriv_apply, inner_planarVec_eq, gradient_coord, gradient_coord] at h
          simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, one_mul,
            zero_mul, add_zero] at h
          exact h
        rw [hpt, hdiv, ← mul_add, hcomb]
        simp only [D, one_mul]
        rw [hΩ_sq (r 1)]
        simp only [ρ]
        field_simp [P.hsigma, P.hfroude, ne_of_gt (hρ1_pos (r 1))]; ring
      have hep : eulerianFormDeriv v (fun s y ↦
            sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
          (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
            modifiedPressure P p ζ t y) r -
          (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r := by
        have hsh_t : (fun s ↦ sharpOneForm (v s) r) = fun _ ↦ sharpOneForm (v t) r := rfl
        have hsh_x : sharpOneForm (v t) = fun _ ↦ sharpOneForm (v t) 0 := by
          funext y; ext ξ; simp [v, sharpOneForm_apply]
        have hsh_diff_t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
          rw [hsh_t]; exact differentiableAt_const _
        have hsh_diff_x : DifferentiableAt ℝ (sharpOneForm (v t)) r := by
          rw [hsh_x]; exact differentiableAt_const _
        have hsh_euler : eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r = 0 := by
          rw [eulerianFormDeriv_def, partialTimeForm_def, lieDerivForm_def]
          have h1 : deriv (fun s ↦ sharpOneForm (v s) r) t = 0 := by
            rw [hsh_t]; exact deriv_const t _
          have h2 : fderiv ℝ (sharpOneForm (v t)) r = 0 := by
            rw [hsh_x]; exact fderiv_const_apply _
          have h3 : fderiv ℝ (v t) r = 0 := fderiv_const_apply _
          simp [h1, h2, h3]
        have hwa_t : DifferentiableAt ℝ
            (fun s ↦ (P.sigma ^ 2 * wHat s r) • spatialDiff (ζ s) r) t :=
          ((hw_t t r).differentiableAt.const_mul _).smul
            (differentiableAt_spatialDiff_time
              ((hζ_cd.contDiffAt : ContDiffAt ℝ ⊤ _ (t, r)).of_le (by norm_num)))
        have hwa_x : DifferentiableAt ℝ
            (fun y ↦ (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y) r :=
          (hw_d.const_mul _).smul (differentiableAt_spatialDiff hζ_slice)
        have hwave_euler : eulerianFormDeriv v
            (fun s y ↦ (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
            -(P.rhoRef / (P.froude ^ 2 * ρ t r) * ζ t r) • spatialDiff (ζ t) r +
              (P.sigma ^ 2 * wHat t r) • spatialDiff (wHat t) r := by
          rw [eulerianFormDeriv_smul_eq ((hw_t t r).differentiableAt.const_mul _)
              (differentiableAt_spatialDiff_time
                ((hζ_cd.contDiffAt : ContDiffAt ℝ ⊤ _ (t, r)).of_le (by norm_num)))
              (hw_d.const_mul _) (differentiableAt_spatialDiff hζ_slice),
            eulerianFormDeriv_spatialDiff
              ((hζ_cd.contDiffAt : ContDiffAt ℝ ⊤ _ (t, r)).of_le (by norm_num)) hζ_slice
              (differentiableAt_const _)]
          have hmw : materialDeriv v (fun s y ↦ P.sigma ^ 2 * wHat s y) t r =
              -(P.rhoRef / (P.froude ^ 2 * ρ t r) * ζ t r) := by
            have hpt : partialTime (fun s y ↦ P.sigma ^ 2 * wHat s y) t r =
                P.sigma ^ 2 * partialTime wHat t r := by
              rw [partialTime_apply, partialTime_apply,
                deriv_const_mul _ (hw_t t r).differentiableAt]
            have hgr : gradient (fun y ↦ P.sigma ^ 2 * wHat t y) r =
                P.sigma ^ 2 • gradient (wHat t) r := by
              rw [show (fun y ↦ P.sigma ^ 2 * wHat t y) = P.sigma ^ 2 • wHat t from rfl,
                TauCeti.gradient_const_smul]; simp
            rw [materialDeriv_apply, hpt, hgr, inner_smul_right, ← mul_add,
              ← materialDeriv_apply, hw_md t r, hΩ_sq (r 1)]
            simp only [ρ]
            field_simp [P.hsigma, P.hfroude, ne_of_gt (hρ1_pos (r 1))]
          have hmζ : materialDeriv v ζ t = wHat t := funext (hζ_md t)
          rw [hmw, hmζ]
        have hnorm : ‖planarBasis 0‖ ^ 2 = 1 := by simp [planarBasis_def]
        have hke_eq : specificKineticEnergy P v wHat t =
            fun y ↦ 1 / 2 + (P.sigma ^ 2 / 2) * wHat t y ^ 2 := by
          funext y; simp [specificKineticEnergy_apply, v, hnorm]; ring
        have hmp_eq : modifiedPressure P p ζ t =
            fun y ↦ (P.rhoRef / (2 * P.froude ^ 2)) * ζ t y ^ 2 := by
          funext y; simp [modifiedPressure_apply, p]; ring
        have hke_d : DifferentiableAt ℝ (specificKineticEnergy P v wHat t) r := by
          rw [hke_eq]; exact ((hw_d.fun_pow 2).const_mul _).const_add _
        have hmp_d : DifferentiableAt ℝ (modifiedPressure P p ζ t) r := by
          rw [hmp_eq]; exact (hζ_d.fun_pow 2).const_mul _
        rw [eulerianFormDeriv_add hsh_diff_t hwa_t hsh_diff_x hwa_x, hsh_euler, zero_add,
          hwave_euler, spatialDiff_sub (hρ_d.fun_mul hke_d) hmp_d, spatialDiff_mul hρ_d hke_d,
          smul_sub, smul_add, smul_smul, smul_smul,
          one_div_mul_cancel (ne_of_gt (hρ_pos t r)), one_smul]
        have hke_sp : spatialDiff (specificKineticEnergy P v wHat t) r =
            (P.sigma ^ 2 * wHat t r) • spatialDiff (wHat t) r := by
          have hz : spatialDiff (fun _ : PlanarVec ↦ (1 / 2 : ℝ)) r = 0 := by
            ext ξ; simp [spatialDiff_apply]
          rw [hke_eq,
            spatialDiff_add (differentiableAt_const _) ((hw_d.fun_pow 2).const_mul _),
            spatialDiff_const_mul (P.sigma ^ 2 / 2) (hw_d.fun_pow 2), spatialDiff_sq hw_d,
            smul_smul, hz, zero_add]
          congr 1; ring
        have hmp_sp : spatialDiff (modifiedPressure P p ζ t) r =
            (P.rhoRef / P.froude ^ 2 * ζ t r) • spatialDiff (ζ t) r := by
          rw [hmp_eq,
            spatialDiff_const_mul (P.rhoRef / (2 * P.froude ^ 2)) (hζ_d.fun_pow 2),
            spatialDiff_sq hζ_d, smul_smul]
          congr 1; ring
        rw [hke_sp, hmp_sp]
        ext ξ
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt (hρ_pos t r)]
        ring
      exact ⟨ne_of_gt (hρ_pos t r), contDiffAt_const, hζ_slice, hw_slice,
        differentiableAt_const _, differentiableAt_const _, (hζ_t t r).differentiableAt,
        (hw_t t r).differentiableAt, hζ_md t r, hdζ, hep⟩⟩
  have hEL_perp : SatisfiesComEulerLagrange P (fun s ↦ perpGrad2D (ψ s)) ζ wHat D ρ p univ := by
    have hv_eq : v = fun s ↦ perpGrad2D (ψ s) := by ext s r i; rw [hv_eq_perp s r]
    rwa [← hv_eq]
  have htpv : SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ :=
    satisfiesTpvSystem_of_comEulerLagrange isOpen_univ hEL_perp
      (hψ_cd.of_le (m := 3) le_top).contDiffOn (hρ_cd.of_le (m := 2) le_top).contDiffOn
      (hζ_cd.of_le (m := 3) le_top).contDiffOn (hw_cd.of_le (m := 2) le_top).contDiffOn
      (fun _ _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hflow : IsLagrangianFlow φ v univ := isLagrangianFlow_iff.mpr fun t _ r₀ ↦ by
    refine ⟨?_, ?_⟩
    · simpa [φ, v] using ((hasDerivAt_id t).smul_const (planarBasis 0)).const_add r₀
    · have hfd : ∀ s : ℝ, fderiv ℝ (φ s) r₀ = ContinuousLinearMap.id ℝ PlanarVec := fun s ↦
        ((hasFDerivAt_id r₀).add_const (s • planarBasis 0)).fderiv
      have hdv : fderiv ℝ (v t) (φ t r₀) = 0 := fderiv_const_apply _
      simp only [hfd, hdv, ContinuousLinearMap.zero_comp]
      exact hasDerivAt_const t (ContinuousLinearMap.id ℝ PlanarVec)
  refine ⟨v, φ, ψ, ζ, wHat, wTilde, D, ρ, p, qF, qW, hEL, htpv, hflow, hv_eq_perp, 0, ?_, ?_⟩
  · have hρ0_d := (contDiffAt_slice (t := 0) (r := (0 : PlanarVec))
      hρ_cd.contDiffAt).differentiableAt (by simp)
    have hgrad_ψ : gradient (ψ 0) = fun _ ↦ -planarBasis 1 := by
      ext y i
      have hfd : fderiv ℝ (ψ 0) y = -p₁ := (p₁.hasFDerivAt.neg).fderiv
      rw [gradient_coord, partialSpace_def, hfd]
      fin_cases i <;> simp [p₁, planarBasis_def]
    have hρ0_p1 : partialSpace 1 (ρ 0) 0 = 0.4 * Real.pi := by
      let f1 : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
      have hf1 : HasDerivAt f1 (0.2 * (Real.cos (2 * Real.pi * 0) * (2 * Real.pi))) 0 := by
        have hs := (Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
        exact (((hs.const_mul 0.2).const_add 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hcomp := hf1.comp_hasFDerivAt (0 : PlanarVec) p₁.hasFDerivAt
      rw [partialSpace_def, show ρ 0 = f1 ∘ p₁ from rfl, hcomp.fderiv, _root_.smul_apply]
      simp [p₁, planarBasis_def]; ring
    rw [show qF 0 0 = fluidTpv (ρ 0) (ψ 0) 0 from rfl, fluidTpv_apply, divRhoGrad_apply,
      hgrad_ψ, pointwiseDiv_smul hρ0_d (differentiableAt_const _), pointwiseDiv_const, mul_zero,
      add_zero, inner_neg_right, inner_planarVec_eq, gradient_coord, gradient_coord]
    simp only [planarBasis_apply_same, planarBasis_apply_ne (by decide : (1 : Fin 2) ≠ 0), hρ0_p1,
      mul_zero, zero_add, mul_one, neg_ne_zero]
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  · let C : ℝ := P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2)
    have hC_pos : 0 < C :=
      div_pos P.hrhoRef (mul_pos (sq_pos_of_ne_zero P.hsigma) (sq_pos_of_ne_zero P.hfroude))
    let g : ℝ → ℝ := fun r₁ ↦ Real.sqrt (C * (1 + 0.2 * Real.sin (2 * Real.pi * r₁)))
    have hg_eq : ∀ r₁ : ℝ, (1 + 0.2 * Real.sin (2 * Real.pi * r₁)) * Ω r₁ = g r₁ := fun r₁ ↦ by
      refine (sq_eq_sq₀ (mul_nonneg (le_of_lt (hρ1_pos r₁)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).mp ?_
      rw [mul_pow, hΩ_sq r₁, Real.sq_sqrt (mul_nonneg (le_of_lt hC_pos) (le_of_lt (hρ1_pos r₁)))]
      have hne : 1 + 0.2 * Real.sin (2 * Real.pi * r₁) ≠ 0 := ne_of_gt (hρ1_pos r₁)
      simp only [C]; field_simp [P.hsigma, P.hfroude, hne]
    have hg_deriv : HasDerivAt g ((1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi))) 0 := by
      have hs := (Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      have hin := ((hs.const_mul 0.2).const_add 1).const_mul C
      have hsq := (Real.hasDerivAt_sqrt (by simpa using ne_of_gt hC_pos)).comp (0 : ℝ) hin
      refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Function.comp_apply, mul_zero, Real.sin_zero, Real.cos_zero]
      ring
    have hw0_eq : wTilde 0 = fun y : PlanarVec ↦ g (y 1) * Real.cos (2 * Real.pi * y 0) := by
      funext y
      simp only [wTilde, ρ, wHat, θ, mul_zero, sub_zero, zero_add, ← mul_assoc, hg_eq (y 1)]
    have hcos_x : HasFDerivAt (fun y : PlanarVec ↦ Real.cos (2 * Real.pi * y 0))
        (0 : PlanarVec →L[ℝ] ℝ) 0 := by
      have hs := (Real.hasDerivAt_cos (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      have hc := hs.comp_hasFDerivAt (0 : PlanarVec) p₀.hasFDerivAt
      simpa [Function.comp_def, p₀] using hc
    have hg_x : HasFDerivAt (fun y : PlanarVec ↦ g (y 1))
        (((1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi))) • p₁) 0 := by
      have hc := hg_deriv.comp_hasFDerivAt (0 : PlanarVec) p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have hw_p1 : partialSpace 1 (wTilde 0) 0 =
        (1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi)) := by
      rw [partialSpace_def, hw0_eq, (hg_x.fun_mul hcos_x).fderiv]
      simp [p₁, planarBasis_def]
    have hζ_p1 : partialSpace 1 (ζ 0) 0 = 0 := by
      rw [partialSpace_def, (hζ_x 0 0).fderiv]; simp [p₀, p₁, planarBasis_def]
    have hζ_p0' : partialSpace 0 (ζ 0) 0 = 2 * Real.pi := by
      rw [hζ_p0 0 0]; simp [θ]
    have hζ_d0 : DifferentiableAt ℝ (ζ 0) 0 := (hζ_x 0 0).differentiableAt
    have hw_d0 : DifferentiableAt ℝ (wTilde 0) 0 := by
      rw [hw0_eq]; exact hg_x.differentiableAt.fun_mul hcos_x.differentiableAt
    rw [show qW 0 0 = waveTpv P (wTilde 0) (ζ 0) 0 from rfl, waveTpv_apply,
      jacobian2D_const_mul_left (P.sigma ^ 2) hw_d0, jacobian2D_eq_partials, hζ_p1, hζ_p0',
      hw_p1, mul_zero, zero_sub]
    have hval_pos : 0 < P.sigma ^ 2 * ((1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi)) *
        (2 * Real.pi)) :=
      mul_pos (sq_pos_of_ne_zero P.hsigma)
        (mul_pos (mul_pos (one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hC_pos)))
          (mul_pos hC_pos (mul_pos (by norm_num) Real.pi_pos))) (mul_pos two_pos Real.pi_pos))
    linarith

end Papers.arxiv_2202_04446
