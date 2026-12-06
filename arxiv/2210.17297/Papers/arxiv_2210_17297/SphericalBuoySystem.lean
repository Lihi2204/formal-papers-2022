module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "Dynamic modeling of the motions of variable-shape wave energy converters", arXiv:2210.17297,
   https://arxiv.org/abs/2210.17297, DOI: https://doi.org/10.1016/j.rser.2022.113070. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17297.LagrangianMechanics
public import Papers.arxiv_2210_17297.ReynoldsAveraging
public import Papers.arxiv_2210_17297.ShellEnergies

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# End-to-End Spherical VSB WEC Synthesis, Panel Reynolds Averaging, and Joint Non-Vacuity

Connects the continuum shell energy integrals (`ShellEnergies`), panel hydrodynamic operators
(`Hydrodynamics`), variational and Cummins equations of motion (`LagrangianMechanics`), and
continuous-time Reynolds-averaged one-way FSI formulation (`ReynoldsAveraging`) of Mohamed A.
Shabara and Ossama Abdelkhalik, *Dynamic modeling of the motions of variable-shape wave energy
converters*, `arXiv:2210.17297v1`, under standard Lean axioms.

## Main declarations

* `discreteLagrangian_sphericalDeformationBasis_eq_energy_diff`,
  `satisfiesDiscreteEulerLagrange_spherical_iff`: continuum-to-discrete Lagrangian identity and
  unconditional Euler–Lagrange equivalence on spherical shell Rayleigh–Ritz matrices.
* `sphericalHeaveModalMass`, `sphericalHeaveModalDamping`, `sphericalHeaveModalStiffness`,
  `sphericalHeaveModalMass_posDef`, `sphericalHeaveModalDamping_posSemidef`,
  `sphericalHeaveModalStiffness_posSemidef`,
  `not_exists_unnormalizedIntegralLimit_sphericalHeaveModalMass`: concrete $4 \times 4$ structural
  matrices for the 3-mode flexible spherical buoy, positive definiteness, and divergence of the
  unnormalized Reynolds integral on the buoy's structural mass matrix.
* `averagedIrregularExcitation_eq_irregularExcitationForce`,
  `averagedRadiationConv_eq_irregularRadiationForce`,
  `averagedRadiationDiscrete_eq_irregularRadiationForceDiscrete`,
  `hasTimeAverage_effectiveMass_panel_fsb`, `hasTimeAverage_effectiveDamping_panel_fsb`,
  `hasTimeAverage_effectiveStiffness_panel_fsb`, `satisfiesTwoWayFSIRegular_const_iff_oneWay`,
  `satisfiesTwoWayFSIIrregular_const_iff_oneWay`: exact bridges between panel hydrodynamic forces,
  two-way FSI operators, and Reynolds-averaged one-way FSI operators around the fixed-shape buoy
  baseline.
* `ptoHarvestedEnergy_harmonic_period`, `exists_nondegenerate_spherical_vsb_solution`: closed-form
  passive PTO harvested energy over a wave period and joint non-vacuity on the concrete 4-DoF
  ($N = 3$) flexible spherical buoy with submerged lower-hemisphere panels.

## Source correspondence

* `Main_File.tex` (`arXiv:2210.17297v1`):
  - Sections 2.3, 2.4, & 3: `discreteLagrangian_sphericalDeformationBasis_eq_energy_diff`,
    `satisfiesDiscreteEulerLagrange_spherical_iff`, `sphericalHeaveModalMass`.
  - Sections 4.3, 5, 6, & 8.2 (`\label{eq:99_3}`,
    lines 902–925, 1074–1077): `averagedIrregularExcitation_eq_irregularExcitationForce`,
    `averagedRadiationConv_eq_irregularRadiationForce`, `hasTimeAverage_effectiveMass_panel_fsb`,
    `hasTimeAverage_effectiveDamping_panel_fsb`, `hasTimeAverage_effectiveStiffness_panel_fsb`,
    `satisfiesTwoWayFSIRegular_const_iff_oneWay`, `satisfiesTwoWayFSIIrregular_const_iff_oneWay`.
  - Sections 5, 6, & 8:
    `ptoHarvestedEnergy_harmonic_period`, `exists_nondegenerate_spherical_vsb_solution`.

## Formalization Notes

* Strengthens the unnormalized Reynolds-integral counterexample (`Main_File.tex:904–906`) directly
  to the $4 \times 4$ spherical VSB heave-modal structural mass matrix
  `sphericalHeaveModalMass ρ h r ν h_s r_s`
  (`not_exists_unnormalizedIntegralLimit_sphericalHeaveModalMass`).
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped Real Topology Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_17297

/-! ### 1. Continuum-to-Discrete Spherical Shell Lagrangian & Structural Matrices -/

/-- Exact continuum-to-discrete Lagrangian identity on `sphericalDeformationBasis ν 0 r`: for
`-1 < ν < 1` and `r ≠ 0`, subtracting the continuum shell membrane-plus-gravity potential energy
`totalPotentialEnergy` from the constrained-rotation surface kinetic energy `totalKineticEnergy`
yields `discreteLagrangian` with `shellMass`, `elasticMassMatrix`, and `elasticStiffnessMatrix`. -/
theorem discreteLagrangian_sphericalDeformationBasis_eq_energy_diff
    {ν r : ℝ} (hν_gt : -1 < ν) (hν_lt : ν < 1) (hr : r ≠ 0) (ρ E h g : ℝ)
    (r_sa dr_sa dη η : Fin 3 → ℝ) :
    let B := sphericalDeformationBasis ν 0 r
    totalKineticEnergy ρ h r
        (fun φ θ ↦ dr_sa + frameTransformSE φ θ *ᵥ shellDeformationVec B dη φ) -
      totalPotentialEnergy E h ν r (shellMass ρ h r) g
        (meridionalStrain r (meridionalDisp B η) (radialDisp B η))
        (circumferentialStrain r (meridionalDisp B η) (radialDisp B η)) r_sa =
      discreteLagrangian (shellMass ρ h r) g (elasticMassMatrix ρ h r B)
        (elasticStiffnessMatrix E h ν B) r_sa η dr_sa dη := by
  intro B
  rw [totalKineticEnergy_sphericalDeformationBasis_zero_thickness hν_gt hν_lt ρ h r dr_sa dη,
    totalPotentialEnergy_def,
    shellStrainEnergyIntegral_eq_quadForm_sphericalDeformationBasis E h ν hr ν 0 r η,
    translationalKineticEnergy_def, translationalMassMatrix_def,
    gravitationalPotentialEnergy_def, discreteLagrangian_def]
  ring

/-- On any modal basis `B`, the variational Euler–Lagrange predicate
`SatisfiesDiscreteEulerLagrange` with `shellMass ρ h r`, `elasticMassMatrix ρ h r B`, and
`elasticStiffnessMatrix E h ν B` is unconditionally equivalent to
`SatisfiesUnconstrainedUndampedEOM`. -/
theorem satisfiesDiscreteEulerLagrange_spherical_iff {N : ℕ} (ρ E h ν r g : ℝ) (B : ModalBasis N)
    (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa : ℝ → Fin 3 → ℝ) (dη : ℝ → Fin N → ℝ)
    (ddr_sa : ℝ → Fin 3 → ℝ) (ddη : ℝ → Fin N → ℝ) :
    SatisfiesDiscreteEulerLagrange (shellMass ρ h r) g
        (elasticMassMatrix ρ h r B) (elasticStiffnessMatrix E h ν B)
        r_sa η dr_sa dη ddr_sa ddη ↔
      SatisfiesUnconstrainedUndampedEOM (shellMass ρ h r) g
        (elasticMassMatrix ρ h r B) (elasticStiffnessMatrix E h ν B)
        r_sa η dr_sa dη ddr_sa ddη :=
  satisfiesDiscreteEulerLagrange_iff_undamped (shellMass ρ h r) g
    (elasticMassMatrix_isSymm ρ h r B) (elasticStiffnessMatrix_isSymm E h ν B)
    r_sa η dr_sa dη ddr_sa ddη

/-- Concrete $4 \times 4$ heave-modal structural mass matrix $\boldsymbol{M}$ for the 3-mode
flexible spherical buoy (`sphericalDeformationBasis ν h_s r_s`). -/
def sphericalHeaveModalMass (ρ h r ν h_s r_s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  heaveModalMass (shellMass ρ h r) (elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s))

lemma sphericalHeaveModalMass_def (ρ h r ν h_s r_s : ℝ) :
    sphericalHeaveModalMass ρ h r ν h_s r_s =
      heaveModalMass (shellMass ρ h r)
        (elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s)) := by rfl

/-- Symmetry of `sphericalHeaveModalMass`. -/
theorem sphericalHeaveModalMass_isSymm (ρ h r ν h_s r_s : ℝ) :
    (sphericalHeaveModalMass ρ h r ν h_s r_s).IsSymm :=
  heaveModalMass_isSymm (shellMass ρ h r) (elasticMassMatrix_isSymm ρ h r _)

/-- Strict positive definiteness of `sphericalHeaveModalMass` for positive density, thickness, and
radius. -/
theorem sphericalHeaveModalMass_posDef {ρ h r : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hr : 0 < r)
    (ν h_s r_s : ℝ) :
    (sphericalHeaveModalMass ρ h r ν h_s r_s).PosDef :=
  heaveModalMass_posDef (shellMass_pos hρ hh hr)
    (elasticMassMatrix_sphericalDeformationBasis_posDef hρ hh hr ν h_s r_s)

/-- Divergence of the unnormalized Reynolds integral on the $4 \times 4$ spherical VSB structural
mass matrix `sphericalHeaveModalMass ρ h r ν h_s r_s` for positive density, thickness, and
radius. -/
theorem not_exists_unnormalizedIntegralLimit_sphericalHeaveModalMass
    {ρ h r : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hr : 0 < r) (ν h_s r_s : ℝ) :
    ¬ ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      HasUnnormalizedIntegralLimit (fun _ ↦ sphericalHeaveModalMass ρ h r ν h_s r_s) L := by
  apply not_exists_unnormalizedIntegralLimit_const_of_ne_zero
  intro hzero
  have h00 : sphericalHeaveModalMass ρ h r ν h_s r_s 0 0 = 0 := by
    rw [hzero, Matrix.zero_apply]
  rw [sphericalHeaveModalMass_def, heaveModalMass_zero_zero] at h00
  exact (shellMass_pos hρ hh hr).ne' h00

/-- Concrete $4 \times 4$ heave-modal structural Rayleigh proportional damping matrix
$\boldsymbol{D}$ for the 3-mode flexible spherical buoy. -/
def sphericalHeaveModalDamping (d_z α_d β_d ρ E h r ν h_s r_s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  heaveModalDamping d_z
    (proportionalDampingMatrix α_d β_d
      (elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s))
      (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s)))

lemma sphericalHeaveModalDamping_def (d_z α_d β_d ρ E h r ν h_s r_s : ℝ) :
    sphericalHeaveModalDamping d_z α_d β_d ρ E h r ν h_s r_s =
      heaveModalDamping d_z
        (proportionalDampingMatrix α_d β_d
          (elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s))
          (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s))) := by rfl

/-- Positive semidefiniteness of `sphericalHeaveModalDamping` under nonnegative damping multipliers
and physical shell parameters. -/
theorem sphericalHeaveModalDamping_posSemidef
    {d_z α_d β_d ρ E h ν : ℝ} (hd : 0 ≤ d_z) (hα : 0 ≤ α_d) (hβ : 0 ≤ β_d)
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hh : 0 ≤ h) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (r h_s r_s : ℝ) :
    (sphericalHeaveModalDamping d_z α_d β_d ρ E h r ν h_s r_s).PosSemidef := by
  let B := sphericalDeformationBasis ν h_s r_s
  have hleg1 : Continuous (legendrePolar 1) := by
    have h : legendrePolar 1 = Real.cos := funext legendrePolar_one
    rw [h]; exact Real.continuous_cos
  have hleg2 : Continuous (legendrePolar 2) := by
    have h : legendrePolar 2 = fun φ ↦ (3 * Real.cos φ ^ 2 - 1) / 2 := funext legendrePolar_two
    rw [h]
    exact ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
  have hlegD1 : Continuous (legendrePolarDeriv 1) := by
    have h : legendrePolarDeriv 1 = fun φ ↦ -Real.sin φ := funext legendrePolarDeriv_one
    rw [h]; exact Real.continuous_sin.neg
  have hlegD2 : Continuous (legendrePolarDeriv 2) := by
    have h : legendrePolarDeriv 2 = fun φ ↦ -3 * Real.sin φ * Real.cos φ :=
      funext legendrePolarDeriv_two
    rw [h]; exact (continuous_const.mul Real.continuous_sin).mul Real.continuous_cos
  have hPhi (k : Fin 3) : ContinuousOn (B.psiPhi k) (Set.Icc 0 π) := by
    fin_cases k <;> simp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [continuousOn_const, hlegD1.continuousOn, hlegD2.continuousOn]
  have hR (k : Fin 3) : ContinuousOn (B.psiR k) (Set.Icc 0 π) := by
    fin_cases k <;> simp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [continuousOn_const, continuousOn_const.mul hleg1.continuousOn,
      continuousOn_const.mul hleg2.continuousOn]
  exact heaveModalDamping_posSemidef hd
    (proportionalDampingMatrix_posSemidef hα hβ
      (elasticMassMatrix_posSemidef (mul_nonneg hρ hh) r B hPhi hR)
      (elasticStiffnessMatrix_sphericalDeformationBasis_posSemidef hE hh hν_gt hν_lt ν h_s r_s))

/-- Concrete $4 \times 4$ heave-modal structural stiffness matrix $\boldsymbol{K}$ for the 3-mode
flexible spherical buoy. -/
def sphericalHeaveModalStiffness (E h ν ν_s h_s r_s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  heaveModalStiffness (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν_s h_s r_s))

lemma sphericalHeaveModalStiffness_def (E h ν ν_s h_s r_s : ℝ) :
    sphericalHeaveModalStiffness E h ν ν_s h_s r_s =
      heaveModalStiffness (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν_s h_s r_s)) :=
  by rfl

/-- Positive semidefiniteness of `sphericalHeaveModalStiffness` for `0 ≤ E`, `0 ≤ h`, and
`-1 < ν < 1`. -/
theorem sphericalHeaveModalStiffness_posSemidef {E h ν : ℝ} (hE : 0 ≤ E) (hh : 0 ≤ h)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (ν_s h_s r_s : ℝ) :
    (sphericalHeaveModalStiffness E h ν ν_s h_s r_s).PosSemidef :=
  heaveModalStiffness_posSemidef
    (elasticStiffnessMatrix_sphericalDeformationBasis_posSemidef hE hh hν_gt hν_lt ν_s h_s r_s)

/-! ### 2. Two-Way to One-Way Panel Reynolds Averaging & Force Bridges -/

/-- Exact agreement between `averagedIrregularExcitation` and `irregularExcitationForce` evaluated
on an averaged complex excitation coefficient array `barEx`. -/
@[simp, grind =]
theorem averagedIrregularExcitation_eq_irregularExcitationForce {N_w N : ℕ}
    (barEx : Fin N_w → Fin (N + 1) → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    averagedIrregularExcitation barEx η_amp ω φ_hat t =
      irregularExcitationForce barEx η_amp ω φ_hat t := by rfl

/-- Exact agreement between the vector-valued `averagedRadiationConv` and coordinatewise
`irregularRadiationForce` whenever each panel convolution integrand is interval-integrable on
`0..t`. -/
theorem averagedRadiationConv_eq_irregularRadiationForce {m_p d : ℕ}
    (barK : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ) (dx : ℝ → Fin d → ℝ) (t : ℝ)
    (hint : ∀ i j, IntervalIntegrable (fun τ ↦ (barK i (t - τ) *ᵥ dx τ) j) volume 0 t) :
    averagedRadiationConv barK dx t = irregularRadiationForce barK dx t := by
  ext j
  rw [averagedRadiationConv_def, irregularRadiationForce_def]
  simp only [Pi.neg_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : IntervalIntegrable (fun τ ↦ barK i (t - τ) *ᵥ dx τ) volume 0 t := by
    rw [intervalIntegrable_iff]
    exact integrable_pi_iff.mpr fun k ↦ (intervalIntegrable_iff.mp (hint i k))
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).intervalIntegral_comp_comm
    hi).symm

/-- Exact agreement between `averagedRadiationDiscrete` on `n_steps` uniform steps of size `Δt` and
`irregularRadiationForceDiscrete` on the sample grid `fun k : Fin n_steps ↦ (k : ℝ) * Δt`. -/
theorem averagedRadiationDiscrete_eq_irregularRadiationForceDiscrete {m_p d : ℕ}
    (barK : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ) (dx : ℝ → Fin d → ℝ)
    (n_steps : ℕ) (Δt t : ℝ) :
    averagedRadiationDiscrete barK dx n_steps Δt t =
      irregularRadiationForceDiscrete barK dx (fun k : Fin n_steps ↦ (k : ℝ) * Δt) Δt t := by
  rw [averagedRadiationDiscrete_def, irregularRadiationForceDiscrete_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ Δt • (barK i (t - (k : ℝ) * Δt) *ᵥ dx ((k : ℝ) * Δt))) n_steps).symm

private lemma hasTimeAverage_const_add_fsb_harmonic {N : ℕ} {ι : Type*}
    (M₀ M_FSB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ q ∈ s, ω q ≠ 0) (φ₀ : ι → ℝ)
    (A_m B_m : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasTimeAverage
      (fun t ↦ M₀ + (M_FSB + ∑ q ∈ s,
        (Real.cos (ω q * t + φ₀ q) • A_m q + Real.sin (ω q * t + φ₀ q) • B_m q)))
      (M₀ + M_FSB) := by
  have hcont : Continuous fun t : ℝ ↦ M_FSB +
      ∑ q ∈ s, (Real.cos (ω q * t + φ₀ q) • A_m q + Real.sin (ω q * t + φ₀ q) • B_m q) :=
    continuous_const.add (continuous_finsetSum s fun q _ ↦
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const).add
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const))
  exact hasTimeAverage_const_add M₀
    (hasTimeAverage_fsb_matrix_add_harmonic_sum M_FSB s ω hω φ₀ A_m B_m)
    (fun T _ ↦ hcont.intervalIntegrable 0 T)

/-- When the generalized panel added-mass matrix oscillates as a finite sum of nonzero-frequency
harmonics around the initial undeformed fixed-shape buoy matrix `addedMassMatrix B panels₀ p_amc₀`,
the Reynolds time average of `effectiveMass M M_inf` equals
`M + addedMassMatrix B panels₀ p_amc₀`. -/
theorem hasTimeAverage_effectiveMass_panel_fsb {m_p N : ℕ} {ι : Type*}
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (B : ModalBasis N)
    (panels₀ : Fin m_p → SurfacePanel) (p_amc₀ : Fin m_p → ℝ)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ q ∈ s, ω q ≠ 0) (φ₀ : ι → ℝ)
    (A_m B_m : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasTimeAverage
      (effectiveMass M fun t ↦ addedMassMatrix B panels₀ p_amc₀ +
        ∑ q ∈ s, (Real.cos (ω q * t + φ₀ q) • A_m q + Real.sin (ω q * t + φ₀ q) • B_m q))
      (M + addedMassMatrix B panels₀ p_amc₀) := by
  rw [funext (effectiveMass_def M _)]
  exact hasTimeAverage_const_add_fsb_harmonic M (addedMassMatrix B panels₀ p_amc₀) s ω hω φ₀ A_m B_m

/-- When the generalized panel radiation-damping matrix oscillates as a finite sum of
nonzero-frequency harmonics around `radiationDampingMatrix B panels₀ p_rdc₀`, the Reynolds time
average of `effectiveDamping D D_r` equals `D + radiationDampingMatrix B panels₀ p_rdc₀`. -/
theorem hasTimeAverage_effectiveDamping_panel_fsb {m_p N : ℕ} {ι : Type*}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (B : ModalBasis N)
    (panels₀ : Fin m_p → SurfacePanel) (p_rdc₀ : Fin m_p → ℝ)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ q ∈ s, ω q ≠ 0) (φ₀ : ι → ℝ)
    (A_d B_d : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasTimeAverage
      (effectiveDamping D fun t ↦ radiationDampingMatrix B panels₀ p_rdc₀ +
        ∑ q ∈ s, (Real.cos (ω q * t + φ₀ q) • A_d q + Real.sin (ω q * t + φ₀ q) • B_d q))
      (D + radiationDampingMatrix B panels₀ p_rdc₀) := by
  rw [funext (effectiveDamping_def D _)]
  exact hasTimeAverage_const_add_fsb_harmonic D (radiationDampingMatrix B panels₀ p_rdc₀)
    s ω hω φ₀ A_d B_d

/-- When the generalized panel hydrostatic-stiffness matrix oscillates as a finite sum of
nonzero-frequency harmonics around `hydrostaticStiffnessMatrix ρ_w g B panels₀`, the Reynolds time
average of `effectiveStiffness K K_h` equals `K + hydrostaticStiffnessMatrix ρ_w g B panels₀`. -/
theorem hasTimeAverage_effectiveStiffness_panel_fsb {m_p N : ℕ} {ι : Type*}
    (K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (ρ_w g : ℝ) (B : ModalBasis N)
    (panels₀ : Fin m_p → SurfacePanel)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ q ∈ s, ω q ≠ 0) (φ₀ : ι → ℝ)
    (A_k B_k : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasTimeAverage
      (effectiveStiffness K fun t ↦ hydrostaticStiffnessMatrix ρ_w g B panels₀ +
        ∑ q ∈ s, (Real.cos (ω q * t + φ₀ q) • A_k q + Real.sin (ω q * t + φ₀ q) • B_k q))
      (K + hydrostaticStiffnessMatrix ρ_w g B panels₀) := by
  rw [funext (effectiveStiffness_def K _)]
  exact hasTimeAverage_const_add_fsb_harmonic K (hydrostaticStiffnessMatrix ρ_w g B panels₀)
    s ω hω φ₀ A_k B_k

/-- Replacing the time-varying hydrodynamic matrices in `SatisfiesTwoWayFSIRegular` by constant
Reynolds-averaged matrices `(barM_inf, barD_r, barK_h)` yields `SatisfiesOneWayFSIRegular`. -/
theorem satisfiesTwoWayFSIRegular_const_iff_oneWay {d : ℕ}
    (M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesTwoWayFSIRegular M D K (fun _ ↦ barM_inf) (fun _ ↦ barD_r) (fun _ ↦ barK_h)
        barQ_c barQ_ext Q_pto x dx ddx ↔
      SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx := by
  simp only [satisfiesTwoWayFSIRegular_iff, satisfiesOneWayFSIRegular_iff,
    effectiveMass_def, effectiveDamping_def, effectiveStiffness_def]

/-- Replacing the time-varying hydrodynamic matrices in `SatisfiesTwoWayFSIIrregular` by constant
Reynolds-averaged matrices `(barM_inf, barK_h)` yields `SatisfiesOneWayFSIIrregular`. -/
theorem satisfiesTwoWayFSIIrregular_const_iff_oneWay {d : ℕ}
    (M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesTwoWayFSIIrregular M D K (fun _ ↦ barM_inf) (fun _ ↦ barK_h)
        barQ_c barQ_ext barQ_rad Q_pto x dx ddx ↔
      SatisfiesOneWayFSIIrregular M D K barM_inf barK_h
        barQ_c barQ_ext barQ_rad Q_pto x dx ddx := by
  simp only [satisfiesTwoWayFSIIrregular_iff, satisfiesOneWayFSIIrregular_iff,
    effectiveMass_def, effectiveStiffness_def]

/-! ### 3. Closed-Form Harmonic PTO Energy & Concrete $N = 3$ Spherical VSB Non-Vacuity -/

private lemma trig_two_period_sin_cos {ω : ℝ} (hω : ω ≠ 0) :
    Real.sin (2 * ω * (2 * π / |ω|)) = 0 ∧ Real.cos (2 * ω * (2 * π / |ω|)) = 1 := by
  have h4pi : Real.sin (4 * π) = 0 ∧ Real.cos (4 * π) = 1 := by
    rw [show (4 * π : ℝ) = 2 * π + 2 * π by ring, Real.sin_add_two_pi, Real.cos_add_two_pi,
      Real.sin_two_pi, Real.cos_two_pi]
    exact ⟨rfl, rfl⟩
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg]
    have harg : 2 * ω * (2 * π / -ω) = -(4 * π) := by field_simp [hneg.ne']; ring
    rw [harg, Real.sin_neg, Real.cos_neg, h4pi.1, h4pi.2, neg_zero]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl hω
  · rw [abs_of_pos hpos]
    have harg : 2 * ω * (2 * π / ω) = 4 * π := by field_simp [hpos.ne']; ring
    rw [harg]
    exact h4pi

private lemma integral_sin_sq_period {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * π / |ω|), Real.sin (ω * t) ^ 2 = π / |ω| := by
  let P : ℝ → ℝ := fun t ↦ t / 2 - Real.sin (2 * ω * t) / (4 * ω)
  have hderiv (t : ℝ) : HasDerivAt P (Real.sin (ω * t) ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      (hlin.sin).div_const (4 * ω)
    refine (((hasDerivAt_id t).div_const 2).sub hsin).congr_deriv ?_
    have hc : Real.cos (2 * ω * t) * (2 * ω) / (4 * ω) = Real.cos (2 * (ω * t)) / 2 := by
      field_simp [hω]; ring
    rw [hc, Real.cos_two_mul]
    linear_combination -Real.cos_sq_add_sin_sq (ω * t)
  have hcont : Continuous (fun t ↦ Real.sin (ω * t) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [P, mul_zero, Real.sin_zero, zero_div, sub_zero, (trig_two_period_sin_cos hω).1]
  ring

private lemma integral_cos_sq_period {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * π / |ω|), Real.cos (ω * t) ^ 2 = π / |ω| := by
  let P : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω)
  have hderiv (t : ℝ) : HasDerivAt P (Real.cos (ω * t) ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω * s) / (4 * ω))
        (Real.cos (2 * ω * t) * (2 * ω) / (4 * ω)) t :=
      (hlin.sin).div_const (4 * ω)
    refine (((hasDerivAt_id t).div_const 2).add hsin).congr_deriv ?_
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
    field_simp [hω]
    ring
  have hcont : Continuous (fun t ↦ Real.cos (ω * t) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [P, mul_zero, Real.sin_zero, zero_div, add_zero, (trig_two_period_sin_cos hω).1]
  ring

private lemma integral_sin_mul_cos_period {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * π / |ω|), Real.sin (ω * t) * Real.cos (ω * t) = 0 := by
  let P : ℝ → ℝ := fun t ↦ -Real.cos (2 * ω * t) / (4 * ω)
  have hderiv (t : ℝ) : HasDerivAt P (Real.sin (ω * t) * Real.cos (ω * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    refine (((hlin.cos).neg).div_const (4 * ω)).congr_deriv ?_
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
    field_simp [hω]
    ring
  have hcont : Continuous (fun t ↦ Real.sin (ω * t) * Real.cos (ω * t)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [P, mul_zero, Real.cos_zero, (trig_two_period_sin_cos hω).2, sub_self]

/-- Closed-form passive PTO mechanical energy harvested over one full wave period `2 * π / |ω|`
under harmonic heave displacement $z(t) = A \cos(\omega t)$ ($\dot{z}(t) = -A\omega\sin(\omega t)$)
with `ω ≠ 0`: `ptoHarvestedEnergy c (fun t ↦ -A * ω * Real.sin (ω * t)) (2 * π / |ω|) =
c * A ^ 2 * |ω| * π`. -/
theorem ptoHarvestedEnergy_harmonic_period (c A : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ptoHarvestedEnergy c (fun t ↦ -A * ω * Real.sin (ω * t)) (2 * π / |ω|) =
      c * A ^ 2 * |ω| * π := by
  rw [ptoHarvestedEnergy_def]
  have hrew : (fun t ↦ ptoPower c (-A * ω * Real.sin (ω * t))) =
      fun t ↦ (c * A ^ 2 * ω ^ 2) * Real.sin (ω * t) ^ 2 := by
    ext t; rw [ptoPower_eq_mul_sq]; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_sq_period hω]
  have habs_ne : |ω| ≠ 0 := abs_ne_zero.mpr hω
  rw [show ω ^ 2 = |ω| ^ 2 from (sq_abs ω).symm]
  field_simp [habs_ne]

private lemma vsbExcitationConv_harmonic_kernel {d : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (a b : Fin d → ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) :
    let T := 2 * π / |ω|
    let H_ext : ℝ → Fin d → ℝ := fun τ j ↦
      Set.indicator (Set.Ioc 0 T)
        (fun s ↦ (|ω| / π) * (a j * Real.cos (ω * s) + b j * Real.sin (ω * s))) τ
    vsbExcitationConv H_ext (fun s _ ↦ Real.cos (ω * s)) x t =
      Real.cos (ω * t) • a + Real.sin (ω * t) • b := by
  intro T H_ext
  have hT : 0 ≤ T := div_nonneg (by positivity) (abs_nonneg ω)
  have habs_ne : |ω| ≠ 0 := abs_ne_zero.mpr hω
  ext j
  rw [vsbExcitationConv_apply]
  have hind : (fun τ ↦ H_ext τ j * Real.cos (ω * (t - τ))) =
      Set.indicator (Set.Ioc 0 T) (fun τ ↦
        (|ω| / π) * (a j * Real.cos (ω * τ) + b j * Real.sin (ω * τ)) *
          Real.cos (ω * (t - τ))) := by
    ext τ
    by_cases hτ : τ ∈ Set.Ioc 0 T <;> simp [H_ext, hτ]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hT]
  have hexp : (fun τ ↦ (|ω| / π) * (a j * Real.cos (ω * τ) + b j * Real.sin (ω * τ)) *
      Real.cos (ω * (t - τ))) =
      fun τ ↦
        (((|ω| / π) * a j * Real.cos (ω * t)) * Real.cos (ω * τ) ^ 2 +
          ((|ω| / π) * b j * Real.sin (ω * t)) * Real.sin (ω * τ) ^ 2) +
        ((|ω| / π) * (a j * Real.sin (ω * t) + b j * Real.cos (ω * t))) *
          (Real.sin (ω * τ) * Real.cos (ω * τ)) := by
    ext τ
    rw [show ω * (t - τ) = ω * t - ω * τ by ring, Real.cos_sub]
    ring
  have hcc : Continuous (fun τ ↦ Real.cos (ω * τ) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  have hss : Continuous (fun τ ↦ Real.sin (ω * τ) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have hsc : Continuous (fun τ ↦ Real.sin (ω * τ) * Real.cos (ω * τ)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hi1 :=
    (hcc.const_mul ((|ω| / π) * a j * Real.cos (ω * t))).intervalIntegrable (μ := volume) 0 T
  have hi2 :=
    (hss.const_mul ((|ω| / π) * b j * Real.sin (ω * t))).intervalIntegrable (μ := volume) 0 T
  have hi3 := (hsc.const_mul
    ((|ω| / π) * (a j * Real.sin (ω * t) + b j * Real.cos (ω * t)))).intervalIntegrable
      (μ := volume) 0 T
  rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_period hω, integral_sin_sq_period hω,
    integral_sin_mul_cos_period hω]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
  field_simp [habs_ne, Real.pi_ne_zero]

/-- Joint intended-domain non-vacuity on the concrete 4-DoF ($N = 3$) flexible spherical VSB WEC
with `sphericalDeformationBasis ν h r` and a submerged lower-hemisphere `sphericalPanel` mesh at
$\phi = 2\pi / 3$: for any positive shell parameters (`ρ, h, r, E > 0`, `-1 < ν < 1`), nonnegative
structural damping (`d_z, α_d, β_d ≥ 0`), positive fluid density/gravity/panel area (`ρ_w, g,
A_panel > 0`), positive passive PTO damping (`c_pto > 0`), and nonzero wave frequency (`ω ≠ 0`),
there exist a causal finite-support wave excitation kernel `H_ext`, monochromatic wave elevation
`η_wave(s, _) = cos(ω s)`, and a smooth multi-mode trajectory `(x, dx, ddx)` such that jointly:
1. the $4 \times 4$ structural mass matrix `M` and $3 \times 3$ elastic stiffness matrix `K_ee` are
   strictly positive definite, while `D` and `K` are positive semidefinite;
2. the submerged-panel hydrostatic stiffness matrix `K_h` has strictly positive heave restoring
   entry `0 < K_h 0 0` and is genuinely non-symmetric (`¬ K_h.IsSymm`);
3. heave (`k = 0`), radial breathing (`k = 1`), $n = 1$ spheroidal membrane (`k = 2`), and $n = 2$
   membrane (`k = 3`) coordinates are all simultaneously active (`∀ k, x 0 k ≠ 0`);
4. the passive PTO harvests strictly positive mechanical energy over one wave period `2 * π / |ω|`,
   and the wave excitation `Q_ext` has zero Reynolds time average;
5. `(x, dx, ddx)` simultaneously satisfies `SatisfiesOneWayFSIRegular`,
   `SatisfiesTwoWayFSIRegular`, and `SatisfiesVSBCummins`, while refuting
   `SatisfiesVSBCumminsPrinted`. -/
theorem exists_nondegenerate_spherical_vsb_solution
    {ρ h r E ν d_z α_d β_d ρ_w g A_panel c_pto ω : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hr : 0 < r) (hE : 0 < E)
    (hν_gt : -1 < ν) (hν_lt : ν < 1)
    (hd : 0 ≤ d_z) (hα : 0 ≤ α_d) (hβ : 0 ≤ β_d)
    (hρw : 0 < ρ_w) (hg : 0 < g) (hAp : 0 < A_panel)
    (hc : 0 < c_pto) (hω : ω ≠ 0) (p_amc p_rdc : ℝ) :
    let B := sphericalDeformationBasis ν h r
    let panels : Fin 1 → SurfacePanel := fun _ ↦ sphericalPanel A_panel (2 * π / 3) 0
    let M := sphericalHeaveModalMass ρ h r ν h r
    let D := sphericalHeaveModalDamping d_z α_d β_d ρ E h r ν h r
    let K := sphericalHeaveModalStiffness E h ν ν h r
    let M_inf := addedMassMatrix B panels (fun _ ↦ p_amc)
    let D_r := radiationDampingMatrix B panels (fun _ ↦ p_rdc)
    let K_h := hydrostaticStiffnessMatrix ρ_w g B panels
    ∃ (Q_ext x dx ddx : ℝ → Fin 4 → ℝ) (H_ext : ℝ → Fin 4 → ℝ)
      (η_wave : ℝ → (Fin 4 → ℝ) → ℝ),
      M.PosDef ∧
      (elasticStiffnessMatrix E h ν B).PosDef ∧
      D.PosSemidef ∧
      K.PosSemidef ∧
      0 < K_h 0 0 ∧
      ¬ K_h.IsSymm ∧
      (∀ k : Fin 4, x 0 k ≠ 0) ∧
      0 < ptoHarvestedEnergy c_pto (fun t ↦ dx t 0) (2 * π / |ω|) ∧
      HasTimeAverage Q_ext 0 ∧
      SatisfiesOneWayFSIRegular M D K M_inf D_r K_h 0 Q_ext
        (fun t ↦ ptoGeneralizedForce 3 c_pto (dx t 0)) x dx ddx ∧
      SatisfiesTwoWayFSIRegular M D K (fun _ ↦ M_inf) (fun _ ↦ D_r) (fun _ ↦ K_h) 0 Q_ext
        (fun t ↦ ptoGeneralizedForce 3 c_pto (dx t 0)) x dx ddx ∧
      SatisfiesVSBCummins M (D + D_r) K (fun _ ↦ M_inf) 0 H_ext η_wave 0
        (fun t ↦ -(K_h *ᵥ x t)) (fun t ↦ ptoGeneralizedForce 3 c_pto (dx t 0)) x dx ddx ∧
      ¬ SatisfiesVSBCumminsPrinted M (D + D_r) K (fun _ ↦ M_inf) 0 H_ext η_wave 0
        (fun t ↦ -(K_h *ᵥ x t)) (fun t ↦ ptoGeneralizedForce 3 c_pto (dx t 0)) x dx ddx := by
  intro B panels M D K M_inf D_r K_h
  let v₁ : Fin 4 → ℝ := fun _ ↦ 1
  let x : ℝ → Fin 4 → ℝ := fun t k ↦ Real.cos (ω * t) * v₁ k
  let dx : ℝ → Fin 4 → ℝ := fun t k ↦ -ω * Real.sin (ω * t) * v₁ k
  let ddx : ℝ → Fin 4 → ℝ := fun t k ↦ -(ω ^ 2) * Real.cos (ω * t) * v₁ k
  let Q_pto : ℝ → Fin 4 → ℝ := fun t ↦ ptoGeneralizedForce 3 c_pto (dx t 0)
  let A_cos : Fin 4 → ℝ := -(ω ^ 2) • ((M + M_inf) *ᵥ v₁) + (K + K_h) *ᵥ v₁
  let B_sin : Fin 4 → ℝ := (-ω) • ((D + D_r) *ᵥ v₁) - Fin.cons (c_pto * ω) 0
  let Q_ext : ℝ → Fin 4 → ℝ := fun t ↦ Real.cos (ω * t) • A_cos + Real.sin (ω * t) • B_sin
  let T := 2 * π / |ω|
  let H_ext : ℝ → Fin 4 → ℝ := fun τ j ↦
    Set.indicator (Set.Ioc 0 T)
      (fun s ↦ (|ω| / π) * (A_cos j * Real.cos (ω * s) + B_sin j * Real.sin (ω * s))) τ
  let η_wave : ℝ → (Fin 4 → ℝ) → ℝ := fun s _ ↦ Real.cos (ω * s)
  have hQ_eq (t : ℝ) :
      Q_ext t = ((M + M_inf) *ᵥ ddx t + (D + D_r) *ᵥ dx t + (K + K_h) *ᵥ x t) - Q_pto t := by
    have hx_smul : x t = Real.cos (ω * t) • v₁ := rfl
    have hdx_smul : dx t = (-ω * Real.sin (ω * t)) • v₁ := rfl
    have hddx_smul : ddx t = (-(ω ^ 2) * Real.cos (ω * t)) • v₁ := rfl
    rw [hx_smul, hdx_smul, hddx_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Q_ext, A_cos, B_sin, Q_pto, dx, v₁, ptoGeneralizedForce_zero, Fin.cons_zero,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Q_ext, A_cos, B_sin, Q_pto, ptoGeneralizedForce_succ, Fin.cons_succ,
        Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hdx_deriv (t : ℝ) (k : Fin 4) : HasDerivAt (fun s ↦ x s k) (dx t k) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact ((hlin.cos).mul_const (v₁ k)).congr_deriv (by dsimp [dx]; ring)
  have hddx_deriv (t : ℝ) (k : Fin 4) : HasDerivAt (fun s ↦ dx s k) (ddx t k) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact (((hlin.sin).const_mul (-ω)).mul_const (v₁ k)).congr_deriv (by dsimp [ddx]; ring)
  have hone : SatisfiesOneWayFSIRegular M D K M_inf D_r K_h 0 Q_ext Q_pto x dx ddx := by
    refine ⟨hdx_deriv, hddx_deriv, fun t ↦ ?_⟩
    rw [hQ_eq t]; simp only [Pi.zero_apply, zero_add]; abel
  have htwo : SatisfiesTwoWayFSIRegular M D K (fun _ ↦ M_inf) (fun _ ↦ D_r) (fun _ ↦ K_h)
      0 Q_ext Q_pto x dx ddx :=
    (satisfiesTwoWayFSIRegular_const_iff_oneWay M D K M_inf D_r K_h 0 Q_ext Q_pto x dx ddx).mpr
      hone
  have hvsb : SatisfiesVSBCummins M (D + D_r) K (fun _ ↦ M_inf) 0 H_ext η_wave 0
      (fun t ↦ -(K_h *ᵥ x t)) Q_pto x dx ddx := by
    refine (satisfiesVSBCummins_iff_twoWayRegular M (D + D_r) K (fun _ ↦ M_inf) 0
      (fun _ ↦ K_h) 0 H_ext η_wave 0 (fun t ↦ -(K_h *ᵥ x t)) Q_ext Q_pto x dx ddx
      (fun _ ↦ rfl)
      (fun t ↦ (vsbExcitationConv_harmonic_kernel hω A_cos B_sin x t).symm)
      (fun t ↦ by simp)).mpr ?_
    rw [satisfiesTwoWayFSIRegular_iff] at htwo ⊢
    refine ⟨htwo.1, htwo.2.1, fun t ↦ ?_⟩
    simpa [effectiveDamping_def] using htwo.2.2 t
  have hvel : ∃ t, dx t 0 ≠ 0 := by
    refine ⟨π / (2 * ω), ?_⟩
    have hmul : ω * (π / (2 * ω)) = π / 2 := by field_simp [hω]
    simp [dx, v₁, hmul, hω]
  refine ⟨Q_ext, x, dx, ddx, H_ext, η_wave,
    sphericalHeaveModalMass_posDef hρ hh hr ν h r,
    elasticStiffnessMatrix_sphericalDeformationBasis_posDef hE hh hν_gt hν_lt hh.le hr,
    sphericalHeaveModalDamping_posSemidef hd hα hβ hρ.le hE.le hh.le hν_gt hν_lt r h r,
    sphericalHeaveModalStiffness_posSemidef hE.le hh.le hν_gt hν_lt ν h r,
    ?_,
    hydrostaticStiffnessMatrix_not_isSymm hρw.ne' hg.ne' hAp.ne' 0,
    fun k ↦ by simp [x, v₁],
    ?_,
    ?_,
    hone,
    htwo,
    hvsb,
    hvsb.not_satisfiesVSBCumminsPrinted hc.ne' hvel⟩
  · exact hydrostaticStiffnessMatrix_spherical_zero_zero_pos hρw hg B
      (fun _ ↦ A_panel) (fun _ ↦ 2 * π / 3) (fun _ ↦ 0) (fun _ ↦ hAp)
      (fun _ ↦ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  · have hpto_eq : (fun t ↦ dx t 0) = fun t ↦ -1 * ω * Real.sin (ω * t) := by
      ext t; simp [dx, v₁]
    rw [hpto_eq, ptoHarvestedEnergy_harmonic_period c_pto 1 hω]
    have habs_pos : 0 < |ω| := abs_pos.mpr hω
    positivity
  · have hcos_c : Continuous (fun t : ℝ ↦ Real.cos (ω * t + 0) • A_cos) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const
    have hsin_c : Continuous (fun t : ℝ ↦ Real.sin (ω * t + 0) • B_sin) :=
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const
    simpa only [Q_ext, add_zero] using
      (hasTimeAverage_cos_smul hω 0 A_cos).add (hasTimeAverage_sin_smul hω 0 B_sin)
        (fun T _ ↦ hcos_c.intervalIntegrable 0 T)
        (fun T _ ↦ hsin_c.intervalIntegrable 0 T)

end Papers.arxiv_2210_17297
