module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Papers.arxiv_2203_05452.PseudoEquilibriumLocal

/-!
# Compressible Euler Invariant Domains, Entropy Pairs, and High-Order IDP Limiters

Formalization of Section 5 (`\label{sec:experiments}`, lines 964–1135) and the end-to-end
compressible Euler instantiation of the high-order invariant-domain-preserving (IDP) time-step and
quasiconcave limiting theory of Valentin Carlier and Florent Renac, *Invariant domain preserving
high-order spectral discontinuous approximations of hyperbolic systems* (`arXiv:2203.05452`).

## Main declarations

- **Section 5 physical entropy pair and minimum-entropy domains**:
  `eulerPhysicalSpecificEntropy`, `eulerPhysicalSpecificEntropy_eq_mul_thermoEntropy`,
  `eulerVolumetricEntropy`, `eulerVolumetricEntropyFlux`,
  `eulerVolumetricEntropy_eq_mul_tadmorEntropy`,
  `eulerVolumetricEntropyFlux_eq_mul_tadmorEntropyFlux`,
  `strictConvexOn_eulerVolumetricEntropy`, `hasFDerivAt_eulerVolumetricEntropy`,
  `isEntropyFluxPairOn_eulerVolumetricEntropy`,
  `not_isEntropyFluxPairOn_eulerVolumetricEntropy_of_neg`,
  `not_isEntropyFluxPairOn_euler_diatomic_neg`,
  `eulerMinEntropySet`, `eulerMinEntropySet_nontrivial_witness`,
  `le_eulerPhysicalSpecificEntropy_iff`, `convex_eulerMinEntropySet`,
  `concaveOn_fst_eulerAdmissibleSet`, `quasiconcaveOn_fst_eulerAdmissibleSet`,
  `continuousOn_fst_eulerAdmissibleSet`, `concaveOn_internalEnergyOfCons`,
  `not_convexOn_internalEnergyOfCons`, `quasiconcaveOn_internalEnergyOfCons`,
  `continuousOn_internalEnergyOfCons`, `quasiconcaveOn_eulerPhysicalSpecificEntropy`,
  `continuousOn_eulerPhysicalSpecificEntropy`.
- **Multi-dimensional compressible Euler invariant domain (`eulerAdmissibleSet d`)**:
  `eulerSoundSpeed`, `eulerSoundSpeed_sq`, `eulerSoundSpeed_pos`, `continuousOn_eulerSoundSpeed`,
  `eulerAcousticWaveSpeed`, `eulerAcousticWaveSpeed_pos`,
  `continuousOn_eulerAcousticWaveSpeed_left`, `eulerNormalFlux_eq`,
  `euler_shifted_normalFlux_mem`, `isInvariantDomain_eulerAdmissibleSet`,
  `eulerRusanovFlux`, `isConsistentTwoPointFlux_eulerRusanovFlux`,
  `isConservativeTwoPointFlux_eulerRusanovFlux`, `satisfiesInterfaceIDP_eulerRusanovFlux`,
  `isIDPTwoPointFlux_eulerRusanovFlux`, `not_isInvariantDomain_euler_zero_waveSpeed`.
- **Sections 5.1 & 5.2 benchmark initial data (`\label{tab:RP_IC_LP}`)**:
  `consOfPrim1D`, `internalEnergyOfCons_consOfPrim1D`, `eulerPressureOfCons_consOfPrim1D`,
  `consOfPrim1D_mem_eulerAdmissibleSet_iff`,
  `sodLeftState`, `sodRightState`, `sodInterfaceX`,
  `laxLeftState`, `laxRightState`, `laxInterfaceX`,
  `toro4LeftState`, `toro4RightState`, `toro4InterfaceX`, `dmrPreShockState`,
  `sodLeftState_mem_eulerAdmissibleSet`, `sodRightState_mem_eulerAdmissibleSet`,
  `laxLeftState_mem_eulerAdmissibleSet`, `laxRightState_mem_eulerAdmissibleSet`,
  `toro4LeftState_mem_eulerAdmissibleSet`, `toro4RightState_mem_eulerAdmissibleSet`,
  `dmrPreShockState_mem_eulerAdmissibleSet`,
  `sodLeftState_ne_sodRightState`, `laxLeftState_ne_laxRightState`,
  `toro4LeftState_ne_toro4RightState`, `eulerPhysicalSpecificEntropy_sod_lt`,
  `eulerPhysicalSpecificEntropy_sod_ne`.
- **Joint high-order IDP cell-average and quasiconcave limiter instantiation**:
  `eulerLimiterFunc`, `quasiconcaveOn_eulerLimiterFunc`, `continuousOn_eulerLimiterFunc`,
  `euler_admissibleSet_smul_mem`, `euler_exists_localPseudoEquilibrium`,
  `euler_highOrder_idp_step_and_limiter`, `sod_euler_idp_limiter_witness`.

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:experiments}`, `\label{eqn:Euler}`, and Section 5, lines 986–990):
    `eulerPhysicalSpecificEntropy`, `eulerVolumetricEntropy`, `eulerVolumetricEntropyFlux`,
    `isEntropyFluxPairOn_eulerVolumetricEntropy`, `eulerMinEntropySet`,
    `convex_eulerMinEntropySet`, `quasiconcaveOn_fst_eulerAdmissibleSet`,
    `quasiconcaveOn_internalEnergyOfCons`, `quasiconcaveOn_eulerPhysicalSpecificEntropy`,
    `eulerSoundSpeed`, `eulerAcousticWaveSpeed`, `isInvariantDomain_eulerAdmissibleSet`.
  - Section 5.1 (`\label{tab:RP_IC_LP}`, lines 995–1017):
    `consOfPrim1D`, `sodLeftState`, `sodRightState`, `laxLeftState`, `laxRightState`,
    `toro4LeftState`, `toro4RightState`, `eulerPhysicalSpecificEntropy_sod_ne`.
  - Section 5.2 (line 1111): `dmrPreShockState`, `dmrPreShockState_mem_eulerAdmissibleSet`.
  - Joint synthesis of Sections 3.2–3.5 and Section 5 (`\label{lem:bar}`, `\label{lem:barloc}`,
    `\label{thm:CFLHO}`, `\label{eqn:CFL}`, `\label{eqn:qcbound}`, `\label{eqn:IRPlim}`):
    `euler_exists_localPseudoEquilibrium`, `euler_highOrder_idp_step_and_limiter`,
    `sod_euler_idp_limiter_witness`.

## Formalization notes

- Inherits the repaired pseudo-equilibrium existence (`exists_pseudoEquilibrium_of_continuousOn`)
  from `PseudoEquilibrium.lean` (verified unconditionally for Euler via
  `continuousOn_eulerAcousticWaveSpeed_left`) and the repaired multi-quasiconcave scaling limiter
  (`multiQuasiconcaveTheta`) from `QuasiconcaveLimiter.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05452

open Set _root_.Papers.arxiv_2203_05452.NumericalAnalysis
open _root_.NumericalAnalysis.DiscontinuousGalerkin _root_.CompressibleEuler
open scoped InnerProductSpace

noncomputable section

namespace CompressibleEuler

/-! ### 1. Physical Specific Entropy, Volumetric Entropy Pair, and Minimum-Entropy Domains -/

section PhysicalEntropyAndDomains

/-- Physical specific thermodynamic entropy $s(\mathbf{U}) = C_v \log(p(\mathbf{U}) / \rho^\gamma)$
of a polytropic ideal gas in conservative variables $\mathbf{U} = (\rho, \mathbf{m}, \rho E)$. -/
def eulerPhysicalSpecificEntropy {d : ℕ} (γ Cv : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Cv * Real.log (eulerPressureOfCons γ U / U.1 ^ γ)

theorem eulerPhysicalSpecificEntropy_def {d : ℕ} (γ Cv : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPhysicalSpecificEntropy γ Cv U =
      Cv * Real.log (eulerPressureOfCons γ U / U.1 ^ γ) := rfl

@[simp, grind =]
theorem eulerPhysicalSpecificEntropy_zero_cv {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPhysicalSpecificEntropy γ 0 U = 0 := by rw [eulerPhysicalSpecificEntropy_def, zero_mul]

@[simp, grind =]
theorem eulerPhysicalSpecificEntropy_zero_density {d : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (Cv : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerPhysicalSpecificEntropy γ Cv (0, m, E) = 0 := by
  rw [eulerPhysicalSpecificEntropy_def, Real.zero_rpow hγ, div_zero, Real.log_zero, mul_zero]

/-- Exact bridge from `eulerPhysicalSpecificEntropy` to `thermoEntropy γ 1 1` on
`eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerPhysicalSpecificEntropy_eq_mul_thermoEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (Cv : ℝ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerPhysicalSpecificEntropy γ Cv U =
      Cv * thermoEntropy γ 1 1 U.1 (eulerPressureOfCons γ U) := by
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  have hρg : 0 < U.1 ^ γ := Real.rpow_pos_of_pos hU.1 γ
  rw [eulerPhysicalSpecificEntropy_def, thermoEntropy_def, div_one, div_one,
    Real.log_div hp.ne' hρg.ne', Real.log_rpow hU.1]

/-- Volumetric mathematical entropy $\eta(\mathbf{U}) = -\rho\,s(\mathbf{U})$ of the compressible
Euler equations. -/
def eulerVolumetricEntropy {d : ℕ} (γ Cv : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  -U.1 * eulerPhysicalSpecificEntropy γ Cv U

theorem eulerVolumetricEntropy_def {d : ℕ} (γ Cv : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerVolumetricEntropy γ Cv U = -U.1 * eulerPhysicalSpecificEntropy γ Cv U := rfl

@[simp, grind =]
theorem eulerVolumetricEntropy_zero_density {d : ℕ} (γ Cv : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerVolumetricEntropy γ Cv (0, m, E) = 0 := by rw [eulerVolumetricEntropy_def]; simp

@[simp, grind =]
theorem eulerVolumetricEntropy_zero_cv {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerVolumetricEntropy γ 0 U = 0 := by
  rw [eulerVolumetricEntropy_def, eulerPhysicalSpecificEntropy_zero_cv, mul_zero]

/-- Volumetric mathematical entropy flux $q_j(\mathbf{U}) = -\rho\,s(\mathbf{U})\,v_j(\mathbf{U})$
in coordinate direction `j : Fin d`. -/
def eulerVolumetricEntropyFlux {d : ℕ} (γ Cv : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  eulerVolumetricEntropy γ Cv U * velocityOfCons U j

theorem eulerVolumetricEntropyFlux_def {d : ℕ} (γ Cv : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerVolumetricEntropyFlux γ Cv j U = eulerVolumetricEntropy γ Cv U * velocityOfCons U j := rfl

@[simp, grind =]
theorem eulerVolumetricEntropyFlux_zero_momentum {d : ℕ} (γ Cv : ℝ) (j : Fin d) (ρ E : ℝ) :
    eulerVolumetricEntropyFlux γ Cv j (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by
  rw [eulerVolumetricEntropyFlux_def, velocityOfCons_zero_momentum, PiLp.zero_apply, mul_zero]

@[simp, grind =]
theorem eulerVolumetricEntropyFlux_zero_density {d : ℕ} (γ Cv : ℝ) (j : Fin d)
    (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerVolumetricEntropyFlux γ Cv j (0, m, E) = 0 := by
  rw [eulerVolumetricEntropyFlux_def, eulerVolumetricEntropy_zero_density, zero_mul]

/-- Exact positive-scaling bridge from `eulerVolumetricEntropy` to `tadmorEntropy γ 1 1` on
`eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerVolumetricEntropy_eq_mul_tadmorEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (Cv : ℝ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerVolumetricEntropy γ Cv U = (Cv * (γ - 1)) * tadmorEntropy γ 1 1 U := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [eulerVolumetricEntropy_def, eulerPhysicalSpecificEntropy_eq_mul_thermoEntropy hγ Cv hU,
    tadmorEntropy_def]
  field_simp [hγ1]

/-- Exact positive-scaling bridge from `eulerVolumetricEntropyFlux` to `tadmorEntropyFlux γ 1 1` on
`eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerVolumetricEntropyFlux_eq_mul_tadmorEntropyFlux {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (Cv : ℝ) (j : Fin d) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerVolumetricEntropyFlux γ Cv j U = (Cv * (γ - 1)) * tadmorEntropyFlux γ 1 1 j U := by
  rw [eulerVolumetricEntropyFlux_def, eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU,
    tadmorEntropyFlux_def, mul_assoc]

/-- **Strict Convexity of `eulerVolumetricEntropy`** on `eulerAdmissibleSet d` for $\gamma > 1$ and
$C_v > 0$. -/
theorem strictConvexOn_eulerVolumetricEntropy {d : ℕ} {γ Cv : ℝ} (hγ : 1 < γ) (hCv : 0 < Cv) :
    StrictConvexOn ℝ (eulerAdmissibleSet d) (eulerVolumetricEntropy γ Cv) := by
  have hpos : 0 < Cv * (γ - 1) := mul_pos hCv (sub_pos.mpr hγ)
  refine ⟨convex_eulerAdmissibleSet d, fun U₁ hU₁ U₂ hU₂ hne a b ha hb hab ↦ ?_⟩
  have hU : a • U₁ + b • U₂ ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hU₁ hU₂ ha.le hb.le hab
  have hst := (strictConvexOn_tadmorEntropy hγ zero_lt_one zero_lt_one).2 hU₁ hU₂ hne ha hb hab
  rw [eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU,
    eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU₁,
    eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU₂]
  simp only [smul_eq_mul] at hst ⊢
  nlinarith

/-- Multivariable Fréchet derivative of `eulerVolumetricEntropy` on `eulerAdmissibleSet d`. -/
theorem hasFDerivAt_eulerVolumetricEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (Cv : ℝ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    HasFDerivAt (eulerVolumetricEntropy γ Cv)
      ((Cv * (γ - 1)) • consInnerCLM (tadmorEntropyVar γ 1 1 U)) U := by
  have hev : eulerVolumetricEntropy γ Cv =ᶠ[nhds U]
      fun V ↦ (Cv * (γ - 1)) * tadmorEntropy γ 1 1 V := by
    filter_upwards [(isOpen_eulerAdmissibleSet d).mem_nhds hU] with V hV
    exact eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hV
  exact ((hasFDerivAt_tadmorEntropy hγ zero_lt_one zero_lt_one hU).const_mul
    (Cv * (γ - 1))).congr_of_eventuallyEq hev

/-- **Multi-Dimensional Compressible Euler Entropy--Entropy Flux Pair Theorem**:
for every spatial dimension $d \in \mathbb{N}$, polytropic index $\gamma > 1$, and specific heat
$C_v > 0$, $(\eta, \mathbf{q}) = (-\rho s, -\rho s \mathbf{v})$ is a strictly convex Fréchet
compatible entropy--entropy flux pair (`IsEntropyFluxPairOn`) for `eulerFlux γ` on
`eulerAdmissibleSet d`. -/
theorem isEntropyFluxPairOn_eulerVolumetricEntropy {d : ℕ} {γ Cv : ℝ}
    (hγ : 1 < γ) (hCv : 0 < Cv) :
    IsEntropyFluxPairOn (eulerAdmissibleSet d) (eulerFlux γ)
      (eulerVolumetricEntropy γ Cv) (eulerVolumetricEntropyFlux γ Cv) := by
  rw [isEntropyFluxPairOn_iff]
  refine ⟨strictConvexOn_eulerVolumetricEntropy hγ hCv,
    fun U hU ↦ (hasFDerivAt_eulerVolumetricEntropy hγ Cv hU).differentiableAt,
    fun j U hU ↦ (hasFDerivAt_eulerFlux γ j hU.1.ne').choose_spec.1.differentiableAt,
    fun j U hU ↦ ?_⟩
  obtain ⟨DF, hDF, hq_tad⟩ := hasFDerivAt_tadmorEntropyFlux hγ zero_lt_one zero_lt_one j hU
  have hev : eulerVolumetricEntropyFlux γ Cv j =ᶠ[nhds U]
      fun V ↦ (Cv * (γ - 1)) * tadmorEntropyFlux γ 1 1 j V := by
    filter_upwards [(isOpen_eulerAdmissibleSet d).mem_nhds hU] with V hV
    exact eulerVolumetricEntropyFlux_eq_mul_tadmorEntropyFlux hγ Cv j hV
  have hq := (hq_tad.const_mul (Cv * (γ - 1))).congr_of_eventuallyEq hev
  rw [(hasFDerivAt_eulerVolumetricEntropy hγ Cv hU).fderiv, hDF.fderiv]
  exact hq.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **Negative Witness for `IsEntropyFluxPairOn` on Compressible Euler**: when $C_v < 0$ and
$\gamma > 1$, `eulerVolumetricEntropy γ Cv` fails strict convexity on `eulerAdmissibleSet d`. -/
theorem not_isEntropyFluxPairOn_eulerVolumetricEntropy_of_neg {d : ℕ} {γ Cv : ℝ}
    (hγ : 1 < γ) (hCv : Cv < 0) :
    ¬ IsEntropyFluxPairOn (eulerAdmissibleSet d) (eulerFlux γ)
      (eulerVolumetricEntropy γ Cv) (eulerVolumetricEntropyFlux γ Cv) := by
  intro hpair
  let U₁ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, 0, 1)
  let U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, 0, 2)
  have hU₁ : U₁ ∈ eulerAdmissibleSet d := mem_eulerAdmissibleSet_unit d
  have hU₂ : U₂ ∈ eulerAdmissibleSet d := by rw [mem_eulerAdmissibleSet_iff]; norm_num [U₂]
  have hne : U₁ ≠ U₂ := fun heq ↦ by
    have hE := congrArg (fun V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ V.2.2) heq
    norm_num [U₁, U₂] at hE
  have hU_mid : (1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂ ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hU₁ hU₂ (by norm_num) (by norm_num) (by norm_num)
  have htad := (strictConvexOn_tadmorEntropy hγ zero_lt_one zero_lt_one).2 hU₁ hU₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heul := hpair.strictConvexOn.2 hU₁ hU₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU_mid,
    eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU₁,
    eulerVolumetricEntropy_eq_mul_tadmorEntropy hγ Cv hU₂] at heul
  have hneg : Cv * (γ - 1) < 0 := mul_neg_of_neg_of_pos hCv (sub_pos.mpr hγ)
  simp only [smul_eq_mul] at htad heul
  nlinarith

/-- Concrete 1D diatomic-air ($\gamma = 7 / 5$) negative witness for `IsEntropyFluxPairOn`. -/
theorem not_isEntropyFluxPairOn_euler_diatomic_neg {Cv : ℝ} (hCv : Cv < 0) :
    ¬ IsEntropyFluxPairOn (eulerAdmissibleSet 1) (eulerFlux (7 / 5))
      (eulerVolumetricEntropy (7 / 5) Cv) (eulerVolumetricEntropyFlux (7 / 5) Cv) :=
  not_isEntropyFluxPairOn_eulerVolumetricEntropy_of_neg (by norm_num) hCv

/-- Minimum-entropy admissible state domain
$B(s_0) = \{\mathbf{U} \in \Omega^a_d : s(\mathbf{U}) \ge s_0\}$. -/
def eulerMinEntropySet (d : ℕ) (γ Cv s₀ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U ∈ eulerAdmissibleSet d | s₀ ≤ eulerPhysicalSpecificEntropy γ Cv U}

theorem eulerMinEntropySet_def (d : ℕ) (γ Cv s₀ : ℝ) :
    eulerMinEntropySet d γ Cv s₀ =
      {U ∈ eulerAdmissibleSet d | s₀ ≤ eulerPhysicalSpecificEntropy γ Cv U} := rfl

@[simp, grind =]
theorem mem_eulerMinEntropySet_iff {d : ℕ} {γ Cv s₀ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerMinEntropySet d γ Cv s₀ ↔
      U ∈ eulerAdmissibleSet d ∧ s₀ ≤ eulerPhysicalSpecificEntropy γ Cv U := Iff.rfl

/-- Every state in `eulerMinEntropySet d γ Cv s₀` belongs to `eulerAdmissibleSet d`. -/
theorem eulerMinEntropySet_subset_eulerAdmissibleSet (d : ℕ) (γ Cv s₀ : ℝ) :
    eulerMinEntropySet d γ Cv s₀ ⊆ eulerAdmissibleSet d := fun _ h ↦ h.1

/-- Non-vacuity and non-tautology witness for `eulerMinEntropySet`: for $\gamma > 1$ and $C_v > 0$,
$(1, 0, (\gamma - 1)^{-1}) \in \text{eulerMinEntropySet } d\,\gamma\,C_v\,0$, whereas the admissible
state $(1, 0, (2(\gamma - 1))^{-1}) \in \text{eulerAdmissibleSet } d$ lies outside it. -/
theorem eulerMinEntropySet_nontrivial_witness (d : ℕ) {γ Cv : ℝ} (hγ : 1 < γ) (hCv : 0 < Cv) :
    ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), 1 / (γ - 1)) ∈ eulerMinEntropySet d γ Cv 0 ∧
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), 1 / (2 * (γ - 1))) ∈ eulerAdmissibleSet d ∧
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), 1 / (2 * (γ - 1))) ∉
        eulerMinEntropySet d γ Cv 0 := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_eulerAdmissibleSet_iff]; simpa using hγ
  · rw [eulerPhysicalSpecificEntropy_def, eulerPressureOfCons_def]; simp [hγ1.ne']
  · rw [mem_eulerAdmissibleSet_iff]; simpa using hγ
  · rw [mem_eulerMinEntropySet_iff]
    rintro ⟨_, hs⟩
    rw [eulerPhysicalSpecificEntropy_def, eulerPressureOfCons_def] at hs
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one,
      zero_div, sub_zero, Real.one_rpow, div_one] at hs
    rw [show (γ - 1) * (1 / (2 * (γ - 1))) = 1 / 2 by field_simp [hγ1.ne']] at hs
    nlinarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]

/-- On `eulerAdmissibleSet d` ($\rho > 0$), $s_0 \le s(\mathbf{U})$ is equivalent to
$\eta(\mathbf{U}) + s_0 \rho \le 0$. -/
theorem le_eulerPhysicalSpecificEntropy_iff {d : ℕ} {γ Cv s₀ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    s₀ ≤ eulerPhysicalSpecificEntropy γ Cv U ↔
      eulerVolumetricEntropy γ Cv U + s₀ * U.1 ≤ 0 := by
  rw [eulerVolumetricEntropy_def,
    show -U.1 * eulerPhysicalSpecificEntropy γ Cv U + s₀ * U.1 =
      U.1 * (s₀ - eulerPhysicalSpecificEntropy γ Cv U) by ring, mul_nonpos_iff]
  exact ⟨fun hs ↦ Or.inl ⟨hU.1.le, sub_nonpos.mpr hs⟩,
    fun h ↦ h.elim (fun ⟨_, hsub⟩ ↦ sub_nonpos.mp hsub) (fun ⟨hρ, _⟩ ↦ by linarith [hU.1])⟩

/-- Convexity of `eulerMinEntropySet d γ Cv s₀` for $\gamma > 1$ and $C_v > 0$. -/
theorem convex_eulerMinEntropySet {d : ℕ} {γ Cv : ℝ} (hγ : 1 < γ) (hCv : 0 < Cv) (s₀ : ℝ) :
    Convex ℝ (eulerMinEntropySet d γ Cv s₀) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  have hU : a • U₁ + b • U₂ ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hU₁.1 hU₂.1 ha hb hab
  refine ⟨hU, (le_eulerPhysicalSpecificEntropy_iff hU).mpr ?_⟩
  have h₁ := (le_eulerPhysicalSpecificEntropy_iff hU₁.1).mp hU₁.2
  have h₂ := (le_eulerPhysicalSpecificEntropy_iff hU₂.1).mp hU₂.2
  have hconv := (strictConvexOn_eulerVolumetricEntropy hγ hCv).convexOn.2 hU₁.1 hU₂.1 ha hb hab
  simp only [smul_eq_mul] at hconv
  change eulerVolumetricEntropy γ Cv (a • U₁ + b • U₂) + s₀ * (a * U₁.1 + b * U₂.1) ≤ 0
  nlinarith

/-- Concavity of the mass-density functional $\psi_1(\mathbf{U}) = \rho$ on `eulerAdmissibleSet d`.
-/
theorem concaveOn_fst_eulerAdmissibleSet (d : ℕ) :
    ConcaveOn ℝ (eulerAdmissibleSet d) Prod.fst :=
  (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).concaveOn (convex_eulerAdmissibleSet d)

/-- Quasiconcavity of $\psi_1(\mathbf{U}) = \rho$ on `eulerAdmissibleSet d`. -/
theorem quasiconcaveOn_fst_eulerAdmissibleSet (d : ℕ) :
    QuasiconcaveOn ℝ (eulerAdmissibleSet d) Prod.fst :=
  (concaveOn_fst_eulerAdmissibleSet d).quasiconcaveOn

/-- Continuity of $\psi_1(\mathbf{U}) = \rho$ on `eulerAdmissibleSet d`. -/
theorem continuousOn_fst_eulerAdmissibleSet (d : ℕ) :
    ContinuousOn Prod.fst (eulerAdmissibleSet d) := continuous_fst.continuousOn

/-- **Concavity of Volumetric Internal Energy $\psi_2(\mathbf{U}) = \rho e$** on
`eulerAdmissibleSet d`. -/
theorem concaveOn_internalEnergyOfCons (d : ℕ) :
    ConcaveOn ℝ (eulerAdmissibleSet d) internalEnergyOfCons := by
  refine ⟨convex_eulerAdmissibleSet d, fun U₁ hU₁ U₂ hU₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith]
  · rcases hb.eq_or_lt with rfl | hb'
    · simp [show a = 1 by linarith]
    · simp only [internalEnergyOfCons_def, kineticEnergyOfCons_def, smul_eq_mul]
      exact internalEnergy_convex_ineq ha' hb' hU₁ hU₂

/-- **Genuine Nonlinearity of `internalEnergyOfCons`**: for $d \ge 1$, `internalEnergyOfCons` is
not convex on `eulerAdmissibleSet d`. -/
theorem not_convexOn_internalEnergyOfCons {d : ℕ} (hd : 1 ≤ d) :
    ¬ ConvexOn ℝ (eulerAdmissibleSet d) internalEnergyOfCons := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let U₁ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, -e₀, 1)
  let U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, e₀, 1)
  have hU₁ : U₁ ∈ eulerAdmissibleSet d := by
    rw [mem_eulerAdmissibleSet_iff]; simp only [U₁, norm_neg, he₀_norm]; norm_num
  have hU₂ : U₂ ∈ eulerAdmissibleSet d := by
    rw [mem_eulerAdmissibleSet_iff]; simp only [U₂, he₀_norm]; norm_num
  have hvel : U₂.1 • U₁.2.1 ≠ U₁.1 • U₂.2.1 := fun heq ↦ by
    have h1 : -e₀ = e₀ := by simpa [U₁, U₂] using heq
    have h0 : (2 : ℝ) • e₀ = 0 := by rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel e₀
    have hnorm : ‖(2 : ℝ) • e₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg two_pos.le, he₀_norm, mul_one] at hnorm
    norm_num at hnorm
  have hstrict := internalEnergy_strict_convex_ineq (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) hU₁ hU₂ hvel
  have hle := hconv.2 hU₁ hU₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [internalEnergyOfCons_def, kineticEnergyOfCons_def, smul_eq_mul] at hle
  linarith

/-- Quasiconcavity of `internalEnergyOfCons` on `eulerAdmissibleSet d`. -/
theorem quasiconcaveOn_internalEnergyOfCons (d : ℕ) :
    QuasiconcaveOn ℝ (eulerAdmissibleSet d) internalEnergyOfCons :=
  (concaveOn_internalEnergyOfCons d).quasiconcaveOn

/-- Continuity of `internalEnergyOfCons` on `eulerAdmissibleSet d`. -/
theorem continuousOn_internalEnergyOfCons (d : ℕ) :
    ContinuousOn internalEnergyOfCons (eulerAdmissibleSet d) := by
  have heq : (internalEnergyOfCons : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) =
      fun U ↦ U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) := by
    ext U; rw [internalEnergyOfCons_def, kineticEnergyOfCons_def]
  rw [heq]
  exact (continuous_snd.comp continuous_snd).continuousOn.sub
    (((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2).continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn
      fun _ hU ↦ (mul_pos two_pos hU.1).ne')

/-- **Quasiconcavity of Physical Specific Entropy `eulerPhysicalSpecificEntropy`** on
`eulerAdmissibleSet d` for $\gamma > 1$ and $C_v > 0$. -/
theorem quasiconcaveOn_eulerPhysicalSpecificEntropy {d : ℕ} {γ Cv : ℝ}
    (hγ : 1 < γ) (hCv : 0 < Cv) :
    QuasiconcaveOn ℝ (eulerAdmissibleSet d) (eulerPhysicalSpecificEntropy γ Cv) :=
  fun s₀ ↦ convex_eulerMinEntropySet hγ hCv s₀

/-- Continuity of `eulerPhysicalSpecificEntropy` on `eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem continuousOn_eulerPhysicalSpecificEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (Cv : ℝ) :
    ContinuousOn (eulerPhysicalSpecificEntropy γ Cv) (eulerAdmissibleSet d) := by
  have hp_cont : ContinuousOn (eulerPressureOfCons γ) (eulerAdmissibleSet d) := by
    rw [show (eulerPressureOfCons γ : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) =
        fun U ↦ (γ - 1) * internalEnergyOfCons U from
      funext (eulerPressureOfCons_eq_mul_internalEnergyOfCons γ)]
    exact continuousOn_const.mul (continuousOn_internalEnergyOfCons d)
  have hpow_cont : ContinuousOn (fun U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ U.1 ^ γ)
      (eulerAdmissibleSet d) :=
    continuous_fst.continuousOn.rpow_const fun _ hU ↦ Or.inl hU.1.ne'
  have hquot_cont := hp_cont.div hpow_cont fun _ hU ↦ (Real.rpow_pos_of_pos hU.1 γ).ne'
  have hlog_cont := Real.continuousOn_log.comp hquot_cont fun _ hU ↦
    (div_pos (eulerPressureOfCons_pos hγ hU) (Real.rpow_pos_of_pos hU.1 γ)).ne'
  rw [funext (eulerPhysicalSpecificEntropy_def γ Cv)]
  exact continuousOn_const.mul hlog_cont

end PhysicalEntropyAndDomains

/-! ### 2. Multi-Dimensional Compressible Euler Invariant-Domain Theorem (`eulerAdmissibleSet d`) -/

section EulerInvariantDomain

/-- Local adiabatic sound speed $c(\mathbf{U}) = \sqrt{\gamma p(\mathbf{U}) / \rho}$. -/
def eulerSoundSpeed {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressureOfCons γ U / U.1)

theorem eulerSoundSpeed_def {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerSoundSpeed γ U = Real.sqrt (γ * eulerPressureOfCons γ U / U.1) := rfl

@[simp, grind =]
theorem eulerSoundSpeed_zero_density {d : ℕ} (γ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    eulerSoundSpeed γ (0, m, E) = 0 := by rw [eulerSoundSpeed_def]; simp

/-- On `eulerAdmissibleSet d` with $\gamma > 1$, `(eulerSoundSpeed γ U) ^ 2 = γ * p / ρ`. -/
theorem eulerSoundSpeed_sq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerSoundSpeed γ U ^ 2 = γ * eulerPressureOfCons γ U / U.1 := by
  rw [eulerSoundSpeed_def]
  exact Real.sq_sqrt (div_pos (mul_pos (by linarith) (eulerPressureOfCons_pos hγ hU)) hU.1).le

/-- Strict positivity of `eulerSoundSpeed γ U` for $\gamma > 1$ and `U ∈ eulerAdmissibleSet d`. -/
theorem eulerSoundSpeed_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < eulerSoundSpeed γ U := by
  rw [eulerSoundSpeed_def]
  exact Real.sqrt_pos_of_pos
    (div_pos (mul_pos (by linarith) (eulerPressureOfCons_pos hγ hU)) hU.1)

/-- Continuity of `eulerSoundSpeed γ` on `eulerAdmissibleSet d`. -/
theorem continuousOn_eulerSoundSpeed {d : ℕ} (γ : ℝ) :
    ContinuousOn (eulerSoundSpeed γ) (eulerAdmissibleSet d) := by
  have hp_cont : ContinuousOn (eulerPressureOfCons γ) (eulerAdmissibleSet d) := by
    rw [show (eulerPressureOfCons γ : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) =
        fun U ↦ (γ - 1) * internalEnergyOfCons U from
      funext (eulerPressureOfCons_eq_mul_internalEnergyOfCons γ)]
    exact continuousOn_const.mul (continuousOn_internalEnergyOfCons d)
  have hquot : ContinuousOn
      (fun U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ γ * eulerPressureOfCons γ U / U.1)
      (eulerAdmissibleSet d) :=
    (continuousOn_const.mul hp_cont).div continuous_fst.continuousOn fun _ hU ↦ hU.1.ne'
  rw [funext (eulerSoundSpeed_def γ)]
  exact Real.continuous_sqrt.comp_continuousOn hquot

/-- Directional acoustic wave-speed upper bound
$\max\bigl(|\mathbf{v}(\mathbf{u}_L)\cdot\mathbf{n}| + c(\mathbf{u}_L),\;
|\mathbf{v}(\mathbf{u}_R)\cdot\mathbf{n}| + c(\mathbf{u}_R)\bigr)$ for compressible Euler. -/
def eulerAcousticWaveSpeed {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (|inner ℝ (velocityOfCons uL) n| + eulerSoundSpeed γ uL)
    (|inner ℝ (velocityOfCons uR) n| + eulerSoundSpeed γ uR)

theorem eulerAcousticWaveSpeed_def {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerAcousticWaveSpeed γ uL uR n =
      max (|inner ℝ (velocityOfCons uL) n| + eulerSoundSpeed γ uL)
        (|inner ℝ (velocityOfCons uR) n| + eulerSoundSpeed γ uR) := rfl

@[simp, grind =]
theorem eulerAcousticWaveSpeed_self {d : ℕ} (γ : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerAcousticWaveSpeed γ u u n = |inner ℝ (velocityOfCons u) n| + eulerSoundSpeed γ u := by
  rw [eulerAcousticWaveSpeed_def, max_self]

/-- Symmetry of `eulerAcousticWaveSpeed` under swapping the left and right states. -/
theorem eulerAcousticWaveSpeed_comm {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerAcousticWaveSpeed γ uL uR n = eulerAcousticWaveSpeed γ uR uL n := max_comm _ _

@[simp, grind =]
theorem eulerAcousticWaveSpeed_neg_normal {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerAcousticWaveSpeed γ uL uR (-n) = eulerAcousticWaveSpeed γ uL uR n := by
  rw [eulerAcousticWaveSpeed_def, eulerAcousticWaveSpeed_def, inner_neg_right, inner_neg_right,
    abs_neg, abs_neg]

/-- Strict positivity of `eulerAcousticWaveSpeed γ uL uR n` for $\gamma > 1$ and
`uL ∈ eulerAdmissibleSet d`. -/
theorem eulerAcousticWaveSpeed_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {uL : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (huL : uL ∈ eulerAdmissibleSet d)
    (uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    0 < eulerAcousticWaveSpeed γ uL uR n := by
  rw [eulerAcousticWaveSpeed_def]
  exact lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (abs_nonneg _) (eulerSoundSpeed_pos hγ huL)) (le_max_left _ _)

/-- Continuity of `u ↦ eulerAcousticWaveSpeed γ u uR n` on `eulerAdmissibleSet d`. -/
theorem continuousOn_eulerAcousticWaveSpeed_left {d : ℕ} (γ : ℝ)
    (uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun u ↦ eulerAcousticWaveSpeed γ u uR n) (eulerAdmissibleSet d) := by
  have hvel : ContinuousOn (velocityOfCons (d := d)) (eulerAdmissibleSet d) := by
    rw [funext velocityOfCons_def]
    exact (continuous_fst.continuousOn.inv₀ fun _ (hU : _ ∈ eulerAdmissibleSet d) ↦ hU.1.ne').smul
      (continuous_fst.comp continuous_snd).continuousOn
  have hinner : ContinuousOn
      (fun u : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ |inner ℝ (velocityOfCons u) n|)
      (eulerAdmissibleSet d) :=
    continuous_abs.comp_continuousOn (hvel.inner continuousOn_const)
  rw [funext fun u ↦ eulerAcousticWaveSpeed_def γ u uR n]
  exact (hinner.add (continuousOn_eulerSoundSpeed γ)).sup continuousOn_const

/-- Directional physical normal flux formula for multi-dimensional compressible Euler at
$\rho \ne 0$. -/
theorem eulerNormalFlux_eq {d : ℕ} (γ : ℝ) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) (n : EuclideanSpace ℝ (Fin d)) :
    normalFlux (eulerFlux γ) n U =
      (U.1 * inner ℝ (velocityOfCons U) n,
        (U.1 * inner ℝ (velocityOfCons U) n) • velocityOfCons U +
          eulerPressureOfCons γ U • n,
        (U.2.2 + eulerPressureOfCons γ U) * inner ℝ (velocityOfCons U) n) := by
  have hinner_eq : inner ℝ (velocityOfCons U) n = ∑ j : Fin d, n j * (U.2.1 j / U.1) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, velocityOfCons_apply]
  rw [normalFlux_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, eulerFlux_fst, hinner_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hρ]
  · have hsum_mom : (∑ j : Fin d, n j • eulerFlux γ j U).2.1 =
        ∑ j : Fin d, n j •
          ((U.2.1 j / U.1) • U.2.1 + eulerPressureOfCons γ U • EuclideanSpace.single j 1) := by
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, eulerFlux_momentum]
    rw [hsum_mom]
    simp_rw [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    · calc
        (∑ j : Fin d, n j * (U.2.1 j / U.1)) • U.2.1
            = inner ℝ (velocityOfCons U) n • (U.1 • velocityOfCons U) := by
              rw [hinner_eq, smul_velocityOfCons hρ]
        _ = (U.1 * inner ℝ (velocityOfCons U) n) • velocityOfCons U := by
              rw [smul_smul, mul_comm]
    · ext i
      have heval : ∀ s : Finset (Fin d),
          (∑ j ∈ s, (n j * eulerPressureOfCons γ U) • EuclideanSpace.single j (1 : ℝ)) i =
            ∑ j ∈ s, ((n j * eulerPressureOfCons γ U) • EuclideanSpace.single j (1 : ℝ)) i := by
        intro s
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
      rw [heval]
      simp [EuclideanSpace.single, PiLp.single_apply, mul_comm]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, eulerFlux_energy, hinner_eq,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **One-Sided Acoustic Shift Admissibility Lemma**: for $\gamma > 1$,
$\mathbf{U} \in \text{eulerAdmissibleSet } d$, $\|\mathbf{n}\| = 1$, $\sigma^2 = 1$, and
$|\mathbf{v}(\mathbf{U})\cdot\mathbf{n}| + c(\mathbf{U}) \le \lambda$, the shifted state
$\mathbf{U} + (\sigma / \lambda)\,\mathbf{f}(\mathbf{U})\cdot\mathbf{n}$ lies in
`eulerAdmissibleSet d`. -/
theorem euler_shifted_normalFlux_mem {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {σ lam : ℝ} (hσ : σ ^ 2 = 1)
    (hlam : |inner ℝ (velocityOfCons U) n| + eulerSoundSpeed γ U ≤ lam) :
    U + (σ / lam) • normalFlux (eulerFlux γ) n U ∈ eulerAdmissibleSet d := by
  let v := velocityOfCons U
  let vn := inner ℝ v n
  let I := internalEnergyOfCons U
  let p := eulerPressureOfCons γ U
  let c := eulerSoundSpeed γ U
  have hρ : 0 < U.1 := hU.1
  have hI : 0 < I := internalEnergyOfCons_pos hU
  have hc : 0 < c := eulerSoundSpeed_pos hγ hU
  have hlam_pos : 0 < lam := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg vn) hc) hlam
  let α := lam + σ * vn
  have hc_le_α : c ≤ α := by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · linarith [neg_abs_le vn]
    · linarith [le_abs_self vn]
  have hα_pos : 0 < α := lt_of_lt_of_le hc hc_le_α
  let W := U + (σ / lam) • normalFlux (eulerFlux γ) n U
  have hflux := eulerNormalFlux_eq γ hρ.ne' n
  have hW1 : W.1 = U.1 * α / lam := by
    change U.1 + (σ / lam) * (normalFlux (eulerFlux γ) n U).1 = U.1 * (lam + σ * vn) / lam
    rw [hflux]; dsimp only [v, vn]; field_simp [hlam_pos.ne']
  have hW1_pos : 0 < W.1 := by rw [hW1]; positivity
  have hW21 : W.2.1 = W.1 • v + (σ * p / lam) • n := by
    change U.2.1 + (σ / lam) • (normalFlux (eulerFlux γ) n U).2.1 = W.1 • v + (σ * p / lam) • n
    rw [hflux, ← smul_velocityOfCons hρ.ne', hW1]
    dsimp only [v, vn, p, α]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1
    · congr 1; field_simp [hlam_pos.ne']
    · congr 1; ring
  have hW21_sq : ‖W.2.1‖ ^ 2 =
      W.1 ^ 2 * ‖v‖ ^ 2 + 2 * W.1 * (σ * p / lam) * vn + p ^ 2 / lam ^ 2 := by
    rw [hW21, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hn, real_inner_smul_left, real_inner_smul_right,
      show (σ * p / lam) ^ 2 * 1 ^ 2 = p ^ 2 / lam ^ 2 by
        calc (σ * p / lam) ^ 2 * 1 ^ 2 = σ ^ 2 * (p ^ 2 / lam ^ 2) := by ring
          _ = p ^ 2 / lam ^ 2 := by rw [hσ, one_mul]]
    dsimp only [vn]; ring
  have hU22 : U.2.2 = I + (1 / 2) * U.1 * ‖v‖ ^ 2 := by
    rw [totalEnergy_eq_internal_add_kinetic U,
      kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ.ne']
  have hW22 : W.2.2 = (W.1 / U.1) * I + (1 / 2) * W.1 * ‖v‖ ^ 2 + σ * p * vn / lam := by
    change U.2.2 + (σ / lam) * (normalFlux (eulerFlux γ) n U).2.2 = _
    rw [hflux, hU22, hW1]
    dsimp only [v, vn, p, α]
    field_simp [hρ.ne', hlam_pos.ne']
    ring
  have hint_eq : W.2.2 - ‖W.2.1‖ ^ 2 / (2 * W.1) =
      (W.1 / U.1) * I - p ^ 2 / (2 * lam ^ 2 * W.1) := by
    rw [hW22, hW21_sq]; field_simp [hW1_pos.ne', hlam_pos.ne']; ring
  have hp_eq : p = (γ - 1) * I := eulerPressureOfCons_eq_mul_internalEnergyOfCons γ U
  have hlamW1 : lam * W.1 = U.1 * α := by rw [hW1]; field_simp [hlam_pos.ne']
  have hscaled_int : 2 * lam ^ 2 * W.1 * (W.2.2 - ‖W.2.1‖ ^ 2 / (2 * W.1)) =
      I * (2 * U.1 * α ^ 2 - (γ - 1) ^ 2 * I) := by
    rw [hint_eq, hp_eq]
    have hcalc : 2 * lam ^ 2 * W.1 * ((W.1 / U.1) * I - ((γ - 1) * I) ^ 2 / (2 * lam ^ 2 * W.1)) =
        2 * (lam * W.1) ^ 2 * I / U.1 - (γ - 1) ^ 2 * I ^ 2 := by
      field_simp [hρ.ne', hW1_pos.ne', hlam_pos.ne']
    rw [hcalc, hlamW1]; field_simp [hρ.ne']
  have hc_sq : U.1 * c ^ 2 = γ * (γ - 1) * I := by
    have hsq : c ^ 2 = γ * p / U.1 := eulerSoundSpeed_sq hγ hU
    rw [hsq, hp_eq]; field_simp [hρ.ne']
  have hc_le_sq : c ^ 2 ≤ α ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hc, abs_of_pos hα_pos])
  have hquad_pos : 0 < 2 * U.1 * α ^ 2 - (γ - 1) ^ 2 * I := by
    have h1 : 2 * (U.1 * c ^ 2) ≤ 2 * (U.1 * α ^ 2) := by gcongr
    rw [hc_sq] at h1
    have h2 : 0 < (γ - 1) * (γ + 1) * I := mul_pos (mul_pos (sub_pos.mpr hγ) (by linarith)) hI
    nlinarith
  have hprod_pos : 0 < 2 * lam ^ 2 * W.1 * (W.2.2 - ‖W.2.1‖ ^ 2 / (2 * W.1)) := by
    rw [hscaled_int]; exact mul_pos hI hquad_pos
  have hden_pos : 0 < 2 * lam ^ 2 * W.1 := by positivity
  refine ⟨hW1_pos, ?_⟩
  by_contra hle; push Not at hle
  linarith [mul_nonpos_of_nonneg_of_nonpos hden_pos.le hle]

/-- **Unconditional Multi-Dimensional Compressible Euler Invariant-Domain Theorem**:
for every spatial dimension $d \in \mathbb{N}$ and $\gamma > 1$, `eulerAdmissibleSet d` is an
invariant domain (`IsInvariantDomain`) for `eulerFlux γ` under `eulerAcousticWaveSpeed γ`. -/
theorem isInvariantDomain_eulerAdmissibleSet {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    IsInvariantDomain (eulerFlux γ) (eulerAcousticWaveSpeed γ) (eulerAdmissibleSet d) := by
  refine ⟨convex_eulerAdmissibleSet d, fun uL huL uR huR n hn τ hτ hcfl ↦ ?_⟩
  let lam := eulerAcousticWaveSpeed γ uL uR n
  have hlam_pos : 0 < lam := eulerAcousticWaveSpeed_pos hγ huL uR n
  have hL_le : |inner ℝ (velocityOfCons uL) n| + eulerSoundSpeed γ uL ≤ lam := le_max_left _ _
  have hR_le : |inner ℝ (velocityOfCons uR) n| + eulerSoundSpeed γ uR ≤ lam := le_max_right _ _
  have hwL : uL + lam⁻¹ • normalFlux (eulerFlux γ) n uL ∈ eulerAdmissibleSet d := by
    have h := euler_shifted_normalFlux_mem hγ huL hn (σ := 1) (lam := lam) (by norm_num) hL_le
    rwa [one_div] at h
  have hwR : uR - lam⁻¹ • normalFlux (eulerFlux γ) n uR ∈ eulerAdmissibleSet d := by
    have h := euler_shifted_normalFlux_mem hγ huR hn (σ := -1) (lam := lam) (by norm_num) hR_le
    rwa [neg_div, one_div, neg_smul, ← sub_eq_add_neg] at h
  have hmid0 : (1 / 2 : ℝ) • uL + (1 / 2 : ℝ) • uR ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d huL huR (by norm_num) (by norm_num) (by norm_num)
  have hmid1 :
      (1 / 2 : ℝ) • (uL + lam⁻¹ • normalFlux (eulerFlux γ) n uL) +
        (1 / 2 : ℝ) • (uR - lam⁻¹ • normalFlux (eulerFlux γ) n uR) ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hwL hwR (by norm_num) (by norm_num) (by norm_num)
  have hcomb : riemannFanAvg (eulerFlux γ) uL uR n τ =
      (1 - 2 * τ * lam) • ((1 / 2 : ℝ) • uL + (1 / 2 : ℝ) • uR) +
        (2 * τ * lam) •
          ((1 / 2 : ℝ) • (uL + lam⁻¹ • normalFlux (eulerFlux γ) n uL) +
            (1 / 2 : ℝ) • (uR - lam⁻¹ • normalFlux (eulerFlux γ) n uR)) := by
    let FL := normalFlux (eulerFlux γ) n uL
    let FR := normalFlux (eulerFlux γ) n uR
    have hc : (2 * τ * lam) * ((1 / 2 : ℝ) * lam⁻¹) = τ := by field_simp [hlam_pos.ne']
    change (2 : ℝ)⁻¹ • (uL + uR) - τ • (FR - FL) =
      (1 - 2 * τ * lam) • ((1 / 2 : ℝ) • uL + (1 / 2 : ℝ) • uR) +
        (2 * τ * lam) • ((1 / 2 : ℝ) • (uL + lam⁻¹ • FL) + (1 / 2 : ℝ) • (uR - lam⁻¹ • FR))
    rw [smul_add (1 / 2 : ℝ) uL (lam⁻¹ • FL), smul_sub (1 / 2 : ℝ) uR (lam⁻¹ • FR),
      smul_smul (1 / 2 : ℝ) lam⁻¹ FL, smul_smul (1 / 2 : ℝ) lam⁻¹ FR,
      smul_add (2 * τ * lam), smul_add (2 * τ * lam), smul_sub (2 * τ * lam),
      smul_smul (2 * τ * lam) ((1 / 2 : ℝ) * lam⁻¹) FL,
      smul_smul (2 * τ * lam) ((1 / 2 : ℝ) * lam⁻¹) FR, hc]
    module
  rw [hcomb]
  exact convex_eulerAdmissibleSet d hmid0 hmid1 (by linarith) (by positivity) (by ring)

/-- Local Lax--Friedrichs (Rusanov) two-point numerical flux for multi-dimensional compressible
Euler with acoustic wave speed `eulerAcousticWaveSpeed γ uL uR n`. -/
def eulerRusanovFlux {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  rusanovDirFlux (eulerFlux γ) (eulerAcousticWaveSpeed γ uL uR n) uL uR n

theorem eulerRusanovFlux_def {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerRusanovFlux γ uL uR n =
      rusanovDirFlux (eulerFlux γ) (eulerAcousticWaveSpeed γ uL uR n) uL uR n := rfl

@[simp, grind =]
theorem eulerRusanovFlux_self {d : ℕ} (γ : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eulerRusanovFlux γ u u n = normalFlux (eulerFlux γ) n u := by
  rw [eulerRusanovFlux_def, rusanovDirFlux_self]

/-- Consistency of `eulerRusanovFlux γ` on any subset $\Omega$. -/
theorem isConsistentTwoPointFlux_eulerRusanovFlux {d : ℕ} (γ : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsConsistentTwoPointFlux Ω (eulerFlux γ) (eulerRusanovFlux γ) :=
  fun u _ n _ ↦ eulerRusanovFlux_self γ u n

/-- Conservativity of `eulerRusanovFlux γ` on any subset $\Omega$. -/
theorem isConservativeTwoPointFlux_eulerRusanovFlux {d : ℕ} (γ : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsConservativeTwoPointFlux Ω (eulerRusanovFlux γ) := by
  rw [isConservativeTwoPointFlux_iff]
  intro uL _ uR _ n _
  rw [eulerRusanovFlux_def, eulerRusanovFlux_def, eulerAcousticWaveSpeed_neg_normal,
    eulerAcousticWaveSpeed_comm γ uR uL, rusanovDirFlux_neg_normal]

/-- **Two-Sided Interface IDP Property of `eulerRusanovFlux γ`** on `eulerAdmissibleSet d`. -/
theorem satisfiesInterfaceIDP_eulerRusanovFlux {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    SatisfiesInterfaceIDP (eulerFlux γ) (eulerAcousticWaveSpeed γ) (eulerAdmissibleSet d)
      (eulerRusanovFlux γ) := by
  have hinv := isInvariantDomain_eulerAdmissibleSet (d := d) hγ
  rw [satisfiesInterfaceIDP_iff, satisfiesLeftInterfaceIDP_iff, satisfiesRightInterfaceIDP_iff]
  exact ⟨fun uL huL uR huR n hn τ hτ hcfl ↦ eulerRusanovFlux_def γ uL uR n ▸
      hinv.rusanov_left_interface_mem huL huR hn (eulerAcousticWaveSpeed_pos hγ huL uR n)
        le_rfl hτ hcfl,
    fun uL huL uR huR n hn τ hτ hcfl ↦ eulerRusanovFlux_def γ uL uR n ▸
      hinv.rusanov_right_interface_mem huL huR hn (eulerAcousticWaveSpeed_pos hγ huL uR n)
        le_rfl hτ hcfl⟩

/-- Three-point scheme IDP property (`IsIDPTwoPointFlux`) of `eulerRusanovFlux γ`. -/
theorem isIDPTwoPointFlux_eulerRusanovFlux {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    IsIDPTwoPointFlux (eulerAcousticWaveSpeed γ) (eulerAdmissibleSet d) (eulerRusanovFlux γ) :=
  (satisfiesInterfaceIDP_eulerRusanovFlux hγ).isIDPTwoPointFlux (convex_eulerAdmissibleSet d)

/-- Non-tautology witness for `IsInvariantDomain` on compressible Euler: with zero wave speed,
`eulerAdmissibleSet 1` is not an invariant domain for `eulerFlux γ`. -/
theorem not_isInvariantDomain_euler_zero_waveSpeed {γ : ℝ} :
    ¬ IsInvariantDomain (eulerFlux γ) (fun _ _ _ ↦ (0 : ℝ)) (eulerAdmissibleSet 1) := by
  intro hinv
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let uL : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (1, 0, 1)
  let uR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (1, e₀, 2)
  have huL : uL ∈ eulerAdmissibleSet 1 := mem_eulerAdmissibleSet_unit 1
  have huR : uR ∈ eulerAdmissibleSet 1 := by
    rw [mem_eulerAdmissibleSet_iff]; simp only [uR, he₀]; norm_num
  have hρ_pos : 0 < (riemannFanAvg (eulerFlux γ) uL uR e₀ 2).1 :=
    (hinv.riemannFanAvg_mem huL huR he₀ (by norm_num) (by norm_num)).1
  rw [riemannFanAvg_def, normalFlux_single, normalFlux_single] at hρ_pos
  change 0 < (2 : ℝ)⁻¹ * (uL.1 + uR.1) - 2 * ((eulerFlux γ 0 uR).1 - (eulerFlux γ 0 uL).1)
    at hρ_pos
  simp [uL, uR, e₀, EuclideanSpace.single] at hρ_pos
  linarith

end EulerInvariantDomain

/-! ### 3. Sections 5.1 & 5.2 Benchmark Initial Data (`\label{tab:RP_IC_LP}` & DMR) -/

section BenchmarkInitialData

/-- Mapping from 1D primitive variables $(\rho, v, p)$ to conservative 1D Euler variables
$(\rho, \rho v, p / (\gamma - 1) + \frac{1}{2}\rho v^2)$. -/
def consOfPrim1D (γ ρ v p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (ρ, WithLp.toLp 2 (fun _ ↦ ρ * v), p / (γ - 1) + (1 / 2) * ρ * v ^ 2)

theorem consOfPrim1D_def (γ ρ v p : ℝ) :
    consOfPrim1D γ ρ v p =
      (ρ, WithLp.toLp 2 (fun _ ↦ ρ * v), p / (γ - 1) + (1 / 2) * ρ * v ^ 2) := rfl

@[simp, grind =] theorem consOfPrim1D_fst (γ ρ v p : ℝ) : (consOfPrim1D γ ρ v p).1 = ρ := rfl

@[simp, grind =]
theorem consOfPrim1D_momentum_apply (γ ρ v p : ℝ) (i : Fin 1) :
    (consOfPrim1D γ ρ v p).2.1 i = ρ * v := rfl

@[simp, grind =]
theorem consOfPrim1D_energy (γ ρ v p : ℝ) :
    (consOfPrim1D γ ρ v p).2.2 = p / (γ - 1) + (1 / 2) * ρ * v ^ 2 := rfl

/-- Volumetric internal energy of `consOfPrim1D γ ρ v p` equals $p / (\gamma - 1)$. -/
@[simp, grind =]
theorem internalEnergyOfCons_consOfPrim1D (γ ρ v p : ℝ) :
    internalEnergyOfCons (consOfPrim1D γ ρ v p) = p / (γ - 1) := by
  rw [internalEnergyOfCons_def, kineticEnergyOfCons_def, consOfPrim1D_energy,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, consOfPrim1D_momentum_apply, Real.norm_eq_abs,
    sq_abs, consOfPrim1D_fst]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · have hq : (ρ * v) ^ 2 / (2 * ρ) = (1 / 2) * ρ * v ^ 2 := by
      apply (div_eq_iff (mul_ne_zero two_ne_zero hρ)).mpr; ring
    rw [hq]; ring

/-- Polytropic pressure of `consOfPrim1D γ ρ v p` at $\gamma \ne 1$ recovers $p$. -/
theorem eulerPressureOfCons_consOfPrim1D {γ : ℝ} (hγ : γ ≠ 1) (ρ v p : ℝ) :
    eulerPressureOfCons γ (consOfPrim1D γ ρ v p) = p := by
  rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, internalEnergyOfCons_consOfPrim1D,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hγ)]

/-- Admissibility characterization `consOfPrim1D γ ρ v p ∈ eulerAdmissibleSet 1 ↔ 0 < ρ ∧ 0 < p`
for $\gamma > 1$. -/
@[grind =]
theorem consOfPrim1D_mem_eulerAdmissibleSet_iff {γ ρ v p : ℝ} (hγ : 1 < γ) :
    consOfPrim1D γ ρ v p ∈ eulerAdmissibleSet 1 ↔ 0 < ρ ∧ 0 < p := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have heq : (consOfPrim1D γ ρ v p).2.2 - ‖(consOfPrim1D γ ρ v p).2.1‖ ^ 2 / (2 * ρ) =
      p / (γ - 1) := by
    simpa [internalEnergyOfCons_def, kineticEnergyOfCons_def] using
      internalEnergyOfCons_consOfPrim1D γ ρ v p
  rw [mem_eulerAdmissibleSet_iff, consOfPrim1D_fst, heq, div_pos_iff_of_pos_right hγ1]

/-- Sod shock-tube left initial state $(\rho_L, u_L, p_L) = (1, 0, 1)$ at $\gamma = 7 / 5$. -/
def sodLeftState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := consOfPrim1D (7 / 5) 1 0 1
theorem sodLeftState_def : sodLeftState = consOfPrim1D (7 / 5) 1 0 1 := rfl
@[simp, grind =] theorem sodLeftState_fst : sodLeftState.1 = 1 := rfl

/-- Sod shock-tube right initial state $(\rho_R, u_R, p_R) = (1/8, 0, 1/10)$ at $\gamma = 7/5$. -/
def sodRightState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := consOfPrim1D (7 / 5) (1 / 8) 0 (1 / 10)
theorem sodRightState_def : sodRightState = consOfPrim1D (7 / 5) (1 / 8) 0 (1 / 10) := rfl
@[simp, grind =] theorem sodRightState_fst : sodRightState.1 = 1 / 8 := rfl

/-- Sod shock-tube initial discontinuity abscissa $x_0 = 0$. -/
def sodInterfaceX : ℝ := 0
theorem sodInterfaceX_def : sodInterfaceX = 0 := rfl
@[simp, grind =] theorem sodInterfaceX_eq : sodInterfaceX = 0 := rfl

/-- Lax shock-tube left initial state $(\rho_L, u_L, p_L) = (0.445, 0.698, 3.528)$ at
$\gamma = 7 / 5$. -/
def laxLeftState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  consOfPrim1D (7 / 5) (445 / 1000) (698 / 1000) (3528 / 1000)
theorem laxLeftState_def :
    laxLeftState = consOfPrim1D (7 / 5) (445 / 1000) (698 / 1000) (3528 / 1000) := rfl
@[simp, grind =] theorem laxLeftState_fst : laxLeftState.1 = 445 / 1000 := rfl

/-- Lax shock-tube right initial state $(\rho_R, u_R, p_R) = (0.5, 0, 0.571)$ at $\gamma = 7/5$. -/
def laxRightState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  consOfPrim1D (7 / 5) (1 / 2) 0 (571 / 1000)
theorem laxRightState_def : laxRightState = consOfPrim1D (7 / 5) (1 / 2) 0 (571 / 1000) := rfl
@[simp, grind =] theorem laxRightState_fst : laxRightState.1 = 1 / 2 := rfl

/-- Lax shock-tube initial discontinuity abscissa $x_0 = 0$. -/
def laxInterfaceX : ℝ := 0
theorem laxInterfaceX_def : laxInterfaceX = 0 := rfl
@[simp, grind =] theorem laxInterfaceX_eq : laxInterfaceX = 0 := rfl

/-- Toro Problem 4 left initial state $(\rho_L, u_L, p_L) = (5.99924, 19.5975, 460.894)$ at
$\gamma = 7 / 5$. -/
def toro4LeftState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  consOfPrim1D (7 / 5) (599924 / 100000) (195975 / 10000) (460894 / 1000)
theorem toro4LeftState_def :
    toro4LeftState = consOfPrim1D (7 / 5) (599924 / 100000) (195975 / 10000) (460894 / 1000) := rfl
@[simp, grind =] theorem toro4LeftState_fst : toro4LeftState.1 = 599924 / 100000 := rfl

/-- Toro Problem 4 right initial state $(\rho_R, u_R, p_R) = (5.99242, -6.19633, 46.0950)$ at
$\gamma = 7 / 5$. -/
def toro4RightState : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  consOfPrim1D (7 / 5) (599242 / 100000) (-619633 / 100000) (460950 / 10000)
theorem toro4RightState_def :
    toro4RightState =
      consOfPrim1D (7 / 5) (599242 / 100000) (-619633 / 100000) (460950 / 10000) := rfl
@[simp, grind =] theorem toro4RightState_fst : toro4RightState.1 = 599242 / 100000 := rfl

/-- Toro Problem 4 initial discontinuity abscissa $x_0 = -0.1$. -/
def toro4InterfaceX : ℝ := -1 / 10
theorem toro4InterfaceX_def : toro4InterfaceX = -1 / 10 := rfl
@[simp, grind =] theorem toro4InterfaceX_eq : toro4InterfaceX = -1 / 10 := rfl

/-- Two-dimensional Double Mach Reflection pre-shock ambient state at rest
$(\rho, \mathbf{v}, p) = (7 / 5, \mathbf{0}, 1)$ at $\gamma = 7 / 5$. -/
def dmrPreShockState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (7 / 5, 0, 1 / (7 / 5 - 1))
theorem dmrPreShockState_def : dmrPreShockState = (7 / 5, 0, 1 / (7 / 5 - 1)) := rfl
@[simp, grind =] theorem dmrPreShockState_fst : dmrPreShockState.1 = 7 / 5 := rfl
@[simp, grind =] theorem dmrPreShockState_momentum : dmrPreShockState.2.1 = 0 := rfl
@[simp, grind =] theorem dmrPreShockState_energy : dmrPreShockState.2.2 = 5 / 2 := by
  rw [dmrPreShockState_def]; norm_num

/-- `sodLeftState` belongs to `eulerAdmissibleSet 1`. -/
theorem sodLeftState_mem_eulerAdmissibleSet : sodLeftState ∈ eulerAdmissibleSet 1 := by
  rw [sodLeftState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `sodRightState` belongs to `eulerAdmissibleSet 1`. -/
theorem sodRightState_mem_eulerAdmissibleSet : sodRightState ∈ eulerAdmissibleSet 1 := by
  rw [sodRightState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `laxLeftState` belongs to `eulerAdmissibleSet 1`. -/
theorem laxLeftState_mem_eulerAdmissibleSet : laxLeftState ∈ eulerAdmissibleSet 1 := by
  rw [laxLeftState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `laxRightState` belongs to `eulerAdmissibleSet 1`. -/
theorem laxRightState_mem_eulerAdmissibleSet : laxRightState ∈ eulerAdmissibleSet 1 := by
  rw [laxRightState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `toro4LeftState` belongs to `eulerAdmissibleSet 1`. -/
theorem toro4LeftState_mem_eulerAdmissibleSet : toro4LeftState ∈ eulerAdmissibleSet 1 := by
  rw [toro4LeftState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `toro4RightState` belongs to `eulerAdmissibleSet 1`. -/
theorem toro4RightState_mem_eulerAdmissibleSet : toro4RightState ∈ eulerAdmissibleSet 1 := by
  rw [toro4RightState_def, consOfPrim1D_mem_eulerAdmissibleSet_iff (by norm_num)]; norm_num

/-- `dmrPreShockState` belongs to `eulerAdmissibleSet 2`. -/
theorem dmrPreShockState_mem_eulerAdmissibleSet : dmrPreShockState ∈ eulerAdmissibleSet 2 := by
  rw [mem_eulerAdmissibleSet_iff, dmrPreShockState_def]; norm_num

/-- Distinctness of the Sod left and right initial states. -/
theorem sodLeftState_ne_sodRightState : sodLeftState ≠ sodRightState := fun h ↦ by
  have h1 := congrArg Prod.fst h; norm_num [sodLeftState_fst, sodRightState_fst] at h1

/-- Distinctness of the Lax left and right initial states. -/
theorem laxLeftState_ne_laxRightState : laxLeftState ≠ laxRightState := fun h ↦ by
  have h1 := congrArg Prod.fst h; norm_num [laxLeftState_fst, laxRightState_fst] at h1

/-- Distinctness of the Toro 4 left and right initial states. -/
theorem toro4LeftState_ne_toro4RightState : toro4LeftState ≠ toro4RightState := fun h ↦ by
  have h1 := congrArg Prod.fst h; norm_num [toro4LeftState_fst, toro4RightState_fst] at h1

/-- Physical specific entropy of `sodLeftState` vanishes identically. -/
@[simp, grind =]
theorem eulerPhysicalSpecificEntropy_sodLeftState (Cv : ℝ) :
    eulerPhysicalSpecificEntropy (7 / 5) Cv sodLeftState = 0 := by
  rw [eulerPhysicalSpecificEntropy_def, sodLeftState_def,
    eulerPressureOfCons_consOfPrim1D (by norm_num), consOfPrim1D_fst,
    Real.one_rpow, div_self one_ne_zero, Real.log_one, mul_zero]

/-- Strict specific-entropy separation between `sodLeftState` and `sodRightState` for $C_v > 0$:
$0 = s(\text{sodLeftState}) < s(\text{sodRightState})$. -/
theorem eulerPhysicalSpecificEntropy_sod_lt {Cv : ℝ} (hCv : 0 < Cv) :
    eulerPhysicalSpecificEntropy (7 / 5) Cv sodLeftState <
      eulerPhysicalSpecificEntropy (7 / 5) Cv sodRightState := by
  rw [eulerPhysicalSpecificEntropy_sodLeftState, eulerPhysicalSpecificEntropy_def,
    sodRightState_def, eulerPressureOfCons_consOfPrim1D (by norm_num), consOfPrim1D_fst]
  have hpow_pos : 0 < (1 / 8 : ℝ) ^ (7 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt : (1 / 8 : ℝ) ^ (7 / 5 : ℝ) < 1 / 10 := by
    have hp5 : ((1 / 8 : ℝ) ^ (7 / 5 : ℝ)) ^ (5 : ℕ) < (1 / 10 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((1 / 8 : ℝ) ^ (7 / 5 : ℝ)) 5,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      norm_num
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 5]
  exact mul_pos hCv (Real.log_pos ((one_lt_div hpow_pos).mpr hpow_lt))

/-- For every $C_v \ne 0$, `sodLeftState` and `sodRightState` have distinct physical specific
entropies. -/
theorem eulerPhysicalSpecificEntropy_sod_ne {Cv : ℝ} (hCv : Cv ≠ 0) :
    eulerPhysicalSpecificEntropy (7 / 5) Cv sodLeftState ≠
      eulerPhysicalSpecificEntropy (7 / 5) Cv sodRightState := by
  rcases lt_or_gt_of_ne hCv with hneg | hpos
  · have hlt := eulerPhysicalSpecificEntropy_sod_lt (neg_pos.mpr hneg)
    rw [eulerPhysicalSpecificEntropy_sodLeftState] at hlt ⊢
    rw [eulerPhysicalSpecificEntropy_def, neg_mul] at hlt
    rw [eulerPhysicalSpecificEntropy_def]; linarith
  · exact (eulerPhysicalSpecificEntropy_sod_lt hpos).ne

end BenchmarkInitialData

/-! ### 4. Joint High-Order IDP Time-Step and Multi-Quasiconcave Limiter on Compressible Euler -/

section JointMainTheoremAndWitness

/-- Canonical three-constraint quasiconcave functional family for compressible Euler limiting:
mass density $\rho$ (`0`), volumetric internal energy $\rho e$ (`1`), and physical specific entropy
$s = C_v \log(p / \rho^\gamma)$ (`2`). -/
def eulerLimiterFunc {d : ℕ} (γ Cv : ℝ) :
    Fin 3 → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
  ![Prod.fst, internalEnergyOfCons, eulerPhysicalSpecificEntropy γ Cv]

theorem eulerLimiterFunc_def {d : ℕ} (γ Cv : ℝ) :
    eulerLimiterFunc (d := d) γ Cv =
      ![Prod.fst, internalEnergyOfCons, eulerPhysicalSpecificEntropy γ Cv] := rfl

@[simp, grind =]
theorem eulerLimiterFunc_zero {d : ℕ} (γ Cv : ℝ) : eulerLimiterFunc (d := d) γ Cv 0 = Prod.fst :=
  rfl

@[simp, grind =]
theorem eulerLimiterFunc_one {d : ℕ} (γ Cv : ℝ) :
    eulerLimiterFunc (d := d) γ Cv 1 = internalEnergyOfCons := rfl

@[simp, grind =]
theorem eulerLimiterFunc_two {d : ℕ} (γ Cv : ℝ) :
    eulerLimiterFunc (d := d) γ Cv 2 = eulerPhysicalSpecificEntropy γ Cv := rfl

/-- Simultaneous quasiconcavity of all three components of `eulerLimiterFunc γ Cv` on
`eulerAdmissibleSet d` for $\gamma > 1$ and $C_v > 0$. -/
theorem quasiconcaveOn_eulerLimiterFunc {d : ℕ} {γ Cv : ℝ} (hγ : 1 < γ) (hCv : 0 < Cv)
    (c : Fin 3) :
    QuasiconcaveOn ℝ (eulerAdmissibleSet d) (eulerLimiterFunc γ Cv c) := by
  fin_cases c
  · exact quasiconcaveOn_fst_eulerAdmissibleSet d
  · exact quasiconcaveOn_internalEnergyOfCons d
  · exact quasiconcaveOn_eulerPhysicalSpecificEntropy hγ hCv

/-- Simultaneous continuity of all three components of `eulerLimiterFunc γ Cv` on
`eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem continuousOn_eulerLimiterFunc {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (Cv : ℝ) (c : Fin 3) :
    ContinuousOn (eulerLimiterFunc γ Cv c) (eulerAdmissibleSet d) := by
  fin_cases c
  · exact continuousOn_fst_eulerAdmissibleSet d
  · exact continuousOn_internalEnergyOfCons d
  · exact continuousOn_eulerPhysicalSpecificEntropy hγ Cv

/-- Positive-cone scaling invariance of `eulerAdmissibleSet d`: if `U ∈ eulerAdmissibleSet d` and
$r > 0$, then `r • U ∈ eulerAdmissibleSet d` with `internalEnergyOfCons (r • U) = r *
internalEnergyOfCons U`. -/
theorem euler_admissibleSet_smul_mem {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU : U ∈ eulerAdmissibleSet d) {r : ℝ} (hr : 0 < r) :
    r • U ∈ eulerAdmissibleSet d ∧
      internalEnergyOfCons (r • U) = r * internalEnergyOfCons U := by
  have hint : (r • U).2.2 - ‖(r • U).2.1‖ ^ 2 / (2 * (r • U).1) =
      r * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) := by
    change r * U.2.2 - ‖r • U.2.1‖ ^ 2 / (2 * (r * U.1)) = r * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1))
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    field_simp [hr.ne', hU.1.ne']
  refine ⟨⟨mul_pos hr hU.1, hint.symm ▸ mul_pos hr hU.2⟩, ?_⟩
  rw [internalEnergyOfCons_def, kineticEnergyOfCons_def, internalEnergyOfCons_def,
    kineticEnergyOfCons_def]
  exact hint

/-- **Localized Pseudo-Equilibrium Existence for Multi-Dimensional Compressible Euler**:
for every $d \in \mathbb{N}$, $\gamma > 1$, closed cell contour $(s, \mathbf{n})$, and admissible
interior trace states `uMinus k ∈ eulerAdmissibleSet d`, there exist
$\mathbf{u}^\star \in \mathrm{eulerAdmissibleSet}\,d$ and positive face-wise wave speeds
$\lambda^\star_k > 0$ defining `localPseudoEquilibriumState`, bounding `eulerAcousticWaveSpeed`,
and satisfying the localized Rusanov balance. -/
theorem euler_exists_localPseudoEquilibrium {d Nf : ℕ} [NeZero Nf] {γ : ℝ} (hγ : 1 < γ)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ k, ‖n k‖ = 1) (hcl : SatisfiesSurfaceClosure s n)
    {uMinus : Fin Nf → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huMinus : ∀ k, uMinus k ∈ eulerAdmissibleSet d) :
    ∃ uStar ∈ eulerAdmissibleSet d, ∃ lamLoc : Fin Nf → ℝ,
      (∀ k : Fin Nf, 0 < lamLoc k) ∧
      uStar = localPseudoEquilibriumState (eulerFlux γ) s n uMinus lamLoc ∧
      (∀ k : Fin Nf, eulerAcousticWaveSpeed γ uStar (uMinus k) (n k) ≤ lamLoc k) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux (eulerFlux γ) (lamLoc k) uStar (uMinus k) (n k) = 0 :=
  exists_localPseudoEquilibrium_of_continuousOn (isInvariantDomain_eulerAdmissibleSet hγ)
    hs hn hcl huMinus fun k ↦ continuousOn_eulerAcousticWaveSpeed_left γ (uMinus k) (n k)

/-- **End-to-End High-Order IDP Cell-Average and Multi-Quasiconcave Limiter Theorem for
Multi-Dimensional Compressible Euler**:
for any $d \in \mathbb{N}$, $\gamma > 1$, $C_v > 0$, $N_f \ge 1$, weights $(\nu, \beta)$ summing to
$1$, closed cell contour $(s, \mathbf{n})$, left-interface-IDP flux `hFlux` on
`eulerAdmissibleSet d`, and admissible states `uVol i, uMinus k, uPlus k ∈ eulerAdmissibleSet d`:
1. There exist $\mathbf{u}^\star \in \text{eulerAdmissibleSet } d$ and $\lambda^\star > 0$
   satisfying Rusanov balance and `eulerAcousticWaveSpeed γ uStar (uMinus k) (n k) ≤ lamStar`;
2. Under $0 \le \Delta t$ and the high-order CFL condition, all face updates `uSurf k` and the
   updated cell average `uAvgNext` lie in `eulerAdmissibleSet d` and `uAvgNext` satisfies
   `cellQuasiconcaveBound ψ uVol uSurf ≤ ψ uAvgNext` for $\rho$, $\rho e$, and $s$;
3. Scaling any candidate profile `uCand` in `eulerAdmissibleSet d` with quadrature average
   `uAvgNext` around `uAvgNext` via `multiQuasiconcaveTheta` preserves `uAvgNext` identically while
   keeping all limited evaluations in `eulerAdmissibleSet d` and enforcing the cell lower bounds on
   $\rho$, $\rho e$, and $s$ simultaneously across all volume and face nodes. -/
theorem euler_highOrder_idp_step_and_limiter {d Nv Nf : ℕ} [NeZero Nf] {γ Cv : ℝ}
    (hγ : 1 < γ) (hCv : 0 < Cv)
    {ν : Fin Nv → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s β : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (hβ : ∀ k, 0 < β k)
    (hsum : (∑ i : Fin Nv, ν i) + ∑ k : Fin Nf, β k = 1)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n)
    {hFlux : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hFlux_idp : SatisfiesLeftInterfaceIDP (eulerFlux γ) (eulerAcousticWaveSpeed γ)
      (eulerAdmissibleSet d) hFlux)
    {uVol : Fin Nv → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huVol : ∀ i, uVol i ∈ eulerAdmissibleSet d)
    {uMinus uPlus : Fin Nf → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huMinus : ∀ k, uMinus k ∈ eulerAdmissibleSet d)
    (huPlus : ∀ k, uPlus k ∈ eulerAdmissibleSet d) :
    let hS : (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)).Nonempty :=
      ⟨Sum.inr ⟨0, NeZero.pos Nf⟩, Finset.mem_univ _⟩
    ∃ uStar ∈ eulerAdmissibleSet d, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar = pseudoEquilibriumState (eulerFlux γ) s n uMinus lamStar ∧
      (∀ k : Fin Nf, eulerAcousticWaveSpeed γ uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux (eulerFlux γ) lamStar uStar (uMinus k) (n k) = 0 ∧
      ∀ Δt : ℝ, 0 ≤ Δt →
        (∀ k : Fin Nf,
          Δt * (s k / β k) *
            max lamStar (eulerAcousticWaveSpeed γ (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) →
        let uAvg := (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k
        let uAvgNext := uAvg - Δt • ∑ k : Fin Nf, s k • hFlux (uMinus k) (uPlus k) (n k)
        let uSurf := faceIDPUpdate (eulerFlux γ) hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar)
        let m : Fin 3 → ℝ := fun c ↦ cellQuasiconcaveBound (eulerLimiterFunc γ Cv c) uVol uSurf
        (∀ k : Fin Nf, uSurf k ∈ eulerAdmissibleSet d) ∧
        uAvgNext ∈ eulerAdmissibleSet d ∧
        cellQuasiconcaveBound Prod.fst uVol uSurf ≤ uAvgNext.1 ∧
        cellQuasiconcaveBound internalEnergyOfCons uVol uSurf ≤ internalEnergyOfCons uAvgNext ∧
        cellQuasiconcaveBound (eulerPhysicalSpecificEntropy γ Cv) uVol uSurf ≤
          eulerPhysicalSpecificEntropy γ Cv uAvgNext ∧
        ∀ uCand : Fin Nv ⊕ Fin Nf → ℝ × EuclideanSpace ℝ (Fin d) × ℝ,
          (∀ z, uCand z ∈ eulerAdmissibleSet d) →
          (∑ i : Fin Nv, ν i • uCand (Sum.inl i)) +
              (∑ k : Fin Nf, β k • uCand (Sum.inr k)) = uAvgNext →
          let θ := multiQuasiconcaveTheta (Finset.univ : Finset (Fin 3))
            (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)) hS (eulerLimiterFunc γ Cv) m uAvgNext uCand
          let uLim := entropyScalingPath uAvgNext uCand θ
          θ ∈ Icc (0 : ℝ) 1 ∧
          (∑ i : Fin Nv, ν i • uLim (Sum.inl i)) +
              (∑ k : Fin Nf, β k • uLim (Sum.inr k)) = uAvgNext ∧
          (∀ z : Fin Nv ⊕ Fin Nf, uLim z ∈ eulerAdmissibleSet d ∧
            cellQuasiconcaveBound Prod.fst uVol uSurf ≤ (uLim z).1 ∧
            cellQuasiconcaveBound internalEnergyOfCons uVol uSurf ≤
              internalEnergyOfCons (uLim z) ∧
            cellQuasiconcaveBound (eulerPhysicalSpecificEntropy γ Cv) uVol uSurf ≤
              eulerPhysicalSpecificEntropy γ Cv (uLim z)) := by
  intro hS
  have hinv := isInvariantDomain_eulerAdmissibleSet (d := d) hγ
  obtain ⟨uStar, huStar, lamStar, hlam_pos, huStar_eq, hlam_ge, hbal⟩ :=
    exists_pseudoEquilibrium_of_continuousOn hinv hs hn hcl huMinus
      fun k ↦ continuousOn_eulerAcousticWaveSpeed_left γ (uMinus k) (n k)
  refine ⟨uStar, huStar, lamStar, hlam_pos, huStar_eq, hlam_ge, hbal, fun Δt hΔt hcfl ↦ ?_⟩
  intro uAvg uAvgNext uSurf m
  have hstep := cellAverage_mem_invariantDomain_of_cfl hinv hFlux_idp hΔt hν
    (fun k ↦ (hs k).le) hβ hsum hn huVol huMinus huPlus huStar hlam_pos hlam_ge rfl rfl hbal hcfl
  have hm_le : ∀ c : Fin 3, m c ≤ eulerLimiterFunc γ Cv c uAvgNext :=
    fun c ↦ hstep.2.2 (eulerLimiterFunc γ Cv c) (quasiconcaveOn_eulerLimiterFunc hγ hCv c)
  refine ⟨hstep.1, hstep.2.1, hm_le 0, hm_le 1, hm_le 2, fun uCand huCand hquad ↦ ?_⟩
  intro θ uLim
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := multiQuasiconcaveTheta_mem_Icc hS fun c _ ↦ hm_le c
  have hcons : (∑ i : Fin Nv, ν i • uLim (Sum.inl i)) +
      (∑ k : Fin Nf, β k • uLim (Sum.inr k)) = uAvgNext :=
    split_quadrature_multiQuasiconcaveTheta_eq Finset.univ Finset.univ hS (eulerLimiterFunc γ Cv) m
      hsum hquad
  have hlim := multiQuasiconcaveTheta_mem_and_le_of_continuousOn
    (C := (Finset.univ : Finset (Fin 3))) (S := Finset.univ) hS
    (convex_eulerAdmissibleSet d) hstep.2.1 (fun z _ ↦ huCand z)
    (fun c _ ↦ quasiconcaveOn_eulerLimiterFunc hγ hCv c)
    (fun c _ ↦ hm_le c) (fun c _ ↦ continuousOn_eulerLimiterFunc hγ Cv c)
  exact ⟨hθ_mem, hcons, fun z ↦ ⟨hlim.1 z (Finset.mem_univ z),
    hlim.2 0 (Finset.mem_univ 0) z (Finset.mem_univ z),
    hlim.2 1 (Finset.mem_univ 1) z (Finset.mem_univ z),
    hlim.2 2 (Finset.mem_univ 2) z (Finset.mem_univ z)⟩⟩

/-- **Zero-Hypothesis Concrete 1D Sod Shock-Tube IDP Step and Limiter Witness**:
instantiates the full high-order compressible Euler pipeline at $\gamma = 7 / 5$, $C_v = 1$ on the
cell immediately left of the Sod diaphragm (`uVol = ![sodLeftState]`,
`uMinus = ![sodLeftState, sodLeftState]`, `uPlus = ![sodLeftState, sodRightState]`) with
`eulerRusanovFlux (7 / 5)`, positive time step $\Delta t = 1 / 8$, pseudo-equilibrium
$(\mathbf{u}^\star, \lambda^\star) = (\text{sodLeftState}, 2)$, and an explicit oscillatory
admissible candidate profile `uCand` whose unscaled right-trace density violates the cell lower
bound (`(uCand (Sum.inr 1)).1 < m 0`), proving that the repaired scaling parameter satisfies
`θ ∈ Set.Ioo 0 1` ($0 < \theta < 1$), preserves `uAvgNext` identically, keeps all limited states
in `eulerAdmissibleSet 1`, and enforces the cell lower bounds on $\rho$, $\rho e$, and $s$
simultaneously. -/
theorem sod_euler_idp_limiter_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let n : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![-e₀, e₀]
    let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let ν : Fin 1 → ℝ := ![1 / 2]
    let uVol : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ![sodLeftState]
    let uMinus : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ![sodLeftState, sodLeftState]
    let uPlus : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := ![sodLeftState, sodRightState]
    let Δt : ℝ := 1 / 8
    let uStar := sodLeftState
    let lamStar : ℝ := 2
    let uAvg := (∑ i : Fin 1, ν i • uVol i) + ∑ k : Fin 2, β k • uMinus k
    let uAvgNext := uAvg - Δt • ∑ k : Fin 2, s k • eulerRusanovFlux (7 / 5) (uMinus k) (uPlus k)
      (n k)
    let uSurf := faceIDPUpdate (eulerFlux (7 / 5)) (eulerRusanovFlux (7 / 5)) Δt s β n uMinus uPlus
      uStar (fun _ ↦ lamStar)
    let m : Fin 3 → ℝ := fun c ↦ cellQuasiconcaveBound (eulerLimiterFunc (7 / 5) 1 c) uVol uSurf
    let uCand : Fin 1 ⊕ Fin 2 → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
      Sum.elim (fun _ ↦ uAvgNext) ![(3 / 2 : ℝ) • uAvgNext, (1 / 2 : ℝ) • uAvgNext]
    let hS : (Finset.univ : Finset (Fin 1 ⊕ Fin 2)).Nonempty :=
      ⟨Sum.inl 0, Finset.mem_univ _⟩
    let θ := multiQuasiconcaveTheta (Finset.univ : Finset (Fin 3))
      (Finset.univ : Finset (Fin 1 ⊕ Fin 2)) hS (eulerLimiterFunc (7 / 5) 1) m uAvgNext uCand
    let uLim := entropyScalingPath uAvgNext uCand θ
    SatisfiesSurfaceClosure s n ∧
      uStar = pseudoEquilibriumState (eulerFlux (7 / 5)) s n uMinus lamStar ∧
      (∀ k : Fin 2, eulerAcousticWaveSpeed (7 / 5) uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin 2, s k • rusanovDirFlux (eulerFlux (7 / 5)) lamStar uStar (uMinus k) (n k) = 0 ∧
      (∀ k : Fin 2,
        Δt * (s k / β k) *
          max lamStar (eulerAcousticWaveSpeed (7 / 5) (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) ∧
      (∀ k : Fin 2, uSurf k ∈ eulerAdmissibleSet 1) ∧
      uAvgNext ∈ eulerAdmissibleSet 1 ∧
      (∀ z : Fin 1 ⊕ Fin 2, uCand z ∈ eulerAdmissibleSet 1) ∧
      (∑ i : Fin 1, ν i • uCand (Sum.inl i)) +
          (∑ k : Fin 2, β k • uCand (Sum.inr k)) = uAvgNext ∧
      (uCand (Sum.inr 1)).1 < m 0 ∧
      θ ∈ Ioo (0 : ℝ) 1 ∧
      (∑ i : Fin 1, ν i • uLim (Sum.inl i)) +
          (∑ k : Fin 2, β k • uLim (Sum.inr k)) = uAvgNext ∧
      (∀ z : Fin 1 ⊕ Fin 2, uLim z ∈ eulerAdmissibleSet 1 ∧
        m 0 ≤ (uLim z).1 ∧
        m 1 ≤ internalEnergyOfCons (uLim z) ∧
        m 2 ≤ eulerPhysicalSpecificEntropy (7 / 5) 1 (uLim z)) := by
  intro e₀ n s β ν uVol uMinus uPlus Δt uStar lamStar uAvg uAvgNext uSurf m uCand hS θ uLim
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hs_pos : ∀ k : Fin 2, 0 < s k := Fin.forall_fin_two.mpr ⟨by norm_num [s], by norm_num [s]⟩
  have hβ_pos : ∀ k : Fin 2, 0 < β k := Fin.forall_fin_two.mpr ⟨by norm_num [β], by norm_num [β]⟩
  have hν_nn : ∀ i : Fin 1, 0 ≤ ν i := Fin.forall_fin_one.mpr (by norm_num [ν])
  have hsum : (∑ i : Fin 1, ν i) + ∑ k : Fin 2, β k = 1 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [ν, β]
  have hn_norm : ∀ k : Fin 2, ‖n k‖ = 1 :=
    Fin.forall_fin_two.mpr ⟨by simp [n, norm_neg, he₀_norm], by simp [n, he₀_norm]⟩
  have hcl : SatisfiesSurfaceClosure s n := by
    rw [satisfiesSurfaceClosure_iff, Fin.sum_univ_two]
    simp only [s, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; module
  have huStar_eq : uStar = pseudoEquilibriumState (eulerFlux (7 / 5)) s n uMinus lamStar := by
    have hconst : uMinus = fun _ ↦ sodLeftState := funext fun k ↦ by fin_cases k <;> rfl
    rw [hconst, pseudoEquilibriumState_const (eulerFlux (7 / 5)) hs_pos hcl sodLeftState lamStar]
  have hbal :
      ∑ k : Fin 2, s k • rusanovDirFlux (eulerFlux (7 / 5)) lamStar uStar (uMinus k) (n k) = 0 :=
    (rusanov_balance_iff_eq_pseudoEquilibriumState (eulerFlux (7 / 5)) hs_pos hcl uMinus uStar
      (by norm_num : (0 : ℝ) < lamStar)).mpr huStar_eq
  have hvelL : velocityOfCons sodLeftState = 0 := by
    ext i; rw [Fin.eq_zero i, velocityOfCons_apply, sodLeftState_def, consOfPrim1D_momentum_apply,
      consOfPrim1D_fst]; norm_num
  have hvelR : velocityOfCons sodRightState = 0 := by
    ext i; rw [Fin.eq_zero i, velocityOfCons_apply, sodRightState_def, consOfPrim1D_momentum_apply,
      consOfPrim1D_fst]; norm_num
  have hcL_eq : eulerSoundSpeed (7 / 5) sodLeftState = Real.sqrt (7 / 5) := by
    rw [eulerSoundSpeed_def, sodLeftState_def, eulerPressureOfCons_consOfPrim1D (by norm_num),
      consOfPrim1D_fst]; norm_num
  have hcR_eq : eulerSoundSpeed (7 / 5) sodRightState = Real.sqrt (28 / 25) := by
    rw [eulerSoundSpeed_def, sodRightState_def, eulerPressureOfCons_consOfPrim1D (by norm_num),
      consOfPrim1D_fst]; congr 1; norm_num
  have hcL_gt1 : 1 < Real.sqrt (7 / 5) :=
    (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hcL_lt2 : Real.sqrt (7 / 5) < 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hcR_lt2 : Real.sqrt (28 / 25) < 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hws_star : ∀ k : Fin 2,
      eulerAcousticWaveSpeed (7 / 5) uStar (uMinus k) (n k) ≤ lamStar := by
    rw [Fin.forall_fin_two]; constructor <;>
    · dsimp only [uStar, uMinus, lamStar]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        eulerAcousticWaveSpeed_self, hvelL, inner_zero_left, abs_zero, zero_add, hcL_eq]
      exact hcL_lt2.le
  have hws_pm : ∀ k : Fin 2,
      eulerAcousticWaveSpeed (7 / 5) (uMinus k) (uPlus k) (n k) ≤ lamStar := by
    rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · dsimp only [uMinus, uPlus, lamStar]
      simp only [Matrix.cons_val_zero, eulerAcousticWaveSpeed_self, hvelL, inner_zero_left,
        abs_zero, zero_add, hcL_eq]
      exact hcL_lt2.le
    · dsimp only [uMinus, uPlus, lamStar]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [eulerAcousticWaveSpeed_def, hvelL, hvelR, inner_zero_left, abs_zero, zero_add, zero_add,
        hcL_eq, hcR_eq]
      exact max_le hcL_lt2.le hcR_lt2.le
  have hcfl : ∀ k : Fin 2,
      Δt * (s k / β k) *
        max lamStar (eulerAcousticWaveSpeed (7 / 5) (uMinus k) (uPlus k) (n k)) ≤ 1 / 2 := by
    intro k; rw [max_eq_left (hws_pm k)]; fin_cases k <;> norm_num [Δt, s, β, lamStar]
  have huVol_mem : ∀ i : Fin 1, uVol i ∈ eulerAdmissibleSet 1 :=
    Fin.forall_fin_one.mpr sodLeftState_mem_eulerAdmissibleSet
  have huMinus_mem : ∀ k : Fin 2, uMinus k ∈ eulerAdmissibleSet 1 :=
    Fin.forall_fin_two.mpr
      ⟨sodLeftState_mem_eulerAdmissibleSet, sodLeftState_mem_eulerAdmissibleSet⟩
  have huPlus_mem : ∀ k : Fin 2, uPlus k ∈ eulerAdmissibleSet 1 :=
    Fin.forall_fin_two.mpr
      ⟨sodLeftState_mem_eulerAdmissibleSet, sodRightState_mem_eulerAdmissibleSet⟩
  have hstep := cellAverage_mem_invariantDomain_of_cfl
    (isInvariantDomain_eulerAdmissibleSet (d := 1) hγ)
    (satisfiesInterfaceIDP_eulerRusanovFlux (d := 1) hγ).1
    (by norm_num : (0 : ℝ) ≤ Δt) hν_nn (fun k ↦ (hs_pos k).le) hβ_pos hsum hn_norm
    huVol_mem huMinus_mem huPlus_mem
    sodLeftState_mem_eulerAdmissibleSet (by norm_num : (0 : ℝ) < lamStar) hws_star rfl rfl hbal hcfl
  have huAvgNext_mem : uAvgNext ∈ eulerAdmissibleSet 1 := hstep.2.1
  have huCand_mem : ∀ z : Fin 1 ⊕ Fin 2, uCand z ∈ eulerAdmissibleSet 1 := by
    rintro (i | k)
    · exact huAvgNext_mem
    · fin_cases k
      · exact (euler_admissibleSet_smul_mem huAvgNext_mem (by norm_num : (0 : ℝ) < 3 / 2)).1
      · exact (euler_admissibleSet_smul_mem huAvgNext_mem (by norm_num : (0 : ℝ) < 1 / 2)).1
  have huCand_quad : (∑ i : Fin 1, ν i • uCand (Sum.inl i)) +
      (∑ k : Fin 2, β k • uCand (Sum.inr k)) = uAvgNext := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; dsimp only [ν, β, uCand]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    module
  have hm_le : ∀ c : Fin 3, m c ≤ eulerLimiterFunc (7 / 5) 1 c uAvgNext :=
    fun c ↦ hstep.2.2 (eulerLimiterFunc (7 / 5) 1 c)
      (quasiconcaveOn_eulerLimiterFunc hγ zero_lt_one c)
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := multiQuasiconcaveTheta_mem_Icc hS fun c _ ↦ hm_le c
  have huLim_quad : (∑ i : Fin 1, ν i • uLim (Sum.inl i)) +
      (∑ k : Fin 2, β k • uLim (Sum.inr k)) = uAvgNext :=
    split_quadrature_multiQuasiconcaveTheta_eq Finset.univ Finset.univ hS
      (eulerLimiterFunc (7 / 5) 1) m hsum huCand_quad
  have hlim := multiQuasiconcaveTheta_mem_and_le_of_continuousOn
    (C := (Finset.univ : Finset (Fin 3))) (S := Finset.univ) hS
    (convex_eulerAdmissibleSet 1) huAvgNext_mem (fun z _ ↦ huCand_mem z)
    (fun c _ ↦ quasiconcaveOn_eulerLimiterFunc hγ zero_lt_one c)
    (fun c _ ↦ hm_le c) (fun c _ ↦ continuousOn_eulerLimiterFunc hγ 1 c)
  have huSurf0 : uSurf 0 = sodLeftState := by
    dsimp only [uSurf]; rw [faceIDPUpdate_def]; dsimp only [uMinus, uPlus, uStar, n]
    simp only [Matrix.cons_val_zero, eulerRusanovFlux_self, rusanovDirFlux_self, sub_self,
      smul_zero, sub_zero]
  have hws_LR : eulerAcousticWaveSpeed (7 / 5) sodLeftState sodRightState e₀ =
      Real.sqrt (7 / 5) := by
    rw [eulerAcousticWaveSpeed_def, hvelL, hvelR, inner_zero_left, abs_zero, zero_add, zero_add,
      hcL_eq, hcR_eq]
    exact max_eq_left (Real.sqrt_le_sqrt (by norm_num))
  have hfluxL_fst : (normalFlux (eulerFlux (7 / 5)) e₀ sodLeftState).1 = 0 := by
    rw [normalFlux_single, eulerFlux_fst, sodLeftState_def, consOfPrim1D_momentum_apply]; norm_num
  have hfluxR_fst : (normalFlux (eulerFlux (7 / 5)) e₀ sodRightState).1 = 0 := by
    rw [normalFlux_single, eulerFlux_fst, sodRightState_def, consOfPrim1D_momentum_apply]; norm_num
  have huSurf1_fst : (uSurf 1).1 = 1 - (7 / 64) * Real.sqrt (7 / 5) := by
    dsimp only [uSurf]; rw [faceIDPUpdate_def]; dsimp only [uMinus, uPlus, uStar, n, Δt, s, β]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, eulerRusanovFlux_def,
      rusanovDirFlux_self]
    rw [rusanovDirFlux_def, hws_LR]
    change sodLeftState.1 - (1 / 8 * (1 / 2) / (1 / 4)) *
      (((2 : ℝ)⁻¹ * ((normalFlux (eulerFlux (7 / 5)) e₀ sodLeftState).1 +
          (normalFlux (eulerFlux (7 / 5)) e₀ sodRightState).1) -
        (Real.sqrt (7 / 5) / 2) * (sodRightState.1 - sodLeftState.1)) -
        (normalFlux (eulerFlux (7 / 5)) e₀ sodLeftState).1) = _
    rw [hfluxL_fst, hfluxR_fst, sodLeftState_fst, sodRightState_fst]; ring
  have huSurf1_mom : (uSurf 1).2.1 0 = 9 / 80 := by
    dsimp only [uSurf]; rw [faceIDPUpdate_def]; dsimp only [uMinus, uPlus, uStar, n, Δt, s, β]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, eulerRusanovFlux_def,
      rusanovDirFlux_self]
    rw [rusanovDirFlux_def, normalFlux_single, normalFlux_single]
    change sodLeftState.2.1 0 - (1 / 8 * (1 / 2) / (1 / 4)) *
      (((2 : ℝ)⁻¹ * ((eulerFlux (7 / 5) 0 sodLeftState).2.1 0 +
          (eulerFlux (7 / 5) 0 sodRightState).2.1 0) -
        (eulerAcousticWaveSpeed (7 / 5) sodLeftState sodRightState e₀ / 2) *
          (sodRightState.2.1 0 - sodLeftState.2.1 0)) -
        (eulerFlux (7 / 5) 0 sodLeftState).2.1 0) = 9 / 80
    simp only [eulerFlux_momentum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ite_true]
    rw [sodLeftState_def, sodRightState_def,
      eulerPressureOfCons_consOfPrim1D (by norm_num),
      eulerPressureOfCons_consOfPrim1D (by norm_num)]
    simp only [consOfPrim1D_momentum_apply, consOfPrim1D_fst]; norm_num
  have huAvgNext_comb : uAvgNext = (3 / 4 : ℝ) • sodLeftState + (1 / 4 : ℝ) • uSurf 1 := by
    have hdecomp := cellAverage_next_eq_convex_comb (eulerFlux (7 / 5)) (eulerRusanovFlux (7 / 5))
      (Δt := Δt) (ν := ν) (s := s) (uAvg := uAvg) (uAvgNext := uAvgNext) (uStar := uStar)
      (fun k ↦ (hβ_pos k).ne') n uVol uMinus uPlus (fun _ ↦ lamStar) rfl rfl hbal
    rw [hdecomp, Fin.sum_univ_one, Fin.sum_univ_two]
    change ν 0 • uVol 0 + (β 0 • uSurf 0 + β 1 • uSurf 1) = _
    rw [huSurf0]; dsimp only [ν, β, uVol]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; module
  have hm0_eq : m 0 = 1 - (7 / 64) * Real.sqrt (7 / 5) := by
    dsimp only [m]; rw [cellQuasiconcaveBound_of_neZero, eulerLimiterFunc_zero]
    have hvol_inf : (Finset.univ : Finset (Fin 1)).inf' Finset.univ_nonempty
        (fun i ↦ (uVol i).1) = 1 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq rfl)
        (Finset.le_inf' _ _ fun i _ ↦ by rw [Fin.eq_zero i]; exact le_rfl)
    have hsurf_inf : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun k ↦ (uSurf k).1) = 1 - (7 / 64) * Real.sqrt (7 / 5) := by
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq huSurf1_fst)
        (Finset.le_inf' _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩))
      · rw [huSurf0, sodLeftState_fst]; linarith
      · rw [huSurf1_fst]
    rw [hvol_inf, hsurf_inf, min_eq_right (by linarith)]
  have huAvgNext_fst : uAvgNext.1 = 1 - (7 / 256) * Real.sqrt (7 / 5) := by
    rw [huAvgNext_comb]
    change (3 / 4 : ℝ) * sodLeftState.1 + (1 / 4 : ℝ) * (uSurf 1).1 = _
    rw [sodLeftState_fst, huSurf1_fst]; ring
  have hviol : (uCand (Sum.inr 1)).1 < m 0 := by
    change (1 / 2 : ℝ) * uAvgNext.1 < m 0; rw [huAvgNext_fst, hm0_eq]; linarith
  have hθ_lt_one : θ < 1 := by
    rcases hθ_mem.2.eq_or_lt with h1 | hlt
    · exfalso
      have heq_lim : uLim (Sum.inr 1) = uCand (Sum.inr 1) := by
        dsimp only [uLim]; rw [h1, entropyScalingPath_one]
      have hge : m 0 ≤ (uLim (Sum.inr 1)).1 :=
        hlim.2 0 (Finset.mem_univ 0) (Sum.inr 1) (Finset.mem_univ _)
      rw [heq_lim] at hge; linarith
    · exact hlt
  have hm_lt : ∀ c : Fin 3, m c < eulerLimiterFunc (7 / 5) 1 c uAvgNext := by
    have hm_sod : ∀ c : Fin 3, m c ≤ eulerLimiterFunc (7 / 5) 1 c sodLeftState :=
      fun c ↦ cellQuasiconcaveBound_le_vol (eulerLimiterFunc (7 / 5) 1 c) uVol uSurf 0
    have hm_s1 : ∀ c : Fin 3, m c ≤ eulerLimiterFunc (7 / 5) 1 c (uSurf 1) :=
      fun c ↦ cellQuasiconcaveBound_le_surf (eulerLimiterFunc (7 / 5) 1 c) uVol uSurf 1
    intro c
    fin_cases c
    · change m 0 < eulerLimiterFunc (7 / 5) 1 0 uAvgNext
      rw [eulerLimiterFunc_zero, huAvgNext_fst, hm0_eq]; linarith
    · change m 1 < eulerLimiterFunc (7 / 5) 1 1 uAvgNext
      rw [eulerLimiterFunc_one, huAvgNext_comb]
      have hvel_ne : (uSurf 1).1 • sodLeftState.2.1 ≠ sodLeftState.1 • (uSurf 1).2.1 := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
        simp only [PiLp.smul_apply, smul_eq_mul, sodLeftState_fst, one_mul, huSurf1_mom] at h0
        rw [sodLeftState_def, consOfPrim1D_momentum_apply] at h0; norm_num at h0
      have hstr := internalEnergy_strict_convex_ineq (a := (3 / 4 : ℝ)) (b := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) sodLeftState_mem_eulerAdmissibleSet (hstep.1 1) hvel_ne
      simp only [← kineticEnergyOfCons_def, ← internalEnergyOfCons_def] at hstr
      have h1 : m 1 ≤ internalEnergyOfCons sodLeftState := hm_sod 1
      have h2 : m 1 ≤ internalEnergyOfCons (uSurf 1) := hm_s1 1
      linarith
    · change m 2 < eulerLimiterFunc (7 / 5) 1 2 uAvgNext
      rw [eulerLimiterFunc_two]
      have hne_st : sodLeftState ≠ uSurf 1 := fun heq ↦ by
        have h1 := congrArg Prod.fst heq; rw [sodLeftState_fst, huSurf1_fst] at h1; linarith
      have h1 := (le_eulerPhysicalSpecificEntropy_iff sodLeftState_mem_eulerAdmissibleSet).mp
        (hm_sod 2)
      have h2 := (le_eulerPhysicalSpecificEntropy_iff (hstep.1 1)).mp (hm_s1 2)
      have hsc := (strictConvexOn_eulerVolumetricEntropy (d := 1) hγ zero_lt_one).2
        sodLeftState_mem_eulerAdmissibleSet (hstep.1 1) hne_st
        (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      rw [← huAvgNext_comb] at hsc
      have hfst_comb : uAvgNext.1 = (3 / 4 : ℝ) * sodLeftState.1 + (1 / 4 : ℝ) * (uSurf 1).1 := by
        rw [huAvgNext_comb]; rfl
      simp only [smul_eq_mul] at hsc
      have hneg_val : eulerVolumetricEntropy (7 / 5) 1 uAvgNext + m 2 * uAvgNext.1 < 0 := by
        rw [hfst_comb]; linarith
      rw [eulerVolumetricEntropy_def, show -uAvgNext.1 * eulerPhysicalSpecificEntropy (7 / 5) 1
          uAvgNext + m 2 * uAvgNext.1 =
        uAvgNext.1 * (m 2 - eulerPhysicalSpecificEntropy (7 / 5) 1 uAvgNext) by ring] at hneg_val
      by_contra hge; push Not at hge
      linarith [mul_nonneg huAvgNext_mem.1.le (sub_nonneg.mpr hge)]
  have hθ_pos : 0 < θ := by
    have hnodal_pos : ∀ c : Fin 3, ∀ z : Fin 1 ⊕ Fin 2,
        0 < nodalQuasiconcaveTheta (eulerLimiterFunc (7 / 5) 1 c) (m c) uAvgNext (uCand z) := by
      intro c z
      let ray : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
        fun t ↦ (1 - t) • uAvgNext + t • uCand z
      have hray_cont : Continuous ray :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hray0 : ray 0 = uAvgNext := by simp [ray]
      have hc_at : ContinuousAt (fun t : ℝ ↦ eulerLimiterFunc (7 / 5) 1 c (ray t)) 0 :=
        ((continuousOn_eulerLimiterFunc hγ 1 c).continuousAt
          ((isOpen_eulerAdmissibleSet 1).mem_nhds (hray0 ▸ huAvgNext_mem))).comp
            hray_cont.continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hc_at.eventually (lt_mem_nhds (hray0.symm ▸ hm_lt c)))
      let t₀ : ℝ := min (1 / 2) (δ / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (half_pos hδ_pos)
      have ht₀_dist : dist t₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
      exact lt_of_lt_of_le ht₀_pos (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩
        ⟨⟨ht₀_pos.le, (min_le_left _ _).trans (by norm_num)⟩, (hδ ht₀_dist).le⟩)
    dsimp only [θ]; rw [multiQuasiconcaveTheta_of_nonempty Finset.univ_nonempty]
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ ?_
    rw [singleQuasiconcaveTheta_def]
    exact (Finset.lt_inf'_iff hS).mpr fun z _ ↦ hnodal_pos c z
  exact ⟨hcl, huStar_eq, hws_star, hbal, hcfl, hstep.1, huAvgNext_mem, huCand_mem, huCand_quad,
    hviol, ⟨hθ_pos, hθ_lt_one⟩, huLim_quad, fun z ↦ ⟨hlim.1 z (Finset.mem_univ z),
      hlim.2 0 (Finset.mem_univ 0) z (Finset.mem_univ z),
      hlim.2 1 (Finset.mem_univ 1) z (Finset.mem_univ z),
      hlim.2 2 (Finset.mem_univ 2) z (Finset.mem_univ z)⟩⟩

end JointMainTheoremAndWitness

end CompressibleEuler

end

end Papers.arxiv_2203_05452
