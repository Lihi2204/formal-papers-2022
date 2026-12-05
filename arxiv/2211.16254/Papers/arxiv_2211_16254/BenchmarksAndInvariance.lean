module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
   chemically reacting, compressible Euler equations. Part I: The one-dimensional case",
   arXiv:2211.16254, https://arxiv.org/abs/2211.16254, DOI:
   https://doi.org/10.1016/j.jcp.2024.112881. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.ChemicalKinetics
public import Papers.arxiv_2211_16254.ShiftedEnergyConcavity
public import Papers.arxiv_2211_16254.EntropyVariables
public import Papers.arxiv_2211_16254.EntropyConvexity
public import Papers.arxiv_2211_16254.SpecificEntropyLemmas
public import Papers.arxiv_2211_16254.TransportEBDG
public import Papers.arxiv_2211_16254.DgOdeDiscretization
public import Papers.arxiv_2211_16254.DgOdeEntropyStability
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
import PaperLib.NumericalAnalysis.SummationByParts.Operator

/-!
# Section 7 Benchmarks and Unconditional Non-Vacuity Witnesses (`arxiv-2211.16254`)

Provides concrete multicomponent gas mixtures, general primitive-to-conservative state
construction, Section 7 one-dimensional initial-condition admissibility verifications (thermal
bubble, Houim–Kuo and reversed $\mathrm{N}_2/\mathrm{He}$ shock tubes, and
$\mathrm{H}_2$–$\mathrm{O}_2$–$\mathrm{Ar}$ detonation wave), an exact SBP DGODE quadrature
consistency check with nonzero chemical source, and unconditional, non-degenerate joint-hypothesis
witnesses for **Theorem 1** (`thm:CFL-condition-1D`, Section 5.2), **Theorem 3** (Section 6.3.1),
and **Theorem 5** (Section 6.3.2) of Ching, Johnson, and Kercher, *"Positivity-preserving and
entropy-bounded discontinuous Galerkin method for the chemically reacting, compressible Euler
equations. Part I: The one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024)
112881) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16254

open Set NumericalAnalysis
open scoped BigOperators Matrix

/-! ### 1. Concrete Non-Degenerate Two-Species Mixtures and Reversible Mechanism -/

section ConcreteModels

/-- Concrete non-degenerate binary thermally perfect gas mixture with distinct species molecular
weights $W = (2, 32)$ (modeling $\mathrm{H}_2/\mathrm{O}_2$) and constant specific heats
$c_{p,i} = 2 R_i > R_i > 0$ with $b_{i0} = 0$. -/
def binaryGasMixture : ThermallyPerfectMixture 2 where
  R0 := 8
  Tref := 300
  Pref := 100000
  W := ![2, 32]
  href := fun i ↦ 2 * (8 / (![2, 32] : Fin 2 → ℝ) i) * 300
  sref := ![10, 5]
  np := 0
  cpCoeff := fun i _ ↦ 2 * (8 / (![2, 32] : Fin 2 → ℝ) i)
  hR0 := by norm_num
  hTref := by norm_num
  hPref := by norm_num
  hW := fun i ↦ by fin_cases i <;> norm_num
  hCv := fun i ↦ by
    fin_cases i
    · refine ⟨4, by norm_num, fun T _ ↦ ?_⟩
      simp
      norm_num
    · refine ⟨1 / 4, by norm_num, fun T _ ↦ ?_⟩
      simp
      norm_num

/-- Concrete symmetric two-species thermally perfect gas mixture ($W_0 = W_1 = 1$, $c_{p,i} = 2$,
$c_{v,i} = 1$, $h_{\mathrm{ref},i} = 2$, $s_{\mathrm{ref},i} = 0$, $R^0 = T_{\mathrm{ref}} =
P_{\mathrm{ref}} = 1$) admitting an exact chemical equilibrium at $C_0 = C_1 > 0$. -/
def symmetricIsomerMixture : ThermallyPerfectMixture 2 where
  R0 := 1
  Tref := 1
  Pref := 1
  W := fun _ ↦ 1
  href := fun _ ↦ 2
  sref := fun _ ↦ 0
  np := 0
  cpCoeff := fun _ _ ↦ 2
  hR0 := zero_lt_one
  hTref := zero_lt_one
  hPref := zero_lt_one
  hW := fun _ ↦ zero_lt_one
  hCv := fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp; norm_num⟩

/-- Reversible isomerization mechanism $A \rightleftharpoons B$ with unit forward rate constant
and prefactor. -/
def reversibleIsomerMechanism : ReactionMechanism 2 where
  nr := 1
  nuF := fun i _ ↦ if i = 0 then 1 else 0
  nuR := fun i _ ↦ if i = 1 then 1 else 0
  kf := fun _ _ ↦ 1
  prefactor := fun _ _ _ ↦ 1
  hkf := fun _ _ _ ↦ zero_lt_one
  hprefactor := fun _ _ _ _ _ _ ↦ zero_lt_one

theorem reversibleIsomerMechanism_massConserving :
    IsMassConservingMechanism symmetricIsomerMixture reversibleIsomerMechanism := by
  intro j
  rw [Fin.sum_univ_two, netStoich_apply, netStoich_apply]
  simp [symmetricIsomerMixture, reversibleIsomerMechanism]

private theorem binaryGasMixture_sum_np (f : Fin (binaryGasMixture.np + 1) → ℝ) :
    (∑ k, f k) = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

private theorem symmetricIsomerMixture_sum_np (f : Fin (symmetricIsomerMixture.np + 1) → ℝ) :
    (∑ k, f k) = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

private theorem binaryGasMixture_b0 (i : Fin 2) :
    internalEnergyCoeff binaryGasMixture i 0 = 0 := by
  rw [internalEnergyCoeff_zero, binaryGasMixture_sum_np]
  fin_cases i <;> simp [binaryGasMixture]

private theorem symmetricIsomerMixture_b0 (i : Fin 2) :
    internalEnergyCoeff symmetricIsomerMixture i 0 = 0 := by
  rw [internalEnergyCoeff_zero, symmetricIsomerMixture_sum_np]
  simp [symmetricIsomerMixture]

private theorem symmetricIsomerMixture_b1 (i : Fin 2) :
    internalEnergyCoeff symmetricIsomerMixture i 1 = 1 := by
  rw [internalEnergyCoeff_one, speciesGasConst_def]
  simp [symmetricIsomerMixture]
  norm_num

private theorem symmetricIsomer_strictAdmissible {e c₀ c₁ : ℝ}
    (he : 0 < e) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    IsStrictAdmissibleState symmetricIsomerMixture (mkState (fun _ : Fin 1 ↦ 0) e ![c₀, c₁]) := by
  refine isStrictAdmissibleState_of_conc_pos symmetricIsomerMixture
    (fun i ↦ by fin_cases i <;> simp [hc₀, hc₁]) ?_
  rw [shiftedInternalEnergyDensity_def, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [symmetricIsomerMixture_b0]
  simp [symmetricIsomerMixture, he]

private theorem binaryGas_strictAdmissible {m e c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (he : m ^ 2 / (2 * (2 * c₀ + 32 * c₁)) < e) :
    IsStrictAdmissibleState binaryGasMixture (mkState (fun _ : Fin 1 ↦ m) e ![c₀, c₁]) := by
  refine isStrictAdmissibleState_of_conc_pos binaryGasMixture
    (fun i ↦ by fin_cases i <;> simp [hc₀, hc₁]) ?_
  have hρ : density binaryGasMixture (mkState (fun _ : Fin 1 ↦ m) e ![c₀, c₁]) =
      2 * c₀ + 32 * c₁ := by
    rw [density_apply, Fin.sum_univ_two]
    simp [binaryGasMixture]
  rw [shiftedInternalEnergyDensity_def, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [binaryGasMixture_b0, hρ]
  simp only [stateTotalEnergy_mkState, stateMomentum_mkState, stateConc_mkState, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, sub_zero]
  linarith

end ConcreteModels

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witnesses for Theorems 1, 3, and 5 -/

section NonVacuityWitnesses

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1**
(`ebdg_cfl_invariance_strict` and `ebdg_cfl_invariance_admissible`, Section 5.2): constructs two
distinct strictly admissible states `y₁ ≠ y₂` in `binaryGasMixture` with equal concentrations and
distinct velocities ($v_1 = 0, v_2 = 1$), obtains a positive wave-speed bound `lam > 0` for the
physical 1D multicomponent Euler Lax–Friedrichs numerical flux `eulerLaxFriedrichsFlux`, and
certifies conservation, invariant-region preservation on both $\mathcal{G}_\sigma^+$ and
$\mathcal{G}_\sigma$, strict non-stationarity (`dgAverageUpdate ... ≠ yBar`), and both invariance
conclusions of Theorem 1 simultaneously. -/
theorem theorem1_ebdg_cfl_nonvacuity_witness :
    let mix := binaryGasMixture
    let y₁ : State 1 2 := mkState (fun _ ↦ 0) 100 ![1, 1]
    let y₂ : State 1 2 := mkState (fun _ ↦ 34) 200 ![1, 1]
    let σ := min (specificEntropy mix y₁) (specificEntropy mix y₂)
    let K : Finset (State 1 2) := {y₁, y₂}
    let yBar : State 1 2 := (1 / 2 : ℝ) • y₁ + (1 / 4 : ℝ) • y₁ + (1 / 4 : ℝ) • y₂
    ∃ lam dt : ℝ, 0 < lam ∧ 0 < dt ∧ dt * lam / 1 ≤ (1 / 2 : ℝ) * min (1 / 4) (1 / 4) ∧
      let FNum := eulerLaxFriedrichsFlux mix lam
      y₁ ≠ y₂ ∧
      IsConservativeNumericalFlux FNum ∧
      IsInvariantRegionPreservingOn (StrictEntropyBoundedSet mix σ) (K : Set (State 1 2))
        FNum lam ∧
      IsInvariantRegionPreservingOn (EntropyBoundedSet mix σ) (K : Set (State 1 2))
        FNum lam ∧
      dgAverageUpdate FNum dt 1 yBar y₁ y₂ y₂ y₂ ≠ yBar ∧
      dgAverageUpdate FNum dt 1 yBar y₁ y₂ y₂ y₂ ∈ StrictEntropyBoundedSet mix σ ∧
      dgAverageUpdate FNum dt 1 yBar y₁ y₂ y₂ y₂ ∈ EntropyBoundedSet mix σ := by
  intro mix y₁ y₂ σ K yBar
  have hy₁ : IsStrictAdmissibleState mix y₁ :=
    binaryGas_strictAdmissible (by norm_num) (by norm_num) (by norm_num)
  have hy₂ : IsStrictAdmissibleState mix y₂ :=
    binaryGas_strictAdmissible (by norm_num) (by norm_num) (by norm_num)
  have hne : y₁ ≠ y₂ := by
    intro h
    have hm := congrArg (fun z ↦ stateTotalEnergy z) h
    simp [y₁, y₂] at hm
  have hy₁_mem : y₁ ∈ StrictEntropyBoundedSet mix σ :=
    (mem_strictEntropyBoundedSet_iff mix σ y₁).mpr ⟨hy₁, min_le_left _ _⟩
  have hy₂_mem : y₂ ∈ StrictEntropyBoundedSet mix σ :=
    (mem_strictEntropyBoundedSet_iff mix σ y₂).mpr ⟨hy₂, min_le_right _ _⟩
  have hK_sub : (K : Set (State 1 2)) ⊆ StrictEntropyBoundedSet mix σ := by
    intro z hz
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hy₁_mem
    · exact hy₂_mem
  obtain ⟨lam₁, hlam₁_pos, hirp_s_all⟩ :=
    exists_waveSpeed_eulerLaxFriedrichs_irp_strict mix σ K hK_sub
  obtain ⟨lam₂, hlam₂_pos, hirp_a_all⟩ :=
    exists_waveSpeed_eulerLaxFriedrichs_irp_admissible mix σ K hK_sub
  let lam : ℝ := max lam₁ lam₂
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₁_pos (le_max_left _ _)
  let dt : ℝ := 1 / (8 * lam)
  have hdt_pos : 0 < dt := by positivity
  have hcfl : dt * lam / 1 ≤ (1 / 2 : ℝ) * min (1 / 4) (1 / 4) := by
    have hmul : dt * lam = 1 / 8 := by
      dsimp only [dt]
      field_simp [hlam_pos.ne']
    rw [hmul, div_one]
    norm_num
  let FNum := eulerLaxFriedrichsFlux mix lam
  have hcons : IsConservativeNumericalFlux FNum :=
    isConservativeNumericalFlux_eulerLaxFriedrichs mix lam
  have hirp_s :
      IsInvariantRegionPreservingOn (StrictEntropyBoundedSet mix σ) (K : Set (State 1 2))
        FNum lam :=
    hirp_s_all lam (le_max_left _ _)
  have hirp_a :
      IsInvariantRegionPreservingOn (EntropyBoundedSet mix σ) (K : Set (State 1 2)) FNum lam :=
    hirp_a_all lam (le_max_right _ _)
  have hy₁K : y₁ ∈ (K : Set (State 1 2)) := by simp [K]
  have hy₂K : y₂ ∈ (K : Set (State 1 2)) := by simp [K]
  have hyBar_eq :
      yBar = (∑ _ : Fin 1, (1 / 2 : ℝ) • y₁) + (1 / 4 : ℝ) • y₁ + (1 / 4 : ℝ) • y₂ := by
    simp [yBar]
  have hstrict := ebdg_cfl_invariance_strict mix (ι := Fin 1) (K := (K : Set (State 1 2)))
    (σ := σ) (FNum := FNum) (lam := lam) (dt := dt) (h := 1) (θL := 1 / 4) (θR := 1 / 4)
    (θ := fun _ ↦ 1 / 2) (y := fun _ ↦ y₁)
    hyBar_eq (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (fun _ ↦ hy₁_mem) hy₁_mem hy₂_mem hy₂_mem hy₂_mem
    hy₁K hy₂K hy₂K hy₂K hcons hirp_s hdt_pos zero_lt_one hcfl
  have hadm := ebdg_cfl_invariance_admissible mix (ι := Fin 1) (K := (K : Set (State 1 2)))
    (σ := σ) (FNum := FNum) (lam := lam) (dt := dt) (h := 1) (θL := 1 / 4) (θR := 1 / 4)
    (θ := fun _ ↦ 1 / 2) (y := fun _ ↦ y₁)
    hyBar_eq (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (fun _ ↦ strictEntropyBoundedSet_subset mix σ hy₁_mem)
    (strictEntropyBoundedSet_subset mix σ hy₁_mem)
    (strictEntropyBoundedSet_subset mix σ hy₂_mem)
    (strictEntropyBoundedSet_subset mix σ hy₂_mem)
    (strictEntropyBoundedSet_subset mix σ hy₂_mem)
    hy₁K hy₂K hy₂K hy₂K hcons hirp_a hdt_pos zero_lt_one hcfl
  have hupd_ne : dgAverageUpdate FNum dt 1 yBar y₁ y₂ y₂ y₂ ≠ yBar := by
    intro heq
    have hρ₁ : density mix y₁ = 34 := by
      rw [density_apply, Fin.sum_univ_two]
      simp [mix, binaryGasMixture, y₁]
      norm_num
    have hρ₂ : density mix y₂ = 34 := by
      rw [density_apply, Fin.sum_univ_two]
      simp [mix, binaryGasMixture, y₂]
      norm_num
    have hv₁ : velocity mix y₁ 0 = 0 := by
      rw [velocity_apply, hρ₁]
      simp [y₁]
    have hv₂ : velocity mix y₂ 0 = 1 := by
      rw [velocity_apply, hρ₂]
      simp [y₂]
    have hF1 : stateConc (convectiveFlux mix 0 y₁) 0 = 0 := by
      rw [stateConc_convectiveFlux, hv₁, zero_mul]
    have hF2 : stateConc (convectiveFlux mix 0 y₂) 0 = 1 := by
      rw [stateConc_convectiveFlux, hv₂]
      simp [y₂]
    have hC1 : stateConc y₁ 0 = 1 := by simp [y₁]
    have hC2 : stateConc y₂ 0 = 1 := by simp [y₂]
    have hcomp := congrArg (fun z ↦ stateConc z 0) heq
    rw [dgAverageUpdate_def, div_one] at hcomp
    simp only [FNum, eulerLaxFriedrichsFlux_def, laxFriedrichsFlux_def,
      stateConc_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomp
    simp only [← stateConc_apply, hF1, hF2, hC1, hC2] at hcomp
    linarith
  exact ⟨lam, dt, hlam_pos, hdt_pos, hcfl, hne, hcons, hirp_s, hirp_a, hupd_ne, hstrict, hadm⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 3** (Section 6.3.1;
`ecNumericalState_symm`, `ecNumericalState_consistent`, `ecNumericalState_entropy_conservative`):
constructs two distinct strictly admissible states `yL ≠ yR` in `binaryGasMixture` and certifies
all three conclusions simultaneously. -/
theorem theorem2_ecNumericalState_nonvacuity_witness :
    let mix := binaryGasMixture
    let yL : State 1 2 := mkState (fun _ ↦ 2) 100 ![1, 1]
    let yR : State 1 2 := mkState (fun _ ↦ -1) 250 ![3, 2]
    yL ≠ yR ∧
      ecNumericalState mix yL yR = ecNumericalState mix yR yL ∧
      ecNumericalState mix yL yL = yL ∧
      (entropyVars mix yR - entropyVars mix yL) ⬝ᵥ ecNumericalState mix yL yR =
        entropyPotential mix yR - entropyPotential mix yL := by
  intro mix yL yR
  have hyL : IsStrictAdmissibleState mix yL :=
    binaryGas_strictAdmissible (by norm_num) (by norm_num) (by norm_num)
  have hyR : IsStrictAdmissibleState mix yR :=
    binaryGas_strictAdmissible (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hCL, hρL, hustarL⟩ := (isStrictAdmissibleState_iff mix yL).mp hyL
  obtain ⟨hCR, hρR, hustarR⟩ := (isStrictAdmissibleState_iff mix yR).mp hyR
  have hne : yL ≠ yR := by
    intro h
    have hm := congrArg (fun z ↦ stateTotalEnergy z) h
    simp [yL, yR] at hm
  exact ⟨hne, ecNumericalState_symm mix yL yR,
    ecNumericalState_consistent hCL hρL hustarL,
    ecNumericalState_entropy_conservative hCL hρL hustarL hCR hρR hustarR⟩

private theorem gllDiffMatrix_one_apply (i j : Fin 2) :
    SummationByParts.gllDiffMatrix 1 i j = if j = 0 then -(1 / 2 : ℝ) else 1 / 2 := by
  have hm := congr_fun
    (SummationByParts.gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) i
  have hrow := SummationByParts.sum_gllDiffMatrix_row 1 i
  rw [Fin.sum_univ_two] at hrow
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X, Polynomial.derivative_X,
    Polynomial.eval_one] at hm
  have hn0 : SummationByParts.gllRefNodes 1 0 = -1 := SummationByParts.gllRefNodes_zero 1
  have hn1 : SummationByParts.gllRefNodes 1 1 = 1 :=
    SummationByParts.gllRefNodes_last (P := 1) le_rfl
  rw [Fin.sum_univ_two, hn0, hn1] at hm
  fin_cases j
  · change SummationByParts.gllDiffMatrix 1 i 0 = if (0 : Fin 2) = 0 then -(1 / 2 : ℝ) else 1 / 2
    simp only [↓reduceIte]
    linarith
  · change SummationByParts.gllDiffMatrix 1 i 1 = if (1 : Fin 2) = 0 then -(1 / 2 : ℝ) else 1 / 2
    simp only [Fin.reduceEq, ↓reduceIte]
    linarith

private theorem gllRefWeights_one_eq_one (i : Fin 2) :
    DiscontinuousGalerkin.gllRefWeights 1 i = 1 := by
  have hsbp := SummationByParts.gll_sbp_identity_one
  fin_cases i
  · change DiscontinuousGalerkin.gllRefWeights 1 0 = 1
    have hdiag := congr_fun (congr_fun hsbp 0) 0
    have hB0 : SummationByParts.sbpBoundaryOp 2 0 0 = -1 :=
      SummationByParts.sbpBoundaryOp_apply_zero_zero (N := 2) le_rfl
    simp only [Matrix.add_apply, Matrix.transpose_apply, SummationByParts.stiffnessMatrix_apply,
      gllDiffMatrix_one_apply, ↓reduceIte, hB0] at hdiag
    linarith
  · change DiscontinuousGalerkin.gllRefWeights 1 1 = 1
    have hdiag := congr_fun (congr_fun hsbp 1) 1
    have hB1 : SummationByParts.sbpBoundaryOp 2 1 1 = 1 :=
      SummationByParts.sbpBoundaryOp_apply_last_last (N := 2) le_rfl
    simp only [Matrix.add_apply, Matrix.transpose_apply, SummationByParts.stiffnessMatrix_apply,
      gllDiffMatrix_one_apply, Fin.reduceEq, ↓reduceIte, hB1] at hdiag
    linarith

private theorem symmetricIsomer_temp_one {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    temperature symmetricIsomerMixture (mkState (fun _ : Fin 1 ↦ 0) (c₀ + c₁) ![c₀, c₁]) = 1 := by
  have hstrict : IsStrictAdmissibleState symmetricIsomerMixture
      (mkState (fun _ : Fin 1 ↦ 0) (c₀ + c₁) ![c₀, c₁]) :=
    symmetricIsomer_strictAdmissible (add_pos hc₀ hc₁) hc₀ hc₁
  obtain ⟨hC_nn, hρ, hustar_pos⟩ :=
    (isAdmissibleState_iff symmetricIsomerMixture _).mp
      (hstrict.isAdmissibleState symmetricIsomerMixture)
  refine temperature_eq_of_sensibleEnergy symmetricIsomerMixture hC_nn hρ hustar_pos zero_lt_one ?_
  have hustar : shiftedInternalEnergyDensity symmetricIsomerMixture
      (mkState (fun _ : Fin 1 ↦ 0) (c₀ + c₁) ![c₀, c₁]) = c₀ + c₁ := by
    rw [shiftedInternalEnergyDensity_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [symmetricIsomerMixture_b0]
    simp [symmetricIsomerMixture]
  rw [sensibleEnergyAtTemp_def, hustar, Fin.sum_univ_two]
  simp only [partialDensity_apply, speciesInternalEnergy_def, speciesEnthalpy_def,
    speciesGasConst_def, symmetricIsomerMixture_b0, symmetricIsomerMixture_sum_np]
  simp [symmetricIsomerMixture]
  ring

private theorem symmetricIsomer_chemicalSource_eq {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    chemicalSource symmetricIsomerMixture reversibleIsomerMechanism
      (mkState (fun _ : Fin 1 ↦ 0) (c₀ + c₁) ![c₀, c₁]) =
      mkState (fun _ : Fin 1 ↦ 0) 0 ![-(c₀ - c₁), c₀ - c₁] := by
  set y : State 1 2 := mkState (fun _ : Fin 1 ↦ 0) (c₀ + c₁) ![c₀, c₁]
  have hT : temperature symmetricIsomerMixture y = 1 := symmetricIsomer_temp_one hc₀ hc₁
  have hK1 : equilibriumConst symmetricIsomerMixture reversibleIsomerMechanism
      (temperature symmetricIsomerMixture y) ⟨0, by decide⟩ = 1 := by
    rw [equilibriumConst_def, reactionStdGibbsChange_def, Fin.sum_univ_two, hT]
    simp only [netStoich_apply, speciesEnthalpy_def, speciesStandardEntropy_def,
      symmetricIsomerMixture_b0, symmetricIsomerMixture_sum_np]
    simp [symmetricIsomerMixture, reversibleIsomerMechanism]
  have hq : rateOfProgress symmetricIsomerMixture reversibleIsomerMechanism y ⟨0, by decide⟩ =
      c₀ - c₁ := by
    rw [rateOfProgress_def, reverseRateConst_def, hK1, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [symmetricIsomerMixture, reversibleIsomerMechanism, y]
  refine state_ext
    (fun k ↦ by rw [chemicalSource_def, stateMomentum_mkState, stateMomentum_mkState])
    (by rw [chemicalSource_def, stateTotalEnergy_mkState, stateTotalEnergy_mkState])
    (fun i ↦ ?_)
  rw [chemicalSource_def, stateConc_mkState, stateConc_mkState, speciesProductionRate_apply]
  rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin reversibleIsomerMechanism.nr)]
  · rw [netStoich_apply, hq]
    fin_cases i <;> simp [reversibleIsomerMechanism]
  · intro j _ hj
    exact absurd (Fin.ext (Nat.lt_one_iff.mp j.isLt)) hj
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem exp_one_eighth_bounds :
    (1133 / 1000 : ℝ) < Real.exp (1 / 8 : ℝ) ∧ Real.exp (1 / 8 : ℝ) < (1134 / 1000 : ℝ) := by
  set u := Real.exp (1 / 8 : ℝ)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu8 : u ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have hpow : u ^ 8 ≤ (1133 / 1000 : ℝ) ^ 8 := pow_le_pow_left₀ hu_pos.le hle 8
    rw [hu8] at hpow
    have hgt := Real.exp_one_gt_d9
    norm_num at hpow
    linarith
  · by_contra hle
    push Not at hle
    have hpow : (1134 / 1000 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hle 8
    rw [hu8] at hpow
    have hlt := Real.exp_one_lt_d9
    norm_num at hpow
    linarith

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 5** (Section 6.3.2;
`sbp_dgOde_mass_conservation`, `sbp_dgOde_entropy_stable`, `sbp_dgOde_specificEntropy_ge`):
constructs a genuine non-constant, non-equilibrium 2-node ($P = 1$, $N_t = 1$) chemical-reaction
trajectory for `symmetricIsomerMixture` and `reversibleIsomerMechanism` ($A \rightleftharpoons B$)
with strictly positive step size $h_0 > 0$, distinct nodal states $y_0 \ne y_1$, nonzero chemical
source $\mathcal{S}(y_1) \ne 0$, and exact vanishing of the entropy-conservative projected SBP
DGODE residual at every Gauss–Lobatto node, certifying mass conservation, mathematical entropy
stability, and specific thermodynamic entropy non-decrease simultaneously. -/
theorem theorem3_sbp_dgOde_nonvacuity_witness :
    let mix := symmetricIsomerMixture
    let mech := reversibleIsomerMechanism
    let u : ℝ := Real.exp (1 / 8 : ℝ)
    let a : ℝ := 2 - u ^ 4
    let b : ℝ := 8 * u - 9
    let hVal : ℝ := 2 * (2 - u ^ 4) * b / (a - u ^ 4 * b)
    let cStar0 : ℝ := 8 * (u - 1) * a
    let cStar1 : ℝ := 2 * (u ^ 4 - 1) * b
    let y₀ : State 1 2 := mkState (fun _ ↦ 0) (u * a + b) ![u * a, b]
    let y₁ : State 1 2 := mkState (fun _ ↦ 0) (a + u ^ 4 * b) ![a, u ^ 4 * b]
    let yInit : State 1 2 := mkState (fun _ ↦ 0) (a + u ^ 4 * b)
      ![cStar0 + (hVal / 2) * (u * a - b), cStar1 - (hVal / 2) * (u * a - b)]
    let y : Fin 1 → Fin 2 → State 1 2 := fun _ i ↦ if (i : ℕ) = 0 then y₀ else y₁
    let h : Fin 1 → ℝ := fun _ ↦ hVal
    0 < h ⟨0, by omega⟩ ∧
      y ⟨0, by omega⟩ 0 ≠ y ⟨0, by omega⟩ (Fin.last 1) ∧
      chemicalSource mix mech (y ⟨0, by omega⟩ (Fin.last 1)) ≠ 0 ∧
      IsStrictAdmissibleState mix yInit ∧
      (∀ (n : Fin 1) (i : Fin 2), IsStrictAdmissibleState mix (y n i)) ∧
      IsMassConservingMechanism mix mech ∧
      (∀ (n : Fin 1) (i : Fin 2),
        projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h n) (y n)
          (slabInflowState yInit y n) (y n (Fin.last 1)) i = 0) ∧
      density mix (y ⟨0, by omega⟩ (Fin.last 1)) = density mix yInit ∧
      mathEntropy mix (y ⟨0, by omega⟩ (Fin.last 1)) ≤ mathEntropy mix yInit ∧
      specificEntropy mix yInit ≤ specificEntropy mix (y ⟨0, by omega⟩ (Fin.last 1)) := by
  intro mix mech u a b hVal cStar0 cStar1 y₀ y₁ yInit y h
  obtain ⟨hu_lo, hu_hi⟩ := exp_one_eighth_bounds
  have hu_pos : 0 < u := Real.exp_pos _
  have hu2_lo : (1283689 / 1000000 : ℝ) < u ^ 2 := by nlinarith
  have hu2_hi : u ^ 2 < (1285956 / 1000000 : ℝ) := by nlinarith
  have hu4_lo : (164785 / 100000 : ℝ) < u ^ 4 := by nlinarith
  have hu4_hi : u ^ 4 < (165369 / 100000 : ℝ) := by nlinarith
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hden_pos : 0 < a - u ^ 4 * b := by dsimp only [a, b]; nlinarith
  have hua_sub_b : 0 < u * a - b := by dsimp only [a, b]; nlinarith
  have hhVal_pos : 0 < hVal := by
    dsimp only [hVal]
    exact div_pos (mul_pos (mul_pos two_pos ha_pos) hb_pos) hden_pos
  have hcStar_sum : cStar0 + cStar1 = a + u ^ 4 * b := by
    dsimp only [cStar0, cStar1, a, b]
    ring
  have hcInit0_pos : 0 < cStar0 + (hVal / 2) * (u * a - b) := by
    have hc0 : 0 < cStar0 := by dsimp only [cStar0]; nlinarith
    nlinarith
  have hcInit1_pos : 0 < cStar1 - (hVal / 2) * (u * a - b) := by
    have hval_lt : hVal < (1 / 4 : ℝ) := by
      dsimp only [hVal]
      rw [div_lt_iff₀ hden_pos]
      dsimp only [a, b]
      nlinarith
    have hc1_lo : (8 / 100 : ℝ) < cStar1 := by dsimp only [cStar1, b]; nlinarith
    have hua_sub_b_hi : u * a - b < (1 / 2 : ℝ) := by dsimp only [a, b]; nlinarith
    nlinarith
  have hy₀_strict : IsStrictAdmissibleState mix y₀ :=
    symmetricIsomer_strictAdmissible (add_pos (mul_pos hu_pos ha_pos) hb_pos)
      (mul_pos hu_pos ha_pos) hb_pos
  have hy₁_strict : IsStrictAdmissibleState mix y₁ :=
    symmetricIsomer_strictAdmissible (add_pos ha_pos (mul_pos (pow_pos hu_pos 4) hb_pos))
      ha_pos (mul_pos (pow_pos hu_pos 4) hb_pos)
  have hyInit_strict : IsStrictAdmissibleState mix yInit := by
    have hEpos : 0 < a + u ^ 4 * b := add_pos ha_pos (mul_pos (pow_pos hu_pos 4) hb_pos)
    exact symmetricIsomer_strictAdmissible hEpos hcInit0_pos hcInit1_pos
  have hy_strict : ∀ (n : Fin 1) (i : Fin 2), IsStrictAdmissibleState mix (y n i) := by
    intro n i
    fin_cases i
    · simpa [y] using hy₀_strict
    · simpa [y] using hy₁_strict
  have hne : y ⟨0, by omega⟩ 0 ≠ y ⟨0, by omega⟩ (Fin.last 1) := by
    intro heq
    have hc := congrArg (fun z ↦ stateConc z 0) heq
    simp only [y, Fin.val_zero, ↓reduceIte, Fin.val_last, Nat.one_ne_zero, y₀, y₁,
      stateConc_mkState, Fin.isValue, Matrix.cons_val_zero] at hc
    nlinarith
  have hsrc₀ : chemicalSource mix mech y₀ =
      mkState (fun _ : Fin 1 ↦ 0) 0 ![-(u * a - b), u * a - b] :=
    symmetricIsomer_chemicalSource_eq (mul_pos hu_pos ha_pos) hb_pos
  have hsrc₁ : chemicalSource mix mech y₁ =
      mkState (fun _ : Fin 1 ↦ 0) 0 ![-(a - u ^ 4 * b), a - u ^ 4 * b] :=
    symmetricIsomer_chemicalSource_eq ha_pos (mul_pos (pow_pos hu_pos 4) hb_pos)
  have hsrc₁_ne : chemicalSource mix mech (y ⟨0, by omega⟩ (Fin.last 1)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun z ↦ stateConc z 1) h0
    have hy1_eq : y ⟨0, by omega⟩ (Fin.last 1) = y₁ := by simp [y]
    rw [hy1_eq, hsrc₁, stateConc_mkState, stateConc_apply, Pi.zero_apply] at hc
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    linarith
  have hT₀ : temperature mix y₀ = 1 :=
    symmetricIsomer_temp_one (mul_pos hu_pos ha_pos) hb_pos
  have hT₁ : temperature mix y₁ = 1 :=
    symmetricIsomer_temp_one ha_pos (mul_pos (pow_pos hu_pos 4) hb_pos)
  have hlog0 : Real.logarithmicMean (u * a) a = cStar0 := by
    have hne0 : u * a ≠ a := by nlinarith
    rw [Real.logarithmicMean_of_pos_ne (mul_pos hu_pos ha_pos) ha_pos hne0,
      Real.log_mul hu_pos.ne' ha_pos.ne', add_sub_cancel_right]
    have hlogu : Real.log u = 1 / 8 := Real.log_exp (1 / 8 : ℝ)
    rw [hlogu]
    dsimp only [cStar0]
    ring
  have hlog1 : Real.logarithmicMean b (u ^ 4 * b) = cStar1 := by
    have hne1 : b ≠ u ^ 4 * b := by nlinarith
    rw [Real.logarithmicMean_of_pos_ne hb_pos (mul_pos (pow_pos hu_pos 4) hb_pos) hne1,
      Real.log_mul (pow_pos hu_pos 4).ne' hb_pos.ne', Real.log_pow]
    have hlogu : Real.log u = 1 / 8 := Real.log_exp (1 / 8 : ℝ)
    rw [hlogu]
    have hlogden : Real.log b - ((4 : ℕ) * (1 / 8 : ℝ) + Real.log b) = -(1 / 2 : ℝ) := by
      push_cast
      ring
    rw [hlogden]
    dsimp only [cStar1]
    ring
  have hec01 : ecNumericalState mix y₀ y₁ =
      mkState (fun _ : Fin 1 ↦ 0) (cStar0 + cStar1) ![cStar0, cStar1] := by
    have hv₀ : velocity mix y₀ 0 = 0 := by rw [velocity_apply]; simp [y₀]
    have hv₁ : velocity mix y₁ 0 = 0 := by rw [velocity_apply]; simp [y₁]
    have hIcc : Finset.Icc 2 (mix.np + 1) = ∅ := by
      simp [mix, symmetricIsomerMixture]
    have hW : ∀ i : Fin 2, mix.W i = 1 := fun _ ↦ rfl
    have hc0 : stateConc y₀ 0 = u * a := by simp [y₀]
    have hc1 : stateConc y₀ 1 = b := by simp [y₀]
    have hd0 : stateConc y₁ 0 = a := by simp [y₁]
    have hd1 : stateConc y₁ 1 = u ^ 4 * b := by simp [y₁]
    refine state_ext (fun k ↦ ?_) ?_ (fun i ↦ ?_)
    · fin_cases k
      rw [ecNumericalState_def, stateMomentum_mkState, stateMomentum_mkState]
      simp [hv₀, hv₁]
    · rw [ecNumericalState_def, stateTotalEnergy_mkState, stateTotalEnergy_mkState]
      simp_rw [Fin.sum_univ_one, Fin.sum_univ_two, hT₀, hT₁, inv_one,
        Real.logarithmicMean_self zero_le_one, hIcc, Finset.sum_empty,
        hv₀, hv₁, hW, hc0, hc1, hd0, hd1, hlog0, hlog1]
      dsimp only [mix]
      simp only [symmetricIsomerMixture_b0, symmetricIsomerMixture_b1]
      ring
    · rw [ecNumericalState_def, stateConc_mkState, stateConc_mkState]
      fin_cases i
      · simpa [y₀, y₁] using hlog0
      · simpa [y₀, y₁] using hlog1
  obtain ⟨hC₀, hρ₀, hustar₀⟩ := (isStrictAdmissibleState_iff mix y₀).mp hy₀_strict
  obtain ⟨hC₁, hρ₁, hustar₁⟩ := (isStrictAdmissibleState_iff mix y₁).mp hy₁_strict
  have hec00 : ecNumericalState mix y₀ y₀ = y₀ := ecNumericalState_consistent hC₀ hρ₀ hustar₀
  have hec11 : ecNumericalState mix y₁ y₁ = y₁ := ecNumericalState_consistent hC₁ hρ₁ hustar₁
  have hec10 : ecNumericalState mix y₁ y₀ = ecNumericalState mix y₀ y₁ :=
    ecNumericalState_symm mix y₁ y₀
  have hres : ∀ (n : Fin 1) (i : Fin 2),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h n) (y n)
        (slabInflowState yInit y n) (y n (Fin.last 1)) i = 0 := by
    intro n i
    have hn : n = ⟨0, by omega⟩ := Fin.eq_zero n
    subst hn
    have hy0_eq : y ⟨0, by omega⟩ 0 = y₀ := by simp [y]
    have hy1_eq' : y ⟨0, by omega⟩ 1 = y₁ := by simp [y]
    fin_cases i
    · change projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h ⟨0, by omega⟩)
        (y ⟨0, by omega⟩) (slabInflowState yInit y ⟨0, by omega⟩)
        (y ⟨0, by omega⟩ (Fin.last 1)) 0 = 0
      rw [projectedDgOdeElementResidual_def, slabInflowState_zero (by omega : 0 < 1),
        gllRefWeights_one_eq_one 0, Fin.sum_univ_two,
        gllDiffMatrix_one_apply 0 0, gllDiffMatrix_one_apply 0 1]
      have h0neL : (0 : Fin 2) ≠ Fin.last 1 := by decide
      simp only [↓reduceIte, h0neL, Fin.reduceEq, hy0_eq, hy1_eq', add_zero, one_smul,
        upwindNumericalState_of_neg _ _ (by norm_num : (-1 : ℝ) < 0), hec00, hec01, hsrc₀]
      have hsimp :
          (-yInit - (-1 : ℝ) • y₀) +
            ((2 : ℝ) • ((-(1 / 2 : ℝ)) • y₀ +
                (1 / 2 : ℝ) • mkState (fun _ : Fin 1 ↦ 0) (cStar0 + cStar1) ![cStar0, cStar1]) -
              (h ⟨0, by omega⟩ / 2) •
                mkState (fun _ : Fin 1 ↦ 0) 0 ![-(u * a - b), u * a - b]) =
          mkState (fun _ : Fin 1 ↦ 0) (cStar0 + cStar1) ![cStar0, cStar1] - yInit -
            (hVal / 2) • mkState (fun _ : Fin 1 ↦ 0) 0 ![-(u * a - b), u * a - b] := by
        dsimp only [h]
        module
      rw [hsimp]
      refine state_ext (fun k ↦ ?_) ?_ (fun s ↦ ?_)
      · fin_cases k
        simp only [stateMomentum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change (0 : ℝ) - 0 - hVal / 2 * 0 = 0
        ring
      · simp only [stateTotalEnergy_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change (cStar0 + cStar1) - (a + u ^ 4 * b) - hVal / 2 * 0 = 0
        linarith [hcStar_sum]
      · fin_cases s
        · simp only [stateConc_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change cStar0 - (cStar0 + hVal / 2 * (u * a - b)) - hVal / 2 * -(u * a - b) = 0
          ring
        · simp only [stateConc_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change cStar1 - (cStar1 - hVal / 2 * (u * a - b)) - hVal / 2 * (u * a - b) = 0
          ring
    · change projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h ⟨0, by omega⟩)
        (y ⟨0, by omega⟩) (slabInflowState yInit y ⟨0, by omega⟩)
        (y ⟨0, by omega⟩ (Fin.last 1)) 1 = 0
      rw [projectedDgOdeElementResidual_def, slabInflowState_zero (by omega : 0 < 1),
        gllRefWeights_one_eq_one 1, Fin.sum_univ_two,
        gllDiffMatrix_one_apply 1 0, gllDiffMatrix_one_apply 1 1]
      have hLeq1 : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [hLeq1, Fin.reduceEq, ↓reduceIte, hy0_eq, hy1_eq', zero_add, one_smul, sub_self,
        upwindNumericalState_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1), hec10, hec01, hec11, hsrc₁]
      have hsimp :
          (2 : ℝ) • ((-(1 / 2 : ℝ)) •
                mkState (fun _ : Fin 1 ↦ 0) (cStar0 + cStar1) ![cStar0, cStar1] +
              (1 / 2 : ℝ) • y₁) -
            (h ⟨0, by omega⟩ / 2) •
              mkState (fun _ : Fin 1 ↦ 0) 0 ![-(a - u ^ 4 * b), a - u ^ 4 * b] =
          y₁ - mkState (fun _ : Fin 1 ↦ 0) (cStar0 + cStar1) ![cStar0, cStar1] -
            (hVal / 2) • mkState (fun _ : Fin 1 ↦ 0) 0 ![-(a - u ^ 4 * b), a - u ^ 4 * b] := by
        dsimp only [h]
        module
      rw [hsimp]
      have hhalf_src : (hVal / 2) * (a - u ^ 4 * b) = (2 - u ^ 4) * b := by
        dsimp only [hVal]
        field_simp [hden_pos.ne']
      refine state_ext (fun k ↦ ?_) ?_ (fun s ↦ ?_)
      · fin_cases k
        simp only [stateMomentum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change (0 : ℝ) - 0 - hVal / 2 * 0 = 0
        ring
      · simp only [stateTotalEnergy_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change (a + u ^ 4 * b) - (cStar0 + cStar1) - hVal / 2 * 0 = 0
        linarith [hcStar_sum]
      · fin_cases s
        · simp only [stateConc_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change a - cStar0 - hVal / 2 * -(a - u ^ 4 * b) = 0
          have h1 : a - cStar0 + (2 - u ^ 4) * b = 0 := by
            dsimp only [cStar0, a, b]
            ring
          linarith [hhalf_src, h1]
        · simp only [stateConc_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change u ^ 4 * b - cStar1 - hVal / 2 * (a - u ^ 4 * b) = 0
          have h2 : u ^ 4 * b - cStar1 - (2 - u ^ 4) * b = 0 := by
            dsimp only [cStar1, a, b]
            ring
          linarith [hhalf_src, h2]
  have hmass : IsMassConservingMechanism mix mech := reversibleIsomerMechanism_massConserving
  obtain ⟨hCL, hρL, hustarL⟩ := (isStrictAdmissibleState_iff mix yInit).mp hyInit_strict
  have hC_all : ∀ n i s, 0 < stateConc (y n i) s := fun n i ↦
    ((isStrictAdmissibleState_iff mix (y n i)).mp (hy_strict n i)).1
  have hρ_all : ∀ n i, 0 < density mix (y n i) := fun n i ↦
    ((isStrictAdmissibleState_iff mix (y n i)).mp (hy_strict n i)).2.1
  have hustar_all : ∀ n i, 0 < shiftedInternalEnergyDensity mix (y n i) := fun n i ↦
    ((isStrictAdmissibleState_iff mix (y n i)).mp (hy_strict n i)).2.2
  have hmass_cons := sbp_dgOde_mass_conservation (Nt := 1) (P := 1) zero_lt_one le_rfl mix mech
    hmass h yInit y (fun n i s ↦ (hC_all n i s).le) hres
  have hent := sbp_dgOde_entropy_stable (Nt := 1) (P := 1) zero_lt_one le_rfl mix mech
    hmass (fun _ ↦ hhVal_pos) yInit y hCL hρL hustarL hC_all hρ_all hustar_all hres
  have hspec := sbp_dgOde_specificEntropy_ge (Nt := 1) (P := 1) zero_lt_one le_rfl mix mech
    hmass (fun _ ↦ hhVal_pos) yInit y hCL hρL hustarL hC_all hρ_all hustar_all hres
  exact ⟨hhVal_pos, hne, hsrc₁_ne, hyInit_strict, hy_strict, hmass, hres, hmass_cons, hent, hspec⟩

/-- **SBP DGODE quadrature consistency check with nonzero chemical source** (Section 6.3,
Equation `eq:dg-ode-local-discrete-form`): for any polynomial degree $P \ge 1$ and step size $h$,
summing `sbpDgOdeElementResidual` over all Gauss–Lobatto nodes on a constant non-equilibrium state
$y_{\mathrm{neq}} = (0, 3, 2, 1)$ yields
$(y_{\mathrm{neq}} - y_L^-) - h\,\mathcal{S}(y_{\mathrm{neq}})$ with
$\mathcal{S}(y_{\mathrm{neq}}) \ne 0$, confirming the exact $[0, 1]$ quadrature weight
normalization $\sum_i w_i^{[0,1]} = 1$ (so the discrete ODE solves $dy/dt = \mathcal{S}(y)$). -/
theorem sbpDgOde_sum_residual_nonzero_source_check {P : ℕ} (hP : 1 ≤ P) (h : ℝ)
    (yLMinus yRMinus : State 1 2) :
    let mix := symmetricIsomerMixture
    let mech := reversibleIsomerMechanism
    let yNeq : State 1 2 := mkState (fun _ ↦ 0) 3 ![2, 1]
    chemicalSource mix mech yNeq ≠ 0 ∧
      (∑ i : Fin (P + 1),
        sbpDgOdeElementResidual mix mech h (fun _ ↦ yNeq) yLMinus yRMinus i) =
      (yNeq - yLMinus) - h • chemicalSource mix mech yNeq := by
  intro mix mech yNeq
  have hy_strict : IsStrictAdmissibleState mix yNeq :=
    symmetricIsomer_strictAdmissible (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨hC_nn, hρ, hustar_pos⟩ :=
    (isAdmissibleState_iff mix yNeq).mp (hy_strict.isAdmissibleState mix)
  have hT_eq : temperature mix yNeq = 1 := by
    refine temperature_eq_of_sensibleEnergy mix hC_nn hρ hustar_pos zero_lt_one ?_
    have hustar : shiftedInternalEnergyDensity mix yNeq = 3 := by
      rw [shiftedInternalEnergyDensity_def, Fin.sum_univ_one, Fin.sum_univ_two]
      dsimp only [mix]
      simp only [symmetricIsomerMixture_b0]
      simp [symmetricIsomerMixture, yNeq]
    rw [sensibleEnergyAtTemp_def, hustar, Fin.sum_univ_two]
    dsimp only [mix, yNeq]
    simp only [partialDensity_apply, speciesInternalEnergy_def, speciesEnthalpy_def,
      speciesGasConst_def, symmetricIsomerMixture_b0, symmetricIsomerMixture_sum_np]
    simp [symmetricIsomerMixture]
    norm_num
  have hsrc_ne : chemicalSource mix mech yNeq ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun z ↦ stateConc z 0) h0
    rw [chemicalSource_def, stateConc_mkState, speciesProductionRate_apply] at hcomp
    have hq : rateOfProgress mix mech yNeq ⟨0, by decide⟩ = 1 := by
      have hK1 : equilibriumConst mix mech (temperature mix yNeq) ⟨0, by decide⟩ = 1 := by
        rw [equilibriumConst_def, reactionStdGibbsChange_def, Fin.sum_univ_two, hT_eq]
        dsimp only [mix, mech]
        simp only [netStoich_apply, speciesEnthalpy_def, speciesStandardEntropy_def,
          symmetricIsomerMixture_b0, symmetricIsomerMixture_sum_np]
        simp [symmetricIsomerMixture, reversibleIsomerMechanism]
      rw [rateOfProgress_def, reverseRateConst_def, hK1, Fin.prod_univ_two, Fin.prod_univ_two]
      simp [mix, mech, reversibleIsomerMechanism, yNeq]
      norm_num
    have hsum1 :
        (∑ j : Fin mech.nr, netStoich mech 0 j * rateOfProgress mix mech yNeq j) = -1 := by
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin mech.nr)]
      · rw [netStoich_apply, hq]
        simp [mech, reversibleIsomerMechanism]
      · intro j _ hj
        exact absurd (Fin.ext (Nat.lt_one_iff.mp j.isLt)) hj
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum1, stateConc_apply, Pi.zero_apply] at hcomp
    norm_num at hcomp
  refine ⟨hsrc_ne, ?_⟩
  have h0neL : (0 : Fin (P + 1)) ≠ Fin.last P := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hpt : ∀ i : Fin (P + 1),
      sbpDgOdeElementResidual mix mech h (fun _ ↦ yNeq) yLMinus yRMinus i =
        (if i = 0 then yNeq - yLMinus else 0) -
          (DiscontinuousGalerkin.gllRefWeights P i * (h / 2)) •
            chemicalSource mix mech yNeq := fun i ↦ by
    rw [sbpDgOdeElementResidual_def]
    have hdiff0 : (∑ j : Fin (P + 1), SummationByParts.gllDiffMatrix P i j • yNeq) = 0 := by
      rw [← Finset.sum_smul, SummationByParts.sum_gllDiffMatrix_row, zero_smul]
    rw [hdiff0, zero_sub, smul_neg, smul_smul,
      upwindNumericalState_of_neg _ _ (by norm_num : (-1 : ℝ) < 0),
      upwindNumericalState_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1)]
    have hR : yNeq - (1 : ℝ) • yNeq = 0 := by simp
    have hL : -yLMinus - (-1 : ℝ) • yNeq = yNeq - yLMinus := by module
    rw [hR, hL, ite_self, add_zero, ← sub_eq_add_neg]
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    DiscontinuousGalerkin.sum_gllRefWeights hP]
  have hbdry : (∑ i : Fin (P + 1), if i = 0 then yNeq - yLMinus else 0) = yNeq - yLMinus := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  rw [hbdry]
  have h2 : (2 : ℝ) * (h / 2) = h := by ring
  rw [h2]

end NonVacuityWitnesses

/-! ### 3. General Primitive-to-Conservative State Construction & Section 7 Benchmarks -/

section BenchmarkInitialConditions

/-- Construct the 1D conservative state vector
$y = (\rho v_1, \rho u(T) + \frac{1}{2} \rho v_1^2, C_1, \dots, C_{n_s})$ from primitive
velocity $v_1$, temperature $T$, and species molar concentrations $C_i$ for any thermally perfect
gas mixture (Section 2, Equations `eq:reacting-navier-stokes-state` and `eq:internal-energy`). -/
def stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ T : ℝ) (C : Fin n_s → ℝ) : State 1 n_s :=
  let ρ := ∑ i : Fin n_s, mix.W i * C i
  let ρu := ∑ i : Fin n_s, (mix.W i * C i) * speciesInternalEnergy mix i T
  mkState (fun _ ↦ ρ * v₁) (ρu + (1 / 2 : ℝ) * ρ * v₁ ^ 2) C

theorem density_stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ T : ℝ) (C : Fin n_s → ℝ) :
    density mix (stateFromPrimitive mix v₁ T C) = ∑ i : Fin n_s, mix.W i * C i := by
  simp [stateFromPrimitive, density_apply]

theorem shiftedInternalEnergyDensity_stateFromPrimitive {n_s : ℕ}
    (mix : ThermallyPerfectMixture n_s) (v₁ T : ℝ) (C : Fin n_s → ℝ)
    (hρ : 0 < ∑ i : Fin n_s, mix.W i * C i) :
    shiftedInternalEnergyDensity mix (stateFromPrimitive mix v₁ T C) =
      sensibleEnergyAtTemp mix (stateFromPrimitive mix v₁ T C) T := by
  rw [shiftedInternalEnergyDensity_def, sensibleEnergyAtTemp_def, Fin.sum_univ_one]
  have hρeq : density mix (stateFromPrimitive mix v₁ T C) = ∑ i : Fin n_s, mix.W i * C i :=
    density_stateFromPrimitive mix v₁ T C
  rw [hρeq]
  simp only [stateFromPrimitive, stateTotalEnergy_mkState, stateMomentum_mkState,
    partialDensity_apply, stateConc_mkState, mul_sub, Finset.sum_sub_distrib]
  have hρne : (∑ i : Fin n_s, mix.W i * C i) ≠ 0 := hρ.ne'
  have hkin :
      ((∑ i : Fin n_s, mix.W i * C i) * v₁) ^ 2 / (2 * ∑ i : Fin n_s, mix.W i * C i) =
      (1 / 2 : ℝ) * (∑ i : Fin n_s, mix.W i * C i) * v₁ ^ 2 := by
    field_simp [hρne]
  rw [hkin]
  ring

theorem isAdmissibleState_stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ : ℝ) {T : ℝ} (hT : 0 < T) {C : Fin n_s → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hC_ex : ∃ i, 0 < C i) :
    IsAdmissibleState mix (stateFromPrimitive mix v₁ T C) := by
  obtain ⟨i₀, hi₀⟩ := hC_ex
  have hρ : 0 < density mix (stateFromPrimitive mix v₁ T C) := by
    rw [density_stateFromPrimitive]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (mix.hW i).le (hC i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (mix.hW i₀) hi₀⟩
  have hρsum : 0 < ∑ i : Fin n_s, mix.W i * C i := by
    rwa [← density_stateFromPrimitive mix v₁ T C]
  have hC' : ∀ i, 0 ≤ stateConc (stateFromPrimitive mix v₁ T C) i := fun i ↦ by
    simp [stateFromPrimitive, hC i]
  have hustar : 0 < shiftedInternalEnergyDensity mix (stateFromPrimitive mix v₁ T C) := by
    rw [shiftedInternalEnergyDensity_stateFromPrimitive mix v₁ T C hρsum,
      ← sensibleEnergyAtTemp_zero mix (stateFromPrimitive mix v₁ T C)]
    exact strictMonoOn_sensibleEnergyAtTemp mix hC' hρ le_rfl hT.le hT
  exact (isAdmissibleState_iff mix _).mpr ⟨hC', hρ, hustar⟩

theorem temperature_stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ : ℝ) {T : ℝ} (hT : 0 < T) {C : Fin n_s → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hC_ex : ∃ i, 0 < C i) :
    temperature mix (stateFromPrimitive mix v₁ T C) = T := by
  have hadm := isAdmissibleState_stateFromPrimitive mix v₁ hT hC hC_ex
  obtain ⟨hC', hρ, hustar⟩ := (isAdmissibleState_iff mix _).mp hadm
  have hρsum : 0 < ∑ i : Fin n_s, mix.W i * C i := by
    rwa [← density_stateFromPrimitive mix v₁ T C]
  exact temperature_eq_of_sensibleEnergy mix hC' hρ hustar hT
    (shiftedInternalEnergyDensity_stateFromPrimitive mix v₁ T C hρsum).symm

theorem pressure_stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ : ℝ) {T : ℝ} (hT : 0 < T) {C : Fin n_s → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hC_ex : ∃ i, 0 < C i) :
    pressure mix (stateFromPrimitive mix v₁ T C) = mix.R0 * T * ∑ i : Fin n_s, C i := by
  rw [pressure_def, temperature_stateFromPrimitive mix v₁ hT hC hC_ex]
  simp [stateFromPrimitive]

theorem massFraction_stateFromPrimitive {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)
    (v₁ T : ℝ) (C : Fin n_s → ℝ) (i : Fin n_s) :
    massFraction mix (stateFromPrimitive mix v₁ T C) i =
      (mix.W i * C i) / ∑ j : Fin n_s, mix.W j * C j := by
  rw [massFraction_apply, partialDensity_apply, density_stateFromPrimitive]
  simp [stateFromPrimitive]

/-- Section 7.1 thermal bubble $\mathrm{H}_2$ mass fraction
$Y_{\mathrm{H}_2}(x) = \frac{1}{2}(1 - \tanh(|x| - 10))$ (Equation `eq:thermal-bubble`). -/
def thermalBubbleY_H2 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.tanh (|x| - 10))

/-- Section 7.1 thermal bubble $\mathrm{O}_2$ mass fraction
$Y_{\mathrm{O}_2}(x) = 1 - Y_{\mathrm{H}_2}(x)$. -/
def thermalBubbleY_O2 (x : ℝ) : ℝ :=
  1 - thermalBubbleY_H2 x

/-- Section 7.1 thermal bubble temperature profile $T(x) = 1200 - 900\tanh(|x| - 10)\ \mathrm{K}$
(Equation `eq:thermal-bubble`). -/
def thermalBubbleTemp (x : ℝ) : ℝ :=
  1200 - 900 * Real.tanh (|x| - 10)

private theorem tanh_lt_one (u : ℝ) : Real.tanh u < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < (Real.exp u + Real.exp (-u)) / 2 := by positivity
  rw [div_lt_one hpos]
  have he : 0 < Real.exp (-u) := Real.exp_pos _
  linarith

private theorem neg_one_lt_tanh (u : ℝ) : -1 < Real.tanh u := by
  have h := tanh_lt_one (-u)
  rw [Real.tanh_neg] at h
  linarith

/-- Strict positivity and bounds $Y_{\mathrm{H}_2}(x), Y_{\mathrm{O}_2}(x) \in (0, 1)$ and
$Y_{\mathrm{H}_2}(x) + Y_{\mathrm{O}_2}(x) = 1$ for every $x \in \mathbb{R}$ (Section 7.1). -/
theorem thermalBubble_massFrac_bounds (x : ℝ) :
    0 < thermalBubbleY_H2 x ∧ thermalBubbleY_H2 x < 1 ∧
      0 < thermalBubbleY_O2 x ∧ thermalBubbleY_O2 x < 1 ∧
      thermalBubbleY_H2 x + thermalBubbleY_O2 x = 1 := by
  have h1 := tanh_lt_one (|x| - 10)
  have h2 := neg_one_lt_tanh (|x| - 10)
  unfold thermalBubbleY_O2 thermalBubbleY_H2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

/-- Strict temperature bounds $300 < T(x) < 2100\ \mathrm{K}$ for the Section 7.1 thermal bubble
initial condition at every $x \in \mathbb{R}$. -/
theorem thermalBubble_temp_bounds (x : ℝ) :
    300 < thermalBubbleTemp x ∧ thermalBubbleTemp x < 2100 := by
  have h1 := tanh_lt_one (|x| - 10)
  have h2 := neg_one_lt_tanh (|x| - 10)
  unfold thermalBubbleTemp
  exact ⟨by linarith, by linarith⟩

/-- Section 7.1 normalized state variables
$\widehat{\rho v}_k = (\rho_r P_r)^{-1/2} \rho v_k$, $\widehat{\rho e}_t = P_r^{-1} \rho e_t$,
$\widehat{C}_i = (R^0 T_r / P_r) C_i$ (line 2448). -/
def normalizedState {d n_s : ℕ} (R0 Tr ρr Pr : ℝ) (y : State d n_s) : State d n_s :=
  mkState
    (fun k ↦ (1 / Real.sqrt (ρr * Pr)) * stateMomentum y k)
    ((1 / Pr) * stateTotalEnergy y)
    (fun i ↦ (R0 * Tr / Pr) * stateConc y i)

/-- Section 7.2 Houim–Kuo shock-tube initial condition (Equation `eq:shock-tube-IC-Houim`) for
any two-species ($\mathrm{N}_2$, $\mathrm{He}$) thermally perfect gas mixture:
$(v_1, T, P, Y_{\mathrm{N}_2}, Y_{\mathrm{He}}) = (0, 300\ \mathrm{K}, 101325\ \mathrm{Pa}, 1, 0)$
for $x \ge 0.4$ and $(0, 300\ \mathrm{K}, 1013250\ \mathrm{Pa}, 0, 1)$ for $x < 0.4$. -/
def houimKuoShockTubeState (mix : ThermallyPerfectMixture 2) (x : ℝ) : State 1 2 :=
  if (0.4 : ℝ) ≤ x then
    stateFromPrimitive mix 0 300 ![101325 / (mix.R0 * 300), 0]
  else
    stateFromPrimitive mix 0 300 ![0, 1013250 / (mix.R0 * 300)]

/-- Section 7.2 reversed shock-tube initial condition (Equation `eq:shock-tube-IC-other`) swapping
the $\mathrm{N}_2$ and $\mathrm{He}$ mass fractions:
$(0, 300\ \mathrm{K}, 101325\ \mathrm{Pa}, 0, 1)$ for $x \ge 0.4$ and
$(0, 300\ \mathrm{K}, 1013250\ \mathrm{Pa}, 1, 0)$ for $x < 0.4$. -/
def reversedShockTubeState (mix : ThermallyPerfectMixture 2) (x : ℝ) : State 1 2 :=
  if (0.4 : ℝ) ≤ x then
    stateFromPrimitive mix 0 300 ![0, 101325 / (mix.R0 * 300)]
  else
    stateFromPrimitive mix 0 300 ![1013250 / (mix.R0 * 300), 0]

/-- Admissibility and exact primitive-variable verification (`temperature`, `pressure`, and
`massFraction`) of the Section 7.2 Houim–Kuo shock-tube initial condition
(Equation `eq:shock-tube-IC-Houim`) for any two-species thermally perfect gas mixture. -/
theorem houimKuoShockTube_admissible_and_eos (mix : ThermallyPerfectMixture 2) (x : ℝ) :
    let y := houimKuoShockTubeState mix x
    IsAdmissibleState mix y ∧
      temperature mix y = 300 ∧
      pressure mix y = (if (0.4 : ℝ) ≤ x then 101325 else 1013250) ∧
      massFraction mix y 0 = (if (0.4 : ℝ) ≤ x then 1 else 0) ∧
      massFraction mix y 1 = (if (0.4 : ℝ) ≤ x then 0 else 1) := by
  intro y
  have hT300 : (0 : ℝ) < 300 := by norm_num
  have hR300 : (0 : ℝ) < mix.R0 * 300 := mul_pos mix.hR0 hT300
  by_cases hx : (0.4 : ℝ) ≤ x
  · have hy : y = stateFromPrimitive mix 0 300 ![101325 / (mix.R0 * 300), 0] := by
      simp [y, houimKuoShockTubeState, hx]
    have hC0 : (0 : ℝ) < 101325 / (mix.R0 * 300) := div_pos (by norm_num) hR300
    have hC_nn : ∀ i : Fin 2, 0 ≤ (![101325 / (mix.R0 * 300), 0] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i
      · exact hC0.le
      · simp
    have hC_ex : ∃ i : Fin 2, 0 < (![101325 / (mix.R0 * 300), 0] : Fin 2 → ℝ) i :=
      ⟨0, by simpa using hC0⟩
    rw [hy]
    refine ⟨isAdmissibleState_stateFromPrimitive mix 0 hT300 hC_nn hC_ex,
      temperature_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, ?_, ?_, ?_⟩
    · rw [pressure_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      exact mul_div_cancel₀ _ hR300.ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      exact div_self (mul_pos (mix.hW 0) hC0).ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp [hx]
  · have hy : y = stateFromPrimitive mix 0 300 ![0, 1013250 / (mix.R0 * 300)] := by
      simp [y, houimKuoShockTubeState, hx]
    have hC1 : (0 : ℝ) < 1013250 / (mix.R0 * 300) := div_pos (by norm_num) hR300
    have hC_nn : ∀ i : Fin 2, 0 ≤ (![0, 1013250 / (mix.R0 * 300)] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i
      · simp
      · exact hC1.le
    have hC_ex : ∃ i : Fin 2, 0 < (![0, 1013250 / (mix.R0 * 300)] : Fin 2 → ℝ) i :=
      ⟨1, by simpa using hC1⟩
    rw [hy]
    refine ⟨isAdmissibleState_stateFromPrimitive mix 0 hT300 hC_nn hC_ex,
      temperature_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, ?_, ?_, ?_⟩
    · rw [pressure_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
      exact mul_div_cancel₀ _ hR300.ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp [hx]
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      exact div_self (mul_pos (mix.hW 1) hC1).ne'

/-- Admissibility and exact primitive-variable verification (`temperature`, `pressure`, and
`massFraction`) of the Section 7.2 reversed shock-tube initial condition
(Equation `eq:shock-tube-IC-other`). -/
theorem reversedShockTube_admissible_and_eos (mix : ThermallyPerfectMixture 2) (x : ℝ) :
    let y := reversedShockTubeState mix x
    IsAdmissibleState mix y ∧
      temperature mix y = 300 ∧
      pressure mix y = (if (0.4 : ℝ) ≤ x then 101325 else 1013250) ∧
      massFraction mix y 0 = (if (0.4 : ℝ) ≤ x then 0 else 1) ∧
      massFraction mix y 1 = (if (0.4 : ℝ) ≤ x then 1 else 0) := by
  intro y
  have hT300 : (0 : ℝ) < 300 := by norm_num
  have hR300 : (0 : ℝ) < mix.R0 * 300 := mul_pos mix.hR0 hT300
  by_cases hx : (0.4 : ℝ) ≤ x
  · have hy : y = stateFromPrimitive mix 0 300 ![0, 101325 / (mix.R0 * 300)] := by
      simp [y, reversedShockTubeState, hx]
    have hC1 : (0 : ℝ) < 101325 / (mix.R0 * 300) := div_pos (by norm_num) hR300
    have hC_nn : ∀ i : Fin 2, 0 ≤ (![0, 101325 / (mix.R0 * 300)] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i
      · simp
      · exact hC1.le
    have hC_ex : ∃ i : Fin 2, 0 < (![0, 101325 / (mix.R0 * 300)] : Fin 2 → ℝ) i :=
      ⟨1, by simpa using hC1⟩
    rw [hy]
    refine ⟨isAdmissibleState_stateFromPrimitive mix 0 hT300 hC_nn hC_ex,
      temperature_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, ?_, ?_, ?_⟩
    · rw [pressure_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
      exact mul_div_cancel₀ _ hR300.ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp [hx]
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      exact div_self (mul_pos (mix.hW 1) hC1).ne'
  · have hy : y = stateFromPrimitive mix 0 300 ![1013250 / (mix.R0 * 300), 0] := by
      simp [y, reversedShockTubeState, hx]
    have hC0 : (0 : ℝ) < 1013250 / (mix.R0 * 300) := div_pos (by norm_num) hR300
    have hC_nn : ∀ i : Fin 2, 0 ≤ (![1013250 / (mix.R0 * 300), 0] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i
      · exact hC0.le
      · simp
    have hC_ex : ∃ i : Fin 2, 0 < (![1013250 / (mix.R0 * 300), 0] : Fin 2 → ℝ) i :=
      ⟨0, by simpa using hC0⟩
    rw [hy]
    refine ⟨isAdmissibleState_stateFromPrimitive mix 0 hT300 hC_nn hC_ex,
      temperature_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, ?_, ?_, ?_⟩
    · rw [pressure_stateFromPrimitive mix 0 hT300 hC_nn hC_ex, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      exact mul_div_cancel₀ _ hR300.ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp only [hx, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      exact div_self (mul_pos (mix.hW 0) hC0).ne'
    · rw [massFraction_stateFromPrimitive, Fin.sum_univ_two]
      simp [hx]

/-- Section 7.3 $\mathrm{H}_2$–$\mathrm{O}_2$–$\mathrm{Ar}$ detonation mole-fraction vector
ordered as $(\mathrm{Ar}, \mathrm{O}_2, \mathrm{H}_2, \mathrm{H}_2\mathrm{O}, \mathrm{OH})$
in each of the three regions of Equation `eq:detonation-1d-initialization`:
- $x < 0.015\ \mathrm{m}$: $X_{\mathrm{Ar}} : X_{\mathrm{H}_2\mathrm{O}} : X_{\mathrm{OH}}
  = 8 : 2 : 0.0001$,
- $0.015\ \mathrm{m} \le x \le 0.025\ \mathrm{m}$:
  $X_{\mathrm{Ar}} : X_{\mathrm{O}_2} : X_{\mathrm{H}_2} : X_{\mathrm{OH}} = 7 : 1 : 2 : 0.01$,
- $x > 0.025\ \mathrm{m}$: $X_{\mathrm{Ar}} : X_{\mathrm{O}_2} : X_{\mathrm{H}_2} = 7 : 1 : 2$. -/
def detonationMoleFractions (x : ℝ) : Fin 5 → ℝ :=
  if x < (0.015 : ℝ) then
    ![8 / 10.0001, 0, 0, 2 / 10.0001, 0.0001 / 10.0001]
  else if x < (0.025 : ℝ) then
    ![7 / 10.01, 1 / 10.01, 2 / 10.01, 0, 0.01 / 10.01]
  else
    ![7 / 10, 1 / 10, 2 / 10, 0, 0]

/-- Section 7.3 detonation pressure $P(x)$ (Equation `eq:detonation-1d-initialization`):
$5.50 \times 10^5\ \mathrm{Pa}$ for $x < 0.015\ \mathrm{m}$ and $6.67 \times 10^3\ \mathrm{Pa}$
otherwise. -/
def detonationPressure (x : ℝ) : ℝ :=
  if x < (0.015 : ℝ) then 5.50e5 else 6.67e3

/-- Section 7.3 detonation temperature $T(x)$ (Equation `eq:detonation-1d-initialization`):
$3500\ \mathrm{K}$ for $x < 0.015\ \mathrm{m}$, $350\ \mathrm{K}$ for
$0.015 \le x < 0.025\ \mathrm{m}$, and $300\ \mathrm{K}$ for $x \ge 0.025\ \mathrm{m}$. -/
def detonationTemperature (x : ℝ) : ℝ :=
  if x < (0.015 : ℝ) then 3500 else if x < (0.025 : ℝ) then 350 else 300

/-- Section 7.3 detonation conservative initial state $y(x)$ constructed from the exact mole
fractions $X_i(x)$, pressure $P(x)$, temperature $T(x)$, and concentrations
$C_i(x) = X_i(x) P(x) / (R^0 T(x))$ with $v_1 = 0$ (Equation `eq:detonation-1d-initialization`). -/
def detonationInitialState (mix : ThermallyPerfectMixture 5) (x : ℝ) : State 1 5 :=
  stateFromPrimitive mix 0 (detonationTemperature x)
    (fun i ↦ detonationMoleFractions x i * detonationPressure x /
      (mix.R0 * detonationTemperature x))

/-- Exact mole-fraction normalization $\sum_i X_i(x) = 1$, boundary-inclusive admissibility, and
exact temperature/pressure EOS recovery across all three spatial regions of the Section 7.3
$\mathrm{H}_2$–$\mathrm{O}_2$–$\mathrm{Ar}$ detonation wave
(Equation `eq:detonation-1d-initialization`). -/
theorem detonationInitialState_admissible_and_eos (mix : ThermallyPerfectMixture 5) (x : ℝ) :
    (∑ i : Fin 5, detonationMoleFractions x i) = 1 ∧
      IsAdmissibleState mix (detonationInitialState mix x) ∧
      temperature mix (detonationInitialState mix x) = detonationTemperature x ∧
      pressure mix (detonationInitialState mix x) = detonationPressure x := by
  have hsumX : (∑ i : Fin 5, detonationMoleFractions x i) = 1 := by
    unfold detonationMoleFractions
    split_ifs <;> simp [Fin.sum_univ_five] <;> norm_num
  have hXnn : ∀ i : Fin 5, 0 ≤ detonationMoleFractions x i := by
    intro i
    unfold detonationMoleFractions
    split_ifs <;> fin_cases i <;> simp <;> norm_num
  have hX0pos : 0 < detonationMoleFractions x 0 := by
    unfold detonationMoleFractions
    split_ifs <;> simp <;> norm_num
  have hTpos : 0 < detonationTemperature x := by
    unfold detonationTemperature
    split_ifs <;> norm_num
  have hPpos : 0 < detonationPressure x := by
    unfold detonationPressure
    split_ifs <;> norm_num
  have hRTpos : 0 < mix.R0 * detonationTemperature x := mul_pos mix.hR0 hTpos
  let C : Fin 5 → ℝ := fun i ↦
    detonationMoleFractions x i * detonationPressure x / (mix.R0 * detonationTemperature x)
  have hCnn : ∀ i : Fin 5, 0 ≤ C i := fun i ↦
    div_nonneg (mul_nonneg (hXnn i) hPpos.le) hRTpos.le
  have hCex : ∃ i : Fin 5, 0 < C i :=
    ⟨0, div_pos (mul_pos hX0pos hPpos) hRTpos⟩
  refine ⟨hsumX,
    isAdmissibleState_stateFromPrimitive mix 0 hTpos hCnn hCex,
    temperature_stateFromPrimitive mix 0 hTpos hCnn hCex, ?_⟩
  rw [detonationInitialState, pressure_stateFromPrimitive mix 0 hTpos hCnn hCex]
  have hsumC :
      (∑ i : Fin 5, C i) = detonationPressure x / (mix.R0 * detonationTemperature x) := by
    simp only [C, ← Finset.sum_div, ← Finset.sum_mul, hsumX, one_mul]
  rw [hsumC, mul_div_cancel₀ _ hRTpos.ne']

end BenchmarkInitialConditions

end Papers.arxiv_2211_16254

end
