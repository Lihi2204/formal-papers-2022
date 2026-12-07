module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05600.CoupledScheme
public import PaperLib.NumericalAnalysis.FiniteVolume.Isoparametric.PositivityLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.Patankar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Carrier Bridges, Source-Discrepancy Witnesses, `Q^k` Corollary, and Non-Vacuity

Complementary theorems and concrete witnesses for Zhu, Huang, and Yang (`arXiv:2211.05600v1`):
* **Canonical carrier bridges and ideal-gas thermodynamic relations** (`paper.tex:75-82, 129,
  489-496, 694`): `patankarMatrix_eq_mpeStepMatrix`, `mp1Step_eq_mpeStep`,
  `densityLimiterCoeff_eq_zhangShuTheta`, `idealGasPressure`, `idealGasPressure_eq_caloric`,
  `mixtureGamma`, `mixtureGamma_gt_one`, `mixtureGamma_const_of_proportional`,
  `idealGasPressure_eq_mixtureCaloric`, `mixturePressure_nonconcave_counterexample`, and
  `idealGasTemperature_erratum`.
* **Source-discrepancy counterexamples** (`paper.tex:290, 353, 383, 491, 529`):
  `printedLaxFriedrichsFlux`, `printedConvectionCellAverageUpdate`,
  `printedLaxFriedrichsFlux_violates_positivity`, `mpms2_history_nonneg_counterexample`,
  `mpms3_history_nonneg_counterexample`, `paperLimiter_step2_zero_density_counterexample`, and
  `step4_interface_only_counterexample`.
* **`Q^k` tensor-product polynomial CFL corollary (`Theorem 3.2`, `paper.tex:434-440`)**:
  `tensorPolyState`, `tensorPolyCellAvg`, and
  `convectionCellAverageUpdate_inAdmissibleSet_of_tensorPoly`.
* **Energy-margin variants of Theorem 3.3**:
  `coupledDGMPMS2_bound_preserving_of_energy_margin` and
  `coupledDGMPMS3_bound_preserving_of_energy_margin`.
* **Unconditional non-degenerate joint-hypothesis witnesses**:
  `coupledMPMS2_and_MPMS3_pos_preserving_nonvacuous`, `convectionCellAverageUpdate_nonvacuous`,
  and `coupledDGMPMS2_and_MPMS3_nonvacuous`.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Polynomial

/-! ### 1. Canonical Carrier Bridges and Ideal-Gas Thermodynamic Relation -/

/-- Exact agreement between `patankarMatrix` and the canonical PaperLib Modified Patankar–Euler
step matrix `NumericalAnalysis.mpeStepMatrix`. -/
theorem patankarMatrix_eq_mpeStepMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (p d : ι → ι → ℝ) (σ : ι → ℝ) :
    patankarMatrix dt p d σ =
      NumericalAnalysis.mpeStepMatrix dt (Matrix.of p) (Matrix.of d) σ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [patankarMatrix_apply, NumericalAnalysis.mpeStepMatrix_apply_self]
    simp only [↓reduceIte, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
      div_eq_mul_inv]
    ring
  · rw [patankarMatrix_apply, NumericalAnalysis.mpeStepMatrix_apply_of_ne dt _ _ _ hij]
    simp only [hij, ↓reduceIte, Matrix.of_apply, zero_sub, div_eq_mul_inv]
    ring

/-- Exact agreement between the first-order Modified Patankar step `mp1Step` (`Eq. (1.5)`)
and the canonical PaperLib step `NumericalAnalysis.mpeStep`. -/
theorem mp1Step_eq_mpeStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) :
    mp1Step sys dt c =
      NumericalAnalysis.mpeStep dt (Matrix.of (sys.p c)) (Matrix.of (sys.d c)) c := by
  rw [mp1Step_def, patankarSolve_def, NumericalAnalysis.mpeStep_def,
    patankarMatrix_eq_mpeStepMatrix]

section
open PaperLib

/-- Exact agreement between `densityLimiterCoeff` and
`NumericalAnalysis.Isoparametric.zhangShuTheta` whenever `ε < U_bar.rho`. -/
theorem densityLimiterCoeff_eq_zhangShuTheta {M : ℕ} {U_bar : ReactiveEulerState M} {ε : ℝ}
    (hε : ε < U_bar.rho) {P : Type*} (S : Finset P) (hS : S.Nonempty)
    (U : P → ReactiveEulerState M) :
    densityLimiterCoeff U_bar ε S hS U =
      NumericalAnalysis.Isoparametric.zhangShuTheta U_bar.rho ε
        (S.inf' hS fun x ↦ (U x).rho) := by
  rw [densityLimiterCoeff_def]
  set ρ_min := S.inf' hS (fun x ↦ (U x).rho)
  dsimp only
  split_ifs with hlt
  · exact (NumericalAnalysis.Isoparametric.zhangShuTheta_eq_div_of_lt_of_le hlt hε.le).symm
  · exact (NumericalAnalysis.Isoparametric.zhangShuTheta_eq_one_of_le (not_lt.mp hlt)).symm

end

/-- Ideal-gas mixture pressure `p = R T ∑_i c_i / M_i` (`Eq. (1.2)` prose, `paper.tex:77`). -/
noncomputable def idealGasPressure {M : ℕ} (R T : ℝ) (M_mol c : Fin M → ℝ) : ℝ :=
  R * T * ∑ i, c i / M_mol i

/-- Equivalence between the ideal-gas law `p = R T ∑_i c_i / M_i` and the caloric pressure
`p = (γ - 1) (E - K - ∑_i c_i q_i)` under `C_{v,i} M_i = R / (γ - 1)`. -/
theorem idealGasPressure_eq_caloric {M : ℕ} {γ R T : ℝ} (hγ : γ ≠ 1)
    {M_mol C_v q : Fin M → ℝ} (hM : ∀ i, M_mol i ≠ 0)
    (hCv : ∀ i, C_v i * M_mol i = R / (γ - 1))
    (U : ReactiveEulerState M)
    (hE : U.energy = ∑ i, U.species i * (C_v i * T) +
      ∑ i, U.species i * q i + U.kineticEnergy) :
    idealGasPressure R T M_mol U.species = U.pressure γ q := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [idealGasPressure, ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
    hE]
  have heint : ∑ i, U.species i * (C_v i * T) + ∑ i, U.species i * q i + U.kineticEnergy -
      U.kineticEnergy - ∑ i, U.species i * q i =
      ∑ i, U.species i * (C_v i * T) := by ring
  rw [heint, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hMi : M_mol i ≠ 0 := hM i
  have hCvi : C_v i = R / ((γ - 1) * M_mol i) := by
    have h1 := hCv i
    field_simp [hγ1, hMi] at h1 ⊢
    linarith
  rw [hCvi]
  field_simp [hγ1, hMi]

/-- Composition-dependent effective adiabatic index
`γ(c) = 1 + (R ∑_i c_i / M_i) / (∑_i c_i C_{v,i})` for a multi-species ideal gas with
species-dependent specific heats `C_{v,i}` (`paper.tex:75-82, 694`). -/
noncomputable def mixtureGamma {M : ℕ} (R : ℝ) (M_mol C_v c : Fin M → ℝ) : ℝ :=
  1 + (R * ∑ i, c i / M_mol i) / (∑ i, c i * C_v i)

/-- Unfolding lemma for `mixtureGamma`. -/
theorem mixtureGamma_def {M : ℕ} (R : ℝ) (M_mol C_v c : Fin M → ℝ) :
    mixtureGamma R M_mol C_v c = 1 + (R * ∑ i, c i / M_mol i) / (∑ i, c i * C_v i) := by
  unfold mixtureGamma; rfl

/-- Strict inequality `1 < γ(c)` whenever `0 < M`, `0 < R`, `M_i > 0`, `C_{v,i} > 0`, and
`c_i > 0`. -/
theorem mixtureGamma_gt_one {M : ℕ} (hM_pos : 0 < M) {R : ℝ} (hR : 0 < R)
    {M_mol C_v c : Fin M → ℝ} (hM : ∀ i, 0 < M_mol i) (hCv : ∀ i, 0 < C_v i)
    (hc : ∀ i, 0 < c i) :
    1 < mixtureGamma R M_mol C_v c := by
  rw [mixtureGamma, lt_add_iff_pos_right]
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
  have hnum : 0 < R * ∑ i, c i / M_mol i :=
    mul_pos hR (Finset.sum_pos (fun i _ ↦ div_pos (hc i) (hM i)) hne)
  have hden : 0 < ∑ i, c i * C_v i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (hCv i)) hne
  exact div_pos hnum hden

/-- Under the constant-heat-capacity-ratio relation `C_{v,i} M_i = R / (γ - 1)`, the
composition-dependent index `mixtureGamma R M_mol C_v c` reduces to the constant `γ`. -/
theorem mixtureGamma_const_of_proportional {M : ℕ} {γ R : ℝ} (hγ : γ ≠ 1)
    {M_mol C_v c : Fin M → ℝ} (hM : ∀ i, M_mol i ≠ 0)
    (hCv : ∀ i, C_v i * M_mol i = R / (γ - 1))
    (hden : ∑ i, c i * C_v i ≠ 0) :
    mixtureGamma R M_mol C_v c = γ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsum : R * ∑ i, c i / M_mol i = (γ - 1) * ∑ i, c i * C_v i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hMi : M_mol i ≠ 0 := hM i
    have h1 := hCv i
    have hCvi : C_v i = R / ((γ - 1) * M_mol i) := by field_simp [hγ1, hMi] at h1 ⊢; linarith
    rw [hCvi]; field_simp [hγ1, hMi]
  rw [mixtureGamma, hsum, mul_div_cancel_right₀ _ hden]
  ring

/-- General composition-dependent caloric equivalence (`paper.tex:75-82`): for arbitrary
species-dependent `C_{v,i}` with `∑_i c_i C_{v,i} ≠ 0`,
`p = R T ∑_i c_i / M_i = (γ(c) - 1) (E - K - ∑_i c_i q_i)`. -/
theorem idealGasPressure_eq_mixtureCaloric {M : ℕ} (R T : ℝ)
    {M_mol C_v q : Fin M → ℝ} (U : ReactiveEulerState M)
    (hden : ∑ i, U.species i * C_v i ≠ 0)
    (hE : U.energy = ∑ i, U.species i * (C_v i * T) +
      ∑ i, U.species i * q i + U.kineticEnergy) :
    idealGasPressure R T M_mol U.species =
      (mixtureGamma R M_mol C_v U.species - 1) * U.internalEnergy q := by
  rw [idealGasPressure, mixtureGamma, ReactiveEulerState.internalEnergy_def, hE]
  have heint : ∑ i, U.species i * (C_v i * T) + ∑ i, U.species i * q i + U.kineticEnergy -
      U.kineticEnergy - ∑ i, U.species i * q i = (∑ i, U.species i * C_v i) * T := by
    have hrew : ∑ i, U.species i * (C_v i * T) = (∑ i, U.species i * C_v i) * T := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [heint, add_sub_cancel_left]
  field_simp [hden]

/-- **Non-concavity of composition-dependent ideal-gas pressure (`paper.tex:80-82, 505-508`)**:
for a monoatomic/diatomic mixture (`C_v = ![3/2, 5/2]`, `M_mol = ![1, 1]`, `R = 1`, `q = 0`), the
composition-dependent pressure `U ↦ (γ(c) - 1) ρ e_{in}(U)` fails concavity on strictly
positive states (`p_mix((1/2) U₁ + (1/2) U₂) = 1/2 < 72/143 = (1/2) p_mix(U₁) + (1/2) p_mix(U₂)`),
explaining why Section 3's pressure concavity and Step 4 pressure limiter use constant `γ`. -/
theorem mixturePressure_nonconcave_counterexample :
    let R : ℝ := 1
    let M_mol : Fin 2 → ℝ := ![1, 1]
    let C_v : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let q : Fin 2 → ℝ := ![0, 0]
    let pMix : ReactiveEulerState 2 → ℝ := fun U ↦
      (mixtureGamma R M_mol C_v U.species - 1) * U.internalEnergy q
    ∃ U₁ U₂ : ReactiveEulerState 2,
      0 < U₁.rho ∧ (∀ i, 0 < U₁.species i) ∧ 0 < U₁.internalEnergy q ∧
      0 < U₂.rho ∧ (∀ i, 0 < U₂.species i) ∧ 0 < U₂.internalEnergy q ∧
      pMix ((1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂) <
        (1 / 2 : ℝ) * pMix U₁ + (1 / 2 : ℝ) * pMix U₂ := by
  let U₁ : ReactiveEulerState 2 :=
    { rho := 3, momX := 0, momY := 0, energy := 1, species := ![2, 1],
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let U₂ : ReactiveEulerState 2 :=
    { rho := 3, momX := 0, momY := 0, energy := 1, species := ![1, 2],
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  refine ⟨U₁, U₂, by norm_num [U₁], fun i ↦ by fin_cases i <;> norm_num [U₁], ?_,
    by norm_num [U₂], fun i ↦ by fin_cases i <;> norm_num [U₂], ?_, ?_⟩
  · simp [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def, U₁]
  · simp [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def, U₂]
  · simp only [mixtureGamma, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def, Fin.sum_univ_two, U₁, U₂]
    norm_num

/-- **Source-discrepancy witness (`paper.tex:78`)**: disproof of the printed relation `T = ρ / p`
on a 1-species ideal gas with `R = 1`, `M_mol = ![1]`, `ρ = 1`, and `T = 2`, where `p = 2` yet
`T = 2 ≠ 1 / 2 = ρ / p`. -/
theorem idealGasTemperature_erratum :
    let R : ℝ := 1
    let M_mol : Fin 1 → ℝ := ![1]
    let T : ℝ := 2
    ∃ U : ReactiveEulerState 1,
      U.rho = 1 ∧
      U.species = ![1] ∧
      idealGasPressure R T M_mol U.species = 2 ∧
      T ≠ U.rho / idealGasPressure R T M_mol U.species := by
  refine ⟨{ rho := 1, momX := 0, momY := 0, energy := 5, species := ![1]
            sum_species := by simp }, rfl, rfl, ?_, ?_⟩
  · simp [idealGasPressure]
  · simp [idealGasPressure]; norm_num

/-! ### 2. Source-Discrepancy Counterexamples -/

/-- Lax–Friedrichs numerical flux as printed in `Eq. (3.2)` (`paper.tex:383`) with
`- α • (U₁ - U₂)` in place of `- α • (U₂ - U₁)`. -/
noncomputable def printedLaxFriedrichsFlux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) : ReactiveEulerState M :=
  (1 / 2 : ℝ) •
    (νx • (fluxX γ q U₁ + fluxX γ q U₂) + νy • (fluxY γ q U₁ + fluxY γ q U₂) -
      α • (U₁ - U₂))

/-- Forward-Euler DG convection cell-average update using `printedLaxFriedrichsFlux`. -/
noncomputable def printedConvectionCellAverageUpdate {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (Δt xL xR yB yT : ℝ) (M_gauss : ℕ)
    (U_K : ℝ × ℝ → ReactiveEulerState M)
    (U_bar : ReactiveEulerState M)
    (U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M) :
    ReactiveEulerState M :=
  let w := (Quadrature.gaussLegendreUnitRule M_gauss).weights
  let px := cellGaussNodes xL xR M_gauss
  let py := cellGaussNodes yB yT M_gauss
  let lam1 := Δt / (xR - xL)
  let lam2 := Δt / (yT - yB)
  U_bar
    - lam1 • ∑ β : Fin (M_gauss + 1), w β •
        (printedLaxFriedrichsFlux γ q α (U_K (xR, py β)) (U_extR β) 1 0 +
         printedLaxFriedrichsFlux γ q α (U_K (xL, py β)) (U_extL β) (-1) 0)
    - lam2 • ∑ β : Fin (M_gauss + 1), w β •
        (printedLaxFriedrichsFlux γ q α (U_K (px β, yT)) (U_extT β) 0 1 +
         printedLaxFriedrichsFlux γ q α (U_K (px β, yB)) (U_extB β) 0 (-1))

/-- **Source-discrepancy witness (`Eq. (3.2)`, `paper.tex:383`)**: with `- α • (U₁ - U₂)`, both
the Zhang–Shu half-step and `printedConvectionCellAverageUpdate` yield `ρ = -1 < 0` on admissible
zero-velocity states `U₁, U₂ ∈ G` satisfying the wave-speed and CFL conditions. -/
theorem printedLaxFriedrichsFlux_violates_positivity :
    let γ : ℝ := 2
    let q : Fin 2 → ℝ := ![0, 0]
    let α : ℝ := 2
    let Δt : ℝ := 1 / 8
    ∃ U₁ U₂ : ReactiveEulerState 2,
      InAdmissibleSet γ q U₁ ∧
      InAdmissibleSet γ q U₂ ∧
      U₁.velX = 0 ∧ U₁.velY = 0 ∧
      U₂.velX = 0 ∧ U₂.velY = 0 ∧
      (|U₁.velX| + U₁.soundSpeed γ q ≤ α ∧ |U₁.velY| + U₁.soundSpeed γ q ≤ α) ∧
      (|U₂.velX| + U₂.soundSpeed γ q ≤ α ∧ |U₂.velY| + U₂.soundSpeed γ q ≤ α) ∧
      α * (Δt / 1 + Δt / 1) ≤ (Quadrature.gaussLobattoUnitRule 1).weights 0 ∧
      (let U_half := U₁ - (1 / α) •
        (printedLaxFriedrichsFlux γ q α U₁ U₂ 1 0 - fluxX γ q U₁);
        U_half.rho = -1 ∧ U_half.rho < 0 ∧ ¬ InAdmissibleSet γ q U_half) ∧
      (let U_avg := printedConvectionCellAverageUpdate γ q α Δt 0 1 0 1 1
        (fun _ ↦ U₁) U₁ (fun _ ↦ U₂) (fun _ ↦ U₂) (fun _ ↦ U₂) (fun _ ↦ U₂);
        U_avg.rho = -1 ∧ U_avg.rho < 0 ∧ ¬ InAdmissibleSet γ q U_avg) := by
  let q : Fin 2 → ℝ := ![0, 0]
  let U₁ : ReactiveEulerState 2 :=
    { rho := 1, momX := 0, momY := 0, energy := 1, species := ![1 / 2, 1 / 2]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  let U₂ : ReactiveEulerState 2 :=
    { rho := 5, momX := 0, momY := 0, energy := 1, species := ![5 / 2, 5 / 2]
      sum_species := by simp [Fin.sum_univ_two] }
  have hp1 : U₁.pressure 2 q = 1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U₁, q, Fin.sum_univ_two]; norm_num
  have hp2 : U₂.pressure 2 q = 1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U₂, q, Fin.sum_univ_two]; norm_num
  have hc1 : U₁.soundSpeed 2 q ≤ 2 := by
    rw [ReactiveEulerState.soundSpeed_def, hp1]
    have hrho1 : U₁.rho = 1 := rfl
    rw [hrho1]
    calc Real.sqrt (2 * 1 / 1) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hc2 : U₂.soundSpeed 2 q ≤ 2 := by
    rw [ReactiveEulerState.soundSpeed_def, hp2]
    have hrho2 : U₂.rho = 5 := rfl
    rw [hrho2]
    calc Real.sqrt (2 * 1 / 5) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hw0 : (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by
    have hsum : ∑ i : Fin 2, (Quadrature.gaussLobattoUnitRule 1).weights i = 1 :=
      (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 1) le_rfl).sum_weights
    have hsym : (Quadrature.gaussLobattoUnitRule 1).weights 1 =
        (Quadrature.gaussLobattoUnitRule 1).weights 0 :=
      gaussLobattoUnitRule_weights_last_eq_zero (M := 1) le_rfl
    rw [Fin.sum_univ_two, hsym] at hsum; linarith
  have hFx1 : (fluxX 2 q U₁).rho = 0 := by simp [U₁]
  have hFx2 : (fluxX 2 q U₂).rho = 0 := by simp [U₂]
  have hFy1 : (fluxY 2 q U₁).rho = 0 := by simp [U₁]
  have hFy2 : (fluxY 2 q U₂).rho = 0 := by simp [U₂]
  refine ⟨U₁, U₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inAdmissibleSet_iff]
    refine ⟨by norm_num [U₁], by rw [hp1]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [U₁]
  · rw [inAdmissibleSet_iff]
    refine ⟨by norm_num [U₂], by rw [hp2]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [U₂]
  · simp [ReactiveEulerState.velX_def, U₁]
  · simp [ReactiveEulerState.velY_def, U₁]
  · simp [ReactiveEulerState.velX_def, U₂]
  · simp [ReactiveEulerState.velY_def, U₂]
  · have hvx : U₁.velX = 0 := by simp [ReactiveEulerState.velX_def, U₁]
    have hvy : U₁.velY = 0 := by simp [ReactiveEulerState.velY_def, U₁]
    rw [hvx, hvy, abs_zero, zero_add]; exact ⟨hc1, hc1⟩
  · have hvx : U₂.velX = 0 := by simp [ReactiveEulerState.velX_def, U₂]
    have hvy : U₂.velY = 0 := by simp [ReactiveEulerState.velY_def, U₂]
    rw [hvx, hvy, abs_zero, zero_add]; exact ⟨hc2, hc2⟩
  · rw [hw0]; norm_num
  · dsimp only
    have hrho : (U₁ - (1 / (2 : ℝ)) •
        (printedLaxFriedrichsFlux 2 q 2 U₁ U₂ 1 0 - fluxX 2 q U₁)).rho = -1 := by
      simp only [sub_rho, smul_rho, printedLaxFriedrichsFlux, add_rho, hFx1, hFx2, hFy1, hFy2]
      norm_num [U₁, U₂]
    exact ⟨hrho, by linarith, fun h ↦ by linarith [h.rho_pos]⟩
  · dsimp only
    have hw_gl : ∑ β : Fin 2, (Quadrature.gaussLegendreUnitRule 1).weights β = 1 :=
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).sum_weights
    have hrho : (printedConvectionCellAverageUpdate 2 q 2 (1 / 8) 0 1 0 1 1
        (fun _ ↦ U₁) U₁ (fun _ ↦ U₂) (fun _ ↦ U₂) (fun _ ↦ U₂) (fun _ ↦ U₂)).rho = -1 := by
      simp only [printedConvectionCellAverageUpdate, sub_rho, smul_rho, sum_rho,
        printedLaxFriedrichsFlux, add_rho, hFx1, hFx2, hFy1, hFy2]
      simp only [← Finset.sum_mul, hw_gl]
      norm_num [U₁, U₂]
    exact ⟨hrho, by linarith, fun h ↦ by linarith [h.rho_pos]⟩

/-- **Source-divergence witness (`Theorem 2.3`, `paper.tex:276-291`)**: on a non-trivial
two-species balanced production–destruction system with strictly positive off-diagonal rates,
exact order condition `r + 2 * s - 3 = 0`, and equal positive total mass across history levels
`∑ c^{n-2} = ∑ c^{n-1} = ∑ c^n = 2`, omitting positivity on `c^{n-2}` allows `mpms2Step` to
produce a strictly negative entry even when `c^n, c^{n-1} > 0`. -/
theorem mpms2_history_nonneg_counterexample :
    ∃ (sys : ProdDestrSystem (Fin 2)) (dt s r : ℝ) (cPrev2 cPrev1 cCurr : Fin 2 → ℝ),
      sys.IsBalanced ∧
      (∀ c, ∀ i j : Fin 2, i ≠ j → 0 < sys.p c i j) ∧
      0 < dt ∧
      r + 2 * s - 3 = 0 ∧
      (∑ i, cPrev2 i = ∑ i, cCurr i ∧ ∑ i, cPrev1 i = ∑ i, cCurr i) ∧
      (∀ i, 0 ≤ cCurr i) ∧
      (∀ i, 0 < cCurr i) ∧
      (∀ i, 0 < cPrev1 i) ∧
      cPrev2 0 < 0 ∧
      (∀ i, 0 < mpms2Sigma s r cPrev2 cPrev1 cCurr i) ∧
      mpms2Step sys dt s r cPrev2 cPrev1 cCurr 0 < 0 := by
  let sys : ProdDestrSystem (Fin 2) :=
    { p := fun _ i j ↦ if i ≠ j then 1 else 0
      d := fun _ i j ↦ if i ≠ j then 1 else 0 }
  let cPrev2 : Fin 2 → ℝ := ![-4, 6]
  let cPrev1 : Fin 2 → ℝ := ![1, 1]
  let cCurr : Fin 2 → ℝ := ![1, 1]
  have hσ_eq : ∀ j : Fin 2, mpms2Sigma 2 (-1) cPrev2 cPrev1 cCurr j = 1 := fun j ↦ by
    fin_cases j <;> simp [mpms2Sigma_apply, cPrev2, cPrev1, cCurr] <;> norm_num
  let cSol : Fin 2 → ℝ := ![-(1 / 24 : ℝ), 49 / 24]
  have hsol : patankarSolve ((3 / 2 : ℝ) * (1 / 15)) (sys.p cCurr) (sys.d cCurr)
      (mpms2Sigma 2 (-1) cPrev2 cPrev1 cCurr)
      (fun i ↦ (1 / 4 : ℝ) * cPrev2 i + (3 / 4 : ℝ) * cCurr i) = cSol := by
    symm
    refine patankarSolve_unique (by norm_num)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
      (fun j ↦ by rw [hσ_eq j]; exact zero_lt_one) fun i ↦ ?_
    fin_cases i <;> simp only [Fin.sum_univ_two, hσ_eq, sys, cPrev2, cCurr, cSol] <;> norm_num
  refine ⟨sys, 1 / 15, 2, -1, cPrev2, cPrev1, cCurr,
    (by rw [ProdDestrSystem.isBalanced_def]
        intro _ _ i j; fin_cases i <;> fin_cases j <;> simp [sys]),
    fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sys],
    by norm_num, by norm_num,
    ⟨by simp [cPrev2, cCurr, Fin.sum_univ_two]; norm_num, by simp [cPrev1, cCurr]⟩,
    fun i ↦ by fin_cases i <;> norm_num [cCurr],
    fun i ↦ by fin_cases i <;> norm_num [cCurr],
    fun i ↦ by fin_cases i <;> norm_num [cPrev1],
    by norm_num [cPrev2], fun j ↦ by rw [hσ_eq j]; exact zero_lt_one, ?_⟩
  rw [mpms2Step_def, hsol]; norm_num [cSol]

/-- **Source-divergence witness (`Theorem 2.4`, `paper.tex:339-354`)**: on a non-trivial
two-species balanced production–destruction system with strictly positive off-diagonal rates,
exact order conditions `r = -3 * s + 6` and `pExp = 3 * s - 8`, and equal positive total mass
across history levels `∑ c^{n-3} = ∑ c^{n-2} = ∑ c^{n-1} = ∑ c^n = 2`, omitting positivity on
`c^{n-3}` allows `mpms3Step` to produce a strictly negative entry even when
`c^n, c^{n-1}, c^{n-2} > 0`. -/
theorem mpms3_history_nonneg_counterexample :
    ∃ (sys : ProdDestrSystem (Fin 2)) (dt s r pExp : ℝ)
      (cPrev3 cPrev2 cPrev1 cCurr : Fin 2 → ℝ),
      sys.IsBalanced ∧
      (∀ c, ∀ i j : Fin 2, i ≠ j → 0 < sys.p c i j) ∧
      0 < dt ∧
      r = -3 * s + 6 ∧
      pExp = 3 * s - 8 ∧
      (∑ i, cPrev3 i = ∑ i, cCurr i ∧ ∑ i, cPrev2 i = ∑ i, cCurr i ∧
        ∑ i, cPrev1 i = ∑ i, cCurr i) ∧
      (∀ i, 0 ≤ cCurr i) ∧
      (∀ i, 0 < cCurr i) ∧
      (∀ i, 0 < cPrev1 i) ∧
      (∀ i, 0 < cPrev2 i) ∧
      cPrev3 0 < 0 ∧
      (∀ i, 0 < mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr i) ∧
      mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr 0 < 0 := by
  let sys : ProdDestrSystem (Fin 2) :=
    { p := fun _ i j ↦ if i ≠ j then 1 else 0
      d := fun _ i j ↦ if i ≠ j then 1 else 0 }
  let cPrev3 : Fin 2 → ℝ := ![-2, 4]
  let cPrev2 : Fin 2 → ℝ := ![1, 1]
  let cPrev1 : Fin 2 → ℝ := ![1, 1]
  let cCurr : Fin 2 → ℝ := ![1, 1]
  have hσ_eq : ∀ j : Fin 2, mpms3Sigma 3 (-3) 1 cPrev3 cPrev2 cPrev1 cCurr j = 1 := fun j ↦ by
    fin_cases j <;> simp [mpms3Sigma_apply, cPrev3, cPrev2, cPrev1, cCurr]
  let cSol : Fin 2 → ℝ := ![-(1 / 54 : ℝ), 109 / 54]
  have hsol : patankarSolve (9 / 200 : ℝ)
      (fun i j ↦ (4 / 9 : ℝ) * sys.p cPrev3 i j + (16 / 9 : ℝ) * sys.p cCurr i j)
      (fun i j ↦ (4 / 9 : ℝ) * sys.d cPrev3 i j + (16 / 9 : ℝ) * sys.d cCurr i j)
      (mpms3Sigma 3 (-3) 1 cPrev3 cPrev2 cPrev1 cCurr)
      (fun i ↦ (11 / 27 : ℝ) * cPrev3 i + (16 / 27 : ℝ) * cCurr i) = cSol := by
    symm
    refine patankarSolve_unique (by norm_num)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys] <;> norm_num)
      (fun j ↦ by rw [hσ_eq j]; exact zero_lt_one) fun i ↦ ?_
    fin_cases i <;> simp only [Fin.sum_univ_two, hσ_eq, sys, cPrev3, cCurr, cSol] <;> norm_num
  refine ⟨sys, 9 / 200, 3, -3, 1, cPrev3, cPrev2, cPrev1, cCurr,
    (by rw [ProdDestrSystem.isBalanced_def]
        intro _ _ i j; fin_cases i <;> fin_cases j <;> simp [sys]),
    fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sys],
    by norm_num, by norm_num, by norm_num,
    ⟨by simp [cPrev3, cCurr, Fin.sum_univ_two]; norm_num,
     by simp [cPrev2, cCurr], by simp [cPrev1, cCurr]⟩,
    fun i ↦ by fin_cases i <;> norm_num [cCurr],
    fun i ↦ by fin_cases i <;> norm_num [cCurr],
    fun i ↦ by fin_cases i <;> norm_num [cPrev1],
    fun i ↦ by fin_cases i <;> norm_num [cPrev2],
    by norm_num [cPrev3], fun j ↦ by rw [hσ_eq j]; exact zero_lt_one, ?_⟩
  rw [mpms3Step_def, hsol]; norm_num [cSol]

/-- **Source-divergence witness (`paper.tex:491, 495`)**: guarding Step 2 by `ρ_min < 0` instead
of `ρ_min < ε` sets `θ₁ = 1` when `ρ_min = 0` (even when `U_bar = 1/2 • U 0 + 1/2 • U 1 ∈ G`
satisfies `ε < U_bar.rho`), leaving a zero-density node unchanged with `rho = 0 ∉ G`. -/
theorem paperLimiter_step2_zero_density_counterexample :
    let γ : ℝ := 2
    let q : Fin 1 → ℝ := ![0]
    let ε : ℝ := 1 / 4
    let S : Finset (Fin 2) := Finset.univ
    have hS : S.Nonempty := Finset.univ_nonempty
    ∃ (U_bar : ReactiveEulerState 1) (U : Fin 2 → ReactiveEulerState 1),
      (1 / 2 : ℝ) • U 0 + (1 / 2 : ℝ) • U 1 = U_bar ∧
      InAdmissibleSet γ q U_bar ∧
      ε < U_bar.rho ∧
      0 ≤ S.inf' hS (fun x ↦ (U x).rho) ∧
      S.inf' hS (fun x ↦ (U x).rho) = 0 ∧
      (let ρ_min := S.inf' hS (fun x ↦ (U x).rho);
       let θ₁ := if ρ_min < 0 then (U_bar.rho - ε) / (U_bar.rho - ρ_min) else 1;
       let U_hat := U_bar + θ₁ • (U 0 - U_bar);
       U_hat.rho = 0 ∧ ¬ InAdmissibleSet γ q U_hat) := by
  let U0 : ReactiveEulerState 1 :=
    { rho := 0, momX := 0, momY := 0, energy := 0, species := ![0], sum_species := by simp }
  let U1 : ReactiveEulerState 1 :=
    { rho := 2, momX := 0, momY := 0, energy := 2, species := ![2], sum_species := by simp }
  let U_bar : ReactiveEulerState 1 := (1 / 2 : ℝ) • U0 + (1 / 2 : ℝ) • U1
  let U : Fin 2 → ReactiveEulerState 1 := ![U0, U1]
  have hmin_eq : Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 2 ↦ (U x).rho) = 0 := by
    apply le_antisymm
    · exact Finset.inf'_le (fun x : Fin 2 ↦ (U x).rho) (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]; intro x _; fin_cases x <;> norm_num [U, U0, U1]
  have hp_bar : U_bar.pressure 2 ![0] = 1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U_bar, U0, U1]; norm_num
  refine ⟨U_bar, U, rfl, ?_, ?_, by rw [hmin_eq], hmin_eq, ?_⟩
  · rw [inAdmissibleSet_iff]
    refine ⟨by norm_num [U_bar, U0, U1], by rw [hp_bar]; norm_num, fun i ↦ ?_⟩
    fin_cases i; norm_num [U_bar, U0, U1]
  · norm_num [U_bar, U0, U1]
  · dsimp only
    rw [hmin_eq, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl 0 h)),
      one_smul, add_sub_cancel]
    refine ⟨rfl, fun h ↦ ?_⟩
    have h0 := h.rho_pos; simp [U, U0] at h0

/-! ### 3. `Q^k` Tensor-Product Polynomial CFL Corollary (`Theorem 3.2`) -/

/-- Evaluation of a separable `Q^k` tensor-product polynomial
`U_h(x, y) = ∑_m P_{x,m}(x) P_{y,m}(y) V_m` at `p = (x, y)`. -/
noncomputable def tensorPolyState {M N : ℕ}
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (p : ℝ × ℝ) : ReactiveEulerState M :=
  ∑ m : Fin N, ((Px m).eval p.1 * (Py m).eval p.2) • V m

/-- Unfolding lemma for `tensorPolyState`. -/
theorem tensorPolyState_def {M N : ℕ}
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M) (p : ℝ × ℝ) :
    tensorPolyState Px Py V p = ∑ m : Fin N, ((Px m).eval p.1 * (Py m).eval p.2) • V m := by
  unfold tensorPolyState; rfl

/-- Exact cell average `(1 / |K|) ∬_K U_h(x, y) dx dy` of a separable `Q^k` tensor-product
polynomial on `[xL, xR] × [yB, yT]`. -/
noncomputable def tensorPolyCellAvg {M N : ℕ} (xL xR yB yT : ℝ)
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M) : ReactiveEulerState M :=
  ∑ m : Fin N, ((∫ t in (0 : ℝ)..1, (Px m).eval (affineNode xL xR t)) *
    (∫ s in (0 : ℝ)..1, (Py m).eval (affineNode yB yT s))) • V m

/-- Exactness of `(M_lob + 1) × (M_gauss + 1)` Gauss–Lobatto × Gauss quadrature for `Q^k`
states when `k ≤ 2 * M_lob - 1` and `k ≤ 2 * M_gauss + 1`. -/
theorem tensorPolyCellAvg_eq_lobatto_gauss {M N k M_gauss M_lob : ℕ}
    (hM_lob : 1 ≤ M_lob) (hdeg_lob : k ≤ 2 * M_lob - 1) (hdeg_gauss : k ≤ 2 * M_gauss + 1)
    (xL xR yB yT : ℝ) (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k) :
    tensorPolyCellAvg xL xR yB yT Px Py V =
      ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
        ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
        tensorPolyState Px Py V
          (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β) := by
  symm
  simpa only [tensorPolyState, tensorPolyCellAvg, cellLobattoNodes_apply, cellGaussNodes_apply,
    Quadrature.gaussLobattoUnitRule_nodes, Quadrature.gaussLegendreUnitRule_nodes] using
    tensor_quadrature_exact_of_poly
      (Quadrature.isExactOfDegree_gaussLobattoUnitRule hM_lob)
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_gauss)
      xL xR yB yT Px Py V
      (fun m ↦ (hdeg m).1.trans hdeg_lob) (fun m ↦ (hdeg m).2.trans hdeg_gauss)

/-- Exactness of `(M_gauss + 1) × (M_lob + 1)` Gauss × Gauss–Lobatto quadrature for `Q^k`
states when `k ≤ 2 * M_gauss + 1` and `k ≤ 2 * M_lob - 1`. -/
theorem tensorPolyCellAvg_eq_gauss_lobatto {M N k M_gauss M_lob : ℕ}
    (hM_lob : 1 ≤ M_lob) (hdeg_gauss : k ≤ 2 * M_gauss + 1) (hdeg_lob : k ≤ 2 * M_lob - 1)
    (xL xR yB yT : ℝ) (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k) :
    tensorPolyCellAvg xL xR yB yT Px Py V =
      ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
          (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
        tensorPolyState Px Py V
          (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s) := by
  symm
  simpa only [tensorPolyState, tensorPolyCellAvg, cellLobattoNodes_apply, cellGaussNodes_apply,
    Quadrature.gaussLobattoUnitRule_nodes, Quadrature.gaussLegendreUnitRule_nodes] using
    tensor_quadrature_exact_of_poly
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_gauss)
      (Quadrature.isExactOfDegree_gaussLobattoUnitRule hM_lob)
      xL xR yB yT Px Py V
      (fun m ↦ (hdeg m).1.trans hdeg_gauss) (fun m ↦ (hdeg m).2.trans hdeg_lob)

/-- Exactness of `(M_gauss + 1) × (M_gauss + 1)` tensor Gauss–Legendre quadrature for `Q^k`
states when `k ≤ 2 * M_gauss + 1`. -/
theorem tensorPolyCellAvg_eq_gauss_gauss {M N k M_gauss : ℕ}
    (hdeg_gauss : k ≤ 2 * M_gauss + 1)
    (xL xR yB yT : ℝ) (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k) :
    ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      tensorPolyState Px Py V
        (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
    tensorPolyCellAvg xL xR yB yT Px Py V := by
  rw [Fintype.sum_prod_type]
  simpa only [tensorPolyState, tensorPolyCellAvg, cellGaussNodes_apply,
    Quadrature.gaussLegendreUnitRule_nodes] using
    tensor_quadrature_exact_of_poly
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_gauss)
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M_gauss)
      xL xR yB yT Px Py V
      (fun m ↦ (hdeg m).1.trans hdeg_gauss) (fun m ↦ (hdeg m).2.trans hdeg_gauss)

/-- **`Q^k` Tensor-Product Polynomial CFL Corollary (`Theorem 3.2`, `paper.tex:434-440`)**:
for any `Q^k` polynomial state with `1 ≤ M_lob`, `k ≤ 2 * M_gauss + 1`, and `k ≤ 2 * M_lob - 1`,
its exact cell average `tensorPolyCellAvg` matches both tensor-product quadrature rules, so under
nodewise admissibility in `G`, wave-speed bounds, and the CFL condition,
`convectionCellAverageUpdate ... ∈ G`. -/
theorem convectionCellAverageUpdate_inAdmissibleSet_of_tensorPoly
    {M N k M_gauss M_lob : ℕ} {γ α Δt xL xR yB yT : ℝ}
    (hγ : 1 < γ) (hM_lob : 1 ≤ M_lob)
    (hdeg_gauss : k ≤ 2 * M_gauss + 1) (hdeg_lob : k ≤ 2 * M_lob - 1)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {q : Fin M → ℝ}
    (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg : ∀ m, (Px m).natDegree ≤ k ∧ (Py m).natDegree ≤ k)
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (tensorPolyState Px Py V p))
    (hU_extL : ∀ β, InAdmissibleSet γ q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSet γ q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSet γ q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSet γ q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeed γ q (tensorPolyState Px Py V p) ≤ α ∧
      |ReactiveEulerState.velY (tensorPolyState Px Py V p)| +
        ReactiveEulerState.soundSpeed γ q (tensorPolyState Px Py V p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSet γ q
      (convectionCellAverageUpdate γ q α Δt xL xR yB yT M_gauss
        (tensorPolyState Px Py V)
        (tensorPolyCellAvg xL xR yB yT Px Py V)
        U_extL U_extR U_extB U_extT) :=
  convectionCellAverageUpdate_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy
    (tensorPolyCellAvg_eq_lobatto_gauss hM_lob hdeg_lob hdeg_gauss xL xR yB yT Px Py V hdeg)
    (tensorPolyCellAvg_eq_gauss_lobatto hM_lob hdeg_gauss hdeg_lob xL xR yB yT Px Py V hdeg)
    hU_S hU_extL hU_extR hU_extB hU_extT hwave_K hwave_extL hwave_extR hwave_extB hwave_extT hcfl

/-! ### 4. Energy-Margin Variants of Theorem 3.3 -/

private lemma boundPreservingLimiter_gauss_avg' {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ) (xL xR yB yT : ℝ) (M_gauss : ℕ)
    (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (U : ℝ × ℝ → ReactiveEulerState M)
    (havg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) = U_bar) :
    ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      boundPreservingLimiter γ q U_bar ε S hS U
        (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) = U_bar := by
  let e := finProdFinEquiv (m := M_gauss + 1) (n := M_gauss + 1)
  let w : Fin ((M_gauss + 1) * (M_gauss + 1)) → ℝ := fun k ↦
    (Quadrature.gaussLegendreUnitRule M_gauss).weights (e.symm k).1 *
      (Quadrature.gaussLegendreUnitRule M_gauss).weights (e.symm k).2
  let pts : Fin ((M_gauss + 1) * (M_gauss + 1)) → ℝ × ℝ := fun k ↦
    (cellGaussNodes xL xR M_gauss (e.symm k).1, cellGaussNodes yB yT M_gauss (e.symm k).2)
  have hw : ∑ k, w k = 1 := by
    rw [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
      (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2)]
    exact sum_gaussLegendre_weights_eq_one M_gauss
  have havg' : ∑ k, w k • U (pts k) = U_bar := by
    rw [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2))]
    exact havg
  have hlim := boundPreservingLimiter_avg γ q U_bar ε S hS U w pts hw havg'
  rwa [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
    ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
      (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
    boundPreservingLimiter γ q U_bar ε S hS U
      (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2))] at hlim

/-- **Energy-margin variant of Theorem 3.3 (MPMS2 case)**: for an arbitrary (possibly endothermic)
balanced reaction system, all five bound-preservation and conservation conclusions hold under
`Δt ≤ (1 / 2) Δt_CFL` whenever every post-Step-2 Gauss-point state satisfies the pure-species
enthalpy margin `∀ i, U₂.rho * q i < U₂.energy - U₂.kineticEnergy`. -/
theorem coupledDGMPMS2_bound_preserving_of_energy_margin
    {M : ℕ} {γ α Δt xL xR yB yT ε : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB) (hε : 0 < ε)
    {q : Fin M → ℝ}
    {U_K_prev2 U_K_prev1 U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev2 U_bar_curr : ReactiveEulerState M}
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev2 : InAdmissibleSet γ q U_bar_prev2)
    (hbar_x : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S2 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev2 p))
    (hU_S1 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev1 p))
    (hU_S0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL : ∀ β, InAdmissibleSet γ q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSet γ q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSet γ q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSet γ q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT β) ≤ α)
    (hcfl : α * ((2 * Δt) / (xR - xL) + (2 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0)
    (s r : ℝ) (sys : ProdDestrSystem (Fin M)) (hbal : sys.IsBalanced)
    (U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState M)
    (havg₁ : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₁ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT)
    (hmargin : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      ∀ i : Fin M, U₂.rho * q i < U₂.energy - U₂.kineticEnergy)
    (hinterp₂ : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms2Sigma s r (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      U_poly₂ gaussPt = eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * Δt)
        (sys.p (U_K_curr gaussPt).species) (sys.d (U_K_curr gaussPt).species) σ U₂) :
    let S₁ := cellGaussPointSet xL xR yB yT M_gauss
    let S_K := cellQuadratureNodeSet xL xR yB yT M_gauss M_lob
    let U_bar₁ := coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
      U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT
    let U_gauss_new : Fin (M_gauss + 1) × Fin (M_gauss + 1) → ReactiveEulerState M := fun l ↦
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε S₁
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms2Sigma s r (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * Δt)
        (sys.p (U_K_curr gaussPt).species) (sys.d (U_K_curr gaussPt).species) σ U₂
    let U_bar_new := ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) • U_gauss_new l
    let U_final := boundPreservingLimiter γ q U_bar_new ε S_K
      (cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob) U_poly₂
    InAdmissibleSet γ q U_bar_new ∧
      U_bar_new.rho = U_bar₁.rho ∧
      (∀ p ∈ S_K, InAdmissibleSet γ q (U_final p)) ∧
      (∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
        U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
        U_bar_new) ∧
      (∀ p ∈ S_K, (∑ i : Fin M, (U_final p).massFraction i = 1) ∧
        ∀ i : Fin M, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1) := by
  intro S₁ S_K U_bar₁ U_gauss_new U_bar_new U_final
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hS₁ : S₁.Nonempty := cellGaussPointSet_nonempty xL xR yB yT M_gauss
  have hS_K : S_K.Nonempty := cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob
  have hbar₁_adm : InAdmissibleSet γ q U_bar₁ :=
    coupledDGMPMS2Stage1_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy hbar_prev2
      hbar_x hbar_y hU_S0 hU_extL hU_extR hU_extB hU_extT hwave_K
      hwave_extL hwave_extR hwave_extB hwave_extT hcfl
  have hgauss_adm : ∀ l, InAdmissibleSet γ q (U_gauss_new l) := by
    intro l
    let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
    have hU₂_adm := boundPreservingLimiter_inAdmissibleSet hγ hbar₁_adm hε S₁ hS₁
      U_poly₁ (gaussPoint_mem_cellGaussPointSet xL xR yB yT M_gauss l.1 l.2)
    have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
      (mem_cellQuadratureNodes_iff xL xR yB yT M_gauss M_lob gaussPt).mpr
        (Or.inr (Or.inr ⟨l.1, l.2, rfl⟩))
    have hc0 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
      fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
    exact eulerSpeciesPatankarUpdate_inAdmissibleSet_of_energy_margin hγ hU₂_adm (by positivity)
      (fun i j ↦ (hbal _ hc0 i j).1) (fun i j ↦ (hbal _ hc0 i j).2)
      (mpms2Sigma_pos s r (hU_S2 gaussPt hgauss_mem).species_pos
        (hU_S1 gaussPt hgauss_mem).species_pos (hU_S0 gaussPt hgauss_mem).species_pos)
      (hmargin l)
  have hw_pos : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      0 < (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2 := fun l ↦
    mul_pos (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.1)
      (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.2)
  have hbar_new_adm : InAdmissibleSet γ q U_bar_new :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun l _ ↦ (hw_pos l).le)
      ⟨(0, 0), Finset.mem_univ _, hw_pos (0, 0)⟩ (fun l _ _ ↦ hgauss_adm l)
  have hrho_cons : U_bar_new.rho = U_bar₁.rho := by
    have hlim₁_avg := boundPreservingLimiter_gauss_avg' γ q U_bar₁ ε xL xR yB yT M_gauss
      S₁ hS₁ U_poly₁ havg₁
    have hlim₁_rho : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) *
        (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho =
        U_bar₁.rho := by
      simpa [sum_rho, smul_rho] using congrArg ReactiveEulerState.rho hlim₁_avg
    have hpt_rho : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        (U_gauss_new l).rho = (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho := by
      intro l
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
        (mem_cellQuadratureNodes_iff xL xR yB yT M_gauss M_lob gaussPt).mpr
          (Or.inr (Or.inr ⟨l.1, l.2, rfl⟩))
      have hc0 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
        fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
      exact eulerSpeciesPatankarUpdate_rho (by positivity)
        (fun i j ↦ (hbal _ hc0 i j).2) (fun i j ↦ (hbal _ hc0 i j).1)
        (mpms2Sigma_pos s r (hU_S2 gaussPt hgauss_mem).species_pos
          (hU_S1 gaussPt hgauss_mem).species_pos (hU_S0 gaussPt hgauss_mem).species_pos) _
    simp only [U_bar_new, sum_rho, smul_rho]
    rw [Finset.sum_congr rfl fun l _ ↦ congrArg _ (hpt_rho l), hlim₁_rho]
  have hlim₂_adm : ∀ p ∈ S_K, InAdmissibleSet γ q (U_final p) :=
    fun p hp ↦ boundPreservingLimiter_inAdmissibleSet hγ hbar_new_adm hε S_K hS_K U_poly₂ hp
  have hpoly₂_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₂ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ (hinterp₂ l)
  have hfinal_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    boundPreservingLimiter_gauss_avg' γ q U_bar_new ε xL xR yB yT M_gauss S_K hS_K U_poly₂
      hpoly₂_avg
  exact ⟨hbar_new_adm, hrho_cons, hlim₂_adm, hfinal_avg, fun p hp ↦
    ⟨(hlim₂_adm p hp).sum_massFraction_eq_one,
      fun i ↦ ⟨(hlim₂_adm p hp).massFraction_pos i, (hlim₂_adm p hp).massFraction_le_one i⟩⟩⟩

/-- **Energy-margin variant of Theorem 3.3 (MPMS3 case)**: for an arbitrary (possibly endothermic)
balanced reaction system, all five bound-preservation and conservation conclusions hold under
`Δt ≤ (1 / 3) Δt_CFL` whenever every post-Step-2 Gauss-point state satisfies the pure-species
enthalpy margin `∀ i, U₂.rho * q i < U₂.energy - U₂.kineticEnergy`. -/
theorem coupledDGMPMS3_bound_preserving_of_energy_margin
    {M : ℕ} {γ α Δt xL xR yB yT ε : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB) (hε : 0 < ε)
    {q : Fin M → ℝ}
    {U_K_prev3 U_K_prev2 U_K_prev1 U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev3 U_bar_curr : ReactiveEulerState M}
    {U_extL3 U_extR3 U_extB3 U_extT3 : Fin (M_gauss + 1) → ReactiveEulerState M}
    {U_extL0 U_extR0 U_extB0 U_extT0 : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev3 : InAdmissibleSet γ q U_bar_prev3)
    (hbar_x3 : U_bar_prev3 = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_prev3 (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y3 : U_bar_prev3 = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_prev3 (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hbar_x0 : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y0 : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev3 p))
    (hU_S2 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev2 p))
    (hU_S1 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev1 p))
    (hU_S0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL3 : ∀ β, InAdmissibleSet γ q (U_extL3 β))
    (hU_extR3 : ∀ β, InAdmissibleSet γ q (U_extR3 β))
    (hU_extB3 : ∀ β, InAdmissibleSet γ q (U_extB3 β))
    (hU_extT3 : ∀ β, InAdmissibleSet γ q (U_extT3 β))
    (hU_extL0 : ∀ β, InAdmissibleSet γ q (U_extL0 β))
    (hU_extR0 : ∀ β, InAdmissibleSet γ q (U_extR0 β))
    (hU_extB0 : ∀ β, InAdmissibleSet γ q (U_extB0 β))
    (hU_extT0 : ∀ β, InAdmissibleSet γ q (U_extT0 β))
    (hwave_K3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α)
    (hwave_K0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL3 : ∀ β, |ReactiveEulerState.velX (U_extL3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL3 β) ≤ α)
    (hwave_extR3 : ∀ β, |ReactiveEulerState.velX (U_extR3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR3 β) ≤ α)
    (hwave_extB3 : ∀ β, |ReactiveEulerState.velY (U_extB3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB3 β) ≤ α)
    (hwave_extT3 : ∀ β, |ReactiveEulerState.velY (U_extT3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT3 β) ≤ α)
    (hwave_extL0 : ∀ β, |ReactiveEulerState.velX (U_extL0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL0 β) ≤ α)
    (hwave_extR0 : ∀ β, |ReactiveEulerState.velX (U_extR0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR0 β) ≤ α)
    (hwave_extB0 : ∀ β, |ReactiveEulerState.velY (U_extB0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB0 β) ≤ α)
    (hwave_extT0 : ∀ β, |ReactiveEulerState.velY (U_extT0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT0 β) ≤ α)
    (hcfl : α * ((3 * Δt) / (xR - xL) + (3 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0)
    (s r pExp : ℝ) (sys : ProdDestrSystem (Fin M)) (hbal : sys.IsBalanced)
    (U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState M)
    (havg₁ : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₁ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0)
    (hmargin : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      ∀ i : Fin M, U₂.rho * q i < U₂.energy - U₂.kineticEnergy)
    (hinterp₂ : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms3Sigma s r pExp (U_K_prev3 gaussPt).species (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      U_poly₂ gaussPt = eulerSpeciesPatankarUpdate Δt
        (fun a b ↦ (4 / 9 : ℝ) * sys.p (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.p (U_K_curr gaussPt).species a b)
        (fun a b ↦ (4 / 9 : ℝ) * sys.d (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.d (U_K_curr gaussPt).species a b)
        σ U₂) :
    let S₁ := cellGaussPointSet xL xR yB yT M_gauss
    let S_K := cellQuadratureNodeSet xL xR yB yT M_gauss M_lob
    let U_bar₁ := coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
      U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
      U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0
    let U_gauss_new : Fin (M_gauss + 1) × Fin (M_gauss + 1) → ReactiveEulerState M := fun l ↦
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε S₁
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms3Sigma s r pExp (U_K_prev3 gaussPt).species (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      eulerSpeciesPatankarUpdate Δt
        (fun a b ↦ (4 / 9 : ℝ) * sys.p (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.p (U_K_curr gaussPt).species a b)
        (fun a b ↦ (4 / 9 : ℝ) * sys.d (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.d (U_K_curr gaussPt).species a b)
        σ U₂
    let U_bar_new := ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) • U_gauss_new l
    let U_final := boundPreservingLimiter γ q U_bar_new ε S_K
      (cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob) U_poly₂
    InAdmissibleSet γ q U_bar_new ∧
      U_bar_new.rho = U_bar₁.rho ∧
      (∀ p ∈ S_K, InAdmissibleSet γ q (U_final p)) ∧
      (∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
        U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
        U_bar_new) ∧
      (∀ p ∈ S_K, (∑ i : Fin M, (U_final p).massFraction i = 1) ∧
        ∀ i : Fin M, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1) := by
  intro S₁ S_K U_bar₁ U_gauss_new U_bar_new U_final
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hS₁ : S₁.Nonempty := cellGaussPointSet_nonempty xL xR yB yT M_gauss
  have hS_K : S_K.Nonempty := cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob
  have hbar₁_adm : InAdmissibleSet γ q U_bar₁ :=
    coupledDGMPMS3Stage1_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy hbar_prev3
      hbar_x3 hbar_y3 hbar_x0 hbar_y0 hU_S3 hU_S0 hU_extL3 hU_extR3 hU_extB3 hU_extT3
      hU_extL0 hU_extR0 hU_extB0 hU_extT0 hwave_K3 hwave_K0 hwave_extL3 hwave_extR3
      hwave_extB3 hwave_extT3 hwave_extL0 hwave_extR0 hwave_extB0 hwave_extT0 hcfl
  have hgauss_adm : ∀ l, InAdmissibleSet γ q (U_gauss_new l) := by
    intro l
    let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
    have hU₂_adm := boundPreservingLimiter_inAdmissibleSet hγ hbar₁_adm hε S₁ hS₁
      U_poly₁ (gaussPoint_mem_cellGaussPointSet xL xR yB yT M_gauss l.1 l.2)
    have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
      (mem_cellQuadratureNodes_iff xL xR yB yT M_gauss M_lob gaussPt).mpr
        (Or.inr (Or.inr ⟨l.1, l.2, rfl⟩))
    have hc30 : ∀ i, 0 ≤ (U_K_prev3 gaussPt).species i :=
      fun i ↦ ((hU_S3 gaussPt hgauss_mem).species_pos i).le
    have hc00 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
      fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
    exact eulerSpeciesPatankarUpdate_inAdmissibleSet_of_energy_margin hγ hU₂_adm hΔt.le
      (fun a b ↦ add_nonneg (mul_nonneg (by norm_num) (hbal _ hc30 a b).1)
        (mul_nonneg (by norm_num) (hbal _ hc00 a b).1))
      (fun a b ↦ by rw [(hbal _ hc30 a b).2, (hbal _ hc00 a b).2])
      (mpms3Sigma_pos s r pExp (hU_S3 gaussPt hgauss_mem).species_pos
        (hU_S2 gaussPt hgauss_mem).species_pos (hU_S1 gaussPt hgauss_mem).species_pos
        (hU_S0 gaussPt hgauss_mem).species_pos)
      (hmargin l)
  have hw_pos : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      0 < (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2 := fun l ↦
    mul_pos (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.1)
      (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.2)
  have hbar_new_adm : InAdmissibleSet γ q U_bar_new :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun l _ ↦ (hw_pos l).le)
      ⟨(0, 0), Finset.mem_univ _, hw_pos (0, 0)⟩ (fun l _ _ ↦ hgauss_adm l)
  have hrho_cons : U_bar_new.rho = U_bar₁.rho := by
    have hlim₁_avg := boundPreservingLimiter_gauss_avg' γ q U_bar₁ ε xL xR yB yT M_gauss
      S₁ hS₁ U_poly₁ havg₁
    have hlim₁_rho : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) *
        (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho =
        U_bar₁.rho := by
      simpa [sum_rho, smul_rho] using congrArg ReactiveEulerState.rho hlim₁_avg
    have hpt_rho : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        (U_gauss_new l).rho = (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho := by
      intro l
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
        (mem_cellQuadratureNodes_iff xL xR yB yT M_gauss M_lob gaussPt).mpr
          (Or.inr (Or.inr ⟨l.1, l.2, rfl⟩))
      have hc30 : ∀ i, 0 ≤ (U_K_prev3 gaussPt).species i :=
        fun i ↦ ((hU_S3 gaussPt hgauss_mem).species_pos i).le
      have hc00 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
        fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
      exact eulerSpeciesPatankarUpdate_rho hΔt.le
        (fun a b ↦ by rw [(hbal _ hc30 a b).2, (hbal _ hc00 a b).2])
        (fun a b ↦ add_nonneg (mul_nonneg (by norm_num) (hbal _ hc30 a b).1)
          (mul_nonneg (by norm_num) (hbal _ hc00 a b).1))
        (mpms3Sigma_pos s r pExp (hU_S3 gaussPt hgauss_mem).species_pos
          (hU_S2 gaussPt hgauss_mem).species_pos (hU_S1 gaussPt hgauss_mem).species_pos
          (hU_S0 gaussPt hgauss_mem).species_pos) _
    simp only [U_bar_new, sum_rho, smul_rho]
    rw [Finset.sum_congr rfl fun l _ ↦ congrArg _ (hpt_rho l), hlim₁_rho]
  have hlim₂_adm : ∀ p ∈ S_K, InAdmissibleSet γ q (U_final p) :=
    fun p hp ↦ boundPreservingLimiter_inAdmissibleSet hγ hbar_new_adm hε S_K hS_K U_poly₂ hp
  have hpoly₂_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₂ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ (hinterp₂ l)
  have hfinal_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    boundPreservingLimiter_gauss_avg' γ q U_bar_new ε xL xR yB yT M_gauss S_K hS_K U_poly₂
      hpoly₂_avg
  exact ⟨hbar_new_adm, hrho_cons, hlim₂_adm, hfinal_avg, fun p hp ↦
    ⟨(hlim₂_adm p hp).sum_massFraction_eq_one,
      fun i ↦ ⟨(hlim₂_adm p hp).massFraction_pos i, (hlim₂_adm p hp).massFraction_le_one i⟩⟩⟩

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Base two-species reactive Euler state `V₀` for the `Q^1` non-vacuity witness. -/
noncomputable def witnessV0 : ReactiveEulerState 2 where
  rho := 2
  momX := 0
  momY := 0
  energy := 10
  species := ![1, 1]
  sum_species := by simp [Fin.sum_univ_two]; norm_num

/-- Linear variation state `V₁` for the `Q^1` non-vacuity witness. -/
noncomputable def witnessV1 : ReactiveEulerState 2 where
  rho := 1
  momX := 0
  momY := 0
  energy := 5
  species := ![1 / 2, 1 / 2]
  sum_species := by simp [Fin.sum_univ_two]; norm_num

/-- Non-constant `Q^1` state `V₀ + x • V₁` on `[0, 1] × [0, 1]`. -/
noncomputable def witnessPolyState : ℝ × ℝ → ReactiveEulerState 2 :=
  tensorPolyState ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1]

/-- Exact cell average of `witnessPolyState` on `[0, 1] × [0, 1]`. -/
noncomputable def witnessCellAvg : ReactiveEulerState 2 :=
  tensorPolyCellAvg 0 1 0 1 ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1]

/-- Exothermic two-species production–destruction system (`K_tilde = 1 > 0`). -/
def witnessExothermicSystem : ProdDestrSystem (Fin 2) where
  p c i j := if i = 1 ∧ j = 0 then c 0 else 0
  d c i j := if i = 0 ∧ j = 1 then c 0 else 0

private lemma witnessPolyState_eval (p : ℝ × ℝ) :
    witnessPolyState p = witnessV0 + p.1 • witnessV1 := by
  simp [witnessPolyState, tensorPolyState, Fin.sum_univ_two]

private lemma witnessPolyState_inAdmissibleSet {p : ℝ × ℝ} (hx0 : 0 ≤ p.1) :
    InAdmissibleSet (7 / 5 : ℝ) ![1, 0] (witnessPolyState p) := by
  rw [witnessPolyState_eval]
  have hp : (witnessV0 + p.1 • witnessV1).pressure (7 / 5 : ℝ) ![1, 0] =
      (18 / 5 : ℝ) * (1 + p.1 / 2) := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [witnessV0, witnessV1, Fin.sum_univ_two]; ring
  rw [inAdmissibleSet_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp [witnessV0, witnessV1]; linarith
  · rw [hp]; linarith
  · fin_cases i <;> simp [witnessV0, witnessV1] <;> linarith

private lemma witnessPolyState_wave {p : ℝ × ℝ} (hx0 : 0 ≤ p.1) :
    |ReactiveEulerState.velX (witnessPolyState p)| +
      ReactiveEulerState.soundSpeed (7 / 5 : ℝ) ![1, 0] (witnessPolyState p) ≤ 2 ∧
    |ReactiveEulerState.velY (witnessPolyState p)| +
      ReactiveEulerState.soundSpeed (7 / 5 : ℝ) ![1, 0] (witnessPolyState p) ≤ 2 := by
  rw [witnessPolyState_eval]
  have hvx : (witnessV0 + p.1 • witnessV1).velX = 0 := by
    simp [ReactiveEulerState.velX_def, witnessV0, witnessV1]
  have hvy : (witnessV0 + p.1 • witnessV1).velY = 0 := by
    simp [ReactiveEulerState.velY_def, witnessV0, witnessV1]
  have hrho : (witnessV0 + p.1 • witnessV1).rho = 2 + p.1 := by
    simp [witnessV0, witnessV1]
  have hp : (witnessV0 + p.1 • witnessV1).pressure (7 / 5 : ℝ) ![1, 0] =
      (18 / 5 : ℝ) * (1 + p.1 / 2) := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [witnessV0, witnessV1, Fin.sum_univ_two]; ring
  have hrho_ne : 2 + p.1 ≠ 0 := by linarith
  have hsound : (witnessV0 + p.1 • witnessV1).soundSpeed (7 / 5 : ℝ) ![1, 0] ≤ 2 := by
    rw [ReactiveEulerState.soundSpeed_def, hp, hrho]
    have hfrac : (7 / 5 : ℝ) * ((18 / 5 : ℝ) * (1 + p.1 / 2)) / (2 + p.1) = 63 / 25 := by
      field_simp [hrho_ne]; ring
    rw [hfrac]
    calc Real.sqrt (63 / 25) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  rw [hvx, hvy, abs_zero, zero_add]; exact ⟨hsound, hsound⟩

private lemma cellQuadratureNodes_unit_x_nonneg {p : ℝ × ℝ}
    (hp : p ∈ cellQuadratureNodes 0 1 0 1 1 1) : 0 ≤ p.1 := by
  rw [mem_cellQuadratureNodes_iff] at hp
  rcases hp with ⟨β, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨β, _, rfl⟩
  · have h := (Quadrature.gaussLegendreUnitNodes_mem_Icc 1 β).1
    simp [cellGaussNodes_apply, affineNode_def]; linarith
  · have h := (Quadrature.gaussLobattoUnitNodes_mem_Icc 1 r).1
    simp [cellLobattoNodes_apply, affineNode_def]; linarith
  · have h := (Quadrature.gaussLegendreUnitNodes_mem_Icc 1 β).1
    simp [cellGaussNodes_apply, affineNode_def]; linarith

private lemma gaussLobattoUnitRule_one_weight0 :
    (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by
  have hsum : ∑ i : Fin 2, (Quadrature.gaussLobattoUnitRule 1).weights i = 1 :=
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 1) le_rfl).sum_weights
  have hsym : (Quadrature.gaussLobattoUnitRule 1).weights 1 =
      (Quadrature.gaussLobattoUnitRule 1).weights 0 :=
    gaussLobattoUnitRule_weights_last_eq_zero (M := 1) le_rfl
  rw [Fin.sum_univ_two, hsym] at hsum; linarith

private lemma witness_deg :
    ∀ m : Fin 2, ((![1, Polynomial.X] : Fin 2 → ℝ[X]) m).natDegree ≤ 1 ∧
      ((![1, 1] : Fin 2 → ℝ[X]) m).natDegree ≤ 1 := fun m ↦ by
  fin_cases m <;> simp

private lemma witness_gauss_inj : Function.Injective
    (fun l : Fin 2 × Fin 2 ↦ (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2)) := by
  intro l₁ l₂ hEq
  have h1 : Quadrature.gaussLegendreUnitNodes 1 l₁.1 =
      Quadrature.gaussLegendreUnitNodes 1 l₂.1 := by
    have := congrArg Prod.fst hEq; simpa [cellGaussNodes_apply, affineNode_def] using this
  have h2 : Quadrature.gaussLegendreUnitNodes 1 l₁.2 =
      Quadrature.gaussLegendreUnitNodes 1 l₂.2 := by
    have := congrArg Prod.snd hEq; simpa [cellGaussNodes_apply, affineNode_def] using this
  exact Prod.ext (Quadrature.injective_gaussLegendreUnitNodes 1 h1)
    (Quadrature.injective_gaussLegendreUnitNodes 1 h2)

/-- **Unconditional non-degenerate witness for `Theorem 3.2`**: instantiates
`convectionCellAverageUpdate_inAdmissibleSet_of_tensorPoly` on `witnessPolyState` on
`[0, 1] × [0, 1]` with `M = 2, γ = 7/5, M_gauss = 1, M_lob = 1`. -/
theorem convectionCellAverageUpdate_nonvacuous :
    witnessPolyState (0, 0) ≠ witnessPolyState (1, 0) ∧
      InAdmissibleSet (7 / 5 : ℝ) ![1, 0]
        (convectionCellAverageUpdate (7 / 5 : ℝ) ![1, 0] 2 (1 / 8) 0 1 0 1 1
          witnessPolyState witnessCellAvg
          (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
          (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)) := by
  have h0_eq : witnessPolyState (0, 0) = witnessV0 := by rw [witnessPolyState_eval]; simp
  refine ⟨?_, ?_⟩
  · intro hEq
    have hrho := congrArg ReactiveEulerState.rho hEq
    rw [witnessPolyState_eval, witnessPolyState_eval] at hrho
    norm_num [witnessV0, witnessV1] at hrho
  · exact convectionCellAverageUpdate_inAdmissibleSet_of_tensorPoly
      (k := 1) (M_gauss := 1) (M_lob := 1) (Δt := 1 / 8)
      (by norm_num) le_rfl (by omega) (by omega)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num : (0 : ℝ) < 1 - 0)
      ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1] witness_deg
      (fun _ hp ↦ witnessPolyState_inAdmissibleSet (cellQuadratureNodes_unit_x_nonneg hp))
      (fun _ ↦ h0_eq ▸ witnessPolyState_inAdmissibleSet le_rfl)
      (fun _ ↦ h0_eq ▸ witnessPolyState_inAdmissibleSet le_rfl)
      (fun _ ↦ h0_eq ▸ witnessPolyState_inAdmissibleSet le_rfl)
      (fun _ ↦ h0_eq ▸ witnessPolyState_inAdmissibleSet le_rfl)
      (fun _ hp ↦ witnessPolyState_wave (cellQuadratureNodes_unit_x_nonneg hp))
      (fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).1)
      (fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).1)
      (fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).2)
      (fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).2)
      (by rw [gaussLobattoUnitRule_one_weight0]; norm_num)

/-- **Unconditional non-degenerate joint-hypothesis witness for `Theorem 3.3`**: instantiates
both `coupledDGMPMS2_bound_preserving` and `coupledDGMPMS3_bound_preserving` simultaneously on
`witnessPolyState` with exothermic reaction system `witnessExothermicSystem` (`K_tilde = 1 > 0`,
`q = ![1, 0]`, `γ = 7/5`, `M_gauss = 1`, `M_lob = 1`, `Δt = 1/32`). -/
theorem coupledDGMPMS2_and_MPMS3_nonvacuous :
    witnessPolyState (0, 0) ≠ witnessPolyState (1, 0) ∧
      witnessExothermicSystem.IsBalanced ∧
      witnessExothermicSystem.IsNonEndothermic ![1, 0] ∧
      0 < witnessExothermicSystem.p (witnessPolyState (0, 0)).species 1 0 ∧
      (∃ U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState 2,
        let S₁ := cellGaussPointSet 0 1 0 1 1
        let S_K := cellQuadratureNodeSet 0 1 0 1 1 1
        let U_bar₁ := coupledDGMPMS2Stage1 (7 / 5 : ℝ) ![1, 0] 2 (1 / 32) 0 1 0 1 1
          witnessPolyState witnessCellAvg witnessCellAvg
          (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
        let U_gauss_new : Fin 2 × Fin 2 → ReactiveEulerState 2 := fun l ↦
          let gaussPt := (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2)
          let U₂ := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar₁ (1 / 10) S₁
            (cellGaussPointSet_nonempty 0 1 0 1 1) U_poly₁ gaussPt
          let σ := mpms2Sigma 1 1 (witnessPolyState gaussPt).species
            (witnessPolyState gaussPt).species (witnessPolyState gaussPt).species
          eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * (1 / 32))
            (witnessExothermicSystem.p (witnessPolyState gaussPt).species)
            (witnessExothermicSystem.d (witnessPolyState gaussPt).species) σ U₂
        let U_bar_new := ∑ l : Fin 2 × Fin 2,
          ((Quadrature.gaussLegendreUnitRule 1).weights l.1 *
            (Quadrature.gaussLegendreUnitRule 1).weights l.2) • U_gauss_new l
        let U_final := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar_new (1 / 10) S_K
          (cellQuadratureNodeSet_nonempty 0 1 0 1 1 1) U_poly₂
        InAdmissibleSet (7 / 5 : ℝ) ![1, 0] U_bar_new ∧
          U_bar_new.rho = U_bar₁.rho ∧
          (∀ p ∈ S_K, InAdmissibleSet (7 / 5 : ℝ) ![1, 0] (U_final p)) ∧
          (∑ l : Fin 2 × Fin 2,
            ((Quadrature.gaussLegendreUnitRule 1).weights l.1 *
              (Quadrature.gaussLegendreUnitRule 1).weights l.2) •
            U_final (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) = U_bar_new) ∧
          (∀ p ∈ S_K, (∑ i : Fin 2, (U_final p).massFraction i = 1) ∧
            ∀ i : Fin 2, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1)) ∧
      (∃ U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState 2,
        let S₁ := cellGaussPointSet 0 1 0 1 1
        let S_K := cellQuadratureNodeSet 0 1 0 1 1 1
        let U_bar₁ := coupledDGMPMS3Stage1 (7 / 5 : ℝ) ![1, 0] 2 (1 / 32) 0 1 0 1 1
          witnessPolyState witnessPolyState witnessCellAvg witnessCellAvg
          (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
          (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
        let U_gauss_new : Fin 2 × Fin 2 → ReactiveEulerState 2 := fun l ↦
          let gaussPt := (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2)
          let U₂ := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar₁ (1 / 10) S₁
            (cellGaussPointSet_nonempty 0 1 0 1 1) U_poly₁ gaussPt
          let σ := mpms3Sigma 1 1 0 (witnessPolyState gaussPt).species
            (witnessPolyState gaussPt).species (witnessPolyState gaussPt).species
            (witnessPolyState gaussPt).species
          eulerSpeciesPatankarUpdate (1 / 32)
            (fun a b ↦ (4 / 9 : ℝ) *
                witnessExothermicSystem.p (witnessPolyState gaussPt).species a b +
              (16 / 9 : ℝ) *
                witnessExothermicSystem.p (witnessPolyState gaussPt).species a b)
            (fun a b ↦ (4 / 9 : ℝ) *
                witnessExothermicSystem.d (witnessPolyState gaussPt).species a b +
              (16 / 9 : ℝ) *
                witnessExothermicSystem.d (witnessPolyState gaussPt).species a b)
            σ U₂
        let U_bar_new := ∑ l : Fin 2 × Fin 2,
          ((Quadrature.gaussLegendreUnitRule 1).weights l.1 *
            (Quadrature.gaussLegendreUnitRule 1).weights l.2) • U_gauss_new l
        let U_final := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar_new (1 / 10) S_K
          (cellQuadratureNodeSet_nonempty 0 1 0 1 1 1) U_poly₂
        InAdmissibleSet (7 / 5 : ℝ) ![1, 0] U_bar_new ∧
          U_bar_new.rho = U_bar₁.rho ∧
          (∀ p ∈ S_K, InAdmissibleSet (7 / 5 : ℝ) ![1, 0] (U_final p)) ∧
          (∑ l : Fin 2 × Fin 2,
            ((Quadrature.gaussLegendreUnitRule 1).weights l.1 *
              (Quadrature.gaussLegendreUnitRule 1).weights l.2) •
            U_final (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) = U_bar_new) ∧
          (∀ p ∈ S_K, (∑ i : Fin 2, (U_final p).massFraction i = 1) ∧
            ∀ i : Fin 2, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1)) := by
  classical
  have hbar_gg := tensorPolyCellAvg_eq_gauss_gauss
    (M_gauss := 1) (by omega) 0 1 0 1 ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1]
    witness_deg
  have hw_pos : ∀ l : Fin 2 × Fin 2,
      0 < (Quadrature.gaussLegendreUnitRule 1).weights l.1 *
        (Quadrature.gaussLegendreUnitRule 1).weights l.2 := fun l ↦
    mul_pos (Quadrature.isPositive_gaussLegendreUnitRule 1 l.1)
      (Quadrature.isPositive_gaussLegendreUnitRule 1 l.2)
  have hbar_adm : InAdmissibleSet (7 / 5 : ℝ) ![1, 0] witnessCellAvg := by
    rw [witnessCellAvg, ← hbar_gg]
    refine InAdmissibleSet.sum_smul Finset.univ (by norm_num) (fun l _ ↦ (hw_pos l).le)
      ⟨(0, 0), Finset.mem_univ _, hw_pos (0, 0)⟩ fun l _ _ ↦ ?_
    exact witnessPolyState_inAdmissibleSet
      (cellQuadratureNodes_unit_x_nonneg
        ((mem_cellQuadratureNodes_iff 0 1 0 1 1 1 _).mpr (Or.inr (Or.inr ⟨l.1, l.2, rfl⟩))))
  have hbal : witnessExothermicSystem.IsBalanced := by
    rw [ProdDestrSystem.isBalanced_def]
    intro c hc i j
    fin_cases i <;> fin_cases j <;> simp [witnessExothermicSystem, hc 0]
  have hnonendo : witnessExothermicSystem.IsNonEndothermic ![1, 0] := by
    rw [ProdDestrSystem.isNonEndothermic_def]
    intro c hc i j
    fin_cases i <;> fin_cases j <;> simp [witnessExothermicSystem, hc 0]
  have h0_eq : witnessPolyState (0, 0) = witnessV0 := by rw [witnessPolyState_eval]; simp
  have hbar_x : witnessCellAvg = ∑ r : Fin 2, ∑ β : Fin 2,
      ((Quadrature.gaussLobattoUnitRule 1).weights r *
        (Quadrature.gaussLegendreUnitRule 1).weights β) •
      witnessPolyState (cellLobattoNodes 0 1 1 r, cellGaussNodes 0 1 1 β) :=
    tensorPolyCellAvg_eq_lobatto_gauss
      (M_gauss := 1) (M_lob := 1) le_rfl (by omega) (by omega) 0 1 0 1
      ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1] witness_deg
  have hbar_y : witnessCellAvg = ∑ β : Fin 2, ∑ s : Fin 2,
      ((Quadrature.gaussLegendreUnitRule 1).weights β *
        (Quadrature.gaussLobattoUnitRule 1).weights s) •
      witnessPolyState (cellGaussNodes 0 1 1 β, cellLobattoNodes 0 1 1 s) :=
    tensorPolyCellAvg_eq_gauss_lobatto
      (M_gauss := 1) (M_lob := 1) le_rfl (by omega) (by omega) 0 1 0 1
      ![1, Polynomial.X] ![1, 1] ![witnessV0, witnessV1] witness_deg
  let hadm_bdry : ∀ _ : Fin 2, InAdmissibleSet (7 / 5 : ℝ) ![1, 0] witnessV0 :=
    fun _ ↦ h0_eq ▸ witnessPolyState_inAdmissibleSet le_rfl
  let hwx_bdry : ∀ _ : Fin 2, |witnessV0.velX| + witnessV0.soundSpeed (7 / 5 : ℝ) ![1, 0] ≤ 2 :=
    fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).1
  let hwy_bdry : ∀ _ : Fin 2, |witnessV0.velY| + witnessV0.soundSpeed (7 / 5 : ℝ) ![1, 0] ≤ 2 :=
    fun _ ↦ (h0_eq ▸ witnessPolyState_wave (p := (0, 0)) le_rfl).2
  let hadm_quad : ∀ p ∈ cellQuadratureNodes 0 1 0 1 1 1,
      InAdmissibleSet (7 / 5 : ℝ) ![1, 0] (witnessPolyState p) :=
    fun _ hp ↦ witnessPolyState_inAdmissibleSet (cellQuadratureNodes_unit_x_nonneg hp)
  refine ⟨?_, hbal, hnonendo, ?_, ?_, ?_⟩
  · intro hEq
    have hrho := congrArg ReactiveEulerState.rho hEq
    rw [witnessPolyState_eval, witnessPolyState_eval] at hrho
    norm_num [witnessV0, witnessV1] at hrho
  · rw [h0_eq]; simp [witnessExothermicSystem, witnessV0]
  · let U_bar₁ := coupledDGMPMS2Stage1 (7 / 5 : ℝ) ![1, 0] 2 (1 / 32) 0 1 0 1 1
      witnessPolyState witnessCellAvg witnessCellAvg
      (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
    let U_poly₁ : ℝ × ℝ → ReactiveEulerState 2 := fun _ ↦ U_bar₁
    let U_gauss_new : Fin 2 × Fin 2 → ReactiveEulerState 2 := fun l ↦
      let gaussPt := (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2)
      let U₂ := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar₁ (1 / 10)
        (cellGaussPointSet 0 1 0 1 1) (cellGaussPointSet_nonempty 0 1 0 1 1) U_poly₁ gaussPt
      let σ := mpms2Sigma 1 1 (witnessPolyState gaussPt).species
        (witnessPolyState gaussPt).species (witnessPolyState gaussPt).species
      eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * (1 / 32))
        (witnessExothermicSystem.p (witnessPolyState gaussPt).species)
        (witnessExothermicSystem.d (witnessPolyState gaussPt).species) σ U₂
    let U_poly₂ : ℝ × ℝ → ReactiveEulerState 2 := fun p ↦
      if h : ∃ l : Fin 2 × Fin 2,
          (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) = p then
        U_gauss_new h.choose
      else witnessCellAvg
    refine ⟨U_poly₁, U_poly₂, coupledDGMPMS2_bound_preserving
      (Δt := 1 / 32) (by norm_num) le_rfl
      (by norm_num) (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num)
      hbar_adm hbar_x hbar_y hadm_quad hadm_quad hadm_quad
      hadm_bdry hadm_bdry hadm_bdry hadm_bdry
      (fun _ hp ↦ witnessPolyState_wave (cellQuadratureNodes_unit_x_nonneg hp))
      hwx_bdry hwx_bdry hwy_bdry hwy_bdry
      (by rw [gaussLobattoUnitRule_one_weight0]; norm_num)
      1 1 witnessExothermicSystem hbal hnonendo U_poly₁ U_poly₂
      (by simp only [U_poly₁, ← Finset.sum_smul, sum_gaussLegendre_weights_eq_one 1, one_smul]; rfl)
      (fun l ↦ by
        have hex : ∃ l' : Fin 2 × Fin 2,
            (cellGaussNodes 0 1 1 l'.1, cellGaussNodes 0 1 1 l'.2) =
            (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) := ⟨l, rfl⟩
        simp only [U_poly₂, hex, ↓reduceDIte]
        exact congrArg U_gauss_new (witness_gauss_inj hex.choose_spec))⟩
  · let U_bar₁ := coupledDGMPMS3Stage1 (7 / 5 : ℝ) ![1, 0] 2 (1 / 32) 0 1 0 1 1
      witnessPolyState witnessPolyState witnessCellAvg witnessCellAvg
      (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
      (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0) (fun _ ↦ witnessV0)
    let U_poly₁ : ℝ × ℝ → ReactiveEulerState 2 := fun _ ↦ U_bar₁
    let U_gauss_new : Fin 2 × Fin 2 → ReactiveEulerState 2 := fun l ↦
      let gaussPt := (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2)
      let U₂ := boundPreservingLimiter (7 / 5 : ℝ) ![1, 0] U_bar₁ (1 / 10)
        (cellGaussPointSet 0 1 0 1 1) (cellGaussPointSet_nonempty 0 1 0 1 1) U_poly₁ gaussPt
      let σ := mpms3Sigma 1 1 0 (witnessPolyState gaussPt).species
        (witnessPolyState gaussPt).species (witnessPolyState gaussPt).species
        (witnessPolyState gaussPt).species
      eulerSpeciesPatankarUpdate (1 / 32)
        (fun a b ↦
          (4 / 9 : ℝ) * witnessExothermicSystem.p (witnessPolyState gaussPt).species a b +
          (16 / 9 : ℝ) * witnessExothermicSystem.p (witnessPolyState gaussPt).species a b)
        (fun a b ↦
          (4 / 9 : ℝ) * witnessExothermicSystem.d (witnessPolyState gaussPt).species a b +
          (16 / 9 : ℝ) * witnessExothermicSystem.d (witnessPolyState gaussPt).species a b)
        σ U₂
    let U_poly₂ : ℝ × ℝ → ReactiveEulerState 2 := fun p ↦
      if h : ∃ l : Fin 2 × Fin 2,
          (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) = p then
        U_gauss_new h.choose
      else witnessCellAvg
    refine ⟨U_poly₁, U_poly₂, coupledDGMPMS3_bound_preserving
      (Δt := 1 / 32) (by norm_num) le_rfl
      (by norm_num) (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num)
      hbar_adm hbar_x hbar_y hbar_x hbar_y hadm_quad hadm_quad hadm_quad hadm_quad
      hadm_bdry hadm_bdry hadm_bdry hadm_bdry hadm_bdry hadm_bdry hadm_bdry hadm_bdry
      (fun _ hp ↦ witnessPolyState_wave (cellQuadratureNodes_unit_x_nonneg hp))
      (fun _ hp ↦ witnessPolyState_wave (cellQuadratureNodes_unit_x_nonneg hp))
      hwx_bdry hwx_bdry hwy_bdry hwy_bdry hwx_bdry hwx_bdry hwy_bdry hwy_bdry
      (by rw [gaussLobattoUnitRule_one_weight0]; norm_num)
      1 1 0 witnessExothermicSystem hbal hnonendo U_poly₁ U_poly₂
      (by simp only [U_poly₁, ← Finset.sum_smul, sum_gaussLegendre_weights_eq_one 1, one_smul]; rfl)
      (fun l ↦ by
        have hex : ∃ l' : Fin 2 × Fin 2,
            (cellGaussNodes 0 1 1 l'.1, cellGaussNodes 0 1 1 l'.2) =
            (cellGaussNodes 0 1 1 l.1, cellGaussNodes 0 1 1 l.2) := ⟨l, rfl⟩
        simp only [U_poly₂, hex, ↓reduceDIte]
        exact congrArg U_gauss_new (witness_gauss_inj hex.choose_spec))⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for `Assumption 2.1` and Section 3.3
(`Eq. (3.8)`, `Eq. (3.9)`, `paper.tex:455-475`)**: constructs a nonzero conservative
2-cell periodic upwind convection operator `F` satisfying `ConvectionEulerPositivity F 1` together
with a nonzero balanced 2-species production–destruction system `sys`, and jointly instantiates
`coupledMPMS2_pos_preserving`, `sum_coupledMPMS2Step`, `coupledMPMS3_pos_preserving`, and
`sum_coupledMPMS3Step` at `Δt = 1 / 3` with exact accuracy exponents. -/
theorem coupledMPMS2_and_MPMS3_pos_preserving_nonvacuous :
    let F : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun c k i ↦ c (k + 1) i - c k i
    let sys : Fin 2 → ProdDestrSystem (Fin 2) := fun _ ↦
      { p := fun x i j ↦ if i ≠ j then x j else 0
        d := fun x i j ↦ if i ≠ j then x i else 0 }
    let cCurr : Fin 2 → Fin 2 → ℝ := ![![(2 : ℝ), 1], ![1, 3]]
    ConvectionEulerPositivity F 1 ∧
      F cCurr 0 0 ≠ 0 ∧
      (∀ k : Fin 2, (sys k).IsBalanced) ∧
      (∀ k : Fin 2, ∀ i j : Fin 2, i ≠ j → 0 < (sys k).p (cCurr k) i j) ∧
      (∀ k i : Fin 2, 0 < coupledMPMS2Step sys F (1 / 3) 1 1 cCurr cCurr cCurr k i) ∧
      (∀ k i : Fin 2, 0 < coupledMPMS3Step sys F (1 / 3) 2 0 (-2) cCurr cCurr cCurr cCurr k i) ∧
      (∑ k : Fin 2, ∑ i : Fin 2, coupledMPMS2Step sys F (1 / 3) 1 1 cCurr cCurr cCurr k i =
        ∑ k : Fin 2, ∑ i : Fin 2, cCurr k i) ∧
      (∑ k : Fin 2, ∑ i : Fin 2,
          coupledMPMS3Step sys F (1 / 3) 2 0 (-2) cCurr cCurr cCurr cCurr k i =
        ∑ k : Fin 2, ∑ i : Fin 2, cCurr k i) := by
  intro F sys cCurr
  have hconv : ConvectionEulerPositivity F 1 := by
    rw [convectionEulerPositivity_def]
    refine ⟨zero_lt_one, fun c hc dt hdt0 hdt1 k i ↦ ?_⟩
    have hrew : c k i + dt * (c (k + 1) i - c k i) = (1 - dt) * c k i + dt * c (k + 1) i := by ring
    rw [hrew]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hdt1) (hc k i)) (mul_nonneg hdt0 (hc (k + 1) i))
  have hbal : ∀ k : Fin 2, (sys k).IsBalanced := by
    intro _; rw [ProdDestrSystem.isBalanced_def]
    intro x hx i j; dsimp [sys]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hx j]
  have hc_pos : ∀ k i : Fin 2, 0 < cCurr k i := fun k i ↦ by
    fin_cases k <;> fin_cases i <;> norm_num [cCurr]
  have hF_cons : ∑ k : Fin 2, ∑ i : Fin 2, F cCurr k i = 0 := by
    simp [F, cCurr, Fin.sum_univ_two]; norm_num
  refine ⟨hconv, by norm_num [F, cCurr], hbal, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [sys, cCurr]
  · exact coupledMPMS2_pos_preserving hbal hconv (by norm_num) (by norm_num) 1 1
      hc_pos hc_pos hc_pos
  · exact coupledMPMS3_pos_preserving hbal hconv (by norm_num) (by norm_num) 2 0 (-2)
      hc_pos hc_pos hc_pos hc_pos
  · simp_rw [sum_coupledMPMS2Step (dt := 1 / 3) hbal F (by norm_num) 1 1 hc_pos hc_pos hc_pos]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hF_cons, mul_zero, add_zero]; ring
  · simp_rw [sum_coupledMPMS3Step (dt := 1 / 3) hbal F (by norm_num) 2 0 (-2)
      hc_pos hc_pos hc_pos hc_pos]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hF_cons, mul_zero, add_zero]; ring

end Papers.arxiv_2211_05600
