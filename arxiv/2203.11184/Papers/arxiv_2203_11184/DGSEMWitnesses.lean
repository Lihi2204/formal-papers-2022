module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.PseudoEquilibrium
public import Papers.arxiv_2203_11184.HLLCPositivity
public import Papers.arxiv_2203_11184.SemiDiscreteDGSEM
public import Papers.arxiv_2203_11184.DGSEMEntropy
public import Papers.arxiv_2203_11184.Limiters

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3, 6.2 & 7: Limiter Corollary, Counterexample, and Non-Vacuity Witnesses

Formalization of complementary Section 3, Section 6.2, and Section 7 results from Abgrall, Rai,
Renac (`arXiv:2203.11184`) under standard Lean axioms:
- `applyAllLimiters_admissible_purePhase`: Section 7 three-stage limiter preserves
  `purePhaseSet d Γ₀ pi₀` for pure-phase EOS nodal fields whose cell average satisfies
  `⟨U⟩_κ ∈ purePhaseSet d Γ₀ pi₀`, `ε ≤ ⟨ρ⟩_κ`, and `ε ≤ ρe(⟨U⟩_κ) - p_{∞,0}`.
- `not_dgsem_cellAverage_admissible_multicomp`: explicit `P = 1`, `d = 2` square-element
  counterexample showing that even when all nodal states, exterior traces, Rusanov mid-states,
  and boundary HLLC star states belong to `Ω_GM`, Carlier–Renac pseudo-equilibrium (eq. (79))
  holds, and both CFL conditions (80a)–(80b) hold, the updated multicomponent cell average
  `⟨U^{n+1}⟩_κ` can leave `Ω_GM`.
- Joint-hypothesis non-vacuity witnesses (`P = 2`, `d = 2`, GLL nodes/weights/differentiation
  matrix, nonzero velocity, `Π > 0`, non-constant states) for
  `thm_dgsem_high_order_accuracy` (curvilinear `O(h^2)` accuracy on a genuinely curved element
  family with `(hCP, dCPMinus, dCPPlus)` and `(physFluxDot, dHLLCMinus, dHLLCPlus)`),
  `thm_dgsem_freestream_preservation`, `thm_dgsem_cell_averaged_scheme`,
  `thm_dgsem_entropy_inequality_purePhase` (with Rusanov-dissipated EC interface flux
  `rusanovECFlux`), and `dgsem_eos_bounds_of_nodal_and_edge_bounds`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Section 7 Corollary: Pure-Phase Invariance of `applyAllLimiters` -/

/-- Pure-phase specialization of Section 7 (`applyAllLimiters`): when all nodal states share
pure-phase EOS parameters `(Γ₀, Π₀)` with `m_Γ ≤ Γ₀ ≤ M_Γ` (`0 < m_Γ`), `m_Π ≤ Π₀ ≤ M_Π`
(`0 ≤ m_Π`), `⟨U⟩_κ ∈ purePhaseSet d Γ₀ Π₀`, `ε ≤ ⟨ρ⟩_κ`, and `ε ≤ ρe(⟨U⟩_κ) - Π₀ / (Γ₀ + 1)`,
every limited nodal state remains in `purePhaseSet d Γ₀ Π₀`. -/
theorem applyAllLimiters_admissible_purePhase {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0)
    {ε mΓ MΓ mPi MPi Γ₀ pi₀ : ℝ} (hε : 0 < ε) (hmΓPos : 0 < mΓ) (hmPiNonneg : 0 ≤ mPi)
    (hmΓ : mΓ ≤ Γ₀) (hMΓ : Γ₀ ≤ MΓ) (hmPi : mPi ≤ pi₀) (hMPi : pi₀ ≤ MPi)
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hAvgPure : cellAverage w jac U ∈ purePhaseSet d Γ₀ pi₀)
    (hΓNode : ∀ a b : Fin (P + 1), gammaParam (U a b) = Γ₀)
    (hPiNode : ∀ a b : Fin (P + 1), piParam (U a b) = pi₀)
    (hρAvg : ε ≤ density (cellAverage w jac U))
    (heAvg : ε ≤ internalEnergyDensity (cellAverage w jac U) - pi₀ / (Γ₀ + 1))
    (i j : Fin (P + 1)) :
    applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j ∈ purePhaseSet d Γ₀ pi₀ := by
  obtain ⟨_, hΓAvg, hPiAvg⟩ := (mem_purePhaseSet_iff).mp hAvgPure
  set U₁ := limitDensity w jac ε U
  have hAvg₁ : cellAverage w jac U₁ = cellAverage w jac U := cellAverage_limitDensity hVol ε U
  have hΓEOS : ∀ a b : Fin (P + 1),
      gammaParam (limitEOSParams w jac mΓ MΓ mPi MPi U₁ a b) = Γ₀ := by
    intro a b
    rw [gammaParam_limitEOSParams, hAvg₁, hΓAvg, gammaParam_limitDensity, hΓNode a b]
    ring
  have hPiEOS : ∀ a b : Fin (P + 1),
      piParam (limitEOSParams w jac mΓ MΓ mPi MPi U₁ a b) = pi₀ := by
    intro a b
    rw [piParam_limitEOSParams, hAvg₁, hPiAvg, piParam_limitDensity, hPiNode a b]
    ring
  have heNode : ∀ a b : Fin (P + 1),
      pInf (limitEOSParams w jac mΓ MΓ mPi MPi U₁ a b) + ε ≤
        internalEnergyDensity (cellAverage w jac U) := by
    intro a b
    rw [pInf_def, pInfOfParams_def, hΓEOS a b, hPiEOS a b]
    linarith
  have hMain := applyAllLimiters_admissible_and_bounds hVol hε hmΓPos hmPiNonneg hρAvg
    (hΓAvg ▸ hmΓ) (hΓAvg ▸ hMΓ) (hPiAvg ▸ hmPi) (hPiAvg ▸ hMPi) heNode i j
  refine (mem_purePhaseSet_iff).mpr ⟨hMain.1, ?_, ?_⟩
  · rw [applyAllLimiters_def, gammaParam_limitInternalEnergy]
    exact hΓEOS i j
  · rw [applyAllLimiters_def, piParam_limitInternalEnergy]
    exact hPiEOS i j

/-! ### Section 6.2 Counterexample: Multicomponent DGSEM Cell Average Can Leave `Ω_GM` -/

private lemma gllRefWeights_one_eq_pair :
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 1 0 = 1 ∧
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 1 1 = 1 := by
  have hSum := NumericalAnalysis.DiscontinuousGalerkin.sum_gllRefWeights (by omega : 1 ≤ 1)
  rw [Fin.sum_univ_two] at hSum
  have hDeg : (Polynomial.X : Polynomial ℝ).natDegree ≤ 2 * 1 - 1 := by
    simp only [Polynomial.natDegree_X]; omega
  have hEx := gllRefWeights_exact (P := 1) (by omega : 1 ≤ 1) hDeg
  have hDeriv : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2) ξ ξ :=
    fun ξ _ => by simpa using (hasDerivAt_pow 2 ξ).div_const 2
  have hInt : (∫ ξ in (-1 : ℝ)..1, (ξ : ℝ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (continuous_id.intervalIntegrable _ _)]
    norm_num
  rw [Fin.sum_univ_two] at hEx
  have h0 : gllRefNodes 1 0 = -1 := gllRefNodes_zero 1
  have h1 : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) (by omega : 1 ≤ 1)
  simp only [Polynomial.eval_X, h0, h1, Fin.isValue] at hEx
  rw [hInt] at hEx
  exact ⟨by linarith, by linarith⟩

/-- Concrete `P = 1`, `d = 2` square-element counterexample showing that unconditional positivity
of the cell average fails for the multicomponent HLLC–DGSEM scheme (`main.tex:1550–1577`): all
nodal states, exterior traces, Rusanov mid-states, and boundary HLLC star states lie in `Ω_GM`,
Carlier–Renac pseudo-equilibrium holds, and both CFL conditions (80a)–(80b) hold (`dt = 1/84`),
yet `cellAverage w jac Unext ∉ Ω_GM` because `internalEnergyDensity < pInf`. -/
theorem not_dgsem_cellAverage_admissible_multicomp :
    ∃ (w : Fin 2 → ℝ) (jac : Fin 2 → Fin 2 → ℝ)
      (metricXi metricEta : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (JEdge : QuadEdge → Fin 2 → ℝ) (nEdge : QuadEdge → Fin 2 → Fin 2 → ℝ)
      (U Unext : Fin 2 → Fin 2 → Fin 6 → ℝ) (uPlus : QuadEdge → Fin 2 → Fin 6 → ℝ)
      (uStar : Fin 6 → ℝ) (wJacPlus : QuadEdge → Fin 2 → ℝ)
      (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ) (dt : ℝ),
      0 < dt ∧ (∀ i : Fin 2, 0 < w i) ∧ (∀ i j : Fin 2, 0 < jac i j) ∧
      (∀ e : QuadEdge, ∀ k : Fin 2, 0 ≤ JEdge e k) ∧
      (∀ e : QuadEdge, ∀ k : Fin 2, 0 < wJacPlus e k) ∧
      (∀ k l : Fin 2, w k * gllDiffMatrix 1 k l + w l * gllDiffMatrix 1 l k =
        (if k = Fin.last 1 ∧ l = Fin.last 1 then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0)) ∧
      EdgeMetricLink metricXi metricEta JEdge nEdge ∧
      (∀ i j : Fin 2, ∑ k : Fin 2,
        (gllDiffMatrix 1 i k • metricXi k j + gllDiffMatrix 1 j k • metricEta i k) = 0) ∧
      dgsemFullyDiscrete w jac hCP dCPMinus dCPPlus
        (fun a _ n => physFluxDot a n) dHLLCMinus
        metricXi metricEta JEdge nEdge dt U Unext uPlus ∧
      (∀ i j : Fin 2, U i j ∈ admissibleSet 2) ∧
      (∀ e : QuadEdge, ∀ k : Fin 2, uPlus e k ∈ admissibleSet 2) ∧
      uStar ∈ admissibleSet 2 ∧
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      (∀ e : QuadEdge, ∀ k : Fin 2,
        rusanovMidState lamStar uStar (edgeState 1 U e k) (nEdge e k) ∈ admissibleSet 2) ∧
      (∀ e : QuadEdge, ∀ k : Fin 2,
        hllcStarStateLeft (edgeState 1 U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState 1 U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState 1 U e k) (uPlus e k) (nEdge e k)) ∈
          admissibleSet 2) ∧
      (∀ e : QuadEdge, ∀ k : Fin 2,
        hllcStarStateRight (edgeState 1 U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState 1 U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState 1 U e k) (uPlus e k) (nEdge e k)) ∈
          admissibleSet 2) ∧
      dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt ∧
      dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt ∧
      ¬ Admissible (cellAverage w jac Unext) := by
  let w : Fin 2 → ℝ := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 1
  let jac : Fin 2 → Fin 2 → ℝ := fun _ _ => (1 / 4 : ℝ)
  let metricXi : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]
  let metricEta : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]
  let JEdge : QuadEdge → Fin 2 → ℝ := fun _ _ => (1 / 2 : ℝ)
  let nEdge : QuadEdge → Fin 2 → Fin 2 → ℝ := fun e _ => match e with
    | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]
  let uL : Fin 6 → ℝ := mkState 1 ![10, 0] (209 / 4 : ℝ) 18 38
  let uC : Fin 6 → ℝ := mkState 1 ![10, 0] (401 / 8 : ℝ) 1 0
  let U : Fin 2 → Fin 2 → Fin 6 → ℝ := fun _ _ => uC
  let uPlus : QuadEdge → Fin 2 → Fin 6 → ℝ := fun e _ => if e = .xiNeg then uL else uC
  let dt : ℝ := 1 / 84
  let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
    fun a _ n => physFluxDot a n
  let Unext := dgsemEulerUpdate w jac hCP dCPMinus dCPPlus hBnd dHLLCMinus
    metricXi metricEta JEdge nEdge dt U uPlus
  let wJacPlus : QuadEdge → Fin 2 → ℝ := fun _ _ => (1 / 8 : ℝ)
  let lamStar : ℝ := 21 / 2
  let lamStarPlus : QuadEdge → ℝ := fun _ => (21 / 2 : ℝ)
  obtain ⟨hw0, hw1⟩ := gllRefWeights_one_eq_pair
  have hwPos : ∀ i : Fin 2, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 1)
  have hSBP := gllSBP (by omega : 1 ≤ 1)
  have hLink : EdgeMetricLink metricXi metricEta JEdge nEdge := by
    rw [EdgeMetricLink_iff]; refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
      ext dir <;> fin_cases dir <;> simp [metricXi, metricEta, JEdge, nEdge]
  have hMet20 : ∀ i j : Fin 2, ∑ k : Fin 2,
      (gllDiffMatrix 1 i k • metricXi k j + gllDiffMatrix 1 j k • metricEta i k) = 0 :=
    fun i j => by rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul,
      zero_add, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  have huL : Admissible uL := admissible_iff.2 ⟨by simp [uL],
    by simp [uL, pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_two]
       norm_num,
    by simp [uL], by simp [uL]⟩
  have huC : Admissible uC := admissible_iff.2 ⟨by simp [uC],
    by simp [uC, pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_two]
       norm_num,
    by simp [uC], by simp [uC]⟩
  have hρL : density uL = 1 := by simp [uL]
  have hρC : density uC = 1 := by simp [uC]
  have hvL : velocity uL = ![10, 0] := by
    ext i; fin_cases i <;> simp [uL, velocity_def]
  have hvC : velocity uC = ![10, 0] := by
    ext i; fin_cases i <;> simp [uC, velocity_def]
  have hpL : pressure uL = -143 / 72 := by
    simp [pressure_def, internalEnergyDensity_def, uL, Fin.sum_univ_two]; norm_num
  have hpC : pressure uC = 1 / 8 := by
    simp [pressure_def, internalEnergyDensity_def, uC, Fin.sum_univ_two]; norm_num
  have hgL : gamma uL = 19 / 18 := by simp [gamma_def, gammaOfGamma_def, uL]; norm_num
  have hgC : gamma uC = 2 := by simp [gamma_def, gammaOfGamma_def, uC]; norm_num
  have hpInfL : pInf uL = 2 := by simp [pInf_def, pInfOfParams_def, uL]; norm_num
  have hpInfC : pInf uC = 0 := by simp [pInf_def, pInfOfParams_def, uC]
  have hcC : soundSpeed uC = 1 / 2 := by
    rw [soundSpeed_eq_sqrt_pressure huC.gammaParam_ne_zero huC.gammaParam_add_one_pos.ne',
      hgC, hpC, hpInfC, hρC,
      show (2 : ℝ) * (1 / 8 + 0) / 1 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcCL_L : hllcSoundSpeedLeft uC uL = 1 / 2 := by
    rw [hllcSoundSpeedLeft_def, hllcGammaMax_def, hgC, hgL,
      show max (2 : ℝ) (19 / 18) = 2 by norm_num, hpC, hpInfC, hρC,
      show (2 : ℝ) * (1 / 8 + 0) / 1 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcCL_R : hllcSoundSpeedRight uC uL = 1 / 6 := by
    rw [hllcSoundSpeedRight_def, hllcGammaMax_def, hgC, hgL,
      show max (2 : ℝ) (19 / 18) = 2 by norm_num, hpL, hpInfL, hρL,
      show (2 : ℝ) * (-143 / 72 + 2) / 1 = (1 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcCC : hllcSoundSpeedLeft uC uC = 1 / 2 ∧ hllcSoundSpeedRight uC uC = 1 / 2 := by
    have hsq : Real.sqrt (max (2 : ℝ) 2 * (1 / 8 + 0) / 1) = 1 / 2 := by
      rw [max_self, show (2 : ℝ) * (1 / 8 + 0) / 1 = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact ⟨by rw [hllcSoundSpeedLeft_def, hllcGammaMax_def, hgC, hpC, hpInfC, hρC, hsq],
      by rw [hllcSoundSpeedRight_def, hllcGammaMax_def, hgC, hpC, hpInfC, hρC, hsq]⟩
  have huCNeg : normalVel uC ![-1, 0] = -10 := by
    simp [normalVel_def, hvC, dotProduct, Fin.sum_univ_two]
  have huLNeg : normalVel uL ![-1, 0] = -10 := by
    simp [normalVel_def, hvL, dotProduct, Fin.sum_univ_two]
  have huCPos : normalVel uC ![1, 0] = 10 := by
    simp [normalVel_def, hvC, dotProduct, Fin.sum_univ_two]
  have huCEta : ∀ dir : ℝ, normalVel uC ![0, dir] = 0 := fun dir => by
    simp [normalVel_def, hvC, dotProduct, Fin.sum_univ_two]
  have hsL_Neg : hllcWaveSpeedLeft uC uL ![-1, 0] = -21 / 2 := by
    rw [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def]; dsimp only
    rw [hllcGammaMax_def, hgC, hgL, hcCL_L, hcCL_R, huCNeg, huLNeg, hpC, hpL, hρC, hρL]
    split_ifs <;> norm_num at *
  have hsR_Neg : hllcWaveSpeedRight uC uL ![-1, 0] = -7 / 2 := by
    rw [hllcWaveSpeedRight_def, hllcTildeSpeeds_def]; dsimp only
    rw [hllcGammaMax_def, hgC, hgL, hcCL_L, hcCL_R, huCNeg, huLNeg, hpC, hpL, hρC, hρL]
    split_ifs <;> norm_num at *
  have hsStar_Neg : hllcStarSpeed uC uL ![-1, 0]
      (hllcWaveSpeedLeft uC uL ![-1, 0]) (hllcWaveSpeedRight uC uL ![-1, 0]) = -611 / 63 := by
    rw [hllcStarSpeed_def, hllcMassFluxLeft_def, hllcMassFluxRight_def, hsL_Neg, hsR_Neg,
      huCNeg, huLNeg, hpC, hpL, hρC, hρL]
    norm_num
  have hsL_Pos : hllcWaveSpeedLeft uC uC ![1, 0] = 19 / 2 := by
    rw [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def]; dsimp only
    rw [hcCC.1, huCPos]; norm_num
  have hsR_Pos : hllcWaveSpeedRight uC uC ![1, 0] = 21 / 2 := by
    rw [hllcWaveSpeedRight_def, hllcTildeSpeeds_def]; dsimp only
    rw [hcCC.2, huCPos]; norm_num
  have hsStar_Pos : hllcStarSpeed uC uC ![1, 0]
      (hllcWaveSpeedLeft uC uC ![1, 0]) (hllcWaveSpeedRight uC uC ![1, 0]) = 10 := by
    rw [hllcStarSpeed_def, hllcMassFluxLeft_def, hllcMassFluxRight_def, hsL_Pos, hsR_Pos,
      huCPos, hρC]
    norm_num
  have hsEta : ∀ dir : ℝ, hllcWaveSpeedLeft uC uC ![0, dir] = -1 / 2 ∧
      hllcWaveSpeedRight uC uC ![0, dir] = 1 / 2 ∧
      hllcStarSpeed uC uC ![0, dir] (hllcWaveSpeedLeft uC uC ![0, dir])
        (hllcWaveSpeedRight uC uC ![0, dir]) = 0 := by
    intro dir
    have hL : hllcWaveSpeedLeft uC uC ![0, dir] = -1 / 2 := by
      rw [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def]; dsimp only
      rw [hcCC.1, huCEta]; norm_num
    have hR : hllcWaveSpeedRight uC uC ![0, dir] = 1 / 2 := by
      rw [hllcWaveSpeedRight_def, hllcTildeSpeeds_def]; dsimp only
      rw [hcCC.2, huCEta]; norm_num
    refine ⟨hL, hR, ?_⟩
    rw [hllcStarSpeed_def, hllcMassFluxLeft_def, hllcMassFluxRight_def, hL, hR, huCEta, hρC]
    norm_num
  have hDisc : dgsemFullyDiscrete w jac hCP dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge dt U Unext uPlus :=
    (dgsemFullyDiscrete_iff_eq_eulerUpdate (fun i j => (mul_pos (mul_pos (hwPos i) (hwPos j))
      (by norm_num : (0 : ℝ) < jac i j)).ne') hCP dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge (by norm_num : dt ≠ 0) U Unext uPlus).mpr rfl
  have hPseudo : IsPseudoEquilibrium w JEdge nEdge U uC lamStar := by
    rw [IsPseudoEquilibrium_def]
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [edgeState_apply, U, rusanovFlux_self]
      exact sum_edge_physFluxDot_const_eq_zero w hSBP metricXi metricEta JEdge nEdge hLink hMet20 uC
    · intro e k
      have hWaves : ∀ n : Fin 2 → ℝ, n = ![-1, 0] ∨ n = ![1, 0] ∨ n = ![0, -1] ∨ n = ![0, 1] →
          |minWaveSpeed uC n| ≤ lamStar ∧ |maxWaveSpeed uC n| ≤ lamStar := by
        intro n hn
        rw [minWaveSpeed_def, maxWaveSpeed_def, ← normalVel_def, hcC]
        rcases hn with rfl | rfl | rfl | rfl
        · rw [huCNeg]; norm_num [lamStar]
        · rw [huCPos]; norm_num [lamStar]
        · rw [huCEta]; norm_num [lamStar]
        · rw [huCEta]; norm_num [lamStar]
      have hn : nEdge e k = ![-1, 0] ∨ nEdge e k = ![1, 0] ∨
          nEdge e k = ![0, -1] ∨ nEdge e k = ![0, 1] := by
        cases e <;> simp [nEdge]
      obtain ⟨h1, h2⟩ := hWaves (nEdge e k) hn
      simpa only [edgeState_apply, U] using ⟨h1, h2, h1, h2⟩
  have hMid : ∀ e k,
      rusanovMidState lamStar uC (edgeState 1 U e k) (nEdge e k) ∈ admissibleSet 2 := by
    intro e k
    have heq : rusanovMidState lamStar uC (edgeState 1 U e k) (nEdge e k) = uC := by
      ext c
      simp only [rusanovMidState_apply, edgeState_apply, U, sub_self, smul_zero, sub_zero,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mem_admissibleSet_iff.mpr huC
  have hnUnit : ∀ e k, nEdge e k ⬝ᵥ nEdge e k = 1 := fun e k => by
    cases e <;> simp [nEdge, dotProduct, Fin.sum_univ_two]
  have huPlusAdm : ∀ e k, uPlus e k ∈ admissibleSet 2 := fun e k => by
    dsimp only [uPlus]; split_ifs
    · exact mem_admissibleSet_iff.mpr huL
    · exact mem_admissibleSet_iff.mpr huC
  have hwAll : ∀ a : Fin 2, w a = 1 := fun a => by fin_cases a <;> assumption
  have hCFL_A : dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt := by
    rw [dgsemCFL_A_def]
    intro e k
    simp only [edgeState_apply, U]
    have hwJac : boundaryNodeWeight w (edgeNode 1 e k).1 (edgeNode 1 e k).2 *
        jac (edgeNode 1 e k).1 (edgeNode 1 e k).2 = 1 / 8 := by
      rw [boundaryNodeWeight_apply]
      have hCorner : ((edgeNode 1 e k).1 = 0 ∨ (edgeNode 1 e k).1 = Fin.last 1) ∧
          ((edgeNode 1 e k).2 = 0 ∨ (edgeNode 1 e k).2 = Fin.last 1) := by
        cases e <;> fin_cases k <;>
          simp [edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg, edgeNode_etaPos]
      rw [ite_eq_left_iff.mpr (fun h => absurd hCorner h), hwAll, hwAll]
      norm_num [jac]
    have hLam : max |hllcWaveSpeedLeft uC (uPlus e k) (nEdge e k)|
        |hllcWaveSpeedRight uC (uPlus e k) (nEdge e k)| ≤ 21 / 2 := by
      cases e <;> simp only [uPlus, nEdge]
      · simp only [↓reduceIte]; rw [hsL_Neg, hsR_Neg]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [hsL_Pos, hsR_Pos]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [(hsEta (-1)).1, (hsEta (-1)).2.1]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [(hsEta 1).1, (hsEta 1).2.1]; norm_num
    have hMax : max (max |hllcWaveSpeedLeft uC (uPlus e k) (nEdge e k)|
        |hllcWaveSpeedRight uC (uPlus e k) (nEdge e k)|) (max lamStar (lamStarPlus e)) =
          21 / 2 := by
      have hR : max lamStar (lamStarPlus e) = 21 / 2 := by norm_num [lamStar, lamStarPlus]
      rw [hR, max_eq_right hLam]
    rw [hwJac, hwAll k, hMax]
    norm_num [wJacPlus, JEdge, dt]
  have hCFL_B : dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt := by
    rw [dgsemCFL_B_def]
    intro i j
    have hVolXi : ∀ k : Fin 2, velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j = 5 := fun k => by
      dsimp only [U]
      rw [normalAvgXi_apply, hvC, dotProduct]
      simp [metricXi, Fin.sum_univ_two]; norm_num
    have hVolEta : ∀ k : Fin 2, velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k = 0 := fun k => by
      dsimp only [U]
      rw [normalAvgEta_apply, hvC, dotProduct]
      simp [metricEta, Fin.sum_univ_two]
    have hCol : ∑ k : Fin 2, w k * gllDiffMatrix 1 k i =
        (if i = Fin.last 1 then 1 else 0) - (if i = 0 then 1 else 0) := by
      have h1 : ∀ k : Fin 2, w k * gllDiffMatrix 1 k i =
          ((if k = Fin.last 1 ∧ i = Fin.last 1 then 1 else 0) -
            (if k = 0 ∧ i = 0 then 1 else 0)) - w i * gllDiffMatrix 1 i k :=
        fun k => by linarith [hSBP k i]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gllDiffMatrix_row, mul_zero,
        sub_zero]
      fin_cases i <;> simp
    have hBndMin : ∀ e k, min (hllcStarSpeed (edgeState 1 U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState 1 U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState 1 U e k) (uPlus e k) (nEdge e k))) 0 =
        if e = .xiNeg then (-611 / 63 : ℝ) else 0 := by
      intro e k
      rw [edgeState_apply]; dsimp only [U]
      cases e <;> simp only [uPlus, nEdge]
      · simp only [↓reduceIte]; rw [hsStar_Neg]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [hsStar_Pos]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [(hsEta (-1)).2.2]; norm_num
      · simp only [reduceCtorEq, ↓reduceIte]; rw [(hsEta 1).2.2]; norm_num
    simp_rw [hVolXi, hVolEta, mul_zero, add_zero, hBndMin]
    have hMass : w i * w j * jac i j = 1 / 4 := by
      rw [hwAll i, hwAll j]; norm_num [jac]
    rw [hMass]
    have hSumSplit : (∑ k : Fin 2, w k * (w j * gllDiffMatrix 1 k i * 5 -
        ∑ e : QuadEdge, phiEdge 1 e i j k * JEdge e k *
          if e = .xiNeg then (-611 / 63 : ℝ) else 0)) =
        5 * w j * (∑ k : Fin 2, w k * gllDiffMatrix 1 k i) -
        ∑ e : QuadEdge, ∑ k : Fin 2, phiEdge 1 e i j k * w k * JEdge e k *
          (if e = .xiNeg then (-611 / 63 : ℝ) else 0) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun k _ => by ring
    have hBndVal : (∑ e : QuadEdge, ∑ k : Fin 2, phiEdge 1 e i j k * w k * JEdge e k *
          (if e = .xiNeg then (-611 / 63 : ℝ) else 0)) =
        if i = 0 then (-611 / 126 : ℝ) else 0 := by
      rw [sum_quadEdge]
      simp only [reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hwAll]
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [phiEdge_apply, edgeNode_xiNeg, JEdge] <;> norm_num
    have hColVal : (if i = Fin.last 1 then (1 : ℝ) else 0) - (if i = 0 then 1 else 0) =
        if i = 0 then (-1 : ℝ) else 1 := by
      fin_cases i <;> simp
    rw [← Finset.sum_div, hSumSplit, hCol, hColVal, hBndVal, hwAll j]
    fin_cases i <;> norm_num [dt]
  refine ⟨w, jac, metricXi, metricEta, JEdge, nEdge, U, Unext, uPlus, uC, wJacPlus, lamStar,
    lamStarPlus, dt, by norm_num, hwPos, fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun _ _ => by norm_num, hSBP, hLink, hMet20, hDisc,
    fun _ _ => mem_admissibleSet_iff.mpr huC, huPlusAdm, mem_admissibleSet_iff.mpr huC, hPseudo,
    hMid,
    fun e k => by
      simpa only [edgeState_apply, U] using mem_admissibleSet_iff.mpr
        (hllcStarStateLeft_admissible huC ((mem_admissibleSet_iff).mp (huPlusAdm e k))
          (hnUnit e k)),
    fun e k => by
      simpa only [edgeState_apply, U] using mem_admissibleSet_iff.mpr
        (hllcStarStateRight_admissible huC ((mem_admissibleSet_iff).mp (huPlusAdm e k))
          (hnUnit e k)),
    hCFL_A, hCFL_B, ?_⟩
  have hVolEl : elementVolume w jac = 1 := by
    rw [elementVolume_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [w, jac]
    rw [hw0, hw1]; norm_num
  have hAvgU : cellAverage w jac U = uC := cellAverage_const (by rw [hVolEl]; norm_num) uC
  have hdNeg : dHLLCMinus uC uL ![-1, 0] = physFluxDot uC ![1, 0] - physFluxDot uL ![1, 0] +
      (611 / 63 : ℝ) • ((gammaParam uC - gammaParam uL) • eGamma 2 +
        (piParam uC - piParam uL) • ePi 2) := by
    rw [dHLLCMinus_def, dHLLCMinusOfSpeeds_def]; dsimp only
    rw [hsStar_Neg, hsL_Neg, hsR_Neg]
    simp only [show ¬((0 : ℝ) < -21 / 2) by norm_num, show ¬((0 : ℝ) < -611 / 63) by norm_num,
      show ¬((0 : ℝ) < -7 / 2) by norm_num, ↓reduceIte]
    have hNegFlux : ∀ u : Fin 6 → ℝ, physFluxDot u ![-1, 0] = -physFluxDot u ![1, 0] := fun u => by
      rw [physFluxDot_def, physFluxDot_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, zero_smul,
        add_zero]
    rw [hNegFlux uL, hNegFlux uC]
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hConsVol : ConsistentFluctuations (admissibleSet 2) hCP dCPMinus dCPPlus := fun u hu n =>
    ⟨isConsistentFlux_hCP 2 n u hu, dCPMinus_self u n, dCPPlus_self u n⟩
  have hConsBnd : ConsistentFluctuations (admissibleSet 2) hBnd dHLLCMinus dHLLCPlus :=
    fun u hu n => ⟨rfl, dHLLC_consistent (mem_admissibleSet_iff.mp hu) n⟩
  have hRes : ∀ i j : Fin 2, dgsemSpatialResidual w hCP dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge U uPlus i j =
      ∑ e : QuadEdge, ∑ k : Fin 2, (phiEdge 1 e i j k * w k * JEdge e k) •
        dHLLCMinus uC (uPlus e k) (nEdge e k) := by
    intro i j
    have hFree := thm_dgsem_freestream_preservation w hCP dCPMinus dCPPlus hBnd dHLLCMinus
      dHLLCPlus metricXi metricEta JEdge nEdge hMet20 hConsVol hConsBnd
      (mem_admissibleSet_iff.mpr huC) i j
    rw [dgsemSpatialResidual_def] at hFree ⊢
    have hBnd0 : (∑ e : QuadEdge, ∑ k : Fin 2, (phiEdge 1 e i j k * w k * JEdge e k) •
        fluctMinus hBnd dHLLCMinus uC uC (nEdge e k)) = 0 :=
      Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ => by
        rw [fluctMinus_def, sub_self, zero_add, (dHLLC_consistent huC (nEdge e k)).1, smul_zero]
    rw [hBnd0, add_zero] at hFree
    dsimp only [U] at hFree ⊢
    rw [hFree, zero_add]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fluctMinus_def, sub_self, zero_add]
  have hAvgEq : cellAverage w jac Unext =
      uC - (1 / 84 : ℝ) • (physFluxDot uC ![1, 0] - physFluxDot uL ![1, 0] +
        (611 / 63 : ℝ) • ((gammaParam uC - gammaParam uL) • eGamma 2 +
          (piParam uC - piParam uL) • ePi 2)) := by
    rw [cellAverage_apply]
    have hTerm : ∀ i j : Fin 2,
        (w i * w j * jac i j / elementVolume w jac) • Unext i j =
          (w i * w j * jac i j) • uC -
            dt • ∑ e : QuadEdge, ∑ k : Fin 2,
              phiEdge 1 e i j k • ((w k * JEdge e k) • dHLLCMinus uC (uPlus e k) (nEdge e k)) := by
      intro i j
      rw [hVolEl, div_one]
      dsimp only [Unext]
      rw [dgsemEulerUpdate_apply, hRes i j, smul_sub, smul_smul,
        mul_div_cancel₀ _ (mul_pos (mul_pos (hwPos i) (hwPos j))
          (by norm_num : (0 : ℝ) < jac i j)).ne']
      dsimp only [U]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_assoc]
    simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    have hW1 : ∑ i : Fin 2, ∑ j : Fin 2, w i * w j * jac i j = 1 := by
      rw [← elementVolume_apply, hVolEl]
    rw [hW1, one_smul]
    have hSwap : (∑ i : Fin 2, ∑ j : Fin 2, ∑ e : QuadEdge, ∑ k : Fin 2,
          phiEdge 1 e i j k • ((w k * JEdge e k) • dHLLCMinus uC (uPlus e k) (nEdge e k))) =
        ∑ e : QuadEdge, ∑ k : Fin 2, (w k * JEdge e k) • dHLLCMinus uC (uPlus e k) (nEdge e k) :=
      sum_phiEdge_smul (fun e k => (w k * JEdge e k) • dHLLCMinus uC (uPlus e k) (nEdge e k))
    rw [hSwap, sum_quadEdge]
    have hZeroE : ∀ e : QuadEdge, e ≠ .xiNeg →
        (∑ k : Fin 2, (w k * JEdge e k) • dHLLCMinus uC (uPlus e k) (nEdge e k)) = 0 := by
      intro e he
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [uPlus]
      simp only [he, ↓reduceIte, (dHLLC_consistent huC (nEdge e k)).1, smul_zero]
    rw [hZeroE .xiPos (by decide), hZeroE .etaNeg (by decide), hZeroE .etaPos (by decide),
      add_zero, add_zero, add_zero, Fin.sum_univ_two]
    dsimp only [uPlus, nEdge, JEdge, w]
    simp only [↓reduceIte, hw0, hw1]
    rw [← add_smul]
    norm_num [hdNeg, dt]
  intro hadm
  have hlt := hadm.pInf_lt_internalEnergyDensity
  rw [hAvgEq, physFluxDot_apply huL.density_ne_zero, physFluxDot_apply huC.density_ne_zero,
    pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_two] at hlt
  simp only [density_sub, density_smul, density_add, density_mkState, density_eGamma,
    density_ePi, momentum_sub, momentum_smul, momentum_add, momentum_mkState, momentum_eGamma,
    momentum_ePi, totalEnergy_sub, totalEnergy_smul, totalEnergy_add, totalEnergy_mkState,
    totalEnergy_eGamma, totalEnergy_ePi, gammaParam_sub, gammaParam_smul, gammaParam_add,
    gammaParam_mkState, gammaParam_eGamma, gammaParam_ePi, piParam_sub, piParam_smul,
    piParam_add, piParam_mkState, piParam_eGamma, piParam_ePi, uL, uC, hvL, hvC, hpL, hpC,
    dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  norm_num at hlt

/-! ### Section 3 & 6.2 Joint Non-Vacuity Witnesses (`P = 2`, `d = 2`) -/

/-- Rusanov-dissipated entropy-conservative interface flux
`hEC Cv uL uR n - (λ / 2) • (uR - uL)`. -/
def rusanovECFlux {d : ℕ} (Cv lam : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  hEC Cv uL uR n - (lam / 2) • (uR - uL)

lemma rusanovECFlux_def {d : ℕ} (Cv lam : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovECFlux Cv lam uL uR n = hEC Cv uL uR n - (lam / 2) • (uR - uL) := by rfl

@[simp]
lemma rusanovECFlux_self {d : ℕ} (Cv lam : ℝ) (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovECFlux Cv lam u u n = hEC Cv u u n := by
  simp [rusanovECFlux_def]

private lemma entropyVars_mono_purePhase {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huR : uR ∈ purePhaseSet d Γ₀ pi₀) :
    0 ≤ (entropyVars Cv uR - entropyVars Cv uL) ⬝ᵥ (uR - uL) := by
  have hSub : ∀ a b : Fin (d + 4) → ℝ,
      a ∈ purePhaseSet d Γ₀ pi₀ → b ∈ purePhaseSet d Γ₀ pi₀ →
      entropyVars Cv a ⬝ᵥ (b - a) ≤ entropy Cv b - entropy Cv a := by
    intro a b ha hb
    obtain ⟨haAdm, hΓa, hPia⟩ := (mem_purePhaseSet_iff).mp ha
    obtain ⟨_, hΓb, hPib⟩ := (mem_purePhaseSet_iff).mp hb
    have hd := hasDerivAt_entropy_purePhase_dir (dU := b - a) hCv haAdm
      (by rw [gammaParam_sub, hΓb, hΓa, sub_self])
      (by rw [piParam_sub, hPib, hPia, sub_self])
    have htend : Tendsto (fun n : ℕ => slope (fun t : ℝ => entropy Cv (a + t • (b - a))) 0
        ((n : ℝ) + 2)⁻¹) atTop (𝓝 (entropyVars Cv a ⬝ᵥ (b - a))) := by
      have hInv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        · filter_upwards with n
          exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))
      exact (hasDerivAt_iff_tendsto_slope.mp hd).comp hInv
    refine le_of_tendsto htend ?_
    filter_upwards with n
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hEq : a + t • (b - a) = (1 - t) • a + t • b := by
      ext c; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hConv := (convexOn_entropy_purePhase hCv hΓ hPi).2 ha hb
      (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul] at hConv
    rw [slope_def_field, sub_zero, zero_smul, add_zero, hEq, div_le_iff₀ ht0]
    linarith
  have h1 := hSub uL uR huL huR
  have h2 := hSub uR uL huR huL
  have hSwap : entropyVars Cv uR ⬝ᵥ (uL - uR) = -(entropyVars Cv uR ⬝ᵥ (uR - uL)) := by
    rw [← neg_sub uR uL, dotProduct_neg]
  rw [sub_dotProduct]
  linarith

/-- On any pure-phase manifold (`0 < Cv, 0 < Γ₀, 0 ≤ Π₀`), `rusanovECFlux Cv lam` (`0 ≤ lam`)
together with `(dECMinus, dECPlus)` is entropy stable in the sense of eq. (34). -/
theorem entropyStableFluct_rusanovEC {d : ℕ} {Cv Γ₀ pi₀ lam : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) (hlam : 0 ≤ lam) :
    EntropyStableFluct {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
      (entropyFluxVec Cv) (entropyVars Cv) (rusanovECFlux Cv lam) dECMinus dECPlus := by
  intro uM huM uP huP n
  have huMP : uM ∈ purePhaseSet d Γ₀ pi₀ :=
    mem_purePhaseSet_iff.mpr ⟨mem_admissibleSet_iff.mp huM.1, huM.2.1, huM.2.2⟩
  have huPP : uP ∈ purePhaseSet d Γ₀ pi₀ :=
    mem_purePhaseSet_iff.mpr ⟨mem_admissibleSet_iff.mp huP.1, huP.2.1, huP.2.2⟩
  have hEC_eq := prop_EC_fluctuation_flux hCv ((mem_purePhaseSet_iff).mp huMP).1
    ((mem_purePhaseSet_iff).mp huPP).1
    (((mem_purePhaseSet_iff).mp huMP).2.1.trans ((mem_purePhaseSet_iff).mp huPP).2.1.symm)
    (((mem_purePhaseSet_iff).mp huMP).2.2.trans ((mem_purePhaseSet_iff).mp huPP).2.2.symm) n
  have hMin : fluctMinus (rusanovECFlux Cv lam) dECMinus uM uP n =
      fluctMinus (hEC Cv) dECMinus uM uP n - (lam / 2) • (uP - uM) := by
    rw [fluctMinus_def, fluctMinus_def, rusanovECFlux_def]; abel
  have hPls : fluctPlus (rusanovECFlux Cv lam) dECPlus uM uP n =
      fluctPlus (hEC Cv) dECPlus uM uP n + (lam / 2) • (uP - uM) := by
    rw [fluctPlus_def, fluctPlus_def, rusanovECFlux_def]; abel
  rw [hMin, hPls, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hMono := mul_nonneg (div_nonneg hlam (by norm_num : (0 : ℝ) ≤ 2))
    (entropyVars_mono_purePhase hCv hΓ hPi huMP huPP)
  rw [sub_dotProduct] at hMono
  linarith

/-- Constant Jacobian `1/4` on the unit square mapped from `[-1, 1]^2` for `P = 2`. -/
def sqJac2 : Fin 3 → Fin 3 → ℝ := fun _ _ => (1 / 4 : ℝ)

lemma sqJac2_def : sqJac2 = fun _ _ => (1 / 4 : ℝ) := by rfl

/-- Constant contravariant `ξ`-metric vector `(1/2, 0)` on the unit square for `P = 2`. -/
def sqMetXi2 : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]

lemma sqMetXi2_def : sqMetXi2 = fun _ _ => ![(1 / 2 : ℝ), 0] := by rfl

/-- Constant contravariant `η`-metric vector `(0, 1/2)` on the unit square for `P = 2`. -/
def sqMetEta2 : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]

lemma sqMetEta2_def : sqMetEta2 = fun _ _ => ![0, (1 / 2 : ℝ)] := by rfl

/-- Constant edge Jacobian `1/2` on the unit square for `P = 2`. -/
def sqJEdge2 : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)

lemma sqJEdge2_def : sqJEdge2 = fun _ _ => (1 / 2 : ℝ) := by rfl

/-- Outward unit normal vectors on the four edges of the unit square for `P = 2`. -/
def sqNEdge2 : QuadEdge → Fin 3 → Fin 2 → ℝ := fun e _ => match e with
  | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]

lemma sqNEdge2_def : sqNEdge2 = fun e _ => match e with
  | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1] := by rfl

private lemma sqLink2 : EdgeMetricLink sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 := by
  rw [EdgeMetricLink_iff]; refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
    ext dir <;> fin_cases dir <;> simp [sqMetXi2, sqMetEta2, sqJEdge2, sqNEdge2]

private lemma sqMet20_2 (i j : Fin 3) :
    ∑ k : Fin 3, (gllDiffMatrix 2 i k • sqMetXi2 k j + gllDiffMatrix 2 j k • sqMetEta2 i k) =
      0 := by
  dsimp only [sqMetXi2, sqMetEta2]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, zero_add,
    ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]

/-- Smooth non-constant admissible state sampled at the `P = 2` GLL node `i` with velocity
`(1, 2)` and stiffened-gas parameters `(Γ, piVal)`. -/
def gllSmoothState2 (i : Fin 3) (Γ piVal : ℝ) : Fin 6 → ℝ :=
  mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 Γ piVal

lemma gllSmoothState2_def (i : Fin 3) (Γ piVal : ℝ) :
    gllSmoothState2 i Γ piVal =
      mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 Γ piVal := by rfl

private lemma gllSmoothState2_admissible (i : Fin 3) {Γ piVal : ℝ} (hΓ : 1 ≤ Γ)
    (hPi0 : 0 ≤ piVal) (hPi2 : piVal ≤ 2) :
    Admissible (gllSmoothState2 i Γ piVal) := by
  have hMem := gllRefNodes_mem_Icc 2 i
  have hρ1 : 1 ≤ 2 + gllRefNodes 2 i := by linarith [hMem.1]
  have hρ3 : 2 + gllRefNodes 2 i ≤ 3 := by linarith [hMem.2]
  have hρPos : 0 < density (gllSmoothState2 i Γ piVal) := by
    simp [gllSmoothState2]; linarith
  have hInt : internalEnergyDensity (gllSmoothState2 i Γ piVal) =
      20 - (5 / 2 : ℝ) * (2 + gllRefNodes 2 i) := by
    rw [internalEnergyDensity_def, Fin.sum_univ_two]
    simp only [gllSmoothState2, density_mkState, momentum_mkState, totalEnergy_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [show (2 + gllRefNodes 2 i) ≠ 0 by linarith]; ring
  have hpInf : pInf (gllSmoothState2 i Γ piVal) = piVal / (Γ + 1) := by
    simp [gllSmoothState2, pInf_def, pInfOfParams_def]
  have hpInf1 : piVal / (Γ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine admissible_iff.mpr ⟨hρPos, ?_,
    by simp only [gllSmoothState2, gammaParam_mkState]; linarith,
    by simp only [gllSmoothState2, piParam_mkState]; exact hPi0⟩
  rw [hpInf, hInt]; linarith

private lemma gllSmoothState2_nonconst :
    gllSmoothState2 0 1 1 ≠ gllSmoothState2 2 1 1 := by
  intro h
  have hd := congrArg density h
  have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
  simp only [gllSmoothState2, density_mkState, gllRefNodes_zero, hLast] at hd
  norm_num at hd

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, GLL weights, nonzero velocity
`![1, 2]`, `Π = 1 > 0`) for `thm_dgsem_freestream_preservation`. -/
theorem witness_dgsem_freestream_preservation :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let u₀ : Fin 6 → ℝ := mkState 1 ![1, 2] 10 1 1
    let Ω : Set (Fin 6 → ℝ) := admissibleSet 2
    velocity u₀ ≠ 0 ∧ 0 < piParam u₀ ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • sqMetXi2 k j + gllDiffMatrix 2 j k • sqMetEta2 i k) = 0) ∧
    ConsistentFluctuations Ω hCP dCPMinus dCPPlus ∧
    ConsistentFluctuations Ω (fun a _ n => physFluxDot a n) dHLLCMinus dHLLCPlus ∧
    u₀ ∈ Ω ∧
    ∀ i j : Fin 3, dgsemSpatialResidual w hCP dCPMinus dCPPlus
      (fun a _ n => physFluxDot a n) dHLLCMinus sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2
      (fun _ _ => u₀) (fun _ _ => u₀) i j = 0 := by
  intro w u₀ Ω
  have hu₀ : Admissible u₀ := admissible_iff.mpr ⟨by simp [u₀],
    by simp [u₀, pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_two]; norm_num,
    by simp [u₀], by simp [u₀]⟩
  have hv₀ : velocity u₀ ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [u₀, velocity_def] at h0
  have hConsVol : ConsistentFluctuations Ω hCP dCPMinus dCPPlus := fun u hu n =>
    ⟨isConsistentFlux_hCP 2 n u hu, dCPMinus_self u n, dCPPlus_self u n⟩
  have hConsBnd : ConsistentFluctuations Ω (fun a _ n => physFluxDot a n) dHLLCMinus dHLLCPlus :=
    fun u hu n => ⟨rfl, dHLLC_consistent (mem_admissibleSet_iff.mp hu) n⟩
  exact ⟨hv₀, by simp [u₀], sqMet20_2, hConsVol, hConsBnd, mem_admissibleSet_iff.mpr hu₀,
    thm_dgsem_freestream_preservation w hCP dCPMinus dCPPlus (fun a _ n => physFluxDot a n)
      dHLLCMinus dHLLCPlus sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 sqMet20_2 hConsVol hConsBnd
      (mem_admissibleSet_iff.mpr hu₀)⟩

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, GLL weights/nodes/differentiation
matrix, nonzero velocity `![1, 2]`, `Π = 1 > 0`, non-constant state `gllSmoothState2`) for
`thm_dgsem_cell_averaged_scheme` with `(hCP, dCPMinus, dCPPlus)`. -/
theorem witness_dgsem_cell_averaged_scheme :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun a _ n => physFluxDot a n
    let U : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun _ i _ => gllSmoothState2 i 1 1
    let uPlus : ℝ → QuadEdge → Fin 3 → Fin 6 → ℝ := fun _ _ k => gllSmoothState2 k 1 1
    let dU : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun t i j =>
      -(w i * w j * sqJac2 i j)⁻¹ • dgsemSpatialResidual w hCP dCPMinus dCPPlus hBnd dHLLCMinus
        sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 (U t) (uPlus t) i j
    let Ω : Set (Fin 6 → ℝ) := admissibleSet 2
    U 0 0 0 ≠ U 0 2 0 ∧ velocity (U 0 0 0) ≠ 0 ∧ 0 < piParam (U 0 0 0) ∧
    (∀ k l : Fin 3, w k * gllDiffMatrix 2 k l + w l * gllDiffMatrix 2 l k =
      (if k = Fin.last 2 ∧ l = Fin.last 2 then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0)) ∧
    elementVolume w sqJac2 ≠ 0 ∧
    EdgeMetricLink sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • sqMetXi2 k j + gllDiffMatrix 2 j k • sqMetEta2 i k) = 0) ∧
    ConsistentFluctuations Ω hCP dCPMinus dCPPlus ∧
    StructuralMatrixCondition Ω dCPMinus dCPPlus nonconsSplitMinus nonconsSplitPlus ∧
    dgsemSemiDiscrete w sqJac2 hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U dU uPlus 0 ∧
    (∀ i j : Fin 3, U 0 i j ∈ Ω) ∧
    elementVolume w sqJac2 • cellAverage w sqJac2 (dU 0) +
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (w i * w j) •
        (gllDiffMatrix 2 i k •
            (nonconsMatrix (U 0 i j) (normalAvgXi sqMetXi2 i k j) *ᵥ U 0 k j) +
         gllDiffMatrix 2 j k •
            (nonconsMatrix (U 0 i j) (normalAvgEta sqMetEta2 i j k) *ᵥ U 0 i k)) +
      ∑ e : QuadEdge, ∑ k : Fin 3, (w k * sqJEdge2 e k) •
        (hBnd (edgeState 2 (U 0) e k) (uPlus 0 e k) (sqNEdge2 e k) +
          dHLLCMinus (edgeState 2 (U 0) e k) (uPlus 0 e k) (sqNEdge2 e k)) = 0 := by
  intro w hBnd U uPlus dU Ω
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hVolNe : elementVolume w sqJac2 ≠ 0 :=
    elementVolume_ne_zero hwPos (fun _ _ => by norm_num [sqJac2])
  have hConsVol : ConsistentFluctuations Ω hCP dCPMinus dCPPlus := fun u hu n =>
    ⟨isConsistentFlux_hCP 2 n u hu, dCPMinus_self u n, dCPPlus_self u n⟩
  have hStruct : StructuralMatrixCondition Ω dCPMinus dCPPlus
      nonconsSplitMinus nonconsSplitPlus := by
    refine ⟨fun uM uP n => ⟨dCPMinus_eq_split uM uP n, dCPPlus_eq_split uM uP n⟩,
      fun uM uP n => ?_, fun u _ n => ?_⟩
    · simpa only [← nonconsSplitSum_def] using nonconsSplitSum_add_swap uM uP n
    · simpa only [← nonconsSplitSum_def] using nonconsSplitSum_self u n
  have hSemi : dgsemSemiDiscrete w sqJac2 hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U dU uPlus 0 := by
    rw [dgsemSemiDiscrete_def]
    intro i j
    have hm : w i * w j * sqJac2 i j ≠ 0 :=
      (mul_pos (mul_pos (hwPos i) (hwPos j)) (by norm_num [sqJac2])).ne'
    dsimp only [dU]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hm, neg_smul, one_smul, neg_add_cancel]
  have hU : ∀ i j : Fin 3, U 0 i j ∈ Ω := fun i _ =>
    mem_admissibleSet_iff.mpr (gllSmoothState2_admissible i le_rfl zero_le_one (by norm_num))
  have hv0 : velocity (U 0 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have hρ : density (gllSmoothState2 0 1 1) ≠ 0 :=
      (gllSmoothState2_admissible 0 le_rfl zero_le_one (by norm_num)).density_ne_zero
    simp only [U, gllSmoothState2, velocity_def, momentum_mkState, density_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0
    norm_num at h0
  exact ⟨gllSmoothState2_nonconst, hv0, by simp [U, gllSmoothState2], hSBP, hVolNe, sqLink2,
    sqMet20_2, hConsVol, hStruct, hSemi, hU,
    thm_dgsem_cell_averaged_scheme (by omega : 1 ≤ 2) w sqJac2 hSBP hVolNe hCP dCPMinus dCPPlus
      hBnd dHLLCMinus nonconsSplitMinus nonconsSplitPlus sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2
      sqLink2 sqMet20_2 hConsVol hStruct U dU uPlus 0 hSemi hU⟩

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, GLL weights/nodes/differentiation
matrix, `Cv = 1`, `Γ₀ = 1`, `Π₀ = 1 > 0`, nonzero velocity, non-constant state) for
`thm_dgsem_entropy_inequality_purePhase` using the Rusanov-dissipated EC interface flux
`rusanovECFlux 1 1`. -/
theorem witness_dgsem_entropy_inequality_purePhase :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let hBnd := rusanovECFlux (d := 2) 1 1
    let U : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun _ i _ => gllSmoothState2 i 1 1
    let uPlus : ℝ → QuadEdge → Fin 3 → Fin 6 → ℝ := fun _ _ k => gllSmoothState2 k 1 1
    let dU : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun t i j =>
      -(w i * w j * sqJac2 i j)⁻¹ • dgsemSpatialResidual w (hEC 1) dECMinus dECPlus hBnd dECMinus
        sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 (U t) (uPlus t) i j
    U 0 0 0 ≠ U 0 2 0 ∧ velocity (U 0 0 0) ≠ 0 ∧ 0 < piParam (U 0 0 0) ∧
    (∀ k l : Fin 3, w k * gllDiffMatrix 2 k l + w l * gllDiffMatrix 2 l k =
      (if k = Fin.last 2 ∧ l = Fin.last 2 then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0)) ∧
    (∀ k : Fin 3, 0 ≤ w k) ∧ elementVolume w sqJac2 ≠ 0 ∧
    (∀ e : QuadEdge, ∀ k : Fin 3, 0 ≤ sqJEdge2 e k) ∧
    EdgeMetricLink sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • sqMetXi2 k j + gllDiffMatrix 2 j k • sqMetEta2 i k) = 0) ∧
    EntropyStableFluct {u ∈ admissibleSet 2 | gammaParam u = 1 ∧ piParam u = 1}
      (entropyFluxVec 1) (entropyVars 1) hBnd dECMinus dECPlus ∧
    dgsemSemiDiscrete w sqJac2 (hEC 1) dECMinus dECPlus hBnd dECMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U dU uPlus 0 ∧
    (∀ i j : Fin 3,
      Admissible (U 0 i j) ∧ gammaParam (U 0 i j) = 1 ∧ piParam (U 0 i j) = 1) ∧
    (∀ e : QuadEdge, ∀ k : Fin 3,
      Admissible (uPlus 0 e k) ∧ gammaParam (uPlus 0 e k) = 1 ∧ piParam (uPlus 0 e k) = 1) ∧
    elementVolume w sqJac2 *
        cellAverage w sqJac2 (fun i j => entropyVars 1 (U 0 i j) ⬝ᵥ dU 0 i j) +
      ∑ e : QuadEdge, ∑ k : Fin 3, w k * sqJEdge2 e k *
        entropyNumerFlux (entropyFluxVec 1) (entropyVars 1)
          (fluctMinus hBnd dECMinus) (fluctPlus hBnd dECPlus)
          (edgeState 2 (U 0) e k) (uPlus 0 e k) (sqNEdge2 e k) ≤ 0 := by
  intro w hBnd U uPlus dU
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hVolNe : elementVolume w sqJac2 ≠ 0 :=
    elementVolume_ne_zero hwPos (fun _ _ => by norm_num [sqJac2])
  have hES := entropyStableFluct_rusanovEC (d := 2) (Cv := 1) (Γ₀ := 1) (pi₀ := 1) (lam := 1)
    zero_lt_one zero_lt_one zero_le_one zero_le_one
  have hSemi : dgsemSemiDiscrete w sqJac2 (hEC 1) dECMinus dECPlus hBnd dECMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U dU uPlus 0 := by
    rw [dgsemSemiDiscrete_def]
    intro i j
    have hm : w i * w j * sqJac2 i j ≠ 0 :=
      (mul_pos (mul_pos (hwPos i) (hwPos j)) (by norm_num [sqJac2])).ne'
    dsimp only [dU]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hm, neg_smul, one_smul, neg_add_cancel]
  have hU : ∀ i j : Fin 3,
      Admissible (U 0 i j) ∧ gammaParam (U 0 i j) = 1 ∧ piParam (U 0 i j) = 1 := fun i _ =>
    ⟨gllSmoothState2_admissible i le_rfl zero_le_one (by norm_num),
      by simp [U, gllSmoothState2], by simp [U, gllSmoothState2]⟩
  have huPlus : ∀ e : QuadEdge, ∀ k : Fin 3,
      Admissible (uPlus 0 e k) ∧ gammaParam (uPlus 0 e k) = 1 ∧ piParam (uPlus 0 e k) = 1 :=
    fun _ k => ⟨gllSmoothState2_admissible k le_rfl zero_le_one (by norm_num),
      by simp [uPlus, gllSmoothState2], by simp [uPlus, gllSmoothState2]⟩
  have hv0 : velocity (U 0 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have hρ : density (gllSmoothState2 0 1 1) ≠ 0 := (hU 0 0).1.density_ne_zero
    simp only [U, gllSmoothState2, velocity_def, momentum_mkState, density_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0
    norm_num at h0
  exact ⟨gllSmoothState2_nonconst, hv0, by simp [U, gllSmoothState2], hSBP,
    fun k => (hwPos k).le, hVolNe, fun _ _ => by norm_num [sqJEdge2], sqLink2, sqMet20_2, hES,
    hSemi, hU, huPlus,
    thm_dgsem_entropy_inequality_purePhase (by omega : 1 ≤ 2) w sqJac2 hSBP
      (fun k => (hwPos k).le) hVolNe zero_lt_one hBnd dECMinus dECPlus sqMetXi2 sqMetEta2
      sqJEdge2 (fun _ _ => by norm_num [sqJEdge2]) sqNEdge2 sqLink2 sqMet20_2 hES U dU uPlus 0
      hSemi hU huPlus⟩

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, GLL weights/nodes/differentiation
matrix, nonzero velocity `![1, 2]`, `1 ≤ Γ ≤ 2`, `1 ≤ Π ≤ 2`, non-constant states) for
`dgsem_eos_bounds_of_nodal_and_edge_bounds`. -/
theorem witness_dgsem_eos_bounds :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun a _ n => physFluxDot a n
    let U : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i j =>
      gllSmoothState2 i ((3 + gllRefNodes 2 j) / 2) ((3 + gllRefNodes 2 j) / 2)
    let uPlus : QuadEdge → Fin 3 → Fin 6 → ℝ := fun e k =>
      if e = .xiNeg then gllSmoothState2 k 1 1 else gllSmoothState2 k 2 2
    let cflTerm : Fin 3 → Fin 3 → ℝ := fun i j => (∑ k : Fin 3,
      (w k * (w j * gllDiffMatrix 2 k i * (velocity (U k j) ⬝ᵥ normalAvgXi sqMetXi2 i k j) +
        w i * gllDiffMatrix 2 k j * (velocity (U i k) ⬝ᵥ normalAvgEta sqMetEta2 i j k) -
        ∑ e : QuadEdge, phiEdge 2 e i j k * sqJEdge2 e k *
          min (hllcStarSpeed (edgeState 2 U e k) (uPlus e k) (sqNEdge2 e k)
            (hllcWaveSpeedLeft (edgeState 2 U e k) (uPlus e k) (sqNEdge2 e k))
            (hllcWaveSpeedRight (edgeState 2 U e k) (uPlus e k) (sqNEdge2 e k))) 0)) /
      (w i * w j * sqJac2 i j))
    let cflMax : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
      (fun ij : Fin 3 × Fin 3 => cflTerm ij.1 ij.2))
    let dt : ℝ := cflMax⁻¹
    let Unext := dgsemEulerUpdate w sqJac2 hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 dt U uPlus
    U 0 0 ≠ U 2 2 ∧ velocity (U 0 0) ≠ 0 ∧ 0 < piParam (U 0 0) ∧ 0 < dt ∧
    (∀ i : Fin 3, 0 < w i) ∧ (∀ i j : Fin 3, 0 < sqJac2 i j) ∧
    (∀ e : QuadEdge, ∀ k : Fin 3, 0 ≤ sqJEdge2 e k) ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • sqMetXi2 k j + gllDiffMatrix 2 j k • sqMetEta2 i k) = 0) ∧
    (∀ i j : Fin 3, Admissible (U i j)) ∧ (∀ e : QuadEdge, ∀ k : Fin 3, Admissible (uPlus e k)) ∧
    dgsemCFL_B w sqJac2 sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U uPlus dt ∧
    dgsemFullyDiscrete w sqJac2 hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 dt U Unext uPlus ∧
    (1 ≤ gammaParam (cellAverage w sqJac2 Unext) ∧
      gammaParam (cellAverage w sqJac2 Unext) ≤ 2 ∧
      1 ≤ piParam (cellAverage w sqJac2 Unext) ∧
      piParam (cellAverage w sqJac2 Unext) ≤ 2) := by
  intro w hBnd U uPlus cflTerm cflMax dt Unext
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hcflPos : 0 < cflMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdt : 0 < dt := inv_pos.mpr hcflPos
  have hBndJ : ∀ j : Fin 3, 1 ≤ (3 + gllRefNodes 2 j) / 2 ∧ (3 + gllRefNodes 2 j) / 2 ≤ 2 :=
    fun j => ⟨by linarith [(gllRefNodes_mem_Icc 2 j).1], by linarith [(gllRefNodes_mem_Icc 2 j).2]⟩
  have hU : ∀ i j : Fin 3, Admissible (U i j) := fun i j =>
    gllSmoothState2_admissible i (hBndJ j).1 (by linarith [(hBndJ j).1]) (hBndJ j).2
  have huPlus : ∀ e : QuadEdge, ∀ k : Fin 3, Admissible (uPlus e k) := fun e k => by
    dsimp only [uPlus]; split_ifs
    · exact gllSmoothState2_admissible k le_rfl zero_le_one (by norm_num)
    · exact gllSmoothState2_admissible k (by norm_num) (by norm_num) le_rfl
  have hNodeBnd : ∀ i j : Fin 3, 1 ≤ gammaParam (U i j) ∧ gammaParam (U i j) ≤ 2 ∧
      1 ≤ piParam (U i j) ∧ piParam (U i j) ≤ 2 := fun i j => by
    simp only [U, gllSmoothState2, gammaParam_mkState, piParam_mkState]
    exact ⟨(hBndJ j).1, (hBndJ j).2, (hBndJ j).1, (hBndJ j).2⟩
  have hEdgeBnd : ∀ e : QuadEdge, ∀ k : Fin 3, 1 ≤ gammaParam (uPlus e k) ∧
      gammaParam (uPlus e k) ≤ 2 ∧ 1 ≤ piParam (uPlus e k) ∧ piParam (uPlus e k) ≤ 2 :=
    fun e k => by
      dsimp only [uPlus]; split_ifs <;>
        simp only [gllSmoothState2, gammaParam_mkState, piParam_mkState] <;> norm_num
  have hCFL : dgsemCFL_B w sqJac2 sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 U uPlus dt := by
    rw [dgsemCFL_B_def]
    intro i j
    change dt * cflTerm i j ≤ 1
    have hle : cflTerm i j ≤ cflMax :=
      le_trans (Finset.le_sup' (fun ij : Fin 3 × Fin 3 => cflTerm ij.1 ij.2)
        (Finset.mem_univ (i, j))) (le_max_right _ _)
    calc dt * cflTerm i j ≤ dt * cflMax := mul_le_mul_of_nonneg_left hle hdt.le
      _ = 1 := inv_mul_cancel₀ hcflPos.ne'
  have hDisc : dgsemFullyDiscrete w sqJac2 hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 dt U Unext uPlus :=
    (dgsemFullyDiscrete_iff_eq_eulerUpdate (fun i j => (mul_pos (mul_pos (hwPos i) (hwPos j))
      (by norm_num [sqJac2] : (0 : ℝ) < sqJac2 i j)).ne') hCP dCPMinus dCPPlus hBnd dHLLCMinus
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 hdt.ne' U Unext uPlus).mpr rfl
  have hNe : U 0 0 ≠ U 2 2 := fun h => by
    have hd := congrArg density h
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [U, gllSmoothState2, density_mkState, gllRefNodes_zero, hLast] at hd
    norm_num at hd
  have hv0 : velocity (U 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have hρ : density (U 0 0) ≠ 0 := (hU 0 0).density_ne_zero
    simp only [U, gllSmoothState2, velocity_def, momentum_mkState, density_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0
    norm_num at h0
  have hPi0 : 0 < piParam (U 0 0) := by
    simp only [U, gllSmoothState2, piParam_mkState]; linarith [(hBndJ 0).1]
  exact ⟨hNe, hv0, hPi0, hdt, hwPos, fun _ _ => by norm_num [sqJac2],
    fun _ _ => by norm_num [sqJEdge2], sqMet20_2, hU, huPlus, hCFL, hDisc,
    dgsem_eos_bounds_of_nodal_and_edge_bounds hwPos (fun _ _ => by norm_num [sqJac2])
      sqMetXi2 sqMetEta2 sqJEdge2 sqNEdge2 (fun _ _ => by norm_num [sqJEdge2]) sqMet20_2 hCP hBnd
      (fun _ _ _ => ⟨gammaParam_hCP _ _ _, piParam_hCP _ _ _⟩)
      (fun _ _ _ => ⟨gammaParam_physFluxDot _ _, piParam_physFluxDot _ _⟩)
      hdt U Unext uPlus hU huPlus hNodeBnd hEdgeBnd hCFL hDisc⟩

/-! ### Section 3.2 Joint Non-Vacuity Witness for Theorem 3.1 (i) (`P = 2`, `d = 2`) -/

private def curvTilde (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![p.1 + (1 / 8 : ℝ) * p.2 ^ 2, p.2]

private def curvMap (hStep : ℝ) (ξη : ℝ × ℝ) : Fin 2 → ℝ :=
  ![hStep * ξη.1 + hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2, hStep * ξη.2]

private lemma curvMap_eq_curvTilde_smul (hStep : ℝ) (ξη : ℝ × ℝ) :
    curvMap hStep ξη = curvTilde (hStep • ξη) := by
  ext i; rcases i with ⟨_ | _ | k, hk⟩
  · simp only [curvMap, curvTilde, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]; ring
  · rfl
  · omega

private lemma contDiff_curvTilde : ContDiff ℝ (⊤ : WithTop ℕ∞) curvTilde := by
  refine contDiff_pi.mpr fun i => ?_
  rcases i with ⟨_ | _ | k, hk⟩
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.1 + (1 / 8 : ℝ) * p.2 ^ 2)
    fun_prop
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.2)
    fun_prop
  · omega

private lemma contDiff_curvMap (hStep : ℝ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (curvMap hStep) := by
  have heq : curvMap hStep = curvTilde ∘ (hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    ext ξη i; exact congrFun (curvMap_eq_curvTilde_smul hStep ξη) i
  rw [heq]
  exact contDiff_curvTilde.comp (hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)).contDiff

private lemma fderiv_curvMap (hStep ξ η : ℝ) :
    fderiv ℝ (curvMap hStep) (ξ, η) =
      ContinuousLinearMap.pi
        ![hStep • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (hStep ^ 2 * (1 / 4 : ℝ) * η) • ContinuousLinearMap.snd ℝ ℝ ℝ,
          hStep • ContinuousLinearMap.snd ℝ ℝ ℝ] := by
  refine (hasFDerivAt_pi.mpr fun i => ?_).fderiv
  rcases i with ⟨_ | _ | k, hk⟩
  · have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).const_mul hStep
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).pow 2).const_mul
      (hStep ^ 2 * (1 / 8 : ℝ))
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl, Matrix.cons_val_zero]
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change hStep * p.1 + hStep ^ 2 * (1 / 8 : ℝ) * (2 * η ^ (2 - 1) * p.2) =
      hStep * p.1 + hStep ^ 2 * (1 / 4 : ℝ) * η * p.2
    ring
  · exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ξ, η))).const_mul hStep
  · omega

private lemma curvMap_jacDet (hStep ξ η : ℝ) :
    jacDet (curvMap hStep) (ξ, η) = hStep ^ 2 := by
  rw [jacDet_apply, fderiv_curvMap]; simp [ContinuousLinearMap.pi_apply]; ring

private lemma curvMap_covMetricXi (hStep ξ η : ℝ) :
    covMetricXi (curvMap hStep) (ξ, η) = ![hStep, -(hStep ^ 2 * (1 / 4 : ℝ) * η)] := by
  rw [covMetricXi_apply, fderiv_curvMap]
  ext i; fin_cases i <;> simp [ContinuousLinearMap.pi_apply]

private lemma curvMap_covMetricEta (hStep ξ η : ℝ) :
    covMetricEta (curvMap hStep) (ξ, η) = ![0, hStep] := by
  rw [covMetricEta_apply, fderiv_curvMap]
  ext i; fin_cases i <;> simp [ContinuousLinearMap.pi_apply]

private lemma curvTilde_iteratedFDeriv_bound :
    ∃ C_x ≥ 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1, ∀ r : ℕ, r ≤ 4 →
      ‖iteratedFDeriv ℝ r curvTilde p‖ ≤ C_x := by
  have hEx : ∀ r : Fin 5, ∃ B ≥ 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1,
      ‖iteratedFDeriv ℝ r.1 curvTilde p‖ ≤ B := fun r => by
    have hCont : ContinuousOn (fun p => iteratedFDeriv ℝ r.1 curvTilde p)
        (Metric.closedBall (0 : ℝ × ℝ) 1) :=
      (contDiff_curvTilde.continuous_iteratedFDeriv (m := r.1) le_top).continuousOn
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn hCont
    exact ⟨max 0 B₀, le_max_left 0 B₀, fun p hp => (hB₀ p hp).trans (le_max_right 0 B₀)⟩
  let B : Fin 5 → ℝ := fun r => Classical.choose (hEx r)
  refine ⟨∑ r : Fin 5, B r,
    Finset.sum_nonneg fun r _ => (Classical.choose_spec (hEx r)).1, fun p hp r hr => ?_⟩
  let idx : Fin 5 := ⟨r, Nat.lt_succ_of_le hr⟩
  exact ((Classical.choose_spec (hEx idx)).2 p hp).trans
    (Finset.single_le_sum (fun j _ => (Classical.choose_spec (hEx j)).1) (Finset.mem_univ idx))

private lemma curvMap_geom_bound {C_x : ℝ}
    (hBound : ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1, ∀ r : ℕ, r ≤ 4 →
      ‖iteratedFDeriv ℝ r curvTilde p‖ ≤ C_x)
    {hStep : ℝ} (hh0 : 0 < hStep) (hh4 : hStep ≤ 1 / 4)
    {ξη : ℝ × ℝ} (hξη : ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    curvMap hStep ξη ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ r (curvMap hStep) ξη‖ ≤ C_x * |hStep| ^ r := by
  have h1 : |ξη.1| ≤ 1 := abs_le.mpr hξη.1
  have h2 : |ξη.2| ≤ 1 := abs_le.mpr hξη.2
  have hNormXiEta : ‖ξη‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · change |hStep * ξη.1 + hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2| ≤ 1 / 2
      calc |hStep * ξη.1 + hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2|
          ≤ |hStep * ξη.1| + |hStep ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2| := abs_add_le _ _
        _ = hStep * |ξη.1| + hStep ^ 2 * (1 / 8 : ℝ) * |ξη.2| ^ 2 := by
            simp only [abs_mul, abs_pow, abs_of_pos hh0,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
        _ ≤ (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) ^ 2 * (1 / 8 : ℝ) * 1 ^ 2 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    · change |hStep * ξη.2| ≤ 1 / 2
      rw [abs_mul, abs_of_pos hh0]; nlinarith
  · intro r _ hr4
    let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := hStep • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hCompFun : curvMap hStep = curvTilde ∘ S := by
      ext p i; exact congrFun (curvMap_eq_curvTilde_smul hStep p) i
    have hSmulBall : S ξη ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖hStep • ξη‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]; nlinarith
    have hS_norm : ‖S‖ ≤ |hStep| := by
      calc ‖S‖ = ‖hStep‖ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := norm_smul _ _
        _ ≤ |hStep| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = |hStep| := mul_one _
    have hProd : ∀ k : ℕ, ∏ _ : Fin k, ‖S‖ ≤ |hStep| ^ k := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Fin.prod_univ_succ, pow_succ']
        exact mul_le_mul hS_norm ih (by positivity) (abs_nonneg _)
    rw [hCompFun, S.iteratedFDeriv_comp_right contDiff_curvTilde ξη le_top]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_mul (hBound (S ξη) hSmulBall r hr4) (hProd r) (by positivity)
        ((norm_nonneg _).trans (hBound (S ξη) hSmulBall r hr4)))

private def accWOpen : Set (Fin 6 → ℝ) :=
  {v | 0 < density v ∧ 0 < gammaParam v ∧ 0 < piParam v ∧
    piParam v * density v <
      (gammaParam v + 1) *
        (totalEnergy v * density v - (1 / 2 : ℝ) * ∑ i : Fin 2, momentum v i ^ 2)}

private lemma isOpen_accWOpen : IsOpen accWOpen := by
  have heq : accWOpen =
      {v : Fin 6 → ℝ | 0 < v ⟨0, by omega⟩} ∩ ({v : Fin 6 → ℝ | 0 < v ⟨4, by omega⟩} ∩
        ({v : Fin 6 → ℝ | 0 < v ⟨5, by omega⟩} ∩
          {v : Fin 6 → ℝ | v ⟨5, by omega⟩ * v ⟨0, by omega⟩ <
            (v ⟨4, by omega⟩ + 1) * (v ⟨3, by omega⟩ * v ⟨0, by omega⟩ -
              (1 / 2 : ℝ) * (v ⟨1, by omega⟩ ^ 2 + v ⟨2, by omega⟩ ^ 2))})) := by
    ext v
    simp only [accWOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, density_def, gammaParam_def,
      piParam_def, totalEnergy_def, momentum_def, Fin.sum_univ_two, Fin.isValue]
    rfl
  rw [heq]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))

private lemma accWOpen_subset_admissibleSet : accWOpen ⊆ admissibleSet 2 := by
  intro v ⟨hρ, hΓ, hPi, hIne⟩
  rw [mem_admissibleSet_iff]
  refine admissible_iff.mpr ⟨hρ, ?_, hΓ, hPi.le⟩
  rw [pInf_def, pInfOfParams_def, internalEnergyDensity_def, div_lt_iff₀ (by linarith),
    ← mul_lt_mul_iff_right₀ hρ]
  have hEq :
      (totalEnergy v - (∑ i : Fin 2, momentum v i ^ 2) / (2 * density v)) *
          (gammaParam v + 1) * density v =
        (gammaParam v + 1) *
          (totalEnergy v * density v - (1 / 2 : ℝ) * ∑ i : Fin 2, momentum v i ^ 2) := by
    field_simp [hρ.ne']
  linarith [hIne, hEq]

private def accSmoothU (x : Fin 2 → ℝ) : Fin 6 → ℝ :=
  mkState (2 + x 0) ((2 + x 0) • ![1, 2]) 20 (2 + x 0) (2 + x 1)

private lemma contDiff_accSmoothU : ContDiff ℝ (⊤ : WithTop ℕ∞) accSmoothU := by
  refine contDiff_pi.mpr fun ⟨k, hk⟩ => ?_
  interval_cases k
  · rw [show (fun x => accSmoothU x ⟨0, hk⟩) = fun x => 2 + x 0 from
      funext fun x => (density_def _).symm.trans (density_mkState _ _ _ _ _)]; fun_prop
  · rw [show (fun x => accSmoothU x ⟨1, hk⟩) = fun x => 2 + x 0 from
      funext fun x => (momentum_def (accSmoothU x) 0).symm.trans (by simp [accSmoothU])]; fun_prop
  · rw [show (fun x => accSmoothU x ⟨2, hk⟩) = fun x => (2 + x 0) * 2 from
      funext fun x => (momentum_def (accSmoothU x) 1).symm.trans (by simp [accSmoothU])]; fun_prop
  · rw [show (fun x => accSmoothU x ⟨3, hk⟩) = fun _ => (20 : ℝ) from
      funext fun x => (totalEnergy_def _).symm.trans (totalEnergy_mkState _ _ _ _ _)]; fun_prop
  · rw [show (fun x => accSmoothU x ⟨4, hk⟩) = fun x => 2 + x 0 from
      funext fun x => (gammaParam_def _).symm.trans (gammaParam_mkState _ _ _ _ _)]; fun_prop
  · rw [show (fun x => accSmoothU x ⟨5, hk⟩) = fun x => 2 + x 1 from
      funext fun x => (piParam_def _).symm.trans (piParam_mkState _ _ _ _ _)]; fun_prop

private lemma accSmoothU_mem_accWOpen {x : Fin 2 → ℝ} (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) :
    accSmoothU x ∈ accWOpen := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0 : |x 0| < 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans_lt hx
  have hx1 : |x 1| < 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans_lt hx
  obtain ⟨hx0L, hx0R⟩ := abs_lt.mp hx0
  obtain ⟨hx1L, hx1R⟩ := abs_lt.mp hx1
  refine ⟨by simp [accSmoothU]; linarith, by simp [accSmoothU]; linarith,
    by simp [accSmoothU]; linarith, ?_⟩
  simp only [accSmoothU, piParam_mkState, density_mkState, gammaParam_mkState,
    totalEnergy_mkState, momentum_mkState, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hL : (2 + x 1) * (2 + x 0) < 9 := by nlinarith
  have hMid : 12 < 20 - (5 / 2 : ℝ) * (2 + x 0) := by linarith
  have hEq :
      20 * (2 + x 0) - (1 / 2 : ℝ) * (((2 + x 0) * 1) ^ 2 + ((2 + x 0) * 2) ^ 2) =
        (2 + x 0) * (20 - (5 / 2 : ℝ) * (2 + x 0)) := by ring
  nlinarith

private lemma contDiffOn_velocity_accWOpen (i : Fin 2) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => velocity v i) accWOpen := by
  simp_rw [velocity_def, momentum_def, density_def]
  exact (ContinuousLinearMap.proj (⟨i.1 + 1, by omega⟩ : Fin 6) :
      (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn.div
    (ContinuousLinearMap.proj (0 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    fun v hv => by rw [← density_def v]; exact hv.1.ne'

private lemma contDiffOn_pressure_accWOpen :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => pressure v) accWOpen := by
  simp_rw [pressure_def, internalEnergyDensity_def, totalEnergy_def, momentum_def, density_def,
    piParam_def, gammaParam_def]
  have hNum : ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun v : Fin 6 → ℝ => ∑ i : Fin 2, v ⟨i.1 + 1, by omega⟩ ^ 2) accWOpen :=
    ContDiffOn.sum fun i _ => by fun_prop
  have hDen : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => 2 * v ⟨0, by omega⟩) accWOpen :=
    by fun_prop
  have hIE := (ContinuousLinearMap.proj (3 : Fin 6) :
    (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn.sub
    (hNum.div hDen fun v hv => mul_ne_zero two_ne_zero (by rw [← density_def v]; exact hv.1.ne'))
  exact (hIE.sub
    (ContinuousLinearMap.proj (5 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn).div
    (ContinuousLinearMap.proj (4 : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    fun v hv => by rw [← gammaParam_def v]; exact hv.2.1.ne'

private lemma contDiffOn_hCP_accWOpen :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2)
      (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
  let S := accWOpen ×ˢ accWOpen ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  let fstP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    ContinuousLinearMap.fst ℝ _ _
  let sndP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => pressure p.1) S :=
    contDiffOn_pressure_accWOpen.comp fstP.contDiff.contDiffOn fun _ hp => hp.1
  have hp2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => pressure p.2.1) S :=
    contDiffOn_pressure_accWOpen.comp sndP.contDiff.contDiffOn fun _ hp => hp.2.1
  have hv1 : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity p.1 i) S := fun i =>
    (contDiffOn_velocity_accWOpen i).comp fstP.contDiff.contDiffOn fun _ hp => hp.1
  have hv2 : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity p.2.1 i) S := fun i =>
    (contDiffOn_velocity_accWOpen i).comp sndP.contDiff.contDiffOn fun _ hp => hp.2.1
  have hArith : ∀ a b : ℝ, arithMean a b = (1 / 2 : ℝ) * (a + b) := fun a b => by
    rw [arithMean_def]; ring
  have hρ1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => density p.1) S := by
    simp_rw [density_def]; fun_prop
  have hρ2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => density p.2.1) S := by
    simp_rw [density_def]; fun_prop
  have hE1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => totalEnergy p.1) S := by
    simp_rw [totalEnergy_def]; fun_prop
  have hE2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => totalEnergy p.2.1) S := by
    simp_rw [totalEnergy_def]; fun_prop
  refine contDiffOn_pi.mpr fun ⟨k, hk⟩ => ?_
  interval_cases k
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2 ⟨0, hk⟩) =
        fun p => (1 / 2 : ℝ) * (density p.1 + density p.2.1) *
          ((1 / 2 : ℝ) * (velocity p.1 0 + velocity p.2.1 0) * p.2.2 0 +
           (1 / 2 : ℝ) * (velocity p.1 1 + velocity p.2.1 1) * p.2.2 1) from
      funext fun p => ((density_def _).symm.trans (density_hCP _ _ _)).trans (by
        simp only [dotProduct, Fin.sum_univ_two, vecArithMean_apply, hArith])]; fun_prop
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2 ⟨1, hk⟩) =
        fun p => (1 / 2 : ℝ) * (density p.1 + density p.2.1) *
            ((1 / 2 : ℝ) * (velocity p.1 0 + velocity p.2.1 0) * p.2.2 0 +
             (1 / 2 : ℝ) * (velocity p.1 1 + velocity p.2.1 1) * p.2.2 1) *
            ((1 / 2 : ℝ) * (velocity p.1 0 + velocity p.2.1 0)) +
          (1 / 2 : ℝ) * (pressure p.1 + pressure p.2.1) * p.2.2 0 from
      funext fun p => ((momentum_def _ 0).symm.trans (momentum_hCP _ _ _ 0)).trans (by
        simp only [dotProduct, Fin.sum_univ_two, vecArithMean_apply, hArith])]; fun_prop
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2 ⟨2, hk⟩) =
        fun p => (1 / 2 : ℝ) * (density p.1 + density p.2.1) *
            ((1 / 2 : ℝ) * (velocity p.1 0 + velocity p.2.1 0) * p.2.2 0 +
             (1 / 2 : ℝ) * (velocity p.1 1 + velocity p.2.1 1) * p.2.2 1) *
            ((1 / 2 : ℝ) * (velocity p.1 1 + velocity p.2.1 1)) +
          (1 / 2 : ℝ) * (pressure p.1 + pressure p.2.1) * p.2.2 1 from
      funext fun p => ((momentum_def _ 1).symm.trans (momentum_hCP _ _ _ 1)).trans (by
        simp only [dotProduct, Fin.sum_univ_two, vecArithMean_apply, hArith])]; fun_prop
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hCP p.1 p.2.1 p.2.2 ⟨3, hk⟩) =
        fun p => ((1 / 2 : ℝ) * (totalEnergy p.1 + totalEnergy p.2.1) +
            (1 / 2 : ℝ) * (pressure p.1 + pressure p.2.1)) *
          ((1 / 2 : ℝ) * (velocity p.1 0 + velocity p.2.1 0) * p.2.2 0 +
           (1 / 2 : ℝ) * (velocity p.1 1 + velocity p.2.1 1) * p.2.2 1) from
      funext fun p => ((totalEnergy_def _).symm.trans (totalEnergy_hCP _ _ _)).trans (by
        simp only [dotProduct, Fin.sum_univ_two, vecArithMean_apply, hArith])]; fun_prop
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        hCP p.1 p.2.1 p.2.2 ⟨4, hk⟩) = fun _ => 0 from
      funext fun _ => (gammaParam_def _).symm.trans (gammaParam_hCP _ _ _)]; exact contDiffOn_const
  · rw [show (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        hCP p.1 p.2.1 p.2.2 ⟨5, hk⟩) = fun _ => 0 from
      funext fun _ => (piParam_def _).symm.trans (piParam_hCP _ _ _)]; exact contDiffOn_const

private def nonconsBasisMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = j ∧ (i.1 = 4 ∨ i.1 = 5) then (1 : ℝ) else 0

private lemma nonconsMatrix_eq_smul_basis (u : Fin 6 → ℝ) (n : Fin 2 → ℝ) :
    nonconsMatrix u n = (velocity u 0 * n 0 + velocity u 1 * n 1) • nonconsBasisMatrix := by
  ext i j
  rw [nonconsMatrix_def, Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, nonconsTensorDir_def, nonconsBasisMatrix, Matrix.of_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma hCP_smul_normal {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (a : ℝ) :
    hCP uL uR (a • n) = a • hCP uL uR n := by
  apply state_ext
  · simp [dotProduct_smul, smul_eq_mul]; ring
  · ext i; simp [dotProduct_smul, smul_eq_mul]; ring
  · simp [dotProduct_smul, smul_eq_mul]; ring
  · simp
  · simp

private lemma nonconsMatrix_smul_normal {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (a : ℝ) :
    nonconsMatrix u (a • n) = a • nonconsMatrix u n := by
  rw [nonconsMatrix_def, nonconsMatrix_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun dir _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

section AccuracyWitness
open scoped Matrix.Norms.Elementwise

private lemma contDiffOn_nonconsMatrix_comp
    {g : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) → Fin 6 → ℝ}
    (hgCD : ContDiff ℝ (⊤ : WithTop ℕ∞) g)
    (hgMaps : Set.MapsTo g (accWOpen ×ˢ accWOpen ×ˢ Set.univ) accWOpen) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (1 / 2 : ℝ) • nonconsMatrix (g p) p.2.2)
      (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
  let S := accWOpen ×ˢ accWOpen ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  have hv0 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity (g p) 0) S :=
    (contDiffOn_velocity_accWOpen 0).comp hgCD.contDiffOn hgMaps
  have hv1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p => velocity (g p) 1) S :=
    (contDiffOn_velocity_accWOpen 1).comp hgCD.contDiffOn hgMaps
  simp_rw [nonconsMatrix_eq_smul_basis, smul_smul]
  exact (by fun_prop : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p =>
    (1 / 2 : ℝ) * (velocity (g p) 0 * p.2.2 0 + velocity (g p) 1 * p.2.2 1)) S).smul
    contDiffOn_const

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, genuinely curved element family
`xMap n`, GLL weights/nodes/differentiation matrix, nonzero velocity `![1, 2]`, `Π > 0`,
non-constant `(Γ, Π)` and density) for `thm_dgsem_high_order_accuracy` (Theorem 3.1 (i)) with
contact-preserving volume fluctuations `(hCP, dCPMinus, dCPPlus)` (`nonconsSplitMinus`,
`nonconsSplitPlus`) and HLLC boundary fluctuations `(physFluxDot, dHLLCMinus, dHLLCPlus)`. -/
theorem witness_dgsem_high_order_accuracy :
    let h : ℕ → ℝ := fun n => ((n : ℝ) + 4)⁻¹
    let xMap : ℕ → (ℝ × ℝ) → Fin 2 → ℝ := fun n ξη =>
      ![h n * ξη.1 + (h n) ^ 2 * (1 / 8 : ℝ) * ξη.2 ^ 2, h n * ξη.2]
    let w : ℕ → Fin 3 → ℝ := fun _ =>
      NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let jac : ℕ → Fin 3 → Fin 3 → ℝ := fun n i j =>
      jacDet (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let metricXi : ℕ → Fin 3 → Fin 3 → Fin 2 → ℝ := fun n i j =>
      covMetricXi (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let metricEta : ℕ → Fin 3 → Fin 3 → Fin 2 → ℝ := fun n i j =>
      covMetricEta (xMap n) (gllRefNodes 2 i, gllRefNodes 2 j)
    let JEdge : ℕ → QuadEdge → Fin 3 → ℝ := fun _ _ _ => 1
    let nEdge : ℕ → QuadEdge → Fin 3 → Fin 2 → ℝ := fun n e k => match e with
      | .xiNeg => -metricXi n 0 k
      | .xiPos => metricXi n (Fin.last 2) k
      | .etaNeg => -metricEta n k 0
      | .etaPos => metricEta n k (Fin.last 2)
    let u : (Fin 2 → ℝ) → Fin 6 → ℝ := fun x =>
      mkState (2 + x 0) ((2 + x 0) • ![1, 2]) 20 (2 + x 0) (2 + x 1)
    let Ω : Set (Fin 6 → ℝ) := admissibleSet 2
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun a _ n => physFluxDot a n
    metricXi 0 0 0 ≠ metricXi 0 0 2 ∧
    velocity (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠ 0 ∧
    0 < piParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ∧
    gammaParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      gammaParam (u (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) ∧
    piParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      piParam (u (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) ∧
    (∀ n : ℕ, 0 < h n) ∧
    (∀ n : ℕ, ∀ i : Fin 3, 0 < w n i) ∧
    (∀ n : ℕ, ∀ i j : Fin 3, 0 < jac n i j) ∧
    (∀ n : ℕ, EdgeMetricLink (metricXi n) (metricEta n) (JEdge n) (nEdge n)) ∧
    ConsistentFluctuations Ω hCP dCPMinus dCPPlus ∧
    ConsistentFluctuations Ω hBnd dHLLCMinus dHLLCPlus ∧
    StructuralMatrixCondition Ω dCPMinus dCPPlus nonconsSplitMinus nonconsSplitPlus ∧
    (∀ n : ℕ, ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0) ∧
    ∃ C ≥ 0, ∀ᶠ n in Filter.atTop, ∀ (i j : Fin 3) (c : Fin 6),
      let x_ij := xMap n (gllRefNodes 2 i, gllRefNodes 2 j)
      let U_n : Fin 3 → Fin 3 → Fin 6 → ℝ :=
        fun a b => u (xMap n (gllRefNodes 2 a, gllRefNodes 2 b))
      let uPlus_n : QuadEdge → Fin 3 → Fin 6 → ℝ := fun e k => edgeState 2 U_n e k
      |(jac n i j)⁻¹ *
          dgsemVolumeFluctSum hCP dCPMinus dCPPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ 2 ∧
      |(w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hCP dCPMinus dCPPlus hBnd dHLLCMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ 2 := by
  intro h xMap w jac metricXi metricEta JEdge nEdge u Ω hBnd
  have hhPos : ∀ n : ℕ, 0 < h n := fun n => by dsimp only [h]; positivity
  have hhLe : ∀ n : ℕ, h n ≤ 1 / 4 := fun n => by
    dsimp only [h]; rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hwPos : ∀ n : ℕ, ∀ i : Fin 3, 0 < w n i := fun _ i =>
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2) i
  have hJacEq : ∀ n i j, jac n i j = (h n) ^ 2 := fun n i j =>
    curvMap_jacDet (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hJacPos : ∀ n i j, 0 < jac n i j := fun n i j => by rw [hJacEq]; exact pow_pos (hhPos n) 2
  have hMetXiEq : ∀ n i j, metricXi n i j =
      ![h n, -((h n) ^ 2 * (1 / 4 : ℝ) * gllRefNodes 2 j)] := fun n i j =>
    curvMap_covMetricXi (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hMetEtaEq : ∀ n i j, metricEta n i j = ![0, h n] := fun n i j =>
    curvMap_covMetricEta (h n) (gllRefNodes 2 i) (gllRefNodes 2 j)
  have hCurved : metricXi 0 0 0 ≠ metricXi 0 0 2 := by
    intro hEq; have h1 := congrFun hEq 1
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [hMetXiEq, gllRefNodes_zero, hLast, Fin.isValue, Matrix.cons_val_one] at h1
    dsimp only [h] at h1; norm_num at h1
  obtain ⟨C_x, hCx0, hBoundTilde⟩ := curvTilde_iteratedFDeriv_bound
  have hx0Ball : xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0) ∈ Metric.ball (0 : Fin 2 → ℝ) 1 :=
    Metric.closedBall_subset_ball (by norm_num) ((curvMap_geom_bound hBoundTilde (hhPos 0) (hhLe 0)
      ⟨gllRefNodes_mem_Icc 2 0, gllRefNodes_mem_Icc 2 0⟩).1)
  have hv0 : velocity (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠ 0 := by
    intro hv; have h0 := congrFun hv 0
    have hρ : density (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠ 0 :=
      (accSmoothU_mem_accWOpen hx0Ball).1.ne'
    simp only [u, velocity_def, momentum_mkState, density_mkState, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0; norm_num at h0
  have hPi0 : 0 < piParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) :=
    (accSmoothU_mem_accWOpen hx0Ball).2.2.1
  have hΓNe : gammaParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      gammaParam (u (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) := by
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [u, gammaParam_mkState, xMap, h, gllRefNodes_zero, hLast, Fin.isValue,
      Matrix.cons_val_zero]; norm_num
  have hPiNe : piParam (u (xMap 0 (gllRefNodes 2 0, gllRefNodes 2 0))) ≠
      piParam (u (xMap 0 (gllRefNodes 2 2, gllRefNodes 2 2))) := by
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [u, piParam_mkState, xMap, h, gllRefNodes_zero, hLast, Fin.isValue,
      Matrix.cons_val_one]; norm_num
  have hLink : ∀ n : ℕ, EdgeMetricLink (metricXi n) (metricEta n) (JEdge n) (nEdge n) := by
    intro n; rw [EdgeMetricLink_iff]
    exact ⟨fun j => by simp [JEdge, nEdge], fun i => by simp [JEdge, nEdge]⟩
  have hConsVol : ConsistentFluctuations Ω hCP dCPMinus dCPPlus := fun v hv n =>
    ⟨isConsistentFlux_hCP 2 n v hv, dCPMinus_self v n, dCPPlus_self v n⟩
  have hConsBnd : ConsistentFluctuations Ω hBnd dHLLCMinus dHLLCPlus := fun v hv n =>
    ⟨rfl, dHLLC_consistent (mem_admissibleSet_iff.mp hv) n⟩
  have hStruct : StructuralMatrixCondition Ω dCPMinus dCPPlus nonconsSplitMinus nonconsSplitPlus :=
    ⟨fun uM uP n => ⟨dCPMinus_eq_split uM uP n, dCPPlus_eq_split uM uP n⟩,
      fun uM uP n => by simpa only [← nonconsSplitSum_def] using nonconsSplitSum_add_swap uM uP n,
      fun v _ n => by simpa only [← nonconsSplitSum_def] using nonconsSplitSum_self v n⟩
  have hMet20 : ∀ n : ℕ, ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi n k j + gllDiffMatrix 2 j k • metricEta n i k) = 0 := by
    intro n i j; simp_rw [hMetXiEq, hMetEtaEq]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, zero_add,
      ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  let fstP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    ContinuousLinearMap.fst ℝ _ _
  let sndP : ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hcMinusCD : ContDiffOn ℝ (↑(2 : ℕ) + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => nonconsSplitMinus p.1 p.2.1 p.2.2)
      (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
    simp_rw [nonconsSplitMinus_def]
    exact (contDiffOn_nonconsMatrix_comp fstP.contDiff fun _ hp => hp.1).of_le le_top
  have hcPlusCD : ContDiffOn ℝ (↑(2 : ℕ) + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => nonconsSplitPlus p.1 p.2.1 p.2.2)
      (accWOpen ×ˢ accWOpen ×ˢ Set.univ) := by
    simp_rw [nonconsSplitPlus_def]
    exact (contDiffOn_nonconsMatrix_comp sndP.contDiff fun _ hp => hp.2.1).of_le le_top
  have hAcc := thm_dgsem_high_order_accuracy (ι := ℕ) (l := Filter.atTop) (P := 2)
    (by omega : 1 ≤ 2) (U_phys := Metric.ball (0 : Fin 2 → ℝ) 1)
    (K_phys := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2))
    Metric.isOpen_ball (isCompact_closedBall 0 (1 / 2))
    (Metric.closedBall_subset_ball (by norm_num))
    isOpen_accWOpen accWOpen_subset_admissibleSet (fun v hv => ⟨hv.1.ne', hv.2.1.ne'⟩)
    xMap w jac metricXi metricEta JEdge nEdge hCP dCPMinus dCPPlus hBnd dHLLCMinus dHLLCPlus
    nonconsSplitMinus nonconsSplitPlus
    (contDiff_accSmoothU.contDiffOn.of_le le_top)
    (fun x hx => accSmoothU_mem_accWOpen hx)
    (contDiffOn_hCP_accWOpen.of_le le_top) hcMinusCD hcPlusCD
    (fun uL _ uR _ n a _ => hCP_smul_normal uL uR n a)
    (fun uL _ uR _ n a _ => by
      rw [nonconsSplitMinus_def, nonconsSplitMinus_def, nonconsMatrix_smul_normal, smul_comm])
    (fun uL _ uR _ n a _ => by
      rw [nonconsSplitPlus_def, nonconsSplitPlus_def, nonconsMatrix_smul_normal, smul_comm])
    hConsVol hConsBnd hStruct
    (Filter.Eventually.of_forall fun n => (contDiff_curvMap (h n)).of_le le_top)
    ⟨C_x, hCx0, 1, zero_lt_one, Filter.Eventually.of_forall fun n =>
      ⟨hhPos n, fun i => (hwPos n i).ne',
        fun ξη hξη => curvMap_geom_bound hBoundTilde (hhPos n) (hhLe n) hξη,
        fun i j => ⟨rfl, by rw [hJacEq n i j, one_mul, sq_abs]; exact le_abs_self _, rfl, rfl⟩,
        hMet20 n⟩⟩
  exact ⟨hCurved, hv0, hPi0, hΓNe, hPiNe, hhPos, hwPos, hJacPos, hLink, hConsVol, hConsBnd,
    hStruct, hMet20, hAcc⟩

end AccuracyWitness

end

end Papers.arxiv_2203_11184
