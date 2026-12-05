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

public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2203_11184.VolumeFluctuations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Entropy-Conservative Numerical Fluctuations

Formalization of Section 4.2 of Abgrall, Rai, Renac (`arXiv:2203.11184`, Proposition 4.2, eqs.
(42)–(44), `prop: chap 5 EC fluctuation flux`) under standard Lean axioms:
- `hECPrinted` records the literal printed energy/momentum formulas (`main.tex:932–933`) using
  `\widehat{C_v / ζ}` and `\overline{C_v / ζ}` rather than `C_v / \hat{ζ}` and `C_v / \bar{ζ}`.
- `not_tadmor_hECPrinted` exhibits an admissible 1D pure-phase pair `(u⁻, u⁺)` where `hECPrinted`
  violates Tadmor's entropy-conservation identity.
- `hEC`, `dECMinus`, `dECPlus` formalize the sharp formulas `C_v / \hat{ζ}` and `C_v / \bar{ζ}`
  used in the paper's proof (`main.tex:964–965`), proving symmetry, consistency on `Ω_GM` for
  `0 < C_v`, Tadmor's identity on pure phases (`prop_EC_tadmor_purePhase`),
  `IsEntropyConservativeFlux` (`isEntropyConservativeFlux_hEC_purePhase`), and the discrete EC
  fluctuation property eq. (25) (`prop_EC_fluctuation_flux`), while correcting the `d ≥ 2` proof
  display slip (`main.tex:964`, also witnessed by `prop_EC_proof_slip_2d_ne`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### Entropy Variable Projections -/

@[simp]
lemma density_entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    density (entropyVars Cv u) =
      gamma u * Cv - specificEntropyState Cv u - zeta Cv u * (velocity u ⬝ᵥ velocity u) / 2 := by
  rw [entropyVars_def, density_mkState]

@[simp]
lemma momentum_entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum (entropyVars Cv u) i = zeta Cv u * velocity u i := by
  rw [entropyVars_def, momentum_mkState, Pi.smul_apply, smul_eq_mul]

@[simp]
lemma totalEnergy_entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    totalEnergy (entropyVars Cv u) = -zeta Cv u := by
  rw [entropyVars_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    gammaParam (entropyVars Cv u) = 0 := by
  rw [entropyVars_def, gammaParam_mkState]

@[simp]
lemma piParam_entropyVars {d : ℕ} (Cv : ℝ) (u : Fin (d + 4) → ℝ) :
    piParam (entropyVars Cv u) = 0 := by
  rw [entropyVars_def, piParam_mkState]

/-! ### Printed vs. Corrected EC Numerical Fluxes (Proposition 4.2, eq. (42)) -/

/-- Literal printed conservative flux `h_{ec}` from `main.tex:932–933`, using
`\widehat{(C_v / ζ)}` and `\overline{(C_v / ζ)}` in place of `C_v / \hat{ζ}` and `C_v / \bar{ζ}`. -/
def hECPrinted {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  let ρHat := Real.logarithmicMean (density uL) (density uR)
  let ρBar := arithMean (density uL) (density uR)
  let vBar := vecArithMean (velocity uL) (velocity uR)
  let cvZetaHat := Real.logarithmicMean (Cv / zeta Cv uL) (Cv / zeta Cv uR)
  let cvZetaBar := arithMean (Cv / zeta Cv uL) (Cv / zeta Cv uR)
  let γSubOneBar := arithMean (gamma uL - 1) (gamma uR - 1)
  let pInfBar := arithMean (pInf uL) (pInf uR)
  let hMom : Fin d → ℝ :=
    (ρHat * (vBar ⬝ᵥ n)) • vBar + (ρBar * γSubOneBar * cvZetaBar - pInfBar) • n
  let hEn : ℝ :=
    (cvZetaHat + (velocity uL ⬝ᵥ velocity uR) / 2) * ρHat * (vBar ⬝ᵥ n) +
      (ρBar * γSubOneBar * cvZetaBar) * (vBar ⬝ᵥ n)
  mkState (ρHat * (vBar ⬝ᵥ n)) hMom hEn 0 0

/-- Repaired entropy-conservative conservative flux `h_{ec}` (`main.tex:964–965`), replacing
`\widehat{(C_v / ζ)}` and `\overline{(C_v / ζ)}` with `C_v / \hat{ζ}` and `C_v / \bar{ζ}`. -/
def hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  let ρHat := Real.logarithmicMean (density uL) (density uR)
  let ρBar := arithMean (density uL) (density uR)
  let vBar := vecArithMean (velocity uL) (velocity uR)
  let ζHat := Real.logarithmicMean (zeta Cv uL) (zeta Cv uR)
  let ζBar := arithMean (zeta Cv uL) (zeta Cv uR)
  let γSubOneBar := arithMean (gamma uL - 1) (gamma uR - 1)
  let pInfBar := arithMean (pInf uL) (pInf uR)
  let hMom : Fin d → ℝ :=
    (ρHat * (vBar ⬝ᵥ n)) • vBar + (ρBar * γSubOneBar * (Cv / ζBar) - pInfBar) • n
  let hEn : ℝ :=
    (Cv / ζHat + (velocity uL ⬝ᵥ velocity uR) / 2) * ρHat * (vBar ⬝ᵥ n) +
      (ρBar * γSubOneBar * (Cv / ζBar)) * (vBar ⬝ᵥ n)
  mkState (ρHat * (vBar ⬝ᵥ n)) hMom hEn 0 0

/-- Left EC nonconservative fluctuation `d⁻_{ec} = d⁻_{cp}` (`main.tex:920`). -/
def dECMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  dCPMinus uL uR n

/-- Right EC nonconservative fluctuation `d⁺_{ec} = d⁺_{cp}` (`main.tex:920`). -/
def dECPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  dCPPlus uL uR n

lemma hECPrinted_def {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hECPrinted Cv uL uR n =
      mkState
        (Real.logarithmicMean (density uL) (density uR) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        ((Real.logarithmicMean (density uL) (density uR) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n)) •
            vecArithMean (velocity uL) (velocity uR) +
          (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
            arithMean (Cv / zeta Cv uL) (Cv / zeta Cv uR) - arithMean (pInf uL) (pInf uR)) • n)
        ((Real.logarithmicMean (Cv / zeta Cv uL) (Cv / zeta Cv uR) +
            (velocity uL ⬝ᵥ velocity uR) / 2) *
            Real.logarithmicMean (density uL) (density uR) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) +
          (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
            arithMean (Cv / zeta Cv uL) (Cv / zeta Cv uR)) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        0 0 := by
  rfl

lemma hEC_def {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hEC Cv uL uR n =
      mkState
        (Real.logarithmicMean (density uL) (density uR) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        ((Real.logarithmicMean (density uL) (density uR) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n)) •
            vecArithMean (velocity uL) (velocity uR) +
          (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
            (Cv / arithMean (zeta Cv uL) (zeta Cv uR)) - arithMean (pInf uL) (pInf uR)) • n)
        ((Cv / Real.logarithmicMean (zeta Cv uL) (zeta Cv uR) +
            (velocity uL ⬝ᵥ velocity uR) / 2) *
            Real.logarithmicMean (density uL) (density uR) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) +
          (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
            (Cv / arithMean (zeta Cv uL) (zeta Cv uR))) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        0 0 := by
  rfl

lemma dECMinus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECMinus uL uR n = dCPMinus uL uR n := by
  rfl

lemma dECPlus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECPlus uL uR n = dCPPlus uL uR n := by
  rfl

@[simp]
lemma density_hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (hEC Cv uL uR n) =
      Real.logarithmicMean (density uL) (density uR) *
        (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) := by
  rw [hEC_def, density_mkState]

@[simp]
lemma momentum_hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (i : Fin d) :
    momentum (hEC Cv uL uR n) i =
      Real.logarithmicMean (density uL) (density uR) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) *
          vecArithMean (velocity uL) (velocity uR) i +
        (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
          (Cv / arithMean (zeta Cv uL) (zeta Cv uR)) - arithMean (pInf uL) (pInf uR)) * n i := by
  rw [hEC_def, momentum_mkState, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]

@[simp]
lemma totalEnergy_hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (hEC Cv uL uR n) =
      (Cv / Real.logarithmicMean (zeta Cv uL) (zeta Cv uR) +
          (velocity uL ⬝ᵥ velocity uR) / 2) *
          Real.logarithmicMean (density uL) (density uR) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) +
        (arithMean (density uL) (density uR) * arithMean (gamma uL - 1) (gamma uR - 1) *
          (Cv / arithMean (zeta Cv uL) (zeta Cv uR))) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) := by
  rw [hEC_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (hEC Cv uL uR n) = 0 := by
  rw [hEC_def, gammaParam_mkState]

@[simp]
lemma piParam_hEC {d : ℕ} (Cv : ℝ) (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (hEC Cv uL uR n) = 0 := by
  rw [hEC_def, piParam_mkState]

@[simp]
theorem dECMinus_self {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECMinus u u n = 0 :=
  dCPMinus_self u n

@[simp]
theorem dECPlus_self {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECPlus u u n = 0 :=
  dCPPlus_self u n

theorem dECMinus_eq_split {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECMinus uL uR n = nonconsSplitMinus uL uR n *ᵥ (uR - uL) :=
  dCPMinus_eq_split uL uR n

theorem dECPlus_eq_split {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dECPlus uL uR n = nonconsSplitPlus uL uR n *ᵥ (uR - uL) :=
  dCPPlus_eq_split uL uR n

/-! ### Symmetry, Consistency, and Pure-Phase Tadmor Identity -/

/-- Symmetry of `hEC` for all pairs of states `(u⁻, u⁺)`. -/
theorem isSymmetricFlux_hEC (d : ℕ) (Cv : ℝ) (n : Fin d → ℝ) :
    IsSymmetricFlux Set.univ (fun uL uR => hEC Cv uL uR n) := by
  intro uL _ uR _
  apply state_ext
  · simp [Real.logarithmicMean_comm, vecArithMean_comm]
  · ext i
    simp [Real.logarithmicMean_comm, vecArithMean_comm, arithMean_comm]
  · simp [Real.logarithmicMean_comm, vecArithMean_comm, arithMean_comm, dotProduct_comm]
  · simp
  · simp

/-- Consistency of `hEC` with `physFluxDot u n` on `Ω_GM` for any `0 < C_v`. -/
theorem isConsistentFlux_hEC {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv) (n : Fin d → ℝ) :
    IsConsistentFlux (admissibleSet d) (fun u => physFluxDot u n)
      (fun uL uR => hEC Cv uL uR n) := by
  intro u hu
  dsimp only
  rw [mem_admissibleSet_iff] at hu
  have hρ := hu.density_pos
  have hΓ := hu.gammaParam_pos
  have hg : gamma u - 1 ≠ 0 := by
    have := hu.gamma_gt_one
    linarith
  have hζ := hu.zeta_pos hCv
  have hz_cancel :
      density u * (gamma u - 1) * (Cv / zeta Cv u) = pressure u + pInf u := by
    rw [zeta_def]
    field_simp [hρ.ne', hCv.ne', hg, hu.pressure_add_pInf_pos.ne']
  have hE_cancel :
      (Cv / zeta Cv u + velocity u ⬝ᵥ velocity u / 2) * density u +
          density u * (gamma u - 1) * (Cv / zeta Cv u) =
        totalEnergy u + pressure u := by
    have h1 : density u * (Cv / zeta Cv u) = (pressure u + pInf u) / (gamma u - 1) := by
      rw [zeta_def]
      field_simp [hρ.ne', hCv.ne', hg, hu.pressure_add_pInf_pos.ne']
    have h2 : (pressure u + pInf u) / (gamma u - 1) + pInf u = internalEnergyDensity u := by
      rw [internalEnergyDensity_eq_pressure_mul_gammaParam hΓ.ne', gamma_sub_one, pInf_def,
        pInfOfParams_def]
      have hΓ1 := hu.gammaParam_add_one_pos.ne'
      field_simp [hΓ.ne', hΓ1]
      ring
    rw [totalEnergy_eq_internal_add_kinetic hρ.ne']
    calc
      (Cv / zeta Cv u + velocity u ⬝ᵥ velocity u / 2) * density u +
          density u * (gamma u - 1) * (Cv / zeta Cv u)
          = density u * (Cv / zeta Cv u) + (1 / 2 : ℝ) * density u * (velocity u ⬝ᵥ velocity u) +
              (pressure u + pInf u) := by
            rw [hz_cancel]; ring
      _ = (pressure u + pInf u) / (gamma u - 1) + pInf u + pressure u +
            (1 / 2 : ℝ) * density u * (velocity u ⬝ᵥ velocity u) := by
            rw [h1]; ring
      _ = internalEnergyDensity u + (1 / 2 : ℝ) * density u * (velocity u ⬝ᵥ velocity u) +
            pressure u := by
            rw [h2]; ring
  rw [physFluxDot_apply hρ.ne']
  apply state_ext
  · simp [Real.logarithmicMean_self hρ.le]
  · ext i
    simp only [momentum_hEC, Real.logarithmicMean_self hρ.le, vecArithMean_self,
      arithMean_self, hz_cancel, add_sub_cancel_right, momentum_mkState,
      momentum_eq_density_mul_velocity hρ.ne' i]
    ring
  · simp only [totalEnergy_hEC, Real.logarithmicMean_self hζ.le,
      Real.logarithmicMean_self hρ.le, vecArithMean_self, arithMean_self, totalEnergy_mkState]
    rw [← hE_cancel]
    ring
  · simp
  · simp

private lemma dotProduct_state {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    u ⬝ᵥ w =
      density u * density w + (momentum u ⬝ᵥ momentum w) +
        totalEnergy u * totalEnergy w + gammaParam u * gammaParam w + piParam u * piParam w := by
  calc u ⬝ᵥ w
      = mkState (density u) (momentum u) (totalEnergy u) (gammaParam u) (piParam u) ⬝ᵥ
          mkState (density w) (momentum w) (totalEnergy w) (gammaParam w) (piParam w) := by
        rw [mkState_eta, mkState_eta]
    _ = density u * density w + (momentum u ⬝ᵥ momentum w) +
          totalEnergy u * totalEnergy w + gammaParam u * gammaParam w +
          piParam u * piParam w :=
        dotProduct_mkState _ _ _ _ _ _ _ _ _ _

private lemma entropyPotential_purePhase {d : ℕ} {Cv : ℝ} {uL uR : Fin (d + 4) → ℝ}
    (hΓeq : gammaParam uL = gammaParam uR) (hPiEq : piParam uL = piParam uR)
    (n : Fin d → ℝ) :
    (fun dir => entropyPotential Cv uR dir - entropyPotential Cv uL dir) ⬝ᵥ n =
      (gamma uL - 1) * Cv * (vecJump (density uL • velocity uL) (density uR • velocity uR) ⬝ᵥ n) -
        pInf uL * (vecJump (zeta Cv uL • velocity uL) (zeta Cv uR • velocity uR) ⬝ᵥ n) := by
  have hgEq : gamma uL = gamma uR := by
    simp only [gamma_def, gammaOfGamma_def, hΓeq]
  have hpInfEq : pInf uL = pInf uR := by
    simp only [pInf_def, pInfOfParams_def, hΓeq, hPiEq]
  simp only [dotProduct, entropyPotential_def, vecJump_def, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, ← hgEq, ← hpInfEq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun dir _ => ?_
  ring

/-- Pure-phase Tadmor identity for the repaired EC flux `hEC` (`prop: chap 5 EC fluctuation flux`,
with `C_v / \hat{ζ}` and `C_v / \bar{ζ}` as in `main.tex:964–965`). -/
theorem prop_EC_tadmor_purePhase {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {uL uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huR : Admissible uR)
    (hΓeq : gammaParam uL = gammaParam uR) (hPiEq : piParam uL = piParam uR) (n : Fin d → ℝ) :
    hEC Cv uL uR n ⬝ᵥ (entropyVars Cv uR - entropyVars Cv uL) =
      (fun dir => entropyPotential Cv uR dir - entropyPotential Cv uL dir) ⬝ᵥ n := by
  set ρL := density uL
  set ρR := density uR
  set vL := velocity uL
  set vR := velocity uR
  set ζL := zeta Cv uL
  set ζR := zeta Cv uR
  set ρHat := Real.logarithmicMean ρL ρR
  set ρBar := arithMean ρL ρR
  set vBar := vecArithMean vL vR
  set ζHat := Real.logarithmicMean ζL ζR
  set ζBar := arithMean ζL ζR
  have hρL : 0 < ρL := huL.density_pos
  have hρR : 0 < ρR := huR.density_pos
  have hζL : 0 < ζL := huL.zeta_pos hCv
  have hζR : 0 < ζR := huR.zeta_pos hCv
  have hζHat : ζHat ≠ 0 := (Real.logarithmicMean_pos hζL hζR).ne'
  have hζBar : ζBar ≠ 0 := (arithMean_pos hζL hζR).ne'
  have hgEq : gamma uL = gamma uR := by
    simp only [gamma_def, gammaOfGamma_def, hΓeq]
  have hpInfEq : pInf uL = pInf uR := by
    simp only [pInf_def, pInfOfParams_def, hΓeq, hPiEq]
  have hs_diff :
      specificEntropyState Cv uL - specificEntropyState Cv uR =
        Cv * (Real.log ζR - Real.log ζL) + (gamma uL - 1) * Cv * (Real.log ρR - Real.log ρL) := by
    rw [specificEntropyState_eq_log_zeta hCv huL, specificEntropyState_eq_log_zeta hCv huR, ← hgEq]
    ring
  have hlog_rho : ρHat * (Real.log ρR - Real.log ρL) = jump ρL ρR := by
    rw [jump_def, ← neg_sub (Real.log ρL) (Real.log ρR), mul_neg,
      Real.logarithmicMean_mul_sub_log hρL hρR]
    ring
  have hlog_zeta : ζHat * (Real.log ζR - Real.log ζL) = jump ζL ζR := by
    rw [jump_def, ← neg_sub (Real.log ζL) (Real.log ζR), mul_neg,
      Real.logarithmicMean_mul_sub_log hζL hζR]
    ring
  have hdot_expand :
      hEC Cv uL uR n ⬝ᵥ (entropyVars Cv uR - entropyVars Cv uL) =
        ρHat * (vBar ⬝ᵥ n) * (specificEntropyState Cv uL - specificEntropyState Cv uR -
            jump (ζL * (vL ⬝ᵥ vL) / 2) (ζR * (vR ⬝ᵥ vR) / 2)) +
          ρHat * (vBar ⬝ᵥ n) * (vBar ⬝ᵥ vecJump (ζL • vL) (ζR • vR)) +
          (ρBar * (gamma uL - 1) * (Cv / ζBar) - pInf uL) *
            (vecJump (ζL • vL) (ζR • vR) ⬝ᵥ n) -
          jump ζL ζR * ((Cv / ζHat + (vL ⬝ᵥ vR) / 2) * ρHat * (vBar ⬝ᵥ n) +
            (ρBar * (gamma uL - 1) * (Cv / ζBar)) * (vBar ⬝ᵥ n)) := by
    rw [dotProduct_state]
    simp only [density_sub, totalEnergy_sub, gammaParam_sub, piParam_sub, density_hEC,
      totalEnergy_hEC, gammaParam_hEC, piParam_hEC, density_entropyVars, totalEnergy_entropyVars,
      gammaParam_entropyVars, piParam_entropyVars, sub_zero, zero_mul, add_zero, ← hgEq,
      arithMean_self]
    have hmomDot :
        momentum (hEC Cv uL uR n) ⬝ᵥ momentum (entropyVars Cv uR - entropyVars Cv uL) =
          ρHat * (vBar ⬝ᵥ n) * (vBar ⬝ᵥ vecJump (ζL • vL) (ζR • vR)) +
            (ρBar * (gamma uL - 1) * (Cv / ζBar) - pInf uL) *
              (vecJump (ζL • vL) (ζR • vR) ⬝ᵥ n) := by
      simp only [dotProduct, momentum_sub, momentum_hEC, momentum_entropyVars, Pi.sub_apply,
        vecJump_def, Pi.smul_apply, smul_eq_mul, ← hgEq, ← hpInfEq, arithMean_self, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [ρHat, vBar, ζL, ζR, vL, vR]
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [ρBar, ζBar, ζL, ζR, vL, vR]
        ring
    rw [hmomDot, jump_def, jump_def]
    dsimp only [ρHat, ρBar, vBar, ζHat, ζBar, ζL, ζR, vL, vR]
    ring
  have h1 :
      ρHat * (vBar ⬝ᵥ n) * (specificEntropyState Cv uL - specificEntropyState Cv uR) =
        ρHat * (Cv / ζHat) * jump ζL ζR * (vBar ⬝ᵥ n) +
          (gamma uL - 1) * Cv * jump ρL ρR * (vBar ⬝ᵥ n) := by
    have hz : ρHat * (Cv * (Real.log ζR - Real.log ζL)) =
        ρHat * (Cv / ζHat) * (ζHat * (Real.log ζR - Real.log ζL)) := by
      field_simp [hζHat]
    calc
      ρHat * (vBar ⬝ᵥ n) * (specificEntropyState Cv uL - specificEntropyState Cv uR)
          = (vBar ⬝ᵥ n) * (ρHat * (Cv * (Real.log ζR - Real.log ζL))) +
              (gamma uL - 1) * Cv * (ρHat * (Real.log ρR - Real.log ρL)) * (vBar ⬝ᵥ n) := by
            rw [hs_diff]; ring
      _ = (vBar ⬝ᵥ n) * (ρHat * (Cv / ζHat) * jump ζL ζR) +
            (gamma uL - 1) * Cv * jump ρL ρR * (vBar ⬝ᵥ n) := by
            rw [hz, hlog_zeta, hlog_rho]
      _ = ρHat * (Cv / ζHat) * jump ζL ζR * (vBar ⬝ᵥ n) +
            (gamma uL - 1) * Cv * jump ρL ρR * (vBar ⬝ᵥ n) := by
            ring
  have h2 :
      (ρBar * (gamma uL - 1) * (Cv / ζBar)) * (vecJump (ζL • vL) (ζR • vR) ⬝ᵥ n) =
        (gamma uL - 1) * Cv * (ρBar * (vecJump vL vR ⬝ᵥ n)) +
          ρBar * (gamma uL - 1) * (Cv / ζBar) * jump ζL ζR * (vBar ⬝ᵥ n) := by
    rw [vecJump_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
    change (ρBar * (gamma uL - 1) * (Cv / ζBar)) *
        (ζBar * (vecJump vL vR ⬝ᵥ n) + jump ζL ζR * (vBar ⬝ᵥ n)) =
      (gamma uL - 1) * Cv * (ρBar * (vecJump vL vR ⬝ᵥ n)) +
        ρBar * (gamma uL - 1) * (Cv / ζBar) * jump ζL ζR * (vBar ⬝ᵥ n)
    field_simp [hζBar]
  have h3 :
      (gamma uL - 1) * Cv * (ρBar * (vecJump vL vR ⬝ᵥ n) + jump ρL ρR * (vBar ⬝ᵥ n)) =
        (gamma uL - 1) * Cv * (vecJump (ρL • vL) (ρR • vR) ⬝ᵥ n) := by
    rw [vecJump_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
    rfl
  have hkin := kinetic_energy_cancellation ζL ζR vL vR
  rw [hdot_expand, entropyPotential_purePhase hΓeq hPiEq n]
  linear_combination h1 + h2 + h3 + ρHat * (vBar ⬝ᵥ n) * hkin

private lemma fluxPotential_physFluxDot {d : ℕ} (Cv : ℝ) {w : Fin (d + 4) → ℝ}
    (hw : Admissible w) (n : Fin d → ℝ) :
    fluxPotential (fun x => physFluxDot x n) (fun x => entropyFluxVec Cv x ⬝ᵥ n)
      (entropyVars Cv) w = (fun dir => entropyPotential Cv w dir) ⬝ᵥ n := by
  rw [fluxPotential_apply, physFluxDot_def, dotProduct_sum, entropyFluxVec_def]
  change (∑ dir : Fin d, entropyVars Cv w ⬝ᵥ (n dir • physFlux dir w)) -
      (∑ dir : Fin d, entropyFlux Cv w dir * n dir) =
    ∑ dir : Fin d, entropyPotential Cv w dir * n dir
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun dir _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← entropyPotential_eq_dot_sub hw dir]
  ring

/-- Repaired Proposition 4.2 (`prop: chap 5 EC fluctuation flux`) packaged as
`NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux` on each pure-phase manifold
`{ u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = Π₀ }`. -/
theorem isEntropyConservativeFlux_hEC_purePhase {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    (Γ₀ pi₀ : ℝ) (n : Fin d → ℝ) :
    IsEntropyConservativeFlux
      {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
      (fun u => physFluxDot u n)
      (fun u => entropyFluxVec Cv u ⬝ᵥ n)
      (entropyVars Cv)
      (fun uL uR => hEC Cv uL uR n) := by
  let Ω₀ := {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
  refine (isEntropyConservativeFlux_iff Ω₀ (fun u => physFluxDot u n)
    (fun u => entropyFluxVec Cv u ⬝ᵥ n) (entropyVars Cv) (fun uL uR => hEC Cv uL uR n)).2
    ⟨?_, ?_, ?_⟩
  · exact (isConsistentFlux_hEC hCv n).mono (fun u hu => hu.1)
  · exact (isSymmetricFlux_hEC d Cv n).mono (fun u _ => Set.mem_univ u)
  · rintro u ⟨hu, hΓu, hPiu⟩ v ⟨hv, hΓv, hPiv⟩
    rw [mem_admissibleSet_iff] at hu hv
    rw [fluxPotential_physFluxDot Cv hu n, fluxPotential_physFluxDot Cv hv n]
    have hT := prop_EC_tadmor_purePhase hCv hv hu (hΓv.trans hΓu.symm) (hPiv.trans hPiu.symm) n
    have hsym : hEC Cv u v n = hEC Cv v u n :=
      isSymmetricFlux_hEC d Cv n u (Set.mem_univ _) v (Set.mem_univ _)
    rw [hsym, dotProduct_comm, hT]
    change (∑ dir : Fin d, (entropyPotential Cv u dir - entropyPotential Cv v dir) * n dir) =
      (∑ dir : Fin d, entropyPotential Cv u dir * n dir) -
        ∑ dir : Fin d, entropyPotential Cv v dir * n dir
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun dir _ => ?_
    ring

/-- Discrete entropy conservation relation eq. (25) (`Eqn: chap 3 entropy conserv defn nc`)
satisfied by `(fluctMinus (hEC Cv) dECMinus, fluctPlus (hEC Cv) dECPlus)` on pure phases. -/
theorem prop_EC_fluctuation_flux {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {uL uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huR : Admissible uR)
    (hΓeq : gammaParam uL = gammaParam uR) (hPiEq : piParam uL = piParam uR) (n : Fin d → ℝ) :
    entropyVars Cv uL ⬝ᵥ fluctMinus (hEC Cv) dECMinus uL uR n +
        entropyVars Cv uR ⬝ᵥ fluctPlus (hEC Cv) dECPlus uL uR n =
      (entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n := by
  have hdL : entropyVars Cv uL ⬝ᵥ dECMinus uL uR n = 0 := by
    rw [dECMinus_def, dotProduct_state]
    have hm : momentum (dCPMinus uL uR n) = 0 := by
      ext i; rw [dCPMinus_def, momentum_mkState]
    rw [hm, dotProduct_zero, dCPMinus_def]
    simp only [density_mkState, totalEnergy_mkState, gammaParam_mkState, piParam_mkState,
      gammaParam_entropyVars, piParam_entropyVars, mul_zero, zero_mul, add_zero]
  have hdR : entropyVars Cv uR ⬝ᵥ dECPlus uL uR n = 0 := by
    rw [dECPlus_def, dotProduct_state]
    have hm : momentum (dCPPlus uL uR n) = 0 := by
      ext i; rw [dCPPlus_def, momentum_mkState]
    rw [hm, dotProduct_zero, dCPPlus_def]
    simp only [density_mkState, totalEnergy_mkState, gammaParam_mkState, piParam_mkState,
      gammaParam_entropyVars, piParam_entropyVars, mul_zero, zero_mul, add_zero]
  have hpotL :
      entropyVars Cv uL ⬝ᵥ physFluxDot uL n - entropyFluxVec Cv uL ⬝ᵥ n =
        (fun dir => entropyPotential Cv uL dir) ⬝ᵥ n := by
    simpa [fluxPotential_apply] using fluxPotential_physFluxDot Cv huL n
  have hpotR :
      entropyVars Cv uR ⬝ᵥ physFluxDot uR n - entropyFluxVec Cv uR ⬝ᵥ n =
        (fun dir => entropyPotential Cv uR dir) ⬝ᵥ n := by
    simpa [fluxPotential_apply] using fluxPotential_physFluxDot Cv huR n
  have hT := prop_EC_tadmor_purePhase hCv huL huR hΓeq hPiEq n
  have hfluxL : entropyVars Cv uL ⬝ᵥ fluctMinus (hEC Cv) dECMinus uL uR n =
      entropyVars Cv uL ⬝ᵥ hEC Cv uL uR n - entropyVars Cv uL ⬝ᵥ physFluxDot uL n := by
    rw [fluctMinus_def, dotProduct_add, dotProduct_sub, hdL, add_zero]
  have hfluxR : entropyVars Cv uR ⬝ᵥ fluctPlus (hEC Cv) dECPlus uL uR n =
      entropyVars Cv uR ⬝ᵥ physFluxDot uR n - entropyVars Cv uR ⬝ᵥ hEC Cv uL uR n := by
    rw [fluctPlus_def, dotProduct_add, dotProduct_sub, hdR, add_zero]
  have hpotDiff :
      (fun dir => entropyPotential Cv uR dir - entropyPotential Cv uL dir) ⬝ᵥ n =
        (fun dir => entropyPotential Cv uR dir) ⬝ᵥ n -
          (fun dir => entropyPotential Cv uL dir) ⬝ᵥ n := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun dir _ => by ring
  have hqDiff :
      (entropyFluxVec Cv uR - entropyFluxVec Cv uL) ⬝ᵥ n =
        entropyFluxVec Cv uR ⬝ᵥ n - entropyFluxVec Cv uL ⬝ᵥ n := by
    rw [sub_dotProduct]
  have hdotEC :
      hEC Cv uL uR n ⬝ᵥ (entropyVars Cv uR - entropyVars Cv uL) =
        entropyVars Cv uR ⬝ᵥ hEC Cv uL uR n - entropyVars Cv uL ⬝ᵥ hEC Cv uL uR n := by
    rw [dotProduct_sub, dotProduct_comm (hEC Cv uL uR n), dotProduct_comm (hEC Cv uL uR n)]
  rw [hfluxL, hfluxR, hqDiff]
  linear_combination hpotR - hpotL - hT + hdotEC - hpotDiff

/-! ### Counterexamples to Literal Printed `hECPrinted` and `d ≥ 2` Proof Slip -/

/-- Counterexample witnessing that the literal printed flux `hECPrinted` (`main.tex:932–933`)
fails Tadmor's identity on an admissible 1D pure-phase pair (`Γ_L = Γ_R = 1`, `Π_L = Π_R = 0`,
`C_v = 1`, `ρ = 1`, `v_L = 1`, `v_R = -1`, `p_L = 1`, `p_R = 2`, `n = ![1]`). -/
theorem not_tadmor_hECPrinted :
    let uL : Fin 5 → ℝ := mkState 1 ![1] (3 / 2 : ℝ) 1 0
    let uR : Fin 5 → ℝ := mkState 1 ![-1] (5 / 2 : ℝ) 1 0
    let n : Fin 1 → ℝ := ![1]
    Admissible uL ∧ Admissible uR ∧ gammaParam uL = gammaParam uR ∧ piParam uL = piParam uR ∧
      hECPrinted 1 uL uR n ⬝ᵥ (entropyVars 1 uR - entropyVars 1 uL) ≠
        (fun dir => entropyPotential 1 uR dir - entropyPotential 1 uL dir) ⬝ᵥ n := by
  intro uL uR n
  have huL : Admissible uL := by
    refine admissible_iff.2 ⟨by simp [uL], ?_, by simp [uL], by simp [uL]⟩
    simp [uL, internalEnergyDensity_def, pInf_def, pInfOfParams_def]
    norm_num
  have huR : Admissible uR := by
    refine admissible_iff.2 ⟨by simp [uR], ?_, by simp [uR], by simp [uR]⟩
    simp [uR, internalEnergyDensity_def, pInf_def, pInfOfParams_def]
    norm_num
  have hvL : velocity uL = ![1] := by
    ext i; fin_cases i; simp [uL, velocity_def]
  have hvR : velocity uR = ![-1] := by
    ext i; fin_cases i; simp [uR, velocity_def]
  have hpL : pressure uL = 1 := by
    simp only [pressure_def, internalEnergyDensity_def, uL, density_mkState, momentum_mkState,
      totalEnergy_mkState, gammaParam_mkState, piParam_mkState, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    norm_num
  have hpR : pressure uR = 2 := by
    simp only [pressure_def, internalEnergyDensity_def, uR, density_mkState, momentum_mkState,
      totalEnergy_mkState, gammaParam_mkState, piParam_mkState, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    norm_num
  have hgL : gamma uL = 2 := by
    simp [gamma_def, gammaOfGamma_def, uL]; norm_num
  have hgR : gamma uR = 2 := by
    simp [gamma_def, gammaOfGamma_def, uR]; norm_num
  have hpInfL : pInf uL = 0 := by simp [pInf_def, pInfOfParams_def, uL]
  have hpInfR : pInf uR = 0 := by simp [pInf_def, pInfOfParams_def, uR]
  have hζL : zeta 1 uL = 1 := by
    rw [zeta_def, hgL, hpInfL, hpL]; simp [uL]; norm_num
  have hζR : zeta 1 uR = 1 / 2 := by
    rw [zeta_def, hgR, hpInfR, hpR]; simp [uR]; norm_num
  have hvBar : vecArithMean (velocity uL) (velocity uR) = 0 := by
    ext i; fin_cases i
    simp [vecArithMean_apply, arithMean_def, hvL, hvR]
  have hT := prop_EC_tadmor_purePhase (by norm_num : (0 : ℝ) < 1) huL huR
    (by simp [uL, uR]) (by simp [uL, uR]) n
  have hdiff :
      (hECPrinted 1 uL uR n - hEC 1 uL uR n) ⬝ᵥ (entropyVars 1 uR - entropyVars 1 uL) =
        -(1 / 4 : ℝ) := by
    have hρL : density uL = 1 := by simp [uL]
    have hρR : density uR = 1 := by simp [uR]
    have hvDot : vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n = 0 := by
      rw [hvBar, zero_dotProduct]
    have h0 : density (hECPrinted 1 uL uR n - hEC 1 uL uR n) = 0 := by
      simp [hECPrinted_def, hEC_def, hvDot]
    have hE : totalEnergy (hECPrinted 1 uL uR n - hEC 1 uL uR n) = 0 := by
      simp [hECPrinted_def, hEC_def, hvDot]
    have hG : gammaParam (hECPrinted 1 uL uR n - hEC 1 uL uR n) = 0 := by
      simp [hECPrinted_def, hEC_def]
    have hP : piParam (hECPrinted 1 uL uR n - hEC 1 uL uR n) = 0 := by
      simp [hECPrinted_def, hEC_def]
    have hM : momentum (hECPrinted 1 uL uR n - hEC 1 uL uR n) 0 = 1 / 6 := by
      simp only [momentum_sub, hECPrinted_def, hEC_def, momentum_mkState, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hvDot, mul_zero, zero_mul, zero_add, hρL, hρR, hgL, hgR,
        hpInfL, hpInfR, hζL, hζR, arithMean_def, n, Fin.isValue, Matrix.cons_val_zero]
      norm_num
    rw [dotProduct_state, dotProduct]
    simp only [h0, hE, hG, hP, zero_mul, add_zero, Fin.sum_univ_one, Fin.isValue,
      momentum_sub, momentum_entropyVars, hvL, hvR, hζL, hζR, Matrix.cons_val_zero]
    have hM' : momentum (hECPrinted 1 uL uR n) 0 - momentum (hEC 1 uL uR n) 0 = 1 / 6 := by
      simpa [momentum_sub] using hM
    rw [hM']
    norm_num
  refine ⟨huL, huR, by simp [uL, uR], by simp [uL, uR], ?_⟩
  intro heq
  have hzero :
      (hECPrinted 1 uL uR n - hEC 1 uL uR n) ⬝ᵥ (entropyVars 1 uR - entropyVars 1 uL) = 0 := by
    rw [sub_dotProduct, heq, hT, sub_self]
  linarith

/-- Witness for the 2D display slip in the proof of Proposition 4.2 (`main.tex:964`): in `d = 2`,
the miswritten factor `(vBar ⬝ᵥ vBar) * (vecJump (ζL • vL) (ζR • vR) ⬝ᵥ n)` does not equal the
actual momentum inner-product term `(vBar ⬝ᵥ n) * (vBar ⬝ᵥ vecJump (ζL • vL) (ζR • vR))` when
`vBar` and `n` are not collinear (`prop_EC_tadmor_purePhase` uses the true inner product). -/
theorem prop_EC_proof_slip_2d_ne :
    let vL : Fin 2 → ℝ := ![1, 0]
    let vR : Fin 2 → ℝ := ![1, 2]
    let n : Fin 2 → ℝ := ![1, 0]
    let vBar := vecArithMean vL vR
    (vBar ⬝ᵥ vBar) * (vecJump ((1 : ℝ) • vL) ((1 : ℝ) • vR) ⬝ᵥ n) ≠
      (vBar ⬝ᵥ n) * (vBar ⬝ᵥ vecJump ((1 : ℝ) • vL) ((1 : ℝ) • vR)) := by
  dsimp only
  rw [dotProduct, dotProduct, dotProduct, dotProduct]
  simp only [Fin.sum_univ_two, Fin.isValue, vecArithMean_apply, arithMean_def, vecJump_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end

end Papers.arxiv_2203_11184
