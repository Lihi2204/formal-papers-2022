module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
public import Papers.arxiv_2211_00932.KleinGordonSeparation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linear Confinement, Biconfluent Heun Reduction, and Vorticity-Energy Symmetries

Formalization of Section 4 and Appendix 6.1–6.2 of Omar Mustafa (`arXiv:2211.00932v2`,
`GodelPDM1.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Radial ODE (`e29`–`e30`), Heun Parameters (`e31`–`e33`), Spectral Equation (`e34`) &
   Vorticity-Energy Symmetries**: parameter definitions, `kgRadialODEReal` / `kgRadialODE`
   specialization (`B₀ = 0, g(r) = A r^υ, S(r) = κ r`), verbatim `(e32)` Heun parameter `γ'`,
   counterexamples and repairs for `(e34)` and `(e39)`–`(e41)`, and bidirectional
   `(Ω, ℒ) ↦ (-Ω, -ℒ)` and `(E, Ω) ↦ (-E, -Ω)` vorticity-energy symmetries of the linear
   confinement spectrum.
2. **Canonical Biconfluent Heun Bridge & `(e31)`–`(e32)` Solutions**: `kgHeunGauge`,
   `kgRadialODEReal_gauge_mul_comp`, `kgRadialODE_of_isBiconfluentHeunODESolOn`, concrete
   `SpecialFunctions.biconfluentHeun` solution `kgHeunSolutionE31` (positive branch
   `ω̃ = |ω̃| > 0`), `kgRadialODE_kgHeunSolutionE31`, and
   `kgOperatorE8Repaired_separatedAnsatz_kgHeunSolutionE31`.
3. **Recurrence & Polynomial Truncation Iff (`e35`–`e38-1`)**: `kgHeunCoeff`, `kgHeunPoly`,
   `kgHeunPoly_ode_residual`, `kgRadialODEReal_heunPoly_eq_zero_iff`, and `L²` `n = 1` witness
   `exists_kgHeunPoly_one_exact_sol`.
4. **Appendix 6.2 `n = 0` Truncation Refutations, Shifted-Oscillator Ground State (`Ae1`,
   `Ae11`–`Ae12`), Non-Vacuity & `κ = 0` Recovery**: `not_kgHeunPoly_zero_solves_e29` (`n = 0`
   Heun truncation fails `(e29)` for `m₀, κ ≠ 0`), `not_kgHeunRecurrenceE40Rep_zero_linConf`
   (`(e40)`/`(e41)` contradiction for `m₀, κ ≠ 0`), exact shifted-oscillator `L²` ground state
   `kgShiftedOscGroundU0` solving `(Ae1)` and the 4D separated Klein-Gordon PDE with finite
   nonzero amplitude `u₀(0) = η ≠ 0` at the `(e33)`/`(Ae12)` `n_r = 0` eigenvalue, parameter
   non-vacuity witnesses, and `κ = 0` recovery (`e14`–`e19`).

## Source correspondence (`GodelPDM1.tex`, `arXiv:2211.00932v2`)

* `e29`–`e30` (`L447-458`): `kgRadialODEReal_linearConfinement`, `kgRadialODE_linearConfinement`.
* `e31`–`e32` (`L461-476`): `kgBHEAlphaPrime`, `kgBHEBetaPrime`, `kgBHEGammaPrime`,
  `kgHeunGauge`, `kgRadialODE_of_isBiconfluentHeunODESolOn`, `kgHeunSolutionE31`,
  `biconfluentHeun_comp_div_sqrt_two_sol`, `kgRadialODE_kgHeunSolutionE31`,
  `kgOperatorE8Repaired_separatedAnsatz_kgHeunSolutionE31`.
* `e33` (`L481-487`): `kgBHEGammaPrime_eq_truncation_iff`, `kgLinConfE33_iff_spectrumRep`.
* `e34` (`L489-494`, correlations `L504-508`): `kgLinConfSpectrumLitRHS_*`,
  `kgLinConfSpectrumRepRHS_*`, `kgLinConfSpectrumRep_vorticity_L_symmetry`,
  `kgLinConfSpectrumRep_vorticity_energy_symmetry`, `kgLinConfSpectrumLit_vorticity_L_symmetry`,
  `kgLinConfSpectrumLit_vorticity_energy_symmetry`.
* `Ae1` (`L525-528`), `Ae11`–`Ae12` (`L577-589`): `kgLinConfEta`, `kgLinConfBigLambdaTilde`,
  `kgRadialODEReal_shifted_oscillator_unshifted`, `kgRadialODEReal_shifted_oscillator`,
  `kgShiftedOscGroundU0`, `kgShiftedOscGroundU0_exact_sol`,
  `kgShiftedOscGroundU0_nonzero_at_origin`, `kgOperatorE8Repaired_kgShiftedOscGroundU0_eq_zero`.
* `e35`–`e37` (`L611-633`): `kgHeunCoeff`, `kgHeunPoly`, `kgHeunPoly_ode_residual`,
  `kgHeunPoly_solves_biconfluentHeun`.
* `e38`, `e38-1` (`L635-650`): `kgRadialODEReal_heunPoly_eq_zero_iff`,
  `exists_kgHeunPoly_one_exact_sol`, `not_kgHeunPoly_zero_solves_e29`,
  `kgRadialODEReal_heunPoly_zero_at_one_ne_zero`.
* `e39`, `e40`, `e41` (`L653-672`): `kgHeunRecurrenceE39Lit_ne_e36_witness`,
  `kgHeunRecurrenceE40Lit_ne_e36_witness`, `kgHeunRecurrenceE41Lit`,
  `kgHeunRecurrenceE41_of_e40Rep`, `not_kgHeunRecurrenceE40Rep_zero_linConf`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2211_00932

/-! ### 1. Linear Confinement Parameters, Radial ODE Specialization, and Algebraic Repairs -/

/-- Effective squared oscillator frequency for linear confinement: `(Ω E)² + κ²`. -/
def kgLinConfOmegaSq (Ω E κ : ℝ) : ℝ := (Ω * E) ^ 2 + κ ^ 2

theorem kgLinConfOmegaSq_def (Ω E κ : ℝ) :
    kgLinConfOmegaSq Ω E κ = (Ω * E) ^ 2 + κ ^ 2 := by rfl

theorem kgLinConfOmegaSq_nonneg (Ω E κ : ℝ) : 0 ≤ kgLinConfOmegaSq Ω E κ := by
  rw [kgLinConfOmegaSq_def]; positivity

theorem kgLinConfOmegaSq_pos_of_kappa_ne_zero {Ω E κ : ℝ} (hκ : κ ≠ 0) :
    0 < kgLinConfOmegaSq Ω E κ := by rw [kgLinConfOmegaSq_def]; positivity

/-- Effective frequency magnitude `√((Ω E)² + κ²)`. -/
def kgLinConfOmegaAbs (Ω E κ : ℝ) : ℝ := Real.sqrt (kgLinConfOmegaSq Ω E κ)

theorem kgLinConfOmegaAbs_def (Ω E κ : ℝ) :
    kgLinConfOmegaAbs Ω E κ = Real.sqrt (kgLinConfOmegaSq Ω E κ) := by rfl

theorem kgLinConfOmegaAbs_nonneg (Ω E κ : ℝ) : 0 ≤ kgLinConfOmegaAbs Ω E κ := Real.sqrt_nonneg _

theorem kgLinConfOmegaAbs_sq (Ω E κ : ℝ) :
    kgLinConfOmegaAbs Ω E κ ^ 2 = kgLinConfOmegaSq Ω E κ := by
  rw [kgLinConfOmegaAbs_def, Real.sq_sqrt (kgLinConfOmegaSq_nonneg Ω E κ)]

theorem kgLinConfOmegaAbs_pos_of_kappa_ne_zero {Ω E κ : ℝ} (hκ : κ ≠ 0) :
    0 < kgLinConfOmegaAbs Ω E κ := Real.sqrt_pos.mpr (kgLinConfOmegaSq_pos_of_kappa_ne_zero hκ)

/-- Effective angular momentum magnitude `√(ℒ² + υ² / 16)` for power-law PDM multiplier. -/
def kgLinConfLtildeAbs (ℒ υ : ℝ) : ℝ := Real.sqrt (ℒ ^ 2 + υ ^ 2 / 16)

theorem kgLinConfLtildeAbs_def (ℒ υ : ℝ) :
    kgLinConfLtildeAbs ℒ υ = Real.sqrt (ℒ ^ 2 + υ ^ 2 / 16) := by rfl

theorem kgLinConfLtildeAbs_nonneg (ℒ υ : ℝ) : 0 ≤ kgLinConfLtildeAbs ℒ υ := Real.sqrt_nonneg _

theorem kgLinConfLtildeAbs_sq (ℒ υ : ℝ) : kgLinConfLtildeAbs ℒ υ ^ 2 = ℒ ^ 2 + υ ^ 2 / 16 := by
  rw [kgLinConfLtildeAbs_def]; exact Real.sq_sqrt (by positivity)

/-- Linear confinement coupling parameter `2 m₀ κ`. -/
def kgLinConfKappaTilde (m₀ κ : ℝ) : ℝ := 2 * m₀ * κ

theorem kgLinConfKappaTilde_def (m₀ κ : ℝ) : kgLinConfKappaTilde m₀ κ = 2 * m₀ * κ := by rfl

/-- Spectral shift parameter `E² - 2 Ω E ℒ - (k² + m₀²)` in linear confinement. -/
def kgLinConfLambdaGrave (E Ω k m₀ ℒ : ℝ) : ℝ := E ^ 2 - 2 * Ω * E * ℒ - (k ^ 2 + m₀ ^ 2)

theorem kgLinConfLambdaGrave_def (E Ω k m₀ ℒ : ℝ) :
    kgLinConfLambdaGrave E Ω k m₀ ℒ = E ^ 2 - 2 * Ω * E * ℒ - (k ^ 2 + m₀ ^ 2) := by rfl

/-- Reduced Heun spectral parameter `λ_grave + κ̃² / (4 ω̃²) - 2 |ω̃| (1 + |L̃|)`. -/
def kgLinConfLambdaTilde (lamGrave kappaTilde omegaSq ltildeAbs : ℝ) : ℝ :=
  lamGrave + kappaTilde ^ 2 / (4 * omegaSq) - 2 * Real.sqrt omegaSq * (1 + ltildeAbs)

theorem kgLinConfLambdaTilde_def (lamGrave kappaTilde omegaSq ltildeAbs : ℝ) :
    kgLinConfLambdaTilde lamGrave kappaTilde omegaSq ltildeAbs =
      lamGrave + kappaTilde ^ 2 / (4 * omegaSq) - 2 * Real.sqrt omegaSq * (1 + ltildeAbs) := by rfl

private lemma kgEffPotentialM_powerLaw_of_pos {A υ r : ℝ} (hA : A ≠ 0) (hr : 0 < r) :
    kgEffPotentialM (fun s ↦ A * s ^ υ) r = (υ ^ 2 / 16) / r ^ 2 := by
  have hd1 : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t ↦ A * t ^ υ) (A * (υ * s ^ (υ - 1))) s :=
    fun _ hs ↦ (Real.hasDerivAt_rpow_const (p := υ) (Or.inl hs.ne')).const_mul A
  have hd2 : HasDerivAt (fun t ↦ A * (υ * t ^ (υ - 1))) (A * υ * ((υ - 1) * r ^ (υ - 2))) r := by
    simpa [show υ - 1 - 1 = υ - 2 by ring, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := υ - 1) (Or.inl hr.ne')).const_mul (A * υ)
  rw [kgEffPotentialM_apply, (hd1 r hr).deriv, (hd2.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun s hs ↦ (hd1 s hs).deriv)).deriv,
    Real.rpow_sub hr, Real.rpow_one, Real.rpow_sub hr, Real.rpow_two]
  field_simp [hA, hr.ne', (Real.rpow_pos_of_pos hr υ).ne']; ring

/-- Exact specialization of the real radial Klein-Gordon ODE to zero external magnetic field,
power-law PDM `g(s) = A s^υ` (`A ≠ 0`), and linear Lorentz scalar potential `S(s) = κ s`. -/
theorem kgRadialODEReal_linearConfinement (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ r : ℝ} (hA : A ≠ 0) (hr : 0 < r) (R : ℝ → ℝ) :
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s) R r =
      deriv (deriv R) r +
        (-(kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ ^ 2 - 1 / 4) / r ^ 2 -
          kgLinConfOmegaSq Ω E κ * r ^ 2 - 2 * m₀ * κ * r +
          kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r := by
  rw [kgRadialODEReal_apply, kgEffPotentialM_powerLaw_of_pos hA hr, kgEffFreqSq_def,
    kgSpectralLambda_def, kgLinConfLtildeAbs_sq, kgLinConfOmegaSq_def, kgLinConfLambdaGrave_def]
  field_simp [hr.ne']; ring

/-- Complex-valued radial Klein-Gordon ODE specialization to linear confinement. -/
theorem kgRadialODE_linearConfinement (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ r : ℝ} (hA : A ≠ 0) (hr : 0 < r) (R : ℝ → ℂ) :
    kgRadialODE α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s) R r =
      deriv (deriv R) r +
        (((-(kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ ^ 2 - 1 / 4) / r ^ 2 -
          kgLinConfOmegaSq Ω E κ * r ^ 2 - 2 * m₀ * κ * r +
          kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) : ℝ) : ℂ) * R r := by
  rw [kgRadialODE_apply, kgEffPotentialM_powerLaw_of_pos hA hr, kgEffFreqSq_def,
    kgSpectralLambda_def, kgLinConfLtildeAbs_sq, kgLinConfOmegaSq_def, kgLinConfLambdaGrave_def]
  congr 2; norm_cast; field_simp [hr.ne']; ring

/-- Biconfluent Heun parameter `α' = 2 |L̃|`. -/
def kgBHEAlphaPrime (ltildeAbs : ℝ) : ℝ := 2 * ltildeAbs

theorem kgBHEAlphaPrime_def (ltildeAbs : ℝ) : kgBHEAlphaPrime ltildeAbs = 2 * ltildeAbs := by rfl

/-- Biconfluent Heun parameter `β' = κ̃ / |ω̃|^(3/2)`. -/
def kgBHEBetaPrime (kappaTilde omegaAbs : ℝ) : ℝ := kappaTilde / omegaAbs ^ (3 / 2 : ℝ)

theorem kgBHEBetaPrime_def (kappaTilde omegaAbs : ℝ) :
    kgBHEBetaPrime kappaTilde omegaAbs = kappaTilde / omegaAbs ^ (3 / 2 : ℝ) := by rfl

/-- Biconfluent Heun parameter `γ' = λ_grave / |ω̃| + κ̃² / (4 |ω̃|³)`. -/
def kgBHEGammaPrime (lamGrave kappaTilde omegaAbs : ℝ) : ℝ :=
  lamGrave / omegaAbs + kappaTilde ^ 2 / (4 * omegaAbs ^ 3)

theorem kgBHEGammaPrime_def (lamGrave kappaTilde omegaAbs : ℝ) : kgBHEGammaPrime lamGrave kappaTilde
    omegaAbs = lamGrave / omegaAbs + kappaTilde ^ 2 / (4 * omegaAbs ^ 3) := by rfl

/-- `γ'` satisfies `γ' - 2 (1 + |L̃|) = λ̃ / |ω̃|` for `0 < |ω̃|`. -/
theorem kgBHEGammaPrime_sub_eq_lambdaTilde_div {lamGrave kappaTilde omegaAbs ltildeAbs : ℝ}
    (hω : 0 < omegaAbs) :
    kgBHEGammaPrime lamGrave kappaTilde omegaAbs - 2 * (1 + ltildeAbs) =
      kgLinConfLambdaTilde lamGrave kappaTilde (omegaAbs ^ 2) ltildeAbs / omegaAbs := by
  rw [kgBHEGammaPrime_def, kgLinConfLambdaTilde_def, Real.sqrt_sq hω.le]; field_simp [hω.ne']

/-- Heun polynomial truncation `γ' = 2(n + 1) + 2|L̃|` is equivalent to
`λ_grave = 2 |ω̃| (n + |L̃| + 1) - κ̃² / (4 |ω̃|²)` for `0 < |ω̃|`. -/
theorem kgBHEGammaPrime_eq_truncation_iff {lamGrave kappaTilde omegaAbs ltildeAbs : ℝ} {n : ℕ}
    (hω : 0 < omegaAbs) :
    kgBHEGammaPrime lamGrave kappaTilde omegaAbs =
        2 * ((n : ℝ) + 1) + kgBHEAlphaPrime ltildeAbs ↔
      lamGrave = 2 * omegaAbs * ((n : ℝ) + ltildeAbs + 1) -
        kappaTilde ^ 2 / (4 * omegaAbs ^ 2) := by
  rw [kgBHEGammaPrime_def, kgBHEAlphaPrime_def]
  constructor <;> (intro h; field_simp [hω.ne'] at h ⊢; linarith)

/-- Literal typeset spectral RHS using `|ℒ|` and dividing by `Ω² E²`. -/
def kgLinConfSpectrumLitRHS (Ω E κ m₀ ℒ : ℝ) (n_r : ℕ) : ℝ :=
  2 * |Ω * E| * Real.sqrt (1 + κ ^ 2 / (Ω ^ 2 * E ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) -
    m₀ ^ 2 * κ ^ 2 / (Ω ^ 2 * E ^ 2 + κ ^ 2)

theorem kgLinConfSpectrumLitRHS_def (Ω E κ m₀ ℒ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r =
      2 * |Ω * E| * Real.sqrt (1 + κ ^ 2 / (Ω ^ 2 * E ^ 2)) * (2 * (n_r : ℝ) + |ℒ| + 1) -
        m₀ ^ 2 * κ ^ 2 / (Ω ^ 2 * E ^ 2 + κ ^ 2) := by rfl

/-- Repaired linear-confinement spectral RHS using `|L̃|` and `√((Ω E)² + κ²)`. -/
def kgLinConfSpectrumRepRHS (Ω E κ m₀ ℒ υ : ℝ) (n_r : ℕ) : ℝ :=
  2 * Real.sqrt ((Ω * E) ^ 2 + κ ^ 2) * (2 * (n_r : ℝ) + kgLinConfLtildeAbs ℒ υ + 1) -
    m₀ ^ 2 * κ ^ 2 / ((Ω * E) ^ 2 + κ ^ 2)

theorem kgLinConfSpectrumRepRHS_def (Ω E κ m₀ ℒ υ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r =
      2 * Real.sqrt ((Ω * E) ^ 2 + κ ^ 2) * (2 * (n_r : ℝ) + kgLinConfLtildeAbs ℒ υ + 1) -
        m₀ ^ 2 * κ ^ 2 / ((Ω * E) ^ 2 + κ ^ 2) := by rfl

/-- Counterexample: when `υ = 4`, the literal spectral RHS omits `υ²/16`. -/
theorem kgLinConfSpectrumLitRHS_ne_rep_upsilon_witness :
    kgLinConfSpectrumLitRHS 1 1 1 1 0 0 ≠ kgLinConfSpectrumRepRHS 1 1 1 1 0 4 0 := by
  rw [kgLinConfSpectrumLitRHS_def, kgLinConfSpectrumRepRHS_def, kgLinConfLtildeAbs_def]
  norm_num [Real.sqrt_eq_zero']

/-- Counterexample: when `Ω E = 0, κ = 1`, the literal spectral RHS collapses to `-1`. -/
theorem kgLinConfSpectrumLitRHS_ne_rep_omega_zero_witness :
    kgLinConfSpectrumLitRHS 0 1 1 1 0 0 ≠ kgLinConfSpectrumRepRHS 0 1 1 1 0 0 0 := by
  rw [kgLinConfSpectrumLitRHS_def, kgLinConfSpectrumRepRHS_def, kgLinConfLtildeAbs_def]; norm_num

/-- Sharp algebraic equivalence between unfactored and repaired spectral equations (`0 < ω̃²`). -/
theorem kgLinConfE33_iff_spectrumRep {E Ω k m₀ ℒ κ υ : ℝ} {n_r : ℕ}
    (hω : 0 < kgLinConfOmegaSq Ω E κ) :
    kgLinConfLambdaGrave E Ω k m₀ ℒ =
        2 * kgLinConfOmegaAbs Ω E κ * (2 * (n_r : ℝ) + kgLinConfLtildeAbs ℒ υ + 1) -
          kgLinConfKappaTilde m₀ κ ^ 2 / (4 * kgLinConfOmegaSq Ω E κ) ↔
      kgLinConfLambdaGrave E Ω k m₀ ℒ = kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r := by
  rw [kgLinConfSpectrumRepRHS_def, kgLinConfOmegaAbs_def, kgLinConfOmegaSq_def,
    kgLinConfKappaTilde_def]
  have hω0 : (Ω * E) ^ 2 + κ ^ 2 ≠ 0 := (kgLinConfOmegaSq_def Ω E κ ▸ hω).ne'
  rw [show (2 * m₀ * κ) ^ 2 / (4 * ((Ω * E) ^ 2 + κ ^ 2)) =
    m₀ ^ 2 * κ ^ 2 / ((Ω * E) ^ 2 + κ ^ 2) by field_simp [hω0]; ring]

/-- Repaired spectral RHS agrees with literal spectral RHS whenever `Ω E ≠ 0` and `υ = 0`. -/
theorem kgLinConfSpectrumRepRHS_eq_lit_of_omega_ne_zero {Ω E κ m₀ ℒ : ℝ} {n_r : ℕ}
    (hΩE : Ω * E ≠ 0) :
    kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ 0 n_r = kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r := by
  obtain ⟨hΩ, hE⟩ := mul_ne_zero_iff.mp hΩE
  rw [kgLinConfSpectrumRepRHS_def, kgLinConfSpectrumLitRHS_def, kgLinConfLtildeAbs_def,
    show Real.sqrt (ℒ ^ 2 + 0 ^ 2 / 16) = |ℒ| by simp [Real.sqrt_sq_eq_abs],
    show Real.sqrt ((Ω * E) ^ 2 + κ ^ 2) = |Ω * E| * Real.sqrt (1 + κ ^ 2 / (Ω ^ 2 * E ^ 2)) by
      rw [← Real.sqrt_sq_eq_abs (Ω * E), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hΩ, hE]]; ring

/-- Invariance of `λ_grave` under simultaneous vorticity and angular-momentum reversal
`(Ω, ℒ) ↦ (-Ω, -ℒ)`. -/
theorem kgLinConfLambdaGrave_neg_omega_neg_L (E Ω k m₀ ℒ : ℝ) :
    kgLinConfLambdaGrave E (-Ω) k m₀ (-ℒ) = kgLinConfLambdaGrave E Ω k m₀ ℒ := by
  rw [kgLinConfLambdaGrave_def, kgLinConfLambdaGrave_def]; ring

/-- Invariance of the repaired spectral RHS under `(Ω, ℒ) ↦ (-Ω, -ℒ)`. -/
theorem kgLinConfSpectrumRepRHS_neg_omega_neg_L (Ω E κ m₀ ℒ υ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumRepRHS (-Ω) E κ m₀ (-ℒ) υ n_r =
      kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r := by
  rw [kgLinConfSpectrumRepRHS_def, kgLinConfSpectrumRepRHS_def,
    kgLinConfLtildeAbs_def, kgLinConfLtildeAbs_def]; ring_nf

/-- Invariance of the literal spectral RHS under `(Ω, ℒ) ↦ (-Ω, -ℒ)`. -/
theorem kgLinConfSpectrumLitRHS_neg_omega_neg_L (Ω E κ m₀ ℒ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumLitRHS (-Ω) E κ m₀ (-ℒ) n_r =
      kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r := by
  rw [kgLinConfSpectrumLitRHS_def, kgLinConfSpectrumLitRHS_def, neg_mul, abs_neg, abs_neg, neg_sq]

/-- Vorticity-angular-momentum correlation for the repaired linear-confinement spectrum:
the spectral condition at `(E, Ω, ℒ)` is equivalent to that at `(E, -Ω, -ℒ)`, capturing
`E_{+,Ω_+}|_{ℒ = ∓|ℒ|} = E_{+,Ω_-}|_{ℒ = ±|ℒ|}` and
`E_{-,Ω_+}|_{ℒ = ∓|ℒ|} = E_{-,Ω_-}|_{ℒ = ±|ℒ|}`. -/
theorem kgLinConfSpectrumRep_vorticity_L_symmetry (E Ω k m₀ ℒ κ υ : ℝ) (n_r : ℕ) :
    (kgLinConfLambdaGrave E Ω k m₀ ℒ = kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r) ↔
      (kgLinConfLambdaGrave E (-Ω) k m₀ (-ℒ) = kgLinConfSpectrumRepRHS (-Ω) E κ m₀ (-ℒ) υ n_r)
    := by rw [kgLinConfLambdaGrave_neg_omega_neg_L, kgLinConfSpectrumRepRHS_neg_omega_neg_L]

/-- Vorticity-angular-momentum correlation for the literal linear-confinement spectrum:
the spectral condition at `(E, Ω, ℒ)` is equivalent to that at `(E, -Ω, -ℒ)`. -/
theorem kgLinConfSpectrumLit_vorticity_L_symmetry (E Ω k m₀ ℒ κ : ℝ) (n_r : ℕ) :
    (kgLinConfLambdaGrave E Ω k m₀ ℒ = kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r) ↔
      (kgLinConfLambdaGrave E (-Ω) k m₀ (-ℒ) = kgLinConfSpectrumLitRHS (-Ω) E κ m₀ (-ℒ) n_r)
    := by rw [kgLinConfLambdaGrave_neg_omega_neg_L, kgLinConfSpectrumLitRHS_neg_omega_neg_L]

/-- Invariance of `λ_grave` under simultaneous energy and vorticity reversal
`(E, Ω) ↦ (-E, -Ω)`. -/
theorem kgLinConfLambdaGrave_neg_E_neg_omega (E Ω k m₀ ℒ : ℝ) :
    kgLinConfLambdaGrave (-E) (-Ω) k m₀ ℒ = kgLinConfLambdaGrave E Ω k m₀ ℒ := by
  rw [kgLinConfLambdaGrave_def, kgLinConfLambdaGrave_def]; ring

/-- Invariance of the repaired spectral RHS under `(E, Ω) ↦ (-E, -Ω)`. -/
theorem kgLinConfSpectrumRepRHS_neg_omega_neg_E (Ω E κ m₀ ℒ υ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumRepRHS (-Ω) (-E) κ m₀ ℒ υ n_r =
      kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r := by
  rw [kgLinConfSpectrumRepRHS_def, kgLinConfSpectrumRepRHS_def]; ring_nf

/-- Invariance of the literal spectral RHS under `(E, Ω) ↦ (-E, -Ω)`. -/
theorem kgLinConfSpectrumLitRHS_neg_omega_neg_E (Ω E κ m₀ ℒ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumLitRHS (-Ω) (-E) κ m₀ ℒ n_r =
      kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r := by
  rw [kgLinConfSpectrumLitRHS_def, kgLinConfSpectrumLitRHS_def, neg_mul_neg, neg_sq, neg_sq]

/-- Vorticity-energy charge-conjugation symmetry for the repaired linear-confinement spectrum:
the spectral condition at `(E, Ω, ℒ)` is equivalent to that at `(-E, -Ω, ℒ)`, capturing
`E_{+,Ω_+} = -E_{-,Ω_-}` and `E_{-,Ω_+} = -E_{+,Ω_-}`. -/
theorem kgLinConfSpectrumRep_vorticity_energy_symmetry (E Ω k m₀ ℒ κ υ : ℝ) (n_r : ℕ) :
    (kgLinConfLambdaGrave E Ω k m₀ ℒ = kgLinConfSpectrumRepRHS Ω E κ m₀ ℒ υ n_r) ↔
      (kgLinConfLambdaGrave (-E) (-Ω) k m₀ ℒ = kgLinConfSpectrumRepRHS (-Ω) (-E) κ m₀ ℒ υ n_r)
    := by rw [kgLinConfLambdaGrave_neg_E_neg_omega, kgLinConfSpectrumRepRHS_neg_omega_neg_E]

/-- Vorticity-energy charge-conjugation symmetry for the literal linear-confinement spectrum:
the spectral condition at `(E, Ω, ℒ)` is equivalent to that at `(-E, -Ω, ℒ)`. -/
theorem kgLinConfSpectrumLit_vorticity_energy_symmetry (E Ω k m₀ ℒ κ : ℝ) (n_r : ℕ) :
    (kgLinConfLambdaGrave E Ω k m₀ ℒ = kgLinConfSpectrumLitRHS Ω E κ m₀ ℒ n_r) ↔
      (kgLinConfLambdaGrave (-E) (-Ω) k m₀ ℒ = kgLinConfSpectrumLitRHS (-Ω) (-E) κ m₀ ℒ n_r)
    := by rw [kgLinConfLambdaGrave_neg_E_neg_omega, kgLinConfSpectrumLitRHS_neg_omega_neg_E]

/-- Three-term Heun recurrence indexed by `j : ℕ`. -/
def kgHeunRecurrenceE36 (ltildeAbs A₁ lamNorm : ℝ) (A : ℕ → ℝ) (j : ℕ) : Prop :=
  A (j + 2) * (((j : ℝ) + 2) * ((j : ℝ) + 2 * ltildeAbs + 2)) =
    A (j + 1) * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 3)) + A j * (2 * (j : ℝ) - lamNorm)

theorem kgHeunRecurrenceE36_def (ltildeAbs A₁ lamNorm : ℝ) (A : ℕ → ℝ) (j : ℕ) :
    kgHeunRecurrenceE36 ltildeAbs A₁ lamNorm A j =
      (A (j + 2) * (((j : ℝ) + 2) * ((j : ℝ) + 2 * ltildeAbs + 2)) =
        A (j + 1) * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 3)) +
          A j * (2 * (j : ℝ) - lamNorm)) := by rfl

/-- Literal typeset shifted recurrence with extraneous factor `|ω̃|`. -/
def kgHeunRecurrenceE39Lit (ltildeAbs A₁ omegaAbs : ℝ) (n : ℕ) (A : ℤ → ℝ) (j : ℕ) : Prop :=
  A ((j : ℤ) + 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2 * ltildeAbs + 1)) =
    A j * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 1)) +
      A ((j : ℤ) - 1) * (2 * omegaAbs * ((j : ℝ) - 1 - (n : ℝ)))

theorem kgHeunRecurrenceE39Lit_def (ltildeAbs A₁ omegaAbs : ℝ) (n : ℕ) (A : ℤ → ℝ) (j : ℕ) :
    kgHeunRecurrenceE39Lit ltildeAbs A₁ omegaAbs n A j =
      (A ((j : ℤ) + 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2 * ltildeAbs + 1)) =
        A j * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 1)) +
          A ((j : ℤ) - 1) * (2 * omegaAbs * ((j : ℝ) - 1 - (n : ℝ)))) := by rfl

/-- Repaired shifted recurrence without the extraneous `|ω̃|` factor. -/
def kgHeunRecurrenceE39Rep (ltildeAbs A₁ : ℝ) (n : ℕ) (A : ℤ → ℝ) (j : ℕ) : Prop :=
  A ((j : ℤ) + 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2 * ltildeAbs + 1)) =
    A j * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 1)) +
      A ((j : ℤ) - 1) * (2 * ((j : ℝ) - 1 - (n : ℝ)))

theorem kgHeunRecurrenceE39Rep_def (ltildeAbs A₁ : ℝ) (n : ℕ) (A : ℤ → ℝ) (j : ℕ) :
    kgHeunRecurrenceE39Rep ltildeAbs A₁ n A j =
      (A ((j : ℤ) + 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2 * ltildeAbs + 1)) =
        A j * (A₁ * (2 * (j : ℝ) + 2 * ltildeAbs + 1)) +
          A ((j : ℤ) - 1) * (2 * ((j : ℝ) - 1 - (n : ℝ)))) := by rfl

/-- Literal truncation boundary relation with extraneous `|ω̃|`. -/
def kgHeunRecurrenceE40Lit (ltildeAbs A₁ omegaAbs : ℝ) (n : ℕ) (A : ℤ → ℝ) : Prop :=
  A n * (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 1)) = 2 * omegaAbs * A ((n : ℤ) - 1)

theorem kgHeunRecurrenceE40Lit_def (ltildeAbs A₁ omegaAbs : ℝ) (n : ℕ) (A : ℤ → ℝ) :
    kgHeunRecurrenceE40Lit ltildeAbs A₁ omegaAbs n A =
      (A n * (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 1)) = 2 * omegaAbs * A ((n : ℤ) - 1)) := by rfl

/-- Repaired truncation boundary relation without the extraneous `|ω̃|` factor. -/
def kgHeunRecurrenceE40Rep (ltildeAbs A₁ : ℝ) (n : ℕ) (A : ℤ → ℝ) : Prop :=
  A n * (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 1)) = 2 * A ((n : ℤ) - 1)

theorem kgHeunRecurrenceE40Rep_def (ltildeAbs A₁ : ℝ) (n : ℕ) (A : ℤ → ℝ) :
    kgHeunRecurrenceE40Rep ltildeAbs A₁ n A =
      (A n * (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 1)) = 2 * A ((n : ℤ) - 1)) := by rfl

/-- Counterexample: at `|ω̃| = 2, n = 1, j = 1`, literal `(e39)` fails `(e36)`. -/
theorem kgHeunRecurrenceE39Lit_ne_e36_witness :
    let A : ℤ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 1 / 3 else 0
    kgHeunRecurrenceE36 (1 / 2) 1 (4 / 2) (fun j ↦ A j) 0 ∧
      ¬ kgHeunRecurrenceE39Lit (1 / 2) 1 2 1 A 1 := by
  intro A; refine ⟨?_, ?_⟩ <;>
    [rw [kgHeunRecurrenceE36_def]; rw [kgHeunRecurrenceE39Lit_def]] <;> (simp only [A]; norm_num)

/-- Counterexample: at `|ω̃| = 2, n = 1`, literal `(e40)` fails `(e36)` at `A₂ = 0`. -/
theorem kgHeunRecurrenceE40Lit_ne_e36_witness :
    let A : ℤ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 1 / Real.sqrt 2 else 0
    kgHeunRecurrenceE36 (1 / 2) (1 / Real.sqrt 2) (4 / 2) (fun j ↦ A j) 0 ∧
      ¬ kgHeunRecurrenceE40Lit (1 / 2) (1 / Real.sqrt 2) 2 1 A := by
  intro A; refine ⟨?_, ?_⟩ <;> [rw [kgHeunRecurrenceE36_def]; rw [kgHeunRecurrenceE40Lit_def]] <;>
    (simp only [A]; norm_num; ring_nf; norm_num)

/-- Repaired shifted recurrence at `j + 1` is equivalent to `(e36)` at `j` for `λ̃ = 2 |ω̃| n`. -/
theorem kgHeunRecurrenceE39Rep_iff_e36 {ltildeAbs A₁ omegaAbs : ℝ} (hω : omegaAbs ≠ 0) (n j : ℕ)
    (A : ℤ → ℝ) :
    kgHeunRecurrenceE39Rep ltildeAbs A₁ n A (j + 1) ↔
      kgHeunRecurrenceE36 ltildeAbs A₁ ((2 * omegaAbs * (n : ℝ)) / omegaAbs)
        (fun k ↦ A k) j := by
  rw [kgHeunRecurrenceE39Rep_def, kgHeunRecurrenceE36_def,
    show 2 * omegaAbs * (n : ℝ) / omegaAbs = 2 * (n : ℝ) by field_simp [hω],
    show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
    show (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 by push_cast; ring]
  constructor <;> intro h <;> linarith

/-- Setting `A (n + 1) = 0` in repaired `(e39)` at `j = n` yields repaired `(e40)` (`n ≥ 0`). -/
theorem kgHeunRecurrenceE40Rep_of_e39Rep {ltildeAbs A₁ : ℝ} {n : ℕ} {A : ℤ → ℝ}
    (hrec : kgHeunRecurrenceE39Rep ltildeAbs A₁ n A n) (hzero : A ((n : ℤ) + 1) = 0) :
    kgHeunRecurrenceE40Rep ltildeAbs A₁ n A := by
  rw [kgHeunRecurrenceE39Rep_def, hzero, zero_mul] at hrec
  rw [kgHeunRecurrenceE40Rep_def]; linarith

/-- Literal typeset `n = 0` boundary relation dropping `A₁` on the LHS and retaining `|ω̃|` on
the RHS: `A₀ (1 + 2 |L̃|) = 2 |ω̃| A_{-1}`. -/
def kgHeunRecurrenceE41Lit (ltildeAbs omegaAbs : ℝ) (A : ℤ → ℝ) : Prop :=
  A 0 * (1 + 2 * ltildeAbs) = 2 * omegaAbs * A (-1)

theorem kgHeunRecurrenceE41Lit_def (ltildeAbs omegaAbs : ℝ) (A : ℤ → ℝ) :
    kgHeunRecurrenceE41Lit ltildeAbs omegaAbs A =
      (A 0 * (1 + 2 * ltildeAbs) = 2 * omegaAbs * A (-1)) := by rfl

/-- Counterexample distinguishing literal `(e41)` from repaired `(e40)` at `n = 0`:
for `|L̃| = 1/2, A₁ = 1/2, |ω̃| = 3, A₀ = 1, A_{-1} = 1/2`, repaired `(e40)` holds while
literal `(e41)` fails. -/
theorem kgHeunRecurrenceE40Rep_zero_ne_e41Lit_witness :
    let A : ℤ → ℝ := fun k ↦ if k = 0 then 1 else if k = -1 then 1 / 2 else 0
    kgHeunRecurrenceE40Rep (1 / 2) (1 / 2) 0 A ∧ ¬ kgHeunRecurrenceE41Lit (1 / 2) 3 A := by
  intro A; refine ⟨?_, ?_⟩ <;>
    [rw [kgHeunRecurrenceE40Rep_def]; rw [kgHeunRecurrenceE41Lit_def]] <;> (simp only [A]; norm_num)

/-- Specialization `(e41)` of repaired `(e40)` at `n = 0`: `A 0 = 1`, `A (-1) = 0`, and
`A₁ ≠ 0` force `1 + 2 |L̃| = 0` and `|L̃| = -1 / 2`. -/
theorem kgHeunRecurrenceE41_of_e40Rep {ltildeAbs A₁ : ℝ} {A : ℤ → ℝ}
    (he40 : kgHeunRecurrenceE40Rep ltildeAbs A₁ 0 A)
    (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) (hA₁ : A₁ ≠ 0) :
    1 + 2 * ltildeAbs = 0 ∧ ltildeAbs = -1 / 2 := by
  rw [kgHeunRecurrenceE40Rep_def] at he40
  simp only [Nat.cast_zero, zero_sub, hA₀, hAm₁, mul_zero, one_mul, zero_add] at he40
  have hfac := (mul_eq_zero.mp he40).resolve_left hA₁; exact ⟨by linarith, by linarith⟩

/-- Literal `(e40)` at `n = 0` with `A 0 = 1`, `A (-1) = 0`, `A₁ ≠ 0` likewise forces
`1 + 2 |L̃| = 0` and `|L̃| = -1 / 2`. -/
theorem kgHeunRecurrenceE41_of_e40Lit {ltildeAbs A₁ omegaAbs : ℝ} {A : ℤ → ℝ}
    (he40 : kgHeunRecurrenceE40Lit ltildeAbs A₁ omegaAbs 0 A)
    (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) (hA₁ : A₁ ≠ 0) :
    1 + 2 * ltildeAbs = 0 ∧ ltildeAbs = -1 / 2 := by
  rw [kgHeunRecurrenceE40Lit_def] at he40
  simp only [Nat.cast_zero, zero_sub, hA₀, hAm₁, mul_zero, one_mul, zero_add] at he40
  have hfac := (mul_eq_zero.mp he40).resolve_left hA₁; exact ⟨by linarith, by linarith⟩

/-- Literal `(e41)` under `A 0 = 1` and `A (-1) = 0` implies `1 + 2 |L̃| = 0` and
`|L̃| = -1 / 2`. -/
theorem kgHeunRecurrenceE41_of_e41Lit {ltildeAbs omegaAbs : ℝ} {A : ℤ → ℝ}
    (he41 : kgHeunRecurrenceE41Lit ltildeAbs omegaAbs A) (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) :
    1 + 2 * ltildeAbs = 0 ∧ ltildeAbs = -1 / 2 := by
  rw [kgHeunRecurrenceE41Lit_def, hA₀, hAm₁] at he41; simp only [one_mul, mul_zero] at he41
  exact ⟨he41, by linarith⟩

/-- For `0 ≤ |L̃|`, `A 0 = 1`, `A (-1) = 0`, and `A₁ ≠ 0`, repaired `(e40)` at `n = 0` fails. -/
theorem not_kgHeunRecurrenceE40Rep_zero_of_nonneg {ltildeAbs A₁ : ℝ} {A : ℤ → ℝ}
    (hL : 0 ≤ ltildeAbs) (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) (hA₁ : A₁ ≠ 0) :
    ¬ kgHeunRecurrenceE40Rep ltildeAbs A₁ 0 A :=
  fun h ↦ by linarith [(kgHeunRecurrenceE41_of_e40Rep h hA₀ hAm₁ hA₁).2]

/-- For `0 ≤ |L̃|`, `A 0 = 1`, `A (-1) = 0`, and `A₁ ≠ 0`, literal `(e40)` at `n = 0` fails. -/
theorem not_kgHeunRecurrenceE40Lit_zero_of_nonneg {ltildeAbs A₁ omegaAbs : ℝ} {A : ℤ → ℝ}
    (hL : 0 ≤ ltildeAbs) (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) (hA₁ : A₁ ≠ 0) :
    ¬ kgHeunRecurrenceE40Lit ltildeAbs A₁ omegaAbs 0 A :=
  fun h ↦ by linarith [(kgHeunRecurrenceE41_of_e40Lit h hA₀ hAm₁ hA₁).2]

/-- For `0 ≤ |L̃|`, `A 0 = 1`, and `A (-1) = 0`, literal `(e41)` fails. -/
theorem not_kgHeunRecurrenceE41Lit_of_nonneg {ltildeAbs omegaAbs : ℝ} {A : ℤ → ℝ}
    (hL : 0 ≤ ltildeAbs) (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) :
    ¬ kgHeunRecurrenceE41Lit ltildeAbs omegaAbs A :=
  fun h ↦ by linarith [(kgHeunRecurrenceE41_of_e41Lit h hA₀ hAm₁).2]

/-! ### 2. Canonical `ODE.IsBiconfluentHeunODESolOn` Bridge -/

/-- Gauge prefactor `r^(|L̃| + 1/2) exp(-|ω̃| r² / 2 - κ̃ r / (2 |ω̃|))`. -/
def kgHeunGauge (ltildeAbs omegaAbs kappaTilde r : ℝ) : ℝ :=
  r ^ (ltildeAbs + 1 / 2) * Real.exp (-(omegaAbs * r ^ 2 / 2) - kappaTilde / (2 * omegaAbs) * r)

theorem kgHeunGauge_def (ltildeAbs omegaAbs kappaTilde : ℝ) :
    kgHeunGauge ltildeAbs omegaAbs kappaTilde = fun r ↦
      r ^ (ltildeAbs + 1 / 2) *
        Real.exp (-(omegaAbs * r ^ 2 / 2) - kappaTilde / (2 * omegaAbs) * r) := by rfl

@[grind =] theorem kgHeunGauge_apply (ltildeAbs omegaAbs kappaTilde r : ℝ) :
    kgHeunGauge ltildeAbs omegaAbs kappaTilde r =
      r ^ (ltildeAbs + 1 / 2) *
        Real.exp (-(omegaAbs * r ^ 2 / 2) - kappaTilde / (2 * omegaAbs) * r) := by rfl

theorem kgHeunGauge_pos (ltildeAbs omegaAbs kappaTilde : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < kgHeunGauge ltildeAbs omegaAbs kappaTilde r := by
  rw [kgHeunGauge_apply]; exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

theorem kgHeunGauge_ne_zero (ltildeAbs omegaAbs kappaTilde : ℝ) {r : ℝ} (hr : 0 < r) :
    kgHeunGauge ltildeAbs omegaAbs kappaTilde r ≠ 0 :=
  (kgHeunGauge_pos ltildeAbs omegaAbs kappaTilde hr).ne'

/-- Complex radial ansatz `(kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
H ((√(2 |ω̃|) r : ℝ) : ℂ)`. -/
def kgHeunAnsatzC (ltildeAbs omegaAbs kappaTilde : ℝ) (H : ℂ → ℂ) (r : ℝ) : ℂ :=
  (kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
    H ((Real.sqrt (2 * omegaAbs) * r : ℝ) : ℂ)

theorem kgHeunAnsatzC_def (ltildeAbs omegaAbs kappaTilde : ℝ) (H : ℂ → ℂ) :
    kgHeunAnsatzC ltildeAbs omegaAbs kappaTilde H = fun r ↦
      (kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
        H ((Real.sqrt (2 * omegaAbs) * r : ℝ) : ℂ) := by rfl

@[grind =] theorem kgHeunAnsatzC_apply (ltildeAbs omegaAbs kappaTilde : ℝ) (H : ℂ → ℂ)
    (r : ℝ) :
    kgHeunAnsatzC ltildeAbs omegaAbs kappaTilde H r =
      (kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
        H ((Real.sqrt (2 * omegaAbs) * r : ℝ) : ℂ) := by rfl

private lemma hasDerivAt_kgHeunGauge {ltildeAbs omegaAbs kappaTilde r : ℝ} (hr : 0 < r) :
    HasDerivAt (kgHeunGauge ltildeAbs omegaAbs kappaTilde)
      (((ltildeAbs + 1 / 2) / r - omegaAbs * r - kappaTilde / (2 * omegaAbs)) *
        kgHeunGauge ltildeAbs omegaAbs kappaTilde r) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (ltildeAbs + 1 / 2))
      ((ltildeAbs + 1 / 2) / r * r ^ (ltildeAbs + 1 / 2)) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).congr_deriv
      (by rw [Real.rpow_sub hr, Real.rpow_one]; ring)
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -(omegaAbs * s ^ 2 / 2) - kappaTilde / (2 * omegaAbs) * s)
      (-(omegaAbs * r) - kappaTilde / (2 * omegaAbs)) r :=
    ((((hasDerivAt_pow 2 r).const_mul omegaAbs).div_const 2).neg.sub
      (by simpa using (hasDerivAt_id r).const_mul (kappaTilde / (2 * omegaAbs)))).congr_deriv
      (by ring)
  rw [kgHeunGauge_def]; exact (hpow.mul hexp_arg.exp).congr_deriv (by dsimp only; ring)

private lemma hasDerivAt_gauge_logDeriv (ltildeAbs omegaAbs kappaTilde : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (ltildeAbs + 1 / 2) / s - omegaAbs * s - kappaTilde / (2 * omegaAbs))
      (-(ltildeAbs + 1 / 2) / r ^ 2 - omegaAbs) r :=
  (((by simpa [div_eq_mul_inv] using (hasDerivAt_inv hr.ne').const_mul (ltildeAbs + 1 / 2) :
      HasDerivAt (fun s : ℝ ↦ (ltildeAbs + 1 / 2) / s) (-((ltildeAbs + 1 / 2) / r ^ 2)) r).sub
    (by simpa using (hasDerivAt_id r).const_mul omegaAbs)).sub_const _).congr_deriv (by ring)

private lemma real_rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Universal exact real residual identity for `R(r) = N * kgHeunGauge * P(√|ω̃| r)`. -/
theorem kgRadialODEReal_gauge_mul_comp (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ N r : ℝ} (hA : A ≠ 0) (hω : 0 < kgLinConfOmegaAbs Ω E κ) (hr : 0 < r)
    {P : ℝ → ℝ}
    (hP1 : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ P (Real.sqrt (kgLinConfOmegaAbs Ω E κ) * s))
    (hP2 : DifferentiableAt ℝ (deriv P) (Real.sqrt (kgLinConfOmegaAbs Ω E κ) * r)) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let lamGrave := kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)
    let lamTilde := kgLinConfLambdaTilde lamGrave kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs
    let A₁ := kappaTilde / (2 * omegaAbs ^ (3 / 2 : ℝ))
    let lamNorm := lamTilde / omegaAbs
    let ρ := Real.sqrt omegaAbs * r
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (fun s ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde s * P (Real.sqrt omegaAbs * s)) r =
      N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r * (Real.sqrt omegaAbs / r) *
        (ρ * deriv (deriv P) ρ + ((1 + 2 * ltildeAbs) - 2 * A₁ * ρ - 2 * ρ ^ 2) * deriv P ρ +
          (-A₁ * (1 + 2 * ltildeAbs) + lamNorm * ρ) * P ρ) := by
  intro omegaAbs ltildeAbs kappaTilde lamGrave lamTilde A₁ lamNorm ρ
  set c : ℝ := Real.sqrt omegaAbs; set g : ℝ → ℝ := kgHeunGauge ltildeAbs omegaAbs kappaTilde
  set u : ℝ → ℝ := fun s ↦ (ltildeAbs + 1 / 2) / s - omegaAbs * s - kappaTilde / (2 * omegaAbs)
  have hdP : ∀ {f : ℝ → ℝ} {s : ℝ}, DifferentiableAt ℝ f (c * s) →
      HasDerivAt (fun t : ℝ ↦ f (c * t)) (c * deriv f (c * s)) s := fun hf ↦
    (hf.hasDerivAt.comp _ (((hasDerivAt_id _).const_mul c).congr_deriv (mul_one c))).congr_deriv
      (mul_comm _ _)
  have hev : deriv (fun t ↦ N * g t * P (c * t)) =ᶠ[𝓝 r]
      fun s ↦ N * g s * (u s * P (c * s) + c * deriv P (c * s)) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun s hs ↦ (((hasDerivAt_kgHeunGauge hs).const_mul
      N).fun_mul (hdP (hP1 s hs))).congr_deriv (by dsimp only [g, u]; ring) |>.deriv
  have hd2_expr : HasDerivAt (fun s ↦ N * g s * (u s * P (c * s) + c * deriv P (c * s)))
      (N * (u r * g r) * (u r * P (c * r) + c * deriv P (c * r)) +
        N * g r * ((-(ltildeAbs + 1 / 2) / r ^ 2 - omegaAbs) * P (c * r) +
          u r * (c * deriv P ρ) + c * (c * deriv (deriv P) ρ))) r :=
    (((hasDerivAt_kgHeunGauge hr).const_mul N).fun_mul
      (((hasDerivAt_gauge_logDeriv ltildeAbs omegaAbs kappaTilde hr).fun_mul
        (hdP (hP1 r hr))).fun_add ((hdP hP2).const_mul c))).congr_deriv (by dsimp only [g, u, ρ])
  rw [kgRadialODEReal_linearConfinement α Ω δ m₀ e φB k E ℓ hA hr,
    (hd2_expr.congr_of_eventuallyEq hev).deriv]
  dsimp only [c, g, u, ρ, A₁, lamNorm, lamTilde, lamGrave, kappaTilde, omegaAbs, ltildeAbs]
  rw [kgLinConfLambdaTilde_def, kgLinConfLambdaGrave_def, kgLinConfKappaTilde_def,
    (kgLinConfOmegaAbs_sq Ω E κ).symm, Real.sqrt_sq hω.le, real_rpow_three_halves hω]
  field_simp [hω.ne', hr.ne', (Real.sqrt_pos.mpr hω).ne']; ring_nf
  rw [show Real.sqrt (kgLinConfOmegaAbs Ω E κ) ^ 3 = kgLinConfOmegaAbs Ω E κ *
    Real.sqrt (kgLinConfOmegaAbs Ω E κ) by rw [pow_succ, Real.sq_sqrt hω.le],
    Real.sq_sqrt hω.le]; ring

/-- **Canonical Biconfluent Heun Bridge**: if `H : ℂ → ℂ` satisfies
`ODE.IsBiconfluentHeunODESolOn α_H γ_H δ_H B_H H Set.univ`, then
`R(r) = (kgHeunGauge r : ℂ) * H ((√(2 |ω̃|) r : ℝ) : ℂ)` solves `kgRadialODE` at every `r > 0`. -/
theorem kgRadialODE_of_isBiconfluentHeunODESolOn (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ : ℝ} (hA : A ≠ 0) (hω : 0 < kgLinConfOmegaAbs Ω E κ) {H : ℂ → ℂ}
    (hH : let omegaAbs := kgLinConfOmegaAbs Ω E κ
      let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
      let kappaTilde := kgLinConfKappaTilde m₀ κ
      let lamGrave := kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)
      let lamTilde := kgLinConfLambdaTilde lamGrave kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs
      ODE.IsBiconfluentHeunODESolOn (-((lamTilde / (2 * omegaAbs) : ℝ) : ℂ))
        ((1 + 2 * ltildeAbs : ℝ) : ℂ)
        ((kappaTilde / (Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ)
        ((-(kappaTilde * (1 + 2 * ltildeAbs)) /
          (2 * Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ) H Set.univ) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    ∀ r ∈ Set.Ioi (0 : ℝ),
      kgRadialODE α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (kgHeunAnsatzC ltildeAbs omegaAbs kappaTilde H) r = 0 := by
  intro omegaAbs ltildeAbs kappaTilde r hr
  rw [ODE.isBiconfluentHeunODESolOn_def, ODE.isSecondOrderLinearODESolOn_iff] at hH
  set c : ℝ := Real.sqrt (2 * omegaAbs); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * omegaAbs := Real.sq_sqrt (by positivity)
  have hden : Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ) = c * omegaAbs := by
    rw [real_rpow_three_halves hω, show c = Real.sqrt 2 * Real.sqrt omegaAbs from
      Real.sqrt_mul (by norm_num) omegaAbs]; ring
  set g : ℝ → ℝ := kgHeunGauge ltildeAbs omegaAbs kappaTilde
  set u : ℝ → ℝ := fun s ↦ (ltildeAbs + 1 / 2) / s - omegaAbs * s - kappaTilde / (2 * omegaAbs)
  have hH_pt (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) := hH ((c * s : ℝ) : ℂ)
    ⟨Set.mem_univ _, by simpa using Complex.ofReal_ne_zero.mpr (mul_pos hc_pos hs).ne'⟩
  have hH_comp_d : ∀ {f : ℂ → ℂ} {s : ℝ}, DifferentiableAt ℂ f ((c * s : ℝ) : ℂ) →
      HasDerivAt (fun t : ℝ ↦ f ((c * t : ℝ) : ℂ)) ((c : ℂ) * deriv f ((c * s : ℝ) : ℂ)) s :=
    fun {f s} hf ↦ (hf.hasDerivAt.scomp s ((((hasDerivAt_id s).const_mul c).congr_deriv
      (mul_one c)).ofReal_comp)).congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hev : deriv (kgHeunAnsatzC ltildeAbs omegaAbs kappaTilde H) =ᶠ[𝓝 r] fun s ↦
      (g s : ℂ) * ((u s : ℂ) * H ((c * s : ℝ) : ℂ) + (c : ℂ) * deriv H ((c * s : ℝ) : ℂ)) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun s hs ↦ by
      rw [kgHeunAnsatzC_def]
      exact (((hasDerivAt_kgHeunGauge hs).ofReal_comp).fun_mul
        (hH_comp_d (hH_pt s hs).1)).congr_deriv (by dsimp only [g, u, c]; push_cast; ring) |>.deriv
  have hd2_expr : HasDerivAt (fun s ↦ (g s : ℂ) * ((u s : ℂ) * H ((c * s : ℝ) : ℂ) +
        (c : ℂ) * deriv H ((c * s : ℝ) : ℂ)))
      (((u r * g r : ℝ) : ℂ) * ((u r : ℂ) * H ((c * r : ℝ) : ℂ) +
          (c : ℂ) * deriv H ((c * r : ℝ) : ℂ)) + (g r : ℂ) * (((-(ltildeAbs + 1 / 2) / r ^ 2 -
            omegaAbs : ℝ) : ℂ) * H ((c * r : ℝ) : ℂ) + (u r : ℂ) * ((c : ℂ) * deriv H ((c *
            r : ℝ) : ℂ)) + (c : ℂ) * ((c : ℂ) * deriv (deriv H) ((c * r : ℝ) : ℂ)))) r :=
    (((hasDerivAt_kgHeunGauge hr).ofReal_comp).fun_mul ((((hasDerivAt_gauge_logDeriv ltildeAbs
      omegaAbs kappaTilde hr).ofReal_comp).fun_mul (hH_comp_d (hH_pt r hr).1)).fun_add
      ((hH_comp_d (hH_pt r hr).2.1).const_mul (c : ℂ)))).congr_deriv (by dsimp only [g, u])
  rw [kgRadialODE_linearConfinement α Ω δ m₀ e φB k E ℓ hA hr, (hd2_expr.congr_of_eventuallyEq
    hev).deriv, kgHeunAnsatzC_apply, show Real.sqrt (2 * omegaAbs) = c from rfl]
  obtain ⟨_, _, hode⟩ := hH_pt r hr; rw [one_mul, mul_assoc (2 : ℝ) (Real.sqrt 2), hden] at hode
  have hode_mul := congrArg (fun w ↦ (g r : ℂ) * ((c : ℂ) ^ 2 * w)) hode
  simp only [mul_zero] at hode_mul
  have hc2_c : (c : ℂ) ^ 2 = (2 * omegaAbs : ℂ) := by exact_mod_cast hc_sq
  have hc3_c : (c : ℂ) ^ 3 = 2 * (omegaAbs : ℂ) * (c : ℂ) := by rw [pow_succ, hc2_c]
  rw [← hode_mul]; dsimp only [g, u, kappaTilde]; rw [kgLinConfLambdaTilde_def,
    kgLinConfLambdaGrave_def, kgLinConfKappaTilde_def, (kgLinConfOmegaAbs_sq Ω E κ).symm,
    Real.sqrt_sq hω.le]; dsimp only [omegaAbs, ltildeAbs] at hc2_c hc3_c ⊢; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne', Complex.ofReal_ne_zero.mpr hω.ne',
    Complex.ofReal_ne_zero.mpr hr.ne']; ring_nf; rw [hc2_c, hc3_c]; ring

/-- Concrete `(e31)`–`(e32)` biconfluent Heun radial solution (`GodelPDM1.tex:461-476`), taking
the positive frequency branch `ω̃ = |ω̃| > 0` for `√ω̃ r` in `(e31)`. -/
def kgHeunSolutionE31 (ltildeAbs omegaAbs kappaTilde lamGrave : ℝ) (r : ℝ) : ℂ :=
  (kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
    SpecialFunctions.biconfluentHeun (kgBHEAlphaPrime ltildeAbs : ℂ)
      (kgBHEBetaPrime kappaTilde omegaAbs : ℂ)
      (kgBHEGammaPrime lamGrave kappaTilde omegaAbs : ℂ) 0 ((Real.sqrt omegaAbs * r : ℝ) : ℂ)

@[grind =] theorem kgHeunSolutionE31_apply (ltildeAbs omegaAbs kappaTilde lamGrave r : ℝ) :
    kgHeunSolutionE31 ltildeAbs omegaAbs kappaTilde lamGrave r =
      (kgHeunGauge ltildeAbs omegaAbs kappaTilde r : ℂ) *
        SpecialFunctions.biconfluentHeun (kgBHEAlphaPrime ltildeAbs : ℂ)
          (kgBHEBetaPrime kappaTilde omegaAbs : ℂ)
          (kgBHEGammaPrime lamGrave kappaTilde omegaAbs : ℂ) 0
          ((Real.sqrt omegaAbs * r : ℝ) : ℂ) := by rfl

private lemma kgBHEAlphaPrime_add_nat_add_one_ne_zero {ltildeAbs : ℝ} (hL : 0 ≤ ltildeAbs)
    (n : ℕ) : (kgBHEAlphaPrime ltildeAbs : ℂ) + (n : ℂ) + 1 ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; rw [kgBHEAlphaPrime_def] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.one_re,
    Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Rescaled biconfluent Heun function `z ↦ H_B(α', β', γ', 0, z / √2)` solves
`ODE.IsBiconfluentHeunODESolOn` on `Set.univ` for `0 ≤ |L̃|` and `0 < |ω̃|`. -/
theorem biconfluentHeun_comp_div_sqrt_two_sol {ltildeAbs omegaAbs : ℝ}
    (hL : 0 ≤ ltildeAbs) (hω : 0 < omegaAbs) (kappaTilde lamGrave : ℝ) :
    let lamTilde := kgLinConfLambdaTilde lamGrave kappaTilde (omegaAbs ^ 2) ltildeAbs
    ODE.IsBiconfluentHeunODESolOn (-((lamTilde / (2 * omegaAbs) : ℝ) : ℂ))
      ((1 + 2 * ltildeAbs : ℝ) : ℂ)
      ((kappaTilde / (Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ)
      ((-(kappaTilde * (1 + 2 * ltildeAbs)) /
        (2 * Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ)
      (fun z ↦ SpecialFunctions.biconfluentHeun (kgBHEAlphaPrime ltildeAbs : ℂ)
        (kgBHEBetaPrime kappaTilde omegaAbs : ℂ)
        (kgBHEGammaPrime lamGrave kappaTilde omegaAbs : ℂ) 0 (z / ((Real.sqrt 2 : ℝ) : ℂ)))
      Set.univ := by
  intro lamTilde
  set α' : ℂ := (kgBHEAlphaPrime ltildeAbs : ℂ)
  set β' : ℂ := (kgBHEBetaPrime kappaTilde omegaAbs : ℂ)
  set γ' : ℂ := (kgBHEGammaPrime lamGrave kappaTilde omegaAbs : ℂ)
  have han := SpecialFunctions.analyticOnNhd_biconfluentHeun
    (kgBHEAlphaPrime_add_nat_add_one_ne_zero hL) β' γ' 0
  have hf_sol : ODE.IsSecondOrderLinearODESolOn (fun w ↦ w)
      (fun w ↦ 1 + α' - β' * w - 2 * w ^ 2)
      (fun w ↦ (γ' - α' - 2) * w - (0 + (1 + α') * β') / 2)
      (SpecialFunctions.biconfluentHeun α' β' γ' 0) Set.univ := fun w hw ↦
    ⟨(han w hw).differentiableAt, (han.deriv w hw).differentiableAt,
      SpecialFunctions.biconfluentHeun_ode (kgBHEAlphaPrime_add_nat_add_one_ne_zero hL) β' γ' 0 w⟩
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); have hrt2_pos := Real.sqrt_pos.mpr two_pos
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt2_pos.ne'
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hrt2_pos.ne')
  have hscale := ODE.isSecondOrderLinearODESolOn_comp_const_mul isOpen_univ hs_ne
    (S := Set.univ \ {0}) (fun z _ ↦ Set.mem_univ _) hf_sol
  rw [show (fun z ↦ SpecialFunctions.biconfluentHeun α' β' γ' 0 (s * z)) =
      (fun z ↦ SpecialFunctions.biconfluentHeun α' β' γ' 0 (z / ((Real.sqrt 2 : ℝ) : ℂ))) from
    funext fun z ↦ by congr 1; dsimp only [s]; push_cast; ring] at hscale
  rw [ODE.isBiconfluentHeunODESolOn_def]; intro z hz; obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hgam : γ' - α' - 2 = ((lamTilde / omegaAbs : ℝ) : ℂ) := by
    have hsub := congrArg ((↑) : ℝ → ℂ) (kgBHEGammaPrime_sub_eq_lambdaTilde_div
      (lamGrave := lamGrave) (kappaTilde := kappaTilde) (ltildeAbs := ltildeAbs) hω)
    dsimp only [γ', α', lamTilde] at hsub ⊢; rw [kgBHEAlphaPrime_def]; push_cast at hsub ⊢
    linear_combination hsub
  have hc2 : (1 : ℂ) = (s * z / s ^ 2) * (s / z) := by field_simp [hs_ne, hz0]
  have hc1 : -z - ((kappaTilde / (Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ) +
      ((1 + 2 * ltildeAbs : ℝ) : ℂ) / z =
      ((1 + α' - β' * (s * z) - 2 * (s * z) ^ 2) / s) * (s / z) := by
    dsimp only [s, α', β']; rw [kgBHEAlphaPrime_def, kgBHEBetaPrime_def]; push_cast
    field_simp [hz0, hrt2_ne, Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hω _).ne']
    ring_nf; rw [hrt2_sq]; ring
  have hc0 : -(-((lamTilde / (2 * omegaAbs) : ℝ) : ℂ)) +
      ((-(kappaTilde * (1 + 2 * ltildeAbs)) /
        (2 * Real.sqrt 2 * omegaAbs ^ (3 / 2 : ℝ)) : ℝ) : ℂ) / z =
      ((γ' - α' - 2) * (s * z) - (0 + (1 + α') * β') / 2) * (s / z) := by
    rw [hgam]; dsimp only [s, α', β', lamTilde]; rw [kgBHEAlphaPrime_def, kgBHEBetaPrime_def]
    push_cast; field_simp [hz0, hrt2_ne, Complex.ofReal_ne_zero.mpr hω.ne',
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hω _).ne']; ring_nf; rw [hrt2_sq]; ring
  dsimp only at heq ⊢; rw [hc2, hc1, hc0]; linear_combination (s / z) * heq

/-- Concrete `(e31)`–`(e32)` biconfluent Heun solution solves `kgRadialODE` (`e11`/`e29`) on
`(0, ∞)` for `A ≠ 0` and `0 < |ω̃|`. -/
theorem kgRadialODE_kgHeunSolutionE31 (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ : ℝ} (hA : A ≠ 0) (hω : 0 < kgLinConfOmegaAbs Ω E κ) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let lamGrave := kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)
    ∀ r ∈ Set.Ioi (0 : ℝ),
      kgRadialODE α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (kgHeunSolutionE31 ltildeAbs omegaAbs kappaTilde lamGrave) r = 0 := by
  intro omegaAbs ltildeAbs kappaTilde lamGrave r hr
  have hsol := biconfluentHeun_comp_div_sqrt_two_sol
    (kgLinConfLtildeAbs_nonneg (kgIrrationalL α δ e φB k ℓ) υ) hω kappaTilde lamGrave
  rw [kgLinConfOmegaAbs_sq Ω E κ] at hsol
  have hbridge := kgRadialODE_of_isBiconfluentHeunODESolOn α Ω δ m₀ e φB k E ℓ hA hω hsol r hr
  rw [kgHeunAnsatzC_def] at hbridge; refine Eq.trans ?_ hbridge; congr 2; funext s
  rw [kgHeunSolutionE31_apply, Real.sqrt_mul zero_le_two omegaAbs]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne']; rfl

/-- Full 4D separated Klein-Gordon solution (`e8` repaired) for `kgHeunSolutionE31` (`e31`–`e32`)
on `0 < x 1` for `α ≠ 0`, `0 < A`, and `0 < |ω̃|`. -/
theorem kgOperatorE8Repaired_separatedAnsatz_kgHeunSolutionE31
    {α Ω δ m₀ e φB k E A υ κ : ℝ} {ℓ : ℤ}
    (hα : α ≠ 0) (hA : 0 < A) (hω : 0 < kgLinConfOmegaAbs Ω E κ) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let lamGrave := kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)
    ∀ x : EuclideanSpace ℝ (Fin 4), 0 < x 1 →
      kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 φB)
        (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (kgSeparatedAnsatz E k ℓ (kgHeunSolutionE31 ltildeAbs omegaAbs kappaTilde lamGrave))
        x = 0 := by
  intro omegaAbs ltildeAbs kappaTilde lamGrave x hx1
  have hα' := kgBHEAlphaPrime_add_nat_add_one_ne_zero
    (kgLinConfLtildeAbs_nonneg (kgIrrationalL α δ e φB k ℓ) υ)
  have hBHE_cd : ContDiff ℝ 2 (fun r : ℝ ↦ SpecialFunctions.biconfluentHeun
      (kgBHEAlphaPrime ltildeAbs : ℂ) (kgBHEBetaPrime kappaTilde omegaAbs : ℂ)
      (kgBHEGammaPrime lamGrave kappaTilde omegaAbs : ℂ) 0 ((Real.sqrt omegaAbs * r : ℝ) : ℂ)) :=
    (((SpecialFunctions.analyticOnNhd_biconfluentHeun hα' _ _ 0).contDiff
        (n := (2 : ℕ∞))).restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have hGaugeR : ContDiffAt ℝ 2 (kgHeunGauge ltildeAbs omegaAbs kappaTilde) (x 1) := by
    rw [kgHeunGauge_def]
    exact (Real.contDiffAt_rpow_const_of_ne hx1.ne').mul (ContDiff.contDiffAt (by fun_prop))
  have hR_cd : ContDiffAt ℝ 2 (kgHeunSolutionE31 ltildeAbs omegaAbs kappaTilde lamGrave) (x 1) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1) hGaugeR).mul hBHE_cd.contDiffAt
  have hgpos : 0 < A * (x 1) ^ υ := mul_pos hA (Real.rpow_pos_of_pos hx1 υ)
  rw [kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff hα ℓ hx1 hgpos
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx1.ne')) hR_cd]
  exact kgRadialODE_kgHeunSolutionE31 α Ω δ m₀ e φB k E ℓ hA.ne' hω (x 1) hx1

/-! ### 3. Three-Term Recurrence, Polynomial Residual Identity, and Truncation Iff -/

/-- Three-term recurrence coefficients `A_j` for the biconfluent Heun polynomial series. -/
def kgHeunCoeff (ltildeAbs A₁ lamNorm : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => A₁
  | n + 2 =>
      (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 3) * kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) +
        (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n) /
      (((n : ℝ) + 2) * ((n : ℝ) + 2 * ltildeAbs + 2))

@[simp] theorem kgHeunCoeff_zero (ltildeAbs A₁ lamNorm : ℝ) :
    kgHeunCoeff ltildeAbs A₁ lamNorm 0 = 1 := by rfl

@[simp] theorem kgHeunCoeff_one (ltildeAbs A₁ lamNorm : ℝ) :
    kgHeunCoeff ltildeAbs A₁ lamNorm 1 = A₁ := by rfl

@[simp] theorem kgHeunCoeff_succ_succ (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) :
    kgHeunCoeff ltildeAbs A₁ lamNorm (n + 2) =
      (A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 3) * kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) +
        (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n) /
      (((n : ℝ) + 2) * ((n : ℝ) + 2 * ltildeAbs + 2)) := by rfl

theorem kgHeunCoeff_succ_succ_mul {ltildeAbs : ℝ} (hL : 0 ≤ ltildeAbs) (A₁ lamNorm : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 2 * ltildeAbs + 2) * kgHeunCoeff ltildeAbs A₁ lamNorm (n + 2) =
      A₁ * (2 * (n : ℝ) + 2 * ltildeAbs + 3) * kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) +
        (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n := by
  rw [kgHeunCoeff_succ_succ]
  field_simp [(by positivity : (((n : ℝ) + 2) * ((n : ℝ) + 2 * ltildeAbs + 2)) ≠ 0)]

/-- Truncated biconfluent Heun polynomial `∑_{j=0}^n A_j ρ^j`. -/
def kgHeunPoly (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), kgHeunCoeff ltildeAbs A₁ lamNorm j * ρ ^ j

theorem kgHeunPoly_def (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) :
    kgHeunPoly ltildeAbs A₁ lamNorm n = fun ρ ↦
      ∑ j ∈ Finset.range (n + 1), kgHeunCoeff ltildeAbs A₁ lamNorm j * ρ ^ j := by rfl

@[grind =] theorem kgHeunPoly_apply (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) (ρ : ℝ) :
    kgHeunPoly ltildeAbs A₁ lamNorm n ρ =
      ∑ j ∈ Finset.range (n + 1), kgHeunCoeff ltildeAbs A₁ lamNorm j * ρ ^ j := by rfl

theorem kgHeunPoly_zero (ltildeAbs A₁ lamNorm ρ : ℝ) :
    kgHeunPoly ltildeAbs A₁ lamNorm 0 ρ = 1 := by simp [kgHeunPoly_apply]

theorem kgHeunPoly_succ (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) (ρ : ℝ) :
    kgHeunPoly ltildeAbs A₁ lamNorm (n + 1) ρ = kgHeunPoly ltildeAbs A₁ lamNorm n ρ +
      kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) * ρ ^ (n + 1) := by
  simp only [kgHeunPoly_apply, Finset.sum_range_succ]

private lemma kgHeunPoly_diff_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a : ℕ → 𝕜) (n : ℕ) :
    Differentiable 𝕜 (fun z ↦ ∑ j ∈ Finset.range (n + 1), a j * z ^ j) ∧
      Differentiable 𝕜 (deriv (fun z ↦ ∑ j ∈ Finset.range (n + 1), a j * z ^ j)) := by
  have hd : ∀ z : 𝕜, HasDerivAt (fun w ↦ ∑ j ∈ Finset.range (n + 1), a j * w ^ j)
      (∑ j ∈ Finset.range (n + 1), a j * ((j : 𝕜) * z ^ (j - 1))) z := fun z ↦ by
    simpa using HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j _ ↦
      (hasDerivAt_pow j z).const_mul (a j)
  refine ⟨fun z ↦ (hd z).differentiableAt, ?_⟩
  rw [show deriv (fun w ↦ ∑ j ∈ Finset.range (n + 1), a j * w ^ j) = _ from
    funext fun z ↦ (hd z).deriv]
  exact Differentiable.fun_sum fun j _ ↦ ((differentiable_id.pow (j - 1)).const_mul _).const_mul _

theorem differentiable_kgHeunPoly (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) :
    Differentiable ℝ (kgHeunPoly ltildeAbs A₁ lamNorm n) := by
  simpa [kgHeunPoly_def] using (kgHeunPoly_diff_aux (kgHeunCoeff ltildeAbs A₁ lamNorm) n).1

theorem differentiable_deriv_kgHeunPoly (ltildeAbs A₁ lamNorm : ℝ) (n : ℕ) :
    Differentiable ℝ (deriv (kgHeunPoly ltildeAbs A₁ lamNorm n)) := by
  simpa [kgHeunPoly_def] using (kgHeunPoly_diff_aux (kgHeunCoeff ltildeAbs A₁ lamNorm) n).2

private lemma kgHeunPolyC_ode_residual {ltildeAbs : ℝ} (hL : 0 ≤ ltildeAbs) (A₁ lamNorm : ℝ) :
    ∀ (n : ℕ) (w : ℂ),
      let P : ℂ → ℂ := fun z ↦
        ∑ j ∈ Finset.range (n + 1), (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * z ^ j
      w * deriv (deriv P) w +
          (((1 + 2 * ltildeAbs : ℝ) : ℂ) - 2 * (A₁ : ℂ) * w - 2 * w ^ 2) * deriv P w +
          (-(A₁ : ℂ) * ((1 + 2 * ltildeAbs : ℝ) : ℂ) + (lamNorm : ℂ) * w) * P w =
        -((((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * ltildeAbs) *
            kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) : ℝ) : ℂ) * w ^ n -
          (((2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n : ℝ) : ℂ) *
            w ^ (n + 1) := by
  intro n; induction n with
  | zero => intro w; simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      kgHeunCoeff_zero, Complex.ofReal_one, deriv_const', deriv_const, Nat.cast_zero, zero_add,
      kgHeunCoeff_one]; push_cast; ring
  | succ n ih =>
      intro w; set c : ℂ := (kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) : ℂ)
      set Pn : ℂ → ℂ := fun z ↦
        ∑ j ∈ Finset.range (n + 1), (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * z ^ j
      have hPn_d := kgHeunPoly_diff_aux (fun j ↦ (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ)) n
      have hp_eq : (fun z : ℂ ↦ ∑ j ∈ Finset.range (n + 1 + 1),
          (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * z ^ j) = fun z ↦ Pn z + c * z ^ (n + 1) :=
        funext fun z ↦ by simp only [Pn, c, Finset.sum_range_succ]
      have hd1_eq : deriv (fun z ↦ Pn z + c * z ^ (n + 1)) =
          fun z ↦ deriv Pn z + c * ((n + 1 : ℂ) * z ^ n) := funext fun z ↦
        ((hPn_d.1 z).hasDerivAt.add (by simpa using (hasDerivAt_pow (n + 1) z).const_mul c)).deriv
      have hd2_eq : deriv (deriv (fun z ↦ Pn z + c * z ^ (n + 1))) w =
          deriv (deriv Pn) w + c * ((n + 1 : ℂ) * ((n : ℂ) * w ^ (n - 1))) := by
        rw [hd1_eq]; exact ((hPn_d.2 w).hasDerivAt.add (by simpa [mul_assoc] using
          ((hasDerivAt_pow n w).const_mul (n + 1 : ℂ)).const_mul c)).deriv
      have hpow_n : w * ((n : ℂ) * w ^ (n - 1)) = (n : ℂ) * w ^ n := by
        cases n with | zero => simp | succ k => simp [pow_succ]; ring
      have hrec_c := congrArg ((↑) : ℝ → ℂ) (kgHeunCoeff_succ_succ_mul hL A₁ lamNorm n)
      have h_ih := ih w; dsimp only at h_ih ⊢
      rw [hp_eq, hd2_eq, hd1_eq, Finset.sum_range_succ]; dsimp only
      change w * (deriv (deriv Pn) w + c * ((n + 1 : ℂ) * ((n : ℂ) * w ^ (n - 1)))) +
          (((1 + 2 * ltildeAbs : ℝ) : ℂ) - 2 * (A₁ : ℂ) * w - 2 * w ^ 2) *
            (deriv Pn w + c * ((n + 1 : ℂ) * w ^ n)) + (-(A₁ : ℂ) *
            ((1 + 2 * ltildeAbs : ℝ) : ℂ) + (lamNorm : ℂ) * w) * (Pn w + c * w ^ (n + 1)) = _
      rw [pow_succ' w (n + 1)]; rw [pow_succ' w n] at h_ih ⊢; push_cast at h_ih hrec_c ⊢
      linear_combination h_ih + c * ((n : ℂ) + 1) * hpow_n + (w * w ^ n) * hrec_c

/-- **Exact polynomial differential residual identity** for `kgHeunPoly` (`0 ≤ |L̃|`). -/
theorem kgHeunPoly_ode_residual {ltildeAbs : ℝ} (hL : 0 ≤ ltildeAbs) (A₁ lamNorm : ℝ) :
    ∀ (n : ℕ) (ρ : ℝ),
      let P := kgHeunPoly ltildeAbs A₁ lamNorm n
      ρ * deriv (deriv P) ρ + ((1 + 2 * ltildeAbs) - 2 * A₁ * ρ - 2 * ρ ^ 2) * deriv P ρ +
          (-A₁ * (1 + 2 * ltildeAbs) + lamNorm * ρ) * P ρ =
        -(((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * ltildeAbs) *
            kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1)) * ρ ^ n -
          (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n * ρ ^ (n + 1) := by
  intro n ρ; set P := kgHeunPoly ltildeAbs A₁ lamNorm n
  set Pc : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.range (n + 1), (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * z ^ j
  have hPc_d := kgHeunPoly_diff_aux (fun j ↦ (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ)) n
  have hPc_eq : ∀ t : ℝ, Pc (t : ℂ) = (P t : ℂ) := fun t ↦ by
    dsimp only [Pc, P]; rw [kgHeunPoly_apply]; push_cast; rfl
  have hd1 : ∀ t : ℝ, ((deriv P t : ℝ) : ℂ) = deriv Pc (t : ℂ) := fun t ↦
    (((differentiable_kgHeunPoly ltildeAbs A₁ lamNorm n
        t).hasDerivAt.ofReal_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hPc_eq)).unique ((hPc_d.1 (t : ℂ)).hasDerivAt.comp_ofReal)
  have hd2 : ((deriv (deriv P) ρ : ℝ) : ℂ) = deriv (deriv Pc) (ρ : ℂ) :=
    (((differentiable_deriv_kgHeunPoly ltildeAbs A₁ lamNorm n
        ρ).hasDerivAt.ofReal_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hd1 s).symm)).unique
      ((hPc_d.2 (ρ : ℂ)).hasDerivAt.comp_ofReal)
  apply Complex.ofReal_injective; have hres := kgHeunPolyC_ode_residual hL A₁ lamNorm n (ρ : ℂ)
  dsimp only at hres; push_cast at hres ⊢; rw [← hPc_eq ρ, hd1 ρ, hd2]; exact hres

/-- When `A_{n+1} = 0` and `(lamNorm - 2n) A_n = 0`, `z ↦ ∑_{j=0}^n A_j (z / √2)^j` solves
`ODE.IsBiconfluentHeunODESolOn` on `Set.univ`. -/
theorem kgHeunPoly_solves_biconfluentHeun {ltildeAbs A₁ lamNorm : ℝ} (hL : 0 ≤ ltildeAbs) {n : ℕ}
    (h1 : kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) = 0)
    (h2 : (lamNorm - 2 * (n : ℝ)) * kgHeunCoeff ltildeAbs A₁ lamNorm n = 0) :
    let H : ℂ → ℂ := fun z ↦
      ∑ j ∈ Finset.range (n + 1),
        (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * (z / ((Real.sqrt 2 : ℝ) : ℂ)) ^ j
    ODE.IsBiconfluentHeunODESolOn (-((lamNorm / 2 : ℝ) : ℂ)) ((1 + 2 * ltildeAbs : ℝ) : ℂ)
      ((Real.sqrt 2 * A₁ : ℝ) : ℂ) ((-(A₁ * (1 + 2 * ltildeAbs) / Real.sqrt 2 : ℝ)) : ℂ)
      H Set.univ := by
  intro H; set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  set P : ℂ → ℂ := fun w ↦
    ∑ j ∈ Finset.range (n + 1), (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ) * w ^ j
  have hP_d := kgHeunPoly_diff_aux (fun j ↦ (kgHeunCoeff ltildeAbs A₁ lamNorm j : ℂ)) n
  have hP_sol : ODE.IsSecondOrderLinearODESolOn (fun w ↦ w)
      (fun w ↦ ((1 + 2 * ltildeAbs : ℝ) : ℂ) - 2 * (A₁ : ℂ) * w - 2 * w ^ 2)
      (fun w ↦ -(A₁ : ℂ) * ((1 + 2 * ltildeAbs : ℝ) : ℂ) + (lamNorm : ℂ) * w)
      P Set.univ := fun w _ ↦ ⟨hP_d.1 w, hP_d.2 w, by
    have hres := kgHeunPolyC_ode_residual hL A₁ lamNorm n w; dsimp only at hres
    rw [hres, h1, show (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n = 0 by
      linarith]; simp⟩
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hscale := ODE.isSecondOrderLinearODESolOn_comp_const_mul isOpen_univ
    (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hrt2_pos.ne')) (S := Set.univ \ {0})
    (fun z _ ↦ Set.mem_univ _) hP_sol
  rw [show (fun z ↦ P (s * z)) = H from funext fun z ↦ Finset.sum_congr rfl fun j _ ↦ by
    congr 1; dsimp only [s]; rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * z =
      z / ((Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring]] at hscale
  rw [ODE.isBiconfluentHeunODESolOn_def]; intro z hz; obtain ⟨hd1, hd2, heq⟩ := hscale z hz
  refine ⟨hd1, hd2, ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ hz.2 (by simp [h])
  have hrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hfac := congrArg (· * (s / z)) heq; simp only [zero_mul] at hfac
  rw [← hfac]; dsimp only [s]; push_cast
  field_simp [hz0, Complex.ofReal_ne_zero.mpr hrt2_pos.ne']; ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) by
    rw [pow_succ, hrt2_sq], hrt2_sq]; ring

/-- **Exact bidirectional iff characterization of polynomial eigenfunctions** for the linear
confinement radial ODE (`A ≠ 0`, `N ≠ 0`, `0 < |ω̃|`). -/
theorem kgRadialODEReal_heunPoly_eq_zero_iff (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ N : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) (hω : 0 < kgLinConfOmegaAbs Ω E κ) (n : ℕ) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let lamGrave := kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)
    let lamTilde := kgLinConfLambdaTilde lamGrave kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs
    let A₁ := kappaTilde / (2 * omegaAbs ^ (3 / 2 : ℝ))
    let lamNorm := lamTilde / omegaAbs
    (∀ r > 0, kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (fun r ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
          kgHeunPoly ltildeAbs A₁ lamNorm n (Real.sqrt omegaAbs * r)) r = 0) ↔
      kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1) = 0 ∧
        (lamNorm - 2 * (n : ℝ)) * kgHeunCoeff ltildeAbs A₁ lamNorm n = 0 := by
  intro omegaAbs ltildeAbs kappaTilde lamGrave lamTilde A₁ lamNorm
  have hL : 0 ≤ ltildeAbs := kgLinConfLtildeAbs_nonneg _ _
  have hrt_pos : 0 < Real.sqrt omegaAbs := Real.sqrt_pos.mpr hω
  have h_id : ∀ r > 0,
      kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
          (fun r ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
            kgHeunPoly ltildeAbs A₁ lamNorm n (Real.sqrt omegaAbs * r)) r =
        N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r * (Real.sqrt omegaAbs / r) *
          (-(((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * ltildeAbs) *
              kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1)) * (Real.sqrt omegaAbs * r) ^ n -
            (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n *
              (Real.sqrt omegaAbs * r) ^ (n + 1)) := fun r hr ↦ by
    rw [kgRadialODEReal_gauge_mul_comp α Ω δ m₀ e φB k E ℓ hA hω hr
      (fun s _ ↦ differentiable_kgHeunPoly ltildeAbs A₁ lamNorm n (Real.sqrt omegaAbs * s))
      (differentiable_deriv_kgHeunPoly ltildeAbs A₁ lamNorm n (Real.sqrt omegaAbs * r)),
      kgHeunPoly_ode_residual hL]
  constructor
  · intro h_all
    have hvanish : ∀ r > 0, -(((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * ltildeAbs) *
        kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1)) * (Real.sqrt omegaAbs * r) ^ n -
        (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n *
          (Real.sqrt omegaAbs * r) ^ (n + 1) = 0 := fun r hr ↦
      (mul_eq_zero.mp (h_id r hr ▸ h_all r hr)).resolve_left (mul_ne_zero
        (mul_ne_zero hN (kgHeunGauge_ne_zero _ _ _ hr)) (div_ne_zero hrt_pos.ne' hr.ne'))
    have h1 := hvanish (1 / Real.sqrt omegaAbs) (one_div_pos.mpr hrt_pos)
    have h2 := hvanish (2 / Real.sqrt omegaAbs) (div_pos two_pos hrt_pos)
    rw [mul_div_cancel₀ _ hrt_pos.ne', one_pow, one_pow, mul_one, mul_one] at h1
    rw [mul_div_cancel₀ _ hrt_pos.ne'] at h2
    set a :=
      ((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * ltildeAbs) * kgHeunCoeff ltildeAbs A₁ lamNorm (n + 1)
    set b := (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n
    have hlin2 : -a - 2 * b = 0 := (mul_eq_zero.mp (show (2 : ℝ) ^ n * (-a - 2 * b) = 0 by
      rw [show (2 : ℝ) ^ n * (-a - 2 * b) = -a * (2 : ℝ) ^ n - b * (2 : ℝ) ^ (n + 1) by
        rw [pow_succ']; ring]; exact h2)).resolve_left (pow_ne_zero n two_ne_zero)
    exact ⟨(mul_eq_zero.mp (by linarith : a = 0)).resolve_left (by positivity),
      by dsimp only [b] at h1 hlin2; linarith⟩
  · rintro ⟨h1, h2⟩ r hr
    rw [h_id r hr, h1, show (2 * (n : ℝ) - lamNorm) * kgHeunCoeff ltildeAbs A₁ lamNorm n =
      -((lamNorm - 2 * (n : ℝ)) * kgHeunCoeff ltildeAbs A₁ lamNorm n) by ring, h2]; simp

/-- Explicit `n = 1` algebraic truncation check: at `|L̃| = 1/2, A₁ = 1/√2, lamNorm = 2`,
both `A₂ = 0` and `(lamNorm - 2) A₁ = 0`. -/
theorem kgHeunCoeff_two_n1_witness_eq_zero :
    kgHeunCoeff (1 / 2) (1 / Real.sqrt 2) 2 2 = 0 ∧
      (2 - 2 * (1 : ℝ)) * kgHeunCoeff (1 / 2) (1 / Real.sqrt 2) 2 1 = 0 := by
  refine ⟨?_, by ring⟩
  rw [kgHeunCoeff_succ_succ, kgHeunCoeff_one, kgHeunCoeff_zero]; norm_num; ring_nf; norm_num

/-- **Explicit nontrivial `n = 1` exact square-integrable solution witness** of the linear
confinement radial ODE. -/
theorem exists_kgHeunPoly_one_exact_sol :
    let α : ℝ := 1; let Ω : ℝ := 0; let δ : ℝ := 0; let m₀ : ℝ := Real.sqrt 2 / 2
    let e : ℝ := 0; let φB : ℝ := 0; let k : ℝ := 0; let E : ℝ := Real.sqrt 5
    let ℓ : ℤ := 0; let A : ℝ := 1; let υ : ℝ := 2; let κ : ℝ := 1
    let ℒ := kgIrrationalL α δ e φB k ℓ
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs ℒ υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let A₁ := kappaTilde / (2 * omegaAbs ^ (3 / 2 : ℝ))
    let lamNorm := kgLinConfLambdaTilde (kgLinConfLambdaGrave E Ω k m₀ ℒ)
      kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs / omegaAbs
    let R₁ : ℝ → ℝ := fun r ↦
      kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
        kgHeunPoly ltildeAbs A₁ lamNorm 1 (Real.sqrt omegaAbs * r)
    (∀ r > 0, kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        R₁ r = 0) ∧
      R₁ 1 ≠ 0 ∧ IntegrableOn (fun r ↦ R₁ r ^ 2) (Set.Ioi 0) := by
  intro α Ω δ m₀ e φB k E ℓ A υ κ ℒ omegaAbs ltildeAbs kappaTilde A₁ lamNorm R₁
  have hω_sq : kgLinConfOmegaSq Ω E κ = 1 := by simp [kgLinConfOmegaSq_def, Ω, E, κ]
  have hω_abs : omegaAbs = 1 := by simp [omegaAbs, kgLinConfOmegaAbs_def, hω_sq]
  have hL_val : ltildeAbs = 1 / 2 := by
    simp only [ltildeAbs, kgLinConfLtildeAbs_def, ℒ, kgIrrationalL_def, kgMagGaugePhi_def, α, δ,
      e, φB, k, ℓ, υ]; norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have hκ_val : kappaTilde = Real.sqrt 2 := by
    simp [kappaTilde, kgLinConfKappaTilde_def, m₀, κ]; ring
  have hA₁_val : A₁ = 1 / Real.sqrt 2 := by
    dsimp only [A₁]; rw [hω_abs, hκ_val, Real.one_rpow]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt zero_le_two]
  have hlamg_val : kgLinConfLambdaGrave E Ω k m₀ ℒ = 9 / 2 := by
    simp only [kgLinConfLambdaGrave_def, ℒ, kgIrrationalL_def, kgMagGaugePhi_def, α, Ω, δ, m₀, e,
      φB, k, E, ℓ]; norm_num; ring_nf; norm_num
  have hlam_val : lamNorm = 2 := by
    simp only [lamNorm, kgLinConfLambdaTilde_def, hlamg_val, hκ_val, hω_sq, hL_val, hω_abs]
    norm_num
  have hR₁_simp : ∀ r : ℝ, R₁ r =
      r * Real.exp (-(r ^ 2 / 2) - Real.sqrt 2 / 2 * r) * (1 + r / Real.sqrt 2) := fun r ↦ by
    dsimp only [R₁]; rw [hL_val, hA₁_val, hlam_val, hω_abs, hκ_val, Real.sqrt_one, one_mul,
      kgHeunGauge_apply, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, kgHeunPoly_succ,
      kgHeunPoly_zero, kgHeunCoeff_one, pow_one, show -(1 * r ^ 2 / 2) - Real.sqrt 2 / (2 * 1) * r =
        -(r ^ 2 / 2) - Real.sqrt 2 / 2 * r by ring,
      show 1 + 1 / Real.sqrt 2 * r = 1 + r / Real.sqrt 2 by ring]
  refine ⟨?_, by rw [hR₁_simp 1]; positivity, ?_⟩
  · have hiff := (kgRadialODEReal_heunPoly_eq_zero_iff α Ω δ m₀ e φB k E ℓ (A := A) (υ := υ)
      (κ := κ) (N := 1) one_ne_zero one_ne_zero
      (kgLinConfOmegaAbs_pos_of_kappa_ne_zero one_ne_zero) 1).mpr
    have h12 : kgHeunCoeff ltildeAbs A₁ lamNorm 2 = 0 ∧
        (lamNorm - 2 * ((1 : ℕ) : ℝ)) * kgHeunCoeff ltildeAbs A₁ lamNorm 1 = 0 := by
      rw [Nat.cast_one, hL_val, hA₁_val, hlam_val]; exact kgHeunCoeff_two_n1_witness_eq_zero
    dsimp only [omegaAbs, ltildeAbs, kappaTilde, A₁, lamNorm, ℒ] at h12
    simpa only [one_mul] using hiff h12
  · have hcont : ContinuousOn (fun r ↦ R₁ r ^ 2) (Set.Ioi 0) := by
      simp_rw [hR₁_simp]; exact Continuous.continuousOn (by fun_prop)
    refine ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 1024).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun r hr ↦ ?_))
    have hr0 : 0 ≤ r := hr.le; rw [hR₁_simp r]
    have hsqrt2_gt : 1 ≤ Real.sqrt 2 := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt one_le_two
    have hpoly_sq := pow_le_pow_left₀ (by positivity) (show r * (1 + r / Real.sqrt 2) ≤
      32 * Real.exp (r / 4) by
      have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ r / 4)
      have := div_le_self hr0 hsqrt2_gt; nlinarith) 2
    rw [mul_pow (32 : ℝ), ← Real.exp_nat_mul] at hpoly_sq
    have hexp_b : Real.exp (-(r ^ 2 / 2) - Real.sqrt 2 / 2 * r) ^ 2 ≤ Real.exp (-r) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have := sq_nonneg r; have := le_mul_of_one_le_left hr0 hsqrt2_gt; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_right_comm r, mul_pow]
    exact (mul_le_mul hpoly_sq hexp_b (sq_nonneg _) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> [norm_num; ring])

/-! ### 4. Spectral Refutations, Shifted Oscillator Reduction, Non-Vacuity, and `κ = 0` Recovery -/

private lemma kgHeunA1_ne_zero {Ω E m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) :
    kgLinConfKappaTilde m₀ κ / (2 * kgLinConfOmegaAbs Ω E κ ^ (3 / 2 : ℝ)) ≠ 0 := by
  rw [kgLinConfKappaTilde_def]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm₀) hκ) (mul_ne_zero two_ne_zero
    (Real.rpow_pos_of_pos (kgLinConfOmegaAbs_pos_of_kappa_ne_zero hκ) _).ne')

/-- **Refutation 1 (`n = 0` Heun polynomial truncation)**: for any nonzero `A, m₀, κ, N`,
the `n = 0` candidate `R₀(r) = N * kgHeunGauge * 1` never solves `(e29)` on `(0, ∞)` (for any
`λ_grave`), because `A₁ ≠ 0`. -/
theorem not_kgHeunPoly_zero_solves_e29 (α Ω δ e φB k E : ℝ) (ℓ : ℤ)
    {A υ m₀ κ N : ℝ} (hA : A ≠ 0) (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (hN : N ≠ 0) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let A₁ := kappaTilde / (2 * omegaAbs ^ (3 / 2 : ℝ))
    let lamNorm := kgLinConfLambdaTilde (kgLinConfLambdaGrave E Ω k m₀
      (kgIrrationalL α δ e φB k ℓ)) kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs / omegaAbs
    kgHeunCoeff ltildeAbs A₁ lamNorm 1 ≠ 0 ∧
      ¬ (∀ r > 0, kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
          (fun r ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
            kgHeunPoly ltildeAbs A₁ lamNorm 0 (Real.sqrt omegaAbs * r)) r = 0) := by
  intro omegaAbs ltildeAbs kappaTilde A₁ lamNorm
  have hω : 0 < omegaAbs := kgLinConfOmegaAbs_pos_of_kappa_ne_zero hκ
  have hA₁ : A₁ ≠ 0 := kgHeunA1_ne_zero hm₀ hκ
  refine ⟨by rw [kgHeunCoeff_one]; exact hA₁, fun hsol ↦ hA₁ ?_⟩
  have h1 := ((kgRadialODEReal_heunPoly_eq_zero_iff α Ω δ m₀ e φB k E ℓ hA hN hω 0).mp hsol).1
  rw [show (0 : ℕ) + 1 = 1 from rfl, kgHeunCoeff_one] at h1; exact h1

/-- Explicit `r = 1` nonvanishing residual at `n = 0` when `λ̃ = 0`:
equals `N * kgHeunGauge ltildeAbs omegaAbs kappaTilde 1 * √|ω̃| * (-(1 + 2 |L̃|) A₁) ≠ 0`. -/
theorem kgRadialODEReal_heunPoly_zero_at_one_ne_zero (α Ω δ e φB k E : ℝ) (ℓ : ℤ)
    {A υ m₀ κ N : ℝ} (hA : A ≠ 0) (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (hN : N ≠ 0)
    (hlamt : kgLinConfLambdaTilde
        (kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ))
        (kgLinConfKappaTilde m₀ κ) (kgLinConfOmegaSq Ω E κ)
        (kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ) = 0) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let kappaTilde := kgLinConfKappaTilde m₀ κ
    let A₁ := kappaTilde / (2 * omegaAbs ^ (3 / 2 : ℝ))
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (fun r ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
          kgHeunPoly ltildeAbs A₁ 0 0 (Real.sqrt omegaAbs * r)) 1 =
      N * kgHeunGauge ltildeAbs omegaAbs kappaTilde 1 * Real.sqrt omegaAbs *
        (-(1 + 2 * ltildeAbs) * A₁) ∧
      kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (fun r ↦ N * kgHeunGauge ltildeAbs omegaAbs kappaTilde r *
          kgHeunPoly ltildeAbs A₁ 0 0 (Real.sqrt omegaAbs * r)) 1 ≠ 0 := by
  intro omegaAbs ltildeAbs kappaTilde A₁
  have hω : 0 < omegaAbs := kgLinConfOmegaAbs_pos_of_kappa_ne_zero hκ
  have heq := kgRadialODEReal_gauge_mul_comp α Ω δ m₀ e φB k E ℓ (A := A) (υ := υ) (κ := κ)
    (N := N) hA hω one_pos (P := kgHeunPoly ltildeAbs A₁ 0 0)
    (fun s _ ↦ differentiable_kgHeunPoly ltildeAbs A₁ 0 0 (Real.sqrt omegaAbs * s))
    (differentiable_deriv_kgHeunPoly ltildeAbs A₁ 0 0 (Real.sqrt omegaAbs * 1))
  dsimp only at heq ⊢
  rw [show kgLinConfLambdaTilde (kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ))
    kappaTilde (kgLinConfOmegaSq Ω E κ) ltildeAbs / omegaAbs = 0 by rw [hlamt, zero_div],
    kgHeunPoly_ode_residual (kgLinConfLtildeAbs_nonneg _ _), kgHeunCoeff_one, kgHeunCoeff_zero]
    at heq
  simp only [div_one, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_zero, zero_mul, sub_zero,
    mul_one] at heq; rw [← neg_mul] at heq
  have hL := kgLinConfLtildeAbs_nonneg (kgIrrationalL α δ e φB k ℓ) υ
  exact ⟨heq, heq.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero hN (kgHeunGauge_ne_zero _ _ _
    one_pos)) (Real.sqrt_pos.mpr hω).ne') (mul_ne_zero (by linarith) (kgHeunA1_ne_zero hm₀ hκ))⟩

/-- Physical linear-confinement `(e40)`/`(e41)` contradiction at `n = 0`: for any nonzero
`m₀, κ` and sequence `A : ℤ → ℝ` with `A 0 = 1` and `A (-1) = 0`, `0 ≤ |L̃|` and `A₁ ≠ 0`
preclude repaired `(e40)`, literal `(e40)`, and literal `(e41)` at `n = 0`, and hence also
preclude repaired `(e39)` at `j = 0` paired with `A 1 = 0`. -/
theorem not_kgHeunRecurrenceE40Rep_zero_linConf (α Ω δ e φB k E : ℝ) (ℓ : ℤ)
    {υ m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) {A : ℤ → ℝ}
    (hA₀ : A 0 = 1) (hAm₁ : A (-1) = 0) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let ltildeAbs := kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ
    let A₁ := kgLinConfKappaTilde m₀ κ / (2 * omegaAbs ^ (3 / 2 : ℝ))
    ¬ kgHeunRecurrenceE40Rep ltildeAbs A₁ 0 A ∧
      ¬ kgHeunRecurrenceE40Lit ltildeAbs A₁ omegaAbs 0 A ∧
      ¬ kgHeunRecurrenceE41Lit ltildeAbs omegaAbs A ∧
      ¬ (kgHeunRecurrenceE39Rep ltildeAbs A₁ 0 A 0 ∧ A 1 = 0) := by
  intro omegaAbs ltildeAbs A₁
  have hL : 0 ≤ ltildeAbs := kgLinConfLtildeAbs_nonneg _ _
  have hA₁ : A₁ ≠ 0 := kgHeunA1_ne_zero hm₀ hκ
  refine ⟨not_kgHeunRecurrenceE40Rep_zero_of_nonneg hL hA₀ hAm₁ hA₁,
    not_kgHeunRecurrenceE40Lit_zero_of_nonneg hL hA₀ hAm₁ hA₁,
    not_kgHeunRecurrenceE41Lit_of_nonneg hL hA₀ hAm₁, fun ⟨h39, hA1z⟩ ↦
      not_kgHeunRecurrenceE40Rep_zero_of_nonneg hL hA₀ hAm₁ hA₁
        (kgHeunRecurrenceE40Rep_of_e39Rep h39 (by simpa using hA1z))⟩

/-- Shift parameter `η = m₀ κ / ω̃²` for the shifted harmonic oscillator reduction. -/
def kgLinConfEta (m₀ κ omegaSq : ℝ) : ℝ := m₀ * κ / omegaSq

theorem kgLinConfEta_def (m₀ κ omegaSq : ℝ) :
    kgLinConfEta m₀ κ omegaSq = m₀ * κ / omegaSq := by rfl

/-- Shifted oscillator eigenvalue parameter `Λ̃ = λ_grave + m₀² κ² / ω̃²`. -/
def kgLinConfBigLambdaTilde (lamGrave m₀ κ omegaSq : ℝ) : ℝ :=
  lamGrave + m₀ ^ 2 * κ ^ 2 / omegaSq

theorem kgLinConfBigLambdaTilde_def (lamGrave m₀ κ omegaSq : ℝ) :
    kgLinConfBigLambdaTilde lamGrave m₀ κ omegaSq =
      lamGrave + m₀ ^ 2 * κ ^ 2 / omegaSq := by rfl

/-- Unshifted completion of the square for the shifted oscillator (`|L̃| = 1/2`, `0 < ω̃²`). -/
theorem kgRadialODEReal_shifted_oscillator_unshifted (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ r : ℝ} (hA : A ≠ 0) (hr : 0 < r)
    (hL : kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2)
    (hω_sq : 0 < kgLinConfOmegaSq Ω E κ) (R : ℝ → ℝ) :
    let omegaSq := kgLinConfOmegaSq Ω E κ
    let eta := kgLinConfEta m₀ κ omegaSq
    let bigLamTilde := kgLinConfBigLambdaTilde
      (kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) m₀ κ omegaSq
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s) R r =
      deriv (deriv R) r + (-omegaSq * (r + eta) ^ 2 + bigLamTilde) * R r := by
  intro omegaSq eta bigLamTilde
  rw [kgRadialODEReal_linearConfinement α Ω δ m₀ e φB k E ℓ hA hr, hL]
  dsimp only [eta, bigLamTilde, omegaSq]; rw [kgLinConfEta_def, kgLinConfBigLambdaTilde_def]
  congr 1; field_simp [hω_sq.ne']; ring

/-- **Shifted harmonic oscillator reduction**: at `|L̃| = 1/2, 0 < ω̃²`, substituting
`R(r) = Q(r + η)` yields `Q''(r + η) + (-ω̃² (r + η)² + Λ̃) Q(r + η)`. -/
theorem kgRadialODEReal_shifted_oscillator (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ κ r : ℝ} (hA : A ≠ 0) (hr : 0 < r)
    (hL : kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2)
    (hω_sq : 0 < kgLinConfOmegaSq Ω E κ) (Q : ℝ → ℝ) :
    let omegaSq := kgLinConfOmegaSq Ω E κ
    let eta := kgLinConfEta m₀ κ omegaSq
    let bigLamTilde := kgLinConfBigLambdaTilde
      (kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) m₀ κ omegaSq
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (fun s ↦ Q (s + eta)) r =
      deriv (deriv Q) (r + eta) + (-omegaSq * (r + eta) ^ 2 + bigLamTilde) * Q (r + eta) := by
  intro omegaSq eta bigLamTilde
  rw [kgRadialODEReal_shifted_oscillator_unshifted α Ω δ m₀ e φB k E ℓ hA hr hL hω_sq,
    show deriv (fun s ↦ Q (s + eta)) = fun s ↦ deriv Q (s + eta) from
      funext fun s ↦ deriv_comp_add_const Q eta s, deriv_comp_add_const (deriv Q) eta r]

/-- Shifted-oscillator ground-state radial wavefunction
`u₀(r) = (r + η) exp(-|ω̃| (r + η)² / 2)`, proportional to
`(r + η) exp(-|ω̃| r² / 2 - m₀ κ r / |ω̃|)` in Appendix 6.1 (`Ae11` at `n_r = 0`). -/
def kgShiftedOscGroundU0 (omegaAbs eta r : ℝ) : ℝ :=
  (r + eta) * Real.exp (-(omegaAbs * (r + eta) ^ 2 / 2))

theorem kgShiftedOscGroundU0_def (omegaAbs eta : ℝ) :
    kgShiftedOscGroundU0 omegaAbs eta = fun r ↦
      (r + eta) * Real.exp (-(omegaAbs * (r + eta) ^ 2 / 2)) := by rfl

@[grind =] theorem kgShiftedOscGroundU0_apply (omegaAbs eta r : ℝ) :
    kgShiftedOscGroundU0 omegaAbs eta r =
      (r + eta) * Real.exp (-(omegaAbs * (r + eta) ^ 2 / 2)) := by rfl

/-- Exact scaling relation matching the unshifted Gaussian-linear prefactor of Appendix 6.1:
`exp(|ω̃| η² / 2) * kgShiftedOscGroundU0 |ω̃| η r = (r + η) exp(-|ω̃| r² / 2 - |ω̃| η r)`. -/
theorem kgShiftedOscGroundU0_eq_unshifted_exp (omegaAbs eta r : ℝ) :
    Real.exp (omegaAbs * eta ^ 2 / 2) * kgShiftedOscGroundU0 omegaAbs eta r =
      (r + eta) * Real.exp (-(omegaAbs * r ^ 2 / 2) - omegaAbs * eta * r) := by
  rw [kgShiftedOscGroundU0_apply, mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- At `r = 0`, the shifted-oscillator ground state has finite amplitude
`u₀(0) = η exp(-|ω̃| η² / 2)`, which is nonzero whenever `η ≠ 0` (`m₀ κ ≠ 0`). -/
theorem kgShiftedOscGroundU0_nonzero_at_origin (omegaAbs : ℝ) {eta : ℝ} (hη : eta ≠ 0) :
    kgShiftedOscGroundU0 omegaAbs eta 0 = eta * Real.exp (-(omegaAbs * eta ^ 2 / 2)) ∧
      kgShiftedOscGroundU0 omegaAbs eta 0 ≠ 0 ∧
      Tendsto (kgShiftedOscGroundU0 omegaAbs eta) (𝓝[>] 0)
        (𝓝 (kgShiftedOscGroundU0 omegaAbs eta 0)) := by
  have hval : kgShiftedOscGroundU0 omegaAbs eta 0 = eta * Real.exp (-(omegaAbs * eta ^ 2 / 2)) := by
    rw [kgShiftedOscGroundU0_apply, zero_add]
  have hcont : Continuous (kgShiftedOscGroundU0 omegaAbs eta) := by
    rw [kgShiftedOscGroundU0_def]; fun_prop
  exact ⟨hval, hval ▸ mul_ne_zero hη (Real.exp_pos _).ne', hcont.continuousAt.continuousWithinAt⟩

private lemma hasDerivAt_kgShiftedOscGroundU0 (omegaAbs eta r : ℝ) :
    HasDerivAt (kgShiftedOscGroundU0 omegaAbs eta)
      ((1 - omegaAbs * (r + eta) ^ 2) * Real.exp (-(omegaAbs * (r + eta) ^ 2 / 2))) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + eta) 1 r := (hasDerivAt_id r).add_const eta
  have harg : HasDerivAt (fun s : ℝ ↦ -(omegaAbs * (s + eta) ^ 2 / 2))
      (-(omegaAbs * (r + eta))) r :=
    (((hlin.pow 2).const_mul omegaAbs).div_const 2).neg.congr_deriv (by ring)
  rw [kgShiftedOscGroundU0_def]; exact (hlin.mul harg.exp).congr_deriv (by ring)

private lemma deriv_deriv_kgShiftedOscGroundU0 (omegaAbs eta r : ℝ) :
    deriv (deriv (kgShiftedOscGroundU0 omegaAbs eta)) r =
      (omegaAbs ^ 2 * (r + eta) ^ 2 - 3 * omegaAbs) * kgShiftedOscGroundU0 omegaAbs eta r := by
  rw [show deriv (kgShiftedOscGroundU0 omegaAbs eta) = fun s : ℝ ↦
      (1 - omegaAbs * (s + eta) ^ 2) * Real.exp (-(omegaAbs * (s + eta) ^ 2 / 2)) from
    funext fun s ↦ (hasDerivAt_kgShiftedOscGroundU0 omegaAbs eta s).deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ s + eta) 1 r := (hasDerivAt_id r).add_const eta
  have hpre : HasDerivAt (fun s : ℝ ↦ 1 - omegaAbs * (s + eta) ^ 2)
      (-2 * omegaAbs * (r + eta)) r :=
    (((hlin.pow 2).const_mul omegaAbs).const_sub 1).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ -(omegaAbs * (s + eta) ^ 2 / 2))
      (-(omegaAbs * (r + eta))) r :=
    (((hlin.pow 2).const_mul omegaAbs).div_const 2).neg.congr_deriv (by ring)
  exact ((hpre.mul harg.exp).congr_deriv (by rw [kgShiftedOscGroundU0_apply]; ring)).deriv

private lemma integrableOn_sq_kgShiftedOscGroundU0 {omegaAbs : ℝ} (hω : 0 < omegaAbs) (eta : ℝ) :
    IntegrableOn (fun r ↦ kgShiftedOscGroundU0 omegaAbs eta r ^ 2) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun r ↦ kgShiftedOscGroundU0 omegaAbs eta r ^ 2) (Set.Ioi 0) := by
    rw [kgShiftedOscGroundU0_def]; exact Continuous.continuousOn (by fun_prop)
  set C : ℝ := 2 / omegaAbs * Real.exp (omegaAbs * (1 / 2 + |eta|) ^ 2 / 2)
  refine ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < omegaAbs / 2)).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r _ ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), kgShiftedOscGroundU0_apply, mul_pow,
    ← Real.exp_nat_mul]
  have h2 : omegaAbs * (r + eta) ^ 2 / 2 ≤ Real.exp (omegaAbs * (r + eta) ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (omegaAbs * (r + eta) ^ 2 / 2)]
  have hpoly : (r + eta) ^ 2 ≤ (2 / omegaAbs) * Real.exp (omegaAbs * (r + eta) ^ 2 / 2) := by
    simpa [show 2 / omegaAbs * (omegaAbs * (r + eta) ^ 2 / 2) = (r + eta) ^ 2 by
      field_simp [hω.ne']] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / omegaAbs)
  have hexp_le : Real.exp (omegaAbs * (r + eta) ^ 2 / 2) *
      Real.exp ((2 : ℕ) * -(omegaAbs * (r + eta) ^ 2 / 2)) ≤
      Real.exp (omegaAbs * (1 / 2 + |eta|) ^ 2 / 2) * Real.exp (-(omegaAbs / 2) * r) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast
    have h1 : 0 ≤ omegaAbs * (r + eta - 1 / 2) ^ 2 := mul_nonneg hω.le (sq_nonneg _)
    have h2 : 0 ≤ omegaAbs * (|eta| + eta + |eta| ^ 2) :=
      mul_nonneg hω.le (add_nonneg (by linarith [neg_abs_le eta]) (sq_nonneg _))
    linarith [h1, h2, show omegaAbs * (1 / 2 + |eta|) ^ 2 / 2 + -(omegaAbs / 2) * r -
      (omegaAbs * (r + eta) ^ 2 / 2 + 2 * -(omegaAbs * (r + eta) ^ 2 / 2)) =
      (omegaAbs * (r + eta - 1 / 2) ^ 2 + omegaAbs * (|eta| + eta + |eta| ^ 2)) / 2 by ring]
  refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_
  simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- **Positive shifted-oscillator ground-state verification (`Ae1`, `Ae11`–`Ae12` at `n_r = 0`)**:
for `A ≠ 0`, `0 < |ω̃|`, `|L̃| = 1/2`, and the `n_r = 0` eigenvalue
`λ_grave = 2 |ω̃| (3/2) - m₀² κ² / ω̃²`, the smooth function
`u₀(r) = (r + η) exp(-|ω̃| (r + η)² / 2)` is a nontrivial, `L²((0, ∞))`-integrable, exponentially
decaying exact solution of `(e29)`/`(Ae1)` with finite amplitude `u₀(0) = η exp(-|ω̃| η² / 2)`
(nonzero whenever `m₀ κ ≠ 0`). -/
theorem kgShiftedOscGroundU0_exact_sol
    {α Ω δ e φB k E m₀ κ υ A : ℝ} {ℓ : ℤ}
    (hA : A ≠ 0) (hω : 0 < kgLinConfOmegaAbs Ω E κ)
    (hL : kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2)
    (hlam : kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ) =
      2 * kgLinConfOmegaAbs Ω E κ * (3 / 2 : ℝ) - m₀ ^ 2 * κ ^ 2 / kgLinConfOmegaSq Ω E κ) :
    let omegaSq := kgLinConfOmegaSq Ω E κ
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let eta := kgLinConfEta m₀ κ omegaSq
    let u₀ := kgShiftedOscGroundU0 omegaAbs eta
    (∀ r ∈ Set.Ioi (0 : ℝ),
      kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun s ↦ κ * s) u₀ r = 0) ∧
      IntegrableOn (fun r ↦ u₀ r ^ 2) (Set.Ioi 0) ∧
      (∃ r ∈ Set.Ioi (0 : ℝ), u₀ r ≠ 0) := by
  intro omegaSq omegaAbs eta u₀
  have hω_sq_eq : omegaSq = omegaAbs ^ 2 := (kgLinConfOmegaAbs_sq Ω E κ).symm
  have hω_sq_pos : 0 < omegaSq := hω_sq_eq ▸ sq_pos_of_pos hω
  have hΛ_val : kgLinConfBigLambdaTilde
      (kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) m₀ κ omegaSq =
      3 * omegaAbs := by rw [kgLinConfBigLambdaTilde_def, hlam]; ring
  refine ⟨fun r hr ↦ ?_, integrableOn_sq_kgShiftedOscGroundU0 hω eta, ?_⟩
  · have hshift := kgRadialODEReal_shifted_oscillator_unshifted α Ω δ m₀ e φB k E ℓ hA hr hL
      hω_sq_pos u₀
    dsimp only at hshift
    rw [hshift, deriv_deriv_kgShiftedOscGroundU0, show kgLinConfOmegaSq Ω E κ = omegaSq from rfl,
      show kgLinConfEta m₀ κ omegaSq = eta from rfl, hΛ_val, hω_sq_eq]; ring
  · refine ⟨max 1 (-eta + 1), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    dsimp only [u₀]; rw [kgShiftedOscGroundU0_apply]
    exact mul_ne_zero (by linarith [le_max_right (1 : ℝ) (-eta + 1)]) (Real.exp_pos _).ne'

/-- 4D separated Klein-Gordon solution witness for the shifted-oscillator `n_r = 0` ground state
`u₀(r) = (r + η) exp(-|ω̃| (r + η)² / 2)` at `|L̃| = 1/2`. -/
theorem kgOperatorE8Repaired_kgShiftedOscGroundU0_eq_zero
    {α Ω δ e φB k E m₀ κ υ A : ℝ} {ℓ : ℤ}
    (hα : α ≠ 0) (hA : 0 < A) (hω : 0 < kgLinConfOmegaAbs Ω E κ)
    (hL : kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2)
    (hlam : kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ) =
      2 * kgLinConfOmegaAbs Ω E κ * (3 / 2 : ℝ) - m₀ ^ 2 * κ ^ 2 / kgLinConfOmegaSq Ω E κ) :
    let omegaAbs := kgLinConfOmegaAbs Ω E κ
    let eta := kgLinConfEta m₀ κ (kgLinConfOmegaSq Ω E κ)
    ∀ x : EuclideanSpace ℝ (Fin 4), 0 < x 1 →
      kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 φB)
        (fun s ↦ A * s ^ υ) (fun s ↦ κ * s)
        (kgSeparatedAnsatz E k ℓ (fun s ↦ (kgShiftedOscGroundU0 omegaAbs eta s : ℂ))) x = 0 := by
  intro omegaAbs eta x hx1
  have hRC2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ (kgShiftedOscGroundU0 omegaAbs eta s : ℂ)) (x 1) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1)
      ((show ContDiff ℝ 2 (kgShiftedOscGroundU0 omegaAbs eta) by
        rw [kgShiftedOscGroundU0_def]; fun_prop).contDiffAt)
  rw [kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff hα ℓ (g := fun s ↦ A * s ^ υ)
    hx1 (mul_pos hA (Real.rpow_pos_of_pos hx1 υ))
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx1.ne')) hRC2,
    kgRadialODEReal_iff_complex]
  exact (kgShiftedOscGroundU0_exact_sol hA.ne' hω hL hlam).1 (x 1) hx1

/-- **Full-hypothesis non-vacuity witness** for the `|L̃| = 1/2, n_r = 0` shifted-oscillator
ground state (`(e33)`/`(Ae12)`): rational parameters satisfying every condition including `hL`
and `hlam`. -/
theorem exists_linConf_ground_state_full_hypotheses_witness :
    ∃ (α Ω δ e φB k E m₀ κ υ A : ℝ) (ℓ : ℤ),
      α ≠ 0 ∧ 0 < A ∧ m₀ ≠ 0 ∧ κ ≠ 0 ∧
        kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2 ∧
        0 < kgLinConfOmegaAbs Ω E κ ∧ kgLinConfEta m₀ κ (kgLinConfOmegaSq Ω E κ) ≠ 0 ∧
        kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ) =
          2 * kgLinConfOmegaAbs Ω E κ * (3 / 2 : ℝ) -
            m₀ ^ 2 * κ ^ 2 / kgLinConfOmegaSq Ω E κ := by
  refine ⟨1, 3 / 4, 0, 0, 0, 0, 4, 5 / 3, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩ <;> simp only [kgLinConfLtildeAbs_def, kgIrrationalL_def,
      kgMagGaugePhi_def, kgLinConfOmegaAbs_def, kgLinConfOmegaSq_def, kgLinConfEta_def,
      kgLinConfLambdaGrave_def] <;> norm_num <;> first
    | rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    | rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- **Standing-hypothesis non-vacuity witness** exhibiting concrete parameters satisfying the
standing linear-confinement and shifted-oscillator hypotheses of `(e29)`–`(e33)`, `(e38)`, and
`(Ae1)`–`(Ae12)` simultaneously. -/
theorem exists_heun_standing_hypotheses_witness :
    ∃ (α Ω δ e φB k E m₀ κ υ A : ℝ) (ℓ : ℤ),
      α ≠ 0 ∧ 0 < A ∧ m₀ ≠ 0 ∧ κ ≠ 0 ∧
        kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ = 1 / 2 ∧
        0 < kgLinConfOmegaAbs Ω E κ ∧ kgLinConfEta m₀ κ (kgLinConfOmegaSq Ω E κ) ≠ 0 := by
  obtain ⟨α, Ω, δ, e, φB, k, E, m₀, κ, υ, A, ℓ, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    exists_linConf_ground_state_full_hypotheses_witness
  exact ⟨α, Ω, δ, e, φB, k, E, m₀, κ, υ, A, ℓ, h1, h2, h3, h4, h5, h6, h7⟩

/-- `κ = 0` parameter recovery: `ω̃² = (Ω E)²`, `|ω̃| = |Ω E|`, `κ̃ = 0`. -/
theorem kgLinConfOmegaSq_kappa_zero (Ω E : ℝ) :
    kgLinConfOmegaSq Ω E 0 = (Ω * E) ^ 2 := by rw [kgLinConfOmegaSq_def]; ring

theorem kgLinConfOmegaAbs_kappa_zero (Ω E : ℝ) : kgLinConfOmegaAbs Ω E 0 = |Ω * E| := by
  rw [kgLinConfOmegaAbs_def, kgLinConfOmegaSq_kappa_zero, Real.sqrt_sq_eq_abs]

theorem kgLinConfKappaTilde_kappa_zero (m₀ : ℝ) :
    kgLinConfKappaTilde m₀ 0 = 0 := by rw [kgLinConfKappaTilde_def]; ring

/-- `κ = 0, υ = 0` recovery of the constant-mass Klein-Gordon oscillator ODE. -/
theorem kgRadialODEReal_kappa_zero_upsilon_zero (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A r : ℝ} (hA : A ≠ 0) (hr : 0 < r) (R : ℝ → ℝ) :
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun _ ↦ A) (fun _ ↦ 0) R r =
      deriv (deriv R) r +
        (-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 - (Ω * E) ^ 2 * r ^ 2 +
          kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r := by
  simpa only [Real.rpow_zero, mul_one, mul_zero, zero_mul, sub_zero, kgLinConfLtildeAbs_sq,
    kgLinConfOmegaSq_kappa_zero, zero_pow two_ne_zero, zero_div, add_zero] using
    kgRadialODEReal_linearConfinement α Ω δ m₀ e φB k E ℓ (υ := 0) (κ := 0) hA hr R

/-- `κ = 0` recovery of the power-law PDM Klein-Gordon oscillator ODE. -/
theorem kgRadialODEReal_kappa_zero (α Ω δ m₀ e φB k E : ℝ) (ℓ : ℤ)
    {A υ r : ℝ} (hA : A ≠ 0) (hr : 0 < r) (R : ℝ → ℝ) :
    kgRadialODEReal α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A * s ^ υ) (fun _ ↦ 0) R r =
      deriv (deriv R) r +
        (-(kgLinConfLtildeAbs (kgIrrationalL α δ e φB k ℓ) υ ^ 2 - 1 / 4) / r ^ 2 -
          (Ω * E) ^ 2 * r ^ 2 +
          kgLinConfLambdaGrave E Ω k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r := by
  simpa only [mul_zero, zero_mul, kgLinConfOmegaSq_kappa_zero, sub_zero] using
    kgRadialODEReal_linearConfinement α Ω δ m₀ e φB k E ℓ (υ := υ) (κ := 0) hA hr R

/-- `κ = 0` recovery of the PDM oscillator spectrum from the repaired spectrum. -/
theorem kgLinConfSpectrumRepRHS_kappa_zero (Ω E m₀ ℒ υ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumRepRHS Ω E 0 m₀ ℒ υ n_r =
      2 * |Ω * E| * (2 * (n_r : ℝ) + kgLinConfLtildeAbs ℒ υ + 1) := by
  rw [kgLinConfSpectrumRepRHS_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]; ring

/-- `κ = 0, υ = 0` recovery of the constant-mass oscillator spectrum. -/
theorem kgLinConfSpectrumRepRHS_kappa_zero_upsilon_zero (Ω E m₀ ℒ : ℝ) (n_r : ℕ) :
    kgLinConfSpectrumRepRHS Ω E 0 m₀ ℒ 0 n_r = 2 * |Ω * E| * (2 * (n_r : ℝ) + |ℒ| + 1) := by
  rw [kgLinConfSpectrumRepRHS_kappa_zero, kgLinConfLtildeAbs_def, zero_pow two_ne_zero, zero_div,
    add_zero, Real.sqrt_sq_eq_abs]

end Papers.arxiv_2211_00932
