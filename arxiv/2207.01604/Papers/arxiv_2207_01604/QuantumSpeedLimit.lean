module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyong-Hao Chen, "Lower bounds for adiabatic
   quantum algorithms by quantum speed limits", arXiv:2207.01604v1,
   https://arxiv.org/abs/2207.01604, DOI: https://doi.org/10.1103/physrevresearch.5.033175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Speed Limit Framework for Adiabatic Quantum Algorithms

This file formalizes the general Hilbert-space formalism and runtime lower-bound inequalities of
Jyong-Hao Chen, *Lower bounds for adiabatic quantum algorithms by quantum speed limits*
(`arXiv:2207.01604v1`, main text Formalism and Supplemental Material Section S1).

## Main definitions

- `expectVal`: expectation value `⟨ψ | H | ψ⟩` (as a real number).
- `quantumVariance` / `quantumUncertainty`: variance `⟨H²⟩ - ⟨H⟩²` and standard deviation `δE`.
- `fidelity` / `buresAngle`: squared overlap `|⟨φ | ψ⟩|²` and Bures angle `arccos |⟨ψ | φ⟩|`.
- `adiabaticHamiltonian`: linear interpolation `H_s = (1 - s) H₀ + s H₁`
  (`eq: define generic adiabatic Hamiltonian`).
- `uncertaintyIntegral` / `cappedUncertaintyIntegral`: `R(T) = ∫_0^T δE₀(t) dt` and
  `R̃(T) = min(R(T), π / 2)` (`eq: define the function R`).
- `scheduleAvg`: time average `s̄(T) = T⁻¹ ∫_0^T s(t) dt`.
- `IsSchrodingerEvolution`: `i ∂_t |ψ(t)⟩ = H(t) |ψ(t)⟩`.
- `SatisfiesMomentsCondition`: `⟨H₁²⟩₀ = ⟨H₁⟩₀` (`eq: condition for using our formalism`).

## Main results

- `fidelity_sub_overlap_le_sin_buresAngle`: `|F - C| ≤ sin θ` (first inequality of
  `eq: the main inequality of the previous work`).
- `buresAngle_le_uncertaintyIntegral`: quantum speed limit `θ(T) ≤ R(T)` proved directly from
  the time-dependent Schrödinger equation under standard Lean axioms.
- `fidelity_sub_overlap_le_sin_cappedUncertaintyIntegral`: full inequality
  `eq: the main inequality of the previous work`.
- `runtime_lower_bound`: necessary runtime condition `eq: main inequality original form`
  (Supplemental Material Section S1).
- `adiabatic_runtime_lower_bound` and `adiabatic_runtime_lower_bound_schedule_free`:
  runtime bounds `eq: lower bound on adiabatic runtime` and its schedule-independent consequence
  for `eq: lower bound on adiabatic runtime asymptotic`.
- `quantumUncertainty_of_momentsCondition`, `two_le_inv_quantumUncertainty_of_momentsCondition`,
  and `not_tendsto_inv_quantumUncertainty_zero`: consequences of the moments condition
  (`eq: final Hamiltonian of projector like condition`,
  `eq: minimal runtime for projector Hamiltonian`).
-/

public section

namespace Papers.arxiv_2207_01604

open scoped InnerProductSpace Topology
open MeasureTheory Set Filter

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Expectation value `Re ⟨ψ, H ψ⟩` of an operator `H` in state `ψ`. For self-adjoint `H`,
`⟨ψ, H ψ⟩` is real and equals `(expectVal H ψ : ℂ)`. -/
noncomputable def expectVal (H : E →L[ℂ] E) (ψ : E) : ℝ :=
  (⟪ψ, H ψ⟫_ℂ).re

/-- Quantum variance `⟨H²⟩_ψ - ⟨H⟩_ψ²` of an operator `H` in state `ψ`. -/
noncomputable def quantumVariance (H : E →L[ℂ] E) (ψ : E) : ℝ :=
  expectVal (H * H) ψ - (expectVal H ψ) ^ 2

/-- Quantum uncertainty `δE = √(⟨H²⟩_ψ - ⟨H⟩_ψ²)` (`eq: define the function R`,
`eq: uncertainty of driving term final form`). -/
noncomputable def quantumUncertainty (H : E →L[ℂ] E) (ψ : E) : ℝ :=
  Real.sqrt (quantumVariance H ψ)

/-- Pure-state fidelity `|⟨φ, ψ⟩|²` (used for both adiabatic fidelity `F(λ)` and
ground-state overlap `C(λ)`). -/
noncomputable def fidelity (φ ψ : E) : ℝ :=
  ‖⟪φ, ψ⟫_ℂ‖ ^ 2

/-- Bures angle `θ(ψ, φ) = arccos |⟨ψ, φ⟩|` between pure states. -/
noncomputable def buresAngle (ψ φ : E) : ℝ :=
  Real.arccos ‖⟪ψ, φ⟫_ℂ‖

/-- Generic linear adiabatic Hamiltonian `H_s = (1 - s) H₀ + s H₁`
(`eq: define generic adiabatic Hamiltonian`, `main.tex:86-90`). -/
noncomputable def adiabaticHamiltonian (H₀ H₁ : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E :=
  ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁

/-- Time average `s̄(T) = T⁻¹ ∫_0^T s(t) dt` of a schedule function `s`. -/
noncomputable def scheduleAvg (s : ℝ → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, s t

/-- Time integral `R(T) = ∫_0^T δE₀(t) dt` of the initial-state quantum uncertainty
(`eq: define the function R`, `main.tex:181-197`). -/
noncomputable def uncertaintyIntegral (H : ℝ → E →L[ℂ] E) (ψ₀ : E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, quantumUncertainty (H t) ψ₀

/-- Capped uncertainty integral `R̃(T) = min(R(T), π / 2)`
(`eq: the main inequality of the previous work`, `main.tex:177-180`). -/
noncomputable def cappedUncertaintyIntegral (H : ℝ → E →L[ℂ] E) (ψ₀ : E) (T : ℝ) : ℝ :=
  min (uncertaintyIntegral H ψ₀ T) (Real.pi / 2)

/-- Time-dependent Schrödinger equation `i ∂_t |ψ(t)⟩ = H(t) |ψ(t)⟩` on `[0, T]`,
equivalently `∂_t |ψ(t)⟩ = -i H(t) |ψ(t)⟩`. -/
def IsSchrodingerEvolution (H : ℝ → E →L[ℂ] E) (ψ : ℝ → E) (T : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ψ (-Complex.I • H t (ψ t)) t

/-- Moments condition `⟨H₁²⟩₀ = ⟨H₁⟩₀` (`eq: condition for using our formalism`,
`main.tex:304-310`). -/
def SatisfiesMomentsCondition (H₁ : E →L[ℂ] E) (ψ₀ : E) : Prop :=
  expectVal (H₁ * H₁) ψ₀ = expectVal H₁ ψ₀

/-- Characterization of `expectVal` as the real part of `⟪ψ, H ψ⟫_ℂ`. -/
theorem expectVal_eq_re_inner (H : E →L[ℂ] E) (ψ : E) :
    expectVal H ψ = (⟪ψ, H ψ⟫_ℂ).re := by
  rfl

/-- Characterization of `fidelity` as the squared norm of the inner product. -/
theorem fidelity_eq_norm_sq (φ ψ : E) :
    fidelity φ ψ = ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  rfl

/-- Characterization of `quantumUncertainty` in terms of `expectVal`. -/
theorem quantumUncertainty_eq_sqrt_sub (H : E →L[ℂ] E) (ψ : E) :
    quantumUncertainty H ψ = Real.sqrt (expectVal (H * H) ψ - (expectVal H ψ) ^ 2) := by
  rfl

/-- Characterization of `SatisfiesMomentsCondition`. -/
theorem satisfiesMomentsCondition_iff (H₁ : E →L[ℂ] E) (ψ₀ : E) :
    SatisfiesMomentsCondition H₁ ψ₀ ↔ expectVal (H₁ * H₁) ψ₀ = expectVal H₁ ψ₀ := by
  rfl

/-- Characterization of `adiabaticHamiltonian`. -/
theorem adiabaticHamiltonian_eq (H₀ H₁ : E →L[ℂ] E) (s : ℝ) :
    adiabaticHamiltonian H₀ H₁ s = ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁ := by
  rfl

/-- For a self-adjoint operator `H`, the expectation value `⟪ψ, H ψ⟫_ℂ` is purely real. -/
theorem inner_selfAdjoint_im_eq_zero [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ψ : E) : (⟪ψ, H ψ⟫_ℂ).im = 0 := by
  have hsym : ⟪H ψ, ψ⟫_ℂ = ⟪ψ, H ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp hH)]
  have hconj : starRingEnd ℂ ⟪ψ, H ψ⟫_ℂ = ⟪ψ, H ψ⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a self-adjoint operator `H`, `⟪ψ, H ψ⟫_ℂ = (expectVal H ψ : ℂ)`. -/
theorem inner_selfAdjoint_eq_expectVal [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ψ : E) : ⟪ψ, H ψ⟫_ℂ = (expectVal H ψ : ℂ) := by
  apply Complex.ext
  · simp [expectVal]
  · simp [inner_selfAdjoint_im_eq_zero hH ψ]

/-- For a self-adjoint operator `H`, `expectVal (H * H) ψ = ‖H ψ‖ ^ 2`. -/
theorem expectVal_mul_self [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ : E) :
    expectVal (H * H) ψ = ‖H ψ‖ ^ 2 := by
  have h1 : ⟪ψ, (H * H) ψ⟫_ℂ = ⟪H ψ, H ψ⟫_ℂ := by
    change ⟪ψ, H (H ψ)⟫_ℂ = ⟪H ψ, H ψ⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp hH)]
  unfold expectVal
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- For a self-adjoint operator `H` and unit state `ψ`, the quantum variance equals the squared
norm of the centered vector `(H - ⟨H⟩ I) ψ`. -/
theorem quantumVariance_eq_norm_sq [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ : E} (hψ : ‖ψ‖ = 1) :
    quantumVariance H ψ = ‖H ψ - (expectVal H ψ : ℂ) • ψ‖ ^ 2 := by
  have hinner : ⟪ψ, H ψ⟫_ℂ = (expectVal H ψ : ℂ) := inner_selfAdjoint_eq_expectVal hH ψ
  have hinner' : ⟪H ψ, ψ⟫_ℂ = (expectVal H ψ : ℂ) := by
    rw [← inner_conj_symm, hinner, Complex.conj_ofReal]
  have hnorm : ‖H ψ - (expectVal H ψ : ℂ) • ψ‖ ^ 2 =
      ‖H ψ‖ ^ 2 - 2 * ((expectVal H ψ : ℂ) * ⟪H ψ, ψ⟫_ℂ).re +
        ‖(expectVal H ψ : ℂ) • ψ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
    rfl
  rw [hnorm, hinner', norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hre : ((expectVal H ψ : ℂ) * (expectVal H ψ : ℂ)).re = (expectVal H ψ) ^ 2 := by
    norm_cast
    ring
  rw [hre, quantumVariance, expectVal_mul_self hH ψ]
  ring

/-- The quantum variance of a self-adjoint operator on a unit state is nonnegative. -/
theorem quantumVariance_nonneg [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ : E} (hψ : ‖ψ‖ = 1) : 0 ≤ quantumVariance H ψ := by
  rw [quantumVariance_eq_norm_sq hH hψ]
  positivity

/-- The quantum uncertainty equals the norm of the centered vector `(H - ⟨H⟩ I) ψ`. -/
theorem quantumUncertainty_eq_norm [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ : E} (hψ : ‖ψ‖ = 1) :
    quantumUncertainty H ψ = ‖H ψ - (expectVal H ψ : ℂ) • ψ‖ := by
  rw [quantumUncertainty, quantumVariance_eq_norm_sq hH hψ, Real.sqrt_sq (norm_nonneg _)]

/-- Quantum uncertainty is always nonnegative. -/
theorem quantumUncertainty_nonneg (H : E →L[ℂ] E) (ψ : E) : 0 ≤ quantumUncertainty H ψ :=
  Real.sqrt_nonneg _

/-- Fidelity is nonnegative. -/
theorem fidelity_nonneg (φ ψ : E) : 0 ≤ fidelity φ ψ := by
  unfold fidelity; positivity

/-- Fidelity between unit vectors is at most `1`. -/
theorem fidelity_le_one {φ ψ : E} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) : fidelity φ ψ ≤ 1 := by
  have hcs : ‖⟪φ, ψ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪φ, ψ⟫_ℂ‖ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
      _ = 1 := by rw [hφ, hψ, mul_one]
  unfold fidelity
  nlinarith [norm_nonneg ⟪φ, ψ⟫_ℂ]

/-- Bures angle between unit vectors lies in `[0, π / 2]`. -/
theorem buresAngle_mem_Icc (ψ φ : E) : buresAngle ψ φ ∈ Icc (0 : ℝ) (Real.pi / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩

/-- `sin (buresAngle ψ φ) = √(1 - |⟨ψ, φ⟩|²)`. -/
theorem sin_buresAngle (ψ φ : E) :
    Real.sin (buresAngle ψ φ) = Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) :=
  Real.sin_arccos _

end BasicDefs

section FirstInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- First inequality of `eq: the main inequality of the previous work` (`main.tex:167-175`):
for any three unit vectors `u, v, w` in a complex inner product space,
`||⟨u, v⟩|² - |⟨u, w⟩|²| ≤ sin (arccos |⟨v, w⟩|)`. -/
theorem fidelity_sub_overlap_le_sin_buresAngle {u v w : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |fidelity u v - fidelity u w| ≤ Real.sin (buresAngle v w) := by
  rw [sin_buresAngle]
  set c : ℂ := ⟪w, v⟫_ℂ
  set r : ℝ := ‖c‖
  have hr_eq : ‖⟪v, w⟫_ℂ‖ = r := by
    change ‖⟪v, w⟫_ℂ‖ = ‖⟪w, v⟫_ℂ‖
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hr_eq]
  have hr_le : r ≤ 1 := by
    calc r = ‖⟪w, v⟫_ℂ‖ := rfl
      _ ≤ ‖w‖ * ‖v‖ := norm_inner_le_norm w v
      _ = 1 := by rw [hw, hv, mul_one]
  have hs_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith [norm_nonneg c]
  set s : ℝ := Real.sqrt (1 - r ^ 2)
  set vPerp : E := v - c • w
  have hvPerp_orth : ⟪w, vPerp⟫_ℂ = 0 := by
    simp [vPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw, c]
  have hvPerp_norm_sq : ‖vPerp‖ ^ 2 = 1 - r ^ 2 := by
    have h1 : ‖vPerp‖ ^ 2 = ‖v‖ ^ 2 - 2 * (c * ⟪v, w⟫_ℂ).re + ‖c • w‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
      rfl
    have h2 : c * ⟪v, w⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) := by
      have hvw : ⟪v, w⟫_ℂ = starRingEnd ℂ c := by
        simp [c, inner_conj_symm]
      rw [hvw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, hv, norm_smul, hw, mul_one]
    simp only [Complex.ofReal_re]
    ring
  have hvPerp_norm : ‖vPerp‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg vPerp), hvPerp_norm_sq]
  -- Decompose `u = a • w + uPerp` with `uPerp ⊥ w`.
  set a : ℂ := ⟪w, u⟫_ℂ
  set uPerp : E := u - a • w
  have huPerp_orth : ⟪w, uPerp⟫_ℂ = 0 := by
    simp [uPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw, a]
  have huPerp_norm_sq : ‖uPerp‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h1 : ‖uPerp‖ ^ 2 = ‖u‖ ^ 2 - 2 * (a * ⟪u, w⟫_ℂ).re + ‖a • w‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
      rfl
    have h2 : a * ⟪u, w⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      have huw : ⟪u, w⟫_ℂ = starRingEnd ℂ a := by
        simp [a, inner_conj_symm]
      rw [huw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, hu, norm_smul, hw, mul_one]
    simp only [Complex.ofReal_re]
    ring
  -- Express `⟪u, v⟫` via `a`, `c`, and `⟪uPerp, vPerp⟫`.
  have huv : ⟪u, v⟫_ℂ = starRingEnd ℂ a * c + ⟪uPerp, vPerp⟫_ℂ := by
    have hu_eq : u = a • w + uPerp := by simp [uPerp]
    have hv_eq : v = c • w + vPerp := by simp [vPerp]
    conv_lhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪a • w, c • w⟫_ℂ = starRingEnd ℂ a * c := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
      simp
    have h2 : ⟪a • w, vPerp⟫_ℂ = 0 := by
      rw [inner_smul_left, hvPerp_orth, mul_zero]
    have h3 : ⟪uPerp, c • w⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, huPerp_orth, map_zero, mul_zero]
    rw [h1, h2, h3]
    ring
  -- Bound `‖⟪uPerp, vPerp⟫_ℂ‖ ≤ ‖uPerp‖ * s`.
  set d : ℂ := ⟪uPerp, vPerp⟫_ℂ
  have hd_le : ‖d‖ ≤ ‖uPerp‖ * s := by
    calc ‖d‖ ≤ ‖uPerp‖ * ‖vPerp‖ := norm_inner_le_norm uPerp vPerp
      _ = ‖uPerp‖ * s := by rw [hvPerp_norm]
  -- Expand `fidelity u v - fidelity u w`.
  have hfid_w : fidelity u w = ‖a‖ ^ 2 := by
    unfold fidelity
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hfid_v : fidelity u v = ‖a‖ ^ 2 * r ^ 2 + 2 * (starRingEnd ℂ (starRingEnd ℂ a * c) * d).re +
      ‖d‖ ^ 2 := by
    unfold fidelity
    rw [huv]
    have hsq := norm_add_sq (𝕜 := ℂ) (starRingEnd ℂ a * c) d
    have hinner_C : ⟪starRingEnd ℂ a * c, d⟫_ℂ = starRingEnd ℂ (starRingEnd ℂ a * c) * d := by
      rw [RCLike.inner_apply, mul_comm]
    rw [hsq, hinner_C, norm_mul, RCLike.norm_conj]
    change (‖a‖ * r) ^ 2 + 2 * ((starRingEnd ℂ) ((starRingEnd ℂ) a * c) * d).re + ‖d‖ ^ 2 = _
    ring
  have hdiff : fidelity u v - fidelity u w =
      ‖d‖ ^ 2 - ‖a‖ ^ 2 * s ^ 2 + 2 * (a * starRingEnd ℂ c * d).re := by
    rw [hfid_v, hfid_w]
    have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hs_nonneg
    have hconj : starRingEnd ℂ (starRingEnd ℂ a * c) = a * starRingEnd ℂ c := by
      simp [map_mul]
    rw [hconj, hs2]
    ring
  -- Case split on `s = 0` vs `0 < s`.
  by_cases hs0 : s = 0
  · have hd0 : ‖d‖ = 0 := by
      have : ‖d‖ ≤ 0 := by simpa [hs0] using hd_le
      exact le_antisymm this (norm_nonneg d)
    have hd_eq : d = 0 := norm_eq_zero.mp hd0
    rw [hdiff, hs0, hd_eq, norm_zero]
    simp
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    -- Let `y = ‖d‖ / s ≤ ‖uPerp‖`, so `‖a‖² + y² ≤ 1`.
    set x : ℝ := ‖a‖
    set y : ℝ := ‖d‖ / s
    have hx_nonneg : 0 ≤ x := norm_nonneg a
    have hy_nonneg : 0 ≤ y := div_nonneg (norm_nonneg d) hs_pos.le
    have hy_le : y ≤ ‖uPerp‖ := (div_le_iff₀ hs_pos).mpr hd_le
    have hxy_le : x ^ 2 + y ^ 2 ≤ 1 := by
      have h1 : y ^ 2 ≤ ‖uPerp‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg uPerp]) hy_le
      linarith [huPerp_norm_sq]
    have hre_bound : |(a * starRingEnd ℂ c * d).re| ≤ x * r * (y * s) := by
      calc |(a * starRingEnd ℂ c * d).re|
          ≤ ‖a * starRingEnd ℂ c * d‖ := Complex.abs_re_le_norm _
        _ = ‖a‖ * ‖starRingEnd ℂ c‖ * ‖d‖ := by rw [norm_mul, norm_mul]
        _ = x * r * (y * s) := by
          rw [RCLike.norm_conj, div_mul_cancel₀ _ hs0]
    have hdiff_bound :
        |fidelity u v - fidelity u w| ≤ s * (s * |y ^ 2 - x ^ 2| + 2 * r * x * y) := by
      rw [hdiff]
      have hdy : ‖d‖ ^ 2 = s ^ 2 * y ^ 2 := by
        rw [show ‖d‖ = y * s from (div_mul_cancel₀ _ hs0).symm]
        ring
      rw [hdy]
      have htri : |s ^ 2 * y ^ 2 - x ^ 2 * s ^ 2 + 2 * (a * starRingEnd ℂ c * d).re| ≤
          |s ^ 2 * (y ^ 2 - x ^ 2)| + 2 * |(a * starRingEnd ℂ c * d).re| := by
        calc |s ^ 2 * y ^ 2 - x ^ 2 * s ^ 2 + 2 * (a * starRingEnd ℂ c * d).re|
            = |s ^ 2 * (y ^ 2 - x ^ 2) + 2 * (a * starRingEnd ℂ c * d).re| := by ring_nf
          _ ≤ |s ^ 2 * (y ^ 2 - x ^ 2)| + |2 * (a * starRingEnd ℂ c * d).re| := abs_add_le _ _
          _ = |s ^ 2 * (y ^ 2 - x ^ 2)| + 2 * |(a * starRingEnd ℂ c * d).re| := by
              rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hterm1 : |s ^ 2 * (y ^ 2 - x ^ 2)| = s ^ 2 * |y ^ 2 - x ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc |s ^ 2 * y ^ 2 - x ^ 2 * s ^ 2 + 2 * (a * starRingEnd ℂ c * d).re|
          ≤ s ^ 2 * |y ^ 2 - x ^ 2| + 2 * (x * r * (y * s)) := by linarith
        _ = s * (s * |y ^ 2 - x ^ 2| + 2 * r * x * y) := by ring
    -- Apply 2D Cauchy-Schwarz: `(s * |y² - x²| + r * (2xy))² ≤ (s² + r²)(x² + y²)² ≤ 1`.
    have hcs2 : s * |y ^ 2 - x ^ 2| + 2 * r * x * y ≤ 1 := by
      set m : ℝ := |y ^ 2 - x ^ 2|
      have hm2 : m ^ 2 = (y ^ 2 - x ^ 2) ^ 2 := sq_abs _
      have hs2r2 : s ^ 2 + r ^ 2 = 1 := by rw [Real.sq_sqrt hs_nonneg]; ring
      have hident : (s * m + 2 * r * x * y) ^ 2 + (r * m - 2 * s * x * y) ^ 2 =
          (s ^ 2 + r ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := by
        linear_combination (s ^ 2 + r ^ 2) * hm2
      have hxy_nonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      have hxy_sq : (x ^ 2 + y ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hsq : (s * m + 2 * r * x * y) ^ 2 ≤ 1 := by
        have hnonneg2 : 0 ≤ (r * m - 2 * s * x * y) ^ 2 := sq_nonneg _
        rw [hs2r2, one_mul] at hident
        linarith
      have hpos_lhs : 0 ≤ s * m + 2 * r * x * y := by
        have hm_nn : 0 ≤ m := abs_nonneg _
        have hr_nn : 0 ≤ r := norm_nonneg c
        positivity
      nlinarith
    calc |fidelity u v - fidelity u w|
        ≤ s * (s * |y ^ 2 - x ^ 2| + 2 * r * x * y) := hdiff_bound
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hcs2 hs_pos.le
      _ = s := mul_one s

end FirstInequality

section QuantumSpeedLimitProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Solutions of the time-dependent Schrödinger equation with self-adjoint Hamiltonians preserve
their norm: `‖ψ t‖ = ‖ψ 0‖` for all `t ∈ [0, T]`. -/
theorem norm_eq_of_isSchrodingerEvolution {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {T : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (H t))
    (hψ : IsSchrodingerEvolution H ψ T) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖ψ t‖ = ‖ψ 0‖ := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fun s => ‖ψ s‖ ^ 2) 0 t := by
    intro t ht
    have hinner_d := (hψ t ht).inner ℂ (hψ t ht)
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner_d
    have hfun_eq : (Complex.reCLM ∘ fun s => ⟪ψ s, ψ s⟫_ℂ) = (fun s => ‖ψ s‖ ^ 2) := by
      ext s
      simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hzero :
        (⟪ψ t, -Complex.I • H t (ψ t)⟫_ℂ + ⟪-Complex.I • H t (ψ t), ψ t⟫_ℂ).re = 0 := by
      have hsym : ⟪H t (ψ t), ψ t⟫_ℂ = ⟪ψ t, H t (ψ t)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right,
          (ContinuousLinearMap.isSelfAdjoint_iff'.mp (hH t ht))]
      rw [inner_smul_right, inner_smul_left, hsym]
      simp
    rw [hfun_eq, Complex.reCLM_apply, hzero] at hre_d
    exact hre_d
  intro t ht
  by_cases hT : 0 = T
  · have : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    rw [this]
  · have hTpos : 0 < T := lt_of_le_of_ne (le_trans ht.1 ht.2) hT
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hTpos.le⟩
    have hsq : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 :=
      (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hderiv x hx).hasDerivWithinAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x hx).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hTpos x hx)]
          simp)
        ht h0
    nlinarith [norm_nonneg (ψ t), norm_nonneg (ψ 0)]

/-- Derivative bound for the survival probability `f(t) = |⟨ψ(0), ψ(t)⟩|²` along a
Schrödinger evolution: `|f'(t)| ≤ 2 √(f(t)(1 - f(t))) δE₀(t)`. -/
private lemma hasDerivAt_survivalProb {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {T : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (H t))
    (hψ : IsSchrodingerEvolution H ψ T) (h0 : ‖ψ 0‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ f' : ℝ,
      HasDerivAt (fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) f' t ∧
      |f'| ≤ 2 * Real.sqrt (‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2 * (1 - ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2)) *
        quantumUncertainty (H t) (ψ 0) := by
  have hz_deriv : HasDerivAt (fun s => ⟪ψ 0, ψ s⟫_ℂ)
      (⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ) t := by
    have h := (hasDerivAt_const t (ψ 0)).inner ℂ (hψ t ht)
    simpa [inner_zero_left] using h
  have hf_deriv : HasDerivAt (fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2)
      (2 * (starRingEnd ℂ ⟪ψ 0, ψ t⟫_ℂ * ⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ).re) t := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz_deriv.inner ℂ hz_deriv)
    have hfun_eq : (Complex.reCLM ∘ fun s => ⟪⟪ψ 0, ψ s⟫_ℂ, ⟪ψ 0, ψ s⟫_ℂ⟫_ℂ) =
        (fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) := by
      ext s
      simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hval : (⟪⟪ψ 0, ψ t⟫_ℂ, ⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ⟫_ℂ +
        ⟪⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ, ⟪ψ 0, ψ t⟫_ℂ⟫_ℂ).re =
        2 * (starRingEnd ℂ ⟪ψ 0, ψ t⟫_ℂ * ⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ).re := by
      rw [Complex.add_re, RCLike.inner_apply, RCLike.inner_apply]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hfun_eq, Complex.reCLM_apply, hval] at hre
    exact hre
  refine ⟨2 * (starRingEnd ℂ ⟪ψ 0, ψ t⟫_ℂ * ⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ).re, hf_deriv, ?_⟩
  set z : ℂ := ⟪ψ 0, ψ t⟫_ℂ
  set Et : ℝ := expectVal (H t) (ψ 0)
  set χ : E := H t (ψ 0) - (Et : ℂ) • ψ 0
  set ψPerp : E := ψ t - z • ψ 0
  have hnorm_t : ‖ψ t‖ = 1 := by
    rw [norm_eq_of_isSchrodingerEvolution hH hψ t ht, h0]
  have hχ_orth : ⟪ψ 0, χ⟫_ℂ = 0 := by
    change ⟪ψ 0, H t (ψ 0) - (Et : ℂ) • ψ 0⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h0,
      inner_selfAdjoint_eq_expectVal (hH t ht) (ψ 0)]
    simp [Et]
  have hχ_norm : ‖χ‖ = quantumUncertainty (H t) (ψ 0) :=
    (quantumUncertainty_eq_norm (hH t ht) h0).symm
  have hψPerp_norm_sq : ‖ψPerp‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    have h1 : ‖ψPerp‖ ^ 2 = ‖ψ t‖ ^ 2 - 2 * (z * ⟪ψ t, ψ 0⟫_ℂ).re + ‖z • ψ 0‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
      rfl
    have h2 : z * ⟪ψ t, ψ 0⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : ⟪ψ t, ψ 0⟫_ℂ = starRingEnd ℂ z := by simp [z, inner_conj_symm]
      rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, hnorm_t, norm_smul, h0, mul_one]
    simp only [Complex.ofReal_re]
    ring
  have hψPerp_norm : ‖ψPerp‖ = Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ψPerp), hψPerp_norm_sq]
  have hterm_eq : (starRingEnd ℂ z * ⟪ψ 0, -Complex.I • H t (ψ t)⟫_ℂ).re =
      (starRingEnd ℂ z * (-Complex.I * ⟪χ, ψPerp⟫_ℂ)).re := by
    rw [inner_smul_right]
    have hshift : ⟪ψ 0, H t (ψ t)⟫_ℂ = ⟪χ, ψPerp⟫_ℂ + (Et : ℂ) * z := by
      have h1 : ⟪ψ 0, H t (ψ t)⟫_ℂ = ⟪H t (ψ 0), ψ t⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          (ContinuousLinearMap.isSelfAdjoint_iff'.mp (hH t ht))]
      have h2 : H t (ψ 0) = χ + (Et : ℂ) • ψ 0 := by simp [χ]
      rw [h1, h2, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      have hχ0 : ⟪χ, ψ 0⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hχ_orth, map_zero]
      have h3 : ⟪χ, ψ t⟫_ℂ = ⟪χ, ψPerp⟫_ℂ := by
        have hψt : ψ t = ψPerp + z • ψ 0 := by simp [ψPerp]
        conv_lhs => rw [hψt]
        rw [inner_add_right, inner_smul_right, hχ0, mul_zero, add_zero]
      rw [h3]
    have hzero : (starRingEnd ℂ z * (-Complex.I * ((Et : ℂ) * z))).re = 0 := by
      have hmul : starRingEnd ℂ z * (-Complex.I * ((Et : ℂ) * z)) =
          -Complex.I * ((Et * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        have hcz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc starRingEnd ℂ z * (-Complex.I * ((Et : ℂ) * z))
            = -Complex.I * ((Et : ℂ) * (starRingEnd ℂ z * z)) := by ring
          _ = -Complex.I * ((Et * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hcz]; push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_im, Complex.neg_re, Complex.I_re]
      ring
    rw [hshift, mul_add, mul_add, Complex.add_re, hzero, add_zero]
  rw [hterm_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcs : |(starRingEnd ℂ z * (-Complex.I * ⟪χ, ψPerp⟫_ℂ)).re| ≤
      ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2) * quantumUncertainty (H t) (ψ 0)) := by
    calc |(starRingEnd ℂ z * (-Complex.I * ⟪χ, ψPerp⟫_ℂ)).re|
        ≤ ‖starRingEnd ℂ z * (-Complex.I * ⟪χ, ψPerp⟫_ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖⟪χ, ψPerp⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖z‖ * (‖χ‖ * ‖ψPerp‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm χ ψPerp) (norm_nonneg z)
      _ = ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2) * quantumUncertainty (H t) (ψ 0)) := by
          rw [hχ_norm, hψPerp_norm, mul_comm (quantumUncertainty _ _)]
  have hsqrt : Real.sqrt (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2)) = ‖z‖ * Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z)]
  rw [hsqrt]
  linarith

/-- Quantum speed limit (`eq: the main inequality of the previous work`, second inequality,
`main.tex:199-209`): for any time-dependent Schrödinger evolution with self-adjoint Hamiltonians
starting from a unit state `ψ 0`, the Bures angle satisfies `θ(T) ≤ ∫_0^T δE₀(t) dt`. -/
theorem buresAngle_le_uncertaintyIntegral {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (H t))
    (hψ : IsSchrodingerEvolution H ψ T) (h0 : ‖ψ 0‖ = 1)
    (hint : IntegrableOn (fun t => quantumUncertainty (H t) (ψ 0)) (Icc (0 : ℝ) T)) :
    buresAngle (ψ T) (ψ 0) ≤ uncertaintyIntegral H (ψ 0) T := by
  have hcomm : buresAngle (ψ T) (ψ 0) = Real.arccos ‖⟪ψ 0, ψ T⟫_ℂ‖ := by
    unfold buresAngle
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hcomm]
  set f : ℝ → ℝ := fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2
  have hf_mem : ∀ s ∈ Icc (0 : ℝ) T, f s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have hns : ‖ψ s‖ = 1 := by rw [norm_eq_of_isSchrodingerEvolution hH hψ s hs, h0]
    exact ⟨sq_nonneg _, fidelity_le_one h0 hns⟩
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) T) := fun t ht =>
    let ⟨_, hderiv, _⟩ := hasDerivAt_survivalProb hH hψ h0 ht
    hderiv.continuousAt.continuousWithinAt
  -- For every `ε ∈ (0, 1 / 4)`, prove the regularized bound via `u_ε(t) = (1 - 2ε) f(t) + ε`.
  have hreg : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      Real.arccos (Real.sqrt ((1 - 2 * ε) * f T + ε)) -
        Real.arccos (Real.sqrt ((1 - 2 * ε) * f 0 + ε)) ≤
        uncertaintyIntegral H (ψ 0) T := by
    intro ε hε_pos hε_lt
    set u : ℝ → ℝ := fun s => (1 - 2 * ε) * f s + ε
    set θ : ℝ → ℝ := fun s => Real.arccos (Real.sqrt (u s))
    have hc_pos : 0 < 1 - 2 * ε := by linarith
    have hu_bounds : ∀ s ∈ Icc (0 : ℝ) T, ε ≤ u s ∧ u s ≤ 1 - ε := by
      intro s hs
      obtain ⟨hf0, hf1⟩ := hf_mem s hs
      simp only [u]
      constructor <;> nlinarith
    have hθ_cont : ContinuousOn θ (Icc (0 : ℝ) T) :=
      Real.continuous_arccos.comp_continuousOn
        (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.mul hf_cont).add continuousOn_const))
    -- Construct a pointwise right-derivative bound `θ'(t) ≤ δE₀(t)` on `(0, T)`.
    have hpoint : ∀ t ∈ Ioo (0 : ℝ) T,
        ∃ g' : ℝ, HasDerivWithinAt θ g' (Ioi t) t ∧ g' ≤ quantumUncertainty (H t) (ψ 0) := by
      intro t ht
      have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      obtain ⟨f', hf', hf'_bound⟩ := hasDerivAt_survivalProb hH hψ h0 ht_icc
      have hu_pos : 0 < u t := lt_of_lt_of_le hε_pos (hu_bounds t ht_icc).1
      have hu_lt1 : u t < 1 := lt_of_le_of_lt (hu_bounds t ht_icc).2 (by linarith)
      have hsqrt_pos : 0 < Real.sqrt (u t) := Real.sqrt_pos.mpr hu_pos
      have hsqrt_lt1 : Real.sqrt (u t) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hu_deriv : HasDerivAt u ((1 - 2 * ε) * f') t :=
        (hf'.const_mul (1 - 2 * ε)).add_const ε
      have hsq_deriv : HasDerivAt (fun s => Real.sqrt (u s))
          (((1 - 2 * ε) * f') / (2 * Real.sqrt (u t))) t := by
        have h := hu_deriv.sqrt hu_pos.ne'
        simpa [div_eq_mul_inv] using h
      have hθ_deriv : HasDerivAt θ
          (-(1 / Real.sqrt (1 - Real.sqrt (u t) ^ 2)) *
            (((1 - 2 * ε) * f') / (2 * Real.sqrt (u t)))) t := by
        have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - Real.sqrt (u t) ^ 2)))
            (Real.sqrt (u t)) :=
          Real.hasDerivAt_arccos (by linarith) (ne_of_lt hsqrt_lt1)
        have hcomp := HasDerivAt.comp t harc hsq_deriv
        exact hcomp
      refine ⟨_, hθ_deriv.hasDerivWithinAt (s := Ioi t), ?_⟩
      have h1u : 1 - Real.sqrt (u t) ^ 2 = 1 - u t := by rw [Real.sq_sqrt hu_pos.le]
      rw [h1u]
      have hden_eq : Real.sqrt (1 - u t) * Real.sqrt (u t) = Real.sqrt (u t * (1 - u t)) := by
        rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 - u t), mul_comm]
      have hden_pos : 0 < Real.sqrt (u t * (1 - u t)) :=
        Real.sqrt_pos.mpr (mul_pos hu_pos (by linarith))
      have hval_eq : -(1 / Real.sqrt (1 - u t)) * (((1 - 2 * ε) * f') / (2 * Real.sqrt (u t))) =
          -((1 - 2 * ε) * f') / (2 * Real.sqrt (u t * (1 - u t))) := by
        rw [← hden_eq]
        field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 - u t)).ne']
      rw [hval_eq, div_le_iff₀ (by positivity)]
      -- Key algebraic inequality: `u (1 - u) ≥ (1 - 2ε)² f (1 - f)`.
      have hu_ge : (1 - 2 * ε) ^ 2 * (f t * (1 - f t)) ≤ u t * (1 - u t) := by
        have hident : u t * (1 - u t) - (1 - 2 * ε) ^ 2 * (f t * (1 - f t)) = ε * (1 - ε) := by
          simp only [u]; ring
        nlinarith
      have hsqrt_ge : (1 - 2 * ε) * Real.sqrt (f t * (1 - f t)) ≤
          Real.sqrt (u t * (1 - u t)) := by
        calc (1 - 2 * ε) * Real.sqrt (f t * (1 - f t))
            = Real.sqrt ((1 - 2 * ε) ^ 2) * Real.sqrt (f t * (1 - f t)) := by
              rw [Real.sqrt_sq hc_pos.le]
          _ = Real.sqrt ((1 - 2 * ε) ^ 2 * (f t * (1 - f t))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
          _ ≤ Real.sqrt (u t * (1 - u t)) := Real.sqrt_le_sqrt hu_ge
      have hneg_f' : -f' ≤ |f'| := neg_le_abs f'
      calc -((1 - 2 * ε) * f') = (1 - 2 * ε) * (-f') := by ring
        _ ≤ (1 - 2 * ε) * |f'| := mul_le_mul_of_nonneg_left hneg_f' hc_pos.le
        _ ≤ (1 - 2 * ε) * (2 * Real.sqrt (f t * (1 - f t)) * quantumUncertainty (H t) (ψ 0)) :=
            mul_le_mul_of_nonneg_left hf'_bound hc_pos.le
        _ = 2 * ((1 - 2 * ε) * Real.sqrt (f t * (1 - f t))) * quantumUncertainty (H t) (ψ 0) := by
            ring
        _ ≤ 2 * Real.sqrt (u t * (1 - u t)) * quantumUncertainty (H t) (ψ 0) := by
            gcongr
            exact quantumUncertainty_nonneg _ _
        _ = quantumUncertainty (H t) (ψ 0) * (2 * Real.sqrt (u t * (1 - u t))) := by ring
    choose g' hg'_deriv hg'_le using fun t (ht : t ∈ Ioo (0 : ℝ) T) => hpoint t ht
    -- Extend `g'` by `0` outside `(0, T)` to match `sub_le_integral_of_hasDeriv_right_of_le`.
    classical
    let gExt : ℝ → ℝ := fun t => if ht : t ∈ Ioo (0 : ℝ) T then g' t ht else 0
    have hgExt_eq : ∀ t (ht : t ∈ Ioo (0 : ℝ) T), gExt t = g' t ht := by
      intro t ht
      change (if h : t ∈ Ioo (0 : ℝ) T then g' t h else 0) = g' t ht
      split_ifs
      rfl
    have hres := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := θ) (g' := gExt) hT hθ_cont
      (fun t ht => by rw [hgExt_eq t ht]; exact hg'_deriv t ht)
      hint
      (fun t ht => by rw [hgExt_eq t ht]; exact hg'_le t ht)
    exact hres
  -- Pass to the limit `ε → 0⁺`.
  have hf0 : f 0 = 1 := by
    simp [f, inner_self_eq_norm_sq_to_K, h0]
  have htend : Tendsto
      (fun ε : ℝ => Real.arccos (Real.sqrt ((1 - 2 * ε) * f T + ε)) -
        Real.arccos (Real.sqrt ((1 - 2 * ε) * f 0 + ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.arccos (Real.sqrt (f T)) - Real.arccos (Real.sqrt (f 0)))) := by
    have h1 : Tendsto (fun ε : ℝ => (1 - 2 * ε) * f T + ε) (𝓝[>] (0 : ℝ)) (𝓝 (f T)) := by
      have hc : Continuous (fun ε : ℝ => (1 - 2 * ε) * f T + ε) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => (1 - 2 * ε) * f 0 + ε) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
      have hc : Continuous (fun ε : ℝ => (1 - 2 * ε) * f 0 + ε) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (h1.sqrt.arccos).sub (h2.sqrt.arccos)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.arccos (Real.sqrt ((1 - 2 * ε) * f T + ε)) -
        Real.arccos (Real.sqrt ((1 - 2 * ε) * f 0 + ε)) ≤
        uncertaintyIntegral H (ψ 0) T := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact hreg ε hε.1 hε.2
  have hlim := le_of_tendsto htend hev
  rw [hf0, Real.sqrt_one, Real.arccos_one, sub_zero] at hlim
  simpa [f, Real.sqrt_sq (norm_nonneg _)] using hlim

/-- Full inequality `eq: the main inequality of the previous work` (`main.tex:167-175`):
`|F - C| ≤ sin θ ≤ sin R̃` for any Schrödinger evolution with self-adjoint Hamiltonians. -/
theorem fidelity_sub_overlap_le_sin_cappedUncertaintyIntegral {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E}
    {φT : E} {T : ℝ}
    (hT : 0 ≤ T)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (H t))
    (hψ : IsSchrodingerEvolution H ψ T)
    (h0 : ‖ψ 0‖ = 1) (hφT : ‖φT‖ = 1)
    (hint : IntegrableOn (fun t => quantumUncertainty (H t) (ψ 0)) (Icc (0 : ℝ) T)) :
    |fidelity φT (ψ T) - fidelity φT (ψ 0)| ≤ Real.sin (buresAngle (ψ T) (ψ 0)) ∧
      Real.sin (buresAngle (ψ T) (ψ 0)) ≤ Real.sin (cappedUncertaintyIntegral H (ψ 0) T) := by
  have hψT : ‖ψ T‖ = 1 := by
    rw [norm_eq_of_isSchrodingerEvolution hH hψ T ⟨hT, le_rfl⟩, h0]
  refine ⟨fidelity_sub_overlap_le_sin_buresAngle hφT hψT h0, ?_⟩
  have hqsl := buresAngle_le_uncertaintyIntegral hT hH hψ h0 hint
  have hmem := buresAngle_mem_Icc (ψ T) (ψ 0)
  have hle_cap : buresAngle (ψ T) (ψ 0) ≤ cappedUncertaintyIntegral H (ψ 0) T :=
    le_min hqsl hmem.2
  have hcap_mem : cappedUncertaintyIntegral H (ψ 0) T ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hmem.1, Real.pi_pos], min_le_right _ _⟩
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hmem.1, Real.pi_pos]) hcap_mem.2 hle_cap

end QuantumSpeedLimitProof

section MainRuntimeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Core inverse-sine inequality from Supplemental Material Section S1 (`main.tex:916-959`):
from the adiabatic condition `1 - F ≤ ε` and `|F - C| ≤ sin R̃`, we deduce
`arcsin(max(1 - ε - C, 0)) ≤ R̃ ≤ R`. -/
private lemma arcsin_max_le_uncertaintyIntegral {F C ε R : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hadiab : 1 - F ≤ ε)
    (hineq : |F - C| ≤ Real.sin (min R (Real.pi / 2))) :
    Real.arcsin (max (1 - ε - C) 0) ≤ min R (Real.pi / 2) ∧
      min R (Real.pi / 2) ≤ R := by
  have hcap_nonneg : 0 ≤ min R (Real.pi / 2) := le_min hR (by positivity)
  have hcap_le : min R (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
  have hsin_nonneg : 0 ≤ Real.sin (min R (Real.pi / 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hcap_nonneg (by linarith [Real.pi_pos])
  have hF_le : F ≤ C + Real.sin (min R (Real.pi / 2)) := by
    have := (abs_le.mp hineq).2
    linarith
  have hmax_le : max (1 - ε - C) 0 ≤ Real.sin (min R (Real.pi / 2)) :=
    max_le (by linarith) hsin_nonneg
  have hmax_mem : max (1 - ε - C) 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (le_max_right _ _), max_le (by linarith) (by norm_num)⟩
  have hcap_mem : min R (Real.pi / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hcap_le⟩
  exact ⟨(Real.arcsin_le_iff_le_sin hmax_mem hcap_mem).mpr hmax_le, min_le_left _ _⟩

/-- Necessary condition on adiabatic runtime (`eq: main inequality original form`,
`main.tex:218-221` and Supplemental Material Eq. (S1), `main.tex:918-922`):
for any Schrödinger evolution `ψ` under self-adjoint `H(t)` achieving `1 - F(T) ≤ ε` against a
unit target state `φT`, `T ≥ arcsin(max(1 - ε - C, 0)) / (R / T)` where `C = |⟨φT | ψ(0)⟩|²`
and `R = ∫_0^T δE₀(t) dt`. -/
theorem runtime_lower_bound [CompleteSpace E]
    {H : ℝ → E →L[ℂ] E} {ψ : ℝ → E} {φT : E} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (H t))
    (hψ : IsSchrodingerEvolution H ψ T)
    (h0 : ‖ψ 0‖ = 1) (hφT : ‖φT‖ = 1)
    (hint : IntegrableOn (fun t => quantumUncertainty (H t) (ψ 0)) (Icc (0 : ℝ) T))
    (hR : 0 < uncertaintyIntegral H (ψ 0) T)
    (hadiab : 1 - fidelity φT (ψ T) ≤ ε) :
    Real.arcsin (max (1 - ε - fidelity φT (ψ 0)) 0) /
        (uncertaintyIntegral H (ψ 0) T / T) ≤ T := by
  have hmain := fidelity_sub_overlap_le_sin_cappedUncertaintyIntegral hT.le hH hψ h0 hφT hint
  have hineq : |fidelity φT (ψ T) - fidelity φT (ψ 0)| ≤
      Real.sin (min (uncertaintyIntegral H (ψ 0) T) (Real.pi / 2)) :=
    le_trans hmain.1 hmain.2
  have h := arcsin_max_le_uncertaintyIntegral (fidelity_nonneg φT (ψ 0)) hε hR.le hadiab hineq
  have hle : Real.arcsin (max (1 - ε - fidelity φT (ψ 0)) 0) ≤ uncertaintyIntegral H (ψ 0) T :=
    le_trans h.1 h.2
  rw [div_le_iff₀ (div_pos hR hT)]
  calc Real.arcsin (max (1 - ε - fidelity φT (ψ 0)) 0)
      ≤ uncertaintyIntegral H (ψ 0) T := hle
    _ = T * (uncertaintyIntegral H (ψ 0) T / T) := by field_simp [hT.ne']

/-- Change of variables for `eq: define the function R` (`main.tex:184-186`):
for a `C¹` strictly increasing schedule `s` with positive driving rate `Γ(t) = s'(t)` and
reparameterized rate `Γ_lam(s(t)) = Γ(t)`, the schedule-parameterized integral equals the
time integral `∫_0^T δE₀(s(t)) dt`. -/
theorem uncertaintyIntegral_eq_schedule_integral
    (Hlam : ℝ → E →L[ℂ] E) (ψ₀ : E) {s Γ Γlam : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hs_cont : ContinuousOn s (Icc 0 T))
    (hs_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt s (Γ t) t)
    (hΓ_pos : ∀ t ∈ Ioo 0 T, 0 < Γ t)
    (hΓ_compat : ∀ t ∈ Ioo 0 T, Γlam (s t) = Γ t) :
    ∫ lam in s 0..s T, quantumUncertainty (Hlam lam) ψ₀ / |Γlam lam| =
      uncertaintyIntegral (fun t => Hlam (s t)) ψ₀ T := by
  have huIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hmin : min (0 : ℝ) T = 0 := min_eq_left hT
  have hmax : max (0 : ℝ) T = T := max_eq_right hT
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := T)
    (f := s) (f' := Γ)
    (g := fun lam => quantumUncertainty (Hlam lam) ψ₀ / |Γlam lam|)
    (by rwa [huIcc])
    (by simpa [hmin, hmax] using hs_deriv)
    (by simpa [hmin, hmax] using fun t ht => (hΓ_pos t ht).le)
  rw [← hsub, uncertaintyIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ T := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht
  intro ht_mem
  have ht_ioc : t ∈ Ioc (0 : ℝ) T := by simpa [uIoc_of_le hT] using ht_mem
  have ht_ioo : t ∈ Ioo (0 : ℝ) T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 ht⟩
  simp only [Function.comp_apply, hΓ_compat t ht_ioo, abs_of_pos (hΓ_pos t ht_ioo)]
  exact div_mul_cancel₀ _ (hΓ_pos t ht_ioo).ne'

/-- When `ψ₀` is an eigenstate of `H₀`, the quantum uncertainty of the linear adiabatic
Hamiltonian `H_s = (1 - s) H₀ + s H₁` satisfies `δE₀(s) = |s| · δV_n` (`main.tex:224-243`). -/
theorem quantumUncertainty_adiabaticHamiltonian [CompleteSpace E]
    {H₀ H₁ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (hH₁ : IsSelfAdjoint H₁)
    {ψ₀ : E} {E₀ : ℝ} (hψ₀ : ‖ψ₀‖ = 1) (heig : H₀ ψ₀ = (E₀ : ℂ) • ψ₀) (s : ℝ) :
    quantumUncertainty (adiabaticHamiltonian H₀ H₁ s) ψ₀ =
      |s| * quantumUncertainty H₁ ψ₀ := by
  have hHs : IsSelfAdjoint (adiabaticHamiltonian H₀ H₁ s) := by
    unfold adiabaticHamiltonian
    rw [IsSelfAdjoint, star_add, star_smul, star_smul, hH₀.star_eq, hH₁.star_eq]
    simp
  rw [quantumUncertainty_eq_norm hHs hψ₀, quantumUncertainty_eq_norm hH₁ hψ₀]
  have hexp : expectVal (adiabaticHamiltonian H₀ H₁ s) ψ₀ =
      (1 - s) * E₀ + s * expectVal H₁ ψ₀ := by
    unfold expectVal adiabaticHamiltonian
    simp only [add_apply, smul_apply, heig, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hψ₀, RCLike.ofReal_one, one_pow, mul_one, Complex.add_re]
    have hre1 : (((1 - s : ℝ) : ℂ) * (E₀ : ℂ)).re = (1 - s) * E₀ := by norm_cast
    have hre2 : ((s : ℂ) * ⟪ψ₀, H₁ ψ₀⟫_ℂ).re = s * (⟪ψ₀, H₁ ψ₀⟫_ℂ).re := by
      simp [Complex.mul_re]
    rw [hre1, hre2]
  have hvec : adiabaticHamiltonian H₀ H₁ s ψ₀ -
      (expectVal (adiabaticHamiltonian H₀ H₁ s) ψ₀ : ℂ) • ψ₀ =
      (s : ℂ) • (H₁ ψ₀ - (expectVal H₁ ψ₀ : ℂ) • ψ₀) := by
    rw [hexp]
    unfold adiabaticHamiltonian
    simp only [add_apply, smul_apply, heig]
    push_cast
    rw [smul_smul, smul_sub, smul_smul, add_smul, sub_eq_iff_eq_add]
    abel
  rw [hvec, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- For a linear adiabatic Hamiltonian with nonnegative schedule `s : [0, T] → ℝ≥0`,
`R(T) = T · s̄(T) · δV_n` (`main.tex:224-246`). -/
theorem uncertaintyIntegral_adiabaticHamiltonian [CompleteSpace E]
    {H₀ H₁ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (hH₁ : IsSelfAdjoint H₁)
    {ψ₀ : E} {E₀ : ℝ} (hψ₀ : ‖ψ₀‖ = 1) (heig : H₀ ψ₀ = (E₀ : ℂ) • ψ₀)
    {s : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hs_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ s t) :
    uncertaintyIntegral (fun t => adiabaticHamiltonian H₀ H₁ (s t)) ψ₀ T =
      T * scheduleAvg s T * quantumUncertainty H₁ ψ₀ := by
  unfold uncertaintyIntegral scheduleAvg
  have hcongr : ∫ t in (0 : ℝ)..T, quantumUncertainty (adiabaticHamiltonian H₀ H₁ (s t)) ψ₀ =
      ∫ t in (0 : ℝ)..T, s t * quantumUncertainty H₁ ψ₀ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [quantumUncertainty_adiabaticHamiltonian hH₀ hH₁ hψ₀ heig (s t),
      abs_of_nonneg (hs_nonneg t ht)]
  rw [hcongr, intervalIntegral.integral_mul_const]
  field_simp [hT.ne']

/-- The time average of a `[0, 1]`-valued integrable schedule satisfies `s̄(T) ≤ 1`. -/
theorem scheduleAvg_le_one {s : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hs_int : IntervalIntegrable s volume 0 T)
    (hs_le : ∀ t ∈ Icc (0 : ℝ) T, s t ≤ 1) :
    scheduleAvg s T ≤ 1 := by
  unfold scheduleAvg
  have hmono : ∫ t in (0 : ℝ)..T, s t ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hT.le hs_int intervalIntegrable_const hs_le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
  calc T⁻¹ * ∫ t in (0 : ℝ)..T, s t ≤ T⁻¹ * T := by gcongr
    _ = 1 := inv_mul_cancel₀ hT.ne'

/-- Main adiabatic runtime lower bound (`eq: lower bound on adiabatic runtime`,
`main.tex:250-253`): combining Schrödinger evolution, adiabatic condition `1 - F(T) ≤ ε`,
and linear adiabatic interpolation yields
`T ≥ arcsin(max(1 - ε - C(1), 0)) / (s̄(T) · δV_n)`. -/
theorem adiabatic_runtime_lower_bound [CompleteSpace E]
    {H₀ H₁ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (hH₁ : IsSelfAdjoint H₁)
    {ψ : ℝ → E} {φ₁ : E} {E₀ : ℝ} {s : ℝ → ℝ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    (hψ₀ : ‖ψ 0‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (heig : H₀ (ψ 0) = (E₀ : ℂ) • ψ 0)
    (hs_mem : ∀ t ∈ Icc (0 : ℝ) T, s t ∈ Icc (0 : ℝ) 1)
    (hs_int : IntegrableOn s (Icc (0 : ℝ) T))
    (hs_avg_pos : 0 < scheduleAvg s T)
    (hδV_pos : 0 < quantumUncertainty H₁ (ψ 0))
    (hschr : IsSchrodingerEvolution (fun t => adiabaticHamiltonian H₀ H₁ (s t)) ψ T)
    (hadiab : 1 - fidelity φ₁ (ψ T) ≤ ε) :
    Real.arcsin (max (1 - ε - fidelity φ₁ (ψ 0)) 0) /
        (scheduleAvg s T * quantumUncertainty H₁ (ψ 0)) ≤ T := by
  have hHt : ∀ t ∈ Icc (0 : ℝ) T, IsSelfAdjoint (adiabaticHamiltonian H₀ H₁ (s t)) := by
    intro t _
    unfold adiabaticHamiltonian
    rw [IsSelfAdjoint, star_add, star_smul, star_smul, hH₀.star_eq, hH₁.star_eq]
    simp
  have hint : IntegrableOn
      (fun t => quantumUncertainty (adiabaticHamiltonian H₀ H₁ (s t)) (ψ 0)) (Icc (0 : ℝ) T) := by
    have heq : EqOn (fun t => quantumUncertainty (adiabaticHamiltonian H₀ H₁ (s t)) (ψ 0))
        (fun t => s t * quantumUncertainty H₁ (ψ 0)) (Icc (0 : ℝ) T) := by
      intro t ht
      dsimp only
      rw [quantumUncertainty_adiabaticHamiltonian hH₀ hH₁ hψ₀ heig (s t),
        abs_of_nonneg (hs_mem t ht).1]
    exact IntegrableOn.congr_fun (hs_int.mul_const _) heq.symm measurableSet_Icc
  have hR_eq := uncertaintyIntegral_adiabaticHamiltonian hH₀ hH₁ hψ₀ heig hT
    (fun t ht => (hs_mem t ht).1)
  have hR_pos : 0 < uncertaintyIntegral (fun t => adiabaticHamiltonian H₀ H₁ (s t)) (ψ 0) T := by
    rw [hR_eq]
    positivity
  have hbound := runtime_lower_bound hT hε hHt hschr hψ₀ hφ₁ hint hR_pos hadiab
  have hdiv : uncertaintyIntegral (fun t => adiabaticHamiltonian H₀ H₁ (s t)) (ψ 0) T / T =
      scheduleAvg s T * quantumUncertainty H₁ (ψ 0) := by
    rw [hR_eq]
    field_simp [hT.ne']
  rwa [hdiv] at hbound

/-- Schedule-independent adiabatic runtime lower bound (`main.tex:254-263`, justifying
`eq: lower bound on adiabatic runtime asymptotic`): because `0 < s̄(T) ≤ 1`,
`T ≥ arcsin(max(1 - ε - C(1), 0)) / δV_n`. -/
theorem adiabatic_runtime_lower_bound_schedule_free [CompleteSpace E]
    {H₀ H₁ : E →L[ℂ] E} (hH₀ : IsSelfAdjoint H₀) (hH₁ : IsSelfAdjoint H₁)
    {ψ : ℝ → E} {φ₁ : E} {E₀ : ℝ} {s : ℝ → ℝ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    (hψ₀ : ‖ψ 0‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (heig : H₀ (ψ 0) = (E₀ : ℂ) • ψ 0)
    (hs_mem : ∀ t ∈ Icc (0 : ℝ) T, s t ∈ Icc (0 : ℝ) 1)
    (hs_int : IntegrableOn s (Icc (0 : ℝ) T))
    (hs_avg_pos : 0 < scheduleAvg s T)
    (hδV_pos : 0 < quantumUncertainty H₁ (ψ 0))
    (hschr : IsSchrodingerEvolution (fun t => adiabaticHamiltonian H₀ H₁ (s t)) ψ T)
    (hadiab : 1 - fidelity φ₁ (ψ T) ≤ ε) :
    Real.arcsin (max (1 - ε - fidelity φ₁ (ψ 0)) 0) / quantumUncertainty H₁ (ψ 0) ≤ T := by
  have h1 := adiabatic_runtime_lower_bound hH₀ hH₁ hT hε hψ₀ hφ₁ heig hs_mem hs_int
    hs_avg_pos hδV_pos hschr hadiab
  have hs_ii : IntervalIntegrable s volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hs_int
  have havg_le : scheduleAvg s T ≤ 1 := scheduleAvg_le_one hT hs_ii (fun t ht => (hs_mem t ht).2)
  have hnum_nonneg : 0 ≤ Real.arcsin (max (1 - ε - fidelity φ₁ (ψ 0)) 0) :=
    Real.arcsin_nonneg.mpr (le_max_right _ _)
  have hden_le : scheduleAvg s T * quantumUncertainty H₁ (ψ 0) ≤ quantumUncertainty H₁ (ψ 0) :=
    mul_le_of_le_one_left hδV_pos.le havg_le
  exact le_trans
    (div_le_div_of_nonneg_left hnum_nonneg (mul_pos hs_avg_pos hδV_pos) hden_le) h1

end MainRuntimeBounds

section MomentsCondition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Under the moments condition `⟨H₁²⟩₀ = ⟨H₁⟩₀` for a self-adjoint operator on a unit state,
`0 ≤ ⟨H₁⟩₀ ≤ 1` (`main.tex:317-321`). -/
theorem expectVal_mem_Icc_of_momentsCondition [CompleteSpace E]
    {H₁ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁) {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hmom : SatisfiesMomentsCondition H₁ ψ₀) :
    expectVal H₁ ψ₀ ∈ Icc (0 : ℝ) 1 := by
  have hvar : 0 ≤ expectVal H₁ ψ₀ - (expectVal H₁ ψ₀) ^ 2 := by
    have hv := quantumVariance_nonneg hH₁ hψ₀
    unfold quantumVariance at hv
    rwa [hmom] at hv
  exact ⟨by nlinarith [sq_nonneg (expectVal H₁ ψ₀)], by nlinarith [sq_nonneg (expectVal H₁ ψ₀ - 1)]⟩

/-- Under the moments condition `⟨H₁²⟩₀ = ⟨H₁⟩₀`, the quantum uncertainty simplifies to
`δV_n = √(⟨H₁⟩₀ (1 - ⟨H₁⟩₀))` (`eq: minimal runtime for projector Hamiltonian`,
`main.tex:311-336`). -/
theorem quantumUncertainty_of_momentsCondition
    {H₁ : E →L[ℂ] E} {ψ₀ : E} (hmom : SatisfiesMomentsCondition H₁ ψ₀) :
    quantumUncertainty H₁ ψ₀ = Real.sqrt (expectVal H₁ ψ₀ * (1 - expectVal H₁ ψ₀)) := by
  unfold quantumUncertainty quantumVariance
  rw [hmom]
  congr 1
  ring

/-- Under the moments condition, `δV_n ≤ 1 / 2`. -/
theorem quantumUncertainty_le_half_of_momentsCondition
    {H₁ : E →L[ℂ] E} {ψ₀ : E} (hmom : SatisfiesMomentsCondition H₁ ψ₀) :
    quantumUncertainty H₁ ψ₀ ≤ 1 / 2 := by
  rw [quantumUncertainty_of_momentsCondition hmom]
  have h : expectVal H₁ ψ₀ * (1 - expectVal H₁ ψ₀) ≤ (1 / 2) ^ 2 := by
    nlinarith [sq_nonneg (expectVal H₁ ψ₀ - 1 / 2)]
  calc Real.sqrt (expectVal H₁ ψ₀ * (1 - expectVal H₁ ψ₀))
      ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

/-- Under the moments condition with nonzero uncertainty, `2 ≤ 1 / δV_n`, so `1 / δV_n` is bounded
below by a positive constant independent of `n`. -/
theorem two_le_inv_quantumUncertainty_of_momentsCondition
    {H₁ : E →L[ℂ] E} {ψ₀ : E} (hmom : SatisfiesMomentsCondition H₁ ψ₀)
    (hpos : 0 < quantumUncertainty H₁ ψ₀) :
    (2 : ℝ) ≤ (quantumUncertainty H₁ ψ₀)⁻¹ := by
  have hle := quantumUncertainty_le_half_of_momentsCondition hmom
  rw [le_inv_comm₀ (by norm_num) hpos]
  linarith

/-- Any family of operators satisfying the moments condition with positive uncertainty fulfills
the asymptotic lower-bound criterion `lim_{n → ∞} 1 / δV_n ≠ 0`
(`eq: final Hamiltonian of projector like condition`, `main.tex:286-322`). -/
theorem not_tendsto_inv_quantumUncertainty_zero
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℂ (F n)]
    (H₁ : ∀ n, F n →L[ℂ] F n) (ψ₀ : ∀ n, F n)
    (hmom : ∀ n, SatisfiesMomentsCondition (H₁ n) (ψ₀ n))
    (hpos : ∀ n, 0 < quantumUncertainty (H₁ n) (ψ₀ n)) :
    ¬ Tendsto (fun n => (quantumUncertainty (H₁ n) (ψ₀ n))⁻¹) atTop (nhds 0) := by
  intro htend
  have hle : (2 : ℝ) ≤ 0 := ge_of_tendsto htend
    (Eventually.of_forall fun n =>
      two_le_inv_quantumUncertainty_of_momentsCondition (hmom n) (hpos n))
  linarith

/-- Every idempotent operator (`H₁ * H₁ = H₁`, in particular every projector) automatically
satisfies the moments condition (`main.tex:338-339`). -/
theorem satisfiesMomentsCondition_of_isIdempotent {H₁ : E →L[ℂ] E} (hid : H₁ * H₁ = H₁)
    (ψ₀ : E) : SatisfiesMomentsCondition H₁ ψ₀ := by
  unfold SatisfiesMomentsCondition
  rw [hid]

/-- Footnote 2 (`main.tex:299-300`): if `H₁² = -H₁`, then the shifted Hamiltonian `H₁' = I + H₁`
is idempotent (`(H₁')² = H₁'`). -/
theorem isIdempotent_one_add_of_sq_eq_neg {H₁ : E →L[ℂ] E} (h : H₁ * H₁ = -H₁) :
    (1 + H₁) * (1 + H₁) = 1 + H₁ := by
  calc (1 + H₁) * (1 + H₁) = 1 + H₁ + H₁ + H₁ * H₁ := by noncomm_ring
    _ = 1 + H₁ + H₁ + (-H₁) := by rw [h]
    _ = 1 + H₁ := by abel

end MomentsCondition

section JointNonVacuityWitness

/-- Concrete non-degenerate joint-hypothesis witness for the QSL adiabatic runtime lower bound:
on the 2D qubit Hilbert space `EuclideanSpace ℂ (Fin 2)` with `H₀ = diag(0, 1)`,
`H₁ = |1⟩⟨1|` rotated to a non-commuting projector `I - |+⟩⟨+|` (specifically `H₁` swapping
`|0⟩ ↔ |1⟩` shifted, `H₁ = (1/2)(I - X)`), constant schedule `s(t) = 1` on `[0, π/2]` and exact
Schrödinger evolution `ψ(t) = e^{-i t H₁} |0⟩`, all hypotheses of `adiabatic_runtime_lower_bound`
hold jointly and yield a nontrivial positive lower bound `T ≥ π / 2` saturated at `T = π / 2`. -/
theorem adiabatic_runtime_lower_bound_nonvacuous :
    ∃ (H₀ H₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : ℝ → EuclideanSpace ℂ (Fin 2)) (φ₁ : EuclideanSpace ℂ (Fin 2))
      (E₀ : ℝ) (s : ℝ → ℝ) (T ε : ℝ),
      IsSelfAdjoint H₀ ∧ IsSelfAdjoint H₁ ∧
      0 < T ∧ 0 ≤ ε ∧ ‖ψ 0‖ = 1 ∧ ‖φ₁‖ = 1 ∧
      H₀ (ψ 0) = (E₀ : ℂ) • ψ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, s t ∈ Icc (0 : ℝ) 1) ∧
      IntegrableOn s (Icc (0 : ℝ) T) ∧
      0 < scheduleAvg s T ∧
      0 < quantumUncertainty H₁ (ψ 0) ∧
      IsSchrodingerEvolution (fun t => adiabaticHamiltonian H₀ H₁ (s t)) ψ T ∧
      1 - fidelity φ₁ (ψ T) ≤ ε ∧
      0 < Real.arcsin (max (1 - ε - fidelity φ₁ (ψ 0)) 0) /
        (scheduleAvg s T * quantumUncertainty H₁ (ψ 0)) := by
  -- Use non-commuting `H₀ = diag(0, 1)`, `H₁ = Pauli X`, `s(t) = 1`, `ψ(t) = (cos t, -i sin t)`,
  -- `φ₁ = (0, 1)`, `T = π / 2`, `ε = 0`.
  let proj1LM : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![0, v.ofLp 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let H₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    proj1LM.toContinuousLinearMap
  let swapLM : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let H₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    swapLM.toContinuousLinearMap
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), 1]
  let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t =>
    (Real.cos t : ℂ) • e₀ + (-Complex.I * (Real.sin t : ℂ)) • e₁
  let φ₁ : EuclideanSpace ℂ (Fin 2) := e₁
  have hH₀ : IsSelfAdjoint H₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_two, H₀, proj1LM]
  have hH₀_eig : H₀ (ψ 0) = ((0 : ℝ) : ℂ) • ψ 0 := by
    ext i
    fin_cases i <;> simp [H₀, proj1LM, ψ, e₀, e₁]
  have hH₁ : IsSelfAdjoint H₁ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, H₁, swapLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hψ₀ : ‖ψ 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ψ, e₀, e₁, Fin.sum_univ_two]
  have hφ₁ : ‖φ₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [φ₁, e₁, Fin.sum_univ_two]
  have hδV : quantumUncertainty H₁ (ψ 0) = 1 := by
    rw [quantumUncertainty_eq_norm hH₁ hψ₀]
    have hexp : expectVal H₁ (ψ 0) = 0 := by
      simp [expectVal, PiLp.inner_apply, Fin.sum_univ_two, H₁, swapLM, ψ, e₀, e₁]
    rw [hexp, EuclideanSpace.norm_eq]
    simp [H₁, swapLM, ψ, e₀, e₁, Fin.sum_univ_two]
  have hfid0 : fidelity φ₁ (ψ 0) = 0 := by
    simp [fidelity, PiLp.inner_apply, Fin.sum_univ_two, φ₁, ψ, e₀, e₁]
  have hfidT : fidelity φ₁ (ψ (Real.pi / 2)) = 1 := by
    simp [fidelity, PiLp.inner_apply, Fin.sum_univ_two, φ₁, ψ, e₀, e₁]
  have hschr : IsSchrodingerEvolution
      (fun t => adiabaticHamiltonian H₀ H₁ ((fun _ => (1 : ℝ)) t)) ψ (Real.pi / 2) := by
    intro t _
    dsimp only
    have hH1 : adiabaticHamiltonian H₀ H₁ 1 = H₁ := by
      simp [adiabaticHamiltonian]
    rw [hH1]
    have h0' : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
      change HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (Complex.ofRealCLM (-Real.sin t)) t at h
      simpa [Complex.ofRealCLM_apply] using h
    have h1' : HasDerivAt (fun s : ℝ => -Complex.I * (Real.sin s : ℂ))
        (-Complex.I * (Real.cos t : ℂ)) t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
      change HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Complex.ofRealCLM (Real.cos t)) t at h
      simpa [Complex.ofRealCLM_apply] using h.const_mul (-Complex.I)
    have hderiv_ψ : HasDerivAt ψ
        ((-(Real.sin t : ℂ)) • e₀ + (-Complex.I * (Real.cos t : ℂ)) • e₁) t :=
      (h0'.smul_const e₀).add (h1'.smul_const e₁)
    have hval_eq : (-(Real.sin t : ℂ)) • e₀ + (-Complex.I * (Real.cos t : ℂ)) • e₁ =
        -Complex.I • H₁ (ψ t) := by
      ext i
      fin_cases i
      · simp [H₁, swapLM, ψ, e₀, e₁, ← mul_assoc]
      · simp [H₁, swapLM, ψ, e₀, e₁]
    rwa [hval_eq] at hderiv_ψ
  have havg : scheduleAvg (fun _ => (1 : ℝ)) (Real.pi / 2) = 1 := by
    unfold scheduleAvg
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      inv_mul_cancel₀ (by positivity)]
  refine ⟨H₀, H₁, ψ, φ₁, 0, fun _ => 1, Real.pi / 2, 0, hH₀, hH₁, by positivity, le_rfl,
    hψ₀, hφ₁, hH₀_eig, fun _ _ => ⟨by norm_num, le_rfl⟩,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    by rw [havg]; norm_num, by rw [hδV]; norm_num, hschr, by rw [hfidT]; norm_num, ?_⟩
  rw [hfid0, havg, hδV]
  simp only [sub_zero, max_eq_left zero_le_one, Real.arcsin_one, mul_one, div_one]
  positivity

end JointNonVacuityWitness

end Papers.arxiv_2207_01604
