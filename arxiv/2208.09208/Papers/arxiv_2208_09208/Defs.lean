/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BoxFourier
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions and Structural Identities for Semi-Discrete Wigner Theory

This module formalizes the foundational definitions and Section I–II.A properties of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213
(2022)) on canonical `Mathlib` and `PaperLib.Analysis.Fourier.BoxFourier` carriers under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.Vec3`, `Papers.arxiv_2208_09208.Mode3`,
  `Papers.arxiv_2208_09208.Vec2`, `Papers.arxiv_2208_09208.Mode2`: three-dimensional and
  two-dimensional continuous phase-space and integer frequency carriers.
* `Papers.arxiv_2208_09208.weylWigner1D`, `Papers.arxiv_2208_09208.weylPotential1D`,
  `Papers.arxiv_2208_09208.wilsonLinePhase`, `Papers.arxiv_2208_09208.continuousWigner`:
  electrostatic Weyl transforms (`\eqref{WT}`, `\eqref{WP}`) and continuous Weyl--Stratonovich
  transform (`\eqref{WWS}`).
* `Papers.arxiv_2208_09208.comToCoords`, `Papers.arxiv_2208_09208.coordsToCom`,
  `Papers.arxiv_2208_09208.com_bounds_of_domain_bounds`,
  `Papers.arxiv_2208_09208.discreteWaveStep`, `Papers.arxiv_2208_09208.discreteMomentumStep`,
  `Papers.arxiv_2208_09208.discreteMomentum`, `Papers.arxiv_2208_09208.discreteWigner`:
  center-of-mass domain bounds (`\eqref{bounds}`), discrete momentum quantization
  (`\eqref{complete}`), and the discrete-momentum Wigner function (`\eqref{WWSdis}`).
* `Papers.arxiv_2208_09208.discreteWigner_gauge_invariant`,
  `Papers.arxiv_2208_09208.im_discreteWigner_eq_zero_of_hermitian`,
  `Papers.arxiv_2208_09208.norm_discreteWigner_le`,
  `Papers.arxiv_2208_09208.hasSum_discreteWigner_diagonal`,
  `Papers.arxiv_2208_09208.boxVolume_mul_discreteWigner_eq_of_support_subset`,
  `Papers.arxiv_2208_09208.exists_nontrivial_discreteWigner_witness`: gauge invariance,
  real-valuedness for Hermitian density matrices, uniform $L^\infty$ bound, marginal momentum
  completeness, coherence-box enlargement scaling, and an intended-domain smooth pure-state
  witness.
* `Papers.arxiv_2208_09208.kernelHF`, `Papers.arxiv_2208_09208.kernelIF`,
  `Papers.arxiv_2208_09208.kernelDF`, `Papers.arxiv_2208_09208.unsignedKernelDF`,
  `Papers.arxiv_2208_09208.discreteWignerPotential`,
  `Papers.arxiv_2208_09208.linearMagneticScalar`,
  `Papers.arxiv_2208_09208.linearElectricField2D`,
  `Papers.arxiv_2208_09208.linearLorentzForce2D`: electromagnetic evolution kernels
  (`\eqref{HF}`, `\eqref{IF}`, `\eqref{DF}`, `\eqref{calP}`) and 2D linear electromagnetic fields.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section I, `\eqref{WT}`, `\eqref{WP}`, `\eqref{WWS}`:
  `weylWigner1D`, `weylPotential1D`, `wilsonLinePhase`, `continuousWigner`,
  `continuousWigner_gauge_invariant`.
* Section II.A, `\eqref{bounds}`, `\eqref{FT}`, `\eqref{complete}`,
  `\eqref{WWSdis}`: `comToCoords`, `coordsToCom`, `com_bounds_of_domain_bounds`,
  `discreteWaveStep`, `discreteMomentumStep`, `discreteMomentum`, `discreteWigner`,
  `discreteWigner_eq_boxFourierCoeff`, `discreteWigner_gauge_invariant`,
  `im_discreteWigner_eq_zero_of_hermitian`, `norm_discreteWigner_le`,
  `hasSum_discreteWigner_diagonal`, `boxVolume_mul_discreteWigner_eq_of_support_subset`,
  `exists_nontrivial_discreteWigner_witness`.
* Section II.B (`\eqref{HF}`, `\eqref{IF}`, `\eqref{DF}`, `\eqref{calP}`) and Section III:
  `kernelHF`, `kernelIF`, `kernelDF`, `unsignedKernelDF`,
  `discreteWignerPotential`, `linearMagneticScalar`, `linearMagneticField3D`,
  `linearElectricField2D`, `linearLorentzForce2D`, `discreteMomentumStep2D`,
  `discreteMomentum2D`.

## Formalization Notes

None for the definitions in this module; see `README.md#formalization-notes` for sign and
index discrepancies in downstream equations (`\eqref{taulin}` and `\eqref{tauend}`,
`\eqref{eqdiscrete}` and Appendix C, `\eqref{IbyParts}`, and Section III.C.1 step (iv)).
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

/-- Three-dimensional spatial or momentum coordinate vector in `Fin 3 → ℝ`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Three-dimensional integer momentum mode index in `Fin 3 → ℤ`. -/
abbrev Mode3 := Fin 3 → ℤ

/-- Two-dimensional spatial or momentum coordinate vector in `Fin 2 → ℝ`. -/
abbrev Vec2 := Fin 2 → ℝ

/-- Two-dimensional integer momentum mode index in `Fin 2 → ℤ`. -/
abbrev Mode2 := Fin 2 → ℤ

section SectionOne

/-- One-dimensional continuous Weyl transform `\eqref{WT}` of a density matrix `ρ`. -/
def weylWigner1D (C ℏ : ℝ) (ρ : ℝ → ℝ → ℂ) (p x : ℝ) : ℂ :=
  (C : ℂ) * ∫ s : ℝ, ρ (x + s / 2) (x - s / 2) *
    Complex.exp (-Complex.I * ((s * p / ℏ : ℝ) : ℂ))

theorem weylWigner1D_def (C ℏ : ℝ) (ρ : ℝ → ℝ → ℂ) (p x : ℝ) :
    weylWigner1D C ℏ ρ p x =
      (C : ℂ) * ∫ s : ℝ, ρ (x + s / 2) (x - s / 2) *
        Complex.exp (-Complex.I * ((s * p / ℏ : ℝ) : ℂ)) := by
  rw [weylWigner1D]

/-- One-dimensional continuous Wigner potential `\eqref{WP}` for potential energy `V = e φ`. -/
def weylPotential1D (C ℏ : ℝ) (V : ℝ → ℝ) (p x : ℝ) : ℂ :=
  ((C : ℂ) / (Complex.I * (ℏ : ℂ))) * ∫ s : ℝ,
    ((V (x - s / 2) - V (x + s / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((s * p / ℏ : ℝ) : ℂ))

theorem weylPotential1D_def (C ℏ : ℝ) (V : ℝ → ℝ) (p x : ℝ) :
    weylPotential1D C ℏ V p x =
      ((C : ℂ) / (Complex.I * (ℏ : ℂ))) * ∫ s : ℝ,
        ((V (x - s / 2) - V (x + s / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((s * p / ℏ : ℝ) : ℂ)) := by
  rw [weylPotential1D]

/-- Straight-line Wilson-line phase factor
`exp (-i e / (2 ℏ) s · ∫_{-1}^1 A(x + s τ / 2) dτ)` appearing in `\eqref{WWS}` and
`\eqref{WWSdis}`. -/
def wilsonLinePhase (ℏ e : ℝ) (A : Vec3 → Vec3) (x s : Vec3) : ℂ :=
  Complex.exp (-Complex.I *
    ((e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
      A (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ))

theorem wilsonLinePhase_def (ℏ e : ℝ) (A : Vec3 → Vec3) (x s : Vec3) :
    wilsonLinePhase ℏ e A x s =
      Complex.exp (-Complex.I *
        ((e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
          A (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ)) := by
  rw [wilsonLinePhase]

@[simp] theorem norm_wilsonLinePhase (ℏ e : ℝ) (A : Vec3 → Vec3) (x s : Vec3) :
    ‖wilsonLinePhase ℏ e A x s‖ = 1 := by
  rw [wilsonLinePhase_def,
    show -Complex.I *
      ((e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
        A (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ) =
      ((-(e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
        A (fun j ↦ x j + s j * τ / 2) i) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem wilsonLinePhase_zero_vecPot (ℏ e : ℝ) (x s : Vec3) :
    wilsonLinePhase ℏ e (fun _ _ ↦ 0) x s = 1 := by
  simp [wilsonLinePhase_def]

@[simp] theorem wilsonLinePhase_zero_rel (ℏ e : ℝ) (A : Vec3 → Vec3) (x : Vec3) :
    wilsonLinePhase ℏ e A x 0 = 1 := by
  simp [wilsonLinePhase_def]

/-- Continuous 3D Weyl--Stratonovich transform `\eqref{WWS}` in kinetic momentum `P` and
center-of-mass position `x`. -/
def continuousWigner (ℏ e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ) (P x : Vec3) : ℂ :=
  (((2 * Real.pi * ℏ) ^ 3 : ℝ) : ℂ)⁻¹ * ∫ s : Vec3,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * P i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x s *
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)

theorem continuousWigner_def (ℏ e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ) (P x : Vec3) :
    continuousWigner ℏ e A ρ P x =
      (((2 * Real.pi * ℏ) ^ 3 : ℝ) : ℂ)⁻¹ * ∫ s : Vec3,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * P i) / ℏ : ℝ) : ℂ)) *
          wilsonLinePhase ℏ e A x s *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by
  rw [continuousWigner]

end SectionOne

section CenterOfMassAndLattice

/-- Center-of-mass `(x, s)` to two-point coordinates `(x + s / 2, x - s / 2)`. -/
def comToCoords (x s : Vec3) : Vec3 × Vec3 :=
  (fun i ↦ x i + s i / 2, fun i ↦ x i - s i / 2)

/-- Two-point coordinates `(r₁, r₂)` to center-of-mass coordinates
`((r₁ + r₂) / 2, r₁ - r₂)`. -/
def coordsToCom (r₁ r₂ : Vec3) : Vec3 × Vec3 :=
  (fun i ↦ (r₁ i + r₂ i) / 2, fun i ↦ r₁ i - r₂ i)

@[simp] theorem comToCoords_coordsToCom (r₁ r₂ : Vec3) :
    comToCoords (coordsToCom r₁ r₂).1 (coordsToCom r₁ r₂).2 = (r₁, r₂) := by
  ext i <;> simp only [comToCoords, coordsToCom] <;> ring

@[simp] theorem coordsToCom_comToCoords (x s : Vec3) :
    coordsToCom (comToCoords x s).1 (comToCoords x s).2 = (x, s) := by
  ext i <;> simp only [comToCoords, coordsToCom] <;> ring

/-- Domain bounds `\eqref{bounds}`: if `0 < r₁, r₂ < L / 2` componentwise, then the
center-of-mass coordinates satisfy `0 < x < L / 2` and `-L / 2 < s < L / 2`. -/
theorem com_bounds_of_domain_bounds {L r₁ r₂ : Vec3}
    (hr₁ : ∀ i, 0 < r₁ i ∧ r₁ i < L i / 2) (hr₂ : ∀ i, 0 < r₂ i ∧ r₂ i < L i / 2) (i : Fin 3) :
    0 < (coordsToCom r₁ r₂).1 i ∧ (coordsToCom r₁ r₂).1 i < L i / 2 ∧
      -(L i / 2) < (coordsToCom r₁ r₂).2 i ∧ (coordsToCom r₁ r₂).2 i < L i / 2 := by
  rcases hr₁ i with ⟨h1a, h1b⟩
  rcases hr₂ i with ⟨h2a, h2b⟩
  dsimp only [coordsToCom]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Discrete wavevector step `Δ k_i = 2π / L_i` (`\eqref{complete}`). -/
def discreteWaveStep (L : Vec3) (i : Fin 3) : ℝ := 2 * Real.pi / L i

theorem discreteWaveStep_def (L : Vec3) (i : Fin 3) :
    discreteWaveStep L i = 2 * Real.pi / L i := by rw [discreteWaveStep]

/-- Discrete momentum step `Δ p_i = 2π ℏ / L_i` (`\eqref{complete}`). -/
def discreteMomentumStep (ℏ : ℝ) (L : Vec3) (i : Fin 3) : ℝ := 2 * Real.pi * ℏ / L i

theorem discreteMomentumStep_def (ℏ : ℝ) (L : Vec3) (i : Fin 3) :
    discreteMomentumStep ℏ L i = 2 * Real.pi * ℏ / L i := by rw [discreteMomentumStep]

/-- Relation `Δ p_i = ℏ Δ k_i` between discrete momentum and wavevector steps. -/
theorem discreteMomentumStep_eq_hbar_mul_waveStep (ℏ : ℝ) (L : Vec3) (i : Fin 3) :
    discreteMomentumStep ℏ L i = ℏ * discreteWaveStep L i := by
  rw [discreteMomentumStep_def, discreteWaveStep_def]; ring

/-- Discrete kinetic momentum vector `P_m = (m_x Δ p_x, m_y Δ p_y, m_z Δ p_z)`
(`\eqref{WWSdis}`). -/
def discreteMomentum (ℏ : ℝ) (L : Vec3) (m : Mode3) (i : Fin 3) : ℝ :=
  (m i : ℝ) * discreteMomentumStep ℏ L i

theorem discreteMomentum_def (ℏ : ℝ) (L : Vec3) (m : Mode3) (i : Fin 3) :
    discreteMomentum ℏ L m i = (m i : ℝ) * discreteMomentumStep ℏ L i := by
  rw [discreteMomentum]

@[simp] theorem discreteMomentum_zero (ℏ : ℝ) (L : Vec3) :
    discreteMomentum ℏ L 0 = 0 := by
  ext i; simp [discreteMomentum_def]

theorem discreteMomentum_add (ℏ : ℝ) (L : Vec3) (m n : Mode3) :
    discreteMomentum ℏ L (m + n) = discreteMomentum ℏ L m + discreteMomentum ℏ L n := by
  ext i; simp only [discreteMomentum_def, Pi.add_apply, Int.cast_add]; ring

theorem discreteMomentum_sub (ℏ : ℝ) (L : Vec3) (m n : Mode3) :
    discreteMomentum ℏ L (m - n) = discreteMomentum ℏ L m - discreteMomentum ℏ L n := by
  ext i; simp only [discreteMomentum_def, Pi.sub_apply, Int.cast_sub]; ring

/-- Exact bridge between `exp (-i s · P_m / ℏ)` and `star (Fourier.boxFourierMode L m s)`. -/
theorem exp_neg_div_hbar_eq_star_boxFourierMode {ℏ : ℝ} (hℏ : ℏ ≠ 0) (L : Vec3) (m : Mode3)
    (s : Vec3) :
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) =
      star (Fourier.boxFourierMode L m s) := by
  rw [Fourier.star_boxFourierMode, Fourier.boxFourierMode_apply]
  congr 1
  simp only [discreteMomentum_def, discreteMomentumStep_def, Fourier.boxWaveVector_apply]
  push_cast
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hsum : (∑ i : Fin 3, (s i : ℂ) * ((m i : ℂ) * (2 * Real.pi * (ℏ : ℂ) / (L i : ℂ)))) /
      (ℏ : ℂ) =
      ∑ i : Fin 3, (2 * Real.pi * (m i : ℂ) / (L i : ℂ)) * (s i : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hℏC]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

end CenterOfMassAndLattice

section DiscreteWigner

/-- Discrete-momentum gauge-invariant Wigner function `\eqref{WWSdis}` on the coherence box
`(-L/2, L/2)`. -/
def discreteWigner (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (m : Mode3) (x : Vec3) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x s *
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)

theorem discreteWigner_def (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (m : Mode3) (x : Vec3) :
    discreteWigner ℏ e L A ρ m x =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          wilsonLinePhase ℏ e A x s *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by
  rw [discreteWigner]

/-- Identification of `discreteWigner` as the normalized `Fourier.boxFourierCoeff` of the
Wilson-line-dressed density matrix on `Fourier.centeredBox L`. -/
theorem discreteWigner_eq_boxFourierCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ) (m : Mode3) (x : Vec3) :
    discreteWigner ℏ e L A ρ m x =
      Fourier.boxFourierCoeff L
        (fun s ↦ wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))
        m := by
  rw [discreteWigner_def, Fourier.boxFourierCoeff_def, real_smul, Complex.ofReal_inv]
  refine congrArg ((Fourier.boxVolume L : ℂ)⁻¹ * ·)
    (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
  rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, smul_eq_mul, mul_assoc]

/-- Fundamental theorem of calculus along the straight-line segment `τ ↦ x + (τ / 2) s` for a
`C¹` gauge scalar field `χ : Vec3 → ℝ`. -/
theorem integral_line_grad_eq_sub {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) (x s : Vec3) :
    (∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
      fderiv ℝ χ (fun j ↦ x j + s j * τ / 2) (Pi.single i 1)) =
      2 * (χ (fun j ↦ x j + s j / 2) - χ (fun j ↦ x j - s j / 2)) := by
  let γ : ℝ → Vec3 := fun τ j ↦ x j + s j * τ / 2
  have hχ_diff : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hγ : ∀ τ : ℝ, HasDerivAt γ (fun j ↦ s j / 2) τ := fun τ ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hcomp : HasFDerivAt γ
        (ContinuousLinearMap.pi fun j : Fin 3 ↦
          ContinuousLinearMap.toSpanSingleton ℝ (s j * 1 / 2)) τ :=
      hasFDerivAt_pi.2 fun j : Fin 3 ↦
        (((hasDerivAt_id τ).const_mul (s j)).div_const (2 : ℝ) |>.const_add (x j)).hasFDerivAt
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ fun j ↦ s j / 2) =
        ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (s j * 1 / 2) := by
      ext v; simp [mul_one]
    rwa [heq]
  have hcomp : ∀ τ ∈ [[(-1 : ℝ), 1]],
      HasDerivAt (χ ∘ γ) (∑ i : Fin 3, s i / 2 * fderiv ℝ χ (γ τ) (Pi.single i 1)) τ :=
    fun τ _ ↦ by
      have hd := (hχ_diff (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ τ)
      have hexp : fderiv ℝ χ (γ τ) (fun j ↦ s j / 2) =
          ∑ i : Fin 3, (s i / 2) * fderiv ℝ χ (γ τ) (Pi.single i 1) := by
        rw [show (fun j ↦ s j / 2) = ∑ i : Fin 3, (s i / 2) • Pi.single i (1 : ℝ) by
          ext j; simp [Finset.sum_apply, Pi.single_apply],
          map_sum (fderiv ℝ χ (γ τ))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rwa [hexp] at hd
  have hint_i (i : Fin 3) :
      IntervalIntegrable (fun τ ↦ fderiv ℝ χ (γ τ) (Pi.single i 1)) volume (-1) 1 := by
    have hcont : Continuous fun τ ↦ fderiv ℝ χ (γ τ) (Pi.single i 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        ((hχ.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous γ)))
    exact hcont.intervalIntegrable (-1) 1
  have hint_sum :
      IntervalIntegrable (fun τ ↦ ∑ i : Fin 3, s i / 2 * fderiv ℝ χ (γ τ) (Pi.single i 1))
        volume (-1) 1 :=
    IntervalIntegrable.sum Finset.univ fun i _ ↦ (hint_i i).const_mul (s i / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint_sum
  have hint_fin3 :
      (∫ τ in (-1 : ℝ)..1, ∑ i : Fin 3, s i / 2 * fderiv ℝ χ (γ τ) (Pi.single i 1)) =
      ∑ i : Fin 3, ∫ τ in (-1 : ℝ)..1, s i / 2 * fderiv ℝ χ (γ τ) (Pi.single i 1) := by
    simp only [Fin.sum_univ_three]
    rw [intervalIntegral.integral_add
        (((hint_i 0).const_mul _).add ((hint_i 1).const_mul _)) ((hint_i 2).const_mul _),
      intervalIntegral.integral_add ((hint_i 0).const_mul _) ((hint_i 1).const_mul _)]
  rw [hint_fin3] at hftc
  simp_rw [intervalIntegral.integral_const_mul] at hftc
  have hγ1 : γ 1 = fun j ↦ x j + s j / 2 := by ext j; simp [γ]
  have hγm1 : γ (-1) = fun j ↦ x j - s j / 2 := by ext j; simp [γ]; ring
  rw [Function.comp_apply, Function.comp_apply, hγ1, hγm1] at hftc
  have hsum_eq :
      (∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, fderiv ℝ χ (γ τ) (Pi.single i 1)) =
      2 * ∑ i : Fin 3, (s i / 2) * ∫ τ in (-1 : ℝ)..1, fderiv ℝ χ (γ τ) (Pi.single i 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, hftc]

/-- Pointwise gauge-invariance cancellation of the Wilson-line-dressed density matrix under
`A ↦ A + ∇χ` and `ρ(r₁, r₂) ↦ exp(i e (χ(r₁) - χ(r₂)) / ℏ) ρ(r₁, r₂)`. -/
theorem wilsonLinePhase_mul_rho_gauge_invariant {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {A : Vec3 → Vec3}
    (hA : ∀ i, Continuous fun y ↦ A y i) (ρ : Vec3 → Vec3 → ℂ) (x s : Vec3) :
    wilsonLinePhase ℏ e (fun y i ↦ A y i + fderiv ℝ χ y (Pi.single i 1)) x s *
        (Complex.exp (Complex.I * ((e * (χ (fun i ↦ x i + s i / 2) -
          χ (fun i ↦ x i - s i / 2)) / ℏ : ℝ) : ℂ)) *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) =
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by
  let γ : ℝ → Vec3 := fun τ j ↦ x j + s j * τ / 2
  have hint_A (i : Fin 3) : IntervalIntegrable (fun τ ↦ A (γ τ) i) volume (-1) 1 :=
    ((hA i).comp (by fun_prop : Continuous γ)).intervalIntegrable (-1) 1
  have hint_χ (i : Fin 3) :
      IntervalIntegrable (fun τ ↦ fderiv ℝ χ (γ τ) (Pi.single i 1)) volume (-1) 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      ((hχ.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous γ))).intervalIntegrable
      (-1) 1
  have hsplit : (∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
        (A (γ τ) i + fderiv ℝ χ (γ τ) (Pi.single i 1))) =
      (∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) +
        2 * (χ (fun j ↦ x j + s j / 2) - χ (fun j ↦ x j - s j / 2)) := by
    rw [← integral_line_grad_eq_sub hχ x s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_add (hint_A i) (hint_χ i), mul_add]
  rw [wilsonLinePhase_def, wilsonLinePhase_def, ← mul_assoc, ← Complex.exp_add]
  congr 2
  change -Complex.I * ((e / (2 * ℏ) *
      ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1,
        (A (γ τ) i + fderiv ℝ χ (γ τ) (Pi.single i 1)) : ℝ) : ℂ) +
      Complex.I * ((e * (χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)) / ℏ : ℝ) : ℂ) =
    -Complex.I * ((e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i : ℝ) : ℂ)
  rw [hsplit]
  have hreal :
      -(e / (2 * ℏ) * ((∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) +
        2 * (χ (fun j ↦ x j + s j / 2) - χ (fun j ↦ x j - s j / 2)))) +
      e * (χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)) / ℏ =
      -(e / (2 * ℏ) * ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) := by
    field_simp [hℏ]; ring
  calc -Complex.I * (((e / (2 * ℏ) * ((∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) +
          2 * (χ (fun j ↦ x j + s j / 2) - χ (fun j ↦ x j - s j / 2)))) : ℝ) : ℂ) +
        Complex.I * ((e * (χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)) / ℏ : ℝ) : ℂ)
      = Complex.I * (((-(e / (2 * ℏ) * ((∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) +
          2 * (χ (fun j ↦ x j + s j / 2) - χ (fun j ↦ x j - s j / 2)))) +
        e * (χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)) / ℏ) : ℝ) : ℂ) := by
          push_cast; ring
    _ = Complex.I * ((-(e / (2 * ℏ) *
          ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i) : ℝ) : ℂ) := by rw [hreal]
    _ = -Complex.I * ((e / (2 * ℏ) *
          ∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (γ τ) i : ℝ) : ℂ) := by push_cast; ring

/-- Electromagnetic gauge invariance of the discrete-momentum Wigner function `\eqref{WWSdis}`. -/
theorem discreteWigner_gauge_invariant {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {A : Vec3 → Vec3}
    (hA : ∀ i, Continuous fun y ↦ A y i) (ρ : Vec3 → Vec3 → ℂ) (m : Mode3) (x : Vec3) :
    discreteWigner ℏ e L (fun y i ↦ A y i + fderiv ℝ χ y (Pi.single i 1))
        (fun r₁ r₂ ↦ Complex.exp (Complex.I * ((e * (χ r₁ - χ r₂) / ℏ : ℝ) : ℂ)) * ρ r₁ r₂) m x =
      discreteWigner ℏ e L A ρ m x := by
  rw [discreteWigner_def, discreteWigner_def]
  refine congrArg ((Fourier.boxVolume L : ℂ)⁻¹ * ·)
    (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
  rw [mul_assoc, wilsonLinePhase_mul_rho_gauge_invariant hℏ e hχ hA ρ x s, ← mul_assoc]

/-- Electromagnetic gauge invariance of the continuous Weyl--Stratonovich Wigner function
`\eqref{WWS}`. -/
theorem continuousWigner_gauge_invariant {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {A : Vec3 → Vec3}
    (hA : ∀ i, Continuous fun y ↦ A y i) (ρ : Vec3 → Vec3 → ℂ) (P x : Vec3) :
    continuousWigner ℏ e (fun y i ↦ A y i + fderiv ℝ χ y (Pi.single i 1))
        (fun r₁ r₂ ↦ Complex.exp (Complex.I * ((e * (χ r₁ - χ r₂) / ℏ : ℝ) : ℂ)) * ρ r₁ r₂) P x =
      continuousWigner ℏ e A ρ P x := by
  rw [continuousWigner_def, continuousWigner_def]
  refine congrArg ((((2 * Real.pi * ℏ) ^ 3 : ℝ) : ℂ)⁻¹ * ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only
  rw [mul_assoc, wilsonLinePhase_mul_rho_gauge_invariant hℏ e hχ hA ρ x s, ← mul_assoc]

private lemma wilsonLinePhase_neg_rel (ℏ e : ℝ) (A : Vec3 → Vec3) (x s : Vec3) :
    wilsonLinePhase ℏ e A x (-s) = star (wilsonLinePhase ℏ e A x s) := by
  rw [wilsonLinePhase_def, wilsonLinePhase_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  have hline : (∑ i : Fin 3, (-s) i * ∫ τ in (-1 : ℝ)..1,
        A (fun j ↦ x j + (-s) j * τ / 2) i) =
      -(∑ i : Fin 3, s i * ∫ τ in (-1 : ℝ)..1, A (fun j ↦ x j + s j * τ / 2) i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ))
      (f := fun τ : ℝ ↦ A (fun j ↦ x j + s j * τ / 2) i)
    simp only [Pi.neg_apply, neg_neg] at hcomp ⊢
    have hrew : (fun τ : ℝ ↦ A (fun j ↦ x j + -(s j) * τ / 2) i) =
        fun τ : ℝ ↦ A (fun j ↦ x j + s j * (-τ) / 2) i := funext fun τ ↦ by
      congr 1; ext j; ring
    rw [hrew, hcomp]; ring
  rw [hline]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Complex conjugation of `discreteWigner` for a Hermitian density matrix
`ρ r₂ r₁ = star (ρ r₁ r₂)` leaves `discreteWigner` invariant. -/
theorem star_discreteWigner_of_hermitian (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ∀ r₁ r₂, ρ r₂ r₁ = star (ρ r₁ r₂)) (m : Mode3) (x : Vec3) :
    star (discreteWigner ℏ e L A ρ m x) = discreteWigner ℏ e L A ρ m x := by
  rw [discreteWigner_def, star_mul, mul_comm, Complex.star_def, map_inv₀,
    Complex.conj_ofReal, ← integral_conj]
  refine congrArg ((Fourier.boxVolume L : ℂ)⁻¹ * ·) ?_
  have hbox_neg : (Neg.neg : Vec3 → Vec3) ⁻¹' Fourier.centeredBox L = Fourier.centeredBox L := by
    ext s; simp only [Set.mem_preimage, Fourier.mem_centeredBox, Pi.neg_apply, Set.mem_Ioo]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (MeasurableEquiv.neg Vec3)
      (volume.restrict (Fourier.centeredBox L)) (volume.restrict (Fourier.centeredBox L)) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure Vec3)).restrict_preimage
      (Fourier.measurableSet_centeredBox L)
    rwa [hbox_neg] at h1
  rw [← hmp.integral_comp' (fun s ↦
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  change starRingEnd ℂ (Complex.exp (-Complex.I *
        (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) =
    Complex.exp (-Complex.I *
        (((∑ i : Fin 3, (-s) i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x (-s) * ρ (fun i ↦ x i + (-s) i / 2) (fun i ↦ x i - (-s) i / 2)
  rw [show starRingEnd ℂ (Complex.exp (-Complex.I *
        (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) =
      star (Complex.exp (-Complex.I *
        (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ))) *
      star (wilsonLinePhase ℏ e A x s) *
      star (ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) by simp [mul_assoc],
    ← wilsonLinePhase_neg_rel ℏ e A x s, ← hρ]
  have hcom1 : (fun i ↦ x i + (-s) i / 2) = fun i ↦ x i - s i / 2 := funext fun i ↦ by simp; ring
  have hcom2 : (fun i ↦ x i - (-s) i / 2) = fun i ↦ x i + s i / 2 := funext fun i ↦ by simp; ring
  rw [hcom1, hcom2, Complex.star_def, ← Complex.exp_conj]
  congr 3
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_div, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Real-valuedness of `discreteWigner` for Hermitian density matrices (`(f_w).im = 0`). -/
theorem im_discreteWigner_eq_zero_of_hermitian (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ∀ r₁ r₂, ρ r₂ r₁ = star (ρ r₁ r₂)) (m : Mode3) (x : Vec3) :
    (discreteWigner ℏ e L A ρ m x).im = 0 := by
  have h := congrArg Complex.im (star_discreteWigner_of_hermitian ℏ e L A hρ m x)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Uniform $L^\infty$ bound for `discreteWigner` on `Fourier.centeredBox L`. -/
theorem norm_discreteWigner_le (ℏ e : ℝ) {L : Vec3} (hL : ∀ i, 0 < L i) (A : Vec3 → Vec3)
    (ρ : Vec3 → Vec3 → ℂ) (m : Mode3) (x : Vec3) :
    ‖discreteWigner ℏ e L A ρ m x‖ ≤
      (Fourier.boxVolume L)⁻¹ *
        ∫ s in Fourier.centeredBox L, ‖ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)‖ := by
  rw [discreteWigner_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Fourier.boxVolume_pos hL).le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Fourier.boxVolume_pos hL).le)
  calc ‖∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          wilsonLinePhase ℏ e A x s *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)‖
      ≤ ∫ s in Fourier.centeredBox L,
          ‖Complex.exp (-Complex.I *
            (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          wilsonLinePhase ℏ e A x s *
          ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s in Fourier.centeredBox L, ‖ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)‖ := by
        refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_
        have hexp : ‖Complex.exp (-Complex.I *
            (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ))‖ = 1 := by
          rw [show -Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ) =
              (((-((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ)) : ℝ) : ℂ) * Complex.I by
                push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, norm_mul, hexp, norm_wilsonLinePhase, one_mul, one_mul]

/-- Marginal momentum completeness: summing `discreteWigner` over all integer modes `m : Mode3`
recovers the diagonal spatial density `ρ x x` whenever the Wilson-line-dressed relative-coordinate
profile is continuous, supported inside `Fourier.centeredBox L`, and has summable coefficients. -/
theorem hasSum_discreteWigner_diagonal {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) {L : Vec3}
    (hL : ∀ i, 0 < L i) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ) (x : Vec3)
    (hcont : Continuous fun s : Vec3 ↦
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))
    (hsupp : ∀ s : Vec3, s ∉ Fourier.centeredBox L →
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) = 0)
    (hsum : Summable fun m : Mode3 ↦ discreteWigner ℏ e L A ρ m x) :
    HasSum (fun m : Mode3 ↦ discreteWigner ℏ e L A ρ m x) (ρ x x) := by
  have h0mem : (0 : Vec3) ∈ Fourier.centeredBox L :=
    Fourier.mem_centeredBox.2 fun i ↦ by
      simp only [Pi.zero_apply]; exact ⟨by linarith [hL i], by linarith [hL i]⟩
  have hsum' : Summable (Fourier.boxFourierCoeff L (fun s : Vec3 ↦
      wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))) :=
    hsum.congr fun m ↦ discreteWigner_eq_boxFourierCoeff hℏ e L A ρ m x
  have hinv := Fourier.hasSum_boxFourier_of_summable hL hcont hsupp hsum' h0mem
  simp only [wilsonLinePhase_zero_rel, Pi.zero_apply, zero_div, add_zero, sub_zero, one_mul] at hinv
  refine hinv.congr_fun fun m ↦ ?_
  have hmode0 : Fourier.boxFourierMode L m 0 = 1 := by
    rw [Fourier.boxFourierMode_apply]; simp
  rw [hmode0, mul_one]
  exact discreteWigner_eq_boxFourierCoeff hℏ e L A ρ m x

/-- Coherence-box enlargement scaling (Footnote 7): if `ρ (x + s/2, x - s/2)` vanishes outside
`centeredBox L₁` and `L₁ ≤ L₂` componentwise, then enlarging the box from `L₁` to `L₂` at matched
physical kinetic momentum `P_m^(L₂) = P_{m'}^(L₁)` rescales `discreteWigner` solely by the inverse
box volume ratio `|Q_{L₁}| / |Q_{L₂}|`. -/
theorem boxVolume_mul_discreteWigner_eq_of_support_subset {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ)
    {L₁ L₂ : Vec3} (hL : ∀ i, L₁ i ≤ L₂ i) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    {m₂ m₁ : Mode3} (hmom : discreteMomentum ℏ L₂ m₂ = discreteMomentum ℏ L₁ m₁) (x : Vec3)
    (hsupp : ∀ s : Vec3, s ∉ Fourier.centeredBox L₁ →
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) = 0) :
    (Fourier.boxVolume L₂ : ℂ) * discreteWigner ℏ e L₂ A ρ m₂ x =
      (Fourier.boxVolume L₁ : ℂ) * discreteWigner ℏ e L₁ A ρ m₁ x := by
  have hphase : ∀ s : Vec3,
      Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L₂ m₂ i) / ℏ : ℝ) : ℂ)) =
        star (Fourier.boxFourierMode L₁ m₁ s) := fun s ↦ by
    rw [hmom]; exact exp_neg_div_hbar_eq_star_boxFourierMode hℏ L₁ m₁ s
  have henl := Fourier.integral_centeredBox_eq_of_support_subset hL
    (f := fun s : Vec3 ↦ wilsonLinePhase ℏ e A x s *
      ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))
    (fun s hs ↦ by rw [hsupp s hs, mul_zero]) m₂
  have hlhs : (Fourier.boxVolume L₂ : ℂ) * discreteWigner ℏ e L₂ A ρ m₂ x =
      ∫ s in Fourier.centeredBox L₂,
        star (Fourier.boxFourierMode L₂ m₂ s) *
          (wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) := by
    rw [discreteWigner_def]
    calc (Fourier.boxVolume L₂ : ℂ) * ((Fourier.boxVolume L₂ : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L₂,
            Complex.exp (-Complex.I *
              (((∑ i : Fin 3, s i * discreteMomentum ℏ L₂ m₂ i) / ℏ : ℝ) : ℂ)) *
              wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))
        = (Fourier.boxVolume L₂ : ℂ) * ((Fourier.boxVolume L₂ : ℂ)⁻¹ *
            ∫ s in Fourier.centeredBox L₂,
              star (Fourier.boxFourierMode L₂ m₂ s) *
                (wilsonLinePhase ℏ e A x s *
                  ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))) := by
          refine congrArg (fun z ↦ (Fourier.boxVolume L₂ : ℂ) * ((Fourier.boxVolume L₂ : ℂ)⁻¹ * z))
            (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L₂) fun s _ ↦ ?_)
          rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, mul_assoc]
      _ = _ := by
          by_cases hvol : (Fourier.boxVolume L₂ : ℂ) = 0
          · rw [hvol, zero_mul]
            have h0 : Fourier.boxVolume L₂ = 0 := Complex.ofReal_eq_zero.1 hvol
            have hmeas : volume (Fourier.centeredBox L₂) = 0 := by
              by_cases hnonneg : ∀ i, 0 ≤ L₂ i
              · rw [Fourier.volume_centeredBox hnonneg, h0, ENNReal.ofReal_zero]
              · push Not at hnonneg; obtain ⟨i, hi⟩ := hnonneg
                have hemp : Fourier.centeredBox L₂ = ∅ := by
                  ext s; simp only [Fourier.mem_centeredBox, Set.mem_Ioo, Set.mem_empty_iff_false,
                    iff_false, not_forall, not_and, not_lt]
                  exact ⟨i, fun h ↦ by linarith⟩
                rw [hemp, measure_empty]
            simp [hmeas]
          · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
  have hrhs : (Fourier.boxVolume L₁ : ℂ) * discreteWigner ℏ e L₁ A ρ m₁ x =
      ∫ s in Fourier.centeredBox L₁,
        star (Fourier.boxFourierMode L₁ m₁ s) *
          (wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) := by
    rw [discreteWigner_def]
    calc (Fourier.boxVolume L₁ : ℂ) * ((Fourier.boxVolume L₁ : ℂ)⁻¹ *
          ∫ s in Fourier.centeredBox L₁,
            Complex.exp (-Complex.I *
              (((∑ i : Fin 3, s i * discreteMomentum ℏ L₁ m₁ i) / ℏ : ℝ) : ℂ)) *
              wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))
        = (Fourier.boxVolume L₁ : ℂ) * ((Fourier.boxVolume L₁ : ℂ)⁻¹ *
            ∫ s in Fourier.centeredBox L₁,
              star (Fourier.boxFourierMode L₁ m₁ s) *
                (wilsonLinePhase ℏ e A x s *
                  ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))) := by
          refine congrArg (fun z ↦ (Fourier.boxVolume L₁ : ℂ) * ((Fourier.boxVolume L₁ : ℂ)⁻¹ * z))
            (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L₁) fun s _ ↦ ?_)
          rw [exp_neg_div_hbar_eq_star_boxFourierMode hℏ, mul_assoc]
      _ = _ := by
          by_cases hvol : (Fourier.boxVolume L₁ : ℂ) = 0
          · rw [hvol, zero_mul]
            have h0 : Fourier.boxVolume L₁ = 0 := Complex.ofReal_eq_zero.1 hvol
            have hmeas : volume (Fourier.centeredBox L₁) = 0 := by
              by_cases hnonneg : ∀ i, 0 ≤ L₁ i
              · rw [Fourier.volume_centeredBox hnonneg, h0, ENNReal.ofReal_zero]
              · push Not at hnonneg; obtain ⟨i, hi⟩ := hnonneg
                have hemp : Fourier.centeredBox L₁ = ∅ := by
                  ext s; simp only [Fourier.mem_centeredBox, Set.mem_Ioo, Set.mem_empty_iff_false,
                    iff_false, not_forall, not_and, not_lt]
                  exact ⟨i, fun h ↦ by linarith⟩
                rw [hemp, measure_empty]
            simp [hmeas]
          · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
  rw [hlhs, hrhs]
  have henl' : (∫ s in Fourier.centeredBox L₂,
        star (Fourier.boxFourierMode L₂ m₂ s) *
          (wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2))) =
      ∫ s in Fourier.centeredBox L₁,
        star (Fourier.boxFourierMode L₂ m₂ s) *
          (wilsonLinePhase ℏ e A x s * ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)) := by
    simpa [smul_eq_mul] using henl
  rw [henl']
  refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L₁) fun s _ ↦ ?_
  rw [← hphase s, exp_neg_div_hbar_eq_star_boxFourierMode hℏ]

/-- Smooth compactly supported 3D pure-state density matrix `ρ(r₁, r₂) = ψ(r₁) conj(ψ(r₂))`
built from radial `ContDiffBump` wavefunctions centered at `x₀`. -/
def smoothBumpPureState (x₀ : Vec3) (rIn rOut : ℝ) (hr : 0 < rIn ∧ rIn < rOut) :
    Vec3 → Vec3 → ℂ :=
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hr.1, hr.2⟩
  let ψ : Vec3 → ℂ := fun r ↦ ∏ i : Fin 3, (b (r i - x₀ i) : ℂ)
  fun r₁ r₂ ↦ ψ r₁ * star (ψ r₂)

/-- Intended-domain non-vacuity witness: on a bounded coherence box `L = (4, 4, 4)`, the smooth
compactly supported pure-state density matrix `smoothBumpPureState` is Hermitian, supported in
`(0, L / 2)`, real-valued in Wigner space, and has strictly positive zero-mode Wigner density
`discreteWigner ℏ e L 0 ρ 0 x₀ > 0`. -/
theorem exists_nontrivial_discreteWigner_witness (ℏ e : ℝ) :
    let L : Vec3 := fun _ ↦ 4
    let x₀ : Vec3 := fun _ ↦ 1
    let ρ := smoothBumpPureState x₀ (1 / 4) (1 / 2) ⟨by norm_num, by norm_num⟩
    (∀ r₁ r₂, ρ r₂ r₁ = star (ρ r₁ r₂)) ∧
      (∀ m, (discreteWigner ℏ e L (fun _ _ ↦ 0) ρ m x₀).im = 0) ∧
      0 < (discreteWigner ℏ e L (fun _ _ ↦ 0) ρ 0 x₀).re := by
  intro L x₀ ρ
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hherm : ∀ r₁ r₂, ρ r₂ r₁ = star (ρ r₁ r₂) := fun r₁ r₂ ↦ by
    dsimp [ρ, smoothBumpPureState]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  refine ⟨hherm, fun m ↦ im_discreteWigner_eq_zero_of_hermitian ℏ e L _ hherm m x₀, ?_⟩
  have hρ_eq : ∀ s : Vec3,
      ρ (fun i ↦ x₀ i + s i / 2) (fun i ↦ x₀ i - s i / 2) =
        (((∏ i : Fin 3, b (s i / 2) ^ 2) : ℝ) : ℂ) := fun s ↦ by
    dsimp [ρ, smoothBumpPureState, b]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hev : b (-(s i / 2)) = b (s i / 2) := by
      simpa using b.neg (s i / 2)
    rw [add_sub_cancel_left, sub_sub_cancel_left]
    change b (s i / 2) * b (-(s i / 2)) = b (s i / 2) ^ 2
    rw [hev, sq]
  have hcont_prod : Continuous fun s : Vec3 ↦ ∏ i : Fin 3, b (s i / 2) ^ 2 := by
    have hcoord (i : Fin 3) : Continuous fun s : Vec3 ↦ b (s i / 2) ^ 2 :=
      (b.continuous.comp ((continuous_apply i : Continuous fun s : Vec3 ↦ s i).div_const 2)).pow 2
    simp only [Fin.prod_univ_three]
    exact ((hcoord 0).mul (hcoord 1)).mul (hcoord 2)
  have hre : (discreteWigner ℏ e L (fun _ _ ↦ 0) ρ 0 x₀).re =
      (Fourier.boxVolume L)⁻¹ * ∫ s in Fourier.centeredBox L, ∏ i : Fin 3, b (s i / 2) ^ 2 := by
    rw [discreteWigner_def]
    simp only [discreteMomentum_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, wilsonLinePhase_zero_vecPot]
    have hint_real : (∫ s in Fourier.centeredBox L,
          ρ (fun i ↦ x₀ i + s i / 2) (fun i ↦ x₀ i - s i / 2)) =
        (((∫ s in Fourier.centeredBox L, ∏ i : Fin 3, b (s i / 2) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM]
      · refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_
        exact hρ_eq s
      · exact hcont_prod.integrableOn_Icc.mono_set fun s hs ↦
          ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le,
            fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩
    rw [hint_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have hLpos : ∀ i : Fin 3, 0 < L i := fun _ ↦ by norm_num [L]
  refine mul_pos (inv_pos.2 (Fourier.boxVolume_pos hLpos)) ?_
  have hbox_sub : Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)) ⊆ Fourier.centeredBox L :=
    Fourier.centeredBox_mono fun _ ↦ by norm_num [L]
  have hint_pos : 0 < ∫ _ in Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Fourier.volume_centeredBox_toReal fun _ ↦ by norm_num]
    exact Fourier.boxVolume_pos fun _ ↦ by norm_num
  have hsub_int : (∫ s in Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)),
        ∏ i : Fin 3, b (s i / 2) ^ 2) ≤
      ∫ s in Fourier.centeredBox L, ∏ i : Fin 3, b (s i / 2) ^ 2 :=
    setIntegral_mono_set
      ((hcont_prod.integrableOn_Icc).mono_set
        (fun s hs ↦ ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le,
          fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩))
      (Filter.Eventually.of_forall fun s ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hbox_sub)
  have heq_small : (∫ s in Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)),
        ∏ i : Fin 3, b (s i / 2) ^ 2) =
      ∫ _ in Fourier.centeredBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)), (1 : ℝ) := by
    refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox _) fun s hs ↦ ?_
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := Fourier.mem_centeredBox.1 hs i
    have hb1 : b (s i / 2) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      change -(1 / 4 : ℝ) ≤ s i / 2 ∧ s i / 2 ≤ 1 / 4
      constructor <;> linarith [hi.1, hi.2])
    rw [hb1, one_pow]
  linarith

end DiscreteWigner

section KernelsAndLinearFields

/-- First magnetic Fourier kernel `H^F(x, m, τ)` defined by the normalized box Fourier transform of
`s' ↦ s' × B(x + s' τ / 2)`. -/
def kernelHF (ℏ : ℝ) (L : Vec3) (B : Vec3 → Vec3) (x : Vec3) (m : Mode3) (τ : ℝ) :
    Fin 3 → ℂ :=
  fun j ↦ (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      (((s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) j : ℝ) : ℂ)

/-- Coordinate evaluation of `kernelHF`. -/
theorem kernelHF_apply (ℏ : ℝ) (L : Vec3) (B : Vec3 → Vec3) (x : Vec3) (m : Mode3) (τ : ℝ)
    (j : Fin 3) :
    kernelHF ℏ L B x m τ j =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          (((s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) j : ℝ) : ℂ) := by
  rw [kernelHF]

/-- Second magnetic Fourier kernel `I^F(x, m, η, τ)` defined by the normalized box Fourier
transform of `s' ↦ (s' × B(x + s' η / 2)) · (s' × B(x + s' τ / 2))`. -/
def kernelIF (ℏ : ℝ) (L : Vec3) (B : Vec3 → Vec3) (x : Vec3) (m : Mode3) (η τ : ℝ) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      (((s ⨯₃ B (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
        (s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) : ℝ) : ℂ)

/-- Defining integral formula for `kernelIF`. -/
theorem kernelIF_def (ℏ : ℝ) (L : Vec3) (B : Vec3 → Vec3) (x : Vec3) (m : Mode3) (η τ : ℝ) :
    kernelIF ℏ L B x m η τ =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          (((s ⨯₃ B (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
            (s ⨯₃ B (fun i ↦ x i + s i * τ / 2)) : ℝ) : ℂ) := by
  rw [kernelIF]

/-- Electric Fourier kernel `D^F(x, m, τ)` with leading minus sign
`- |Q_L|⁻¹ ∫_{Q_L} exp(-i s · P_m / ℏ) (s · E(x + s τ / 2)) ds`. -/
def kernelDF (ℏ : ℝ) (L : Vec3) (E : Vec3 → Vec3) (x : Vec3) (m : Mode3) (τ : ℝ) : ℂ :=
  -((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      ((∑ i : Fin 3, s i * E (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ))

/-- Defining integral formula for `kernelDF`. -/
theorem kernelDF_def (ℏ : ℝ) (L : Vec3) (E : Vec3 → Vec3) (x : Vec3) (m : Mode3) (τ : ℝ) :
    kernelDF ℏ L E x m τ =
      -((Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          ((∑ i : Fin 3, s i * E (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ)) := by
  rw [kernelDF]

/-- Unsigned electric box Fourier integral
`|Q_L|⁻¹ ∫_{Q_L} exp(-i s · P_m / ℏ) (s · E(x + s τ / 2)) ds = -kernelDF ℏ L E x m τ`. -/
def unsignedKernelDF (ℏ : ℝ) (L : Vec3) (E : Vec3 → Vec3) (x : Vec3) (m : Mode3) (τ : ℝ) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      ((∑ i : Fin 3, s i * E (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ)

/-- Defining integral formula for `unsignedKernelDF`. -/
theorem unsignedKernelDF_def (ℏ : ℝ) (L : Vec3) (E : Vec3 → Vec3) (x : Vec3) (m : Mode3)
    (τ : ℝ) :
    unsignedKernelDF ℏ L E x m τ =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          ((∑ i : Fin 3, s i * E (fun j ↦ x j + s j * τ / 2) i : ℝ) : ℂ) := by
  rw [unsignedKernelDF]

@[simp] theorem unsignedKernelDF_eq_neg_kernelDF (ℏ : ℝ) (L : Vec3) (E : Vec3 → Vec3)
    (x : Vec3) (m : Mode3) (τ : ℝ) :
    unsignedKernelDF ℏ L E x m τ = -kernelDF ℏ L E x m τ := by
  rw [unsignedKernelDF_def, kernelDF_def, neg_neg]

/-- Discrete-momentum Wigner potential `V_w(m, x)` on `Fourier.centeredBox L`. -/
def discreteWignerPotential (ℏ : ℝ) (L : Vec3) (V : Vec3 → ℝ) (m : Mode3) (x : Vec3) : ℂ :=
  ((Fourier.boxVolume L : ℂ) * (Complex.I * (ℏ : ℂ)))⁻¹ * ∫ s in Fourier.centeredBox L,
    Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
      ((V (fun i ↦ x i - s i / 2) - V (fun i ↦ x i + s i / 2) : ℝ) : ℂ)

/-- Defining integral formula for `discreteWignerPotential`. -/
theorem discreteWignerPotential_def (ℏ : ℝ) (L : Vec3) (V : Vec3 → ℝ) (m : Mode3) (x : Vec3) :
    discreteWignerPotential ℏ L V m x =
      ((Fourier.boxVolume L : ℂ) * (Complex.I * (ℏ : ℂ)))⁻¹ * ∫ s in Fourier.centeredBox L,
        Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
          ((V (fun i ↦ x i - s i / 2) - V (fun i ↦ x i + s i / 2) : ℝ) : ℂ) := by
  rw [discreteWignerPotential]

/-- Linear magnetic field profile `B(y) = B₀ + B₁ y`. -/
def linearMagneticScalar (B₀ B₁ y : ℝ) : ℝ := B₀ + B₁ * y

/-- Defining formula for `linearMagneticScalar`. -/
theorem linearMagneticScalar_def (B₀ B₁ y : ℝ) :
    linearMagneticScalar B₀ B₁ y = B₀ + B₁ * y := by rw [linearMagneticScalar]

/-- Three-dimensional linear magnetic field `B(x, y, z) = (0, 0, B₀ + B₁ y)`. -/
def linearMagneticField3D (B₀ B₁ : ℝ) (x : Vec3) : Vec3 :=
  ![0, 0, linearMagneticScalar B₀ B₁ (x 1)]

@[simp] theorem linearMagneticField3D_apply (B₀ B₁ : ℝ) (x : Vec3) :
    linearMagneticField3D B₀ B₁ x = ![0, 0, linearMagneticScalar B₀ B₁ (x 1)] := by
  rw [linearMagneticField3D]

/-- Two-dimensional linear electric field `E(x, y) = (E_x x, E_y y)`. -/
def linearElectricField2D (Ex Ey : ℝ) (x : Vec2) : Vec2 :=
  ![Ex * x 0, Ey * x 1]

@[simp] theorem linearElectricField2D_apply (Ex Ey : ℝ) (x : Vec2) :
    linearElectricField2D Ex Ey x = ![Ex * x 0, Ey * x 1] := by
  rw [linearElectricField2D]

/-- Classical Lorentz force `F(P, x) = e (E(x) + (P × B(y)) / m)` in the planar linear
electromagnetic regime. -/
def linearLorentzForce2D (e m Ex Ey B₀ B₁ : ℝ) (P x : Vec2) : Vec2 :=
  ![e * (Ex * x 0 + P 1 * linearMagneticScalar B₀ B₁ (x 1) / m),
    e * (Ey * x 1 - P 0 * linearMagneticScalar B₀ B₁ (x 1) / m)]

@[simp] theorem linearLorentzForce2D_apply (e m Ex Ey B₀ B₁ : ℝ) (P x : Vec2) :
    linearLorentzForce2D e m Ex Ey B₀ B₁ P x =
      ![e * (Ex * x 0 + P 1 * linearMagneticScalar B₀ B₁ (x 1) / m),
        e * (Ey * x 1 - P 0 * linearMagneticScalar B₀ B₁ (x 1) / m)] := by
  rw [linearLorentzForce2D]

/-- Two-dimensional discrete momentum step `Δ P_i = 2π ℏ / L_i`. -/
def discreteMomentumStep2D (ℏ : ℝ) (L : Vec2) (i : Fin 2) : ℝ := 2 * Real.pi * ℏ / L i

/-- Defining formula for `discreteMomentumStep2D`. -/
theorem discreteMomentumStep2D_def (ℏ : ℝ) (L : Vec2) (i : Fin 2) :
    discreteMomentumStep2D ℏ L i = 2 * Real.pi * ℏ / L i := by rw [discreteMomentumStep2D]

/-- Two-dimensional discrete momentum `P_M = (M_x Δ P_x, M_y Δ P_y)`. -/
def discreteMomentum2D (ℏ : ℝ) (L : Vec2) (M : Mode2) (i : Fin 2) : ℝ :=
  (M i : ℝ) * discreteMomentumStep2D ℏ L i

/-- Defining formula for `discreteMomentum2D`. -/
theorem discreteMomentum2D_def (ℏ : ℝ) (L : Vec2) (M : Mode2) (i : Fin 2) :
    discreteMomentum2D ℏ L M i = (M i : ℝ) * discreteMomentumStep2D ℏ L i := by
  rw [discreteMomentum2D]

end KernelsAndLinearFields

end Papers.arxiv_2208_09208
