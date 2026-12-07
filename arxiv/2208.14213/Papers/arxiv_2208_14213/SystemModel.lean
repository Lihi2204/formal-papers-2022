module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Clustered Molecular Nanonetwork System Model

This module formalizes the three-dimensional spatial, diffusive molecular propagation, and
time-slotted Poisson reception models of Azimi-Abarghouyi, Dhillon, and Tassiulas
(`arXiv:2208.14213v2`, Section II):

- **Three-dimensional ambient space and Thomas cluster process (TCP) offspring PDF** (`\eqref{1}`):
  offspring nano-machines (NMs) around a cluster center in `EuclideanSpace ℝ (Fin 3)` follow an
  isotropic three-dimensional Gaussian density `tcpOffspringPdf σ y` with variance `σ ^ 2`, which
  is rotationally invariant and integrates to `1` over `EuclideanSpace ℝ (Fin 3)`.
- **Diffusive molecular propagation kernel and slot observation probabilities**
  (`\eqref{ISI_channel}`, `\eqref{main_channel}`, `\eqref{channel_function}`): the probability
  `channelObservationProb r₀ D μ t d` that a molecule released at distance `d` from a passive
  spherical fusion center (FC) of radius `r₀` in a medium with diffusion coefficient `D` and
  degradation rate `μ` is observed after duration `t`, and the time-slotted observation
  probability `slotObservationProb r₀ D μ T L i d`.
- **Modulation constellation, Poisson received molecule law, and Table 1 regime**:
  `ModulationConstellation M` modeling ordered release counts `0 ≤ x 0 < x 1 < ... < x (M - 1)`
  with uniform symbol probability `1 / M`, the Poisson reception law `receivedMoleculeLaw`
  (`\eqref{signal}`), and a non-vacuity witness instantiated on the paper's Table 1 parameters.

## Main declarations

- `Papers.arxiv_2208_14213.Point3`: canonical three-dimensional Euclidean space
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2208_14213.IsRotationallyInvariantPdf`: rotational invariance predicate on
  `Point3 → ℝ`.
- `Papers.arxiv_2208_14213.tcpOffspringPdf`: three-dimensional isotropic Gaussian offspring PDF
  of the Thomas cluster process (`\eqref{1}`).
- `Papers.arxiv_2208_14213.integral_tcpOffspringPdf`: unit integral normalization of
  `tcpOffspringPdf σ` on `Point3` for `0 < σ`.
- `Papers.arxiv_2208_14213.channelObservationProb`,
  `Papers.arxiv_2208_14213.slotObservationProb`:
  diffusive channel observation kernel `g(t, d)` and time-slot observation probability `p_{iL}(d)`.
- `Papers.arxiv_2208_14213.channelObservationProb_pos`,
  `Papers.arxiv_2208_14213.channelObservationProb_le_exp_neg`,
  `Papers.arxiv_2208_14213.channelObservationProb_lt_one`: strict positivity, exponential decay
  bound, and upper bound `< 1` on `g(t, d)`.
- `Papers.arxiv_2208_14213.ModulationConstellation`,
  `Papers.arxiv_2208_14213.receivedMoleculeLaw`: `M`-ary strictly increasing molecular release
  constellation and Poisson received molecule count law (`\eqref{signal}`).

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v2`, Section II):
  - Section II.A, Eq. (1): `Point3`, `IsRotationallyInvariantPdf`, `tcpOffspringPdf`,
    `isRotationallyInvariantPdf_tcpOffspringPdf`, `integral_tcpOffspringPdf`.
  - Section II.B, Eqs. (2)–(4): `channelObservationProb`, `slotObservationProb`,
    `channelObservationProb_pos`, `channelObservationProb_le_exp_neg`,
    `channelObservationProb_lt_one`, `slotObservationProb_pos`,
    `slotObservationProb_le_exp_neg`, `channelObservationProb_eq_integral`,
    `channelObservationProb_le_exp_sub_sq`, `slotObservationProb_le_exp_sub_sq`.
  - Section II.B–C, Eq. (5), Table 1: `ModulationConstellation`,
    `receivedMoleculeLaw`, `receivedMoleculeLaw_real_singleton`, `table1Constellation`,
    `table1_parameters_consistent`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14213

open MeasureTheory Real Set
open scoped Topology

/-- Canonical three-dimensional Euclidean space `ℝ³` hosting fusion centers and nano-machines. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Spatial offspring density and 3D Thomas cluster process (Section II.A) -/

/-- A density `f : Point3 → ℝ` is rotationally invariant if `f y` depends only on `‖y‖`. -/
def IsRotationallyInvariantPdf (f : Point3 → ℝ) : Prop :=
  ∀ y₁ y₂ : Point3, ‖y₁‖ = ‖y₂‖ → f y₁ = f y₂

/-- Unfolding lemma for `IsRotationallyInvariantPdf`. -/
theorem isRotationallyInvariantPdf_def (f : Point3 → ℝ) :
    IsRotationallyInvariantPdf f ↔ ∀ y₁ y₂ : Point3, ‖y₁‖ = ‖y₂‖ → f y₁ = f y₂ := by
  rfl

/-- Isotropic three-dimensional Gaussian offspring probability density function of the Thomas
cluster process (TCP) with standard deviation `σ`:
`f_Y(y) = ((2 * π) ^ (3 / 2) * σ ^ 3)⁻¹ * exp (-‖y‖ ^ 2 / (2 * σ ^ 2))`. -/
def tcpOffspringPdf (σ : ℝ) (y : Point3) : ℝ :=
  1 / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding lemma for `tcpOffspringPdf`. -/
theorem tcpOffspringPdf_def (σ : ℝ) (y : Point3) :
    tcpOffspringPdf σ y =
      1 / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- `tcpOffspringPdf σ` is strictly positive everywhere when `0 < σ`. -/
theorem tcpOffspringPdf_pos {σ : ℝ} (hσ : 0 < σ) (y : Point3) : 0 < tcpOffspringPdf σ y := by
  rw [tcpOffspringPdf_def]
  positivity

/-- `tcpOffspringPdf σ` is non-negative everywhere when `0 ≤ σ`. -/
theorem tcpOffspringPdf_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (y : Point3) : 0 ≤ tcpOffspringPdf σ y := by
  rw [tcpOffspringPdf_def]
  positivity

/-- `tcpOffspringPdf σ` is continuous on `Point3`. -/
@[fun_prop]
theorem continuous_tcpOffspringPdf (σ : ℝ) : Continuous (tcpOffspringPdf σ) := by
  unfold tcpOffspringPdf
  fun_prop

/-- `tcpOffspringPdf σ` is rotationally invariant for every `σ : ℝ`. -/
theorem isRotationallyInvariantPdf_tcpOffspringPdf (σ : ℝ) :
    IsRotationallyInvariantPdf (tcpOffspringPdf σ) := by
  intro y₁ y₂ hnorm
  simp only [tcpOffspringPdf_def, hnorm]

/-- Coordinate expansion of `‖y‖ ^ 2` in `Point3`. -/
theorem norm_sq_point3 (y : Point3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma one_dim_gaussian_integral {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * σ ^ 2)) = Real.sqrt (2 * π) * σ := by
  have hrew : (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      fun t : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
    ext t; congr 1; ring
  rw [hrew, integral_gaussian (2 * σ ^ 2)⁻¹]
  have hpi : π / (2 * σ ^ 2)⁻¹ = 2 * π * σ ^ 2 := by field_simp
  rw [hpi, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]

/-- Unit normalization of the 3D TCP offspring PDF over `Point3` for `0 < σ`. -/
theorem integral_tcpOffspringPdf {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : Point3, tcpOffspringPdf σ y = 1 := by
  let e : (Fin 3 → ℝ) ≃ᵐ Point3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.integral_comp e.measurableEmbedding (tcpOffspringPdf σ)]
  have hcoord : (fun v : Fin 3 → ℝ ↦ tcpOffspringPdf σ (e v)) =
      fun v : Fin 3 → ℝ ↦ (1 / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3)) *
        ((Real.exp (-v 0 ^ 2 / (2 * σ ^ 2)) * Real.exp (-v 1 ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-v 2 ^ 2 / (2 * σ ^ 2))) := by
    ext v
    have hv : ‖e v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [e, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
    simp only [tcpOffspringPdf_def, hv]
    have hdiv : -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * σ ^ 2) =
        (-v 0 ^ 2 / (2 * σ ^ 2) + -v 1 ^ 2 / (2 * σ ^ 2)) + -v 2 ^ 2 / (2 * σ ^ 2) := by ring
    rw [hdiv, Real.exp_add, Real.exp_add]
  rw [hcoord, integral_const_mul]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))
  have hprod : (∫ v : Fin 3 → ℝ, (g (v 0) * g (v 1)) * g (v 2)) =
      ((∫ t : ℝ, g t) * (∫ t : ℝ, g t)) * (∫ t : ℝ, g t) := by
    simpa only [Fin.prod_univ_three] using
      (integral_fintype_prod_volume_eq_prod (fun _ : Fin 3 ↦ g))
  change (1 / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3)) *
    (∫ v : Fin 3 → ℝ, (g (v 0) * g (v 1)) * g (v 2)) = 1
  rw [hprod, one_dim_gaussian_integral hσ]
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hpow : (2 * π) ^ ((3 : ℝ) / 2) = Real.sqrt (2 * π) ^ 3 := by
    have h1 : (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
    rw [h1, Real.rpow_mul h2pi_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hpow]
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp

/-! ### 2. Diffusive molecular propagation kernel and slot observation probability (Section II.B) -/

/-- Diffusive molecular channel observation probability `g(t, d)` (`\eqref{channel_function}`) for
a point-source NM at distance `d` from a passive spherical FC of radius `r₀`, diffusion coefficient
`D`, degradation rate `μ`, and propagation duration `t`. -/
def channelObservationProb (r₀ D μ t d : ℝ) : ℝ :=
  Real.exp (-μ * t) *
    ((1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
        TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
      (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))))

/-- Unfolding lemma for `channelObservationProb`. -/
theorem channelObservationProb_def (r₀ D μ t d : ℝ) :
    channelObservationProb r₀ D μ t d =
      Real.exp (-μ * t) *
        ((1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
            TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
          (Real.sqrt (D * t) / (Real.sqrt π * d)) *
            (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t)))) := by
  rfl

/-- Observation probability `p_{iL}(d) = g((L - i + 1)T, d)` (`\eqref{ISI_channel}`,
`\eqref{main_channel}`) of a molecule released in slot `i` (`1 ≤ i ≤ L`) at distance `d` and
observed at the end of slot `L`. -/
def slotObservationProb (r₀ D μ T : ℝ) (L i : ℕ) (d : ℝ) : ℝ :=
  channelObservationProb r₀ D μ (((L - i + 1 : ℕ) : ℝ) * T) d

/-- Unfolding lemma for `slotObservationProb`. -/
theorem slotObservationProb_def (r₀ D μ T : ℝ) (L i : ℕ) (d : ℝ) :
    slotObservationProb r₀ D μ T L i d =
      channelObservationProb r₀ D μ (((L - i + 1 : ℕ) : ℝ) * T) d := by
  rfl

/-- At `i = L`, `slotObservationProb` reduces to `g(T, d)` (`\eqref{main_channel}`). -/
@[simp]
theorem slotObservationProb_self (r₀ D μ T : ℝ) (L : ℕ) (d : ℝ) :
    slotObservationProb r₀ D μ T L L d = channelObservationProb r₀ D μ T d := by
  simp [slotObservationProb_def]

private lemma bracket_integral_identity {r₀ D t d : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hd : 0 < d) :
    (1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
        TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
      (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) =
      (1 / (2 * Real.sqrt π * d * Real.sqrt (D * t))) *
        ∫ r in (0 : ℝ)..r₀, r *
          (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t))) := by
  let s : ℝ := 2 * Real.sqrt (D * t)
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hpi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd_ne : d ≠ 0 := hd.ne'
  have hcont_exp : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by fun_prop
  have herf_sum :
      TauCeti.Real.erf ((r₀ - d) / s) + TauCeti.Real.erf ((r₀ + d) / s) =
        (2 / Real.sqrt π) * ∫ u in ((d - r₀) / s)..((d + r₀) / s), Real.exp (-u ^ 2) := by
    have hneg : TauCeti.Real.erf ((r₀ - d) / s) = -TauCeti.Real.erf ((d - r₀) / s) := by
      rw [← TauCeti.Real.erf_neg]; congr 1; ring
    have hr_eq : (r₀ + d) / s = (d + r₀) / s := by ring
    rw [hneg, hr_eq, TauCeti.Real.erf_def, TauCeti.Real.erf_def]
    have hsub_int :
        (∫ u in (0 : ℝ)..((d + r₀) / s), Real.exp (-u ^ 2)) -
          (∫ u in (0 : ℝ)..((d - r₀) / s), Real.exp (-u ^ 2)) =
          ∫ u in ((d - r₀) / s)..((d + r₀) / s), Real.exp (-u ^ 2) :=
      intervalIntegral.integral_interval_sub_left
        (hcont_exp.intervalIntegrable _ _) (hcont_exp.intervalIntegrable _ _)
    rw [← hsub_int]
    ring
  have hftc :
      ∫ u in ((d - r₀) / s)..((d + r₀) / s), (-2 * u * Real.exp (-u ^ 2)) =
        Real.exp (-((d + r₀) / s) ^ 2) - Real.exp (-((d - r₀) / s) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun u _ ↦ ?_)
      ((by fun_prop : Continuous fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2)).intervalIntegrable _ _)
    have h := (hasDerivAt_id u).pow 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Real.exp (-u ^ 2) * (-(2 * u ^ 1))) u := by
      simpa using (h.neg).exp
    convert h2 using 1; ring
  have hexp_sq_plus : -((d + r₀) / s) ^ 2 = -(r₀ + d) ^ 2 / (4 * D * t) := by
    dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hexp_sq_minus : -((d - r₀) / s) ^ 2 = -(r₀ - d) ^ 2 / (4 * D * t) := by
    dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hleft_int :
      (1 / 2) * (TauCeti.Real.erf ((r₀ - d) / s) + TauCeti.Real.erf ((r₀ + d) / s)) +
        (Real.sqrt (D * t) / (Real.sqrt π * d)) *
          (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) =
        (1 / Real.sqrt π) * ∫ u in ((d - r₀) / s)..((d + r₀) / s),
          (1 - (s / d) * u) * Real.exp (-u ^ 2) := by
    rw [herf_sum, ← hexp_sq_plus, ← hexp_sq_minus, ← hftc]
    have hlin : ∫ u in ((d - r₀) / s)..((d + r₀) / s), (1 - (s / d) * u) * Real.exp (-u ^ 2) =
        (∫ u in ((d - r₀) / s)..((d + r₀) / s), Real.exp (-u ^ 2)) +
        (s / (2 * d)) *
          ∫ u in ((d - r₀) / s)..((d + r₀) / s), (-2 * u * Real.exp (-u ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          (hcont_exp.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun u : ℝ ↦
            (s / (2 * d)) * (-2 * u * Real.exp (-u ^ 2))).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      field_simp; ring
    rw [hlin]
    dsimp only [s]
    field_simp
  have hsub :
      ∫ u in ((d - r₀) / s)..((d + r₀) / s), (1 - (s / d) * u) * Real.exp (-u ^ 2) =
        (1 / s) * ∫ r in (-r₀)..r₀, (-r / d) * Real.exp (-((d + r) / s) ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := -r₀) (b := r₀)
      (fun u : ℝ ↦ (1 - (s / d) * u) * Real.exp (-u ^ 2)) (inv_ne_zero hs_ne) (d / s)
    have ha : s⁻¹ * (-r₀) + d / s = (d - r₀) / s := by field_simp; ring
    have hb : s⁻¹ * r₀ + d / s = (d + r₀) / s := by field_simp; ring
    rw [ha, hb, smul_eq_mul, inv_inv] at hcomp
    have hcomp' :
        ∫ u in ((d - r₀) / s)..((d + r₀) / s), (1 - (s / d) * u) * Real.exp (-u ^ 2) =
          (1 / s) *
            ∫ x in (-r₀)..r₀,
              (1 - (s / d) * (s⁻¹ * x + d / s)) * Real.exp (-(s⁻¹ * x + d / s) ^ 2) := by
      rw [hcomp]
      field_simp [hs_ne]
    rw [hcomp']
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have h1 : 1 - s / d * (s⁻¹ * r + d / s) = -r / d := by field_simp; ring
    have h2 : s⁻¹ * r + d / s = (d + r) / s := by field_simp; ring
    rw [h1, h2]
  have hsplit :
      ∫ r in (-r₀)..r₀, (-r / d) * Real.exp (-((d + r) / s) ^ 2) =
        (1 / d) * ∫ r in (0 : ℝ)..r₀,
          r * (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t))) := by
    have hc_base : Continuous fun r : ℝ ↦ (-r / d) * Real.exp (-((d + r) / s) ^ 2) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) (hc_base.intervalIntegrable _ _) (hc_base.intervalIntegrable _ _)]
    have hneg_part :
        ∫ r in (-r₀)..(0 : ℝ), (-r / d) * Real.exp (-((d + r) / s) ^ 2) =
          ∫ r in (0 : ℝ)..r₀, (r / d) * Real.exp (-((d - r) / s) ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg
        (a := (0 : ℝ)) (b := r₀) (fun r : ℝ ↦ (-r / d) * Real.exp (-((d + r) / s) ^ 2))
      simp only [neg_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 1; ring
    rw [hneg_part, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun r : ℝ ↦
        (r / d) * Real.exp (-((d - r) / s) ^ 2)).intervalIntegrable _ _)
      (hc_base.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hp : -((d + r) / s) ^ 2 = -(d + r) ^ 2 / (4 * D * t) := by
      dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hm : -((d - r) / s) ^ 2 = -(d - r) ^ 2 / (4 * D * t) := by
      dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hp, hm]
    field_simp; ring
  rw [hleft_int, hsub, hsplit]
  dsimp only [s]
  field_simp

/-- The diffusive channel observation probability `g(t, d)` is strictly positive for all
`r₀ > 0`, `D > 0`, `t > 0`, `d > 0`, and `μ : ℝ`. -/
theorem channelObservationProb_pos {r₀ D μ t d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (ht : 0 < t) (hd : 0 < d) :
    0 < channelObservationProb r₀ D μ t d := by
  rw [channelObservationProb_def, bracket_integral_identity hD ht hd]
  refine mul_pos (Real.exp_pos _) (mul_pos (by positivity) ?_)
  refine intervalIntegral.integral_pos hr₀
    (Continuous.continuousOn (by fun_prop))
    (fun r hr ↦ ?_)
    ⟨r₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · have hr_nonneg : 0 ≤ r := hr.1.le
    refine mul_nonneg hr_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    have hsq : (d + r) ^ 2 - (d - r) ^ 2 = 4 * d * r := by ring
    have hnum : 0 ≤ 4 * d * r := by positivity
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  · have hr2_pos : 0 < r₀ / 2 := by linarith
    refine mul_pos hr2_pos (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
    have hsq : (d + r₀ / 2) ^ 2 - (d - r₀ / 2) ^ 2 = 4 * d * (r₀ / 2) := by ring
    have hnum : 0 < 4 * d * (r₀ / 2) := by positivity
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith

/-- Exponential degradation envelope `g(t, d) ≤ exp (-μ * t)` for `r₀ > 0`, `D > 0`, `t > 0`,
`d > 0`. -/
theorem channelObservationProb_le_exp_neg {r₀ D μ t d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (ht : 0 < t) (hd : 0 < d) :
    channelObservationProb r₀ D μ t d ≤ Real.exp (-μ * t) := by
  rw [channelObservationProb_def]
  have h1 : TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) ≤ 1 :=
    (le_abs_self _).trans (TauCeti.Real.abs_erf_lt_one _).le
  have h2 : TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t))) ≤ 1 :=
    (le_abs_self _).trans (TauCeti.Real.abs_erf_lt_one _).le
  have h3 : Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) -
      Real.exp (-(r₀ - d) ^ 2 / (4 * D * t)) ≤ 0 := by
    rw [sub_nonpos, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
    have hsq : (r₀ + d) ^ 2 - (r₀ - d) ^ 2 = 4 * r₀ * d := by ring
    have hnum : 0 ≤ 4 * r₀ * d := by positivity
    linarith
  have hbr : (1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
      TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
      (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) ≤ 1 := by
    have hmul : (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    linarith
  calc Real.exp (-μ * t) * _ ≤ Real.exp (-μ * t) * 1 :=
        mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
    _ = Real.exp (-μ * t) := mul_one _

/-- `g(t, d) < 1` whenever `r₀ > 0`, `D > 0`, `t > 0`, `d > 0`, and `0 ≤ μ`. -/
theorem channelObservationProb_lt_one {r₀ D μ t d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hμ : 0 ≤ μ) (ht : 0 < t) (hd : 0 < d) :
    channelObservationProb r₀ D μ t d < 1 := by
  rw [channelObservationProb_def]
  have h1 : TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) < 1 :=
    (le_abs_self _).trans_lt (TauCeti.Real.abs_erf_lt_one _)
  have h2 : TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t))) < 1 :=
    (le_abs_self _).trans_lt (TauCeti.Real.abs_erf_lt_one _)
  have h3 : Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) -
      Real.exp (-(r₀ - d) ^ 2 / (4 * D * t)) < 0 := by
    rw [sub_neg, Real.exp_lt_exp, div_lt_div_iff_of_pos_right (by positivity)]
    have hsq : (r₀ + d) ^ 2 - (r₀ - d) ^ 2 = 4 * r₀ * d := by ring
    have hnum : 0 < 4 * r₀ * d := by positivity
    linarith
  have hbr : (1 / 2) * (TauCeti.Real.erf ((r₀ - d) / (2 * Real.sqrt (D * t))) +
      TauCeti.Real.erf ((r₀ + d) / (2 * Real.sqrt (D * t)))) +
      (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) < 1 := by
    have hmul : (Real.sqrt (D * t) / (Real.sqrt π * d)) *
        (Real.exp (-(r₀ + d) ^ 2 / (4 * D * t)) - Real.exp (-(r₀ - d) ^ 2 / (4 * D * t))) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) h3
    linarith
  have hexp : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc Real.exp (-μ * t) * _ < Real.exp (-μ * t) * 1 :=
        mul_lt_mul_of_pos_left hbr (Real.exp_pos _)
    _ = Real.exp (-μ * t) := mul_one _
    _ ≤ 1 := hexp

/-- For `1 ≤ i ≤ L`, `0 < slotObservationProb r₀ D μ T L i d` when `r₀, D, T, d > 0`. -/
theorem slotObservationProb_pos {r₀ D μ T : ℝ} {L i : ℕ} {d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hd : 0 < d) :
    0 < slotObservationProb r₀ D μ T L i d := by
  rw [slotObservationProb_def]
  have ht : 0 < ((L - i + 1 : ℕ) : ℝ) * T := by positivity
  exact channelObservationProb_pos hr₀ hD ht hd

/-- For `1 ≤ i ≤ L` and `0 ≤ μ`, `slotObservationProb r₀ D μ T L i d < 1`. -/
theorem slotObservationProb_lt_one {r₀ D μ T : ℝ} {L i : ℕ} {d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hμ : 0 ≤ μ) (hT : 0 < T) (hd : 0 < d) :
    slotObservationProb r₀ D μ T L i d < 1 := by
  rw [slotObservationProb_def]
  have ht : 0 < ((L - i + 1 : ℕ) : ℝ) * T := by positivity
  exact channelObservationProb_lt_one hr₀ hD hμ ht hd

/-- `slotObservationProb r₀ D μ T L i d ≤ exp (-μ * ((L - i + 1 : ℕ) * T))`. -/
theorem slotObservationProb_le_exp_neg {r₀ D μ T : ℝ} {L i : ℕ} {d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hd : 0 < d) :
    slotObservationProb r₀ D μ T L i d ≤ Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) := by
  rw [slotObservationProb_def]
  exact channelObservationProb_le_exp_neg hr₀ hD (by positivity) hd

/-- Exact radial-shell integral representation of `channelObservationProb` for `D, t, d > 0`. -/
theorem channelObservationProb_eq_integral {r₀ D μ t d : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hd : 0 < d) :
    channelObservationProb r₀ D μ t d =
      Real.exp (-μ * t) * ((1 / (2 * Real.sqrt π * d * Real.sqrt (D * t))) *
        ∫ r in (0 : ℝ)..r₀, r *
          (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t)))) := by
  rw [channelObservationProb_def, bracket_integral_identity hD ht hd]

/-- Spatial Gaussian tail envelope for `channelObservationProb r₀ D μ t d` with `1 / d` factor
when `0 < r₀ < d`. -/
theorem channelObservationProb_le_div_exp_sub_sq {r₀ D μ t d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (ht : 0 < t) (hd : r₀ < d) :
    channelObservationProb r₀ D μ t d ≤
      (r₀ ^ 2 / (4 * Real.sqrt π * d * Real.sqrt (D * t))) *
        Real.exp (-μ * t) * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by
  have hd_pos : 0 < d := hr₀.trans hd
  rw [channelObservationProb_eq_integral hD ht hd_pos]
  have hle_int :
      ∫ r in (0 : ℝ)..r₀, r *
          (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t))) ≤
        ∫ r in (0 : ℝ)..r₀, r * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by
    refine intervalIntegral.integral_mono_on hr₀.le
      ((by fun_prop : Continuous fun r : ℝ ↦ r *
        (Real.exp (-(d - r) ^ 2 / (4 * D * t)) -
          Real.exp (-(d + r) ^ 2 / (4 * D * t)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r : ℝ ↦
        r * Real.exp (-(d - r₀) ^ 2 / (4 * D * t))).intervalIntegrable _ _)
      fun r hr ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ hr.1
    have hsq : (d - r₀) ^ 2 ≤ (d - r) ^ 2 := by
      have h1 : 0 ≤ d - r₀ := sub_nonneg.2 hd.le
      have h2 : d - r₀ ≤ d - r := by linarith [hr.2]
      nlinarith
    have hexp : Real.exp (-(d - r) ^ 2 / (4 * D * t)) ≤
        Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by
      rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    linarith [Real.exp_pos (-(d + r) ^ 2 / (4 * D * t))]
  have hint_rhs :
      ∫ r in (0 : ℝ)..r₀, r * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) =
        (r₀ ^ 2 / 2) * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by
    rw [intervalIntegral.integral_mul_const]
    have h1 : ∫ r in (0 : ℝ)..r₀, r = r₀ ^ 2 / 2 := by simp
    rw [h1]
  have hbound := mul_le_mul_of_nonneg_left (hle_int.trans_eq hint_rhs)
    (mul_nonneg (Real.exp_pos (-μ * t)).le (by positivity :
      0 ≤ 1 / (2 * Real.sqrt π * d * Real.sqrt (D * t))))
  calc Real.exp (-μ * t) * ((1 / (2 * Real.sqrt π * d * Real.sqrt (D * t))) *
          ∫ r in (0 : ℝ)..r₀, r *
            (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t))))
      = (Real.exp (-μ * t) * (1 / (2 * Real.sqrt π * d * Real.sqrt (D * t)))) *
          ∫ r in (0 : ℝ)..r₀, r *
            (Real.exp (-(d - r) ^ 2 / (4 * D * t)) - Real.exp (-(d + r) ^ 2 / (4 * D * t))) := by
          ring
    _ ≤ (Real.exp (-μ * t) * (1 / (2 * Real.sqrt π * d * Real.sqrt (D * t)))) *
          ((r₀ ^ 2 / 2) * Real.exp (-(d - r₀) ^ 2 / (4 * D * t))) := hbound
    _ = (r₀ ^ 2 / (4 * Real.sqrt π * d * Real.sqrt (D * t))) *
          Real.exp (-μ * t) * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by ring

/-- Distance-uniform Gaussian spatial tail envelope for `channelObservationProb` when `0 < r₀ < d`:
`g(t, d) ≤ (r₀ / (4 * √π * √(D * t))) * exp(-μ * t) * exp(-(d - r₀)² / (4 * D * t))`. -/
theorem channelObservationProb_le_exp_sub_sq {r₀ D μ t d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (ht : 0 < t) (hd : r₀ < d) :
    channelObservationProb r₀ D μ t d ≤
      (r₀ / (4 * Real.sqrt π * Real.sqrt (D * t))) *
        Real.exp (-μ * t) * Real.exp (-(d - r₀) ^ 2 / (4 * D * t)) := by
  have h1 := channelObservationProb_le_div_exp_sub_sq (μ := μ) hr₀ hD ht hd
  have hd_pos : 0 < d := hr₀.trans hd
  have hdiv : r₀ ^ 2 / (4 * Real.sqrt π * d * Real.sqrt (D * t)) ≤
      r₀ / (4 * Real.sqrt π * Real.sqrt (D * t)) := by
    have hp : 0 < 4 * Real.sqrt π * Real.sqrt (D * t) := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    calc r₀ ^ 2 * (4 * Real.sqrt π * Real.sqrt (D * t))
        = (r₀ * r₀) * (4 * Real.sqrt π * Real.sqrt (D * t)) := by ring
      _ ≤ (r₀ * d) * (4 * Real.sqrt π * Real.sqrt (D * t)) := by
          gcongr
      _ = r₀ * (4 * Real.sqrt π * d * Real.sqrt (D * t)) := by ring
  refine h1.trans ?_
  gcongr

/-- Distance-uniform Gaussian spatial tail envelope for `slotObservationProb` when `0 < r₀ < d`. -/
theorem slotObservationProb_le_exp_sub_sq {r₀ D μ T : ℝ} {L i : ℕ} {d : ℝ}
    (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hd : r₀ < d) :
    slotObservationProb r₀ D μ T L i d ≤
      (r₀ / (4 * Real.sqrt π * Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T)))) *
        Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) *
        Real.exp (-(d - r₀) ^ 2 / (4 * D * (((L - i + 1 : ℕ) : ℝ) * T))) := by
  rw [slotObservationProb_def]
  exact channelObservationProb_le_exp_sub_sq hr₀ hD (by positivity) hd

/-! ### 3. Modulation constellation, Poisson reception law, and Table 1 witness -/

/-- Poisson probability distribution `Po(rate)` of the received molecule count `Y_L` at a fusion
center (`\eqref{signal}`, Eq. (10)) with total mean rate `rate = signal + interference + noise`. -/
def receivedMoleculeLaw (rate : NNReal) : Measure ℕ :=
  ProbabilityTheory.poissonMeasure rate

/-- Unfolding lemma for `receivedMoleculeLaw`. -/
theorem receivedMoleculeLaw_def (rate : NNReal) :
    receivedMoleculeLaw rate = ProbabilityTheory.poissonMeasure rate := by
  rfl

/-- `receivedMoleculeLaw rate` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureReceivedMoleculeLaw (rate : NNReal) :
    IsProbabilityMeasure (receivedMoleculeLaw rate) := by
  rw [receivedMoleculeLaw_def]
  infer_instance

/-- Real-valued Poisson PMF of `receivedMoleculeLaw rate` at molecule count `n : ℕ`. -/
@[simp]
theorem receivedMoleculeLaw_real_singleton (rate : NNReal) (n : ℕ) :
    (receivedMoleculeLaw rate).real {n} =
      Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [receivedMoleculeLaw_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- An `M`-ary molecular concentration-shift modulation constellation
`0 ≤ x 0 < x 1 < ... < x (M - 1)` with uniform prior `1 / M` (`M ≥ 2`). -/
@[ext]
structure ModulationConstellation (M : ℕ) where
  /-- Number of released molecules for each constellation index `j : Fin M`. -/
  levels : Fin M → ℝ
  /-- At least two symbols in the constellation. -/
  two_le : 2 ≤ M
  /-- Non-negative molecule release counts. -/
  nonneg : ∀ j : Fin M, 0 ≤ levels j
  /-- Strictly increasing release levels `x_1 < x_2 < ... < x_M`. -/
  strictMono : StrictMono levels

/-- Binary ON/OFF keying constellation `{0, ξ}` (`M = 2`, `0 < ξ`), used in Lemma 3 and Table 1. -/
def onOffConstellation {ξ : ℝ} (hξ : 0 < ξ) : ModulationConstellation 2 where
  levels := ![0, ξ]
  two_le := le_rfl
  nonneg j := by fin_cases j <;> simp [hξ.le]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Table 1 binary constellation `{0, 60}` from Section VI (`M = 2`). -/
def table1Constellation : ModulationConstellation 2 :=
  onOffConstellation (by norm_num : (0 : ℝ) < 60)

@[simp]
theorem onOffConstellation_levels_zero {ξ : ℝ} (hξ : 0 < ξ) :
    (onOffConstellation hξ).levels 0 = 0 := by
  rfl

@[simp]
theorem onOffConstellation_levels_one {ξ : ℝ} (hξ : 0 < ξ) :
    (onOffConstellation hξ).levels 1 = ξ := by
  rfl

@[simp]
theorem table1Constellation_levels_zero : table1Constellation.levels 0 = 0 := by
  rfl

@[simp]
theorem table1Constellation_levels_one : table1Constellation.levels 1 = 60 := by
  rfl

/-- Non-vacuity witness verifying all spatial and channel conditions on the paper's Table 1
parameters (`r₀ = 5`, `D = 40`, `μ = 0.1`, `σ = 20`, `T = 0.5`, `L = 5`, `‖y₀‖ = 10`). -/
theorem table1_parameters_consistent :
    0 < channelObservationProb 5 40 0.1 0.5 10 ∧
      channelObservationProb 5 40 0.1 0.5 10 < 1 ∧
      ∫ y : Point3, tcpOffspringPdf 20 y = 1 :=
  ⟨channelObservationProb_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    channelObservationProb_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    integral_tcpOffspringPdf (by norm_num)⟩

end Papers.arxiv_2208_14213
