module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Henrique Inacio de Souza, Jose Carlos
   Marinello, Abolfazl Amiri, Taufik Abrao, "QoS-Aware User Scheduling in Crowded XL-MIMO
   Systems Under Non-Stationary Multi-State LoS/NLoS Channels", arXiv:2205.06861 (v1),
   https://arxiv.org/abs/2205.06861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# XL-MIMO Multi-State Channel Model, Signal Model, and Zero-Forcing Precoding

Formalizes Section II (System Model) and the uniform cell radial distribution
(Section V, eq. (33)) of `arXiv:2205.06861v1`:

1. **Uniform Linear Array (ULA) Geometry** (Figure 1):
   - `ulaElementCoord`, `ulaAperture`, and Euclidean user-to-antenna distance
     `userAntennaDistance`.
2. **Non-Stationary Multi-State LoS/NLoS Channel Model** (Subsection II-A, Definition 1,
   eqs. (1)–(7), plus radial user distance density `radialDistancePdf` in eq. (33)):
   - Spherical-wave LoS channel vector `losChannelVec`, per-antenna NLoS path loss `nlosPathLoss`,
     diagonal covariance matrix `nlosCovariance`, circularly symmetric complex Gaussian NLoS
     channel law `nlosChannelLaw`, Bernoulli(`ρ`) channel state distribution
     `bernoulliStateLaw` (`ProbabilityTheory.bernoulliMeasure`), and multi-state channel vector
     `multiStateChannelVec`.
3. **Downlink Signal Model and Zero-Forcing (ZF) Precoding** (Subsection II-B, eqs. (8)–(13)):
   - Transmitted signal `transmittedSignal`, received signal `receivedSignal`, scheduled channel
     matrix `scheduledChannelMatrix`, Gram matrix `gramMatrix` (positive definite for
     full-column-rank channels), unit-norm ZF precoding vectors `zfPrecodingVec`, complete
     inter-user interference (IUI) cancellation, ZF SINR derivation `sinr_zfPrecodingVec_eq`,
     and Shannon achievable rate `zfRate`.

## Main declarations

- `ulaElementCoord`, `ulaAperture`, `userAntennaDistance`, `userAntennaDistance_sq`,
  `userAntennaDistance_pos`.
- `losChannelEntry`, `losChannelVec`, `losChannelEntry_norm_sq`, `nlosPathLoss`,
  `nlosCovariance`, `nlosCovariance_posDef`, `nlosChannelLaw`, `integral_id_nlosChannelLaw`,
  `nlosChannelLaw_real_cov_posDef`, `bernoulliStateLaw`, `bernoulliStateLaw_real_singleton_true`,
  `bernoulliStateLaw_real_singleton_false`, `bernoulliStateLaw_real_univ`,
  `multiStateChannelVec`, `multiStateChannelVec_true`, `multiStateChannelVec_false`,
  `radialDistancePdf`, `radialDistancePdf_nonneg`, `intervalIntegral_radialDistancePdf`,
  `integral_radialDistancePdf`.
- `transmittedSignal`, `receivedSignal`, `receivedSignal_zfPrecodingVec`,
  `scheduledChannelMatrix`, `gramMatrix`, `gramMatrix_posDef`, `gramMatrix_inv_posDef`,
  `gramMatrix_inv_diag_pos`, `zfPrecodingVec`, `zfPrecodingVec_norm_sq`,
  `zfPrecodingVec_inner_eq_zero`, `zfPrecodingVec_inner_self_norm_sq`, `sinr`, `zfSinr`,
  `sinr_zfPrecodingVec_eq`, `zfRate`.

## Source correspondence

Anchored to Section II (System Model) and Section V of `arXiv:2205.06861v1`:
- Figure 1: `ulaElementCoord`, `ulaAperture`, `userAntennaDistance`.
- eqs. (1)–(2): `losChannelEntry`, `losChannelVec`.
- eqs. (3)–(5): `nlosPathLoss`, `nlosCovariance`, `nlosChannelLaw`.
- Definition 1, eqs. (6)–(7): `bernoulliStateLaw`, `multiStateChannelVec`.
- Section V, eq. (33): `radialDistancePdf`, `integral_radialDistancePdf`.
- eqs. (8)–(10): `transmittedSignal`, `receivedSignal`, `sinr`.
- eqs. (11)–(12): `zfPrecodingVec`, `zfPrecodingVec_norm_sq`, `zfPrecodingVec_inner_eq_zero`,
  `receivedSignal_zfPrecodingVec`, `sinr_zfPrecodingVec_eq`, `zfSinr`.
- eq. (13): `zfRate`.
-/

public section

namespace Papers.arxiv_2205_06861

open scoped BigOperators Matrix unitInterval _root_.ComplexOrder

/-! ### Uniform Linear Array (ULA) Geometry -/

section ArrayGeometry

/-- Coordinate along the vertical ULA axis of antenna element `m : Fin M` with element spacing
`d`, centered at the array boresight origin. -/
@[nolint defsWithUnderscore]
noncomputable def ulaElementCoord (M : ℕ) (d : ℝ) (m : Fin M) : ℝ :=
  ((m : ℝ) - ((M : ℝ) - 1) / 2) * d

lemma ulaElementCoord_def (M : ℕ) (d : ℝ) (m : Fin M) :
    ulaElementCoord M d m = ((m : ℝ) - ((M : ℝ) - 1) / 2) * d := by
  unfold ulaElementCoord; rfl

/-- Physical aperture `D = (M - 1) * d` of an `M`-element uniform linear array with spacing `d`. -/
@[nolint defsWithUnderscore]
noncomputable def ulaAperture (M : ℕ) (d : ℝ) : ℝ :=
  ((M : ℝ) - 1) * d

lemma ulaAperture_def (M : ℕ) (d : ℝ) :
    ulaAperture M d = ((M : ℝ) - 1) * d := by
  unfold ulaAperture; rfl

/-- Endpoint span of a nonempty uniform linear array equals `ulaAperture M d`. -/
theorem ulaElementCoord_span {M : ℕ} (hM : 0 < M) (d : ℝ) :
    ulaElementCoord M d ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ -
      ulaElementCoord M d ⟨0, hM⟩ = ulaAperture M d := by
  simp only [ulaElementCoord_def, ulaAperture_def, Nat.cast_zero, zero_sub]
  rw [Nat.cast_sub (Nat.one_le_of_lt hM), Nat.cast_one]
  ring

/-- Euclidean distance `r_{k,m}` between antenna element `m` and a user at boresight distance `r`
and angle `θ` (Figure 1). -/
@[nolint defsWithUnderscore]
noncomputable def userAntennaDistance (M : ℕ) (d r θ : ℝ) (m : Fin M) : ℝ :=
  Real.sqrt (r ^ 2 + ulaElementCoord M d m ^ 2 - 2 * r * ulaElementCoord M d m * Real.sin θ)

lemma userAntennaDistance_def (M : ℕ) (d r θ : ℝ) (m : Fin M) :
    userAntennaDistance M d r θ m =
      Real.sqrt (r ^ 2 + ulaElementCoord M d m ^ 2 -
        2 * r * ulaElementCoord M d m * Real.sin θ) := by
  unfold userAntennaDistance; rfl

/-- `userAntennaDistance` is always nonnegative. -/
theorem userAntennaDistance_nonneg (M : ℕ) (d r θ : ℝ) (m : Fin M) :
    0 ≤ userAntennaDistance M d r θ m := by
  rw [userAntennaDistance_def]
  exact Real.sqrt_nonneg _

/-- Cartesian decomposition of `userAntennaDistance ^ 2` for user position
`(r * cos θ, r * sin θ)` and antenna position `(0, y_m)`. -/
theorem userAntennaDistance_sq (M : ℕ) (d r θ : ℝ) (m : Fin M) :
    userAntennaDistance M d r θ m ^ 2 =
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ - ulaElementCoord M d m) ^ 2 := by
  have hnn : 0 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ - ulaElementCoord M d m) ^ 2 := by
    positivity
  have hid : r ^ 2 + ulaElementCoord M d m ^ 2 - 2 * r * ulaElementCoord M d m * Real.sin θ =
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ - ulaElementCoord M d m) ^ 2 := by
    have htrig : r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = r ^ 2 := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ - ulaElementCoord M d m) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + ulaElementCoord M d m ^ 2 -
        2 * r * ulaElementCoord M d m * Real.sin θ by ring]
  rw [userAntennaDistance_def, hid, Real.sq_sqrt hnn]

/-- `userAntennaDistance` is strictly positive whenever the user does not coincide with
antenna `m`. -/
theorem userAntennaDistance_pos {M : ℕ} {d r θ : ℝ} {m : Fin M}
    (hne : r * Real.cos θ ≠ 0 ∨ r * Real.sin θ ≠ ulaElementCoord M d m) :
    0 < userAntennaDistance M d r θ m := by
  have hsq : 0 < userAntennaDistance M d r θ m ^ 2 := by
    rw [userAntennaDistance_sq]
    rcases hne with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  rcases lt_trichotomy (userAntennaDistance M d r θ m) 0 with hlt | heq | hgt
  · exact absurd hlt (not_lt.mpr (userAntennaDistance_nonneg M d r θ m))
  · rw [heq] at hsq
    norm_num at hsq
  · exact hgt

end ArrayGeometry

/-! ### Non-Stationary Multi-State LoS/NLoS Channel Model -/

section ChannelModel

/-- Spherical-wave LoS channel coefficient between an antenna at distance `r_km` and a user,
with reference path-loss `β₀`, path-loss exponent `γ`, and wavelength `lam` (eq. (1)). -/
@[nolint defsWithUnderscore]
noncomputable def losChannelEntry (β₀ γ lam r_km : ℝ) : ℂ :=
  (Real.sqrt (β₀ / r_km ^ γ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * r_km : ℝ) : ℂ))

lemma losChannelEntry_def (β₀ γ lam r_km : ℝ) :
    losChannelEntry β₀ γ lam r_km =
      (Real.sqrt (β₀ / r_km ^ γ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / lam * r_km : ℝ) : ℂ)) := by
  unfold losChannelEntry; rfl

/-- Squared modulus of `losChannelEntry` equals `β₀ / r_km ^ γ` for `0 ≤ β₀` and `0 < r_km`. -/
theorem losChannelEntry_norm_sq {β₀ γ lam r_km : ℝ} (hβ : 0 ≤ β₀) (hr : 0 < r_km) :
    ‖losChannelEntry β₀ γ lam r_km‖ ^ 2 = β₀ / r_km ^ γ := by
  rw [losChannelEntry_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp_arg : -Complex.I * ((2 * Real.pi / lam * r_km : ℝ) : ℂ) =
      ((-(2 * Real.pi / lam * r_km) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.sq_sqrt (div_nonneg hβ (Real.rpow_nonneg hr.le γ))

/-- Spherical-wave LoS channel vector `a_k^{LoS} ∈ ℂ^M` (eq. (2)). -/
@[nolint defsWithUnderscore]
noncomputable def losChannelVec (M : ℕ) (d β₀ γ lam r θ : ℝ) (m : Fin M) : ℂ :=
  losChannelEntry β₀ γ lam (userAntennaDistance M d r θ m)

lemma losChannelVec_def (M : ℕ) (d β₀ γ lam r θ : ℝ) :
    losChannelVec M d β₀ γ lam r θ =
      fun m ↦ losChannelEntry β₀ γ lam (userAntennaDistance M d r θ m) := by
  unfold losChannelVec; rfl

/-- NLoS per-antenna path-loss coefficient `β_m(r_k, θ_k) = β₀^{NLoS} / r_{k,m}^{γ^{NLoS}}`. -/
@[nolint defsWithUnderscore]
noncomputable def nlosPathLoss (β₀ γ r_km : ℝ) : ℝ :=
  β₀ / r_km ^ γ

lemma nlosPathLoss_def (β₀ γ r_km : ℝ) :
    nlosPathLoss β₀ γ r_km = β₀ / r_km ^ γ := by
  unfold nlosPathLoss; rfl

/-- Diagonal spatial covariance matrix `Σ` of the NLoS channel vector (eq. (5)). -/
@[nolint defsWithUnderscore]
noncomputable def nlosCovariance (M : ℕ) (d β₀ γ r θ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun m ↦ (nlosPathLoss β₀ γ (userAntennaDistance M d r θ m) : ℂ)

lemma nlosCovariance_def (M : ℕ) (d β₀ γ r θ : ℝ) :
    nlosCovariance M d β₀ γ r θ =
      Matrix.diagonal fun m ↦ (nlosPathLoss β₀ γ (userAntennaDistance M d r θ m) : ℂ) := by
  unfold nlosCovariance; rfl

/-- `nlosCovariance` is Hermitian positive definite when `0 < β₀` and all user-antenna
distances are strictly positive. -/
theorem nlosCovariance_posDef {M : ℕ} {d β₀ γ r θ : ℝ} (hβ : 0 < β₀)
    (hr : ∀ m : Fin M, 0 < userAntennaDistance M d r θ m) :
    (nlosCovariance M d β₀ γ r θ).PosDef := by
  rw [nlosCovariance_def]
  refine Matrix.PosDef.diagonal fun m ↦ ?_
  rw [nlosPathLoss_def]
  exact Complex.lt_def.mpr ⟨div_pos hβ (Real.rpow_pos_of_pos (hr m) γ), rfl⟩

/-- Circularly symmetric complex Gaussian NLoS channel distribution
`a_k^{NLoS} ~ CN(0_M, Σ)` (eq. (4)). -/
@[nolint defsWithUnderscore]
noncomputable def nlosChannelLaw (M : ℕ) (d β₀ γ r θ : ℝ) : MeasureTheory.Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (nlosCovariance M d β₀ γ r θ)

lemma nlosChannelLaw_def (M : ℕ) (d β₀ γ r θ : ℝ) :
    nlosChannelLaw M d β₀ γ r θ =
      TauCeti.Probability.properComplexGaussianMeasure 0 (nlosCovariance M d β₀ γ r θ) := by
  unfold nlosChannelLaw; rfl

/-- `nlosChannelLaw` is a probability measure on `Fin M → ℂ`. -/
theorem isProbabilityMeasure_nlosChannelLaw (M : ℕ) (d β₀ γ r θ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (nlosChannelLaw M d β₀ γ r θ) := by
  rw [nlosChannelLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure _ _

/-- `nlosChannelLaw` is a Gaussian measure on `Fin M → ℂ`. -/
theorem isGaussian_nlosChannelLaw (M : ℕ) (d β₀ γ r θ : ℝ) :
    ProbabilityTheory.IsGaussian (nlosChannelLaw M d β₀ γ r θ) := by
  rw [nlosChannelLaw_def]
  exact TauCeti.Probability.isGaussian_properComplexGaussianMeasure _ _

/-- The NLoS channel vector has zero mean (`∫ z, z ∂nlosChannelLaw = 0`). -/
theorem integral_id_nlosChannelLaw (M : ℕ) (d β₀ γ r θ : ℝ) :
    ∫ z, z ∂nlosChannelLaw M d β₀ γ r θ = 0 := by
  rw [nlosChannelLaw_def]
  exact TauCeti.Probability.integral_id_properComplexGaussianMeasure _ _

/-- Under `0 < β₀` and positive user-antenna distances, the real covariance matrix of
`nlosChannelLaw` is strictly positive definite. -/
theorem nlosChannelLaw_real_cov_posDef {M : ℕ} {d β₀ γ r θ : ℝ} (hβ : 0 < β₀)
    (hr : ∀ m : Fin M, 0 < userAntennaDistance M d r θ m) :
    (TauCeti.Probability.complexGaussianRealCovariance (nlosCovariance M d β₀ γ r θ)).PosDef :=
  (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff _).mpr (nlosCovariance_posDef hβ hr)

/-- Bernoulli(`ρ`) probability distribution for the binary channel state indicator `x ∈ {0, 1}`
(encoded as `Bool`, with `true` denoting LoS and `false` denoting NLoS; Definition 1), defined via
Mathlib's `ProbabilityTheory.bernoulliMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliStateLaw (ρ : I) : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ρ

lemma bernoulliStateLaw_def (ρ : I) :
    bernoulliStateLaw ρ = ProbabilityTheory.bernoulliMeasure true false ρ := by
  unfold bernoulliStateLaw; rfl

/-- LoS state probability `(bernoulliStateLaw ρ).real {true} = ρ`. -/
@[simp]
theorem bernoulliStateLaw_real_singleton_true (ρ : I) :
    (bernoulliStateLaw ρ).real {true} = (ρ : ℝ) := by
  rw [bernoulliStateLaw_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ρ
    (measurableSet_singleton true) (Set.mem_singleton true) (by simp)

/-- NLoS state probability `(bernoulliStateLaw ρ).real {false} = 1 - ρ`. -/
@[simp]
theorem bernoulliStateLaw_real_singleton_false (ρ : I) :
    (bernoulliStateLaw ρ).real {false} = 1 - (ρ : ℝ) := by
  rw [bernoulliStateLaw_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ρ
    (measurableSet_singleton false) (by simp) (Set.mem_singleton false)

/-- Total probability mass `(bernoulliStateLaw ρ).real Set.univ = 1`. -/
theorem bernoulliStateLaw_real_univ (ρ : I) :
    (bernoulliStateLaw ρ).real Set.univ = 1 := by
  rw [bernoulliStateLaw_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_mem ρ
    MeasurableSet.univ (Set.mem_univ true) (Set.mem_univ false)

/-- Multi-state channel vector `a_k = x_k a_k^{LoS} + (1 - x_k) a_k^{NLoS}` (Definition 1,
eq. (6)). -/
@[nolint defsWithUnderscore]
def multiStateChannelVec {M : ℕ} (x : Bool) (aLoS aNLoS : Fin M → ℂ) (m : Fin M) : ℂ :=
  (if x then (1 : ℂ) else 0) * aLoS m + (1 - (if x then (1 : ℂ) else 0)) * aNLoS m

lemma multiStateChannelVec_def {M : ℕ} (x : Bool) (aLoS aNLoS : Fin M → ℂ) (m : Fin M) :
    multiStateChannelVec x aLoS aNLoS m =
      (if x then (1 : ℂ) else 0) * aLoS m + (1 - (if x then (1 : ℂ) else 0)) * aNLoS m := by
  unfold multiStateChannelVec; rfl

/-- When the channel state indicator is LoS (`true`), `multiStateChannelVec` reduces to `aLoS`. -/
@[simp, grind =]
theorem multiStateChannelVec_true {M : ℕ} (aLoS aNLoS : Fin M → ℂ) :
    multiStateChannelVec true aLoS aNLoS = aLoS := by
  ext m
  simp [multiStateChannelVec_def]

/-- When the channel state indicator is NLoS (`false`), `multiStateChannelVec` reduces to
`aNLoS`. -/
@[simp, grind =]
theorem multiStateChannelVec_false {M : ℕ} (aLoS aNLoS : Fin M → ℂ) :
    multiStateChannelVec false aLoS aNLoS = aNLoS := by
  ext m
  simp [multiStateChannelVec_def]

/-- Radial distance probability density function `f_{r_k}(r) = 2r / (rMax^2 - rMin^2)` on
`[rMin, rMax]` and `0` elsewhere (Section V, eq. (33)). -/
@[nolint defsWithUnderscore]
noncomputable def radialDistancePdf (rMin rMax r : ℝ) : ℝ :=
  if rMin ≤ r ∧ r ≤ rMax then 2 * r / (rMax ^ 2 - rMin ^ 2) else 0

lemma radialDistancePdf_def (rMin rMax r : ℝ) :
    radialDistancePdf rMin rMax r =
      if rMin ≤ r ∧ r ≤ rMax then 2 * r / (rMax ^ 2 - rMin ^ 2) else 0 := by
  unfold radialDistancePdf; rfl

/-- `radialDistancePdf` is nonnegative for `0 ≤ rMin < rMax`. -/
theorem radialDistancePdf_nonneg {rMin rMax : ℝ} (h0 : 0 ≤ rMin) (hlt : rMin < rMax) (r : ℝ) :
    0 ≤ radialDistancePdf rMin rMax r := by
  rw [radialDistancePdf_def]
  split_ifs with hr
  · exact div_nonneg (by linarith [hr.1]) (sub_pos.mpr (sq_lt_sq' (by linarith) hlt)).le
  · exact le_rfl

/-- Integrating `radialDistancePdf` over `[rMin, rMax]` yields `1`. -/
theorem intervalIntegral_radialDistancePdf {rMin rMax : ℝ} (h0 : 0 ≤ rMin) (hlt : rMin < rMax) :
    ∫ r in rMin..rMax, radialDistancePdf rMin rMax r = 1 := by
  have hden : rMax ^ 2 - rMin ^ 2 ≠ 0 :=
    (sub_pos.mpr (sq_lt_sq' (by linarith) hlt)).ne'
  have hcongr : ∫ r in rMin..rMax, radialDistancePdf rMin rMax r =
      ∫ r in rMin..rMax, 2 * r / (rMax ^ 2 - rMin ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hlt.le] at hr
    rw [radialDistancePdf_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
  rw [hcongr]
  have hderiv : ∀ r ∈ Set.uIcc rMin rMax,
      HasDerivAt (fun x ↦ x ^ 2 / (rMax ^ 2 - rMin ^ 2)) (2 * r / (rMax ^ 2 - rMin ^ 2)) r := by
    intro r _
    simpa [two_mul] using ((hasDerivAt_pow 2 r).div_const (rMax ^ 2 - rMin ^ 2))
  have hint : IntervalIntegrable (fun r ↦ 2 * r / (rMax ^ 2 - rMin ^ 2))
      MeasureTheory.volume rMin rMax :=
    ((continuous_const.mul continuous_id).div_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, div_self hden]

/-- Integrating `radialDistancePdf` over all of `ℝ` yields `1`. -/
theorem integral_radialDistancePdf {rMin rMax : ℝ} (h0 : 0 ≤ rMin) (hlt : rMin < rMax) :
    ∫ r : ℝ, radialDistancePdf rMin rMax r = 1 := by
  have hind : radialDistancePdf rMin rMax =
      Set.indicator (Set.Icc rMin rMax) (fun r ↦ 2 * r / (rMax ^ 2 - rMin ^ 2)) := by
    ext r
    simp [radialDistancePdf_def, Set.indicator_apply]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
  calc ∫ r in rMin..rMax, 2 * r / (rMax ^ 2 - rMin ^ 2)
      = ∫ r in rMin..rMax, radialDistancePdf rMin rMax r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hlt.le] at hr
        rw [radialDistancePdf_def]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hr h).symm
    _ = 1 := intervalIntegral_radialDistancePdf h0 hlt

end ChannelModel

/-! ### Signal Model, Gram Matrix, and Zero-Forcing Precoding -/

section SignalAndZF

variable {M : ℕ} {κ : Type*}

/-- Scheduled user channel matrix `A ∈ ℂ^{M × |κ|}` whose columns are the scheduled users'
channel vectors `a k`. -/
@[nolint defsWithUnderscore]
def scheduledChannelMatrix (a : κ → Fin M → ℂ) : Matrix (Fin M) κ ℂ :=
  Matrix.of fun m k ↦ a k m

lemma scheduledChannelMatrix_def (a : κ → Fin M → ℂ) :
    scheduledChannelMatrix a = Matrix.of fun m k ↦ a k m := by
  unfold scheduledChannelMatrix; rfl

@[simp, grind =]
lemma scheduledChannelMatrix_apply (a : κ → Fin M → ℂ) (m : Fin M) (k : κ) :
    scheduledChannelMatrix a m k = a k m := by
  unfold scheduledChannelMatrix; rfl

/-- Channel Gram matrix `Aᴴ * A ∈ ℂ^{|κ| × |κ|}`. -/
@[nolint defsWithUnderscore]
def gramMatrix (A : Matrix (Fin M) κ ℂ) : Matrix κ κ ℂ :=
  Aᴴ * A

lemma gramMatrix_def (A : Matrix (Fin M) κ ℂ) :
    gramMatrix A = Aᴴ * A := by
  unfold gramMatrix; rfl

/-- When `A` has full column rank (`Function.Injective A.mulVec`), the Gram matrix `Aᴴ * A` is
Hermitian positive definite. -/
theorem gramMatrix_posDef [Fintype κ] {A : Matrix (Fin M) κ ℂ} (hA : Function.Injective A.mulVec) :
    (gramMatrix A).PosDef := by
  rw [gramMatrix_def]
  exact Matrix.PosDef.conjTranspose_mul_self A hA

/-- When `A` has full column rank, `(Aᴴ * A)⁻¹` is Hermitian positive definite. -/
theorem gramMatrix_inv_posDef [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) :
    (gramMatrix A)⁻¹.PosDef :=
  (gramMatrix_posDef hA).inv

/-- Each diagonal entry of `(Aᴴ * A)⁻¹` has strictly positive real part and zero imaginary part
when `A` has full column rank. -/
theorem gramMatrix_inv_diag_pos [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    0 < ((gramMatrix A)⁻¹ k k).re ∧ ((gramMatrix A)⁻¹ k k).im = 0 := by
  have hpos := Complex.lt_def.mp ((gramMatrix_inv_posDef hA).diag_pos (i := k))
  exact ⟨hpos.1, hpos.2.symm⟩

/-- Zero-forcing (ZF) downlink precoding vector `f_k^{ZF}` (eq. (11)),
normalized so that `‖f_k^{ZF}‖₂² = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def zfPrecodingVec [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ)
    (k : κ) (m : Fin M) : ℂ :=
  (A * (gramMatrix A)⁻¹) m k / (Real.sqrt (((gramMatrix A)⁻¹ k k).re) : ℂ)

lemma zfPrecodingVec_def [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ) (k : κ) (m : Fin M) :
    zfPrecodingVec A k m =
      (A * (gramMatrix A)⁻¹) m k / (Real.sqrt (((gramMatrix A)⁻¹ k k).re) : ℂ) := by
  unfold zfPrecodingVec; rfl

private lemma conjTranspose_mul_rightInv_eq_one [Fintype κ] [DecidableEq κ]
    {A : Matrix (Fin M) κ ℂ} (hA : Function.Injective A.mulVec) :
    Aᴴ * (A * (gramMatrix A)⁻¹) = 1 := by
  rw [← Matrix.mul_assoc, ← gramMatrix_def]
  exact Matrix.mul_nonsing_inv (gramMatrix A)
    ((Matrix.isUnit_iff_isUnit_det (gramMatrix A)).mp (gramMatrix_posDef hA).isUnit)

private lemma zfPrecodingVec_inner_raw [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (i j : κ) :
    star (fun m ↦ A m i) ⬝ᵥ zfPrecodingVec A j =
      (if i = j then (1 : ℂ) else 0) / (Real.sqrt (((gramMatrix A)⁻¹ j j).re) : ℂ) := by
  have h1 : (Aᴴ * (A * (gramMatrix A)⁻¹)) i j = if i = j then (1 : ℂ) else 0 := by
    rw [conjTranspose_mul_rightInv_eq_one hA, Matrix.one_apply]
  have hdot : star (fun m ↦ A m i) ⬝ᵥ (fun m ↦ (A * (gramMatrix A)⁻¹) m j) =
      (Aᴴ * (A * (gramMatrix A)⁻¹)) i j := by
    simp [Matrix.mul_apply, dotProduct]
  calc star (fun m ↦ A m i) ⬝ᵥ zfPrecodingVec A j
      = (star (fun m ↦ A m i) ⬝ᵥ (fun m ↦ (A * (gramMatrix A)⁻¹) m j)) /
          (Real.sqrt (((gramMatrix A)⁻¹ j j).re) : ℂ) := by
        simp only [zfPrecodingVec_def, dotProduct, Pi.star_apply, mul_div_assoc', Finset.sum_div]
    _ = (if i = j then (1 : ℂ) else 0) / (Real.sqrt (((gramMatrix A)⁻¹ j j).re) : ℂ) := by
        rw [hdot, h1]

/-- Complete inter-user interference (IUI) cancellation: `a_i^H f_j^{ZF} = 0` for all distinct
scheduled users `i ≠ j`. -/
theorem zfPrecodingVec_inner_eq_zero [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) {i j : κ} (hij : i ≠ j) :
    star (fun m ↦ A m i) ⬝ᵥ zfPrecodingVec A j = 0 := by
  rw [zfPrecodingVec_inner_raw hA i j, ite_eq_right (fun h ↦ absurd h hij), zero_div]

/-- Effective desired-signal channel gain `|a_k^H f_k^{ZF}|² = ([(Aᴴ A)⁻¹]_{k,k})⁻¹` under ZF
precoding. -/
theorem zfPrecodingVec_inner_self_norm_sq [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    ‖star (fun m ↦ A m k) ⬝ᵥ zfPrecodingVec A k‖ ^ 2 = (((gramMatrix A)⁻¹ k k).re)⁻¹ := by
  have hpos : 0 < ((gramMatrix A)⁻¹ k k).re := (gramMatrix_inv_diag_pos hA k).1
  rw [zfPrecodingVec_inner_raw hA k k]
  simp only [↓reduceIte, one_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]

/-- Unit-norm normalization of the ZF precoding vector: `‖f_k^{ZF}‖₂² = 1`. -/
theorem zfPrecodingVec_norm_sq [Fintype κ] [DecidableEq κ] {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    (star (zfPrecodingVec A k) ⬝ᵥ zfPrecodingVec A k).re = 1 := by
  have hpos : 0 < ((gramMatrix A)⁻¹ k k).re := (gramMatrix_inv_diag_pos hA k).1
  have hherm : ((gramMatrix A)⁻¹)ᴴ = (gramMatrix A)⁻¹ :=
    (gramMatrix_inv_posDef hA).isHermitian
  have hmat : (A * (gramMatrix A)⁻¹)ᴴ * (A * (gramMatrix A)⁻¹) = (gramMatrix A)⁻¹ := by
    calc (A * (gramMatrix A)⁻¹)ᴴ * (A * (gramMatrix A)⁻¹)
        = (gramMatrix A)⁻¹ᴴ * Aᴴ * (A * (gramMatrix A)⁻¹) := by
          rw [Matrix.conjTranspose_mul]
      _ = (gramMatrix A)⁻¹ * (gramMatrix A * (gramMatrix A)⁻¹) := by
          rw [hherm, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, ← gramMatrix_def]
      _ = (gramMatrix A)⁻¹ := by
          rw [Matrix.mul_nonsing_inv (gramMatrix A)
            ((Matrix.isUnit_iff_isUnit_det (gramMatrix A)).mp (gramMatrix_posDef hA).isUnit),
            Matrix.mul_one]
  have hdot : star (fun m ↦ (A * (gramMatrix A)⁻¹) m k) ⬝ᵥ
      (fun m ↦ (A * (gramMatrix A)⁻¹) m k) = (gramMatrix A)⁻¹ k k := by
    have hentry := congrFun (congrFun hmat k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mul_comm] using hentry
  let c : ℝ := Real.sqrt (((gramMatrix A)⁻¹ k k).re)
  have hscale : star (zfPrecodingVec A k) ⬝ᵥ zfPrecodingVec A k =
      ((gramMatrix A)⁻¹ k k) / ((c * c : ℝ) : ℂ) := by
    have hmul_c : ((c : ℂ) * (c : ℂ)) = ((c * c : ℝ) : ℂ) := by push_cast; rfl
    calc star (zfPrecodingVec A k) ⬝ᵥ zfPrecodingVec A k
        = ∑ m : Fin M, (star ((A * (gramMatrix A)⁻¹) m k) * (A * (gramMatrix A)⁻¹) m k) /
            ((c : ℂ) * (c : ℂ)) := by
          simp only [zfPrecodingVec_def, dotProduct, Pi.star_apply, star_div₀, Complex.star_def,
            Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [div_mul_div_comm]
      _ = (star (fun m ↦ (A * (gramMatrix A)⁻¹) m k) ⬝ᵥ
            (fun m ↦ (A * (gramMatrix A)⁻¹) m k)) / ((c * c : ℝ) : ℂ) := by
          rw [← Finset.sum_div, hmul_c]
          rfl
      _ = ((gramMatrix A)⁻¹ k k) / ((c * c : ℝ) : ℂ) := by rw [hdot]
  have hcc : c * c = ((gramMatrix A)⁻¹ k k).re := Real.mul_self_sqrt hpos.le
  rw [hscale, Complex.div_ofReal_re, hcc]
  exact div_self hpos.ne'

/-- General downlink `SINR_k` for arbitrary precoding vectors `f`, allocated powers `p`, noise
variance `σSq`, and scheduled user set `s` (eq. (10)). -/
@[nolint defsWithUnderscore]
noncomputable def sinr [DecidableEq κ] (a f : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) (k : κ) : ℝ :=
  (p k * ‖star (a k) ⬝ᵥ f k‖ ^ 2) /
    ((∑ i ∈ s.erase k, p i * ‖star (a k) ⬝ᵥ f i‖ ^ 2) + σSq)

lemma sinr_def [DecidableEq κ] (a f : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) (k : κ) :
    sinr a f p σSq s k =
      (p k * ‖star (a k) ⬝ᵥ f k‖ ^ 2) /
        ((∑ i ∈ s.erase k, p i * ‖star (a k) ⬝ᵥ f i‖ ^ 2) + σSq) := by
  unfold sinr; rfl

/-- Zero-forcing SINR `SINR_k^{ZF} = p_k / (σ_w² [(Aᴴ A)⁻¹]_{k,k})` (eq. (12)). -/
@[nolint defsWithUnderscore]
noncomputable def zfSinr [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ) (p : κ → ℝ)
    (σSq : ℝ) (k : κ) : ℝ :=
  p k / (σSq * ((gramMatrix A)⁻¹ k k).re)

lemma zfSinr_def [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ) (p : κ → ℝ)
    (σSq : ℝ) (k : κ) :
    zfSinr A p σSq k = p k / (σSq * ((gramMatrix A)⁻¹ k k).re) := by
  unfold zfSinr; rfl

/-- Substituting the zero-forcing precoder `zfPrecodingVec` into the general downlink SINR
expression (eq. (10)) yields `zfSinr` (eq. (12)). -/
theorem sinr_zfPrecodingVec_eq [Fintype κ] [DecidableEq κ] {a : κ → Fin M → ℂ}
    (hA : Function.Injective (scheduledChannelMatrix a).mulVec)
    (p : κ → ℝ) (σSq : ℝ) (s : Finset κ) (k : κ) :
    sinr a (zfPrecodingVec (scheduledChannelMatrix a)) p σSq s k =
      zfSinr (scheduledChannelMatrix a) p σSq k := by
  have hinterf : ∑ i ∈ s.erase k, p i * ‖star (a k) ⬝ᵥ
      zfPrecodingVec (scheduledChannelMatrix a) i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    have hzero := zfPrecodingVec_inner_eq_zero hA hik
    have hcol : (fun m ↦ scheduledChannelMatrix a m k) = a k := by
      ext m; exact scheduledChannelMatrix_apply a m k
    rw [hcol] at hzero
    simp [hzero]
  have hself : ‖star (a k) ⬝ᵥ zfPrecodingVec (scheduledChannelMatrix a) k‖ ^ 2 =
      (((gramMatrix (scheduledChannelMatrix a))⁻¹ k k).re)⁻¹ := by
    have hcol : (fun m ↦ scheduledChannelMatrix a m k) = a k := by
      ext m; exact scheduledChannelMatrix_apply a m k
    simpa [hcol] using zfPrecodingVec_inner_self_norm_sq hA k
  rw [sinr_def, hinterf, zero_add, hself, zfSinr_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Downlink achievable rate `R_k^{ZF} = log₂(1 + SINR_k^{ZF})` under zero-forcing precoding
(eq. (13)). -/
@[nolint defsWithUnderscore]
noncomputable def zfRate [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ) (p : κ → ℝ)
    (σSq : ℝ) (k : κ) : ℝ :=
  Real.logb 2 (1 + zfSinr A p σSq k)

lemma zfRate_def [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℂ) (p : κ → ℝ)
    (σSq : ℝ) (k : κ) :
    zfRate A p σSq k = Real.logb 2 (1 + zfSinr A p σSq k) := by
  unfold zfRate; rfl

/-- Base station downlink transmitted signal `z = ∑_{k ∈ s} √(p_k) s_k f_k` (eq. (8)). -/
@[nolint defsWithUnderscore]
noncomputable def transmittedSignal (f : κ → Fin M → ℂ) (p : κ → ℝ) (sig : κ → ℂ)
    (s : Finset κ) : Fin M → ℂ :=
  ∑ k ∈ s, ((Real.sqrt (p k) : ℂ) * sig k) • f k

lemma transmittedSignal_def (f : κ → Fin M → ℂ) (p : κ → ℝ) (sig : κ → ℂ) (s : Finset κ) :
    transmittedSignal f p sig s = ∑ k ∈ s, ((Real.sqrt (p k) : ℂ) * sig k) • f k := by
  unfold transmittedSignal; rfl

/-- Received signal `y_k` at user `k ∈ s` (eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def receivedSignal [DecidableEq κ] (a f : κ → Fin M → ℂ) (p : κ → ℝ)
    (sig w : κ → ℂ) (s : Finset κ) (k : κ) : ℂ :=
  (Real.sqrt (p k) : ℂ) * sig k * (star (a k) ⬝ᵥ f k) +
    (∑ i ∈ s.erase k, (Real.sqrt (p i) : ℂ) * sig i * (star (a k) ⬝ᵥ f i)) + w k

lemma receivedSignal_def [DecidableEq κ] (a f : κ → Fin M → ℂ) (p : κ → ℝ)
    (sig w : κ → ℂ) (s : Finset κ) (k : κ) :
    receivedSignal a f p sig w s k =
      (Real.sqrt (p k) : ℂ) * sig k * (star (a k) ⬝ᵥ f k) +
        (∑ i ∈ s.erase k, (Real.sqrt (p i) : ℂ) * sig i * (star (a k) ⬝ᵥ f i)) + w k := by
  unfold receivedSignal; rfl

/-- For `k ∈ s`, `receivedSignal` equals `a_k^H z + w_k`. -/
theorem receivedSignal_eq_inner_transmittedSignal [DecidableEq κ] (a f : κ → Fin M → ℂ)
    (p : κ → ℝ) (sig w : κ → ℂ) {s : Finset κ} {k : κ} (hk : k ∈ s) :
    receivedSignal a f p sig w s k = star (a k) ⬝ᵥ transmittedSignal f p sig s + w k := by
  rw [receivedSignal_def, transmittedSignal_def]
  have hsum : star (a k) ⬝ᵥ (∑ i ∈ s, ((Real.sqrt (p i) : ℂ) * sig i) • f i) =
      ∑ i ∈ s, (Real.sqrt (p i) : ℂ) * sig i * (star (a k) ⬝ᵥ f i) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum, ← Finset.add_sum_erase s _ hk]

/-- Under ZF precoding, the inter-user interference sum vanishes in `receivedSignal`. -/
theorem receivedSignal_zfPrecodingVec [Fintype κ] [DecidableEq κ] {a : κ → Fin M → ℂ}
    (hA : Function.Injective (scheduledChannelMatrix a).mulVec)
    (p : κ → ℝ) (sig w : κ → ℂ) (s : Finset κ) (k : κ) :
    receivedSignal a (zfPrecodingVec (scheduledChannelMatrix a)) p sig w s k =
      (Real.sqrt (p k) : ℂ) * sig k *
        (star (a k) ⬝ᵥ zfPrecodingVec (scheduledChannelMatrix a) k) + w k := by
  have hinterf : ∑ i ∈ s.erase k, (Real.sqrt (p i) : ℂ) * sig i *
      (star (a k) ⬝ᵥ zfPrecodingVec (scheduledChannelMatrix a) i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    have hzero := zfPrecodingVec_inner_eq_zero hA hik
    have hcol : (fun m ↦ scheduledChannelMatrix a m k) = a k := by
      ext m; exact scheduledChannelMatrix_apply a m k
    rw [hcol] at hzero
    rw [hzero, mul_zero]
  rw [receivedSignal_def, hinterf, add_zero]

end SignalAndZF

end Papers.arxiv_2205_06861
