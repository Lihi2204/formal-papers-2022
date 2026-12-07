module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "Dynamic modeling of the motions of variable-shape wave energy converters", arXiv:2210.17297,
   https://arxiv.org/abs/2210.17297, DOI: https://doi.org/10.1016/j.rser.2022.113070. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Continuous-Time Reynolds Averaging and One-Way FSI Decomposition

This module formalizes the continuous-time Cesàro / Reynolds time-averaging operator, Reynolds
fluctuation decomposition, multi-harmonic zero-mean oscillation laws, averaged irregular-wave
excitation and radiation memory forces, and the one-way fluid-structure interaction (FSI)
equations of motion from M. A. Shabara and O. Abdelkhalik, *Dynamic modeling of the motions of
variable-shape wave energy converters* (`arXiv:2210.17297v3`).

## Main declarations

- **Continuous-time Reynolds averaging & unnormalized-integral counterexample**:
  - `HasTimeAverage`, `timeAverage`, `HasTimeAverage.unique`, `HasTimeAverage.timeAverage_eq`:
    normalized long-time average $\lim_{T \to \infty} T^{-1} \int_0^T F(t)\,dt$ on any real normed
    vector space $E$.
  - `HasUnnormalizedIntegralLimit`, `not_exists_unnormalizedIntegralLimit_const_of_ne_zero`,
    `hasUnnormalizedIntegralLimit_const_iff`, `posDef_diagonal_mass`,
    `not_exists_unnormalizedIntegralLimit_diagonal_mass`:
    divergence of the unnormalized improper integral $\lim_{T \to \infty} \int_0^T M_0\,dt$ for any
    nonzero constant $M_0$ and concretely for positive-definite diagonal structural mass matrices
    $\mathrm{diag}(m, \dots, m)$ on `Fin (N + 1)` with $m > 0$.
- **Algebraic Reynolds rules, fluctuation decomposition & matrix cone preservation**:
  - `hasTimeAverage_const`, `hasTimeAverage_timeAverage`, `timeAverage_timeAverage`,
    `HasTimeAverage.add`, `HasTimeAverage.sub`, `HasTimeAverage.neg`, `HasTimeAverage.smul`,
    `HasTimeAverage.sum`, `hasTimeAverage_const_add`: linearity, idempotence, and
    structural-plus-hydro averaging identities.
  - `reynoldsFluctuation`, `reynoldsDecomposition_eq`, `HasTimeAverage.reynoldsFluctuation_zero`,
    `HasTimeAverage.add_reynoldsFluctuation`: decomposition $F(t) = \overline{F} + F'(t)$ with
    zero-mean fluctuation $\overline{F'} = 0$ and $\overline{\overline{F} + F'} = \overline{F}$.
  - `hasTimeAverage_pi_iff`, `hasTimeAverage_matrix_iff`, `HasTimeAverage.isSymm`,
    `HasTimeAverage.posSemidef`: coordinatewise and entrywise characterizations and preservation of
    matrix symmetry and positive semidefiniteness under Reynolds averaging.
- **Harmonic-oscillation mean theorems**:
  - `hasTimeAverage_cos_smul`, `hasTimeAverage_sin_smul`, `hasTimeAverage_cos_zero_freq`,
    `hasTimeAverage_fsb_add_harmonic_sum`, `timeAverage_fsb_add_harmonic_sum`,
    `hasTimeAverage_fsb_matrix_add_harmonic_sum`: zero-mean property of nonzero harmonic
    oscillations (with $\omega = 0$ sharpness witness) and equality between the Reynolds mean of a
    multi-harmonic perturbation around an undeformed baseline $F_{\mathrm{FSB}}$ and
    $F_{\mathrm{FSB}}$ itself.
- **Averaged hydrodynamic forces & one-way FSI equations of motion**:
  - `averagedIrregularExcitation`, `averagedIrregularExcitation_eq_sum_trig`,
    `hasTimeAverage_averagedIrregularExcitation`: multi-frequency averaged irregular-wave excitation
    force $\overline{\boldsymbol{Q}^{\mathrm{ext}}}(t)$ and its zero long-time Reynolds mean.
  - `averagedRadiationConv`, `averagedRadiationDiscrete`,
    `tendsto_averagedRadiationDiscrete_averagedRadiationConv`: continuous averaged Cummins
    retardation convolution, its discrete Riemann-sum approximation, and uniform partition
    convergence as $n_{\mathrm{steps}} \to \infty$ with $\Delta t = t / n_{\mathrm{steps}}$.
  - `SatisfiesOneWayFSIRegular`, `SatisfiesOneWayFSIIrregular`,
    `satisfiesOneWayFSIIrregular_neg_mulVec_iff`,
    `SatisfiesOneWayFSIRegular.hasDerivAt_mechanicalEnergy`,
    `exists_nonzero_harmonic_satisfiesOneWayFSIRegular`: regular and irregular one-way FSI equations
    of motion, algebraic reduction under memoryless radiation damping, mechanical energy-rate
    identity, and non-degenerate $(N + 1)$-DoF oscillatory realization.

## Source correspondence

- `Main_File.tex` (`arXiv:2210.17297v3`):
  - Section 6 (`\label{sec:one-two_way}`, lines 902–908): Reynolds decomposition and averaging
    identities for $\tilde{\boldsymbol{M}}(t)$, $\tilde{\boldsymbol{D}}(t)$,
    $\tilde{\boldsymbol{K}}(t)$.
  - Section 6 (`Main_File.tex:909`, Eq. `\label{eq:99_3}` on lines 910–911): averaged irregular
    excitation force $\overline{\boldsymbol{Q}^{\mathrm{ext}}}(t)$ and averaged radiation damping
    force $\overline{\boldsymbol{Q}^{\mathrm{rad}}}(t)$.
  - Section 6 (Eqs. `\label{eq:EOM_1w}` and `\label{eq:EOM_1w_2}` on lines 914–918, coefficient
    splits on lines 919–921): one-way FSI equations of motion for regular and irregular waves.
  - Section 8.2 (lines 1074–1077): steady oscillation of generalized added-mass, damping, and
    hydrostatic matrices around their initial undeformed fixed-shape buoy (FSB) values.

## Formalization Notes

- **Statement discrepancy in `Main_File.tex:904–906` (`arXiv:2210.17297v3`)**: Equations (68)–(70)
  print the Reynolds time-average operator without the normalizing factor $1/T$, writing
  $\overline{\tilde{\boldsymbol{M}}} = \lim_{T \to \infty} \int_0^T \tilde{\boldsymbol{M}}(t)\,dt$
  (and analogously for $\tilde{\boldsymbol{D}}$ and $\tilde{\boldsymbol{K}}$) while simultaneously
  using the mean identities $\overline{\overline{\boldsymbol{M}} + \boldsymbol{M}'} =
  \overline{\overline{\boldsymbol{M}}} = \overline{\boldsymbol{M}}$ and
  $\overline{\boldsymbol{M}} = \boldsymbol{M} + \overline{\boldsymbol{M}_\infty}$. Under the
  unnormalized integral (`HasUnnormalizedIntegralLimit`), no nonzero constant $M_0$ has a finite
  limit as $T \to \infty$ (`not_exists_unnormalizedIntegralLimit_const_of_ne_zero`), including any
  positive-definite diagonal structural mass matrix $\mathrm{diag}(m, \dots, m)$ with $m > 0$
  (`not_exists_unnormalizedIntegralLimit_diagonal_mass`). Normalizing by $T^{-1}$
  (`HasTimeAverage`, `timeAverage`) restores all Reynolds averaging rules and harmonic-mean
  identities used throughout Sections 6 and 8.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_17297

/-! ### 1. Continuous-Time Reynolds Averaging & Unnormalized-Integral Counterexample -/

section TimeAverageDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-time Cesàro / Reynolds time-average predicate: `F : ℝ → E` has Reynolds time average
`barF` if `T⁻¹ • ∫ t in 0..T, F t` converges to `barF` as `T → +∞`. -/
def HasTimeAverage (F : ℝ → E) (barF : E) : Prop :=
  Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 barF)

theorem hasTimeAverage_def (F : ℝ → E) (barF : E) :
    HasTimeAverage F barF =
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 barF) :=
  rfl

theorem hasTimeAverage_iff {F : ℝ → E} {barF : E} :
    HasTimeAverage F barF ↔
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 barF) :=
  Iff.rfl

/-- Continuous-time Reynolds time-average operator `lim_{T → ∞} T⁻¹ • ∫ t in 0..T, F t`. -/
def timeAverage (F : ℝ → E) : E :=
  limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, F t)

theorem timeAverage_def (F : ℝ → E) :
    timeAverage F = limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, F t) :=
  rfl

/-- The Reynolds time average of a trajectory in a normed space is unique when it exists. -/
theorem HasTimeAverage.unique {F : ℝ → E} {barF₁ barF₂ : E}
    (h₁ : HasTimeAverage F barF₁) (h₂ : HasTimeAverage F barF₂) :
    barF₁ = barF₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If `F` has Reynolds time average `barF`, then `timeAverage F = barF`. -/
theorem HasTimeAverage.timeAverage_eq {F : ℝ → E} {barF : E} (h : HasTimeAverage F barF) :
    timeAverage F = barF :=
  Tendsto.limUnder_eq h

/-- Two functions agreeing on `[0, ∞)` have the same Reynolds time averages. -/
theorem hasTimeAverage_congr_nonneg {F G : ℝ → E} {barF : E}
    (hFG : ∀ t : ℝ, 0 ≤ t → F t = G t) :
    HasTimeAverage F barF ↔ HasTimeAverage G barF := by
  rw [hasTimeAverage_iff, hasTimeAverage_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hEq : ∫ t in (0 : ℝ)..T, F t = ∫ t in (0 : ℝ)..T, G t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact hFG t ht.1.le
  rw [hEq]

/-- Literal unnormalized improper integral limit `lim_{T → ∞} ∫ t in 0..T, F t`. -/
def HasUnnormalizedIntegralLimit (F : ℝ → E) (L : E) : Prop :=
  Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 L)

theorem hasUnnormalizedIntegralLimit_def (F : ℝ → E) (L : E) :
    HasUnnormalizedIntegralLimit F L =
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 L) :=
  rfl

theorem hasUnnormalizedIntegralLimit_iff {F : ℝ → E} {L : E} :
    HasUnnormalizedIntegralLimit F L ↔
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 L) :=
  Iff.rfl

@[simp]
theorem hasUnnormalizedIntegralLimit_zero :
    HasUnnormalizedIntegralLimit (fun _ : ℝ ↦ (0 : E)) 0 := by
  simp [hasUnnormalizedIntegralLimit_iff]

end TimeAverageDefs

section UnnormalizedCounterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- No nonzero constant vector `M₀ : E` in a complete real normed space admits a finite
unnormalized improper integral limit `lim_{T → ∞} ∫_0^T M₀ dt`. -/
theorem not_exists_unnormalizedIntegralLimit_const_of_ne_zero {M₀ : E} (hM₀ : M₀ ≠ 0) :
    ¬ ∃ L : E, HasUnnormalizedIntegralLimit (fun _ ↦ M₀) L := by
  rintro ⟨L, hL⟩
  rw [hasUnnormalizedIntegralLimit_iff] at hL
  have hnorm : Tendsto (fun T : ℝ ↦ ‖∫ t in (0 : ℝ)..T, M₀‖) atTop (𝓝 ‖L‖) := hL.norm
  have hnorm_eq :
      (fun T : ℝ ↦ ‖∫ t in (0 : ℝ)..T, M₀‖) =ᶠ[atTop] fun T : ℝ ↦ T * ‖M₀‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_const, sub_zero, norm_smul, Real.norm_of_nonneg hT]
  have hconv : Tendsto (fun T : ℝ ↦ T * ‖M₀‖) atTop (𝓝 ‖L‖) := hnorm.congr' hnorm_eq
  have hdiv : Tendsto (fun T : ℝ ↦ T * ‖M₀‖) atTop atTop :=
    Tendsto.atTop_mul_const (norm_pos_iff.mpr hM₀) tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop hdiv ‖L‖ hconv

/-- A constant function `t ↦ M₀` in a complete real normed space admits a finite unnormalized
integral limit on `[0, T]` as `T → +∞` if and only if `M₀ = 0`. -/
theorem hasUnnormalizedIntegralLimit_const_iff {M₀ : E} :
    (∃ L : E, HasUnnormalizedIntegralLimit (fun _ ↦ M₀) L) ↔ M₀ = 0 := by
  constructor
  · intro h
    by_contra hne
    exact not_exists_unnormalizedIntegralLimit_const_of_ne_zero hne h
  · rintro rfl
    exact ⟨0, hasUnnormalizedIntegralLimit_zero⟩

/-- A uniform positive diagonal mass matrix `diag(m, ..., m)` on `N + 1` degrees of freedom is
symmetric positive definite whenever `0 < m`. -/
theorem posDef_diagonal_mass {N : ℕ} {m : ℝ} (hm : 0 < m) :
    (Matrix.diagonal (fun _ : Fin (N + 1) ↦ m)).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ ↦ hm

/-- For any mode count `N : ℕ` and positive mass `0 < m`, the constant positive-definite diagonal
structural mass matrix `Matrix.diagonal (fun _ : Fin (N + 1) ↦ m)` has no finite unnormalized
integral limit as `T → +∞`. -/
theorem not_exists_unnormalizedIntegralLimit_diagonal_mass {N : ℕ} {m : ℝ} (hm : 0 < m) :
    ¬ ∃ L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      HasUnnormalizedIntegralLimit
        (fun _ ↦ Matrix.diagonal (fun _ : Fin (N + 1) ↦ m)) L := by
  apply not_exists_unnormalizedIntegralLimit_const_of_ne_zero
  intro hzero
  have h00 : Matrix.diagonal (fun _ : Fin (N + 1) ↦ m) 0 0 = 0 := by
    rw [hzero, Matrix.zero_apply]
  rw [Matrix.diagonal_apply_eq] at h00
  exact hm.ne' h00

end UnnormalizedCounterexample

/-! ### 2. Algebraic Reynolds Rules & Fluctuation Decomposition -/

section ReynoldsFluctuationAlgebra

variable {E : Type*} [NormedAddCommGroup E]

/-- Reynolds fluctuation `F'(t) = F(t) - barF` around a mean value `barF`. -/
def reynoldsFluctuation (F : ℝ → E) (barF : E) (t : ℝ) : E :=
  F t - barF

theorem reynoldsFluctuation_def (F : ℝ → E) (barF : E) :
    reynoldsFluctuation F barF = fun t ↦ F t - barF :=
  rfl

theorem reynoldsFluctuation_apply (F : ℝ → E) (barF : E) (t : ℝ) :
    reynoldsFluctuation F barF t = F t - barF :=
  rfl

/-- Pointwise Reynolds decomposition `barF + F'(t) = F(t)`. -/
@[simp]
theorem reynoldsDecomposition_eq (F : ℝ → E) (barF : E) (t : ℝ) :
    barF + reynoldsFluctuation F barF t = F t :=
  add_sub_cancel barF (F t)

@[simp]
theorem reynoldsFluctuation_add_bar (F : ℝ → E) (barF : E) (t : ℝ) :
    reynoldsFluctuation F barF t + barF = F t :=
  sub_add_cancel (F t) barF

@[simp]
theorem reynoldsFluctuation_const (c : E) (t : ℝ) :
    reynoldsFluctuation (fun _ ↦ c) c t = 0 :=
  sub_self c

@[simp]
theorem reynoldsFluctuation_zero_right (F : ℝ → E) (t : ℝ) :
    reynoldsFluctuation F 0 t = F t :=
  sub_zero (F t)

end ReynoldsFluctuationAlgebra

section ReynoldsAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp]
theorem hasTimeAverage_zero : HasTimeAverage (fun _ : ℝ ↦ (0 : E)) 0 := by
  simp [hasTimeAverage_iff]

@[simp]
theorem timeAverage_zero : timeAverage (fun _ : ℝ ↦ (0 : E)) = 0 :=
  hasTimeAverage_zero.timeAverage_eq

/-- Every constant trajectory `t ↦ c` in a complete real normed space has Reynolds time average
`c`. -/
@[simp]
theorem hasTimeAverage_const [CompleteSpace E] (c : E) :
    HasTimeAverage (fun _ ↦ c) c := by
  rw [hasTimeAverage_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

@[simp]
theorem timeAverage_const [CompleteSpace E] (c : E) :
    timeAverage (fun _ ↦ c) = c :=
  (hasTimeAverage_const c).timeAverage_eq

/-- Idempotence of the Reynolds time-averaging operator in predicate form: the constant function
`t ↦ timeAverage F` has Reynolds time average `timeAverage F`. -/
theorem hasTimeAverage_timeAverage [CompleteSpace E] (F : ℝ → E) :
    HasTimeAverage (fun _ ↦ timeAverage F) (timeAverage F) :=
  hasTimeAverage_const (timeAverage F)

/-- Idempotence of the Reynolds time-averaging operator: `timeAverage (fun _ ↦ timeAverage F) =
timeAverage F`. -/
theorem timeAverage_timeAverage [CompleteSpace E] (F : ℝ → E) :
    timeAverage (fun _ ↦ timeAverage F) = timeAverage F :=
  (hasTimeAverage_timeAverage F).timeAverage_eq

/-- The constant diagonal structural mass matrix `Matrix.diagonal (fun _ : Fin (N + 1) ↦ m)` equals
its own normalized Reynolds time average. -/
@[simp]
theorem hasTimeAverage_diagonal_mass (N : ℕ) (m : ℝ) :
    HasTimeAverage
      (fun _ ↦ Matrix.diagonal (fun _ : Fin (N + 1) ↦ m))
      (Matrix.diagonal (fun _ : Fin (N + 1) ↦ m)) :=
  hasTimeAverage_const _

/-- Negation commutes with Reynolds time averaging. -/
theorem HasTimeAverage.neg {F : ℝ → E} {barF : E} (hF : HasTimeAverage F barF) :
    HasTimeAverage (fun t ↦ -F t) (-barF) := by
  rw [hasTimeAverage_iff] at hF ⊢
  simpa only [intervalIntegral.integral_neg, smul_neg] using hF.neg

/-- Real scalar multiplication commutes with Reynolds time averaging. -/
theorem HasTimeAverage.smul {F : ℝ → E} {barF : E} (hF : HasTimeAverage F barF) (c : ℝ) :
    HasTimeAverage (fun t ↦ c • F t) (c • barF) := by
  rw [hasTimeAverage_iff] at hF ⊢
  have hcomm :
      (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, c • F t) =
        fun T : ℝ ↦ c • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t) := by
    ext T
    rw [intervalIntegral.integral_smul, smul_comm]
  rw [hcomm]
  exact hF.const_smul c

/-- Addition of locally interval-integrable trajectories commutes with Reynolds time averaging. -/
theorem HasTimeAverage.add {F G : ℝ → E} {barF barG : E}
    (hF : HasTimeAverage F barF) (hG : HasTimeAverage G barG)
    (hFi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable F volume 0 T)
    (hGi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable G volume 0 T) :
    HasTimeAverage (fun t ↦ F t + G t) (barF + barG) := by
  rw [hasTimeAverage_iff] at hF hG ⊢
  refine (hF.add hG).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_add (hFi T hT) (hGi T hT), smul_add]

/-- Subtraction of locally interval-integrable trajectories commutes with Reynolds time
averaging. -/
theorem HasTimeAverage.sub {F G : ℝ → E} {barF barG : E}
    (hF : HasTimeAverage F barF) (hG : HasTimeAverage G barG)
    (hFi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable F volume 0 T)
    (hGi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable G volume 0 T) :
    HasTimeAverage (fun t ↦ F t - G t) (barF - barG) := by
  rw [hasTimeAverage_iff] at hF hG ⊢
  refine (hF.sub hG).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_sub (hFi T hT) (hGi T hT), smul_sub]

/-- Finite sums of locally interval-integrable trajectories commute with Reynolds time averaging. -/
theorem HasTimeAverage.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → E} {barF : ι → E}
    (hF : ∀ i ∈ s, HasTimeAverage (F i) (barF i))
    (hFi : ∀ i ∈ s, ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (F i) volume 0 T) :
    HasTimeAverage (fun t ↦ ∑ i ∈ s, F i t) (∑ i ∈ s, barF i) := by
  rw [hasTimeAverage_iff]
  have hsum :
      Tendsto (fun T : ℝ ↦ ∑ i ∈ s, T⁻¹ • ∫ t in (0 : ℝ)..T, F i t)
        atTop (𝓝 (∑ i ∈ s, barF i)) :=
    tendsto_finsetSum s fun i hi ↦ hasTimeAverage_iff.mp (hF i hi)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [← Finset.smul_sum,
    intervalIntegral.integral_finsetSum fun i hi ↦ hFi i hi T hT]

/-- Structural-plus-hydrodynamic coefficient averaging: adding a constant structural term `M_struct`
to a locally interval-integrable hydrodynamic trajectory `M_hydro` with Reynolds time average
`barM_hydro` yields Reynolds time average `M_struct + barM_hydro`. -/
theorem hasTimeAverage_const_add [CompleteSpace E] (M_struct : E)
    {M_hydro : ℝ → E} {barM_hydro : E}
    (hM : HasTimeAverage M_hydro barM_hydro)
    (hMi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable M_hydro volume 0 T) :
    HasTimeAverage (fun t ↦ M_struct + M_hydro t) (M_struct + barM_hydro) :=
  (hasTimeAverage_const M_struct).add hM (fun _ _ ↦ intervalIntegrable_const) hMi

/-- The Reynolds fluctuation `reynoldsFluctuation F barF` around a genuine Reynolds mean `barF` has
zero Reynolds time average. -/
theorem HasTimeAverage.reynoldsFluctuation_zero {F : ℝ → E} {barF : E}
    (hF : HasTimeAverage F barF) :
    HasTimeAverage (reynoldsFluctuation F barF) 0 := by
  by_cases hE : CompleteSpace E
  · by_cases hbar : barF = 0
    · subst hbar
      have hEq : reynoldsFluctuation F 0 = F := funext (reynoldsFluctuation_zero_right F)
      rwa [hEq]
    · rw [hasTimeAverage_iff] at hF ⊢
      have hsub :
          Tendsto (fun T : ℝ ↦ (T⁻¹ • ∫ t in (0 : ℝ)..T, F t) - barF) atTop (𝓝 0) := by
        simpa only [sub_self] using hF.sub (tendsto_const_nhds (x := barF))
      have hne : ∀ᶠ T : ℝ in atTop, T⁻¹ • ∫ t in (0 : ℝ)..T, F t ≠ 0 :=
        hF.eventually_ne hbar
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hne] with T hT hTne
      have hint_ne : (∫ t in (0 : ℝ)..T, F t) ≠ 0 := by
        intro hzero
        apply hTne
        rw [hzero, smul_zero]
      have hFi : IntervalIntegrable F volume 0 T :=
        intervalIntegral.intervalIntegrable_of_integral_ne_zero hint_ne
      simp only [reynoldsFluctuation_apply]
      rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ hT.ne', one_smul]
  · rw [hasTimeAverage_iff]
    have hzero :
        (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, reynoldsFluctuation F barF t) =
          fun _ ↦ (0 : E) := by
      ext T
      rw [intervalIntegral, integral_of_not_completeSpace hE,
        integral_of_not_completeSpace hE, sub_zero, smul_zero]
    rw [hzero]
    exact tendsto_const_nhds

/-- Averaging the Reynolds decomposition `t ↦ barF + F'(t)` recovers `barF`. -/
theorem HasTimeAverage.add_reynoldsFluctuation {F : ℝ → E} {barF : E}
    (hF : HasTimeAverage F barF) :
    HasTimeAverage (fun t ↦ barF + reynoldsFluctuation F barF t) barF := by
  have hEq : (fun t ↦ barF + reynoldsFluctuation F barF t) = F :=
    funext (reynoldsDecomposition_eq F barF)
  rwa [hEq]

end ReynoldsAlgebra

/-! ### 3. Entrywise Vector/Matrix Characterization & Matrix Cone Preservation -/

section EntrywiseAndCone

private lemma eval_intervalIntegral_pi_general {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {F : ℝ → ∀ i, E i} {T : ℝ}
    (hT : 0 ≤ T) (hFi : ∀ i : ι, IntervalIntegrable (fun t ↦ F t i) volume 0 T) (i : ι) :
    (∫ t in (0 : ℝ)..T, F t) i = ∫ t in (0 : ℝ)..T, F t i := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  have hIoc : ∀ j : ι, Integrable (fun t ↦ F t j) (volume.restrict (Set.Ioc 0 T)) :=
    fun j ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hFi j)
  exact MeasureTheory.eval_integral hIoc i

private lemma hasTimeAverage_pi_general_iff {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {F : ℝ → ∀ i, E i} {barF : ∀ i, E i}
    (hFi : ∀ (i : ι) (T : ℝ), 0 ≤ T → IntervalIntegrable (fun t ↦ F t i) volume 0 T) :
    HasTimeAverage F barF ↔ ∀ i : ι, HasTimeAverage (fun t ↦ F t i) (barF i) := by
  simp_rw [hasTimeAverage_iff, tendsto_pi_nhds]
  refine forall_congr' fun i ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [Pi.smul_apply, eval_intervalIntegral_pi_general hT (fun j ↦ hFi j T hT) i]

/-- Coordinatewise characterization of Reynolds time averaging on finite-dimensional coordinate
spaces `ι → ℝ`. -/
theorem hasTimeAverage_pi_iff {ι : Type*} [Fintype ι] {F : ℝ → ι → ℝ} {barF : ι → ℝ}
    (hFi : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable F volume 0 T) :
    HasTimeAverage F barF ↔ ∀ i : ι, HasTimeAverage (fun t ↦ F t i) (barF i) := by
  refine hasTimeAverage_pi_general_iff fun i T hT ↦ ?_
  have hF := hFi T hT
  rw [intervalIntegrable_iff] at hF ⊢
  exact (integrable_pi_iff.mp hF) i

private def matrixOfLinearIsometryEquiv (m n : Type*) [Fintype m] [Fintype n] :
    (m → n → ℝ) ≃ₗᵢ[ℝ] Matrix m n ℝ where
  toFun := Matrix.of
  invFun M i j := M i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Entrywise characterization of Reynolds time averaging on real matrices `Matrix m n ℝ`. -/
theorem hasTimeAverage_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {barM : Matrix m n ℝ}
    (hMi : ∀ (i : m) (j : n) (T : ℝ), 0 ≤ T → IntervalIntegrable (fun t ↦ M t i j) volume 0 T) :
    HasTimeAverage M barM ↔
      ∀ (i : m) (j : n), HasTimeAverage (fun t ↦ M t i j) (barM i j) := by
  let e := matrixOfLinearIsometryEquiv m n
  have hIso :
      HasTimeAverage M barM ↔
        HasTimeAverage (fun t : ℝ ↦ fun (i : m) (j : n) ↦ M t i j)
          (fun (i : m) (j : n) ↦ barM i j) := by
    rw [hasTimeAverage_iff, hasTimeAverage_iff]
    have hEq :
        (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, M t) =
          fun T : ℝ ↦ e (T⁻¹ • ∫ t in (0 : ℝ)..T, fun (i : m) (j : n) ↦ M t i j) := by
      ext T i j
      rw [e.map_smul]
      have hcomp :
          (∫ t in (0 : ℝ)..T, M t) =
            e (∫ t in (0 : ℝ)..T, fun (i : m) (j : n) ↦ M t i j) :=
        e.toLinearIsometry.intervalIntegral_comp_comm
          (fun t : ℝ ↦ fun (i : m) (j : n) ↦ M t i j)
      rw [hcomp]
    rw [hEq, Metric.tendsto_nhds, Metric.tendsto_nhds]
    refine forall₂_congr fun ε _ ↦ eventually_congr <| Eventually.of_forall fun T ↦ ?_
    simp only [dist_eq_norm]
    have hnorm :
        ‖e (T⁻¹ • ∫ t in (0 : ℝ)..T, fun (i : m) (j : n) ↦ M t i j) - barM‖ =
          ‖(T⁻¹ • ∫ t in (0 : ℝ)..T, fun (i : m) (j : n) ↦ M t i j) -
            fun (i : m) (j : n) ↦ barM i j‖ :=
      rfl
    rw [hnorm]
  rw [hIso]
  have hRowInt : ∀ (i : m) (T : ℝ), 0 ≤ T → IntervalIntegrable (fun t ↦ M t i) volume 0 T := by
    intro i T hT
    rw [intervalIntegrable_iff]
    exact integrable_pi_iff.mpr fun j ↦ (intervalIntegrable_iff.mp (hMi i j T hT))
  rw [hasTimeAverage_pi_general_iff hRowInt]
  exact forall_congr' fun i ↦ hasTimeAverage_pi_iff (hRowInt i)

/-- Reynolds time averaging preserves matrix symmetry on `[0, ∞)`. -/
theorem HasTimeAverage.isSymm {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {barM : Matrix n n ℝ}
    (hM : HasTimeAverage M barM)
    (hMi : ∀ (i j : n) (T : ℝ), 0 ≤ T → IntervalIntegrable (fun t ↦ M t i j) volume 0 T)
    (hSymm : ∀ t : ℝ, 0 ≤ t → (M t).IsSymm) :
    barM.IsSymm := by
  have hentry := (hasTimeAverage_matrix_iff hMi).mp hM
  rw [Matrix.IsSymm]
  ext i j
  rw [Matrix.transpose_apply]
  have hji : HasTimeAverage (fun t ↦ M t j i) (barM j i) := hentry j i
  have hij : HasTimeAverage (fun t ↦ M t i j) (barM i j) := hentry i j
  have hEq : HasTimeAverage (fun t ↦ M t j i) (barM i j) :=
    (hasTimeAverage_congr_nonneg fun t ht ↦ by
      simpa [Matrix.transpose_apply] using congr_fun₂ (hSymm t ht) i j).mpr hij
  exact hji.unique hEq

/-- Reynolds time averaging preserves matrix positive semidefiniteness on `[0, ∞)`. -/
theorem HasTimeAverage.posSemidef {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {barM : Matrix n n ℝ}
    (hM : HasTimeAverage M barM)
    (hMi : ∀ (i j : n) (T : ℝ), 0 ≤ T → IntervalIntegrable (fun t ↦ M t i j) volume 0 T)
    (hPSD : ∀ t : ℝ, 0 ≤ t → (M t).PosSemidef) :
    barM.PosSemidef := by
  have hHerm : barM.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact hM.isSymm hMi fun t ht ↦ (hPSD t ht).isHermitian.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hentry := (hasTimeAverage_matrix_iff hMi).mp hM
  have hquad_avg :
      HasTimeAverage
        (fun t ↦ ∑ i : n, ∑ j : n, (x i * x j) • M t i j)
        (∑ i : n, ∑ j : n, (x i * x j) • barM i j) := by
    refine HasTimeAverage.sum (fun i _ ↦ ?_) (fun i _ T hT ↦ ?_)
    · exact HasTimeAverage.sum
        (fun j _ ↦ (hentry i j).smul (x i * x j))
        (fun j _ T hT ↦ (hMi i j T hT).smul (x i * x j))
    · have hsum_fn :
          (fun t ↦ ∑ j : n, (x i * x j) • M t i j) =
            ∑ j ∈ Finset.univ, (x i * x j) • fun t ↦ M t i j := by
        ext t
        simp [Finset.sum_apply]
      rw [hsum_fn]
      exact IntervalIntegrable.sum Finset.univ
        fun j _ ↦ (hMi i j T hT).smul (x i * x j)
  have hquad_eq :
      ∀ A : Matrix n n ℝ,
        star x ⬝ᵥ (A *ᵥ x) = ∑ i : n, ∑ j : n, (x i * x j) • A i j := by
    intro A
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad_eq barM]
  rw [hasTimeAverage_iff] at hquad_avg
  refine ge_of_tendsto hquad_avg ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hIntNonneg :
      0 ≤ ∫ t in (0 : ℝ)..T, ∑ i : n, ∑ j : n, (x i * x j) • M t i j := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    rw [← hquad_eq (M t)]
    exact (hPSD t ht.1.le).dotProduct_mulVec_nonneg x
  exact smul_nonneg (inv_nonneg.mpr hT) hIntNonneg

end EntrywiseAndCone

/-! ### 4. Harmonic-Oscillation Mean Theorems (Section 8.2) -/

section HarmonicOscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cosine wave of nonzero angular frequency `ω ≠ 0` and arbitrary phase `φ₀` multiplying a
vector amplitude `A : E` has zero Reynolds time average. -/
theorem hasTimeAverage_cos_smul {ω : ℝ} (hω : ω ≠ 0) (φ₀ : ℝ) (A : E) :
    HasTimeAverage (fun t ↦ Real.cos (ω * t + φ₀) • A) 0 := by
  rw [hasTimeAverage_iff]
  have hbound :
      ∀ T : ℝ,
        ‖T⁻¹ • ∫ t in (0 : ℝ)..T, Real.cos (ω * t + φ₀) • A‖ ≤
          |T|⁻¹ * (2 * |ω|⁻¹ * ‖A‖) := by
    intro T
    by_cases hE : CompleteSpace E
    · rw [intervalIntegral.integral_smul_const,
        intervalIntegral.integral_comp_mul_add Real.cos hω φ₀, mul_zero, zero_add,
        integral_cos, smul_eq_mul, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_inv, abs_inv]
      have htrig : |Real.sin (ω * T + φ₀) - Real.sin φ₀| ≤ 2 := by
        calc
          |Real.sin (ω * T + φ₀) - Real.sin φ₀|
            ≤ |Real.sin (ω * T + φ₀)| + |Real.sin φ₀| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc
        |T|⁻¹ * (|ω|⁻¹ * |Real.sin (ω * T + φ₀) - Real.sin φ₀|) * ‖A‖
          ≤ |T|⁻¹ * (|ω|⁻¹ * 2) * ‖A‖ := by gcongr
        _ = |T|⁻¹ * (2 * |ω|⁻¹ * ‖A‖) := by ring
    · rw [intervalIntegral, integral_of_not_completeSpace hE,
        integral_of_not_completeSpace hE, sub_zero, smul_zero, norm_zero]
      positivity
  have hzero : Tendsto (fun T : ℝ ↦ |T|⁻¹ * (2 * |ω|⁻¹ * ‖A‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).mul_const (2 * |ω|⁻¹ * ‖A‖)
  exact squeeze_zero_norm hbound hzero

/-- A sine wave of nonzero angular frequency `ω ≠ 0` and arbitrary phase `φ₀` multiplying a
vector amplitude `A : E` has zero Reynolds time average. -/
theorem hasTimeAverage_sin_smul {ω : ℝ} (hω : ω ≠ 0) (φ₀ : ℝ) (A : E) :
    HasTimeAverage (fun t ↦ Real.sin (ω * t + φ₀) • A) 0 := by
  have hshift :
      (fun t : ℝ ↦ Real.sin (ω * t + φ₀) • A) =
        fun t : ℝ ↦ Real.cos (ω * t + (φ₀ - Real.pi / 2)) • A := by
    ext t
    have harg : ω * t + (φ₀ - Real.pi / 2) = (ω * t + φ₀) - Real.pi / 2 := by ring
    rw [harg, Real.cos_sub_pi_div_two]
  rw [hshift]
  exact hasTimeAverage_cos_smul hω (φ₀ - Real.pi / 2) A

/-- Scalar cosine waves of nonzero frequency have zero Reynolds time average. -/
theorem hasTimeAverage_cos {ω : ℝ} (hω : ω ≠ 0) (φ₀ : ℝ) :
    HasTimeAverage (fun t ↦ Real.cos (ω * t + φ₀)) 0 := by
  simpa only [smul_eq_mul, mul_one] using hasTimeAverage_cos_smul hω φ₀ (1 : ℝ)

/-- Scalar sine waves of nonzero frequency have zero Reynolds time average. -/
theorem hasTimeAverage_sin {ω : ℝ} (hω : ω ≠ 0) (φ₀ : ℝ) :
    HasTimeAverage (fun t ↦ Real.sin (ω * t + φ₀)) 0 := by
  simpa only [smul_eq_mul, mul_one] using hasTimeAverage_sin_smul hω φ₀ (1 : ℝ)

/-- Sharpness of `ω ≠ 0` in `hasTimeAverage_cos_smul`: at zero frequency `ω = 0`, the time average
equals `Real.cos φ₀ • A` (nonzero whenever `Real.cos φ₀ ≠ 0` and `A ≠ 0`). -/
theorem hasTimeAverage_cos_zero_freq [CompleteSpace E] (φ₀ : ℝ) (A : E) :
    HasTimeAverage (fun t ↦ Real.cos (0 * t + φ₀) • A) (Real.cos φ₀ • A) := by
  simpa only [zero_mul, zero_add] using hasTimeAverage_const (Real.cos φ₀ • A)

/-- Multi-harmonic oscillation mean theorem: any quantity oscillating as a finite sum of nonzero
frequency cosine and sine harmonics around a constant undeformed fixed-shape buoy (FSB) baseline
`F_FSB` has Reynolds time average equal to `F_FSB`. -/
theorem hasTimeAverage_fsb_add_harmonic_sum [CompleteSpace E] {ι : Type*}
    (F_FSB : E) (s : Finset ι) (ω : ι → ℝ) (hω : ∀ k ∈ s, ω k ≠ 0)
    (φ₀ : ι → ℝ) (A B : ι → E) :
    HasTimeAverage
      (fun t ↦ F_FSB + ∑ k ∈ s,
        (Real.cos (ω k * t + φ₀ k) • A k + Real.sin (ω k * t + φ₀ k) • B k))
      F_FSB := by
  have hcos_cont : ∀ k : ι, Continuous (fun t : ℝ ↦ Real.cos (ω k * t + φ₀ k) • A k) :=
    fun k ↦ (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).smul continuous_const
  have hsin_cont : ∀ k : ι, Continuous (fun t : ℝ ↦ Real.sin (ω k * t + φ₀ k) • B k) :=
    fun k ↦ (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add
      continuous_const)).smul continuous_const
  have hsum_zero :
      HasTimeAverage
        (fun t ↦ ∑ k ∈ s,
          (Real.cos (ω k * t + φ₀ k) • A k + Real.sin (ω k * t + φ₀ k) • B k))
        0 := by
    have h0 : (∑ _k ∈ s, (0 : E)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine HasTimeAverage.sum (fun k hk ↦ ?_) (fun k _ T _ ↦ ?_)
    · simpa only [add_zero] using
        (hasTimeAverage_cos_smul (hω k hk) (φ₀ k) (A k)).add
          (hasTimeAverage_sin_smul (hω k hk) (φ₀ k) (B k))
          (fun T _ ↦ (hcos_cont k).intervalIntegrable 0 T)
          (fun T _ ↦ (hsin_cont k).intervalIntegrable 0 T)
    · exact ((hcos_cont k).add (hsin_cont k)).intervalIntegrable 0 T
  have hsum_cont :
      Continuous (fun t : ℝ ↦ ∑ k ∈ s,
        (Real.cos (ω k * t + φ₀ k) • A k + Real.sin (ω k * t + φ₀ k) • B k)) :=
    continuous_finsetSum s fun k _ ↦ (hcos_cont k).add (hsin_cont k)
  simpa only [add_zero] using
    hasTimeAverage_const_add F_FSB hsum_zero (fun T _ ↦ hsum_cont.intervalIntegrable 0 T)

/-- Value form of `hasTimeAverage_fsb_add_harmonic_sum`: `timeAverage` of a baseline quantity plus
finite nonzero-frequency harmonic oscillations equals `F_FSB`. -/
theorem timeAverage_fsb_add_harmonic_sum [CompleteSpace E] {ι : Type*}
    (F_FSB : E) (s : Finset ι) (ω : ι → ℝ) (hω : ∀ k ∈ s, ω k ≠ 0)
    (φ₀ : ι → ℝ) (A B : ι → E) :
    timeAverage
      (fun t ↦ F_FSB + ∑ k ∈ s,
        (Real.cos (ω k * t + φ₀ k) • A k + Real.sin (ω k * t + φ₀ k) • B k)) =
      F_FSB :=
  (hasTimeAverage_fsb_add_harmonic_sum F_FSB s ω hω φ₀ A B).timeAverage_eq

/-- Matrix specialization of the harmonic-oscillation mean theorem on `(N + 1) × (N + 1)`
generalized hydrodynamic coefficient matrices: when each mode oscillates harmonically with nonzero
frequency around the initial undeformed FSB matrix `M_FSB`, the Reynolds mean equals `M_FSB`. -/
theorem hasTimeAverage_fsb_matrix_add_harmonic_sum {N : ℕ} {ι : Type*}
    (M_FSB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (s : Finset ι)
    (ω : ι → ℝ) (hω : ∀ k ∈ s, ω k ≠ 0) (φ₀ : ι → ℝ)
    (A B : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasTimeAverage
      (fun t ↦ M_FSB + ∑ k ∈ s,
        (Real.cos (ω k * t + φ₀ k) • A k + Real.sin (ω k * t + φ₀ k) • B k))
      M_FSB :=
  hasTimeAverage_fsb_add_harmonic_sum M_FSB s ω hω φ₀ A B

end HarmonicOscillation

/-! ### 5. Averaged Hydrodynamic Forces & One-Way FSI Equations of Motion -/

section AveragedHydroForces

/-- Generalized averaged irregular-wave excitation force vector
`Q̄^ext_k(t) = ∑_{j=1}^{N_w} Re(Ex̄_k(ω_j) η_j exp(i (ω_j t + φ̂_j)))`. -/
def averagedIrregularExcitation {d N_w : ℕ} (barEx : Fin N_w → Fin d → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun k ↦ ∑ j : Fin N_w,
    ((barEx j k * (η_amp j : ℂ) *
      Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re)

theorem averagedIrregularExcitation_def {d N_w : ℕ} (barEx : Fin N_w → Fin d → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) :
    averagedIrregularExcitation barEx η_amp ω φ_hat =
      fun t k ↦ ∑ j : Fin N_w,
        ((barEx j k * (η_amp j : ℂ) *
          Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re) :=
  rfl

@[simp]
theorem averagedIrregularExcitation_apply {d N_w : ℕ} (barEx : Fin N_w → Fin d → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) (k : Fin d) :
    averagedIrregularExcitation barEx η_amp ω φ_hat t k =
      ∑ j : Fin N_w,
        ((barEx j k * (η_amp j : ℂ) *
          Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ))).re) :=
  rfl

@[simp]
theorem averagedIrregularExcitation_zero_amp {d N_w : ℕ} (barEx : Fin N_w → Fin d → ℂ)
    (ω φ_hat : Fin N_w → ℝ) (t : ℝ) :
    averagedIrregularExcitation barEx 0 ω φ_hat t = 0 := by
  ext k
  simp [averagedIrregularExcitation_apply]

/-- Real trigonometric expansion of `averagedIrregularExcitation` via Euler's formula. -/
theorem averagedIrregularExcitation_eq_sum_trig {d N_w : ℕ} (barEx : Fin N_w → Fin d → ℂ)
    (η_amp ω φ_hat : Fin N_w → ℝ) (t : ℝ) (k : Fin d) :
    averagedIrregularExcitation barEx η_amp ω φ_hat t k =
      ∑ j : Fin N_w,
        (Real.cos (ω j * t + φ_hat j) * ((barEx j k).re * η_amp j) +
          Real.sin (ω j * t + φ_hat j) * (-(barEx j k).im * η_amp j)) := by
  rw [averagedIrregularExcitation_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * ((ω j * t + φ_hat j : ℝ) : ℂ)) =
        (Real.cos (ω j * t + φ_hat j) : ℂ) +
          (Real.sin (ω j * t + φ_hat j) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp
  rw [hexp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, zero_add, mul_one]
  ring

/-- When all irregular-wave component frequencies are nonzero (`∀ j, ω j ≠ 0`), the generalized
averaged irregular-wave excitation force `averagedIrregularExcitation` has zero Reynolds time
average. -/
theorem hasTimeAverage_averagedIrregularExcitation {d N_w : ℕ}
    (barEx : Fin N_w → Fin d → ℂ) (η_amp ω φ_hat : Fin N_w → ℝ)
    (hω : ∀ j : Fin N_w, ω j ≠ 0) :
    HasTimeAverage (averagedIrregularExcitation barEx η_amp ω φ_hat) 0 := by
  have hEq :
      averagedIrregularExcitation barEx η_amp ω φ_hat =
        fun t ↦ (0 : Fin d → ℝ) + ∑ j : Fin N_w,
          (Real.cos (ω j * t + φ_hat j) • (fun k ↦ (barEx j k).re * η_amp j) +
            Real.sin (ω j * t + φ_hat j) • (fun k ↦ -(barEx j k).im * η_amp j)) := by
    ext t k
    rw [averagedIrregularExcitation_eq_sum_trig]
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hEq]
  exact hasTimeAverage_fsb_add_harmonic_sum 0 Finset.univ ω (fun j _ ↦ hω j) φ_hat
    (fun j k ↦ (barEx j k).re * η_amp j) (fun j k ↦ -(barEx j k).im * η_amp j)

/-- Continuous averaged generalized radiation convolution force
`Q̄^rad(t) = -∑_{i=1}^{m_panels} ∫_0^t K̄_i(t - τ) ẋ(τ) dτ`. -/
def averagedRadiationConv {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  -∑ i : Fin m_panels, ∫ τ in (0 : ℝ)..t, barK i (t - τ) *ᵥ dx τ

theorem averagedRadiationConv_def {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) :
    averagedRadiationConv barK dx =
      fun t ↦ -∑ i : Fin m_panels, ∫ τ in (0 : ℝ)..t, barK i (t - τ) *ᵥ dx τ :=
  rfl

@[simp]
theorem averagedRadiationConv_at_zero {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) :
    averagedRadiationConv barK dx 0 = 0 := by
  simp [averagedRadiationConv_def]

@[simp]
theorem averagedRadiationConv_zero_vel {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    averagedRadiationConv barK 0 t = 0 := by
  simp [averagedRadiationConv_def]

/-- Discrete Riemann-sum approximation to the averaged generalized radiation force
`Q̄^rad(t) ≈ -∑_{i=1}^{m_panels} ∑_{k=0}^{n_steps - 1} Δt • (K̄_i(t - k Δt) ẋ(k Δt))`. -/
def averagedRadiationDiscrete {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (n_steps : ℕ) (Δt t : ℝ) : Fin d → ℝ :=
  -∑ i : Fin m_panels, ∑ k ∈ Finset.range n_steps,
    Δt • (barK i (t - (k : ℝ) * Δt) *ᵥ dx ((k : ℝ) * Δt))

theorem averagedRadiationDiscrete_def {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (n_steps : ℕ) (Δt t : ℝ) :
    averagedRadiationDiscrete barK dx n_steps Δt t =
      -∑ i : Fin m_panels, ∑ k ∈ Finset.range n_steps,
        Δt • (barK i (t - (k : ℝ) * Δt) *ᵥ dx ((k : ℝ) * Δt)) :=
  rfl

@[simp]
theorem averagedRadiationDiscrete_apply {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (n_steps : ℕ) (Δt t : ℝ) (j : Fin d) :
    averagedRadiationDiscrete barK dx n_steps Δt t j =
      -∑ i : Fin m_panels, ∑ k ∈ Finset.range n_steps,
        Δt * (barK i (t - (k : ℝ) * Δt) *ᵥ dx ((k : ℝ) * Δt)) j := by
  simp [averagedRadiationDiscrete_def, Finset.sum_apply, smul_eq_mul]

@[simp]
theorem averagedRadiationDiscrete_zero_steps {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (Δt t : ℝ) :
    averagedRadiationDiscrete barK dx 0 Δt t = 0 := by
  simp [averagedRadiationDiscrete_def]

@[simp]
theorem averagedRadiationDiscrete_zero_step_size {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (n_steps : ℕ) (t : ℝ) :
    averagedRadiationDiscrete barK dx n_steps 0 t = 0 := by
  simp [averagedRadiationDiscrete_def]

@[simp]
theorem averagedRadiationDiscrete_zero_vel {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n_steps : ℕ) (Δt t : ℝ) :
    averagedRadiationDiscrete barK 0 n_steps Δt t = 0 := by
  simp [averagedRadiationDiscrete_def]

private lemma tendsto_left_riemann_sum_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (t / (n : ℝ)) • g ((k : ℝ) * (t / (n : ℝ))))
      atTop (𝓝 (∫ τ in (0 : ℝ)..t, g τ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεt : 0 < ε / (2 * t) := div_pos hε (by positivity)
  have huc : UniformContinuousOn g (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) hεt
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1))
  set h : ℝ := t / (n : ℝ)
  have hh_pos : 0 < h := div_pos ht_pos hn_pos
  have hh_lt : h < δ := by
    have hgt : t / δ < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
    have ht_lt : t < δ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hgt]
    exact (div_lt_iff₀ hn_pos).mpr ht_lt
  have hadj :
      ∑ k ∈ Finset.range n, ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g τ =
        ∫ τ in (0 : ℝ)..t, g τ := by
    have hsum_adj :=
      intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) * h) (n := n) (μ := volume)
        (fun k _ ↦ hg.intervalIntegrable _ _)
    have hstart : ((0 : ℕ) : ℝ) * h = 0 := by simp
    have hend : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
    simpa only [hstart, hend] using hsum_adj
  have hriem :
      ∑ k ∈ Finset.range n, h • g ((k : ℝ) * h) =
        ∑ k ∈ Finset.range n,
          ∫ _τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one]
    have hstep : ((k : ℝ) + 1) * h - (k : ℝ) * h = h := by ring
    rw [hstep]
  rw [dist_eq_norm, hriem, ← hadj, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.range n,
        ‖(∫ _τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h)) -
            ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g τ‖ ≤
          (ε / (2 * t)) * h := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hk_le : (k + 1 : ℕ) ≤ n := Nat.succ_le_of_lt hk_lt
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
    have hab : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hh_pos.le
    have hstep_abs : |((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h| = h := by
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : ((k : ℝ) + 1) * h - (k : ℝ) * h = h := by ring
      rw [h1, abs_of_pos hh_pos]
    calc
      ‖∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), (g ((k : ℝ) * h) - g τ)‖
        ≤ (ε / (2 * t)) * |((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          rw [Set.uIoc_of_le hab] at hτ
          have hkh_Icc : (k : ℝ) * h ∈ Set.Icc 0 t := by
            refine ⟨by positivity, ?_⟩
            calc
              (k : ℝ) * h ≤ (n : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hh_pos.le
              _ = t := mul_div_cancel₀ t hn_pos.ne'
          have hτ_Icc : τ ∈ Set.Icc 0 t := by
            refine ⟨le_trans hkh_Icc.1 hτ.1.le, ?_⟩
            calc
              τ ≤ ((k + 1 : ℕ) : ℝ) * h := hτ.2
              _ ≤ (n : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_pos.le
              _ = t := mul_div_cancel₀ t hn_pos.ne'
          have hdist : dist ((k : ℝ) * h) τ < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hτ.1)]
            have hsub_le : τ - (k : ℝ) * h ≤ h := by
              have h2 : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by
                rw [Nat.cast_add, Nat.cast_one]; ring
              linarith [hτ.2]
            exact lt_of_le_of_lt hsub_le hh_lt
          rw [← dist_eq_norm]
          exact (hδ ((k : ℝ) * h) hkh_Icc τ hτ_Icc hdist).le
      _ = (ε / (2 * t)) * h := by rw [hstep_abs]
  calc
    ‖∑ k ∈ Finset.range n,
        ((∫ _τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h)) -
          ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g τ)‖
      ≤ ∑ k ∈ Finset.range n,
          ‖(∫ _τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g ((k : ℝ) * h)) -
            ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g τ‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (ε / (2 * t)) * h := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((ε / (2 * t)) * h) := by simp
    _ = ε / 2 := by
        have hnh : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
        calc
          (n : ℝ) * ((ε / (2 * t)) * h) = (ε / (2 * t)) * ((n : ℝ) * h) := by ring
          _ = (ε / (2 * t)) * t := by rw [hnh]
          _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-- Convergence of the discrete radiation memory force `averagedRadiationDiscrete` to the
continuous Cummins convolution `averagedRadiationConv` on `[0, t]` under uniform step size
`Δt = t / n` as `n → +∞`. -/
theorem tendsto_averagedRadiationDiscrete_averagedRadiationConv {m_panels d : ℕ}
    (barK : Fin m_panels → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ)
    (hbarK : ∀ (i : Fin m_panels) (r s : Fin d), Continuous (fun u ↦ barK i u r s))
    (hdx : Continuous dx) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ averagedRadiationDiscrete barK dx n (t / (n : ℝ)) t)
      atTop (𝓝 (averagedRadiationConv barK dx t)) := by
  simp only [averagedRadiationDiscrete_def, averagedRadiationConv_def]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦ ?_).neg
  have hg_cont : Continuous (fun τ : ℝ ↦ barK i (t - τ) *ᵥ dx τ) := by
    rw [continuous_pi_iff]
    intro r
    simp only [mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun s _ ↦ ?_
    have hshift : Continuous (fun τ : ℝ ↦ t - τ) := continuous_const.sub continuous_id
    exact ((hbarK i r s).comp hshift).mul ((continuous_apply s).comp hdx)
  exact tendsto_left_riemann_sum_of_continuous hg_cont ht

end AveragedHydroForces

section OneWayFSI

/-- One-way FSI equation of motion for regular waves: `x` has velocity `dx` and acceleration `ddx`
coordinatewise on `ℝ`, satisfying
`(M + M̄_∞) ẍ + (D + D̄_r) ẋ + (K + K̄_h) x = Q̄^c + Q̄^ext + Q^pto`. -/
def SatisfiesOneWayFSIRegular {d : ℕ}
    (M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
  (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
  (∀ t : ℝ,
    (M + barM_inf) *ᵥ ddx t + (D + barD_r) *ᵥ dx t + (K + barK_h) *ᵥ x t =
      barQ_c t + barQ_ext t + Q_pto t)

theorem satisfiesOneWayFSIRegular_def {d : ℕ}
    (M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx =
      ((∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
        (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
        (∀ t : ℝ,
          (M + barM_inf) *ᵥ ddx t + (D + barD_r) *ᵥ dx t + (K + barK_h) *ᵥ x t =
            barQ_c t + barQ_ext t + Q_pto t)) :=
  rfl

theorem satisfiesOneWayFSIRegular_iff {d : ℕ}
    {M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ} :
    SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx ↔
      (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
      (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
      (∀ t : ℝ,
        (M + barM_inf) *ᵥ ddx t + (D + barD_r) *ᵥ dx t + (K + barK_h) *ᵥ x t =
          barQ_c t + barQ_ext t + Q_pto t) :=
  Iff.rfl

theorem SatisfiesOneWayFSIRegular.hasDerivAt_pos {d : ℕ}
    {M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx)
    (t : ℝ) (k : Fin d) :
    HasDerivAt (fun s ↦ x s k) (dx t k) t :=
  h.1 t k

theorem SatisfiesOneWayFSIRegular.hasDerivAt_vel {d : ℕ}
    {M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx)
    (t : ℝ) (k : Fin d) :
    HasDerivAt (fun s ↦ dx s k) (ddx t k) t :=
  h.2.1 t k

theorem SatisfiesOneWayFSIRegular.eom {d : ℕ}
    {M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx)
    (t : ℝ) :
    (M + barM_inf) *ᵥ ddx t + (D + barD_r) *ᵥ dx t + (K + barK_h) *ᵥ x t =
      barQ_c t + barQ_ext t + Q_pto t :=
  h.2.2 t

/-- One-way FSI equation of motion for irregular waves: `x` has velocity `dx` and acceleration
`ddx` coordinatewise on `ℝ`, and
`(M + M̄_∞) ẍ + D ẋ + (K + K̄_h) x = Q̄^c + Q̄^ext + Q̄^rad + Q^pto`. -/
def SatisfiesOneWayFSIIrregular {d : ℕ}
    (M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
  (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
  (∀ t : ℝ,
    (M + barM_inf) *ᵥ ddx t + D *ᵥ dx t + (K + barK_h) *ᵥ x t =
      barQ_c t + barQ_ext t + barQ_rad t + Q_pto t)

theorem satisfiesOneWayFSIIrregular_def {d : ℕ}
    (M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesOneWayFSIIrregular M D K barM_inf barK_h barQ_c barQ_ext barQ_rad Q_pto x dx ddx =
      ((∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
        (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
        (∀ t : ℝ,
          (M + barM_inf) *ᵥ ddx t + D *ᵥ dx t + (K + barK_h) *ᵥ x t =
            barQ_c t + barQ_ext t + barQ_rad t + Q_pto t)) :=
  rfl

theorem satisfiesOneWayFSIIrregular_iff {d : ℕ}
    {M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ} :
    SatisfiesOneWayFSIIrregular M D K barM_inf barK_h barQ_c barQ_ext barQ_rad Q_pto x dx ddx ↔
      (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ x s k) (dx t k) t) ∧
      (∀ t : ℝ, ∀ k : Fin d, HasDerivAt (fun s ↦ dx s k) (ddx t k) t) ∧
      (∀ t : ℝ,
        (M + barM_inf) *ᵥ ddx t + D *ᵥ dx t + (K + barK_h) *ᵥ x t =
          barQ_c t + barQ_ext t + barQ_rad t + Q_pto t) :=
  Iff.rfl

theorem SatisfiesOneWayFSIIrregular.hasDerivAt_pos {d : ℕ}
    {M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIIrregular M D K barM_inf barK_h barQ_c barQ_ext barQ_rad Q_pto x dx ddx)
    (t : ℝ) (k : Fin d) :
    HasDerivAt (fun s ↦ x s k) (dx t k) t :=
  h.1 t k

theorem SatisfiesOneWayFSIIrregular.hasDerivAt_vel {d : ℕ}
    {M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIIrregular M D K barM_inf barK_h barQ_c barQ_ext barQ_rad Q_pto x dx ddx)
    (t : ℝ) (k : Fin d) :
    HasDerivAt (fun s ↦ dx s k) (ddx t k) t :=
  h.2.1 t k

theorem SatisfiesOneWayFSIIrregular.eom {d : ℕ}
    {M D K barM_inf barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext barQ_rad Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIIrregular M D K barM_inf barK_h barQ_c barQ_ext barQ_rad Q_pto x dx ddx)
    (t : ℝ) :
    (M + barM_inf) *ᵥ ddx t + D *ᵥ dx t + (K + barK_h) *ᵥ x t =
      barQ_c t + barQ_ext t + barQ_rad t + Q_pto t :=
  h.2.2 t

/-- When the averaged radiation force takes the memoryless regular-wave form
`barQ_rad t = -(barD_r *ᵥ dx t)`, the irregular-wave one-way FSI equation is equivalent to the
regular-wave one-way FSI equation. -/
theorem satisfiesOneWayFSIIrregular_neg_mulVec_iff {d : ℕ}
    (M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ)
    (barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesOneWayFSIIrregular M D K barM_inf barK_h
        barQ_c barQ_ext (fun t ↦ -(barD_r *ᵥ dx t)) Q_pto x dx ddx ↔
      SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h
        barQ_c barQ_ext Q_pto x dx ddx := by
  rw [satisfiesOneWayFSIIrregular_iff, satisfiesOneWayFSIRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  constructor <;> intro h <;> ext k
  · have hk := congr_fun h k
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.neg_apply] at hk ⊢
    linarith
  · have hk := congr_fun h k
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.neg_apply] at hk ⊢
    linarith

private lemma hasDerivAt_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {u du : ℝ → Fin d → ℝ} {t : ℝ}
    (hu : ∀ k : Fin d, HasDerivAt (fun s ↦ u s k) (du t k) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (u s ⬝ᵥ (A *ᵥ u s)))
      (du t ⬝ᵥ (A *ᵥ u t)) t := by
  have hquad :
      (fun s ↦ (1 / 2 : ℝ) * (u s ⬝ᵥ (A *ᵥ u s))) =
        fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A i j * (u s i * u s j) := by
    ext s
    simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  rw [hquad]
  have hsum :
      HasDerivAt
        (fun s ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * (u s i * u s j))
        (∑ i : Fin d, ∑ j : Fin d, A i j * (du t i * u t j + u t i * du t j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hu i).mul (hu j)).const_mul (A i j)
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  have hsymm_sum :
      (∑ i : Fin d, ∑ j : Fin d, A i j * (u t i * du t j)) =
        ∑ i : Fin d, ∑ j : Fin d, A i j * (du t i * u t j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congr_fun₂ hA i j
    rw [hij]
    ring
  have hsplit :
      (∑ i : Fin d, ∑ j : Fin d, A i j * (du t i * u t j + u t i * du t j)) =
        2 * (du t ⬝ᵥ (A *ᵥ u t)) := by
    simp only [mul_add, Finset.sum_add_distrib, hsymm_sum, ← two_mul]
    simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  rw [hsplit]
  ring

/-- Mechanical energy-rate identity for the one-way regular-wave FSI equation: when the effective
mass `M + barM_inf` and stiffness `K + barK_h` are symmetric, the time derivative of the total
mechanical energy `1/2 ẋᵀ (M + M̄_∞) ẋ + 1/2 xᵀ (K + K̄_h) x` equals external/PTO/constraint power
minus effective damping dissipation `ẋᵀ (D + D̄_r) ẋ`. -/
theorem SatisfiesOneWayFSIRegular.hasDerivAt_mechanicalEnergy {d : ℕ}
    {M D K barM_inf barD_r barK_h : Matrix (Fin d) (Fin d) ℝ}
    {barQ_c barQ_ext Q_pto x dx ddx : ℝ → Fin d → ℝ}
    (h : SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h barQ_c barQ_ext Q_pto x dx ddx)
    (hM_symm : (M + barM_inf).IsSymm) (hK_symm : (K + barK_h).IsSymm) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (dx s ⬝ᵥ ((M + barM_inf) *ᵥ dx s)) +
        (1 / 2 : ℝ) * (x s ⬝ᵥ ((K + barK_h) *ᵥ x s)))
      (dx t ⬝ᵥ (barQ_c t + barQ_ext t + Q_pto t) - dx t ⬝ᵥ ((D + barD_r) *ᵥ dx t)) t := by
  have hkin := hasDerivAt_quadForm hM_symm (h.hasDerivAt_vel t)
  have hpot := hasDerivAt_quadForm hK_symm (h.hasDerivAt_pos t)
  convert hkin.add hpot using 1
  have hsymm_acc :
      ddx t ⬝ᵥ ((M + barM_inf) *ᵥ dx t) = dx t ⬝ᵥ ((M + barM_inf) *ᵥ ddx t) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (M + barM_inf) j i = (M + barM_inf) i j := by
      simpa [Matrix.transpose_apply] using congr_fun₂ hM_symm i j
    rw [hij]
    ring
  have heom :
      dx t ⬝ᵥ ((M + barM_inf) *ᵥ ddx t) + dx t ⬝ᵥ ((D + barD_r) *ᵥ dx t) +
        dx t ⬝ᵥ ((K + barK_h) *ᵥ x t) =
        dx t ⬝ᵥ (barQ_c t + barQ_ext t + Q_pto t) := by
    rw [← dotProduct_add, ← dotProduct_add, h.eom t]
  linarith

/-- Non-degenerate intended-domain existence witness for `SatisfiesOneWayFSIRegular` on `N + 1`
degrees of freedom (1 heave mode + `N` Rayleigh-Ritz shell modes): for any `N : ℕ`, positive mass
`0 < m`, positive structural stiffness `0 < k_s`, nonnegative damping `0 ≤ d_s`, passive PTO
damping `0 ≤ c_pto`, and nonzero wave frequency `ω ≠ 0`, there exist positive-definite diagonal
structural mass/stiffness matrices, passive heave PTO forcing, harmonic wave excitation forcing,
and a smooth nonzero oscillatory trajectory `x` satisfying `SatisfiesOneWayFSIRegular`. -/
theorem exists_nonzero_harmonic_satisfiesOneWayFSIRegular (N : ℕ)
    {m k_s d_s c_pto ω : ℝ} (hm : 0 < m) (hk : 0 < k_s) (hd : 0 ≤ d_s)
    (hc : 0 ≤ c_pto) (hω : ω ≠ 0) :
    ∃ (M D K barM_inf barD_r barK_h : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
      (barQ_ext Q_pto x dx ddx : ℝ → Fin (N + 1) → ℝ),
      M.PosDef ∧ K.PosDef ∧ D.PosSemidef ∧
      (x 0 ≠ 0) ∧
      HasTimeAverage barQ_ext 0 ∧
      (∀ t : ℝ, Q_pto t = Pi.single 0 (-c_pto * dx t 0)) ∧
      (∀ t : ℝ, dx t ⬝ᵥ Q_pto t ≤ 0) ∧
      SatisfiesOneWayFSIRegular M D K barM_inf barD_r barK_h 0 barQ_ext Q_pto x dx ddx := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun _ ↦ m)
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun _ ↦ d_s)
  let K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun _ ↦ k_s)
  let v₀ : Fin (N + 1) → ℝ := fun _ ↦ 1
  let x : ℝ → Fin (N + 1) → ℝ := fun t k ↦ Real.cos (ω * t) * v₀ k
  let dx : ℝ → Fin (N + 1) → ℝ := fun t k ↦ -ω * Real.sin (ω * t) * v₀ k
  let ddx : ℝ → Fin (N + 1) → ℝ := fun t k ↦ -(ω ^ 2) * Real.cos (ω * t) * v₀ k
  let Q_pto : ℝ → Fin (N + 1) → ℝ := fun t ↦ Pi.single 0 (-c_pto * dx t 0)
  let barQ_ext : ℝ → Fin (N + 1) → ℝ :=
    fun t ↦ (M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t) - Q_pto t
  refine ⟨M, D, K, 0, 0, 0, barQ_ext, Q_pto, x, dx, ddx,
    Matrix.posDef_diagonal_iff.mpr (fun _ ↦ hm),
    Matrix.posDef_diagonal_iff.mpr (fun _ ↦ hk),
    Matrix.posSemidef_diagonal_iff.mpr (fun _ ↦ hd), ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro hx0
    have h0 : x 0 0 = 0 := congr_fun hx0 0
    simp [x, v₀] at h0
  · have hbarQ_eq :
        barQ_ext = fun t ↦
          Real.cos (ω * t + 0) • (fun _ : Fin (N + 1) ↦ (k_s - m * ω ^ 2)) +
          Real.sin (ω * t + 0) •
            (fun k : Fin (N + 1) ↦ -ω * d_s - if k = 0 then c_pto * ω else 0) := by
      ext t k
      simp only [barQ_ext, M, D, K, x, dx, ddx, Q_pto, v₀, Matrix.mulVec_diagonal,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_zero]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Pi.single_eq_same, ↓reduceIte]
        ring
      · simp only [Pi.single_eq_of_ne hk0, hk0, ↓reduceIte]
        ring
    rw [hbarQ_eq]
    have hcos_cont :
        Continuous (fun t : ℝ ↦
          Real.cos (ω * t + 0) • (fun _ : Fin (N + 1) ↦ k_s - m * ω ^ 2)) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const
    have hsin_cont :
        Continuous (fun t : ℝ ↦
          Real.sin (ω * t + 0) •
            (fun k : Fin (N + 1) ↦ -ω * d_s - if k = 0 then c_pto * ω else 0)) :=
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add
        continuous_const)).smul continuous_const
    simpa only [add_zero] using
      (hasTimeAverage_cos_smul hω 0 _).add (hasTimeAverage_sin_smul hω 0 _)
        (fun T _ ↦ hcos_cont.intervalIntegrable 0 T)
        (fun T _ ↦ hsin_cont.intervalIntegrable 0 T)
  · intro t
    simp only [Q_pto, dotProduct_single]
    have hnonneg : 0 ≤ dx t 0 * (c_pto * dx t 0) := by
      have hsq : dx t 0 * (c_pto * dx t 0) = c_pto * (dx t 0) ^ 2 := by ring
      rw [hsq]
      positivity
    linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro t k
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) (0 * t + ω * 1) t :=
        (hasDerivAt_const t ω).mul (hasDerivAt_id t)
      convert h1.cos.mul_const (v₀ k) using 1
      simp only [dx]
      ring
    · intro t k
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) (0 * t + ω * 1) t :=
        (hasDerivAt_const t ω).mul (hasDerivAt_id t)
      convert (h1.sin.const_mul (-ω)).mul_const (v₀ k) using 1
      simp only [ddx]
      ring
    · intro t
      simp only [barQ_ext, add_zero, Pi.zero_apply]
      abel

end OneWayFSI

end Papers.arxiv_2210_17297
