module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Martin Horvat, Gregor Kosec,
   "Dynamic mode decomposition as an analysis tool for time-dependent partial differential
   equations", arXiv:2203.04728 (v1), https://arxiv.org/abs/2203.04728 (DOI:
   10.23919/SpliTech55088.2022.9854243). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_04728.ExactDMD
public import Papers.arxiv_2203_04728.NonNewtonianConvection
public import Papers.arxiv_2203_04728.VibratingMembrane

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# End-to-End Exact DMD Modal Recovery for Vibrating Membrane and Non-Newtonian Convection Benchmarks

This module formalizes under standard Lean axioms the end-to-end spectral, rank, and PDE
synthesis connecting Exact Dynamic Mode Decomposition (`Papers.arxiv_2203_04728.ExactDMD`) to the
two partial differential equation benchmarks of M. Rot, M. Horvat, and G. Kosec, *Dynamic mode
decomposition as an analysis tool for time-dependent partial differential equations*
(`arXiv:2203.04728v1`):

1. **Exact DMD spectral and Hankel-rank recovery of 2D damped and undamped membrane modes**:
   discrete-time modal eigenvalues `Papers.arxiv_2203_04728.membraneDiscreteEigenval`, exact
   modulus
   trichotomy (`< 1`, `= 1`, `> 1`) characterizing positive, zero, and negative damping `γ`,
   Nyquist-bounded cyclic frequency recovery via `Papers.arxiv_2203_04728.dmdFrequency`,
   space-time
   snapshot sampling `Papers.arxiv_2203_04728.sampledMembraneModalTrajectory` with exact
   complex-conjugate
   two-exponential decomposition, Hankel delay-stacking rank `= 2` vs. unstacked standing-wave rank
   `≤ 1`, real companion delay-coordinate eigenpair recovery via
   `Papers.arxiv_2203_04728.firstBlockProj`,
   and end-to-end instantiation on the undamped (`γ = 0`) and strongly damped (`γ = 1`) unit-square
   membrane benchmark at `c = 1`, `Δt = 1 / 100`, `m = 10`, and `990` stacked columns.
2. **DMD frequency-power spectrum and mode-power filtering of spurious modes**:
   `Papers.arxiv_2203_04728.dmdSpectrumPoint`, power-thresholded mode selection
   `Papers.arxiv_2203_04728.highPowerModes`, strict mode-power separation between unit-modulus
   physical
   modes and weak spurious modes, and a concrete three-mode square-membrane witness exhibiting
   frequency-index shift prior to filtering and exact physical frequency alignment after filtering.
3. **Stationary vs. oscillatory non-Newtonian Boussinesq natural convection DMD regimes**:
   rank-`1` compact SVD (`Papers.arxiv_2203_04728.stationaryLeftSingular`,
   `Papers.arxiv_2203_04728.stationarySingularVal`,
   `Papers.arxiv_2203_04728.stationaryRightSingular`) and
   complete Exact DMD background-mode recovery (`\widetilde{A} = 1`, `\nu = 0`, positive Tu mode
   power `= ‖u₀‖₂`, and exact snapshot reconstruction `\Phi B = V₀`) for steady solutions of
   `Papers.arxiv_2203_04728.IsNonNewtonianBoussinesqSolutionOn` (instantiated on both
   shear-thinning `n = 3 / 5` and Newtonian `n = 1` stratified Couette–Boussinesq flows),
   together with exact Hankel rank `= 3` at stacking depth `m = 5` and `495` columns both on
   abstract single-profile background-plus-oscillatory sequences and directly on time-dependent
   oscillatory Couette–Boussinesq PDE solutions (`n = 3 / 5` and `n = 1`).

## Main declarations

- Membrane discrete eigenvalues & Exact DMD recovery:
  `Papers.arxiv_2203_04728.membraneDiscreteEigenval`,
  `Papers.arxiv_2203_04728.norm_membraneDiscreteEigenval`,
  `Papers.arxiv_2203_04728.norm_membraneDiscreteEigenval_lt_one_iff`,
  `Papers.arxiv_2203_04728.norm_membraneDiscreteEigenval_eq_one_iff`,
  `Papers.arxiv_2203_04728.one_lt_norm_membraneDiscreteEigenval_iff`,
  `Papers.arxiv_2203_04728.dmdFrequency_membraneDiscreteEigenval`,
  `Papers.arxiv_2203_04728.dmdFrequency_star_membraneDiscreteEigenval`,
  `Papers.arxiv_2203_04728.dmdFrequency_membraneDiscreteEigenval_zero_damp`,
  `Papers.arxiv_2203_04728.sampledMembraneModalTrajectory`,
  `Papers.arxiv_2203_04728.sampledMembraneModalTrajectory_eq_two_exp`,
  `Papers.arxiv_2203_04728.rank_snapshotWindow_sampledMembraneModalTrajectory_le_one`,
  `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two`,
  `Papers.arxiv_2203_04728.membraneDelayTransitionMatrix`,
  `Papers.arxiv_2203_04728.isLinearTrajectory_and_eigenpair_membraneDelayTransitionMatrix`,
  `Papers.arxiv_2203_04728.membrane_benchmark_undamped_and_damped_one_one`.
- DMD spectrum & mode-power spurious-mode filtering:
  `Papers.arxiv_2203_04728.dmdSpectrumPoint`, `Papers.arxiv_2203_04728.highPowerModes`,
  `Papers.arxiv_2203_04728.dmdModePower_expMatrix_eq_of_norm_eq_one`,
  `Papers.arxiv_2203_04728.dmdModePower_expMatrix_le_of_norm_le_one`,
  `Papers.arxiv_2203_04728.spurious_mode_power_separation_and_filter`,
  `Papers.arxiv_2203_04728.exists_three_mode_spurious_shift_and_power_filter`.
- Stationary & oscillatory non-Newtonian Boussinesq convection DMD regimes:
  `Papers.arxiv_2203_04728.stationaryLeftSingular`,
  `Papers.arxiv_2203_04728.stationarySingularVal`,
  `Papers.arxiv_2203_04728.stationaryRightSingular`,
  `Papers.arxiv_2203_04728.isCompactSVD_snapshotWindow_const`,
  `Papers.arxiv_2203_04728.stationary_trajectory_exactDMD`,
  `Papers.arxiv_2203_04728.stationary_boussinesq_exactDMD`,
  `Papers.arxiv_2203_04728.stationary_boussinesq_couette_shearThinning_and_newtonian`,
  `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_background_plus_oscillatory_eq_three`,
  `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_boussinesq_benchmark_eq_three`,
  `Papers.arxiv_2203_04728.oscillatory_boussinesq_hankel_rank_three`,
  `Papers.arxiv_2203_04728.oscillatory_boussinesq_couette_shearThinning_and_newtonian`.

## Source correspondence

- `conference_dmd.tex` (Section II, Eqs. `(2)`–`(9)` and Section III, Eqs. `(14)`–`(16)`):
  `membraneDiscreteEigenval`, `norm_membraneDiscreteEigenval`,
  `dmdFrequency_membraneDiscreteEigenval`, `sampledMembraneModalTrajectory`,
  `sampledMembraneModalTrajectory_eq_two_exp`,
  `rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two`,
  `isLinearTrajectory_and_eigenpair_membraneDelayTransitionMatrix`,
  `membrane_benchmark_undamped_and_damped_one_one`.
- Mode-power ordering, spurious-mode removal, and DMD spectrum (Section II.C, Eq. `(12)`):
  `dmdSpectrumPoint`, `highPowerModes`, `spurious_mode_power_separation_and_filter`,
  `exists_three_mode_spurious_shift_and_power_filter`.
- Non-Newtonian Boussinesq stationary and oscillatory DMD regimes (Section IV,
  Eqs. `(17)`–`(20)` and Section II.B, Eq. `(4)`):
  `stationary_trajectory_exactDMD`, `stationary_boussinesq_exactDMD`,
  `stationary_boussinesq_couette_shearThinning_and_newtonian`,
  `rank_stackedSnapshotMatrix_background_plus_oscillatory_eq_three`,
  `rank_stackedSnapshotMatrix_boussinesq_benchmark_eq_three`,
  `oscillatory_boussinesq_hankel_rank_three`,
  `oscillatory_boussinesq_couette_shearThinning_and_newtonian`.

## Formalization Notes

None beyond the foundational Exact DMD rank and consistency notes in
`Papers.arxiv_2203_04728.ExactDMD` and the Ostwald–de Waele Frobenius-norm exponent note in
`Papers.arxiv_2203_04728.NonNewtonianConvection`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2203_04728

/-! ### 1. Exact DMD Spectral & Hankel-Rank Recovery of 2D Membrane Modes -/

section MembraneSpectralRecovery

/-- Complex discrete-time eigenvalue
$\lambda_{m, n}^{(\gamma)}(\Delta t) =
\exp\bigl((-\gamma / 2 + 2\pi i\,\nu_{m, n}^{(\gamma)})\Delta t\bigr)$
of the $(m, n)$ damped square-membrane mode sampled at uniform time step `dt`. -/
@[expose] noncomputable def membraneDiscreteEigenval (c γ : ℝ) (m n : ℕ) (dt : ℝ) : ℂ :=
  Complex.exp (((-(γ / 2) : ℝ) + Complex.I * (2 * Real.pi * dampedEigenfreq c γ m n)) * (dt : ℂ))

theorem membraneDiscreteEigenval_def (c γ : ℝ) (m n : ℕ) (dt : ℝ) :
    membraneDiscreteEigenval c γ m n dt =
      Complex.exp
        (((-(γ / 2) : ℝ) + Complex.I * (2 * Real.pi * dampedEigenfreq c γ m n)) * (dt : ℂ)) := rfl

@[simp, grind =]
theorem membraneDiscreteEigenval_zero_right (c γ : ℝ) (m n : ℕ) :
    membraneDiscreteEigenval c γ m n 0 = 1 := by simp [membraneDiscreteEigenval_def]

/-- Every discrete-time membrane mode eigenvalue is nonzero. -/
theorem membraneDiscreteEigenval_ne_zero (c γ : ℝ) (m n : ℕ) (dt : ℝ) :
    membraneDiscreteEigenval c γ m n dt ≠ 0 := Complex.exp_ne_zero _

/-- Exact modulus identity $|\lambda_{m, n}^{(\gamma)}(\Delta t)| = e^{-(\gamma / 2)\Delta t}$
for the discrete-time membrane eigenvalue. -/
@[simp, grind =]
theorem norm_membraneDiscreteEigenval (c γ : ℝ) (m n : ℕ) (dt : ℝ) :
    ‖membraneDiscreteEigenval c γ m n dt‖ = Real.exp (-(γ / 2) * dt) := by
  rw [membraneDiscreteEigenval_def, Complex.norm_exp]
  congr 1; simp [Complex.mul_re, Complex.add_re]

/-- For positive sampling interval `0 < dt`, the discrete-time membrane eigenvalue lies strictly
inside the unit circle (`‖λ‖ < 1`, decaying mode) if and only if `0 < γ`. -/
theorem norm_membraneDiscreteEigenval_lt_one_iff {c γ : ℝ} {m n : ℕ} {dt : ℝ} (hdt : 0 < dt) :
    ‖membraneDiscreteEigenval c γ m n dt‖ < 1 ↔ 0 < γ := by
  rw [norm_membraneDiscreteEigenval, Real.exp_lt_one_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For positive sampling interval `0 < dt`, the discrete-time membrane eigenvalue lies on the unit
circle (`‖λ‖ = 1`, neutral undamped mode) if and only if `γ = 0`. -/
theorem norm_membraneDiscreteEigenval_eq_one_iff {c γ : ℝ} {m n : ℕ} {dt : ℝ} (hdt : 0 < dt) :
    ‖membraneDiscreteEigenval c γ m n dt‖ = 1 ↔ γ = 0 := by
  rw [norm_membraneDiscreteEigenval, Real.exp_eq_one_iff, mul_eq_zero, or_iff_left hdt.ne',
    neg_eq_zero, div_eq_zero_iff, or_iff_left two_ne_zero]

/-- For positive sampling interval `0 < dt`, the discrete-time membrane eigenvalue lies strictly
outside the unit circle (`1 < ‖λ‖`, amplifying mode) if and only if `γ < 0`. -/
theorem one_lt_norm_membraneDiscreteEigenval_iff {c γ : ℝ} {m n : ℕ} {dt : ℝ} (hdt : 0 < dt) :
    1 < ‖membraneDiscreteEigenval c γ m n dt‖ ↔ γ < 0 := by
  rw [norm_membraneDiscreteEigenval, Real.one_lt_exp_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- The damped cyclic eigenfrequency `dampedEigenfreq c γ m n` is unconditionally nonnegative. -/
theorem dampedEigenfreq_nonneg (c γ : ℝ) (m n : ℕ) : 0 ≤ dampedEigenfreq c γ m n := by
  rw [dampedEigenfreq_apply]; exact Real.sqrt_nonneg _

/-- At zero damping (`γ = 0`) and nonnegative wave speed `0 ≤ c`, `dampedEigenfreq c 0 m n`
coincides with the analytical undamped eigenfrequency `membraneEigenfreq c m n`. -/
theorem dampedEigenfreq_zero_damp {c : ℝ} (hc : 0 ≤ c) (m n : ℕ) :
    dampedEigenfreq c 0 m n = membraneEigenfreq c m n := by
  have hν : 0 ≤ membraneEigenfreq c m n := by rw [membraneEigenfreq_apply]; positivity
  rw [dampedEigenfreq_apply, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hν]

/-- **Exact DMD frequency recovery for damped membrane modes**: for `0 < dt` below the Nyquist
bound `2 * dampedEigenfreq c γ m n * dt ≤ 1`, `dmdFrequency` applied to `membraneDiscreteEigenval`
recovers `dampedEigenfreq c γ m n` exactly, independently of the damping decay factor. -/
theorem dmdFrequency_membraneDiscreteEigenval {c γ : ℝ} {m n : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (hnyq : 2 * dampedEigenfreq c γ m n * dt ≤ 1) :
    dmdFrequency (membraneDiscreteEigenval c γ m n dt) dt = dampedEigenfreq c γ m n := by
  have hnonneg : 0 ≤ dampedEigenfreq c γ m n := dampedEigenfreq_nonneg c γ m n
  have hlow : -1 < 2 * dampedEigenfreq c γ m n * dt := by nlinarith
  rw [membraneDiscreteEigenval_def]
  have hexp :
      Complex.exp
          (((-(γ / 2) : ℝ) + Complex.I * (2 * Real.pi * dampedEigenfreq c γ m n)) * (dt : ℂ)) =
        Complex.exp
          ((((-(γ / 2) : ℝ) : ℂ) +
            Complex.I * (2 * Real.pi * (dampedEigenfreq c γ m n : ℂ))) * (dt : ℂ)) := by
    push_cast; rfl
  rw [hexp]
  exact dmdFrequency_exp_of_nyquist hdt hlow hnyq

/-- **Conjugate DMD frequency recovery**: for `0 < dt` strictly below the Nyquist limit
`2 * dampedEigenfreq c γ m n * dt < 1`, the complex-conjugate eigenvalue
`star (membraneDiscreteEigenval c γ m n dt)` has cyclic DMD frequency
`-dampedEigenfreq c γ m n`. -/
theorem dmdFrequency_star_membraneDiscreteEigenval {c γ : ℝ} {m n : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (hnyq : 2 * dampedEigenfreq c γ m n * dt < 1) :
    dmdFrequency (star (membraneDiscreteEigenval c γ m n dt)) dt = -dampedEigenfreq c γ m n := by
  have hnonneg : 0 ≤ dampedEigenfreq c γ m n := dampedEigenfreq_nonneg c γ m n
  have hlow : -1 < 2 * (-dampedEigenfreq c γ m n) * dt := by linarith
  have hhigh : 2 * (-dampedEigenfreq c γ m n) * dt ≤ 1 := by nlinarith
  have hconj : star (membraneDiscreteEigenval c γ m n dt) =
      Complex.exp
        ((((-(γ / 2) : ℝ) : ℂ) +
          Complex.I * (2 * Real.pi * ((-dampedEigenfreq c γ m n : ℝ) : ℂ))) * (dt : ℂ)) := by
    rw [membraneDiscreteEigenval_def, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  rw [hconj]
  exact dmdFrequency_exp_of_nyquist hdt hlow hhigh

/-- When `0 < dt`, `0 < dampedEigenfreq c γ m n`, and `2 * dampedEigenfreq c γ m n * dt < 1`,
`membraneDiscreteEigenval c γ m n dt` and its complex conjugate are strictly distinct. -/
theorem membraneDiscreteEigenval_ne_star {c γ : ℝ} {m n : ℕ} {dt : ℝ}
    (hdt : 0 < dt) (hpos : 0 < dampedEigenfreq c γ m n)
    (hnyq : 2 * dampedEigenfreq c γ m n * dt < 1) :
    membraneDiscreteEigenval c γ m n dt ≠ star (membraneDiscreteEigenval c γ m n dt) := by
  intro heq
  have hf₁ := dmdFrequency_membraneDiscreteEigenval hdt hnyq.le
  have hf₂ := dmdFrequency_star_membraneDiscreteEigenval hdt hnyq
  rw [heq, hf₂] at hf₁; linarith

/-- **Undamped specialization (`γ = 0`)**: for `0 ≤ c`, `0 < dt`, and
`2 * membraneEigenfreq c m n * dt ≤ 1`, `dmdFrequency` of `membraneDiscreteEigenval c 0 m n dt`
equals the analytical undamped eigenfrequency `membraneEigenfreq c m n`. -/
theorem dmdFrequency_membraneDiscreteEigenval_zero_damp {c : ℝ} (hc : 0 ≤ c) {m n : ℕ}
    {dt : ℝ} (hdt : 0 < dt) (hnyq : 2 * membraneEigenfreq c m n * dt ≤ 1) :
    dmdFrequency (membraneDiscreteEigenval c 0 m n dt) dt = membraneEigenfreq c m n := by
  rw [← dampedEigenfreq_zero_damp hc m n] at hnyq ⊢
  exact dmdFrequency_membraneDiscreteEigenval hdt hnyq

/-- Uniform space-time snapshot trajectory obtained by sampling the real damped membrane modal wave
`dampedModalWave c γ m n a b` at times `t_k = k * dt` across a spatial node family
`nodes : M → EuclideanSpace ℝ (Fin 2)` and lifting values to `ℂ`. -/
@[expose] noncomputable def sampledMembraneModalTrajectory {M : Type*} (c γ : ℝ) (m n : ℕ)
    (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (p : M) : ℂ :=
  ((dampedModalWave c γ m n a b ((k : ℝ) * dt) (nodes p) : ℝ) : ℂ)

theorem sampledMembraneModalTrajectory_def {M : Type*} (c γ : ℝ) (m n : ℕ)
    (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2)) :
    sampledMembraneModalTrajectory c γ m n a b dt nodes =
      fun (k : ℕ) p ↦ ((dampedModalWave c γ m n a b ((k : ℝ) * dt) (nodes p) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem sampledMembraneModalTrajectory_apply {M : Type*} (c γ : ℝ) (m n : ℕ)
    (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (p : M) :
    sampledMembraneModalTrajectory c γ m n a b dt nodes k p =
      ((dampedModalWave c γ m n a b ((k : ℝ) * dt) (nodes p) : ℝ) : ℂ) := rfl

/-- **Exact complex-conjugate two-exponential decomposition** of the sampled damped membrane modal
trajectory: every standing-wave mode splits into a conjugate pair of discrete-time exponential
evolutions `(membraneDiscreteEigenval)^k` and `(star membraneDiscreteEigenval)^k` sharing the
spatial Dirichlet eigenmode `membraneEigenmode m n`. -/
theorem sampledMembraneModalTrajectory_eq_two_exp {M : Type*} (c γ : ℝ) (m n : ℕ)
    (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (p : M) :
    sampledMembraneModalTrajectory c γ m n a b dt nodes k p =
      ((((a : ℂ) - Complex.I * (b : ℂ)) / 2) * (membraneDiscreteEigenval c γ m n dt) ^ k +
        (((a : ℂ) + Complex.I * (b : ℂ)) / 2) *
          (star (membraneDiscreteEigenval c γ m n dt)) ^ k) *
        (membraneEigenmode m n (nodes p) : ℂ) := by
  let μ : ℝ := -(γ / 2)
  let θ : ℝ := 2 * Real.pi * dampedEigenfreq c γ m n * ((k : ℝ) * dt)
  have hpow : (membraneDiscreteEigenval c γ m n dt) ^ k =
      Complex.exp ((μ : ℂ) * ((k : ℂ) * (dt : ℂ))) *
        (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [membraneDiscreteEigenval_def, ← Complex.exp_nat_mul]
    have harg : (k : ℂ) *
        (((-(γ / 2) : ℝ) + Complex.I * (2 * Real.pi * dampedEigenfreq c γ m n)) * (dt : ℂ)) =
        (μ : ℂ) * ((k : ℂ) * (dt : ℂ)) + (θ : ℂ) * Complex.I := by
      simp only [μ, θ]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I]
  have hstar_pow : (star (membraneDiscreteEigenval c γ m n dt)) ^ k =
      Complex.exp ((μ : ℂ) * ((k : ℂ) * (dt : ℂ))) *
        (Complex.cos θ - Complex.sin θ * Complex.I) := by
    rw [← star_pow, hpow, RCLike.star_def, map_mul, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_ofReal,
      map_add, map_mul, ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [sampledMembraneModalTrajectory_apply, dampedModalWave_apply]
  change (((Real.exp (μ * ((k : ℝ) * dt)) *
      (a * Real.cos θ + b * Real.sin θ) * membraneEigenmode m n (nodes p)) : ℝ) : ℂ) = _
  push_cast
  rw [hpow, hstar_pow]
  have htrig :
      (((a : ℂ) - Complex.I * (b : ℂ)) / 2) * (Complex.cos θ + Complex.sin θ * Complex.I) +
        (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * (Complex.cos θ - Complex.sin θ * Complex.I) =
      (a : ℂ) * Complex.cos θ + (b : ℂ) * Complex.sin θ := by
    calc (((a : ℂ) - Complex.I * (b : ℂ)) / 2) * (Complex.cos θ + Complex.sin θ * Complex.I) +
          (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * (Complex.cos θ - Complex.sin θ * Complex.I)
        = (a : ℂ) * Complex.cos θ - (b : ℂ) * Complex.sin θ * Complex.I ^ 2 := by ring
      _ = (a : ℂ) * Complex.cos θ + (b : ℂ) * Complex.sin θ := by rw [Complex.I_sq]; ring
  calc Complex.exp ((μ : ℂ) * ((k : ℂ) * (dt : ℂ))) * (↑a * Complex.cos ↑θ + ↑b * Complex.sin ↑θ) *
        ↑(membraneEigenmode m n (nodes p))
      = Complex.exp ((μ : ℂ) * ((k : ℂ) * (dt : ℂ))) *
          ((((a : ℂ) - Complex.I * (b : ℂ)) / 2) * (Complex.cos θ + Complex.sin θ * Complex.I) +
            (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * (Complex.cos θ - Complex.sin θ * Complex.I)) *
          ↑(membraneEigenmode m n (nodes p)) := by rw [htrig]
    _ = _ := by ring

/-- Without time-delay stacking, any contiguous snapshot window of a single standing-wave membrane
mode `sampledMembraneModalTrajectory` collapses to rank at most `1`. -/
theorem rank_snapshotWindow_sampledMembraneModalTrajectory_le_one {M : Type*}
    (c γ : ℝ) (m n : ℕ) (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2)) (i numCols : ℕ) :
    (snapshotWindow (sampledMembraneModalTrajectory c γ m n a b dt nodes) i numCols).rank ≤ 1 := by
  let L₀ : Matrix M (Fin 1) ℂ := Matrix.of fun p _ ↦ (membraneEigenmode m n (nodes p) : ℂ)
  let R₀ : Matrix (Fin 1) (Fin numCols) ℂ := Matrix.of fun _ j ↦
    ((Real.exp (-(γ / 2) * (((i + j.val : ℕ) : ℝ) * dt)) *
      (a * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * (((i + j.val : ℕ) : ℝ) * dt)) +
        b * Real.sin (2 * Real.pi * dampedEigenfreq c γ m n * (((i + j.val : ℕ) : ℝ) * dt))) :
          ℝ) : ℂ)
  have hfac : snapshotWindow (sampledMembraneModalTrajectory c γ m n a b dt nodes) i numCols =
      L₀ * R₀ := by
    ext p j
    rw [snapshotWindow_apply, sampledMembraneModalTrajectory_apply, dampedModalWave_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
    simp only [L₀, R₀, Matrix.of_apply]; push_cast; ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left L₀ R₀).trans (L₀.rank_le_card_width.trans (by simp))

/-- **Hankel delay-stacking rank recovery for 2D damped and undamped membrane modes**: whenever
`(a, b) ≠ (0, 0)`, `0 < dt`, `0 < dampedEigenfreq c γ m n`,
`2 * dampedEigenfreq c γ m n * dt < 1`, at least one computational node lies off the nodal lines of
`membraneEigenmode m n`, `1 ≤ mStack`, and `2 ≤ numCols`, the unstacked snapshot window has rank
`≤ 1` while `stackedSnapshotMatrix` has exact rank `2`, resolving the conjugate modal pair. -/
theorem rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two {M : Type*}
    {c γ : ℝ} {m n : ℕ} {a b dt : ℝ} {nodes : M → EuclideanSpace ℝ (Fin 2)}
    (hab : (a, b) ≠ (0, 0)) (hdt : 0 < dt) (hpos : 0 < dampedEigenfreq c γ m n)
    (hnyq : 2 * dampedEigenfreq c γ m n * dt < 1)
    (hnode : ∃ p : M, membraneEigenmode m n (nodes p) ≠ 0)
    {mStack numCols : ℕ} (hm : 1 ≤ mStack) (hn : 2 ≤ numCols) :
    (snapshotWindow (sampledMembraneModalTrajectory c γ m n a b dt nodes) 0 numCols).rank ≤ 1 ∧
      (stackedSnapshotMatrix
        (sampledMembraneModalTrajectory c γ m n a b dt nodes) 0 mStack numCols).rank = 2 := by
  refine ⟨rank_snapshotWindow_sampledMembraneModalTrajectory_le_one c γ m n a b dt nodes 0 numCols,
    ?_⟩
  let u₀ : M → ℂ := fun p ↦ (membraneEigenmode m n (nodes p) : ℂ)
  let coeff : Fin 2 → ℂ :=
    ![((a : ℂ) - Complex.I * (b : ℂ)) / 2, ((a : ℂ) + Complex.I * (b : ℂ)) / 2]
  let lam : Fin 2 → ℂ :=
    ![membraneDiscreteEigenval c γ m n dt, star (membraneDiscreteEigenval c γ m n dt)]
  have hu₀ : u₀ ≠ 0 := by
    obtain ⟨p, hp⟩ := hnode
    exact Function.ne_iff.mpr ⟨p, Complex.ofReal_ne_zero.mpr hp⟩
  have hcoeff : ∀ q : Fin 2, coeff q ≠ 0 := by
    intro q; fin_cases q
    · intro h0
      have hmul : (a : ℂ) - Complex.I * (b : ℂ) = 0 := by simpa [coeff, div_eq_zero_iff] using h0
      have ha : a = 0 := by simpa using congrArg Complex.re hmul
      have hb : b = 0 := by simpa using congrArg Complex.im hmul
      exact hab (Prod.ext ha hb)
    · intro h0
      have hmul : (a : ℂ) + Complex.I * (b : ℂ) = 0 := by simpa [coeff, div_eq_zero_iff] using h0
      have ha : a = 0 := by simpa using congrArg Complex.re hmul
      have hb : b = 0 := by simpa using congrArg Complex.im hmul
      exact hab (Prod.ext ha hb)
  have hlam : Function.Injective lam := by
    have hne := membraneDiscreteEigenval_ne_star hdt hpos hnyq
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have htraj : sampledMembraneModalTrajectory c γ m n a b dt nodes =
      fun k p ↦ ∑ q : Fin 2, coeff q * (lam q) ^ k * u₀ p := by
    ext k p
    rw [sampledMembraneModalTrajectory_eq_two_exp, Fin.sum_univ_two]
    simp only [coeff, lam, u₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [htraj]
  exact rank_stackedSnapshotMatrix_sum_pow_eq hu₀ hcoeff hlam (by omega) hn

/-- Real block-companion transition matrix on Hankel delay coordinates `Fin (mStack + 1) × M`
governing one discrete time step `dt` of the `(m, n)` damped membrane mode via the two-term
characteristic recurrence
$v_{k + 2} = 2 e^{-(\gamma/2)\Delta t}\cos(2\pi \nu_{m, n}^{(\gamma)}\Delta t)\,v_{k + 1}
- e^{-\gamma \Delta t}\,v_k$. -/
@[expose] noncomputable def membraneDelayTransitionMatrix {M : Type*} [DecidableEq M]
    (c γ : ℝ) (m n : ℕ) (dt : ℝ) (mStack : ℕ) :
    Matrix (Fin (mStack + 1) × M) (Fin (mStack + 1) × M) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      if p.1.val < mStack then
        if q.1.val = p.1.val + 1 then 1 else 0
      else
        (if q.1.val = mStack then
          2 * Real.exp (-(γ / 2) * dt) * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * dt)
         else 0) +
        (if q.1.val = mStack - 1 then -Real.exp (-(γ * dt)) else 0)
    else 0

theorem membraneDelayTransitionMatrix_def {M : Type*} [DecidableEq M]
    (c γ : ℝ) (m n : ℕ) (dt : ℝ) (mStack : ℕ) :
    membraneDelayTransitionMatrix c γ m n dt mStack =
      Matrix.of fun (p q : Fin (mStack + 1) × M) ↦
        if p.2 = q.2 then
          if p.1.val < mStack then
            if q.1.val = p.1.val + 1 then 1 else 0
          else
            (if q.1.val = mStack then
              2 * Real.exp (-(γ / 2) * dt) * Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * dt)
             else 0) +
            (if q.1.val = mStack - 1 then -Real.exp (-(γ * dt)) else 0)
        else 0 := rfl

private lemma membraneDiscreteEigenval_add_star (c γ : ℝ) (m n : ℕ) (dt : ℝ) :
    membraneDiscreteEigenval c γ m n dt + star (membraneDiscreteEigenval c γ m n dt) =
      ((2 * Real.exp (-(γ / 2) * dt) *
        Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * dt) : ℝ) : ℂ) := by
  let μ : ℝ := -(γ / 2) * dt
  let θ : ℝ := 2 * Real.pi * dampedEigenfreq c γ m n * dt
  have hlam : membraneDiscreteEigenval c γ m n dt =
      Complex.exp (μ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [membraneDiscreteEigenval_def]
    have harg : ((-(γ / 2) : ℝ) + Complex.I * (2 * Real.pi * dampedEigenfreq c γ m n)) *
        (dt : ℂ) = (μ : ℂ) + (θ : ℂ) * Complex.I := by simp only [μ, θ]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I]
  have hstar : star (membraneDiscreteEigenval c γ m n dt) =
      Complex.exp (μ : ℂ) * (Complex.cos θ - Complex.sin θ * Complex.I) := by
    rw [hlam, RCLike.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_add,
      map_mul, ← Complex.cos_conj, ← Complex.sin_conj, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar, hlam]
  simp only [μ, θ]
  push_cast
  ring

private lemma membraneDiscreteEigenval_mul_star (c γ : ℝ) (m n : ℕ) (dt : ℝ) :
    membraneDiscreteEigenval c γ m n dt * star (membraneDiscreteEigenval c γ m n dt) =
      ((Real.exp (-(γ * dt)) : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj', norm_membraneDiscreteEigenval]
  push_cast
  rw [← Complex.exp_nat_mul]
  congr 1; ring

/-- **Delay-coordinate linear evolution and first-block spatial eigenmode recovery**: for
`1 ≤ mStack` on a finite node set `M`, the delay-stacked membrane trajectory evolves linearly under
`membraneDelayTransitionMatrix`, and the delay-lifted vector
`Φ (r, p) = λ ^ r.val * membraneEigenmode m n (nodes p)` and its conjugate `star Φ` are exact
eigenvectors whose leading `M`-entry projection `firstBlockProj` recovers the spatial Dirichlet
eigenmode `membraneEigenmode m n`. -/
theorem isLinearTrajectory_and_eigenpair_membraneDelayTransitionMatrix
    {M : Type*} [Fintype M] [DecidableEq M]
    (c γ : ℝ) (m n : ℕ) (a b dt : ℝ) (nodes : M → EuclideanSpace ℝ (Fin 2))
    {mStack : ℕ} (hm : 1 ≤ mStack) :
    let Â := (membraneDelayTransitionMatrix c γ m n dt mStack).map Complex.ofReal
    let lam := membraneDiscreteEigenval c γ m n dt
    let Φ : Fin (mStack + 1) × M → ℂ :=
      fun q ↦ lam ^ q.1.val * (membraneEigenmode m n (nodes q.2) : ℂ)
    (∀ (r : Fin mStack) (x : M) (w : Fin (mStack + 1) × M → ℂ),
      (Â *ᵥ w) (r.castSucc, x) = w (r.succ, x)) ∧
    IsLinearTrajectory Â
      (fun k q ↦ sampledMembraneModalTrajectory c γ m n a b dt nodes (k + q.1.val) q.2) ∧
    Â *ᵥ Φ = lam • Φ ∧
    Â *ᵥ star Φ = star lam • star Φ ∧
    firstBlockProj Φ = fun p ↦ (membraneEigenmode m n (nodes p) : ℂ) := by
  dsimp only
  set A := membraneDelayTransitionMatrix (M := M) c γ m n dt mStack
  set Â := A.map Complex.ofReal
  set lam := membraneDiscreteEigenval c γ m n dt
  set Φ : Fin (mStack + 1) × M → ℂ :=
    fun q ↦ lam ^ q.1.val * (membraneEigenmode m n (nodes q.2) : ℂ)
  let s₁ : ℝ := 2 * Real.exp (-(γ / 2) * dt) *
    Real.cos (2 * Real.pi * dampedEigenfreq c γ m n * dt)
  let s₀ : ℝ := -Real.exp (-(γ * dt))
  have hs₁ : (s₁ : ℂ) = lam + star lam := (membraneDiscreteEigenval_add_star c γ m n dt).symm
  have hs₀ : (s₀ : ℂ) = -(lam * star lam) := by
    dsimp only [s₀]; rw [Complex.ofReal_neg, membraneDiscreteEigenval_mul_star]
  have hmulVec : ∀ (w : Fin (mStack + 1) × M → ℂ) (r : Fin (mStack + 1)) (x : M),
      (Â *ᵥ w) (r, x) =
        if hlt : r.val < mStack then w (⟨r.val + 1, by omega⟩, x)
        else (s₁ : ℂ) * w (⟨mStack, by omega⟩, x) + (s₀ : ℂ) * w (⟨mStack - 1, by omega⟩, x) := by
    intro w r x
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsum_x : ∀ r' : Fin (mStack + 1),
        ∑ x' : M, Â (r, x) (r', x') * w (r', x') = Â (r, x) (r', x) * w (r', x) := fun r' ↦ by
      refine Finset.sum_eq_single x (fun x' _ hx' ↦ ?_) (fun hx ↦ absurd (Finset.mem_univ x) hx)
      simp [Â, A, membraneDelayTransitionMatrix_def, hx'.symm]
    simp_rw [hsum_x]
    split_ifs with hlt
    · let rNext : Fin (mStack + 1) := ⟨r.val + 1, by omega⟩
      rw [Finset.sum_eq_single rNext
        (fun r' _ hr' ↦ by
          have hval : r'.val ≠ r.val + 1 := fun heq ↦ hr' (Fin.ext heq)
          simp [Â, A, membraneDelayTransitionMatrix_def, hlt, hval])
        (fun hmem ↦ absurd (Finset.mem_univ rNext) hmem)]
      simp [rNext, Â, A, membraneDelayTransitionMatrix_def, hlt]
    · let rTop : Fin (mStack + 1) := ⟨mStack, by omega⟩
      let rPrev : Fin (mStack + 1) := ⟨mStack - 1, by omega⟩
      have hne_top_prev : rTop ≠ rPrev := fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp only [rTop, rPrev] at hv; omega
      have hterm : ∀ r' : Fin (mStack + 1),
          Â (r, x) (r', x) * w (r', x) =
            (if r' = rTop then (s₁ : ℂ) * w (rTop, x) else 0) +
              (if r' = rPrev then (s₀ : ℂ) * w (rPrev, x) else 0) := fun r' ↦ by
        have hr_top : (r'.val = mStack) ↔ r' = rTop :=
          ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        have hr_prev : (r'.val = mStack - 1) ↔ r' = rPrev :=
          ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        simp only [Â, A, membraneDelayTransitionMatrix_def, Matrix.map_apply, Matrix.of_apply,
          ↓reduceIte, hlt, hr_top, hr_prev, s₁, s₀]
        by_cases h1 : r' = rTop <;> by_cases h2 : r' = rPrev
        · exact absurd (h1.symm.trans h2) hne_top_prev
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [rTop, rPrev]
  have hshift : ∀ (r : Fin mStack) (x : M) (w : Fin (mStack + 1) × M → ℂ),
      (Â *ᵥ w) (r.castSucc, x) = w (r.succ, x) := fun r x w ↦ by
    have hlt : r.castSucc.val < mStack := by simp [Fin.val_castSucc]
    rw [hmulVec w r.castSucc x, dite_eq_left_of_eq_true (eq_true hlt)]; rfl
  have hrec_lam : ∀ k : ℕ, lam ^ (k + 2) = (s₁ : ℂ) * lam ^ (k + 1) + (s₀ : ℂ) * lam ^ k :=
    fun k ↦ by rw [hs₁, hs₀]; ring
  have hrec_star : ∀ k : ℕ,
      (star lam) ^ (k + 2) = (s₁ : ℂ) * (star lam) ^ (k + 1) + (s₀ : ℂ) * (star lam) ^ k :=
    fun k ↦ by rw [hs₁, hs₀]; ring
  have htraj : IsLinearTrajectory Â
      (fun k q ↦ sampledMembraneModalTrajectory c γ m n a b dt nodes (k + q.1.val) q.2) := by
    rw [isLinearTrajectory_iff]; intro k; ext ⟨r, x⟩
    rw [hmulVec _ r x]
    split_ifs with hlt
    · dsimp only
      rw [show k + 1 + r.val = k + (r.val + 1) by omega]
    · have hk1 : k + 1 + r.val = (k + (mStack - 1)) + 2 := by omega
      have hk_top : k + mStack = (k + (mStack - 1)) + 1 := by omega
      dsimp only
      rw [hk1, hk_top, sampledMembraneModalTrajectory_eq_two_exp,
        sampledMembraneModalTrajectory_eq_two_exp, sampledMembraneModalTrajectory_eq_two_exp,
        hrec_lam (k + (mStack - 1)), hrec_star (k + (mStack - 1))]
      ring
  have heig : Â *ᵥ Φ = lam • Φ := by
    ext ⟨r, x⟩
    rw [hmulVec Φ r x, Pi.smul_apply, smul_eq_mul]
    split_ifs with hlt
    · simp only [Φ, pow_succ']; ring
    · have hrm : r.val = mStack := by omega
      have hm_eq : mStack + 1 = (mStack - 1) + 2 := by omega
      have hm_top : mStack = (mStack - 1) + 1 := by omega
      simp only [Φ]
      calc (s₁ : ℂ) * (lam ^ mStack * ↑(membraneEigenmode m n (nodes x))) +
            (s₀ : ℂ) * (lam ^ (mStack - 1) * ↑(membraneEigenmode m n (nodes x)))
          = ((s₁ : ℂ) * lam ^ ((mStack - 1) + 1) + (s₀ : ℂ) * lam ^ (mStack - 1)) *
              ↑(membraneEigenmode m n (nodes x)) := by rw [← hm_top]; ring
        _ = lam ^ ((mStack - 1) + 2) * ↑(membraneEigenmode m n (nodes x)) := by
              rw [← hrec_lam (mStack - 1)]
        _ = lam * (lam ^ r.val * ↑(membraneEigenmode m n (nodes x))) := by
              rw [← hm_eq, hrm, pow_succ']; ring
  exact ⟨hshift, htraj, heig, map_ofReal_mulVec_star heig, by ext p; simp [Φ]⟩

/-- **End-to-end square-membrane benchmark synthesis** (`c = 1`, `dt = 1 / 100`, `mStack = 10`,
`numCols = 990`, mode `(1, 1)`, interior midpoint `(1 / 2, 1 / 2)`): for both zero damping
(`γ = 0`) and strong damping (`γ = 1`) and any nonzero initial modal amplitude `(a, b) ≠ (0, 0)`,
`dampedModalWave` is a classical solution of `IsDampedWaveSolutionOn unitSquareMembrane 1 γ`,
`dmdFrequency` recovers the exact analytical undamped and damped eigenfrequencies with `< 1%`
relative frequency shift between `γ = 1` and `γ = 0`, and Hankel delay stacking boosts the
snapshot rank from `≤ 1` to exact rank `2`. -/
theorem membrane_benchmark_undamped_and_damped_one_one {M : Type*}
    {nodes : M → EuclideanSpace ℝ (Fin 2)}
    (hnode : ∃ p : M, nodes p = WithLp.toLp 2 ![1 / 2, 1 / 2])
    {a b : ℝ} (hab : (a, b) ≠ (0, 0)) :
    WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∈ interior unitSquareMembrane ∧
      IsDampedWaveSolutionOn unitSquareMembrane 1 0 (dampedModalWave 1 0 1 1 a b) ∧
      IsDampedWaveSolutionOn unitSquareMembrane 1 1 (dampedModalWave 1 1 1 1 a b) ∧
      ‖membraneDiscreteEigenval 1 0 1 1 (1 / 100)‖ = 1 ∧
      ‖membraneDiscreteEigenval 1 1 1 1 (1 / 100)‖ < 1 ∧
      dmdFrequency (membraneDiscreteEigenval 1 0 1 1 (1 / 100)) (1 / 100) =
        membraneEigenfreq 1 1 1 ∧
      dmdFrequency (membraneDiscreteEigenval 1 1 1 1 (1 / 100)) (1 / 100) =
        dampedEigenfreq 1 1 1 1 ∧
      |dmdFrequency (membraneDiscreteEigenval 1 1 1 1 (1 / 100)) (1 / 100) -
          dmdFrequency (membraneDiscreteEigenval 1 0 1 1 (1 / 100)) (1 / 100)| /
          membraneEigenfreq 1 1 1 < 1 / 100 ∧
      (snapshotWindow
        (sampledMembraneModalTrajectory 1 0 1 1 a b (1 / 100) nodes) 0 990).rank ≤ 1 ∧
      (stackedSnapshotMatrix
        (sampledMembraneModalTrajectory 1 0 1 1 a b (1 / 100) nodes) 0 10 990).rank = 2 ∧
      (snapshotWindow
        (sampledMembraneModalTrajectory 1 1 1 1 a b (1 / 100) nodes) 0 990).rank ≤ 1 ∧
      (stackedSnapshotMatrix
        (sampledMembraneModalTrajectory 1 1 1 1 a b (1 / 100) nodes) 0 10 990).rank = 2 := by
  have hint : WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∈ interior unitSquareMembrane := by
    rw [interior_unitSquareMembrane]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hdt : (0 : ℝ) < 1 / 100 := by norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have hfreq0_eq : membraneEigenfreq 1 1 1 = (1 / 2 : ℝ) * Real.sqrt 2 := by
    rw [membraneEigenfreq_apply]; norm_num
  have hfreq0_pos : 0 < membraneEigenfreq 1 1 1 := by rw [hfreq0_eq]; positivity
  have hfreq0_lt_one : membraneEigenfreq 1 1 1 < 1 := by rw [hfreq0_eq]; linarith
  have hdamp0_eq : dampedEigenfreq 1 0 1 1 = membraneEigenfreq 1 1 1 :=
    dampedEigenfreq_zero_damp zero_le_one 1 1
  have hdamp1_pos : 0 < dampedEigenfreq 1 1 1 1 := dampedEigenfreq_one_one_pos le_rfl le_rfl
  have hdamp1_le : dampedEigenfreq 1 1 1 1 ≤ membraneEigenfreq 1 1 1 := by
    rw [dampedEigenfreq_apply]
    exact Real.sqrt_le_iff.mpr ⟨hfreq0_pos.le, by linarith [sq_nonneg (1 / (4 * Real.pi))]⟩
  have hnyq0 : 2 * dampedEigenfreq 1 0 1 1 * (1 / 100) < 1 := by rw [hdamp0_eq]; linarith
  have hnyq1 : 2 * dampedEigenfreq 1 1 1 1 * (1 / 100) < 1 := by linarith
  have hsol0 : IsDampedWaveSolutionOn unitSquareMembrane 1 0 (dampedModalWave 1 0 1 1 a b) :=
    isDampedWaveSolutionOn_dampedModalWave
      (by simpa using sq_nonneg (4 * Real.pi * membraneEigenfreq 1 1 1)) a b
  have hsol1 : IsDampedWaveSolutionOn unitSquareMembrane 1 1 (dampedModalWave 1 1 1 1 a b) := by
    refine isDampedWaveSolutionOn_dampedModalWave ?_ a b
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hsq : (4 * Real.pi * membraneEigenfreq 1 1 1) ^ 2 = 8 * Real.pi ^ 2 := by
      rw [hfreq0_eq]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
    rw [hsq]; nlinarith
  have hmode_ne : ∃ p : M, membraneEigenmode 1 1 (nodes p) ≠ 0 := by
    obtain ⟨p, hp⟩ := hnode
    refine ⟨p, ?_⟩
    have hc0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
    have hc1 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
    have hpi2 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [hp, membraneEigenmode_apply, hc0, hc1, Nat.cast_one, one_mul, hpi2, Real.sin_pi_div_two,
      mul_one]
    exact one_ne_zero
  have hf0 : dmdFrequency (membraneDiscreteEigenval 1 0 1 1 (1 / 100)) (1 / 100) =
      membraneEigenfreq 1 1 1 :=
    dmdFrequency_membraneDiscreteEigenval_zero_damp zero_le_one hdt (by linarith)
  have hf1 : dmdFrequency (membraneDiscreteEigenval 1 1 1 1 (1 / 100)) (1 / 100) =
      dampedEigenfreq 1 1 1 1 :=
    dmdFrequency_membraneDiscreteEigenval hdt hnyq1.le
  have hrel : |dmdFrequency (membraneDiscreteEigenval 1 1 1 1 (1 / 100)) (1 / 100) -
      dmdFrequency (membraneDiscreteEigenval 1 0 1 1 (1 / 100)) (1 / 100)| /
      membraneEigenfreq 1 1 1 < 1 / 100 := by
    rw [hf1, hf0]; exact rel_error_dampedEigenfreq_one_one_lt_cent le_rfl le_rfl
  have hrank0 := rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two
    hab hdt (hdamp0_eq.symm ▸ hfreq0_pos) hnyq0 hmode_ne (mStack := 10) (numCols := 990)
    (by omega) (by omega)
  have hrank1 := rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two
    hab hdt hdamp1_pos hnyq1 hmode_ne (mStack := 10) (numCols := 990) (by omega) (by omega)
  exact ⟨hint, hsol0, hsol1,
    (norm_membraneDiscreteEigenval_eq_one_iff hdt).mpr rfl,
    (norm_membraneDiscreteEigenval_lt_one_iff hdt).mpr zero_lt_one,
    hf0, hf1, hrel, hrank0.1, hrank0.2, hrank1.1, hrank1.2⟩

end MembraneSpectralRecovery

/-! ### 2. DMD Spectrum and Mode-Power Filtering of Spurious Modes -/

section DMDSpectrumAndFiltering

/-- Frequency-power pair `(\nu_i, P_i)` plotting the cyclic oscillation frequency
`dmdFrequency (lam i) dt` and average mode power `dmdModePower B i` of mode `i` in the DMD
spectrum. -/
@[expose] noncomputable def dmdSpectrumPoint {R : Type*} {N : ℕ} (lam : R → ℂ) (dt : ℝ)
    (B : Matrix R (Fin N) ℂ) (i : R) : ℝ × ℝ :=
  (dmdFrequency (lam i) dt, dmdModePower B i)

theorem dmdSpectrumPoint_def {R : Type*} {N : ℕ} (lam : R → ℂ) (dt : ℝ)
    (B : Matrix R (Fin N) ℂ) (i : R) :
    dmdSpectrumPoint lam dt B i = (dmdFrequency (lam i) dt, dmdModePower B i) := rfl

@[simp, grind =]
theorem dmdSpectrumPoint_fst {R : Type*} {N : ℕ} (lam : R → ℂ) (dt : ℝ)
    (B : Matrix R (Fin N) ℂ) (i : R) :
    (dmdSpectrumPoint lam dt B i).1 = dmdFrequency (lam i) dt := rfl

@[simp, grind =]
theorem dmdSpectrumPoint_snd {R : Type*} {N : ℕ} (lam : R → ℂ) (dt : ℝ)
    (B : Matrix R (Fin N) ℂ) (i : R) :
    (dmdSpectrumPoint lam dt B i).2 = dmdModePower B i := rfl

/-- Subset of mode indices `{i | threshold ≤ dmdModePower B i}` retained after filtering out
low-power spurious or noise modes below `threshold`. -/
@[expose] def highPowerModes {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ)
    (threshold : ℝ) : Set R :=
  {i | threshold ≤ dmdModePower B i}

theorem highPowerModes_def {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ) (threshold : ℝ) :
    highPowerModes B threshold = {i | threshold ≤ dmdModePower B i} := rfl

@[simp, grind =]
theorem mem_highPowerModes_iff {R : Type*} {N : ℕ} {B : Matrix R (Fin N) ℂ} {threshold : ℝ}
    {i : R} : i ∈ highPowerModes B threshold ↔ threshold ≤ dmdModePower B i := Iff.rfl

/-- Increasing the mode-power threshold shrinks the retained mode set monotonically. -/
theorem highPowerModes_anti {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    highPowerModes B t₂ ⊆ highPowerModes B t₁ := fun _ hi ↦ le_trans ht hi

/-- For an exponential mode-evolution matrix `B_{i, j} = amp_i * lam_i ^ j` over `N > 0` snapshots,
any unit-modulus mode (`‖lam i‖ = 1`) has exact average mode power `dmdModePower B i = ‖amp i‖`. -/
theorem dmdModePower_expMatrix_eq_of_norm_eq_one {R : Type*} {N : ℕ} (hN : 0 < N)
    (amp lam : R → ℂ) {i : R} (hlam : ‖lam i‖ = 1) :
    dmdModePower (Matrix.of fun r (j : Fin N) ↦ amp r * (lam r) ^ j.val) i = ‖amp i‖ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [dmdModePower_def]
  simp only [Matrix.of_apply, norm_mul, norm_pow, hlam, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hNne ‖amp i‖

/-- For an exponential mode-evolution matrix `B_{i, j} = amp_i * lam_i ^ j` over `N > 0` snapshots,
any non-amplifying mode (`‖lam i‖ ≤ 1`) has average mode power bounded above by its initial
amplitude norm `‖amp i‖`. -/
theorem dmdModePower_expMatrix_le_of_norm_le_one {R : Type*} {N : ℕ} (hN : 0 < N)
    (amp lam : R → ℂ) {i : R} (hlam : ‖lam i‖ ≤ 1) :
    dmdModePower (Matrix.of fun r (j : Fin N) ↦ amp r * (lam r) ^ j.val) i ≤ ‖amp i‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dmdModePower_def]
  have hsum : ∑ j : Fin N,
      ‖(Matrix.of fun r (j : Fin N) ↦ amp r * (lam r) ^ j.val) i j‖ ≤ (N : ℝ) * ‖amp i‖ := by
    calc ∑ j : Fin N, ‖(Matrix.of fun r (j : Fin N) ↦ amp r * (lam r) ^ j.val) i j‖
        ≤ ∑ _ : Fin N, ‖amp i‖ := Finset.sum_le_sum fun j _ ↦ by
          simp only [Matrix.of_apply, norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlam)
      _ = (N : ℝ) * ‖amp i‖ := by simp
  calc (N : ℝ)⁻¹ * ∑ j : Fin N, ‖(Matrix.of fun r (j : Fin N) ↦ amp r * (lam r) ^ j.val) i j‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖amp i‖) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = ‖amp i‖ := inv_mul_cancel_left₀ hNpos.ne' ‖amp i‖

/-- **Spurious-mode power separation and threshold filtering**: in an `N`-snapshot (`0 < N`)
exponential mode amplitude matrix `B_{i, j} = amp_i * lam_i ^ j`, if `iPhys` is an undamped
physical mode (`‖lam iPhys‖ = 1`) and `iSpur` is a non-amplifying spurious mode
(`‖lam iSpur‖ ≤ 1`) of strictly smaller initial strength `‖amp iSpur‖ < ‖amp iPhys‖`, then
`dmdModePower B iSpur ≤ ‖amp iSpur‖ < ‖amp iPhys‖ = dmdModePower B iPhys`, and every threshold in
`(‖amp iSpur‖, ‖amp iPhys‖]` retains `iPhys` while rejecting `iSpur`. -/
theorem spurious_mode_power_separation_and_filter {R : Type*} {N : ℕ} (hN : 0 < N)
    (amp lam : R → ℂ) {iPhys iSpur : R}
    (hPhys : ‖lam iPhys‖ = 1) (hSpur : ‖lam iSpur‖ ≤ 1)
    (hamp : ‖amp iSpur‖ < ‖amp iPhys‖) :
    let B : Matrix R (Fin N) ℂ := Matrix.of fun i (j : Fin N) ↦ amp i * (lam i) ^ j.val
    dmdModePower B iSpur ≤ ‖amp iSpur‖ ∧
      ‖amp iPhys‖ = dmdModePower B iPhys ∧
      dmdModePower B iSpur < dmdModePower B iPhys ∧
      ∀ threshold : ℝ, ‖amp iSpur‖ < threshold → threshold ≤ ‖amp iPhys‖ →
        iPhys ∈ highPowerModes B threshold ∧ iSpur ∉ highPowerModes B threshold := by
  dsimp only
  set B : Matrix R (Fin N) ℂ := Matrix.of fun i (j : Fin N) ↦ amp i * (lam i) ^ j.val
  have hle : dmdModePower B iSpur ≤ ‖amp iSpur‖ :=
    dmdModePower_expMatrix_le_of_norm_le_one hN amp lam hSpur
  have heq : dmdModePower B iPhys = ‖amp iPhys‖ :=
    dmdModePower_expMatrix_eq_of_norm_eq_one hN amp lam hPhys
  have hlt : dmdModePower B iSpur < dmdModePower B iPhys := lt_of_le_of_lt hle (heq ▸ hamp)
  refine ⟨hle, heq.symm, hlt, fun threshold hlo hhi ↦ ?_⟩
  rw [mem_highPowerModes_iff, mem_highPowerModes_iff, heq]
  exact ⟨hhi, not_le_of_gt (lt_of_le_of_lt hle hlo)⟩

/-- **Concrete three-mode frequency-shift and power-filtering witness**: at `dt = 1 / 100` over
`N = 1000` snapshots, there exist three modes `lam, amp : Fin 3 → ℂ` sorted in strictly increasing
positive cyclic frequency `0 ≤ ν₀ < ν₁ < ν₂` where modes `0` and `2` are unit-amplitude physical
square-membrane modes at `membraneEigenfreq 1 1 1` and `membraneEigenfreq 1 1 2` while mode `1` is
a low-amplitude spurious mode that shifts the second physical frequency from index `1` to index `2`
before filtering, is rejected by `highPowerModes B (1 / 2) = {0, 2}`, and leaves the ordered
filtered indices `![0, 2]` aligned identically with `![membraneEigenfreq 1 1 1,
membraneEigenfreq 1 1 2]`. -/
theorem exists_three_mode_spurious_shift_and_power_filter :
    ∃ (lam amp : Fin 3 → ℂ),
      let dt : ℝ := 1 / 100
      let B : Matrix (Fin 3) (Fin 1000) ℂ :=
        Matrix.of fun i (j : Fin 1000) ↦ amp i * (lam i) ^ j.val
      let νAnalytic : Fin 2 → ℝ := ![membraneEigenfreq 1 1 1, membraneEigenfreq 1 1 2]
      0 ≤ dmdFrequency (lam 0) dt ∧
        dmdFrequency (lam 0) dt < dmdFrequency (lam 1) dt ∧
        dmdFrequency (lam 1) dt < dmdFrequency (lam 2) dt ∧
        dmdFrequency (lam 0) dt = νAnalytic 0 ∧
        dmdFrequency (lam 1) dt ≠ νAnalytic 1 ∧
        dmdFrequency (lam 2) dt = νAnalytic 1 ∧
        dmdModePower B 1 < dmdModePower B 0 ∧
        dmdModePower B 1 < dmdModePower B 2 ∧
        highPowerModes B (1 / 2) = ({0, 2} : Set (Fin 3)) ∧
        ∀ k : Fin 2, dmdFrequency (lam (![0, 2] k)) dt = νAnalytic k := by
  let dt : ℝ := 1 / 100
  let lam : Fin 3 → ℂ :=
    ![membraneDiscreteEigenval 1 0 1 1 dt,
      Complex.exp (((0 : ℂ) + Complex.I * (2 * Real.pi * ((9 / 10 : ℝ) : ℂ))) * (dt : ℂ)),
      membraneDiscreteEigenval 1 0 1 2 dt]
  let amp : Fin 3 → ℂ := ![1, (1 / 20 : ℂ), 1]
  refine ⟨lam, amp, ?_⟩
  dsimp only
  set B : Matrix (Fin 3) (Fin 1000) ℂ :=
    Matrix.of fun i (j : Fin 1000) ↦ amp i * (lam i) ^ j.val
  have hdt : 0 < dt := by norm_num [dt]
  have hN : 0 < 1000 := by omega
  have hν0_lt : membraneEigenfreq 1 1 1 < 9 / 10 := by
    rw [membraneEigenfreq_apply]; push_cast
    have h2 : Real.sqrt (1 ^ 2 + 1 ^ 2) < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hν2_gt : 9 / 10 < membraneEigenfreq 1 1 2 := by
    rw [membraneEigenfreq_apply]; push_cast
    have h5 : (9 / 5 : ℝ) < Real.sqrt (1 ^ 2 + 2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hν2_lt : membraneEigenfreq 1 1 2 < 3 / 2 := by
    have h5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hfreq5 : membraneEigenfreq 1 1 2 = (1 / 2 : ℝ) * Real.sqrt 5 := by
      rw [membraneEigenfreq_apply]; norm_num
    rw [hfreq5]; linarith
  have hnyq0 : 2 * membraneEigenfreq 1 1 1 * dt ≤ 1 := by
    change 2 * membraneEigenfreq 1 1 1 * (1 / 100) ≤ 1; linarith
  have hnyq2 : 2 * membraneEigenfreq 1 1 2 * dt ≤ 1 := by
    change 2 * membraneEigenfreq 1 1 2 * (1 / 100) ≤ 1; linarith
  have hf0 : dmdFrequency (lam 0) dt = membraneEigenfreq 1 1 1 :=
    dmdFrequency_membraneDiscreteEigenval_zero_damp zero_le_one hdt hnyq0
  have hf1 : dmdFrequency (lam 1) dt = 9 / 10 :=
    dmdFrequency_exp_of_nyquist hdt (by norm_num [dt]) (by norm_num [dt])
  have hf2 : dmdFrequency (lam 2) dt = membraneEigenfreq 1 1 2 :=
    dmdFrequency_membraneDiscreteEigenval_zero_damp zero_le_one hdt hnyq2
  have hν0_nonneg : 0 ≤ membraneEigenfreq 1 1 1 := by rw [membraneEigenfreq_apply]; positivity
  have hnorm0 : ‖lam 0‖ = 1 := (norm_membraneDiscreteEigenval_eq_one_iff hdt).mpr rfl
  have hnorm1 : ‖lam 1‖ ≤ 1 := by
    have heq1 : ‖lam 1‖ = 1 := by dsimp only [lam]; simp [Complex.norm_exp, Complex.mul_re]
    exact heq1.le
  have hnorm2 : ‖lam 2‖ = 1 := (norm_membraneDiscreteEigenval_eq_one_iff hdt).mpr rfl
  have hamp0 : ‖amp 0‖ = 1 := by simp [amp]
  have hamp1 : ‖amp 1‖ = 1 / 20 := by simp [amp]
  have hamp2 : ‖amp 2‖ = 1 := by simp [amp]
  have hsep0 := spurious_mode_power_separation_and_filter hN amp lam hnorm0 hnorm1
    (by rw [hamp1, hamp0]; norm_num)
  have hsep2 := spurious_mode_power_separation_and_filter hN amp lam hnorm2 hnorm1
    (by rw [hamp1, hamp2]; norm_num)
  have hfilter0 : 0 ∈ highPowerModes B (1 / 2) ∧ 1 ∉ highPowerModes B (1 / 2) :=
    hsep0.2.2.2 (1 / 2) (by rw [hamp1]; norm_num) (by rw [hamp0]; norm_num)
  have hfilter2 : 2 ∈ highPowerModes B (1 / 2) ∧ 1 ∉ highPowerModes B (1 / 2) :=
    hsep2.2.2.2 (1 / 2) (by rw [hamp1]; norm_num) (by rw [hamp2]; norm_num)
  have hset : highPowerModes B (1 / 2) = ({0, 2} : Set (Fin 3)) := by
    ext i; fin_cases i
    · exact iff_of_true hfilter0.1 (by simp)
    · exact iff_of_false hfilter0.2 (by simp)
    · exact iff_of_true hfilter2.1 (by simp)
  refine ⟨hf0 ▸ hν0_nonneg, by rw [hf0, hf1]; exact hν0_lt, by rw [hf1, hf2]; exact hν2_gt,
    hf0, by rw [hf1]; exact hν2_gt.ne, hf2, hsep0.2.2.1, hsep2.2.2.1, hset, fun k ↦ ?_⟩
  fin_cases k
  · exact hf0
  · exact hf2

end DMDSpectrumAndFiltering

/-! ### 3. Stationary vs. Oscillatory Non-Newtonian Boussinesq Convection DMD Regimes -/

section BoussinesqConvectionDMD

/-- Rank-`1` left singular matrix `U(x, 0) = ‖u₀‖₂⁻¹ * u₀(x)` of a nonzero constant snapshot window
`snapshotWindow (fun _ ↦ u₀) 0 N`. -/
@[expose] noncomputable def stationaryLeftSingular {M : Type*} [Fintype M] (u₀ : M → ℂ) :
    Matrix M (Fin 1) ℂ :=
  Matrix.of fun x _ ↦ ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * u₀ x

theorem stationaryLeftSingular_def {M : Type*} [Fintype M] (u₀ : M → ℂ) :
    stationaryLeftSingular u₀ =
      Matrix.of fun x _ ↦ ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * u₀ x := rfl

@[simp, grind =]
theorem stationaryLeftSingular_apply {M : Type*} [Fintype M] (u₀ : M → ℂ) (x : M) (k : Fin 1) :
    stationaryLeftSingular u₀ x k = ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * u₀ x := rfl

/-- Single positive singular value `σ(0) = √N * ‖u₀‖₂` of an `N`-column constant snapshot window
`snapshotWindow (fun _ ↦ u₀) 0 N`. -/
@[expose] noncomputable def stationarySingularVal {M : Type*} [Fintype M] (u₀ : M → ℂ) (N : ℕ) :
    Fin 1 → ℝ :=
  fun _ ↦ Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 u₀‖

theorem stationarySingularVal_def {M : Type*} [Fintype M] (u₀ : M → ℂ) (N : ℕ) :
    stationarySingularVal u₀ N = fun _ ↦ Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 u₀‖ := rfl

@[simp, grind =]
theorem stationarySingularVal_apply {M : Type*} [Fintype M] (u₀ : M → ℂ) (N : ℕ) (k : Fin 1) :
    stationarySingularVal u₀ N k = Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 u₀‖ := rfl

/-- Uniform rank-`1` right singular matrix `W(j, 0) = (√N)⁻¹` of an `N`-column constant snapshot
window. -/
@[expose] noncomputable def stationaryRightSingular (N : ℕ) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹

theorem stationaryRightSingular_def (N : ℕ) :
    stationaryRightSingular N = Matrix.of fun _ _ ↦ ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ := rfl

@[simp, grind =]
theorem stationaryRightSingular_apply (N : ℕ) (j : Fin N) (k : Fin 1) :
    stationaryRightSingular N j k = ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ := rfl

private lemma norm_toLp_two_pos {M : Type*} [Fintype M] {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0) :
    0 < ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hu₀ ?_
  ext x; exact congr_fun (congrArg WithLp.ofLp h0) x

/-- **Explicit rank-`1` compact SVD of a stationary snapshot window**: for any nonzero spatial
profile `u₀ : M → ℂ` on a finite node set `M` and `0 < N`, `snapshotWindow (fun _ ↦ u₀) 0 N`
admits the exact compact SVD `(stationaryLeftSingular u₀, stationarySingularVal u₀ N,
stationaryRightSingular N)`. -/
theorem isCompactSVD_snapshotWindow_const {M : Type*} [Fintype M] {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    IsCompactSVD (snapshotWindow (fun _ : ℕ ↦ u₀) 0 N)
      (stationaryLeftSingular u₀) (stationarySingularVal u₀ N) (stationaryRightSingular N) := by
  have hnorm_pos : 0 < ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ := norm_toLp_two_pos hu₀
  have hnorm_c : ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_c : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrtN_pos.ne'
  rw [isCompactSVD_iff]
  refine ⟨?_, ?_, fun _ ↦ mul_pos hsqrtN_pos hnorm_pos, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hsum_sq : ∑ x : M, ‖u₀ x‖ ^ 2 = ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hterm : ∀ (r : Fin 1) (x : M),
        ((stationaryLeftSingular u₀)ᴴ r x) * stationaryLeftSingular u₀ x r =
          (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹) ^ 2 * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) := fun r x ↦ by
      simp only [Matrix.conjTranspose_apply, stationaryLeftSingular_apply, RCLike.star_def,
        map_mul, map_inv₀, Complex.conj_ofReal]
      calc (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (u₀ x)) *
            (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * u₀ x)
          = (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹) ^ 2 * (u₀ x * (starRingEnd ℂ) (u₀ x)) := by ring
        _ = (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹) ^ 2 * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_c : (∑ x : M, ((‖u₀ x‖ ^ 2 : ℝ) : ℂ)) =
        (((‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ ^ 2 : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_sum, hsum_sq]
    rw [hsum_c, Complex.ofReal_pow, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hnorm_c)
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, stationaryRightSingular_apply, RCLike.star_def,
      map_inv₀, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsqN : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, Complex.ofReal_natCast]
    calc (N : ℂ) * (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹)
        = (N : ℂ) * (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ))⁻¹ := by
            rw [mul_inv_rev]
      _ = (N : ℂ) * (N : ℂ)⁻¹ := by rw [hsqN]
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  · ext x j
    rw [snapshotWindow_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply,
      stationaryLeftSingular_apply, stationarySingularVal_apply, stationaryRightSingular_apply]
    simp only [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    push_cast
    symm
    calc (((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * u₀ x) *
          (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)) *
          ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹
        = ((((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)⁻¹ * ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)) *
            (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹)) * u₀ x := by ring
      _ = u₀ x := by rw [inv_mul_cancel₀ hnorm_c, mul_inv_cancel₀ hsqrtN_c, one_mul, one_mul]

/-- **Exact DMD background-mode recovery for a nonzero constant trajectory**: for any nonzero
spatial observable `u₀ : M → ℂ` (`[Fintype M] [DecidableEq M]`), `0 < N`, and `0 < dt`, the
constant trajectory `v k = u₀` satisfies `IsLinearTrajectory 1 v` and `v N = v 0`, admits the
rank-`1` compact SVD `(U, σ, W)`, yields reduced DMD matrix `reducedDMDMatrix = 1` whose unique
eigenvalue `1` is the positive real zero-frequency mode (`dmdFrequency μ dt = 0`), recovers the
normalized spatial mode `U · 0` via `exactDMDMode`, has strictly positive Tu mode power
`‖WithLp.toLp 2 u₀‖ > 0`, and reconstructs `snapshotWindow v 0 N` identically as `Φ * B = V₀`. -/
theorem stationary_trajectory_exactDMD {M : Type*} [Fintype M] [DecidableEq M]
    {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0) {N : ℕ} (hN : 0 < N) {dt : ℝ} (hdt : 0 < dt) :
    let v : ℕ → M → ℂ := fun _ ↦ u₀
    let U := stationaryLeftSingular u₀
    let σ := stationarySingularVal u₀ N
    let W := stationaryRightSingular N
    let V₀ := snapshotWindow v 0 N
    let V₁ := snapshotWindow v 1 N
    IsLinearTrajectory (1 : Matrix M M ℂ) v ∧
      v N = v 0 ∧
      IsCompactSVD V₀ U σ W ∧
      σ 0 = Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 u₀‖ ∧
      reducedDMDMatrix V₁ U σ W = 1 ∧
      (∀ μ : ℂ, (∃ w : Fin 1 → ℂ, w ≠ 0 ∧ reducedDMDMatrix V₁ U σ W *ᵥ w = μ • w) →
        μ = 1 ∧ dmdFrequency μ dt = 0) ∧
      exactDMDMode V₁ W σ 1 (fun _ : Fin 1 ↦ 1) = (fun x ↦ U x 0) ∧
      0 < ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ ∧
      dmdModePower (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W) 0 =
        ‖WithLp.toLp 2 u₀‖ ∧
      dmdSpectrumPoint (fun _ : Fin 1 ↦ (1 : ℂ)) dt
        (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W) 0 =
        (0, ‖WithLp.toLp 2 u₀‖) ∧
      exactDMDModeMatrix V₁ W σ (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) *
        tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W = V₀ := by
  dsimp only
  let v : ℕ → M → ℂ := fun _ ↦ u₀
  let U := stationaryLeftSingular u₀
  let σ := stationarySingularVal u₀ N
  let W := stationaryRightSingular N
  let V₀ := snapshotWindow v 0 N
  let V₁ := snapshotWindow v 1 N
  have hlin : IsLinearTrajectory (1 : Matrix M M ℂ) v := by
    rw [isLinearTrajectory_iff]; intro _; simp [v]
  have hsvd : IsCompactSVD V₀ U σ W := isCompactSVD_snapshotWindow_const hu₀ hN
  have hV₁_eq_V₀ : V₁ = V₀ := by ext x j; simp [V₁, V₀, v]
  have hV₁_lin : V₁ = (1 : Matrix M M ℂ) * V₀ := hlin.snapshotWindow_one N
  have hcons : (U * Uᴴ) * V₁ = V₁ := by rw [hV₁_eq_V₀]; exact hsvd.proj_mul_self
  have hred : reducedDMDMatrix V₁ U σ W = 1 := by
    rw [reducedDMDMatrix_eq_conjTranspose_mul_of_linear hV₁_lin hsvd.isTruncatedSVDFactorization,
      Matrix.mul_one]
    exact (isCompactSVD_iff.mp hsvd).1
  have hunique : ∀ μ : ℂ, (∃ w : Fin 1 → ℂ, w ≠ 0 ∧ reducedDMDMatrix V₁ U σ W *ᵥ w = μ • w) →
      μ = 1 ∧ dmdFrequency μ dt = 0 := by
    rintro μ ⟨w, hw, heig⟩
    rw [hred, Matrix.one_mulVec] at heig
    have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by ext i; fin_cases i; exact h0)
    have hμ1 : μ = 1 := by
      have h0 := congr_fun heig 0
      rw [Pi.smul_apply, smul_eq_mul] at h0
      exact mul_right_cancel₀ hw0 (by simpa using h0.symm)
    subst hμ1
    exact ⟨rfl, (dmdFrequency_eq_zero_iff hdt one_ne_zero).mpr ⟨by simp, by simp⟩⟩
  have hmode : exactDMDMode V₁ W σ 1 (fun _ : Fin 1 ↦ 1) = (fun x ↦ U x 0) := by
    have heig1 : reducedDMDMatrix V₁ U σ W *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) =
        (1 : ℂ) • (fun _ : Fin 1 ↦ (1 : ℂ)) := by rw [hred, Matrix.one_mulVec, one_smul]
    have hm := (mulVec_exactDMDMode_of_consistent hV₁_lin hsvd.isTruncatedSVDFactorization
      hcons one_ne_zero heig1).1
    rw [hm]; ext x; simp [Matrix.mulVec, dotProduct]
  have hnorm_pos : 0 < ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ M)‖ := norm_toLp_two_pos hu₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_c : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
  have hB_entry : ∀ j : Fin N,
      tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W 0 j =
        ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ) := fun j ↦ by
    rw [tuAmplitudeMatrix_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply]
    simp only [σ, W, stationarySingularVal_apply, stationaryRightSingular_apply, RCLike.star_def,
      map_inv₀, Complex.conj_ofReal]
    push_cast
    calc (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ)) *
          ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹
        = (((Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹) *
            ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ) := by ring
      _ = ((‖WithLp.toLp 2 u₀‖ : ℝ) : ℂ) := by rw [mul_inv_cancel₀ hsqrtN_c, one_mul]
  have hpower : dmdModePower (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W) 0 =
      ‖WithLp.toLp 2 u₀‖ := by
    rw [dmdModePower_def]
    simp_rw [hB_entry, Complex.norm_of_nonneg (norm_nonneg _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hN_pos.ne' _
  have hspec : dmdSpectrumPoint (fun _ : Fin 1 ↦ (1 : ℂ)) dt
      (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W) 0 = (0, ‖WithLp.toLp 2 u₀‖) := by
    rw [dmdSpectrumPoint_def, dmdFrequency_one_left, hpower]
  have hbio : Matrix.IsBiorthogonalPair (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    rw [Matrix.isBiorthogonalPair_iff]; simp
  have heig_mat : reducedDMDMatrix V₁ U σ W * (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    rw [hred, Matrix.diagonal_one, Matrix.mul_one]
  have hrecon :
      exactDMDModeMatrix V₁ W σ (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) *
        tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W = V₀ :=
    exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent hsvd hcons hbio heig_mat
      (fun _ ↦ one_ne_zero)
  exact ⟨hlin, rfl, hsvd, rfl, hred, hunique, hmode, hnorm_pos, hpower, hspec, hrecon⟩

/-- **Stationary non-Newtonian Boussinesq regime Exact DMD theorem**: given any time-independent
classical solution `(fun _ ↦ v₀, fun _ ↦ p₀, fun _ ↦ T₀)` of
`IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω`, finite computational nodes
`nodes : Fin M → EuclideanSpace ℝ (Fin 2)`, and any field observable `obs` whose node-sampled
vector `u₀ q = obs v₀ T₀ (nodes q)` is nonzero across `N > 0` snapshots at interval `dt > 0`, the
spatial fields satisfy classical divergence-freeness and the steady Ostwald–de Waele momentum and
thermal advection-diffusion balances on `Ω`, while Exact DMD on the sampled trajectory yields a
rank-`1` compact SVD, `reducedDMDMatrix = 1`, zero frequency `dmdFrequency 1 dt = 0`, normalized
spatial mode recovery, positive mode power `‖WithLp.toLp 2 u₀‖`, and exact snapshot
reconstruction. -/
theorem stationary_boussinesq_exactDMD {P : BoussinesqParams}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ T₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω
      (fun _ ↦ v₀) (fun _ ↦ p₀) (fun _ ↦ T₀))
    {M N : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (obs : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hu₀ : (fun q : Fin M ↦ obs v₀ T₀ (nodes q)) ≠ 0)
    (hN : 0 < N) {dt : ℝ} (hdt : 0 < dt) :
    let u₀ : Fin M → ℂ := fun q ↦ obs v₀ T₀ (nodes q)
    let v : ℕ → Fin M → ℂ :=
      fun k q ↦ obs ((fun _ : ℝ ↦ v₀) ((k : ℝ) * dt)) ((fun _ : ℝ ↦ T₀) ((k : ℝ) * dt)) (nodes q)
    let U := stationaryLeftSingular u₀
    let σ := stationarySingularVal u₀ N
    let W := stationaryRightSingular N
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω v₀ ∧
      (∀ x ∈ Ω,
        P.rho • TauCeti.PDE.directionalConvection v₀ v₀ x =
          -gradient p₀ x +
            divWeightedVelGrad (powerLawViscosity P.etaZero P.powerIndex v₀) v₀ x -
            (P.rho * P.beta * (T₀ x - P.refTemp)) • P.gravity ∧
        P.rho * P.cp * inner ℝ (v₀ x) (gradient T₀ x) =
          divWeightedGrad (fun _ ↦ P.thermalCond) T₀ x) ∧
      IsLinearTrajectory (1 : Matrix (Fin M) (Fin M) ℂ) v ∧
      v N = v 0 ∧
      IsCompactSVD (snapshotWindow v 0 N) U σ W ∧
      σ 0 = Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 u₀‖ ∧
      reducedDMDMatrix (snapshotWindow v 1 N) U σ W = 1 ∧
      (∀ μ : ℂ,
        (∃ w : Fin 1 → ℂ, w ≠ 0 ∧ reducedDMDMatrix (snapshotWindow v 1 N) U σ W *ᵥ w = μ • w) →
        μ = 1 ∧ dmdFrequency μ dt = 0) ∧
      exactDMDMode (snapshotWindow v 1 N) W σ 1 (fun _ : Fin 1 ↦ 1) = (fun x ↦ U x 0) ∧
      0 < ‖(WithLp.toLp 2 u₀ : EuclideanSpace ℂ (Fin M))‖ ∧
      dmdModePower (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W) 0 =
        ‖WithLp.toLp 2 u₀‖ ∧
      exactDMDModeMatrix (snapshotWindow v 1 N) W σ (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ : Fin 1 ↦ (1 : ℂ)) *
        tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) σ W = snapshotWindow v 0 N := by
  dsimp only
  have hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω v₀ :=
    hsol.isClassicalDivergenceFreeOn (Set.mem_univ 0)
  have hsteady : ∀ x ∈ Ω,
      P.rho • TauCeti.PDE.directionalConvection v₀ v₀ x =
        -gradient p₀ x +
          divWeightedVelGrad (powerLawViscosity P.etaZero P.powerIndex v₀) v₀ x -
          (P.rho * P.beta * (T₀ x - P.refTemp)) • P.gravity ∧
      P.rho * P.cp * inner ℝ (v₀ x) (gradient T₀ x) =
        divWeightedGrad (fun _ ↦ P.thermalCond) T₀ x := fun x hx ↦ by
    have hpt := (isNonNewtonianBoussinesqSolutionOn_iff.mp hsol).2.2.2 0 (Set.mem_univ 0) x hx
    have hmom := hpt.2.1; have htherm := hpt.2.2
    rw [deriv_const, zero_add] at hmom htherm
    exact ⟨hmom, htherm⟩
  have hdmd := stationary_trajectory_exactDMD hu₀ hN hdt
  exact ⟨hdiv, hsteady, hdmd.1, hdmd.2.1, hdmd.2.2.1, hdmd.2.2.2.1, hdmd.2.2.2.2.1,
    hdmd.2.2.2.2.2.1, hdmd.2.2.2.2.2.2.1, hdmd.2.2.2.2.2.2.2.1, hdmd.2.2.2.2.2.2.2.2.1,
    hdmd.2.2.2.2.2.2.2.2.2.2⟩

/-- **Shear-thinning (`n = 3 / 5`) and Newtonian (`n = 1`) Couette–Boussinesq Exact DMD
synthesis**: on `unitSquareMembrane` over `N = 500` snapshots at `dt = 1 / 500` sampled at the
cavity midpoint `(1 / 2, 1 / 2)`, both the shear-thinning (`powerIndex = 3 / 5`) and Newtonian
(`powerIndex = 1`) exact `couetteShear 2` + `stratifiedTemp 0 1` solutions satisfy
`IsNonNewtonianBoussinesqSolutionOn`, exhibit genuine non-Newtonian vs. Newtonian effective
viscosities (`η < η₀` at `3 / 5` vs. `η = η₀` at `1`), and yield `reducedDMDMatrix = 1` with zero
DMD frequency, positive mode power, and exact snapshot reconstruction for both horizontal velocity
and temperature observables. -/
theorem stationary_boussinesq_couette_shearThinning_and_newtonian :
    let P_thin : BoussinesqParams := ⟨1, 1, 1, 1, 1, 3 / 5, 0, WithLp.toLp 2 ![0, -1]⟩
    let P_newt : BoussinesqParams := ⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩
    let nodes : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]
    let uVel : Fin 1 → ℂ := fun q ↦ ((couetteShear 2 (nodes q) 0 : ℝ) : ℂ)
    let uTemp : Fin 1 → ℂ := fun q ↦ ((stratifiedTemp 0 1 (nodes q) : ℝ) : ℂ)
    P_thin.powerIndex = 3 / 5 ∧
      P_newt.powerIndex = 1 ∧
      IsNonNewtonianBoussinesqSolutionOn P_thin Set.univ unitSquareMembrane
        (fun _ ↦ couetteShear 2) (fun _ ↦ stratifiedPressure P_thin 1 0 1)
        (fun _ ↦ stratifiedTemp 0 1) ∧
      IsNonNewtonianBoussinesqSolutionOn P_newt Set.univ unitSquareMembrane
        (fun _ ↦ couetteShear 2) (fun _ ↦ stratifiedPressure P_newt 1 0 1)
        (fun _ ↦ stratifiedTemp 0 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        powerLawViscosity P_thin.etaZero P_thin.powerIndex (couetteShear 2) x <
          powerLawViscosity P_newt.etaZero P_newt.powerIndex (couetteShear 2) x ∧
        powerLawViscosity P_newt.etaZero P_newt.powerIndex (couetteShear 2) x = P_newt.etaZero) ∧
      reducedDMDMatrix (snapshotWindow (fun _ : ℕ ↦ uVel) 1 500)
        (stationaryLeftSingular uVel) (stationarySingularVal uVel 500)
        (stationaryRightSingular 500) = 1 ∧
      dmdModePower (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (stationarySingularVal uVel 500) (stationaryRightSingular 500)) 0 =
        ‖WithLp.toLp 2 uVel‖ ∧
      0 < ‖(WithLp.toLp 2 uVel : EuclideanSpace ℂ (Fin 1))‖ ∧
      exactDMDModeMatrix (snapshotWindow (fun _ : ℕ ↦ uVel) 1 500) (stationaryRightSingular 500)
        (stationarySingularVal uVel 500) (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) *
        tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (stationarySingularVal uVel 500)
          (stationaryRightSingular 500) = snapshotWindow (fun _ : ℕ ↦ uVel) 0 500 ∧
      reducedDMDMatrix (snapshotWindow (fun _ : ℕ ↦ uTemp) 1 500)
        (stationaryLeftSingular uTemp) (stationarySingularVal uTemp 500)
        (stationaryRightSingular 500) = 1 ∧
      dmdModePower (tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (stationarySingularVal uTemp 500) (stationaryRightSingular 500)) 0 =
        ‖WithLp.toLp 2 uTemp‖ ∧
      0 < ‖(WithLp.toLp 2 uTemp : EuclideanSpace ℂ (Fin 1))‖ ∧
      exactDMDModeMatrix (snapshotWindow (fun _ : ℕ ↦ uTemp) 1 500) (stationaryRightSingular 500)
        (stationarySingularVal uTemp 500) (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) *
        tuAmplitudeMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (stationarySingularVal uTemp 500)
          (stationaryRightSingular 500) = snapshotWindow (fun _ : ℕ ↦ uTemp) 0 500 := by
  dsimp only
  let P_thin : BoussinesqParams := ⟨1, 1, 1, 1, 1, 3 / 5, 0, WithLp.toLp 2 ![0, -1]⟩
  let P_newt : BoussinesqParams := ⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩
  let nodes : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]
  let obsVel : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun v _ x ↦ ((v x 0 : ℝ) : ℂ)
  let obsTemp : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun _ T x ↦ ((T x : ℝ) : ℂ)
  have hsol_thin : IsNonNewtonianBoussinesqSolutionOn P_thin Set.univ unitSquareMembrane
      (fun _ ↦ couetteShear 2) (fun _ ↦ stratifiedPressure P_thin 1 0 1)
      (fun _ ↦ stratifiedTemp 0 1) :=
    isNonNewtonianBoussinesqSolutionOn_couetteShear P_thin rfl 0 1 2 Set.univ unitSquareMembrane
  have hsol_newt : IsNonNewtonianBoussinesqSolutionOn P_newt Set.univ unitSquareMembrane
      (fun _ ↦ couetteShear 2) (fun _ ↦ stratifiedPressure P_newt 1 0 1)
      (fun _ ↦ stratifiedTemp 0 1) :=
    isNonNewtonianBoussinesqSolutionOn_couetteShear P_newt rfl 0 1 2 Set.univ unitSquareMembrane
  have huVel : (fun q : Fin 1 ↦ obsVel (couetteShear 2) (stratifiedTemp 0 1) (nodes q)) ≠ 0 := by
    refine Function.ne_iff.mpr ⟨0, ?_⟩
    simp only [obsVel, nodes, couetteShear_apply_zero]
    change (((2 : ℝ) * (1 / 2) : ℝ) : ℂ) ≠ 0; norm_num
  have huTemp : (fun q : Fin 1 ↦ obsTemp (couetteShear 2) (stratifiedTemp 0 1) (nodes q)) ≠ 0 := by
    refine Function.ne_iff.mpr ⟨0, ?_⟩
    simp only [obsTemp, nodes, stratifiedTemp_apply]
    change (((0 : ℝ) + 1 * (1 / 2) : ℝ) : ℂ) ≠ 0; norm_num
  have hdmdVel := stationary_boussinesq_exactDMD hsol_thin nodes obsVel huVel
    (N := 500) (dt := 1 / 500) (by omega) (by norm_num)
  have hdmdTemp := stationary_boussinesq_exactDMD hsol_newt nodes obsTemp huTemp
    (N := 500) (dt := 1 / 500) (by omega) (by norm_num)
  have hvisc : ∀ x : EuclideanSpace ℝ (Fin 2),
      powerLawViscosity P_thin.etaZero P_thin.powerIndex (couetteShear 2) x <
        powerLawViscosity P_newt.etaZero P_newt.powerIndex (couetteShear 2) x ∧
      powerLawViscosity P_newt.etaZero P_newt.powerIndex (couetteShear 2) x = P_newt.etaZero :=
    fun x ↦ ⟨powerLawViscosity_lt_of_powerIndex_lt (η₀ := 1) (n₁ := 3 / 5) (n₂ := 1)
      zero_lt_one (by norm_num) (by rw [shearRate_couetteShear_of_pos zero_lt_two]; norm_num),
      powerLawViscosity_one P_newt.etaZero (couetteShear 2) x⟩
  exact ⟨rfl, rfl, hsol_thin, hsol_newt, hvisc,
    hdmdVel.2.2.2.2.2.2.1, hdmdVel.2.2.2.2.2.2.2.2.2.2.1, hdmdVel.2.2.2.2.2.2.2.2.2.1,
    hdmdVel.2.2.2.2.2.2.2.2.2.2.2,
    hdmdTemp.2.2.2.2.2.2.1, hdmdTemp.2.2.2.2.2.2.2.2.2.2.1, hdmdTemp.2.2.2.2.2.2.2.2.2.1,
    hdmdTemp.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma dmdFrequency_background_osc_triple {dt ν : ℝ}
    (hdt : 0 < dt) (hν : 0 < ν) (hnyq : 2 * ν * dt < 1) :
    let lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
    let lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
    dmdFrequency (1 : ℂ) dt = 0 ∧ dmdFrequency lamPos dt = ν ∧ dmdFrequency lamNeg dt = -ν ∧
      Function.Injective (![1, lamPos, lamNeg] : Fin 3 → ℂ) := by
  dsimp only
  set lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
  set lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
  have hf0 : dmdFrequency (1 : ℂ) dt = 0 := dmdFrequency_one_left dt
  have hfPos : dmdFrequency lamPos dt = ν := by
    have hexp : lamPos = Complex.exp (((0 : ℝ) + Complex.I * (2 * Real.pi * ν)) * (dt : ℂ)) := by
      dsimp only [lamPos]; congr 1; push_cast; ring
    rw [hexp]; exact dmdFrequency_exp_of_nyquist hdt (by nlinarith) hnyq.le
  have hfNeg : dmdFrequency lamNeg dt = -ν := by
    have hexp : lamNeg =
        Complex.exp (((0 : ℝ) + Complex.I * (2 * Real.pi * ((-ν : ℝ) : ℂ))) * (dt : ℂ)) := by
      dsimp only [lamNeg]; congr 1; push_cast; ring
    rw [hexp]; exact dmdFrequency_exp_of_nyquist hdt (by linarith) (by nlinarith)
  refine ⟨hf0, hfPos, hfNeg, fun i j hij ↦ ?_⟩
  have hf_eval : ∀ q : Fin 3,
      dmdFrequency ((![1, lamPos, lamNeg] : Fin 3 → ℂ) q) dt = ![0, ν, -ν] q := fun q ↦ by
    fin_cases q <;> simp [hf0, hfPos, hfNeg]
  have hfreq := congrArg (fun z ↦ dmdFrequency z dt) hij
  rw [hf_eval i, hf_eval j] at hfreq
  fin_cases i <;> fin_cases j <;> norm_num at hfreq <;> first | rfl | linarith

private lemma rank_stackedSnapshotMatrix_three_modes_eq {M : Type*}
    {lam : Fin 3 → ℂ} {u : Fin 3 → M → ℂ} (hlam : Function.Injective lam)
    (hq₀ : ∃ q₀ : M, ∀ j : Fin 3, u j q₀ ≠ 0)
    {mStack numCols : ℕ} (hm : 2 ≤ mStack) (hn : 3 ≤ numCols) :
    (stackedSnapshotMatrix (fun k p ↦ ∑ j : Fin 3, (lam j) ^ k * u j p) 0 mStack numCols).rank =
      3 := by
  set S := stackedSnapshotMatrix (fun k p ↦ ∑ j : Fin 3, (lam j) ^ k * u j p) 0 mStack numCols
  have hle : S.rank ≤ 3 := by
    let L : Matrix (Fin (mStack + 1) × M) (Fin 3) ℂ :=
      Matrix.of fun r j ↦ (lam j) ^ r.1.val * u j r.2
    let R : Matrix (Fin 3) (Fin numCols) ℂ := Matrix.of fun j c ↦ (lam j) ^ c.val
    have hfac : S = L * R := by
      ext r c; simp only [S, stackedSnapshotMatrix_apply, zero_add, Matrix.mul_apply, L, R,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
    rw [hfac]; exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))
  obtain ⟨q₀, hq₀_ne⟩ := hq₀
  let c : Fin 3 → ℂ := fun j ↦ u j q₀
  have hm3 : 3 ≤ mStack + 1 := by omega
  let P_col : Matrix (Fin numCols) (Fin 3) ℂ :=
    Matrix.of fun j b ↦ if j = Fin.castLE hn b then 1 else 0
  set M₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    (Matrix.vandermonde lam)ᵀ * Matrix.diagonal c * Matrix.vandermonde lam
  have hM₀_inj : Function.Injective M₀.mulVec := by
    refine Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    refine IsUnit.mk0 _ ?_
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq₀_ne j))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)
  have hinj : Function.Injective (S * P_col).mulVec := by
    intro y z hyz; apply hM₀_inj; ext a
    have ha := congrArg (fun f ↦ f (Fin.castLE hm3 a, q₀)) hyz
    have heval : ∀ w : Fin 3 → ℂ,
        ((S * P_col) *ᵥ w) (Fin.castLE hm3 a, q₀) = (M₀ *ᵥ w) a := fun w ↦ by
      have hcol : ∀ b : Fin 3, (S * P_col) (Fin.castLE hm3 a, q₀) b =
          S (Fin.castLE hm3 a, q₀) (Fin.castLE hn b) := fun b ↦ by simp [P_col, Matrix.mul_apply]
      have hM : ∀ b : Fin 3, M₀ a b = ∑ q : Fin 3, (lam q ^ (a : ℕ) * c q) * lam q ^ (b : ℕ) :=
        fun b ↦ by dsimp only [M₀]; rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal]
      simp only [Matrix.mulVec, dotProduct, hcol, hM, S, stackedSnapshotMatrix_apply,
        zero_add, Fin.val_castLE, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pow_add]; simp only [c]; ring
    simpa only [heval] using ha
  have hrank_sub : (S * P_col).rank = 3 := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective (S * P_col)).mpr hinj
  exact le_antisymm hle (hrank_sub ▸ Matrix.rank_mul_le_left S P_col)

/-- **Hankel rank-`3` resolution of an oscillatory conjugate pair on top of a stationary background
mode**: for `v k p = c₀ * u₀ p + cPos * exp(i * 2π * ν * dt)^k * u₀ p +
cNeg * exp(-i * 2π * ν * dt)^k * u₀ p` with `u₀ ≠ 0`, `c₀ ≠ 0`, `cPos ≠ 0`, `cNeg ≠ 0`, `0 < dt`,
`0 < ν`, `2 * ν * dt < 1`, `2 ≤ mStack`, and `3 ≤ numCols`, the unstacked snapshot window has rank
`≤ 1` whereas `stackedSnapshotMatrix v 0 mStack numCols` has exact rank `3`, simultaneously
resolving the zero-frequency background eigenvalue `1` (`dmdFrequency 1 dt = 0`) and the conjugate
oscillatory pair `exp(±i * 2π * ν * dt)` (`dmdFrequency = ±ν`). -/
theorem rank_stackedSnapshotMatrix_background_plus_oscillatory_eq_three {M : Type*}
    {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0) {c₀ cPos cNeg : ℂ} (hc₀ : c₀ ≠ 0) (hcPos : cPos ≠ 0)
    (hcNeg : cNeg ≠ 0) {dt ν : ℝ} (hdt : 0 < dt) (hν : 0 < ν) (hnyq : 2 * ν * dt < 1)
    {mStack numCols : ℕ} (hm : 2 ≤ mStack) (hn : 3 ≤ numCols) :
    let lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
    let lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
    let v : ℕ → M → ℂ := fun k p ↦ c₀ * u₀ p + cPos * lamPos ^ k * u₀ p + cNeg * lamNeg ^ k * u₀ p
    dmdFrequency (1 : ℂ) dt = 0 ∧
      dmdFrequency lamPos dt = ν ∧
      dmdFrequency lamNeg dt = -ν ∧
      (snapshotWindow v 0 numCols).rank ≤ 1 ∧
      (stackedSnapshotMatrix v 0 mStack numCols).rank = 3 := by
  dsimp only
  set lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
  set lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
  set v : ℕ → M → ℂ := fun k p ↦ c₀ * u₀ p + cPos * lamPos ^ k * u₀ p + cNeg * lamNeg ^ k * u₀ p
  obtain ⟨hf0, hfPos, hfNeg, hlam⟩ := dmdFrequency_background_osc_triple hdt hν hnyq
  have hle1 : (snapshotWindow v 0 numCols).rank ≤ 1 := by
    let L₀ : Matrix M (Fin 1) ℂ := Matrix.of fun p _ ↦ u₀ p
    let R₀ : Matrix (Fin 1) (Fin numCols) ℂ :=
      Matrix.of fun _ j ↦ c₀ + cPos * lamPos ^ j.val + cNeg * lamNeg ^ j.val
    have hfac : snapshotWindow v 0 numCols = L₀ * R₀ := by
      ext p j; rw [snapshotWindow_apply, zero_add, Matrix.mul_apply, Fin.sum_univ_one]
      simp only [v, L₀, R₀, Matrix.of_apply]; ring
    rw [hfac]
    exact (Matrix.rank_mul_le_left L₀ R₀).trans (L₀.rank_le_card_width.trans (by simp))
  let coeff : Fin 3 → ℂ := ![c₀, cPos, cNeg]
  have hcoeff : ∀ q : Fin 3, coeff q ≠ 0 := fun q ↦ by
    fin_cases q <;> simp [coeff, hc₀, hcPos, hcNeg]
  have htraj : v = fun k p ↦ ∑ q : Fin 3, coeff q * (![1, lamPos, lamNeg] q) ^ k * u₀ p := by
    ext k p; simp [v, coeff, Fin.sum_univ_three]
  refine ⟨hf0, hfPos, hfNeg, hle1, ?_⟩
  rw [htraj]
  exact rank_stackedSnapshotMatrix_sum_pow_eq hu₀ hcoeff hlam (by omega) hn

/-- **Convection benchmark delay-stacking rank (`mStack = 5`, `numCols = 495`, `500` snapshots)**:
at stacking depth `5` with `495` columns, `stackedSnapshotMatrix` on a nonzero stationary
background mode plus a Nyquist-resolved oscillatory conjugate pair has exact rank `3`. -/
theorem rank_stackedSnapshotMatrix_boussinesq_benchmark_eq_three {M : Type*}
    {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0) {c₀ cPos cNeg : ℂ} (hc₀ : c₀ ≠ 0) (hcPos : cPos ≠ 0)
    (hcNeg : cNeg ≠ 0) {dt ν : ℝ} (hdt : 0 < dt) (hν : 0 < ν) (hnyq : 2 * ν * dt < 1) :
    (stackedSnapshotMatrix
      (fun k p ↦
        c₀ * u₀ p +
          cPos * (Complex.exp (Complex.I * (2 * Real.pi * ν * dt))) ^ k * u₀ p +
          cNeg * (Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))) ^ k * u₀ p)
      0 5 495).rank = 3 :=
  (rank_stackedSnapshotMatrix_background_plus_oscillatory_eq_three hu₀ hc₀ hcPos hcNeg hdt hν hnyq
    (mStack := 5) (numCols := 495) (by omega) (by omega)).2.2.2.2

/-- **Oscillatory non-Newtonian Boussinesq PDE Hankel rank-`3` theorem**: for any Boussinesq
parameters `P` with vertical gravity `P.gravity = ![0, -g₀]`, `0 < P.etaZero`, nonzero shear
`γDot ≠ 0`, nonzero oscillation `a₁ ≠ 0`, Nyquist-resolved frequency `0 < ν` (`2 * ν * dt < 1`,
`0 < dt`), and node family `nodes : Fin M → EuclideanSpace ℝ (Fin 2)` with at least one node
having nonzero background velocity `a₀ + γDot * nodes q₀ 1 ≠ 0`, the time-dependent fields
`(oscillatoryCouetteShear a₀ a₁ (2π ν) γDot, oscillatoryStratifiedPressure P g₀ T₀ α a₁ (2π ν),
stratifiedTemp T₀ α)` solve `IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω` with strictly
positive shear rate and viscosity, while the Hankel-stacked horizontal velocity snapshot matrix at
depth `2 ≤ mStack` and `3 ≤ numCols` has exact rank `3`, resolving `1` (`ν = 0`) and
`exp(±i * 2π * ν * dt)` (`±ν`). -/
theorem oscillatory_boussinesq_hankel_rank_three {P : BoussinesqParams} {g₀ : ℝ}
    (hgrav : P.gravity = WithLp.toLp 2 ![0, -g₀]) (heta : 0 < P.etaZero)
    (T₀ α a₀ : ℝ) {a₁ γDot dt ν : ℝ} (ha₁ : a₁ ≠ 0) (hγ : γDot ≠ 0)
    (hdt : 0 < dt) (hν : 0 < ν) (hnyq : 2 * ν * dt < 1)
    {M : ℕ} (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (hq₀ : ∃ q₀ : Fin M, a₀ + γDot * nodes q₀ 1 ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) {mStack numCols : ℕ}
    (hm : 2 ≤ mStack) (hn : 3 ≤ numCols) :
    let omega : ℝ := 2 * Real.pi * ν
    let v := oscillatoryCouetteShear a₀ a₁ omega γDot
    let p := oscillatoryStratifiedPressure P g₀ T₀ α a₁ omega
    let T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ stratifiedTemp T₀ α
    let lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
    let lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
    let snap : ℕ → Fin M → ℂ := fun k q ↦ (v ((k : ℝ) * dt) (nodes q) 0 : ℂ)
    IsNonNewtonianBoussinesqSolutionOn P Set.univ Ω v p T ∧
      (∀ t x, shearRate (v t) x = |γDot| ∧ 0 < shearRate (v t) x ∧
        0 < powerLawViscosity P.etaZero P.powerIndex (v t) x) ∧
      dmdFrequency (1 : ℂ) dt = 0 ∧ dmdFrequency lamPos dt = ν ∧ dmdFrequency lamNeg dt = -ν ∧
      (stackedSnapshotMatrix snap 0 mStack numCols).rank = 3 := by
  dsimp only
  set omega : ℝ := 2 * Real.pi * ν
  set v := oscillatoryCouetteShear a₀ a₁ omega γDot
  set lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ν * dt))
  set lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * ν * dt))
  set snap : ℕ → Fin M → ℂ := fun k q ↦ (v ((k : ℝ) * dt) (nodes q) 0 : ℂ)
  have hsol := isNonNewtonianBoussinesqSolutionOn_oscillatoryCouetteShear P hgrav T₀ α a₀ a₁
    omega γDot Set.univ Ω
  have hrheo : ∀ t x, shearRate (v t) x = |γDot| ∧ 0 < shearRate (v t) x ∧
      0 < powerLawViscosity P.etaZero P.powerIndex (v t) x := fun t x ↦ by
    have hsr : shearRate (v t) x = |γDot| := shearRate_oscillatoryCouetteShear a₀ a₁ omega γDot t x
    have hsr_pos : 0 < shearRate (v t) x := hsr.symm ▸ abs_pos.mpr hγ
    exact ⟨hsr, hsr_pos, powerLawViscosity_pos heta P.powerIndex hsr_pos⟩
  obtain ⟨hf0, hfPos, hfNeg, hlam⟩ := dmdFrequency_background_osc_triple hdt hν hnyq
  let u : Fin 3 → Fin M → ℂ :=
    ![fun q ↦ ((a₀ + γDot * nodes q 1 : ℝ) : ℂ),
      fun _ ↦ ((a₁ / 2 : ℝ) : ℂ), fun _ ↦ ((a₁ / 2 : ℝ) : ℂ)]
  have hsnap_eq : snap = fun k q ↦ ∑ j : Fin 3, ((![1, lamPos, lamNeg] : Fin 3 → ℂ) j) ^ k *
      u j q := by
    ext k q
    have hcos : ((Real.cos (omega * ((k : ℝ) * dt)) : ℝ) : ℂ) = (lamPos ^ k + lamNeg ^ k) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; simp only [lamPos, lamNeg, ← Complex.exp_nat_mul]
      congr 1; congr 1 <;> congr 1 <;> (simp only [omega]; push_cast; ring)
    dsimp only [snap, v]
    rw [oscillatoryCouetteShear_apply_zero, Fin.sum_univ_three]
    change ((a₀ + a₁ * Real.cos (omega * ((k : ℝ) * dt)) + γDot * nodes q 1 : ℝ) : ℂ) =
      1 ^ k * ((a₀ + γDot * nodes q 1 : ℝ) : ℂ) +
        lamPos ^ k * ((a₁ / 2 : ℝ) : ℂ) + lamNeg ^ k * ((a₁ / 2 : ℝ) : ℂ)
    simp only [Complex.ofReal_add, Complex.ofReal_mul, hcos]; push_cast; ring
  obtain ⟨q₀, hq₀_ne⟩ := hq₀
  refine ⟨hsol, hrheo, hf0, hfPos, hfNeg, ?_⟩
  rw [hsnap_eq]
  refine rank_stackedSnapshotMatrix_three_modes_eq hlam ⟨q₀, fun j ↦ ?_⟩ hm hn
  fin_cases j <;>
    exact Complex.ofReal_ne_zero.mpr (by first | exact hq₀_ne | exact div_ne_zero ha₁ two_ne_zero)

/-- **Oscillatory non-Newtonian Boussinesq benchmark synthesis (`mStack = 5`, `numCols = 495`,
`500` snapshots)**: on `unitSquareMembrane` at `dt = 1 / 500` and `ν = 1`, the oscillatory
Couette–Boussinesq fields solve `IsNonNewtonianBoussinesqSolutionOn` for both shear-thinning
(`n = 3 / 5`) and Newtonian (`n = 1`) parameters with `η_thin < η_newt = η₀`, while the
unstacked midpoint snapshot window collapses to rank `≤ 1` and `stackedSnapshotMatrix` at
`mStack = 5`, `495` columns recovers exact rank `3` along with frequencies `0` and `±1`. -/
theorem oscillatory_boussinesq_couette_shearThinning_and_newtonian :
    let P_thin : BoussinesqParams := ⟨1, 1, 1, 1, 1, 3 / 5, 0, WithLp.toLp 2 ![0, -1]⟩
    let P_newt : BoussinesqParams := ⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩
    let omega : ℝ := 2 * Real.pi
    let v := oscillatoryCouetteShear 1 1 omega 2
    let p_thin := oscillatoryStratifiedPressure P_thin 1 0 1 1 omega
    let p_newt := oscillatoryStratifiedPressure P_newt 1 0 1 1 omega
    let T : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ stratifiedTemp 0 1
    let nodes : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]
    let dt : ℝ := 1 / 500
    let snap : ℕ → Fin 1 → ℂ := fun k q ↦ (v ((k : ℝ) * dt) (nodes q) 0 : ℂ)
    let lamPos : ℂ := Complex.exp (Complex.I * (2 * Real.pi * 1 * dt))
    let lamNeg : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * 1 * dt))
    P_thin.powerIndex = 3 / 5 ∧ P_newt.powerIndex = 1 ∧
      IsNonNewtonianBoussinesqSolutionOn P_thin Set.univ unitSquareMembrane v p_thin T ∧
      IsNonNewtonianBoussinesqSolutionOn P_newt Set.univ unitSquareMembrane v p_newt T ∧
      (∀ t x,
        powerLawViscosity P_thin.etaZero P_thin.powerIndex (v t) x <
          powerLawViscosity P_newt.etaZero P_newt.powerIndex (v t) x ∧
        powerLawViscosity P_newt.etaZero P_newt.powerIndex (v t) x = P_newt.etaZero) ∧
      dmdFrequency (1 : ℂ) dt = 0 ∧ dmdFrequency lamPos dt = 1 ∧ dmdFrequency lamNeg dt = -1 ∧
      (snapshotWindow snap 0 495).rank ≤ 1 ∧ (stackedSnapshotMatrix snap 0 5 495).rank = 3 := by
  dsimp only
  have homega : (2 * Real.pi : ℝ) = 2 * Real.pi * 1 := (mul_one _).symm
  have hthin := oscillatory_boussinesq_hankel_rank_three
    (P := (⟨1, 1, 1, 1, 1, 3 / 5, 0, WithLp.toLp 2 ![0, -1]⟩ : BoussinesqParams))
    (g₀ := 1) rfl (by norm_num) 0 1 (a₀ := 1) (a₁ := 1) (γDot := 2) (dt := 1 / 500) (ν := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]) ⟨0, by norm_num⟩ unitSquareMembrane
    (mStack := 5) (numCols := 495) (by omega) (by omega)
  have hnewt : IsNonNewtonianBoussinesqSolutionOn
      (⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩ : BoussinesqParams)
      Set.univ unitSquareMembrane (oscillatoryCouetteShear 1 1 (2 * Real.pi) 2)
      (oscillatoryStratifiedPressure ⟨1, 1, 1, 1, 1, 1, 0, WithLp.toLp 2 ![0, -1]⟩
        1 0 1 1 (2 * Real.pi)) (fun _ ↦ stratifiedTemp 0 1) := by
    rw [homega]
    exact isNonNewtonianBoussinesqSolutionOn_oscillatoryCouetteShear _ rfl 0 1 1 1
      (2 * Real.pi * 1) 2 Set.univ unitSquareMembrane
  have hvisc : ∀ t x,
      powerLawViscosity 1 (3 / 5) (oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 t) x <
        powerLawViscosity 1 1 (oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 t) x ∧
      powerLawViscosity 1 1 (oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 t) x = 1 := by
    intro t x
    rw [powerLawViscosity_oscillatoryCouetteShear, powerLawViscosity_oscillatoryCouetteShear]
    refine ⟨powerLawViscosity_lt_of_powerIndex_lt (by norm_num) (by norm_num)
      (by rw [shearRate_couetteShear_of_pos (by norm_num)]; norm_num),
      powerLawViscosity_one 1 (couetteShear 2) x⟩
  have hle1 : (snapshotWindow (fun k (q : Fin 1) ↦
      ((oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 ((k : ℝ) * (1 / 500))
        (WithLp.toLp 2 ![1 / 2, 1 / 2]) 0 : ℝ) : ℂ)) 0 495).rank ≤ 1 := by
    let L₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R₀ : Matrix (Fin 1) (Fin 495) ℂ := Matrix.of fun _ j ↦
      ((oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 ((j.val : ℝ) * (1 / 500))
        (WithLp.toLp 2 ![1 / 2, 1 / 2]) 0 : ℝ) : ℂ)
    have hfac : snapshotWindow (fun k (q : Fin 1) ↦
        ((oscillatoryCouetteShear 1 1 (2 * Real.pi) 2 ((k : ℝ) * (1 / 500))
          (WithLp.toLp 2 ![1 / 2, 1 / 2]) 0 : ℝ) : ℂ)) 0 495 = L₀ * R₀ := by
      ext q j; have hq : q = 0 := Subsingleton.elim q 0; subst hq; simp [L₀, R₀]
    rw [hfac]; exact (Matrix.rank_mul_le_left L₀ R₀).trans (L₀.rank_le_card_width.trans (by simp))
  rcases hthin with ⟨hsol_thin, _, hf0, hfPos, hfNeg, hrank⟩
  refine ⟨rfl, rfl, by simpa only [← homega] using hsol_thin, hnewt, hvisc,
    hf0, hfPos, hfNeg, hle1, by simpa only [← homega] using hrank⟩
end BoussinesqConvectionDMD
attribute [nolint defsWithUnderscore] membraneDiscreteEigenval sampledMembraneModalTrajectory
  membraneDelayTransitionMatrix dmdSpectrumPoint highPowerModes stationaryLeftSingular
  stationarySingularVal stationaryRightSingular
end Papers.arxiv_2203_04728
