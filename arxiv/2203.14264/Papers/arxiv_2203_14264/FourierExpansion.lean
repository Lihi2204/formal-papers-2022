module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2203_14264.SystemModel
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Section III-A: Pattern-Division Multiplexing and Continuous-Discrete Fourier Transformation

This module formalizes the one-dimensional and three-dimensional Fourier series expansions,
continuous-discrete electromagnetic wave and transmit power transformations, and finite-item
Fourier truncation approximations from Section III-A of Zijian Zhang and Linglong Dai,
"Pattern-Division Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`), in Lean with
standard axioms.

## Main declarations

- `fourierBasis1D`, `fourierProj1D`: 1D phase-centered Fourier basis functions $\Psi_n(t)$ and
  projection coefficients $F_n$ on $[a, b] \subset \mathbb{R}$, bridged to Mathlib's `fourier`
  characters and `fourierCoeffOn` on `AddCircle (b - a)` (`fourierBasis1D_eq_fourier`,
  `fourierProj1D_eq_fourierCoeffOn`, `fourierProj1D_mul_fourierBasis1D`, `norm_fourierProj1D_sq`).
- `integral_conj_fourierBasis1D_mul`, `hasSum_norm_fourierProj1D_sq`, `tsum_norm_fourierProj1D_sq`,
  `tsum_norm_fourierProj1D_sq_of_continuousOn`, `eqOn_Icc_of_fourierProj1D_eq`: Orthonormality,
  1D Parseval energy identity, and continuous uniqueness on $[a, b]$.
- `hasSum_fourierBasis1D_expansion`, `fourier_series_expansion_1d`: Pointwise 1D Fourier series
  expansion $f(t) = \sum_{n \in \mathbb{Z}} F_n \Psi_n(t)$ on $[a, b]$ under endpoint periodicity
  $f(a) = f(b)$ and absolute coefficient summability.
- `symmetricPartialSum_fourierBasis1D_endpoints_eq`, `tsum_fourierBasis1D_endpoints_eq`,
  `errata_lemma1_nonperiodic_counterexample`: Endpoint periodicity of 1D Fourier partial sums
  and series, and explicit counterexample $f(t) = t$ on $[0, 1]$ ruling out pointwise limits of
  symmetric partial sums or unconditional series on $[a, b]$ without $f(a) = f(b)$.
- `fourierBasis3D`, `IsOrthonormalModeSet`, `greenFourierCoeff`, `patternFromCoeffs`: 3D spatial
  Fourier basis $\Psi_{\mathbf{n}}(\mathbf{s})$, orthonormal mode sets on
  $(\mathcal{S}_{\mathrm{T}}, \mu)$, spatial Fourier transform $\bm{\Omega}_{k,\mathbf{n}}$ of the
  dyadic Green function $\mathbf{G}_k(\mathbf{s})$, and infinite Fourier series pattern synthesis
  $\bm{\theta}_k(\mathbf{s}) = \sum_{\mathbf{n} \in \mathbb{Z}^3} \Psi_{\mathbf{n}}(\mathbf{s})
  \mathbf{w}_{k,\mathbf{n}}$.
- `modeRange1D`, `modeBox3D`, `numFourierModes`, `card_modeRange1D`, `card_modeBox3D`,
  `numFourierModes_apply`, `numFourierModes_sim_eq_36`: Symmetric 1D/3D truncated frequency index
  sets and total mode count $N_F = (N_x + 1)(N_y + 1)(N_z + 1)$ (evaluating to $N_F = 36$ for
  $(N_x, N_y, N_z) = (5, 5, 0)$).
- `truncatedPattern`, `truncatedChannelGain`, `truncatedPower`,
  `channelGainVec_truncatedPattern_eq`, `patternPower_truncatedPattern_eq`: Finite-mode pattern
  synthesis and exact continuous-discrete channel gain and transmit power identities on truncated
  Fourier subspaces.
- `channelGainVec_patternFromCoeffs_eq_tsum_of_summable_integral_norm`,
  `channelGainVec_patternFromCoeffs_eq_tsum`, `truncatedPower_le_tsum`,
  `tsum_sub_truncatedPower_eq_tail`, `tsum_sub_truncatedChannelGain_eq_tail`,
  `norm_tsum_sub_truncatedChannelGain_le`, `tendsto_truncatedChannelGain_atTop`,
  `tendsto_truncatedPower_atTop`, `patternPower_patternFromCoeffs_eq_tsum`: Infinite-mode
  continuous-discrete wave and power transformations, Bessel inequality, exact tail truncation
  residuals, and dominated-convergence $L^2$ Parseval identity for `patternFromCoeffs`.

## Source correspondence

- Section III-A, Lemma 1, Eqs. (9), (10a), (10b): `fourierProj1D`, `fourierBasis1D`,
  `hasSum_fourierBasis1D_expansion`, `fourier_series_expansion_1d`,
  `errata_lemma1_nonperiodic_counterexample`.
- Section III-A, Eqs. (11)–(12): `fourierBasis3D`, `patternFromCoeffs`.
- Section III-A, Corollary 1, Eqs. (13)–(14): `greenFourierCoeff`,
  `matVecMul_greenFourierCoeff`, `channelGainVec_patternFromCoeffs_eq_tsum`,
  `channelGainVec_truncatedPattern_eq`.
- Section III-A, Corollary 2, Eq. (15): `IsOrthonormalModeSet`,
  `patternPower_truncatedPattern_eq`, `patternPower_patternFromCoeffs_eq_tsum`.
- Section III-A, Proposition 1, Eqs. (16a)–(16b) and Section III-B,
  Eq. (28): `modeRange1D`, `modeBox3D`, `numFourierModes`,
  `truncatedPattern`, `truncatedChannelGain`, `truncatedPower`,
  `tsum_sub_truncatedPower_eq_tail`, `tsum_sub_truncatedChannelGain_eq_tail`,
  `norm_tsum_sub_truncatedChannelGain_le`.
- Section IV-A, simulation mode count $N_x = 5, N_y = 5, N_z = 0 \implies N_F = 36$:
  `numFourierModes_sim_eq_36`.

## Formalization Notes

- **Section III-A, Lemma 1 (lines 234–246, Eq. (9))**: The statement in `arXiv:2203.14264v1` asserts
  that every continuous, absolutely integrable function $f : [a, b] \to \mathbb{C}$ satisfies the
  pointwise equality $f(t) = \sum_{n=-\infty}^{\infty} F_n \Psi_n(t)$ for all $t \in [a, b]$.
  Because every basis function $\Psi_n$ satisfies $\Psi_n(b) = \Psi_n(a)$
  (`fourierBasis1D_endpoints_eq`), any symmetric partial sum $\sum_{n=-N}^N c_n \Psi_n(t)$ or series
  $\sum_{n \in \mathbb{Z}} c_n \Psi_n(t)$ takes equal values at $t = a$ and $t = b$
  (`symmetricPartialSum_fourierBasis1D_endpoints_eq`, `tsum_fourierBasis1D_endpoints_eq`).
  Consequently, pointwise equality or symmetric partial-sum convergence on all of $[a, b]$ cannot
  hold when $f(a) \neq f(b)$, as demonstrated by the continuous, integrable function $f(t) = t$ on
  $[0, 1]$ (`errata_lemma1_nonperiodic_counterexample`), nor at interior points without Fourier
  series convergence hypotheses. Adding endpoint periodicity $f(a) = f(b)$ and absolute summability
  $\sum_{n \in \mathbb{Z}} |F_n| < \infty$ restores uniform and pointwise equality on all of
  $[a, b]$ (`hasSum_fourierBasis1D_expansion`, `fourier_series_expansion_1d`), while $L^2$ energy
  equality holds for all square-integrable (and in particular all continuous) functions on $[a, b]$
  without periodicity (`tsum_norm_fourierProj1D_sq`, `tsum_norm_fourierProj1D_sq_of_continuousOn`).
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix Set Filter
open scoped ComplexOrder InnerProductSpace Interval Matrix.Norms.Elementwise
open scoped Papers.arxiv_2203_14264

/-! ### Section III-A: 1D Fourier Basis and Projection Coefficients on $[a, b]$ -/

/-- One-dimensional phase-centered Fourier basis function
$\Psi_n(t) = \frac{1}{\sqrt{b - a}} \exp\!\left(\frac{\mathrm{j}2\pi n}{b - a}
\left(t - \frac{b - a}{2}\right)\right)$ on $[a, b] \subset \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def fourierBasis1D (a b : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (1 / Real.sqrt (b - a)) *
    Complex.exp (Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2))

theorem fourierBasis1D_def (a b : ℝ) (n : ℤ) (t : ℝ) :
    fourierBasis1D a b n t =
      (1 / Real.sqrt (b - a)) *
        Complex.exp (Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2)) := by
  rfl

/-- One-dimensional Fourier projection coefficient
$F_n = \frac{1}{\sqrt{b - a}} \int_a^b f(t)\exp\!\left(\frac{-\mathrm{j}2\pi n}{b - a}
\left(t - \frac{b - a}{2}\right)\right)\mathrm{d}t$ of $f : \mathbb{R} \to \mathbb{C}$ on
$[a, b]$. -/
@[nolint defsWithUnderscore]
noncomputable def fourierProj1D (a b : ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / Real.sqrt (b - a)) *
    ∫ t in a..b, f t *
      Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2))

theorem fourierProj1D_def (a b : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    fourierProj1D a b f n =
      (1 / Real.sqrt (b - a)) *
        ∫ t in a..b, f t *
          Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2)) := by
  rfl

/-- Pointwise modulus of `fourierBasis1D`: for $a < b$, $|\Psi_n(t)| = 1 / \sqrt{b - a}$. -/
theorem norm_fourierBasis1D {a b : ℝ} (hab : a < b) (n : ℤ) (t : ℝ) :
    ‖fourierBasis1D a b n t‖ = 1 / Real.sqrt (b - a) := by
  unfold fourierBasis1D
  have hexp :
      Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2) =
        ((2 * Real.pi * (n : ℝ) / (b - a) * (t - (b - a) / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_pos.mpr (sub_pos.mpr hab)).le]

/-- Expresses `fourierBasis1D` in terms of Mathlib's additive-circle character `fourier n` on
`AddCircle (b - a)`. -/
theorem fourierBasis1D_eq_fourier {a b : ℝ} (hab : a < b) (n : ℤ) (t : ℝ) :
    fourierBasis1D a b n t =
      (1 / Real.sqrt (b - a)) * Complex.exp (-Complex.I * Real.pi * (n : ℂ)) *
        fourier n (t : AddCircle (b - a)) := by
  unfold fourierBasis1D
  rw [fourier_coe_apply, mul_assoc (1 / (Real.sqrt (b - a) : ℂ)), ← Complex.exp_add]
  congr 2
  have hba : ((b : ℂ) - (a : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  push_cast
  field_simp [hba]
  ring

/-- The 1D Fourier basis function $\Psi_n$ is $(b - a)$-periodic. -/
theorem fourierBasis1D_add_period {a b : ℝ} (hab : a < b) (n : ℤ) (t : ℝ) :
    fourierBasis1D a b n (t + (b - a)) = fourierBasis1D a b n t := by
  rw [fourierBasis1D_eq_fourier hab, fourierBasis1D_eq_fourier hab]
  have hper : ((t + (b - a) : ℝ) : AddCircle (b - a)) = (t : AddCircle (b - a)) :=
    AddCircle.coe_add_period (b - a) t
  rw [hper]

/-- Every 1D Fourier basis function $\Psi_n$ takes equal values at the interval endpoints $a$ and
$b$. -/
theorem fourierBasis1D_endpoints_eq {a b : ℝ} (hab : a < b) (n : ℤ) :
    fourierBasis1D a b n b = fourierBasis1D a b n a := by
  have h := fourierBasis1D_add_period hab n a
  have hab_eq : a + (b - a) = b := by ring
  rwa [hab_eq] at h

/-- Expresses `fourierProj1D` in terms of Mathlib's `fourierCoeffOn` on $[a, b]$. -/
theorem fourierProj1D_eq_fourierCoeffOn {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) (n : ℤ) :
    fourierProj1D a b f n =
      Real.sqrt (b - a) * Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
        fourierCoeffOn hab f n := by
  unfold fourierProj1D
  rw [fourierCoeffOn_eq_integral]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : ((b : ℂ) - (a : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  have hsqrt_ne : (Real.sqrt (b - a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hba)
  have hfun :
      (fun t : ℝ ↦
        f t * Complex.exp (-Complex.I * 2 * Real.pi * (n : ℂ) / (b - a) * (t - (b - a) / 2))) =
      fun t : ℝ ↦
        Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
          (fourier (-n) (t : AddCircle (b - a)) • f t) := by
    ext t
    rw [fourier_coe_apply, smul_eq_mul, mul_comm (f t), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hba_ne]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, real_smul]
  have hsq : (Real.sqrt (b - a) : ℂ) * (Real.sqrt (b - a) : ℂ) = (b : ℂ) - (a : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hba.le
  push_cast
  calc
    1 / (Real.sqrt (b - a) : ℂ) *
        (Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
          ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x) =
      (Real.sqrt (b - a) : ℂ) * (1 / ((Real.sqrt (b - a) : ℂ) * (Real.sqrt (b - a) : ℂ))) *
        Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
        ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x := by
      field_simp [hsqrt_ne]
    _ = (Real.sqrt (b - a) : ℂ) * Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
          (1 / ((b : ℂ) - (a : ℂ)) *
            ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x) := by
      rw [hsq]
      ring

/-- The phase-centering factors in `fourierProj1D` and `fourierBasis1D` cancel in each term
$F_n \Psi_n(t)$, yielding the standard Fourier series term
$\hat{f}(n)\,e^{\mathrm{j}2\pi n t / (b - a)}$. -/
theorem fourierProj1D_mul_fourierBasis1D {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) (n : ℤ) (t : ℝ) :
    fourierProj1D a b f n * fourierBasis1D a b n t =
      fourierCoeffOn hab f n * fourier n (t : AddCircle (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt_ne : (Real.sqrt (b - a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hba)
  rw [fourierProj1D_eq_fourierCoeffOn hab, fourierBasis1D_eq_fourier hab]
  have hexp :
      Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * (n : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * Real.pi * (n : ℂ) + -Complex.I * Real.pi * (n : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hsqrt : (Real.sqrt (b - a) : ℂ) * (1 / (Real.sqrt (b - a) : ℂ)) = 1 :=
    mul_one_div_cancel hsqrt_ne
  calc
    (Real.sqrt (b - a) : ℂ) * Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
        fourierCoeffOn hab f n *
        (1 / (Real.sqrt (b - a) : ℂ) * Complex.exp (-Complex.I * Real.pi * (n : ℂ)) *
          fourier n (t : AddCircle (b - a))) =
      ((Real.sqrt (b - a) : ℂ) * (1 / (Real.sqrt (b - a) : ℂ))) *
        (Complex.exp (Complex.I * Real.pi * (n : ℂ)) *
          Complex.exp (-Complex.I * Real.pi * (n : ℂ))) *
        (fourierCoeffOn hab f n * fourier n (t : AddCircle (b - a))) := by
      ring
    _ = fourierCoeffOn hab f n * fourier n (t : AddCircle (b - a)) := by
      rw [hsqrt, hexp, one_mul, one_mul]

/-- Squared modulus relation $|F_n|^2 = (b - a)\,|\hat{f}(n)|^2$ between `fourierProj1D` and
`fourierCoeffOn`. -/
theorem norm_fourierProj1D_sq {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) (n : ℤ) :
    ‖fourierProj1D a b f n‖ ^ 2 = (b - a) * ‖fourierCoeffOn hab f n‖ ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourierProj1D_eq_fourierCoeffOn hab, norm_mul, norm_mul]
  have hexp :
      Complex.I * Real.pi * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hba.le]

/-- Orthonormality of the 1D Fourier basis functions $\{\Psi_n\}_{n \in \mathbb{Z}}$ on $[a, b]$:
$\int_a^b \overline{\Psi_m(t)}\,\Psi_n(t)\,\mathrm{d}t = \delta_{m,n}$. -/
theorem integral_conj_fourierBasis1D_mul {a b : ℝ} (hab : a < b) (m n : ℤ) :
    (∫ t in a..b, star (fourierBasis1D a b m t) * fourierBasis1D a b n t) =
      if m = n then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsq : (Real.sqrt (b - a) : ℂ) * (Real.sqrt (b - a) : ℂ) = (b : ℂ) - (a : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hba.le
  have hfun :
      (fun t : ℝ ↦ star (fourierBasis1D a b m t) * fourierBasis1D a b n t) =
        fun t : ℝ ↦
          (star (Complex.exp (-Complex.I * Real.pi * (m : ℂ))) *
            Complex.exp (-Complex.I * Real.pi * (n : ℂ))) *
            ((1 / ((b : ℂ) - (a : ℂ))) *
              (fourier (-m) (t : AddCircle (b - a)) •
                fourier n (t : AddCircle (b - a)))) := by
    ext t
    rw [fourierBasis1D_eq_fourier hab m t, fourierBasis1D_eq_fourier hab n t]
    have hstar_fourier :
        star (fourier m (t : AddCircle (b - a))) = fourier (-m) (t : AddCircle (b - a)) := by
      rw [fourier_neg, RCLike.star_def]
    have hstar_sqrt :
        star (1 / (Real.sqrt (b - a) : ℂ)) = 1 / (Real.sqrt (b - a) : ℂ) := by
      simp
    simp only [star_mul, hstar_fourier, hstar_sqrt, smul_eq_mul]
    rw [← hsq]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcoeff := TauCeti.fourierCoeffOn_fourier hab n m
  rw [fourierCoeffOn_eq_integral] at hcoeff
  rw [real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub] at hcoeff
  rw [hcoeff, Pi.single_apply]
  split_ifs with hmn
  · subst hmn
    rw [mul_one, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
    have hexp :
        -Complex.I * Real.pi * (m : ℂ) = ((-(Real.pi * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [Complex.normSq_eq_norm_sq, hexp, Complex.norm_exp_ofReal_mul_I, one_pow,
      Complex.ofReal_one]
  · rw [mul_zero]

/-- **1D Parseval identity (`HasSum` form)**: For any square-integrable function $f$ on $(a, b]$,
$\sum_{n \in \mathbb{Z}} |F_n|^2 = \int_a^b |f(t)|^2\,\mathrm{d}t$. -/
theorem hasSum_norm_fourierProj1D_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n : ℤ ↦ ‖fourierProj1D a b f n‖ ^ 2) (∫ t in a..b, ‖f t‖ ^ 2) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h := (hasSum_sq_fourierCoeffOn hab hL2).const_smul (b - a)
  simp only [smul_eq_mul, ← norm_fourierProj1D_sq hab f] at h
  rwa [← mul_assoc, mul_inv_cancel₀ hba, one_mul] at h

/-- **1D Parseval identity (`tsum` form)**: For any square-integrable function $f$ on $(a, b]$,
$\sum_{n \in \mathbb{Z}} |F_n|^2 = \int_a^b |f(t)|^2\,\mathrm{d}t$. -/
theorem tsum_norm_fourierProj1D_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    (∑' n : ℤ, ‖fourierProj1D a b f n‖ ^ 2) = ∫ t in a..b, ‖f t‖ ^ 2 :=
  (hasSum_norm_fourierProj1D_sq hab hL2).tsum_eq

/-- **1D Parseval identity for continuous functions**: Every function $f : \mathbb{R} \to
\mathbb{C}$ continuous on $[a, b]$ satisfies $\sum_{n \in \mathbb{Z}} |F_n|^2 =
\int_a^b |f(t)|^2\,\mathrm{d}t$, without requiring endpoint periodicity $f(a) = f(b)$. -/
theorem tsum_norm_fourierProj1D_sq_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) :
    (∑' n : ℤ, ‖fourierProj1D a b f n‖ ^ 2) = ∫ t in a..b, ‖f t‖ ^ 2 := by
  have hL2 : MemLp f 2 (volume.restrict (Ioc a b)) :=
    (hf.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  exact tsum_norm_fourierProj1D_sq hab hL2

/-- Two continuous complex functions on $[a, b]$ with identical 1D Fourier projections $F_n$
for all $n \in \mathbb{Z}$ agree everywhere on $[a, b]$. -/
theorem eqOn_Icc_of_fourierProj1D_eq {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ n : ℤ, fourierProj1D a b f n = fourierProj1D a b g n) :
    EqOn f g (Icc a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt_ne : (Real.sqrt (b - a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hba)
  have hf' : ContinuousOn f [[a, b]] := by rwa [uIcc_of_le hab.le]
  have hg' : ContinuousOn g [[a, b]] := by rwa [uIcc_of_le hab.le]
  refine TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hab hf' hg' fun n ↦ ?_
  have hn := h n
  rw [fourierProj1D_eq_fourierCoeffOn hab, fourierProj1D_eq_fourierCoeffOn hab] at hn
  have hfactor :
      (Real.sqrt (b - a) : ℂ) * Complex.exp (Complex.I * Real.pi * (n : ℂ)) ≠ 0 :=
    mul_ne_zero hsqrt_ne (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hfactor hn

/-- **Pointwise 1D Fourier series expansion (`HasSum` form)**: If $f : \mathbb{R} \to \mathbb{C}$
is continuous on $[a, b]$, satisfies the periodic boundary condition $f(a) = f(b)$, and has
summable Fourier projections $\sum_{n \in \mathbb{Z}} |F_n| < \infty$, then
$\sum_{n \in \mathbb{Z}} F_n \Psi_n(t)$ converges to $f(t)$ at every point $t \in [a, b]$. -/
theorem hasSum_fourierBasis1D_expansion {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hper : f a = f b)
    (hsum : Summable (fourierProj1D a b f)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasSum (fun n : ℤ ↦ fourierProj1D a b f n * fourierBasis1D a b n t) (f t) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have : Fact (0 < b - a) := ⟨hba⟩
  let G : C(AddCircle (b - a), ℂ) :=
    ⟨AddCircle.liftIoc (b - a) a f,
      AddCircle.liftIoc_continuous (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])⟩
  have hcoeff (n : ℤ) : fourierCoeff G n = fourierCoeffOn hab f n := rfl
  have hG_sum : Summable (fourierCoeff G) := by
    refine Summable.of_norm ?_
    have hnorm :
        (fun n : ℤ ↦ ‖fourierCoeff G n‖) =
          fun n : ℤ ↦ (1 / Real.sqrt (b - a)) * ‖fourierProj1D a b f n‖ := by
      ext n
      rw [hcoeff, fourierProj1D_eq_fourierCoeffOn hab, norm_mul, norm_mul]
      have hexp :
          Complex.I * Real.pi * (n : ℂ) = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
        one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hba), one_mul]
    rw [hnorm]
    exact hsum.norm.mul_left (1 / Real.sqrt (b - a))
  have hpt := has_pointwise_sum_fourier_series_of_summable hG_sum (t : AddCircle (b - a))
  have hab' : ((b : ℝ) : AddCircle (b - a)) = (a : ℝ) := by
    simpa using AddCircle.coe_add_period (b - a) a
  have hGt : G (t : AddCircle (b - a)) = f t := by
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [hper, ← hab']
      exact AddCircle.liftIoc_coe_apply (by simp [hab])
    · exact AddCircle.liftIoc_coe_apply (by simp [hlt, ht.2])
  rw [hGt] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [fourierProj1D_mul_fourierBasis1D hab, hcoeff, smul_eq_mul]

/-- **Pointwise 1D Fourier series expansion (`tsum` form)**: If $f : \mathbb{R} \to \mathbb{C}$ is
continuous on $[a, b]$, satisfies $f(a) = f(b)$, and has summable Fourier projections, then
$f(t) = \sum_{n \in \mathbb{Z}} F_n \Psi_n(t)$ for all $t \in [a, b]$. -/
theorem fourier_series_expansion_1d {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hper : f a = f b)
    (hsum : Summable (fourierProj1D a b f)) {t : ℝ} (ht : t ∈ Icc a b) :
    f t = ∑' n : ℤ, fourierProj1D a b f n * fourierBasis1D a b n t :=
  (hasSum_fourierBasis1D_expansion hab hf hper hsum ht).tsum_eq.symm

/-- Any finite symmetric partial sum in the basis $\{\Psi_n\}_{n = -N}^{N}$ takes identical
values at the two endpoints $t = a$ and $t = b$. -/
theorem symmetricPartialSum_fourierBasis1D_endpoints_eq {a b : ℝ} (hab : a < b)
    (c : ℤ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourierBasis1D a b n b) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourierBasis1D a b n a := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourierBasis1D_endpoints_eq hab n]

/-- Any 1D series in the basis $\{\Psi_n\}_{n \in \mathbb{Z}}$ takes identical values at the two
endpoints $t = a$ and $t = b$. -/
theorem tsum_fourierBasis1D_endpoints_eq {a b : ℝ} (hab : a < b) (c : ℤ → ℂ) :
    (∑' n : ℤ, c n * fourierBasis1D a b n b) = ∑' n : ℤ, c n * fourierBasis1D a b n a := by
  refine tsum_congr fun n ↦ ?_
  rw [fourierBasis1D_endpoints_eq hab n]

/-- **Counterexample to unguarded 1D pointwise expansion without endpoint periodicity**:
On $[a, b] = [0, 1]$, the function $f(t) = t$ is continuous and integrable on $[0, 1]$, yet
no coefficient sequence $c : \mathbb{Z} \to \mathbb{C}$ (and in particular not $F_n$) can have its
symmetric partial sums $\sum_{n=-N}^N c_n \Psi_n(t)$ or unconditional sum
$\sum_{n \in \mathbb{Z}} c_n \Psi_n(t)$ converge pointwise to $f(t)$ on all of $[0, 1]$, because
both take identical values at $t = 0$ and $t = 1$ whereas $f(0) = 0 \neq 1 = f(1)$. -/
theorem errata_lemma1_nonperiodic_counterexample :
    (0 : ℝ) < 1 ∧
      ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (Icc 0 1) ∧
      IntegrableOn (fun t : ℝ ↦ (t : ℂ)) (Icc 0 1) volume ∧
      (¬ ∃ c : ℤ → ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
        Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourierBasis1D 0 1 n t)
          atTop (nhds (t : ℂ))) ∧
      (¬ ∃ c : ℤ → ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
        (t : ℂ) = ∑' n : ℤ, c n * fourierBasis1D 0 1 n t) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.continuousOn
  refine ⟨hab, hcont, hcont.integrableOn_Icc, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (left_mem_Icc.mpr hab.le)
    have h1 := hc 1 (right_mem_Icc.mpr hab.le)
    have heq :
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourierBasis1D 0 1 n 1) =
          fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourierBasis1D 0 1 n 0 :=
      funext fun N ↦ symmetricPartialSum_fourierBasis1D_endpoints_eq hab c N
    rw [heq] at h1
    have h01 : ((1 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := tendsto_nhds_unique h1 h0
    norm_num at h01
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (left_mem_Icc.mpr hab.le)
    have h1 := hc 1 (right_mem_Icc.mpr hab.le)
    rw [tsum_fourierBasis1D_endpoints_eq hab] at h1
    have h01 : ((1 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := h1.trans h0.symm
    norm_num at h01

/-! ### Section III-A: 3D Fourier Basis, Green Function Spectrum, and Pattern Synthesis -/

/-- Three-dimensional spatial Fourier basis function
$\Psi_{\mathbf{n}}(\mathbf{s}) = \frac{1}{\sqrt{A_{\mathrm{T}}}} \exp\!\left(\mathrm{j}2\pi
\left(\frac{n_x}{L_x}s_x + \frac{n_y}{L_y}s_y + \frac{n_z}{L_z}s_z\right)\right)$ for spatial
mode index $\mathbf{n} \in \mathbb{Z}^3$ and aperture coordinate $\mathbf{s} \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def fourierBasis3D (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (s : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 / Real.sqrt A_T) *
    Complex.exp (Complex.I * 2 * Real.pi * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ))

theorem fourierBasis3D_def (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    fourierBasis3D A_T L n s =
      (1 / Real.sqrt A_T) *
        Complex.exp (Complex.I * 2 * Real.pi * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ)) := by
  rfl

/-- At the zero spatial frequency $\mathbf{n} = \mathbf{0}$, the 3D Fourier basis is the constant
$1 / \sqrt{A_{\mathrm{T}}}$. -/
@[simp]
theorem fourierBasis3D_zero (A_T : ℝ) (L : Fin 3 → ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    fourierBasis3D A_T L 0 s = (1 / (Real.sqrt A_T : ℂ)) := by
  simp [fourierBasis3D]

/-- Pointwise modulus of the 3D Fourier basis: for $A_{\mathrm{T}} > 0$,
$|\Psi_{\mathbf{n}}(\mathbf{s})| = 1 / \sqrt{A_{\mathrm{T}}}$. -/
theorem norm_fourierBasis3D {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    ‖fourierBasis3D A_T L n s‖ = 1 / Real.sqrt A_T := by
  unfold fourierBasis3D
  have hexp :
      Complex.I * 2 * Real.pi * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ) =
        ((2 * Real.pi * ∑ i : Fin 3, (n i : ℝ) / L i * s i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_pos.mpr hA).le]

/-- Pointwise conjugate product $\overline{\Psi_{\mathbf{n}}(\mathbf{s})}\,\Psi_{\mathbf{n}}
(\mathbf{s}) = 1 / A_{\mathrm{T}}$ for $A_{\mathrm{T}} > 0$. -/
theorem star_fourierBasis3D_mul_self {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    star (fourierBasis3D A_T L n s) * fourierBasis3D A_T L n s = (1 / (A_T : ℂ)) := by
  rw [RCLike.star_def, RCLike.conj_mul, norm_fourierBasis3D hA]
  change ((1 / Real.sqrt A_T : ℝ) : ℂ) ^ 2 = 1 / (A_T : ℂ)
  rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt hA.le,
    Complex.ofReal_div, Complex.ofReal_one]

/-- Orthonormality predicate for a set $M \subseteq \mathbb{Z}^3$ of 3D Fourier modes on the
transmit aperture $(\mathcal{S}_{\mathrm{T}}, \mu)$:
$\int_{\mathcal{S}_{\mathrm{T}}} \overline{\Psi_{\mathbf{m}}(\mathbf{s})}\,
\Psi_{\mathbf{n}}(\mathbf{s})\,\mathrm{d}\mu(\mathbf{s}) = \delta_{\mathbf{m},\mathbf{n}}$ for all
$\mathbf{m}, \mathbf{n} \in M$. -/
@[nolint defsWithUnderscore]
def IsOrthonormalModeSet (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (M : Set (Fin 3 → ℤ)) : Prop :=
  ∀ m ∈ M, ∀ n ∈ M,
    (∫ s in S_T, star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s ∂μ) =
      if m = n then 1 else 0

theorem isOrthonormalModeSet_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (M : Set (Fin 3 → ℤ)) :
    IsOrthonormalModeSet μ S_T A_T L M ↔
      ∀ m ∈ M, ∀ n ∈ M,
        (∫ s in S_T, star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s ∂μ) =
          if m = n then 1 else 0 :=
  Iff.rfl

/-- Orthonormality of 3D Fourier modes is preserved under passing to a subset of modes. -/
theorem isOrthonormalModeSet_mono {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {S_T : Set (EuclideanSpace ℝ (Fin 3))} {A_T : ℝ} {L : Fin 3 → ℝ}
    {M₁ M₂ : Set (Fin 3 → ℤ)} (hsub : M₁ ⊆ M₂)
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L M₂) :
    IsOrthonormalModeSet μ S_T A_T L M₁ :=
  fun m hm n hn ↦ hOrtho m (hsub hm) n (hsub hn)

/-- Any singleton mode $\{\mathbf{n}_0\}$ forms an orthonormal mode set on
$(\mathcal{S}_{\mathrm{T}}, \mu)$ whenever the aperture measure satisfies
$\mu.real(\mathcal{S}_{\mathrm{T}}) = A_{\mathrm{T}} > 0$. -/
theorem isOrthonormalModeSet_singleton (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) {A_T : ℝ} (hA : 0 < A_T)
    (hmeas : μ.real S_T = A_T) (L : Fin 3 → ℝ) (n₀ : Fin 3 → ℤ) :
    IsOrthonormalModeSet μ S_T A_T L {n₀} := by
  intro m hm n hn
  rw [mem_singleton_iff] at hm hn
  subst hm hn
  simp only [↓reduceIte, star_fourierBasis3D_mul_self hA, MeasureTheory.setIntegral_const,
    hmeas, real_smul]
  exact mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hA.ne')

/-- Right-multiplication linear map $M \mapsto \mathbf{M}\mathbf{w}$ on $3 \times 3$ complex
matrices for a fixed vector $\mathbf{w} \in \mathbb{C}^3$. -/
private def linearMap_matVecMulLeft (w : EuclideanSpace ℂ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun M := matVecMul M w
  map_add' A B := matVecMul_add_left A B w
  map_smul' c M := matVecMul_smul_left c M w

/-- Continuous linear map $M \mapsto \mathbf{M}\mathbf{w}$ on $3 \times 3$ complex matrices. -/
private noncomputable def continuousLinearMap_matVecMulLeft (w : EuclideanSpace ℂ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  { linearMap_matVecMulLeft w with
    cont := (linearMap_matVecMulLeft w).continuous_of_finiteDimensional }

@[simp]
private theorem continuousLinearMap_matVecMulLeft_apply (w : EuclideanSpace ℂ (Fin 3))
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    continuousLinearMap_matVecMulLeft w M = matVecMul M w := by
  rfl

/-- Spatial Fourier transform matrix
$\bm{\Omega}_{k,\mathbf{n}} = \int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\Psi_{\mathbf{n}}(\mathbf{s})\,\mathrm{d}\mu(\mathbf{s}) \in \mathbb{C}^{3 \times 3}$ of receiver
$k$'s dyadic Green function at spatial frequency index $\mathbf{n} \in \mathbb{Z}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def greenFourierCoeff (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (n : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∫ s in S_T, fourierBasis3D A_T L n s • G_k s ∂μ

theorem greenFourierCoeff_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (n : Fin 3 → ℤ) :
    greenFourierCoeff μ S_T A_T L G_k n =
      ∫ s in S_T, fourierBasis3D A_T L n s • G_k s ∂μ := by
  rfl

/-- Action of $\bm{\Omega}_{k,\mathbf{n}}$ on a coefficient vector $\mathbf{w} \in \mathbb{C}^3$
commutes with the spatial integral over $\mathcal{S}_{\mathrm{T}}$. -/
theorem matVecMul_greenFourierCoeff (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (n : Fin 3 → ℤ) (w : EuclideanSpace ℂ (Fin 3))
    (hInt : IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G_k s) S_T μ) :
    matVecMul (greenFourierCoeff μ S_T A_T L G_k n) w =
      ∫ s in S_T, fourierBasis3D A_T L n s • matVecMul (G_k s) w ∂μ := by
  unfold greenFourierCoeff
  have hcomm :
      (∫ s in S_T, matVecMul (fourierBasis3D A_T L n s • G_k s) w ∂μ) =
        matVecMul (∫ s in S_T, fourierBasis3D A_T L n s • G_k s ∂μ) w :=
    (continuousLinearMap_matVecMulLeft w).integral_comp_comm hInt
  simpa only [matVecMul_smul_left] using hcomm.symm

private theorem integrableOn_fourierBasis3D_smul_matVecMul
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (n : Fin 3 → ℤ) (w : EuclideanSpace ℂ (Fin 3))
    (hInt : IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G_k s) S_T μ) :
    IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • matVecMul (G_k s) w) S_T μ := by
  have hcomp : IntegrableOn (fun s ↦ matVecMul (fourierBasis3D A_T L n s • G_k s) w) S_T μ :=
    (continuousLinearMap_matVecMulLeft w).integrable_comp hInt
  simpa only [matVecMul_smul_left] using hcomp

/-- Infinite 3D Fourier series pattern representation
$\bm{\theta}_k(\mathbf{s}) = \sum_{\mathbf{n} \in \mathbb{Z}^3} \Psi_{\mathbf{n}}(\mathbf{s})
\mathbf{w}_{k,\mathbf{n}}$ synthesized from projection vectors
$\mathbf{w}_{k,\mathbf{n}} \in \mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def patternFromCoeffs (A_T : ℝ) (L : Fin 3 → ℝ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∑' n : Fin 3 → ℤ, fourierBasis3D A_T L n s • w_k n

theorem patternFromCoeffs_def (A_T : ℝ) (L : Fin 3 → ℝ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) :
    patternFromCoeffs A_T L w_k s = ∑' n : Fin 3 → ℤ, fourierBasis3D A_T L n s • w_k n := by
  rfl

/-! ### Section III-A: Finite-Item Fourier Truncation and Mode Counting -/

/-- Symmetric 1D integer frequency index range
$\{\lfloor -N/2 \rfloor, \dots, \lfloor N/2 \rfloor\} \subset \mathbb{Z}$ with $N + 1$ reserved
items. -/
@[nolint defsWithUnderscore]
def modeRange1D (N : ℕ) : Finset ℤ :=
  Finset.Icc ⌊-(N : ℚ) / 2⌋ ⌊(N : ℚ) / 2⌋

theorem modeRange1D_def (N : ℕ) :
    modeRange1D N = Finset.Icc ⌊-(N : ℚ) / 2⌋ ⌊(N : ℚ) / 2⌋ := by
  rfl

@[simp, grind =]
theorem mem_modeRange1D_iff (N : ℕ) (n : ℤ) :
    n ∈ modeRange1D N ↔ ⌊-(N : ℚ) / 2⌋ ≤ n ∧ n ≤ ⌊(N : ℚ) / 2⌋ :=
  Finset.mem_Icc

/-- Every 1D truncated mode range $\{\lfloor -N/2 \rfloor, \dots, \lfloor N/2 \rfloor\}$ contains
the zero frequency $0 \in \mathbb{Z}$. -/
theorem zero_mem_modeRange1D (N : ℕ) : (0 : ℤ) ∈ modeRange1D N := by
  rw [mem_modeRange1D_iff]
  have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  constructor
  · exact Int.floor_nonpos (by linarith)
  · exact Int.floor_nonneg.mpr (by linarith)

/-- Monotonicity of the 1D truncated mode range with respect to the truncation order $N$. -/
theorem modeRange1D_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    modeRange1D N₁ ⊆ modeRange1D N₂ := by
  intro n hn
  rw [mem_modeRange1D_iff] at hn ⊢
  have hN : (N₁ : ℚ) ≤ (N₂ : ℚ) := Nat.cast_le.mpr h
  refine ⟨le_trans (Int.floor_mono (by linarith)) hn.1,
    le_trans hn.2 (Int.floor_mono (by linarith))⟩

/-- Exact cardinality of the 1D truncated mode range:
$|\{\lfloor -N/2 \rfloor, \dots, \lfloor N/2 \rfloor\}| = N + 1$. -/
@[simp]
theorem card_modeRange1D (N : ℕ) : (modeRange1D N).card = N + 1 := by
  unfold modeRange1D
  rw [Int.card_Icc]
  have hdiff : ⌊(N : ℚ) / 2⌋ + 1 - ⌊-(N : ℚ) / 2⌋ = ((N + 1 : ℕ) : ℤ) := by
    let k := N / 2
    have hdiv := Nat.div_add_mod N 2
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · have hN : N = 2 * k := by omega
      have hf1 : ⌊(N : ℚ) / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff, hN]
        push_cast
        constructor <;> linarith
      have hf2 : ⌊-(N : ℚ) / 2⌋ = -(k : ℤ) := by
        rw [Int.floor_eq_iff, hN]
        push_cast
        constructor <;> linarith
      rw [hf1, hf2, hN]
      push_cast
      ring
    · have hN : N = 2 * k + 1 := by omega
      have hf1 : ⌊(N : ℚ) / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff, hN]
        push_cast
        constructor <;> linarith
      have hf2 : ⌊-(N : ℚ) / 2⌋ = -(k : ℤ) - 1 := by
        rw [Int.floor_eq_iff, hN]
        push_cast
        constructor <;> linarith
      rw [hf1, hf2, hN]
      push_cast
      ring
  rw [hdiff, Int.toNat_natCast]

/-- Three-dimensional Cartesian product box of reserved Fourier mode indices
$\{\mathbf{n} \in \mathbb{Z}^3 \mid \forall i,\; \lfloor -N_i/2 \rfloor \le n_i \le
\lfloor N_i/2 \rfloor\}$. -/
@[nolint defsWithUnderscore]
def modeBox3D (N : Fin 3 → ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i ↦ modeRange1D (N i)

theorem modeBox3D_def (N : Fin 3 → ℕ) :
    modeBox3D N = Fintype.piFinset fun i ↦ modeRange1D (N i) := by
  rfl

@[simp, grind =]
theorem mem_modeBox3D_iff (N : Fin 3 → ℕ) (n : Fin 3 → ℤ) :
    n ∈ modeBox3D N ↔ ∀ i : Fin 3, n i ∈ modeRange1D (N i) :=
  Fintype.mem_piFinset

/-- The zero 3D spatial frequency $\mathbf{0} \in \mathbb{Z}^3$ belongs to `modeBox3D N` for every
truncation vector $\mathbf{N}$. -/
theorem zero_mem_modeBox3D (N : Fin 3 → ℕ) : (0 : Fin 3 → ℤ) ∈ modeBox3D N := by
  rw [mem_modeBox3D_iff]
  exact fun i ↦ zero_mem_modeRange1D (N i)

/-- Every 3D truncated mode box `modeBox3D N` is nonempty. -/
theorem modeBox3D_nonempty (N : Fin 3 → ℕ) : (modeBox3D N).Nonempty :=
  ⟨0, zero_mem_modeBox3D N⟩

/-- Total number of reserved 3D Fourier expansion items
$N_F = \prod_{i \in \{x, y, z\}} (N_i + 1) = (N_x + 1)(N_y + 1)(N_z + 1)$. -/
@[nolint defsWithUnderscore]
def numFourierModes (N : Fin 3 → ℕ) : ℕ :=
  ∏ i : Fin 3, (N i + 1)

theorem numFourierModes_def (N : Fin 3 → ℕ) :
    numFourierModes N = ∏ i : Fin 3, (N i + 1) := by
  rfl

/-- Explicit three-factor product expansion
$N_F = (N_x + 1)(N_y + 1)(N_z + 1)$. -/
theorem numFourierModes_apply (N : Fin 3 → ℕ) :
    numFourierModes N = (N 0 + 1) * (N 1 + 1) * (N 2 + 1) := by
  unfold numFourierModes
  rw [Fin.prod_univ_three]

/-- The cardinality of the 3D truncated mode box `modeBox3D N` equals
`numFourierModes N` $= (N_x + 1)(N_y + 1)(N_z + 1)$. -/
@[simp]
theorem card_modeBox3D (N : Fin 3 → ℕ) : (modeBox3D N).card = numFourierModes N := by
  simp [modeBox3D, numFourierModes, Fintype.card_piFinset]

/-- The total number of reserved 3D Fourier expansion items $N_F$ is always positive. -/
theorem numFourierModes_pos (N : Fin 3 → ℕ) : 0 < numFourierModes N := by
  rw [numFourierModes_apply]
  positivity

/-- For the simulation parameters $N_x = 5$, $N_y = 5$, $N_z = 0$, the total number of reserved
Fourier expansion items is $N_F = (5 + 1)(5 + 1)(0 + 1) = 36$. -/
theorem numFourierModes_sim_eq_36 : numFourierModes ![5, 5, 0] = 36 := by
  rw [numFourierModes_apply]
  rfl

/-! ### Section III-A: Truncated Pattern Synthesis and Continuous-Discrete Identities -/

/-- Finite-item truncated 3D Fourier series pattern
$\bm{\theta}_k(\mathbf{s}) = \sum_{\mathbf{n}}^{\mathbf{N}} \Psi_{\mathbf{n}}(\mathbf{s})
\mathbf{w}_{k,\mathbf{n}}$ over `modeBox3D N`. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedPattern (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • w_k n

theorem truncatedPattern_def (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) :
    truncatedPattern A_T L N w_k s =
      ∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • w_k n := by
  rfl

/-- If the Fourier coefficient family $\mathbf{w}_k$ is supported inside `modeBox3D N`, the
infinite series `patternFromCoeffs` coincides everywhere with `truncatedPattern`. -/
theorem patternFromCoeffs_eq_truncatedPattern_of_support_subset (A_T : ℝ) (L : Fin 3 → ℝ)
    (N : Fin 3 → ℕ) (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hsupp : ∀ n ∉ modeBox3D N, w_k n = 0) (s : EuclideanSpace ℝ (Fin 3)) :
    patternFromCoeffs A_T L w_k s = truncatedPattern A_T L N w_k s := by
  unfold patternFromCoeffs truncatedPattern
  exact tsum_eq_sum fun n hn ↦ by simp [hsupp n hn]

/-- Finite-item discrete channel response vector
$\sum_{\mathbf{n}}^{\mathbf{N}} \bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}} \in
\mathbb{C}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedChannelGain (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∑ n ∈ modeBox3D N, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)

theorem truncatedChannelGain_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    truncatedChannelGain μ S_T A_T L N G_k w_j =
      ∑ n ∈ modeBox3D N, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n) := by
  rfl

/-- Finite-item discrete transmit power
$\sum_{\mathbf{n}}^{\mathbf{N}} \|\mathbf{w}_{k,\mathbf{n}}\|^2$ of pattern $k$. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedPower (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ∑ n ∈ modeBox3D N, ‖w_k n‖ ^ 2

theorem truncatedPower_def (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    truncatedPower N w_k = ∑ n ∈ modeBox3D N, ‖w_k n‖ ^ 2 := by
  rfl

/-- Truncated discrete transmit power is always nonnegative. -/
theorem truncatedPower_nonneg (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    0 ≤ truncatedPower N w_k :=
  Finset.sum_nonneg fun n _ ↦ sq_nonneg ‖w_k n‖

/-- **Continuous-discrete transformation for electromagnetic waves (finite-mode exactness)**:
For any truncated Fourier pattern $\bm{\theta}_j = \sum_{\mathbf{n}}^{\mathbf{N}}
\Psi_{\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$, the continuous spatial channel integral equals the
discrete finite sum $\sum_{\mathbf{n}}^{\mathbf{N}} \bm{\Omega}_{k,\mathbf{n}}
\mathbf{w}_{j,\mathbf{n}}$. -/
theorem channelGainVec_truncatedPattern_eq (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hInt : ∀ n ∈ modeBox3D N, IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G_k s) S_T μ) :
    channelGainVec μ S_T G_k (truncatedPattern A_T L N w_j) =
      truncatedChannelGain μ S_T A_T L N G_k w_j := by
  rw [channelGainVec_def, truncatedChannelGain_def]
  unfold truncatedPattern
  have hsum :
      (fun s ↦ matVecMul (G_k s) (∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • w_j n)) =
        fun s ↦ ∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n) := by
    ext s i
    have hmap := map_sum (continuousLinearMap_matVecMul (G_k s))
      (fun n ↦ fourierBasis3D A_T L n s • w_j n) (modeBox3D N)
    simp only [continuousLinearMap_matVecMul_apply, matVecMul_smul] at hmap
    exact congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) hmap
  have hIntVec :
      ∀ n ∈ modeBox3D N,
        IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)) S_T μ :=
    fun n hn ↦
      integrableOn_fourierBasis3D_smul_matVecMul μ S_T A_T L G_k n (w_j n) (hInt n hn)
  rw [hsum, MeasureTheory.integral_finsetSum (modeBox3D N) hIntVec]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact (matVecMul_greenFourierCoeff μ S_T A_T L G_k n (w_j n) (hInt n hn)).symm

/-- **Continuous-discrete transformation for transmit power (finite-mode Parseval identity)**:
When the reserved Fourier modes in `modeBox3D N` are orthonormal on $(\mathcal{S}_{\mathrm{T}},
\mu)$, the continuous $L^2$ transmit power $\int_{\mathcal{S}_{\mathrm{T}}}
\|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mu(\mathbf{s})$ of a truncated pattern equals the
discrete Euclidean norm sum $\sum_{\mathbf{n}}^{\mathbf{N}} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem patternPower_truncatedPattern_eq (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L (modeBox3D N : Set (Fin 3 → ℤ)))
    (hInt : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ) :
    patternPower μ S_T (truncatedPattern A_T L N w_k) = truncatedPower N w_k := by
  classical
  apply Complex.ofReal_injective
  rw [patternPower_def, truncatedPower_def]
  have hcast_int :
      (((∫ s in S_T, ‖truncatedPattern A_T L N w_k s‖ ^ 2 ∂μ : ℝ) : ℂ)) =
        ∫ s in S_T, ((‖truncatedPattern A_T L N w_k s‖ ^ 2 : ℝ) : ℂ) ∂μ :=
    (integral_ofReal (μ := μ.restrict S_T)
      (f := fun s ↦ ‖truncatedPattern A_T L N w_k s‖ ^ 2)).symm
  rw [hcast_int]
  have hpt :
      (fun s ↦ ((‖truncatedPattern A_T L N w_k s‖ ^ 2 : ℝ) : ℂ)) =
        fun s ↦
          ∑ m ∈ modeBox3D N, ∑ n ∈ modeBox3D N,
            (star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) *
              ⟪w_k m, w_k n⟫_ℂ := by
    ext s
    have hinner :
        ((‖truncatedPattern A_T L N w_k s‖ ^ 2 : ℝ) : ℂ) =
          ⟪truncatedPattern A_T L N w_k s, truncatedPattern A_T L N w_k s⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hinner, truncatedPattern, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.star_def]
    ring
  rw [hpt]
  have hIntInner :
      ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
        IntegrableOn
          (fun s ↦
            (star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) * ⟪w_k m, w_k n⟫_ℂ)
          S_T μ :=
    fun m hm n hn ↦ (hInt m hm n hn).mul_const ⟪w_k m, w_k n⟫_ℂ
  have hIntOuter :
      ∀ m ∈ modeBox3D N,
        IntegrableOn
          (fun s ↦
            ∑ n ∈ modeBox3D N,
              (star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) * ⟪w_k m, w_k n⟫_ℂ)
          S_T μ :=
    fun m hm ↦ integrable_finsetSum (modeBox3D N) fun n hn ↦ hIntInner m hm n hn
  rw [MeasureTheory.integral_finsetSum (modeBox3D N) hIntOuter]
  push_cast
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MeasureTheory.integral_finsetSum (modeBox3D N) (hIntInner m hm)]
  have hstep :
      (∑ x ∈ modeBox3D N,
        ∫ s in S_T,
          (star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L x s) *
            ⟪w_k m, w_k x⟫_ℂ ∂μ) =
        ∑ x ∈ modeBox3D N, (if m = x then ⟪w_k m, w_k x⟫_ℂ else 0) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [MeasureTheory.integral_mul_const, hOrtho m hm n hn]
    split_ifs <;> ring
  rw [hstep, Finset.sum_ite_eq (modeBox3D N) m (fun x ↦ ⟪w_k m, w_k x⟫_ℂ)]
  simp [hm, inner_self_eq_norm_sq_to_K]

/-! ### Section III-A: Infinite-Series Continuous-Discrete Transformations and Truncation Error -/

/-- **Infinite-series continuous-discrete transformation for electromagnetic waves ($L^1$-summable
form)**: When the mode integrands $\Psi_{\mathbf{n}}(\mathbf{s})\mathbf{G}_k(\mathbf{s})$ are
integrable on $\mathcal{S}_{\mathrm{T}}$, $\sum_{\mathbf{n}} \|\mathbf{w}_{j,\mathbf{n}}\| <
\infty$, and the mode $L^1$ norms are summable, the continuous channel integral of the infinite
Fourier expansion `patternFromCoeffs` equals $\sum_{\mathbf{n} \in \mathbb{Z}^3}
\bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$. -/
theorem channelGainVec_patternFromCoeffs_eq_tsum_of_summable_integral_norm
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hw : Summable fun n : Fin 3 → ℤ ↦ ‖w_j n‖)
    (hInt : ∀ n : Fin 3 → ℤ, IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G_k s) S_T μ)
    (hSumInt :
      Summable fun n : Fin 3 → ℤ ↦
        ∫ s in S_T, ‖fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)‖ ∂μ) :
    channelGainVec μ S_T G_k (patternFromCoeffs A_T L w_j) =
      ∑' n : Fin 3 → ℤ, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n) := by
  rw [channelGainVec_def]
  unfold patternFromCoeffs
  have hpt :
      (fun s ↦ matVecMul (G_k s) (∑' n : Fin 3 → ℤ, fourierBasis3D A_T L n s • w_j n)) =
        fun s ↦ ∑' n : Fin 3 → ℤ, fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n) := by
    ext s
    have hsum_s : Summable fun n : Fin 3 → ℤ ↦ fourierBasis3D A_T L n s • w_j n := by
      refine Summable.of_norm ?_
      have hnorm :
          (fun n : Fin 3 → ℤ ↦ ‖fourierBasis3D A_T L n s • w_j n‖) =
            fun n : Fin 3 → ℤ ↦ (1 / Real.sqrt A_T) * ‖w_j n‖ := by
        ext n
        rw [norm_smul, norm_fourierBasis3D hA]
      rw [hnorm]
      exact hw.mul_left (1 / Real.sqrt A_T)
    have hmap := (continuousLinearMap_matVecMul (G_k s)).map_tsum hsum_s
    simp only [continuousLinearMap_matVecMul_apply, matVecMul_smul] at hmap
    exact congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v _) hmap
  have hIntVec :
      ∀ n : Fin 3 → ℤ,
        IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)) S_T μ :=
    fun n ↦ integrableOn_fourierBasis3D_smul_matVecMul μ S_T A_T L G_k n (w_j n) (hInt n)
  rw [hpt, ← MeasureTheory.integral_tsum_of_summable_integral_norm hIntVec hSumInt]
  refine tsum_congr fun n ↦ ?_
  exact (matVecMul_greenFourierCoeff μ S_T A_T L G_k n (w_j n) (hInt n)).symm

/-- Elementwise norm bound for 3D matrix-vector multiplication:
$\|\mathbf{M}\mathbf{v}\| \le 9\,\|\mathbf{M}\|\,\|\mathbf{v}\|$. -/
private theorem norm_matVecMul_le (M : Matrix (Fin 3) (Fin 3) ℂ)
    (v : EuclideanSpace ℂ (Fin 3)) :
    ‖matVecMul M v‖ ≤ 9 * ‖M‖ * ‖v‖ := by
  have hcomp : ∀ i : Fin 3, ‖matVecMul M v i‖ ≤ 3 * ‖M‖ * ‖v‖ := by
    intro i
    rw [matVecMul_apply, mulVec, dotProduct]
    calc
      ‖∑ j : Fin 3, M i j * v.ofLp j‖
          ≤ ∑ j : Fin 3, ‖M i j * v.ofLp j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_norm M) (PiLp.norm_apply_le v j)
          (norm_nonneg _) (norm_nonneg M)
      _ = 3 * ‖M‖ * ‖v‖ := by
        simp [Finset.sum_const, mul_assoc]
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  have hsq : ‖matVecMul M v‖ * ‖matVecMul M v‖ ≤ (9 * ‖M‖ * ‖v‖) * (9 * ‖M‖ * ‖v‖) := by
    have hnorm : ‖matVecMul M v‖ ^ 2 = ∑ i : Fin 3, ‖matVecMul M v i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (matVecMul M v)
    rw [Fin.sum_univ_three] at hnorm
    have hM : 0 ≤ ‖M‖ := norm_nonneg M
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    have hn0 : 0 ≤ ‖matVecMul M v 0‖ := norm_nonneg _
    have hn1 : 0 ≤ ‖matVecMul M v 1‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖matVecMul M v 2‖ := norm_nonneg _
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq

/-- **Infinite-series continuous-discrete transformation for electromagnetic waves (bounded Green
function on a finite-measure aperture)**: On a finite-measure aperture $(\mathcal{S}_{\mathrm{T}},
\mu)$ with $A_{\mathrm{T}} > 0$, if $\mathbf{G}_k$ is bounded on $\mathcal{S}_{\mathrm{T}}$ and
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{j,\mathbf{n}}\| < \infty$, then
$\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})\,
\mathrm{d}\mu(\mathbf{s}) = \sum_{\mathbf{n} \in \mathbb{Z}^3} \bm{\Omega}_{k,\mathbf{n}}
\mathbf{w}_{j,\mathbf{n}}$. -/
theorem channelGainVec_patternFromCoeffs_eq_tsum
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (μ.restrict S_T)]
    {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    {C : ℝ} (hBdd : ∀ s ∈ S_T, ‖G_k s‖ ≤ C)
    (hMeas : MeasurableSet S_T)
    (hInt : ∀ n : Fin 3 → ℤ, IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G_k s) S_T μ)
    (hw : Summable fun n : Fin 3 → ℤ ↦ ‖w_j n‖) :
    channelGainVec μ S_T G_k (patternFromCoeffs A_T L w_j) =
      ∑' n : Fin 3 → ℤ, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n) := by
  refine channelGainVec_patternFromCoeffs_eq_tsum_of_summable_integral_norm
    μ S_T hA L G_k w_j hw hInt ?_
  have hIntVec :
      ∀ n : Fin 3 → ℤ,
        IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)) S_T μ :=
    fun n ↦ integrableOn_fourierBasis3D_smul_matVecMul μ S_T A_T L G_k n (w_j n) (hInt n)
  refine Summable.of_nonneg_of_le
    (fun n ↦ MeasureTheory.integral_nonneg fun s ↦ norm_nonneg _)
    (fun n ↦ ?_)
    (hw.mul_left ((1 / Real.sqrt A_T) * (9 * C) * (μ.restrict S_T).real univ))
  have hle_const :
      ∀ᵐ s ∂(μ.restrict S_T),
        ‖fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)‖ ≤
          (1 / Real.sqrt A_T) * (9 * C) * ‖w_j n‖ := by
    filter_upwards [ae_restrict_mem hMeas] with s hs
    rw [norm_smul, norm_fourierBasis3D hA]
    have h1 : ‖matVecMul (G_k s) (w_j n)‖ ≤ 9 * C * ‖w_j n‖ :=
      (norm_matVecMul_le (G_k s) (w_j n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hBdd s hs) (by norm_num))
          (norm_nonneg _))
    calc
      1 / Real.sqrt A_T * ‖matVecMul (G_k s) (w_j n)‖
          ≤ 1 / Real.sqrt A_T * (9 * C * ‖w_j n‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / Real.sqrt A_T) * (9 * C) * ‖w_j n‖ := by ring
  calc
    (∫ s in S_T, ‖fourierBasis3D A_T L n s • matVecMul (G_k s) (w_j n)‖ ∂μ)
        ≤ ∫ _ in S_T, (1 / Real.sqrt A_T) * (9 * C) * ‖w_j n‖ ∂μ :=
      MeasureTheory.integral_mono_ae (hIntVec n).norm (integrable_const _) hle_const
    _ = ((1 / Real.sqrt A_T) * (9 * C) * (μ.restrict S_T).real univ) * ‖w_j n‖ := by
      rw [MeasureTheory.integral_const, smul_eq_mul]
      ring

/-- **Bessel inequality for finite-item power truncation**: For any square-summable coefficient
family $\mathbf{w}_k$, the finite-item truncated power is bounded above by the full series power
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem truncatedPower_le_tsum (N : Fin 3 → ℕ)
    {w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)}
    (hsum : Summable fun n : Fin 3 → ℤ ↦ ‖w_k n‖ ^ 2) :
    truncatedPower N w_k ≤ ∑' n : Fin 3 → ℤ, ‖w_k n‖ ^ 2 :=
  hsum.sum_le_tsum (modeBox3D N) fun n _ ↦ sq_nonneg ‖w_k n‖

/-- **Exact power truncation error**: The difference between the infinite-series transmit power
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2$ and the finite-item
approximation `truncatedPower N w_k` equals the high-frequency tail energy outside
`modeBox3D N`. -/
theorem tsum_sub_truncatedPower_eq_tail (N : Fin 3 → ℕ)
    {w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)}
    (hsum : Summable fun n : Fin 3 → ℤ ↦ ‖w_k n‖ ^ 2) :
    (∑' n : Fin 3 → ℤ, ‖w_k n‖ ^ 2) - truncatedPower N w_k =
      ∑' n : {n : Fin 3 → ℤ // n ∉ modeBox3D N}, ‖w_k n.1‖ ^ 2 := by
  unfold truncatedPower
  exact sub_eq_of_eq_add' (hsum.sum_add_tsum_compl (s := modeBox3D N)).symm

/-- **Exact channel-gain truncation residual**: When the discrete channel response series
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$ is
summable, its difference from `truncatedChannelGain` equals the high-frequency tail sum outside
`modeBox3D N`. -/
theorem tsum_sub_truncatedChannelGain_eq_tail (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)) :
    (∑' n : Fin 3 → ℤ, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)) -
        truncatedChannelGain μ S_T A_T L N G_k w_j =
      ∑' n : {n : Fin 3 → ℤ // n ∉ modeBox3D N},
        matVecMul (greenFourierCoeff μ S_T A_T L G_k n.1) (w_j n.1) := by
  unfold truncatedChannelGain
  exact sub_eq_of_eq_add' (hsum.sum_add_tsum_compl (s := modeBox3D N)).symm

/-- **Channel-gain truncation error bound**: When the mode response norms
$\|\bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}\|$ are summable, the Euclidean norm of the
truncation error is bounded by the tail sum of the mode norms outside `modeBox3D N`. -/
theorem norm_tsum_sub_truncatedChannelGain_le (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      ‖matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)‖) :
    ‖(∑' n : Fin 3 → ℤ, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)) -
        truncatedChannelGain μ S_T A_T L N G_k w_j‖ ≤
      ∑' n : {n : Fin 3 → ℤ // n ∉ modeBox3D N},
        ‖matVecMul (greenFourierCoeff μ S_T A_T L G_k n.1) (w_j n.1)‖ := by
  rw [tsum_sub_truncatedChannelGain_eq_tail μ S_T A_T L N G_k w_j hsum.of_norm]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

/-- Every 1D integer frequency $n \in \mathbb{Z}$ belongs to `modeRange1D M` for all
$M \ge 2|n|$. -/
private theorem mem_modeRange1D_of_two_mul_natAbs_le (n : ℤ) {M : ℕ}
    (hM : 2 * n.natAbs ≤ M) :
    n ∈ modeRange1D M := by
  let k : ℕ := n.natAbs
  have hk : k = n.natAbs := rfl
  have habs : -(k : ℤ) ≤ n ∧ n ≤ (k : ℤ) := by omega
  have hM' : 2 * k ≤ M := hM
  apply modeRange1D_mono hM'
  rw [mem_modeRange1D_iff]
  have hf1 : ⌊-((2 * k : ℕ) : ℚ) / 2⌋ = -(k : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf2 : ⌊((2 * k : ℕ) : ℚ) / 2⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hf1, hf2]
  exact habs

/-- The isotropic 3D mode boxes `modeBox3D (fun _ ↦ M)` exhaust all of $\mathbb{Z}^3$ as
$M \to \infty$. -/
theorem tendsto_modeBox3D_atTop :
    Tendsto (fun M : ℕ ↦ modeBox3D (fun _ ↦ M)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup (fun n : Fin 3 → ℤ ↦ Finset.univ.sup fun i : Fin 3 ↦ 2 * (n i).natAbs), ?_⟩
  intro M hM n hn
  rw [mem_modeBox3D_iff]
  intro i
  refine mem_modeRange1D_of_two_mul_natAbs_le (n i) ?_
  have hi : 2 * (n i).natAbs ≤ Finset.univ.sup fun j : Fin 3 ↦ 2 * (n j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 ↦ 2 * (n j).natAbs) (Finset.mem_univ i)
  have hnS :
      (Finset.univ.sup fun j : Fin 3 ↦ 2 * (n j).natAbs) ≤
        S.sup (fun m : Fin 3 → ℤ ↦ Finset.univ.sup fun j : Fin 3 ↦ 2 * (m j).natAbs) :=
    Finset.le_sup (f := fun m : Fin 3 → ℤ ↦ Finset.univ.sup fun j : Fin 3 ↦ 2 * (m j).natAbs) hn
  exact hi.trans (hnS.trans hM)

/-- **Asymptotic exactness of finite-item channel gain approximation**: When the discrete channel
response series $\sum_{\mathbf{n} \in \mathbb{Z}^3} \bm{\Omega}_{k,\mathbf{n}}
\mathbf{w}_{j,\mathbf{n}}$ is summable, `truncatedChannelGain` converges to the full infinite sum
as the isotropic truncation order $M \to \infty$. -/
theorem tendsto_truncatedChannelGain_atTop (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n)) :
    Tendsto
      (fun M : ℕ ↦ truncatedChannelGain μ S_T A_T L (fun _ ↦ M) G_k w_j)
      atTop
      (nhds (∑' n : Fin 3 → ℤ, matVecMul (greenFourierCoeff μ S_T A_T L G_k n) (w_j n))) :=
  hsum.hasSum.comp tendsto_modeBox3D_atTop

/-- **Asymptotic exactness of finite-item transmit power approximation**: When the squared
coefficient norms $\|\mathbf{w}_{k,\mathbf{n}}\|^2$ are summable, `truncatedPower` converges to
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2$ as the isotropic truncation
order $M \to \infty$. -/
theorem tendsto_truncatedPower_atTop
    {w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)}
    (hsum : Summable fun n : Fin 3 → ℤ ↦ ‖w_k n‖ ^ 2) :
    Tendsto
      (fun M : ℕ ↦ truncatedPower (fun _ ↦ M) w_k)
      atTop
      (nhds (∑' n : Fin 3 → ℤ, ‖w_k n‖ ^ 2)) :=
  hsum.hasSum.comp tendsto_modeBox3D_atTop

/-- Every truncated pattern $\sum_{\mathbf{n}}^{\mathbf{N}} \Psi_{\mathbf{n}}(\mathbf{s})
\mathbf{w}_{k,\mathbf{n}}$ is continuous in $\mathbf{s}$. -/
private theorem continuous_fourierBasis3D (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    Continuous (fourierBasis3D A_T L n) := by
  have hfun :
      fourierBasis3D A_T L n =
        fun s ↦ (1 / (Real.sqrt A_T : ℂ)) *
          Complex.exp (Complex.I * 2 * (Real.pi : ℂ) *
            ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ)) := rfl
  rw [hfun]
  refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))

/-- Integrability of the basis cross-terms $\overline{\Psi_{\mathbf{m}}(\mathbf{s})}\,
\Psi_{\mathbf{n}}(\mathbf{s})$ on any finite-measure aperture $(\mathcal{S}_{\mathrm{T}}, \mu)$
with $A_{\mathrm{T}} > 0$. -/
theorem integrableOn_star_fourierBasis3D_mul
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T)
    (L : Fin 3 → ℝ) (m n : Fin 3 → ℤ) :
    IntegrableOn
      (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ := by
  have hcont : Continuous fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s :=
    (continuous_star.comp (continuous_fourierBasis3D A_T L m)).mul
      (continuous_fourierBasis3D A_T L n)
  refine Integrable.of_bound hcont.aestronglyMeasurable ((1 / Real.sqrt A_T) ^ 2)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_star, norm_fourierBasis3D hA, norm_fourierBasis3D hA, sq]

/-- **Infinite-series Parseval identity for `patternFromCoeffs` (Corollary 2)**: On a finite-measure
aperture $(\mathcal{S}_{\mathrm{T}}, \mu)$ with $A_{\mathrm{T}} > 0$, if the 3D Fourier basis is
orthonormal on $(\mathcal{S}_{\mathrm{T}}, \mu)$ and $\sum_{\mathbf{n} \in \mathbb{Z}^3}
\|\mathbf{w}_{k,\mathbf{n}}\| < \infty$, then $\int_{\mathcal{S}_{\mathrm{T}}}
\|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mu(\mathbf{s}) =
\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem patternPower_patternFromCoeffs_eq_tsum
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L univ)
    (hw : Summable fun n : Fin 3 → ℤ ↦ ‖w_k n‖) :
    patternPower μ S_T (patternFromCoeffs A_T L w_k) =
      ∑' n : Fin 3 → ℤ, ‖w_k n‖ ^ 2 := by
  have hsq_sum : Summable fun n : Fin 3 → ℤ ↦ ‖w_k n‖ ^ 2 := by
    have htend := hw.tendsto_cofinite_zero
    have hev : ∀ᶠ n in Filter.cofinite, ‖w_k n‖ ≤ 1 := htend.eventually_le_const zero_lt_one
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ ‖w_k n‖) hw ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have hpt :
      ∀ s : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun M : ℕ ↦ ‖truncatedPattern A_T L (fun _ ↦ M) w_k s‖ ^ 2)
          atTop (nhds (‖patternFromCoeffs A_T L w_k s‖ ^ 2)) := by
    intro s
    have hsum_s : Summable fun n : Fin 3 → ℤ ↦ fourierBasis3D A_T L n s • w_k n := by
      refine Summable.of_norm ?_
      have hn :
          (fun n : Fin 3 → ℤ ↦ ‖fourierBasis3D A_T L n s • w_k n‖) =
            fun n ↦ (1 / Real.sqrt A_T) * ‖w_k n‖ := by
        ext n
        rw [norm_smul, norm_fourierBasis3D hA]
      rw [hn]
      exact hw.mul_left (1 / Real.sqrt A_T)
    have hlim :
        Tendsto (fun M : ℕ ↦ truncatedPattern A_T L (fun _ ↦ M) w_k s)
          atTop (nhds (patternFromCoeffs A_T L w_k s)) :=
      hsum_s.hasSum.comp tendsto_modeBox3D_atTop
    exact (hlim.norm).pow 2
  have haes :
      ∀ M : ℕ,
        AEStronglyMeasurable
          (fun s ↦ ‖truncatedPattern A_T L (fun _ ↦ M) w_k s‖ ^ 2) (μ.restrict S_T) := by
    intro M
    have hcont : Continuous fun s ↦ truncatedPattern A_T L (fun _ ↦ M) w_k s := by
      unfold truncatedPattern
      exact continuous_finsetSum _ fun n _ ↦
        (continuous_fourierBasis3D A_T L n).smul continuous_const
    exact ((hcont.norm).pow 2).aestronglyMeasurable
  let C : ℝ := (1 / Real.sqrt A_T) * ∑' n : Fin 3 → ℤ, ‖w_k n‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hbound :
      ∀ M : ℕ, ∀ᵐ s ∂(μ.restrict S_T),
        ‖‖truncatedPattern A_T L (fun _ ↦ M) w_k s‖ ^ 2‖ ≤ C ^ 2 := by
    intro M
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_le : ‖truncatedPattern A_T L (fun _ ↦ M) w_k s‖ ≤ C := by
      unfold truncatedPattern
      calc
        ‖∑ n ∈ modeBox3D (fun _ ↦ M), fourierBasis3D A_T L n s • w_k n‖
            ≤ ∑ n ∈ modeBox3D (fun _ ↦ M), ‖fourierBasis3D A_T L n s • w_k n‖ := norm_sum_le _ _
        _ = (1 / Real.sqrt A_T) * ∑ n ∈ modeBox3D (fun _ ↦ M), ‖w_k n‖ := by
          simp_rw [norm_smul, norm_fourierBasis3D hA, ← Finset.mul_sum]
        _ ≤ (1 / Real.sqrt A_T) * ∑' n : Fin 3 → ℤ, ‖w_k n‖ := by
          refine mul_le_mul_of_nonneg_left
            (hw.sum_le_tsum (modeBox3D (fun _ ↦ M)) fun _ _ ↦ norm_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hTendsto :
      Tendsto
        (fun M : ℕ ↦ patternPower μ S_T (truncatedPattern A_T L (fun _ ↦ M) w_k))
        atTop
        (nhds (patternPower μ S_T (patternFromCoeffs A_T L w_k))) := by
    simpa [patternPower_def] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2) haes
        (integrable_const _) hbound (Filter.Eventually.of_forall hpt)
  have heq :
      (fun M : ℕ ↦ patternPower μ S_T (truncatedPattern A_T L (fun _ ↦ M) w_k)) =
        fun M : ℕ ↦ truncatedPower (fun _ ↦ M) w_k := by
    ext M
    exact patternPower_truncatedPattern_eq μ S_T A_T L (fun _ ↦ M) w_k
      (isOrthonormalModeSet_mono (subset_univ _) hOrtho)
      (fun m _ n _ ↦ integrableOn_star_fourierBasis3D_mul μ S_T hA L m n)
  rw [heq] at hTendsto
  exact tendsto_nhds_unique hTendsto (tendsto_truncatedPower_atTop hsq_sum)

end Papers.arxiv_2203_14264
