module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Budzinski, Tung T. Nguyen,
Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, and Lyle E. Muller,
"Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with
distance-dependent time delays", arXiv:2207.13785 (v1), https://arxiv.org/abs/2207.13785
(DOI: 10.1103/PhysRevResearch.5.013159). Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import Papers.arxiv_2207_13785.LinearizationAndProjection

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Modal Decomposition, Order Parameters, and Traveling-Wave Pattern Alignment

This module formalizes the synchronization and pattern-alignment order parameters of Section III
on top of the canonical `Dynamics.kuramotoOrderParam` carrier, the orthonormal discrete Fourier
modal decomposition of both the continuous matrix-exponential flow
$x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ and the discrete unit-modulus iterative step
$x(t + \varsigma) = \Lambda[e^{\mathrm{i}\omega_0 \varsigma} e^{\varsigma W} x(t)]$, the
exponential growth law $|\mu_k(t)| = e^{\mathrm{Re}(\lambda_k) t} |\mu_k(0)|$ of eigenmode
contributions, exact all-time nonlinear angular-velocity evolution along pure DFT eigenmodes,
opposite-chirality phase conjugation between modes $k$ and $-k$, and the synchronous leading mode
of non-delayed regular and general heterogeneous nonnegative networks.

## Main declarations

- `timeAvgKuramotoOrderParam`, `timeAvgKuramotoOrderParam_nonneg`,
  `timeAvgKuramotoOrderParam_le_one`, `timeAvgKuramotoOrderParam_dftCol_zero_eq_one`,
  `timeAvgKuramotoOrderParam_dftCol_ne_zero_eq_zero`, `kuramotoOrderParam_dftCol_zero_eq_one`,
  `kuramotoOrderParam_dftCol_ne_zero_eq_zero`: discrete time-averaged Kuramoto synchronization
  order parameter $\langle R \rangle$ built on `Dynamics.kuramotoOrderParam` (Eq. (6)), unit
  coherence on DFT mode $k = 0$, and exact vanishing on all nonzero DFT traveling-wave modes
  $k \ne 0$.
- `patternOrderParam`, `patternOrderParam_nonneg`, `patternOrderParam_le_one`,
  `patternOrderParam_dftCol_zero_eq_kuramotoOrderParam`,
  `patternOrderParam_eq_one_of_phase_shift`, `patternOrderParam_dftCol_eq_ite`: directional
  eigenvector alignment order parameter
  $\rho^{(k)}(t) = |N^{-1} \sum_{i=1}^N e^{\mathrm{i}\theta_i(t)}
  e^{-\mathrm{i}\mathrm{Arg}[(v_k)_i]}|$ (Eq. (7)), reduction to `Dynamics.kuramotoOrderParam`
  at $k = 0$, unit alignment under global phase shifts, and orthonormal mode discrimination across
  DFT columns.
- `modalCoeff`, `eigenmodeContribution`, `norm_eigenmodeContribution_eq_norm_modalCoeff`,
  `complexKuramotoLinearSol_eq_sum_dftBasis`, `complexKuramotoStep_eq_unitModulusProj_sum_dftBasis`,
  `eigenmodeContribution_complexKuramotoLinearSol`,
  `norm_eigenmodeContribution_complexKuramotoLinearSol`: modal expansion of continuous and
  discrete iterative trajectories and exponential growth of eigenmode contributions
  $\mu_k(t) = \langle x(t), v_k \rangle$ (Section III, lines 152–154).
- `pure_dftMode_norm_eq_const`, `pure_dftMode_exact_nonlinear_phase_evolution`,
  `dftCol_neg_phase_conjugate`, `allOnes_eigenvector_zero_delay`,
  `perron_eigenvector_zero_delay`, `perron_eigenvector_zero_delay_strict_of_isSymm`: global
  equal-modulus invariance and exact nonlinear phase evolution along single DFT eigenmodes,
  opposite-chirality conjugation of modes $k$ and $-k$, and leading synchronous eigenvector
  dominance for both constant-row-sum and general heterogeneous irreducible nonnegative networks
  without delay.

## Source correspondence

Corresponds to Section III (`Results`, Eqs. (6)–(7), lines 124–190) and Appendix C
(lines 324–327) of `arXiv:2207.13785v1`:
- Kuramoto order parameter $R(t)$ and time average $\langle R \rangle$ (Eq. (6), lines 128–132):
  reuses `Dynamics.kuramotoOrderParam` (`PaperLib.Dynamics.PhaseReduction.PeriodicAverage`),
  `timeAvgKuramotoOrderParam`, `kuramotoOrderParam_dftCol_zero_eq_one`,
  `kuramotoOrderParam_dftCol_ne_zero_eq_zero`.
- Modal expansion of Eqs. (3) and (5) and eigenmode contributions
  $\mu_k(t) = \langle x(t), v_k \rangle$ (lines 152–154): `modalCoeff`, `eigenmodeContribution`,
  `complexKuramotoLinearSol_eq_sum_dftBasis`, `complexKuramotoStep_eq_unitModulusProj_sum_dftBasis`,
  `norm_eigenmodeContribution_complexKuramotoLinearSol`.
- Opposite wave chirality of modes $k$ and $-k$ (lines 165–167) and alignment order parameter
  $\rho^{(k)}(t)$ (Eq. (7), line 169): `dftCol_neg_phase_conjugate`, `patternOrderParam`,
  `patternOrderParam_eq_one_of_phase_shift`, `patternOrderParam_dftCol_eq_ite`.
- Pure eigenmode equal-modulus invariance and zero-delay leading synchronous eigenvector
  (lines 185–190): `pure_dftMode_norm_eq_const`, `pure_dftMode_exact_nonlinear_phase_evolution`,
  `allOnes_eigenvector_zero_delay`, `perron_eigenvector_zero_delay`,
  `perron_eigenvector_zero_delay_strict_of_isSymm`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2207_13785

section OrderParameters

/-- Discrete time-averaged Kuramoto order parameter $\langle R \rangle$ over $T$ steps,
using `Dynamics.kuramotoOrderParam`. -/
noncomputable def timeAvgKuramotoOrderParam (N : ℕ) (θ : ℕ → Fin N → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Dynamics.kuramotoOrderParam N (θ t)

theorem timeAvgKuramotoOrderParam_def (N : ℕ) (θ : ℕ → Fin N → ℝ) (T : ℕ) :
    timeAvgKuramotoOrderParam N θ T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Dynamics.kuramotoOrderParam N (θ t) := by
  rfl

theorem timeAvgKuramotoOrderParam_const_time {N T : ℕ} (hT : T ≠ 0) (ϕ : Fin N → ℝ) :
    timeAvgKuramotoOrderParam N (fun _ ↦ ϕ) T = Dynamics.kuramotoOrderParam N ϕ := by
  rw [timeAvgKuramotoOrderParam_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hT)]

@[simp]
theorem timeAvgKuramotoOrderParam_zero (N : ℕ) (θ : ℕ → Fin N → ℝ) :
    timeAvgKuramotoOrderParam N θ 0 = 0 := by
  simp [timeAvgKuramotoOrderParam_def]

theorem timeAvgKuramotoOrderParam_nonneg (N : ℕ) (θ : ℕ → Fin N → ℝ) (T : ℕ) :
    0 ≤ timeAvgKuramotoOrderParam N θ T := by
  rw [timeAvgKuramotoOrderParam_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
  exact Finset.sum_nonneg fun t _ ↦ Dynamics.kuramotoOrderParam_nonneg N (θ t)

theorem timeAvgKuramotoOrderParam_le_one (N : ℕ) (θ : ℕ → Fin N → ℝ) (T : ℕ) :
    timeAvgKuramotoOrderParam N θ T ≤ 1 := by
  rw [timeAvgKuramotoOrderParam_def]
  by_cases hT : T = 0
  · subst hT
    simp
  · have hpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsum :
        ∑ t ∈ Finset.range T, Dynamics.kuramotoOrderParam N (θ t) ≤ (T : ℝ) := by
      calc
        ∑ t ∈ Finset.range T, Dynamics.kuramotoOrderParam N (θ t)
          ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ Dynamics.kuramotoOrderParam_le_one N (θ t)
        _ = (T : ℝ) := by simp
    rw [inv_mul_le_iff₀ hpos]
    linarith

variable {n : Type*} [Fintype n]

/-- Directional eigenvector pattern alignment order parameter:
$\rho^{(v)}(\theta) = \left| \frac{1}{N} \sum_{i=1}^N e^{\mathrm{i}\theta_i}
e^{-\mathrm{i}\mathrm{Arg}[v_i]} \right|$. -/
noncomputable def patternOrderParam (v : n → ℂ) (θ : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ *
    ‖∑ i : n, Complex.exp (Complex.I * (θ i : ℂ)) *
      Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ))‖

theorem patternOrderParam_def (v : n → ℂ) (θ : n → ℝ) :
    patternOrderParam v θ =
      (Fintype.card n : ℝ)⁻¹ *
        ‖∑ i : n, Complex.exp (Complex.I * (θ i : ℂ)) *
          Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ))‖ := by
  rfl

theorem patternOrderParam_nonneg (v : n → ℂ) (θ : n → ℝ) : 0 ≤ patternOrderParam v θ := by
  rw [patternOrderParam_def]
  positivity

theorem patternOrderParam_le_one (v : n → ℂ) (θ : n → ℝ) : patternOrderParam v θ ≤ 1 := by
  rw [patternOrderParam_def]
  by_cases hcard : Fintype.card n = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum :
        ‖∑ i : n, Complex.exp (Complex.I * (θ i : ℂ)) *
          Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ))‖ ≤ (Fintype.card n : ℝ) := by
      calc
        ‖∑ i : n, Complex.exp (Complex.I * (θ i : ℂ)) *
            Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ))‖
          ≤ ∑ i : n, ‖Complex.exp (Complex.I * (θ i : ℂ)) *
              Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _i : n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : Complex.I * (θ i : ℂ) = ((θ i : ℂ) * Complex.I) := mul_comm _ _
            have h2 : -Complex.I * (Complex.arg (v i) : ℂ) =
                ((-(Complex.arg (v i)) : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
              mul_one]
        _ = (Fintype.card n : ℝ) := by simp
    rw [inv_mul_le_iff₀ hpos]
    linarith

/-- Exact unit pattern alignment ($\rho^{(v)}(\theta) = 1$) whenever the oscillator phases match
the eigenvector arguments up to a uniform global phase offset $\theta_i = \arg(v_i) + c$. -/
theorem patternOrderParam_eq_one_of_phase_shift [Nonempty n] (v : n → ℂ) (c : ℝ) :
    patternOrderParam v (fun i ↦ Complex.arg (v i) + c) = 1 := by
  rw [patternOrderParam_def]
  have hterm : ∀ i : n,
      Complex.exp (Complex.I * ((Complex.arg (v i) + c : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (Complex.arg (v i) : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ)) := by
    intro i
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  have hmul : Complex.I * (c : ℂ) = ((c : ℂ) * Complex.I) := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hne

end OrderParameters

section DFTOrderParameterOrthogonality

private lemma dftMatrix_arg_zero {N : ℕ} [NeZero N] (i : Fin N) :
    Complex.arg (Matrix.dftMatrix N i 0) = 0 := by
  have hsqrt_pos : 0 < (Real.sqrt N)⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  simp only [Matrix.dftMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one, ← Complex.ofReal_inv]
  exact Complex.arg_ofReal_of_nonneg hsqrt_pos.le

private lemma dftMatrix_apply_neg {N : ℕ} [NeZero N] (i k : Fin N) :
    Matrix.dftMatrix N i (-k) = star (Matrix.dftMatrix N i k) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 1
  have hconj :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk
    simp
  · have hklt := k.isLt
    have hneg : (((-k : Fin N) : ℕ) : ℂ) = (N : ℂ) - (k : ℂ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hklt.le]
    rw [hneg, show -2 * Real.pi * Complex.I * (i : ℂ) * ((N : ℂ) - (k : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ) +
          ((-(i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_I_mul_arg_dftMatrix {N : ℕ} [NeZero N] (i k : Fin N) :
    Complex.exp (Complex.I * (Complex.arg (Matrix.dftMatrix N i k) : ℂ)) =
      (Real.sqrt N : ℂ) * Matrix.dftMatrix N i k := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hnorm : ‖Matrix.dftMatrix N i k‖ = (Real.sqrt N)⁻¹ := by
    rw [Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le]
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (i : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (Matrix.dftMatrix N i k)
  rw [hnorm, Complex.ofReal_inv, mul_comm (Complex.arg _ : ℂ) Complex.I] at hpolar
  calc
    Complex.exp (Complex.I * (Complex.arg (Matrix.dftMatrix N i k) : ℂ))
      = ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)⁻¹) *
          Complex.exp (Complex.I * (Complex.arg (Matrix.dftMatrix N i k) : ℂ)) := by
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
    _ = (Real.sqrt N : ℂ) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (Complex.I * (Complex.arg (Matrix.dftMatrix N i k) : ℂ))) := by ring
    _ = (Real.sqrt N : ℂ) * Matrix.dftMatrix N i k := by rw [hpolar]

private lemma exp_neg_I_mul_arg_dftMatrix {N : ℕ} [NeZero N] (i k : Fin N) :
    Complex.exp (-Complex.I * (Complex.arg (Matrix.dftMatrix N i k) : ℂ)) =
      (Real.sqrt N : ℂ) * star (Matrix.dftMatrix N i k) := by
  have hconj := congrArg star (exp_I_mul_arg_dftMatrix i k)
  simp only [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal] at hconj
  exact hconj

/-- At the synchronous DFT mode $k = 0$, the directional alignment order parameter
$\rho^{(0)}(\theta)$ reduces identically to `Dynamics.kuramotoOrderParam`. -/
theorem patternOrderParam_dftCol_zero_eq_kuramotoOrderParam {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    patternOrderParam ((Matrix.dftMatrix N).col 0) θ = Dynamics.kuramotoOrderParam N θ := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [patternOrderParam_def, Fintype.card_fin, Matrix.col_apply,
    dftMatrix_arg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- Exact orthonormal mode discrimination of $\rho^{(k)}$ across DFT eigenvector phase profiles:
$\rho^{(k)}(\arg(v_m)) = 1$ when $m = k$ and $\rho^{(k)}(\arg(v_m)) = 0$ when $m \ne k$. -/
theorem patternOrderParam_dftCol_eq_ite {N : ℕ} [NeZero N] (k m : Fin N) :
    patternOrderParam ((Matrix.dftMatrix N).col k)
      (fun i ↦ Complex.arg (((Matrix.dftMatrix N).col m) i)) = if k = m then 1 else 0 := by
  rw [patternOrderParam_def, Fintype.card_fin]
  have hterm : ∀ i : Fin N,
      Complex.exp (Complex.I * (Complex.arg (((Matrix.dftMatrix N).col m) i) : ℂ)) *
        Complex.exp (-Complex.I * (Complex.arg (((Matrix.dftMatrix N).col k) i) : ℂ)) =
      (N : ℂ) * (star (Matrix.dftMatrix N i k) * Matrix.dftMatrix N i m) := by
    intro i
    simp only [Matrix.col_apply, exp_I_mul_arg_dftMatrix, exp_neg_I_mul_arg_dftMatrix]
    have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
    calc
      ((Real.sqrt N : ℂ) * Matrix.dftMatrix N i m) *
          ((Real.sqrt N : ℂ) * star (Matrix.dftMatrix N i k))
        = ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) *
            (star (Matrix.dftMatrix N i k) * Matrix.dftMatrix N i m) := by ring
      _ = (N : ℂ) * (star (Matrix.dftMatrix N i k) * Matrix.dftMatrix N i m) := by rw [hsq]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have horth :
      ∑ i : Fin N, star (Matrix.dftMatrix N i k) * Matrix.dftMatrix N i m =
        if k = m then 1 else 0 := by
    have hmul := congrFun (congrFun (Matrix.dftMatrix_conjTranspose_mul_self N) k) m
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hmul
  rw [horth]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hkm : k = m
  · subst hkm
    simp [inv_mul_cancel₀ hNne]
  · simp [hkm]

/-- The synchronous DFT mode $k = 0$ has unit Kuramoto order parameter $R = 1$. -/
theorem kuramotoOrderParam_dftCol_zero_eq_one {N : ℕ} [NeZero N] :
    Dynamics.kuramotoOrderParam N (fun i ↦ Complex.arg (((Matrix.dftMatrix N).col 0) i)) = 1 := by
  rw [← patternOrderParam_dftCol_zero_eq_kuramotoOrderParam, patternOrderParam_dftCol_eq_ite]
  simp

/-- Every nonzero DFT traveling-wave mode $k \ne 0$ has identically zero Kuramoto synchronization
order parameter $R = 0$. -/
theorem kuramotoOrderParam_dftCol_ne_zero_eq_zero {N : ℕ} [NeZero N] {k : Fin N} (hk : k ≠ 0) :
    Dynamics.kuramotoOrderParam N (fun i ↦ Complex.arg (((Matrix.dftMatrix N).col k) i)) = 0 := by
  rw [← patternOrderParam_dftCol_zero_eq_kuramotoOrderParam, patternOrderParam_dftCol_eq_ite]
  simp [hk.symm]

/-- Over any positive time horizon $T \ne 0$, the synchronous DFT mode $k = 0$ has unit
time-averaged Kuramoto order parameter $\langle R \rangle = 1$. -/
theorem timeAvgKuramotoOrderParam_dftCol_zero_eq_one {N T : ℕ} [NeZero N] (hT : T ≠ 0) :
    timeAvgKuramotoOrderParam N
      (fun _ i ↦ Complex.arg (((Matrix.dftMatrix N).col 0) i)) T = 1 := by
  rw [timeAvgKuramotoOrderParam_const_time hT, kuramotoOrderParam_dftCol_zero_eq_one]

/-- Over any positive time horizon $T \ne 0$, every nonzero DFT traveling-wave mode $k \ne 0$ has
vanishing time-averaged Kuramoto order parameter $\langle R \rangle = 0$. -/
theorem timeAvgKuramotoOrderParam_dftCol_ne_zero_eq_zero {N T : ℕ} [NeZero N] (hT : T ≠ 0)
    {k : Fin N} (hk : k ≠ 0) :
    timeAvgKuramotoOrderParam N
      (fun _ i ↦ Complex.arg (((Matrix.dftMatrix N).col k) i)) T = 0 := by
  rw [timeAvgKuramotoOrderParam_const_time hT, kuramotoOrderParam_dftCol_ne_zero_eq_zero hk]

/-- Opposite wave chirality of conjugate DFT modes $k$ and $-k$: for every interior component
with $\arg((F_N)_{i, k}) \ne \pi$, the opposite mode satisfies
$\arg((F_N)_{i, -k}) = -\arg((F_N)_{i, k})$. -/
theorem dftCol_neg_phase_conjugate {N : ℕ} [NeZero N] (i k : Fin N)
    (hpi : Complex.arg (((Matrix.dftMatrix N).col k) i) ≠ Real.pi) :
    Complex.arg (((Matrix.dftMatrix N).col (-k)) i) =
      -Complex.arg (((Matrix.dftMatrix N).col k) i) := by
  simp only [Matrix.col_apply, dftMatrix_apply_neg, RCLike.star_def, Complex.arg_conj]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hpi h)

end DFTOrderParameterOrthogonality

section ModalDecomposition

variable {n : Type*} [Fintype n]

/-- Modal expansion coefficient $\alpha_k = \langle v_k, x \rangle$ of a state vector $x$ onto
an eigenvector $v_k$ under the standard complex inner product (conjugate-linear in $v_k$). -/
noncomputable def modalCoeff (v x : n → ℂ) : ℂ :=
  ⟪WithLp.toLp 2 v, WithLp.toLp 2 x⟫_ℂ

theorem modalCoeff_def (v x : n → ℂ) :
    modalCoeff v x = ⟪WithLp.toLp 2 v, WithLp.toLp 2 x⟫_ℂ := by
  rfl

/-- Eigenmode contribution $\mu_k(t) = \langle x(t), v_k \rangle$ of a state $x$ along
an eigenvector $v_k$. -/
noncomputable def eigenmodeContribution (v x : n → ℂ) : ℂ :=
  ⟪WithLp.toLp 2 x, WithLp.toLp 2 v⟫_ℂ

theorem eigenmodeContribution_def (v x : n → ℂ) :
    eigenmodeContribution v x = ⟪WithLp.toLp 2 x, WithLp.toLp 2 v⟫_ℂ := by
  rfl

theorem eigenmodeContribution_eq_star_modalCoeff (v x : n → ℂ) :
    eigenmodeContribution v x = star (modalCoeff v x) := by
  rw [eigenmodeContribution_def, modalCoeff_def, RCLike.star_def, inner_conj_symm]

theorem norm_eigenmodeContribution_eq_norm_modalCoeff (v x : n → ℂ) :
    ‖eigenmodeContribution v x‖ = ‖modalCoeff v x‖ := by
  rw [eigenmodeContribution_eq_star_modalCoeff, norm_star]

private lemma exp_smul_rowCirculant_mulVec_eq_sum_dftBasis {N : ℕ} [NeZero N]
    (z : ℂ) (w : Fin N → ℂ) (x₀ : Fin N → ℂ) :
    NormedSpace.exp (z • Matrix.rowCirculant w) *ᵥ x₀ =
      ∑ k : Fin N,
        (⟪Matrix.dftBasis N k, WithLp.toLp 2 x₀⟫_ℂ *
          Complex.exp (z * Matrix.dftCirculantEigenvalue w k)) •
        (Matrix.dftMatrix N).col k := by
  rw [Matrix.exp_smul_rowCirculant_mulVec]
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      ⟪Matrix.dftBasis N k, WithLp.toLp 2 x₀⟫_ℂ =
        ∑ j : Fin N, star (Matrix.dftMatrix N j k) * x₀ j := by
    rw [Matrix.dftBasis_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
  rw [hinner, Matrix.mulVec, dotProduct]
  simp only [Matrix.conjTranspose_apply]
  ring

private lemma exp_smul_rowCirculant_mulVec_dftMatrix_col {N : ℕ} [NeZero N]
    (z : ℂ) (w : Fin N → ℂ) (k : Fin N) :
    NormedSpace.exp (z • Matrix.rowCirculant w) *ᵥ (Matrix.dftMatrix N).col k =
      Complex.exp (z * Matrix.dftCirculantEigenvalue w k) • (Matrix.dftMatrix N).col k := by
  rw [Matrix.exp_smul_rowCirculant_mulVec]
  have horth :
      (Matrix.dftMatrix N)ᴴ *ᵥ (Matrix.dftMatrix N).col k = Pi.single k (1 : ℂ) := by
    ext r
    have h := congrFun (congrFun (Matrix.dftMatrix_conjTranspose_mul_self N) r) k
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h
  rw [horth]
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, Matrix.col_apply,
    smul_eq_mul]
  exact mul_comm _ _

/-- Orthonormal DFT modal expansion of the continuous complex-valued Kuramoto flow:
$x(t) = e^{\mathrm{i}\omega_0 t} \sum_{k=0}^{N-1} \alpha_k e^{\lambda_k(w) t}
(F_N)_{\bullet, k}$. -/
theorem complexKuramotoLinearSol_eq_sum_dftBasis {N : ℕ} [NeZero N]
    (ω₀ : ℝ) (w : Fin N → ℂ) (x₀ : Fin N → ℂ) (t : ℝ) :
    complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w) x₀ t =
      ∑ k : Fin N,
        (Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
          modalCoeff ((Matrix.dftMatrix N).col k) x₀ *
          Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w k)) •
        (Matrix.dftMatrix N).col k := by
  rw [complexKuramotoLinearSol_def, exp_smul_rowCirculant_mulVec_eq_sum_dftBasis,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : Matrix.dftBasis N k = WithLp.toLp 2 ((Matrix.dftMatrix N).col k) := by
    ext i
    simp [Matrix.dftBasis_apply]
  rw [smul_smul, modalCoeff_def, hcol]
  ring_nf

/-- Orthonormal DFT modal expansion of the discrete unit-modulus iterative procedure:
$x(t + \varsigma) = \Lambda\big[e^{\mathrm{i}\omega_0 \varsigma} \sum_{k=0}^{N-1}
\alpha_k(t) e^{\lambda_k(w) \varsigma} (F_N)_{\bullet, k}\big]$. -/
theorem complexKuramotoStep_eq_unitModulusProj_sum_dftBasis {N : ℕ} [NeZero N]
    (ω₀ : ℝ) (w : Fin N → ℂ) (ς : ℝ) (x : Fin N → ℂ) :
    complexKuramotoStep ω₀ (Matrix.rowCirculant w) ς x =
      unitModulusProj
        (∑ k : Fin N,
          (Complex.exp (Complex.I * (ω₀ : ℂ) * (ς : ℂ)) *
            modalCoeff ((Matrix.dftMatrix N).col k) x *
            Complex.exp ((ς : ℂ) * Matrix.dftCirculantEigenvalue w k)) •
          (Matrix.dftMatrix N).col k) := by
  rw [complexKuramotoStep_def, complexKuramotoLinearSol_eq_sum_dftBasis]

/-- Exact time evolution of the $k$-th eigenmode projection $\mu_k(t) = \langle x(t), v_k \rangle$
along the linear complex Kuramoto flow. -/
theorem eigenmodeContribution_complexKuramotoLinearSol {N : ℕ} [NeZero N]
    (ω₀ : ℝ) (w : Fin N → ℂ) (x₀ : Fin N → ℂ) (t : ℝ) (k : Fin N) :
    eigenmodeContribution ((Matrix.dftMatrix N).col k)
        (complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w) x₀ t) =
      star (Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
          Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w k)) *
        eigenmodeContribution ((Matrix.dftMatrix N).col k) x₀ := by
  rw [eigenmodeContribution_eq_star_modalCoeff, eigenmodeContribution_eq_star_modalCoeff,
    ← star_mul, mul_comm]
  congr 1
  rw [complexKuramotoLinearSol_eq_sum_dftBasis, modalCoeff_def]
  have hcol : ∀ m : Fin N, WithLp.toLp 2 ((Matrix.dftMatrix N).col m) = Matrix.dftBasis N m := by
    intro m
    ext i
    simp [Matrix.dftBasis_apply]
  have hsum :
      WithLp.toLp 2
          (∑ m : Fin N,
            (Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
              modalCoeff ((Matrix.dftMatrix N).col m) x₀ *
              Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w m)) •
            (Matrix.dftMatrix N).col m) =
        ∑ m : Fin N,
          (Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
            modalCoeff ((Matrix.dftMatrix N).col m) x₀ *
            Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w m)) •
          Matrix.dftBasis N m := by
    ext i
    simp [Matrix.dftBasis_apply]
  rw [hcol k, hsum, inner_sum]
  rw [Finset.sum_eq_single k]
  · have hnorm1 : ‖Matrix.dftBasis N k‖ = 1 := (Matrix.dftBasis N).orthonormal.1 k
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm1]
    simp only [modalCoeff_def, hcol k]
    norm_num
    ring
  · intro m _ hmk
    rw [inner_smul_right, (Matrix.dftBasis N).orthonormal.2 hmk.symm, mul_zero]
  · intro hkmem
    exact False.elim (hkmem (Finset.mem_univ k))

/-- Exponential growth/decay law for the magnitude of each eigenmode contribution:
$|\mu_k(t)| = e^{\mathrm{Re}(\lambda_k(w)) t} |\mu_k(0)|$. -/
theorem norm_eigenmodeContribution_complexKuramotoLinearSol {N : ℕ} [NeZero N]
    (ω₀ : ℝ) (w : Fin N → ℂ) (x₀ : Fin N → ℂ) (t : ℝ) (k : Fin N) :
    ‖eigenmodeContribution ((Matrix.dftMatrix N).col k)
        (complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w) x₀ t)‖ =
      Real.exp (t * (Matrix.dftCirculantEigenvalue w k).re) *
        ‖eigenmodeContribution ((Matrix.dftMatrix N).col k) x₀‖ := by
  rw [eigenmodeContribution_complexKuramotoLinearSol, norm_mul, norm_star, norm_mul]
  have hrot : ‖Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show Complex.I * (ω₀ : ℂ) * (t : ℂ) = ((ω₀ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have heig :
      ‖Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w k)‖ =
        Real.exp (t * (Matrix.dftCirculantEigenvalue w k).re) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hrot, heig, one_mul]

/-- Global equal-modulus invariance along a pure DFT eigenmode: if $x_0 = c (F_N)_{\bullet, k}$,
then every oscillator $i$ maintains the exact same modulus
$\|x_i(t)\| = \|c\| e^{\mathrm{Re}(\lambda_k(w)) t} / \sqrt{N}$ for all $t \in \mathbb{R}$. -/
theorem pure_dftMode_norm_eq_const {N : ℕ} [NeZero N]
    (ω₀ : ℝ) (w : Fin N → ℂ) (c : ℂ) (k : Fin N) (t : ℝ) (i : Fin N) :
    ‖complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w)
        (c • (Matrix.dftMatrix N).col k) t i‖ =
      ‖c‖ * Real.exp (t * (Matrix.dftCirculantEigenvalue w k).re) / Real.sqrt N := by
  rw [complexKuramotoLinearSol_def, Matrix.mulVec_smul,
    exp_smul_rowCirculant_mulVec_dftMatrix_col, smul_smul, Pi.smul_apply, smul_eq_mul,
    norm_mul, norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul]
  have hrot : ‖Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show Complex.I * (ω₀ : ℂ) * (t : ℂ) = ((ω₀ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have heig :
      ‖Complex.exp ((t : ℂ) * Matrix.dftCirculantEigenvalue w k)‖ =
        Real.exp (t * (Matrix.dftCirculantEigenvalue w k).re) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hcol_norm : ‖((Matrix.dftMatrix N).col k) i‖ = (Real.sqrt N)⁻¹ := by
    simp only [Matrix.col_apply, Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le]
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (i : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
  rw [hrot, heig, hcol_norm, one_mul, div_eq_mul_inv]
  ring

/-- Exact all-time nonlinear phase-velocity match along a pure DFT traveling-wave eigenmode:
when $W = C(w)$ is circulant and $x_0 = c (F_N)_{\bullet, k}$, the equal-modulus property holds
for all $t \in \mathbb{R}$, so $\frac{d}{dt}\arg(x_i(t))$ agrees identically with the nonlinear
phase-lag Kuramoto vector field at every time $t$ where $x_i(t) \in \mathrm{slitPlane}$. -/
theorem pure_dftMode_exact_nonlinear_phase_evolution {N : ℕ} [NeZero N]
    (ω₀ ε : ℝ) (η A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℂ)
    (hW : delayOperatorMatrix ε η A = Matrix.rowCirculant w)
    (c : ℂ) (k : Fin N) (t : ℝ) (i : Fin N)
    (hslit : complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w)
      (c • (Matrix.dftMatrix N).col k) t i ∈ Complex.slitPlane) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.arg (complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w)
        (c • (Matrix.dftMatrix N).col k) s i))
      (phaseLagKuramotoRHS (fun _ ↦ ω₀) ε A η
        (fun j ↦ Complex.arg (complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w)
          (c • (Matrix.dftMatrix N).col k) t j)) i) t := by
  let x₀ := c • (Matrix.dftMatrix N).col k
  let x := complexKuramotoLinearSol ω₀ (delayOperatorMatrix ε η A) x₀
  have hsol := (isLinearComplexKuramotoSol_iff ω₀ ε η A x₀ x).mpr (fun _ ↦ rfl)
  have hode := hsol.2 t i
  have heq_sol : ∀ s : ℝ,
      complexKuramotoLinearSol ω₀ (Matrix.rowCirculant w) x₀ s = x s := by
    intro s
    simp [x, hW]
  have hslit' : x t i ∈ Complex.slitPlane := by
    rw [← heq_sol t]
    exact hslit
  have hnorm : ∀ j : Fin N, ‖x t j‖ = ‖x t i‖ := by
    intro j
    rw [← heq_sol t]
    dsimp only [x₀]
    rw [pure_dftMode_norm_eq_const, pure_dftMode_norm_eq_const]
  have hderiv := hasDerivAt_arg_complexKuramoto_of_equal_norm
    (fun _ ↦ ω₀) ε η A x t i hode hslit' hnorm
  dsimp only [x, x₀] at hderiv
  rw [hW] at hderiv
  exact hderiv

private lemma norm_eigenvalue_le_of_delayZero {N : ℕ} {ε r : ℝ} (hε : 0 ≤ ε)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j : Fin N, 0 ≤ A i j)
    {v : Fin N → ℝ} (hv_pos : ∀ i : Fin N, 0 < v i) (hAv : A *ᵥ v ≤ r • v)
    {μ : ℂ} {z : Fin N → ℂ} (hz : z ≠ 0)
    (hWz : (delayOperatorMatrix ε 0 A).mulVec z = μ • z) :
    ‖μ‖ ≤ ε * r ∧ μ.re ≤ ε * r := by
  have hnorm : ‖μ‖ ≤ ε * r := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [delayOperatorMatrix_zero_eps, Matrix.zero_mulVec] at hWz
      have hμ0 : μ = 0 := by
        by_contra hμ
        apply hz
        ext i
        have hi := congrFun hWz i
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hμ
      simp [hμ0]
    · have hAz : A.map Complex.ofReal *ᵥ z = (μ / (ε : ℂ)) • z := by
        rw [delayOperatorMatrix_zero_lag, Matrix.smul_mulVec] at hWz
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
        ext i
        have hi := congrFun hWz i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        calc
          (A.map Complex.ofReal *ᵥ z) i
            = (ε : ℂ)⁻¹ * ((ε : ℂ) * (A.map Complex.ofReal *ᵥ z) i) := by
              rw [inv_mul_cancel_left₀ hεc]
          _ = (ε : ℂ)⁻¹ * (μ * z i) := by rw [hi]
          _ = (μ / (ε : ℂ)) * z i := by ring
      have hbound : ‖μ / (ε : ℂ)‖ ≤ r :=
        Matrix.norm_le_of_mulVec_le_smul hA hv_pos hAv hz hAz
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, div_le_iff₀ hε_pos] at hbound
      linarith
  exact ⟨hnorm, (Complex.re_le_norm μ).trans hnorm⟩

/-- Constant-row-sum nonnegative weighted network without delay: for any entrywise nonnegative
matrix $A$ on $\mathrm{Fin}\,N$ ($N \ge 1$) with constant row sum $\sum_j A_{ij} = d$ and coupling
$\epsilon \ge 0$, the uniform vector $\mathbf{1}$ is an eigenvector of the zero-delay operator
$W = \epsilon e^{-\mathrm{i}\cdot 0} \circ A$ with leading eigenvalue $\epsilon d$
($\|\mu\| \le \epsilon d$ and $\mathrm{Re}(\mu) \le \epsilon d$ for every complex eigenvalue
$\mu$ of $W$), zero phase difference ($\arg(\mathbf{1}_i) = 0$), and unit Kuramoto order parameter
($R = 1$). -/
theorem allOnes_eigenvector_zero_delay {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j : Fin N, 0 ≤ A i j)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, A i j = d) :
    let v : Fin N → ℂ := fun _ ↦ 1
    (delayOperatorMatrix ε 0 A).mulVec v = ((ε * d : ℝ) : ℂ) • v ∧
    (∀ i : Fin N, Complex.arg (v i) = 0) ∧
    Dynamics.kuramotoOrderParam N (fun i ↦ Complex.arg (v i)) = 1 ∧
    (∀ (μ : ℂ) (z : Fin N → ℂ), z ≠ 0 →
      (delayOperatorMatrix ε 0 A).mulVec z = μ • z →
      ‖μ‖ ≤ ε * d ∧ μ.re ≤ ε * d) := by
  intro v
  have hAv : A *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) ≤ d • (fun _ : Fin N ↦ (1 : ℝ)) := by
    intro i
    simp [Matrix.mulVec, dotProduct, hrow i]
  refine ⟨?_, fun _ ↦ Complex.arg_one, ?_, fun μ z hz hWz ↦ ?_⟩
  · rw [delayOperatorMatrix_zero_lag]
    ext i
    simp [Matrix.mulVec, dotProduct, v, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Complex.ofReal_sum, hrow i]
  · simp only [v, Complex.arg_one]
    exact Dynamics.kuramotoOrderParam_const (NeZero.pos N) 0
  · exact norm_eigenvalue_le_of_delayZero hε hA (fun _ ↦ zero_lt_one) hAv hz hWz

/-- General heterogeneous weighted network without delay (Section III, lines 176–190, Fig. 4a–b):
for any irreducible entrywise nonnegative weighted connectivity matrix $A$ on $\mathrm{Fin}\,N$
($N \ge 1$, without assuming constant row sums) and $\epsilon \ge 0$, there exist a positive
Perron root $r > 0$ (equal to the spectral radius of $A$) and an entrywise strictly positive
eigenvector $v$ ($v_i > 0$) such that $W v = (\epsilon r) v$ for
$W = \epsilon e^{-\mathrm{i}\cdot 0} \circ A$, $v$ attains zero phase difference across all nodes
($\arg(v_i) = 0$) and unit Kuramoto order parameter ($R = 1$), and $\epsilon r$ is the leading
eigenvalue ($\|\mu\| \le \epsilon r$ and $\mathrm{Re}(\mu) \le \epsilon r$ for every complex
eigenvalue $\mu$ of $W$). -/
theorem perron_eigenvector_zero_delay {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (v : Fin N → ℝ),
      0 < r ∧
      (∀ i : Fin N, 0 < v i) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      (let vc : Fin N → ℂ := fun i ↦ (v i : ℂ)
       (delayOperatorMatrix ε 0 A).mulVec vc = ((ε * r : ℝ) : ℂ) • vc ∧
       (∀ i : Fin N, Complex.arg (vc i) = 0) ∧
       Dynamics.kuramotoOrderParam N (fun i ↦ Complex.arg (vc i)) = 1 ∧
       (∀ (μ : ℂ) (z : Fin N → ℂ), z ≠ 0 →
         (delayOperatorMatrix ε 0 A).mulVec z = μ • z →
         ‖μ‖ ≤ ε * r ∧ μ.re ≤ ε * r)) := by
  obtain ⟨r, hr, v, hpos, hAv_eq⟩ := hA.exists_mulVec_eq_smul
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hpos hAv_eq
  refine ⟨r, v, hr, hpos, hspec, ?_⟩
  intro vc
  have hAv_le : A *ᵥ v ≤ r • v := hAv_eq.le
  have harg : ∀ i : Fin N, Complex.arg (vc i) = 0 :=
    fun i ↦ Complex.arg_ofReal_of_nonneg (hpos i).le
  refine ⟨?_, harg, ?_, fun μ z hz hWz ↦ ?_⟩
  · rw [delayOperatorMatrix_zero_lag]
    ext i
    have hi := congrFun hAv_eq i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc
      (ε : ℂ) * ∑ j : Fin N, (A.map Complex.ofReal) i j * vc j
        = (ε : ℂ) * ((∑ j : Fin N, A i j * v j : ℝ) : ℂ) := by
            simp [vc, Complex.ofReal_sum]
      _ = (ε : ℂ) * ((r * v i : ℝ) : ℂ) := by rw [hi]
      _ = ((ε * r : ℝ) : ℂ) * vc i := by
            simp only [vc, Complex.ofReal_mul]
            ring
  · simp_rw [harg]
    exact Dynamics.kuramotoOrderParam_const (NeZero.pos N) 0
  · exact norm_eigenvalue_le_of_delayZero hε hA.nonneg hpos hAv_le hz hWz

/-- Symmetric heterogeneous weighted network without delay (e.g., undirected weighted brain
connectivity): if $A$ is symmetric, entrywise nonnegative, and irreducible on $\mathrm{Fin}\,N$
($N \ge 1$) with $\epsilon > 0$, then for its Perron root $r > 0$ and strictly positive
eigenvector $v$, every eigenvalue $\mu$ of $W = \epsilon e^{-\mathrm{i}\cdot 0} \circ A$ is real
with $\mu \le \epsilon r$, every non-leading eigenvalue satisfies $\mathrm{Re}(\mu) < \epsilon r$,
and every eigenvector $z$ associated with the leading eigenvalue $\epsilon r$ is a nonzero complex
scalar multiple of $v$, hence has zero phase difference across all nodes ($\arg(z_i) = \arg(z_j)$)
and unit Kuramoto order parameter ($R = 1$). -/
theorem perron_eigenvector_zero_delay_strict_of_isSymm {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    {A : Matrix (Fin N) (Fin N) ℝ} (hAs : A.IsSymm) (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (v : Fin N → ℝ),
      0 < r ∧
      (∀ i : Fin N, 0 < v i) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      (let vc : Fin N → ℂ := fun i ↦ (v i : ℂ)
       let lam₀ : ℝ := ε * r
       0 < lam₀ ∧
       (delayOperatorMatrix ε 0 A).mulVec vc = (lam₀ : ℂ) • vc ∧
       (∀ (μ : ℂ) (z : Fin N → ℂ), z ≠ 0 →
         (delayOperatorMatrix ε 0 A).mulVec z = μ • z →
         μ.im = 0 ∧ μ.re ≤ lam₀ ∧
         (μ ≠ (lam₀ : ℂ) → μ.re < lam₀) ∧
         (μ = (lam₀ : ℂ) →
           (∃ c : ℂ, c ≠ 0 ∧ z = c • vc) ∧
           (∀ i j : Fin N, Complex.arg (z i) = Complex.arg (z j)) ∧
           Dynamics.kuramotoOrderParam N (fun i ↦ Complex.arg (z i)) = 1))) := by
  obtain ⟨r, hr, v, hpos, hAv_eq⟩ := hA.exists_mulVec_eq_smul
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hpos hAv_eq
  refine ⟨r, v, hr, hpos, hspec, ?_⟩
  intro vc lam₀
  have hAv_le : A *ᵥ v ≤ r • v := hAv_eq.le
  have hWeig : (delayOperatorMatrix ε 0 A).mulVec vc = (lam₀ : ℂ) • vc := by
    rw [delayOperatorMatrix_zero_lag]
    ext i
    have hi := congrFun hAv_eq i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc
      (ε : ℂ) * ∑ j : Fin N, (A.map Complex.ofReal) i j * vc j
        = (ε : ℂ) * ((∑ j : Fin N, A i j * v j : ℝ) : ℂ) := by
            simp [vc, Complex.ofReal_sum]
      _ = (ε : ℂ) * ((r * v i : ℝ) : ℂ) := by rw [hi]
      _ = (lam₀ : ℂ) * vc i := by
            simp only [vc, lam₀, Complex.ofReal_mul]
            ring
  refine ⟨mul_pos hε hr, hWeig, fun μ z hz hWz ↦ ?_⟩
  have hbound := norm_eigenvalue_le_of_delayZero hε.le hA.nonneg hpos hAv_le hz hWz
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hAz : A.map Complex.ofReal *ᵥ z = (μ / (ε : ℂ)) • z := by
    rw [delayOperatorMatrix_zero_lag, Matrix.smul_mulVec] at hWz
    ext i
    have hi := congrFun hWz i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc
      (A.map Complex.ofReal *ᵥ z) i
        = (ε : ℂ)⁻¹ * ((ε : ℂ) * (A.map Complex.ofReal *ᵥ z) i) := by
          rw [inv_mul_cancel_left₀ hεc]
      _ = (ε : ℂ)⁻¹ * (μ * z i) := by rw [hi]
      _ = (μ / (ε : ℂ)) * z i := by ring
  set μ₀ : ℂ := μ / (ε : ℂ)
  set s : ℂ := ∑ i : Fin N, star (z i) * z i
  have hs_real : s = ((∑ i : Fin N, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [s, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hs_pos : 0 < ∑ i : Fin N, ‖z i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, z i₀ ≠ 0 := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (‖z i‖))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hs_ne : s ≠ 0 := by
    rw [hs_real]
    exact Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hform : ∑ i : Fin N, star (z i) * (A.map Complex.ofReal *ᵥ z) i = μ₀ * s := by
    calc
      ∑ i : Fin N, star (z i) * (A.map Complex.ofReal *ᵥ z) i
        = ∑ i : Fin N, star (z i) * (μ₀ * z i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [congrFun hAz i]
            rfl
      _ = μ₀ * s := by
            simp only [s, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hherm : star (∑ i : Fin N, star (z i) * (A.map Complex.ofReal *ᵥ z) i) =
      ∑ i : Fin N, star (z i) * (A.map Complex.ofReal *ᵥ z) i := by
    simp only [map_sum, map_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Finset.mul_sum, RCLike.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAs.apply j i]
    ring
  have hstar_eq : star μ₀ = μ₀ := by
    have h1 : star (μ₀ * s) = μ₀ * s := by
      rw [← hform]
      exact hherm
    have hs_star : star s = s := by
      rw [hs_real, RCLike.star_def, Complex.conj_ofReal]
    rw [star_mul, mul_comm (star s) (star μ₀), hs_star] at h1
    exact mul_right_cancel₀ hs_ne h1
  have hμ₀_im : μ₀.im = 0 := by
    have him := congrArg Complex.im hstar_eq
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  have hμ_im : μ.im = 0 := by
    have hμ_eq : μ = (ε : ℂ) * μ₀ := by
      simp only [μ₀]
      field_simp [hεc]
    rw [hμ_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hμ₀_im]
    ring
  have hμ_eq_re : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hμ_im])
  refine ⟨hμ_im, hbound.2, fun hne ↦ ?_, fun heq ↦ ?_⟩
  · refine lt_of_le_of_ne hbound.2 fun hre_eq ↦ hne ?_
    rw [hμ_eq_re, hre_eq]
  · have hAz_root : A.map Complex.ofReal *ᵥ z = (r : ℂ) • z := by
      rw [hAz]
      congr 1
      simp only [μ₀, heq, lam₀, Complex.ofReal_mul]
      field_simp [hεc]
    have hre_eig : A *ᵥ (fun i ↦ (z i).re) = r • (fun i ↦ (z i).re) := by
      ext i
      have hi := congrArg Complex.re (congrFun hAz_root i)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
    have him_eig : A *ᵥ (fun i ↦ (z i).im) = r • (fun i ↦ (z i).im) := by
      ext i
      have hi := congrArg Complex.im (congrFun hAz_root i)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using hi
    obtain ⟨c₁, hc₁⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hpos hAv_eq hre_eig
    obtain ⟨c₂, hc₂⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hpos hAv_eq him_eig
    set c : ℂ := ⟨c₁, c₂⟩
    have hz_eq : z = c • vc := by
      ext i
      have hre_i := congrFun hc₁ i
      have him_i := congrFun hc₂ i
      apply Complex.ext
      · simp [c, vc, hre_i]
      · simp [c, vc, him_i]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hz
      rw [hz_eq, hc0, zero_smul]
    have harg_eq : ∀ i : Fin N, Complex.arg (z i) = Complex.arg c := by
      intro i
      rw [hz_eq, Pi.smul_apply, smul_eq_mul, Complex.arg_mul_real (hpos i)]
    refine ⟨⟨c, hc_ne, hz_eq⟩, fun i j ↦ by rw [harg_eq i, harg_eq j], ?_⟩
    simp_rw [harg_eq]
    exact Dynamics.kuramotoOrderParam_const (NeZero.pos N) (Complex.arg c)

end ModalDecomposition

end Papers.arxiv_2207_13785
