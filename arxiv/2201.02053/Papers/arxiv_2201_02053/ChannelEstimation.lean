module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v1), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2201_02053.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Pilot-Aided Least-Squares Channel Estimation and Optimal Pilot Design

Formalizes Section II-B-1 (`L144-L166`, –, Proposition 1)
and Appendix A (`L446-L459`, ) of Li et al. (`arXiv:2201.02053v1`):

1. **Least-squares (LS) CIR estimator and estimation error**:
   `lsChannelEstimate`, `channelEstError`, and the additive decomposition
   `lsChannelEstimate_eq_add_error` (`\hat{g}_{eq} = g_{eq} + g_e`).
2. **Channel estimation mean-square error (MSE) and error distribution**:
   `channelEstMSE` (`\epsilon = N_0 \mathrm{Tr}\{(X_p^H X_p)^{-1}\}`), the quadratic trace identity
   `norm_sq_channelEstError_eq_trace`, its expectation under spatially white zero-mean noise
   `expected_norm_sq_channelEstError` and `expected_norm_sq_channelEstError_properComplexGaussian`,
   and the circularly symmetric Gaussian law `channelEstError_hasLaw_properComplexGaussian`.
3. **Circulant Gram spectrum and Proposition 1**:
   circulant autocorrelation representation `circulant_conjTranspose_mul_self_eq`, spectral inverse
   trace formula `trace_inv_circulant_gram_eq_sum_inv_norm_dft_sq`, Parseval total spectral power
   `sum_norm_dft_sq_eq_sq_of_energy`, and Proposition 1 (`proposition_1_min_mse_iff`): for
   unit-power pilots (`∑ n, ‖x_p n‖^2 = N`), `N_0 ≤ channelEstMSE N_0 x_p` with equality if and
   only if `X_p^H X_p = N I`.
4. **Even-length Zadoff–Chu pilot optimality**:
   `zadoffChuPilot`, its exponential formula `zadoffChuPilot_apply`, and
   `zadoffChu_even_minimizes_mse` proving that coprime-root even-length Zadoff–Chu pilots satisfy
   `X_p^H X_p = N I` and achieve the minimum MSE `N_0`.

## Main declarations

- `Papers.arxiv_2201_02053.lsChannelEstimate`, `Papers.arxiv_2201_02053.channelEstError`,
  `Papers.arxiv_2201_02053.lsChannelEstimate_eq_add_error`: LS CIR estimate and error vector.
- `Papers.arxiv_2201_02053.channelEstMSE`,
  `Papers.arxiv_2201_02053.norm_sq_channelEstError_eq_trace`,
  `Papers.arxiv_2201_02053.expected_norm_sq_channelEstError`,
  `Papers.arxiv_2201_02053.expected_norm_sq_channelEstError_properComplexGaussian`,
  `Papers.arxiv_2201_02053.channelEstError_hasLaw_properComplexGaussian`: channel estimation MSE,
  trace expectation identity, and complex Gaussian error law.
- `Papers.arxiv_2201_02053.circulant_conjTranspose_mul_self_eq`,
  `Papers.arxiv_2201_02053.trace_inv_circulant_gram_eq_sum_inv_norm_dft_sq`,
  `Papers.arxiv_2201_02053.sum_norm_dft_sq_eq_sq_of_energy`: Appendix A spectral lemmas.
- `Papers.arxiv_2201_02053.proposition_1_min_mse_iff`: Proposition 1 MSE lower bound and
  characterization of optimal pilots.
- `Papers.arxiv_2201_02053.zadoffChuPilot`, `Papers.arxiv_2201_02053.zadoffChuPilot_apply`,
  `Papers.arxiv_2201_02053.zadoffChu_even_minimizes_mse`: even-length Zadoff–Chu pilot optimality.

## Source correspondence

- `CPSC-RIS.tex`, Section II-B-1 (`L144-L166`), ,
  , Proposition 1; Appendix A (`L446-L459`), .

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ZMod

namespace Papers.arxiv_2201_02053

/-! ### Least-Squares Channel Estimator and Estimation Error -/

/-- Least-squares estimate `\hat{g}_{eq} = X_p⁻¹ y` of the equivalent CIR (`CPSC-RIS.tex`,
eq. `(11)`), where `X_p = Matrix.circulant x_p`. -/
noncomputable def lsChannelEstimate {N : ℕ} [NeZero N] (x_p y : ZMod N → ℂ) : ZMod N → ℂ :=
  (Matrix.circulant x_p)⁻¹ *ᵥ y

theorem lsChannelEstimate_def {N : ℕ} [NeZero N] (x_p y : ZMod N → ℂ) :
    lsChannelEstimate x_p y = (Matrix.circulant x_p)⁻¹ *ᵥ y := by rfl

@[simp]
theorem lsChannelEstimate_apply {N : ℕ} [NeZero N] (x_p y : ZMod N → ℂ) (i : ZMod N) :
    lsChannelEstimate x_p y i = ((Matrix.circulant x_p)⁻¹ *ᵥ y) i := by rfl

/-- Channel estimation error vector `g_e = X_p⁻¹ w` (`CPSC-RIS.tex`, eq. `(11)`). -/
noncomputable def channelEstError {N : ℕ} [NeZero N] (x_p w : ZMod N → ℂ) : ZMod N → ℂ :=
  (Matrix.circulant x_p)⁻¹ *ᵥ w

theorem channelEstError_def {N : ℕ} [NeZero N] (x_p w : ZMod N → ℂ) :
    channelEstError x_p w = (Matrix.circulant x_p)⁻¹ *ᵥ w := by rfl

@[simp]
theorem channelEstError_apply {N : ℕ} [NeZero N] (x_p w : ZMod N → ℂ) (i : ZMod N) :
    channelEstError x_p w i = ((Matrix.circulant x_p)⁻¹ *ᵥ w) i := by rfl

/-- Additive decomposition of the LS channel estimate under `y = X_p g_{eq} + w` (`CPSC-RIS.tex`,
eq. `(11)`): `X_p⁻¹ (X_p g_{eq} + w) = g_{eq} + g_e` whenever `X_p` is invertible. -/
theorem lsChannelEstimate_eq_add_error {N : ℕ} [NeZero N] {x_p g_eq w : ZMod N → ℂ}
    (hx : IsUnit (Matrix.circulant x_p)) :
    (Matrix.circulant x_p)⁻¹ *ᵥ (Matrix.circulant x_p *ᵥ g_eq + w) =
      g_eq + channelEstError x_p w := by
  have hdet : IsUnit (Matrix.circulant x_p).det :=
    (Matrix.isUnit_iff_isUnit_det (Matrix.circulant x_p)).mp hx
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    channelEstError_def]

/-! ### Channel Estimation MSE and Quadratic Trace Identity -/

/-- Mean-square error `\epsilon = N_0 \mathrm{Tr}\{(X_p^H X_p)⁻¹\}` of LS channel estimation under
complex Gaussian noise of variance `N_0` (`CPSC-RIS.tex`, eq. `(13)`). -/
noncomputable def channelEstMSE {N : ℕ} [NeZero N] (N_0 : ℝ) (x_p : ZMod N → ℂ) : ℝ :=
  N_0 * (((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹).trace.re

theorem channelEstMSE_def {N : ℕ} [NeZero N] (N_0 : ℝ) (x_p : ZMod N → ℂ) :
    channelEstMSE N_0 x_p =
      N_0 * (((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹).trace.re := by
  rfl

private lemma inv_circulant_conjTranspose_mul_self {N : ℕ} [NeZero N] {x_p : ZMod N → ℂ}
    (hx : IsUnit (Matrix.circulant x_p)) :
    ((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹ =
      (Matrix.circulant x_p)⁻¹ᴴ * (Matrix.circulant x_p)⁻¹ := by
  let X := Matrix.circulant x_p
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hx
  have hcomm : Xᴴ * X = X * Xᴴ := by
    rw [Matrix.conjTranspose_circulant]
    exact Matrix.circulant_mul_comm _ _
  have hleft : (X⁻¹ᴴ * X⁻¹) * (Xᴴ * X) = 1 := by
    calc (X⁻¹ᴴ * X⁻¹) * (Xᴴ * X)
        = (X⁻¹ᴴ * X⁻¹) * (X * Xᴴ) := by rw [hcomm]
      _ = X⁻¹ᴴ * (X⁻¹ * X) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ᴴ * Xᴴ := by rw [Matrix.nonsing_inv_mul X hdet, Matrix.mul_one]
      _ = (X * X⁻¹)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv X hdet, Matrix.conjTranspose_one]
  exact Matrix.inv_eq_left_inv hleft

/-- **Quadratic Trace Identity** (`CPSC-RIS.tex`, eq. `(12)`):
`\sum_i ‖g_e(i)‖^2 = \mathrm{Re}\,\mathrm{Tr}\{(X_p^H X_p)⁻¹ w w^H\}` whenever `X_p` is
invertible. -/
theorem norm_sq_channelEstError_eq_trace {N : ℕ} [NeZero N] {x_p w : ZMod N → ℂ}
    (hx : IsUnit (Matrix.circulant x_p)) :
    ∑ i : ZMod N, ‖channelEstError x_p w i‖ ^ 2 =
      (((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹ *
        Matrix.vecMulVec w (star w)).trace.re := by
  let A := (Matrix.circulant x_p)⁻¹
  have hinv : ((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹ = Aᴴ * A :=
    inv_circulant_conjTranspose_mul_self hx
  have hcomplex :
      (∑ i : ZMod N, ((‖channelEstError x_p w i‖ : ℝ) : ℂ) ^ 2) =
        (((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹ *
          Matrix.vecMulVec w (star w)).trace := by
    rw [hinv]
    change (∑ i : ZMod N, ((‖(A *ᵥ w) i‖ : ℝ) : ℂ) ^ 2) =
      (Aᴴ * A * Matrix.vecMulVec w (star w)).trace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hnorm : ∀ i : ZMod N,
        ((‖∑ k : ZMod N, A i k * w k‖ : ℝ) : ℂ) ^ 2 =
          (∑ j : ZMod N, star (A i j * w j)) * (∑ k : ZMod N, A i k * w k) := by
      intro i
      set z : ℂ := ∑ k : ZMod N, A i k * w k
      have hconj : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * starRingEnd ℂ z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hconj, mul_comm]
      exact congrArg (· * z) (star_sum Finset.univ fun j ↦ A i j * w j)
    simp_rw [hnorm, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply]
    ring
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

private lemma integrable_finset_sum_complex {ι : Type*} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrable_zero _ _ _
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Expected MSE under Spatially White Noise** (`CPSC-RIS.tex`, eqs. `(12)`–`(13)`):
if `\mathbb{E}[w_i \overline{w_j}] = N_0 \delta_{i, j}`, then
`\mathbb{E}[\|g_e\|^2] = N_0 \mathrm{Re}\,\mathrm{Tr}\{(X_p^H X_p)⁻¹\} = \mathrm{channelEstMSE}`. -/
theorem expected_norm_sq_channelEstError {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {N_0 : ℝ} {x_p : ZMod N → ℂ} (hx : IsUnit (Matrix.circulant x_p))
    {w : Ω → ZMod N → ℂ}
    (hint : ∀ i j : ZMod N, MeasureTheory.Integrable (fun ω ↦ w ω i * star (w ω j)) P)
    (hcov : ∀ i j : ZMod N, ∫ ω, w ω i * star (w ω j) ∂P = if i = j then (N_0 : ℂ) else 0) :
    ∫ ω, (∑ i : ZMod N, ‖channelEstError x_p (w ω) i‖ ^ 2) ∂P = channelEstMSE N_0 x_p := by
  let M := ((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹
  have hpoint : ∀ ω : Ω,
      (∑ i : ZMod N, ‖channelEstError x_p (w ω) i‖ ^ 2) =
        Complex.reCLM (∑ j : ZMod N, ∑ k : ZMod N, M j k * (w ω k * star (w ω j))) := by
    intro ω
    rw [norm_sq_channelEstError_eq_trace hx]
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.reCLM_apply]
  simp_rw [hpoint]
  have hint_inner : ∀ j : ZMod N,
      MeasureTheory.Integrable (fun ω ↦ ∑ k : ZMod N, M j k * (w ω k * star (w ω j))) P := by
    intro j
    refine integrable_finset_sum_complex Finset.univ fun k _ ↦ ?_
    exact (hint k j).const_mul (M j k)
  have hint_outer :
      MeasureTheory.Integrable
        (fun ω ↦ ∑ j : ZMod N, ∑ k : ZMod N, M j k * (w ω k * star (w ω j))) P :=
    integrable_finset_sum_complex Finset.univ fun j _ ↦ hint_inner j
  rw [Complex.reCLM.integral_comp_comm hint_outer,
    integral_finset_sum_complex Finset.univ fun j _ ↦ hint_inner j]
  have hsum_j :
      (∑ j : ZMod N, ∫ ω, ∑ k : ZMod N, M j k * (w ω k * star (w ω j)) ∂P) =
        (N_0 : ℂ) * M.trace := by
    calc (∑ j : ZMod N, ∫ ω, ∑ k : ZMod N, M j k * (w ω k * star (w ω j)) ∂P)
        = ∑ j : ZMod N, ∑ k : ZMod N, ∫ ω, M j k * (w ω k * star (w ω j)) ∂P := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact integral_finset_sum_complex Finset.univ fun k _ ↦ (hint k j).const_mul (M j k)
      _ = ∑ j : ZMod N, ∑ k : ZMod N, M j k * (if k = j then (N_0 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [MeasureTheory.integral_const_mul, hcov k j]
      _ = ∑ j : ZMod N, M j j * (N_0 : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk
              simp [hk]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
      _ = (N_0 : ℂ) * M.trace := by
            simp only [M, Matrix.trace, Matrix.diag, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum_j, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, channelEstMSE_def]

/-! ### Appendix A Spectral Lemmas -/

/-- **Circulant Gram Matrix Autocorrelation Identity** (`CPSC-RIS.tex`, Appendix A, eq. `(29)`):
`X_p^H X_p = \mathrm{cir}(d \mapsto \overline{\theta_{x_p}(d)})`. -/
theorem circulant_conjTranspose_mul_self_eq {N : ℕ} [NeZero N] (x_p : ZMod N → ℂ) :
    (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p =
      Matrix.circulant (fun d ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.circulant_apply,
    PaperLib.ZMod.periodicAutoCorr_eq_sum, star_sum, star_mul', star_star]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
  change star (x_p (k - i)) * x_p (k - j) = star (x_p (k - i)) * x_p (k - i + (i - j))
  have hidx : k - j = k - i + (i - j) := by abel
  rw [hidx]

private noncomputable def fourierUnitaryMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k)

private lemma fourierUnitaryMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (fourierUnitaryMatrix N)ᴴ * fourierUnitaryMatrix N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : ((Real.sqrt N : ℂ)⁻¹) * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  ext k₁ k₂
  simp only [fourierUnitaryMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_mul']
  have hstar : star ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ j : ZMod N,
      star ((Real.sqrt N : ℂ)⁻¹) * star (ZMod.stdAddChar (j * k₁)) *
          ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k₂)) =
        (N : ℂ)⁻¹ * ZMod.stdAddChar (j * (k₂ - k₁)) := by
    intro j
    have hnorm : ‖ZMod.stdAddChar (j * k₁)‖ = 1 :=
      (ZMod.stdAddChar (N := N)).norm_apply (j * k₁)
    have hne : ZMod.stdAddChar (j * k₁) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hmul_star : ZMod.stdAddChar (j * k₁) * star (ZMod.stdAddChar (j * k₁)) = 1 := by
      change ZMod.stdAddChar (j * k₁) * starRingEnd ℂ (ZMod.stdAddChar (j * k₁)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hchar : star (ZMod.stdAddChar (j * k₁)) = ZMod.stdAddChar (-(j * k₁)) := by
      apply mul_left_cancel₀ hne
      rw [hmul_star, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hstar, hchar]
    calc (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k₁)) *
            ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k₂))
        = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (ZMod.stdAddChar (-(j * k₁)) * ZMod.stdAddChar (j * k₂)) := by ring
      _ = (N : ℂ)⁻¹ * ZMod.stdAddChar (j * (k₂ - k₁)) := by
            rw [hsqrt, ← AddChar.map_add_eq_mul]
            congr 2
            ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hk : k₁ = k₂
  · subst hk
    simp [sub_self, AddChar.map_zero_eq_one, ZMod.card, inv_mul_cancel₀ hN]
  · have hdiff : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    have hsum : ∑ j : ZMod N, ZMod.stdAddChar (j * (k₂ - k₁)) = 0 := by
      have hcomm : (fun j : ZMod N ↦ ZMod.stdAddChar (j * (k₂ - k₁))) =
          fun j : ZMod N ↦ ZMod.stdAddChar ((k₂ - k₁) * j) := by
        ext j
        rw [mul_comm]
      rw [hcomm]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hdiff)
    simp [hsum, hk]

private lemma fourierUnitaryMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    fourierUnitaryMatrix N * (fourierUnitaryMatrix N)ᴴ = 1 := by
  have hleft := fourierUnitaryMatrix_conjTranspose_mul_self N
  have hdet : IsUnit (fourierUnitaryMatrix N).det := by
    have h1 : (fourierUnitaryMatrix N)ᴴ.det * (fourierUnitaryMatrix N).det = 1 := by
      rw [← Matrix.det_mul, hleft, Matrix.det_one]
    exact IsUnit.of_mul_eq_one_right _ h1
  have hinv : (fourierUnitaryMatrix N)⁻¹ = (fourierUnitaryMatrix N)ᴴ :=
    Matrix.inv_eq_left_inv hleft
  rw [← hinv, Matrix.mul_nonsing_inv _ hdet]

private lemma circulant_mul_fourierUnitaryMatrix {N : ℕ} [NeZero N] (v : ZMod N → ℂ) :
    Matrix.circulant v * fourierUnitaryMatrix N =
      fourierUnitaryMatrix N * Matrix.diagonal (𝓕 v) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.circulant_apply, fourierUnitaryMatrix, Matrix.of_apply,
    Matrix.diagonal_apply]
  have hsum :
      (∑ j : ZMod N, v (i - j) * ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k))) =
        ∑ t : ZMod N, v t * ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar ((i - t) * k)) := by
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
    simp [Equiv.subLeft_apply]
  have hrhs :
      (∑ j : ZMod N,
          ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (i * j)) * if j = k then 𝓕 v j else 0) =
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (i * k)) * 𝓕 v k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, hrhs, ZMod.dft_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hchar : ZMod.stdAddChar ((i - t) * k) =
      ZMod.stdAddChar (i * k) * ZMod.stdAddChar (-(t * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [smul_eq_mul, hchar]
  ring

private lemma circulant_eq_fourier_conj_diagonal {N : ℕ} [NeZero N] (v : ZMod N → ℂ) :
    Matrix.circulant v =
      fourierUnitaryMatrix N * Matrix.diagonal (𝓕 v) * (fourierUnitaryMatrix N)ᴴ := by
  calc Matrix.circulant v
      = Matrix.circulant v * 1 := (Matrix.mul_one _).symm
    _ = Matrix.circulant v * (fourierUnitaryMatrix N * (fourierUnitaryMatrix N)ᴴ) := by
          rw [fourierUnitaryMatrix_mul_conjTranspose]
    _ = (Matrix.circulant v * fourierUnitaryMatrix N) * (fourierUnitaryMatrix N)ᴴ := by
          rw [Matrix.mul_assoc]
    _ = fourierUnitaryMatrix N * Matrix.diagonal (𝓕 v) * (fourierUnitaryMatrix N)ᴴ := by
          rw [circulant_mul_fourierUnitaryMatrix]

/-- Every DFT coefficient of an invertible circulant pilot matrix `Matrix.circulant x_p` is
nonzero. -/
theorem dft_ne_zero_of_isUnit_circulant {N : ℕ} [NeZero N] {x_p : ZMod N → ℂ}
    (hx : IsUnit (Matrix.circulant x_p)) (k : ZMod N) : 𝓕 x_p k ≠ 0 := by
  intro hk0
  let v : ZMod N → ℂ := fun j ↦ ZMod.stdAddChar (j * k)
  have hv_mul : Matrix.circulant x_p *ᵥ v = 0 := by
    ext i
    simp only [v, Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.zero_apply]
    have hsum :
        (∑ j : ZMod N, x_p (i - j) * ZMod.stdAddChar (j * k)) =
          ZMod.stdAddChar (i * k) * 𝓕 x_p k := by
      rw [ZMod.dft_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
      simp only [Equiv.subLeft_apply, smul_eq_mul]
      have hchar : ZMod.stdAddChar (j * k) =
          ZMod.stdAddChar (i * k) * ZMod.stdAddChar (-((i - j) * k)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [hchar]
      ring
    rw [hsum, hk0, mul_zero]
  have hdet : IsUnit (Matrix.circulant x_p).det :=
    (Matrix.isUnit_iff_isUnit_det (Matrix.circulant x_p)).mp hx
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((Matrix.circulant x_p)⁻¹ * Matrix.circulant x_p) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (Matrix.circulant x_p)⁻¹ *ᵥ (Matrix.circulant x_p *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv_mul, Matrix.mulVec_zero]
  have hv0_at : v 0 = 0 := congrFun hv0 0
  simp [v, AddChar.map_zero_eq_one] at hv0_at

private lemma dft_star_periodicAutoCorr {N : ℕ} [NeZero N] (x_p : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (fun d ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d)) k = ((‖𝓕 x_p k‖ : ℝ) : ℂ) ^ 2 := by
  have hconj :
      𝓕 (fun d ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d)) k =
        star (𝓕 (PaperLib.ZMod.periodicAutoCorr x_p) (-k)) := by
    simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hnorm : ‖ZMod.stdAddChar (-(d * -k))‖ = 1 :=
      (ZMod.stdAddChar (N := N)).norm_apply _
    have hne : ZMod.stdAddChar (-(d * -k)) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hmul_star :
        ZMod.stdAddChar (-(d * -k)) * star (ZMod.stdAddChar (-(d * -k))) = 1 := by
      change ZMod.stdAddChar (-(d * -k)) * starRingEnd ℂ (ZMod.stdAddChar (-(d * -k))) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hchar : star (ZMod.stdAddChar (-(d * -k))) = ZMod.stdAddChar (-(d * k)) := by
      apply mul_left_cancel₀ hne
      rw [hmul_star, ← AddChar.map_add_eq_mul]
      have harg : -(d * -k) + -(d * k) = 0 := by ring
      rw [harg, AddChar.map_zero_eq_one]
    rw [hchar, mul_comm]
  rw [hconj, PaperLib.ZMod.dft_periodicAutoCorr, neg_neg]
  change starRingEnd ℂ (((‖𝓕 x_p k‖ : ℝ) : ℂ) ^ 2) = ((‖𝓕 x_p k‖ : ℝ) : ℂ) ^ 2
  rw [map_pow, Complex.conj_ofReal]

/-- **Spectral Trace Formula for the Circulant Gram Inverse** (`CPSC-RIS.tex`, Appendix A,
eq. `(32)`): when `X_p = Matrix.circulant x_p` is invertible,
`\mathrm{Re}\,\mathrm{Tr}\{(X_p^H X_p)⁻¹\} = \sum_k \|(\mathcal{F} x_p)(k)\|^{-2}`. -/
theorem trace_inv_circulant_gram_eq_sum_inv_norm_dft_sq {N : ℕ} [NeZero N]
    {x_p : ZMod N → ℂ} (hx : IsUnit (Matrix.circulant x_p)) :
    (((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹).trace.re =
      ∑ k : ZMod N, (‖𝓕 x_p k‖ ^ 2)⁻¹ := by
  let U := fourierUnitaryMatrix N
  let d : ZMod N → ℂ := fun k ↦ ((‖𝓕 x_p k‖ : ℝ) : ℂ) ^ 2
  let dinv : ZMod N → ℂ := fun k ↦ (d k)⁻¹
  have hd_ne : ∀ k : ZMod N, d k ≠ 0 := by
    intro k
    dsimp only [d]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (dft_ne_zero_of_isUnit_circulant hx k)))
  have hgram : (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p = U * Matrix.diagonal d * Uᴴ := by
    rw [circulant_conjTranspose_mul_self_eq, circulant_eq_fourier_conj_diagonal]
    have hfun : 𝓕 (fun d' ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d')) = d :=
      funext (dft_star_periodicAutoCorr x_p)
    rw [hfun]
  have hinv_gram :
      ((Matrix.circulant x_p)ᴴ * Matrix.circulant x_p)⁻¹ = U * Matrix.diagonal dinv * Uᴴ := by
    rw [hgram]
    refine Matrix.inv_eq_left_inv ?_
    calc (U * Matrix.diagonal dinv * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
        = U * Matrix.diagonal dinv * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᴴ := by
            rw [fourierUnitaryMatrix_conjTranspose_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            have hdiag : Matrix.diagonal dinv * Matrix.diagonal d = 1 := by
              ext i j
              simp only [Matrix.diagonal_mul_diagonal, dinv, Matrix.diagonal_apply,
                Matrix.one_apply]
              split_ifs with hij
              · subst hij
                exact inv_mul_cancel₀ (hd_ne i)
              · rfl
            rw [hdiag]
      _ = 1 := by
            rw [Matrix.mul_one, fourierUnitaryMatrix_mul_conjTranspose]
  rw [hinv_gram, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    fourierUnitaryMatrix_conjTranspose_mul_self, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, dinv, d, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- **Total Spectral Power of Unit-Energy Pilot** (`CPSC-RIS.tex`, Appendix A, eq. `(31)`):
if `\sum_n \|x_p(n)\|^2 = N`, then `\sum_k \|(\mathcal{F} x_p)(k)\|^2 = N^2`. -/
theorem sum_norm_dft_sq_eq_sq_of_energy {N : ℕ} [NeZero N] {x_p : ZMod N → ℂ}
    (henergy : ∑ n : ZMod N, ‖x_p n‖ ^ 2 = (N : ℝ)) :
    ∑ k : ZMod N, ‖𝓕 x_p k‖ ^ 2 = (N : ℝ) ^ 2 := by
  rw [ZMod.sum_norm_dft_sq_eq, henergy, sq]

/-! ### Proposition 1: MSE Lower Bound and Optimal Pilot Characterization -/

/-- **Proposition 1** (`CPSC-RIS.tex`, Section II-B-1, `L156-L158`, and Appendix A):
for any unit-power pilot sequence (`\sum_n \|x_p(n)\|^2 = N`) with invertible circulant matrix
`X_p = Matrix.circulant x_p` and noise variance `N_0 > 0`, the channel estimation MSE satisfies
`\epsilon \ge N_0`, with equality `\epsilon = N_0` if and only if `X_p^H X_p = N I`. -/
theorem proposition_1_min_mse_iff {N : ℕ} [NeZero N] {x_p : ZMod N → ℂ} {N_0 : ℝ}
    (henergy : ∑ n : ZMod N, ‖x_p n‖ ^ 2 = (N : ℝ))
    (hx : IsUnit (Matrix.circulant x_p)) (hN0 : 0 < N_0) :
    N_0 ≤ channelEstMSE N_0 x_p ∧
      (channelEstMSE N_0 x_p = N_0 ↔
        (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p = (N : ℂ) • 1) := by
  let d : ZMod N → ℝ := fun k ↦ ‖𝓕 x_p k‖ ^ 2
  have hd_pos : ∀ k : ZMod N, 0 < d k := fun k ↦
    sq_pos_of_pos (norm_pos_iff.mpr (dft_ne_zero_of_isUnit_circulant hx k))
  have hd_sum : ∑ k : ZMod N, d k = (N : ℝ) ^ 2 := sum_norm_dft_sq_eq_sq_of_energy henergy
  have hmse : channelEstMSE N_0 x_p = N_0 * ∑ k : ZMod N, (d k)⁻¹ := by
    rw [channelEstMSE_def, trace_inv_circulant_gram_eq_sum_inv_norm_dft_sq hx]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hquad :
      (N : ℝ) ^ 2 * ((∑ k : ZMod N, (d k)⁻¹) - 1) =
        ∑ k : ZMod N, (d k - (N : ℝ)) ^ 2 / d k := by
    have hterm : ∀ k : ZMod N,
        (d k - (N : ℝ)) ^ 2 / d k = d k - 2 * (N : ℝ) + (N : ℝ) ^ 2 * (d k)⁻¹ := by
      intro k
      have hk : d k ≠ 0 := (hd_pos k).ne'
      field_simp [hk]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, hd_sum]
    ring
  have hquad_nonneg : 0 ≤ ∑ k : ZMod N, (d k - (N : ℝ)) ^ 2 / d k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hd_pos k).le
  have hinv_ge_one : 1 ≤ ∑ k : ZMod N, (d k)⁻¹ := by
    have hdiff_nonneg : 0 ≤ (∑ k : ZMod N, (d k)⁻¹) - 1 :=
      nonneg_of_mul_nonneg_right (hquad ▸ hquad_nonneg) hN_sq_pos
    linarith
  refine ⟨?_, ?_⟩
  · rw [hmse]
    nlinarith
  · rw [hmse]
    constructor
    · intro heq
      have hinv_one : ∑ k : ZMod N, (d k)⁻¹ = 1 := by
        have : N_0 * ((∑ k : ZMod N, (d k)⁻¹) - 1) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hN0.ne'
        linarith
      have hsum_zero : ∑ k : ZMod N, (d k - (N : ℝ)) ^ 2 / d k = 0 := by
        rw [← hquad, hinv_one, sub_self, mul_zero]
      have hd_eq_N : ∀ k : ZMod N, d k = (N : ℝ) := by
        intro k
        have hterm0 : (d k - (N : ℝ)) ^ 2 / d k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            div_nonneg (sq_nonneg _) (hd_pos j).le).mp hsum_zero k (Finset.mem_univ k)
        have hsq0 : (d k - (N : ℝ)) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hterm0).resolve_right (hd_pos k).ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      let U := fourierUnitaryMatrix N
      have hgram :
          (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p =
            U * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Uᴴ := by
        rw [circulant_conjTranspose_mul_self_eq, circulant_eq_fourier_conj_diagonal]
        have hfun :
            𝓕 (fun d' ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d')) = fun k ↦ (d k : ℂ) := by
          ext k
          rw [dft_star_periodicAutoCorr]
          simp [d]
        rw [hfun]
      have hdiag_N : Matrix.diagonal (fun k : ZMod N ↦ (d k : ℂ)) = (N : ℂ) • 1 := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs with hij
        · subst hij
          rw [hd_eq_N i, Complex.ofReal_natCast, mul_one]
        · simp
      rw [hgram, hdiag_N, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        fourierUnitaryMatrix_mul_conjTranspose]
    · intro hgram
      let U := fourierUnitaryMatrix N
      have hgram_diag :
          (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p =
            U * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Uᴴ := by
        rw [circulant_conjTranspose_mul_self_eq, circulant_eq_fourier_conj_diagonal]
        have hfun :
            𝓕 (fun d' ↦ star (PaperLib.ZMod.periodicAutoCorr x_p d')) = fun k ↦ (d k : ℂ) := by
          ext k
          rw [dft_star_periodicAutoCorr]
          simp [d]
        rw [hfun]
      have hdiag_eq : Matrix.diagonal (fun k : ZMod N ↦ (d k : ℂ)) = (N : ℂ) • 1 := by
        calc Matrix.diagonal (fun k : ZMod N ↦ (d k : ℂ))
            = 1 * Matrix.diagonal (fun k ↦ (d k : ℂ)) * 1 := by
                rw [Matrix.one_mul, Matrix.mul_one]
          _ = (Uᴴ * U) * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (Uᴴ * U) := by
                rw [fourierUnitaryMatrix_conjTranspose_mul_self]
          _ = Uᴴ * (U * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Uᴴ) * U := by
                simp only [Matrix.mul_assoc]
          _ = Uᴴ * ((N : ℂ) • 1) * U := by rw [← hgram_diag, hgram]
          _ = (N : ℂ) • (Uᴴ * 1 * U) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = (N : ℂ) • 1 := by
                rw [Matrix.mul_one, fourierUnitaryMatrix_conjTranspose_mul_self]
      have hd_eq_N : ∀ k : ZMod N, d k = (N : ℝ) := by
        intro k
        have hk := congrFun (congrFun hdiag_eq k) k
        simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_one] at hk
        exact_mod_cast hk
      have hinv_one : ∑ k : ZMod N, (d k)⁻¹ = 1 := by
        simp_rw [hd_eq_N]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          mul_inv_cancel₀ hN_pos.ne']
      rw [hinv_one, mul_one]

/-! ### Even-Length Zadoff–Chu Pilot Optimality -/

/-- Even-length Zadoff–Chu pilot sequence `x_p(k) = \exp(j \varpi \pi k^2 / N)` (`CPSC-RIS.tex`,
Section II-B-1, `L165`), realized via `ZMod.zadoffChu N (-ϖ) 0`. -/
noncomputable def zadoffChuPilot (N : ℕ) [NeZero N] (ϖ : ℤ) : ZMod N → ℂ :=
  PaperLib.ZMod.zadoffChu N (-ϖ) 0

theorem zadoffChuPilot_def (N : ℕ) [NeZero N] (ϖ : ℤ) :
    zadoffChuPilot N ϖ = PaperLib.ZMod.zadoffChu N (-ϖ) 0 := by rfl

/-- Explicit exponential evaluation of `zadoffChuPilot` for even pilot length `N`:
`zadoffChuPilot N ϖ k = \exp(\pi i \varpi k^2 / N)` (`CPSC-RIS.tex`, `L165`). -/
theorem zadoffChuPilot_apply {N : ℕ} [NeZero N] (hN : Even N) (ϖ : ℤ) (k : ZMod N) :
    zadoffChuPilot N ϖ k =
      Complex.exp (Real.pi * Complex.I * (ϖ : ℂ) * ((k.val : ℂ) ^ 2) / (N : ℂ)) := by
  rw [zadoffChuPilot_def, PaperLib.ZMod.zadoffChu_def]
  dsimp only
  rw [PaperLib.ZMod.twiddleHalf_eq_exp, Nat.even_iff.mp hN]
  congr 1
  push_cast
  ring

/-- **Even-Length Zadoff–Chu Pilot Optimality** (`CPSC-RIS.tex`, Section II-B-1, `L165`):
for even `N` and `Int.gcd ϖ N = 1`, the circulant pilot matrix `X_p = Matrix.circulant x_p` is
invertible, satisfies `X_p^H X_p = N I`, and achieves the minimum channel estimation MSE
`\epsilon = N_0`. -/
theorem zadoffChu_even_minimizes_mse {N : ℕ} [NeZero N] (hN : Even N) {ϖ : ℤ}
    (hϖ : Int.gcd ϖ N = 1) {N_0 : ℝ} (hN0 : 0 < N_0) :
    IsUnit (Matrix.circulant (zadoffChuPilot N ϖ)) ∧
      (Matrix.circulant (zadoffChuPilot N ϖ))ᴴ * Matrix.circulant (zadoffChuPilot N ϖ) =
        (N : ℂ) • 1 ∧
      channelEstMSE N_0 (zadoffChuPilot N ϖ) = N_0 := by
  have hgcd_neg : Int.gcd (-ϖ) N = 1 := by
    simpa [Int.gcd] using hϖ
  have hcazac : PaperLib.ZMod.IsCazac (zadoffChuPilot N ϖ) := by
    rw [zadoffChuPilot_def]
    exact PaperLib.ZMod.isCazac_zadoffChu hgcd_neg 0
  have hgram :
      (Matrix.circulant (zadoffChuPilot N ϖ))ᴴ * Matrix.circulant (zadoffChuPilot N ϖ) =
        (N : ℂ) • 1 := by
    rw [circulant_conjTranspose_mul_self_eq]
    have hvec :
        (fun d : ZMod N ↦ star (PaperLib.ZMod.periodicAutoCorr (zadoffChuPilot N ϖ) d)) =
        Pi.single 0 (N : ℂ) := by
      ext d
      rw [hcazac.periodicAutoCorr_eq d]
      by_cases hd : d = 0
      · subst hd
        simp
      · simp [hd]
    rw [hvec, Matrix.circulant_single, Matrix.scalar_apply]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hunit : IsUnit (Matrix.circulant (zadoffChuPilot N ϖ)) := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    let X := Matrix.circulant (zadoffChuPilot N ϖ)
    have hcomm : X * Xᴴ = Xᴴ * X := by
      rw [Matrix.conjTranspose_circulant]
      exact Matrix.circulant_mul_comm _ _
    refine ⟨⟨X, (N : ℂ)⁻¹ • Xᴴ, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, hcomm, hgram, smul_smul, inv_mul_cancel₀ hN, one_smul]
    · rw [Matrix.smul_mul, hgram, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have henergy : ∑ k : ZMod N, ‖zadoffChuPilot N ϖ k‖ ^ 2 = (N : ℝ) := by
    have h1 : ∀ k : ZMod N, ‖zadoffChuPilot N ϖ k‖ ^ 2 = 1 := by
      intro k
      rw [zadoffChuPilot_apply hN ϖ k, Complex.norm_exp]
      have hre :
          (Real.pi * Complex.I * (ϖ : ℂ) * ((k.val : ℂ) ^ 2) / (N : ℂ)).re = 0 := by
        have : Real.pi * Complex.I * (ϖ : ℂ) * ((k.val : ℂ) ^ 2) / (N : ℂ) =
            ((Real.pi * (ϖ : ℝ) * ((k.val : ℝ) ^ 2) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero, one_pow]
    simp [h1]
  have hmse : channelEstMSE N_0 (zadoffChuPilot N ϖ) = N_0 :=
    (proposition_1_min_mse_iff henergy hunit hN0).2.mpr hgram
  exact ⟨hunit, hgram, hmse⟩

section
open scoped ComplexOrder

private lemma posSemidef_smul_one_ce {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc)

/-- **Expected Channel Estimation MSE for Proper Complex Gaussian Noise**
(`CPSC-RIS.tex`, Section II-B-1, ):
when `w ~ CN(0, N_0 I)` (`0 ≤ N_0`), `E[‖g_e‖²] = channelEstMSE N_0 x_p`. -/
theorem expected_norm_sq_channelEstError_properComplexGaussian
    {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {N_0 : ℝ} (hN0 : 0 ≤ N_0) {x_p : ZMod N → ℂ} (hx : IsUnit (Matrix.circulant x_p))
    {w : Ω → ZMod N → ℂ}
    (hw : ProbabilityTheory.HasLaw w
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P) :
    ∫ ω, (∑ i : ZMod N, ‖channelEstError x_p (w ω) i‖ ^ 2) ∂P = channelEstMSE N_0 x_p := by
  have hC := posSemidef_smul_one_ce (ι := ZMod N) hN0
  have hint : ∀ i j : ZMod N, MeasureTheory.Integrable (fun ω ↦ w ω i * star (w ω j)) P := by
    intro i j
    have hi := TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : ZMod N → ℂ) ((N_0 : ℂ) • 1) i j
    simpa [Function.comp_def, Pi.zero_apply, sub_zero] using hw.integrable_comp hi
  have hcov : ∀ i j : ZMod N,
      ∫ ω, w ω i * star (w ω j) ∂P = if i = j then (N_0 : ℂ) else 0 := by
    intro i j
    have hval := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : ZMod N → ℂ) hC i j
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun z : ZMod N → ℂ ↦ z i * star (z j))
        (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) := by fun_prop
    have hcomp : (∫ ω, w ω i * star (w ω j) ∂P) =
        ∫ z : ZMod N → ℂ, z i * star (z j) ∂
          TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1) :=
      hw.integral_comp hmeas
    simp only [Pi.zero_apply, sub_zero] at hval
    rw [hcomp, hval]
    simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  exact expected_norm_sq_channelEstError P hx hint hcov

/-- **Complex Gaussian Distribution of LS Channel Estimation Error**
(`CPSC-RIS.tex`, Section II-B-1, `L149` and `L165`):
when `w ~ CN(0, N_0 I)` (`0 ≤ N_0`) and the pilot matrix satisfies `X_p^H X_p = N I`,
the estimation error `g_e = X_p⁻¹ w` has law `CN(0, (N_0 / N) I)`. -/
theorem channelEstError_hasLaw_properComplexGaussian
    {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {N_0 : ℝ} (hN0 : 0 ≤ N_0) {x_p : ZMod N → ℂ} (hx : IsUnit (Matrix.circulant x_p))
    (hgram : (Matrix.circulant x_p)ᴴ * Matrix.circulant x_p = (N : ℂ) • 1)
    {w : Ω → ZMod N → ℂ}
    (hw : ProbabilityTheory.HasLaw w
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((N_0 : ℂ) • 1)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ channelEstError x_p (w ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((N_0 / (N : ℝ) : ℝ) : ℂ) • 1)) P := by
  have hC := posSemidef_smul_one_ce (ι := ZMod N) hN0
  have haff := hw.affine_properComplexGaussianMeasure hC (Matrix.circulant x_p)⁻¹ 0
  have hmean : (Matrix.circulant x_p)⁻¹ *ᵥ (0 : ZMod N → ℂ) + 0 = 0 := by simp
  have hcov :
      (Matrix.circulant x_p)⁻¹ * ((N_0 : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)) *
          ((Matrix.circulant x_p)⁻¹)ᴴ = (((N_0 / (N : ℝ) : ℝ) : ℂ) • 1) := by
    let X := Matrix.circulant x_p
    have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hx
    have hcommX : Xᴴ * X = X * Xᴴ := by
      rw [Matrix.conjTranspose_circulant]; exact Matrix.circulant_mul_comm _ _
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hscaled : (N : ℂ) • (X⁻¹ * X⁻¹ᴴ) = 1 := by
      calc (N : ℂ) • (X⁻¹ * X⁻¹ᴴ)
          = X⁻¹ * ((N : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)) * X⁻¹ᴴ := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = X⁻¹ * (X * Xᴴ) * X⁻¹ᴴ := by rw [← hcommX, ← hgram]
        _ = (X⁻¹ * X) * (Xᴴ * X⁻¹ᴴ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul X hdet, ← Matrix.conjTranspose_mul,
              Matrix.nonsing_inv_mul X hdet, Matrix.conjTranspose_one, Matrix.mul_one]
    have hinv_gram : X⁻¹ * X⁻¹ᴴ = (N : ℂ)⁻¹ • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
      calc X⁻¹ * X⁻¹ᴴ = (N : ℂ)⁻¹ • ((N : ℂ) • (X⁻¹ * X⁻¹ᴴ)) := by
              rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
        _ = (N : ℂ)⁻¹ • 1 := by rw [hscaled]
    calc X⁻¹ * ((N_0 : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ)) * X⁻¹ᴴ
        = (N_0 : ℂ) • (X⁻¹ * X⁻¹ᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (N_0 : ℂ) • ((N : ℂ)⁻¹ • (1 : Matrix (ZMod N) (ZMod N) ℂ)) := by rw [hinv_gram]
      _ = (((N_0 / (N : ℝ) : ℝ) : ℂ) • 1) := by
          rw [smul_smul, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  rw [hmean, hcov] at haff
  simpa [channelEstError_def] using haff

end

end Papers.arxiv_2201_02053

end
