module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.ScalarQuantizer
public import Papers.arxiv_2207_10591.RateDistortion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy-Coded Dithered Scalar Quantization (ECSQ) Feedback and Optimal QSE

This module formalizes Section 4.1 and Appendix B, Remark 1 of `arXiv:2207.10591v1`, proving
under standard Lean axioms that
one-shot entropy-coded dithered scalar quantization (ECSQ) of the Karhunen–Loève transform of the
linear MMSE channel estimate achieves the optimal rate-distortion quality scaling exponent
`ecsqQSE = rdQSE`:

* **Unitary Karhunen–Loève transform**: `ecsqUnitary`, `ecsqKLTransform`,
  `ecsqKLInverse`, `ecsqKLInverse_ecsqKLTransform`, `ecsqKLInverse_norm_sq_sub`, and
  `law_ecsqKLTransform`.
* **Active reverse water-filling coordinates, Ziv dither MSE, and ECSQ rate**:
  `ecsqActiveCoords`, `ecsqStepSize`, `ecsqQuantizedEstimate`, `ecsqExpectedQuantError_eq`,
  `ecsqTotalEntropyBits`, `ecsqTotalEntropyBits_le` (`\label{eq:ECSQ_RD}`
  exact excess-rate bound `Real.logb 2 (2 * π * e / 6)` per active mode),
  `ecsq_excess_const_gt_1508`, and `ecsqTotalEntropyBits_le_smallDist` (`1.508` bits per dimension
  in the small-distortion regime).
* **ECSQ distortion-rate curve and optimal QSE**: `ecsqDistortion`, `ecsqQSE`, `ecsqQSE_eq_rdQSE`,
  `ecsq_feasible_at_budget`, `ecsqDistortion_scaling_of_posDef`,
  `ecsqDistortion_scaling_of_lt`, `prop_ecsq_alpha`, and `prop_ecsq_alpha_ofdm`.

## Source correspondence

Formalizes Section 4.1 (`\label{sec:practical_feedback}`, equations
`\label{eq:KL_exp}`–`\label{eq:ECSQ_RD}` and Proposition `\label{prop:ecsq_alpha}`) and Appendix B,
Remark 1 in
`main-one-col.tex` (`arXiv:2207.10591v1`).

## Formalization Notes

See `README.md#formalization-notes` for verified discrepancies in `arXiv:2207.10591v1`:
1. Spurious `- μ μᴴ` term in Appendix B equation (38) (`\label{eq:Sigmau}`, line 871) for centered
   `u = U_hatᴴ (h_hat - μ)`.
2. Excess-rate constant `1.508` vs `log₂(2πe / 6) ≈ 1.50923` (`ecsq_excess_const_gt_1508`) as
   `ξ ↑ λ_min` in Section 4.1 (line 435) and Remark 1
   (`\label{eq:R_formula_ECSQ}`, line 903), and `R_h^r(D) ≤ R_ul` vs `R_ECSQ(D) ≤ R_ul` in
   equation (14) (`\label{eq:ECSQ_RD}`, line 438).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Karhunen–Loève transform of the linear MMSE channel estimate -/

private lemma sum_eigenvalues_eq_trace_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    ∑ i : Fin n, hA.isHermitian.eigenvalues i = A.trace.re := by
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_left : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    hA.isHermitian.spectral_theorem
  have htr : A.trace = (Matrix.diagonal fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)).trace := by
    calc
      A.trace
          = (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ).trace :=
            congrArg Matrix.trace hspec
      _ = (Uᴴ * (U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ Uᴴ
      _ = ((Uᴴ * U) * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)).trace := by
            rw [hU_left, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

private lemma logb_two_ecsq_const_nonneg :
    0 ≤ Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
  refine Real.logb_nonneg one_lt_two ?_
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  nlinarith

private lemma sum_subtype_pos_eq_sum {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i : { j : Fin n // 0 < f j }, f i.1) = ∑ i : Fin n, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < f i)
    (fun i ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · exact (le_antisymm (not_lt.mp hi) (hf i)).symm

/-- Unitary eigenvector matrix diagonalizing the linear MMSE covariance
`mmseCovariance SigmaH Xtr` when `SigmaH.PosSemidef`. -/
@[expose]
def ecsqUnitary {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvectorUnitary :
    Matrix (Fin n) (Fin n) ℂ)

/-- Centered Karhunen–Loève transform `u = U_hatᴴ *ᵥ (h_hat - μ)`. -/
@[expose]
def ecsqKLTransform {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (h_hat : Fin n → ℂ) :
    Fin n → ℂ :=
  (ecsqUnitary hSigma Xtr)ᴴ *ᵥ (h_hat - μ)

/-- Inverse Karhunen–Loève reconstruction `h_hat_q = μ + U_hat *ᵥ u_q`. -/
@[expose]
def ecsqKLInverse {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (u_q : Fin n → ℂ) :
    Fin n → ℂ :=
  μ + ecsqUnitary hSigma Xtr *ᵥ u_q

/-- Exact inversion `ecsqKLInverse μ hSigma Xtr (ecsqKLTransform μ hSigma Xtr h_hat) = h_hat`. -/
@[simp]
theorem ecsqKLInverse_ecsqKLTransform {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (h_hat : Fin n → ℂ) :
    ecsqKLInverse μ hSigma Xtr (ecsqKLTransform μ hSigma Xtr h_hat) = h_hat := by
  have hU_right : ecsqUnitary hSigma Xtr * (ecsqUnitary hSigma Xtr)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvectorUnitary.property
  rw [ecsqKLInverse, ecsqKLTransform, Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec,
    add_sub_cancel]

/-- Unitary isometry of `ecsqKLInverse`: the Euclidean reconstruction error in channel coordinates
equals the Euclidean quantization error in Karhunen–Loève coordinates. -/
theorem ecsqKLInverse_norm_sq_sub {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (h_hat u_q : Fin n → ℂ) :
    ∑ i : Fin n, ‖h_hat i - ecsqKLInverse μ hSigma Xtr u_q i‖ ^ 2 =
      ∑ i : Fin n, ‖ecsqKLTransform μ hSigma Xtr h_hat i - u_q i‖ ^ 2 := by
  let U := ecsqUnitary hSigma Xtr
  have hU_left : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvectorUnitary.property
  let d : Fin n → ℂ := ecsqKLTransform μ hSigma Xtr h_hat - u_q
  have hdiff : h_hat - ecsqKLInverse μ hSigma Xtr u_q = U *ᵥ d := by
    have hinv := ecsqKLInverse_ecsqKLTransform μ hSigma Xtr h_hat
    conv_lhs => enter [1]; rw [← hinv]
    simp only [ecsqKLInverse, U, d, Matrix.mulVec_sub]
    abel
  have hdot : (star (U *ᵥ d) ⬝ᵥ (U *ᵥ d)).re = (star d ⬝ᵥ d).re := by
    congr 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_left,
      Matrix.vecMul_one]
  have hnorm_lhs :
      ∑ i : Fin n, ‖h_hat i - ecsqKLInverse μ hSigma Xtr u_q i‖ ^ 2 =
        (star (U *ᵥ d) ⬝ᵥ (U *ᵥ d)).re := by
    have h1 : ∀ i, h_hat i - ecsqKLInverse μ hSigma Xtr u_q i = (U *ᵥ d) i :=
      fun i ↦ congrFun hdiff i
    simp_rw [h1]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_rhs : ∑ i : Fin n, ‖d i‖ ^ 2 = (star d ⬝ᵥ d).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hnorm_lhs.trans (hdot.trans hnorm_rhs.symm)

/-- Under `h_hat ~ CN(μ, mmseCovariance SigmaH Xtr)`, the Karhunen–Loève vector `u` has diagonal
proper complex Gaussian law `CN(0, diagonal eigenvalues)` (note: zero mean without the spurious
`- μ μᴴ` term of Appendix B equation `(871)`). -/
theorem law_ecsqKLTransform {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    let hChat := mmseCovariance_posSemidef hSigma Xtr
    (TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr)).map
        (ecsqKLTransform μ hSigma Xtr) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (Matrix.diagonal fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ)) := by
  intro hChat
  let U := ecsqUnitary hSigma Xtr
  have hU_left : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hChat.isHermitian.eigenvectorUnitary.property
  have hspec : mmseCovariance SigmaH Xtr =
      U * Matrix.diagonal (fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    hChat.isHermitian.spectral_theorem
  have hfn : ecsqKLTransform μ hSigma Xtr = fun h_hat ↦ Uᴴ *ᵥ h_hat + (- (Uᴴ *ᵥ μ)) := by
    funext h_hat
    change Uᴴ *ᵥ (h_hat - μ) = Uᴴ *ᵥ h_hat + -(Uᴴ *ᵥ μ)
    rw [Matrix.mulVec_sub, sub_eq_add_neg]
  have hmean : Uᴴ *ᵥ μ + (-(Uᴴ *ᵥ μ)) = 0 := add_neg_cancel _
  have hcov : Uᴴ * mmseCovariance SigmaH Xtr * (Uᴴ)ᴴ =
      Matrix.diagonal fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      Uᴴ * mmseCovariance SigmaH Xtr * U
          = Uᴴ * (U * Matrix.diagonal (fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
              U := by
            conv_lhs => enter [1, 2]; rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ)) *
            (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ) := by
            rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  rw [hfn, TauCeti.Probability.map_affine_properComplexGaussianMeasure μ hChat Uᴴ (-(Uᴴ *ᵥ μ)),
    hmean, hcov]

/-! ### 2. Active reverse water-filling coordinates, Ziv dither MSE, and ECSQ entropy rate -/

/-- Active eigenmodes `i : Fin n` above the reverse water-filling level
`ξ = reverseWaterfillLevel lam_hat Dq`. -/
@[expose]
def ecsqActiveCoords {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (Dq : ℝ) : Finset (Fin n) :=
  let lam_hat := (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
  let ξ := InformationTheory.reverseWaterfillLevel lam_hat Dq
  Finset.univ.filter fun i ↦ ξ < lam_hat i

/-- Uniform scalar quantizer step size `Δ = √(6 ξ)` matching Ziv dither MSE `Δ² / 6 = ξ` per
active complex coordinate. -/
@[expose]
def ecsqStepSize {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (Dq : ℝ) : ℝ :=
  Real.sqrt (6 * InformationTheory.reverseWaterfillLevel
    (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues Dq)

/-- Subtractively dithered Karhunen–Loève reconstruction vector `u_q`:
quantizes active coordinates with `complexScalarQuantizer Δ (u_l + (1 + I) z) - (1 + I) z` and sets
inactive coordinates (`lam_hat l ≤ ξ`) to `0`. -/
@[expose]
def ecsqKLQuantized {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (Dq : ℝ) (u : Fin n → ℂ) (z : ℝ) : Fin n → ℂ :=
  let S := ecsqActiveCoords hSigma Xtr Dq
  let Δ := ecsqStepSize hSigma Xtr Dq
  fun l ↦
    if l ∈ S then
      InformationTheory.complexScalarQuantizer Δ (u l + (1 + Complex.I) * (z : ℂ)) -
        (1 + Complex.I) * (z : ℂ)
    else 0

/-- Full ECSQ channel reconstruction `h_hat_q = μ + U_hat *ᵥ ecsqKLQuantized ...`. -/
@[expose]
def ecsqQuantizedEstimate {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (Dq : ℝ)
    (h_hat : Fin n → ℂ) (z : ℝ) : Fin n → ℂ :=
  ecsqKLInverse μ hSigma Xtr (ecsqKLQuantized hSigma Xtr Dq (ecsqKLTransform μ hSigma Xtr h_hat) z)

/-- **Ziv's Dithered Quantization Distortion Identity**: for
`0 < Dq < Chat.trace.re`, under `u ~ CN(0, diagonal lam_hat)` and independent uniform dither
`z ~ zivDitherMeasure Δ`, the expected squared quantization error equals `Dq`. -/
theorem ecsqExpectedQuantError_eq {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) {Dq : ℝ}
    (hDq : 0 < Dq) (hDq_lt : Dq < (mmseCovariance SigmaH Xtr).trace.re) :
    let hChat := mmseCovariance_posSemidef hSigma Xtr
    let lam_hat := hChat.isHermitian.eigenvalues
    let P_u := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
      (Matrix.diagonal fun i ↦ (lam_hat i : ℂ))
    let Δ := ecsqStepSize hSigma Xtr Dq
    ∫ q : (Fin n → ℂ) × ℝ,
        ∑ l : Fin n, ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2
        ∂(P_u.prod (InformationTheory.zivDitherMeasure Δ)) = Dq := by
  intro hChat lam_hat P_u Δ
  have hlam_nn : ∀ i, 0 ≤ lam_hat i := hChat.eigenvalues_nonneg
  have hsum_lam : ∑ i : Fin n, lam_hat i = (mmseCovariance SigmaH Xtr).trace.re :=
    sum_eigenvalues_eq_trace_re hChat
  have hDq_lt_sum : Dq < ∑ i : Fin n, lam_hat i := hsum_lam ▸ hDq_lt
  let ιPos := { i : Fin n // 0 < lam_hat i }
  have hne_pos : Nonempty ιPos := by
    by_contra hempty
    have h0 : ∀ i, lam_hat i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam_nn i)
    simp [h0] at hDq_lt_sum; linarith
  have hsum_pos : (∑ i : ιPos, lam_hat i.1) = ∑ i : Fin n, lam_hat i :=
    sum_subtype_pos_eq_sum hlam_nn
  let ξ := InformationTheory.reverseWaterfillLevel lam_hat Dq
  have hξ_eq_pos : ξ = InformationTheory.reverseWaterfillLevel (fun i : ιPos ↦ lam_hat i.1) Dq :=
    (InformationTheory.reverseWaterfillLevel_subtype_pos hlam_nn Dq).symm
  have hξ_pos : 0 < ξ := by
    rw [hξ_eq_pos]
    exact InformationTheory.reverseWaterfillLevel_pos (fun i : ιPos ↦ i.2) hDq
      (hsum_pos ▸ hDq_lt_sum)
  have hdist_ξ : InformationTheory.reverseWaterfillDist lam_hat ξ = Dq := by
    rw [← InformationTheory.reverseWaterfillDist_subtype_pos hlam_nn hξ_pos.le, hξ_eq_pos]
    exact InformationTheory.reverseWaterfillDist_reverseWaterfillLevel
      (fun i : ιPos ↦ i.2) hDq.le (hsum_pos ▸ hDq_lt_sum)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (mul_pos (by norm_num) hξ_pos)
  have hΔ_sq : Δ ^ 2 = 6 * ξ := Real.sq_sqrt (mul_nonneg (by norm_num) hξ_pos.le)
  have : IsProbabilityMeasure (InformationTheory.zivDitherMeasure Δ) :=
    InformationTheory.isProbabilityMeasure_zivDitherMeasure hΔ_pos
  let S := ecsqActiveCoords hSigma Xtr Dq
  have hsplit_sum : ∀ q : (Fin n → ℂ) × ℝ,
      (∑ l : Fin n, ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2) =
        (∑ l ∈ S, ‖InformationTheory.complexScalarQuantizer Δ
          (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) - (1 + Complex.I) * (q.2 : ℂ) - q.1 l‖ ^ 2) +
        (∑ l ∈ Sᶜ, ‖q.1 l‖ ^ 2) := fun q ↦ by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [ecsqKLQuantized, S, hl, ↓reduceIte]
      rw [← norm_neg]
      congr 2; ring
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hnot : l ∉ S := Finset.mem_compl.mp hl
      simp [ecsqKLQuantized, S, hnot]
  simp_rw [hsplit_sum]
  have hint_act : Integrable (fun q : (Fin n → ℂ) × ℝ ↦
      ∑ l ∈ S, ‖InformationTheory.complexScalarQuantizer Δ
        (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) - (1 + Complex.I) * (q.2 : ℂ) - q.1 l‖ ^ 2)
      (P_u.prod (InformationTheory.zivDitherMeasure Δ)) := by
    refine Integrable.of_bound ?_ ((S.card : ℝ) * (Δ ^ 2 / 2)) (ae_of_all _ fun q ↦ ?_)
    · refine (Finset.measurable_sum S fun l _ ↦ ?_).aestronglyMeasurable
      have h1 : Measurable fun q : (Fin n → ℂ) × ℝ ↦ q.1 l :=
        (measurable_pi_apply l).comp measurable_fst
      have h2 : Measurable fun q : (Fin n → ℂ) × ℝ ↦ (1 + Complex.I) * (q.2 : ℂ) :=
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)
      exact (((InformationTheory.measurable_complexScalarQuantizer Δ).comp
        (h1.add h2)).sub h2 |>.sub h1).norm.pow_const 2
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
        ((Finset.sum_const _).trans (nsmul_eq_mul _ _))
      have hle := InformationTheory.norm_complexScalarQuantizer_sub_sq_le hΔ_pos
        (q.1 l + (1 + Complex.I) * (q.2 : ℂ))
      rwa [show InformationTheory.complexScalarQuantizer Δ
        (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) - (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) =
        InformationTheory.complexScalarQuantizer Δ
          (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) - (1 + Complex.I) * (q.2 : ℂ) - q.1 l by ring]
        at hle
  have hint_inact_u : ∀ l : Fin n, Integrable (fun u : Fin n → ℂ ↦ ‖u l‖ ^ 2) P_u := fun l ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ l
  have hint_inact : Integrable (fun q : (Fin n → ℂ) × ℝ ↦ ∑ l ∈ Sᶜ, ‖q.1 l‖ ^ 2)
      (P_u.prod (InformationTheory.zivDitherMeasure Δ)) := by
    have hsum_u : Integrable (fun u : Fin n → ℂ ↦ ∑ l ∈ Sᶜ, ‖u l‖ ^ 2) P_u := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Sᶜ fun l _ ↦ hint_inact_u l
    exact hsum_u.comp_fst (InformationTheory.zivDitherMeasure Δ)
  rw [integral_add hint_act hint_inact,
    InformationTheory.integral_prod_sum_complexScalarQuantizer_sub_sq P_u S hΔ_pos]
  have hinact_eq :
      (∫ q : (Fin n → ℂ) × ℝ, ∑ l ∈ Sᶜ, ‖q.1 l‖ ^ 2
        ∂(P_u.prod (InformationTheory.zivDitherMeasure Δ))) = ∑ l ∈ Sᶜ, lam_hat l := by
    rw [integral_prod _ hint_inact]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_finsetSum Sᶜ fun l _ ↦ hint_inact_u l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hval := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hlam_nn i)) l
    simpa [Matrix.diagonal_apply] using hval
  rw [hinact_eq, hΔ_sq, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
  rw [← hdist_ξ, InformationTheory.reverseWaterfillDist_def, ← Finset.sum_add_sum_compl S]
  congr 1
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun l hl ↦ (min_eq_left (Finset.mem_filter.mp hl).2.le).symm
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : lam_hat l ≤ ξ := not_lt.mp fun hlt ↦ Finset.mem_compl.mp hl
      (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
    exact (min_eq_right hle).symm

/-- Total conditional discrete Shannon entropy (in bits) of the active ECSQ quantizer indices given
the shared dither. -/
@[expose]
def ecsqTotalEntropyBits {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (Dq : ℝ) : ℝ :=
  let hChat := mmseCovariance_posSemidef hSigma Xtr
  let lam_hat := hChat.isHermitian.eigenvalues
  let P_u := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.diagonal fun i ↦ (lam_hat i : ℂ))
  ∑ i ∈ ecsqActiveCoords hSigma Xtr Dq,
    InformationTheory.condComplexQuantizedEntropyBits
      (P_u.map (Function.eval i)) (ecsqStepSize hSigma Xtr Dq)

private lemma map_eval_diagonal_properComplexGaussian {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i : Fin n) :
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (Matrix.diagonal fun j ↦ (lam j : ℂ))).map (Function.eval i)).map
        Complex.equivRealProdCLM =
      (gaussianReal 0 (lam i / 2).toNNReal).prod (gaussianReal 0 (lam i / 2).toNNReal) := by
  let P_u := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.diagonal fun j ↦ (lam j : ℂ))
  let ν : Fin n ⊕ Fin n → Measure ℝ :=
    Sum.elim (fun j ↦ gaussianReal 0 (lam j / 2).toNNReal)
      (fun j ↦ gaussianReal 0 (lam j / 2).toNNReal)
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := by
    rintro (j | j) <;> dsimp [ν] <;> infer_instance
  let proj : (Fin n ⊕ Fin n → ℝ) → ℝ × ℝ := fun g ↦ (g (Sum.inl i), g (Sum.inr i))
  have hproj_meas : Measurable proj :=
    (measurable_pi_apply (Sum.inl i)).prodMk (measurable_pi_apply (Sum.inr i))
  have hcomp :
      ⇑Complex.equivRealProdCLM ∘ Function.eval i = proj ∘ ⇑(TauCeti.complexToRealPi (Fin n)) := by
    funext u
    simp [proj, TauCeti.complexToRealPi_apply]
  have hmap_pair :
      (Measure.pi ν).map proj = (ν (Sum.inl i)).prod (ν (Sum.inr i)) := by
    have hind : IndepFun (fun g : Fin n ⊕ Fin n → ℝ ↦ g (Sum.inl i))
        (fun g : Fin n ⊕ Fin n → ℝ ↦ g (Sum.inr i)) (Measure.pi ν) :=
      (iIndepFun_pi fun k ↦ measurable_id.aemeasurable).indepFun (Sum.inl_ne_inr)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (measurable_pi_apply _).aemeasurable).mp hind,
      (measurePreserving_eval ν (Sum.inl i)).map_eq,
      (measurePreserving_eval ν (Sum.inr i)).map_eq]
  rw [Measure.map_map Complex.equivRealProdCLM.continuous.measurable (measurable_pi_apply i),
    hcomp, ← Measure.map_map hproj_meas (TauCeti.complexToRealPi (Fin n)).continuous.measurable,
    InformationTheory.properComplexGaussianMeasure_diagonal_eq_pi hlam]
  simpa only [ν, Sum.elim_inl, Sum.elim_inr] using hmap_pair

/-- **ECSQ Conditional Entropy Excess-Rate Bound**:
for `0 < Dq < (mmseCovariance SigmaH Xtr).trace.re`, the total conditional discrete Shannon entropy
(in bits) of the active ECSQ Karhunen–Loève quantizer indices is bounded above by
`gaussianRateDistortion lam_hat Dq + (ecsqActiveCoords hSigma Xtr Dq).card * log₂(2πe / 6)`. -/
theorem ecsqTotalEntropyBits_le {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) {Dq : ℝ}
    (hDq : 0 < Dq) (hDq_lt : Dq < (mmseCovariance SigmaH Xtr).trace.re) :
    let hChat := mmseCovariance_posSemidef hSigma Xtr
    let lam_hat := hChat.isHermitian.eigenvalues
    ecsqTotalEntropyBits hSigma Xtr Dq ≤
      InformationTheory.gaussianRateDistortion lam_hat Dq +
        ((ecsqActiveCoords hSigma Xtr Dq).card : ℝ) *
          Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
  intro hChat lam_hat
  have hsum_lam : ∑ i : Fin n, lam_hat i = (mmseCovariance SigmaH Xtr).trace.re :=
    sum_eigenvalues_eq_trace_re hChat
  let P_u := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.diagonal fun i ↦ (lam_hat i : ℂ))
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (P_u.map (Function.eval i)) := fun i ↦
    ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hres := InformationTheory.sum_condComplexQuantizedEntropyBits_le hChat.eigenvalues_nonneg
    hDq (hsum_lam.symm ▸ hDq_lt) (fun i ↦ P_u.map (Function.eval i))
    (fun i ↦ map_eval_diagonal_properComplexGaussian hChat.eigenvalues_nonneg i)
  simpa only [ecsqTotalEntropyBits, ecsqActiveCoords, ecsqStepSize] using hres

/-- Exact verification of Errata #5: the Zamir–Feder worst-case active-mode excess-rate constant
`log₂(2πe / 6) ≈ 1.50923` as `ξ ↑ λ_min` strictly exceeds the rounded `1.508` figure printed in
Section 4.1 (`\label{eq:ECSQ_RD}`, line 435) and Remark 1 (`\label{eq:R_formula_ECSQ}`,
line 903). -/
theorem ecsq_excess_const_gt_1508 :
    (1508 / 1000 : ℝ) < Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, lt_div_iff₀ hlog2_pos, Real.lt_log_iff_exp_lt (by positivity)]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hrhs : (2.84649 : ℝ) < 2 * Real.pi * Real.exp 1 / 6 := by
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hsqrt2 : Real.sqrt 2 < 1.414214 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414214)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp_split : Real.exp (1508 / 1000 * Real.log 2) =
      2 * Real.sqrt 2 * Real.exp ((8 / 1000 : ℝ) * Real.log 2) := by
    have h1 : (1508 / 1000 : ℝ) * Real.log 2 =
        Real.log 2 + Real.log 2 * (1 / 2 : ℝ) + (8 / 1000 : ℝ) * Real.log 2 := by ring
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
  have hexp_tail : Real.exp ((8 / 1000 : ℝ) * Real.log 2) ≤
      (1 - (8 / 1000 : ℝ) * 0.6931471808)⁻¹ := by
    have hlt1 : (8 / 1000 : ℝ) * Real.log 2 < (8 / 1000 : ℝ) * 0.6931471808 := by linarith
    have hpos : 0 < 1 - (8 / 1000 : ℝ) * Real.log 2 := by linarith
    have hpos' : 0 < 1 - (8 / 1000 : ℝ) * 0.6931471808 := by norm_num
    have h1 := Real.add_one_le_exp (-((8 / 1000 : ℝ) * Real.log 2))
    rw [Real.exp_neg] at h1
    have h2 : Real.exp ((8 / 1000 : ℝ) * Real.log 2) ≤
        (1 - (8 / 1000 : ℝ) * Real.log 2)⁻¹ := by
      have h3 : 1 - (8 / 1000 : ℝ) * Real.log 2 ≤ (Real.exp ((8 / 1000 : ℝ) * Real.log 2))⁻¹ := by
        linarith
      exact (inv_inv (Real.exp ((8 / 1000 : ℝ) * Real.log 2))) ▸ inv_anti₀ hpos h3
    exact h2.trans (inv_anti₀ hpos' (by linarith))
  have hlhs : Real.exp (1508 / 1000 * Real.log 2) < 2.84649 := by
    rw [hexp_split]
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos ((8 / 1000 : ℝ) * Real.log 2)]
  linarith

/-- **Small-Distortion `1.508`-Bits Excess-Rate Bound**: when `0 < Dq` and
`Dq ≤ (998 / 1000) * Fintype.card {i // 0 < lam_hat i} * lam_hat i` for every positive eigenvalue
of `mmseCovariance SigmaH Xtr`, all positive modes are active and the total ECSQ conditional
entropy is at most
`gaussianRateDistortion lam_hat Dq + (Fintype.card {i // 0 < lam_hat i}) * (1508 / 1000)`. -/
theorem ecsqTotalEntropyBits_le_smallDist {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) {Dq : ℝ} (hDq : 0 < Dq)
    (hsmall :
      ∀ i : { j : Fin n //
          0 < (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues j },
        Dq ≤ (998 / 1000 : ℝ) *
          (Fintype.card { j : Fin n //
            0 < (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues j } : ℝ) *
          (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues i.1) :
    ecsqTotalEntropyBits hSigma Xtr Dq ≤
      InformationTheory.gaussianRateDistortion
        (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues Dq +
        (Fintype.card { j : Fin n //
          0 < (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues j } : ℝ) *
          (1508 / 1000 : ℝ) := by
  have hlam_nn := (mmseCovariance_posSemidef hSigma Xtr).eigenvalues_nonneg
  set lam_hat : Fin n → ℝ := (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
    with hlam_def
  set P_m : Fin n → Measure ℂ := fun i ↦
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
      (Matrix.diagonal fun j ↦ (lam_hat j : ℂ))).map (Function.eval i) with hPm_def
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (P_m i) := fun i ↦
    ⟨by rw [hPm_def, Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap_gauss : ∀ i : Fin n,
      (P_m i).map Complex.equivRealProdCLM =
        (gaussianReal 0 (lam_hat i / 2).toNNReal).prod
          (gaussianReal 0 (lam_hat i / 2).toNNReal) :=
    fun i ↦ map_eval_diagonal_properComplexGaussian hlam_nn i
  have hent_eq : ecsqTotalEntropyBits hSigma Xtr Dq =
      ∑ i ∈ Finset.univ.filter (fun i ↦ InformationTheory.reverseWaterfillLevel lam_hat Dq <
        lam_hat i),
        InformationTheory.condComplexQuantizedEntropyBits (P_m i)
          (Real.sqrt (6 * InformationTheory.reverseWaterfillLevel lam_hat Dq)) := rfl
  rw [hent_eq]
  clear hlam_def hPm_def hent_eq
  have hξ_eq : InformationTheory.reverseWaterfillLevel lam_hat Dq =
      InformationTheory.reverseWaterfillLevel
        (fun i : { j : Fin n // 0 < lam_hat j } ↦ lam_hat i.1) Dq :=
    (InformationTheory.reverseWaterfillLevel_subtype_pos hlam_nn Dq).symm
  have hfilter_eq :
      (Finset.univ.filter fun j : Fin n ↦
        InformationTheory.reverseWaterfillLevel lam_hat Dq < lam_hat j) =
      Finset.univ.filter fun j : Fin n ↦ 0 < lam_hat j := by
    classical
    rcases isEmpty_or_nonempty { j : Fin n // 0 < lam_hat j } with hempty | hne
    · have hξ0 : InformationTheory.reverseWaterfillLevel lam_hat Dq = 0 := by
        rw [hξ_eq]
        exact InformationTheory.reverseWaterfillLevel_eq_zero_of_sum_le (by simp [hDq.le])
      rw [hξ0]
    · have hcard_pos : (0 : ℝ) < (Fintype.card { j : Fin n // 0 < lam_hat j } : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      let γ₀ : ℝ := Dq / (Fintype.card { j : Fin n // 0 < lam_hat j } : ℝ)
      have hγ₀_pos : 0 < γ₀ := div_pos hDq hcard_pos
      have hγ₀_lt : ∀ i : { j : Fin n // 0 < lam_hat j }, γ₀ < lam_hat i.1 := fun i ↦ by
        have h1 : γ₀ ≤ (998 / 1000 : ℝ) * lam_hat i.1 := by
          dsimp only [γ₀]
          rw [div_le_iff₀ hcard_pos]
          linarith [hsmall i]
        linarith [i.2]
      have hdist_γ₀ : InformationTheory.reverseWaterfillDist
          (fun i : { j : Fin n // 0 < lam_hat j } ↦ lam_hat i.1) γ₀ = Dq := by
        rw [InformationTheory.reverseWaterfillDist_def]
        have hmin : ∀ i : { j : Fin n // 0 < lam_hat j }, min γ₀ (lam_hat i.1) = γ₀ :=
          fun i ↦ min_eq_left (hγ₀_lt i).le
        simp_rw [hmin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hcard_pos.ne'
      have hDq_lt_sum : Dq < ∑ i : { j : Fin n // 0 < lam_hat j }, lam_hat i.1 := by
        rw [← hdist_γ₀, InformationTheory.reverseWaterfillDist_def]
        obtain ⟨i₀⟩ := hne
        exact Finset.sum_lt_sum (fun i _ ↦ min_le_right _ _)
          ⟨i₀, Finset.mem_univ i₀, min_lt_of_left_lt (hγ₀_lt i₀)⟩
      have hξ_val : InformationTheory.reverseWaterfillLevel lam_hat Dq = γ₀ := by
        rw [hξ_eq]
        exact InformationTheory.reverseWaterfillLevel_eq_of_eq hγ₀_pos hdist_γ₀ hDq_lt_sum
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ_val]
      exact ⟨fun hlt ↦ hγ₀_pos.trans hlt, fun hpos ↦ hγ₀_lt ⟨j, hpos⟩⟩
  rw [hfilter_eq, hξ_eq]
  classical
  have hsub :
      (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < lam_hat j),
        InformationTheory.condComplexQuantizedEntropyBits (P_m i)
          (Real.sqrt (6 * InformationTheory.reverseWaterfillLevel
            (fun k : { j : Fin n // 0 < lam_hat j } ↦ lam_hat k.1) Dq))) =
      ∑ i : { j : Fin n // 0 < lam_hat j },
        InformationTheory.condComplexQuantizedEntropyBits (P_m i.1)
          (Real.sqrt (6 * InformationTheory.reverseWaterfillLevel
            (fun k : { j : Fin n // 0 < lam_hat j } ↦ lam_hat k.1) Dq)) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ 0 < lam_hat j)
      (fun j ↦ by simp) (fun j ↦ InformationTheory.condComplexQuantizedEntropyBits (P_m j)
        (Real.sqrt (6 * InformationTheory.reverseWaterfillLevel
          (fun k : { j : Fin n // 0 < lam_hat j } ↦ lam_hat k.1) Dq)))]
  rw [hsub, ← InformationTheory.gaussianRateDistortion_subtype_pos hlam_nn Dq]
  exact InformationTheory.sum_condComplexQuantizedEntropyBits_le_smallDist
    (fun i ↦ i.2.le) hDq hsmall (fun i ↦ P_m i.1) (fun i ↦ hmap_gauss i.1)

private lemma integral_prod_pythagorean_dither {n p : ℕ}
    (P_base : Measure ((Fin n → ℂ) × (Fin p → ℂ))) [IsProbabilityMeasure P_base]
    (P_z : Measure ℝ) [IsProbabilityMeasure P_z]
    {hhat : (Fin n → ℂ) × (Fin p → ℂ) → Fin n → ℂ} (hhhat : Measurable hhat)
    (hhhat_lp : ∀ i : Fin n, MemLp (fun q ↦ hhat q i) 2 P_base)
    (hq1_lp : ∀ i : Fin n, MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i) 2 P_base)
    {qest : (Fin n → ℂ) → ℝ → Fin n → ℂ} (hqest : Measurable (Function.uncurry qest))
    {D_mmse D_q : ℝ}
    (horth : ∀ (f : (Fin n → ℂ) → (Fin n → ℂ)), Measurable f →
      (∀ i : Fin n, MemLp (fun q ↦ f (hhat q) i) 2 P_base) →
      ∫ q, (∑ i : Fin n, ‖q.1 i - f (hhat q) i‖ ^ 2) ∂P_base =
        D_mmse + ∫ q, (∑ i : Fin n, ‖hhat q i - f (hhat q) i‖ ^ 2) ∂P_base)
    (hQ_int : Integrable (fun r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
      ∑ i : Fin n, ‖hhat r.1 i - qest (hhat r.1) r.2 i‖ ^ 2) (P_base.prod P_z))
    (hQ_slice : ∀ z : ℝ, Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ∑ i : Fin n, ‖hhat q i - qest (hhat q) z i‖ ^ 2) P_base)
    (hQ_val : ∫ r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ,
      (∑ i : Fin n, ‖hhat r.1 i - qest (hhat r.1) r.2 i‖ ^ 2) ∂(P_base.prod P_z) = D_q) :
    ∫ r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ,
        (∑ i : Fin n, ‖r.1.1 i - qest (hhat r.1) r.2 i‖ ^ 2) ∂(P_base.prod P_z) =
      D_mmse + D_q := by
  have : SigmaFinite P_base := IsFiniteMeasure.toSigmaFinite P_base
  have : SFinite P_base := inferInstance
  have : SigmaFinite P_z := IsFiniteMeasure.toSigmaFinite P_z
  have : SFinite P_z := inferInstance
  have hErr0_int : Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ∑ i : Fin n, ‖q.1 i - hhat q i‖ ^ 2) P_base := by
    have hcoord : ∀ i : Fin n,
        Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ‖q.1 i - hhat q i‖ ^ 2) P_base :=
      fun i ↦ ((hq1_lp i).sub (hhhat_lp i)).norm.integrable_sq
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  have hTot_meas : Measurable (fun r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
      ∑ i : Fin n, ‖r.1.1 i - qest (hhat r.1) r.2 i‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_pi_apply i).comp
          (Measurable.comp (g := Function.uncurry qest) hqest
            ((hhhat.comp measurable_fst).prodMk measurable_snd)))).norm.pow_const 2
  have hTot_int : Integrable (fun r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
      ∑ i : Fin n, ‖r.1.1 i - qest (hhat r.1) r.2 i‖ ^ 2) (P_base.prod P_z) := by
    have hdom : Integrable (fun r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
        2 * (∑ i : Fin n, ‖r.1.1 i - hhat r.1 i‖ ^ 2) +
          2 * (∑ i : Fin n, ‖hhat r.1 i - qest (hhat r.1) r.2 i‖ ^ 2)) (P_base.prod P_z) :=
      ((hErr0_int.comp_fst P_z).const_mul 2).add (hQ_int.const_mul 2)
    refine hdom.mono' hTot_meas.aestronglyMeasurable (ae_of_all _ fun ⟨q, z⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let a : ℂ := q.1 i - hhat q i
    let b : ℂ := hhat q i - qest (hhat q) z i
    have hab : q.1 i - qest (hhat q) z i = a + b := by dsimp only [a, b]; ring
    rw [hab]
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]) htri
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hslice_lp : ∀ (z : ℝ) (i : Fin n),
      MemLp (fun q ↦ qest (hhat q) z i) 2 P_base := fun z i ↦ by
    let diff_z : (Fin n → ℂ) × (Fin p → ℂ) → ℂ := fun q ↦ hhat q i - qest (hhat q) z i
    have hdiff_meas : Measurable diff_z :=
      ((measurable_pi_apply i).comp hhhat).sub
        ((measurable_pi_apply i).comp
          (Measurable.comp (g := Function.uncurry qest) hqest
            (hhhat.prodMk (measurable_const (a := z)))))
    have hdiff_sq : Integrable (fun q ↦ ‖diff_z q‖ ^ 2) P_base := by
      refine (hQ_slice z).mono' (hdiff_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum
        (f := fun j ↦ ‖hhat q j - qest (hhat q) z j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hdiff_lp : MemLp diff_z 2 P_base :=
      (memLp_two_iff_integrable_sq_norm hdiff_meas.aestronglyMeasurable).mpr hdiff_sq
    have heq : (fun q ↦ qest (hhat q) z i) = fun q ↦ hhat q i - diff_z q := by
      funext q; simp [diff_z]
    rw [heq]
    exact (hhhat_lp i).sub hdiff_lp
  have hinner_z : ∀ z : ℝ,
      (∫ q, (∑ i : Fin n, ‖q.1 i - qest (hhat q) z i‖ ^ 2) ∂P_base) =
        D_mmse + ∫ q, (∑ i : Fin n, ‖hhat q i - qest (hhat q) z i‖ ^ 2) ∂P_base := fun z ↦
    horth (fun x ↦ qest x z)
      (Measurable.comp (g := Function.uncurry qest) hqest
        (measurable_id.prodMk (measurable_const (a := z))))
      (hslice_lp z)
  rw [integral_prod_symm _ hTot_int]
  simp_rw [hinner_z]
  rw [integral_add (integrable_const _) (Integrable.integral_prod_right hQ_int), integral_const,
    probReal_univ, one_smul, ← integral_prod_symm _ hQ_int, hQ_val]

/-- **End-to-End ECSQ Channel Estimation MSE Identity**:
under `(h, y) ~ channelPilotJointMeasure μ SigmaH Xtr` and independent shared uniform dither
`z ~ zivDitherMeasure (ecsqStepSize hSigma Xtr Dq)`, for
`0 < Dq < (mmseCovariance SigmaH Xtr).trace.re`, the total expected squared channel estimation error
equals `mmseDistortion SigmaH Xtr + Dq`. -/
theorem ecsqExpectedChannelMSE_eq {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {Dq : ℝ}
    (hDq : 0 < Dq) (hDq_lt : Dq < (mmseCovariance SigmaH Xtr).trace.re) :
    let Δ := ecsqStepSize hSigma Xtr Dq
    ∫ q : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ,
        ∑ i : Fin n,
          ‖q.1.1 i - ecsqQuantizedEstimate μ hSigma Xtr Dq
            (mmseEstimate μ SigmaH Xtr q.1.2) q.2 i‖ ^ 2
        ∂((channelPilotJointMeasure μ SigmaH Xtr).prod (InformationTheory.zivDitherMeasure Δ)) =
      mmseDistortion SigmaH Xtr + Dq := by
  intro Δ
  have hChat := mmseCovariance_posSemidef hSigma Xtr
  have hsum_lam : ∑ i : Fin n, hChat.isHermitian.eigenvalues i =
      (mmseCovariance SigmaH Xtr).trace.re := sum_eigenvalues_eq_trace_re hChat
  have hne_pos : Nonempty { i : Fin n // 0 < hChat.isHermitian.eigenvalues i } := by
    by_contra hempty
    have h0 : ∀ i, hChat.isHermitian.eigenvalues i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hChat.eigenvalues_nonneg i)
    simp [h0] at hsum_lam; linarith
  have hsum_pos := sum_subtype_pos_eq_sum hChat.eigenvalues_nonneg
  have hξ_pos : 0 < InformationTheory.reverseWaterfillLevel hChat.isHermitian.eigenvalues Dq := by
    rw [← InformationTheory.reverseWaterfillLevel_subtype_pos hChat.eigenvalues_nonneg Dq]
    exact InformationTheory.reverseWaterfillLevel_pos (fun i ↦ i.2) hDq
      (by rw [hsum_pos, hsum_lam]; exact hDq_lt)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (mul_pos (by norm_num) hξ_pos)
  have hmeas_mul : ∀ {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ),
      Measurable (fun v : Fin k → ℂ ↦ A *ᵥ v) := fun A ↦
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((hmeas_mul (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hmeas_kl : Measurable (ecsqKLTransform μ hSigma Xtr) :=
    (hmeas_mul (ecsqUnitary hSigma Xtr)ᴴ).comp (measurable_id.sub measurable_const)
  have hmeas_inv : Measurable (ecsqKLInverse μ hSigma Xtr) :=
    measurable_const.add (hmeas_mul (ecsqUnitary hSigma Xtr))
  have hmeas_klq : Measurable (Function.uncurry (ecsqKLQuantized hSigma Xtr Dq)) := by
    refine Measurable.of_eval fun l ↦ ?_
    change Measurable fun p : (Fin n → ℂ) × ℝ ↦
      if l ∈ ecsqActiveCoords hSigma Xtr Dq then
        InformationTheory.complexScalarQuantizer Δ (p.1 l + (1 + Complex.I) * (p.2 : ℂ)) -
          (1 + Complex.I) * (p.2 : ℂ)
      else 0
    split_ifs
    · have h1 : Measurable fun p : (Fin n → ℂ) × ℝ ↦ p.1 l :=
        (measurable_pi_apply l).comp measurable_fst
      have h2 : Measurable fun p : (Fin n → ℂ) × ℝ ↦ (1 + Complex.I) * (p.2 : ℂ) :=
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)
      exact ((InformationTheory.measurable_complexScalarQuantizer Δ).comp (h1.add h2)).sub h2
    · exact measurable_const
  have hmeas_qest : Measurable (Function.uncurry (ecsqQuantizedEstimate μ hSigma Xtr Dq)) := by
    have heq : Function.uncurry (ecsqQuantizedEstimate μ hSigma Xtr Dq) =
        ecsqKLInverse μ hSigma Xtr ∘ Function.uncurry (ecsqKLQuantized hSigma Xtr Dq) ∘
          fun p : (Fin n → ℂ) × ℝ ↦ (ecsqKLTransform μ hSigma Xtr p.1, p.2) := rfl
    rw [heq]
    exact hmeas_inv.comp (hmeas_klq.comp ((hmeas_kl.comp measurable_fst).prodMk measurable_snd))
  have hobs_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((hmeas_mul Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hy_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ Xtrᴴ *ᵥ q.1 + q.2) :=
    (hmeas_mul Xtrᴴ).comp measurable_fst |>.add measurable_snd
  obtain ⟨P_base, hPbase_def⟩ : ∃ P : Measure ((Fin n → ℂ) × (Fin p → ℂ)),
      P = (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1) := ⟨_, rfl⟩
  obtain ⟨P_z, hPz_def⟩ : ∃ P : Measure ℝ, P = InformationTheory.zivDitherMeasure Δ := ⟨_, rfl⟩
  obtain ⟨P_u, hPu_def⟩ : ∃ P : Measure (Fin n → ℂ),
      P = TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (Matrix.diagonal fun i ↦ (hChat.isHermitian.eigenvalues i : ℂ)) := ⟨_, rfl⟩
  have : IsProbabilityMeasure P_base := by rw [hPbase_def]; infer_instance
  have : IsProbabilityMeasure P_z :=
    hPz_def.symm ▸ InformationTheory.isProbabilityMeasure_zivDitherMeasure hΔ_pos
  have : IsProbabilityMeasure P_u := by rw [hPu_def]; infer_instance
  have : IsFiniteMeasure P_u := inferInstance
  have : SigmaFinite P_base := IsFiniteMeasure.toSigmaFinite P_base
  have : SFinite P_base := inferInstance
  have : SigmaFinite P_z := IsFiniteMeasure.toSigmaFinite P_z
  have : SFinite P_z := inferInstance
  have : SigmaFinite P_u := IsFiniteMeasure.toSigmaFinite P_u
  have : SFinite P_u := inferInstance
  have : IsFiniteMeasure (P_u.prod P_z) := inferInstance
  have hPz_eq : InformationTheory.zivDitherMeasure Δ = P_z := hPz_def.symm
  have hu_sq : ∀ l : Fin n, Integrable (fun u : Fin n → ℂ ↦ ‖u l‖ ^ 2) P_u := fun l ↦ by
    rw [hPu_def]
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ l
  have hjoint_eq : (channelPilotJointMeasure μ SigmaH Xtr).prod P_z =
      (P_base.prod P_z).map (Prod.map (fun q ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) id) := by
    rw [channelPilotJointMeasure_def, ← hPbase_def,
      ← Measure.map_prod_map P_base P_z hobs_meas measurable_id, Measure.map_id]
  have hF_meas : Measurable (fun q : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
      ∑ i : Fin n, ‖q.1.1 i - ecsqQuantizedEstimate μ hSigma Xtr Dq
        (mmseEstimate μ SigmaH Xtr q.1.2) q.2 i‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_pi_apply i).comp
          (Measurable.comp (g := Function.uncurry (ecsqQuantizedEstimate μ hSigma Xtr Dq))
            hmeas_qest ((hmeas_est.comp (measurable_snd.comp measurable_fst)).prodMk
              measurable_snd)))).norm.pow_const 2
  have hlaw_est : P_base.map (fun q ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) =
      TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr) := by
    rw [hPbase_def]
    exact law_mmseEstimate μ hSigma Xtr
  have hhhat_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) := hmeas_est.comp hy_meas
  have hu_map_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ecsqKLTransform μ hSigma Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) :=
    hmeas_kl.comp hhhat_meas
  have hlaw_kl : P_base.map (fun q ↦ ecsqKLTransform μ hSigma Xtr
      (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) = P_u := by
    have hcomp : (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        ecsqKLTransform μ hSigma Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) =
        ecsqKLTransform μ hSigma Xtr ∘
          (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) := rfl
    rw [hcomp, ← Measure.map_map hmeas_kl hhhat_meas, hlaw_est, hPu_def]
    exact law_ecsqKLTransform μ hSigma Xtr
  have hhhat_lp : ∀ i : Fin n,
      MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i) 2 P_base := fun i ↦ by
    have hmap_lp : MemLp (fun x : Fin n → ℂ ↦ x i) 2
        (P_base.map (fun q ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) := by
      rw [hlaw_est]
      exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ _ i 2 (by simp)
    exact (memLp_map_measure_iff hmap_lp.aestronglyMeasurable hhhat_meas.aemeasurable).mp hmap_lp
  have hq1_lp : ∀ i : Fin n,
      MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i) 2 P_base := fun i ↦ by
    rw [hPbase_def]
    exact (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      μ SigmaH i 2 (by simp)).comp_measurePreserving MeasureTheory.measurePreserving_fst
  have horth : ∀ (f : (Fin n → ℂ) → (Fin n → ℂ)), Measurable f →
      (∀ i : Fin n, MemLp (fun q ↦ f (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) i) 2 P_base) →
      ∫ q, (∑ i : Fin n, ‖q.1 i - f (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) i‖ ^ 2)
          ∂P_base =
        mmseDistortion SigmaH Xtr +
          ∫ q, (∑ i : Fin n,
            ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i -
              f (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) i‖ ^ 2) ∂P_base := by
    intro f hf hflp
    rw [hPbase_def] at hflp ⊢
    exact mse_eq_mmseDistortion_add μ hSigma Xtr (hf.comp hmeas_est) hflp
  have hK_val : ∫ r : (Fin n → ℂ) × ℝ,
      (∑ l : Fin n, ‖r.1 l - ecsqKLQuantized hSigma Xtr Dq r.1 r.2 l‖ ^ 2)
        ∂(P_u.prod P_z) = Dq := by
    rw [hPu_def, hPz_def]
    exact ecsqExpectedQuantError_eq hSigma Xtr hDq hDq_lt
  clear hPbase_def hPz_def hPu_def hlaw_est
  have hK_int : Integrable (fun q : (Fin n → ℂ) × ℝ ↦
      ∑ l : Fin n, ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2) (P_u.prod P_z) := by
    have hterm : ∀ l : Fin n, Integrable (fun q : (Fin n → ℂ) × ℝ ↦
        ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2) (P_u.prod P_z) := fun l ↦ by
      by_cases hl : l ∈ ecsqActiveCoords hSigma Xtr Dq
      · refine Integrable.of_bound ?_ (Δ ^ 2 / 2) (ae_of_all _ fun q ↦ ?_)
        · exact (((measurable_pi_apply l).comp measurable_fst).sub
            (Measurable.comp (g := fun v : Fin n → ℂ ↦ v l) (measurable_pi_apply l)
              hmeas_klq)).norm.pow_const 2 |>.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          simp only [ecsqKLQuantized, hl, ↓reduceIte]
          have hle := InformationTheory.norm_complexScalarQuantizer_sub_sq_le hΔ_pos
            (q.1 l + (1 + Complex.I) * (q.2 : ℂ))
          rw [← norm_neg]
          rwa [show -(q.1 l - (InformationTheory.complexScalarQuantizer Δ
              (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) - (1 + Complex.I) * (q.2 : ℂ))) =
            InformationTheory.complexScalarQuantizer Δ
              (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) -
              (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) by ring]
      · have hcongr : (fun q : (Fin n → ℂ) × ℝ ↦
            ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2) =
            fun q : (Fin n → ℂ) × ℝ ↦ ‖q.1 l‖ ^ 2 := by
          ext q; simp [ecsqKLQuantized, hl]
        rw [hcongr]
        exact (hu_sq l).comp_fst P_z
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun l _ ↦ hterm l
  have hψ_meas : Measurable (Prod.map (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ecsqKLTransform μ hSigma Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)))
      (id : ℝ → ℝ)) :=
    hu_map_meas.prodMap measurable_id
  have hmap_ψ : (P_base.prod P_z).map (Prod.map (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ecsqKLTransform μ hSigma Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)))
      (id : ℝ → ℝ)) = P_u.prod P_z := by
    rw [← Measure.map_prod_map P_base P_z hu_map_meas measurable_id, hlaw_kl, Measure.map_id]
  have hQ_eq : ∀ r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ,
      (∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2) i -
        ecsqQuantizedEstimate μ hSigma Xtr Dq
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2)) r.2 i‖ ^ 2) =
      (fun s : (Fin n → ℂ) × ℝ ↦
        ∑ l : Fin n, ‖s.1 l - ecsqKLQuantized hSigma Xtr Dq s.1 s.2 l‖ ^ 2)
        (Prod.map (fun q ↦ ecsqKLTransform μ hSigma Xtr
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) id r) :=
    fun r ↦ ecsqKLInverse_norm_sq_sub μ hSigma Xtr
      (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2)) _
  have hK_map : Integrable (fun q : (Fin n → ℂ) × ℝ ↦
      ∑ l : Fin n, ‖q.1 l - ecsqKLQuantized hSigma Xtr Dq q.1 q.2 l‖ ^ 2)
      ((P_base.prod P_z).map (Prod.map (fun q ↦ ecsqKLTransform μ hSigma Xtr
        (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) id)) :=
    hmap_ψ.symm ▸ hK_int
  have hQ_int : Integrable (fun r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ ↦
      ∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2) i -
        ecsqQuantizedEstimate μ hSigma Xtr Dq
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2)) r.2 i‖ ^ 2) (P_base.prod P_z) :=
    ((integrable_map_measure hK_map.aestronglyMeasurable hψ_meas.aemeasurable).mp
      hK_map).congr (ae_of_all _ fun r ↦ (hQ_eq r).symm)
  have hQ_slice : ∀ z : ℝ, Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i -
        ecsqQuantizedEstimate μ hSigma Xtr Dq
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) z i‖ ^ 2) P_base := fun z ↦ by
    have hterm_z : ∀ l : Fin n, Integrable (fun u : Fin n → ℂ ↦
        ‖u l - ecsqKLQuantized hSigma Xtr Dq u z l‖ ^ 2) P_u := fun l ↦ by
      by_cases hl : l ∈ ecsqActiveCoords hSigma Xtr Dq
      · refine Integrable.of_bound ?_ (Δ ^ 2 / 2) (ae_of_all _ fun u ↦ ?_)
        · exact ((measurable_pi_apply l).sub
            ((measurable_pi_apply l).comp
              (Measurable.comp (g := Function.uncurry (ecsqKLQuantized hSigma Xtr Dq)) hmeas_klq
                (measurable_id.prodMk (measurable_const (a := z)))))).norm.pow_const 2
              |>.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          simp only [ecsqKLQuantized, hl, ↓reduceIte]
          have hle := InformationTheory.norm_complexScalarQuantizer_sub_sq_le hΔ_pos
            (u l + (1 + Complex.I) * (z : ℂ))
          rw [← norm_neg]
          rwa [show -(u l - (InformationTheory.complexScalarQuantizer Δ
              (u l + (1 + Complex.I) * (z : ℂ)) - (1 + Complex.I) * (z : ℂ))) =
            InformationTheory.complexScalarQuantizer Δ
              (u l + (1 + Complex.I) * (z : ℂ)) -
              (u l + (1 + Complex.I) * (z : ℂ)) by ring]
      · have hcongr : (fun u : Fin n → ℂ ↦ ‖u l - ecsqKLQuantized hSigma Xtr Dq u z l‖ ^ 2) =
            fun u : Fin n → ℂ ↦ ‖u l‖ ^ 2 := by ext u; simp [ecsqKLQuantized, hl]
        rw [hcongr]
        exact hu_sq l
    have hsum_u : Integrable (fun u : Fin n → ℂ ↦
        ∑ l : Fin n, ‖u l - ecsqKLQuantized hSigma Xtr Dq u z l‖ ^ 2) P_u := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun l _ ↦ hterm_z l
    rw [← hlaw_kl] at hsum_u
    have hcomp_z := (integrable_map_measure hsum_u.aestronglyMeasurable
      hu_map_meas.aemeasurable).mp hsum_u
    exact hcomp_z.congr (ae_of_all _ fun q ↦ (hQ_eq (q, z)).symm)
  have hQ_val : ∫ r : ((Fin n → ℂ) × (Fin p → ℂ)) × ℝ,
      (∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2) i -
        ecsqQuantizedEstimate μ hSigma Xtr Dq
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2)) r.2 i‖ ^ 2) ∂(P_base.prod P_z) =
      Dq := by
    calc
      ∫ r, (∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2) i -
          ecsqQuantizedEstimate μ hSigma Xtr Dq
            (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1.1 + r.1.2)) r.2 i‖ ^ 2) ∂(P_base.prod P_z)
          = ∫ r, (fun s : (Fin n → ℂ) × ℝ ↦
              ∑ l : Fin n, ‖s.1 l - ecsqKLQuantized hSigma Xtr Dq s.1 s.2 l‖ ^ 2)
              (Prod.map (fun q ↦ ecsqKLTransform μ hSigma Xtr
                (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) id r) ∂(P_base.prod P_z) := by
            simp_rw [hQ_eq]
      _ = ∫ s, (∑ l : Fin n, ‖s.1 l - ecsqKLQuantized hSigma Xtr Dq s.1 s.2 l‖ ^ 2)
            ∂((P_base.prod P_z).map (Prod.map (fun q ↦ ecsqKLTransform μ hSigma Xtr
              (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2))) id)) :=
            (integral_map hψ_meas.aemeasurable hK_map.aestronglyMeasurable).symm
      _ = Dq := by rw [hmap_ψ, hK_val]
  rw [hPz_eq, hjoint_eq,
    integral_map (hobs_meas.prodMap measurable_id).aemeasurable hF_meas.aestronglyMeasurable]
  exact integral_prod_pythagorean_dither P_base P_z hhhat_meas hhhat_lp hq1_lp
    hmeas_qest horth hQ_int hQ_slice hQ_val

/-! ### 3. ECSQ distortion curve and optimal QSE (`prop:ecsq_alpha`, `remark:alpha_ECSQ`) -/

/-- Excess-rate penalty `r * Real.logb 2 (2 * π * e / 6)` (in bits) incurred by one-shot ECSQ
on a rank-`r` MMSE covariance. -/
@[expose]
def ecsqExcessRateBits (r : ℕ) : ℝ :=
  (r : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6)

/-- Definitional expansion of `ecsqExcessRateBits`. -/
theorem ecsqExcessRateBits_def (r : ℕ) :
    ecsqExcessRateBits r = (r : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := rfl

/-- Guaranteed ECSQ distortion upper bound at uplink bit budget `R_ul` (in bits) on a rank-`r`
channel covariance `SigmaH`:
`D_mmse + D_{h_hat}(max 0 (R_ul - ecsqExcessRateBits r))`. -/
@[expose]
def ecsqDistortion {n p : ℕ} (r : ℕ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (R_ul : ℝ) : ℝ :=
  mmseDistortion SigmaH Xtr +
    InformationTheory.gaussianDistortionRate
      (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
      (max 0 (R_ul - ecsqExcessRateBits r))

/-- Definitional expansion of `ecsqDistortion`. -/
theorem ecsqDistortion_def {n p : ℕ} (r : ℕ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) (R_ul : ℝ) :
    ecsqDistortion r hSigma Xtr R_ul =
      mmseDistortion SigmaH Xtr +
        InformationTheory.gaussianDistortionRate
          (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
          (max 0 (R_ul - ecsqExcessRateBits r)) := rfl

/-- One-shot ECSQ quality scaling exponent `α_ECSQ(r, β_tr, β_fb)`: equals `min(1, β_fb / r)` if
`r ≤ β_tr` and `0` otherwise. -/
@[expose]
def ecsqQSE (r β_tr β_fb : ℕ) : ℝ :=
  if r ≤ β_tr then min 1 ((β_fb : ℝ) / (r : ℝ)) else 0

/-- Exact coincidence `ecsqQSE = rdQSE`. -/
@[simp]
theorem ecsqQSE_eq_rdQSE (r β_tr β_fb : ℕ) :
    ecsqQSE r β_tr β_fb = rdQSE r β_tr β_fb := rfl

/-- **ECSQ Rate-Distortion Feasibility Theorem**: for a rank-`r` spectral channel covariance
`SigmaH = Uh * diagonal lam * Uhᴴ` with `0 < r` and `∀ i, 0 < lam i`, whenever the uplink bit
budget satisfies `ecsqExcessRateBits r < R_ul` and `0 < (mmseCovariance SigmaH Xtr).trace.re`,
choosing `Dq = gaussianDistortionRate lam_hat (R_ul - ecsqExcessRateBits r)` gives:
1. `ecsqTotalEntropyBits hSigma Xtr Dq ≤ R_ul`, and
2. `ecsqExpectedChannelMSE = ecsqDistortion r hSigma Xtr R_ul` (with `0 < Dq < Chat.trace.re`). -/
theorem ecsq_feasible_at_budget {n r p : ℕ} {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hlam : ∀ i, 0 < lam i) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_ul : ℝ} (hR : ecsqExcessRateBits r < R_ul)
    (hChat_pos : 0 < (mmseCovariance SigmaH Xtr).trace.re) :
    let hSigma_psd := posSemidef_spectral_cov hlam hSigma
    let lam_hat := (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
    let Dq := InformationTheory.gaussianDistortionRate lam_hat (R_ul - ecsqExcessRateBits r)
    0 < Dq ∧ Dq < (mmseCovariance SigmaH Xtr).trace.re ∧
      ecsqTotalEntropyBits hSigma_psd Xtr Dq ≤ R_ul ∧
      mmseDistortion SigmaH Xtr + Dq = ecsqDistortion r hSigma_psd Xtr R_ul := by
  intro hSigma_psd lam_hat Dq
  have hChat_psd := mmseCovariance_posSemidef hSigma_psd Xtr
  have hsum_lam : ∑ i : Fin n, lam_hat i = (mmseCovariance SigmaH Xtr).trace.re :=
    sum_eigenvalues_eq_trace_re hChat_psd
  let ιPos := { i : Fin n // 0 < lam_hat i }
  have hne_pos : Nonempty ιPos := by
    by_contra hempty
    have h0 : ∀ i, lam_hat i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hChat_psd.eigenvalues_nonneg i)
    simp [h0] at hsum_lam
    linarith
  have hsum_pos : (∑ i : ιPos, lam_hat i.1) = ∑ i : Fin n, lam_hat i :=
    sum_subtype_pos_eq_sum hChat_psd.eigenvalues_nonneg
  have hR_pos : 0 < R_ul - ecsqExcessRateBits r := sub_pos.mpr hR
  have hDq_eq_sub : Dq =
      InformationTheory.gaussianDistortionRate (fun i : ιPos ↦ lam_hat i.1)
        (R_ul - ecsqExcessRateBits r) :=
    (InformationTheory.gaussianDistortionRate_subtype_pos hChat_psd.eigenvalues_nonneg _).symm
  obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ :=
    InformationTheory.existsUnique_reverseWaterfillRate_eq (fun i : ιPos ↦ i.2) hR_pos
  have hsInf_eq : sInf { γ : ℝ | 0 < γ ∧
      InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ lam_hat i.1) γ ≤
        R_ul - ecsqExcessRateBits r } = γ' :=
    InformationTheory.sInf_reverseWaterfillRate_le_eq (fun i : ιPos ↦ i.2) hγ'0 hγ'eq hR_pos
  have hDq_val : Dq = InformationTheory.reverseWaterfillDist (fun i : ιPos ↦ lam_hat i.1) γ' := by
    rw [hDq_eq_sub, InformationTheory.gaussianDistortionRate_def, ite_eq_right (not_le.mpr hR_pos),
      hsInf_eq]
  have hDq_pos : 0 < Dq := by
    rw [hDq_val, InformationTheory.reverseWaterfillDist_def]
    obtain ⟨i₀⟩ := hne_pos
    exact Finset.sum_pos (fun i _ ↦ lt_min hγ'0 i.2) ⟨i₀, Finset.mem_univ i₀⟩
  have hDq_lt : Dq < (mmseCovariance SigmaH Xtr).trace.re := by
    rw [← hsum_lam, ← hsum_pos, hDq_val]
    let Mmax := Finset.univ.sup' Finset.univ_nonempty (fun i : ιPos ↦ lam_hat i.1)
    have hγ'_lt_M : γ' < Mmax := by
      by_contra hle
      have h0 := InformationTheory.reverseWaterfillRate_of_sup_le (fun i : ιPos ↦ i.2)
        (not_lt.mp hle)
      linarith
    rw [← InformationTheory.reverseWaterfillDist_of_sup_le (fun i : ιPos ↦ lam_hat i.1) le_rfl]
    exact InformationTheory.reverseWaterfillDist_strictMonoOn _ hγ'_lt_M.le le_rfl hγ'_lt_M
  have hcard_act_le : (ecsqActiveCoords hSigma_psd Xtr Dq).card ≤ r := by
    have hsub : ecsqActiveCoords hSigma_psd Xtr Dq ⊆ Finset.univ.filter fun j ↦ 0 < lam_hat j := by
      intro j hj
      have hξ_nn : 0 ≤ InformationTheory.reverseWaterfillLevel lam_hat Dq := by
        rw [← InformationTheory.reverseWaterfillLevel_subtype_pos hChat_psd.eigenvalues_nonneg Dq]
        exact (InformationTheory.reverseWaterfillLevel_pos (fun i : ιPos ↦ i.2) hDq_pos
          (by rw [hsum_pos, hsum_lam]; exact hDq_lt)).le
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_le_of_lt hξ_nn (Finset.mem_filter.mp hj).2⟩
    have hcard_pos_eq : (Finset.univ.filter fun j ↦ 0 < lam_hat j).card =
        (mmseCovariance SigmaH Xtr).rank := by
      classical
      let U := (hChat_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      have hUr : U * Uᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hChat_psd.isHermitian.eigenvectorUnitary.2
      have hUl : Uᴴ * U = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hChat_psd.isHermitian.eigenvectorUnitary.2
      have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUr, hUl⟩, rfl⟩
      have hUh_unit : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hUl, hUr⟩, rfl⟩
      have hspec : mmseCovariance SigmaH Xtr =
          U * Matrix.diagonal (fun i ↦ (lam_hat i : ℂ)) * Uᴴ :=
        hChat_psd.isHermitian.spectral_theorem
      have hrank : (mmseCovariance SigmaH Xtr).rank =
          (Matrix.diagonal fun i ↦ (lam_hat i : ℂ)).rank := by
        rw [hspec,
          Matrix.rank_mul_eq_left_of_isUnit_det Uᴴ _
            ((Matrix.isUnit_iff_isUnit_det Uᴴ).mp hUh_unit),
          Matrix.rank_mul_eq_right_of_isUnit_det U _
            ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)]
      rw [hrank, Matrix.rank_diagonal, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact ⟨fun hpos heq ↦ hpos.ne' heq,
        fun hne ↦ lt_of_le_of_ne (hChat_psd.eigenvalues_nonneg i) (Ne.symm hne)⟩
    have hrank_le : (mmseCovariance SigmaH Xtr).rank ≤ r := by
      let Dlam : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
      have hfac : mmseCovariance SigmaH Xtr =
          Uh * (Dlam * Uhᴴ * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * Uh * Dlam) * Uhᴴ := by
        rw [mmseCovariance_def]
        conv_lhs => enter [1, 1, 1]; rw [hSigma]
        conv_lhs => enter [2]; rw [hSigma]
        simp only [Dlam, Matrix.mul_assoc]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width Uh))
    exact (Finset.card_le_card hsub).trans (hcard_pos_eq.trans_le hrank_le)
  have hgrd_eq : InformationTheory.gaussianRateDistortion lam_hat Dq =
      R_ul - ecsqExcessRateBits r := by
    rw [← InformationTheory.gaussianRateDistortion_subtype_pos hChat_psd.eigenvalues_nonneg Dq,
      hDq_eq_sub]
    exact InformationTheory.gaussianRateDistortion_gaussianDistortionRate
      (fun i : ιPos ↦ i.2) hR_pos.le
  have hlog_pos : 0 ≤ Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) :=
    logb_two_ecsq_const_nonneg
  have hent_le : ecsqTotalEntropyBits hSigma_psd Xtr Dq ≤ R_ul := by
    calc
      ecsqTotalEntropyBits hSigma_psd Xtr Dq
          ≤ InformationTheory.gaussianRateDistortion lam_hat Dq +
              ((ecsqActiveCoords hSigma_psd Xtr Dq).card : ℝ) *
                Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) :=
            ecsqTotalEntropyBits_le hSigma_psd Xtr hDq_pos hDq_lt
      _ ≤ (R_ul - ecsqExcessRateBits r) +
            (r : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
            rw [hgrd_eq]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_act_le) hlog_pos) _
      _ = R_ul := by rw [ecsqExcessRateBits_def]; ring
  exact ⟨hDq_pos, hDq_lt, hent_le, by rw [ecsqDistortion_def, max_eq_right hR_pos.le]⟩

/-- Full-rank deterministic QSE scaling for `ecsqDistortion` at `R = uplinkBitBudget`:
when `r ≤ β_tr` and `((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`, `ecsqDistortion` scales as
`Θ(snrDL ^ (-ecsqQSE r β_tr β_fb))` with optimal QSE `ecsqQSE r β_tr β_fb = rdQSE r β_tr β_fb`. -/
theorem ecsqDistortion_scaling_of_posDef {M n r β_tr β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (hle : r ≤ β_tr) {κ : ℝ} (hκ : 0 < κ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (hfull : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    let hSigma_psd := posSemidef_spectral_cov hlam hSigma
    let d_ecsq : ℝ → ℝ := fun snrDL ↦
      ecsqDistortion r hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀) (uplinkBitBudget M κ β_fb snrDL)
    HasAsympScaling d_ecsq (fun snrDL ↦ snrDL ^ (-ecsqQSE r β_tr β_fb)) ∧
      HasQualityScalingExponent d_ecsq (ecsqQSE r β_tr β_fb) := by
  intro hSigma_psd d_ecsq
  have htr_pos : 0 < SigmaH.trace.re := by
    obtain ⟨_, _, hdist0⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma
      (0 : Matrix (Fin n) (Fin β_tr) ℂ)
    have h0_eq : mmseDistortion SigmaH (0 : Matrix (Fin n) (Fin β_tr) ℂ) = SigmaH.trace.re := by
      simp [mmseDistortion_def, mmseCovariance_def]
    rw [← h0_eq, hdist0, mmseGramMatrix_def]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one,
      Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨hmmse_asymp, _⟩ := mmseDistortion_scaling_of_posDef hr hUh hlam hSigma X₀ hfull
  obtain ⟨c₀, hc₀, hgrd_ge⟩ :=
    gaussianDistortionRate_mmseCovariance_ge_of_posDef hr hUh hlam hSigma X₀ hfull
  let g₁ : ℝ → ℝ := fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
  let g₂ : ℝ → ℝ := fun snrDL ↦
    InformationTheory.gaussianDistortionRate
      (mmseCovariance_posSemidef hSigma_psd
        ((Real.sqrt snrDL : ℂ) • X₀)).isHermitian.eigenvalues
      (max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r))
  have hex_nn : 0 ≤ ecsqExcessRateBits r :=
    mul_nonneg (Nat.cast_nonneg r) logb_two_ecsq_const_nonneg
  have hg₂_asymp : HasAsympScaling g₂ (fun snrDL ↦ snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))) := by
    have hC_pos : 0 < (2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ)) := by positivity
    have hbase := (hasAsympScaling_one_add_mul_rpow (mul_pos (Nat.cast_pos.mpr hM) hκ)
      ((β_fb : ℝ) / (r : ℝ))).const_mul (mul_pos (Nat.cast_pos.mpr hr) hc₀)
    obtain ⟨a₁, a₂, x₀, ha₁, ha₂, hx₀, hb⟩ := hbase
    let C_up := ((r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ))) /
      ((r : ℝ) * c₀) * a₂
    refine ⟨a₁, C_up, max x₀ 1, ha₁, by positivity, lt_of_lt_of_le hx₀ (le_max_left _ _),
      fun snrDL hsnr ↦ ?_⟩
    have hx₀_le : x₀ ≤ snrDL := le_trans (le_max_left _ _) hsnr
    have h1_le : 1 ≤ snrDL := le_trans (le_max_right _ _) hsnr
    have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le (by linarith))
    have hpow : (2 : ℝ) ^ (-uplinkBitBudget M κ β_fb snrDL / (r : ℝ)) =
        (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := by
      have hbase_pos : 0 < 1 + (M : ℝ) * κ * snrDL := by positivity
      have hexp_eq : -uplinkBitBudget M κ β_fb snrDL / (r : ℝ) =
          Real.logb 2 (1 + (M : ℝ) * κ * snrDL) * (-((β_fb : ℝ) / (r : ℝ))) := by
        rw [uplinkBitBudget_def, uplinkCapacity_def]; ring
      rw [hexp_eq, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hbase_pos]
    obtain ⟨hlo, hhi⟩ := hb snrDL hx₀_le
    constructor
    · have hmax_le : max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) ≤
          uplinkBitBudget M κ β_fb snrDL := max_le hbud_nn (by linarith)
      have hrpow_ge : (2 : ℝ) ^ (-uplinkBitBudget M κ β_fb snrDL / (r : ℝ)) ≤
          (2 : ℝ) ^ (-max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) / (r : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        exact div_le_div_of_nonneg_right (neg_le_neg hmax_le) (Nat.cast_nonneg r)
      calc
        a₁ * snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))
            ≤ (r : ℝ) * c₀ * (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := hlo
        _ = (r : ℝ) * c₀ * (2 : ℝ) ^ (-uplinkBitBudget M κ β_fb snrDL / (r : ℝ)) := by rw [hpow]
        _ ≤ (r : ℝ) * c₀ * (2 : ℝ) ^
              (-max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
        _ ≤ g₂ snrDL := hgrd_ge snrDL h1_le _ (le_max_left _ _)
    · have hup := gaussianDistortionRate_mmseCovariance_le hr hlam hSigma
        ((Real.sqrt snrDL : ℂ) • X₀) (le_max_left (0 : ℝ)
          (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r))
      have hmax_ge : uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r ≤
          max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) := le_max_right _ _
      have hrpow_le :
          (2 : ℝ) ^ (-max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) / (r : ℝ)) ≤
            (2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ)) *
              (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := by
        rw [← hpow, ← Real.rpow_add zero_lt_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : ecsqExcessRateBits r / (r : ℝ) + -uplinkBitBudget M κ β_fb snrDL / (r : ℝ) =
            -(uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) / (r : ℝ) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (neg_le_neg hmax_ge) (Nat.cast_nonneg r)
      have hpos_r : 0 < (r : ℝ) * c₀ := mul_pos (Nat.cast_pos.mpr hr) hc₀
      calc
        g₂ snrDL
            ≤ (r : ℝ) * SigmaH.trace.re *
                (2 : ℝ) ^ (-max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r) /
                  (r : ℝ)) := hup
        _ ≤ (r : ℝ) * SigmaH.trace.re * ((2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ)) *
              (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = ((r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ))) /
              ((r : ℝ) * c₀) *
              ((r : ℝ) * c₀ * (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ)))) := by
            field_simp [hpos_r.ne']
        _ ≤ ((r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (ecsqExcessRateBits r / (r : ℝ))) /
              ((r : ℝ) * c₀) * (a₂ * snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = C_up * snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) := by dsimp only [C_up]; ring
  have hg₁_asymp : HasAsympScaling g₁ (fun snrDL ↦ snrDL ^ (-1 : ℝ)) := by
    simpa only [Real.rpow_neg_one] using hmmse_asymp
  have hsum_asymp : HasAsympScaling d_ecsq (fun snrDL ↦ snrDL ^ (-min 1 ((β_fb : ℝ) / (r : ℝ)))) :=
    hg₁_asymp.min_rpow_neg hg₂_asymp
  have hasymp : HasAsympScaling d_ecsq (fun snrDL ↦ snrDL ^ (-ecsqQSE r β_tr β_fb)) := by
    simpa only [ecsqQSE, hle, ↓reduceIte] using hsum_asymp
  exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling hasymp⟩

/-- Rank-deficient training scaling for `ecsqDistortion`: whenever `β_tr < r`, for every
normalized pilot matrix `X₀`, `ecsqDistortion` scales as `Θ(1)` with QSE `0`. -/
theorem ecsqDistortion_scaling_of_lt {M n r β_tr β_fb : ℕ} (hr : 0 < r) (hlt : β_tr < r)
    {κ : ℝ} {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) :
    let hSigma_psd := posSemidef_spectral_cov hlam hSigma
    let d_ecsq : ℝ → ℝ := fun snrDL ↦
      ecsqDistortion r hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀) (uplinkBitBudget M κ β_fb snrDL)
    HasAsympScaling d_ecsq (fun _ ↦ 1) ∧ HasQualityScalingExponent d_ecsq 0 := by
  intro hSigma_psd d_ecsq
  have htr_nn : 0 ≤ SigmaH.trace.re := (Complex.nonneg_iff.mp hSigma_psd.trace_nonneg).1
  obtain ⟨hmmse_asymp, _⟩ := mmseDistortion_scaling_of_lt hr hlt hUh hlam hSigma X₀
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hb⟩ := hmmse_asymp
  have hasymp : HasAsympScaling d_ecsq (fun _ ↦ 1) := by
    refine ⟨c₁, c₂ + (r : ℝ) * SigmaH.trace.re, max x₀ 1, hc₁, by positivity,
      lt_of_lt_of_le hx₀ (le_max_left _ _), fun snrDL hsnr ↦ ?_⟩
    have hx₀_le : x₀ ≤ snrDL := le_trans (le_max_left _ _) hsnr
    let Xtr := (Real.sqrt snrDL : ℂ) • X₀
    let hChat_psd := mmseCovariance_posSemidef hSigma_psd Xtr
    let R_eff := max 0 (uplinkBitBudget M κ β_fb snrDL - ecsqExcessRateBits r)
    have hR_eff_nn : 0 ≤ R_eff := le_max_left _ _
    have hgrd_nn : 0 ≤ InformationTheory.gaussianDistortionRate
        hChat_psd.isHermitian.eigenvalues R_eff := by
      rw [InformationTheory.gaussianDistortionRate_def]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
      · exact Finset.sum_nonneg fun j _ ↦ le_min (Real.sInf_nonneg fun _ h ↦ h.1.le)
          (hChat_psd.eigenvalues_nonneg j)
    have hgrd_le : InformationTheory.gaussianDistortionRate
        hChat_psd.isHermitian.eigenvalues R_eff ≤ (r : ℝ) * SigmaH.trace.re := by
      have hup := gaussianDistortionRate_mmseCovariance_le hr hlam hSigma Xtr hR_eff_nn
      have hpow_le : (2 : ℝ) ^ (-R_eff / (r : ℝ)) ≤ 1 := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR_eff_nn) (Nat.cast_nonneg r))
      exact hup.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (mul_one _))
    obtain ⟨hlo, hhi⟩ := hb snrDL hx₀_le
    simp only [mul_one] at hlo hhi ⊢
    dsimp only [d_ecsq, ecsqDistortion]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [neg_zero, Real.rpow_zero] using hasymp

/-- **Proposition 1 & Remark 1 (`\label{prop:ecsq_alpha}`, `\label{remark:alpha_ECSQ}` —
One-Shot ECSQ Achieves the Optimal Rate-Distortion QSE, Wideband Isotropic Pilots)**:
for a rank-`r` MIMO-OFDM channel `SigmaH = Uh * diagonal lam * Uhᴴ` with `0 < M`, `0 < r`,
`0 < κ`, `Uhᴴ * Uh = 1`, and `∀ i, 0 < lam i`, under `isotropicPilotMeasure M N β_tr 1`, for
`a.e. X₀`, the ECSQ distortion curve `ecsqDistortion` at `uplinkBitBudget M κ β_fb snrDL` scales
as `Θ(snrDL ^ (-rdQSE r β_tr β_fb))` with QSE `ecsqQSE r β_tr β_fb = rdQSE r β_tr β_fb`, and
whenever `0 < β_fb` and `r ≤ β_tr` the ECSQ scheme is strictly rate-feasible
(`ecsqTotalEntropyBits ≤ uplinkBitBudget`) and attains channel MSE `ecsqDistortion` for all
sufficiently large `snrDL`. -/
theorem prop_ecsq_alpha {M N r β_tr β_fb : ℕ} (hM : 0 < M) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ)
    (μ : Fin (M * N) → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) :
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    let hSigma_psd := posSemidef_spectral_cov hlam (rfl : SigmaH = _)
    ∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1,
      let X₀' := X₀.submatrix e.symm id
      let d_ecsq : ℝ → ℝ := fun snrDL ↦
        ecsqDistortion r hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀') (uplinkBitBudget M κ β_fb snrDL)
      HasAsympScaling d_ecsq (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_ecsq (rdQSE r β_tr β_fb) ∧
        (r ≤ β_tr → 0 < β_fb → ∀ᶠ snrDL in Filter.atTop,
          let Xtr := (Real.sqrt snrDL : ℂ) • X₀'
          let R_ul := uplinkBitBudget M κ β_fb snrDL
          let Dq := InformationTheory.gaussianDistortionRate
            (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
            (R_ul - ecsqExcessRateBits r)
          ecsqTotalEntropyBits hSigma_psd Xtr Dq ≤ R_ul ∧
            ∫ q : ((Fin (M * N) → ℂ) × (Fin β_tr → ℂ)) × ℝ,
                ∑ i : Fin (M * N),
                  ‖q.1.1 i - ecsqQuantizedEstimate μ hSigma_psd Xtr Dq
                    (mmseEstimate μ SigmaH Xtr q.1.2) q.2 i‖ ^ 2
                ∂((channelPilotJointMeasure μ SigmaH Xtr).prod
                  (InformationTheory.zivDitherMeasure (ecsqStepSize hSigma_psd Xtr Dq))) =
              d_ecsq snrDL) := by
  intro e Uh' SigmaH hSigma_psd
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    have hconj : Uh'ᴴ * Uh' = Uhᴴ * Uh := by
      ext i j
      simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
    exact hconj.trans hUh
  by_cases hle : r ≤ β_tr
  · have hUh_pos : (Uhᴴ * Uh).PosDef := by rw [hUh]; exact Matrix.PosDef.one
    filter_upwards [ae_posDef_isotropicPilotMeasure Uh hUh_pos hle] with X₀ hPos
    have hPos' : ((Uh'ᴴ * X₀.submatrix e.symm id) *
        (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ).PosDef := by
      have heq : (Uh'ᴴ * X₀.submatrix e.symm id) * (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ =
          (Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ := by
        have hmul : Uh'ᴴ * X₀.submatrix e.symm id = Uhᴴ * X₀ := by
          ext i j
          simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
            id_eq]
          exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
        rw [hmul]
      rwa [heq]
    obtain ⟨hasymp, hqse⟩ :=
      ecsqDistortion_scaling_of_posDef hM hr hle hκ hUh' hlam (rfl : SigmaH = _) _ hPos'
    refine ⟨hasymp, hqse, fun _ hβfb ↦ ?_⟩
    have htend : Filter.Tendsto (fun snrDL ↦ uplinkBitBudget M κ β_fb snrDL)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hβfb) (tendsto_uplinkCapacity_atTop hM hκ)
    obtain ⟨c₀, hc₀, hgrd_ge⟩ :=
      gaussianDistortionRate_mmseCovariance_ge_of_posDef hr hUh' hlam (rfl : SigmaH = _) _ hPos'
    filter_upwards [htend.eventually_gt_atTop (ecsqExcessRateBits r),
      Filter.eventually_ge_atTop (1 : ℝ)] with snrDL hR_gt hsnr1
    have hChat_tr_pos : 0 < (mmseCovariance SigmaH ((Real.sqrt snrDL : ℂ) •
        X₀.submatrix e.symm id)).trace.re := by
      have hge := hgrd_ge snrDL hsnr1 0 le_rfl
      rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl] at hge
      have hChat_psd := mmseCovariance_posSemidef hSigma_psd
        ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id)
      have hsum_eq : (∑ i : Fin (M * N), max 0 (hChat_psd.isHermitian.eigenvalues i)) =
          (mmseCovariance SigmaH ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id)).trace.re := by
        have h1 : (∑ i : Fin (M * N), max 0 (hChat_psd.isHermitian.eigenvalues i)) =
            ∑ i : Fin (M * N), hChat_psd.isHermitian.eigenvalues i :=
          Finset.sum_congr rfl fun i _ ↦ max_eq_right (hChat_psd.eigenvalues_nonneg i)
        rw [h1]
        exact sum_eigenvalues_eq_trace_re hChat_psd
      rw [hsum_eq] at hge
      have hpos_lhs : 0 < (r : ℝ) * c₀ * (2 : ℝ) ^ (-(0 : ℝ) / (r : ℝ)) := by positivity
      linarith
    obtain ⟨hDq0, hDq_lt, hent_le, hmse_eq⟩ :=
      ecsq_feasible_at_budget hlam (rfl : SigmaH = _) _ hR_gt hChat_tr_pos
    exact ⟨hent_le,
      (ecsqExpectedChannelMSE_eq μ hSigma_psd _ hDq0 hDq_lt).trans hmse_eq⟩
  · refine ae_of_all _ fun X₀ ↦ ?_
    obtain ⟨hasymp, hqse⟩ :=
      ecsqDistortion_scaling_of_lt (M := M) (β_fb := β_fb) (κ := κ) hr (Nat.lt_of_not_le hle)
        hUh' hlam (rfl : SigmaH = _) (X₀.submatrix e.symm id)
    exact ⟨by simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hasymp,
      by simpa only [rdQSE_def, hle, ↓reduceIte] using hqse, fun h ↦ absurd h hle⟩

/-- **Frequency-Selective OFDM ECSQ Optimal QSE**: under `ofdmPilotMeasure M N T_p NpSet 1` with
`0 < M`, `0 < r`, `0 < κ`, `Uhᴴ * Uh = 1`, and multi-subcarrier pilot observability
`r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh`, one-shot ECSQ achieves
the optimal QSE `rdQSE r (Fintype.card ↥NpSet * T_p) β_fb` almost surely without requiring
`r ≤ T_p`, and eventually satisfies `ecsqTotalEntropyBits ≤ uplinkBitBudget` with exact Ziv-dither
MSE `d_ecsq snrDL` when `r ≤ β_tr` and `0 < β_fb`. -/
theorem prop_ecsq_alpha_ofdm {M N T_p r β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (NpSet : Finset (Fin N)) {κ : ℝ} (hκ : 0 < κ) (μ : Fin (M * N) → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    (hObs : r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh) :
    let β_tr := Fintype.card ↥NpSet * T_p
    let e := channelIndexEquivFin M N
    let eCol := ofdmPilotEquivFin NpSet T_p
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    let hSigma_psd := posSemidef_spectral_cov hlam (rfl : SigmaH = _)
    ∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      let d_ecsq : ℝ → ℝ := fun snrDL ↦
        ecsqDistortion r hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀) (uplinkBitBudget M κ β_fb snrDL)
      HasAsympScaling d_ecsq (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_ecsq (rdQSE r β_tr β_fb) ∧
        (r ≤ β_tr → 0 < β_fb → ∀ᶠ snrDL in Filter.atTop,
          let Xtr := (Real.sqrt snrDL : ℂ) • X₀
          let R_ul := uplinkBitBudget M κ β_fb snrDL
          let Dq := InformationTheory.gaussianDistortionRate
            (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
            (R_ul - ecsqExcessRateBits r)
          ecsqTotalEntropyBits hSigma_psd Xtr Dq ≤ R_ul ∧
            ∫ q : ((Fin (M * N) → ℂ) × (Fin β_tr → ℂ)) × ℝ,
                ∑ i : Fin (M * N),
                  ‖q.1.1 i - ecsqQuantizedEstimate μ hSigma_psd Xtr Dq
                    (mmseEstimate μ SigmaH Xtr q.1.2) q.2 i‖ ^ 2
                ∂((channelPilotJointMeasure μ SigmaH Xtr).prod
                  (InformationTheory.zivDitherMeasure (ecsqStepSize hSigma_psd Xtr Dq))) =
              d_ecsq snrDL) := by
  intro β_tr e eCol Uh' SigmaH hSigma_psd
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    have hconj : Uh'ᴴ * Uh' = Uhᴴ * Uh := by
      ext i j
      simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
    exact hconj.trans hUh
  by_cases hle : r ≤ β_tr
  · filter_upwards [ae_posDef_ofdmPilotMeasure NpSet Uh (hObs hle)] with Xsub hPos
    let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
      (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
    have hPos' : ((Uh'ᴴ * X₀) * (Uh'ᴴ * X₀)ᴴ).PosDef := by
      have heq : (Uh'ᴴ * X₀) * (Uh'ᴴ * X₀)ᴴ =
          (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ := by
        have hmul : Uh'ᴴ * X₀ =
            (Uhᴴ * ofdmTrainingMatrix NpSet Xsub).submatrix id eCol.symm := by
          ext i j
          simp only [Uh', X₀, e, eCol, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.submatrix_apply, id_eq]
          exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
        rw [hmul]
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv (ofdmPilotEquivFin NpSet T_p).symm _ _ fun _ ↦ rfl
      rwa [heq]
    obtain ⟨hasymp, hqse⟩ :=
      ecsqDistortion_scaling_of_posDef hM hr hle hκ hUh' hlam (rfl : SigmaH = _) X₀ hPos'
    refine ⟨hasymp, hqse, fun _ hβfb ↦ ?_⟩
    have htend : Filter.Tendsto (fun snrDL ↦ uplinkBitBudget M κ β_fb snrDL)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hβfb) (tendsto_uplinkCapacity_atTop hM hκ)
    obtain ⟨c₀, hc₀, hgrd_ge⟩ :=
      gaussianDistortionRate_mmseCovariance_ge_of_posDef hr hUh' hlam (rfl : SigmaH = _) X₀ hPos'
    filter_upwards [htend.eventually_gt_atTop (ecsqExcessRateBits r),
      Filter.eventually_ge_atTop (1 : ℝ)] with snrDL hR_gt hsnr1
    have hChat_tr_pos :
        0 < (mmseCovariance SigmaH ((Real.sqrt snrDL : ℂ) • X₀)).trace.re := by
      have hge := hgrd_ge snrDL hsnr1 0 le_rfl
      rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl] at hge
      have hChat_psd := mmseCovariance_posSemidef hSigma_psd ((Real.sqrt snrDL : ℂ) • X₀)
      have hsum_eq : (∑ i : Fin (M * N), max 0 (hChat_psd.isHermitian.eigenvalues i)) =
          (mmseCovariance SigmaH ((Real.sqrt snrDL : ℂ) • X₀)).trace.re := by
        have h1 : (∑ i : Fin (M * N), max 0 (hChat_psd.isHermitian.eigenvalues i)) =
            ∑ i : Fin (M * N), hChat_psd.isHermitian.eigenvalues i :=
          Finset.sum_congr rfl fun i _ ↦ max_eq_right (hChat_psd.eigenvalues_nonneg i)
        rw [h1]
        exact sum_eigenvalues_eq_trace_re hChat_psd
      rw [hsum_eq] at hge
      have hpos_lhs : 0 < (r : ℝ) * c₀ * (2 : ℝ) ^ (-(0 : ℝ) / (r : ℝ)) := by positivity
      linarith
    obtain ⟨hDq0, hDq_lt, hent_le, hmse_eq⟩ :=
      ecsq_feasible_at_budget hlam (rfl : SigmaH = _) _ hR_gt hChat_tr_pos
    exact ⟨hent_le,
      (ecsqExpectedChannelMSE_eq μ hSigma_psd _ hDq0 hDq_lt).trans hmse_eq⟩
  · refine ae_of_all _ fun Xsub ↦ ?_
    obtain ⟨hasymp, hqse⟩ := ecsqDistortion_scaling_of_lt (M := M) (β_fb := β_fb) (κ := κ) hr
      (Nat.lt_of_not_le hle) hUh' hlam (rfl : SigmaH = _)
      ((ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)
    exact ⟨by simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hasymp,
      by simpa only [rdQSE_def, hle, ↓reduceIte] using hqse, fun h ↦ absurd h hle⟩

end Papers.arxiv_2207_10591

end
