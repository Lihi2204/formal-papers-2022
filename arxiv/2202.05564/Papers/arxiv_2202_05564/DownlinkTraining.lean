module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, Yandi Cao, Weidong
   Li, David Gesbert, "A Partial Reciprocity-based Channel Prediction Framework for FDD Massive
   MIMO with High Mobility", arXiv:2202.05564 (v1), https://arxiv.org/abs/2202.05564, DOI:
   https://doi.org/10.1109/TWC.2022.3178499. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05564.AngleDelayDFT
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Downlink JADD Pilot Precoding, Channel Reconstruction, and Noise Analysis

Formalizes the downlink (DL) basis matrix `D`, the Doppler matrix `E(t)`, the joint angle-delay
and Doppler (JADD) precoding matrix `F(t)`, least-squares amplitude estimation and channel
reconstruction, the Appendix B Frobenius norm identity without off-diagonal column orthogonality,
the complex circular Gaussian noise expectation via
`TauCeti.Probability.properComplexGaussianMeasure`, and the feedback overhead reduction from
Sections 4.2, 5.1, 5.2, and Appendix B of `arXiv:2202.05564v1`.

## Main declarations

- `Papers.arxiv_2202_05564.dlBasisMatrix`,
  `Papers.arxiv_2202_05564.dlBasisMatrixFromGrid`, `dlBasisMatrixFromGrid_col_normSq`.
- `Papers.arxiv_2202_05564.dlDopplerMatrix`, `dlDopplerMatrix_mul_conjTranspose`,
  `pinv_dlDopplerMatrix`, `dlDopplerMatrix_add`.
- `pinv_transpose`, `Papers.arxiv_2202_05564.jaddPrecoder`,
  `jaddPrecoder_eq_pinv_transpose_mul`, `jaddPrecoder_transpose_eq_pinv`,
  `jaddPrecoder_mul_pilot_vecMul`, `Papers.arxiv_2202_05564.dlAmplitudeEstimate`,
  `Papers.arxiv_2202_05564.dlChannelPredictFirst`,
  `Papers.arxiv_2202_05564.dlChannelPredictSecond`.
- `pinv_mul_dlDopplerMatrix`, `mul_dlDopplerMatrix_mul_pinv`, `pinv_transpose_mul_pinv_mul_self`,
  `jadd_received_reconstruction`, `jadd_precoded_received_reconstruction`,
  `jadd_exact_recovery`, `jadd_precoded_exact_recovery`,
  `dlDopplerMatrix_mul_pinv_mul_ne`, `dlDopplerMatrix_time_mismatch_witness`.
- `frobenius_normSq_dlBasis_doppler_pinvS`,
  `frobenius_normSq_dlBasisFromGrid_doppler_pinvS`.
- `integral_normSq_mulVec_complexGaussian`, `integral_normSq_dlChannelPredictSecond`,
  `integral_normSq_dlChannelPredict_error`.
- `Papers.arxiv_2202_05564.jaddFeedbackOverhead`, `jaddFeedbackOverhead_le_mul`,
  `sec52_complexity_summand_dominates_sparse`.

## Source correspondence

- Section 4.2, `\eqref{dl reconstruct channel}`–`\eqref{dl parameter estimate}` (`bare_jrnl.tex`,
  lines 621–729): `dlBasisMatrix`, `dlBasisMatrixFromGrid`, `dlDopplerMatrix`, `jaddPrecoder`,
  `jaddPrecoder_mul_pilot_vecMul`, `dlAmplitudeEstimate`, `jadd_received_reconstruction`,
  `jadd_precoded_received_reconstruction`, `jadd_exact_recovery`, `jadd_precoded_exact_recovery`.
- Section 5.1, `\eqref{dl channel prediction first part}`–
  `\eqref{dl channel prediction second part}` and Theorem `\ref{Theorem Ns}` (lines 745–760):
  `dlChannelPredictFirst`, `dlChannelPredictSecond`, `pinv_mul_dlDopplerMatrix`,
  `mul_dlDopplerMatrix_mul_pinv`, `integral_normSq_dlChannelPredictSecond`,
  `integral_normSq_dlChannelPredict_error`.
- Section 5.2 (lines 795–801): `sec52_complexity_summand_dominates_sparse`,
  `jaddFeedbackOverhead`, `jaddFeedbackOverhead_le_mul`.
- Appendix B, `\eqref{appendxi dl prediction deduce form for part two}`–
  `\eqref{lemma 2 C*E*S final}` (lines 984–1067): `frobenius_normSq_dlBasis_doppler_pinvS`
  (proved directly via cyclic trace without invoking Lemma `\ref{lemma digonal}` for `i ≠ j`).

## Formalization Notes

Case-1 discrepancies documented and resolved in this module:
- Section 4.2 / Section 5.1 (`bare_jrnl.tex:724-748`): estimating `â^d` at pilot time `t` via
  `(Sᵀ E(t)† E(t))† ỹ^d(t)ᵀ` and predicting at `t_p = t + T_d` gives exact recovery for
  arbitrary `D` of full column rank whenever `T_d = 0` or `M = 1`, whereas for `M ≥ 2`, `T_d > 0`,
  and distinct Doppler shifts, `E(t + T_d) (E(t)† E(t)) ≠ E(t + T_d)` in general
  (`dlDopplerMatrix_mul_pinv_mul_ne`, `dlDopplerMatrix_time_mismatch_witness`).
- Appendix B, Lemma `\ref{lemma digonal}` (`bare_jrnl.tex:1025-1057`): the off-diagonal claim
  `d_iᴴ d_j = 0` (`i ≠ j`) is unnecessary for Eq. `\eqref{lemma 2 C*E*S final}`;
  `frobenius_normSq_dlBasis_doppler_pinvS` establishes the exact Frobenius norm `N_s * M` using
  only unit-norm columns of `D`, `E(t_p) E(t_p)ᴴ = M I`, and unitarity of `S`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2202_05564

open MeasureTheory ProbabilityTheory

private lemma star_exp_I_mul_ofReal_self' (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

private lemma exp_I_mul_ofReal_mul_star_self (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [mul_comm]
  exact star_exp_I_mul_ofReal_self' r

private lemma star_mul_self_eq_ofReal_normSq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-! ### 1. Downlink Basis Matrix `D` and Doppler Matrix `E(t)` -/

/-- Downlink angle-delay basis matrix `D ∈ ℂ^{N_f N_t × N_s}` assembled from `N_s` columns
`d_1, …, d_{N_s}`. -/
def dlBasisMatrix (N_f N_h N_v N_s : ℕ)
    (cols : Fin N_s → Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    Matrix (Fin N_f × (Fin N_h × Fin N_v)) (Fin N_s) ℂ :=
  Matrix.of fun r j ↦ cols j r

/-- Definitional expansion of `dlBasisMatrix`. -/
theorem dlBasisMatrix_def (N_f N_h N_v N_s : ℕ)
    (cols : Fin N_s → Fin N_f × (Fin N_h × Fin N_v) → ℂ) :
    dlBasisMatrix N_f N_h N_v N_s cols = Matrix.of fun r j ↦ cols j r := by rfl

/-- Entrywise evaluation of `dlBasisMatrix`. -/
@[simp, grind =]
theorem dlBasisMatrix_apply (N_f N_h N_v N_s : ℕ)
    (cols : Fin N_s → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (r : Fin N_f × (Fin N_h × Fin N_v)) (j : Fin N_s) :
    dlBasisMatrix N_f N_h N_v N_s cols r j = cols j r := by rfl

/-- Downlink angle-delay basis matrix `D` constructed from `N_s` rotated DFT grid columns
`dlBasisFromUlVec` evaluated on `angleDelayCol`. -/
noncomputable def dlBasisMatrixFromGrid (N_f N_h N_v N_s : ℕ) (lh lv fU fD c : ℝ)
    (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v)) (θ φ : Fin N_s → ℝ) :
    Matrix (Fin N_f × (Fin N_h × Fin N_v)) (Fin N_s) ℂ :=
  dlBasisMatrix N_f N_h N_v N_s fun j ↦
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c (θ j) (φ j) (angleDelayCol N_f N_h N_v (idx j))

/-- Definitional expansion of `dlBasisMatrixFromGrid`. -/
theorem dlBasisMatrixFromGrid_def (N_f N_h N_v N_s : ℕ) (lh lv fU fD c : ℝ)
    (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v)) (θ φ : Fin N_s → ℝ) :
    dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ =
      dlBasisMatrix N_f N_h N_v N_s fun j ↦
        dlBasisFromUlVec N_f N_h N_v lh lv fU fD c (θ j) (φ j)
          (angleDelayCol N_f N_h N_v (idx j)) := by rfl

/-- Entrywise evaluation of `dlBasisMatrixFromGrid`. -/
@[simp, grind =]
theorem dlBasisMatrixFromGrid_apply (N_f N_h N_v N_s : ℕ) (lh lv fU fD c : ℝ)
    (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v)) (θ φ : Fin N_s → ℝ)
    (r : Fin N_f × (Fin N_h × Fin N_v)) (j : Fin N_s) :
    dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ r j =
      dlBasisFromUlVec N_f N_h N_v lh lv fU fD c (θ j) (φ j)
        (angleDelayCol N_f N_h N_v (idx j)) r := by rfl

/-- Every column of `dlBasisMatrixFromGrid` has unit Euclidean norm. -/
theorem dlBasisMatrixFromGrid_sum_normSq_col (N_f N_h N_v N_s : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] (lh lv fU fD c : ℝ)
    (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v)) (θ φ : Fin N_s → ℝ) (j : Fin N_s) :
    ∑ r : Fin N_f × (Fin N_h × Fin N_v),
        ‖dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ r j‖ ^ 2 = 1 := by
  simp only [dlBasisMatrixFromGrid_apply]
  exact unit_norm_dlBasisFromUlVec N_f N_h N_v lh lv fU fD c (θ j) (φ j) (idx j)

/-- Diagonal Gram entry `(Dᴴ * D) j j = 1` for `dlBasisMatrixFromGrid`. -/
theorem dlBasisMatrixFromGrid_col_normSq (N_f N_h N_v N_s : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v] (lh lv fU fD c : ℝ)
    (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v)) (θ φ : Fin N_s → ℝ) (j : Fin N_s) :
    ((dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ)ᴴ *
        dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ) j j = 1 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_mul_self_eq_ofReal_normSq]
  rw [← Complex.ofReal_sum, dlBasisMatrixFromGrid_sum_normSq_col]
  simp

/-- Block-diagonal downlink Doppler matrix `E(t) ∈ ℂ^{N_s × N_s M}` whose `j`-th block row is
`[exp(i w^d_0(j) t), …, exp(i w^d_{M-1}(j) t)]`. -/
noncomputable def dlDopplerMatrix (N_s M : ℕ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    Matrix (Fin N_s) (Fin N_s × Fin M) ℂ :=
  Matrix.of fun j km ↦
    if j = km.1 then Complex.exp (Complex.I * ((wD j km.2 * t : ℝ) : ℂ)) else 0

/-- Definitional expansion of `dlDopplerMatrix`. -/
theorem dlDopplerMatrix_def (N_s M : ℕ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    dlDopplerMatrix N_s M wD t =
      Matrix.of fun j km ↦
        if j = km.1 then Complex.exp (Complex.I * ((wD j km.2 * t : ℝ) : ℂ)) else 0 := by rfl

/-- Entrywise evaluation of `dlDopplerMatrix`. -/
@[simp, grind =]
theorem dlDopplerMatrix_apply (N_s M : ℕ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ)
    (j : Fin N_s) (km : Fin N_s × Fin M) :
    dlDopplerMatrix N_s M wD t j km =
      if j = km.1 then Complex.exp (Complex.I * ((wD j km.2 * t : ℝ) : ℂ)) else 0 := by rfl

/-- Row orthogonality of the Doppler matrix: `E(t) * E(t)ᴴ = M • I_{N_s}`. -/
@[simp]
theorem dlDopplerMatrix_mul_conjTranspose (N_s M : ℕ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    dlDopplerMatrix N_s M wD t * (dlDopplerMatrix N_s M wD t)ᴴ = (M : ℂ) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, dlDopplerMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    calc
      ∑ k : Fin N_s, ∑ m : Fin M,
          (if i = k then Complex.exp (Complex.I * ((wD i m * t : ℝ) : ℂ)) else 0) *
            star (if i = k then Complex.exp (Complex.I * ((wD i m * t : ℝ) : ℂ)) else 0)
        = ∑ m : Fin M,
            Complex.exp (Complex.I * ((wD i m * t : ℝ) : ℂ)) *
              star (Complex.exp (Complex.I * ((wD i m * t : ℝ) : ℂ))) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki
              simp [Ne.symm hki]
            · simp
      _ = ∑ _m : Fin M, (1 : ℂ) :=
          Finset.sum_congr rfl fun m _ ↦ exp_I_mul_ofReal_mul_star_self _
      _ = (M : ℂ) := by simp
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h ↦ hij (hik.trans h.symm)
      simp [hik, hjk]
    · simp [hik]

/-- Closed-form Moore–Penrose pseudoinverse of the Doppler matrix when `0 < M`:
`E(t)† = M⁻¹ E(t)ᴴ`. -/
theorem pinv_dlDopplerMatrix (N_s M : ℕ) (hM : 0 < M) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    (dlDopplerMatrix N_s M wD t).pinv =
      ((M : ℂ)⁻¹) • (dlDopplerMatrix N_s M wD t)ᴴ := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  let E := dlDopplerMatrix N_s M wD t
  have hEE : E * ((M : ℂ)⁻¹ • Eᴴ) = 1 := by
    rw [Matrix.mul_smul, dlDopplerMatrix_mul_conjTranspose, smul_smul, inv_mul_cancel₀ hMc,
      one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEE, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hEE, Matrix.mul_one]
  · rw [hEE]
    exact Matrix.isHermitian_one
  · rw [Matrix.smul_mul]
    exact (Matrix.isHermitian_conjTranspose_mul_self E).smul (by simp : IsSelfAdjoint (M : ℂ)⁻¹)

/-- Right inverse identity `E(t) * E(t)† = I_{N_s}` when `0 < M`. -/
@[simp]
theorem dlDopplerMatrix_mul_pinv (N_s M : ℕ) (hM : 0 < M) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    dlDopplerMatrix N_s M wD t * (dlDopplerMatrix N_s M wD t).pinv = 1 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [pinv_dlDopplerMatrix N_s M hM, Matrix.mul_smul, dlDopplerMatrix_mul_conjTranspose, smul_smul,
    inv_mul_cancel₀ hMc, one_smul]

/-- Time-shift factorization `E(t + Δt) = E(t) * diag(exp(i w^d_m(k) Δt))`. -/
theorem dlDopplerMatrix_add (N_s M : ℕ) (wD : Fin N_s → Fin M → ℝ) (t Δt : ℝ) :
    dlDopplerMatrix N_s M wD (t + Δt) =
      dlDopplerMatrix N_s M wD t *
        Matrix.diagonal (fun km : Fin N_s × Fin M ↦
          Complex.exp (Complex.I * ((wD km.1 km.2 * Δt : ℝ) : ℂ))) := by
  ext j km
  rw [Matrix.mul_diagonal, dlDopplerMatrix_apply, dlDopplerMatrix_apply]
  split_ifs with hjk
  · subst hjk
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [zero_mul]

/-- When `M = 1`, `E(t)† * E(t) = I_{N_s × 1}` (hence `E(t)` is unitary). -/
theorem pinv_dlDopplerMatrix_mul_self_of_one (N_s : ℕ) (wD : Fin N_s → Fin 1 → ℝ) (t : ℝ) :
    (dlDopplerMatrix N_s 1 wD t).pinv * dlDopplerMatrix N_s 1 wD t = 1 := by
  rw [pinv_dlDopplerMatrix N_s 1 Nat.one_pos]
  simp only [Nat.cast_one, inv_one, one_smul]
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  fin_cases m₁
  fin_cases m₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, dlDopplerMatrix_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte]
      exact star_exp_I_mul_ofReal_self' _
    · intro j _ hjk
      simp [hjk]
    · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Prod.fst h)))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k₁
    · simp [hjk, hk]
    · simp [hjk]

/-! ### 2. JADD Precoder, Amplitude Estimation, Reconstruction, and Time-Index Erratum -/

private lemma isHermitian_transpose_iff {p : Type*} (M : Matrix p p ℂ) :
    Mᵀ.IsHermitian ↔ M.IsHermitian := by
  constructor <;> intro h <;> ext i j
  · simpa using congrFun (congrFun h j) i
  · simpa using congrFun (congrFun h j) i

/-- Transposition commutes with the Moore–Penrose pseudoinverse over `ℂ`: `(Aᵀ)† = (A†)ᵀ`. -/
theorem pinv_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    Aᵀ.pinv = A.pinvᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have h1 : Aᵀ * A.pinvᵀ * Aᵀ = Aᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self]
  have h2 : A.pinvᵀ * Aᵀ * A.pinvᵀ = A.pinvᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, isHermitian_transpose_iff]
    exact Matrix.isHermitian_pinv_mul A
  · rw [← Matrix.transpose_mul, isHermitian_transpose_iff]
    exact Matrix.isHermitian_mul_pinv A

/-- JADD downlink pilot precoding matrix `F(t) = (Dᵀ)† * (E(t)ᵀ)†`. -/
noncomputable def jaddPrecoder {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) : Matrix m k ℂ :=
  Dᵀ.pinv * Eᵀ.pinv

/-- Definitional expansion of `jaddPrecoder`. -/
theorem jaddPrecoder_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) :
    jaddPrecoder D E = Dᵀ.pinv * Eᵀ.pinv := by rfl

/-- Evaluation of `jaddPrecoder` as `(Dᵀ)† * (Eᵀ)†`. -/
@[simp, grind =]
theorem jaddPrecoder_apply {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) (i : m) (j : k) :
    jaddPrecoder D E i j = (Dᵀ.pinv * Eᵀ.pinv) i j := by rfl

/-- `jaddPrecoder` equals `(D†)ᵀ * (E†)ᵀ`. -/
theorem jaddPrecoder_eq_pinv_transpose_mul {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) :
    jaddPrecoder D E = D.pinvᵀ * E.pinvᵀ := by
  rw [jaddPrecoder_def, pinv_transpose, pinv_transpose]

/-- Least-squares downlink amplitude estimate `â^d = (Sᵀ (E† E))† y`. -/
noncomputable def dlAmplitudeEstimate {n k τ : Type*} [Fintype n] [Fintype k] [Fintype τ]
    (S : Matrix k τ ℂ) (E : Matrix n k ℂ) (y : τ → ℂ) : k → ℂ :=
  (Sᵀ * (E.pinv * E)).pinv *ᵥ y

/-- Definitional expansion of `dlAmplitudeEstimate`. -/
theorem dlAmplitudeEstimate_def {n k τ : Type*} [Fintype n] [Fintype k] [Fintype τ]
    (S : Matrix k τ ℂ) (E : Matrix n k ℂ) (y : τ → ℂ) :
    dlAmplitudeEstimate S E y = (Sᵀ * (E.pinv * E)).pinv *ᵥ y := by rfl

/-- Signal projection component `h̃₁^d(t_p) = (D E) (D E)† h` of reconstructed DL CSI. -/
noncomputable def dlChannelPredictFirst {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) (h : m → ℂ) : m → ℂ :=
  (D * E) *ᵥ ((D * E).pinv *ᵥ h)

/-- Definitional expansion of `dlChannelPredictFirst`. -/
theorem dlChannelPredictFirst_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (D : Matrix m n ℂ) (E : Matrix n k ℂ) (h : m → ℂ) :
    dlChannelPredictFirst D E h = (D * E) *ᵥ ((D * E).pinv *ᵥ h) := by rfl

/-- Noise component `h̃₂^d(t_p) = (D E) (S†)ᵀ n` of reconstructed DL CSI. -/
noncomputable def dlChannelPredictSecond {m n k τ : Type*} [Fintype n] [Fintype k]
    [Fintype τ] (D : Matrix m n ℂ) (E : Matrix n k ℂ) (S : Matrix k τ ℂ) (noise : τ → ℂ) :
    m → ℂ :=
  (D * E) *ᵥ (S.pinvᵀ *ᵥ noise)

/-- Definitional expansion of `dlChannelPredictSecond`. -/
theorem dlChannelPredictSecond_def {m n k τ : Type*} [Fintype n] [Fintype k]
    [Fintype τ] (D : Matrix m n ℂ) (E : Matrix n k ℂ) (S : Matrix k τ ℂ) (noise : τ → ℂ) :
    dlChannelPredictSecond D E S noise = (D * E) *ᵥ (S.pinvᵀ *ᵥ noise) := by rfl

/-- **Unconditional Eq. (745) reverse-order law**: for ANY `D` and `0 < M`,
`(D * E(t_p))† = E(t_p)† * D†`. -/
theorem pinv_mul_dlDopplerMatrix {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ) :
    (D * dlDopplerMatrix N_s M wD t_p).pinv =
      (dlDopplerMatrix N_s M wD t_p).pinv * D.pinv := by
  let E := dlDopplerMatrix N_s M wD t_p
  have hEE : E * E.pinv = 1 := dlDopplerMatrix_mul_pinv N_s M hM wD t_p
  have hEpinv : E.pinv = ((M : ℂ)⁻¹) • Eᴴ := pinv_dlDopplerMatrix N_s M hM wD t_p
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (D * E) * (E.pinv * D.pinv) * (D * E)
        = D * (E * E.pinv) * D.pinv * D * E := by simp only [Matrix.mul_assoc]
      _ = (D * D.pinv * D) * E := by simp only [hEE, Matrix.mul_one, Matrix.mul_assoc]
      _ = D * E := by rw [Matrix.mul_pinv_mul_self]
  · calc (E.pinv * D.pinv) * (D * E) * (E.pinv * D.pinv)
        = E.pinv * D.pinv * D * (E * E.pinv) * D.pinv := by simp only [Matrix.mul_assoc]
      _ = E.pinv * (D.pinv * D * D.pinv) := by simp only [hEE, Matrix.mul_one, Matrix.mul_assoc]
      _ = E.pinv * D.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have h3 : (D * E) * (E.pinv * D.pinv) = D * D.pinv := calc
      (D * E) * (E.pinv * D.pinv) = D * (E * E.pinv) * D.pinv := by simp only [Matrix.mul_assoc]
      _ = D * D.pinv := by rw [hEE, Matrix.mul_one]
    rw [h3]
    exact Matrix.isHermitian_mul_pinv D
  · rw [Matrix.IsHermitian]
    have hD : (D.pinv * D)ᴴ = D.pinv * D := (Matrix.isHermitian_pinv_mul D).eq
    have hEpinv_conj : (E.pinv)ᴴ = ((M : ℂ)⁻¹) • E := by
      rw [hEpinv, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
      simp [star_inv₀]
    have hE_conj : Eᴴ = (M : ℂ) • E.pinv := by
      rw [hEpinv, smul_smul, mul_inv_cancel₀ hMc, one_smul]
    calc (E.pinv * D.pinv * (D * E))ᴴ
        = (E.pinv * (D.pinv * D * E))ᴴ := by simp only [Matrix.mul_assoc]
      _ = (D.pinv * D * E)ᴴ * (E.pinv)ᴴ := Matrix.conjTranspose_mul _ _
      _ = (Eᴴ * (D.pinv * D)ᴴ) * (E.pinv)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = (((M : ℂ) • E.pinv) * (D.pinv * D)) * (((M : ℂ)⁻¹) • E) := by
            rw [hD, hE_conj, hEpinv_conj]
      _ = ((M : ℂ)⁻¹ * (M : ℂ)) • (E.pinv * (D.pinv * D) * E) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      _ = E.pinv * D.pinv * (D * E) := by
            rw [inv_mul_cancel₀ hMc, one_smul]
            simp only [Matrix.mul_assoc]

/-- **Unconditional Eq. (745) projector identity**: for ANY `D` and `0 < M`,
`(D * E(t_p)) * (D * E(t_p))† = D * D†`. -/
theorem mul_dlDopplerMatrix_mul_pinv {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ) :
    (D * dlDopplerMatrix N_s M wD t_p) * (D * dlDopplerMatrix N_s M wD t_p).pinv =
      D * D.pinv := by
  rw [pinv_mul_dlDopplerMatrix hM, Matrix.mul_assoc, ← Matrix.mul_assoc (dlDopplerMatrix _ _ _ _),
    dlDopplerMatrix_mul_pinv N_s M hM, Matrix.one_mul]

/-- Transpose of `jaddPrecoder D E(t)` equals `(D * E(t))†` whenever `0 < M`. -/
theorem jaddPrecoder_transpose_eq_pinv {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ) :
    (jaddPrecoder D (dlDopplerMatrix N_s M wD t))ᵀ =
      (D * dlDopplerMatrix N_s M wD t).pinv := by
  rw [jaddPrecoder_eq_pinv_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, pinv_mul_dlDopplerMatrix hM]

/-- Transposing the JADD precoded received pilot model `y^d(t) = h^d(t)^T F(t) S + n(t)`
(Eq. (702)) yields `(Sᵀ * (D * E(t))†) *ᵥ h_t + n` whenever `0 < M`. -/
theorem jaddPrecoder_mul_pilot_vecMul {m τ : Type*} [Fintype m] {N_s M : ℕ}
    (hM : 0 < M) (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ)
    (S : Matrix (Fin N_s × Fin M) τ ℂ) (h_t : m → ℂ) (noise : τ → ℂ) :
    (h_t ᵥ* (jaddPrecoder D (dlDopplerMatrix N_s M wD t) * S)) + noise =
      (Sᵀ * (D * dlDopplerMatrix N_s M wD t).pinv) *ᵥ h_t + noise := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, jaddPrecoder_transpose_eq_pinv hM]

private lemma unitary_pinv_eq_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix k k ℂ} (hS : S * Sᴴ = 1) : S.pinv = Sᴴ := by
  have hS' : Sᴴ * S = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl k)).mp hS
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hS, Matrix.one_mul]
  · rw [hS', Matrix.one_mul]
  · rw [hS]; exact Matrix.isHermitian_one
  · rw [hS']; exact Matrix.isHermitian_one

private lemma unitary_transpose_mul_pinv_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix k k ℂ} (hS : S * Sᴴ = 1) : Sᵀ * S.pinvᵀ = 1 := by
  rw [unitary_pinv_eq_conjTranspose hS]
  have hS' : Sᴴ * S = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl k)).mp hS
  rw [← Matrix.transpose_mul, hS', Matrix.transpose_one]

private lemma unitary_pinv_transpose_mul_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix k k ℂ} (hS : S * Sᴴ = 1) : S.pinvᵀ * Sᵀ = 1 := by
  rw [unitary_pinv_eq_conjTranspose hS, ← Matrix.transpose_mul, hS, Matrix.transpose_one]

/-- When `S` is unitary (`S * Sᴴ = 1`), `(Sᵀ * (E† * E))† = (E† * E) * (S†)ᵀ`. -/
theorem pinv_transpose_mul_pinv_mul_self {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix k k ℂ) (hS : S * Sᴴ = 1) (E : Matrix n k ℂ) :
    (Sᵀ * (E.pinv * E)).pinv = (E.pinv * E) * S.pinvᵀ := by
  let P : Matrix k k ℂ := E.pinv * E
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E E.pinv E, Matrix.mul_pinv_mul_self]
  have hPH : P.IsHermitian := Matrix.isHermitian_pinv_mul E
  have hS1 : S.pinvᵀ * Sᵀ = 1 := unitary_pinv_transpose_mul_transpose hS
  have hS_conj : S.pinvᵀ = (Sᵀ)ᴴ := by
    rw [unitary_pinv_eq_conjTranspose hS]
    ext i j
    simp
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (Sᵀ * P) * (P * S.pinvᵀ) * (Sᵀ * P)
        = Sᵀ * (P * P) * (S.pinvᵀ * Sᵀ) * P := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * (P * P) := by rw [hPP, hS1, Matrix.mul_one, Matrix.mul_assoc, hPP]
      _ = Sᵀ * P := by rw [hPP]
  · calc (P * S.pinvᵀ) * (Sᵀ * P) * (P * S.pinvᵀ)
        = P * (S.pinvᵀ * Sᵀ) * (P * P) * S.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = (P * P) * S.pinvᵀ := by rw [hS1, Matrix.mul_one, hPP, hPP]
      _ = P * S.pinvᵀ := by rw [hPP]
  · have h3 : (Sᵀ * P) * (P * S.pinvᵀ) = Sᵀ * P * (Sᵀ)ᴴ := calc
      (Sᵀ * P) * (P * S.pinvᵀ) = Sᵀ * (P * P) * S.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * P * (Sᵀ)ᴴ := by rw [hPP, hS_conj]
    rw [h3]
    exact Matrix.isHermitian_mul_mul_conjTranspose Sᵀ hPH
  · have h4 : (P * S.pinvᵀ) * (Sᵀ * P) = P := calc
      (P * S.pinvᵀ) * (Sᵀ * P) = P * (S.pinvᵀ * Sᵀ) * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [hS1, Matrix.mul_one]
      _ = P := hPP
    rw [h4]
    exact hPH

/-- **Exact JADD reconstruction at pilot time `t` (Eqs. (724)–(748))**: when `0 < M`, `S` is
unitary (`S * Sᴴ = 1`), and `y = (Sᵀ * (D * E(t))†) *ᵥ h_t + n`, the reconstructed channel
`D *ᵥ (E(t) *ᵥ dlAmplitudeEstimate S (E(t)) y)` equals
`D *ᵥ (D† *ᵥ h_t) + (D * E(t)) *ᵥ (S†)ᵀ *ᵥ n`. -/
theorem jadd_received_reconstruction {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (h_t : m → ℂ) (noise : Fin N_s × Fin M → ℂ) :
    let E := dlDopplerMatrix N_s M wD t
    let y := (Sᵀ * (D * E).pinv) *ᵥ h_t + noise
    D *ᵥ (E *ᵥ dlAmplitudeEstimate S E y) =
      D *ᵥ (D.pinv *ᵥ h_t) + (D * E) *ᵥ (S.pinvᵀ *ᵥ noise) := by
  intro E y
  rw [dlAmplitudeEstimate_def, pinv_transpose_mul_pinv_mul_self S hS E]
  have hS1 : S.pinvᵀ * Sᵀ = 1 := unitary_pinv_transpose_mul_transpose hS
  have hEE : E * E.pinv = 1 := dlDopplerMatrix_mul_pinv N_s M hM wD t
  have hy : (E.pinv * E * S.pinvᵀ) *ᵥ y =
      E.pinv *ᵥ (D.pinv *ᵥ h_t) + (E.pinv * E) *ᵥ (S.pinvᵀ *ᵥ noise) := by
    dsimp [y]
    rw [Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec]
    congr 1
    rw [pinv_mul_dlDopplerMatrix hM]
    congr 1
    calc E.pinv * E * S.pinvᵀ * (Sᵀ * (E.pinv * D.pinv))
        = E.pinv * E * (S.pinvᵀ * Sᵀ) * E.pinv * D.pinv := by simp only [Matrix.mul_assoc]
      _ = (E.pinv * E * E.pinv) * D.pinv := by rw [hS1, Matrix.mul_one]
      _ = E.pinv * D.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  rw [hy, Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  · congr 1
    rw [← Matrix.mul_assoc E E.pinv D.pinv, hEE, Matrix.one_mul]
  · congr 1
    rw [← Matrix.mul_assoc E (E.pinv * E) S.pinvᵀ, ← Matrix.mul_assoc E E.pinv E,
      Matrix.mul_pinv_mul_self, Matrix.mul_assoc]

/-- **JADD reconstruction directly from the precoded pilot signal `y = h_t ᵥ* (F(t) * S) + n`
(Eqs. (702), (714), (724))**: when `0 < M` and `S` is unitary,
`D *ᵥ (E(t) *ᵥ dlAmplitudeEstimate S E(t) y) = D *ᵥ (D† *ᵥ h_t) + (D * E(t)) *ᵥ (S†)ᵀ *ᵥ n`. -/
theorem jadd_precoded_received_reconstruction {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (wD : Fin N_s → Fin M → ℝ) (t : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (h_t : m → ℂ) (noise : Fin N_s × Fin M → ℂ) :
    let E := dlDopplerMatrix N_s M wD t
    let y := (h_t ᵥ* (jaddPrecoder D E * S)) + noise
    D *ᵥ (E *ᵥ dlAmplitudeEstimate S E y) =
      D *ᵥ (D.pinv *ᵥ h_t) + (D * E) *ᵥ (S.pinvᵀ *ᵥ noise) := by
  intro E y
  have hy : y = (Sᵀ * (D * E).pinv) *ᵥ h_t + noise :=
    jaddPrecoder_mul_pilot_vecMul hM D wD t S h_t noise
  rw [hy]
  exact jadd_received_reconstruction hM D wD t S hS h_t noise

/-- Exact noiseless JADD channel recovery at `T_d = 0` (`t_p = t`) when `D` has full column rank
(`D† * D = 1`) and `0 < M`. -/
theorem jadd_exact_recovery_of_delay_zero {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : D.pinv * D = 1) (wD : Fin N_s → Fin M → ℝ) (t : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (a : Fin N_s × Fin M → ℂ) :
    let E := dlDopplerMatrix N_s M wD t
    let h_t := (D * E) *ᵥ a
    let y := (Sᵀ * (D * E).pinv) *ᵥ h_t
    (D * E) *ᵥ dlAmplitudeEstimate S E y = h_t := by
  intro E h_t y
  have hrec := jadd_received_reconstruction hM D wD t S hS h_t 0
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at hrec
  rw [hrec]
  dsimp [h_t]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc D D.pinv (D * E), ← Matrix.mul_assoc D.pinv D E, hD,
    Matrix.one_mul]

/-- Exact noiseless JADD channel recovery for arbitrary prediction delay `T_d` when `M = 1` and
`D` has full column rank (`D† * D = 1`). -/
theorem jadd_exact_recovery_of_single_doppler {m : Type*} [Fintype m] {N_s : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (hD : D.pinv * D = 1) (wD : Fin N_s → Fin 1 → ℝ)
    (t T_d : ℝ) (S : Matrix (Fin N_s × Fin 1) (Fin N_s × Fin 1) ℂ) (hS : S * Sᴴ = 1)
    (a : Fin N_s × Fin 1 → ℂ) :
    let E_t := dlDopplerMatrix N_s 1 wD t
    let E_tp := dlDopplerMatrix N_s 1 wD (t + T_d)
    let h_t := (D * E_t) *ᵥ a
    let h_tp := (D * E_tp) *ᵥ a
    let y := (Sᵀ * (D * E_t).pinv) *ᵥ h_t
    (D * E_tp) *ᵥ dlAmplitudeEstimate S E_t y = h_tp := by
  intro E_t E_tp h_t h_tp y
  have hP : E_t.pinv * E_t = 1 := pinv_dlDopplerMatrix_mul_self_of_one N_s wD t
  have hS1 : S.pinvᵀ * Sᵀ = 1 := unitary_pinv_transpose_mul_transpose hS
  have hest : dlAmplitudeEstimate S E_t y = a := by
    rw [dlAmplitudeEstimate_def, pinv_transpose_mul_pinv_mul_self S hS E_t, hP, Matrix.one_mul]
    dsimp [y, h_t]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pinv_mul_dlDopplerMatrix Nat.one_pos]
    calc (S.pinvᵀ * (Sᵀ * (E_t.pinv * D.pinv)) * (D * E_t)) *ᵥ a
        = ((S.pinvᵀ * Sᵀ) * (E_t.pinv * (D.pinv * D) * E_t)) *ᵥ a := by
            simp only [Matrix.mul_assoc]
      _ = (E_t.pinv * E_t) *ᵥ a := by rw [hS1, Matrix.one_mul, hD, Matrix.mul_one]
      _ = a := by rw [hP, Matrix.one_mulVec]
  rw [hest]

/-- Unified noiseless JADD recovery theorem: whenever `M = 1 ∨ T_d = 0`, `0 < M`, `S` is
unitary, `D` has full column rank, `t_p = t + T_d`, and `n = 0`, `(D * E(t_p)) *ᵥ â^d = h(t_p)`.
-/
theorem jadd_exact_recovery {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : D.pinv * D = 1) (wD : Fin N_s → Fin M → ℝ)
    (t T_d : ℝ) (hcase : M = 1 ∨ T_d = 0)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (a : Fin N_s × Fin M → ℂ) :
    let E_t := dlDopplerMatrix N_s M wD t
    let E_tp := dlDopplerMatrix N_s M wD (t + T_d)
    let h_t := (D * E_t) *ᵥ a
    let h_tp := (D * E_tp) *ᵥ a
    let y := (Sᵀ * (D * E_t).pinv) *ᵥ h_t
    (D * E_tp) *ᵥ dlAmplitudeEstimate S E_t y = h_tp := by
  intro E_t E_tp h_t h_tp y
  rcases hcase with rfl | h0
  · exact jadd_exact_recovery_of_single_doppler D hD wD t T_d S hS a
  · subst h0
    dsimp only [E_t, E_tp, h_t, h_tp, y]
    rw [add_zero]
    exact jadd_exact_recovery_of_delay_zero hM D hD wD t S hS a

/-- Unified noiseless JADD recovery directly from the precoded pilot signal
`y = h_t ᵥ* (F(t) * S)` (Eqs. (702), (714), (724)–(729)): whenever `M = 1 ∨ T_d = 0`, `0 < M`,
`S` is unitary, `D` has full column rank, and `t_p = t + T_d`,
`(D * E(t_p)) *ᵥ dlAmplitudeEstimate S E(t) y = h(t_p)`. -/
theorem jadd_precoded_exact_recovery {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : D.pinv * D = 1) (wD : Fin N_s → Fin M → ℝ)
    (t T_d : ℝ) (hcase : M = 1 ∨ T_d = 0)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (a : Fin N_s × Fin M → ℂ) :
    let E_t := dlDopplerMatrix N_s M wD t
    let E_tp := dlDopplerMatrix N_s M wD (t + T_d)
    let h_t := (D * E_t) *ᵥ a
    let h_tp := (D * E_tp) *ᵥ a
    let y := h_t ᵥ* (jaddPrecoder D E_t * S)
    (D * E_tp) *ᵥ dlAmplitudeEstimate S E_t y = h_tp := by
  intro E_t E_tp h_t h_tp y
  have hy : y = (Sᵀ * (D * E_t).pinv) *ᵥ h_t := by
    simpa [add_zero] using jaddPrecoder_mul_pilot_vecMul hM D wD t S h_t 0
  rw [hy]
  exact jadd_exact_recovery hM D hD wD t T_d hcase S hS a

/-- **Case-1 time-index mismatch**: when `0 < N_s`, `2 ≤ M`, and two Doppler phases over `T_d`
differ on row `0`, `E(t + T_d) * (E(t)† * E(t)) ≠ E(t + T_d)`. -/
theorem dlDopplerMatrix_mul_pinv_mul_ne {N_s M : ℕ} (hNs : 0 < N_s) (hM : 2 ≤ M)
    (wD : Fin N_s → Fin M → ℝ) (t T_d : ℝ)
    (hphase :
      Complex.exp (Complex.I * ((wD ⟨0, hNs⟩ ⟨1, by omega⟩ * T_d : ℝ) : ℂ)) ≠
        Complex.exp (Complex.I * ((wD ⟨0, hNs⟩ ⟨0, by omega⟩ * T_d : ℝ) : ℂ))) :
    dlDopplerMatrix N_s M wD (t + T_d) *
        ((dlDopplerMatrix N_s M wD t).pinv * dlDopplerMatrix N_s M wD t) ≠
      dlDopplerMatrix N_s M wD (t + T_d) := by
  intro heq
  let j0 : Fin N_s := ⟨0, hNs⟩
  let m0 : Fin M := ⟨0, by omega⟩
  let m1 : Fin M := ⟨1, by omega⟩
  have hposM : 0 < M := by omega
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hposM.ne'
  have hentry := congrFun (congrFun heq j0) (j0, m0)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hentry
  have hlhs :
      (∑ k : Fin N_s, ∑ m : Fin M,
          dlDopplerMatrix N_s M wD (t + T_d) j0 (k, m) *
            ((dlDopplerMatrix N_s M wD t).pinv * dlDopplerMatrix N_s M wD t) (k, m) (j0, m0)) =
        (M : ℂ)⁻¹ * Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
          ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single j0]
    · simp only [dlDopplerMatrix_apply, ↓reduceIte]
      have hterm : ∀ m : Fin M,
          Complex.exp (Complex.I * ((wD j0 m * (t + T_d) : ℝ) : ℂ)) *
              ((dlDopplerMatrix N_s M wD t).pinv * dlDopplerMatrix N_s M wD t)
                (j0, m) (j0, m0) =
            (M : ℂ)⁻¹ * Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) := by
        intro m
        rw [Matrix.mul_apply, pinv_dlDopplerMatrix N_s M hposM]
        rw [Finset.sum_eq_single j0]
        · simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, dlDopplerMatrix_apply,
            smul_eq_mul, ↓reduceIte]
          calc Complex.exp (Complex.I * ((wD j0 m * (t + T_d) : ℝ) : ℂ)) *
                ((M : ℂ)⁻¹ * star (Complex.exp (Complex.I * ((wD j0 m * t : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)))
              = (M : ℂ)⁻¹ * Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
                  (Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) *
                    (Complex.exp (Complex.I * ((wD j0 m * t : ℝ) : ℂ)) *
                      star (Complex.exp (Complex.I * ((wD j0 m * t : ℝ) : ℂ))))) := by
                have hexp :
                    Complex.exp (Complex.I * ((wD j0 m * (t + T_d) : ℝ) : ℂ)) =
                      Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) *
                        Complex.exp (Complex.I * ((wD j0 m * t : ℝ) : ℂ)) := by
                  rw [← Complex.exp_add]
                  congr 1
                  push_cast
                  ring
                rw [hexp]
                ring
            _ = (M : ℂ)⁻¹ * Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) := by
                rw [exp_I_mul_ofReal_mul_star_self, mul_one]
        · intro r _ hr
          simp [Matrix.smul_apply, Matrix.conjTranspose_apply, dlDopplerMatrix_apply, hr]
        · simp
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    · intro k _ hk
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [dlDopplerMatrix_apply, Ne.symm hk]
    · simp
  rw [hlhs, dlDopplerMatrix_apply] at hentry
  simp only [↓reduceIte] at hentry
  have hMsum :
      ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) =
        (M : ℂ) * Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by
    have htne : Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hsplit :
        Complex.exp (Complex.I * ((wD j0 m0 * (t + T_d) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit] at hentry
    have hmul :
        (M : ℂ)⁻¹ * ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by
      apply mul_left_cancel₀ htne
      calc Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
            ((M : ℂ)⁻¹ * ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)))
          = (M : ℂ)⁻¹ * Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
              ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ)) := by ring
        _ = Complex.exp (Complex.I * ((wD j0 m0 * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := hentry
    calc ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ))
        = (M : ℂ) * ((M : ℂ)⁻¹ *
            ∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hMc, one_mul]
      _ = (M : ℂ) * Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by rw [hmul]
  let z : Fin M → ℂ := fun m ↦
    Complex.exp (Complex.I * (((wD j0 m - wD j0 m0) * T_d : ℝ) : ℂ))
  have hz_sum : ∑ m : Fin M, z m = (M : ℂ) := by
    have hmul :
        ∑ m : Fin M, z m =
          (∑ m : Fin M, Complex.exp (Complex.I * ((wD j0 m * T_d : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [z]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, hMsum, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hre_sum : ∑ m : Fin M, (z m).re = ∑ _m : Fin M, (1 : ℝ) := by
    have hre := congrArg Complex.re hz_sum
    simpa [Complex.re_sum] using hre
  have hre_le : ∀ m ∈ (Finset.univ : Finset (Fin M)), (z m).re ≤ 1 := fun m _ ↦ by
    have h1 : ‖z m‖ = 1 := by
      dsimp [z]
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    exact (Complex.re_le_norm (z m)).trans_eq h1
  have hre_eq : ∀ m ∈ (Finset.univ : Finset (Fin M)), (z m).re = 1 :=
    (Finset.sum_eq_sum_iff_of_le hre_le).mp hre_sum
  have hz1_re : (z m1).re = 1 := hre_eq m1 (Finset.mem_univ m1)
  have hz1_norm : ‖z m1‖ = 1 := by
    dsimp [z]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz1_im : (z m1).im = 0 := by
    have hnsq : (z m1).re ^ 2 + (z m1).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (z m1)
      rw [Complex.normSq_apply, hz1_norm, one_pow, ← sq, ← sq] at h
      exact h
    rw [hz1_re, one_pow] at hnsq
    nlinarith [sq_nonneg (z m1).im]
  have hz1_eq : z m1 = 1 := Complex.ext hz1_re hz1_im
  apply hphase
  calc Complex.exp (Complex.I * ((wD j0 m1 * T_d : ℝ) : ℂ))
      = z m1 * Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by
          dsimp [z]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
    _ = Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)) := by rw [hz1_eq, one_mul]

/-- When `0 < N_s`, `2 ≤ M`, `0 < T_d`, `w_0 ≠ w_1` on row `0`, and `|w_1 - w_0| * T_d < 2π`,
`E(t + T_d) * (E(t)† * E(t)) ≠ E(t + T_d)`. -/
theorem dlDopplerMatrix_mul_pinv_mul_ne_of_distinct {N_s M : ℕ} (hNs : 0 < N_s) (hM : 2 ≤ M)
    (wD : Fin N_s → Fin M → ℝ) (t T_d : ℝ) (hTd : 0 < T_d)
    (hw : wD ⟨0, hNs⟩ ⟨0, by omega⟩ ≠ wD ⟨0, hNs⟩ ⟨1, by omega⟩)
    (hsmall : |wD ⟨0, hNs⟩ ⟨1, by omega⟩ - wD ⟨0, hNs⟩ ⟨0, by omega⟩| * T_d < 2 * Real.pi) :
    dlDopplerMatrix N_s M wD (t + T_d) *
        ((dlDopplerMatrix N_s M wD t).pinv * dlDopplerMatrix N_s M wD t) ≠
      dlDopplerMatrix N_s M wD (t + T_d) := by
  refine dlDopplerMatrix_mul_pinv_mul_ne hNs hM wD t T_d fun h ↦ ?_
  let j0 : Fin N_s := ⟨0, hNs⟩
  let m0 : Fin M := ⟨0, by omega⟩
  let m1 : Fin M := ⟨1, by omega⟩
  have h1 : Complex.exp (Complex.I * (((wD j0 m1 - wD j0 m0) * T_d : ℝ) : ℂ)) = 1 := by
    calc Complex.exp (Complex.I * (((wD j0 m1 - wD j0 m0) * T_d : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((wD j0 m1 * T_d : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((wD j0 m0 * T_d : ℝ) : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      _ = 1 := by
          rw [h, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  rw [mul_comm, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hreal := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    Real.pi] at hreal
  have hreal' : (wD j0 m1 - wD j0 m0) * T_d = (n : ℝ) * (2 * Real.pi) := by
    simpa [Real.pi] using hreal
  have hne0 : (n : ℝ) ≠ 0 := by
    intro hn0
    rw [hn0, zero_mul, mul_eq_zero] at hreal'
    rcases hreal' with hdiff | hT
    · exact hw (sub_eq_zero.mp hdiff).symm
    · exact hTd.ne' hT
  have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hn_int : n ≠ 0 := by exact_mod_cast hne0
    have : 1 ≤ |n| := Int.one_le_abs hn_int
    exact_mod_cast this
  have hbd : 2 * Real.pi ≤ |(wD j0 m1 - wD j0 m0) * T_d| := by
    rw [hreal', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos hTd] at hbd
  linarith

/-- Concrete witness of the Case-1 time-index mismatch at `N_s = 1`, `M = 2`, `t = 0`,
`T_d = π`, `w_0 = 0`, `w_1 = 1`. -/
theorem dlDopplerMatrix_time_mismatch_witness :
    let wD : Fin 1 → Fin 2 → ℝ := fun _ m ↦ if m = 0 then 0 else 1
    dlDopplerMatrix 1 2 wD Real.pi *
        ((dlDopplerMatrix 1 2 wD 0).pinv * dlDopplerMatrix 1 2 wD 0) ≠
      dlDopplerMatrix 1 2 wD Real.pi := by
  intro wD
  have h := dlDopplerMatrix_mul_pinv_mul_ne (N_s := 1) (M := 2) Nat.one_pos (le_refl 2) wD 0
    Real.pi
  rw [zero_add] at h
  apply h
  have hw0 : wD ⟨0, Nat.one_pos⟩ ⟨0, by omega⟩ = 0 := by simp [wD]
  have hw1 : wD ⟨0, Nat.one_pos⟩ ⟨1, by omega⟩ = 1 := by simp [wD]
  rw [hw0, hw1, one_mul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm,
    Complex.exp_pi_mul_I]
  norm_num

/-! ### 3. Frobenius Norm Identity Without Off-Diagonal Orthogonality (Appendix B) -/

private lemma trace_conjTranspose_mul_self_eq_sum_normSq {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) :
    (Aᴴ * A).trace = ((∑ r : m, ∑ c : k, ‖A r c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul_self_eq_ofReal_normSq]
  rw [Finset.sum_comm]
  push_cast
  rfl

/-- **Appendix B Frobenius norm identity without Lemma 2 (`i ≠ j`)**: for ANY `D` with unit-norm
columns, ANY unitary `S` (`S * Sᴴ = 1`), ANY `wD`, and ANY `t_p : ℝ`,
`∑ r, ∑ c, ‖(D * E(t_p) * (S†)ᵀ) r c‖ ^ 2 = N_s * M`. -/
theorem frobenius_normSq_dlBasis_doppler_pinvS {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (hD : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1) :
    ∑ r : m, ∑ c : Fin N_s × Fin M,
        ‖(D * dlDopplerMatrix N_s M wD t_p * S.pinvᵀ) r c‖ ^ 2 =
      (N_s * M : ℝ) := by
  let E := dlDopplerMatrix N_s M wD t_p
  let A := D * E * S.pinvᵀ
  have hS_tr : S.pinvᵀ * (S.pinvᵀ)ᴴ = 1 := by
    rw [unitary_pinv_eq_conjTranspose hS]
    have hconj : ((Sᴴ)ᵀ)ᴴ = Sᵀ := by
      ext i j
      simp
    rw [hconj, ← Matrix.transpose_mul, hS, Matrix.transpose_one]
  have htrace : (Aᴴ * A).trace = ((N_s * M : ℝ) : ℂ) := by
    have hAconj : Aᴴ = (S.pinvᵀ)ᴴ * (Eᴴ * Dᴴ) := by
      dsimp [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Aᴴ * A).trace
        = (((S.pinvᵀ)ᴴ * (Eᴴ * Dᴴ * (D * E))) * S.pinvᵀ).trace := by
            dsimp [A]
            rw [hAconj]
            simp only [Matrix.mul_assoc]
      _ = (S.pinvᵀ * ((S.pinvᵀ)ᴴ * (Eᴴ * Dᴴ * (D * E)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((S.pinvᵀ * (S.pinvᵀ)ᴴ) * (Eᴴ * Dᴴ * (D * E))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Eᴴ * (Dᴴ * D * E)).trace := by
            rw [hS_tr, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = ((Dᴴ * D * E) * Eᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Dᴴ * D * (E * Eᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Dᴴ * D * ((M : ℂ) • 1)).trace := by rw [dlDopplerMatrix_mul_conjTranspose]
      _ = (M : ℂ) * (Dᴴ * D).trace := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      _ = (M : ℂ) * (N_s : ℂ) := by
            congr 1
            rw [Matrix.trace]
            have hcol : ∀ j : Fin N_s, (Dᴴ * D).diag j = 1 := fun j ↦ by
              rw [Matrix.diag_apply, Matrix.mul_apply]
              simp only [Matrix.conjTranspose_apply, star_mul_self_eq_ofReal_normSq]
              rw [← Complex.ofReal_sum, hD j, Complex.ofReal_one]
            simp_rw [hcol]
            simp
      _ = ((N_s * M : ℝ) : ℂ) := by
            push_cast
            ring
  have hnorm : ((∑ r : m, ∑ c : Fin N_s × Fin M, ‖A r c‖ ^ 2 : ℝ) : ℂ) = ((N_s * M : ℝ) : ℂ) :=
    (trace_conjTranspose_mul_self_eq_sum_normSq A).symm.trans htrace
  exact Complex.ofReal_injective hnorm

/-- Specialization of `frobenius_normSq_dlBasis_doppler_pinvS` to `dlBasisMatrixFromGrid`. -/
theorem frobenius_normSq_dlBasisFromGrid_doppler_pinvS
    (N_f N_h N_v N_s M : ℕ) [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (lh lv fU fD c : ℝ) (idx : Fin N_s → Fin N_f × (Fin N_h × Fin N_v))
    (θ φ : Fin N_s → ℝ) (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1) :
    ∑ r : Fin N_f × (Fin N_h × Fin N_v), ∑ col : Fin N_s × Fin M,
        ‖(dlBasisMatrixFromGrid N_f N_h N_v N_s lh lv fU fD c idx θ φ *
            dlDopplerMatrix N_s M wD t_p * S.pinvᵀ) r col‖ ^ 2 =
      (N_s * M : ℝ) :=
  frobenius_normSq_dlBasis_doppler_pinvS _
    (dlBasisMatrixFromGrid_sum_normSq_col N_f N_h N_v N_s lh lv fU fD c idx θ φ) wD t_p S hS

/-! ### 4. Complex Circular Gaussian Noise Expectation (Eqs. (711) & (989)) -/

private lemma posSemidef_sq_smul_one {ι : Type*} [DecidableEq ι] (σ : ℝ) :
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hsmul : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = (σ ^ 2 : ℝ) • 1 := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- **Complex circular Gaussian noise expectation (Eqs. (711) & (989))**: for any `σ : ℝ` and any
matrix `A : Matrix m ι ℂ`, `𝔼[‖A *ᵥ ω‖₂²] = ‖A‖_F² * σ²` under
`TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)`. -/
theorem integral_normSq_mulVec_complexGaussian {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq ι] (σ : ℝ) (A : Matrix m ι ℂ) :
    ∫ ω : ι → ℂ, (∑ r : m, ‖(A *ᵥ ω) r‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) =
      (∑ r : m, ∑ c : ι, ‖A r c‖ ^ 2) * σ ^ 2 := by
  classical
  let C : Matrix ι ι ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
  let μ : Measure (ι → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  have hC : C.PosSemidef := posSemidef_sq_smul_one σ
  have hCA : (A * C * Aᴴ).PosSemidef := hC.mul_mul_conjTranspose_same A
  have hmap :
      μ.map (fun z : ι → ℂ ↦ A *ᵥ z + 0) =
        TauCeti.Probability.properComplexGaussianMeasure 0 (A * C * Aᴴ) := by
    simpa [Matrix.mulVec_zero, add_zero] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC A 0
  have hmeas : Measurable (fun z : ι → ℂ ↦ A *ᵥ z + 0) :=
    measurable_pi_iff.mpr fun r ↦
      (Finset.measurable_sum Finset.univ fun c _ ↦
        measurable_const.mul (continuous_apply c).measurable).add measurable_const
  have hint_y : ∀ r : m,
      Integrable (fun y : m → ℂ ↦ ‖y r‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (A * C * Aᴴ)) := fun r ↦ by
    simpa using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : m → ℂ) (A * C * Aᴴ) r
  have hrow_int : ∀ r : m, Integrable (fun ω : ι → ℂ ↦ ‖(A *ᵥ ω) r‖ ^ 2) μ := fun r ↦ by
    have hcomp :
        Integrable ((fun y : m → ℂ ↦ ‖y r‖ ^ 2) ∘ (fun z : ι → ℂ ↦ A *ᵥ z + 0)) μ :=
      (integrable_map_measure (by rw [hmap]; exact (hint_y r).aestronglyMeasurable)
        hmeas.aemeasurable).mp (by rw [hmap]; exact hint_y r)
    simpa only [Function.comp_def, Pi.add_apply, Pi.zero_apply, add_zero] using hcomp
  have hrow : ∀ r : m,
      ∫ ω : ι → ℂ, ‖(A *ᵥ ω) r‖ ^ 2 ∂μ = (∑ c : ι, ‖A r c‖ ^ 2) * σ ^ 2 := fun r ↦ by
    have hpush :
        ∫ ω : ι → ℂ, ‖(A *ᵥ ω) r‖ ^ 2 ∂μ =
          ∫ y : m → ℂ, ‖y r‖ ^ 2 ∂(μ.map (fun z : ι → ℂ ↦ A *ᵥ z + 0)) := by
      have hlhs :
          ∫ y : m → ℂ, ‖y r‖ ^ 2 ∂(μ.map (fun z : ι → ℂ ↦ A *ᵥ z + 0)) =
            ∫ ω : ι → ℂ, ‖(A *ᵥ ω + 0) r‖ ^ 2 ∂μ :=
        integral_map hmeas.aemeasurable
          (by rw [hmap]; exact (hint_y r).aestronglyMeasurable)
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using hlhs.symm
    rw [hpush, hmap]
    have heval :=
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : m → ℂ) hCA r
    simp only [Pi.zero_apply, sub_zero] at heval
    rw [heval]
    have hdiag : (A * C * Aᴴ) r r = (((∑ c : ι, ‖A r c‖ ^ 2) * σ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      have hAC : A * C = ((σ ^ 2 : ℝ) : ℂ) • A := by
        dsimp [C]
        rw [Matrix.mul_smul, Matrix.mul_one]
      simp_rw [hAC, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      have hsum :
          ∑ c : ι, A r c * star (A r c) = ((∑ c : ι, ‖A r c‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [mul_comm (A r _) (star (A r _)), star_mul_self_eq_ofReal_normSq,
          ← Complex.ofReal_sum]
      rw [hsum, ← Complex.ofReal_mul, mul_comm]
    rw [hdiag, Complex.ofReal_re]
  rw [integral_finsetSum _ fun r _ ↦ hrow_int r]
  simp_rw [hrow]
  rw [← Finset.sum_mul]

/-- Specialization of `integral_normSq_mulVec_complexGaussian` and
`frobenius_normSq_dlBasis_doppler_pinvS` to `dlChannelPredictSecond`:
`𝔼[‖h̃₂^d(t_p)‖₂²] = N_s * M * σ²`. -/
theorem integral_normSq_dlChannelPredictSecond {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (hD : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1) (σ : ℝ) :
    ∫ ω : (Fin N_s × Fin M) → ℂ,
        (∑ r : m, ‖dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω r‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) =
      (N_s * M : ℝ) * σ ^ 2 := by
  have hvec : ∀ ω : (Fin N_s × Fin M) → ℂ,
      dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω =
        (D * dlDopplerMatrix N_s M wD t_p * S.pinvᵀ) *ᵥ ω := fun ω ↦ by
    rw [dlChannelPredictSecond_def, Matrix.mulVec_mulVec]
  simp_rw [hvec]
  rw [integral_normSq_mulVec_complexGaussian σ,
    frobenius_normSq_dlBasis_doppler_pinvS D hD wD t_p S hS]

/-- Linear expected squared prediction error for **Theorem 1** (`Theorem Ns`, Eq. (989)): when
`D * D† = 1`, `D` has unit-norm columns, `0 < M`, and `S` is unitary,
`𝔼[‖h(t_p) - (h̃₁^d(t_p) + h̃₂^d(t_p))‖₂²] = N_s * M * σ²`. -/
theorem integral_normSq_dlChannelPredict_error {m : Type*} [Fintype m] [DecidableEq m]
    {N_s M : ℕ} (hM : 0 < M) (D : Matrix m (Fin N_s) ℂ) (hD_full : D * D.pinv = 1)
    (hD_norm : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (h_tp : m → ℂ) (σ : ℝ) :
    ∫ ω : (Fin N_s × Fin M) → ℂ,
        (∑ r : m,
          ‖h_tp r - (dlChannelPredictFirst D (dlDopplerMatrix N_s M wD t_p) h_tp r +
            dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω r)‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) =
      (N_s * M : ℝ) * σ ^ 2 := by
  have hfirst : dlChannelPredictFirst D (dlDopplerMatrix N_s M wD t_p) h_tp = h_tp := by
    rw [dlChannelPredictFirst_def, Matrix.mulVec_mulVec, mul_dlDopplerMatrix_mul_pinv hM, hD_full,
      Matrix.one_mulVec]
  have hdiff : ∀ ω : (Fin N_s × Fin M) → ℂ, ∀ r : m,
      ‖h_tp r - (dlChannelPredictFirst D (dlDopplerMatrix N_s M wD t_p) h_tp r +
          dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω r)‖ ^ 2 =
        ‖dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω r‖ ^ 2 := fun ω r ↦ by
    rw [hfirst, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  simp_rw [hdiff]
  exact integral_normSq_dlChannelPredictSecond D hD_norm wD t_p S hS σ

/-! ### 5. Section 5.2 Complexity and Feedback Overhead Analysis -/

/-- Downlink CSI feedback overhead per channel coherence time `N_s * M / N_c`. -/
noncomputable def jaddFeedbackOverhead (N_s M N_c : ℝ) : ℝ :=
  N_s * M / N_c

/-- Definitional expansion of `jaddFeedbackOverhead`. -/
theorem jaddFeedbackOverhead_def (N_s M N_c : ℝ) :
    jaddFeedbackOverhead N_s M N_c = N_s * M / N_c := by rfl

/-- When `0 ≤ N_s`, `0 ≤ M`, and `1 ≤ N_c`, predicting across `N_c` coherence intervals does not
exceed the single-interval feedback overhead `N_s * M`. -/
theorem jaddFeedbackOverhead_le_mul {N_s M N_c : ℝ}
    (hNs : 0 ≤ N_s) (hM : 0 ≤ M) (hNc : 1 ≤ N_c) :
    jaddFeedbackOverhead N_s M N_c ≤ N_s * M := by
  rw [jaddFeedbackOverhead_def]
  exact div_le_self (mul_nonneg hNs hM) hNc

/-- In the sparse regime `N_s = 1`, `M = 1`, and `1 < N_f * N_t`, the parameter-transformation
summand `(N_f * N_t) ^ 2` strictly exceeds `(N_f * N_t) * N_s ^ 2 * M ^ 2`, showing that
omitting `O(N_f^2 N_t^2)` in the Section 5.2 overall complexity bound requires `N_s M` to dominate
`sqrt(N_f N_t)`. -/
theorem sec52_complexity_summand_dominates_sparse {N_f N_t N_s M : ℕ}
    (hdim : 1 < N_f * N_t) (hNs : N_s = 1) (hM : M = 1) :
    (N_f * N_t : ℕ) * N_s ^ 2 * M ^ 2 < (N_f * N_t) ^ 2 := by
  subst hNs hM
  nlinarith

end Papers.arxiv_2202_05564
