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

public import Papers.arxiv_2202_05564.DownlinkTraining
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Refuted Lemma 2 & Theorem 1 Claims and Exact Linear-Scale Metric

Formalizes the performance metric `jaddLinearNMSE` and `jaddDbError`, proves the sound diagonal
and unitary identities, and establishes standard-Lean-axiom refutations of the flawed Lemma 2 and
Theorem 1 claims in Section 5.1 and Appendix B of `arXiv:2202.05564v1` (see
`Papers.arxiv_2202_05564.AsymptoticAndBounds` for Theorem 2 and Remark 2):

1. **Lemma 2** (`\ref{lemma digonal}`, Appendix B): off-diagonal inner products `d_iᴴ d_j` are
   non-zero in general (`lemma2_offDiag_false_nrN65`) and can collide to `1` on-grid
   (`lemma2_offDiag_false_onGrid_collision`).
2. **Theorem 1** (`\ref{Theorem Ns}`, Section 5.1 / Appendix B): `D D† = I` fails under on-grid
   column collision (`theorem1_fullDim_identity_false_of_collision`), and `N_s = N_f N_t` gives
   strictly worse NMSE than sparse `N_s = 1` (`theorem1_lowerBound_false`), while the unitary
   identity holds verbatim when `D` is genuinely unitary (`theorem1_unitary_equality`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2202_05564

open MeasureTheory ProbabilityTheory

private lemma star_mul_self_eq_ofReal_normSq' (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Any nonzero complex vector `h` has strictly positive squared Euclidean norm. -/
theorem sum_normSq_pos_of_ne_zero {m : Type*} [Fintype m] {h : m → ℂ} (hh : h ≠ 0) :
    0 < ∑ r : m, ‖h r‖ ^ 2 := by
  have hne : ∃ r0 : m, h r0 ≠ 0 := by
    by_contra hall
    apply hh
    ext r
    push Not at hall
    exact hall r
  rcases hne with ⟨r0, hr0⟩
  exact Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
    ⟨r0, Finset.mem_univ r0, sq_pos_of_pos (norm_pos_iff.mpr hr0)⟩

/-! ### 0. JADD Linear and Logarithmic NMSE Definitions -/

/-- Linear-scale normalized mean square error (NMSE) of JADD channel prediction under circular
complex Gaussian noise `ω ∼ 𝒞𝒩(0, σ² I)`. -/
noncomputable def jaddLinearNMSE {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (E : Matrix (Fin N_s) (Fin N_s × Fin M) ℂ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (σ : ℝ) (h_tp : m → ℂ) : ℝ :=
  ∫ ω : (Fin N_s × Fin M) → ℂ,
      (∑ r : m,
        ‖h_tp r - (dlChannelPredictFirst D E h_tp r + dlChannelPredictSecond D E S ω r)‖ ^ 2) /
        (∑ r : m, ‖h_tp r‖ ^ 2)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1))

/-- Definitional expansion of `jaddLinearNMSE`. -/
theorem jaddLinearNMSE_def {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (E : Matrix (Fin N_s) (Fin N_s × Fin M) ℂ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (σ : ℝ) (h_tp : m → ℂ) :
    jaddLinearNMSE D E S σ h_tp =
      ∫ ω : (Fin N_s × Fin M) → ℂ,
          (∑ r : m,
            ‖h_tp r -
              (dlChannelPredictFirst D E h_tp r + dlChannelPredictSecond D E S ω r)‖ ^ 2) /
            (∑ r : m, ‖h_tp r‖ ^ 2)
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) := by
  rfl

/-- Logarithmic (dB) channel prediction error `ε = 10 log₁₀(NMSE)`. -/
noncomputable def jaddDbError {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (E : Matrix (Fin N_s) (Fin N_s × Fin M) ℂ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (σ : ℝ) (h_tp : m → ℂ) : ℝ :=
  10 * Real.logb 10 (jaddLinearNMSE D E S σ h_tp)

/-- Definitional expansion of `jaddDbError`. -/
theorem jaddDbError_def {m : Type*} [Fintype m] {N_s M : ℕ}
    (D : Matrix m (Fin N_s) ℂ) (E : Matrix (Fin N_s) (Fin N_s × Fin M) ℂ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (σ : ℝ) (h_tp : m → ℂ) :
    jaddDbError D E S σ h_tp = 10 * Real.logb 10 (jaddLinearNMSE D E S σ h_tp) := by rfl

/-! ### 1. Lemma 2: Diagonal Soundness and Off-Diagonal Refutations -/

/-- Diagonal part of Lemma 2 (`\ref{lemma digonal}`, Eq. `\eqref{lemma 3 ci*cj i=j}`): every
rotated downlink basis column `d_k` has unit Euclidean norm (`d_kᴴ d_k = 1`). -/
theorem lemma2_diag_dotProduct_self (N_f N_h N_v : ℕ) [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (lh lv fU fD c θ φ : ℝ) (k : Fin N_f × (Fin N_h × Fin N_v)) :
    let d := dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ (angleDelayCol N_f N_h N_v k)
    star d ⬝ᵥ d = 1 := by
  intro d
  have hnorm := unit_norm_dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ k
  rw [dotProduct]
  have hsum : (∑ nij, star (d nij) * d nij) = ((∑ nij, ‖d nij‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun nij _ ↦ ?_
    exact star_mul_self_eq_ofReal_normSq' (d nij)
  simp only [Pi.star_apply]
  rw [hsum]
  simpa [d] using congrArg ((↑) : ℝ → ℂ) hnorm

/-- Entrywise factorization of a rotated downlink DFT basis column `d_k`. -/
theorem dlBasisFromUlVec_col_apply (N_f N_h N_v : ℕ)
    (lh lv fU fD c θ φ : ℝ) (k nij : Fin N_f × (Fin N_h × Fin N_v)) :
    dlBasisFromUlVec N_f N_h N_v lh lv fU fD c θ φ (angleDelayCol N_f N_h N_v k) nij =
      Matrix.unitaryDFT1D N_f nij.1 k.1 *
        ((horizRotMatrix N_h lh fU fD c θ φ nij.2.1 nij.2.1 *
            (Matrix.unitaryDFT1D N_h)ᴴ nij.2.1 k.2.1) *
          (vertRotMatrix N_v lv fU fD c θ nij.2.2 nij.2.2 *
            (Matrix.unitaryDFT1D N_v)ᴴ nij.2.2 k.2.2)) := by
  rcases nij with ⟨nf, ⟨nh, nv⟩⟩
  rcases k with ⟨kf, ⟨kh, kv⟩⟩
  rw [dlBasisFromUlVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single nf]
  · rw [Finset.sum_eq_single nh]
    · rw [Finset.sum_eq_single nv]
      · simp only [angleDelayCol_apply, angleDelayMatrix_apply, Matrix.unitaryDFT2D_def,
          Matrix.conjTranspose_kronecker, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
          spatialRotMatrix_apply]
        ring
      · intro b _ hb
        simp [vertRotMatrix_apply, Ne.symm hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [horizRotMatrix_apply, Ne.symm ha]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.one_apply_ne (Ne.symm hm)]
  · simp

/-- Off-diagonal refutation of Lemma 2 (`\ref{lemma digonal}`) on the 3GPP NR band n65 array:
for distinct DFT columns `k₀ = (0, (0, 0))` and `k₁ = (0, (0, 1))` and physical rotation angles
`(θ₀, φ₀) = (π / 2, π / 2)` and `(θ₁, φ₁) = (0, π / 2)`, `k₀ ≠ k₁` and
`(star d₀ ⬝ᵥ d₁).im < 0`, hence `star d₀ ⬝ᵥ d₁ ≠ 0`. -/
theorem lemma2_offDiag_false_nrN65 :
    let k₀ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
      (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
        (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨0, by rw [nrN65Array_numVert]; decide⟩))
    let k₁ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
      (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
        (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨1, by rw [nrN65Array_numVert]; decide⟩))
    let d₀ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
      nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
      nrN65Array.dlCenterFreq nrN65Array.speedOfLight (Real.pi / 2) (Real.pi / 2)
      (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₀)
    let d₁ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
      nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
      nrN65Array.dlCenterFreq nrN65Array.speedOfLight 0 (Real.pi / 2)
      (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₁)
    nrN65Array.IsPhysical ∧ k₀ ≠ k₁ ∧ (star d₀ ⬝ᵥ d₁).im < 0 ∧ star d₀ ⬝ᵥ d₁ ≠ 0 := by
  dsimp only
  let k₀ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
    (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
      (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨0, by rw [nrN65Array_numVert]; decide⟩))
  let k₁ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
    (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
      (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨1, by rw [nrN65Array_numVert]; decide⟩))
  have hk : k₀ ≠ k₁ := fun h ↦ by
    have hv := congrArg (fun x ↦ (x.2.2 : ℕ)) h
    norm_num [k₀, k₁] at hv
  have : NeZero nrN65Array.numSubcarriers := ⟨by rw [nrN65Array_numSubcarriers]; decide⟩
  have : NeZero nrN65Array.numHoriz := ⟨by rw [nrN65Array_numHoriz]; decide⟩
  have : NeZero nrN65Array.numVert := ⟨by rw [nrN65Array_numVert]; decide⟩
  set d₀ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
    nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
    nrN65Array.dlCenterFreq nrN65Array.speedOfLight (Real.pi / 2) (Real.pi / 2)
    (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₀)
  set d₁ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
    nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
    nrN65Array.dlCenterFreq nrN65Array.speedOfLight 0 (Real.pi / 2)
    (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₁)
  let sf : ℂ := (Real.sqrt (nrN65Array.numSubcarriers : ℝ) : ℂ)⁻¹
  let sh : ℂ := (Real.sqrt (nrN65Array.numHoriz : ℝ) : ℂ)⁻¹
  let sv : ℂ := (Real.sqrt (nrN65Array.numVert : ℝ) : ℂ)⁻¹
  let q : ℂ := sf * (sh * sv)
  let e : ℕ → ℂ := fun iv ↦
    Complex.exp (Complex.I * ((2 * Real.pi *
      (nrN65Array.vertSpacing * (nrN65Array.dlCenterFreq - nrN65Array.ulCenterFreq) /
        nrN65Array.speedOfLight) * (iv : ℝ) * Real.cos 0 : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (iv : ℂ) / (nrN65Array.numVert : ℂ))
  have hd0 : ∀ nij, d₀ nij = q := fun nij ↦ by
    dsimp only [d₀, q, sf, sh, sv]
    rw [dlBasisFromUlVec_col_apply]
    simp [k₀, Matrix.unitaryDFT1D_apply, horizRotMatrix_apply, vertRotMatrix_apply,
      Real.cos_pi_div_two]
  have hd1 : ∀ nij, d₁ nij = q * e nij.2.2 := fun nij ↦ by
    dsimp only [d₁, q, sf, sh, sv, e]
    rw [dlBasisFromUlVec_col_apply]
    simp only [k₁, Matrix.unitaryDFT1D_apply, Matrix.conjTranspose_apply, horizRotMatrix_apply,
      vertRotMatrix_apply, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, neg_zero, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_div₀, map_ofNat,
      Complex.conj_I, Complex.conj_natCast, Nat.cast_one, mul_one, mul_neg, neg_mul, neg_div,
      neg_neg]
    ring
  have hsq_inv : ∀ n : ℕ, 0 < n →
      star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (Real.sqrt (n : ℝ) : ℂ)⁻¹ = ((n : ℂ)⁻¹) := fun n hn ↦ by
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
  have hqq : star q * q = (612 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
    have hf : star sf * sf = (612 : ℂ)⁻¹ := by
      rw [hsq_inv _ (by rw [nrN65Array_numSubcarriers]; decide), nrN65Array_numSubcarriers]
      norm_num
    have hh : star sh * sh = (8 : ℂ)⁻¹ := by
      rw [hsq_inv _ (by rw [nrN65Array_numHoriz]; decide), nrN65Array_numHoriz]; norm_num
    have hv : star sv * sv = (2 : ℂ)⁻¹ := by
      rw [hsq_inv _ (by rw [nrN65Array_numVert]; decide), nrN65Array_numVert]; norm_num
    calc star q * q = (star sf * sf) * (star sh * sh) * (star sv * sv) := by
          dsimp [q]; simp only [map_mul]; ring
      _ = (612 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hf, hh, hv]
  have hdot : star d₀ ⬝ᵥ d₁ =
      (2 : ℂ)⁻¹ * (1 - Complex.exp (((19 * Real.pi / 211 : ℝ) : ℂ) * Complex.I)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Pi.star_apply, hd0, hd1, ← mul_assoc, hqq]
    have hcoeff : (nrN65Array.numSubcarriers : ℂ) * (nrN65Array.numHoriz : ℂ) *
        ((612 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [nrN65Array_numSubcarriers, nrN65Array_numHoriz]; norm_num
    calc ∑ _n : Fin nrN65Array.numSubcarriers, ∑ _ih : Fin nrN65Array.numHoriz,
          ∑ iv : Fin nrN65Array.numVert, (612 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * e iv
        = (nrN65Array.numSubcarriers : ℂ) * (nrN65Array.numHoriz : ℂ) *
            ((612 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
            ∑ iv : Fin nrN65Array.numVert, e iv := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ = (2 : ℂ)⁻¹ * ∑ iv : Fin 2, e iv := by
          rw [hcoeff]
          congr 1
          exact Fintype.sum_equiv (finCongr nrN65Array_numVert) _ _ fun iv ↦ rfl
      _ = (2 : ℂ)⁻¹ * (1 - Complex.exp (((19 * Real.pi / 211 : ℝ) : ℂ) * Complex.I)) := by
          congr 1
          rw [Fin.sum_univ_two]
          simp only [e, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
            Complex.exp_zero, mul_one, Fin.val_one, Nat.cast_one, Real.cos_zero,
            nrN65Array_vertSpacing, nrN65Array_dlCenterFreq, nrN65Array_ulCenterFreq,
            nrN65Array_speedOfLight, nrN65Array_numVert]
          rw [show (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I by
                push_cast; ring,
              Complex.exp_pi_mul_I,
              show Complex.I * ((2 * Real.pi * (300000000 / (2 * 2110000000) *
                (2110000000 - 1920000000) / 300000000) : ℝ) : ℂ) =
                ((19 * Real.pi / 211 : ℝ) : ℂ) * Complex.I by push_cast; ring]
          ring
  have him : (star d₀ ⬝ᵥ d₁).im < 0 := by
    rw [hdot]
    simp only [Complex.mul_im, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
      Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub, zero_mul, add_zero]
    have hsin : 0 < Real.sin (19 * Real.pi / 211) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    norm_num
    linarith
  refine ⟨isPhysical_nrN65Array, hk, him, fun h0 ↦ ?_⟩
  have him0 := congrArg Complex.im h0
  rw [Complex.zero_im] at him0
  linarith

/-- Concrete FDD UPA family exhibiting an exact on-grid downlink basis column collision:
`N_f = 1`, `N_h = 1`, `N_v = 2`, `f^d = 2 f^u`, and `l_v = c / f^u`. -/
noncomputable def collisionArray (fΔ fU lh c : ℝ) : UpaArray where
  numSubcarriers := 1
  numHoriz := 1
  numVert := 2
  subcarrierSpacing := fΔ
  ulCenterFreq := fU
  dlCenterFreq := 2 * fU
  horizSpacing := lh
  vertSpacing := c / fU
  speedOfLight := c

@[simp] theorem collisionArray_numSubcarriers (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).numSubcarriers = 1 := by rfl

@[simp] theorem collisionArray_numHoriz (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).numHoriz = 1 := by rfl

@[simp] theorem collisionArray_numVert (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).numVert = 2 := by rfl

@[simp] theorem collisionArray_subcarrierSpacing (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).subcarrierSpacing = fΔ := by rfl

@[simp] theorem collisionArray_ulCenterFreq (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).ulCenterFreq = fU := by rfl

@[simp] theorem collisionArray_dlCenterFreq (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).dlCenterFreq = 2 * fU := by rfl

@[simp] theorem collisionArray_horizSpacing (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).horizSpacing = lh := by rfl

@[simp] theorem collisionArray_vertSpacing (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).vertSpacing = c / fU := by rfl

@[simp] theorem collisionArray_speedOfLight (fΔ fU lh c : ℝ) :
    (collisionArray fΔ fU lh c).speedOfLight = c := by rfl

/-- `collisionArray` satisfies `UpaArray.IsPhysical` whenever `f_Δ, f^u, l_h, c > 0`. -/
theorem isPhysical_collisionArray {fΔ fU lh c : ℝ}
    (hfΔ : 0 < fΔ) (hfU : 0 < fU) (hlh : 0 < lh) (hc : 0 < c) :
    (collisionArray fΔ fU lh c).IsPhysical := by
  rw [UpaArray.isPhysical_iff]
  simp only [collisionArray_numSubcarriers, collisionArray_numHoriz, collisionArray_numVert,
    collisionArray_subcarrierSpacing, collisionArray_ulCenterFreq, collisionArray_dlCenterFreq,
    collisionArray_horizSpacing, collisionArray_vertSpacing, collisionArray_speedOfLight]
  exact ⟨Nat.one_pos, Nat.one_pos, Nat.two_pos, hfΔ, hfU, by linarith, hlh, div_pos hc hfU, hc⟩

/-- On-grid column-collision refutation of Lemma 2 (`\ref{lemma digonal}`): on `collisionArray`
with distinct DFT columns `k₀ = (0, (0, 0))` and `k₁ = (0, (0, 1))` and on-grid Eq. (962) angles
`(θ₀, φ₀) = (π / 2, π / 2)` and `(θ₁, φ₁) = (π / 3, π / 2)`, the rotated basis vectors collide
(`d₀ = d₁`) and have inner product `star d₀ ⬝ᵥ d₁ = 1 ≠ 0`. -/
theorem lemma2_offDiag_false_onGrid_collision {fΔ fU lh c : ℝ}
    (hfΔ : 0 < fΔ) (hfU : 0 < fU) (hlh : 0 < lh) (hc : 0 < c) :
    let arr := collisionArray fΔ fU lh c
    let k₀ : Fin 1 × (Fin 1 × Fin 2) := (0, (0, 0))
    let k₁ : Fin 1 × (Fin 1 × Fin 2) := (0, (0, 1))
    let θ₀ : ℝ := Real.pi / 2
    let φ₀ : ℝ := Real.pi / 2
    let θ₁ : ℝ := Real.pi / 3
    let φ₁ : ℝ := Real.pi / 2
    let d₀ := dlBasisFromUlVec 1 1 2 arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
      arr.dlCenterFreq arr.speedOfLight θ₀ φ₀ (angleDelayCol 1 1 2 k₀)
    let d₁ := dlBasisFromUlVec 1 1 2 arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
      arr.dlCenterFreq arr.speedOfLight θ₁ φ₁ (angleDelayCol 1 1 2 k₁)
    arr.IsPhysical ∧ k₀ ≠ k₁ ∧
      arr.vertSpacing * arr.ulCenterFreq / arr.speedOfLight * Real.cos θ₀ = 0 / 2 ∧
      arr.vertSpacing * arr.ulCenterFreq / arr.speedOfLight * Real.cos θ₁ = 1 / 2 ∧
      d₀ = d₁ ∧ star d₀ ⬝ᵥ d₁ = 1 ∧ star d₀ ⬝ᵥ d₁ ≠ 0 := by
  dsimp only
  have hphys := isPhysical_collisionArray hfΔ hfU hlh hc
  have hne : ((0, (0, 0)) : Fin 1 × (Fin 1 × Fin 2)) ≠ (0, (0, 1)) := by decide
  have hgrid0 : (collisionArray fΔ fU lh c).vertSpacing * (collisionArray fΔ fU lh c).ulCenterFreq /
      (collisionArray fΔ fU lh c).speedOfLight * Real.cos (Real.pi / 2) = 0 / 2 := by
    simp [Real.cos_pi_div_two]
  have hgrid1 : (collisionArray fΔ fU lh c).vertSpacing * (collisionArray fΔ fU lh c).ulCenterFreq /
      (collisionArray fΔ fU lh c).speedOfLight * Real.cos (Real.pi / 3) = 1 / 2 := by
    simp [Real.cos_pi_div_three]
    field_simp [hfU.ne', hc.ne']
  have heq :
      dlBasisFromUlVec 1 1 2 (collisionArray fΔ fU lh c).horizSpacing
        (collisionArray fΔ fU lh c).vertSpacing (collisionArray fΔ fU lh c).ulCenterFreq
        (collisionArray fΔ fU lh c).dlCenterFreq (collisionArray fΔ fU lh c).speedOfLight
        (Real.pi / 2) (Real.pi / 2) (angleDelayCol 1 1 2 (0, (0, 0))) =
      dlBasisFromUlVec 1 1 2 (collisionArray fΔ fU lh c).horizSpacing
        (collisionArray fΔ fU lh c).vertSpacing (collisionArray fΔ fU lh c).ulCenterFreq
        (collisionArray fΔ fU lh c).dlCenterFreq (collisionArray fΔ fU lh c).speedOfLight
        (Real.pi / 3) (Real.pi / 2) (angleDelayCol 1 1 2 (0, (0, 1))) := by
    ext ⟨n, ⟨ih, iv⟩⟩
    fin_cases n
    fin_cases ih
    rw [dlBasisFromUlVec_col_apply, dlBasisFromUlVec_col_apply]
    fin_cases iv
    · simp [Matrix.unitaryDFT1D_apply, horizRotMatrix_apply, vertRotMatrix_apply]
    · simp only [Matrix.unitaryDFT1D_apply, Matrix.conjTranspose_apply, horizRotMatrix_apply,
        vertRotMatrix_apply, ↓reduceIte, Fin.isValue, Fin.val_zero, Nat.cast_zero, mul_zero,
        zero_div, neg_zero, Complex.exp_zero, Real.cos_pi_div_two, Complex.ofReal_zero,
        one_mul, Fin.val_one, Nat.cast_one, Real.cos_pi_div_three, mul_one,
        collisionArray_vertSpacing, collisionArray_dlCenterFreq, collisionArray_ulCenterFreq,
        collisionArray_speedOfLight]
      have hrot : (2 * Real.pi * (c / fU * (2 * fU - fU) / c) * (1 / 2) : ℝ) = Real.pi := by
        field_simp [hfU.ne', hc.ne']
        ring
      have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi * (c / fU * (2 * fU - fU) / c) *
          (1 / 2) : ℝ) : ℂ)) = -1 := by
        rw [hrot, mul_comm]
        exact Complex.exp_pi_mul_I
      have hexp2 : star (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)))) =
          -1 := by
        rw [Complex.star_def, ← Complex.exp_conj]
        have harg : (starRingEnd ℂ) (-(2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ))) =
            Real.pi * Complex.I := by
          simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            Complex.conj_natCast]
          norm_num
          ring
        rw [harg]
        exact Complex.exp_pi_mul_I
      rw [hexp1, star_mul', hexp2]
      ring
  have hdot :
      star (dlBasisFromUlVec 1 1 2 (collisionArray fΔ fU lh c).horizSpacing
        (collisionArray fΔ fU lh c).vertSpacing (collisionArray fΔ fU lh c).ulCenterFreq
        (collisionArray fΔ fU lh c).dlCenterFreq (collisionArray fΔ fU lh c).speedOfLight
        (Real.pi / 2) (Real.pi / 2) (angleDelayCol 1 1 2 (0, (0, 0)))) ⬝ᵥ
      dlBasisFromUlVec 1 1 2 (collisionArray fΔ fU lh c).horizSpacing
        (collisionArray fΔ fU lh c).vertSpacing (collisionArray fΔ fU lh c).ulCenterFreq
        (collisionArray fΔ fU lh c).dlCenterFreq (collisionArray fΔ fU lh c).speedOfLight
        (Real.pi / 3) (Real.pi / 2) (angleDelayCol 1 1 2 (0, (0, 1))) = 1 := by
    rw [← heq]
    exact lemma2_diag_dotProduct_self 1 1 2 _ _ _ _ _ _ _ _
  refine ⟨hphys, hne, hgrid0, hgrid1, heq, hdot, ?_⟩
  rw [hdot]
  exact one_ne_zero

/-! ### 2. Theorem 1: Lower-Bound & Full-Dim Refutations and Unitary Identity -/

private lemma pinv_eq_conjTranspose_of_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {D : Matrix m n ℂ} (hD : Dᴴ * D = 1) : D.pinv = Dᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hD, Matrix.mul_one]
  · rw [hD, Matrix.one_mul]
  · exact Matrix.isHermitian_mul_conjTranspose_self D
  · rw [hD]; exact Matrix.isHermitian_one

private lemma col_normSq_of_conjTranspose_mul {m n : Type*} [Fintype m]
    [DecidableEq n] {D : Matrix m n ℂ} (hD : Dᴴ * D = 1) (j : n) :
    ∑ r : m, ‖D r j‖ ^ 2 = 1 := by
  have hjj := congrFun (congrFun hD j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hre := congrArg Complex.re hjj
  simp only [Matrix.conjTranspose_apply, star_mul_self_eq_ofReal_normSq', Complex.one_re,
    Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- Exact additive decomposition of `jaddLinearNMSE` into signal projection squared error and
Gaussian noise variance when `D` has unit-norm columns, `0 < M`, and `S` is unitary. -/
theorem jaddLinearNMSE_eq_add {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (σ : ℝ) (h_tp : m → ℂ) :
    jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp =
      (∑ r : m, ‖h_tp r - ((D * D.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r : m, ‖h_tp r‖ ^ 2) +
        (N_s * M : ℝ) * σ ^ 2 / (∑ r : m, ‖h_tp r‖ ^ 2) := by
  let E := dlDopplerMatrix N_s M wD t_p
  let C : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
  let μ : Measure ((Fin N_s × Fin M) → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 C
  let v : m → ℂ := fun r ↦ h_tp r - ((D * D.pinv) *ᵥ h_tp) r
  let A : Matrix m (Fin N_s × Fin M) ℂ := D * dlDopplerMatrix N_s M wD t_p * S.pinvᵀ
  have hfirst : dlChannelPredictFirst D E h_tp = (D * D.pinv) *ᵥ h_tp := by
    rw [dlChannelPredictFirst_def, Matrix.mulVec_mulVec, mul_dlDopplerMatrix_mul_pinv hM]
  have hsecond : ∀ ω : (Fin N_s × Fin M) → ℂ,
      dlChannelPredictSecond D (dlDopplerMatrix N_s M wD t_p) S ω = A *ᵥ ω := fun ω ↦ by
    rw [dlChannelPredictSecond_def, Matrix.mulVec_mulVec]
  have hnorm_split : ∀ r : m, ∀ ω : (Fin N_s × Fin M) → ℂ,
      ‖h_tp r - (dlChannelPredictFirst D E h_tp r +
          dlChannelPredictSecond D E S ω r)‖ ^ 2 =
        ‖v r‖ ^ 2 + ‖(A *ᵥ ω) r‖ ^ 2 -
          2 * ((v r).re * ((A *ᵥ ω) r).re + (v r).im * ((A *ᵥ ω) r).im) := by
    intro r ω
    have hsub : h_tp r - (dlChannelPredictFirst D E h_tp r +
        dlChannelPredictSecond D E S ω r) = v r - (A *ᵥ ω) r := by
      rw [hfirst]
      dsimp [E]
      rw [hsecond ω]
      dsimp [v]
      ring
    rw [hsub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have hvnorm : ‖v r‖ ^ 2 = (v r).re ^ 2 + (v r).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have hunorm : ‖(A *ᵥ ω) r‖ ^ 2 = ((A *ᵥ ω) r).re ^ 2 + ((A *ᵥ ω) r).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    rw [hvnorm, hunorm]
    ring
  have hmem : ∀ r : m, MemLp (fun ω : (Fin N_s × Fin M) → ℂ ↦ (A *ᵥ ω) r) 2 μ := fun r ↦ by
    have hsum : (fun ω : (Fin N_s × Fin M) → ℂ ↦ (A *ᵥ ω) r) =
        fun ω ↦ ∑ c : Fin N_s × Fin M, A r c * ω c := rfl
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun c _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C c 2 (by norm_num)).const_mul
        (A r c)
  have hint_const : ∀ r : m, Integrable (fun _ : (Fin N_s × Fin M) → ℂ ↦ ‖v r‖ ^ 2) μ :=
    fun _ ↦ integrable_const _
  have hint_u : ∀ r : m, Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦ ‖(A *ᵥ ω) r‖ ^ 2) μ :=
    fun r ↦ (hmem r).norm.integrable_sq
  have hint_add : ∀ r : m,
      Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦ ‖v r‖ ^ 2 + ‖(A *ᵥ ω) r‖ ^ 2) μ :=
    fun r ↦ (hint_const r).add (hint_u r)
  have hint_row : ∀ r : m, Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦ (A *ᵥ ω) r) μ :=
    fun r ↦ (hmem r).integrable one_le_two
  have hint_cross : ∀ r : m, Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦
      2 * ((v r).re * ((A *ᵥ ω) r).re + (v r).im * ((A *ᵥ ω) r).im)) μ := by
    intro r
    have hre : Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦ ((A *ᵥ ω) r).re) μ :=
      Complex.reCLM.integrable_comp (hint_row r)
    have him : Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦ ((A *ᵥ ω) r).im) μ :=
      Complex.imCLM.integrable_comp (hint_row r)
    exact ((hre.const_mul _).add (him.const_mul _)).const_mul 2
  have hzero_cross : ∀ r : m,
      ∫ ω : (Fin N_s × Fin M) → ℂ,
        2 * ((v r).re * ((A *ᵥ ω) r).re + (v r).im * ((A *ᵥ ω) r).im) ∂μ = 0 := by
    intro r
    let f : ((Fin N_s × Fin M) → ℂ) → ℝ := fun ω ↦
      2 * ((v r).re * ((A *ᵥ ω) r).re + (v r).im * ((A *ᵥ ω) r).im)
    have hrot : μ.map (fun z : (Fin N_s × Fin M) → ℂ ↦ (-1 : ℂ) • z) = μ :=
      TauCeti.Probability.properComplexGaussianMeasure_centered_rotation C (by norm_num)
    have hmeas : Measurable (fun z : (Fin N_s × Fin M) → ℂ ↦ (-1 : ℂ) • z) :=
      (continuous_const_smul (-1 : ℂ)).measurable
    have hf_neg : ∀ ω, f ((-1 : ℂ) • ω) = -f ω := fun ω ↦ by
      simp only [f, neg_one_smul, Matrix.mulVec_neg, Pi.neg_apply, Complex.neg_re, Complex.neg_im]
      ring
    have hsym : ∫ ω, f ω ∂μ = ∫ ω, -f ω ∂μ := by
      conv_lhs => rw [← hrot]
      rw [integral_map hmeas.aemeasurable (by rw [hrot]; exact (hint_cross r).aestronglyMeasurable)]
      simp_rw [hf_neg]
    rw [integral_neg] at hsym
    change ∫ ω, f ω ∂μ = 0
    linarith
  have hrow_int : ∀ r : m,
      ∫ ω : (Fin N_s × Fin M) → ℂ, ‖h_tp r - (dlChannelPredictFirst D E h_tp r +
          dlChannelPredictSecond D E S ω r)‖ ^ 2 ∂μ =
        ‖v r‖ ^ 2 + ∫ ω : (Fin N_s × Fin M) → ℂ, ‖(A *ᵥ ω) r‖ ^ 2 ∂μ := by
    intro r
    simp_rw [hnorm_split r]
    rw [integral_sub (hint_add r) (hint_cross r), integral_add (hint_const r) (hint_u r),
      integral_const, hzero_cross r, sub_zero]
    simp [μ]
  have hsum_int :
      ∫ ω : (Fin N_s × Fin M) → ℂ,
          (∑ r : m, ‖h_tp r - (dlChannelPredictFirst D E h_tp r +
            dlChannelPredictSecond D E S ω r)‖ ^ 2) ∂μ =
        (∑ r : m, ‖v r‖ ^ 2) + (N_s * M : ℝ) * σ ^ 2 := by
    have hint_all : ∀ r : m, Integrable (fun ω : (Fin N_s × Fin M) → ℂ ↦
        ‖h_tp r - (dlChannelPredictFirst D E h_tp r +
          dlChannelPredictSecond D E S ω r)‖ ^ 2) μ := by
      intro r
      simp_rw [hnorm_split r]
      exact (hint_add r).sub (hint_cross r)
    rw [integral_finsetSum _ fun r _ ↦ hint_all r]
    simp_rw [hrow_int, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finsetSum _ fun r _ ↦ hint_u r]
    have hnoise := integral_normSq_dlChannelPredictSecond D hD wD t_p S hS σ
    simp_rw [hsecond] at hnoise
    exact hnoise
  rw [jaddLinearNMSE_def, integral_div, hsum_int, add_div]

/-- Full-dimension identity refutation for Theorem 1 (`\ref{Theorem Ns}`, Eq. (984)): on
`collisionArray` with `N_s = N_f * N_t = 2`, the full-size rotated basis matrix `D` has rank
strictly less than `2` and satisfies `D * D† ≠ 1`. -/
theorem theorem1_fullDim_identity_false_of_collision {fΔ fU lh c : ℝ}
    (hfΔ : 0 < fΔ) (hfU : 0 < fU) (hlh : 0 < lh) (hc : 0 < c) :
    let arr := collisionArray fΔ fU lh c
    let idx : Fin 2 → Fin 1 × (Fin 1 × Fin 2) := fun j ↦ if j = 0 then (0, (0, 0)) else (0, (0, 1))
    let θ : Fin 2 → ℝ := fun j ↦ if j = 0 then Real.pi / 2 else Real.pi / 3
    let φ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    let D := dlBasisMatrixFromGrid 1 1 2 2 arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
      arr.dlCenterFreq arr.speedOfLight idx θ φ
    D.rank < 2 ∧ D * D.pinv ≠ 1 := by
  dsimp only
  let arr := collisionArray fΔ fU lh c
  let idx : Fin 2 → Fin 1 × (Fin 1 × Fin 2) := fun j ↦ if j = 0 then (0, (0, 0)) else (0, (0, 1))
  let θ : Fin 2 → ℝ := fun j ↦ if j = 0 then Real.pi / 2 else Real.pi / 3
  let φ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  set D := dlBasisMatrixFromGrid 1 1 2 2 arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
    arr.dlCenterFreq arr.speedOfLight idx θ φ
  have hcoll := (lemma2_offDiag_false_onGrid_collision hfΔ hfU hlh hc).2.2.2.2.1
  have hcol : ∀ j : Fin 2, D.col j = D.col 0 := by
    intro j
    fin_cases j
    · rfl
    · ext r
      simp only [Matrix.col_apply, D, dlBasisMatrixFromGrid_apply, idx, θ, φ, arr]
      simpa using (congrFun hcoll r).symm
  have hrange : Set.range D.col ⊆ ({D.col 0} : Set _) := by
    rintro _ ⟨j, rfl⟩
    rw [hcol j]
    exact Set.mem_singleton _
  have hrank : D.rank < 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle1 : Module.finrank ℂ (Submodule.span ℂ (Set.range D.col)) ≤
        Module.finrank ℂ (Submodule.span ℂ ({D.col 0} : Set (Fin 1 × (Fin 1 × Fin 2) → ℂ))) :=
      Submodule.finrank_mono (Submodule.span_mono hrange)
    have hle2 :
        Module.finrank ℂ (Submodule.span ℂ ({D.col 0} : Set (Fin 1 × (Fin 1 × Fin 2) → ℂ))) ≤ 1 :=
      (finrank_span_le_card ({D.col 0} : Set _)).trans (by simp)
    omega
  refine ⟨hrank, fun h1 ↦ ?_⟩
  have hrank1 :
      (D * D.pinv).rank = (1 : Matrix (Fin 1 × (Fin 1 × Fin 2)) (Fin 1 × (Fin 1 × Fin 2)) ℂ).rank :=
    congrArg Matrix.rank h1
  have hr_id : (1 : Matrix (Fin 1 × (Fin 1 × Fin 2)) (Fin 1 × (Fin 1 × Fin 2)) ℂ).rank = 2 := by
    rw [Matrix.rank_one]
    decide
  have hr_prod : (D * D.pinv).rank = D.rank :=
    (Matrix.isMoorePenroseInverse_pinv D).isInnerInverse.rank_mul_left
  omega

/-- Sound unitary identity for Theorem 1 (`\ref{Theorem Ns}`, Eq. `\eqref{theorem Ns equation}`):
when `D` IS genuinely unitary (`D * Dᴴ = 1`, `Dᴴ * D = 1`), `0 < M`, `S` is unitary (`S * Sᴴ = 1`),
`0 < σ`, and `h_tp ≠ 0`, `jaddLinearNMSE D E S σ h_tp = (N_s * M : ℝ) * σ ^ 2 / ∑ r, ‖h_tp r‖ ^ 2`,
it is strictly positive, and `jaddDbError D E S σ h_tp = 10 * log₁₀(...)`. -/
theorem theorem1_unitary_equality {m : Type*} [Fintype m] [DecidableEq m] {N_s M : ℕ}
    (hM : 0 < M) (D : Matrix m (Fin N_s) ℂ) (hD1 : D * Dᴴ = 1) (hD2 : Dᴴ * D = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    {σ : ℝ} (hσ : 0 < σ) {h_tp : m → ℂ} (hh : h_tp ≠ 0) :
    0 < jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp ∧
      jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp =
        (N_s * M : ℝ) * σ ^ 2 / ∑ r : m, ‖h_tp r‖ ^ 2 ∧
      jaddDbError D (dlDopplerMatrix N_s M wD t_p) S σ h_tp =
        10 * Real.logb 10 ((N_s * M : ℝ) * σ ^ 2 / ∑ r : m, ‖h_tp r‖ ^ 2) := by
  have hpinv : D.pinv = Dᴴ := pinv_eq_conjTranspose_of_conjTranspose_mul hD2
  have hcol : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1 :=
    fun j ↦ col_normSq_of_conjTranspose_mul hD2 j
  have hlin : jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp =
      (N_s * M : ℝ) * σ ^ 2 / ∑ r : m, ‖h_tp r‖ ^ 2 := by
    rw [jaddLinearNMSE_eq_add hM D hcol wD t_p S hS σ h_tp, hpinv, hD1, Matrix.one_mulVec]
    simp
  have hnorm_pos := sum_normSq_pos_of_ne_zero hh
  obtain ⟨r0, _⟩ := Function.ne_iff.mp hh
  have hNs_pos : 0 < N_s := by
    by_contra h0
    have hNs0 : N_s = 0 := by omega
    subst hNs0
    have hdiag := congrFun (congrFun hD1 r0) r0
    simp at hdiag
  have hpos : 0 < jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp := by
    rw [hlin]
    positivity
  refine ⟨hpos, hlin, ?_⟩
  rw [jaddDbError_def, hlin]

/-- Physical 1-path realization witness for `d₀`: for any `scale > 0`, there exists a physical
channel `ch : MultipathChannel 1` (`ch.IsPhysical`, nonzero speed, zero delay, `θ = φ = π / 2`)
such that `dlChannelVec nrN65Array ch 0 = (scale : ℂ) • d₀`. -/
theorem exists_nrN65Array_physical_channel_eq_smul_d0 {scale : ℝ} (hscale : 0 < scale) :
    ∃ ch : MultipathChannel 1, ch.IsPhysical ∧
      dlChannelVec nrN65Array ch 0 =
        (scale : ℂ) • dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz
          nrN65Array.numVert nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
          nrN65Array.dlCenterFreq nrN65Array.speedOfLight (Real.pi / 2) (Real.pi / 2)
          (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
            (⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numSubcarriers.symm⟩,
              (⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numHoriz.symm⟩,
               ⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numVert.symm⟩))) := by
  have : NeZero nrN65Array.numSubcarriers := ⟨by rw [nrN65Array_numSubcarriers]; decide⟩
  have : NeZero nrN65Array.numHoriz := ⟨by rw [nrN65Array_numHoriz]; decide⟩
  have : NeZero nrN65Array.numVert := ⟨by rw [nrN65Array_numVert]; decide⟩
  let N : ℝ := (nrN65Array.numSubcarriers * nrN65Array.numHoriz * nrN65Array.numVert : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]; rw [nrN65Array_numSubcarriers, nrN65Array_numHoriz, nrN65Array_numVert]; norm_num
  let ch : MultipathChannel 1 := {
    ulGain := fun _ ↦ 1, dlGain := fun _ ↦ ((scale / Real.sqrt N : ℝ) : ℂ),
    zenith := fun _ ↦ Real.pi / 2, azimuth := fun _ ↦ Real.pi / 2, delay := fun _ ↦ 0,
    speedAngleCos := fun _ ↦ 1, velocity := 100
  }
  have hphys : ch.IsPhysical := by
    rw [MultipathChannel.isPhysical_iff]
    refine ⟨Nat.one_pos, by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ one_ne_zero,
      fun _ ↦ Complex.ofReal_ne_zero.mpr (div_pos hscale (Real.sqrt_pos.mpr hN_pos)).ne'⟩
  have hgrid := onGrid_dlBasisFromUlVec_eq_inv_sqrt
    (N_f := nrN65Array.numSubcarriers) (N_h := nrN65Array.numHoriz) (N_v := nrN65Array.numVert)
    (fΔ := nrN65Array.subcarrierSpacing) (lh := nrN65Array.horizSpacing)
    (lv := nrN65Array.vertSpacing) (fU := nrN65Array.ulCenterFreq)
    (fD := nrN65Array.dlCenterFreq) (c := nrN65Array.speedOfLight)
    (τ := 0) (θ := Real.pi / 2) (φ := Real.pi / 2)
    (k_f := ⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numSubcarriers.symm⟩)
    (k_h := ⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numHoriz.symm⟩)
    (k_v := ⟨0, Nat.lt_of_lt_of_eq (by decide) nrN65Array_numVert.symm⟩)
    (by simp) (by simp [Real.cos_pi_div_two]) (by simp [Real.cos_pi_div_two])
  rw [angleDelayMatrix_mulVec_single] at hgrid
  refine ⟨ch, hphys, ?_⟩
  rw [dlChannelVec_eq_sum, Fin.sum_univ_one]
  dsimp only [ch]
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [hgrid]
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_inv]
  dsimp only [N]; ring

/-- Unit norm and orthogonal projector invariance for a single rotated downlink DFT column `d`
and its single-column basis matrix `D₁ = [d]`. -/
theorem singleCol_dlBasis_props (arr : UpaArray) (harr : arr.IsPhysical)
    (k : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert)) (θ φ : ℝ) :
    let d := dlBasisFromUlVec arr.numSubcarriers arr.numHoriz arr.numVert
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight θ φ
      (angleDelayCol arr.numSubcarriers arr.numHoriz arr.numVert k)
    let D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ θ) (fun _ ↦ φ)
    ∑ r, ‖d r‖ ^ 2 = 1 ∧ (∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1) ∧
      (D₁ * D₁.pinv) *ᵥ d = d := by
  intro d D₁
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, _, _, _, _, _, _⟩
  have : NeZero arr.numSubcarriers := ⟨hNf.ne'⟩
  have : NeZero arr.numHoriz := ⟨hNh.ne'⟩
  have : NeZero arr.numVert := ⟨hNv.ne'⟩
  have hd_norm : ∑ r, ‖d r‖ ^ 2 = 1 :=
    unit_norm_dlBasisFromUlVec arr.numSubcarriers arr.numHoriz arr.numVert
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight θ φ k
  have hD1_cols : ∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1 :=
    dlBasisMatrixFromGrid_sum_normSq_col arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ θ) (fun _ ↦ φ)
  have hd_mulVec : d = D₁ *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [D₁, dlBasisMatrixFromGrid_apply, mul_one, d]
  have hproj1 : (D₁ * D₁.pinv) *ᵥ d = d := by
    conv_lhs => rw [hd_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.mul_pinv_mul_self, ← hd_mulVec]
  exact ⟨hd_norm, hD1_cols, hproj1⟩

/-- Counterexample refuting the lower-bound claim of Theorem 1 (`\ref{Theorem Ns}`): on
`nrN65Array` (`N_f * N_t = 9792`) with `M = 1`, `σ > 0`, `S = 1`, and `h^d = d₀` (`‖h^d‖² = 1`),
choosing sparse `N_s = 1` (`D₁ = [d₀]`) yields `jaddLinearNMSE = σ ^ 2` and
`jaddDbError = 10 * Real.logb 10 (σ ^ 2)`, whereas ANY unitary full-size choice `D_full`
(`N_s = 9792`, `D_full * D_fullᴴ = 1`, `D_fullᴴ * D_full = 1`) yields
`jaddLinearNMSE = 9792 * σ ^ 2 > σ ^ 2` and strictly larger dB error. -/
theorem theorem1_lowerBound_false {σ : ℝ} (hσ : 0 < σ)
    (wD₁ : Fin 1 → Fin 1 → ℝ)
    (D_full :
      Matrix (Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert))
        (Fin (nrN65Array.numSubcarriers * nrN65Array.numAntennas)) ℂ)
    (hDf1 : D_full * D_fullᴴ = 1) (hDf2 : D_fullᴴ * D_full = 1)
    (wD_full : Fin (nrN65Array.numSubcarriers * nrN65Array.numAntennas) → Fin 1 → ℝ)
    (S_full : Matrix (Fin (nrN65Array.numSubcarriers * nrN65Array.numAntennas) × Fin 1)
      (Fin (nrN65Array.numSubcarriers * nrN65Array.numAntennas) × Fin 1) ℂ)
    (hSf : S_full * S_fullᴴ = 1) (t_p : ℝ) :
    let k₀ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
      (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
        (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨0, by rw [nrN65Array_numVert]; decide⟩))
    let d₀ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
      nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
      nrN65Array.dlCenterFreq nrN65Array.speedOfLight (Real.pi / 2) (Real.pi / 2)
      (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₀)
    let D₁ := dlBasisMatrixFromGrid nrN65Array.numSubcarriers nrN65Array.numHoriz
      nrN65Array.numVert 1 nrN65Array.horizSpacing nrN65Array.vertSpacing
      nrN65Array.ulCenterFreq nrN65Array.dlCenterFreq nrN65Array.speedOfLight
      (fun _ ↦ k₀) (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2)
    let E₁ := dlDopplerMatrix 1 1 wD₁ t_p
    let E_full := dlDopplerMatrix (nrN65Array.numSubcarriers * nrN65Array.numAntennas) 1 wD_full t_p
    jaddLinearNMSE D₁ E₁ 1 σ d₀ = σ ^ 2 ∧
      jaddDbError D₁ E₁ 1 σ d₀ = 10 * Real.logb 10 (σ ^ 2) ∧
      jaddLinearNMSE D_full E_full S_full σ d₀ = 9792 * σ ^ 2 ∧
      jaddLinearNMSE D₁ E₁ 1 σ d₀ < jaddLinearNMSE D_full E_full S_full σ d₀ ∧
      jaddDbError D₁ E₁ 1 σ d₀ < jaddDbError D_full E_full S_full σ d₀ ∧
      ¬ (jaddLinearNMSE D_full E_full S_full σ d₀ ≤ jaddLinearNMSE D₁ E₁ 1 σ d₀) ∧
      (∃ ch : MultipathChannel 1, ch.IsPhysical ∧ dlChannelVec nrN65Array ch 0 = d₀) := by
  intro k₀ d₀ D₁ E₁ E_full
  have hprops :=
    singleCol_dlBasis_props nrN65Array isPhysical_nrN65Array k₀ (Real.pi / 2) (Real.pi / 2)
  change ∑ r, ‖d₀ r‖ ^ 2 = 1 ∧ (∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1) ∧
    (D₁ * D₁.pinv) *ᵥ d₀ = d₀ at hprops
  rcases hprops with ⟨hd_norm, hD1_cols, hproj1⟩
  have hd_ne : d₀ ≠ 0 := by
    intro h0
    have hsum0 : ∑ r, ‖d₀ r‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hnmse1 : jaddLinearNMSE D₁ E₁ 1 σ d₀ = σ ^ 2 := by
    rw [jaddLinearNMSE_eq_add Nat.one_pos D₁ hD1_cols wD₁ t_p 1 (by simp) σ d₀, hproj1, hd_norm]
    simp
  have hfull_cnt : (nrN65Array.numSubcarriers * nrN65Array.numAntennas : ℝ) = 9792 := by
    rw [nrN65Array_numSubcarriers, nrN65Array_numAntennas]
    norm_num
  have hnmse_full : jaddLinearNMSE D_full E_full S_full σ d₀ = 9792 * σ ^ 2 := by
    have hunit :=
      (theorem1_unitary_equality Nat.one_pos D_full hDf1 hDf2 wD_full t_p S_full hSf hσ hd_ne).2.1
    dsimp only [E_full]
    rw [hunit, hd_norm, div_one, Nat.cast_mul, hfull_cnt]
    norm_num
  have hlt_lin : σ ^ 2 < 9792 * σ ^ 2 := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  have hlt_db : 10 * Real.logb 10 (σ ^ 2) < 10 * Real.logb 10 (9792 * σ ^ 2) := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (sq_pos_of_pos hσ) hlt_lin
    linarith
  have hwit : ∃ ch : MultipathChannel 1, ch.IsPhysical ∧ dlChannelVec nrN65Array ch 0 = d₀ := by
    simpa only [Complex.ofReal_one, one_smul] using
      exists_nrN65Array_physical_channel_eq_smul_d0 one_pos
  refine ⟨hnmse1, ?_, hnmse_full, ?_, ?_, ?_, hwit⟩
  · rw [jaddDbError_def, hnmse1]
  · rw [hnmse1, hnmse_full]; exact hlt_lin
  · rw [jaddDbError_def, jaddDbError_def, hnmse1, hnmse_full]; exact hlt_db
  · rw [hnmse1, hnmse_full]; exact not_le_of_gt hlt_lin

end Papers.arxiv_2202_05564
