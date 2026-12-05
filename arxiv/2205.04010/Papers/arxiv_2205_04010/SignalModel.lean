module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihang Lu, Fan Liu, Lajos Hanzo, "The
   Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction",
   arXiv:2205.04010 (v1), https://arxiv.org/abs/2205.04010, DOI:
   https://doi.org/10.1109/TVT.2022.3210307. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Monostatic ISAC System Model: Sensing, Communication, Estimation, and Detection

This module formalizes Section II of Shihang Lu, Fan Liu, and Lajos Hanzo,
*The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction*
(`arXiv:2205.04010v1`):
1. Uniform linear array transmit and receive steering vectors and spatial path correlation;
2. Sensing echo signal model, clutter-plus-noise covariance, SCNR, and MVDR receive beamforming;
3. Rician fading MISO communication channel, SNR, and phase-aligned transmit precoding;
4. Linear Bayesian MMSE channel reflection estimator and ridge-regression optimality;
5. Neyman–Pearson $\chi_2^2$ target detector threshold, detection probability, and monotonicity.

## Main declarations
- `txSteeringVec`, `rxSteeringVec`, `steeringCorr`: steering vectors and correlation factor $b$.
- `clutterCov`, `scnr`, `mvdrBeamformer`: sensing covariance, SCNR, and optimal MVDR filter.
- `scnr_le_scnr_mvdrBeamformer`: global SCNR optimality of the MVDR beamformer.
- `ricianChannel`, `commWeight`, `commSnr`, `alignedPrecoder`: Rician channel and phase alignment.
- `lmmseMatrix`, `lmmseEstimator`, `lmmseEstimator_minimizes_ridge`: Bayesian LMMSE estimator.
- `chiSq2Cdf`, `chiSq2InvCdf`, `npThreshold`, `detectionProb`: Neyman–Pearson target detector.

## Source correspondence
- `arXiv:2205.04010v1`, Section II-A (`\label{sensing signal}`–`\label{optimal SCNR}`),
  Section II-B (`\label{communication signal}`–`\label{SNR}`),
  Section II-C (`\label{Bayesian Estimation Model}`–`\label{Estimater SCNR}`),
  Section II-D (Eqs. (13)–(15)), and Section III-A.

## Formalization Notes
- In Eq. (17) (`\label{precoding matrix}`, line 398), $\mathbf{h}^H \mathbf{F}\mathbf{s}$ carries
  $\overline{\alpha_k} s_k$ rather than $\alpha_k s_k$, so phase compensation requires
  $g_k = \angle(\overline{\alpha_k} s_k)$.
-/

public section

namespace Papers.arxiv_2205_04010

open scoped Matrix ComplexOrder

/-! ### 1. Steering Vectors and Spatial Correlation -/

/-- Normalized uniform linear array transmit steering vector
$\mathbf{a}(\theta) \in \mathbb{C}^{N_T}$ with entries
$\frac{1}{\sqrt{N_T}} e^{-j \pi m \sin\theta}$. -/
noncomputable def txSteeringVec (N_T : ℕ) (θ : ℝ) : Fin N_T → ℂ :=
  fun m ↦ ((1 / Real.sqrt N_T : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (Real.pi : ℂ) * ((m : ℕ) : ℂ) * (Real.sin θ : ℂ))

/-- Normalized uniform linear array receive steering vector
$\mathbf{b}(\theta) \in \mathbb{C}^{N_R}$ with entries
$\frac{1}{\sqrt{N_R}} e^{-j \pi m \sin\theta}$. -/
noncomputable def rxSteeringVec (N_R : ℕ) (θ : ℝ) : Fin N_R → ℂ :=
  fun m ↦ ((1 / Real.sqrt N_R : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (Real.pi : ℂ) * ((m : ℕ) : ℂ) * (Real.sin θ : ℂ))

/-- Evaluation of `txSteeringVec` at antenna index `m`. -/
@[simp]
lemma txSteeringVec_apply (N_T : ℕ) (θ : ℝ) (m : Fin N_T) :
    txSteeringVec N_T θ m = ((1 / Real.sqrt N_T : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * ((m : ℕ) : ℂ) * (Real.sin θ : ℂ)) := by
  unfold txSteeringVec
  rfl

/-- Evaluation of `rxSteeringVec` at antenna index `m`. -/
@[simp]
lemma rxSteeringVec_apply (N_R : ℕ) (θ : ℝ) (m : Fin N_R) :
    rxSteeringVec N_R θ m = ((1 / Real.sqrt N_R : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * ((m : ℕ) : ℂ) * (Real.sin θ : ℂ)) := by
  unfold rxSteeringVec
  rfl

private lemma star_mul_self_complex (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma complex_sum_normSq_eq {n : Type*} [Fintype n] (u : n → ℂ) :
    ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) = star u ⬝ᵥ u := by
  simp [dotProduct, Pi.star_apply, star_mul_self_complex]

private lemma unit_exp_angle_normSq (x : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * (x : ℂ))) = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    ← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Unit-norm property $\mathbf{b}^H(\theta)\mathbf{b}(\theta) = 1$ for $N_R > 0$. -/
lemma rxSteeringVec_dot_self {N_R : ℕ} (hN : 0 < N_R) (θ : ℝ) :
    star (rxSteeringVec N_R θ) ⬝ᵥ rxSteeringVec N_R θ = 1 := by
  have hN_pos : (0 : ℝ) < N_R := Nat.cast_pos.mpr hN
  have hterm : ∀ m : Fin N_R,
      star (rxSteeringVec N_R θ m) * rxSteeringVec N_R θ m =
        (((1 / (N_R : ℝ) : ℝ)) : ℂ) := by
    intro m
    rw [rxSteeringVec_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hexp :
        Complex.normSq (Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ))) = 1 := by
      have heq : -Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ) =
          -Complex.I * ((Real.pi * (m : ℕ) * Real.sin θ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, unit_exp_angle_normSq]
    calc
      (((1 / Real.sqrt N_R : ℝ) : ℂ) *
          starRingEnd ℂ (Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ)))) *
        (((1 / Real.sqrt N_R : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ)))
        = (((1 / Real.sqrt N_R : ℝ) * (1 / Real.sqrt N_R : ℝ) : ℝ) : ℂ) *
            (starRingEnd ℂ (Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ))) *
              Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ))) := by
          push_cast
          ring
      _ = (((1 / Real.sqrt N_R : ℝ) * (1 / Real.sqrt N_R : ℝ) : ℝ) : ℂ) *
            (Complex.normSq
              (Complex.exp (-Complex.I * ↑Real.pi * ↑(m : ℕ) * ↑(Real.sin θ))) : ℂ) := by
          rw [star_mul_self_complex]
      _ = (((1 / (N_R : ℝ) : ℝ)) : ℂ) := by
          rw [hexp, Complex.ofReal_one, mul_one, one_div_mul_one_div,
            Real.mul_self_sqrt hN_pos.le]
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-- Unit-norm property $\mathbf{a}^H(\theta)\mathbf{a}(\theta) = 1$ for $N_T > 0$. -/
lemma txSteeringVec_dot_self {N_T : ℕ} (hN : 0 < N_T) (θ : ℝ) :
    star (txSteeringVec N_T θ) ⬝ᵥ txSteeringVec N_T θ = 1 :=
  rxSteeringVec_dot_self hN θ

/-- Non-vanishing of `rxSteeringVec` when $N_R > 0$. -/
lemma rxSteeringVec_ne_zero {N_R : ℕ} (hN : 0 < N_R) (θ : ℝ) :
    rxSteeringVec N_R θ ≠ 0 := by
  intro h0
  have h1 := rxSteeringVec_dot_self hN θ
  rw [h0, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- Spatial correlation coefficient
$b(\theta_0, \theta_1) = |\mathbf{b}^H(\theta_0)\mathbf{b}(\theta_1)|^2$
between target angle $\theta_0$ and clutter angle $\theta_1$. -/
noncomputable def steeringCorr (N_R : ℕ) (θ₀ θ₁ : ℝ) : ℝ :=
  Complex.normSq (star (rxSteeringVec N_R θ₀) ⬝ᵥ rxSteeringVec N_R θ₁)

/-- Definition unfolding lemma for `steeringCorr`. -/
lemma steeringCorr_def (N_R : ℕ) (θ₀ θ₁ : ℝ) :
    steeringCorr N_R θ₀ θ₁ =
      Complex.normSq (star (rxSteeringVec N_R θ₀) ⬝ᵥ rxSteeringVec N_R θ₁) := by
  unfold steeringCorr
  rfl

/-- Non-negativity of the spatial correlation factor $b(\theta_0, \theta_1)$. -/
lemma steeringCorr_nonneg (N_R : ℕ) (θ₀ θ₁ : ℝ) : 0 ≤ steeringCorr N_R θ₀ θ₁ :=
  Complex.normSq_nonneg _

/-- Self-correlation $b(\theta, \theta) = 1$ for $N_R > 0$. -/
lemma steeringCorr_self {N_R : ℕ} (hN : 0 < N_R) (θ : ℝ) :
    steeringCorr N_R θ θ = 1 := by
  rw [steeringCorr_def, rxSteeringVec_dot_self hN θ, Complex.normSq_one]

private lemma normSq_star_dotProduct_le {n : Type*} [Fintype n] (u v : n → ℂ) :
    Complex.normSq (star u ⬝ᵥ v) ≤
      (∑ i, Complex.normSq (u i)) * (∑ i, Complex.normSq (v i)) := by
  have htri : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc
      ‖star u ⬝ᵥ v‖ = ‖∑ i, star (u i) * v i‖ := rfl
      _ ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  have hsq : Complex.normSq (star u ⬝ᵥ v) ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact htri)
  refine hsq.trans (hcs.trans_eq ?_)
  simp [Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz upper bound $b(\theta_0, \theta_1) \le 1$ for $N_R > 0$. -/
lemma steeringCorr_le_one {N_R : ℕ} (hN : 0 < N_R) (θ₀ θ₁ : ℝ) :
    steeringCorr N_R θ₀ θ₁ ≤ 1 := by
  have hsum : ∀ θ : ℝ, ∑ m : Fin N_R, Complex.normSq (rxSteeringVec N_R θ m) = 1 := by
    intro θ
    apply Complex.ofReal_injective
    rw [complex_sum_normSq_eq, rxSteeringVec_dot_self hN θ, Complex.ofReal_one]
  rw [steeringCorr_def]
  calc
    Complex.normSq (star (rxSteeringVec N_R θ₀) ⬝ᵥ rxSteeringVec N_R θ₁)
      ≤ (∑ m, Complex.normSq (rxSteeringVec N_R θ₀ m)) *
          (∑ m, Complex.normSq (rxSteeringVec N_R θ₁ m)) :=
        normSq_star_dotProduct_le _ _
    _ = 1 * 1 := by rw [hsum θ₀, hsum θ₁]
    _ = 1 := one_mul 1

/-! ### 2. Sensing Signal Model and MVDR Receive Beamforming -/

/-- Sensing echo vector $\mathbf{y}_r \in \mathbb{C}^{N_R}$ combining the LoS target echo,
$K - 1$ NLoS clutter echoes, and receiver noise $\mathbf{z}_r$ (Eq. (1)). -/
noncomputable def sensingEcho (N_T N_R K : ℕ) (β : Fin K → ℂ) (p : Fin K → ℝ)
    (θ : Fin K → ℝ) (F : Matrix (Fin N_T) (Fin K) ℂ) (s : Fin K → ℂ)
    (z_r : Fin N_R → ℂ) : Fin N_R → ℂ :=
  (∑ k : Fin K,
    (β k * ((Real.sqrt (p k) : ℝ) : ℂ) *
      (star (txSteeringVec N_T (θ k)) ⬝ᵥ (F *ᵥ s))) • rxSteeringVec N_R (θ k)) + z_r

/-- Unfolding lemma for `sensingEcho`. -/
lemma sensingEcho_def (N_T N_R K : ℕ) (β : Fin K → ℂ) (p : Fin K → ℝ)
    (θ : Fin K → ℝ) (F : Matrix (Fin N_T) (Fin K) ℂ) (s : Fin K → ℂ)
    (z_r : Fin N_R → ℂ) :
    sensingEcho N_T N_R K β p θ F s z_r =
      (∑ k : Fin K,
        (β k * ((Real.sqrt (p k) : ℝ) : ℂ) *
          (star (txSteeringVec N_T (θ k)) ⬝ᵥ (F *ᵥ s))) • rxSteeringVec N_R (θ k)) + z_r := by
  unfold sensingEcho
  rfl

/-- Normalized clutter covariance matrix
$\boldsymbol{\Sigma} = \sum_{k=1}^{K-1} \frac{p_k |s_k \beta_k|^2}{\sigma_R^2}
\mathbf{b}(\theta_k)\mathbf{b}^H(\theta_k)$ from Eq. (3). -/
noncomputable def clutterCov (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ k ∈ Finset.univ.erase (0 : Fin K),
    (((p k * Complex.normSq (s k * β k)) / σ_R_sq : ℝ) : ℂ) •
      Matrix.vecMulVec (rxSteeringVec N_R (θ k)) (star (rxSteeringVec N_R (θ k)))

/-- Unfolding lemma for `clutterCov`. -/
lemma clutterCov_def (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) :
    clutterCov N_R p s β θ σ_R_sq =
      ∑ k ∈ Finset.univ.erase (0 : Fin K),
        (((p k * Complex.normSq (s k * β k)) / σ_R_sq : ℝ) : ℂ) •
          Matrix.vecMulVec (rxSteeringVec N_R (θ k)) (star (rxSteeringVec N_R (θ k))) := by
  unfold clutterCov
  rfl

private lemma posSemidef_smul_vecMulVec_self_star {n : Type*} [Finite n]
    {c : ℝ} (hc : 0 ≤ c) (u : n → ℂ) :
    ((c : ℂ) • Matrix.vecMulVec u (star u)).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_vecMulVec, star_star]
  · have hquad : star x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) =
        (Complex.normSq (star u ⬝ᵥ x) : ℂ) := by
      have hmul : Matrix.vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hconj : star x ⬝ᵥ u = starRingEnd ℂ (star u ⬝ᵥ x) := by
        simp [dotProduct, Pi.star_apply, mul_comm]
      rw [hmul, dotProduct_smul, smul_eq_mul, hconj, Complex.mul_conj]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, ← Complex.ofReal_mul]
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg hc (Complex.normSq_nonneg _))

/-- Positive semidefiniteness of the clutter covariance $\boldsymbol{\Sigma}$ when $p_k \ge 0$
and $\sigma_R^2 > 0$. -/
lemma clutterCov_posSemidef (N_R : ℕ) {K : ℕ} [NeZero K] {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (s β : Fin K → ℂ) (θ : Fin K → ℝ) {σ_R_sq : ℝ} (hσ : 0 < σ_R_sq) :
    (clutterCov N_R p s β θ σ_R_sq).PosSemidef := by
  rw [clutterCov_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin N_R) (Fin N_R) ℂ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
  refine posSemidef_smul_vecMulVec_self_star ?_ _
  exact div_nonneg (mul_nonneg (hp k) (Complex.normSq_nonneg _)) hσ.le

/-- Positive definiteness of $\boldsymbol{\Sigma} + \mathbf{I}_{N_R}$. -/
lemma clutterCov_add_one_posDef (N_R : ℕ) {K : ℕ} [NeZero K] {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (s β : Fin K → ℂ) (θ : Fin K → ℝ) {σ_R_sq : ℝ} (hσ : 0 < σ_R_sq) :
    (clutterCov N_R p s β θ σ_R_sq + 1).PosDef := by
  rw [add_comm]
  exact Matrix.PosDef.one.add_posSemidef (clutterCov_posSemidef N_R hp s β θ hσ)

/-- Strict positivity of the Hermitian quadratic form $\mathrm{re}(v^H M v)$ for positive
definite $M$ and $v \ne 0$. -/
lemma quadForm_posDef_pos {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (M *ᵥ v)).re :=
  (RCLike.pos_iff.mp (Matrix.PosDef.dotProduct_mulVec_pos hM hv)).1

/-- Non-vanishing of the complex quadratic form $v^H M v$ for positive definite $M$
and $v \ne 0$. -/
lemma quadForm_posDef_ne_zero {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ (M *ᵥ v) ≠ 0 := by
  intro h0
  have hpos := quadForm_posDef_pos hM hv
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Signal-to-clutter-plus-noise ratio $\mathrm{SCNR}(\mathbf{w})$ from Eq. (3). -/
noncomputable def scnr (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) (w : Fin N_R → ℂ) : ℝ :=
  (((p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq) *
    Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ 0))) /
      (star w ⬝ᵥ ((clutterCov N_R p s β θ σ_R_sq + 1) *ᵥ w)).re

/-- Unfolding lemma for `scnr`. -/
lemma scnr_def (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) (w : Fin N_R → ℂ) :
    scnr N_R p s β θ σ_R_sq w =
      (((p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq) *
        Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ 0))) /
          (star w ⬝ᵥ ((clutterCov N_R p s β θ σ_R_sq + 1) *ᵥ w)).re := by
  unfold scnr
  rfl

/-- Minimum variance distortionless response (MVDR) receive beamformer $\mathbf{w}^\star$
from Eq. (4). -/
noncomputable def mvdrBeamformer (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) : Fin N_R → ℂ :=
  let M := clutterCov N_R p s β θ σ_R_sq + 1
  let b₀ := rxSteeringVec N_R (θ 0)
  (star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀))⁻¹ • (M⁻¹ *ᵥ b₀)

/-- Unfolding lemma for `mvdrBeamformer`. -/
lemma mvdrBeamformer_def (N_R : ℕ) {K : ℕ} [NeZero K] (p : Fin K → ℝ) (s β : Fin K → ℂ)
    (θ : Fin K → ℝ) (σ_R_sq : ℝ) :
    mvdrBeamformer N_R p s β θ σ_R_sq =
      (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
          ((clutterCov N_R p s β θ σ_R_sq + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0)))⁻¹ •
        ((clutterCov N_R p s β θ σ_R_sq + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0)) := by
  unfold mvdrBeamformer
  rfl

private lemma star_smul_dotProduct {n : Type*} [Fintype n] (c : ℂ) (u v : n → ℂ) :
    star (c • u) ⬝ᵥ v = starRingEnd ℂ c * (star u ⬝ᵥ v) := by
  simp [dotProduct, Pi.star_apply, mul_assoc, Finset.mul_sum]

private lemma hermitian_mulVec_dotProduct {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u v : n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (A *ᵥ v) := by
  calc
    star (A *ᵥ u) ⬝ᵥ v = (star u ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
    _ = (star u ᵥ* A) ⬝ᵥ v := by rw [hA.eq]
    _ = star u ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec (star u) A v).symm

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

/-- Distortionless response property $(\mathbf{w}^\star)^H \mathbf{b}(\theta_0) = 1$
for $N_R > 0$. -/
lemma mvdrBeamformer_distortionless {N_R K : ℕ} [NeZero K] (hN : 0 < N_R) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (s β : Fin K → ℂ) (θ : Fin K → ℝ) {σ_R_sq : ℝ} (hσ : 0 < σ_R_sq) :
    star (mvdrBeamformer N_R p s β θ σ_R_sq) ⬝ᵥ rxSteeringVec N_R (θ 0) = 1 := by
  set M := clutterCov N_R p s β θ σ_R_sq + 1
  set b₀ := rxSteeringVec N_R (θ 0)
  have hM : M.PosDef := clutterCov_add_one_posDef N_R hp s β θ hσ
  have hb₀ : b₀ ≠ 0 := rxSteeringVec_ne_zero hN (θ 0)
  have hdenom : star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀) ≠ 0 := quadForm_posDef_ne_zero hM.inv hb₀
  have hreal : (star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)).im = 0 := by
    have hHerm := hM.inv.isHermitian
    have hconj := hermitian_mulVec_dotProduct hHerm b₀ b₀
    have hstar : starRingEnd ℂ (star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)) = star (M⁻¹ *ᵥ b₀) ⬝ᵥ b₀ := by
      simp [dotProduct, Pi.star_apply, mul_comm]
    rw [hconj] at hstar
    exact Complex.conj_eq_iff_im.mp hstar
  rw [mvdrBeamformer_def, star_smul_dotProduct, hermitian_mulVec_dotProduct hM.inv.isHermitian,
    map_inv₀]
  have hconj_eq : starRingEnd ℂ (star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)) = star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀) :=
    Complex.conj_eq_iff_im.mpr hreal
  rw [hconj_eq]
  exact inv_mul_cancel₀ hdenom

/-- Closed-form SCNR achieved by the MVDR beamformer $\mathbf{w}^\star$ (Eq. (5)). -/
theorem scnr_mvdrBeamformer {N_R K : ℕ} [NeZero K] (hN : 0 < N_R) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (s β : Fin K → ℂ) (θ : Fin K → ℝ) {σ_R_sq : ℝ} (hσ : 0 < σ_R_sq) :
    scnr N_R p s β θ σ_R_sq (mvdrBeamformer N_R p s β θ σ_R_sq) =
      ((p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq) *
        (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
          ((clutterCov N_R p s β θ σ_R_sq + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re := by
  set M := clutterCov N_R p s β θ σ_R_sq + 1
  set b₀ := rxSteeringVec N_R (θ 0)
  have hM : M.PosDef := clutterCov_add_one_posDef N_R hp s β θ hσ
  have hb₀ : b₀ ≠ 0 := rxSteeringVec_ne_zero hN (θ 0)
  set d := star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)
  have hd_pos : 0 < d.re := quadForm_posDef_pos hM.inv hb₀
  have hd_ne : d ≠ 0 := quadForm_posDef_ne_zero hM.inv hb₀
  have hd_im : d.im = 0 := by
    have hconj := hermitian_mulVec_dotProduct hM.inv.isHermitian b₀ b₀
    have hstar : starRingEnd ℂ d = star (M⁻¹ *ᵥ b₀) ⬝ᵥ b₀ := by
      simp [d, dotProduct, Pi.star_apply, mul_comm]
    rw [hconj] at hstar
    exact Complex.conj_eq_iff_im.mp hstar
  have hd_real : d = (d.re : ℂ) := Complex.ext rfl (by simp [hd_im])
  have hdist : star (mvdrBeamformer N_R p s β θ σ_R_sq) ⬝ᵥ b₀ = 1 :=
    mvdrBeamformer_distortionless hN hp s β θ hσ
  have hMM_inv : M *ᵥ (M⁻¹ *ᵥ b₀) = b₀ := by
    rw [Matrix.mulVec_mulVec, posDef_mul_inv hM, Matrix.one_mulVec]
  have hquad_re :
      (star (mvdrBeamformer N_R p s β θ σ_R_sq) ⬝ᵥ
        (M *ᵥ mvdrBeamformer N_R p s β θ σ_R_sq)).re = (d.re)⁻¹ := by
    have hw : mvdrBeamformer N_R p s β θ σ_R_sq = d⁻¹ • (M⁻¹ *ᵥ b₀) :=
      mvdrBeamformer_def _ _ _ _ _ _
    have hmulw : M *ᵥ (d⁻¹ • (M⁻¹ *ᵥ b₀)) = d⁻¹ • b₀ := by
      rw [Matrix.mulVec_smul, hMM_inv]
    rw [hw, hmulw, star_smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hermitian_mulVec_dotProduct hM.inv.isHermitian,
      Complex.conj_eq_iff_im.mpr (by simp [hd_im])]
    have h1 : d⁻¹ * (d⁻¹ * star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)) = d⁻¹ := by
      change d⁻¹ * (d⁻¹ * d) = d⁻¹
      rw [inv_mul_cancel₀ hd_ne, mul_one]
    rw [h1]
    conv_lhs => rw [hd_real]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [scnr_def]
  change (((p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq) *
    Complex.normSq (star (mvdrBeamformer N_R p s β θ σ_R_sq) ⬝ᵥ b₀)) /
      (star (mvdrBeamformer N_R p s β θ σ_R_sq) ⬝ᵥ
        (M *ᵥ mvdrBeamformer N_R p s β θ σ_R_sq)).re =
    ((p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq) * d.re
  rw [hdist, Complex.normSq_one, mul_one, hquad_re, div_inv_eq_mul]

/-- Global SCNR optimality of the MVDR beamformer $\mathbf{w}^\star$ over all nonzero receive
filters $\mathbf{w} \in \mathbb{C}^{N_R}$ (Eqs. (3)–(5)). -/
theorem scnr_le_scnr_mvdrBeamformer {N_R K : ℕ} [NeZero K] (hN : 0 < N_R) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (s β : Fin K → ℂ) (θ : Fin K → ℝ) {σ_R_sq : ℝ} (hσ : 0 < σ_R_sq)
    {w : Fin N_R → ℂ} (hw : w ≠ 0) :
    scnr N_R p s β θ σ_R_sq w ≤
      scnr N_R p s β θ σ_R_sq (mvdrBeamformer N_R p s β θ σ_R_sq) := by
  set M := clutterCov N_R p s β θ σ_R_sq + 1
  set b₀ := rxSteeringVec N_R (θ 0)
  have hM : M.PosDef := clutterCov_add_one_posDef N_R hp s β θ hσ
  have hb₀ : b₀ ≠ 0 := rxSteeringVec_ne_zero hN (θ 0)
  set d := star b₀ ⬝ᵥ (M⁻¹ *ᵥ b₀)
  have hd_pos : 0 < d.re := quadForm_posDef_pos hM.inv hb₀
  have hd_ne : d ≠ 0 := quadForm_posDef_ne_zero hM.inv hb₀
  have hd_im : d.im = 0 := by
    have hconj := hermitian_mulVec_dotProduct hM.inv.isHermitian b₀ b₀
    have hstar : starRingEnd ℂ d = star (M⁻¹ *ᵥ b₀) ⬝ᵥ b₀ := by
      simp [d, dotProduct, Pi.star_apply, mul_comm]
    rw [hconj] at hstar
    exact Complex.conj_eq_iff_im.mp hstar
  have hd_real : d = (d.re : ℂ) := Complex.ext rfl (by simp [hd_im])
  set c : ℂ := (star b₀ ⬝ᵥ w) * d⁻¹
  set r : Fin N_R → ℂ := w - c • (M⁻¹ *ᵥ b₀)
  have hMM_inv : M *ᵥ (M⁻¹ *ᵥ b₀) = b₀ := by
    rw [Matrix.mulVec_mulVec, posDef_mul_inv hM, Matrix.one_mulVec]
  have hr_nonneg : 0 ≤ (star r ⬝ᵥ (M *ᵥ r)).re := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact (quadForm_posDef_pos hM hr0).le
  have hexpand :
      (star r ⬝ᵥ (M *ᵥ r)).re =
        (star w ⬝ᵥ (M *ᵥ w)).re - Complex.normSq (star w ⬝ᵥ b₀) / d.re := by
    have hMr : M *ᵥ r = M *ᵥ w - c • b₀ := by
      simp only [r, Matrix.mulVec_sub, Matrix.mulVec_smul, hMM_inv]
    have hquad_r :
        star r ⬝ᵥ (M *ᵥ r) =
          star w ⬝ᵥ (M *ᵥ w) - c * (star w ⬝ᵥ b₀) -
            starRingEnd ℂ c * (star (M⁻¹ *ᵥ b₀) ⬝ᵥ (M *ᵥ w)) +
            starRingEnd ℂ c * c * (star (M⁻¹ *ᵥ b₀) ⬝ᵥ b₀) := by
      have hstar_r : star r = star w - star (c • (M⁻¹ *ᵥ b₀)) := by
        ext i
        simp [r]
      rw [hMr, hstar_r, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, star_smul_dotProduct, star_smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hcross : star (M⁻¹ *ᵥ b₀) ⬝ᵥ (M *ᵥ w) = star b₀ ⬝ᵥ w := by
      rw [hermitian_mulVec_dotProduct hM.inv.isHermitian, Matrix.mulVec_mulVec,
        posDef_inv_mul hM, Matrix.one_mulVec]
    have hself : star (M⁻¹ *ᵥ b₀) ⬝ᵥ b₀ = d :=
      hermitian_mulVec_dotProduct hM.inv.isHermitian b₀ b₀
    have hwb : star b₀ ⬝ᵥ w = starRingEnd ℂ (star w ⬝ᵥ b₀) := by
      simp [dotProduct, Pi.star_apply, mul_comm]
    have hnorm_prod : (star w ⬝ᵥ b₀) * (star b₀ ⬝ᵥ w) =
        (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) := by
      rw [hwb, Complex.mul_conj]
    have hd_conj : starRingEnd ℂ d = d := Complex.conj_eq_iff_im.mpr hd_im
    rw [hquad_r, hcross, hself]
    have halg :
        star w ⬝ᵥ (M *ᵥ w) - c * (star w ⬝ᵥ b₀) - starRingEnd ℂ c * (star b₀ ⬝ᵥ w) +
          starRingEnd ℂ c * c * d =
        star w ⬝ᵥ (M *ᵥ w) -
          ((Complex.normSq (star w ⬝ᵥ b₀) / d.re : ℝ) : ℂ) := by
      have hc1 : c * (star w ⬝ᵥ b₀) = (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by
        calc
          c * (star w ⬝ᵥ b₀) = ((star w ⬝ᵥ b₀) * (star b₀ ⬝ᵥ w)) * d⁻¹ := by
            simp only [c]
            ring
          _ = (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by rw [hnorm_prod]
      have hc2 : starRingEnd ℂ c * (star b₀ ⬝ᵥ w) =
          (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by
        calc
          starRingEnd ℂ c * (star b₀ ⬝ᵥ w)
            = (starRingEnd ℂ (star b₀ ⬝ᵥ w) * (star b₀ ⬝ᵥ w)) * (starRingEnd ℂ d)⁻¹ := by
              simp only [c, map_mul, map_inv₀]
              ring
          _ = ((star w ⬝ᵥ b₀) * (star b₀ ⬝ᵥ w)) * d⁻¹ := by
              rw [hwb, starRingEnd_self_apply, hd_conj]
          _ = (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by rw [hnorm_prod]
      have hc3 : starRingEnd ℂ c * c * d =
          (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by
        calc
          starRingEnd ℂ c * c * d
            = (starRingEnd ℂ (star b₀ ⬝ᵥ w) * (star b₀ ⬝ᵥ w)) *
                ((starRingEnd ℂ d)⁻¹ * (d⁻¹ * d)) := by
              simp only [c, map_mul, map_inv₀]
              ring
          _ = ((star w ⬝ᵥ b₀) * (star b₀ ⬝ᵥ w)) * (d⁻¹ * 1) := by
              rw [hwb, starRingEnd_self_apply, hd_conj, inv_mul_cancel₀ hd_ne]
          _ = (Complex.normSq (star w ⬝ᵥ b₀) : ℂ) * d⁻¹ := by rw [hnorm_prod, mul_one]
      rw [hc1, hc2, hc3]
      conv_lhs => rw [hd_real]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
      ring
    rw [halg, Complex.sub_re, Complex.ofReal_re]
  have hden_pos : 0 < (star w ⬝ᵥ (M *ᵥ w)).re := quadForm_posDef_pos hM hw
  have hcs : Complex.normSq (star w ⬝ᵥ b₀) ≤ d.re * (star w ⬝ᵥ (M *ᵥ w)).re := by
    have hsub : Complex.normSq (star w ⬝ᵥ b₀) / d.re ≤ (star w ⬝ᵥ (M *ᵥ w)).re :=
      sub_nonneg.mp (hexpand ▸ hr_nonneg)
    rw [mul_comm]
    exact (div_le_iff₀ hd_pos).mp hsub
  rw [scnr_mvdrBeamformer hN hp s β θ hσ, scnr_def]
  set α : ℝ := (p 0 * Complex.normSq (s 0 * β 0)) / σ_R_sq
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (hp 0) (Complex.normSq_nonneg _)) hσ.le
  change (α * Complex.normSq (star w ⬝ᵥ b₀)) / (star w ⬝ᵥ (M *ᵥ w)).re ≤ α * d.re
  rw [div_le_iff₀ hden_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs hα

/-! ### 3. Communication Rician Channel and Phase-Aligned Precoding -/

/-- Rician MISO communication channel vector $\mathbf{h} \in \mathbb{C}^{N_T}$ from Eq. (7). -/
noncomputable def ricianChannel (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (p : Fin K → ℝ)
    (θ : Fin K → ℝ) (α : Fin K → ℂ) : Fin N_T → ℂ :=
  ((Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt (p 0) * Real.sqrt N_T : ℝ) : ℂ) •
      txSteeringVec N_T (θ 0) +
    ∑ k ∈ Finset.univ.erase (0 : Fin K),
      (((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
        Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) * α k) • txSteeringVec N_T (θ k)

/-- Unfolding lemma for `ricianChannel`. -/
lemma ricianChannel_def (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (p : Fin K → ℝ)
    (θ : Fin K → ℝ) (α : Fin K → ℂ) :
    ricianChannel N_T K ϱ p θ α =
      ((Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt (p 0) * Real.sqrt N_T : ℝ) : ℂ) •
          txSteeringVec N_T (θ 0) +
        ∑ k ∈ Finset.univ.erase (0 : Fin K),
          (((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
            Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) * α k) • txSteeringVec N_T (θ k) := by
  unfold ricianChannel
  rfl

/-- Effective non-negative path amplitude weights $x_0 = \sqrt{\frac{N_T \varrho}{1 + \varrho}}$
and $x_k = \sqrt{\frac{N_T}{(K - 1)(1 + \varrho)}} |\alpha_k|$ ($k \ge 1$) from Eq. (18). -/
noncomputable def commWeight (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (α : Fin K → ℂ) : Fin K → ℝ :=
  fun k ↦ if k = 0 then
    Real.sqrt ((N_T * ϱ) / (1 + ϱ))
  else
    Real.sqrt ((N_T : ℝ) / ((K - 1) * (1 + ϱ))) * ‖α k‖

/-- Evaluation of `commWeight` at the LoS index `0`. -/
@[simp]
lemma commWeight_zero (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (α : Fin K → ℂ) :
    commWeight N_T K ϱ α 0 = Real.sqrt ((N_T * ϱ) / (1 + ϱ)) := by
  unfold commWeight
  simp

/-- Evaluation of `commWeight` at an NLoS index `k ≠ 0`. -/
@[simp]
lemma commWeight_of_ne_zero (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (α : Fin K → ℂ)
    {k : Fin K} (hk : k ≠ 0) :
    commWeight N_T K ϱ α k = Real.sqrt ((N_T : ℝ) / ((K - 1) * (1 + ϱ))) * ‖α k‖ := by
  unfold commWeight
  simp [hk]

/-- Non-negativity of the communication path weights $x_k$. -/
lemma commWeight_nonneg (N_T K : ℕ) [NeZero K] (ϱ : ℝ) (α : Fin K → ℂ) (k : Fin K) :
    0 ≤ commWeight N_T K ϱ α k := by
  by_cases hk : k = 0
  · subst hk
    rw [commWeight_zero]
    exact Real.sqrt_nonneg _
  · rw [commWeight_of_ne_zero _ _ _ _ hk]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Communication signal-to-noise ratio
$\mathrm{SNR} = \frac{|\mathbf{h}^H \mathbf{F}\mathbf{s}|^2}{\sigma_c^2}$ from Eq. (8). -/
noncomputable def commSnr (N_T K : ℕ) (h : Fin N_T → ℂ) (F : Matrix (Fin N_T) (Fin K) ℂ)
    (s : Fin K → ℂ) (σ_c_sq : ℝ) : ℝ :=
  Complex.normSq (star h ⬝ᵥ (F *ᵥ s)) / σ_c_sq

/-- Unfolding lemma for `commSnr`. -/
lemma commSnr_def (N_T K : ℕ) (h : Fin N_T → ℂ) (F : Matrix (Fin N_T) (Fin K) ℂ)
    (s : Fin K → ℂ) (σ_c_sq : ℝ) :
    commSnr N_T K h F s σ_c_sq = Complex.normSq (star h ⬝ᵥ (F *ᵥ s)) / σ_c_sq := by
  unfold commSnr
  rfl

/-- Unit-modulus complex phase rotation $e^{-j \angle z} = |z|/z$ ($z \ne 0$, else $1$)
aligning $z$ onto the non-negative real axis. -/
noncomputable def unitPhaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖ : ℂ) / z

/-- Phase alignment identity `unitPhaseAlign z * z = ‖z‖`. -/
@[simp]
lemma unitPhaseAlign_mul (z : ℂ) : unitPhaseAlign z * z = (‖z‖ : ℂ) := by
  unfold unitPhaseAlign
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ _ hz

/-- Unit-modulus property `‖unitPhaseAlign z‖ = 1`. -/
@[simp]
lemma norm_unitPhaseAlign (z : ℂ) : ‖unitPhaseAlign z‖ = 1 := by
  unfold unitPhaseAlign
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Phase-aligned transmit beamforming matrix $\mathbf{F}_{\mathrm{aligned}}$ scaling column $0$
to align $s_0$ and column $k \ne 0$ to align $\overline{\alpha_k} s_k$ (Eq. (17)). -/
noncomputable def alignedPrecoder (N_T K : ℕ) [NeZero K] (F₀ : Matrix (Fin N_T) (Fin K) ℂ)
    (α s : Fin K → ℂ) : Matrix (Fin N_T) (Fin K) ℂ :=
  Matrix.of fun m k ↦ F₀ m k *
    (if k = 0 then unitPhaseAlign (s 0) else unitPhaseAlign (starRingEnd ℂ (α k) * s k))

/-- Unfolding lemma for `alignedPrecoder`. -/
lemma alignedPrecoder_apply (N_T K : ℕ) [NeZero K] (F₀ : Matrix (Fin N_T) (Fin K) ℂ)
    (α s : Fin K → ℂ) (m : Fin N_T) (k : Fin K) :
    alignedPrecoder N_T K F₀ α s m k = F₀ m k *
      (if k = 0 then unitPhaseAlign (s 0) else unitPhaseAlign (starRingEnd ℂ (α k) * s k)) := by
  unfold alignedPrecoder
  rfl

/-- Under the angle-tracking condition $\mathbf{a}^H(\theta_k)\mathbf{F}_0\mathbf{s} = s_k$
(for column-orthogonal steering $\mathbf{a}^H(\theta_k)\mathbf{f}_j = \delta_{kj}$),
phase compensation preserves the magnitude $|\mathbf{a}^H(\theta_k)\mathbf{F}\mathbf{s}| = |s_k|$
and therefore leaves sensing SCNR invariant. -/
theorem alignedPrecoder_beam_gain (N_T K : ℕ) [NeZero K] (F₀ : Matrix (Fin N_T) (Fin K) ℂ)
    (α s : Fin K → ℂ) (θ : Fin K → ℝ)
    (horth : ∀ k j : Fin K,
      star (txSteeringVec N_T (θ k)) ⬝ᵥ (fun m ↦ F₀ m j) = if k = j then 1 else 0)
    (k : Fin K) :
    star (txSteeringVec N_T (θ k)) ⬝ᵥ (alignedPrecoder N_T K F₀ α s *ᵥ s) =
      (if k = 0 then unitPhaseAlign (s 0) else unitPhaseAlign (starRingEnd ℂ (α k) * s k)) *
        s k := by
  set u : Fin K → ℂ := fun j ↦
    if j = 0 then unitPhaseAlign (s 0) else unitPhaseAlign (starRingEnd ℂ (α j) * s j)
  have hcol : ∀ j : Fin K,
      star (txSteeringVec N_T (θ k)) ⬝ᵥ (fun m ↦ alignedPrecoder N_T K F₀ α s m j) =
        (if k = j then 1 else 0) * u j := by
    intro j
    have hvec : (fun m ↦ alignedPrecoder N_T K F₀ α s m j) = u j • (fun m ↦ F₀ m j) := by
      ext m
      rw [alignedPrecoder_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hvec, dotProduct_smul, smul_eq_mul, horth k j, mul_comm]
  calc
    star (txSteeringVec N_T (θ k)) ⬝ᵥ (alignedPrecoder N_T K F₀ α s *ᵥ s)
      = ∑ j : Fin K,
          (star (txSteeringVec N_T (θ k)) ⬝ᵥ (fun m ↦ alignedPrecoder N_T K F₀ α s m j)) * s j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          ring
    _ = ∑ j : Fin K, ((if k = j then 1 else 0) * u j) * s j := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
    _ = u k * s k := by simp

/-- Closed-form SNR under phase-aligned precoding:
$\mathrm{SNR} = \frac{(\sum_{k=0}^{K-1} \sqrt{p_k} x_k)^2}{\sigma_c^2}$ (Eqs. (8) and (18)). -/
theorem commSnr_alignedPrecoder {N_T K : ℕ} [NeZero K] (hK : 2 ≤ K) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p : Fin K → ℝ) (θ : Fin K → ℝ) (α s : Fin K → ℂ)
    (hs : ∀ k, ‖s k‖ = 1) (F₀ : Matrix (Fin N_T) (Fin K) ℂ)
    (horth : ∀ k j : Fin K,
      star (txSteeringVec N_T (θ k)) ⬝ᵥ (fun m ↦ F₀ m j) = if k = j then 1 else 0)
    (σ_c_sq : ℝ) :
    commSnr N_T K (ricianChannel N_T K ϱ p θ α) (alignedPrecoder N_T K F₀ α s) s σ_c_sq =
      (∑ k : Fin K, Real.sqrt (p k) * commWeight N_T K ϱ α k) ^ 2 / σ_c_sq := by
  set F := alignedPrecoder N_T K F₀ α s
  set h := ricianChannel N_T K ϱ p θ α
  have h1ρ : 0 < 1 + ϱ := by linarith
  have hK1 : 0 < (K : ℝ) - 1 := by
    have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hdot :
      star h ⬝ᵥ (F *ᵥ s) =
        ((∑ k : Fin K, Real.sqrt (p k) * commWeight N_T K ϱ α k : ℝ) : ℂ) := by
    have h0_term :
        (((Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt (p 0) * Real.sqrt N_T : ℝ) : ℂ)) *
          (star (txSteeringVec N_T (θ 0)) ⬝ᵥ (F *ᵥ s)) =
        ((Real.sqrt (p 0) * commWeight N_T K ϱ α 0 : ℝ) : ℂ) := by
      rw [alignedPrecoder_beam_gain N_T K F₀ α s θ horth 0]
      simp only [ite_true, unitPhaseAlign_mul, hs 0, Complex.ofReal_one, mul_one,
        commWeight_zero]
      congr 1
      have hsq : Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt N_T = Real.sqrt ((N_T * ϱ) / (1 + ϱ)) := by
        rw [← Real.sqrt_mul (div_nonneg hϱ h1ρ.le)]
        congr 1
        ring
      calc
        Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt (p 0) * Real.sqrt N_T
          = Real.sqrt (p 0) * (Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt N_T) := by ring
        _ = Real.sqrt (p 0) * Real.sqrt ((N_T * ϱ) / (1 + ϱ)) := by rw [hsq]
    have hk_term : ∀ k ∈ Finset.univ.erase (0 : Fin K),
        starRingEnd ℂ (((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
          Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) * α k) *
          (star (txSteeringVec N_T (θ k)) ⬝ᵥ (F *ᵥ s)) =
        ((Real.sqrt (p k) * commWeight N_T K ϱ α k : ℝ) : ℂ) := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      rw [alignedPrecoder_beam_gain N_T K F₀ α s θ horth k]
      simp only [hk0, ite_false, map_mul, Complex.conj_ofReal]
      have halign :
          starRingEnd ℂ (α k) * (unitPhaseAlign (starRingEnd ℂ (α k) * s k) * s k) =
            (‖α k‖ : ℂ) := by
        calc
          starRingEnd ℂ (α k) * (unitPhaseAlign (starRingEnd ℂ (α k) * s k) * s k)
            = unitPhaseAlign (starRingEnd ℂ (α k) * s k) * (starRingEnd ℂ (α k) * s k) := by ring
          _ = (‖starRingEnd ℂ (α k) * s k‖ : ℂ) := unitPhaseAlign_mul _
          _ = (‖α k‖ : ℂ) := by rw [norm_mul, Complex.norm_conj, hs k, mul_one]
      calc
        ((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) * Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) *
            starRingEnd ℂ (α k) *
            (unitPhaseAlign (starRingEnd ℂ (α k) * s k) * s k)
          = ((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
              Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) *
              (starRingEnd ℂ (α k) *
                (unitPhaseAlign (starRingEnd ℂ (α k) * s k) * s k)) := by ring
        _ = ((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
              Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) * (‖α k‖ : ℂ) := by rw [halign]
        _ = ((Real.sqrt (p k) * commWeight N_T K ϱ α k : ℝ) : ℂ) := by
              rw [commWeight_of_ne_zero _ _ _ _ hk0, ← Complex.ofReal_mul]
              congr 1
              have hsq : Real.sqrt (1 / (1 + ϱ)) * Real.sqrt ((N_T : ℝ) / (K - 1)) =
                  Real.sqrt ((N_T : ℝ) / ((K - 1) * (1 + ϱ))) := by
                rw [← Real.sqrt_mul (div_nonneg zero_le_one h1ρ.le)]
                congr 1
                field_simp
              calc
                Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
                    Real.sqrt ((N_T : ℝ) / (K - 1)) * ‖α k‖
                  = Real.sqrt (p k) *
                      ((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt ((N_T : ℝ) / (K - 1))) * ‖α k‖) := by
                      ring
                _ = Real.sqrt (p k) *
                      (Real.sqrt ((N_T : ℝ) / ((K - 1) * (1 + ϱ))) * ‖α k‖) := by rw [hsq]
    have hdecomp :
        star h ⬝ᵥ (F *ᵥ s) =
          (((Real.sqrt (ϱ / (1 + ϱ)) * Real.sqrt (p 0) * Real.sqrt N_T : ℝ) : ℂ)) *
            (star (txSteeringVec N_T (θ 0)) ⬝ᵥ (F *ᵥ s)) +
          ∑ k ∈ Finset.univ.erase (0 : Fin K),
            starRingEnd ℂ (((Real.sqrt (1 / (1 + ϱ)) * Real.sqrt (p k) *
              Real.sqrt ((N_T : ℝ) / (K - 1)) : ℝ) : ℂ) * α k) *
              (star (txSteeringVec N_T (θ k)) ⬝ᵥ (F *ᵥ s)) := by
      simp only [h, ricianChannel_def, dotProduct, Pi.star_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sum, star_mul',
        Complex.star_def, Complex.conj_ofReal, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
    rw [hdecomp, h0_term, Finset.sum_congr rfl hk_term,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K))]
    push_cast
    rfl
  rw [commSnr_def, hdot, Complex.normSq_ofReal, sq]

/-! ### 4. Linear Bayesian MMSE Estimator -/

/-- Regularized Gram matrix $\frac{\sigma_R^2}{\sigma^2}\mathbf{I}_K + \mathbf{H}^H \mathbf{H}$
appearing in the Bayesian LMMSE estimator (Eq. (11)). -/
noncomputable def lmmseMatrix (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (σ_R_sq σ_sq : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (σ_R_sq / σ_sq) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H

/-- Linear Bayesian MMSE estimator
$\hat{\boldsymbol{\beta}} = (\frac{\sigma_R^2}{\sigma^2}\mathbf{I}_K + \mathbf{H}^H\mathbf{H})^{-1}
\mathbf{H}^H \mathbf{y}$ from Eq. (11). -/
noncomputable def lmmseEstimator (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (σ_R_sq σ_sq : ℝ) : Fin K → ℂ :=
  (lmmseMatrix M K H σ_R_sq σ_sq)⁻¹ *ᵥ (Hᴴ *ᵥ y)

/-- Unfolding lemma for `lmmseMatrix`. -/
lemma lmmseMatrix_def (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ) (σ_R_sq σ_sq : ℝ) :
    lmmseMatrix M K H σ_R_sq σ_sq =
      (σ_R_sq / σ_sq) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H := by
  unfold lmmseMatrix
  rfl

/-- Unfolding lemma for `lmmseEstimator`. -/
lemma lmmseEstimator_def (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (σ_R_sq σ_sq : ℝ) :
    lmmseEstimator M K H y σ_R_sq σ_sq =
      (lmmseMatrix M K H σ_R_sq σ_sq)⁻¹ *ᵥ (Hᴴ *ᵥ y) := by
  unfold lmmseEstimator
  rfl

/-- Positive definiteness of $\frac{\sigma_R^2}{\sigma^2}\mathbf{I}_K + \mathbf{H}^H \mathbf{H}$
when $\sigma_R^2 > 0$ and $\sigma^2 > 0$. -/
lemma lmmseMatrix_posDef (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    {σ_R_sq σ_sq : ℝ} (hσR : 0 < σ_R_sq) (hσ : 0 < σ_sq) :
    (lmmseMatrix M K H σ_R_sq σ_sq).PosDef := by
  rw [lmmseMatrix_def]
  have h1 : ((σ_R_sq / σ_sq) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos hσR hσ)
  exact h1.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H)

/-- Normal equation
$(\frac{\sigma_R^2}{\sigma^2}\mathbf{I}_K + \mathbf{H}^H\mathbf{H})\hat{\boldsymbol{\beta}}
= \mathbf{H}^H \mathbf{y}$ satisfied by the Bayesian LMMSE estimator. -/
theorem lmmseMatrix_mulVec_lmmseEstimator (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) {σ_R_sq σ_sq : ℝ} (hσR : 0 < σ_R_sq) (hσ : 0 < σ_sq) :
    lmmseMatrix M K H σ_R_sq σ_sq *ᵥ lmmseEstimator M K H y σ_R_sq σ_sq = Hᴴ *ᵥ y := by
  have hA := lmmseMatrix_posDef M K H hσR hσ
  rw [lmmseEstimator_def, Matrix.mulVec_mulVec, posDef_mul_inv hA, Matrix.one_mulVec]

/-- Bayesian ridge objective
$\frac{1}{\sigma_R^2}\|\mathbf{y} - \mathbf{H}\boldsymbol{\beta}\|^2 +
\frac{1}{\sigma^2}\|\boldsymbol{\beta}\|^2$ whose unique minimizer is $\hat{\boldsymbol{\beta}}$. -/
noncomputable def bayesianRidgeObj (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (σ_R_sq σ_sq : ℝ) (β : Fin K → ℂ) : ℝ :=
  (∑ m : Fin M, Complex.normSq ((y - H *ᵥ β) m)) / σ_R_sq +
    (∑ k : Fin K, Complex.normSq (β k)) / σ_sq

/-- Global optimality of the LMMSE estimator $\hat{\boldsymbol{\beta}}$ for the Bayesian
quadratic objective (Eq. (11)). -/
theorem lmmseEstimator_minimizes_ridge (M K : ℕ) (H : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) {σ_R_sq σ_sq : ℝ} (hσR : 0 < σ_R_sq) (hσ : 0 < σ_sq) (β : Fin K → ℂ) :
    bayesianRidgeObj M K H y σ_R_sq σ_sq (lmmseEstimator M K H y σ_R_sq σ_sq) ≤
      bayesianRidgeObj M K H y σ_R_sq σ_sq β := by
  set β_hat := lmmseEstimator M K H y σ_R_sq σ_sq
  set δ := β - β_hat
  have hquad_id : ∀ (u d : Fin K → ℂ),
      ((∑ k, Complex.normSq ((u + d) k) : ℝ) : ℂ) =
        ((∑ k, Complex.normSq (u k) : ℝ) : ℂ) + star d ⬝ᵥ d +
          star u ⬝ᵥ d + star d ⬝ᵥ u := by
    intro u d
    rw [complex_sum_normSq_eq, complex_sum_normSq_eq]
    simp [dotProduct, Pi.star_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hres_id : y - H *ᵥ β = (y - H *ᵥ β_hat) - H *ᵥ δ := by
    simp only [δ, Matrix.mulVec_sub]
    abel
  have hres_quad :
      ((∑ m, Complex.normSq ((y - H *ᵥ β) m) : ℝ) : ℂ) =
        ((∑ m, Complex.normSq ((y - H *ᵥ β_hat) m) : ℝ) : ℂ) +
          star (H *ᵥ δ) ⬝ᵥ (H *ᵥ δ) -
          star (y - H *ᵥ β_hat) ⬝ᵥ (H *ᵥ δ) -
          star (H *ᵥ δ) ⬝ᵥ (y - H *ᵥ β_hat) := by
    rw [hres_id, complex_sum_normSq_eq, complex_sum_normSq_eq]
    simp [dotProduct, Pi.star_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hβ_quad := hquad_id β_hat δ
  have hβ_sum : β_hat + δ = β := add_sub_cancel β_hat β
  rw [hβ_sum] at hβ_quad
  have hnorm_eq := lmmseMatrix_mulVec_lmmseEstimator M K H y hσR hσ
  have hcancel :
      (((σ_R_sq : ℂ))⁻¹) * (-(star (y - H *ᵥ β_hat) ⬝ᵥ (H *ᵥ δ)) -
        star (H *ᵥ δ) ⬝ᵥ (y - H *ᵥ β_hat)) +
      (((σ_sq : ℂ))⁻¹) * (star β_hat ⬝ᵥ δ + star δ ⬝ᵥ β_hat) = 0 := by
    have h1 : star (H *ᵥ δ) ⬝ᵥ (y - H *ᵥ β_hat) = star δ ⬝ᵥ (Hᴴ *ᵥ (y - H *ᵥ β_hat)) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have h2 : star (y - H *ᵥ β_hat) ⬝ᵥ (H *ᵥ δ) = star (Hᴴ *ᵥ (y - H *ᵥ β_hat)) ⬝ᵥ δ := by
      calc
        star (y - H *ᵥ β_hat) ⬝ᵥ (H *ᵥ δ)
          = (star (y - H *ᵥ β_hat) ᵥ* H) ⬝ᵥ δ := Matrix.dotProduct_mulVec _ _ _
        _ = (star (y - H *ᵥ β_hat) ᵥ* Hᴴᴴ) ⬝ᵥ δ := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star (Hᴴ *ᵥ (y - H *ᵥ β_hat)) ⬝ᵥ δ := by rw [Matrix.star_mulVec]
    have hhy : Hᴴ *ᵥ (y - H *ᵥ β_hat) = ((σ_R_sq / σ_sq : ℝ) : ℂ) • β_hat := by
      rw [Matrix.mulVec_sub, ← hnorm_eq, lmmseMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_mulVec]
      ext k
      simp [Complex.real_smul, β_hat]
    rw [h1, h2, hhy, dotProduct_smul, star_smul_dotProduct, smul_eq_mul, Complex.conj_ofReal]
    have hσR_ne : ((σ_R_sq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσR.ne'
    have hσ_ne : ((σ_sq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσR_ne, hσ_ne]
    ring
  have hdiff_c :
      ((bayesianRidgeObj M K H y σ_R_sq σ_sq β : ℝ) : ℂ) -
        ((bayesianRidgeObj M K H y σ_R_sq σ_sq β_hat : ℝ) : ℂ) =
      ((1 / σ_R_sq : ℝ) : ℂ) * (star (H *ᵥ δ) ⬝ᵥ (H *ᵥ δ)) +
        ((1 / σ_sq : ℝ) : ℂ) * (star δ ⬝ᵥ δ) := by
    unfold bayesianRidgeObj
    push_cast
    simp only [← Complex.ofReal_sum]
    rw [hres_quad, hβ_quad]
    linear_combination hcancel
  have hnonneg :
      0 ≤ (bayesianRidgeObj M K H y σ_R_sq σ_sq β) -
        (bayesianRidgeObj M K H y σ_R_sq σ_sq β_hat) := by
    have hre := congrArg Complex.re hdiff_c
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [hre, Complex.add_re]
    have ht1 : 0 ≤ (((1 / σ_R_sq : ℝ) : ℂ) * (star (H *ᵥ δ) ⬝ᵥ (H *ᵥ δ))).re := by
      rw [Complex.re_ofReal_mul, ← complex_sum_normSq_eq, Complex.ofReal_re]
      exact mul_nonneg (one_div_nonneg.mpr hσR.le)
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    have ht2 : 0 ≤ (((1 / σ_sq : ℝ) : ℂ) * (star δ ⬝ᵥ δ)).re := by
      rw [Complex.re_ofReal_mul, ← complex_sum_normSq_eq, Complex.ofReal_re]
      exact mul_nonneg (one_div_nonneg.mpr hσ.le)
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    exact add_nonneg ht1 ht2
  linarith

/-! ### 5. Neyman–Pearson $\chi_2^2$ Target Detector -/

/-- Cumulative distribution function $F_{\chi_2^2}(t) = 1 - e^{-t/2}$ ($t \ge 0$) of the
central chi-squared distribution with $2$ degrees of freedom. -/
noncomputable def chiSq2Cdf (t : ℝ) : ℝ :=
  1 - Real.exp (-t / 2)

/-- Inverse CDF $F_{\chi_2^2}^{-1}(q) = -2 \ln(1 - q)$ for $q \in [0, 1)$. -/
noncomputable def chiSq2InvCdf (q : ℝ) : ℝ :=
  -2 * Real.log (1 - q)

/-- Neyman–Pearson detection threshold
$\delta = \frac{\eta_0}{2} F_{\chi_2^2}^{-1}(1 - P_{\mathrm{FA}})$ from Section II-D. -/
noncomputable def npThreshold (η₀ P_FA : ℝ) : ℝ :=
  (η₀ / 2) * chiSq2InvCdf (1 - P_FA)

/-- Target detection probability
$P_D = 1 - F_{\chi_2^2}\!\left(\frac{\eta_0}{\eta_1} F_{\chi_2^2}^{-1}(1 - P_{\mathrm{FA}})\right)$
from Eq. (15). -/
noncomputable def detectionProb (η₀ η₁ P_FA : ℝ) : ℝ :=
  1 - chiSq2Cdf ((η₀ / η₁) * chiSq2InvCdf (1 - P_FA))

/-- Right-inverse identity $F_{\chi_2^2}(F_{\chi_2^2}^{-1}(q)) = q$ for $q < 1$. -/
lemma chiSq2Cdf_chiSq2InvCdf {q : ℝ} (hq : q < 1) :
    chiSq2Cdf (chiSq2InvCdf q) = q := by
  unfold chiSq2Cdf chiSq2InvCdf
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hexp : -(-2 * Real.log (1 - q)) / 2 = Real.log (1 - q) := by ring
  rw [hexp, Real.exp_log h1q]
  ring

/-- Closed-form exponential formula
$P_D = \exp\!\left(\frac{\eta_0}{\eta_1}\ln P_{\mathrm{FA}}\right)$ (Eq. (15)). -/
theorem detectionProb_eq_exp (η₀ η₁ P_FA : ℝ) :
    detectionProb η₀ η₁ P_FA = Real.exp ((η₀ / η₁) * Real.log P_FA) := by
  unfold detectionProb chiSq2Cdf chiSq2InvCdf
  have h1 : 1 - (1 - P_FA) = P_FA := by ring
  rw [h1]
  have h2 : -((η₀ / η₁) * (-2 * Real.log P_FA)) / 2 = (η₀ / η₁) * Real.log P_FA := by ring
  rw [h2]
  ring

/-- Null-hypothesis variance
$\eta_0 = \sum_{k=1}^{K-1} p_k |\mathbf{w}^H \mathbf{b}(\theta_k)|^2 \sigma^2 +
\|\mathbf{w}\|^2 \sigma_R^2$ from Section II-D. -/
noncomputable def nullNoiseVar (N_R K : ℕ) [NeZero K] (p : Fin K → ℝ) (θ : Fin K → ℝ)
    (σ_sq σ_R_sq : ℝ) (w : Fin N_R → ℂ) : ℝ :=
  (∑ k ∈ Finset.univ.erase (0 : Fin K),
    p k * Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ k)) * σ_sq) +
    (∑ m : Fin N_R, Complex.normSq (w m)) * σ_R_sq

/-- Alternative-hypothesis variance
$\eta_1 = \sum_{k=0}^{K-1} p_k |\mathbf{w}^H \mathbf{b}(\theta_k)|^2 \sigma^2 +
\|\mathbf{w}\|^2 \sigma_R^2$ from Section II-D. -/
noncomputable def altSignalNoiseVar (N_R K : ℕ) (p : Fin K → ℝ) (θ : Fin K → ℝ)
    (σ_sq σ_R_sq : ℝ) (w : Fin N_R → ℂ) : ℝ :=
  (∑ k : Fin K,
    p k * Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ k)) * σ_sq) +
    (∑ m : Fin N_R, Complex.normSq (w m)) * σ_R_sq

/-- Prior-variance SCNR $\frac{p_0 |\mathbf{w}^H \mathbf{b}(\theta_0)|^2 \sigma^2}{\eta_0}$. -/
noncomputable def priorScnr (N_R K : ℕ) [NeZero K] (p : Fin K → ℝ) (θ : Fin K → ℝ)
    (σ_sq σ_R_sq : ℝ) (w : Fin N_R → ℂ) : ℝ :=
  (p 0 * Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ 0)) * σ_sq) /
    nullNoiseVar N_R K p θ σ_sq σ_R_sq w

/-- Relation $\eta_1 / \eta_0 = 1 + \mathrm{SCNR}_{\mathrm{prior}}$ linking detection variance
ratio to sensing SCNR (Section III-A). -/
theorem alt_div_null_eq_one_add_priorScnr (N_R K : ℕ) [NeZero K] (p : Fin K → ℝ) (θ : Fin K → ℝ)
    (σ_sq σ_R_sq : ℝ) (w : Fin N_R → ℂ)
    (hη0 : nullNoiseVar N_R K p θ σ_sq σ_R_sq w ≠ 0) :
    altSignalNoiseVar N_R K p θ σ_sq σ_R_sq w /
      nullNoiseVar N_R K p θ σ_sq σ_R_sq w =
      1 + priorScnr N_R K p θ σ_sq σ_R_sq w := by
  have hsplit :
      altSignalNoiseVar N_R K p θ σ_sq σ_R_sq w =
        nullNoiseVar N_R K p θ σ_sq σ_R_sq w +
          p 0 * Complex.normSq (star w ⬝ᵥ rxSteeringVec N_R (θ 0)) * σ_sq := by
    unfold altSignalNoiseVar nullNoiseVar
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K))]
    ring
  rw [hsplit, add_div, div_self hη0, priorScnr]

/-- Strict monotonicity of $P_D$ with respect to decreasing $\eta_0 / \eta_1$ for fixed
false-alarm rate $P_{\mathrm{FA}} \in (0, 1)$ (Section III-A). -/
theorem detectionProb_strictAntiOn_ratio {P_FA : ℝ} (hP0 : 0 < P_FA) (hP1 : P_FA < 1)
    {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    detectionProb r₂ 1 P_FA < detectionProb r₁ 1 P_FA := by
  rw [detectionProb_eq_exp r₂ 1 P_FA, detectionProb_eq_exp r₁ 1 P_FA, div_one, div_one]
  have hlog : Real.log P_FA < 0 := Real.log_neg hP0 hP1
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hr hlog)

end Papers.arxiv_2205_04010
