module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.SingleUserMimo
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Closed-Form and Alternating BD-RIS Optimization for Multi-User MISO Systems

This module formalizes Section VI of Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *"Closed-Form
Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces"* (`arXiv:2211.06117v1`),
covering weighted sum power maximization in BD-RIS-aided multi-user MISO systems:

* System model (`\label{eq:SR-k}`, `\label{eq:SR}`, `\label{eq:SR2}`): `K` single-antenna users
  with direct channels `h_RT,k` and RIS-reflected channels `h_RI,k`, weighted sum power
  `S_R = ∑ k, α_k * P_{R,k} = ∑ j, P_T * w_jᴴ S w_j`, and reduction (`\label{eq:SR(H)}`) to
  the single-stream stacked channel spectral norm squared `P_T * ‖G_RT + G_RI * Θ * H_IT‖ ^ 2`,
  attained by aligning total transmit power on a single stream `w = v_max(H)` (`w_0 = v_max(H)` and
  `w_k = 0` for `k ≠ 0`, or any unit-norm proportional allocation `w_j = c_j • v_max(H)`).
* Subsection VI-A (`\label{eq:SR-UB}`): without direct links (`G_RT = 0`) and with fully connected
  BD-RIS, the tight global upper bound `P_T * ‖G_RI‖ ^ 2 * ‖H_IT‖ ^ 2` and exact closed-form
  achievement via Algorithm 1 applied to
  `(star (mimoDominantRightSV G_RI), mimoDominantLeftSV H_IT)`.
* Subsection VI-B (`\label{eq:SR(T)}`): equivalence between `P_T * ‖G_RT + G_RI Θ H_IT‖ ^ 2` and
  single-stream SU-MIMO optimization `max_{‖z₁‖=‖z₂‖=1} P_T * ‖z₁ ⬝ᵥ (H z₂)‖ ^ 2`, together with
  monotone convergence and finite stopping of Algorithm 2 applied directly to `(G_RT, G_RI, H_IT)`.

## Main declarations

* `Papers.arxiv_2211_06117.muMisoUserChannel`,
  `Papers.arxiv_2211_06117.muMisoUserReceivedPower`,
  `Papers.arxiv_2211_06117.muMisoWeightedSumPower`: per-user channels, received powers, and
  total weighted sum power `\label{eq:SR}`.
* `Papers.arxiv_2211_06117.muMisoGramMatrix`, `Papers.arxiv_2211_06117.muMisoStackedChannel`,
  `Papers.arxiv_2211_06117.muMisoWeightedDirectMatrix`,
  `Papers.arxiv_2211_06117.muMisoWeightedRIMatrix`: weighted Gram matrix `S = Hᴴ * H` and
  stacked MIMO representation `H = G_RT + G_RI * Θ * H_IT`.
* `Papers.arxiv_2211_06117.muMisoWeightedSumPower_eq_sum_gramQuadForm`,
  `Papers.arxiv_2211_06117.muMisoWeightedSumPower_le_opNorm_sq`,
  `Papers.arxiv_2211_06117.muMisoWeightedSumPower_singleStream_eq_opNorm_sq`,
  `Papers.arxiv_2211_06117.muMisoWeightedSumPower_aligned_eq_opNorm_sq`: proof of
  `\label{eq:SR2}` and single-stream optimality `\label{eq:SR(H)}`.
* `Papers.arxiv_2211_06117.muMisoNoDirectOptimalScattering`,
  `Papers.arxiv_2211_06117.muMisoNoDirectWeightedSumPower_le_upperBound`,
  `Papers.arxiv_2211_06117.muMisoNoDirectWeightedSumPower_optimal`: tight global upper bound
  `\label{eq:SR-UB}` and closed-form achievement via Algorithm 1.
* `Papers.arxiv_2211_06117.muMisoEqSingleStream_le`,
  `Papers.arxiv_2211_06117.muMisoEqSingleStream_attained`,
  `Papers.arxiv_2211_06117.tendsto_muMisoAlg2PowerSeq`,
  `Papers.arxiv_2211_06117.exists_muMisoAlg2_eps_termination`,
  `Papers.arxiv_2211_06117.exists_muMisoAlg2_fractional_eps_termination`: reduction
  `\label{eq:SR(T)}`, monotone convergence, and fractional-increase stopping of Algorithm 2 for
  multi-user MISO with direct links.

## Source correspondence

* `\label{eq:SR-k}`, `\label{eq:SR}`, `\label{eq:SR2}`, `\label{eq:SR(H)}`:
  `muMisoUserChannel`, `muMisoUserReceivedPower`, `muMisoWeightedSumPower`,
  `muMisoGramMatrix`, `muMisoStackedChannel`, `muMisoWeightedDirectMatrix`,
  `muMisoWeightedRIMatrix`, `muMisoWeightedSumPower_eq_sum_gramQuadForm`,
  `muMisoWeightedSumPower_le_opNorm_sq`, `muMisoWeightedSumPower_singleStream_eq_opNorm_sq`,
  `muMisoWeightedSumPower_aligned_eq_opNorm_sq`.
* `\label{eq:SR-UB}`: `muMisoNoDirectOptimalScattering`,
  `muMisoNoDirectWeightedSumPower_le_upperBound`, `muMisoNoDirectWeightedSumPower_optimal`.
* `\label{eq:SR(T)}`: `muMisoEqSingleStream_le`, `muMisoEqSingleStream_attained`,
  `muMisoAlg2ThetaSeq`, `muMisoAlg2PowerSeq`, `muMisoAlg2PowerSeq_eq_weightedSumPower`,
  `tendsto_muMisoAlg2PowerSeq`, `exists_muMisoAlg2_eps_termination`,
  `exists_muMisoAlg2_fractional_eps_termination`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Multi-User MISO System Model and Single-Stream Gram Reduction -/

section MultiUserMisoModel

variable {nK nI nT : Type*}

/-- Equivalent `1 × N_T` row channel seen by receiver `k` in a multi-user MISO system:
`h_k = h_{RT,k} + h_{RI,k} * Θ * H_{IT}`. -/
def muMisoUserChannel [Fintype nI] (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) (k : nK) : nT → ℂ :=
  hRT k + (hRI k ᵥ* (Θ * HIT))

theorem muMisoUserChannel_def [Fintype nI] (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) (k : nK) :
    muMisoUserChannel hRT hRI HIT Θ k = hRT k + (hRI k ᵥ* (Θ * HIT)) := by
  rfl

/-- Weighted direct channel matrix `G_{RT}` whose `k`-th row is `√(α_k) • h_{RT,k}`. -/
noncomputable def muMisoWeightedDirectMatrix (α : nK → ℝ) (hRT : nK → nT → ℂ) :
    Matrix nK nT ℂ :=
  Matrix.of fun k t ↦ ((Real.sqrt (α k) : ℝ) : ℂ) * hRT k t

@[simp]
theorem muMisoWeightedDirectMatrix_apply (α : nK → ℝ) (hRT : nK → nT → ℂ) (k : nK) (t : nT) :
    muMisoWeightedDirectMatrix α hRT k t = ((Real.sqrt (α k) : ℝ) : ℂ) * hRT k t := by
  rfl

/-- Weighted RIS-to-user channel matrix `G_{RI}` whose `k`-th row is `√(α_k) • h_{RI,k}`. -/
noncomputable def muMisoWeightedRIMatrix (α : nK → ℝ) (hRI : nK → nI → ℂ) :
    Matrix nK nI ℂ :=
  Matrix.of fun k i ↦ ((Real.sqrt (α k) : ℝ) : ℂ) * hRI k i

@[simp]
theorem muMisoWeightedRIMatrix_apply (α : nK → ℝ) (hRI : nK → nI → ℂ) (k : nK) (i : nI) :
    muMisoWeightedRIMatrix α hRI k i = ((Real.sqrt (α k) : ℝ) : ℂ) * hRI k i := by
  rfl

/-- Stacked effective weighted channel matrix `H = G_{RT} + G_{RI} * Θ * H_{IT}`. -/
noncomputable def muMisoStackedChannel [Fintype nI] (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) : Matrix nK nT ℂ :=
  mimoChannel (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT Θ

theorem muMisoStackedChannel_def [Fintype nI] (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) :
    muMisoStackedChannel α hRT hRI HIT Θ =
      muMisoWeightedDirectMatrix α hRT + muMisoWeightedRIMatrix α hRI * Θ * HIT := by
  rw [muMisoStackedChannel, mimoChannel_def]

/-- Each row `k` of `muMisoStackedChannel α hRT hRI HIT Θ` equals
`√(α_k) • muMisoUserChannel hRT hRI HIT Θ k`. -/
theorem muMisoStackedChannel_apply [Fintype nI] (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) (k : nK) (t : nT) :
    muMisoStackedChannel α hRT hRI HIT Θ k t =
      ((Real.sqrt (α k) : ℝ) : ℂ) * muMisoUserChannel hRT hRI HIT Θ k t := by
  rw [muMisoStackedChannel_def]
  simp only [Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply, muMisoWeightedDirectMatrix,
    muMisoWeightedRIMatrix, of_apply, muMisoUserChannel, Pi.add_apply, vecMul_eq_sum,
    smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_add]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Received signal power at receiver `k` (`\label{eq:SR-k}`):
`P_{R,k} = P_T * ∑ j, ‖h_k ⬝ᵥ w_j‖ ^ 2`. -/
noncomputable def muMisoUserReceivedPower [Fintype nK] [Fintype nT] (PT : ℝ) (h : nK → nT → ℂ)
    (w : nK → nT → ℂ) (k : nK) : ℝ :=
  PT * ∑ j : nK, ‖h k ⬝ᵥ w j‖ ^ 2

theorem muMisoUserReceivedPower_def [Fintype nK] [Fintype nT] (PT : ℝ) (h : nK → nT → ℂ)
    (w : nK → nT → ℂ) (k : nK) :
    muMisoUserReceivedPower PT h w k = PT * ∑ j : nK, ‖h k ⬝ᵥ w j‖ ^ 2 := by
  rfl

/-- Weighted sum received power across all receivers (`\label{eq:SR}`):
`S_R = ∑ k, α_k * P_{R,k}`. -/
noncomputable def muMisoWeightedSumPower [Fintype nK] [Fintype nT] (PT : ℝ) (α : nK → ℝ)
    (h : nK → nT → ℂ) (w : nK → nT → ℂ) : ℝ :=
  ∑ k : nK, α k * muMisoUserReceivedPower PT h w k

theorem muMisoWeightedSumPower_def [Fintype nK] [Fintype nT] (PT : ℝ) (α : nK → ℝ)
    (h : nK → nT → ℂ) (w : nK → nT → ℂ) :
    muMisoWeightedSumPower PT α h w = ∑ k : nK, α k * muMisoUserReceivedPower PT h w k := by
  rfl

/-- Weighted channel Gram matrix `S = ∑ k, α_k • (h_k^H h_k)`. -/
noncomputable def muMisoGramMatrix [Fintype nK] (α : nK → ℝ) (h : nK → nT → ℂ) :
    Matrix nT nT ℂ :=
  Matrix.of fun t₁ t₂ ↦ ∑ k : nK, (α k : ℂ) * (star (h k t₁) * h k t₂)

theorem muMisoGramMatrix_def [Fintype nK] (α : nK → ℝ) (h : nK → nT → ℂ) :
    muMisoGramMatrix α h =
      Matrix.of fun t₁ t₂ ↦ ∑ k : nK, (α k : ℂ) * (star (h k t₁) * h k t₂) := by
  rfl

/-- Whenever `∀ k, 0 ≤ α k`, the weighted Gram matrix equals `Hᴴ * H` where `H` has `k`-th row
`√(α k) • h_k`. -/
theorem conjTranspose_mul_muMisoStackedChannel [Fintype nK] [Fintype nI] {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ)
    (Θ : Matrix nI nI ℂ) :
    (muMisoStackedChannel α hRT hRI HIT Θ)ᴴ * muMisoStackedChannel α hRT hRI HIT Θ =
      muMisoGramMatrix α (muMisoUserChannel hRT hRI HIT Θ) := by
  ext t₁ t₂
  simp only [Matrix.mul_apply, conjTranspose_apply, muMisoStackedChannel_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, muMisoGramMatrix, of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ((Real.sqrt (α k) : ℝ) : ℂ) * ((Real.sqrt (α k) : ℝ) : ℂ) = (α k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hα k)]
  calc
    ((Real.sqrt (α k) : ℝ) : ℂ) * (starRingEnd ℂ) (muMisoUserChannel hRT hRI HIT Θ k t₁) *
        (((Real.sqrt (α k) : ℝ) : ℂ) * muMisoUserChannel hRT hRI HIT Θ k t₂)
      = (((Real.sqrt (α k) : ℝ) : ℂ) * ((Real.sqrt (α k) : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (muMisoUserChannel hRT hRI HIT Θ k t₁) *
            muMisoUserChannel hRT hRI HIT Θ k t₂) := by ring
    _ = (α k : ℂ) * ((starRingEnd ℂ) (muMisoUserChannel hRT hRI HIT Θ k t₁) *
          muMisoUserChannel hRT hRI HIT Θ k t₂) := by rw [hsq]

private lemma star_dotProduct_mulVec_muMisoGramMatrix [Fintype nK] [Fintype nT] (α : nK → ℝ)
    (h : nK → nT → ℂ) (v : nT → ℂ) :
    star v ⬝ᵥ (muMisoGramMatrix α h *ᵥ v) =
      ((∑ k : nK, α k * ‖h k ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have hlhs :
      star v ⬝ᵥ (muMisoGramMatrix α h *ᵥ v) =
        ∑ t₁ : nT, ∑ t₂ : nT, ∑ k : nK,
          (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)) := by
    simp only [dotProduct, mulVec, muMisoGramMatrix, of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hswap :
      (∑ t₁ : nT, ∑ t₂ : nT, ∑ k : nK,
          (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂))) =
        ∑ k : nK, ∑ t₁ : nT, ∑ t₂ : nT,
          (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)) := by
    calc
      (∑ t₁ : nT, ∑ t₂ : nT, ∑ k : nK,
          (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)))
        = ∑ t₁ : nT, ∑ k : nK, ∑ t₂ : nT,
            (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)) :=
          Finset.sum_congr rfl fun t₁ _ ↦
            Finset.sum_comm (f := fun t₂ k ↦
              (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)))
      _ = ∑ k : nK, ∑ t₁ : nT, ∑ t₂ : nT,
            (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)) :=
          Finset.sum_comm (f := fun t₁ k ↦ ∑ t₂ : nT,
            (α k : ℂ) * ((star (v t₁) * star (h k t₁)) * (h k t₂ * v t₂)))
  rw [hlhs, hswap, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdot_sq : (h k ⬝ᵥ v) * star (h k ⬝ᵥ v) = ((‖h k ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, ← hdot_sq, dotProduct, star_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  ring

/-- Identity `\label{eq:SR2}`:
`S_R = ∑ k, α_k * P_{R,k} = P_T * ∑ j, w_jᴴ S w_j`, expressed in the quadratic form of
`muMisoGramMatrix α h`. -/
theorem muMisoWeightedSumPower_eq_sum_gramQuadForm [Fintype nK] [Fintype nT] (PT : ℝ)
    (α : nK → ℝ) (h : nK → nT → ℂ) (w : nK → nT → ℂ) :
    ((muMisoWeightedSumPower PT α h w : ℝ) : ℂ) =
      (PT : ℂ) * ∑ j : nK, star (w j) ⬝ᵥ (muMisoGramMatrix α h *ᵥ w j) := by
  rw [muMisoWeightedSumPower_def, Complex.ofReal_sum]
  simp_rw [star_dotProduct_mulVec_muMisoGramMatrix]
  rw [Finset.mul_sum]
  simp only [muMisoUserReceivedPower_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma norm_toLp_muMisoStackedChannel_mulVec_sq [Fintype nK] [Fintype nI] [Fintype nT]
    {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) (v : nT → ℂ) :
    ‖WithLp.toLp 2 (muMisoStackedChannel α hRT hRI HIT Θ *ᵥ v)‖ ^ 2 =
      ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : (muMisoStackedChannel α hRT hRI HIT Θ *ᵥ v) k =
      ((Real.sqrt (α k) : ℝ) : ℂ) * (muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ v) := by
    simp only [mulVec, dotProduct, muMisoStackedChannel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  change ‖(muMisoStackedChannel α hRT hRI HIT Θ *ᵥ v) k‖ ^ 2 = _
  rw [hrow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hα k)]

/-- For any normalized precoding vectors `∑ j, ‖w_j‖₂ ^ 2 = 1` and nonnegative weights `0 ≤ α_k`
(with `0 ≤ PT`), the weighted sum power is bounded above by `P_T * ‖H‖ ^ 2`, where
`H = muMisoStackedChannel α hRT hRI HIT Θ`. -/
theorem muMisoWeightedSumPower_le_opNorm_sq [Fintype nK] [Fintype nI] [Fintype nT]
    [DecidableEq nT] {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ)
    {w : nK → nT → ℂ} (hw : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) :
    muMisoWeightedSumPower PT α (muMisoUserChannel hRT hRI HIT Θ) w ≤
      PT * ‖muMisoStackedChannel α hRT hRI HIT Θ‖ ^ 2 := by
  let H := muMisoStackedChannel α hRT hRI HIT Θ
  have hcol : ∀ j : nK, ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2 ≤
      ‖H‖ ^ 2 * ‖WithLp.toLp 2 (w j)‖ ^ 2 := by
    intro j
    have hHw : ‖WithLp.toLp 2 (H *ᵥ w j)‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖WithLp.toLp 2 (w j)‖ ^ 2 := by
      have hmul := H.l2_opNorm_mulVec (WithLp.toLp 2 (w j))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
    have hnorm_Hw := norm_toLp_muMisoStackedChannel_mulVec_sq hα hRT hRI HIT Θ (w j)
    linarith
  have hsum : ∑ j : nK, ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2 ≤
      ‖H‖ ^ 2 := by
    calc
      ∑ j : nK, ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2
        ≤ ∑ j : nK, ‖H‖ ^ 2 * ‖WithLp.toLp 2 (w j)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ‖H‖ ^ 2 * ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ‖H‖ ^ 2 := by rw [hw, mul_one]
  have hSR : muMisoWeightedSumPower PT α (muMisoUserChannel hRT hRI HIT Θ) w =
      PT * ∑ j : nK, ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2 := by
    rw [muMisoWeightedSumPower_def]
    simp only [muMisoUserReceivedPower_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hSR]
  exact mul_le_mul_of_nonneg_left hsum hPT

/-- Exact achievement of `\label{eq:SR(H)}` via single-stream precoding: allocating all power to
beamformer `k₀` with `w k₀ = mimoDominantRightSV H` (and `w j = 0` for `j ≠ k₀`) satisfies the
unit total-power constraint `∑ j, ‖w j‖₂ ^ 2 = 1` and achieves `P_T * ‖H‖ ^ 2`. -/
theorem muMisoWeightedSumPower_singleStream_eq_opNorm_sq [Fintype nK] [Fintype nI] [Fintype nT]
    [DecidableEq nK] [DecidableEq nT] [Nonempty nT] (PT : ℝ) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ)
    (k₀ : nK) :
    let H := muMisoStackedChannel α hRT hRI HIT Θ
    let w : nK → nT → ℂ := fun j ↦ if j = k₀ then mimoDominantRightSV H else 0
    (∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) ∧
      muMisoWeightedSumPower PT α (muMisoUserChannel hRT hRI HIT Θ) w = PT * ‖H‖ ^ 2 := by
  intro H w
  have hpow : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1 := by
    have hsplit : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = ‖WithLp.toLp 2 (w k₀)‖ ^ 2 := by
      refine Finset.sum_eq_single k₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
      intro j _ hj
      simp [w, hj]
    rw [hsplit]
    have hk0 : w k₀ = mimoDominantRightSV H := by simp [w]
    rw [hk0, norm_toLp_mimoDominantRightSV H, one_pow]
  refine ⟨hpow, ?_⟩
  have hnorm_Hw :=
    norm_toLp_muMisoStackedChannel_mulVec_sq hα hRT hRI HIT Θ (mimoDominantRightSV H)
  rw [muMisoWeightedSumPower_def]
  simp only [muMisoUserReceivedPower_def]
  have hinner : ∀ k : nK,
      (∑ j : nK, ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2) =
        ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
    intro k
    have hsplit : (∑ j : nK, ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2) =
        ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w k₀‖ ^ 2 := by
      refine Finset.sum_eq_single k₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
      intro j _ hj
      simp [w, hj]
    rw [hsplit]
    simp [w]
  simp_rw [hinner]
  have hconst :
      (∑ k : nK, α k * (PT * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2)) =
        PT * ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hconst, ← hnorm_Hw, norm_toLp_mulVec_mimoDominantRightSV H]

/-- General aligned-precoding achievement of `\label{eq:SR2}` and `\label{eq:SR(H)}`
(`main.tex` L910): any unit-power proportional family `w j = c j • mimoDominantRightSV H`
with `∑ j, ‖c j‖ ^ 2 = 1` satisfies `∑ j, ‖w j‖₂ ^ 2 = 1` and achieves `P_T * ‖H‖ ^ 2`. -/
theorem muMisoWeightedSumPower_aligned_eq_opNorm_sq [Fintype nK] [Fintype nI] [Fintype nT]
    [DecidableEq nT] [Nonempty nT] (PT : ℝ) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ)
    {c : nK → ℂ} (hc : ∑ j : nK, ‖c j‖ ^ 2 = 1) :
    let H := muMisoStackedChannel α hRT hRI HIT Θ
    let w : nK → nT → ℂ := fun j ↦ c j • mimoDominantRightSV H
    (∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) ∧
      muMisoWeightedSumPower PT α (muMisoUserChannel hRT hRI HIT Θ) w = PT * ‖H‖ ^ 2 := by
  intro H w
  have hpow : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1 := by
    calc
      ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2
        = ∑ j : nK, ‖c j‖ ^ 2 * ‖WithLp.toLp 2 (mimoDominantRightSV H)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsmul : WithLp.toLp 2 (w j) = c j • WithLp.toLp 2 (mimoDominantRightSV H) := rfl
          rw [hsmul, norm_smul, mul_pow]
      _ = ∑ j : nK, ‖c j‖ ^ 2 := by
          simp only [norm_toLp_mimoDominantRightSV H, one_pow, mul_one]
      _ = 1 := hc
  refine ⟨hpow, ?_⟩
  have hnorm_Hw :=
    norm_toLp_muMisoStackedChannel_mulVec_sq hα hRT hRI HIT Θ (mimoDominantRightSV H)
  rw [muMisoWeightedSumPower_def]
  simp only [muMisoUserReceivedPower_def]
  have hinner : ∀ k : nK,
      (∑ j : nK, ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2) =
        ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
    intro k
    calc
      ∑ j : nK, ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ w j‖ ^ 2
        = ∑ j : nK, ‖c j‖ ^ 2 *
            ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ (c j • mimoDominantRightSV H)‖ ^ 2 = _
          rw [dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
      _ = (∑ j : nK, ‖c j‖ ^ 2) *
            ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
          rw [hc, one_mul]
  simp_rw [hinner]
  have hconst :
      (∑ k : nK, α k * (PT * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2)) =
        PT * ∑ k : nK, α k * ‖muMisoUserChannel hRT hRI HIT Θ k ⬝ᵥ mimoDominantRightSV H‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hconst, ← hnorm_Hw, norm_toLp_mulVec_mimoDominantRightSV H]

/-- Spectral-norm identity `‖muMisoGramMatrix α h‖ = ‖H‖ ^ 2` matching `\label{eq:SR(H)}`:
`P_T * ‖S‖ = P_T * ‖Hᴴ * H‖ = P_T * ‖H‖ ^ 2`. -/
theorem l2_opNorm_muMisoGramMatrix [Fintype nK] [Fintype nI] [Fintype nT] [DecidableEq nT]
    {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → nI → ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) :
    ‖muMisoGramMatrix α (muMisoUserChannel hRT hRI HIT Θ)‖ =
      ‖muMisoStackedChannel α hRT hRI HIT Θ‖ ^ 2 := by
  rw [← conjTranspose_mul_muMisoStackedChannel hα, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

end MultiUserMisoModel

/-! ### Subsection VI-A: Fully Connected MU-MISO Without Direct Links -/

section MuMisoNoDirect

variable {nK nI nT : Type*} [Fintype nK] [Fintype nI] [Fintype nT] [DecidableEq nI] [DecidableEq nT]

/-- Closed-form optimal fully-connected scattering matrix for multi-user MISO without direct
links (`h_RT = 0`), obtained by applying Algorithm 1 (`alg1Scattering`) to
`star (mimoDominantRightSV G_RI)` (`t_RI^H`) and `mimoDominantLeftSV H_IT` (`u_IT`). -/
noncomputable def muMisoNoDirectOptimalScattering [Nonempty nI] [Nonempty nT] (α : nK → ℝ)
    (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) : Matrix nI nI ℂ :=
  mimoNoDirectOptimalScattering (muMisoWeightedRIMatrix α hRI) HIT

theorem muMisoNoDirectOptimalScattering_def [Nonempty nI] [Nonempty nT] (α : nK → ℝ)
    (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) :
    muMisoNoDirectOptimalScattering α hRI HIT =
      alg1Scattering (star (mimoDominantRightSV (muMisoWeightedRIMatrix α hRI)))
        (mimoDominantLeftSV HIT) := by
  rw [muMisoNoDirectOptimalScattering, mimoNoDirectOptimalScattering_def]

/-- `muMisoNoDirectOptimalScattering α hRI HIT` is complex symmetric and unitary. -/
theorem isFullyConnectedScattering_muMisoNoDirectOptimalScattering [Nonempty nI] [Nonempty nT]
    (α : nK → ℝ) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) :
    IsFullyConnectedScattering (muMisoNoDirectOptimalScattering α hRI HIT) :=
  isFullyConnectedScattering_mimoNoDirectOptimalScattering _ _

/-- Global upper bound `\label{eq:SR-UB}`: for any fully-connected (hence unitary) scattering matrix
`Θ`, unit-power precoders `∑ j, ‖w_j‖₂ ^ 2 = 1`, nonnegative weights `0 ≤ α_k`, and `0 ≤ P_T`, the
weighted sum power without direct links satisfies
`S_R ≤ P_T * ‖G_RI‖ ^ 2 * ‖H_IT‖ ^ 2`. -/
theorem muMisoNoDirectWeightedSumPower_le_upperBound {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRI : nK → nI → ℂ) (HIT : Matrix nI nT ℂ) {Θ : Matrix nI nI ℂ}
    (hΘ : IsFullyConnectedScattering Θ) {w : nK → nT → ℂ}
    (hw : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) :
    muMisoWeightedSumPower PT α (muMisoUserChannel 0 hRI HIT Θ) w ≤
      PT * ‖muMisoWeightedRIMatrix α hRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  have h1 := muMisoWeightedSumPower_le_opNorm_sq hPT hα 0 hRI HIT Θ hw
  have hzero : muMisoWeightedDirectMatrix α (0 : nK → nT → ℂ) = 0 := by
    ext k t; simp [muMisoWeightedDirectMatrix]
  have hstack : muMisoStackedChannel α 0 hRI HIT Θ = muMisoWeightedRIMatrix α hRI * Θ * HIT := by
    rw [muMisoStackedChannel_def, hzero, zero_add]
  rw [hstack] at h1
  rw [isFullyConnectedScattering_iff] at hΘ
  have hΘ_norm : ‖Θ‖ ≤ 1 := by
    have hunit : Θᴴ * Θ = 1 := mem_unitaryGroup_iff'.mp hΘ.2
    have hsq : ‖Θ‖ * ‖Θ‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Θ, hunit]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg Θ]
  have hnorm_le : ‖muMisoWeightedRIMatrix α hRI * Θ * HIT‖ ≤
      ‖muMisoWeightedRIMatrix α hRI‖ * ‖HIT‖ :=
    (Matrix.l2_opNorm_mul _ HIT).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul (muMisoWeightedRIMatrix α hRI) Θ).trans
          ((mul_le_mul_of_nonneg_left hΘ_norm (norm_nonneg _)).trans_eq (mul_one _)))
        (norm_nonneg HIT))
  have hpow : ‖muMisoWeightedRIMatrix α hRI * Θ * HIT‖ ^ 2 ≤
      (‖muMisoWeightedRIMatrix α hRI‖ * ‖HIT‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine h1.trans ((mul_le_mul_of_nonneg_left hpow hPT).trans_eq ?_)
  ring

/-- Tightness of `\label{eq:SR-UB}`: applying `muMisoNoDirectOptimalScattering α hRI HIT` together
with single-stream dominant precoding `w k₀ = mimoDominantRightSV HIT` (and `w j = 0` for
`j ≠ k₀`) satisfies `∑ j, ‖w j‖₂ ^ 2 = 1` and exactly achieves
`P_T * ‖G_RI‖ ^ 2 * ‖H_IT‖ ^ 2`. -/
theorem muMisoNoDirectWeightedSumPower_optimal [DecidableEq nK] [Nonempty nI]
    [Nonempty nT] (PT : ℝ) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k) (hRI : nK → nI → ℂ)
    (HIT : Matrix nI nT ℂ) (k₀ : nK) :
    let Θ := muMisoNoDirectOptimalScattering α hRI HIT
    let w : nK → nT → ℂ := fun j ↦ if j = k₀ then mimoDominantRightSV HIT else 0
    (∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) ∧
      muMisoWeightedSumPower PT α (muMisoUserChannel 0 hRI HIT Θ) w =
        PT * ‖muMisoWeightedRIMatrix α hRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  have : Nonempty nK := ⟨k₀⟩
  intro Θ w
  have hpow : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1 := by
    have hsplit : ∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = ‖WithLp.toLp 2 (w k₀)‖ ^ 2 := by
      refine Finset.sum_eq_single k₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
      intro j _ hj
      simp [w, hj]
    rw [hsplit]
    have hk0 : w k₀ = mimoDominantRightSV HIT := by simp [w]
    rw [hk0, norm_toLp_mimoDominantRightSV HIT, one_pow]
  refine ⟨hpow, ?_⟩
  let GRI := muMisoWeightedRIMatrix α hRI
  have halign : Θ *ᵥ mimoDominantLeftSV HIT = mimoDominantRightSV GRI :=
    mimoNoDirectOptimalScattering_mulVec GRI HIT
  have hchan_vec : (GRI * Θ * HIT) *ᵥ mimoDominantRightSV HIT =
      (((‖GRI‖ * ‖HIT‖ : ℝ) : ℂ)) • mimoDominantLeftSV GRI := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mimoDominantRightSV HIT,
      mulVec_smul, halign, mulVec_smul, mulVec_mimoDominantRightSV GRI, smul_smul,
      ← Complex.ofReal_mul, mul_comm ‖HIT‖ ‖GRI‖]
  have hnorm_sq :
      ‖WithLp.toLp 2 ((GRI * Θ * HIT) *ᵥ mimoDominantRightSV HIT)‖ ^ 2 =
        ‖GRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
    rw [hchan_vec]
    have hsmul :
        WithLp.toLp 2 ((((‖GRI‖ * ‖HIT‖ : ℝ) : ℂ)) • mimoDominantLeftSV GRI) =
          (((‖GRI‖ * ‖HIT‖ : ℝ) : ℂ)) • WithLp.toLp 2 (mimoDominantLeftSV GRI) := rfl
    rw [hsmul, norm_smul, norm_toLp_mimoDominantLeftSV GRI, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg GRI) (norm_nonneg HIT)), mul_pow]
  have hzero : muMisoWeightedDirectMatrix α (0 : nK → nT → ℂ) = 0 := by
    ext k t; simp [muMisoWeightedDirectMatrix]
  have hstack : muMisoStackedChannel α 0 hRI HIT Θ = GRI * Θ * HIT := by
    rw [muMisoStackedChannel_def, hzero, zero_add]
  have hrow_sum :
      ‖WithLp.toLp 2 ((GRI * Θ * HIT) *ᵥ mimoDominantRightSV HIT)‖ ^ 2 =
        ∑ k : nK, α k *
          ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ mimoDominantRightSV HIT‖ ^ 2 := by
    simpa [hstack] using
      norm_toLp_muMisoStackedChannel_mulVec_sq hα 0 hRI HIT Θ (mimoDominantRightSV HIT)
  rw [muMisoWeightedSumPower_def]
  simp only [muMisoUserReceivedPower_def]
  have hinner : ∀ k : nK,
      (∑ j : nK, ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ w j‖ ^ 2) =
        ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ mimoDominantRightSV HIT‖ ^ 2 := by
    intro k
    have hsplit : (∑ j : nK, ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ w j‖ ^ 2) =
        ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ w k₀‖ ^ 2 := by
      refine Finset.sum_eq_single k₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ k₀)))
      intro j _ hj
      simp [w, hj]
    rw [hsplit]
    simp [w]
  simp_rw [hinner]
  have hconst :
      (∑ k : nK, α k * (PT * ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ mimoDominantRightSV HIT‖ ^ 2)) =
        PT * ∑ k : nK, α k * ‖muMisoUserChannel 0 hRI HIT Θ k ⬝ᵥ mimoDominantRightSV HIT‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hconst, ← hrow_sum, hnorm_sq, mul_assoc]

end MuMisoNoDirect

/-! ### Subsection VI-B: General MU-MISO With Direct Links via Algorithm 2 -/

section MuMisoGeneral

variable {nK g m nT : Type*} [Fintype nK] [Fintype g] [Fintype m] [Fintype nT] [DecidableEq nT]

/-- Equivalence `\label{eq:SR(T)}` upper bound: for nonnegative weights `0 ≤ α_k`, any unit
auxiliary vectors `‖z₁‖₂ = 1`, `‖z₂‖₂ = 1`, `P_T * ‖z₁ ⬝ᵥ ((G_RT + G_RI Θ H_IT) *ᵥ z₂)‖ ^ 2` is
bounded by `P_T * ‖H‖ ^ 2 = P_T * ‖muMisoGramMatrix α h‖`. -/
theorem muMisoEqSingleStream_le {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ)
    (Θ : Matrix (m × g) (m × g) ℂ) {z₁ : nK → ℂ} {z₂ : nT → ℂ}
    (hz₁ : ‖WithLp.toLp 2 z₁‖ = 1) (hz₂ : ‖WithLp.toLp 2 z₂‖ = 1) :
    mimoReceivedPower PT (muMisoStackedChannel α hRT hRI HIT Θ) z₁ z₂ ≤
        PT * ‖muMisoStackedChannel α hRT hRI HIT Θ‖ ^ 2 ∧
      PT * ‖muMisoStackedChannel α hRT hRI HIT Θ‖ ^ 2 =
        PT * ‖muMisoGramMatrix α (muMisoUserChannel hRT hRI HIT Θ)‖ :=
  ⟨mimoReceivedPower_le_opNorm_sq hPT _ hz₁ hz₂, by rw [l2_opNorm_muMisoGramMatrix hα]⟩

/-- Equivalence `\label{eq:SR(T)}` attainment: for nonnegative weights `0 ≤ α_k`, taking the
dominant left/right singular vectors `z₁ = star (mimoDominantLeftSV H)`,
`z₂ = mimoDominantRightSV H` of `H = muMisoStackedChannel α hRT hRI HIT Θ` attains
`P_T * ‖H‖ ^ 2 = P_T * ‖muMisoGramMatrix α h‖`. -/
theorem muMisoEqSingleStream_attained [Nonempty nK] [Nonempty nT] (PT : ℝ) {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ)
    (HIT : Matrix (m × g) nT ℂ) (Θ : Matrix (m × g) (m × g) ℂ) :
    let H := muMisoStackedChannel α hRT hRI HIT Θ
    mimoReceivedPower PT H (star (mimoDominantLeftSV H)) (mimoDominantRightSV H) =
        PT * ‖H‖ ^ 2 ∧
      PT * ‖H‖ ^ 2 = PT * ‖muMisoGramMatrix α (muMisoUserChannel hRT hRI HIT Θ)‖ := by
  intro H
  exact ⟨mimoReceivedPower_dominantBeamformers PT H, by rw [l2_opNorm_muMisoGramMatrix hα]⟩

/-- Scattering matrix trajectory produced by Algorithm 2 applied directly to the multi-user
weighted stacked channel matrices `(G_RT, G_RI, H_IT)`. -/
noncomputable def muMisoAlg2ThetaSeq [DecidableEq g] [DecidableEq m] [Nonempty nK] [Nonempty g]
    [Nonempty m] [Nonempty nT] (PT : ℝ) (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    Matrix (m × g) (m × g) ℂ :=
  alg2ThetaSeq PT (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT k

theorem muMisoAlg2ThetaSeq_def [DecidableEq g] [DecidableEq m] [Nonempty nK] [Nonempty g]
    [Nonempty m] [Nonempty nT] (PT : ℝ) (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    muMisoAlg2ThetaSeq PT α hRT hRI HIT k =
      alg2ThetaSeq PT (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT k := by
  rfl

/-- Weighted sum power trajectory produced by Algorithm 2 with single-stream dominant precoding
at iteration `k`. -/
noncomputable def muMisoAlg2PowerSeq [DecidableEq g] [DecidableEq m] [Nonempty nK] [Nonempty g]
    [Nonempty m] [Nonempty nT] (PT : ℝ) (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) : ℝ :=
  alg2PowerSeq PT (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT k

theorem muMisoAlg2PowerSeq_def [DecidableEq g] [DecidableEq m] [Nonempty nK] [Nonempty g]
    [Nonempty m] [Nonempty nT] (PT : ℝ) (α : nK → ℝ) (hRT : nK → nT → ℂ)
    (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    muMisoAlg2PowerSeq PT α hRT hRI HIT k =
      alg2PowerSeq PT (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT k := by
  rfl

theorem muMisoAlg2PowerSeq_eq_weightedSumPower [DecidableEq nK] [DecidableEq g] [DecidableEq m]
    [Nonempty nK] [Nonempty g] [Nonempty m] [Nonempty nT] (PT : ℝ) {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ)
    (HIT : Matrix (m × g) nT ℂ) (k₀ : nK) (k : ℕ) :
    let Θ := muMisoAlg2ThetaSeq PT α hRT hRI HIT k
    let w : nK → nT → ℂ := fun j ↦
      if j = k₀ then mimoDominantRightSV (muMisoStackedChannel α hRT hRI HIT Θ) else 0
    muMisoAlg2PowerSeq PT α hRT hRI HIT k =
      muMisoWeightedSumPower PT α (muMisoUserChannel hRT hRI HIT Θ) w := by
  intro Θ w
  rw [muMisoAlg2PowerSeq, alg2PowerSeq_eq_opNorm_sq]
  exact (muMisoWeightedSumPower_singleStream_eq_opNorm_sq PT hα hRT hRI HIT Θ k₀).2.symm

/-- Monotonicity, weighted-sum-power exactness, boundedness, and convergence of Algorithm 2
applied to multi-user MISO weighted sum power maximization (`\label{eq:SR(T)}`). -/
theorem tendsto_muMisoAlg2PowerSeq [DecidableEq g] [DecidableEq m] [Nonempty nK] [Nonempty g]
    [Nonempty m] [Nonempty nT] {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ) (HIT : Matrix (m × g) nT ℂ) :
    Monotone (muMisoAlg2PowerSeq PT α hRT hRI HIT) ∧
      (∀ k, muMisoAlg2PowerSeq PT α hRT hRI HIT k ≤
        PT * (‖muMisoWeightedDirectMatrix α hRT‖ +
          ‖muMisoWeightedRIMatrix α hRI‖ * ‖HIT‖) ^ 2) ∧
      (∀ k, ∃ w : nK → nT → ℂ, (∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) ∧
        muMisoAlg2PowerSeq PT α hRT hRI HIT k =
          muMisoWeightedSumPower PT α
            (muMisoUserChannel hRT hRI HIT (muMisoAlg2ThetaSeq PT α hRT hRI HIT k)) w) ∧
      ∃ L : ℝ,
        Filter.Tendsto (muMisoAlg2PowerSeq PT α hRT hRI HIT) Filter.atTop (nhds L) ∧
          L ≤ PT * (‖muMisoWeightedDirectMatrix α hRT‖ +
            ‖muMisoWeightedRIMatrix α hRI‖ * ‖HIT‖) ^ 2 := by
  classical
  refine ⟨alg2PowerSeq_monotone hPT _ _ _, fun k ↦ alg2PowerSeq_le_bound hPT _ _ _ k,
    fun k ↦ ?_, ?_⟩
  · let k₀ : nK := Classical.arbitrary nK
    let Θ := muMisoAlg2ThetaSeq PT α hRT hRI HIT k
    let w : nK → nT → ℂ := fun j ↦
      if j = k₀ then mimoDominantRightSV (muMisoStackedChannel α hRT hRI HIT Θ) else 0
    exact ⟨w,
      (muMisoWeightedSumPower_singleStream_eq_opNorm_sq PT hα hRT hRI HIT Θ k₀).1,
      muMisoAlg2PowerSeq_eq_weightedSumPower PT hα hRT hRI HIT k₀ k⟩
  · obtain ⟨L, htend, _, hL⟩ :=
      tendsto_alg2PowerSeq hPT (muMisoWeightedDirectMatrix α hRT) (muMisoWeightedRIMatrix α hRI) HIT
    exact ⟨L, htend, hL⟩

/-- Additive finite stopping guarantee for Algorithm 2 applied to multi-user MISO: for any
nonnegative weights `0 ≤ α_k`, `0 ≤ P_T`, and tolerance `0 < ε`, the weighted sum power increment
`muMisoAlg2PowerSeq (k + 1) - muMisoAlg2PowerSeq k` eventually becomes smaller than `ε`, with
both iterates realized as feasible weighted sum powers `muMisoWeightedSumPower`. -/
theorem exists_muMisoAlg2_eps_termination [DecidableEq g] [DecidableEq m] [Nonempty nK]
    [Nonempty g] [Nonempty m] [Nonempty nT] {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ)
    (HIT : Matrix (m × g) nT ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ w₀ w₁ : nK → nT → ℂ,
      (∑ j : nK, ‖WithLp.toLp 2 (w₀ j)‖ ^ 2 = 1) ∧
      (∑ j : nK, ‖WithLp.toLp 2 (w₁ j)‖ ^ 2 = 1) ∧
      muMisoAlg2PowerSeq PT α hRT hRI HIT k =
        muMisoWeightedSumPower PT α
          (muMisoUserChannel hRT hRI HIT (muMisoAlg2ThetaSeq PT α hRT hRI HIT k)) w₀ ∧
      muMisoAlg2PowerSeq PT α hRT hRI HIT (k + 1) =
        muMisoWeightedSumPower PT α
          (muMisoUserChannel hRT hRI HIT (muMisoAlg2ThetaSeq PT α hRT hRI HIT (k + 1))) w₁ ∧
      muMisoAlg2PowerSeq PT α hRT hRI HIT (k + 1) -
        muMisoAlg2PowerSeq PT α hRT hRI HIT k < ε := by
  have ⟨_, _, hws, _⟩ := tendsto_muMisoAlg2PowerSeq hPT hα hRT hRI HIT
  obtain ⟨k, hk⟩ := exists_alg2_eps_termination hPT (muMisoWeightedDirectMatrix α hRT)
    (muMisoWeightedRIMatrix α hRI) HIT hε
  obtain ⟨w₀, hw₀_pow, hw₀_eq⟩ := hws k
  obtain ⟨w₁, hw₁_pow, hw₁_eq⟩ := hws (k + 1)
  exact ⟨k, w₀, w₁, hw₀_pow, hw₁_pow, hw₀_eq, hw₁_eq, hk⟩

/-- Fractional-increase stopping guarantee for Algorithm 2 applied to multi-user MISO
(`\label{alg:theta-mimo}`, `\label{eq:SR(T)}`): whenever `0 ≤ α_k`, `0 ≤ PT`, and
`0 < muMisoAlg2PowerSeq 0`, every iterate is strictly positive and realized by a unit-power
precoder in `muMisoWeightedSumPower`, and for any `0 < ε` the fractional increase
`(muMisoAlg2PowerSeq (k + 1) - muMisoAlg2PowerSeq k) / muMisoAlg2PowerSeq k` falls below `ε` in
finitely many iterations. -/
theorem exists_muMisoAlg2_fractional_eps_termination [DecidableEq g] [DecidableEq m] [Nonempty nK]
    [Nonempty g] [Nonempty m] [Nonempty nT] {PT : ℝ} (hPT : 0 ≤ PT) {α : nK → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hRT : nK → nT → ℂ) (hRI : nK → (m × g) → ℂ)
    (HIT : Matrix (m × g) nT ℂ) (hpos : 0 < muMisoAlg2PowerSeq PT α hRT hRI HIT 0)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ k : ℕ, 0 < muMisoAlg2PowerSeq PT α hRT hRI HIT k) ∧
      (∀ k : ℕ, ∃ w : nK → nT → ℂ, (∑ j : nK, ‖WithLp.toLp 2 (w j)‖ ^ 2 = 1) ∧
        muMisoAlg2PowerSeq PT α hRT hRI HIT k =
          muMisoWeightedSumPower PT α
            (muMisoUserChannel hRT hRI HIT (muMisoAlg2ThetaSeq PT α hRT hRI HIT k)) w) ∧
      ∃ k : ℕ,
        (muMisoAlg2PowerSeq PT α hRT hRI HIT (k + 1) -
            muMisoAlg2PowerSeq PT α hRT hRI HIT k) /
          muMisoAlg2PowerSeq PT α hRT hRI HIT k < ε := by
  have ⟨_, _, hws, _⟩ := tendsto_muMisoAlg2PowerSeq hPT hα hRT hRI HIT
  have hfrac := exists_alg2_fractional_eps_termination hPT (muMisoWeightedDirectMatrix α hRT)
    (muMisoWeightedRIMatrix α hRI) HIT hpos hε
  exact ⟨hfrac.1, hws, hfrac.2⟩

end MuMisoGeneral

end Papers.arxiv_2211_06117
